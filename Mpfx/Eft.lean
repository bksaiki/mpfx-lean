import Mpfx.Format.Inference
import Mpfx.Rounding.Error
import Mpfx.Rounding.Neighbor

/-!
# Round-to-odd arithmetic by error-free transformations

A model of mpfx's `engine_eft.hpp`. Every operation of the C++ type `T` rounds its
exact result to nearest-even into `T`'s format `F` (`roundNE`); from these, each
function computes the round-to-odd result in the same `F`. The C++ finds the odd
neighbour by bit manipulation; here it is `nextUp` or `nextDown`.

* `add`, `sub`: `two_sum` gives the rounded sum and its exact error. `addOverflow` and
  `subOverflow` also get overflow right: where `two_sum` overflows, they redo `add` at half
  scale and double.
* `mul`: `two_prod` gives the error through an FMA. It needs only the right sign, so
  the condition is that the exact product lies on `F`'s minimum quantum, where
  rounding cannot flush a nonzero error to `0`.
* `sqrt`, `div`: the error goes through an FMA and a division, so the result must
  also stay far enough above the subnormal range.
* `fma`: ErrFma (Boldo, Muller, IEEE TC 60(2), 2011) splits the error into `γ + α2`. Under
  `mul`'s condition, `γ` is exact (`RoundsFinite.sub_mem_of_near`), so `r2` rounds the
  error once.
* `add3`: two `distill3` passes. The first leaves `|B| ≤ |A|` with `B = RN(B + C)`; then the
  second's `RN(RN(A + B) + C)` is faithful (`RoundsFinite.isFaithfulRound_of_near`) and its
  error term has the right sign. Needs `p ≥ 2`.

Each theorem takes `x ∈ F₁` (and `y ∈ F₂`) and states its conditions on these formats.
-/

namespace Mpfx.Eft

/-- Round-to-odd is defined exactly when round-to-nearest-even is. -/
theorem not_isUndefined_nearest {F : FiniteFormat} (h : ¬ F.IsUndefined .toOdd) :
    ¬ F.IsUndefined (.nearest .toEven) :=
  fun ⟨h1, h2, _⟩ => h ⟨h1, h2, .inl rfl⟩

/-- IEEE 754 square root of an exact value. -/
noncomputable def sqrtExact : WithSpecial Dyadic → WithSpecial ℝ
  | .finite x => if (x : ℝ) < 0 then .special .nan else .finite (Real.sqrt x)
  | .special (.inf false) => .special (.inf false)
  | .special _ => .special .nan

/-- IEEE 754 division of exact values. A nonzero value over `0` is an infinity of its
sign. -/
noncomputable def divExact : WithSpecial Dyadic → WithSpecial Dyadic → WithSpecial ℝ
  | .finite x, .finite y =>
      if (y : ℝ) = 0 then
        (if (x : ℝ) = 0 then .special .nan else .special (.inf (decide ((x : ℝ) < 0))))
      else .finite (x / y)
  | .special .nan, _ | _, .special .nan => .special .nan
  | .special (.inf _), .special (.inf _) => .special .nan
  | .special (.inf a), .finite y => .special (.inf (xor a (decide ((y : ℝ) < 0))))
  | .finite _, .special (.inf _) => .finite 0

open Classical in
/-- `round_finalize`: `h` if exact (`l = 0`) or odd, otherwise its neighbour in `F`
toward `h + l`. -/
noncomputable def roundFinalize (F : FiniteFormat) (h l : WithSpecial Dyadic) :
    WithSpecial Dyadic :=
  match h, l with
  | .finite h, .finite l =>
    if l = 0 ∨ F.IsOdd h then .finite h
    else .finite (if 0 < (l : ℝ) then nextUp F h else nextDown F h)
  | h, _ => h

/-- `fabs(x) < fabs(y)`: false with a NaN. -/
def absLt : WithSpecial Dyadic → WithSpecial Dyadic → Prop
  | .finite x, .finite y => |(x : ℝ)| < |(y : ℝ)|
  | .finite _, .special (.inf _) => True
  | _, _ => False

section Ops

variable (F : FiniteFormat) (S : SpecialMap F.toFormat) (O : OverflowMap F.toFormat)

/-- An operation of the C++ type: its exact result rounded to nearest-even into `F`, with special
values through `S` and overflow through `O`. -/
noncomputable def roundNE (v : WithSpecial ℝ) : WithSpecial Dyadic :=
  match rnd F S O (.nearest .toEven) v with
  | .value w => w
  | .undefined => .special .nan

/-- `fast_two_sum`: `s = a + b` and `t = b − (s − a)`, each rounded to nearest-even in `F`. -/
noncomputable def fastTwoSum (a b : WithSpecial Dyadic) :
    WithSpecial Dyadic × WithSpecial Dyadic :=
  let s := roundNE F S O (a + b).toReal
  (s, roundNE F S O (b + -roundNE F S O (s + -a).toReal).toReal)

open Classical in
/-- `two_sum`: `fast_two_sum` with the larger magnitude first. -/
noncomputable def twoSum (x y : WithSpecial Dyadic) :
    WithSpecial Dyadic × WithSpecial Dyadic :=
  if absLt x y then fastTwoSum F S O y x else fastTwoSum F S O x y

/-- `add`: special values rounded directly, finite ones by `two_sum` and
`round_finalize`. -/
noncomputable def add (x y : WithSpecial Dyadic) : WithSpecial Dyadic :=
  match x, y with
  | .finite _, .finite _ => roundFinalize F (twoSum F S O x y).1 (twoSum F S O x y).2
  | x, y => roundNE F S O (x + y).toReal

/-- `sub`: `two_sum(x, −y)`. -/
noncomputable def sub (x y : WithSpecial Dyadic) : WithSpecial Dyadic :=
  match x, y with
  | .finite _, .finite _ => roundFinalize F (twoSum F S O x (-y)).1 (twoSum F S O x (-y)).2
  | x, y => roundNE F S O (x + -y).toReal

/-- `two_prod`: `p = x × y` and `e = fma(x, y, −p)`, each rounded once to nearest-even in `F`. -/
noncomputable def twoProd (x y : WithSpecial Dyadic) :
    WithSpecial Dyadic × WithSpecial Dyadic :=
  let p := roundNE F S O (x * y).toReal
  (p, roundNE F S O (x * y + -p).toReal)

/-- `mul`: special values rounded directly, finite ones by `two_prod` and
`round_finalize`. -/
noncomputable def mul (x y : WithSpecial Dyadic) : WithSpecial Dyadic :=
  match x, y with
  | .finite _, .finite _ => roundFinalize F (twoProd F S O x y).1 (twoProd F S O x y).2
  | x, y => roundNE F S O (x * y).toReal

/-- `two_sqrt`: `r1 = √x`, `n = fma(−r1, r1, x)`, `d = 2 × r1` and `r2 = n / d`, each
rounded to nearest-even in `F`. -/
noncomputable def twoSqrt (x : Dyadic) : WithSpecial Dyadic × WithSpecial Dyadic :=
  let r1 := roundNE F S O (WithSpecial.finite (Real.sqrt x))
  let n := roundNE F S O (-r1 * r1 + .finite x).toReal
  let d := roundNE F S O (WithSpecial.finite 2 * r1).toReal
  (r1, roundNE F S O (divExact n d))

/-- `sqrt`: special, zero and negative values rounded directly, positive ones by `two_sqrt`
and `round_finalize`. -/
noncomputable def sqrt (x : WithSpecial Dyadic) : WithSpecial Dyadic :=
  match x with
  | .finite x =>
    if (x : ℝ) ≤ 0 then roundNE F S O (sqrtExact (.finite x))
    else roundFinalize F (twoSqrt F S O x).1 (twoSqrt F S O x).2
  | x => roundNE F S O (sqrtExact x)

/-- `two_div`: `q = x / y` and `r = −fma(q, y, −x) / y`, each rounded to nearest-even in `F`. -/
noncomputable def twoDiv (x y : WithSpecial Dyadic) :
    WithSpecial Dyadic × WithSpecial Dyadic :=
  let q := roundNE F S O (divExact x y)
  (q, roundNE F S O (divExact (-roundNE F S O (q * y + -x).toReal) y))

/-- `div`: special values and division by zero rounded directly, the rest by `two_div`
and `round_finalize`. -/
noncomputable def div (x y : WithSpecial Dyadic) : WithSpecial Dyadic :=
  match x, y with
  | .finite _, .finite y' =>
    if (y' : ℝ) = 0 then roundNE F S O (divExact x y)
    else roundFinalize F (twoDiv F S O x y).1 (twoDiv F S O x y).2
  | x, y => roundNE F S O (divExact x y)

/-- `eft_fma` (ErrFma: Boldo, Muller, IEEE TC 60(2), 2011, Algorithm 5): `r1 = fma(x, y, z)`,
`(u1, u2) = two_prod(x, y)`, `(α1, α2) = two_sum(z, u2)`, `(β1, β2) = two_sum(u1, α1)`,
`γ = (β1 − r1) + β2` and `r2 = γ + α2`, each rounded to nearest-even in `F`. -/
noncomputable def eftFma (x y z : WithSpecial Dyadic) :
    WithSpecial Dyadic × WithSpecial Dyadic :=
  let r1 := roundNE F S O (x * y + z).toReal
  let u := twoProd F S O x y
  let α := twoSum F S O z u.2
  let β := twoSum F S O u.1 α.1
  let γ := roundNE F S O (roundNE F S O (β.1 + -r1).toReal + β.2).toReal
  (r1, roundNE F S O (γ + α.2).toReal)

/-- `fma`: special values rounded directly, finite ones by `eft_fma` and
`round_finalize`. -/
noncomputable def fma (x y z : WithSpecial Dyadic) : WithSpecial Dyadic :=
  match x, y, z with
  | .finite _, .finite _, .finite _ =>
    roundFinalize F (eftFma F S O x y z).1 (eftFma F S O x y z).2
  | x, y, z => roundNE F S O (x * y + z).toReal

/-- `add` with round-to-odd's overflow: if `two_sum`'s sum overflows, `two_sum` and
`round_finalize` on `x/2` and `y/2`, then double. -/
noncomputable def addOverflow (x y : WithSpecial Dyadic) : WithSpecial Dyadic :=
  match x, y, (twoSum F S O x y).1 with
  | .finite _, .finite _, .finite _ => add F S O x y
  | .finite _, .finite _, _ =>
    let h := WithSpecial.finite Dyadic.half
    roundNE F S O (WithSpecial.finite 2 *
      add F S O (roundNE F S O (x * h).toReal) (roundNE F S O (y * h).toReal)).toReal
  | x, y, _ => roundNE F S O (x + y).toReal

/-- `sub` with round-to-odd's overflow: `addOverflow(x, −y)`. -/
noncomputable def subOverflow (x y : WithSpecial Dyadic) : WithSpecial Dyadic :=
  addOverflow F S O x (-y)

open Classical in
/-- `distill3`: `(s0, e0) = two_sum(a0, a1)` (`fast_two_sum` if `sorted`),
`(s1, e1) = two_sum(s0, a2)` and `(b1, b2) = two_sum(e0, e1)`; returns `(s1, b1, b2)`, with
`s1` and `b1` swapped if `|s1| < |b1|`. -/
noncomputable def distill3 (sorted : Bool) (a0 a1 a2 : WithSpecial Dyadic) :
    WithSpecial Dyadic × WithSpecial Dyadic × WithSpecial Dyadic :=
  let s := if sorted then fastTwoSum F S O a0 a1 else twoSum F S O a0 a1
  let t := twoSum F S O s.1 a2
  let b := twoSum F S O s.2 t.2
  if absLt t.1 b.1 then (b.1, t.1, b.2) else (t.1, b.1, b.2)

/-- `add3`: special values summed directly, `(x + y) + z`; finite ones by two rounds of
`distill3` (`eft_add3`) and `round_finalize` of the first two outputs. -/
noncomputable def add3 (x y z : WithSpecial Dyadic) : WithSpecial Dyadic :=
  match x, y, z with
  | .finite _, .finite _, .finite _ =>
    let a := distill3 F S O false x y z
    let b := distill3 F S O true a.1 a.2.1 a.2.2
    roundFinalize F b.1 b.2.1
  | x, y, z => roundNE F S O (roundNE F S O (x + y).toReal + z).toReal

end Ops

variable {F : FiniteFormat} {S : SpecialMap F.toFormat} {O : OverflowMap F.toFormat}

open Classical in
theorem roundNE_finite (hrn : ¬ F.IsUndefined (.nearest .toEven)) (y : ℝ) :
    roundNE F S O (WithSpecial.finite y) =
      if Format.boundOK F.b (rndUnbounded F (.nearest .toEven) y hrn) then
        .finite (rndUnbounded F (.nearest .toEven) y hrn)
      else O.map (decide ((rndUnbounded F (.nearest .toEven) y hrn : ℚ) < 0)) := by
  simp only [roundNE, rnd, dif_neg hrn]
  split_ifs <;> rfl

open Classical in
theorem roundNE_toReal (hrn : ¬ F.IsUndefined (.nearest .toEven)) (y : Dyadic) :
    roundNE F S O (WithSpecial.finite y).toReal =
      if Format.boundOK F.b (rndUnbounded F (.nearest .toEven) y hrn) then
        .finite (rndUnbounded F (.nearest .toEven) y hrn)
      else O.map (decide ((rndUnbounded F (.nearest .toEven) y hrn : ℚ) < 0)) :=
  roundNE_finite hrn y

/-! ## `round_finalize` -/

/-- **`round_finalize` rounds to odd**, given a faithful rounding `h` of `v` and an `l`
with the sign of `v − h`. -/
theorem roundFinalize_eq (hodd : ¬ F.IsUndefined .toOdd) {v : ℝ}
    {h : Dyadic} (hh : IsFaithfulRound F.unbounded v h) {l : Dyadic}
    (hl : SignType.sign (l : ℝ) = SignType.sign (v - h)) :
    roundFinalize F (.finite h) (.finite l) = .finite (rndUnbounded F .toOdd v hodd) := by
  have hodd' : ¬ F.unbounded.IsUndefined .toOdd := by rwa [FiniteFormat.unbounded_isUndefined]
  have hmem : h ∈ F.unbounded := hh.elim (·.1) (·.1)
  suffices ∃ r : Dyadic, roundFinalize F (.finite h) (.finite l) = .finite r ∧
      RoundsFinite F.unbounded .toOdd v r by
    obtain ⟨r, hr, hrv⟩ := this
    rw [hr, RoundsFinite.unique hodd' hrv (rndUnbounded_satisfies F .toOdd v hodd)]
  simp only [roundFinalize]
  by_cases hl0 : l = 0
  · rw [hl0, Dyadic.coe_real_zero, sign_zero, eq_comm, sign_eq_zero_iff, sub_eq_zero] at hl
    subst hl
    exact ⟨h, if_pos (.inl hl0), RoundsFinite.self _ hmem⟩
  by_cases ho : F.IsOdd h
  · exact ⟨h, if_pos (.inr ho), hmem, hh, fun _ => ho⟩
  rw [if_neg (not_or.mpr ⟨hl0, ho⟩)]
  have hl0' : (l : ℝ) ≠ 0 := fun h0 => hl0 (eq_zero_of_coe_real_zero h0)
  rcases lt_or_gt_of_ne hl0' with hneg | hpos
  · -- `v < h`: `h` is the round-up, and the round-down is odd.
    have hvh : v < h := by
      rw [sign_neg hneg, eq_comm, sign_eq_neg_one_iff, sub_neg] at hl; exact hl
    have hup : h = rndUp F v := RoundsFinite.unique (not_isUndefined_toPositive _)
      (hh.elim (fun hd => absurd hd.2.1 (not_le.mpr hvh)) id) (rndUp_spec F v)
    have hdv : (rndDown F v : ℝ) < v := lt_of_le_of_ne (rndDown_le F v) fun he => by
      have := rndUp_min F v (rndDown_mem F v) he.ge
      rw [← hup] at this
      linarith [rndDown_le F v]
    refine ⟨_, by rw [if_neg (not_lt.mpr hneg.le), hup, nextDown_rndUp F hdv], rndDown_mem F v,
      (rndDown_spec F v).isFaithfulRound, fun _ => ?_⟩
    by_contra hd
    exact ho (hup ▸ (isOdd_rndUp_iff hodd hdv).mpr hd)
  · -- `h < v`: `h` is the round-down, and the round-up is odd.
    have hvh : (h : ℝ) < v := by
      rw [sign_pos hpos, eq_comm, sign_eq_one_iff, sub_pos] at hl; exact hl
    have hdown : h = rndDown F v := RoundsFinite.unique (not_isUndefined_toNegative _)
      (hh.elim id fun hu => absurd hu.2.1 (not_le.mpr hvh)) (rndDown_spec F v)
    rw [hdown] at hvh ho
    exact ⟨_, by rw [if_pos hpos, hdown, nextUp_rndDown F hvh], rndUp_mem F v,
      (rndUp_spec F v).isFaithfulRound, fun _ => (isOdd_rndUp_iff hodd hvh).mpr ho⟩

/-! ## `fast_two_sum` -/

/-- A value of `F` within bound rounds to itself. -/
private theorem round_of_mem (hrn : ¬ F.IsUndefined (.nearest .toEven)) {z : Dyadic}
    (hz : z ∈ F.unbounded) (hb : Format.boundOK F.b z) :
    roundNE F S O (WithSpecial.finite z).toReal = .finite z := by
  rw [roundNE_toReal hrn,
    RoundsFinite.eq_of_mem hz (rndUnbounded_satisfies F (.nearest .toEven) z hrn), if_pos hb]

/-- **`fast_two_sum` is error-free**: for `|b| ≤ |a|` and no overflow, it returns the
rounded sum `s` and the error `a + b − s`. -/
theorem fastTwoSum_eq (hrn : ¬ F.IsUndefined (.nearest .toEven)) {a b : Dyadic}
    (ha : a ∈ F) (hb : b ∈ F) (hab : |(b : ℝ)| ≤ |(a : ℝ)|)
    (hov : ¬ Overflows F (.nearest .toEven) ((a : ℝ) + b)) :
    fastTwoSum F S O (.finite a) (.finite b) =
      (.finite (rndUnbounded F (.nearest .toEven) (a + b) hrn),
        .finite (a + b - rndUnbounded F (.nearest .toEven) (a + b) hrn)) := by
  set s := rndUnbounded F (.nearest .toEven) ((a : ℝ) + b) hrn with hs_def
  have hs : RoundsFinite F.unbounded (.nearest .toEven) ((a : ℝ) + b) s :=
    rndUnbounded_satisfies _ _ _ _
  have hsum : roundNE F S O (WithSpecial.finite a + .finite b).toReal = .finite s := by
    rw [show (.finite a + .finite b : WithSpecial Dyadic) = .finite (a + b) from rfl,
      roundNE_toReal hrn, Dyadic.coe_real_add, if_pos]
    by_contra hnb
    exact hov ⟨s, hs, hnb⟩
  have hbound : ∀ z : Dyadic, |(z : ℝ)| ≤ |(a : ℝ)| → Format.boundOK F.b z :=
    fun z hz => boundOK_of_abs_le hz ha.2.2
  obtain ⟨hsa, hsa_le⟩ := hs.sub_mem_of_add hrn (mem_unbounded_of_mem ha) (mem_unbounded_of_mem hb)
    hab
  have herr := hs.add_sub_mem (mem_unbounded_of_mem ha) (mem_unbounded_of_mem hb)
  have herr_le : |((a + b - s : Dyadic) : ℝ)| ≤ |(a : ℝ)| := by
    have := hs.abs_sub_le (mem_unbounded_of_mem ha)
    rw [show (a : ℝ) + b - a = b by ring] at this
    push_cast
    linarith
  simp only [fastTwoSum, hsum]
  rw [show (.finite s + -.finite a : WithSpecial Dyadic) = .finite (s - a) by
      rw [sub_eq_add_neg]; rfl,
    round_of_mem hrn hsa (hbound _ hsa_le),
    show (.finite b + -.finite (s - a) : WithSpecial Dyadic) = .finite (a + b - s) by
      rw [show a + b - s = b + -(s - a) by abel]; rfl,
    round_of_mem hrn herr (hbound _ herr_le)]

/-- **`two_sum` is error-free**: without overflow it returns the rounded sum and its
error. -/
theorem twoSum_eq (hrn : ¬ F.IsUndefined (.nearest .toEven)) {a b : Dyadic} (ha : a ∈ F)
    (hb : b ∈ F) (hov : ¬ Overflows F (.nearest .toEven) ((a : ℝ) + b)) :
    twoSum F S O (.finite a) (.finite b) =
      (.finite (rndUnbounded F (.nearest .toEven) (a + b) hrn),
        .finite (a + b - rndUnbounded F (.nearest .toEven) (a + b) hrn)) := by
  simp only [twoSum, absLt]
  split_ifs with h
  · rw [fastTwoSum_eq hrn hb ha h.le (by rwa [add_comm]), add_comm (b : ℝ), add_comm b]
  · exact fastTwoSum_eq hrn ha hb (not_lt.mp h) hov

/-! ## `add` -/

/-- `add` rounds to odd when `x + y` does not overflow. -/
theorem add_eq_of_not_overflows (hodd : ¬ F.IsUndefined .toOdd) {x y : Dyadic} (hx : x ∈ F)
    (hy : y ∈ F)
    (hov : ¬ Overflows F (.nearest .toEven) ((x : ℝ) + y)) :
    add F S O (.finite x) (.finite y) = .finite (rndUnbounded F .toOdd ((x : ℝ) + y) hodd) := by
  have hrn := not_isUndefined_nearest hodd
  rw [add, twoSum_eq hrn hx hy hov]
  exact roundFinalize_eq hodd
    (rndUnbounded_satisfies F (.nearest .toEven) _ hrn).isFaithfulRound (by push_cast; rfl)

/-- **`add` rounds to odd**: for values `x ∈ F₁` of `F` and `y ∈ F₂` whose inferred sum
format `F₁ ⊕ F₂` stays within `F`'s bound, `add` returns the round-to-odd sum. -/
theorem add_eq (hodd : ¬ F.IsUndefined .toOdd) (hrep : Format.BoundRep F.toFormat) {F₁ F₂ : Format}
    (hF : (Format.opAdd F₁ F₂).b ≤ F.b) {x y : Dyadic} (hx : x ∈ F) (hy : y ∈ F)
    (hx₁ : x ∈ F₁) (hy₂ : y ∈ F₂) :
    add F S O (.finite x) (.finite y) = .finite (rndUnbounded F .toOdd ((x : ℝ) + y) hodd) := by
  have hrn := not_isUndefined_nearest hodd
  have hsum : x + y ∈ Format.opAdd F₁ F₂ := Format.add_subset_finite F₁ F₂ ⟨x, hx₁, y, hy₂, rfl⟩
  exact add_eq_of_not_overflows hodd hx hy (not_overflows_of_boundOK hrn hrep
    (Format.boundOK_mono hF hsum.2.2) (by rw [Dyadic.coe_real_add]))

/-- **`sub` rounds to odd**, under the conditions of `add_eq`. -/
theorem sub_eq (hodd : ¬ F.IsUndefined .toOdd) (hrep : Format.BoundRep F.toFormat) {F₁ F₂ : Format}
    (hF : (Format.opAdd F₁ F₂).b ≤ F.b) {x y : Dyadic} (hx : x ∈ F) (hy : y ∈ F)
    (hx₁ : x ∈ F₁) (hy₂ : y ∈ F₂) :
    sub F S O (.finite x) (.finite y) = .finite (rndUnbounded F .toOdd ((x : ℝ) - y) hodd) := by
  have := add_eq (S := S) (O := O) hodd hrep hF hx (F.neg_mem hy) hx₁ (Format.neg_mem hy₂)
  rwa [Dyadic.coe_real_neg, ← sub_eq_add_neg] at this

/-! ## `mul` -/

/-- `mul` rounds to odd when `x × y` is within `F`'s representable bound and a
multiple of its minimum quantum. -/
theorem mul_eq_of_boundOK (hodd : ¬ F.IsUndefined .toOdd) (hrep : Format.BoundRep F.toFormat)
    {x y : Dyadic}
    (hb : Format.boundOK F.b (x * y)) (hq : Dyadic.quantumAtLeast F.exp (x * y)) :
    mul F S O (.finite x) (.finite y) = .finite (rndUnbounded F .toOdd ((x : ℝ) * y) hodd) := by
  have hrn := not_isUndefined_nearest hodd
  have hov : ∀ {u : ℝ}, |u| ≤ |((x * y : Dyadic) : ℝ)| → ¬ Overflows F (.nearest .toEven) u :=
    not_overflows_of_boundOK hrn hrep hb
  set p := rndUnbounded F (.nearest .toEven) ((x * y : Dyadic) : ℝ) hrn
  have hs : RoundsFinite F.unbounded (.nearest .toEven) ((x * y : Dyadic) : ℝ) p :=
    rndUnbounded_satisfies _ _ _ _
  have hprod : roundNE F S O (WithSpecial.finite x * .finite y).toReal = .finite p := by
    rw [show (.finite x * .finite y : WithSpecial Dyadic) = .finite (x * y) from rfl,
      roundNE_toReal hrn, if_pos]
    by_contra hnb
    exact hov le_rfl ⟨p, hs, hnb⟩
  -- The error `xy − p` is on the minimum quantum, so its rounding keeps its sign.
  set e := rndUnbounded F (.nearest .toEven) ((x * y - p : Dyadic) : ℝ) hrn
  have he : RoundsFinite F.unbounded (.nearest .toEven) ((x * y - p : Dyadic) : ℝ) e :=
    rndUnbounded_satisfies _ _ _ _
  have herr : roundNE F S O (WithSpecial.finite x * .finite y + -.finite p).toReal = .finite e := by
    rw [show (.finite x * .finite y + -.finite p : WithSpecial Dyadic) = .finite (x * y - p) by
        rw [sub_eq_add_neg]; rfl,
      roundNE_toReal hrn, if_pos]
    by_contra hnb
    refine hov ?_ ⟨e, he, hnb⟩
    have := hs.abs_sub_le F.unbounded.zero_mem
    rwa [Dyadic.coe_real_zero, sub_zero, ← Dyadic.coe_real_sub] at this
  have hsign := he.sign_eq (Dyadic.quantumAtLeast_sub hq hs.1.2.1)
  simp only [mul, twoProd]
  rw [hprod, herr, ← Dyadic.coe_real_mul]
  exact roundFinalize_eq hodd hs.isFaithfulRound (by rwa [← Dyadic.coe_real_sub])

/-- **`mul` rounds to odd**: for `x ∈ F₁` and `y ∈ F₂` whose inferred product format
`F₁ ⊗ F₂` stays within `F`'s bound and has an exponent at least `F`'s
minimum, `mul` returns the round-to-odd product. -/
theorem mul_eq (hodd : ¬ F.IsUndefined .toOdd) (hrep : Format.BoundRep F.toFormat) {F₁ F₂ : Format}
    (hF : (Format.opMul F₁ F₂).b ≤ F.b) (hexp : F.exp ≤ (Format.opMul F₁ F₂).exp)
    {x y : Dyadic} (hx₁ : x ∈ F₁) (hy₂ : y ∈ F₂) :
    mul F S O (.finite x) (.finite y) = .finite (rndUnbounded F .toOdd ((x : ℝ) * y) hodd) := by
  have hprod : x * y ∈ Format.opMul F₁ F₂ := Format.mul_subset_finite F₁ F₂ ⟨x, hx₁, y, hy₂, rfl⟩
  exact mul_eq_of_boundOK hodd hrep (Format.boundOK_mono hF hprod.2.2)
    (Dyadic.quantumAtLeast_anti hexp hprod.2.1)

/-! ## `sqrt` -/

/-- `sqrt` rounds to odd for `x ≥ 2^e₁`, under the conditions of `sqrt_eq`. -/
theorem sqrt_eq_of_le (hodd : ¬ F.IsUndefined .toOdd) (hrep : Format.BoundRep F.toFormat) {p : ℕ}
    (hp : F.p = p) (hp2 : 2 ≤ p) {emin : ℤ} (hemin : F.exp = emin)
    (h9 : Format.boundOK F.b 9) {e₁ : ℤ} (hlo₁ : emin + 2 * p - 1 ≤ e₁)
    (hlo₂ : 2 * emin + 4 * p ≤ e₁) {x : Dyadic} (hx : x ∈ F) (hxe : (2 : ℝ) ^ e₁ ≤ x) :
    sqrt F S O (.finite x) = .finite (rndUnbounded F .toOdd (Real.sqrt x) hodd) := by
  have hrn := not_isUndefined_nearest hodd
  have hxF := mem_unbounded_of_mem hx
  have hx0 : (0 : ℝ) < x := (zpow_pos two_pos _).trans_le hxe
  have h9r : ((9 : Dyadic) : ℝ) = 9 := rfl
  -- Every intermediate value is at most `x` or `9`, so none overflows.
  have hbd : ∀ {z : Dyadic}, |(z : ℝ)| ≤ x ∨ |(z : ℝ)| ≤ 9 → Format.boundOK F.b z := by
    rintro z (hz | hz)
    · exact boundOK_of_abs_le (by rwa [abs_of_pos hx0]) hx.2.2
    · exact boundOK_of_abs_le (by rwa [h9r, abs_of_pos (by norm_num : (0 : ℝ) < 9)]) h9
  have hround : ∀ {u : ℝ}, |u| ≤ x ∨ |u| ≤ 9 →
      roundNE F S O (WithSpecial.finite u) = .finite (rndUnbounded F (.nearest .toEven) u hrn) := by
    intro u hu
    rw [roundNE_finite hrn, if_pos]
    by_contra hnb
    refine (hu.elim (fun hu => not_overflows_of_boundOK hrn hrep hx.2.2
      (by rwa [abs_of_pos hx0])) fun hu => not_overflows_of_boundOK hrn hrep h9
      (by rwa [h9r, abs_of_pos (by norm_num : (0 : ℝ) < 9)]))
      ⟨_, rndUnbounded_satisfies _ _ _ _, hnb⟩
  -- `v = √x ≥ 2^k` for `k = ⌊e₁/2⌋`, far above the subnormal range.
  set v := Real.sqrt x with hv
  have hv0 : 0 < v := Real.sqrt_pos.mpr hx0
  have hvv : v * v = x := Real.mul_self_sqrt hx0.le
  set k := e₁ / 2 with hk_def
  have hk : 2 * k ≤ e₁ ∧ e₁ ≤ 2 * k + 1 := by omega
  have hvk : (2 : ℝ) ^ k ≤ v := by
    rw [← Real.sqrt_sq (zpow_pos two_pos k).le]
    refine Real.sqrt_le_sqrt ?_
    rw [sq, ← zpow_add₀ two_ne_zero]
    exact (zpow_le_zpow_right₀ one_le_two (by omega)).trans hxe
  have hlogv : k ≤ Int.log 2 v := (Int.zpow_le_iff_le_log one_lt_two hv0).mp (by exact_mod_cast hvk)
  have hvx : v ≤ x ∨ v ≤ 9 := by
    rcases le_total 1 v with h1 | h1
    · left; nlinarith
    · right; linarith
  -- `r1`, the rounded `√x`, is within `2^(−p)·v` of `v`.
  set r1 := rndUnbounded F (.nearest .toEven) v hrn
  have hs1 : RoundsFinite F.unbounded (.nearest .toEven) v r1 := rndUnbounded_satisfies _ _ _ _
  have hr1 : roundNE F S O (WithSpecial.finite v) = .finite r1 := hround (by rwa [abs_of_pos hv0])
  have hk_mem : Dyadic.ofIntZpow 1 k ∈ F.unbounded :=
    F.zpow_mem_unbounded (by rw [hemin]; exact_mod_cast (by omega : emin ≤ k))
  have h2k : ((Dyadic.ofIntZpow 1 k : Dyadic) : ℝ) = 2 ^ k := by
    rw [Dyadic.coe_ofIntZpow]; simp
  obtain ⟨hr1k, hr1s⟩ := hs1.le_abs hrn hk_mem (by rw [h2k]; exact zpow_pos two_pos k)
    (by rwa [h2k, abs_of_pos hv0])
  have hr10 : (0 : ℝ) < r1 := by
    rw [sign_pos hv0, sign_eq_one_iff] at hr1s; exact hr1s
  rw [h2k, abs_of_pos hr10] at hr1k
  have hlogr1 : k ≤ Int.log 2 (r1 : ℝ) :=
    (Int.zpow_le_iff_le_log one_lt_two hr10).mp (by exact_mod_cast hr1k)
  have hrel : |(r1 : ℝ) - v| ≤ 2 ^ (-(p : ℤ)) * v := by
    have := hs1.abs_sub_le_mul hp hv0.ne'
      (by rw [hemin, abs_of_pos hv0]; exact_mod_cast (by omega : emin ≤ Int.log 2 v + 1 - p))
    rwa [abs_of_pos hv0] at this
  have hδ : (2 : ℝ) ^ (-(p : ℤ)) * v ≤ v / 4 := by
    have h4 : (2 : ℝ) ^ (-(p : ℤ)) ≤ 1 / 4 :=
      (zpow_le_zpow_right₀ one_le_two (by omega : -(p : ℤ) ≤ -2)).trans (by norm_num)
    linarith [mul_le_mul_of_nonneg_right h4 hv0.le]
  have hr1lo : 3 / 4 * v ≤ r1 := by linarith [(abs_le.mp hrel).1]
  have hr1hi : (r1 : ℝ) ≤ 5 / 4 * v := by linarith [(abs_le.mp hrel).2]
  -- `x` lies on the grid of `r1²`, so `x − r1²` is a multiple of `2^(2c₁) ≥ 2^emin`.
  set c₁ := F.canonicalExp r1 with hc₁_def
  have hc₁ : c₁ = Int.log 2 (r1 : ℝ) + 1 - p := by
    have hn : emin ≤ Int.log 2 (r1 : ℝ) + 1 - p := by omega
    rw [hc₁_def, canonicalExp_closed hp hr10.ne'
      (by rw [hemin, abs_of_pos hr10]; exact_mod_cast hn), abs_of_pos hr10]
  obtain ⟨m₁, hm₁⟩ := F.exists_mul_zpow_canonicalExp hs1.1
  rw [← hc₁_def] at hm₁
  have hlog2 : 2 * Int.log 2 (r1 : ℝ) ≤ Int.log 2 (x : ℝ) + 1 := by
    have h1 : (2 : ℝ) ^ (2 * Int.log 2 (r1 : ℝ)) ≤ r1 * r1 := by
      rw [two_mul, zpow_add₀ two_ne_zero]
      have := Int.zpow_log_le_self one_lt_two hr10
      exact mul_le_mul (by exact_mod_cast this) (by exact_mod_cast this) (zpow_pos two_pos _).le
        hr10.le
    have h2 : (r1 : ℝ) * r1 < 2 ^ (Int.log 2 (x : ℝ) + 2) := by
      have := Int.lt_zpow_succ_log_self one_lt_two (x : ℝ)
      rw [show Int.log 2 (x : ℝ) + 2 = Int.log 2 (x : ℝ) + 1 + 1 by ring, zpow_add_one₀ two_ne_zero]
      push_cast at this
      nlinarith
    have := (zpow_lt_zpow_iff_right₀ one_lt_two).mp (h1.trans_lt h2)
    omega
  have hcx : 2 * c₁ ≤ F.canonicalExp x := by
    have := F.log_sub_p_le_canonicalExp hx0.ne' hp
    rw [abs_of_pos hx0] at this
    omega
  obtain ⟨mx, hmx⟩ : ∃ m : ℤ, (x : ℝ) = m * 2 ^ (2 * c₁) := by
    obtain ⟨m, hm⟩ := F.exists_mul_zpow_canonicalExp hxF
    exact ⟨_, hm.trans (two_zpow_shift m hcx)⟩
  have h2c : (2 : ℝ) ^ (2 * c₁) = 2 ^ c₁ * 2 ^ c₁ := by rw [two_mul, zpow_add₀ two_ne_zero]
  set ρ : Dyadic := x - r1 * r1 with hρ_def
  have hρ : (ρ : ℝ) = ((mx - m₁ * m₁ : ℤ) : ℝ) * 2 ^ (2 * c₁) := by
    rw [hρ_def, Dyadic.coe_real_sub, Dyadic.coe_real_mul, hmx, hm₁, h2c]; push_cast; ring
  have hc₁e : emin ≤ 2 * c₁ := by omega
  have hgrid : Dyadic.quantumAtLeast F.exp ρ := by
    rw [hemin]
    exact (Dyadic.quantumAtLeast_coe_real emin ρ).mpr ⟨_, hρ.trans (two_zpow_shift _ hc₁e)⟩
  have hρvr : (ρ : ℝ) = (v - r1) * (v + r1) := by
    rw [hρ_def, Dyadic.coe_real_sub, Dyadic.coe_real_mul, ← hvv]; ring
  have hρx : |(ρ : ℝ)| ≤ x := by
    rw [hρvr, abs_mul, abs_of_pos (by linarith : 0 < v + r1), ← hvv]
    nlinarith [abs_nonneg ((r1 : ℝ) - v), abs_sub_comm (r1 : ℝ) v]
  -- `n`, the rounded `fma(−r1, r1, x)`, has the sign of `x − r1²`.
  set n := rndUnbounded F (.nearest .toEven) ρ hrn
  have hsn : RoundsFinite F.unbounded (.nearest .toEven) ρ n := rndUnbounded_satisfies _ _ _ _
  have hn : roundNE F S O (-WithSpecial.finite r1 * .finite r1 + .finite x).toReal = .finite n := by
    rw [show (-.finite r1 * .finite r1 + .finite x : WithSpecial Dyadic) = .finite ρ from
      congrArg WithSpecial.finite (by rw [hρ_def]; ring)]
    exact hround (.inl hρx)
  have hsn_sign := hsn.sign_eq hgrid
  have hnx : |(n : ℝ)| ≤ x := hsn.abs_le hrn hxF hρx
  -- `d = 2·r1` is exact.
  have hd : roundNE F S O (WithSpecial.finite (2 : Dyadic) * .finite r1).toReal =
      .finite (2 * r1) := by
    refine round_of_mem hrn (two_mul_mem hs1.1) (hbd ?_)
    rw [Dyadic.coe_real_mul, show ((2 : Dyadic) : ℝ) = 2 from rfl, abs_of_pos (by linarith)]
    rcases le_total 9 (x : ℝ) with h | h
    · left; nlinarith
    · right; nlinarith
  -- `r2`, the rounded `n / d`, keeps `n`'s sign: `|n / d| ≥ 2^emin` unless `n = 0`.
  have h2r1 : ((2 * r1 : Dyadic) : ℝ) = 2 * r1 := by
    rw [Dyadic.coe_real_mul]; rfl
  set t : ℝ := (n : ℝ) / (2 * r1) with ht_def
  have hdiv : divExact (.finite n) (.finite (2 * r1)) = .finite t := by
    simp only [divExact, h2r1, if_neg (by linarith : (2 : ℝ) * r1 ≠ 0)]
    rfl
  have htv : |t| ≤ v := by
    rw [ht_def, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * r1), div_le_iff₀ (by linarith)]
    nlinarith
  set r2 := rndUnbounded F (.nearest .toEven) t hrn
  have hs2 : RoundsFinite F.unbounded (.nearest .toEven) t r2 := rndUnbounded_satisfies _ _ _ _
  have hr2 : roundNE F S O (WithSpecial.finite t) = .finite r2 :=
    hround (hvx.imp htv.trans htv.trans)
  have hsign : SignType.sign (r2 : ℝ) = SignType.sign (v - r1) := by
    have hvr : SignType.sign (v - r1) = SignType.sign (ρ : ℝ) := by
      rw [hρvr]
      rcases lt_trichotomy (v - r1) 0 with h | h | h
      · rw [sign_neg h, sign_neg (mul_neg_of_neg_of_pos h (by linarith))]
      · rw [h, zero_mul]
      · rw [sign_pos h, sign_pos (mul_pos h (by linarith))]
    rw [hvr, ← hsn_sign]
    by_cases hρ0 : (ρ : ℝ) = 0
    · have hn0 : (n : ℝ) = 0 := by rwa [hρ0, sign_zero, sign_eq_zero_iff] at hsn_sign
      have ht0 : t = 0 := by rw [ht_def, hn0, zero_div]
      have hs2' : RoundsFinite F.unbounded (.nearest .toEven) 0 r2 := by rw [← ht0]; exact hs2
      rw [hn0, RoundsFinite.eq_zero_of_zero hs2', Dyadic.coe_real_zero]
    -- `|n| ≥ 2^(2c₁)`, and `2·r1 < 2^(c₁ + p + 1)`, so `|t| ≥ 2^(c₁ − p − 1) ≥ 2^emin`.
    have hmem₂ : Dyadic.ofIntZpow 1 (2 * c₁) ∈ F.unbounded :=
      F.zpow_mem_unbounded (by rw [hemin]; exact_mod_cast hc₁e)
    have hρge : (2 : ℝ) ^ (2 * c₁) ≤ |(ρ : ℝ)| := by
      rw [hρ, abs_mul, abs_of_pos (zpow_pos two_pos (2 * c₁) : (0 : ℝ) < 2 ^ (2 * c₁))]
      refine le_mul_of_one_le_left (zpow_pos two_pos _).le ?_
      have hq : (mx - m₁ * m₁ : ℤ) ≠ 0 := by
        rintro hq; rw [hρ, hq] at hρ0; simp at hρ0
      exact_mod_cast Int.one_le_abs hq
    have h2c₁ : ((Dyadic.ofIntZpow 1 (2 * c₁) : Dyadic) : ℝ) = 2 ^ (2 * c₁) := by
      rw [Dyadic.coe_ofIntZpow]; simp
    have hnge := (hsn.le_abs hrn hmem₂ (by rw [h2c₁]; exact zpow_pos two_pos _)
      (by rwa [h2c₁])).1
    rw [h2c₁] at hnge
    have hr1lt : (r1 : ℝ) < 2 ^ (c₁ + p) := by
      have := Int.lt_zpow_succ_log_self one_lt_two (r1 : ℝ)
      rw [show c₁ + p = Int.log 2 (r1 : ℝ) + 1 by omega]
      exact_mod_cast this
    have hmemₑ : Dyadic.ofIntZpow 1 emin ∈ F.unbounded :=
      F.zpow_mem_unbounded (by rw [hemin])
    have h2e : ((Dyadic.ofIntZpow 1 emin : Dyadic) : ℝ) = 2 ^ emin := by
      rw [Dyadic.coe_ofIntZpow]; simp
    have hpow : (2 : ℝ) ^ emin * 2 ^ (c₁ + p + 1) ≤ 2 ^ (2 * c₁) := by
      rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ one_le_two (by omega)
    have h2r1' : 2 * (r1 : ℝ) ≤ 2 ^ (c₁ + p + 1) := by
      rw [zpow_add_one₀ two_ne_zero]; linarith
    have hr1pos : (0 : ℝ) < 2 * r1 := by linarith
    have hte : (2 : ℝ) ^ emin ≤ |t| := by
      rw [ht_def, abs_div, abs_of_pos hr1pos, le_div_iff₀ hr1pos]
      calc (2 : ℝ) ^ emin * (2 * r1) ≤ 2 ^ emin * 2 ^ (c₁ + p + 1) :=
            mul_le_mul_of_nonneg_left h2r1' (zpow_pos two_pos _).le
        _ ≤ 2 ^ (2 * c₁) := hpow
        _ ≤ |(n : ℝ)| := hnge
    have := (hs2.le_abs hrn hmemₑ (by rw [h2e]; exact zpow_pos two_pos _) (by rwa [h2e])).2
    rw [this, ht_def]
    rcases lt_trichotomy (n : ℝ) 0 with h | h | h
    · rw [sign_neg h, sign_neg (div_neg_of_neg_of_pos h (by linarith))]
    · rw [h, zero_div]
    · rw [sign_pos h, sign_pos (div_pos h (by linarith))]
  simp only [sqrt, twoSqrt, if_neg (not_le.mpr hx0)]
  rw [hr1, hn, hd, hdiv, hr2]
  exact roundFinalize_eq hodd hs1.isFaithfulRound hsign

/-- **`sqrt` rounds to odd**: for positive `x ∈ F₁` whose format's exponent `e₁` keeps
`x` far enough above `F`'s subnormal range (`e₁ ≥ emin + 2p − 1` and
`e₁ ≥ 2·emin + 4p`), `sqrt` returns the round-to-odd square root. `F` needs
`p ≥ 2` and a bound of at least `9`. -/
theorem sqrt_eq (hodd : ¬ F.IsUndefined .toOdd) (hrep : Format.BoundRep F.toFormat) {p : ℕ}
    (hp : F.p = p) (hp2 : 2 ≤ p) {emin : ℤ} (hemin : F.exp = emin)
    (h9 : Format.boundOK F.b 9) {F₁ : Format} {e₁ : ℤ} (he₁ : F₁.exp = e₁)
    (hlo₁ : emin + 2 * p - 1 ≤ e₁) (hlo₂ : 2 * emin + 4 * p ≤ e₁) {x : Dyadic} (hx : x ∈ F)
    (hx₁ : x ∈ F₁) (hx0 : 0 < (x : ℝ)) :
    sqrt F S O (.finite x) = .finite (rndUnbounded F .toOdd (Real.sqrt x) hodd) := by
  refine sqrt_eq_of_le hodd hrep hp hp2 hemin h9 hlo₁ hlo₂ hx ?_
  obtain ⟨m, hm⟩ := (Dyadic.quantumAtLeast_coe_real e₁ x).mp (he₁ ▸ hx₁.2.1)
  have h2 : (0 : ℝ) < 2 ^ e₁ := zpow_pos two_pos e₁
  have hm0 : (0 : ℤ) < m := by exact_mod_cast pos_of_mul_pos_left (hm ▸ hx0) h2.le
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  rw [hm]
  nlinarith

/-! ## `div` -/

/-- **`div` rounds to odd**: for `x ∈ F₁` and nonzero `y ∈ F₂`, where `F₁ = A(·, e₁, B₁)`
and `F₂ = A(·, e₂, B₂)`, `div` returns the round-to-odd quotient when every nonzero
quotient is at least `2^K` (`B₂·2^K ≤ 2^e₁`) and

* `K ≥ emin + 2p − 1`: the quotient is far above the subnormal range;
* `K + e₂ ≥ emin + p − 1`: `q·y` lies on `F`'s minimum quantum;
* `B₁ ≤ 2^e₂·M` for `F`'s bound `M`: the quotient does not overflow. -/
theorem div_eq (hodd : ¬ F.IsUndefined .toOdd) (hrep : Format.BoundRep F.toFormat) {p : ℕ}
    (hp : F.p = p) {emin : ℤ} (hemin : F.exp = emin) {F₁ F₂ : Format} {e₁ e₂ K : ℤ}
    {B₁ B₂ : NonNegDyadic} (he₁ : F₁.exp = e₁) (he₂ : F₂.exp = e₂) (hb₁ : F₁.b = B₁)
    (hb₂ : F₂.b = B₂) (hK : (B₂.val : ℝ) * 2 ^ K ≤ 2 ^ e₁) (hlo : emin + 2 * p - 1 ≤ K)
    (hgrid : emin + p - 1 ≤ K + e₂)
    (hhigh : ∀ M : NonNegDyadic, F.b = M → (B₁.val : ℝ) ≤ 2 ^ e₂ * M.val)
    {x y : Dyadic} (hx : x ∈ F) (hy : y ∈ F) (hx₁ : x ∈ F₁) (hy₂ : y ∈ F₂)
    (hy0 : (y : ℝ) ≠ 0) :
    div F S O (.finite x) (.finite y) = .finite (rndUnbounded F .toOdd ((x : ℝ) / y) hodd) := by
  have hrn := not_isUndefined_nearest hodd
  have hp0 : 0 < p := F.p_pos hp
  have hxF := mem_unbounded_of_mem hx
  have hyF := mem_unbounded_of_mem hy
  have hya : 0 < |(y : ℝ)| := abs_pos.mpr hy0
  set v : ℝ := (x : ℝ) / y with hv
  have hvy : v * y = x := div_mul_cancel₀ _ hy0
  have habsv : |v| * |(y : ℝ)| = |(x : ℝ)| := by rw [← abs_mul, hvy]
  have hpow : ∀ {e : ℤ} {z : Dyadic}, Dyadic.quantumAtLeast (e : QExp) z → (z : ℝ) ≠ 0 →
      (2 : ℝ) ^ e ≤ |(z : ℝ)| := by
    intro e z hz hz0
    obtain ⟨m, hm⟩ := (Dyadic.quantumAtLeast_coe_real e z).mp hz
    have hm0 : m ≠ 0 := by rintro rfl; simp [hm] at hz0
    rw [hm, abs_mul, abs_of_pos (zpow_pos two_pos e : (0 : ℝ) < 2 ^ e)]
    exact le_mul_of_one_le_left (zpow_pos two_pos _).le (by exact_mod_cast Int.one_le_abs hm0)
  have hbound : ∀ {F : Format} {B : NonNegDyadic} {z : Dyadic}, F.b = B → z ∈ F →
      |(z : ℝ)| ≤ B.val := by
    intro F B z hb hz
    have h := hz.2.2
    rw [hb] at h
    exact abs_coe_real_le_of_boundOK h
  have hvB : |v| ≤ B₁.val / 2 ^ e₂ := by
    rw [hv, abs_div, div_le_div_iff₀ hya (zpow_pos two_pos _)]
    exact mul_le_mul (hbound hb₁ hx₁) (hpow (he₂ ▸ hy₂.2.1) hy0) (zpow_pos two_pos _).le
      ((abs_nonneg _).trans (hbound hb₁ hx₁))
  -- No intermediate value overflows: each is at most `|v|` or `|x|`.
  have hnov : ∀ {u : ℝ}, |u| ≤ |v| ∨ |u| ≤ |(x : ℝ)| → ¬ Overflows F (.nearest .toEven) u := by
    rintro u (hu | hu)
    · cases hb : F.b using Bound.recTopCoe with
      | top => rintro ⟨_, -, hnb⟩; exact hnb (by rw [hb]; trivial)
      | coe M =>
        have hM0 : (0 : ℝ) ≤ M.val := by exact_mod_cast M.2
        refine not_overflows_of_boundOK hrn hrep (z := M.val)
          (by rw [hb]; exact boundOK_coe_of_abs_le (abs_of_nonneg hM0).le) ?_
        rw [abs_of_nonneg hM0]
        exact hu.trans (hvB.trans ((div_le_iff₀ (zpow_pos two_pos _)).mpr
          (by rw [mul_comm]; exact hhigh M hb)))
    · exact not_overflows_of_boundOK hrn hrep hx.2.2 hu
  have hround : ∀ {u : ℝ}, |u| ≤ |v| ∨ |u| ≤ |(x : ℝ)| →
      roundNE F S O (WithSpecial.finite u) = .finite (rndUnbounded F (.nearest .toEven) u hrn) := by
    intro u hu
    rw [roundNE_finite hrn, if_pos]
    by_contra hnb
    exact hnov hu ⟨_, rndUnbounded_satisfies _ _ _ _, hnb⟩
  -- `q`, the rounded `x / y`.
  set q := rndUnbounded F (.nearest .toEven) v hrn
  have hsq : RoundsFinite F.unbounded (.nearest .toEven) v q := rndUnbounded_satisfies _ _ _ _
  have hq : roundNE F S O (divExact (.finite x) (.finite y)) = .finite q := by
    rw [show divExact (.finite x) (.finite y) = .finite v by simp only [divExact, if_neg hy0]; rfl]
    exact hround (.inl le_rfl)
  -- `f`, the rounded `fma(q, y, −x)`, rounds `ρ = q·y − x = (q − v)·y`.
  set ρ : Dyadic := q * y - x with hρ_def
  have hρv : (ρ : ℝ) = (q - v) * y := by
    rw [hρ_def, Dyadic.coe_real_sub, Dyadic.coe_real_mul, ← hvy]; ring
  have hρx : |(ρ : ℝ)| ≤ |(x : ℝ)| := by
    have := hsq.abs_sub_le F.unbounded.zero_mem
    rw [Dyadic.coe_real_zero, sub_zero] at this
    rw [hρv, abs_mul, ← habsv, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  set f := rndUnbounded F (.nearest .toEven) ρ hrn
  have hsf : RoundsFinite F.unbounded (.nearest .toEven) ρ f := rndUnbounded_satisfies _ _ _ _
  have hf : roundNE F S O (WithSpecial.finite q * .finite y + -.finite x).toReal = .finite f := by
    rw [show (.finite q * .finite y + -.finite x : WithSpecial Dyadic) = .finite ρ from
      congrArg WithSpecial.finite (by rw [hρ_def]; ring)]
    exact hround (.inr hρx)
  have hfx : |(f : ℝ)| ≤ |(x : ℝ)| := by
    rcases le_total 0 (x : ℝ) with h | h
    · rw [abs_of_nonneg h] at hρx ⊢
      exact hsf.abs_le hrn hxF hρx
    · rw [abs_of_nonpos h] at hρx ⊢
      have := hsf.abs_le hrn (F.unbounded.neg_mem hxF) (by rwa [Dyadic.coe_real_neg])
      rwa [Dyadic.coe_real_neg] at this
  -- `r`, the rounded `−f / y`.
  set t : ℝ := ((-f : Dyadic) : ℝ) / y with ht_def
  have hdiv : divExact (-.finite f) (.finite y) = .finite t := by
    change divExact (.finite (-f)) (.finite y) = _
    simp only [divExact, if_neg hy0]
    rfl
  have htv : |t| ≤ |v| := by
    rw [ht_def, abs_div, Dyadic.coe_real_neg, abs_neg, hv, abs_div]
    exact div_le_div_of_nonneg_right hfx hya.le
  set r := rndUnbounded F (.nearest .toEven) t hrn
  have hsr : RoundsFinite F.unbounded (.nearest .toEven) t r := rndUnbounded_satisfies _ _ _ _
  have hr : roundNE F S O (WithSpecial.finite t) = .finite r := hround (.inl htv)
  have hvq : v - q = (ρ : ℝ) * -(y : ℝ)⁻¹ := by
    rw [hρv]; field_simp; ring
  have htf : t = (f : ℝ) * -(y : ℝ)⁻¹ := by
    rw [ht_def, Dyadic.coe_real_neg]; ring
  have hsign : SignType.sign (r : ℝ) = SignType.sign (v - q) := by
    by_cases hρ0 : (ρ : ℝ) = 0
    · have hf0 : (f : ℝ) = 0 := by
        have : RoundsFinite F.unbounded (.nearest .toEven) 0 f := by rw [← hρ0]; exact hsf
        rw [RoundsFinite.eq_zero_of_zero this, Dyadic.coe_real_zero]
      have ht0 : t = 0 := by rw [htf, hf0, zero_mul]
      have : RoundsFinite F.unbounded (.nearest .toEven) 0 r := by rw [← ht0]; exact hsr
      rw [RoundsFinite.eq_zero_of_zero this, Dyadic.coe_real_zero, hvq, hρ0, zero_mul]
    -- `ρ ≠ 0` forces `x ≠ 0`, so `|v| ≥ 2^K` and `q` is far above the subnormal range.
    have hx0 : (x : ℝ) ≠ 0 := by
      intro hx0
      have hv0 : v = 0 := by rw [hv, hx0, zero_div]
      have : RoundsFinite F.unbounded (.nearest .toEven) 0 q := by rw [← hv0]; exact hsq
      exact hρ0 (by rw [hρv, RoundsFinite.eq_zero_of_zero this, hv0]; simp)
    have hvK : (2 : ℝ) ^ K ≤ |v| := by
      rw [hv, abs_div, le_div_iff₀ hya]
      calc (2 : ℝ) ^ K * |(y : ℝ)| ≤ 2 ^ K * B₂.val :=
            mul_le_mul_of_nonneg_left (hbound hb₂ hy₂) (zpow_pos two_pos _).le
        _ = B₂.val * 2 ^ K := mul_comm _ _
        _ ≤ 2 ^ e₁ := hK
        _ ≤ |(x : ℝ)| := hpow (he₁ ▸ hx₁.2.1) hx0
    have h2z : ∀ j : ℤ, ((Dyadic.ofIntZpow 1 j : Dyadic) : ℝ) = 2 ^ j := fun j => by
      rw [Dyadic.coe_ofIntZpow]; simp
    have hzmem : ∀ {j : ℤ}, emin ≤ j → Dyadic.ofIntZpow 1 j ∈ F.unbounded := fun hj =>
      F.zpow_mem_unbounded (by rw [hemin]; exact_mod_cast hj)
    have hqK := (hsq.le_abs hrn (hzmem (by omega : emin ≤ K))
      (by rw [h2z]; exact zpow_pos two_pos _)
      (by rwa [h2z])).1
    rw [h2z] at hqK
    have hq0 : (q : ℝ) ≠ 0 := fun h => by
      rw [h, abs_zero] at hqK; linarith [zpow_pos (two_pos (α := ℝ)) K]
    have hcq : K + 1 - p ≤ F.canonicalExp q := by
      have h1 := F.log_sub_p_le_canonicalExp hq0 hp
      have h2 : K ≤ Int.log 2 |(q : ℝ)| :=
        (Int.zpow_le_iff_le_log one_lt_two (abs_pos.mpr hq0)).mp (by exact_mod_cast hqK)
      omega
    -- `ρ` lies on the minimum quantum, so `f` has its sign.
    set cx := F.canonicalExp x with hcx_def
    set cy := F.canonicalExp y with hcy_def
    set cq := F.canonicalExp q with hcq_def
    obtain ⟨mq, hmq⟩ := F.exists_mul_zpow_canonicalExp hsq.1
    obtain ⟨my, hmy⟩ := (Dyadic.quantumAtLeast_coe_real e₂ y).mp (he₂ ▸ hy₂.2.1)
    obtain ⟨mx', hmx'⟩ := F.exists_mul_zpow_canonicalExp hxF
    obtain ⟨my', hmy'⟩ := F.exists_mul_zpow_canonicalExp hyF
    rw [← hcq_def] at hmq
    rw [← hcx_def] at hmx'
    rw [← hcy_def] at hmy'
    have hqy : ((q * y : Dyadic) : ℝ) = ((mq * my : ℤ) : ℝ) * 2 ^ (cq + e₂) := by
      rw [Dyadic.coe_real_mul, hmq, hmy, zpow_add₀ two_ne_zero]; push_cast; ring
    have hqy' : ((q * y : Dyadic) : ℝ) = ((mq * my' : ℤ) : ℝ) * 2 ^ (cq + cy) := by
      rw [Dyadic.coe_real_mul, hmq, hmy', zpow_add₀ two_ne_zero]; push_cast; ring
    -- `ρ` lies on the minimum quantum, so `f` has its sign.
    have hgridρ : Dyadic.quantumAtLeast F.exp ρ := by
      rw [hemin, hρ_def]
      exact Dyadic.quantumAtLeast_sub ((Dyadic.quantumAtLeast_coe_real emin _).mpr
        ⟨_, hqy.trans (two_zpow_shift (mq * my) (by omega : emin ≤ cq + e₂))⟩) (hemin ▸ hx.2.1)
    have hsignf := hsf.sign_eq hgridρ
    -- `|ρ| ≥ 2^G` for `G = min(cexp x, cexp q + cexp y)`, and `2^G ≥ 2^emin·|y|`.
    set G := min cx (cq + cy)
    have hρG : ∃ m : ℤ, (ρ : ℝ) = m * 2 ^ G := by
      obtain ⟨a, ha⟩ : ∃ a : ℤ, (x : ℝ) = a * 2 ^ G :=
        ⟨_, hmx'.trans (two_zpow_shift mx' (min_le_left _ _))⟩
      obtain ⟨b, hb⟩ : ∃ b : ℤ, ((q * y : Dyadic) : ℝ) = b * 2 ^ G :=
        ⟨_, hqy'.trans (two_zpow_shift (mq * my') (min_le_right _ _))⟩
      exact ⟨b - a, by rw [hρ_def, Dyadic.coe_real_sub, hb, ha]; push_cast; ring⟩
    have hlt : ∀ {z : ℝ} {m : ℤ} {c' : ℤ}, z ≠ 0 → z = m * 2 ^ c' → |m| < (2 : ℤ) ^ p →
        |z| < 2 ^ (c' + p) := by
      intro z m c' _ hz hm
      have hm' : |(m : ℝ)| < 2 ^ p := by exact_mod_cast hm
      rw [hz, abs_mul, abs_of_pos (zpow_pos two_pos c' : (0 : ℝ) < 2 ^ c'),
        zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]
      exact mul_lt_mul_of_pos_left hm' (zpow_pos two_pos _)
    have hyp : |(y : ℝ)| < 2 ^ (cy + p) :=
      hlt hy0 hmy' (F.abs_lt_of_mul_zpow_canonicalExp hp hy0 (hcy_def ▸ hmy'))
    have hxp : |(x : ℝ)| < 2 ^ (cx + p) :=
      hlt hx0 hmx' (F.abs_lt_of_mul_zpow_canonicalExp hp hx0 (hcx_def ▸ hmx'))
    have hGy : (2 : ℝ) ^ emin * |(y : ℝ)| ≤ 2 ^ G := by
      rcases min_choice cx (cq + cy) with h | h
      · -- `2^cexp x > |x|·2^(−p) = |v|·|y|·2^(−p) ≥ 2^(K−p)·|y|`.
        rw [show G = cx from h]
        have h1 : (2 : ℝ) ^ emin * |(y : ℝ)| ≤ 2 ^ (K - p) * |(y : ℝ)| :=
          mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) (abs_nonneg _)
        have h2 : (2 : ℝ) ^ (K - p) * |(y : ℝ)| ≤ |(x : ℝ)| * 2 ^ (-(p : ℤ)) := by
          rw [← habsv, sub_eq_add_neg, zpow_add₀ two_ne_zero]
          have h0 : (0 : ℝ) ≤ 2 ^ (-(p : ℤ)) * |(y : ℝ)| :=
            mul_nonneg (zpow_pos two_pos _).le (abs_nonneg _)
          calc (2 : ℝ) ^ K * 2 ^ (-(p : ℤ)) * |(y : ℝ)| = 2 ^ K * (2 ^ (-(p : ℤ)) * |(y : ℝ)|) := by
                ring
            _ ≤ |v| * (2 ^ (-(p : ℤ)) * |(y : ℝ)|) := mul_le_mul_of_nonneg_right hvK h0
            _ = |v| * |(y : ℝ)| * 2 ^ (-(p : ℤ)) := by ring
        have h3 : |(x : ℝ)| * 2 ^ (-(p : ℤ)) ≤ 2 ^ cx := by
          rw [← le_div_iff₀ (zpow_pos two_pos _), div_eq_mul_inv, ← zpow_neg, neg_neg,
            ← zpow_add₀ two_ne_zero]
          exact hxp.le
        linarith
      · rw [show G = cq + cy from h]
        calc (2 : ℝ) ^ emin * |(y : ℝ)| ≤ 2 ^ emin * 2 ^ (cy + p) :=
              mul_le_mul_of_nonneg_left hyp.le (zpow_pos two_pos _).le
          _ = 2 ^ (emin + p + cy) := by
              rw [← zpow_add₀ two_ne_zero]; congr 1; ring
          _ ≤ 2 ^ (cq + cy) :=
              zpow_le_zpow_right₀ one_le_two (by omega)
    -- `|f| ≥ 2^⌊log₂|ρ|⌋ ≥ 2^G`, so `|t| = |f|/|y| ≥ 2^emin` and `r` has `t`'s sign.
    have hρa : 0 < |(ρ : ℝ)| := abs_pos.mpr hρ0
    set L := Int.log 2 |(ρ : ℝ)|
    have hL : (2 : ℝ) ^ L ≤ |(ρ : ℝ)| := Int.zpow_log_le_self one_lt_two hρa
    have hLe : emin ≤ L := (Int.zpow_le_iff_le_log one_lt_two hρa).mp
      (by exact_mod_cast hpow (hemin ▸ hgridρ) hρ0)
    have hLG : G ≤ L := by
      obtain ⟨m, hm⟩ := hρG
      refine (Int.zpow_le_iff_le_log one_lt_two hρa).mp ?_
      have hm0 : m ≠ 0 := by rintro rfl; simp [hm] at hρ0
      rw [hm, abs_mul, abs_of_pos (zpow_pos two_pos G : (0 : ℝ) < 2 ^ G)]
      exact le_mul_of_one_le_left (zpow_pos (two_pos (α := ℝ)) G).le
        (by exact_mod_cast Int.one_le_abs hm0)
    have hfL := (hsf.le_abs hrn (hzmem hLe) (by rw [h2z]; exact zpow_pos two_pos _)
      (by rwa [h2z])).1
    rw [h2z] at hfL
    have hte : (2 : ℝ) ^ emin ≤ |t| := by
      rw [htf, abs_mul, abs_neg, abs_inv, ← div_eq_mul_inv, le_div_iff₀ hya]
      exact hGy.trans ((zpow_le_zpow_right₀ one_le_two hLG).trans hfL)
    rw [(hsr.le_abs hrn (hzmem le_rfl) (by rw [h2z]; exact zpow_pos two_pos _)
      (by rwa [h2z])).2, htf, hvq, sign_mul, sign_mul, hsignf]
  simp only [div, twoDiv, if_neg hy0]
  rw [hq, hf, hdiv, hr]
  exact roundFinalize_eq hodd hsq.isFaithfulRound hsign

/-! ## `fma` -/

/-- `fma` rounds to odd when `x × y` lies on `F`'s minimum quantum and `|x × y| + |z| ≤ M`
for a value `M` of `F` within its bound. -/
theorem fma_eq_of_le (hodd : ¬ F.IsUndefined .toOdd) {p : ℕ} (hp : F.p = p) {emin : ℤ}
    (hemin : F.exp = emin) {x y z M : Dyadic} (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F)
    (hq : Dyadic.quantumAtLeast (emin : QExp) (x * y)) (hM : M ∈ F.unbounded)
    (hMb : ∀ d : Dyadic, |(d : ℝ)| ≤ M → Format.boundOK F.b d)
    (hT : |((x * y : Dyadic) : ℝ)| + |(z : ℝ)| ≤ M) :
    fma F S O (.finite x) (.finite y) (.finite z) =
      .finite (rndUnbounded F .toOdd ((x : ℝ) * y + z) hodd) := by
  have hrn := not_isUndefined_nearest hodd
  set P : Dyadic := x * y with hP
  have hP0 := abs_nonneg (P : ℝ)
  have hz0 := abs_nonneg (z : ℝ)
  -- A nearest rounding of `|t| ≤ M` is at most `M`, so within bound.
  have hbdr : ∀ {t : ℝ} {r : Dyadic}, |t| ≤ M →
      RoundsFinite F.unbounded (.nearest .toEven) t r → Format.boundOK F.b r :=
    fun ht hr => hMb _ (hr.abs_le hrn hM ht)
  have hnov : ∀ {t : ℝ}, |t| ≤ M → ¬ Overflows F (.nearest .toEven) t :=
    fun ht ⟨_, hr, hnb⟩ => hnb (hbdr ht hr)
  have hround : ∀ {t : ℝ}, |t| ≤ M →
      roundNE F S O (.finite t) = .finite (rndUnbounded F (.nearest .toEven) t hrn) := by
    intro t ht
    rw [roundNE_finite hrn, if_pos (hbdr ht (rndUnbounded_satisfies _ _ _ _))]
  have hmemF : ∀ {t : ℝ} {r : Dyadic}, |t| ≤ M →
      RoundsFinite F.unbounded (.nearest .toEven) t r → r ∈ F :=
    fun ht hr => mem_of_mem_unbounded_of_boundOK hr.1 (hbdr ht hr)
  have hulp : ∀ t : ℝ, ulp F t = 2 ^ F.canonicalExp t := fun t =>
    ulp_eq_zpow_of F (by simp [hemin])
  -- `r1 = RN(xy + z)`.
  set v : Dyadic := P + z with hv_def
  have hv : |(v : ℝ)| ≤ M := by
    rw [hv_def, Dyadic.coe_real_add]; exact (abs_add_le _ _).trans hT
  set r1 := rndUnbounded F (.nearest .toEven) (v : ℝ) hrn
  have hsr1 : RoundsFinite F.unbounded (.nearest .toEven) (v : ℝ) r1 :=
    rndUnbounded_satisfies _ _ _ _
  have hr1 : roundNE F S O (WithSpecial.finite x * .finite y + .finite z).toReal = .finite r1 :=
    hround hv
  -- `two_prod`: `u1 = RN(xy)` and its error `u2 = xy − u1`, exact on the minimum quantum.
  set u1 := rndUnbounded F (.nearest .toEven) (P : ℝ) hrn
  have hsu1 : RoundsFinite F.unbounded (.nearest .toEven) (P : ℝ) u1 :=
    rndUnbounded_satisfies _ _ _ _
  set u2 : Dyadic := P - u1 with hu2_def
  have hu2F : u2 ∈ F.unbounded :=
    hsu1.mul_sub_mem hp hemin (mem_unbounded_of_mem hx) (mem_unbounded_of_mem hy) hq
  have hu2P : |(u2 : ℝ)| ≤ |(P : ℝ)| := by
    have := hsu1.abs_sub_le F.unbounded.zero_mem
    rwa [Dyadic.coe_real_zero, sub_zero, ← Dyadic.coe_real_sub] at this
  have hu2b : Format.boundOK F.b u2 := hMb _ (by linarith)
  have hPM : |(P : ℝ)| ≤ M := by linarith
  have hprod : twoProd F S O (.finite x) (.finite y) = (.finite u1, .finite u2) := by
    simp only [twoProd]
    rw [show (WithSpecial.finite x * .finite y : WithSpecial Dyadic) = .finite P from rfl,
      WithSpecial.toReal_finite, hround hPM,
      show (WithSpecial.finite P + -.finite u1 : WithSpecial Dyadic) = .finite u2 from
        congrArg WithSpecial.finite (sub_eq_add_neg P u1).symm,
      round_of_mem hrn hu2F hu2b]
  -- `two_sum(z, u2)`: `α1 = RN(z + u2)` and `α2 = z + u2 − α1`.
  have hzu : |(z : ℝ) + u2| ≤ M := (abs_add_le _ _).trans (by linarith)
  set α1 := rndUnbounded F (.nearest .toEven) ((z : ℝ) + u2) hrn
  have hsα : RoundsFinite F.unbounded (.nearest .toEven) ((z : ℝ) + u2) α1 :=
    rndUnbounded_satisfies _ _ _ _
  have hα : twoSum F S O (.finite z) (.finite u2) = (.finite α1, .finite (z + u2 - α1)) :=
    twoSum_eq hrn hz (mem_of_mem_unbounded_of_boundOK hu2F hu2b) (hnov hzu)
  set α2 : Dyadic := z + u2 - α1 with hα2_def
  have hα2u : |(α2 : ℝ)| ≤ |(u2 : ℝ)| := by
    have := hsα.abs_sub_le (mem_unbounded_of_mem hz)
    rwa [show (z : ℝ) + u2 - z = u2 by ring, ← Dyadic.coe_real_add, ← Dyadic.coe_real_sub]
      at this
  -- `|α2|` is at most half a step of `xy` and of `z + u2`.
  have hα2Z : |(α2 : ℝ)| ≤ 2 ^ F.canonicalExp ((z : ℝ) + u2) / 2 := by
    have := nearest_error_le_half_ulp hsα
    rw [hulp, abs_sub_comm] at this
    rwa [hα2_def, Dyadic.coe_real_sub, Dyadic.coe_real_add]
  have hα2P : |(α2 : ℝ)| ≤ 2 ^ F.canonicalExp (P : ℝ) / 2 := by
    have := nearest_error_le_half_ulp hsu1
    rw [hulp, abs_sub_comm] at this
    have hu : |(u2 : ℝ)| = |(P : ℝ) - u1| := by rw [hu2_def, Dyadic.coe_real_sub]
    linarith
  -- `2|α2| ≤ |xy|`: a nonzero multiple of `2^emin` is at least its own step.
  have hα2M : 2 * |(α2 : ℝ)| ≤ M := by
    by_cases hP00 : (P : ℝ) = 0
    · have : (u2 : ℝ) = 0 := by
        have h0 : RoundsFinite F.unbounded (.nearest .toEven) 0 u1 := hP00 ▸ hsu1
        rw [hu2_def, Dyadic.coe_real_sub, hP00, RoundsFinite.eq_zero_of_zero h0,
          Dyadic.coe_real_zero, sub_zero]
      rw [this, abs_zero] at hα2u
      linarith [abs_nonneg (α2 : ℝ), (abs_nonneg _).trans hv]
    have hPa := abs_pos.mpr hP00
    have hPe : (2 : ℝ) ^ emin ≤ |(P : ℝ)| := by
      obtain ⟨k, hk⟩ := (Dyadic.quantumAtLeast_coe_real emin P).mp hq
      have hk0 : k ≠ 0 := by rintro rfl; simp [hk] at hP00
      rw [hk, abs_mul, abs_of_pos (zpow_pos two_pos emin : (0 : ℝ) < 2 ^ emin)]
      exact le_mul_of_one_le_left (zpow_pos two_pos _).le (by exact_mod_cast Int.one_le_abs hk0)
    have hcP : F.canonicalExp (P : ℝ) ≤ Int.log 2 |(P : ℝ)| := by
      have := (Int.zpow_le_iff_le_log one_lt_two hPa).mp (by exact_mod_cast hPe)
      exact (F.canonicalExp_le_iff hP00).mpr ⟨fun p' hp' => by
        rw [hp] at hp'; have := Nat.cast_injective hp'; subst this; have := F.p_pos hp; omega,
        fun e' he' => by rw [hemin] at he'; have := WithBot.coe_injective he'; omega⟩
    have h1 : (2 : ℝ) ^ F.canonicalExp (P : ℝ) ≤ 2 ^ Int.log 2 |(P : ℝ)| :=
      zpow_le_zpow_right₀ one_le_two hcP
    have h2 : (2 : ℝ) ^ Int.log 2 |(P : ℝ)| ≤ |(P : ℝ)| := by
      exact_mod_cast Int.zpow_log_le_self one_lt_two hPa
    linarith
  -- `w = u1 + α1 = v − α2`.
  have hwv : ((u1 + α1 : Dyadic) : ℝ) = v - α2 := by
    rw [hα2_def, hu2_def, hv_def]; push_cast; ring
  have hu1F : u1 ∈ F := hmemF hPM hsu1
  have hα1F : α1 ∈ F := hmemF hzu hsα
  have hu1M : |(u1 : ℝ)| ≤ M := hsu1.abs_le hrn hM hPM
  have hα1M : |(α1 : ℝ)| ≤ M := hsα.abs_le hrn hM hzu
  set β1 := rndUnbounded F (.nearest .toEven) ((u1 : ℝ) + α1) hrn
  have hsβ : RoundsFinite F.unbounded (.nearest .toEven) ((u1 : ℝ) + α1) β1 :=
    rndUnbounded_satisfies _ _ _ _
  -- `|β1| ≤ M`. Otherwise `u1`, `α1` share a sign and `w` passes `M` by `|α2| ≥ ½·2^cexp M`;
  -- then `u1`, `α1` reach `M`'s binade and `|w| = |u1| + |α1|` passes `M + ½·2^cexp M`.
  have hβM : |(β1 : ℝ)| ≤ M := by
    have hwM' : |(u1 : ℝ) + α1| ≤ M + |(α2 : ℝ)| := by
      rw [← Dyadic.coe_real_add, hwv]; linarith [abs_sub (v : ℝ) α2]
    by_cases hwM : |(u1 : ℝ) + α1| ≤ M
    · exact hsβ.abs_le hrn hM hwM
    push Not at hwM
    have hsame : |(u1 : ℝ) + α1| = |(u1 : ℝ)| + |(α1 : ℝ)| := by
      have hu := _root_.abs_le.mp hu1M
      have hα := _root_.abs_le.mp hα1M
      rcases le_total 0 (u1 : ℝ) with h1 | h1 <;> rcases le_total 0 (α1 : ℝ) with h2 | h2
      · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (by linarith)]
      · exfalso; exact (not_le.mpr hwM) (_root_.abs_le.mpr ⟨by linarith, by linarith⟩)
      · exfalso; exact (not_le.mpr hwM) (_root_.abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (by linarith)]; ring
    by_contra hβ
    push Not at hβ
    have hM0 : (0 : ℝ) ≤ M := (abs_nonneg _).trans hv
    have hα20 : (α2 : ℝ) ≠ 0 := fun h => by
      rw [h, abs_zero, add_zero] at hwM'; linarith
    have hzu0 : (z : ℝ) + u2 ≠ 0 := fun h => by
      have h0 : RoundsFinite F.unbounded (.nearest .toEven) 0 α1 := h ▸ hsα
      apply hα20
      rw [hα2_def, Dyadic.coe_real_sub, Dyadic.coe_real_add, h, RoundsFinite.eq_zero_of_zero h0,
        Dyadic.coe_real_zero, sub_zero]
    have hP0' : (P : ℝ) ≠ 0 := fun h => by
      have h0 : RoundsFinite F.unbounded (.nearest .toEven) 0 u1 := h ▸ hsu1
      have : (u2 : ℝ) = 0 := by
        rw [hu2_def, Dyadic.coe_real_sub, h, RoundsFinite.eq_zero_of_zero h0,
          Dyadic.coe_real_zero, sub_zero]
      rw [this, abs_zero] at hα2u
      exact hα20 (abs_eq_zero.mp (le_antisymm hα2u (abs_nonneg _)))
    have hMa : |(M : ℝ)| = M := abs_of_nonneg hM0
    set cM := F.canonicalExp (M : ℝ)
    have hcP : F.canonicalExp (P : ℝ) ≤ cM := F.canonicalExp_mono hP0' (by rw [hMa]; exact hPM)
    have hα2c : |(α2 : ℝ)| ≤ 2 ^ cM / 2 :=
      hα2P.trans (by gcongr; exact one_le_two)
    -- The value after `M` is `M + 2^cM`, so `|β1| ≥ M + 2^cM`.
    have hguard : F.exp = ⊥ → 0 < (M : ℝ) := fun h =>
      absurd (h.symm.trans hemin) WithBot.bot_ne_coe
    have hgap : (M : ℝ) + 2 ^ cM ≤ |(β1 : ℝ)| := by
      obtain ⟨g, hg, hgv⟩ : ∃ g : Dyadic, g ∈ F.unbounded ∧ (g : ℝ) = |(β1 : ℝ)| := by
        rcases le_total 0 (β1 : ℝ) with h | h
        · exact ⟨β1, hsβ.1, (abs_of_nonneg h).symm⟩
        · exact ⟨-β1, F.unbounded.neg_mem hsβ.1, by rw [Dyadic.coe_real_neg, abs_of_nonpos h]⟩
      have := next_min' hM hg hM0 hguard (by rw [hgv]; exact hβ)
      rwa [FiniteFormat.format_next_eq F hM0 hguard, Dyadic.coe_real_add, Dyadic.coe_ofIntZpow,
        Int.cast_one, one_mul, hgv] at this
    -- `β1` is no farther from `w` than `±M` is, so `2|α2| ≥ 2^cM`.
    have hclose : |((u1 : ℝ) + α1) - β1| ≤ |(u1 : ℝ) + α1| - M := by
      rcases le_total 0 ((u1 : ℝ) + α1) with h | h
      · have := hsβ.abs_sub_le hM
        rw [abs_of_nonneg h] at hwM ⊢
        rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (u1 : ℝ) + α1 - M)] at this
      · have := hsβ.abs_sub_le (F.unbounded.neg_mem hM)
        rw [abs_of_nonpos h] at hwM ⊢
        rw [Dyadic.coe_real_neg, abs_of_nonpos (by linarith : (u1 : ℝ) + α1 - -(M : ℝ) ≤ 0)]
          at this
        linarith
    have hα2big : (2 : ℝ) ^ cM ≤ 2 * |(α2 : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (β1 : ℝ) ((u1 : ℝ) + α1)
      rw [abs_sub_comm] at this
      linarith
    have hα2F : α2 ∈ F.unbounded := hsα.add_sub_mem (mem_unbounded_of_mem hz) hu2F
    rcases (F.exp_le_canonicalExp (M : ℝ) hemin).lt_or_eq with hce | hce
    · -- `cM > emin`: `xy` and `z + u2` have steps at least `2^cM`, so `u1` and `α1` reach
      -- `2^(cM + p − 1)`, and `|w| ≥ 2^(cM + p) > M + 2^(cM − 1)`.
      have hcM2 : (2 : ℝ) ^ cM = 2 * 2 ^ (cM - 1) := two_zpow_dbl cM
      have hp0 := F.p_pos hp
      have hreach : ∀ {t : ℝ} {r : Dyadic}, |(α2 : ℝ)| ≤ 2 ^ F.canonicalExp t / 2 → t ≠ 0 →
          RoundsFinite F.unbounded (.nearest .toEven) t r →
          (2 : ℝ) ^ (cM + p - 1) ≤ |(r : ℝ)| := by
        intro t r ht ht0 hr
        have hc : cM ≤ F.canonicalExp t := by
          by_contra hlt
          have : (2 : ℝ) ^ F.canonicalExp t ≤ 2 ^ (cM - 1) :=
            zpow_le_zpow_right₀ one_le_two (by omega)
          linarith
        have hlog : cM + p - 1 ≤ Int.log 2 |t| := by
          have hct := canonicalExp_expFinite hp hemin ht0
          rcases le_total (Int.log 2 |t| + 1 - p) emin with h | h
          · rw [max_eq_right h] at hct; omega
          · rw [max_eq_left h] at hct; omega
        have hlo := (zpow_le_zpow_right₀ one_le_two hlog).trans
          (Int.zpow_log_le_self one_lt_two (abs_pos.mpr ht0))
        have h2z : ((Dyadic.ofIntZpow 1 (cM + p - 1) : Dyadic) : ℝ) = 2 ^ (cM + p - 1) := by
          rw [Dyadic.coe_ofIntZpow]; simp
        have hmemk : Dyadic.ofIntZpow 1 (cM + p - 1) ∈ F.unbounded :=
          F.zpow_mem_unbounded (by rw [hemin]; exact_mod_cast (by omega : emin ≤ cM + p - 1))
        have := (hr.le_abs hrn hmemk (by rw [h2z]; exact zpow_pos two_pos _)
          (by rw [h2z]; exact_mod_cast hlo)).1
        rwa [h2z] at this
      have hu1L := hreach hα2P hP0' hsu1
      have hα1L := hreach hα2Z hzu0 hsα
      have hMne : (M : ℝ) ≠ 0 := fun h => by
        have := canonicalExp_zero F hemin
        rw [← h] at this
        omega
      obtain ⟨mM, hmM⟩ := F.exists_mul_zpow_canonicalExp hM
      have hmMp := F.abs_lt_of_mul_zpow_canonicalExp hp hMne hmM
      have hMle : (M : ℝ) ≤ 2 ^ (cM + p) - 2 ^ cM := by
        have hm1 : mM ≤ 2 ^ p - 1 := by have := le_abs_self mM; omega
        have hm1' : (mM : ℝ) ≤ 2 ^ p - 1 := by exact_mod_cast hm1
        rw [hmM, zpow_add₀ two_ne_zero, zpow_natCast]
        nlinarith [zpow_pos (two_pos (α := ℝ)) cM]
      have hsum : (2 : ℝ) ^ (cM + p) = 2 * 2 ^ (cM + p - 1) := two_zpow_dbl _
      linarith [zpow_pos (two_pos (α := ℝ)) (cM - 1)]
    · -- `cM = emin`: `α2` is a nonzero multiple of `2^emin`, more than `½·2^cM`.
      have hq2 : Dyadic.quantumAtLeast F.exp α2 := hα2F.2.1
      rw [hemin] at hq2
      obtain ⟨k, hk⟩ := (Dyadic.quantumAtLeast_coe_real emin α2).mp hq2
      have hk0 : k ≠ 0 := by rintro rfl; rw [Int.cast_zero, zero_mul] at hk; exact hα20 hk
      have hke : (2 : ℝ) ^ emin ≤ |(α2 : ℝ)| := by
        rw [hk, abs_mul, abs_of_pos (zpow_pos two_pos emin : (0 : ℝ) < 2 ^ emin)]
        exact le_mul_of_one_le_left (zpow_pos two_pos _).le (by exact_mod_cast Int.one_le_abs hk0)
      rw [hce] at hke
      linarith [zpow_pos (two_pos (α := ℝ)) cM]
  have hβ : twoSum F S O (.finite u1) (.finite α1) = (.finite β1, .finite (u1 + α1 - β1)) :=
    twoSum_eq hrn hu1F hα1F fun ⟨r, hr, hnb⟩ => hnb (by
      rw [RoundsFinite.unique hrn hr hsβ]; exact hMb _ hβM)
  -- The core: `β1 − r1 ∈ F` and `w − r1 ∈ F` (`RoundsFinite.sub_mem_of_near`), with
  -- `w` on the step `2^m`, `m = min(cexp xy, cexp (z + u2))`, and `|α2| ≤ 2^(m−1)`.
  set m := min (F.canonicalExp (P : ℝ)) (F.canonicalExp ((z : ℝ) + u2))
  have hme : emin ≤ m := le_min (F.exp_le_canonicalExp _ hemin) (F.exp_le_canonicalExp _ hemin)
  have hwm : Dyadic.quantumAtLeast (m : QExp) (u1 + α1) := by
    obtain ⟨c1, hc1⟩ := hsu1.exists_mul_zpow
    obtain ⟨c2, hc2⟩ := hsα.exists_mul_zpow
    exact Dyadic.quantumAtLeast_add
      ((Dyadic.quantumAtLeast_coe_real m u1).mpr
        ⟨_, hc1.trans (two_zpow_shift c1 (min_le_left _ _))⟩)
      ((Dyadic.quantumAtLeast_coe_real m α1).mpr
        ⟨_, hc2.trans (two_zpow_shift c2 (min_le_right _ _))⟩)
  have hα2m : |(α2 : ℝ)| ≤ 2 ^ (m - 1) := by
    rw [show m - 1 = m + -1 by ring, zpow_add₀ two_ne_zero, zpow_neg_one, ← div_eq_mul_inv]
    rcases min_choice (F.canonicalExp (P : ℝ)) (F.canonicalExp ((z : ℝ) + u2)) with h | h <;>
      rw [show m = _ from h] <;> assumption
  have hsβ' : RoundsFinite F.unbounded (.nearest .toEven) ((u1 + α1 : Dyadic) : ℝ) β1 := by
    rw [Dyadic.coe_real_add]; exact hsβ
  have hsr1' : RoundsFinite F.unbounded (.nearest .toEven)
      (((u1 + α1 : Dyadic) : ℝ) + α2) r1 := by
    rw [hwv, sub_add_cancel]; exact hsr1
  obtain ⟨hdF, hgF, hdb, hgb⟩ := hsβ'.sub_mem_of_near hp hemin hme hwm hα2m
    (hsβ.add_sub_mem (mem_unbounded_of_mem hu1F) (mem_unbounded_of_mem hα1F)) hsr1'
  have hr1M : |(r1 : ℝ)| ≤ M := hsr1.abs_le hrn hM hv
  have hwβ : |((u1 + α1 - β1 : Dyadic) : ℝ)| ≤ M := by
    have := hsβ.abs_sub_le (mem_unbounded_of_mem hu1F)
    rw [show (u1 : ℝ) + α1 - u1 = α1 by ring] at this
    rw [Dyadic.coe_real_sub, Dyadic.coe_real_add]; linarith
  -- `γ = RN(RN(β1 − r1) + β2) = w − r1` exactly.
  have hd : roundNE F S O (WithSpecial.finite β1 + -.finite r1).toReal = .finite (β1 - r1) := by
    rw [show (WithSpecial.finite β1 + -.finite r1 : WithSpecial Dyadic) = .finite (β1 - r1) from
      congrArg WithSpecial.finite (sub_eq_add_neg β1 r1).symm]
    exact round_of_mem hrn hdF (hMb _ (hdb.trans (max_le hα2M (max_le hβM hr1M))))
  have hg : roundNE F S O (WithSpecial.finite (β1 - r1) + .finite (u1 + α1 - β1)).toReal =
      .finite (u1 + α1 - r1) := by
    rw [show (WithSpecial.finite (β1 - r1) + .finite (u1 + α1 - β1) : WithSpecial Dyadic) =
      .finite (u1 + α1 - r1) from congrArg WithSpecial.finite (by ring)]
    exact round_of_mem hrn hgF (hMb _ (hgb.trans (max_le (max_le hα2M hwβ) (max_le hβM hr1M))))
  -- `r2 = RN(γ + α2) = RN(v − r1)`, a multiple of the minimum quantum: it has the sign of
  -- `v − r1`.
  have hγα : ((u1 + α1 - r1 + α2 : Dyadic) : ℝ) = v - r1 := by
    rw [Dyadic.coe_real_add, Dyadic.coe_real_sub, hwv]; ring
  have hvr : |(v : ℝ) - r1| ≤ |(v : ℝ)| := by
    have := hsr1.abs_sub_le F.unbounded.zero_mem
    rwa [Dyadic.coe_real_zero, sub_zero] at this
  set r2 := rndUnbounded F (.nearest .toEven) ((u1 + α1 - r1 + α2 : Dyadic) : ℝ) hrn
  have hsr2 : RoundsFinite F.unbounded (.nearest .toEven)
      ((u1 + α1 - r1 + α2 : Dyadic) : ℝ) r2 := rndUnbounded_satisfies _ _ _ _
  have hr2 : roundNE F S O (WithSpecial.finite (u1 + α1 - r1) + .finite α2).toReal =
      .finite r2 := hround (by rw [hγα]; linarith)
  have hgrid : Dyadic.quantumAtLeast F.exp (u1 + α1 - r1 + α2) := by
    rw [show u1 + α1 - r1 + α2 = P + z - r1 by rw [hα2_def, hu2_def]; ring, hemin]
    exact Dyadic.quantumAtLeast_sub (Dyadic.quantumAtLeast_add hq (hemin ▸ hz.2.1))
      (hemin ▸ hsr1.1.2.1)
  have hsign := hsr2.sign_eq hgrid
  rw [hγα] at hsign
  simp only [fma, eftFma]
  rw [hr1, hprod]
  dsimp only
  rw [hα]
  dsimp only
  rw [hβ]
  dsimp only
  rw [hd, hg, hr2, show (x : ℝ) * y + z = (v : ℝ) by rw [hv_def, hP]; push_cast; ring]
  exact roundFinalize_eq hodd hsr1.isFaithfulRound hsign

/-- **`fma` rounds to odd**: for values `x ∈ F₁`, `y ∈ F₂` and `z ∈ F₃` of `F`, with
`Fᵢ`'s bound `Bᵢ`, `fma` returns the round-to-odd `x × y + z` when `F₁ ⊗ F₂`'s exponent is at
least `F`'s (so `x × y` lies on `F`'s minimum quantum) and `B₁B₂ + B₃` is within `F`'s
representable bound. -/
theorem fma_eq (hodd : ¬ F.IsUndefined .toOdd) (hrep : Format.BoundRep F.toFormat) {p : ℕ}
    (hp : F.p = p) {emin : ℤ} (hemin : F.exp = emin) {F₁ F₂ F₃ : Format}
    {B₁ B₂ B₃ : NonNegDyadic} (hb₁ : F₁.b = B₁) (hb₂ : F₂.b = B₂) (hb₃ : F₃.b = B₃)
    (hexp : F.exp ≤ (Format.opMul F₁ F₂).exp)
    (hhigh : ∀ M : NonNegDyadic, F.b = M → (B₁.val : ℝ) * B₂.val + B₃.val ≤ M.val)
    {x y z : Dyadic} (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F) (hx₁ : x ∈ F₁) (hy₂ : y ∈ F₂)
    (hz₃ : z ∈ F₃) :
    fma F S O (.finite x) (.finite y) (.finite z) =
      .finite (rndUnbounded F .toOdd ((x : ℝ) * y + z) hodd) := by
  have hprod : x * y ∈ Format.opMul F₁ F₂ := Format.mul_subset_finite F₁ F₂ ⟨x, hx₁, y, hy₂, rfl⟩
  have hq := hemin ▸ Dyadic.quantumAtLeast_anti hexp hprod.2.1
  set T : ℝ := |((x * y : Dyadic) : ℝ)| + |(z : ℝ)|
  cases hb : F.b using Bound.recTopCoe with
  | top =>
    -- No bound: any power of two above `T` will do.
    set k := max emin (Int.log 2 T + 1)
    refine fma_eq_of_le hodd hp hemin hx hy hz hq (M := Dyadic.ofIntZpow 1 k)
      (F.zpow_mem_unbounded (by rw [hemin]; exact_mod_cast le_max_left _ _))
      (fun d _ => by rw [hb]; trivial) ?_
    rw [Dyadic.coe_ofIntZpow, Int.cast_one, one_mul]
    have := Int.lt_zpow_succ_log_self one_lt_two T
    exact (by exact_mod_cast this.le : T ≤ 2 ^ (Int.log 2 T + 1)).trans
      (zpow_le_zpow_right₀ one_le_two (le_max_right _ _))
  | coe B =>
    have hbound : ∀ {G : Format} {C : NonNegDyadic} {t : Dyadic}, G.b = C → t ∈ G →
        |(t : ℝ)| ≤ C.val := by
      intro G C t hG ht
      have h := ht.2.2
      rw [hG] at h
      exact abs_coe_real_le_of_boundOK h
    have h1 := hbound hb₁ hx₁
    have h2 := hbound hb₂ hy₂
    have h3 := hbound hb₃ hz₃
    have hxy : |((x * y : Dyadic) : ℝ)| ≤ B₁.val * B₂.val := by
      rw [Dyadic.coe_real_mul, abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    refine fma_eq_of_le hodd hp hemin hx hy hz hq (M := B.val) (hrep B hb)
      (fun d hd => by rw [hb]; exact boundOK_coe_of_abs_le hd) ?_
    linarith [hhigh B hb]

/-! ## `add3` -/

/-- `canonicalExp` is monotone in magnitude, `0` included. -/
private theorem canonicalExp_le {emin : ℤ} (hemin : F.exp = emin) {z w : Dyadic}
    (h : |(z : ℝ)| ≤ |(w : ℝ)|) : F.canonicalExp z ≤ F.canonicalExp w := by
  by_cases hz0 : (z : ℝ) = 0
  · rw [hz0, canonicalExp_zero F hemin]; exact F.exp_le_canonicalExp _ hemin
  · exact F.canonicalExp_mono hz0 h

open Classical in
/-- `distill3` on values of `F`, given in-bound nearest roundings `s0` of `a0 + a1`, `s1` of
`s0 + a2` and `b1` of the errors `e0 + e1` (`|a1| ≤ |a0|` if `sorted`). -/
theorem distill3_eq (hrn : ¬ F.IsUndefined (.nearest .toEven)) {sorted : Bool}
    {a0 a1 a2 s0 s1 b1 : Dyadic} (h0 : a0 ∈ F) (h1 : a1 ∈ F) (h2 : a2 ∈ F)
    (hsort : sorted = true → |(a1 : ℝ)| ≤ |(a0 : ℝ)|)
    (hs0 : RoundsInBound F (.nearest .toEven) ((a0 : ℝ) + a1) s0)
    (hs1 : RoundsInBound F (.nearest .toEven) ((s0 : ℝ) + a2) s1)
    (hb1 : RoundsInBound F (.nearest .toEven)
      (((a0 + a1 - s0 : Dyadic) : ℝ) + (s0 + a2 - s1 : Dyadic)) b1) :
    distill3 F S O sorted (.finite a0) (.finite a1) (.finite a2) =
      if absLt (.finite s1) (.finite b1) then
        (.finite b1, .finite s1, .finite (a0 + a1 - s0 + (s0 + a2 - s1) - b1))
      else (.finite s1, .finite b1, .finite (a0 + a1 - s0 + (s0 + a2 - s1) - b1)) := by
  have hu : ∀ {t : ℝ} {s : Dyadic}, RoundsInBound F (.nearest .toEven) t s →
      ¬ Overflows F (.nearest .toEven) t ∧ rndUnbounded F (.nearest .toEven) t hrn = s :=
    fun hs => ⟨fun ⟨r, hr, hnb⟩ => hnb (RoundsFinite.unique hrn hr hs.1 ▸ hs.2),
      RoundsFinite.unique hrn (rndUnbounded_satisfies _ _ _ _) hs.1⟩
  have hts : ∀ {a b s : Dyadic}, a ∈ F → b ∈ F → RoundsInBound F (.nearest .toEven) (a + b) s →
      twoSum F S O (.finite a) (.finite b) = (.finite s, .finite (a + b - s)) :=
    fun ha hb hs => by rw [twoSum_eq hrn ha hb (hu hs).1, (hu hs).2]
  -- Each error is a value of `F`, at most the second summand.
  have herr : ∀ {a b s : Dyadic}, a ∈ F → b ∈ F →
      RoundsFinite F.unbounded (.nearest .toEven) (a + b) s → a + b - s ∈ F := fun ha hb hs =>
    mem_of_mem_unbounded_of_boundOK
      (hs.add_sub_mem (mem_unbounded_of_mem ha) (mem_unbounded_of_mem hb))
      (boundOK_of_abs_le (by
        have := hs.abs_sub_le (mem_unbounded_of_mem ha)
        rwa [add_sub_cancel_left, ← Dyadic.coe_real_add, ← Dyadic.coe_real_sub] at this) hb.2.2)
  have hsF : ∀ {t : ℝ} {s : Dyadic}, RoundsInBound F (.nearest .toEven) t s → s ∈ F :=
    fun hs => mem_of_mem_unbounded_of_boundOK hs.1.1 hs.2
  have h1st : (if sorted then fastTwoSum F S O (.finite a0) (.finite a1)
      else twoSum F S O (.finite a0) (.finite a1)) = (.finite s0, .finite (a0 + a1 - s0)) := by
    cases sorted
    · exact hts h0 h1 hs0
    · rw [if_pos rfl, fastTwoSum_eq hrn h0 h1 (hsort rfl) (hu hs0).1, (hu hs0).2]
  simp only [distill3]
  rw [h1st]
  dsimp only
  rw [hts (hsF hs0) h2 hs1]
  dsimp only
  rw [hts (herr h0 h1 hs0.1) (herr (hsF hs0) h2 hs1.1) hb1]

/-- `distill3`'s first round: if `s0 + a2 ∉ F`, then `|e0 + e1| ≤ |s1|` (for `p ≥ 2`), so a
swap (`|s1| < |b1|`) forces `e1 = 0`. -/
private theorem abs_errors_le (hrn : ¬ F.IsUndefined (.nearest .toEven)) {p : ℕ}
    (hp : F.p = p) (h2p : 2 ≤ p) {emin : ℤ} (hemin : F.exp = emin) {a0 a1 a2 s0 s1 : Dyadic}
    (h2 : a2 ∈ F.unbounded)
    (hs0 : RoundsFinite F.unbounded (.nearest .toEven) ((a0 : ℝ) + a1) s0)
    (hs1 : RoundsFinite F.unbounded (.nearest .toEven) ((s0 : ℝ) + a2) s1)
    (hy : s0 + a2 ∉ F.unbounded) :
    |((a0 + a1 - s0 : Dyadic) : ℝ) + (s0 + a2 - s1 : Dyadic)| ≤ |(s1 : ℝ)| := by
  set y : Dyadic := s0 + a2 with hy_def
  have hs1' : RoundsFinite F.unbounded (.nearest .toEven) (y : ℝ) s1 := by
    rwa [hy_def, Dyadic.coe_real_add]
  have hy0 : (y : ℝ) ≠ 0 := fun h => hy (by
    rw [eq_zero_of_coe_real_zero h]; exact F.unbounded.zero_mem)
  have hpow : ∀ {i j : ℤ}, i ≤ j → (2 : ℝ) ^ i ≤ 2 ^ j := zpow_le_zpow_right₀ one_le_two
  have hzmem : ∀ {j : ℤ}, emin ≤ j → Dyadic.ofIntZpow 1 j ∈ F.unbounded := fun hj =>
    F.zpow_mem_unbounded (by rw [hemin]; exact_mod_cast hj)
  have h2z : ∀ j : ℤ, ((Dyadic.ofIntZpow 1 j : Dyadic) : ℝ) = 2 ^ j := fun j => by
    rw [Dyadic.coe_ofIntZpow]; simp
  -- Above the subnormal step, `|x| ≥ 2^(cexp x + p − 1)`.
  have hnorm : ∀ {x : ℝ}, x ≠ 0 → emin < F.canonicalExp x →
      (2 : ℝ) ^ (F.canonicalExp x + p - 1) ≤ |x| := by
    intro x hx hc
    have hce := canonicalExp_expFinite hp hemin hx
    have hlog : F.canonicalExp x + p - 1 = Int.log 2 |x| := by
      rcases le_total (Int.log 2 |x| + 1 - p) emin with h | h
      · rw [max_eq_right h] at hce; omega
      · rw [max_eq_left h] at hce; omega
    have := Int.zpow_log_le_self (b := 2) one_lt_two (abs_pos.mpr hx)
    rwa [Nat.cast_ofNat, ← hlog] at this
  have hs1ge : ∀ {j : ℤ}, emin ≤ j → (2 : ℝ) ^ j ≤ |(y : ℝ)| → (2 : ℝ) ^ j ≤ |(s1 : ℝ)| :=
    fun hj hjy => by
      have := (hs1'.le_abs hrn (hzmem hj) (by rw [h2z]; positivity) (by rwa [h2z])).1
      rwa [h2z] at this
  -- `y ∉ F` is a multiple of `2^emin`, so `cexp y > emin`.
  set cy := F.canonicalExp (y : ℝ)
  have hcy : emin < cy := by
    have hq : Dyadic.quantumAtLeast (emin : QExp) y :=
      hemin ▸ Dyadic.quantumAtLeast_add hs0.1.2.1 h2.2.1
    obtain ⟨k, hk⟩ := (Dyadic.quantumAtLeast_coe_real emin y).mp hq
    by_contra hle
    exact hy (F.mem_unbounded_of_mul_zpow_canonicalExp
      (hk.trans (two_zpow_shift k (not_lt.mp hle))))
  have hyL : (2 : ℝ) ^ (cy + p - 1) ≤ |(y : ℝ)| := hnorm hy0 hcy
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  -- `|e1| ≤ 2^(cy − 1) ≤ |s1|/4`.
  have he1 : |((s0 + a2 - s1 : Dyadic) : ℝ)| ≤ 2 ^ (cy - 1) := by
    have := nearest_error_le_half_ulp hs1'
    rw [ulp_of_ne_zero F hy0, abs_sub_comm, two_zpow_half] at this
    rwa [Dyadic.coe_real_sub, ← hy_def]
  have hs1L := hs1ge (by omega) hyL
  have h4 : (2 : ℝ) ^ (cy - 1) * 4 ≤ 2 ^ (cy + p - 1) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
    exact hpow (by omega)
  -- `|e0| ≤ 2^(c0 − 1)` with `2^c0 ≤ |s1|`.
  set c0 := F.canonicalExp (s0 : ℝ)
  have he0 : |((a0 + a1 - s0 : Dyadic) : ℝ)| ≤ 2 ^ (c0 - 1) := by
    rw [Dyadic.coe_real_sub, Dyadic.coe_real_add]; exact hs0.abs_sub_le_half hp
  have hc0 : (2 : ℝ) ^ c0 ≤ |(s1 : ℝ)| := by
    rcases (F.exp_le_canonicalExp (s0 : ℝ) hemin).lt_or_eq with hlt | heq
    · -- `s0` is normal, and `|s0| ≤ 2|y|` (Sterbenz).
      have hs00 : (s0 : ℝ) ≠ 0 := fun h => by
        have := canonicalExp_zero F hemin; rw [← h] at this; omega
      have hst := abs_le_two_mul_of_add_not_mem F hs0.1 h2 hy
      have h1 := hnorm hs00 hlt
      have h2' := two_zpow_dbl (c0 + p - 1)
      rw [show c0 + p - 1 - 1 = c0 + p - 2 by ring] at h2'
      exact hs1ge (by omega) (by linarith [hpow (show c0 ≤ c0 + p - 2 by omega)])
    · rw [show c0 = emin from heq.symm]
      exact hs1ge le_rfl ((hpow (by omega)).trans hyL)
  rw [two_zpow_dbl c0] at hc0
  calc _ ≤ |((a0 + a1 - s0 : Dyadic) : ℝ)| + |((s0 + a2 - s1 : Dyadic) : ℝ)| := abs_add_le _ _
    _ ≤ |(s1 : ℝ)| := by linarith [abs_nonneg (s1 : ℝ)]

/-- `add3`'s second round: for `|B| ≤ |A| ≤ M` with `B = RN(B + C)` and `|A + B + C| < M`, it
does not swap, and `round_finalize` of its first two outputs rounds `A + B + C` to odd. -/
private theorem add3_pass2 (hodd : ¬ F.IsUndefined .toOdd) {p : ℕ} (hp : F.p = p) {emin : ℤ}
    (hemin : F.exp = emin) {A B C M : Dyadic} (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F)
    (hBA : |(B : ℝ)| ≤ |(A : ℝ)|) (hAM : |(A : ℝ)| ≤ M)
    (hBC : RoundsFinite F.unbounded (.nearest .toEven) ((B : ℝ) + C) B) (hM : M ∈ F.unbounded)
    (hMb : ∀ d : Dyadic, |(d : ℝ)| ≤ M → Format.boundOK F.b d)
    (hv : |(A : ℝ) + B + C| < M) :
    roundFinalize F (distill3 F S O true (.finite A) (.finite B) (.finite C)).1
      (distill3 F S O true (.finite A) (.finite B) (.finite C)).2.1 =
      .finite (rndUnbounded F .toOdd ((A : ℝ) + B + C) hodd) := by
  have hrn := not_isUndefined_nearest hodd
  have hM0 : (0 : ℝ) ≤ M := (abs_nonneg _).trans hv.le
  set V : Dyadic := A + B + C with hV
  set W : Dyadic := A + B with hW
  have hVr : (V : ℝ) = A + B + C := by rw [hV, hW]; push_cast; ring
  -- `|C| ≤ ½·2^cexp B`, and `A`, `B` lie on `2^cexp B`.
  have hCB : |(C : ℝ)| ≤ 2 ^ (F.canonicalExp B - 1) := by
    have := hBC.abs_sub_le_half hp; rwa [add_sub_cancel_left] at this
  have hWq : Dyadic.quantumAtLeast (F.canonicalExp B : QExp) W := by
    obtain ⟨kA, hkA⟩ := F.exists_mul_zpow_canonicalExp (mem_unbounded_of_mem hA)
    obtain ⟨kB, hkB⟩ := F.exists_mul_zpow_canonicalExp (mem_unbounded_of_mem hB)
    exact Dyadic.quantumAtLeast_add
      ((Dyadic.quantumAtLeast_coe_real _ A).mpr
        ⟨_, hkA.trans (two_zpow_shift kA (canonicalExp_le hemin hBA))⟩)
      ((Dyadic.quantumAtLeast_coe_real _ B).mpr ⟨kB, hkB⟩)
  -- `s0 = RN(A + B)`: `|A + B| < M + ½·2^cexp M`.
  set s0 := rndUnbounded F (.nearest .toEven) (W : ℝ) hrn
  have hs0 : RoundsFinite F.unbounded (.nearest .toEven) (W : ℝ) s0 :=
    rndUnbounded_satisfies _ _ _ _
  have hs0M : |(s0 : ℝ)| ≤ M := hs0.abs_le_of_lt hemin hM hM0 (by
    have h1 : (2 : ℝ) ^ (F.canonicalExp B - 1) ≤ 2 ^ (F.canonicalExp M - 1) :=
      zpow_le_zpow_right₀ one_le_two (by
        have := canonicalExp_le hemin (z := B) (w := M) (by rw [abs_of_nonneg hM0]; linarith)
        omega)
    rw [show (W : ℝ) = (A + B + C) - C by rw [hW]; push_cast; ring]
    linarith [abs_sub ((A : ℝ) + B + C) C])
  -- `s1 = RN(s0 + C)` is faithful for `V`.
  set s1 := rndUnbounded F (.nearest .toEven) ((s0 : ℝ) + C) hrn
  have hs1 : RoundsFinite F.unbounded (.nearest .toEven) ((s0 : ℝ) + C) s1 :=
    rndUnbounded_satisfies _ _ _ _
  have hf : IsFaithfulRound F.unbounded (V : ℝ) s1 := by
    have := RoundsFinite.isFaithfulRound_of_near hodd hp hemin
      (F.exp_le_canonicalExp _ hemin) hWq hCB hs0 hs1
    rwa [hW, Dyadic.coe_real_add, ← hVr] at this
  have hs1M : |(s1 : ℝ)| ≤ M := abs_faithful_le_of_le hM (hVr ▸ hv.le) hf
  -- `b1 = RN(V − s1)`, at most `|s1|`.
  have hVs : ((W - s0 : Dyadic) : ℝ) + (s0 + C - s1 : Dyadic) = V - s1 := by
    rw [hW, hVr]; push_cast; ring
  set b1 := rndUnbounded F (.nearest .toEven) (((W - s0 : Dyadic) : ℝ) + (s0 + C - s1 : Dyadic)) hrn
  have hb1 : RoundsFinite F.unbounded (.nearest .toEven)
      (((W - s0 : Dyadic) : ℝ) + (s0 + C - s1 : Dyadic)) b1 := rndUnbounded_satisfies _ _ _ _
  have hq : Dyadic.quantumAtLeast F.exp (V - s1) :=
    Dyadic.quantumAtLeast_sub (Dyadic.quantumAtLeast_add
      (Dyadic.quantumAtLeast_add hA.2.1 hB.2.1) hC.2.1) hs1.1.2.1
  have hb1s : |(b1 : ℝ)| ≤ |(s1 : ℝ)| := hb1.abs_le_abs hrn hs1.1 (by
    rw [hVs]; exact hf.abs_sub_le_abs hp hemin (hV ▸ Dyadic.quantumAtLeast_add
      (Dyadic.quantumAtLeast_add hA.2.1 hB.2.1) hC.2.1))
  have hd := distill3_eq (S := S) (O := O) hrn (sorted := true) hA hB hC (fun _ => hBA)
    ⟨by rwa [hW, Dyadic.coe_real_add] at hs0, hMb _ hs0M⟩ ⟨hs1, hMb _ hs1M⟩
    ⟨hb1, hMb _ (hb1s.trans hs1M)⟩
  rw [hd, if_neg (by simp only [absLt]; exact not_lt.mpr hb1s)]
  have hVs' : W - s0 + (s0 + C - s1) = V - s1 := by ring
  have hsign := (show RoundsFinite F.unbounded (.nearest .toEven) ((V - s1 : Dyadic) : ℝ) b1 by
    rwa [← hVs', Dyadic.coe_real_add]).sign_eq hq
  rw [Dyadic.coe_real_sub] at hsign
  rw [← hVr]
  exact roundFinalize_eq hodd hf hsign

/-- `add3` rounds to odd for `|x| + |y| + |z| < M`, a value `M` of `F` within its bound, when
`F` has precision at least `2`. -/
theorem add3_eq_of_lt (hodd : ¬ F.IsUndefined .toOdd) {p : ℕ} (hp : F.p = p) (h2p : 2 ≤ p)
    {emin : ℤ} (hemin : F.exp = emin) {x y z M : Dyadic} (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F)
    (hM : M ∈ F.unbounded) (hMb : ∀ d : Dyadic, |(d : ℝ)| ≤ M → Format.boundOK F.b d)
    (hT : |(x : ℝ)| + |(y : ℝ)| + |(z : ℝ)| < M) :
    add3 F S O (.finite x) (.finite y) (.finite z) =
      .finite (rndUnbounded F .toOdd ((x : ℝ) + y + z) hodd) := by
  have hrn := not_isUndefined_nearest hodd
  have hx0 := abs_nonneg (x : ℝ)
  have hy0 := abs_nonneg (y : ℝ)
  have hz0 := abs_nonneg (z : ℝ)
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hxu := mem_unbounded_of_mem hx
  have hyu := mem_unbounded_of_mem hy
  have hzu := mem_unbounded_of_mem hz
  have hv : |(x : ℝ) + y + z| < M := by linarith [abs_add_three (x : ℝ) y z]
  -- `s0 = RN(x + y)`, `e0 = x + y − s0`.
  set s0 := rndUnbounded F (.nearest .toEven) ((x : ℝ) + y) hrn
  have hs0 : RoundsFinite F.unbounded (.nearest .toEven) ((x : ℝ) + y) s0 :=
    rndUnbounded_satisfies _ _ _ _
  have hs0M : |(s0 : ℝ)| ≤ M := hs0.abs_le hrn hM (by linarith [abs_add_le (x : ℝ) y])
  set e0 : Dyadic := x + y - s0 with he0_def
  have he0F : e0 ∈ F.unbounded := hs0.add_sub_mem hxu hyu
  have he0y : |(e0 : ℝ)| ≤ |(y : ℝ)| := by
    have := hs0.abs_sub_le hxu
    rwa [add_sub_cancel_left, ← Dyadic.coe_real_add, ← Dyadic.coe_real_sub] at this
  have he0M : |(e0 : ℝ)| ≤ 2 ^ (F.canonicalExp M - 1) := by
    have h1 := hs0.abs_sub_le_half hp
    have hc := canonicalExp_le hemin (z := s0) (w := M) (by rwa [abs_of_nonneg hM0])
    rw [he0_def, Dyadic.coe_real_sub, Dyadic.coe_real_add]
    exact h1.trans (zpow_le_zpow_right₀ one_le_two (by omega))
  -- `s1 = RN(s0 + z)`: `|s0 + z| ≤ |v| + |e0| < M + ½·2^cexp M`.
  set s1 := rndUnbounded F (.nearest .toEven) ((s0 : ℝ) + z) hrn
  have hs1 : RoundsFinite F.unbounded (.nearest .toEven) ((s0 : ℝ) + z) s1 :=
    rndUnbounded_satisfies _ _ _ _
  have hs1M : |(s1 : ℝ)| ≤ M := hs1.abs_le_of_lt hemin hM hM0 (by
    rw [show (s0 : ℝ) + z = (x + y + z) - e0 by rw [he0_def]; push_cast; ring]
    linarith [abs_sub ((x : ℝ) + y + z) e0])
  set e1 : Dyadic := s0 + z - s1 with he1_def
  have he1F : e1 ∈ F.unbounded := hs1.add_sub_mem hs0.1 hzu
  have he1z : |(e1 : ℝ)| ≤ |(z : ℝ)| := by
    have := hs1.abs_sub_le hs0.1
    rwa [add_sub_cancel_left, ← Dyadic.coe_real_add, ← Dyadic.coe_real_sub] at this
  -- `b1 = RN(e0 + e1)`, `b2 = e0 + e1 − b1`.
  set b1 := rndUnbounded F (.nearest .toEven) ((e0 : ℝ) + e1) hrn
  have hb1 : RoundsFinite F.unbounded (.nearest .toEven) ((e0 : ℝ) + e1) b1 :=
    rndUnbounded_satisfies _ _ _ _
  have hb1M : |(b1 : ℝ)| ≤ M := hb1.abs_le hrn hM (by linarith [abs_add_le (e0 : ℝ) e1])
  set b2 : Dyadic := e0 + e1 - b1 with hb2_def
  have hb2F : b2 ∈ F.unbounded := hb1.add_sub_mem he0F he1F
  have hb2M : |(b2 : ℝ)| ≤ M := by
    have := hb1.abs_sub_le he0F
    rw [add_sub_cancel_left, ← Dyadic.coe_real_add, ← Dyadic.coe_real_sub] at this
    linarith
  have hmF : ∀ {d : Dyadic}, d ∈ F.unbounded → |(d : ℝ)| ≤ M → d ∈ F :=
    fun h hb => mem_of_mem_unbounded_of_boundOK h (hMb _ hb)
  have hd := distill3_eq (S := S) (O := O) hrn (sorted := false) hx hy hz (by simp)
    ⟨hs0, hMb _ hs0M⟩ ⟨hs1, hMb _ hs1M⟩ ⟨hb1, hMb _ hb1M⟩
  have hsum : (s1 : ℝ) + b1 + b2 = x + y + z := by
    rw [hb2_def, he0_def, he1_def]; push_cast; ring
  simp only [add3]
  rw [hd]
  split_ifs with hsw <;> simp only [absLt] at hsw <;> dsimp only
  · -- A swap: `s0 + z ∈ F`, so `e1 = 0`, `b1 = e0` and `b2 = 0`.
    have hyF : s0 + z ∈ F.unbounded := by
      by_contra hyF
      exact absurd hsw (not_lt.mpr (hb1.abs_le_abs hrn hs1.1
        (abs_errors_le hrn hp h2p hemin hzu hs0 hs1 hyF)))
    have he1 : (e1 : ℝ) = 0 := by
      have := RoundsFinite.eq_of_mem hyF (by rwa [Dyadic.coe_real_add])
      rw [he1_def, ← this, sub_self, Dyadic.coe_real_zero]
    have hb20 : (b2 : ℝ) = 0 := by
      rw [he1, add_zero] at hb1
      rw [hb2_def, Dyadic.coe_real_sub, Dyadic.coe_real_add, he1, add_zero,
        RoundsFinite.eq_of_mem he0F hb1, sub_self]
    have := add3_pass2 (S := S) (O := O) hodd hp hemin (hmF hb1.1 hb1M) (hmF hs1.1 hs1M)
      (hmF hb2F hb2M) hsw.le hb1M (by rw [hb20, add_zero]; exact RoundsFinite.self _ hs1.1) hM hMb
      (by rw [show (b1 : ℝ) + s1 + b2 = x + y + z by linarith]; exact hv)
    rwa [show (b1 : ℝ) + s1 + b2 = x + y + z by linarith] at this
  · have := add3_pass2 (S := S) (O := O) hodd hp hemin (hmF hs1.1 hs1M) (hmF hb1.1 hb1M)
      (hmF hb2F hb2M) (not_lt.mp hsw) hs1M
      (by rw [hb2_def, Dyadic.coe_real_sub, Dyadic.coe_real_add, add_sub_cancel]; exact hb1) hM hMb
      (by rw [hsum]; exact hv)
    rwa [hsum] at this

/-- **`add3` rounds to odd**: for values `x ∈ F₁`, `y ∈ F₂` and `z ∈ F₃` of `F` (precision at
least `2`), with `Fᵢ`'s bound `Bᵢ`, `add3` returns the round-to-odd `x + y + z` when
`B₁ + B₂ + B₃` is below `F`'s representable bound. -/
theorem add3_eq (hodd : ¬ F.IsUndefined .toOdd) (hrep : Format.BoundRep F.toFormat) {p : ℕ}
    (hp : F.p = p) (h2p : 2 ≤ p) {emin : ℤ} (hemin : F.exp = emin) {F₁ F₂ F₃ : Format}
    {B₁ B₂ B₃ : NonNegDyadic} (hb₁ : F₁.b = B₁) (hb₂ : F₂.b = B₂) (hb₃ : F₃.b = B₃)
    (hhigh : ∀ M : NonNegDyadic, F.b = M → (B₁.val : ℝ) + B₂.val + B₃.val < M.val)
    {x y z : Dyadic} (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F) (hx₁ : x ∈ F₁) (hy₂ : y ∈ F₂)
    (hz₃ : z ∈ F₃) :
    add3 F S O (.finite x) (.finite y) (.finite z) =
      .finite (rndUnbounded F .toOdd ((x : ℝ) + y + z) hodd) := by
  set T : ℝ := |(x : ℝ)| + |(y : ℝ)| + |(z : ℝ)|
  cases hb : F.b using Bound.recTopCoe with
  | top =>
    -- No bound: any power of two above `T` will do.
    set k := max emin (Int.log 2 T + 1)
    refine add3_eq_of_lt hodd hp h2p hemin hx hy hz (M := Dyadic.ofIntZpow 1 k)
      (F.zpow_mem_unbounded (by rw [hemin]; exact_mod_cast le_max_left _ _))
      (fun d _ => by rw [hb]; trivial) ?_
    rw [Dyadic.coe_ofIntZpow, Int.cast_one, one_mul]
    have := Int.lt_zpow_succ_log_self one_lt_two T
    exact (by exact_mod_cast this : T < 2 ^ (Int.log 2 T + 1)).trans_le
      (zpow_le_zpow_right₀ one_le_two (le_max_right _ _))
  | coe B =>
    have hbound : ∀ {G : Format} {C : NonNegDyadic} {t : Dyadic}, G.b = C → t ∈ G →
        |(t : ℝ)| ≤ C.val := by
      intro G C t hG ht
      have h := ht.2.2
      rw [hG] at h
      exact abs_coe_real_le_of_boundOK h
    refine add3_eq_of_lt hodd hp h2p hemin hx hy hz (M := B.val) (hrep B hb)
      (fun d hd => by rw [hb]; exact boundOK_coe_of_abs_le hd) ?_
    linarith [hhigh B hb, hbound hb₁ hx₁, hbound hb₂ hy₂, hbound hb₃ hz₃]

/-! ## `add` with overflow -/

open Classical in
/-- **`addOverflow` rounds to odd, overflow included**: for `x, y ∈ F` it returns
`rnd F S O .toOdd (x + y)`, when `F`'s largest value `M` is odd, `O` overflows to special
values (both IEEE-like), and `emin + p + 1 ≤ cexp M`, so an overflowing sum halves exactly.
Round-to-nearest-even overflows from `M + ½ulp(M)` but round-to-odd only from `M + ulp(M)`;
at half scale nothing overflows, and doubling commutes with round-to-odd
(`RoundsFinite.toOdd_two_mul`). -/
theorem addOverflow_eq (hodd : ¬ F.IsUndefined .toOdd) (hrep : Format.BoundRep F.toFormat)
    {p : ℕ} (hp : F.p = p) (h2p : 2 ≤ p) {emin : ℤ} (hemin : F.exp = emin) {M : NonNegDyadic}
    (hb : F.b = M) (hMo : F.IsOdd M.val) (hsub : emin + p + 1 ≤ F.canonicalExp M.val)
    (hO : ∀ neg, ∃ s, O.map neg = .special s) {x y : Dyadic} (hx : x ∈ F) (hy : y ∈ F) :
    rnd F S O .toOdd (.finite ((x : ℝ) + y)) =
      .value (addOverflow F S O (.finite x) (.finite y)) := by
  have hrn := not_isUndefined_nearest hodd
  set m : Dyadic := M.val
  have hM : m ∈ F.unbounded := hrep M hb
  have hbnd : ∀ d : Dyadic, Format.boundOK F.b d ↔ |(d : ℝ)| ≤ m := fun d => by
    rw [hb]; exact ⟨abs_coe_real_le_of_boundOK, boundOK_coe_of_abs_le⟩
  have hxm := (hbnd x).mp hx.2.2
  have hym := (hbnd y).mp hy.2.2
  have hm0 : (0 : ℝ) ≤ m := (abs_nonneg _).trans hxm
  have hmF : m ∈ F := mem_of_mem_unbounded_of_boundOK hM ((hbnd m).mpr (abs_of_nonneg hm0).le)
  set v : ℝ := (x : ℝ) + y with hv
  set t := rndUnbounded F .toOdd v hodd
  have ht : RoundsFinite F.unbounded .toOdd v t := rndUnbounded_satisfies _ _ _ _
  set s := rndUnbounded F (.nearest .toEven) v hrn
  have hs : RoundsFinite F.unbounded (.nearest .toEven) v s := rndUnbounded_satisfies _ _ _ _
  have hrnd : rnd F S O .toOdd (.finite v) =
      if Format.boundOK F.b t then .value (.finite t)
      else .value (O.map (decide ((t : ℚ) < 0))) := by
    simp only [rnd, dif_neg hodd]; rfl
  rw [hrnd]
  by_cases hsb : Format.boundOK F.b s
  · -- No overflow in `two_sum`: `add`, and `t` stays within `m` (`m` is odd).
    have hts := twoSum_eq (S := S) (O := O) hrn hx hy
      (fun ⟨r, hr, hnb⟩ => hnb (RoundsFinite.unique hrn hr hs ▸ hsb))
    have htm : |(t : ℝ)| ≤ m := by
      by_cases hvm : |v| ≤ m
      · exact abs_faithful_le_of_le hM hvm ht.2.1
      -- `|s| ≤ m < |v|` makes `s = ±m`, odd, so `t = s`.
      push Not at hvm
      have hsm := (hbnd s).mp hsb
      have hms := le_abs_faithful_of_le hM hm0 hvm.le hs.isFaithfulRound
      have hso : F.IsOdd s := by
        rcases le_total 0 (s : ℝ) with h | h
        · rw [show s = m from Dyadic.ext_real (by rw [abs_of_nonneg h] at hsm hms; linarith)]
          exact hMo
        · rw [show s = -m from Dyadic.ext_real (by
            rw [abs_of_nonpos h] at hsm hms; rw [Dyadic.coe_real_neg]; linarith)]
          exact hMo.neg
      rw [RoundsFinite.unique hodd ht ⟨hs.1, hs.isFaithfulRound, fun _ => hso⟩]
      exact hsm
    rw [if_pos ((hbnd t).mpr htm)]
    simp only [addOverflow]
    rw [hts]
    dsimp only
    rw [add_eq_of_not_overflows hodd hx hy
      (fun ⟨r, hr, hnb⟩ => hnb (RoundsFinite.unique hrn hr hs ▸ hsb))]
  -- `two_sum`'s sum overflows to a special value.
  have hsum : (twoSum F S O (.finite x) (.finite y)).1 = O.map (decide ((s : ℚ) < 0)) := by
    have hfst : ∀ a b : Dyadic, (a : ℝ) + b = v →
        (fastTwoSum F S O (.finite a) (.finite b)).1 = O.map (decide ((s : ℚ) < 0)) := by
      intro a b hab
      simp only [fastTwoSum]
      rw [show (WithSpecial.finite a + .finite b : WithSpecial Dyadic) = .finite (a + b) from rfl,
        roundNE_toReal hrn, Dyadic.coe_real_add, hab, if_neg hsb]
    simp only [twoSum]
    split_ifs
    · exact hfst y x (by rw [add_comm])
    · exact hfst x y rfl
  obtain ⟨sp, hsp⟩ := hO (decide ((s : ℚ) < 0))
  -- Then `|v| ≥ m + ½·2^cexp m`, so `|x|, |y| ≥ ½·2^cexp m`, and `x/2`, `y/2` are exact.
  have hvL : (m : ℝ) + 2 ^ (F.canonicalExp m - 1) ≤ |v| := by
    by_contra h
    push Not at h
    exact hsb ((hbnd s).mpr (hs.abs_le_of_lt hemin hM hm0 h))
  have hpow := zpow_le_zpow_right₀ (one_le_two (α := ℝ))
    (by omega : emin + p ≤ F.canonicalExp m - 1)
  have hvxy := abs_add_le (x : ℝ) y
  rw [← hv] at hvxy
  have hhalf : ∀ {a : Dyadic}, a ∈ F → (2 : ℝ) ^ (F.canonicalExp m - 1) ≤ |(a : ℝ)| →
      a * Dyadic.half ∈ F ∧
        roundNE F S O (WithSpecial.finite a * .finite Dyadic.half).toReal =
          .finite (a * Dyadic.half) := by
    intro a ha haL
    have ha0 : (a : ℝ) ≠ 0 := fun h => by
      rw [h, abs_zero] at haL; linarith [zpow_pos (two_pos (α := ℝ)) (F.canonicalExp m - 1)]
    have hc : emin < F.canonicalExp a := by
      have h1 := F.log_sub_p_le_canonicalExp ha0 hp
      have h2 := (Int.zpow_le_iff_le_log one_lt_two (abs_pos.mpr ha0)).mp (by exact_mod_cast haL)
      omega
    have hmem := half_mem hemin (mem_unbounded_of_mem ha) hc
    have hab : Format.boundOK F.b (a * Dyadic.half) := (hbnd _).mpr (by
      rw [Dyadic.coe_real_mul, Dyadic.coe_half, abs_mul]
      linarith [(hbnd a).mp ha.2.2, abs_nonneg (a : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
    exact ⟨mem_of_mem_unbounded_of_boundOK hmem hab, round_of_mem hrn hmem hab⟩
  obtain ⟨hx2, hrx⟩ := hhalf hx (by linarith)
  obtain ⟨hy2, hry⟩ := hhalf hy (by linarith)
  have hv2 : ((x * Dyadic.half : Dyadic) : ℝ) + (y * Dyadic.half : Dyadic) = v / 2 := by
    simp only [Dyadic.coe_real_mul, Dyadic.coe_half, hv]; ring
  -- At half scale `add` rounds to odd, and doubling gives `t`.
  have hadd := add_eq_of_not_overflows (S := S) (O := O) hodd hx2 hy2
    (not_overflows_of_abs_le hrn hmF (by rw [hv2, abs_div, abs_two]; linarith))
  set w : ℝ := ((x * Dyadic.half : Dyadic) : ℝ) + (y * Dyadic.half : Dyadic)
  set r := rndUnbounded F .toOdd w hodd
  have hr : RoundsFinite F.unbounded .toOdd w r := rndUnbounded_satisfies _ _ _ _
  have htr : t = 2 * r := by
    have h2 := hr.toOdd_two_mul hp h2p hemin (by
      rw [hv2, abs_div, abs_two]
      have := two_zpow_dbl (emin + p)
      rw [show emin + (p : ℤ) - 1 = emin + p - 1 by ring] at this
      linarith)
    rw [hv2, show 2 * (v / 2) = v by ring] at h2
    exact RoundsFinite.unique hodd ht h2
  simp only [addOverflow]
  rw [hsum, hsp]
  dsimp only
  rw [hrx, hry, hadd,
    show (WithSpecial.finite 2 * .finite r : WithSpecial Dyadic) = .finite (2 * r) from rfl,
    roundNE_toReal hrn, RoundsFinite.eq_of_mem (two_mul_mem hr.1) (rndUnbounded_satisfies _ _ _ _),
    ← htr]
  split_ifs <;> rfl

/-- **`subOverflow` rounds to odd, overflow included**, under the conditions of
`addOverflow_eq`. -/
theorem subOverflow_eq (hodd : ¬ F.IsUndefined .toOdd) (hrep : Format.BoundRep F.toFormat)
    {p : ℕ} (hp : F.p = p) (h2p : 2 ≤ p) {emin : ℤ} (hemin : F.exp = emin) {M : NonNegDyadic}
    (hb : F.b = M) (hMo : F.IsOdd M.val) (hsub : emin + p + 1 ≤ F.canonicalExp M.val)
    (hO : ∀ neg, ∃ s, O.map neg = .special s) {x y : Dyadic} (hx : x ∈ F) (hy : y ∈ F) :
    rnd F S O .toOdd (.finite ((x : ℝ) - y)) =
      .value (subOverflow F S O (.finite x) (.finite y)) := by
  have := addOverflow_eq (S := S) hodd hrep hp h2p hemin hb hMo hsub hO hx (F.neg_mem hy)
  rwa [Dyadic.coe_real_neg, ← sub_eq_add_neg] at this

end Mpfx.Eft
