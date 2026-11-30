import Mpfx.Format.Inference
import Mpfx.Rounding.Error
import Mpfx.Rounding.Neighbor

/-!
# Round-to-odd addition by an error-free transformation

A model of `add` in mpfx's `engine_eft.hpp`. The hardware rounds to nearest into an
IEEE-like format, overflowing through its overflow map (`±∞` for IEEE). `two_sum`
computes the rounded sum `s` and its exact error `t`, and `round_finalize` turns
them into the round-to-odd sum: `s` if it is exact or odd, otherwise its neighbour
toward `s + t`. The C++ finds that neighbour by bit manipulation; here it is `nextUp`
or `nextDown`.

`add_eq` proves the result is the round-to-odd sum for `x ∈ F₁` and `y ∈ F₂` whose
inferred sum format `F₁ ⊕ F₂` stays within the hardware's bound.
-/

namespace Mpfx.Eft

/-- The hardware: rounding into `F` under `rm`, with special inputs through `S` and
overflow through `O`. -/
structure Hardware where
  F : FiniteFormat
  S : SpecialMap F.toFormat
  O : OverflowMap F.toFormat
  rm : RoundingMode
  defined : ¬ F.IsUndefined rm

/-- A hardware operation: the rounding of its exact result. -/
noncomputable def Hardware.round (c : Hardware) (v : WithSpecial Dyadic) : WithSpecial Dyadic :=
  match rnd c.F c.S c.O c.rm v.toReal with
  | .value w => w
  | .undefined => v

open Classical in
theorem Hardware.round_finite (c : Hardware) (y : Dyadic) :
    c.round (.finite y) =
      if Format.boundOK c.F.b (rndUnbounded c.F c.rm y c.defined) then
        .finite (rndUnbounded c.F c.rm y c.defined)
      else c.O.map (decide ((rndUnbounded c.F c.rm y c.defined : ℚ) < 0)) := by
  simp only [Hardware.round, WithSpecial.toReal_finite, rnd, dif_neg c.defined]
  split_ifs <;> rfl

/-- `fast_two_sum`: `s = a + b` and `t = b − (s − a)`, each rounded by the hardware. -/
noncomputable def fastTwoSum (c : Hardware) (a b : WithSpecial Dyadic) :
    WithSpecial Dyadic × WithSpecial Dyadic :=
  let s := c.round (a + b)
  (s, c.round (b + -c.round (s + -a)))

/-- `two_sum`: `fast_two_sum` with the larger magnitude first. -/
noncomputable def twoSum (c : Hardware) (x y : Dyadic) :
    WithSpecial Dyadic × WithSpecial Dyadic :=
  if |(x : ℝ)| < |(y : ℝ)| then fastTwoSum c (.finite y) (.finite x)
  else fastTwoSum c (.finite x) (.finite y)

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

/-- `add`: special values by the hardware, finite ones by `two_sum` and
`round_finalize`. -/
noncomputable def add (c : Hardware) (x y : WithSpecial Dyadic) : WithSpecial Dyadic :=
  match x, y with
  | .finite x, .finite y => roundFinalize c.F (twoSum c x y).1 (twoSum c x y).2
  | x, y => c.round (x + y)

/-! ## `round_finalize` -/

/-- **`round_finalize` rounds to odd**, given a faithful rounding `h` of `v` and an `l`
with the sign of `v − h`. -/
theorem roundFinalize_eq {F : FiniteFormat} (hodd : ¬ F.IsUndefined .toOdd) {v : ℝ}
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
private theorem round_of_mem {c : Hardware} {z : Dyadic} (hz : z ∈ c.F.unbounded)
    (hb : Format.boundOK c.F.b z) : c.round (.finite z) = .finite z := by
  rw [Hardware.round_finite,
    RoundsFinite.eq_of_mem hz (rndUnbounded_satisfies c.F c.rm z c.defined), if_pos hb]

/-- **`fast_two_sum` is error-free**: for `|b| ≤ |a|` and no overflow, it returns the
rounded sum `s` and the error `a + b − s`. -/
theorem fastTwoSum_eq {c : Hardware} {tb : TieBreak} (hrm : c.rm = .nearest tb) {a b : Dyadic}
    (ha : a ∈ c.F) (hb : b ∈ c.F) (hab : |(b : ℝ)| ≤ |(a : ℝ)|)
    (hov : ¬ Overflows c.F c.rm ((a : ℝ) + b)) :
    fastTwoSum c (.finite a) (.finite b) =
      (.finite (rndUnbounded c.F c.rm (a + b) c.defined),
        .finite (a + b - rndUnbounded c.F c.rm (a + b) c.defined)) := by
  have hrn : ¬ c.F.IsUndefined (.nearest tb) := hrm ▸ c.defined
  set s := rndUnbounded c.F c.rm ((a : ℝ) + b) c.defined with hs_def
  have hs : RoundsFinite c.F.unbounded c.rm ((a : ℝ) + b) s := rndUnbounded_satisfies _ _ _ _
  have hsum : c.round (.finite a + .finite b) = .finite s := by
    rw [show (.finite a + .finite b : WithSpecial Dyadic) = .finite (a + b) from rfl,
      Hardware.round_finite, Dyadic.coe_real_add, if_pos]
    by_contra hnb
    exact hov ⟨s, hs, hnb⟩
  clear_value s
  rw [hrm] at hs
  have hbound : ∀ z : Dyadic, |(z : ℝ)| ≤ |(a : ℝ)| → Format.boundOK c.F.b z :=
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
    round_of_mem hsa (hbound _ hsa_le),
    show (.finite b + -.finite (s - a) : WithSpecial Dyadic) = .finite (a + b - s) by
      rw [show a + b - s = b + -(s - a) by abel]; rfl,
    round_of_mem herr (hbound _ herr_le)]

/-! ## `add` -/

/-- `add` rounds to odd when `x + y` does not overflow. -/
theorem add_eq_of_not_overflows {c : Hardware} {tb : TieBreak} (hrm : c.rm = .nearest tb)
    (hodd : ¬ c.F.IsUndefined .toOdd) {x y : Dyadic} (hx : x ∈ c.F) (hy : y ∈ c.F)
    (hov : ¬ Overflows c.F c.rm ((x : ℝ) + y)) :
    add c (.finite x) (.finite y) = .finite (rndUnbounded c.F .toOdd ((x : ℝ) + y) hodd) := by
  have hfin : ∀ {a b : Dyadic}, |(b : ℝ)| ≤ |(a : ℝ)| → a ∈ c.F → b ∈ c.F →
      (a : ℝ) + b = (x : ℝ) + y →
      roundFinalize c.F (fastTwoSum c (.finite a) (.finite b)).1
        (fastTwoSum c (.finite a) (.finite b)).2 =
        .finite (rndUnbounded c.F .toOdd ((x : ℝ) + y) hodd) := by
    intro a b hab ha hb hsum
    rw [← hsum] at hov ⊢
    have hs := rndUnbounded_satisfies c.F c.rm ((a : ℝ) + b) c.defined
    rw [fastTwoSum_eq hrm ha hb hab hov]
    exact roundFinalize_eq hodd hs.isFaithfulRound (by push_cast; rfl)
  simp only [add, twoSum]
  split_ifs with h
  · exact hfin h.le hy hx (add_comm _ _)
  · exact hfin (not_lt.mp h) hx hy rfl

/-- **`add` rounds to odd**: for hardware values `x ∈ F₁` and `y ∈ F₂` whose inferred sum
format `F₁ ⊕ F₂` stays within the hardware bound, `add` returns the round-to-odd sum. -/
theorem add_eq {c : Hardware} {tb : TieBreak} (hrm : c.rm = .nearest tb)
    (hodd : ¬ c.F.IsUndefined .toOdd) (hrep : Format.BoundRep c.F.toFormat) {F₁ F₂ : Format}
    (hF : (Format.opAdd F₁ F₂).b ≤ c.F.b) {x y : Dyadic} (hx : x ∈ c.F) (hy : y ∈ c.F)
    (hx₁ : x ∈ F₁) (hy₂ : y ∈ F₂) :
    add c (.finite x) (.finite y) = .finite (rndUnbounded c.F .toOdd ((x : ℝ) + y) hodd) := by
  refine add_eq_of_not_overflows hrm hodd hx hy ?_
  have hsum : x + y ∈ Format.opAdd F₁ F₂ := Format.add_subset_finite F₁ F₂ ⟨x, hx₁, y, hy₂, rfl⟩
  have hbd : Format.boundOK c.F.b (x + y) := Format.boundOK_mono hF hsum.2.2
  cases hb : c.F.b using Bound.recTopCoe with
  | top => rintro ⟨z, -, hz⟩; exact hz (by rw [hb]; trivial)
  | coe bv =>
    rw [hb] at hbd
    have hmem : bv.val ∈ c.F := mem_of_mem_unbounded_of_boundOK (hrep bv hb) (by
      rw [hb]
      change |((bv.val : Dyadic) : ℚ)| ≤ ((bv.val : Dyadic) : ℚ)
      rw [abs_of_nonneg bv.2])
    refine not_overflows_of_abs_le c.defined hmem ?_
    have := abs_coe_real_le_of_boundOK hbd
    rwa [Dyadic.coe_real_add] at this

end Mpfx.Eft
