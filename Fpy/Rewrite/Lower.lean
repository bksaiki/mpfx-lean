import Fpy.Rewrite.Separate
import Mpfx.Rounding.Monotone
import Mpfx.Rounding.Parity

/-!
# Lowering a rounding (§5.2)

The rewrites of §5.2 on `x = round(t)` under a context `C`, after binding
`t` (`equiv_bind`):

* **Special** branches on NaN, the infinities and zero before rounding;
* **Overflow** tests `t` against the thresholds where `C` overflows, and
  otherwise rounds into `C`'s format without its bound;
* **Underflow** tests `t` against the smallest normal `2^(exp+p−1)`, and rounds
  into fixed point below it and into `C`'s format without `exp` above it;
* **FloatToFixed** rounds at the fixed position `max(logb(t) − p + 1, exp)`, or
  `logb(t) − p + 1` with no minimum exponent;
* **Scale** rounds `2⁻ᵏt` under `C` scaled by `2⁻ᵏ` and scales back; the
  draft's Rescale is the fixed-point case, rounding to an integer.

Each is an `Equiv` (`equiv_special`, `equiv_overflow`, `equiv_underflow`,
`equiv_floatToFixed`, `equiv_floatToFixed_expBot`, `equiv_scale`).

FloatToFixed and Scale rest on two rounding identities,
`rndUnbounded_eq_fixed` and `rndUnbounded_scale`: the integer step depends on
the format only through the parity of the floor point (`rndInt_congr`).
-/

namespace Fpy

open Mpfx

/-! ## Rounding identities -/

/-- The integer step agrees on two inputs with the same scaled mantissa and
sign, when the formats agree on the parity of the floor point off the grid. -/
theorem rndInt_congr {F G : FiniteFormat} {rm : RoundingMode} {x x' : ℝ} {e e' : ℤ}
    (hs : x' * (2 : ℝ) ^ (-e') = x * (2 : ℝ) ^ (-e)) (hx : 0 ≤ x' ↔ 0 ≤ x)
    (hodd : rm = .toOdd → (⌊x * (2 : ℝ) ^ (-e)⌋ : ℝ) ≠ x * (2 : ℝ) ^ (-e) →
      (G.IsOdd (Mpfx.Dyadic.ofIntZpow ⌊x * (2 : ℝ) ^ (-e)⌋ e') ↔
        F.IsOdd (Mpfx.Dyadic.ofIntZpow ⌊x * (2 : ℝ) ^ (-e)⌋ e)))
    (heven : rm = .nearest .toEven → (⌊x * (2 : ℝ) ^ (-e)⌋ : ℝ) ≠ x * (2 : ℝ) ^ (-e) →
      (G.IsEven (Mpfx.Dyadic.ofIntZpow ⌊x * (2 : ℝ) ^ (-e)⌋ e') ↔
        F.IsEven (Mpfx.Dyadic.ofIntZpow ⌊x * (2 : ℝ) ^ (-e)⌋ e))) :
    rndInt G rm x' e' = rndInt F rm x e := by
  unfold rndInt
  rw [hs]
  set s := x * (2 : ℝ) ^ (-e)
  cases rm with
  | toNegative | toPositive => rfl
  | toZero | awayZero =>
    dsimp only
    by_cases h : 0 ≤ x
    · rw [if_pos h, if_pos (hx.mpr h)]
    · rw [if_neg h, if_neg (mt hx.mp h)]
  | toOdd =>
    dsimp only
    by_cases h : (⌊s⌋ : ℝ) = s
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      by_cases ho : F.IsOdd (Mpfx.Dyadic.ofIntZpow ⌊s⌋ e)
      · rw [if_pos ho, if_pos ((hodd rfl h).mpr ho)]
      · rw [if_neg ho, if_neg (mt (hodd rfl h).mp ho)]
  | nearest tb =>
    cases tb with
    | awayZero =>
      dsimp only
      by_cases h : 0 ≤ x
      · simp only [h, hx.mpr h, if_true]
      · simp only [h, mt hx.mp h, if_false]
    | toEven =>
      dsimp only
      by_cases h₁ : s - ⌊s⌋ < 1 / 2
      · rw [if_pos h₁, if_pos h₁]
      · rw [if_neg h₁, if_neg h₁]
        have hne : (⌊s⌋ : ℝ) ≠ s := fun h' => h₁ (by rw [h']; norm_num)
        by_cases he : F.IsEven (Mpfx.Dyadic.ofIntZpow ⌊s⌋ e)
        · rw [if_pos ((heven rfl hne).mpr he), if_pos he]
        · rw [if_neg (mt (heven rfl hne).mp he), if_neg he]

theorem p_ne_one_of_top {F : FiniteFormat} (h : F.p = ⊤) : F.p ≠ ((1 : ℕ) : Prec) := by
  rw [h]; exact WithTop.top_ne_coe

/-- For `p ≠ 1`, rounding into `F` is rounding into a fixed-point format whose
quantum is `x`'s canonical exponent in `F`. -/
theorem rndUnbounded_eq_fixed {F G : FiniteFormat} {rm : RoundingMode}
    (hp1 : F.p ≠ ((1 : ℕ) : Prec)) {x : ℝ} (hGp : G.p = ⊤)
    (hGe : G.exp = ((F.canonicalExp x : ℤ) : QExp)) (hF : ¬ F.IsUndefined rm)
    (hG : ¬ G.IsUndefined rm) : rndUnbounded G rm x hG = rndUnbounded F rm x hF := by
  have he : G.canonicalExp x = F.canonicalExp x := canonicalExp_pTop hGp hGe x
  unfold rndUnbounded
  rw [he]
  congr 1
  refine rndInt_congr rfl Iff.rfl (fun _ h => ?_) (fun _ h => ?_)
  · have hG' := isOdd_neighbor_iff (p_ne_one_of_top hGp) (x := x) (by rwa [he])
      (Or.inl (by rw [he]))
    rw [he] at hG'
    rw [hG', isOdd_neighbor_iff hp1 h (Or.inl rfl)]
  · have hG' := isEven_neighbor_iff (p_ne_one_of_top hGp) (x := x) (by rwa [he])
      (Or.inl (by rw [he]))
    rw [he] at hG'
    rw [hG', isEven_neighbor_iff hp1 h (Or.inl rfl)]

/-- For `p ≠ 1`, rounding depends on the format only through the canonical exponent. -/
theorem rndUnbounded_congr {F G : FiniteFormat} {rm : RoundingMode}
    (hF1 : F.p ≠ ((1 : ℕ) : Prec)) (hG1 : G.p ≠ ((1 : ℕ) : Prec)) {x : ℝ}
    (he : G.canonicalExp x = F.canonicalExp x) (hF : ¬ F.IsUndefined rm)
    (hG : ¬ G.IsUndefined rm) : rndUnbounded G rm x hG = rndUnbounded F rm x hF := by
  let H : FiniteFormat :=
    ⟨{ F.toFormat with p := ⊤, exp := ((F.canonicalExp x : ℤ) : QExp) }, .inr (by simp),
      by simp⟩
  have hH : ¬ H.IsUndefined rm := fun h => p_ne_one_of_top rfl h.1
  exact (rndUnbounded_eq_fixed hG1 rfl (by rw [he]) hG hH).symm.trans
    (rndUnbounded_eq_fixed hF1 rfl rfl hF hH)

/-- Below the smallest normal `2^(e+p−1)`, the canonical exponent is `e`. -/
theorem canonicalExp_of_lt {F : FiniteFormat} {p : ℕ} {e : ℤ} (hp : F.p = p)
    (he : F.exp = (e : QExp)) {y : ℝ} (hy : |y| < 2 ^ (e + p - 1)) : F.canonicalExp y = e := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact canonicalExp_zero F he
  have := (Int.lt_zpow_iff_log_lt one_lt_two (abs_pos.mpr hy0)).mp (by exact_mod_cast hy)
  exact canonicalExp_subnormal hp he hy0 (by omega)

/-- From the smallest normal `2^(e+p−1)` up, the canonical exponent is `log₂|y| + 1 − p`. -/
theorem canonicalExp_of_le {F : FiniteFormat} {p : ℕ} {e : ℤ} (hp : F.p = p)
    (he : F.exp = (e : QExp)) {y : ℝ} (hy : 2 ^ (e + p - 1) ≤ |y|) :
    F.canonicalExp y = Int.log 2 |y| + 1 - p := by
  have hy0 : y ≠ 0 := abs_pos.mp ((zpow_pos two_pos _).trans_le hy)
  have := (Int.zpow_le_iff_le_log one_lt_two (abs_pos.mpr hy0)).mp (by exact_mod_cast hy)
  exact canonicalExp_closed hp hy0 (by rw [he]; exact_mod_cast (by omega : e ≤ _))

/-! ### Scaling a format by `2⁻ᵏ`

`G` is `F` scaled by `2⁻ᵏ` when `G.p = F.p` and `G.exp = F.exp − k`. -/

theorem canonicalExp_scale {F G : FiniteFormat} {k : ℤ} (hp : G.p = F.p)
    (he : G.exp = F.exp.map (· - k)) {x : ℝ} (hx : x ≠ 0) :
    G.canonicalExp (2 ^ (-k) * x) = F.canonicalExp x - k := by
  have hx' : (2 : ℝ) ^ (-k) * x ≠ 0 := mul_ne_zero (zpow_ne_zero _ two_ne_zero) hx
  have hlog : Int.log 2 |2 ^ (-k) * x| = Int.log 2 |x| - k := by
    rw [mul_comm, log_abs_real_mul_zpow hx]; ring
  unfold FiniteFormat.canonicalExp
  rw [hp, he]
  cases hFp : F.p using ENat.recTopCoe with
  | top =>
    cases hFe : F.exp using QExp.recBotCoe with
    | bot => exact (F.finite.elim (· hFp) (· hFe)).elim
    | coe e => rfl
  | coe p =>
    cases hFe : F.exp using QExp.recBotCoe with
    | bot => simp only [WithBot.map_bot, if_neg hx, if_neg hx', hlog]; omega
    | coe e => simp only [WithBot.map_coe, if_neg hx, if_neg hx', hlog]; omega

/-- A nonzero `y` is a multiple of its canonical step in `F` exactly when
`2⁻ᵏy` is one in `G`, with the same significand. -/
theorem eq_mul_canonicalExp_scale {F G : FiniteFormat} {k : ℤ} (hp : G.p = F.p)
    (he : G.exp = F.exp.map (· - k)) {y y' : Mpfx.Dyadic} (hy : (y' : ℝ) = 2 ^ (-k) * y)
    (hy0 : (y : ℝ) ≠ 0) (m : ℤ) :
    (y' : ℝ) = m * 2 ^ G.canonicalExp y' ↔ (y : ℝ) = m * 2 ^ F.canonicalExp y := by
  rw [hy, canonicalExp_scale hp he hy0, sub_eq_neg_add, zpow_add₀ two_ne_zero, mul_left_comm,
    mul_right_inj' (zpow_ne_zero _ two_ne_zero)]

theorem mem_unbounded_scale {F G : FiniteFormat} {k : ℤ} (hp : G.p = F.p)
    (he : G.exp = F.exp.map (· - k)) {y y' : Mpfx.Dyadic} (hy : (y' : ℝ) = 2 ^ (-k) * y) :
    y' ∈ G.unbounded ↔ y ∈ F.unbounded := by
  by_cases hy0 : (y : ℝ) = 0
  · obtain rfl : y' = 0 := Mpfx.Dyadic.ext_real (by simp [hy, hy0])
    obtain rfl : y = 0 := Mpfx.Dyadic.ext_real (by simp [hy0])
    exact iff_of_true G.unbounded.zero_mem F.unbounded.zero_mem
  have h := eq_mul_canonicalExp_scale hp he hy hy0
  exact ⟨fun hm => let ⟨m, hm⟩ := G.exists_mul_zpow_canonicalExp hm
      F.mem_unbounded_of_mul_zpow_canonicalExp ((h m).mp hm),
    fun hm => let ⟨m, hm⟩ := F.exists_mul_zpow_canonicalExp hm
      G.mem_unbounded_of_mul_zpow_canonicalExp ((h m).mpr hm)⟩

/-- Parity is invariant under scaling, except at `p = 1` with no minimum
quantum, where it counts exponents from `0`. -/
theorem isOdd_scale {F G : FiniteFormat} {k : ℤ} (hp : G.p = F.p)
    (he : G.exp = F.exp.map (· - k)) (h1 : F.p = ((1 : ℕ) : Prec) → F.exp ≠ ⊥)
    {y y' : Mpfx.Dyadic} (hy : (y' : ℝ) = 2 ^ (-k) * y) : G.IsOdd y' ↔ F.IsOdd y := by
  rw [FiniteFormat.isOdd_iff_canonical, FiniteFormat.isOdd_iff_canonical, hp]
  by_cases hy0 : (y : ℝ) = 0
  · simp [hy, hy0]
  refine and_congr ⟨fun _ => hy0, fun _ => hy ▸ mul_ne_zero (zpow_ne_zero _ two_ne_zero) hy0⟩
    (exists_congr fun m => and_congr (eq_mul_canonicalExp_scale hp he hy hy0 m) ?_)
  split_ifs with h
  · obtain ⟨e, hFe⟩ := WithBot.ne_bot_iff_exists.mp (h1 h)
    rw [he, ← hFe, hy, canonicalExp_scale hp he hy0, WithBot.map_coe, WithBot.unbotD_coe,
      WithBot.unbotD_coe, show F.canonicalExp y - k - (e - k) + 1 = F.canonicalExp y - e + 1 by
        ring]
  · rfl

theorem isEven_scale {F G : FiniteFormat} {k : ℤ} (hp : G.p = F.p)
    (he : G.exp = F.exp.map (· - k)) (h1 : F.p = ((1 : ℕ) : Prec) → F.exp ≠ ⊥)
    {y y' : Mpfx.Dyadic} (hy : (y' : ℝ) = 2 ^ (-k) * y) : G.IsEven y' ↔ F.IsEven y :=
  and_congr (mem_unbounded_scale hp he hy) (not_congr (isOdd_scale hp he h1 hy))

/-- Rounding into `F` is `2ᵏ` times rounding `2⁻ᵏx` into `F` scaled by `2⁻ᵏ`. -/
theorem rndUnbounded_scale {F G : FiniteFormat} {rm : RoundingMode} {k : ℤ}
    (hp : G.p = F.p) (he : G.exp = F.exp.map (· - k)) (x : ℝ) (hF : ¬ F.IsUndefined rm)
    (hG : ¬ G.IsUndefined rm) :
    ((rndUnbounded F rm x hF : Mpfx.Dyadic) : ℝ) =
      2 ^ k * (rndUnbounded G rm (2 ^ (-k) * x) hG : Mpfx.Dyadic) := by
  by_cases hx : x = 0
  · subst hx
    rw [mul_zero, RoundsFinite.eq_zero_of_zero (rndUnbounded_satisfies F rm 0 hF),
      RoundsFinite.eq_zero_of_zero (rndUnbounded_satisfies G rm 0 hG)]
    simp
  have hz : ∀ m : ℤ, ((Mpfx.Dyadic.ofIntZpow m (F.canonicalExp x - k) : Mpfx.Dyadic) : ℝ) =
      2 ^ (-k) * (Mpfx.Dyadic.ofIntZpow m (F.canonicalExp x) : Mpfx.Dyadic) := fun m => by
    rw [Mpfx.Dyadic.coe_ofIntZpow, Mpfx.Dyadic.coe_ofIntZpow, sub_eq_neg_add,
      zpow_add₀ two_ne_zero]
    ring
  have hint : rndInt G rm (2 ^ (-k) * x) (F.canonicalExp x - k) =
      rndInt F rm x (F.canonicalExp x) :=
    rndInt_congr (by rw [mul_comm (2 ^ (-k) : ℝ), mul_assoc, ← zpow_add₀ two_ne_zero,
        show -k + -(F.canonicalExp x - k) = -F.canonicalExp x by ring])
      (mul_nonneg_iff_of_pos_left (zpow_pos two_pos _))
      (fun hrm _ => isOdd_scale hp he (fun h1 h2 => hF ⟨h1, h2, Or.inl hrm⟩) (hz _))
      (fun hrm _ => isEven_scale hp he (fun h1 h2 => hF ⟨h1, h2, Or.inr hrm⟩) (hz _))
  unfold rndUnbounded
  rw [canonicalExp_scale hp he hx, hint, hz, ← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel,
    zpow_zero, one_mul]

/-- Overflow's threshold condition, by monotonicity: if `±θ` round in bound and
every input beyond them rounds out of bound, `F` overflows exactly beyond `±θ`. -/
theorem overflows_iff_of_threshold {F : FiniteFormat} {rm : RoundingMode}
    (h : ¬ F.IsUndefined rm) {θ : ℝ} (hlo : Format.boundOK F.b (rndUnbounded F rm (-θ) h))
    (hhi : Format.boundOK F.b (rndUnbounded F rm θ h))
    (hout : ∀ y, y < -θ ∨ θ < y → ¬ Format.boundOK F.b (rndUnbounded F rm y h)) (y : ℝ) :
    Overflows F rm y ↔ y < -θ ∨ θ < y := by
  refine ⟨fun ⟨z, hz, hnb⟩ => ?_, fun hy => ⟨_, rndUnbounded_satisfies F rm y h, hout y hy⟩⟩
  rw [RoundsFinite.unique h hz (rndUnbounded_satisfies F rm y h)] at hnb
  by_contra hy
  push Not at hy
  exact hnb (boundOK_of_between hlo hhi
    (RoundsFinite.mono h hy.1 (rndUnbounded_satisfies _ _ _ _) (rndUnbounded_satisfies _ _ _ _))
    (RoundsFinite.mono h hy.2 (rndUnbounded_satisfies _ _ _ _) (rndUnbounded_satisfies _ _ _ _)))

/-! ## Roundings of FPy's contexts -/

theorem boundOK_top (d : Mpfx.Dyadic) : Format.boundOK ⊤ d := trivial

namespace RoundCtx

theorem round_of_overflows (c : RoundCtx) {y : ℝ} (h : Overflows c.F c.rm y) :
    c.round (.finite y) = (c.O.map (decide (y < 0))).toReal := by
  simp only [RoundCtx.round, rnd_of_overflows c.defined h]

/-- A context into `F` without its bound rounds without overflow. -/
theorem round_unbounded {c c' : RoundCtx} (hF : c'.F = c.F.unbounded) (hrm : c'.rm = c.rm)
    (y : ℝ) :
    c'.round (.finite y) = .finite ((rndUnbounded c.F c.rm y c.defined : Mpfx.Dyadic) : ℝ) := by
  obtain ⟨F', S', O', rm', h'⟩ := c'
  simp only at hF hrm
  subst hF hrm
  rw [round_finite]
  dsimp only
  rw [FiniteFormat.unbounded_b, if_pos (boundOK_top _)]
  rfl

/-- Without overflow, rounding under `c` is rounding without its bound. -/
theorem round_of_not_overflows {c c' : RoundCtx} (hF : c'.F = c.F.unbounded) (hrm : c'.rm = c.rm)
    {y : ℝ} (h : ¬ Overflows c.F c.rm y) : c'.round (.finite y) = c.round (.finite y) := by
  rw [round_unbounded hF hrm, round_finite, if_pos]
  by_contra hb
  exact h ⟨_, rndUnbounded_satisfies c.F c.rm y c.defined, hb⟩

/-- `c'` has `c`'s bound, mode and overflow values, so it differs at most in `p` and
`exp`. -/
structure Regrid (c c' : RoundCtx) : Prop where
  b : c'.F.b = c.F.b
  rm : c'.rm = c.rm
  O : c'.O.map = c.O.map

/-- Contexts that differ only in `p ≠ 1` and `exp` agree on `y` where they give it the
same canonical exponent. -/
theorem Regrid.round {c c' : RoundCtx} (h : c.Regrid c') (hp1 : c.F.p ≠ ((1 : ℕ) : Prec))
    (hp1' : c'.F.p ≠ ((1 : ℕ) : Prec)) {y : ℝ}
    (he : c'.F.canonicalExp y = c.F.canonicalExp y) :
    c'.round (.finite y) = c.round (.finite y) := by
  obtain ⟨F', S', O', rm', h'⟩ := c'
  obtain ⟨hb, hrm, hO⟩ := h
  simp only at hb hrm hO hp1' he
  subst hrm
  rw [round_finite, round_finite]
  dsimp only
  rw [hb, hO, rndUnbounded_congr hp1 hp1' he c.defined h']

/-- `c` rounds into `𝒜(∞, n, ∞)` under `rm`. -/
structure IsFixed (c : RoundCtx) (n : ℤ) (rm : RoundingMode) : Prop where
  p : c.F.p = ⊤
  exp : c.F.exp = (n : QExp)
  b : c.F.b = ⊤
  rm : c.rm = rm

theorem IsFixed.round {c : RoundCtx} {n : ℤ} {rm : RoundingMode} (h : c.IsFixed n rm)
    (y : ℝ) : c.round (.finite y) = .finite (rndInt c.F rm y n * 2 ^ n) := by
  rw [round_finite, h.b, if_pos (boundOK_top _)]
  simp only [rndUnbounded, canonicalExp_pTop h.p h.exp, Mpfx.Dyadic.coe_ofIntZpow, h.rm]

/-- FloatToFixed on contexts: `c'` rounds into the fixed-point format at `y`'s
canonical exponent in `c`'s format, with `c`'s mode. -/
theorem round_fixed {c c' : RoundCtx} (hp1 : c.F.p ≠ ((1 : ℕ) : Prec)) (hb : c.F.b = ⊤)
    (hp' : c'.F.p = ⊤) (hb' : c'.F.b = ⊤) (hrm : c'.rm = c.rm) {y : ℝ}
    (he : c'.F.exp = ((c.F.canonicalExp y : ℤ) : QExp)) :
    c'.round (.finite y) = c.round (.finite y) := by
  obtain ⟨F', S', O', rm', h'⟩ := c'
  simp only at hp' hb' hrm he
  subst hrm
  rw [round_finite, round_finite]
  dsimp only
  rw [hb, hb', if_pos (boundOK_top _), if_pos (boundOK_top _),
    rndUnbounded_eq_fixed hp1 hp' he c.defined h']

/-- `c₀` is `c` scaled by `2⁻ᵏ`: `c` rounds into `𝒜(p, exp, b)` and `c₀` into
`𝒜(p, exp − k, 2⁻ᵏb)` with the same mode, and `c`'s special and overflow values
are `2ᵏ` times `c₀`'s. -/
structure Scaled (c c₀ : RoundCtx) (k : ℤ) : Prop where
  p : c₀.F.p = c.F.p
  exp : c₀.F.exp = c.F.exp.map (· - k)
  rm : c₀.rm = c.rm
  bound : ∀ y y₀ : Mpfx.Dyadic, (y : ℝ) = 2 ^ k * y₀ →
    (Format.boundOK c.F.b y ↔ Format.boundOK c₀.F.b y₀)
  special : ∀ s, (c.S.map s).toReal = Num.mul (.finite (2 ^ k)) (c₀.S.map s).toReal
  overflow : ∀ neg, (c.O.map neg).toReal = Num.mul (.finite (2 ^ k)) (c₀.O.map neg).toReal

/-- Scale on contexts. -/
theorem round_scale {c c₀ : RoundCtx} {k : ℤ} (h : c.Scaled c₀ k) (v : Num) :
    c.round v = Num.mul (.finite (2 ^ k)) (c₀.round (Num.mul (.finite (2 ^ (-k))) v)) := by
  obtain ⟨F₀, S₀, O₀, rm₀, h₀⟩ := c₀
  have hrm : rm₀ = c.rm := h.rm
  subst hrm
  have h2 : (2 : ℝ) ^ (-k) ≠ 0 := zpow_ne_zero _ two_ne_zero
  have h2' : ¬ (2 : ℝ) ^ (-k) < 0 := not_lt.mpr (zpow_pos two_pos _).le
  rcases v with y | (neg | _)
  · have hy := rndUnbounded_scale h.p h.exp y c.defined h₀
    have hm : Num.mul (.finite (2 ^ (-k))) (.finite y) = .finite (2 ^ (-k) * y) := rfl
    rw [hm, round_finite, round_finite]
    set yU := rndUnbounded c.F c.rm y c.defined
    set y₀ := rndUnbounded F₀ c.rm (2 ^ (-k) * y) h₀
    by_cases hbd : Format.boundOK c.F.b yU
    · rw [if_pos hbd, if_pos ((h.bound _ _ hy).mp hbd)]
      simp only [Num.mul, hy]
    · rw [if_neg hbd, if_neg (mt (h.bound _ _ hy).mpr hbd), h.overflow]
      congr 4
      rw [← Mpfx.Dyadic.coe_real_lt_zero_iff, ← Mpfx.Dyadic.coe_real_lt_zero_iff, hy]
      have h2k : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
      refine propext ⟨fun h' => ?_, fun h' => mul_neg_of_pos_of_neg h2k h'⟩
      by_contra h''
      exact absurd h' (not_lt.mpr (mul_nonneg h2k.le (not_lt.mp h'')))
  · simp only [Num.mul, h2, h2', decide_false, Bool.xor_false, if_false, round_special]
    exact h.special _
  · exact h.special _

end RoundCtx

/-! ## The rewrites -/

variable {decode : List (Label × Val) → Option RoundCtx} {Φ : Program (fpy decode)}
  {D : FormatDomain} {Γ : AEnv D} {X : Set Var}

theorem exec_round {σ : Store} {C : Val} {r : Num → Num} {x t : Var} {u : Num}
    (hr : C.rnd (fpy decode) = some r) (ht : σ t = some (.num u)) :
    Exec Φ σ C (.assign x (.arithOp .round [.var t])) (.normal (σ.update x (.num (r u)))) :=
  .assign (.arith (ns := [u]) (.cons (.var ht) .nil) rfl hr)

theorem exec_round_inv {σ : Store} {C : Val} {r : Num → Num} {x t : Var} {o : Outcome}
    (hr : C.rnd (fpy decode) = some r) (h : Exec Φ σ C (.assign x (.arithOp .round [.var t])) o) :
    ∃ u, σ t = some (.num u) ∧ o = .normal (σ.update x (.num (r u))) := by
  obtain ⟨u, ht⟩ : ∃ u, σ t = some (.num u) := by
    cases h with
    | assign he =>
      obtain ⟨u, hu⟩ := he.num_of_arith (List.mem_singleton_self _)
      exact ⟨u, eval_var_inv hu⟩
  exact ⟨u, ht, Exec.det _ h (exec_round hr ht)⟩

/-- Overflow's test: `<` if `s`, else `≤`. -/
def cmpOp (s : Bool) : ExactOp := bif s then .lt else .le

/-- `u < v` if `s`, else `u ≤ v`. -/
noncomputable def numCmp (s : Bool) (u v : Num) : Bool := bif s then Num.lt u v else Num.le u v

theorem eval_numCmp {σ : Store} {C : Val} (s : Bool) {e₁ e₂ : Expr (fpy decode)} {u v : Num}
    (h₁ : Eval Φ σ C e₁ (.num u)) (h₂ : Eval Φ σ C e₂ (.num v)) :
    Eval Φ σ C (.exactOp (cmpOp s) [e₁, e₂]) (.bool (numCmp s u v)) := by
  cases s <;> exact .exact (.cons h₁ (.cons h₂ .nil)) rfl

theorem le_of_numCmp {s : Bool} {a b : ℝ} (h : numCmp s (.finite a) (.finite b) = true) :
    a ≤ b := by
  cases s
  · simp only [numCmp, cond_false, Num.le, Num.lt, Num.eq, Bool.or_eq_true,
      decide_eq_true_eq] at h
    exact le_iff_lt_or_eq.mpr h
  · simp only [numCmp, cond_true, Num.lt, decide_eq_true_eq] at h
    exact h.le

theorem num_of_isNaN {σ : Store} {C : Val} {t : Var} {v : Val}
    (h : Eval Φ σ C (.exactOp .isNaN [.var t]) v) : ∃ u, σ t = some (.num u) := by
  obtain ⟨w, hx, hev⟩ : ∃ w, σ t = some w ∧ ExactOp.eval .isNaN [w] = some v := by
    cases h with
    | exact hl hev => cases hl with
      | cons hv hl => cases hl; cases hv with | var hx => exact ⟨_, hx, hev⟩
  rcases w with _ | u | _ | _ | _ | _ <;> first | exact ⟨u, hx⟩ | cases hev

theorem num_of_eq {σ : Store} {C : Val} {t : Var} {c : Num} {v : Val}
    (h : Eval Φ σ C (.exactOp .eq [.var t, .num c]) v) : ∃ u, σ t = some (.num u) := by
  obtain ⟨w, hx, hev⟩ : ∃ w, σ t = some w ∧ ExactOp.eval .eq [w, .num c] = some v := by
    cases h with
    | exact hl hev => cases hl with
      | cons hv hl => cases hl with
        | cons hc hl => cases hl; cases hc; cases hv with | var hx => exact ⟨_, hx, hev⟩
  rcases w with _ | u | _ | _ | _ | _ <;> first | exact ⟨u, hx⟩ | cases hev

theorem num_of_cmp {σ : Store} {C : Val} {s : Bool} {t : Var} {c : Num} {v : Val}
    (h : Eval Φ σ C (.exactOp (cmpOp s) [.num c, .var t]) v) : ∃ u, σ t = some (.num u) := by
  obtain ⟨w, hx, hev⟩ : ∃ w, σ t = some w ∧ ExactOp.eval (cmpOp s) [.num c, w] = some v := by
    cases h with
    | exact hl hev => cases hl with
      | cons hc hl => cases hl with
        | cons hv hl => cases hl; cases hc; cases hv with | var hx => exact ⟨_, hx, hev⟩
  cases s <;> rcases w with _ | u | _ | _ | _ | _ <;> first | exact ⟨u, hx⟩ | cases hev

/-! ### Special -/

/-- Special's NaN branch, if kept: `if isnan(t) then x = C(NaN) else s`. -/
def nanBranch (r : Num → Num) (kn : Bool) (x t : Var) (s : Stmt (fpy decode)) :
    Stmt (fpy decode) :=
  bif kn then .ite (.exactOp .isNaN [.var t]) (.assign x (.num (r (.special .nan)))) s else s

/-- Special's branch on `±∞` or `0`, if kept: `if t == c then x = d else s`. -/
def eqBranch (k : Bool) (x t : Var) (c d : Num) (s : Stmt (fpy decode)) : Stmt (fpy decode) :=
  bif k then .ite (.exactOp .eq [.var t, .num c]) (.assign x (.num d)) s else s

theorem exec_nanBranch {σ : Store} {C : Val} {r : Num → Num} {x t : Var} {u : Num}
    {s : Stmt (fpy decode)} (ht : σ t = some (.num u))
    (hs : Exec Φ σ C s (.normal (σ.update x (.num (r u))))) (kn : Bool) :
    Exec Φ σ C (nanBranch r kn x t s) (.normal (σ.update x (.num (r u)))) := by
  cases kn
  · exact hs
  · rcases u with y | (_ | _)
    · exact .iteFalse (.exact (.cons (.var ht) .nil) rfl) hs
    · exact .iteFalse (.exact (.cons (.var ht) .nil) rfl) hs
    · exact .iteTrue (.exact (.cons (.var ht) .nil) rfl) (.assign .num)

theorem exec_eqBranch {σ : Store} {C : Val} {r : Num → Num} {x t : Var} {u c d : Num}
    {s : Stmt (fpy decode)} (hd : r c = d) (ht : σ t = some (.num u))
    (hs : Exec Φ σ C s (.normal (σ.update x (.num (r u))))) (k : Bool) :
    Exec Φ σ C (eqBranch k x t c d s) (.normal (σ.update x (.num (r u)))) := by
  cases k
  · exact hs
  · have he : Eval Φ σ C (.exactOp .eq [.var t, .num c]) (.bool (Num.eq u c)) :=
      .exact (.cons (.var ht) (.cons .num .nil)) rfl
    cases hb : Num.eq u c
    · exact .iteFalse (hb ▸ he) hs
    · obtain rfl : u = c := by
        rcases u with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> simp_all [Num.eq]
      rw [hd]
      exact .iteTrue (hb ▸ he) (.assign .num)

theorem num_of_nanBranch {σ : Store} {C : Val} {r : Num → Num} {kn : Bool} {x t : Var}
    {s : Stmt (fpy decode)} {o : Outcome} (h : Exec Φ σ C (nanBranch r kn x t s) o)
    (hs : ∀ o, Exec Φ σ C s o → ∃ u, σ t = some (.num u)) : ∃ u, σ t = some (.num u) := by
  cases kn
  · exact hs o h
  · obtain ⟨_, he⟩ := Exec.ite_guard h
    exact num_of_isNaN he

theorem num_of_eqBranch {σ : Store} {C : Val} {k : Bool} {x t : Var} {c d : Num}
    {s : Stmt (fpy decode)} {o : Outcome} (h : Exec Φ σ C (eqBranch k x t c d s) o)
    (hs : ∀ o, Exec Φ σ C s o → ∃ u, σ t = some (.num u)) : ∃ u, σ t = some (.num u) := by
  cases k
  · exact hs o h
  · obtain ⟨_, he⟩ := Exec.ite_guard h
    exact num_of_eq he

/-- **Special**: `[C] x = round(t) ⇝ if isnan(t) then x = C(NaN) elif t == −∞ then
x = C(−∞) elif t == +∞ then x = C(+∞) elif t == 0 then x = 0 else x = round(t)`, for a
context whose rounding function `r` fixes `0` (every Mpfx context, `RoundCtx.round_zero`).
Any branch may be omitted (`kn`, `kneg`, `kpos`, `kz` false). -/
theorem equiv_special {C : Val} {r : Num → Num} {x t : Var}
    (hr : C.rnd (fpy decode) = some r) (h0 : r (.finite 0) = .finite 0)
    (kn kneg kpos kz : Bool) :
    Equiv Φ X Γ (some C) (.assign x (.arithOp .round [.var t]))
      (nanBranch r kn x t
        (eqBranch kneg x t (.special (.inf true)) (r (.special (.inf true)))
        (eqBranch kpos x t (.special (.inf false)) (r (.special (.inf false)))
        (eqBranch kz x t (.finite 0) (.finite 0) (.assign x (.arithOp .round [.var t])))))) := by
  refine Equiv.of_fwd (fun σ C₀ o _ hκ hs => ?_) (fun σ C₀ o' _ hκ hs => ?_) <;>
    obtain rfl := hκ C rfl
  · obtain ⟨u, ht, rfl⟩ := exec_round_inv hr hs
    exact ⟨_, exec_nanBranch ht (exec_eqBranch rfl ht (exec_eqBranch rfl ht
      (exec_eqBranch h0 ht (exec_round hr ht) kz) kpos) kneg) kn, Store.Agree.refl _⟩
  · obtain ⟨u, ht⟩ := num_of_nanBranch hs fun _ h => num_of_eqBranch h fun _ h =>
      num_of_eqBranch h fun _ h => num_of_eqBranch h fun _ h =>
        (exec_round_inv hr h).imp fun _ h => h.1
    exact ⟨_, exec_round hr ht⟩

/-! ### Overflow -/

/-- **Overflow**: `[C] x = round(t) ⇝ if t ⋈⁺ τ⁺ then x = ovf(+) elif t ⋈⁻ τ⁻ then
x = ovf(−) else with C' in x = round(t)`, where `C` overflows exactly where a test holds
(`hτ`, so `τ±` depend only on `C`'s format and mode), `C'` rounds into `C`'s format without
its bound, and `t` is finite. Each `⋈` is `<` or `≤` (`sp`, `sn`). -/
theorem equiv_overflow {C C' : Val} {c c' : RoundCtx} {ce : Expr (fpy decode)} {x t : Var}
    {sp sn : Bool} {τp τn : ℝ} (hC : C.rnd (fpy decode) = some c.round) (hce : Denotes Φ ce C')
    (hC' : C'.rnd (fpy decode) = some c'.round) (hF : c'.F = c.F.unbounded) (hrm : c'.rm = c.rm)
    (hτp : 0 ≤ τp) (hτn : τn < 0)
    (hτ : ∀ y, Overflows c.F c.rm y ↔
      numCmp sp (.finite τp) (.finite y) = true ∨ numCmp sn (.finite y) (.finite τn) = true)
    (hfin : ∀ σ, Γ.Holds σ → ∀ u, σ t = some (.num u) → ∃ y, u = .finite y) :
    Equiv Φ X Γ (some C) (.assign x (.arithOp .round [.var t]))
      (.ite (.exactOp (cmpOp sp) [.num (.finite τp), .var t])
        (.assign x (.num (c.O.map false).toReal))
        (.ite (.exactOp (cmpOp sn) [.var t, .num (.finite τn)])
          (.assign x (.num (c.O.map true).toReal))
          (.withCtx ce (.assign x (.arithOp .round [.var t]))))) := by
  refine Equiv.of_fwd (fun σ C₀ o hΓ hκ hs => ?_) (fun σ C₀ o' _ hκ hs => ?_) <;>
    obtain rfl := hκ C rfl
  · obtain ⟨u, ht, rfl⟩ := exec_round_inv hC hs
    obtain ⟨y, rfl⟩ := hfin σ hΓ u ht
    refine ⟨.normal (σ.update x (.num (c.round (.finite y)))), ?_, Store.Agree.refl _⟩
    have hp := eval_numCmp (Φ := Φ) (C := C) sp (.num (n := .finite τp)) (.var ht)
    have hn := eval_numCmp (Φ := Φ) (C := C) sn (.var ht) (.num (n := .finite τn))
    cases hgp : numCmp sp (.finite τp) (.finite y)
    · cases hgn : numCmp sn (.finite y) (.finite τn)
      · refine .iteFalse (hgp ▸ hp) (.iteFalse (hgn ▸ hn) ?_)
        rw [← RoundCtx.round_of_not_overflows hF hrm (by simp [hτ, hgp, hgn])]
        exact .withCtx ((hce σ C').mpr rfl) (Val.isCtx_of_rnd hC') (exec_round hC' ht)
      · refine .iteFalse (hgp ▸ hp) (.iteTrue (hgn ▸ hn) ?_)
        rw [c.round_of_overflows ((hτ y).mpr (.inr hgn)),
          decide_eq_true ((le_of_numCmp hgn).trans_lt hτn)]
        exact .assign .num
    · refine .iteTrue (hgp ▸ hp) ?_
      rw [c.round_of_overflows ((hτ y).mpr (.inl hgp)),
        decide_eq_false (not_lt.mpr (hτp.trans (le_of_numCmp hgp)))]
      exact .assign .num
  · obtain ⟨_, he⟩ := hs.ite_guard
    obtain ⟨u, ht⟩ := num_of_cmp he
    exact ⟨_, exec_round hC ht⟩

/-! ### Underflow -/

/-- **Underflow**: `[C] x = round(t) ⇝ if −θ < t and t < θ then with C_s in x = round(t)
else with C_n in x = round(t)`, `θ = 2^(e+p−1)`, where `C` rounds into `𝒜(p, e, b)` with
`p ≠ 1`, `C_s` into `𝒜(∞, e, b)`, and `C_n` into `𝒜(p, −∞, b)` with `C`'s special values;
all three share `b`, the mode and the overflow values. -/
theorem equiv_underflow {C Cs Cn : Val} {c cs cn : RoundCtx} {es en : Expr (fpy decode)}
    {x t : Var} {p : ℕ} {e : ℤ} (hC : C.rnd (fpy decode) = some c.round) (hp : c.F.p = p)
    (hp1 : p ≠ 1) (he : c.F.exp = (e : QExp)) (hes : Denotes Φ es Cs)
    (hCs : Cs.rnd (fpy decode) = some cs.round) (hcs : c.Regrid cs) (hsp : cs.F.p = ⊤)
    (hse : cs.F.exp = (e : QExp)) (hen : Denotes Φ en Cn)
    (hCn : Cn.rnd (fpy decode) = some cn.round) (hcn : c.Regrid cn) (hnp : cn.F.p = p)
    (hne : cn.F.exp = ⊥) (hnS : cn.S.map = c.S.map) :
    Equiv Φ X Γ (some C) (.assign x (.arithOp .round [.var t]))
      (.ite (.exactOp .and [.exactOp .lt [.num (.finite (-2 ^ (e + p - 1))), .var t],
          .exactOp .lt [.var t, .num (.finite (2 ^ (e + p - 1)))]])
        (.withCtx es (.assign x (.arithOp .round [.var t])))
        (.withCtx en (.assign x (.arithOp .round [.var t])))) := by
  have hp1' : c.F.p ≠ ((1 : ℕ) : Prec) := by rw [hp]; exact_mod_cast hp1
  refine Equiv.of_fwd (fun σ C₀ o _ hκ hs => ?_) (fun σ C₀ o' _ hκ hs => ?_) <;>
    obtain rfl := hκ C rfl
  · obtain ⟨u, ht, rfl⟩ := exec_round_inv hC hs
    refine ⟨.normal (σ.update x (.num (c.round u))), ?_, Store.Agree.refl _⟩
    have hg : Eval Φ σ C (.exactOp .and [.exactOp .lt [.num (.finite (-2 ^ (e + p - 1))), .var t],
        .exactOp .lt [.var t, .num (.finite (2 ^ (e + p - 1)))]])
        (.bool (Num.lt (.finite (-2 ^ (e + p - 1))) u && Num.lt u (.finite (2 ^ (e + p - 1))))) :=
      .exact (.cons (.exact (.cons .num (.cons (.var ht) .nil)) rfl)
        (.cons (.exact (.cons (.var ht) (.cons .num .nil)) rfl) .nil)) rfl
    cases hb : (Num.lt (.finite (-2 ^ (e + p - 1))) u && Num.lt u (.finite (2 ^ (e + p - 1))))
    · rw [hb] at hg
      refine .iteFalse hg ?_
      have : cn.round u = c.round u := by
        rcases u with y | s
        · refine hcn.round hp1' (by rw [hnp]; exact_mod_cast hp1) ?_
          have hy : 2 ^ (e + p - 1) ≤ |y| := by
            rw [le_abs']
            simp only [Num.lt, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at hb
            rcases hb with hb | hb
            · exact .inl (by linarith)
            · exact .inr hb
          rw [canonicalExp_of_le hp he hy,
            canonicalExp_expBot hnp hne (abs_pos.mp ((zpow_pos two_pos _).trans_le hy))]
        · simp only [RoundCtx.round_special, hnS]
      rw [← this]
      exact .withCtx ((hen σ Cn).mpr rfl) (Val.isCtx_of_rnd hCn) (exec_round hCn ht)
    · rw [hb] at hg
      refine .iteTrue hg ?_
      rcases u with y | (⟨_ | _⟩ | _)
      · simp only [Num.lt, Bool.and_eq_true, decide_eq_true_eq] at hb
        have hy : |y| < 2 ^ (e + p - 1) := abs_lt.mpr hb
        rw [← hcs.round hp1' (p_ne_one_of_top hsp)
          (by rw [canonicalExp_pTop hsp hse, canonicalExp_of_lt hp he hy])]
        exact .withCtx ((hes σ Cs).mpr rfl) (Val.isCtx_of_rnd hCs) (exec_round hCs ht)
      all_goals simp [Num.lt] at hb
  · obtain ⟨_, hg⟩ := hs.ite_guard
    obtain ⟨u, ht⟩ : ∃ u, σ t = some (.num u) := by
      cases hg with
      | exact hl _ => cases hl with | cons ha _ => exact num_of_cmp (s := true) ha
    exact ⟨_, exec_round hC ht⟩

/-- A quantum exponent as a number, with `⊥` as `−∞`. -/
def qexpNum (e : QExp) : Num :=
  QExp.recBotCoe (C := fun _ => Num) (.special (.inf true)) (fun k => .finite k) e

/-- With `exp = ⊥`, `logb(y) + (1 − p)` is `y`'s canonical exponent. -/
theorem num_canonicalExp_expBot {F : FiniteFormat} {p : ℕ} (hp : F.p = p) (hexp : F.exp = ⊥)
    {y : ℝ} (hy : y ≠ 0) :
    Num.add (Num.logb (.finite y)) (.finite (1 - p)) = .finite (F.canonicalExp y : ℝ) := by
  rw [show Num.logb (.finite y) = .finite (Int.log 2 |y| : ℝ) by simp [Num.logb, hy],
    canonicalExp_expBot hp hexp hy]
  change (.finite ((Int.log 2 |y| : ℝ) + (1 - p)) : Num) = _
  push_cast; ring_nf

/-- `max(logb(y) + (1 − p), exp)` is `y`'s canonical exponent, also at `y = 0` when `exp`
is finite. -/
theorem num_canonicalExp {F : FiniteFormat} {p : ℕ} (hp : F.p = p) {y : ℝ}
    (hy : y ≠ 0 ∨ F.exp ≠ ⊥) :
    Num.max (Num.add (Num.logb (.finite y)) (.finite (1 - p))) (qexpNum F.exp) =
      .finite (F.canonicalExp y : ℝ) := by
  cases hexp : F.exp using QExp.recBotCoe with
  | bot => rw [num_canonicalExp_expBot hp hexp (hy.resolve_right (not_not.mpr hexp))]; rfl
  | coe e =>
    rcases eq_or_ne y 0 with rfl | hy
    · rw [canonicalExp_zero F hexp, show Num.logb (.finite 0) = .special (.inf true) by
        simp [Num.logb]]
      rfl
    rw [show Num.logb (.finite y) = .finite (Int.log 2 |y| : ℝ) by simp [Num.logb, hy],
      canonicalExp_expFinite hp hexp hy]
    change (.finite (max ((Int.log 2 |y| : ℝ) + (1 - p)) (e : ℝ)) : Num) = _
    push_cast; ring_nf

/-- FloatToFixed with the position computed by `ep`: `t` is finite and `ep` evaluates to
its canonical exponent in `C`'s format. -/
theorem equiv_floatToFixed_of {C : Val} {c : RoundCtx} {cf ep : Expr (fpy decode)}
    {x t n : Var} (hC : C.rnd (fpy decode) = some c.round) (hp1 : c.F.p ≠ ((1 : ℕ) : Prec))
    (hb : c.F.b = ⊤) (hnt : n ≠ t)
    (hcf : ∀ σ (k : ℤ), σ n = some (.num (.finite k)) → ∃ (C' : Val) (c' : RoundCtx),
      DenotesAt Φ σ cf C' ∧ C'.rnd (fpy decode) = some c'.round ∧ c'.IsFixed k c.rm)
    (hep : ∀ σ, Γ.Holds σ → ∀ u, σ t = some (.num u) → ∃ y, u = .finite y ∧
      Eval Φ σ .real ep (.num (.finite (c.F.canonicalExp y : ℝ))))
    (hept : ∀ σ C' v, Eval Φ σ C' ep v → ∃ u, σ t = some (.num u)) :
    Equiv Φ {n} Γ (some C) (.assign x (.arithOp .round [.var t]))
      (.seq (.withCtx .real (.assign n ep))
        (.withCtx cf (.assign x (.arithOp .round [.var t])))) := by
  refine Equiv.of_fwd (fun σ C₀ o hΓ hκ hs => ?_) (fun σ C₀ o' _ hκ hs => ?_) <;>
    obtain rfl := hκ C rfl
  · obtain ⟨u, ht, rfl⟩ := exec_round_inv hC hs
    obtain ⟨y, rfl, hev⟩ := hep σ hΓ u ht
    set k := c.F.canonicalExp y
    obtain ⟨C', c', hden, hC', hc'⟩ :=
      hcf (σ.update n (.num (.finite (k : ℝ)))) k (by simp [Store.update])
    have ht₁ : (σ.update n (.num (.finite (k : ℝ)))) t = some (.num (.finite y)) := by
      simp [Store.update, Ne.symm hnt, ht]
    refine ⟨_, .seqNormal (.withCtx .real trivial (.assign hev))
      (.withCtx ((hden C').mpr rfl) (Val.isCtx_of_rnd hC') (exec_round hC' ht₁)), ?_⟩
    rw [RoundCtx.round_fixed hp1 hb hc'.p hc'.b hc'.rm hc'.exp]
    exact Store.Agree.update_fresh _ _ _
  · obtain ⟨_, h₁⟩ := hs.seq_left
    obtain ⟨_, _, he⟩ := h₁.withCtx_assign
    obtain ⟨u, ht⟩ := hept σ _ _ he
    exact ⟨_, exec_round hC ht⟩

/-- **FloatToFixed**: `[C] x = round(t) ⇝ with R in n = max(logb(t) + (1 − p), exp);
with C' in x = round(t)`, where `C` rounds into `𝒜(p, exp, ∞)` with `p ≠ 1` and `C'`, built
from `n`, rounds into `𝒜(∞, n, ∞)` with `C`'s mode, for finite `t`, nonzero if `exp = ⊥`. -/
theorem equiv_floatToFixed {C : Val} {c : RoundCtx} {cf : Expr (fpy decode)} {x t n : Var}
    {p : ℕ} (hC : C.rnd (fpy decode) = some c.round) (hp : c.F.p = p) (hp1 : p ≠ 1)
    (hb : c.F.b = ⊤) (hnt : n ≠ t)
    (hcf : ∀ σ (k : ℤ), σ n = some (.num (.finite k)) → ∃ (C' : Val) (c' : RoundCtx),
      DenotesAt Φ σ cf C' ∧ C'.rnd (fpy decode) = some c'.round ∧ c'.IsFixed k c.rm)
    (hfin : ∀ σ, Γ.Holds σ → ∀ u, σ t = some (.num u) →
      ∃ y, u = .finite y ∧ (y ≠ 0 ∨ c.F.exp ≠ ⊥)) :
    Equiv Φ {n} Γ (some C) (.assign x (.arithOp .round [.var t]))
      (.seq (.withCtx .real (.assign n (.arithOp .max
          [.arithOp .add [.arithOp .logb [.var t], .num (.finite (1 - p))],
            .num (qexpNum c.F.exp)])))
        (.withCtx cf (.assign x (.arithOp .round [.var t])))) :=
  equiv_floatToFixed_of hC (by rw [hp]; exact_mod_cast hp1) hb hnt hcf
    (fun σ hΓ u ht => (hfin σ hΓ u ht).imp fun y ⟨hu, hy⟩ => ⟨hu, by
      subst hu
      rw [← num_canonicalExp hp hy]
      exact .arith (ns := [_, _]) (r := id) (.cons (.arith (ns := [_, _]) (r := id)
        (.cons (.arith (ns := [_]) (r := id) (.cons (.var ht) .nil) rfl rfl) (.cons .num .nil))
          rfl rfl) (.cons .num .nil)) rfl rfl⟩)
    fun σ C' v he => by
      obtain ⟨_, he⟩ := he.num_of_arith (List.mem_cons_self ..)
      obtain ⟨_, he⟩ := he.num_of_arith (List.mem_cons_self ..)
      obtain ⟨u, hu⟩ := he.num_of_arith (List.mem_singleton_self _)
      exact ⟨u, eval_var_inv hu⟩

/-- **FloatToFixed** with no minimum exponent: `[C] x = round(t) ⇝
with R in n = logb(t) + (1 − p); with C' in x = round(t)`, where `C` rounds into
`𝒜(p, −∞, ∞)` with `p ≠ 1`, for finite nonzero `t`; otherwise as `equiv_floatToFixed`. -/
theorem equiv_floatToFixed_expBot {C : Val} {c : RoundCtx} {cf : Expr (fpy decode)}
    {x t n : Var} {p : ℕ} (hC : C.rnd (fpy decode) = some c.round) (hp : c.F.p = p)
    (hp1 : p ≠ 1) (hexp : c.F.exp = ⊥) (hb : c.F.b = ⊤) (hnt : n ≠ t)
    (hcf : ∀ σ (k : ℤ), σ n = some (.num (.finite k)) → ∃ (C' : Val) (c' : RoundCtx),
      DenotesAt Φ σ cf C' ∧ C'.rnd (fpy decode) = some c'.round ∧ c'.IsFixed k c.rm)
    (hfin : ∀ σ, Γ.Holds σ → ∀ u, σ t = some (.num u) → ∃ y, u = .finite y ∧ y ≠ 0) :
    Equiv Φ {n} Γ (some C) (.assign x (.arithOp .round [.var t]))
      (.seq (.withCtx .real (.assign n
          (.arithOp .add [.arithOp .logb [.var t], .num (.finite (1 - p))])))
        (.withCtx cf (.assign x (.arithOp .round [.var t])))) :=
  equiv_floatToFixed_of hC (by rw [hp]; exact_mod_cast hp1) hb hnt hcf
    (fun σ hΓ u ht => (hfin σ hΓ u ht).imp fun y ⟨hu, hy⟩ => ⟨hu, by
      subst hu
      rw [← num_canonicalExp_expBot hp hexp hy]
      exact .arith (ns := [_, _]) (r := id)
        (.cons (.arith (ns := [_]) (r := id) (.cons (.var ht) .nil) rfl rfl) (.cons .num .nil))
          rfl rfl⟩)
    fun σ C' v he => by
      obtain ⟨_, he⟩ := he.num_of_arith (List.mem_cons_self ..)
      obtain ⟨u, hu⟩ := he.num_of_arith (List.mem_singleton_self _)
      exact ⟨u, eval_var_inv hu⟩

/-- **Scale**: `[C] x = round(t) ⇝ with R in u = 2⁻ᵏ × t; with C₀ in m = round(u);
with R in x = 2ᵏ × m`, where `C₀` is `C` scaled by `2⁻ᵏ` (`RoundCtx.Scaled`). Rescale
is the case `C = Fixed(k, rm)`. -/
theorem equiv_scale {C C₀ : Val} {c c₀ : RoundCtx} {ce : Expr (fpy decode)} {x t u m : Var}
    {k : ℤ} (hC : C.rnd (fpy decode) = some c.round) (hce : Denotes Φ ce C₀)
    (hC₀ : C₀.rnd (fpy decode) = some c₀.round) (hsc : c.Scaled c₀ k) :
    Equiv Φ {u, m} Γ (some C) (.assign x (.arithOp .round [.var t]))
      (.seq (.withCtx .real (.assign u (.arithOp .mul [.num (.finite (2 ^ (-k))), .var t])))
        (.seq (.withCtx ce (.assign m (.arithOp .round [.var u])))
          (.withCtx .real (.assign x (.arithOp .mul [.num (.finite (2 ^ k)), .var m]))))) := by
  refine Equiv.of_fwd (fun σ C₁ o _ hκ hs => ?_) (fun σ C₁ o' _ hκ hs => ?_)
  · obtain rfl := hκ C rfl
    obtain ⟨v, ht, rfl⟩ := exec_round_inv hC hs
    set σ₁ := σ.update u (.num (Num.mul (.finite (2 ^ (-k))) v))
    set σ₂ := σ₁.update m (.num (c₀.round (Num.mul (.finite (2 ^ (-k))) v)))
    have h₁ : Exec Φ σ .real (.assign u (.arithOp .mul [.num (.finite (2 ^ (-k))), .var t]))
        (.normal σ₁) :=
      .assign (.arith (ns := [_, _]) (r := id) (.cons .num (.cons (.var ht) .nil)) rfl rfl)
    have h₂ : Exec Φ σ₁ C₀ (.assign m (.arithOp .round [.var u])) (.normal σ₂) :=
      exec_round hC₀ (by simp [σ₁, Store.update])
    have h₃ : Exec Φ σ₂ .real (.assign x (.arithOp .mul [.num (.finite (2 ^ k)), .var m]))
        (.normal (σ₂.update x (.num (c.round v)))) := by
      rw [RoundCtx.round_scale hsc v]
      exact .assign (.arith (ns := [_, _]) (r := id)
        (.cons .num (.cons (.var (by simp [σ₂, Store.update])) .nil)) rfl rfl)
    refine ⟨_, .seqNormal (.withCtx .real trivial h₁)
      (.seqNormal (.withCtx ((hce σ₁ C₀).mpr rfl) (Val.isCtx_of_rnd hC₀) h₂)
        (.withCtx .real trivial h₃)), ?_⟩
    exact Store.Agree.update ((σ.agree_update_of_mem (by simp) _).trans
      (σ₁.agree_update_of_mem (by simp) _)) _ _
  · obtain rfl := hκ C rfl
    obtain ⟨_, h₁⟩ := hs.seq_left
    obtain ⟨_, _, he⟩ := h₁.withCtx_assign
    obtain ⟨u, hu⟩ := he.num_of_arith (by simp : Expr.var t ∈ _)
    exact ⟨_, exec_round hC (eval_var_inv hu)⟩

end Fpy
