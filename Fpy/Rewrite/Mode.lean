import Fpy.Rewrite.Lower

/-!
# Lowering a rounding mode

Rounding into fixed point `𝒜(∞, n, ∞)` under any mode, from a rounding under one
base mode and an exact test. Each mode returns one of the two neighbours of `t` on
the grid `qℤ`, `q = 2ⁿ`: the base rounding computes one, and the test picks.

* **ModeToRTN** rounds down, `f = ⌊t⌋_q`, and returns `f + q` if `roundsUp`.
* **ModeToRTZ** rounds toward zero, `g = trunc_q(t)`, and returns `g ± q`, away from
  zero, if `roundsAway`.

Both also round `t` at `2q` under the base mode, `fEven` (resp. `gEven`): the base
result is an even multiple of `q` exactly when it equals that, which decides the
parity modes without a parity operator.
-/

namespace Fpy

open Mpfx

namespace Num

@[simp] theorem lt_finite (a b : ℝ) : Num.lt (.finite a) (.finite b) = decide (a < b) := rfl

@[simp] theorem eq_finite (a b : ℝ) : Num.eq (.finite a) (.finite b) = decide (a = b) := rfl

@[simp] theorem le_finite (a b : ℝ) : Num.le (.finite a) (.finite b) = decide (a ≤ b) := by
  simp [Num.le, le_iff_lt_or_eq]

@[simp] theorem sub_finite (a b : ℝ) : Num.sub (.finite a) (.finite b) = .finite (a - b) := by
  simp [Num.sub, Num.neg, Num.add, sub_eq_add_neg]

end Num

/-! ## Rounding into fixed point -/

/-- `c` rounds into `𝒜(∞, n, ∞)` under `rm`. -/
structure RoundCtx.IsFixed (c : RoundCtx) (n : ℤ) (rm : RoundingMode) : Prop where
  p : c.F.p = ⊤
  exp : c.F.exp = (n : QExp)
  b : c.F.b = ⊤
  rm : c.rm = rm

theorem RoundCtx.IsFixed.round {c : RoundCtx} {n : ℤ} {rm : RoundingMode} (h : c.IsFixed n rm)
    (y : ℝ) : c.round (.finite y) = .finite (rndInt c.F rm y n * 2 ^ n) := by
  rw [RoundCtx.round_finite, h.b, if_pos (boundOK_top _)]
  simp only [rndUnbounded, canonicalExp_pTop h.p h.exp, Mpfx.Dyadic.coe_ofIntZpow, h.rm]

/-- In fixed point, `m · 2ⁿ` has the parity of `m`. -/
theorem isOdd_fixed {F : FiniteFormat} {n : ℤ} (hp : F.p = ⊤) (he : F.exp = (n : QExp))
    (m : ℤ) : F.IsOdd (Mpfx.Dyadic.ofIntZpow m n) ↔ Odd m := by
  rw [FiniteFormat.isOdd_iff_odd F (p_ne_one_of_top hp), canonicalExp_pTop hp he,
    Mpfx.Dyadic.coe_ofIntZpow]
  refine ⟨fun ⟨c, hc, ho⟩ => ?_, fun h => ⟨m, rfl, h⟩⟩
  obtain rfl : m = c := by exact_mod_cast mul_right_cancel₀ (zpow_ne_zero n two_ne_zero) hc
  exact ho

theorem isEven_fixed {F : FiniteFormat} {n : ℤ} (hp : F.p = ⊤) (he : F.exp = (n : QExp))
    (m : ℤ) : F.IsEven (Mpfx.Dyadic.ofIntZpow m n) ↔ Even m := by
  rw [FiniteFormat.isEven_iff_even F (p_ne_one_of_top hp), canonicalExp_pTop hp he,
    Mpfx.Dyadic.coe_ofIntZpow]
  refine ⟨fun ⟨c, hc, ho⟩ => ?_, fun h => ⟨m, rfl, h⟩⟩
  obtain rfl : m = c := by exact_mod_cast mul_right_cancel₀ (zpow_ne_zero n two_ne_zero) hc
  exact ho

/-- `⌊s⌋` is even exactly when it is `2⌊s/2⌋`. -/
theorem two_mul_floor_half_eq_iff (s : ℝ) : 2 * ⌊s / 2⌋ = ⌊s⌋ ↔ Even ⌊s⌋ := by
  have h₁ : 2 * ⌊s / 2⌋ ≤ ⌊s⌋ := Int.le_floor.mpr (by push_cast; linarith [Int.floor_le (s / 2)])
  have h₂ : ⌊s⌋ < 2 * ⌊s / 2⌋ + 2 :=
    Int.floor_lt.mpr (by push_cast; linarith [Int.lt_floor_add_one (s / 2)])
  exact ⟨fun h => ⟨⌊s / 2⌋, by omega⟩, fun ⟨k, hk⟩ => by omega⟩

/-- `⌈s⌉` is even exactly when it is `2⌈s/2⌉`. -/
theorem two_mul_ceil_half_eq_iff (s : ℝ) : 2 * ⌈s / 2⌉ = ⌈s⌉ ↔ Even ⌈s⌉ := by
  have h₁ : ⌈s⌉ ≤ 2 * ⌈s / 2⌉ := Int.ceil_le.mpr (by push_cast; linarith [Int.le_ceil (s / 2)])
  have h₂ : 2 * ⌈s / 2⌉ - 2 < ⌈s⌉ :=
    Int.lt_ceil.mpr (by push_cast; linarith [Int.ceil_lt_add_one (s / 2)])
  exact ⟨fun h => ⟨⌈s / 2⌉, by omega⟩, fun ⟨k, hk⟩ => by omega⟩

theorem ceil_eq_ite_floor (s : ℝ) : ⌈s⌉ = if (⌊s⌋ : ℝ) = s then ⌊s⌋ else ⌊s⌋ + 1 := by
  have := Int.floor_le s
  have := Int.lt_floor_add_one s
  split_ifs with hx
  · exact Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩
  · exact Int.ceil_eq_iff.mpr
      ⟨by push_cast; linarith [lt_of_le_of_ne ‹_› hx], by push_cast; linarith⟩

/-! ## ModeToRTN -/

/-- `rm` rounds `y` up from `f = ⌊y⌋_q`, for `q = 2ⁿ`; `fEven = ⌊y⌋_{2q}`, so `f` is an even
multiple of `q` exactly when `f = fEven`. -/
def RoundsUp (n : ℤ) (y f fEven : ℝ) : RoundingMode → Prop
  | .toNegative => False
  | .toPositive => f < y
  | .toZero => f < y ∧ y < 0
  | .awayZero => f < y ∧ 0 ≤ y
  | .toOdd => f < y ∧ f = fEven
  | .nearest .awayZero => 2 ^ n / 2 < y - f ∨ (y - f = 2 ^ n / 2 ∧ 0 ≤ y)
  | .nearest .toEven => 2 ^ n / 2 < y - f ∨ (y - f = 2 ^ n / 2 ∧ f ≠ fEven)

open Classical in
/-- Rounding into `𝒜(∞, n)` under `rm` is rounding down, then up by `2ⁿ` when
`RoundsUp` holds. -/
theorem rndInt_up {F : FiniteFormat} {n : ℤ} (hp : F.p = ⊤) (he : F.exp = (n : QExp))
    (rm : RoundingMode) (y : ℝ) :
    (rndInt F rm y n : ℝ) * 2 ^ n =
      if RoundsUp n y (⌊y * 2 ^ (-n)⌋ * 2 ^ n) (⌊y * 2 ^ (-(n + 1))⌋ * (2 : ℝ) ^ (n + 1)) rm
      then (⌊y * 2 ^ (-n)⌋ : ℝ) * 2 ^ n + 2 ^ n else (⌊y * 2 ^ (-n)⌋ : ℝ) * 2 ^ n := by
  set q : ℝ := 2 ^ n with hq_def
  have hq : 0 < q := zpow_pos two_pos n
  obtain ⟨s, rfl⟩ : ∃ s, y = s * q := ⟨y * 2 ^ (-n), by
    rw [mul_assoc, hq_def, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, mul_one]⟩
  have h₁ : s * q * 2 ^ (-n) = s := by
    rw [hq_def, mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, mul_one]
  have h₂ : s * q * 2 ^ (-(n + 1)) = s / 2 := by
    rw [hq_def, mul_assoc, ← zpow_add₀ two_ne_zero, show n + -(n + 1) = -1 by ring,
      zpow_neg_one]
    ring
  have h₃ : (2 : ℝ) ^ (n + 1) = 2 * q := by rw [zpow_add_one₀ two_ne_zero, hq_def, mul_comm]
  have hfl := Int.floor_le s
  have hfl' := Int.lt_floor_add_one s
  have c₁ : (⌊s⌋ : ℝ) * q < s * q ↔ ¬ (⌊s⌋ : ℝ) = s :=
    (mul_lt_mul_iff_of_pos_right hq).trans ⟨ne_of_lt, lt_of_le_of_ne hfl⟩
  have c₂ : s * q < 0 ↔ s < 0 := ⟨fun h => by nlinarith, fun h => mul_neg_of_neg_of_pos h hq⟩
  have c₃ : 0 ≤ s * q ↔ 0 ≤ s := mul_nonneg_iff_of_pos_right hq
  have c₄ : q / 2 < s * q - ⌊s⌋ * q ↔ 1 / 2 < s - ⌊s⌋ := by
    rw [← sub_mul, show q / 2 = 1 / 2 * q by ring]; exact mul_lt_mul_iff_of_pos_right hq
  have c₅ : s * q - ⌊s⌋ * q = q / 2 ↔ s - ⌊s⌋ = 1 / 2 := by
    rw [← sub_mul, show q / 2 = 1 / 2 * q by ring]; exact mul_left_inj' hq.ne'
  have c₆ : (⌊s⌋ : ℝ) * q = ⌊s / 2⌋ * (2 * q) ↔ Even ⌊s⌋ := by
    rw [← two_mul_floor_half_eq_iff, ← mul_assoc, mul_left_inj' hq.ne', eq_comm, mul_comm]
    norm_cast
  have hodd : F.IsOdd (Mpfx.Dyadic.ofIntZpow ⌊s⌋ n) ↔ ¬ Even ⌊s⌋ :=
    (isOdd_fixed hp he ⌊s⌋).trans Int.not_even_iff_odd.symm
  have heven := isEven_fixed hp he ⌊s⌋
  cases rm with
  | nearest tb =>
    rcases lt_trichotomy (s - ⌊s⌋) (1 / 2) with hd | hd | hd
    · cases tb <;> simp only [rndInt, RoundsUp, ← hq_def, ne_eq, h₁, h₂, h₃, c₃, c₄, c₅, c₆, heven,
        hd, hd.ne, not_lt.mpr hd.le, if_true, false_or, false_and] <;> push_cast <;> ring
    · cases tb <;> simp only [rndInt, RoundsUp, ← hq_def, ne_eq, h₁, h₂, h₃, c₃, c₄, c₅, c₆, heven,
        hd, lt_irrefl, if_false, false_or, true_and] <;> split_ifs <;> push_cast <;> ring
    · cases tb <;> simp only [rndInt, RoundsUp, ← hq_def, ne_eq, h₁, h₂, h₃, c₃, c₄, c₅, c₆, heven,
        hd, hd.ne', not_lt.mpr hd.le, if_true, if_false, true_or] <;> push_cast <;> ring
  | _ =>
    simp only [rndInt, RoundsUp, h₁, h₂, h₃, c₁, c₂, c₃, c₆, hodd, ceil_eq_ite_floor, ite_and,
      if_false] <;> split_ifs <;> push_cast <;> first | (exfalso; linarith) | ring

/-! ## ModeToRTZ -/

/-- `rm` rounds `y` away from zero from `g = trunc_q(y)`, for `q = 2ⁿ`;
`gEven = trunc_{2q}(y)`, so `g` is an even multiple of `q` exactly when `g = gEven`. -/
def RoundsAway (n : ℤ) (y g gEven : ℝ) : RoundingMode → Prop
  | .toZero => False
  | .awayZero => g ≠ y
  | .toNegative => g ≠ y ∧ y < 0
  | .toPositive => g ≠ y ∧ 0 ≤ y
  | .toOdd => g ≠ y ∧ g = gEven
  | .nearest .awayZero => 2 ^ n / 2 ≤ |y - g|
  | .nearest .toEven => 2 ^ n / 2 < |y - g| ∨ (|y - g| = 2 ^ n / 2 ∧ g ≠ gEven)

open Classical in
/-- Rounding into `𝒜(∞, n)` under `rm` is rounding toward zero, then away from zero
by `2ⁿ` when `RoundsAway` holds. -/
theorem rndInt_away {F : FiniteFormat} {n : ℤ} (hp : F.p = ⊤) (he : F.exp = (n : QExp))
    (rm : RoundingMode) (y : ℝ) :
    (rndInt F rm y n : ℝ) * 2 ^ n =
      if RoundsAway n y (rndInt F .toZero y n * 2 ^ n)
        (rndInt F .toZero y (n + 1) * (2 : ℝ) ^ (n + 1)) rm
      then (if 0 ≤ y then (rndInt F .toZero y n : ℝ) * 2 ^ n + 2 ^ n
        else (rndInt F .toZero y n : ℝ) * 2 ^ n - 2 ^ n)
      else (rndInt F .toZero y n : ℝ) * 2 ^ n := by
  set q : ℝ := 2 ^ n with hq_def
  have hq : 0 < q := zpow_pos two_pos n
  obtain ⟨s, rfl⟩ : ∃ s, y = s * q := ⟨y * 2 ^ (-n), by
    rw [mul_assoc, hq_def, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, mul_one]⟩
  have h₁ : s * q * 2 ^ (-n) = s := by
    rw [hq_def, mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, mul_one]
  have h₂ : s * q * 2 ^ (-(n + 1)) = s / 2 := by
    rw [hq_def, mul_assoc, ← zpow_add₀ two_ne_zero, show n + -(n + 1) = -1 by ring,
      zpow_neg_one]
    ring
  have h₃ : (2 : ℝ) ^ (n + 1) = 2 * q := by rw [zpow_add_one₀ two_ne_zero, hq_def, mul_comm]
  have hfl := Int.floor_le s
  have hfl' := Int.lt_floor_add_one s
  have hq2 : 0 < q / 2 := by positivity
  have c₂ : s * q < 0 ↔ s < 0 := ⟨fun h => by nlinarith, fun h => mul_neg_of_neg_of_pos h hq⟩
  have c₃ : 0 ≤ s * q ↔ 0 ≤ s := mul_nonneg_iff_of_pos_right hq
  have hhalf : q / 2 = 1 / 2 * q := by ring
  have hlt : ∀ a b : ℝ, a * q < b * q ↔ a < b := fun _ _ => mul_lt_mul_iff_of_pos_right hq
  have hle : ∀ a b : ℝ, a * q ≤ b * q ↔ a ≤ b := fun _ _ => mul_le_mul_iff_of_pos_right hq
  have heq : ∀ a b : ℝ, a * q = b * q ↔ a = b := fun _ _ => mul_left_inj' hq.ne'
  have hodd : F.IsOdd (Mpfx.Dyadic.ofIntZpow ⌊s⌋ n) ↔ ¬ Even ⌊s⌋ :=
    (isOdd_fixed hp he ⌊s⌋).trans Int.not_even_iff_odd.symm
  have heven := isEven_fixed hp he ⌊s⌋
  by_cases hs : 0 ≤ s
  · have g₁ : |s * q - ⌊s⌋ * q| = (s - ⌊s⌋) * q := by
      rw [← sub_mul, abs_mul, abs_of_pos hq, abs_of_nonneg (by linarith)]
    have g₆ : (⌊s⌋ : ℝ) * q = ⌊s / 2⌋ * (2 * q) ↔ Even ⌊s⌋ := by
      rw [← two_mul_floor_half_eq_iff, ← mul_assoc, mul_left_inj' hq.ne', eq_comm, mul_comm]
      norm_cast
    cases rm with
    | nearest tb =>
      rcases lt_trichotomy (s - ⌊s⌋) (1 / 2) with hd | hd | hd
      · cases tb <;> simp only [rndInt, RoundsAway, ← hq_def, ne_eq, h₁, h₂, h₃, c₃, hs, g₁,
          hhalf, hle, hlt, heq, g₆, heven, hd, hd.ne, not_lt.mpr hd.le, not_le.mpr hd,
          if_true, false_or, false_and] <;> push_cast <;> ring
      · cases tb <;> simp only [rndInt, RoundsAway, ← hq_def, ne_eq, h₁, h₂, h₃, c₃, hs, g₁,
          hhalf, hle, hlt, g₆, heven, hd, le_refl, lt_irrefl, if_true, if_false, false_or,
          true_and] <;> (try split_ifs) <;> push_cast <;> ring
      · cases tb <;> simp only [rndInt, RoundsAway, ← hq_def, ne_eq, h₁, h₂, h₃, c₃, hs, g₁,
          hhalf, hle, hlt, heq, g₆, heven, hd, hd.le, hd.ne', not_lt.mpr hd.le, if_true,
          if_false, true_or] <;> push_cast <;> ring
    | _ =>
      simp only [rndInt, RoundsAway, ne_eq, h₁, h₂, h₃, c₂, c₃, hs, not_lt.mpr hs, heq, g₆, hodd,
        ceil_eq_ite_floor, ite_and, if_true, if_false, and_false] <;> (try split_ifs) <;>
        push_cast <;> ring
  · have hs' : s < 0 := not_le.mp hs
    by_cases hx : (⌊s⌋ : ℝ) = s
    · cases rm with
      | nearest tb => cases tb <;> simp only [rndInt, RoundsAway, ← hq_def, ne_eq, h₁, h₂, h₃, c₃,
          hs, hx, ceil_eq_ite_floor s, sub_self, abs_zero, not_lt.mpr hq2.le, not_le.mpr hq2,
          hq2.ne, one_half_pos, false_and, false_or, if_true, if_false]
      | _ => simp only [rndInt, RoundsAway, ne_eq, h₁, h₂, h₃, c₂, c₃, hs, hx, ceil_eq_ite_floor s,
          not_true_eq_false, false_and, and_false, if_true, if_false]
    · have k₁ : ((⌊s⌋ : ℝ) + 1) * q = s * q ↔ False := by
        rw [heq]; exact ⟨fun h => by linarith, False.elim⟩
      have k₂ : |s * q - (⌊s⌋ + 1) * q| = (1 - (s - ⌊s⌋)) * q := by
        rw [← sub_mul, abs_mul, abs_of_pos hq, abs_of_nonpos (by linarith)]; ring
      have k₆ : ((⌊s⌋ : ℝ) + 1) * q = ⌈s / 2⌉ * (2 * q) ↔ ¬ Even ⌊s⌋ := by
        have h := two_mul_ceil_half_eq_iff s
        rw [ceil_eq_ite_floor s, if_neg hx] at h
        rw [show (⌈s / 2⌉ : ℝ) * (2 * q) = ((2 * ⌈s / 2⌉ : ℤ) : ℝ) * q by push_cast; ring,
          show (⌊s⌋ : ℝ) + 1 = ((⌊s⌋ + 1 : ℤ) : ℝ) by push_cast; ring, heq, Int.cast_inj, eq_comm,
          h, Int.even_add_one]
      have k₃ : ∀ a : ℝ, (a ≤ 1 - (s - ⌊s⌋) ↔ s - ⌊s⌋ ≤ 1 - a) := fun a => by
        constructor <;> intro <;> linarith
      have k₄ : ∀ a : ℝ, (a < 1 - (s - ⌊s⌋) ↔ s - ⌊s⌋ < 1 - a) := fun a => by
        constructor <;> intro <;> linarith
      have k₅ : ∀ a : ℝ, (1 - (s - ⌊s⌋) = a ↔ s - ⌊s⌋ = 1 - a) := fun a => by
        constructor <;> intro <;> linarith
      have hc : ⌈s⌉ = ⌊s⌋ + 1 := by rw [ceil_eq_ite_floor s, if_neg hx]
      cases rm with
      | nearest tb =>
        rcases lt_trichotomy (s - ⌊s⌋) (1 / 2) with hd | hd | hd
        · cases tb <;> simp only [rndInt, RoundsAway, ← hq_def, ne_eq, h₁, h₂, h₃, c₃, hs, hc,
            Int.cast_add, Int.cast_one, k₂, hhalf, hle, hlt, heq, k₃, k₄, k₅, k₆, heven, hd,
            hd.ne, hd.le, not_lt.mpr hd.le, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, if_true,
            if_false, true_or] <;> ring
        · cases tb <;> simp only [rndInt, RoundsAway, ← hq_def, ne_eq, h₁, h₂, h₃, c₃, hs, hc,
            Int.cast_add, Int.cast_one, k₂, hhalf, hle, hlt, k₆, heven, hd, le_refl, lt_irrefl,
            show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, if_true, if_false, false_or, true_and] <;>
            (try split_ifs) <;> push_cast <;> ring
        · cases tb <;> simp only [rndInt, RoundsAway, ← hq_def, ne_eq, h₁, h₂, h₃, c₃, hs, hc,
            Int.cast_add, Int.cast_one, k₂, hhalf, hle, hlt, heq, k₃, k₄, k₅, k₆, heven, hd,
            hd.ne', not_lt.mpr hd.le, not_le.mpr hd, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
            if_true, if_false, false_or, false_and]
      | _ =>
        simp only [rndInt, RoundsAway, ne_eq, h₁, h₂, h₃, c₂, c₃, hs, hs', hx, hc, Int.cast_add,
          Int.cast_one, k₁, k₆, hodd, if_true, if_false, not_false_eq_true,
          true_and] <;> (try split_ifs) <;> push_cast <;> ring

/-! ## The rewrites -/

variable {decode : List (Label × Val) → Option RoundCtx} {Φ : Program (fpy decode)}
  {D : FormatDomain} {Γ : AEnv D}

namespace Expr

abbrev lt (a b : Expr (fpy decode)) : Expr (fpy decode) := .exactOp .lt [a, b]
abbrev le (a b : Expr (fpy decode)) : Expr (fpy decode) := .exactOp .le [a, b]
abbrev eq (a b : Expr (fpy decode)) : Expr (fpy decode) := .exactOp .eq [a, b]
abbrev and (a b : Expr (fpy decode)) : Expr (fpy decode) := .exactOp .and [a, b]
abbrev or (a b : Expr (fpy decode)) : Expr (fpy decode) := .exactOp .or [a, b]
abbrev not (a : Expr (fpy decode)) : Expr (fpy decode) := .exactOp .not [a]
abbrev add (a b : Expr (fpy decode)) : Expr (fpy decode) := .arithOp .add [a, b]
abbrev sub (a b : Expr (fpy decode)) : Expr (fpy decode) := .arithOp .sub [a, b]
abbrev abs (a : Expr (fpy decode)) : Expr (fpy decode) := .arithOp .abs [a]
/-- A real constant. -/
abbrev cst (r : ℝ) : Expr (fpy decode) := .num (.finite r)

end Expr

namespace Eval

variable {σ : Store} {C : Val}

theorem exact₁ {op : ExactOp} {a : Expr (fpy decode)} {u w : Val} (ha : Eval Φ σ C a u)
    (h : ExactOp.eval op [u] = some w) : Eval Φ σ C (.exactOp op [a]) w :=
  .exact (.cons ha .nil) h

theorem exact₂ {op : ExactOp} {a b : Expr (fpy decode)} {u v w : Val} (ha : Eval Φ σ C a u)
    (hb : Eval Φ σ C b v) (h : ExactOp.eval op [u, v] = some w) :
    Eval Φ σ C (.exactOp op [a, b]) w :=
  .exact (.cons ha (.cons hb .nil)) h

theorem add_real {a b : Expr (fpy decode)} {u v : ℝ} (ha : Eval Φ σ .real a (.num (.finite u)))
    (hb : Eval Φ σ .real b (.num (.finite v))) :
    Eval Φ σ .real (.add a b) (.num (.finite (u + v))) :=
  .arith (ns := [_, _]) (r := id) (.cons ha (.cons hb .nil)) rfl rfl

theorem sub_real {a b : Expr (fpy decode)} {u v : ℝ} (ha : Eval Φ σ .real a (.num (.finite u)))
    (hb : Eval Φ σ .real b (.num (.finite v))) :
    Eval Φ σ .real (.sub a b) (.num (.finite (u - v))) := by
  simpa using Eval.arith (Φ := Φ) (ns := [_, _]) (r := id) (op := (ArithOp.sub : ArithOp))
    (.cons ha (.cons hb .nil)) rfl rfl

theorem abs_real {a : Expr (fpy decode)} {u : ℝ} (ha : Eval Φ σ .real a (.num (.finite u))) :
    Eval Φ σ .real (.abs a) (.num (.finite |u|)) :=
  .arith (ns := [_]) (r := id) (.cons ha .nil) rfl rfl

end Eval

/-- Rounding `t` under `C` from two base roundings, `f = D(t)` and `fEven = D₂(t)`, and an
exact statement `sel` that computes `C(t)` from them. -/
theorem equiv_base {C CD CD₂ : Val} {r rd rd₂ : Num → Num} {ed ed₂ : Expr (fpy decode)}
    {x t f fEven : Var} {sel : Stmt (fpy decode)} (hC : C.rnd (fpy decode) = some r)
    (hed : Denotes Φ ed CD) (hCD : CD.rnd (fpy decode) = some rd)
    (hed₂ : Denotes Φ ed₂ CD₂) (hCD₂ : CD₂.rnd (fpy decode) = some rd₂)
    (hft : f ≠ t) (hEt : fEven ≠ t) (hfE : f ≠ fEven)
    (hfin : ∀ σ, Γ.Holds σ → ∀ u, σ t = some (.num u) → ∃ y, u = .finite y)
    (hsel : ∀ σ y, σ t = some (.num (.finite y)) → σ f = some (.num (rd (.finite y))) →
      σ fEven = some (.num (rd₂ (.finite y))) →
      Exec Φ σ .real sel (.normal (σ.update x (.num (r (.finite y)))))) :
    Equiv Φ {f, fEven} Γ (some C) (.assign x (.arithOp .round [.var t]))
      (.seq (.withCtx ed (.assign f (.arithOp .round [.var t])))
        (.seq (.withCtx ed₂ (.assign fEven (.arithOp .round [.var t]))) (.withCtx .real sel))) := by
  refine Equiv.of_fwd (fun σ C₀ o hΓ hκ hs => ?_) (fun σ C₀ o' _ hκ hs => ?_)
  · obtain rfl := hκ C rfl
    obtain ⟨u, ht, rfl⟩ := exec_round_inv hC hs
    obtain ⟨y, rfl⟩ := hfin σ hΓ u ht
    set σ₁ := σ.update f (.num (rd (.finite y)))
    set σ₂ := σ₁.update fEven (.num (rd₂ (.finite y)))
    have ht₁ : σ₁ t = some (.num (.finite y)) := by simp [σ₁, Store.update, Ne.symm hft, ht]
    have ht₂ : σ₂ t = some (.num (.finite y)) := by simp [σ₂, Store.update, Ne.symm hEt, ht₁]
    refine ⟨_, .seqNormal (.withCtx ((hed σ CD).mpr rfl) (Val.isCtx_of_rnd hCD)
      (exec_round hCD ht)) (.seqNormal (.withCtx ((hed₂ σ₁ CD₂).mpr rfl) (Val.isCtx_of_rnd hCD₂)
        (exec_round hCD₂ ht₁)) (.withCtx .real trivial (hsel σ₂ y ht₂
          (by simp [σ₂, σ₁, Store.update, hfE]) (by simp [σ₂, Store.update])))), ?_⟩
    exact Store.Agree.update ((σ.agree_update_of_mem (by simp) _).trans
      (σ₁.agree_update_of_mem (by simp) _)) _ _
  · obtain rfl := hκ C rfl
    obtain ⟨_, h₁⟩ := hs.seq_left
    obtain ⟨_, _, he⟩ := h₁.withCtx_assign
    obtain ⟨u, hu⟩ := he.num_of_arith (List.mem_singleton_self _)
    exact ⟨_, exec_round hC (eval_var_inv hu)⟩

/-- `RoundsUp` as an FPy test, over the variables `t`, `f` and `fEven`. -/
noncomputable def roundsUp (n : ℤ) (t f fEven : Var) : RoundingMode → Expr (fpy decode)
  | .toNegative => .bool false
  | .toPositive => .lt (.var f) (.var t)
  | .toZero => .and (.lt (.var f) (.var t)) (.lt (.var t) (.cst 0))
  | .awayZero => .and (.lt (.var f) (.var t)) (.le (.cst 0) (.var t))
  | .toOdd => .and (.lt (.var f) (.var t)) (.eq (.var f) (.var fEven))
  | .nearest .awayZero => .or (.lt (.cst (2 ^ n / 2)) (.sub (.var t) (.var f)))
      (.and (.eq (.sub (.var t) (.var f)) (.cst (2 ^ n / 2))) (.le (.cst 0) (.var t)))
  | .nearest .toEven => .or (.lt (.cst (2 ^ n / 2)) (.sub (.var t) (.var f)))
      (.and (.eq (.sub (.var t) (.var f)) (.cst (2 ^ n / 2))) (.not (.eq (.var f) (.var fEven))))

theorem eval_roundsUp {σ : Store} (n : ℤ) (rm : RoundingMode) {t f fEven : Var} {y F FE : ℝ}
    (ht : σ t = some (.num (.finite y))) (hf : σ f = some (.num (.finite F)))
    (hE : σ fEven = some (.num (.finite FE))) :
    ∃ b, Eval Φ σ .real (roundsUp n t f fEven rm) (.bool b) ∧
      (b = true ↔ RoundsUp n y F FE rm) := by
  have vt : Eval Φ σ .real (.var t) _ := .var ht
  have vf : Eval Φ σ .real (.var f) _ := .var hf
  have vE : Eval Φ σ .real (.var fEven) _ := .var hE
  have vd := Eval.sub_real vt vf
  cases rm with
  | toNegative => exact ⟨false, .bool, by simp [RoundsUp]⟩
  | toPositive => exact ⟨_, .exact₂ vf vt rfl, by simp [RoundsUp]⟩
  | toZero => exact ⟨_, .exact₂ (.exact₂ vf vt rfl) (.exact₂ vt .num rfl) rfl, by simp [RoundsUp]⟩
  | awayZero => exact ⟨_, .exact₂ (.exact₂ vf vt rfl) (.exact₂ .num vt rfl) rfl, by simp [RoundsUp]⟩
  | toOdd => exact ⟨_, .exact₂ (.exact₂ vf vt rfl) (.exact₂ vf vE rfl) rfl, by simp [RoundsUp]⟩
  | nearest tb =>
    cases tb with
    | awayZero => exact ⟨_, .exact₂ (.exact₂ .num vd rfl)
        (.exact₂ (.exact₂ vd .num rfl) (.exact₂ .num vt rfl) rfl) rfl, by simp [RoundsUp]⟩
    | toEven => exact ⟨_, .exact₂ (.exact₂ .num vd rfl)
        (.exact₂ (.exact₂ vd .num rfl) (.exact₁ (.exact₂ vf vE rfl) rfl) rfl) rfl,
        by simp [RoundsUp]⟩

/-- **ModeToRTN**: `[C] x = round(t) ⇝ with C_D in f = round(t); with C_D₂ in fEven = round(t);
with R in if roundsUp then x = f + 2ⁿ else x = f`, where `C` rounds into `𝒜(∞, n, ∞)` under
any mode, and `C_D`, `C_D₂` round into `𝒜(∞, n, ∞)` and `𝒜(∞, n + 1, ∞)` toward `−∞`, for
finite `t`. Only the parity modes read `fEven`. -/
theorem equiv_modeToRTN {C CD CD₂ : Val} {c cd cd₂ : RoundCtx} {ed ed₂ : Expr (fpy decode)}
    {x t f fEven : Var} {n : ℤ} {rm : RoundingMode} (hC : C.rnd (fpy decode) = some c.round)
    (hc : c.IsFixed n rm) (hed : Denotes Φ ed CD) (hCD : CD.rnd (fpy decode) = some cd.round)
    (hcd : cd.IsFixed n .toNegative) (hed₂ : Denotes Φ ed₂ CD₂)
    (hCD₂ : CD₂.rnd (fpy decode) = some cd₂.round) (hcd₂ : cd₂.IsFixed (n + 1) .toNegative)
    (hft : f ≠ t) (hEt : fEven ≠ t) (hfE : f ≠ fEven)
    (hfin : ∀ σ, Γ.Holds σ → ∀ u, σ t = some (.num u) → ∃ y, u = .finite y) :
    Equiv Φ {f, fEven} Γ (some C) (.assign x (.arithOp .round [.var t]))
      (.seq (.withCtx ed (.assign f (.arithOp .round [.var t])))
        (.seq (.withCtx ed₂ (.assign fEven (.arithOp .round [.var t])))
          (.withCtx .real (.ite (roundsUp n t f fEven rm)
            (.assign x (.add (.var f) (.cst (2 ^ n)))) (.assign x (.var f)))))) :=
  equiv_base hC hed hCD hed₂ hCD₂ hft hEt hfE hfin fun σ y ht hf hE => by
    rw [hcd.round, show (rndInt cd.F .toNegative y n : ℝ) = ⌊y * 2 ^ (-n)⌋ from rfl] at hf
    rw [hcd₂.round, show (rndInt cd₂.F .toNegative y (n + 1) : ℝ) = ⌊y * 2 ^ (-(n + 1))⌋ from rfl]
      at hE
    obtain ⟨b, hev, hb⟩ := eval_roundsUp n rm ht hf hE
    rw [hc.round, rndInt_up hc.p hc.exp]
    cases b
    · rw [if_neg fun h' => Bool.false_ne_true (hb.mpr h')]
      exact .iteFalse hev (.assign (.var hf))
    · rw [if_pos (hb.mp rfl)]
      exact .iteTrue hev (.assign (.add_real (.var hf) .num))

/-- `RoundsAway` as an FPy test, over the variables `t`, `g` and `gEven`. -/
noncomputable def roundsAway (n : ℤ) (t g gEven : Var) : RoundingMode → Expr (fpy decode)
  | .toZero => .bool false
  | .awayZero => .not (.eq (.var g) (.var t))
  | .toNegative => .and (.not (.eq (.var g) (.var t))) (.lt (.var t) (.cst 0))
  | .toPositive => .and (.not (.eq (.var g) (.var t))) (.le (.cst 0) (.var t))
  | .toOdd => .and (.not (.eq (.var g) (.var t))) (.eq (.var g) (.var gEven))
  | .nearest .awayZero => .le (.cst (2 ^ n / 2)) (.abs (.sub (.var t) (.var g)))
  | .nearest .toEven => .or (.lt (.cst (2 ^ n / 2)) (.abs (.sub (.var t) (.var g))))
      (.and (.eq (.abs (.sub (.var t) (.var g))) (.cst (2 ^ n / 2)))
        (.not (.eq (.var g) (.var gEven))))

theorem eval_roundsAway {σ : Store} (n : ℤ) (rm : RoundingMode) {t g gEven : Var} {y G GE : ℝ}
    (ht : σ t = some (.num (.finite y))) (hg : σ g = some (.num (.finite G)))
    (hE : σ gEven = some (.num (.finite GE))) :
    ∃ b, Eval Φ σ .real (roundsAway n t g gEven rm) (.bool b) ∧
      (b = true ↔ RoundsAway n y G GE rm) := by
  have vt : Eval Φ σ .real (.var t) _ := .var ht
  have vg : Eval Φ σ .real (.var g) _ := .var hg
  have vE : Eval Φ σ .real (.var gEven) _ := .var hE
  have vd := Eval.abs_real (Eval.sub_real vt vg)
  have vne := Eval.exact₁ (op := .not) (Eval.exact₂ (op := .eq) vg vt rfl) rfl
  cases rm with
  | toZero => exact ⟨false, .bool, by simp [RoundsAway]⟩
  | awayZero => exact ⟨_, vne, by simp [RoundsAway]⟩
  | toNegative => exact ⟨_, .exact₂ vne (.exact₂ vt .num rfl) rfl, by simp [RoundsAway]⟩
  | toPositive => exact ⟨_, .exact₂ vne (.exact₂ .num vt rfl) rfl, by simp [RoundsAway]⟩
  | toOdd => exact ⟨_, .exact₂ vne (.exact₂ vg vE rfl) rfl, by simp [RoundsAway]⟩
  | nearest tb =>
    cases tb with
    | awayZero => exact ⟨_, .exact₂ .num vd rfl, by simp [RoundsAway]⟩
    | toEven => exact ⟨_, .exact₂ (.exact₂ .num vd rfl)
        (.exact₂ (.exact₂ vd .num rfl) (.exact₁ (.exact₂ vg vE rfl) rfl) rfl) rfl,
        by simp [RoundsAway]⟩

/-- **ModeToRTZ**: `[C] x = round(t) ⇝ with C_D in g = round(t); with C_D₂ in gEven = round(t);
with R in if roundsAway then (if 0 ≤ t then x = g + 2ⁿ else x = g − 2ⁿ) else x = g`, where `C`
rounds into `𝒜(∞, n, ∞)` under any mode, and `C_D`, `C_D₂` round into `𝒜(∞, n, ∞)` and
`𝒜(∞, n + 1, ∞)` toward zero, for finite `t`. Only the parity modes read `gEven`. -/
theorem equiv_modeToRTZ {C CD CD₂ : Val} {c cd cd₂ : RoundCtx} {ed ed₂ : Expr (fpy decode)}
    {x t g gEven : Var} {n : ℤ} {rm : RoundingMode} (hC : C.rnd (fpy decode) = some c.round)
    (hc : c.IsFixed n rm) (hed : Denotes Φ ed CD) (hCD : CD.rnd (fpy decode) = some cd.round)
    (hcd : cd.IsFixed n .toZero) (hed₂ : Denotes Φ ed₂ CD₂)
    (hCD₂ : CD₂.rnd (fpy decode) = some cd₂.round) (hcd₂ : cd₂.IsFixed (n + 1) .toZero)
    (hgt : g ≠ t) (hEt : gEven ≠ t) (hgE : g ≠ gEven)
    (hfin : ∀ σ, Γ.Holds σ → ∀ u, σ t = some (.num u) → ∃ y, u = .finite y) :
    Equiv Φ {g, gEven} Γ (some C) (.assign x (.arithOp .round [.var t]))
      (.seq (.withCtx ed (.assign g (.arithOp .round [.var t])))
        (.seq (.withCtx ed₂ (.assign gEven (.arithOp .round [.var t])))
          (.withCtx .real (.ite (roundsAway n t g gEven rm)
            (.ite (.le (.cst 0) (.var t)) (.assign x (.add (.var g) (.cst (2 ^ n))))
              (.assign x (.sub (.var g) (.cst (2 ^ n)))))
            (.assign x (.var g)))))) :=
  equiv_base hC hed hCD hed₂ hCD₂ hgt hEt hgE hfin fun σ y ht hg hE => by
    rw [hcd.round, show (rndInt cd.F .toZero y n : ℝ) = rndInt c.F .toZero y n from rfl] at hg
    rw [hcd₂.round, show (rndInt cd₂.F .toZero y (n + 1) : ℝ) = rndInt c.F .toZero y (n + 1)
      from rfl] at hE
    obtain ⟨b, hev, hb⟩ := eval_roundsAway n rm ht hg hE
    rw [hc.round, rndInt_away hc.p hc.exp]
    cases b
    · rw [if_neg fun h' => Bool.false_ne_true (hb.mpr h')]
      exact .iteFalse hev (.assign (.var hg))
    · rw [if_pos (hb.mp rfl)]
      have hs : Eval Φ σ .real (.le (.cst 0) (.var t)) (.bool (decide (0 ≤ y))) := by
        simpa using Eval.exact₂ (Φ := Φ) (op := .le) (Eval.num (n := .finite 0)) (.var ht) rfl
      by_cases hy : 0 ≤ y
      · rw [if_pos hy]
        exact .iteTrue hev (.iteTrue (by simpa [hy] using hs) (.assign (.add_real (.var hg) .num)))
      · rw [if_neg hy]
        exact .iteTrue hev (.iteFalse (by simpa [hy] using hs) (.assign (.sub_real (.var hg) .num)))

end Fpy
