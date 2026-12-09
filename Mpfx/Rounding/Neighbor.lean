import Mpfx.Rounding.Parity
import Mpfx.Rounding.Ulp

/-!
# Adjacent values

`nextUp` and `nextDown` are IEEE 754's `nextUp` and `nextDown`: the values of `F`
adjacent to `y ∈ F` above and below. Each rounds the point half a step past `y`, which
lies strictly between `y` and its neighbour. Off the grid, the round-down and the
round-up are adjacent (`nextUp_rndDown`, `nextDown_rndUp`) and of opposite parity
(`isOdd_rndUp_iff`).
-/

namespace Mpfx

/-- The value of `F` after `y ∈ F` (IEEE `nextUp`). -/
noncomputable def nextUp (F : FiniteFormat) (y : ℝ) : Dyadic :=
  rndUp F (y + ulp F y / 2)

/-- The value of `F` before `y ∈ F` (IEEE `nextDown`). -/
noncomputable def nextDown (F : FiniteFormat) (y : ℝ) : Dyadic :=
  rndDown F (y - ulp F y / 2)

theorem nextDown_eq_neg (F : FiniteFormat) (y : ℝ) :
    (nextDown F y : ℝ) = -(nextUp F (-y) : ℝ) := by
  rw [nextDown, nextUp, ulp_neg, show y - ulp F y / 2 = -(-y + ulp F y / 2) by ring,
    rndDown_neg_real]

/-- `⌈s⌉ = ⌊s⌋ + 1` off the grid. -/
private theorem ceil_eq_floor_add_one {F : FiniteFormat} {x : ℝ} (hx : (rndDown F x : ℝ) < x) :
    ⌈x * (2 : ℝ) ^ (-F.canonicalExp x)⌉ = ⌊x * (2 : ℝ) ^ (-F.canonicalExp x)⌋ + 1 := by
  set s := x * (2 : ℝ) ^ (-F.canonicalExp x)
  have hs : (⌊s⌋ : ℝ) < s := by
    rw [rndDown_eq, Dyadic.coe_ofIntZpow] at hx
    refine lt_of_mul_lt_mul_right ?_ (zpow_pos (two_pos (α := ℝ)) (F.canonicalExp x)).le
    rw [show s * 2 ^ F.canonicalExp x = x from mul_zpow_neg_self x _]
    exact hx
  have := (Int.cast_lt (R := ℝ)).mp (hs.trans_le (Int.le_ceil s))
  exact le_antisymm (Int.ceil_le_floor_add_one s) (by omega)

/-- Off the grid, the round-up is one step above the round-down. -/
theorem rndUp_eq_rndDown_add_ulp (F : FiniteFormat) {x : ℝ} (hx : (rndDown F x : ℝ) < x) :
    (rndUp F x : ℝ) = (rndDown F x : ℝ) + ulp F x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  rw [rndUp_eq, ceil_eq_floor_add_one hx, rndDown_eq, Dyadic.coe_ofIntZpow, Dyadic.coe_ofIntZpow,
    ulp_of_ne_zero F hx0]
  push_cast; ring

/-- A value within one step of `x` has canonical exponent at most one above `x`'s. -/
private theorem canonicalExp_le_add_one {F : FiniteFormat} {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : |y| ≤ |x| + 2 ^ F.canonicalExp x) : F.canonicalExp y ≤ F.canonicalExp x + 1 := by
  refine (F.canonicalExp_le_iff hy).mpr
    ⟨fun p hp => ?_, fun e he => (F.exp_le_canonicalExp x he).trans (by omega)⟩
  have hc := F.log_sub_p_le_canonicalExp hx hp
  set M := max (Int.log 2 |x| + 1) (F.canonicalExp x)
  have hlt : |y| < (2 : ℝ) ^ (M + 1) := by
    rw [zpow_add_one₀ two_ne_zero, mul_two]
    refine h.trans_lt
      (add_lt_add_of_lt_of_le ?_ (zpow_le_zpow_right₀ one_le_two (le_max_right _ _)))
    exact (Int.lt_zpow_succ_log_self one_lt_two |x|).trans_le
      (zpow_le_zpow_right₀ one_le_two (le_max_left _ _))
  have := (Int.lt_zpow_iff_log_lt one_lt_two (abs_pos.mpr hy)).mp (by exact_mod_cast hlt)
  omega

/-- Without a minimum quantum, a positive value rounds down to a positive value. -/
theorem rndDown_pos_of_exp_bot {F : FiniteFormat} (hexp : F.exp = ⊥) {x : ℝ} (hx : 0 < x) :
    0 < (rndDown F x : ℝ) := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ, F.p = p := by
    cases hp : F.p using ENat.recTopCoe with
    | top => exact (F.finite.elim (· hp) (· hexp)).elim
    | coe p => exact ⟨p, rfl⟩
  have := F.p_pos hp
  refine rndDown_pos_of_isAboveQuantum F hx ?_
  change F.canonicalExp x ≤ Int.log 2 |x|
  rw [canonicalExp_expBot hp hexp hx.ne']
  omega

/-- Off the grid, the step at the round-down is positive and at most twice `x`'s. -/
private theorem ulp_rndDown {F : FiniteFormat} {x : ℝ} (hx : (rndDown F x : ℝ) < x) :
    0 < ulp F (rndDown F x) ∧ ulp F (rndDown F x) ≤ 2 * ulp F x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  set d := rndDown F x
  rw [ulp_of_ne_zero F hx0]
  by_cases hd : (d : ℝ) = 0
  · -- `d = 0 < x`, so `F` has a minimum quantum: without one, `x` rounds down into its binade.
    obtain ⟨e, he⟩ : ∃ e : ℤ, F.exp = (e : QExp) := by
      cases hexp : F.exp using QExp.recBotCoe with
      | coe e => exact ⟨e, rfl⟩
      | bot => exact absurd hd (rndDown_pos_of_exp_bot hexp (by rwa [hd] at hx)).ne'
    rw [hd, ulp_eq_zpow_of F (by simp [he]), canonicalExp_zero F he]
    refine ⟨zpow_pos two_pos _, ?_⟩
    rw [← zpow_one_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by have := F.exp_le_canonicalExp x he; omega)
  · rw [ulp_of_ne_zero F hd]
    refine ⟨zpow_pos two_pos _, ?_⟩
    have hlt := lt_rndDown_add_ulp F (x := x) (by simp [hx0])
    rw [ulp_of_ne_zero F hx0] at hlt
    have hle : |(d : ℝ)| ≤ |x| + 2 ^ F.canonicalExp x := by
      rw [abs_le]; constructor <;> cases abs_cases x <;> linarith [rndDown_le F x]
    rw [← zpow_one_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by have := canonicalExp_le_add_one hx0 hd hle; omega)

/-- **Off the grid, the round-up is the value after the round-down.** -/
theorem nextUp_rndDown (F : FiniteFormat) {x : ℝ} (hx : (rndDown F x : ℝ) < x) :
    nextUp F (rndDown F x) = rndUp F x := by
  obtain ⟨hpos, hle⟩ := ulp_rndDown hx
  have hu := rndUp_eq_rndDown_add_ulp F hx
  refine RoundsFinite.unique (not_isUndefined_toPositive _) (rndUp_spec F _)
    ⟨rndUp_mem F x, by rw [hu]; linarith, fun z hz hwz => ?_⟩
  rcases le_or_gt (z : ℝ) x with h | h
  · linarith [rndDown_max F x hz h]
  · exact rndUp_min F x hz h.le

/-- **Off the grid, the round-down is the value before the round-up.** -/
theorem nextDown_rndUp (F : FiniteFormat) {x : ℝ} (hx : (rndDown F x : ℝ) < x) :
    nextDown F (rndUp F x) = rndDown F x := by
  have hx' : (rndDown F (-x) : ℝ) < -x := by
    rw [rndDown_neg_real]
    refine neg_lt_neg (lt_of_le_of_ne (le_rndUp F x) fun h => ?_)
    linarith [rndDown_max F x (rndUp_mem F x) h.ge]
  refine Dyadic.ext_real ?_
  rw [nextDown_eq_neg, ← rndDown_neg_real, nextUp_rndDown F hx', ← rndDown_neg_real, neg_neg]

/-- **Off the grid, the round-down and the round-up alternate in parity.** -/
theorem isOdd_rndUp_iff {F : FiniteFormat} (h : ¬ F.IsUndefined .toOdd) {x : ℝ}
    (hx : (rndDown F x : ℝ) < x) : F.IsOdd (rndUp F x) ↔ ¬ F.IsOdd (rndDown F x) := by
  have hs : (⌊x * (2 : ℝ) ^ (-F.canonicalExp x)⌋ : ℝ) ≠ x * (2 : ℝ) ^ (-F.canonicalExp x) := by
    intro hs
    rw [rndDown_eq, Dyadic.coe_ofIntZpow, hs, mul_zpow_neg_self] at hx
    exact lt_irrefl _ hx
  rw [rndUp_eq, ceil_eq_floor_add_one hx, rndDown_eq]
  exact neighbors_alternate x h hs

end Mpfx
