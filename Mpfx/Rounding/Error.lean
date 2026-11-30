import Mpfx.Rounding.Monotone
import Mpfx.Rounding.Ulp

/-!
# Exact operations

When a rounded operation is exact (Flocq `Prop/`):

* `sub_mem_of_le_two_mul`: Sterbenz's lemma, `y/2 ≤ x ≤ 2y` makes `x − y` exact;
* `RoundsFinite.sub_mem_of_add`: Fast2Sum's middle step `s − x` is exact when
  `|y| ≤ |x|`;
* `RoundsFinite.add_sub_mem`: the error of a nearest sum is a value of `F`;
* `RoundsFinite.sign_eq`: rounding keeps the sign of a multiple of the minimum
  quantum.

All rest on `mem_unbounded_of_abs_le`: a multiple of `w`'s step no larger than `w`
is a value of `F`.
-/

namespace Mpfx

/-- A multiple of `w`'s step no larger than `w` in magnitude is a value of `F`. -/
theorem mem_unbounded_of_abs_le (F : FiniteFormat) {w : ℝ} {z : Dyadic} {k : ℤ}
    (hz : (z : ℝ) = k * 2 ^ F.canonicalExp w) (hle : |(z : ℝ)| ≤ |w|) : z ∈ F.unbounded := by
  by_cases hz0 : (z : ℝ) = 0
  · rw [eq_zero_of_coe_real_zero hz0]
    exact F.unbounded.zero_mem
  exact F.mem_unbounded_of_mul_zpow_canonicalExp
    (hz.trans (two_zpow_shift k (F.canonicalExp_mono hz0 hle)))

/-- A value of `F` is a multiple of a step at most its own. -/
private theorem exists_mul_zpow_of_le {F : FiniteFormat} {x : Dyadic} (hx : x ∈ F.unbounded)
    {g : ℤ} (hg : g ≤ F.canonicalExp x) : ∃ m : ℤ, (x : ℝ) = m * 2 ^ g := by
  obtain ⟨m, hm⟩ := F.exists_mul_zpow_canonicalExp hx
  exact ⟨_, hm.trans (two_zpow_shift m hg)⟩

/-- **Sterbenz's lemma**: for `x, y ∈ F` with `y ≤ 2x` and `x ≤ 2y`, `x − y ∈ F`. -/
theorem sub_mem_of_le_two_mul (F : FiniteFormat) {x y : Dyadic} (hx : x ∈ F.unbounded)
    (hy : y ∈ F.unbounded) (h₁ : (y : ℝ) ≤ 2 * x) (h₂ : (x : ℝ) ≤ 2 * y) :
    x - y ∈ F.unbounded := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hy0 : (0 : ℝ) ≤ y := by linarith
  rcases le_total (F.canonicalExp x) (F.canonicalExp y) with h | h
  · obtain ⟨mx, hmx⟩ := F.exists_mul_zpow_canonicalExp hx
    obtain ⟨my, hmy⟩ := exists_mul_zpow_of_le hy h
    refine mem_unbounded_of_abs_le F (w := x) (k := mx - my) ?_ ?_
    · push_cast; linear_combination hmx - hmy
    · rw [Dyadic.coe_real_sub, abs_le, abs_of_nonneg hx0]; constructor <;> linarith
  · obtain ⟨mx, hmx⟩ := exists_mul_zpow_of_le hx h
    obtain ⟨my, hmy⟩ := F.exists_mul_zpow_canonicalExp hy
    refine mem_unbounded_of_abs_le F (w := y) (k := mx - my) ?_ ?_
    · push_cast; linear_combination hmx - hmy
    · rw [Dyadic.coe_real_sub, abs_le, abs_of_nonneg hy0]; constructor <;> linarith

/-- `2x ∈ F` for `x ∈ F`. -/
private theorem two_mul_mem' {F : FiniteFormat} {x : Dyadic} (hx : x ∈ F.unbounded) :
    ∃ d : Dyadic, d ∈ F.unbounded ∧ (d : ℝ) = 2 * x := by
  obtain ⟨m, hm⟩ := F.exists_mul_zpow_canonicalExp hx
  refine ⟨Dyadic.ofIntZpow m (F.canonicalExp x + 1), ofIntZpow_mem_unbounded F
    (fun he => (F.exp_le_canonicalExp (x : ℝ) he).trans (by omega)) fun hp => ?_, ?_⟩
  · by_cases hx0 : (x : ℝ) = 0
    · have : m = 0 := by
        have := hm ▸ hx0
        exact_mod_cast (mul_eq_zero.mp this).resolve_right (zpow_ne_zero _ two_ne_zero)
      simp [this]
    exact (F.abs_lt_of_mul_zpow_canonicalExp hp hx0 hm).le
  · rw [Dyadic.coe_ofIntZpow, zpow_add_one₀ two_ne_zero]; linear_combination (-2 : ℝ) * hm

/-- `2x ∈ F` for `x ∈ F`. -/
theorem two_mul_mem {F : FiniteFormat} {x : Dyadic} (hx : x ∈ F.unbounded) :
    2 * x ∈ F.unbounded := by
  obtain ⟨d, hd, hd2⟩ := two_mul_mem' hx
  rwa [show 2 * x = d from Dyadic.ext_real (by rw [hd2]; push_cast; rfl)]

/-- Fast2Sum's middle step for `x ≥ 0`. -/
private theorem sub_mem_of_add_nonneg {F : FiniteFormat} {rm : RoundingMode}
    (hrm : ¬ F.IsUndefined rm) {x y s : Dyadic} (hx : x ∈ F.unbounded) (hy : y ∈ F.unbounded)
    (hx0 : (0 : ℝ) ≤ x) (hxy : |(y : ℝ)| ≤ x)
    (hs : RoundsFinite F.unbounded rm ((x : ℝ) + y) s) :
    s - x ∈ F.unbounded ∧ |((s - x : Dyadic) : ℝ)| ≤ |(x : ℝ)| := by
  have hyl := neg_abs_le (y : ℝ)
  have hyu := le_abs_self (y : ℝ)
  -- `0 ≤ s`, by monotonicity from `0`.
  have hs0 : (0 : ℝ) ≤ s := by
    have := RoundsFinite.mono hrm (by rw [Dyadic.coe_real_zero]; linarith)
      (RoundsFinite.self rm F.unbounded.zero_mem) hs
    rwa [Dyadic.coe_real_zero] at this
  rw [Dyadic.coe_real_sub, abs_of_nonneg hx0]
  rcases le_total 0 (y : ℝ) with hy0 | hy0
  · -- `x ≤ s ≤ 2x`: Sterbenz.
    have hxs := RoundsFinite.mono hrm (by linarith) (RoundsFinite.self rm hx) hs
    obtain ⟨d, hd, hd2⟩ := two_mul_mem' hx
    have hs2 := RoundsFinite.mono hrm (by rw [hd2]; linarith) hs (RoundsFinite.self rm hd)
    rw [hd2] at hs2
    refine ⟨sub_mem_of_le_two_mul F hs.1 hx (by linarith) hs2, ?_⟩
    rw [abs_le]; constructor <;> linarith
  -- `0 ≤ s ≤ x`.
  have hsx := RoundsFinite.mono hrm (by linarith) hs (RoundsFinite.self rm hx)
  refine ⟨?_, by rw [abs_le]; constructor <;> linarith⟩
  by_cases hxs : (x : ℝ) ≤ 2 * s
  · exact sub_mem_of_le_two_mul F hs.1 hx (by linarith) (by linarith)
  by_cases hxy2 : (x : ℝ) ≤ 2 * -y
  · -- `x + y` is exact by Sterbenz, so `s − x = y`.
    have hsub := sub_mem_of_le_two_mul F hx (F.unbounded.neg_mem hy)
      (by rw [Dyadic.coe_real_neg]; linarith) (by rw [Dyadic.coe_real_neg]; linarith)
    have hxy' : ((x - -y : Dyadic) : ℝ) = (x : ℝ) + y := by push_cast; ring
    have := RoundsFinite.eq_of_mem hsub (hxy' ▸ hs)
    rw [this, show x - -y - x = y by
      exact Dyadic.ext_real (by push_cast; ring)]
    exact hy
  -- `s < x/2 < x + y`, so `x/2 ∉ F`: `x` lies on the minimum quantum, a step every value meets.
  have hfaith := hs.isFaithfulRound
  have hdown : ∀ z : Dyadic, z ∈ F.unbounded → (z : ℝ) ≤ (x : ℝ) + y → (z : ℝ) ≤ s := by
    rcases hfaith with ⟨-, -, h⟩ | ⟨-, h, -⟩
    · exact h
    · exact absurd h (by linarith)
  have hx0' : (x : ℝ) ≠ 0 := by intro h; rw [h] at hxs; exact hxs (by linarith)
  obtain ⟨m, hm⟩ := F.exists_mul_zpow_canonicalExp hx
  have he : F.exp = ((F.canonicalExp x : ℤ) : QExp) := by
    by_contra hne
    have hmem : Dyadic.ofIntZpow m (F.canonicalExp x - 1) ∈ F.unbounded :=
      ofIntZpow_mem_unbounded F (fun {e'} he' => by
          have := F.exp_le_canonicalExp x he'
          have : e' ≠ F.canonicalExp x := fun h => hne (by rw [he', h])
          omega)
        fun hp => (F.abs_lt_of_mul_zpow_canonicalExp hp hx0' hm).le
    have hhalf : ((Dyadic.ofIntZpow m (F.canonicalExp x - 1) : Dyadic) : ℝ) = x / 2 := by
      rw [Dyadic.coe_ofIntZpow, zpow_sub_one₀ two_ne_zero]; linear_combination (-1 / 2 : ℝ) * hm
    have := hdown _ hmem (by rw [hhalf]; linarith)
    rw [hhalf] at this
    exact hxs (by linarith)
  obtain ⟨ms, hms⟩ := exists_mul_zpow_of_le hs.1 (F.exp_le_canonicalExp _ he)
  refine mem_unbounded_of_abs_le F (w := x) (k := ms - m) ?_ ?_
  · push_cast; linear_combination hms - hm
  · rw [Dyadic.coe_real_sub, abs_le, abs_of_nonneg hx0]; constructor <;> linarith

/-- **Fast2Sum's middle step is exact** (Dekker): for `x, y ∈ F` with `|y| ≤ |x|` and `s`
the nearest rounding of `x + y`, `s − x ∈ F`, and `|s − x| ≤ |x|`. -/
theorem RoundsFinite.sub_mem_of_add {F : FiniteFormat} {tb : TieBreak}
    (hrm : ¬ F.IsUndefined (.nearest tb)) {x y s : Dyadic} (hx : x ∈ F.unbounded)
    (hy : y ∈ F.unbounded) (hxy : |(y : ℝ)| ≤ |(x : ℝ)|)
    (hs : RoundsFinite F.unbounded (.nearest tb) ((x : ℝ) + y) s) :
    s - x ∈ F.unbounded ∧ |((s - x : Dyadic) : ℝ)| ≤ |(x : ℝ)| := by
  rcases le_total 0 (x : ℝ) with hx0 | hx0
  · exact sub_mem_of_add_nonneg hrm hx hy hx0 (by rwa [abs_of_nonneg hx0] at hxy) hs
  have hs' : RoundsFinite F.unbounded (.nearest tb) (((-x : Dyadic) : ℝ) + ((-y : Dyadic) : ℝ))
      (-s) := by
    rw [Dyadic.coe_real_neg, Dyadic.coe_real_neg, ← neg_add]
    exact (RoundsFinite.neg_nearest _ tb _ s).mp hs
  obtain ⟨hm, hle⟩ := sub_mem_of_add_nonneg hrm (F.unbounded.neg_mem hx) (F.unbounded.neg_mem hy)
    (by rw [Dyadic.coe_real_neg]; linarith)
    (by rw [Dyadic.coe_real_neg, Dyadic.coe_real_neg, abs_neg, ← abs_of_nonpos hx0]; exact hxy) hs'
  rw [show -s - -x = -(s - x) by abel] at hm hle
  rw [Dyadic.coe_real_neg, abs_neg, Dyadic.coe_real_neg, abs_neg] at hle
  exact ⟨by simpa using F.unbounded.neg_mem hm, hle⟩

/-- A nearest rounding is at least as close as any value of `F`. -/
theorem RoundsFinite.abs_sub_le {F : FiniteFormat} {tb : TieBreak} {x : ℝ} {y z : Dyadic}
    (h : RoundsFinite F.unbounded (.nearest tb) x y) (hz : z ∈ F.unbounded) :
    |x - y| ≤ |x - z| := by
  have hmin : ∀ w : Dyadic, w ∈ F.unbounded → IsFaithfulRound F.unbounded x w →
      |x - y| ≤ |x - w| := by
    cases tb
    · obtain ⟨-, -, hmin, -⟩ := h; exact hmin
    · obtain ⟨-, -, hmin, -⟩ := h; exact hmin
  rcases le_total (z : ℝ) x with hzx | hzx
  · refine (hmin _ (rndDown_mem F x) (rndDown_spec F x).isFaithfulRound).trans ?_
    have := rndDown_max F x hz hzx
    rw [abs_of_nonneg (by linarith [rndDown_le F x]), abs_of_nonneg (by linarith)]
    linarith
  · refine (hmin _ (rndUp_mem F x) (rndUp_spec F x).isFaithfulRound).trans ?_
    have := rndUp_min F x hz hzx
    rw [abs_of_nonpos (by linarith [le_rndUp F x]), abs_of_nonpos (by linarith)]
    linarith

/-- The error of a nearest sum, for the summand with the smaller step. -/
private theorem add_sub_mem_of_le {F : FiniteFormat} {tb : TieBreak} {x y s : Dyadic}
    (hx : x ∈ F.unbounded) (hy : y ∈ F.unbounded) (hxy : F.canonicalExp y ≤ F.canonicalExp x)
    (hs : RoundsFinite F.unbounded (.nearest tb) ((x : ℝ) + y) s) : x + y - s ∈ F.unbounded := by
  obtain ⟨mx, hmx⟩ := exists_mul_zpow_of_le hx hxy
  obtain ⟨my, hmy⟩ := F.exists_mul_zpow_canonicalExp hy
  obtain ⟨ms, hms⟩ := hs.mul_zpow_of_mul_zpow (z := mx + my)
    (by push_cast; linear_combination hmx + hmy)
  refine mem_unbounded_of_abs_le F (w := y) (k := mx + my - ms) ?_ ?_
  · push_cast; linear_combination hmx + hmy - hms
  · have := hs.abs_sub_le hx
    rw [show (x : ℝ) + y - x = y by ring] at this
    rwa [Dyadic.coe_real_sub, Dyadic.coe_real_add]

/-- **The error of a nearest sum is a value of `F`** (Flocq `plus_error`). -/
theorem RoundsFinite.add_sub_mem {F : FiniteFormat} {tb : TieBreak} {x y s : Dyadic}
    (hx : x ∈ F.unbounded) (hy : y ∈ F.unbounded)
    (hs : RoundsFinite F.unbounded (.nearest tb) ((x : ℝ) + y) s) : x + y - s ∈ F.unbounded := by
  rcases le_total (F.canonicalExp y) (F.canonicalExp x) with h | h
  · exact add_sub_mem_of_le hx hy h hs
  · rw [add_comm x y]
    exact add_sub_mem_of_le hy hx h (by rwa [add_comm])

/-- A positive multiple of the minimum quantum rounds down to a positive value. -/
private theorem rndDown_pos {F : FiniteFormat} {z : Dyadic} (hz : 0 < (z : ℝ))
    (hq : Dyadic.quantumAtLeast F.exp z) : 0 < (rndDown F z : ℝ) := by
  cases hexp : F.exp using QExp.recBotCoe with
  | bot =>
    obtain ⟨p, hp⟩ : ∃ p : ℕ, F.p = p := by
      cases hp : F.p using ENat.recTopCoe with
      | top => exact (F.finite.elim (· hp) (· hexp)).elim
      | coe p => exact ⟨p, rfl⟩
    have := F.p_pos hp
    refine rndDown_pos_of_isAboveQuantum F hz ?_
    change F.canonicalExp z ≤ Int.log 2 |(z : ℝ)|
    rw [canonicalExp_expBot hp hexp hz.ne']
    omega
  | coe e =>
    rw [hexp] at hq
    obtain ⟨m, hm⟩ := (Dyadic.quantumAtLeast_coe_real e z).mp hq
    have h2 : (0 : ℝ) < 2 ^ e := zpow_pos two_pos e
    have hm0 : (0 : ℤ) < m := by exact_mod_cast pos_of_mul_pos_left (hm ▸ hz) h2.le
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have hle := rndDown_max F z (F.zpow_mem_unbounded (j := e) (by rw [hexp]))
      (by rw [Dyadic.coe_ofIntZpow, hm]; push_cast; nlinarith)
    rw [Dyadic.coe_ofIntZpow] at hle
    push_cast at hle
    linarith

/-- **Rounding keeps the sign of a multiple of the minimum quantum**: such a value is `0`
or at least the smallest positive value in magnitude. -/
theorem RoundsFinite.sign_eq {F : FiniteFormat} {rm : RoundingMode} {z e : Dyadic}
    (h : RoundsFinite F.unbounded rm z e) (hq : Dyadic.quantumAtLeast F.exp z) :
    SignType.sign (e : ℝ) = SignType.sign (z : ℝ) := by
  have hde : (rndDown F z : ℝ) ≤ e ∧ (e : ℝ) ≤ rndUp F z := by
    rcases h.isFaithfulRound.eq_or_eq (rndDown_spec F z) (rndUp_spec F z) with rfl | rfl
    · exact ⟨le_rfl, (rndDown_le F z).trans (le_rndUp F z)⟩
    · exact ⟨(rndDown_le F z).trans (le_rndUp F z), le_rfl⟩
  rcases lt_trichotomy (z : ℝ) 0 with hz | hz | hz
  · have := rndDown_pos (z := -z) (by rw [Dyadic.coe_real_neg]; linarith)
      (Dyadic.quantumAtLeast_neg hq)
    rw [Dyadic.coe_real_neg, rndDown_neg_real] at this
    rw [sign_neg hz, sign_neg (by linarith)]
  · have h0 : RoundsFinite F.unbounded rm 0 e := hz ▸ h
    rw [hz, RoundsFinite.eq_zero_of_zero h0, Dyadic.coe_real_zero]
  · rw [sign_pos hz, sign_pos ((rndDown_pos hz hq).trans_le hde.1)]

/-- Rounding stays within `w ∈ F`: `|x| ≤ w` gives `|z| ≤ w`. -/
theorem RoundsFinite.abs_le {F : FiniteFormat} {rm : RoundingMode} (hrm : ¬ F.IsUndefined rm)
    {x : ℝ} {z w : Dyadic} (h : RoundsFinite F.unbounded rm x z) (hw : w ∈ F.unbounded)
    (hxw : |x| ≤ w) : |(z : ℝ)| ≤ w := by
  have hup := RoundsFinite.mono hrm (_root_.abs_le.mp hxw).2 h (RoundsFinite.self rm hw)
  have hdn := RoundsFinite.mono hrm (by rw [Dyadic.coe_real_neg]; exact (_root_.abs_le.mp hxw).1)
    (RoundsFinite.self rm (F.unbounded.neg_mem hw)) h
  rw [Dyadic.coe_real_neg] at hdn
  exact _root_.abs_le.mpr ⟨hdn, hup⟩

/-- Rounding keeps the sign of `x`, and stays at least `w`, when `w ≤ |x|` for a positive
`w ∈ F`. -/
theorem RoundsFinite.le_abs {F : FiniteFormat} {rm : RoundingMode} (hrm : ¬ F.IsUndefined rm)
    {x : ℝ} {z w : Dyadic} (h : RoundsFinite F.unbounded rm x z) (hw : w ∈ F.unbounded)
    (hw0 : 0 < (w : ℝ)) (hwx : (w : ℝ) ≤ |x|) :
    (w : ℝ) ≤ |(z : ℝ)| ∧ SignType.sign (z : ℝ) = SignType.sign x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hwx
    have := RoundsFinite.mono hrm hwx (RoundsFinite.self rm hw) h
    rw [abs_of_pos (hw0.trans_le this), sign_pos (hw0.trans_le this), sign_pos (hw0.trans_le hwx)]
    exact ⟨this, rfl⟩
  · rw [abs_of_nonpos hx] at hwx
    have := RoundsFinite.mono hrm (by rw [Dyadic.coe_real_neg]; linarith) h
      (RoundsFinite.self rm (F.unbounded.neg_mem hw))
    rw [Dyadic.coe_real_neg] at this
    rw [abs_of_neg (by linarith), sign_neg (by linarith), sign_neg (by linarith)]
    exact ⟨by linarith, rfl⟩

/-- **Relative error of nearest rounding**: in the normal range, `|z − x| ≤ 2^(−p)·|x|`. -/
theorem RoundsFinite.abs_sub_le_mul {F : FiniteFormat} {tb : TieBreak} {p : ℕ}
    (hp : F.p = p) {x : ℝ} {z : Dyadic} (h : RoundsFinite F.unbounded (.nearest tb) x z)
    (hx : x ≠ 0) (hn : F.exp ≤ ((Int.log 2 |x| + 1 - p : ℤ) : QExp)) :
    |(z : ℝ) - x| ≤ 2 ^ (-(p : ℤ)) * |x| := by
  refine (nearest_error_le_half_ulp h).trans ?_
  rw [ulp_of_ne_zero F hx, canonicalExp_closed hp hx hn,
    show Int.log 2 |x| + 1 - (p : ℤ) = Int.log 2 |x| + -(p : ℤ) + 1 by ring,
    zpow_add_one₀ two_ne_zero, zpow_add₀ two_ne_zero, mul_div_cancel_right₀ _ two_ne_zero,
    mul_comm]
  exact mul_le_mul_of_nonneg_left (Int.zpow_log_le_self one_lt_two (abs_pos.mpr hx))
    (zpow_pos two_pos _).le

end Mpfx
