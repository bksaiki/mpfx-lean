import Mpfx.Rounding.Monotone
import Mpfx.Rounding.Neighbor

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

/-- **The error of a nearest product is a value of `F`** when the product lies on the
minimum quantum (Flocq `mult_error_FLT`, under a weaker hypothesis). -/
theorem RoundsFinite.mul_sub_mem {F : FiniteFormat} {tb : TieBreak} {p : ℕ} (hp : F.p = p)
    {e : ℤ} (hexp : F.exp = (e : QExp)) {x y u : Dyadic} (hx : x ∈ F.unbounded)
    (hy : y ∈ F.unbounded) (hq : Dyadic.quantumAtLeast (e : QExp) (x * y))
    (hu : RoundsFinite F.unbounded (.nearest tb) ((x * y : Dyadic) : ℝ) u) :
    x * y - u ∈ F.unbounded := by
  by_cases hxy : ((x * y : Dyadic) : ℝ) = 0
  · have h0 : RoundsFinite F.unbounded (.nearest tb) 0 u := hxy ▸ hu
    rw [show x * y - u = 0 from eq_zero_of_coe_real_zero (by
      rw [Dyadic.coe_real_sub, hxy, RoundsFinite.eq_zero_of_zero h0, Dyadic.coe_real_zero,
        sub_zero])]
    exact F.unbounded.zero_mem
  have hx0 : (x : ℝ) ≠ 0 := fun h => hxy (by rw [Dyadic.coe_real_mul, h, zero_mul])
  have hy0 : (y : ℝ) ≠ 0 := fun h => hxy (by rw [Dyadic.coe_real_mul, h, mul_zero])
  obtain ⟨mx, hmx⟩ := F.exists_mul_zpow_canonicalExp hx
  obtain ⟨my, hmy⟩ := F.exists_mul_zpow_canonicalExp hy
  have hmxp := F.abs_lt_of_mul_zpow_canonicalExp hp hx0 hmx
  have hmyp := F.abs_lt_of_mul_zpow_canonicalExp hp hy0 hmy
  set cx := F.canonicalExp x
  set cy := F.canonicalExp y
  -- `xy` and its rounding lie on `2^G`, `G = max(cexp x + cexp y, e)`.
  set G := max (cx + cy) e
  have hxyG : ∃ k : ℤ, ((x * y : Dyadic) : ℝ) = k * 2 ^ G := by
    rcases max_choice (cx + cy) e with h | h
    · rw [show G = cx + cy from h, Dyadic.coe_real_mul, hmx, hmy, zpow_add₀ two_ne_zero]
      exact ⟨mx * my, by push_cast; ring⟩
    · rw [show G = e from h]; exact (Dyadic.quantumAtLeast_coe_real e _).mp hq
  obtain ⟨k₁, hk₁⟩ := hxyG
  obtain ⟨k₂, hk₂⟩ := hu.mul_zpow_of_mul_zpow hk₁
  -- `|xy − u| ≤ ulp(xy)/2 ≤ 2^(G+p)`.
  have hlt : ∀ {z : Dyadic} {m : ℤ} {c : ℤ}, (z : ℝ) = m * 2 ^ c → |m| < (2 : ℤ) ^ p →
      |(z : ℝ)| < 2 ^ (c + p) := by
    intro z m c hz hm
    have hm' : |(m : ℝ)| < 2 ^ p := by exact_mod_cast hm
    rw [hz, abs_mul, abs_of_pos (zpow_pos two_pos c : (0 : ℝ) < 2 ^ c), zpow_add₀ two_ne_zero,
      zpow_natCast, mul_comm ((2 : ℝ) ^ c)]
    exact mul_lt_mul_of_pos_right hm' (zpow_pos two_pos c)
  have hlog : Int.log 2 |((x * y : Dyadic) : ℝ)| < cx + cy + 2 * p := by
    refine (Int.lt_zpow_iff_log_lt one_lt_two (abs_pos.mpr hxy)).mp ?_
    have h := mul_lt_mul'' (hlt hmx hmxp) (hlt hmy hmyp) (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul, ← Dyadic.coe_real_mul, ← zpow_add₀ two_ne_zero] at h
    rwa [show cx + cy + 2 * (p : ℤ) = cx + p + (cy + p) by ring]
  have hcexp : F.canonicalExp ((x * y : Dyadic) : ℝ) ≤ G + p + 1 :=
    (F.canonicalExp_le_iff hxy).mpr ⟨fun p' hp' => by
      rw [hp] at hp'; have := Nat.cast_injective hp'; subst this; omega,
      fun e' he' => by rw [hexp] at he'; have := WithBot.coe_injective he'; subst this; omega⟩
  have herr := nearest_error_le_half_ulp hu
  rw [ulp_of_ne_zero F hxy] at herr
  have hk : |k₁ - k₂| ≤ (2 : ℤ) ^ p := by
    have hdiff : ((x * y : Dyadic) : ℝ) - u = ((k₁ - k₂ : ℤ) : ℝ) * 2 ^ G := by
      rw [hk₁, hk₂]; push_cast; ring
    have hb : |((x * y : Dyadic) : ℝ) - u| ≤ 2 ^ p * 2 ^ G :=
      calc |((x * y : Dyadic) : ℝ) - u| ≤ 2 ^ F.canonicalExp ((x * y : Dyadic) : ℝ) / 2 := by
            rwa [abs_sub_comm]
        _ ≤ 2 ^ (G + p + 1) / 2 := by gcongr; exact one_le_two
        _ = 2 ^ p * 2 ^ G := by
            rw [zpow_add_one₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast]; ring
    rw [hdiff, abs_mul, abs_of_pos (zpow_pos two_pos G : (0 : ℝ) < 2 ^ G)] at hb
    exact_mod_cast le_of_mul_le_mul_right hb (zpow_pos two_pos G)
  have hmem := ofIntZpow_mem_unbounded F (k := k₁ - k₂) (e := G)
    (fun {e'} he' => by rw [hexp] at he'; have := WithBot.coe_injective he'; omega)
    (fun {p'} hp' => by rw [hp] at hp'; have := Nat.cast_injective hp'; subst this; exact hk)
  convert hmem using 1
  exact Dyadic.ext_real (by
    rw [Dyadic.coe_ofIntZpow, Dyadic.coe_real_sub, hk₁, hk₂]; push_cast; ring)

/-- The neighbours `d < w < u` in `F` of a multiple `w ∉ F` of `2^m`: `u = d + 2^cexp w` with
`cexp w > m`, each at least `2^m` from `w`, so they also bracket `w + a` for `|a| ≤ 2^(m−1)`. -/
private theorem neighbors_of_not_mem {F : FiniteFormat} {m : ℤ} {w : Dyadic}
    (hw : Dyadic.quantumAtLeast (m : QExp) w) (hwF : w ∉ F.unbounded) :
    m < F.canonicalExp w ∧ (rndUp F w : ℝ) = rndDown F w + 2 ^ F.canonicalExp w ∧
      (2 : ℝ) ^ m ≤ w - rndDown F w ∧ (2 : ℝ) ^ m ≤ rndUp F w - w ∧
      ∀ a : ℝ, |a| ≤ 2 ^ (m - 1) →
        rndDown F (w + a) = rndDown F w ∧ rndUp F (w + a) = rndUp F w := by
  obtain ⟨k, hk⟩ := (Dyadic.quantumAtLeast_coe_real m w).mp hw
  have hw0 : (w : ℝ) ≠ 0 := fun h => hwF (by
    rw [eq_zero_of_coe_real_zero h]; exact F.unbounded.zero_mem)
  set cw := F.canonicalExp (w : ℝ)
  have hcw : m < cw := by
    by_contra hle
    exact hwF (F.mem_unbounded_of_mul_zpow_canonicalExp
      (hk.trans (two_zpow_shift k (not_lt.mp hle))))
  set d := rndDown F w
  set u := rndUp F w
  have hdw : (d : ℝ) < w := lt_of_le_of_ne (rndDown_le F w) fun h =>
    hwF (Dyadic.ext_real h ▸ rndDown_mem F w)
  have hwu : (w : ℝ) < u := lt_of_le_of_ne (le_rndUp F w) fun h =>
    hwF (Dyadic.ext_real h.symm ▸ rndUp_mem F w)
  have hud : (u : ℝ) = d + 2 ^ cw := by
    rw [rndUp_eq_rndDown_add_ulp F hdw, ulp_of_ne_zero F hw0]
  obtain ⟨kd, hkd⟩ : ∃ j : ℤ, (d : ℝ) = j * 2 ^ m :=
    ⟨_, (show (d : ℝ) = _ * 2 ^ cw by
      rw [show d = rndDown F w from rfl, rndDown_eq, Dyadic.coe_ofIntZpow]).trans
      (two_zpow_shift _ hcw.le)⟩
  -- A positive multiple of `2^m` is at least `2^m`.
  have hmul : ∀ n : ℤ, 0 < (n : ℝ) * 2 ^ m → (2 : ℝ) ^ m ≤ n * 2 ^ m := fun n hn => by
    have h0 : (0 : ℤ) < n := by exact_mod_cast pos_of_mul_pos_left hn (zpow_pos two_pos m).le
    exact le_mul_of_one_le_left (zpow_pos two_pos m).le (by exact_mod_cast h0)
  have hwd : (2 : ℝ) ^ m ≤ w - d := by
    have e : ((k - kd : ℤ) : ℝ) * 2 ^ m = w - d := by push_cast; rw [hk, hkd]; ring
    exact e ▸ hmul _ (by rw [e]; linarith)
  have huw : (2 : ℝ) ^ m ≤ u - w := by
    have e : ((kd + 2 ^ (cw - m).toNat - k : ℤ) : ℝ) * 2 ^ m = u - w := by
      have hcwm := two_zpow_shift (K := ℝ) 1 hcw.le
      rw [Int.cast_one, one_mul, one_mul] at hcwm
      rw [hud, hk, hkd, hcwm]; push_cast; ring
    exact e ▸ hmul _ (by rw [e]; linarith)
  refine ⟨hcw, hud, hwd, huw, fun a ha => ?_⟩
  have hav := _root_.abs_le.mp ha
  have h2m : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := two_zpow_dbl m
  have hp := zpow_pos (two_pos (α := ℝ)) (m - 1)
  have hvd : (d : ℝ) < w + a := by linarith
  have hvu : (w : ℝ) + a < u := by linarith
  exact ⟨RoundsFinite.unique (not_isUndefined_toNegative _) (rndDown_spec F _)
      ⟨rndDown_mem F w, hvd.le, fun z hz hzv => by
        rcases le_total (z : ℝ) w with h | h
        · exact rndDown_max F w hz h
        · linarith [rndUp_min F w hz h]⟩,
    RoundsFinite.unique (not_isUndefined_toPositive _) (rndUp_spec F _)
      ⟨rndUp_mem F w, hvu.le, fun z hz hzv => by
        rcases le_total (z : ℝ) w with h | h
        · linarith [rndDown_max F w hz h]
        · exact rndUp_min F w hz h⟩⟩

/-- **Nearest roundings of two nearby values**, the core of ErrFma (Boldo, Muller, "Exact
and Approximated Error of the FMA", IEEE TC 60(2), 2011); this proof is independent. Let `w`
be a multiple of `2^m`, `β₁` its nearest rounding with `w − β₁ ∈ F`, and `|a| ≤ 2^(m−1)`.
The nearest rounding `r₁` of `w + a` has `β₁ − r₁ ∈ F` and `w − r₁ ∈ F`, each at most
`2|a|`, `|w − β₁|` or `max(|β₁|, |r₁|)`. -/
theorem RoundsFinite.sub_mem_of_near {F : FiniteFormat} {tb : TieBreak} {p : ℕ}
    (hp : F.p = p) {e m : ℤ} (hexp : F.exp = (e : QExp)) (hm : e ≤ m) {w a β₁ r₁ : Dyadic}
    (hw : Dyadic.quantumAtLeast (m : QExp) w) (ha : |(a : ℝ)| ≤ 2 ^ (m - 1))
    (hβ : RoundsFinite F.unbounded (.nearest tb) (w : ℝ) β₁) (hβ₂ : w - β₁ ∈ F.unbounded)
    (hr : RoundsFinite F.unbounded (.nearest tb) ((w : ℝ) + a) r₁) :
    β₁ - r₁ ∈ F.unbounded ∧ w - r₁ ∈ F.unbounded ∧
      |((β₁ - r₁ : Dyadic) : ℝ)| ≤ max (2 * |(a : ℝ)|) (max |(β₁ : ℝ)| |(r₁ : ℝ)|) ∧
      |((w - r₁ : Dyadic) : ℝ)| ≤
        max (max (2 * |(a : ℝ)|) |((w - β₁ : Dyadic) : ℝ)|) (max |(β₁ : ℝ)| |(r₁ : ℝ)|) := by
  obtain ⟨k, hk⟩ := (Dyadic.quantumAtLeast_coe_real m w).mp hw
  have hp0 := F.p_pos hp
  have h2m : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := two_zpow_dbl m
  have hpos : ∀ j : ℤ, (0 : ℝ) < 2 ^ j := fun j => zpow_pos two_pos j
  have hzmem : ∀ {j : ℤ}, e ≤ j → Dyadic.ofIntZpow 1 j ∈ F.unbounded := fun hj =>
    F.zpow_mem_unbounded (by rw [hexp]; exact_mod_cast hj)
  have h2z : ∀ j : ℤ, ((Dyadic.ofIntZpow 1 j : Dyadic) : ℝ) = 2 ^ j := fun j => by
    rw [Dyadic.coe_ofIntZpow]; simp
  have hshift : ∀ {i j : ℤ}, i ≤ j → (2 : ℝ) ^ j = ((2 ^ (j - i).toNat : ℤ) : ℝ) * 2 ^ i := by
    intro i j hij
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
    congr 1; ring
  -- A nonzero multiple of `2^j` is at least `2^j`.
  have hmul : ∀ {z : ℝ} {j : ℤ} {n : ℤ}, z = n * 2 ^ j → z ≠ 0 → (2 : ℝ) ^ j ≤ |z| := by
    intro z j n hz hz0
    have hn : n ≠ 0 := by rintro rfl; simp [hz] at hz0
    rw [hz, abs_mul, abs_of_pos (hpos j)]
    exact le_mul_of_one_le_left (hpos j).le (by exact_mod_cast Int.one_le_abs hn)
  by_cases hwF : w ∈ F.unbounded
  · -- `w ∈ F`: `β₁ = w`, and `|w − r₁| ≤ 2|a|` lies on a grid at most `p` digits below `2^m`.
    obtain rfl : β₁ = w := RoundsFinite.eq_of_mem hwF hβ
    have hwr : |((β₁ - r₁ : Dyadic) : ℝ)| ≤ 2 * |(a : ℝ)| := by
      have h := hr.abs_sub_le hwF
      rw [show (β₁ : ℝ) + a - β₁ = a by ring] at h
      rw [Dyadic.coe_real_sub]
      calc |(β₁ : ℝ) - r₁| = |((β₁ : ℝ) + a - r₁) - a| := by ring_nf
        _ ≤ |(β₁ : ℝ) + a - r₁| + |(a : ℝ)| := abs_sub _ _
        _ ≤ 2 * |(a : ℝ)| := by linarith
    have hmem : β₁ - r₁ ∈ F.unbounded := by
      by_cases hw0 : (β₁ : ℝ) = 0
      · rw [show β₁ - r₁ = -r₁ from Dyadic.ext_real (by push_cast; rw [hw0]; ring)]
        exact F.unbounded.neg_mem hr.1
      have hwm := hmul hk hw0
      have hv : (2 : ℝ) ^ (m - 1) ≤ |(β₁ : ℝ) + a| := by
        have h := abs_sub_abs_le_abs_sub (β₁ : ℝ) (-(a : ℝ))
        rw [abs_neg, sub_neg_eq_add] at h
        linarith
      have hv0 : (β₁ : ℝ) + a ≠ 0 := fun h => by rw [h, abs_zero] at hv; linarith [hpos (m - 1)]
      obtain ⟨c, hc⟩ := hr.exists_mul_zpow
      set cv := F.canonicalExp ((β₁ : ℝ) + a)
      have hcv : m - p ≤ cv := by
        have h1 := F.log_sub_p_le_canonicalExp hv0 hp
        have h2 := (Int.zpow_le_iff_le_log one_lt_two (abs_pos.mpr hv0)).mp (by exact_mod_cast hv)
        omega
      have hcve : e ≤ cv := F.exp_le_canonicalExp _ hexp
      set g := min m cv
      obtain ⟨n, hn⟩ : ∃ n : ℤ, ((β₁ - r₁ : Dyadic) : ℝ) = n * 2 ^ g := by
        refine ⟨k * 2 ^ (m - g).toNat - c * 2 ^ (cv - g).toNat, ?_⟩
        rw [Dyadic.coe_real_sub, hk, hc, two_zpow_shift k (min_le_left m cv),
          two_zpow_shift c (min_le_right m cv)]
        push_cast; ring
      have hnb : |n| ≤ (2 : ℤ) ^ p := by
        have h1 : |(n : ℝ)| * 2 ^ g ≤ 2 ^ p * 2 ^ g := by
          rw [← abs_of_pos (hpos g), ← abs_mul, ← hn, abs_of_pos (hpos g)]
          calc |((β₁ - r₁ : Dyadic) : ℝ)| ≤ 2 * |(a : ℝ)| := hwr
            _ ≤ 2 ^ m := by linarith
            _ ≤ 2 ^ (g + p) := zpow_le_zpow_right₀ one_le_two (by omega)
            _ = 2 ^ p * 2 ^ g := by rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]
        exact_mod_cast le_of_mul_le_mul_right h1 (hpos g)
      have := ofIntZpow_mem_unbounded F (k := n) (e := g)
        (fun {e'} he' => by rw [hexp] at he'; have := WithBot.coe_injective he'; omega)
        (fun {p'} hp' => by rw [hp] at hp'; have := Nat.cast_injective hp'; subst this; exact hnb)
      rwa [show Dyadic.ofIntZpow n g = β₁ - r₁ from
        Dyadic.ext_real (by rw [Dyadic.coe_ofIntZpow, hn])] at this
    exact ⟨hmem, hmem, le_max_of_le_left hwr, le_max_of_le_left (le_max_of_le_left hwr)⟩
  -- `w ∉ F`: `w` is at least `2^m` from its neighbours `d < u`, so `w + a ∈ (d, u)`.
  have hw0 : (w : ℝ) ≠ 0 := fun h => hwF (by
    rw [eq_zero_of_coe_real_zero h]; exact F.unbounded.zero_mem)
  obtain ⟨hcw, hud, hwd, huw, hbr⟩ := neighbors_of_not_mem hw hwF
  obtain ⟨hdown, hup⟩ := hbr a ha
  set cw := F.canonicalExp (w : ℝ) with hcw_def
  set d := rndDown F w
  set u := rndUp F w
  obtain ⟨kd, hkd⟩ : ∃ j : ℤ, (d : ℝ) = j * 2 ^ m :=
    ⟨_, (show (d : ℝ) = _ * 2 ^ cw by
      rw [show d = rndDown F w from rfl, rndDown_eq, Dyadic.coe_ofIntZpow]).trans
      (two_zpow_shift _ hcw.le)⟩
  have hav := _root_.abs_le.mp ha
  have hdw : (d : ℝ) < w := by linarith [hpos m]
  have hwu : (w : ℝ) < u := by linarith [hpos m]
  have hβdu := hβ.isFaithfulRound.eq_or_eq (rndDown_spec F w) (rndUp_spec F w)
  have hrdu := hr.isFaithfulRound.eq_or_eq (rndDown_spec F _) (rndUp_spec F _)
  rw [hdown, hup] at hrdu
  have hcwe : e ≤ cw - 1 := by omega
  by_cases heq : β₁ = r₁
  · subst heq
    rw [sub_self]
    refine ⟨F.unbounded.zero_mem, hβ₂, ?_, le_max_of_le_left (le_max_right _ _)⟩
    rw [Dyadic.coe_real_zero, abs_zero]; positivity
  -- `β₁ ≠ r₁`: the midpoint `μ` of `d` and `u` lies between `w` and `w + a`, so `μ = w`.
  have hμ : (w : ℝ) = d + 2 ^ (cw - 1) := by
    have hcw2 : (2 : ℝ) ^ cw = 2 * 2 ^ (cw - 1) := two_zpow_dbl cw
    obtain ⟨j, hj⟩ : ∃ j : ℤ, (d : ℝ) + 2 ^ (cw - 1) - w = j * 2 ^ m := by
      refine ⟨kd + 2 ^ (cw - 1 - m).toNat - k, ?_⟩
      rw [hkd, hk, hshift (show m ≤ cw - 1 by omega)]; push_cast; ring
    have hjb : |(d : ℝ) + 2 ^ (cw - 1) - w| ≤ 2 ^ (m - 1) := by
      rcases hβdu with h1 | h1 <;> rcases hrdu with h2 | h2
      · exact absurd (h1.trans h2.symm) heq
      · -- `β₁ = d`, `r₁ = u`: `w ≤ μ ≤ w + a`.
        have c1 := hβ.abs_sub_le (rndUp_mem F w)
        have c2 := hr.abs_sub_le (rndDown_mem F w)
        rw [h1] at c1; rw [h2] at c2
        rw [abs_of_pos (by linarith : (0 : ℝ) < w - d), abs_of_neg (by linarith : (w : ℝ) - u < 0)]
          at c1
        rw [abs_of_pos (by linarith : (0 : ℝ) < w + a - d),
          abs_of_neg (by linarith : (w : ℝ) + a - u < 0)] at c2
        rw [_root_.abs_le]; constructor <;> linarith
      · -- `β₁ = u`, `r₁ = d`: `w + a ≤ μ ≤ w`.
        have c1 := hβ.abs_sub_le (rndDown_mem F w)
        have c2 := hr.abs_sub_le (rndUp_mem F w)
        rw [h1] at c1; rw [h2] at c2
        rw [abs_of_pos (by linarith : (0 : ℝ) < w - d), abs_of_neg (by linarith : (w : ℝ) - u < 0)]
          at c1
        rw [abs_of_pos (by linarith : (0 : ℝ) < w + a - d),
          abs_of_neg (by linarith : (w : ℝ) + a - u < 0)] at c2
        rw [_root_.abs_le]; constructor <;> linarith
      · exact absurd (h1.trans h2.symm) heq
    by_contra hne
    have := hmul hj (by intro h; exact hne (by linarith))
    linarith [hpos (m - 1)]
  have hne' : ∀ {s t : Dyadic}, (s : ℝ) - t = -(2 : ℝ) ^ cw ∨ (s : ℝ) - t = 2 ^ cw →
      s - t ∈ F.unbounded := by
    intro s t h
    rcases h with h | h
    · rw [show s - t = -Dyadic.ofIntZpow 1 cw from Dyadic.ext_real (by
        rw [Dyadic.coe_real_sub, h, Dyadic.coe_real_neg, h2z])]
      exact F.unbounded.neg_mem (hzmem (by omega))
    · rw [show s - t = Dyadic.ofIntZpow 1 cw from Dyadic.ext_real (by
        rw [Dyadic.coe_real_sub, h, h2z])]
      exact hzmem (by omega)
  have hhalf : ∀ {t : Dyadic}, (w : ℝ) - t = -(2 : ℝ) ^ (cw - 1) ∨ (w : ℝ) - t = 2 ^ (cw - 1) →
      w - t ∈ F.unbounded := by
    intro t h
    rcases h with h | h
    · rw [show w - t = -Dyadic.ofIntZpow 1 (cw - 1) from Dyadic.ext_real (by
        rw [Dyadic.coe_real_sub, h, Dyadic.coe_real_neg, h2z])]
      exact F.unbounded.neg_mem (hzmem hcwe)
    · rw [show w - t = Dyadic.ofIntZpow 1 (cw - 1) from Dyadic.ext_real (by
        rw [Dyadic.coe_real_sub, h, h2z])]
      exact hzmem hcwe
  have hcw2 : (2 : ℝ) ^ cw = 2 * 2 ^ (cw - 1) := two_zpow_dbl cw
  have hpcw := hpos (cw - 1)
  -- `d` and `u` lie on one side of `0 ∈ F`, so their gap is at most the larger of them.
  have hdu : (u : ℝ) - d ≤ max |(d : ℝ)| |(u : ℝ)| := by
    rcases lt_or_gt_of_ne hw0 with h | h
    · have := rndUp_min F w F.unbounded.zero_mem (by rw [Dyadic.coe_real_zero]; exact h.le)
      rw [Dyadic.coe_real_zero] at this
      exact le_max_of_le_left (by rw [abs_of_neg (by linarith)]; linarith)
    · have := rndDown_max F w F.unbounded.zero_mem (by rw [Dyadic.coe_real_zero]; exact h.le)
      rw [Dyadic.coe_real_zero] at this
      exact le_max_of_le_right (by rw [abs_of_pos (by linarith)]; linarith)
  rcases hβdu with h1 | h1 <;> rcases hrdu with h2 | h2
  · exact absurd (h1.trans h2.symm) heq
  · rw [h1, h2]
    refine ⟨hne' (.inl (by linarith)), hhalf (.inl (by linarith)), ?_, ?_⟩ <;>
      rw [Dyadic.coe_real_sub]
    · rw [abs_of_neg (by linarith)]; exact le_max_of_le_right (by linarith)
    · rw [abs_of_neg (by linarith)]; exact le_max_of_le_right (by linarith)
  · rw [h1, h2]
    refine ⟨hne' (.inr (by linarith)), hhalf (.inr (by linarith)), ?_, ?_⟩ <;>
      rw [Dyadic.coe_real_sub]
    · rw [abs_of_pos (by linarith), max_comm |(u : ℝ)|]; exact le_max_of_le_right (by linarith)
    · rw [abs_of_pos (by linarith), max_comm |(u : ℝ)|]; exact le_max_of_le_right (by linarith)
  · exact absurd (h1.trans h2.symm) heq

/-- Rounding within `|w|` for `w ∈ F` of either sign. -/
theorem RoundsFinite.abs_le_abs {F : FiniteFormat} {rm : RoundingMode}
    (hrm : ¬ F.IsUndefined rm) {x : ℝ} {z w : Dyadic} (h : RoundsFinite F.unbounded rm x z)
    (hw : w ∈ F.unbounded) (hxw : |x| ≤ |(w : ℝ)|) : |(z : ℝ)| ≤ |(w : ℝ)| := by
  rcases le_total 0 (w : ℝ) with h0 | h0
  · rw [abs_of_nonneg h0] at hxw ⊢; exact h.abs_le hrm hw hxw
  · have := h.abs_le hrm (F.unbounded.neg_mem hw) (by rwa [Dyadic.coe_real_neg, ← abs_of_nonpos h0])
    rwa [Dyadic.coe_real_neg, ← abs_of_nonpos h0] at this

/-- **A nearest rounding is within half its own step**: `|x − z| ≤ 2^(cexp z − 1)`. -/
theorem RoundsFinite.abs_sub_le_half {F : FiniteFormat} {tb : TieBreak} {p : ℕ} (hp : F.p = p)
    {x : ℝ} {z : Dyadic} (h : RoundsFinite F.unbounded (.nearest tb) x z) :
    |x - z| ≤ 2 ^ (F.canonicalExp z - 1) := by
  set c := F.canonicalExp (z : ℝ)
  obtain ⟨k, hk⟩ := F.exists_mul_zpow_canonicalExp h.1
  have hkp : |k| < 2 ^ p := by
    by_cases hz0 : (z : ℝ) = 0
    · have : k = 0 := by
        rw [hz0, eq_comm, mul_eq_zero] at hk
        exact_mod_cast hk.resolve_right (zpow_ne_zero _ two_ne_zero)
      rw [this, abs_zero]; positivity
    exact F.abs_lt_of_mul_zpow_canonicalExp hp hz0 hk
  -- Otherwise the value one step from `z` toward `x` is closer.
  by_contra hlt
  push Not at hlt
  have hc := two_zpow_dbl c
  have hcp := zpow_pos (two_pos (α := ℝ)) (c - 1)
  have hstep : ∀ j : ℤ, j = k + 1 ∨ j = k - 1 → |x - z| ≤ |x - (j * 2 ^ c)| := fun j hj => by
    have hmem := ofIntZpow_mem_unbounded F (k := j) (e := c)
      (fun he => F.exp_le_canonicalExp _ he) (fun hp' => by
        rw [hp] at hp'; have := Nat.cast_injective hp'; subst this
        have := abs_lt.mp hkp; rw [_root_.abs_le]; constructor <;> omega)
    have := h.abs_sub_le hmem
    rwa [Dyadic.coe_ofIntZpow] at this
  rcases le_total (z : ℝ) x with hzx | hzx
  · have := hstep (k + 1) (.inl rfl)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - z)] at this hlt
    push_cast at this; rw [add_mul, one_mul, ← hk] at this
    exact absurd this (not_le.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩))
  · have := hstep (k - 1) (.inr rfl)
    rw [abs_of_nonpos (by linarith : x - z ≤ 0)] at this hlt
    push_cast at this; rw [sub_mul, one_mul, ← hk] at this
    exact absurd this (not_le.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩))

/-- **Sterbenz, contrapositive**: if `a + b ∉ F` for `a, b ∈ F`, then `|a| ≤ 2|a + b|`. -/
theorem abs_le_two_mul_of_add_not_mem (F : FiniteFormat) {a b : Dyadic} (ha : a ∈ F.unbounded)
    (hb : b ∈ F.unbounded) (hab : a + b ∉ F.unbounded) :
    |(a : ℝ)| ≤ 2 * |((a + b : Dyadic) : ℝ)| := by
  rw [Dyadic.coe_real_add]
  by_contra hlt
  push Not at hlt
  rcases le_total 0 (a : ℝ) with ha0 | ha0 <;> rcases le_total 0 (b : ℝ) with hb0 | hb0
  · rw [abs_of_nonneg ha0, abs_of_nonneg (by linarith)] at hlt; linarith
  · rw [abs_of_nonneg ha0] at hlt
    have h2 := abs_lt.mp (show |(a : ℝ) + b| < a / 2 by linarith)
    have := sub_mem_of_le_two_mul F ha (F.unbounded.neg_mem hb)
      (by rw [Dyadic.coe_real_neg]; linarith) (by rw [Dyadic.coe_real_neg]; linarith)
    exact hab (by rwa [sub_neg_eq_add] at this)
  · rw [abs_of_nonpos ha0] at hlt
    have h2 := abs_lt.mp (show |(a : ℝ) + b| < -a / 2 by linarith)
    have := sub_mem_of_le_two_mul F hb (F.unbounded.neg_mem ha)
      (by rw [Dyadic.coe_real_neg]; linarith) (by rw [Dyadic.coe_real_neg]; linarith)
    exact hab (by rwa [sub_neg_eq_add, add_comm] at this)
  · rw [abs_of_nonpos ha0, abs_of_nonpos (by linarith)] at hlt; linarith

/-- A faithful rounding `h` of a multiple `v` of the minimum quantum is within `|h|` of `v`. -/
theorem IsFaithfulRound.abs_sub_le_abs {F : FiniteFormat} {p : ℕ} (hp : F.p = p) {e : ℤ}
    (hexp : F.exp = (e : QExp)) {v h : Dyadic} (hh : IsFaithfulRound F.unbounded v h)
    (hq : Dyadic.quantumAtLeast F.exp v) : |(v : ℝ) - h| ≤ |(h : ℝ)| := by
  by_cases hv : v ∈ F.unbounded
  · rw [hh.eq_of_mem hv, sub_self, abs_zero]; exact abs_nonneg _
  have hv0 : (v : ℝ) ≠ 0 := fun h0 => hv (by
    rw [eq_zero_of_coe_real_zero h0]; exact F.unbounded.zero_mem)
  -- `v ∉ F` is normal, so `2^⌊log₂|v|⌋ ∈ F` lies between `0` and `v`: `|v| ≤ 2|h|`, one sign.
  rw [hexp] at hq
  obtain ⟨k, hk⟩ := (Dyadic.quantumAtLeast_coe_real e v).mp hq
  have hcv : e < F.canonicalExp v := by
    by_contra hle
    exact hv (F.mem_unbounded_of_mul_zpow_canonicalExp
      (hk.trans (two_zpow_shift k (not_lt.mp hle))))
  set L := Int.log 2 |(v : ℝ)| with hL_def
  have hp0 := F.p_pos hp
  have hL : e ≤ L := by
    have := canonicalExp_expFinite hp hexp hv0
    rcases le_total (L + 1 - p) e with h1 | h1
    · rw [max_eq_right h1] at this; omega
    · rw [max_eq_left h1] at this; omega
  have hmem := F.zpow_mem_unbounded (j := L) (by rw [hexp]; exact_mod_cast hL)
  have h2L : ((Dyadic.ofIntZpow 1 L : Dyadic) : ℝ) = 2 ^ L := by rw [Dyadic.coe_ofIntZpow]; simp
  have hlo : (2 : ℝ) ^ L ≤ |(v : ℝ)| := by
    have := Int.zpow_log_le_self (b := 2) one_lt_two (abs_pos.mpr hv0)
    rwa [Nat.cast_ofNat] at this
  have hhi : |(v : ℝ)| < 2 ^ (L + 1) := by
    have := Int.lt_zpow_succ_log_self (b := 2) one_lt_two |(v : ℝ)|
    rwa [Nat.cast_ofNat] at this
  have hhL := le_abs_faithful_of_le hmem (by rw [h2L]; positivity) (by rwa [h2L]) hh
  rw [h2L] at hhL
  have h0 : (h : ℝ) ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hhL; linarith [zpow_pos (two_pos (α := ℝ)) L]
  have hs := hh.same_side F.unbounded.zero_mem (by rwa [Dyadic.coe_real_zero])
    (by rwa [Dyadic.coe_real_zero])
  rw [Dyadic.coe_real_zero, sub_zero, sub_zero] at hs
  rw [zpow_add_one₀ two_ne_zero] at hhi
  rcases lt_or_gt_of_ne hv0 with hneg | hpos
  · have : (h : ℝ) < 0 := by nlinarith
    rw [abs_of_neg hneg] at hlo hhi; rw [abs_of_neg this] at hhL ⊢
    rw [abs_le]; constructor <;> linarith
  · have : (0 : ℝ) < h := by nlinarith
    rw [abs_of_pos hpos] at hlo hhi; rw [abs_of_pos this] at hhL ⊢
    rw [abs_le]; constructor <;> linarith

/-- A nearest rounding of `|t| < M + 2^(cexp M − 1)`, for `0 ≤ M ∈ F`, is at most `M` in
magnitude: the value after `M` is `M + 2^cexp M`. -/
theorem RoundsFinite.abs_le_of_lt {F : FiniteFormat} {tb : TieBreak} {e : ℤ}
    (hexp : F.exp = (e : QExp)) {t : ℝ} {r M : Dyadic}
    (h : RoundsFinite F.unbounded (.nearest tb) t r) (hM : M ∈ F.unbounded) (hM0 : 0 ≤ (M : ℝ))
    (ht : |t| < M + 2 ^ (F.canonicalExp M - 1)) : |(r : ℝ)| ≤ M := by
  by_contra hrM
  push Not at hrM
  obtain ⟨g, hg, hgv⟩ : ∃ g : Dyadic, g ∈ F.unbounded ∧ (g : ℝ) = |(r : ℝ)| := by
    rcases le_total 0 (r : ℝ) with h0 | h0
    · exact ⟨r, h.1, (abs_of_nonneg h0).symm⟩
    · exact ⟨-r, F.unbounded.neg_mem h.1, by rw [Dyadic.coe_real_neg, abs_of_nonpos h0]⟩
  have hguard : F.exp = ⊥ → 0 < (M : ℝ) := fun h' =>
    absurd (h'.symm.trans hexp) WithBot.bot_ne_coe
  have hgap := next_min' hM hg hM0 hguard (by rw [hgv]; exact hrM)
  rw [FiniteFormat.format_next_eq F hM0 hguard, Dyadic.coe_real_add, Dyadic.coe_ofIntZpow,
    Int.cast_one, one_mul, hgv] at hgap
  have hc := two_zpow_dbl (F.canonicalExp (M : ℝ))
  have hcp := zpow_pos (two_pos (α := ℝ)) (F.canonicalExp (M : ℝ))
  have hrt := abs_sub_abs_le_abs_sub (r : ℝ) t
  rw [abs_sub_comm] at hrt
  -- `±M` is closer to `t` than `r` is.
  rcases le_total 0 t with h0 | h0
  · have := h.abs_sub_le hM
    rw [abs_of_nonneg h0] at ht hrt
    have : |t - M| < M + 2 ^ F.canonicalExp (M : ℝ) - t := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  · have := h.abs_sub_le (F.unbounded.neg_mem hM)
    rw [abs_of_nonpos h0] at ht hrt
    rw [Dyadic.coe_real_neg] at this
    have : |t - -M| < M + 2 ^ F.canonicalExp (M : ℝ) + t := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

/-- The round-down side of `RoundsFinite.isFaithfulRound_of_near`: if `w ∉ F` rounds to
`d = rndDown w`, then `RN(d + a) ≥ d`. Elements of `F` below `d` are at least `2^m` away; at
exactly `2^m`, both `w` and `d + a` are ties, and both cannot round to an even value. -/
private theorem rndDown_le_of_near {F : FiniteFormat} (hodd : ¬ F.IsUndefined .toOdd) {p : ℕ}
    (hp : F.p = p) {e m : ℤ} (hexp : F.exp = (e : QExp)) (hm : e ≤ m) {w a d r : Dyadic}
    (hw : Dyadic.quantumAtLeast (m : QExp) w) (hwF : w ∉ F.unbounded)
    (ha : |(a : ℝ)| ≤ 2 ^ (m - 1)) (hd : (d : ℝ) = rndDown F w)
    (hs : RoundsFinite F.unbounded (.nearest .toEven) w d)
    (hr : RoundsFinite F.unbounded (.nearest .toEven) ((d : ℝ) + a) r) : (d : ℝ) ≤ r := by
  obtain ⟨hcw, hud, hwd, huw, -⟩ := neighbors_of_not_mem hw hwF
  rw [← hd] at hud hwd
  set cw := F.canonicalExp (w : ℝ)
  have hp0 := F.p_pos hp
  have hw0 : (w : ℝ) ≠ 0 := fun h => hwF (by
    rw [eq_zero_of_coe_real_zero h]; exact F.unbounded.zero_mem)
  have hpow : ∀ {i j : ℤ}, i ≤ j → (2 : ℝ) ^ i ≤ 2 ^ j := zpow_le_zpow_right₀ one_le_two
  have h2m := two_zpow_dbl m
  have hmp := zpow_pos (two_pos (α := ℝ)) (m - 1)
  have hav := _root_.abs_le.mp ha
  -- `w` is normal: `|w| ≥ 2^(cw + p − 1)`.
  have hlog : cw + p - 1 = Int.log 2 |(w : ℝ)| := by
    have := canonicalExp_expFinite hp hexp hw0
    rcases le_total (Int.log 2 |(w : ℝ)| + 1 - p) e with h1 | h1
    · rw [max_eq_right h1] at this; omega
    · rw [max_eq_left h1] at this; omega
  have hwL : (2 : ℝ) ^ (cw + p - 1) ≤ |(w : ℝ)| := by
    have := Int.zpow_log_le_self (b := 2) one_lt_two (abs_pos.mpr hw0)
    rwa [Nat.cast_ofNat, ← hlog] at this
  -- Values of `F` in `[d − 2^m, d)` lie on `2^(cw − 1)`, so are `d − 2^m`, and `m = cw − 1`.
  have hgap : ∀ z : Dyadic, z ∈ F.unbounded → (d : ℝ) - 2 ^ m ≤ z → (z : ℝ) < d →
      (z : ℝ) = d - 2 ^ m ∧ m = cw - 1 := by
    intro z hz hz1 hz2
    have hzL : (2 : ℝ) ^ (cw + p - 2) ≤ |(z : ℝ)| := by
      have h1 := hpow (show cw + p - 2 ≤ cw + p - 1 by omega)
      rcases lt_or_gt_of_ne hw0 with hneg | hpos
      · have := rndDown_le F w
        rw [abs_of_neg hneg] at hwL
        rw [abs_of_neg (by linarith)]; linarith
      · have hdL := zpow_log_le_rndDown F hpos (by
          change cw ≤ Int.log 2 |(w : ℝ)|; omega)
        rw [abs_of_pos hpos] at hlog
        rw [← hlog, ← hd] at hdL
        have h2 := two_zpow_dbl (cw + p - 1)
        rw [show cw + p - 1 - 1 = cw + p - 2 by ring] at h2
        have h3 := hpow (show m ≤ cw + p - 2 by omega)
        rw [abs_of_pos (by linarith)]; linarith
    have hz0 : (z : ℝ) ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hzL; linarith [zpow_pos (two_pos (α := ℝ)) (cw + p - 2)]
    have hcz : cw - 1 ≤ F.canonicalExp z := by
      have h1 := F.log_sub_p_le_canonicalExp hz0 hp
      have h2 := (Int.zpow_le_iff_le_log one_lt_two (abs_pos.mpr hz0)).mp (by exact_mod_cast hzL)
      omega
    obtain ⟨kz, hkz⟩ := exists_mul_zpow_of_le hz hcz
    obtain ⟨kd, hkd⟩ : ∃ j : ℤ, (d : ℝ) = j * 2 ^ (cw - 1) :=
      ⟨_, (hd.trans (by rw [rndDown_eq, Dyadic.coe_ofIntZpow])).trans
        (two_zpow_shift _ (by omega : cw - 1 ≤ cw))⟩
    have hdz : ((kd - kz : ℤ) : ℝ) * 2 ^ (cw - 1) = d - z := by push_cast; rw [hkd, hkz]; ring
    have hn : (0 : ℤ) < kd - kz := by
      exact_mod_cast pos_of_mul_pos_left (hdz ▸ sub_pos.mpr hz2) (zpow_pos two_pos _).le
    have hle : (2 : ℝ) ^ (cw - 1) ≤ d - z :=
      hdz ▸ le_mul_of_one_le_left (zpow_pos two_pos _).le (by exact_mod_cast hn)
    have hmc : m = cw - 1 :=
      le_antisymm (by omega) ((zpow_le_zpow_iff_right₀ (one_lt_two (α := ℝ))).mp (by linarith))
    exact ⟨by rw [hmc] at hz1 ⊢; linarith, hmc⟩
  by_contra hlt
  push Not at hlt
  have h1 := hr.abs_sub_le hs.1
  rw [show (d : ℝ) + a - d = a by ring] at h1
  have h1' := (_root_.abs_le.mp h1)
  obtain ⟨hrd, hmc⟩ := hgap r hr.1 (by linarith) hlt
  -- Both roundings are ties: `a = −2^(m−1)` and `w = d + 2^m`.
  have ha' : (a : ℝ) = -2 ^ (m - 1) := by
    rw [hrd] at h1'; linarith [abs_le.mp h1]
  have hcw2 : (2 : ℝ) ^ cw = 2 * 2 ^ m := by rw [hmc]; exact two_zpow_dbl cw
  have hwd' : (w : ℝ) - d = 2 ^ m := by linarith
  set x := (d : ℝ) + a
  have hdown : RoundsFinite F.unbounded .toNegative x r := ⟨hr.1, by linarith, fun z hz hzx => by
    by_contra hzr; push Not at hzr
    linarith [(hgap z hz (by linarith) (by linarith)).1]⟩
  have hup : RoundsFinite F.unbounded .toPositive x d := ⟨hs.1, by linarith, fun z hz hxz => by
    by_contra hzd; push Not at hzd
    linarith [(hgap z hz (by linarith) hzd).1]⟩
  have halt := isOdd_alternate_of_bracketing hodd hdown hup (by linarith)
  have hevr := hr.2.2.2 ⟨d, hs.1, .inr hup, fun h => by rw [h] at hlt; exact lt_irrefl _ hlt,
    by rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith⟩
  have hevd := hs.2.2.2 ⟨rndUp F w, rndUp_mem F w, (rndUp_spec F w).isFaithfulRound,
    fun h => by have := congrArg (fun q : Dyadic => (q : ℝ)) h; simp only at this; linarith,
    by rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith⟩
  exact hevd.2 (halt.mpr hevr.2)

/-- **Rounding twice near a multiple of `2^m`**: for `w` a multiple of `2^m` (`m ≥ F.exp`) and
`|a| ≤ 2^(m−1)`, the nearest-even rounding of `RN(w) + a` is a faithful rounding of
`w + a`. -/
theorem RoundsFinite.isFaithfulRound_of_near {F : FiniteFormat} (hodd : ¬ F.IsUndefined .toOdd)
    {p : ℕ} (hp : F.p = p) {e m : ℤ} (hexp : F.exp = (e : QExp)) (hm : e ≤ m) {w a s r : Dyadic}
    (hw : Dyadic.quantumAtLeast (m : QExp) w) (ha : |(a : ℝ)| ≤ 2 ^ (m - 1))
    (hs : RoundsFinite F.unbounded (.nearest .toEven) w s)
    (hr : RoundsFinite F.unbounded (.nearest .toEven) ((s : ℝ) + a) r) :
    IsFaithfulRound F.unbounded ((w : ℝ) + a) r := by
  have hrn : ¬ F.IsUndefined (.nearest .toEven) := fun ⟨h1, h2, _⟩ => hodd ⟨h1, h2, .inl rfl⟩
  by_cases hwF : w ∈ F.unbounded
  · obtain rfl : s = w := RoundsFinite.eq_of_mem hwF hs
    exact hr.isFaithfulRound
  obtain ⟨-, -, hwd, huw, hbr⟩ := neighbors_of_not_mem hw hwF
  obtain ⟨hdown, hup⟩ := hbr a ha
  have h2m := two_zpow_dbl m
  have hmp := zpow_pos (two_pos (α := ℝ)) (m - 1)
  have hav := _root_.abs_le.mp ha
  -- `rndDown w ≤ r ≤ rndUp w`; the inner bounds by monotonicity, the outer by
  -- `rndDown_le_of_near` (negated for `s = rndUp w`).
  have hdr : (rndDown F w : ℝ) ≤ r ∧ (r : ℝ) ≤ rndUp F w := by
    rcases hs.isFaithfulRound.eq_or_eq (rndDown_spec F w) (rndUp_spec F w) with rfl | rfl
    · exact ⟨rndDown_le_of_near hodd hp hexp hm hw hwF ha rfl hs hr,
        RoundsFinite.mono hrn (by linarith) hr (RoundsFinite.self _ (rndUp_mem F w))⟩
    · refine ⟨RoundsFinite.mono hrn (by linarith) (RoundsFinite.self _ (rndDown_mem F w)) hr, ?_⟩
      have := rndDown_le_of_near hodd hp hexp hm (w := -w) (a := -a) (d := -rndUp F w) (r := -r)
        (Dyadic.quantumAtLeast_neg hw) (fun h => hwF (by simpa using F.unbounded.neg_mem h))
        (by rwa [Dyadic.coe_real_neg, abs_neg])
        (by rw [Dyadic.coe_real_neg, Dyadic.coe_real_neg, rndDown_neg_real])
        (by rw [Dyadic.coe_real_neg]; exact (RoundsFinite.neg_nearest_toEven _ _ _).mp hs)
        (by
          rw [Dyadic.coe_real_neg, Dyadic.coe_real_neg, ← neg_add]
          exact (RoundsFinite.neg_nearest_toEven _ _ _).mp hr)
      rw [Dyadic.coe_real_neg, Dyadic.coe_real_neg] at this
      linarith
  rcases le_total (r : ℝ) ((w : ℝ) + a) with h | h
  · exact .inl ⟨hr.1, h, fun z hz hzv => by
      have := rndDown_max F _ hz hzv; rw [hdown] at this; linarith⟩
  · exact .inr ⟨hr.1, h, fun z hz hzv => by
      have := rndUp_min F _ hz hzv; rw [hup] at this; linarith⟩

/-- `z/2 ∈ F` for `z ∈ F` above the subnormal step. -/
theorem half_mem {F : FiniteFormat} {e : ℤ} (hexp : F.exp = (e : QExp)) {z : Dyadic}
    (hz : z ∈ F.unbounded) (hc : e < F.canonicalExp z) : z * Dyadic.half ∈ F.unbounded := by
  have hz0 : (z : ℝ) ≠ 0 := fun h => by rw [h, canonicalExp_zero F hexp] at hc; omega
  obtain ⟨k, hk⟩ := F.exists_mul_zpow_canonicalExp hz
  have hmem := ofIntZpow_mem_unbounded F (k := k) (e := F.canonicalExp z - 1)
    (fun {e'} he' => by rw [hexp] at he'; have := WithBot.coe_injective he'; omega)
    (fun hp => (F.abs_lt_of_mul_zpow_canonicalExp hp hz0 hk).le)
  convert hmem using 1
  exact Dyadic.ext_real (by
    rw [Dyadic.coe_ofIntZpow, Dyadic.coe_real_mul, Dyadic.coe_half, zpow_sub_one₀ two_ne_zero]
    linear_combination (1 / 2 : ℝ) * hk)

/-- **Round-to-odd commutes with doubling** above the subnormal range (`p ≥ 2`): doubling
maps `F`'s values there onto `F`'s values, keeping the significand. -/
theorem RoundsFinite.toOdd_two_mul {F : FiniteFormat} {p : ℕ} (hp : F.p = p) (h2p : 2 ≤ p)
    {e : ℤ} (hexp : F.exp = (e : QExp)) {x : ℝ} {r : Dyadic}
    (hr : RoundsFinite F.unbounded .toOdd x r) (hx : (2 : ℝ) ^ (e + p - 1) ≤ |x|) :
    RoundsFinite F.unbounded .toOdd (2 * x) (2 * r) := by
  obtain ⟨hrm, hf, hodd⟩ := hr
  have h2r : ((2 * r : Dyadic) : ℝ) = 2 * r := by rw [Dyadic.coe_real_mul]; rfl
  have hpos := zpow_pos (two_pos (α := ℝ)) (e + p - 1)
  have h2e := two_zpow_dbl (e + p)
  have h2z : ((Dyadic.ofIntZpow 1 (e + p - 1) : Dyadic) : ℝ) = 2 ^ (e + p - 1) := by
    rw [Dyadic.coe_ofIntZpow]; simp
  have hrL : (2 : ℝ) ^ (e + p - 1) ≤ |(r : ℝ)| := by
    have := le_abs_faithful_of_le (F.zpow_mem_unbounded (j := e + p - 1)
      (by rw [hexp]; exact_mod_cast (by omega : e ≤ e + p - 1))) (by rw [h2z]; positivity)
      (by rwa [h2z]) hf
    rwa [h2z] at this
  have hx0 : x ≠ 0 := fun h => by rw [h, abs_zero] at hx; linarith
  have hr0 : (r : ℝ) ≠ 0 := fun h => by rw [h, abs_zero] at hrL; linarith
  have hs := hf.same_side F.unbounded.zero_mem (by rwa [Dyadic.coe_real_zero])
    (by rwa [Dyadic.coe_real_zero])
  rw [Dyadic.coe_real_zero, sub_zero, sub_zero] at hs
  -- A value of `F` between `2r` and `2x` is at least `2^(e + p)`, so halves into `F`.
  have hhalf : ∀ z : Dyadic, z ∈ F.unbounded →
      (2 * (r : ℝ) ≤ z ∧ (z : ℝ) ≤ 2 * x) ∨ (2 * x ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * r) →
      z * Dyadic.half ∈ F.unbounded ∧ ((z * Dyadic.half : Dyadic) : ℝ) = z / 2 := by
    intro z hz hbtw
    refine ⟨half_mem hexp hz ?_, by rw [Dyadic.coe_real_mul, Dyadic.coe_half]; ring⟩
    have hzL : (2 : ℝ) ^ (e + p) ≤ |(z : ℝ)| := by
      rcases lt_or_gt_of_ne hx0 with hneg | hpos'
      · have : (r : ℝ) < 0 := by nlinarith
        rw [abs_of_neg hneg] at hx; rw [abs_of_neg this] at hrL
        rw [abs_of_neg (by rcases hbtw with h | h <;> linarith)]
        rcases hbtw with h | h <;> linarith
      · have : (0 : ℝ) < r := by nlinarith
        rw [abs_of_pos hpos'] at hx; rw [abs_of_pos this] at hrL
        rw [abs_of_pos (by rcases hbtw with h | h <;> linarith)]
        rcases hbtw with h | h <;> linarith
    have hz0 : (z : ℝ) ≠ 0 := fun h => by
      rw [h, abs_zero] at hzL; linarith [zpow_pos (two_pos (α := ℝ)) (e + p)]
    have h1 := F.log_sub_p_le_canonicalExp hz0 hp
    have h2 := (Int.zpow_le_iff_le_log one_lt_two (abs_pos.mpr hz0)).mp (by exact_mod_cast hzL)
    omega
  have hfaith : IsFaithfulRound F.unbounded (2 * x) (2 * r) := by
    rcases hf with ⟨-, hrx, hmax⟩ | ⟨-, hxr, hmin⟩
    · refine .inl ⟨two_mul_mem hrm, by rw [h2r]; linarith, fun z hz hzx => ?_⟩
      by_contra hlt
      push Not at hlt
      rw [h2r] at hlt
      obtain ⟨hzm, hzv⟩ := hhalf z hz (.inl ⟨hlt.le, hzx⟩)
      have := hmax _ hzm (by rw [hzv]; linarith)
      rw [hzv] at this
      linarith
    · refine .inr ⟨two_mul_mem hrm, by rw [h2r]; linarith, fun z hz hxz => ?_⟩
      by_contra hlt
      push Not at hlt
      rw [h2r] at hlt
      obtain ⟨hzm, hzv⟩ := hhalf z hz (.inr ⟨hxz, hlt.le⟩)
      have := hmin _ hzm (by rw [hzv]; linarith)
      rw [hzv] at this
      linarith
  refine ⟨two_mul_mem hrm, hfaith, fun hne => ?_⟩
  -- `2r` keeps `r`'s significand at one exponent higher.
  have hp1 : F.unbounded.p ≠ ((1 : ℕ) : Prec) := by
    rw [FiniteFormat.unbounded_p, hp]; exact fun h => by have := Nat.cast_injective h; omega
  have hodd' := hodd (fun h => hne (by rw [h2r, h]))
  rw [FiniteFormat.isOdd_iff_odd _ hp1, FiniteFormat.unbounded_canonicalExp] at hodd' ⊢
  obtain ⟨c, hc, hco⟩ := hodd'
  have hlog : e + p - 1 ≤ Int.log 2 |(r : ℝ)| :=
    (Int.zpow_le_iff_le_log one_lt_two (abs_pos.mpr hr0)).mp (by exact_mod_cast hrL)
  have hce : F.canonicalExp ((2 * r : Dyadic) : ℝ) = F.canonicalExp (r : ℝ) + 1 := by
    have h2r' : ((2 * r : Dyadic) : ℝ) = r * 2 ^ (1 : ℤ) := by rw [h2r]; ring
    rw [canonicalExp_expFinite hp hexp (by rw [h2r']; positivity),
      canonicalExp_expFinite hp hexp hr0, h2r', log_abs_real_mul_zpow hr0,
      max_eq_left (by omega), max_eq_left (by omega)]
    ring
  exact ⟨c, by rw [hce, zpow_add_one₀ two_ne_zero, h2r]; linear_combination 2 * hc, hco⟩

end Mpfx
