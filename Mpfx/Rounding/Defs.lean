import Mpfx.Format.Parity

/-!
# Rounding spec (relational layer)

Defines:

* `RoundingMode`, `TieBreak`, `RoundResult` — the modes and the result
  (`.value v` or `.undefined`).
* `FiniteFormat.IsUndefined` — when `.undefined` fires.
* `SpecialMap`, `OverflowMap` — where special inputs and overflow go.
* `IsFaithfulRound` — the round-down or the round-up.
* `RoundsFinite`, `RoundsInBound`, `Overflows` — the numeric spec.
* `Rounds F S O rm : WithSpecial ℝ → RoundResult → Prop` — the
  specification relation, all seven modes.

The companion file **`Mpfx/Rounding/Op.lean`** adds the noncomputable
function `rnd` and the bridge `rnd_iff_rounds`.
-/

namespace Mpfx

/-- Tie-breaking for the nearest-rounding modes. -/
inductive TieBreak where
  /-- Ties to the value with even significand (IEEE `roundTiesToEven`). -/
  | toEven : TieBreak
  /-- Ties to the value with larger magnitude (IEEE `roundTiesToAway`). -/
  | awayZero : TieBreak
deriving DecidableEq, Repr

/-- IEEE-754 + paper-extended rounding modes.

* `toNegative` (RTN) — round toward `-∞`.
* `toPositive` (RTP) — round toward `+∞`.
* `toZero` (RTZ) — round toward `0`.
* `awayZero` (RAZ) — round away from `0`.
* `toOdd` (RTO; not IEEE) — round to the neighbour with odd significand.
* `nearest tb` — round to nearest; ties broken by `tb`. -/
inductive RoundingMode where
  | toNegative : RoundingMode
  | toPositive : RoundingMode
  | toZero : RoundingMode
  | awayZero : RoundingMode
  | toOdd : RoundingMode
  | nearest : TieBreak → RoundingMode
deriving DecidableEq, Repr

/-- The result of rounding in a `Format` with some `RoundingMode`.

* `.value v` — the rounded value, numeric or special.
* `.undefined` — the parity modes at `(p = 1, exp = ⊥)`, left undefined by
  convention (`FiniteFormat.IsUndefined`). -/
inductive RoundResult where
  | value (v : WithSpecial Dyadic) : RoundResult
  | undefined : RoundResult

/-- The parity modes `.toOdd` and `.nearest .toEven` at precision `1` with no
minimum quantum, which `rnd` leaves undefined by convention. `IsOdd` still
counts exponents from `0` there, but alternation and uniqueness are proved only
away from `(1, ⊥)`. The `(⊤, ⊥)` case is excluded by `FiniteFormat`. -/
def FiniteFormat.IsUndefined (F : FiniteFormat) (rm : RoundingMode) : Prop :=
  F.p = (1 : ℕ) ∧ F.exp = ⊥ ∧
    (rm = .toOdd ∨ rm = .nearest .toEven)

/-- `IsUndefined` depends only on `(F.p, F.exp)`, both preserved by
`F.unbounded`. -/
@[simp] theorem FiniteFormat.unbounded_isUndefined (F : FiniteFormat)
    (rm : RoundingMode) :
    F.unbounded.IsUndefined rm = F.IsUndefined rm := rfl

/-- Round-to-odd is defined exactly when round-to-nearest-even is. -/
theorem not_isUndefined_nearest {F : FiniteFormat} (h : ¬ F.IsUndefined .toOdd) :
    ¬ F.IsUndefined (.nearest .toEven) :=
  fun ⟨h1, h2, _⟩ => h ⟨h1, h2, .inl rfl⟩

/-! ### Special-value and overflow maps -/

/-- Where special inputs go. -/
structure SpecialMap (F : Format) where
  map : Special → WithSpecial Dyadic
  mem : ∀ s, map s ∈ F.values

/-- Where overflow goes, keyed by `negative`. -/
structure OverflowMap (F : Format) where
  map : Bool → WithSpecial Dyadic
  mem : ∀ negative, map negative ∈ F.values


/-! ### The specification relation `Rounds`

`Rounds F S O rm v r : Prop` asserts that `r : RoundResult` is *the* answer
that mode `rm` gives for input `v` in format `F`:

* a special input `s` gives `.value (S.map s)`;
* a real input gives `.undefined` iff `F.IsUndefined rm`; otherwise its
  unbounded rounding `y`, as `.value (.finite y)` if `y` fits the bound
  `F.b`, else `.value (O.map (y < 0))` (overflow).

The mode-specific rounding spec `RoundsFinite` is evaluated against
`F.unbounded` (i.e., `F` with `b := ⊤`); the bound is checked separately on
its result, so overflow happens iff the unbounded rounding is out of range. -/

/-- A *faithful* rounding of `x`: `y ∈ F` is either the largest F-element
≤ `x` (RTN) or the smallest F-element ≥ `x` (RTP). All of RTO, RNE, RNA
require their result to be faithful. -/
def IsFaithfulRound (F : FiniteFormat) (x : ℝ) (y : Dyadic) : Prop :=
  (y ∈ F ∧ (y : ℝ) ≤ x ∧ ∀ z : Dyadic, z ∈ F → (z : ℝ) ≤ x → (z : ℝ) ≤ (y : ℝ)) ∨
  (y ∈ F ∧ x ≤ (y : ℝ) ∧ ∀ z : Dyadic, z ∈ F → x ≤ (z : ℝ) → (y : ℝ) ≤ (z : ℝ))

/-- The mode-specific rounding spec: `y ∈ F` is the mode-`rm` rounding of `x`
(no bound check beyond membership). `Rounds` applies it to `F.unbounded`. -/
def RoundsFinite (F : FiniteFormat) (rm : RoundingMode) (x : ℝ) (y : Dyadic) :
    Prop :=
  y ∈ F ∧
  match rm with
  | .toNegative =>
      (y : ℝ) ≤ x ∧
      ∀ z : Dyadic, z ∈ F → (z : ℝ) ≤ x → (z : ℝ) ≤ (y : ℝ)
  | .toPositive =>
      x ≤ (y : ℝ) ∧
      ∀ z : Dyadic, z ∈ F → x ≤ (z : ℝ) → (y : ℝ) ≤ (z : ℝ)
  | .toZero =>
      |(y : ℝ)| ≤ |x| ∧ (y : ℝ) * x ≥ 0 ∧
      ∀ z : Dyadic, z ∈ F → |(z : ℝ)| ≤ |x| → (z : ℝ) * x ≥ 0 →
        |(z : ℝ)| ≤ |(y : ℝ)|
  | .awayZero =>
      |x| ≤ |(y : ℝ)| ∧ (y : ℝ) * x ≥ 0 ∧
      ∀ z : Dyadic, z ∈ F → |x| ≤ |(z : ℝ)| → (z : ℝ) * x ≥ 0 →
        |(y : ℝ)| ≤ |(z : ℝ)|
  | .toOdd =>
      IsFaithfulRound F x y ∧
      (x ≠ (y : ℝ) → F.IsOdd y)
  | .nearest .toEven =>
      IsFaithfulRound F x y ∧
      (∀ z : Dyadic, z ∈ F → IsFaithfulRound F x z →
        |x - (y : ℝ)| ≤ |x - (z : ℝ)|) ∧
      ((∃ z : Dyadic, z ∈ F ∧ IsFaithfulRound F x z ∧
          z ≠ y ∧ |x - (y : ℝ)| = |x - (z : ℝ)|) → F.IsEven y)
  | .nearest .awayZero =>
      IsFaithfulRound F x y ∧
      (∀ z : Dyadic, z ∈ F → IsFaithfulRound F x z →
        |x - (y : ℝ)| ≤ |x - (z : ℝ)|) ∧
      (∀ z : Dyadic, z ∈ F → IsFaithfulRound F x z →
          z ≠ y → |x - (y : ℝ)| = |x - (z : ℝ)| → |(z : ℝ)| ≤ |(y : ℝ)|)

/-- The unbounded rounding of `x` is `y`, and `y` is within `F`'s bound. -/
def RoundsInBound (F : FiniteFormat) (rm : RoundingMode) (x : ℝ) (y : Dyadic) : Prop :=
  RoundsFinite F.unbounded rm x y ∧ Format.boundOK F.b y

/-- The unbounded rounding of `x` leaves `F`'s bound. -/
def Overflows (F : FiniteFormat) (rm : RoundingMode) (x : ℝ) : Prop :=
  ∃ y, RoundsFinite F.unbounded rm x y ∧ ¬ Format.boundOK F.b y

/-- The rounding-specification relation. The mode-spec is against
`F.unbounded`; the bound `F.b` is checked separately on its result. -/
def Rounds (F : FiniteFormat) (S : SpecialMap F.toFormat) (O : OverflowMap F.toFormat)
    (rm : RoundingMode) : WithSpecial ℝ → RoundResult → Prop
  | .special s, r => r = .value (S.map s)
  | .finite _, .undefined => F.IsUndefined rm
  | .finite x, .value v =>
      ¬ F.IsUndefined rm ∧ ∃ y, RoundsFinite F.unbounded rm x y ∧
        ((Format.boundOK F.b y ∧ v = .finite y) ∨
         (¬ Format.boundOK F.b y ∧ v = O.map (decide ((y : ℚ) < 0))))

/-! ### Modes that are always defined -/

theorem not_isUndefined_toZero (F : FiniteFormat) :
    ¬ F.IsUndefined .toZero := by
  rintro ⟨-, -, h | h⟩ <;> simp at h

theorem not_isUndefined_awayZero (F : FiniteFormat) :
    ¬ F.IsUndefined .awayZero := by
  rintro ⟨-, -, h | h⟩ <;> simp at h

/-- Directed modes are never undefined. -/
theorem not_isUndefined_toNegative (F : FiniteFormat) :
    ¬ F.IsUndefined .toNegative := by
  rintro ⟨-, -, h | h⟩ <;> simp at h

theorem not_isUndefined_toPositive (F : FiniteFormat) :
    ¬ F.IsUndefined .toPositive := by
  rintro ⟨-, -, h | h⟩ <;> simp at h

/-- A parity format is never undefined: its invariant rules out `(1, ⊥)`. -/
theorem ParityFormat.not_isUndefined (F : ParityFormat) (rm : RoundingMode) :
    ¬ F.IsUndefined rm :=
  fun ⟨hp, he, _⟩ => F.parity.elim (· hp) (· he)

/-- `2 ≤ F.p` rules out `IsUndefined` (which requires `p = 1`). -/
theorem not_isUndefined_of_two_le_p {F : FiniteFormat} {rm : RoundingMode}
    (hp : ((2 : ℕ) : Prec) ≤ F.p) : ¬ F.IsUndefined rm := by
  rintro ⟨h1, -, -⟩
  rw [h1] at hp
  simp at hp

end Mpfx
