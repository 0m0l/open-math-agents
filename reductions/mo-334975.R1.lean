import OMAStatements.S_mo_334975

/- Credit: @bigdegenenergy -/

namespace OMA.R_mo_334975_R1

open Filter
open OMA.S_mo_334975 (curvesUpTo N)

/-- When the cubic coefficient is nonnegative, the two discriminant terms
cannot cancel. Each coefficient is bounded by a power of the cutoff, and the
resulting integer box has sublinear cardinality. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    (curvesUpTo X ∩ {p : ℤ × ℤ | 0 ≤ p.1}).encard ≤ ⌊ε * X⌋₊

/-- The remaining count, in which the cubic term can cancel the square term. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    (curvesUpTo X ∩ {p : ℤ × ℤ | p.1 < 0}).encard ≤ ⌊ε * X⌋₊

private theorem floor_add_le_floor (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ⌊x⌋₊ + ⌊y⌋₊ ≤ ⌊x + y⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_add]
  exact add_le_add (Nat.floor_le hx) (Nat.floor_le hy)

theorem main : H1 → H2 → type_of% @OMA.S_mo_334975.main := by
  intro h₁ h₂ ε hε
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [h₁ (ε / 2) hhalf, h₂ (ε / 2) hhalf,
    eventually_ge_atTop (0 : ℝ)] with X hpos hneg hX
  let s := curvesUpTo X ∩ {p : ℤ × ℤ | 0 ≤ p.1}
  let t := curvesUpTo X ∩ {p : ℤ × ℤ | p.1 < 0}
  have hs : curvesUpTo X = s ∪ t := by
    ext p
    change p ∈ curvesUpTo X ↔
      (p ∈ curvesUpTo X ∧ 0 ≤ p.1) ∨ (p ∈ curvesUpTo X ∧ p.1 < 0)
    constructor
    · intro hp
      rcases le_or_gt (0 : ℤ) p.1 with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hz : 0 ≤ ε / 2 * X := mul_nonneg hhalf.le hX
  have hfloor := floor_add_le_floor (ε / 2 * X) (ε / 2 * X) hz hz
  rw [show ε / 2 * X + ε / 2 * X = ε * X by ring] at hfloor
  change (curvesUpTo X).encard ≤ _
  rw [hs]
  calc
    (s ∪ t).encard ≤ s.encard + t.encard := Set.encard_union_le s t
    _ ≤ (⌊ε / 2 * X⌋₊ : ℕ∞) + (⌊ε / 2 * X⌋₊ : ℕ∞) := add_le_add hpos hneg
    _ ≤ (⌊ε * X⌋₊ : ℕ∞) := by exact_mod_cast hfloor

end OMA.R_mo_334975_R1
