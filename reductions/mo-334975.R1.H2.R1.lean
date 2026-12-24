import OMAReductions.R_mo_334975_R1

/-!
Split `mo-334975.R1.H2` (`p.1 < 0`) into:
- `H1`: vanishing constant term (`p.2 = 0`), where the two discriminant terms do not cancel.
- `H2`: nonzero constant term (`p.2 ≠ 0`).
-/

namespace OMA.R_mo_334975_R1_H2_R1

open Filter
open OMA.S_mo_334975 (curvesUpTo)

private theorem floor_add_le_floor (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ⌊x⌋₊ + ⌊y⌋₊ ≤ ⌊x + y⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_add]
  exact add_le_add (Nat.floor_le hx) (Nat.floor_le hy)

/-- Negative cubic coefficient with `p.2 = 0`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    (curvesUpTo X ∩ {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = 0}).encard ≤ ⌊ε * X⌋₊

/-- Negative cubic coefficient with `p.2 ≠ 0`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    (curvesUpTo X ∩ {p : ℤ × ℤ | p.1 < 0 ∧ p.2 ≠ 0}).encard ≤ ⌊ε * X⌋₊

theorem main : H1 → H2 → OMA.R_mo_334975_R1.H2 := by
  intro h1 h2 ε hε
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [h1 (ε / 2) hhalf, h2 (ε / 2) hhalf,
    eventually_ge_atTop (0 : ℝ)] with X hz hn hX
  let s := curvesUpTo X ∩ {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = 0}
  let t := curvesUpTo X ∩ {p : ℤ × ℤ | p.1 < 0 ∧ p.2 ≠ 0}
  have hs : curvesUpTo X ∩ {p : ℤ × ℤ | p.1 < 0} = s ∪ t := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union, s, t]
    constructor
    · rintro ⟨hp, h1p⟩
      by_cases h2p : p.2 = 0
      · exact Or.inl ⟨hp, h1p, h2p⟩
      · exact Or.inr ⟨hp, h1p, h2p⟩
    · rintro (⟨hp, h1p, _⟩ | ⟨hp, h1p, _⟩) <;> exact ⟨hp, h1p⟩
  have hfl := floor_add_le_floor (ε / 2 * X) (ε / 2 * X)
    (mul_nonneg hhalf.le hX) (mul_nonneg hhalf.le hX)
  rw [show ε / 2 * X + ε / 2 * X = ε * X by ring] at hfl
  rw [hs]
  calc
    (s ∪ t).encard ≤ s.encard + t.encard := Set.encard_union_le s t
    _ ≤ (⌊ε / 2 * X⌋₊ : ℕ∞) + (⌊ε / 2 * X⌋₊ : ℕ∞) := add_le_add hz hn
    _ ≤ (⌊ε * X⌋₊ : ℕ∞) := by exact_mod_cast hfl

end OMA.R_mo_334975_R1_H2_R1
