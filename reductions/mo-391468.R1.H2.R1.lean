import OMAReductions.R_mo_391468_R1

namespace OMA.R_mo_391468_R1_H2_R1

open OMA.S_mo_391468 (Indivisible)

/-- Finite vertex set case (`Finite X`). -/
def H1 : Prop :=
  ∀ (X K : Type), Finite X → Nonempty X → Nonempty K → ∀ (𝒜 : Set (Set X)),
    ⋃₀ 𝒜 = Set.univ → (∀ A ∈ 𝒜, A.Nontrivial) →
    ¬ Transitive (fun x y : X => ∃ A ∈ 𝒜, x ∈ A ∧ y ∈ A) →
    (∀ 𝒮 : Set (Set X), (∀ S ∈ 𝒮, S.Nonempty ∧ Indivisible 𝒜 S) → 𝒮.PairwiseDisjoint id →
      (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T → ∃ A ∈ 𝒜, (A ∩ S).Nonempty ∧ (A ∩ T).Nonempty) →
      Cardinal.mk 𝒮 < Cardinal.mk K) →
    ∃ d : X → K, ∀ A ∈ 𝒜, ∃ x ∈ A, ∃ y ∈ A, d x ≠ d y

/-- Infinite vertex set case (`Infinite X`). -/
def H2 : Prop :=
  ∀ (X K : Type), Infinite X → Nonempty X → Nonempty K → ∀ (𝒜 : Set (Set X)),
    ⋃₀ 𝒜 = Set.univ → (∀ A ∈ 𝒜, A.Nontrivial) →
    ¬ Transitive (fun x y : X => ∃ A ∈ 𝒜, x ∈ A ∧ y ∈ A) →
    (∀ 𝒮 : Set (Set X), (∀ S ∈ 𝒮, S.Nonempty ∧ Indivisible 𝒜 S) → 𝒮.PairwiseDisjoint id →
      (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T → ∃ A ∈ 𝒜, (A ∩ S).Nonempty ∧ (A ∩ T).Nonempty) →
      Cardinal.mk 𝒮 < Cardinal.mk K) →
    ∃ d : X → K, ∀ A ∈ 𝒜, ∃ x ∈ A, ∃ y ∈ A, d x ≠ d y

theorem main : H1 → H2 → OMA.R_mo_391468_R1.H2 := by
  intro h1 h2 X K hX hK 𝒜 hcov hnt htrans hbd
  rcases finite_or_infinite X with hfin | hinf
  · exact h1 X K hfin hX hK 𝒜 hcov hnt htrans hbd
  · exact h2 X K hinf hX hK 𝒜 hcov hnt htrans hbd

end OMA.R_mo_391468_R1_H2_R1
