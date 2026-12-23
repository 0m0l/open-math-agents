import OMAReductions.R_wp_zeeman_conjecture_R1

namespace OMA.R_wp_zeeman_conjecture_R1_H2_R1

open OMA.S_wp_zeeman_conjecture

/-- Small non-collapsible contractible `2`-complexes (`4 ≤ n ≤ 14` vertices, including minimal
triangulations of the dunce hat) have collapsible prisms. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Complex n), 4 ≤ n → n ≤ 14 →
    (∀ s ∈ K.faces, s.card ≤ 3) → (∃ s ∈ K.faces, s.card = 3) →
    ContractibleSpace ↥(realization K) →
    (¬ ∃ (P₀ : Complex n) (v₀ : Fin n),
      Relation.ReflTransGen ElementaryCollapse K P₀ ∧ P₀.faces = {{v₀}}) →
    ∃ (m : ℕ) (L P : Complex m) (e : ↥(realization L) ≃ₜ ↥(prism K)) (v : Fin m),
      PiecewiseAffine (realization L) (fun x => (e x).val) ∧
      PiecewiseAffine (prism K) (fun y => (e.symm y).val) ∧
      Relation.ReflTransGen ElementaryCollapse L P ∧ P.faces = {{v}}

/-- Large non-collapsible contractible `2`-complexes (`15 ≤ n` vertices) have collapsible prisms. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Complex n), 15 ≤ n →
    (∀ s ∈ K.faces, s.card ≤ 3) → (∃ s ∈ K.faces, s.card = 3) →
    ContractibleSpace ↥(realization K) →
    (¬ ∃ (P₀ : Complex n) (v₀ : Fin n),
      Relation.ReflTransGen ElementaryCollapse K P₀ ∧ P₀.faces = {{v₀}}) →
    ∃ (m : ℕ) (L P : Complex m) (e : ↥(realization L) ≃ₜ ↥(prism K)) (v : Fin m),
      PiecewiseAffine (realization L) (fun x => (e x).val) ∧
      PiecewiseAffine (prism K) (fun y => (e.symm y).val) ∧
      Relation.ReflTransGen ElementaryCollapse L P ∧ P.faces = {{v}}

theorem main : H1 → H2 → OMA.R_wp_zeeman_conjecture_R1.H2 := by
  intro hSmall hLarge n K hn4 hle3 hex3 hcontr hnocoll
  by_cases h14 : n ≤ 14
  · exact hSmall n K hn4 h14 hle3 hex3 hcontr hnocoll
  · exact hLarge n K (by omega) hle3 hex3 hcontr hnocoll

end OMA.R_wp_zeeman_conjecture_R1_H2_R1
