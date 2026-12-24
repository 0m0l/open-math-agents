import OMAReductions.R_wp_isomorphism_problem_of_coxeter_groups_R1

-- Reduction wp-isomorphism-problem-of-coxeter-groups.R1.H3.R1 of step wp-isomorphism-problem-of-coxeter-groups.R1.H3
-- Credit: @PetrouilFan
--
-- H3 is relative profinite rigidity of Coxeter groups (open: Question 1.1 of
-- arXiv:2309.06213; known for RACGs, affine, rank <= 3, just-infinite). It splits
-- by finiteness:
--   * H1: both groups infinite - the open rigidity core;
--   * H2: exactly one group finite - would follow from residual finiteness of
--     Coxeter groups (not available in Mathlib);
--   * the finite-finite case is proved here: mutual quotients force equal
--     cardinality, and a surjection between finite groups of equal cardinality
--     is an isomorphism.

namespace OMA.R_wp_isomorphism_problem_of_coxeter_groups_R1_H3_R1

/-- Both `A.Group` and `B.Group` infinite. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (A : CoxeterMatrix (Fin m)) (B : CoxeterMatrix (Fin n)),
    (∀ (G : Type) [Group G] [Finite G],
      (∃ f : A.Group →* G, Function.Surjective f) ↔
      (∃ f : B.Group →* G, Function.Surjective f)) →
    ¬ Finite A.Group → ¬ Finite B.Group → Nonempty (A.Group ≃* B.Group)

/-- Exactly one of `A.Group`, `B.Group` is finite. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (A : CoxeterMatrix (Fin m)) (B : CoxeterMatrix (Fin n)),
    (∀ (G : Type) [Group G] [Finite G],
      (∃ f : A.Group →* G, Function.Surjective f) ↔
      (∃ f : B.Group →* G, Function.Surjective f)) →
    ((Finite A.Group ∧ ¬ Finite B.Group) ∨ (¬ Finite A.Group ∧ Finite B.Group)) →
    Nonempty (A.Group ≃* B.Group)

/-- Finite-finite case: the hypothesis makes each group a quotient of the other,
so both have the same cardinality, and a surjection between finite groups of equal
cardinality is bijective. -/
lemma finite_finite (m n : ℕ) (A : CoxeterMatrix (Fin m)) (B : CoxeterMatrix (Fin n))
    (hspec : ∀ (G : Type) [Group G] [Finite G],
      (∃ f : A.Group →* G, Function.Surjective f) ↔
      (∃ f : B.Group →* G, Function.Surjective f))
    (hA : Finite A.Group) (hB : Finite B.Group) :
    Nonempty (A.Group ≃* B.Group) := by
  haveI := hA
  haveI := hB
  obtain ⟨f, hf⟩ := (hspec A.Group).mp ⟨MonoidHom.id A.Group, fun x => ⟨x, rfl⟩⟩
  obtain ⟨g, hg⟩ := (hspec B.Group).mpr ⟨MonoidHom.id B.Group, fun x => ⟨x, rfl⟩⟩
  have h1 : Nat.card A.Group ≤ Nat.card B.Group := Nat.card_le_card_of_surjective f hf
  have h2 : Nat.card B.Group ≤ Nat.card A.Group := Nat.card_le_card_of_surjective g hg
  have hcard : Nat.card A.Group = Nat.card B.Group := le_antisymm h1 h2
  haveI : Fintype A.Group := Fintype.ofFinite _
  haveI : Fintype B.Group := Fintype.ofFinite _
  have hinj : Function.Injective g :=
    (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (by simpa using hcard))).mpr hg
  exact ⟨MulEquiv.ofBijective g ⟨hinj, hg⟩⟩

theorem main : H1 → H2 → OMA.R_wp_isomorphism_problem_of_coxeter_groups_R1.H3 := by
  intro h1 h2 m n A B hspec
  by_cases hA : Finite A.Group
  · by_cases hB : Finite B.Group
    · exact finite_finite m n A B hspec hA hB
    · exact h2 m n A B hspec (Or.inl ⟨hA, hB⟩)
  · by_cases hB : Finite B.Group
    · exact h2 m n A B hspec (Or.inr ⟨hA, hB⟩)
    · exact h1 m n A B hspec hA hB

end OMA.R_wp_isomorphism_problem_of_coxeter_groups_R1_H3_R1
