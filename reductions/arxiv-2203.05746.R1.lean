-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2203_05746

namespace OMA.R_arxiv_2203_05746_R1

private lemma asdimLe_zero_rank (M : CoxeterMatrix (Fin 0)) :
    OMA.S_arxiv_2203_05746.AsdimLe M (OMA.S_arxiv_2203_05746.definingGraph M).cliqueNum := by
  intro R
  refine ⟨0, {Set.univ}, ?_, ?_, ?_⟩
  · intro x
    exact ⟨Set.univ, Set.mem_singleton Set.univ, Set.mem_univ x⟩
  · intro U _ x _ y _
    have htriv : ∀ z : OMA.S_arxiv_2203_05746.ArtinGroup M, z = 1 := fun z =>
      Subgroup.mem_bot.mp
        (PresentedGroup.generated_by (OMA.S_arxiv_2203_05746.artinRelations M) ⊥
          (fun j => Fin.elim0 j) z)
    refine ⟨[], Nat.le_refl 0, ?_⟩
    rw [htriv x, htriv y]
    simp
  · intro x
    have hsub :
        {U | U ∈ ({Set.univ} : Set (Set (OMA.S_arxiv_2203_05746.ArtinGroup M))) ∧
          ∃ y ∈ U, OMA.S_arxiv_2203_05746.Within M R x y} ⊆ {Set.univ} :=
      fun _ hU => hU.1
    calc
      {U | U ∈ ({Set.univ} : Set (Set (OMA.S_arxiv_2203_05746.ArtinGroup M))) ∧
          ∃ y ∈ U, OMA.S_arxiv_2203_05746.Within M R x y}.encard
        ≤ ({Set.univ} : Set (Set (OMA.S_arxiv_2203_05746.ArtinGroup M))).encard :=
          Set.encard_le_encard hsub
      _ = 1 := Set.encard_singleton Set.univ
      _ ≤ ((OMA.S_arxiv_2203_05746.definingGraph M).cliqueNum : ENat) + 1 := by simp

/-- Resolved infinite families of Tselekidis Conjecture 1.1:
all free Artin groups (zero off-diagonal entries) and all free abelian
Artin groups (all off-diagonal entries equal to 2), across all ranks `n ≥ 1`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : CoxeterMatrix (Fin n)),
    1 ≤ n →
    ((∀ i j : Fin n, i ≠ j → M i j = 0) ∨ (∀ i j : Fin n, i ≠ j → M i j = 2)) →
    OMA.S_arxiv_2203_05746.AsdimLe M (OMA.S_arxiv_2203_05746.definingGraph M).cliqueNum

/-- Remaining open core of Tselekidis Conjecture 1.1:
Artin groups of rank `n ≥ 2` with at least one finite off-diagonal label
and at least one off-diagonal label different from 2. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : CoxeterMatrix (Fin n)),
    2 ≤ n →
    (∃ i j : Fin n, i ≠ j ∧ M i j ≠ 0) →
    (∃ i j : Fin n, i ≠ j ∧ M i j ≠ 2) →
    OMA.S_arxiv_2203_05746.AsdimLe M (OMA.S_arxiv_2203_05746.definingGraph M).cliqueNum

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2203_05746.main := by
  intro h1 h2 n M
  match n with
  | 0 => exact asdimLe_zero_rank M
  | 1 =>
    refine h1 1 M (Nat.le_refl 1) (Or.inl ?_)
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  | n + 2 =>
    by_cases h0 : ∀ i j : Fin (n + 2), i ≠ j → M i j = 0
    · exact h1 (n + 2) M (by omega) (Or.inl h0)
    · by_cases h2c : ∀ i j : Fin (n + 2), i ≠ j → M i j = 2
      · exact h1 (n + 2) M (by omega) (Or.inr h2c)
      · push Not at h0 h2c
        exact h2 (n + 2) M (by omega) h0 h2c

end OMA.R_arxiv_2203_05746_R1
