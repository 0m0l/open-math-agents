import OMAStatements.S_arxiv_2504_16663
import Mathlib

namespace OMA.P_arxiv_2504_16663

open OMA.S_arxiv_2504_16663

section
variable {B : Type} [BooleanAlgebra B] {n : ℕ} (a : Fin (n + 1) → B)

def lit (ε : Fin (n + 1) → Bool) (i : Fin (n + 1)) : B :=
  if ε i then a i else (a i)ᶜ

lemma cell_eq (ε : Fin (n + 1) → Bool) : cell a ε = Finset.univ.inf (lit a ε) := rfl

lemma sup_partial (T : Finset (Fin (n + 1))) :
    (Finset.univ : Finset (Fin (n + 1) → Bool)).sup (fun ε => T.inf (lit a ε)) = ⊤ := by
  induction T using Finset.induction with
  | empty =>
    simp only [Finset.inf_empty]
    exact Finset.sup_const Finset.univ_nonempty _
  | insert j T hj ih =>
    apply top_le_iff.1
    rw [← ih]
    apply Finset.sup_le
    intro ε _
    have key : ∀ b : Bool, T.inf (lit a (Function.update ε j b)) = T.inf (lit a ε) := by
      intro b
      apply Finset.inf_congr rfl
      intro i hi
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [lit, Function.update_of_ne hij]
    have h1 : a j ⊓ T.inf (lit a ε) ≤
        (Finset.univ : Finset (Fin (n + 1) → Bool)).sup
          (fun ε => (insert j T).inf (lit a ε)) := by
      refine le_trans ?_ (Finset.le_sup (f := fun ε => (insert j T).inf (lit a ε))
        (Finset.mem_univ (Function.update ε j true)))
      simp only [Finset.inf_insert, key]
      simp [lit]
    have h2 : (a j)ᶜ ⊓ T.inf (lit a ε) ≤
        (Finset.univ : Finset (Fin (n + 1) → Bool)).sup
          (fun ε => (insert j T).inf (lit a ε)) := by
      refine le_trans ?_ (Finset.le_sup (f := fun ε => (insert j T).inf (lit a ε))
        (Finset.mem_univ (Function.update ε j false)))
      simp only [Finset.inf_insert, key]
      simp [lit]
    calc T.inf (lit a ε) = (a j ⊔ (a j)ᶜ) ⊓ T.inf (lit a ε) := by simp
      _ = (a j ⊓ T.inf (lit a ε)) ⊔ ((a j)ᶜ ⊓ T.inf (lit a ε)) := inf_sup_right _ _ _
      _ ≤ _ := sup_le h1 h2

lemma sup_cell_univ :
    (Finset.univ : Finset (Fin (n + 1) → Bool)).sup (cell a) = ⊤ :=
  sup_partial a Finset.univ

lemma cell_le_lit (ε : Fin (n + 1) → Bool) (i : Fin (n + 1)) : cell a ε ≤ lit a ε i :=
  Finset.inf_le (Finset.mem_univ i)

lemma cell_disjoint {ε ε' : Fin (n + 1) → Bool} (h : ε ≠ ε') :
    Disjoint (cell a ε) (cell a ε') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine Disjoint.mono (cell_le_lit a ε i) (cell_le_lit a ε' i) ?_
  unfold lit
  cases h1 : ε i <;> cases h2 : ε' i <;> simp_all [disjoint_compl_left, disjoint_compl_right]

lemma compl_sup_cell (s : Finset (Fin (n + 1) → Bool)) :
    (s.sup (cell a))ᶜ = sᶜ.sup (cell a) := by
  apply IsCompl.compl_eq
  constructor
  · rw [Finset.disjoint_sup_left]
    intro ε hε
    rw [Finset.disjoint_sup_right]
    intro ε' hε'
    apply cell_disjoint
    rintro rfl
    exact (Finset.mem_compl.1 hε') hε
  · rw [codisjoint_iff, ← Finset.sup_union, Finset.union_compl]
    exact sup_cell_univ a

lemma lit_sup (i : Fin (n + 1)) :
    a i = (Finset.univ.filter (fun ε : Fin (n + 1) → Bool => ε i = true)).sup (cell a) := by
  apply le_antisymm
  · calc a i = a i ⊓ (Finset.univ : Finset (Fin (n + 1) → Bool)).sup (cell a) := by
          rw [sup_cell_univ]; simp
      _ = (Finset.univ : Finset (Fin (n + 1) → Bool)).sup (fun ε => a i ⊓ cell a ε) :=
          Finset.sup_inf_distrib_left _ _ _
      _ ≤ _ := by
        apply Finset.sup_le
        intro ε _
        by_cases h : ε i = true
        · exact le_trans inf_le_right
            (Finset.le_sup (f := cell a) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
        · have h' : cell a ε ≤ (a i)ᶜ := by
            have := cell_le_lit a ε i
            simpa [lit, h] using this
          calc a i ⊓ cell a ε ≤ a i ⊓ (a i)ᶜ := inf_le_inf_left _ h'
            _ = ⊥ := inf_compl_self _
            _ ≤ _ := bot_le
  · apply Finset.sup_le
    intro ε hε
    have h := (Finset.mem_filter.1 hε).2
    have := cell_le_lit a ε i
    simpa [lit, h] using this

def S : BooleanSubalgebra B where
  carrier := {x | ∃ s : Finset (Fin (n + 1) → Bool), x = s.sup (cell a)}
  supClosed' := by
    rintro x ⟨s, rfl⟩ y ⟨t, rfl⟩
    exact ⟨s ∪ t, (Finset.sup_union).symm⟩
  infClosed' := by
    rintro x ⟨s, rfl⟩ y ⟨t, rfl⟩
    refine ⟨(sᶜ ∪ tᶜ)ᶜ, ?_⟩
    rw [← compl_sup_cell, Finset.sup_union, ← compl_sup_cell, ← compl_sup_cell]
    simp
  compl_mem' := by
    rintro x ⟨s, rfl⟩
    exact ⟨sᶜ, compl_sup_cell a s⟩
  bot_mem' := ⟨∅, by simp⟩

lemma cell_mem_closure (ε : Fin (n + 1) → Bool) :
    cell a ε ∈ BooleanSubalgebra.closure (Set.range a) := by
  unfold cell
  apply Finset.inf_induction
  · exact BooleanSubalgebra.top_mem
  · intro x hx y hy
    exact BooleanSubalgebra.inf_mem hx hy
  · intro i _
    have hm : a i ∈ BooleanSubalgebra.closure (Set.range a) :=
      BooleanSubalgebra.subset_closure ⟨i, rfl⟩
    split_ifs
    · exact hm
    · exact BooleanSubalgebra.compl_mem hm

end

theorem solution_main : type_of% @OMA.S_arxiv_2504_16663.main := by
  intro B _ n a x
  constructor
  · intro hx
    have hle : BooleanSubalgebra.closure (Set.range a) ≤ S a := by
      rw [BooleanSubalgebra.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, lit_sup a i⟩
    exact hle hx
  · rintro ⟨s, rfl⟩
    apply Finset.sup_induction
    · exact BooleanSubalgebra.bot_mem
    · intro x hx y hy
      exact BooleanSubalgebra.sup_mem hx hy
    · intro ε _
      exact cell_mem_closure a ε

end OMA.P_arxiv_2504_16663

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16663.main :=
  OMA.P_arxiv_2504_16663.solution_main
