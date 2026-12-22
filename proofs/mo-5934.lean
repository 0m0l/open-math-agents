import OMAStatements.S_mo_5934
import Mathlib
open OMA.S_mo_5934 in
theorem OMA.solution : type_of% @OMA.S_mo_5934.main := by
  intro n S F
  have G : ∀ (S : Set (LinAut n)) (F : Set (Form n)), S ⊆ (stab F : Set (LinAut n)) ↔ F ⊆ invForms S := by
    intro S F
    constructor
    · intro h f hf g hg; exact h hg f hf
    · intro h g hg f hf; exact h hf g hg
  have A : ∀ (H : Subgroup (LinAut n)) (F : Set (Form n)), H ≤ stab F ↔ F ⊆ invForms (H : Set (LinAut n)) :=
    fun H F => G H F
  refine ⟨G S F, ?_, ?_, ?_⟩
  · ext f
    constructor
    · intro h g hg; exact h g (Subgroup.subset_closure hg)
    · intro h g hg
      have : Subgroup.closure S ≤ stab {f} := Subgroup.closure_le _ |>.2 (fun x hx f' hf' => by
        rw [Set.mem_singleton_iff] at hf'; subst hf'; exact h x hx)
      exact this hg f rfl
  · refine ⟨?_, ?_⟩
    · show invForms ((stab (invForms S) : Subgroup _) : Set (LinAut n)) = invForms S
      apply Set.Subset.antisymm
      · intro f hf g hg; exact hf g ((G S _).2 le_rfl hg)
      · intro f hf g hg; exact hg f hf
    · intro H hH
      have := (A H (invForms H)).2 le_rfl
      rw [hH] at this
      exact this
  · refine ⟨?_, ?_⟩
    · show stab (invForms (stab F : Set (LinAut n))) = stab F
      apply le_antisymm
      · intro g hg f hf; exact hg f ((G _ F).1 le_rfl hf)
      · exact (A _ _).2 le_rfl
    · intro E hE
      have := (G (stab E : Set (LinAut n)) E).1 le_rfl
      have h2 : (stab E : Set (LinAut n)) = stab F := by rw [hE]
      rw [h2] at this
      exact this
