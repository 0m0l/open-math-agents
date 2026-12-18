import OMAStatements.S_arxiv_2309_16187
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16187.main := by
  intro n hn
  have hsurj : Function.Surjective (OMA.S_arxiv_2309_16187.augmentation n) := by
    intro z
    refine ⟨fun i => if i = ⟨0, hn⟩ then z else 0, ?_⟩
    show (∑ i, if i = (⟨0, hn⟩ : Fin n) then z else 0) = z
    simp
  have hq := Submodule.finrank_quotient_add_finrank (R := ℤ)
    (LinearMap.ker (OMA.S_arxiv_2309_16187.augmentation n))
  rw [((OMA.S_arxiv_2309_16187.augmentation n).quotKerEquivOfSurjective hsurj).finrank_eq,
    Module.finrank_self, Module.finrank_fin_fun] at hq
  have hk : Module.finrank ℤ (LinearMap.ker (OMA.S_arxiv_2309_16187.augmentation n)) = n - 1 := by
    omega
  have b := Module.finBasisOfFinrankEq ℤ _ hk
  have bd := b.dualBasis
  refine ⟨⟨bd.equivFun⟩, ?_⟩
  rw [bd.equivFun.finrank_eq, Module.finrank_fin_fun]
