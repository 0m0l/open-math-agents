import OMAStatements.S_mo_458265
import Mathlib

open CategoryTheory ProfiniteGrp OMA.S_mo_458265 in
theorem OMA.solution : type_of% @OMA.S_mo_458265.main := by
  intro G q g hg
  let f : InfiniteCyclic ⟶ GrpCat.of G := GrpCat.ofHom (zpowersHom G g)
  let s : CompletedCyclic ⟶ G := ProfiniteCompletion.lift f
  have hs : ∀ x : Multiplicative ℤ,
      s (ProfiniteCompletion.etaFn InfiniteCyclic x) = zpowersHom G g x := by
    intro x
    have := ConcreteCategory.congr_hom (ProfiniteCompletion.lift_eta f) x
    exact this
  have hsg : s generator = g := by
    exact (hs (Multiplicative.ofAdd (1 : ℤ))).trans (by simp)
  refine ⟨s, ?_, hsg⟩
  apply ProfiniteCompletion.lift_unique
  ext
  change q (s generator) = generator
  rw [hsg, hg]
