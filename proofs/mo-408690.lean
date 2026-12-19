import OMAStatements.S_mo_408690
import Mathlib

open CategoryTheory Limits HomotopicalAlgebra SSet.modelCategoryQuillen in
open scoped Simplicial MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_408690.main := by
  intro n m k K _ f
  have h := (SSet.anodyneExtensions.horn_ι (n := m + 1) k).whiskerLeft Δ[n]
  have : HasLiftingProperty (Δ[n] ◁ Λ[m + 1, k].ι) (terminal.from K) :=
    h _ (mem_fibrations (terminal.from K))
  have sq : CommSq f (Δ[n] ◁ Λ[m + 1, k].ι) (terminal.from K) (terminal.from _) := ⟨by simp⟩
  exact ⟨sq.lift, sq.fac_left⟩
