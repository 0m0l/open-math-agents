import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H1_R1_H1_R1.H2 := by
  classical
  intro α σ _ M a u d w S ha hw hd hu
  let f := fun q => M.evalFrom q (a :: w)
  let U := Finset.univ.filter (fun q => q ≠ u ∧ f q ∈ S)
  have hsub : S ⊆ U.image f := by
    intro x hx
    obtain ⟨y, hy⟩ := hw.surjective x
    change M.evalFrom y w = x at hy
    have hyd : y ≠ d := by
      rintro rfl
      exact hd (hy.symm ▸ hx)
    obtain ⟨q, hq, heq⟩ := ha.surjOn (show y ∈ ({d} : Set σ)ᶜ from hyd)
    have hqx : f q = x := by
      change M.step q a = y at heq
      unfold f
      rw [DFA.evalFrom_cons, heq]
      exact hy
    exact Finset.mem_image.mpr
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, hqx.symm ▸ hx⟩, hqx⟩
  have hcard : S.card ≤ U.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hmiss : u ∉ U := fun h => (Finset.mem_filter.mp h).2.1 rfl
  refine ⟨insert u U, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hmiss]
    exact Nat.lt_succ_of_le hcard
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · rwa [DFA.evalFrom_cons]
    · exact (Finset.mem_filter.mp hq).2.2
