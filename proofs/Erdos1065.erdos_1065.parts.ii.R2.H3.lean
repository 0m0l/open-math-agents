import OMAReductions.R_Erdos1065_erdos_1065_parts_ii_R2
import Mathlib

/-! A nonempty set of naturals in which every element has a larger element is infinite. -/

namespace Erdos1065Step

lemma inf_of_step (S : Set ℕ) (h0 : S.Nonempty) (hs : ∀ n ∈ S, ∃ m ∈ S, n < m) :
    S.Infinite := by
  intro hfin
  obtain ⟨m, hm, hlt⟩ := hs _ (Nat.sSup_mem h0 hfin.bddAbove)
  exact absurd (le_csSup hfin.bddAbove hm) (not_le.mpr hlt)

end Erdos1065Step

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_ii_R2.H3 := by
  rintro ⟨p, hp⟩ hs
  exact Erdos1065Step.inf_of_step _ ⟨p, hp⟩ (fun k hk => by
    obtain ⟨m, h1, h2⟩ := hs k hk
    exact ⟨m, h1, h2⟩)
