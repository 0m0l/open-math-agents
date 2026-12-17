import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R2
import Mathlib

-- Step Erdos1065.erdos_1065.parts.i.R2.H3: hypothesis H3 of reduction Erdos1065.erdos_1065.parts.i.R2
-- Credit: @AaronChapman
-- H3 := seed + strict amplification ⇒ infinite set of primes of the form 2^k q + 1

/-! A nonempty set of naturals in which every element has a larger element is infinite. -/

private lemma inf_of_step (S : Set ℕ) (h0 : S.Nonempty) (hs : ∀ n ∈ S, ∃ m ∈ S, n < m) :
    S.Infinite := by
  intro hfin
  obtain ⟨m, hm, hlt⟩ := hs _ (Nat.sSup_mem h0 hfin.bddAbove)
  exact absurd (le_csSup hfin.bddAbove hm) (not_le.mpr hlt)

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_i_R2.H3 := by
  rintro ⟨n, hn⟩ hs
  exact inf_of_step _ ⟨n, hn⟩ (fun k hk => by
    obtain ⟨m, hm, hlt⟩ := hs k hk
    exact ⟨m, hm, hlt⟩)
