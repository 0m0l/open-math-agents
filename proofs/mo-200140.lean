import OMAStatements.S_mo_200140
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_200140.main := by
  refine ⟨?_, ?_⟩
  · intro A K _ _ _ _ _ _ B hB hint
    apply hB
    rw [eq_bot_iff]
    intro b hb
    have h1 : IsIntegral A (b : K) := by
      have := (hint.isIntegral (⟨b, hb⟩ : B))
      exact this.map B.val
    obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := K)).mp h1
    rw [Algebra.mem_bot]
    exact ⟨a, ha⟩
  · intro A B _ _ _ P hP hmap hff
    have := (Module.FaithfullyFlat.iff_flat_and_proper_ideal A B).mp hff
    apply this.2 P hP
    rw [Ideal.smul_top_eq_map, hmap]
    rfl
