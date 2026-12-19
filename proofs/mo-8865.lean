import OMAStatements.S_mo_8865
-- Idea: the pi-extension property closes by simp with LinearMap.pi_comp; the base case
-- and the case g (t x) = 0 both end with r = 1 by simp, using the commuting square.
open OMA.S_mo_8865
theorem OMA.solution : type_of% @OMA.S_mo_8865.main := by
  intro R _ I E M N _ _ _ _ _ _ j p f g H e _ _ G F C K t T D L
  refine ⟨H _ _ g (fun X Y _ _ _ _ a b h => ?_) G, F, fun n hn => ?_⟩
  · choose c hc using fun k => e X Y a ((LinearMap.proj k).comp b) h
    exact ⟨LinearMap.pi c, by simp [LinearMap.pi_comp, hc]⟩
  obtain ⟨x, rfl⟩ := G n
  obtain ⟨k, Q⟩ := L x
  induction k generalizing x with
  | zero =>
    simp at Q
    obtain ⟨a, rfl⟩ := Q
    exact ⟨1, by simpa, by simp [C]⟩
  | succ k V =>
    rw [pow_succ, mul_smul] at Q
    by_cases h : g (t • x) = 0
    · obtain ⟨a, Y, W⟩ := K _ h
      obtain ⟨b, rfl⟩ := D a Y
      obtain rfl : prodMap j I b = x := funext fun i => T (by simpa using congrFun W i)
      exact ⟨1, by simpa, by simp [C]⟩
    · obtain ⟨r, P, Z⟩ := V (t • x) h Q
      rw [map_smul, smul_smul] at P Z
      exact ⟨r * t, P, Z⟩
