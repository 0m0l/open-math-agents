import OMAStatements.S_mo_183054
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_183054.main := by
  refine ⟨?_, ?_⟩
  · intro A B C D _ _ _ _ _ _ _ _ i p
    refine ⟨?_, ?_⟩
    · intro hi hp u v huv
      obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective i (LinearMap.range_eq_top.2 hi)
      have h1 : (u.comp s).comp i = u := by
        apply LinearMap.ext
        intro a
        apply hp
        show p (u (s (i a))) = p (u a)
        calc p (u (s (i a))) = v (i (s (i a))) := LinearMap.congr_fun huv _
          _ = v (i a) := by rw [show i (s (i a)) = i a from LinearMap.congr_fun hs (i a)]
          _ = p (u a) := (LinearMap.congr_fun huv a).symm
      refine ⟨u.comp s, h1, ?_, fun _ e he1 _ => ?_⟩
      · apply LinearMap.ext
        intro b
        show p (u (s b)) = v b
        rw [show p (u (s b)) = v (i (s b)) from LinearMap.congr_fun huv _]
        rw [show i (s b) = b from LinearMap.congr_fun hs b]
      · apply LinearMap.ext
        intro b
        obtain ⟨a, rfl⟩ := hi b
        have q1 := LinearMap.congr_fun he1 a
        have q2 := LinearMap.congr_fun h1 a
        simp only [LinearMap.comp_apply] at q1 q2 ⊢
        rw [q1, q2]
    · intro hi hp u v huv
      obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.2 hi)
      obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective p (LinearMap.range_eq_top.2 hp)
      refine ⟨u.comp r + s.comp (v - p.comp (u.comp r)), ?_, ?_, fun h => absurd h (by decide)⟩
      · apply LinearMap.ext
        intro a
        have e1 : r (i a) = a := LinearMap.congr_fun hr a
        have e2 : p (u a) = v (i a) := LinearMap.congr_fun huv a
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, e1, e2,
          sub_self, map_zero, add_zero]
      · apply LinearMap.ext
        intro b
        have e3 : ∀ x, p (s x) = x := fun x => LinearMap.congr_fun hs x
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_add, e3]
        abel
  · intro H
    obtain ⟨d, -, -, hu⟩ := H 0 0 (by simp)
    have hz : LinearMap.id.comp (⊥ : Submodule ℚ ℚ).subtype = 0 := by
      apply LinearMap.ext
      intro x
      simpa using (Submodule.mem_bot ℚ).1 x.2
    have e1 := hu rfl LinearMap.id hz (by simp)
    have e2 := hu rfl 0 (by simp) (by simp)
    have := LinearMap.congr_fun (e1.trans e2.symm) 1
    simp at this
