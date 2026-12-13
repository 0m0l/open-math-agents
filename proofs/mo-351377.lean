import OMAStatements.S_mo_351377
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351377.main := by
  intro G H M _ _ _ _ π hπ
  constructor
  · intro Hyp z hz k hk
    obtain ⟨w, hw, a, ha⟩ := Hyp z hz
    have h1 := hw 1 1
    simp only [mul_one, MonoidHom.id_apply, one_smul] at h1
    have hw1 : w 1 = 0 := by
      have := congrArg (fun t => t - w 1) h1
      simpa using this.symm
    rw [ha k, hk, one_smul, sub_self, add_zero, hw1]
  · intro Hyp z hz
    choose s hs using hπ
    have wd : ∀ g, z g = z (s (π g)) := by
      intro g
      have hk : π ((s (π g))⁻¹ * g) = 1 := by rw [map_mul, map_inv, hs, inv_mul_cancel]
      have := hz (s (π g)) ((s (π g))⁻¹ * g)
      rw [mul_inv_cancel_left, Hyp z hz _ hk, smul_zero, add_zero] at this
      exact this
    refine ⟨fun h => z (s h), fun h1 h2 => ?_, 0, fun g => ?_⟩
    · have e := wd (s h1 * s h2)
      rw [map_mul, hs, hs] at e
      show z (s (h1 * h2)) = z (s h1) + h1 • z (s h2)
      rw [← e, hz, hs]
    · show z g = z (s (π g)) + (π g • (0 : M) - 0)
      rw [smul_zero, sub_zero, add_zero]
      exact wd g
