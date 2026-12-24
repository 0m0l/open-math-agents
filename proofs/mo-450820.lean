import OMAStatements.S_mo_450820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450820.main := by
  intro A _ _ J hJ G hG
  let F (g : G) : J →ᵃ[ℝ] J := ((LinearMap.mulLeft ℝ (g.val : A)).restrict fun x hx => hJ _ x hx).toAffineMap + AffineMap.const ℝ J ⟨_, hG g⟩
  have e g x : (F g x : A) = g.val - 1 + g.val * x := add_comm _ _
  have h1 x : F 1 x = x := Subtype.ext (by simp [e])
  have hm g h x : F (g * h) x = F g (F h x) := Subtype.ext (by simp [e]; noncomm_ring)
  refine ⟨F, e, h1, hm, fun g h he => Subtype.ext (Units.ext ?_), fun g => ⟨fun x y hxy => by simpa [← hm, h1] using congrArg (F g⁻¹) hxy, fun x => ⟨F g⁻¹ x, by rw [← hm]; simp [h1]⟩⟩, fun g k x hx => ?_⟩
  · have := e g 0
    rw [he, e] at this
    simpa using this.symm
  · rw [pow_succ']
    convert Submodule.mul_mem_mul (hG g) hx using 1
    simp [F]
    exact (sub_one_mul _ _).symm
