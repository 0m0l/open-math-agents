import OMAStatements.S_mo_356036
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_356036

open scoped ContDiff Manifold

noncomputable def translationLift (r : ℝ) : CircleDiffeoLift where
  map := OrderIso.addRight r
  smooth := by
    show ContDiff ℝ ∞ (fun t : ℝ => t + r)
    fun_prop
  smoothInverse := by
    show ContDiff ℝ ∞ (fun t : ℝ => t - r)
    fun_prop
  commuteInt := by
    intro t k
    simp only [OrderIso.addRight_apply]
    ring

theorem solution_aux : type_of% @main := by
  intro n X _ _ _ _ _ _ c _ hc
  obtain ⟨m, b, hm, hb⟩ := hc
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ∀ (s : SingularSimplex X 2) (t : ℝ),
      t + (b (face 0 s) : ℝ) / m + (b (face 2 s) : ℝ) / m =
        t + (b (face 1 s) : ℝ) / m + ((c s : ℤ) : ℝ) := by
    intro s t
    have h := hb s
    unfold coboundaryOne at h
    have h' : ((m : ℤ) : ℝ) * (c s : ℝ) =
        (b (face 0 s) : ℝ) - b (face 1 s) + b (face 2 s) := by exact_mod_cast h
    push_cast at h'
    field_simp
    linarith
  refine ⟨⟨fun e => translationLift ((b e : ℝ) / m), ?_⟩, ?_⟩
  · intro s
    refine ⟨c s, fun t => ?_⟩
    simp only [translationLift, OrderIso.addRight_apply]
    exact key s t
  · refine ⟨0, fun s t => ?_⟩
    simp only [translationLift, OrderIso.addRight_apply, coboundaryOne, Pi.zero_apply,
      sub_self, add_zero]
    exact key s t

end OMA.S_mo_356036

theorem OMA.solution : type_of% @OMA.S_mo_356036.main := OMA.S_mo_356036.solution_aux
