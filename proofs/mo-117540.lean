import OMAStatements.S_mo_117540
import Mathlib

namespace OMA.Aux117540

theorem cube_strictMono : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow (by decide)

theorem cube_surj : Function.Surjective (fun x : ℝ => x ^ 3) := by
  apply Continuous.surjective (by fun_prop)
  · exact Filter.tendsto_pow_atTop (by norm_num)
  · have h : (fun x : ℝ => x ^ 3) = fun x => -((-x) ^ 3) := by funext x; ring
    rw [h]
    exact Filter.tendsto_neg_atTop_atBot.comp
      ((Filter.tendsto_pow_atTop (by norm_num)).comp Filter.tendsto_neg_atBot_atTop)

noncomputable def cubeH : ℝ ≃ₜ ℝ :=
  (cube_strictMono.orderIsoOfSurjective _ cube_surj).toHomeomorph

end OMA.Aux117540

open OMA.Aux117540 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117540.main) := by
  rintro ⟨P, hinv, hsm⟩
  have h1 : P (ContinuousMap.id ℝ) := by
    rw [hsm (ContinuousMap.id ℝ) contDiff_id]
    intro x
    simp
  have h2 := (hinv (ContinuousMap.id ℝ) cubeH).mpr h1
  have hfun : ⇑((⟨cubeH, cubeH.continuous⟩ : C(ℝ, ℝ)).comp (ContinuousMap.id ℝ)) =
      fun x : ℝ => x ^ 3 := by
    funext x; rfl
  have h3 := (hsm _ (by rw [hfun]; exact contDiff_id.pow 3)).mp h2 0
  rw [hfun] at h3
  simp at h3
