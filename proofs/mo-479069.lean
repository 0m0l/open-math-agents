import OMAStatements.S_mo_479069
import Mathlib
open OMA.S_mo_479069

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479069.main) := by
  intro H
  refine H (fun p => p.2 ^ 2) (fun p => ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p).pow 2) (fun h => by simpa using congrFun h (0, 1))
    ⟨{ toFun := fun p => p.1.1, invFun := fun z => ⟨(z, 0), by simp [support]⟩, left_inv := fun ⟨⟨x, y⟩, h⟩ => Subtype.ext (Prod.ext rfl (by simpa [support] using h : y = 0).symm), right_inv := fun _ => rfl }⟩
    (fun ⟨x, y⟩ hy => ⟨ℂ ∙ (1, 0), finrank_span_singleton (by simp), ?_⟩) (0, 0) (by simp [support]) (by rw [fderiv_fun_pow 2 differentiableAt_snd]; norm_num; exact zero_smul ℂ (fderiv ℂ Prod.snd ((0 : ℂ), (0 : ℂ))))
  obtain rfl : y = 0 := by simpa [support] using hy
  ext ⟨a, b⟩
  simp only [velocities, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨g, -, -, hf, hv⟩
    have := (hv.hasFDerivAt.snd.hasDerivAt.congr_of_eventuallyEq (hf.mono fun t ht => ((pow_eq_zero_iff two_ne_zero).1 ht).symm)).unique (hasDerivAt_const _ _)
    exact ⟨a, by simp_all⟩
  · rintro ⟨c, h⟩
    obtain ⟨rfl, rfl⟩ : c = a ∧ 0 = b := by simpa [Prod.ext_iff] using h
    exact ⟨fun t => (x + t * c, 0), by simp, AnalyticAt.prod (by fun_prop) analyticAt_const, .of_forall fun t => by simp,
      by simpa using (((hasDerivAt_id (0 : ℂ)).mul_const c).const_add x).prodMk (hasDerivAt_const _ _)⟩
