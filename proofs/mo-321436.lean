import OMAStatements.S_mo_321436
import Mathlib

-- Problem: mo-321436
-- Upstream: https://mathoverflow.net/questions/321436
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set Topology OMA.S_mo_321436

namespace OMA.Aux_mo_321436

lemma obstruction (p : SurfaceModel → ℂ) (hp : Differentiable ℂ p)
    (a b : SurfaceModel) (ha : (p a).re = 0) (hb : (p b).re = -1) :
    ¬ Biholomorphic univ {z | (p z).re < 1} := by
  rintro ⟨f, g, hf, _, hi, hd, _⟩
  have h := (hp.comp (differentiableOn_univ.mp hd)).cexp
  obtain ⟨c, hc⟩ := h.exists_const_forall_eq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := Real.exp 1) |>.subset (by
      rintro _ ⟨x, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp]
      exact Real.exp_le_exp.mpr (le_of_lt (hf (mem_univ x)))))
  have he := congrArg norm ((hc (g a)).trans (hc (g b)).symm)
  simp only [Function.comp_apply, Complex.norm_exp, Real.exp_injective.eq_iff] at he
  rw [hi.2 (show a ∈ {z | (p z).re < 1} from ha.trans_lt zero_lt_one),
      hi.2 (show b ∈ {z | (p z).re < 1} from hb.trans_lt (by norm_num)), ha, hb] at he
  norm_num at he

end OMA.Aux_mo_321436

theorem OMA.solution : type_of% @OMA.S_mo_321436.main := by
  let L := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let e := Complex.equivRealProdCLM.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)
  refine ⟨{z | L z < 1}, {z | (-L) z < 1}, univ, e,
    isOpen_lt L.continuous continuous_const,
    (convex_halfSpace_lt L.toLinearMap.isLinear 1).isConnected ⟨0, by simp⟩,
    isOpen_lt (-L).continuous continuous_const,
    (convex_halfSpace_lt (-L).toLinearMap.isLinear 1).isConnected ⟨0, by simp⟩,
    isOpen_univ, isConnected_univ, ⟨0, by simp⟩, ?_, ?_, ?_, ?_⟩
  · ext z
    change (L z < 1 ∧ L z = 0) ↔ (-L z < 1 ∧ L z = 0)
    constructor <;> rintro ⟨_, hz⟩ <;> simp [hz]
  · change GluesTo ({z | L z < 1} ∩ {z | L z ≤ 0})
      ({z | -L z < 1} ∩ {z | 0 ≤ L z}) univ
    rw [inter_eq_right.mpr (show {z | L z ≤ 0} ⊆ {z | L z < 1} from
          fun z h => lt_of_le_of_lt (show L z ≤ 0 from h) zero_lt_one),
        inter_eq_right.mpr (show {z | 0 ≤ L z} ⊆ {z | -L z < 1} from
          fun z h => lt_of_le_of_lt (neg_nonpos.mpr (show 0 ≤ L z from h)) zero_lt_one)]
    refine ⟨subset_univ _, subset_univ _, IsClosedMap.isQuotientMap ?_ ?_ ?_⟩
    · exact ((isClosed_le L.continuous continuous_const).isClosedMap_subtype_val.subtype_mk
        (fun _ => mem_univ _)).sumElim
        ((isClosed_le continuous_const L.continuous).isClosedMap_subtype_val.subtype_mk
        (fun _ => mem_univ _))
    · exact (continuous_inclusion _).sumElim (continuous_inclusion _)
    · intro z
      rcases le_total (L z.val) 0 with hz | hz
      · exact ⟨Sum.inl ⟨z.val, hz⟩, rfl⟩
      · exact ⟨Sum.inr ⟨z.val, hz⟩, rfl⟩
  · exact OMA.Aux_mo_321436.obstruction Prod.fst differentiable_fst
      (0, 0) (-1, 0) rfl (by simp)
  · exact OMA.Aux_mo_321436.obstruction (fun z => -z.1) differentiable_fst.neg
      (0, 0) (1, 0) (by simp) (by simp)
