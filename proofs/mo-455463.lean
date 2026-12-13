import OMAStatements.S_mo_455463
import Mathlib

namespace OMA.Aux455463
open OMA.S_mo_455463 MeasureTheory Set Filter
theorem testZero (f : Space → ℝ) (hf : ContDiff ℝ ⊤ f) (hc : HasCompactSupport f) : f=0 := by
  have hn : (tsupport f)ᶜ.Nonempty := by
    apply Set.nonempty_compl.mpr
    intro hh
    have h : IsCompact (Set.univ : Set Space) := hh ▸ hc
    exact noncompact_univ Space h
  obtain ⟨z,hz⟩ := hn
  funext x
  exact (hf.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) (notMem_tsupport_iff_eventuallyEq.mp hz)) (Set.mem_univ x)
theorem sol (u : Space → ℝ) (hu : MemLp u 6 volume) : IsWeakSolution 0 u := by
  refine ⟨hu,fun _=>0,fun _=>MemLp.zero,?_⟩
  intro φ hφ hc
  obtain rfl := testZero φ hφ hc
  change (∀ i : Fin 3, (∫ x, u x * fderiv ℝ (0 : Space→ℝ) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
    -(∫ x : Space, (0:ℝ)*0)) ∧ (∫ x : Space, ∑ i : Fin 3, (0:ℝ) * fderiv ℝ (0 : Space→ℝ) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
    -(∫ x, (u x^2+0)*fderiv ℝ (0 : Space→ℝ) x (EuclideanSpace.basisFun (Fin 3) ℝ 0))
  simp
end OMA.Aux455463
open OMA.S_mo_455463 OMA.Aux455463 MeasureTheory
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455463.main) := by
  intro h
  let b : ContDiffBump (0:Space) := ⟨1,2,by norm_num,by norm_num⟩
  have hb : MemLp (fun x=>b x) 6 volume := b.continuous.memLp_of_hasCompactSupport b.hasCompactSupport
  have he := h 0 (fun x=>b x) 0 MemLp.zero (sol _ hb) (sol _ MemLp.zero)
  have hz := congrFun (Measure.eq_of_ae_eq he b.continuous continuous_zero) (0:Space)
  have one := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  exact one_ne_zero (one.symm.trans hz)

