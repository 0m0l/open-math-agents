import OMAStatements.S_mo_481624
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit

open OMA.S_mo_481624

theorem OMA.solution : type_of% @OMA.S_mo_481624.main := by
  constructor
  · intro c R M f n hR hf hM
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
      (hf.diffContOnCl_ball (Set.Subset.rfl)) hM
  · intro U f g hU hf _ hlim n K hK hKU
    have hlocal : TendstoLocallyUniformlyOn f g Filter.atTop U :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2
        (fun L hLU hL => hlim L hL hLU)
    have hiter (m : ℕ) :
        (∀ k, DifferentiableOn ℂ (iteratedDeriv m (f k)) U) ∧
        TendstoLocallyUniformlyOn (fun k => iteratedDeriv m (f k))
          (iteratedDeriv m g) Filter.atTop U := by
      induction m with
      | zero => simpa only [iteratedDeriv_zero] using And.intro hf hlocal
      | succ m ih =>
        simp only [Nat.succ_eq_add_one, iteratedDeriv_succ]
        exact ⟨fun k => (ih.1 k).deriv hU,
          ih.2.deriv (Filter.Eventually.of_forall ih.1) hU⟩
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 (hiter n).2 K hKU hK
