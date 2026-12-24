import OMAStatements.S_mo_214389
import Mathlib.Tactic.Ring

open Set
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_214389.main := by
  intro I X _ _ _ P B W dW C L u₀ p b lp lb dw normal init T hT
  let V := fun x => P x (B x)
  have bd (x) : ‖V x‖ ≤ (C:ℝ)*C :=
    ((P x).le_opNorm _).trans (mul_le_mul (p x) (b x) (norm_nonneg _) C.coe_nonneg)
  have lip : LipschitzWith (C*L + L*C) V := by
    refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
    have h := norm_sub_le_norm_sub_add_norm_sub (V x) (P x (B y)) (V y)
    unfold V at h ⊢
    rw [← map_sub, ← sub_apply] at h
    refine h.trans ((add_le_add
      (((P x).le_opNorm _).trans (mul_le_mul (p x)
        (lipschitzWith_iff_norm_sub_le.mp lb x y) (norm_nonneg _) C.coe_nonneg))
      (((P x - P y).le_opNorm _).trans (mul_le_mul
        (lipschitzWith_iff_norm_sub_le.mp lp x y) (b y) (norm_nonneg _)
        (mul_nonneg L.coe_nonneg (norm_nonneg _))))).trans ?_)
    simp only [NNReal.coe_add, NNReal.coe_mul]
    exact le_of_eq (by ring)
  have h0 : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT,hT⟩
  let z : Icc (-T) T := ⟨0, Ioo_subset_Icc_self h0⟩
  have pic : IsPicardLindelof (fun _ => V) z u₀
      (C*C*⟨T,hT.le⟩) 0 (C*C) (C*L+L*C) := by
    refine ⟨fun _ _ => lip.lipschitzOnWith, fun _ _ => continuousOn_const,
      fun _ _ x _ => ?_, ?_⟩
    · simpa only [NNReal.coe_mul] using bd x
    · simp [z] <;> exact le_rfl
  obtain ⟨u, hu, sol⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change u 0 = u₀ at hu
  have ode (t) (ht : t ∈ Ioo (-T) T) : HasDerivAt u (V (u t)) t :=
    (sol t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨u, hu, ?_, ?_⟩
  · intro t ht
    refine ⟨ode t ht, (ode t ht).deriv.symm ▸ bd (u t), ?_⟩
    intro i
    have dh (s) (hs : s ∈ Ioo (-T) T) : HasDerivAt (W i ∘ u) 0 s := by
      have hh := (dw i (u s)).comp_hasDerivAt s (ode s hs)
      unfold V at hh
      rwa [normal] at hh
    have eq := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-T) T).isPreconnected
      (fun s hs => (dh s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (dh s hs).deriv) ht h0
    exact eq.trans (by simp [hu, init])
  · intro v hv h
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) h0 (fun t ht => ⟨ode t ht, mem_univ _⟩)
      (fun t ht => ⟨h t ht, mem_univ _⟩) (hu.trans hv.symm)
