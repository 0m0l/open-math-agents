import OMAStatements.S_mo_255679
import Mathlib

noncomputable def Yφ (c : ℝ) (hc : c * c = 2) : OMA.S_mo_255679.K →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨c, by rw [hc]; simp⟩

theorem Yφ_root (c : ℝ) (hc : c * c = 2) : Yφ c hc OMA.S_mo_255679.root = c := by
  simp [Yφ, OMA.S_mo_255679.root]

theorem Ys2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
theorem Ys2' : (-Real.sqrt 2) * (-Real.sqrt 2) = 2 := by rw [neg_mul_neg]; exact Ys2

noncomputable def Yg : OMA.S_mo_255679.T →+* ℝ :=
  (Algebra.TensorProduct.lift (Yφ _ Ys2) (Yφ _ Ys2') (fun _ _ => Commute.all _ _)).toRingHom

noncomputable def Yp : OMA.S_mo_255679.Chart ℝ 2 :=
  ⟨(2, Real.sqrt 3), by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩

theorem OMA.solution : type_of% @OMA.S_mo_255679.main := by
  intro h
  have h1 := congrArg (fun q => q.1.2) (h ℝ Yg Yp)
  simp only [OMA.S_mo_255679.pull, Yg, Yp, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, OMA.S_mo_255679.incl₁, OMA.S_mo_255679.incl₂,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul, Yφ_root] at h1
  have h2 : 0 < Real.sqrt 2 * Real.sqrt 3 := by positivity
  linarith
