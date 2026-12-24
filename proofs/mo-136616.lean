import OMAStatements.S_mo_136616
import Mathlib.Tactic

lemma w6_sq_zero_136616 {k : Type} [Field k] (x : DualNumber k) (hx : x * x = 0) :
    x = (x.snd) • DualNumber.eps := by
  have h1 : x.fst * x.fst = 0 := by
    have := congrArg TrivSqZeroExt.fst hx
    simpa using this
  have h2 : x.fst = 0 := mul_self_eq_zero.mp h1
  ext <;> simp [h2]

noncomputable def w6_endEquiv_136616 (k : Type) [Field k] :
    (DualNumber k →ₐ[k] DualNumber k) ≃ k where
  toFun f := (f DualNumber.eps).snd
  invFun b := DualNumber.lift ⟨(Algebra.ofId k (DualNumber k), b • DualNumber.eps),
    by ext <;> simp, fun _ => Commute.all _ _⟩
  left_inv f := by
    apply DualNumber.algHom_ext
    rw [DualNumber.lift_apply_eps]
    have hff : f DualNumber.eps * f DualNumber.eps = 0 := by
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    exact (w6_sq_zero_136616 _ hff).symm
  right_inv b := by
    simp

theorem OMA.solution : type_of% @OMA.S_mo_136616.main := by
  intro k _
  refine ⟨?_, inferInstance, ⟨w6_endEquiv_136616 k⟩, ?_⟩
  · intro S _ _ _ f
    have h : f DualNumber.eps * f DualNumber.eps = 0 := by
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    have h0 : f DualNumber.eps = 0 := IsReduced.eq_zero _ ⟨2, by rw [pow_two]; exact h⟩
    refine ⟨h0, ?_⟩
    apply DualNumber.algHom_ext
    rw [h0]
    simp
  · rintro ⟨e⟩
    have : Subsingleton k := (e.trans (w6_endEquiv_136616 k)).symm.subsingleton
    exact zero_ne_one (Subsingleton.elim (0 : k) 1)
