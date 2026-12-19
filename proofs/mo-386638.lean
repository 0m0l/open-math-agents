import OMAStatements.S_mo_386638

open OMA.S_mo_386638
open scoped TensorProduct

namespace OMA.P_mo_386638

variable (n : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V]

lemma eval_tmul (p : ScalarPoly n) (v : V) (x : Input n) :
    evalTensor n V (p ⊗ₜ[ℝ] v) x = MvPolynomial.eval x p • v := rfl

lemma eval_inj : Function.Injective (evalTensor n V) := by
  classical
  let b := Module.Free.chooseBasis ℝ V
  let e : ScalarPoly n ⊗[ℝ] V ≃ₗ[ℝ] _ := TensorProduct.equivFinsuppOfBasisRight b
  have hc (t : ScalarPoly n ⊗[ℝ] V) (i : Module.Free.ChooseBasisIndex ℝ V)
      (x : Input n) :
      MvPolynomial.eval x (e t i) = b.coord i (evalTensor n V t x) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p v =>
      rw [eval_tmul]
      change MvPolynomial.eval x (TensorProduct.equivFinsuppOfBasisRight b (p ⊗ₜ[ℝ] v) i) = _
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
      simp [Module.Basis.coord_apply, mul_comm]
    | add a c ha hc =>
      simp only [map_add, Finsupp.add_apply, Pi.add_apply, ha, hc]
  intro s t h
  apply e.injective
  apply Finsupp.ext
  intro i
  apply MvPolynomial.funext
  intro x
  rw [hc, hc, h]

lemma eval_range : LinearMap.range (evalTensor n V) = polynomialMaps n V := by
  apply le_antisymm
  · rintro f ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using (polynomialMaps n V).zero_mem
    | tmul p v =>
      exact Submodule.subset_span ⟨p, v, rfl⟩
    | add a b ha hb =>
      rw [map_add]
      exact (polynomialMaps n V).add_mem ha hb
  · apply Submodule.span_le.mpr
    rintro f ⟨p, v, rfl⟩
    exact ⟨p ⊗ₜ[ℝ] v, rfl⟩

lemma eval_pull (T : Input n →ₗ[ℝ] Input n) (p : ScalarPoly n) (x : Input n) :
    MvPolynomial.eval x (pullback n T p) = MvPolynomial.eval (T x) p := by
  change MvPolynomial.aeval x (pullback n T p) = MvPolynomial.aeval (T x) p
  rw [pullback, MvPolynomial.aeval_bind₁]
  congr 1
  apply congrArg (fun f : Input n => MvPolynomial.aeval f)
  funext j
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self,
    RingHom.id_apply]
  have hx : (∑ i : Fin n, x i • Pi.single i (1 : ℝ)) = x := by
    ext k
    simp [Pi.single_apply, Finset.sum_ite_eq', eq_comm]
  conv_rhs => rw [← hx]
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable {G : Type} [Group G] (U : G →* (Input n ≃ₗ[ℝ] Input n))
  (A : G →* (V ≃ₗ[ℝ] V))

lemma eval_action (g : G) (t : ScalarPoly n ⊗[ℝ] V) (x : Input n) :
    evalTensor n V (tensorAction n V U A g t) (U g x) =
      A g (evalTensor n V t x) := by
  have hx : U g⁻¹ (U g x) = x := by
    change (U g⁻¹ * U g) x = x
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p v =>
    rw [tensorAction, TensorProduct.map_tmul]
    rw [eval_tmul, eval_tmul]
    change MvPolynomial.eval (U g x) (pullback n (U g⁻¹).toLinearMap p) • A g v = _
    rw [eval_pull]
    change MvPolynomial.eval (U g⁻¹ (U g x)) p • A g v = _
    rw [hx, map_smul]
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]

lemma eval_equiv (t : ScalarPoly n ⊗[ℝ] V) :
    t ∈ invariantTensors n V U A ↔
      evalTensor n V t ∈ equivariantPolynomialMaps n V U A := by
  change (∀ g, tensorAction n V U A g t = t) ↔ _
  constructor
  · intro h
    refine ⟨?_, fun g x => ?_⟩
    · rw [← eval_range]
      exact ⟨t, rfl⟩
    · rw [← eval_action n V U A g t x, h g]
  · rintro ⟨_, h⟩ g
    apply eval_inj n V
    funext y
    obtain ⟨x, rfl⟩ := (U g).surjective y
    rw [eval_action, h g x]

end OMA.P_mo_386638

open OMA.P_mo_386638

theorem OMA.solution : type_of% @OMA.S_mo_386638.main := by
  intro n V _ _ G _ U A
  let f : invariantTensors n V U A →ₗ[ℝ] equivariantPolynomialMaps n V U A :=
    (evalTensor n V).restrict fun t ht => (eval_equiv n V U A t).mp ht
  have hf : Function.Bijective f := by
    constructor
    · intro s t h
      apply Subtype.ext
      exact eval_inj n V (congrArg Subtype.val h)
    · intro y
      have hy : (y : Input n → V) ∈ polynomialMaps n V := y.property.1
      rw [← eval_range] at hy
      obtain ⟨t, ht⟩ := hy
      have hi : t ∈ invariantTensors n V U A := by
        apply (eval_equiv n V U A t).mpr
        rw [ht]
        exact y.property
      exact ⟨⟨t, hi⟩, Subtype.ext ht⟩
  exact ⟨LinearEquiv.ofBijective f hf, fun t => rfl⟩
