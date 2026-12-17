import OMAStatements.S_mo_300592

open OMA.S_mo_300592
open TensorProduct

namespace OMA.P_mo_300592

variable {M : Type} [AddCommGroup M] [Module ℝ M]

abbrev E (M : Type) [AddCommGroup M] [Module ℝ M] := ExteriorAlgebra ℝ M
abbrev T (M : Type) [AddCommGroup M] [Module ℝ M] := E M ⊗[ℝ] E M
abbrev v (x : M) : E M := ExteriorAlgebra.ι ℝ x
abbrev C (f : Module.Dual ℝ M) : E M →ₗ[ℝ] E M :=
  CliffordAlgebra.contractLeft f

lemma anti (a b : M) : v a * v b = -(v b * v a) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b)

lemma pair_comm (e a b : M) : v e * (v a * v b) = (v a * v b) * v e := by
  calc
    v e * (v a * v b) = (v e * v a) * v b := (mul_assoc _ _ _).symm
    _ = -(v a * v e) * v b := by rw [anti e a]
    _ = -(v a * (v e * v b)) := by rw [neg_mul, mul_assoc]
    _ = (v a * v b) * v e := by rw [anti e b, mul_neg, neg_neg, mul_assoc]

lemma c_step (f : Module.Dual ℝ M) (a : M) (x : E M) :
    C f (v a * x) = f a • x - v a * C f x :=
  CliffordAlgebra.contractLeft_ι_mul f a x

lemma c_one (f : Module.Dual ℝ M) : C f 1 = 0 :=
  CliffordAlgebra.contractLeft_one _ f

lemma c_pair (f : Module.Dual ℝ M) (a b : M) (y : E M) :
    C f ((v a * v b) * y) =
      C f (v a * v b) * y + (v a * v b) * C f y := by
  have h : C f (v b) = f b • (1 : E M) := by
    simpa only [mul_one, c_one, mul_zero, sub_zero] using
      (c_step f b (1 : E M))
  rw [mul_assoc, c_step f a, c_step f b, c_step f a, h]
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
  abel

abbrev D (e : M) (f : Module.Dual ℝ M) : T M →ₗ[ℝ] T M :=
  TensorProduct.map (LinearMap.mulLeft ℝ (v e)) (C f)

lemma d_pair (e : M) (f : Module.Dual ℝ M) (a b c d : M) (X : T M) :
    D e f (((v a * v b) ⊗ₜ[ℝ] (v c * v d)) * X) =
      D e f ((v a * v b) ⊗ₜ[ℝ] (v c * v d)) * X +
        ((v a * v b) ⊗ₜ[ℝ] (v c * v d)) * D e f X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, D, TensorProduct.map_tmul,
      LinearMap.mulLeft_apply, c_pair, TensorProduct.tmul_add]
    rw [← mul_assoc (v e) (v a * v b) x, pair_comm e a b,
      mul_assoc (v a * v b) (v e) x]
  | add x y hx hy =>
    simp only [mul_add, map_add, hx, hy]
    abel

lemma d_span (e : M) (f : Module.Dual ℝ M) (R X : T M)
    (hR : R ∈ Submodule.span ℝ {t | ∃ a b c d : M,
      t = (v a * v b) ⊗ₜ[ℝ] (v c * v d)}) :
    D e f (R * X) = D e f R * X + R * D e f X := by
  induction hR using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨a, b, c, d, rfl⟩ := hr
    exact d_pair e f a b c d X
  | zero => simp
  | add r s hr hs ih ih' =>
    simp only [add_mul, map_add, ih, ih']
    abel
  | smul k r hr ih =>
    simp only [smul_mul_assoc, map_smul, ih, smul_add]

lemma b_mul [FiniteDimensional ℝ M] (R X : T M)
    (hR : R ∈ Submodule.span ℝ {t | ∃ a b c d : M,
      t = (v a * v b) ⊗ₜ[ℝ] (v c * v d)}) :
    bianchiOp M (R * X) = bianchiOp M R * X + R * bianchiOp M X := by
  unfold bianchiOp
  simp only [LinearMap.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact d_span _ _ R X hR

lemma b_one [FiniteDimensional ℝ M] : bianchiOp M (1 : T M) = 0 := by
  simp only [bianchiOp, LinearMap.sum_apply, Algebra.TensorProduct.one_def,
    TensorProduct.map_tmul, c_one, TensorProduct.tmul_zero, Finset.sum_const_zero]

end OMA.P_mo_300592

open OMA.P_mo_300592

theorem OMA.solution : type_of% @OMA.S_mo_300592.main := by
  intro M _ _ _ R hR hB k
  induction k with
  | zero => simpa only [pow_zero] using (b_one (M := M))
  | succ k ih =>
    rw [pow_succ', b_mul R (R ^ k) hR, hB, ih, zero_mul, mul_zero, add_zero]
