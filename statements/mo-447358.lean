import Mathlib

/-!
# Closed ideals in minimal C*-tensor products and C*-seminorms dominating the min norm

Source: https://mathoverflow.net/questions/447358

Let `A` and `B` be C*-algebras (possibly non-unital). We formalize:
1. The algebraic tensor product `A ⊗[ℂ] B` with its canonical `NonUnitalRing` and `StarRing`
   structure.
2. The Hilbert-space tensor product `HilbertTensor H K` of two complex Hilbert spaces `H` and `K`,
   the tensor product `tensorOp T S` of bounded operators, and the minimal (spatial) C*-seminorm
   `minSeminorm` on `A ⊗[ℂ] B` together with the completed minimal tensor product `MinTensor A B`.
3. The main theorem answering MathOverflow 447358:
   (a) Any C*-seminorm `N` on `A ⊗[ℂ] B` strictly positive on all nonzero elementary tensors
       dominates `minSeminorm` (and is in particular a norm).
   (b) Every nonzero closed two-sided ideal `I` of `MinTensor A B` contains a nonzero elementary
       tensor `toMinTensor (a ⊗ₜ[ℂ] b)`.
-/

namespace OMA.S_mo_447358

open scoped TensorProduct InnerProductSpace
open Complex UniformSpace

universe u

section AlgebraicStarTensor

variable {A B : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalRing B] [StarRing B] [Module ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]

noncomputable instance instStarRingTensor : StarRing (A ⊗[ℂ] B) where
  __ := (inferInstance : StarAddMonoid (A ⊗[ℂ] B))
  star_mul u v := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [add_mul, mul_add, hx, hy]
    | tmul a₁ b₁ =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [mul_add, add_mul, hx, hy]
      | tmul a₂ b₂ =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, star_mul]

end AlgebraicStarTensor

section HilbertTensorProduct

/-- The Hilbert-space tensor product of two complex Hilbert spaces `H` and `K`. -/
abbrev HilbertTensor (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :=
  UniformSpace.Completion (H ⊗[ℂ] K)

section TensorOperators

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Tensor product of bounded operators `T ⊗ S` on `HilbertTensor H K`. -/
noncomputable def tensorOp (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    HilbertTensor H K →L[ℂ] HilbertTensor H K :=
  (TensorProduct.mapL T S).completion

noncomputable def tensorRepLM {A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (πA : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    (A ⊗[ℂ] B) →ₗ[ℂ] (HilbertTensor H K →L[ℂ] HilbertTensor H K) :=
  have hext : ∀ {P Q : HilbertTensor H K →L[ℂ] HilbertTensor H K},
      (∀ x : H, ∀ y : K,
        P ((x ⊗ₜ[ℂ] y : H ⊗[ℂ] K) : HilbertTensor H K) =
          Q ((x ⊗ₜ[ℂ] y : H ⊗[ℂ] K) : HilbertTensor H K)) → P = Q := by
    intro P Q h
    ext u
    induction u using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih u =>
      induction u using TensorProduct.induction_on with
      | zero => simp [Completion.coe_zero]
      | tmul x y => exact h x y
      | add a b ha hb => simp [Completion.coe_add, map_add, ha, hb]
  have hcoe : ∀ (T : H →L[ℂ] H) (S : K →L[ℂ] K) (x : H) (y : K),
      tensorOp T S ((x ⊗ₜ[ℂ] y : H ⊗[ℂ] K) : HilbertTensor H K) =
        (((T x) ⊗ₜ[ℂ] (S y) : H ⊗[ℂ] K) : HilbertTensor H K) := fun T S x y => by
    dsimp only [tensorOp]
    rw [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul]
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => tensorOp (πA a) (πB b)
          map_add' := fun b₁ b₂ => by
            apply hext; intro x y
            simp [hcoe, map_add, TensorProduct.tmul_add, Completion.coe_add]
          map_smul' := fun c b => by
            apply hext; intro x y
            simp [hcoe, map_smul, TensorProduct.tmul_smul, Completion.coe_smul] }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => hext fun x y => by
        simp [hcoe, map_add, TensorProduct.add_tmul, Completion.coe_add]
      map_smul' := fun c a => LinearMap.ext fun b => hext fun x y => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, hcoe, map_smul,
          smul_apply]
        rw [← TensorProduct.smul_tmul', Completion.coe_smul]
        rfl }

/-- Induced *-representation of `A ⊗[ℂ] B` on `HilbertTensor H K` from *-representations
of `A` on `H` and `B` on `K`. -/
noncomputable def tensorRep {A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (πA : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] (HilbertTensor H K →L[ℂ] HilbertTensor H K) :=
  have hext : ∀ {P Q : HilbertTensor H K →L[ℂ] HilbertTensor H K},
      (∀ x : H, ∀ y : K,
        P ((x ⊗ₜ[ℂ] y : H ⊗[ℂ] K) : HilbertTensor H K) =
          Q ((x ⊗ₜ[ℂ] y : H ⊗[ℂ] K) : HilbertTensor H K)) → P = Q := by
    intro P Q h
    ext u
    induction u using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih u =>
      induction u using TensorProduct.induction_on with
      | zero => simp [Completion.coe_zero]
      | tmul x y => exact h x y
      | add a b ha hb => simp [Completion.coe_add, map_add, ha, hb]
  have hcoe : ∀ (T : H →L[ℂ] H) (S : K →L[ℂ] K) (x : H) (y : K),
      tensorOp T S ((x ⊗ₜ[ℂ] y : H ⊗[ℂ] K) : HilbertTensor H K) =
        (((T x) ⊗ₜ[ℂ] (S y) : H ⊗[ℂ] K) : HilbertTensor H K) := fun T S x y => by
    dsimp only [tensorOp]
    rw [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul]
  { toFun := tensorRepLM πA πB
    map_zero' := (tensorRepLM πA πB).map_zero
    map_add' := (tensorRepLM πA πB).map_add
    map_smul' := (tensorRepLM πA πB).map_smul
    map_mul' := fun u v => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [add_mul, map_add, hx, hy]
      | tmul a₁ b₁ =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [mul_add, map_add, hx, hy]
        | tmul a₂ b₂ =>
          change tensorRepLM πA πB (a₁ ⊗ₜ[ℂ] b₁ * a₂ ⊗ₜ[ℂ] b₂) =
            tensorRepLM πA πB (a₁ ⊗ₜ[ℂ] b₁) * tensorRepLM πA πB (a₂ ⊗ₜ[ℂ] b₂)
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          have h1 : tensorRepLM πA πB ((a₁ * a₂) ⊗ₜ[ℂ] (b₁ * b₂)) =
              tensorOp (πA (a₁ * a₂)) (πB (b₁ * b₂)) := TensorProduct.lift.tmul _ _
          have h2 : tensorRepLM πA πB (a₁ ⊗ₜ[ℂ] b₁) = tensorOp (πA a₁) (πB b₁) :=
            TensorProduct.lift.tmul _ _
          have h3 : tensorRepLM πA πB (a₂ ⊗ₜ[ℂ] b₂) = tensorOp (πA a₂) (πB b₂) :=
            TensorProduct.lift.tmul _ _
          rw [h1, h2, h3]
          apply hext; intro x y
          simp [hcoe, map_mul]
    map_star' := fun u => by
      induction u using TensorProduct.induction_on with
      | zero => simp [ContinuousLinearMap.star_eq_adjoint]
      | add x y hx hy => simp [map_add, hx, hy, ContinuousLinearMap.star_eq_adjoint]
      | tmul a b =>
        change tensorRepLM πA πB (star (a ⊗ₜ[ℂ] b)) = star (tensorRepLM πA πB (a ⊗ₜ[ℂ] b))
        have hst : star (a ⊗ₜ[ℂ] b) = star a ⊗ₜ[ℂ] star b := rfl
        have h1 : tensorRepLM πA πB (star a ⊗ₜ[ℂ] star b) =
            tensorOp (πA (star a)) (πB (star b)) := TensorProduct.lift.tmul _ _
        have h2 : tensorRepLM πA πB (a ⊗ₜ[ℂ] b) = tensorOp (πA a) (πB b) :=
          TensorProduct.lift.tmul _ _
        rw [hst, h1, h2]
        refine ContinuousLinearMap.eq_adjoint_iff
          (tensorOp (πA (star a)) (πB (star b))) (tensorOp (πA a) (πB b)) |>.mpr ?_
        intro w z
        induction w using UniformSpace.Completion.induction_on with
        | hp => apply isClosed_eq <;> fun_prop
        | ih w =>
          induction z using UniformSpace.Completion.induction_on with
          | hp => apply isClosed_eq <;> fun_prop
          | ih z =>
            induction w using TensorProduct.induction_on with
            | zero => simp [Completion.coe_zero]
            | add p q hp hq =>
              simp only [Completion.coe_add, map_add, inner_add_left]
              rw [hp, hq]
            | tmul h₁ k₁ =>
              induction z using TensorProduct.induction_on with
              | zero => simp [Completion.coe_zero]
              | add r s hr hs =>
                simp only [Completion.coe_add, map_add, inner_add_right]
                rw [hr, hs]
              | tmul h₂ k₂ =>
                simp only [hcoe, Completion.inner_coe]
                change ⟪(πA (star a)) h₁, h₂⟫_ℂ * ⟪(πB (star b)) k₁, k₂⟫_ℂ =
                  ⟪h₁, (πA a) h₂⟫_ℂ * ⟪k₁, (πB b) k₂⟫_ℂ
                simp only [map_star, ContinuousLinearMap.star_eq_adjoint,
                  ContinuousLinearMap.adjoint_inner_left] }

end TensorOperators

end HilbertTensorProduct

section MinimalTensorProduct

open CStarAlgebra Unitization

/-- A C*-seminorm on a non-unital complex *-algebra: submultiplicative, *-invariant,
and satisfying the C*-identity `N (star x * x) = N x ^ 2`. -/
structure IsCStarSeminorm {R : Type*} [NonUnitalRing R] [StarRing R] [Module ℂ R]
    (N : Seminorm ℂ R) : Prop where
  mul_le : ∀ x y : R, N (x * y) ≤ N x * N y
  star_eq : ∀ x : R, N (star x) = N x
  star_mul_self : ∀ x : R, N (star x * x) = N x ^ 2

/-- Set of spatial operator norms of `u : A ⊗[ℂ] B` over Hilbert-space representations in
`Type u`. -/
def minNormSet {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (u : A ⊗[ℂ] B) : Set ℝ :=
  { r : ℝ | ∃ (H K : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
    (_ : CompleteSpace K) (πA : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
    r = ‖tensorRep πA πB u‖ }

/-- The minimal (spatial) C*-seminorm on the algebraic tensor product `A ⊗[ℂ] B`. -/
noncomputable def minSeminorm {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (u : A ⊗[ℂ] B) : ℝ :=
  sSup (minNormSet u)

def minNormSet_nonempty {A B : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (u : A ⊗[ℂ] B) :
    (minNormSet u).Nonempty := by
  let H₀ := lp (fun _ : PUnit.{u + 1} => ℂ) 2
  exact ⟨‖tensorRep (0 : A →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) (0 : B →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) u‖,
    H₀, H₀, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, 0, 0, rfl⟩

def minNormSet_bddAbove {A B : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (u : A ⊗[ℂ] B) :
    BddAbove (minNormSet u) := by
  have hbound : ∃ C : ℝ, ∀ (H K : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (πA : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
      ‖tensorRep πA πB u‖ ≤ C := by
    induction u using TensorProduct.induction_on with
    | zero => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ => by simp [ContinuousLinearMap.opNorm_zero]⟩
    | tmul a b =>
      refine ⟨‖a‖ * ‖b‖, fun H K _ _ _ _ _ _ πA πB => ?_⟩
      have hrep : (tensorRep πA πB) (a ⊗ₜ[ℂ] b) = tensorOp (πA a) (πB b) := by
        change tensorRepLM πA πB (a ⊗ₜ[ℂ] b) = tensorOp (πA a) (πB b)
        exact TensorProduct.lift.tmul _ _
      rw [hrep]
      have hT : ‖tensorOp (πA a) (πB b)‖ ≤ ‖πA a‖ * ‖πB b‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
        induction v using UniformSpace.Completion.induction_on with
        | hp => apply isClosed_le <;> fun_prop
        | ih v =>
          rw [tensorOp, ContinuousLinearMap.completion_apply_coe, Completion.norm_coe,
            Completion.norm_coe]
          exact (ContinuousLinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right (TensorProduct.norm_mapL_le _ _) (norm_nonneg _))
      exact hT.trans (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le πA a)
        (NonUnitalStarAlgHom.norm_apply_le πB b) (norm_nonneg _) (norm_nonneg _))
    | add x y hx hy =>
      rcases hx with ⟨C₁, h₁⟩
      rcases hy with ⟨C₂, h₂⟩
      refine ⟨C₁ + C₂, fun H K _ _ _ _ _ _ πA πB => ?_⟩
      rw [map_add]
      exact (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add (h₁ H K πA πB) (h₂ H K πA πB))
  rcases hbound with ⟨C, hC⟩
  exact ⟨C, fun r ⟨H, K, _, _, _, _, _, _, πA, πB, hr⟩ => hr ▸ hC H K πA πB⟩

/-- Wrapper around `A ⊗[ℂ] B` equipped with `minSeminorm` as its `SeminormedAddCommGroup`. -/
def MinSeminormed (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] : Type u :=
  A ⊗[ℂ] B

namespace MinSeminormed

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

instance : NonUnitalRing (MinSeminormed A B) :=
  inferInstanceAs (NonUnitalRing (A ⊗[ℂ] B))

instance : StarRing (MinSeminormed A B) :=
  inferInstanceAs (StarRing (A ⊗[ℂ] B))

instance : Module ℂ (MinSeminormed A B) :=
  inferInstanceAs (Module ℂ (A ⊗[ℂ] B))

instance : IsScalarTower ℂ (MinSeminormed A B) (MinSeminormed A B) :=
  inferInstanceAs (IsScalarTower ℂ (A ⊗[ℂ] B) (A ⊗[ℂ] B))

instance : SMulCommClass ℂ (MinSeminormed A B) (MinSeminormed A B) :=
  inferInstanceAs (SMulCommClass ℂ (A ⊗[ℂ] B) (A ⊗[ℂ] B))

instance : StarModule ℂ (MinSeminormed A B) :=
  inferInstanceAs (StarModule ℂ (A ⊗[ℂ] B))

def minSeminorm_nonneg (u : A ⊗[ℂ] B) : 0 ≤ minSeminorm u := by
  rcases minNormSet_nonempty u with ⟨r, hr⟩
  have hr0 : 0 ≤ r := by
    rcases hr with ⟨H, K, _, _, _, _, _, _, πA, πB, rfl⟩
    exact ContinuousLinearMap.opNorm_nonneg _
  exact hr0.trans (le_csSup (minNormSet_bddAbove u) hr)

def minSeminorm_le_of_all {u : A ⊗[ℂ] B} {c : ℝ}
    (h : ∀ (H K : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (πA : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
      ‖tensorRep πA πB u‖ ≤ c) :
    minSeminorm u ≤ c := by
  refine csSup_le (minNormSet_nonempty u) ?_
  rintro r ⟨H, K, _, _, _, _, _, _, πA, πB, rfl⟩
  exact h H K πA πB

def norm_tensorRep_le {u : A ⊗[ℂ] B} {H K : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (πA : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    ‖tensorRep πA πB u‖ ≤ minSeminorm u :=
  le_csSup (minNormSet_bddAbove u) ⟨H, K, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, πA, πB, rfl⟩

noncomputable instance : SeminormedAddCommGroup (MinSeminormed A B) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := fun u => minSeminorm (u : A ⊗[ℂ] B)
      map_zero' := by
        change minSeminorm (0 : A ⊗[ℂ] B) = 0
        exact le_antisymm
          (minSeminorm_le_of_all fun _ _ _ _ _ _ _ _ _ _ => by
            rw [map_zero, ContinuousLinearMap.opNorm_zero])
          (minSeminorm_nonneg 0)
      add_le' := fun u v => by
        let u' : A ⊗[ℂ] B := u
        let v' : A ⊗[ℂ] B := v
        change minSeminorm (u' + v') ≤ minSeminorm u' + minSeminorm v'
        refine minSeminorm_le_of_all fun H K _ _ _ _ _ _ πA πB => ?_
        rw [map_add]
        exact (ContinuousLinearMap.opNorm_add_le _ _).trans
          (add_le_add (norm_tensorRep_le πA πB) (norm_tensorRep_le πA πB))
      neg' := fun u => by
        let u' : A ⊗[ℂ] B := u
        change minSeminorm (-u') = minSeminorm u'
        refine le_antisymm
          (minSeminorm_le_of_all fun H K _ _ _ _ _ _ πA πB => ?_)
          (minSeminorm_le_of_all fun H K _ _ _ _ _ _ πA πB => ?_)
        · rw [map_neg, ContinuousLinearMap.opNorm_neg]; exact norm_tensorRep_le πA πB
        · have h := norm_tensorRep_le (u := -u') πA πB
          rwa [map_neg, ContinuousLinearMap.opNorm_neg] at h }

noncomputable instance : NonUnitalSeminormedRing (MinSeminormed A B) where
  __ := (inferInstance : SeminormedAddCommGroup (MinSeminormed A B))
  __ := (inferInstance : NonUnitalRing (MinSeminormed A B))
  norm_mul_le x y := by
    let x' : A ⊗[ℂ] B := x
    let y' : A ⊗[ℂ] B := y
    change minSeminorm (x' * y') ≤ minSeminorm x' * minSeminorm y'
    refine minSeminorm_le_of_all fun H K _ _ _ _ _ _ πA πB => ?_
    rw [map_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_tensorRep_le πA πB) (norm_tensorRep_le πA πB)
        (ContinuousLinearMap.opNorm_nonneg _) (minSeminorm_nonneg x'))

noncomputable instance : NormedSpace ℂ (MinSeminormed A B) where
  norm_smul_le c x := by
    let x' : A ⊗[ℂ] B := x
    change minSeminorm (c • x') ≤ ‖c‖ * minSeminorm x'
    refine minSeminorm_le_of_all fun H K _ _ _ _ _ _ πA πB => ?_
    rw [map_smul]
    exact (ContinuousLinearMap.opNorm_smul_le c _).trans
      (mul_le_mul_of_nonneg_left (norm_tensorRep_le πA πB) (norm_nonneg _))

end MinSeminormed

/-- Separation quotient of `A ⊗[ℂ] B` by the kernel of `minSeminorm`. -/
abbrev MinPreTensor (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :=
  SeparationQuotient (MinSeminormed A B)

section MinPreTensorInstance

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

noncomputable instance : Star (MinPreTensor A B) where
  star := SeparationQuotient.lift
    (fun x : MinSeminormed A B => (SeparationQuotient.mk (star x) : MinPreTensor A B))
    fun x₁ x₂ hx => SeparationQuotient.mk_eq_mk.mpr <| by
      rw [Metric.inseparable_iff, dist_eq_norm] at hx ⊢
      let x₁' : A ⊗[ℂ] B := x₁
      let x₂' : A ⊗[ℂ] B := x₂
      change minSeminorm (star x₁' - star x₂') = 0
      rw [← star_sub]
      have hstar : ∀ w : A ⊗[ℂ] B, minSeminorm (star w) ≤ minSeminorm w := fun w =>
        MinSeminormed.minSeminorm_le_of_all fun H K _ _ _ _ _ _ πA πB => by
          rw [map_star]
          refine (ContinuousLinearMap.opNorm_le_bound _
            (ContinuousLinearMap.opNorm_nonneg ((tensorRep πA πB) w)) fun v => ?_).trans
            (MinSeminormed.norm_tensorRep_le πA πB)
          set T := (tensorRep πA πB) w
          by_cases hv : (star T) v = 0
          · rw [hv, norm_zero]
            exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg T) (norm_nonneg v)
          · have hpos : 0 < ‖(star T) v‖ := norm_pos_iff.mpr hv
            refine le_of_mul_le_mul_left ?_ hpos
            calc ‖(star T) v‖ * ‖(star T) v‖
                = (⟪(star T) v, (star T) v⟫_ℂ).re := by
                  rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ)]
                  rfl
              _ = (⟪v, T ((star T) v)⟫_ℂ).re := by
                  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
              _ ≤ ‖⟪v, T ((star T) v)⟫_ℂ‖ := Complex.re_le_norm _
              _ ≤ ‖v‖ * ‖T ((star T) v)‖ := norm_inner_le_norm _ _
              _ ≤ ‖v‖ * (‖T‖ * ‖(star T) v‖) :=
                  mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg v)
              _ = ‖(star T) v‖ * (‖T‖ * ‖v‖) := by ring
      exact le_antisymm ((hstar (x₁' - x₂')).trans hx.le)
        (MinSeminormed.minSeminorm_nonneg _)

noncomputable instance : StarRing (MinPreTensor A B) where
  star_involutive q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    have hs1 : star (SeparationQuotient.mk x) = SeparationQuotient.mk (star x) :=
      SeparationQuotient.lift_mk _ x
    have hs2 : star (SeparationQuotient.mk (star x)) = SeparationQuotient.mk (star (star x)) :=
      SeparationQuotient.lift_mk _ (star x)
    rw [hs1, hs2, star_star]
  star_mul q₁ q₂ := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q₁
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q₂
    have hm1 : SeparationQuotient.mk x * SeparationQuotient.mk y =
        SeparationQuotient.mk (x * y) := (SeparationQuotient.mk_mul x y).symm
    have hs1 : star (SeparationQuotient.mk (x * y)) = SeparationQuotient.mk (star (x * y)) :=
      SeparationQuotient.lift_mk _ (x * y)
    have hsx : star (SeparationQuotient.mk x) = SeparationQuotient.mk (star x) :=
      SeparationQuotient.lift_mk _ x
    have hsy : star (SeparationQuotient.mk y) = SeparationQuotient.mk (star y) :=
      SeparationQuotient.lift_mk _ y
    have hm2 : SeparationQuotient.mk (star y) * SeparationQuotient.mk (star x) =
        SeparationQuotient.mk (star y * star x) := (SeparationQuotient.mk_mul _ _).symm
    rw [hm1, hs1, hsx, hsy, hm2, star_mul]
  star_add q₁ q₂ := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q₁
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q₂
    have ha1 : SeparationQuotient.mk x + SeparationQuotient.mk y =
        SeparationQuotient.mk (x + y) := (SeparationQuotient.mk_add x y).symm
    have hs1 : star (SeparationQuotient.mk (x + y)) = SeparationQuotient.mk (star (x + y)) :=
      SeparationQuotient.lift_mk _ (x + y)
    have hsx : star (SeparationQuotient.mk x) = SeparationQuotient.mk (star x) :=
      SeparationQuotient.lift_mk _ x
    have hsy : star (SeparationQuotient.mk y) = SeparationQuotient.mk (star y) :=
      SeparationQuotient.lift_mk _ y
    have ha2 : SeparationQuotient.mk (star x) + SeparationQuotient.mk (star y) =
        SeparationQuotient.mk (star x + star y) := (SeparationQuotient.mk_add (star x) (star y)).symm
    rw [ha1, hs1, hsx, hsy, ha2, star_add]

noncomputable instance : StarModule ℂ (MinPreTensor A B) where
  star_smul c q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    have hsm : c • SeparationQuotient.mk x = SeparationQuotient.mk (c • x) :=
      (SeparationQuotient.mk_smul c x).symm
    have hs1 : star (SeparationQuotient.mk (c • x)) = SeparationQuotient.mk (star (c • x)) :=
      SeparationQuotient.lift_mk _ (c • x)
    have hsx : star (SeparationQuotient.mk x) = SeparationQuotient.mk (star x) :=
      SeparationQuotient.lift_mk _ x
    have hsm2 : star c • SeparationQuotient.mk (star x) =
        SeparationQuotient.mk (star c • star x) := (SeparationQuotient.mk_smul (star c) (star x)).symm
    rw [hsm, hs1, hsx, hsm2, star_smul]

noncomputable instance : IsScalarTower ℂ (MinPreTensor A B) (MinPreTensor A B) where
  smul_assoc c q₁ q₂ := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q₁
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q₂
    have hsm : c • SeparationQuotient.mk x = SeparationQuotient.mk (c • x) :=
      (SeparationQuotient.mk_smul c x).symm
    have hm1 : SeparationQuotient.mk (c • x) * SeparationQuotient.mk y =
        SeparationQuotient.mk ((c • x) * y) := (SeparationQuotient.mk_mul _ _).symm
    have hm2 : SeparationQuotient.mk x * SeparationQuotient.mk y =
        SeparationQuotient.mk (x * y) := (SeparationQuotient.mk_mul _ _).symm
    have hsm2 : c • SeparationQuotient.mk (x * y) = SeparationQuotient.mk (c • (x * y)) :=
      (SeparationQuotient.mk_smul c (x * y)).symm
    change (c • SeparationQuotient.mk x) * SeparationQuotient.mk y =
      c • (SeparationQuotient.mk x * SeparationQuotient.mk y)
    rw [hsm, hm1, hm2, hsm2, smul_mul_assoc]

noncomputable instance : SMulCommClass ℂ (MinPreTensor A B) (MinPreTensor A B) where
  smul_comm c q₁ q₂ := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q₁
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q₂
    have hsm : c • SeparationQuotient.mk y = SeparationQuotient.mk (c • y) :=
      (SeparationQuotient.mk_smul c y).symm
    have hm1 : SeparationQuotient.mk x * SeparationQuotient.mk (c • y) =
        SeparationQuotient.mk (x * (c • y)) := (SeparationQuotient.mk_mul _ _).symm
    have hm2 : SeparationQuotient.mk x * SeparationQuotient.mk y =
        SeparationQuotient.mk (x * y) := (SeparationQuotient.mk_mul _ _).symm
    have hsm2 : c • SeparationQuotient.mk (x * y) = SeparationQuotient.mk (c • (x * y)) :=
      (SeparationQuotient.mk_smul c (x * y)).symm
    change c • (SeparationQuotient.mk x * SeparationQuotient.mk y) =
      SeparationQuotient.mk x * (c • SeparationQuotient.mk y)
    rw [hm2, hsm2, hsm, hm1, mul_smul_comm]

noncomputable instance : CStarRing (MinPreTensor A B) where
  norm_mul_self_le q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    have hs : star (SeparationQuotient.mk x) = SeparationQuotient.mk (star x) :=
      SeparationQuotient.lift_mk _ x
    have hm : SeparationQuotient.mk (star x) * SeparationQuotient.mk x =
        SeparationQuotient.mk (star x * x) := (SeparationQuotient.mk_mul _ _).symm
    rw [hs, hm, SeparationQuotient.norm_mk, SeparationQuotient.norm_mk]
    let x' : A ⊗[ℂ] B := x
    change minSeminorm x' * minSeminorm x' ≤ minSeminorm (star x' * x')
    rw [← sq, ← Real.sq_sqrt (MinSeminormed.minSeminorm_nonneg (star x' * x'))]
    refine pow_le_pow_left₀ (MinSeminormed.minSeminorm_nonneg x') ?_ 2
    refine MinSeminormed.minSeminorm_le_of_all fun H K _ _ _ _ _ _ πA πB => ?_
    rw [← sq_le_sq₀ (ContinuousLinearMap.opNorm_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt (MinSeminormed.minSeminorm_nonneg _)]
    rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_def, ← map_star, ← map_mul]
    exact MinSeminormed.norm_tensorRep_le πA πB

end MinPreTensorInstance

/-- The completed minimal (spatial) C*-tensor product `A ⊗_min B`. -/
abbrev MinTensor (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :=
  UniformSpace.Completion (MinPreTensor A B)

section MinTensorInstance

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

open IsDenseInducing

private noncomputable def mulHomMinPre :
    MinPreTensor A B →+ MinPreTensor A B →+ MinTensor A B :=
  (AddMonoidHom.mul : MinPreTensor A B →+ MinPreTensor A B →+ MinPreTensor A B).compr₂
    Completion.toCompl

noncomputable instance : Mul (MinTensor A B) where
  mul := Function.curry <|
    ((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
      (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend
      (fun p => mulHomMinPre p.1 p.2)

instance : ContinuousMul (MinTensor A B) where
  continuous_mul := by
    have hcont : Continuous fun p : MinPreTensor A B × MinPreTensor A B =>
        mulHomMinPre p.1 p.2 :=
      (Completion.continuous_coe _).comp continuous_mul
    exact (Completion.isDenseInducing_toCompl (MinPreTensor A B)).extend_Z_bilin
      (Completion.isDenseInducing_toCompl (MinPreTensor A B)) hcont

noncomputable instance : Star (MinTensor A B) where
  star := Completion.map star

instance : ContinuousStar (MinTensor A B) where
  continuous_star := Completion.continuous_map

noncomputable instance : NonUnitalNormedRing (MinTensor A B) where
  __ := (inferInstance : NormedAddCommGroup (MinTensor A B))
  __ := (inferInstance : Mul (MinTensor A B))
  zero_mul a := by
    have hcont : Continuous fun p : MinPreTensor A B × MinPreTensor A B =>
        mulHomMinPre p.1 p.2 :=
      (Completion.continuous_coe _).comp continuous_mul
    have hcoe : ∀ x y : MinPreTensor A B,
        ((x * y : MinPreTensor A B) : MinTensor A B) =
          (x : MinTensor A B) * (y : MinTensor A B) := fun x y => by
      change (mulHomMinPre x y : MinTensor A B) =
        ((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
          (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend
          (fun p => mulHomMinPre p.1 p.2) (x, y)
      exact (((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
        (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend_eq hcont (x, y)).symm
    exact Completion.induction_on a (isClosed_eq (continuous_const.mul continuous_id) continuous_const)
      fun x => by rw [← Completion.coe_zero, ← hcoe, zero_mul]
  mul_zero a := by
    have hcont : Continuous fun p : MinPreTensor A B × MinPreTensor A B =>
        mulHomMinPre p.1 p.2 :=
      (Completion.continuous_coe _).comp continuous_mul
    have hcoe : ∀ x y : MinPreTensor A B,
        ((x * y : MinPreTensor A B) : MinTensor A B) =
          (x : MinTensor A B) * (y : MinTensor A B) := fun x y => by
      change (mulHomMinPre x y : MinTensor A B) =
        ((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
          (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend
          (fun p => mulHomMinPre p.1 p.2) (x, y)
      exact (((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
        (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend_eq hcont (x, y)).symm
    exact Completion.induction_on a (isClosed_eq (continuous_id.mul continuous_const) continuous_const)
      fun x => by rw [← Completion.coe_zero, ← hcoe, mul_zero]
  mul_assoc a b c := by
    have hcont : Continuous fun p : MinPreTensor A B × MinPreTensor A B =>
        mulHomMinPre p.1 p.2 :=
      (Completion.continuous_coe _).comp continuous_mul
    have hcoe : ∀ x y : MinPreTensor A B,
        ((x * y : MinPreTensor A B) : MinTensor A B) =
          (x : MinTensor A B) * (y : MinTensor A B) := fun x y => by
      change (mulHomMinPre x y : MinTensor A B) =
        ((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
          (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend
          (fun p => mulHomMinPre p.1 p.2) (x, y)
      exact (((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
        (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend_eq hcont (x, y)).symm
    exact Completion.induction_on₃ a b c
      (isClosed_eq
        ((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul (continuous_snd.comp continuous_snd))
        (continuous_fst.mul ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd))))
      fun x y z => by rw [← hcoe, ← hcoe, ← hcoe, ← hcoe, mul_assoc]
  left_distrib a b c := by
    have hcont : Continuous fun p : MinPreTensor A B × MinPreTensor A B =>
        mulHomMinPre p.1 p.2 :=
      (Completion.continuous_coe _).comp continuous_mul
    have hcoe : ∀ x y : MinPreTensor A B,
        ((x * y : MinPreTensor A B) : MinTensor A B) =
          (x : MinTensor A B) * (y : MinTensor A B) := fun x y => by
      change (mulHomMinPre x y : MinTensor A B) =
        ((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
          (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend
          (fun p => mulHomMinPre p.1 p.2) (x, y)
      exact (((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
        (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend_eq hcont (x, y)).symm
    exact Completion.induction_on₃ a b c
      (isClosed_eq
        (continuous_fst.mul ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd)))
        ((continuous_fst.mul (continuous_fst.comp continuous_snd)).add
          (continuous_fst.mul (continuous_snd.comp continuous_snd))))
      fun x y z => by
        rw [← Completion.coe_add, ← hcoe, ← hcoe, ← hcoe, ← Completion.coe_add, left_distrib]
  right_distrib a b c := by
    have hcont : Continuous fun p : MinPreTensor A B × MinPreTensor A B =>
        mulHomMinPre p.1 p.2 :=
      (Completion.continuous_coe _).comp continuous_mul
    have hcoe : ∀ x y : MinPreTensor A B,
        ((x * y : MinPreTensor A B) : MinTensor A B) =
          (x : MinTensor A B) * (y : MinTensor A B) := fun x y => by
      change (mulHomMinPre x y : MinTensor A B) =
        ((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
          (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend
          (fun p => mulHomMinPre p.1 p.2) (x, y)
      exact (((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
        (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend_eq hcont (x, y)).symm
    exact Completion.induction_on₃ a b c
      (isClosed_eq
        ((continuous_fst.add (continuous_fst.comp continuous_snd)).mul (continuous_snd.comp continuous_snd))
        ((continuous_fst.mul (continuous_snd.comp continuous_snd)).add
          ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd))))
      fun x y z => by
        rw [← Completion.coe_add, ← hcoe, ← hcoe, ← hcoe, ← Completion.coe_add, right_distrib]
  norm_mul_le a b := by
    have hcont : Continuous fun p : MinPreTensor A B × MinPreTensor A B =>
        mulHomMinPre p.1 p.2 :=
      (Completion.continuous_coe _).comp continuous_mul
    have hcoe : ∀ x y : MinPreTensor A B,
        ((x * y : MinPreTensor A B) : MinTensor A B) =
          (x : MinTensor A B) * (y : MinTensor A B) := fun x y => by
      change (mulHomMinPre x y : MinTensor A B) =
        ((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
          (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend
          (fun p => mulHomMinPre p.1 p.2) (x, y)
      exact (((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
        (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend_eq hcont (x, y)).symm
    exact Completion.induction_on₂ a b
      (isClosed_le (continuous_norm.comp continuous_mul)
        ((continuous_norm.comp continuous_fst).mul (continuous_norm.comp continuous_snd)))
      fun x y => by simpa only [← hcoe, Completion.norm_coe] using norm_mul_le x y

noncomputable instance : StarRing (MinTensor A B) where
  star_involutive a := by
    have hstar : ∀ x : MinPreTensor A B,
        ((star x : MinPreTensor A B) : MinTensor A B) = star (x : MinTensor A B) := fun x =>
      (Completion.map_coe (star_isometry (E := MinPreTensor A B)).uniformContinuous x).symm
    exact Completion.induction_on a (isClosed_eq (continuous_star.comp continuous_star) continuous_id)
      fun x => by rw [← hstar, ← hstar, star_star]
  star_mul a b := by
    have hcont : Continuous fun p : MinPreTensor A B × MinPreTensor A B =>
        mulHomMinPre p.1 p.2 :=
      (Completion.continuous_coe _).comp continuous_mul
    have hcoe : ∀ x y : MinPreTensor A B,
        ((x * y : MinPreTensor A B) : MinTensor A B) =
          (x : MinTensor A B) * (y : MinTensor A B) := fun x y => by
      change (mulHomMinPre x y : MinTensor A B) =
        ((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
          (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend
          (fun p => mulHomMinPre p.1 p.2) (x, y)
      exact (((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
        (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend_eq hcont (x, y)).symm
    have hstar : ∀ x : MinPreTensor A B,
        ((star x : MinPreTensor A B) : MinTensor A B) = star (x : MinTensor A B) := fun x =>
      (Completion.map_coe (star_isometry (E := MinPreTensor A B)).uniformContinuous x).symm
    exact Completion.induction_on₂ a b
      (isClosed_eq (continuous_star.comp continuous_mul)
        ((continuous_star.comp continuous_snd).mul (continuous_star.comp continuous_fst)))
      fun x y => by rw [← hcoe, ← hstar, ← hstar, ← hstar, ← hcoe, star_mul]
  star_add a b := by
    have hstar : ∀ x : MinPreTensor A B,
        ((star x : MinPreTensor A B) : MinTensor A B) = star (x : MinTensor A B) := fun x =>
      (Completion.map_coe (star_isometry (E := MinPreTensor A B)).uniformContinuous x).symm
    exact Completion.induction_on₂ a b
      (isClosed_eq (continuous_star.comp continuous_add)
        ((continuous_star.comp continuous_fst).add (continuous_star.comp continuous_snd)))
      fun x y => by rw [← Completion.coe_add, ← hstar, ← hstar, ← hstar, ← Completion.coe_add, star_add]

noncomputable instance : IsScalarTower ℂ (MinTensor A B) (MinTensor A B) where
  smul_assoc c a b := by
    have hcont : Continuous fun p : MinPreTensor A B × MinPreTensor A B =>
        mulHomMinPre p.1 p.2 :=
      (Completion.continuous_coe _).comp continuous_mul
    have hcoe : ∀ x y : MinPreTensor A B,
        ((x * y : MinPreTensor A B) : MinTensor A B) =
          (x : MinTensor A B) * (y : MinTensor A B) := fun x y => by
      change (mulHomMinPre x y : MinTensor A B) =
        ((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
          (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend
          (fun p => mulHomMinPre p.1 p.2) (x, y)
      exact (((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
        (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend_eq hcont (x, y)).symm
    exact Completion.induction_on₂ a b
      (isClosed_eq
        (Continuous.mul ((continuous_const_smul c).comp continuous_fst) continuous_snd)
        ((continuous_const_smul c).comp continuous_mul))
      fun x y => by
        change (c • (x : MinTensor A B)) * (y : MinTensor A B) =
          c • ((x : MinTensor A B) * (y : MinTensor A B))
        rw [← Completion.coe_smul, ← hcoe, ← hcoe, ← Completion.coe_smul, smul_mul_assoc]

noncomputable instance : SMulCommClass ℂ (MinTensor A B) (MinTensor A B) where
  smul_comm c a b := by
    have hcont : Continuous fun p : MinPreTensor A B × MinPreTensor A B =>
        mulHomMinPre p.1 p.2 :=
      (Completion.continuous_coe _).comp continuous_mul
    have hcoe : ∀ x y : MinPreTensor A B,
        ((x * y : MinPreTensor A B) : MinTensor A B) =
          (x : MinTensor A B) * (y : MinTensor A B) := fun x y => by
      change (mulHomMinPre x y : MinTensor A B) =
        ((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
          (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend
          (fun p => mulHomMinPre p.1 p.2) (x, y)
      exact (((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
        (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend_eq hcont (x, y)).symm
    exact Completion.induction_on₂ a b
      (isClosed_eq
        ((continuous_const_smul c).comp continuous_mul)
        (Continuous.mul continuous_fst ((continuous_const_smul c).comp continuous_snd)))
      fun x y => by
        change c • ((x : MinTensor A B) * (y : MinTensor A B)) =
          (x : MinTensor A B) * (c • (y : MinTensor A B))
        rw [← Completion.coe_smul, ← hcoe, ← hcoe, ← Completion.coe_smul, mul_smul_comm]

noncomputable instance : StarModule ℂ (MinTensor A B) where
  star_smul c a := by
    have hstar : ∀ x : MinPreTensor A B,
        ((star x : MinPreTensor A B) : MinTensor A B) = star (x : MinTensor A B) := fun x =>
      (Completion.map_coe (star_isometry (E := MinPreTensor A B)).uniformContinuous x).symm
    exact Completion.induction_on a
      (isClosed_eq (continuous_star.comp (continuous_const_smul c))
        ((continuous_const_smul (star c)).comp continuous_star))
      fun x => by
        rw [← Completion.coe_smul, ← hstar, ← hstar, ← Completion.coe_smul, star_smul]

noncomputable instance : CStarRing (MinTensor A B) where
  norm_mul_self_le a := by
    have hcont : Continuous fun p : MinPreTensor A B × MinPreTensor A B =>
        mulHomMinPre p.1 p.2 :=
      (Completion.continuous_coe _).comp continuous_mul
    have hcoe : ∀ x y : MinPreTensor A B,
        ((x * y : MinPreTensor A B) : MinTensor A B) =
          (x : MinTensor A B) * (y : MinTensor A B) := fun x y => by
      change (mulHomMinPre x y : MinTensor A B) =
        ((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
          (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend
          (fun p => mulHomMinPre p.1 p.2) (x, y)
      exact (((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
        (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend_eq hcont (x, y)).symm
    have hstar : ∀ x : MinPreTensor A B,
        ((star x : MinPreTensor A B) : MinTensor A B) = star (x : MinTensor A B) := fun x =>
      (Completion.map_coe (star_isometry (E := MinPreTensor A B)).uniformContinuous x).symm
    exact Completion.induction_on a
      (isClosed_le ((continuous_norm.comp continuous_id).mul (continuous_norm.comp continuous_id))
        (continuous_norm.comp (continuous_star.mul continuous_id)))
      fun x => by simpa only [← hstar, ← hcoe, Completion.norm_coe] using
        CStarRing.norm_mul_self_le x

noncomputable instance : NonUnitalCStarAlgebra (MinTensor A B) where

/-- Canonical *-homomorphism from `A ⊗[ℂ] B` to `MinTensor A B`. -/
noncomputable def toMinTensor : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] MinTensor A B where
  toFun u := ((SeparationQuotient.mk (u : MinSeminormed A B) : MinPreTensor A B) : MinTensor A B)
  map_zero' := by
    have h0 : (SeparationQuotient.mk (0 : MinSeminormed A B) : MinPreTensor A B) = 0 :=
      SeparationQuotient.mk_zero
    change ((SeparationQuotient.mk (0 : MinSeminormed A B) : MinPreTensor A B) : MinTensor A B) = 0
    rw [h0, Completion.coe_zero]
  map_add' x y := by
    let x' : MinSeminormed A B := x
    let y' : MinSeminormed A B := y
    have ha : (SeparationQuotient.mk (x' + y') : MinPreTensor A B) =
        (SeparationQuotient.mk x' : MinPreTensor A B) +
          (SeparationQuotient.mk y' : MinPreTensor A B) :=
      SeparationQuotient.mk_add x' y'
    change ((SeparationQuotient.mk (x' + y') : MinPreTensor A B) : MinTensor A B) =
      ((SeparationQuotient.mk x' : MinPreTensor A B) : MinTensor A B) +
        ((SeparationQuotient.mk y' : MinPreTensor A B) : MinTensor A B)
    rw [ha, Completion.coe_add]
  map_mul' x y := by
    have hcont : Continuous fun p : MinPreTensor A B × MinPreTensor A B =>
        mulHomMinPre p.1 p.2 :=
      (Completion.continuous_coe _).comp continuous_mul
    have hcoe : ∀ p q : MinPreTensor A B,
        ((p * q : MinPreTensor A B) : MinTensor A B) =
          (p : MinTensor A B) * (q : MinTensor A B) := fun p q => by
      change (mulHomMinPre p q : MinTensor A B) =
        ((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
          (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend
          (fun p => mulHomMinPre p.1 p.2) (p, q)
      exact (((Completion.isDenseInducing_toCompl (MinPreTensor A B)).prodMap
        (Completion.isDenseInducing_toCompl (MinPreTensor A B))).extend_eq hcont (p, q)).symm
    let x' : MinSeminormed A B := x
    let y' : MinSeminormed A B := y
    have hm : (SeparationQuotient.mk (x' * y') : MinPreTensor A B) =
        (SeparationQuotient.mk x' : MinPreTensor A B) *
          (SeparationQuotient.mk y' : MinPreTensor A B) :=
      SeparationQuotient.mk_mul x' y'
    change ((SeparationQuotient.mk (x' * y') : MinPreTensor A B) : MinTensor A B) =
      ((SeparationQuotient.mk x' : MinPreTensor A B) : MinTensor A B) *
        ((SeparationQuotient.mk y' : MinPreTensor A B) : MinTensor A B)
    rw [hm, hcoe]
  map_smul' c x := by
    let x' : MinSeminormed A B := x
    have hs : (SeparationQuotient.mk (c • x') : MinPreTensor A B) =
        c • (SeparationQuotient.mk x' : MinPreTensor A B) :=
      SeparationQuotient.mk_smul c x'
    change ((SeparationQuotient.mk (c • x') : MinPreTensor A B) : MinTensor A B) =
      c • ((SeparationQuotient.mk x' : MinPreTensor A B) : MinTensor A B)
    rw [hs, Completion.coe_smul]
  map_star' x := by
    let x' : MinSeminormed A B := x
    have hst : (SeparationQuotient.mk (star x') : MinPreTensor A B) =
        star (SeparationQuotient.mk x' : MinPreTensor A B) :=
      (SeparationQuotient.lift_mk
        (f := fun w : MinSeminormed A B => (SeparationQuotient.mk (star w) : MinPreTensor A B))
        _ x').symm
    have hstar : ∀ p : MinPreTensor A B,
        ((star p : MinPreTensor A B) : MinTensor A B) = star (p : MinTensor A B) := fun p =>
      (Completion.map_coe (star_isometry (E := MinPreTensor A B)).uniformContinuous p).symm
    change ((SeparationQuotient.mk (star x') : MinPreTensor A B) : MinTensor A B) =
      star ((SeparationQuotient.mk x' : MinPreTensor A B) : MinTensor A B)
    rw [hst, hstar]

end MinTensorInstance

end MinimalTensorProduct

/-- MathOverflow 447358:
1. Any C*-seminorm `N` on `A ⊗[ℂ] B` strictly positive on all nonzero elementary tensors
   dominates `minSeminorm` (and is hence a norm).
2. Every nonzero closed two-sided ideal `I` of `MinTensor A B` contains a nonzero elementary
   tensor `toMinTensor (a ⊗ₜ[ℂ] b)`. -/
theorem main :
    (∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
      (N : Seminorm ℂ (A ⊗[ℂ] B)),
      IsCStarSeminorm N →
      (∀ a : A, ∀ b : B, a ≠ 0 → b ≠ 0 → 0 < N (a ⊗ₜ[ℂ] b)) →
      ∀ u : A ⊗[ℂ] B, minSeminorm u ≤ N u ∧ (N u = 0 → u = 0)) ∧
    (∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
      (I : Submodule ℂ (MinTensor A B)),
      IsClosed (I : Set (MinTensor A B)) →
      (∀ x : MinTensor A B, ∀ y ∈ I, x * y ∈ I ∧ y * x ∈ I) →
      I ≠ ⊥ →
      ∃ (a : A) (b : B), a ≠ 0 ∧ b ≠ 0 ∧ toMinTensor (a ⊗ₜ[ℂ] b) ∈ I) := by
  sorry

end OMA.S_mo_447358
