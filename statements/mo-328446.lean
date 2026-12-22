import Mathlib

open scoped TensorProduct
open CategoryTheory

namespace OMA.S_mo_328446

/-- The target counit map `ε_t(x) = ε(1_(1) * x) • 1_(2)` of a coalgebra-algebra. -/
noncomputable def targetCounit (R : Type*) {A : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A] : A →ₗ[R] A where
  toFun x :=
    TensorProduct.lid R A
      (((Coalgebra.counit (R := R) ∘ₗ LinearMap.mulRight R x).rTensor A)
        (Coalgebra.comul (R := R) (1 : A)))
  map_add' x y := by
    have hmul : LinearMap.mulRight R (x + y) = LinearMap.mulRight R x + LinearMap.mulRight R y := by
      ext a; exact mul_add a x y
    have hcomp : Coalgebra.counit (R := R) ∘ₗ (LinearMap.mulRight R x + LinearMap.mulRight R y) =
        Coalgebra.counit (R := R) ∘ₗ LinearMap.mulRight R x +
        Coalgebra.counit (R := R) ∘ₗ LinearMap.mulRight R y := by
      ext a; simp
    rw [hmul, hcomp, LinearMap.rTensor_add, LinearMap.add_apply, map_add]
  map_smul' r x := by
    have hmul : LinearMap.mulRight R (r • x) = r • LinearMap.mulRight R x := by
      ext a; exact mul_smul_comm r a x
    have hcomp : Coalgebra.counit (R := R) ∘ₗ (r • LinearMap.mulRight R x) =
        r • (Coalgebra.counit (R := R) ∘ₗ LinearMap.mulRight R x) := by
      ext a; simp
    rw [hmul, hcomp, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- The source counit map `ε_s(x) = 1_(1) • ε(x * 1_(2))` of a coalgebra-algebra. -/
noncomputable def sourceCounit (R : Type*) {A : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A] : A →ₗ[R] A where
  toFun x :=
    TensorProduct.rid R A
      (((Coalgebra.counit (R := R) ∘ₗ LinearMap.mulLeft R x).lTensor A)
        (Coalgebra.comul (R := R) (1 : A)))
  map_add' x y := by
    have hmul : LinearMap.mulLeft R (x + y) = LinearMap.mulLeft R x + LinearMap.mulLeft R y := by
      ext a; exact add_mul x y a
    have hcomp : Coalgebra.counit (R := R) ∘ₗ (LinearMap.mulLeft R x + LinearMap.mulLeft R y) =
        Coalgebra.counit (R := R) ∘ₗ LinearMap.mulLeft R x +
        Coalgebra.counit (R := R) ∘ₗ LinearMap.mulLeft R y := by
      ext a; simp
    rw [hmul, hcomp, LinearMap.lTensor_add, LinearMap.add_apply, map_add]
  map_smul' r x := by
    have hmul : LinearMap.mulLeft R (r • x) = r • LinearMap.mulLeft R x := by
      ext a; exact smul_mul_assoc r x a
    have hcomp : Coalgebra.counit (R := R) ∘ₗ (r • LinearMap.mulLeft R x) =
        r • (Coalgebra.counit (R := R) ∘ₗ LinearMap.mulLeft R x) := by
      ext a; simp
    rw [hmul, hcomp, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- The bar-target counit map `ε̄_t(x) = 1_(1) • ε(1_(2) * x)`, agreeing with `S⁻¹` on `A_t`. -/
noncomputable def targetCounitBar (R : Type*) {A : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A] : A →ₗ[R] A where
  toFun x :=
    TensorProduct.rid R A
      (((Coalgebra.counit (R := R) ∘ₗ LinearMap.mulRight R x).lTensor A)
        (Coalgebra.comul (R := R) (1 : A)))
  map_add' x y := by
    have hmul : LinearMap.mulRight R (x + y) = LinearMap.mulRight R x + LinearMap.mulRight R y := by
      ext a; exact mul_add a x y
    have hcomp : Coalgebra.counit (R := R) ∘ₗ (LinearMap.mulRight R x + LinearMap.mulRight R y) =
        Coalgebra.counit (R := R) ∘ₗ LinearMap.mulRight R x +
        Coalgebra.counit (R := R) ∘ₗ LinearMap.mulRight R y := by
      ext a; simp
    rw [hmul, hcomp, LinearMap.lTensor_add, LinearMap.add_apply, map_add]
  map_smul' r x := by
    have hmul : LinearMap.mulRight R (r • x) = r • LinearMap.mulRight R x := by
      ext a; exact mul_smul_comm r a x
    have hcomp : Coalgebra.counit (R := R) ∘ₗ (r • LinearMap.mulRight R x) =
        r • (Coalgebra.counit (R := R) ∘ₗ LinearMap.mulRight R x) := by
      ext a; simp
    rw [hmul, hcomp, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- A weak Hopf algebra over a commutative semiring `R` in the sense of Bohm, Nill, and Szlachanyi
(1999): an `R`-algebra and `R`-coalgebra with multiplicative comultiplication, weakly
comultiplicative unit, weakly multiplicative counit, and antipode `S`. -/
class WeakHopfAlgebra (R : Type*) (A : Type*)
    [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A] where
  antipode : A →ₗ[R] A
  comul_mul : ∀ x y : A,
    Coalgebra.comul (R := R) (x * y) =
      Coalgebra.comul (R := R) x * Coalgebra.comul (R := R) y
  comul_one_mul_left :
    (Coalgebra.comul (R := R)).rTensor A (Coalgebra.comul (R := R) (1 : A)) =
      (Coalgebra.comul (R := R) (1 : A) ⊗ₜ[R] (1 : A)) *
        (TensorProduct.assoc R A A A).symm ((1 : A) ⊗ₜ[R] Coalgebra.comul (R := R) (1 : A))
  comul_one_mul_right :
    (Coalgebra.comul (R := R)).rTensor A (Coalgebra.comul (R := R) (1 : A)) =
      (TensorProduct.assoc R A A A).symm ((1 : A) ⊗ₜ[R] Coalgebra.comul (R := R) (1 : A)) *
        (Coalgebra.comul (R := R) (1 : A) ⊗ₜ[R] (1 : A))
  counit_mul_left : ∀ x y z : A,
    Coalgebra.counit (R := R) (x * y * z) =
      TensorProduct.lift
        ((LinearMap.mul R R).compl₁₂
          (Coalgebra.counit (R := R) ∘ₗ LinearMap.mulLeft R x)
          (Coalgebra.counit (R := R) ∘ₗ LinearMap.mulRight R z))
        (Coalgebra.comul (R := R) y)
  counit_mul_right : ∀ x y z : A,
    Coalgebra.counit (R := R) (x * y * z) =
      TensorProduct.lift
        ((LinearMap.mul R R).compl₁₂
          (Coalgebra.counit (R := R) ∘ₗ LinearMap.mulLeft R x)
          (Coalgebra.counit (R := R) ∘ₗ LinearMap.mulRight R z))
        (TensorProduct.comm R A A (Coalgebra.comul (R := R) y))
  mul_id_antipode_comul : ∀ x : A,
    LinearMap.mul' R A (antipode.lTensor A (Coalgebra.comul (R := R) x)) = targetCounit R x
  mul_antipode_id_comul : ∀ x : A,
    LinearMap.mul' R A (antipode.rTensor A (Coalgebra.comul (R := R) x)) = sourceCounit R x
  antipode_conv : ∀ x : A,
    LinearMap.mul' R A
      ((LinearMap.mul' R A ∘ₗ antipode.rTensor A).rTensor A
        (antipode.lTensor (A ⊗[R] A)
          ((Coalgebra.comul (R := R)).rTensor A (Coalgebra.comul (R := R) x)))) =
      antipode x

/-- Every ordinary Hopf algebra is canonically a weak Hopf algebra. -/
noncomputable instance instWeakHopfAlgebraOfHopfAlgebra (R : Type*) (A : Type*)
    [CommSemiring R] [Semiring A] [HopfAlgebra R A] : WeakHopfAlgebra R A where
  antipode := HopfAlgebra.antipode R
  comul_mul x y := Bialgebra.comul_mul x y
  comul_one_mul_left := by
    simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  comul_one_mul_right := by
    simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  counit_mul_left x y z := by
    have hmap :
        TensorProduct.lift
          ((LinearMap.mul R R).compl₁₂
            (Coalgebra.counit (R := R) ∘ₗ LinearMap.mulLeft R x)
            (Coalgebra.counit (R := R) ∘ₗ LinearMap.mulRight R z)) =
        (Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) z) •
          (LinearMap.mul' R R ∘ₗ (Coalgebra.counit (R := R)).lTensor R ∘ₗ
            (Coalgebra.counit (R := R)).rTensor A) := by
      ext a b
      simp [Bialgebra.counit_mul]
      ring
    rw [hmap, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    have h1 := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := R) (A := A)) y
    simp only [LinearMap.comp_apply] at h1
    rw [h1]
    simp [smul_eq_mul, Bialgebra.counit_mul]
    ring
  counit_mul_right x y z := by
    have hmap :
        TensorProduct.lift
          ((LinearMap.mul R R).compl₁₂
            (Coalgebra.counit (R := R) ∘ₗ LinearMap.mulLeft R x)
            (Coalgebra.counit (R := R) ∘ₗ LinearMap.mulRight R z)) ∘ₗ
          (TensorProduct.comm R A A).toLinearMap =
        (Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) z) •
          (LinearMap.mul' R R ∘ₗ (Coalgebra.counit (R := R)).lTensor R ∘ₗ
            (Coalgebra.counit (R := R)).rTensor A) := by
      ext a b
      simp [Bialgebra.counit_mul]
      ring
    have happly := LinearMap.congr_fun hmap (Coalgebra.comul (R := R) y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at happly
    rw [happly, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    have h1 := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := R) (A := A)) y
    simp only [LinearMap.comp_apply] at h1
    rw [h1]
    simp [smul_eq_mul, Bialgebra.counit_mul]
    ring
  mul_id_antipode_comul x := by
    rw [HopfAlgebra.mul_antipode_lTensor_comul_apply]
    simp [targetCounit, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      Algebra.algebraMap_eq_smul_one]
  mul_antipode_id_comul x := by
    rw [HopfAlgebra.mul_antipode_rTensor_comul_apply]
    simp [sourceCounit, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      Algebra.algebraMap_eq_smul_one]
  antipode_conv x := by
    have hcomm :
        (LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R).rTensor A).rTensor A ∘ₗ
          (HopfAlgebra.antipode R).lTensor (A ⊗[R] A) =
        (HopfAlgebra.antipode R).lTensor A ∘ₗ
          (LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R).rTensor A).rTensor A := by
      ext a b c; simp
    have h1 := LinearMap.congr_fun hcomm
      ((Coalgebra.comul (R := R)).rTensor A (Coalgebra.comul (R := R) x))
    simp only [LinearMap.comp_apply] at h1
    rw [h1]
    have h2 :
        (LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R).rTensor A).rTensor A
          ((Coalgebra.comul (R := R)).rTensor A (Coalgebra.comul (R := R) x)) =
        ((Algebra.linearMap R A ∘ₗ Coalgebra.counit (R := R) (A := A)).rTensor A)
          (Coalgebra.comul (R := R) x) := by
      have hmul :
          LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R).rTensor A ∘ₗ Coalgebra.comul (R := R) =
            Algebra.linearMap R A ∘ₗ Coalgebra.counit (R := R) :=
        HopfAlgebra.mul_antipode_rTensor_comul
      have hstep :
          (LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R).rTensor A).rTensor A ∘ₗ
            (Coalgebra.comul (R := R)).rTensor A =
          (Algebra.linearMap R A ∘ₗ Coalgebra.counit (R := R)).rTensor A := by
        rw [← LinearMap.rTensor_comp, LinearMap.comp_assoc, hmul]
      exact LinearMap.congr_fun hstep (Coalgebra.comul (R := R) x)
    rw [h2]
    have h3 :
        LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R).lTensor A ∘ₗ
          (Algebra.linearMap R A ∘ₗ Coalgebra.counit (R := R) (A := A)).rTensor A =
        HopfAlgebra.antipode R ∘ₗ (TensorProduct.lid R A).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R) (A := A)).rTensor A := by
      ext a b
      simp [← Algebra.smul_def]
    have h4 := LinearMap.congr_fun h3 (Coalgebra.comul (R := R) x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h4
    rw [h4]
    have h5 := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := R) (A := A)) x
    simp only [LinearMap.comp_apply] at h5
    rw [h5]
    simp

/-- Internal bundle of basic weak-Hopf identities used to construct `MonoidalCategory (FdRep A)`. -/
structure WeakHopfCore1 (A : Type) [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A] :
    Type where
  targetCounit_one : targetCounit ℂ (1 : A) = 1
  targetCounit_mul_targetCounit : ∀ a b : A,
    targetCounit ℂ (a * targetCounit ℂ b) = targetCounit ℂ (a * b)
  targetCounitBar_targetCounit : ∀ a : A,
    targetCounitBar ℂ (targetCounit ℂ a) = targetCounitBar ℂ a
  comul_targetCounit_right : ∀ w : A,
    Coalgebra.comul (R := ℂ) (targetCounit ℂ w) =
      Coalgebra.comul (R := ℂ) (1 : A) * (targetCounit ℂ w ⊗ₜ[ℂ] (1 : A))
  comul_targetCounit_left : ∀ w : A,
    Coalgebra.comul (R := ℂ) (targetCounit ℂ w) =
      (targetCounit ℂ w ⊗ₜ[ℂ] (1 : A)) * Coalgebra.comul (R := ℂ) (1 : A)
  targetCounit_lTensor_comul_one :
    (targetCounit ℂ).lTensor A (Coalgebra.comul (R := ℂ) (1 : A)) =
      Coalgebra.comul (R := ℂ) (1 : A)
  targetCounit_mul_mem : ∀ u v : A,
    targetCounit ℂ (targetCounit ℂ u * targetCounit ℂ v) =
      targetCounit ℂ u * targetCounit ℂ v
  mul_targetCounit_comul : ∀ h : A,
    LinearMap.mul' ℂ A ((targetCounit ℂ).rTensor A (Coalgebra.comul (R := ℂ) h)) = h
  mul_targetCounit_mul_comul : ∀ h w : A,
    LinearMap.mul' ℂ A (((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).rTensor A)
      (Coalgebra.comul (R := ℂ) h)) = h * targetCounit ℂ w
  mul_targetCounitBar_eq : ∀ h w : A,
    h * targetCounitBar ℂ w =
      TensorProduct.rid ℂ A
        (((Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ w).lTensor A)
          (Coalgebra.comul (R := ℂ) h))
  mul_targetCounitBar_comul : ∀ h w : A,
    LinearMap.mul' ℂ A
      (TensorProduct.comm ℂ A A
        (((targetCounitBar ℂ ∘ₗ targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A)
          (Coalgebra.comul (R := ℂ) h))) =
      h * targetCounitBar ℂ (targetCounit ℂ w)

noncomputable def weakHopfCore1 (A : Type) [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    [WeakHopfAlgebra ℂ A] : WeakHopfCore1 A := by
  let r := Coalgebra.Repr.arbitrary ℂ (1 : A)
  have htc : ∀ x : A,
      targetCounit ℂ x = ∑ i ∈ r.index, Coalgebra.counit (R := ℂ) (r.left i * x) • r.right i := by
    intro x
    change TensorProduct.lid ℂ A
      (((Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ x).rTensor A)
        (Coalgebra.comul (R := ℂ) (1 : A))) = _
    rw [← r.eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have htcb : ∀ x : A,
      targetCounitBar ℂ x = ∑ i ∈ r.index, Coalgebra.counit (R := ℂ) (r.right i * x) • r.left i := by
    intro x
    change TensorProduct.rid ℂ A
      (((Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ x).lTensor A)
        (Coalgebra.comul (R := ℂ) (1 : A))) = _
    rw [← r.eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hcmr : ∀ x z : A,
      Coalgebra.counit (R := ℂ) (x * z) =
        ∑ j ∈ r.index, Coalgebra.counit (R := ℂ) (x * r.right j) *
          Coalgebra.counit (R := ℂ) (r.left j * z) := by
    intro x z
    have h := WeakHopfAlgebra.counit_mul_right (R := ℂ) x (1 : A) z
    rw [mul_one, ← r.eq, map_sum, map_sum] at h
    simpa using h
  have hcml : ∀ x z : A,
      Coalgebra.counit (R := ℂ) (x * z) =
        ∑ j ∈ r.index, Coalgebra.counit (R := ℂ) (x * r.left j) *
          Coalgebra.counit (R := ℂ) (r.right j * z) := by
    intro x z
    have h := WeakHopfAlgebra.counit_mul_left (R := ℂ) x (1 : A) z
    rw [mul_one, ← r.eq, map_sum] at h
    simpa using h
  have hlcounit : ∀ a : A,
      TensorProduct.lid ℂ A ((Coalgebra.counit (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) a)) = a := by
    intro a
    have h := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := ℂ) (A := A)) a
    simp only [LinearMap.comp_apply] at h
    rw [h]; simp
  have hrcounit : ∀ a : A,
      TensorProduct.rid ℂ A ((Coalgebra.counit (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) a)) = a := by
    intro a
    have h := LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := ℂ) (A := A)) a
    simp only [LinearMap.comp_apply] at h
    rw [h]; simp
  have htarget_one : targetCounit ℂ (1 : A) = 1 := by
    have h1 : (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ (1 : A)) = Coalgebra.counit (R := ℂ) := by
      ext a; simp
    change TensorProduct.lid ℂ A
      (((Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ (1 : A)).rTensor A)
        (Coalgebra.comul (R := ℂ) (1 : A))) = 1
    rw [h1]
    exact hlcounit 1
  have htarget_mul : ∀ a b : A,
      targetCounit ℂ (a * targetCounit ℂ b) = targetCounit ℂ (a * b) := by
    intro a b
    rw [htc (a * targetCounit ℂ b), htc (a * b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [htc b, Finset.mul_sum, Finset.mul_sum, map_sum]
    simp_rw [mul_smul_comm, map_smul, smul_eq_mul,
      mul_comm (Coalgebra.counit (R := ℂ) (r.left _ * b)), ← mul_assoc]
    exact (hcmr (r.left i * a) b).symm
  have htcb_tc : ∀ a : A, targetCounitBar ℂ (targetCounit ℂ a) = targetCounitBar ℂ a := by
    intro a
    rw [htcb (targetCounit ℂ a), htcb a]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [htc a, Finset.mul_sum, map_sum]
    simp_rw [mul_smul_comm, map_smul, smul_eq_mul,
      mul_comm (Coalgebra.counit (R := ℂ) (r.left _ * a))]
    exact (hcmr (r.right i) a).symm
  have hprod_R :
      (TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)) *
        (Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A)) =
      ∑ i ∈ r.index, ∑ j ∈ r.index,
        (r.left j ⊗ₜ[ℂ] (r.left i * r.right j)) ⊗ₜ[ℂ] r.right i := by
    rw [← r.eq, TensorProduct.tmul_sum, map_sum, TensorProduct.sum_tmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hprod_L :
      (Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A)) *
        (TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)) =
      ∑ i ∈ r.index, ∑ j ∈ r.index,
        (r.left i ⊗ₜ[ℂ] (r.right i * r.left j)) ⊗ₜ[ℂ] r.right j := by
    rw [← r.eq, TensorProduct.tmul_sum, map_sum, TensorProduct.sum_tmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hcomul_one_R :
      (Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) (1 : A)) =
        (TensorProduct.assoc ℂ A A A)
          ((Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A)) *
            (TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A))) := by
    rw [← Coalgebra.coassoc_apply, WeakHopfAlgebra.comul_one_mul_left]
  have hcomul_one_R2 :
      (Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) (1 : A)) =
        (TensorProduct.assoc ℂ A A A)
          ((TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)) *
            (Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A))) := by
    rw [← Coalgebra.coassoc_apply, WeakHopfAlgebra.comul_one_mul_right]
  have hcomul_tc_right : ∀ w : A,
      Coalgebra.comul (R := ℂ) (targetCounit ℂ w) =
        Coalgebra.comul (R := ℂ) (1 : A) * (targetCounit ℂ w ⊗ₜ[ℂ] (1 : A)) := by
    intro w
    let F : A ⊗[ℂ] (A ⊗[ℂ] A) →ₗ[ℂ] A ⊗[ℂ] A :=
      (TensorProduct.lid ℂ (A ⊗[ℂ] A)).toLinearMap ∘ₗ
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ w).rTensor (A ⊗[ℂ] A)
    have hL : F ((Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) (1 : A))) =
        Coalgebra.comul (R := ℂ) (targetCounit ℂ w) := by
      rw [← r.eq, map_sum, map_sum, htc w, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [F]
    have hR : F (TensorProduct.assoc ℂ A A A
        ((TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)) *
          (Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A)))) =
        Coalgebra.comul (R := ℂ) (1 : A) * (targetCounit ℂ w ⊗ₜ[ℂ] (1 : A)) := by
      rw [hprod_R, map_sum, map_sum]
      simp_rw [map_sum]
      rw [htc w, TensorProduct.sum_tmul, ← r.eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [F, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul']
    rw [← hL, ← hR, hcomul_one_R2]
  have hcomul_tc_left : ∀ w : A,
      Coalgebra.comul (R := ℂ) (targetCounit ℂ w) =
        (targetCounit ℂ w ⊗ₜ[ℂ] (1 : A)) * Coalgebra.comul (R := ℂ) (1 : A) := by
    intro w
    let F : A ⊗[ℂ] (A ⊗[ℂ] A) →ₗ[ℂ] A ⊗[ℂ] A :=
      (TensorProduct.lid ℂ (A ⊗[ℂ] A)).toLinearMap ∘ₗ
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ w).rTensor (A ⊗[ℂ] A)
    have hL : F ((Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) (1 : A))) =
        Coalgebra.comul (R := ℂ) (targetCounit ℂ w) := by
      rw [← r.eq, map_sum, map_sum, htc w, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [F]
    have hR : F (TensorProduct.assoc ℂ A A A
        ((Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A)) *
          (TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)))) =
        (targetCounit ℂ w ⊗ₜ[ℂ] (1 : A)) * Coalgebra.comul (R := ℂ) (1 : A) := by
      rw [hprod_L, map_sum, map_sum]
      simp_rw [map_sum]
      rw [htc w, TensorProduct.sum_tmul, ← r.eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [F, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul']
    rw [← hL, ← hR, hcomul_one_R]
  have htc_comul1 : (targetCounit ℂ).lTensor A (Coalgebra.comul (R := ℂ) (1 : A)) =
      Coalgebra.comul (R := ℂ) (1 : A) := by
    let M : A ⊗[ℂ] (A ⊗[ℂ] A) →ₗ[ℂ] A ⊗[ℂ] A :=
      ((TensorProduct.lid ℂ A).toLinearMap ∘ₗ (Coalgebra.counit (R := ℂ)).rTensor A).lTensor A
    have hML : M ((Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) (1 : A))) =
        Coalgebra.comul (R := ℂ) (1 : A) := by
      rw [← r.eq, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change r.left i ⊗ₜ[ℂ] TensorProduct.lid ℂ A
        ((Coalgebra.counit (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (r.right i))) = _
      rw [hlcounit]
    have hMR : M (TensorProduct.assoc ℂ A A A
        ((TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)) *
          (Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A)))) =
        (targetCounit ℂ).lTensor A (Coalgebra.comul (R := ℂ) (1 : A)) := by
      rw [hprod_R, map_sum, map_sum]
      simp_rw [map_sum]
      rw [Finset.sum_comm, ← r.eq, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.lTensor_tmul, htc (r.right j), TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [M, TensorProduct.tmul_smul]
    rw [← hMR, ← hcomul_one_R2, hML]
  have htc_mul_mem : ∀ u v : A,
      targetCounit ℂ (targetCounit ℂ u * targetCounit ℂ v) =
        targetCounit ℂ u * targetCounit ℂ v := by
    intro u v
    have hcomul_prod :
        Coalgebra.comul (R := ℂ) (targetCounit ℂ u * targetCounit ℂ v) =
        Coalgebra.comul (R := ℂ) (1 : A) * ((targetCounit ℂ u * targetCounit ℂ v) ⊗ₜ[ℂ] (1 : A)) := by
      rw [WeakHopfAlgebra.comul_mul, hcomul_tc_right u, hcomul_tc_right v]
      have hcomm :
          (targetCounit ℂ u ⊗ₜ[ℂ] (1 : A)) * Coalgebra.comul (R := ℂ) (1 : A) =
          Coalgebra.comul (R := ℂ) (1 : A) * (targetCounit ℂ u ⊗ₜ[ℂ] (1 : A)) := by
        rw [← hcomul_tc_left u, hcomul_tc_right u]
      have h1 :
          Coalgebra.comul (R := ℂ) (1 : A) * (targetCounit ℂ u ⊗ₜ[ℂ] (1 : A)) *
            (Coalgebra.comul (R := ℂ) (1 : A) * (targetCounit ℂ v ⊗ₜ[ℂ] (1 : A))) =
          (Coalgebra.comul (R := ℂ) (1 : A) * Coalgebra.comul (R := ℂ) (1 : A)) *
            ((targetCounit ℂ u ⊗ₜ[ℂ] (1 : A)) * (targetCounit ℂ v ⊗ₜ[ℂ] (1 : A))) := by
        calc _ = Coalgebra.comul (R := ℂ) (1 : A) *
                ((targetCounit ℂ u ⊗ₜ[ℂ] (1 : A)) * Coalgebra.comul (R := ℂ) (1 : A)) *
                (targetCounit ℂ v ⊗ₜ[ℂ] (1 : A)) := by simp only [mul_assoc]
          _ = Coalgebra.comul (R := ℂ) (1 : A) *
                (Coalgebra.comul (R := ℂ) (1 : A) * (targetCounit ℂ u ⊗ₜ[ℂ] (1 : A))) *
                (targetCounit ℂ v ⊗ₜ[ℂ] (1 : A)) := by rw [hcomm]
          _ = _ := by simp only [mul_assoc]
      rw [h1, ← WeakHopfAlgebra.comul_mul, mul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have h1 := congr_arg ((TensorProduct.lid ℂ A).toLinearMap ∘ₗ
      (Coalgebra.counit (R := ℂ)).rTensor A) hcomul_prod
    have hL1 : ((TensorProduct.lid ℂ A).toLinearMap ∘ₗ (Coalgebra.counit (R := ℂ)).rTensor A)
        (Coalgebra.comul (R := ℂ) (targetCounit ℂ u * targetCounit ℂ v)) =
        targetCounit ℂ u * targetCounit ℂ v := hlcounit _
    have hR1 : ((TensorProduct.lid ℂ A).toLinearMap ∘ₗ (Coalgebra.counit (R := ℂ)).rTensor A)
        (Coalgebra.comul (R := ℂ) (1 : A) * ((targetCounit ℂ u * targetCounit ℂ v) ⊗ₜ[ℂ] (1 : A))) =
        targetCounit ℂ (targetCounit ℂ u * targetCounit ℂ v) := by
      rw [← r.eq, Finset.sum_mul, map_sum, htc (targetCounit ℂ u * targetCounit ℂ v)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [← hR1, ← h1, hL1]
  have hmul_tc_comul : ∀ h : A,
      LinearMap.mul' ℂ A ((targetCounit ℂ).rTensor A (Coalgebra.comul (R := ℂ) h)) = h := by
    intro h
    let rh := Coalgebra.Repr.arbitrary ℂ h
    rw [← rh.eq, map_sum, map_sum]
    have hstep :
        ∑ j ∈ rh.index, targetCounit ℂ (rh.left j) * rh.right j =
        TensorProduct.lid ℂ A
          ((Coalgebra.counit (R := ℂ)).rTensor A
            (Coalgebra.comul (R := ℂ) (1 : A) * Coalgebra.comul (R := ℂ) h)) := by
      rw [← r.eq, ← rh.eq, Finset.sum_mul, map_sum, map_sum]
      simp_rw [Finset.mul_sum, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [htc (rh.left j), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hlhs :
        ∑ j ∈ rh.index, LinearMap.mul' ℂ A ((targetCounit ℂ).rTensor A (rh.left j ⊗ₜ[ℂ] rh.right j)) =
        ∑ j ∈ rh.index, targetCounit ℂ (rh.left j) * rh.right j := by
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hlhs, hstep, ← WeakHopfAlgebra.comul_mul, one_mul]
    exact hlcounit h
  have hmul_tc_mul_comul : ∀ h w : A,
      LinearMap.mul' ℂ A (((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).rTensor A)
        (Coalgebra.comul (R := ℂ) h)) = h * targetCounit ℂ w := by
    intro h w
    have h1 : Coalgebra.comul (R := ℂ) (h * targetCounit ℂ w) =
        Coalgebra.comul (R := ℂ) h * (targetCounit ℂ w ⊗ₜ[ℂ] (1 : A)) := by
      rw [WeakHopfAlgebra.comul_mul, hcomul_tc_right w, ← mul_assoc,
        ← WeakHopfAlgebra.comul_mul, mul_one]
    have h2 :
        ((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).rTensor A)
          (Coalgebra.comul (R := ℂ) h) =
        (targetCounit ℂ).rTensor A (Coalgebra.comul (R := ℂ) (h * targetCounit ℂ w)) := by
      rw [h1]
      let rh := Coalgebra.Repr.arbitrary ℂ h
      rw [← rh.eq, Finset.sum_mul, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [h2]
    exact hmul_tc_comul (h * targetCounit ℂ w)
  have hmul_tcb_eq : ∀ h w : A,
      h * targetCounitBar ℂ w =
        TensorProduct.rid ℂ A
          (((Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ w).lTensor A)
            (Coalgebra.comul (R := ℂ) h)) := by
    intro h w
    let rh := Coalgebra.Repr.arbitrary ℂ h
    have htrip :
        (Coalgebra.comul (R := ℂ) h ⊗ₜ[ℂ] (1 : A)) *
          ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))) =
        (Coalgebra.comul (R := ℂ) h ⊗ₜ[ℂ] (1 : A)) *
          (TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)) := by
      rw [WeakHopfAlgebra.comul_one_mul_left, ← mul_assoc]
      have hmul1 : (Coalgebra.comul (R := ℂ) h ⊗ₜ[ℂ] (1 : A)) *
          (Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A)) =
          Coalgebra.comul (R := ℂ) h ⊗ₜ[ℂ] (1 : A) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← WeakHopfAlgebra.comul_mul, mul_one, mul_one]
      rw [hmul1]
    let G : (A ⊗[ℂ] A) ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A :=
      ((TensorProduct.rid ℂ A).toLinearMap ∘ₗ (Coalgebra.counit (R := ℂ)).lTensor A).rTensor A
    have hGL :
        G ((Coalgebra.comul (R := ℂ) h ⊗ₜ[ℂ] (1 : A)) *
          ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A)))) =
        ∑ i ∈ r.index, (h * r.left i) ⊗ₜ[ℂ] r.right i := by
      have hrew :
          (Coalgebra.comul (R := ℂ) h ⊗ₜ[ℂ] (1 : A)) *
            ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))) =
          ∑ i ∈ r.index, Coalgebra.comul (R := ℂ) (h * r.left i) ⊗ₜ[ℂ] r.right i := by
        rw [← r.eq, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Algebra.TensorProduct.tmul_mul_tmul, WeakHopfAlgebra.comul_mul]
      rw [hrew, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((TensorProduct.rid ℂ A) ((Coalgebra.counit (R := ℂ)).lTensor A
        (Coalgebra.comul (R := ℂ) (h * r.left i)))) ⊗ₜ[ℂ] r.right i = _
      rw [hrcounit]
    have hGR :
        G ((Coalgebra.comul (R := ℂ) h ⊗ₜ[ℂ] (1 : A)) *
          (TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A))) =
        ∑ j ∈ rh.index, ∑ i ∈ r.index,
          (Coalgebra.counit (R := ℂ) (rh.right j * r.left i) • rh.left j) ⊗ₜ[ℂ] r.right i := by
      have hrew :
          (Coalgebra.comul (R := ℂ) h ⊗ₜ[ℂ] (1 : A)) *
            (TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)) =
          ∑ j ∈ rh.index, ∑ i ∈ r.index,
            (rh.left j ⊗ₜ[ℂ] (rh.right j * r.left i)) ⊗ₜ[ℂ] r.right i := by
        rw [← rh.eq, ← r.eq, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hrew, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [G]
    have hmid :
        ∑ i ∈ r.index, (h * r.left i) ⊗ₜ[ℂ] r.right i =
        ∑ j ∈ rh.index, ∑ i ∈ r.index,
          (Coalgebra.counit (R := ℂ) (rh.right j * r.left i) • rh.left j) ⊗ₜ[ℂ] r.right i := by
      rw [← hGL, ← hGR, htrip]
    let H : A ⊗[ℂ] A →ₗ[ℂ] A :=
      (TensorProduct.rid ℂ A).toLinearMap ∘ₗ
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ w).lTensor A
    have hH := congr_arg H hmid
    have hHL : H (∑ i ∈ r.index, (h * r.left i) ⊗ₜ[ℂ] r.right i) = h * targetCounitBar ℂ w := by
      rw [map_sum, htcb w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [H]
    have hHR :
        H (∑ j ∈ rh.index, ∑ i ∈ r.index,
          (Coalgebra.counit (R := ℂ) (rh.right j * r.left i) • rh.left j) ⊗ₜ[ℂ] r.right i) =
        TensorProduct.rid ℂ A
          (((Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ w).lTensor A)
            (Coalgebra.comul (R := ℂ) h)) := by
      rw [map_sum, ← rh.eq, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      have hterm :
          ∑ i ∈ r.index, H ((Coalgebra.counit (R := ℂ) (rh.right j * r.left i) • rh.left j) ⊗ₜ[ℂ] r.right i) =
          (∑ i ∈ r.index, Coalgebra.counit (R := ℂ) (rh.right j * r.left i) *
            Coalgebra.counit (R := ℂ) (r.right i * w)) • rh.left j := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [H, smul_smul, mul_comm]
      rw [hterm, ← hcml (rh.right j) w]
      simp
    rw [← hHL, ← hHR, hH]
  have hmul_tcb_comul : ∀ h w : A,
      LinearMap.mul' ℂ A
        (TensorProduct.comm ℂ A A
          (((targetCounitBar ℂ ∘ₗ targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A)
            (Coalgebra.comul (R := ℂ) h))) =
        h * targetCounitBar ℂ (targetCounit ℂ w) := by
    intro h w
    let rh := Coalgebra.Repr.arbitrary ℂ h
    rw [← rh.eq, map_sum, map_sum, map_sum]
    have h1 :
        ∑ j ∈ rh.index,
          LinearMap.mul' ℂ A
            (TensorProduct.comm ℂ A A
              (((targetCounitBar ℂ ∘ₗ targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A)
                (rh.left j ⊗ₜ[ℂ] rh.right j))) =
        ∑ j ∈ rh.index, targetCounitBar ℂ (rh.right j * targetCounit ℂ w) * rh.left j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [htcb_tc]
    rw [h1]
    have h2 :
        ∑ j ∈ rh.index, targetCounitBar ℂ (rh.right j * targetCounit ℂ w) * rh.left j =
        TensorProduct.rid ℂ A
          (((Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A)
            (Coalgebra.comul (R := ℂ) (1 : A) * Coalgebra.comul (R := ℂ) h)) := by
      rw [← r.eq, ← rh.eq, Finset.sum_mul, map_sum, map_sum]
      simp_rw [Finset.mul_sum, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [htcb (rh.right j * targetCounit ℂ w), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
    rw [h2, ← WeakHopfAlgebra.comul_mul, one_mul, ← hmul_tcb_eq]
  exact
    { targetCounit_one := htarget_one
      targetCounit_mul_targetCounit := htarget_mul
      targetCounitBar_targetCounit := htcb_tc
      comul_targetCounit_right := hcomul_tc_right
      comul_targetCounit_left := hcomul_tc_left
      targetCounit_lTensor_comul_one := htc_comul1
      targetCounit_mul_mem := htc_mul_mem
      mul_targetCounit_comul := hmul_tc_comul
      mul_targetCounit_mul_comul := hmul_tc_mul_comul
      mul_targetCounitBar_eq := hmul_tcb_eq
      mul_targetCounitBar_comul := hmul_tcb_comul }

/-- Second bundle of weak-Hopf identities for unitors and triangle coherence. -/
structure WeakHopfCore2 (A : Type) [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A] :
    Type where
  leftUnitor_inv_id : ∀ w : A,
    ((targetCounit ℂ).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))) *
        ((1 : A) ⊗ₜ[ℂ] targetCounit ℂ w) =
      ((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).rTensor A)
        (Coalgebra.comul (R := ℂ) (1 : A))
  rightUnitor_inv_id : ∀ w : A,
    ((LinearMap.mulRight ℂ (targetCounitBar ℂ (targetCounit ℂ w))).rTensor A)
        ((targetCounit ℂ).lTensor A (Coalgebra.comul (R := ℂ) (1 : A))) =
      ((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A)
        (Coalgebra.comul (R := ℂ) (1 : A))
  triangle_alg : ∀ w : A,
    ((LinearMap.mulRight ℂ (targetCounitBar ℂ (targetCounit ℂ w))).rTensor A)
        (Coalgebra.comul (R := ℂ) (1 : A)) =
      ((LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A)
        (Coalgebra.comul (R := ℂ) (1 : A))

noncomputable def weakHopfCore2 (A : Type) [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    [WeakHopfAlgebra ℂ A] : WeakHopfCore2 A := by
  have c1 := weakHopfCore1 A
  let r := Coalgebra.Repr.arbitrary ℂ (1 : A)
  have htc : ∀ x : A,
      targetCounit ℂ x = ∑ i ∈ r.index, Coalgebra.counit (R := ℂ) (r.left i * x) • r.right i := by
    intro x
    change TensorProduct.lid ℂ A
      (((Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ x).rTensor A)
        (Coalgebra.comul (R := ℂ) (1 : A))) = _
    rw [← r.eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hcml : ∀ x z : A,
      Coalgebra.counit (R := ℂ) (x * z) =
        ∑ j ∈ r.index, Coalgebra.counit (R := ℂ) (x * r.left j) *
          Coalgebra.counit (R := ℂ) (r.right j * z) := by
    intro x z
    have h := WeakHopfAlgebra.counit_mul_left (R := ℂ) x (1 : A) z
    rw [mul_one, ← r.eq, map_sum] at h
    simpa using h
  have hprod_R :
      (TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)) *
        (Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A)) =
      ∑ i ∈ r.index, ∑ j ∈ r.index,
        (r.left j ⊗ₜ[ℂ] (r.left i * r.right j)) ⊗ₜ[ℂ] r.right i := by
    rw [← r.eq, TensorProduct.tmul_sum, map_sum, TensorProduct.sum_tmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hprod_L :
      (Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A)) *
        (TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)) =
      ∑ i ∈ r.index, ∑ j ∈ r.index,
        (r.left i ⊗ₜ[ℂ] (r.right i * r.left j)) ⊗ₜ[ℂ] r.right j := by
    rw [← r.eq, TensorProduct.tmul_sum, map_sum, TensorProduct.sum_tmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hleft_inv : ∀ w : A,
      ((targetCounit ℂ).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))) *
          ((1 : A) ⊗ₜ[ℂ] targetCounit ℂ w) =
        ((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).rTensor A)
          (Coalgebra.comul (R := ℂ) (1 : A)) := by
    intro w
    have hR1 :
        ((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).rTensor A)
          (Coalgebra.comul (R := ℂ) (1 : A)) =
        (targetCounit ℂ).rTensor A (Coalgebra.comul (R := ℂ) (targetCounit ℂ w)) := by
      rw [c1.comul_targetCounit_right w, ← r.eq, Finset.sum_mul, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hR1]
    have hswap :
        ∑ i ∈ r.index, ∑ k ∈ r.index,
          (r.left i ⊗ₜ[ℂ] (r.right i * r.left k)) ⊗ₜ[ℂ] r.right k =
        ∑ i ∈ r.index, ∑ k ∈ r.index,
          (r.left i ⊗ₜ[ℂ] (r.left k * r.right i)) ⊗ₜ[ℂ] r.right k := by
      rw [← hprod_L, ← WeakHopfAlgebra.comul_one_mul_left, WeakHopfAlgebra.comul_one_mul_right,
        hprod_R, Finset.sum_comm]
    let K : (A ⊗[ℂ] A) ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A :=
      ((TensorProduct.rid ℂ A).toLinearMap ∘ₗ
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A ∘ₗ
        (targetCounit ℂ).rTensor A).rTensor A
    have hK_eq := congr_arg K hswap
    have hKL :
        K (∑ i ∈ r.index, ∑ k ∈ r.index,
          (r.left i ⊗ₜ[ℂ] (r.right i * r.left k)) ⊗ₜ[ℂ] r.right k) =
        (targetCounit ℂ).rTensor A (Coalgebra.comul (R := ℂ) (targetCounit ℂ w)) := by
      rw [map_sum]
      simp_rw [map_sum]
      rw [c1.comul_targetCounit_right w, ← r.eq, Finset.sum_mul, map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.rTensor_tmul]
      rw [htc (r.left k * targetCounit ℂ w), TensorProduct.sum_tmul]
      trans (∑ i ∈ r.index, ∑ j ∈ r.index,
        (Coalgebra.counit (R := ℂ) (r.left j * r.left i) *
          Coalgebra.counit (R := ℂ) (r.right i * (r.left k * targetCounit ℂ w))) •
        (r.right j ⊗ₜ[ℂ] r.right k))
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hstep : K ((r.left i ⊗ₜ[ℂ] (r.right i * r.left k)) ⊗ₜ[ℂ] r.right k) =
            (Coalgebra.counit (R := ℂ) (r.right i * r.left k * targetCounit ℂ w) •
              targetCounit ℂ (r.left i)) ⊗ₜ[ℂ] r.right k := by
          simp [K]
        rw [hstep, htc (r.left i), Finset.smul_sum, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, TensorProduct.smul_tmul', mul_comm, mul_assoc]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_smul, ← hcml (r.left j) (r.left k * targetCounit ℂ w),
          TensorProduct.smul_tmul']
    have hKR :
        K (∑ i ∈ r.index, ∑ k ∈ r.index,
          (r.left i ⊗ₜ[ℂ] (r.left k * r.right i)) ⊗ₜ[ℂ] r.right k) =
        ((targetCounit ℂ).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))) *
          ((1 : A) ⊗ₜ[ℂ] targetCounit ℂ w) := by
      rw [map_sum]
      simp_rw [map_sum]
      have h1 :
          ∑ i ∈ r.index, ∑ k ∈ r.index,
            K ((r.left i ⊗ₜ[ℂ] (r.left k * r.right i)) ⊗ₜ[ℂ] r.right k) =
          ∑ i ∈ r.index, targetCounit ℂ (r.left i) ⊗ₜ[ℂ] targetCounit ℂ (r.right i * targetCounit ℂ w) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [htc (r.right i * targetCounit ℂ w), TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [K, TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_assoc]
      rw [h1]
      have h2 :
          ∑ i ∈ r.index, targetCounit ℂ (r.left i) ⊗ₜ[ℂ] targetCounit ℂ (r.right i * targetCounit ℂ w) =
          ((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A)
            ((targetCounit ℂ).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))) := by
        rw [← r.eq, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [h2, ← c1.targetCounit_lTensor_comul_one]
      have h3 :
          ((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A)
            ((targetCounit ℂ).rTensor A ((targetCounit ℂ).lTensor A (Coalgebra.comul (R := ℂ) (1 : A)))) =
          ((LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A)
            ((targetCounit ℂ).rTensor A ((targetCounit ℂ).lTensor A (Coalgebra.comul (R := ℂ) (1 : A)))) := by
        rw [← r.eq]
        simp_rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [c1.targetCounit_mul_mem]
      rw [h3, c1.targetCounit_lTensor_comul_one, ← r.eq, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [← hKR, ← hKL, hK_eq]
  have hright_inv : ∀ w : A,
      ((LinearMap.mulRight ℂ (targetCounitBar ℂ (targetCounit ℂ w))).rTensor A)
          ((targetCounit ℂ).lTensor A (Coalgebra.comul (R := ℂ) (1 : A))) =
        ((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A)
          (Coalgebra.comul (R := ℂ) (1 : A)) := by
    intro w
    rw [c1.targetCounit_lTensor_comul_one]
    let P : (A ⊗[ℂ] A) ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A :=
      ((TensorProduct.rid ℂ A).toLinearMap ∘ₗ
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A).rTensor A
    have hPL :
        P ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))) =
        ((LinearMap.mulRight ℂ (targetCounitBar ℂ (targetCounit ℂ w))).rTensor A)
          (Coalgebra.comul (R := ℂ) (1 : A)) := by
      rw [← r.eq, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (TensorProduct.rid ℂ A
        (((Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A)
          (Coalgebra.comul (R := ℂ) (r.left i)))) ⊗ₜ[ℂ] r.right i = _
      rw [← c1.mul_targetCounitBar_eq]
      simp
    have hPR :
        P ((TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)) *
          (Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A))) =
        ((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A)
          (Coalgebra.comul (R := ℂ) (1 : A)) := by
      rw [hprod_R, map_sum]
      simp_rw [map_sum]
      rw [Finset.sum_comm, ← r.eq, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply,
        htc (r.right j * targetCounit ℂ w), TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [P, TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_assoc]
    rw [← hPL, ← hPR, WeakHopfAlgebra.comul_one_mul_right]
  have htri : ∀ w : A,
      ((LinearMap.mulRight ℂ (targetCounitBar ℂ (targetCounit ℂ w))).rTensor A)
          (Coalgebra.comul (R := ℂ) (1 : A)) =
        ((LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A)
          (Coalgebra.comul (R := ℂ) (1 : A)) := by
    intro w
    have hri := hright_inv w
    rw [c1.targetCounit_lTensor_comul_one] at hri
    rw [hri]
    conv_lhs => rw [← c1.targetCounit_lTensor_comul_one]
    conv_rhs => rw [← c1.targetCounit_lTensor_comul_one]
    rw [← r.eq]
    simp_rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [c1.targetCounit_mul_mem]
  exact
    { leftUnitor_inv_id := hleft_inv
      rightUnitor_inv_id := hright_inv
      triangle_alg := htri }

/-- A finite-dimensional complex representation (left module) of a complex algebra `A`. -/
structure FdRep (A : Type) [Ring A] [Algebra ℂ A] where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [moduleC : Module ℂ carrier]
  [moduleA : Module A carrier]
  [scalarTower : IsScalarTower ℂ A carrier]
  [finite : Module.Finite ℂ carrier]

instance {A : Type} [Ring A] [Algebra ℂ A] (V : FdRep A) : AddCommGroup V.carrier := V.addCommGroup
instance {A : Type} [Ring A] [Algebra ℂ A] (V : FdRep A) : Module ℂ V.carrier := V.moduleC
instance {A : Type} [Ring A] [Algebra ℂ A] (V : FdRep A) : Module A V.carrier := V.moduleA
instance {A : Type} [Ring A] [Algebra ℂ A] (V : FdRep A) : IsScalarTower ℂ A V.carrier := V.scalarTower
instance {A : Type} [Ring A] [Algebra ℂ A] (V : FdRep A) : Module.Finite ℂ V.carrier := V.finite

instance (A : Type) [Ring A] [Algebra ℂ A] : Category.{0, 1} (FdRep A) where
  Hom U V := U.carrier →ₗ[A] V.carrier
  id _ := LinearMap.id
  comp f g := g.comp f

/-- View a morphism in `FdRep A` explicitly as an `A`-linear map. -/
abbrev FdRep.toLinearMap {A : Type} [Ring A] [Algebra ℂ A] {U V : FdRep A} (f : U ⟶ V) :
    U.carrier →ₗ[A] V.carrier := f

/-- Left multiplication by an element of `A` as a `ℂ`-linear endomorphism of a representation. -/
def lsmulRep {A : Type} [Ring A] [Algebra ℂ A] (U : FdRep A) (a : A) :
    Module.End ℂ U.carrier where
  toFun u := a • u
  map_add' u₁ u₂ := smul_add a u₁ u₂
  map_smul' c u := by
    simp only [RingHom.id_apply]
    calc a • (c • u) = a • (algebraMap ℂ A c • u) := by rw [algebraMap_smul]
      _ = (a * algebraMap ℂ A c) • u := by rw [← mul_smul]
      _ = (algebraMap ℂ A c * a) • u := by rw [Algebra.commutes]
      _ = algebraMap ℂ A c • (a • u) := by rw [mul_smul]
      _ = c • (a • u) := by rw [algebraMap_smul]

/-- Action of `A ⊗[ℂ] A` on `U ⊗[ℂ] V`. -/
noncomputable def actPair {A : Type} [Ring A] [Algebra ℂ A] (U V : FdRep A) :
    A ⊗[ℂ] A →ₗ[ℂ] Module.End ℂ (U.carrier ⊗[ℂ] V.carrier) :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ
      (fun a b => TensorProduct.map (lsmulRep U a) (lsmulRep V b))
      (fun a₁ a₂ b => by
        ext u v
        simp [lsmulRep, add_smul, TensorProduct.add_tmul])
      (fun c a b => by
        ext u v
        simp [lsmulRep, smul_assoc, TensorProduct.smul_tmul])
      (fun a b₁ b₂ => by
        ext u v
        simp [lsmulRep, add_smul, TensorProduct.tmul_add])
      (fun c a b => by
        ext u v
        simp [lsmulRep, smul_assoc, TensorProduct.tmul_smul]))

/-- Non-unital action of `A` on `U ⊗[ℂ] V` via the comultiplication `Δ`. -/
noncomputable def actDelta {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    (U V : FdRep A) : A →ₗ[ℂ] Module.End ℂ (U.carrier ⊗[ℂ] V.carrier) :=
  (actPair U V).comp (Coalgebra.comul (R := ℂ))

/-- The truncated tensor product subspace `U ⊗̂ V = im(Δ(1)) ⊆ U ⊗[ℂ] V`. -/
noncomputable def tensorSubmodule {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    (U V : FdRep A) : Submodule ℂ (U.carrier ⊗[ℂ] V.carrier) :=
  LinearMap.range (actDelta U V 1)

/-- Left `A`-module structure on the truncated tensor product `tensorSubmodule U V`. -/
noncomputable instance instModuleATensorSubmodule {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    [WeakHopfAlgebra ℂ A] (U V : FdRep A) : Module A (tensorSubmodule U V) :=
  have hactPair_mul : ∀ t₁ t₂ : A ⊗[ℂ] A,
      actPair U V (t₁ * t₂) = (actPair U V t₁).comp (actPair U V t₂) := by
    intro t₁ t₂
    induction t₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ b₁ =>
      induction t₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul a₂ b₂ =>
        ext u v
        simp [actPair, lsmulRep, Algebra.TensorProduct.tmul_mul_tmul, mul_smul]
      | add x y hx hy =>
        rw [mul_add, map_add, hx, hy, map_add, LinearMap.comp_add]
    | add x y hx hy =>
      rw [add_mul, map_add, hx, hy, map_add, LinearMap.add_comp]
  have hactDelta_mul : ∀ a b : A,
      actDelta U V (a * b) = (actDelta U V a).comp (actDelta U V b) := by
    intro a b
    simp only [actDelta, LinearMap.comp_apply, WeakHopfAlgebra.comul_mul]
    exact hactPair_mul _ _
  { smul := fun a z =>
      ⟨actDelta U V a z.1, actDelta U V a z.1, by
        have := LinearMap.congr_fun (hactDelta_mul 1 a) z.1
        simpa [one_mul] using this.symm⟩
    one_smul := fun ⟨z, w, hw⟩ => by
      apply Subtype.ext
      change actDelta U V 1 z = z
      rw [← hw]
      have := LinearMap.congr_fun (hactDelta_mul 1 1) w
      simpa [one_mul] using this.symm
    mul_smul := fun a b z => by
      apply Subtype.ext
      change actDelta U V (a * b) z.1 = actDelta U V a (actDelta U V b z.1)
      exact LinearMap.congr_fun (hactDelta_mul a b) z.1
    smul_zero := fun a => by
      apply Subtype.ext
      change actDelta U V a 0 = 0
      simp
    smul_add := fun a x y => by
      apply Subtype.ext
      change actDelta U V a (x.1 + y.1) = actDelta U V a x.1 + actDelta U V a y.1
      simp
    add_smul := fun a b x => by
      apply Subtype.ext
      change actDelta U V (a + b) x.1 = actDelta U V a x.1 + actDelta U V b x.1
      simp
    zero_smul := fun x => by
      apply Subtype.ext
      change actDelta U V 0 x.1 = 0
      simp }

noncomputable instance instScalarTowerTensorSubmodule {A : Type} [Ring A] [Algebra ℂ A]
    [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A] (U V : FdRep A) :
    IsScalarTower ℂ A (tensorSubmodule U V) where
  smul_assoc c a z := by
    apply Subtype.ext
    change actDelta U V (c • a) z.1 = c • actDelta U V a z.1
    rw [map_smul, LinearMap.smul_apply]

/-- The truncated tensor product of two finite-dimensional representations of a weak Hopf algebra. -/
noncomputable def tensorObj {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A]
    (U V : FdRep A) : FdRep A :=
  { carrier := tensorSubmodule U V }

/-- The canonical `ℂ`-linear inclusion `U ⊗̂ V →ₗ[ℂ] U ⊗[ℂ] V`. -/
noncomputable def tensorSubtype {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    [WeakHopfAlgebra ℂ A] (U V : FdRep A) :
    (tensorObj U V).carrier →ₗ[ℂ] U.carrier ⊗[ℂ] V.carrier :=
  (tensorSubmodule U V).subtype

/-- The `ℂ`-linear idempotent projection `U ⊗[ℂ] V →ₗ[ℂ] U ⊗̂ V`. -/
noncomputable def projTensor {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A]
    (U V : FdRep A) : U.carrier ⊗[ℂ] V.carrier →ₗ[ℂ] (tensorObj U V).carrier where
  toFun z := ⟨actDelta U V 1 z, z, rfl⟩
  map_add' x y := by
    apply Subtype.ext
    change actDelta U V 1 (x + y) = actDelta U V 1 x + actDelta U V 1 y
    exact map_add _ x y
  map_smul' c x := by
    apply Subtype.ext
    change actDelta U V 1 (c • x) = c • actDelta U V 1 x
    exact map_smul _ c x

/-- Left `A`-module structure on the target subalgebra `A_t = im(ε_t)`. -/
noncomputable instance instModuleAUnitSubmodule (A : Type) [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    [WeakHopfAlgebra ℂ A] : Module A (LinearMap.range (targetCounit ℂ (A := A))) :=
  have c1 := weakHopfCore1 A
  { smul := fun a z => ⟨targetCounit ℂ (a * z.1), a * z.1, rfl⟩
    one_smul := fun ⟨z, w, hw⟩ => by
      apply Subtype.ext
      change targetCounit ℂ (1 * z) = z
      rw [one_mul, ← hw]
      simpa [one_mul] using c1.targetCounit_mul_targetCounit 1 w
    mul_smul := fun a b z => by
      apply Subtype.ext
      change targetCounit ℂ ((a * b) * z.1) = targetCounit ℂ (a * targetCounit ℂ (b * z.1))
      rw [c1.targetCounit_mul_targetCounit a (b * z.1), mul_assoc]
    smul_zero := fun a => by
      apply Subtype.ext
      change targetCounit ℂ (a * 0) = 0
      simp
    smul_add := fun a x y => by
      apply Subtype.ext
      change targetCounit ℂ (a * (x.1 + y.1)) = targetCounit ℂ (a * x.1) + targetCounit ℂ (a * y.1)
      rw [mul_add, map_add]
    add_smul := fun a b x => by
      apply Subtype.ext
      change targetCounit ℂ ((a + b) * x.1) = targetCounit ℂ (a * x.1) + targetCounit ℂ (b * x.1)
      rw [add_mul, map_add]
    zero_smul := fun x => by
      apply Subtype.ext
      change targetCounit ℂ (0 * x.1) = 0
      simp }

noncomputable instance instScalarTowerUnitSubmodule (A : Type) [Ring A] [Algebra ℂ A]
    [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A] :
    IsScalarTower ℂ A (LinearMap.range (targetCounit ℂ (A := A))) where
  smul_assoc c a z := by
    apply Subtype.ext
    change targetCounit ℂ ((c • a) * z.1) = c • targetCounit ℂ (a * z.1)
    rw [smul_mul_assoc, map_smul]

/-- The monoidal unit representation `A_t = im(ε_t)` of a finite-dimensional weak Hopf algebra. -/
noncomputable def tensorUnitObj (A : Type) [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    [WeakHopfAlgebra ℂ A] [Module.Finite ℂ A] : FdRep A :=
  { carrier := LinearMap.range (targetCounit ℂ (A := A)) }

/-- Action of `(A ⊗ A) ⊗ A` on `(X ⊗ Y) ⊗ Z`. -/
noncomputable def actTripleL {A : Type} [Ring A] [Algebra ℂ A] (X Y Z : FdRep A) :
    (A ⊗[ℂ] A) ⊗[ℂ] A →ₗ[ℂ] Module.End ℂ ((X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] Z.carrier) :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ
      (fun ab c => TensorProduct.map (actPair X Y ab) (lsmulRep Z c))
      (fun ab₁ ab₂ c => by
        ext xy z
        simp [TensorProduct.add_tmul])
      (fun r ab c => by
        ext xy z
        simp [TensorProduct.smul_tmul])
      (fun ab c₁ c₂ => by
        ext xy z
        simp [lsmulRep, add_smul, TensorProduct.tmul_add])
      (fun r ab c => by
        ext xy z
        simp [lsmulRep, smul_assoc, TensorProduct.tmul_smul]))

/-- Action of `A ⊗ (A ⊗ A)` on `X ⊗ (Y ⊗ Z)`. -/
noncomputable def actTripleR {A : Type} [Ring A] [Algebra ℂ A] (X Y Z : FdRep A) :
    A ⊗[ℂ] (A ⊗[ℂ] A) →ₗ[ℂ] Module.End ℂ (X.carrier ⊗[ℂ] (Y.carrier ⊗[ℂ] Z.carrier)) :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ
      (fun a bc => TensorProduct.map (lsmulRep X a) (actPair Y Z bc))
      (fun a₁ a₂ bc => by
        ext x yz
        simp [lsmulRep, add_smul, TensorProduct.add_tmul])
      (fun r a bc => by
        ext x yz
        simp [lsmulRep, smul_assoc, TensorProduct.smul_tmul])
      (fun a bc₁ bc₂ => by
        ext x yz
        simp [TensorProduct.tmul_add])
      (fun r a bc => by
        ext x yz
        simp [TensorProduct.tmul_smul]))

/-- Canonical `ℂ`-linear embedding of `(X ⊗̂ Y) ⊗̂ Z` into `(X ⊗[ℂ] Y) ⊗[ℂ] Z`. -/
noncomputable def embL {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A]
    (X Y Z : FdRep A) :
    (tensorObj (tensorObj X Y) Z).carrier →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] Z.carrier :=
  ((tensorSubtype X Y).rTensor Z.carrier).comp (tensorSubtype (tensorObj X Y) Z)

/-- Canonical `ℂ`-linear embedding of `X ⊗̂ (Y ⊗̂ Z)` into `X ⊗[ℂ] (Y ⊗[ℂ] Z)`. -/
noncomputable def embR {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A]
    (X Y Z : FdRep A) :
    (tensorObj X (tensorObj Y Z)).carrier →ₗ[ℂ] X.carrier ⊗[ℂ] (Y.carrier ⊗[ℂ] Z.carrier) :=
  ((tensorSubtype Y Z).lTensor X.carrier).comp (tensorSubtype X (tensorObj Y Z))

/-- Canonical `ℂ`-linear retraction from `(X ⊗[ℂ] Y) ⊗[ℂ] Z` onto `(X ⊗̂ Y) ⊗̂ Z`. -/
noncomputable def projL {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A]
    (X Y Z : FdRep A) :
    (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] Z.carrier →ₗ[ℂ] (tensorObj (tensorObj X Y) Z).carrier :=
  (projTensor (tensorObj X Y) Z).comp ((projTensor X Y).rTensor Z.carrier)

/-- Canonical `ℂ`-linear retraction from `X ⊗[ℂ] (Y ⊗[ℂ] Z)` onto `X ⊗̂ (Y ⊗̂ Z)`. -/
noncomputable def projR {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A]
    (X Y Z : FdRep A) :
    X.carrier ⊗[ℂ] (Y.carrier ⊗[ℂ] Z.carrier) →ₗ[ℂ] (tensorObj X (tensorObj Y Z)).carrier :=
  (projTensor X (tensorObj Y Z)).comp ((projTensor Y Z).lTensor X.carrier)

/-- Internal bundle of triple-tensor properties for `embL`, `embR`, `projL`, `projR`. -/
structure AssocCore {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A]
    (X Y Z : FdRep A) : Type where
  assoc_inter : ∀ t : (A ⊗[ℂ] A) ⊗[ℂ] A,
    (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap ∘ₗ actTripleL X Y Z t =
      actTripleR X Y Z (TensorProduct.assoc ℂ A A A t) ∘ₗ
        (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap
  embL_act : ∀ (a : A) (w : (tensorObj (tensorObj X Y) Z).carrier),
    embL X Y Z (a • w) =
      actTripleL X Y Z ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) a))
        (embL X Y Z w)
  embR_act : ∀ (a : A) (w : (tensorObj X (tensorObj Y Z)).carrier),
    embR X Y Z (a • w) =
      actTripleR X Y Z ((Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) a))
        (embR X Y Z w)
  projL_embL : ∀ w : (tensorObj (tensorObj X Y) Z).carrier, projL X Y Z (embL X Y Z w) = w
  projR_embR : ∀ w : (tensorObj X (tensorObj Y Z)).carrier, projR X Y Z (embR X Y Z w) = w
  embR_hom : ∀ w : (tensorObj (tensorObj X Y) Z).carrier,
    embR X Y Z (projR X Y Z (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier (embL X Y Z w))) =
      TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier (embL X Y Z w)
  embL_inv : ∀ w : (tensorObj X (tensorObj Y Z)).carrier,
    embL X Y Z (projL X Y Z ((TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).symm (embR X Y Z w))) =
      (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).symm (embR X Y Z w)

noncomputable def assocCore {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A]
    (X Y Z : FdRep A) : AssocCore X Y Z := by
  have hactPair_mul : ∀ (U V : FdRep A) (s₁ s₂ : A ⊗[ℂ] A),
      actPair U V (s₁ * s₂) = (actPair U V s₁).comp (actPair U V s₂) := by
    intro U V s₁ s₂
    induction s₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ b₁ =>
      induction s₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul a₂ b₂ =>
        ext u v; simp [actPair, lsmulRep, Algebra.TensorProduct.tmul_mul_tmul, mul_smul]
      | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, LinearMap.comp_add]
    | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, LinearMap.add_comp]
  have hactL_mul : ∀ t₁ t₂ : (A ⊗[ℂ] A) ⊗[ℂ] A,
      actTripleL X Y Z (t₁ * t₂) = (actTripleL X Y Z t₁).comp (actTripleL X Y Z t₂) := by
    intro t₁ t₂
    induction t₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul ab₁ c₁ =>
      induction t₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul ab₂ c₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        change TensorProduct.map (actPair X Y (ab₁ * ab₂)) (lsmulRep Z (c₁ * c₂)) =
          (TensorProduct.map (actPair X Y ab₁) (lsmulRep Z c₁)).comp
            (TensorProduct.map (actPair X Y ab₂) (lsmulRep Z c₂))
        have hlc : lsmulRep Z (c₁ * c₂) = (lsmulRep Z c₁).comp (lsmulRep Z c₂) := by
          ext z; exact mul_smul c₁ c₂ z
        rw [hactPair_mul X Y ab₁ ab₂, hlc, TensorProduct.map_comp]
      | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, LinearMap.comp_add]
    | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, LinearMap.add_comp]
  have hactR_mul : ∀ t₁ t₂ : A ⊗[ℂ] (A ⊗[ℂ] A),
      actTripleR X Y Z (t₁ * t₂) = (actTripleR X Y Z t₁).comp (actTripleR X Y Z t₂) := by
    intro t₁ t₂
    induction t₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ bc₁ =>
      induction t₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul a₂ bc₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        change TensorProduct.map (lsmulRep X (a₁ * a₂)) (actPair Y Z (bc₁ * bc₂)) =
          (TensorProduct.map (lsmulRep X a₁) (actPair Y Z bc₁)).comp
            (TensorProduct.map (lsmulRep X a₂) (actPair Y Z bc₂))
        have hla : lsmulRep X (a₁ * a₂) = (lsmulRep X a₁).comp (lsmulRep X a₂) := by
          ext x; exact mul_smul a₁ a₂ x
        rw [hactPair_mul Y Z bc₁ bc₂, hla, TensorProduct.map_comp]
      | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, LinearMap.comp_add]
    | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, LinearMap.add_comp]
  have hassoc_inter : ∀ t : (A ⊗[ℂ] A) ⊗[ℂ] A,
      (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap ∘ₗ actTripleL X Y Z t =
        actTripleR X Y Z (TensorProduct.assoc ℂ A A A t) ∘ₗ
          (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul ab c =>
      induction ab using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => ext x y z; simp [actTripleL, actTripleR, actPair]
      | add p q hp hq =>
        rw [TensorProduct.add_tmul, map_add, map_add, map_add, LinearMap.comp_add,
          LinearMap.add_comp, hp, hq]
    | add p q hp hq =>
      rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  have hstepL : ∀ (t : A ⊗[ℂ] A) (u : (tensorObj X Y).carrier ⊗[ℂ] Z.carrier),
      ((tensorSubtype X Y).rTensor Z.carrier) (actPair (tensorObj X Y) Z t u) =
        actTripleL X Y Z ((Coalgebra.comul (R := ℂ)).rTensor A t)
          (((tensorSubtype X Y).rTensor Z.carrier) u) := by
    intro t u
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ b₁ =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul xy z =>
        change actDelta X Y a₁ xy.1 ⊗ₜ[ℂ] (b₁ • z) =
          actTripleL X Y Z (Coalgebra.comul (R := ℂ) a₁ ⊗ₜ[ℂ] b₁) (xy.1 ⊗ₜ[ℂ] z)
        simp [actTripleL, actDelta, lsmulRep]
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, h₁, h₂]
  have hstepR : ∀ (t : A ⊗[ℂ] A) (u : X.carrier ⊗[ℂ] (tensorObj Y Z).carrier),
      ((tensorSubtype Y Z).lTensor X.carrier) (actPair X (tensorObj Y Z) t u) =
        actTripleR X Y Z ((Coalgebra.comul (R := ℂ)).lTensor A t)
          (((tensorSubtype Y Z).lTensor X.carrier) u) := by
    intro t u
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ b₁ =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul x yz =>
        change (a₁ • x) ⊗ₜ[ℂ] actDelta Y Z b₁ yz.1 =
          actTripleR X Y Z (a₁ ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) b₁) (x ⊗ₜ[ℂ] yz.1)
        simp [actTripleR, actDelta, lsmulRep]
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, h₁, h₂]
  have hembL_act : ∀ (a : A) (w : (tensorObj (tensorObj X Y) Z).carrier),
      embL X Y Z (a • w) =
        actTripleL X Y Z ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) a))
          (embL X Y Z w) := fun a w => hstepL (Coalgebra.comul (R := ℂ) a) w.1
  have hembR_act : ∀ (a : A) (w : (tensorObj X (tensorObj Y Z)).carrier),
      embR X Y Z (a • w) =
        actTripleR X Y Z ((Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) a))
          (embR X Y Z w) := fun a w => hstepR (Coalgebra.comul (R := ℂ) a) w.1
  have hprojL_embL : ∀ w : (tensorObj (tensorObj X Y) Z).carrier,
      projL X Y Z (embL X Y Z w) = w := by
    intro w
    have hcomp : (projTensor X Y).comp (tensorSubtype X Y) = LinearMap.id := by
      ext ⟨z, hz⟩
      apply Subtype.ext
      change actDelta X Y 1 z = z
      exact congr_arg Subtype.val (one_smul A (⟨z, hz⟩ : (tensorObj X Y).carrier))
    have hsub : ((projTensor X Y).rTensor Z.carrier)
        (((tensorSubtype X Y).rTensor Z.carrier) w.1) = w.1 := by
      have h1 := LinearMap.congr_fun
        (LinearMap.rTensor_comp Z.carrier (projTensor X Y) (tensorSubtype X Y)) w.1
      rw [hcomp, LinearMap.rTensor_id] at h1
      exact h1.symm
    change projTensor (tensorObj X Y) Z
      (((projTensor X Y).rTensor Z.carrier)
        (((tensorSubtype X Y).rTensor Z.carrier) w.1)) = w
    rw [hsub]
    apply Subtype.ext
    exact congr_arg Subtype.val (one_smul A w)
  have hprojR_embR : ∀ w : (tensorObj X (tensorObj Y Z)).carrier,
      projR X Y Z (embR X Y Z w) = w := by
    intro w
    have hcomp : (projTensor Y Z).comp (tensorSubtype Y Z) = LinearMap.id := by
      ext ⟨z, hz⟩
      apply Subtype.ext
      change actDelta Y Z 1 z = z
      exact congr_arg Subtype.val (one_smul A (⟨z, hz⟩ : (tensorObj Y Z).carrier))
    have hsub : ((projTensor Y Z).lTensor X.carrier)
        (((tensorSubtype Y Z).lTensor X.carrier) w.1) = w.1 := by
      have h1 := LinearMap.congr_fun
        (LinearMap.lTensor_comp X.carrier (projTensor Y Z) (tensorSubtype Y Z)) w.1
      rw [hcomp, LinearMap.lTensor_id] at h1
      exact h1.symm
    change projTensor X (tensorObj Y Z)
      (((projTensor Y Z).lTensor X.carrier)
        (((tensorSubtype Y Z).lTensor X.carrier) w.1)) = w
    rw [hsub]
    apply Subtype.ext
    exact congr_arg Subtype.val (one_smul A w)
  have hembR_projR : ∀ z : X.carrier ⊗[ℂ] (Y.carrier ⊗[ℂ] Z.carrier),
      embR X Y Z (projR X Y Z z) =
        actTripleR X Y Z ((Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) (1 : A))) z := by
    intro z
    have h2 : ((tensorSubtype Y Z).lTensor X.carrier)
        (((projTensor Y Z).lTensor X.carrier) z) =
        actTripleR X Y Z ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)) z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x yz =>
        change x ⊗ₜ[ℂ] actDelta Y Z 1 yz =
          ((1 : A) • x) ⊗ₜ[ℂ] actPair Y Z (Coalgebra.comul (R := ℂ) (1 : A)) yz
        rw [one_smul]; rfl
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    have h1 := hstepR (Coalgebra.comul (R := ℂ) (1 : A)) (((projTensor Y Z).lTensor X.carrier) z)
    have h3 :
        ((Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) (1 : A))) *
          ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)) =
        (Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) (1 : A)) := by
      have hma : ∀ p q : (A ⊗[ℂ] A) ⊗[ℂ] A,
          TensorProduct.assoc ℂ A A A (p * q) =
            TensorProduct.assoc ℂ A A A p * TensorProduct.assoc ℂ A A A q := by
        intro p q
        induction p using TensorProduct.induction_on with
        | zero => simp
        | tmul ab₁ c₁ =>
          induction ab₁ using TensorProduct.induction_on with
          | zero => simp
          | tmul a₁ b₁ =>
            induction q using TensorProduct.induction_on with
            | zero => simp
            | tmul ab₂ c₂ =>
              induction ab₂ using TensorProduct.induction_on with
              | zero => simp
              | tmul a₂ b₂ => simp [Algebra.TensorProduct.tmul_mul_tmul]
              | add u v hu hv =>
                rw [TensorProduct.add_tmul, mul_add, map_add, map_add, mul_add, hu, hv]
            | add u v hu hv =>
              rw [mul_add, map_add, map_add, mul_add, hu, hv]
          | add u v hu hv =>
            rw [TensorProduct.add_tmul, add_mul, map_add, map_add, add_mul, hu, hv]
        | add u v hu hv =>
          rw [add_mul, map_add, map_add, add_mul, hu, hv]
      rw [← Coalgebra.coassoc_apply, WeakHopfAlgebra.comul_one_mul_left, hma,
        LinearEquiv.apply_symm_apply, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        ← WeakHopfAlgebra.comul_mul, mul_one]
    change ((tensorSubtype Y Z).lTensor X.carrier)
      (actPair X (tensorObj Y Z) (Coalgebra.comul (R := ℂ) (1 : A))
        (((projTensor Y Z).lTensor X.carrier) z)) = _
    rw [h1, h2, ← LinearMap.comp_apply, ← hactR_mul, h3]
  have hembL_projL : ∀ z : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] Z.carrier,
      embL X Y Z (projL X Y Z z) =
        actTripleL X Y Z ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))) z := by
    intro z
    have h2 : ((tensorSubtype X Y).rTensor Z.carrier)
        (((projTensor X Y).rTensor Z.carrier) z) =
        actTripleL X Y Z (Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A)) z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul xy z =>
        change actDelta X Y 1 xy ⊗ₜ[ℂ] z =
          actPair X Y (Coalgebra.comul (R := ℂ) (1 : A)) xy ⊗ₜ[ℂ] ((1 : A) • z)
        rw [one_smul]; rfl
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    have h1 := hstepL (Coalgebra.comul (R := ℂ) (1 : A)) (((projTensor X Y).rTensor Z.carrier) z)
    have h3 :
        ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))) *
          (Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A)) =
        (Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A)) := by
      rw [WeakHopfAlgebra.comul_one_mul_right, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, ← WeakHopfAlgebra.comul_mul, mul_one]
    change ((tensorSubtype X Y).rTensor Z.carrier)
      (actPair (tensorObj X Y) Z (Coalgebra.comul (R := ℂ) (1 : A))
        (((projTensor X Y).rTensor Z.carrier) z)) = _
    rw [h1, h2, ← LinearMap.comp_apply, ← hactL_mul, h3]
  have hembR_hom : ∀ w : (tensorObj (tensorObj X Y) Z).carrier,
      embR X Y Z (projR X Y Z (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier (embL X Y Z w))) =
        TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier (embL X Y Z w) := by
    intro w
    rw [hembR_projR, ← Coalgebra.coassoc_apply]
    have hi := LinearMap.congr_fun
      (hassoc_inter ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))))
      (embL X Y Z w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hi
    rw [← hi, ← hembL_act 1 w, one_smul]
  have hembL_inv : ∀ w : (tensorObj X (tensorObj Y Z)).carrier,
      embL X Y Z (projL X Y Z ((TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).symm (embR X Y Z w))) =
        (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).symm (embR X Y Z w) := by
    intro w
    rw [hembL_projL]
    apply (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).injective
    have hi := LinearMap.congr_fun
      (hassoc_inter ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))))
      ((TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).symm (embR X Y Z w))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hi
    rw [hi, Coalgebra.coassoc_apply, ← hembR_act 1 w, one_smul, LinearEquiv.apply_symm_apply]
  exact
    { assoc_inter := hassoc_inter
      embL_act := hembL_act
      embR_act := hembR_act
      projL_embL := hprojL_embL
      projR_embR := hprojR_embR
      embR_hom := hembR_hom
      embL_inv := hembL_inv }

/-- Left whiskering in `FdRep A`. -/
noncomputable def whiskerLeftRep {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    [WeakHopfAlgebra ℂ A] (X : FdRep A) {Y₁ Y₂ : FdRep A} (f : Y₁ ⟶ Y₂) :
    tensorObj X Y₁ ⟶ tensorObj X Y₂ :=
  have hcomm : ∀ t : A ⊗[ℂ] A,
      (f.restrictScalars ℂ).lTensor X.carrier ∘ₗ actPair X Y₁ t =
        actPair X Y₂ t ∘ₗ (f.restrictScalars ℂ).lTensor X.carrier := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      ext x y
      simp [actPair, lsmulRep]
    | add s₁ s₂ h₁ h₂ =>
      rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, h₁, h₂]
  { toFun := fun z =>
      ⟨(f.restrictScalars ℂ).lTensor X.carrier z.1,
        (f.restrictScalars ℂ).lTensor X.carrier z.1, by
          have h1 := LinearMap.congr_fun (hcomm (Coalgebra.comul (R := ℂ) (1 : A))) z.1
          simp only [LinearMap.comp_apply] at h1
          have hz : actDelta X Y₁ 1 z.1 = z.1 := congr_arg Subtype.val (one_smul A z)
          exact h1.symm.trans (congr_arg _ hz)⟩
    map_add' := fun z₁ z₂ => by
      apply Subtype.ext
      exact map_add _ z₁.1 z₂.1
    map_smul' := fun a z => by
      apply Subtype.ext
      change (f.restrictScalars ℂ).lTensor X.carrier (actDelta X Y₁ a z.1) =
        actDelta X Y₂ a ((f.restrictScalars ℂ).lTensor X.carrier z.1)
      exact LinearMap.congr_fun (hcomm (Coalgebra.comul (R := ℂ) a)) z.1 }

/-- Right whiskering in `FdRep A`. -/
noncomputable def whiskerRightRep {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    [WeakHopfAlgebra ℂ A] {X₁ X₂ : FdRep A} (f : X₁ ⟶ X₂) (Y : FdRep A) :
    tensorObj X₁ Y ⟶ tensorObj X₂ Y :=
  have hcomm : ∀ t : A ⊗[ℂ] A,
      (f.restrictScalars ℂ).rTensor Y.carrier ∘ₗ actPair X₁ Y t =
        actPair X₂ Y t ∘ₗ (f.restrictScalars ℂ).rTensor Y.carrier := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      ext x y
      simp [actPair, lsmulRep]
    | add s₁ s₂ h₁ h₂ =>
      rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, h₁, h₂]
  { toFun := fun z =>
      ⟨(f.restrictScalars ℂ).rTensor Y.carrier z.1,
        (f.restrictScalars ℂ).rTensor Y.carrier z.1, by
          have h1 := LinearMap.congr_fun (hcomm (Coalgebra.comul (R := ℂ) (1 : A))) z.1
          simp only [LinearMap.comp_apply] at h1
          have hz : actDelta X₁ Y 1 z.1 = z.1 := congr_arg Subtype.val (one_smul A z)
          exact h1.symm.trans (congr_arg _ hz)⟩
    map_add' := fun z₁ z₂ => by
      apply Subtype.ext
      exact map_add _ z₁.1 z₂.1
    map_smul' := fun a z => by
      apply Subtype.ext
      change (f.restrictScalars ℂ).rTensor Y.carrier (actDelta X₁ Y a z.1) =
        actDelta X₂ Y a ((f.restrictScalars ℂ).rTensor Y.carrier z.1)
      exact LinearMap.congr_fun (hcomm (Coalgebra.comul (R := ℂ) a)) z.1 }

/-- Associator isomorphism `(X ⊗̂ Y) ⊗̂ Z ≅ X ⊗̂ (Y ⊗̂ Z)` in `FdRep A`, given by restricting
the vector-space associator `TensorProduct.assoc ℂ`. -/
noncomputable def associatorRep {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    [WeakHopfAlgebra ℂ A] (X Y Z : FdRep A) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  let ac := assocCore X Y Z
  let homMap : (tensorObj (tensorObj X Y) Z).carrier →ₗ[A] (tensorObj X (tensorObj Y Z)).carrier :=
    { toFun := fun w =>
        projR X Y Z (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier (embL X Y Z w))
      map_add' := fun w₁ w₂ => by simp
      map_smul' := fun a w => by
        simp only [RingHom.id_apply]
        have hinj : ∀ p q : (tensorObj X (tensorObj Y Z)).carrier,
            embR X Y Z p = embR X Y Z q → p = q := fun p q h => by
          rw [← ac.projR_embR p, ← ac.projR_embR q, h]
        apply hinj
        rw [ac.embR_hom, ac.embR_act, ac.embR_hom, ac.embL_act]
        have hi := LinearMap.congr_fun
          (ac.assoc_inter ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) a)))
          (embL X Y Z w)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hi
        rw [hi, Coalgebra.coassoc_apply] }
  let invMap : (tensorObj X (tensorObj Y Z)).carrier →ₗ[A] (tensorObj (tensorObj X Y) Z).carrier :=
    { toFun := fun w =>
        projL X Y Z ((TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).symm (embR X Y Z w))
      map_add' := fun w₁ w₂ => by simp
      map_smul' := fun a w => by
        simp only [RingHom.id_apply]
        have hinj : ∀ p q : (tensorObj (tensorObj X Y) Z).carrier,
            embL X Y Z p = embL X Y Z q → p = q := fun p q h => by
          rw [← ac.projL_embL p, ← ac.projL_embL q, h]
        apply hinj
        rw [ac.embL_inv, ac.embL_act, ac.embL_inv, ac.embR_act]
        apply (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).injective
        have hi := LinearMap.congr_fun
          (ac.assoc_inter ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) a)))
          ((TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).symm (embR X Y Z w))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hi
        rw [hi, Coalgebra.coassoc_apply, LinearEquiv.apply_symm_apply] }
  { hom := homMap
    inv := invMap
    hom_inv_id := by
      apply LinearMap.ext; intro w
      have hinj : ∀ p q : (tensorObj (tensorObj X Y) Z).carrier,
          embL X Y Z p = embL X Y Z q → p = q := fun p q h => by
        rw [← ac.projL_embL p, ← ac.projL_embL q, h]
      apply hinj
      change embL X Y Z (projL X Y Z ((TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).symm
        (embR X Y Z (projR X Y Z (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier (embL X Y Z w)))))) = _
      rw [ac.embL_inv, ac.embR_hom, LinearEquiv.symm_apply_apply]
      rfl
    inv_hom_id := by
      apply LinearMap.ext; intro w
      have hinj : ∀ p q : (tensorObj X (tensorObj Y Z)).carrier,
          embR X Y Z p = embR X Y Z q → p = q := fun p q h => by
        rw [← ac.projR_embR p, ← ac.projR_embR q, h]
      apply hinj
      change embR X Y Z (projR X Y Z (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier
        (embL X Y Z (projL X Y Z ((TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).symm (embR X Y Z w)))))) = _
      rw [ac.embR_hom, ac.embL_inv, LinearEquiv.apply_symm_apply]
      rfl }

/-- Left unitor isomorphism `A_t ⊗̂ X ≅ X` in `FdRep A`, sending `z ⊗ x ↦ z • x`. -/
noncomputable def leftUnitorRep {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    [WeakHopfAlgebra ℂ A] [Module.Finite ℂ A] (X : FdRep A) :
    tensorObj (tensorUnitObj A) X ≅ X :=
  have c1 := weakHopfCore1 A
  have c2 := weakHopfCore2 A
  let mkU : A → (tensorUnitObj A).carrier := fun a => ⟨targetCounit ℂ a, a, rfl⟩
  let evalL : (tensorUnitObj A).carrier ⊗[ℂ] X.carrier →ₗ[ℂ] X.carrier :=
    TensorProduct.lift
      (LinearMap.mk₂ ℂ
        (fun z x => z.1 • x)
        (fun z₁ z₂ x => add_smul z₁.1 z₂.1 x)
        (fun c z x => by
          change (c • z.1) • x = c • (z.1 • x)
          rw [smul_assoc])
        (fun z x₁ x₂ => smul_add z.1 x₁ x₂)
        (fun c z x => (lsmulRep X z.1).map_smul c x))
  let oneAt : (tensorUnitObj A).carrier := ⟨1, 1, c1.targetCounit_one⟩
  have heval_smul : ∀ (a : A) (u : (tensorUnitObj A).carrier ⊗[ℂ] X.carrier),
      evalL (actDelta (tensorUnitObj A) X a u) = a • evalL u := by
    intro a u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul z x =>
      rcases z with ⟨zv, w, hw⟩
      subst hw
      have hact : ∀ t : A ⊗[ℂ] A,
          evalL (actPair (tensorUnitObj A) X t (mkU w ⊗ₜ[ℂ] x)) =
            (LinearMap.mul' ℂ A
              (((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).rTensor A) t)) • x := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a₁ b₁ =>
          change targetCounit ℂ (a₁ * targetCounit ℂ w) • (b₁ • x) =
            (targetCounit ℂ (a₁ * targetCounit ℂ w) * b₁) • x
          rw [mul_smul]
        | add t₁ t₂ h₁ h₂ => simp [h₁, h₂, add_smul]
      change evalL (actPair (tensorUnitObj A) X (Coalgebra.comul (R := ℂ) a) (mkU w ⊗ₜ[ℂ] x)) = _
      rw [hact, c1.mul_targetCounit_mul_comul a w]
      change (a * targetCounit ℂ w) • x = a • (targetCounit ℂ w • x)
      rw [mul_smul]
    | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
  let homMap : (tensorObj (tensorUnitObj A) X).carrier →ₗ[A] X.carrier :=
    { toFun := fun z => evalL z.1
      map_add' := fun z₁ z₂ => map_add evalL z₁.1 z₂.1
      map_smul' := fun a z => heval_smul a z.1 }
  let invC : X.carrier →ₗ[ℂ] (tensorObj (tensorUnitObj A) X).carrier :=
    { toFun := fun x => projTensor (tensorUnitObj A) X (oneAt ⊗ₜ[ℂ] x)
      map_add' := fun x₁ x₂ => by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        rw [TensorProduct.tmul_smul, map_smul] }
  have hhom_inv : ∀ x : X.carrier, homMap (invC x) = x := by
    intro x
    change evalL (actDelta (tensorUnitObj A) X 1 (oneAt ⊗ₜ[ℂ] x)) = x
    rw [heval_smul, one_smul]
    change (1 : A) • x = x
    exact one_smul A x
  have hinv_hom : ∀ z : (tensorObj (tensorUnitObj A) X).carrier, invC (homMap z) = z := by
    intro z
    have hproj : ∀ u : (tensorUnitObj A).carrier ⊗[ℂ] X.carrier,
        invC (evalL u) = projTensor (tensorUnitObj A) X u := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul y x =>
        rcases y with ⟨yv, w, hw⟩
        subst hw
        apply Subtype.ext
        change (actDelta (tensorUnitObj A) X 1 (oneAt ⊗ₜ[ℂ] (targetCounit ℂ w • x))) =
          actDelta (tensorUnitObj A) X 1 (mkU w ⊗ₜ[ℂ] x)
        let G : A ⊗[ℂ] A →ₗ[ℂ] (tensorUnitObj A).carrier ⊗[ℂ] X.carrier :=
          TensorProduct.lift
            (LinearMap.mk₂ ℂ
              (fun a b => mkU a ⊗ₜ[ℂ] (b • x))
              (fun a₁ a₂ b => by
                have hadd : mkU (a₁ + a₂) = mkU a₁ + mkU a₂ := by
                  apply Subtype.ext; exact map_add _ a₁ a₂
                rw [hadd, TensorProduct.add_tmul])
              (fun c a b => by
                have hsm : mkU (c • a) = c • mkU a := by
                  apply Subtype.ext; exact map_smul _ c a
                rw [hsm, TensorProduct.smul_tmul'])
              (fun a b₁ b₂ => by rw [add_smul, TensorProduct.tmul_add])
              (fun c a b => by rw [smul_assoc, TensorProduct.tmul_smul]))
        have hG1 : ∀ t : A ⊗[ℂ] A,
            actPair (tensorUnitObj A) X t (oneAt ⊗ₜ[ℂ] (targetCounit ℂ w • x)) =
              G (t * ((1 : A) ⊗ₜ[ℂ] targetCounit ℂ w)) := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            change mkU (a * 1) ⊗ₜ[ℂ] (b • (targetCounit ℂ w • x)) =
              mkU (a * 1) ⊗ₜ[ℂ] ((b * targetCounit ℂ w) • x)
            rw [mul_smul]
          | add t₁ t₂ h₁ h₂ => simp [add_mul, h₁, h₂]
        have hG2 : ∀ t : A ⊗[ℂ] A,
            actPair (tensorUnitObj A) X t (mkU w ⊗ₜ[ℂ] x) =
              G (((LinearMap.mulRight ℂ (targetCounit ℂ w)).rTensor A) t) := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a b => rfl
          | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]
        have hG_tc : ∀ t : A ⊗[ℂ] A, G ((targetCounit ℂ).rTensor A t) = G t := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            change mkU (targetCounit ℂ a) ⊗ₜ[ℂ] (b • x) = mkU a ⊗ₜ[ℂ] (b • x)
            congr 1
            apply Subtype.ext
            simpa [one_mul] using c1.targetCounit_mul_targetCounit 1 a
          | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]
        change actPair (tensorUnitObj A) X (Coalgebra.comul (R := ℂ) (1 : A))
            (oneAt ⊗ₜ[ℂ] (targetCounit ℂ w • x)) =
          actPair (tensorUnitObj A) X (Coalgebra.comul (R := ℂ) (1 : A)) (mkU w ⊗ₜ[ℂ] x)
        rw [hG1, hG2]
        have hli := c2.leftUnitor_inv_id w
        have hG_mul : G (((targetCounit ℂ).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))) *
            ((1 : A) ⊗ₜ[ℂ] targetCounit ℂ w)) =
            G (Coalgebra.comul (R := ℂ) (1 : A) * ((1 : A) ⊗ₜ[ℂ] targetCounit ℂ w)) := by
          have hrew : ∀ t : A ⊗[ℂ] A,
              ((targetCounit ℂ).rTensor A t) * ((1 : A) ⊗ₜ[ℂ] targetCounit ℂ w) =
                (targetCounit ℂ).rTensor A (t * ((1 : A) ⊗ₜ[ℂ] targetCounit ℂ w)) := by
            intro t
            induction t using TensorProduct.induction_on with
            | zero => simp
            | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
            | add t₁ t₂ h₁ h₂ => simp [add_mul, h₁, h₂]
          rw [hrew, hG_tc]
        rw [← hG_mul, hli]
        have hrew2 :
            ((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).rTensor A)
              (Coalgebra.comul (R := ℂ) (1 : A)) =
            (targetCounit ℂ).rTensor A
              (((LinearMap.mulRight ℂ (targetCounit ℂ w)).rTensor A) (Coalgebra.comul (R := ℂ) (1 : A))) := by
          rw [LinearMap.rTensor_comp, LinearMap.comp_apply]
        rw [hrew2, hG_tc]
      | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
    change invC (evalL z.1) = z
    rw [hproj z.1]
    apply Subtype.ext
    exact congr_arg Subtype.val (one_smul A z)
  let invMap : X.carrier →ₗ[A] (tensorObj (tensorUnitObj A) X).carrier :=
    { toFun := invC
      map_add' := invC.map_add
      map_smul' := fun a x => by
        simp only [RingHom.id_apply]
        rw [← hinv_hom (invC (a • x)), ← hinv_hom (a • invC x)]
        congr 1
        rw [hhom_inv, homMap.map_smul, hhom_inv] }
  { hom := homMap
    inv := invMap
    hom_inv_id := by apply LinearMap.ext; intro z; exact hinv_hom z
    inv_hom_id := by apply LinearMap.ext; intro x; exact hhom_inv x }

/-- Right unitor isomorphism `X ⊗̂ A_t ≅ X` in `FdRep A`, sending `x ⊗ z ↦ ε̄_t(z) • x`. -/
noncomputable def rightUnitorRep {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    [WeakHopfAlgebra ℂ A] [Module.Finite ℂ A] (X : FdRep A) :
    tensorObj X (tensorUnitObj A) ≅ X :=
  have c1 := weakHopfCore1 A
  have c2 := weakHopfCore2 A
  let mkU : A → (tensorUnitObj A).carrier := fun a => ⟨targetCounit ℂ a, a, rfl⟩
  let evalR : X.carrier ⊗[ℂ] (tensorUnitObj A).carrier →ₗ[ℂ] X.carrier :=
    TensorProduct.lift
      (LinearMap.mk₂ ℂ
        (fun x z => targetCounitBar ℂ z.1 • x)
        (fun x₁ x₂ z => smul_add (targetCounitBar ℂ z.1) x₁ x₂)
        (fun c x z => (lsmulRep X (targetCounitBar ℂ z.1)).map_smul c x)
        (fun x z₁ z₂ => by
          change targetCounitBar ℂ (z₁.1 + z₂.1) • x = _
          rw [map_add, add_smul])
        (fun c x z => by
          change targetCounitBar ℂ (c • z.1) • x = _
          rw [map_smul, smul_assoc]))
  let oneAt : (tensorUnitObj A).carrier := ⟨1, 1, c1.targetCounit_one⟩
  have heval_smul : ∀ (a : A) (u : X.carrier ⊗[ℂ] (tensorUnitObj A).carrier),
      evalR (actDelta X (tensorUnitObj A) a u) = a • evalR u := by
    intro a u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x z =>
      rcases z with ⟨zv, w, hw⟩
      subst hw
      have hact : ∀ t : A ⊗[ℂ] A,
          evalR (actPair X (tensorUnitObj A) t (x ⊗ₜ[ℂ] mkU w)) =
            (LinearMap.mul' ℂ A
              (TensorProduct.comm ℂ A A
                (((targetCounitBar ℂ ∘ₗ targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A) t))) • x := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a₁ b₁ =>
          change targetCounitBar ℂ (targetCounit ℂ (b₁ * targetCounit ℂ w)) • (a₁ • x) =
            (targetCounitBar ℂ (targetCounit ℂ (b₁ * targetCounit ℂ w)) * a₁) • x
          rw [mul_smul]
        | add t₁ t₂ h₁ h₂ => simp [h₁, h₂, add_smul]
      change evalR (actPair X (tensorUnitObj A) (Coalgebra.comul (R := ℂ) a) (x ⊗ₜ[ℂ] mkU w)) = _
      rw [hact, c1.mul_targetCounitBar_comul a w]
      change (a * targetCounitBar ℂ (targetCounit ℂ w)) • x =
        a • (targetCounitBar ℂ (targetCounit ℂ w) • x)
      rw [mul_smul]
    | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
  let homMap : (tensorObj X (tensorUnitObj A)).carrier →ₗ[A] X.carrier :=
    { toFun := fun z => evalR z.1
      map_add' := fun z₁ z₂ => map_add evalR z₁.1 z₂.1
      map_smul' := fun a z => heval_smul a z.1 }
  let invC : X.carrier →ₗ[ℂ] (tensorObj X (tensorUnitObj A)).carrier :=
    { toFun := fun x => projTensor X (tensorUnitObj A) (x ⊗ₜ[ℂ] oneAt)
      map_add' := fun x₁ x₂ => by rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        rw [← TensorProduct.smul_tmul', map_smul] }
  have hhom_inv : ∀ x : X.carrier, homMap (invC x) = x := by
    intro x
    change evalR (actDelta X (tensorUnitObj A) 1 (x ⊗ₜ[ℂ] oneAt)) = x
    rw [heval_smul, one_smul]
    have htcb1 : targetCounitBar ℂ (1 : A) = 1 := by
      have h1 : (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ (1 : A)) = Coalgebra.counit (R := ℂ) := by
        ext a; simp
      change TensorProduct.rid ℂ A
        (((Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ (1 : A)).lTensor A)
          (Coalgebra.comul (R := ℂ) (1 : A))) = 1
      rw [h1]
      have h := LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := ℂ) (A := A)) (1 : A)
      simp only [LinearMap.comp_apply] at h
      rw [h]; simp
    change targetCounitBar ℂ (1 : A) • x = x
    rw [htcb1, one_smul]
  have hinv_hom : ∀ z : (tensorObj X (tensorUnitObj A)).carrier, invC (homMap z) = z := by
    intro z
    have hproj : ∀ u : X.carrier ⊗[ℂ] (tensorUnitObj A).carrier,
        invC (evalR u) = projTensor X (tensorUnitObj A) u := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rcases y with ⟨yv, w, hw⟩
        subst hw
        apply Subtype.ext
        change actDelta X (tensorUnitObj A) 1 ((targetCounitBar ℂ (targetCounit ℂ w) • x) ⊗ₜ[ℂ] oneAt) =
          actDelta X (tensorUnitObj A) 1 (x ⊗ₜ[ℂ] mkU w)
        let G : A ⊗[ℂ] A →ₗ[ℂ] X.carrier ⊗[ℂ] (tensorUnitObj A).carrier :=
          TensorProduct.lift
            (LinearMap.mk₂ ℂ
              (fun a b => (a • x) ⊗ₜ[ℂ] mkU b)
              (fun a₁ a₂ b => by rw [add_smul, TensorProduct.add_tmul])
              (fun c a b => by rw [smul_assoc, TensorProduct.smul_tmul'])
              (fun a b₁ b₂ => by
                have hadd : mkU (b₁ + b₂) = mkU b₁ + mkU b₂ := by
                  apply Subtype.ext; exact map_add _ b₁ b₂
                rw [hadd, TensorProduct.tmul_add])
              (fun c a b => by
                have hsm : mkU (c • b) = c • mkU b := by
                  apply Subtype.ext; exact map_smul _ c b
                rw [hsm, TensorProduct.tmul_smul]))
        have hG1 : ∀ t : A ⊗[ℂ] A,
            actPair X (tensorUnitObj A) t ((targetCounitBar ℂ (targetCounit ℂ w) • x) ⊗ₜ[ℂ] oneAt) =
              G (((LinearMap.mulRight ℂ (targetCounitBar ℂ (targetCounit ℂ w))).rTensor A) t) := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            change (a • (targetCounitBar ℂ (targetCounit ℂ w) • x)) ⊗ₜ[ℂ] mkU (b * 1) =
              ((a * targetCounitBar ℂ (targetCounit ℂ w)) • x) ⊗ₜ[ℂ] mkU b
            congr 1
            · rw [mul_smul]
            · apply Subtype.ext; change targetCounit ℂ (b * 1) = targetCounit ℂ b; rw [mul_one]
          | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]
        have hG2 : ∀ t : A ⊗[ℂ] A,
            actPair X (tensorUnitObj A) t (x ⊗ₜ[ℂ] mkU w) =
              G (((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A) t) := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            change (a • x) ⊗ₜ[ℂ] mkU (b * targetCounit ℂ w) =
              (a • x) ⊗ₜ[ℂ] mkU (targetCounit ℂ (b * targetCounit ℂ w))
            congr 1
            apply Subtype.ext
            change targetCounit ℂ (b * targetCounit ℂ w) = targetCounit ℂ (targetCounit ℂ (b * targetCounit ℂ w))
            simpa [one_mul] using (c1.targetCounit_mul_targetCounit 1 (b * targetCounit ℂ w)).symm
          | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]
        change actPair X (tensorUnitObj A) (Coalgebra.comul (R := ℂ) (1 : A))
            ((targetCounitBar ℂ (targetCounit ℂ w) • x) ⊗ₜ[ℂ] oneAt) =
          actPair X (tensorUnitObj A) (Coalgebra.comul (R := ℂ) (1 : A)) (x ⊗ₜ[ℂ] mkU w)
        rw [hG1, hG2]
        have hri := c2.rightUnitor_inv_id w
        rw [c1.targetCounit_lTensor_comul_one] at hri
        rw [hri]
      | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
    change invC (evalR z.1) = z
    rw [hproj z.1]
    apply Subtype.ext
    exact congr_arg Subtype.val (one_smul A z)
  let invMap : X.carrier →ₗ[A] (tensorObj X (tensorUnitObj A)).carrier :=
    { toFun := invC
      map_add' := invC.map_add
      map_smul' := fun a x => by
        simp only [RingHom.id_apply]
        rw [← hinv_hom (invC (a • x)), ← hinv_hom (a • invC x)]
        congr 1
        rw [hhom_inv, homMap.map_smul, hhom_inv] }
  { hom := homMap
    inv := invMap
    hom_inv_id := by apply LinearMap.ext; intro z; exact hinv_hom z
    inv_hom_id := by apply LinearMap.ext; intro x; exact hhom_inv x }

/-- Monoidal category structure on `FdRep A` for any finite-dimensional weak Hopf algebra `A`. -/
noncomputable instance instMonoidalCategoryFdRep (A : Type) [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    [WeakHopfAlgebra ℂ A] [Module.Finite ℂ A] : MonoidalCategory (FdRep A) where
  tensorObj := tensorObj
  whiskerLeft := @whiskerLeftRep A _ _ _ _
  whiskerRight := @whiskerRightRep A _ _ _ _
  tensorUnit := tensorUnitObj A
  associator := associatorRep
  leftUnitor := leftUnitorRep
  rightUnitor := rightUnitorRep
  whiskerLeft_id X Y := by
    apply LinearMap.ext; intro z
    apply Subtype.ext
    change ((LinearMap.id : Y.carrier →ₗ[A] Y.carrier).restrictScalars ℂ).lTensor X.carrier z.1 = z.1
    simp
  id_whiskerRight X Y := by
    apply LinearMap.ext; intro z
    apply Subtype.ext
    change ((LinearMap.id : X.carrier →ₗ[A] X.carrier).restrictScalars ℂ).rTensor Y.carrier z.1 = z.1
    simp
  id_tensorHom_id X₁ X₂ := by
    apply LinearMap.ext; intro z
    apply Subtype.ext
    change ((LinearMap.id : X₂.carrier →ₗ[A] X₂.carrier).restrictScalars ℂ).lTensor X₁.carrier
      (((LinearMap.id : X₁.carrier →ₗ[A] X₁.carrier).restrictScalars ℂ).rTensor X₂.carrier z.1) = z.1
    simp
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    apply LinearMap.ext; intro z
    apply Subtype.ext
    change ((g₂.restrictScalars ℂ).lTensor _)
      (((g₁.restrictScalars ℂ).rTensor _)
        (((f₂.restrictScalars ℂ).lTensor _)
          (((f₁.restrictScalars ℂ).rTensor _) z.1))) =
      (((g₂.comp f₂).restrictScalars ℂ).lTensor _)
        ((((g₁.comp f₁).restrictScalars ℂ).rTensor _) z.1)
    induction z.1 using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add u v hu hv => simp [hu, hv]
  associator_naturality f₁ f₂ f₃ := by
    rename_i X₁ X₂ X₃ Y₁ Y₂ Y₃
    let acX := assocCore X₁ X₂ X₃
    let acY := assocCore Y₁ Y₂ Y₃
    let fl₁ : X₁.carrier →ₗ[A] Y₁.carrier := f₁
    let fl₂ : X₂.carrier →ₗ[A] Y₂.carrier := f₂
    let fl₃ : X₃.carrier →ₗ[A] Y₃.carrier := f₃
    apply LinearMap.ext; intro w
    have hinj : ∀ a b : (tensorObj Y₁ (tensorObj Y₂ Y₃)).carrier,
        embR Y₁ Y₂ Y₃ a = embR Y₁ Y₂ Y₃ b → a = b := by
      intro a b h
      rw [← acY.projR_embR a, ← acY.projR_embR b, h]
    apply hinj
    change embR Y₁ Y₂ Y₃ (FdRep.toLinearMap (associatorRep Y₁ Y₂ Y₃).hom
        (FdRep.toLinearMap (whiskerLeftRep (tensorObj Y₁ Y₂) f₃)
          (FdRep.toLinearMap (whiskerRightRep ((FdRep.toLinearMap (whiskerLeftRep Y₁ f₂)).comp (FdRep.toLinearMap (whiskerRightRep f₁ X₂))) X₃) w))) =
      embR Y₁ Y₂ Y₃ (FdRep.toLinearMap (whiskerLeftRep Y₁ ((FdRep.toLinearMap (whiskerLeftRep Y₂ f₃)).comp (FdRep.toLinearMap (whiskerRightRep f₂ X₃))))
        (FdRep.toLinearMap (whiskerRightRep f₁ (tensorObj X₂ X₃)) (FdRep.toLinearMap (associatorRep X₁ X₂ X₃).hom w)))
    change embR Y₁ Y₂ Y₃ (projR Y₁ Y₂ Y₃ (TensorProduct.assoc ℂ Y₁.carrier Y₂.carrier Y₃.carrier
        (embL Y₁ Y₂ Y₃ (FdRep.toLinearMap (whiskerLeftRep (tensorObj Y₁ Y₂) f₃)
          (FdRep.toLinearMap (whiskerRightRep ((FdRep.toLinearMap (whiskerLeftRep Y₁ f₂)).comp (FdRep.toLinearMap (whiskerRightRep f₁ X₂))) X₃) w))))) = _
    rw [acY.embR_hom]
    have hL : embL Y₁ Y₂ Y₃
        (FdRep.toLinearMap (whiskerLeftRep (tensorObj Y₁ Y₂) f₃)
          (FdRep.toLinearMap (whiskerRightRep ((FdRep.toLinearMap (whiskerLeftRep Y₁ f₂)).comp (FdRep.toLinearMap (whiskerRightRep f₁ X₂))) X₃) w)) =
        TensorProduct.map
          (TensorProduct.map (fl₁.restrictScalars ℂ) (fl₂.restrictScalars ℂ))
          (fl₃.restrictScalars ℂ) (embL X₁ X₂ X₃ w) := by
      have hgen : ∀ u : (tensorObj X₁ X₂).carrier ⊗[ℂ] X₃.carrier,
          ((tensorSubtype Y₁ Y₂).rTensor Y₃.carrier)
            (((fl₃.restrictScalars ℂ).lTensor (tensorObj Y₁ Y₂).carrier)
              ((((FdRep.toLinearMap (whiskerLeftRep Y₁ f₂)).comp (FdRep.toLinearMap (whiskerRightRep f₁ X₂))).restrictScalars ℂ).rTensor X₃.carrier u)) =
          TensorProduct.map
            (TensorProduct.map (fl₁.restrictScalars ℂ) (fl₂.restrictScalars ℂ))
            (fl₃.restrictScalars ℂ) (((tensorSubtype X₁ X₂).rTensor X₃.carrier) u) := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul xy z =>
          change ((fl₂.restrictScalars ℂ).lTensor Y₁.carrier
              ((fl₁.restrictScalars ℂ).rTensor X₂.carrier xy.1)) ⊗ₜ[ℂ] fl₃ z =
            (TensorProduct.map (fl₁.restrictScalars ℂ) (fl₂.restrictScalars ℂ) xy.1) ⊗ₜ[ℂ] fl₃ z
          congr 1
          have hxy : ∀ p : X₁.carrier ⊗[ℂ] X₂.carrier,
              (fl₂.restrictScalars ℂ).lTensor Y₁.carrier ((fl₁.restrictScalars ℂ).rTensor X₂.carrier p) =
                TensorProduct.map (fl₁.restrictScalars ℂ) (fl₂.restrictScalars ℂ) p := by
            intro p
            induction p using TensorProduct.induction_on with
            | zero => simp
            | tmul x y => simp
            | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
          exact hxy xy.1
        | add u₁ u₂ hu₁ hu₂ => rw [map_add, map_add, map_add, map_add, map_add, hu₁, hu₂]
      exact hgen w.1
    have hR : embR Y₁ Y₂ Y₃
        (FdRep.toLinearMap (whiskerLeftRep Y₁ ((FdRep.toLinearMap (whiskerLeftRep Y₂ f₃)).comp (FdRep.toLinearMap (whiskerRightRep f₂ X₃))))
          (FdRep.toLinearMap (whiskerRightRep f₁ (tensorObj X₂ X₃)) (FdRep.toLinearMap (associatorRep X₁ X₂ X₃).hom w))) =
        TensorProduct.map (fl₁.restrictScalars ℂ)
          (TensorProduct.map (fl₂.restrictScalars ℂ) (fl₃.restrictScalars ℂ))
          (embR X₁ X₂ X₃ (FdRep.toLinearMap (associatorRep X₁ X₂ X₃).hom w)) := by
      have hgen : ∀ u : X₁.carrier ⊗[ℂ] (tensorObj X₂ X₃).carrier,
          ((tensorSubtype Y₂ Y₃).lTensor Y₁.carrier)
            ((((FdRep.toLinearMap (whiskerLeftRep Y₂ f₃)).comp (FdRep.toLinearMap (whiskerRightRep f₂ X₃))).restrictScalars ℂ).lTensor Y₁.carrier
              (((fl₁.restrictScalars ℂ).rTensor (tensorObj X₂ X₃).carrier) u)) =
          TensorProduct.map (fl₁.restrictScalars ℂ)
            (TensorProduct.map (fl₂.restrictScalars ℂ) (fl₃.restrictScalars ℂ))
            (((tensorSubtype X₂ X₃).lTensor X₁.carrier) u) := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul x yz =>
          change fl₁ x ⊗ₜ[ℂ] ((fl₃.restrictScalars ℂ).lTensor Y₂.carrier
              ((fl₂.restrictScalars ℂ).rTensor X₃.carrier yz.1)) =
            fl₁ x ⊗ₜ[ℂ] (TensorProduct.map (fl₂.restrictScalars ℂ) (fl₃.restrictScalars ℂ) yz.1)
          congr 1
          have hyz : ∀ p : X₂.carrier ⊗[ℂ] X₃.carrier,
              (fl₃.restrictScalars ℂ).lTensor Y₂.carrier ((fl₂.restrictScalars ℂ).rTensor X₃.carrier p) =
                TensorProduct.map (fl₂.restrictScalars ℂ) (fl₃.restrictScalars ℂ) p := by
            intro p
            induction p using TensorProduct.induction_on with
            | zero => simp
            | tmul y z => simp
            | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
          exact hyz yz.1
        | add u₁ u₂ hu₁ hu₂ => rw [map_add, map_add, map_add, map_add, map_add, hu₁, hu₂]
      exact hgen (FdRep.toLinearMap (associatorRep X₁ X₂ X₃).hom w).1
    rw [hL, hR]
    change _ = TensorProduct.map (fl₁.restrictScalars ℂ)
        (TensorProduct.map (fl₂.restrictScalars ℂ) (fl₃.restrictScalars ℂ))
        (embR X₁ X₂ X₃ (projR X₁ X₂ X₃ (TensorProduct.assoc ℂ X₁.carrier X₂.carrier X₃.carrier
          (embL X₁ X₂ X₃ w))))
    rw [acX.embR_hom]
    have hnat : ∀ t : (X₁.carrier ⊗[ℂ] X₂.carrier) ⊗[ℂ] X₃.carrier,
        TensorProduct.assoc ℂ Y₁.carrier Y₂.carrier Y₃.carrier
          (TensorProduct.map
            (TensorProduct.map (fl₁.restrictScalars ℂ) (fl₂.restrictScalars ℂ))
            (fl₃.restrictScalars ℂ) t) =
        TensorProduct.map (fl₁.restrictScalars ℂ)
          (TensorProduct.map (fl₂.restrictScalars ℂ) (fl₃.restrictScalars ℂ))
          (TensorProduct.assoc ℂ X₁.carrier X₂.carrier X₃.carrier t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul xy z =>
        induction xy using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp
        | add u v hu hv =>
          rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hu, hv]
      | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    exact hnat (embL X₁ X₂ X₃ w)
  leftUnitor_naturality f := by
    rename_i X Y
    let fl : X.carrier →ₗ[A] Y.carrier := f
    apply LinearMap.ext; intro z
    let evalX : (tensorUnitObj A).carrier ⊗[ℂ] X.carrier →ₗ[ℂ] X.carrier :=
      TensorProduct.lift
        (LinearMap.mk₂ ℂ (fun u x => u.1 • x)
          (fun u₁ u₂ x => add_smul u₁.1 u₂.1 x)
          (fun c u x => by change (c • u.1) • x = c • (u.1 • x); rw [smul_assoc])
          (fun u x₁ x₂ => smul_add u.1 x₁ x₂)
          (fun c u x => (lsmulRep X u.1).map_smul c x))
    let evalY : (tensorUnitObj A).carrier ⊗[ℂ] Y.carrier →ₗ[ℂ] Y.carrier :=
      TensorProduct.lift
        (LinearMap.mk₂ ℂ (fun u y => u.1 • y)
          (fun u₁ u₂ y => add_smul u₁.1 u₂.1 y)
          (fun c u y => by change (c • u.1) • y = c • (u.1 • y); rw [smul_assoc])
          (fun u y₁ y₂ => smul_add u.1 y₁ y₂)
          (fun c u y => (lsmulRep Y u.1).map_smul c y))
    have hgen : ∀ t : (tensorUnitObj A).carrier ⊗[ℂ] X.carrier,
        evalY ((fl.restrictScalars ℂ).lTensor (tensorUnitObj A).carrier t) = fl (evalX t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u x =>
        change u.1 • fl x = fl (u.1 • x)
        exact (fl.map_smul u.1 x).symm
      | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    exact hgen z.1
  rightUnitor_naturality f := by
    rename_i X Y
    let fl : X.carrier →ₗ[A] Y.carrier := f
    apply LinearMap.ext; intro z
    let evalX : X.carrier ⊗[ℂ] (tensorUnitObj A).carrier →ₗ[ℂ] X.carrier :=
      TensorProduct.lift
        (LinearMap.mk₂ ℂ (fun x u => targetCounitBar ℂ u.1 • x)
          (fun x₁ x₂ u => smul_add (targetCounitBar ℂ u.1) x₁ x₂)
          (fun c x u => (lsmulRep X (targetCounitBar ℂ u.1)).map_smul c x)
          (fun x u₁ u₂ => by change targetCounitBar ℂ (u₁.1 + u₂.1) • x = _; rw [map_add, add_smul])
          (fun c x u => by change targetCounitBar ℂ (c • u.1) • x = _; rw [map_smul, smul_assoc]))
    let evalY : Y.carrier ⊗[ℂ] (tensorUnitObj A).carrier →ₗ[ℂ] Y.carrier :=
      TensorProduct.lift
        (LinearMap.mk₂ ℂ (fun y u => targetCounitBar ℂ u.1 • y)
          (fun y₁ y₂ u => smul_add (targetCounitBar ℂ u.1) y₁ y₂)
          (fun c y u => (lsmulRep Y (targetCounitBar ℂ u.1)).map_smul c y)
          (fun y u₁ u₂ => by change targetCounitBar ℂ (u₁.1 + u₂.1) • y = _; rw [map_add, add_smul])
          (fun c y u => by change targetCounitBar ℂ (c • u.1) • y = _; rw [map_smul, smul_assoc]))
    have hgen : ∀ t : X.carrier ⊗[ℂ] (tensorUnitObj A).carrier,
        evalY ((fl.restrictScalars ℂ).rTensor (tensorUnitObj A).carrier t) = fl (evalX t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x u =>
        change targetCounitBar ℂ u.1 • fl x = fl (targetCounitBar ℂ u.1 • x)
        exact (fl.map_smul (targetCounitBar ℂ u.1) x).symm
      | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    exact hgen z.1
  pentagon W X Y Z := by
    apply LinearMap.ext; intro u
    let acWXY := assocCore W X Y
    let acXYZ := assocCore X Y Z
    let acW_XY_Z := assocCore W (tensorObj X Y) Z
    let acWX_Y_Z := assocCore (tensorObj W X) Y Z
    let acW_X_YZ := assocCore W X (tensorObj Y Z)
    let emb4R : (tensorObj W (tensorObj X (tensorObj Y Z))).carrier →ₗ[ℂ]
        W.carrier ⊗[ℂ] (X.carrier ⊗[ℂ] (Y.carrier ⊗[ℂ] Z.carrier)) :=
      ((embR X Y Z).lTensor W.carrier).comp (tensorSubtype W (tensorObj X (tensorObj Y Z)))
    let proj4R : W.carrier ⊗[ℂ] (X.carrier ⊗[ℂ] (Y.carrier ⊗[ℂ] Z.carrier)) →ₗ[ℂ]
        (tensorObj W (tensorObj X (tensorObj Y Z))).carrier :=
      (projTensor W (tensorObj X (tensorObj Y Z))).comp ((projR X Y Z).lTensor W.carrier)
    have hret4 : ∀ v : (tensorObj W (tensorObj X (tensorObj Y Z))).carrier,
        proj4R (emb4R v) = v := by
      intro v
      have hpr : (projR X Y Z).comp (embR X Y Z) = LinearMap.id := by
        ext z; exact acXYZ.projR_embR z
      change projTensor W (tensorObj X (tensorObj Y Z))
        (((projR X Y Z).lTensor W.carrier) (((embR X Y Z).lTensor W.carrier) v.1)) = v
      have h1 : ((projR X Y Z).lTensor W.carrier) (((embR X Y Z).lTensor W.carrier) v.1) = v.1 := by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hpr, LinearMap.lTensor_id,
          LinearMap.id_apply]
      rw [h1]
      apply Subtype.ext
      exact congr_arg Subtype.val (one_smul A v)
    have hinj4 : ∀ a b : (tensorObj W (tensorObj X (tensorObj Y Z))).carrier,
        emb4R a = emb4R b → a = b := by
      intro a b h
      rw [← hret4 a, ← hret4 b, h]
    apply hinj4
    let emb4L : (tensorObj (tensorObj (tensorObj W X) Y) Z).carrier →ₗ[ℂ]
        ((W.carrier ⊗[ℂ] X.carrier) ⊗[ℂ] Y.carrier) ⊗[ℂ] Z.carrier :=
      ((embL W X Y).rTensor Z.carrier).comp (tensorSubtype (tensorObj (tensorObj W X) Y) Z)
    have hLHS :
        emb4R (FdRep.toLinearMap (whiskerLeftRep W (associatorRep X Y Z).hom)
          (FdRep.toLinearMap (associatorRep W (tensorObj X Y) Z).hom
            (FdRep.toLinearMap (whiskerRightRep (associatorRep W X Y).hom Z) u))) =
        ((TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap.lTensor W.carrier)
          (TensorProduct.assoc ℂ W.carrier (X.carrier ⊗[ℂ] Y.carrier) Z.carrier
            (((TensorProduct.assoc ℂ W.carrier X.carrier Y.carrier).toLinearMap.rTensor Z.carrier)
              (emb4L u))) := by
      have h1 :
          emb4R (FdRep.toLinearMap (whiskerLeftRep W (associatorRep X Y Z).hom)
            (FdRep.toLinearMap (associatorRep W (tensorObj X Y) Z).hom
              (FdRep.toLinearMap (whiskerRightRep (associatorRep W X Y).hom Z) u))) =
          ((TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap.lTensor W.carrier)
            (((tensorSubtype X Y).rTensor Z.carrier).lTensor W.carrier
              (embR W (tensorObj X Y) Z
                (FdRep.toLinearMap (associatorRep W (tensorObj X Y) Z).hom
                  (FdRep.toLinearMap (whiskerRightRep (associatorRep W X Y).hom Z) u)))) := by
        change ((embR X Y Z).lTensor W.carrier)
          ((((FdRep.toLinearMap (associatorRep X Y Z).hom).restrictScalars ℂ).lTensor W.carrier)
            ((FdRep.toLinearMap (associatorRep W (tensorObj X Y) Z).hom
              (FdRep.toLinearMap (whiskerRightRep (associatorRep W X Y).hom Z) u)).1)) = _
        have hcomp :
            embR X Y Z ∘ₗ ((FdRep.toLinearMap (associatorRep X Y Z).hom).restrictScalars ℂ) =
            (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap ∘ₗ embL X Y Z := by
          ext v; exact acXYZ.embR_hom v
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hcomp, LinearMap.lTensor_comp]
        simp only [LinearMap.comp_apply, embL, embR, LinearMap.lTensor_comp]
        rfl
      rw [h1]
      change ((TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap.lTensor W.carrier)
        (((tensorSubtype X Y).rTensor Z.carrier).lTensor W.carrier
          (embR W (tensorObj X Y) Z (projR W (tensorObj X Y) Z
            (TensorProduct.assoc ℂ W.carrier (tensorObj X Y).carrier Z.carrier
              (embL W (tensorObj X Y) Z (FdRep.toLinearMap (whiskerRightRep (associatorRep W X Y).hom Z) u)))))) = _
      rw [acW_XY_Z.embR_hom]
      congr 1
      have h3 : ∀ t : (W.carrier ⊗[ℂ] (tensorObj X Y).carrier) ⊗[ℂ] Z.carrier,
          ((tensorSubtype X Y).rTensor Z.carrier).lTensor W.carrier
            (TensorProduct.assoc ℂ W.carrier (tensorObj X Y).carrier Z.carrier t) =
          TensorProduct.assoc ℂ W.carrier (X.carrier ⊗[ℂ] Y.carrier) Z.carrier
            ((((tensorSubtype X Y).lTensor W.carrier).rTensor Z.carrier) t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul wxy z =>
          induction wxy using TensorProduct.induction_on with
          | zero => simp
          | tmul w xy => simp
          | add p q hp hq => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hp, hq]
        | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
      rw [h3]
      congr 1
      change (((tensorSubtype X Y).lTensor W.carrier).rTensor Z.carrier)
        (((tensorSubtype W (tensorObj X Y)).rTensor Z.carrier)
          ((((FdRep.toLinearMap (associatorRep W X Y).hom).restrictScalars ℂ).rTensor Z.carrier) u.1)) = _
      have hcomp2 :
          (embR W X Y) ∘ₗ ((FdRep.toLinearMap (associatorRep W X Y).hom).restrictScalars ℂ) =
          (TensorProduct.assoc ℂ W.carrier X.carrier Y.carrier).toLinearMap ∘ₗ embL W X Y := by
        ext v; exact acWXY.embR_hom v
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      change ((embR W X Y).rTensor Z.carrier) ((((FdRep.toLinearMap (associatorRep W X Y).hom).restrictScalars ℂ).rTensor Z.carrier) u.1) = _
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp2, LinearMap.rTensor_comp]
      rfl
    have hRHS :
        emb4R (FdRep.toLinearMap (associatorRep W X (tensorObj Y Z)).hom
          (FdRep.toLinearMap (associatorRep (tensorObj W X) Y Z).hom u)) =
        (TensorProduct.assoc ℂ W.carrier X.carrier (Y.carrier ⊗[ℂ] Z.carrier))
          (TensorProduct.assoc ℂ (W.carrier ⊗[ℂ] X.carrier) Y.carrier Z.carrier (emb4L u)) := by
      have h1 :
          emb4R (FdRep.toLinearMap (associatorRep W X (tensorObj Y Z)).hom
            (FdRep.toLinearMap (associatorRep (tensorObj W X) Y Z).hom u)) =
          (((tensorSubtype Y Z).lTensor X.carrier).lTensor W.carrier)
            (embR W X (tensorObj Y Z)
              (FdRep.toLinearMap (associatorRep W X (tensorObj Y Z)).hom
                (FdRep.toLinearMap (associatorRep (tensorObj W X) Y Z).hom u))) := by
        change ((embR X Y Z).lTensor W.carrier)
          (FdRep.toLinearMap (associatorRep W X (tensorObj Y Z)).hom (FdRep.toLinearMap (associatorRep (tensorObj W X) Y Z).hom u)).1 = _
        have hcomp : embR X Y Z = ((tensorSubtype Y Z).lTensor X.carrier).comp (tensorSubtype X (tensorObj Y Z)) := rfl
        rw [hcomp, LinearMap.lTensor_comp]
        rfl
      rw [h1]
      change (((tensorSubtype Y Z).lTensor X.carrier).lTensor W.carrier)
        (embR W X (tensorObj Y Z) (projR W X (tensorObj Y Z)
          (TensorProduct.assoc ℂ W.carrier X.carrier (tensorObj Y Z).carrier
            (embL W X (tensorObj Y Z) (FdRep.toLinearMap (associatorRep (tensorObj W X) Y Z).hom u))))) = _
      rw [acW_X_YZ.embR_hom]
      have h2 : ∀ t : (W.carrier ⊗[ℂ] X.carrier) ⊗[ℂ] (tensorObj Y Z).carrier,
          (((tensorSubtype Y Z).lTensor X.carrier).lTensor W.carrier)
            (TensorProduct.assoc ℂ W.carrier X.carrier (tensorObj Y Z).carrier t) =
          TensorProduct.assoc ℂ W.carrier X.carrier (Y.carrier ⊗[ℂ] Z.carrier)
            (((tensorSubtype Y Z).lTensor (W.carrier ⊗[ℂ] X.carrier)) t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul wx yz =>
          induction wx using TensorProduct.induction_on with
          | zero => simp
          | tmul w x => simp
          | add p q hp hq => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hp, hq]
        | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
      rw [h2]
      congr 1
      have h3 : ∀ t : (tensorObj W X).carrier ⊗[ℂ] (tensorObj Y Z).carrier,
          ((tensorSubtype Y Z).lTensor (W.carrier ⊗[ℂ] X.carrier))
            (((tensorSubtype W X).rTensor (tensorObj Y Z).carrier) t) =
          ((tensorSubtype W X).rTensor (Y.carrier ⊗[ℂ] Z.carrier))
            (((tensorSubtype Y Z).lTensor (tensorObj W X).carrier) t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul wx yz => simp
        | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
      have h3' := h3 (FdRep.toLinearMap (associatorRep (tensorObj W X) Y Z).hom u).1
      change ((tensorSubtype Y Z).lTensor (W.carrier ⊗[ℂ] X.carrier))
          (((tensorSubtype W X).rTensor (tensorObj Y Z).carrier)
            (FdRep.toLinearMap (associatorRep (tensorObj W X) Y Z).hom u).1) = _
      rw [h3']
      change ((tensorSubtype W X).rTensor (Y.carrier ⊗[ℂ] Z.carrier))
        (embR (tensorObj W X) Y Z (projR (tensorObj W X) Y Z
          (TensorProduct.assoc ℂ (tensorObj W X).carrier Y.carrier Z.carrier
            (embL (tensorObj W X) Y Z u)))) = _
      rw [acWX_Y_Z.embR_hom]
      have h4 : ∀ t : (tensorObj (tensorObj W X) Y).carrier ⊗[ℂ] Z.carrier,
          ((tensorSubtype W X).rTensor (Y.carrier ⊗[ℂ] Z.carrier))
            (TensorProduct.assoc ℂ (tensorObj W X).carrier Y.carrier Z.carrier
              (((tensorSubtype (tensorObj W X) Y).rTensor Z.carrier) t)) =
          TensorProduct.assoc ℂ (W.carrier ⊗[ℂ] X.carrier) Y.carrier Z.carrier
            (((embL W X Y).rTensor Z.carrier) t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul wxy z =>
          change ((tensorSubtype W X).rTensor (Y.carrier ⊗[ℂ] Z.carrier))
              (TensorProduct.assoc ℂ (tensorObj W X).carrier Y.carrier Z.carrier (wxy.1 ⊗ₜ[ℂ] z)) =
            TensorProduct.assoc ℂ (W.carrier ⊗[ℂ] X.carrier) Y.carrier Z.carrier
              ((((tensorSubtype W X).rTensor Y.carrier) wxy.1) ⊗ₜ[ℂ] z)
          have hwxy : ∀ p : (tensorObj W X).carrier ⊗[ℂ] Y.carrier,
              ((tensorSubtype W X).rTensor (Y.carrier ⊗[ℂ] Z.carrier))
                (TensorProduct.assoc ℂ (tensorObj W X).carrier Y.carrier Z.carrier (p ⊗ₜ[ℂ] z)) =
              TensorProduct.assoc ℂ (W.carrier ⊗[ℂ] X.carrier) Y.carrier Z.carrier
                ((((tensorSubtype W X).rTensor Y.carrier) p) ⊗ₜ[ℂ] z) := by
            intro p
            induction p using TensorProduct.induction_on with
            | zero => simp
            | tmul wx y => simp
            | add a b ha hb =>
              rw [TensorProduct.add_tmul, map_add, map_add, map_add, TensorProduct.add_tmul,
                map_add, ha, hb]
          exact hwxy wxy.1
        | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
      exact h4 u.1
    change emb4R (FdRep.toLinearMap (whiskerLeftRep W (associatorRep X Y Z).hom)
        (FdRep.toLinearMap (associatorRep W (tensorObj X Y) Z).hom
          (FdRep.toLinearMap (whiskerRightRep (associatorRep W X Y).hom Z) u))) =
      emb4R (FdRep.toLinearMap (associatorRep W X (tensorObj Y Z)).hom
        (FdRep.toLinearMap (associatorRep (tensorObj W X) Y Z).hom u))
    rw [hLHS, hRHS]
    have hpent : ∀ t : ((W.carrier ⊗[ℂ] X.carrier) ⊗[ℂ] Y.carrier) ⊗[ℂ] Z.carrier,
        ((TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap.lTensor W.carrier)
          (TensorProduct.assoc ℂ W.carrier (X.carrier ⊗[ℂ] Y.carrier) Z.carrier
            (((TensorProduct.assoc ℂ W.carrier X.carrier Y.carrier).toLinearMap.rTensor Z.carrier) t)) =
        (TensorProduct.assoc ℂ W.carrier X.carrier (Y.carrier ⊗[ℂ] Z.carrier))
          (TensorProduct.assoc ℂ (W.carrier ⊗[ℂ] X.carrier) Y.carrier Z.carrier t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul wxy z =>
        induction wxy using TensorProduct.induction_on with
        | zero => simp
        | tmul wx y =>
          induction wx using TensorProduct.induction_on with
          | zero => simp
          | tmul w x => simp
          | add a b ha hb =>
            rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, map_add, map_add,
              map_add, ha, hb]
        | add a b ha hb =>
          rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, map_add, ha, hb]
      | add a b ha hb =>
        rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
    exact hpent (emb4L u)
  triangle X Y := by
    have c1 := weakHopfCore1 A
    have c2 := weakHopfCore2 A
    let ac := assocCore X (tensorUnitObj A) Y
    apply LinearMap.ext; intro u
    apply Subtype.ext
    let evalR : X.carrier ⊗[ℂ] (tensorUnitObj A).carrier →ₗ[ℂ] X.carrier :=
      TensorProduct.lift
        (LinearMap.mk₂ ℂ
          (fun x z => targetCounitBar ℂ z.1 • x)
          (fun x₁ x₂ z => smul_add (targetCounitBar ℂ z.1) x₁ x₂)
          (fun c x z => (lsmulRep X (targetCounitBar ℂ z.1)).map_smul c x)
          (fun x z₁ z₂ => by
            change targetCounitBar ℂ (z₁.1 + z₂.1) • x = _
            rw [map_add, add_smul])
          (fun c x z => by
            change targetCounitBar ℂ (c • z.1) • x = _
            rw [map_smul, smul_assoc]))
    let evalL : (tensorUnitObj A).carrier ⊗[ℂ] Y.carrier →ₗ[ℂ] Y.carrier :=
      TensorProduct.lift
        (LinearMap.mk₂ ℂ
          (fun z y => z.1 • y)
          (fun z₁ z₂ y => add_smul z₁.1 z₂.1 y)
          (fun c z y => by
            change (c • z.1) • y = c • (z.1 • y)
            rw [smul_assoc])
          (fun z y₁ y₂ => smul_add z.1 y₁ y₂)
          (fun c z y => (lsmulRep Y z.1).map_smul c y))
    have hLval :
        (FdRep.toLinearMap (whiskerLeftRep X (leftUnitorRep Y).hom)
          (FdRep.toLinearMap (associatorRep X (tensorUnitObj A) Y).hom u)).1 =
        (evalL.lTensor X.carrier)
          (TensorProduct.assoc ℂ X.carrier (tensorUnitObj A).carrier Y.carrier
            (embL X (tensorUnitObj A) Y u)) := by
      rw [← ac.embR_hom u]
      change (((FdRep.toLinearMap (leftUnitorRep Y).hom).restrictScalars ℂ).lTensor X.carrier)
          ((FdRep.toLinearMap (associatorRep X (tensorUnitObj A) Y).hom u).1) =
        (evalL.lTensor X.carrier)
          (((tensorSubtype (tensorUnitObj A) Y).lTensor X.carrier)
            ((FdRep.toLinearMap (associatorRep X (tensorUnitObj A) Y).hom u).1))
      have h1 := LinearMap.congr_fun
        (LinearMap.lTensor_comp X.carrier evalL (tensorSubtype (tensorUnitObj A) Y))
        ((FdRep.toLinearMap (associatorRep X (tensorUnitObj A) Y).hom u).1)
      exact h1
    have hRval :
        (FdRep.toLinearMap (whiskerRightRep (rightUnitorRep X).hom Y) u).1 =
        (evalR.rTensor Y.carrier) (embL X (tensorUnitObj A) Y u) := by
      change (((FdRep.toLinearMap (rightUnitorRep X).hom).restrictScalars ℂ).rTensor Y.carrier) u.1 =
        (evalR.rTensor Y.carrier) (((tensorSubtype X (tensorUnitObj A)).rTensor Y.carrier) u.1)
      have h1 := LinearMap.congr_fun
        (LinearMap.rTensor_comp Y.carrier evalR (tensorSubtype X (tensorUnitObj A))) u.1
      exact h1
    change (FdRep.toLinearMap (whiskerLeftRep X (leftUnitorRep Y).hom)
        (FdRep.toLinearMap (associatorRep X (tensorUnitObj A) Y).hom u)).1 =
      (FdRep.toLinearMap (whiskerRightRep (rightUnitorRep X).hom Y) u).1
    rw [hLval, hRval]
    have hfix : embL X (tensorUnitObj A) Y u =
        actTripleL X (tensorUnitObj A) Y
          ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A)))
          (embL X (tensorUnitObj A) Y u) := by
      calc embL X (tensorUnitObj A) Y u = embL X (tensorUnitObj A) Y ((1 : A) • u) := by rw [one_smul]
        _ = _ := ac.embL_act 1 u
    rw [hfix]
    have htri_gen : ∀ v : (X.carrier ⊗[ℂ] (tensorUnitObj A).carrier) ⊗[ℂ] Y.carrier,
        (evalL.lTensor X.carrier)
          (TensorProduct.assoc ℂ X.carrier (tensorUnitObj A).carrier Y.carrier
            (actTripleL X (tensorUnitObj A) Y
              ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))) v)) =
        (evalR.rTensor Y.carrier)
          (actTripleL X (tensorUnitObj A) Y
            ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))) v) := by
      intro v
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul xz y =>
        induction xz using TensorProduct.induction_on with
        | zero => simp
        | tmul x z =>
          let mkU : A → (tensorUnitObj A).carrier :=
            fun a => ⟨targetCounit ℂ a, LinearMap.mem_range.mpr ⟨a, rfl⟩⟩
          rcases LinearMap.mem_range.mp z.2 with ⟨w, hw⟩
          have hz : z = mkU w := Subtype.ext hw.symm
          rw [hz]
          let r := Coalgebra.Repr.arbitrary ℂ (1 : A)
          have hLHS_act :
              (evalL.lTensor X.carrier)
                (TensorProduct.assoc ℂ X.carrier (tensorUnitObj A).carrier Y.carrier
                  (actTripleL X (tensorUnitObj A) Y
                    ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A)))
                    ((x ⊗ₜ[ℂ] mkU w) ⊗ₜ[ℂ] y))) =
              actPair X Y (((LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A)
                (Coalgebra.comul (R := ℂ) (1 : A))) (x ⊗ₜ[ℂ] y) := by
            have hi := LinearMap.congr_fun
              (ac.assoc_inter ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A))))
              ((x ⊗ₜ[ℂ] mkU w) ⊗ₜ[ℂ] y)
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hi
            rw [hi, Coalgebra.coassoc_apply, ← r.eq]
            simp_rw [map_sum, LinearMap.sum_apply]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hinner : ∀ s : A ⊗[ℂ] A,
                (evalL.lTensor X.carrier)
                  (actTripleR X (tensorUnitObj A) Y (r.left i ⊗ₜ[ℂ] s)
                    (x ⊗ₜ[ℂ] (mkU w ⊗ₜ[ℂ] y))) =
                (r.left i • x) ⊗ₜ[ℂ]
                  ((LinearMap.mul' ℂ A (((targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).rTensor A) s)) • y) := by
              intro s
              induction s using TensorProduct.induction_on with
              | zero => simp
              | tmul b c =>
                change (r.left i • x) ⊗ₜ[ℂ] (targetCounit ℂ (b * targetCounit ℂ w) • (c • y)) =
                  (r.left i • x) ⊗ₜ[ℂ] ((targetCounit ℂ (b * targetCounit ℂ w) * c) • y)
                rw [mul_smul]
              | add s₁ s₂ h₁ h₂ => simp [TensorProduct.tmul_add, h₁, h₂, add_smul]
            rw [LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, hinner,
              c1.mul_targetCounit_mul_comul (r.right i) w]
            simp [actPair, lsmulRep]
          have hRHS_act :
              (evalR.rTensor Y.carrier)
                (actTripleL X (tensorUnitObj A) Y
                  ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (1 : A)))
                  ((x ⊗ₜ[ℂ] mkU w) ⊗ₜ[ℂ] y)) =
              actPair X Y (((LinearMap.mulRight ℂ (targetCounitBar ℂ (targetCounit ℂ w))).rTensor A)
                (Coalgebra.comul (R := ℂ) (1 : A))) (x ⊗ₜ[ℂ] y) := by
            rw [← r.eq]
            simp_rw [map_sum, LinearMap.sum_apply]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hinner : ∀ s : A ⊗[ℂ] A,
                (evalR.rTensor Y.carrier)
                  (actTripleL X (tensorUnitObj A) Y (s ⊗ₜ[ℂ] r.right i)
                    ((x ⊗ₜ[ℂ] mkU w) ⊗ₜ[ℂ] y)) =
                ((LinearMap.mul' ℂ A (TensorProduct.comm ℂ A A
                  (((targetCounitBar ℂ ∘ₗ targetCounit ℂ ∘ₗ LinearMap.mulRight ℂ (targetCounit ℂ w)).lTensor A) s))) • x) ⊗ₜ[ℂ]
                  (r.right i • y) := by
              intro s
              induction s using TensorProduct.induction_on with
              | zero => simp
              | tmul a b =>
                change (targetCounitBar ℂ (targetCounit ℂ (b * targetCounit ℂ w)) • (a • x)) ⊗ₜ[ℂ] (r.right i • y) =
                  ((targetCounitBar ℂ (targetCounit ℂ (b * targetCounit ℂ w)) * a) • x) ⊗ₜ[ℂ] (r.right i • y)
                rw [mul_smul]
              | add s₁ s₂ h₁ h₂ => simp [TensorProduct.add_tmul, h₁, h₂, add_smul]
            rw [LinearMap.rTensor_tmul, hinner, c1.mul_targetCounitBar_comul (r.left i) w]
            simp [actPair, lsmulRep]
          rw [hLHS_act, hRHS_act, c2.triangle_alg w]
        | add p q hp hq => simp [TensorProduct.add_tmul, hp, hq]
      | add p q hp hq => simp [hp, hq]
    exact htri_gen (embL X (tensorUnitObj A) Y u)

/-- A finite-dimensional complex weak Hopf algebra is fusion (connected) if its monoidal unit
representation `A_t` is simple. -/
def IsFusionWeakHopf (A : Type) [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    [WeakHopfAlgebra ℂ A] [Module.Finite ℂ A] : Prop :=
  IsSimpleModule A (tensorUnitObj A).carrier

/-- Two finite-dimensional weak Hopf algebras have monoidally equivalent representation categories. -/
def MonoidallyEquivalent (A B : Type)
    [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A] [Module.Finite ℂ A]
    [Ring B] [Algebra ℂ B] [Coalgebra ℂ B] [WeakHopfAlgebra ℂ B] [Module.Finite ℂ B] : Prop :=
  ∃ E : FdRep A ≌ FdRep B, Nonempty E.functor.Monoidal

/-- Isomorphism equivalence relation on finite-dimensional simple left `A`-modules. -/
def simpleIsoSetoid (A : Type) [Ring A] [Algebra ℂ A] :
    Setoid { V : FdRep A // IsSimpleModule A V.carrier } where
  r U V := Nonempty (U.1 ≅ V.1)
  iseqv :=
    { refl := fun U => ⟨Iso.refl U.1⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

/-- The type of isomorphism classes of finite-dimensional simple representations of `A`. -/
abbrev SimpleClass (A : Type) [Ring A] [Algebra ℂ A] : Type 1 :=
  Quotient (simpleIsoSetoid A)

/-- Two finite-dimensional complex semisimple weak Hopf algebras are Grothendieck equivalent if
their fusion (Grothendieck) rings are isomorphic as based rings: there is a bijection between
isomorphism classes of simple representations sending `[𝟙_A]` to `[𝟙_B]` and preserving all fusion
multiplicities `N_{X, Y}^Z = dim_ℂ Hom(Z, X ⊗̂ Y)`. -/
def IsGrothendieckEquiv (A B : Type)
    [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A] [Module.Finite ℂ A]
    [Ring B] [Algebra ℂ B] [Coalgebra ℂ B] [WeakHopfAlgebra ℂ B] [Module.Finite ℂ B] : Prop :=
  ∃ e : SimpleClass A ≃ SimpleClass B,
    (∀ (hA : IsSimpleModule A (tensorUnitObj A).carrier)
       (hB : IsSimpleModule B (tensorUnitObj B).carrier),
      e ⟦⟨tensorUnitObj A, hA⟩⟧ = ⟦⟨tensorUnitObj B, hB⟩⟧) ∧
    ∀ (X Y Z : { V : FdRep A // IsSimpleModule A V.carrier })
      (X' Y' Z' : { V : FdRep B // IsSimpleModule B V.carrier }),
      e ⟦X⟧ = ⟦X'⟧ → e ⟦Y⟧ = ⟦Y'⟧ → e ⟦Z⟧ = ⟦Z'⟧ →
      Module.finrank ℂ (Z.1.carrier →ₗ[A] (tensorObj X.1 Y.1).carrier) =
        Module.finrank ℂ (Z'.1.carrier →ₗ[B] (tensorObj X'.1 Y'.1).carrier)

/-- MathOverflow 328446: There exist a finite-dimensional complex semisimple ordinary Hopf algebra
`H` and a finite-dimensional complex semisimple strictly weak Hopf algebra `W` (both defining fusion
categories) that are Grothendieck equivalent, while `W` is genuinely strictly weak both
algebraically (`Δ(1) ≠ 1 ⊗ 1`) and categorically (`FdRep W` is not monoidally equivalent to
`FdRep H'` for any finite-dimensional complex ordinary Hopf algebra `H'`). -/
theorem main :
    ∃ (H : Type) (_ : Ring H) (_ : HopfAlgebra ℂ H) (_ : Module.Finite ℂ H) (_ : IsSemisimpleRing H)
      (W : Type) (_ : Ring W) (_ : Algebra ℂ W) (_ : Coalgebra ℂ W) (_ : WeakHopfAlgebra ℂ W)
      (_ : Module.Finite ℂ W) (_ : IsSemisimpleRing W),
      IsFusionWeakHopf H ∧
      IsFusionWeakHopf W ∧
      Coalgebra.comul (R := ℂ) (1 : W) ≠ (1 : W) ⊗ₜ[ℂ] (1 : W) ∧
      IsGrothendieckEquiv H W ∧
      ∀ (H' : Type) [Ring H'] [HopfAlgebra ℂ H'] [Module.Finite ℂ H'],
        ¬ MonoidallyEquivalent W H' := by
  sorry

end OMA.S_mo_328446
