import OMAStatements.S_mo_371724
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div

namespace OMA.P_mo_371724

open Polynomial OMA.S_mo_371724

noncomputable section

private def trivialExtRing (K B : Type) [Field K] [Ring B] [Algebra K B] :
    Ring (B × Module.Dual K B) :=
  { (inferInstance : AddCommGroup (B × Module.Dual K B)) with
    mul := trivialExtMul
    one := (1, 0)
    mul_assoc := fun x y z => by
      apply Prod.ext
      · exact mul_assoc x.1 y.1 z.1
      · ext b
        change (trivialExtMul (trivialExtMul x y) z).2 b = (trivialExtMul x (trivialExtMul y z)).2 b
        simp only [trivialExtMul, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
        ring
    one_mul := fun x => by
      apply Prod.ext
      · exact one_mul x.1
      · ext b
        change (trivialExtMul (1, 0) x).2 b = x.2 b
        simp [trivialExtMul]
    mul_one := fun x => by
      apply Prod.ext
      · exact mul_one x.1
      · ext b
        change (trivialExtMul x (1, 0)).2 b = x.2 b
        simp [trivialExtMul]
    left_distrib := fun x y z => by
      apply Prod.ext
      · exact left_distrib x.1 y.1 z.1
      · ext b
        change (trivialExtMul x (y + z)).2 b = (trivialExtMul x y).2 b + (trivialExtMul x z).2 b
        simp only [trivialExtMul, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
          LinearMap.add_apply, add_mul, map_add]
        ring
    right_distrib := fun x y z => by
      apply Prod.ext
      · exact right_distrib x.1 y.1 z.1
      · ext b
        change (trivialExtMul (x + y) z).2 b = (trivialExtMul x z).2 b + (trivialExtMul y z).2 b
        simp only [trivialExtMul, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
          LinearMap.add_apply, mul_add, map_add]
        ring
    zero_mul := fun x => by
      apply Prod.ext
      · exact zero_mul x.1
      · ext b
        change (trivialExtMul 0 x).2 b = 0
        simp [trivialExtMul]
    mul_zero := fun x => by
      apply Prod.ext
      · exact mul_zero x.1
      · ext b
        change (trivialExtMul x 0).2 b = 0
        simp [trivialExtMul]
    npow := @npowRec _ ⟨(1, 0)⟩ ⟨trivialExtMul⟩
    npow_zero := fun _ => rfl
    npow_succ := fun _ _ => rfl
    natCast := fun n => ((n : B), 0)
    natCast_zero := by apply Prod.ext <;> simp
    natCast_succ := fun n => by
      change (((n + 1 : ℕ) : B), (0 : Module.Dual K B)) = ((n : B), 0) + (1, 0)
      apply Prod.ext <;> simp
    intCast := fun n => ((n : B), 0)
    intCast_ofNat := fun n => by
      change (((Int.ofNat n : ℤ) : B), (0 : Module.Dual K B)) = ((n : B), 0)
      apply Prod.ext <;> simp
    intCast_negSucc := fun n => by
      change (((Int.negSucc n : ℤ) : B), (0 : Module.Dual K B)) = -(((n + 1 : ℕ) : B), 0)
      apply Prod.ext <;> simp }

private lemma mem_span_X_pow_iff {K : Type} [Field K] (n : ℕ) (p : Polynomial K) :
    p ∈ Ideal.span ({X ^ n} : Set (Polynomial K)) ↔ ∀ i < n, p.coeff i = 0 := by
  rw [Ideal.mem_span_singleton, X_pow_dvd_iff]

private def quotX2Equiv (K : Type) [Field K] :
    (K × Module.Dual K K) ≃ₗ[K] (Polynomial K ⧸ Ideal.span ({X ^ 2} : Set (Polynomial K))) := by
  let I : Ideal (Polynomial K) := Ideal.span ({X ^ 2} : Set (Polynomial K))
  let invBase : Polynomial K →ₗ[K] (K × Module.Dual K K) :=
    { toFun := fun p => (p.coeff 0, (p.coeff 1) • LinearMap.id)
      map_add' := fun p q => by
        apply Prod.ext
        · exact coeff_add p q 0
        · ext; simp [coeff_add, add_mul]
      map_smul' := fun r p => by
        apply Prod.ext
        · simp [coeff_smul]
        · ext; simp [coeff_smul, mul_assoc] }
  let invLin : (Polynomial K ⧸ I) →ₗ[K] (K × Module.Dual K K) :=
    Submodule.liftQ (I.restrictScalars K) invBase (fun p hp => by
      have hc := (mem_span_X_pow_iff 2 p).mp hp
      rw [LinearMap.mem_ker]
      apply Prod.ext
      · exact hc 0 (by omega)
      · ext; simp [invBase, hc 1 (by omega)])
  exact
    { toFun := fun x => Ideal.Quotient.mk I (C x.1 + C (x.2 1) * X)
      map_add' := fun x y => by
        rw [← map_add]
        congr 1
        simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
        ring
      map_smul' := fun r x => by
        change Ideal.Quotient.mk I (C (r * x.1) + C (r * x.2 1) * X) =
          Ideal.Quotient.mk I (r • (C x.1 + C (x.2 1) * X))
        congr 1
        simp only [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul]
        ring
      invFun := invLin
      left_inv := fun x => by
        apply Prod.ext
        · change (C x.1 + C (x.2 1) * X).coeff 0 = x.1
          simp [coeff_C, coeff_X]
        · ext
          change (C x.1 + C (x.2 1) * X).coeff 1 * 1 = x.2 1
          simp [coeff_C, coeff_X]
      right_inv := fun q => by
        rcases Ideal.Quotient.mk_surjective q with ⟨p, rfl⟩
        change Ideal.Quotient.mk I (C (p.coeff 0) + C (p.coeff 1 * 1) * X) = Ideal.Quotient.mk I p
        rw [Ideal.Quotient.eq, mem_span_X_pow_iff]
        intro i hi
        have hi' : i = 0 ∨ i = 1 := by omega
        rcases hi' with rfl | rfl <;> simp [coeff_C, coeff_X] }

private def quotX3Equiv (K : Type) [Field K] :
    (Polynomial K ⧸ Ideal.span ({X ^ 3} : Set (Polynomial K))) ≃ₗ[K] (Fin 3 → K) := by
  let I : Ideal (Polynomial K) := Ideal.span ({X ^ 3} : Set (Polynomial K))
  let toBase : Polynomial K →ₗ[K] (Fin 3 → K) :=
    { toFun := fun p i => p.coeff i.1
      map_add' := fun p q => by funext i; exact coeff_add p q i.1
      map_smul' := fun r p => by funext i; simp [coeff_smul] }
  let toLin : (Polynomial K ⧸ I) →ₗ[K] (Fin 3 → K) :=
    Submodule.liftQ (I.restrictScalars K) toBase (fun p hp => by
      have hc := (mem_span_X_pow_iff 3 p).mp hp
      rw [LinearMap.mem_ker]
      funext i
      exact hc i.1 i.2)
  exact
    { toFun := toLin
      map_add' := toLin.map_add
      map_smul' := toLin.map_smul
      invFun := fun v => Ideal.Quotient.mk I (C (v 0) + C (v 1) * X + C (v 2) * X ^ 2)
      left_inv := fun q => by
        rcases Ideal.Quotient.mk_surjective q with ⟨p, rfl⟩
        change Ideal.Quotient.mk I (C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2) =
          Ideal.Quotient.mk I p
        rw [Ideal.Quotient.eq, mem_span_X_pow_iff]
        intro i hi
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi' with rfl | rfl | rfl <;> simp [coeff_C, coeff_X, coeff_X_pow]
      right_inv := fun v => by
        funext i
        change (C (v 0) + C (v 1) * X + C (v 2) * X ^ 2).coeff i.1 = v i
        fin_cases i <;> simp [coeff_C, coeff_X, coeff_X_pow] }

end

end OMA.P_mo_371724

theorem OMA.solution : type_of% @OMA.S_mo_371724.main := by
  open Polynomial in
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro B _ _ _
    refine ⟨?_, OMA.P_mo_371724.trivialExtRing K B, rfl, rfl, fun _ _ => rfl⟩
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, two_mul]
  · refine ⟨OMA.P_mo_371724.quotX2Equiv K, ?_, ?_⟩
    · change Ideal.Quotient.mk _ (C (1 : K) + C (0 : K) * X) = 1
      simp
    · intro x y
      change Ideal.Quotient.mk _ (C (x.1 * y.1) + C (y.2 (1 * x.1) + x.2 (y.1 * 1)) * X) =
        Ideal.Quotient.mk _ (C x.1 + C (x.2 1) * X) *
        Ideal.Quotient.mk _ (C y.1 + C (y.2 1) * X)
      rw [← map_mul, Ideal.Quotient.eq, OMA.P_mo_371724.mem_span_X_pow_iff]
      have hx : x.2 y.1 = y.1 * x.2 1 := by simpa [smul_eq_mul] using x.2.map_smul y.1 (1 : K)
      have hy : y.2 x.1 = x.1 * y.2 1 := by simpa [smul_eq_mul] using y.2.map_smul x.1 (1 : K)
      intro i hi
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · simp [coeff_C, coeff_X, coeff_mul]
      · simp only [one_mul, mul_one, hx, hy, coeff_sub, coeff_add, coeff_C, coeff_mul,
          Finset.Nat.sum_antidiagonal_succ]
        simp [coeff_X, hx]
  · intro B _ _ _
    refine ⟨fun e => ?_⟩
    have h1 : Module.finrank K (B × Module.Dual K B) = 2 * Module.finrank K B := by
      rw [Module.finrank_prod, Subspace.dual_finrank_eq, two_mul]
    have h2 : Module.finrank K (Polynomial K ⧸ Ideal.span ({X ^ 3} : Set (Polynomial K))) = 3 := by
      rw [(OMA.P_mo_371724.quotX3Equiv K).finrank_eq, Module.finrank_pi_fintype]
      simp
    have h3 : Module.finrank K (B × Module.Dual K B) =
        Module.finrank K (Polynomial K ⧸ Ideal.span ({X ^ 3} : Set (Polynomial K))) :=
      e.finrank_eq
    omega
