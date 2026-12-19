import OMAStatements.S_mo_435993
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_435993.main := by
  intro p _ h a b c B M x
  change Module.Basis (Fin p.natDegree) (ZMod 2) (AdjoinRoot p) at B
  change a * x ^ 2 + b * x = c ↔ M.mulVec (B.repr x) = (B.repr c : Fin p.natDegree → ZMod 2)
  let F : AdjoinRoot p →ₗ[ZMod 2] AdjoinRoot p :=
    (LinearMap.mulLeft (ZMod 2) a).comp
      (FiniteField.frobeniusAlgHom (ZMod 2) (AdjoinRoot p)).toLinearMap +
      LinearMap.mulLeft (ZMod 2) b
  have hF (y : AdjoinRoot p) : F y = a * y ^ 2 + b * y := by
    change a * y ^ Fintype.card (ZMod 2) + b * y = _
    rw [ZMod.card]
  have hM : M = LinearMap.toMatrix B B F := by
    ext i j
    rw [LinearMap.toMatrix_apply, hF]
    have hB : B j = AdjoinRoot.root p ^ (j : ℕ) :=
      (AdjoinRoot.powerBasis' h).basis_eq_pow j
    rw [hB, ← pow_mul, Nat.mul_comm (j : ℕ) 2]
    rfl
  rw [← hF x, hM, LinearMap.toMatrix_mulVec_repr]
  have heq : B.equivFun (F x) = B.equivFun c ↔ F x = c :=
    B.equivFun.injective.eq_iff
  simpa only [Module.Basis.equivFun_apply] using heq.symm
