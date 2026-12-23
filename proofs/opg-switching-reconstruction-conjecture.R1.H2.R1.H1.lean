import OMAReductions.R_opg_switching_reconstruction_conjecture_R1_H2_R1
import Mathlib

/-!
If the characteristic polynomial of A is irreducible, every nonzero q is a
cyclic vector. A linear dependence among its first n iterates would give a
polynomial P of degree less than n annihilating q. Bézout and Cayley–Hamilton
then imply q = 0. A nonzero linear functional cannot vanish on that basis.
In parent-board note #928219, @bobjones523 reported a kernel-checked proof of
the rational matrix result by Bézout and Cayley–Hamilton. Their reduction
(PR #179843) makes it hypothesis H1. This independent implementation gives
the same argument over an arbitrary field.
-/
-- uses note #928219

open Polynomial Matrix

namespace SwitchingKrylov

private theorem krylov_independent {K V : Type*} [Field K] [Fintype V] [DecidableEq V]
    (A : Matrix V V K) (q : V → K) (hA : Irreducible A.charpoly) (hq : q ≠ 0) :
    LinearIndependent K (fun i : Fin (Fintype.card V) => (A ^ i.val) *ᵥ q) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let P : K[X] := ∑ j, monomial j.val (c j)
  have coeffP : P.coeff i.val = c i := by
    simp [P, coeff_monomial, Fin.val_inj]
  suffices hP : P = 0 by simpa [hP] using coeffP.symm
  by_contra hP
  have bound : P.natDegree ≤ Fintype.card V - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_monomial_le _).trans (by have := j.isLt; omega)
  have cop : IsCoprime A.charpoly P := (hA.isCoprime_or_dvd P).resolve_right (by
    intro h
    have hle := natDegree_le_of_dvd h hP
    rw [A.charpoly_natDegree_eq_dim] at hle
    have := i.isLt
    omega)
  have ann : (aeval A P) *ᵥ q = 0 := by
    simpa only [P, map_sum, aeval_monomial, ← Algebra.smul_def, Matrix.sum_mulVec,
      Matrix.smul_mulVec] using hc
  obtain ⟨U, W, bezout⟩ := cop
  have eq := congrArg (fun f : K[X] => (aeval A f) *ᵥ q) bezout
  simp only [map_add, map_mul, map_one, Matrix.aeval_self_charpoly, mul_zero, zero_add,
    ← Matrix.mulVec_mulVec, ann, Matrix.mulVec_zero, Matrix.one_mulVec] at eq
  exact hq eq.symm

theorem moment_exists {K V : Type*} [Field K] [Fintype V] [DecidableEq V]
    (A : Matrix V V K) (p q : V → K) (hA : Irreducible A.charpoly) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ r < Fintype.card V, (∑ x, ∑ y, p x * (A^r) x y * q y) ≠ 0 := by
  classical
  by_contra! h
  let L := dotProductEquiv K V p
  have ht : Submodule.span K (Set.range (fun i : Fin (Fintype.card V) => (A ^ i.val) *ᵥ q)) = ⊤ :=
    (krylov_independent A q hA hq).span_eq_top_of_card_eq_finrank' (by simp)
  have hk : ⊤ ≤ LinearMap.ker L := by
    rw [← ht, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change p ⬝ᵥ ((A ^ i.val) *ᵥ q) = 0
    rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
    exact h i.val i.isLt
  have hz : L = 0 := LinearMap.ker_eq_top.mp (top_unique hk)
  exact hp ((dotProductEquiv K V).injective (by simpa [L] using hz))

end SwitchingKrylov

theorem OMA.solution : OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1.H1 := by
  intro V _ _ A p q hA hp hq
  exact SwitchingKrylov.moment_exists A p q hA hp hq
