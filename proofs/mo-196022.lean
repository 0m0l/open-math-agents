import OMAStatements.S_mo_196022
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open OMA.S_mo_196022
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_196022.main := by
  classical
  intro k K G _ _ _ _ _ n ρ₁ ρ₂ ⟨P, hP, hcomm⟩
  let b := Module.Free.chooseBasis k K
  let ι := Module.Free.ChooseBasisIndex k K
  let s : Finset ι :=
    (Finset.univ : Finset (Fin n × Fin n)).biUnion fun ij => (b.repr (P ij.1 ij.2)).support
  let A (t : ι) : Matrix (Fin n) (Fin n) k := P.map (b.coord t)
  have hA (t : ι) (g : G) : A t * ρ₁ g = ρ₂ g * A t := by
    have hscalar (a : k) (z : K) :
        b.coord t (algebraMap k K a * z) = a * b.coord t z := by
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    ext i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) K => b.coord t (M i j)) (hcomm g)
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum] at h
    simpa only [A, Matrix.mul_apply, Matrix.map_apply, mul_comm (P i _) _, hscalar,
      mul_comm (b.coord t (P i _)) _] using h
  let T : Matrix (Fin n) (Fin n) (MvPolynomial ι k) :=
    Matrix.of fun i j => ∑ t ∈ s, MvPolynomial.C (A t i j) * MvPolynomial.X t
  have hThom (i j : Fin n) : (T i j).IsHomogeneous 1 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro t _
    exact MvPolynomial.isHomogeneous_C_mul_X _ _
  have hhom : T.det.IsHomogeneous n := by
    rw [Matrix.det_apply']
    apply MvPolynomial.IsHomogeneous.sum
    intro σ _
    have hprod : (∏ i : Fin n, T (σ i) i).IsHomogeneous n := by
      simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun i : Fin n => T (σ i) i) (fun _ => 1) (fun i _ => hThom (σ i) i)
    simpa only [map_intCast] using hprod.C_mul ((Equiv.Perm.sign σ : ℤ) : k)
  let f : MvPolynomial ι k →+* K := (MvPolynomial.aeval b).toRingHom
  have hf : f.mapMatrix T = P := by
    ext i j
    change f (T i j) = _
    simp only [T, Matrix.of_apply, map_sum, map_mul]
    have hterm (t : ι) :
        f (MvPolynomial.C (A t i j)) * f (MvPolynomial.X t) =
          b.repr (P i j) t • b t := by
      change MvPolynomial.aeval b (MvPolynomial.C (A t i j)) *
        MvPolynomial.aeval b (MvPolynomial.X t) = _
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.smul_def]
      rfl
    simp_rw [hterm]
    have hs : (b.repr (P i j)).support ⊆ s := by
      intro t ht
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ht⟩
    rw [← Finsupp.sum_of_support_subset _ hs (fun t a => a • b t) (by simp)]
    exact b.linearCombination_repr (P i j)
  have hne : T.det ≠ 0 := by
    intro hzero
    have h := f.map_det T
    rw [hf, hzero, map_zero] at h
    exact hP.ne_zero h.symm
  obtain ⟨x, hx⟩ : ∃ x : ι → k, MvPolynomial.eval x T.det ≠ 0 := by
    by_contra! h
    exact hne (hhom.eq_zero_of_forall_eval_eq_zero h)
  let Q := ∑ t ∈ s, x t • A t
  have hQ : (MvPolynomial.eval x).mapMatrix T = Q := by
    ext i j
    change MvPolynomial.eval x (T i j) = Q i j
    simp [T, Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨Q, isUnit_iff_ne_zero.mpr ?_, ?_⟩
  · rwa [← hQ, ← (MvPolynomial.eval x).map_det]
  · intro g
    simp only [Q, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hA]
