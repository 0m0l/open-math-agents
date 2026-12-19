import OMAStatements.S_mo_196022
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Proof of uniqueness of rational descent (Noether-Deuring over an infinite field):

1. Choose a `k`-basis `u` of `K` and let `s` be the finite union of the supports of `u.repr (P r c)`
   over all entries `(r, c)` of `P`. Writing `A j r c = u.repr (P r c) j` gives finitely many
   matrices `A j : Matrix (Fin n) (Fin n) k` with `P = ∑ j : s, (u j) • (A j).map (algebraMap k K)`.
2. By `k`-linear independence of `u`, the intertwining relation `P * ρ₁(g)_K = ρ₂(g)_K * P`
   implies `A j * ρ₁(g) = ρ₂(g) * A j` for every `j : s` and `g : G`.
3. Consider the polynomial `F = det (∑ j : s, X j • (A j).map C) : MvPolynomial s k`. Evaluating
   `F` at `j ↦ u j` via `aeval` yields `P.det ≠ 0`, so `F ≠ 0`.
4. Since `k` is an infinite field, `MvPolynomial.funext` yields `c : s → k` with `eval c F ≠ 0`.
   Then `Q = ∑ j : s, c j • A j` satisfies `Q.det = eval c F ≠ 0` (hence `IsUnit Q.det`) and
   intertwines `ρ₁` and `ρ₂`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_196022.main := by
  intro k K G _ _ _ _ _ n ρ₁ ρ₂ ⟨P, hPunit, hP⟩
  classical
  let u := Module.Basis.ofVectorSpace k K
  let s : Finset (Module.Basis.ofVectorSpaceIndex k K) :=
    Finset.univ.biUnion fun p : Fin n × Fin n => (u.repr (P p.1 p.2)).support
  let A : s → Matrix (Fin n) (Fin n) k := fun j r c => u.repr (P r c) j.1
  have hP_entry : ∀ r c : Fin n, P r c = ∑ j : s, A j r c • u j.1 := by
    intro r c
    have hsum : (u.repr (P r c)).sum (fun j a => a • u j) = P r c := by
      have h := u.linearCombination_repr (P r c)
      rwa [Finsupp.linearCombination_apply] at h
    rw [Finsupp.sum] at hsum
    have hsub : (u.repr (P r c)).support ⊆ s := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_univ _, hx⟩
    rw [← hsum, Finset.sum_subset hsub (fun x _ hx => by
      simp [Finsupp.notMem_support_iff.mp hx]), ← Finset.sum_coe_sort s]
  have hA_intertwine : ∀ (j : s) (g : G), A j * ρ₁ g = ρ₂ g * A j := by
    intro j g
    have hli : LinearIndependent k (fun x : s => u x.1) :=
      u.linearIndependent.comp Subtype.val Subtype.val_injective
    ext r c
    have hmul : (P * (ρ₁ g).map (algebraMap k K)) r c = ((ρ₂ g).map (algebraMap k K) * P) r c := by
      rw [hP g]
    have hlhs : (P * (ρ₁ g).map (algebraMap k K)) r c = ∑ x : s, ((A x * ρ₁ g) r c) • u x.1 := by
      simp only [Matrix.mul_apply, Matrix.map_apply, hP_entry, Finset.sum_mul, Algebra.smul_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]
      ring
    have hrhs : ((ρ₂ g).map (algebraMap k K) * P) r c = ∑ x : s, ((ρ₂ g * A x) r c) • u x.1 := by
      simp only [Matrix.mul_apply, Matrix.map_apply, hP_entry, Finset.mul_sum, Algebra.smul_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]
      ring
    rw [hlhs, hrhs] at hmul
    have hdiff : ∑ x : s, ((A x * ρ₁ g) r c - (ρ₂ g * A x) r c) • u x.1 = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hmul, sub_self]
    have hzero := Fintype.linearIndependent_iff.mp hli _ hdiff j
    exact sub_eq_zero.mp hzero
  let M : Matrix (Fin n) (Fin n) (MvPolynomial s k) :=
    fun r c => ∑ j : s, MvPolynomial.X j * MvPolynomial.C (A j r c)
  let F : MvPolynomial s k := M.det
  have hM_aeval : (MvPolynomial.aeval (fun j : s => u j.1)).toRingHom.mapMatrix M = P := by
    rw [RingHom.mapMatrix_apply]
    ext r c
    change (MvPolynomial.aeval (fun j : s => u j.1)) (M r c) = P r c
    simp only [M, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      hP_entry r c, Algebra.smul_def]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hF_ne : F ≠ 0 := by
    intro hF0
    have hdet : P.det = 0 := by
      rw [← hM_aeval, ← RingHom.map_det]
      change (MvPolynomial.aeval (fun j : s => u j.1)) F = 0
      rw [hF0, map_zero]
    exact hPunit.ne_zero hdet
  obtain ⟨c, hc⟩ : ∃ c : s → k, MvPolynomial.eval c F ≠ 0 := by
    by_contra h
    push Not at h
    apply hF_ne
    exact MvPolynomial.funext fun x => by rw [h x, map_zero]
  let Q : Matrix (Fin n) (Fin n) k := ∑ j : s, c j • A j
  have hM_eval : (MvPolynomial.eval c).mapMatrix M = Q := by
    rw [RingHom.mapMatrix_apply]
    ext r c'
    change MvPolynomial.eval c (M r c') = Q r c'
    simp only [M, Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  refine ⟨Q, ?_, ?_⟩
  · have hQdet : Q.det = MvPolynomial.eval c F := by
      rw [← hM_eval, ← RingHom.map_det]
    rw [hQdet]
    exact Ne.isUnit hc
  · intro g
    simp only [Q, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA_intertwine j g]
