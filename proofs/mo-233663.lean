import OMAStatements.S_mo_233663
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_233663.main := by
  intro n r hrinj
  dsimp only
  have hderiv : ∀ (c : ℂ) (k : ℕ) (x : ℂ),
      iteratedDeriv k (fun z : ℂ => Complex.exp (c * z)) x = c ^ k * Complex.exp (c * x) := by
    intro c k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [iteratedDeriv_succ]
      have hfn : iteratedDeriv k (fun z : ℂ => Complex.exp (c * z)) =
          fun z : ℂ => c ^ k * Complex.exp (c * z) := funext ih
      rw [hfn]
      have hd1 : HasDerivAt (fun z : ℂ => c * z) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      have hd2 : HasDerivAt (fun z : ℂ => Complex.exp (c * z)) (Complex.exp (c * x) * c) x :=
        hd1.cexp
      have hd3 : HasDerivAt (fun z : ℂ => c ^ k * Complex.exp (c * z))
          (c ^ k * (Complex.exp (c * x) * c)) x := hd2.const_mul (c ^ k)
      rw [hd3.deriv]
      ring
  constructor
  · intro i x
    set p : Polynomial ℂ := ∏ j : Fin n, (X - C (r j))
    have hdeg : p.natDegree ≤ n := by
      calc
        p.natDegree ≤ ∑ j : Fin n, (X - C (r j)).natDegree := Polynomial.natDegree_prod_le _ _
        _ = ∑ _j : Fin n, 1 := Finset.sum_congr rfl fun j _ => Polynomial.natDegree_X_sub_C (r j)
        _ = n := by simp
    have hsum_eval :
        ∑ k ∈ Finset.range (n + 1), p.coeff k * (r i) ^ k = p.eval (r i) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    have hp_zero : p.eval (r i) = 0 := by
      simp only [p, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (r i))
    calc
      ∑ k ∈ Finset.range (n + 1),
          p.coeff k * iteratedDeriv k (fun z : ℂ => Complex.exp (r i * z)) x
          = ∑ k ∈ Finset.range (n + 1),
              p.coeff k * ((r i) ^ k * Complex.exp (r i * x)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hderiv (r i) k x]
      _ = (∑ k ∈ Finset.range (n + 1), p.coeff k * (r i) ^ k) * Complex.exp (r i * x) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [hsum_eval, hp_zero, zero_mul]
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hlin_deriv : ∀ (k : ℕ),
        iteratedDeriv k (fun x : ℂ => ∑ i : Fin n, g i * Complex.exp (r i * x)) 0 =
          ∑ i : Fin n, g i * (r i) ^ k := by
      intro k
      have hsum_d :
          ∀ (s : Finset (Fin n)),
            iteratedDeriv k (fun x : ℂ => ∑ i ∈ s, g i * Complex.exp (r i * x)) 0 =
              ∑ i ∈ s, g i * (r i) ^ k := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          have hfn : (fun x : ℂ => ∑ i ∈ Finset.cons a s ha, g i * Complex.exp (r i * x)) =
              (fun x : ℂ => g a * Complex.exp (r a * x)) +
              (fun x : ℂ => ∑ i ∈ s, g i * Complex.exp (r i * x)) := by
            ext x; simp [Finset.sum_insert ha]
          have hcd1 : ContDiff ℂ k (fun x : ℂ => g a * Complex.exp (r a * x)) :=
            contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))
          have hcd2 : ContDiff ℂ k (fun x : ℂ => ∑ i ∈ s, g i * Complex.exp (r i * x)) :=
            ContDiff.sum fun i _ =>
              contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))
          rw [hfn, iteratedDeriv_add hcd1.contDiffAt hcd2.contDiffAt,
            iteratedDeriv_const_mul_field, hderiv (r a) k 0, ih, Finset.sum_cons]
          simp
      exact hsum_d Finset.univ
    have hzero_eq : (fun x : ℂ => ∑ i : Fin n, g i * Complex.exp (r i * x)) = 0 := by
      ext x
      have := congrFun hg x
      simpa using this
    have hvand : (Matrix.vandermonde r).transpose.mulVec g = 0 := by
      funext k
      have hk := hlin_deriv k.val
      rw [hzero_eq] at hk
      have h0 : iteratedDeriv k.val (0 : ℂ → ℂ) 0 = 0 := by
        change iteratedDeriv k.val (fun _ : ℂ => (0 : ℂ)) 0 = 0
        rw [iteratedDeriv_const]; simp
      rw [h0] at hk
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Pi.zero_apply]
      calc
        ∑ i : Fin n, (r i) ^ k.val * g i = ∑ i : Fin n, g i * (r i) ^ k.val :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = 0 := hk.symm
    have hdet : (Matrix.vandermonde r).transpose.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_Ioi.mp hj).ne'
      exact sub_ne_zero.mpr (fun h => hne (hrinj h))
    have hg0 : g = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hvand
    intro i
    exact congrFun hg0 i
