import OMAStatements.S_mo_182939

open scoped BigOperators
open OMA.S_mo_182939

private theorem marked_coeff {n : ℕ} (a : Fin n → Fin n → ℂ) :
    MvPolynomial.coeff (∑ i : Fin n, Finsupp.single i (1 : ℕ))
        (∏ j, ∑ i, MvPolynomial.X i * MvPolynomial.C (a i j)) =
      Matrix.permanent (fun i j => a i j) := by
  classical
  let d (f : Fin n → Fin n) := ∑ j, Finsupp.single (f j) (1 : ℕ)
  have hd (f : Fin n → Fin n) : d f = d id ↔ Function.Bijective f := by
    constructor
    · intro h
      apply Function.Surjective.bijective_of_finite
      intro i
      by_contra hi
      have hh := congrArg (fun v : Fin n →₀ ℕ => v i) h
      have hne (j : Fin n) : f j ≠ i := fun hj => hi ⟨j, hj⟩
      have hz : d f i = 0 := by simp [d, Finsupp.finsetSum_apply, Finsupp.single_apply, hne]
      have ho : d id i = 1 := by
        simp [d, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [hz, ho] at hh
      exact Nat.zero_ne_one hh
    · intro hf
      exact Equiv.sum_comp (Equiv.ofBijective f hf) (fun i => Finsupp.single i (1 : ℕ))
  unfold Matrix.permanent
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  have hp (f : Fin n → Fin n) :
      (∏ j, MvPolynomial.X (f j) * MvPolynomial.C (a (f j) j)) =
        MvPolynomial.monomial (d f) (∏ j, a (f j) j) := by
    rw [MvPolynomial.monomial_sum_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [MvPolynomial.X, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
  simp_rw [hp, MvPolynomial.coeff_monomial, show (∑ i : Fin n, Finsupp.single i (1 : ℕ)) = d id
    from rfl, hd]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (e : Equiv.Perm (Fin n)) _ => (e : Fin n → Fin n))
  · intro e _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.bijective⟩
  · intro e _ e' _ he
    exact Equiv.ext (congrFun he)
  · intro f hf
    exact ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩
  · intros
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_182939.main := by
  classical
  intro n z w h
  let a (i j : Fin n) : ℂ := (∏ k ∈ Finset.univ.erase i, (w j - z k)) ^ 2
  let b (j : Fin n) : ℂ := ∏ i, (w j - z i)
  have hr : Polynomial.resultant (columnPolynomial w) (markedPolynomial z) =
      ∏ j, Polynomial.eval (MvPolynomial.C (w j)) (markedPolynomial z) := by
    unfold columnPolynomial
    rw [Polynomial.resultant_prod_left _ _ _ _ (by simp) le_rfl]
    apply Finset.prod_congr rfl
    intro j _
    rw [Polynomial.natDegree_X_sub_C]
    apply Polynomial.resultant_X_sub_C_left
    exact le_rfl
  have he (j : Fin n) : Polynomial.eval (MvPolynomial.C (w j)) (markedPolynomial z) =
      ∑ i, MvPolynomial.X i * MvPolynomial.C (a i j) := by
    simp only [markedPolynomial, rowCofactor, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, a, map_pow, map_prod, map_sub]
  rw [hr]
  simp_rw [he]
  rw [marked_coeff]
  change _ = _ / (∏ j, b j) ^ 2
  have hb : (∏ j, b j) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (h i j).symm)
  apply (eq_div_iff hb).2
  unfold Matrix.permanent
  rw [Finset.sum_mul, ← Finset.prod_pow]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have ha : (w j - z (e j)) * (∏ k ∈ Finset.univ.erase (e j), (w j - z k)) = b j :=
    Finset.mul_prod_erase Finset.univ (fun k => w j - z k) (Finset.mem_univ (e j))
  have hn : w j - z (e j) ≠ 0 := sub_ne_zero.mpr (h (e j) j).symm
  change ((z (e j) - w j)⁻¹) ^ 2 * b j ^ 2 = a (e j) j
  rw [show z (e j) - w j = -(w j - z (e j)) from (neg_sub _ _).symm, inv_neg, neg_sq]
  rw [← mul_pow, ← ha, inv_mul_cancel_left₀ hn]
