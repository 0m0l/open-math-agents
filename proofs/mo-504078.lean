import OMAStatements.S_mo_504078
import Mathlib

-- Problem: mo-504078
-- Upstream: https://mathoverflow.net/questions/504078
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_504078
open OMA.S_mo_504078 Polynomial
variable {A : Type} [CommRing A] [Algebra ℚ A] (D : GRRDatum A)

omit [Algebra ℚ A] in
lemma sums (n : ℕ) (f : ℕ → A) : sumFin n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Finset.sum_range_succ]

noncomputable def ch (m : ℕ) : A[X] :=
  ∑ r ∈ Finset.range (D.relDim + m + 1),
    C (((1 : ℚ) / fact r) • D.alpha m r) * X ^ r

lemma chdeg (m : ℕ) : (ch D m).natDegree ≤ D.relDim + m := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

lemma chtop (m : ℕ) : (ch D m).coeff (D.relDim + m) =
    ((1 : ℚ) / fact (D.relDim + m)) • D.alpha m (D.relDim + m) := by
  simp [ch, finsetSum_coeff]

lemma chev (m : ℕ) (q : ℚ) :
    (ch D m).eval (algebraMap ℚ A q) = chernChar D m q := by
  rw [ch, eval_finsetSum, chernChar, sums]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm, ← map_pow,
    ← Algebra.smul_def, smul_smul, mul_one_div]

noncomputable def cp : ℕ → A[X]
  | 0 => 1
  | k + 1 => ((1 : ℚ) / ((k + 1 : ℕ) : ℚ)) •
      ∑ i ∈ Finset.range (k + 1), ((-1 : ℚ) ^ i) •
        (cp (k - i) * ((fact (i + 1) : ℚ) • ch D (i + 1)))

lemma cpev (k : ℕ) (q : ℚ) :
    (cp D k).eval (algebraMap ℚ A q) = chernClass D k q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [cp, chernClass]
    | succ k =>
      rw [cp, eval_smul, eval_finsetSum, chernClass, sums]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [eval_smul, eval_mul, eval_smul, chev, ih (k - i) (by omega), powerSum]

lemma cpdeg (k : ℕ) : (cp D k).natDegree ≤ k * (D.relDim + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [cp]
    | succ k =>
      rw [cp]
      refine (natDegree_smul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ ?_)
      intro i hi
      have hi' := Finset.mem_range.mp hi
      refine (natDegree_smul_le _ _).trans (natDegree_mul_le.trans
        ((Nat.add_le_add (ih (k - i) (by omega)) ((natDegree_smul_le _ _).trans
          (chdeg D (i + 1)))).trans ?_))
      rw [Nat.sub_mul, Nat.succ_mul]
      have := Nat.mul_le_mul_right (D.relDim + 1) (show i ≤ k by omega)
      nlinarith [Nat.sub_add_cancel this]

lemma cptop (k : ℕ) (hd : 0 < D.relDim) :
    (cp D k).coeff (k * (D.relDim + 1)) =
      ((1 : ℚ) / fact k) •
        (((1 : ℚ) / fact (D.relDim + 1)) • D.alpha 1 (D.relDim + 1)) ^ k := by
  induction k with
  | zero => simp [cp, fact]
  | succ k ih =>
    rw [cp, coeff_smul, finsetSum_coeff, Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp only [pow_zero, one_smul, Nat.sub_zero, zero_add, show fact 1 = 1 by rfl,
        Nat.cast_one]
      rw [Nat.succ_mul, coeff_mul_add_eq_of_natDegree_le (cpdeg D k) (chdeg D 1),
        ih, chtop, smul_mul_assoc, smul_smul, pow_succ, show fact (k + 1) = (k + 1) * fact k from rfl, Nat.cast_mul]
      simp [mul_comm]
    · intro i hi hne
      have hi' := Finset.mem_range.mp hi
      apply coeff_eq_zero_of_natDegree_lt
      refine lt_of_le_of_lt ((natDegree_smul_le _ _).trans (natDegree_mul_le.trans
        (Nat.add_le_add (cpdeg D (k - i)) ((natDegree_smul_le _ _).trans
          (chdeg D (i + 1)))))) ?_
      rw [Nat.sub_mul, Nat.succ_mul]
      have h := Nat.mul_le_mul_right (D.relDim + 1) (show i ≤ k by omega)
      nlinarith [Nat.sub_add_cancel h, Nat.mul_pos (Nat.pos_of_ne_zero hne) hd]

lemma expansion (k : ℕ) (q : ℚ) :
    chernClass D k q = evalPoly (cp D k).coeff (k * (D.relDim + 1)) q := by
  rw [← cpev, eval_eq_sum_range' (Nat.lt_succ_of_le (cpdeg D k)), evalPoly, sums]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def, map_pow, mul_comm]

lemma fpos (k : ℕ) : 0 < fact k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

end OMA.Aux_mo_504078

open OMA.S_mo_504078 OMA.Aux_mo_504078 in
theorem OMA.solution : type_of% @OMA.S_mo_504078.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ D k
    exact ⟨(cp D k).coeff, expansion D k, cptop D k⟩
  · intro A _ _ D q
    norm_num [chernClass, sumFin, powerSum, fact, Algebra.smul_def]
    have h : algebraMap ℚ A (1 / 2) * algebraMap ℚ A 2 = 1 := by
      rw [← map_mul]
      norm_num
    linear_combination -chernChar D 2 q * h
  · intro d k hd _
    let D : GRRDatum ℚ := ⟨d, fun _ _ => 1⟩
    refine ⟨D, rfl, (cp D k).coeff, expansion D k, ?_⟩
    rw [show d = D.relDim from rfl, cptop D k hd]
    have h₁ := fpos k
    have h₂ := fpos (D.relDim + 1)
    simp only [smul_eq_mul, show D.alpha 1 (D.relDim + 1) = 1 from rfl]
    positivity
