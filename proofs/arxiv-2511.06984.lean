import OMAStatements.S_arxiv_2511_06984
import Mathlib

open OMA.S_arxiv_2511_06984

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_06984.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n f hmn
    unfold viraOp
    simp only [map_neg, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
      Polynomial.smul_eq_C_mul]
    have hpow : Polynomial.X ^ m * (Polynomial.X ^ n * Polynomial.derivative (Polynomial.derivative f)) =
        Polynomial.X ^ n * (Polynomial.X ^ m * Polynomial.derivative (Polynomial.derivative f)) := by
      ring
    have hm_term : ∀ a b : ℕ, 1 ≤ a + b →
        Polynomial.X ^ a * (Polynomial.C (b : ℂ) * Polynomial.X ^ (b - 1) * Polynomial.derivative f) =
        Polynomial.C (b : ℂ) * Polynomial.X ^ (a + b - 1) * Polynomial.derivative f := by
      intro a b hab
      by_cases hb : b = 0
      · subst hb; simp
      · calc Polynomial.X ^ a * (Polynomial.C (b : ℂ) * Polynomial.X ^ (b - 1) * Polynomial.derivative f)
            = Polynomial.C (b : ℂ) * (Polynomial.X ^ a * Polynomial.X ^ (b - 1)) * Polynomial.derivative f := by ring
          _ = Polynomial.C (b : ℂ) * Polynomial.X ^ (a + (b - 1)) * Polynomial.derivative f := by rw [← pow_add]
          _ = Polynomial.C (b : ℂ) * Polynomial.X ^ (a + b - 1) * Polynomial.derivative f := by
              rw [show a + (b - 1) = a + b - 1 by omega]
    have h1 := hm_term m n hmn
    have h2 := hm_term n m (by omega)
    rw [show n + m - 1 = m + n - 1 by omega] at h2
    calc -(Polynomial.X ^ m * -(Polynomial.C (n : ℂ) * Polynomial.X ^ (n - 1) * Polynomial.derivative f +
            Polynomial.X ^ n * Polynomial.derivative (Polynomial.derivative f))) -
          -(Polynomial.X ^ n * -(Polynomial.C (m : ℂ) * Polynomial.X ^ (m - 1) * Polynomial.derivative f +
            Polynomial.X ^ m * Polynomial.derivative (Polynomial.derivative f)))
        = Polynomial.X ^ m * (Polynomial.C (n : ℂ) * Polynomial.X ^ (n - 1) * Polynomial.derivative f) -
          Polynomial.X ^ n * (Polynomial.C (m : ℂ) * Polynomial.X ^ (m - 1) * Polynomial.derivative f) := by
            ring
      _ = Polynomial.C (n : ℂ) * Polynomial.X ^ (m + n - 1) * Polynomial.derivative f -
          Polynomial.C (m : ℂ) * Polynomial.X ^ (m + n - 1) * Polynomial.derivative f := by
            rw [h1, h2]
      _ = Polynomial.C ((m : ℂ) - (n : ℂ)) * -(Polynomial.X ^ (m + n - 1) * Polynomial.derivative f) := by
            rw [map_sub]; ring
  · intro R _ _ A B m
    set P : Polynomial R := (Polynomial.C A - Polynomial.C B * Polynomial.X) ^ m
    set Q : Polynomial R := (Polynomial.C A + Polynomial.C B * Polynomial.X) ^ m
    have hcomp_mul : ∀ p q : Polynomial R,
        (p * q).comp (-Polynomial.X) = p.comp (-Polynomial.X) * q.comp (-Polynomial.X) := by
      intro p q
      rw [Polynomial.comp, Polynomial.eval₂_mul_noncomm]
      · rfl
      · intro k
        show Polynomial.C (q.coeff k) * (-Polynomial.X : Polynomial R) =
          (-Polynomial.X : Polynomial R) * Polynomial.C (q.coeff k)
        rw [mul_neg, neg_mul, (Polynomial.commute_X (Polynomial.C (q.coeff k))).eq]
    have hcomp_pow : ∀ (p : Polynomial R) (k : ℕ),
        (p ^ k).comp (-Polynomial.X) = (p.comp (-Polynomial.X)) ^ k := by
      intro p k
      induction k with
      | zero => simp
      | succ t iht => rw [pow_succ, pow_succ, hcomp_mul, iht]
    have hcompP : P.comp (-Polynomial.X) = Q := by
      dsimp only [P, Q]
      rw [hcomp_pow, Polynomial.sub_comp, Polynomial.C_comp,
        hcomp_mul, Polynomial.C_comp, Polynomial.X_comp, mul_neg, sub_neg_eq_add]
    have hcompQ : Q.comp (-Polynomial.X) = P := by
      dsimp only [P, Q]
      rw [hcomp_pow, Polynomial.add_comp, Polynomial.C_comp,
        hcomp_mul, Polynomial.C_comp, Polynomial.X_comp, mul_neg, ← sub_eq_add_neg]
    have heven : (evenPolyOp A B m).comp (-Polynomial.X) = evenPolyOp A B m := by
      unfold evenPolyOp
      change ((1 / 2 : ℚ) • (P + Q)).comp (-Polynomial.X) = (1 / 2 : ℚ) • (P + Q)
      rw [Polynomial.smul_comp, Polynomial.add_comp, hcompP, hcompQ, add_comm]
    have heval : (evenPolyOp A B m).eval 0 = A ^ m := by
      have hcoeff0_pow : ∀ (p : Polynomial R) (k : ℕ), (p ^ k).coeff 0 = (p.coeff 0) ^ k := by
        intro p k
        induction k with
        | zero => simp
        | succ t iht => rw [pow_succ, pow_succ, Polynomial.mul_coeff_zero, iht]
      unfold evenPolyOp
      have hPQ0 : P.eval 0 = A ^ m ∧ Q.eval 0 = A ^ m := by
        constructor
        · dsimp only [P]
          rw [← Polynomial.coeff_zero_eq_eval_zero, hcoeff0_pow, Polynomial.coeff_sub,
            Polynomial.coeff_C_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
            mul_zero, sub_zero]
        · dsimp only [Q]
          rw [← Polynomial.coeff_zero_eq_eval_zero, hcoeff0_pow, Polynomial.coeff_add,
            Polynomial.coeff_C_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
            mul_zero, add_zero]
      rw [Polynomial.eval_smul, Polynomial.eval_add, hPQ0.1, hPQ0.2]
      have : A ^ m + A ^ m = (2 : ℚ) • A ^ m := by
        rw [Algebra.smul_def, map_ofNat, two_mul]
      rw [this, smul_smul]
      norm_num
    have hodd : ∀ k : ℕ, Odd k → (evenPolyOp A B m).coeff k = 0 := by
      intro k hk
      have hcoeff_neg : ((evenPolyOp A B m).comp (-Polynomial.X)).coeff k =
          (-1 : R) ^ k * (evenPolyOp A B m).coeff k := by
        have h : ∀ p : Polynomial R, (p.comp (-Polynomial.X)).coeff k = (-1 : R) ^ k * p.coeff k := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ =>
            rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
          | monomial j r =>
            have hneg_comm : ∀ (n : ℕ) (a : R), a * (-1 : R) ^ n = (-1 : R) ^ n * a := by
              intro n a
              rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · rw [← two_mul, pow_mul, neg_one_sq, one_pow, mul_one, one_mul]
              · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, mul_neg_one, neg_one_mul]
            rw [Polynomial.monomial_comp,
              show (-Polynomial.X : Polynomial R) = Polynomial.C (-1) * Polynomial.X by simp,
              Commute.mul_pow (by
                show Polynomial.C (-1 : R) * Polynomial.X = Polynomial.X * Polynomial.C (-1 : R)
                simp)]
            rw [← map_pow, ← mul_assoc, ← Polynomial.C_mul]
            simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
            by_cases hkj : k = j
            · subst hkj; simp [hneg_comm]
            · simp [hkj, Ne.symm hkj]
        exact h (evenPolyOp A B m)
      rw [heven] at hcoeff_neg
      rcases hk with ⟨t, rfl⟩
      have hneg1 : (-1 : R) ^ (2 * t + 1) = -1 := by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hneg1, neg_one_mul] at hcoeff_neg
      have h2 : (2 : ℚ) • (evenPolyOp A B m).coeff (2 * t + 1) = 0 := by
        rw [Algebra.smul_def, map_ofNat, two_mul]
        nth_rw 1 [hcoeff_neg]
        exact neg_add_cancel _
      have := congrArg (fun x => (1 / 2 : ℚ) • x) h2
      simpa [smul_smul] using this
    have hdeg_PQ : (Polynomial.C A - Polynomial.C B * Polynomial.X : Polynomial R).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simpa using Polynomial.natDegree_X_le)
    have hdeg_PQ' : (Polynomial.C A + Polynomial.C B * Polynomial.X : Polynomial R).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simpa using Polynomial.natDegree_X_le)
    have hdeg : (evenPolyOp A B m).natDegree ≤ m := by
      unfold evenPolyOp
      refine (Polynomial.natDegree_smul_le _ _).trans ?_
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · calc P.natDegree ≤ m * (Polynomial.C A - Polynomial.C B * Polynomial.X).natDegree :=
              Polynomial.natDegree_pow_le
          _ ≤ m * 1 := Nat.mul_le_mul_left m hdeg_PQ
          _ = m := Nat.mul_one m
      · calc Q.natDegree ≤ m * (Polynomial.C A + Polynomial.C B * Polynomial.X).natDegree :=
              Polynomial.natDegree_pow_le
          _ ≤ m * 1 := Nat.mul_le_mul_left m hdeg_PQ'
          _ = m := Nat.mul_one m
    have hexp : evenPolyOp A B m =
        ∑ j ∈ Finset.range (m / 2 + 1),
          Polynomial.C ((evenPolyOp A B m).coeff (2 * j)) * Polynomial.X ^ (2 * j) := by
      ext k
      rw [Polynomial.finsetSum_coeff]
      by_cases hkeven : Even k
      · rcases hkeven with ⟨j, rfl⟩
        by_cases hj : j ≤ m / 2
        · rw [Finset.sum_eq_single j]
          · simp [two_mul]
          · intro i _ hne
            simp [show j + j ≠ 2 * i by omega]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          symm
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : i ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          simp [show j + j ≠ 2 * i by omega]
      · rw [hodd k (Nat.not_even_iff_odd.mp hkeven)]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Polynomial.coeff_C_mul_X_pow]
        have hne : k ≠ 2 * i := by intro heq; exact hkeven ⟨i, by omega⟩
        simp [hne]
    exact ⟨heven, heval, hodd, hdeg, hexp⟩
  · intro n R _ w f hsupp e he
    have hadd : ∀ (d : (Fin n × ℕ) →₀ ℕ) (u : Fin n × ℕ),
        monoWeight (d + Finsupp.single u 1) = monoWeight d + u.2 := by
      intro d u
      unfold monoWeight
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
      simp [Finsupp.sum_single_index]
    have hmono : ∀ (d : (Fin n × ℕ) →₀ ℕ) (r : R) (e' : (Fin n × ℕ) →₀ ℕ),
        monoWeight d = w →
        e' ∈ (jetDeriv n R (MvPolynomial.monomial d r)).support →
        monoWeight e' = w + 1 := by
      intro d r e' hd he'
      unfold jetDeriv at he'
      rw [MvPolynomial.mkDerivation_monomial] at he'
      have hne : (r • d.sum fun v k =>
          MvPolynomial.monomial (d - Finsupp.single v 1) (k : R) •
            (MvPolynomial.X (v.1, v.2 + 1) : MvPolynomial (Fin n × ℕ) R)).coeff e' ≠ 0 :=
        MvPolynomial.mem_support_iff.mp he'
      have hsum_ne : (∑ v ∈ d.support,
          MvPolynomial.monomial (d - Finsupp.single v 1) (d v : R) *
            (MvPolynomial.X (v.1, v.2 + 1) : MvPolynomial (Fin n × ℕ) R)).coeff e' ≠ 0 := by
        intro hz
        apply hne
        change (r • ∑ v ∈ d.support,
          MvPolynomial.monomial (d - Finsupp.single v 1) (d v : R) •
            (MvPolynomial.X (v.1, v.2 + 1) : MvPolynomial (Fin n × ℕ) R)).coeff e' = 0
        simp only [MvPolynomial.coeff_smul, smul_eq_mul]
        have hEq : (∑ v ∈ d.support,
            MvPolynomial.monomial (d - Finsupp.single v 1) (d v : R) •
              (MvPolynomial.X (v.1, v.2 + 1) : MvPolynomial (Fin n × ℕ) R)) =
          ∑ v ∈ d.support,
            MvPolynomial.monomial (d - Finsupp.single v 1) (d v : R) *
              (MvPolynomial.X (v.1, v.2 + 1) : MvPolynomial (Fin n × ℕ) R) := rfl
        exact (congrArg (fun p => r * p.coeff e') hEq).trans (by rw [hz, mul_zero])
      rw [MvPolynomial.coeff_sum] at hsum_ne
      have hex : ∃ v ∈ d.support,
          (MvPolynomial.monomial (d - Finsupp.single v 1) (d v : R) *
            (MvPolynomial.X (v.1, v.2 + 1) : MvPolynomial (Fin n × ℕ) R)).coeff e' ≠ 0 := by
        by_contra hall; push Not at hall
        exact hsum_ne (Finset.sum_eq_zero fun v hv => hall v hv)
      rcases hex with ⟨v, hv, hvne⟩
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial] at hvne
      by_cases heq : d - Finsupp.single v 1 + Finsupp.single (v.1, v.2 + 1) 1 = e'
      · subst heq
        have hpos : 1 ≤ d v := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
        have hsplit : d = (d - Finsupp.single v 1) + Finsupp.single v 1 := by
          ext u
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with huv
          · subst huv; omega
          · omega
        have hdw := hd
        rw [hsplit, hadd] at hdw
        rw [hadd]
        dsimp only
        omega
      · rw [if_neg heq] at hvne
        exact absurd rfl hvne
    have hsum_eq : jetDeriv n R f =
        ∑ d ∈ f.support, jetDeriv n R (MvPolynomial.monomial d (f.coeff d)) := by
      conv_lhs => rw [MvPolynomial.as_sum f]
      exact map_sum (jetDeriv n R) _ _
    rw [hsum_eq] at he
    have hne : (∑ d ∈ f.support, jetDeriv n R (MvPolynomial.monomial d (f.coeff d))).coeff e ≠ 0 :=
      MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_sum] at hne
    have hex : ∃ d ∈ f.support, (jetDeriv n R (MvPolynomial.monomial d (f.coeff d))).coeff e ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Finset.sum_eq_zero fun d hd => hall d hd)
    rcases hex with ⟨d, hd, hdne⟩
    exact hmono d (f.coeff d) e (hsupp d hd) (MvPolynomial.mem_support_iff.mpr hdne)
