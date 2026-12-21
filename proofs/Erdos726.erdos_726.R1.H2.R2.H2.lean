import OMAReductions.R_Erdos726_erdos_726_R1_H2_R2
import Mathlib

-- Step Erdos726.erdos_726.R1.H2.R2.H2: Reciprocal mass of primes in the high band is (1/4) log k + o(log k), via Mertens second theorem with O(1) error from Legendre bounds and summation by parts
-- Credit: @jacobtop-tcg

namespace OMA.JF726

open Finset

noncomputable def A (n : ℕ) : ℝ :=
  ∑ p ∈ (range (n+1)).filter Nat.Prime, Real.log (p:ℝ) / (p:ℝ)

noncomputable def S (n : ℕ) : ℝ :=
  ∑ p ∈ (range (n+1)).filter Nat.Prime, (1:ℝ) / (p:ℝ)

lemma mem_pr {n p : ℕ} (h : p ∈ (range (n+1)).filter Nat.Prime) : p.Prime ∧ p ≤ n := by
  rw [mem_filter, mem_range] at h
  exact ⟨h.2, by omega⟩

lemma log_fact (n : ℕ) : Real.log ((n.factorial : ℕ) : ℝ) =
    ∑ p ∈ (range (n+1)).filter Nat.Prime,
      ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p:ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  apply Finset.sum_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le ((hpp.dvd_factorial).1 hd), hpp⟩
  · intro p _ hp
    rw [Finsupp.notMem_support_iff] at hp
    simp [hp]

lemma fact_lower {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p n))]
  have h1 : 1 ∈ Ico 1 (Nat.log p n + 1) := by
    rw [mem_Ico]
    exact ⟨le_refl 1, Nat.succ_lt_succ (Nat.log_pos hp.one_lt hpn)⟩
  have h := Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using h

lemma log_succ_sub (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n:ℝ)+1) - Real.log (n:ℝ) ≤ 1 / (n:ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hn1 hn0)
  rw [Real.log_div hn1.ne' hn0.ne'] at h
  have e : ((n:ℝ)+1)/(n:ℝ) - 1 = 1/(n:ℝ) := by
    first | (field_simp; ring) | field_simp
  linarith

lemma R_bound (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (range (n+1)).filter Nat.Prime, Real.log (p:ℝ) / ((p:ℝ) * ((p:ℝ) - 1)) ≤
      2 - (Real.log (n:ℝ) + 2) / (n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : (range (1+1)).filter Nat.Prime = ∅ := by decide
    rw [h]
    simp
  | succ n hn ih =>
    rw [Finset.sum_filter, Finset.sum_range_succ, ← Finset.sum_filter]
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn1 : (0:ℝ) < (n:ℝ) + 1 := by linarith
    have hlog := log_succ_sub n hn
    have hlogn : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith)
    have h2 : ((n:ℝ)+1) * (Real.log ((n:ℝ)+1) - Real.log (n:ℝ)) ≤ 2 := by
      calc ((n:ℝ)+1) * (Real.log ((n:ℝ)+1) - Real.log (n:ℝ))
          ≤ ((n:ℝ)+1) * (1/(n:ℝ)) := mul_le_mul_of_nonneg_left hlog hn1.le
        _ ≤ 2 := by
          rw [mul_one_div, div_le_iff₀ hn0]
          linarith
    have key : Real.log ((n:ℝ)+1) / (((n:ℝ)+1) * (n:ℝ)) ≤
        (Real.log (n:ℝ) + 2)/(n:ℝ) - (Real.log ((n:ℝ)+1) + 2)/((n:ℝ)+1) := by
      rw [← sub_nonneg]
      have e : (Real.log (n:ℝ) + 2)/(n:ℝ) - (Real.log ((n:ℝ)+1) + 2)/((n:ℝ)+1) -
          Real.log ((n:ℝ)+1) / (((n:ℝ)+1) * (n:ℝ)) =
          (2 - ((n:ℝ)+1) * (Real.log ((n:ℝ)+1) - Real.log (n:ℝ))) / ((n:ℝ) * ((n:ℝ)+1)) := by
        first | (field_simp; ring) | field_simp
      rw [e]
      apply div_nonneg
      · linarith
      · positivity
    have hterm : (if (n+1).Prime then
        Real.log (((n+1 : ℕ)):ℝ) / ((((n+1 : ℕ)):ℝ) * ((((n+1 : ℕ)):ℝ) - 1)) else 0) ≤
        Real.log ((n:ℝ)+1) / (((n:ℝ)+1) * (n:ℝ)) := by
      split_ifs
      · push_cast
        rw [add_sub_cancel_right]
      · exact div_nonneg hlogn (by positivity)
    push_cast at hterm ⊢
    linarith

lemma A_bound (n : ℕ) (hn : 1 ≤ n) : |A n - Real.log (n:ℝ)| ≤ 3 := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hlf := log_fact n
  have hf : (0:ℝ) < ((n.factorial : ℕ):ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hup : (n:ℝ) * A n - Real.log 4 * n ≤ (n:ℝ) * Real.log n := by
    have h1 : Real.log ((n.factorial : ℕ):ℝ) ≤ (n:ℝ) * Real.log n := by
      rw [← Real.log_pow]
      apply Real.log_le_log hf
      exact_mod_cast Nat.factorial_le_pow n
    have hθ : ∑ p ∈ (range (n+1)).filter Nat.Prime, Real.log (p:ℝ) ≤ Real.log 4 * n := by
      exact le_trans (le_of_eq (Chebyshev.theta_eq_sum_primesLE_log n).symm)
        (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n))
    have h2 : (n:ℝ) * A n - ∑ p ∈ (range (n+1)).filter Nat.Prime, Real.log (p:ℝ) ≤
        Real.log ((n.factorial : ℕ):ℝ) := by
      rw [hlf, A, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpp, hpn⟩ := mem_pr hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
      have hl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      have hv : ((n / p : ℕ):ℝ) ≤ ((n.factorial.factorization p : ℕ):ℝ) := by
        exact_mod_cast fact_lower hpp hpn
      have hd : (n:ℝ)/p - 1 ≤ ((n / p : ℕ):ℝ) := by
        have h := Nat.lt_div_mul_add hpp.pos (a := n)
        have h' : (n:ℝ) < ((n/p:ℕ):ℝ) * p + p := by exact_mod_cast h
        rw [sub_le_iff_le_add, div_le_iff₀ hp0]
        linarith
      calc (n:ℝ) * (Real.log p / p) - Real.log p = ((n:ℝ)/p - 1) * Real.log p := by ring
        _ ≤ ((n.factorial.factorization p : ℕ):ℝ) * Real.log p :=
          mul_le_mul_of_nonneg_right (le_trans hd hv) hl
    linarith
  have hlo : (n:ℝ) * Real.log n - n ≤ (n:ℝ) * A n + 2 * n := by
    have h1 : (n:ℝ) * Real.log n - n ≤ Real.log ((n.factorial : ℕ):ℝ) := by
      have h := Real.pow_div_factorial_le_exp (x := (n:ℝ)) (Nat.cast_nonneg n) n
      have h' := (Real.log_le_iff_le_exp (div_pos (pow_pos hnR n) hf)).2 h
      rw [Real.log_div (pow_pos hnR n).ne' hf.ne', Real.log_pow] at h'
      linarith
    have h2 : Real.log ((n.factorial : ℕ):ℝ) ≤ (n:ℝ) * A n +
        (n:ℝ) * ∑ p ∈ (range (n+1)).filter Nat.Prime,
          Real.log (p:ℝ) / ((p:ℝ) * ((p:ℝ) - 1)) := by
      rw [hlf, A, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpp, hpn⟩ := mem_pr hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
      have hp1 : (0:ℝ) < (p:ℝ) - 1 := by
        have : (1:ℝ) < p := by exact_mod_cast hpp.one_lt
        linarith
      have hl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      have hv : ((n.factorial.factorization p : ℕ):ℝ) ≤ (n:ℝ) / ((p:ℝ) - 1) := by
        have h := Nat.factorization_factorial_le_div_pred hpp n
        have h' : ((n.factorial.factorization p : ℕ):ℝ) ≤ ((n / (p-1) : ℕ):ℝ) := by
          exact_mod_cast h
        have h'' : ((n / (p-1) : ℕ):ℝ) ≤ (n:ℝ) / ((p - 1 : ℕ):ℝ) := Nat.cast_div_le
        rw [Nat.cast_sub hpp.one_lt.le, Nat.cast_one] at h''
        exact le_trans h' h''
      calc ((n.factorial.factorization p : ℕ):ℝ) * Real.log (p:ℝ)
          ≤ (n:ℝ) / ((p:ℝ) - 1) * Real.log p := mul_le_mul_of_nonneg_right hv hl
        _ = (n:ℝ) * (Real.log p / p) + (n:ℝ) * (Real.log p / ((p:ℝ) * ((p:ℝ) - 1))) := by
          first | (field_simp; ring) | field_simp
    have h3 := R_bound n hn
    have h4 : 0 ≤ (Real.log (n:ℝ) + 2) / (n:ℝ) := by
      have := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
      exact div_nonneg (by linarith) hnR.le
    have h5 : (n:ℝ) * ∑ p ∈ (range (n+1)).filter Nat.Prime,
          Real.log (p:ℝ) / ((p:ℝ) * ((p:ℝ) - 1)) ≤ (n:ℝ) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hnR.le
    linarith
  have hlog4 : Real.log 4 ≤ 3 := by
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_lt_d9
    linarith
  rw [abs_le]
  constructor
  · have h : (n:ℝ) * (-3) ≤ (n:ℝ) * (A n - Real.log (n:ℝ)) := by linarith
    exact le_of_mul_le_mul_left h hnR
  · have h3 := mul_le_mul_of_nonneg_right hlog4 hnR.le
    have h : (n:ℝ) * (A n - Real.log (n:ℝ)) ≤ (n:ℝ) * 3 := by linarith
    exact le_of_mul_le_mul_left h hnR

lemma A_succ (M : ℕ) : A (M+1) = A M +
    (if (M+1).Prime then Real.log ((M+1 : ℕ):ℝ) / ((M+1 : ℕ):ℝ) else 0) := by
  rw [A, A, Finset.sum_filter, Finset.sum_range_succ, ← Finset.sum_filter]

lemma S_succ (M : ℕ) : S (M+1) = S M +
    (if (M+1).Prime then (1:ℝ) / ((M+1 : ℕ):ℝ) else 0) := by
  rw [S, S, Finset.sum_filter, Finset.sum_range_succ, ← Finset.sum_filter]

lemma step_real (L L' a : ℝ) (hL : 0 < L) (h1 : L ≤ L') (h2 : L' ≤ L + 1)
    (ha : |a - L| ≤ 3) :
    |a * (1/L - 1/L') - (Real.log L' - Real.log L)| ≤ 4 * (1/L - 1/L') := by
  have hL' : 0 < L' := lt_of_lt_of_le hL h1
  have hd : 0 ≤ 1/L - 1/L' := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hL h1
  have e1 : L * (1/L - 1/L') = 1 - (L'/L)⁻¹ := by
    first | (field_simp; ring) | field_simp
  have e2 : L' * (1/L - 1/L') = L'/L - 1 := by
    first | (field_simp; ring) | field_simp
  have hx : 0 < L'/L := div_pos hL' hL
  have g1 := Real.one_sub_inv_le_log_of_pos hx
  have g2 := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div hL'.ne' hL.ne'] at g1 g2
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  have u1 : a * (1/L - 1/L') ≤ (L + 3) * (1/L - 1/L') :=
    mul_le_mul_of_nonneg_right (by linarith) hd
  have u2 : (L - 3) * (1/L - 1/L') ≤ a * (1/L - 1/L') :=
    mul_le_mul_of_nonneg_right (by linarith) hd
  have u3 : (L' - L) * (1/L - 1/L') ≤ 1 * (1/L - 1/L') :=
    mul_le_mul_of_nonneg_right (by linarith) hd
  rw [abs_le]
  constructor
  · linarith
  · linarith

lemma E_bound (M : ℕ) (hM : 2 ≤ M) :
    |(S M - A M / Real.log (M:ℝ) - Real.log (Real.log (M:ℝ))) -
      (S 2 - A 2 / Real.log ((2:ℕ):ℝ) - Real.log (Real.log ((2:ℕ):ℝ)))| ≤
      4 * (1 / Real.log ((2:ℕ):ℝ) - 1 / Real.log (M:ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    have hMR : (2:ℝ) ≤ M := by exact_mod_cast hM
    have hL : 0 < Real.log (M:ℝ) := Real.log_pos (by linarith)
    have hLL : Real.log (M:ℝ) ≤ Real.log ((M+1 : ℕ):ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have hL1 : Real.log ((M+1 : ℕ):ℝ) ≤ Real.log (M:ℝ) + 1 := by
      have h := log_succ_sub M (by omega)
      have h' : 1 / (M:ℝ) ≤ 1 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      push_cast
      linarith
    have hL' : 0 < Real.log ((M+1 : ℕ):ℝ) := lt_of_lt_of_le hL hLL
    have hstep := step_real _ _ (A M) hL hLL hL1 (A_bound M (by omega))
    have hcancel : (if (M+1).Prime then (1:ℝ) / ((M+1 : ℕ):ℝ) else 0) -
        (if (M+1).Prime then Real.log ((M+1 : ℕ):ℝ) / ((M+1 : ℕ):ℝ) else 0) /
          Real.log ((M+1 : ℕ):ℝ) = 0 := by
      split_ifs
      · have hne : ((M+1 : ℕ):ℝ) ≠ 0 := by positivity
        have hne' := hL'.ne'
        first | (field_simp; ring) | field_simp
      · simp
    rw [S_succ M, A_succ M]
    have e : (S M + (if (M+1).Prime then (1:ℝ) / ((M+1 : ℕ):ℝ) else 0) -
          (A M + (if (M+1).Prime then Real.log ((M+1 : ℕ):ℝ) / ((M+1 : ℕ):ℝ) else 0)) /
            Real.log ((M+1 : ℕ):ℝ) - Real.log (Real.log ((M+1 : ℕ):ℝ))) -
          (S 2 - A 2 / Real.log ((2:ℕ):ℝ) - Real.log (Real.log ((2:ℕ):ℝ))) =
        ((S M - A M / Real.log (M:ℝ) - Real.log (Real.log (M:ℝ))) -
          (S 2 - A 2 / Real.log ((2:ℕ):ℝ) - Real.log (Real.log ((2:ℕ):ℝ)))) +
        (A M * (1 / Real.log (M:ℝ) - 1 / Real.log ((M+1 : ℕ):ℝ)) -
          (Real.log (Real.log ((M+1 : ℕ):ℝ)) - Real.log (Real.log (M:ℝ)))) +
        ((if (M+1).Prime then (1:ℝ) / ((M+1 : ℕ):ℝ) else 0) -
        (if (M+1).Prime then Real.log ((M+1 : ℕ):ℝ) / ((M+1 : ℕ):ℝ) else 0) /
          Real.log ((M+1 : ℕ):ℝ)) := by
      ring
    rw [e, hcancel, add_zero]
    first
      | exact (abs_add_le _ _).trans (by linarith)
      | exact (abs_add _ _).trans (by linarith)

lemma S_bound : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → |S N - Real.log (Real.log (N:ℝ))| ≤ C := by
  refine ⟨|S 2 - A 2 / Real.log ((2:ℕ):ℝ) - Real.log (Real.log ((2:ℕ):ℝ))| +
    4 * (1 / Real.log ((2:ℕ):ℝ)) + 1 + 3 * (1 / Real.log ((2:ℕ):ℝ)), ?_⟩
  intro N hN
  have hE := E_bound N hN
  have hA := A_bound N (by omega)
  have h2 : (0:ℝ) < Real.log ((2:ℕ):ℝ) := Real.log_pos (by norm_num)
  have hL2 : Real.log ((2:ℕ):ℝ) ≤ Real.log (N:ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hL : 0 < Real.log (N:ℝ) := lt_of_lt_of_le h2 hL2
  have hinv := one_div_le_one_div_of_le h2 hL2
  have hinv0 : 0 ≤ 1 / Real.log (N:ℝ) := by positivity
  have hq : |A N / Real.log (N:ℝ) - 1| ≤ 3 * (1 / Real.log (N:ℝ)) := by
    have hne := hL.ne'
    have e : A N / Real.log (N:ℝ) - 1 = (A N - Real.log (N:ℝ)) * (1 / Real.log (N:ℝ)) := by
      first | (field_simp; ring) | field_simp
    rw [e, abs_mul, abs_of_nonneg hinv0]
    exact mul_le_mul_of_nonneg_right hA hinv0
  have h0 := neg_abs_le (S 2 - A 2 / Real.log ((2:ℕ):ℝ) - Real.log (Real.log ((2:ℕ):ℝ)))
  have h0' := le_abs_self (S 2 - A 2 / Real.log ((2:ℕ):ℝ) - Real.log (Real.log ((2:ℕ):ℝ)))
  rw [abs_le] at hE hq ⊢
  constructor <;> linarith [hE.1, hE.2, hq.1, hq.2]

lemma band (C : ℝ) (hC : ∀ N : ℕ, 2 ≤ N → |S N - Real.log (Real.log (N:ℝ))| ≤ C)
    (k : ℕ) (hk : 625 ≤ k) (j : ℕ) (hx : 2^k + j*(k+1)^2 < 2^(k+1)) :
    |(∑ p ∈ (Finset.range (2^k + j*(k+1)^2+1)).filter (fun p : ℕ => p.Prime ∧ (k+3)^4<p ∧ 2^(k.sqrt.sqrt^3)<p), (1:ℝ)/p) - (1:ℝ)/4*Real.log (k:ℝ)| ≤ 2*C+4 := by
  have h25 : 25 ≤ k.sqrt := Nat.le_sqrt.2 (by omega)
  have hs5' : 5 ≤ k.sqrt.sqrt := Nat.le_sqrt.2 (by omega)
  have hs4' : k.sqrt.sqrt^4 ≤ k := by
    have a := Nat.sqrt_le' k.sqrt
    have b := Nat.sqrt_le' k
    calc k.sqrt.sqrt^4 = (k.sqrt.sqrt^2)^2 := by ring
      _ ≤ (k.sqrt)^2 := Nat.pow_le_pow_left a 2
      _ ≤ k := b
  have hk4' : k < (k.sqrt.sqrt+1)^4 := by
    have a : k.sqrt + 1 ≤ (k.sqrt.sqrt+1)^2 := Nat.lt_succ_sqrt' k.sqrt
    have b : k < (k.sqrt+1)^2 := Nat.lt_succ_sqrt' k
    calc k < (k.sqrt+1)^2 := b
      _ ≤ ((k.sqrt.sqrt+1)^2)^2 := Nat.pow_le_pow_left a 2
      _ = (k.sqrt.sqrt+1)^4 := by ring
  obtain ⟨s, hsdef⟩ : ∃ s, s = k.sqrt.sqrt := ⟨_, rfl⟩
  rw [← hsdef] at hs5' hs4' hk4' ⊢
  have hBT : (k+3)^4 < 2^(s^3) := by
    have h1 : k + 3 < 32 * s^4 := by
      have h : (s+1)^4 ≤ (2*s)^4 := Nat.pow_le_pow_left (by omega) 4
      have e : (2*s)^4 = 16 * s^4 := by ring
      have h0 : 1 ≤ s^4 := Nat.one_le_pow _ _ (by omega)
      omega
    have h2 : (k+3)^4 < (32 * s^4)^4 := Nat.pow_lt_pow_left h1 (by norm_num)
    have h3 : (32 * s^4)^4 = 2^20 * s^16 := by ring
    have h4 : s^16 ≤ (2^s)^16 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 16
    have h5 : 2^20 * (2^s)^16 = 2^(20 + s*16) := by rw [← pow_mul, ← pow_add]
    have h6 : 20 + s*16 ≤ s^3 := by
      have h25s : 25 ≤ s*s := Nat.mul_le_mul hs5' hs5'
      have h7 : 25 * s ≤ s*s*s := Nat.mul_le_mul_right s h25s
      have e : s^3 = s*s*s := by ring
      omega
    calc (k+3)^4 < (32*s^4)^4 := h2
      _ = 2^20 * s^16 := h3
      _ ≤ 2^20 * (2^s)^16 := Nat.mul_le_mul_left _ h4
      _ = 2^(20+s*16) := h5
      _ ≤ 2^(s^3) := Nat.pow_le_pow_right (by norm_num) h6
  have hs3 : s^3 ≤ k := le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hs4'
  have hs1 : 1 ≤ s^3 := Nat.one_le_pow _ _ (by omega)
  have hTx' : 2^(s^3) ≤ 2^k + j*(k+1)^2 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hs3) (Nat.le_add_right _ _)
  have hT2' : 2 ≤ 2^(s^3) := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^(s^3) := Nat.pow_le_pow_right (by norm_num) hs1
  have hx1' : 2^k ≤ 2^k + j*(k+1)^2 := Nat.le_add_right _ _
  have hTcast : ((2^(s^3) : ℕ):ℝ) = (2:ℝ)^(s^3) := by norm_num
  obtain ⟨T, hT⟩ : ∃ T, T = 2^(s^3) := ⟨_, rfl⟩
  obtain ⟨x, hxdef⟩ : ∃ x, x = 2^k + j*(k+1)^2 := ⟨_, rfl⟩
  rw [← hT] at hBT hTx' hT2' hTcast ⊢
  rw [← hxdef] at hx hTx' hx1' ⊢
  have hsplit : (range (x+1)).filter Nat.Prime = (range (T+1)).filter Nat.Prime ∪
      (range (x+1)).filter (fun p : ℕ => p.Prime ∧ (k+3)^4<p ∧ T<p) := by
    ext p
    simp only [mem_union, mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : p ≤ T
      · left
        exact ⟨by omega, h2⟩
      · right
        exact ⟨h1, h2, by omega, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, _, _⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨h1, h2⟩
  have hdisj : Disjoint ((range (T+1)).filter Nat.Prime)
      ((range (x+1)).filter (fun p : ℕ => p.Prime ∧ (k+3)^4<p ∧ T<p)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [mem_filter, mem_range] at h1 h2
    omega
  have hsum : S x = S T + ∑ p ∈ (range (x+1)).filter (fun p : ℕ => p.Prime ∧ (k+3)^4<p ∧ T<p), (1:ℝ)/p := by
    rw [S, S, hsplit, Finset.sum_union hdisj]
  have hCx := hC x (by omega)
  have hCT := hC T hT2'
  have l2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have l2' := Real.log_two_lt_d9
  have hkR : (625:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hsR : (5:ℝ) ≤ s := by exact_mod_cast hs5'
  have hs0 : (0:ℝ) < s := by linarith
  have hx1 : (2:ℝ)^k ≤ (x:ℝ) := by exact_mod_cast hx1'
  have hx2 : (x:ℝ) ≤ (2:ℝ)^(k+1) := by exact_mod_cast hx.le
  have hlx1 : (k:ℝ) * Real.log 2 ≤ Real.log (x:ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hx1
  have hlx2 : Real.log (x:ℝ) ≤ 2 * ((k:ℝ) * Real.log 2) := by
    have h : Real.log (x:ℝ) ≤ Real.log ((2:ℝ)^(k+1)) :=
      Real.log_le_log (lt_of_lt_of_le (by positivity) hx1) hx2
    rw [Real.log_pow] at h
    push_cast at h
    have h1 := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ k by linarith) l2.le
    linarith
  have llx1 : Real.log (k:ℝ) + Real.log (Real.log 2) ≤ Real.log (Real.log (x:ℝ)) := by
    rw [← Real.log_mul hk0.ne' l2.ne']
    exact Real.log_le_log (by positivity) hlx1
  have llx2 : Real.log (Real.log (x:ℝ)) ≤
      Real.log 2 + (Real.log (k:ℝ) + Real.log (Real.log 2)) := by
    rw [← Real.log_mul hk0.ne' l2.ne', ← Real.log_mul (two_ne_zero) (mul_pos hk0 l2).ne']
    exact Real.log_le_log (lt_of_lt_of_le (by positivity) hlx1) hlx2
  have hlT : Real.log (T:ℝ) = (s:ℝ)^3 * Real.log 2 := by
    rw [hTcast, Real.log_pow]
    norm_num
  have llT : Real.log (Real.log (T:ℝ)) = 3 * Real.log (s:ℝ) + Real.log (Real.log 2) := by
    rw [hlT, Real.log_mul (pow_pos hs0 3).ne' l2.ne', Real.log_pow]
    norm_num
  have lk1 : 4 * Real.log (s:ℝ) ≤ Real.log (k:ℝ) := by
    have h : (s:ℝ)^4 ≤ k := by exact_mod_cast hs4'
    have h' := Real.log_le_log (pow_pos hs0 4) h
    rw [Real.log_pow] at h'
    norm_num at h'
    linarith
  have lk2 : Real.log (k:ℝ) ≤ 4 * Real.log (s:ℝ) + 4 * Real.log 2 := by
    have h : (k:ℝ) ≤ ((s:ℝ)+1)^4 := by exact_mod_cast hk4'.le
    have h1 : ((s:ℝ)+1)^4 ≤ (2*(s:ℝ))^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h' := Real.log_le_log hk0 (le_trans h h1)
    rw [Real.log_pow, Real.log_mul (by norm_num) hs0.ne'] at h'
    norm_num at h'
    linarith
  rw [abs_le] at hCx hCT ⊢
  constructor <;> linarith [hCx.1, hCx.2, hCT.1, hCT.2]

end OMA.JF726

theorem OMA.solution : OMA.R_Erdos726_erdos_726_R1_H2_R2.H2 := by
  show ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ j : ℕ, let x := 2^k + j*(k+1)^2; let B := (k+3)^4; let T := 2^(k.sqrt.sqrt^3); x < 2^(k+1) → |(∑ p ∈ (Finset.range (x+1)).filter (fun p : ℕ => p.Prime ∧ B<p ∧ T<p), (1:ℝ)/p) - (1:ℝ)/4*Real.log (k:ℝ)| ≤ ε*Real.log (k:ℝ)
  intro ε hε
  obtain ⟨C, hC⟩ := OMA.JF726.S_bound
  refine ⟨max 625 ⌈Real.exp ((2*C+4)/ε)⌉₊, ?_⟩
  intro k hk j
  dsimp only
  intro hx
  have hk1 : 625 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : ⌈Real.exp ((2*C+4)/ε)⌉₊ ≤ k := le_trans (le_max_right _ _) hk
  have hkR : Real.exp ((2*C+4)/ε) ≤ (k:ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk2)
  have hk0 : (0:ℝ) < k := lt_of_lt_of_le (Real.exp_pos _) hkR
  have hlog : (2*C+4)/ε ≤ Real.log (k:ℝ) := (Real.le_log_iff_exp_le hk0).2 hkR
  have hfin : 2*C+4 ≤ ε * Real.log (k:ℝ) := (div_le_iff₀' hε).1 hlog
  exact le_trans (OMA.JF726.band C hC k hk1 j hx) hfin
