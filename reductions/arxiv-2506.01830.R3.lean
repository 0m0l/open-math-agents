import OMAStatements.S_arxiv_2506_01830
import Mathlib

/-! A least counterexample to the divisor-sum analogue must avoid
one-step and two-step descent. More specifically, it and its first
odd successor must both have a repeated prime divisor.

The second restriction uses multiplicativity twice. If T(n) is
squarefree, the T-images of separate prime-power factors of n are
pairwise coprime and squarefree. The contraction for a nonunit
squarefree input beats the maximal prime-power divisor-sum expansion.
Thus the whole two-step map is strictly contracting there.
-/

namespace OMA.R_arxiv_2506_01830_R3

open ArithmeticFunction

private def T (n : ℕ) : ℕ := ordCompl[2] (sigma 1 n)

private lemma T_one : T 1 = 1 := by simp [T]

private lemma T_mul {a b : ℕ} (h : a.Coprime b) : T (a*b) = T a * T b := by
  unfold T
  rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime h, Nat.ordCompl_mul]

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n :=
  Nat.ordCompl_pos 2 (sigma_pos_iff.mpr hn).ne'

private lemma T_odd {n : ℕ} (hn : 0 < n) : Odd (T n) := by
  apply Nat.odd_iff.mpr
  have nz : sigma 1 n ≠ 0 := (sigma_pos_iff.mpr hn).ne'
  have := Nat.not_dvd_ordCompl Nat.prime_two nz
  unfold T
  omega

private lemma T_le_sigma {n : ℕ} (hn : 0 < n) : T n ≤ sigma 1 n :=
  Nat.le_of_dvd (sigma_pos_iff.mpr hn) (Nat.ordCompl_dvd _ _)

private lemma T_prime_contract {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    3*T p ≤ 2*p := by
  have hs : sigma 1 p = p+1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (sigma_one_apply_prime_pow (i := 1) hp)
  have hpar : 2 ∣ p+1 := by
    have := Nat.odd_iff.mp ho
    omega
  have hd : 2 ∣ ordProj[2] (p+1) := by
    have hh := Nat.ordProj_dvd_ordProj_of_dvd (a:=2) (b:=p+1) (by omega) hpar 2
    have htwo : ordProj[2] 2 = 2 := by
      rw [Nat.prime_two.factorization_self, pow_one]
    rwa [htwo] at hh
  have hl : 2 ≤ ordProj[2] (p+1) :=
    Nat.le_of_dvd (Nat.ordProj_pos _ _) hd
  have he := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have hT : 2*T p ≤ p+1 := by
    rw [T, hs]
    calc
      _ ≤ ordProj[2] (p+1) * ordCompl[2] (p+1) := Nat.mul_le_mul_right _ hl
      _ = _ := he
  have hthree : 3 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp ho
    omega
  omega

private lemma squarefree_contract (n : ℕ) (ho : Odd n) (hs : Squarefree n)
    (hn : 1 < n) : 3*T n ≤ 2*n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    have hpr : (p ^ e).Prime := (Nat.squarefree_and_prime_pow_iff_prime).mp
      ⟨hs, hp.isPrimePow.pow (by
        intro h
        subst e
        simp at hn)⟩
    exact T_prime_contract hpr ho
  | coprime a b ha hb hab ia ib =>
    have hA := ia ((Nat.odd_mul.mp ho).1) hs.of_mul_left ha
    have hB := ib ((Nat.odd_mul.mp ho).2) hs.of_mul_right hb
    have hBle : T b ≤ b := by omega
    rw [T_mul hab, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul hA hBle

private lemma prime_pow_bound {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) (e : ℕ) :
    2 * sigma 1 (p^e) < 3 * p^e := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    have hw : 3 * p^e ≤ p^(e+1) := by
      rw [pow_succ]
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right (p^e) h3
    rw [Finset.sum_range_succ]
    omega

theorem two_step (n : ℕ) (ho : Odd n) (hs : Squarefree (T n))
    (hn : 1 < n) : T (T n) < n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    have hpo : Odd p := by
      cases e with
      | zero => simp at hn
      | succ e => rw [pow_succ] at ho; exact ((Nat.odd_mul.mp ho).2)
    have h3 : 3 ≤ p := by
      have := hp.two_le
      have := Nat.odd_iff.mp hpo
      omega
    have hpos := T_pos (show 0 < p^e by omega)
    rcases eq_or_lt_of_le (show 1 ≤ T (p^e) by omega) with h | h
    · rw [← h, T_one]; exact hn
    · have hc := squarefree_contract _ (T_odd (show 0 < p^e by omega)) hs h
      have hle := T_le_sigma (show 0 < p^e by omega)
      have hb := prime_pow_bound hp h3 e
      omega
  | coprime a b ha hb hab ia ib =>
    rw [T_mul hab] at hs ⊢
    rw [T_mul (Nat.coprime_of_squarefree_mul hs)]
    have hA := ia ((Nat.odd_mul.mp ho).1) hs.of_mul_left ha
    have hB := ib ((Nat.odd_mul.mp ho).2) hs.of_mul_right hb
    exact Nat.mul_lt_mul_of_lt_of_lt hA hB



private theorem T_termination (goal : ∀ n : ℕ, Odd n → 1 < n →
    ¬ Squarefree n → ¬ Squarefree (T n) → n ≤ T n → n ≤ T (T n) →
    ∃ k, T^[k] n = 1) : ∀ n : ℕ, Odd n → ∃ k, T^[k] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ho
    have hn : 0 < n := by
      have := Nat.odd_iff.mp ho
      omega
    by_cases one : n = 1
    · exact ⟨0, one⟩
    have big : 1 < n := by omega
    have oT : Odd (T n) := T_odd hn
    have oTT : Odd (T (T n)) := T_odd (T_pos hn)
    by_cases hT : T n < n
    · obtain ⟨k, hk⟩ := ih (T n) hT oT
      exact ⟨k+1, by rwa [Function.iterate_succ_apply]⟩
    by_cases hTT : T (T n) < n
    · obtain ⟨k, hk⟩ := ih (T (T n)) hTT oTT
      exact ⟨k+1+1, by rwa [Function.iterate_succ_apply, Function.iterate_succ_apply]⟩
    have sf : ¬ Squarefree n := fun h =>
      hT (by have := squarefree_contract n ho h big; omega)
    have sfT : ¬ Squarefree (T n) := fun h => hTT (two_step n ho h big)
    exact goal n ho big sf sfT (Nat.le_of_not_gt hT) (Nat.le_of_not_gt hTT)

-- The bridge from positive starts to odd-part iterates follows the canonical
-- R1 reduction, merged as pull request 89222.
open OMA.S_arxiv_2506_01830

private lemma R_of_odd {n : ℕ} (h : n % 2 = 1) : R n = ArithmeticFunction.sigma 1 n := by
  simp [R, h]

private lemma R_of_even {n : ℕ} (h : n % 2 = 0) : R n = n / 2 := by
  simp [R, h]

private lemma ordCompl_odd {n : ℕ} (hn : n ≠ 0) : ordCompl[2] n % 2 = 1 := by
  have := Nat.not_dvd_ordCompl Nat.prime_two hn
  omega

/-- From any `n > 0`, halving reaches the odd part of `n`. -/
private lemma reach_ordCompl : ∀ n : ℕ, 0 < n → ∃ j : ℕ, R^[j] n = ordCompl[2] n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm : 0 < m := by omega
      obtain ⟨j, hj⟩ := ih m (by omega) hm
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, R_of_even h, Nat.mul_div_cancel_left _ (by norm_num), hj]
      have := Nat.ordCompl_self_pow_mul m 1 Nat.prime_two
      rw [pow_one] at this
      exact this.symm
    · refine ⟨0, ?_⟩
      have hnd : ¬ 2 ∣ n := by omega
      simp [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).mpr (Or.inr hnd)]

/-- Every iterate of the odd-part map from an odd number is odd. -/
private lemma iter_odd (m : ℕ) (hm : m % 2 = 1) : ∀ k : ℕ,
    (fun x : ℕ => ordCompl[2] (ArithmeticFunction.sigma 1 x))^[k] m % 2 = 1 := by
  intro k
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ordCompl_odd ?_
    exact (ArithmeticFunction.sigma_pos_iff.mpr (by omega)).ne'

/-- From an odd `m`, the `R`-orbit passes through every iterate of the odd-part map. -/
private lemma reach_iterate (m : ℕ) (hm : m % 2 = 1) : ∀ k : ℕ, ∃ J : ℕ,
    R^[J] m = (fun x : ℕ => ordCompl[2] (ArithmeticFunction.sigma 1 x))^[k] m := by
  intro k
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨J, hJ⟩ := ih
    have hxodd := iter_odd m hm k
    have hspos : 0 < ArithmeticFunction.sigma 1
        ((fun x : ℕ => ordCompl[2] (ArithmeticFunction.sigma 1 x))^[k] m) :=
      ArithmeticFunction.sigma_pos_iff.mpr (by omega)
    obtain ⟨j, hj⟩ := reach_ordCompl _ hspos
    refine ⟨j + (1 + J), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hJ, Function.iterate_one,
      R_of_odd hxodd, hj, Function.iterate_succ_apply']

/-- Exclude nonterminating square starts with no immediate descent
and a nonsquarefree successor. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 1 < n → IsSquare n →
    ¬ Squarefree n → ¬ Squarefree (T n) → n ≤ T n → n ≤ T (T n) →
    ∃ k, T^[k] n = 1

/-- Exclude nonterminating nonsquare starts with no immediate descent
and a nonsquarefree successor. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 1 < n → ¬ IsSquare n →
    ¬ Squarefree n → ¬ Squarefree (T n) → n ≤ T n → n ≤ T (T n) →
    ∃ k, T^[k] n = 1

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_01830.main := by
  intro h1 h2
  have h := T_termination (fun n ho hn ha hb hc hd => by
    by_cases hs : IsSquare n
    · exact h1 n ho hn hs ha hb hc hd
    · exact h2 n ho hn hs ha hb hc hd)
  intro n hn
  obtain ⟨j, hj⟩ := reach_ordCompl n hn
  have ho := ordCompl_odd hn.ne'
  obtain ⟨k, hk⟩ := h (ordCompl[2] n) (Nat.odd_iff.mpr ho)
  obtain ⟨J, hJ⟩ := reach_iterate _ ho k
  refine ⟨J+j, ?_⟩
  rw [Function.iterate_add_apply, hj, hJ]
  exact hk

end OMA.R_arxiv_2506_01830_R3
