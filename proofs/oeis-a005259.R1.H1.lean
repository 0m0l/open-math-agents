import OMAReductions.R_oeis_a005259_R1
import Mathlib

/-!
Bertrand's postulate for primes congruent to 3 mod 4

Elementary proof of `OMA.R_oeis_a005259_R1.H1`: for every `n ≥ 4`, there is a prime
`q ≡ 3 (mod 4)` with `n < q ≤ 2 * n`.

1. Using `C6 k = (6 * k).choose (3 * k) * (3 * k).choose k ≤ 432 ^ k`, every prime in
   `(k, 6 * k]` divides `C6 k`. Together with a 210-sieve base check for `N < 108`,
   this yields `(primorial N) ^ 2 ≤ 14 ^ N` for all `N`.
2. Comparing `A r = ∏ j ∈ range r, (4 * j + 3)` and `B r = ∏ j ∈ range r, (2 * j + 1)`
   via exact prime-power counts gives `(P3 (4 * s)) ^ 2 ≤ 784 ^ s * (4 * s + 1) * E_s ^ 2`.
3. If no prime `q ≡ 3 (mod 4)` lies in `(n, 2 * n]`, then every odd prime factor of
   `A r / B (r + 1)` with `p ^ 2 > 4 * r` has `p ≡ 3 (mod 4)` and `p ≤ 4 * r / 5`.
   Comparing `2 ^ r < (2 * r + 1) * P3 (4 * s) * E_r` yields a contradiction for
   `n ≥ 3025000`, while a 21-prime ladder covers `4 ≤ n < 3025000`.
-/

namespace Oeisa005259H1

open Finset

private lemma lt_two_pow_succ (n : ℕ) : n < 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    calc k + 1 < 2 ^ (k + 1) + 2 ^ (k + 1) := by omega
      _ = 2 ^ (k + 2) := by ring

private lemma add_div_le_sum_div (a b d : ℕ) : a / d + b / d ≤ (a + b) / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [Nat.le_div_iff_mul_le hd]
    calc (a / d + b / d) * d = (a / d) * d + (b / d) * d := by ring
      _ ≤ a + b := Nat.add_le_add (Nat.div_mul_le_self a d) (Nat.div_mul_le_self b d)

private lemma factorization_prod_eq_sum_card {p K : ℕ} (hp : p.Prime)
    (S : Finset ℕ) (f : ℕ → ℕ)
    (hf_pos : ∀ j ∈ S, 0 < f j) (hf_lt : ∀ j ∈ S, f j < p ^ (K + 1)) :
    (∏ j ∈ S, f j).factorization p =
      ∑ a ∈ Icc 1 K, (S.filter (fun j => p ^ a ∣ f j)).card := by
  have hne : ∀ j ∈ S, f j ≠ 0 := fun j hj => (hf_pos j hj).ne'
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hterm : ∀ j ∈ S, (f j).factorization p =
      ∑ a ∈ Icc 1 K, if p ^ a ∣ f j then 1 else 0 := by
    intro j hj
    set e := (f j).factorization p
    have he_le : e ≤ K := by
      have hdvd : p ^ e ∣ f j := (hp.pow_dvd_iff_le_factorization (hne j hj)).mpr le_rfl
      have hle : p ^ e ≤ f j := Nat.le_of_dvd (hf_pos j hj) hdvd
      have hlt : p ^ e < p ^ (K + 1) := lt_of_le_of_lt hle (hf_lt j hj)
      have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
      omega
    have hfilt : (Icc 1 K).filter (fun a => p ^ a ∣ f j) = Icc 1 e := by
      ext a
      simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization (hne j hj)]
      omega
    rw [← Finset.card_filter, hfilt, Nat.card_Icc]
    omega
  calc ∑ j ∈ S, (f j).factorization p
      = ∑ j ∈ S, ∑ a ∈ Icc 1 K, if p ^ a ∣ f j then 1 else 0 := Finset.sum_congr rfl hterm
    _ = ∑ a ∈ Icc 1 K, ∑ j ∈ S, if p ^ a ∣ f j then 1 else 0 := Finset.sum_comm
    _ = ∑ a ∈ Icc 1 K, (S.filter (fun j => p ^ a ∣ f j)).card := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.card_filter]

private lemma factorial_eq_prod_range (m : ℕ) :
    m.factorial = ∏ j ∈ range m, (j + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Finset.prod_range_succ, ih, mul_comm]

private lemma card_filter_dvd_range_succ (m M : ℕ) (hM : 0 < M) :
    ((range m).filter (fun j => M ∣ j + 1)).card = m / M := by
  rw [← Finset.card_range (m / M)]
  refine Finset.card_bij (fun j _ => (j + 1) / M - 1) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    obtain ⟨hjm, ⟨q, hq⟩⟩ := hj
    have hqpos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · omega
      · exact hqp
    have hdiv : (j + 1) / M = q := by
      rw [hq, Nat.mul_div_cancel_left q hM]
    have hqle : q ≤ m / M := by
      rw [Nat.le_div_iff_mul_le hM]
      nlinarith
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [mem_filter, mem_range] at hj₁ hj₂
    obtain ⟨_, ⟨q₁, hq₁⟩⟩ := hj₁
    obtain ⟨_, ⟨q₂, hq₂⟩⟩ := hj₂
    have hq₁p : 1 ≤ q₁ := by
      rcases Nat.eq_zero_or_pos q₁ with rfl | h
      · omega
      · exact h
    have hq₂p : 1 ≤ q₂ := by
      rcases Nat.eq_zero_or_pos q₂ with rfl | h
      · omega
      · exact h
    have hd₁ : (j₁ + 1) / M = q₁ := by rw [hq₁, Nat.mul_div_cancel_left q₁ hM]
    have hd₂ : (j₂ + 1) / M = q₂ := by rw [hq₂, Nat.mul_div_cancel_left q₂ hM]
    have hqq : q₁ = q₂ := by omega
    nlinarith
  · intro t ht
    simp only [mem_range] at ht
    refine ⟨(t + 1) * M - 1, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      have hpos : 1 ≤ (t + 1) * M := by nlinarith
      have hle : (t + 1) * M ≤ m := by
        have h1 : t + 1 ≤ m / M := ht
        calc (t + 1) * M ≤ (m / M) * M := Nat.mul_le_mul_right M h1
          _ ≤ m := Nat.div_mul_le_self m M
      refine ⟨by omega, ?_⟩
      have hsub : (t + 1) * M - 1 + 1 = M * (t + 1) := by
        have : (t + 1) * M = M * (t + 1) := mul_comm _ _
        omega
      exact ⟨t + 1, hsub⟩
    · have hpos : 1 ≤ (t + 1) * M := by nlinarith
      have hsub : (t + 1) * M - 1 + 1 = (t + 1) * M := by omega
      rw [hsub, Nat.mul_div_cancel _ hM]
      omega

private lemma factorization_factorial_eq_sum {p K m : ℕ} (hp : p.Prime) (hmK : m ≤ K) :
    m.factorial.factorization p = ∑ a ∈ Icc 1 K, m / p ^ a := by
  rw [factorial_eq_prod_range]
  rw [factorization_prod_eq_sum_card (K := K) hp (range m) (fun j => j + 1)
    (fun j _ => Nat.succ_pos j)
    (fun j hj => by
      have hjm : j < m := mem_range.mp hj
      have h1 : j + 1 ≤ K := by omega
      have h2 : K < 2 ^ (K + 1) := lt_two_pow_succ K
      have h3 : 2 ^ (K + 1) ≤ p ^ (K + 1) := Nat.pow_le_pow_left hp.two_le (K + 1)
      omega)]
  apply Finset.sum_congr rfl
  intro a _
  exact card_filter_dvd_range_succ m (p ^ a) (pow_pos hp.pos a)

-- Part 1: Primorial upper bound via C6 k = (6k)! / ((3k)! (2k)! k!)

private def C6 (k : ℕ) : ℕ :=
  (6 * k).choose (3 * k) * (3 * k).choose k

private lemma C6_pos (k : ℕ) : 0 < C6 k := by
  unfold C6
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

private lemma C6_mul_fact (k : ℕ) :
    C6 k * ((3 * k).factorial * (2 * k).factorial * k.factorial) = (6 * k).factorial := by
  unfold C6
  have h1 : (6 * k).choose (3 * k) * (3 * k).factorial * (3 * k).factorial = (6 * k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 3 * k ≤ 6 * k by omega)
    have hsub : 6 * k - 3 * k = 3 * k := by omega
    rwa [hsub] at this
  have h2 : (3 * k).choose k * k.factorial * (2 * k).factorial = (3 * k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
    have hsub : 3 * k - k = 2 * k := by omega
    rwa [hsub] at this
  calc (6 * k).choose (3 * k) * (3 * k).choose k *
        ((3 * k).factorial * (2 * k).factorial * k.factorial)
      = (6 * k).choose (3 * k) * (3 * k).factorial *
        ((3 * k).choose k * k.factorial * (2 * k).factorial) := by ring
    _ = (6 * k).choose (3 * k) * (3 * k).factorial * (3 * k).factorial := by rw [h2]
    _ = (6 * k).factorial := h1

private lemma C6_le_pow (k : ℕ) : C6 k ≤ 432 ^ k := by
  induction k with
  | zero =>
    unfold C6
    simp
  | succ k ih =>
    have hstep : C6 (k + 1) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
        (2 * k + 2) * (2 * k + 1) * (k + 1)) =
        C6 k * ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) *
        (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) := by
      set F := (3 * k).factorial * (2 * k).factorial * k.factorial
      have hFpos : 0 < F :=
        Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hFpos
      have hA : (3 * (k + 1)).factorial * (2 * (k + 1)).factorial * (k + 1).factorial =
          ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1)) * F := by
        have f3 : (3 * (k + 1)).factorial = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial := by
          have : 3 * (k + 1) = 3 * k + 3 := by omega
          rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
          ring
        have f2 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
          have : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [this, Nat.factorial_succ, Nat.factorial_succ]
          ring
        have f1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
        rw [f3, f2, f1]
        dsimp [F]
        ring
      have hB : (6 * (k + 1)).factorial =
          ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) *
            (6 * k).factorial := by
        have : 6 * (k + 1) = 6 * k + 6 := by omega
        rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
          Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hC1 := C6_mul_fact (k + 1)
      have hC0 := C6_mul_fact k
      calc C6 (k + 1) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
            (2 * k + 2) * (2 * k + 1) * (k + 1)) * F
          = C6 (k + 1) * ((3 * (k + 1)).factorial * (2 * (k + 1)).factorial * (k + 1).factorial) := by
              rw [hA]; ring
        _ = (6 * (k + 1)).factorial := hC1
        _ = ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) *
            (6 * k).factorial := hB
        _ = ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) *
            (C6 k * F) := by rw [← hC0]
        _ = C6 k * ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) * F := by
              ring
    have hineq : (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) ≤
        432 * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1)) := by
      have hfac1 : (6 * k + 6) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) =
          72 * ((k + 1) * (3 * k + 2) * (2 * k + 1) * (3 * k + 1)) := by ring
      have hfac2 : 432 * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1)) =
          72 * ((k + 1) * (3 * k + 2) * (2 * k + 1) * (3 * k + 1)) * (36 * (k + 1) ^ 2) := by ring
      have hlin : (6 * k + 5) * (6 * k + 1) ≤ 36 * (k + 1) ^ 2 := by nlinarith
      calc (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)
          = ((6 * k + 6) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2)) * ((6 * k + 5) * (6 * k + 1)) := by ring
        _ = 72 * ((k + 1) * (3 * k + 2) * (2 * k + 1) * (3 * k + 1)) * ((6 * k + 5) * (6 * k + 1)) := by
              rw [hfac1]
        _ ≤ 72 * ((k + 1) * (3 * k + 2) * (2 * k + 1) * (3 * k + 1)) * (36 * (k + 1) ^ 2) :=
              Nat.mul_le_mul_left _ hlin
        _ = 432 * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1)) :=
              hfac2.symm
    have hden_pos : 0 < (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1) := by
      positivity
    have hmul : C6 (k + 1) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1)) ≤
        432 ^ (k + 1) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1)) := by
      calc C6 (k + 1) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1))
          = C6 k * ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) := hstep
        _ ≤ C6 k * (432 * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1))) :=
            Nat.mul_le_mul_left _ hineq
        _ = (C6 k * 432) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1)) := by
            ring
        _ ≤ (432 ^ k * 432) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 432 ih)
        _ = 432 ^ (k + 1) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1)) := by
            rw [pow_succ]
    exact Nat.le_of_mul_le_mul_right hmul hden_pos

private lemma prime_dvd_C6 {k p : ℕ} (hp : p.Prime) (hk : k < p) (h6k : p ≤ 6 * k) :
    p ∣ C6 k := by
  have hkpos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · omega
    · exact h
  have hfac := C6_mul_fact k
  have hneC : C6 k ≠ 0 := (C6_pos k).ne'
  have hne3 : (3 * k).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hne2 : (2 * k).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hne1 : k.factorial ≠ 0 := Nat.factorial_ne_zero _
  have hfeq : (C6 k).factorization p +
      ((3 * k).factorial.factorization p + (2 * k).factorial.factorization p +
        k.factorial.factorization p) = (6 * k).factorial.factorization p := by
    have h := congrArg (fun n => n.factorization p) hfac
    simp only [Nat.factorization_mul hneC (mul_ne_zero (mul_ne_zero hne3 hne2) hne1),
      Nat.factorization_mul (mul_ne_zero hne3 hne2) hne1,
      Nat.factorization_mul hne3 hne2, Finsupp.add_apply] at h
    omega
  rw [factorization_factorial_eq_sum hp (show 3 * k ≤ 6 * k by omega),
      factorization_factorial_eq_sum hp (show 2 * k ≤ 6 * k by omega),
      factorization_factorial_eq_sum hp (show k ≤ 6 * k by omega),
      factorization_factorial_eq_sum hp le_rfl] at hfeq
  have hsum_le : ∀ a ∈ Icc 1 (6 * k),
      3 * k / p ^ a + 2 * k / p ^ a + k / p ^ a ≤ 6 * k / p ^ a := by
    intro a _
    calc 3 * k / p ^ a + 2 * k / p ^ a + k / p ^ a
        ≤ (3 * k + 2 * k) / p ^ a + k / p ^ a :=
          Nat.add_le_add_right (add_div_le_sum_div _ _ _) _
      _ ≤ (3 * k + 2 * k + k) / p ^ a := add_div_le_sum_div _ _ _
      _ = 6 * k / p ^ a := by congr 1; omega
  have hstrict : 3 * k / p ^ 1 + 2 * k / p ^ 1 + k / p ^ 1 < 6 * k / p ^ 1 := by
    rw [pow_one]
    have hkp : k / p = 0 := Nat.div_eq_of_lt hk
    rw [hkp, add_zero]
    set q := 6 * k / p
    have hq_def : q = 6 * k / p := rfl
    have hq_lo : 1 ≤ q := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    have hq_hi : q ≤ 5 := by
      have : 6 * k < 6 * p := by omega
      have := (Nat.div_lt_iff_lt_mul hp.pos).mpr this
      omega
    have hqp_hi : 6 * k < (q + 1) * p := by
      have hmod := Nat.div_add_mod (6 * k) p
      have hlt := Nat.mod_lt (6 * k) hp.pos
      rw [← hq_def] at hmod
      nlinarith
    change 3 * k / p + 2 * k / p < q
    rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 by omega) with hq | hq | hq | hq | hq
    · rw [hq] at hqp_hi ⊢
      have h3 : 3 * k / p < 1 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      have h2 : 2 * k / p < 1 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      omega
    · rw [hq] at hqp_hi ⊢
      have h3 : 3 * k / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      have h2 : 2 * k / p < 1 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      omega
    · rw [hq] at hqp_hi ⊢
      have h3 : 3 * k / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      have h2 : 2 * k / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      omega
    · rw [hq] at hqp_hi ⊢
      have h3 : 3 * k / p < 3 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      have h2 : 2 * k / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      omega
    · rw [hq] at hqp_hi ⊢
      have h3 : 3 * k / p < 3 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      have h2 : 2 * k / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      omega
  have hlt : ∑ a ∈ Icc 1 (6 * k), (3 * k / p ^ a + 2 * k / p ^ a + k / p ^ a) <
      ∑ a ∈ Icc 1 (6 * k), 6 * k / p ^ a :=
    Finset.sum_lt_sum hsum_le ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, hstrict⟩
  have hadd : (∑ a ∈ Icc 1 (6 * k), 3 * k / p ^ a) + (∑ a ∈ Icc 1 (6 * k), 2 * k / p ^ a) +
      (∑ a ∈ Icc 1 (6 * k), k / p ^ a) =
      ∑ a ∈ Icc 1 (6 * k), (3 * k / p ^ a + 2 * k / p ^ a + k / p ^ a) := by
    simp only [Finset.sum_add_distrib]
  have hpos_v : 1 ≤ (C6 k).factorization p := by omega
  have hdvd1 := (hp.pow_dvd_iff_le_factorization hneC).mpr hpos_v
  simpa only [pow_one] using hdvd1

private def primorial (N : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 N).filter Nat.Prime, p

private lemma prod_primes_Ioc_le_C6 (k : ℕ) :
    ∏ p ∈ (Ioc k (6 * k)).filter Nat.Prime, p ≤ 432 ^ k := by
  set S := (Ioc k (6 * k)).filter Nat.Prime
  have hS_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun _ hp => (mem_filter.mp hp).2.pos)
  have hdvd : (∏ p ∈ S, p) ∣ C6 k := by
    rw [← Nat.factorization_le_iff_dvd hS_pos.ne' (C6_pos k).ne']
    intro p
    have hne : ∀ q ∈ S, q ≠ 0 := fun q hq => (mem_filter.mp hq).2.ne_zero
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
    have hterm : ∀ q ∈ S, q.factorization p = if q = p then 1 else 0 := by
      intro q hq
      rw [(mem_filter.mp hq).2.factorization, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm]
    by_cases hpS : p ∈ S
    · rw [Finset.sum_eq_single p]
      · simp only [ite_true]
        obtain ⟨hIoc, hpr⟩ := mem_filter.mp hpS
        obtain ⟨h1, h2⟩ := mem_Ioc.mp hIoc
        have hd : p ^ 1 ∣ C6 k := by simpa only [pow_one] using prime_dvd_C6 hpr h1 h2
        exact (hpr.pow_dvd_iff_le_factorization (C6_pos k).ne').mp hd
      · intro q _ hqp; simp [hqp]
      · intro h; exact absurd hpS h
    · have h0 : ∑ q ∈ S, (if q = p then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        have hqp : q ≠ p := fun h => hpS (h ▸ hq)
        simp [hqp]
      rw [h0]
      exact Nat.zero_le _
  exact (Nat.le_of_dvd (C6_pos k) hdvd).trans (C6_le_pow k)

private def isCand210 (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 ||
    (decide (2 ≤ p) && p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0)

private def sieveProd : ℕ → ℕ
  | 0 => 1
  | n + 1 => sieveProd n * if isCand210 (n + 1) then n + 1 else 1

private lemma prime_isCand210 {p : ℕ} (hp : p.Prime) : isCand210 p = true := by
  unfold isCand210
  by_cases h2 : p = 2
  · simp [h2]
  by_cases h3 : p = 3
  · simp [h3]
  by_cases h5 : p = 5
  · simp [h5]
  by_cases h7 : p = 7
  · simp [h7]
  have hge2 : 2 ≤ p := hp.two_le
  have nd2 : p % 2 ≠ 0 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hodd2 : p % 2 = 1 := by omega
  have nd3 : p % 3 ≠ 0 := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have nd5 : p % 5 ≠ 0 := fun h => h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have nd7 : p % 7 ≠ 0 := fun h => h7 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  simp [h2, h3, h5, h7, hge2, hodd2, nd3, nd5, nd7]

private lemma primorial_le_sieveProd (N : ℕ) : primorial N ≤ sieveProd N := by
  induction N with
  | zero =>
    unfold primorial sieveProd
    simp
  | succ n ih =>
    unfold primorial at ih ⊢
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : n + 1 ∉ Icc 1 n := by simp
    rw [hIcc, Finset.filter_insert]
    simp only [sieveProd]
    by_cases hp : (n + 1).Prime
    · rw [if_pos hp, Finset.prod_insert (by simp [hnot]), prime_isCand210 hp, if_pos rfl, mul_comm]
      exact Nat.mul_le_mul_right (n + 1) ih
    · rw [if_neg hp]
      have hge1 : 1 ≤ (if isCand210 (n + 1) = true then n + 1 else 1) := by
        split_ifs <;> omega
      calc ∏ p ∈ (Icc 1 n).filter Nat.Prime, p
          ≤ sieveProd n := ih
        _ = sieveProd n * 1 := (mul_one _).symm
        _ ≤ sieveProd n * (if isCand210 (n + 1) = true then n + 1 else 1) :=
            Nat.mul_le_mul_left _ hge1

private lemma sieveProd_sq_le_14_pow_small :
    ∀ n : Fin 108, sieveProd n.val ^ 2 ≤ 14 ^ n.val := by
  decide

private lemma step_14_pow (k : ℕ) (hk : 18 ≤ k) :
    (14 * 432 ^ 2) ^ k * (6 * k + 5) ^ 4 ≤ (14 ^ 6) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 14 * 432 ^ 2 * (6 * (m + 1) + 5) ^ 4 ≤ 14 ^ 6 * (6 * m + 5) ^ 4 := by
      have hc1 : 14 * 432 ^ 2 = 2612736 := by norm_num
      have hc2 : 14 ^ 6 = 7529536 := by norm_num
      have hlin : 10 * (6 * (m + 1) + 5) ≤ 11 * (6 * m + 5) := by omega
      have hpow4 : 10000 * (6 * (m + 1) + 5) ^ 4 ≤ 14641 * (6 * m + 5) ^ 4 := by
        have h2 : (10 * (6 * (m + 1) + 5)) ^ 4 ≤ (11 * (6 * m + 5)) ^ 4 :=
          Nat.pow_le_pow_left hlin 4
        have eq1 : (10 * (6 * (m + 1) + 5)) ^ 4 = 10000 * (6 * (m + 1) + 5) ^ 4 := by ring
        have eq2 : (11 * (6 * m + 5)) ^ 4 = 14641 * (6 * m + 5) ^ 4 := by ring
        omega
      rw [hc1, hc2]
      have hmul1 : 2612736 * (10000 * (6 * (m + 1) + 5) ^ 4) ≤ 2612736 * (14641 * (6 * m + 5) ^ 4) :=
        Nat.mul_le_mul_left 2612736 hpow4
      have hconst : 2612736 * 14641 ≤ 10000 * 7529536 := by norm_num
      have hmul2 : 2612736 * (14641 * (6 * m + 5) ^ 4) ≤ 10000 * (7529536 * (6 * m + 5) ^ 4) := by
        calc 2612736 * (14641 * (6 * m + 5) ^ 4)
            = (2612736 * 14641) * (6 * m + 5) ^ 4 := by ring
          _ ≤ (10000 * 7529536) * (6 * m + 5) ^ 4 := Nat.mul_le_mul_right _ hconst
          _ = 10000 * (7529536 * (6 * m + 5) ^ 4) := by ring
      have hmul3 : 10000 * (2612736 * (6 * (m + 1) + 5) ^ 4) ≤
          10000 * (7529536 * (6 * m + 5) ^ 4) := by
        calc 10000 * (2612736 * (6 * (m + 1) + 5) ^ 4)
            = 2612736 * (10000 * (6 * (m + 1) + 5) ^ 4) := by ring
          _ ≤ 10000 * (7529536 * (6 * m + 5) ^ 4) := hmul1.trans hmul2
      exact Nat.le_of_mul_le_mul_left hmul3 (by norm_num)
    calc (14 * 432 ^ 2) ^ (m + 1) * (6 * (m + 1) + 5) ^ 4
        = (14 * 432 ^ 2) ^ m * ((14 * 432 ^ 2) * (6 * (m + 1) + 5) ^ 4) := by
          rw [pow_succ]; ring
      _ ≤ (14 * 432 ^ 2) ^ m * (14 ^ 6 * (6 * m + 5) ^ 4) := Nat.mul_le_mul_left _ h1
      _ = ((14 * 432 ^ 2) ^ m * (6 * m + 5) ^ 4) * 14 ^ 6 := by ring
      _ ≤ (14 ^ 6) ^ m * 14 ^ 6 := Nat.mul_le_mul_right _ ih
      _ = (14 ^ 6) ^ (m + 1) := (pow_succ (14 ^ 6) m).symm

private lemma prod_primes_tail_le (k N : ℕ) (hk : 1 ≤ k) (hN : N ≤ 6 * k + 5) :
    ∏ p ∈ (Ioc (6 * k) N).filter Nat.Prime, p ≤ (6 * k + 5) ^ 2 := by
  have hsub : (Ioc (6 * k) N).filter Nat.Prime ⊆ {6 * k + 1, 6 * k + 5} := by
    intro p hp
    obtain ⟨hIoc, hpr⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hIoc
    have hgt2 : p ≠ 2 := by omega
    have hgt3 : p ≠ 3 := by omega
    have hnd2 : p % 2 ≠ 0 := fun h => hgt2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have hnd3 : p % 3 ≠ 0 := fun h => hgt3
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp (Nat.dvd_of_mod_eq_zero h)).symm
    simp only [mem_insert, mem_singleton]
    omega
  have hpos : ∀ p ∈ ({6 * k + 1, 6 * k + 5} : Finset ℕ), 1 ≤ p := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    omega
  have hle1 : ∏ p ∈ (Ioc (6 * k) N).filter Nat.Prime, p ≤
      ∏ p ∈ ({6 * k + 1, 6 * k + 5} : Finset ℕ), p :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub (fun x hx _ => hpos x hx)
  have hne : 6 * k + 1 ≠ 6 * k + 5 := by omega
  rw [Finset.prod_pair hne] at hle1
  nlinarith

private lemma primorial_sq_le_14_pow (N : ℕ) : primorial N ^ 2 ≤ 14 ^ N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hsmall : N < 108
    · have h1 := primorial_le_sieveProd N
      have h2 := sieveProd_sq_le_14_pow_small ⟨N, hsmall⟩
      exact (Nat.pow_le_pow_left h1 2).trans h2
    · set k := N / 6
      have hk18 : 18 ≤ k := by omega
      have hkl : k < N := by omega
      have h6k_le : 6 * k ≤ N := by omega
      have hN_le : N ≤ 6 * k + 5 := by omega
      have hsplit1 : (Icc 1 N).filter Nat.Prime =
          (Icc 1 (6 * k)).filter Nat.Prime ∪ (Ioc (6 * k) N).filter Nat.Prime := by
        ext p; simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
        by_cases hp : p.Prime <;> simp only [hp, and_true, and_false, or_false] <;> omega
      have hdisj1 : Disjoint ((Icc 1 (6 * k)).filter Nat.Prime) ((Ioc (6 * k) N).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have := (mem_Icc.mp (mem_filter.mp hp1).1).2
        have := (mem_Ioc.mp (mem_filter.mp hp2).1).1
        omega
      have hsplit2 : (Icc 1 (6 * k)).filter Nat.Prime =
          (Icc 1 k).filter Nat.Prime ∪ (Ioc k (6 * k)).filter Nat.Prime := by
        ext p; simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
        by_cases hp : p.Prime <;> simp only [hp, and_true, and_false, or_false] <;> omega
      have hdisj2 : Disjoint ((Icc 1 k).filter Nat.Prime) ((Ioc k (6 * k)).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have := (mem_Icc.mp (mem_filter.mp hp1).1).2
        have := (mem_Ioc.mp (mem_filter.mp hp2).1).1
        omega
      have hprim : primorial N = primorial k *
          (∏ p ∈ (Ioc k (6 * k)).filter Nat.Prime, p) *
          (∏ p ∈ (Ioc (6 * k) N).filter Nat.Prime, p) := by
        unfold primorial
        rw [hsplit1, Finset.prod_union hdisj1, hsplit2, Finset.prod_union hdisj2]
      have hb1 : primorial k ^ 2 ≤ 14 ^ k := ih k hkl
      have hb2 : (∏ p ∈ (Ioc k (6 * k)).filter Nat.Prime, p) ≤ 432 ^ k := prod_primes_Ioc_le_C6 k
      have hb3 : (∏ p ∈ (Ioc (6 * k) N).filter Nat.Prime, p) ≤ (6 * k + 5) ^ 2 :=
        prod_primes_tail_le k N (by omega) hN_le
      have hsq : primorial N ^ 2 ≤ (14 * 432 ^ 2) ^ k * (6 * k + 5) ^ 4 := by
        calc primorial N ^ 2
            = primorial k ^ 2 *
              (∏ p ∈ (Ioc k (6 * k)).filter Nat.Prime, p) ^ 2 *
              (∏ p ∈ (Ioc (6 * k) N).filter Nat.Prime, p) ^ 2 := by rw [hprim]; ring
          _ ≤ 14 ^ k * (432 ^ k) ^ 2 * ((6 * k + 5) ^ 2) ^ 2 := by
              gcongr
          _ = (14 * 432 ^ 2) ^ k * (6 * k + 5) ^ 4 := by
              have h432 : (432 ^ k) ^ 2 = (432 ^ 2) ^ k := by
                rw [← pow_mul, mul_comm k 2, pow_mul]
              rw [h432, mul_pow]
              ring
      calc primorial N ^ 2
          ≤ (14 * 432 ^ 2) ^ k * (6 * k + 5) ^ 4 := hsq
        _ ≤ (14 ^ 6) ^ k := step_14_pow k hk18
        _ = 14 ^ (6 * k) := (pow_mul 14 6 k).symm
        _ ≤ 14 ^ N := Nat.pow_le_pow_right (by norm_num) h6k_le

-- Part 2: Exact prime-power counts for A r and B r

private def A (r : ℕ) : ℕ := ∏ j ∈ range r, (4 * j + 3)
private def B (r : ℕ) : ℕ := ∏ j ∈ range r, (2 * j + 1)

private lemma A_pos (r : ℕ) : 0 < A r :=
  Finset.prod_pos (fun _ _ => by omega)

private lemma B_pos (r : ℕ) : 0 < B r :=
  Finset.prod_pos (fun _ _ => by omega)

private lemma A_odd (r : ℕ) : A r % 2 = 1 := by
  induction r with
  | zero => simp [A]
  | succ k ih =>
    rw [A, Finset.prod_range_succ]
    change (A k * (4 * k + 3)) % 2 = 1
    rw [Nat.mul_mod, ih]
    omega

private lemma B_odd (r : ℕ) : B r % 2 = 1 := by
  induction r with
  | zero => simp [B]
  | succ k ih =>
    rw [B, Finset.prod_range_succ]
    change (B k * (2 * k + 1)) % 2 = 1
    rw [Nat.mul_mod, ih]
    omega

private lemma two_pow_mul_B_lt_A {r : ℕ} (hr : 1 ≤ r) : 2 ^ r * B r < A r := by
  induction r, hr using Nat.le_induction with
  | base =>
    simp [A, B]
  | succ k hk ih =>
    rw [pow_succ, B, Finset.prod_range_succ, A, Finset.prod_range_succ]
    change 2 ^ k * 2 * (B k * (2 * k + 1)) < A k * (4 * k + 3)
    have h1 : 2 * (2 * k + 1) < 4 * k + 3 := by omega
    have hB : 0 < B k := B_pos k
    have h2k : 0 < 2 ^ k := pow_pos (by norm_num) k
    nlinarith

private lemma A_sq_le (r : ℕ) : A r ^ 2 ≤ 4 ^ r * (4 * r + 1) * B r ^ 2 := by
  induction r with
  | zero => simp [A, B]
  | succ k ih =>
    rw [A, Finset.prod_range_succ, B, Finset.prod_range_succ]
    change (A k * (4 * k + 3)) ^ 2 ≤ 4 ^ (k + 1) * (4 * (k + 1) + 1) * (B k * (2 * k + 1)) ^ 2
    have hpoly : (4 * k + 1) * (4 * k + 3) ^ 2 ≤ 4 * (4 * (k + 1) + 1) * (2 * k + 1) ^ 2 := by
      nlinarith
    calc (A k * (4 * k + 3)) ^ 2
        = A k ^ 2 * (4 * k + 3) ^ 2 := by ring
      _ ≤ (4 ^ k * (4 * k + 1) * B k ^ 2) * (4 * k + 3) ^ 2 := Nat.mul_le_mul_right _ ih
      _ = (4 ^ k * B k ^ 2) * ((4 * k + 1) * (4 * k + 3) ^ 2) := by ring
      _ ≤ (4 ^ k * B k ^ 2) * (4 * (4 * (k + 1) + 1) * (2 * k + 1) ^ 2) :=
          Nat.mul_le_mul_left _ hpoly
      _ = 4 ^ (k + 1) * (4 * (k + 1) + 1) * (B k * (2 * k + 1)) ^ 2 := by
          rw [pow_succ]; ring

private lemma card_B_dvd (r M : ℕ) (hM : M % 2 = 1) :
    ((range r).filter (fun j => M ∣ 2 * j + 1)).card = (2 * r + M) / (2 * M) := by
  have hMpos : 0 < M := by omega
  rw [← Finset.card_range ((2 * r + M) / (2 * M))]
  refine Finset.card_bij (fun j _ => ((2 * j + 1) / M) / 2) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    obtain ⟨hjr, ⟨q, hq⟩⟩ := hj
    have hq_odd : q % 2 = 1 := by
      have h1 := congrArg (· % 2) hq
      rw [Nat.mul_mod, hM] at h1
      omega
    have hd : (2 * j + 1) / M = q := by rw [hq, Nat.mul_div_cancel_left q hMpos]
    rw [hd]
    have hlt : q * M < 2 * r := by nlinarith
    have hq2 : (q / 2 + 1) * (2 * M) = (q + 1) * M := by
      have : 2 * (q / 2) + 1 = q := by omega
      nlinarith
    have hle : (q / 2 + 1) * (2 * M) ≤ 2 * r + M := by nlinarith
    have := (Nat.le_div_iff_mul_le (show 0 < 2 * M by omega)).mpr hle
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [mem_filter, mem_range] at hj₁ hj₂
    obtain ⟨_, ⟨q₁, hq₁⟩⟩ := hj₁
    obtain ⟨_, ⟨q₂, hq₂⟩⟩ := hj₂
    have hq₁_odd : q₁ % 2 = 1 := by
      have h1 := congrArg (· % 2) hq₁; rw [Nat.mul_mod, hM] at h1; omega
    have hq₂_odd : q₂ % 2 = 1 := by
      have h1 := congrArg (· % 2) hq₂; rw [Nat.mul_mod, hM] at h1; omega
    have hd₁ : (2 * j₁ + 1) / M = q₁ := by rw [hq₁, Nat.mul_div_cancel_left q₁ hMpos]
    have hd₂ : (2 * j₂ + 1) / M = q₂ := by rw [hq₂, Nat.mul_div_cancel_left q₂ hMpos]
    rw [hd₁, hd₂] at heq
    have hqq : q₁ = q₂ := by omega
    nlinarith
  · intro t ht
    simp only [mem_range] at ht
    refine ⟨t * M + M / 2, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      have hval : 2 * (t * M + M / 2) + 1 = M * (2 * t + 1) := by
        have : 2 * (M / 2) + 1 = M := by omega
        nlinarith
      have hbound : (t + 1) * (2 * M) ≤ 2 * r + M := by
        have h1 : t + 1 ≤ (2 * r + M) / (2 * M) := ht
        calc (t + 1) * (2 * M) ≤ ((2 * r + M) / (2 * M)) * (2 * M) :=
              Nat.mul_le_mul_right _ h1
          _ ≤ 2 * r + M := Nat.div_mul_le_self _ _
      have hlt : 2 * (t * M + M / 2) + 1 < 2 * r := by
        have hle : M * (2 * t + 1) ≤ 2 * r := by nlinarith
        have hodd : (M * (2 * t + 1)) % 2 = 1 := by rw [Nat.mul_mod, hM]; omega
        omega
      exact ⟨by omega, ⟨2 * t + 1, hval⟩⟩
    · have hval : 2 * (t * M + M / 2) + 1 = M * (2 * t + 1) := by
        have : 2 * (M / 2) + 1 = M := by omega
        nlinarith
      rw [hval, Nat.mul_div_cancel_left _ hMpos]
      omega

private lemma card_A_dvd_mod3 (r M : ℕ) (hM : M % 4 = 3) :
    ((range r).filter (fun j => M ∣ 4 * j + 3)).card = (4 * r + 3 * M) / (4 * M) := by
  have hMpos : 0 < M := by omega
  rw [← Finset.card_range ((4 * r + 3 * M) / (4 * M))]
  refine Finset.card_bij (fun j _ => ((4 * j + 3) / M) / 4) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    obtain ⟨hjr, ⟨q, hq⟩⟩ := hj
    have hq1 : q % 4 = 1 := by
      have h1 := congrArg (· % 4) hq
      rw [Nat.mul_mod, hM] at h1
      omega
    have hd : (4 * j + 3) / M = q := by rw [hq, Nat.mul_div_cancel_left q hMpos]
    rw [hd]
    have hlt : q * M < 4 * r := by nlinarith
    have hle : (q / 4 + 1) * (4 * M) ≤ 4 * r + 3 * M := by
      have : 4 * (q / 4) + 1 = q := by omega
      nlinarith
    have := (Nat.le_div_iff_mul_le (show 0 < 4 * M by omega)).mpr hle
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [mem_filter, mem_range] at hj₁ hj₂
    obtain ⟨_, ⟨q₁, hq₁⟩⟩ := hj₁
    obtain ⟨_, ⟨q₂, hq₂⟩⟩ := hj₂
    have hq₁1 : q₁ % 4 = 1 := by
      have h1 := congrArg (· % 4) hq₁; rw [Nat.mul_mod, hM] at h1; omega
    have hq₂1 : q₂ % 4 = 1 := by
      have h1 := congrArg (· % 4) hq₂; rw [Nat.mul_mod, hM] at h1; omega
    have hd₁ : (4 * j₁ + 3) / M = q₁ := by rw [hq₁, Nat.mul_div_cancel_left q₁ hMpos]
    have hd₂ : (4 * j₂ + 3) / M = q₂ := by rw [hq₂, Nat.mul_div_cancel_left q₂ hMpos]
    rw [hd₁, hd₂] at heq
    have hqq : q₁ = q₂ := by omega
    nlinarith
  · intro t ht
    simp only [mem_range] at ht
    refine ⟨t * M + (M - 3) / 4, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      have hval : 4 * (t * M + (M - 3) / 4) + 3 = M * (4 * t + 1) := by
        have : 4 * ((M - 3) / 4) + 3 = M := by omega
        nlinarith
      have hbound : (t + 1) * (4 * M) ≤ 4 * r + 3 * M := by
        have h1 : t + 1 ≤ (4 * r + 3 * M) / (4 * M) := ht
        calc (t + 1) * (4 * M) ≤ ((4 * r + 3 * M) / (4 * M)) * (4 * M) :=
              Nat.mul_le_mul_right _ h1
          _ ≤ 4 * r + 3 * M := Nat.div_mul_le_self _ _
      have hlt : 4 * (t * M + (M - 3) / 4) + 3 < 4 * r := by
        have hle : M * (4 * t + 1) ≤ 4 * r := by nlinarith
        have hmod : (M * (4 * t + 1)) % 4 = 3 := by rw [Nat.mul_mod, hM]; omega
        omega
      exact ⟨by omega, ⟨4 * t + 1, hval⟩⟩
    · have hval : 4 * (t * M + (M - 3) / 4) + 3 = M * (4 * t + 1) := by
        have : 4 * ((M - 3) / 4) + 3 = M := by omega
        nlinarith
      rw [hval, Nat.mul_div_cancel_left _ hMpos]
      omega

private lemma card_A_dvd_mod1 (r M : ℕ) (hM : M % 4 = 1) :
    ((range r).filter (fun j => M ∣ 4 * j + 3)).card = (4 * r + M) / (4 * M) := by
  have hMpos : 0 < M := by omega
  rw [← Finset.card_range ((4 * r + M) / (4 * M))]
  refine Finset.card_bij (fun j _ => ((4 * j + 3) / M) / 4) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    obtain ⟨hjr, ⟨q, hq⟩⟩ := hj
    have hq3 : q % 4 = 3 := by
      have h1 := congrArg (· % 4) hq
      rw [Nat.mul_mod, hM] at h1
      omega
    have hd : (4 * j + 3) / M = q := by rw [hq, Nat.mul_div_cancel_left q hMpos]
    rw [hd]
    have hlt : q * M < 4 * r := by nlinarith
    have hle : (q / 4 + 1) * (4 * M) ≤ 4 * r + M := by
      have : 4 * (q / 4) + 3 = q := by omega
      nlinarith
    have := (Nat.le_div_iff_mul_le (show 0 < 4 * M by omega)).mpr hle
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [mem_filter, mem_range] at hj₁ hj₂
    obtain ⟨_, ⟨q₁, hq₁⟩⟩ := hj₁
    obtain ⟨_, ⟨q₂, hq₂⟩⟩ := hj₂
    have hq₁3 : q₁ % 4 = 3 := by
      have h1 := congrArg (· % 4) hq₁; rw [Nat.mul_mod, hM] at h1; omega
    have hq₂3 : q₂ % 4 = 3 := by
      have h1 := congrArg (· % 4) hq₂; rw [Nat.mul_mod, hM] at h1; omega
    have hd₁ : (4 * j₁ + 3) / M = q₁ := by rw [hq₁, Nat.mul_div_cancel_left q₁ hMpos]
    have hd₂ : (4 * j₂ + 3) / M = q₂ := by rw [hq₂, Nat.mul_div_cancel_left q₂ hMpos]
    rw [hd₁, hd₂] at heq
    have hqq : q₁ = q₂ := by omega
    nlinarith
  · intro t ht
    simp only [mem_range] at ht
    refine ⟨t * M + (3 * M - 3) / 4, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      have hval : 4 * (t * M + (3 * M - 3) / 4) + 3 = M * (4 * t + 3) := by
        have : 4 * ((3 * M - 3) / 4) + 3 = 3 * M := by omega
        nlinarith
      have hbound : (t + 1) * (4 * M) ≤ 4 * r + M := by
        have h1 : t + 1 ≤ (4 * r + M) / (4 * M) := ht
        calc (t + 1) * (4 * M) ≤ ((4 * r + M) / (4 * M)) * (4 * M) :=
              Nat.mul_le_mul_right _ h1
          _ ≤ 4 * r + M := Nat.div_mul_le_self _ _
      have hlt : 4 * (t * M + (3 * M - 3) / 4) + 3 < 4 * r := by
        have hle : M * (4 * t + 3) ≤ 4 * r := by nlinarith
        have hmod : (M * (4 * t + 3)) % 4 = 3 := by rw [Nat.mul_mod, hM]; omega
        omega
      exact ⟨by omega, ⟨4 * t + 3, hval⟩⟩
    · have hval : 4 * (t * M + (3 * M - 3) / 4) + 3 = M * (4 * t + 3) := by
        have : 4 * ((3 * M - 3) / 4) + 3 = 3 * M := by omega
        nlinarith
      rw [hval, Nat.mul_div_cancel_left _ hMpos]
      omega

private def cA (r M : ℕ) : ℕ :=
  if M % 4 = 3 then (4 * r + 3 * M) / (4 * M) else (4 * r + M) / (4 * M)

private def cB (r M : ℕ) : ℕ :=
  (2 * r + M) / (2 * M)

private lemma cB_eq_div4 (r M : ℕ) : cB r M = (4 * r + 2 * M) / (4 * M) := by
  unfold cB
  have h1 : 4 * r + 2 * M = 2 * (2 * r + M) := by ring
  have h2 : 4 * M = 2 * (2 * M) := by ring
  rw [h1, h2, Nat.mul_div_mul_left _ _ (by norm_num)]

private lemma odd_pow_mod4 {p : ℕ} (hp : p % 2 = 1) (a : ℕ) :
    p ^ a % 4 = 1 ∨ p ^ a % 4 = 3 := by
  have hodd : p ^ a % 2 = 1 := by
    induction a with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp]
  omega

private lemma factorization_A_eq (r p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (A r).factorization p = ∑ a ∈ Icc 1 (4 * r), cA r (p ^ a) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  rw [A, factorization_prod_eq_sum_card (K := 4 * r) hp (range r) (fun j => 4 * j + 3)
    (fun _ _ => by omega)
    (fun j hj => by
      have hjr : j < r := mem_range.mp hj
      have h1 : 4 * j + 3 ≤ 4 * r := by omega
      have h2 : 4 * r < 2 ^ (4 * r + 1) := lt_two_pow_succ (4 * r)
      have h3 : 2 ^ (4 * r + 1) ≤ p ^ (4 * r + 1) := Nat.pow_le_pow_left hp.two_le _
      omega)]
  apply Finset.sum_congr rfl
  intro a _
  rcases odd_pow_mod4 hp_odd a with h1 | h3
  · unfold cA
    rw [if_neg (by omega), card_A_dvd_mod1 r (p ^ a) h1]
  · unfold cA
    rw [if_pos h3, card_A_dvd_mod3 r (p ^ a) h3]

private lemma factorization_B_eq (r p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (B r).factorization p = ∑ a ∈ Icc 1 (4 * r), cB r (p ^ a) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  rw [B, factorization_prod_eq_sum_card (K := 4 * r) hp (range r) (fun j => 2 * j + 1)
    (fun _ _ => by omega)
    (fun j hj => by
      have hjr : j < r := mem_range.mp hj
      have h1 : 2 * j + 1 ≤ 4 * r := by omega
      have h2 : 4 * r < 2 ^ (4 * r + 1) := lt_two_pow_succ (4 * r)
      have h3 : 2 ^ (4 * r + 1) ≤ p ^ (4 * r + 1) := Nat.pow_le_pow_left hp.two_le _
      omega)]
  apply Finset.sum_congr rfl
  intro a _
  have hodd : p ^ a % 2 = 1 := by
    rcases odd_pow_mod4 hp_odd a with h | h <;> omega
  exact card_B_dvd r (p ^ a) hodd

private lemma cA_cB_bounds (r M : ℕ) (hM : 0 < M) :
    cA r M ≤ cB r M + 1 ∧ cB r M ≤ cA r M + 1 := by
  rw [cB_eq_div4]
  unfold cA
  have h4M : 0 < 4 * M := by omega
  split_ifs
  · constructor
    · calc (4 * r + 3 * M) / (4 * M)
          ≤ (4 * r + 2 * M + 4 * M) / (4 * M) := Nat.div_le_div_right (by omega)
        _ = (4 * r + 2 * M) / (4 * M) + 1 := Nat.add_div_right _ h4M
    · exact (Nat.div_le_div_right (by omega)).trans (Nat.le_succ _)
  · constructor
    · exact (Nat.div_le_div_right (by omega)).trans (Nat.le_succ _)
    · calc (4 * r + 2 * M) / (4 * M)
          ≤ (4 * r + M + 4 * M) / (4 * M) := Nat.div_le_div_right (by omega)
        _ = (4 * r + M) / (4 * M) + 1 := Nat.add_div_right _ h4M

private lemma cA_le_cB_of_mod1 (r M : ℕ) (hM : M % 4 = 1) : cA r M ≤ cB r M := by
  rw [cB_eq_div4]
  unfold cA
  rw [if_neg (by omega)]
  exact Nat.div_le_div_right (by omega)

private lemma cB_le_cA_of_mod3 (r M : ℕ) (hM : M % 4 = 3) : cB r M ≤ cA r M := by
  rw [cB_eq_div4]
  unfold cA
  rw [if_pos hM]
  exact Nat.div_le_div_right (by omega)

private lemma cA_eq_zero_of_gt (r M : ℕ) (h : 4 * r < M) : cA r M = 0 := by
  unfold cA
  split_ifs <;> exact Nat.div_eq_of_lt (by omega)

private lemma cB_eq_zero_of_gt (r M : ℕ) (h : 4 * r < M) : cB r M = 0 := by
  rw [cB_eq_div4]
  exact Nat.div_eq_of_lt (by omega)

private lemma factorization_diff_le_log {r p : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hp2 : p ≠ 2) :
    (B r).factorization p - (A r).factorization p ≤ Nat.log p (4 * r) ∧
    (A r).factorization p - (B r).factorization p ≤ Nat.log p (4 * r) := by
  rw [factorization_A_eq r p hp hp2, factorization_B_eq r p hp hp2]
  set L := Nat.log p (4 * r)
  have hL_le : L ≤ 4 * r := by
    have h1 : p ^ L ≤ 4 * r := Nat.pow_log_le_self p (by omega)
    have h2 : L < 2 ^ (L + 1) := lt_two_pow_succ L
    have h3 : L ≤ p ^ L := by
      have : L < 2 ^ L := Nat.lt_two_pow_self
      have : 2 ^ L ≤ p ^ L := Nat.pow_le_pow_left hp.two_le L
      omega
    omega
  have hgt_zero : ∀ a ∈ Icc 1 (4 * r), L < a → cA r (p ^ a) = 0 ∧ cB r (p ^ a) = 0 := by
    intro a _ ha
    have hlt : 4 * r < p ^ a := by
      have h1 : 4 * r < p ^ (L + 1) := Nat.lt_pow_succ_log_self hp.one_lt (4 * r)
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right hp.pos ha)
    exact ⟨cA_eq_zero_of_gt r (p ^ a) hlt, cB_eq_zero_of_gt r (p ^ a) hlt⟩
  have hA_trunc : ∑ a ∈ Icc 1 (4 * r), cA r (p ^ a) = ∑ a ∈ Icc 1 L, cA r (p ^ a) := by
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right hL_le)
    intro a ha hnot
    have h1 : 1 ≤ a := (mem_Icc.mp ha).1
    have h2 : L < a := by
      by_contra hle
      exact hnot (mem_Icc.mpr ⟨h1, by omega⟩)
    exact (hgt_zero a ha h2).1
  have hB_trunc : ∑ a ∈ Icc 1 (4 * r), cB r (p ^ a) = ∑ a ∈ Icc 1 L, cB r (p ^ a) := by
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right hL_le)
    intro a ha hnot
    have h1 : 1 ≤ a := (mem_Icc.mp ha).1
    have h2 : L < a := by
      by_contra hle
      exact hnot (mem_Icc.mpr ⟨h1, by omega⟩)
    exact (hgt_zero a ha h2).2
  rw [hA_trunc, hB_trunc]
  have hcard : (Icc 1 L).card = L := by rw [Nat.card_Icc]; omega
  constructor
  · have hle : ∑ a ∈ Icc 1 L, cB r (p ^ a) ≤ ∑ a ∈ Icc 1 L, (cA r (p ^ a) + 1) :=
      Finset.sum_le_sum (fun a _ => (cA_cB_bounds r (p ^ a) (pow_pos hp.pos a)).2)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcard] at hle
    omega
  · have hle : ∑ a ∈ Icc 1 L, cA r (p ^ a) ≤ ∑ a ∈ Icc 1 L, (cB r (p ^ a) + 1) :=
      Finset.sum_le_sum (fun a _ => (cA_cB_bounds r (p ^ a) (pow_pos hp.pos a)).1)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcard] at hle
    omega

private lemma factorization_A_eq_cA1 {r p : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hp2 : p ≠ 2)
    (hsq : 4 * r < p ^ 2) : (A r).factorization p = cA r p := by
  rw [factorization_A_eq r p hp hp2]
  rw [Finset.sum_eq_single 1]
  · rw [pow_one]
  · intro a ha ha1
    have h2 : 2 ≤ a := by
      have := (mem_Icc.mp ha).1; omega
    have hlt : 4 * r < p ^ a := lt_of_lt_of_le hsq (Nat.pow_le_pow_right hp.pos h2)
    exact cA_eq_zero_of_gt r (p ^ a) hlt
  · intro hnot
    exfalso
    exact hnot (mem_Icc.mpr ⟨le_rfl, by omega⟩)

private lemma factorization_B_eq_cB1 {r p : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hp2 : p ≠ 2)
    (hsq : 4 * r < p ^ 2) : (B r).factorization p = cB r p := by
  rw [factorization_B_eq r p hp hp2]
  rw [Finset.sum_eq_single 1]
  · rw [pow_one]
  · intro a ha ha1
    have h2 : 2 ≤ a := by
      have := (mem_Icc.mp ha).1; omega
    have hlt : 4 * r < p ^ a := lt_of_lt_of_le hsq (Nat.pow_le_pow_right hp.pos h2)
    exact cB_eq_zero_of_gt r (p ^ a) hlt
  · intro hnot
    exfalso
    exact hnot (mem_Icc.mpr ⟨le_rfl, by omega⟩)

-- Part 3: Upper bound on P3 (4 * r)

private def P3 (N : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 3), p

private def P1 (N : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1), p

private def P3step (r : ℕ) : ℕ :=
  ∏ p ∈ (Ioc (2 * r) (4 * r)).filter (fun p => p.Prime ∧ p % 4 = 3), p

private lemma P3_pos (N : ℕ) : 0 < P3 N :=
  Finset.prod_pos (fun _ hp => (mem_filter.mp hp).2.1.pos)

private lemma P1_pos (N : ℕ) : 0 < P1 N :=
  Finset.prod_pos (fun _ hp => (mem_filter.mp hp).2.1.pos)

private lemma P3step_pos (r : ℕ) : 0 < P3step r :=
  Finset.prod_pos (fun _ hp => (mem_filter.mp hp).2.1.pos)

private lemma factorization_prod_primes (S : Finset ℕ) (hpr : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := by
  have hne : ∀ q ∈ S, q ≠ 0 := fun q hq => (hpr q hq).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ S, q.factorization p = if q = p then 1 else 0 := by
    intro q hq
    rw [(hpr q hq).factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm]
  by_cases hpS : p ∈ S
  · rw [if_pos hpS, Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp]
    · intro h; exact absurd hpS h
  · rw [if_neg hpS]
    apply Finset.sum_eq_zero
    intro q hq
    have hqp : q ≠ p := fun h => hpS (h ▸ hq)
    simp [hqp]

private lemma factorization_prod_prime_pows (S : Finset ℕ) (hpr : ∀ q ∈ S, q.Prime)
    (e : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ S, q ^ e q).factorization p = if p ∈ S then e p else 0 := by
  have hne : ∀ q ∈ S, q ^ e q ≠ 0 := fun q hq => pow_ne_zero _ (hpr q hq).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ S, (q ^ e q).factorization p = if q = p then e q else 0 := by
    intro q hq
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      (hpr q hq).factorization, Finsupp.single_apply]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hpS : p ∈ S
  · rw [if_pos hpS, Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp]
    · intro h; exact absurd hpS h
  · rw [if_neg hpS]
    apply Finset.sum_eq_zero
    intro q hq
    have hqp : q ≠ p := fun h => hpS (h ▸ hq)
    simp [hqp]

private lemma card_odd_primes_le (M : ℕ) :
    ((Icc 1 M).filter (fun p => p.Prime ∧ p ≠ 2)).card ≤ M / 2 := by
  have hsub : (Icc 1 M).filter (fun p => p.Prime ∧ p ≠ 2) ⊆
      (range (M / 2)).image (fun t => 2 * t + 3) := by
    intro p hp
    obtain ⟨hIcc, hpr, hp2⟩ := mem_filter.mp hp
    have hodd : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    have hge3 : 3 ≤ p := by have := hpr.two_le; omega
    have hleM : p ≤ M := (mem_Icc.mp hIcc).2
    rw [Finset.mem_image]
    refine ⟨(p - 3) / 2, ?_, by omega⟩
    rw [mem_range]
    omega
  calc ((Icc 1 M).filter (fun p => p.Prime ∧ p ≠ 2)).card
      ≤ ((range (M / 2)).image (fun t => 2 * t + 3)).card := Finset.card_le_card hsub
    _ ≤ (range (M / 2)).card := Finset.card_image_le
    _ = M / 2 := Finset.card_range _

private lemma P3_mul_P1_le_primorial (N : ℕ) : P3 N * P1 N ≤ primorial N := by
  unfold P3 P1 primorial
  have hdisj : Disjoint ((Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 3))
      ((Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have := (mem_filter.mp hp1).2.2
    have := (mem_filter.mp hp2).2.2
    omega
  rw [← Finset.prod_union hdisj]
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    rw [mem_union] at hp
    rcases hp with h | h <;> exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  · intro p hp _
    exact (mem_filter.mp hp).2.pos

private lemma sqrt_lt_iff_sq (m k : ℕ) : m.sqrt < k ↔ m < k ^ 2 := by
  rw [pow_two]
  constructor
  · intro h
    have h1 : m < (m.sqrt + 1) * (m.sqrt + 1) := Nat.lt_succ_sqrt m
    have h2 : m.sqrt + 1 ≤ k := h
    have h3 : (m.sqrt + 1) * (m.sqrt + 1) ≤ k * k := Nat.mul_le_mul h2 h2
    omega
  · intro h
    by_contra hle
    have hk : k ≤ m.sqrt := by omega
    have h1 : k * k ≤ m.sqrt * m.sqrt := Nat.mul_le_mul hk hk
    have h2 : m.sqrt * m.sqrt ≤ m := Nat.sqrt_le m
    omega

private lemma P3_sq_le (r : ℕ) (hr : 1 ≤ r) :
    P3 (4 * r) ^ 2 ≤ 784 ^ r * (4 * r + 1) * (4 * r) ^ (2 * ((4 * r).sqrt / 2)) := by
  set S_sq := (Icc 1 (4 * r).sqrt).filter (fun p => p.Prime ∧ p ≠ 2)
  set E_ex := ∏ p ∈ S_sq, p ^ ((B r).factorization p - (A r).factorization p)
  have hE_pos : 0 < E_ex :=
    Finset.prod_pos (fun p hp => pow_pos (mem_filter.mp hp).2.1.pos _)
  have hE_le : E_ex ≤ (4 * r) ^ ((4 * r).sqrt / 2) := by
    have hterm : ∀ p ∈ S_sq, p ^ ((B r).factorization p - (A r).factorization p) ≤ 4 * r := by
      intro p hp
      obtain ⟨_, hpr, hp2⟩ := mem_filter.mp hp
      have hlog := (factorization_diff_le_log hr hpr hp2).1
      calc p ^ ((B r).factorization p - (A r).factorization p)
          ≤ p ^ Nat.log p (4 * r) := Nat.pow_le_pow_right hpr.pos hlog
        _ ≤ 4 * r := Nat.pow_log_le_self p (by omega)
    calc E_ex ≤ ∏ _p ∈ S_sq, (4 * r) := Finset.prod_le_prod' hterm
      _ = (4 * r) ^ S_sq.card := by rw [Finset.prod_const]
      _ ≤ (4 * r) ^ ((4 * r).sqrt / 2) := Nat.pow_le_pow_right (by omega) (card_odd_primes_le _)
  have hdvd : P3step r * B r ∣ A r * P1 (2 * r) * E_ex := by
    rw [← Nat.factorization_le_iff_dvd
      (mul_ne_zero (P3step_pos r).ne' (B_pos r).ne')
      (mul_ne_zero (mul_ne_zero (A_pos r).ne' (P1_pos (2 * r)).ne') hE_pos.ne')]
    intro p
    rw [Nat.factorization_mul (P3step_pos r).ne' (B_pos r).ne',
      Nat.factorization_mul (mul_ne_zero (A_pos r).ne' (P1_pos (2 * r)).ne') hE_pos.ne',
      Nat.factorization_mul (A_pos r).ne' (P1_pos (2 * r)).ne',
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst hp2
        have h1 : (P3step r).factorization 2 = 0 := by
          unfold P3step
          rw [factorization_prod_primes _ (fun q hq => (mem_filter.mp hq).2.1)]
          simp
        have h2 : (B r).factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun h => by have := B_odd r; omega)
        omega
      · have hp_odd : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with h | h
          · exact absurd h hp2
          · exact h
        have hP3s : (P3step r).factorization p =
            if (2 * r < p ∧ p ≤ 4 * r) ∧ p % 4 = 3 then 1 else 0 := by
          unfold P3step
          rw [factorization_prod_primes _ (fun q hq => (mem_filter.mp hq).2.1)]
          simp [hp]
        have hP1 : (P1 (2 * r)).factorization p =
            if (1 ≤ p ∧ p ≤ 2 * r) ∧ p % 4 = 1 then 1 else 0 := by
          unfold P1
          rw [factorization_prod_primes _ (fun q hq => (mem_filter.mp hq).2.1)]
          simp [hp]
        have hE : E_ex.factorization p =
            if p ≤ (4 * r).sqrt then (B r).factorization p - (A r).factorization p else 0 := by
          dsimp [E_ex]
          rw [factorization_prod_prime_pows _ (fun q hq => (mem_filter.mp hq).2.1)]
          simp only [S_sq, mem_filter, mem_Icc, hp, hp2, ne_eq, not_false_eq_true, and_self,
            and_true]
          have hp1 : 1 ≤ p := hp.one_le
          simp [hp1]
        by_cases hle_sq : p ≤ (4 * r).sqrt
        · have hle2r : p ≤ 2 * r := by
            have h1 : (4 * r).sqrt < 2 * r + 1 := (sqrt_lt_iff_sq (4 * r) (2 * r + 1)).mpr (by nlinarith)
            omega
          rw [hP3s, if_neg (by omega), hE, if_pos hle_sq]
          omega
        · have hsq : 4 * r < p ^ 2 := (sqrt_lt_iff_sq (4 * r) p).mp (by omega)
          rw [factorization_A_eq_cA1 hr hp hp2 hsq, factorization_B_eq_cB1 hr hp hp2 hsq]
          by_cases hgt2r : 2 * r < p
          · have hcB0 : cB r p = 0 := by
              unfold cB; exact Nat.div_eq_of_lt (by omega)
            rw [hcB0, add_zero]
            by_cases hle4r : p ≤ 4 * r
            · by_cases hmod3 : p % 4 = 3
              · rw [hP3s, if_pos ⟨⟨hgt2r, hle4r⟩, hmod3⟩]
                have hcA1 : 1 ≤ cA r p := by
                  unfold cA; rw [if_pos hmod3]
                  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
                omega
              · rw [hP3s, if_neg (by omega)]; omega
            · rw [hP3s, if_neg (by omega)]; omega
          · rw [hP3s, if_neg (by omega), zero_add]
            rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hmod1 | hmod3
            · rw [hP1, if_pos ⟨⟨hp.one_le, by omega⟩, hmod1⟩]
              have := (cA_cB_bounds r p hp.pos).2
              omega
            · have := cB_le_cA_of_mod3 r p hmod3
              omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
      omega
  have hP3_split : P3 (4 * r) = P3 (2 * r) * P3step r := by
    unfold P3 P3step
    have hdisj : Disjoint ((Icc 1 (2 * r)).filter (fun p => p.Prime ∧ p % 4 = 3))
        ((Ioc (2 * r) (4 * r)).filter (fun p => p.Prime ∧ p % 4 = 3)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have := (mem_Icc.mp (mem_filter.mp hp1).1).2
      have := (mem_Ioc.mp (mem_filter.mp hp2).1).1
      omega
    rw [← Finset.prod_union hdisj]
    congr 1
    ext p
    simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
    by_cases hp : p.Prime ∧ p % 4 = 3 <;> simp only [hp, and_true, and_false, or_false] <;> omega
  have hle_mul : P3 (4 * r) * B r ≤ A r * (P3 (2 * r) * P1 (2 * r)) * E_ex := by
    have h1 : P3step r * B r ≤ A r * P1 (2 * r) * E_ex :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (A_pos r) (P1_pos (2 * r))) hE_pos) hdvd
    calc P3 (4 * r) * B r
        = P3 (2 * r) * (P3step r * B r) := by rw [hP3_split]; ring
      _ ≤ P3 (2 * r) * (A r * P1 (2 * r) * E_ex) := Nat.mul_le_mul_left _ h1
      _ = A r * (P3 (2 * r) * P1 (2 * r)) * E_ex := by ring
  have hB2pos : 0 < B r ^ 2 := pow_pos (B_pos r) 2
  apply Nat.le_of_mul_le_mul_right _ hB2pos
  have hprod_le : (P3 (2 * r) * P1 (2 * r)) ^ 2 ≤ 14 ^ (2 * r) :=
    (Nat.pow_le_pow_left (P3_mul_P1_le_primorial (2 * r)) 2).trans (primorial_sq_le_14_pow (2 * r))
  have hE2_le : E_ex ^ 2 ≤ (4 * r) ^ (2 * ((4 * r).sqrt / 2)) := by
    calc E_ex ^ 2 ≤ ((4 * r) ^ ((4 * r).sqrt / 2)) ^ 2 := Nat.pow_le_pow_left hE_le 2
      _ = (4 * r) ^ (2 * ((4 * r).sqrt / 2)) := by rw [← pow_mul, mul_comm ((4 * r).sqrt / 2) 2]
  calc P3 (4 * r) ^ 2 * B r ^ 2
      = (P3 (4 * r) * B r) ^ 2 := by ring
    _ ≤ (A r * (P3 (2 * r) * P1 (2 * r)) * E_ex) ^ 2 := Nat.pow_le_pow_left hle_mul 2
    _ = A r ^ 2 * (P3 (2 * r) * P1 (2 * r)) ^ 2 * E_ex ^ 2 := by ring
    _ ≤ (4 ^ r * (4 * r + 1) * B r ^ 2) * 14 ^ (2 * r) * (4 * r) ^ (2 * ((4 * r).sqrt / 2)) := by
        gcongr
        exact A_sq_le r
    _ = (4 ^ r * (14 ^ 2) ^ r) * (4 * r + 1) * (4 * r) ^ (2 * ((4 * r).sqrt / 2)) * B r ^ 2 := by
        rw [pow_mul]; ring
    _ = 784 ^ r * (4 * r + 1) * (4 * r) ^ (2 * ((4 * r).sqrt / 2)) * B r ^ 2 := by
        rw [← mul_pow]; norm_num

-- Part 4: Asymptotic contradiction for n >= 3025000

private lemma pow_1024_ge_784 (s : ℕ) : 2 ^ (s / 3) * 784 ^ s ≤ 1024 ^ s := by
  have h3 : 2 * 784 ^ 3 ≤ 1024 ^ 3 := by norm_num
  have hq : 2 ^ (s / 3) * (784 ^ 3) ^ (s / 3) ≤ (1024 ^ 3) ^ (s / 3) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left h3 (s / 3)
  have hrem : 784 ^ (s % 3) ≤ 1024 ^ (s % 3) := Nat.pow_le_pow_left (by norm_num) _
  have hdiv : 3 * (s / 3) + s % 3 = s := Nat.div_add_mod s 3
  calc 2 ^ (s / 3) * 784 ^ s
      = 2 ^ (s / 3) * 784 ^ (3 * (s / 3) + s % 3) := by rw [hdiv]
    _ = (2 ^ (s / 3) * (784 ^ 3) ^ (s / 3)) * 784 ^ (s % 3) := by rw [pow_add, pow_mul]; ring
    _ ≤ (1024 ^ 3) ^ (s / 3) * 1024 ^ (s % 3) := Nat.mul_le_mul hq hrem
    _ = 1024 ^ (3 * (s / 3) + s % 3) := by rw [← pow_mul, ← pow_add]
    _ = 1024 ^ s := by rw [hdiv]

private lemma pow5_le_two_pow (k : ℕ) (hk : 23 ≤ k) : k ^ 5 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (m + 1) ^ 5 ≤ 2 * m ^ 5 := by
      have h1 : 23 * (m + 1) ≤ 24 * m := by omega
      have h2 : (23 * (m + 1)) ^ 5 ≤ (24 * m) ^ 5 := Nat.pow_le_pow_left h1 5
      have eq1 : (23 * (m + 1)) ^ 5 = 6436343 * (m + 1) ^ 5 := by ring
      have eq2 : (24 * m) ^ 5 = 7962624 * m ^ 5 := by ring
      rw [eq1, eq2] at h2
      omega
    calc (m + 1) ^ 5 ≤ 2 * m ^ 5 := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

private lemma large_arith_contra {s r b M1 M2 : ℕ}
    (hs : 302500 ≤ s) (hr_hi : r ≤ 5 * s)
    (h2b1_le : 2 ^ (b - 1) ≤ 20 * s)
    (hM1_def : M1 = (4 * s).sqrt) (hM2_def : M2 = (4 * r).sqrt)
    (hexp_lt : s / 3 < 8 + b * (M1 + M2 + 3)) : False := by
  set t := s.sqrt
  have ht550 : 550 ≤ t := by
    have : 550 * 550 ≤ s := by omega
    exact Nat.le_sqrt.mpr this
  have ht_sq_le : t ^ 2 ≤ s := by rw [pow_two]; exact Nat.sqrt_le s
  have hs_lt_t1 : s < (t + 1) ^ 2 := by rw [pow_two]; exact Nat.lt_succ_sqrt s
  have hM1 : M1 ≤ 2 * t + 1 := by
    rw [hM1_def]
    have h4s : 4 * s < (2 * t + 2) ^ 2 := by
      have : (2 * t + 2) ^ 2 = 4 * (t + 1) ^ 2 := by ring
      omega
    have : (4 * s).sqrt < 2 * t + 2 := (sqrt_lt_iff_sq (4 * s) (2 * t + 2)).mpr h4s
    omega
  have hM2 : M2 ≤ 5 * t + 4 := by
    rw [hM2_def]
    have h4r : 4 * r < (5 * t + 5) ^ 2 := by
      have : (5 * t + 5) ^ 2 = 25 * (t + 1) ^ 2 := by ring
      omega
    have : (4 * r).sqrt < 5 * t + 5 := (sqrt_lt_iff_sq (4 * r) (5 * t + 5)).mpr h4r
    omega
  have ht2_le : t ^ 2 ≤ 26 + 3 * (b * (7 * t + 8)) := by
    have h1 : t ^ 2 ≤ 3 * (s / 3) + 2 := by omega
    have h2 : M1 + M2 + 3 ≤ 7 * t + 8 := by omega
    have h3 : b * (M1 + M2 + 3) ≤ b * (7 * t + 8) := Nat.mul_le_mul_left b h2
    omega
  have ht_le_22b : t ≤ 22 * (b - 1) := by
    by_contra hlt
    have h22b : 22 * b ≤ t + 21 := by omega
    have hmul1 : 22 * t ^ 2 ≤ 572 + 3 * (22 * b) * (7 * t + 8) := by
      calc 22 * t ^ 2 ≤ 22 * (26 + 3 * (b * (7 * t + 8))) := Nat.mul_le_mul_left 22 ht2_le
        _ = 572 + 3 * (22 * b) * (7 * t + 8) := by ring
    have hmul2 : 3 * (22 * b) * (7 * t + 8) ≤ 3 * (t + 21) * (7 * t + 8) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h22b)
    have hmul3 : 22 * t ^ 2 ≤ 572 + 3 * (t + 21) * (7 * t + 8) := hmul1.trans (Nat.add_le_add_left hmul2 572)
    have hexp : 572 + 3 * (t + 21) * (7 * t + 8) = 21 * t ^ 2 + 465 * t + 1076 := by ring
    rw [hexp] at hmul3
    have hsq : 550 * t ≤ t ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul_right t ht550
    omega
  have hb23 : 23 ≤ b - 1 := by omega
  have hb5 : (b - 1) ^ 5 < 20 * (t + 1) ^ 2 := by
    calc (b - 1) ^ 5 ≤ 2 ^ (b - 1) := pow5_le_two_pow (b - 1) hb23
      _ ≤ 20 * s := h2b1_le
      _ < 20 * (t + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hs_lt_t1 (by norm_num)
  have ht5_lt : t ^ 5 < 22 ^ 5 * (20 * (t + 1) ^ 2) := by
    calc t ^ 5 ≤ (22 * (b - 1)) ^ 5 := Nat.pow_le_pow_left ht_le_22b 5
      _ = 22 ^ 5 * (b - 1) ^ 5 := by ring
      _ < 22 ^ 5 * (20 * (t + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left hb5 (by norm_num)
  have ht5_ge : 22 ^ 5 * (20 * (t + 1) ^ 2) ≤ t ^ 5 := by
    have h1 : 550 * (t + 1) ≤ 551 * t := by omega
    have h2 : 550 ^ 2 * (t + 1) ^ 2 ≤ 551 ^ 2 * t ^ 2 := by
      have : (550 * (t + 1)) ^ 2 ≤ (551 * t) ^ 2 := Nat.pow_le_pow_left h1 2
      have eq1 : (550 * (t + 1)) ^ 2 = 550 ^ 2 * (t + 1) ^ 2 := by ring
      have eq2 : (551 * t) ^ 2 = 551 ^ 2 * t ^ 2 := by ring
      omega
    have h3 : 550 ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left ht550 3
    have h4 : 22 ^ 5 * 20 * 551 ^ 2 ≤ 550 ^ 2 * 550 ^ 3 := by norm_num
    have h5 : 550 ^ 2 * (22 ^ 5 * (20 * (t + 1) ^ 2)) ≤ 550 ^ 2 * t ^ 5 := by
      calc 550 ^ 2 * (22 ^ 5 * (20 * (t + 1) ^ 2))
          = 22 ^ 5 * 20 * (550 ^ 2 * (t + 1) ^ 2) := by ring
        _ ≤ 22 ^ 5 * 20 * (551 ^ 2 * t ^ 2) := Nat.mul_le_mul_left _ h2
        _ = (22 ^ 5 * 20 * 551 ^ 2) * t ^ 2 := by ring
        _ ≤ (550 ^ 2 * 550 ^ 3) * t ^ 2 := Nat.mul_le_mul_right _ h4
        _ ≤ (550 ^ 2 * t ^ 3) * t ^ 2 := by gcongr
        _ = 550 ^ 2 * t ^ 5 := by ring
    exact Nat.le_of_mul_le_mul_left h5 (by norm_num)
  omega

private lemma large_case {n : ℕ} (hn : 3025000 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ n < q ∧ q ≤ 2 * n := by
  by_contra hno
  set r := n / 2
  set s := (r + 4) / 5
  have hr : 1512500 ≤ r := by omega
  have hs : 302500 ≤ s := by omega
  have hr_lo : 5 * s ≤ r + 4 := by omega
  have hr_hi : r ≤ 5 * s := by omega
  have h4r_le_2n : 4 * r ≤ 2 * n := by omega
  set S_num := (Icc 1 (4 * r).sqrt).filter (fun p => p.Prime ∧ p ≠ 2)
  set E_num := ∏ p ∈ S_num, p ^ ((A r).factorization p - (B (r + 1)).factorization p)
  have hEnum_pos : 0 < E_num :=
    Finset.prod_pos (fun p hp => pow_pos (mem_filter.mp hp).2.1.pos _)
  have hBr1 : B (r + 1) = B r * (2 * r + 1) := by
    unfold B; exact Finset.prod_range_succ _ r
  have hB_le_Br1 : ∀ p, (B r).factorization p ≤ (B (r + 1)).factorization p := by
    intro p
    rw [hBr1, Nat.factorization_mul (B_pos r).ne' (by omega), Finsupp.add_apply]
    omega
  have hEnum_le : E_num ≤ (4 * r) ^ ((4 * r).sqrt / 2) := by
    have hterm : ∀ p ∈ S_num, p ^ ((A r).factorization p - (B (r + 1)).factorization p) ≤ 4 * r := by
      intro p hp
      obtain ⟨_, hpr, hp2⟩ := mem_filter.mp hp
      have h1 : (A r).factorization p - (B (r + 1)).factorization p ≤
          (A r).factorization p - (B r).factorization p :=
        Nat.sub_le_sub_left (hB_le_Br1 p) _
      have hlog := h1.trans (factorization_diff_le_log (by omega) hpr hp2).2
      calc p ^ ((A r).factorization p - (B (r + 1)).factorization p)
          ≤ p ^ Nat.log p (4 * r) := Nat.pow_le_pow_right hpr.pos hlog
        _ ≤ 4 * r := Nat.pow_log_le_self p (by omega)
    calc E_num ≤ ∏ _p ∈ S_num, (4 * r) := Finset.prod_le_prod' hterm
      _ = (4 * r) ^ S_num.card := by rw [Finset.prod_const]
      _ ≤ (4 * r) ^ ((4 * r).sqrt / 2) := Nat.pow_le_pow_right (by omega) (card_odd_primes_le _)
  have hdvd : A r ∣ B (r + 1) * P3 (4 * s) * E_num := by
    rw [← Nat.factorization_le_iff_dvd (A_pos r).ne'
      (mul_ne_zero (mul_ne_zero (B_pos (r + 1)).ne' (P3_pos (4 * s)).ne') hEnum_pos.ne')]
    intro p
    rw [Nat.factorization_mul (mul_ne_zero (B_pos (r + 1)).ne' (P3_pos (4 * s)).ne') hEnum_pos.ne',
      Nat.factorization_mul (B_pos (r + 1)).ne' (P3_pos (4 * s)).ne',
      Finsupp.add_apply, Finsupp.add_apply]
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst hp2
        have h0 : (A r).factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun h => by have := A_odd r; omega)
        omega
      · have hp_odd : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with h | h
          · exact absurd h hp2
          · exact h
        have hEnum_p : E_num.factorization p =
            if p ≤ (4 * r).sqrt then (A r).factorization p - (B (r + 1)).factorization p else 0 := by
          dsimp [E_num]
          rw [factorization_prod_prime_pows _ (fun q hq => (mem_filter.mp hq).2.1)]
          simp only [S_num, mem_filter, mem_Icc, hp, hp2, ne_eq, not_false_eq_true, and_self,
            and_true, hp.one_le, true_and]
        have hP3_p : (P3 (4 * s)).factorization p =
            if (1 ≤ p ∧ p ≤ 4 * s) ∧ p % 4 = 3 then 1 else 0 := by
          unfold P3
          rw [factorization_prod_primes _ (fun q hq => (mem_filter.mp hq).2.1)]
          simp [hp]
        by_cases hle_sq : p ≤ (4 * r).sqrt
        · rw [hEnum_p, if_pos hle_sq]
          omega
        · have hsq : 4 * r < p ^ 2 := (sqrt_lt_iff_sq (4 * r) p).mp (by omega)
          have hAeq := factorization_A_eq_cA1 (by omega) hp hp2 hsq
          have hBeq := factorization_B_eq_cB1 (by omega) hp hp2 hsq
          have hBle := hB_le_Br1 p
          rw [hAeq]
          by_cases hgt4r : 4 * r < p
          · rw [cA_eq_zero_of_gt r p hgt4r]; omega
          · rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hmod1 | hmod3
            · have := cA_le_cB_of_mod1 r p hmod1
              omega
            · by_cases hgt_n : n < p
              · exact absurd ⟨p, hp, hmod3, hgt_n, by omega⟩ hno
              · by_cases heq_n : p = n
                · have hn_odd : n = 2 * r + 1 := by omega
                  have hp_eq : p = 2 * r + 1 := by omega
                  have hBr1_ge : 1 ≤ (B (r + 1)).factorization p := by
                    rw [hBr1, Nat.factorization_mul (B_pos r).ne' (by omega), Finsupp.add_apply,
                      ← hp_eq, hp.factorization_self]
                    omega
                  have hcA_le1 : cA r p ≤ 1 := by
                    unfold cA; rw [if_pos hmod3]
                    have : 4 * r + 3 * p < 2 * (4 * p) := by omega
                    have := (Nat.div_lt_iff_lt_mul (show 0 < 4 * p by omega)).mpr this
                    omega
                  omega
                · by_cases h5p : 4 * r < 5 * p
                  · have hle2r : p ≤ 2 * r := by omega
                    have hcA_le1 : cA r p ≤ 1 := by
                      unfold cA; rw [if_pos hmod3]
                      have : 4 * r + 3 * p < 2 * (4 * p) := by omega
                      have := (Nat.div_lt_iff_lt_mul (show 0 < 4 * p by omega)).mpr this
                      omega
                    have hcB_ge1 : 1 ≤ cB r p := by
                      unfold cB
                      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
                    omega
                  · have hle4s : p ≤ 4 * s := by omega
                    rw [hP3_p, if_pos ⟨⟨hp.one_le, hle4s⟩, hmod3⟩]
                    have := (cA_cB_bounds r p hp.pos).1
                    omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; omega
  have hA_le : A r ≤ B (r + 1) * P3 (4 * s) * E_num :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (B_pos (r + 1)) (P3_pos (4 * s))) hEnum_pos) hdvd
  have h2r_lt : 2 ^ r < (2 * r + 1) * P3 (4 * s) * E_num := by
    have h1 : 2 ^ r * B (r + 1) < (2 * r + 1) * A r := by
      have hlt := two_pow_mul_B_lt_A (r := r) (by omega)
      rw [hBr1]
      calc 2 ^ r * (B r * (2 * r + 1)) = (2 * r + 1) * (2 ^ r * B r) := by ring
        _ < (2 * r + 1) * A r := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    have h2 : (2 * r + 1) * A r ≤ (2 * r + 1) * (B (r + 1) * P3 (4 * s) * E_num) :=
      Nat.mul_le_mul_left _ hA_le
    have h3 : 2 ^ r * B (r + 1) < ((2 * r + 1) * P3 (4 * s) * E_num) * B (r + 1) := by
      calc 2 ^ r * B (r + 1) < (2 * r + 1) * A r := h1
        _ ≤ (2 * r + 1) * (B (r + 1) * P3 (4 * s) * E_num) := h2
        _ = ((2 * r + 1) * P3 (4 * s) * E_num) * B (r + 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right h3
  set M1 := (4 * s).sqrt
  set M2 := (4 * r).sqrt
  have h4r_lt : 4 ^ r < 784 ^ s * (20 * s) ^ (M1 + M2 + 3) := by
    have hsq_lt : (2 ^ r) ^ 2 < ((2 * r + 1) * P3 (4 * s) * E_num) ^ 2 :=
      Nat.pow_lt_pow_left h2r_lt (by norm_num)
    have h4r_eq : (2 ^ r) ^ 2 = 4 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4r_eq] at hsq_lt
    have hP3 := P3_sq_le s (by omega)
    have hEn2 : E_num ^ 2 ≤ (4 * r) ^ (2 * (M2 / 2)) := by
      calc E_num ^ 2 ≤ ((4 * r) ^ (M2 / 2)) ^ 2 := Nat.pow_le_pow_left hEnum_le 2
        _ = (4 * r) ^ (2 * (M2 / 2)) := by rw [← pow_mul, mul_comm (M2 / 2) 2]
    have h2r1 : 2 * r + 1 ≤ 20 * s := by omega
    have h4s1 : 4 * s + 1 ≤ 20 * s := by omega
    have h4s_le : 4 * s ≤ 20 * s := by omega
    have h4r_le : 4 * r ≤ 20 * s := by omega
    have he1 : 2 * (M1 / 2) ≤ M1 := by omega
    have he2 : 2 * (M2 / 2) ≤ M2 := by omega
    have hstep1 : ((2 * r + 1) * P3 (4 * s) * E_num) ^ 2 ≤
        (20 * s) ^ 2 * (784 ^ s * (20 * s) * (20 * s) ^ M1) * (20 * s) ^ M2 := by
      calc ((2 * r + 1) * P3 (4 * s) * E_num) ^ 2
          = (2 * r + 1) ^ 2 * P3 (4 * s) ^ 2 * E_num ^ 2 := by ring
        _ ≤ (20 * s) ^ 2 * (784 ^ s * (4 * s + 1) * (4 * s) ^ (2 * (M1 / 2))) *
            (4 * r) ^ (2 * (M2 / 2)) := by gcongr
        _ ≤ (20 * s) ^ 2 * (784 ^ s * (20 * s) * (20 * s) ^ M1) * (20 * s) ^ M2 := by
            have ha : (4 * s) ^ (2 * (M1 / 2)) ≤ (20 * s) ^ M1 :=
              (Nat.pow_le_pow_left h4s_le _).trans (Nat.pow_le_pow_right (by omega) he1)
            have hb : (4 * r) ^ (2 * (M2 / 2)) ≤ (20 * s) ^ M2 :=
              (Nat.pow_le_pow_left h4r_le _).trans (Nat.pow_le_pow_right (by omega) he2)
            gcongr
    have hsimp : (20 * s) ^ 2 * (784 ^ s * (20 * s) * (20 * s) ^ M1) * (20 * s) ^ M2 =
        784 ^ s * (20 * s) ^ (M1 + M2 + 3) := by
      have hpow : (20 * s) ^ (M1 + M2 + 3) =
          (20 * s) ^ 2 * (20 * s) * (20 * s) ^ M1 * (20 * s) ^ M2 := by
        rw [pow_add, pow_add]; ring
      rw [hpow]; ring
    exact lt_of_lt_of_le hsq_lt (hsimp ▸ hstep1)
  have h2s3_lt : 2 ^ (s / 3) < 2 ^ 8 * (20 * s) ^ (M1 + M2 + 3) := by
    have hmul : 2 ^ (s / 3) * 784 ^ s < (2 ^ 8 * (20 * s) ^ (M1 + M2 + 3)) * 784 ^ s := by
      calc 2 ^ (s / 3) * 784 ^ s
          ≤ 1024 ^ s := pow_1024_ge_784 s
        _ = 4 ^ (5 * s) := by rw [pow_mul]; norm_num
        _ ≤ 4 ^ (r + 4) := Nat.pow_le_pow_right (by norm_num) hr_lo
        _ = 2 ^ 8 * 4 ^ r := by rw [pow_add]; norm_num; ring
        _ < 2 ^ 8 * (784 ^ s * (20 * s) ^ (M1 + M2 + 3)) :=
            Nat.mul_lt_mul_of_pos_left h4r_lt (by norm_num)
        _ = (2 ^ 8 * (20 * s) ^ (M1 + M2 + 3)) * 784 ^ s := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  set b := Nat.log 2 (20 * s) + 1
  have h20s_lt : 20 * s < 2 ^ b := Nat.lt_pow_succ_log_self (by norm_num) (20 * s)
  have h2b1_le : 2 ^ (b - 1) ≤ 20 * s := by
    have : b - 1 = Nat.log 2 (20 * s) := by omega
    rw [this]
    exact Nat.pow_log_le_self 2 (by omega)
  have hpow_lt : 2 ^ (s / 3) < 2 ^ (8 + b * (M1 + M2 + 3)) := by
    calc 2 ^ (s / 3)
        < 2 ^ 8 * (20 * s) ^ (M1 + M2 + 3) := h2s3_lt
      _ ≤ 2 ^ 8 * (2 ^ b) ^ (M1 + M2 + 3) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h20s_lt.le _)
      _ = 2 ^ (8 + b * (M1 + M2 + 3)) := by rw [← pow_mul, ← pow_add]
  have hexp_lt : s / 3 < 8 + b * (M1 + M2 + 3) :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
  exact large_arith_contra hs hr_hi h2b1_le rfl rfl hexp_lt

-- Part 5: Explicit 21-prime ladder covering 4 <= n < 3025000

private lemma small_case {n : ℕ} (h4 : 4 ≤ n) (hlt : n < 3025000) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ n < q ∧ q ≤ 2 * n := by
  by_cases h1 : n < 7
  · exact ⟨7, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h2 : n < 11
  · exact ⟨11, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h3 : n < 19
  · exact ⟨19, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h4' : n < 31
  · exact ⟨31, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h5 : n < 59
  · exact ⟨59, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h6 : n < 107
  · exact ⟨107, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h7 : n < 211
  · exact ⟨211, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h8 : n < 419
  · exact ⟨419, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h9 : n < 827
  · exact ⟨827, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h10 : n < 1627
  · exact ⟨1627, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h11 : n < 3251
  · exact ⟨3251, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h12 : n < 6491
  · exact ⟨6491, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h13 : n < 12979
  · exact ⟨12979, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h14 : n < 25951
  · exact ⟨25951, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h15 : n < 51899
  · exact ⟨51899, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h16 : n < 103787
  · exact ⟨103787, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h17 : n < 207563
  · exact ⟨207563, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h18 : n < 415111
  · exact ⟨415111, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h19 : n < 830191
  · exact ⟨830191, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h20 : n < 1660367
  · exact ⟨1660367, by norm_num, by norm_num, by omega, by omega⟩
  exact ⟨3320699, by norm_num, by norm_num, by omega, by omega⟩

end Oeisa005259H1

theorem OMA.solution : OMA.R_oeis_a005259_R1.H1 := by
  intro n h4
  by_cases h : n < 3025000
  · exact Oeisa005259H1.small_case h4 h
  · exact Oeisa005259H1.large_case (by omega)
