import OMAStatements.S_oeis_a234515

/-!
# oeis-a234515: split off the multiplicatively dependent pairs

`k n = log σ(n) / log n` (with `k 1 = 1`). `main` proves everything except one open case:

* `k 1 = 1 < k n` for every `n ≥ 2`, because `σ(n) > n`;
* if `m ^ i = n ^ j` (`i, j > 0`) and `k m = k n`, then `σ(m) ^ i = σ(n) ^ j`. Writing
  `σ(m) = ∏_p S_p(v_p(m))` with `S_p(e) = 1 + p + ... + p ^ e`, and using `i·v_p(m) = j·v_p(n)`,
  the log-concavity inequality H2 gives `σ(n) ^ j < σ(m) ^ i` when `j < i`, a contradiction. So two
  distinct multiplicatively dependent numbers never share a value of `k`.

H1 is the open core: multiplicatively independent `m, n ≥ 2` have different values of `k`. (`k n` is
irrational for `n ≥ 2`: if `k n = a/b` then `n = c^b` and `σ(c^b)/c^b = c^(a-b) ≥ c`, while
`σ(N)/N < N/φ(N) = c/φ(c) ≤ c`. So a collision in H1 would contradict the four exponentials
conjecture for `log m, log n` and `1, k m`.)
H2 is an elementary inequality: `S_p(v) ^ u < S_p(u) ^ v` for `p ≥ 2` and `1 ≤ u < v`.
-/

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a234515_R1

open OMA.S_oeis_a234515

/-- Open core: multiplicatively independent `m, n ≥ 2` have different values of `k`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → (∀ i j : ℕ, 0 < i → 0 < j → m ^ i ≠ n ^ j) → k m ≠ k n

/-- `S(v) ^ u < S(u) ^ v` for `S(e) = 1 + p + ... + p ^ e`, `p ≥ 2`, `1 ≤ u < v`. -/
def H2 : Prop :=
  ∀ p u v : ℕ, 2 ≤ p → 1 ≤ u → u < v →
    (∑ i ∈ Finset.range (v + 1), p ^ i) ^ u < (∑ i ∈ Finset.range (u + 1), p ^ i) ^ v

lemma lt_sum_divisors {n : ℕ} (hn : 2 ≤ n) : n < ∑ d ∈ n.divisors, d := by
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h1 : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
  have : 1 ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h1
  omega

lemma k_eq {n : ℕ} (hn : 2 ≤ n) :
    k n = Real.log ((∑ d ∈ n.divisors, d : ℕ) : ℝ) / Real.log (n : ℝ) := by
  unfold k
  rw [if_neg (by omega)]

lemma one_lt_k {n : ℕ} (hn : 2 ≤ n) : 1 < k n := by
  rw [k_eq hn]
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [one_lt_div hlog]
  apply Real.log_lt_log (by exact_mod_cast (by omega : 0 < n))
  exact_mod_cast lt_sum_divisors hn

lemma pow_eq_of_log {m n i j A B : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hA : 0 < A) (hB : 0 < B)
    (hmn : m ^ i = n ^ j)
    (hk : Real.log (A : ℝ) / Real.log (m : ℝ) = Real.log (B : ℝ) / Real.log (n : ℝ)) :
    A ^ i = B ^ j := by
  have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcross : Real.log (A : ℝ) * Real.log (n : ℝ) = Real.log (B : ℝ) * Real.log (m : ℝ) :=
    (div_eq_div_iff hlm.ne' hln.ne').mp hk
  have hij : (i : ℝ) * Real.log (m : ℝ) = (j : ℝ) * Real.log (n : ℝ) := by
    rw [← Real.log_pow, ← Real.log_pow]
    exact_mod_cast congrArg (fun x : ℕ => Real.log (x : ℝ)) hmn
  have key : (i : ℝ) * Real.log (A : ℝ) = (j : ℝ) * Real.log (B : ℝ) := by
    apply mul_right_cancel₀ hln.ne'
    calc (i : ℝ) * Real.log A * Real.log n = (i : ℝ) * (Real.log A * Real.log n) := by ring
      _ = (i : ℝ) * (Real.log B * Real.log m) := by rw [hcross]
      _ = Real.log B * ((i : ℝ) * Real.log m) := by ring
      _ = Real.log B * ((j : ℝ) * Real.log n) := by rw [hij]
      _ = (j : ℝ) * Real.log B * Real.log n := by ring
  have hlogeq : Real.log ((A : ℝ) ^ i) = Real.log ((B : ℝ) ^ j) := by
    rw [Real.log_pow, Real.log_pow]; exact key
  have hA' : (0 : ℝ) < (A : ℝ) ^ i := pow_pos (by exact_mod_cast hA) i
  have hB' : (0 : ℝ) < (B : ℝ) ^ j := pow_pos (by exact_mod_cast hB) j
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr hA') (Set.mem_Ioi.mpr hB') hlogeq
  exact_mod_cast this

lemma sigma_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d =
      ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i := by
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
      (ArithmeticFunction.isMultiplicative_sigma (k := 1)) hn, Finsupp.prod,
    Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)

lemma no_dep (h2 : H2) {m n i j : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hj : 0 < j) (hji : j < i)
    (hmn : m ^ i = n ^ j)
    (hs : (∑ d ∈ m.divisors, d) ^ i = (∑ d ∈ n.divisors, d) ^ j) : False := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hi0 : i ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  have hP : n.primeFactors = m.primeFactors := by
    rw [← Nat.primeFactors_pow m hi0, ← Nat.primeFactors_pow n hj0, hmn]
  have hfac : ∀ p, i * m.factorization p = j * n.factorization p := by
    intro p
    have := congrArg (fun x => x.factorization p) hmn
    simpa [Nat.factorization_pow] using this
  rw [sigma_eq_prod hm0, sigma_eq_prod hn0, hP, ← Finset.prod_pow, ← Finset.prod_pow] at hs
  have hlt : ∏ p ∈ m.primeFactors, (∑ x ∈ Finset.range (n.factorization p + 1), p ^ x) ^ j <
      ∏ p ∈ m.primeFactors, (∑ x ∈ Finset.range (m.factorization p + 1), p ^ x) ^ i := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact pow_pos (Finset.sum_pos (fun x _ => pow_pos hpp.pos x) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩) j
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have he : 1 ≤ m.factorization p :=
        hpp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
      have hef : i * m.factorization p = j * n.factorization p := hfac p
      have hlt_ef : m.factorization p < n.factorization p := by
        by_contra hcon
        push Not at hcon
        nlinarith
      have hH := h2 p (m.factorization p) (n.factorization p) hpp.two_le he hlt_ef
      apply lt_of_pow_lt_pow_left₀ (m.factorization p) (Nat.zero_le _)
      calc ((∑ x ∈ Finset.range (n.factorization p + 1), p ^ x) ^ j) ^ m.factorization p
          = ((∑ x ∈ Finset.range (n.factorization p + 1), p ^ x) ^ m.factorization p) ^ j := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ < ((∑ x ∈ Finset.range (m.factorization p + 1), p ^ x) ^ n.factorization p) ^ j :=
            Nat.pow_lt_pow_left hH hj0
        _ = ((∑ x ∈ Finset.range (m.factorization p + 1), p ^ x) ^ i) ^ m.factorization p := by
            rw [← pow_mul, ← pow_mul]
            congr 1
            rw [hef, Nat.mul_comm]
    · exact Nat.nonempty_primeFactors.mpr (by omega)
  exact hlt.ne' hs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234515.main := by
  intro h1 h2 m n hm hn hk
  by_contra hmn
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · have hm1' : m = 1 := by omega
    subst hm1'
    have hn2 : 2 ≤ n := by omega
    have := one_lt_k hn2
    rw [← hk] at this
    simp [k] at this
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have hn1' : n = 1 := by omega
    subst hn1'
    have := one_lt_k hm2
    rw [hk] at this
    simp [k] at this
  by_cases hdep : ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ m ^ i = n ^ j
  · obtain ⟨i, j, hi, hj, hij⟩ := hdep
    have hk' := hk
    rw [k_eq hm2, k_eq hn2] at hk'
    have hA : 0 < ∑ d ∈ m.divisors, d := by have := lt_sum_divisors hm2; omega
    have hB : 0 < ∑ d ∈ n.divisors, d := by have := lt_sum_divisors hn2; omega
    have hs := pow_eq_of_log hm2 hn2 hA hB hij hk'
    rcases lt_trichotomy i j with h | h | h
    · exact no_dep h2 hn2 hm2 hi h hij.symm hs.symm
    · subst h
      exact hmn (Nat.pow_left_injective (by omega) hij)
    · exact no_dep h2 hm2 hn2 hj h hij hs
  · push Not at hdep
    exact h1 m n hm2 hn2 (fun i j hi hj => hdep i j hi hj) hk

end OMA.R_oeis_a234515_R1
