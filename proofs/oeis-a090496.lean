import OMAStatements.S_oeis_a090496

namespace OMA.A090496

open Finset

/-! Shared helpers. -/

/-- Power sum of the k-th powers of 0, 1, ..., n-1, computed by plain recursion. -/
def psumA (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => psumA k n + n ^ k

lemma psumA_eq (k n : ℕ) : (∑ i ∈ range n, (i : ℚ) ^ k) = (psumA k n : ℚ) := by
  induction n with
  | zero => simp [psumA]
  | succ n ih => simp [Finset.sum_range_succ, psumA, ih]

/-! Worker A: weak von Staudt-Clausen bound. -/

namespace WA

lemma inv_prime_le (P : ℕ) [Fact P.Prime] (p : ℕ) (hp : p.Prime) :
    padicNorm P ((1 : ℚ) / p) ≤ P := by
  have hP1 : (1 : ℚ) ≤ P := by exact_mod_cast (Fact.out : P.Prime).one_lt.le
  rw [padicNorm.div, padicNorm.one]
  by_cases h : p = P
  · subst h
    rw [padicNorm.padicNorm_p_of_prime, one_div, inv_inv]
  · have h1 : padicNorm P p = 1 := (padicNorm.nat_eq_one_iff p).2
      (fun hd => h ((Nat.prime_dvd_prime_iff_eq (Fact.out) hp).1 hd).symm)
    rw [h1]
    norm_num
    exact_mod_cast hP1

end WA

lemma bern_norm_le (P : ℕ) [Fact P.Prime] (hP : P ≠ 2) (j : ℕ) :
    padicNorm P (bernoulli j) ≤ P := by
  have hP1 : (1 : ℚ) ≤ P := by exact_mod_cast (Fact.out : P.Prime).one_lt.le
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : m + m = 2 * m := by ring
    rw [h2]
    obtain ⟨T, hT⟩ := Bernoulli.vonStaudt_clausen m
    have hB : bernoulli (2 * m) = (T : ℚ) - ∑ p ∈ range (2 * m + 2) with
        p.Prime ∧ (p - 1) ∣ 2 * m, (1 : ℚ) / p := by
      rw [hT]
      ring
    rw [hB]
    refine le_trans padicNorm.sub (max_le ?_ ?_)
    · exact le_trans (padicNorm.of_int T) hP1
    · refine padicNorm.sum_le' ?_ (by positivity)
      intro p hp
      exact WA.inv_prime_le P p (Finset.mem_filter.1 hp).2.1
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h2 : padicNorm P 2 = 1 := by
        have : ((2 : ℕ) : ℚ) = 2 := by norm_num
        rw [← this]
        exact (padicNorm.nat_eq_one_iff 2).2
          (fun hd => hP ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 hd))
      simp only [mul_zero, zero_add, bernoulli_one]
      rw [padicNorm.div, padicNorm.neg, padicNorm.one, h2]
      norm_num
      exact_mod_cast hP1
    · rw [bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega), padicNorm.zero]
      positivity

/-! Worker B: Faulhaber modulo P squared. -/

namespace WB

lemma pow_norm (P : ℕ) [Fact P.Prime] (n : ℕ) :
    padicNorm P ((P : ℚ) ^ n) = ((P : ℚ)⁻¹) ^ n := by
  rw [IsAbsoluteValue.abv_pow (padicNorm P), padicNorm.padicNorm_p_of_prime]

lemma term_le (P k i : ℕ) [Fact P.Prime] (hP : P ≠ 2) (hk1 : ¬ P ∣ k + 1) (hi : i + 2 ≤ k) :
    padicNorm P (bernoulli i * ((k + 1).choose i : ℚ) * (P : ℚ) ^ (k + 1 - i) / ((k : ℚ) + 1))
      ≤ ((P : ℚ) ^ 2)⁻¹ := by
  have hP1 : (1 : ℚ) ≤ P := by exact_mod_cast (Fact.out : P.Prime).one_lt.le
  have hPpos : (0 : ℚ) < P := by linarith
  have hden : padicNorm P ((k : ℚ) + 1) = 1 := by
    have := (padicNorm.nat_eq_one_iff (p := P) (k + 1)).mpr hk1
    exact_mod_cast this
  rw [padicNorm.div, hden, div_one, padicNorm.mul, padicNorm.mul, pow_norm]
  have h1 := bern_norm_le P hP i
  have h2 : padicNorm P (((k + 1).choose i : ℕ) : ℚ) ≤ 1 := padicNorm.of_nat _
  have h3 : ((P : ℚ)⁻¹) ^ (k + 1 - i) ≤ ((P : ℚ)⁻¹) ^ 3 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hP1) (by omega)
  have h0 := padicNorm.nonneg (p := P) (bernoulli i)
  have h0' := padicNorm.nonneg (p := P) (((k + 1).choose i : ℕ) : ℚ)
  calc padicNorm P (bernoulli i) * padicNorm P (((k + 1).choose i : ℕ) : ℚ) * ((P : ℚ)⁻¹) ^ (k + 1 - i)
      ≤ (P : ℚ) * 1 * ((P : ℚ)⁻¹) ^ 3 := by gcongr
    _ = ((P : ℚ) ^ 2)⁻¹ := by field_simp

end WB

lemma faulhaber_mod (P k : ℕ) [Fact P.Prime] (hP : P ≠ 2) (hk : Even k) (hk4 : 4 ≤ k)
    (hk1 : ¬ P ∣ k + 1) :
    padicNorm P ((∑ i ∈ range P, (i : ℚ) ^ k) - P * bernoulli k) ≤ ((P : ℚ) ^ 2)⁻¹ := by
  rw [sum_range_pow, Finset.sum_range_succ]
  have hlast : bernoulli k * (((k + 1).choose k : ℕ) : ℚ) * (P : ℚ) ^ (k + 1 - k) / ((k : ℚ) + 1)
      = P * bernoulli k := by
    rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left]
    have : (k : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [hlast, add_sub_cancel_right]
  refine padicNorm.sum_le' ?_ (by positivity)
  intro i hi
  rw [Finset.mem_range] at hi
  rcases (show i = k - 1 ∨ i + 2 ≤ k by omega) with h | h
  · subst h
    have hodd : Odd (k - 1) := by
      obtain ⟨m, hm⟩ := hk
      exact ⟨m - 1, by omega⟩
    rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simp
  · exact WB.term_le P k i hP hk1 h

/-! Lead: translation to numerators. -/

lemma dvd_num_iff_norm (P : ℕ) [Fact P.Prime] (r : ℚ) :
    P ∣ r.num.natAbs ↔ padicNorm P r < 1 := by
  have hsplit : padicNorm P r = padicNorm P (r.num : ℚ) / padicNorm P (r.den : ℚ) := by
    rw [← padicNorm.div, Rat.num_div_den]
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have hden0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  constructor
  · intro hd
    have hnd : ¬ P ∣ r.den := by
      intro h2
      have h3 := Nat.dvd_gcd hd h2
      rw [hcop.gcd_eq_one] at h3
      exact (Fact.out : P.Prime).not_dvd_one h3
    have h1 : padicNorm P (r.den : ℚ) = 1 := (padicNorm.nat_eq_one_iff r.den).2 hnd
    have h2 : padicNorm P (r.num : ℚ) < 1 :=
      (padicNorm.int_lt_one_iff r.num).2 (Int.ofNat_dvd_left.2 hd)
    rw [hsplit, h1, div_one]
    exact h2
  · intro hlt
    by_contra hd
    have h1 : padicNorm P (r.num : ℚ) = 1 :=
      (padicNorm.int_eq_one_iff r.num).2 (fun h => hd (Int.ofNat_dvd_left.1 h))
    have h2 : padicNorm P (r.den : ℚ) ≤ 1 := padicNorm.of_nat _
    have h3 : 0 < padicNorm P (r.den : ℚ) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero hden0).symm
    rw [hsplit, h1] at hlt
    have h4 : 1 ≤ 1 / padicNorm P (r.den : ℚ) := by
      rw [le_div_iff₀ h3]
      linarith
    linarith

lemma dvd_num_iff (P k T : ℕ) [Fact P.Prime] (hP : P ≠ 2) (hk : Even k) (hk4 : 4 ≤ k)
    (hk1 : ¬ P ∣ k + 1) (hk0 : ¬ P ∣ k) (hT : psumA k P = P * T) :
    P ∣ (bernoulli k / (k : ℚ)).num.natAbs ↔ P ∣ T := by
  have hF := faulhaber_mod P k hP hk hk4 hk1
  rw [psumA_eq, hT] at hF
  push_cast at hF
  have hP1 : (1 : ℚ) < P := by exact_mod_cast (Fact.out : P.Prime).one_lt
  have hPpos : (0 : ℚ) < P := by linarith
  have e : (P : ℚ) * T - P * bernoulli k = P * (T - bernoulli k) := by ring
  rw [e, padicNorm.mul, padicNorm.padicNorm_p_of_prime] at hF
  have hx : padicNorm P ((T : ℚ) - bernoulli k) ≤ (P : ℚ)⁻¹ := by
    have h5 : (P : ℚ)⁻¹ * padicNorm P ((T : ℚ) - bernoulli k) ≤ (P : ℚ)⁻¹ * (P : ℚ)⁻¹ := by
      rw [← mul_inv, ← sq]
      exact hF
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hdiff : padicNorm P ((T : ℚ) - bernoulli k) < 1 :=
    lt_of_le_of_lt hx (inv_lt_one_of_one_lt₀ hP1)
  have hk0' : padicNorm P (k : ℚ) = 1 := (padicNorm.nat_eq_one_iff k).2 hk0
  rw [dvd_num_iff_norm, padicNorm.div, hk0', div_one, ← padicNorm.nat_lt_one_iff (p := P) T]
  constructor
  · intro hB
    have h6 := padicNorm.nonarchimedean (p := P) (q := (T : ℚ) - bernoulli k) (r := bernoulli k)
    rw [sub_add_cancel] at h6
    exact lt_of_le_of_lt h6 (max_lt hdiff hB)
  · intro hTn
    have h6 := padicNorm.sub (p := P) (q := (T : ℚ)) (r := (T : ℚ) - bernoulli k)
    rw [sub_sub_cancel] at h6
    exact lt_of_le_of_lt h6 (max_lt hTn hdiff)

lemma q_eq (n P Q : ℕ) (hp : P.Prime) (hq : Q.Prime) (hPQ : P ≠ Q) (h2n : 2 * n - 1 = P * Q)
    (hdP : P ∣ S_oeis_a090496.N1 n) (hdQ : ¬ Q ∣ S_oeis_a090496.N1 n) :
    S_oeis_a090496.q n = P := by
  unfold S_oeis_a090496.q
  rw [h2n, Nat.Coprime.gcd_mul _ ((Nat.coprime_primes hp hq).2 hPQ), Nat.gcd_eq_right hdP]
  have h1 : Nat.gcd (S_oeis_a090496.N1 n) Q = 1 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).2 hdQ)
  rw [h1, mul_one]

lemma case_core (n k P Q : ℕ) [Fact P.Prime] [Fact Q.Prime] (hPQ : P ≠ Q) (hP2 : P ≠ 2)
    (hQ2 : Q ≠ 2) (hkn : k = 2 * n) (h2n : 2 * n - 1 = P * Q) (hk4 : 4 ≤ k)
    (hPk1 : ¬ P ∣ k + 1) (hPk : ¬ P ∣ k) (hQk1 : ¬ Q ∣ k + 1) (hQk : ¬ Q ∣ k)
    (hPs : psumA k P % P = 0) (hPT : psumA k P / P % P = 0)
    (hQs : psumA k Q % Q = 0) (hQT : psumA k Q / Q % Q ≠ 0) :
    S_oeis_a090496.q n = P := by
  have hN : S_oeis_a090496.N1 n = (bernoulli k / (k : ℚ)).num.natAbs := by
    rw [hkn]
    unfold S_oeis_a090496.N1
    push_cast
    rfl
  have hk : Even k := ⟨n, by omega⟩
  have hTP : psumA k P = P * (psumA k P / P) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hPs)).symm
  have hTQ : psumA k Q = Q * (psumA k Q / Q) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hQs)).symm
  refine q_eq n P Q Fact.out Fact.out hPQ h2n ?_ ?_
  · rw [hN, dvd_num_iff P k _ hP2 hk hk4 hPk1 hPk hTP]
    exact Nat.dvd_of_mod_eq_zero hPT
  · rw [hN, dvd_num_iff Q k _ hQ2 hk hk4 hQk1 hQk hTQ]
    intro h
    exact hQT (Nat.mod_eq_zero_of_dvd h)

lemma q_4789 : S_oeis_a090496.q 4789 = 157 := by
  have : Fact (Nat.Prime 157) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  exact case_core 4789 9578 157 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma q_8557 : S_oeis_a090496.q 8557 = 157 := by
  have : Fact (Nat.Prime 157) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 109) := ⟨by norm_num⟩
  exact case_core 8557 17114 157 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A090496

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a090496.main) := by
  intro h
  obtain ⟨n₀, hn₀⟩ := h 157 (by norm_num)
  obtain ⟨k1, hk1⟩ := hn₀ 4789 OMA.A090496.q_4789
  obtain ⟨k2, hk2⟩ := hn₀ 8557 OMA.A090496.q_8557
  norm_num at hk1 hk2
  omega
