import OMAReductions.R_mo_253899_R1

/-!
# Step `mo-253899.R1.H3`: the four exceptional generators

For `n ∈ {4, 5, 6, 10}` the generators `2cos(π/n)` have fourth powers `4`, `φ⁴`, `9` and `5φ²`,
where `φ = (1 + √5)/2` is the golden ratio: `2cos(π/5) = φ`, and `(2cos(π/10))² = 2 + φ`, whose
square is `5φ²`. If `a, b, c, d` are the multiplicities of `4, 5, 6, 10` in a multiset, the
fourth power of its product is `2^(2a) 3^(2c) 5^d φ^(4b+2d)`.

Every positive power of `φ` is irrational, because `φ^(j+1) = F_(j+1) φ + F_j` with Fibonacci
numbers `F`. Hence two equal products have the same exponent of `φ` and the same integer part.
Unique factorization in `ℕ` then recovers `a`, `c` and `d`, and the exponent of `φ` gives `b`.
-/

namespace OMA.Proof_mo_253899_R1_H3

/-- Peeling off one factor of the product. -/
lemma prod_cons' (n : ℕ) (T : Multiset ℕ) :
    OMA.S_mo_253899.prod (n ::ₘ T) = 2 * Real.cos (Real.pi / n) * OMA.S_mo_253899.prod T := by
  unfold OMA.S_mo_253899.prod
  rw [Multiset.map_cons, Multiset.prod_cons]

/-- `2cos(π/4) = √2`, so its fourth power is `4`. -/
lemma val4 (n : ℕ) (hn : n = 4) : (2 * Real.cos (Real.pi / n)) ^ 4 = 4 := by
  have hc : (n : ℝ) = 4 := by exact_mod_cast hn
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hc, Real.cos_pi_div_four]
  linear_combination (Real.sqrt 2 ^ 2 + 2) * hs

/-- `2cos(π/6) = √3`, so its fourth power is `9`. -/
lemma val6 (n : ℕ) (hn : n = 6) : (2 * Real.cos (Real.pi / n)) ^ 4 = 9 := by
  have hc : (n : ℝ) = 6 := by exact_mod_cast hn
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hc, Real.cos_pi_div_six]
  linear_combination (Real.sqrt 3 ^ 2 + 3) * hs

/-- `2cos(π/5) = φ`. -/
lemma val5 (n : ℕ) (hn : n = 5) : (2 * Real.cos (Real.pi / n)) ^ 4 = Real.goldenRatio ^ 4 := by
  have hc : (n : ℝ) = 5 := by exact_mod_cast hn
  have hgr : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  rw [hc, Real.cos_pi_div_five, hgr]
  ring

/-- `(2cos(π/10))² = 2 + φ`, so `(2cos(π/10))⁴ = 5φ²`. -/
lemma val10 (n : ℕ) (hn : n = 10) :
    (2 * Real.cos (Real.pi / n)) ^ 4 = 5 * Real.goldenRatio ^ 2 := by
  have hc : (n : ℝ) = 10 := by exact_mod_cast hn
  have hgr : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 * (Real.pi / 10) = Real.pi / 5 := by ring
  have hsq : Real.cos (Real.pi / 10) ^ 2 = 1 / 2 + Real.cos (Real.pi / 5) / 2 := by
    rw [Real.cos_sq (Real.pi / 10), h2]
  have e : (2 * Real.cos (Real.pi / 10)) ^ 4 = (4 * Real.cos (Real.pi / 10) ^ 2) ^ 2 := by ring
  rw [hc, hgr, e, hsq, Real.cos_pi_div_five]
  linear_combination (-1 : ℝ) * hs

/-- The fourth power of a product of exceptional generators. -/
lemma pow_four_formula (M : Multiset ℕ) (hM : ∀ n ∈ M, n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10) :
    OMA.S_mo_253899.prod M ^ 4 =
      ((2 ^ (2 * M.count 4) * 3 ^ (2 * M.count 6) * 5 ^ M.count 10 : ℕ) : ℝ) *
        Real.goldenRatio ^ (4 * M.count 5 + 2 * M.count 10) := by
  induction M using Multiset.induction_on with
  | empty => simp [OMA.S_mo_253899.prod]
  | cons n T ih =>
    have hT : ∀ m ∈ T, m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 10 := fun m hm => hM m (by simp [hm])
    have hn : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10 := hM n (by simp)
    rw [prod_cons', mul_pow, ih hT]
    rcases hn with h | h | h | h
    · rw [val4 n h]
      subst h
      rw [Multiset.count_cons_self, Multiset.count_cons_of_ne (by norm_num : (5 : ℕ) ≠ 4),
        Multiset.count_cons_of_ne (by norm_num : (6 : ℕ) ≠ 4),
        Multiset.count_cons_of_ne (by norm_num : (10 : ℕ) ≠ 4)]
      push_cast
      ring
    · rw [val5 n h]
      subst h
      rw [Multiset.count_cons_self, Multiset.count_cons_of_ne (by norm_num : (4 : ℕ) ≠ 5),
        Multiset.count_cons_of_ne (by norm_num : (6 : ℕ) ≠ 5),
        Multiset.count_cons_of_ne (by norm_num : (10 : ℕ) ≠ 5)]
      push_cast
      ring
    · rw [val6 n h]
      subst h
      rw [Multiset.count_cons_self, Multiset.count_cons_of_ne (by norm_num : (4 : ℕ) ≠ 6),
        Multiset.count_cons_of_ne (by norm_num : (5 : ℕ) ≠ 6),
        Multiset.count_cons_of_ne (by norm_num : (10 : ℕ) ≠ 6)]
      push_cast
      ring
    · rw [val10 n h]
      subst h
      rw [Multiset.count_cons_self, Multiset.count_cons_of_ne (by norm_num : (4 : ℕ) ≠ 10),
        Multiset.count_cons_of_ne (by norm_num : (5 : ℕ) ≠ 10),
        Multiset.count_cons_of_ne (by norm_num : (6 : ℕ) ≠ 10)]
      push_cast
      ring

/-- Every positive power of the golden ratio is irrational. -/
lemma irr_pow (k : ℕ) (hk : 0 < k) : Irrational (Real.goldenRatio ^ k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [← Real.goldenRatio_mul_fib_succ_add_fib j]
  have hf : Nat.fib (j + 1) ≠ 0 := (Nat.fib_pos.mpr (by omega)).ne'
  exact (Real.goldenRatio_irrational.mul_natCast hf).add_natCast _

/-- Separating the power of the golden ratio from a positive integer factor. -/
lemma sep (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) (m n : ℕ)
    (h : (p : ℝ) * Real.goldenRatio ^ m = (q : ℝ) * Real.goldenRatio ^ n) : m = n ∧ p = q := by
  have hgr : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    have hk : 0 < k := by omega
    have h' : (p : ℝ) = (q : ℝ) * Real.goldenRatio ^ k := by
      apply mul_right_cancel₀ (pow_ne_zero m hgr)
      rw [h]
      ring
    exact ((irr_pow k hk).natCast_mul hq).ne_nat p h'.symm
  · subst hmn
    refine ⟨rfl, ?_⟩
    have h' : (p : ℝ) = q := mul_right_cancel₀ (pow_ne_zero _ hgr) h
    exact_mod_cast h'
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
    have hk : 0 < k := by omega
    have h' : (q : ℝ) = (p : ℝ) * Real.goldenRatio ^ k := by
      apply mul_right_cancel₀ (pow_ne_zero n hgr)
      rw [← h]
      ring
    exact ((irr_pow k hk).natCast_mul hp).ne_nat q h'.symm

/-- The exponents of `2`, `3` and `5` in `2^a 3^b 5^c`. -/
lemma fac_eval (a b c : ℕ) :
    Nat.factorization (2 ^ a * 3 ^ b * 5 ^ c) 2 = a ∧
      Nat.factorization (2 ^ a * 3 ^ b * 5 ^ c) 3 = b ∧
        Nat.factorization (2 ^ a * 3 ^ b * 5 ^ c) 5 = c := by
  have h1 : 2 ^ a * 3 ^ b ≠ 0 := by positivity
  have h2 : 5 ^ c ≠ 0 := by positivity
  have h3 : 2 ^ a ≠ 0 := by positivity
  have h4 : 3 ^ b ≠ 0 := by positivity
  rw [Nat.factorization_mul h1 h2, Nat.factorization_mul h3 h4, Nat.factorization_pow,
    Nat.factorization_pow, Nat.factorization_pow, Nat.prime_two.factorization,
    Nat.prime_three.factorization, Nat.prime_five.factorization]
  simp

/-- Unique factorization for the numbers `2^x 3^y 5^z`. -/
lemma fact_eq {x y z x' y' z' : ℕ} (h : 2 ^ x * 3 ^ y * 5 ^ z = 2 ^ x' * 3 ^ y' * 5 ^ z') :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨a1, a2, a3⟩ := fac_eval x y z
  obtain ⟨b1, b2, b3⟩ := fac_eval x' y' z'
  rw [h] at a1 a2 a3
  exact ⟨a1.symm.trans b1, a2.symm.trans b2, a3.symm.trans b3⟩

end OMA.Proof_mo_253899_R1_H3

theorem OMA.solution : OMA.R_mo_253899_R1.H3 := by
  intro M N hM hN hMN
  have h4 : OMA.S_mo_253899.prod M ^ 4 = OMA.S_mo_253899.prod N ^ 4 := by rw [hMN]
  rw [OMA.Proof_mo_253899_R1_H3.pow_four_formula M hM,
    OMA.Proof_mo_253899_R1_H3.pow_four_formula N hN] at h4
  obtain ⟨he, hA⟩ :=
    OMA.Proof_mo_253899_R1_H3.sep _ _ (by positivity) (by positivity) _ _ h4
  obtain ⟨h2, h3, h5⟩ := OMA.Proof_mo_253899_R1_H3.fact_eq hA
  apply Multiset.ext'
  intro x
  by_cases hx : x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 10
  · rcases hx with rfl | rfl | rfl | rfl <;> omega
  · rw [Multiset.count_eq_zero.mpr (fun h => hx (hM x h)),
      Multiset.count_eq_zero.mpr (fun h => hx (hN x h))]
