import OMAStatements.S_oeis_a066437

/-!
# Arithmetic restrictions on a least unbounded A066437 seed

If the two-step map does not strictly increase a least unbounded seed, its
orbit is bounded. A twice-odd seed has the same tail as its odd half.
A divisor-sum/totient inequality further forces a new prime in its totient.
Source: https://oeis.org/A066437
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a066437_R1

open OMA.S_oeis_a066437

private theorem ratio_cross {a b : ℕ} (hs : b.primeFactors ⊆ a.primeFactors) :
    a.totient * b ≤ b.totient * a := by
  have hp : ∏ p ∈ a.primeFactors, (1 - (p : ℚ)⁻¹) ≤
      ∏ p ∈ b.primeFactors, (1 - (p : ℚ)⁻¹) := by
    refine Finset.prod_le_prod_of_subset_of_le_one hs ?_ ?_
    · intro p h
      have h1 : (1 : ℚ) ≤ (p : ℚ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt.le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
    · intro p _ _
      exact sub_le_self _ (by positivity)
  have q : (a.totient : ℚ) * b ≤ (b.totient : ℚ) * a := by
    rw [Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors]
    calc
      (a : ℚ) * _ * b = ((a : ℚ) * b) * _ := by ring
      _ ≤ ((a : ℚ) * b) * _ := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (b : ℚ) * _ * a := by ring
  exact_mod_cast q

private theorem sigma_totient_lt (m : ℕ) (hm : 1 < m) :
    ArithmeticFunction.sigma 1 m * m.totient < m*m := by
  rw [ArithmeticFunction.sigma_one_apply, Finset.sum_mul]
  have hsum : (∑ d ∈ m.divisors, d*m.totient) <
      ∑ d ∈ m.divisors, m*d.totient := by
    apply Finset.sum_lt_sum
    · intro d hd
      have sub := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (show m ≠ 0 by omega)
      simpa only [mul_comm] using ratio_cross sub
    · refine ⟨1, Nat.one_mem_divisors.mpr (by omega), ?_⟩
      simpa using Nat.totient_lt m hm
  rwa [← Finset.mul_sum, Nat.sum_totient] at hsum

private def step (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n.totient

private theorem pair (n k : ℕ) : tug n (k+2) = tug (step n) k := by
  induction k with
  | zero => simp [step, tug]
  | succ k ih =>
    have he : Even (k+3) ↔ Even (k+1) := by simp only [even_iff_two_dvd]; omega
    change (if Even (k+3) then ArithmeticFunction.sigma 1 (tug n (k+2))
      else (tug n (k+2)).totient) =
      (if Even (k+1) then ArithmeticFunction.sigma 1 (tug (step n) k)
      else (tug (step n) k).totient)
    simp only [he, ih]

private theorem tail {n m : ℕ} (he : n.totient = m.totient) (k : ℕ) :
    tug n (k+1) = tug m (k+1) := by
  induction k with
  | zero => simpa [tug] using he
  | succ k ih =>
    change (if Even (k+2) then ArithmeticFunction.sigma 1 (tug n (k+1))
      else (tug n (k+1)).totient) =
      (if Even (k+2) then ArithmeticFunction.sigma 1 (tug m (k+1))
      else (tug m (k+1)).totient)
    rw [ih]

private theorem fixed {n : ℕ} (he : step n = n) (k : ℕ) :
    tug n k ≤ max n n.totient := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k
    · exact le_max_left _ _
    rcases k with _ | k
    · simpa [tug] using (le_max_right n n.totient)
    rw [show k+1+1 = k+2 by omega, pair, he]
    exact ih k (by omega)

private theorem lift_bound {n : ℕ}
    (h : ∃ B : ℕ, ∀ k : ℕ, 1 ≤ k → tug (step n) k ≤ B) :
    ∃ B : ℕ, ∀ k : ℕ, 1 ≤ k → tug n k ≤ B := by
  obtain ⟨B,hB⟩ := h
  refine ⟨max (max n.totient (step n)) B, ?_⟩
  intro k hk
  rcases k with _ | k
  · omega
  rcases k with _ | k
  · simpa [tug] using (le_trans (le_max_left n.totient (step n))
      (le_max_left (max n.totient (step n)) B))
  rw [show k+1+1 = k+2 by omega, pair]
  by_cases h0 : k=0
  · subst k
    exact le_trans (le_max_right n.totient (step n)) (le_max_left _ _)
  · exact le_trans (hB _ (by omega)) (le_max_right _ _)

private theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  have ht := Nat.totient_pos.mpr hn
  change 0 < ArithmeticFunction.sigma 1 n.totient
  rw [ArithmeticFunction.sigma_one_apply]
  exact lt_of_lt_of_le (by decide : 0 < 1)
    (Finset.single_le_sum (fun i _ => Nat.zero_le i) (Nat.one_mem_divisors.mpr ht.ne'))

/-- Odd seeds that grow and acquire a new prime in the totient. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n →
  n < ArithmeticFunction.sigma 1 n.totient →
  ¬ n.totient.primeFactors ⊆ n.primeFactors →
  ∃ B : ℕ, ∀ k : ℕ, 1 ≤ k → tug n k ≤ B

/-- The even seeds not eliminated by the equal-totient or arithmetic tests. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → 4 ∣ n →
  n < ArithmeticFunction.sigma 1 n.totient →
  ¬ n.totient.primeFactors ⊆ n.primeFactors →
  ∃ B : ℕ, ∀ k : ℕ, 1 ≤ k → tug n k ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066437.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases lt_trichotomy (step n) n with hl | he | hg
    · exact lift_bound (ih _ hl (step_pos (by omega)))
    · exact ⟨_, fun k _ => fixed he k⟩
    have hr : ¬ n.totient.primeFactors ⊆ n.primeFactors := by
      intro sub
      have r := ratio_cross sub
      have hm : 1 < n.totient := by
        have hp := Nat.totient_pos.mpr (show 0 < n by omega)
        by_contra! no
        have eq : n.totient = 1 := by omega
        have hs : step n = 1 := by simp [step, eq]
        omega
      have u := sigma_totient_lt n.totient hm
      have v := Nat.mul_lt_mul_of_pos_right hg (Nat.totient_pos.mpr (by omega : 0 < n.totient))
      rw [mul_comm n] at v
      exact (not_lt_of_ge r) (lt_trans v u)
    by_cases ho : Odd n
    · exact h1 n hn ho hg hr
    by_cases hd : 4 ∣ n
    · exact h2 n hn hd hg hr
    have ev : 2 ∣ n := by
      simp only [Nat.odd_iff] at ho
      omega
    have eq : n = 2 * (n/2) := by omega
    have ho' : Odd (n/2) := by
      rw [Nat.odd_iff]
      omega
    have tot : n.totient = (n/2).totient := by
      conv_lhs => rw [eq]
      exact Nat.totient_two_mul_of_odd ho'
    obtain ⟨B,hB⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨B, ?_⟩
    intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (tail tot j).le.trans (hB _ (by omega))

end OMA.R_oeis_a066437_R1
