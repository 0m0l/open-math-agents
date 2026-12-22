import OMAStatements.S_arxiv_2608_15219

open OMA.S_arxiv_2608_15219

namespace OMA.Arxiv260815219Proof

variable {q : ℂ}

theorem qPoch_succ (n : ℕ) : qPoch q (n + 1) = qPoch q n * (1 - q ^ (n + 1)) := by
  unfold qPoch; rw [Finset.prod_range_succ]

theorem one_sub_pow_ne (hq : ‖q‖ < 1) (j : ℕ) : 1 - q ^ (j + 1) ≠ 0 := by
  intro h
  have : q ^ (j + 1) = 1 := by linear_combination -h
  have h2 : ‖q ^ (j + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  rw [this, norm_one] at h2
  exact lt_irrefl _ h2

theorem qPoch_ne (hq : ‖q‖ < 1) (n : ℕ) : qPoch q n ≠ 0 := by
  unfold qPoch
  exact Finset.prod_ne_zero_iff.2 fun j _ => one_sub_pow_ne hq j

theorem qbinom_zero (n : ℕ) (hq : ‖q‖ < 1) : qbinom q n 0 = 1 := by
  unfold qbinom
  rw [if_pos (Nat.zero_le _), Nat.sub_zero]
  have : qPoch q 0 = 1 := by simp [qPoch]
  rw [this, one_mul, div_self (qPoch_ne hq n)]

theorem qbinom_self (n : ℕ) (hq : ‖q‖ < 1) : qbinom q n n = 1 := by
  unfold qbinom
  rw [if_pos le_rfl, Nat.sub_self]
  have : qPoch q 0 = 1 := by simp [qPoch]
  rw [this, mul_one, div_self (qPoch_ne hq n)]

theorem qbinom_gt {n k : ℕ} (h : n < k) : qbinom q n k = 0 := by
  unfold qbinom; rw [if_neg (by omega)]

/-- q-Pascal. -/
theorem pascal (hq : ‖q‖ < 1) (n k : ℕ) :
    qbinom q (n + 1) (k + 1) = qbinom q n k + q ^ (k + 1) * qbinom q n (k + 1) := by
  rcases lt_trichotomy (k + 1) (n + 1) with h | h | h
  · obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - (k + 1), by omega⟩
    unfold qbinom
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    rw [show k + 1 + j + 1 - (k + 1) = j + 1 by omega, show k + 1 + j - k = j + 1 by omega,
      show k + 1 + j - (k + 1) = j by omega]
    have h1 := qPoch_succ (q := q) (k + 1 + j)
    have h2 := qPoch_succ (q := q) k
    have h3 := qPoch_succ (q := q) j
    rw [h1, h2, h3]
    have a1 := qPoch_ne hq (k + 1 + j)
    have a2 := qPoch_ne hq k
    have a3 := qPoch_ne hq j
    have b2 := one_sub_pow_ne hq k
    have b3 := one_sub_pow_ne hq j
    field_simp
    ring
  · have hk : k = n := by omega
    subst hk
    rw [qbinom_self _ hq, qbinom_self _ hq, qbinom_gt (by omega)]
    ring
  · rw [qbinom_gt (by omega), qbinom_gt (by omega), qbinom_gt (by omega)]
    ring

/-- q-Vandermonde. -/
theorem vandermonde (hq : ‖q‖ < 1) (M N : ℕ) : ∀ m : ℕ,
    qbinom q (M + N) m = ∑ a ∈ Finset.range (m + 1),
      q ^ ((M - a) * (m - a)) * qbinom q M a * qbinom q N (m - a) := by
  induction M with
  | zero =>
    intro m
    rw [Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp [qbinom_zero _ hq]
    · intro a _
      rw [qbinom_gt (by omega)]
      ring
  | succ M ih =>
    intro m
    cases m with
    | zero =>
      simp [qbinom_zero _ hq]
    | succ m =>
      rw [show M + 1 + N = (M + N) + 1 by omega, pascal hq, ih m, ih (m + 1), Finset.mul_sum,
        Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1)]
      simp only [Nat.sub_zero, qbinom_zero _ hq, mul_one]
      have hsplit : ∀ a ∈ Finset.range (m + 1),
          q ^ ((M + 1 - (a + 1)) * (m + 1 - (a + 1))) * qbinom q (M + 1) (a + 1) *
            qbinom q N (m + 1 - (a + 1)) =
          q ^ ((M - a) * (m - a)) * qbinom q M a * qbinom q N (m - a) +
          q ^ (m + 1) * (q ^ ((M - (a + 1)) * (m + 1 - (a + 1))) * qbinom q M (a + 1) *
            qbinom q N (m + 1 - (a + 1))) := by
        intro a ha
        have ham : a ≤ m := by have := Finset.mem_range.1 ha; omega
        rw [pascal hq, show M + 1 - (a + 1) = M - a by omega, show m + 1 - (a + 1) = m - a by omega]
        by_cases haM : a + 1 ≤ M
        · obtain ⟨s, rfl⟩ : ∃ s, M = a + 1 + s := ⟨M - (a + 1), by omega⟩
          obtain ⟨t, rfl⟩ : ∃ t, m = a + t := ⟨m - a, by omega⟩
          rw [show a + 1 + s - a = s + 1 by omega, show a + t - a = t by omega,
            show a + 1 + s - (a + 1) = s by omega]
          ring
        · rw [qbinom_gt (by omega : M < a + 1)]
          ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have e0 : q ^ ((M + 1 - 0) * (m + 1 - 0)) = q ^ (m + 1) * q ^ ((M - 0) * (m + 1 - 0)) := by
        rw [← pow_add]; congr 1; simp only [Nat.sub_zero]; ring
      simp only [Nat.sub_zero] at e0
      rw [e0]
      ring

/-- Regrouping a double sum by the sum of the indices. -/
theorem regroup (R : ℕ) (T : ℕ → ℕ → ℂ) (hT : ∀ a b, (R < a ∨ R < b) → T a b = 0) :
    ∑ m ∈ Finset.range (2 * R + 1), ∑ a ∈ Finset.range (m + 1), T a (m - a) =
      ∑ a ∈ Finset.range (R + 1), ∑ b ∈ Finset.range (R + 1), T a b := by
  rw [← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (R + 1) ×ˢ Finset.range (R + 1))
    (t := Finset.range (2 * R + 1)) (g := fun p => p.1 + p.2)
    (fun p hp => by
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ T m]
  symm
  apply Finset.sum_subset
  · intro p hp
    simp only [Finset.mem_filter] at hp
    exact Finset.HasAntidiagonal.mem_antidiagonal.2 hp.2
  · intro p hp hp'
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hp'
    apply hT
    by_contra hc
    push Not at hc
    exact hp' ⟨by omega, by omega⟩ h1

end OMA.Arxiv260815219Proof

open OMA.Arxiv260815219Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15219.main := by
  intro q hq r
  let T : ℕ → ℕ → ℂ := fun a b =>
    q ^ ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (r : ℤ) ^ 2 + a * b - a * r) * qbinom q r a * qbinom q r b
  have hT : ∀ a b, (r < a ∨ r < b) → T a b = 0 := by
    intro a b h
    rcases h with h | h
    · simp only [T, qbinom_gt h, mul_zero, zero_mul]
    · simp only [T, qbinom_gt h, mul_zero]
  have hR := regroup r T hT
  simp only [T] at hR
  rw [← hR]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [two_mul, vandermonde hq r r m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ham : a ≤ m := by have := Finset.mem_range.1 ha; omega
  by_cases har : a ≤ r
  · by_cases hbr : m - a ≤ r
    · obtain ⟨b, rfl⟩ : ∃ b, m = a + b := ⟨m - a, by omega⟩
      rw [show a + b - a = b by omega]
      obtain ⟨s, rfl⟩ : ∃ s, r = a + s := ⟨r - a, by omega⟩
      rw [show a + s - a = s by omega]
      have e1 : ((a + s : ℕ) : ℤ) ^ 2 - (a + s : ℕ) * (a + b : ℕ) + ((a + b : ℕ) : ℤ) ^ 2 =
          ((((a + s) ^ 2 + (a + b) ^ 2 - (a + s) * (a + b) : ℕ)) : ℤ) := by
        rw [Nat.cast_sub (by nlinarith)]
        push_cast; ring
      have e2 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + ((a + s : ℕ) : ℤ) ^ 2 + a * b - a * (a + s : ℕ) =
          (((a ^ 2 + b ^ 2 + (a + s) * s + a * b : ℕ)) : ℤ) := by
        push_cast; ring
      rw [e1, e2, zpow_natCast, zpow_natCast]
      have e3 : (a + s) ^ 2 + (a + b) ^ 2 - (a + s) * (a + b) + s * b =
          a ^ 2 + b ^ 2 + (a + s) * s + a * b := by
        zify [show (a + s) * (a + b) ≤ (a + s) ^ 2 + (a + b) ^ 2 by nlinarith]
        ring
      rw [← e3, pow_add]
      ring
    · rw [qbinom_gt (by omega : r < m - a)]
      ring
  · rw [qbinom_gt (by omega : r < a)]
    ring
