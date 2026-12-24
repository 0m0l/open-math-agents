import OMAReductions.R_oeis_a072342_R1

-- Reduction oeis-a072342.R1.H2.R2 of step oeis-a072342.R1.H2
-- Credit: @theopavlove

namespace OMA.R_oeis_a072342_R1_H2_R2

open OMA.S_oeis_a072342 Finset ArithmeticFunction

/-- A lower bound for the von Mangoldt mass in the progression 1 mod m.
This is the analytic step, with no decimal digit conditions. -/
def H1 : Prop := ∀ m : ℕ, 0 < m →
  let N := max 3001 (m / 10)
  (Nat.sqrt N : ℝ) * Real.log (↑(N*m+1 : ℕ) : ℝ) <
    ∑ k ∈ Icc 1 N, vonMangoldt (k*m+1)

/-- A sparsity estimate for proper powers. The bases need not be prime.
For a fixed exponent e one can count roots of b^e = 1 modulo m up to
(mN+1)^(1/e). Count indices, not representations, to avoid duplicates. -/
def H2 : Prop := ∀ m : ℕ, 0 < m →
  let N := max 3001 (m / 10)
  ∀ t : Finset ℕ, (∀ k ∈ t, 1 ≤ k ∧ k ≤ N ∧ ∃ b e : ℕ, 2 ≤ b ∧ 2 ≤ e ∧ b^e = k*m+1) →
    t.card ≤ 2 * Nat.sqrt N

lemma rev_bounds {n : ℕ} (hn : 0 < n) : 0 < reverseDigits n ∧ reverseDigits n < 10 * n := by
  unfold reverseDigits
  have hb : 1 < (10 : ℕ) := by decide
  constructor
  · apply lt_of_lt_of_le _ (Nat.sum_le_ofDigits _ hb.le)
    rw [List.sum_reverse]
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hn.ne'))
      (List.le_sum_of_mem (List.getLast_mem _))
  · have h := Nat.ofDigits_lt_base_pow_length (l := (Nat.digits 10 n).reverse) hb
      (fun _ hx => Nat.digits_lt_base hb (List.mem_reverse.mp hx))
    rw [List.length_reverse] at h
    exact h.trans_le (Nat.base_pow_length_digits_le 10 n hb hn.ne')

-- A proper prime power contributes only half the usual pointwise bound.
lemma half_weight {a X : ℕ} (hap : IsPrimePow a) (ha : ¬ a.Prime) (hle : a ≤ X) :
    vonMangoldt a ≤ Real.log (X : ℝ) / 2 := by
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff a).mp hap
  have he2 : 2 ≤ e := by
    by_contra! h
    have : e = 1 := by omega
    exact ha (by simpa [this] using hp)
  rw [vonMangoldt_apply_pow he.ne', vonMangoldt_apply_prime hp]
  have hs : p^2 ≤ X := (Nat.pow_le_pow_right hp.pos he2).trans hle
  have hp0 := hp.pos
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (p : ℝ)^2)
    (show (p : ℝ)^2 ≤ (X : ℝ) by exact_mod_cast hs)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a072342_R1.H2 := by
  intro hmass hcount n hn
  obtain ⟨hm, hrev⟩ := rev_bounds (n := n) (by omega)
  let m := reverseDigits n
  let N := max 3001 (m / 10)
  have hN : N ≤ n := by unfold N m; omega
  let t := (Icc 1 N).filter fun k => IsPrimePow (k*m+1)
  by_contra h
  have hnp (k : ℕ) (hk : k ≤ N) : ¬ (k*m+1).Prime := fun hp => h ⟨k, hk.trans hN, hp⟩
  have hcard : t.card ≤ 2 * Nat.sqrt N := by
    apply hcount m hm t
    intro k hk
    obtain ⟨hi, hpow⟩ := mem_filter.mp hk
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
    obtain ⟨p, e, hp, he, heq⟩ := (isPrimePow_nat_iff _).mp hpow
    refine ⟨hlo, hhi, p, e, hp.two_le, ?_, heq⟩
    by_contra! hlt
    have he1 : e = 1 := by omega
    exact hnp k hhi (by rw [← heq, he1, pow_one]; exact hp)
  let L := Real.log (↑(N*m+1 : ℕ) : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Nat.succ_pos (N*m))
  apply (not_le_of_gt (hmass m hm))
  calc
    ∑ k ∈ Icc 1 N, vonMangoldt (k*m+1) = ∑ k ∈ t, vonMangoldt (k*m+1) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro k hk hkt
      exact vonMangoldt_eq_zero_iff.mpr fun hp => hkt (mem_filter.mpr ⟨hk, hp⟩)
    _ ≤ ∑ _k ∈ t, L / 2 := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hi, hp⟩ := mem_filter.mp hk
      have hle := (mem_Icc.mp hi).2
      exact half_weight hp (hnp k hle) (Nat.add_le_add_right (Nat.mul_le_mul_right m hle) 1)
    _ = (t.card : ℝ) * (L / 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Nat.sqrt N : ℝ)) * (L / 2) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (Nat.sqrt N : ℝ) * L := by ring

end OMA.R_oeis_a072342_R1_H2_R2
