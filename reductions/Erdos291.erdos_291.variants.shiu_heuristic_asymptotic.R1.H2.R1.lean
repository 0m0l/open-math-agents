import OMAReductions.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1

namespace OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1_H2_R1

/-- Count survivors of the prime-power tests at dyadic endpoints. -/
def H1 : Prop :=
  ∃ A B K : ℕ, ∀ k ≥ K,
    let S := (Finset.Icc 1 (2 ^ k)).filter (fun n : ℕ =>
    ∀ p ∈ Finset.Icc 1 n, p.Prime → p * p ≤ n →
      ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (n / p ^ Nat.log p n).factorial / i)
    2 ^ k ≤ A * k * S.card ∧ k * S.card ≤ B * 2 ^ k

/-- A fixed positive fraction survives the remaining quotient tests. -/
def H2 : Prop :=
  ∃ D K : ℕ, ∀ k ≥ K,
    let S := (Finset.Icc 1 (2 ^ k)).filter (fun n : ℕ =>
    ∀ p ∈ Finset.Icc 1 n, p.Prime → p * p ≤ n →
      ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (n / p ^ Nat.log p n).factorial / i)
    S.card ≤ D * (S.filter (fun n : ℕ =>
    ∀ p ∈ Finset.Icc 1 n, p.Prime → n < p * p → 2 * p ≤ n →
      ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p), (n / p).factorial / i)).card

/-- Beyond n/2 the leading digit is one, so no obstruction is possible. -/
def H3 : Prop :=
  ∀ n p : ℕ, p.Prime → p ≤ n → n < 2 * p →
    ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (n / p ^ Nat.log p n).factorial / i

theorem main : H1 → H2 → H3 → OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1.H2 := by
  rintro ⟨A, B, K, h⟩ ⟨D, J, r⟩ last
  let S := (fun n : ℕ =>
    ∀ p ∈ Finset.Icc 1 n, p.Prime → p * p ≤ n →
      ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (n / p ^ Nat.log p n).factorial / i)
  let T := (fun n : ℕ =>
    ∀ p ∈ Finset.Icc 1 n, p.Prime → n < p * p → 2 * p ≤ n →
      ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p), (n / p).factorial / i)
  let G := (fun n : ℕ =>
    ∀ p ∈ Finset.Icc 1 n, p.Prime →
      ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (n / p ^ Nat.log p n).factorial / i)
  let count := fun (x : ℕ) => ((Finset.Icc 1 x).filter G).card
  have combine (n : ℕ) (s : S n) (t : T n) : G n := by
    intro p hp prime
    rcases le_or_gt (p * p) n with a | a
    · exact s p hp prime a
    rcases le_or_gt (2 * p) n with b | b
    · rw [Nat.log_eq_one_iff'.mpr ⟨(Finset.mem_Icc.mp hp).2, a⟩, pow_one]
      exact t p hp prime a b
    exact last n p prime (Finset.mem_Icc.mp hp).2 b
  refine ⟨2 * A * D + 1, 2 * B + 1, 2 ^ max K J, by omega, by omega, ?_⟩
  intro x hx
  let k := Nat.log 2 x
  have hk : max K J ≤ k := Nat.le_log_of_pow_le (by decide) hx
  have lo := Nat.pow_log_le_self 2 (show x ≠ 0 from ne_of_gt
    (lt_of_lt_of_le (by positivity) hx))
  have hi : x ≤ 2 ^ (k + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le
  change 2 ^ k ≤ x at lo
  change x ≤ (2 * A * D + 1) * k * count x ∧ k * count x ≤ (2 * B + 1) * x
  constructor
  · have sub : (((Finset.Icc 1 (2 ^ k)).filter S).filter T).card ≤ count x := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hn
      obtain ⟨hi', hs'⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.Icc_subset_Icc le_rfl lo hi', combine n hs' ht⟩
    calc
      x ≤ 2 ^ (k + 1) := hi
      _ = 2 * 2 ^ k := by ring
      _ ≤ 2 * (A * k * ((Finset.Icc 1 (2 ^ k)).filter S).card) :=
        Nat.mul_le_mul_left _ (h k ((le_max_left K J).trans hk)).1
      _ ≤ 2 * (A * k * (D * count x)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        ((r k ((le_max_right K J).trans hk)).trans (Nat.mul_le_mul_left D sub)))
      _ = 2 * A * D * k * count x := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · have sub : count x ≤ ((Finset.Icc 1 (2 ^ (k + 1))).filter S).card := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨i, g⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.Icc_subset_Icc le_rfl hi i, fun p hp pr _ => g p hp pr⟩
    calc
      k * count x ≤ (k + 1) * ((Finset.Icc 1 (2 ^ (k + 1))).filter S).card :=
        Nat.mul_le_mul (Nat.le_succ _) sub
      _ ≤ B * 2 ^ (k + 1) := (h (k + 1) (by omega)).2
      _ = 2 * B * 2 ^ k := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) lo

end OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1_H2_R1
