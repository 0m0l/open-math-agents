import OMAReductions.R_Erdos396_erdos_396_R47

namespace OMA.R_Erdos396_erdos_396_R47_H2_R1

open Finset

/-- Each power contributes at most one multiple beyond the baseline from k!. -/
def H1 : Prop :=
  ∀ a k d : ℕ, 0 < d → (a + (k + 1)) / d ≤ a / d + k / d + 1

theorem floor_bound : H1 := by
  intro a k d hd
  rw [Nat.add_div hd, Nat.succ_div]
  by_cases h : d ∣ k + 1
  · have hm := Nat.mod_eq_zero_of_dvd h
    have ha := Nat.mod_lt a hd
    simp [h, hm, if_neg (not_le.mpr ha), Nat.add_assoc]
  · simp [h]
    split <;> omega

/-- A first-moment sieve on blocks with all prime factors at most y.
The sum counts a block once for each deficient prime. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ X y : ℕ,
    let S := (Ioc (k + X) (k + 2 * X)).filter fun n =>
      ∀ p ∈ (n.descFactorial (k + 1)).primeFactors, p ≤ y
    (∑ p ∈ (range (y + 1)).filter Nat.Prime,
      (S.filter fun n => (((Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
    p ^ i ≤ n % p ^ i + n % p ^ i).card) < (∑ i ∈ Ico 1 (Nat.log p n + 1), (n / p ^ i - (n - (k + 1)) / p ^ i))).card) < S.card

theorem block_count (k n p : ℕ) (hk : k < n) (hp : p.Prime) :
    (n.descFactorial (k + 1)).factorization p = (∑ i ∈ Ico 1 (Nat.log p n + 1), (n / p ^ i - (n - (k + 1)) / p ^ i)) := by
  have he := congrArg (fun m : ℕ => m.factorization p) (Nat.factorial_mul_descFactorial hk)
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _)
    (Nat.descFactorial_pos.mpr hk).ne', Finsupp.add_apply,
    Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p n)),
    Nat.factorization_factorial hp ((Nat.log_mono_right (Nat.sub_le n (k+1))).trans_lt
      (Nat.lt_succ_self (Nat.log p n)))] at he
  apply Nat.add_left_cancel (n := ∑ i ∈ Ico 1 (Nat.log p n + 1), (n - (k+1)) / p ^ i)
  rw [he, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => (Nat.add_sub_of_le
    (Nat.div_le_div_right (Nat.sub_le n (k+1)))).symm

theorem excess (h : H1) (k n p : ℕ) (hk : k < n) (hp : p.Prime) :
    p ^ ((∑ i ∈ Ico 1 (Nat.log p n + 1), (n / p ^ i - (n - (k + 1)) / p ^ i)) - k.factorial.factorization p) ≤ n := by
  apply Nat.pow_le_of_le_log (by omega : n ≠ 0)
  apply Nat.sub_le_iff_le_add.mpr
  rw [Nat.factorization_factorial hp ((Nat.log_mono_right hk.le).trans_lt
    (Nat.lt_succ_self (Nat.log p n)))]
  calc
    _ ≤ ∑ i ∈ Ico 1 (Nat.log p n + 1), (1 + k / p ^ i) := by
      apply sum_le_sum
      intro i _
      have hb := h (n - (k + 1)) k (p ^ i) (pow_pos hp.pos _)
      rw [Nat.sub_add_cancel hk] at hb
      apply Nat.sub_le_iff_le_add.mpr
      exact hb.trans_eq (by ac_rfl)
    _ = _ := by simp [sum_add_distrib]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R47.H2 := by
  intro h hs k
  obtain ⟨X, y, hsieve⟩ := hs k
  let S := (Ioc (k + X) (k + 2 * X)).filter fun n =>
    ∀ p ∈ (n.descFactorial (k + 1)).primeFactors, p ≤ y
  let P := (range (y + 1)).filter Nat.Prime
  let B := fun p => S.filter fun n => (((Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
    p ^ i ≤ n % p ^ i + n % p ^ i).card) < (∑ i ∈ Ico 1 (Nat.log p n + 1), (n / p ^ i - (n - (k + 1)) / p ^ i))
  have hc : (P.biUnion B).card < S.card := lt_of_le_of_lt card_biUnion_le hsieve
  obtain ⟨n, hn, hout⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨hi, smooth⟩ := mem_filter.mp hn
  have hk : k < n := lt_of_le_of_lt (Nat.le_add_right k X) (mem_Ioc.mp hi).1
  refine ⟨n, hk, ?_⟩
  intro p hp hd
  have hy := smooth p (Nat.mem_primeFactors.mpr
    ⟨hp, hd, (Nat.descFactorial_pos.mpr hk).ne'⟩)
  rw [block_count k n p hk hp]
  refine ⟨excess h k n p hk hp, ?_⟩
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  change (∑ i ∈ Ico 1 (Nat.log p n + 1), (n / p ^ i - (n - (k + 1)) / p ^ i)) ≤ (((Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
    p ^ i ≤ n % p ^ i + n % p ^ i).card)
  by_contra! hb
  exact hout (mem_biUnion.mpr ⟨p, mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hy), hp⟩, mem_filter.mpr ⟨hn, hb⟩⟩)

end OMA.R_Erdos396_erdos_396_R47_H2_R1
