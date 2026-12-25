import OMAReductions.R_Erdos236_erdos_236_R2

namespace OMA.R_Erdos236_erdos_236_R2_H2_R1

open Finset Filter

/-- Delete the left endpoint of each pair at distance at most K.
The remaining points support disjoint intervals of length K. -/
def H1 : Prop :=
  ∀ (L K : ℕ) (A : Finset ℕ), A ⊆ range (L + 1) →
    K * A.card ≤ L + K +
      ∑ i ∈ range K, K * (A.filter fun k => k + (i + 1) ∈ A).card

/-- For each fixed positive shift, simultaneous primality at both
exponents has zero density. -/
def H2 : Prop :=
  ∀ i C : ℕ, ∀ᶠ n : ℕ in atTop,
    C * ((range (Nat.log 2 n + 1)).filter fun k =>
      Nat.Prime (n - 2 ^ k) ∧ Nat.Prime (n - 2 ^ (k + (i + 1)))).card ≤ Nat.log 2 n

theorem main : H1 → H2 → OMA.R_Erdos236_erdos_236_R2.H2 := by
  intro pack pairs M
  let K := 3 * M + 1
  have hk : 0 < K := by unfold K; omega
  apply eventually_atTop.1
  have hp := (eventually_all_finset (range K)).2
    (fun i _ => pairs i (K * K))
  filter_upwards [hp, eventually_ge_atTop (2 ^ K)] with n hn hlarge
  let L := Nat.log 2 n
  have hL : K ≤ L := Nat.le_log_of_pow_le (by decide) hlarge
  let A := (range (L + 1)).filter fun k => Nat.Prime (n - 2 ^ k)
  have hf : Erdos236.f n = A.card := by
    unfold Erdos236.f
    rw [Nat.log2_eq_log_two, ← List.toFinset_card_of_nodup
      (List.nodup_range.filter _)]
    apply congrArg Finset.card
    ext k
    simp [A, L]
  let B := fun i : ℕ => A.filter fun k => k + (i + 1) ∈ A
  have hs : (∑ i ∈ range K, K * (B i).card) ≤ L := by
    apply le_of_mul_le_mul_left _ hk
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _i ∈ range K, L := by
        apply sum_le_sum
        intro i hi
        rw [← mul_assoc]
        refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (hn i hi)
        intro k h
        simp only [B, A, mem_filter] at h ⊢
        exact ⟨h.1.1, h.1.2, h.2.2⟩
      _ = K * L := by simp
  have ha := pack L K A (filter_subset _ _)
  change K * A.card ≤ L + K + ∑ i ∈ range K, K * (B i).card at ha
  rw [hf]
  change M * A.card ≤ L
  rw [show K * A.card = 3 * (M * A.card) + A.card by
    unfold K
    rw [add_mul, mul_assoc, one_mul]] at ha
  omega

end OMA.R_Erdos236_erdos_236_R2_H2_R1
