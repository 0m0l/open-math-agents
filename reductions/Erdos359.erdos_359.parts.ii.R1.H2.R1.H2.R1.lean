import OMAReductions.R_Erdos359_erdos_359_parts_ii_R1_H2_R1

/-!
A sparse growth criterion for the MacMahon sequence.
At each sufficiently large index we ask for just one later index in a
bounded range of dilations where the normalized value retains at least
half its size. The dilation may vary from step to step. A chain of t such
steps costs a factor 2^t, while its indices grow by at least L^t.
-/

namespace OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R1_H2_R1

/-- Interpolation along a chain, including the final incomplete step. -/
def H1 : Prop :=
  ∀ (A : ℕ → ℕ) (L M K : ℕ), Monotone A → 1 < L →
    (∀ n ≥ K, ∃ m : ℕ, L * n ≤ m ∧ m ≤ M * n ∧ A n * m ≤ 2 * A m * n) →
    ∀ k ≥ K, 0 < k → ∀ j ≥ k, ∃ t : ℕ, L ^ t * k ≤ j ∧
      A k * j ≤ (A j * k) * (M * 2 ^ t)

/-- The remaining sequence-specific problem asks for a single witness
in each multiplicative interval, with a uniform factor of two. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ L : ℕ, 1 < L →
    ∃ M K : ℕ, ∀ n ≥ K, ∃ m : ℕ, L * n ≤ m ∧ m ≤ M * n ∧
      A n * m ≤ 2 * A m * n

theorem interpolation : H1 := by
  intro A L M K hmono hL step k hk hp j hj
  induction d : j - k using Nat.strong_induction_on generalizing k with
  | h d ih =>
    obtain ⟨m, hlo, hhi, hg⟩ := step k hk
    have hkm : k < m := lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_right hL hp) hlo
    by_cases hm : m ≤ j
    · obtain ⟨t, ht, hb⟩ := ih (j - m) (by omega) m (by omega) (by omega) hm rfl
      refine ⟨t + 1, ?_, ?_⟩
      · rw [pow_succ, mul_assoc]
        exact (Nat.mul_le_mul_left _ hlo).trans ht
      apply le_of_mul_le_mul_right _ (show 0 < m by omega)
      calc
        A k * j * m = A k * m * j := by ring
        _ ≤ 2 * A m * k * j := Nat.mul_le_mul_right _ hg
        _ = 2 * k * (A m * j) := by ring
        _ ≤ 2 * k * (A j * m * (M * 2 ^ t)) := Nat.mul_le_mul_left _ hb
        _ = _ := by rw [pow_succ]; ring
    · refine ⟨0, by simpa using hj, ?_⟩
      calc
        A k * j ≤ A j * (M * k) := Nat.mul_le_mul (hmono hj) (by omega)
        _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R1.H2 := by
  intro chain growth A hA r hr
  let p := 4 * r
  let L := 2 ^ (p * 2)
  have hL : 1 < L := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by unfold p; omega)
  obtain ⟨M, K, step⟩ := growth A hA L hL
  refine ⟨max K (16 * (M ^ p) ^ 2 + 1), ?_⟩
  intro k hk j hkj hj
  have hp : 0 < k := by omega
  obtain ⟨t, ht, hb⟩ := chain A L M K hA.2.1.monotone hL step k (by omega) hp j hkj
  have ht' : L ^ t ≤ 16 * k := by
    apply le_of_mul_le_mul_right _ hp
    exact ht.trans (hj.trans (by ring_nf; exact le_rfl))
  have cost : (M * 2 ^ t) ^ p ≤ k := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    calc
      ((M * 2 ^ t) ^ p) ^ 2 = (M ^ p) ^ 2 * L ^ t := by
        unfold L
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        ring_nf
      _ ≤ (M ^ p) ^ 2 * (16 * k) := Nat.mul_le_mul_left _ ht'
      _ = 16 * (M ^ p) ^ 2 * k := by ring
      _ ≤ k * k := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_two k).symm
  change A k ^ p * j ^ p ≤ A j ^ p * k ^ (p + 1)
  rw [← mul_pow, pow_succ, ← mul_assoc, ← mul_pow]
  exact (Nat.pow_le_pow_left hb p).trans (by rw [mul_pow (A j * k)]; exact Nat.mul_le_mul_left _ cost)

end OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R1_H2_R1
