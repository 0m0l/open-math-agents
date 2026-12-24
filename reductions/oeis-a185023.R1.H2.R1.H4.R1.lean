import OMAReductions.R_oeis_a185023_R1_H2_R1

-- Reduction oeis-a185023.R1.H2.R1.H4.R1 of step oeis-a185023.R1.H2.R1.H4
-- Credit: @gabrielmontufar

namespace OMA.R_oeis_a185023_R1_H2_R1_H4_R1

open Finset
open OMA.S_oeis_a185023 (f)

/-!
Peel off all starting residues certified by some prefix of length at most 48.
The branch words are uniform on residues modulo 3^48. The integer recursion
that keeps a word only while 1025^s >= 3^k * 256^s leaves
296987465648191832064 of 79766443076872509863361 words. Both remaining
hypotheses concern these long prefixes, in their respective modulo-eight lanes.
-/

/-- The late prefixes in the first of the two modulo-eight lanes. -/
def H1 : Prop :=
  ∀ n : ℕ, 256 ≤ n → n % 8 = 3 → n % 3 ≠ 0 →
    Function.Injective (fun i : ℕ => f^[i] n) →
    n % 9 ∉ ([2, 7] : List ℕ) →
    n % 27 ∉ ([5, 8, 19, 22] : List ℕ) →
    n % 81 ∉ ([4, 14, 26, 37, 44, 55, 67, 77] : List ℕ) →
    (∀ k : ℕ, 0 < k → k ≤ 48 →
      let s := ∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1
      3 ^ k * 256 ^ s ≤ 1025 ^ s) →
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s

/-- The late prefixes in the second of the two modulo-eight lanes. -/
def H2 : Prop :=
  ∀ n : ℕ, 256 ≤ n → n % 8 = 5 → n % 3 ≠ 0 →
    Function.Injective (fun i : ℕ => f^[i] n) →
    n % 9 ∉ ([2, 7] : List ℕ) →
    n % 27 ∉ ([5, 8, 19, 22] : List ℕ) →
    n % 81 ∉ ([4, 14, 26, 37, 44, 55, 67, 77] : List ℕ) →
    (∀ k : ℕ, 0 < k → k ≤ 48 →
      let s := ∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1
      3 ^ k * 256 ^ s ≤ 1025 ^ s) →
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s

private theorem prefix_certificate (n k s : ℕ) (hn : 256 ≤ n)
    (hgood : 1025 ^ s < 3 ^ k * 256 ^ s) :
    (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  have hval : 256 * (4 * n + 1) ≤ 1025 * n := by omega
  have hp := Nat.pow_le_pow_left hval s
  rw [mul_pow, mul_pow] at hp
  apply Nat.lt_of_mul_lt_mul_left
  calc
    256 ^ s * (4 * n + 1) ^ s ≤ 1025 ^ s * n ^ s := hp
    _ < (3 ^ k * 256 ^ s) * n ^ s :=
      Nat.mul_lt_mul_of_pos_right hgood (Nat.pow_pos (by omega : 0 < n))
    _ = 256 ^ s * (3 ^ k * n ^ s) := by ac_rfl

theorem main : H1 → H2 → OMA.R_oeis_a185023_R1_H2_R1.H4 := by
  intro h1 h2 n hn h8 h3 hinj h9 h27 h81
  by_cases hshort : ∃ k : ℕ, 0 < k ∧ k ≤ 48 ∧
      let s := ∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1
      1025 ^ s < 3 ^ k * 256 ^ s
  · obtain ⟨k, hk, _, hcert⟩ := hshort
    exact ⟨k, hk, prefix_certificate _ _ _ hn hcert⟩
  · have hlate (k : ℕ) (hk : 0 < k) (hk48 : k ≤ 48) :
        let s := ∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1
        3 ^ k * 256 ^ s ≤ 1025 ^ s := by
      dsimp only
      exact le_of_not_gt fun h => hshort ⟨k, hk, hk48, h⟩
    rcases h8 with h8 | h8
    · exact h1 n hn h8 h3 hinj h9 h27 h81 hlate
    · exact h2 n hn h8 h3 hinj h9 h27 h81 hlate

end OMA.R_oeis_a185023_R1_H2_R1_H4_R1
