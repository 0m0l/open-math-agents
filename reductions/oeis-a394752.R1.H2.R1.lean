import OMAReductions.R_oeis_a394752_R1

/-!
# Reduction of OEIS A394752.R1.H2

Eliminates all odd `n ≥ 287` unconditionally inside `main` (via the symmetric split
`a = b = (n - 1) / 2`, `k = 1`, which gives `G a ^^^ G a = 0 ∈ options n`, hence `G n ≠ 0`)
and reduces the remaining even positions `n ≥ 288` at Flammenkamp's last rare index `R = 8024`:

1. `H1`: finite decidable check for even `n ∈ [288, 8024]`.
2. `H2`: constructive equal-nimber opposite-parity split witness for every even `n ≥ 8026`.
-/

namespace OMA.R_oeis_a394752_R1_H2_R1

open OMA.S_oeis_a394752

private lemma ne_zero_of_split {n a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hk : k = 1 ∨ k = 3) (heq : a + b + k = n) (hg : G a = G b) : G n ≠ 0 := by
  intro h0
  rw [G] at h0
  unfold mex at h0
  rw [Nat.find_eq_zero] at h0
  apply h0
  rw [Finset.mem_image]
  refine ⟨(k, a), ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_range]
    exact ⟨⟨hk, by omega⟩, ha, by omega⟩
  · have ha_lt : a < n := by omega
    have hb_lt : b < n := by omega
    have hsub : n - k - a = b := by omega
    dsimp only
    rw [hsub]
    simp only [ha_lt, hb_lt, ↓reduceIte, hg, Nat.xor_self]

/-- Finite even prefix up to the last known rare index R = 8024 (parity mask 91 / 347). -/
def H1 : Prop :=
  ∀ n : ℕ, 288 ≤ n → n ≤ 8024 → n % 2 = 0 → G n ≠ 0

/-- Infinite even tail: existence of an equal-nimber opposite-parity split. -/
def H2 : Prop :=
  ∀ n : ℕ, 8026 ≤ n → n % 2 = 0 →
    ∃ a b k : ℕ, 0 < a ∧ 0 < b ∧ (k = 1 ∨ k = 3) ∧ a + b + k = n ∧ G a = G b

theorem main : H1 → H2 → OMA.R_oeis_a394752_R1.H2 := by
  intro h1 h2 n hn
  by_cases hodd : n % 2 = 1
  · exact ne_zero_of_split (a := (n - 1) / 2) (b := (n - 1) / 2) (k := 1)
      (by omega) (by omega) (Or.inl rfl) (by omega) rfl
  · have heven : n % 2 = 0 := by omega
    by_cases hle : n ≤ 8024
    · exact h1 n (by omega) hle heven
    · obtain ⟨a, b, k, ha, hb, hk, heq, hg⟩ := h2 n (by omega) heven
      exact ne_zero_of_split ha hb hk heq hg

end OMA.R_oeis_a394752_R1_H2_R1
