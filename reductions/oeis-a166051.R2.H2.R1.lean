import OMAReductions.R_oeis_a166051_R2

-- Credit: @MBimrose

/-!
# Removing the `k ≡ 5 (mod 24)` subcase from `oeis-a166051.R2.H2`

In the class `k ≡ 5 (mod 8)` we have `(2/k) = -1`, so the first two character
values are `1, -1` and cancel.  When additionally `k ≡ 5 (mod 24)`, we have
`k ≡ 2 (mod 3)` and `k ≡ 1 (mod 4)`, hence by quadratic reciprocity
`(3/k) = (k/3) = (2/3) = -1`.  Therefore the prefix sum up to `u = 3` equals
`1 - 1 - 1 = -1 < 0`, for every `k ≡ 5 (mod 24)`.

Thus `oeis-a166051.R2.H2` follows from its restrictions to the two remaining
classes `k ≡ 13 (mod 24)` and `k ≡ 21 (mod 24)`.
-/

namespace OMA.R_oeis_a166051_R2_H2_R1

open Finset

private abbrev χ (k i : ℕ) := jacobiSym (i : ℤ) k
private abbrev S (k u : ℕ) := ∑ i ∈ Icc 1 u, χ k i

private lemma symbol_two {k : ℕ} (h : k % 8 = 5) : jacobiSym 2 k = -1 := by
  have ho : Odd k := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight, h, Nat.odd_iff.mp ho]
  norm_num

private lemma symbol_three {k : ℕ} (h24 : k % 24 = 5) : jacobiSym 3 k = -1 := by
  have hodd : Odd k := Nat.odd_iff.mpr (by omega)
  have hrec : jacobiSym 3 k = jacobiSym (k : ℤ) 3 :=
    jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) (by omega)
  rw [hrec, jacobiSym.mod_left (k : ℤ) 3]
  simp only [Nat.cast_ofNat]
  have hk3 : (k : ℤ) % 3 = 2 := by
    exact_mod_cast (show k % 3 = 2 by omega)
  rw [hk3]
  norm_num

private lemma sum_three {k : ℕ} (h24 : k % 24 = 5) : S k 3 = -1 := by
  have hset : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  unfold S
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  have h1 : χ k 1 = 1 := by simp [χ]
  have h2 : χ k 2 = -1 := symbol_two (by omega)
  have h3 : χ k 3 = -1 := symbol_three h24
  rw [h1, h2, h3]
  norm_num

/-- The `k ≡ 13 (mod 24)` part of `R2.H2` (here `(5/k) ≠ 1`). -/
def H1 : Prop :=
  ∀ k : ℕ, 165 < k → k % 8 = 5 → Squarefree k → k % 24 = 13 →
    jacobiSym 5 k ≠ 1 →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧
      ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) k < 0

/-- The `k ≡ 21 (mod 24)` part of `R2.H2` (here `3 ∣ k`). -/
def H2 : Prop :=
  ∀ k : ℕ, 165 < k → k % 8 = 5 → Squarefree k → k % 24 = 21 →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧
      ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) k < 0

theorem main : H1 → H2 → OMA.R_oeis_a166051_R2.H2 := by
  intro h1 h2 k hk h8 hsf hcond
  by_cases h24 : k % 24 = 5
  · refine ⟨3, by omega, by omega, ?_⟩
    change S k 3 < 0
    rw [sum_three h24]
    norm_num
  · by_cases h13 : k % 24 = 13
    · refine h1 k hk h8 hsf h13 ?_
      intro h5
      rcases hcond with hzero | hne
      · have hk3 : k % 3 = 1 := by omega
        omega
      · exact hne h5
    · have h21 : k % 24 = 21 := by omega
      exact h2 k hk h8 hsf h21

end OMA.R_oeis_a166051_R2_H2_R1
