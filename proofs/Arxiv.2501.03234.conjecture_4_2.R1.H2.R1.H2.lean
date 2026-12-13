import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1
import Mathlib

/-!
# Arxiv.2501.03234.conjecture_4_2.R1.H2.R1.H2: the odd harmonic sum exceeds 4 from n = 3072

Truncating each term `1 / (2k+1)` down to `⌊10000 / (2k+1)⌋ / 10000` and summing the integers
for `k < 3072` in the kernel gives more than `40000`; the sum only grows with `n`.
-/

namespace OMA.Arx250103234H2

def force (y : ℕ) (k : ℕ → ℕ) : ℕ :=
  match y with
  | 0 => k 0
  | y' + 1 => k (y' + 1)

lemma force_eq (y : ℕ) (k : ℕ → ℕ) : force y k = k y := by
  cases y <;> rfl

def acc2 : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | len + 1, s, a => force (a + 10000 / (2 * s + 1)) (acc2 len (s + 1))

lemma acc2_spec : ∀ len s a, acc2 len s a = a + ∑ k ∈ Finset.range len, 10000 / (2 * (s + k) + 1) := by
  intro len
  induction len with
  | zero => intro s a; simp [acc2]
  | succ len ih =>
    intro s a
    rw [acc2, force_eq, ih, Finset.sum_range_succ']
    have e : ∀ k, s + 1 + k = s + (k + 1) := fun k => by omega
    simp only [e, Nat.add_zero]
    ring

lemma comp : ∀ m n s a, acc2 (m + n) s a = acc2 n (s + m) (acc2 m s a) := by
  intro m
  induction m with
  | zero => intro n s a; simp [acc2]
  | succ m ih =>
    intro n s a
    rw [show m + 1 + n = (m + n) + 1 by omega, acc2, force_eq, ih, acc2, force_eq,
      show s + 1 + m = s + (m + 1) by omega]

lemma c0 : acc2 256 0 0 = 37416 := by decide +kernel

lemma c1 : acc2 256 256 37416 = 40755 := by decide +kernel

lemma c2 : acc2 256 512 40755 = 42650 := by decide +kernel

lemma c3 : acc2 256 768 42650 = 43971 := by decide +kernel

lemma c4 : acc2 256 1024 43971 = 44965 := by decide +kernel

lemma c5 : acc2 256 1280 44965 = 45733 := by decide +kernel

lemma c6 : acc2 256 1536 45733 = 46376 := by decide +kernel

lemma c7 : acc2 256 1792 46376 = 46888 := by decide +kernel

lemma c8 : acc2 256 2048 46888 = 47400 := by decide +kernel

lemma c9 : acc2 256 2304 47400 = 47852 := by decide +kernel

lemma c10 : acc2 256 2560 47852 = 48108 := by decide +kernel

lemma c11 : acc2 256 2816 48108 = 48364 := by decide +kernel

lemma total : acc2 3072 0 0 = 48364 := by
  have h0 : acc2 256 0 0 = 37416 := c0
  have h1 : acc2 512 0 0 = 40755 := by
    rw [show 512 = 256 + 256 by norm_num, comp, h0]
    exact c1
  have h2 : acc2 768 0 0 = 42650 := by
    rw [show 768 = 512 + 256 by norm_num, comp, h1]
    exact c2
  have h3 : acc2 1024 0 0 = 43971 := by
    rw [show 1024 = 768 + 256 by norm_num, comp, h2]
    exact c3
  have h4 : acc2 1280 0 0 = 44965 := by
    rw [show 1280 = 1024 + 256 by norm_num, comp, h3]
    exact c4
  have h5 : acc2 1536 0 0 = 45733 := by
    rw [show 1536 = 1280 + 256 by norm_num, comp, h4]
    exact c5
  have h6 : acc2 1792 0 0 = 46376 := by
    rw [show 1792 = 1536 + 256 by norm_num, comp, h5]
    exact c6
  have h7 : acc2 2048 0 0 = 46888 := by
    rw [show 2048 = 1792 + 256 by norm_num, comp, h6]
    exact c7
  have h8 : acc2 2304 0 0 = 47400 := by
    rw [show 2304 = 2048 + 256 by norm_num, comp, h7]
    exact c8
  have h9 : acc2 2560 0 0 = 47852 := by
    rw [show 2560 = 2304 + 256 by norm_num, comp, h8]
    exact c9
  have h10 : acc2 2816 0 0 = 48108 := by
    rw [show 2816 = 2560 + 256 by norm_num, comp, h9]
    exact c10
  have h11 : acc2 3072 0 0 = 48364 := by
    rw [show 3072 = 2816 + 256 by norm_num, comp, h10]
    exact c11
  exact h11

lemma base : 40001 ≤ ∑ k ∈ Finset.range 3072, 10000 / (2 * k + 1) := by
  have h := acc2_spec 3072 0 0
  rw [total] at h
  simp only [Nat.zero_add] at h
  omega

lemma trunc : (∑ k ∈ Finset.range 3072, ((10000 / (2 * k + 1) : ℕ) : ℚ)) / 10000 ≤
    ∑ k ∈ Finset.range 3072, (1 : ℚ) / (2 * (k : ℚ) + 1) := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro k _
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have h := Nat.div_mul_le_self 10000 (2 * k + 1)
  have h' : ((10000 / (2 * k + 1) : ℕ) : ℚ) * ((2 * k + 1 : ℕ) : ℚ) ≤ 10000 := by
    exact_mod_cast h
  push_cast at h'
  linarith

lemma base_q : (40001 : ℚ) ≤ ∑ k ∈ Finset.range 3072, ((10000 / (2 * k + 1) : ℕ) : ℚ) := by
  exact_mod_cast base

lemma mono (n : ℕ) (hn : 3072 ≤ n) : ∑ k ∈ Finset.range 3072, (1 : ℚ) / (2 * (k : ℚ) + 1) ≤
    ∑ k ∈ Finset.range n, (1 : ℚ) / (2 * (k : ℚ) + 1) := by
  have hs : Finset.range 3072 ⊆ Finset.range n := Finset.range_subset_range.mpr hn
  apply Finset.sum_le_sum_of_subset_of_nonneg hs
  intro k _ _
  have hk : (0 : ℚ) < 2 * (k : ℚ) + 1 := by positivity
  exact le_of_lt (one_div_pos.mpr hk)

end OMA.Arx250103234H2

open OMA.Arx250103234H2 in
theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1.H2 := by
  intro n hn
  have h1 := trunc
  have h2 := base_q
  have h3 := mono n (by norm_num at hn; exact hn)
  generalize ∑ k ∈ Finset.range 3072, ((10000 / (2 * k + 1) : ℕ) : ℚ) = A at h1 h2
  generalize ∑ k ∈ Finset.range 3072, (1 : ℚ) / (2 * (k : ℚ) + 1) = B at h1 h3
  generalize ∑ k ∈ Finset.range n, (1 : ℚ) / (2 * (k : ℚ) + 1) = C at h3 ⊢
  linarith
