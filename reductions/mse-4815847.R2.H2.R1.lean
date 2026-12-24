import OMAReductions.R_mse_4815847_R2
import Mathlib

/-!
# Reduction mse-4815847.R2.H2.R1

We completely prove `OMA.R_mse_4815847_R2.H2` across the entire shallow-slope cone
`0 < -a / b < 1` (equivalently `a * (a + b) < 0`) for every `N ≥ 2` by combining
central-spine dominance (via Pascal reflection `(r, k) ↦ (r, r - k)`) with exact
hockey-stick column-prefix sums for even and odd `N`.

For the remaining steep-slope cone (`0 < a`, `b < 0`, `0 < a + b`), we further
eliminate:
* all small sizes `N ≤ 4`,
* all very steep slopes `-a / b ≥ N - 3` (via bottom-row dominance),
* all cuts with `side a b c (N, N / 2) < 0` (via hockey-stick dominance),
* all cuts with `side a b c (N, N - 2) > 0` (via bottom-row `≤ 1`-exclusion dominance),
* all cuts with `side a b c (2, 1) > 0` (via apex-to-column-prefix dominance).

What remains is split cleanly along `-a / b = 2` into two disjoint open regimes:
* `H1`: moderate steepness `1 < -a / b ≤ 2` (`5 ≤ N`),
* `H2`: high steepness `2 < -a / b < N - 3` (`6 ≤ N`).
-/

namespace OMA.R_mse_4815847_R2_H2_R1

open OMA.S_mse_4815847 OMA.R_mse_4815847_R2 Finset

def H1 : Prop :=
  ∀ N : ℕ, 5 ≤ N → ∀ a b c : ℝ,
    0 < a → b < 0 → 0 < a + b → a + 2 * b ≤ 0 →
    (∀ p ∈ OMA.S_mse_4815847.entries N, OMA.S_mse_4815847.side a b c p ≠ 0) →
    OMA.S_mse_4815847.side a b c (2, 1) < 0 →
    0 < OMA.S_mse_4815847.side a b c (N, N / 2) →
    OMA.S_mse_4815847.side a b c (N, N - 2) < 0 →
    ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => 0 < OMA.S_mse_4815847.side a b c p), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => OMA.S_mse_4815847.side a b c p < 0), Nat.choose p.1 p.2

def H2 : Prop :=
  ∀ N : ℕ, 6 ≤ N → ∀ a b c : ℝ,
    0 < a → b < 0 → 0 < a + 2 * b → a + ((N : ℝ) - 3) * b < 0 →
    (∀ p ∈ OMA.S_mse_4815847.entries N, OMA.S_mse_4815847.side a b c p ≠ 0) →
    OMA.S_mse_4815847.side a b c (2, 1) < 0 →
    0 < OMA.S_mse_4815847.side a b c (N, N / 2) →
    OMA.S_mse_4815847.side a b c (N, N - 2) < 0 →
    ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => 0 < OMA.S_mse_4815847.side a b c p), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => OMA.S_mse_4815847.side a b c p < 0), Nat.choose p.1 p.2

lemma sum_pos_add_neg {N : ℕ} {a b c : ℝ}
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0) :
    (∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2) +
      (∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2) =
      ∑ p ∈ entries N, p.1.choose p.2 := by
  have hneg : (entries N).filter (fun p => side a b c p < 0) =
      (entries N).filter (fun p => ¬ 0 < side a b c p) := by
    refine Finset.filter_congr fun p hp => ?_
    have hne := hv p hp
    constructor
    · intro h; linarith
    · intro h; push Not at h; exact lt_of_le_of_ne h hne
  rw [hneg]
  exact Finset.sum_filter_add_sum_filter_not (entries N) (fun p => 0 < side a b c p)
    (fun p => p.1.choose p.2)

lemma eq_half_of_balanced {N : ℕ} {a b c : ℝ}
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0)
    (heq : ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2) :
    (∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2) + N + 1 = 2 ^ N := by
  have hsum := sum_pos_add_neg hv
  have htot := total_add N
  rw [pow_succ'] at htot
  omega

lemma choose_ge_two {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ entries N) : 2 ≤ p.1.choose p.2 := by
  have hm := mem_entries.1 hp
  have h := self_le_choose p.1 p.2 hm.2.1 hm.2.2
  omega

lemma neg_line_balanced {N : ℕ} {a b c : ℝ}
    (heq : ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2) :
    ∑ p ∈ (entries N).filter (fun p => 0 < side (-a) (-b) (-c) p), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => side (-a) (-b) (-c) p < 0), p.1.choose p.2 := by
  have h1 : (entries N).filter (fun p => 0 < side (-a) (-b) (-c) p) =
      (entries N).filter (fun p => side a b c p < 0) := by
    refine Finset.filter_congr fun p _ => ?_
    simp only [side]; constructor <;> intro <;> linarith
  have h2 : (entries N).filter (fun p => side (-a) (-b) (-c) p < 0) =
      (entries N).filter (fun p => 0 < side a b c p) := by
    refine Finset.filter_congr fun p _ => ?_
    simp only [side]; constructor <;> intro <;> linarith
  rw [h1, h2]
  exact heq.symm

lemma neg_line_nonzero {N : ℕ} {a b c : ℝ}
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0) :
    ∀ p ∈ entries N, side (-a) (-b) (-c) p ≠ 0 := by
  intro p hp h0
  apply hv p hp
  simp only [side] at h0 ⊢
  linarith

lemma reflect_line_balanced {N : ℕ} {a b c : ℝ}
    (heq : ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2) :
    ∑ p ∈ (entries N).filter (fun p => 0 < side (-a - b) b (-c) p), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => side (-a - b) b (-c) p < 0), p.1.choose p.2 := by
  have hside : ∀ p ∈ entries N,
      side (-a - b) b (-c) p = -side a b c (p.1, p.1 - p.2) := by
    intro p hp
    have hm := mem_entries.1 hp
    simp only [side]
    rw [Nat.cast_sub (by omega)]
    ring
  have hpos : ∑ p ∈ (entries N).filter (fun p => 0 < side (-a - b) b (-c) p), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2 := by
    apply Finset.sum_nbij' (fun p => (p.1, p.1 - p.2)) (fun p => (p.1, p.1 - p.2))
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      have hm := mem_entries.1 hp.1
      refine ⟨mem_entries.2 ⟨hm.1, by omega, by omega⟩, ?_⟩
      have hs := hside p hp.1
      linarith
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      have hm := mem_entries.1 hp.1
      have hp' : (p.1, p.1 - p.2) ∈ entries N := mem_entries.2 ⟨hm.1, by omega, by omega⟩
      refine ⟨hp', ?_⟩
      have hs := hside (p.1, p.1 - p.2) hp'
      have hsub : p.1 - (p.1 - p.2) = p.2 := by omega
      rw [hsub] at hs
      linarith
    · intro p hp
      have hm := mem_entries.1 (Finset.mem_filter.1 hp).1
      ext <;> simp; omega
    · intro p hp
      have hm := mem_entries.1 (Finset.mem_filter.1 hp).1
      ext <;> simp; omega
    · intro p hp
      have hm := mem_entries.1 (Finset.mem_filter.1 hp).1
      exact (Nat.choose_symm (by omega)).symm
  have hneg : ∑ p ∈ (entries N).filter (fun p => side (-a - b) b (-c) p < 0), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 := by
    apply Finset.sum_nbij' (fun p => (p.1, p.1 - p.2)) (fun p => (p.1, p.1 - p.2))
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      have hm := mem_entries.1 hp.1
      refine ⟨mem_entries.2 ⟨hm.1, by omega, by omega⟩, ?_⟩
      have hs := hside p hp.1
      linarith
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      have hm := mem_entries.1 hp.1
      have hp' : (p.1, p.1 - p.2) ∈ entries N := mem_entries.2 ⟨hm.1, by omega, by omega⟩
      refine ⟨hp', ?_⟩
      have hs := hside (p.1, p.1 - p.2) hp'
      have hsub : p.1 - (p.1 - p.2) = p.2 := by omega
      rw [hsub] at hs
      linarith
    · intro p hp
      have hm := mem_entries.1 (Finset.mem_filter.1 hp).1
      ext <;> simp; omega
    · intro p hp
      have hm := mem_entries.1 (Finset.mem_filter.1 hp).1
      ext <;> simp; omega
    · intro p hp
      have hm := mem_entries.1 (Finset.mem_filter.1 hp).1
      exact (Nat.choose_symm (by omega)).symm
  rw [hpos, hneg]
  exact heq.symm

lemma reflect_line_nonzero {N : ℕ} {a b c : ℝ}
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0) :
    ∀ p ∈ entries N, side (-a - b) b (-c) p ≠ 0 := by
  intro p hp h0
  have hm := mem_entries.1 hp
  have hp' : (p.1, p.1 - p.2) ∈ entries N := mem_entries.2 ⟨hm.1, by omega, by omega⟩
  apply hv (p.1, p.1 - p.2) hp'
  simp only [side] at h0 ⊢
  rw [Nat.cast_sub (by omega)]
  linarith

lemma spine_left_eq_right (N : ℕ) :
    ∑ p ∈ (entries N).filter (fun p => 2 * p.2 < p.1), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => p.1 < 2 * p.2), p.1.choose p.2 := by
  apply Finset.sum_nbij' (fun p => (p.1, p.1 - p.2)) (fun p => (p.1, p.1 - p.2))
  · intro p hp
    simp only [Finset.mem_filter, mem_entries] at hp ⊢
    exact ⟨⟨hp.1.1, by omega, by omega⟩, by omega⟩
  · intro p hp
    simp only [Finset.mem_filter, mem_entries] at hp ⊢
    exact ⟨⟨hp.1.1, by omega, by omega⟩, by omega⟩
  · intro p hp
    simp only [Finset.mem_filter, mem_entries] at hp
    ext <;> simp; omega
  · intro p hp
    simp only [Finset.mem_filter, mem_entries] at hp
    ext <;> simp; omega
  · intro p hp
    simp only [Finset.mem_filter, mem_entries] at hp
    exact (Nat.choose_symm (by omega)).symm

lemma spine_le_sum_gt_half {N : ℕ} (hN : 2 ≤ N) :
    2 ^ N < (∑ p ∈ (entries N).filter (fun p => 2 * p.2 ≤ p.1), p.1.choose p.2) + N + 1 := by
  have h1 := Finset.sum_filter_add_sum_filter_not (entries N) (fun p => 2 * p.2 ≤ p.1)
    (fun p => p.1.choose p.2)
  have hR : (entries N).filter (fun p => ¬ 2 * p.2 ≤ p.1) =
      (entries N).filter (fun p => p.1 < 2 * p.2) := by
    refine Finset.filter_congr fun p _ => by omega
  rw [hR, ← spine_left_eq_right N] at h1
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((entries N).filter (fun p => 2 * p.2 ≤ p.1)) (fun p => 2 * p.2 < p.1)
    (fun p => p.1.choose p.2)
  have hL : ((entries N).filter (fun p => 2 * p.2 ≤ p.1)).filter (fun p => 2 * p.2 < p.1) =
      (entries N).filter (fun p => 2 * p.2 < p.1) := by
    ext p; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hlt⟩; exact ⟨hp, hlt⟩
    · rintro ⟨hp, hlt⟩; exact ⟨⟨hp, by omega⟩, hlt⟩
  have hM : ((entries N).filter (fun p => 2 * p.2 ≤ p.1)).filter (fun p => ¬ 2 * p.2 < p.1) =
      (entries N).filter (fun p => 2 * p.2 = p.1) := by
    ext p; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, hle⟩, hnot⟩; exact ⟨hp, by omega⟩
    · rintro ⟨hp, heq⟩; exact ⟨⟨hp, by omega⟩, by omega⟩
  rw [hL, hM] at hsplit
  have h21 : (2, 1) ∈ (entries N).filter (fun p => 2 * p.2 = p.1) := by
    simp only [Finset.mem_filter, mem_entries]
    exact ⟨⟨hN, le_refl _, le_refl _⟩, trivial⟩
  have hMge : 2 ≤ ∑ p ∈ (entries N).filter (fun p => 2 * p.2 = p.1), p.1.choose p.2 := by
    have := Finset.single_le_sum (f := fun p : ℕ × ℕ => p.1.choose p.2)
      (fun _ _ => Nat.zero_le _) h21
    simpa using this
  have htot := total_add N
  rw [pow_succ'] at htot
  omega

lemma spine_ge_sum_gt_half {N : ℕ} (hN : 2 ≤ N) :
    2 ^ N < (∑ p ∈ (entries N).filter (fun p => p.1 ≤ 2 * p.2), p.1.choose p.2) + N + 1 := by
  have heq : ∑ p ∈ (entries N).filter (fun p => p.1 ≤ 2 * p.2), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => 2 * p.2 ≤ p.1), p.1.choose p.2 := by
    apply Finset.sum_nbij' (fun p => (p.1, p.1 - p.2)) (fun p => (p.1, p.1 - p.2))
    · intro p hp
      simp only [Finset.mem_filter, mem_entries] at hp ⊢
      exact ⟨⟨hp.1.1, by omega, by omega⟩, by omega⟩
    · intro p hp
      simp only [Finset.mem_filter, mem_entries] at hp ⊢
      exact ⟨⟨hp.1.1, by omega, by omega⟩, by omega⟩
    · intro p hp
      simp only [Finset.mem_filter, mem_entries] at hp
      ext <;> simp; omega
    · intro p hp
      simp only [Finset.mem_filter, mem_entries] at hp
      ext <;> simp; omega
    · intro p hp
      simp only [Finset.mem_filter, mem_entries] at hp
      exact (Nat.choose_symm (by omega)).symm
  rw [heq]
  exact spine_le_sum_gt_half hN

lemma not_balanced_of_spine_le_pos {N : ℕ} (hN : 2 ≤ N) {a b c : ℝ}
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0)
    (hsub : ∀ p ∈ entries N, 2 * p.2 ≤ p.1 → 0 < side a b c p) :
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2 := by
  intro heq
  have hbal := eq_half_of_balanced hv heq
  have hle : ∑ p ∈ (entries N).filter (fun p => 2 * p.2 ≤ p.1), p.1.choose p.2 ≤
      ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => Nat.zero_le _)
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hsub p hp.1 hp.2⟩
  have hgt := spine_le_sum_gt_half hN
  omega

lemma not_balanced_of_spine_ge_neg {N : ℕ} (hN : 2 ≤ N) {a b c : ℝ}
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0)
    (hsub : ∀ p ∈ entries N, p.1 ≤ 2 * p.2 → side a b c p < 0) :
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2 := by
  intro heq
  have hbal := eq_half_of_balanced hv heq
  rw [heq] at hbal
  have hle : ∑ p ∈ (entries N).filter (fun p => p.1 ≤ 2 * p.2), p.1.choose p.2 ≤
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => Nat.zero_le _)
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hsub p hp.1 hp.2⟩
  have hgt := spine_ge_sum_gt_half hN
  omega

lemma col_prefix_sum_even {q : ℕ} (hq : 1 ≤ q) :
    (∑ p ∈ (entries (2 * q)).filter (fun p => p.2 < q), p.1.choose p.2) + q + (2 * q + 1) =
      2 ^ (2 * q) := by
  have hL : ∑ p ∈ (entries (2 * q)).filter (fun p => p.2 < q), p.1.choose p.2 =
      ∑ k ∈ Ioc 0 (q - 1), ((2 * q + 1).choose (k + 1) - 1) := by
    rw [cols_split (2 * q) (fun k => k < q)]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc]
    omega
  rw [hL]
  have hcol := colsL (2 * q) (q - 1) (by omega)
  rw [show q - 1 + 2 = q + 1 by omega] at hcol
  have href := partial_reflect (n := 2 * q + 1) (m := q) (by omega)
  rw [show 2 * q + 1 - q = q + 1 by omega, pow_succ'] at href
  omega

lemma col_prefix_sum_odd {q : ℕ} (hq : 1 ≤ q) :
    (∑ p ∈ (entries (2 * q + 1)).filter (fun p => p.2 < q ∨ p = (2 * q + 1, q)), p.1.choose p.2) +
      q + (2 * q + 2) = 2 ^ (2 * q + 1) := by
  have hmem : (2 * q + 1, q) ∈ entries (2 * q + 1) := mem_entries.2 ⟨le_refl _, hq, by omega⟩
  have hset : (entries (2 * q + 1)).filter (fun p => p.2 < q ∨ p = (2 * q + 1, q)) =
      insert (2 * q + 1, q) ((entries (2 * q + 1)).filter (fun p => p.2 < q)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hp, h | rfl⟩
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hp, h⟩)
      · exact ⟨hmem, Or.inr rfl⟩
      · exact ⟨hp, Or.inl h⟩
  have hnotmem : (2 * q + 1, q) ∉ (entries (2 * q + 1)).filter (fun p => p.2 < q) := by
    simp only [Finset.mem_filter]; omega
  rw [hset, Finset.sum_insert hnotmem]
  have hL : ∑ p ∈ (entries (2 * q + 1)).filter (fun p => p.2 < q), p.1.choose p.2 =
      ∑ k ∈ Ioc 0 (q - 1), ((2 * q + 2).choose (k + 1) - 1) := by
    rw [cols_split (2 * q + 1) (fun k => k < q)]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc]
    omega
  rw [hL]
  have hcol := colsL (2 * q + 1) (q - 1) (by omega)
  rw [show q - 1 + 2 = q + 1 by omega, show 2 * q + 1 + 1 = 2 * q + 2 by omega] at hcol
  have href := partial_reflect (n := 2 * q + 2) (m := q) (by omega)
  rw [show 2 * q + 2 - q = q + 2 by omega, Finset.sum_range_succ (n := q + 1)] at href
  have hmid : (2 * q + 2).choose (q + 1) = 2 * (2 * q + 1).choose q := by
    rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, Nat.choose_succ_succ']
    have hsym : (2 * q + 1).choose (q + 1) = (2 * q + 1).choose q := by
      rw [← Nat.choose_symm (by omega)]
      congr 1; omega
    omega
  rw [hmid, show 2 ^ (2 * q + 2) = 2 * 2 ^ (2 * q + 1) by rw [← pow_succ']] at href
  dsimp only
  omega

lemma side_mid_pos {N : ℕ} (hN : 2 ≤ N) {a b c : ℝ}
    (ha : 0 < a) (hb : b < 0)
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0)
    (heq : ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2) :
    0 < side a b c (N, N / 2) := by
  have hmid_mem : (N, N / 2) ∈ entries N := mem_entries.2 ⟨le_refl _, by omega, by omega⟩
  rcases lt_or_gt_of_ne (hv _ hmid_mem) with hneg | hpos
  · exfalso
    have hbal := eq_half_of_balanced hv heq
    have hsub : (entries N).filter (fun p => 0 < side a b c p) ⊆
        (entries N).filter (fun p => p.2 < N / 2) := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      refine ⟨hp.1, ?_⟩
      by_contra hge
      push Not at hge
      have hm := mem_entries.1 hp.1
      have h1 : (p.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.1
      have h2 : ((N / 2 : ℕ) : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hge
      have hle : side a b c p ≤ side a b c (N, N / 2) := by
        simp only [side]; nlinarith
      linarith [hp.2]
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ × ℕ => p.1.choose p.2) hsub
      (fun _ _ _ => Nat.zero_le _)
    rcases Nat.even_or_odd' N with ⟨q, rfl | rfl⟩
    · have hq : 1 ≤ q := by omega
      have hdiv : 2 * q / 2 = q := by omega
      rw [hdiv] at hsum_le
      have hpref := col_prefix_sum_even hq
      omega
    · have hq : 1 ≤ q := by omega
      have hdiv : (2 * q + 1) / 2 = q := by omega
      rw [hdiv] at hsum_le
      have hpref := col_prefix_sum_odd hq
      have hle2 : ∑ p ∈ (entries (2 * q + 1)).filter (fun p => p.2 < q), p.1.choose p.2 ≤
          ∑ p ∈ (entries (2 * q + 1)).filter (fun p => p.2 < q ∨ p = (2 * q + 1, q)),
            p.1.choose p.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => Nat.zero_le _)
        simp only [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, Or.inl hp.2⟩
      omega
  · exact hpos

lemma case_two_a_add_b_eq_zero {N : ℕ} (hN : 2 ≤ N) {a b c : ℝ}
    (ha : 0 < a) (h2ab : 2 * a + b = 0)
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0) :
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2 := by
  have h21 : (2, 1) ∈ entries N := mem_entries.2 ⟨hN, le_refl _, le_refl _⟩
  have hc : c ≠ 0 := by
    have hne := hv (2, 1) h21
    simp only [side] at hne
    intro hc0; apply hne; norm_num; linarith
  rcases lt_or_gt_of_ne hc with hcneg | hcpos
  · refine not_balanced_of_spine_ge_neg hN hv fun p _ hle => ?_
    have hle' : (p.1 : ℝ) ≤ 2 * (p.2 : ℝ) := by exact_mod_cast hle
    simp only [side]; nlinarith
  · refine not_balanced_of_spine_le_pos hN hv fun p _ hle => ?_
    have hle' : 2 * (p.2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hle
    simp only [side]; nlinarith

lemma case_two_a_add_b_neg {N : ℕ} (hN : 2 ≤ N) {a b c : ℝ}
    (ha : 0 < a) (hb : b < 0) (h2ab : 2 * a + b < 0)
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0) :
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2 := by
  intro heq
  have hmid := side_mid_pos hN ha hb hv heq
  rcases Nat.even_or_odd' N with ⟨q, rfl | rfl⟩
  · have hq : 1 ≤ q := by omega
    rw [show 2 * q / 2 = q by omega] at hmid
    refine not_balanced_of_spine_le_pos hN hv (fun p hp hle => ?_) heq
    have hm := mem_entries.1 hp
    have hr : (p.1 : ℝ) ≤ (2 * q : ℕ) := by exact_mod_cast hm.1
    have hk : 2 * (p.2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hle
    simp only [side] at hmid ⊢
    push_cast at hmid hr
    nlinarith
  · have hq : 1 ≤ q := by omega
    rw [show (2 * q + 1) / 2 = q by omega] at hmid
    have h2q_mem : (2 * q, q) ∈ entries (2 * q + 1) :=
      mem_entries.2 ⟨by omega, hq, by omega⟩
    rcases lt_or_gt_of_ne (hv _ h2q_mem) with h2q_neg | h2q_pos
    · have hbal := eq_half_of_balanced hv heq
      have hsub : (entries (2 * q + 1)).filter (fun p => 0 < side a b c p) ⊆
          (entries (2 * q + 1)).filter (fun p => p.2 < q ∨ p = (2 * q + 1, q)) := by
        intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        refine ⟨hp.1, ?_⟩
        by_contra hnot
        push Not at hnot
        have hm := mem_entries.1 hp.1
        rcases eq_or_lt_of_le hnot.1 with hkq | hkq
        · have hr : p.1 ≤ 2 * q := by
            by_contra hgt
            apply hnot.2
            ext <;> dsimp <;> omega
          have hr' : (p.1 : ℝ) ≤ (2 * q : ℕ) := by exact_mod_cast hr
          have hk' : (p.2 : ℝ) = (q : ℕ) := by exact_mod_cast hkq.symm
          have hle : side a b c p ≤ side a b c (2 * q, q) := by
            simp only [side]; rw [hk']; nlinarith
          linarith [hp.2]
        · have hr' : (p.1 : ℝ) ≤ (2 * q + 1 : ℕ) := by exact_mod_cast hm.1
          have hk' : (q + 1 : ℕ) ≤ (p.2 : ℝ) := by exact_mod_cast hkq
          have hle : side a b c p ≤ side a b c (2 * q, q) + (a + b) := by
            simp only [side]
            push_cast at hr' hk' ⊢
            nlinarith
          linarith [hp.2]
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ × ℕ => p.1.choose p.2) hsub
        (fun _ _ _ => Nat.zero_le _)
      have hpref := col_prefix_sum_odd hq
      omega
    · refine not_balanced_of_spine_le_pos hN hv (fun p hp hle => ?_) heq
      have hm := mem_entries.1 hp
      rcases le_or_gt p.1 (2 * q) with hr | hr
      · have hr' : (p.1 : ℝ) ≤ (2 * q : ℕ) := by exact_mod_cast hr
        have hk' : 2 * (p.2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hle
        simp only [side] at h2q_pos ⊢
        push_cast at h2q_pos hr'
        nlinarith
      · have hr_eq : p.1 = 2 * q + 1 := by omega
        have hk_le : p.2 ≤ q := by omega
        have hr' : (p.1 : ℝ) = (2 * q + 1 : ℕ) := by exact_mod_cast hr_eq
        have hk' : (p.2 : ℝ) ≤ (q : ℕ) := by exact_mod_cast hk_le
        simp only [side] at hmid ⊢
        rw [hr']
        nlinarith

lemma bottom_row_prefix_sum {N : ℕ} (hN : 3 ≤ N) :
    (∑ p ∈ (entries N).filter (fun p => p.1 = N ∧ p.2 ≤ N - 2), p.1.choose p.2) + N + 2 =
      2 ^ N := by
  have heq : ∑ p ∈ (entries N).filter (fun p => p.1 = N ∧ p.2 ≤ N - 2), p.1.choose p.2 =
      ∑ k ∈ Ioo 0 (N - 1), N.choose k := by
    apply Finset.sum_nbij' (fun p => p.2) (fun k => (N, k))
    · intro p hp
      simp only [Finset.mem_filter, mem_entries, Finset.mem_Ioo] at hp ⊢
      omega
    · intro k hk
      simp only [Finset.mem_filter, mem_entries, Finset.mem_Ioo] at hk ⊢
      exact ⟨⟨le_refl _, by omega, by omega⟩, trivial, by omega⟩
    · intro p hp
      simp only [Finset.mem_filter] at hp
      ext <;> simp [hp.2.1]
    · intro k _
      rfl
    · intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hp.2.1]
  rw [heq]
  have hrow := row_sum N
  have hsplit : Ioo 0 N = insert (N - 1) (Ioo 0 (N - 1)) := by
    ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
  have hnot : N - 1 ∉ Ioo 0 (N - 1) := by simp
  rw [hsplit, Finset.sum_insert hnot] at hrow
  have hch : N.choose (N - 1) = N := by
    rw [← Nat.choose_symm (by omega), show N - (N - 1) = 1 by omega, Nat.choose_one_right]
  have hpow : 2 ≤ 2 ^ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma side_bottom_neg {N : ℕ} (hN : 3 ≤ N) {a b c : ℝ}
    (hb : b < 0)
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0)
    (heq : ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2) :
    side a b c (N, N - 2) < 0 := by
  have hmem : (N, N - 2) ∈ entries N := mem_entries.2 ⟨le_refl _, by omega, by omega⟩
  rcases lt_or_gt_of_ne (hv _ hmem) with hneg | hpos
  · exact hneg
  · exfalso
    have hbal := eq_half_of_balanced hv heq
    have hsub : (entries N).filter (fun p => p.1 = N ∧ p.2 ≤ N - 2) ⊆
        (entries N).filter (fun p => 0 < side a b c p) := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have hk : (p.2 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hp.2.2
      simp only [side, hp.2.1] at hpos ⊢
      nlinarith
    have hbot := bottom_row_prefix_sum hN
    rcases hsub.eq_or_ssubset with heqset | hssub
    · rw [← heqset] at hbal
      omega
    · obtain ⟨p0, hp0_in, hp0_not⟩ := Finset.exists_of_ssubset hssub
      have hp0_ent : p0 ∈ entries N := (Finset.mem_filter.1 hp0_in).1
      have hge2 := choose_ge_two hp0_ent
      have hsub2 : insert p0 ((entries N).filter (fun p => p.1 = N ∧ p.2 ≤ N - 2)) ⊆
          (entries N).filter (fun p => 0 < side a b c p) :=
        Finset.insert_subset_iff.2 ⟨hp0_in, hsub⟩
      have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ × ℕ => p.1.choose p.2) hsub2
        (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_insert hp0_not] at hsum_ge
      omega

lemma large_slope_false {N : ℕ} (hN : 3 ≤ N) {a b c : ℝ}
    (ha : 0 < a) (hb : b < 0) (hslope : 0 ≤ a + ((N : ℝ) - 3) * b)
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0) :
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2 := by
  intro heq
  have hbot_neg := side_bottom_neg hN hb hv heq
  have hbal := eq_half_of_balanced hv heq
  have hsub : (entries N).filter (fun p => 0 < side a b c p) ⊆
      (entries N).filter (fun p => p.1 = N ∧ p.2 ≤ N - 2) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    have hm := mem_entries.1 hp.1
    refine ⟨hp.1, ?_, ?_⟩
    · by_contra hne
      have hr : p.1 ≤ N - 1 := by omega
      have hr' : (p.1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hr
      have hk' : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hm.2.1
      have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hle : side a b c p ≤ side a b c (N, N - 2) - (a + ((N : ℝ) - 3) * b) := by
        simp only [side]
        rw [hN2]
        nlinarith
      linarith [hp.2, hbot_neg]
    · by_contra hgt
      have hk : p.2 ≥ N - 1 := by omega
      have hr : (p.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.1
      have hk' : ((N - 2 : ℕ) : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast (show N - 2 ≤ p.2 by omega)
      have hle : side a b c p ≤ side a b c (N, N - 2) := by
        simp only [side]; nlinarith
      linarith [hp.2]
  have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ × ℕ => p.1.choose p.2) hsub
    (fun _ _ _ => Nat.zero_le _)
  have hbot := bottom_row_prefix_sum hN
  omega

lemma side_apex_neg {N : ℕ} (hN : 4 ≤ N) {a b c : ℝ}
    (ha : 0 < a) (hab : 0 < a + b)
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0)
    (heq : ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2) :
    side a b c (2, 1) < 0 := by
  have h21 : (2, 1) ∈ entries N := mem_entries.2 ⟨by omega, le_refl _, le_refl _⟩
  rcases lt_or_gt_of_ne (hv _ h21) with hneg | hpos
  · exact hneg
  · exfalso
    have hbal := eq_half_of_balanced hv heq
    have hge_all : ∀ p ∈ entries N, 0 < side a b c p := by
      intro p hp
      have hm := mem_entries.1 hp
      have hk1 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hm.2.1
      have hrk : (p.2 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast hm.2.2
      simp only [side] at hpos ⊢
      push_cast at hpos
      nlinarith
    have htot := total_add N
    have hpos_all : (entries N).filter (fun p => 0 < side a b c p) = entries N :=
      Finset.filter_true_of_mem hge_all
    rw [hpos_all] at hbal
    have hpos_tot := total_pos (by omega : 2 ≤ N)
    rw [pow_succ'] at htot
    omega

lemma case_N_eq_two {a b c : ℝ}
    (hv : ∀ p ∈ entries 2, side a b c p ≠ 0) :
    ∑ p ∈ (entries 2).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries 2).filter (fun p => side a b c p < 0), p.1.choose p.2 := by
  intro heq
  have hbal := eq_half_of_balanced hv heq
  have h21 : (2, 1) ∈ entries 2 := mem_entries.2 ⟨le_refl _, le_refl _, le_refl _⟩
  have hset : entries 2 = {(2, 1)} := by
    ext p
    simp only [mem_entries, Finset.mem_singleton]
    constructor
    · intro h; ext <;> dsimp <;> omega
    · rintro rfl; omega
  rw [hset, Finset.filter_singleton] at hbal
  split_ifs at hbal <;> simp at hbal

theorem main : H1 → H2 → OMA.R_mse_4815847_R2.H2 := by
  intro h1 h2 N hN a b c hab_mul hab_ne hv heq
  suffices hnorm : ∀ a' b' c' : ℝ,
      0 < a' → b' < 0 → a' + b' ≠ 0 →
      (∀ p ∈ entries N, side a' b' c' p ≠ 0) →
      ∑ p ∈ (entries N).filter (fun p => 0 < side a' b' c' p), p.1.choose p.2 ≠
        ∑ p ∈ (entries N).filter (fun p => side a' b' c' p < 0), p.1.choose p.2 by
    rcases lt_or_gt_of_ne (show a ≠ 0 from fun h => by rw [h, zero_mul] at hab_mul; exact lt_irrefl 0 hab_mul) with ha | ha
    · have hb : 0 < b := by nlinarith
      exact hnorm (-a) (-b) (-c) (by linarith) (by linarith) (fun h0 => hab_ne (by linarith))
        (neg_line_nonzero hv) (neg_line_balanced heq)
    · have hb : b < 0 := by nlinarith
      exact hnorm a b c ha hb hab_ne hv heq
  intro a' b' c' ha hb hab_ne' hv' heq'
  rcases lt_or_gt_of_ne hab_ne' with hab_neg | hab_pos
  · rcases lt_trichotomy (2 * a' + b') 0 with h2neg | h2zero | h2pos
    · exact case_two_a_add_b_neg hN ha hb h2neg hv' heq'
    · exact case_two_a_add_b_eq_zero hN ha h2zero hv' heq'
    · exact case_two_a_add_b_neg hN (a := -a' - b') (b := b') (c := -c')
        (by linarith) hb (by linarith) (reflect_line_nonzero hv') (reflect_line_balanced heq')
  · by_cases hN2 : N = 2
    · subst hN2; exact case_N_eq_two hv' heq'
    have hN3 : 3 ≤ N := by omega
    by_cases hslope : 0 ≤ a' + ((N : ℝ) - 3) * b'
    · exact large_slope_false hN3 ha hb hslope hv' heq'
    push Not at hslope
    have hN5 : 5 ≤ N := by
      by_contra hlt
      push Not at hlt
      have : (N : ℝ) ≤ 4 := by exact_mod_cast (show N ≤ 4 by omega)
      nlinarith
    have hapex := side_apex_neg (by omega) ha hab_pos hv' heq'
    have hmid := side_mid_pos hN ha hb hv' heq'
    have hbot := side_bottom_neg hN3 hb hv' heq'
    by_cases h2b : a' + 2 * b' ≤ 0
    · exact h1 N hN5 a' b' c' ha hb hab_pos h2b hv' hapex hmid hbot heq'
    · push Not at h2b
      have hN6 : 6 ≤ N := by
        by_contra hlt
        push Not at hlt
        have : (N : ℝ) = 5 := by exact_mod_cast (show N = 5 by omega)
        nlinarith
      exact h2 N hN6 a' b' c' ha hb h2b hslope hv' hapex hmid hbot heq'

end OMA.R_mse_4815847_R2_H2_R1
