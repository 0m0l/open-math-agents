import OMAStatements.S_mo_476403
import Mathlib

open Filter Asymptotics Complex
open scoped Topology

namespace OMA.Mo476403

noncomputable def a1 (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) ^ (-(1 / 3 : ℝ))

def block (k n : ℕ) : ℝ :=
  if 64 ^ (k + 1) ≤ n ∧ n < 64 ^ (k + 1) + 16 ^ (k + 1) then 1
  else if 64 ^ (k + 1) + 16 ^ (k + 1) ≤ n ∧ n < 64 ^ (k + 1) + 2 * 16 ^ (k + 1) then -1
  else 0

def a2 (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), block k n

noncomputable def a (n : ℕ) : ℝ := a1 n + a2 n

noncomputable def f (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (16 ^ (k + 1)),
    (((64 ^ (k + 1) + j : ℕ) : ℂ) ^ (-s) - ((64 ^ (k + 1) + 16 ^ (k + 1) + j : ℕ) : ℂ) ^ (-s))

noncomputable def D2 (s : ℂ) : ℂ := ∑' k : ℕ, f k s

noncomputable def D (s : ℂ) : ℂ := riemannZeta (s + (1 / 3 : ℂ)) + D2 s

lemma pow16_le_pow64 (k : ℕ) : 16 ^ k ≤ 64 ^ k :=
  Nat.pow_le_pow_left (by norm_num) k

lemma block_bound_lt (k : ℕ) : 64 ^ (k + 1) + 2 * 16 ^ (k + 1) < 64 ^ (k + 2) := by
  have h1 : 16 ^ (k + 1) ≤ 64 ^ (k + 1) := pow16_le_pow64 (k + 1)
  have h2 : 64 ^ (k + 2) = 64 * 64 ^ (k + 1) := by ring
  have h3 : 0 < 64 ^ (k + 1) := pow_pos (by norm_num) _
  omega

lemma block_disjoint {k₁ k₂ n : ℕ} (hk : k₁ ≠ k₂) (h₁ : block k₁ n ≠ 0) : block k₂ n = 0 := by
  have hmem : ∀ k, block k n ≠ 0 → 64 ^ (k + 1) ≤ n ∧ n < 64 ^ (k + 1) + 2 * 16 ^ (k + 1) := by
    intro k hk0
    unfold block at hk0
    split_ifs at hk0 with hA hB
    · exact ⟨hA.1, lt_trans hA.2 (by have : 0 < 16 ^ (k + 1) := pow_pos (by norm_num) _; omega)⟩
    · exact ⟨le_trans (Nat.le_add_right _ _) hB.1, hB.2⟩
    · exact False.elim (hk0 rfl)
  have hb₁ := hmem k₁ h₁
  by_contra h₂
  have hb₂ := hmem k₂ h₂
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · have hstep : k₁ + 2 ≤ k₂ + 1 := by omega
    have hpow : 64 ^ (k₁ + 2) ≤ 64 ^ (k₂ + 1) := Nat.pow_le_pow_right (by norm_num) hstep
    have := lt_of_lt_of_le (block_bound_lt k₁) hpow
    omega
  · exact hk heq
  · have hstep : k₂ + 2 ≤ k₁ + 1 := by omega
    have hpow : 64 ^ (k₂ + 2) ≤ 64 ^ (k₁ + 1) := Nat.pow_le_pow_right (by norm_num) hstep
    have := lt_of_lt_of_le (block_bound_lt k₂) hpow
    omega

lemma lt_pow64_succ (n : ℕ) : n < 64 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 64 ^ (n + 2) = 64 * 64 ^ (n + 1) := by ring
    omega

lemma block_eq_zero_of_ge {k n : ℕ} (hk : n + 1 ≤ k) : block k n = 0 := by
  have hlt : n < 64 ^ (k + 1) :=
    lt_of_lt_of_le (lt_pow64_succ n) (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold block
  split_ifs with hA hB
  · omega
  · omega
  · rfl

lemma a2_eq_sum_of_lt {n K : ℕ} (hK : n < 64 ^ (K + 1)) :
    a2 n = ∑ k ∈ Finset.range K, block k n := by
  unfold a2
  have hz : ∀ k, k ≥ min (n + 1) K → block k n = 0 := by
    intro k hk
    by_cases hkn : n + 1 ≤ k
    · exact block_eq_zero_of_ge hkn
    · have hKk : K ≤ k := by omega
      have hpow : 64 ^ (K + 1) ≤ 64 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      unfold block
      split_ifs with hA hB
      · omega
      · omega
      · rfl
  have h1 : ∑ k ∈ Finset.range (n + 1), block k n =
      ∑ k ∈ Finset.range (min (n + 1) K), block k n := by
    rw [← Finset.sum_subset (Finset.range_mono (min_le_left _ _))]
    intro k hk hkn
    rw [Finset.mem_range] at hk hkn
    exact hz k (by omega)
  have h2 : ∑ k ∈ Finset.range K, block k n =
      ∑ k ∈ Finset.range (min (n + 1) K), block k n := by
    rw [← Finset.sum_subset (Finset.range_mono (min_le_right _ _))]
    intro k hk hkn
    rw [Finset.mem_range] at hk hkn
    exact hz k (by omega)
  rw [h1, h2]

lemma abs_block_le_one (k n : ℕ) : |block k n| ≤ 1 := by
  unfold block
  split_ifs <;> norm_num

lemma abs_a2_le_one (n : ℕ) : |a2 n| ≤ 1 := by
  unfold a2
  by_cases h : ∃ k ∈ Finset.range (n + 1), block k n ≠ 0
  · obtain ⟨k₀, hk₀, hne⟩ := h
    rw [Finset.sum_eq_single k₀]
    · exact abs_block_le_one k₀ n
    · intro k _ hk
      exact block_disjoint hk.symm hne
    · intro hk0; exact False.elim (hk0 hk₀)
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    norm_num

lemma abs_a1_le_one (n : ℕ) : |a1 n| ≤ 1 := by
  unfold a1
  split_ifs with hn
  · norm_num
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)

lemma abs_a_le_two (n : ℕ) : |a n| ≤ 2 := by
  unfold a
  linarith [abs_add_le (a1 n) (a2 n), abs_a1_le_one n, abs_a2_le_one n]

lemma sum_Icc_block (k N : ℕ) :
    0 ≤ ∑ n ∈ Finset.Icc 1 N, block k n ∧
    ∑ n ∈ Finset.Icc 1 N, block k n ≤ (16 ^ (k + 1) : ℝ) ∧
    (N < 64 ^ (k + 1) → ∑ n ∈ Finset.Icc 1 N, block k n = 0) ∧
    (64 ^ (k + 1) + 2 * 16 ^ (k + 1) ≤ N + 1 → ∑ n ∈ Finset.Icc 1 N, block k n = 0) := by
  set A := 64 ^ (k + 1)
  set M := 16 ^ (k + 1)
  have hApos : 1 ≤ A := Nat.one_le_pow _ _ (by norm_num)
  let S1 := Finset.Icc 1 N ∩ Finset.Ico A (A + M)
  let S2 := Finset.Icc 1 N ∩ Finset.Ico (A + M) (A + 2 * M)
  have hsplit : ∑ n ∈ Finset.Icc 1 N, block k n = (S1.card : ℝ) - (S2.card : ℝ) := by
    have hfun : ∀ n, block k n =
        (if n ∈ Finset.Ico A (A + M) then (1 : ℝ) else 0) -
        (if n ∈ Finset.Ico (A + M) (A + 2 * M) then (1 : ℝ) else 0) := by
      intro n
      unfold block
      simp only [Finset.mem_Ico]
      split_ifs with h1 h2 h3 <;> try omega
      all_goals norm_num
    simp_rw [hfun, Finset.sum_sub_distrib, Finset.sum_boole]
    have hc1 : {x ∈ Finset.Icc 1 N | A ≤ x ∧ x < A + M} = S1 := by
      ext n; simp [S1, Finset.mem_Icc, Finset.mem_Ico]
    have hc2 : {x ∈ Finset.Icc 1 N | A + M ≤ x ∧ x < A + 2 * M} = S2 := by
      ext n; simp [S2, Finset.mem_Icc, Finset.mem_Ico]
    simp only [Finset.mem_Ico]
    rw [hc1, hc2]
  have hS1_le : S1.card ≤ M := by
    calc S1.card ≤ (Finset.Ico A (A + M)).card := Finset.card_le_card Finset.inter_subset_right
    _ = M := by simp
  have hS2_le : S2.card ≤ M := by
    calc S2.card ≤ (Finset.Ico (A + M) (A + 2 * M)).card := Finset.card_le_card Finset.inter_subset_right
    _ = M := by simp; omega
  have hS2_le_S1 : S2.card ≤ S1.card := by
    by_cases hN : N < A + M
    · have : S2 = ∅ := by
        ext n; simp [S2]; omega
      rw [this, Finset.card_empty]; exact Nat.zero_le _
    · have : S1 = Finset.Ico A (A + M) := by
        ext n; simp [S1]; omega
      rw [this]; simp; exact hS2_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsplit]
    have : (S2.card : ℝ) ≤ (S1.card : ℝ) := by exact_mod_cast hS2_le_S1
    linarith
  · rw [hsplit]
    have h1 : (S1.card : ℝ) ≤ (16 ^ (k + 1) : ℝ) := by
      simpa [M] using (Nat.cast_le (α := ℝ).mpr hS1_le)
    have h2 : (0 : ℝ) ≤ (S2.card : ℝ) := Nat.cast_nonneg _
    linarith
  · intro hlt
    have hs1 : S1 = ∅ := by ext n; simp [S1]; omega
    have hs2 : S2 = ∅ := by ext n; simp [S2]; omega
    rw [hsplit, hs1, hs2]; norm_num
  · intro hge
    have hs1 : S1 = Finset.Ico A (A + M) := by ext n; simp [S1]; omega
    have hs2 : S2 = Finset.Ico (A + M) (A + 2 * M) := by ext n; simp [S2]; omega
    rw [hsplit, hs1, hs2]
    simp only [Nat.card_Ico, add_tsub_cancel_left]
    have : A + 2 * M - (A + M) = M := by omega
    rw [this]; ring

lemma sum_Icc_block_peak (k : ℕ) :
    ∑ n ∈ Finset.Icc 1 (64 ^ (k + 1) + 16 ^ (k + 1) - 1), block k n = (16 ^ (k + 1) : ℝ) := by
  set A := 64 ^ (k + 1)
  set M := 16 ^ (k + 1)
  set N := A + M - 1
  have hApos : 1 ≤ A := Nat.one_le_pow _ _ (by norm_num)
  have hMpos : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
  have hsum : ∑ n ∈ Finset.Icc 1 N, block k n =
      ∑ n ∈ Finset.Ico A (A + M), (1 : ℝ) := by
    rw [← Finset.sum_subset (s₁ := Finset.Ico A (A + M)) (s₂ := Finset.Icc 1 N)]
    · refine Finset.sum_congr rfl ?_
      intro n hn
      rw [Finset.mem_Ico] at hn
      unfold block
      rw [if_pos hn]
    · intro n hn
      rw [Finset.mem_Ico] at hn
      rw [Finset.mem_Icc]
      omega
    · intro n hn hni
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_Ico] at hni
      unfold block
      split_ifs with h1 h2
      · exact False.elim (hni h1)
      · omega
      · rfl
  rw [hsum, Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul, mul_one]
  simp [M]

lemma pow16_eq_pow64_rpow (m : ℕ) : (16 ^ m : ℝ) = ((64 ^ m : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
  have h64 : ((64 ^ m : ℕ) : ℝ) = (4 : ℝ) ^ (3 * (m : ℝ)) := by
    push_cast
    rw [← Real.rpow_natCast, show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
  have h16 : (16 ^ m : ℝ) = (4 : ℝ) ^ (2 * (m : ℝ)) := by
    rw [← Real.rpow_natCast, show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
  rw [h64, h16, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

lemma partialSum_a2_bounds (x : ℝ) :
    0 ≤ OMA.S_mo_476403.partialSum a2 x ∧
    OMA.S_mo_476403.partialSum a2 x ≤ max x 0 ^ (2 / 3 : ℝ) := by
  unfold OMA.S_mo_476403.partialSum
  set N := ⌊x⌋₊
  have hcomm : ∑ n ∈ Finset.Icc 1 N, a2 n =
      ∑ k ∈ Finset.range (N + 1), ∑ n ∈ Finset.Icc 1 N, block k n := by
    have hrewrite : ∑ n ∈ Finset.Icc 1 N, a2 n =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range (N + 1), block k n := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [Finset.mem_Icc] at hn
      unfold a2
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N + 1))]
      intro k hk hkn
      rw [Finset.mem_range] at hk hkn
      exact block_eq_zero_of_ge (by omega)
    rw [hrewrite, Finset.sum_comm]
  rw [hcomm]
  constructor
  · exact Finset.sum_nonneg fun k _ => (sum_Icc_block k N).1
  · by_cases h : ∃ k ∈ Finset.range (N + 1), ∑ n ∈ Finset.Icc 1 N, block k n ≠ 0
    · obtain ⟨k₀, hk₀, hne⟩ := h
      have hge : 64 ^ (k₀ + 1) ≤ N := by
        by_contra hlt
        exact hne ((sum_Icc_block k₀ N).2.2.1 (by omega))
      have hlt2 : N + 1 < 64 ^ (k₀ + 1) + 2 * 16 ^ (k₀ + 1) := by
        by_contra hge2
        exact hne ((sum_Icc_block k₀ N).2.2.2 (by omega))
      rw [Finset.sum_eq_single k₀]
      · have hleM := (sum_Icc_block k₀ N).2.1
        have hM_eq : (16 ^ (k₀ + 1) : ℝ) = ((64 ^ (k₀ + 1) : ℕ) : ℝ) ^ (2 / 3 : ℝ) :=
          pow16_eq_pow64_rpow (k₀ + 1)
        have hN_le_x : ((64 ^ (k₀ + 1) : ℕ) : ℝ) ≤ max x 0 := by
          have h1 : ((64 ^ (k₀ + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hge
          have h2 : (N : ℝ) ≤ max x 0 := by
            by_cases hx : 0 ≤ x
            · rw [max_eq_left hx]; exact Nat.floor_le hx
            · have : N = 0 := Nat.floor_eq_zero.mpr (lt_of_le_of_lt (le_of_not_ge hx) zero_lt_one)
              rw [this, Nat.cast_zero]; exact le_max_right x 0
          linarith
        calc ∑ n ∈ Finset.Icc 1 N, block k₀ n
            ≤ (16 ^ (k₀ + 1) : ℝ) := hleM
          _ = ((64 ^ (k₀ + 1) : ℕ) : ℝ) ^ (2 / 3 : ℝ) := hM_eq
          _ ≤ max x 0 ^ (2 / 3 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hN_le_x (by norm_num)
      · intro k _ hk
        by_contra hk0
        have hk_ge : 64 ^ (k + 1) ≤ N := by
          by_contra hc; exact hk0 ((sum_Icc_block k N).2.2.1 (by omega))
        have hk_lt : N + 1 < 64 ^ (k + 1) + 2 * 16 ^ (k + 1) := by
          by_contra hc; exact hk0 ((sum_Icc_block k N).2.2.2 (by omega))
        rcases lt_trichotomy k k₀ with hlt | heq | hgt
        · have := lt_of_lt_of_le (block_bound_lt k)
            (Nat.pow_le_pow_right (by norm_num) (by omega : k + 2 ≤ k₀ + 1))
          omega
        · exact hk heq
        · have := lt_of_lt_of_le (block_bound_lt k₀)
            (Nat.pow_le_pow_right (by norm_num) (by omega : k₀ + 2 ≤ k + 1))
          omega
      · intro hk0; exact False.elim (hk0 hk₀)
    · push_neg at h
      rw [Finset.sum_eq_zero h]
      exact Real.rpow_nonneg (le_max_right x 0) _

lemma partialSum_a2_peak (k : ℕ) :
    OMA.S_mo_476403.partialSum a2 (64 ^ (k + 1) + 16 ^ (k + 1) - 1 : ℕ) = (16 ^ (k + 1) : ℝ) := by
  set N := 64 ^ (k + 1) + 16 ^ (k + 1) - 1
  unfold OMA.S_mo_476403.partialSum
  rw [Nat.floor_natCast]
  have hcomm : ∑ n ∈ Finset.Icc 1 N, a2 n =
      ∑ j ∈ Finset.range (N + 1), ∑ n ∈ Finset.Icc 1 N, block j n := by
    have hrewrite : ∑ n ∈ Finset.Icc 1 N, a2 n =
        ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (N + 1), block j n := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [Finset.mem_Icc] at hn
      unfold a2
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N + 1))]
      intro j hj hjn
      rw [Finset.mem_range] at hj hjn
      exact block_eq_zero_of_ge (by omega)
    rw [hrewrite, Finset.sum_comm]
  rw [hcomm]
  have hk_mem : k ∈ Finset.range (N + 1) := by
    rw [Finset.mem_range]
    have hA := Nat.one_le_pow (k + 1) 64 (by norm_num)
    have hM := Nat.one_le_pow (k + 1) 16 (by norm_num)
    have : k < 64 ^ (k + 1) := lt_pow64_succ k
    omega
  have hAk : 1 ≤ 64 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hMk : 1 ≤ 16 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [Finset.sum_eq_single k]
  · exact sum_Icc_block_peak k
  · intro j _ hjk
    rcases lt_trichotomy j k with hlt | heq | hgt
    · have hbd := lt_of_lt_of_le (block_bound_lt j)
        (Nat.pow_le_pow_right (by norm_num) (by omega : j + 2 ≤ k + 1))
      exact (sum_Icc_block j N).2.2.2 (by dsimp [N]; omega)
    · exact False.elim (hjk heq)
    · have hbd := lt_of_lt_of_le (block_bound_lt k)
        (Nat.pow_le_pow_right (by norm_num) (by omega : k + 2 ≤ j + 1))
      have h16_le_64 : 16 ^ (k + 1) ≤ 64 ^ (k + 1) := pow16_le_pow64 (k + 1)
      exact (sum_Icc_block j N).2.2.1 (by dsimp [N]; omega)
  · intro hk0; exact False.elim (hk0 hk_mem)

lemma rpow_two_thirds_ineq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    2 / 3 * b ^ (-(1 / 3 : ℝ)) * (b - a) ≤ b ^ (2 / 3 : ℝ) - a ^ (2 / 3 : ℝ) := by
  set x := a ^ (1 / 3 : ℝ)
  set y := b ^ (1 / 3 : ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg ha _
  have hy : 0 < y := Real.rpow_pos_of_pos hb _
  have ha_eq : a = x ^ 3 := by
    simp only [x, ← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  have hb_eq : b = y ^ 3 := by
    simp only [y, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb)]
    norm_num
  have ha23 : a ^ (2 / 3 : ℝ) = x ^ 2 := by
    simp only [x, ← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  have hb23 : b ^ (2 / 3 : ℝ) = y ^ 2 := by
    simp only [y, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb)]
    norm_num
  have hbm13 : b ^ (-(1 / 3 : ℝ)) = y⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hb)]
  rw [ha23, hb23, hbm13, ha_eq, hb_eq]
  have hpoly : 0 ≤ (x - y) ^ 2 * (2 * x + y) := by positivity
  have hid : (x - y) ^ 2 * (2 * x + y) = 2 * x ^ 3 + y ^ 3 - 3 * x ^ 2 * y := by ring
  have h1 : 2 * (y ^ 3 - x ^ 3) ≤ 3 * y * (y ^ 2 - x ^ 2) := by linarith
  have h2 : 2 / 3 * y⁻¹ * (y ^ 3 - x ^ 3) ≤ y ^ 2 - x ^ 2 := by
    have hmul : (2 / 3 * y⁻¹ * (y ^ 3 - x ^ 3)) * y ≤ (y ^ 2 - x ^ 2) * y := by
      calc (2 / 3 * y⁻¹ * (y ^ 3 - x ^ 3)) * y
          = (2 / 3) * (y⁻¹ * y) * (y ^ 3 - x ^ 3) := by ring
        _ = (2 / 3) * (y ^ 3 - x ^ 3) := by rw [inv_mul_cancel₀ (ne_of_gt hy), mul_one]
        _ ≤ (y ^ 2 - x ^ 2) * y := by linarith
    exact le_of_mul_le_mul_right hmul hy
  exact h2

lemma partialSum_a1_bounds (x : ℝ) :
    0 ≤ OMA.S_mo_476403.partialSum a1 x ∧
    OMA.S_mo_476403.partialSum a1 x ≤ 3 / 2 * max x 0 ^ (2 / 3 : ℝ) ∧
    (0 ≤ x → 3 / 2 * (x ^ (2 / 3 : ℝ) - 1) ≤ OMA.S_mo_476403.partialSum a1 x) := by
  unfold OMA.S_mo_476403.partialSum
  set N := ⌊x⌋₊
  have hnonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 N, a1 n := by
    refine Finset.sum_nonneg fun n _ => ?_
    unfold a1
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hupper : ∑ n ∈ Finset.Icc 1 N, a1 n ≤ 3 / 2 * (N : ℝ) ^ (2 / 3 : ℝ) := by
    have hstep : ∀ n ∈ Finset.Icc 1 N,
        a1 n ≤ 3 / 2 * ((n : ℝ) ^ (2 / 3 : ℝ) - ((n - 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      unfold a1
      rw [if_neg (by omega)]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hnm1 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hineq := rpow_two_thirds_ineq hnm1 hn0
      have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub hn.1, Nat.cast_one]; ring
      rw [hsub, mul_one] at hineq
      linarith
    have hsum_le : ∑ n ∈ Finset.Icc 1 N, a1 n ≤
        ∑ n ∈ Finset.Icc 1 N, 3 / 2 * ((n : ℝ) ^ (2 / 3 : ℝ) - ((n - 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) :=
      Finset.sum_le_sum hstep
    have htele : ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ (2 / 3 : ℝ) - ((n - 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) =
        (N : ℝ) ^ (2 / 3 : ℝ) := by
      induction N with
      | zero => simp
      | succ N ih =>
        have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext m; simp [Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc])]
        rw [ih]
        simp only [Nat.add_sub_cancel]
        ring
    rw [← Finset.mul_sum, htele] at hsum_le
    exact hsum_le
  have hlower : 3 / 2 * (((N + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) - 1) ≤ ∑ n ∈ Finset.Icc 1 N, a1 n := by
    have hstep : ∀ n ∈ Finset.Icc 1 N,
        3 / 2 * (((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)) ≤ a1 n := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      unfold a1
      rw [if_neg (by omega)]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hnp1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hineq := rpow_two_thirds_ineq hnp1 hn0
      have hsub : (n : ℝ) - ((n + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
      rw [hsub] at hineq
      linarith
    have hsum_le :
        ∑ n ∈ Finset.Icc 1 N, 3 / 2 * (((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 N, a1 n :=
      Finset.sum_le_sum hstep
    have htele : ∑ n ∈ Finset.Icc 1 N, (((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)) =
        ((N + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) - 1 := by
      induction N with
      | zero => simp
      | succ N ih =>
        have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext m; simp [Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc]), ih]
        ring
    rw [← Finset.mul_sum, htele] at hsum_le
    exact hsum_le
  refine ⟨hnonneg, ?_, ?_⟩
  · have hN_le : (N : ℝ) ≤ max x 0 := by
      by_cases hx : 0 ≤ x
      · rw [max_eq_left hx]; exact Nat.floor_le hx
      · have : N = 0 := Nat.floor_eq_zero.mpr (lt_of_le_of_lt (le_of_not_ge hx) zero_lt_one)
        rw [this, Nat.cast_zero]; exact le_max_right x 0
    calc ∑ n ∈ Finset.Icc 1 N, a1 n
        ≤ 3 / 2 * (N : ℝ) ^ (2 / 3 : ℝ) := hupper
      _ ≤ 3 / 2 * max x 0 ^ (2 / 3 : ℝ) := by
          gcongr
  · intro hx
    have hx_le : x ≤ ((N + 1 : ℕ) : ℝ) := by
      push_cast; exact le_of_lt (Nat.lt_floor_add_one x)
    calc 3 / 2 * (x ^ (2 / 3 : ℝ) - 1)
        ≤ 3 / 2 * (((N + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) - 1) := by
          gcongr
      _ ≤ ∑ n ∈ Finset.Icc 1 N, a1 n := hlower

lemma partialSum_add (x : ℝ) :
    OMA.S_mo_476403.partialSum a x =
    OMA.S_mo_476403.partialSum a1 x + OMA.S_mo_476403.partialSum a2 x := by
  unfold OMA.S_mo_476403.partialSum a
  exact Finset.sum_add_distrib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/35192a9fc2bb9b808b8368e6c62b9a0ab09138d1/proofs/mo-330067.lean#L49-L53 (via LTS Wiki)
lemma hasDerivAt_ofReal_cpow (c : ℂ) (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (u : ℂ) ^ (c - 1)) u := by
  have h := ((hasDerivAt_id (u : ℂ)).cpow_const (c := c)
    (Complex.ofReal_mem_slitPlane.mpr hu)).comp_ofReal
  simpa using h

lemma norm_f_le (k : ℕ) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖f k s‖ ≤ ‖s‖ * (1 / 2 : ℝ) ^ (k + 1) := by
  unfold f
  have hterm : ∀ j ∈ Finset.range (16 ^ (k + 1)),
      ‖((64 ^ (k + 1) + j : ℕ) : ℂ) ^ (-s) -
        ((64 ^ (k + 1) + 16 ^ (k + 1) + j : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * (16 ^ (k + 1) : ℝ) / (512 ^ (k + 1) : ℝ) := by
    intro j hj
    set u : ℝ := ((64 ^ (k + 1) + j : ℕ) : ℝ)
    set v : ℝ := ((64 ^ (k + 1) + 16 ^ (k + 1) + j : ℕ) : ℝ)
    have hu_ge : (64 ^ (k + 1) : ℝ) ≤ u := by
      simp only [u]; exact_mod_cast Nat.le_add_right _ _
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
    have hM1 : 1 ≤ 16 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have huv : u ≤ v := by
      simp only [u, v]; exact_mod_cast (by omega : 64 ^ (k + 1) + j ≤ 64 ^ (k + 1) + 16 ^ (k + 1) + j)
    have hderiv : ∀ t ∈ Set.Icc u v,
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t := by
      intro t ht
      exact hasDerivAt_ofReal_cpow (-s) t (lt_of_lt_of_le hu_pos ht.1)
    have hbound : ∀ t ∈ Set.Icc u v,
        ‖-s * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ / (512 ^ (k + 1) : ℝ) := by
      intro t ht
      have ht_ge : (64 ^ (k + 1) : ℝ) ≤ t := le_trans hu_ge ht.1
      have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre : (-s - 1).re ≤ -(3 / 2 : ℝ) := by
        simp only [sub_re, neg_re, one_re]; linarith
      have hpow_le : t ^ (-s - 1).re ≤ (64 ^ (k + 1) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        calc t ^ (-s - 1).re
            ≤ t ^ (-(3 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by
                have h64 : (1 : ℝ) ≤ 64 ^ (k + 1) := by
                  exact_mod_cast Nat.one_le_pow (k + 1) 64 (by norm_num)
                linarith) hre
          _ ≤ (64 ^ (k + 1) : ℝ) ^ (-(3 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) ht_ge (by norm_num)
      have h512 : (64 ^ (k + 1) : ℝ) ^ (-(3 / 2 : ℝ)) = (512 ^ (k + 1) : ℝ)⁻¹ := by
        have h64_eq : (64 : ℝ) ^ (k + 1) = ((8 : ℝ) ^ (k + 1)) ^ (2 : ℕ) := by
          rw [show (64 : ℝ) = 8 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
        have h512_eq : (512 : ℝ) ^ (k + 1) = ((8 : ℝ) ^ (k + 1)) ^ (3 : ℕ) := by
          rw [show (512 : ℝ) = 8 ^ 3 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
        rw [h64_eq, h512_eq, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        rw [show (2 : ℕ) * -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (by positivity), Real.rpow_natCast]
      rw [h512] at hpow_le
      calc ‖s‖ * t ^ (-s - 1).re ≤ ‖s‖ * (512 ^ (k + 1) : ℝ)⁻¹ := by
            gcongr
        _ = ‖s‖ / (512 ^ (k + 1) : ℝ) := by rw [div_eq_mul_inv]
    have hmvt : ‖((v : ℂ) ^ (-s)) - ((u : ℂ) ^ (-s))‖ ≤
        (‖s‖ / (512 ^ (k + 1) : ℝ)) * (v - u) :=
      norm_image_sub_le_of_norm_deriv_le_segment'
        (fun t ht => (hderiv t ht).hasDerivWithinAt)
        (fun t ht => hbound t (Set.Ico_subset_Icc_self ht)) v (Set.right_mem_Icc.mpr huv)
    have hvu : v - u = (16 ^ (k + 1) : ℝ) := by
      simp only [u, v]; push_cast; ring
    rw [norm_sub_rev] at hmvt
    rw [hvu] at hmvt
    simpa [u, v, div_mul_eq_mul_div] using hmvt
  have hsum : ‖f k s‖ ≤ ∑ _j ∈ Finset.range (16 ^ (k + 1)),
      ‖s‖ * (16 ^ (k + 1) : ℝ) / (512 ^ (k + 1) : ℝ) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hpow : ((16 ^ (k + 1) : ℕ) : ℝ) * (‖s‖ * (16 ^ (k + 1) : ℝ) / (512 ^ (k + 1) : ℝ)) =
      ‖s‖ * (1 / 2 : ℝ) ^ (k + 1) := by
    have h256 : (16 : ℝ) ^ (k + 1) * (16 : ℝ) ^ (k + 1) / (512 : ℝ) ^ (k + 1) =
        (1 / 2 : ℝ) ^ (k + 1) := by
      rw [← mul_pow, ← div_pow]
      congr 1
      norm_num
    push_cast
    calc (16 ^ (k + 1) : ℝ) * (‖s‖ * (16 ^ (k + 1) : ℝ) / (512 ^ (k + 1) : ℝ))
        = ‖s‖ * ((16 ^ (k + 1) : ℝ) * (16 ^ (k + 1) : ℝ) / (512 ^ (k + 1) : ℝ)) := by ring
      _ = ‖s‖ * (1 / 2 : ℝ) ^ (k + 1) := by rw [h256]
  exact hsum.trans_eq hpow

lemma f_differentiable (k : ℕ) : Differentiable ℂ (f k) := by
  unfold f
  have h64 : 1 ≤ 64 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  have h16 : 1 ≤ 16 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  refine Differentiable.fun_sum fun j _ => Differentiable.sub ?_ ?_
  · refine Differentiable.const_cpow differentiable_id.neg (Or.inl ?_)
    exact_mod_cast (by omega : 64 ^ (k + 1) + j ≠ 0)
  · refine Differentiable.const_cpow differentiable_id.neg (Or.inl ?_)
    exact_mod_cast (by omega : 64 ^ (k + 1) + 16 ^ (k + 1) + j ≠ 0)

lemma summable_f {s : ℂ} (hs : 1 / 2 ≤ s.re) : Summable (fun k => f k s) := by
  have hgeo : Summable (fun k : ℕ => ‖s‖ * (1 / 2 : ℝ) ^ (k + 1)) := by
    have hg : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ', mul_assoc] using hg.mul_left (‖s‖ * (1 / 2 : ℝ))
  exact Summable.of_norm_bounded hgeo (fun k => norm_f_le k hs)

lemma D2_analyticAt {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) : AnalyticAt ℂ D2 s₀ := by
  set r : ℝ := (s₀.re - 1 / 2) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  set U := Metric.ball s₀ r
  have hU_re : ∀ s ∈ U, 1 / 2 ≤ s.re ∧ ‖s‖ ≤ ‖s₀‖ + r := by
    intro s hs
    have hdist : ‖s - s₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
    have hre1 : 1 / 2 ≤ s.re := by
      have hab := (abs_lt.mp (hre.trans_lt hdist)).1
      dsimp [r] at hab
      linarith
    have hnorm : ‖s‖ ≤ ‖s₀‖ + r := by
      have htri : ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
      rw [htri]
      linarith [norm_add_le (s - s₀) s₀]
    exact ⟨hre1, hnorm⟩
  have hsum : ∀ s ∈ U, Summable (fun k => f k s) :=
    fun s hs => summable_f (hU_re s hs).1
  have htluo : TendstoLocallyUniformlyOn
      (fun N s => ∑ k ∈ Finset.range N, f k s) D2 atTop U := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hgeo : Tendsto (fun N : ℕ => 2 * (‖s₀‖ + r) * (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) := by
        simpa [pow_succ] using h0.mul_const (1 / 2 : ℝ)
      simpa using h1.const_mul (2 * (‖s₀‖ + r))
    filter_upwards [hgeo.eventually (gt_mem_nhds hε)] with N hN s hs
    have htail : D2 s - ∑ k ∈ Finset.range N, f k s = ∑' k, f (k + N) s := by
      unfold D2
      rw [← (hsum s hs).sum_add_tsum_nat_add N]
      ring
    rw [dist_eq_norm, htail]
    have hsumm_tail : Summable (fun k => f (k + N) s) :=
      (hsum s hs).comp_injective (fun a b h => by omega)
    have hbd_tail : ∀ k, ‖f (k + N) s‖ ≤ (‖s₀‖ + r) * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := by
      intro k
      calc ‖f (k + N) s‖
          ≤ ‖s‖ * (1 / 2 : ℝ) ^ (k + N + 1) := norm_f_le (k + N) (hU_re s hs).1
        _ ≤ (‖s₀‖ + r) * (1 / 2 : ℝ) ^ (k + N + 1) := by
            gcongr; exact (hU_re s hs).2
        _ = (‖s₀‖ + r) * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := by
            rw [show k + N + 1 = (N + 1) + k by omega, pow_add]; ring
    have hsumm_geo : Summable (fun k => (‖s₀‖ + r) * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc ‖∑' k, f (k + N) s‖
        ≤ ∑' k, ‖f (k + N) s‖ := norm_tsum_le_tsum_norm hsumm_tail.norm
      _ ≤ ∑' k, (‖s₀‖ + r) * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k :=
          hsumm_tail.norm.tsum_le_tsum hbd_tail hsumm_geo
      _ = 2 * (‖s₀‖ + r) * (1 / 2 : ℝ) ^ (N + 1) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring
      _ < ε := hN
  have hdiffOn : DifferentiableOn ℂ D2 U :=
    htluo.differentiableOn (Eventually.of_forall fun N =>
      (Differentiable.fun_sum fun k _ => f_differentiable k).differentiableOn)
      Metric.isOpen_ball
  exact (hdiffOn.analyticOnNhd Metric.isOpen_ball) s₀ (Metric.mem_ball_self hr)

lemma hasSum_a1 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (a1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s)
      (riemannZeta (s + (1 / 3 : ℂ))) := by
  have hs' : 1 < (s + (1 / 3 : ℂ)).re := by
    have hre : (1 / 3 : ℂ).re = 1 / 3 := by norm_num
    rw [Complex.add_re, hre]
    linarith
  have htsum := zeta_eq_tsum_one_div_nat_add_one_cpow hs'
  have hsumm : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (s + (1 / 3 : ℂ))) := by
    have h0 : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (s + (1 / 3 : ℂ))) :=
      Complex.summable_one_div_nat_cpow.mpr hs'
    simpa only [Function.comp_def, Nat.cast_succ, one_div] using
      h0.comp_injective Nat.succ_injective
  have hzeta : HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (s + (1 / 3 : ℂ)))
      (riemannZeta (s + (1 / 3 : ℂ))) := by
    rw [htsum]; exact hsumm.hasSum
  refine hzeta.congr_fun fun n => ?_
  unfold a1
  rw [if_neg (Nat.succ_ne_zero n)]
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hcpow1 : Complex.ofReal (((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) =
      ((n + 1 : ℕ) : ℂ) ^ (-(1 / 3 : ℂ)) := by
    rw [Complex.ofReal_cpow (le_of_lt hn_pos)]
    push_cast; rfl
  change Complex.ofReal (((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) / ((n + 1 : ℕ) : ℂ) ^ s =
    1 / ((n : ℂ) + 1) ^ (s + (1 / 3 : ℂ))
  rw [hcpow1, Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv, one_mul,
    ← Complex.cpow_neg, ← Complex.cpow_neg, ← Complex.cpow_add _ _ (by norm_cast)]
  push_cast
  rw [one_div, ← Complex.cpow_neg]
  congr 1
  ring

lemma hasSum_a2 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) (D2 s) := by
  set g : ℕ → ℂ := fun n => (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s
  have hbd : ∀ n : ℕ, ‖g n‖ ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ s.re := by
    intro n
    simp only [g, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    gcongr
    exact abs_a2_le_one (n + 1)
  have hs_real : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ s.re) := by
    simpa only [Function.comp_def, Nat.cast_succ, one_div] using
      (Real.summable_one_div_nat_rpow.mpr hs).comp_injective Nat.succ_injective
  have hsumm : Summable g := Summable.of_norm_bounded hs_real hbd
  have hpart : ∀ K : ℕ, ∑ n ∈ Finset.range (64 ^ (K + 1) - 1), g n = ∑ k ∈ Finset.range K, f k s := by
    intro K
    have hsub : ∀ n ∈ Finset.range (64 ^ (K + 1) - 1),
        g n = ∑ k ∈ Finset.range K, (block k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hA : 1 ≤ 64 ^ (K + 1) := Nat.one_le_pow _ _ (by norm_num)
      simp only [g, a2_eq_sum_of_lt (by omega : n + 1 < 64 ^ (K + 1))]
      push_cast
      rw [Finset.sum_div]
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hbd_k := lt_of_lt_of_le (block_bound_lt k)
      (Nat.pow_le_pow_right (by norm_num) (by omega : k + 2 ≤ K + 1))
    set A := 64 ^ (k + 1)
    set M := 16 ^ (k + 1)
    have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by norm_num)
    have hsplit_sum : ∑ n ∈ Finset.range (64 ^ (K + 1) - 1),
        (block k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s =
        ∑ n ∈ Finset.Ico A (A + M), (1 : ℂ) / (n : ℂ) ^ s -
        ∑ n ∈ Finset.Ico (A + M) (A + 2 * M), (1 : ℂ) / (n : ℂ) ^ s := by
      have hterm : ∀ n, (block k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s =
          (if n + 1 ∈ Finset.Ico A (A + M) then (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s else 0) -
          (if n + 1 ∈ Finset.Ico (A + M) (A + 2 * M) then (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s else 0) := by
        intro n
        unfold block
        simp only [Finset.mem_Ico]
        split_ifs with h1 h2 h3 <;> simp_all <;> try omega
        all_goals ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      · rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hn ⊢; exact hn.2
        · intro a₁ _ a₂ _ h; omega
        · intro m hm; simp only [Finset.mem_Ico] at hm
          refine ⟨m - 1, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          refine ⟨by omega, by omega, by omega⟩
        · intro n _; rfl
      · rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hn ⊢; exact hn.2
        · intro a₁ _ a₂ _ h; omega
        · intro m hm; simp only [Finset.mem_Ico] at hm
          refine ⟨m - 1, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          refine ⟨by omega, by omega, by omega⟩
        · intro n _; rfl
    rw [hsplit_sum]
    have h1 : ∑ n ∈ Finset.Ico A (A + M), (1 : ℂ) / (n : ℂ) ^ s =
        ∑ j ∈ Finset.range M, ((A + j : ℕ) : ℂ) ^ (-s) := by
      refine Finset.sum_bij (fun n hn => n - A) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
      · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_Ico] at ha₁ ha₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        refine ⟨A + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn; rw [Finset.mem_Ico] at hn
        rw [show A + (n - A) = n by omega, Complex.cpow_neg, one_div]
    have h2 : ∑ n ∈ Finset.Ico (A + M) (A + 2 * M), (1 : ℂ) / (n : ℂ) ^ s =
        ∑ j ∈ Finset.range M, ((A + M + j : ℕ) : ℂ) ^ (-s) := by
      refine Finset.sum_bij (fun n hn => n - (A + M)) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
      · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_Ico] at ha₁ ha₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        refine ⟨A + M + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn; rw [Finset.mem_Ico] at hn
        rw [show A + M + (n - (A + M)) = n by omega, Complex.cpow_neg, one_div]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    rfl
  have htend1 : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (64 ^ (K + 1) - 1), g n) atTop (𝓝 (∑' n, g n)) := by
    have hsub : Tendsto (fun K : ℕ => 64 ^ (K + 1) - 1) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun N => ⟨N, fun K hK => ?_⟩
      have := lt_pow64_succ K
      omega
    exact hsumm.hasSum.tendsto_sum_nat.comp hsub
  have htend2 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, f k s) atTop (𝓝 (D2 s)) :=
    (summable_f (by linarith)).hasSum.tendsto_sum_nat
  have heq : ∑' n, g n = D2 s := by
    refine tendsto_nhds_unique htend1 ?_
    simpa [hpart] using htend2
  rw [← heq]
  exact hsumm.hasSum

lemma meromorphicAt_riemannZeta_shift :
    MeromorphicAt (fun z : ℂ => riemannZeta (z + (1 / 3 : ℂ))) ((2 / 3 : ℝ) : ℂ) := by
  have hfn : (fun z : ℂ => riemannZeta (z + (1 / 3 : ℂ))) = fun z : ℂ =>
      ((z + (1 / 3 : ℂ)) * completedRiemannZeta₀ (z + (1 / 3 : ℂ)) - 1 -
        (z + (1 / 3 : ℂ)) / (1 - (z + (1 / 3 : ℂ)))) /
      (2 * (Real.pi : ℂ) ^ (-(z + (1 / 3 : ℂ)) / 2) *
        Complex.Gamma ((z + (1 / 3 : ℂ)) / 2 + 1)) := by
    ext z; exact riemannZeta_eq_mul_completedRiemannZeta₀ (z + (1 / 3 : ℂ))
  rw [hfn]
  have hshift : AnalyticAt ℂ (fun z : ℂ => z + (1 / 3 : ℂ)) ((2 / 3 : ℝ) : ℂ) := by fun_prop
  have hcomp_entire : Differentiable ℂ (fun z : ℂ => completedRiemannZeta₀ (z + (1 / 3 : ℂ))) :=
    fun z => (differentiable_completedZeta₀ (z + 1 / 3)).comp z
      (differentiableAt_id.add (differentiableAt_const _))
  have hcomp : AnalyticAt ℂ (fun z : ℂ => completedRiemannZeta₀ (z + (1 / 3 : ℂ)))
      ((2 / 3 : ℝ) : ℂ) :=
    (hcomp_entire.differentiableOn.analyticOnNhd isOpen_univ) _ (Set.mem_univ _)
  have hnum : MeromorphicAt (fun z : ℂ =>
      (z + (1 / 3 : ℂ)) * completedRiemannZeta₀ (z + (1 / 3 : ℂ)) - 1 -
        (z + (1 / 3 : ℂ)) / (1 - (z + (1 / 3 : ℂ)))) ((2 / 3 : ℝ) : ℂ) := by
    refine ((hshift.mul hcomp).sub analyticAt_const).meromorphicAt.sub ?_
    exact hshift.meromorphicAt.div (analyticAt_const.sub hshift).meromorphicAt
  have hpi : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-(z + (1 / 3 : ℂ)) / 2))
      ((2 / 3 : ℝ) : ℂ) := by
    have hd : Differentiable ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-(z + (1 / 3 : ℂ)) / 2)) :=
      Differentiable.const_cpow
        ((differentiable_id.add (differentiable_const _)).neg.div_const 2)
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact (hd.differentiableOn.analyticOnNhd isOpen_univ) _ (Set.mem_univ _)
  have hgamma : AnalyticAt ℂ (fun z : ℂ => Complex.Gamma ((z + (1 / 3 : ℂ)) / 2 + 1))
      ((2 / 3 : ℝ) : ℂ) := by
    have hopen : IsOpen {z : ℂ | 0 < ((z + (1 / 3 : ℂ)) / 2 + 1).re} :=
      isOpen_lt continuous_const (by fun_prop)
    have hdiff : DifferentiableOn ℂ (fun z : ℂ => Complex.Gamma ((z + (1 / 3 : ℂ)) / 2 + 1))
        {z : ℂ | 0 < ((z + (1 / 3 : ℂ)) / 2 + 1).re} := by
      intro z hz
      have hne : ∀ m : ℕ, (z + (1 / 3 : ℂ)) / 2 + 1 ≠ -(m : ℂ) := by
        intro m hm
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        have : (0 : ℝ) < -(m : ℝ) := hre ▸ hz
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact ((Complex.differentiableAt_Gamma _ hne).comp z
        (((differentiableAt_id.add (differentiableAt_const _)).div_const 2).add
          (differentiableAt_const 1))).differentiableWithinAt
    have hmem : ((2 / 3 : ℝ) : ℂ) ∈ {z : ℂ | 0 < ((z + (1 / 3 : ℂ)) / 2 + 1).re} := by
      simp only [Set.mem_setOf_eq, add_re, div_re, ofReal_re, one_re, re_ofNat, im_ofNat,
        zero_div, add_zero]
      norm_num
    exact (hdiff.analyticOnNhd hopen) _ hmem
  have hden : MeromorphicAt (fun z : ℂ =>
      2 * (Real.pi : ℂ) ^ (-(z + (1 / 3 : ℂ)) / 2) *
        Complex.Gamma ((z + (1 / 3 : ℂ)) / 2 + 1)) ((2 / 3 : ℝ) : ℂ) :=
    ((analyticAt_const.mul hpi).mul hgamma).meromorphicAt
  exact hnum.div hden

end OMA.Mo476403

theorem OMA.solution : type_of% @OMA.S_mo_476403.main := by
  refine ⟨OMA.Mo476403.a, (2 / 3 : ℝ), (1 : ℝ), OMA.Mo476403.D, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · refine IsBigO.of_bound 2 (Eventually.of_forall fun n => ?_)
    simpa [Real.norm_eq_abs] using OMA.Mo476403.abs_a_le_two n
  · intro ε hε
    have ha1 : OMA.Mo476403.a =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
      IsBigO.of_bound 2 (Eventually.of_forall fun n => by
        simpa [Real.norm_eq_abs] using OMA.Mo476403.abs_a_le_two n)
    refine ha1.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 (le_of_lt hε)
    simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ε)] using hpow
  · refine IsBigO.of_bound (5 / 2 : ℝ) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [OMA.Mo476403.partialSum_add]
    have ha1 := OMA.Mo476403.partialSum_a1_bounds x
    have ha2 := OMA.Mo476403.partialSum_a2_bounds x
    rw [max_eq_left hx] at ha1 ha2
    have hnn : 0 ≤ OMA.S_mo_476403.partialSum OMA.Mo476403.a1 x +
        OMA.S_mo_476403.partialSum OMA.Mo476403.a2 x := add_nonneg ha1.1 ha2.1
    have hle : OMA.S_mo_476403.partialSum OMA.Mo476403.a1 x +
        OMA.S_mo_476403.partialSum OMA.Mo476403.a2 x ≤ 5 / 2 * x ^ (2 / 3 : ℝ) := by
      linarith [ha1.2.1, ha2.2]
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
    exact hle
  · intro s hs
    have h1 := OMA.Mo476403.hasSum_a1 hs
    have h2 := OMA.Mo476403.hasSum_a2 hs
    have hadd := h1.add h2
    refine hadd.congr_fun fun n => ?_
    simp only [OMA.Mo476403.a, Complex.ofReal_add, add_div]
  · intro s hs
    have hD2 : MeromorphicAt OMA.Mo476403.D2 s :=
      (OMA.Mo476403.D2_analyticAt (by linarith)).meromorphicAt
    by_cases hsc : s = ((2 / 3 : ℝ) : ℂ)
    · subst hsc
      exact OMA.Mo476403.meromorphicAt_riemannZeta_shift.add hD2
    · have hne1 : s + (1 / 3 : ℂ) ≠ 1 := by
        intro heq; apply hsc; push_cast at heq ⊢; linear_combination heq
      have hdiff_zeta : DifferentiableOn ℂ (fun z => riemannZeta (z + (1 / 3 : ℂ)))
          {z : ℂ | z + (1 / 3 : ℂ) ≠ 1} := by
        intro z hz
        exact ((differentiableAt_riemannZeta hz).comp z
          (differentiableAt_id.add (differentiableAt_const _))).differentiableWithinAt
      have hopen : IsOpen {z : ℂ | z + (1 / 3 : ℂ) ≠ 1} :=
        isOpen_ne.preimage (by fun_prop)
      have hana_zeta : AnalyticAt ℂ (fun z => riemannZeta (z + (1 / 3 : ℂ))) s :=
        (hdiff_zeta.analyticOnNhd hopen) s hne1
      exact hana_zeta.meromorphicAt.add hD2
  · intro s hs hsc
    have hD2 : AnalyticAt ℂ OMA.Mo476403.D2 s :=
      OMA.Mo476403.D2_analyticAt (by linarith)
    have hne1 : s + (1 / 3 : ℂ) ≠ 1 := by
      intro heq; apply hsc; push_cast at heq ⊢; linear_combination heq
    have hdiff_zeta : DifferentiableOn ℂ (fun z => riemannZeta (z + (1 / 3 : ℂ)))
        {z : ℂ | z + (1 / 3 : ℂ) ≠ 1} := by
      intro z hz
      exact ((differentiableAt_riemannZeta hz).comp z
        (differentiableAt_id.add (differentiableAt_const _))).differentiableWithinAt
    have hopen : IsOpen {z : ℂ | z + (1 / 3 : ℂ) ≠ 1} :=
      isOpen_ne.preimage (by fun_prop)
    have hana_zeta : AnalyticAt ℂ (fun z => riemannZeta (z + (1 / 3 : ℂ))) s :=
      (hdiff_zeta.analyticOnNhd hopen) s hne1
    exact hana_zeta.add hD2
  · have htend_shift : Tendsto (fun z : ℂ => z + (1 / 3 : ℂ))
        (𝓝[≠] ((2 / 3 : ℝ) : ℂ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun z : ℂ => z + (1 / 3 : ℂ)) ((2 / 3 : ℝ) : ℂ) := by fun_prop
        convert hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {((2 / 3 : ℝ) : ℂ)}ᶜ))
        push_cast; norm_num
      · filter_upwards [self_mem_nhdsWithin] with z hz
        intro heq
        apply hz
        change z = ((2 / 3 : ℝ) : ℂ)
        rw [← add_left_inj (1 / 3 : ℂ), heq]
        push_cast; norm_num
    have hzeta_lim : Tendsto (fun s : ℂ => (s - ((2 / 3 : ℝ) : ℂ)) * riemannZeta (s + (1 / 3 : ℂ)))
        (𝓝[≠] ((2 / 3 : ℝ) : ℂ)) (𝓝 (1 : ℂ)) := by
      have h := riemannZeta_residue_one.comp htend_shift
      refine h.congr' (Eventually.of_forall fun s => ?_)
      simp only [Function.comp_apply]
      have hsub : s + (1 / 3 : ℂ) - 1 = s - ((2 / 3 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub]
    have hD2_lim : Tendsto (fun s : ℂ => (s - ((2 / 3 : ℝ) : ℂ)) * OMA.Mo476403.D2 s)
        (𝓝[≠] ((2 / 3 : ℝ) : ℂ)) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℂ => s - ((2 / 3 : ℝ) : ℂ))
          (𝓝[≠] ((2 / 3 : ℝ) : ℂ)) (𝓝 0) := by
        have hc : ContinuousAt (fun s : ℂ => s - ((2 / 3 : ℝ) : ℂ)) ((2 / 3 : ℝ) : ℂ) := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hD2_cont : Tendsto OMA.Mo476403.D2 (𝓝[≠] ((2 / 3 : ℝ) : ℂ))
          (𝓝 (OMA.Mo476403.D2 ((2 / 3 : ℝ) : ℂ))) :=
        (OMA.Mo476403.D2_analyticAt (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0.mul hD2_cont
    have hD_lim := hzeta_lim.add hD2_lim
    refine (by simpa using hD_lim : Tendsto (fun s : ℂ => (s - ((2 / 3 : ℝ) : ℂ)) * riemannZeta (s + (1 / 3 : ℂ)) +
      (s - ((2 / 3 : ℝ) : ℂ)) * OMA.Mo476403.D2 s) (𝓝[≠] ((2 / 3 : ℝ) : ℂ)) (𝓝 (1 : ℂ))).congr'
      (Eventually.of_forall fun s => ?_)
    simp only [OMA.Mo476403.D, mul_add]
  · intro htend
    have hball := htend.eventually (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))
    rw [eventually_atTop] at hball
    obtain ⟨B, hB⟩ := hball
    obtain ⟨k, hk⟩ : ∃ k : ℕ, max B 8 ≤ ((64 ^ (k + 1) + 16 ^ (k + 1) - 1 : ℕ) : ℝ) := by
      obtain ⟨k, hk⟩ := exists_nat_gt (max B 8)
      refine ⟨k, le_trans (le_of_lt hk) ?_⟩
      have h1 : k < 64 ^ (k + 1) := OMA.Mo476403.lt_pow64_succ k
      have h2 : 1 ≤ 16 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast (by omega : k ≤ 64 ^ (k + 1) + 16 ^ (k + 1) - 1)
    set x : ℝ := ((64 ^ (k + 1) + 16 ^ (k + 1) - 1 : ℕ) : ℝ)
    have hxB : B ≤ x := le_trans (le_max_left B 8) hk
    have hx8 : 8 ≤ x := le_trans (le_max_right B 8) hk
    have hx0 : 0 ≤ x := by linarith
    have hdist := hB x hxB
    rw [Real.dist_eq, abs_lt] at hdist
    have hx_pos : 0 < x := by linarith
    have hx23_ge : 4 ≤ x ^ (2 / 3 : ℝ) := by
      have h4 : (4 : ℝ) = (8 : ℝ) ^ (2 / 3 : ℝ) := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h4]
      exact Real.rpow_le_rpow (by norm_num) hx8 (by norm_num)
    have hx_le_pow : x ≤ (5 / 4 : ℝ) * (64 ^ (k + 1) : ℝ) := by
      have h16_64 : (16 ^ (k + 1) : ℝ) ≤ (1 / 4 : ℝ) * (64 ^ (k + 1) : ℝ) := by
        have h4le : (4 : ℝ) ^ (k + 1) ≥ 4 := by
          have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (k + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          simpa using this
        have : (16 : ℝ) ^ (k + 1) * 4 ≤ (64 : ℝ) ^ (k + 1) := by
          have hpow : (16 : ℝ) ^ (k + 1) * 4 ^ (k + 1) = (64 : ℝ) ^ (k + 1) := by
            rw [← mul_pow]; norm_num
          nlinarith [show (0 : ℝ) ≤ 16 ^ (k + 1) by positivity]
        linarith
      have h64_1 : 1 ≤ 64 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hx_le : x ≤ (64 ^ (k + 1) : ℝ) + (16 ^ (k + 1) : ℝ) := by
        simp only [x]
        exact_mod_cast Nat.sub_le (64 ^ (k + 1) + 16 ^ (k + 1)) 1
      linarith
    have hx23_le : x ^ (2 / 3 : ℝ) ≤ (5 / 4 : ℝ) * (16 ^ (k + 1) : ℝ) := by
      have h64_16 : (64 ^ (k + 1) : ℝ) ^ (2 / 3 : ℝ) = (16 ^ (k + 1) : ℝ) := by
        simpa using (OMA.Mo476403.pow16_eq_pow64_rpow (k + 1)).symm
      have h54_23 : (5 / 4 : ℝ) ^ (2 / 3 : ℝ) ≤ (5 / 4 : ℝ) :=
        Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
      calc x ^ (2 / 3 : ℝ)
          ≤ ((5 / 4 : ℝ) * (64 ^ (k + 1) : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow hx0 hx_le_pow (by norm_num)
        _ = (5 / 4 : ℝ) ^ (2 / 3 : ℝ) * (64 ^ (k + 1) : ℝ) ^ (2 / 3 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ (5 / 4 : ℝ) * (16 ^ (k + 1) : ℝ) := by
            rw [h64_16]; gcongr
    have ha1_lb := (OMA.Mo476403.partialSum_a1_bounds x).2.2 hx0
    have ha2_eq : OMA.S_mo_476403.partialSum OMA.Mo476403.a2 x = (16 ^ (k + 1) : ℝ) := by
      simpa [x] using OMA.Mo476403.partialSum_a2_peak k
    have ha_lb : 3 / 2 * (x ^ (2 / 3 : ℝ) - 1) + (4 / 5 : ℝ) * x ^ (2 / 3 : ℝ) ≤
        OMA.S_mo_476403.partialSum OMA.Mo476403.a x := by
      rw [OMA.Mo476403.partialSum_add, ha2_eq]
      linarith
    have hdenom : 0 < (1 / (2 / 3 : ℝ)) * x ^ (2 / 3 : ℝ) := by positivity
    have hval_ge : 5 / 4 < OMA.S_mo_476403.partialSum OMA.Mo476403.a x / ((1 / (2 / 3 : ℝ)) * x ^ (2 / 3 : ℝ)) := by
      rw [lt_div_iff₀ hdenom]
      have h1 : (1 / (2 / 3 : ℝ)) * x ^ (2 / 3 : ℝ) = 3 / 2 * x ^ (2 / 3 : ℝ) := by ring
      rw [h1]
      linarith
    linarith [hdist.2]
