import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R3
import Mathlib

-- Reduction Erdos542.erdos_542.variants.only_two.R3.H2.R1 of step Erdos542.erdos_542.variants.only_two.R3.H2
-- Credit: @trnrhx

/-!
# Erdős 542 small denominators: `2 ≤ a ≤ 6` proved for `n > 250000`, split at `a = 7` and `8 ≤ a ≤ 28`
-/

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R3_H2_R1

open Finset

def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 250000 < n → Erdos542.IsLcmFree n A → 7 ∈ A →
    (∑ a ∈ A, (1 : ℝ) / a) ≤ 1

def H2 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 250000 < n → Erdos542.IsLcmFree n A →
    (∃ a ∈ A, 8 ≤ a ∧ a ≤ 28) → (∑ a ∈ A, (1 : ℝ) / a) ≤ 1

lemma inv_le_log_sub {c : ℕ} (hc : 2 ≤ c) :
    (1 : ℝ) / c ≤ Real.log c - Real.log ((c : ℝ) - 1) := by
  have hc1 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hpos : (0 : ℝ) < (c : ℝ) - 1 := by linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((c : ℝ) - 1) / c by positivity)
  rw [Real.log_div hpos.ne' hcpos.ne'] at h
  have e : ((c : ℝ) - 1) / c - 1 = -(1 / c) := by field_simp; ring
  linarith

lemma tail_le_log (m : ℕ) (_hm : 1 ≤ m) (n : ℕ) (hmn : m ≤ n) :
    ∑ c ∈ Ioc m n, (1 : ℝ) / c ≤ Real.log n - Real.log m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn]
    have h := inv_le_log_sub (c := n + 1) (by omega)
    push_cast at h ⊢
    have e : ((n : ℝ) + 1 - 1) = n := by ring
    rw [e] at h
    linarith

lemma log_succ_sub_le_inv {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k : ℝ) + 1) - Real.log k ≤ 1 / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / k by positivity)
  rw [Real.log_div (by linarith) hkpos.ne'] at h
  have e : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
  linarith

lemma log_le_tail (x y : ℕ) (_hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.log ((y : ℝ) + 1) - Real.log ((x : ℝ) + 1) ≤ ∑ k ∈ Ioc x y, (1 : ℝ) / k := by
  induction y, hxy using Nat.le_induction with
  | base => simp
  | succ y hxy ih =>
    rw [Finset.sum_Ioc_succ_top hxy]
    have h := log_succ_sub_le_inv (k := y + 1) (by omega)
    push_cast at h ⊢
    linarith

lemma log_three_halves_lt : Real.log (3 / 2 : ℝ) < 41 / 100 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 41 / 100 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_five_thirds_lt : Real.log (5 / 3 : ℝ) < 52 / 100 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 52 / 100 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_div_bound (x y : ℕ) (c : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 0 < c)
    (hxy : (x : ℝ) ≤ c * ((y : ℝ) + 1)) :
    Real.log x - Real.log y ≤ Real.log c + 1 / y := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have h1 : Real.log x ≤ Real.log c + Real.log ((y : ℝ) + 1) := by
    rw [← Real.log_mul hc.ne' (by positivity)]
    exact Real.log_le_log hxpos hxy
  have h2 := log_succ_sub_le_inv hy
  linarith

lemma not_dvd_d_tail (d : ℕ) (hd : 2 ≤ d) (a b : ℕ) (ha : d ≤ a) (hab : a ≤ b) :
    ∑ m ∈ (Ioc a b).filter (fun m => m % d ≠ 0), (1 : ℝ) / m ≤
      (((d : ℝ) - 1) / d) * (Real.log b - Real.log a) + 1 / a := by
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hsplit :
      ∑ m ∈ (Ioc a b).filter (fun m => m % d ≠ 0), (1 : ℝ) / m +
        ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % d ≠ 0)), (1 : ℝ) / m =
      ∑ m ∈ Ioc a b, (1 : ℝ) / m :=
    Finset.sum_filter_add_sum_filter_not (Ioc a b) (fun m => m % d ≠ 0) (fun m => (1 : ℝ) / m)
  have htot := tail_le_log a (by omega) b hab
  have hfilt : (Ioc a b).filter (fun m => ¬ (m % d ≠ 0)) =
      (Ioc (a / d) (b / d)).image (fun k => d * k) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_image, not_not]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hdiv : d ∣ m := Nat.dvd_of_mod_eq_zero h3
      refine ⟨m / d, ⟨?_, ?_⟩, Nat.mul_div_cancel' hdiv⟩
      · exact Nat.div_lt_div_of_lt_of_dvd hdiv h1
      · exact Nat.div_le_div_right h2
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, Nat.mul_mod_right d k⟩
      · have := Nat.lt_mul_div_succ a hdpos
        nlinarith
      · exact le_trans (Nat.mul_le_mul_left d h2) (Nat.mul_div_le b d)
  have hsumd : ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % d ≠ 0)), (1 : ℝ) / m =
      (1 / (d : ℝ)) * ∑ k ∈ Ioc (a / d) (b / d), (1 : ℝ) / k := by
    rw [hfilt, Finset.sum_image]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
    · intro k _ k' _ h
      dsimp only at h
      exact Nat.eq_of_mul_eq_mul_left hdpos h
  have hlow := log_le_tail (a / d) (b / d) ((Nat.le_div_iff_mul_le hdpos).mpr (by omega))
    (Nat.div_le_div_right hab)
  have hapos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have had : ((a / d : ℕ) : ℝ) + 1 ≤ ((a : ℝ) + d) / d := by
    have h1 : d * (a / d) ≤ a := Nat.mul_div_le a d
    have h1R : (d : ℝ) * (a / d : ℕ) ≤ a := by exact_mod_cast h1
    rw [le_div_iff₀ hdR]
    linarith
  have hbd : (b : ℝ) / d ≤ ((b / d : ℕ) : ℝ) + 1 := by
    have h1 : b < d * (b / d + 1) := Nat.lt_mul_div_succ b hdpos
    have h1R : (b : ℝ) < d * ((b / d : ℕ) + 1) := by exact_mod_cast h1
    rw [div_le_iff₀ hdR]
    linarith
  have hlogb : Real.log ((b : ℝ) / d) ≤ Real.log (((b / d : ℕ) : ℝ) + 1) :=
    Real.log_le_log (by positivity) hbd
  have hloga : Real.log (((a / d : ℕ) : ℝ) + 1) ≤ Real.log (((a : ℝ) + d) / d) :=
    Real.log_le_log (by positivity) had
  rw [Real.log_div hbpos.ne' hdR.ne'] at hlogb
  rw [Real.log_div (by positivity) hdR.ne'] at hloga
  have hlog_err : Real.log ((a : ℝ) + d) - Real.log a ≤ d / a := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((a : ℝ) + d) / a by positivity)
    rw [Real.log_div (by positivity) hapos.ne'] at h
    have e : ((a : ℝ) + d) / a - 1 = d / a := by field_simp; ring
    linarith
  have hsumd_low : (1 / (d : ℝ)) * (Real.log (((b / d : ℕ) : ℝ) + 1) - Real.log (((a / d : ℕ) : ℝ) + 1)) ≤
      ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % d ≠ 0)), (1 : ℝ) / m := by
    rw [hsumd]
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  have hd_ge : (1 / (d : ℝ)) * (Real.log b - Real.log a) - 1 / a ≤
      ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % d ≠ 0)), (1 : ℝ) / m := by
    have h1 : Real.log b - Real.log a - d / a ≤
        Real.log (((b / d : ℕ) : ℝ) + 1) - Real.log (((a / d : ℕ) : ℝ) + 1) := by linarith
    have heq : (1 / (d : ℝ)) * (Real.log b - Real.log a) - 1 / a =
        (1 / (d : ℝ)) * (Real.log b - Real.log a - d / a) := by
      field_simp
    rw [heq]
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) hsumd_low
  have hfrac : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / d := by field_simp
  have hsum_id : (1 / (d : ℝ)) * (Real.log b - Real.log a) + (((d : ℝ) - 1) / d) * (Real.log b - Real.log a) =
      Real.log b - Real.log a := by
    rw [← add_mul, ← hfrac]; ring
  linarith

set_option maxHeartbeats 2000000 in
lemma small_mem_le_one (d : ℕ) (hd2 : 2 ≤ d) (hd6 : d ≤ 6) (n : ℕ) (hn : 250000 < n)
    (A : Finset ℕ) (hA : Erdos542.IsLcmFree n A) (hdA : d ∈ A) :
    ∑ a ∈ A, (1 : ℝ) / a ≤ 1 := by
  obtain ⟨hAsub, hpair⟩ := hA
  have hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n := fun a ha => mem_Icc.mp (hAsub ha)
  have hprop : ∀ a ∈ A.erase d, 1 ≤ a ∧ a ≤ n ∧ a % d ≠ 0 := by
    intro a ha
    rw [mem_erase] at ha
    obtain ⟨hne, haA⟩ := ha
    obtain ⟨ha1, haN⟩ := hmem a haA
    have hlcm : n < Nat.lcm d a := hpair hdA haA (Ne.symm hne)
    have hndvd : ¬ d ∣ a := by
      intro hd
      have h1 : Nat.lcm d a ∣ a := Nat.lcm_dvd hd dvd_rfl
      have h2 := Nat.le_of_dvd (by omega) h1
      omega
    exact ⟨ha1, haN, fun hmod => hndvd (Nat.dvd_of_mod_eq_zero hmod)⟩
  let w : ℕ → ℝ := fun m =>
    if n < 2 * m then (1 : ℝ) / m
    else if n < 3 * m then (1 : ℝ) / (2 * m)
    else if n < 5 * m then (1 : ℝ) / (6 * m)
    else 0
  have hw_nonneg : ∀ m : ℕ, 0 ≤ w m := by
    intro m; dsimp [w]; split_ifs <;> positivity
  let M : ℕ → Finset ℕ := fun a =>
    ((Icc 1 5).filter (fun j => j * a ≤ n ∧ (j * a) % d ≠ 0)).image (fun j => j * a)
  have hM_sub : ∀ a ∈ A.erase d, M a ⊆ (Icc 1 n).filter (fun m => m % d ≠ 0) := by
    intro a ha m hm
    obtain ⟨ha1, _, _⟩ := hprop a ha
    simp only [M, mem_filter, mem_image, mem_Icc] at hm
    obtain ⟨j, ⟨⟨hj1, _⟩, hjn, hjm⟩, rfl⟩ := hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), hjn⟩, hjm⟩
  have hM_disj : (A.erase d : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    change Disjoint (M a) (M b)
    rw [Finset.disjoint_left]
    intro m hma hmb
    simp only [M, mem_filter, mem_image, mem_Icc] at hma hmb
    obtain ⟨ja, ⟨⟨hja1, _⟩, _⟩, rfl⟩ := hma
    obtain ⟨jb, ⟨⟨hjb1, _⟩, _⟩, hjb⟩ := hmb
    have haA : a ∈ A := (mem_erase.mp ha).2
    have hbA : b ∈ A := (mem_erase.mp hb).2
    have hpos : 0 < ja * a := Nat.mul_pos (by omega) (hmem a haA).1
    have hdvd : Nat.lcm a b ∣ ja * a :=
      Nat.lcm_dvd (dvd_mul_left a ja) (hjb ▸ dvd_mul_left b jb)
    have hle := Nat.le_of_dvd hpos hdvd
    have hlcm := hpair haA hbA hab
    omega
  have hM_cover : ∀ a ∈ A.erase d, (1 : ℝ) / a ≤ ∑ m ∈ M a, w m := by
    intro a ha
    obtain ⟨ha1, haN, ha_mod⟩ := hprop a ha
    have haA : a ∈ A := (mem_erase.mp ha).2
    have hne_da : d ≠ a := fun h => by subst h; exact (mem_erase.mp ha).1 rfl
    have hlcm : n < Nat.lcm d a := hpair hdA haA hne_da
    have haP : (0 : ℝ) < a := by exact_mod_cast ha1
    have hw1 : n < 2 * a → w a = 1 / a := fun h => by dsimp [w]; rw [if_pos h]
    have hw2_1 : ¬ n < 2 * a → n < 3 * a → w a = 1 / (2 * a) := fun h1 h2 => by
      dsimp [w]; rw [if_neg h1, if_pos h2]
    have hw2_2 : 2 * a ≤ n → n < 3 * a → w (2 * a) = 1 / (2 * a) := fun h1 h2 => by
      have hgt : n < 2 * (2 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hw3_1 : ¬ n < 3 * a → n < 4 * a → w a = 1 / (6 * a) := fun h1 h2 => by
      have h0 : ¬ n < 2 * a := by omega
      have h5' : n < 5 * a := by omega
      dsimp [w]; rw [if_neg h0, if_neg h1, if_pos h5']
    have hw3_2 : 3 * a ≤ n → n < 4 * a → w (2 * a) = 1 / (2 * a) := fun h1 h2 => by
      have hgt : n < 2 * (2 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hw3_3 : 3 * a ≤ n → n < 4 * a → w (3 * a) = 1 / (3 * a) := fun h1 h2 => by
      have hgt : n < 2 * (3 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hw4_1 : 4 * a ≤ n → n < 5 * a → w a = 1 / (6 * a) := fun h1 h2 => by
      have h0 : ¬ n < 2 * a := by omega
      have h1' : ¬ n < 3 * a := by omega
      dsimp [w]; rw [if_neg h0, if_neg h1', if_pos h2]
    have hw4_2 : 4 * a ≤ n → n < 5 * a → w (2 * a) = 1 / (4 * a) := fun h1 h2 => by
      have h0 : ¬ n < 2 * (2 * a) := by omega
      have h3' : n < 3 * (2 * a) := by omega
      dsimp [w]; rw [if_neg h0, if_pos h3']; push_cast; ring
    have hw4_3 : 4 * a ≤ n → n < 5 * a → w (3 * a) = 1 / (3 * a) := fun h1 h2 => by
      have hgt : n < 2 * (3 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hw4_4 : 4 * a ≤ n → n < 5 * a → w (4 * a) = 1 / (4 * a) := fun h1 h2 => by
      have hgt : n < 2 * (4 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hw5_2 : 5 * a ≤ n → n < 6 * a → w (2 * a) = 1 / (4 * a) := fun h1 h2 => by
      have h0 : ¬ n < 2 * (2 * a) := by omega
      have h3' : n < 3 * (2 * a) := by omega
      dsimp [w]; rw [if_neg h0, if_pos h3']; push_cast; ring
    have hw5_3 : 5 * a ≤ n → n < 6 * a → w (3 * a) = 1 / (3 * a) := fun h1 h2 => by
      have hgt : n < 2 * (3 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hw5_4 : 5 * a ≤ n → n < 6 * a → w (4 * a) = 1 / (4 * a) := fun h1 h2 => by
      have hgt : n < 2 * (4 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hw5_5 : 5 * a ≤ n → n < 6 * a → w (5 * a) = 1 / (5 * a) := fun h1 h2 => by
      have hgt : n < 2 * (5 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hcover_gen : n < 6 * a → (∀ j : ℕ, 1 ≤ j → j ≤ 5 → j * a ≤ n → (j * a) % d ≠ 0) →
        (1 : ℝ) / a ≤ ∑ m ∈ M a, w m := by
      intro ha6n hjmod
      by_cases h2 : n < 2 * a
      · have haM : a ∈ M a := by
          simp only [M, mem_filter, mem_image, mem_Icc]
          exact ⟨1, ⟨⟨by omega, by omega⟩, by omega, by simpa using hjmod 1 (by omega) (by omega) (by omega)⟩, by ring⟩
        calc (1 : ℝ) / a = w a := (hw1 h2).symm
          _ ≤ ∑ m ∈ M a, w m := Finset.single_le_sum (fun m _ => hw_nonneg m) haM
      · by_cases h3 : n < 3 * a
        · have hsub : {a, 2 * a} ⊆ M a := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            simp only [M, mem_filter, mem_image, mem_Icc]
            rcases hx with rfl | rfl
            · exact ⟨1, ⟨⟨by omega, by omega⟩, by omega, by simpa using hjmod 1 (by omega) (by omega) (by omega)⟩, by ring⟩
            · exact ⟨2, ⟨⟨by omega, by omega⟩, by omega, hjmod 2 (by omega) (by omega) (by omega)⟩, rfl⟩
          have hsum : ∑ m ∈ ({a, 2 * a} : Finset ℕ), w m = w a + w (2 * a) := by rw [Finset.sum_pair (by omega)]
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nonneg m)
          rw [hsum, hw2_1 h2 h3, hw2_2 (by omega) h3] at hle
          linarith [show (1 : ℝ) / a = 1 / (2 * a) + 1 / (2 * a) by field_simp; ring]
        · by_cases h4 : n < 4 * a
          · have hsub : {a, 2 * a, 3 * a} ⊆ M a := by
              intro x hx
              simp only [mem_insert, mem_singleton] at hx
              simp only [M, mem_filter, mem_image, mem_Icc]
              rcases hx with rfl | rfl | rfl
              · exact ⟨1, ⟨⟨by omega, by omega⟩, by omega, by simpa using hjmod 1 (by omega) (by omega) (by omega)⟩, by ring⟩
              · exact ⟨2, ⟨⟨by omega, by omega⟩, by omega, hjmod 2 (by omega) (by omega) (by omega)⟩, rfl⟩
              · exact ⟨3, ⟨⟨by omega, by omega⟩, by omega, hjmod 3 (by omega) (by omega) (by omega)⟩, rfl⟩
            have hsum : ∑ m ∈ ({a, 2 * a, 3 * a} : Finset ℕ), w m = w a + (w (2 * a) + w (3 * a)) := by
              rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nonneg m)
            rw [hsum, hw3_1 h3 h4, hw3_2 (by omega) h4, hw3_3 (by omega) h4] at hle
            have hgoal : (1 : ℝ) / a = 1 / (6 * a) + (1 / (2 * a) + 1 / (3 * a)) := by field_simp; ring
            linarith
          · by_cases h5 : n < 5 * a
            · have hsub : {a, 2 * a, 3 * a, 4 * a} ⊆ M a := by
                intro x hx
                simp only [mem_insert, mem_singleton] at hx
                simp only [M, mem_filter, mem_image, mem_Icc]
                rcases hx with rfl | rfl | rfl | rfl
                · exact ⟨1, ⟨⟨by omega, by omega⟩, by omega, by simpa using hjmod 1 (by omega) (by omega) (by omega)⟩, by ring⟩
                · exact ⟨2, ⟨⟨by omega, by omega⟩, by omega, hjmod 2 (by omega) (by omega) (by omega)⟩, rfl⟩
                · exact ⟨3, ⟨⟨by omega, by omega⟩, by omega, hjmod 3 (by omega) (by omega) (by omega)⟩, rfl⟩
                · exact ⟨4, ⟨⟨by omega, by omega⟩, by omega, hjmod 4 (by omega) (by omega) (by omega)⟩, rfl⟩
              have hsum : ∑ m ∈ ({a, 2 * a, 3 * a, 4 * a} : Finset ℕ), w m =
                  w a + (w (2 * a) + (w (3 * a) + w (4 * a))) := by
                rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nonneg m)
              rw [hsum, hw4_1 (by omega) h5, hw4_2 (by omega) h5, hw4_3 (by omega) h5, hw4_4 (by omega) h5] at hle
              have hgoal : (1 : ℝ) / a = 1 / (6 * a) + (1 / (4 * a) + (1 / (3 * a) + 1 / (4 * a))) := by
                field_simp; ring
              linarith
            · have hsub : {2 * a, 3 * a, 4 * a, 5 * a} ⊆ M a := by
                intro x hx
                simp only [mem_insert, mem_singleton] at hx
                simp only [M, mem_filter, mem_image, mem_Icc]
                rcases hx with rfl | rfl | rfl | rfl
                · exact ⟨2, ⟨⟨by omega, by omega⟩, by omega, hjmod 2 (by omega) (by omega) (by omega)⟩, rfl⟩
                · exact ⟨3, ⟨⟨by omega, by omega⟩, by omega, hjmod 3 (by omega) (by omega) (by omega)⟩, rfl⟩
                · exact ⟨4, ⟨⟨by omega, by omega⟩, by omega, hjmod 4 (by omega) (by omega) (by omega)⟩, rfl⟩
                · exact ⟨5, ⟨⟨by omega, by omega⟩, by omega, hjmod 5 (by omega) (by omega) (by omega)⟩, rfl⟩
              have hsum : ∑ m ∈ ({2 * a, 3 * a, 4 * a, 5 * a} : Finset ℕ), w m =
                  w (2 * a) + (w (3 * a) + (w (4 * a) + w (5 * a))) := by
                rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nonneg m)
              rw [hsum, hw5_2 (by omega) ha6n, hw5_3 (by omega) ha6n,
                hw5_4 (by omega) ha6n, hw5_5 (by omega) ha6n] at hle
              have hdiff : 1 / (4 * (a : ℝ)) + (1 / (3 * a) + (1 / (4 * a) + 1 / (5 * a))) - 1 / a =
                  1 / (30 * a) := by field_simp; ring
              have hpos : (0 : ℝ) ≤ 1 / (30 * a) := by positivity
              linarith
    interval_cases d
    · have h2a : n < 2 * a := by
        have hd : Nat.lcm 2 a ∣ 2 * a := Nat.lcm_dvd (dvd_mul_right 2 a) (dvd_mul_left a 2)
        exact lt_of_lt_of_le hlcm (Nat.le_of_dvd (by omega) hd)
      apply hcover_gen (by omega)
      intro j hj1 hj5 hja
      have hj_lt : j < 2 := by nlinarith
      have hj1' : j = 1 := by omega
      subst hj1'; simpa using ha_mod
    · have h3a : n < 3 * a := by
        have hd : Nat.lcm 3 a ∣ 3 * a := Nat.lcm_dvd (dvd_mul_right 3 a) (dvd_mul_left a 3)
        exact lt_of_lt_of_le hlcm (Nat.le_of_dvd (by omega) hd)
      apply hcover_gen (by omega)
      intro j hj1 hj5 hja
      have hj_lt : j < 3 := by nlinarith
      have hj2 : j = 1 ∨ j = 2 := by omega
      rcases hj2 with rfl | rfl <;> omega
    · by_cases heven : a % 2 = 0
      · have hd2 : Nat.lcm 4 a ∣ 2 * a := Nat.lcm_dvd (by omega) (dvd_mul_left a 2)
        have h2a : n < 2 * a := lt_of_lt_of_le hlcm (Nat.le_of_dvd (by omega) hd2)
        apply hcover_gen (by omega)
        intro j hj1 hj5 hja
        have hj_lt : j < 2 := by nlinarith
        have hj1' : j = 1 := by omega
        subst hj1'; simpa using ha_mod
      · have h4a : n < 4 * a := by
          have hd : Nat.lcm 4 a ∣ 4 * a := Nat.lcm_dvd (dvd_mul_right 4 a) (dvd_mul_left a 4)
          exact lt_of_lt_of_le hlcm (Nat.le_of_dvd (by omega) hd)
        apply hcover_gen (by omega)
        intro j hj1 hj5 hja
        have hj_lt : j < 4 := by nlinarith
        have hj3 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj3 with rfl | rfl | rfl <;> omega
    · have h5a : n < 5 * a := by
        have hd : Nat.lcm 5 a ∣ 5 * a := Nat.lcm_dvd (dvd_mul_right 5 a) (dvd_mul_left a 5)
        exact lt_of_lt_of_le hlcm (Nat.le_of_dvd (by omega) hd)
      apply hcover_gen (by omega)
      intro j hj1 hj5 hja
      have hj_lt : j < 5 := by nlinarith
      have hj4 : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hj4 with rfl | rfl | rfl | rfl <;> omega
    · by_cases hdiv3 : a % 3 = 0
      · have hd2 : Nat.lcm 6 a ∣ 2 * a := Nat.lcm_dvd (by omega) (dvd_mul_left a 2)
        have h2a : n < 2 * a := lt_of_lt_of_le hlcm (Nat.le_of_dvd (by omega) hd2)
        apply hcover_gen (by omega)
        intro j hj1 hj5 hja
        have hj_lt : j < 2 := by nlinarith
        have hj1' : j = 1 := by omega
        subst hj1'; simpa using ha_mod
      · by_cases hdiv2 : a % 2 = 0
        · have hd3 : Nat.lcm 6 a ∣ 3 * a := Nat.lcm_dvd (by omega) (dvd_mul_left a 3)
          have h3a : n < 3 * a := lt_of_lt_of_le hlcm (Nat.le_of_dvd (by omega) hd3)
          apply hcover_gen (by omega)
          intro j hj1 hj5 hja
          have hj_lt : j < 3 := by nlinarith
          have hj2 : j = 1 ∨ j = 2 := by omega
          rcases hj2 with rfl | rfl <;> omega
        · have h6a : n < 6 * a := by
            have hd : Nat.lcm 6 a ∣ 6 * a := Nat.lcm_dvd (dvd_mul_right 6 a) (dvd_mul_left a 6)
            exact lt_of_lt_of_le hlcm (Nat.le_of_dvd (by omega) hd)
          apply hcover_gen (by omega)
          intro j hj1 hj5 hja
          have hj_lt : j < 6 := by nlinarith
          have hj5' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
          rcases hj5' with rfl | rfl | rfl | rfl | rfl <;> omega
  have hbiUnion : (A.erase d).biUnion M ⊆ (Icc 1 n).filter (fun m => m % d ≠ 0) :=
    Finset.biUnion_subset.mpr hM_sub
  have hsum_erase : ∑ a ∈ A.erase d, (1 : ℝ) / a ≤
      ∑ m ∈ (Icc 1 n).filter (fun m => m % d ≠ 0), w m := by
    calc ∑ a ∈ A.erase d, (1 : ℝ) / a
        ≤ ∑ a ∈ A.erase d, ∑ m ∈ M a, w m := Finset.sum_le_sum hM_cover
      _ = ∑ m ∈ (A.erase d).biUnion M, w m := (Finset.sum_biUnion hM_disj).symm
      _ ≤ ∑ m ∈ (Icc 1 n).filter (fun m => m % d ≠ 0), w m :=
          Finset.sum_le_sum_of_subset_of_nonneg hbiUnion (fun m _ _ => hw_nonneg m)
  let S1 := (Ioc (n / 2) n).filter (fun m => m % d ≠ 0)
  let S2 := (Ioc (n / 3) (n / 2)).filter (fun m => m % d ≠ 0)
  let S3 := (Ioc (n / 5) (n / 3)).filter (fun m => m % d ≠ 0)
  have hS_eq : ∑ m ∈ (Icc 1 n).filter (fun m => m % d ≠ 0), w m =
      ∑ m ∈ S1, (1 : ℝ) / m + (∑ m ∈ S2, (1 : ℝ) / (2 * m) + ∑ m ∈ S3, (1 : ℝ) / (6 * m)) := by
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [S1, S2, mem_filter, mem_Ioc] at hm1 hm2; omega
    have hdisj13 : Disjoint S1 S3 := by
      rw [Finset.disjoint_left]; intro m hm1 hm3
      simp only [S1, S3, mem_filter, mem_Ioc] at hm1 hm3; omega
    have hdisj23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro m hm2 hm3
      simp only [S2, S3, mem_filter, mem_Ioc] at hm2 hm3; omega
    have hUsub : S1 ∪ (S2 ∪ S3) ⊆ (Icc 1 n).filter (fun m => m % d ≠ 0) := by
      intro m hm
      simp only [S1, S2, S3, mem_union, mem_filter, mem_Ioc, mem_Icc] at hm ⊢
      rcases hm with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, by omega⟩, h3⟩
    have hzero : ∀ m ∈ (Icc 1 n).filter (fun m => m % d ≠ 0), m ∉ S1 ∪ (S2 ∪ S3) → w m = 0 := by
      intro m hm hnotin
      simp only [S1, S2, S3, mem_union, mem_filter, mem_Ioc, mem_Icc, not_or, not_and] at hm hnotin
      have hm5 : 5 * m ≤ n := by omega
      dsimp [w]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hsum_sub : ∑ m ∈ (Icc 1 n).filter (fun m => m % d ≠ 0), w m = ∑ m ∈ S1 ∪ (S2 ∪ S3), w m :=
      (Finset.sum_subset hUsub hzero).symm
    rw [hsum_sub, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj13⟩),
      Finset.sum_union hdisj23]
    have hs1 : ∑ m ∈ S1, w m = ∑ m ∈ S1, (1 : ℝ) / m := by
      apply Finset.sum_congr rfl; intro m hm
      simp only [S1, mem_filter, mem_Ioc] at hm; dsimp [w]; rw [if_pos (by omega)]
    have hs2 : ∑ m ∈ S2, w m = ∑ m ∈ S2, (1 : ℝ) / (2 * m) := by
      apply Finset.sum_congr rfl; intro m hm
      simp only [S2, mem_filter, mem_Ioc] at hm; dsimp [w]; rw [if_neg (by omega), if_pos (by omega)]
    have hs3 : ∑ m ∈ S3, w m = ∑ m ∈ S3, (1 : ℝ) / (6 * m) := by
      apply Finset.sum_congr rfl; intro m hm
      simp only [S3, mem_filter, mem_Ioc] at hm; dsimp [w]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [hs1, hs2, hs3]
  have hS1_bound : ∑ m ∈ S1, (1 : ℝ) / m ≤
      (((d : ℝ) - 1) / d) * (Real.log n - Real.log (n / 2 : ℕ)) + 1 / (n / 2 : ℕ) :=
    not_dvd_d_tail d hd2 (n / 2) n (by omega) (by omega)
  have hS2_bound : ∑ m ∈ S2, (1 : ℝ) / (2 * m) ≤
      (1 / 2) * ((((d : ℝ) - 1) / d) * (Real.log (n / 2 : ℕ) - Real.log (n / 3 : ℕ)) + 1 / (n / 3 : ℕ)) := by
    have hrew : ∑ m ∈ S2, (1 : ℝ) / (2 * m) = (1 / 2) * ∑ m ∈ S2, (1 : ℝ) / m := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [hrew]
    linarith [not_dvd_d_tail d hd2 (n / 3) (n / 2) (by omega) (by omega)]
  have hS3_bound : ∑ m ∈ S3, (1 : ℝ) / (6 * m) ≤
      (1 / 6) * ((((d : ℝ) - 1) / d) * (Real.log (n / 3 : ℕ) - Real.log (n / 5 : ℕ)) + 1 / (n / 5 : ℕ)) := by
    have hrew : ∑ m ∈ S3, (1 : ℝ) / (6 * m) = (1 / 6) * ∑ m ∈ S3, (1 : ℝ) / m := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [hrew]
    linarith [not_dvd_d_tail d hd2 (n / 5) (n / 3) (by omega) (by omega)]
  have hl1 : Real.log n - Real.log (n / 2 : ℕ) ≤ Real.log 2 + 1 / (n / 2 : ℕ) := by
    apply log_div_bound n (n / 2) 2 (by omega) (by omega) (by norm_num)
    have h1 : n < 2 * (n / 2 + 1) := Nat.lt_mul_div_succ n (by omega)
    have h1R : (n : ℝ) < 2 * ((n / 2 : ℕ) + 1) := by exact_mod_cast h1
    linarith
  have hl2 : Real.log (n / 2 : ℕ) - Real.log (n / 3 : ℕ) ≤ Real.log (3 / 2 : ℝ) + 1 / (n / 3 : ℕ) := by
    apply log_div_bound (n / 2) (n / 3) (3 / 2) (by omega) (by omega) (by norm_num)
    have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have h2 : n < 3 * (n / 3 + 1) := Nat.lt_mul_div_succ n (by omega)
    have h12R : (2 : ℝ) * (n / 2 : ℕ) < 3 * ((n / 3 : ℕ) + 1) := by exact_mod_cast (by omega : 2 * (n / 2) < 3 * (n / 3 + 1))
    linarith
  have hl3 : Real.log (n / 3 : ℕ) - Real.log (n / 5 : ℕ) ≤ Real.log (5 / 3 : ℝ) + 1 / (n / 5 : ℕ) := by
    apply log_div_bound (n / 3) (n / 5) (5 / 3) (by omega) (by omega) (by norm_num)
    have h1 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
    have h2 : n < 5 * (n / 5 + 1) := Nat.lt_mul_div_succ n (by omega)
    have h12R : (3 : ℝ) * (n / 3 : ℕ) < 5 * ((n / 5 : ℕ) + 1) := by exact_mod_cast (by omega : 3 * (n / 3) < 5 * (n / 5 + 1))
    linarith
  have hi1 : 1 / ((n / 2 : ℕ) : ℝ) ≤ 1 / 125000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 125000 ≤ n / 2))
  have hi2 : 1 / ((n / 3 : ℕ) : ℝ) ≤ 1 / 83333 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 83333 ≤ n / 3))
  have hi3 : 1 / ((n / 5 : ℕ) : ℝ) ≤ 1 / 50000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 50000 ≤ n / 5))
  have hl2d := Real.log_two_lt_d9
  have hl32 := log_three_halves_lt
  have hl53 := log_five_thirds_lt
  have hsplitA : ∑ a ∈ A, (1 : ℝ) / a = 1 / (d : ℝ) + ∑ a ∈ A.erase d, (1 : ℝ) / a := by
    rw [← Finset.add_sum_erase A _ hdA]
  interval_cases d <;> norm_num at * <;> linarith

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_only_two_R3.H2 := by
  intro h1 h2 n A hn hA ⟨a, haA, ha2, ha28⟩
  by_cases ha6 : a ≤ 6
  · exact small_mem_le_one a ha2 ha6 n hn A hA haA
  · by_cases ha7 : a = 7
    · subst ha7
      exact h1 n A hn hA haA
    · exact h2 n A hn hA ⟨a, haA, by omega, ha28⟩

end OMA.R_Erdos542_erdos_542_variants_only_two_R3_H2_R1
