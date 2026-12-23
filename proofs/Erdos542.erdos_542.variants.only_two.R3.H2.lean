import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R3
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

namespace Local542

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

end Local542

namespace Child0

-- Credit: @trnrhx
/-! Erdős 542, small denominator p = 7: weighted multiples j*a (j at most 6) avoiding multiples of 7 give a sum of reciprocals at most 1 for n > 250000. -/
open Finset

namespace OMA.OnlyTwoP7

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

lemma not_dvd_seven_tail (a b : ℕ) (ha : 7 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ (Ioc a b).filter (fun m => m % 7 ≠ 0), (1 : ℝ) / m ≤
      (6 / 7) * (Real.log b - Real.log a) + 1 / a := by
  have hsplit :
      ∑ m ∈ (Ioc a b).filter (fun m => m % 7 ≠ 0), (1 : ℝ) / m +
        ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 7 ≠ 0)), (1 : ℝ) / m =
      ∑ m ∈ Ioc a b, (1 : ℝ) / m :=
    Finset.sum_filter_add_sum_filter_not (Ioc a b) (fun m => m % 7 ≠ 0) (fun m => (1 : ℝ) / m)
  have htot := tail_le_log a (by omega) b hab
  have hfilt : (Ioc a b).filter (fun m => ¬ (m % 7 ≠ 0)) =
      (Ioc (a / 7) (b / 7)).image (fun k => 7 * k) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_image, not_not]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨m / 7, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hsum7 : ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 7 ≠ 0)), (1 : ℝ) / m =
      (1 / 7 : ℝ) * ∑ k ∈ Ioc (a / 7) (b / 7), (1 : ℝ) / k := by
    rw [hfilt, Finset.sum_image]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
    · intro k _ k' _ h
      dsimp only at h
      omega
  have hlow := log_le_tail (a / 7) (b / 7) (by omega) (Nat.div_le_div_right hab)
  have hapos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have ha7 : ((a / 7 : ℕ) : ℝ) + 1 ≤ ((a : ℝ) + 7) / 7 := by
    have h1 : 7 * (a / 7) ≤ a := Nat.mul_div_le a 7
    have h1R : (7 : ℝ) * (a / 7 : ℕ) ≤ a := by exact_mod_cast h1
    linarith
  have hb7 : (b : ℝ) / 7 ≤ ((b / 7 : ℕ) : ℝ) + 1 := by
    have h1 : b < 7 * (b / 7 + 1) := Nat.lt_mul_div_succ b (by omega)
    have h1R : (b : ℝ) < 7 * ((b / 7 : ℕ) + 1) := by exact_mod_cast h1
    linarith
  have hlogb : Real.log ((b : ℝ) / 7) ≤ Real.log (((b / 7 : ℕ) : ℝ) + 1) :=
    Real.log_le_log (by positivity) hb7
  have hloga : Real.log (((a / 7 : ℕ) : ℝ) + 1) ≤ Real.log (((a : ℝ) + 7) / 7) :=
    Real.log_le_log (by positivity) ha7
  rw [Real.log_div hbpos.ne' (by norm_num)] at hlogb
  rw [Real.log_div (by linarith) (by norm_num)] at hloga
  have hlog_err : Real.log ((a : ℝ) + 7) - Real.log a ≤ 7 / a := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((a : ℝ) + 7) / a by positivity)
    rw [Real.log_div (by linarith) hapos.ne'] at h
    have e : ((a : ℝ) + 7) / a - 1 = 7 / a := by field_simp; ring
    linarith
  have hsum7_low : (1 / 7 : ℝ) * (Real.log (((b / 7 : ℕ) : ℝ) + 1) - Real.log (((a / 7 : ℕ) : ℝ) + 1)) ≤
      ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 7 ≠ 0)), (1 : ℝ) / m := by
    rw [hsum7]
    linarith
  have h7_ge : (1 / 7 : ℝ) * (Real.log b - Real.log a) - 1 / a ≤
      ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 7 ≠ 0)), (1 : ℝ) / m := by
    have h1 : Real.log b - Real.log a - 7 / a ≤
        Real.log (((b / 7 : ℕ) : ℝ) + 1) - Real.log (((a / 7 : ℕ) : ℝ) + 1) := by linarith
    calc (1 / 7 : ℝ) * (Real.log b - Real.log a) - 1 / a
        = (1 / 7 : ℝ) * (Real.log b - Real.log a - 7 / a) := by ring
      _ ≤ (1 / 7 : ℝ) * (Real.log (((b / 7 : ℕ) : ℝ) + 1) - Real.log (((a / 7 : ℕ) : ℝ) + 1)) := by linarith
      _ ≤ ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 7 ≠ 0)), (1 : ℝ) / m := hsum7_low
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

lemma piece (N p q : ℕ) (hp : 0 < p) (hpq : p < q) (hq : q ≤ N) :
    Real.log ((N / p : ℕ) : ℝ) - Real.log ((N / q : ℕ) : ℝ) ≤
      Real.log ((q : ℝ) / p) + 1 / ((N / q : ℕ) : ℝ) := by
  have hy : 1 ≤ N / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hx : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  apply log_div_bound (N / p) (N / q) _ hx hy
    (div_pos (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast hp))
  have h1 : p * (N / p) ≤ N := Nat.mul_div_le N p
  have h2 : N < q * (N / q + 1) := Nat.lt_mul_div_succ N (by omega)
  have h3 : (p : ℝ) * ((N / p : ℕ) : ℝ) < q * (((N / q : ℕ) : ℝ) + 1) := by
    exact_mod_cast (by omega : p * (N / p) < q * (N / q + 1))
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_mul_eq_mul_div, le_div_iff₀ hpR]
  linarith

lemma log_6_5 : Real.log (6 / 5 : ℝ) < 18233 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 18233 / 100000 by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_7_6 : Real.log (7 / 6 : ℝ) < 15416 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 15416 / 100000 by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_10_7 : Real.log (10 / 7 : ℝ) < 35668 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 35668 / 100000 by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_15_14 : Real.log (15 / 14 : ℝ) < 6900 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 6900 / 100000 by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_25_21 : Real.log (25 / 21 : ℝ) < 17436 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 17436 / 100000 by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Weight coefficient, indexed by `k = 5n / m`. -/
noncomputable def cw (k : ℕ) : ℝ :=
  if k < 5 then 0 else if k < 6 then 1 else if k < 7 then 3 / 2 else if k < 10 then 1
  else if k < 12 then 1 / 2 else if k < 14 then 1 / 4 else if k < 15 then 1 / 2
  else if k < 18 then 1 / 6 else if k < 21 then 0 else if k < 25 then 1 / 6
  else if k < 30 then 0 else if k < 35 then 1 / 30 else 0

lemma cw_zero_of_ge (k : ℕ) (hk : 35 ≤ k) : cw k = 0 := by
  unfold cw; simp only [show ¬ k < 35 by omega, show ¬ k < 30 by omega, show ¬ k < 25 by omega,
    show ¬ k < 21 by omega, show ¬ k < 18 by omega, show ¬ k < 15 by omega, show ¬ k < 14 by omega,
    show ¬ k < 12 by omega, show ¬ k < 10 by omega, show ¬ k < 7 by omega, show ¬ k < 6 by omega,
    show ¬ k < 5 by omega, if_false]

lemma cw_nonneg (k : ℕ) : 0 ≤ cw k := by
  by_cases hk : k < 35
  · interval_cases k <;> norm_num [cw]
  · rw [cw_zero_of_ge k (by omega)]

lemma cw_zero_of_lt (k : ℕ) (hk : k < 5) : cw k = 0 := by
  unfold cw; rw [if_pos hk]

lemma cover_k (k : ℕ) (h5 : 5 ≤ k) (h35 : k < 35) :
    1 ≤ ∑ j ∈ Icc 1 6, (if 5 * j ≤ k then cw (k / j) / j else 0) := by
  rw [show (Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} from rfl]
  interval_cases k <;> norm_num [cw]

set_option maxHeartbeats 2000000 in
lemma seven_mem_le_one (n : ℕ) (hn : 250000 < n) (A : Finset ℕ)
    (hA : Erdos542.IsLcmFree n A) (h7 : 7 ∈ A) : ∑ a ∈ A, (1 : ℝ) / a ≤ 1 := by
  obtain ⟨hAsub, hpair⟩ := hA
  have hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n := fun a ha => mem_Icc.mp (hAsub ha)
  have hprop : ∀ a ∈ A.erase 7, 1 ≤ a ∧ a ≤ n ∧ a % 7 ≠ 0 ∧ n < 7 * a := by
    intro a ha
    rw [mem_erase] at ha
    obtain ⟨hne, haA⟩ := ha
    obtain ⟨ha1, haN⟩ := hmem a haA
    have hlcm : n < Nat.lcm 7 a := hpair h7 haA (Ne.symm hne)
    have hndvd : ¬ 7 ∣ a := by
      intro hd
      have h1 : Nat.lcm 7 a ∣ a := Nat.lcm_dvd hd dvd_rfl
      have h2 := Nat.le_of_dvd (by omega) h1
      omega
    have hd7 : Nat.lcm 7 a ∣ 7 * a := Nat.lcm_dvd (dvd_mul_right 7 a) (dvd_mul_left a 7)
    have hle7 := Nat.le_of_dvd (by omega) hd7
    omega
  set N := 5 * n with hN
  let w : ℕ → ℝ := fun m => cw (N / m) / m
  have hw_nonneg : ∀ m, 0 ≤ w m := fun m => div_nonneg (cw_nonneg _) (Nat.cast_nonneg _)
  let M : ℕ → Finset ℕ := fun a => ((Icc 1 6).filter (fun j => j * a ≤ n)).image (fun j => j * a)
  have hM_sub : ∀ a ∈ A.erase 7, M a ⊆ (Icc 1 n).filter (fun m => m % 7 ≠ 0) := by
    intro a ha m hm
    obtain ⟨ha1, _, ha7, _⟩ := hprop a ha
    simp only [M, mem_filter, mem_image, mem_Icc] at hm
    obtain ⟨j, ⟨⟨hj1, hj6⟩, hjn⟩, rfl⟩ := hm
    rw [mem_filter, mem_Icc]
    refine ⟨⟨Nat.mul_pos (by omega) (by omega), hjn⟩, ?_⟩
    have hjmod : j % 7 ≠ 0 := by omega
    intro hmod
    have hd : 7 ∣ j * a := Nat.dvd_of_mod_eq_zero hmod
    rcases (by norm_num : Nat.Prime 7).dvd_mul.mp hd with h | h <;> omega
  have hM_disj : (A.erase 7 : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    change Disjoint (M a) (M b)
    rw [Finset.disjoint_left]
    intro m hma hmb
    simp only [M, mem_image, mem_filter, mem_Icc] at hma hmb
    obtain ⟨ja, ⟨⟨hja1, _⟩, hjan⟩, rfl⟩ := hma
    obtain ⟨jb, ⟨⟨hjb1, _⟩, _⟩, hjb⟩ := hmb
    have haA : a ∈ A := (mem_erase.mp ha).2
    have hbA : b ∈ A := (mem_erase.mp hb).2
    have hpos : 0 < ja * a := Nat.mul_pos (by omega) (hmem a haA).1
    have hd : Nat.lcm a b ∣ ja * a :=
      Nat.lcm_dvd (dvd_mul_left a ja) (hjb ▸ dvd_mul_left b jb)
    have hle := Nat.le_of_dvd hpos hd
    have hlcm := hpair haA hbA hab
    omega
  have hM_cover : ∀ a ∈ A.erase 7, (1 : ℝ) / a ≤ ∑ m ∈ M a, w m := by
    intro a ha
    obtain ⟨ha1, haN, _, ha7⟩ := hprop a ha
    set k := N / a with hk
    have hk5 : 5 ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hk35 : k < 35 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hsum : ∑ m ∈ M a, w m = ∑ j ∈ (Icc 1 6).filter (fun j => j * a ≤ n), w (j * a) :=
      Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right (by omega) h)
    rw [hsum, Finset.sum_filter]
    have hterm : ∀ j ∈ Icc 1 6, (if j * a ≤ n then w (j * a) else 0) =
        (1 / (a : ℝ)) * (if 5 * j ≤ k then cw (k / j) / j else 0) := by
      intro j hj
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      have hiff : j * a ≤ n ↔ 5 * j ≤ k := by
        rw [hk, Nat.le_div_iff_mul_le (by omega)]
        constructor <;> intro h <;> nlinarith
      by_cases h : j * a ≤ n
      · rw [if_pos h, if_pos (hiff.mp h)]
        have hdiv : N / (j * a) = k / j := by
          rw [hk, Nat.div_div_eq_div_mul, mul_comm a j]
        simp only [w, hdiv]
        rw [Nat.cast_mul, div_mul_div_comm, one_mul, mul_comm ((a : ℕ) : ℝ)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    exact le_mul_of_one_le_right (by positivity) (cover_k k hk5 hk35)
  have hbiUnion : (A.erase 7).biUnion M ⊆ (Icc 1 n).filter (fun m => m % 7 ≠ 0) :=
    Finset.biUnion_subset.mpr hM_sub
  have hsum_erase : ∑ a ∈ A.erase 7, (1 : ℝ) / a ≤
      ∑ m ∈ (Icc 1 n).filter (fun m => m % 7 ≠ 0), w m := by
    calc ∑ a ∈ A.erase 7, (1 : ℝ) / a
        ≤ ∑ a ∈ A.erase 7, ∑ m ∈ M a, w m := Finset.sum_le_sum hM_cover
      _ = ∑ m ∈ (A.erase 7).biUnion M, w m := (Finset.sum_biUnion hM_disj).symm
      _ ≤ ∑ m ∈ (Icc 1 n).filter (fun m => m % 7 ≠ 0), w m :=
          Finset.sum_le_sum_of_subset_of_nonneg hbiUnion (fun m _ _ => hw_nonneg m)
  have hfib : ∑ m ∈ (Icc 1 n).filter (fun m => m % 7 ≠ 0), w m =
      ∑ k ∈ range (N + 1),
        ∑ m ∈ ((Icc 1 n).filter (fun m => m % 7 ≠ 0)).filter (fun m => N / m = k), w m :=
    (Finset.sum_fiberwise_of_maps_to
      (fun m _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self N m))) w).symm
  set L : ℕ → ℝ := fun k => Real.log ((N / k : ℕ) : ℝ) with hL
  have hfiber : ∀ k ∈ range (N + 1),
      ∑ m ∈ ((Icc 1 n).filter (fun m => m % 7 ≠ 0)).filter (fun m => N / m = k), w m ≤
        cw k * ((6 / 7) * (L k - L (k + 1)) + 1 / 35000) := by
    intro k _
    by_cases hk : 5 ≤ k ∧ k < 35
    · obtain ⟨hk5, hk35⟩ := hk
      have hsub : ((Icc 1 n).filter (fun m => m % 7 ≠ 0)).filter (fun m => N / m = k) ⊆
          (Ioc (N / (k + 1)) (N / k)).filter (fun m => m % 7 ≠ 0) := by
        intro m hm
        rw [mem_filter, mem_filter, mem_Icc] at hm
        obtain ⟨⟨⟨hm1, _⟩, hm7⟩, hmk⟩ := hm
        rw [mem_filter, mem_Ioc]
        refine ⟨⟨?_, ?_⟩, hm7⟩
        · rw [Nat.div_lt_iff_lt_mul (by omega)]
          have h1 := Nat.lt_mul_div_succ N (show 0 < m by omega)
          rw [hmk] at h1
          exact h1
        · rw [Nat.le_div_iff_mul_le (by omega)]
          have h1 := Nat.div_mul_le_self N m
          rw [hmk] at h1
          rw [mul_comm]
          exact h1
      have heq : ∑ m ∈ ((Icc 1 n).filter (fun m => m % 7 ≠ 0)).filter (fun m => N / m = k), w m =
          cw k * ∑ m ∈ ((Icc 1 n).filter (fun m => m % 7 ≠ 0)).filter (fun m => N / m = k), (1 : ℝ) / m := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have h1 := (mem_filter.mp hm).2
        simp only [w, h1]
        ring
      rw [heq]
      apply mul_le_mul_of_nonneg_left _ (cw_nonneg k)
      have h1 : 7 ≤ N / (k + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have h2 : N / (k + 1) ≤ N / k := Nat.div_le_div_left (by omega) (by omega)
      have htail := not_dvd_seven_tail (N / (k + 1)) (N / k) h1 h2
      have hk35k : 35000 ≤ N / (k + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hinv : 1 / ((N / (k + 1) : ℕ) : ℝ) ≤ 1 / 35000 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk35k)
      calc ∑ m ∈ ((Icc 1 n).filter (fun m => m % 7 ≠ 0)).filter (fun m => N / m = k), (1 : ℝ) / m
          ≤ ∑ m ∈ (Ioc (N / (k + 1)) (N / k)).filter (fun m => m % 7 ≠ 0), (1 : ℝ) / m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
        _ ≤ (6 / 7) * (L k - L (k + 1)) + 1 / ((N / (k + 1) : ℕ) : ℝ) := htail
        _ ≤ (6 / 7) * (L k - L (k + 1)) + 1 / 35000 := by linarith
    · have hc0 : cw k = 0 := by
        rcases not_and_or.mp hk with h | h
        · exact cw_zero_of_lt k (by omega)
        · exact cw_zero_of_ge k (by omega)
      rw [hc0, zero_mul]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro m hm
      simp only [w, (mem_filter.mp hm).2, hc0, zero_div]
  have hrange : ∑ k ∈ range (N + 1), cw k * ((6 / 7) * (L k - L (k + 1)) + 1 / 35000) =
      ∑ k ∈ Ico 5 35, cw k * ((6 / 7) * (L k - L (k + 1)) + 1 / 35000) := by
    symm
    apply Finset.sum_subset
    · intro k hk
      rw [mem_Ico] at hk
      rw [mem_range]
      omega
    · intro k _ hk
      rw [mem_Ico] at hk
      have h0 : cw k = 0 := by
        by_cases h : k < 5
        · exact cw_zero_of_lt k h
        · exact cw_zero_of_ge k (by omega)
      rw [h0, zero_mul]
  have hexp : ∑ k ∈ Ico 5 35, cw k * ((6 / 7) * (L k - L (k + 1)) + 1 / 35000) =
      (6 / 7) * ((L 5 - L 6) + 3 / 2 * (L 6 - L 7) + (L 7 - L 10) + 1 / 2 * (L 10 - L 12)
        + 1 / 4 * (L 12 - L 14) + 1 / 2 * (L 14 - L 15) + 1 / 6 * (L 15 - L 18)
        + 1 / 6 * (L 21 - L 25) + 1 / 30 * (L 30 - L 35)) + (53 / 6) * (1 / 35000) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [cw]
    ring
  have p1 : L 5 - L 6 ≤ Real.log (((6 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) + 1 / ((N / 6 : ℕ) : ℝ) :=
    piece N 5 6 (by norm_num) (by norm_num) (by omega)
  have p2 : L 6 - L 7 ≤ Real.log (((7 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) + 1 / ((N / 7 : ℕ) : ℝ) :=
    piece N 6 7 (by norm_num) (by norm_num) (by omega)
  have p3 : L 7 - L 10 ≤ Real.log (((10 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) + 1 / ((N / 10 : ℕ) : ℝ) :=
    piece N 7 10 (by norm_num) (by norm_num) (by omega)
  have p4 : L 10 - L 12 ≤ Real.log (((12 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) + 1 / ((N / 12 : ℕ) : ℝ) :=
    piece N 10 12 (by norm_num) (by norm_num) (by omega)
  have p5 : L 12 - L 14 ≤ Real.log (((14 : ℕ) : ℝ) / ((12 : ℕ) : ℝ)) + 1 / ((N / 14 : ℕ) : ℝ) :=
    piece N 12 14 (by norm_num) (by norm_num) (by omega)
  have p6 : L 14 - L 15 ≤ Real.log (((15 : ℕ) : ℝ) / ((14 : ℕ) : ℝ)) + 1 / ((N / 15 : ℕ) : ℝ) :=
    piece N 14 15 (by norm_num) (by norm_num) (by omega)
  have p7 : L 15 - L 18 ≤ Real.log (((18 : ℕ) : ℝ) / ((15 : ℕ) : ℝ)) + 1 / ((N / 18 : ℕ) : ℝ) :=
    piece N 15 18 (by norm_num) (by norm_num) (by omega)
  have p8 : L 21 - L 25 ≤ Real.log (((25 : ℕ) : ℝ) / ((21 : ℕ) : ℝ)) + 1 / ((N / 25 : ℕ) : ℝ) :=
    piece N 21 25 (by norm_num) (by norm_num) (by omega)
  have p9 : L 30 - L 35 ≤ Real.log (((35 : ℕ) : ℝ) / ((30 : ℕ) : ℝ)) + 1 / ((N / 35 : ℕ) : ℝ) :=
    piece N 30 35 (by norm_num) (by norm_num) (by omega)
  have e6 : 1 / ((N / 6 : ℕ) : ℝ) ≤ 1 / 35000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 35000 ≤ N / 6))
  have e7 : 1 / ((N / 7 : ℕ) : ℝ) ≤ 1 / 35000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 35000 ≤ N / 7))
  have e10 : 1 / ((N / 10 : ℕ) : ℝ) ≤ 1 / 35000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 35000 ≤ N / 10))
  have e12 : 1 / ((N / 12 : ℕ) : ℝ) ≤ 1 / 35000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 35000 ≤ N / 12))
  have e14 : 1 / ((N / 14 : ℕ) : ℝ) ≤ 1 / 35000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 35000 ≤ N / 14))
  have e15 : 1 / ((N / 15 : ℕ) : ℝ) ≤ 1 / 35000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 35000 ≤ N / 15))
  have e18 : 1 / ((N / 18 : ℕ) : ℝ) ≤ 1 / 35000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 35000 ≤ N / 18))
  have e25 : 1 / ((N / 25 : ℕ) : ℝ) ≤ 1 / 35000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 35000 ≤ N / 25))
  have e35 : 1 / ((N / 35 : ℕ) : ℝ) ≤ 1 / 35000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 35000 ≤ N / 35))
  have q1 : Real.log (((6 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) < 18233 / 100000 := by
    norm_num; linarith [log_6_5]
  have q2 : Real.log (((7 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) < 15416 / 100000 := by
    norm_num; linarith [log_7_6]
  have q3 : Real.log (((10 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) < 35668 / 100000 := by
    norm_num; linarith [log_10_7]
  have q4 : Real.log (((12 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) < 18233 / 100000 := by
    norm_num; linarith [log_6_5]
  have q5 : Real.log (((14 : ℕ) : ℝ) / ((12 : ℕ) : ℝ)) < 15416 / 100000 := by
    norm_num; linarith [log_7_6]
  have q6 : Real.log (((15 : ℕ) : ℝ) / ((14 : ℕ) : ℝ)) < 6900 / 100000 := by
    norm_num; linarith [log_15_14]
  have q7 : Real.log (((18 : ℕ) : ℝ) / ((15 : ℕ) : ℝ)) < 18233 / 100000 := by
    norm_num; linarith [log_6_5]
  have q8 : Real.log (((25 : ℕ) : ℝ) / ((21 : ℕ) : ℝ)) < 17436 / 100000 := by
    norm_num; linarith [log_25_21]
  have q9 : Real.log (((35 : ℕ) : ℝ) / ((30 : ℕ) : ℝ)) < 15416 / 100000 := by
    norm_num; linarith [log_7_6]
  have hle := Finset.sum_le_sum hfiber
  rw [← hfib, hrange, hexp] at hle
  have hsplitA : ∑ a ∈ A, (1 : ℝ) / a = 1 / 7 + ∑ a ∈ A.erase 7, (1 : ℝ) / a := by
    rw [← Finset.add_sum_erase A _ h7]
    norm_num
  linarith

end OMA.OnlyTwoP7

private theorem result : Local542.H1 :=
  fun n A hn hA h7 => OMA.OnlyTwoP7.seven_mem_le_one n hn A hA h7

end Child0

namespace Child1

/-!
# Erdős Problem 542 (`only_two`, `R3.H2.R1.H2`): uniform periodic divisor-weight proof for `8 ≤ a ≤ 28`

Proves `Local542.H2`: for every `n > 250000` and every
LCM-free `A ⊆ {1, …, n}` containing some `a` with `8 ≤ a ≤ 28`,
```
∑ b ∈ A, (1 : ℝ) / b ≤ 1.
```

## Proof Architecture
1. **Universal `M = 2, P = 6` Divisor-Weight Certificate:**
   For `m ∈ {1, …, n}`, assign weight `W(m) = w(⌊2n/m⌋, gcd(m, 6)) / (1000 * m)` where `w(t, d)`
   is supported on `t ∈ {2, …, 55}` and `d ∈ {1, 2, 3, 6}`.
2. **Exact Coverage & Disjointness (`A \ {a}`):**
   Since `a ∈ A` with `a ≤ 28`, every `b ∈ A.erase a` satisfies `n < lcm(a, b) ≤ 28 * b`, so
   `2 ≤ u := ⌊2n/b⌋ ≤ 55`, `q := ⌊n/b⌋ = ⌊u/2⌋ ≤ 27`, and no multiple `k * b ≤ n` (`1 ≤ k ≤ q`)
   is divisible by `a` or shared with any other `b' ∈ A.erase a`. Using `⌊2n/(k*b)⌋ = ⌊u/k⌋`,
   exact kernel-verified integer inequalities (`cov_ok`, scaled by `lcm(1..27)`) show
   `∑_{k=1}^q W(k * b) ≥ 1 / b` for every `b ∈ A.erase a`.
3. **Period-6 Telescoping Upper/Lower Bounds:**
   On each band `Ioc L_t U_t` (`L_t = ⌊2n/(t+1)⌋`, `U_t = ⌊2n/t⌋`), writing
   `∑_{gcd(m,6)=d, a ∤ m} 1/m = ∑_{gcd(m,6)=d} 1/m - (1/a) ∑_{gcd(a*k,6)=d} 1/k` keeps the
   period strictly `6` (independent of `a`), yielding uniform `O((t+1)/n)` boundary error.
4. **Elementary Rational Log Bound & Kernel Check:**
   Subdividing `log((t+1)/t)` into `B = 30` steps gives `log((t+1)/t) ≤ logUB(t) / 100000`,
   closing all 21 cases `8 ≤ a ≤ 28` simultaneously via `total_ok` (`decide +kernel`, worst
   rigorous upper bound `0.995736 < 1`).
-/

open Finset

namespace OMA.OnlyTwoSmall8To28

-- ============================================================================
-- Section 1: Explicit rational certificate (M = 2, P = 6, DEN = 1000)
-- ============================================================================

private def w1 : Array Nat :=
  #[0, 0, 1001, 1001, 0, 0, 18, 18, 18, 167, 0, 0, 143, 143, 0, 73, 73, 73, 0, 0, 74, 74, 0, 0,
    106, 106, 29, 29, 31, 31, 87, 87, 87, 87, 28, 28, 30, 30, 0, 0, 16, 16, 25, 25, 31, 56, 12,
    12, 73, 73, 67, 67, 67, 67, 44, 44]

private def w2 : Array Nat :=
  #[0, 0, 2001, 1001, 0, 0, 0, 0, 0, 155, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def w3 : Array Nat :=
  #[0, 0, 1447, 1001, 222, 4, 0, 0, 0, 149, 0, 0, 45, 45, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 19, 63,
    0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def w6 : Array Nat :=
  #[0, 0, 2001, 1037, 36, 0, 0, 0, 0, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def wInt (t d : ℕ) : ℕ :=
  if d = 1 then w1.getD t 0
  else if d = 2 then w2.getD t 0
  else if d = 3 then w3.getD t 0
  else if d = 6 then w6.getD t 0
  else 0

private def divs6 : Finset ℕ := {1, 2, 3, 6}

private def cnt6 (d : ℕ) : ℕ :=
  ((range 6).filter fun r => Nat.gcd r 6 = d).card

private def multCnt6 (a d : ℕ) : ℕ :=
  ((range 6).filter fun r => Nat.gcd (a * r) 6 = d).card

private def L27 : ℕ := 80313433200

private def logUB (t : ℕ) : ℕ :=
  ∑ j ∈ range 30, (100000 + (30 * t + j) - 1) / (30 * t + j)

private theorem dvd_L27 : ∀ k ∈ Icc 1 27, k ∣ L27 := by
  decide +kernel

private theorem cov_ok :
    ∀ g ∈ divs6, ∀ u ∈ Icc 2 55,
      1000 * L27 ≤ ∑ k ∈ Icc 1 (u / 2), wInt (u / k) (Nat.gcd (k * g) 6) * (L27 / k) := by
  decide +kernel

private theorem total_ok :
    ∀ a ∈ Icc 8 28,
      24 * 1000 * 100000 +
        ∑ t ∈ Icc 2 55, ∑ d ∈ divs6,
          (wInt t d * 4 * (cnt6 d * a - multCnt6 a d) * logUB t +
           wInt t d * 6 * a * (2 * cnt6 d + multCnt6 a d) * (t + 1)) ≤
        24 * a * 1000 * 100000 := by
  decide +kernel

private theorem cnt6_mul_ge :
    ∀ a ∈ Icc 8 28, ∀ d ∈ divs6, multCnt6 a d ≤ cnt6 d * a := by
  decide +kernel

private theorem gcd6_mod (m : ℕ) : Nat.gcd m 6 = Nat.gcd (m % 6) 6 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]

private theorem gcd6_mem (m : ℕ) : Nat.gcd m 6 ∈ divs6 := by
  rw [gcd6_mod]
  have h : ∀ r < 6, Nat.gcd r 6 ∈ divs6 := by decide
  exact h (m % 6) (Nat.mod_lt m (by decide))

private theorem gcd6_mul (k b : ℕ) :
    Nat.gcd (k * b) 6 = Nat.gcd (k * Nat.gcd b 6) 6 := by
  have hmul : ∀ x y : ℕ, Nat.gcd (x * y) 6 = Nat.gcd ((x % 6) * (y % 6)) 6 := fun x y => by
    rw [gcd6_mod (x * y), Nat.mul_mod, ← gcd6_mod ((x % 6) * (y % 6))]
  rw [hmul k b, hmul k (Nat.gcd b 6), gcd6_mod b]
  have h : ∀ r1 < 6, ∀ r2 < 6,
      Nat.gcd (r1 * r2) 6 = Nat.gcd (r1 * (Nat.gcd r2 6 % 6)) 6 := by decide
  exact h (k % 6) (Nat.mod_lt k (by decide)) (b % 6) (Nat.mod_lt b (by decide))

private theorem wInt_zero_of_not_mem {t d : ℕ} (ht : t ∉ Icc 2 55) : wInt t d = 0 := by
  have hcase : t = 0 ∨ t = 1 ∨ 56 ≤ t := by
    simp only [mem_Icc] at ht; omega
  rcases hcase with rfl | rfl | h56
  · unfold wInt; split_ifs <;> rfl
  · unfold wInt; split_ifs <;> rfl
  · have hget : ∀ (arr : Array Nat), arr.size = 56 → arr.getD t 0 = 0 := by
      intro arr hsize
      simp only [Array.getD, hsize, show ¬ t < 56 by omega, ↓reduceDIte]
    unfold wInt
    split_ifs <;> first | rfl | exact hget _ rfl

-- ============================================================================
-- Section 2: Elementary log & period-6 telescoping bounds
-- ============================================================================

private lemma inv_le_log_sub_step {x s : ℝ} (hs : 0 < s) (hxs : s < x) :
    1 / x ≤ (1 / s) * (Real.log x - Real.log (x - s)) := by
  have hx : 0 < x := by linarith
  have hxm : 0 < x - s := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (x - s) / x by positivity)
  rw [Real.log_div hxm.ne' hx.ne'] at h
  have heq : (x - s) / x - 1 = -(s / x) := by field_simp; ring
  rw [heq] at h
  have h1 : s / x ≤ Real.log x - Real.log (x - s) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / s by positivity)
  have h3 : (1 / s) * (s / x) = 1 / x := by field_simp
  linarith

private lemma log_add_sub_le_inv_step {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    (1 / s) * (Real.log (x + s) - Real.log x) ≤ 1 / x := by
  have hxs : 0 < x + s := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (x + s) / x by positivity)
  rw [Real.log_div hxs.ne' hx.ne'] at h
  have heq : (x + s) / x - 1 = s / x := by field_simp; ring
  rw [heq] at h
  have h2 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 1 / s by positivity)
  have h3 : (1 / s) * (s / x) = 1 / x := by field_simp
  linarith

private lemma log_ratio_le_logUB {t : ℕ} (ht : 1 ≤ t) :
    Real.log (((t : ℝ) + 1) / (t : ℝ)) ≤ (logUB t : ℝ) / 100000 := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hdiv : ((t : ℝ) + 1) / (t : ℝ) = ((30 * t + 30 : ℕ) : ℝ) / ((30 * t : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [hdiv, Real.log_div (by positivity) (by positivity)]
  have htele : Real.log ((30 * t + 30 : ℕ) : ℝ) - Real.log ((30 * t : ℕ) : ℝ) =
      ∑ j ∈ range 30, (Real.log ((30 * t + j + 1 : ℕ) : ℝ) - Real.log ((30 * t + j : ℕ) : ℝ)) := by
    have hgen : ∀ m : ℕ,
        ∑ j ∈ range m, (Real.log ((30 * t + j + 1 : ℕ) : ℝ) - Real.log ((30 * t + j : ℕ) : ℝ)) =
          Real.log ((30 * t + m : ℕ) : ℝ) - Real.log ((30 * t : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have : 30 * t + (m + 1) = 30 * t + m + 1 := by omega
        rw [this]; ring
    exact (hgen 30).symm
  rw [htele]
  unfold logUB
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have hmpos : 0 < 30 * t + j := by omega
  have hmR : (0 : ℝ) < ((30 * t + j : ℕ) : ℝ) := by exact_mod_cast hmpos
  have h1 := log_add_sub_le_inv_step hmR (show (0 : ℝ) < 1 by norm_num)
  have hcast : ((30 * t + j + 1 : ℕ) : ℝ) = ((30 * t + j : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hceil : (1 : ℝ) / ((30 * t + j : ℕ) : ℝ) ≤
      (((100000 + (30 * t + j) - 1) / (30 * t + j) : ℕ) : ℝ) / 100000 := by
    rw [div_le_div_iff₀ hmR (by norm_num)]
    have hnat : 100000 ≤ ((100000 + (30 * t + j) - 1) / (30 * t + j)) * (30 * t + j) := by
      have hdiv_mod := Nat.div_add_mod (100000 + (30 * t + j) - 1) (30 * t + j)
      have hmod_lt := Nat.mod_lt (100000 + (30 * t + j) - 1) hmpos
      rw [Nat.mul_comm] at hdiv_mod
      omega
    have hnatR : (100000 : ℝ) ≤
        (((100000 + (30 * t + j) - 1) / (30 * t + j) : ℕ) : ℝ) * ((30 * t + j : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  linarith

private lemma sum_mod6_upper (L U r : ℕ) (hL : 1 ≤ L) (hLU : L ≤ U) (hr : r < 6) :
    ∑ m ∈ (Ioc L U).filter (fun m => m % 6 = r), (1 : ℝ) / (m : ℝ) ≤
      (1 / 6 : ℝ) * (Real.log (U : ℝ) - Real.log (L : ℝ)) + 1 / ((L : ℝ) + 1) := by
  let S := (range (U + 1)).filter (fun k => L < 6 * k + r ∧ 6 * k + r ≤ U)
  have hImg : (Ioc L U).filter (fun m => m % 6 = r) = S.image (fun k => 6 * k + r) := by
    ext m
    simp only [S, mem_filter, mem_Ioc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨hmL, hmU⟩, hmr⟩
      refine ⟨m / 6, ⟨by omega, ?_, ?_⟩, ?_⟩ <;> omega
    · rintro ⟨k, ⟨_, hkL, hkU⟩, rfl⟩
      refine ⟨⟨hkL, hkU⟩, by omega⟩
  rw [hImg, Finset.sum_image (fun a _ b _ hab => by omega)]
  by_cases hne : S.Nonempty
  · let k0 := S.min' hne
    let k1 := S.max' hne
    have hk0S : k0 ∈ S := Finset.min'_mem S hne
    have hk1S : k1 ∈ S := Finset.max'_mem S hne
    have hk0_le_k1 : k0 ≤ k1 := Finset.min'_le S k1 hk1S
    have hSeq : S = Icc k0 k1 := by
      ext k
      simp only [mem_Icc]
      constructor
      · intro hk; exact ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
      · rintro ⟨h1, h2⟩
        have h0 := (mem_filter.mp hk0S).2
        have h1' := (mem_filter.mp hk1S).2
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
    have hIcc_eq : Icc k0 k1 = insert k0 (Ioc k0 k1) := by
      ext k; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
    rw [hSeq, hIcc_eq, Finset.sum_insert (by simp)]
    have hk0L : L < 6 * k0 + r := (mem_filter.mp hk0S).2.1
    have hk1U : 6 * k1 + r ≤ U := (mem_filter.mp hk1S).2.2
    have hfirst : (1 : ℝ) / ((6 * k0 + r : ℕ) : ℝ) ≤ 1 / ((L : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (by omega : L + 1 ≤ 6 * k0 + r)
    have hrest_gen : ∀ m, k0 ≤ m →
        ∑ k ∈ Ioc k0 m, (1 : ℝ) / ((6 * k + r : ℕ) : ℝ) ≤
          (1 / 6 : ℝ) * (Real.log ((6 * m + r : ℕ) : ℝ) - Real.log ((6 * k0 + r : ℕ) : ℝ)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hkj ih =>
        rw [Finset.sum_Ioc_succ_top hkj]
        have hstep := inv_le_log_sub_step (x := ((6 * (j + 1) + r : ℕ) : ℝ)) (s := 6)
          (by norm_num) (by exact_mod_cast (by omega : 6 < 6 * (j + 1) + r))
        have hsub : ((6 * (j + 1) + r : ℕ) : ℝ) - 6 = ((6 * j + r : ℕ) : ℝ) := by
          push_cast; ring
        rw [hsub] at hstep
        linarith
    have hrest := hrest_gen k1 hk0_le_k1
    have hlogU : Real.log ((6 * k1 + r : ℕ) : ℝ) ≤ Real.log (U : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 6 * k1 + r)) (by exact_mod_cast hk1U)
    have hlogL : Real.log (L : ℝ) ≤ Real.log ((6 * k0 + r : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) (by exact_mod_cast (by omega : L ≤ 6 * k0 + r))
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hlog : Real.log (L : ℝ) ≤ Real.log (U : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) (by exact_mod_cast hLU)
    have hpos : (0 : ℝ) ≤ 1 / ((L : ℝ) + 1) := by positivity
    linarith

private lemma sum_mod6_lower (L U r : ℕ) (hL : 1 ≤ L) (hr : r < 6) :
    (1 / 6 : ℝ) * (Real.log ((U : ℝ) + 1) - Real.log ((L : ℝ) + 6)) ≤
      ∑ m ∈ (Ioc L U).filter (fun m => m % 6 = r), (1 : ℝ) / (m : ℝ) := by
  by_cases hsmall : U + 1 ≤ L + 6
  · have hlog : Real.log ((U : ℝ) + 1) ≤ Real.log ((L : ℝ) + 6) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hsmall)
    have hnonneg : (0 : ℝ) ≤ ∑ m ∈ (Ioc L U).filter (fun m => m % 6 = r), (1 : ℝ) / (m : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  · let S := (range (U + 1)).filter (fun k => L < 6 * k + r ∧ 6 * k + r ≤ U)
    have hImg : (Ioc L U).filter (fun m => m % 6 = r) = S.image (fun k => 6 * k + r) := by
      ext m
      simp only [S, mem_filter, mem_Ioc, mem_image, mem_range]
      constructor
      · rintro ⟨⟨hmL, hmU⟩, hmr⟩
        refine ⟨m / 6, ⟨by omega, ?_, ?_⟩, ?_⟩ <;> omega
      · rintro ⟨k, ⟨_, hkL, hkU⟩, rfl⟩
        refine ⟨⟨hkL, hkU⟩, by omega⟩
    rw [hImg, Finset.sum_image (fun a _ b _ hab => by omega)]
    have hne : S.Nonempty := by
      let k := (L + 6 - r) / 6
      refine ⟨k, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, ?_⟩⟩ <;> omega
    let k0 := S.min' hne
    let k1 := S.max' hne
    have hk0S : k0 ∈ S := Finset.min'_mem S hne
    have hk1S : k1 ∈ S := Finset.max'_mem S hne
    have hk0_le_k1 : k0 ≤ k1 := Finset.min'_le S k1 hk1S
    have hSeq : S = Icc k0 k1 := by
      ext k
      simp only [mem_Icc]
      constructor
      · intro hk; exact ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
      · rintro ⟨h1, h2⟩
        have h0 := (mem_filter.mp hk0S).2
        have h1' := (mem_filter.mp hk1S).2
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
    have hk0_le : 6 * k0 + r ≤ L + 6 := by
      by_contra hgt
      have hprev : k0 - 1 ∈ S := by
        have hk0_pos : 1 ≤ k0 := by omega
        have hk0U := (mem_filter.mp hk0S).2.2
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
      have := Finset.min'_le S (k0 - 1) hprev
      omega
    have hk1_ge : U + 1 ≤ 6 * (k1 + 1) + r := by
      by_contra hlt
      have hnext : k1 + 1 ∈ S := by
        have hk1L := (mem_filter.mp hk1S).2.1
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
      have := Finset.le_max' S (k1 + 1) hnext
      omega
    rw [hSeq]
    have htele_gen : ∀ m, k0 ≤ m →
        (1 / 6 : ℝ) * (Real.log ((6 * (m + 1) + r : ℕ) : ℝ) - Real.log ((6 * k0 + r : ℕ) : ℝ)) ≤
          ∑ k ∈ Icc k0 m, (1 : ℝ) / ((6 * k + r : ℕ) : ℝ) := by
      have hk0pos : 0 < 6 * k0 + r := by have := (mem_filter.mp hk0S).2.1; omega
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton]
        have hstep := log_add_sub_le_inv_step (x := ((6 * k0 + r : ℕ) : ℝ)) (s := 6)
          (by exact_mod_cast hk0pos) (by norm_num)
        have hadd : ((6 * k0 + r : ℕ) : ℝ) + 6 = ((6 * (k0 + 1) + r : ℕ) : ℝ) := by
          push_cast; ring
        rw [hadd] at hstep
        exact hstep
      | succ j hkj ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hstep := log_add_sub_le_inv_step (x := ((6 * (j + 1) + r : ℕ) : ℝ)) (s := 6)
          (by exact_mod_cast (by omega : 0 < 6 * (j + 1) + r)) (by norm_num)
        have hadd : ((6 * (j + 1) + r : ℕ) : ℝ) + 6 = ((6 * (j + 1 + 1) + r : ℕ) : ℝ) := by
          push_cast; ring
        rw [hadd] at hstep
        linarith
    have htele := htele_gen k1 hk0_le_k1
    have hlogU : Real.log ((U : ℝ) + 1) ≤ Real.log ((6 * (k1 + 1) + r : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hk1_ge)
    have hlogL : Real.log ((6 * k0 + r : ℕ) : ℝ) ≤ Real.log ((L : ℝ) + 6) :=
      Real.log_le_log (by have := (mem_filter.mp hk0S).2.1; exact_mod_cast (by omega : 0 < 6 * k0 + r))
        (by exact_mod_cast hk0_le)
    linarith

private lemma band_assemble {S1 S2 logUL logU'L' logRat invL1 t1 : ℝ}
    {a c m lb : ℕ} (ha : 0 < a) (ht1 : 0 ≤ t1) (hdiff_le : m ≤ c * a)
    (hub : S1 + S2 ≤ (c : ℝ) * ((1 / 6 : ℝ) * logUL + invL1))
    (hlb : ((m : ℝ) / (6 * (a : ℝ))) * logU'L' ≤ S2)
    (hlog_ub : logUL ≤ logRat + t1 / 499000)
    (hlog_lb : logRat - 3 * (a : ℝ) * t1 / 250000 ≤ logU'L')
    (hL1 : invL1 ≤ t1 / 500000)
    (hlog_rat : logRat ≤ (lb : ℝ) / 100000) :
    S1 ≤ (((c * a - m : ℕ) : ℝ) / (6 * (a : ℝ))) * ((lb : ℝ) / 100000) +
      ((2 * c + m : ℕ) : ℝ) * t1 / 400000 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have ha_ne : (a : ℝ) ≠ 0 := haR.ne'
  have hcoeff_cast : (((c * a - m : ℕ) : ℝ) / (6 * (a : ℝ))) =
      (c : ℝ) / 6 - (m : ℝ) / (6 * (a : ℝ)) := by
    rw [Nat.cast_sub hdiff_le, Nat.cast_mul, sub_div]
    congr 1
    calc
      (c : ℝ) * (a : ℝ) / (6 * (a : ℝ))
          = ((c : ℝ) / 6) * ((a : ℝ) / (a : ℝ)) := by ring
      _ = (c : ℝ) / 6 := by rw [div_self ha_ne, mul_one]
  have hmain_mul :
      ((c : ℝ) / 6 - (m : ℝ) / (6 * (a : ℝ))) * logRat ≤
        (((c * a - m : ℕ) : ℝ) / (6 * (a : ℝ))) * ((lb : ℝ) / 100000) := by
    rw [← hcoeff_cast]
    exact mul_le_mul_of_nonneg_left hlog_rat (div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hc_nonneg : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hma_nonneg : (0 : ℝ) ≤ (m : ℝ) / (6 * (a : ℝ)) := by positivity
  have hub1 : (c : ℝ) * ((1 / 6 : ℝ) * logUL + invL1) ≤
      (c : ℝ) / 6 * logRat + (c : ℝ) * ((1 / 6 : ℝ) * (t1 / 499000) + t1 / 500000) := by
    have h1 := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hlog_ub (by norm_num : (0 : ℝ) ≤ 1 / 6)) hL1) hc_nonneg
    have h2 : (c : ℝ) * ((1 / 6 : ℝ) * (logRat + t1 / 499000) + t1 / 500000) =
        (c : ℝ) / 6 * logRat + (c : ℝ) * ((1 / 6 : ℝ) * (t1 / 499000) + t1 / 500000) := by ring
    linarith
  have hma_simp : ((m : ℝ) / (6 * (a : ℝ))) * (3 * (a : ℝ) * t1 / 250000) =
      (m : ℝ) * t1 / 500000 := by
    calc
      ((m : ℝ) / (6 * (a : ℝ))) * (3 * (a : ℝ) * t1 / 250000)
          = ((m : ℝ) * t1 / 500000) * ((a : ℝ) / (a : ℝ)) := by ring
      _ = (m : ℝ) * t1 / 500000 := by rw [div_self ha_ne, mul_one]
  have hlb1 : ((m : ℝ) / (6 * (a : ℝ))) * logRat - (m : ℝ) * t1 / 500000 ≤
      ((m : ℝ) / (6 * (a : ℝ))) * logU'L' := by
    have h1 := mul_le_mul_of_nonneg_left hlog_lb hma_nonneg
    rw [mul_sub, hma_simp] at h1
    exact h1
  have herr : (c : ℝ) * ((1 / 6 : ℝ) * (t1 / 499000) + t1 / 500000) + (m : ℝ) * t1 / 500000 ≤
      ((2 * c + m : ℕ) : ℝ) * t1 / 400000 := by
    push_cast
    nlinarith
  have hdist : ((c : ℝ) / 6 - (m : ℝ) / (6 * (a : ℝ))) * logRat =
      (c : ℝ) / 6 * logRat - ((m : ℝ) / (6 * (a : ℝ))) * logRat := by ring
  linarith

private lemma band_class_bound {n a t d : ℕ} (hn : 250000 < n)
    (ha8 : 8 ≤ a) (ha28 : a ≤ 28) (ht2 : 2 ≤ t) (ht55 : t ≤ 55) (hd : d ∈ divs6) :
    let L := 2 * n / (t + 1)
    let U := 2 * n / t
    ∑ m ∈ (Ioc L U).filter (fun m => Nat.gcd m 6 = d ∧ ¬ a ∣ m), (1 : ℝ) / (m : ℝ) ≤
      (((cnt6 d * a - multCnt6 a d : ℕ) : ℝ) / (6 * (a : ℝ))) * ((logUB t : ℝ) / 100000) +
        ((2 * cnt6 d + multCnt6 a d : ℕ) : ℝ) * ((t : ℝ) + 1) / 400000 := by
  intro L U
  have hL_ge : 8900 ≤ L := by
    dsimp [L]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hLU : L ≤ U := Nat.div_le_div_left (by omega) (by omega)
  have hsplit :
      (∑ m ∈ (Ioc L U).filter (fun m => Nat.gcd m 6 = d ∧ ¬ a ∣ m), (1 : ℝ) / (m : ℝ)) +
        (∑ m ∈ (Ioc L U).filter (fun m => Nat.gcd m 6 = d ∧ a ∣ m), (1 : ℝ) / (m : ℝ)) =
        ∑ m ∈ (Ioc L U).filter (fun m => Nat.gcd m 6 = d), (1 : ℝ) / (m : ℝ) := by
    have hdisj : Disjoint
        ((Ioc L U).filter (fun m => Nat.gcd m 6 = d ∧ ¬ a ∣ m))
        ((Ioc L U).filter (fun m => Nat.gcd m 6 = d ∧ a ∣ m)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
    rw [← Finset.sum_union hdisj]
    congr 1; ext m; simp only [mem_union, mem_filter]; tauto
  -- Upper bound on ∑_{gcd(m, 6) = d} 1/m
  have hub_all :
      ∑ m ∈ (Ioc L U).filter (fun m => Nat.gcd m 6 = d), (1 : ℝ) / (m : ℝ) ≤
        (cnt6 d : ℝ) * ((1 / 6 : ℝ) * (Real.log (U : ℝ) - Real.log (L : ℝ)) + 1 / ((L : ℝ) + 1)) := by
    have hpart :
        ∑ m ∈ (Ioc L U).filter (fun m => Nat.gcd m 6 = d), (1 : ℝ) / (m : ℝ) =
          ∑ r ∈ (range 6).filter (fun r => Nat.gcd r 6 = d),
            ∑ m ∈ (Ioc L U).filter (fun m => m % 6 = r), (1 : ℝ) / (m : ℝ) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext m
        simp only [mem_filter, mem_biUnion, mem_range]
        constructor
        · intro ⟨hm, hgd⟩
          refine ⟨m % 6, ⟨Nat.mod_lt m (by decide), (gcd6_mod m).symm.trans hgd⟩, hm, rfl⟩
        · rintro ⟨r, ⟨_, hrd⟩, hm, rfl⟩
          exact ⟨hm, (gcd6_mod m).trans hrd⟩
      · intro r1 _ r2 _ hne
        exact Finset.disjoint_left.mpr fun m h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hpart]
    calc
      _ ≤ ∑ _r ∈ (range 6).filter (fun r => Nat.gcd r 6 = d),
            ((1 / 6 : ℝ) * (Real.log (U : ℝ) - Real.log (L : ℝ)) + 1 / ((L : ℝ) + 1)) :=
          Finset.sum_le_sum fun r hr =>
            sum_mod6_upper L U r (by omega) hLU (mem_range.mp (mem_filter.mp hr).1)
      _ = (cnt6 d : ℝ) * ((1 / 6 : ℝ) * (Real.log (U : ℝ) - Real.log (L : ℝ)) + 1 / ((L : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; rfl
  -- Lower bound on ∑_{gcd(m, 6) = d, a | m} 1/m
  let L' := 2 * n / (a * (t + 1))
  let U' := 2 * n / (a * t)
  have hL'_eq : L / a = L' := by
    dsimp [L, L']; rw [Nat.div_div_eq_div_mul, Nat.mul_comm (t + 1) a]
  have hU'_eq : U / a = U' := by
    dsimp [U, U']; rw [Nat.div_div_eq_div_mul, Nat.mul_comm t a]
  have hL'_ge : 300 ≤ L' := by
    dsimp [L']
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
  have hlb_mult :
      ((multCnt6 a d : ℝ) / (6 * (a : ℝ))) * (Real.log ((U' : ℝ) + 1) - Real.log ((L' : ℝ) + 6)) ≤
        ∑ m ∈ (Ioc L U).filter (fun m => Nat.gcd m 6 = d ∧ a ∣ m), (1 : ℝ) / (m : ℝ) := by
    have hImg : (Ioc L U).filter (fun m => Nat.gcd m 6 = d ∧ a ∣ m) =
        ((Ioc L' U').filter (fun k => Nat.gcd (a * k) 6 = d)).image (fun k => a * k) := by
      ext m
      simp only [mem_filter, mem_Ioc, mem_image]
      constructor
      · rintro ⟨⟨hmL, hmU⟩, hgd, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨⟨?_, ?_⟩, hgd⟩, rfl⟩
        · rw [← hL'_eq]; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hmL)
        · rw [← hU'_eq]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmU)
      · rintro ⟨k, ⟨⟨hkL, hkU⟩, hgd⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, hgd, ⟨k, rfl⟩⟩
        · rw [← hL'_eq] at hkL
          rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul (by omega)).mp hkL
        · rw [← hU'_eq] at hkU
          rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hkU
    rw [hImg, Finset.sum_image (fun k1 _ k2 _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
    have hpull : ∑ k ∈ (Ioc L' U').filter (fun k => Nat.gcd (a * k) 6 = d),
        (1 : ℝ) / ((a * k : ℕ) : ℝ) =
        (1 / (a : ℝ)) * ∑ k ∈ (Ioc L' U').filter (fun k => Nat.gcd (a * k) 6 = d),
          (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      push_cast; ring
    rw [hpull]
    have hpart' :
        ∑ k ∈ (Ioc L' U').filter (fun k => Nat.gcd (a * k) 6 = d), (1 : ℝ) / (k : ℝ) =
          ∑ r ∈ (range 6).filter (fun r => Nat.gcd (a * r) 6 = d),
            ∑ k ∈ (Ioc L' U').filter (fun k => k % 6 = r), (1 : ℝ) / (k : ℝ) := by
      have hgcd_mod : ∀ k : ℕ, Nat.gcd (a * (k % 6)) 6 = Nat.gcd (a * k) 6 := fun k => by
        rw [gcd6_mod (a * (k % 6)), gcd6_mod (a * k), Nat.mul_mod a (k % 6) 6, Nat.mul_mod a k 6, Nat.mod_mod]
      rw [← Finset.sum_biUnion]
      · congr 1; ext k
        simp only [mem_filter, mem_biUnion, mem_range]
        constructor
        · intro ⟨hk, hgd⟩
          exact ⟨k % 6, ⟨Nat.mod_lt k (by decide), (hgcd_mod k).trans hgd⟩, hk, rfl⟩
        · rintro ⟨r, ⟨_, hrd⟩, hk, rfl⟩
          exact ⟨hk, (hgcd_mod k).symm.trans hrd⟩
      · intro r1 _ r2 _ hne
        exact Finset.disjoint_left.mpr fun k h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hpart']
    have hsum_lb :
        (multCnt6 a d : ℝ) * ((1 / 6 : ℝ) * (Real.log ((U' : ℝ) + 1) - Real.log ((L' : ℝ) + 6))) ≤
          ∑ r ∈ (range 6).filter (fun r => Nat.gcd (a * r) 6 = d),
            ∑ k ∈ (Ioc L' U').filter (fun k => k % 6 = r), (1 : ℝ) / (k : ℝ) := by
      calc
        _ = ∑ _r ∈ (range 6).filter (fun r => Nat.gcd (a * r) 6 = d),
              ((1 / 6 : ℝ) * (Real.log ((U' : ℝ) + 1) - Real.log ((L' : ℝ) + 6))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ ≤ _ := Finset.sum_le_sum fun r hr =>
            sum_mod6_lower L' U' r (by omega) (mem_range.mp (mem_filter.mp hr).1)
    have hmul := mul_le_mul_of_nonneg_left hsum_lb (show (0 : ℝ) ≤ 1 / (a : ℝ) by positivity)
    have hrew : (1 / (a : ℝ)) * ((multCnt6 a d : ℝ) * ((1 / 6 : ℝ) *
        (Real.log ((U' : ℝ) + 1) - Real.log ((L' : ℝ) + 6)))) =
        ((multCnt6 a d : ℝ) / (6 * (a : ℝ))) *
          (Real.log ((U' : ℝ) + 1) - Real.log ((L' : ℝ) + 6)) := by ring
    linarith
  -- Bound log(U) - log(L) ≤ log((t+1)/t) + (t+1) / 499000
  have hlog_ub : Real.log (U : ℝ) - Real.log (L : ℝ) ≤
      Real.log (((t : ℝ) + 1) / (t : ℝ)) + ((t : ℝ) + 1) / 499000 := by
    have hU_le : (U : ℝ) ≤ 2 * (n : ℝ) / (t : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (2 * n) t
    have hL_ge' : (2 * (n : ℝ) - ((t : ℝ) + 1)) / ((t : ℝ) + 1) ≤ (L : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : 2 * n < (L + 1) * (t + 1) := by
        dsimp [L]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
      have hnatR : (2 : ℝ) * n < ((L : ℝ) + 1) * ((t : ℝ) + 1) := by exact_mod_cast hnat
      linarith
    have hden_pos : (0 : ℝ) < 2 * (n : ℝ) - ((t : ℝ) + 1) := by
      have : (250000 : ℝ) < n := by exact_mod_cast hn
      have : (t : ℝ) ≤ 55 := by exact_mod_cast ht55
      linarith
    have hratio : (U : ℝ) / (L : ℝ) ≤
        (((t : ℝ) + 1) / (t : ℝ)) * (2 * (n : ℝ) / (2 * (n : ℝ) - ((t : ℝ) + 1))) := by
      have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      have h1 : (U : ℝ) / (L : ℝ) ≤ (2 * (n : ℝ) / (t : ℝ)) /
          ((2 * (n : ℝ) - ((t : ℝ) + 1)) / ((t : ℝ) + 1)) :=
        div_le_div₀ (by positivity) hU_le (by positivity) hL_ge'
      have h2 : (2 * (n : ℝ) / (t : ℝ)) / ((2 * (n : ℝ) - ((t : ℝ) + 1)) / ((t : ℝ) + 1)) =
          (((t : ℝ) + 1) / (t : ℝ)) * (2 * (n : ℝ) / (2 * (n : ℝ) - ((t : ℝ) + 1))) := by
        field_simp
      linarith
    have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
    have hLpos' : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    rw [← Real.log_div hUpos.ne' hLpos'.ne']
    have hlog1 := Real.log_le_log (div_pos hUpos hLpos') hratio
    rw [Real.log_mul (by positivity) (by positivity)] at hlog1
    have hlog2 := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 2 * (n : ℝ) / (2 * (n : ℝ) - ((t : ℝ) + 1)) by positivity)
    have hsub2 : 2 * (n : ℝ) / (2 * (n : ℝ) - ((t : ℝ) + 1)) - 1 =
        ((t : ℝ) + 1) / (2 * (n : ℝ) - ((t : ℝ) + 1)) := by field_simp; ring
    rw [hsub2] at hlog2
    have h499 : ((t : ℝ) + 1) / (2 * (n : ℝ) - ((t : ℝ) + 1)) ≤ ((t : ℝ) + 1) / 499000 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      have : (250000 : ℝ) < n := by exact_mod_cast hn
      have : (t : ℝ) ≤ 55 := by exact_mod_cast ht55
      linarith
    linarith
  -- Bound log(U' + 1) - log(L' + 6) ≥ log((t+1)/t) - 3 * a * (t+1) / 250000
  have hlog_lb : Real.log (((t : ℝ) + 1) / (t : ℝ)) - 3 * (a : ℝ) * ((t : ℝ) + 1) / 250000 ≤
      Real.log ((U' : ℝ) + 1) - Real.log ((L' : ℝ) + 6) := by
    have hU'_gt : 2 * (n : ℝ) / ((a : ℝ) * (t : ℝ)) ≤ (U' : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : 2 * n < (U' + 1) * (a * t) := by
        dsimp [U']; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
      have hnatR : (2 : ℝ) * n < ((U' : ℝ) + 1) * ((a : ℝ) * (t : ℝ)) := by exact_mod_cast hnat
      linarith
    have hL'_le : (L' : ℝ) + 6 ≤ (2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) /
        ((a : ℝ) * ((t : ℝ) + 1)) := by
      have h1 : (L' : ℝ) ≤ 2 * (n : ℝ) / ((a : ℝ) * ((t : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (2 * n) (a * (t + 1))
      have h2 : 2 * (n : ℝ) / ((a : ℝ) * ((t : ℝ) + 1)) + 6 =
          (2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) / ((a : ℝ) * ((t : ℝ) + 1)) := by
        field_simp
      linarith
    have hratio : (((t : ℝ) + 1) / (t : ℝ)) /
        ((2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) / (2 * (n : ℝ))) ≤
        ((U' : ℝ) + 1) / ((L' : ℝ) + 6) := by
      have h1 : (2 * (n : ℝ) / ((a : ℝ) * (t : ℝ))) /
          ((2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) / ((a : ℝ) * ((t : ℝ) + 1))) ≤
          ((U' : ℝ) + 1) / ((L' : ℝ) + 6) :=
        div_le_div₀ (by positivity) hU'_gt (by positivity) hL'_le
      have h2 : (2 * (n : ℝ) / ((a : ℝ) * (t : ℝ))) /
          ((2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) / ((a : ℝ) * ((t : ℝ) + 1))) =
          (((t : ℝ) + 1) / (t : ℝ)) /
            ((2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) / (2 * (n : ℝ))) := by
        field_simp
      linarith
    rw [← Real.log_div (by positivity) (by positivity)]
    have hlog1 := Real.log_le_log (by positivity) hratio
    rw [Real.log_div (by positivity) (by positivity)] at hlog1
    have hlog2 := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) / (2 * (n : ℝ)) by positivity)
    have hsub2 : (2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) / (2 * (n : ℝ)) - 1 =
        3 * (a : ℝ) * ((t : ℝ) + 1) / (n : ℝ) := by field_simp; ring
    rw [hsub2] at hlog2
    have h250 : 3 * (a : ℝ) * ((t : ℝ) + 1) / (n : ℝ) ≤
        3 * (a : ℝ) * ((t : ℝ) + 1) / 250000 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      exact_mod_cast (by omega : 250000 ≤ n)
    linarith
  -- Bound 1 / (L + 1) ≤ (t + 1) / 500000
  have hL1 : 1 / ((L : ℝ) + 1) ≤ ((t : ℝ) + 1) / 500000 := by
    have hnat : 2 * n < (L + 1) * (t + 1) := by
      dsimp [L]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
    have hnatR : (500000 : ℝ) ≤ ((L : ℝ) + 1) * ((t : ℝ) + 1) := by
      exact_mod_cast (by omega : 500000 ≤ (L + 1) * (t + 1))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- Assemble the main term and error term cleanly (keeping cnt6 / multCnt6 / logUB opaque)
  exact band_assemble (by omega) (by positivity)
    (cnt6_mul_ge a (mem_Icc.mpr ⟨ha8, ha28⟩) d hd)
    (by rw [hsplit]; exact hub_all) hlb_mult hlog_ub hlog_lb hL1
    (log_ratio_le_logUB (t := t) (by omega))

-- ============================================================================
-- Section 3: Disjoint multiples & main proof of R3.H2.R1.H2
-- ============================================================================

private theorem small_8_to_28 (n : ℕ) (A : Finset ℕ) (hn : 250000 < n)
    (hA : Erdos542.IsLcmFree n A) (hex : ∃ a ∈ A, 8 ≤ a ∧ a ≤ 28) :
    (∑ b ∈ A, (1 : ℝ) / b) ≤ 1 := by
  classical
  obtain ⟨a, haA, ha8, ha28⟩ := hex
  let W : ℕ → ℝ := fun m => (wInt (2 * n / m) (Nat.gcd m 6) : ℝ) / (1000 * (m : ℝ))
  let pool := (Icc 1 n).filter (fun m => ¬ a ∣ m)
  let mults : ℕ → Finset ℕ := fun b => (Icc 1 (n / b)).image (fun k => k * b)
  have hcov : ∀ b ∈ A.erase a, (1 : ℝ) / (b : ℝ) ≤ ∑ m ∈ mults b, W m := by
    intro b hb
    have hbA : b ∈ A := mem_of_mem_erase hb
    have hba : b ≠ a := (mem_erase.mp hb).1
    have hb_icc := mem_Icc.mp (hA.1 hbA)
    have hb_pos : 0 < b := by omega
    have hlcm : n < Nat.lcm a b := hA.2 haA hbA hba.symm
    have hle_mul : Nat.lcm a b ≤ a * b := Nat.lcm_le_mul (by omega) hb_pos
    have hlt28 : n < 28 * b := by nlinarith
    let u := 2 * n / b
    have hu_mem : u ∈ Icc 2 55 := mem_Icc.mpr ⟨
      (Nat.le_div_iff_mul_le hb_pos).mpr (by omega),
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb_pos).mpr (by omega))⟩
    have hq_eq : n / b = u / 2 := by
      dsimp [u]; rw [Nat.div_div_eq_div_mul, Nat.mul_comm b 2, Nat.mul_div_mul_left n b (by omega : 0 < 2)]
    rw [show mults b = (Icc 1 (u / 2)).image (fun k => k * b) by dsimp [mults]; rw [hq_eq]]
    rw [Finset.sum_image (fun k1 _ k2 _ h => Nat.eq_of_mul_eq_mul_right hb_pos h)]
    have hnat := cov_ok (Nat.gcd b 6) (gcd6_mem b) u hu_mem
    have hreal : (1000 * L27 : ℝ) ≤
        ∑ k ∈ Icc 1 (u / 2),
          ((wInt (u / k) (Nat.gcd (k * Nat.gcd b 6) 6) : ℝ) * ((L27 / k : ℕ) : ℝ)) := by
      exact_mod_cast hnat
    have hdiv_step : ∀ k ∈ Icc 1 (u / 2),
        ((L27 / k : ℕ) : ℝ) = (L27 : ℝ) / (k : ℝ) := by
      intro k hk
      have hk27 : k ∈ Icc 1 27 := mem_Icc.mpr ⟨(mem_Icc.mp hk).1, by have := (mem_Icc.mp hu_mem).2; have := (mem_Icc.mp hk).2; omega⟩
      have hdvd := dvd_L27 k hk27
      have hkpos : (k : ℝ) ≠ 0 := by have := (mem_Icc.mp hk).1; positivity
      rw [eq_div_iff hkpos]
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hsum_eq :
        ∑ k ∈ Icc 1 (u / 2), W (k * b) =
          (1 / (1000 * (L27 : ℝ) * (b : ℝ))) *
            ∑ k ∈ Icc 1 (u / 2),
              ((wInt (u / k) (Nat.gcd (k * Nat.gcd b 6) 6) : ℝ) * ((L27 / k : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkpos : 0 < k := (mem_Icc.mp hk).1
      have hdiv_eq : 2 * n / (k * b) = u / k := by
        dsimp [u]; rw [Nat.div_div_eq_div_mul, Nat.mul_comm b k]
      have hgcd_eq : Nat.gcd (k * b) 6 = Nat.gcd (k * Nat.gcd b 6) 6 := gcd6_mul k b
      dsimp [W]
      rw [hdiv_eq, hgcd_eq, hdiv_step k hk]
      have hL27pos : (L27 : ℝ) ≠ 0 := by norm_num [L27]
      have hbR : (b : ℝ) ≠ 0 := by positivity
      have hkR : (k : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [hsum_eq]
    have hmul := mul_le_mul_of_nonneg_left hreal (show (0 : ℝ) ≤ 1 / (1000 * (L27 : ℝ) * (b : ℝ)) by
      have : (0 : ℝ) < L27 := by norm_num [L27]
      positivity)
    have hleft : (1 / (1000 * (L27 : ℝ) * (b : ℝ))) * (1000 * (L27 : ℝ)) = 1 / (b : ℝ) := by
      have : (L27 : ℝ) ≠ 0 := by norm_num [L27]
      have : (b : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  have hsub_pool : ∀ b ∈ A.erase a, mults b ⊆ pool := by
    intro b hb m hm
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    have hbA := mem_of_mem_erase hb
    have hba := (mem_erase.mp hb).1
    have hb_icc := mem_Icc.mp (hA.1 hbA)
    have hk_icc := mem_Icc.mp hk
    have hmn : k * b ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hk_icc.2
    have hkb_pos : 0 < k * b := Nat.mul_pos (by omega) (by omega)
    have hnot_dvd : ¬ a ∣ k * b := by
      intro hdvd
      have hlcm : n < Nat.lcm a b := hA.2 haA hbA hba.symm
      have hle := Nat.le_of_dvd hkb_pos (Nat.lcm_dvd hdvd (dvd_mul_left b k))
      omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hkb_pos, hmn⟩, hnot_dvd⟩
  have hdisj : Set.PairwiseDisjoint (A.erase a : Set ℕ) mults := by
    intro b1 hb1 b2 hb2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm1 hm2
    obtain ⟨k1, hk1, rfl⟩ := mem_image.mp hm1
    obtain ⟨k2, hk2, heq⟩ := mem_image.mp hm2
    have hb1A := mem_of_mem_erase (mem_coe.mp hb1)
    have hb2A := mem_of_mem_erase (mem_coe.mp hb2)
    have hb1pos : 0 < b1 := (mem_Icc.mp (hA.1 hb1A)).1
    have hk1_icc := mem_Icc.mp hk1
    have hmn : k1 * b1 ≤ n := (Nat.le_div_iff_mul_le hb1pos).mp hk1_icc.2
    have hlcm : n < Nat.lcm b1 b2 := hA.2 hb1A hb2A hne
    have hkb1_pos : 0 < k1 * b1 := Nat.mul_pos (by omega) hb1pos
    have hle := Nat.le_of_dvd hkb1_pos (Nat.lcm_dvd (dvd_mul_left b1 k1) (heq ▸ dvd_mul_left b2 k2))
    omega
  have hsum_erase : ∑ b ∈ A.erase a, (1 : ℝ) / (b : ℝ) ≤ ∑ m ∈ pool, W m := by
    calc
      ∑ b ∈ A.erase a, (1 : ℝ) / (b : ℝ)
          ≤ ∑ b ∈ A.erase a, ∑ m ∈ mults b, W m := Finset.sum_le_sum hcov
      _ = ∑ m ∈ (A.erase a).biUnion mults, W m := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ m ∈ pool, W m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hsub_pool)
              (fun _ _ _ => by dsimp [W]; positivity)
  -- Partition `pool` by `t = 2 * n / m ∈ Icc 2 55` and `d = gcd(m, 6) ∈ divs6`
  have hpool_decomp :
      ∑ m ∈ pool, W m =
        ∑ t ∈ Icc 2 55, ∑ d ∈ divs6,
          ((wInt t d : ℝ) / 1000) *
            ∑ m ∈ (Ioc (2 * n / (t + 1)) (2 * n / t)).filter (fun m => Nat.gcd m 6 = d ∧ ¬ a ∣ m),
              (1 : ℝ) / (m : ℝ) := by
    let P2 := (Icc 2 55) ×ˢ divs6
    have hfib : ∑ m ∈ pool.filter (fun m => 2 * n / m ∈ Icc 2 55), W m =
        ∑ p ∈ P2, ∑ m ∈ (pool.filter (fun m => 2 * n / m ∈ Icc 2 55)).filter
          (fun m => (2 * n / m, Nat.gcd m 6) = p), W m := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun m hm => mem_product.mpr ⟨(mem_filter.mp hm).2, gcd6_mem m⟩) W
    have hdrop : ∑ m ∈ pool, W m = ∑ m ∈ pool.filter (fun m => 2 * n / m ∈ Icc 2 55), W m := by
      symm
      apply Finset.sum_subset (filter_subset _ pool)
      intro m hm hnm
      have hnt : 2 * n / m ∉ Icc 2 55 := fun ht => hnm (mem_filter.mpr ⟨hm, ht⟩)
      dsimp [W]; rw [wInt_zero_of_not_mem hnt]; simp
    rw [hdrop, hfib, Finset.sum_product]
    apply Finset.sum_congr rfl; intro t ht
    apply Finset.sum_congr rfl; intro d hd
    have hset : (pool.filter (fun m => 2 * n / m ∈ Icc 2 55)).filter
        (fun m => (2 * n / m, Nat.gcd m 6) = (t, d)) =
        (Ioc (2 * n / (t + 1)) (2 * n / t)).filter (fun m => Nat.gcd m 6 = d ∧ ¬ a ∣ m) := by
      have ht2 := (mem_Icc.mp ht).1
      ext m
      simp only [pool, mem_filter, mem_Icc, mem_Ioc, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨hm1, _⟩, hna⟩, _⟩, htm, hdm⟩
        have h1 : 2 * n / (t + 1) < m := by
          apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          have := Nat.lt_mul_of_div_lt (show 2 * n / m < t + 1 by omega) (by omega)
          linarith
        have h2 : m ≤ 2 * n / t := by
          apply (Nat.le_div_iff_mul_le (by omega)).mpr
          have := Nat.div_mul_le_self (2 * n) m
          rw [htm] at this; linarith
        exact ⟨⟨h1, h2⟩, hdm, hna⟩
      · rintro ⟨⟨h1, h2⟩, hdm, hna⟩
        have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h1)
        have hmn : m ≤ n := by
          have : 2 * n / t ≤ n := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
          omega
        have htm : 2 * n / m = t := by
          apply Nat.div_eq_of_lt_le
          · have := (Nat.le_div_iff_mul_le (by omega)).mp h2; linarith
          · have := (Nat.div_lt_iff_lt_mul (by omega)).mp h1; linarith
        have ht55 := (mem_Icc.mp ht).2
        exact ⟨⟨⟨⟨hm1, hmn⟩, hna⟩, ⟨by omega, by omega⟩⟩, htm, hdm⟩
    rw [hset, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m hm
    have ht2 := (mem_Icc.mp ht).1
    have ⟨hm_ioc, hdm, _⟩ := mem_filter.mp hm
    have ⟨h1, h2⟩ := mem_Ioc.mp hm_ioc
    have htm : 2 * n / m = t := by
      apply Nat.div_eq_of_lt_le
      · have := (Nat.le_div_iff_mul_le (by omega)).mp h2; linarith
      · have := (Nat.div_lt_iff_lt_mul (by omega)).mp h1; linarith
    dsimp [W]; rw [htm, hdm]; ring
  -- Apply band_class_bound on every (t, d) and close with total_ok!
  have hpool_le :
      ∑ m ∈ pool, W m ≤
        ∑ t ∈ Icc 2 55, ∑ d ∈ divs6,
          ((wInt t d : ℝ) / 1000) *
            ((((cnt6 d * a - multCnt6 a d : ℕ) : ℝ) / (6 * (a : ℝ))) * ((logUB t : ℝ) / 100000) +
              ((2 * cnt6 d + multCnt6 a d : ℕ) : ℝ) * ((t : ℝ) + 1) / 400000) := by
    rw [hpool_decomp]
    apply Finset.sum_le_sum; intro t ht
    apply Finset.sum_le_sum; intro d hd
    exact mul_le_mul_of_nonneg_left
      (band_class_bound hn ha8 ha28 (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 hd)
      (by positivity)
  have htot_nat := total_ok a (mem_Icc.mpr ⟨ha8, ha28⟩)
  have htot_real :
      (24 * 1000 * 100000 : ℝ) +
        ∑ t ∈ Icc 2 55, ∑ d ∈ divs6,
          ((wInt t d : ℝ) * 4 * ((cnt6 d * a - multCnt6 a d : ℕ) : ℝ) * (logUB t : ℝ) +
           (wInt t d : ℝ) * 6 * (a : ℝ) * ((2 * cnt6 d + multCnt6 a d : ℕ) : ℝ) * ((t : ℝ) + 1)) ≤
        24 * (a : ℝ) * 1000 * 100000 := by
    exact_mod_cast htot_nat
  have hscale :
      (1 : ℝ) / (a : ℝ) +
        ∑ t ∈ Icc 2 55, ∑ d ∈ divs6,
          ((wInt t d : ℝ) / 1000) *
            ((((cnt6 d * a - multCnt6 a d : ℕ) : ℝ) / (6 * (a : ℝ))) * ((logUB t : ℝ) / 100000) +
              ((2 * cnt6 d + multCnt6 a d : ℕ) : ℝ) * ((t : ℝ) + 1) / 400000) =
        ((24 * 1000 * 100000 : ℝ) +
          ∑ t ∈ Icc 2 55, ∑ d ∈ divs6,
            ((wInt t d : ℝ) * 4 * ((cnt6 d * a - multCnt6 a d : ℕ) : ℝ) * (logUB t : ℝ) +
             (wInt t d : ℝ) * 6 * (a : ℝ) * ((2 * cnt6 d + multCnt6 a d : ℕ) : ℝ) * ((t : ℝ) + 1))) /
          (24 * (a : ℝ) * 1000 * 100000) := by
    have ha_ne : (a : ℝ) ≠ 0 := by positivity
    rw [add_div, Finset.sum_div]
    congr 1
    · field_simp
    · apply Finset.sum_congr rfl; intro t _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro d _
      field_simp; ring
  have hbound :
      (1 : ℝ) / (a : ℝ) + ∑ m ∈ pool, W m ≤ 1 := by
    have hdiv1 :
        ((24 * 1000 * 100000 : ℝ) +
          ∑ t ∈ Icc 2 55, ∑ d ∈ divs6,
            ((wInt t d : ℝ) * 4 * ((cnt6 d * a - multCnt6 a d : ℕ) : ℝ) * (logUB t : ℝ) +
             (wInt t d : ℝ) * 6 * (a : ℝ) * ((2 * cnt6 d + multCnt6 a d : ℕ) : ℝ) * ((t : ℝ) + 1))) /
          (24 * (a : ℝ) * 1000 * 100000) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact htot_real
    linarith
  have hsplitA : ∑ b ∈ A, (1 : ℝ) / (b : ℝ) = 1 / (a : ℝ) + ∑ b ∈ A.erase a, (1 : ℝ) / (b : ℝ) :=
    (Finset.add_sum_erase A (fun b => (1 : ℝ) / (b : ℝ)) haA).symm
  linarith

end OMA.OnlyTwoSmall8To28

private theorem result : Local542.H2 :=
  fun n A hn hA hex => OMA.OnlyTwoSmall8To28.small_8_to_28 n A hn hA hex

end Child1

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R3.H2 :=
  Local542.main Child0.result Child1.result
