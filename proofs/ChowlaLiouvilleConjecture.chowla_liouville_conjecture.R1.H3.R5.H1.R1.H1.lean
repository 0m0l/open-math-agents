import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H1_R1
open Finset

-- Credit: @Oceanswave

/-!
# Proof of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R5.H1.R1.H1`

We prove the bounded-sequence short-interval averaging inequality:
1. **Single-shift bound**: for any `a : ℕ → ℝ` with `∀ n, |a n| ≤ 1` and any `N, h : ℕ`,
   `|∑ n ∈ Icc 1 N, a (n + h) - ∑ n ∈ Icc 1 N, a n| ≤ 2 * h`.
   - If `N ≤ h`, each sum has at most `N ≤ h` terms bounded in absolute value by `1`.
   - If `h < N`, reindexing `∑ n ∈ Icc 1 N, a (n + h) = ∑ m ∈ Icc (1 + h) (N + h), a m`
     cancels the common block `Icc (h + 1) N`, leaving two boundary tails of length `h`.
2. **Averaging over `1 ≤ h ≤ H`**: swapping the sums over `n ∈ Icc 1 N` and `h ∈ Icc 1 H`
   expresses the difference as the average over `h ∈ Icc 1 H` of the single-shift errors divided
   by `N`, yielding an upper bound of `2 * H / N`.
-/

lemma abs_sum_Icc_le_card (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (u v : ℕ) :
    |∑ m ∈ Icc u v, a m| ≤ ((Icc u v).card : ℝ) := by
  calc |∑ m ∈ Icc u v, a m|
      ≤ ∑ m ∈ Icc u v, |a m| := abs_sum_le_sum_abs a (Icc u v)
    _ ≤ ∑ _m ∈ Icc u v, (1 : ℝ) := sum_le_sum fun m _ => ha m
    _ = ((Icc u v).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]

lemma abs_sum_shift_sub_le (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (N h : ℕ) :
    |∑ n ∈ Icc 1 N, a (n + h) - ∑ n ∈ Icc 1 N, a n| ≤ 2 * (h : ℝ) := by
  by_cases hNh : N ≤ h
  · have hcard : (Icc 1 N).card = N := by
      rw [Nat.card_Icc]
      omega
    have h1 : |∑ n ∈ Icc 1 N, a (n + h)| ≤ (N : ℝ) := by
      calc |∑ n ∈ Icc 1 N, a (n + h)|
          ≤ ∑ n ∈ Icc 1 N, |a (n + h)| :=
            abs_sum_le_sum_abs (fun n => a (n + h)) (Icc 1 N)
        _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := sum_le_sum fun n _ => ha (n + h)
        _ = ((Icc 1 N).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
        _ = (N : ℝ) := by rw [hcard]
    have h2 : |∑ n ∈ Icc 1 N, a n| ≤ (N : ℝ) := by
      have := abs_sum_Icc_le_card a ha 1 N
      rwa [hcard] at this
    have hNh_real : (N : ℝ) ≤ (h : ℝ) := by exact_mod_cast hNh
    have htri : |∑ n ∈ Icc 1 N, a (n + h) - ∑ n ∈ Icc 1 N, a n| ≤
        |∑ n ∈ Icc 1 N, a (n + h)| + |∑ n ∈ Icc 1 N, a n| := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith
  · have hhN : h < N := by omega
    have himg : (Icc 1 N).image (fun n => n + h) = Icc (1 + h) (N + h) := by
      ext m
      simp only [mem_image, mem_Icc]
      constructor
      · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
        omega
      · rintro ⟨hm1, hm2⟩
        exact ⟨m - h, ⟨by omega, by omega⟩, by omega⟩
    have hshift : ∑ n ∈ Icc 1 N, a (n + h) = ∑ m ∈ Icc (1 + h) (N + h), a m := by
      rw [← himg]
      exact (sum_image (f := a) (g := fun n => n + h)
        (fun x _ y _ hxy => by dsimp only at hxy; omega)).symm
    have hunion1 : Icc 1 N = Icc 1 h ∪ Icc (h + 1) N := by
      ext m
      simp only [mem_union, mem_Icc]
      omega
    have hdisj1 : Disjoint (Icc 1 h) (Icc (h + 1) N) :=
      disjoint_left.mpr fun m hm1 hm2 => by
        rw [mem_Icc] at hm1 hm2
        omega
    have hunion2 : Icc (1 + h) (N + h) =
        Icc (h + 1) N ∪ Icc (N + 1) (N + h) := by
      ext m
      simp only [mem_union, mem_Icc]
      omega
    have hdisj2 : Disjoint (Icc (h + 1) N) (Icc (N + 1) (N + h)) :=
      disjoint_left.mpr fun m hm1 hm2 => by
        rw [mem_Icc] at hm1 hm2
        omega
    have hdiff : ∑ n ∈ Icc 1 N, a (n + h) - ∑ n ∈ Icc 1 N, a n =
        ∑ m ∈ Icc (N + 1) (N + h), a m - ∑ m ∈ Icc 1 h, a m := by
      rw [hshift, hunion1, hunion2, sum_union hdisj1, sum_union hdisj2]
      ring
    rw [hdiff]
    have hc1 : (Icc (N + 1) (N + h)).card = h := by
      rw [Nat.card_Icc]
      omega
    have hc2 : (Icc 1 h).card = h := by
      rw [Nat.card_Icc]
      omega
    have hb1 : |∑ m ∈ Icc (N + 1) (N + h), a m| ≤ (h : ℝ) := by
      have := abs_sum_Icc_le_card a ha (N + 1) (N + h)
      rwa [hc1] at this
    have hb2 : |∑ m ∈ Icc 1 h, a m| ≤ (h : ℝ) := by
      have := abs_sum_Icc_le_card a ha 1 h
      rwa [hc2] at this
    have htri : |∑ m ∈ Icc (N + 1) (N + h), a m - ∑ m ∈ Icc 1 h, a m| ≤
        |∑ m ∈ Icc (N + 1) (N + h), a m| + |∑ m ∈ Icc 1 h, a m| := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H1_R1.H1 := by
  intro a ha H N hH hN
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcardH : (Icc 1 H).card = H := by
    rw [Nat.card_Icc]
    omega
  have hrewrite :
      (∑ n ∈ Icc 1 N, a n) / (N : ℝ) -
        (∑ n ∈ Icc 1 N, (∑ h ∈ Icc 1 H, a (n + h)) / (H : ℝ)) / (N : ℝ) =
      ((∑ h ∈ Icc 1 H,
        (∑ n ∈ Icc 1 N, a n - ∑ n ∈ Icc 1 N, a (n + h))) / (H : ℝ)) / (N : ℝ) := by
    have hconst : ∑ n ∈ Icc 1 N, a n =
        (∑ _h ∈ Icc 1 H, ∑ n ∈ Icc 1 N, a n) / (H : ℝ) := by
      rw [sum_const, hcardH, nsmul_eq_mul, mul_div_cancel_left₀ _ hH_pos.ne']
    have hswap : ∑ n ∈ Icc 1 N, (∑ h ∈ Icc 1 H, a (n + h)) / (H : ℝ) =
        (∑ h ∈ Icc 1 H, ∑ n ∈ Icc 1 N, a (n + h)) / (H : ℝ) := by
      rw [← sum_div, sum_comm]
    conv_lhs => rw [hswap, ← sub_div, hconst, ← sub_div, ← sum_sub_distrib]
  rw [hrewrite, abs_div, abs_of_pos hN_pos, abs_div, abs_of_pos hH_pos]
  have hsum_le :
      |∑ h ∈ Icc 1 H, (∑ n ∈ Icc 1 N, a n - ∑ n ∈ Icc 1 N, a (n + h))| ≤
        (H : ℝ) * (2 * (H : ℝ)) := by
    calc |∑ h ∈ Icc 1 H, (∑ n ∈ Icc 1 N, a n - ∑ n ∈ Icc 1 N, a (n + h))|
        ≤ ∑ h ∈ Icc 1 H, |∑ n ∈ Icc 1 N, a n - ∑ n ∈ Icc 1 N, a (n + h)| :=
          abs_sum_le_sum_abs _ (Icc 1 H)
      _ ≤ ∑ _h ∈ Icc 1 H, (2 * (H : ℝ)) := by
          refine sum_le_sum fun h hh => ?_
          rw [abs_sub_comm]
          have hle : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (mem_Icc.mp hh).2
          linarith [abs_sum_shift_sub_le a ha N h]
      _ = (H : ℝ) * (2 * (H : ℝ)) := by
          rw [sum_const, hcardH, nsmul_eq_mul]
  have hdivH :
      |∑ h ∈ Icc 1 H, (∑ n ∈ Icc 1 N, a n - ∑ n ∈ Icc 1 N, a (n + h))| /
        (H : ℝ) ≤ 2 * (H : ℝ) := by
    calc |∑ h ∈ Icc 1 H, (∑ n ∈ Icc 1 N, a n - ∑ n ∈ Icc 1 N, a (n + h))| /
          (H : ℝ)
        ≤ ((H : ℝ) * (2 * (H : ℝ))) / (H : ℝ) := div_le_div_of_nonneg_right hsum_le hH_pos.le
      _ = 2 * (H : ℝ) := mul_div_cancel_left₀ _ hH_pos.ne'
  exact div_le_div_of_nonneg_right hdivH hN_pos.le

