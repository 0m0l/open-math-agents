-- Credit: @dynamicwebpaige

import OMAStatements.S_mo_293020

namespace Mo293020Proof

open OMA.S_mo_293020 (coinPMF diePMF tvDist)
open Finset

/-! Section 1: Basic properties of coinPMF and diePMF -/

private lemma coinPMF_nonneg : ∀ n z, 0 ≤ coinPMF n z
  | 0, z => by unfold coinPMF; split_ifs <;> norm_num
  | n + 1, z => by
    unfold coinPMF
    linarith [coinPMF_nonneg n (z - 1), coinPMF_nonneg n (z + 1)]

private lemma diePMF_nonneg : ∀ m k z, 0 ≤ diePMF m k z
  | 0, _, z => by unfold diePMF; split_ifs <;> norm_num
  | m + 1, k, z => by
    unfold diePMF
    apply mul_nonneg
    · positivity
    · apply Finset.sum_nonneg
      intro j _
      exact diePMF_nonneg m k _

private lemma tsum_sub_right (f : ℤ → ℝ) (c : ℤ) : ∑' z : ℤ, f (z - c) = ∑' z : ℤ, f z :=
  Equiv.tsum_eq (Equiv.subRight c) f

private lemma tsum_add_right (f : ℤ → ℝ) (c : ℤ) : ∑' z : ℤ, f (z + c) = ∑' z : ℤ, f z :=
  Equiv.tsum_eq (Equiv.addRight c) f

private lemma tsum_neg_int (f : ℤ → ℝ) : ∑' z : ℤ, f (-z) = ∑' z : ℤ, f z :=
  Equiv.tsum_eq (Equiv.neg ℤ) f

private lemma summable_sub_right {f : ℤ → ℝ} (hf : Summable f) (c : ℤ) :
    Summable (fun z : ℤ => f (z - c)) :=
  hf.comp_injective (Equiv.subRight c).injective

private lemma summable_add_right {f : ℤ → ℝ} (hf : Summable f) (c : ℤ) :
    Summable (fun z : ℤ => f (z + c)) :=
  hf.comp_injective (Equiv.addRight c).injective

private lemma coinPMF_eq_zero_of_abs_gt : ∀ (n : ℕ) (z : ℤ), (n : ℤ) < |z| → coinPMF n z = 0
  | 0, z, hz => by
    unfold coinPMF
    have hne : z ≠ 0 := by intro h; subst h; simp at hz
    simp [hne]
  | n + 1, z, hz => by
    unfold coinPMF
    have h1 : (n : ℤ) < |z - 1| := by
      rw [lt_abs] at hz ⊢
      rcases hz with h | h
      · left; omega
      · right; omega
    have h2 : (n : ℤ) < |z + 1| := by
      rw [lt_abs] at hz ⊢
      rcases hz with h | h
      · left; omega
      · right; omega
    rw [coinPMF_eq_zero_of_abs_gt n (z - 1) h1, coinPMF_eq_zero_of_abs_gt n (z + 1) h2]
    ring

private lemma diePMF_eq_zero_of_abs_gt : ∀ (m k : ℕ) (z : ℤ),
    (m : ℤ) * (2 * (k : ℤ)) < |z| → diePMF m k z = 0
  | 0, k, z, hz => by
    unfold diePMF
    have hne : z ≠ 0 := by intro h; subst h; simp at hz
    simp [hne]
  | m + 1, k, z, hz => by
    unfold diePMF
    have hsum : ∀ j : Fin (2 * k), diePMF m k (z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ))) = 0 := by
      intro j
      apply diePMF_eq_zero_of_abs_gt m k
      have hj : (j : ℤ) < 2 * (k : ℤ) := by exact_mod_cast j.isLt
      have hj0 : 0 ≤ (j : ℤ) := Nat.cast_nonneg _
      have hstep : |2 * (j : ℤ) + 1 - 2 * (k : ℤ)| ≤ 2 * (k : ℤ) := by
        rw [abs_le]; constructor <;> omega
      have htri : |z| - |2 * (j : ℤ) + 1 - 2 * (k : ℤ)| ≤ |z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ))| := by
        have := abs_sub_abs_le_abs_sub z (2 * (j : ℤ) + 1 - 2 * (k : ℤ))
        linarith
      push_cast at hz
      linarith
    simp [hsum]

private lemma coinPMF_support_Icc (n : ℕ) (z : ℤ) (hz : z ∉ Finset.Icc (-(n : ℤ)) n) :
    coinPMF n z = 0 := by
  apply coinPMF_eq_zero_of_abs_gt
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hz
  rcases hz with h | h <;> rw [lt_abs]
  · right; omega
  · left; omega

private lemma diePMF_support_Icc (m k : ℕ) (z : ℤ)
    (hz : z ∉ Finset.Icc (-((m : ℤ) * (2 * (k : ℤ)))) ((m : ℤ) * (2 * (k : ℤ)))) :
    diePMF m k z = 0 := by
  apply diePMF_eq_zero_of_abs_gt
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hz
  rcases hz with h | h <;> rw [lt_abs]
  · right; omega
  · left; omega

private lemma summable_mul_coinPMF (n : ℕ) (g : ℤ → ℝ) :
    Summable (fun z => g z * coinPMF n z) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(n : ℤ)) n)
  intro z hz
  rw [coinPMF_support_Icc n z hz, mul_zero]

private lemma summable_coinPMF (n : ℕ) : Summable (coinPMF n) := by
  simpa using summable_mul_coinPMF n (fun _ => 1)

private lemma summable_mul_diePMF (m k : ℕ) (g : ℤ → ℝ) :
    Summable (fun z => g z * diePMF m k z) := by
  apply summable_of_ne_finset_zero
    (s := Finset.Icc (-((m : ℤ) * (2 * (k : ℤ)))) ((m : ℤ) * (2 * (k : ℤ))))
  intro z hz
  rw [diePMF_support_Icc m k z hz, mul_zero]

private lemma summable_diePMF (m k : ℕ) : Summable (diePMF m k) := by
  simpa using summable_mul_diePMF m k (fun _ => 1)

private lemma coinPMF_parity : ∀ (n : ℕ) (z : ℤ), z % 2 ≠ (n : ℤ) % 2 → coinPMF n z = 0
  | 0, z, hz => by
    unfold coinPMF
    have hne : z ≠ 0 := by intro h; subst h; simp at hz
    simp [hne]
  | n + 1, z, hz => by
    unfold coinPMF
    have h1 : (z - 1) % 2 ≠ (n : ℤ) % 2 := by omega
    have h2 : (z + 1) % 2 ≠ (n : ℤ) % 2 := by omega
    rw [coinPMF_parity n (z - 1) h1, coinPMF_parity n (z + 1) h2]
    ring

private lemma diePMF_parity : ∀ (m k : ℕ) (z : ℤ), z % 2 ≠ (m : ℤ) % 2 → diePMF m k z = 0
  | 0, _, z, hz => by
    unfold diePMF
    have hne : z ≠ 0 := by intro h; subst h; simp at hz
    simp [hne]
  | m + 1, k, z, hz => by
    unfold diePMF
    have hsum : ∀ j : Fin (2 * k), diePMF m k (z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ))) = 0 := by
      intro j
      apply diePMF_parity m k
      omega
    simp [hsum]

private lemma coinPMF_neg : ∀ n z, coinPMF n (-z) = coinPMF n z
  | 0, z => by unfold coinPMF; simp
  | n + 1, z => by
    unfold coinPMF
    have h1 : -z - 1 = -(z + 1) := by ring
    have h2 : -z + 1 = -(z - 1) := by ring
    rw [h1, h2, coinPMF_neg n (z + 1), coinPMF_neg n (z - 1)]
    ring

private lemma diePMF_neg : ∀ m k z, diePMF m k (-z) = diePMF m k z
  | 0, _, z => by unfold diePMF; simp
  | m + 1, k, z => by
    unfold diePMF
    congr 1
    refine Fintype.sum_equiv Fin.revPerm _ _ ?_
    intro j
    have hrev : ((Fin.revPerm j : Fin (2 * k)) : ℤ) = 2 * (k : ℤ) - 1 - (j : ℤ) := by
      have h1 : (Fin.revPerm j : ℕ) = 2 * k - 1 - (j : ℕ) := by
        simp [Fin.revPerm, Fin.val_rev]
        omega
      have hlt : (j : ℕ) < 2 * k := j.isLt
      omega
    have harg : -z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ)) =
        -(z - (2 * ((Fin.revPerm j : Fin (2 * k)) : ℤ) + 1 - 2 * (k : ℤ))) := by
      rw [hrev]; ring
    rw [harg, diePMF_neg m k]

private lemma tsum_coinPMF : ∀ n, ∑' z : ℤ, coinPMF n z = 1
  | 0 => by
    unfold coinPMF
    exact tsum_ite_eq 0 1
  | n + 1 => by
    unfold coinPMF
    have hs1 := summable_sub_right (summable_coinPMF n) 1
    have hs2 := summable_add_right (summable_coinPMF n) 1
    have heq : (fun z : ℤ => (coinPMF n (z - 1) + coinPMF n (z + 1)) / 2) =
        (fun z : ℤ => (1 / 2 : ℝ) * (coinPMF n (z - 1) + coinPMF n (z + 1))) := by
      ext z; ring
    rw [heq, tsum_mul_left, hs1.tsum_add hs2,
      tsum_sub_right (coinPMF n) 1, tsum_add_right (coinPMF n) 1, tsum_coinPMF n]
    ring

private lemma tsum_diePMF : ∀ m k, 1 ≤ k → ∑' z : ℤ, diePMF m k z = 1
  | 0, _, _ => by
    unfold diePMF
    exact tsum_ite_eq 0 1
  | m + 1, k, hk => by
    unfold diePMF
    rw [tsum_mul_left]
    have hsumm : ∀ j : Fin (2 * k),
        Summable (fun z : ℤ => diePMF m k (z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ)))) := fun j =>
      summable_sub_right (summable_diePMF m k) (2 * (j : ℤ) + 1 - 2 * (k : ℤ))
    rw [Summable.tsum_finsetSum (fun j _ => hsumm j)]
    have hterm : ∀ j : Fin (2 * k),
        ∑' z : ℤ, diePMF m k (z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ))) = 1 := by
      intro j
      rw [tsum_sub_right (diePMF m k), tsum_diePMF m k hk]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hk0]

private lemma tsum_z_mul_diePMF (m k : ℕ) : ∑' z : ℤ, (z : ℝ) * diePMF m k z = 0 := by
  have h1 : ∑' z : ℤ, (z : ℝ) * diePMF m k z = ∑' z : ℤ, ((-z : ℤ) : ℝ) * diePMF m k (-z) :=
    (tsum_neg_int (fun z => (z : ℝ) * diePMF m k z)).symm
  have h2 : (fun z : ℤ => ((-z : ℤ) : ℝ) * diePMF m k (-z)) =
      (fun z : ℤ => -((z : ℝ) * diePMF m k z)) := by
    ext z; rw [diePMF_neg]; push_cast; ring
  rw [h2, tsum_neg] at h1
  linarith

private lemma diePMF_one_eq_coinPMF : ∀ m z, diePMF m 1 z = coinPMF m z
  | 0, z => rfl
  | m + 1, z => by
    unfold diePMF coinPMF
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    have h0 : z - (2 * (0 : ℤ) + 1 - 2 * (1 : ℤ)) = z + 1 := by ring
    have h1 : z - (2 * (1 : ℤ) + 1 - 2 * (1 : ℤ)) = z - 1 := by ring
    rw [h0, h1, diePMF_one_eq_coinPMF m (z + 1), diePMF_one_eq_coinPMF m (z - 1)]
    ring

/-! Section 2: Part 1 (Parity obstruction) and universal tvDist ≤ 1 -/

private lemma part1_parity (n m k : ℕ) (hk : 1 ≤ k) (hpar : n % 2 ≠ m % 2) :
    tvDist (coinPMF n) (diePMF m k) = 1 := by
  unfold tvDist
  have hpoint : ∀ z : ℤ, |coinPMF n z - diePMF m k z| = coinPMF n z + diePMF m k z := by
    intro z
    by_cases hzn : z % 2 = (n : ℤ) % 2
    · have hzm : z % 2 ≠ (m : ℤ) % 2 := by omega
      rw [diePMF_parity m k z hzm, sub_zero, add_zero, abs_of_nonneg (coinPMF_nonneg n z)]
    · rw [coinPMF_parity n z hzn, zero_sub, zero_add, abs_neg,
        abs_of_nonneg (diePMF_nonneg m k z)]
  simp_rw [hpoint]
  rw [(summable_coinPMF n).tsum_add (summable_diePMF m k), tsum_coinPMF n, tsum_diePMF m k hk]
  ring

private lemma tvDist_le_one (n m k : ℕ) (hk : 1 ≤ k) :
    tvDist (coinPMF n) (diePMF m k) ≤ 1 := by
  unfold tvDist
  have hs_abs : Summable (fun z : ℤ => |coinPMF n z - diePMF m k z|) := by
    let B : ℤ := max (n : ℤ) ((m : ℤ) * (2 * (k : ℤ)))
    apply summable_of_ne_finset_zero (s := Finset.Icc (-B) B)
    intro z hz
    have hzn : z ∉ Finset.Icc (-(n : ℤ)) n := by
      intro h; apply hz; rw [Finset.mem_Icc] at h ⊢
      constructor <;> linarith [le_max_left (n : ℤ) ((m : ℤ) * (2 * (k : ℤ)))]
    have hzm : z ∉ Finset.Icc (-((m : ℤ) * (2 * (k : ℤ)))) ((m : ℤ) * (2 * (k : ℤ))) := by
      intro h; apply hz; rw [Finset.mem_Icc] at h ⊢
      constructor <;> linarith [le_max_right (n : ℤ) ((m : ℤ) * (2 * (k : ℤ)))]
    rw [coinPMF_support_Icc n z hzn, diePMF_support_Icc m k z hzm]
    simp
  have hle : ∑' z : ℤ, |coinPMF n z - diePMF m k z| ≤
      ∑' z : ℤ, (coinPMF n z + diePMF m k z) := by
    refine Summable.tsum_le_tsum (fun z => ?_) hs_abs
      ((summable_coinPMF n).add (summable_diePMF m k))
    calc |coinPMF n z - diePMF m k z|
        ≤ |coinPMF n z| + |diePMF m k z| := abs_sub _ _
      _ = coinPMF n z + diePMF m k z := by
          rw [abs_of_nonneg (coinPMF_nonneg n z), abs_of_nonneg (diePMF_nonneg m k z)]
  rw [(summable_coinPMF n).tsum_add (summable_diePMF m k), tsum_coinPMF n, tsum_diePMF m k hk] at hle
  linarith

/-! Section 3: Helper sum over Fin (2k) and Parts 2 & 3 (Exact variances) -/

private lemma sum_fin_two_mul_succ (k : ℕ) (g : ℤ → ℝ) :
    ∑ j : Fin (2 * (k + 1)), g (2 * (j : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ)) =
      g (-(2 * (k : ℤ) + 1)) +
        (∑ i : Fin (2 * k), g (2 * (i : ℤ) + 1 - 2 * (k : ℤ))) +
        g (2 * (k : ℤ) + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => g (2 * (j : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ)))]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => g (2 * (i : ℤ) + 1 - 2 * (k : ℤ)))]
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h2, Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : 2 * ((2 * k + 1 : ℕ) : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by
    push_cast; ring
  have hfirst : 2 * ((0 : ℕ) : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ) = -(2 * (k : ℤ) + 1) := by
    push_cast; ring
  have hmid : ∀ i : ℕ, 2 * ((i + 1 : ℕ) : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ) =
      2 * (i : ℤ) + 1 - 2 * (k : ℤ) := by
    intro i; push_cast; ring
  simp_rw [hlast, hfirst, hmid]
  ring

private lemma sum_die_sq : ∀ k : ℕ,
    ∑ j : Fin (2 * k), ((2 * (j : ℤ) + 1 - 2 * (k : ℤ) : ℤ) : ℝ) ^ 2 =
      2 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3
  | 0 => by simp
  | k + 1 => by
    rw [sum_fin_two_mul_succ k (fun x : ℤ => (x : ℝ) ^ 2), sum_die_sq k]
    push_cast
    ring

private lemma part2_coin_var : ∀ n : ℕ, ∑' z : ℤ, (z : ℝ) ^ 2 * coinPMF n z = (n : ℝ)
  | 0 => by
    unfold coinPMF
    have : (fun z : ℤ => (z : ℝ) ^ 2 * (if z = 0 then (1 : ℝ) else 0)) = fun _ => 0 := by
      ext z; split_ifs with h <;> simp [h]
    rw [this, tsum_zero]; simp
  | n + 1 => by
    unfold coinPMF
    have hs1 : Summable (fun z : ℤ => (z : ℝ) ^ 2 * coinPMF n (z - 1)) := by
      have h := summable_sub_right (summable_mul_coinPMF n (fun w => ((w + 1 : ℤ) : ℝ) ^ 2)) 1
      simpa only [sub_add_cancel] using h
    have hs2 : Summable (fun z : ℤ => (z : ℝ) ^ 2 * coinPMF n (z + 1)) := by
      have h := summable_add_right (summable_mul_coinPMF n (fun w => ((w - 1 : ℤ) : ℝ) ^ 2)) 1
      simpa only [add_sub_cancel_right] using h
    have heq : (fun z : ℤ => (z : ℝ) ^ 2 * ((coinPMF n (z - 1) + coinPMF n (z + 1)) / 2)) =
        fun z : ℤ => (1 / 2 : ℝ) * ((z : ℝ) ^ 2 * coinPMF n (z - 1) + (z : ℝ) ^ 2 * coinPMF n (z + 1)) := by
      ext z; ring
    rw [heq, tsum_mul_left, hs1.tsum_add hs2]
    have hshift1 : ∑' z : ℤ, (z : ℝ) ^ 2 * coinPMF n (z - 1) =
        ∑' w : ℤ, ((w : ℝ) + 1) ^ 2 * coinPMF n w := by
      rw [← tsum_add_right (fun z : ℤ => (z : ℝ) ^ 2 * coinPMF n (z - 1)) 1]
      congr 1; ext w; simp
    have hshift2 : ∑' z : ℤ, (z : ℝ) ^ 2 * coinPMF n (z + 1) =
        ∑' w : ℤ, ((w : ℝ) - 1) ^ 2 * coinPMF n w := by
      rw [← tsum_sub_right (fun z : ℤ => (z : ℝ) ^ 2 * coinPMF n (z + 1)) 1]
      congr 1; ext w; simp
    rw [hshift1, hshift2]
    have ha := summable_mul_coinPMF n (fun w => ((w : ℝ) + 1) ^ 2)
    have hb := summable_mul_coinPMF n (fun w => ((w : ℝ) - 1) ^ 2)
    rw [← ha.tsum_add hb]
    have hcomb : (fun w : ℤ => ((w : ℝ) + 1) ^ 2 * coinPMF n w + ((w : ℝ) - 1) ^ 2 * coinPMF n w) =
        fun w : ℤ => (2 : ℝ) * ((w : ℝ) ^ 2 * coinPMF n w + coinPMF n w) := by
      ext w; ring
    rw [hcomb, tsum_mul_left,
      (summable_mul_coinPMF n (fun w => (w : ℝ) ^ 2)).tsum_add (summable_coinPMF n),
      part2_coin_var n, tsum_coinPMF n]
    push_cast
    ring

private lemma part3_die_var : ∀ m k : ℕ, 1 ≤ k →
    ∑' z : ℤ, (z : ℝ) ^ 2 * diePMF m k z = (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3
  | 0, _, _ => by
    unfold diePMF
    have : (fun z : ℤ => (z : ℝ) ^ 2 * (if z = 0 then (1 : ℝ) else 0)) = fun _ => 0 := by
      ext z; split_ifs with h <;> simp [h]
    rw [this, tsum_zero]; simp
  | m + 1, k, hk => by
    unfold diePMF
    have heq : (fun z : ℤ => (z : ℝ) ^ 2 * ((1 / (2 * (k : ℝ))) *
        ∑ j : Fin (2 * k), diePMF m k (z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ))))) =
        fun z : ℤ => (1 / (2 * (k : ℝ))) *
          ∑ j : Fin (2 * k), (z : ℝ) ^ 2 * diePMF m k (z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ))) := by
      ext z; rw [mul_left_comm, Finset.mul_sum]
    rw [heq, tsum_mul_left]
    have hsumm : ∀ j : Fin (2 * k),
        Summable (fun z : ℤ => (z : ℝ) ^ 2 * diePMF m k (z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ)))) := by
      intro j
      set a : ℤ := 2 * (j : ℤ) + 1 - 2 * (k : ℤ)
      have h := summable_sub_right (summable_mul_diePMF m k (fun w => ((w + a : ℤ) : ℝ) ^ 2)) a
      simpa only [sub_add_cancel] using h
    rw [Summable.tsum_finsetSum (fun j _ => hsumm j)]
    have hterm : ∀ j : Fin (2 * k),
        ∑' z : ℤ, (z : ℝ) ^ 2 * diePMF m k (z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ))) =
          (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3 +
            ((2 * (j : ℤ) + 1 - 2 * (k : ℤ) : ℤ) : ℝ) ^ 2 := by
      intro j
      set a : ℤ := 2 * (j : ℤ) + 1 - 2 * (k : ℤ)
      rw [← tsum_add_right (fun z : ℤ => (z : ℝ) ^ 2 * diePMF m k (z - a)) a]
      have hrew : (fun w : ℤ => ((w + a : ℤ) : ℝ) ^ 2 * diePMF m k (w + a - a)) =
          fun w : ℤ => ((w : ℝ) ^ 2 * diePMF m k w + (2 * (a : ℝ)) * ((w : ℝ) * diePMF m k w)) +
            ((a : ℝ) ^ 2 * diePMF m k w) := by
        ext w; rw [add_sub_cancel_right]; push_cast; ring
      rw [hrew]
      have hsA := summable_mul_diePMF m k (fun w => (w : ℝ) ^ 2)
      have hsB := (summable_mul_diePMF m k (fun w => (w : ℝ))).mul_left (2 * (a : ℝ))
      have hsC := (summable_diePMF m k).mul_left ((a : ℝ) ^ 2)
      rw [(hsA.add hsB).tsum_add hsC, hsA.tsum_add hsB, tsum_mul_left, tsum_mul_left,
        part3_die_var m k hk, tsum_z_mul_diePMF m k, tsum_diePMF m k hk]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_die_sq k]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hk0]

/-! Section 4: Characteristic functions and exact real Parseval on [0, pi/2] -/

private noncomputable def psi (k : ℕ) (t : ℝ) : ℝ :=
  (1 / (2 * (k : ℝ))) *
    ∑ j : Fin (2 * k), Real.cos ((2 * (j : ℝ) + 1 - 2 * (k : ℝ)) * t)

private noncomputable def psi' (k : ℕ) (t : ℝ) : ℝ :=
  -(1 / (2 * (k : ℝ))) *
    ∑ j : Fin (2 * k), (2 * (j : ℝ) + 1 - 2 * (k : ℝ)) *
      Real.sin ((2 * (j : ℝ) + 1 - 2 * (k : ℝ)) * t)

private lemma hasDerivAt_psi (k : ℕ) (t : ℝ) : HasDerivAt (psi k) (psi' k t) t := by
  unfold psi psi'
  have hsum : HasDerivAt
      (fun x => ∑ j : Fin (2 * k), Real.cos ((2 * (j : ℝ) + 1 - 2 * (k : ℝ)) * x))
      (∑ j : Fin (2 * k),
        -((2 * (j : ℝ) + 1 - 2 * (k : ℝ)) *
          Real.sin ((2 * (j : ℝ) + 1 - 2 * (k : ℝ)) * t))) t := by
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    have hlin : HasDerivAt (fun x => (2 * (j : ℝ) + 1 - 2 * (k : ℝ)) * x)
        (2 * (j : ℝ) + 1 - 2 * (k : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * (j : ℝ) + 1 - 2 * (k : ℝ))
    exact hlin.cos.congr_deriv (by ring)
  exact (hsum.const_mul (1 / (2 * (k : ℝ)))).congr_deriv (by rw [Finset.sum_neg_distrib]; ring)

private lemma continuous_psi (k : ℕ) : Continuous (psi k) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_psi k t).continuousAt)

private lemma continuous_psi' (k : ℕ) : Continuous (psi' k) := by
  unfold psi'
  fun_prop

private lemma psi_zero (k : ℕ) (hk : 1 ≤ k) : psi k 0 = 1 := by
  unfold psi
  simp only [mul_zero, Real.cos_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hk0]

private lemma psi'_zero (k : ℕ) : psi' k 0 = 0 := by
  unfold psi'
  simp

private lemma abs_psi'_le (k : ℕ) (hk : 1 ≤ k) (t : ℝ) : |psi' k t| ≤ 2 * (k : ℝ) := by
  unfold psi'
  have hkpos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hkpos)]
  calc (1 / (2 * (k : ℝ))) * |∑ j : Fin (2 * k),
        (2 * (j : ℝ) + 1 - 2 * (k : ℝ)) * Real.sin ((2 * (j : ℝ) + 1 - 2 * (k : ℝ)) * t)|
      ≤ (1 / (2 * (k : ℝ))) * ∑ j : Fin (2 * k),
          |(2 * (j : ℝ) + 1 - 2 * (k : ℝ)) * Real.sin ((2 * (j : ℝ) + 1 - 2 * (k : ℝ)) * t)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / (2 * (k : ℝ))) * ∑ _j : Fin (2 * k), (2 * (k : ℝ)) := by
        gcongr with j _
        rw [abs_mul]
        have hj : (j : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast j.isLt
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
        have ha : |2 * (j : ℝ) + 1 - 2 * (k : ℝ)| ≤ 2 * (k : ℝ) := by
          rw [abs_le]; constructor <;> linarith
        have hs : |Real.sin ((2 * (j : ℝ) + 1 - 2 * (k : ℝ)) * t)| ≤ 1 := Real.abs_sin_le_one _
        calc |2 * (j : ℝ) + 1 - 2 * (k : ℝ)| * |Real.sin _|
            ≤ (2 * (k : ℝ)) * 1 := mul_le_mul ha hs (abs_nonneg _) (by positivity)
          _ = 2 * (k : ℝ) := mul_one _
    _ = 2 * (k : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp [ne_of_gt hkpos]

private lemma sum_cos_mul_sin : ∀ k : ℕ, ∀ t : ℝ,
    (∑ j : Fin (2 * k), Real.cos ((2 * (j : ℝ) + 1 - 2 * (k : ℝ)) * t)) * Real.sin t =
      Real.sin (2 * (k : ℝ) * t)
  | 0, t => by simp
  | k + 1, t => by
    have hstep := sum_fin_two_mul_succ k (fun x : ℤ => Real.cos ((x : ℝ) * t))
    have hcast : ∀ j : Fin (2 * (k + 1)),
        (((2 * (j : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * t) =
          (2 * (j : ℝ) + 1 - 2 * ((k + 1 : ℕ) : ℝ)) * t := by
      intro j; push_cast; ring
    have hcast' : ∀ i : Fin (2 * k),
        (((2 * (i : ℤ) + 1 - 2 * (k : ℤ) : ℤ) : ℝ) * t) =
          (2 * (i : ℝ) + 1 - 2 * (k : ℝ)) * t := by
      intro i; push_cast; ring
    simp_rw [hcast, hcast'] at hstep
    rw [hstep]
    push_cast
    rw [add_mul, add_mul, sum_cos_mul_sin k t]
    have hneg : Real.cos (-(2 * (k : ℝ) + 1) * t) = Real.cos ((2 * (k : ℝ) + 1) * t) := by
      rw [show -(2 * (k : ℝ) + 1) * t = -((2 * (k : ℝ) + 1) * t) by ring, Real.cos_neg]
    rw [hneg]
    have htrig : Real.sin (2 * ((k : ℝ) + 1) * t) - Real.sin (2 * (k : ℝ) * t) =
        2 * Real.cos ((2 * (k : ℝ) + 1) * t) * Real.sin t := by
      have h1 : 2 * ((k : ℝ) + 1) * t = (2 * (k : ℝ) + 1) * t + t := by ring
      have h2 : 2 * (k : ℝ) * t = (2 * (k : ℝ) + 1) * t - t := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma psi_mul_sin (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    2 * (k : ℝ) * psi k t * Real.sin t = Real.sin (2 * (k : ℝ) * t) := by
  unfold psi
  have h2k : (2 * (k : ℝ)) ≠ 0 := by positivity
  rw [← mul_assoc, mul_one_div_cancel h2k, one_mul]
  exact sum_cos_mul_sin k t

private lemma psi_eq_sin_div (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (hsin : Real.sin t ≠ 0) :
    psi k t = Real.sin (2 * (k : ℝ) * t) / (2 * (k : ℝ) * Real.sin t) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hden : 2 * (k : ℝ) * Real.sin t ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hk0) hsin
  rw [eq_div_iff hden]
  linarith [psi_mul_sin k hk t]

private lemma tsum_coinPMF_cos : ∀ n : ℕ, ∀ t : ℝ,
    ∑' z : ℤ, coinPMF n z * Real.cos ((z : ℝ) * t) = (Real.cos t) ^ n
  | 0, t => by
    unfold coinPMF
    have : (fun z : ℤ => (if z = 0 then (1 : ℝ) else 0) * Real.cos ((z : ℝ) * t)) =
        fun z : ℤ => if z = 0 then (1 : ℝ) else 0 := by
      ext z; split_ifs with h <;> simp [h]
    rw [this, tsum_ite_eq]; simp
  | n + 1, t => by
    unfold coinPMF
    have heq : (fun z : ℤ => (coinPMF n (z - 1) + coinPMF n (z + 1)) / 2 * Real.cos ((z : ℝ) * t)) =
        fun z : ℤ => (1 / 2 : ℝ) * (coinPMF n (z - 1) * Real.cos ((z : ℝ) * t) +
          coinPMF n (z + 1) * Real.cos ((z : ℝ) * t)) := by
      ext z; ring
    have hs1 : Summable (fun z : ℤ => coinPMF n (z - 1) * Real.cos ((z : ℝ) * t)) := by
      have h := summable_sub_right
        (summable_mul_coinPMF n (fun w => Real.cos (((w + 1 : ℤ) : ℝ) * t))) 1
      simpa only [sub_add_cancel, mul_comm] using h
    have hs2 : Summable (fun z : ℤ => coinPMF n (z + 1) * Real.cos ((z : ℝ) * t)) := by
      have h := summable_add_right
        (summable_mul_coinPMF n (fun w => Real.cos (((w - 1 : ℤ) : ℝ) * t))) 1
      simpa only [add_sub_cancel_right, mul_comm] using h
    rw [heq, tsum_mul_left, hs1.tsum_add hs2]
    have hshift1 : ∑' z : ℤ, coinPMF n (z - 1) * Real.cos ((z : ℝ) * t) =
        ∑' w : ℤ, coinPMF n w * Real.cos (((w : ℝ) + 1) * t) := by
      rw [← tsum_add_right (fun z : ℤ => coinPMF n (z - 1) * Real.cos ((z : ℝ) * t)) 1]
      congr 1; ext w; simp
    have hshift2 : ∑' z : ℤ, coinPMF n (z + 1) * Real.cos ((z : ℝ) * t) =
        ∑' w : ℤ, coinPMF n w * Real.cos (((w : ℝ) - 1) * t) := by
      rw [← tsum_sub_right (fun z : ℤ => coinPMF n (z + 1) * Real.cos ((z : ℝ) * t)) 1]
      congr 1; ext w; simp
    rw [hshift1, hshift2]
    have ha : Summable (fun w : ℤ => coinPMF n w * Real.cos (((w : ℝ) + 1) * t)) := by
      simpa [mul_comm] using summable_mul_coinPMF n (fun w => Real.cos (((w : ℝ) + 1) * t))
    have hb : Summable (fun w : ℤ => coinPMF n w * Real.cos (((w : ℝ) - 1) * t)) := by
      simpa [mul_comm] using summable_mul_coinPMF n (fun w => Real.cos (((w : ℝ) - 1) * t))
    rw [← ha.tsum_add hb]
    have htrig : (fun w : ℤ => coinPMF n w * Real.cos (((w : ℝ) + 1) * t) +
        coinPMF n w * Real.cos (((w : ℝ) - 1) * t)) =
        fun w : ℤ => (2 * Real.cos t) * (coinPMF n w * Real.cos ((w : ℝ) * t)) := by
      ext w
      have h1 : ((w : ℝ) + 1) * t = (w : ℝ) * t + t := by ring
      have h2 : ((w : ℝ) - 1) * t = (w : ℝ) * t - t := by ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring
    rw [htrig, tsum_mul_left, tsum_coinPMF_cos n t]
    ring

private lemma tsum_diePMF_sin (m k : ℕ) (t : ℝ) :
    ∑' z : ℤ, diePMF m k z * Real.sin ((z : ℝ) * t) = 0 := by
  have h1 : ∑' z : ℤ, diePMF m k z * Real.sin ((z : ℝ) * t) =
      ∑' z : ℤ, diePMF m k (-z) * Real.sin (((-z : ℤ) : ℝ) * t) :=
    (tsum_neg_int (fun z => diePMF m k z * Real.sin ((z : ℝ) * t))).symm
  have h2 : (fun z : ℤ => diePMF m k (-z) * Real.sin (((-z : ℤ) : ℝ) * t)) =
      fun z : ℤ => -(diePMF m k z * Real.sin ((z : ℝ) * t)) := by
    ext z
    rw [diePMF_neg]
    push_cast
    rw [show -((z : ℝ)) * t = -((z : ℝ) * t) by ring, Real.sin_neg]
    ring
  rw [h2, tsum_neg] at h1
  linarith

private lemma tsum_diePMF_cos : ∀ m k : ℕ, ∀ t : ℝ,
    ∑' z : ℤ, diePMF m k z * Real.cos ((z : ℝ) * t) = (psi k t) ^ m
  | 0, k, t => by
    unfold diePMF
    have : (fun z : ℤ => (if z = 0 then (1 : ℝ) else 0) * Real.cos ((z : ℝ) * t)) =
        fun z : ℤ => if z = 0 then (1 : ℝ) else 0 := by
      ext z; split_ifs with h <;> simp [h]
    rw [this, tsum_ite_eq]; simp
  | m + 1, k, t => by
    unfold diePMF
    have heq : (fun z : ℤ => ((1 / (2 * (k : ℝ))) *
        ∑ j : Fin (2 * k), diePMF m k (z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ)))) *
          Real.cos ((z : ℝ) * t)) =
        fun z : ℤ => (1 / (2 * (k : ℝ))) *
          ∑ j : Fin (2 * k),
            diePMF m k (z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ))) * Real.cos ((z : ℝ) * t) := by
      ext z; rw [mul_assoc, Finset.sum_mul]
    rw [heq, tsum_mul_left]
    have hsumm : ∀ j : Fin (2 * k),
        Summable (fun z : ℤ =>
          diePMF m k (z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ))) * Real.cos ((z : ℝ) * t)) := by
      intro j
      set a : ℤ := 2 * (j : ℤ) + 1 - 2 * (k : ℤ)
      have h := summable_sub_right
        (summable_mul_diePMF m k (fun w => Real.cos (((w + a : ℤ) : ℝ) * t))) a
      simpa only [sub_add_cancel, mul_comm] using h
    rw [Summable.tsum_finsetSum (fun j _ => hsumm j)]
    have hterm : ∀ j : Fin (2 * k),
        ∑' z : ℤ, diePMF m k (z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ))) * Real.cos ((z : ℝ) * t) =
          (psi k t) ^ m * Real.cos ((2 * (j : ℝ) + 1 - 2 * (k : ℝ)) * t) := by
      intro j
      set a : ℤ := 2 * (j : ℤ) + 1 - 2 * (k : ℤ)
      rw [← tsum_add_right (fun z : ℤ => diePMF m k (z - a) * Real.cos ((z : ℝ) * t)) a]
      have hrew : (fun w : ℤ => diePMF m k (w + a - a) * Real.cos (((w + a : ℤ) : ℝ) * t)) =
          fun w : ℤ => Real.cos ((a : ℝ) * t) * (diePMF m k w * Real.cos ((w : ℝ) * t)) +
            (-Real.sin ((a : ℝ) * t)) * (diePMF m k w * Real.sin ((w : ℝ) * t)) := by
        ext w
        rw [add_sub_cancel_right]
        push_cast
        rw [add_mul, Real.cos_add]
        ring
      rw [hrew]
      have hsC : Summable (fun w : ℤ => Real.cos ((a : ℝ) * t) *
          (diePMF m k w * Real.cos ((w : ℝ) * t))) := by
        refine Summable.mul_left _ ?_
        simpa [mul_comm] using summable_mul_diePMF m k (fun w => Real.cos ((w : ℝ) * t))
      have hsS : Summable (fun w : ℤ => (-Real.sin ((a : ℝ) * t)) *
          (diePMF m k w * Real.sin ((w : ℝ) * t))) := by
        refine Summable.mul_left _ ?_
        simpa [mul_comm] using summable_mul_diePMF m k (fun w => Real.sin ((w : ℝ) * t))
      rw [hsC.tsum_add hsS, tsum_mul_left, tsum_mul_left,
        tsum_diePMF_cos m k t, tsum_diePMF_sin m k t]
      have ha : (a : ℝ) = 2 * (j : ℝ) + 1 - 2 * (k : ℝ) := by
        simp [a]
      rw [ha]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    unfold psi
    ring

private lemma integral_cos_two_mul (r : ℤ) :
    ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * (r : ℝ) * t) =
      if r = 0 then Real.pi / 2 else 0 := by
  split_ifs with hr
  · subst hr; simp
  · have hr0 : (2 * (r : ℝ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hr)
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x => Real.sin (2 * (r : ℝ) * x) / (2 * (r : ℝ)))
          (Real.cos (2 * (r : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x => 2 * (r : ℝ) * x) (2 * (r : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * (r : ℝ))
      have h2 := (h1.sin).div_const (2 * (r : ℝ))
      exact h2.congr_deriv (by field_simp [hr0])
    have hint : IntervalIntegrable (fun x => Real.cos (2 * (r : ℝ) * x))
        MeasureTheory.volume 0 (Real.pi / 2) := by
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hpi : 2 * (r : ℝ) * (Real.pi / 2) = (r : ℝ) * Real.pi := by ring
    rw [hpi, Real.sin_int_mul_pi]
    simp

private lemma integral_cos_mul_cos_same_parity (a b : ℤ) (hpar : a % 2 = b % 2) :
    ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos ((a : ℝ) * t) * Real.cos ((b : ℝ) * t) =
      (Real.pi / 4) * ((if a = b then (1 : ℝ) else 0) + (if a = -b then (1 : ℝ) else 0)) := by
  have h1 : ∃ p : ℤ, a - b = 2 * p := ⟨(a - b) / 2, by omega⟩
  have h2 : ∃ q : ℤ, a + b = 2 * q := ⟨(a + b) / 2, by omega⟩
  rcases h1 with ⟨p, hp⟩
  rcases h2 with ⟨q, hq⟩
  have heq : (fun t : ℝ => Real.cos ((a : ℝ) * t) * Real.cos ((b : ℝ) * t)) =
      fun t : ℝ => (1 / 2 : ℝ) * (Real.cos (2 * (p : ℝ) * t) + Real.cos (2 * (q : ℝ) * t)) := by
    ext t
    have hp' : (a : ℝ) - (b : ℝ) = 2 * (p : ℝ) := by exact_mod_cast hp
    have hq' : (a : ℝ) + (b : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
    rw [show 2 * (p : ℝ) * t = (a : ℝ) * t - (b : ℝ) * t by rw [← hp']; ring]
    rw [show 2 * (q : ℝ) * t = (a : ℝ) * t + (b : ℝ) * t by rw [← hq']; ring]
    rw [Real.cos_sub, Real.cos_add]
    ring
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_two_mul p, integral_cos_two_mul q]
  have hp0 : p = 0 ↔ a = b := by omega
  have hq0 : q = 0 ↔ a = -b := by omega
  simp only [hp0, hq0]
  split_ifs <;> ring

private lemma integral_sin_mul_sin_same_parity (a b : ℤ) (hpar : a % 2 = b % 2) :
    ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin ((a : ℝ) * t) * Real.sin ((b : ℝ) * t) =
      (Real.pi / 4) * ((if a = b then (1 : ℝ) else 0) - (if a = -b then (1 : ℝ) else 0)) := by
  have h1 : ∃ p : ℤ, a - b = 2 * p := ⟨(a - b) / 2, by omega⟩
  have h2 : ∃ q : ℤ, a + b = 2 * q := ⟨(a + b) / 2, by omega⟩
  rcases h1 with ⟨p, hp⟩
  rcases h2 with ⟨q, hq⟩
  have heq : (fun t : ℝ => Real.sin ((a : ℝ) * t) * Real.sin ((b : ℝ) * t)) =
      fun t : ℝ => (1 / 2 : ℝ) * (Real.cos (2 * (p : ℝ) * t) - Real.cos (2 * (q : ℝ) * t)) := by
    ext t
    have hp' : (a : ℝ) - (b : ℝ) = 2 * (p : ℝ) := by exact_mod_cast hp
    have hq' : (a : ℝ) + (b : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
    rw [show 2 * (p : ℝ) * t = (a : ℝ) * t - (b : ℝ) * t by rw [← hp']; ring]
    rw [show 2 * (q : ℝ) * t = (a : ℝ) * t + (b : ℝ) * t by rw [← hq']; ring]
    rw [Real.cos_sub, Real.cos_add]
    ring
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_two_mul p, integral_cos_two_mul q]
  have hp0 : p = 0 ↔ a = b := by omega
  have hq0 : q = 0 ↔ a = -b := by omega
  simp only [hp0, hq0]
  split_ifs <;> ring

private lemma parseval_cos (B : ℤ) (d : ℤ → ℝ) (p : ℤ)
    (heven : ∀ z, d (-z) = d z) (hpar : ∀ z, z % 2 ≠ p % 2 → d z = 0) :
    ∫ t in (0 : ℝ)..(Real.pi / 2), (∑ z ∈ Finset.Icc (-B) B, d z * Real.cos ((z : ℝ) * t)) ^ 2 =
      (Real.pi / 2) * ∑ z ∈ Finset.Icc (-B) B, (d z) ^ 2 := by
  set S := Finset.Icc (-B) B
  have hexp : ∀ t : ℝ, (∑ z ∈ S, d z * Real.cos ((z : ℝ) * t)) ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, (d a * d b) * (Real.cos ((a : ℝ) * t) * Real.cos ((b : ℝ) * t)) := by
    intro t
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun a _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hinner : ∀ a ∈ S,
      ∫ t in (0 : ℝ)..(Real.pi / 2),
        ∑ b ∈ S, (d a * d b) * (Real.cos ((a : ℝ) * t) * Real.cos ((b : ℝ) * t)) =
      (Real.pi / 2) * (d a) ^ 2 := by
    intro a ha
    rw [intervalIntegral.integral_finsetSum (fun b _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hterm : ∀ b ∈ S,
        ∫ t in (0 : ℝ)..(Real.pi / 2),
          (d a * d b) * (Real.cos ((a : ℝ) * t) * Real.cos ((b : ℝ) * t)) =
        (Real.pi / 4) * ((if b = a then (d a) ^ 2 else 0) + (if b = -a then (d a) ^ 2 else 0)) := by
      intro b _
      rw [intervalIntegral.integral_const_mul]
      by_cases hda : d a = 0
      · simp [hda]
      · by_cases hdb : d b = 0
        · have hab : b ≠ a := fun h => hda (h ▸ hdb)
          have hneg : b ≠ -a := fun h => hda (by rw [← heven a, ← h]; exact hdb)
          simp [hdb, hab, hneg]
        · have ha_p : a % 2 = p % 2 := by by_contra h; exact hda (hpar a h)
          have hb_p : b % 2 = p % 2 := by by_contra h; exact hdb (hpar b h)
          rw [integral_cos_mul_cos_same_parity a b (ha_p.trans hb_p.symm)]
          have heq1 : (a = b) ↔ (b = a) := eq_comm
          have heq2 : (a = -b) ↔ (b = -a) := by constructor <;> intro h <;> omega
          simp only [heq1, heq2]
          by_cases h1 : b = a <;> by_cases h2 : b = -a
          · simp only [if_pos h1, if_pos h2]; rw [h1]; ring
          · simp only [if_pos h1, if_neg h2]; rw [h1]; ring
          · simp only [if_neg h1, if_pos h2]; rw [h2, heven]; ring
          · simp only [if_neg h1, if_neg h2]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hneg_mem : -a ∈ S := by
      rw [Finset.mem_Icc] at ha ⊢; constructor <;> linarith
    rw [Finset.sum_ite_eq' S a, Finset.sum_ite_eq' S (-a), if_pos ha, if_pos hneg_mem]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

private lemma parseval_sin (B : ℤ) (d : ℤ → ℝ) (p : ℤ)
    (heven : ∀ z, d (-z) = d z) (hpar : ∀ z, z % 2 ≠ p % 2 → d z = 0) :
    ∫ t in (0 : ℝ)..(Real.pi / 2),
        (-(∑ z ∈ Finset.Icc (-B) B, (z : ℝ) * d z * Real.sin ((z : ℝ) * t))) ^ 2 =
      (Real.pi / 2) * ∑ z ∈ Finset.Icc (-B) B, (z : ℝ) ^ 2 * (d z) ^ 2 := by
  set S := Finset.Icc (-B) B
  have hexp : ∀ t : ℝ, (-(∑ z ∈ S, (z : ℝ) * d z * Real.sin ((z : ℝ) * t))) ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, (((a : ℝ) * d a) * ((b : ℝ) * d b)) *
        (Real.sin ((a : ℝ) * t) * Real.sin ((b : ℝ) * t)) := by
    intro t
    rw [neg_sq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun a _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hinner : ∀ a ∈ S,
      ∫ t in (0 : ℝ)..(Real.pi / 2),
        ∑ b ∈ S, (((a : ℝ) * d a) * ((b : ℝ) * d b)) *
          (Real.sin ((a : ℝ) * t) * Real.sin ((b : ℝ) * t)) =
      (Real.pi / 2) * ((a : ℝ) ^ 2 * (d a) ^ 2) := by
    intro a ha
    rw [intervalIntegral.integral_finsetSum (fun b _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hterm : ∀ b ∈ S,
        ∫ t in (0 : ℝ)..(Real.pi / 2),
          (((a : ℝ) * d a) * ((b : ℝ) * d b)) *
            (Real.sin ((a : ℝ) * t) * Real.sin ((b : ℝ) * t)) =
        (Real.pi / 4) * ((if b = a then (a : ℝ) ^ 2 * (d a) ^ 2 else 0) +
          (if b = -a then (a : ℝ) ^ 2 * (d a) ^ 2 else 0)) := by
      intro b _
      rw [intervalIntegral.integral_const_mul]
      by_cases ha0 : a = 0
      · subst ha0; simp
      · by_cases hda : d a = 0
        · simp [hda]
        · by_cases hdb : d b = 0
          · have hab : b ≠ a := fun h => hda (h ▸ hdb)
            have hneg : b ≠ -a := fun h => hda (by rw [← heven a, ← h]; exact hdb)
            simp [hdb, hab, hneg]
          · have ha_p : a % 2 = p % 2 := by by_contra h; exact hda (hpar a h)
            have hb_p : b % 2 = p % 2 := by by_contra h; exact hdb (hpar b h)
            rw [integral_sin_mul_sin_same_parity a b (ha_p.trans hb_p.symm)]
            have heq1 : (a = b) ↔ (b = a) := eq_comm
            have heq2 : (a = -b) ↔ (b = -a) := by constructor <;> intro h <;> omega
            simp only [heq1, heq2]
            by_cases h1 : b = a <;> by_cases h2 : b = -a
            · omega
            · simp only [if_pos h1, if_neg h2]; rw [h1]; ring
            · simp only [if_neg h1, if_pos h2]; rw [h2, heven]; push_cast; ring
            · simp only [if_neg h1, if_neg h2]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hneg_mem : -a ∈ S := by
      rw [Finset.mem_Icc] at ha ⊢; constructor <;> linarith
    rw [Finset.sum_ite_eq' S a, Finset.sum_ite_eq' S (-a), if_pos ha, if_pos hneg_mem]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-! Section 5: Weight sum and Cauchy-Schwarz bound -/

private lemma sum_inv_sq_tail (M N : ℕ) (hM : 1 ≤ M) :
    ∑ i ∈ Finset.Ico M (M + N), (1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
  have htele : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, (1 / ((M + i : ℕ) : ℝ) - 1 / ((M + i + 1 : ℕ) : ℝ)) =
        1 / (M : ℝ) - 1 / ((M + n : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn]
      push_cast; ring
  have hle : ∑ i ∈ Finset.Ico M (M + N), (1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2) ≤
      ∑ i ∈ Finset.range N, (1 / ((M + i : ℕ) : ℝ) - 1 / ((M + i + 1 : ℕ) : ℝ)) := by
    have hbij : ∑ i ∈ Finset.Ico M (M + N), (1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2) =
        ∑ i ∈ Finset.range N, (1 : ℝ) / (((M + i + 1 : ℕ) : ℝ) ^ 2) := by
      refine Finset.sum_nbij (fun x => x - M) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_Ico] at hx; simp only [Finset.mem_range]; omega
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
        dsimp only at hxy
        omega
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_range] at hy
        exact ⟨M + y, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
      · intro x hx; simp only [Finset.mem_Ico] at hx
        have : M + (x - M) = x := by omega
        rw [this]
    rw [hbij]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hpos1 : (0 : ℝ) < ((M + i : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((M + i + 1 : ℕ) : ℝ) := by positivity
    have hsub : 1 / ((M + i : ℕ) : ℝ) - 1 / ((M + i + 1 : ℕ) : ℝ) =
        1 / (((M + i : ℕ) : ℝ) * ((M + i + 1 : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
      push_cast; ring
    rw [hsub]
    apply one_div_le_one_div_of_le (mul_pos hpos1 hpos2)
    have hle' : ((M + i : ℕ) : ℝ) ≤ ((M + i + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  calc ∑ i ∈ Finset.Ico M (M + N), (1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2)
      ≤ 1 / (M : ℝ) - 1 / ((M + N : ℕ) : ℝ) := by rw [← htele N]; exact hle
    _ ≤ 1 / (M : ℝ) := by
        have : (0 : ℝ) ≤ 1 / ((M + N : ℕ) : ℝ) := by positivity
        linarith

private lemma weight_sum_le (B : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (1 + ((z : ℝ) / R) ^ 2)⁻¹ ≤ 7 * R := by
  have hRpos : 0 < R := by linarith
  let M : ℕ := Nat.floor R
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hR)
  have hMle : (M : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hRlt : R < (M : ℝ) + 1 := Nat.lt_floor_add_one R
  have hRle2M : R ≤ 2 * (M : ℝ) := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    linarith
  have hpos_sum : ∑ k ∈ Finset.Icc 1 B, (1 + ((k : ℝ) / R) ^ 2)⁻¹ ≤ 3 * R := by
    have hsplit : Finset.Icc 1 B ⊆ Finset.Icc 1 M ∪ Finset.Ico (M + 1) (M + 1 + B) := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
      by_cases h : x ≤ M
      · left; exact ⟨hx.1, h⟩
      · right; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ico (M + 1) (M + 1 + B)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1; rw [Finset.mem_Ico] at hx2; omega
    have hnonneg : ∀ x : ℕ, 0 ≤ (1 + ((x : ℝ) / R) ^ 2)⁻¹ := fun x => by positivity
    calc ∑ k ∈ Finset.Icc 1 B, (1 + ((k : ℝ) / R) ^ 2)⁻¹
        ≤ ∑ k ∈ Finset.Icc 1 M ∪ Finset.Ico (M + 1) (M + 1 + B), (1 + ((k : ℝ) / R) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun x _ _ => hnonneg x)
      _ = (∑ k ∈ Finset.Icc 1 M, (1 + ((k : ℝ) / R) ^ 2)⁻¹) +
            ∑ k ∈ Finset.Ico (M + 1) (M + 1 + B), (1 + ((k : ℝ) / R) ^ 2)⁻¹ :=
          Finset.sum_union hdisj
      _ ≤ (M : ℝ) + R ^ 2 / (M : ℝ) := by
          gcongr
          · calc ∑ k ∈ Finset.Icc 1 M, (1 + ((k : ℝ) / R) ^ 2)⁻¹
                ≤ ∑ _k ∈ Finset.Icc 1 M, (1 : ℝ) := by
                  refine Finset.sum_le_sum (fun k _ => ?_)
                  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((k : ℝ) / R)])
              _ = (M : ℝ) := by simp
          · have hbij : ∑ k ∈ Finset.Ico (M + 1) (M + 1 + B), (1 + ((k : ℝ) / R) ^ 2)⁻¹ =
                ∑ i ∈ Finset.Ico M (M + B), (1 + (((i + 1 : ℕ) : ℝ) / R) ^ 2)⁻¹ := by
              refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
              · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
              · intro x hx y hy hxy
                simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
                dsimp only at hxy
                omega
              · intro i hi
                simp only [Finset.mem_coe, Finset.mem_Ico] at hi
                exact ⟨i + 1, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
              · intro k hk; simp only [Finset.mem_Ico] at hk
                have : k - 1 + 1 = k := by omega
                rw [this]
            rw [hbij]
            calc ∑ i ∈ Finset.Ico M (M + B), (1 + (((i + 1 : ℕ) : ℝ) / R) ^ 2)⁻¹
                ≤ ∑ i ∈ Finset.Ico M (M + B), R ^ 2 * (1 / (((i + 1 : ℕ) : ℝ) ^ 2)) := by
                  refine Finset.sum_le_sum (fun i _ => ?_)
                  have hipos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
                  have hdiv : R ^ 2 * (1 / ((i + 1 : ℕ) : ℝ) ^ 2) =
                      ((((i + 1 : ℕ) : ℝ) / R) ^ 2)⁻¹ := by
                    field_simp [ne_of_gt hRpos, ne_of_gt hipos]
                  rw [hdiv]
                  exact inv_anti₀ (by positivity) (by linarith)
              _ = R ^ 2 * ∑ i ∈ Finset.Ico M (M + B), (1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2) := by
                  rw [Finset.mul_sum]
              _ ≤ R ^ 2 * (1 / (M : ℝ)) := by
                  gcongr; exact sum_inv_sq_tail M B hM1
              _ = R ^ 2 / (M : ℝ) := by ring
      _ ≤ R + 2 * R := by
          have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
          have hdiv : R ^ 2 / (M : ℝ) ≤ 2 * R := by
            rw [div_le_iff₀ hMpos]; nlinarith
          linarith
      _ = 3 * R := by ring
  have hsymm : ∀ n : ℕ,
      ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (1 + ((z : ℝ) / R) ^ 2)⁻¹ =
        1 + 2 * ∑ k ∈ Finset.Icc 1 n, (1 + ((k : ℝ) / R) ^ 2)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hins1 : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
          insert ((n + 1 : ℕ) : ℤ)
            (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : ((n + 1 : ℕ) : ℤ) ∉
          insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : -((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      have hpos_ins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hpos_not : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]; omega
      rw [hins1, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih,
        hpos_ins, Finset.sum_insert hpos_not]
      have hneg_val : (1 + (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) / R) ^ 2)⁻¹ =
          (1 + (((n + 1 : ℕ) : ℝ) / R) ^ 2)⁻¹ := by
        push_cast; rw [neg_div, neg_sq]
      rw [hneg_val]
      push_cast
      ring
  rw [hsymm B]
  linarith

private lemma cauchy_schwarz_tv (B : ℕ) (d : ℤ → ℝ) (R : ℝ) (hR : 1 ≤ R) :
    ((1 / 2 : ℝ) * ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), |d z|) ^ 2 ≤
      (7 * R / 4) *
        ((∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (d z) ^ 2) +
          (1 / R ^ 2) * ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (z : ℝ) ^ 2 * (d z) ^ 2) := by
  let S := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hRpos : 0 < R := by linarith
  have hrew : ∑ z ∈ S, |d z| =
      ∑ z ∈ S, (Real.sqrt (1 + ((z : ℝ) / R) ^ 2))⁻¹ *
        (Real.sqrt (1 + ((z : ℝ) / R) ^ 2) * |d z|) := by
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hpos : 0 < Real.sqrt (1 + ((z : ℝ) / R) ^ 2) :=
      Real.sqrt_pos.mpr (by linarith [sq_nonneg ((z : ℝ) / R)])
    field_simp [ne_of_gt hpos]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun z => (Real.sqrt (1 + ((z : ℝ) / R) ^ 2))⁻¹)
    (fun z => Real.sqrt (1 + ((z : ℝ) / R) ^ 2) * |d z|)
  rw [← hrew] at hcs
  have hsq1 : ∀ z ∈ S, ((Real.sqrt (1 + ((z : ℝ) / R) ^ 2))⁻¹) ^ 2 =
      (1 + ((z : ℝ) / R) ^ 2)⁻¹ := by
    intro z _
    rw [inv_pow, Real.sq_sqrt (by linarith [sq_nonneg ((z : ℝ) / R)])]
  have hsq2 : ∀ z ∈ S, (Real.sqrt (1 + ((z : ℝ) / R) ^ 2) * |d z|) ^ 2 =
      (d z) ^ 2 + (1 / R ^ 2) * ((z : ℝ) ^ 2 * (d z) ^ 2) := by
    intro z _
    rw [mul_pow, Real.sq_sqrt (by linarith [sq_nonneg ((z : ℝ) / R)]), sq_abs]
    field_simp [ne_of_gt hRpos]
  rw [Finset.sum_congr rfl hsq1, Finset.sum_congr rfl hsq2, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hcs
  have hw := weight_sum_le B R hR
  have hnonneg2 : 0 ≤ (∑ z ∈ S, (d z) ^ 2) + (1 / R ^ 2) * ∑ z ∈ S, (z : ℝ) ^ 2 * (d z) ^ 2 := by
    positivity
  have hbound : (∑ z ∈ S, |d z|) ^ 2 ≤
      (7 * R) * ((∑ z ∈ S, (d z) ^ 2) + (1 / R ^ 2) * ∑ z ∈ S, (z : ℝ) ^ 2 * (d z) ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_right hw hnonneg2)
  nlinarith

/-! Section 6: Elementary real calculus and Taylor inequalities -/

private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  have hmono : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x hx).deriv]
      exact hpos x hx
  exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

private lemma ge_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) : f b ≤ f a := by
  have h := le_of_hasDerivAt_nonneg hab hc.neg (fun x hx => (hd x hx).neg)
    (fun x hx => neg_nonneg.mpr (hneg x hx))
  simp only [Pi.neg_apply] at h
  linarith

private lemma sin_le_self_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have := ge_of_hasDerivAt_nonpos (f := fun t => Real.sin t - t) (f' := fun t => Real.cos t - 1)
    hx (by fun_prop) (fun t _ => (Real.hasDerivAt_sin t).sub (hasDerivAt_id t))
    (fun t _ => by linarith [Real.cos_le_one t])
  simpa using this

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have := le_of_hasDerivAt_nonneg (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t) hx (by fun_prop)
    (fun t _ => by
      have h1 := Real.hasDerivAt_cos t
      have h2 : HasDerivAt (fun s => 1 - s ^ 2 / 2) (-t) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
          (by norm_num)
      exact (h1.sub h2).congr_deriv (by ring))
    (fun t ht => by linarith [sin_le_self_nonneg (le_of_lt ht.1)])
  simpa using this

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have := le_of_hasDerivAt_nonneg (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2)) hx (by fun_prop)
    (fun t _ => by
      have h1 := Real.hasDerivAt_sin t
      have h2 : HasDerivAt (fun s => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t :=
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv
          (by norm_num; ring)
      exact h1.sub h2)
    (fun t ht => by linarith [one_sub_sq_div_two_le_cos (le_of_lt ht.1)])
  simpa using this

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := le_of_hasDerivAt_nonneg (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6)) hx (by fun_prop)
    (fun t _ => by
      have h1 : HasDerivAt (fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv (by norm_num; ring)
      exact (h1.sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
    (fun t ht => by linarith [sub_cube_div_six_le_sin (le_of_lt ht.1)])
  simpa using this

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := le_of_hasDerivAt_nonneg (f := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) hx (by fun_prop)
    (fun t _ => by
      have h1 : HasDerivAt (fun s => s - s ^ 3 / 6 + s ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t :=
        (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by norm_num; ring)
      exact h1.sub (Real.hasDerivAt_sin t))
    (fun t ht => by linarith [cos_le_taylor4 (le_of_lt ht.1)])
  simpa using this

private lemma mul_cos_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    x * Real.cos x ≤ Real.sin x := by
  by_cases hhalf : x ≤ Real.pi / 2
  · have := le_of_hasDerivAt_nonneg (f := fun t => Real.sin t - t * Real.cos t)
      (f' := fun t => t * Real.sin t) hx0 (by fun_prop)
      (fun t _ => ((Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv (by dsimp; ring))
      (fun t ht => mul_nonneg (le_of_lt ht.1)
        (Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt ht.1) (by linarith [ht.2, Real.pi_pos])))
    simpa using this
  · have hcos : Real.cos x ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge hhalf) (by linarith [Real.pi_pos])
    have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi
    nlinarith

private lemma cos_le_exp_neg_sq_div_two {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi / 2) :
    Real.cos t ≤ Real.exp (-(t ^ 2 / 2)) := by
  have h := ge_of_hasDerivAt_nonpos (f := fun x => Real.cos x * Real.exp (x ^ 2 / 2))
    (f' := fun x => (x * Real.cos x - Real.sin x) * Real.exp (x ^ 2 / 2))
    ht0 (by fun_prop)
    (fun x _ => by
      have h1 := Real.hasDerivAt_cos x
      have hp : HasDerivAt (fun s => s ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun s => Real.exp (s ^ 2 / 2)) (x * Real.exp (x ^ 2 / 2)) x :=
        hp.exp.congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring))
    (fun x hx => mul_nonpos_of_nonpos_of_nonneg
      (by linarith [mul_cos_le_sin (le_of_lt hx.1) (by linarith [hx.2, Real.pi_pos])])
      (le_of_lt (Real.exp_pos _)))
  simp only [Real.cos_zero, sq, zero_mul, zero_div, Real.exp_zero, mul_one] at h
  rw [Real.exp_neg]
  have hepos : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
  have h' : Real.cos t * Real.exp (t ^ 2 / 2) ≤ 1 := by simpa [sq] using h
  calc Real.cos t = (Real.cos t * Real.exp (t ^ 2 / 2)) * (Real.exp (t ^ 2 / 2))⁻¹ := by
        field_simp [ne_of_gt hepos]
    _ ≤ 1 * (Real.exp (t ^ 2 / 2))⁻¹ := by gcongr
    _ = (Real.exp (t ^ 2 / 2))⁻¹ := one_mul _

private lemma abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ |a - b| * Real.exp M := by
  have hone : ∀ u v : ℝ, u ≤ v → v ≤ M → Real.exp v - Real.exp u ≤ (v - u) * Real.exp M := by
    intro u v huv hvM
    have h := le_of_hasDerivAt_nonneg (f := fun x => x * Real.exp M - Real.exp x)
      (f' := fun x => Real.exp M - Real.exp x) huv (by fun_prop)
      (fun x _ => by
        have h1 : HasDerivAt (fun s => s * Real.exp M) (Real.exp M) x := by
          simpa using (hasDerivAt_id x).mul_const (Real.exp M)
        exact h1.sub (Real.hasDerivAt_exp x))
      (fun x hx => by
        have : Real.exp x ≤ Real.exp M := Real.exp_le_exp.mpr (by linarith [hx.2])
        linarith)
    linarith
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hone a b hab hb
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hone b a hba ha

private lemma pow_div_factorial_le_exp : ∀ p : ℕ, ∀ x : ℝ, 0 ≤ x →
    x ^ p / (p.factorial : ℝ) ≤ Real.exp x
  | 0, x, hx => by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact Real.one_le_exp hx
  | p + 1, x, hx => by
    have h := le_of_hasDerivAt_nonneg
      (f := fun t => Real.exp t - t ^ (p + 1) / ((p + 1).factorial : ℝ))
      (f' := fun t => Real.exp t - t ^ p / (p.factorial : ℝ)) hx (by fun_prop)
      (fun t _ => by
        have h1 := Real.hasDerivAt_exp t
        have h2 : HasDerivAt (fun s => s ^ (p + 1) / ((p + 1).factorial : ℝ))
            (t ^ p / (p.factorial : ℝ)) t :=
          ((hasDerivAt_pow (p + 1) t).div_const ((p + 1).factorial : ℝ)).congr_deriv (by
            rw [Nat.factorial_succ, Nat.add_sub_cancel]
            push_cast
            have hp0 : (p + 1 : ℝ) ≠ 0 := by positivity
            have hf0 : (p.factorial : ℝ) ≠ 0 := by positivity
            field_simp [hp0, hf0])
        exact h1.sub h2)
      (fun t ht => by linarith [pow_div_factorial_le_exp p t (le_of_lt ht.1)])
    simp only [Real.exp_zero, zero_pow (Nat.succ_ne_zero p), zero_div, sub_zero] at h
    linarith

private lemma pow_mul_exp_neg_le (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ p * Real.exp (-x) ≤ (p.factorial : ℝ) := by
  have h := pow_div_factorial_le_exp p x hx
  have hfac : (0 : ℝ) < (p.factorial : ℝ) := by positivity
  have hexp : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg]
  have h1 : x ^ p ≤ Real.exp x * (p.factorial : ℝ) := (div_le_iff₀ hfac).mp h
  calc x ^ p * (Real.exp x)⁻¹
      ≤ (Real.exp x * (p.factorial : ℝ)) * (Real.exp x)⁻¹ := by gcongr
    _ = (p.factorial : ℝ) := by field_simp [ne_of_gt hexp]

private lemma tan_bounds_quarter {t : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 1 / 4) :
    t ≤ Real.tan t ∧ Real.tan t ≤ t + t ^ 3 := by
  have hcos_pos : 0 < Real.cos t := by
    have := one_sub_sq_div_two_le_cos ht0
    nlinarith
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos, div_le_iff₀ hcos_pos]
  constructor
  · exact mul_cos_le_sin ht0 (by linarith [Real.two_le_pi])
  · have hsin := sin_le_taylor5 ht0
    have hcos := one_sub_sq_div_two_le_cos ht0
    have hmul : (t + t ^ 3) * (1 - t ^ 2 / 2) ≤ (t + t ^ 3) * Real.cos t :=
      mul_le_mul_of_nonneg_left hcos (by positivity)
    have hpoly : t - t ^ 3 / 6 + t ^ 5 / 120 ≤ (t + t ^ 3) * (1 - t ^ 2 / 2) := by
      have hsq : t ^ 2 ≤ 1 / 16 := by nlinarith
      have ht3 : 0 ≤ t ^ 3 := by positivity
      nlinarith
    linarith

private lemma log_cos_bounds_quarter {t : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 1 / 4) :
    -(t ^ 2 / 2) - t ^ 4 / 4 ≤ Real.log (Real.cos t) ∧ Real.log (Real.cos t) ≤ -(t ^ 2 / 2) := by
  have hcos_pos : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 < Real.cos s := by
    intro s hs
    have := one_sub_sq_div_two_le_cos hs.1
    nlinarith [hs.1, hs.2, ht4]
  constructor
  · have h := le_of_hasDerivAt_nonneg
      (f := fun s => Real.log (Real.cos s) + s ^ 2 / 2 + s ^ 4 / 4)
      (f' := fun s => -Real.tan s + s + s ^ 3) ht0
      (by
        apply ContinuousOn.add
        · apply ContinuousOn.add
          · exact ContinuousOn.log (Real.continuous_cos.continuousOn)
              (fun s hs => ne_of_gt (hcos_pos s hs))
          · fun_prop
        · fun_prop)
      (fun s hs => by
        have hcpos := hcos_pos s (Set.Ioo_subset_Icc_self hs)
        have hlog : HasDerivAt (fun x => Real.log (Real.cos x)) (-Real.tan s) s :=
          ((Real.hasDerivAt_cos s).log (ne_of_gt hcpos)).congr_deriv
            (by rw [Real.tan_eq_sin_div_cos]; ring)
        have hsq : HasDerivAt (fun x => x ^ 2 / 2) s s :=
          ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by norm_num)
        have h4 : HasDerivAt (fun x => x ^ 4 / 4) (s ^ 3) s :=
          ((hasDerivAt_pow 4 s).div_const 4).congr_deriv (by norm_num)
        exact (hlog.add hsq).add h4)
      (fun s hs => by
        have htb := (tan_bounds_quarter (le_of_lt hs.1) (by linarith [hs.2])).2
        linarith)
    simp only [Real.cos_zero, Real.log_one, sq, zero_mul, zero_div, add_zero,
      zero_pow (by norm_num : 4 ≠ 0)] at h
    linarith
  · have hcos_le := cos_le_exp_neg_sq_div_two ht0 (by linarith [Real.two_le_pi])
    have hcpos := hcos_pos t (Set.right_mem_Icc.mpr ht0)
    calc Real.log (Real.cos t) ≤ Real.log (Real.exp (-(t ^ 2 / 2))) :=
          Real.log_le_log hcpos hcos_le
      _ = -(t ^ 2 / 2) := Real.log_exp _

private lemma x_mul_cot_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 - x ^ 2 / 3 - x ^ 4 / 10 ≤ x * Real.cos x / Real.sin x ∧
      x * Real.cos x / Real.sin x ≤ 1 - x ^ 2 / 3 := by
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.two_le_pi])
  rw [le_div_iff₀ hsin_pos, div_le_iff₀ hsin_pos]
  constructor
  · have hcoef : 0 ≤ 1 - x ^ 2 / 3 - x ^ 4 / 10 := by
      have : x ^ 2 ≤ 1 := by nlinarith
      have : x ^ 4 ≤ 1 := by nlinarith
      linarith
    have hsin := sin_le_taylor5 (le_of_lt hx0)
    have hcos := one_sub_sq_div_two_le_cos (le_of_lt hx0)
    have h1 : (1 - x ^ 2 / 3 - x ^ 4 / 10) * Real.sin x ≤
        (1 - x ^ 2 / 3 - x ^ 4 / 10) * (x - x ^ 3 / 6 + x ^ 5 / 120) :=
      mul_le_mul_of_nonneg_left hsin hcoef
    have h2 : (1 - x ^ 2 / 3 - x ^ 4 / 10) * (x - x ^ 3 / 6 + x ^ 5 / 120) ≤
        x * (1 - x ^ 2 / 2) := by
      have hdiff : x * (1 - x ^ 2 / 2) -
          (1 - x ^ 2 / 3 - x ^ 4 / 10) * (x - x ^ 3 / 6 + x ^ 5 / 120) =
          x ^ 5 * (13 / 360 - 5 / 360 * x ^ 2 + 1 / 1200 * x ^ 4) := by ring
      have hsq : x ^ 2 ≤ 1 := by nlinarith
      have h4 : 0 ≤ x ^ 4 := by positivity
      have h5 : 0 ≤ x ^ 5 := by positivity
      have hfac : 0 ≤ 13 / 360 - 5 / 360 * x ^ 2 + 1 / 1200 * x ^ 4 := by nlinarith
      nlinarith
    have h3 : x * (1 - x ^ 2 / 2) ≤ x * Real.cos x :=
      mul_le_mul_of_nonneg_left hcos (le_of_lt hx0)
    linarith
  · have hcoef : 0 ≤ 1 - x ^ 2 / 3 := by nlinarith
    have hsin := sub_cube_div_six_le_sin (le_of_lt hx0)
    have hcos := cos_le_taylor4 (le_of_lt hx0)
    have h1 : x * Real.cos x ≤ x * (1 - x ^ 2 / 2 + x ^ 4 / 24) :=
      mul_le_mul_of_nonneg_left hcos (le_of_lt hx0)
    have h2 : x * (1 - x ^ 2 / 2 + x ^ 4 / 24) ≤ (1 - x ^ 2 / 3) * (x - x ^ 3 / 6) := by
      have : (1 - x ^ 2 / 3) * (x - x ^ 3 / 6) - x * (1 - x ^ 2 / 2 + x ^ 4 / 24) =
          x ^ 5 / 72 := by ring
      have : 0 ≤ x ^ 5 := by positivity
      linarith
    have h3 : (1 - x ^ 2 / 3) * (x - x ^ 3 / 6) ≤ (1 - x ^ 2 / 3) * Real.sin x :=
      mul_le_mul_of_nonneg_left hsin hcoef
    linarith

private lemma psi_pos_central {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (2 * (k : ℝ))) : 0 < psi k t := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · rw [psi_zero k (by omega)]; norm_num
  · have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have h2kt_pos : 0 < 2 * (k : ℝ) * t := by positivity
    have h2kt_le : 2 * (k : ℝ) * t ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp ht1
      linarith
    have ht_lt_pi : t < Real.pi := by
      have : t ≤ 1 / 4 := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        calc t ≤ 1 / (2 * (k : ℝ)) := ht1
          _ ≤ 1 / (2 * 2) := by gcongr
          _ = 1 / 4 := by norm_num
      linarith [Real.two_le_pi]
    have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi hpos ht_lt_pi
    have hsin_2kt : 0 < Real.sin (2 * (k : ℝ) * t) :=
      Real.sin_pos_of_pos_of_lt_pi h2kt_pos (by linarith [Real.two_le_pi])
    rw [psi_eq_sin_div k (by omega) (ne_of_gt hsin_t)]
    positivity

private lemma psi_log_deriv_eq {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / (2 * (k : ℝ))) :
    psi' k t / psi k t =
      2 * (k : ℝ) * Real.cos (2 * (k : ℝ) * t) / Real.sin (2 * (k : ℝ) * t) -
        Real.cos t / Real.sin t := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have h2kt_pos : 0 < 2 * (k : ℝ) * t := by positivity
  have h2kt_le : 2 * (k : ℝ) * t ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp ht1
    linarith
  have ht_lt_pi : t < Real.pi := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : t ≤ 1 / 4 := by
      calc t ≤ 1 / (2 * (k : ℝ)) := ht1
        _ ≤ 1 / (2 * 2) := by gcongr
        _ = 1 / 4 := by norm_num
    linarith [Real.two_le_pi]
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 ht_lt_pi
  have hsin_2kt : 0 < Real.sin (2 * (k : ℝ) * t) :=
    Real.sin_pos_of_pos_of_lt_pi h2kt_pos (by linarith [Real.two_le_pi])
  have hpsi_pos : 0 < psi k t := psi_pos_central hk (le_of_lt ht0) ht1
  have hfun : (fun x => 2 * (k : ℝ) * psi k x * Real.sin x) =
      fun x => Real.sin (2 * (k : ℝ) * x) := funext (psi_mul_sin k (by omega))
  have hd1 : HasDerivAt (fun x => 2 * (k : ℝ) * psi k x * Real.sin x)
      (2 * (k : ℝ) * psi' k t * Real.sin t + 2 * (k : ℝ) * psi k t * Real.cos t) t :=
    (((hasDerivAt_psi k t).const_mul (2 * (k : ℝ))).mul (Real.hasDerivAt_sin t)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x => Real.sin (2 * (k : ℝ) * x))
      (2 * (k : ℝ) * Real.cos (2 * (k : ℝ) * t)) t := by
    have hlin : HasDerivAt (fun x => 2 * (k : ℝ) * x) (2 * (k : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * (k : ℝ))
    exact hlin.sin.congr_deriv (by ring)
  rw [hfun] at hd1
  have heq : 2 * (k : ℝ) * psi' k t * Real.sin t + 2 * (k : ℝ) * psi k t * Real.cos t =
      2 * (k : ℝ) * Real.cos (2 * (k : ℝ) * t) := hd1.unique hd2
  have hprod : 2 * (k : ℝ) * psi k t * Real.sin t = Real.sin (2 * (k : ℝ) * t) :=
    psi_mul_sin k (by omega) t
  have h1 : psi' k t / psi k t + Real.cos t / Real.sin t =
      (2 * (k : ℝ) * psi' k t * Real.sin t + 2 * (k : ℝ) * psi k t * Real.cos t) /
        (2 * (k : ℝ) * psi k t * Real.sin t) := by
    field_simp [ne_of_gt hkpos, ne_of_gt hpsi_pos, ne_of_gt hsin_t]
  rw [heq, hprod] at h1
  linarith

private noncomputable def var1 (k : ℕ) : ℝ := (4 * (k : ℝ) ^ 2 - 1) / 3

private lemma psi_log_deriv_bounds {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / (2 * (k : ℝ))) :
    -(var1 k) * t - 2 * (var1 k) ^ 2 * t ^ 3 ≤ psi' k t / psi k t ∧
      psi' k t / psi k t ≤ -(var1 k) * t + (var1 k) ^ 2 * t ^ 3 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2kt_pos : 0 < 2 * (k : ℝ) * t := by positivity
  have h2kt_le : 2 * (k : ℝ) * t ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp ht1
    linarith
  have ht_le1 : t ≤ 1 := by
    have : t ≤ 1 / 4 := by
      calc t ≤ 1 / (2 * (k : ℝ)) := ht1
        _ ≤ 1 / (2 * 2) := by gcongr
        _ = 1 / 4 := by norm_num
    linarith
  have hb1 := x_mul_cot_bounds h2kt_pos h2kt_le
  have hb2 := x_mul_cot_bounds ht0 ht_le1
  have hrew : psi' k t / psi k t =
      (2 * (k : ℝ) * t * Real.cos (2 * (k : ℝ) * t) / Real.sin (2 * (k : ℝ) * t) -
        t * Real.cos t / Real.sin t) / t := by
    rw [psi_log_deriv_eq hk ht0 ht1]
    field_simp [ne_of_gt ht0]
  rw [hrew]
  have hV1_ge : (k : ℝ) ^ 2 ≤ var1 k := by unfold var1; nlinarith
  have hV1_ge1 : (1 : ℝ) ≤ var1 k := by unfold var1; nlinarith
  have hV1_sq : (1 : ℝ) ≤ (var1 k) ^ 2 := by nlinarith
  constructor
  · rw [le_div_iff₀ ht0]
    have hnum : (1 - (2 * (k : ℝ) * t) ^ 2 / 3 - (2 * (k : ℝ) * t) ^ 4 / 10) -
        (1 - t ^ 2 / 3) ≤
        2 * (k : ℝ) * t * Real.cos (2 * (k : ℝ) * t) / Real.sin (2 * (k : ℝ) * t) -
          t * Real.cos t / Real.sin t := by linarith [hb1.1, hb2.2]
    have halg : (-(var1 k) * t - 2 * (var1 k) ^ 2 * t ^ 3) * t ≤
        (1 - (2 * (k : ℝ) * t) ^ 2 / 3 - (2 * (k : ℝ) * t) ^ 4 / 10) - (1 - t ^ 2 / 3) := by
      have h4 : (k : ℝ) ^ 4 ≤ (var1 k) ^ 2 := by nlinarith
      have ht4 : 0 ≤ t ^ 4 := by positivity
      have hVeq : (1 - (2 * (k : ℝ) * t) ^ 2 / 3 - (2 * (k : ℝ) * t) ^ 4 / 10) - (1 - t ^ 2 / 3) =
          -(var1 k) * t ^ 2 - (8 / 5) * (k : ℝ) ^ 4 * t ^ 4 := by unfold var1; ring
      rw [hVeq]
      nlinarith
    linarith
  · rw [div_le_iff₀ ht0]
    have hnum : 2 * (k : ℝ) * t * Real.cos (2 * (k : ℝ) * t) / Real.sin (2 * (k : ℝ) * t) -
        t * Real.cos t / Real.sin t ≤
        (1 - (2 * (k : ℝ) * t) ^ 2 / 3) - (1 - t ^ 2 / 3 - t ^ 4 / 10) := by
      linarith [hb1.2, hb2.1]
    have halg : (1 - (2 * (k : ℝ) * t) ^ 2 / 3) - (1 - t ^ 2 / 3 - t ^ 4 / 10) ≤
        (-(var1 k) * t + (var1 k) ^ 2 * t ^ 3) * t := by
      have hVeq : (1 - (2 * (k : ℝ) * t) ^ 2 / 3) - (1 - t ^ 2 / 3 - t ^ 4 / 10) =
          -(var1 k) * t ^ 2 + (1 / 10) * t ^ 4 := by unfold var1; ring
      rw [hVeq]
      have ht4 : 0 ≤ t ^ 4 := by positivity
      nlinarith
    linarith

private lemma log_psi_bounds {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (2 * (k : ℝ))) :
    -(var1 k * t ^ 2 / 2) - (var1 k) ^ 2 * t ^ 4 / 2 ≤ Real.log (psi k t) ∧
      Real.log (psi k t) ≤ -(var1 k * t ^ 2 / 2) + (var1 k) ^ 2 * t ^ 4 / 4 := by
  have hpsipos : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 < psi k s :=
    fun s hs => psi_pos_central hk hs.1 (hs.2.trans ht1)
  have hlogc : ContinuousOn (fun s => Real.log (psi k s)) (Set.Icc 0 t) :=
    ContinuousOn.log (continuous_psi k).continuousOn (fun s hs => ne_of_gt (hpsipos s hs))
  constructor
  · have h := le_of_hasDerivAt_nonneg
      (f := fun s => Real.log (psi k s) + var1 k * s ^ 2 / 2 + (var1 k) ^ 2 * s ^ 4 / 2)
      (f' := fun s => psi' k s / psi k s + var1 k * s + 2 * (var1 k) ^ 2 * s ^ 3) ht0
      ((hlogc.add (by fun_prop)).add (by fun_prop))
      (fun s hs => by
        have hp := hpsipos s (Set.Ioo_subset_Icc_self hs)
        have h1 := (hasDerivAt_psi k s).log (ne_of_gt hp)
        have h2 : HasDerivAt (fun x => var1 k * x ^ 2 / 2) (var1 k * s) s :=
          (((hasDerivAt_pow 2 s).const_mul (var1 k)).div_const 2).congr_deriv (by norm_num; ring)
        have h3 : HasDerivAt (fun x => (var1 k) ^ 2 * x ^ 4 / 2) (2 * (var1 k) ^ 2 * s ^ 3) s :=
          (((hasDerivAt_pow 4 s).const_mul ((var1 k) ^ 2)).div_const 2).congr_deriv (by norm_num; ring)
        exact (h1.add h2).add h3)
      (fun s hs => by
        have hb := (psi_log_deriv_bounds hk hs.1 (le_of_lt hs.2 |>.trans ht1)).1
        linarith)
    simp only [psi_zero k (by omega), Real.log_one, sq, mul_zero, zero_div, add_zero,
      zero_pow (by norm_num : 4 ≠ 0)] at h
    linarith
  · have h := ge_of_hasDerivAt_nonpos
      (f := fun s => Real.log (psi k s) + var1 k * s ^ 2 / 2 - (var1 k) ^ 2 * s ^ 4 / 4)
      (f' := fun s => psi' k s / psi k s + var1 k * s - (var1 k) ^ 2 * s ^ 3) ht0
      ((hlogc.add (by fun_prop)).sub (by fun_prop))
      (fun s hs => by
        have hp := hpsipos s (Set.Ioo_subset_Icc_self hs)
        have h1 := (hasDerivAt_psi k s).log (ne_of_gt hp)
        have h2 : HasDerivAt (fun x => var1 k * x ^ 2 / 2) (var1 k * s) s :=
          (((hasDerivAt_pow 2 s).const_mul (var1 k)).div_const 2).congr_deriv (by norm_num; ring)
        have h3 : HasDerivAt (fun x => (var1 k) ^ 2 * x ^ 4 / 4) ((var1 k) ^ 2 * s ^ 3) s :=
          (((hasDerivAt_pow 4 s).const_mul ((var1 k) ^ 2)).div_const 4).congr_deriv (by norm_num; ring)
        exact (h1.add h2).sub h3)
      (fun s hs => by
        have hb := (psi_log_deriv_bounds hk hs.1 (le_of_lt hs.2 |>.trans ht1)).2
        linarith)
    simp only [psi_zero k (by omega), Real.log_one, sq, mul_zero, zero_div, add_zero,
      sub_zero, zero_pow (by norm_num : 4 ≠ 0)] at h
    linarith

/-! Section 7: Elementary integral helpers -/

private lemma integral_inv_one_add_mul_sq_le {R b : ℝ} (hR : 0 < R) (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b, (1 + R * t) ^ (-2 : ℤ) ≤ 1 / R := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun x => -((R * (1 + R * x))⁻¹)) ((1 + R * t) ^ (-2 : ℤ)) t := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    have hpos : 0 < 1 + R * t := by nlinarith [ht.1]
    have hden : R * (1 + R * t) ≠ 0 := ne_of_gt (mul_pos hR hpos)
    have h1 : HasDerivAt (fun x => 1 + R * x) R t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul R)).congr_deriv (by ring)
    have hlin : HasDerivAt (fun x => R * (1 + R * x)) (R ^ 2) t :=
      (h1.const_mul R).congr_deriv (by ring)
    exact (hlin.fun_inv hden).fun_neg.congr_deriv (by
      rw [zpow_neg, zpow_ofNat]
      field_simp [ne_of_gt hR, ne_of_gt hpos])
  have hint : IntervalIntegrable (fun x => (1 + R * x) ^ (-2 : ℤ)) MeasureTheory.volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    refine ContinuousOn.zpow₀ (by fun_prop) _ (fun x hx => Or.inl ?_)
    have : 0 < 1 + R * x := by nlinarith [hx.1]
    exact ne_of_gt this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hposb : 0 < 1 + R * b := by nlinarith
  have hnonneg : 0 ≤ (R * (1 + R * b))⁻¹ := by positivity
  simp only [mul_zero, add_zero, mul_one, one_div]
  linarith

private lemma integral_two_mul_exp_neg_sq_le (a c b : ℝ) :
    ∫ t in c..b, (2 * a * t) * Real.exp (-(a * t ^ 2)) ≤ Real.exp (-(a * c ^ 2)) := by
  have hd : ∀ t ∈ Set.uIcc c b,
      HasDerivAt (fun x => -Real.exp (-(a * x ^ 2)))
        ((2 * a * t) * Real.exp (-(a * t ^ 2))) t := by
    intro t _
    have hp : HasDerivAt (fun x => -(a * x ^ 2)) (-(2 * a * t)) t :=
      (((hasDerivAt_pow 2 t).const_mul a).fun_neg).congr_deriv (by norm_num; ring)
    exact hp.exp.fun_neg.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x => (2 * a * x) * Real.exp (-(a * x ^ 2)))
      MeasureTheory.volume c b := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  linarith [Real.exp_pos (-(a * b ^ 2))]

private lemma integral_inv_pow_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {p : ℕ} (hp : 2 ≤ p) :
    ∫ t in a..b, (t ^ p)⁻¹ ≤ 1 / (((p - 1 : ℕ) : ℝ) * a ^ (p - 1)) := by
  set q : ℕ := p - 1
  have hq1 : 1 ≤ q := by omega
  have hqp : q + 1 = p := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x => -(((q : ℝ) * x ^ q)⁻¹)) ((t ^ p)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have hpow : HasDerivAt (fun x => (q : ℝ) * x ^ q)
        ((q : ℝ) * ((q : ℝ) * t ^ (q - 1))) t := (hasDerivAt_pow q t).const_mul (q : ℝ)
    have hden : (q : ℝ) * t ^ q ≠ 0 := by positivity
    exact (hpow.fun_inv hden).fun_neg.congr_deriv (by
      have hqsub : q - 1 + 1 = q := by omega
      have htq : t ^ q = t ^ (q - 1) * t := by rw [← pow_succ, hqsub]
      have htp : t ^ p = t ^ q * t := by rw [← pow_succ, hqp]
      rw [htp, htq]
      field_simp [ne_of_gt hqpos, ne_of_gt htpos])
  have hint : IntervalIntegrable (fun x => (x ^ p)⁻¹) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.inv₀ (by fun_prop) (fun x hx => ?_)
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    exact ne_of_gt (pow_pos hxpos p)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hbpos : 0 < b := lt_of_lt_of_le ha hab
  have hnonneg : 0 ≤ ((q : ℝ) * b ^ q)⁻¹ := by positivity
  rw [one_div]
  linarith

private lemma psi_tail_mid_bound {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht1 : 1 / (2 * (k : ℝ)) ≤ t) (ht2 : t ≤ Real.pi / (2 * (k : ℝ))) :
    |psi k t| ≤ 19 / 20 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have h2kt_ge : 1 ≤ 2 * (k : ℝ) * t := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp ht1
    linarith
  have h2kt_le : 2 * (k : ℝ) * t ≤ Real.pi := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp ht2
    linarith
  have ht_le : t ≤ Real.pi / 4 := by
    calc t ≤ Real.pi / (2 * (k : ℝ)) := ht2
      _ ≤ Real.pi / (2 * 2) := by gcongr
      _ = Real.pi / 4 := by norm_num
  have hsin_t : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi htpos (by linarith [Real.pi_pos])
  have hsin_2kt : 0 ≤ Real.sin (2 * (k : ℝ) * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h2kt_le
  rw [psi_eq_sin_div k (by omega) (ne_of_gt hsin_t)]
  rw [abs_of_nonneg (div_nonneg hsin_2kt (by positivity))]
  -- Show sin(2kt)/(2kt) ≤ sin 1 ≤ 101/120 via antitone on [1, pi]
  have hsin_div_le : Real.sin (2 * (k : ℝ) * t) / (2 * (k : ℝ) * t) ≤ 101 / 120 := by
    have hanti := ge_of_hasDerivAt_nonpos
      (f := fun x => Real.sin x / x)
      (f' := fun x => (x * Real.cos x - Real.sin x) / x ^ 2) h2kt_ge
      (ContinuousOn.div Real.continuous_sin.continuousOn continuousOn_id
        (fun x hx => ne_of_gt (by linarith [hx.1])))
      (fun x hx => by
        have hx0 : x ≠ 0 := ne_of_gt (by linarith [hx.1])
        exact ((Real.hasDerivAt_sin x).fun_div (hasDerivAt_id x) hx0).congr_deriv (by dsimp; ring))
      (fun x hx => by
        apply div_nonpos_of_nonpos_of_nonneg
        · linarith [mul_cos_le_sin (x := x) (by linarith [hx.1]) (by linarith [hx.2, h2kt_le])]
        · positivity)
    have hsin1 := sin_le_taylor5 (by norm_num : (0 : ℝ) ≤ 1)
    have h1 : Real.sin 1 / 1 ≤ 101 / 120 := by linarith
    linarith
  -- Show sin t / t ≥ 89 / 100
  have hsin_t_ge : (89 / 100 : ℝ) * t ≤ Real.sin t := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have ht8 : t ≤ 4 / 5 := by linarith
    have hlb := sub_cube_div_six_le_sin (le_of_lt htpos)
    have hsq : t ^ 2 ≤ 16 / 25 := by nlinarith
    nlinarith
  have hnum : Real.sin (2 * (k : ℝ) * t) ≤ (101 / 120) * (2 * (k : ℝ) * t) :=
    (div_le_iff₀ (by linarith)).mp hsin_div_le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma psi_tail_far_bound {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht0 : 0 < t) (htpi : t ≤ Real.pi / 2) :
    |psi k t| ≤ Real.pi / (4 * (k : ℝ) * t) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  rw [psi_eq_sin_div k hk (ne_of_gt hsin_pos), abs_div,
    abs_of_pos (by positivity : 0 < 2 * (k : ℝ) * Real.sin t)]
  have hsin_lb : (2 / Real.pi) * t ≤ Real.sin t := Real.mul_le_sin (le_of_lt ht0) htpi
  calc |Real.sin (2 * (k : ℝ) * t)| / (2 * (k : ℝ) * Real.sin t)
      ≤ 1 / (2 * (k : ℝ) * ((2 / Real.pi) * t)) := by
        refine div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity) ?_
        gcongr
    _ = Real.pi / (4 * (k : ℝ) * t) := by
        have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi0, ne_of_gt hkpos, ne_of_gt ht0]
        ring

/-! Section 8: Central and Tail L2 integral bounds for m ≥ 4, k ≥ 2 -/

private lemma poly_exp_bound_val {u : ℝ} (hu : 0 ≤ u) :
    (u ^ 2 + u ^ 4) ^ 2 * Real.exp (-(u ^ 2 / 2)) ≤ 61440 * (1 + u) ^ (-2 : ℤ) := by
  have h1u : 0 < 1 + u := by linarith
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases hu1 : u ≤ 1
  · have hexp : Real.exp (-(u ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hpoly : (u ^ 2 + u ^ 4) ^ 2 * (1 + u) ^ 2 ≤ 16 := by
      have h1 : u ^ 2 ≤ 1 := by nlinarith
      have h2 : u ^ 4 ≤ 1 := by nlinarith
      have h3 : (u ^ 2 + u ^ 4) ^ 2 ≤ 4 := by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
      have h4 : (1 + u) ^ 2 ≤ 4 := by nlinarith
      nlinarith
    have hnonneg : 0 ≤ (u ^ 2 + u ^ 4) ^ 2 * (1 + u) ^ 2 := by positivity
    nlinarith
  · have hu1' : 1 < u := lt_of_not_ge hu1
    have h5 := pow_mul_exp_neg_le 5 (x := u ^ 2 / 2) (by positivity)
    have hfac5 : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hfac5] at h5
    have hu10 : u ^ 10 * Real.exp (-(u ^ 2 / 2)) ≤ 3840 := by
      have heq : (u ^ 2 / 2) ^ 5 = u ^ 10 / 32 := by ring
      rw [heq] at h5
      linarith
    have hpoly : (u ^ 2 + u ^ 4) ^ 2 * (1 + u) ^ 2 ≤ 16 * u ^ 10 := by
      have hu2 : 1 ≤ u ^ 2 := by nlinarith
      have h1 : u ^ 2 + u ^ 4 ≤ 2 * u ^ 4 := by nlinarith
      have h2 : 1 + u ≤ 2 * u := by linarith
      have h3 : (u ^ 2 + u ^ 4) ^ 2 ≤ (2 * u ^ 4) ^ 2 := by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
      have h4 : (1 + u) ^ 2 ≤ (2 * u) ^ 2 := by nlinarith
      have h5' : (2 * u ^ 4) ^ 2 * (2 * u) ^ 2 = 16 * u ^ 10 := by ring
      nlinarith [sq_nonneg (u ^ 2 + u ^ 4), sq_nonneg (1 + u)]
    have hexp_pos : 0 < Real.exp (-(u ^ 2 / 2)) := Real.exp_pos _
    calc (u ^ 2 + u ^ 4) ^ 2 * Real.exp (-(u ^ 2 / 2)) * (1 + u) ^ 2
        = ((u ^ 2 + u ^ 4) ^ 2 * (1 + u) ^ 2) * Real.exp (-(u ^ 2 / 2)) := by ring
      _ ≤ (16 * u ^ 10) * Real.exp (-(u ^ 2 / 2)) := by gcongr
      _ = 16 * (u ^ 10 * Real.exp (-(u ^ 2 / 2))) := by ring
      _ ≤ 16 * 3840 := by gcongr
      _ = 61440 := by norm_num

private lemma poly_exp_bound_deriv {u : ℝ} (hu : 0 ≤ u) :
    (u + u ^ 3 + u ^ 5) ^ 2 * Real.exp (-(u ^ 2 / 2)) ≤ 1658880 * (1 + u) ^ (-2 : ℤ) := by
  have h1u : 0 < 1 + u := by linarith
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases hu1 : u ≤ 1
  · have hexp : Real.exp (-(u ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hpoly : (u + u ^ 3 + u ^ 5) ^ 2 * (1 + u) ^ 2 ≤ 36 := by
      have h2 : u ^ 2 ≤ 1 := by nlinarith
      have h3 : u ^ 3 ≤ 1 := by nlinarith
      have h5 : u ^ 5 ≤ 1 := by nlinarith
      have ha : (u + u ^ 3 + u ^ 5) ^ 2 ≤ 9 := by
        have : 0 ≤ u + u ^ 3 + u ^ 5 := by positivity
        nlinarith
      have hb : (1 + u) ^ 2 ≤ 4 := by nlinarith
      nlinarith
    have hnonneg : 0 ≤ (u + u ^ 3 + u ^ 5) ^ 2 * (1 + u) ^ 2 := by positivity
    nlinarith
  · have hu1' : 1 < u := lt_of_not_ge hu1
    have h6 := pow_mul_exp_neg_le 6 (x := u ^ 2 / 2) (by positivity)
    have hfac6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hfac6] at h6
    have hu12 : u ^ 12 * Real.exp (-(u ^ 2 / 2)) ≤ 46080 := by
      have heq : (u ^ 2 / 2) ^ 6 = u ^ 12 / 64 := by ring
      rw [heq] at h6
      linarith
    have hpoly : (u + u ^ 3 + u ^ 5) ^ 2 * (1 + u) ^ 2 ≤ 36 * u ^ 12 := by
      have hu2 : 1 ≤ u ^ 2 := by nlinarith
      have hu4 : 1 ≤ u ^ 4 := by nlinarith
      have h1 : u ≤ u ^ 5 := by nlinarith
      have h2 : u ^ 3 ≤ u ^ 5 := by nlinarith
      have h3 : u + u ^ 3 + u ^ 5 ≤ 3 * u ^ 5 := by linarith
      have h4 : 1 + u ≤ 2 * u := by linarith
      have h5 : (u + u ^ 3 + u ^ 5) ^ 2 ≤ (3 * u ^ 5) ^ 2 := by
        have : 0 ≤ u + u ^ 3 + u ^ 5 := by positivity
        nlinarith
      have h6' : (1 + u) ^ 2 ≤ (2 * u) ^ 2 := by nlinarith
      have h7 : (3 * u ^ 5) ^ 2 * (2 * u) ^ 2 = 36 * u ^ 12 := by ring
      nlinarith [sq_nonneg (u + u ^ 3 + u ^ 5), sq_nonneg (1 + u)]
    have hexp_pos : 0 < Real.exp (-(u ^ 2 / 2)) := Real.exp_pos _
    calc (u + u ^ 3 + u ^ 5) ^ 2 * Real.exp (-(u ^ 2 / 2)) * (1 + u) ^ 2
        = ((u + u ^ 3 + u ^ 5) ^ 2 * (1 + u) ^ 2) * Real.exp (-(u ^ 2 / 2)) := by ring
      _ ≤ (36 * u ^ 12) * Real.exp (-(u ^ 2 / 2)) := by gcongr
      _ = 36 * (u ^ 12 * Real.exp (-(u ^ 2 / 2))) := by ring
      _ ≤ 36 * 46080 := by gcongr
      _ = 1658880 := by norm_num

private lemma central_exp_bounds {m k n : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k)
    (hvar : |(n : ℝ) - (m : ℝ) * var1 k| ≤ var1 k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (2 * (k : ℝ))) :
    let v : ℝ := (m : ℝ) * var1 k
    let A : ℝ := (n : ℝ) * Real.log (Real.cos t)
    let B : ℝ := (m : ℝ) * Real.log (psi k t)
    0 < Real.cos t ∧ 0 < psi k t ∧
      A ≤ -(v * t ^ 2 / 4) ∧ B ≤ -(v * t ^ 2 / 4) ∧
      |A - B| ≤ (1 / (m : ℝ)) * (v * t ^ 2 + v ^ 2 * t ^ 4) := by
  intro v A B
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hV1_5 : 5 ≤ var1 k := by unfold var1; nlinarith
  have hV1_ub : var1 k ≤ (4 / 3) * (k : ℝ) ^ 2 := by unfold var1; nlinarith
  have ht4 : t ≤ 1 / 4 := by
    calc t ≤ 1 / (2 * (k : ℝ)) := ht1
      _ ≤ 1 / (2 * 2) := by gcongr
      _ = 1 / 4 := by norm_num
  have hcos_pos : 0 < Real.cos t := by
    have := one_sub_sq_div_two_le_cos ht0; nlinarith [ht0, ht4]
  have hpsi_pos : 0 < psi k t := psi_pos_central hk ht0 ht1
  have hV1_le : var1 k ≤ v / 4 := by simp only [v]; nlinarith
  have hn_lo : (3 / 4) * v ≤ (n : ℝ) := by linarith [(abs_le.mp hvar).1]
  have hn_hi : (n : ℝ) ≤ (5 / 4) * v := by linarith [(abs_le.mp hvar).2]
  have hlc := log_cos_bounds_quarter ht0 ht4
  have hlp := log_psi_bounds hk ht0 ht1
  have hV1t2 : var1 k * t ^ 2 ≤ 1 / 3 := by
    have ht2 : t ^ 2 ≤ 1 / (4 * (k : ℝ) ^ 2) := by
      have hsq : t ^ 2 ≤ (1 / (2 * (k : ℝ))) ^ 2 := by nlinarith
      calc t ^ 2 ≤ (1 / (2 * (k : ℝ))) ^ 2 := hsq
        _ = 1 / (4 * (k : ℝ) ^ 2) := by ring
    have hmul : (4 / 3) * (k : ℝ) ^ 2 * (1 / (4 * (k : ℝ) ^ 2)) = 1 / 3 := by
      field_simp [ne_of_gt hkpos]
    calc var1 k * t ^ 2 ≤ ((4 / 3) * (k : ℝ) ^ 2) * (1 / (4 * (k : ℝ) ^ 2)) :=
          mul_le_mul hV1_ub ht2 (sq_nonneg t) (by positivity)
      _ = 1 / 3 := hmul
  have hA_le : A ≤ -(v * t ^ 2 / 4) := by
    have h1 : A ≤ -((n : ℝ) * (t ^ 2 / 2)) := by
      have := mul_le_mul_of_nonneg_left hlc.2 (Nat.cast_nonneg n)
      linarith
    have h2 : (3 / 4) * v * (t ^ 2 / 2) ≤ (n : ℝ) * (t ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hn_lo (by positivity)
    have hvt : 0 ≤ v * t ^ 2 := by
      have : 0 ≤ v := by simp only [v]; positivity
      positivity
    linarith
  have hB_le : B ≤ -(v * t ^ 2 / 4) := by
    have hq : (var1 k) ^ 2 * t ^ 4 / 4 ≤ var1 k * t ^ 2 / 4 := by
      have hmul : (var1 k * t ^ 2) * (var1 k * t ^ 2) ≤ (var1 k * t ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h1 : Real.log (psi k t) ≤ -(var1 k * t ^ 2 / 4) := by linarith [hlp.2]
    have h2 : B ≤ (m : ℝ) * (-(var1 k * t ^ 2 / 4)) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hmpos)
    simp only [v]; linarith
  have hAB_diff : |A - B| ≤ (1 / (m : ℝ)) * (v * t ^ 2 + v ^ 2 * t ^ 4) := by
    have hA_err : |A + (n : ℝ) * t ^ 2 / 2| ≤ (n : ℝ) * t ^ 4 / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hlc.1 (Nat.cast_nonneg n)
      have h2 := mul_le_mul_of_nonneg_left hlc.2 (Nat.cast_nonneg n)
      rw [abs_le]; constructor <;> linarith
    have hB_err : |B + v * t ^ 2 / 2| ≤ (m : ℝ) * (var1 k) ^ 2 * t ^ 4 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlp.1 (le_of_lt hmpos)
      have h2 := mul_le_mul_of_nonneg_left hlp.2 (le_of_lt hmpos)
      have hpos4 : 0 ≤ (m : ℝ) * (var1 k) ^ 2 * t ^ 4 := by positivity
      rw [abs_le]; simp only [v]; constructor <;> linarith
    have htri : |A - B| ≤
        |A + (n : ℝ) * t ^ 2 / 2| + |B + v * t ^ 2 / 2| + |((n : ℝ) - v) * (t ^ 2 / 2)| := by
      have hrew : A - B = (A + (n : ℝ) * t ^ 2 / 2) - (B + v * t ^ 2 / 2) -
          ((n : ℝ) - v) * (t ^ 2 / 2) := by ring
      rw [hrew]
      calc |((A + (n : ℝ) * t ^ 2 / 2) - (B + v * t ^ 2 / 2)) - ((n : ℝ) - v) * (t ^ 2 / 2)|
          ≤ |(A + (n : ℝ) * t ^ 2 / 2) - (B + v * t ^ 2 / 2)| + |((n : ℝ) - v) * (t ^ 2 / 2)| :=
            abs_sub _ _
        _ ≤ |A + (n : ℝ) * t ^ 2 / 2| + |B + v * t ^ 2 / 2| + |((n : ℝ) - v) * (t ^ 2 / 2)| := by
            gcongr; exact abs_sub _ _
    have hnv : |((n : ℝ) - v) * (t ^ 2 / 2)| ≤ var1 k * t ^ 2 / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
      have := mul_le_mul_of_nonneg_right hvar (by positivity : 0 ≤ t ^ 2 / 2)
      linarith
    have hnV : (n : ℝ) * t ^ 4 / 4 ≤ (m : ℝ) * (var1 k) ^ 2 * t ^ 4 / 2 := by
      have hn2 : (n : ℝ) ≤ 2 * (m : ℝ) * (var1 k) ^ 2 := by
        have h1 : (5 / 4) * (var1 k) ≤ 2 * (var1 k) ^ 2 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hmpos)
        simp only [v] at hn_hi; linarith
      have h3 := mul_le_mul_of_nonneg_right hn2 (by positivity : 0 ≤ t ^ 4 / 4)
      linarith
    have hV1m : var1 k = v / (m : ℝ) := by simp only [v]; field_simp [ne_of_gt hmpos]
    have hV1sq : (m : ℝ) * (var1 k) ^ 2 = v ^ 2 / (m : ℝ) := by
      simp only [v]; field_simp [ne_of_gt hmpos]
    have hV1t2_nn : 0 ≤ var1 k * t ^ 2 := by positivity
    calc |A - B|
        ≤ (n : ℝ) * t ^ 4 / 4 + (m : ℝ) * (var1 k) ^ 2 * t ^ 4 / 2 + var1 k * t ^ 2 / 2 := by
          linarith
      _ ≤ (m : ℝ) * (var1 k) ^ 2 * t ^ 4 + var1 k * t ^ 2 := by linarith
      _ = (1 / (m : ℝ)) * (v * t ^ 2 + v ^ 2 * t ^ 4) := by rw [hV1sq, hV1m]; ring
  exact ⟨hcos_pos, hpsi_pos, hA_le, hB_le, hAB_diff⟩

private lemma central_val_pointwise {m k n : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k)
    (hvar : |(n : ℝ) - (m : ℝ) * var1 k| ≤ var1 k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (2 * (k : ℝ))) :
    let v : ℝ := (m : ℝ) * var1 k
    let R : ℝ := Real.sqrt v
    ((Real.cos t) ^ n - (psi k t) ^ m) ^ 2 ≤
      (61440 / (m : ℝ) ^ 2) * (1 + R * t) ^ (-2 : ℤ) := by
  intro v R
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hV1_pos : 0 < var1 k := by unfold var1; nlinarith
  have hv_pos : 0 < v := mul_pos hmpos hV1_pos
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hv_pos
  have hR_sq : R ^ 2 = v := Real.sq_sqrt (le_of_lt hv_pos)
  obtain ⟨hcos_pos, hpsi_pos, hA_le, hB_le, hAB_diff⟩ := central_exp_bounds hm hk hvar ht0 ht1
  set A : ℝ := (n : ℝ) * Real.log (Real.cos t)
  set B : ℝ := (m : ℝ) * Real.log (psi k t)
  have hA_eq : (Real.cos t) ^ n = Real.exp A := by rw [Real.exp_nat_mul, Real.exp_log hcos_pos]
  have hB_eq : (psi k t) ^ m = Real.exp B := by rw [Real.exp_nat_mul, Real.exp_log hpsi_pos]
  have hdiff : |(Real.cos t) ^ n - (psi k t) ^ m| ≤
      (1 / (m : ℝ)) * (v * t ^ 2 + v ^ 2 * t ^ 4) * Real.exp (-(v * t ^ 2 / 4)) := by
    rw [hA_eq, hB_eq]
    exact (abs_exp_sub_exp_le hA_le hB_le).trans
      (mul_le_mul_of_nonneg_right hAB_diff (le_of_lt (Real.exp_pos _)))
  set u : ℝ := R * t
  have hu : 0 ≤ u := mul_nonneg (le_of_lt hR_pos) ht0
  have hu2 : u ^ 2 = v * t ^ 2 := by simp only [u]; rw [mul_pow, hR_sq]
  have hu4 : u ^ 4 = v ^ 2 * t ^ 4 := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (v * t ^ 2) ^ 2 := by rw [hu2]
      _ = v ^ 2 * t ^ 4 := by ring
  have hsq : ((Real.cos t) ^ n - (psi k t) ^ m) ^ 2 ≤
      (1 / (m : ℝ) ^ 2) * ((u ^ 2 + u ^ 4) ^ 2 * Real.exp (-(u ^ 2 / 2))) := by
    rw [← sq_abs]
    calc |(Real.cos t) ^ n - (psi k t) ^ m| ^ 2
        ≤ ((1 / (m : ℝ)) * (v * t ^ 2 + v ^ 2 * t ^ 4) * Real.exp (-(v * t ^ 2 / 4))) ^ 2 := by
          gcongr
      _ = (1 / (m : ℝ) ^ 2) * ((u ^ 2 + u ^ 4) ^ 2 * Real.exp (-(u ^ 2 / 2))) := by
          rw [← hu2, ← hu4, mul_pow, mul_pow, ← Real.exp_nat_mul]
          have : (2 : ℕ) * -(u ^ 2 / 4) = -(u ^ 2 / 2) := by push_cast; ring
          rw [this]; ring
  calc ((Real.cos t) ^ n - (psi k t) ^ m) ^ 2
      ≤ (1 / (m : ℝ) ^ 2) * (61440 * (1 + u) ^ (-2 : ℤ)) :=
        hsq.trans (mul_le_mul_of_nonneg_left (poly_exp_bound_val hu) (by positivity))
    _ = (61440 / (m : ℝ) ^ 2) * (1 + R * t) ^ (-2 : ℤ) := by ring

private lemma central_val_integral_le {m k n : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k)
    (hvar : |(n : ℝ) - (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3| ≤ (4 * (k : ℝ) ^ 2 - 1) / 3) :
    let v : ℝ := (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3
    let R : ℝ := Real.sqrt v
    ∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), ((Real.cos t) ^ n - (psi k t) ^ m) ^ 2 ≤
      61440 / (R * (m : ℝ)) := by
  intro v R
  have hvar' : |(n : ℝ) - (m : ℝ) * var1 k| ≤ var1 k := by
    unfold var1; convert hvar using 2; ring
  have hv_eq : v = (m : ℝ) * var1 k := by simp only [v, var1]; ring
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hV1_pos : 0 < var1 k := by unfold var1; nlinarith
  have hv_pos : 0 < v := by rw [hv_eq]; positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hv_pos
  have ht0_pos : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) (1 / (2 * (k : ℝ))),
      ((Real.cos t) ^ n - (psi k t) ^ m) ^ 2 ≤
        (61440 / (m : ℝ) ^ 2) * (1 + R * t) ^ (-2 : ℤ) := by
    intro t ht
    have := central_val_pointwise hm hk hvar' ht.1 ht.2
    rwa [← hv_eq] at this
  have hint1 : IntervalIntegrable (fun t => ((Real.cos t) ^ n - (psi k t) ^ m) ^ 2)
      MeasureTheory.volume 0 (1 / (2 * (k : ℝ))) :=
    Continuous.intervalIntegrable (by have := continuous_psi k; fun_prop) _ _
  have hint2 : IntervalIntegrable (fun t => (61440 / (m : ℝ) ^ 2) * (1 + R * t) ^ (-2 : ℤ))
      MeasureTheory.volume 0 (1 / (2 * (k : ℝ))) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht0_pos]
    refine ContinuousOn.mul continuousOn_const
      (ContinuousOn.zpow₀ (by fun_prop) _ (fun x hx => Or.inl (ne_of_gt (by nlinarith [hx.1]))))
  calc ∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), ((Real.cos t) ^ n - (psi k t) ^ m) ^ 2
      ≤ ∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), (61440 / (m : ℝ) ^ 2) * (1 + R * t) ^ (-2 : ℤ) :=
        intervalIntegral.integral_mono_on ht0_pos hint1 hint2 hpoint
    _ = (61440 / (m : ℝ) ^ 2) * ∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), (1 + R * t) ^ (-2 : ℤ) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (61440 / (m : ℝ) ^ 2) * (1 / R) := by
        gcongr; exact integral_inv_one_add_mul_sq_le hR_pos ht0_pos
    _ ≤ 61440 / (R * (m : ℝ)) := by
        rw [div_mul_div_comm, mul_one]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        nlinarith

private lemma central_deriv_AB'_bounds {m k n : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k)
    (hvar : |(n : ℝ) - (m : ℝ) * var1 k| ≤ var1 k) {t : ℝ}
    (htpos : 0 < t) (ht1 : t ≤ 1 / (2 * (k : ℝ))) :
    let v : ℝ := (m : ℝ) * var1 k
    let A' : ℝ := -(n : ℝ) * Real.tan t
    let B' : ℝ := (m : ℝ) * (psi' k t / psi k t)
    |A' - B'| ≤ (3 / (m : ℝ)) * (v * t + v ^ 2 * t ^ 3) ∧ |B'| ≤ 2 * v * t := by
  intro v A' B'
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hV1_5 : 5 ≤ var1 k := by unfold var1; nlinarith
  have hV1_ub : var1 k ≤ (4 / 3) * (k : ℝ) ^ 2 := by unfold var1; nlinarith
  have hV1_le : var1 k ≤ v / 4 := by simp only [v]; nlinarith
  have hn_hi : (n : ℝ) ≤ (5 / 4) * v := by linarith [(abs_le.mp hvar).2]
  have ht0 : 0 ≤ t := le_of_lt htpos
  have ht4 : t ≤ 1 / 4 := by
    calc t ≤ 1 / (2 * (k : ℝ)) := ht1
      _ ≤ 1 / (2 * 2) := by gcongr
      _ = 1 / 4 := by norm_num
  have htb := tan_bounds_quarter ht0 ht4
  have hdb := psi_log_deriv_bounds hk htpos ht1
  constructor
  · have hA'_err : |A' + (n : ℝ) * t| ≤ (n : ℝ) * t ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left htb.1 (Nat.cast_nonneg n)
      have h2 := mul_le_mul_of_nonneg_left htb.2 (Nat.cast_nonneg n)
      have hnn : 0 ≤ (n : ℝ) * t ^ 3 := by positivity
      rw [abs_le]; simp only [A']; constructor <;> linarith
    have hB'_err : |B' + v * t| ≤ 2 * (m : ℝ) * (var1 k) ^ 2 * t ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hdb.1 (le_of_lt hmpos)
      have h2 := mul_le_mul_of_nonneg_left hdb.2 (le_of_lt hmpos)
      have hnn : 0 ≤ (m : ℝ) * (var1 k) ^ 2 * t ^ 3 := by positivity
      rw [abs_le]; simp only [B', v]; constructor <;> linarith
    have htri : |A' - B'| ≤ |A' + (n : ℝ) * t| + |B' + v * t| + |((n : ℝ) - v) * t| := by
      have hrew : A' - B' = (A' + (n : ℝ) * t) - (B' + v * t) - ((n : ℝ) - v) * t := by ring
      rw [hrew]
      calc |((A' + (n : ℝ) * t) - (B' + v * t)) - ((n : ℝ) - v) * t|
          ≤ |(A' + (n : ℝ) * t) - (B' + v * t)| + |((n : ℝ) - v) * t| := abs_sub _ _
        _ ≤ |A' + (n : ℝ) * t| + |B' + v * t| + |((n : ℝ) - v) * t| := by
            gcongr; exact abs_sub _ _
    have hnv : |((n : ℝ) - v) * t| ≤ var1 k * t := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_right hvar ht0
    have hnV : (n : ℝ) * t ^ 3 ≤ (m : ℝ) * (var1 k) ^ 2 * t ^ 3 := by
      have h1 : (5 / 4) * (var1 k) ≤ (var1 k) ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hmpos)
      have hn2 : (n : ℝ) ≤ (m : ℝ) * (var1 k) ^ 2 := by simp only [v] at hn_hi; linarith
      exact mul_le_mul_of_nonneg_right hn2 (by positivity)
    have hnn : 0 ≤ var1 k * t := by positivity
    calc |A' - B'|
        ≤ (n : ℝ) * t ^ 3 + 2 * (m : ℝ) * (var1 k) ^ 2 * t ^ 3 + var1 k * t := by linarith
      _ ≤ 3 * (m : ℝ) * (var1 k) ^ 2 * t ^ 3 + 3 * var1 k * t := by linarith
      _ = (3 / (m : ℝ)) * (v * t + v ^ 2 * t ^ 3) := by
          simp only [v]; field_simp [ne_of_gt hmpos]; ring
  · have hV1t2 : var1 k * t ^ 2 ≤ 1 / 3 := by
      have ht2 : t ^ 2 ≤ 1 / (4 * (k : ℝ) ^ 2) := by
        have hsq : t ^ 2 ≤ (1 / (2 * (k : ℝ))) ^ 2 := by nlinarith
        calc t ^ 2 ≤ (1 / (2 * (k : ℝ))) ^ 2 := hsq
          _ = 1 / (4 * (k : ℝ) ^ 2) := by ring
      have hmul : (4 / 3) * (k : ℝ) ^ 2 * (1 / (4 * (k : ℝ) ^ 2)) = 1 / 3 := by
        field_simp [ne_of_gt hkpos]
      calc var1 k * t ^ 2 ≤ ((4 / 3) * (k : ℝ) ^ 2) * (1 / (4 * (k : ℝ) ^ 2)) :=
            mul_le_mul hV1_ub ht2 (sq_nonneg t) (by positivity)
        _ = 1 / 3 := hmul
    have h2t3 : 2 * (var1 k) ^ 2 * t ^ 3 ≤ var1 k * t := by
      have hmul := mul_le_mul_of_nonneg_left (show 2 * (var1 k * t ^ 2) ≤ 1 by linarith)
        (show 0 ≤ var1 k * t by positivity)
      linarith
    have h1 : |psi' k t / psi k t| ≤ 2 * var1 k * t := by
      rw [abs_le]; constructor <;> linarith [hdb.1, hdb.2]
    calc |B'| = (m : ℝ) * |psi' k t / psi k t| := by
          simp only [B', abs_mul, abs_of_nonneg (le_of_lt hmpos)]
      _ ≤ (m : ℝ) * (2 * var1 k * t) := mul_le_mul_of_nonneg_left h1 (le_of_lt hmpos)
      _ = 2 * v * t := by simp only [v]; ring

private lemma central_deriv_pointwise {m k n : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k)
    (hvar : |(n : ℝ) - (m : ℝ) * var1 k| ≤ var1 k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (2 * (k : ℝ))) :
    let v : ℝ := (m : ℝ) * var1 k
    let R : ℝ := Real.sqrt v
    (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t -
      (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤
    (41472000 * R ^ 2 / (m : ℝ) ^ 2) * (1 + R * t) ^ (-2 : ℤ) := by
  intro v R
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hV1_5 : 5 ≤ var1 k := by unfold var1; nlinarith
  have hv_pos : 0 < v := by simp only [v]; positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hv_pos
  have hR_sq : R ^ 2 = v := Real.sq_sqrt (le_of_lt hv_pos)
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp only [Real.sin_zero, mul_zero, psi'_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
    have : (0 : ℝ) < (1 + R * 0) ^ (-2 : ℤ) := by norm_num
    positivity
  · have hn1 : 1 ≤ n := by
      have hv20 : 20 ≤ v := by simp only [v]; nlinarith
      have hV1_le : var1 k ≤ v / 4 := by simp only [v]; nlinarith
      have hn_lo : (3 / 4) * v ≤ (n : ℝ) := by linarith [(abs_le.mp hvar).1]
      have : (1 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨hcos_pos, hpsi_pos, hA_le, hB_le, hAB_diff⟩ := central_exp_bounds hm hk hvar ht0 ht1
    obtain ⟨hAB'_diff, hB'_abs⟩ := central_deriv_AB'_bounds hm hk hvar htpos ht1
    set A : ℝ := (n : ℝ) * Real.log (Real.cos t)
    set B : ℝ := (m : ℝ) * Real.log (psi k t)
    set A' : ℝ := -(n : ℝ) * Real.tan t
    set B' : ℝ := (m : ℝ) * (psi' k t / psi k t)
    have hA_eq : (Real.cos t) ^ n = Real.exp A := by rw [Real.exp_nat_mul, Real.exp_log hcos_pos]
    have hB_eq : (psi k t) ^ m = Real.exp B := by rw [Real.exp_nat_mul, Real.exp_log hpsi_pos]
    have hcoin'_eq : -(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t = A' * Real.exp A := by
      rw [← hA_eq]; simp only [A', Real.tan_eq_sin_div_cos]
      have hnpow : (Real.cos t) ^ n = (Real.cos t) ^ (n - 1) * Real.cos t := by
        rw [← pow_succ, Nat.sub_add_cancel hn1]
      rw [hnpow]; field_simp [ne_of_gt hcos_pos]
    have hdie'_eq : (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t = B' * Real.exp B := by
      rw [← hB_eq]; simp only [B']
      have hmpow : (psi k t) ^ m = (psi k t) ^ (m - 1) * psi k t := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      rw [hmpow]; field_simp [ne_of_gt hpsi_pos]
    have hdiff : |A' * Real.exp A - B' * Real.exp B| ≤
        (5 / (m : ℝ)) * (v * t + v ^ 2 * t ^ 3 + v ^ 3 * t ^ 5) *
          Real.exp (-(v * t ^ 2 / 4)) := by
      have hsplit : A' * Real.exp A - B' * Real.exp B =
          (A' - B') * Real.exp A + B' * (Real.exp A - Real.exp B) := by ring
      rw [hsplit]
      calc |(A' - B') * Real.exp A + B' * (Real.exp A - Real.exp B)|
          ≤ |(A' - B') * Real.exp A| + |B' * (Real.exp A - Real.exp B)| := abs_add_le _ _
        _ = |A' - B'| * Real.exp A + |B'| * |Real.exp A - Real.exp B| := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos A)]
        _ ≤ ((3 / (m : ℝ)) * (v * t + v ^ 2 * t ^ 3)) * Real.exp (-(v * t ^ 2 / 4)) +
              (2 * v * t) * (((1 / (m : ℝ)) * (v * t ^ 2 + v ^ 2 * t ^ 4)) *
                Real.exp (-(v * t ^ 2 / 4))) := by
            have hexp_diff : |Real.exp A - Real.exp B| ≤
                ((1 / (m : ℝ)) * (v * t ^ 2 + v ^ 2 * t ^ 4)) * Real.exp (-(v * t ^ 2 / 4)) :=
              (abs_exp_sub_exp_le hA_le hB_le).trans
                (mul_le_mul_of_nonneg_right hAB_diff (le_of_lt (Real.exp_pos _)))
            have hexpA : Real.exp A ≤ Real.exp (-(v * t ^ 2 / 4)) := Real.exp_le_exp.mpr hA_le
            gcongr
        _ = (3 * v * t + 5 * v ^ 2 * t ^ 3 + 2 * v ^ 3 * t ^ 5) *
              ((1 / (m : ℝ)) * Real.exp (-(v * t ^ 2 / 4))) := by ring
        _ ≤ (5 * (v * t + v ^ 2 * t ^ 3 + v ^ 3 * t ^ 5)) *
              ((1 / (m : ℝ)) * Real.exp (-(v * t ^ 2 / 4))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hv1 : 0 ≤ v * t := by positivity
            have hv5 : 0 ≤ v ^ 3 * t ^ 5 := by positivity
            linarith
        _ = (5 / (m : ℝ)) * (v * t + v ^ 2 * t ^ 3 + v ^ 3 * t ^ 5) *
              Real.exp (-(v * t ^ 2 / 4)) := by ring
    rw [hcoin'_eq, hdie'_eq]
    set u : ℝ := R * t
    have hu : 0 ≤ u := mul_nonneg (le_of_lt hR_pos) ht0
    have hu1 : R * u = v * t := by simp only [u]; rw [← mul_assoc, ← sq, hR_sq]
    have hu3 : R * u ^ 3 = v ^ 2 * t ^ 3 := by
      simp only [u]
      calc R * (R * t) ^ 3 = (R ^ 2) ^ 2 * t ^ 3 := by ring
        _ = v ^ 2 * t ^ 3 := by rw [hR_sq]
    have hu5 : R * u ^ 5 = v ^ 3 * t ^ 5 := by
      simp only [u]
      calc R * (R * t) ^ 5 = (R ^ 2) ^ 3 * t ^ 5 := by ring
        _ = v ^ 3 * t ^ 5 := by rw [hR_sq]
    have hu2 : u ^ 2 = v * t ^ 2 := by simp only [u]; rw [mul_pow, hR_sq]
    have hsq : (A' * Real.exp A - B' * Real.exp B) ^ 2 ≤
        (25 * R ^ 2 / (m : ℝ) ^ 2) * ((u + u ^ 3 + u ^ 5) ^ 2 * Real.exp (-(u ^ 2 / 2))) := by
      rw [← sq_abs]
      calc |A' * Real.exp A - B' * Real.exp B| ^ 2
          ≤ ((5 / (m : ℝ)) * (v * t + v ^ 2 * t ^ 3 + v ^ 3 * t ^ 5) *
              Real.exp (-(v * t ^ 2 / 4))) ^ 2 := by gcongr
        _ = (25 * R ^ 2 / (m : ℝ) ^ 2) *
              ((u + u ^ 3 + u ^ 5) ^ 2 * Real.exp (-(u ^ 2 / 2))) := by
            rw [← hu1, ← hu3, ← hu5, ← hu2, mul_pow, mul_pow, ← Real.exp_nat_mul]
            have : (2 : ℕ) * -(u ^ 2 / 4) = -(u ^ 2 / 2) := by push_cast; ring
            rw [this]; ring
    calc (A' * Real.exp A - B' * Real.exp B) ^ 2
        ≤ (25 * R ^ 2 / (m : ℝ) ^ 2) * (1658880 * (1 + u) ^ (-2 : ℤ)) :=
          hsq.trans (mul_le_mul_of_nonneg_left (poly_exp_bound_deriv hu) (by positivity))
      _ = (41472000 * R ^ 2 / (m : ℝ) ^ 2) * (1 + R * t) ^ (-2 : ℤ) := by ring

private lemma central_deriv_integral_le {m k n : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k)
    (hvar : |(n : ℝ) - (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3| ≤ (4 * (k : ℝ) ^ 2 - 1) / 3) :
    let v : ℝ := (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3
    let R : ℝ := Real.sqrt v
    ∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))),
        (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t -
          (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤
      41472000 * R / (m : ℝ) := by
  intro v R
  have hvar' : |(n : ℝ) - (m : ℝ) * var1 k| ≤ var1 k := by
    unfold var1; convert hvar using 2; ring
  have hv_eq : v = (m : ℝ) * var1 k := by simp only [v, var1]; ring
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hV1_pos : 0 < var1 k := by unfold var1; nlinarith
  have hv_pos : 0 < v := by rw [hv_eq]; positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hv_pos
  have ht0_pos : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) (1 / (2 * (k : ℝ))),
      (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t -
        (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤
      (41472000 * R ^ 2 / (m : ℝ) ^ 2) * (1 + R * t) ^ (-2 : ℤ) := by
    intro t ht
    have := central_deriv_pointwise hm hk hvar' ht.1 ht.2
    rwa [← hv_eq] at this
  have hint1 : IntervalIntegrable
      (fun t => (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t -
        (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2)
      MeasureTheory.volume 0 (1 / (2 * (k : ℝ))) :=
    Continuous.intervalIntegrable (by
      have := continuous_psi k; have := continuous_psi' k; fun_prop) _ _
  have hint2 : IntervalIntegrable
      (fun t => (41472000 * R ^ 2 / (m : ℝ) ^ 2) * (1 + R * t) ^ (-2 : ℤ))
      MeasureTheory.volume 0 (1 / (2 * (k : ℝ))) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht0_pos]
    refine ContinuousOn.mul continuousOn_const
      (ContinuousOn.zpow₀ (by fun_prop) _ (fun x hx => Or.inl (ne_of_gt (by nlinarith [hx.1]))))
  calc ∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))),
        (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t -
          (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2
      ≤ ∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))),
          (41472000 * R ^ 2 / (m : ℝ) ^ 2) * (1 + R * t) ^ (-2 : ℤ) :=
        intervalIntegral.integral_mono_on ht0_pos hint1 hint2 hpoint
    _ = (41472000 * R ^ 2 / (m : ℝ) ^ 2) *
          ∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), (1 + R * t) ^ (-2 : ℤ) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (41472000 * R ^ 2 / (m : ℝ) ^ 2) * (1 / R) := by
        gcongr; exact integral_inv_one_add_mul_sq_le hR_pos ht0_pos
    _ = 41472000 * R / (m : ℝ) ^ 2 := by
        field_simp [ne_of_gt hR_pos, ne_of_gt (by positivity : (0 : ℝ) < (m : ℝ))]
    _ ≤ 41472000 * R / (m : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith

private lemma tail_val_coin_le {m k n : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k)
    (hvar : |(n : ℝ) - (m : ℝ) * var1 k| ≤ var1 k) :
    let R : ℝ := Real.sqrt ((m : ℝ) * var1 k)
    ∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / 2), ((Real.cos t) ^ n) ^ 2 ≤ 32 / (R * (m : ℝ)) := by
  intro R
  set v : ℝ := (m : ℝ) * var1 k
  set t0 : ℝ := 1 / (2 * (k : ℝ))
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hV1_k2 : (k : ℝ) ^ 2 ≤ var1 k := by unfold var1; nlinarith
  have hV1_ub : var1 k ≤ (4 / 3) * (k : ℝ) ^ 2 := by unfold var1; nlinarith
  have hv_pos : 0 < v := by simp only [v]; nlinarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hv_pos
  have hR_sq : R ^ 2 = v := Real.sq_sqrt (le_of_lt hv_pos)
  have hR_le : R ≤ 2 * (k : ℝ) * Real.sqrt (m : ℝ) := by
    have hsq : R ^ 2 ≤ (2 * (k : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
      rw [hR_sq, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hmpos)]
      simp only [v]; nlinarith
    nlinarith [show 0 ≤ 2 * (k : ℝ) * Real.sqrt (m : ℝ) by positivity]
  have hsqrtm_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    have : Real.sqrt (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hmpos)]; nlinarith
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have h1_div_k : 1 / (k : ℝ) ≤ 2 * Real.sqrt (m : ℝ) / R := by
    rw [div_le_div_iff₀ hkpos hR_pos]; linarith
  have hn_lo : (1 / 2) * (m : ℝ) * (k : ℝ) ^ 2 ≤ (n : ℝ) := by
    have h1 := (abs_le.mp hvar).1
    have : var1 k ≤ v / 4 := by simp only [v]; nlinarith
    have : (3 / 4) * v ≤ (n : ℝ) := by linarith
    have : (m : ℝ) * (k : ℝ) ^ 2 ≤ v := by simp only [v]; nlinarith
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < (1 / 2) * (m : ℝ) * (k : ℝ) ^ 2 := by positivity
    linarith
  have ht0_pos : 0 < t0 := by positivity
  have ht0_le_pi2 : t0 ≤ Real.pi / 2 := by
    simp only [t0]
    have : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith [Real.two_le_pi]
  have hpt : ∀ t ∈ Set.Icc t0 (Real.pi / 2),
      ((Real.cos t) ^ n) ^ 2 ≤ ((k : ℝ) / (n : ℝ)) * ((2 * (n : ℝ) * t) * Real.exp (-((n : ℝ) * t ^ 2))) := by
    intro t ht
    have ht0' : 0 ≤ t := le_trans (le_of_lt ht0_pos) ht.1
    have hcos0 : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht.2⟩
    have hcos_le := cos_le_exp_neg_sq_div_two ht0' ht.2
    have hpow : ((Real.cos t) ^ n) ^ 2 ≤ Real.exp (-((n : ℝ) * t ^ 2)) := by
      calc ((Real.cos t) ^ n) ^ 2 ≤ ((Real.exp (-(t ^ 2 / 2))) ^ n) ^ 2 := by gcongr
        _ = Real.exp (-((n : ℝ) * t ^ 2)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h2kt : 1 ≤ 2 * (k : ℝ) * t := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp ht.1
      linarith
    calc ((Real.cos t) ^ n) ^ 2
        ≤ Real.exp (-((n : ℝ) * t ^ 2)) := hpow
      _ ≤ (2 * (k : ℝ) * t) * Real.exp (-((n : ℝ) * t ^ 2)) :=
          le_mul_of_one_le_left (le_of_lt (Real.exp_pos _)) h2kt
      _ = ((k : ℝ) / (n : ℝ)) * ((2 * (n : ℝ) * t) * Real.exp (-((n : ℝ) * t ^ 2))) := by
          field_simp [ne_of_gt hn_pos]
  have hint_le : ∫ t in t0..(Real.pi / 2), ((Real.cos t) ^ n) ^ 2 ≤
      ((k : ℝ) / (n : ℝ)) * Real.exp (-((n : ℝ) * t0 ^ 2)) := by
    calc ∫ t in t0..(Real.pi / 2), ((Real.cos t) ^ n) ^ 2
        ≤ ∫ t in t0..(Real.pi / 2),
            ((k : ℝ) / (n : ℝ)) * ((2 * (n : ℝ) * t) * Real.exp (-((n : ℝ) * t ^ 2))) :=
          intervalIntegral.integral_mono_on ht0_le_pi2
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
      _ = ((k : ℝ) / (n : ℝ)) *
            ∫ t in t0..(Real.pi / 2), (2 * (n : ℝ) * t) * Real.exp (-((n : ℝ) * t ^ 2)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ ((k : ℝ) / (n : ℝ)) * Real.exp (-((n : ℝ) * t0 ^ 2)) := by
          gcongr; exact integral_two_mul_exp_neg_sq_le (n : ℝ) t0 (Real.pi / 2)
  have hkn : (k : ℝ) / (n : ℝ) ≤ 4 * Real.sqrt (m : ℝ) / (R * (m : ℝ)) := by
    have h1 : (k : ℝ) / (n : ℝ) ≤ 2 / ((m : ℝ) * (k : ℝ)) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]; nlinarith
    calc (k : ℝ) / (n : ℝ) ≤ (2 / (m : ℝ)) * (1 / (k : ℝ)) := by convert h1 using 1; ring
      _ ≤ (2 / (m : ℝ)) * (2 * Real.sqrt (m : ℝ) / R) := by gcongr
      _ = 4 * Real.sqrt (m : ℝ) / (R * (m : ℝ)) := by ring
  have hexp_le : Real.exp (-((n : ℝ) * t0 ^ 2)) ≤ 8 / (m : ℝ) := by
    have hnt0 : (m : ℝ) / 8 ≤ (n : ℝ) * t0 ^ 2 := by
      simp only [t0]
      rw [div_pow, one_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have h4k : (0 : ℝ) < 4 * (k : ℝ) ^ 2 := by positivity
      rw [mul_one_div, le_div_iff₀ h4k]
      nlinarith
    have h1 : Real.exp (-((n : ℝ) * t0 ^ 2)) ≤ Real.exp (-((m : ℝ) / 8)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 := pow_mul_exp_neg_le 1 (x := (m : ℝ) / 8) (by positivity)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h2
    have h3 : Real.exp (-((m : ℝ) / 8)) ≤ 8 / (m : ℝ) := by rw [le_div_iff₀ hmpos]; linarith
    linarith
  calc ∫ t in t0..(Real.pi / 2), ((Real.cos t) ^ n) ^ 2
      ≤ (4 * Real.sqrt (m : ℝ) / (R * (m : ℝ))) * (8 / (m : ℝ)) :=
        hint_le.trans (mul_le_mul hkn hexp_le (le_of_lt (Real.exp_pos _)) (by positivity))
    _ = (32 / (R * (m : ℝ))) * (Real.sqrt (m : ℝ) / (m : ℝ)) := by ring
    _ ≤ (32 / (R * (m : ℝ))) * 1 := by gcongr; rw [div_le_one hmpos]; exact hsqrtm_le
    _ = 32 / (R * (m : ℝ)) := mul_one _

private lemma tail_val_die_mid_le {m k : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k) :
    let R : ℝ := Real.sqrt ((m : ℝ) * var1 k)
    ∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / (2 * (k : ℝ))), ((psi k t) ^ m) ^ 2 ≤
      3200 / (R * (m : ℝ)) := by
  intro R
  set v : ℝ := (m : ℝ) * var1 k
  set t0 : ℝ := 1 / (2 * (k : ℝ))
  set t1 : ℝ := Real.pi / (2 * (k : ℝ))
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hV1_ub : var1 k ≤ (4 / 3) * (k : ℝ) ^ 2 := by unfold var1; nlinarith
  have hv_pos : 0 < v := by
    have : 0 < var1 k := by unfold var1; nlinarith
    exact mul_pos hmpos this
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hv_pos
  have hR_sq : R ^ 2 = v := Real.sq_sqrt (le_of_lt hv_pos)
  have hR_le : R ≤ 2 * (k : ℝ) * Real.sqrt (m : ℝ) := by
    have hsq : R ^ 2 ≤ (2 * (k : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
      rw [hR_sq, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hmpos)]
      simp only [v]; nlinarith
    nlinarith [show 0 ≤ 2 * (k : ℝ) * Real.sqrt (m : ℝ) by positivity]
  have hsqrtm_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    have : Real.sqrt (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hmpos)]; nlinarith
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have h2_div_k : 2 / (k : ℝ) ≤ 4 * Real.sqrt (m : ℝ) / R := by
    rw [div_le_div_iff₀ hkpos hR_pos]; linarith
  have ht0_le_t1 : t0 ≤ t1 := by simp only [t0, t1]; gcongr; linarith [Real.two_le_pi]
  have hpt : ∀ t ∈ Set.Icc t0 t1, ((psi k t) ^ m) ^ 2 ≤ (19 / 20 : ℝ) ^ (2 * m) := by
    intro t ht
    have hb := psi_tail_mid_bound hk ht.1 ht.2
    calc ((psi k t) ^ m) ^ 2 = (|psi k t|) ^ (2 * m) := by
          rw [← pow_mul, mul_comm m 2, pow_mul, ← sq_abs (psi k t), ← pow_mul]
      _ ≤ (19 / 20 : ℝ) ^ (2 * m) := by gcongr
  have hintA : IntervalIntegrable (fun t => ((psi k t) ^ m) ^ 2) MeasureTheory.volume t0 t1 :=
    Continuous.intervalIntegrable (by have := continuous_psi k; fun_prop) _ _
  have h1 : ∫ t in t0..t1, ((psi k t) ^ m) ^ 2 ≤ (t1 - t0) * (19 / 20 : ℝ) ^ (2 * m) := by
    calc ∫ t in t0..t1, ((psi k t) ^ m) ^ 2
        ≤ ∫ _t in t0..t1, (19 / 20 : ℝ) ^ (2 * m) :=
          intervalIntegral.integral_mono_on ht0_le_t1 hintA intervalIntegrable_const hpt
      _ = (t1 - t0) * (19 / 20 : ℝ) ^ (2 * m) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
  have hlen : t1 - t0 ≤ 2 / (k : ℝ) := by
    simp only [t1, t0]; have := Real.pi_lt_four
    rw [← sub_div, div_le_div_iff₀ (by positivity) hkpos]; nlinarith
  have hpow : (19 / 20 : ℝ) ^ (2 * m) ≤ Real.exp (-((m : ℝ) / 20)) := by
    have h19 : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 20 : ℝ)); linarith
    calc (19 / 20 : ℝ) ^ (2 * m)
        ≤ (19 / 20 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ (Real.exp (-(1 / 20 : ℝ))) ^ m := by gcongr
      _ = Real.exp (-((m : ℝ) / 20)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp2 : (m : ℝ) ^ 2 * Real.exp (-((m : ℝ) / 20)) ≤ 800 := by
    have h2 := pow_mul_exp_neg_le 2 (x := (m : ℝ) / 20) (by positivity)
    have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac2] at h2
    have : ((m : ℝ) / 20) ^ 2 = (m : ℝ) ^ 2 / 400 := by ring
    rw [this] at h2; linarith
  calc ∫ t in t0..t1, ((psi k t) ^ m) ^ 2
      ≤ (2 / (k : ℝ)) * Real.exp (-((m : ℝ) / 20)) :=
        h1.trans (mul_le_mul hlen hpow (by positivity) (by positivity))
    _ ≤ (4 * Real.sqrt (m : ℝ) / R) * Real.exp (-((m : ℝ) / 20)) := by gcongr
    _ ≤ (4 * (m : ℝ) / R) * Real.exp (-((m : ℝ) / 20)) := by gcongr
    _ = (4 / (R * (m : ℝ))) * ((m : ℝ) ^ 2 * Real.exp (-((m : ℝ) / 20))) := by
        field_simp [ne_of_gt hR_pos, ne_of_gt hmpos]
    _ ≤ (4 / (R * (m : ℝ))) * 800 := by gcongr
    _ = 3200 / (R * (m : ℝ)) := by ring

private lemma tail_val_die_far_le {m k : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k) :
    let R : ℝ := Real.sqrt ((m : ℝ) * var1 k)
    ∫ t in (Real.pi / (2 * (k : ℝ)))..(Real.pi / 2), ((psi k t) ^ m) ^ 2 ≤
      8 / (R * (m : ℝ)) := by
  intro R
  set v : ℝ := (m : ℝ) * var1 k
  set t1 : ℝ := Real.pi / (2 * (k : ℝ))
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hV1_ub : var1 k ≤ (4 / 3) * (k : ℝ) ^ 2 := by unfold var1; nlinarith
  have hv_pos : 0 < v := by
    have : 0 < var1 k := by unfold var1; nlinarith
    exact mul_pos hmpos this
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hv_pos
  have hR_sq : R ^ 2 = v := Real.sq_sqrt (le_of_lt hv_pos)
  have hR_le : R ≤ 2 * (k : ℝ) * Real.sqrt (m : ℝ) := by
    have hsq : R ^ 2 ≤ (2 * (k : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
      rw [hR_sq, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hmpos)]
      simp only [v]; nlinarith
    nlinarith [show 0 ≤ 2 * (k : ℝ) * Real.sqrt (m : ℝ) by positivity]
  have hsqrtm_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    have : Real.sqrt (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hmpos)]; nlinarith
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have h2_div_k : 2 / (k : ℝ) ≤ 4 * Real.sqrt (m : ℝ) / R := by
    rw [div_le_div_iff₀ hkpos hR_pos]; linarith
  have ht1_pos : 0 < t1 := by positivity
  have ht1_le_pi2 : t1 ≤ Real.pi / 2 := by
    simp only [t1]
    apply div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) (by linarith)
  have hpt : ∀ t ∈ Set.Icc t1 (Real.pi / 2),
      ((psi k t) ^ m) ^ 2 ≤ (Real.pi / (4 * (k : ℝ))) ^ (2 * m) * (t ^ (2 * m))⁻¹ := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht1_pos ht.1
    have hb := psi_tail_far_bound (by omega : 1 ≤ k) htpos ht.2
    calc ((psi k t) ^ m) ^ 2 = (|psi k t|) ^ (2 * m) := by
          rw [← pow_mul, mul_comm m 2, pow_mul, ← sq_abs (psi k t), ← pow_mul]
      _ ≤ (Real.pi / (4 * (k : ℝ) * t)) ^ (2 * m) := by gcongr
      _ = (Real.pi / (4 * (k : ℝ))) ^ (2 * m) * (t ^ (2 * m))⁻¹ := by
          rw [show Real.pi / (4 * (k : ℝ) * t) = (Real.pi / (4 * (k : ℝ))) * t⁻¹ by ring,
            mul_pow, inv_pow]
  have hintA : IntervalIntegrable (fun t => ((psi k t) ^ m) ^ 2)
      MeasureTheory.volume t1 (Real.pi / 2) :=
    Continuous.intervalIntegrable (by have := continuous_psi k; fun_prop) _ _
  have hintB : IntervalIntegrable
      (fun t => (Real.pi / (4 * (k : ℝ))) ^ (2 * m) * (t ^ (2 * m))⁻¹)
      MeasureTheory.volume t1 (Real.pi / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht1_le_pi2]
    refine ContinuousOn.mul continuousOn_const
      (ContinuousOn.inv₀ (by fun_prop) (fun x hx => ne_of_gt (pow_pos (lt_of_lt_of_le ht1_pos hx.1) _)))
  have h1 : ∫ t in t1..(Real.pi / 2), ((psi k t) ^ m) ^ 2 ≤
      (Real.pi / (4 * (k : ℝ))) ^ (2 * m) *
        (1 / (((2 * m - 1 : ℕ) : ℝ) * t1 ^ (2 * m - 1))) := by
    calc ∫ t in t1..(Real.pi / 2), ((psi k t) ^ m) ^ 2
        ≤ ∫ t in t1..(Real.pi / 2),
            (Real.pi / (4 * (k : ℝ))) ^ (2 * m) * (t ^ (2 * m))⁻¹ :=
          intervalIntegral.integral_mono_on ht1_le_pi2 hintA hintB hpt
      _ = (Real.pi / (4 * (k : ℝ))) ^ (2 * m) *
            ∫ t in t1..(Real.pi / 2), (t ^ (2 * m))⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by gcongr; exact integral_inv_pow_le ht1_pos ht1_le_pi2 (by omega)
  have hsimp : (Real.pi / (4 * (k : ℝ))) ^ (2 * m) *
      (1 / (((2 * m - 1 : ℕ) : ℝ) * t1 ^ (2 * m - 1))) =
      t1 * (1 / 2 : ℝ) ^ (2 * m) / ((2 * m - 1 : ℕ) : ℝ) := by
    have hpow_split : t1 ^ (2 * m) = t1 ^ (2 * m - 1) * t1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
    have hratio : Real.pi / (4 * (k : ℝ)) = t1 * (1 / 2 : ℝ) := by simp only [t1]; ring
    rw [hratio, mul_pow, hpow_split]
    have ht1_ne : t1 ^ (2 * m - 1) ≠ 0 := ne_of_gt (pow_pos ht1_pos _)
    have hq_ne : ((2 * m - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 1 ≤ 2 * m - 1 := by omega
      positivity
    field_simp [ht1_ne, hq_ne]
  rw [hsimp] at h1
  have hpow : (1 / 2 : ℝ) ^ (2 * m) ≤ Real.exp (-(m : ℝ)) := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    calc (1 / 2 : ℝ) ^ (2 * m) ≤ (Real.exp (-(1 / 2 : ℝ))) ^ (2 * m) := by gcongr
      _ = Real.exp (-(m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have ht1_le : t1 ≤ 2 / (k : ℝ) := by
    simp only [t1]; have := Real.pi_lt_four
    rw [div_le_div_iff₀ (by positivity) hkpos]; nlinarith
  have hq_ge : (1 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 * m - 1 := by omega
    exact_mod_cast this
  have hexp2 : (m : ℝ) ^ 2 * Real.exp (-(m : ℝ)) ≤ 2 := by
    have h2 := pow_mul_exp_neg_le 2 (x := (m : ℝ)) (by positivity)
    have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac2] at h2; exact h2
  calc ∫ t in t1..(Real.pi / 2), ((psi k t) ^ m) ^ 2
      ≤ t1 * (1 / 2 : ℝ) ^ (2 * m) / 1 :=
        h1.trans (div_le_div_of_nonneg_left (by positivity) zero_lt_one hq_ge)
    _ = t1 * (1 / 2 : ℝ) ^ (2 * m) := div_one _
    _ ≤ (2 / (k : ℝ)) * Real.exp (-(m : ℝ)) :=
        mul_le_mul ht1_le hpow (by positivity) (by positivity)
    _ ≤ (4 * Real.sqrt (m : ℝ) / R) * Real.exp (-(m : ℝ)) := by gcongr
    _ ≤ (4 * (m : ℝ) / R) * Real.exp (-(m : ℝ)) := by gcongr
    _ = (4 / (R * (m : ℝ))) * ((m : ℝ) ^ 2 * Real.exp (-(m : ℝ))) := by
        field_simp [ne_of_gt hR_pos, ne_of_gt hmpos]
    _ ≤ (4 / (R * (m : ℝ))) * 2 := by gcongr
    _ = 8 / (R * (m : ℝ)) := by ring

private lemma tail_val_integral_le {m k n : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k)
    (hvar : |(n : ℝ) - (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3| ≤ (4 * (k : ℝ) ^ 2 - 1) / 3) :
    let v : ℝ := (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3
    let R : ℝ := Real.sqrt v
    ∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / 2), ((Real.cos t) ^ n - (psi k t) ^ m) ^ 2 ≤
      6480 / (R * (m : ℝ)) := by
  intro v R
  set t0 : ℝ := 1 / (2 * (k : ℝ))
  set t1 : ℝ := Real.pi / (2 * (k : ℝ))
  have hvar' : |(n : ℝ) - (m : ℝ) * var1 k| ≤ var1 k := by
    unfold var1; convert hvar using 2; ring
  have hv_eq : v = (m : ℝ) * var1 k := by simp only [v, var1]; ring
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ht0_le_pi2 : t0 ≤ Real.pi / 2 := by
    simp only [t0]
    have : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith [Real.two_le_pi]
  have hint_l : IntervalIntegrable (fun t => ((Real.cos t) ^ n - (psi k t) ^ m) ^ 2)
      MeasureTheory.volume t0 (Real.pi / 2) :=
    Continuous.intervalIntegrable (by have := continuous_psi k; fun_prop) _ _
  have hint_c : IntervalIntegrable (fun t => ((Real.cos t) ^ n) ^ 2)
      MeasureTheory.volume t0 (Real.pi / 2) := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_d : IntervalIntegrable (fun t => ((psi k t) ^ m) ^ 2)
      MeasureTheory.volume t0 (Real.pi / 2) :=
    Continuous.intervalIntegrable (by have := continuous_psi k; fun_prop) _ _
  have hsplit : ∫ t in t0..(Real.pi / 2), ((Real.cos t) ^ n - (psi k t) ^ m) ^ 2 ≤
      2 * (∫ t in t0..(Real.pi / 2), ((Real.cos t) ^ n) ^ 2) +
        2 * (∫ t in t0..(Real.pi / 2), ((psi k t) ^ m) ^ 2) := by
    calc ∫ t in t0..(Real.pi / 2), ((Real.cos t) ^ n - (psi k t) ^ m) ^ 2
        ≤ ∫ t in t0..(Real.pi / 2), (2 * ((Real.cos t) ^ n) ^ 2 + 2 * ((psi k t) ^ m) ^ 2) :=
          intervalIntegral.integral_mono_on ht0_le_pi2 hint_l
            ((hint_c.const_mul 2).add (hint_d.const_mul 2))
            (fun t _ => by nlinarith [sq_nonneg ((Real.cos t) ^ n + (psi k t) ^ m)])
      _ = 2 * (∫ t in t0..(Real.pi / 2), ((Real.cos t) ^ n) ^ 2) +
            2 * (∫ t in t0..(Real.pi / 2), ((psi k t) ^ m) ^ 2) := by
          rw [intervalIntegral.integral_add (hint_c.const_mul 2) (hint_d.const_mul 2),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h1 := tail_val_coin_le hm hk hvar'
  have h2a := tail_val_die_mid_le hm hk
  have h2b := tail_val_die_far_le hm hk
  dsimp only at h1 h2a h2b
  rw [← hv_eq] at h1 h2a h2b
  have h1' : ∫ t in t0..(Real.pi / 2), ((Real.cos t) ^ n) ^ 2 ≤ 32 / (R * (m : ℝ)) := h1
  have h2a' : ∫ t in t0..t1, ((psi k t) ^ m) ^ 2 ≤ 3200 / (R * (m : ℝ)) := h2a
  have h2b' : ∫ t in t1..(Real.pi / 2), ((psi k t) ^ m) ^ 2 ≤ 8 / (R * (m : ℝ)) := h2b
  have hcont : Continuous (fun t => ((psi k t) ^ m) ^ 2) := by
    have := continuous_psi k; fun_prop
  have h2 : ∫ t in t0..(Real.pi / 2), ((psi k t) ^ m) ^ 2 ≤ 3208 / (R * (m : ℝ)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable t0 t1) (hcont.intervalIntegrable t1 (Real.pi / 2))]
    have hsum1 : 3200 / (R * (m : ℝ)) + 8 / (R * (m : ℝ)) = 3208 / (R * (m : ℝ)) := by ring
    linarith
  have hsum2 : 2 * (32 / (R * (m : ℝ))) + 2 * (3208 / (R * (m : ℝ))) = 6480 / (R * (m : ℝ)) := by
    ring
  linarith

private lemma tail_deriv_coin_le {m k n : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k)
    (hvar : |(n : ℝ) - (m : ℝ) * var1 k| ≤ var1 k) :
    let R : ℝ := Real.sqrt ((m : ℝ) * var1 k)
    ∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / 2),
        (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t) ^ 2 ≤ 256 * R / (m : ℝ) := by
  intro R
  set v : ℝ := (m : ℝ) * var1 k
  set t0 : ℝ := 1 / (2 * (k : ℝ))
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hV1_5 : 5 ≤ var1 k := by unfold var1; nlinarith
  have hV1_k2 : (k : ℝ) ^ 2 ≤ var1 k := by unfold var1; nlinarith
  have hv_ge20 : 20 ≤ v := by simp only [v]; nlinarith
  have hv_pos : 0 < v := by linarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hv_pos
  have hR_sq : R ^ 2 = v := Real.sq_sqrt (le_of_lt hv_pos)
  have hk_le_R : (k : ℝ) ≤ R := by
    have hsq : (k : ℝ) ^ 2 ≤ R ^ 2 := by rw [hR_sq]; simp only [v]; nlinarith
    nlinarith
  have hn_lo : (3 / 4) * v ≤ (n : ℝ) := by
    have h1 := (abs_le.mp hvar).1
    have : var1 k ≤ v / 4 := by simp only [v]; nlinarith
    linarith
  have hn15 : 15 ≤ n := by
    have : (15 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
  have hnm1_lo : (1 / 2) * (m : ℝ) * (k : ℝ) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [hnm1_cast]
    have : (m : ℝ) * (k : ℝ) ^ 2 ≤ v := by simp only [v]; nlinarith
    linarith
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < (1 / 2) * (m : ℝ) * (k : ℝ) ^ 2 := by positivity
    linarith
  have ht0_pos : 0 < t0 := by positivity
  have ht0_le_pi2 : t0 ≤ Real.pi / 2 := by
    simp only [t0]
    have : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith [Real.two_le_pi]
  set a : ℝ := ((n - 1 : ℕ) : ℝ) / 2
  have ha_pos : 0 < a := by positivity
  have hpt : ∀ t ∈ Set.Icc t0 (Real.pi / 2),
      (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t) ^ 2 ≤
        ((n : ℝ) ^ 2 * (k : ℝ) / a ^ 2) * ((2 * a * t) * Real.exp (-(a * t ^ 2))) := by
    intro t ht
    have ht0' : 0 ≤ t := le_trans (le_of_lt ht0_pos) ht.1
    have hcos0 : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht.2⟩
    have hsin0 : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht0' (by linarith [ht.2, Real.pi_pos])
    have hcos_le := cos_le_exp_neg_sq_div_two ht0' ht.2
    have hsin_le := sin_le_self_nonneg ht0'
    have h1 : (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t) ^ 2 ≤
        (n : ℝ) ^ 2 * t ^ 2 * Real.exp (-(2 * a * t ^ 2)) := by
      have hrew : (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t) ^ 2 =
          (n : ℝ) ^ 2 * ((Real.cos t) ^ (n - 1)) ^ 2 * (Real.sin t) ^ 2 := by ring
      rw [hrew]
      have hc : ((Real.cos t) ^ (n - 1)) ^ 2 ≤ Real.exp (-(2 * a * t ^ 2)) := by
        calc ((Real.cos t) ^ (n - 1)) ^ 2
            ≤ ((Real.exp (-(t ^ 2 / 2))) ^ (n - 1)) ^ 2 := by gcongr
          _ = Real.exp (-(2 * a * t ^ 2)) := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1
              simp only [a]; push_cast; ring
      have hs : (Real.sin t) ^ 2 ≤ t ^ 2 := by gcongr
      calc (n : ℝ) ^ 2 * ((Real.cos t) ^ (n - 1)) ^ 2 * (Real.sin t) ^ 2
          ≤ (n : ℝ) ^ 2 * Real.exp (-(2 * a * t ^ 2)) * t ^ 2 := by gcongr
        _ = (n : ℝ) ^ 2 * t ^ 2 * Real.exp (-(2 * a * t ^ 2)) := by ring
    have h2 : t ^ 2 * Real.exp (-(2 * a * t ^ 2)) ≤ (1 / a) * Real.exp (-(a * t ^ 2)) := by
      have hx := pow_mul_exp_neg_le 1 (x := a * t ^ 2) (by positivity)
      simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hx
      have hsplit_e : Real.exp (-(2 * a * t ^ 2)) =
          Real.exp (-(a * t ^ 2)) * Real.exp (-(a * t ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit_e]
      have h3 : t ^ 2 * Real.exp (-(a * t ^ 2)) ≤ 1 / a := by
        rw [le_div_iff₀ ha_pos]; linarith
      calc t ^ 2 * (Real.exp (-(a * t ^ 2)) * Real.exp (-(a * t ^ 2)))
          = (t ^ 2 * Real.exp (-(a * t ^ 2))) * Real.exp (-(a * t ^ 2)) := by ring
        _ ≤ (1 / a) * Real.exp (-(a * t ^ 2)) := by gcongr
    have h2kt : 1 ≤ 2 * (k : ℝ) * t := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp ht.1
      linarith
    calc (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t) ^ 2
        ≤ (n : ℝ) ^ 2 * (t ^ 2 * Real.exp (-(2 * a * t ^ 2))) := by linarith
      _ ≤ (n : ℝ) ^ 2 * ((1 / a) * Real.exp (-(a * t ^ 2))) := by gcongr
      _ ≤ (n : ℝ) ^ 2 * ((1 / a) * ((2 * (k : ℝ) * t) * Real.exp (-(a * t ^ 2)))) := by
          gcongr; exact le_mul_of_one_le_left (le_of_lt (Real.exp_pos _)) h2kt
      _ = ((n : ℝ) ^ 2 * (k : ℝ) / a ^ 2) * ((2 * a * t) * Real.exp (-(a * t ^ 2))) := by
          field_simp [ne_of_gt ha_pos]
  have hint_le : ∫ t in t0..(Real.pi / 2),
      (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t) ^ 2 ≤
      ((n : ℝ) ^ 2 * (k : ℝ) / a ^ 2) * Real.exp (-(a * t0 ^ 2)) := by
    calc _ ≤ ∫ t in t0..(Real.pi / 2),
            ((n : ℝ) ^ 2 * (k : ℝ) / a ^ 2) * ((2 * a * t) * Real.exp (-(a * t ^ 2))) :=
          intervalIntegral.integral_mono_on ht0_le_pi2
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
      _ = ((n : ℝ) ^ 2 * (k : ℝ) / a ^ 2) *
            ∫ t in t0..(Real.pi / 2), (2 * a * t) * Real.exp (-(a * t ^ 2)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by gcongr; exact integral_two_mul_exp_neg_sq_le a t0 (Real.pi / 2)
  have hpref : (n : ℝ) ^ 2 * (k : ℝ) / a ^ 2 ≤ 16 * (k : ℝ) := by
    have hna : (n : ℝ) ≤ 4 * a := by
      simp only [a]; rw [hnm1_cast]
      have : (15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn15
      linarith
    have hnsq : (n : ℝ) ^ 2 ≤ 16 * a ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hnsq (le_of_lt hkpos)
    linarith
  have hexp_le : Real.exp (-(a * t0 ^ 2)) ≤ 16 / (m : ℝ) := by
    have hat0 : (m : ℝ) / 16 ≤ a * t0 ^ 2 := by
      simp only [a, t0]
      rw [div_pow, one_pow, mul_pow]
      have h8k : (0 : ℝ) < 8 * (k : ℝ) ^ 2 := by positivity
      rw [div_mul_div_comm, mul_one, show 2 * (2 ^ 2 * (k : ℝ) ^ 2) = 8 * (k : ℝ) ^ 2 by ring,
        le_div_iff₀ h8k]
      nlinarith
    have h1 : Real.exp (-(a * t0 ^ 2)) ≤ Real.exp (-((m : ℝ) / 16)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 := pow_mul_exp_neg_le 1 (x := (m : ℝ) / 16) (by positivity)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h2
    have h3 : Real.exp (-((m : ℝ) / 16)) ≤ 16 / (m : ℝ) := by rw [le_div_iff₀ hmpos]; linarith
    linarith
  calc ∫ t in t0..(Real.pi / 2), (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t) ^ 2
      ≤ (16 * (k : ℝ)) * (16 / (m : ℝ)) :=
        hint_le.trans (mul_le_mul hpref hexp_le (le_of_lt (Real.exp_pos _)) (by positivity))
    _ ≤ (16 * R) * (16 / (m : ℝ)) := by gcongr
    _ = 256 * R / (m : ℝ) := by ring

private lemma tail_deriv_die_mid_le {m k : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k) :
    let R : ℝ := Real.sqrt ((m : ℝ) * var1 k)
    ∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / (2 * (k : ℝ))),
        ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤ 384000 * R / (m : ℝ) := by
  intro R
  set v : ℝ := (m : ℝ) * var1 k
  set t0 : ℝ := 1 / (2 * (k : ℝ))
  set t1 : ℝ := Real.pi / (2 * (k : ℝ))
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hV1_k2 : (k : ℝ) ^ 2 ≤ var1 k := by unfold var1; nlinarith
  have hv_pos : 0 < v := by simp only [v]; nlinarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hv_pos
  have hR_sq : R ^ 2 = v := Real.sq_sqrt (le_of_lt hv_pos)
  have hk_le_R : (k : ℝ) ≤ R := by
    have hsq : (k : ℝ) ^ 2 ≤ R ^ 2 := by rw [hR_sq]; simp only [v]; nlinarith
    nlinarith
  have ht0_le_t1 : t0 ≤ t1 := by simp only [t0, t1]; gcongr; linarith [Real.two_le_pi]
  have hpt : ∀ t ∈ Set.Icc t0 t1,
      ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤
        4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * (19 / 20 : ℝ) ^ (2 * m - 2) := by
    intro t ht
    have hb := psi_tail_mid_bound hk ht.1 ht.2
    have hd := abs_psi'_le k (by omega) t
    have h2m2 : 2 * (m - 1) = 2 * m - 2 := by omega
    have h1 : ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 =
        (m : ℝ) ^ 2 * (|psi k t|) ^ (2 * m - 2) * |psi' k t| ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (m - 1) 2, pow_mul,
        ← sq_abs (psi k t), ← sq_abs (psi' k t), ← pow_mul, h2m2]
    rw [h1]
    have hp1 : |psi k t| ^ (2 * m - 2) ≤ (19 / 20 : ℝ) ^ (2 * m - 2) := by gcongr
    have hp2 : |psi' k t| ^ 2 ≤ (2 * (k : ℝ)) ^ 2 := by gcongr
    calc (m : ℝ) ^ 2 * |psi k t| ^ (2 * m - 2) * |psi' k t| ^ 2
        ≤ (m : ℝ) ^ 2 * (19 / 20 : ℝ) ^ (2 * m - 2) * (2 * (k : ℝ)) ^ 2 := by gcongr
      _ = 4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * (19 / 20 : ℝ) ^ (2 * m - 2) := by ring
  have hintA : IntervalIntegrable (fun t => ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2)
      MeasureTheory.volume t0 t1 :=
    Continuous.intervalIntegrable (by have := continuous_psi k; have := continuous_psi' k; fun_prop) _ _
  have h1 : ∫ t in t0..t1, ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤
      (t1 - t0) * (4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * (19 / 20 : ℝ) ^ (2 * m - 2)) := by
    calc _ ≤ ∫ _t in t0..t1, 4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * (19 / 20 : ℝ) ^ (2 * m - 2) :=
          intervalIntegral.integral_mono_on ht0_le_t1 hintA intervalIntegrable_const hpt
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hlen : t1 - t0 ≤ 2 / (k : ℝ) := by
    simp only [t1, t0]; have := Real.pi_lt_four
    rw [← sub_div, div_le_div_iff₀ (by positivity) hkpos]; nlinarith
  have hpow : (19 / 20 : ℝ) ^ (2 * m - 2) ≤ Real.exp (-((m : ℝ) / 20)) := by
    have h19 : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 20 : ℝ)); linarith
    calc (19 / 20 : ℝ) ^ (2 * m - 2)
        ≤ (19 / 20 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ (Real.exp (-(1 / 20 : ℝ))) ^ m := by gcongr
      _ = Real.exp (-((m : ℝ) / 20)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp3 : (m : ℝ) ^ 3 * Real.exp (-((m : ℝ) / 20)) ≤ 48000 := by
    have h3 := pow_mul_exp_neg_le 3 (x := (m : ℝ) / 20) (by positivity)
    have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3] at h3
    have : ((m : ℝ) / 20) ^ 3 = (m : ℝ) ^ 3 / 8000 := by ring
    rw [this] at h3; linarith
  calc ∫ t in t0..t1, ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2
      ≤ (2 / (k : ℝ)) * (4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * Real.exp (-((m : ℝ) / 20))) :=
        h1.trans (mul_le_mul hlen (by gcongr) (by positivity) (by positivity))
    _ = 8 * (k : ℝ) * ((m : ℝ) ^ 2 * Real.exp (-((m : ℝ) / 20))) := by
        field_simp [ne_of_gt hkpos]; ring
    _ ≤ 8 * R * ((m : ℝ) ^ 2 * Real.exp (-((m : ℝ) / 20))) := by gcongr
    _ = (8 * R / (m : ℝ)) * ((m : ℝ) ^ 3 * Real.exp (-((m : ℝ) / 20))) := by
        field_simp [ne_of_gt hmpos]
    _ ≤ (8 * R / (m : ℝ)) * 48000 := by gcongr
    _ = 384000 * R / (m : ℝ) := by ring

private lemma tail_deriv_die_far_le {m k : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k) :
    let R : ℝ := Real.sqrt ((m : ℝ) * var1 k)
    ∫ t in (Real.pi / (2 * (k : ℝ)))..(Real.pi / 2),
        ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤ 384 * R / (m : ℝ) := by
  intro R
  set v : ℝ := (m : ℝ) * var1 k
  set t1 : ℝ := Real.pi / (2 * (k : ℝ))
  set p : ℕ := 2 * m - 2
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hV1_k2 : (k : ℝ) ^ 2 ≤ var1 k := by unfold var1; nlinarith
  have hv_pos : 0 < v := by simp only [v]; nlinarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hv_pos
  have hR_sq : R ^ 2 = v := Real.sq_sqrt (le_of_lt hv_pos)
  have hk_le_R : (k : ℝ) ≤ R := by
    have hsq : (k : ℝ) ^ 2 ≤ R ^ 2 := by rw [hR_sq]; simp only [v]; nlinarith
    nlinarith
  have ht1_pos : 0 < t1 := by positivity
  have ht1_le_pi2 : t1 ≤ Real.pi / 2 := by
    simp only [t1]
    apply div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) (by linarith)
  have hp2 : 2 ≤ p := by omega
  have hpt : ∀ t ∈ Set.Icc t1 (Real.pi / 2),
      ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤
        (4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * (Real.pi / (4 * (k : ℝ))) ^ p) * (t ^ p)⁻¹ := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht1_pos ht.1
    have hb := psi_tail_far_bound (by omega : 1 ≤ k) htpos ht.2
    have hd := abs_psi'_le k (by omega) t
    have h2m2 : 2 * (m - 1) = p := by omega
    have h1 : ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 =
        (m : ℝ) ^ 2 * (|psi k t|) ^ p * |psi' k t| ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (m - 1) 2, pow_mul,
        ← sq_abs (psi k t), ← sq_abs (psi' k t), ← pow_mul, h2m2]
    rw [h1]
    have hp1 : |psi k t| ^ p ≤ (Real.pi / (4 * (k : ℝ) * t)) ^ p := by gcongr
    have hp2' : |psi' k t| ^ 2 ≤ (2 * (k : ℝ)) ^ 2 := by gcongr
    calc (m : ℝ) ^ 2 * |psi k t| ^ p * |psi' k t| ^ 2
        ≤ (m : ℝ) ^ 2 * (Real.pi / (4 * (k : ℝ) * t)) ^ p * (2 * (k : ℝ)) ^ 2 := by gcongr
      _ = (4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * (Real.pi / (4 * (k : ℝ))) ^ p) * (t ^ p)⁻¹ := by
          rw [show Real.pi / (4 * (k : ℝ) * t) = (Real.pi / (4 * (k : ℝ))) * t⁻¹ by ring,
            mul_pow, inv_pow]
          ring
  have hintA : IntervalIntegrable (fun t => ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2)
      MeasureTheory.volume t1 (Real.pi / 2) :=
    Continuous.intervalIntegrable (by have := continuous_psi k; have := continuous_psi' k; fun_prop) _ _
  have hintB : IntervalIntegrable
      (fun t => (4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * (Real.pi / (4 * (k : ℝ))) ^ p) * (t ^ p)⁻¹)
      MeasureTheory.volume t1 (Real.pi / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht1_le_pi2]
    refine ContinuousOn.mul continuousOn_const
      (ContinuousOn.inv₀ (by fun_prop) (fun x hx => ne_of_gt (pow_pos (lt_of_lt_of_le ht1_pos hx.1) _)))
  have h1 : ∫ t in t1..(Real.pi / 2), ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤
      (4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * (Real.pi / (4 * (k : ℝ))) ^ p) *
        (1 / (((p - 1 : ℕ) : ℝ) * t1 ^ (p - 1))) := by
    calc _ ≤ ∫ t in t1..(Real.pi / 2),
            (4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * (Real.pi / (4 * (k : ℝ))) ^ p) * (t ^ p)⁻¹ :=
          intervalIntegral.integral_mono_on ht1_le_pi2 hintA hintB hpt
      _ = (4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * (Real.pi / (4 * (k : ℝ))) ^ p) *
            ∫ t in t1..(Real.pi / 2), (t ^ p)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by gcongr; exact integral_inv_pow_le ht1_pos ht1_le_pi2 hp2
  have hsimp : (Real.pi / (4 * (k : ℝ))) ^ p * (1 / (((p - 1 : ℕ) : ℝ) * t1 ^ (p - 1))) =
      t1 * (1 / 2 : ℝ) ^ p / ((p - 1 : ℕ) : ℝ) := by
    have hpow_split : t1 ^ p = t1 ^ (p - 1) * t1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have hratio : Real.pi / (4 * (k : ℝ)) = t1 * (1 / 2 : ℝ) := by simp only [t1]; ring
    rw [hratio, mul_pow, hpow_split]
    have ht1_ne : t1 ^ (p - 1) ≠ 0 := ne_of_gt (pow_pos ht1_pos _)
    have hq_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 1 ≤ p - 1 := by omega
      positivity
    field_simp [ht1_ne, hq_ne]
  have h1' : ∫ t in t1..(Real.pi / 2), ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤
      4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * (t1 * (1 / 2 : ℝ) ^ p / ((p - 1 : ℕ) : ℝ)) := by
    calc _ ≤ 4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 *
          ((Real.pi / (4 * (k : ℝ))) ^ p * (1 / (((p - 1 : ℕ) : ℝ) * t1 ^ (p - 1)))) := by
          linarith
      _ = _ := by rw [hsimp]
  have hpow : (1 / 2 : ℝ) ^ p ≤ Real.exp (-((m : ℝ) / 2)) := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    calc (1 / 2 : ℝ) ^ p
        ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ (Real.exp (-(1 / 2 : ℝ))) ^ m := by gcongr
      _ = Real.exp (-((m : ℝ) / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have ht1_le : t1 ≤ 2 / (k : ℝ) := by
    simp only [t1]; have := Real.pi_lt_four
    rw [div_le_div_iff₀ (by positivity) hkpos]; nlinarith
  have hq_ge : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    have : 1 ≤ p - 1 := by omega
    exact_mod_cast this
  have hexp3 : (m : ℝ) ^ 3 * Real.exp (-((m : ℝ) / 2)) ≤ 48 := by
    have h3 := pow_mul_exp_neg_le 3 (x := (m : ℝ) / 2) (by positivity)
    have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3] at h3
    have : ((m : ℝ) / 2) ^ 3 = (m : ℝ) ^ 3 / 8 := by ring
    rw [this] at h3; linarith
  calc ∫ t in t1..(Real.pi / 2), ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2
      ≤ 4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * (t1 * (1 / 2 : ℝ) ^ p / 1) :=
        h1'.trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) zero_lt_one hq_ge) (by positivity))
    _ = 4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * (t1 * (1 / 2 : ℝ) ^ p) := by rw [div_one]
    _ ≤ 4 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * ((2 / (k : ℝ)) * Real.exp (-((m : ℝ) / 2))) := by gcongr
    _ = 8 * (k : ℝ) * ((m : ℝ) ^ 2 * Real.exp (-((m : ℝ) / 2))) := by
        field_simp [ne_of_gt hkpos]; ring
    _ ≤ 8 * R * ((m : ℝ) ^ 2 * Real.exp (-((m : ℝ) / 2))) := by gcongr
    _ = (8 * R / (m : ℝ)) * ((m : ℝ) ^ 3 * Real.exp (-((m : ℝ) / 2))) := by
        field_simp [ne_of_gt hmpos]
    _ ≤ (8 * R / (m : ℝ)) * 48 := by gcongr
    _ = 384 * R / (m : ℝ) := by ring

private lemma tail_deriv_integral_le {m k n : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k)
    (hvar : |(n : ℝ) - (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3| ≤ (4 * (k : ℝ) ^ 2 - 1) / 3) :
    let v : ℝ := (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3
    let R : ℝ := Real.sqrt v
    ∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / 2),
        (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t -
          (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤
      769280 * R / (m : ℝ) := by
  intro v R
  set t0 : ℝ := 1 / (2 * (k : ℝ))
  set t1 : ℝ := Real.pi / (2 * (k : ℝ))
  have hvar' : |(n : ℝ) - (m : ℝ) * var1 k| ≤ var1 k := by
    unfold var1; convert hvar using 2; ring
  have hv_eq : v = (m : ℝ) * var1 k := by simp only [v, var1]; ring
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ht0_le_pi2 : t0 ≤ Real.pi / 2 := by
    simp only [t0]
    have : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith [Real.two_le_pi]
  have hc1 : Continuous (fun t => (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t) ^ 2) := by
    fun_prop
  have hc2 : Continuous (fun t => ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2) := by
    have := continuous_psi k; have := continuous_psi' k; fun_prop
  have hc0 : Continuous (fun t => (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t -
      (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2) := by
    have := continuous_psi k; have := continuous_psi' k; fun_prop
  have hsplit : ∫ t in t0..(Real.pi / 2),
        (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t -
          (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤
      2 * (∫ t in t0..(Real.pi / 2), (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t) ^ 2) +
        2 * (∫ t in t0..(Real.pi / 2), ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2) := by
    calc _ ≤ ∫ t in t0..(Real.pi / 2),
              (2 * (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t) ^ 2 +
                2 * ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2) :=
          intervalIntegral.integral_mono_on ht0_le_pi2
            (hc0.intervalIntegrable _ _)
            (((hc1.intervalIntegrable _ _).const_mul 2).add ((hc2.intervalIntegrable _ _).const_mul 2))
            (fun t _ => by
              nlinarith [sq_nonneg (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t +
                (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t)])
      _ = _ := by
          rw [intervalIntegral.integral_add
            ((hc1.intervalIntegrable _ _).const_mul 2) ((hc2.intervalIntegrable _ _).const_mul 2),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h3 := tail_deriv_coin_le hm hk hvar'
  have h4a := tail_deriv_die_mid_le hm hk
  have h4b := tail_deriv_die_far_le hm hk
  dsimp only at h3 h4a h4b
  rw [← hv_eq] at h3 h4a h4b
  have h3' : ∫ t in t0..(Real.pi / 2),
      (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t) ^ 2 ≤ 256 * R / (m : ℝ) := h3
  have h4a' : ∫ t in t0..t1,
      ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤ 384000 * R / (m : ℝ) := h4a
  have h4b' : ∫ t in t1..(Real.pi / 2),
      ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤ 384 * R / (m : ℝ) := h4b
  have h4 : ∫ t in t0..(Real.pi / 2),
      ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤ 384384 * R / (m : ℝ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc2.intervalIntegrable t0 t1) (hc2.intervalIntegrable t1 (Real.pi / 2))]
    have hsum1 : 384000 * R / (m : ℝ) + 384 * R / (m : ℝ) = 384384 * R / (m : ℝ) := by ring
    linarith
  have hsum2 : 2 * (256 * R / (m : ℝ)) + 2 * (384384 * R / (m : ℝ)) = 769280 * R / (m : ℝ) := by
    ring
  linarith

/-! Section 9: Assembly of Part 4 (Uniform O(1/sqrt(m)) TV bound) -/

private lemma part4_uniform_tv :
    ∃ C : ℝ, 0 < C ∧ ∀ m k n : ℕ, 1 ≤ m → 1 ≤ k → n % 2 = m % 2 →
      |(n : ℝ) - (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3| ≤ (4 * (k : ℝ) ^ 2 - 1) / 3 →
      tvDist (coinPMF n) (diePMF m k) ≤ C / Real.sqrt (m : ℝ) := by
  refine ⟨10000, by norm_num, ?_⟩
  intro m k n hm1 hk1 hpar hvar
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  -- Case 1: k = 1
  by_cases hk_eq : k = 1
  · subst hk_eq
    have hnm : n = m := by
      have h1 : |(n : ℝ) - (m : ℝ)| ≤ 1 := by
        have h4 : (4 * (1 : ℝ) ^ 2 - 1) / 3 = 1 := by norm_num
        have h4m : (m : ℝ) * (4 * (1 : ℝ) ^ 2 - 1) / 3 = (m : ℝ) := by ring
        simpa only [Nat.cast_one, h4, h4m] using hvar
      have h2 := abs_le.mp h1
      have hlo : (m : ℤ) - 1 ≤ (n : ℤ) := by
        have : ((m : ℤ) - 1 : ℝ) ≤ ((n : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hhi : (n : ℤ) ≤ (m : ℤ) + 1 := by
        have : ((n : ℤ) : ℝ) ≤ ((m : ℤ) + 1 : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    subst hnm
    have hzero : tvDist (coinPMF n) (diePMF n 1) = 0 := by
      unfold tvDist
      have : (fun z : ℤ => |coinPMF n z - diePMF n 1 z|) = fun _ => 0 := by
        ext z; rw [diePMF_one_eq_coinPMF n z, sub_self, abs_zero]
      rw [this, tsum_zero, mul_zero]
    rw [hzero]; positivity
  -- Case 2: m < 4
  by_cases hm4 : m < 4
  · have hle1 := tvDist_le_one n m k hk1
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ 2 := by
      have hm_le : (m : ℝ) ≤ 4 := by exact_mod_cast (by omega : m ≤ 4)
      calc Real.sqrt (m : ℝ) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hm_le
        _ = 2 := by norm_num
    have h2 : 1 ≤ 2 / Real.sqrt (m : ℝ) := by
      rw [one_le_div hsqrtm_pos]; exact hsqrt_le
    calc tvDist (coinPMF n) (diePMF m k) ≤ 1 := hle1
      _ ≤ 2 / Real.sqrt (m : ℝ) := h2
      _ ≤ 10000 / Real.sqrt (m : ℝ) := by gcongr; norm_num
  -- Main case: m ≥ 4 and k ≥ 2
  have hm_ge4 : 4 ≤ m := by omega
  have hk_ge2 : 2 ≤ k := by omega
  set v : ℝ := (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3
  set R : ℝ := Real.sqrt v
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
  have hm4' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
  have hv_ge20 : 20 ≤ v := by
    have hk4 : 15 ≤ 4 * (k : ℝ) ^ 2 - 1 := by nlinarith
    simp only [v]; nlinarith
  have hv_pos : 0 < v := by linarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hv_pos
  have hR_sq : R ^ 2 = v := Real.sq_sqrt (le_of_lt hv_pos)
  have hR_ge1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R ^ 2 := by linarith
    nlinarith
  set B : ℕ := max n (m * (2 * k))
  set d : ℤ → ℝ := fun z => coinPMF n z - diePMF m k z
  have hd_supp : ∀ z : ℤ, z ∉ Finset.Icc (-(B : ℤ)) (B : ℤ) → d z = 0 := by
    intro z hz
    have hBn : (n : ℤ) ≤ (B : ℤ) := by exact_mod_cast le_max_left n (m * (2 * k))
    have hBm : (m : ℤ) * (2 * (k : ℤ)) ≤ (B : ℤ) := by
      have : m * (2 * k) ≤ B := le_max_right n (m * (2 * k))
      exact_mod_cast this
    have hzn : z ∉ Finset.Icc (-(n : ℤ)) n := by
      intro h; apply hz; rw [Finset.mem_Icc] at h ⊢; constructor <;> linarith
    have hzm : z ∉ Finset.Icc (-((m : ℤ) * (2 * (k : ℤ)))) ((m : ℤ) * (2 * (k : ℤ))) := by
      intro h; apply hz; rw [Finset.mem_Icc] at h ⊢; constructor <;> linarith
    simp only [d, coinPMF_support_Icc n z hzn, diePMF_support_Icc m k z hzm, sub_self]
  have hd_even : ∀ z : ℤ, d (-z) = d z := by
    intro z; simp only [d, coinPMF_neg, diePMF_neg]
  have hd_par : ∀ z : ℤ, z % 2 ≠ (m : ℤ) % 2 → d z = 0 := by
    intro z hz
    have hzn : z % 2 ≠ (n : ℤ) % 2 := by omega
    simp only [d, coinPMF_parity n z hzn, diePMF_parity m k z hz, sub_self]
  -- Express tvDist as a finite sum over Icc (-B) B
  have htv_eq : tvDist (coinPMF n) (diePMF m k) =
      (1 / 2 : ℝ) * ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), |d z| := by
    unfold tvDist
    congr 1
    exact tsum_eq_sum (fun z hz => by change |d z| = 0; rw [hd_supp z hz, abs_zero])
  -- Identify finite cosine sum with (cos t)^n - (psi k t)^m
  have hPhi_eq : ∀ t : ℝ,
      ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), d z * Real.cos ((z : ℝ) * t) =
        (Real.cos t) ^ n - (psi k t) ^ m := by
    intro t
    have hts : ∑' z : ℤ, d z * Real.cos ((z : ℝ) * t) =
        ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), d z * Real.cos ((z : ℝ) * t) :=
      tsum_eq_sum (fun z hz => by rw [hd_supp z hz, zero_mul])
    rw [← hts]
    have heq : (fun z : ℤ => d z * Real.cos ((z : ℝ) * t)) =
        fun z : ℤ => coinPMF n z * Real.cos ((z : ℝ) * t) -
          diePMF m k z * Real.cos ((z : ℝ) * t) := by
      ext z; simp only [d]; ring
    rw [heq]
    have hs1 : Summable (fun z : ℤ => coinPMF n z * Real.cos ((z : ℝ) * t)) := by
      simpa [mul_comm] using summable_mul_coinPMF n (fun z => Real.cos ((z : ℝ) * t))
    have hs2 : Summable (fun z : ℤ => diePMF m k z * Real.cos ((z : ℝ) * t)) := by
      simpa [mul_comm] using summable_mul_diePMF m k (fun z => Real.cos ((z : ℝ) * t))
    rw [hs1.tsum_sub hs2, tsum_coinPMF_cos n t, tsum_diePMF_cos m k t]
  -- Identify derivative of finite cosine sum with derivative of (cos t)^n - (psi k t)^m
  have hPhi'_eq : ∀ t : ℝ,
      -(∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (z : ℝ) * d z * Real.sin ((z : ℝ) * t)) =
        -(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t -
          (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t := by
    intro t
    have hd1 : HasDerivAt
        (fun x => ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), d z * Real.cos ((z : ℝ) * x))
        (-(∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (z : ℝ) * d z * Real.sin ((z : ℝ) * t))) t := by
      have hsum : HasDerivAt
          (fun x => ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), d z * Real.cos ((z : ℝ) * x))
          (∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), -((z : ℝ) * d z * Real.sin ((z : ℝ) * t))) t := by
        refine HasDerivAt.fun_sum (fun z _ => ?_)
        have hlin : HasDerivAt (fun x => (z : ℝ) * x) (z : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (z : ℝ)
        exact ((hlin.cos).const_mul (d z)).congr_deriv (by ring)
      exact hsum.congr_deriv (by rw [Finset.sum_neg_distrib])
    have hd2 : HasDerivAt (fun x => (Real.cos x) ^ n - (psi k x) ^ m)
        (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t -
          (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) t := by
      have h1 : HasDerivAt (fun x => (Real.cos x) ^ n)
          (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t) t :=
        ((Real.hasDerivAt_cos t).pow n).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x => (psi k x) ^ m)
          ((m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) t :=
        ((hasDerivAt_psi k t).pow m).congr_deriv (by ring)
      exact h1.sub h2
    have hfun : (fun x => ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), d z * Real.cos ((z : ℝ) * x)) =
        fun x => (Real.cos x) ^ n - (psi k x) ^ m := funext hPhi_eq
    rw [hfun] at hd1
    exact hd1.unique hd2
  -- Parseval identities
  have hP1 : (Real.pi / 2) * ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (d z) ^ 2 =
      ∫ t in (0 : ℝ)..(Real.pi / 2), ((Real.cos t) ^ n - (psi k t) ^ m) ^ 2 := by
    have h := parseval_cos (B : ℤ) d (m : ℤ) hd_even hd_par
    simp_rw [hPhi_eq] at h
    exact h.symm
  have hP2 : (Real.pi / 2) * ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (z : ℝ) ^ 2 * (d z) ^ 2 =
      ∫ t in (0 : ℝ)..(Real.pi / 2),
        (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t -
          (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 := by
    have h := parseval_sin (B : ℤ) d (m : ℤ) hd_even hd_par
    simp_rw [hPhi'_eq] at h
    exact h.symm
  -- Total L2 integral bounds by splitting at t0 = 1 / (2k)
  set t0 : ℝ := 1 / (2 * (k : ℝ))
  have hI1 : ∫ t in (0 : ℝ)..(Real.pi / 2), ((Real.cos t) ^ n - (psi k t) ^ m) ^ 2 ≤
      67920 / (R * (m : ℝ)) := by
    have hc : Continuous (fun t => ((Real.cos t) ^ n - (psi k t) ^ m) ^ 2) := by
      have := continuous_psi k; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 t0) (hc.intervalIntegrable t0 (Real.pi / 2))]
    have h1 := central_val_integral_le hm_ge4 hk_ge2 hvar
    have h2 := tail_val_integral_le hm_ge4 hk_ge2 hvar
    have hsum : 61440 / (R * (m : ℝ)) + 6480 / (R * (m : ℝ)) = 67920 / (R * (m : ℝ)) := by ring
    linarith
  have hI2 : ∫ t in (0 : ℝ)..(Real.pi / 2),
      (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t -
        (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2 ≤
      42241280 * R / (m : ℝ) := by
    have hc : Continuous (fun t => (-(n : ℝ) * (Real.cos t) ^ (n - 1) * Real.sin t -
        (m : ℝ) * (psi k t) ^ (m - 1) * psi' k t) ^ 2) := by
      have := continuous_psi k; have := continuous_psi' k; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 t0) (hc.intervalIntegrable t0 (Real.pi / 2))]
    have h1 := central_deriv_integral_le hm_ge4 hk_ge2 hvar
    have h2 := tail_deriv_integral_le hm_ge4 hk_ge2 hvar
    have hsum : 41472000 * R / (m : ℝ) + 769280 * R / (m : ℝ) = 42241280 * R / (m : ℝ) := by ring
    linarith
  -- Combine via Cauchy-Schwarz
  have hpi2 : 0 < Real.pi / 2 := by positivity
  have hS1 : ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (d z) ^ 2 ≤
      (2 / Real.pi) * (67920 / (R * (m : ℝ))) := by
    have h1 : (Real.pi / 2) * ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (d z) ^ 2 ≤
        67920 / (R * (m : ℝ)) := by linarith
    have h2 : ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (d z) ^ 2 ≤
        (67920 / (R * (m : ℝ))) / (Real.pi / 2) := (le_div_iff₀' hpi2).mpr h1
    convert h2 using 1; field_simp [ne_of_gt Real.pi_pos]
  have hS2 : ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (z : ℝ) ^ 2 * (d z) ^ 2 ≤
      (2 / Real.pi) * (42241280 * R / (m : ℝ)) := by
    have h1 : (Real.pi / 2) * ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (z : ℝ) ^ 2 * (d z) ^ 2 ≤
        42241280 * R / (m : ℝ) := by linarith
    have h2 : ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (z : ℝ) ^ 2 * (d z) ^ 2 ≤
        (42241280 * R / (m : ℝ)) / (Real.pi / 2) := (le_div_iff₀' hpi2).mpr h1
    convert h2 using 1; field_simp [ne_of_gt Real.pi_pos]
  have hcs := cauchy_schwarz_tv B d R hR_ge1
  rw [← htv_eq] at hcs
  have hcomb : (∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (d z) ^ 2) +
      (1 / R ^ 2) * ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (z : ℝ) ^ 2 * (d z) ^ 2 ≤
      (2 / Real.pi) * (42309200 / (R * (m : ℝ))) := by
    have hmul : (1 / R ^ 2) * ((2 / Real.pi) * (42241280 * R / (m : ℝ))) =
        (2 / Real.pi) * (42241280 / (R * (m : ℝ))) := by
      field_simp [ne_of_gt hR_pos, ne_of_gt hmpos, ne_of_gt Real.pi_pos]
    calc (∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (d z) ^ 2) +
          (1 / R ^ 2) * ∑ z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (z : ℝ) ^ 2 * (d z) ^ 2
        ≤ (2 / Real.pi) * (67920 / (R * (m : ℝ))) +
            (1 / R ^ 2) * ((2 / Real.pi) * (42241280 * R / (m : ℝ))) := by gcongr
      _ = (2 / Real.pi) * (67920 / (R * (m : ℝ))) +
            (2 / Real.pi) * (42241280 / (R * (m : ℝ))) := by rw [hmul]
      _ = (2 / Real.pi) * (42309200 / (R * (m : ℝ))) := by ring
  have htv_sq : (tvDist (coinPMF n) (diePMF m k)) ^ 2 ≤ (10000 / Real.sqrt (m : ℝ)) ^ 2 := by
    have h1 : (tvDist (coinPMF n) (diePMF m k)) ^ 2 ≤
        (7 * R / 4) * ((2 / Real.pi) * (42309200 / (R * (m : ℝ)))) :=
      hcs.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
    have h2 : (7 * R / 4) * ((2 / Real.pi) * (42309200 / (R * (m : ℝ)))) =
        (7 / (2 * Real.pi)) * (42309200 / (m : ℝ)) := by
      field_simp [ne_of_gt hR_pos, ne_of_gt hmpos, ne_of_gt Real.pi_pos]
      ring
    have h7pi : 7 / (2 * Real.pi) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
      linarith [Real.two_le_pi]
    have h3 : (7 / (2 * Real.pi)) * (42309200 / (m : ℝ)) ≤ 100000000 / (m : ℝ) := by
      calc (7 / (2 * Real.pi)) * (42309200 / (m : ℝ))
          ≤ 2 * (42309200 / (m : ℝ)) := by gcongr
        _ ≤ 100000000 / (m : ℝ) := by
            rw [show 2 * (42309200 / (m : ℝ)) = 84618400 / (m : ℝ) by ring]
            gcongr; norm_num
    have h4 : (10000 / Real.sqrt (m : ℝ)) ^ 2 = 100000000 / (m : ℝ) := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hmpos)]; norm_num
    linarith
  have htv_nn : 0 ≤ tvDist (coinPMF n) (diePMF m k) := by
    rw [htv_eq]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg (fun z _ => abs_nonneg _))
  nlinarith [show 0 ≤ 10000 / Real.sqrt (m : ℝ) by positivity]

end Mo293020Proof

theorem OMA.solution : type_of% @OMA.S_mo_293020.main :=
  ⟨Mo293020Proof.part1_parity,
   Mo293020Proof.part2_coin_var,
   Mo293020Proof.part3_die_var,
   Mo293020Proof.part4_uniform_tv⟩
