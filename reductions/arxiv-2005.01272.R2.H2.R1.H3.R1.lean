import OMAReductions.R_arxiv_2005_01272_R2_H2_R1

namespace OMA.R_arxiv_2005_01272_R2_H2_R1_H3_R1

open OMA.S_arxiv_2005_01272 PowerSeries Finset
open scoped PowerSeries

private lemma two_mul_pent_div (m : ℤ) : 2 * (m * (3 * m + 1) / 2) = m * (3 * m + 1) := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (k + k) * (3 * (k + k) + 1) = 2 * (k * (3 * (k + k) + 1)) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  · have : (2 * k + 1) * (3 * (2 * k + 1) + 1) = 2 * ((2 * k + 1) * (3 * k + 2)) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma pent_quad_bound (sh s w m : ℤ) (q : ℕ)
    (hm : (q : ℤ) + |sh| + |s| + |w| + 5 < |m|) :
    (q : ℤ) < sh + 5 * (m * (3 * m + 1) / 2) + w * m := by
  have h2 := two_mul_pent_div m
  have hsq : m * m = |m| * |m| := (abs_mul_abs_self m).symm
  have hwm : -(|w| * |m|) ≤ w * m := by
    have := neg_abs_le (w * m); rwa [abs_mul] at this
  have hsh : -|sh| ≤ sh := neg_abs_le sh
  have h5m : -|m| ≤ m := neg_abs_le m
  have hw_lt : |w| + 5 ≤ |m| := by linarith [Int.natCast_nonneg q, abs_nonneg sh, abs_nonneg s]
  have hq_lt : (q : ℤ) + |sh| + 5 ≤ |m| := by linarith [abs_nonneg s, abs_nonneg w]
  have h1 : 2 * |w| * |m| + 10 * |m| ≤ 2 * (|m| * |m|) := by nlinarith [abs_nonneg m]
  have h2' : 2 * ((q : ℤ) + |sh|) + 10 ≤ 2 * |m| := by linarith
  have h3 : 5 * |m| ≤ |m| * |m| := by nlinarith [abs_nonneg m, abs_nonneg w]
  nlinarith [abs_nonneg m]

private lemma ps_X_pow_cancel (k : ℕ) {f g : PowerSeries ℤ}
    (h : PowerSeries.X ^ k * f = PowerSeries.X ^ k * g) : f = g := by
  ext n
  have h1 := congrArg (PowerSeries.coeff (n + k)) h
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    if_pos (Nat.le_add_left k n), if_pos (Nat.le_add_left k n), Nat.add_sub_cancel] at h1
  exact h1

private lemma psZ_nsmul_cancel {c : ℤ} (hc : c ≠ 0) {f g : PowerSeries ℤ}
    (h : PowerSeries.C c * f = PowerSeries.C c * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  simp only [PowerSeries.coeff_C_mul] at hn
  exact mul_left_cancel₀ hc hn

set_option maxHeartbeats 1200000 in
private lemma al_shifts_core :
    let alTermS : ℤ → ℤ → ℤ → ℤ → ℕ → ℤ := fun sh s w m q =>
      if s = 0 ∧ m = 0 then 0
      else
        let b : ℤ := sh + 5 * (m * (3 * m + 1) / 2) + w * m
        let d : ℤ := 5 * m + s
        if 0 < d then
          if b ≤ (q : ℤ) ∧ d ∣ ((q : ℤ) - b) then (if Even m then 1 else -1) else 0
        else
          let pd : ℤ := -d
          if b + pd ≤ (q : ℤ) ∧ pd ∣ ((q : ℤ) - b) then -(if Even m then 1 else -1) else 0
    let alTermdS : ℤ → ℤ → ℤ → ℤ → ℕ → ℤ := fun sh s w m q =>
      if s = 0 ∧ m = 0 then 0
      else
        let b : ℤ := sh + 5 * (m * (3 * m + 1) / 2) + w * m
        let pd : ℤ := |5 * m + s|
        if pd = 0 then 0
        else if b + pd ≤ (q : ℤ) ∧ pd ∣ ((q : ℤ) - b) then
          (if Even m then 1 else -1) * (((q : ℤ) - b) / pd)
        else 0
    let alSShift : ℤ → ℤ → ℤ → PowerSeries ℤ := fun sh s w =>
      PowerSeries.mk fun q =>
        let B : ℤ := (q : ℤ) + |sh| + |s| + |w| + 5
        ∑ m ∈ Finset.Icc (-B) B, alTermS sh s w m q
    let aldSShift : ℤ → ℤ → ℤ → PowerSeries ℤ := fun sh s w =>
      PowerSeries.mk fun q =>
        let B : ℤ := (q : ℤ) + |sh| + |s| + |w| + 5
        ∑ m ∈ Finset.Icc (-B) B, alTermdS sh s w m q
    let thetaShift : ℤ → ℤ → PowerSeries ℤ := fun sh w =>
      PowerSeries.mk fun q =>
        let B : ℤ := (q : ℤ) + |sh| + |w| + 5
        ∑ m ∈ Finset.Icc (-B) B,
          if sh + 5 * (m * (3 * m + 1) / 2) + w * m = (q : ℤ) then (if Even m then (1 : ℤ) else -1) else 0
    let alS : ℤ → ℤ → PowerSeries ℤ := fun s w => alSShift 0 s w
    let aldS : ℤ → ℤ → PowerSeries ℤ := fun s w => aldSShift 0 s w
    let alG0 : ℤ → PowerSeries ℤ := fun w => aldS 0 w + aldS 0 (-w)
    (∀ sh s w : ℤ, (s = 0 ∨ ¬((5 : ℤ) ∣ s)) → alSShift sh (-s) w = -alSShift (sh + s) s (-w)) ∧
    (∀ sh s w : ℤ, aldSShift sh (-s) w = aldSShift sh s (-5 - w)) ∧
    (∀ sh s w : ℤ, s ≠ 0 → ¬((5 : ℤ) ∣ s) →
      alSShift sh s w - alSShift (sh + s) s (w + 5) = thetaShift sh w) ∧
    (∀ w : ℤ, alS 0 w - alS 0 (w + 5) = thetaShift 0 w - 1) ∧
    (∀ sh s w : ℤ, (s = 0 ∨ ¬((5 : ℤ) ∣ s)) →
      aldSShift sh s w - aldSShift (sh + s) s (w + 5) = alSShift (sh + s) s (w + 5)) ∧
    (∀ (k : ℕ) (s w : ℤ), 0 ≤ s → s ≤ 2 → -5 ≤ w → w ≤ 10 - s → alSShift (k : ℤ) s w = PowerSeries.X ^ k * alS s w) ∧
    (∀ (k : ℕ) (s w : ℤ), 0 ≤ s → s ≤ 2 → -5 ≤ w → w ≤ 10 - s → aldSShift (k : ℤ) s w = PowerSeries.X ^ k * aldS s w) ∧
    (∀ (k : ℕ) (w : ℤ), -5 ≤ w → w ≤ 5 → thetaShift (k : ℤ) w = PowerSeries.X ^ k * thetaShift 0 w) ∧
    (∀ sh w : ℤ, thetaShift sh w = thetaShift sh (-5 - w)) ∧
    (∀ sh : ℤ, thetaShift sh 5 = 0) ∧
    (alS 0 0 = 0) ∧
    (∀ w : ℤ, (w = 1 ∨ w = 2) → alG0 w = 2 * aldS 0 w + alS 0 w) := by
  intro alTermS alTermdS alSShift aldSShift thetaShift alS aldS alG0
  have alSShift_coeff_eq_sum (sh s w : ℤ) (q : ℕ) (B : ℤ)
      (hB : (q : ℤ) + |sh| + |s| + |w| + 5 ≤ B) :
      PowerSeries.coeff q (alSShift sh s w) = ∑ m ∈ Finset.Icc (-B) B, alTermS sh s w m q := by
    dsimp only [alSShift]; rw [PowerSeries.coeff_mk]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) hB) fun m _ hnot => ?_
    have hgt : (q : ℤ) + |sh| + |s| + |w| + 5 < |m| := by
      rw [Finset.mem_Icc] at hnot; rcases le_or_gt 0 m with hm | hm
      · rw [abs_of_nonneg hm]; omega
      · rw [abs_of_neg hm]; omega
    have hlt := pent_quad_bound sh s w m q hgt
    dsimp only [alTermS]
    by_cases h0 : s = 0 ∧ m = 0
    · rw [if_pos h0]
    · rw [if_neg h0]
      by_cases hpos : 0 < 5 * m + s
      · rw [if_pos hpos, if_neg (fun h => by linarith [h.1])]
      · rw [if_neg hpos, if_neg (fun h => by linarith [h.1])]
  have aldSShift_coeff_eq_sum (sh s w : ℤ) (q : ℕ) (B : ℤ)
      (hB : (q : ℤ) + |sh| + |s| + |w| + 5 ≤ B) :
      PowerSeries.coeff q (aldSShift sh s w) = ∑ m ∈ Finset.Icc (-B) B, alTermdS sh s w m q := by
    dsimp only [aldSShift]; rw [PowerSeries.coeff_mk]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) hB) fun m _ hnot => ?_
    have hgt : (q : ℤ) + |sh| + |s| + |w| + 5 < |m| := by
      rw [Finset.mem_Icc] at hnot; rcases le_or_gt 0 m with hm | hm
      · rw [abs_of_nonneg hm]; omega
      · rw [abs_of_neg hm]; omega
    have hlt := pent_quad_bound sh s w m q hgt
    dsimp only [alTermdS]
    by_cases h0 : s = 0 ∧ m = 0
    · rw [if_pos h0]
    · rw [if_neg h0]
      by_cases hzero : |5 * m + s| = 0
      · rw [if_pos hzero]
      · rw [if_neg hzero, if_neg (fun h => by linarith [h.1, abs_nonneg (5 * m + s)])]
  have thetaShift_coeff_eq_sum (sh w : ℤ) (q : ℕ) (B : ℤ)
      (hB : (q : ℤ) + |sh| + |w| + 5 ≤ B) :
      PowerSeries.coeff q (thetaShift sh w) =
        ∑ m ∈ Finset.Icc (-B) B,
          if sh + 5 * (m * (3 * m + 1) / 2) + w * m = (q : ℤ) then (if Even m then (1 : ℤ) else -1) else 0 := by
    dsimp only [thetaShift]; rw [PowerSeries.coeff_mk]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) hB) fun m _ hnot => ?_
    have hgt : (q : ℤ) + |sh| + |0| + |w| + 5 < |m| := by
      rw [abs_zero]; rw [Finset.mem_Icc] at hnot; rcases le_or_gt 0 m with hm | hm
      · rw [abs_of_nonneg hm]; omega
      · rw [abs_of_neg hm]; omega
    have hlt := pent_quad_bound sh 0 w m q hgt
    rw [if_neg (by linarith)]
  have alSShift_neg (sh s w : ℤ) (hs : s = 0 ∨ ¬((5 : ℤ) ∣ s)) :
      alSShift sh (-s) w = -alSShift (sh + s) s (-w) := by
    ext q; rw [map_neg]
    let B : ℤ := (q : ℤ) + |sh| + |sh + s| + |s| + |w| + 5
    rw [alSShift_coeff_eq_sum sh (-s) w q B (by dsimp [B]; rw [abs_neg]; linarith [abs_nonneg (sh + s)]),
      alSShift_coeff_eq_sum (sh + s) s (-w) q B (by dsimp [B]; rw [abs_neg]; linarith [abs_nonneg sh]),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun m _ => -m) (fun m hm => ?_) (fun _ _ _ _ h => neg_inj.1 h)
      (fun m hm => ⟨-m, ?_, neg_neg m⟩) (fun m _ => ?_)
    · rw [Finset.mem_Icc] at hm ⊢; omega
    · rw [Finset.mem_Icc] at hm ⊢; omega
    · dsimp only [alTermS]
      have hneg_zero : (-s = 0 ∧ m = 0) ↔ (s = 0 ∧ -m = 0) := by omega
      have hpent : (-m) * (3 * (-m) + 1) / 2 = m * (3 * m + 1) / 2 - m := by
        have h1 := two_mul_pent_div m
        have h2 := two_mul_pent_div (-m)
        have : (-m) * (3 * (-m) + 1) = m * (3 * m + 1) - 2 * m := by ring
        omega
      have hev : Even (-m) ↔ Even m := even_neg
      have hbd : sh + s + 5 * ((-m) * (3 * (-m) + 1) / 2) + (-w) * (-m) =
          sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s) := by rw [hpent]; ring
      by_cases h0 : -s = 0 ∧ m = 0
      · rw [if_pos h0, if_pos (hneg_zero.1 h0), neg_zero]
      · rw [if_neg h0, if_neg (mt hneg_zero.2 h0)]
        have hne : 5 * m + -s ≠ 0 := by
          rcases hs with rfl | hnd
          · omega
          · intro h; exact hnd ⟨m, by omega⟩
        by_cases hpos : 0 < 5 * m + -s
        · have hneg : ¬(0 < 5 * -m + s) := by omega
          rw [if_pos hpos, if_neg hneg]
          have hpd : -(5 * -m + s) = 5 * m + -s := by omega
          rw [hpd, hbd]
          have hiff : (sh + 5 * (m * (3 * m + 1) / 2) + w * m ≤ (q : ℤ) ∧
              5 * m + -s ∣ (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m)) ↔
              (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s) + (5 * m + -s) ≤ (q : ℤ) ∧
              5 * m + -s ∣ (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s))) := by
            constructor <;> rintro ⟨hl, hd⟩
            · refine ⟨by linarith, ?_⟩
              rw [show (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s)) =
                ((q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m)) + (5 * m + -s) by ring]
              exact dvd_add hd dvd_rfl
            · refine ⟨by linarith, ?_⟩
              have := dvd_sub hd (dvd_refl (5 * m + -s))
              rwa [show (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s)) - (5 * m + -s) =
                (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m) by ring] at this
          by_cases hc : sh + 5 * (m * (3 * m + 1) / 2) + w * m ≤ (q : ℤ) ∧
              5 * m + -s ∣ (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m)
          · rw [if_pos hc, if_pos (hiff.1 hc)]
            by_cases he : Even m <;> simp [he, hev]
          · rw [if_neg hc, if_neg (mt hiff.2 hc), neg_zero]
        · have hpos' : 0 < 5 * -m + s := by omega
          rw [if_neg hpos, if_pos hpos']
          have hpd : -(5 * m + -s) = 5 * -m + s := by omega
          rw [hpd, hbd]
          have hiff : (sh + 5 * (m * (3 * m + 1) / 2) + w * m + (5 * -m + s) ≤ (q : ℤ) ∧
              5 * -m + s ∣ (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m)) ↔
              (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s) ≤ (q : ℤ) ∧
              5 * -m + s ∣ (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s))) := by
            constructor <;> rintro ⟨hl, hd⟩
            · refine ⟨by linarith, ?_⟩
              rw [show (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s)) =
                ((q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m)) - (5 * -m + s) by ring]
              exact dvd_sub hd dvd_rfl
            · refine ⟨by linarith, ?_⟩
              have := dvd_add hd (dvd_refl (5 * -m + s))
              rwa [show (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s)) + (5 * -m + s) =
                (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m) by ring] at this
          by_cases hc : sh + 5 * (m * (3 * m + 1) / 2) + w * m + (5 * -m + s) ≤ (q : ℤ) ∧
              5 * -m + s ∣ (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m)
          · rw [if_pos hc, if_pos (hiff.1 hc)]
            by_cases he : Even m <;> simp [he, hev]
          · rw [if_neg hc, if_neg (mt hiff.2 hc), neg_zero]
  have aldSShift_neg (sh s w : ℤ) :
      aldSShift sh (-s) w = aldSShift sh s (-5 - w) := by
    ext q
    let B : ℤ := (q : ℤ) + |sh| + |s| + |w| + |-5 - w| + 5
    rw [aldSShift_coeff_eq_sum sh (-s) w q B (by dsimp [B]; rw [abs_neg]; linarith [abs_nonneg (-5 - w)]),
      aldSShift_coeff_eq_sum sh s (-5 - w) q B (by dsimp [B]; linarith [abs_nonneg w])]
    refine Finset.sum_bij (fun m _ => -m) (fun m hm => ?_) (fun _ _ _ _ h => neg_inj.1 h)
      (fun m hm => ⟨-m, ?_, neg_neg m⟩) (fun m _ => ?_)
    · rw [Finset.mem_Icc] at hm ⊢; omega
    · rw [Finset.mem_Icc] at hm ⊢; omega
    · dsimp only [alTermdS]
      have hneg_zero : (-s = 0 ∧ m = 0) ↔ (s = 0 ∧ -m = 0) := by omega
      have hpent : (-m) * (3 * (-m) + 1) / 2 = m * (3 * m + 1) / 2 - m := by
        have h1 := two_mul_pent_div m; have h2 := two_mul_pent_div (-m)
        have : (-m) * (3 * (-m) + 1) = m * (3 * m + 1) - 2 * m := by ring
        omega
      have hbd : sh + 5 * ((-m) * (3 * (-m) + 1) / 2) + (-5 - w) * (-m) =
          sh + 5 * (m * (3 * m + 1) / 2) + w * m := by rw [hpent]; ring
      have habs : |5 * -m + s| = |5 * m + -s| := by
        rw [show 5 * -m + s = -(5 * m + -s) by ring, abs_neg]
      have hev : Even (-m) ↔ Even m := even_neg
      simp only [hneg_zero, hbd, habs, hev]
  have alSShift_sub_shift (sh s w : ℤ) (hs : s ≠ 0) (hs5 : ¬((5 : ℤ) ∣ s)) :
      alSShift sh s w - alSShift (sh + s) s (w + 5) = thetaShift sh w := by
    ext q; rw [map_sub]
    let B : ℤ := (q : ℤ) + |sh| + |sh + s| + |s| + |w| + |w + 5| + 5
    rw [alSShift_coeff_eq_sum sh s w q B (by dsimp [B]; linarith [abs_nonneg (sh + s), abs_nonneg (w + 5)]),
      alSShift_coeff_eq_sum (sh + s) s (w + 5) q B (by dsimp [B]; linarith [abs_nonneg sh, abs_nonneg w]),
      thetaShift_coeff_eq_sum sh w q B (by dsimp [B]; linarith [abs_nonneg (sh + s), abs_nonneg s, abs_nonneg (w + 5)]),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [alTermS]
    have hns : ¬(s = 0 ∧ m = 0) := fun h => hs h.1
    rw [if_neg hns, if_neg hns]
    have hd_ne : 5 * m + s ≠ 0 := fun h => hs5 ⟨-m, by omega⟩
    have hb2 : sh + s + 5 * (m * (3 * m + 1) / 2) + (w + 5) * m =
        (sh + 5 * (m * (3 * m + 1) / 2) + w * m) + (5 * m + s) := by ring
    set b := sh + 5 * (m * (3 * m + 1) / 2) + w * m
    set d := 5 * m + s
    set sgn : ℤ := if Even m then 1 else -1
    rw [hb2]
    by_cases hpos : 0 < d
    · rw [if_pos hpos, if_pos hpos]
      have hdvd_iff : d ∣ ((q : ℤ) - (b + d)) ↔ d ∣ ((q : ℤ) - b) := by
        rw [show (q : ℤ) - (b + d) = ((q : ℤ) - b) - d by ring]; exact dvd_sub_self_right
      by_cases hq : b = (q : ℤ)
      · rw [if_pos hq, if_pos ⟨le_of_eq hq, by rw [hq, sub_self]; exact dvd_zero d⟩,
          if_neg (fun h => by linarith [h.1]), sub_zero]
      · rw [if_neg hq]
        by_cases hc : b ≤ (q : ℤ) ∧ d ∣ ((q : ℤ) - b)
        · have hle2 : b + d ≤ (q : ℤ) := by
            rcases hc.2 with ⟨k, hk⟩
            have hlt : b < (q : ℤ) := lt_of_le_of_ne hc.1 hq
            have hk1 : 1 ≤ k := by
              by_contra h
              have : k ≤ 0 := by omega
              nlinarith
            nlinarith
          rw [if_pos hc, if_pos ⟨hle2, hdvd_iff.2 hc.2⟩, sub_self]
        · rw [if_neg hc, if_neg (fun h => hc ⟨by linarith [h.1], hdvd_iff.1 h.2⟩), sub_self]
    · have hneg : d < 0 := by omega
      rw [if_neg hpos, if_neg hpos]
      have hdvd_iff : -d ∣ ((q : ℤ) - (b + d)) ↔ -d ∣ ((q : ℤ) - b) := by
        rw [show (q : ℤ) - (b + d) = ((q : ℤ) - b) + (-d) by ring]; exact dvd_add_self_right
      have hbd : b + d + -d = b := by ring
      rw [hbd]
      by_cases hq : b = (q : ℤ)
      · rw [if_pos hq, if_neg (fun h => by linarith [h.1]),
          if_pos ⟨le_of_eq hq, by rw [hq, show (q : ℤ) - ((q : ℤ) + d) = -d by ring]⟩]; ring
      · rw [if_neg hq]
        by_cases hc : b ≤ (q : ℤ) ∧ -d ∣ ((q : ℤ) - b)
        · have hle1 : b + -d ≤ (q : ℤ) := by
            rcases hc.2 with ⟨k, hk⟩
            have hlt : b < (q : ℤ) := lt_of_le_of_ne hc.1 hq
            have hk1 : 1 ≤ k := by
              by_contra h
              have : k ≤ 0 := by omega
              nlinarith
            nlinarith
          rw [if_pos ⟨hle1, hc.2⟩, if_pos ⟨hc.1, hdvd_iff.2 hc.2⟩, sub_self]
        · rw [if_neg (fun h => hc ⟨by linarith [h.1], h.2⟩), if_neg (fun h => hc ⟨h.1, hdvd_iff.1 h.2⟩), sub_self]
  have alS0_sub_shift (w : ℤ) :
      alS 0 w - alS 0 (w + 5) = thetaShift 0 w - 1 := by
    ext q; rw [map_sub, map_sub, PowerSeries.coeff_one]
    let B : ℤ := (q : ℤ) + |w| + |w + 5| + 5
    dsimp only [alS]; rw [alSShift_coeff_eq_sum 0 0 w q B (by dsimp [B]; simp only [abs_zero]; linarith [abs_nonneg (w + 5)]),
      alSShift_coeff_eq_sum 0 0 (w + 5) q B (by dsimp [B]; simp only [abs_zero]; linarith [abs_nonneg w]),
      thetaShift_coeff_eq_sum 0 w q B (by dsimp [B]; simp only [abs_zero]; linarith [abs_nonneg (w + 5)]),
      ← Finset.sum_sub_distrib]
    have h0in : (0 : ℤ) ∈ Finset.Icc (-B) B := Finset.mem_Icc.2 ⟨by dsimp [B]; linarith [abs_nonneg w, abs_nonneg (w + 5)],
      by dsimp [B]; linarith [abs_nonneg w, abs_nonneg (w + 5)]⟩
    have hsplit : ∀ f : ℤ → ℤ, ∑ m ∈ Finset.Icc (-B) B, f m = f 0 + ∑ m ∈ (Finset.Icc (-B) B).erase 0, f m :=
      fun f => (Finset.add_sum_erase _ _ h0in).symm
    rw [hsplit, hsplit]
    have h0L : alTermS 0 0 w 0 q - alTermS 0 0 (w + 5) 0 q = 0 := by simp [alTermS]
    have h0R : (if 0 + 5 * ((0 : ℤ) * (3 * 0 + 1) / 2) + w * 0 = (q : ℤ) then (if Even (0 : ℤ) then (1 : ℤ) else -1) else 0) =
        if q = 0 then 1 else 0 := by
      simp only [mul_zero, zero_mul, Int.zero_ediv, add_zero, Even.zero, ↓reduceIte, eq_comm, Int.natCast_eq_zero]
    rw [h0L, zero_add, h0R, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := (Finset.mem_erase.1 hm).1
    dsimp only [alTermS]
    have hns : ¬((0 : ℤ) = 0 ∧ m = 0) := fun h => hm0 h.2
    rw [if_neg hns, if_neg hns]
    have hb2 : 0 + 5 * (m * (3 * m + 1) / 2) + (w + 5) * m =
        (0 + 5 * (m * (3 * m + 1) / 2) + w * m) + (5 * m + 0) := by ring
    set b := 0 + 5 * (m * (3 * m + 1) / 2) + w * m
    set d := 5 * m + 0
    set sgn : ℤ := if Even m then 1 else -1
    rw [hb2]
    by_cases hpos : 0 < d
    · rw [if_pos hpos, if_pos hpos]
      have hdvd_iff : d ∣ ((q : ℤ) - (b + d)) ↔ d ∣ ((q : ℤ) - b) := by
        rw [show (q : ℤ) - (b + d) = ((q : ℤ) - b) - d by ring]; exact dvd_sub_self_right
      by_cases hq : b = (q : ℤ)
      · rw [if_pos hq, if_pos ⟨le_of_eq hq, by rw [hq, sub_self]; exact dvd_zero d⟩,
          if_neg (fun h => by linarith [h.1]), sub_zero]
      · rw [if_neg hq]
        by_cases hc : b ≤ (q : ℤ) ∧ d ∣ ((q : ℤ) - b)
        · have hle2 : b + d ≤ (q : ℤ) := by
            rcases hc.2 with ⟨k, hk⟩
            have hlt : b < (q : ℤ) := lt_of_le_of_ne hc.1 hq
            have : 1 ≤ k := by
              by_contra h
              have : k ≤ 0 := by omega
              nlinarith
            nlinarith
          rw [if_pos hc, if_pos ⟨hle2, hdvd_iff.2 hc.2⟩, sub_self]
        · rw [if_neg hc, if_neg (fun h => hc ⟨by linarith [h.1], hdvd_iff.1 h.2⟩), sub_self]
    · have hneg : d < 0 := by omega
      rw [if_neg hpos, if_neg hpos]
      have hdvd_iff : -d ∣ ((q : ℤ) - (b + d)) ↔ -d ∣ ((q : ℤ) - b) := by
        rw [show (q : ℤ) - (b + d) = ((q : ℤ) - b) + (-d) by ring]; exact dvd_add_self_right
      have hbd : b + d + -d = b := by ring
      rw [hbd]
      by_cases hq : b = (q : ℤ)
      · rw [if_pos hq, if_neg (fun h => by linarith [h.1]),
          if_pos ⟨le_of_eq hq, by rw [hq, show (q : ℤ) - ((q : ℤ) + d) = -d by ring]⟩]; ring
      · rw [if_neg hq]
        by_cases hc : b ≤ (q : ℤ) ∧ -d ∣ ((q : ℤ) - b)
        · have hle1 : b + -d ≤ (q : ℤ) := by
            rcases hc.2 with ⟨k, hk⟩
            have hlt : b < (q : ℤ) := lt_of_le_of_ne hc.1 hq
            have : 1 ≤ k := by
              by_contra h
              have : k ≤ 0 := by omega
              nlinarith
            nlinarith
          rw [if_pos ⟨hle1, hc.2⟩, if_pos ⟨hc.1, hdvd_iff.2 hc.2⟩, sub_self]
        · rw [if_neg (fun h => hc ⟨by linarith [h.1], h.2⟩), if_neg (fun h => hc ⟨h.1, hdvd_iff.1 h.2⟩), sub_self]
  have aldSShift_sub_shift (sh s w : ℤ) (hs : s = 0 ∨ ¬((5 : ℤ) ∣ s)) :
      aldSShift sh s w - aldSShift (sh + s) s (w + 5) = alSShift (sh + s) s (w + 5) := by
    ext q; rw [map_sub]
    let B : ℤ := (q : ℤ) + |sh| + |sh + s| + |s| + |w| + |w + 5| + 5
    rw [aldSShift_coeff_eq_sum sh s w q B (by dsimp [B]; linarith [abs_nonneg (sh + s), abs_nonneg (w + 5)]),
      aldSShift_coeff_eq_sum (sh + s) s (w + 5) q B (by dsimp [B]; linarith [abs_nonneg sh, abs_nonneg w]),
      alSShift_coeff_eq_sum (sh + s) s (w + 5) q B (by dsimp [B]; linarith [abs_nonneg sh, abs_nonneg w]),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [alTermdS, alTermS]
    by_cases h0 : s = 0 ∧ m = 0
    · rw [if_pos h0, if_pos h0, if_pos h0, sub_self]
    · rw [if_neg h0, if_neg h0, if_neg h0]
      have hd_ne : 5 * m + s ≠ 0 := by
        rcases hs with rfl | hnd
        · omega
        · intro h; exact hnd ⟨-m, by omega⟩
      have habs_ne : |5 * m + s| ≠ 0 := abs_ne_zero.2 hd_ne
      rw [if_neg habs_ne, if_neg habs_ne]
      have hb2 : sh + s + 5 * (m * (3 * m + 1) / 2) + (w + 5) * m =
          (sh + 5 * (m * (3 * m + 1) / 2) + w * m) + (5 * m + s) := by ring
      set b := sh + 5 * (m * (3 * m + 1) / 2) + w * m
      set d := 5 * m + s
      set sgn : ℤ := if Even m then 1 else -1
      rw [hb2]
      by_cases hpos : 0 < d
      · rw [if_pos hpos, abs_of_pos hpos]
        have hdvd_iff : d ∣ ((q : ℤ) - (b + d)) ↔ d ∣ ((q : ℤ) - b) := by
          rw [show (q : ℤ) - (b + d) = ((q : ℤ) - b) - d by ring]; exact dvd_sub_self_right
        by_cases hc : b + d ≤ (q : ℤ) ∧ d ∣ ((q : ℤ) - (b + d))
        · rw [if_pos ⟨hc.1, hdvd_iff.1 hc.2⟩, if_pos hc]
          by_cases hc2 : b + d + d ≤ (q : ℤ)
          · rw [if_pos ⟨hc2, hc.2⟩]
            have hdiv : ((q : ℤ) - b) / d = ((q : ℤ) - (b + d)) / d + 1 := by
              rw [show (q : ℤ) - b = ((q : ℤ) - (b + d)) + d by ring, Int.add_ediv_of_dvd_right dvd_rfl,
                Int.ediv_self hd_ne]
            rw [hdiv]; ring
          · rw [if_neg (fun h => hc2 h.1), sub_zero]
            rcases hc.2 with ⟨k, hk⟩
            have hlt : (q : ℤ) - (b + d) < d := by omega
            have hnn : 0 ≤ (q : ℤ) - (b + d) := by omega
            have hk0 : k = 0 := by
              have hk_le : k ≤ 0 := by
                by_contra h
                have : 1 ≤ k := by omega
                nlinarith
              have hk_ge : 0 ≤ k := by
                by_contra h
                have : k ≤ -1 := by omega
                nlinarith
              omega
            have hdiv1 : ((q : ℤ) - b) / d = 1 := by
              rw [hk0, mul_zero] at hk
              rw [show (q : ℤ) - b = d by linarith, Int.ediv_self hd_ne]
            rw [hdiv1, mul_one]
        · rw [if_neg (fun h => hc ⟨h.1, hdvd_iff.2 h.2⟩), if_neg (fun h => hc ⟨by linarith [h.1], h.2⟩),
            if_neg hc, sub_self]
      · have hneg : d < 0 := by omega
        rw [if_neg hpos, abs_of_neg hneg]
        have hdvd_iff : -d ∣ ((q : ℤ) - (b + d)) ↔ -d ∣ ((q : ℤ) - b) := by
          rw [show (q : ℤ) - (b + d) = ((q : ℤ) - b) + (-d) by ring]; exact dvd_add_self_right
        have hbd : b + d + -d = b := by ring
        rw [hbd]
        by_cases hc : b ≤ (q : ℤ) ∧ -d ∣ ((q : ℤ) - (b + d))
        · rw [if_pos hc, if_pos hc]
          by_cases hq : b = (q : ℤ)
          · rw [if_neg (fun h => by linarith [h.1])]
            have hdiv1 : ((q : ℤ) - (b + d)) / -d = 1 := by
              rw [show (q : ℤ) - (b + d) = -d by linarith, Int.ediv_self (by omega)]
            rw [hdiv1]; ring
          · have hle1 : b + -d ≤ (q : ℤ) := by
              rcases hdvd_iff.1 hc.2 with ⟨k, hk⟩
              have hlt : b < (q : ℤ) := lt_of_le_of_ne hc.1 hq
              have hk1 : 1 ≤ k := by
                by_contra h
                have : k ≤ 0 := by omega
                nlinarith
              nlinarith
            rw [if_pos ⟨hle1, hdvd_iff.1 hc.2⟩]
            have hdiv : ((q : ℤ) - (b + d)) / -d = ((q : ℤ) - b) / -d + 1 := by
              rw [show (q : ℤ) - (b + d) = ((q : ℤ) - b) + -d by ring, Int.add_ediv_of_dvd_right dvd_rfl,
                Int.ediv_self (by omega)]
            rw [hdiv]; ring
        · rw [if_neg (fun h => hc ⟨by linarith [h.1], hdvd_iff.2 h.2⟩), if_neg hc, if_neg hc, sub_self]
  have X_pow_mul_alSShift (k : ℕ) (sh s w : ℤ)
      (hnn : ∀ m : ℤ, ¬(s = 0 ∧ m = 0) →
        (0 < 5 * m + s → 0 ≤ sh + 5 * (m * (3 * m + 1) / 2) + w * m) ∧
        (¬(0 < 5 * m + s) → 0 ≤ sh + 5 * (m * (3 * m + 1) / 2) + w * m + -(5 * m + s))) :
      PowerSeries.X ^ k * alSShift sh s w = alSShift (sh + k) s w := by
    ext q
    rw [PowerSeries.coeff_X_pow_mul']
    let B : ℤ := (q : ℤ) + |sh| + |sh + k| + |s| + |w| + 5
    rw [alSShift_coeff_eq_sum (sh + k) s w q B (by dsimp [B]; linarith [abs_nonneg sh])]
    by_cases hle : k ≤ q
    · rw [if_pos hle, alSShift_coeff_eq_sum sh s w (q - k) B (by dsimp [B]; linarith [abs_nonneg (sh + k), show ((q - k : ℕ) : ℤ) ≤ (q : ℤ) by omega])]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [alTermS]
      have hqsub : ((q - k : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) := by omega
      rw [hqsub]
      have hsub : (q : ℤ) - (sh + k + 5 * (m * (3 * m + 1) / 2) + w * m) =
          (q : ℤ) - (k : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m) := by ring
      have hle1 : sh + 5 * (m * (3 * m + 1) / 2) + w * m ≤ (q : ℤ) - (k : ℤ) ↔
          sh + k + 5 * (m * (3 * m + 1) / 2) + w * m ≤ (q : ℤ) := by omega
      have hle2 : sh + 5 * (m * (3 * m + 1) / 2) + w * m + -(5 * m + s) ≤ (q : ℤ) - (k : ℤ) ↔
          sh + k + 5 * (m * (3 * m + 1) / 2) + w * m + -(5 * m + s) ≤ (q : ℤ) := by omega
      simp only [hsub, hle1, hle2]
    · rw [if_neg hle]; symm
      refine Finset.sum_eq_zero fun m _ => ?_
      dsimp only [alTermS]
      by_cases h0 : s = 0 ∧ m = 0
      · rw [if_pos h0]
      · rw [if_neg h0]
        have ⟨hp, hn⟩ := hnn m h0
        by_cases hpos : 0 < 5 * m + s
        · rw [if_pos hpos, if_neg (fun h => by linarith [hp hpos, h.1])]
        · rw [if_neg hpos, if_neg (fun h => by linarith [hn hpos, h.1])]
  have X_pow_mul_aldSShift (k : ℕ) (sh s w : ℤ)
      (hnn : ∀ m : ℤ, ¬(s = 0 ∧ m = 0) →
        0 ≤ sh + 5 * (m * (3 * m + 1) / 2) + w * m + |5 * m + s|) :
      PowerSeries.X ^ k * aldSShift sh s w = aldSShift (sh + k) s w := by
    ext q
    rw [PowerSeries.coeff_X_pow_mul']
    let B : ℤ := (q : ℤ) + |sh| + |sh + k| + |s| + |w| + 5
    rw [aldSShift_coeff_eq_sum (sh + k) s w q B (by dsimp [B]; linarith [abs_nonneg sh])]
    by_cases hle : k ≤ q
    · rw [if_pos hle, aldSShift_coeff_eq_sum sh s w (q - k) B (by dsimp [B]; linarith [abs_nonneg (sh + k), show ((q - k : ℕ) : ℤ) ≤ (q : ℤ) by omega])]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [alTermdS]
      have hqsub : ((q - k : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) := by omega
      rw [hqsub]
      have hsub : (q : ℤ) - (sh + k + 5 * (m * (3 * m + 1) / 2) + w * m) =
          (q : ℤ) - (k : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m) := by ring
      have hle1 : sh + 5 * (m * (3 * m + 1) / 2) + w * m + |5 * m + s| ≤ (q : ℤ) - (k : ℤ) ↔
          sh + k + 5 * (m * (3 * m + 1) / 2) + w * m + |5 * m + s| ≤ (q : ℤ) := by omega
      simp only [hsub, hle1]
    · rw [if_neg hle]; symm
      refine Finset.sum_eq_zero fun m _ => ?_
      dsimp only [alTermdS]
      by_cases h0 : s = 0 ∧ m = 0
      · rw [if_pos h0]
      · rw [if_neg h0]
        by_cases h1 : |5 * m + s| = 0
        · rw [if_pos h1]
        · rw [if_neg h1, if_neg (fun h => by linarith [hnn m h0, h.1])]
  have thetaShift_symm (sh w : ℤ) : thetaShift sh w = thetaShift sh (-5 - w) := by
    ext q
    let B : ℤ := (q : ℤ) + |sh| + |w| + |-5 - w| + 5
    rw [thetaShift_coeff_eq_sum sh w q B (by dsimp [B]; linarith [abs_nonneg (-5 - w)]),
      thetaShift_coeff_eq_sum sh (-5 - w) q B (by dsimp [B]; linarith [abs_nonneg w])]
    refine Finset.sum_bij (fun m _ => -m) (fun m hm => Finset.mem_Icc.2 (by rw [Finset.mem_Icc] at hm; omega))
      (fun _ _ _ _ h => neg_inj.1 h)
      (fun m hm => ⟨-m, Finset.mem_Icc.2 (by rw [Finset.mem_Icc] at hm; omega), neg_neg m⟩) (fun m _ => ?_)
    have hpent : (-m) * (3 * (-m) + 1) / 2 = m * (3 * m + 1) / 2 - m := by
      have h1 := two_mul_pent_div m; have h2 := two_mul_pent_div (-m)
      have : (-m) * (3 * (-m) + 1) = m * (3 * m + 1) - 2 * m := by ring
      omega
    have he : sh + 5 * ((-m) * (3 * (-m) + 1) / 2) + (-5 - w) * (-m) = sh + 5 * (m * (3 * m + 1) / 2) + w * m := by
      rw [hpent]; ring
    have hev : Even (-m) ↔ Even m := even_neg
    simp only [he, hev]
  have thetaShift_five (sh : ℤ) : thetaShift sh 5 = 0 := by
    ext q; rw [map_zero]
    let B : ℤ := (q : ℤ) + |sh| + 15
    rw [thetaShift_coeff_eq_sum sh 5 q B (by dsimp [B]; norm_num; linarith)]
    have hneg : ∑ m ∈ Finset.Icc (-B) B,
        (if sh + 5 * (m * (3 * m + 1) / 2) + 5 * m = (q : ℤ) then (if Even m then (1 : ℤ) else -1) else 0) =
        -(∑ m ∈ Finset.Icc (-B) B,
        (if sh + 5 * (m * (3 * m + 1) / 2) + 5 * m = (q : ℤ) then (if Even m then (1 : ℤ) else -1) else 0)) := by
      rw [← Finset.sum_neg_distrib]
      have hB1 : ∑ m ∈ Finset.Icc (-B) B,
            (if sh + 5 * (m * (3 * m + 1) / 2) + 5 * m = (q : ℤ) then (if Even m then (1 : ℤ) else -1) else 0) =
          ∑ m ∈ Finset.Icc (-B - 1) B,
            (if sh + 5 * (m * (3 * m + 1) / 2) + 5 * m = (q : ℤ) then (if Even m then (1 : ℤ) else -1) else 0) := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : -B - 1 ≤ -B)) fun m hm hnot => ?_
        rw [Finset.mem_Icc] at hm hnot
        have hm_eq : m = -B - 1 := by omega
        rw [hm_eq]; refine if_neg (ne_of_gt ?_)
        have hB0 : 0 ≤ B := by dsimp [B]; linarith [abs_nonneg sh]
        exact pent_quad_bound sh 0 5 (-B - 1) q (by
          have hab : |-B - 1| = B + 1 := by rw [abs_of_neg (by omega)]; ring
          rw [hab]; dsimp [B]; norm_num; linarith)
      have hB2 : ∑ m ∈ Finset.Icc (-B) B,
            -(if sh + 5 * (m * (3 * m + 1) / 2) + 5 * m = (q : ℤ) then (if Even m then (1 : ℤ) else -1) else 0) =
          ∑ m ∈ Finset.Icc (-B - 1) B,
            -(if sh + 5 * (m * (3 * m + 1) / 2) + 5 * m = (q : ℤ) then (if Even m then (1 : ℤ) else -1) else 0) := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : -B - 1 ≤ -B)) fun m hm hnot => ?_
        rw [Finset.mem_Icc] at hm hnot
        have hm_eq : m = -B - 1 := by omega
        rw [hm_eq, neg_eq_zero]; refine if_neg (ne_of_gt ?_)
        have hB0 : 0 ≤ B := by dsimp [B]; linarith [abs_nonneg sh]
        exact pent_quad_bound sh 0 5 (-B - 1) q (by
          have hab : |-B - 1| = B + 1 := by rw [abs_of_neg (by omega)]; ring
          rw [hab]; dsimp [B]; norm_num; linarith)
      rw [hB1, hB2]
      refine Finset.sum_bij (fun m _ => -1 - m) (fun m hm => Finset.mem_Icc.2 (by rw [Finset.mem_Icc] at hm; omega))
        (fun _ _ _ _ h => by omega)
        (fun m hm => ⟨-1 - m, Finset.mem_Icc.2 (by rw [Finset.mem_Icc] at hm; omega), by ring⟩) (fun m _ => ?_)
      have hpent : (-1 - m) * (3 * (-1 - m) + 1) / 2 + (-1 - m) = m * (3 * m + 1) / 2 + m := by
        have h1 := two_mul_pent_div m; have h2 := two_mul_pent_div (-1 - m)
        have : (-1 - m) * (3 * (-1 - m) + 1) + 2 * (-1 - m) = m * (3 * m + 1) + 2 * m := by ring
        omega
      have he : sh + 5 * ((-1 - m) * (3 * (-1 - m) + 1) / 2) + 5 * (-1 - m) = sh + 5 * (m * (3 * m + 1) / 2) + 5 * m := by
        linarith
      have hev : Even (-1 - m) ↔ ¬Even m := by
        rcases Int.even_or_odd m with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · have h1 : Even (u + u) := ⟨u, rfl⟩
          have h2 : ¬Even (-1 - (u + u)) := by rintro ⟨t, ht⟩; omega
          simp [h1, h2]
        · have h1 : ¬Even (2 * u + 1) := by rintro ⟨t, ht⟩; omega
          have h2 : Even (-1 - (2 * u + 1)) := ⟨-u - 1, by ring⟩
          simp [h1, h2]
      rw [he]; by_cases h : sh + 5 * (m * (3 * m + 1) / 2) + 5 * m = (q : ℤ)
      · rw [if_pos h, if_pos h]; by_cases hm : Even m <;> simp [hm, hev]
      · rw [if_neg h, if_neg h, neg_zero]
    omega
  have X_pow_mul_thetaShift (k : ℕ) (sh w : ℤ)
      (hnn : ∀ m : ℤ, 0 ≤ sh + 5 * (m * (3 * m + 1) / 2) + w * m) :
      PowerSeries.X ^ k * thetaShift sh w = thetaShift (sh + (k : ℤ)) w := by
    ext q; rw [PowerSeries.coeff_X_pow_mul']
    let B : ℤ := (q : ℤ) + |sh| + |sh + (k : ℤ)| + |w| + 5
    by_cases hkq : k ≤ q
    · rw [if_pos hkq, thetaShift_coeff_eq_sum sh w (q - k) B (by dsimp [B]; linarith [abs_nonneg (sh + (k : ℤ)), show ((q - k : ℕ) : ℤ) ≤ (q : ℤ) by omega]),
        thetaShift_coeff_eq_sum (sh + (k : ℤ)) w q B (by dsimp [B]; linarith [abs_nonneg sh])]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hiff : sh + 5 * (m * (3 * m + 1) / 2) + w * m = ((q - k : ℕ) : ℤ) ↔
          sh + (k : ℤ) + 5 * (m * (3 * m + 1) / 2) + w * m = (q : ℤ) := by omega
      simp only [hiff]
    · rw [if_neg hkq, thetaShift_coeff_eq_sum (sh + (k : ℤ)) w q B (by dsimp [B]; linarith [abs_nonneg sh])]
      symm; refine Finset.sum_eq_zero fun m _ => if_neg (by have := hnn m; omega)
  have al_nonneg_cond' (s w : ℤ) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hw_lo : -5 ≤ w) (hw_hi : w ≤ 10 - s) :
      (∀ m : ℤ, ¬(s = 0 ∧ m = 0) →
        (0 < 5 * m + s → 0 ≤ 0 + 5 * (m * (3 * m + 1) / 2) + w * m) ∧
        (¬(0 < 5 * m + s) → 0 ≤ 0 + 5 * (m * (3 * m + 1) / 2) + w * m + -(5 * m + s))) ∧
      (∀ m : ℤ, ¬(s = 0 ∧ m = 0) →
        0 ≤ 0 + 5 * (m * (3 * m + 1) / 2) + w * m + |5 * m + s|) := by
    have hbase : ∀ m : ℤ, ¬(s = 0 ∧ m = 0) →
        (0 < 5 * m + s → 0 ≤ 5 * (m * (3 * m + 1) / 2) + w * m) ∧
        (¬(0 < 5 * m + s) → 0 ≤ 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m + s)) := fun m h0 => by
      have h2 := two_mul_pent_div m
      constructor
      · intro hpos
        have hm0 : 0 ≤ m := by omega
        rcases eq_or_lt_of_le hm0 with rfl | hm1
        · simp
        · nlinarith
      · intro hneg
        have hm1 : m ≤ -1 := by omega
        rcases eq_or_lt_of_le hm1 with rfl | hm2
        · have : (-1 : ℤ) * (3 * (-1) + 1) / 2 = 1 := by norm_num
          rw [this]; omega
        · nlinarith
    refine ⟨fun m h0 => ?_, fun m h0 => ?_⟩
    · have ⟨h1, h2⟩ := hbase m h0
      exact ⟨fun hp => by linarith [h1 hp], fun hn => by linarith [h2 hn]⟩
    · have ⟨h1, h2⟩ := hbase m h0
      by_cases hp : 0 < 5 * m + s
      · rw [abs_of_pos hp]; linarith [h1 hp]
      · rw [abs_of_nonpos (by omega)]; linarith [h2 hp]
  have alSShift_pos_eq (k : ℕ) (s w : ℤ) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hw_lo : -5 ≤ w) (hw_hi : w ≤ 10 - s) :
      alSShift (k : ℤ) s w = PowerSeries.X ^ k * alS s w := by
    dsimp only [alS]; rw [X_pow_mul_alSShift k 0 s w (al_nonneg_cond' s w hs0 hs2 hw_lo hw_hi).1, zero_add]
  have aldSShift_pos_eq (k : ℕ) (s w : ℤ) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hw_lo : -5 ≤ w) (hw_hi : w ≤ 10 - s) :
      aldSShift (k : ℤ) s w = PowerSeries.X ^ k * aldS s w := by
    dsimp only [aldS]; rw [X_pow_mul_aldSShift k 0 s w (al_nonneg_cond' s w hs0 hs2 hw_lo hw_hi).2, zero_add]
  have thetaShift_pos_eq (k : ℕ) (w : ℤ) (hw_lo : -5 ≤ w) (hw_hi : w ≤ 5) :
      thetaShift (k : ℤ) w = PowerSeries.X ^ k * thetaShift 0 w := by
    rw [X_pow_mul_thetaShift k 0 w (fun m => by
      have h2 := two_mul_pent_div m
      have hcases : m ≤ -2 ∨ m = -1 ∨ m = 0 ∨ 1 ≤ m := by omega
      rcases hcases with h | rfl | rfl | h
      · nlinarith
      · norm_num; omega
      · norm_num
      · nlinarith), zero_add]
  have alS0_zero : alS 0 0 = 0 := by
    have h := alSShift_neg 0 0 0 (Or.inl rfl)
    simp only [neg_zero, add_zero] at h
    exact psZ_nsmul_cancel (by norm_num : (2 : ℤ) ≠ 0) (by
      simp only [map_ofNat, mul_zero]; dsimp only [alS]; linear_combination h)
  have G0_eq_2dS_add_S (w : ℤ) (hw : w = 1 ∨ w = 2) :
      alG0 w = 2 * aldS 0 w + alS 0 w := by
    dsimp only [alG0]
    have h1 : aldS 0 (-w) = aldS 0 (w - 5) := by
      rcases hw with rfl | rfl
      · have h := aldSShift_neg 0 0 (-1); dsimp only [aldS]; norm_num at h ⊢; exact h
      · have h := aldSShift_neg 0 0 (-2); dsimp only [aldS]; norm_num at h ⊢; exact h
    have h2 : aldS 0 (w - 5) - aldS 0 w = alS 0 w := by
      have h := aldSShift_sub_shift 0 0 (w - 5) (Or.inl rfl)
      dsimp only [aldS, alS]; simpa only [add_zero, sub_add_cancel] using h
    linear_combination h1 + h2
  exact ⟨alSShift_neg, aldSShift_neg, alSShift_sub_shift, alS0_sub_shift, aldSShift_sub_shift,
    alSShift_pos_eq, aldSShift_pos_eq, thetaShift_pos_eq, thetaShift_symm, thetaShift_five,
    alS0_zero, G0_eq_2dS_add_S⟩

private lemma theta00_eq_E5 :
    (mk fun q =>
        let B : ℤ := (q : ℤ) + |(0 : ℤ)| + |(0 : ℤ)| + 5
        ∑ m ∈ Icc (-B) B, if (0 : ℤ) + 5 * (m * (3 * m + 1) / 2) + 0 * m = (q : ℤ) then (if Even m then (1 : ℤ) else -1) else 0) =
    (mk fun n => if 5 ∣ n then
        coeff (n / 5) (mk fun m => ∑ k ∈ Icc (-(m : ℤ) - 1) ((m : ℤ) + 1),
          if k * (3 * k - 1) = 2 * (m : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) else 0) := by
  ext q; rw [coeff_mk, coeff_mk]
  by_cases h5 : 5 ∣ q
  · rw [if_pos h5]; rcases h5 with ⟨t, rfl⟩
    rw [Nat.mul_div_cancel_left t (by omega), coeff_mk]
    have hB : ∑ m ∈ Icc (-((5 * t : ℕ) + |(0 : ℤ)| + |(0 : ℤ)| + 5)) ((5 * t : ℕ) + |(0 : ℤ)| + |(0 : ℤ)| + 5),
        (if (0 : ℤ) + 5 * (m * (3 * m + 1) / 2) + 0 * m = ((5 * t : ℕ) : ℤ) then (if Even m then (1 : ℤ) else -1) else 0) =
        ∑ m ∈ Icc (-(t : ℤ) - 1) ((t : ℤ) + 1),
          (if (0 : ℤ) + 5 * (m * (3 * m + 1) / 2) + 0 * m = ((5 * t : ℕ) : ℤ) then (if Even m then (1 : ℤ) else -1) else 0) := by
      symm; refine sum_subset (Icc_subset_Icc (by norm_num; omega) (by norm_num; omega)) fun m _ hnot => ?_
      rw [mem_Icc] at hnot
      have h2 := two_mul_pent_div m
      refine if_neg ?_; intro heq
      have hmt : m * (3 * m + 1) = 2 * (t : ℤ) := by omega
      have : (t : ℤ) + 1 < m ∨ m < -(t : ℤ) - 1 := by omega
      rcases this with hhi | hlo <;> nlinarith
    rw [hB]
    refine sum_bij (fun m _ => -m) (fun m hm => mem_Icc.2 (by rw [mem_Icc] at hm; omega))
      (fun _ _ _ _ h => neg_inj.1 h) (fun k hk => ⟨-k, mem_Icc.2 (by rw [mem_Icc] at hk; omega), neg_neg k⟩) fun m _ => ?_
    have h2 := two_mul_pent_div m
    have hev : Even m ↔ Even (-m) := even_neg.symm
    have hcond : ((0 : ℤ) + 5 * (m * (3 * m + 1) / 2) + 0 * m = ((5 * t : ℕ) : ℤ)) ↔ (-m) * (3 * (-m) - 1) = 2 * (t : ℤ) := by
      have : (-m) * (3 * (-m) - 1) = m * (3 * m + 1) := by ring
      rw [this]; omega
    simp only [hcond, hev]
  · rw [if_neg h5]
    refine sum_eq_zero fun m _ => if_neg ?_
    intro heq; apply h5
    have hdiv : (5 : ℤ) ∣ ((q : ℤ)) := ⟨m * (3 * m + 1) / 2, by linarith⟩
    exact Int.ofNat_dvd.1 hdiv

set_option maxHeartbeats 2400000 in
private lemma rank_eqs_core
    (E5 J1 J2 P1 P2 L1 L2 D0 D1 D2 ER1 ER2 : PowerSeries ℤ)
    (d5 : ℕ → PowerSeries ℤ → PowerSeries ℤ)
    (alSShift aldSShift : ℤ → ℤ → ℤ → PowerSeries ℤ)
    (thetaShift : ℤ → ℤ → PowerSeries ℤ)
    (Jf : ℕ → ℤ → PowerSeries ℤ)
    (Sf : ℕ → ℤ → ℤ → PowerSeries ℤ)
    (hE5u : IsUnit E5) (hP1u : IsUnit P1) (hP2u : IsUnit P2)
    (hEP1 : E5 * P1 = J1) (hEP2 : E5 * P2 = J2)
    (hJ1_eq : Jf 0 1 = J1) (hJ2_eq : Jf 0 2 = J2)
    (htheta00 : thetaShift 0 0 = E5)
    (hshifts :
      let alS : ℤ → ℤ → PowerSeries ℤ := fun s w => alSShift 0 s w
      let aldS : ℤ → ℤ → PowerSeries ℤ := fun s w => aldSShift 0 s w
      let alG0 : ℤ → PowerSeries ℤ := fun w => aldS 0 w + aldS 0 (-w)
      (∀ sh s w : ℤ, (s = 0 ∨ ¬((5 : ℤ) ∣ s)) → alSShift sh (-s) w = -alSShift (sh + s) s (-w)) ∧
      (∀ sh s w : ℤ, aldSShift sh (-s) w = aldSShift sh s (-5 - w)) ∧
      (∀ sh s w : ℤ, s ≠ 0 → ¬((5 : ℤ) ∣ s) →
        alSShift sh s w - alSShift (sh + s) s (w + 5) = thetaShift sh w) ∧
      (∀ w : ℤ, alS 0 w - alS 0 (w + 5) = thetaShift 0 w - 1) ∧
      (∀ sh s w : ℤ, (s = 0 ∨ ¬((5 : ℤ) ∣ s)) →
        aldSShift sh s w - aldSShift (sh + s) s (w + 5) = alSShift (sh + s) s (w + 5)) ∧
      (∀ (k : ℕ) (s w : ℤ), 0 ≤ s → s ≤ 2 → -5 ≤ w → w ≤ 10 - s → alSShift (k : ℤ) s w = PowerSeries.X ^ k * alS s w) ∧
      (∀ (k : ℕ) (s w : ℤ), 0 ≤ s → s ≤ 2 → -5 ≤ w → w ≤ 10 - s → aldSShift (k : ℤ) s w = PowerSeries.X ^ k * aldS s w) ∧
      (∀ (k : ℕ) (w : ℤ), -5 ≤ w → w ≤ 5 → thetaShift (k : ℤ) w = PowerSeries.X ^ k * thetaShift 0 w) ∧
      (∀ sh w : ℤ, thetaShift sh w = thetaShift sh (-5 - w)) ∧
      (∀ sh : ℤ, thetaShift sh 5 = 0) ∧
      (alS 0 0 = 0) ∧
      (∀ w : ℤ, (w = 1 ∨ w = 2) → alG0 w = 2 * aldS 0 w + alS 0 w))
    (hER1 :
      let alS := alSShift 0; let aldS := aldSShift 0
      let alG : ℤ → ℤ → PowerSeries ℤ := fun s w => 2 * aldS s w + alS s w
      let alG0 : ℤ → PowerSeries ℤ := fun w => aldS 0 w + aldS 0 (-w)
      2 * d5 0 ER1 = -(3 * alS 0 1) + 3 * alS 0 2 + 3 * PowerSeries.X * alS 1 4 + 3 * PowerSeries.X ^ 3 * alS 2 8 +
        5 * alG0 2 - 5 * alG0 1 + 5 * PowerSeries.X * alG 1 4 + 5 * PowerSeries.X ^ 3 * alG 2 8 ∧
      2 * d5 1 ER1 = -(3 * PowerSeries.X * alS 1 5) - 5 * PowerSeries.X * alG 1 5 ∧
      2 * d5 2 ER1 = 3 * alS 1 1 - 3 * PowerSeries.X * alS 2 4 - 5 * alG 1 1 + 5 * PowerSeries.X * alG 2 4 ∧
      2 * d5 3 ER1 = -(3 * alS 1 2) - 3 * PowerSeries.X ^ 2 * alS 2 7 + 5 * alG 1 2 - 5 * PowerSeries.X ^ 2 * alG 2 7 ∧
      2 * d5 4 ER1 = 3 * PowerSeries.X * alS 2 5 - 5 * PowerSeries.X * alG 2 5)
    (hER2 :
      let alS := alSShift 0; let aldS := aldSShift 0
      let alG : ℤ → ℤ → PowerSeries ℤ := fun s w => 2 * aldS s w + alS s w
      let alG0 : ℤ → PowerSeries ℤ := fun w => aldS 0 w + aldS 0 (-w)
      2 * d5 0 ER2 = alS 0 1 - PowerSeries.X * alS 1 4 + 5 * alG0 1 - 10 * aldS 0 0 - 5 * PowerSeries.X * alG 1 4 ∧
      2 * d5 1 ER2 = -(10 * PowerSeries.X ^ 2 * alG 2 6) ∧
      2 * d5 2 ER2 = 0 ∧
      2 * d5 3 ER2 = alS 1 2 + PowerSeries.X ^ 2 * alS 2 7 - 5 * alG 1 2 + 5 * PowerSeries.X ^ 2 * alG 2 7 ∧
      2 * d5 4 ER2 = -(PowerSeries.X * alS 2 5) + 5 * PowerSeries.X * alG 2 5 + 10 * alG 1 3)
    (hH2 :
      J1 * J2 * (D1 - D2) = PowerSeries.X * E5 ^ 6 ∧
      (Jf 0 0 = 0 ∧ Jf 1 0 = -(E5 ^ 3) ∧ Jf 2 0 = -(E5 ^ 3)) ∧
      (Jf 1 1 = -(J1 * L1) ∧ Jf 2 1 = J1 * (L1 ^ 2 - D1)) ∧
      (Jf 1 2 = -(J2 * L2) ∧ Jf 2 2 = J2 * (L2 ^ 2 - D2)) ∧
      (Jf 0 (-1) = -J1 ∧ Jf 1 (-1) = -(J1 * (1 + L1)) ∧ Jf 2 (-1) = -(J1 * (1 + 2 * L1 + L1 ^ 2 - D1))) ∧
      (Jf 0 (-2) = -J2 ∧ Jf 1 (-2) = -(J2 * (1 + L2)) ∧ Jf 2 (-2) = -(J2 * (1 + 2 * L2 + L2 ^ 2 - D2))) ∧
      (J1 * (thetaShift 0 (-2) + thetaShift 1 3) = E5 * J2 ∧
       J2 * (thetaShift 0 1 + thetaShift 2 6) = E5 * J1))
    (hH3 :
      let sh : ℤ → ℤ := fun x => if x < 0 then -x else 0
      let jV : ℤ → PowerSeries ℤ := fun d => if d = 1 ∨ d = 4 then Jf 0 1 else if d = 2 ∨ d = 3 then Jf 0 2 else if d = -1 ∨ d = -4 then -Jf 0 1 else -Jf 0 2
      let P01 : ℤ → ℤ → ℤ → Prop := fun a b c =>
        let t0 (x y z : ℤ) := PowerSeries.X ^ (20 + (x - y) - sh x - sh y - sh z - sh (y - z)).toNat * jV (y - z) * Sf 0 x (2 * x - y - z) * Jf 0 y * Jf 0 z
        let t1 (x y z : ℤ) := PowerSeries.X ^ (20 + (x - y) - sh x - sh y - sh z - sh (y - z)).toNat * jV (y - z) * (let u := 2 * x - y - z; Sf 1 x u * Jf 0 y * Jf 0 z + Sf 0 x u * (Jf 1 y * Jf 0 z + Jf 0 y * Jf 1 z))
        t0 a b c + t0 b c a + t0 c a b = -(PowerSeries.X ^ (24 - sh (a - b) - sh (b - c) - sh (c - a)).toNat * E5 ^ 3 * jV (a - b) * jV (b - c) * jV (c - a)) ∧ t1 a b c + t1 b c a + t1 c a b = 0
      let P2 : ℤ → ℤ → Prop := fun b c =>
        let w e d := PowerSeries.X ^ (e - sh b - sh c - sh d).toNat * jV d
        let s := Sf 0 0 (-b - c); let s1 := Sf 1 0 (-b - c); let g a d u := Sf 0 a u * Jf 0 d * Jf 2 0 + 2 * (Sf 1 a u * Jf 0 d + Sf 0 a u * Jf 1 d) * Jf 1 0
        w (20 - b) (b - c) * (Sf 2 0 (-b - c) * Jf 0 b * Jf 0 c + s * (Jf 2 b * Jf 0 c + Jf 0 b * Jf 2 c) + 2 * (s1 * (Jf 1 b * Jf 0 c + Jf 0 b * Jf 1 c) + s * Jf 1 b * Jf 1 c)) +
        w (20 + b - c) c * g b c (2 * b - c) + w (20 + c) (-b) * g c b (2 * c - b) = 0
      P01 1 (-2) (-1) ∧ P01 1 2 (-2) ∧ P01 0 (-2) (-1) ∧ P01 0 2 (-1) ∧ P2 (-2) (-1) ∧ P2 2 (-1) ∧ P2 1 (-1) ∧ P2 2 (-2))
    (hH4 :
      (∀ a u : ℤ, a ≠ 0 → |a| ≤ 2 → |u + 5| ≤ 11 →
        Sf 0 a u = Jf 0 a * alSShift 4 a (u + 5) ∧
        Sf 1 a u = Jf 1 a * alSShift 4 a (u + 5) + Jf 0 a * aldSShift 4 a (u + 5)) ∧
      (∀ u : ℤ, |u + 5| ≤ 11 →
        Sf 0 0 u = PowerSeries.X ^ 4 * E5 ^ 3 ∧
        Sf 1 0 u = -(E5 ^ 3 * alSShift 4 0 (u + 5)) ∧
        Sf 2 0 u = -(2 * PowerSeries.X ^ 4 * E5 ^ 3 * D0 + E5 ^ 3 * alSShift 4 0 (u + 5) + 2 * E5 ^ 3 * aldSShift 4 0 (u + 5)))) :
    P1 * (P2 * (2 * d5 2 ER1) - P1 * (2 * d5 1 ER1)) = -(2 * E5 ^ 2 * P2 * (1 + 5 * L2)) ∧
    P2 * (P1 * (2 * d5 3 ER1) + P2 * (2 * d5 4 ER1)) = 2 * E5 ^ 2 * P1 * (1 + 5 * L1) ∧
    P1 * P2 * (2 * d5 0 ER1) + P2 ^ 2 * (2 * d5 1 ER1) - PowerSeries.X * P1 ^ 2 * (2 * d5 4 ER1) = -(2 * P1 * P2 * L2 * (3 + 10 * L1)) ∧
    2 * d5 2 ER2 = 0 ∧
    ∃ G13 : PowerSeries ℤ,
      P2 * (P1 * (2 * d5 3 ER2) + P2 * (2 * d5 4 ER2)) - 10 * P2 ^ 2 * G13 = -(2 * E5 ^ 2 * P1 * (2 + 5 * L1)) ∧
      P1 * P2 * (2 * d5 0 ER2) - PowerSeries.X * P1 ^ 2 * (2 * d5 4 ER2) + 20 * PowerSeries.X * P1 ^ 2 * G13 =
        5 * PowerSeries.X * E5 ^ 4 - P1 * P2 * (L1 - L2) * (1 + 5 * (L1 - L2)) ∧
      P2 ^ 2 * (2 * d5 1 ER2) = 10 * PowerSeries.X * E5 ^ 4 - 10 * PowerSeries.X * P1 ^ 2 * G13 := by
  let alS : ℤ → ℤ → PowerSeries ℤ := fun s w => alSShift 0 s w
  let aldS : ℤ → ℤ → PowerSeries ℤ := fun s w => aldSShift 0 s w
  let alG : ℤ → ℤ → PowerSeries ℤ := fun s w => 2 * aldS s w + alS s w
  let alG0 : ℤ → PowerSeries ℤ := fun w => aldS 0 w + aldS 0 (-w)
  let shZ : ℤ → ℤ := fun x => if x < 0 then -x else 0
  let pVal : ℤ → PowerSeries ℤ := fun d =>
    if d = 1 ∨ d = 4 then P1
    else if d = 2 ∨ d = 3 then P2
    else if d = -1 ∨ d = -4 then -P1
    else -P2
  let jj : ℕ → ℤ → PowerSeries ℤ := fun r a => Ring.inverse E5 * Jf r a
  let ss : ℕ → ℤ → ℤ → PowerSeries ℤ := fun r a u => Ring.inverse E5 * Sf r a u
  have hEinv : E5 * Ring.inverse E5 = 1 := Ring.mul_inverse_cancel E5 hE5u
  have hEj : ∀ r a, E5 * jj r a = Jf r a := fun r a => by
    dsimp only [jj]; rw [← mul_assoc, hEinv, one_mul]
  have hEs : ∀ r a u, E5 * ss r a u = Sf r a u := fun r a u => by
    dsimp only [ss]; rw [← mul_assoc, hEinv, one_mul]
  let jV : ℤ → PowerSeries ℤ := fun d =>
    if d = 1 ∨ d = 4 then Jf 0 1 else if d = 2 ∨ d = 3 then Jf 0 2
    else if d = -1 ∨ d = -4 then -Jf 0 1 else -Jf 0 2
  have hEpV : ∀ d : ℤ, E5 * pVal d = jV d := fun d => by
    dsimp only [pVal, jV]; split_ifs
    · exact hEP1.trans hJ1_eq.symm
    · exact hEP2.trans hJ2_eq.symm
    · rw [mul_neg, hEP1, hJ1_eq]
    · rw [mul_neg, hEP2, hJ2_eq]
  obtain ⟨alSShift_neg, aldSShift_neg, alSShift_sub_shift, alS0_sub_shift, aldSShift_sub_shift,
    alSShift_pos_eq, aldSShift_pos_eq, thetaShift_pos_eq, thetaShift_symm, thetaShift_five,
    alS0_zero, G0_eq_2dS_add_S⟩ := hshifts
  change ∀ w : ℤ, alS 0 w - alS 0 (w + 5) = thetaShift 0 w - 1 at alS0_sub_shift
  change ∀ (k : ℕ) (s w : ℤ), 0 ≤ s → s ≤ 2 → -5 ≤ w → w ≤ 10 - s → alSShift (k : ℤ) s w = PowerSeries.X ^ k * alS s w at alSShift_pos_eq
  change ∀ (k : ℕ) (s w : ℤ), 0 ≤ s → s ≤ 2 → -5 ≤ w → w ≤ 10 - s → aldSShift (k : ℤ) s w = PowerSeries.X ^ k * aldS s w at aldSShift_pos_eq
  change alS 0 0 = 0 at alS0_zero
  change ∀ w : ℤ, (w = 1 ∨ w = 2) → alG0 w = 2 * aldS 0 w + alS 0 w at G0_eq_2dS_add_S
  have hweier : P1 * P2 * (D1 - D2) = PowerSeries.X * E5 ^ 4 := by
    apply (hE5u.pow 2).mul_left_cancel
    linear_combination hH2.1 + (P1 * E5 * (D1 - D2)) * hEP2 + (J2 * (D1 - D2)) * hEP1
  have hthetaEul : P1 * (thetaShift 0 (-2) + thetaShift 1 3) = E5 * P2 ∧
      P2 * (thetaShift 0 1 + thetaShift 2 6) = E5 * P1 := by
    constructor
    · apply hE5u.mul_left_cancel
      linear_combination hH2.2.2.2.2.2.2.1 + (thetaShift 0 (-2) + thetaShift 1 3) * hEP1 - E5 * hEP2
    · apply hE5u.mul_left_cancel
      linear_combination hH2.2.2.2.2.2.2.2 + (thetaShift 0 1 + thetaShift 2 6) * hEP2 - E5 * hEP1
  have hJJ :
      (jj 0 0 = 0 ∧ jj 1 0 = -(E5 ^ 2) ∧ jj 2 0 = -(E5 ^ 2)) ∧
      (jj 0 1 = P1 ∧ jj 1 1 = -(P1 * L1) ∧ jj 2 1 = P1 * (L1 ^ 2 - D1)) ∧
      (jj 0 2 = P2 ∧ jj 1 2 = -(P2 * L2) ∧ jj 2 2 = P2 * (L2 ^ 2 - D2)) ∧
      (jj 0 (-1) = -P1 ∧ jj 1 (-1) = -(P1 * (1 + L1)) ∧ jj 2 (-1) = -(P1 * (1 + 2 * L1 + L1 ^ 2 - D1))) ∧
      (jj 0 (-2) = -P2 ∧ jj 1 (-2) = -(P2 * (1 + L2)) ∧ jj 2 (-2) = -(P2 * (1 + 2 * L2 + L2 ^ 2 - D2))) := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> apply hE5u.mul_left_cancel
    · rw [hEj, mul_zero]; exact hH2.2.1.1
    · rw [hEj]; linear_combination hH2.2.1.2.1
    · rw [hEj]; linear_combination hH2.2.1.2.2
    · rw [hEj, hJ1_eq, hEP1]
    · rw [hEj]; linear_combination hH2.2.2.1.1 + L1 * hEP1
    · rw [hEj]; linear_combination hH2.2.2.1.2 - (L1 ^ 2 - D1) * hEP1
    · rw [hEj, hJ2_eq, hEP2]
    · rw [hEj]; linear_combination hH2.2.2.2.1.1 + L2 * hEP2
    · rw [hEj]; linear_combination hH2.2.2.2.1.2 - (L2 ^ 2 - D2) * hEP2
    · rw [hEj]; linear_combination hH2.2.2.2.2.1.1 + hEP1
    · rw [hEj]; linear_combination hH2.2.2.2.2.1.2.1 + (1 + L1) * hEP1
    · rw [hEj]; linear_combination hH2.2.2.2.2.1.2.2 + (1 + 2 * L1 + L1 ^ 2 - D1) * hEP1
    · rw [hEj]; linear_combination hH2.2.2.2.2.2.1.1 + hEP2
    · rw [hEj]; linear_combination hH2.2.2.2.2.2.1.2.1 + (1 + L2) * hEP2
    · rw [hEj]; linear_combination hH2.2.2.2.2.2.1.2.2 + (1 + 2 * L2 + L2 ^ 2 - D2) * hEP2
  have hSS_nz : ∀ a u : ℤ, a ≠ 0 → |a| ≤ 2 → |u + 5| ≤ 11 →
      ss 0 a u = jj 0 a * alSShift 4 a (u + 5) ∧
      ss 1 a u = jj 1 a * alSShift 4 a (u + 5) + jj 0 a * aldSShift 4 a (u + 5) := fun a u ha0 ha2 hu => by
    have h := hH4.1 a u ha0 ha2 hu
    constructor <;> apply hE5u.mul_left_cancel
    · rw [hEs, ← mul_assoc, hEj]; exact h.1
    · rw [hEs, mul_add, ← mul_assoc, hEj, ← mul_assoc, hEj]; exact h.2
  have hSS_z : ∀ u : ℤ, |u + 5| ≤ 11 →
      ss 0 0 u = PowerSeries.X ^ 4 * E5 ^ 2 ∧
      ss 1 0 u = -(E5 ^ 2 * alSShift 4 0 (u + 5)) ∧
      ss 2 0 u = -(2 * PowerSeries.X ^ 4 * E5 ^ 2 * D0 + E5 ^ 2 * alSShift 4 0 (u + 5) + 2 * E5 ^ 2 * aldSShift 4 0 (u + 5)) := fun u hu => by
    have h := hH4.2 u hu
    refine ⟨?_, ?_, ?_⟩ <;> apply hE5u.mul_left_cancel
    · rw [hEs]; linear_combination h.1
    · rw [hEs]; linear_combination h.2.1
    · rw [hEs]; linear_combination h.2.2
  have hunscale01 : ∀ (a₁ a₂ a₃ : ℤ),
      (let t0 (x y z : ℤ) := PowerSeries.X ^ (20 + (x - y) - shZ x - shZ y - shZ z - shZ (y - z)).toNat * jV (y - z) * Sf 0 x (2 * x - y - z) * Jf 0 y * Jf 0 z
       let t1 (x y z : ℤ) := PowerSeries.X ^ (20 + (x - y) - shZ x - shZ y - shZ z - shZ (y - z)).toNat * jV (y - z) * (let u := 2 * x - y - z; Sf 1 x u * Jf 0 y * Jf 0 z + Sf 0 x u * (Jf 1 y * Jf 0 z + Jf 0 y * Jf 1 z))
       t0 a₁ a₂ a₃ + t0 a₂ a₃ a₁ + t0 a₃ a₁ a₂ = -(PowerSeries.X ^ (24 - shZ (a₁ - a₂) - shZ (a₂ - a₃) - shZ (a₃ - a₁)).toNat * E5 ^ 3 * jV (a₁ - a₂) * jV (a₂ - a₃) * jV (a₃ - a₁)) ∧ t1 a₁ a₂ a₃ + t1 a₂ a₃ a₁ + t1 a₃ a₁ a₂ = 0) →
      let u₁ : ℤ := 2 * a₁ - a₂ - a₃
      let u₂ : ℤ := 2 * a₂ - a₃ - a₁
      let u₃ : ℤ := 2 * a₃ - a₁ - a₂
      let e₁ : ℕ := (20 + (a₁ - a₂) - shZ a₁ - shZ a₂ - shZ a₃ - shZ (a₂ - a₃)).toNat
      let e₂ : ℕ := (20 + (a₂ - a₃) - shZ a₁ - shZ a₂ - shZ a₃ - shZ (a₃ - a₁)).toNat
      let e₃ : ℕ := (20 + (a₃ - a₁) - shZ a₁ - shZ a₂ - shZ a₃ - shZ (a₁ - a₂)).toNat
      let eR : ℕ := (24 - shZ (a₁ - a₂) - shZ (a₂ - a₃) - shZ (a₃ - a₁)).toNat
      (PowerSeries.X ^ e₁ * pVal (a₂ - a₃) * ss 0 a₁ u₁ * jj 0 a₂ * jj 0 a₃ +
       PowerSeries.X ^ e₂ * pVal (a₃ - a₁) * ss 0 a₂ u₂ * jj 0 a₃ * jj 0 a₁ +
       PowerSeries.X ^ e₃ * pVal (a₁ - a₂) * ss 0 a₃ u₃ * jj 0 a₁ * jj 0 a₂ =
       -(PowerSeries.X ^ eR * E5 ^ 2 * pVal (a₁ - a₂) * pVal (a₂ - a₃) * pVal (a₃ - a₁))) ∧
      (PowerSeries.X ^ e₁ * pVal (a₂ - a₃) *
          (ss 1 a₁ u₁ * jj 0 a₂ * jj 0 a₃ + ss 0 a₁ u₁ * jj 1 a₂ * jj 0 a₃ + ss 0 a₁ u₁ * jj 0 a₂ * jj 1 a₃) +
       PowerSeries.X ^ e₂ * pVal (a₃ - a₁) *
          (ss 1 a₂ u₂ * jj 0 a₃ * jj 0 a₁ + ss 0 a₂ u₂ * jj 1 a₃ * jj 0 a₁ + ss 0 a₂ u₂ * jj 0 a₃ * jj 1 a₁) +
       PowerSeries.X ^ e₃ * pVal (a₁ - a₂) *
          (ss 1 a₃ u₃ * jj 0 a₁ * jj 0 a₂ + ss 0 a₃ u₃ * jj 1 a₁ * jj 0 a₂ + ss 0 a₃ u₃ * jj 0 a₁ * jj 1 a₂) = 0) := by
    intro a₁ a₂ a₃ ⟨h0, h1⟩
    have he2 : 20 + (a₂ - a₃) - shZ a₂ - shZ a₃ - shZ a₁ - shZ (a₃ - a₁) = 20 + (a₂ - a₃) - shZ a₁ - shZ a₂ - shZ a₃ - shZ (a₃ - a₁) := by ring
    have he3 : 20 + (a₃ - a₁) - shZ a₃ - shZ a₁ - shZ a₂ - shZ (a₁ - a₂) = 20 + (a₃ - a₁) - shZ a₁ - shZ a₂ - shZ a₃ - shZ (a₁ - a₂) := by ring
    dsimp only at h0 h1 ⊢
    rw [he2, he3, ← hEpV (a₂ - a₃), ← hEpV (a₃ - a₁), ← hEpV (a₁ - a₂)] at h0 h1
    rw [← hEs, ← hEs, ← hEs, ← hEj, ← hEj, ← hEj] at h0
    rw [← hEs, ← hEs, ← hEs, ← hEs, ← hEs, ← hEs, ← hEj, ← hEj, ← hEj, ← hEj, ← hEj, ← hEj] at h1
    constructor <;> apply (hE5u.pow 4).mul_left_cancel
    · linear_combination h0
    · rw [mul_zero]; linear_combination h1
  have hunscale2 : ∀ (a₂ a₃ : ℤ),
      (let w e d := PowerSeries.X ^ (e - shZ a₂ - shZ a₃ - shZ d).toNat * jV d
       let s := Sf 0 0 (-a₂ - a₃); let s1 := Sf 1 0 (-a₂ - a₃); let g a d u := Sf 0 a u * Jf 0 d * Jf 2 0 + 2 * (Sf 1 a u * Jf 0 d + Sf 0 a u * Jf 1 d) * Jf 1 0
       w (20 - a₂) (a₂ - a₃) * (Sf 2 0 (-a₂ - a₃) * Jf 0 a₂ * Jf 0 a₃ + s * (Jf 2 a₂ * Jf 0 a₃ + Jf 0 a₂ * Jf 2 a₃) + 2 * (s1 * (Jf 1 a₂ * Jf 0 a₃ + Jf 0 a₂ * Jf 1 a₃) + s * Jf 1 a₂ * Jf 1 a₃)) +
       w (20 + a₂ - a₃) a₃ * g a₂ a₃ (2 * a₂ - a₃) + w (20 + a₃) (-a₂) * g a₃ a₂ (2 * a₃ - a₂) = 0) →
      let u₁ : ℤ := 2 * 0 - a₂ - a₃
      let u₂ : ℤ := 2 * a₂ - a₃ - 0
      let u₃ : ℤ := 2 * a₃ - 0 - a₂
      let e₁ : ℕ := (20 + (0 - a₂) - shZ 0 - shZ a₂ - shZ a₃ - shZ (a₂ - a₃)).toNat
      let e₂ : ℕ := (20 + (a₂ - a₃) - shZ 0 - shZ a₂ - shZ a₃ - shZ (a₃ - 0)).toNat
      let e₃ : ℕ := (20 + (a₃ - 0) - shZ 0 - shZ a₂ - shZ a₃ - shZ (0 - a₂)).toNat
      PowerSeries.X ^ e₁ * pVal (a₂ - a₃) *
          (ss 2 0 u₁ * jj 0 a₂ * jj 0 a₃ + ss 0 0 u₁ * jj 2 a₂ * jj 0 a₃ + ss 0 0 u₁ * jj 0 a₂ * jj 2 a₃ +
           2 * (ss 1 0 u₁ * jj 1 a₂ * jj 0 a₃) + 2 * (ss 1 0 u₁ * jj 0 a₂ * jj 1 a₃) + 2 * (ss 0 0 u₁ * jj 1 a₂ * jj 1 a₃)) +
      PowerSeries.X ^ e₂ * pVal (a₃ - 0) *
          (ss 0 a₂ u₂ * jj 0 a₃ * jj 2 0 + 2 * (ss 1 a₂ u₂ * jj 0 a₃ * jj 1 0) + 2 * (ss 0 a₂ u₂ * jj 1 a₃ * jj 1 0)) +
      PowerSeries.X ^ e₃ * pVal (0 - a₂) *
          (ss 0 a₃ u₃ * jj 2 0 * jj 0 a₂ + 2 * (ss 1 a₃ u₃ * jj 1 0 * jj 0 a₂) + 2 * (ss 0 a₃ u₃ * jj 1 0 * jj 1 a₂)) = 0 := by
    intro a₂ a₃ h2
    have hs0 : shZ 0 = 0 := rfl
    have he1 : 20 + (0 - a₂) - shZ 0 - shZ a₂ - shZ a₃ - shZ (a₂ - a₃) = 20 - a₂ - shZ a₂ - shZ a₃ - shZ (a₂ - a₃) := by rw [hs0]; ring
    have he2 : 20 + (a₂ - a₃) - shZ 0 - shZ a₂ - shZ a₃ - shZ (a₃ - 0) = 20 + a₂ - a₃ - shZ a₂ - shZ a₃ - shZ a₃ := by simp only [hs0, sub_zero]; ring
    have he3 : 20 + (a₃ - 0) - shZ 0 - shZ a₂ - shZ a₃ - shZ (0 - a₂) = 20 + a₃ - shZ a₂ - shZ a₃ - shZ (-a₂) := by simp only [hs0, sub_zero, zero_sub]
    have hu1 : 2 * 0 - a₂ - a₃ = -a₂ - a₃ := by ring
    have hu2 : 2 * a₂ - a₃ - 0 = 2 * a₂ - a₃ := by ring
    have hu3 : 2 * a₃ - 0 - a₂ = 2 * a₃ - a₂ := by ring
    dsimp only at h2 ⊢
    rw [he1, he2, he3, hu1, hu2, hu3, sub_zero, zero_sub]
    rw [← hEpV (a₂ - a₃), ← hEpV a₃, ← hEpV (-a₂)] at h2
    simp only [← hEs, ← hEj] at h2
    apply (hE5u.pow 4).mul_left_cancel; rw [mul_zero]; linear_combination h2
  have hP01_1 := hunscale01 1 (-2) (-1) hH3.1
  have hP01_2 := hunscale01 1 2 (-2) hH3.2.1
  have hP01_3 := hunscale01 0 (-2) (-1) hH3.2.2.1
  have hP01_4 := hunscale01 0 2 (-1) hH3.2.2.2.1
  have hP2_1 := hunscale2 (-2) (-1) hH3.2.2.2.2.1
  have hP2_2 := hunscale2 2 (-1) hH3.2.2.2.2.2.1
  have hP2_3 := hunscale2 1 (-1) hH3.2.2.2.2.2.2.1
  have hP2_4 := hunscale2 2 (-2) hH3.2.2.2.2.2.2.2
  have call1_eqs :
      P1 * (P2 * (alS 1 1 - PowerSeries.X * alS 2 4) + PowerSeries.X * P1 * alS 1 5) = E5 ^ 2 * P2 ∧
      P1 * P2 * ((alG 1 1 - PowerSeries.X * alG 2 4) - (alS 1 1 - PowerSeries.X * alS 2 4)) -
        PowerSeries.X * P1 ^ 2 * (alG 1 5 + alS 1 5) = 2 * L2 * E5 ^ 2 * P2 := by
    have h12 := hP01_1
    dsimp only [shZ, pVal] at h12; norm_num at h12; rw [show Int.toNat 19 = 19 from rfl, show Int.toNat 14 = 14 from rfl, show Int.toNat 15 = 15 from rfl, show Int.toNat 21 = 21 from rfl] at h12
    obtain ⟨_, ⟨hJ1_0, hJ1_1, _⟩, _, ⟨hJm1_0, hJm1_1, _⟩, ⟨hJm2_0, hJm2_1, _⟩⟩ := hJJ
    have hS1 := hSS_nz 1 5 (by omega) (by norm_num) (by norm_num)
    have hS2 := hSS_nz (-2) (-4) (by omega) (by norm_num) (by norm_num)
    have hS3 := hSS_nz (-1) (-1) (by omega) (by norm_num) (by norm_num)
    norm_num at hS1 hS2 hS3
    have hrS1 : alSShift 4 1 10 = PowerSeries.X ^ 3 * alS 1 5 := by
      have h := alSShift_sub_shift 3 1 5 (by omega) (by norm_num)
      rw [thetaShift_five] at h; norm_num at h
      have h3 : alSShift 3 1 5 = PowerSeries.X ^ 3 * alS 1 5 := alSShift_pos_eq 3 1 5 (by omega) (by omega) (by omega) (by omega)
      linear_combination -h + h3
    have hrdS1 : aldSShift 4 1 10 = PowerSeries.X ^ 3 * (aldS 1 5 - alS 1 5) := by
      have h := aldSShift_sub_shift 3 1 5 (Or.inr (by norm_num)); norm_num at h
      have h3 : aldSShift 3 1 5 = PowerSeries.X ^ 3 * aldS 1 5 := aldSShift_pos_eq 3 1 5 (by omega) (by omega) (by omega) (by omega)
      linear_combination -h + h3 - hrS1
    have hrS2 : alSShift 4 (-2) 1 = -(PowerSeries.X ^ 8 * alS 2 4) - PowerSeries.X ^ 6 * thetaShift 0 (-1) := by
      have h1 := alSShift_neg 4 2 1 (Or.inr (by norm_num))
      have h2 := alSShift_sub_shift 6 2 (-1) (by omega) (by norm_num)
      have h8 : alSShift 8 2 4 = PowerSeries.X ^ 8 * alS 2 4 := alSShift_pos_eq 8 2 4 (by omega) (by omega) (by omega) (by omega)
      have ht : thetaShift 6 (-1) = PowerSeries.X ^ 6 * thetaShift 0 (-1) := thetaShift_pos_eq 6 (-1) (by omega) (by omega)
      norm_num at h1 h2; linear_combination h1 - h2 - h8 - ht
    have hrdS2 : aldSShift 4 (-2) 1 = PowerSeries.X ^ 8 * (aldS 2 4 + 2 * alS 2 4) + PowerSeries.X ^ 6 * thetaShift 0 (-1) := by
      have h1 := aldSShift_neg 4 2 1
      have h2 := aldSShift_sub_shift 4 2 (-6) (Or.inr (by norm_num))
      have h3 := aldSShift_sub_shift 6 2 (-1) (Or.inr (by norm_num))
      have h4 := alSShift_sub_shift 6 2 (-1) (by omega) (by norm_num)
      have h8S : alSShift 8 2 4 = PowerSeries.X ^ 8 * alS 2 4 := alSShift_pos_eq 8 2 4 (by omega) (by omega) (by omega) (by omega)
      have h8D : aldSShift 8 2 4 = PowerSeries.X ^ 8 * aldS 2 4 := aldSShift_pos_eq 8 2 4 (by omega) (by omega) (by omega) (by omega)
      have ht : thetaShift 6 (-1) = PowerSeries.X ^ 6 * thetaShift 0 (-1) := thetaShift_pos_eq 6 (-1) (by omega) (by omega)
      norm_num at h1 h2 h3 h4; linear_combination h1 + h2 + h3 + h4 + 2 * h8S + h8D + ht
    have hrS3 : alSShift 4 (-1) 4 = -(PowerSeries.X ^ 6 * alS 1 1) - PowerSeries.X ^ 5 * thetaShift 0 (-1) := by
      have h1 := alSShift_neg 4 1 4 (Or.inr (by norm_num))
      have h2 := alSShift_sub_shift 5 1 (-4) (by omega) (by norm_num)
      have h6 : alSShift 6 1 1 = PowerSeries.X ^ 6 * alS 1 1 := alSShift_pos_eq 6 1 1 (by omega) (by omega) (by omega) (by omega)
      have ht1 : thetaShift 5 (-4) = PowerSeries.X ^ 5 * thetaShift 0 (-4) := thetaShift_pos_eq 5 (-4) (by omega) (by omega)
      have ht2 : thetaShift 0 (-4) = thetaShift 0 (-1) := by simpa using thetaShift_symm 0 (-4)
      norm_num at h1 h2; linear_combination h1 - h2 - h6 - ht1 - PowerSeries.X ^ 5 * ht2
    have hrdS3 : aldSShift 4 (-1) 4 = PowerSeries.X ^ 6 * (aldS 1 1 + 2 * alS 1 1) + PowerSeries.X ^ 5 * thetaShift 0 (-1) := by
      have h1 := aldSShift_neg 4 1 4
      have h2 := aldSShift_sub_shift 4 1 (-9) (Or.inr (by norm_num))
      have h3 := aldSShift_sub_shift 5 1 (-4) (Or.inr (by norm_num))
      have h4 := alSShift_sub_shift 5 1 (-4) (by omega) (by norm_num)
      have h6S : alSShift 6 1 1 = PowerSeries.X ^ 6 * alS 1 1 := alSShift_pos_eq 6 1 1 (by omega) (by omega) (by omega) (by omega)
      have h6D : aldSShift 6 1 1 = PowerSeries.X ^ 6 * aldS 1 1 := aldSShift_pos_eq 6 1 1 (by omega) (by omega) (by omega) (by omega)
      have ht1 : thetaShift 5 (-4) = PowerSeries.X ^ 5 * thetaShift 0 (-4) := thetaShift_pos_eq 5 (-4) (by omega) (by omega)
      have ht2 : thetaShift 0 (-4) = thetaShift 0 (-1) := by simpa using thetaShift_symm 0 (-4)
      norm_num at h1 h2 h3 h4; linear_combination h1 + h2 + h3 + h4 + 2 * h6S + h6D + ht1 + PowerSeries.X ^ 5 * ht2
    have hc0 : P1 * (P2 * (alS 1 1 - PowerSeries.X * alS 2 4) + PowerSeries.X * P1 * alS 1 5) = E5 ^ 2 * P2 := by
      have h0 := h12.1
      rw [hS1.1, hS2.1, hS3.1, hJ1_0, hJm1_0, hJm2_0, hrS1, hrS2, hrS3] at h0
      apply (hP1u.mul hP2u).mul_left_cancel
      apply ps_X_pow_cancel 21
      linear_combination -h0
    have hc1 : P1 * P2 * ((alG 1 1 - PowerSeries.X * alG 2 4) - (alS 1 1 - PowerSeries.X * alS 2 4)) -
        PowerSeries.X * P1 ^ 2 * (alG 1 5 + alS 1 5) = 2 * L2 * E5 ^ 2 * P2 := by
      have h1 := h12.2
      rw [hS1.1, hS1.2, hS2.1, hS2.2, hS3.1, hS3.2, hJ1_0, hJ1_1, hJm1_0, hJm1_1, hJm2_0, hJm2_1,
        hrS1, hrdS1, hrS2, hrdS2, hrS3, hrdS3] at h1
      have h1c : P1 * P2 * (2 * aldS 1 1 - 2 * PowerSeries.X * aldS 2 4) -
          PowerSeries.X * P1 ^ 2 * (2 * aldS 1 5 + 2 * alS 1 5) = 2 * L2 * E5 ^ 2 * P2 := by
        apply hP2u.mul_left_cancel
        have h1x : P1 ^ 2 * P2 * (2 * (P2 * (aldS 1 1 - PowerSeries.X * aldS 2 4) -
            PowerSeries.X * P1 * (aldS 1 5 + alS 1 5))) =
            P1 * P2 * (2 * L2 * (P1 * (P2 * (alS 1 1 - PowerSeries.X * alS 2 4) + PowerSeries.X * P1 * alS 1 5))) := by
          apply ps_X_pow_cancel 21
          linear_combination 2 * h1
        rw [hc0] at h1x
        apply hP1u.mul_left_cancel
        linear_combination h1x
      dsimp only [alG]; linear_combination h1c
    exact ⟨hc0, hc1⟩
  have call2_eqs :
      P2 * (P1 * (alS 1 2 + PowerSeries.X ^ 2 * alS 2 7) - PowerSeries.X * P2 * alS 2 5) = E5 ^ 2 * P1 ∧
      P1 * P2 * ((PowerSeries.X ^ 2 * alG 2 7 - alG 1 2) + (alS 1 2 + PowerSeries.X ^ 2 * alS 2 7)) +
        PowerSeries.X * P2 ^ 2 * (alG 2 5 - alS 2 5) = -(2 * L1 * E5 ^ 2 * P1) := by
    have h12 := hP01_2
    dsimp only [shZ, pVal] at h12; norm_num at h12; rw [show Int.toNat 17 = 17 from rfl, show Int.toNat 19 = 19 from rfl, show Int.toNat 14 = 14 from rfl, show Int.toNat 20 = 20 from rfl] at h12
    obtain ⟨_, ⟨hJ1_0, hJ1_1, _⟩, ⟨hJ2_0, hJ2_1, _⟩, _, ⟨hJm2_0, hJm2_1, _⟩⟩ := hJJ
    have hS1 := hSS_nz 1 2 (by omega) (by norm_num) (by norm_num)
    have hS2 := hSS_nz 2 5 (by omega) (by norm_num) (by norm_num)
    have hS3 := hSS_nz (-2) (-7) (by omega) (by norm_num) (by norm_num)
    norm_num at hS1 hS2 hS3
    have hrS1 : alSShift 4 1 7 = PowerSeries.X ^ 3 * (alS 1 2 - thetaShift 0 2) := by
      have h := alSShift_sub_shift 3 1 2 (by omega) (by norm_num)
      have h3 : alSShift 3 1 2 = PowerSeries.X ^ 3 * alS 1 2 := alSShift_pos_eq 3 1 2 (by omega) (by omega) (by omega) (by omega)
      have ht : thetaShift 3 2 = PowerSeries.X ^ 3 * thetaShift 0 2 := thetaShift_pos_eq 3 2 (by omega) (by omega)
      norm_num at h; linear_combination -h + h3 - ht
    have hrdS1 : aldSShift 4 1 7 = PowerSeries.X ^ 3 * (aldS 1 2 - alS 1 2 + thetaShift 0 2) := by
      have h := aldSShift_sub_shift 3 1 2 (Or.inr (by norm_num))
      have h3 : aldSShift 3 1 2 = PowerSeries.X ^ 3 * aldS 1 2 := aldSShift_pos_eq 3 1 2 (by omega) (by omega) (by omega) (by omega)
      norm_num at h; linear_combination -h + h3 - hrS1
    have hrS2 : alSShift 4 2 10 = PowerSeries.X ^ 2 * alS 2 5 := by
      have h := alSShift_sub_shift 2 2 5 (by omega) (by norm_num)
      rw [thetaShift_five] at h
      have h2 : alSShift 2 2 5 = PowerSeries.X ^ 2 * alS 2 5 := alSShift_pos_eq 2 2 5 (by omega) (by omega) (by omega) (by omega)
      norm_num at h; linear_combination -h + h2
    have hrdS2 : aldSShift 4 2 10 = PowerSeries.X ^ 2 * (aldS 2 5 - alS 2 5) := by
      have h := aldSShift_sub_shift 2 2 5 (Or.inr (by norm_num))
      have h2 : aldSShift 2 2 5 = PowerSeries.X ^ 2 * aldS 2 5 := aldSShift_pos_eq 2 2 5 (by omega) (by omega) (by omega) (by omega)
      norm_num at h; linear_combination -h + h2 - hrS2
    have hrS3 : alSShift 4 (-2) (-2) = -(PowerSeries.X ^ 6 * (PowerSeries.X ^ 2 * alS 2 7 + thetaShift 0 2)) := by
      have h1 := alSShift_neg 4 2 (-2) (Or.inr (by norm_num))
      have h2 := alSShift_sub_shift 6 2 2 (by omega) (by norm_num)
      have h8 : alSShift 8 2 7 = PowerSeries.X ^ 8 * alS 2 7 := alSShift_pos_eq 8 2 7 (by omega) (by omega) (by omega) (by omega)
      have ht : thetaShift 6 2 = PowerSeries.X ^ 6 * thetaShift 0 2 := thetaShift_pos_eq 6 2 (by omega) (by omega)
      norm_num at h1 h2; linear_combination h1 - h2 - h8 - ht
    have hrdS3 : aldSShift 4 (-2) (-2) =
        PowerSeries.X ^ 6 * (PowerSeries.X ^ 2 * aldS 2 7 + 2 * PowerSeries.X ^ 2 * alS 2 7 + thetaShift 0 2) := by
      have h1 := aldSShift_neg 4 2 (-2)
      have h2 := aldSShift_sub_shift 4 2 (-3) (Or.inr (by norm_num))
      have h3 := aldSShift_sub_shift 6 2 2 (Or.inr (by norm_num))
      have h4 := alSShift_sub_shift 6 2 2 (by omega) (by norm_num)
      have h8S : alSShift 8 2 7 = PowerSeries.X ^ 8 * alS 2 7 := alSShift_pos_eq 8 2 7 (by omega) (by omega) (by omega) (by omega)
      have h8D : aldSShift 8 2 7 = PowerSeries.X ^ 8 * aldS 2 7 := aldSShift_pos_eq 8 2 7 (by omega) (by omega) (by omega) (by omega)
      have ht : thetaShift 6 2 = PowerSeries.X ^ 6 * thetaShift 0 2 := thetaShift_pos_eq 6 2 (by omega) (by omega)
      norm_num at h1 h2 h3 h4; linear_combination h1 + h2 + h3 + h4 + 2 * h8S + h8D + ht
    have hc0 : P2 * (P1 * (alS 1 2 + PowerSeries.X ^ 2 * alS 2 7) - PowerSeries.X * P2 * alS 2 5) = E5 ^ 2 * P1 := by
      have h0 := h12.1
      rw [hS1.1, hS2.1, hS3.1, hJ1_0, hJ2_0, hJm2_0, hrS1, hrS2, hrS3] at h0
      apply (hP1u.mul hP2u).mul_left_cancel
      apply ps_X_pow_cancel 20
      linear_combination -h0
    have hc1 : P1 * P2 * ((PowerSeries.X ^ 2 * alG 2 7 - alG 1 2) + (alS 1 2 + PowerSeries.X ^ 2 * alS 2 7)) +
        PowerSeries.X * P2 ^ 2 * (alG 2 5 - alS 2 5) = -(2 * L1 * E5 ^ 2 * P1) := by
      have h1 := h12.2
      rw [hS1.1, hS1.2, hS2.1, hS2.2, hS3.1, hS3.2, hJ1_0, hJ1_1, hJ2_0, hJ2_1, hJm2_0, hJm2_1,
        hrS1, hrdS1, hrS2, hrdS2, hrS3, hrdS3] at h1
      have h1x : P1 * P2 ^ 2 * (P1 * (2 * PowerSeries.X ^ 2 * aldS 2 7 - 2 * aldS 1 2 + 2 * PowerSeries.X ^ 2 * alS 2 7) +
          PowerSeries.X * P2 * (2 * aldS 2 5)) =
          P1 * P2 * (-(2 * L1 * (P2 * (P1 * (alS 1 2 + PowerSeries.X ^ 2 * alS 2 7) - PowerSeries.X * P2 * alS 2 5)))) := by
        apply ps_X_pow_cancel 20
        linear_combination 2 * h1
      rw [hc0] at h1x
      have h1c := (hP1u.mul hP2u).mul_left_cancel (by linear_combination h1x :
        P1 * P2 * (P1 * P2 * (2 * PowerSeries.X ^ 2 * aldS 2 7 - 2 * aldS 1 2 + 2 * PowerSeries.X ^ 2 * alS 2 7) +
          PowerSeries.X * P2 ^ 2 * (2 * aldS 2 5)) = P1 * P2 * -(2 * L1 * E5 ^ 2 * P1))
      dsimp only [alG]; linear_combination h1c
    exact ⟨hc0, hc1⟩
  have call3_eqs :
      PowerSeries.X * P2 * alS 1 5 = P1 * (alS 0 2 + PowerSeries.X ^ 3 * alS 2 8 + L1 + L2) ∧
      PowerSeries.X * P2 * alG 1 5 =
        P1 * (alG0 2 + PowerSeries.X ^ 3 * alG 2 8 + 2 * D0 + D1 + D2 + (L1 + L2) ^ 2) := by
    have h12 := hP01_3
    have hd2 := hP2_1
    dsimp only [shZ, pVal] at h12 hd2; norm_num at h12 hd2; rw [show Int.toNat 18 = 18 from rfl, show Int.toNat 15 = 15 from rfl, show Int.toNat 16 = 16 from rfl, show Int.toNat 22 = 22 from rfl] at h12; rw [show Int.toNat 18 = 18 from rfl, show Int.toNat 15 = 15 from rfl, show Int.toNat 16 = 16 from rfl] at hd2
    obtain ⟨⟨hJ0_0, hJ0_1, hJ0_2⟩, _, _, ⟨hJm1_0, hJm1_1, hJm1_2⟩, ⟨hJm2_0, hJm2_1, hJm2_2⟩⟩ := hJJ
    have hS1 := hSS_z 3 (by norm_num)
    have hS2 := hSS_nz (-2) (-3) (by omega) (by norm_num) (by norm_num)
    have hS3 := hSS_nz (-1) 0 (by omega) (by norm_num) (by norm_num)
    norm_num at hS1 hS2 hS3
    have hrS1 : alSShift 4 0 8 = PowerSeries.X ^ 4 * (-alS 0 2 + 2 - thetaShift 0 (-2) - thetaShift 0 3) := by
      have h4 : alSShift 4 0 8 = PowerSeries.X ^ 4 * alS 0 8 := alSShift_pos_eq 4 0 8 (by omega) (by omega) (by omega) (by omega)
      have hsh1 : alS 0 3 - alS 0 8 = thetaShift 0 3 - 1 := by simpa using alS0_sub_shift 3
      have hsh2 : alS 0 (-3) - alS 0 2 = thetaShift 0 (-3) - 1 := by simpa using alS0_sub_shift (-3)
      have hneg : alS 0 (-3) = -alS 0 3 := by simpa [alS] using alSShift_neg 0 0 (-3) (Or.inl rfl)
      have ht : thetaShift 0 (-3) = thetaShift 0 (-2) := by simpa using thetaShift_symm 0 (-3)
      linear_combination h4 - PowerSeries.X ^ 4 * (hsh1 + hsh2 - hneg + ht)
    have hrdS1 : 2 * aldSShift 4 0 8 + alSShift 4 0 8 =
        PowerSeries.X ^ 4 * (alG0 2 + 4 * alS 0 2 - 4 + 3 * thetaShift 0 (-2) + thetaShift 0 3) := by
      have h4D : aldSShift 4 0 8 = PowerSeries.X ^ 4 * aldS 0 8 := aldSShift_pos_eq 4 0 8 (by omega) (by omega) (by omega) (by omega)
      have h4S : alSShift 4 0 8 = PowerSeries.X ^ 4 * alS 0 8 := alSShift_pos_eq 4 0 8 (by omega) (by omega) (by omega) (by omega)
      have hd1 : aldS 0 3 - aldS 0 8 = alS 0 8 := by simpa [aldS, alS] using aldSShift_sub_shift 0 0 3 (Or.inl rfl)
      have hd2' : aldS 0 (-2) - aldS 0 3 = alS 0 3 := by simpa [aldS, alS] using aldSShift_sub_shift 0 0 (-2) (Or.inl rfl)
      have hG0 : alG0 2 = 2 * aldS 0 2 + alS 0 2 := G0_eq_2dS_add_S 2 (Or.inr rfl)
      have hG0' : alG0 2 = aldS 0 2 + aldS 0 (-2) := rfl
      have hsh1 : alS 0 3 - alS 0 8 = thetaShift 0 3 - 1 := by simpa using alS0_sub_shift 3
      have hsh2 : alS 0 (-3) - alS 0 2 = thetaShift 0 (-3) - 1 := by simpa using alS0_sub_shift (-3)
      have hneg : alS 0 (-3) = -alS 0 3 := by simpa [alS] using alSShift_neg 0 0 (-3) (Or.inl rfl)
      have ht : thetaShift 0 (-3) = thetaShift 0 (-2) := by simpa using thetaShift_symm 0 (-3)
      have hdm2 : aldS 0 (-2) = aldS 0 2 + alS 0 2 := by linear_combination hG0 - hG0'
      linear_combination 2 * h4D + h4S - PowerSeries.X ^ 4 *
        (2 * hd1 + 2 * hd2' + hG0 - 2 * hdm2 - hsh1 - 3 * hsh2 + 3 * hneg - 3 * ht)
    have hrS2 : alSShift 4 (-2) 2 =
        -(PowerSeries.X ^ 10 * alS 2 8) - PowerSeries.X ^ 8 * thetaShift 0 3 - PowerSeries.X ^ 6 * thetaShift 0 (-2) := by
      have h1 := alSShift_neg 4 2 2 (Or.inr (by norm_num))
      have h2 := alSShift_sub_shift 6 2 (-2) (by omega) (by norm_num)
      have h3 := alSShift_sub_shift 8 2 3 (by omega) (by norm_num)
      have h10 : alSShift 10 2 8 = PowerSeries.X ^ 10 * alS 2 8 := alSShift_pos_eq 10 2 8 (by omega) (by omega) (by omega) (by omega)
      have ht1 : thetaShift 6 (-2) = PowerSeries.X ^ 6 * thetaShift 0 (-2) := thetaShift_pos_eq 6 (-2) (by omega) (by omega)
      have ht2 : thetaShift 8 3 = PowerSeries.X ^ 8 * thetaShift 0 3 := thetaShift_pos_eq 8 3 (by omega) (by omega)
      norm_num at h1 h2 h3; linear_combination h1 - h2 - h3 - h10 - ht1 - ht2
    have hrdS2 : aldSShift 4 (-2) 2 =
        PowerSeries.X ^ 10 * (aldS 2 8 + 3 * alS 2 8) + 2 * PowerSeries.X ^ 8 * thetaShift 0 3 + PowerSeries.X ^ 6 * thetaShift 0 (-2) := by
      have h1 := aldSShift_neg 4 2 2
      have h2 := aldSShift_sub_shift 4 2 (-7) (Or.inr (by norm_num))
      have h3 := aldSShift_sub_shift 6 2 (-2) (Or.inr (by norm_num))
      have h4 := aldSShift_sub_shift 8 2 3 (Or.inr (by norm_num))
      have h5 := alSShift_sub_shift 6 2 (-2) (by omega) (by norm_num)
      have h6 := alSShift_sub_shift 8 2 3 (by omega) (by norm_num)
      have h10S : alSShift 10 2 8 = PowerSeries.X ^ 10 * alS 2 8 := alSShift_pos_eq 10 2 8 (by omega) (by omega) (by omega) (by omega)
      have h10D : aldSShift 10 2 8 = PowerSeries.X ^ 10 * aldS 2 8 := aldSShift_pos_eq 10 2 8 (by omega) (by omega) (by omega) (by omega)
      have ht1 : thetaShift 6 (-2) = PowerSeries.X ^ 6 * thetaShift 0 (-2) := thetaShift_pos_eq 6 (-2) (by omega) (by omega)
      have ht2 : thetaShift 8 3 = PowerSeries.X ^ 8 * thetaShift 0 3 := thetaShift_pos_eq 8 3 (by omega) (by omega)
      norm_num at h1 h2 h3 h4 h5 h6
      linear_combination h1 + h2 + h3 + h4 + h5 + 2 * h6 + 3 * h10S + h10D + ht1 + 2 * ht2
    have hrS3 : alSShift 4 (-1) 5 =
        -(PowerSeries.X ^ 7 * alS 1 5) - PowerSeries.X ^ 6 * E5 - PowerSeries.X ^ 5 * E5 := by
      have h1 := alSShift_neg 4 1 5 (Or.inr (by norm_num))
      have h2 := alSShift_sub_shift 5 1 (-5) (by omega) (by norm_num)
      have h3 := alSShift_sub_shift 6 1 0 (by omega) (by norm_num)
      have h7 : alSShift 7 1 5 = PowerSeries.X ^ 7 * alS 1 5 := alSShift_pos_eq 7 1 5 (by omega) (by omega) (by omega) (by omega)
      have ht1 : thetaShift 5 (-5) = PowerSeries.X ^ 5 * thetaShift 0 (-5) := thetaShift_pos_eq 5 (-5) (by omega) (by omega)
      have ht2 : thetaShift 6 0 = PowerSeries.X ^ 6 * thetaShift 0 0 := thetaShift_pos_eq 6 0 (by omega) (by omega)
      have ht3 : thetaShift 0 (-5) = thetaShift 0 0 := by simpa using thetaShift_symm 0 (-5)
      rw [htheta00] at ht2 ht3
      norm_num at h1 h2 h3; linear_combination h1 - h2 - h3 - h7 - ht1 - ht2 - PowerSeries.X ^ 5 * ht3
    have hrdS3 : aldSShift 4 (-1) 5 =
        PowerSeries.X ^ 7 * (aldS 1 5 + 3 * alS 1 5) + 2 * PowerSeries.X ^ 6 * E5 + PowerSeries.X ^ 5 * E5 := by
      have h1 := aldSShift_neg 4 1 5
      have h2 := aldSShift_sub_shift 4 1 (-10) (Or.inr (by norm_num))
      have h3 := aldSShift_sub_shift 5 1 (-5) (Or.inr (by norm_num))
      have h4 := aldSShift_sub_shift 6 1 0 (Or.inr (by norm_num))
      have h5 := alSShift_sub_shift 5 1 (-5) (by omega) (by norm_num)
      have h6 := alSShift_sub_shift 6 1 0 (by omega) (by norm_num)
      have h7S : alSShift 7 1 5 = PowerSeries.X ^ 7 * alS 1 5 := alSShift_pos_eq 7 1 5 (by omega) (by omega) (by omega) (by omega)
      have h7D : aldSShift 7 1 5 = PowerSeries.X ^ 7 * aldS 1 5 := aldSShift_pos_eq 7 1 5 (by omega) (by omega) (by omega) (by omega)
      have ht1 : thetaShift 5 (-5) = PowerSeries.X ^ 5 * thetaShift 0 (-5) := thetaShift_pos_eq 5 (-5) (by omega) (by omega)
      have ht2 : thetaShift 6 0 = PowerSeries.X ^ 6 * thetaShift 0 0 := thetaShift_pos_eq 6 0 (by omega) (by omega)
      have ht3 : thetaShift 0 (-5) = thetaShift 0 0 := by simpa using thetaShift_symm 0 (-5)
      rw [htheta00] at ht2 ht3
      norm_num at h1 h2 h3 h4 h5 h6
      linear_combination h1 + h2 + h3 + h4 + h5 + 2 * h6 + 3 * h7S + h7D + ht1 + PowerSeries.X ^ 5 * ht3 + 2 * ht2
    have heul0 : P1 * (thetaShift 0 (-2) + PowerSeries.X * thetaShift 0 3) = E5 * P2 := by
      have h := hthetaEul.1
      have h13 : thetaShift 1 3 = PowerSeries.X * thetaShift 0 3 := by
        simpa [pow_one] using thetaShift_pos_eq 1 3 (by omega) (by omega)
      rwa [h13] at h
    have hS1_2 : ss 2 0 3 =
        -(2 * PowerSeries.X ^ 4 * E5 ^ 2 * D0 + E5 ^ 2 * (2 * aldSShift 4 0 8 + alSShift 4 0 8)) := by
      linear_combination hS1.2.2
    have hc31 : PowerSeries.X * P2 * alS 1 5 = P1 * (alS 0 2 + PowerSeries.X ^ 3 * alS 2 8 + L1 + L2) := by
      have h1 := h12.2
      rw [hS1.1, hS1.2.1, hS2.1, hS3.1, hJ0_0, hJ0_1, hJm1_0, hJm1_1, hJm2_0, hJm2_1, hrS1, hrS2, hrS3] at h1
      apply ((hE5u.pow 2).mul (hP1u.mul hP2u)).mul_left_cancel
      apply ps_X_pow_cancel 22
      linear_combination h1 + PowerSeries.X ^ 21 * E5 ^ 2 * P1 * P2 * (1 + PowerSeries.X) * heul0
    have hc32 : PowerSeries.X * P2 * alG 1 5 =
        P1 * (alG0 2 + PowerSeries.X ^ 3 * alG 2 8 + 2 * D0 + D1 + D2 + (L1 + L2) ^ 2) := by
      rw [hS1.1, hS1.2.1, hS1_2, hS2.1, hS2.2, hS3.1, hS3.2,
        hJ0_1, hJ0_2, hJm1_0, hJm1_1, hJm1_2, hJm2_0, hJm2_1, hJm2_2,
        hrdS1, hrS1, hrS2, hrdS2, hrS3, hrdS3] at hd2
      have hcancel : E5 ^ 2 * P1 * P2 * (PowerSeries.X ^ 22 *
          (P1 * (alG0 2 + PowerSeries.X ^ 3 * (2 * aldS 2 8 + alS 2 8) + 2 * D0 + D1 + D2 + (L1 + L2) ^ 2) -
           PowerSeries.X * P2 * (2 * aldS 1 5 + alS 1 5))) = 0 := by
        linear_combination hd2
          + PowerSeries.X ^ 21 * E5 ^ 2 * P1 * P2 * ((3 + 2 * L1 + 2 * L2) + PowerSeries.X * (1 + 2 * L1 + 2 * L2)) * heul0
          - PowerSeries.X ^ 22 * E5 ^ 2 * P1 * P2 * (2 * (L1 + L2)) * hc31
      have h0 : PowerSeries.X ^ 22 *
          (P1 * (alG0 2 + PowerSeries.X ^ 3 * (2 * aldS 2 8 + alS 2 8) + 2 * D0 + D1 + D2 + (L1 + L2) ^ 2) -
           PowerSeries.X * P2 * (2 * aldS 1 5 + alS 1 5)) = 0 :=
        ((hE5u.pow 2).mul (hP1u.mul hP2u)).mul_left_cancel (by rw [mul_zero]; linear_combination hcancel)
      have h0' : P1 * (alG0 2 + PowerSeries.X ^ 3 * (2 * aldS 2 8 + alS 2 8) + 2 * D0 + D1 + D2 + (L1 + L2) ^ 2) -
          PowerSeries.X * P2 * (2 * aldS 1 5 + alS 1 5) = 0 :=
        ps_X_pow_cancel 22 (by rw [mul_zero]; exact h0)
      dsimp only [alG]; linear_combination -h0'
    exact ⟨hc31, hc32⟩
  have call4_eqs :
      PowerSeries.X ^ 2 * P1 * alS 2 5 = P2 * (PowerSeries.X * alS 1 4 - alS 0 1 - L1 + L2) ∧
      PowerSeries.X ^ 2 * P1 * alG 2 5 =
        P2 * (alG0 1 - PowerSeries.X * alG 1 4 + 2 * D0 + D1 + D2 + (L1 - L2) ^ 2) := by
    have h12 := hP01_4
    have hd2 := hP2_2
    dsimp only [shZ, pVal] at h12 hd2; norm_num at h12 hd2; rw [show Int.toNat 17 = 17 from rfl, show Int.toNat 21 = 21 from rfl, show Int.toNat 16 = 16 from rfl] at h12 hd2
    obtain ⟨⟨hJ0_0, hJ0_1, hJ0_2⟩, _, ⟨hJ2_0, hJ2_1, hJ2_2⟩, ⟨hJm1_0, hJm1_1, hJm1_2⟩, _⟩ := hJJ
    have hS1 := hSS_z (-1) (by norm_num)
    have hS2 := hSS_nz 2 5 (by omega) (by norm_num) (by norm_num)
    have hS3 := hSS_nz (-1) (-4) (by omega) (by norm_num) (by norm_num)
    norm_num at hS1 hS2 hS3
    have hrS1 : alSShift 4 0 4 = -(PowerSeries.X ^ 4 * (alS 0 1 + thetaShift 0 (-1) - 1)) := by
      have h4 : alSShift 4 0 4 = PowerSeries.X ^ 4 * alS 0 4 := alSShift_pos_eq 4 0 4 (by omega) (by omega) (by omega) (by omega)
      have hsh : alS 0 (-4) - alS 0 1 = thetaShift 0 (-4) - 1 := by simpa using alS0_sub_shift (-4)
      have hneg : alS 0 (-4) = -alS 0 4 := by simpa [alS] using alSShift_neg 0 0 (-4) (Or.inl rfl)
      have ht : thetaShift 0 (-4) = thetaShift 0 (-1) := by simpa using thetaShift_symm 0 (-4)
      linear_combination h4 - PowerSeries.X ^ 4 * (hsh - hneg + ht)
    have hrdS1 : 2 * aldSShift 4 0 4 + alSShift 4 0 4 =
        PowerSeries.X ^ 4 * (alG0 1 + 2 * alS 0 1 - 1 + thetaShift 0 (-1)) := by
      have h4D : aldSShift 4 0 4 = PowerSeries.X ^ 4 * aldS 0 4 := aldSShift_pos_eq 4 0 4 (by omega) (by omega) (by omega) (by omega)
      have h4S : alSShift 4 0 4 = PowerSeries.X ^ 4 * alS 0 4 := alSShift_pos_eq 4 0 4 (by omega) (by omega) (by omega) (by omega)
      have hd : aldS 0 (-1) - aldS 0 4 = alS 0 4 := by simpa [aldS, alS] using aldSShift_sub_shift 0 0 (-1) (Or.inl rfl)
      have hG0 : alG0 1 = 2 * aldS 0 1 + alS 0 1 := G0_eq_2dS_add_S 1 (Or.inl rfl)
      have hG0' : alG0 1 = aldS 0 1 + aldS 0 (-1) := rfl
      have hdm1 : aldS 0 (-1) = aldS 0 1 + alS 0 1 := by linear_combination hG0 - hG0'
      have hsh : alS 0 (-4) - alS 0 1 = thetaShift 0 (-4) - 1 := by simpa using alS0_sub_shift (-4)
      have hneg : alS 0 (-4) = -alS 0 4 := by simpa [alS] using alSShift_neg 0 0 (-4) (Or.inl rfl)
      have ht : thetaShift 0 (-4) = thetaShift 0 (-1) := by simpa using thetaShift_symm 0 (-4)
      linear_combination 2 * h4D + h4S - PowerSeries.X ^ 4 *
        (2 * hd + hG0 - 2 * hdm1 - hsh + hneg - ht)
    have hrS2 : alSShift 4 2 10 = PowerSeries.X ^ 2 * alS 2 5 := by
      have h := alSShift_sub_shift 2 2 5 (by omega) (by norm_num)
      rw [thetaShift_five] at h
      have h2 : alSShift 2 2 5 = PowerSeries.X ^ 2 * alS 2 5 := alSShift_pos_eq 2 2 5 (by omega) (by omega) (by omega) (by omega)
      norm_num at h; linear_combination -h + h2
    have hrdS2 : aldSShift 4 2 10 = PowerSeries.X ^ 2 * (aldS 2 5 - alS 2 5) := by
      have h := aldSShift_sub_shift 2 2 5 (Or.inr (by norm_num))
      have h2 : aldSShift 2 2 5 = PowerSeries.X ^ 2 * aldS 2 5 := aldSShift_pos_eq 2 2 5 (by omega) (by omega) (by omega) (by omega)
      norm_num at h; linear_combination -h + h2 - hrS2
    have hrS3 : alSShift 4 (-1) 1 = -(PowerSeries.X ^ 6 * alS 1 4) - PowerSeries.X ^ 5 * thetaShift 0 (-1) := by
      have h1 := alSShift_neg 4 1 1 (Or.inr (by norm_num))
      have h2 := alSShift_sub_shift 5 1 (-1) (by omega) (by norm_num)
      have h6 : alSShift 6 1 4 = PowerSeries.X ^ 6 * alS 1 4 := alSShift_pos_eq 6 1 4 (by omega) (by omega) (by omega) (by omega)
      have ht : thetaShift 5 (-1) = PowerSeries.X ^ 5 * thetaShift 0 (-1) := thetaShift_pos_eq 5 (-1) (by omega) (by omega)
      norm_num at h1 h2; linear_combination h1 - h2 - h6 - ht
    have hrdS3 : aldSShift 4 (-1) 1 = PowerSeries.X ^ 6 * (aldS 1 4 + 2 * alS 1 4) + PowerSeries.X ^ 5 * thetaShift 0 (-1) := by
      have h1 := aldSShift_neg 4 1 1
      have h2 := aldSShift_sub_shift 4 1 (-6) (Or.inr (by norm_num))
      have h3 := aldSShift_sub_shift 5 1 (-1) (Or.inr (by norm_num))
      have h4 := alSShift_sub_shift 5 1 (-1) (by omega) (by norm_num)
      have h6S : alSShift 6 1 4 = PowerSeries.X ^ 6 * alS 1 4 := alSShift_pos_eq 6 1 4 (by omega) (by omega) (by omega) (by omega)
      have h6D : aldSShift 6 1 4 = PowerSeries.X ^ 6 * aldS 1 4 := aldSShift_pos_eq 6 1 4 (by omega) (by omega) (by omega) (by omega)
      have ht : thetaShift 5 (-1) = PowerSeries.X ^ 5 * thetaShift 0 (-1) := thetaShift_pos_eq 5 (-1) (by omega) (by omega)
      norm_num at h1 h2 h3 h4; linear_combination h1 + h2 + h3 + h4 + 2 * h6S + h6D + ht
    have hS1_2 : ss 2 0 (-1) =
        -(2 * PowerSeries.X ^ 4 * E5 ^ 2 * D0 + E5 ^ 2 * (2 * aldSShift 4 0 4 + alSShift 4 0 4)) := by
      linear_combination hS1.2.2
    have hc41 : PowerSeries.X ^ 2 * P1 * alS 2 5 = P2 * (PowerSeries.X * alS 1 4 - alS 0 1 - L1 + L2) := by
      have h1 := h12.2
      rw [hS1.1, hS1.2.1, hS2.1, hS3.1, hJ0_0, hJ0_1, hJ2_0, hJ2_1, hJm1_0, hJm1_1, hrS1, hrS2, hrS3] at h1
      apply ((hE5u.pow 2).mul (hP1u.mul hP2u)).mul_left_cancel
      apply ps_X_pow_cancel 21
      linear_combination -h1
    have hc42 : PowerSeries.X ^ 2 * P1 * alG 2 5 =
        P2 * (alG0 1 - PowerSeries.X * alG 1 4 + 2 * D0 + D1 + D2 + (L1 - L2) ^ 2) := by
      rw [hS1.1, hS1.2.1, hS1_2, hS2.1, hS2.2, hS3.1, hS3.2,
        hJ0_1, hJ0_2, hJ2_0, hJ2_1, hJ2_2, hJm1_0, hJm1_1, hJm1_2,
        hrdS1, hrS1, hrS2, hrdS2, hrS3, hrdS3] at hd2
      have hcancel : E5 ^ 2 * P1 * P2 * (PowerSeries.X ^ 21 *
          (P2 * (alG0 1 - PowerSeries.X * (2 * aldS 1 4 + alS 1 4) + 2 * D0 + D1 + D2 + (L1 - L2) ^ 2) -
           PowerSeries.X ^ 2 * P1 * (2 * aldS 2 5 + alS 2 5))) = 0 := by
        linear_combination hd2 + PowerSeries.X ^ 21 * E5 ^ 2 * P1 * P2 * (2 * (L1 - L2)) * hc41
      have h0 : PowerSeries.X ^ 21 *
          (P2 * (alG0 1 - PowerSeries.X * (2 * aldS 1 4 + alS 1 4) + 2 * D0 + D1 + D2 + (L1 - L2) ^ 2) -
           PowerSeries.X ^ 2 * P1 * (2 * aldS 2 5 + alS 2 5)) = 0 :=
        ((hE5u.pow 2).mul (hP1u.mul hP2u)).mul_left_cancel (by rw [mul_zero]; linear_combination hcancel)
      have h0' : P2 * (alG0 1 - PowerSeries.X * (2 * aldS 1 4 + alS 1 4) + 2 * D0 + D1 + D2 + (L1 - L2) ^ 2) -
          PowerSeries.X ^ 2 * P1 * (2 * aldS 2 5 + alS 2 5) = 0 :=
        ps_X_pow_cancel 21 (by rw [mul_zero]; exact h0)
      dsimp only [alG]; linear_combination -h0'
    exact ⟨hc41, hc42⟩
  have call5_eqs :
      PowerSeries.X * P1 * alG 1 3 = P2 * (D0 + D1 + aldS 0 0) ∧
      PowerSeries.X ^ 2 * P2 * alG 2 6 = P1 * (D0 + D2 + aldS 0 0) := by
    obtain ⟨⟨_, hJ0_1, hJ0_2⟩, ⟨hJ1_0, hJ1_1, hJ1_2⟩, ⟨hJ2_0, hJ2_1, hJ2_2⟩,
      ⟨hJm1_0, hJm1_1, hJm1_2⟩, ⟨hJm2_0, hJm2_1, hJm2_2⟩⟩ := hJJ
    have hS0 := hSS_z 0 (by norm_num)
    norm_num at hS0
    have hrS0 : alSShift 4 0 5 = PowerSeries.X ^ 4 * (1 - E5) := by
      have h4 : alSShift 4 0 5 = PowerSeries.X ^ 4 * alS 0 5 := alSShift_pos_eq 4 0 5 (by omega) (by omega) (by omega) (by omega)
      have hsh : alS 0 0 - alS 0 5 = thetaShift 0 0 - 1 := by simpa using alS0_sub_shift 0
      rw [alS0_zero, htheta00] at hsh
      linear_combination h4 - PowerSeries.X ^ 4 * hsh
    have hrdS0 : aldSShift 4 0 5 = PowerSeries.X ^ 4 * (aldS 0 0 - 1 + E5) := by
      have h4D : aldSShift 4 0 5 = PowerSeries.X ^ 4 * aldS 0 5 := aldSShift_pos_eq 4 0 5 (by omega) (by omega) (by omega) (by omega)
      have hd : aldS 0 0 - aldS 0 5 = alS 0 5 := by simpa [aldS, alS] using aldSShift_sub_shift 0 0 0 (Or.inl rfl)
      have hsh : alS 0 0 - alS 0 5 = thetaShift 0 0 - 1 := by simpa using alS0_sub_shift 0
      rw [alS0_zero, htheta00] at hsh
      linear_combination h4D - PowerSeries.X ^ 4 * (hd - hsh)
    have hS0_1 : ss 1 0 0 = -(E5 ^ 2 * (PowerSeries.X ^ 4 * (1 - E5))) := by
      rw [hS0.2.1, hrS0]
    have hS0_2 : ss 2 0 0 =
        -(2 * PowerSeries.X ^ 4 * E5 ^ 2 * D0 + E5 ^ 2 * (PowerSeries.X ^ 4 * (1 - E5)) +
          2 * E5 ^ 2 * (PowerSeries.X ^ 4 * (aldS 0 0 - 1 + E5))) := by
      have h := hS0.2.2; rw [hrS0, hrdS0] at h; linear_combination h
    constructor
    ·
      have hd2 := hP2_3
      dsimp only [shZ, pVal] at hd2; norm_num at hd2; rw [show Int.toNat 18 = 18 from rfl, show Int.toNat 20 = 20 from rfl, show Int.toNat 17 = 17 from rfl] at hd2
      have hS2 := hSS_nz 1 3 (by omega) (by norm_num) (by norm_num)
      have hS3 := hSS_nz (-1) (-3) (by omega) (by norm_num) (by norm_num)
      norm_num at hS2 hS3
      have h13 : thetaShift 1 3 = PowerSeries.X * thetaShift 0 3 := by
        simpa [pow_one] using thetaShift_pos_eq 1 3 (by omega) (by omega)
      have hrS2 : alSShift 4 1 8 = PowerSeries.X ^ 3 * alS 1 3 - PowerSeries.X ^ 2 * thetaShift 1 3 := by
        have h := alSShift_sub_shift 3 1 3 (by omega) (by norm_num)
        have h3 : alSShift 3 1 3 = PowerSeries.X ^ 3 * alS 1 3 := alSShift_pos_eq 3 1 3 (by omega) (by omega) (by omega) (by omega)
        have ht : thetaShift 3 3 = PowerSeries.X ^ 3 * thetaShift 0 3 := thetaShift_pos_eq 3 3 (by omega) (by omega)
        norm_num at h; linear_combination -h + h3 - ht + PowerSeries.X ^ 2 * h13
      have hrdS2 : aldSShift 4 1 8 = PowerSeries.X ^ 3 * (aldS 1 3 - alS 1 3) + PowerSeries.X ^ 2 * thetaShift 1 3 := by
        have h := aldSShift_sub_shift 3 1 3 (Or.inr (by norm_num))
        have h3 : aldSShift 3 1 3 = PowerSeries.X ^ 3 * aldS 1 3 := aldSShift_pos_eq 3 1 3 (by omega) (by omega) (by omega) (by omega)
        norm_num at h; linear_combination -h + h3 - hrS2
      have hrS3 : alSShift 4 (-1) 2 = -(PowerSeries.X ^ 6 * alS 1 3) - PowerSeries.X ^ 5 * thetaShift 0 (-2) := by
        have h1 := alSShift_neg 4 1 2 (Or.inr (by norm_num))
        have h2 := alSShift_sub_shift 5 1 (-2) (by omega) (by norm_num)
        have h6 : alSShift 6 1 3 = PowerSeries.X ^ 6 * alS 1 3 := alSShift_pos_eq 6 1 3 (by omega) (by omega) (by omega) (by omega)
        have ht : thetaShift 5 (-2) = PowerSeries.X ^ 5 * thetaShift 0 (-2) := thetaShift_pos_eq 5 (-2) (by omega) (by omega)
        norm_num at h1 h2; linear_combination h1 - h2 - h6 - ht
      have hrdS3 : aldSShift 4 (-1) 2 = PowerSeries.X ^ 6 * (aldS 1 3 + 2 * alS 1 3) + PowerSeries.X ^ 5 * thetaShift 0 (-2) := by
        have h1 := aldSShift_neg 4 1 2
        have h2 := aldSShift_sub_shift 4 1 (-7) (Or.inr (by norm_num))
        have h3 := aldSShift_sub_shift 5 1 (-2) (Or.inr (by norm_num))
        have h4 := alSShift_sub_shift 5 1 (-2) (by omega) (by norm_num)
        have h6S : alSShift 6 1 3 = PowerSeries.X ^ 6 * alS 1 3 := alSShift_pos_eq 6 1 3 (by omega) (by omega) (by omega) (by omega)
        have h6D : aldSShift 6 1 3 = PowerSeries.X ^ 6 * aldS 1 3 := aldSShift_pos_eq 6 1 3 (by omega) (by omega) (by omega) (by omega)
        have ht : thetaShift 5 (-2) = PowerSeries.X ^ 5 * thetaShift 0 (-2) := thetaShift_pos_eq 5 (-2) (by omega) (by omega)
        norm_num at h1 h2 h3 h4; linear_combination h1 + h2 + h3 + h4 + 2 * h6S + h6D + ht
      rw [hS0.1, hS0_1, hS0_2, hS2.1, hS2.2, hS3.1, hS3.2,
        hJ0_1, hJ0_2, hJ1_0, hJ1_1, hJ1_2, hJm1_0, hJm1_1, hJm1_2,
        hrS2, hrdS2, hrS3, hrdS3] at hd2
      have hcancel : E5 ^ 2 * P1 ^ 2 * (PowerSeries.X ^ 22 *
          (2 * (PowerSeries.X * P1 * (2 * aldS 1 3 + alS 1 3) - P2 * (D0 + D1 + aldS 0 0)))) = 0 := by
        linear_combination -hd2 + PowerSeries.X ^ 22 * E5 ^ 2 * P1 ^ 2 * hthetaEul.1
      have h0 : PowerSeries.X ^ 22 *
          (2 * (PowerSeries.X * P1 * (2 * aldS 1 3 + alS 1 3) - P2 * (D0 + D1 + aldS 0 0))) = 0 :=
        ((hE5u.pow 2).mul (hP1u.pow 2)).mul_left_cancel (by rw [mul_zero]; exact hcancel)
      have h0' : 2 * (PowerSeries.X * P1 * (2 * aldS 1 3 + alS 1 3) - P2 * (D0 + D1 + aldS 0 0)) = 0 :=
        ps_X_pow_cancel 22 (by rw [mul_zero]; exact h0)
      have h0'' : PowerSeries.X * P1 * alG 1 3 - P2 * (D0 + D1 + aldS 0 0) = 0 :=
        psZ_nsmul_cancel (by norm_num : (2 : ℤ) ≠ 0) (by
          simp only [map_ofNat, mul_zero]; dsimp only [alG]; linear_combination h0')
      exact sub_eq_zero.1 h0''
    ·
      have hd2 := hP2_4
      dsimp only [shZ, pVal] at hd2; norm_num at hd2; rw [show Int.toNat 16 = 16 from rfl, show Int.toNat 20 = 20 from rfl, show Int.toNat 14 = 14 from rfl] at hd2
      have hS2 := hSS_nz 2 6 (by omega) (by norm_num) (by norm_num)
      have hS3 := hSS_nz (-2) (-6) (by omega) (by norm_num) (by norm_num)
      norm_num at hS2 hS3
      have hrS2 : alSShift 4 2 11 = PowerSeries.X ^ 2 * alS 2 6 - thetaShift 2 6 := by
        have h := alSShift_sub_shift 2 2 6 (by omega) (by norm_num)
        have h2 : alSShift 2 2 6 = PowerSeries.X ^ 2 * alS 2 6 := alSShift_pos_eq 2 2 6 (by omega) (by omega) (by omega) (by omega)
        norm_num at h; linear_combination -h + h2
      have hrdS2 : aldSShift 4 2 11 = PowerSeries.X ^ 2 * (aldS 2 6 - alS 2 6) + thetaShift 2 6 := by
        have h := aldSShift_sub_shift 2 2 6 (Or.inr (by norm_num))
        have h2 : aldSShift 2 2 6 = PowerSeries.X ^ 2 * aldS 2 6 := aldSShift_pos_eq 2 2 6 (by omega) (by omega) (by omega) (by omega)
        norm_num at h; linear_combination -h + h2 - hrS2
      have hrS3 : alSShift 4 (-2) (-1) = -(PowerSeries.X ^ 8 * alS 2 6) - PowerSeries.X ^ 6 * thetaShift 0 1 := by
        have h1 := alSShift_neg 4 2 (-1) (Or.inr (by norm_num))
        have h2 := alSShift_sub_shift 6 2 1 (by omega) (by norm_num)
        have h8 : alSShift 8 2 6 = PowerSeries.X ^ 8 * alS 2 6 := alSShift_pos_eq 8 2 6 (by omega) (by omega) (by omega) (by omega)
        have ht : thetaShift 6 1 = PowerSeries.X ^ 6 * thetaShift 0 1 := thetaShift_pos_eq 6 1 (by omega) (by omega)
        norm_num at h1 h2; linear_combination h1 - h2 - h8 - ht
      have hrdS3 : aldSShift 4 (-2) (-1) = PowerSeries.X ^ 8 * (aldS 2 6 + 2 * alS 2 6) + PowerSeries.X ^ 6 * thetaShift 0 1 := by
        have h1 := aldSShift_neg 4 2 (-1)
        have h2 := aldSShift_sub_shift 4 2 (-4) (Or.inr (by norm_num))
        have h3 := aldSShift_sub_shift 6 2 1 (Or.inr (by norm_num))
        have h4 := alSShift_sub_shift 6 2 1 (by omega) (by norm_num)
        have h8S : alSShift 8 2 6 = PowerSeries.X ^ 8 * alS 2 6 := alSShift_pos_eq 8 2 6 (by omega) (by omega) (by omega) (by omega)
        have h8D : aldSShift 8 2 6 = PowerSeries.X ^ 8 * aldS 2 6 := aldSShift_pos_eq 8 2 6 (by omega) (by omega) (by omega) (by omega)
        have ht : thetaShift 6 1 = PowerSeries.X ^ 6 * thetaShift 0 1 := thetaShift_pos_eq 6 1 (by omega) (by omega)
        norm_num at h1 h2 h3 h4; linear_combination h1 + h2 + h3 + h4 + 2 * h8S + h8D + ht
      rw [hS0.1, hS0_1, hS0_2, hS2.1, hS2.2, hS3.1, hS3.2,
        hJ0_1, hJ0_2, hJ2_0, hJ2_1, hJ2_2, hJm2_0, hJm2_1, hJm2_2,
        hrS2, hrdS2, hrS3, hrdS3] at hd2
      have hcancel : E5 ^ 2 * P2 ^ 2 * (PowerSeries.X ^ 20 *
          (2 * (PowerSeries.X ^ 2 * P2 * (2 * aldS 2 6 + alS 2 6) - P1 * (D0 + D2 + aldS 0 0)))) = 0 := by
        linear_combination -hd2 + PowerSeries.X ^ 20 * E5 ^ 2 * P2 ^ 2 * hthetaEul.2
      have h0 : PowerSeries.X ^ 20 *
          (2 * (PowerSeries.X ^ 2 * P2 * (2 * aldS 2 6 + alS 2 6) - P1 * (D0 + D2 + aldS 0 0))) = 0 :=
        ((hE5u.pow 2).mul (hP2u.pow 2)).mul_left_cancel (by rw [mul_zero]; exact hcancel)
      have h0' : 2 * (PowerSeries.X ^ 2 * P2 * (2 * aldS 2 6 + alS 2 6) - P1 * (D0 + D2 + aldS 0 0)) = 0 :=
        ps_X_pow_cancel 20 (by rw [mul_zero]; exact h0)
      have h0'' : PowerSeries.X ^ 2 * P2 * alG 2 6 - P1 * (D0 + D2 + aldS 0 0) = 0 :=
        psZ_nsmul_cancel (by norm_num : (2 : ℤ) ≠ 0) (by
          simp only [map_ofNat, mul_zero]; dsimp only [alG]; linear_combination h0')
      exact sub_eq_zero.1 h0''
  have Eq1A :
      P1 * (P2 * (2 * d5 2 ER1) - P1 * (2 * d5 1 ER1)) =
        -(2 * E5 ^ 2 * P2 * (1 + 5 * L2)) := by
    obtain ⟨h0, h1⟩ := call1_eqs
    obtain ⟨_, hER1_1, hER1_2, _, _⟩ := hER1
    rw [hER1_1, hER1_2]
    linear_combination -2 * h0 - 5 * h1
  have Eq1B :
      P2 * (P1 * (2 * d5 3 ER1) + P2 * (2 * d5 4 ER1)) =
        2 * E5 ^ 2 * P1 * (1 + 5 * L1) := by
    obtain ⟨h0, h1⟩ := call2_eqs
    obtain ⟨_, _, _, hER1_3, hER1_4⟩ := hER1
    rw [hER1_3, hER1_4]
    linear_combination 2 * h0 - 5 * h1
  have Eq1C :
      P1 * P2 * (2 * d5 0 ER1) + P2 ^ 2 * (2 * d5 1 ER1) -
          PowerSeries.X * P1 ^ 2 * (2 * d5 4 ER1) =
        -(2 * P1 * P2 * L2 * (3 + 10 * L1)) := by
    obtain ⟨h31, h32⟩ := call3_eqs
    obtain ⟨h41, h42⟩ := call4_eqs
    obtain ⟨hER1_0, hER1_1, _, _, hER1_4⟩ := hER1
    rw [hER1_0, hER1_1, hER1_4]
    linear_combination -(3 * P2) * h31 - (5 * P2) * h32 - (3 * P1) * h41 + (5 * P1) * h42
  have Eq2A : 2 * d5 2 ER2 = 0 := hER2.2.2.1
  have Eq2B :
      P2 * (P1 * (2 * d5 3 ER2) + P2 * (2 * d5 4 ER2)) - 10 * P2 ^ 2 * alG 1 3 =
        -(2 * E5 ^ 2 * P1 * (2 + 5 * L1)) := by
    obtain ⟨h0, h1⟩ := call2_eqs
    obtain ⟨_, _, _, hER2_3, hER2_4⟩ := hER2
    rw [hER2_3, hER2_4]
    linear_combination -4 * h0 + 5 * h1
  have Eq2D :
      P1 ^ 2 * alG 1 3 - PowerSeries.X * P2 ^ 2 * alG 2 6 = E5 ^ 4 := by
    obtain ⟨h5a, h5b⟩ := call5_eqs
    have hw := hweier
    apply ps_X_pow_cancel 1
    simp only [pow_one]
    linear_combination P1 * h5a - P2 * h5b + hw
  have Eq2C :
      P1 * P2 * (2 * d5 0 ER2) - PowerSeries.X * P1 ^ 2 * (2 * d5 4 ER2) +
          20 * PowerSeries.X * P1 ^ 2 * alG 1 3 =
        5 * PowerSeries.X * E5 ^ 4 - P1 * P2 * (L1 - L2) * (1 + 5 * (L1 - L2)) := by
    obtain ⟨h41, h42⟩ := call4_eqs
    obtain ⟨h5a, h5b⟩ := call5_eqs
    obtain ⟨hER2_0, _, _, _, hER2_4⟩ := hER2
    rw [hER2_0, hER2_4]
    linear_combination P1 * h41 - (5 * P1) * h42 + (5 * P1) * h5a + (5 * P2) * h5b +
      (5 * PowerSeries.X) * Eq2D
  exact ⟨Eq1A, Eq1B, Eq1C, Eq2A, alG 1 3, Eq2B, Eq2C, by
    rw [hER2.2.1]; linear_combination 10 * PowerSeries.X * Eq2D⟩

private lemma rw_h1_pair (ER1 ER2 : ℤ⟦X⟧) (d5 : ℕ → ℤ⟦X⟧ → ℤ⟦X⟧)
    (S1 S2 dS1 dS2 : ℤ → ℤ → ℤ⟦X⟧) (hS : S1 = S2) (hdS : dS1 = dS2)
    (h :
      (let G (s w : ℤ) := 2 * dS1 s w + S1 s w
       let G0 (w : ℤ) := dS1 0 w + dS1 0 (-w)
       2 * d5 0 ER1 = -(3 * S1 0 1) + 3 * S1 0 2 + 3 * X * S1 1 4 + 3 * X ^ 3 * S1 2 8 +
         5 * G0 2 - 5 * G0 1 + 5 * X * G 1 4 + 5 * X ^ 3 * G 2 8 ∧
       2 * d5 1 ER1 = -(3 * X * S1 1 5) - 5 * X * G 1 5 ∧
       2 * d5 2 ER1 = 3 * S1 1 1 - 3 * X * S1 2 4 - 5 * G 1 1 + 5 * X * G 2 4 ∧
       2 * d5 3 ER1 = -(3 * S1 1 2) - 3 * X ^ 2 * S1 2 7 + 5 * G 1 2 - 5 * X ^ 2 * G 2 7 ∧
       2 * d5 4 ER1 = 3 * X * S1 2 5 - 5 * X * G 2 5) ∧
      (let G (s w : ℤ) := 2 * dS1 s w + S1 s w
       let G0 (w : ℤ) := dS1 0 w + dS1 0 (-w)
       2 * d5 0 ER2 = S1 0 1 - X * S1 1 4 + 5 * G0 1 - 10 * dS1 0 0 - 5 * X * G 1 4 ∧
       2 * d5 1 ER2 = -(10 * X ^ 2 * G 2 6) ∧
       2 * d5 2 ER2 = 0 ∧
       2 * d5 3 ER2 = S1 1 2 + X ^ 2 * S1 2 7 - 5 * G 1 2 + 5 * X ^ 2 * G 2 7 ∧
       2 * d5 4 ER2 = -(X * S1 2 5) + 5 * X * G 2 5 + 10 * G 1 3)) :
    (let G (s w : ℤ) := 2 * dS2 s w + S2 s w
     let G0 (w : ℤ) := dS2 0 w + dS2 0 (-w)
     2 * d5 0 ER1 = -(3 * S2 0 1) + 3 * S2 0 2 + 3 * X * S2 1 4 + 3 * X ^ 3 * S2 2 8 +
       5 * G0 2 - 5 * G0 1 + 5 * X * G 1 4 + 5 * X ^ 3 * G 2 8 ∧
     2 * d5 1 ER1 = -(3 * X * S2 1 5) - 5 * X * G 1 5 ∧
     2 * d5 2 ER1 = 3 * S2 1 1 - 3 * X * S2 2 4 - 5 * G 1 1 + 5 * X * G 2 4 ∧
     2 * d5 3 ER1 = -(3 * S2 1 2) - 3 * X ^ 2 * S2 2 7 + 5 * G 1 2 - 5 * X ^ 2 * G 2 7 ∧
     2 * d5 4 ER1 = 3 * X * S2 2 5 - 5 * X * G 2 5) ∧
    (let G (s w : ℤ) := 2 * dS2 s w + S2 s w
     let G0 (w : ℤ) := dS2 0 w + dS2 0 (-w)
     2 * d5 0 ER2 = S2 0 1 - X * S2 1 4 + 5 * G0 1 - 10 * dS2 0 0 - 5 * X * G 1 4 ∧
     2 * d5 1 ER2 = -(10 * X ^ 2 * G 2 6) ∧
     2 * d5 2 ER2 = 0 ∧
     2 * d5 3 ER2 = S2 1 2 + X ^ 2 * S2 2 7 - 5 * G 1 2 + 5 * X ^ 2 * G 2 7 ∧
     2 * d5 4 ER2 = -(X * S2 2 5) + 5 * X * G 2 5 + 10 * G 1 3) := by
  subst hS; subst hdS; exact h

private lemma rw_h2_pair (E5 J1 J1' J2 J2' L1 L2 D1 D2 : ℤ⟦X⟧)
    (Jf : ℕ → ℤ → ℤ⟦X⟧) (th : ℤ → ℤ → ℤ⟦X⟧)
    (hJ1 : J1 = J1') (hJ2 : J2 = J2')
    (h :
      J1 * J2 * (D1 - D2) = X * E5 ^ 6 ∧
      (Jf 0 0 = 0 ∧ Jf 1 0 = -(E5 ^ 3) ∧ Jf 2 0 = -(E5 ^ 3)) ∧
      (Jf 1 1 = -(J1 * L1) ∧ Jf 2 1 = J1 * (L1 ^ 2 - D1)) ∧
      (Jf 1 2 = -(J2 * L2) ∧ Jf 2 2 = J2 * (L2 ^ 2 - D2)) ∧
      (Jf 0 (-1) = -J1 ∧ Jf 1 (-1) = -(J1 * (1 + L1)) ∧ Jf 2 (-1) = -(J1 * (1 + 2 * L1 + L1 ^ 2 - D1))) ∧
      (Jf 0 (-2) = -J2 ∧ Jf 1 (-2) = -(J2 * (1 + L2)) ∧ Jf 2 (-2) = -(J2 * (1 + 2 * L2 + L2 ^ 2 - D2))) ∧
      (J1 * (th 0 (-2) + th 1 3) = E5 * J2 ∧ J2 * (th 0 1 + th 2 6) = E5 * J1)) :
    J1' * J2' * (D1 - D2) = X * E5 ^ 6 ∧
    (Jf 0 0 = 0 ∧ Jf 1 0 = -(E5 ^ 3) ∧ Jf 2 0 = -(E5 ^ 3)) ∧
    (Jf 1 1 = -(J1' * L1) ∧ Jf 2 1 = J1' * (L1 ^ 2 - D1)) ∧
    (Jf 1 2 = -(J2' * L2) ∧ Jf 2 2 = J2' * (L2 ^ 2 - D2)) ∧
    (Jf 0 (-1) = -J1' ∧ Jf 1 (-1) = -(J1' * (1 + L1)) ∧ Jf 2 (-1) = -(J1' * (1 + 2 * L1 + L1 ^ 2 - D1))) ∧
    (Jf 0 (-2) = -J2' ∧ Jf 1 (-2) = -(J2' * (1 + L2)) ∧ Jf 2 (-2) = -(J2' * (1 + 2 * L2 + L2 ^ 2 - D2))) ∧
    (J1' * (th 0 (-2) + th 1 3) = E5 * J2' ∧ J2' * (th 0 1 + th 2 6) = E5 * J1') := by
  subst hJ1; subst hJ2; exact h

private lemma rw_h4_pair (E5 D0a D0b : ℤ⟦X⟧) (Jf : ℕ → ℤ → ℤ⟦X⟧) (Sf : ℕ → ℤ → ℤ → ℤ⟦X⟧)
    (S1 S2 dS1 dS2 : ℤ → ℤ → ℤ⟦X⟧) (hS : S1 = S2) (hdS : dS1 = dS2) (hD : D0a = D0b)
    (h :
      (∀ a u : ℤ, a ≠ 0 → |a| ≤ 2 → |u + 5| ≤ 11 →
        Sf 0 a u = Jf 0 a * S1 a (u + 5) ∧ Sf 1 a u = Jf 1 a * S1 a (u + 5) + Jf 0 a * dS1 a (u + 5)) ∧
      (∀ u : ℤ, |u + 5| ≤ 11 →
        Sf 0 0 u = X ^ 4 * E5 ^ 3 ∧ Sf 1 0 u = -(E5 ^ 3 * S1 0 (u + 5)) ∧
        Sf 2 0 u = -(2 * X ^ 4 * E5 ^ 3 * D0a + E5 ^ 3 * S1 0 (u + 5) + 2 * E5 ^ 3 * dS1 0 (u + 5)))) :
    (∀ a u : ℤ, a ≠ 0 → |a| ≤ 2 → |u + 5| ≤ 11 →
      Sf 0 a u = Jf 0 a * S2 a (u + 5) ∧ Sf 1 a u = Jf 1 a * S2 a (u + 5) + Jf 0 a * dS2 a (u + 5)) ∧
    (∀ u : ℤ, |u + 5| ≤ 11 →
      Sf 0 0 u = X ^ 4 * E5 ^ 3 ∧ Sf 1 0 u = -(E5 ^ 3 * S2 0 (u + 5)) ∧
      Sf 2 0 u = -(2 * X ^ 4 * E5 ^ 3 * D0b + E5 ^ 3 * S2 0 (u + 5) + 2 * E5 ^ 3 * dS2 0 (u + 5))) := by
  subst hS; subst hdS; subst hD; exact h

def H1 : Prop :=
  let eu : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let R1 : PowerSeries ℤ := mk fun n => NT 1 5 n - NT 4 5 n
  let R2 : PowerSeries ℤ := mk fun n => NT 2 5 n - NT 3 5 n
  let ER1 := eu * R1
  let ER2 := eu * R2
  let d5 : ℕ → PowerSeries ℤ → PowerSeries ℤ := fun r f => mk fun n => coeff (5 * n + r) f
  let S : ℤ → ℤ → PowerSeries ℤ := fun s w => mk fun q => ∑ m ∈ Icc (-((q : ℤ) + |s| + |w| + 5)) ((q : ℤ) + |s| + |w| + 5), if s = 0 ∧ m = 0 then 0 else let b : ℤ := 5 * (m * (3 * m + 1) / 2) + w * m; let d : ℤ := 5 * m + s; if 0 < d then (if b ≤ (q : ℤ) ∧ d ∣ ((q : ℤ) - b) then (if Even m then (1 : ℤ) else -1) else 0) else (if b - d ≤ (q : ℤ) ∧ (-d) ∣ ((q : ℤ) - b) then -(if Even m then (1 : ℤ) else -1) else 0)
  let dS : ℤ → ℤ → PowerSeries ℤ := fun s w => mk fun q => ∑ m ∈ Icc (-((q : ℤ) + |s| + |w| + 5)) ((q : ℤ) + |s| + |w| + 5), if s = 0 ∧ m = 0 then 0 else let b : ℤ := 5 * (m * (3 * m + 1) / 2) + w * m; let p : ℤ := |5 * m + s|; if p = 0 then 0 else if b + p ≤ (q : ℤ) ∧ p ∣ ((q : ℤ) - b) then (if Even m then (1 : ℤ) else -1) * (((q : ℤ) - b) / p) else 0
  let G : ℤ → ℤ → PowerSeries ℤ := fun s w => 2 * dS s w + S s w
  let G0 : ℤ → PowerSeries ℤ := fun w => dS 0 w + dS 0 (-w)
  (2 * d5 0 ER1 = -(3 * S 0 1) + 3 * S 0 2 + 3 * X * S 1 4 + 3 * X ^ 3 * S 2 8 + 5 * G0 2 - 5 * G0 1 + 5 * X * G 1 4 + 5 * X ^ 3 * G 2 8 ∧
   2 * d5 1 ER1 = -(3 * X * S 1 5) - 5 * X * G 1 5 ∧
   2 * d5 2 ER1 = 3 * S 1 1 - 3 * X * S 2 4 - 5 * G 1 1 + 5 * X * G 2 4 ∧
   2 * d5 3 ER1 = -(3 * S 1 2) - 3 * X ^ 2 * S 2 7 + 5 * G 1 2 - 5 * X ^ 2 * G 2 7 ∧
   2 * d5 4 ER1 = 3 * X * S 2 5 - 5 * X * G 2 5) ∧
  (2 * d5 0 ER2 = S 0 1 - X * S 1 4 + 5 * G0 1 - 10 * dS 0 0 - 5 * X * G 1 4 ∧
   2 * d5 1 ER2 = -(10 * X ^ 2 * G 2 6) ∧
   2 * d5 2 ER2 = 0 ∧
   2 * d5 3 ER2 = S 1 2 + X ^ 2 * S 2 7 - 5 * G 1 2 + 5 * X ^ 2 * G 2 7 ∧
   2 * d5 4 ER2 = -(X * S 2 5) + 5 * X * G 2 5 + 10 * G 1 3)

def H2 : Prop :=
  let eu : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let E5 : PowerSeries ℤ := mk fun n => if 5 ∣ n then coeff (n / 5) eu else 0
  let d5 : ℕ → PowerSeries ℤ → PowerSeries ℤ := fun r f => mk fun n => coeff (5 * n + r) f
  let sh : ℤ → ℤ := fun x => if x < 0 then -x else 0
  let Jf : ℕ → ℤ → PowerSeries ℤ := fun r a => mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if sh a + 5 * (k * (k - 1) / 2) + a * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) * k ^ r else 0
  let J1 := Jf 0 1
  let J2 := Jf 0 2
  let L1 : PowerSeries ℤ := mk fun n => ∑ d ∈ n.divisors, if d % 5 = 1 then (1 : ℤ) else if d % 5 = 4 then -1 else 0
  let L2 : PowerSeries ℤ := mk fun n => ∑ d ∈ n.divisors, if d % 5 = 2 then (1 : ℤ) else if d % 5 = 3 then -1 else 0
  let D : ℕ → PowerSeries ℤ := fun r => mk fun n => ∑ d ∈ n.divisors, if d % 5 = r ∨ d % 5 = (5 - r) % 5 then (n / d : ℤ) else 0
  let th : ℤ → ℤ → PowerSeries ℤ := fun s w => mk fun q => ∑ m ∈ Icc (-((q : ℤ) + |s| + |w| + 5)) ((q : ℤ) + |s| + |w| + 5), if s + 5 * (m * (3 * m + 1) / 2) + w * m = (q : ℤ) then (if Even m then (1 : ℤ) else -1) else 0
  (J1 * d5 0 eu = E5 * J2 ∧ J2 * d5 2 eu = -(E5 * J1)) →
  J1 * J2 * (D 1 - D 2) = X * E5 ^ 6 ∧
  (Jf 0 0 = 0 ∧ Jf 1 0 = -(E5 ^ 3) ∧ Jf 2 0 = -(E5 ^ 3)) ∧
  (Jf 1 1 = -(J1 * L1) ∧ Jf 2 1 = J1 * (L1 ^ 2 - D 1)) ∧
  (Jf 1 2 = -(J2 * L2) ∧ Jf 2 2 = J2 * (L2 ^ 2 - D 2)) ∧
  (Jf 0 (-1) = -J1 ∧ Jf 1 (-1) = -(J1 * (1 + L1)) ∧ Jf 2 (-1) = -(J1 * (1 + 2 * L1 + L1 ^ 2 - D 1))) ∧
  (Jf 0 (-2) = -J2 ∧ Jf 1 (-2) = -(J2 * (1 + L2)) ∧ Jf 2 (-2) = -(J2 * (1 + 2 * L2 + L2 ^ 2 - D 2))) ∧
  (J1 * (th 0 (-2) + th 1 3) = E5 * J2 ∧ J2 * (th 0 1 + th 2 6) = E5 * J1)

def H3 : Prop :=
  let sg (k : ℤ) : ℤ := if Even k then 1 else -1
  let eu : ℤ⟦X⟧ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), if k * (3 * k - 1) = 2 * (n : ℤ) then sg k else 0
  let E5 : ℤ⟦X⟧ := mk fun n => if 5 ∣ n then coeff (n / 5) eu else 0
  let sh (x : ℤ) : ℤ := if x < 0 then -x else 0
  let J (r : ℕ) (a : ℤ) : ℤ⟦X⟧ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if sh a + 5 * (k * (k - 1) / 2) + a * k = (n : ℤ) then sg k * k ^ r else 0
  let F (m k : ℤ) : ℤ := if k < 0 then 0 else ∑ t ∈ Icc (-k) m, if t * (t - 1) / 2 = k then sg t else 0
  let S (r : ℕ) (a u : ℤ) : ℤ⟦X⟧ := mk fun q => ∑ n ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15), ∑ m ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15), let e := (q : ℤ) - (4 + sh a) - u * n - a * m; if 5 ∣ e then m ^ r * F (m - n) (e / 5 - n * (n + m + 1)) else 0
  let j (d : ℤ) := if d = 1 ∨ d = 4 then J 0 1 else if d = 2 ∨ d = 3 then J 0 2 else if d = -1 ∨ d = -4 then -J 0 1 else -J 0 2
  let P (a b c : ℤ) :=
    let w x y z := X ^ (20 + (x - y) - sh x - sh y - sh z - sh (y - z)).toNat * j (y - z)
    let t0 x y z := w x y z * S 0 x (2 * x - y - z) * J 0 y * J 0 z
    let t1 x y z := let u := 2 * x - y - z; w x y z * (S 1 x u * J 0 y * J 0 z + S 0 x u * (J 1 y * J 0 z + J 0 y * J 1 z))
    t0 a b c + t0 b c a + t0 c a b = -(X ^ (24 - sh (a - b) - sh (b - c) - sh (c - a)).toNat * E5 ^ 3 * j (a - b) * j (b - c) * j (c - a)) ∧ t1 a b c + t1 b c a + t1 c a b = 0
  let Q (b c : ℤ) :=
    let w e d := X ^ (e - sh b - sh c - sh d).toNat * j d
    let s := S 0 0 (-b - c); let s1 := S 1 0 (-b - c); let g a d u := S 0 a u * J 0 d * J 2 0 + 2 * (S 1 a u * J 0 d + S 0 a u * J 1 d) * J 1 0
    w (20 - b) (b - c) * (S 2 0 (-b - c) * J 0 b * J 0 c + s * (J 2 b * J 0 c + J 0 b * J 2 c) + 2 * (s1 * (J 1 b * J 0 c + J 0 b * J 1 c) + s * J 1 b * J 1 c)) +
    w (20 + b - c) c * g b c (2 * b - c) + w (20 + c) (-b) * g c b (2 * c - b) = 0
  P 1 (-2) (-1) ∧ P 1 2 (-2) ∧ P 0 (-2) (-1) ∧ P 0 2 (-1) ∧ Q (-2) (-1) ∧ Q 2 (-1) ∧ Q 1 (-1) ∧ Q 2 (-2)

def H4 : Prop :=
  let sg (k : ℤ) : ℤ := if Even k then 1 else -1
  let eu : ℤ⟦X⟧ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), if k * (3 * k - 1) = 2 * (n : ℤ) then sg k else 0
  let E5 : ℤ⟦X⟧ := mk fun n => if 5 ∣ n then coeff (n / 5) eu else 0
  let E3 := E5 ^ 3
  let sh (x : ℤ) : ℤ := if x < 0 then -x else 0
  let J (r : ℕ) (a : ℤ) : ℤ⟦X⟧ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if sh a + 5 * (k * (k - 1) / 2) + a * k = (n : ℤ) then sg k * k ^ r else 0
  let F (m k : ℤ) : ℤ := if k < 0 then 0 else ∑ t ∈ Icc (-k) m, if t * (t - 1) / 2 = k then sg t else 0
  let S (r : ℕ) (a u : ℤ) : ℤ⟦X⟧ := mk fun q => ∑ n ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15), ∑ m ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15), let e := (q : ℤ) - (4 + sh a) - u * n - a * m; if 5 ∣ e then m ^ r * F (m - n) (e / 5 - n * (n + m + 1)) else 0
  let S4 (s w : ℤ) : ℤ⟦X⟧ := mk fun q => ∑ m ∈ Icc (-((q : ℤ) + 9 + |s| + |w|)) ((q : ℤ) + 9 + |s| + |w|), if s = 0 ∧ m = 0 then 0 else let b := 4 + 5 * (m * (3 * m + 1) / 2) + w * m; let d := 5 * m + s; if 0 < d then (if b ≤ (q : ℤ) ∧ d ∣ ((q : ℤ) - b) then sg m else 0) else (if b - d ≤ (q : ℤ) ∧ (-d) ∣ ((q : ℤ) - b) then -sg m else 0)
  let dS4 (s w : ℤ) : ℤ⟦X⟧ := mk fun q => ∑ m ∈ Icc (-((q : ℤ) + 9 + |s| + |w|)) ((q : ℤ) + 9 + |s| + |w|), if s = 0 ∧ m = 0 then 0 else let b := 4 + 5 * (m * (3 * m + 1) / 2) + w * m; let p := |5 * m + s|; if p = 0 then 0 else if b + p ≤ (q : ℤ) ∧ p ∣ ((q : ℤ) - b) then sg m * (((q : ℤ) - b) / p) else 0
  let D0 : ℤ⟦X⟧ := mk fun n => ∑ d ∈ n.divisors, if d % 5 = 0 then (n / d : ℤ) else 0
  (∀ a u : ℤ, a ≠ 0 → |a| ≤ 2 → |u + 5| ≤ 11 → S 0 a u = J 0 a * S4 a (u + 5) ∧ S 1 a u = J 1 a * S4 a (u + 5) + J 0 a * dS4 a (u + 5)) ∧
  (∀ u : ℤ, |u + 5| ≤ 11 → S 0 0 u = X ^ 4 * E3 ∧ S 1 0 u = -(E3 * S4 0 (u + 5)) ∧ S 2 0 u = -(2 * X ^ 4 * E3 * D0 + E3 * S4 0 (u + 5) + 2 * E3 * dS4 0 (u + 5)))

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2005_01272_R2_H2_R1.H3 := by
  intro h1 h2 h3 h4
  dsimp only [H1, H2, H3, H4, OMA.R_arxiv_2005_01272_R2_H2_R1.H3] at h1 h2 h3 h4 ⊢
  intro hbase
  let eu : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let E5 : PowerSeries ℤ := mk fun n => if 5 ∣ n then coeff (n / 5) eu else 0
  let J1 : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let J2 : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let P1 := Ring.inverse E5 * J1
  let P2 := Ring.inverse E5 * J2
  let L1 : PowerSeries ℤ := mk fun n => ∑ d ∈ n.divisors, if d % 5 = 1 then (1 : ℤ) else if d % 5 = 4 then -1 else 0
  let L2 : PowerSeries ℤ := mk fun n => ∑ d ∈ n.divisors, if d % 5 = 2 then (1 : ℤ) else if d % 5 = 3 then -1 else 0
  let D : ℕ → PowerSeries ℤ := fun r => mk fun n => ∑ d ∈ n.divisors, if d % 5 = r ∨ d % 5 = (5 - r) % 5 then (n / d : ℤ) else 0
  let R1 : PowerSeries ℤ := mk fun n => NT 1 5 n - NT 4 5 n
  let R2 : PowerSeries ℤ := mk fun n => NT 2 5 n - NT 3 5 n
  let ER1 := eu * R1
  let ER2 := eu * R2
  let d5 : ℕ → PowerSeries ℤ → PowerSeries ℤ := fun r f => mk fun n => coeff (5 * n + r) f
  let sh : ℤ → ℤ := fun x => if x < 0 then -x else 0
  let Jf : ℕ → ℤ → PowerSeries ℤ := fun r a => mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if sh a + 5 * (k * (k - 1) / 2) + a * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) * k ^ r else 0
  let F : ℤ → ℤ → ℤ := fun m k => if k < 0 then 0 else ∑ t ∈ Icc (-k) m, if t * (t - 1) / 2 = k then (if Even t then 1 else -1) else 0
  let Sf : ℕ → ℤ → ℤ → PowerSeries ℤ := fun r a u => mk fun q => ∑ n ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15), ∑ m ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15), let e := (q : ℤ) - (4 + sh a) - u * n - a * m; if 5 ∣ e then m ^ r * F (m - n) (e / 5 - n * (n + m + 1)) else 0
  let alTermS : ℤ → ℤ → ℤ → ℤ → ℕ → ℤ := fun s0 s w m q =>
    if s = 0 ∧ m = 0 then 0
    else
      let b : ℤ := s0 + 5 * (m * (3 * m + 1) / 2) + w * m
      let d : ℤ := 5 * m + s
      if 0 < d then
        if b ≤ (q : ℤ) ∧ d ∣ ((q : ℤ) - b) then (if Even m then 1 else -1) else 0
      else
        let pd : ℤ := -d
        if b + pd ≤ (q : ℤ) ∧ pd ∣ ((q : ℤ) - b) then -(if Even m then 1 else -1) else 0
  let alTermdS : ℤ → ℤ → ℤ → ℤ → ℕ → ℤ := fun s0 s w m q =>
    if s = 0 ∧ m = 0 then 0
    else
      let b : ℤ := s0 + 5 * (m * (3 * m + 1) / 2) + w * m
      let pd : ℤ := |5 * m + s|
      if pd = 0 then 0
      else if b + pd ≤ (q : ℤ) ∧ pd ∣ ((q : ℤ) - b) then
        (if Even m then 1 else -1) * (((q : ℤ) - b) / pd)
      else 0
  let alSShift : ℤ → ℤ → ℤ → PowerSeries ℤ := fun s0 s w =>
    PowerSeries.mk fun q =>
      let B : ℤ := (q : ℤ) + |s0| + |s| + |w| + 5
      ∑ m ∈ Finset.Icc (-B) B, alTermS s0 s w m q
  let aldSShift : ℤ → ℤ → ℤ → PowerSeries ℤ := fun s0 s w =>
    PowerSeries.mk fun q =>
      let B : ℤ := (q : ℤ) + |s0| + |s| + |w| + 5
      ∑ m ∈ Finset.Icc (-B) B, alTermdS s0 s w m q
  let thetaShift : ℤ → ℤ → PowerSeries ℤ := fun s0 w =>
    PowerSeries.mk fun q =>
      let B : ℤ := (q : ℤ) + |s0| + |w| + 5
      ∑ m ∈ Finset.Icc (-B) B,
        if s0 + 5 * (m * (3 * m + 1) / 2) + w * m = (q : ℤ) then (if Even m then (1 : ℤ) else -1) else 0
  have heuc : constantCoeff eu = 1 := by
    rw [← coeff_zero_eq_constantCoeff]; dsimp only [eu]; rw [coeff_mk]; decide
  have hE5c : constantCoeff E5 = 1 := by
    rw [← coeff_zero_eq_constantCoeff]; dsimp only [E5]; rw [coeff_mk, if_pos (dvd_zero 5), Nat.zero_div, coeff_zero_eq_constantCoeff, heuc]
  have hJ1c : constantCoeff J1 = 1 := by
    rw [← coeff_zero_eq_constantCoeff]; dsimp only [J1]; rw [coeff_mk]; decide
  have hJ2c : constantCoeff J2 = 1 := by
    rw [← coeff_zero_eq_constantCoeff]; dsimp only [J2]; rw [coeff_mk]; decide
  have hE5u : IsUnit E5 := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hE5c]; exact isUnit_one)
  have hJ1u : IsUnit J1 := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hJ1c]; exact isUnit_one)
  have hJ2u : IsUnit J2 := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hJ2c]; exact isUnit_one)
  have hE5inv : IsUnit (Ring.inverse E5) := by
    obtain ⟨u, hu⟩ := hE5u; rw [← hu, Ring.inverse_unit]; exact u⁻¹.isUnit
  have hP1u : IsUnit P1 := hE5inv.mul hJ1u
  have hP2u : IsUnit P2 := hE5inv.mul hJ2u
  have hEP1 : E5 * P1 = J1 := by dsimp only [P1]; rw [← mul_assoc, Ring.mul_inverse_cancel E5 hE5u, one_mul]
  have hEP2 : E5 * P2 = J2 := by dsimp only [P2]; rw [← mul_assoc, Ring.mul_inverse_cancel E5 hE5u, one_mul]
  have hJ1_eq : Jf 0 1 = J1 := by
    ext n; dsimp only [Jf, J1, sh]; rw [coeff_mk, coeff_mk]
    refine sum_congr rfl fun k _ => by simp
  have hJ2_eq : Jf 0 2 = J2 := by
    ext n; dsimp only [Jf, J2, sh]; rw [coeff_mk, coeff_mk]
    refine sum_congr rfl fun k _ => by simp
  have hD0_eq : (mk fun n => ∑ d ∈ n.divisors, if d % 5 = 0 then (n / d : ℤ) else 0) = D 0 := by
    ext n; dsimp only [D]; rw [coeff_mk, coeff_mk]
    refine sum_congr rfl fun d _ => by simp
  have hS0_eq : ∀ s w : ℤ,
      (mk fun q => ∑ m ∈ Icc (-((q : ℤ) + |s| + |w| + 5)) ((q : ℤ) + |s| + |w| + 5),
        if s = 0 ∧ m = 0 then 0 else let b : ℤ := 5 * (m * (3 * m + 1) / 2) + w * m; let d : ℤ := 5 * m + s;
        if 0 < d then (if b ≤ (q : ℤ) ∧ d ∣ ((q : ℤ) - b) then (if Even m then (1 : ℤ) else -1) else 0)
        else (if b - d ≤ (q : ℤ) ∧ (-d) ∣ ((q : ℤ) - b) then -(if Even m then (1 : ℤ) else -1) else 0)) = alSShift 0 s w := fun s w => by
    ext q; dsimp only [alSShift, alTermS]; rw [coeff_mk, coeff_mk]
    have hab : (q : ℤ) + |(0 : ℤ)| + |s| + |w| + 5 = (q : ℤ) + |s| + |w| + 5 := by simp
    rw [hab]; refine sum_congr rfl fun m _ => ?_; simp [sub_eq_add_neg]
  have hdS0_eq : ∀ s w : ℤ,
      (mk fun q => ∑ m ∈ Icc (-((q : ℤ) + |s| + |w| + 5)) ((q : ℤ) + |s| + |w| + 5),
        if s = 0 ∧ m = 0 then 0 else let b : ℤ := 5 * (m * (3 * m + 1) / 2) + w * m; let p : ℤ := |5 * m + s|;
        if p = 0 then 0 else if b + p ≤ (q : ℤ) ∧ p ∣ ((q : ℤ) - b) then (if Even m then (1 : ℤ) else -1) * (((q : ℤ) - b) / p) else 0) = aldSShift 0 s w := fun s w => by
    ext q; dsimp only [aldSShift, alTermdS]; rw [coeff_mk, coeff_mk]
    have hab : (q : ℤ) + |(0 : ℤ)| + |s| + |w| + 5 = (q : ℤ) + |s| + |w| + 5 := by simp
    rw [hab]; refine sum_congr rfl fun m _ => ?_; simp
  have hS4_eq : ∀ s w : ℤ,
      (mk fun q => ∑ m ∈ Icc (-((q : ℤ) + 9 + |s| + |w|)) ((q : ℤ) + 9 + |s| + |w|),
        if s = 0 ∧ m = 0 then 0 else let b : ℤ := 4 + 5 * (m * (3 * m + 1) / 2) + w * m; let d : ℤ := 5 * m + s;
        if 0 < d then (if b ≤ (q : ℤ) ∧ d ∣ ((q : ℤ) - b) then (if Even m then (1 : ℤ) else -1) else 0)
        else (if b - d ≤ (q : ℤ) ∧ (-d) ∣ ((q : ℤ) - b) then -(if Even m then (1 : ℤ) else -1) else 0)) = alSShift 4 s w := fun s w => by
    ext q; dsimp only [alSShift, alTermS]; rw [coeff_mk, coeff_mk]
    have hab : (q : ℤ) + |(4 : ℤ)| + |s| + |w| + 5 = (q : ℤ) + 9 + |s| + |w| := by norm_num; ring
    rw [hab]; refine sum_congr rfl fun m _ => ?_; simp [sub_eq_add_neg]
  have hdS4_eq : ∀ s w : ℤ,
      (mk fun q => ∑ m ∈ Icc (-((q : ℤ) + 9 + |s| + |w|)) ((q : ℤ) + 9 + |s| + |w|),
        if s = 0 ∧ m = 0 then 0 else let b : ℤ := 4 + 5 * (m * (3 * m + 1) / 2) + w * m; let p : ℤ := |5 * m + s|;
        if p = 0 then 0 else if b + p ≤ (q : ℤ) ∧ p ∣ ((q : ℤ) - b) then (if Even m then (1 : ℤ) else -1) * (((q : ℤ) - b) / p) else 0) = aldSShift 4 s w := fun s w => by
    ext q; dsimp only [aldSShift, alTermdS]; rw [coeff_mk, coeff_mk]
    have hab : (q : ℤ) + |(4 : ℤ)| + |s| + |w| + 5 = (q : ℤ) + 9 + |s| + |w| := by norm_num; ring
    rw [hab]
  have h1' :
      (let alS := alSShift 0; let aldS := aldSShift 0
       let alG : ℤ → ℤ → PowerSeries ℤ := fun s w => 2 * aldS s w + alS s w
       let alG0 : ℤ → PowerSeries ℤ := fun w => aldS 0 w + aldS 0 (-w)
       2 * d5 0 ER1 = -(3 * alS 0 1) + 3 * alS 0 2 + 3 * PowerSeries.X * alS 1 4 + 3 * PowerSeries.X ^ 3 * alS 2 8 +
         5 * alG0 2 - 5 * alG0 1 + 5 * PowerSeries.X * alG 1 4 + 5 * PowerSeries.X ^ 3 * alG 2 8 ∧
       2 * d5 1 ER1 = -(3 * PowerSeries.X * alS 1 5) - 5 * PowerSeries.X * alG 1 5 ∧
       2 * d5 2 ER1 = 3 * alS 1 1 - 3 * PowerSeries.X * alS 2 4 - 5 * alG 1 1 + 5 * PowerSeries.X * alG 2 4 ∧
       2 * d5 3 ER1 = -(3 * alS 1 2) - 3 * PowerSeries.X ^ 2 * alS 2 7 + 5 * alG 1 2 - 5 * PowerSeries.X ^ 2 * alG 2 7 ∧
       2 * d5 4 ER1 = 3 * PowerSeries.X * alS 2 5 - 5 * PowerSeries.X * alG 2 5) ∧
      (let alS := alSShift 0; let aldS := aldSShift 0
       let alG : ℤ → ℤ → PowerSeries ℤ := fun s w => 2 * aldS s w + alS s w
       let alG0 : ℤ → PowerSeries ℤ := fun w => aldS 0 w + aldS 0 (-w)
       2 * d5 0 ER2 = alS 0 1 - PowerSeries.X * alS 1 4 + 5 * alG0 1 - 10 * aldS 0 0 - 5 * PowerSeries.X * alG 1 4 ∧
       2 * d5 1 ER2 = -(10 * PowerSeries.X ^ 2 * alG 2 6) ∧
       2 * d5 2 ER2 = 0 ∧
       2 * d5 3 ER2 = alS 1 2 + PowerSeries.X ^ 2 * alS 2 7 - 5 * alG 1 2 + 5 * PowerSeries.X ^ 2 * alG 2 7 ∧
       2 * d5 4 ER2 = -(PowerSeries.X * alS 2 5) + 5 * PowerSeries.X * alG 2 5 + 10 * alG 1 3) := by
    exact rw_h1_pair ER1 ER2 d5 _ (alSShift 0) _ (aldSShift 0) (funext fun s => funext fun w => hS0_eq s w) (funext fun s => funext fun w => hdS0_eq s w) h1
  have h2_prem : Jf 0 1 * d5 0 eu = E5 * Jf 0 2 ∧ Jf 0 2 * d5 2 eu = -(E5 * Jf 0 1) := by
    rw [hJ1_eq, hJ2_eq]
    constructor
    · linear_combination E5 * hbase.2.1 - d5 0 eu * hEP1 + E5 * hEP2
    · linear_combination E5 * hbase.2.2.2.1 - d5 2 eu * hEP2 - E5 * hEP1
  have h2' := rw_h2_pair E5 (Jf 0 1) J1 (Jf 0 2) J2 L1 L2 (D 1) (D 2) Jf thetaShift hJ1_eq hJ2_eq (h2 h2_prem)
  have h4' :
      (∀ a u : ℤ, a ≠ 0 → |a| ≤ 2 → |u + 5| ≤ 11 →
        Sf 0 a u = Jf 0 a * alSShift 4 a (u + 5) ∧
        Sf 1 a u = Jf 1 a * alSShift 4 a (u + 5) + Jf 0 a * aldSShift 4 a (u + 5)) ∧
      (∀ u : ℤ, |u + 5| ≤ 11 →
        Sf 0 0 u = PowerSeries.X ^ 4 * E5 ^ 3 ∧
        Sf 1 0 u = -(E5 ^ 3 * alSShift 4 0 (u + 5)) ∧
        Sf 2 0 u = -(2 * PowerSeries.X ^ 4 * E5 ^ 3 * D 0 + E5 ^ 3 * alSShift 4 0 (u + 5) + 2 * E5 ^ 3 * aldSShift 4 0 (u + 5))) := by
    exact rw_h4_pair E5 _ (D 0) Jf Sf _ (alSShift 4) _ (aldSShift 4) (funext fun s => funext fun w => hS4_eq s w) (funext fun s => funext fun w => hdS4_eq s w) hD0_eq h4
  exact rank_eqs_core E5 J1 J2 P1 P2 L1 L2 (D 0) (D 1) (D 2) ER1 ER2 d5
    alSShift aldSShift thetaShift Jf Sf hE5u hP1u hP2u hEP1 hEP2 hJ1_eq hJ2_eq
    theta00_eq_E5 al_shifts_core h1'.1 h1'.2 h2' h3 h4'

end OMA.R_arxiv_2005_01272_R2_H2_R1_H3_R1
