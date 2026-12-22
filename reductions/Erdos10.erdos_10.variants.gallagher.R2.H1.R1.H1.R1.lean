import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R2_H1_R1

-- Reduction Erdos10.erdos_10.variants.gallagher.R2.H1.R1.H1.R1 of step Erdos10.erdos_10.variants.gallagher.R2.H1.R1.H1
-- Credit: @psweg01
-- H1: Gallagher (Invent. Math. 29, 1975) display (6), the high moment of primes times consecutive powers of 2;
--     same statement as display6Large_of_leaves in sthubbar/goldbach-lean (Palomar PALOMAR-2026-11-15-000003).
-- H2: Gallagher's Lemma 12, the Romanoff second moment.

/-! Gallagher's consecutive-power moments imply the binary block correlation bound. -/

/- A comparison of consecutive doubling phases. -/

open Finset
open scoped BigOperators

namespace OMA
namespace GallagherBlockComparison

private lemma unit_dist_sq {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) :
    ‖z - w‖ ^ 2 = 1 + ‖w‖ ^ 2 - 2 * (z * star w).re := by
  rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm z, ← Complex.sq_norm w, hz]
  norm_num

private lemma unit_mean_variance {B : ℕ} (hB : 0 < B) (z : ℕ → ℂ)
    (hz : ∀ r ∈ range B, ‖z r‖ = 1) :
    let w := (∑ r ∈ range B, z r) / (B : ℂ)
    ∑ r ∈ range B, ‖z r - w‖ ^ 2 = (B : ℝ) * (1 - ‖w‖ ^ 2) := by
  intro w
  have hBcomplex : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hsum : ∑ r ∈ range B, z r = (B : ℂ) * w := by
    dsimp [w]
    field_simp
  have hcross : ∑ r ∈ range B, (z r * star w).re = (B : ℝ) * ‖w‖ ^ 2 := by
    change (∑ r ∈ range B, Complex.reCLM (z r * star w)) = _
    rw [← map_sum Complex.reCLM, ← Finset.sum_mul, hsum, mul_assoc]
    simp [Complex.mul_conj, Complex.sq_norm]
  calc
    _ = ∑ r ∈ range B, (1 + ‖w‖ ^ 2 - 2 * (z r * star w).re) :=
      sum_congr rfl fun r hr => unit_dist_sq (hz r hr) w
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, hcross]
      simp
      ring

private lemma square_step {a b w : ℂ} (ha : ‖a‖ = 1) (hab : b = a ^ 2) :
    ‖a - 1‖ ^ 2 ≤ 2 * (‖a - w‖ ^ 2 + ‖b - w‖ ^ 2) := by
  have heq : ‖a - 1‖ = ‖a - b‖ := by
    rw [hab, show a - a ^ 2 = -(a * (a - 1)) by ring, norm_neg, norm_mul, ha, one_mul]
  have htri : ‖a - b‖ ≤ ‖a - w‖ + ‖b - w‖ := norm_sub_le_norm_sub_add_norm_sub a w b |>.trans_eq
    (by rw [norm_sub_rev w b])
  rw [heq]
  calc
    ‖a - b‖ ^ 2 ≤ (‖a - w‖ + ‖b - w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri _
    _ ≤ _ := by nlinarith [sq_nonneg (‖a - w‖ - ‖b - w‖)]

theorem block_re_lower {B : ℕ} (hB : 0 < B) (z : ℕ → ℂ)
    (hz : ∀ r, ‖z r‖ = 1) (hs : ∀ r, z (r + 1) = z r ^ 2) :
    let w := (∑ r ∈ range B, z r) / (B : ℂ)
    (B : ℝ) * (2 * ‖w‖ ^ 2 - 1) - 2 ≤ (∑ r ∈ range B, z r).re := by
  intro w
  let v : ℕ → ℝ := fun r => ‖z r - w‖ ^ 2
  have hv : ∀ r, 0 ≤ v r := fun r => sq_nonneg _
  have hshift : (∑ r ∈ range (B - 1), v (r + 1)) ≤ ∑ r ∈ range B, v r := by
    have h := Finset.sum_range_succ' v (B - 1)
    rw [show B - 1 + 1 = B by omega] at h
    linarith [hv 0]
  have hshort : (∑ r ∈ range (B - 1), v r) ≤ ∑ r ∈ range B, v r :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..)) fun r _ _ => hv r
  have hlast : ‖z (B - 1) - 1‖ ^ 2 ≤ 4 := by
    have h := norm_sub_le (z (B - 1)) 1
    rw [hz, norm_one] at h
    nlinarith [pow_le_pow_left₀ (norm_nonneg (z (B - 1) - 1)) h 2]
  have hsum : ∑ r ∈ range B, ‖z r - 1‖ ^ 2 ≤
      4 * (∑ r ∈ range B, v r) + 4 := by
    calc
      _ = (∑ r ∈ range (B - 1), ‖z r - 1‖ ^ 2) + ‖z (B - 1) - 1‖ ^ 2 := by
        conv_lhs => rw [← show B - 1 + 1 = B by omega, sum_range_succ]
      _ ≤ (∑ r ∈ range (B - 1), 2 * (v r + v (r + 1))) + 4 :=
        add_le_add (sum_le_sum fun r _ => square_step (hz r) (hs r)) hlast
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib]
        linarith
  have heq : ∑ r ∈ range B, ‖z r - 1‖ ^ 2 =
      2 * (B : ℝ) - 2 * (∑ r ∈ range B, z r).re := by
    calc
      _ = ∑ r ∈ range B, (2 - 2 * (z r).re) := by
        apply sum_congr rfl
        intro r _
        norm_num [unit_dist_sq (hz r) 1]
      _ = _ := by
        change (∑ r ∈ range B, (2 - 2 * Complex.reCLM (z r))) = _
        rw [sum_sub_distrib, ← mul_sum, ← map_sum Complex.reCLM]
        simp [mul_comm]
  rw [heq, unit_mean_variance hB z (fun r _ => hz r)] at hsum
  change _ ≤ (∑ r ∈ range B, z r).re
  linarith

theorem split_power {A U d : ℝ} {k l : ℕ} (hk : 0 < k) (hkl : 6 * l ≤ k)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hU : 0 ≤ U) (hd : 0 ≤ d) (hdmax : d ≤ 1 / 4)
    (h : 2 * A - 1 ≤ U + d) :
    A ^ k ≤ (1 + 4 * d) ^ (2 * l) * U ^ (2 * l) + ((3 / 4 : ℝ) ^ (k - 1)) * A := by
  by_cases hA3 : A ≤ 3 / 4
  · have hs : A ^ k ≤ ((3 / 4 : ℝ) ^ (k - 1)) * A := by
      conv_lhs => rw [← show k - 1 + 1 = k by omega, pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hA3 _) hA
    exact hs.trans (le_add_of_nonneg_left (by positivity))
  · have hU4 : 1 / 4 ≤ U := by linarith
    have hc : A ^ 3 ≤ 2 * A - 1 := by
      have hA2 : (3 / 4 : ℝ) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by norm_num) (le_of_not_ge hA3) 2
      have hprod := mul_nonneg (show 0 ≤ 1 - A by linarith) (show 0 ≤ A ^ 2 + A - 1 by linarith)
      nlinarith
    have hbase : A ^ 3 ≤ (1 + 4 * d) * U := by
      have hprod := mul_nonneg hd (show 0 ≤ 4 * U - 1 by linarith)
      linarith
    have hs : A ^ k ≤ (1 + 4 * d) ^ (2 * l) * U ^ (2 * l) := by
      calc
        _ ≤ A ^ (6 * l) := pow_le_pow_of_le_one hA hA1 hkl
        _ = (A ^ 3) ^ (2 * l) := by rw [← pow_mul]; ring_nf
        _ ≤ ((1 + 4 * d) * U) ^ (2 * l) := pow_le_pow_left₀ (by positivity) hbase _
        _ = _ := mul_pow ..
    exact hs.trans (le_add_of_nonneg_right (by positivity))

private lemma prod_le_mean_pow {k : ℕ} (hk : 0 < k) {f : ℕ → ℝ}
    (hf : ∀ j ∈ range k, 0 ≤ f j) :
    ∏ j ∈ range k, f j ≤ ((∑ j ∈ range k, f j) / k) ^ k := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have ham := Real.geom_mean_le_arith_mean (range k) (fun _ => 1) f
    (by simp) (by simpa using hkr) hf
  simp only [Real.rpow_one, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one] at ham
  have hp0 : 0 ≤ ∏ j ∈ range k, f j := prod_nonneg hf
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg hp0 _) ham k
  rwa [← Real.rpow_mul_natCast hp0, inv_mul_cancel₀ hkr.ne', Real.rpow_one] at hp

theorem sum_blocks {M : Type*} [AddCommMonoid M] (z : ℕ → M) (k B : ℕ) :
    ∑ j ∈ range k, ∑ r ∈ range B, z (j * B + r) = ∑ r ∈ range (k * B), z r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

theorem block_moment_comparison {k B L l : ℕ} (hk : 0 < k) (hB : 0 < B)
    (hL : k * B ≤ L) (hl : 6 * l ≤ k) (z : ℕ → ℂ)
    (hz : ∀ r, ‖z r‖ = 1) (hs : ∀ r, z (r + 1) = z r ^ 2)
    (hdmax : 2 * ((k + (L - k * B) : ℕ) : ℝ) / L ≤ 1 / 4) :
    let T := fun j => ∑ r ∈ range B, z (j * B + r)
    let A := (∑ j ∈ range k, (‖T j‖ / B) ^ 2) / (k : ℝ)
    let U := ‖∑ r ∈ range L, z r‖ / (L : ℝ)
    let d := 2 * ((k + (L - k * B) : ℕ) : ℝ) / L
    (∏ j ∈ range k, (‖T j‖ / B) ^ 2) ≤
      (1 + 4 * d) ^ (2 * l) * U ^ (2 * l) + ((3 / 4 : ℝ) ^ (k - 1)) * A := by
  intro T A U d
  let D := L - k * B
  have hD : k * B + D = L := Nat.add_sub_of_le hL
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hLr : (0 : ℝ) < L := by
    exact_mod_cast (Nat.mul_pos hk hB).trans_le hL
  have hDreal : (k : ℝ) * B + D = L := by exact_mod_cast hD
  have hV : (∑ j ∈ range k, (‖T j‖ / B) ^ 2) = (k : ℝ) * A := by
    dsimp [A]
    field_simp
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hA1 : A ≤ 1 := by
    apply (div_le_iff₀ hkr).2
    rw [one_mul]
    calc
      _ ≤ ∑ j ∈ range k, (1 : ℝ) := by
        apply sum_le_sum
        intro j _
        have hn : ‖T j‖ ≤ B := (norm_sum_le _ _).trans_eq (by simp [hz])
        have hquot : ‖T j‖ / (B : ℝ) ≤ 1 := (div_le_iff₀ hBr).2 (by simpa using hn)
        simpa only [one_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ ‖T j‖ / B) hquot 2
      _ = _ := by simp
  have hblocks : (k : ℝ) * B * (2 * A - 1) - 2 * k ≤
      (∑ r ∈ range (k * B), z r).re := by
    rw [← sum_blocks z k B]
    change _ ≤ Complex.reCLM (∑ j ∈ range k, T j)
    rw [map_sum]
    calc
      _ = ∑ j ∈ range k, ((B : ℝ) * (2 * (‖T j‖ / B) ^ 2 - 1) - 2) := by
        rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum, hV]
        simp
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        change _ ≤ (T j).re
        simpa only [T, norm_div, Complex.norm_natCast, Nat.add_assoc] using
          block_re_lower hB (fun r => z (j * B + r)) (fun r => hz _)
            (fun r => by rw [← Nat.add_assoc, hs])
  have htail : -(D : ℝ) ≤ (∑ r ∈ range D, z (k * B + r)).re := by
    change _ ≤ Complex.reCLM (∑ r ∈ range D, z (k * B + r))
    rw [map_sum]
    calc
      _ = ∑ r ∈ range D, (-1 : ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro r _
        have hh := Complex.abs_re_le_norm (z (k * B + r))
        rw [hz] at hh
        exact (abs_le.mp hh).1
  have hmain : (k : ℝ) * B * (2 * A - 1) - 2 * k - D ≤ ‖∑ r ∈ range L, z r‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [← hD, sum_range_add, Complex.add_re]
    linarith
  have hmain' : 2 * A - 1 ≤ U + d := by
    have hmul := mul_le_mul_of_nonneg_left (show 2 * A - 1 ≤ 1 by linarith)
      (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
    have hnorm : (L : ℝ) * U = ‖∑ r ∈ range L, z r‖ := by dsimp [U]; field_simp
    have hd : (L : ℝ) * d = 2 * ((k : ℝ) + D) := by
      dsimp [d, D]
      push_cast
      field_simp
    apply (le_of_mul_le_mul_left ?_ hLr)
    rw [mul_add, hnorm, hd]
    nlinarith
  exact (prod_le_mean_pow hk fun _ _ => sq_nonneg _).trans
    (split_power hk hl hA0 hA1 (by dsimp [U]; positivity) (by dsimp [d]; positivity) hdmax hmain')

end GallagherBlockComparison
end OMA

/- A lower bound for the truncated singular series on any finite shift family. -/

open Finset
open scoped BigOperators

namespace OMA.GallagherBlockComparison

private lemma dvd_dist_iff_mod_eq (p a b : ℕ) :
    p ∣ Nat.dist a b ↔ a % p = b % p := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    exact (Nat.modEq_iff_dvd' hab).symm
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba, eq_comm]
    exact (Nat.modEq_iff_dvd' hba).symm

private lemma product_kernel_lower {ι : Type*} (T : Finset ℕ) (hT : ∀ p ∈ T, 2 < p)
    (Q : Finset ι) (s : ι → ℕ) :
    (Q.card : ℝ) ^ 2 ≤
      ∑ t ∈ Q, ∑ u ∈ Q,
        ∏ p ∈ T, (if p ∣ Nat.dist (s t) (s u) then (p : ℝ) / ((p : ℝ) - 1)
          else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2) := by
  classical
  induction T using Finset.induction_on generalizing Q with
  | empty => simp [pow_two]
  | @insert p T hp ih =>
    let f : ι → ℕ := fun t => s t % p
    let A : ℕ → Finset ι := fun r => Q.filter (fun t => f t = r)
    let K : ι → ι → ℝ := fun t u =>
      ∏ q ∈ T, (if q ∣ Nat.dist (s t) (s u) then (q : ℝ) / ((q : ℝ) - 1)
        else (q : ℝ) * ((q : ℝ) - 2) / ((q : ℝ) - 1) ^ 2)
    let a : ℝ := (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2
    let b : ℝ := (p : ℝ) / ((p : ℝ) - 1) ^ 2
    have hp2 := hT p (mem_insert_self _ _)
    have hpr : (2 : ℝ) < p := by exact_mod_cast hp2
    have hp0 : 0 < p := by omega
    have hp0r : (0 : ℝ) < p := by positivity
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hab : a + b = (p : ℝ) / ((p : ℝ) - 1) := by
      dsimp [a, b]
      field_simp [hp1, hp0r.ne']
      ring
    have hcoef : a + b / (p : ℝ) = 1 := by
      dsimp [a, b]
      field_simp [hp1, hp0r.ne']
      ring
    have hlocal (t u : ι) :
        (if p ∣ Nat.dist (s t) (s u) then (p : ℝ) / ((p : ℝ) - 1) else a) =
          a + (if f t = f u then b else 0) := by
      have hiff : p ∣ Nat.dist (s t) (s u) ↔ f t = f u := dvd_dist_iff_mod_eq _ _ _
      by_cases h : f t = f u
      · rw [if_pos (hiff.mpr h), if_pos h, hab]
      · rw [if_neg (hiff.not.mpr h), if_neg h, add_zero]
    have hmap : (Q : Set ι).MapsTo f (range p : Set ℕ) := by
      intro t _
      exact mem_coe.mpr (mem_range.mpr (Nat.mod_lt _ hp0))
    have hpart :
        (∑ t ∈ Q, ∑ u ∈ Q, if f t = f u then K t u else 0) =
          ∑ r ∈ range p, ∑ t ∈ A r, ∑ u ∈ A r, K t u := by
      rw [← sum_fiberwise_of_maps_to hmap (fun t => ∑ u ∈ Q, if f t = f u then K t u else 0)]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro t ht
      have htr := (mem_filter.mp ht).2
      simp only [A, sum_filter, htr, eq_comm]
    have hcards : (Q.card : ℝ) = ∑ r ∈ range p, ((A r).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise hmap
    have hcs := sq_sum_le_card_mul_sum_sq (s := range p) (f := fun r => ((A r).card : ℝ))
    rw [card_range, ← hcards] at hcs
    have hsmall : (Q.card : ℝ) ^ 2 / p ≤ ∑ r ∈ range p, ∑ t ∈ A r, ∑ u ∈ A r, K t u := by
      have hd : (Q.card : ℝ) ^ 2 / p ≤ ∑ r ∈ range p, ((A r).card : ℝ) ^ 2 := by
        rw [div_le_iff₀ hp0r, mul_comm]
        exact hcs
      refine hd.trans ?_
      apply sum_le_sum
      intro r hr
      exact ih (fun q hq => hT q (mem_insert_of_mem hq)) (A r)
    have hwhole : (Q.card : ℝ) ^ 2 ≤ ∑ t ∈ Q, ∑ u ∈ Q, K t u :=
      ih (fun q hq => hT q (mem_insert_of_mem hq)) Q
    have hexpand :
        (∑ t ∈ Q, ∑ u ∈ Q, ∏ q ∈ insert p T,
            (if q ∣ Nat.dist (s t) (s u) then (q : ℝ) / ((q : ℝ) - 1)
              else (q : ℝ) * ((q : ℝ) - 2) / ((q : ℝ) - 1) ^ 2)) =
        a * (∑ t ∈ Q, ∑ u ∈ Q, K t u) +
        b * (∑ t ∈ Q, ∑ u ∈ Q, if f t = f u then K t u else 0) := by
      simp only [prod_insert hp]
      change (∑ t ∈ Q, ∑ u ∈ Q, (if p ∣ Nat.dist (s t) (s u) then _ else a) * K t u) = _
      simp only [hlocal, add_mul, sum_add_distrib, mul_sum]
      apply congrArg₂ (· + ·) rfl
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro u _
      split_ifs <;> simp
    rw [hexpand, hpart]
    calc
      _ = (a + b / p) * (Q.card : ℝ) ^ 2 := by rw [hcoef, one_mul]
      _ = a * (Q.card : ℝ) ^ 2 + b * ((Q.card : ℝ) ^ 2 / p) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hwhole ha)
        (mul_le_mul_of_nonneg_left hsmall hb)

theorem truncated_series_lower {ι : Type*} [DecidableEq ι] (R : ℕ) (Q : Finset ι) (s : ι → ℕ) :
    let G : ℕ → ℝ := fun d =>
      ∏ p ∈ (range (R + 1)).filter (fun p => p.Prime ∧ 2 < p),
        (if p ∣ d then (p : ℝ) / ((p : ℝ) - 1) else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2)
    (Q.card : ℝ) ^ 2 - (Q.card : ℝ) * G 0 ≤ ∑ t ∈ Q, ∑ u ∈ Q.erase t, G (Nat.dist (s t) (s u)) := by
  intro G
  have h := product_kernel_lower ((range (R + 1)).filter (fun p => p.Prime ∧ 2 < p))
    (fun p hp => (mem_filter.mp hp).2.2) Q s
  change (Q.card : ℝ) ^ 2 ≤ ∑ t ∈ Q, ∑ u ∈ Q, G (Nat.dist (s t) (s u)) at h
  have hsplit (t : ι) (ht : t ∈ Q) :
      ∑ u ∈ Q, G (Nat.dist (s t) (s u)) =
        G 0 + ∑ u ∈ Q.erase t, G (Nat.dist (s t) (s u)) := by
    rw [← add_sum_erase _ _ ht, Nat.dist_self]
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_const, nsmul_eq_mul] at h
  linarith

end OMA.GallagherBlockComparison

/- Fourier orthogonality for collision counts on finite indexed families. -/

open Finset MeasureTheory
open scoped BigOperators

namespace OMA.GallagherBlockComparison

theorem finite_collision_integral {ι : Type*} (F : Finset ι) (m : ι → ℕ) :
    let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * x)
    ∫ α in Set.Icc (0 : ℝ) 1, ‖∑ x ∈ F, e ((m x : ℝ) * α)‖ ^ 2 =
      ∑ x ∈ F, ∑ y ∈ F, if m x = m y then (1 : ℝ) else 0 := by
  intro e
  have hadd (x y : ℝ) : e (x + y) = e x * e y := by
    dsimp [e]
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hstar (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
    dsimp [e]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring
  have hec : Continuous e := by dsimp [e]; fun_prop
  have hint (n : ℤ) :
      ∫ α in (0 : ℝ)..1, e (n * α) = if n = 0 then 1 else 0 := by
    split_ifs with hn
    · subst n
      simp [e]
    · have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hc : (2 * Real.pi * Complex.I * n : ℂ) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero) hn'
      have hrearrange (α : ℝ) :
          e ((n : ℝ) * α) = Complex.exp ((2 * Real.pi * Complex.I * n) * α) := by
        dsimp [e]
        push_cast
        ring_nf
      simp_rw [hrearrange]
      rw [integral_exp_mul_complex hc]
      have hperiod : Complex.exp ((2 * Real.pi * Complex.I * n : ℂ) * (1 : ℝ)) = 1 := by
        rw [← Complex.exp_int_mul_two_pi_mul_I n]
        congr 1
        push_cast
        ring
      rw [hperiod]
      simp
  have hexpand (α : ℝ) :
      ((‖∑ x ∈ F, e ((m x : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
        ∑ x ∈ F, ∑ y ∈ F, e ((((m x : ℤ) - (m y : ℤ) : ℤ) : ℝ) * α) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [hstar, ← hadd]
    congr 1
    push_cast
    ring
  have hexpandInt :
      (∫ α in (0 : ℝ)..1, ((‖∑ x ∈ F, e ((m x : ℝ) * α)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ x ∈ F, ∑ y ∈ F, if m x = m y then (1 : ℂ) else 0 := by
    simp_rw [hexpand]
    have hc (x y : ι) :
        Continuous fun α => e ((((m x : ℤ) - (m y : ℤ) : ℤ) : ℝ) * α) :=
      hec.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_finsetSum (fun x _ =>
      (continuous_finsetSum _ (fun y _ => hc x y)).intervalIntegrable _ _)]
    apply sum_congr rfl
    intro x _
    rw [intervalIntegral.integral_finsetSum (fun y _ => (hc x y).intervalIntegrable _ _)]
    apply sum_congr rfl
    intro y _
    simp only [hint, sub_eq_zero, Int.ofNat_inj]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_ofReal] at hexpandInt
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
    using hexpandInt

end OMA.GallagherBlockComparison

/- Comparison of Fourier integrals for disjoint parts of a finite family. -/

open Finset MeasureTheory
open scoped BigOperators

namespace OMA.GallagherBlockComparison

theorem frequency_product {ι κ : Type*} (P : Finset ι) (V : Finset κ)
    (m : ι → ℕ) (n : κ → ℕ) (α : ℝ) :
    let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * x)
    (∑ p ∈ P, e ((m p : ℝ) * α)) * (∑ v ∈ V, e ((n v : ℝ) * α)) =
      ∑ a ∈ P ×ˢ V, e (((m a.1 + n a.2 : ℕ) : ℝ) * α) := by
  intro e
  rw [sum_product, sum_mul_sum]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro v _
  dsimp [e]
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem collision_sum_parts_le {ι κ : Type*} [DecidableEq ι] (J : Finset κ)
    (V : κ → Finset ι) (W : Finset ι)
    (hsub : ∀ j ∈ J, V j ⊆ W) (hdisj : (J : Set κ).PairwiseDisjoint V)
    (m : ι → ℕ) :
    (∑ j ∈ J, ∑ x ∈ V j, ∑ y ∈ V j, if m x = m y then (1 : ℝ) else 0) ≤
      ∑ x ∈ W, ∑ y ∈ W, if m x = m y then (1 : ℝ) else 0 := by
  classical
  have hd : (J : Set κ).PairwiseDisjoint (fun j => V j ×ˢ V j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro a hai haj
    exact (Finset.disjoint_left.mp (hdisj hi hj hij)) (mem_product.mp hai).1 (mem_product.mp haj).1
  let c : ι × ι → ℝ := fun a => if m a.1 = m a.2 then 1 else 0
  rw [← sum_product (f := c)]
  have hrewrite (j : κ) : (∑ x ∈ V j, ∑ y ∈ V j, if m x = m y then (1 : ℝ) else 0) =
      ∑ a ∈ V j ×ˢ V j, c a := (sum_product (V j) (V j) c).symm
  simp_rw [hrewrite]
  rw [← sum_biUnion hd]
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp ha
    exact mem_product.mpr ⟨hsub j hj (mem_product.mp hj').1, hsub j hj (mem_product.mp hj').2⟩
  · intro a _ _
    dsimp [c]
    split_ifs <;> norm_num

theorem block_first_moments_le {k B L : ℕ} (_hB : 0 < B) (hL : k * B ≤ L) (P : Finset ℕ) :
    let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * x)
    let S := fun α => ∑ p ∈ P, e ((p : ℝ) * α)
    let T := fun j α => ∑ r ∈ range B, e ((2 : ℝ) ^ (j * B + r + 1) * α)
    let G := fun α => ∑ r ∈ Icc 1 L, e ((2 : ℝ) ^ r * α)
    (∑ j ∈ range k, ∫ α in Set.Icc (0 : ℝ) 1, ‖S α * T j α‖ ^ 2) ≤
      ∫ α in Set.Icc (0 : ℝ) 1, ‖S α * G α‖ ^ 2 := by
  intro e S T G
  let V := fun j : ℕ => (range B).image (fun r => j * B + r + 1)
  have hsub : ∀ j ∈ range k, V j ⊆ Icc 1 L := by
    intro j hj a ha
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
    have hjk : j + 1 ≤ k := mem_range.mp hj
    have hrB := mem_range.mp hr
    have hproduct := Nat.mul_le_mul_right B hjk
    rw [Nat.add_mul, one_mul] at hproduct
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hd : (range k : Set ℕ).PairwiseDisjoint V := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro a hai haj
    obtain ⟨b, hb, hba⟩ := mem_image.mp hai
    obtain ⟨c, hc, hca⟩ := mem_image.mp haj
    have heq : i * B + b = j * B + c := by omega
    have heq := congrArg (· / B) heq
    have hb' := OMA.R_Erdos10_erdos_10_variants_gallagher_R2_H1_R1.block_div (j := i) (mem_range.mp hb)
    have hc' := OMA.R_Erdos10_erdos_10_variants_gallagher_R2_H1_R1.block_div (j := j) (mem_range.mp hc)
    rw [hb', hc'] at heq
    exact hij heq
  have hsubP : ∀ j ∈ range k, P ×ˢ V j ⊆ P ×ˢ Icc 1 L := by
    intro j hj x hx
    obtain ⟨hp, hv⟩ := mem_product.mp hx
    exact mem_product.mpr ⟨hp, hsub j hj hv⟩
  have hdP : (range k : Set ℕ).PairwiseDisjoint (fun j => P ×ˢ V j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro a hai haj
    exact (Finset.disjoint_left.mp (hd hi hj hij)) (mem_product.mp hai).2 (mem_product.mp haj).2
  have hT (j : ℕ) (α : ℝ) :
      T j α = ∑ r ∈ V j, e (((2 ^ r : ℕ) : ℝ) * α) := by
    dsimp [T, V]
    rw [sum_image (fun a _ b _ hab => by omega)]
    push_cast
    rfl
  have hEq j (α : ℝ) : S α * T j α =
      ∑ a ∈ P ×ˢ V j, e (((a.1 + 2 ^ a.2 : ℕ) : ℝ) * α) := by
    rw [hT]
    exact frequency_product P (V j) id (fun r => 2 ^ r) α
  have hEqG (α : ℝ) : S α * G α =
      ∑ a ∈ P ×ˢ Icc 1 L, e (((a.1 + 2 ^ a.2 : ℕ) : ℝ) * α) := by
    have hr := frequency_product P (Icc 1 L) id (fun r => 2 ^ r) α
    simpa [S, G, e, Nat.cast_pow] using hr
  let m : ℕ × ℕ → ℕ := fun a => a.1 + 2 ^ a.2
  have hcounts (j : ℕ) :
      (∫ α in Set.Icc (0 : ℝ) 1, ‖S α * T j α‖ ^ 2) =
        ∑ x ∈ P ×ˢ V j, ∑ y ∈ P ×ˢ V j, if m x = m y then (1 : ℝ) else 0 := by
    simp_rw [hEq]
    exact finite_collision_integral (P ×ˢ V j) m
  have hcountG :
      (∫ α in Set.Icc (0 : ℝ) 1, ‖S α * G α‖ ^ 2) =
        ∑ x ∈ P ×ˢ Icc 1 L, ∑ y ∈ P ×ˢ Icc 1 L, if m x = m y then (1 : ℝ) else 0 := by
    simp_rw [hEqG]
    exact finite_collision_integral (P ×ˢ Icc 1 L) m
  simp_rw [hcounts, hcountG]
  exact collision_sum_parts_le (range k) (fun j => P ×ˢ V j) (P ×ˢ Icc 1 L) hsubP hdP
    (fun a => a.1 + 2 ^ a.2)

end OMA.GallagherBlockComparison

/- The prime-pair correlation as a subcount of Fourier collisions. -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace OMA.GallagherBlockComparison

open OMA.R_Erdos10_erdos_10_variants_gallagher_R2_H1_R1 (mem_pi block_inj mem_family card_family)

private lemma sum_two_pow_lt (m : ℕ) : ∑ i ∈ range m, 2 ^ i < 2 ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    omega

private lemma shift_lt_two_pow {k B : ℕ} {t : Multiset ℕ}
    (ht : t ∈ (Fintype.piFinset (fun _ : Fin k => range B)).image
      (fun f => Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j))) :
    (t.map (fun i : ℕ => 2 ^ i)).sum < 2 ^ (k * B) := by
  obtain ⟨f, hf, rfl⟩ := mem_image.1 ht
  have hf' := mem_pi hf
  let V : Finset ℕ := univ.map ⟨fun j : Fin k => (j : ℕ) * B + f j, block_inj hf'⟩
  change ∑ i ∈ V, 2 ^ i < _
  have hsub : V ⊆ range (k * B) := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := mem_map.1 hx
    have hj := Nat.mul_le_mul_right B (show (j : ℕ) + 1 ≤ k from j.isLt)
    rw [Nat.add_mul, one_mul] at hj
    exact mem_range.2 (by dsimp; specialize hf' j; omega)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans_lt (sum_two_pow_lt _)

private lemma phase_sum_mul {ι : Type*} (F : Finset ι) (m : ι → ℕ) (α : ℝ) :
    let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * x)
    e (((∑ i ∈ F, m i : ℕ) : ℝ) * α) = ∏ i ∈ F, e ((m i : ℝ) * α) := by
  intro e
  classical
  induction F using Finset.induction_on with
  | empty => simp [e]
  | @insert j F hj ih =>
    rw [sum_insert hj, prod_insert hj, ← ih]
    dsimp [e]
    rw [← Complex.exp_add]
    push_cast
    ring_nf

theorem block_factor (k B : ℕ) (α : ℝ) :
    let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * x)
    let Q := (Fintype.piFinset (fun _ : Fin k => range B)).image
      (fun f => univ.val.map (fun j : Fin k => (j : ℕ) * B + f j))
    let s : Multiset ℕ → ℕ := fun t => (t.map (fun i : ℕ => 2 ^ i)).sum
    (∑ t ∈ Q, e (((2 * s t : ℕ) : ℝ) * α)) =
      ∏ j : Fin k, ∑ r ∈ range B, e ((2 : ℝ) ^ ((j : ℕ) * B + r + 1) * α) := by
  intro e Q s
  have hinj : Set.InjOn (fun f : Fin k → ℕ => univ.val.map (fun j : Fin k => (j : ℕ) * B + f j))
      ↑(Fintype.piFinset (fun _ : Fin k => range B)) := by
    apply injOn_of_card_image_eq
    rw [card_family, Fintype.card_piFinset]
    simp
  dsimp only [Q]
  rw [sum_image (fun x hx y hy h => hinj hx hy h), prod_univ_sum]
  apply sum_congr rfl
  intro f _
  have hs : s (univ.val.map (fun j : Fin k => (j : ℕ) * B + f j)) =
      ∑ j : Fin k, 2 ^ ((j : ℕ) * B + f j) := by
    dsimp only [s]
    rw [Multiset.map_map]
    rfl
  rw [hs, mul_sum]
  have h := phase_sum_mul (univ : Finset (Fin k))
    (fun j => 2 * 2 ^ ((j : ℕ) * B + f j)) α
  simp only [← pow_succ', Nat.cast_pow, Nat.cast_ofNat] at h ⊢
  exact h

private lemma prime_pair_le {N M a b : ℕ} (hN : 0 < N) (hab : a ≤ b) (hbM : b < M) :
    let X := 2 * (N + M)
    let v := fun j : ℕ => if (2 * j + 1).Prime then Real.log (2 * j + 1 : ℕ) / 2 else 0
    let P := (range (X + 1)).filter Nat.Prime
    (∑ j ∈ range N, v j * v (j + Nat.dist a b)) ≤ Real.log X ^ 2 / 4 *
      (∑ p ∈ P, ∑ q ∈ P, if p + 2 * a = q + 2 * b then (1 : ℝ) else 0) := by
  intro X v P
  rw [Nat.dist_eq_sub_of_le hab]
  let d := b - a
  let J := (range N).filter (fun j => (2 * j + 1).Prime ∧ (2 * (j + d) + 1).Prime)
  let K := (P ×ˢ P).filter (fun x => x.1 + 2 * a = x.2 + 2 * b)
  have hc : J.card ≤ K.card := by
    apply card_le_card_of_injOn (fun j => (2 * (j + d) + 1, 2 * j + 1))
    · intro j hj
      obtain ⟨hjN, hp, hq⟩ := mem_filter.mp (mem_coe.mp hj)
      have hjN := mem_range.mp hjN
      apply mem_coe.mpr
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [d, X]; omega), hq⟩
      · exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [X]; omega), hp⟩
      · dsimp [d]
        omega
    · intro i hi j hj hij
      have hh := congrArg Prod.snd hij
      dsimp at hh
      omega
  have hlog0 : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by dsimp [X]; omega))
  have hlog_bound (j : ℕ) (hj : 2 * j + 1 ≤ X) :
      0 ≤ v j ∧ v j ≤ Real.log (X : ℝ) / 2 := by
    dsimp [v]
    split_ifs with h
    · have hpos : (0 : ℝ) < (2 * j + 1 : ℕ) := by positivity
      have hle : ((2 * j + 1 : ℕ) : ℝ) ≤ X := by exact_mod_cast hj
      have hlog := Real.log_le_log hpos hle
      exact ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * j + 1 by omega))) (by norm_num), by linarith⟩
    · exact ⟨le_rfl, by positivity⟩
  have hrw : (∑ j ∈ range N, v j * v (j + d)) = ∑ j ∈ J, v j * v (j + d) := by
    dsimp only [J]
    rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    dsimp [v]
    split_ifs <;> simp_all
  have hcrw : (K.card : ℝ) =
      ∑ p ∈ P, ∑ q ∈ P, if p + 2 * a = q + 2 * b then (1 : ℝ) else 0 := by
    dsimp only [K]
    rw [card_eq_sum_ones, sum_filter, Nat.cast_sum]
    rw [sum_product]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    split_ifs <;> norm_num
  change (∑ j ∈ range N, v j * v (j + d)) ≤ _
  rw [hrw, ← hcrw]
  calc
    _ ≤ ∑ j ∈ J, Real.log X ^ 2 / 4 := by
      apply sum_le_sum
      intro j hj
      have hjN := mem_range.mp (mem_filter.mp hj).1
      have h₁ := hlog_bound j (by dsimp [X]; omega)
      have h₂ := hlog_bound (j + d) (by dsimp [X, d]; omega)
      have h := mul_le_mul h₁.2 h₂.2 h₂.1 (div_nonneg hlog0 (by norm_num))
      convert h using 1
      ring
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)

theorem correlation_le_integral {N k B : ℕ} (hN : 0 < N) :
    let X := 2 * (N + 2 ^ (k * B))
    let P := (range (X + 1)).filter Nat.Prime
    let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * x)
    let S := fun α => ∑ p ∈ P, e ((p : ℝ) * α)
    let T := fun j α => ∑ r ∈ range B, e ((2 : ℝ) ^ (j * B + r + 1) * α)
    let v := fun j : ℕ => if (2 * j + 1).Prime then Real.log (2 * j + 1 : ℕ) / 2 else 0
    let Q := (Fintype.piFinset (fun _ : Fin k => range B)).image
      (fun f => univ.val.map (fun j : Fin k => (j : ℕ) * B + f j))
    let s : Multiset ℕ → ℕ := fun t => (t.map (fun i : ℕ => 2 ^ i)).sum
    (∑ t ∈ Q, ∑ u ∈ Q.erase t, ∑ j ∈ range N, v j * v (j + Nat.dist (s t) (s u))) ≤
      Real.log X ^ 2 / 4 * (∫ α in Set.Icc (0 : ℝ) 1, ‖S α * ∏ j ∈ range k, T j α‖ ^ 2) := by
  intro X P e S T v Q s
  let f : ℕ × Multiset ℕ → ℕ := fun x => x.1 + 2 * s x.2
  let D : ℕ → ℕ → ℝ := fun a b =>
    ∑ p ∈ P, ∑ q ∈ P, if p + 2 * a = q + 2 * b then 1 else 0
  have hD (a b : ℕ) : D a b = D b a := by
    dsimp [D]
    rw [sum_comm]
    simp_rw [eq_comm]
  have hD0 (a b : ℕ) : 0 ≤ D a b := by
    apply sum_nonneg
    intro p hp
    apply sum_nonneg
    intro q hq
    split_ifs <;> norm_num
  have hbound t (ht : t ∈ Q) u (hu : u ∈ Q) :
      (∑ j ∈ range N, v j * v (j + Nat.dist (s t) (s u))) ≤ Real.log X ^ 2 / 4 * D (s t) (s u) := by
    rcases le_total (s t) (s u) with h | h
    · exact prime_pair_le hN h (shift_lt_two_pow hu)
    · rw [Nat.dist_comm, hD]
      exact prime_pair_le hN h (shift_lt_two_pow ht)
  have hfactor (α : ℝ) : S α * (∏ j ∈ range k, T j α) =
      ∑ x ∈ P ×ˢ Q, e ((f x : ℝ) * α) := by
    have he := block_factor k B α
    change ∑ t ∈ Q, e (((2 * s t : ℕ) : ℝ) * α) = ∏ j : Fin k, T j α at he
    rw [Fin.prod_univ_eq_prod_range (fun j => T j α) k] at he
    rw [← he]
    exact frequency_product P Q id (fun t => 2 * s t) α
  have hcount :
      (∫ α in Set.Icc (0 : ℝ) 1, ‖S α * ∏ j ∈ range k, T j α‖ ^ 2) =
        ∑ x ∈ P ×ˢ Q, ∑ y ∈ P ×ˢ Q, if f x = f y then (1 : ℝ) else 0 := by
    simp_rw [hfactor]
    exact finite_collision_integral (P ×ˢ Q) f
  rw [hcount]
  have hreorder : (∑ t ∈ Q, ∑ u ∈ Q, D (s t) (s u)) =
      ∑ x ∈ P ×ˢ Q, ∑ y ∈ P ×ˢ Q, if f x = f y then 1 else 0 := by
    let R : Multiset ℕ → Multiset ℕ → ℕ → ℕ → ℝ :=
      fun t u p q => if p + 2 * s t = q + 2 * s u then 1 else 0
    simp only [sum_product]
    change (∑ t ∈ Q, ∑ u ∈ Q, ∑ p ∈ P, ∑ q ∈ P, R t u p q) =
      ∑ p ∈ P, ∑ t ∈ Q, ∑ q ∈ P, ∑ u ∈ Q, R t u p q
    calc
      _ = ∑ t ∈ Q, ∑ p ∈ P, ∑ u ∈ Q, ∑ q ∈ P, R t u p q :=
        sum_congr rfl fun t _ => sum_comm
      _ = ∑ p ∈ P, ∑ t ∈ Q, ∑ u ∈ Q, ∑ q ∈ P, R t u p q := sum_comm
      _ = _ := sum_congr rfl fun p _ => sum_congr rfl fun t _ => sum_comm
  rw [← hreorder, mul_sum]
  apply sum_le_sum
  intro t ht
  rw [mul_sum]
  calc
    _ ≤ ∑ u ∈ Q.erase t, Real.log X ^ 2 / 4 * D (s t) (s u) :=
      sum_le_sum (fun u hu => hbound t ht u (mem_of_mem_erase hu))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun u _ _ =>
      mul_nonneg (by positivity) (hD0 _ _)

end OMA.GallagherBlockComparison

/- Integrated comparison and the cutoffs for the Gallagher moment reduction. -/

open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

namespace OMA.GallagherBlockComparison

theorem integrated_moment_comparison {k B L l : ℕ} (hk : 0 < k) (hB : 0 < B)
    (hL : k * B ≤ L) (hl : 6 * l ≤ k) (P : Finset ℕ)
    (hdmax : 2 * ((k + (L - k * B) : ℕ) : ℝ) / L ≤ 1 / 4) :
    let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * x)
    let S := fun α => ∑ p ∈ P, e ((p : ℝ) * α)
    let T := fun j α => ∑ r ∈ range B, e ((2 : ℝ) ^ (j * B + r + 1) * α)
    let G := fun α => ∑ r ∈ Icc 1 L, e ((2 : ℝ) ^ r * α)
    let d := 2 * ((k + (L - k * B) : ℕ) : ℝ) / L
    (∫ α in Set.Icc (0 : ℝ) 1, ‖S α * ∏ j ∈ range k, T j α‖ ^ 2) ≤
      (B : ℝ) ^ (2 * k) *
        (((1 + 4 * d) ^ (2 * l) / (L : ℝ) ^ (2 * l)) *
          (∫ α in Set.Icc (0 : ℝ) 1, ‖S α * G α ^ l‖ ^ 2) +
         (((3 / 4 : ℝ) ^ (k - 1)) / ((k : ℝ) * (B : ℝ) ^ 2)) *
          (∫ α in Set.Icc (0 : ℝ) 1, ‖S α * G α‖ ^ 2)) := by
  intro e S T G d
  let a := (1 + 4 * d) ^ (2 * l) / (L : ℝ) ^ (2 * l)
  let b := ((3 / 4 : ℝ) ^ (k - 1)) / ((k : ℝ) * (B : ℝ) ^ 2)
  let w := (B : ℝ) ^ (2 * k)
  have he : Continuous e := by dsimp [e]; fun_prop
  have hS : Continuous S := continuous_finsetSum _ (fun j _ => he.comp (continuous_const.mul continuous_id))
  have hT (j : ℕ) : Continuous (T j) :=
    continuous_finsetSum _ (fun r _ => he.comp (continuous_const.mul continuous_id))
  have hG : Continuous G := continuous_finsetSum _ (fun r _ => he.comp (continuous_const.mul continuous_id))
  let F : ℝ → ℝ := fun α => ‖S α * ∏ j ∈ range k, T j α‖ ^ 2
  let U : ℝ → ℝ := fun α => ‖S α * G α ^ l‖ ^ 2
  let V : ℝ → ℝ := fun α => ∑ j ∈ range k, ‖S α * T j α‖ ^ 2
  have hF : Continuous F := (hS.mul (continuous_finsetProd _ fun j _ => hT j)).norm.pow _
  have hU : Continuous U := (hS.mul (hG.pow _)).norm.pow _
  have hV : Continuous V := continuous_finsetSum _ (fun j _ => (hS.mul (hT j)).norm.pow _)
  have hBs : (0 : ℝ) < B := by exact_mod_cast hB
  have hwp : 0 < w := by dsimp [w]; positivity
  have hpoint (α : ℝ) : F α ≤ w * (a * U α + b * V α) := by
    let z := fun r : ℕ => e ((2 : ℝ) ^ (r + 1) * α)
    have hz (r : ℕ) : ‖z r‖ = 1 := by
      dsimp [z, e]
      rw [show (2 * Real.pi * Complex.I * (((2 : ℝ) ^ (r + 1) * α : ℝ) : ℂ) : ℂ) =
        ((2 * Real.pi * (2 : ℝ) ^ (r + 1) * α : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hs (r : ℕ) : z (r + 1) = z r ^ 2 := by
      dsimp [z, e]
      rw [pow_two, ← Complex.exp_add, pow_succ]
      push_cast
      ring_nf
    have hG' : (∑ r ∈ range L, z r) = G α := by
      dsimp [G, z]
      have hI : Icc 1 L = Ico 1 (L + 1) := by ext n; simp only [mem_Icc, mem_Ico]; omega
      rw [hI, sum_Ico_eq_sum_range]
      simp [Nat.add_comm]
    have hprod :
        (∏ j ∈ range k, (‖T j α‖ / B) ^ 2) = ‖∏ j ∈ range k, T j α‖ ^ 2 / w := by
      simp_rw [div_pow]
      rw [prod_div_distrib, prod_pow, ← norm_prod, prod_const, card_range, ← pow_mul]
    have h := block_moment_comparison hk hB hL hl z hz hs hdmax
    change (∏ j ∈ range k, (‖T j α‖ / B) ^ 2) ≤
      (1 + 4 * d) ^ (2 * l) * (‖∑ r ∈ range L, z r‖ / L) ^ (2 * l) +
        ((3 / 4 : ℝ) ^ (k - 1)) * ((∑ j ∈ range k, (‖T j α‖ / B) ^ 2) / k) at h
    rw [hprod, hG'] at h
    rw [mul_comm w]
    apply (div_le_iff₀ hwp).mp
    have hf : F α / w = ‖S α‖ ^ 2 * (‖∏ j ∈ range k, T j α‖ ^ 2 / w) := by
      dsimp [F]
      rw [norm_mul, mul_pow]
      ring
    rw [hf]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
    dsimp [a, b, U, V]
    simp only [norm_mul, norm_pow, mul_pow, div_pow]
    rw [← sum_div, ← mul_sum, ← pow_mul, Nat.mul_comm l 2]
    ring
  calc
    _ ≤ ∫ α in Set.Icc (0 : ℝ) 1, w * (a * U α + b * V α) := by
      exact setIntegral_mono_on hF.integrableOn_Icc
        ((continuous_const.mul hU).add (continuous_const.mul hV) |>.const_mul w).integrableOn_Icc
        measurableSet_Icc (fun α _ => hpoint α)
    _ = w * (a * (∫ α in Set.Icc (0 : ℝ) 1, U α) + b * (∫ α in Set.Icc (0 : ℝ) 1, V α)) := by
      rw [integral_const_mul, integral_add (hU.integrableOn_Icc.const_mul a)
        (hV.integrableOn_Icc.const_mul b), integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hwp.le
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ (by dsimp [b]; positivity)
      dsimp [V]
      rw [integral_finsetSum]
      · exact block_first_moments_le hB hL P
      · intro j hj
        exact (hS.mul (hT j)).norm.pow 2 |>.integrableOn_Icc

theorem log_le_binary_length {X : ℕ} (hX : 8 ≤ X) :
    Real.log X ≤ (Nat.log 2 X : ℝ) := by
  have hL : 3 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hlt : (X : ℝ) < 2 ^ (Nat.log 2 X + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog : Real.log X < (Nat.log 2 X + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log hXpos hlt
  have h2 := Real.log_two_lt_d9
  have hL' : (3 : ℝ) ≤ Nat.log 2 X := by exact_mod_cast hL
  push_cast at hlog
  nlinarith

theorem tendsto_log_sq_div : Tendsto (fun l : ℕ => Real.log (2 * (l : ℝ)) ^ 2 / l) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) 0 2 (by norm_num)
  have hc : Tendsto (fun l : ℕ => 2 * (l : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  refine (h.comp hc).congr fun l => ?_
  simp only [Function.comp]
  congr 1
  ring

theorem tendsto_linear_mul_geometric :
    Tendsto (fun k : ℕ => (k : ℝ) * (3 / 4 : ℝ) ^ (k - 1)) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1)
  have hd := h.const_mul (4 / 3 : ℝ)
  rw [mul_zero] at hd
  refine hd.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun k hk => ?_)
  have hexp : (3 / 4 : ℝ) ^ k = (3 / 4 : ℝ) ^ (k - 1) * (3 / 4) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  simp only [pow_one]
  rw [hexp]
  ring

theorem cutoff_bounds {k B c N : ℕ} (hc : 1 ≤ c)
    (hN₁ : c * 2 ^ (k * B) ≤ N) (hN₂ : N < c * 2 ^ (k * B + k)) :
    let X := 2 * (N + 2 ^ (k * B))
    let L := Nat.log 2 X
    N ≤ X ∧ X ≤ 4 * N ∧ k * B ≤ L ∧ L ≤ k * B + (k + 4 * c) := by
  intro X L
  have hpow : 2 ^ (k * B) ≤ N := by
    exact (by simpa using Nat.mul_le_mul_right (2 ^ (k * B)) hc :
      2 ^ (k * B) ≤ c * 2 ^ (k * B)).trans hN₁
  have hX : X ≤ 4 * N := by dsimp [X]; omega
  have hL : k * B ≤ L := by
    apply Nat.le_log_of_pow_le (by norm_num)
    dsimp [X]
    omega
  have hXlt : X < 2 ^ (k * B + (k + 4 * c)) := by
    calc
      X ≤ 4 * N := hX
      _ < 4 * (c * 2 ^ (k * B + k)) := Nat.mul_lt_mul_of_pos_left hN₂ (by decide)
      _ = 2 ^ (k * B + k) * (4 * c) := by ring
      _ ≤ 2 ^ (k * B + k) * 2 ^ (4 * c) := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := 4 * c)).le
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hXpos : X ≠ 0 := by dsimp [X]; positivity
  refine ⟨?_, hX, hL, (Nat.log_lt_of_lt_pow hXpos hXlt).le⟩
  calc
    N ≤ N + 2 ^ (k * B) := Nat.le_add_right _ _
    _ ≤ 2 * (N + 2 ^ (k * B)) := by
      rw [two_mul]
      exact Nat.le_add_right _ _

theorem block_moment_scale {r L B k U V F X m t C : ℝ} {a l : ℕ}
    (hr : 0 < r) (hL : 0 < L) (hk : 0 < k) (hB : 0 < B) (hrle : r ≤ 2 * k * B)
    (hm : 0 ≤ m) (ha : 0 ≤ (3 / 4 : ℝ) ^ a) (hCV : 0 ≤ C * X)
    (hF : F ≤ (m / L ^ (2 * l)) * U + ((3 / 4 : ℝ) ^ a / (k * B ^ 2)) * V)
    (hU : U ≤ 2 * X * L ^ (2 * l) / r ^ 2 * t)
    (hV : V ≤ C * X) :
    r ^ 2 / 4 * F ≤ X / 2 * m * t + X * (C * k * (3 / 4 : ℝ) ^ a) := by
  have hs : r ^ 2 ≤ (2 * k * B) ^ 2 := pow_le_pow_left₀ hr.le hrle 2
  have hd : r ^ 2 / (4 * (k * B ^ 2)) ≤ k := by
    apply (div_le_iff₀ (by positivity)).2
    exact hs.trans_eq (by ring)
  calc
    _ ≤ r ^ 2 / 4 * ((m / L ^ (2 * l)) * U + ((3 / 4 : ℝ) ^ a / (k * B ^ 2)) * V) :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    _ = r ^ 2 / 4 * (m / L ^ (2 * l)) * U +
        r ^ 2 / (4 * (k * B ^ 2)) * ((3 / 4 : ℝ) ^ a * V) := by
      rw [mul_add, ← div_div (r ^ 2) 4 (k * B ^ 2)]
      ring
    _ ≤ r ^ 2 / 4 * (m / L ^ (2 * l)) * (2 * X * L ^ (2 * l) / r ^ 2 * t) +
        k * ((3 / 4 : ℝ) ^ a * (C * X)) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hU (by positivity))
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV ha) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hd (mul_nonneg ha hCV))
    _ = _ := by field_simp; ring

end OMA.GallagherBlockComparison

open Finset Filter MeasureTheory

namespace OMA.R_Erdos10_erdos_10_variants_gallagher_R2_H1_R1_H1_R1

/-- Gallagher's display (6) for the large-degree consecutive-power moments. -/
def H1 : Prop :=
  let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * x)
  let S := fun X α => ∑ p ∈ (range (X + 1)).filter Nat.Prime, e ((p : ℝ) * α)
  let G := fun L α => ∑ r ∈ Icc 1 L, e ((2 : ℝ) ^ r * α)
  ∃ C : ℝ, ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ᶠ X : ℕ in atTop,
    (∫ α in Set.Icc (0 : ℝ) 1, ‖S X α * G (Nat.log 2 X) α ^ l‖ ^ 2) ≤
      2 * (X : ℝ) * (Nat.log 2 X : ℝ) ^ (2 * l) / Real.log X ^ 2 *
        (1 + C * (Real.log (2 * (l : ℝ)) ^ 2 / l))

/-- Gallagher's Lemma 12, the Romanoff second moment. -/
def H2 : Prop :=
  let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * x)
  let S := fun X α => ∑ p ∈ (range (X + 1)).filter Nat.Prime, e ((p : ℝ) * α)
  let G := fun L α => ∑ r ∈ Icc 1 L, e ((2 : ℝ) ^ r * α)
  ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
    (∫ α in Set.Icc (0 : ℝ) 1, ‖S X α * G (Nat.log 2 X) α‖ ^ 2) ≤ C * X


open scoped Classical Topology
open OMA.GallagherBlockComparison
open OMA.R_Erdos10_erdos_10_variants_gallagher_R2_H1_R1 (card_family)

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_variants_gallagher_R2_H1_R1.H1 := by
  rintro ⟨C, l₀, hhigh⟩ ⟨C₂, hlow⟩
  intro η hη
  let ε : ℝ := min (η / 16) (1 / 4)
  have he : 0 < ε := lt_min (by positivity) (by norm_num)
  have heη : ε ≤ η / 16 := min_le_left _ _
  have he4 : ε ≤ 1 / 4 := min_le_right _ _
  let δ : ℝ := η / (1 + η)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdelta : (1 + η) * (1 - δ) = 1 := by
    dsimp [δ]
    field_simp
    ring
  have hlogLim := tendsto_log_sq_div.const_mul C
  have hlEv : ∀ᶠ l : ℕ in atTop, C * (Real.log (2 * (l : ℝ)) ^ 2 / l) < ε := by
    have hlim : Tendsto (fun l : ℕ => C * (Real.log (2 * (l : ℝ)) ^ 2 / l)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlogLim
    exact hlim.eventually (gt_mem_nhds he)
  obtain ⟨l₁, hl₁⟩ := eventually_atTop.1 hlEv
  let l := max l₀ l₁
  have hl₀ : l₀ ≤ l := le_max_left _ _
  have hcoef : 1 + C * (Real.log (2 * (l : ℝ)) ^ 2 / l) ≤ 1 + ε :=
    add_le_add_right (hl₁ l (le_max_right _ _)).le 1
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 (hhigh l hl₀)
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.1 hlow
  have hkEv : ∀ᶠ k : ℕ in atTop, |C₂| * ((k : ℝ) * (3 / 4 : ℝ) ^ (k - 1)) < ε / 4 := by
    have hlim := tendsto_linear_mul_geometric.const_mul |C₂|
    rw [mul_zero] at hlim
    exact hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hkEv
  have hcont : Continuous fun x : ℝ => (1 + 4 * x) ^ (2 * l) := by fun_prop
  have hpowLim : Tendsto (fun x : ℝ => (1 + 4 * x) ^ (2 * l)) (𝓝 0) (𝓝 1) := by
    simpa only [ContinuousAt, mul_zero, add_zero, one_pow] using hcont.continuousAt (x := (0 : ℝ))
  have hpowEv : ∀ᶠ x in 𝓝 (0 : ℝ), (1 + 4 * x) ^ (2 * l) < 1 + ε :=
    hpowLim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨ρ, hρ, hρpow⟩ := Metric.eventually_nhds_iff.1 hpowEv
  let d₀ : ℝ := min (ρ / 2) (1 / 4)
  have hd₀ : 0 < d₀ := lt_min (by positivity) (by norm_num)
  refine ⟨0, ?_⟩
  intro R _
  let G_R : ℕ → ℝ := fun d =>
    ∏ p ∈ (range (R + 1)).filter (fun p => p.Prime ∧ 2 < p),
      (if p ∣ d then (p : ℝ) / ((p : ℝ) - 1) else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2)
  obtain ⟨Bdiag, hBdiag⟩ := exists_nat_gt (G_R 0 / δ)
  refine ⟨max (max K₀ (6 * l)) 1, ?_⟩
  intro k hk
  have hk₁ : 1 ≤ k := (le_max_right _ _).trans hk
  have hkpos : 0 < k := hk₁
  have hkl : 6 * l ≤ k := (le_max_right K₀ (6 * l)).trans ((le_max_left _ _).trans hk)
  have hK : K₀ ≤ k := (le_max_left K₀ (6 * l)).trans ((le_max_left _ _).trans hk)
  have hkerr : |C₂| * (k : ℝ) * (3 / 4 : ℝ) ^ (k - 1) ≤ ε / 4 := by
    simpa only [mul_assoc] using (hK₀ k hK).le
  obtain ⟨c₀, hc₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨max c₀ 1, ?_⟩
  intro c hc
  have hc₁ : 1 ≤ c := (le_max_right _ _).trans hc
  have hce : (1 : ℝ) ≤ ε * c := by
    have hc' : (c₀ : ℝ) ≤ c := by exact_mod_cast (le_max_left c₀ 1).trans hc
    exact (div_le_iff₀ he).1 (hc₀.le.trans hc') |>.trans_eq (mul_comm _ _)
  let K := k + 4 * c
  obtain ⟨Bsmall, hBsmall⟩ := exists_nat_gt (2 * ((k + K : ℕ) : ℝ) / d₀)
  let B₀ := max (max Bdiag Bsmall) (max K 1)
  filter_upwards [eventually_ge_atTop X₁, eventually_ge_atTop X₂, eventually_ge_atTop 8,
    eventually_ge_atTop (c * 2 ^ (k * B₀ + k))] with N hN₁ hN₂ hN₈ hNB
  intro B hB₁ hB₂
  have hB : B₀ ≤ B := by
    by_contra! h
    have hp : 2 ^ (k * B + k) ≤ 2 ^ (k * B₀ + k) := by
      apply Nat.pow_le_pow_right (by decide)
      exact Nat.add_le_add_right (Nat.mul_le_mul_left k h.le) _
    exact (not_lt_of_ge ((Nat.mul_le_mul_left _ hp).trans hNB)) hB₂
  have hBdiag' : Bdiag ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans hB)
  have hBsmall' : Bsmall ≤ B := (le_max_right _ _).trans ((le_max_left _ _).trans hB)
  have hBK : K ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hBpos : 0 < B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have hBr : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hNpos : 0 < N := by omega
  let X := 2 * (N + 2 ^ (k * B))
  let L := Nat.log 2 X
  obtain ⟨hNX, hXfour, hLmin, hLmax⟩ := cutoff_bounds hc₁ hB₁ hB₂
  change k * B ≤ L at hLmin
  change L ≤ k * B + K at hLmax
  have hLB : B ≤ L := by
    exact (by simpa using Nat.mul_le_mul_right B hk₁ : B ≤ k * B).trans hLmin
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hBpos.trans_le hLB
  have hLtwo : L ≤ 2 * k * B := by
    refine hLmax.trans ?_
    have hBK' : K ≤ k * B := hBK.trans (by simpa using Nat.mul_le_mul_right B hk₁)
    simpa only [two_mul, add_mul] using Nat.add_le_add_left hBK' (k * B)
  have hX₈ : 8 ≤ X := hN₈.trans hNX
  have hXlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlogBound : Real.log X ≤ 2 * (k : ℝ) * B := by
    exact (log_le_binary_length hX₈).trans (by exact_mod_cast hLtwo)
  let d : ℝ := 2 * ((k + (L - k * B) : ℕ) : ℝ) / L
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hdsmall : d ≤ d₀ := by
    have hsmallR : (Bsmall : ℝ) ≤ B := by exact_mod_cast hBsmall'
    have hKbound : L - k * B ≤ K := by omega
    have hnum : 2 * ((k + (L - k * B) : ℕ) : ℝ) ≤ 2 * ((k + K : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.add_le_add_left hKbound _)) (by norm_num)
    have hbound : 2 * ((k + K : ℕ) : ℝ) ≤ d₀ * B := by
      have hh := (div_le_iff₀ hd₀).1 (hBsmall.le.trans hsmallR)
      simpa only [mul_comm] using hh
    exact (div_le_iff₀ hLpos).2 (hnum.trans (hbound.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hLB) hd₀.le)))
  have hd4 : d ≤ 1 / 4 := hdsmall.trans (min_le_right _ _)
  have hdpow : (1 + 4 * d) ^ (2 * l) ≤ 1 + ε := by
    apply (hρpow (y := d) ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hd]
    exact (hdsmall.trans (min_le_left _ _)).trans_lt (by linarith)
  have hXhalf : (X : ℝ) / 2 ≤ (1 + ε) * N := by
    have hbound : ((c : ℝ) * (2 ^ (k * B) : ℕ) : ℝ) ≤ N := by exact_mod_cast hB₁
    have heN := mul_le_mul_of_nonneg_left hbound he.le
    have heM := mul_le_mul_of_nonneg_right hce (show (0 : ℝ) ≤ (2 ^ (k * B) : ℕ) by positivity)
    dsimp [X]
    push_cast at heN heM ⊢
    linarith only [heN, heM]
  let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * x)
  let P := (range (X + 1)).filter Nat.Prime
  let S := fun α => ∑ p ∈ P, e ((p : ℝ) * α)
  let T := fun j α => ∑ r ∈ range B, e ((2 : ℝ) ^ (j * B + r + 1) * α)
  let G := fun α => ∑ r ∈ Icc 1 L, e ((2 : ℝ) ^ r * α)
  let F : ℝ := ∫ α in Set.Icc (0 : ℝ) 1, ‖S α * ∏ j ∈ range k, T j α‖ ^ 2
  let U : ℝ := ∫ α in Set.Icc (0 : ℝ) 1, ‖S α * G α ^ l‖ ^ 2
  let V : ℝ := ∫ α in Set.Icc (0 : ℝ) 1, ‖S α * G α‖ ^ 2
  let w := (B : ℝ) ^ (2 * k)
  have hw : 0 < w := by dsimp [w]; positivity
  let m := (1 + 4 * d) ^ (2 * l)
  have hm : 0 ≤ m := pow_nonneg (by positivity) _
  let t := 1 + C * (Real.log (2 * (l : ℝ)) ^ 2 / l)
  have hF : F / w ≤ m / (L : ℝ) ^ (2 * l) * U + (3 / 4 : ℝ) ^ (k - 1) / (k * (B : ℝ) ^ 2) * V := by
    apply (div_le_iff₀ hw).2
    rw [mul_comm]
    exact integrated_moment_comparison hkpos hBpos hLmin hkl P hd4
  have hU : U ≤ 2 * (X : ℝ) * (L : ℝ) ^ (2 * l) / Real.log X ^ 2 * t :=
    hX₁ X (hN₁.trans hNX)
  have hV : V ≤ |C₂| * X := (hX₂ X (hN₂.trans hNX)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
  have hscaled := block_moment_scale hXlog hLpos hkR hBr hlogBound hm
    (by positivity : 0 ≤ (3 / 4 : ℝ) ^ (k - 1))
    (by positivity : 0 ≤ |C₂| * (X : ℝ)) hF hU hV
  have henergy : Real.log X ^ 2 / 4 * (F / w) ≤ (1 + η) * (N : ℝ) := by
    have he₀ : 0 ≤ 1 + ε := by positivity
    have hhigh' : (X : ℝ) / 2 * m * t ≤ (N : ℝ) * (1 + ε) ^ 3 := by
      calc
        _ ≤ (X : ℝ) / 2 * m * (1 + ε) :=
          mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ ≤ (X : ℝ) / 2 * (1 + ε) * (1 + ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdpow (by positivity)) he₀
        _ ≤ ((1 + ε) * N) * (1 + ε) * (1 + ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXhalf he₀) he₀
        _ = _ := by ring
    have hlow' : (X : ℝ) * (|C₂| * k * (3 / 4 : ℝ) ^ (k - 1)) ≤ ε * (N : ℝ) := by
      have hfour : (X : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hXfour
      calc
        _ ≤ (X : ℝ) * (ε / 4) := mul_le_mul_of_nonneg_left hkerr (by positivity)
        _ ≤ (4 * (N : ℝ)) * (ε / 4) := mul_le_mul_of_nonneg_right hfour (by positivity)
        _ = _ := by ring
    have hεpow : (1 + ε) ^ 3 + ε ≤ 1 + η := by
      have hs := mul_nonneg (show 0 ≤ 1 / 4 - ε by linarith) he.le
      have ht := mul_nonneg (show 0 ≤ 1 / 4 - ε by linarith) (sq_nonneg ε)
      nlinarith only [hs, ht, heη]
    calc
      _ ≤ _ := hscaled
      _ ≤ (N : ℝ) * (1 + ε) ^ 3 + ε * (N : ℝ) := add_le_add hhigh' hlow'
      _ = (N : ℝ) * ((1 + ε) ^ 3 + ε) := by ring
      _ ≤ _ := by rw [mul_comm (1 + η)]; exact mul_le_mul_of_nonneg_left hεpow (by positivity)
  let v := fun j : ℕ => if (2 * j + 1).Prime then Real.log (2 * j + 1 : ℕ) / 2 else 0
  let Q := (Fintype.piFinset (fun _ : Fin k => range B)).image
      (fun f => univ.val.map (fun j : Fin k => (j : ℕ) * B + f j))
  let s : Multiset ℕ → ℕ := fun t => (t.map (fun i : ℕ => 2 ^ i)).sum
  have hcard : (Q.card : ℝ) = (B : ℝ) ^ k := by
    dsimp [Q]
    rw [card_family, Nat.cast_pow]
  have hwQ : (Q.card : ℝ) ^ 2 = w := by
    dsimp [w]
    rw [hcard, ← pow_mul, Nat.mul_comm k 2]
  have hcorr := correlation_le_integral (k := k) (B := B) hNpos
  change (∑ t ∈ Q, ∑ u ∈ Q.erase t, ∑ j ∈ range N, v j * v (j + Nat.dist (s t) (s u))) ≤
    Real.log X ^ 2 / 4 * F at hcorr
  let SS := ∑ t ∈ Q, ∑ u ∈ Q.erase t, G_R (Nat.dist (s t) (s u))
  have hSS := truncated_series_lower R Q s
  change (Q.card : ℝ) ^ 2 - (Q.card : ℝ) * G_R 0 ≤ SS at hSS
  have hdiag : G_R 0 ≤ δ * (Q.card : ℝ) := by
    have hb : (Bdiag : ℝ) ≤ B := by exact_mod_cast hBdiag'
    have hh := (div_le_iff₀ hδ).1 (hBdiag.le.trans hb)
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hBpos
    have hBQ : (B : ℝ) ≤ Q.card := by
      rw [hcard]
      simpa only [pow_one] using pow_le_pow_right₀ hB1 hk₁
    exact hh.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hBQ hδ.le)
  have hSS' : (1 - δ) * w ≤ SS := by
    have hdg := mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg Q.card)
    rw [← hwQ]
    nlinarith only [hdg, hSS]
  have hmain : w ≤ (1 + η) * SS := by
    calc
      _ = (1 + η) * ((1 - δ) * w) := by rw [← mul_assoc, hdelta, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hSS' (by positivity)
  change (∑ t ∈ Q, ∑ u ∈ Q.erase t, ∑ j ∈ range N, v j * v (j + Nat.dist (s t) (s u))) ≤
    (1 + η) * (N : ℝ) * SS + η * (N : ℝ) * (Q.card : ℝ) ^ 2
  calc
    _ ≤ Real.log X ^ 2 / 4 * F := hcorr
    _ = (Real.log X ^ 2 / 4 * (F / w)) * w := by field_simp
    _ ≤ ((1 + η) * (N : ℝ)) * w := mul_le_mul_of_nonneg_right henergy hw.le
    _ = (N : ℝ) * w + η * (N : ℝ) * w := by ring
    _ ≤ _ := by
      rw [hwQ]
      have hNw := mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg N)
      nlinarith only [hNw]

end OMA.R_Erdos10_erdos_10_variants_gallagher_R2_H1_R1_H1_R1
