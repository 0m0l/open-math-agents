import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1
import Mathlib

/-!
# Thirteen consecutive speeds, one speed at least 1024 and four free speeds: a weighted union bound

For M <= 1023 the step H3 asks for a time clearing the block M-6, ..., M+6, a speed h >= 1024 and four
arbitrary positive speeds, at distance 1/19. Here the infinite part is proved: fix weights on finitely many
closed pieces of time on which the block is clear. Each further speed w is bad on open arcs of length 2/(19 w)
around j/w. On each piece its bad part is measured exactly for w <= W (arc by arc), and for every w > W it is at
most (2/19) of the piece plus 42/(361 w) (an arc count). If four arbitrary speeds and one speed at least 1024
together are bad on less than the total weight, some time in some piece is good for all eighteen speeds.

What remains is finite: for every M in 7..1023, a certificate (pieces, weights, W, alpha, beta) whose checks are
natural-number arithmetic. Numerically such certificates exist for every M, with W about 9M and a few hundred
pieces at M near 1000 (multiplicative weights on the components of the block's good set in [0,1/2]).

Credit: @Pampasgras.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1

open MeasureTheory Set

/-- Certificates for 7 <= M <= 60. For each such M: pieces [A/Q, B/Q] (A < B) on which all 13 block speeds stay in [k+1/19, k+18/19], densities d, a bound W >= 1023 and rationals alpha = an/ad >= beta = bn/bd with 4 alpha + beta < 1. For every speed w <= W the weighted bad length (computed arc by arc in natural numbers, scaled by 19 w Q) is at most alpha of the total weight, and at most beta when 1024 <= w <= W; the tail bound (2/19)|piece| + 42/(361 (W+1)) keeps every speed above W below beta. Purely finite: decidable for each M. -/
def H1 : Prop :=
  ∀ M : ℕ, 7 ≤ M → M ≤ 60 →
    ∃ (Q W an ad bn bd : ℕ) (P : List (ℕ × ℕ × ℕ)),
        0 < Q ∧ 1023 ≤ W ∧ 0 < ad ∧ 0 < bd ∧ bn * ad ≤ an * bd ∧ 4 * an * bd + bn * ad < ad * bd ∧
        0 < (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum ∧
        (∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13,
          (19 * (v * p.1 / Q) + 1) * Q ≤ 19 * v * p.1 ∧ 19 * v * p.2.1 ≤ (19 * (v * p.1 / Q) + 18) * Q) ∧
        (∀ w ∈ List.range' 1 W,
          ad * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ an * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        (∀ w ∈ List.range' 1024 (W - 1023),
          bd * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ bn * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        bd * (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
            (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q)).sum
          ≤ bn * (361 * (W + 1) * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)

/-- Certificates for 61 <= M <= 400. For each such M: pieces [A/Q, B/Q] (A < B) on which all 13 block speeds stay in [k+1/19, k+18/19], densities d, a bound W >= 1023 and rationals alpha = an/ad >= beta = bn/bd with 4 alpha + beta < 1. For every speed w <= W the weighted bad length (computed arc by arc in natural numbers, scaled by 19 w Q) is at most alpha of the total weight, and at most beta when 1024 <= w <= W; the tail bound (2/19)|piece| + 42/(361 (W+1)) keeps every speed above W below beta. Purely finite: decidable for each M. -/
def H2 : Prop :=
  ∀ M : ℕ, 61 ≤ M → M ≤ 400 →
    ∃ (Q W an ad bn bd : ℕ) (P : List (ℕ × ℕ × ℕ)),
        0 < Q ∧ 1023 ≤ W ∧ 0 < ad ∧ 0 < bd ∧ bn * ad ≤ an * bd ∧ 4 * an * bd + bn * ad < ad * bd ∧
        0 < (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum ∧
        (∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13,
          (19 * (v * p.1 / Q) + 1) * Q ≤ 19 * v * p.1 ∧ 19 * v * p.2.1 ≤ (19 * (v * p.1 / Q) + 18) * Q) ∧
        (∀ w ∈ List.range' 1 W,
          ad * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ an * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        (∀ w ∈ List.range' 1024 (W - 1023),
          bd * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ bn * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        bd * (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
            (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q)).sum
          ≤ bn * (361 * (W + 1) * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)

/-- Certificates for 401 <= M <= 750. For each such M: pieces [A/Q, B/Q] (A < B) on which all 13 block speeds stay in [k+1/19, k+18/19], densities d, a bound W >= 1023 and rationals alpha = an/ad >= beta = bn/bd with 4 alpha + beta < 1. For every speed w <= W the weighted bad length (computed arc by arc in natural numbers, scaled by 19 w Q) is at most alpha of the total weight, and at most beta when 1024 <= w <= W; the tail bound (2/19)|piece| + 42/(361 (W+1)) keeps every speed above W below beta. Purely finite: decidable for each M. -/
def H3 : Prop :=
  ∀ M : ℕ, 401 ≤ M → M ≤ 750 →
    ∃ (Q W an ad bn bd : ℕ) (P : List (ℕ × ℕ × ℕ)),
        0 < Q ∧ 1023 ≤ W ∧ 0 < ad ∧ 0 < bd ∧ bn * ad ≤ an * bd ∧ 4 * an * bd + bn * ad < ad * bd ∧
        0 < (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum ∧
        (∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13,
          (19 * (v * p.1 / Q) + 1) * Q ≤ 19 * v * p.1 ∧ 19 * v * p.2.1 ≤ (19 * (v * p.1 / Q) + 18) * Q) ∧
        (∀ w ∈ List.range' 1 W,
          ad * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ an * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        (∀ w ∈ List.range' 1024 (W - 1023),
          bd * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ bn * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        bd * (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
            (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q)).sum
          ≤ bn * (361 * (W + 1) * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)

/-- Certificates for 751 <= M <= 1023. For each such M: pieces [A/Q, B/Q] (A < B) on which all 13 block speeds stay in [k+1/19, k+18/19], densities d, a bound W >= 1023 and rationals alpha = an/ad >= beta = bn/bd with 4 alpha + beta < 1. For every speed w <= W the weighted bad length (computed arc by arc in natural numbers, scaled by 19 w Q) is at most alpha of the total weight, and at most beta when 1024 <= w <= W; the tail bound (2/19)|piece| + 42/(361 (W+1)) keeps every speed above W below beta. Purely finite: decidable for each M. -/
def H4 : Prop :=
  ∀ M : ℕ, 751 ≤ M → M ≤ 1023 →
    ∃ (Q W an ad bn bd : ℕ) (P : List (ℕ × ℕ × ℕ)),
        0 < Q ∧ 1023 ≤ W ∧ 0 < ad ∧ 0 < bd ∧ bn * ad ≤ an * bd ∧ 4 * an * bd + bn * ad < ad * bd ∧
        0 < (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum ∧
        (∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13,
          (19 * (v * p.1 / Q) + 1) * Q ≤ 19 * v * p.1 ∧ 19 * v * p.2.1 ≤ (19 * (v * p.1 / Q) + 18) * Q) ∧
        (∀ w ∈ List.range' 1 W,
          ad * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ an * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        (∀ w ∈ List.range' 1024 (W - 1023),
          bd * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ bn * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        bd * (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
            (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q)).sum
          ≤ bn * (361 * (W + 1) * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)

section ReductionProofs

lemma dist_iff_fract' (x δ : ℝ) :
    δ ≤ dist (x : UnitAddCircle) 0 ↔ δ ≤ Int.fract x ∧ δ ≤ 1 - Int.fract x := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, abs_sub_round_eq_min, le_min_iff]

/-- A time that is bad for the speed `w` lies in an open arc of length `2/(19 w)` around `j/w`. -/
lemma bad_arc {t w : ℝ} (ht : 0 ≤ t) (hw : 0 < w)
    (hbad : ¬ (1/19 ≤ Int.fract (t * w) ∧ 1/19 ≤ 1 - Int.fract (t * w))) :
    ∃ j : ℕ, (19 * (j:ℝ) - 1) / (19 * w) < t ∧ t < (19 * (j:ℝ) + 1) / (19 * w) := by
  have h0 : 0 ≤ t * w := mul_nonneg ht hw.le
  have hfl : ((⌊t * w⌋₊ : ℕ) : ℝ) = ((⌊t * w⌋ : ℤ) : ℝ) := by
    rw [← Int.natCast_floor_eq_floor h0]; simp
  have hfr : Int.fract (t * w) = t * w - (⌊t * w⌋₊ : ℝ) := by
    rw [hfl]; exact (Int.self_sub_floor _).symm
  have hf0 := Int.fract_nonneg (t * w)
  have hf1 := Int.fract_lt_one (t * w)
  have h19w : (0:ℝ) < 19 * w := by positivity
  have e : t * (19 * w) = 19 * (t * w) := by ring
  rw [not_and_or, not_le, not_le] at hbad
  rcases hbad with h | h
  · refine ⟨⌊t * w⌋₊, ?_, ?_⟩
    · rw [div_lt_iff₀ h19w, e]; linarith
    · rw [lt_div_iff₀ h19w, e]; linarith
  · refine ⟨⌊t * w⌋₊ + 1, ?_, ?_⟩
    · rw [div_lt_iff₀ h19w, e]; push_cast; linarith
    · rw [lt_div_iff₀ h19w, e]; push_cast; linarith

lemma vol_Icc_inter_Ioo_le (a b lo hi : ℝ) :
    volume (Icc a b ∩ Ioo lo hi) ≤ ENNReal.ofReal (min b hi - max a lo) := by
  calc volume (Icc a b ∩ Ioo lo hi) ≤ volume (Icc (max a lo) (min b hi)) := by
        apply measure_mono
        rintro t ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨max_le h1 h3.le, le_min h2 h4.le⟩
    _ = _ := Real.volume_Icc

lemma cast_sub_ge (x y : ℕ) : (x:ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  rcases le_total y x with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h

/-- Exact bound: the bad part of `[A/Q, B/Q]` for the speed `w`, arc by arc. -/
lemma vol_bad_exact (A B Q w : ℕ) (hQ : 0 < Q) (hw : 0 < w) :
    volume {t : ℝ | (A:ℝ)/Q ≤ t ∧ t ≤ (B:ℝ)/Q ∧
        ¬ (1/19 ≤ Int.fract (t * w) ∧ 1/19 ≤ 1 - Int.fract (t * w))} ≤
      ENNReal.ofReal (((((List.range' (w * A / Q) (w * B / Q + 2 - w * A / Q)).map
          fun k => min (19 * w * B + Q) ((19 * k + 2) * Q) - max (19 * w * A + Q) (19 * k * Q)).sum : ℕ) : ℝ)
        / (19 * w * Q)) := by
  set L := List.range' (w * A / Q) (w * B / Q + 2 - w * A / Q) with hL
  set g : ℕ → ℕ := fun k => min (19 * w * B + Q) ((19 * k + 2) * Q) - max (19 * w * A + Q) (19 * k * Q)
    with hg
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hwr : (0:ℝ) < w := by exact_mod_cast hw
  have hD : (0:ℝ) < 19 * w * Q := by positivity
  have hsub : {t : ℝ | (A:ℝ)/Q ≤ t ∧ t ≤ (B:ℝ)/Q ∧
        ¬ (1/19 ≤ Int.fract (t * w) ∧ 1/19 ≤ 1 - Int.fract (t * w))} ⊆
      ⋃ k ∈ L.toFinset, (Icc ((A:ℝ)/Q) ((B:ℝ)/Q) ∩
        Ioo ((19 * (k:ℝ) - 1) / (19 * w)) ((19 * (k:ℝ) + 1) / (19 * w))) := by
    rintro t ⟨ha, hb, hbad⟩
    have ht : 0 ≤ t := le_trans (by positivity) ha
    obtain ⟨j, hj1, hj2⟩ := bad_arc ht hwr hbad
    have hAB : A ≤ B := by
      have : (A:ℝ)/Q ≤ (B:ℝ)/Q := ha.trans hb
      rw [div_le_div_iff_of_pos_right hQr] at this; exact_mod_cast this
    have hm : w * A / Q ≤ w * B / Q := Nat.div_le_div_right (Nat.mul_le_mul_left _ hAB)
    simp only [mem_iUnion, List.mem_toFinset, hL, List.mem_range'_1]
    refine ⟨j, ⟨?_, ?_⟩, ⟨ha, hb⟩, hj1, hj2⟩
    · -- w*A/Q ≤ j
      have c1 : ((w * A / Q : ℕ) : ℝ) ≤ ((w * A : ℕ) : ℝ) / Q := Nat.cast_div_le
      have c2 : ((w * A : ℕ) : ℝ) / Q ≤ t * w := by
        push_cast; rw [div_le_iff₀ hQr]
        have := (div_le_iff₀ hQr).mp ha; nlinarith
      have c3 : t * (19 * w) < 19 * j + 1 := (lt_div_iff₀ (by positivity)).mp hj2
      have : ((w * A / Q : ℕ) : ℝ) < (j:ℝ) + 1 := by nlinarith
      have : w * A / Q < j + 1 := by exact_mod_cast this
      omega
    · -- j < w*B/Q + 2
      have c1 : ((w * B : ℕ) : ℝ) / Q < ((w * B / Q : ℕ) : ℝ) + 1 := by
        rw [← Nat.floor_div_eq_div (K := ℝ)]; exact Nat.lt_floor_add_one _
      have c2 : t * w ≤ ((w * B : ℕ) : ℝ) / Q := by
        push_cast; rw [le_div_iff₀ hQr]
        have := (le_div_iff₀ hQr).mp hb; nlinarith
      have c3 : 19 * (j:ℝ) - 1 < t * (19 * w) := (div_lt_iff₀ (by positivity)).mp hj1
      have : (j:ℝ) < ((w * B / Q : ℕ) : ℝ) + 2 := by nlinarith
      have : j < w * B / Q + 2 := by exact_mod_cast this
      omega
  have key : ∀ k : ℕ, min ((B:ℝ)/Q) ((19 * (k:ℝ) + 1) / (19 * w)) - max ((A:ℝ)/Q) ((19 * (k:ℝ) - 1) / (19 * w))
      ≤ ((g k : ℕ) : ℝ) / (19 * w * Q) := by
    intro k
    rw [le_div_iff₀ hD]
    have eA : (A:ℝ)/Q * (19 * w * Q) = 19 * w * A := by field_simp
    have eB : (B:ℝ)/Q * (19 * w * Q) = 19 * w * B := by field_simp
    have elo : (19 * (k:ℝ) - 1) / (19 * w) * (19 * w * Q) = (19 * k - 1) * Q := by field_simp
    have ehi : (19 * (k:ℝ) + 1) / (19 * w) * (19 * w * Q) = (19 * k + 1) * Q := by field_simp
    have hmin : min ((B:ℝ)/Q) ((19 * (k:ℝ) + 1) / (19 * w)) * (19 * w * Q) + Q ≤
        (((min (19 * w * B + Q) ((19 * k + 2) * Q)) : ℕ) : ℝ) := by
      rw [Nat.cast_min]; push_cast
      apply le_min
      · have := mul_le_mul_of_nonneg_right (min_le_left ((B:ℝ)/Q) ((19 * (k:ℝ) + 1) / (19 * w))) hD.le
        linarith
      · have := mul_le_mul_of_nonneg_right (min_le_right ((B:ℝ)/Q) ((19 * (k:ℝ) + 1) / (19 * w))) hD.le
        linarith
    have hmax : (((max (19 * w * A + Q) (19 * k * Q)) : ℕ) : ℝ) ≤
        max ((A:ℝ)/Q) ((19 * (k:ℝ) - 1) / (19 * w)) * (19 * w * Q) + Q := by
      rw [Nat.cast_max]; push_cast
      apply max_le
      · have := mul_le_mul_of_nonneg_right (le_max_left ((A:ℝ)/Q) ((19 * (k:ℝ) - 1) / (19 * w))) hD.le
        linarith
      · have := mul_le_mul_of_nonneg_right (le_max_right ((A:ℝ)/Q) ((19 * (k:ℝ) - 1) / (19 * w))) hD.le
        linarith
    have hc := cast_sub_ge (min (19 * w * B + Q) ((19 * k + 2) * Q)) (max (19 * w * A + Q) (19 * k * Q))
    have : (g k : ℝ) = ((min (19 * w * B + Q) ((19 * k + 2) * Q) - max (19 * w * A + Q) (19 * k * Q) : ℕ) : ℝ)
      := rfl
    rw [this]; nlinarith
  calc _ ≤ volume (⋃ k ∈ L.toFinset, (Icc ((A:ℝ)/Q) ((B:ℝ)/Q) ∩
        Ioo ((19 * (k:ℝ) - 1) / (19 * w)) ((19 * (k:ℝ) + 1) / (19 * w)))) := measure_mono hsub
    _ ≤ ∑ k ∈ L.toFinset, volume (Icc ((A:ℝ)/Q) ((B:ℝ)/Q) ∩
        Ioo ((19 * (k:ℝ) - 1) / (19 * w)) ((19 * (k:ℝ) + 1) / (19 * w))) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ L.toFinset, ENNReal.ofReal (((g k : ℕ) : ℝ) / (19 * w * Q)) :=
        Finset.sum_le_sum fun k _ => (vol_Icc_inter_Ioo_le _ _ _ _).trans (ENNReal.ofReal_le_ofReal (key k))
    _ = ENNReal.ofReal (∑ k ∈ L.toFinset, ((g k : ℕ) : ℝ) / (19 * w * Q)) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
    _ = _ := by
        congr 1
        rw [List.sum_toFinset _ List.nodup_range', Nat.cast_list_sum, List.map_map, div_eq_mul_inv,
          ← List.sum_map_mul_right]
        rfl

/-- Uniform bound for every speed: at most `(2/19)(b-a) + 42/(361 w)` of `[a,b]` is bad. -/
lemma vol_bad_tail (a b w : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hw : 0 < w) :
    volume {t : ℝ | a ≤ t ∧ t ≤ b ∧ ¬ (1/19 ≤ Int.fract (t * w) ∧ 1/19 ≤ 1 - Int.fract (t * w))} ≤
      ENNReal.ofReal (2/19 * (b - a) + 42 / (361 * w)) := by
  set I := Finset.Icc ⌈a * w - 1/19⌉₊ ⌊b * w + 1/19⌋₊ with hI
  have h19w : (0:ℝ) < 19 * w := by positivity
  have hsub : {t : ℝ | a ≤ t ∧ t ≤ b ∧ ¬ (1/19 ≤ Int.fract (t * w) ∧ 1/19 ≤ 1 - Int.fract (t * w))} ⊆
      ⋃ j ∈ I, Ioo ((19 * (j:ℝ) - 1) / (19 * w)) ((19 * (j:ℝ) + 1) / (19 * w)) := by
    rintro t ⟨hat, htb, hbad⟩
    obtain ⟨j, h1, h2⟩ := bad_arc (ha.trans hat) hw hbad
    have c1 : 19 * (j:ℝ) - 1 < t * (19 * w) := (div_lt_iff₀ h19w).mp h1
    have c2 : t * (19 * w) < 19 * j + 1 := (lt_div_iff₀ h19w).mp h2
    simp only [mem_iUnion, hI, Finset.mem_Icc]
    refine ⟨j, ⟨?_, ?_⟩, h1, h2⟩
    · apply Nat.ceil_le.mpr; nlinarith
    · apply Nat.le_floor; nlinarith
  have hcard : (I.card : ℝ) ≤ (b - a) * w + 21/19 := by
    rw [hI, Nat.card_Icc]
    have f1 := Nat.floor_le (show 0 ≤ b * w + 1/19 by nlinarith [mul_nonneg (ha.trans hab) hw.le])
    have f2 := Nat.le_ceil (a * w - 1/19)
    have hbw : 0 ≤ (b - a) * w := mul_nonneg (by linarith) hw.le
    rcases le_total ⌈a * w - 1/19⌉₊ (⌊b * w + 1/19⌋₊ + 1) with h | h
    · rw [Nat.cast_sub h]; push_cast; nlinarith
    · rw [Nat.sub_eq_zero_of_le h]; simp; linarith
  calc _ ≤ volume (⋃ j ∈ I, Ioo ((19 * (j:ℝ) - 1) / (19 * w)) ((19 * (j:ℝ) + 1) / (19 * w))) :=
        measure_mono hsub
    _ ≤ ∑ j ∈ I, volume (Ioo ((19 * (j:ℝ) - 1) / (19 * w)) ((19 * (j:ℝ) + 1) / (19 * w))) :=
        measure_biUnion_finset_le _ _
    _ = ∑ j ∈ I, ENNReal.ofReal (2 / (19 * w)) := by
        apply Finset.sum_congr rfl; intro j _
        rw [Real.volume_Ioo]; congr 1; field_simp; ring
    _ = ENNReal.ofReal (∑ j ∈ I, 2 / (19 * w)) := (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_const, nsmul_eq_mul]
        have e : ((b - a) * w + 21/19) * (2 / (19 * w)) = 2/19 * (b - a) + 42 / (361 * w) := by
          field_simp; ring
        rw [← e]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- Union bound: five sets whose measures add up to less than `b - a` miss a point of `[a,b]`. -/
lemma cover5 (a b f1 f2 f3 f4 f5 : ℝ) (S1 S2 S3 S4 S5 : Set ℝ)
    (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2) (hf3 : 0 ≤ f3) (hf4 : 0 ≤ f4) (hf5 : 0 ≤ f5)
    (h1 : volume S1 ≤ ENNReal.ofReal f1) (h2 : volume S2 ≤ ENNReal.ofReal f2)
    (h3 : volume S3 ≤ ENNReal.ofReal f3) (h4 : volume S4 ≤ ENNReal.ofReal f4)
    (h5 : volume S5 ≤ ENNReal.ofReal f5) (hlt : f1 + f2 + f3 + f4 + f5 < b - a) :
    ∃ t ∈ Icc a b, t ∉ S1 ∧ t ∉ S2 ∧ t ∉ S3 ∧ t ∉ S4 ∧ t ∉ S5 := by
  by_contra hne
  push Not at hne
  have hcov : Icc a b ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
    intro t ht
    by_contra hn
    simp only [mem_union, not_or] at hn
    exact hn.2 (hne t ht hn.1.1.1.1 hn.1.1.1.2 hn.1.1.2 hn.1.2)
  have hv : volume (Icc a b) ≤ volume S1 + volume S2 + volume S3 + volume S4 + volume S5 := by
    calc volume (Icc a b) ≤ volume (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) := measure_mono hcov
      _ ≤ volume (S1 ∪ S2 ∪ S3 ∪ S4) + volume S5 := measure_union_le _ _
      _ ≤ volume (S1 ∪ S2 ∪ S3) + volume S4 + volume S5 := by gcongr; exact measure_union_le _ _
      _ ≤ volume (S1 ∪ S2) + volume S3 + volume S4 + volume S5 := by gcongr; exact measure_union_le _ _
      _ ≤ volume S1 + volume S2 + volume S3 + volume S4 + volume S5 := by
          gcongr; exact measure_union_le _ _
  rw [Real.volume_Icc] at hv
  have hv2 := hv.trans (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5)
  rw [← ENNReal.ofReal_add hf1 hf2, ← ENNReal.ofReal_add (by positivity) hf3,
    ← ENNReal.ofReal_add (by positivity) hf4, ← ENNReal.ofReal_add (by positivity) hf5,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hv2
  linarith

/-- The 13 block speeds on a certified piece. -/
lemma block_good (A B Q v : ℕ) (hQ : 0 < Q)
    (h1 : (19 * (v * A / Q) + 1) * Q ≤ 19 * v * A) (h2 : 19 * v * B ≤ (19 * (v * A / Q) + 18) * Q)
    (t : ℝ) (hat : (A:ℝ)/Q ≤ t) (htb : t ≤ (B:ℝ)/Q) :
    1/19 ≤ Int.fract (t * v) ∧ 1/19 ≤ 1 - Int.fract (t * v) := by
  set k := v * A / Q
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have c1 : ((19 * k + 1 : ℕ) : ℝ) * Q ≤ ((19 * v * A : ℕ) : ℝ) := by exact_mod_cast h1
  have c2 : ((19 * v * B : ℕ) : ℝ) ≤ ((19 * k + 18 : ℕ) : ℝ) * Q := by exact_mod_cast h2
  push_cast at c1 c2
  have hA : (A:ℝ) ≤ t * Q := (div_le_iff₀ hQr).mp hat
  have hB : t * Q ≤ (B:ℝ) := (le_div_iff₀ hQr).mp htb
  have hv0 : (0:ℝ) ≤ v := Nat.cast_nonneg v
  have l1 : (19 * (k:ℝ) + 1) * Q ≤ 19 * (t * v) * Q := by nlinarith
  have l2 : 19 * (t * v) * Q ≤ (19 * (k:ℝ) + 18) * Q := by nlinarith
  have m1 : 19 * (k:ℝ) + 1 ≤ 19 * (t * v) := le_of_mul_le_mul_right l1 hQr
  have m2 : 19 * (t * v) ≤ 19 * (k:ℝ) + 18 := le_of_mul_le_mul_right l2 hQr
  have hfl : ⌊t * v⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have hfr : Int.fract (t * v) = t * v - k := by
    rw [← Int.self_sub_floor, hfl]; push_cast; ring
  rw [hfr]; constructor <;> linarith

lemma cast_sum_mul (P : List (ℕ × ℕ × ℕ)) (F : ℕ × ℕ × ℕ → ℕ) :
    (((P.map fun p => p.2.2 * F p).sum : ℕ) : ℝ) = (P.map fun p => (p.2.2 : ℝ) * (F p : ℝ)).sum := by
  induction P with
  | nil => simp
  | cons q P ih => simp [ih]

lemma sum_div_helper (P : List (ℕ × ℕ × ℕ)) (F G : ℕ × ℕ × ℕ → ℝ) (D : ℝ) :
    (P.map fun p => F p * (G p / D)).sum = (P.map fun p => F p * G p).sum / D := by
  induction P with
  | nil => simp
  | cons q P ih => simp [ih, add_div, mul_div_assoc]

lemma tot_cast (Q : ℕ) (P : List (ℕ × ℕ × ℕ)) (hQ : 0 < Q) (hlt : ∀ p ∈ P, p.1 < p.2.1) :
    (((P.map fun p => p.2.2 * (p.2.1 - p.1)).sum : ℕ) : ℝ) =
      Q * (P.map fun p => (p.2.2 : ℝ) * ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q)).sum := by
  rw [cast_sum_mul, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hQr : (Q:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub (hlt p hp).le]; field_simp

/-- For one extra speed `w`, the weighted bad length is at most `alpha` of the total weight, and at most
`beta` of it when `w ≥ 1024`. -/
lemma col_exists (Q W an ad bn bd : ℕ) (P : List (ℕ × ℕ × ℕ)) (hQ : 0 < Q) (hW : 1023 ≤ W)
    (had : 0 < ad) (hbd : 0 < bd) (hβα : bn * ad ≤ an * bd) (hlt : ∀ p ∈ P, p.1 < p.2.1)
    (hcol : ∀ w ∈ List.range' 1 W,
      ad * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
          fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
        ≤ an * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum))
    (hcolh : ∀ w ∈ List.range' 1024 (W - 1023),
      bd * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
          fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
        ≤ bn * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum))
    (htail : bd * (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
        (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q)).sum
      ≤ bn * (361 * (W + 1) * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum))
    (w : ℕ) (hw : 0 < w) :
    ∃ f : ℕ × ℕ × ℕ → ℝ, (∀ p ∈ P, 0 ≤ f p ∧
        volume {t : ℝ | (p.1:ℝ)/Q ≤ t ∧ t ≤ (p.2.1:ℝ)/Q ∧
          ¬ (1/19 ≤ Int.fract (t * w) ∧ 1/19 ≤ 1 - Int.fract (t * w))} ≤ ENNReal.ofReal (f p)) ∧
      (P.map fun p => (p.2.2 : ℝ) * f p).sum ≤
        (an:ℝ) / ad * (P.map fun p => (p.2.2 : ℝ) * ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q)).sum ∧
      (1024 ≤ w → (P.map fun p => (p.2.2 : ℝ) * f p).sum ≤
        (bn:ℝ) / bd * (P.map fun p => (p.2.2 : ℝ) * ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q)).sum) := by
  set T := (P.map fun p => (p.2.2 : ℝ) * ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q)).sum with hT
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hadr : (0:ℝ) < ad := by exact_mod_cast had
  have hbdr : (0:ℝ) < bd := by exact_mod_cast hbd
  have htot := tot_cast Q P hQ hlt
  have hT0 : 0 ≤ T := by
    have : (0:ℝ) ≤ (((P.map fun p => p.2.2 * (p.2.1 - p.1)).sum : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [htot] at this; exact nonneg_of_mul_nonneg_right (by linarith) hQr
  have hβα' : (bn:ℝ) / bd ≤ (an:ℝ) / ad := by
    rw [div_le_div_iff₀ hbdr hadr]; exact_mod_cast hβα
  by_cases hwW : w ≤ W
  · -- exact columns
    have hwr : (0:ℝ) < w := by exact_mod_cast hw
    have hD : (0:ℝ) < 19 * w * Q := by positivity
    refine ⟨fun p => ((((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
          fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum : ℕ)
          : ℝ) / (19 * w * Q), fun p _ => ⟨by positivity, vol_bad_exact p.1 p.2.1 Q w hQ hw⟩, ?_, ?_⟩
    · have hc := (Nat.cast_le (α := ℝ)).mpr (hcol w (List.mem_range'_1.mpr ⟨hw, by omega⟩))
      rw [Nat.cast_mul, Nat.cast_mul, cast_sum_mul, Nat.cast_mul, htot] at hc
      rw [sum_div_helper, div_le_iff₀ hD]
      rw [show (an:ℝ) / ad * T * (19 * w * Q) = (an * (19 * w * (Q * T))) / ad by field_simp]
      rw [le_div_iff₀ hadr]; push_cast at hc ⊢; linarith
    · intro hw1024
      have hc := (Nat.cast_le (α := ℝ)).mpr (hcolh w (List.mem_range'_1.mpr ⟨hw1024, by omega⟩))
      rw [Nat.cast_mul, Nat.cast_mul, cast_sum_mul, Nat.cast_mul, htot] at hc
      rw [sum_div_helper, div_le_iff₀ hD]
      rw [show (bn:ℝ) / bd * T * (19 * w * Q) = (bn * (19 * w * (Q * T))) / bd by field_simp]
      rw [le_div_iff₀ hbdr]; push_cast at hc ⊢; linarith
  · -- tail: every speed above W
    push Not at hwW
    have hwr : ((W:ℝ) + 1) ≤ w := by exact_mod_cast hwW
    have hW1 : (0:ℝ) < (W:ℝ) + 1 := by positivity
    have hE : (0:ℝ) < 361 * ((W:ℝ) + 1) * Q := by positivity
    have key : ∀ p ∈ P, (((min (361 * (W + 1) * (p.2.1 - p.1)) (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q) : ℕ))
        : ℝ) = min ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q)
          (2/19 * ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q) + 42 / (361 * ((W:ℝ) + 1))) * (361 * ((W:ℝ) + 1) * Q) := by
      intro p hp
      rw [Nat.cast_min, min_mul_of_nonneg _ _ hE.le]
      push_cast [Nat.cast_sub (hlt p hp).le]
      congr 1 <;> field_simp <;> ring
    refine ⟨fun p => min ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q)
          (2/19 * ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q) + 42 / (361 * ((W:ℝ) + 1))), ?_, ?_⟩
    · intro p hp
      have hab : (p.1 : ℝ) / Q < (p.2.1 : ℝ) / Q := by
        rw [div_lt_div_iff_of_pos_right hQr]; exact_mod_cast hlt p hp
      refine ⟨le_min (by linarith) (by positivity), ?_⟩
      have v1 : volume {t : ℝ | (p.1:ℝ)/Q ≤ t ∧ t ≤ (p.2.1:ℝ)/Q ∧
          ¬ (1/19 ≤ Int.fract (t * w) ∧ 1/19 ≤ 1 - Int.fract (t * w))} ≤
          ENNReal.ofReal ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q) := by
        rw [← Real.volume_Icc]; exact measure_mono fun t ht => ⟨ht.1, ht.2.1⟩
      have v2 := vol_bad_tail ((p.1 : ℝ) / Q) ((p.2.1 : ℝ) / Q) w (by positivity) hab.le
        (by linarith)
      have v3 : 42 / (361 * (w:ℝ)) ≤ 42 / (361 * ((W:ℝ) + 1)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith
      rcases min_cases ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q)
          (2/19 * ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q) + 42 / (361 * ((W:ℝ) + 1))) with ⟨h, _⟩ | ⟨h, _⟩
      · beta_reduce; rw [h]; exact v1
      · beta_reduce; rw [h]; exact v2.trans (ENNReal.ofReal_le_ofReal (by linarith))
    · have hc := (Nat.cast_le (α := ℝ)).mpr htail
      rw [Nat.cast_mul, cast_sum_mul, Nat.cast_mul, Nat.cast_mul, htot] at hc
      have e : (P.map fun p => (p.2.2 : ℝ) * (((min (361 * (W + 1) * (p.2.1 - p.1))
            (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q) : ℕ)) : ℝ)).sum =
          (P.map fun p => (p.2.2 : ℝ) * min ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q)
            (2/19 * ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q) + 42 / (361 * ((W:ℝ) + 1)))).sum *
            (361 * ((W:ℝ) + 1) * Q) := by
        rw [← List.sum_map_mul_right]; congr 1; apply List.map_congr_left
        intro p hp; rw [key p hp]; ring
      rw [e] at hc
      set X := (P.map fun p => (p.2.2 : ℝ) * min ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q)
            (2/19 * ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q) + 42 / (361 * ((W:ℝ) + 1)))).sum with hX
      have hb : X ≤ (bn:ℝ) / bd * T := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hbdr]
        have h1 : (X * bd) * (361 * ((W:ℝ) + 1) * Q) ≤ (bn * T) * (361 * ((W:ℝ) + 1) * Q) := by
          push_cast at hc; linear_combination hc
        exact le_of_mul_le_mul_right h1 hE
      exact ⟨hb.trans (mul_le_mul_of_nonneg_right hβα' hT0), fun _ => hb⟩

/-- A certificate for `M` gives a good time for the 13-block, `h ≥ 1024` and any four further speeds. -/
lemma cert_works (M h x y z u : ℕ) (hh : 1024 ≤ h) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u)
    (hc : ∃ (Q W an ad bn bd : ℕ) (P : List (ℕ × ℕ × ℕ)),
      0 < Q ∧ 1023 ≤ W ∧ 0 < ad ∧ 0 < bd ∧ bn * ad ≤ an * bd ∧ 4 * an * bd + bn * ad < ad * bd ∧
      0 < (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum ∧
      (∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13,
        (19 * (v * p.1 / Q) + 1) * Q ≤ 19 * v * p.1 ∧ 19 * v * p.2.1 ≤ (19 * (v * p.1 / Q) + 18) * Q) ∧
      (∀ w ∈ List.range' 1 W,
        ad * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
            fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
          ≤ an * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
      (∀ w ∈ List.range' 1024 (W - 1023),
        bd * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
            fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
          ≤ bn * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
      bd * (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
          (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q)).sum
        ≤ bn * (361 * (W + 1) * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' (M - 6) 13 ++ [h, x, y, z, u],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  obtain ⟨Q, W, an, ad, bn, bd, P, hQ, hW, had, hbd, hβα, h4, htot, hpc, hcol, hcolh, htail⟩ := hc
  have hlt : ∀ p ∈ P, p.1 < p.2.1 := fun p hp => (hpc p hp).1
  set T := (P.map fun p => (p.2.2 : ℝ) * ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q)).sum with hT
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hadr : (0:ℝ) < ad := by exact_mod_cast had
  have hbdr : (0:ℝ) < bd := by exact_mod_cast hbd
  have hTpos : 0 < T := by
    have h0 : (0:ℝ) < (((P.map fun p => p.2.2 * (p.2.1 - p.1)).sum : ℕ) : ℝ) := by exact_mod_cast htot
    rw [tot_cast Q P hQ hlt] at h0; exact pos_of_mul_pos_right h0 hQr.le
  have hab4 : 4 * ((an:ℝ) / ad) + (bn:ℝ) / bd < 1 := by
    have : ((4 * an * bd + bn * ad : ℕ) : ℝ) < ((ad * bd : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at this
    have e : 4 * ((an:ℝ) / ad) + (bn:ℝ) / bd = (4 * an * bd + bn * ad) / (ad * bd) := by field_simp
    rw [e, div_lt_one (by positivity)]; linarith
  obtain ⟨fh, fh1, -, fh3⟩ := col_exists Q W an ad bn bd P hQ hW had hbd hβα hlt hcol hcolh htail h (by omega)
  obtain ⟨fx, fx1, fx2, -⟩ := col_exists Q W an ad bn bd P hQ hW had hbd hβα hlt hcol hcolh htail x hx
  obtain ⟨fy, fy1, fy2, -⟩ := col_exists Q W an ad bn bd P hQ hW had hbd hβα hlt hcol hcolh htail y hy
  obtain ⟨fz, fz1, fz2, -⟩ := col_exists Q W an ad bn bd P hQ hW had hbd hβα hlt hcol hcolh htail z hz
  obtain ⟨fu, fu1, fu2, -⟩ := col_exists Q W an ad bn bd P hQ hW had hbd hβα hlt hcol hcolh htail u hu
  have hsum : (P.map fun p => (p.2.2 : ℝ) * (fh p + fx p + fy p + fz p + fu p)).sum <
      (P.map fun p => (p.2.2 : ℝ) * ((p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q)).sum := by
    simp only [mul_add, List.sum_map_add]
    have hb := fh3 hh
    have : (4 * ((an:ℝ) / ad) + (bn:ℝ) / bd) * T < T := by nlinarith
    linarith
  obtain ⟨p, hp, hplt⟩ := List.exists_lt_of_sum_lt _ _ hsum
  have hd : (0:ℝ) ≤ p.2.2 := Nat.cast_nonneg _
  have hlt' : fh p + fx p + fy p + fz p + fu p < (p.2.1 : ℝ) / Q - (p.1 : ℝ) / Q :=
    lt_of_mul_lt_mul_left hplt hd
  obtain ⟨t, ⟨hat, htb⟩, nh, nx, ny, nz, nu⟩ := cover5 _ _ _ _ _ _ _ _ _ _ _ _
    (fh1 p hp).1 (fx1 p hp).1 (fy1 p hp).1 (fz1 p hp).1 (fu1 p hp).1
    (fh1 p hp).2 (fx1 p hp).2 (fy1 p hp).2 (fz1 p hp).2 (fu1 p hp).2 hlt'
  refine ⟨t, le_trans (by positivity) hat, ?_⟩
  intro v hv
  rw [dist_iff_fract']
  rcases List.mem_append.mp hv with hv | hv
  · exact block_good p.1 p.2.1 Q v hQ ((hpc p hp).2 v hv).1 ((hpc p hp).2 v hv).2 t hat htb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · by_contra g; exact nh ⟨hat, htb, g⟩
    · by_contra g; exact nx ⟨hat, htb, g⟩
    · by_contra g; exact ny ⟨hat, htb, g⟩
    · by_contra g; exact nz ⟨hat, htb, g⟩
    · by_contra g; exact nu ⟨hat, htb, g⟩

end ReductionProofs

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 M h x y z u hM1 hM2 hh hx hy hz hu
  apply cert_works M h x y z u hh hx hy hz hu
  rcases (by omega : M ≤ 60 ∨ (61 ≤ M ∧ M ≤ 400) ∨ (401 ≤ M ∧ M ≤ 750) ∨ 751 ≤ M) with hr | hr | hr | hr
  · exact h1 M hM1 hr
  · exact h2 M hr.1 hr.2
  · exact h3 M hr.1 hr.2
  · exact h4 M hr hM2

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1
