import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
Sub-reduction of Erdos100.erdos_100.variants.strong.R1.H2.R1.H2.R1.H3.R1.H3:

* H1: Thin-strip diameter bound: any distance-separated planar set containing a subset of
  size at least (1 - eps / 3) * n + 1 within a slab of width sqrt (eps / 3) has diameter
  at least (1 - eps) * n.
* H2: Diametral-endpoint sparsity and strict distance separation: if all pairwise distances
  differ from 1, then every distinct pair has distance strictly greater than 1, the number
  of distinct positive distances is strictly less than the diameter, and there exists a
  diametral pair u, v with at most 2 * (floor r + 1) points on every circle around u of
  radius r and at most 2 * (floor R + 1)^2 points in every closed ball around u of radius R.
* H3: The remaining narrow-band core incorporating the thin-strip width lower bound and
  diametral-endpoint sparsity from H1 and H2.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1

open Erdos100
open scoped EuclideanGeometry

def H1 : Prop :=
  ∀ ε > (0 : ℝ), ε < 1 / 4 →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
      A.card = n → Erdos100.DistancesSeparated A →
      (∃ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 ∧ ∃ S ⊆ A,
        (1 - ε / 3) * n + 1 ≤ (S.card : ℝ) ∧
        ∀ p ∈ S, ∀ q ∈ S, |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1| ≤ Real.sqrt (ε / 3)) →
      (1 - ε) * n ≤ Metric.diam (A : Set ℝ²)

def H2 : Prop :=
  ∀ A : Finset ℝ², 2 ≤ A.card →
    Erdos100.DistancesSeparated A →
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 < dist p q) ∧
    ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) <
      Metric.diam (A : Set ℝ²) ∧
    ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ dist u v = Metric.diam (A : Set ℝ²) ∧
      (∀ r : ℝ, 0 ≤ r →
        (A.filter (fun z => dist u z = r)).card ≤ 2 * (Nat.floor r + 1)) ∧
      (∀ R : ℝ, 0 ≤ R →
        (A.filter (fun z => dist u z ≤ R)).card ≤ 2 * (Nat.floor R + 1) ^ 2)

def H3 : Prop :=
  ∀ ε > (0 : ℝ), ε < 1 / 4 →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
      A.card = n → Erdos100.DistancesSeparated A →
      ¬ Collinear ℝ (A : Set ℝ²) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
      { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
      ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) < (1 - ε) * n →
      (∀ L : Finset ℝ², L ⊆ A → L.Nonempty → Collinear ℝ (L : Set ℝ²) →
        (L.card : ℝ) < (1 - ε) * n + 1) →
      (1 - 2 * ε) * n < Metric.diam (A : Set ℝ²) →
      (1 / 20 : ℝ) * Real.sqrt n <
        ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) →
      (∀ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 → ∀ S ⊆ A,
        (1 - ε / 3) * n + 1 ≤ (S.card : ℝ) →
        ∃ p ∈ S, ∃ q ∈ S, Real.sqrt (ε / 3) < |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1|) →
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 < dist p q) →
      ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) <
        Metric.diam (A : Set ℝ²) →
      (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ dist u v = Metric.diam (A : Set ℝ²) ∧
        (∀ r : ℝ, 0 ≤ r →
          (A.filter (fun z => dist u z = r)).card ≤ 2 * (Nat.floor r + 1)) ∧
        (∀ R : ℝ, 0 ≤ R →
          (A.filter (fun z => dist u z ≤ R)).card ≤ 2 * (Nat.floor R + 1) ^ 2)) →
      (1 - ε) * n ≤ Metric.diam (A : Set ℝ²)

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 ε hε hε4
  filter_upwards [h1 ε hε hε4, h3 ε hε hε4, Filter.eventually_ge_atTop 2]
    with n hn1 hn3 hn2 A hcard hsep hcol hunit hk_lt_n1 hk_lt hL hdiam hk_gt
  by_cases hstrip : ∃ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 ∧ ∃ S ⊆ A,
      (1 - ε / 3) * n + 1 ≤ (S.card : ℝ) ∧
      ∀ p ∈ S, ∀ q ∈ S, |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1| ≤ Real.sqrt (ε / 3)
  · exact hn1 A hcard hsep hstrip
  · have hstrip' : ∀ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 → ∀ S ⊆ A,
        (1 - ε / 3) * n + 1 ≤ (S.card : ℝ) →
        ∃ p ∈ S, ∃ q ∈ S, Real.sqrt (ε / 3) < |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1| := by
      intro e he S hSA hScard
      by_contra hcon
      exact hstrip ⟨e, he, S, hSA, hScard, fun p hp q hq =>
        not_lt.mp (fun hlt => hcon ⟨p, hp, q, hq, hlt⟩)⟩
    have hn2' : 2 ≤ A.card := by omega
    obtain ⟨hgt1, hk_diam, huv⟩ := h2 A hn2' hsep hunit
    exact hn3 A hcard hsep hcol hunit hk_lt_n1 hk_lt hL hdiam hk_gt hstrip' hgt1 hk_diam huv

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1
