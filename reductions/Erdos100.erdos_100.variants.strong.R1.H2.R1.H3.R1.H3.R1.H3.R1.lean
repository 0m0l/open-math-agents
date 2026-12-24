import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
Sub-reduction of Erdos100.erdos_100.variants.strong.R1.H2.R1.H3.R1.H3.R1.H3 (the core of the exact bound).
The window for the diameter D shrinks from (1 - ε) * n ≤ D < n - 1 to n - 2 ≤ D < n - 1.

* H1: the exact bound for structured sets. The set lies in a slab of width √n / 200, or at least
  21 n / 25 points lie on one line (before: 9 n / 10).
* H2: the core, only for sets with n - 2 ≤ diam A < n - 1.

Method: take a set with (1 - ε) * n ≤ D < n - 1. Keep a pair at distance D and delete points until
⌊D⌋ + 2 points are left. The diameter does not change, so the smaller set is in the window of H2. If the
smaller set is structured, then H1 applies to it.

H2 is a special case of the target, so no strength is added. H2 is not proved here. The same deletion
works for every set with D < n - 1, so H1 and H2 together give the full strong form of Erdos
Problem 100, which is open.
-/

-- Credit: @bigdegenenergy
-- Distance count: copied from reductions/Erdos100.erdos_100.variants.strong.R2.lean (Credit: @green-notes)

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1

open Erdos100
open scoped EuclideanGeometry

private lemma finset_separated_max_ge_card :
    ∀ (k : ℕ) (S : Finset ℝ), S.card = k →
      (∀ x ∈ S, (1 : ℝ) ≤ x) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 : ℝ) ≤ |x - y|) →
      ∀ hk : 0 < k, ∃ m ∈ S, (k : ℝ) ≤ m := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    intro S hcard hge1 hsep _
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hSne
    have hm_mem : m ∈ S := Finset.max'_mem S hSne
    cases k with
    | zero =>
      exact ⟨m, hm_mem, by simpa using hge1 m hm_mem⟩
    | succ k' =>
      let S' := S.erase m
      have hcard' : S'.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hm_mem, hcard]
        omega
      have hge1' : ∀ x ∈ S', (1 : ℝ) ≤ x := fun x hx => hge1 x (Finset.mem_of_mem_erase hx)
      have hsep' : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → (1 : ℝ) ≤ |x - y| :=
        fun x hx y hy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      obtain ⟨m', hm'_mem, hm'_ge⟩ := ih S' hcard' hge1' hsep' (Nat.succ_pos k')
      have hm'_ne : m' ≠ m := Finset.ne_of_mem_erase hm'_mem
      have hm'_in : m' ∈ S := Finset.mem_of_mem_erase hm'_mem
      have hm'_le : m' ≤ m := Finset.le_max' S m' hm'_in
      have hdiff : (1 : ℝ) ≤ m - m' := by
        have habs := hsep m hm_mem m' hm'_in hm'_ne.symm
        rwa [abs_of_nonneg (sub_nonneg.mpr hm'_le)] at habs
      refine ⟨m, hm_mem, ?_⟩
      push_cast at hm'_ge ⊢
      linarith

private lemma ncard_distances_le_diam (A : Finset ℝ²)
    (hsep : Erdos100.DistancesSeparated A) :
    ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) ≤
      Metric.diam (A : Set ℝ²) := by
  classical
  let S : Set ℝ := { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }
  have hS_fin : S.Finite := by
    refine ((A.finite_toSet.prod A.finite_toSet).image (fun pq : ℝ² × ℝ² => dist pq.1 pq.2)).subset ?_
    rintro d ⟨p, hp, q, hq, _, rfl⟩
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  rw [Set.ncard_eq_toFinset_card S hS_fin]
  by_cases hne : hS_fin.toFinset.Nonempty
  · have hpos : 0 < hS_fin.toFinset.card := Finset.card_pos.mpr hne
    have hge1 : ∀ x ∈ hS_fin.toFinset, (1 : ℝ) ≤ x := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      obtain ⟨p, hp, q, hq, hpq, rfl⟩ := hx
      have hne0 : dist p q ≠ dist p p := by
        rw [dist_self]
        exact dist_ne_zero.mpr hpq
      have h1 := hsep p q p p hp hq hp hp hne0
      rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h1
      exact h1
    have hsepS : ∀ x ∈ hS_fin.toFinset, ∀ y ∈ hS_fin.toFinset, x ≠ y → (1 : ℝ) ≤ |x - y| := by
      intro x hx y hy hxy
      rw [Set.Finite.mem_toFinset] at hx hy
      obtain ⟨p₁, hp₁, q₁, hq₁, _, rfl⟩ := hx
      obtain ⟨p₂, hp₂, q₂, hq₂, _, rfl⟩ := hy
      exact hsep p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hxy
    obtain ⟨m, hm_mem, hm_ge⟩ :=
      finset_separated_max_ge_card hS_fin.toFinset.card hS_fin.toFinset rfl hge1 hsepS hpos
    rw [Set.Finite.mem_toFinset] at hm_mem
    obtain ⟨p, hp, q, hq, _, rfl⟩ := hm_mem
    exact le_trans hm_ge (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp [Metric.diam_nonneg]

private theorem deletion (A : Finset ℝ²) {n : ℕ} (hcard : A.card = n) (hn : 2 ≤ n)
    (h1 : 1 ≤ Metric.diam (A : Set ℝ²)) (hlt : Metric.diam (A : Set ℝ²) < (n : ℝ) - 1) :
    ∃ m : ℕ, ∃ B ⊆ A, B.card = m ∧ Metric.diam (B : Set ℝ²) = Metric.diam (A : Set ℝ²) ∧
      (m : ℝ) - 2 ≤ Metric.diam (A : Set ℝ²) ∧ Metric.diam (A : Set ℝ²) < (m : ℝ) - 1 := by
  classical
  have hne : (A ×ˢ A).Nonempty := by
    have h : A.Nonempty := Finset.card_pos.mp (by omega)
    exact h.product h
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := Finset.exists_max_image (A ×ˢ A) (fun x => dist x.1 x.2) hne
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  simp only at hu hv hmax
  have hD : Metric.diam (A : Set ℝ²) = dist u v := by
    apply le_antisymm
    · exact Metric.diam_le_of_forall_dist_le dist_nonneg fun p hp q hq =>
        hmax (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
    · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hu hv
  set D := Metric.diam (A : Set ℝ²) with hDdef
  have hf1 := Nat.floor_le (show 0 ≤ D by linarith)
  have hf2 := Nat.lt_floor_add_one D
  have hmn : ⌊D⌋₊ + 2 ≤ n := by
    have h : (⌊D⌋₊ : ℝ) + 1 < n := by linarith
    have h' : ⌊D⌋₊ + 1 < n := by exact_mod_cast h
    omega
  have hsub : ({u, v} : Finset ℝ²) ⊆ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu
    · rw [Finset.mem_singleton.mp hx]; exact hv
  obtain ⟨B, hB1, hB2, hBc⟩ := Finset.exists_subsuperset_card_eq hsub
    (show ({u, v} : Finset ℝ²).card ≤ ⌊D⌋₊ + 2 from Finset.card_le_two.trans (by omega))
    (show ⌊D⌋₊ + 2 ≤ A.card by omega)
  refine ⟨⌊D⌋₊ + 2, B, hB2, hBc, ?_, ?_, ?_⟩
  · apply le_antisymm
    · exact Metric.diam_mono (Finset.coe_subset.mpr hB2) A.finite_toSet.isBounded
    · rw [hD]
      exact Metric.dist_le_diam_of_mem B.finite_toSet.isBounded
        (Finset.mem_coe.mpr (hB1 (by simp))) (Finset.mem_coe.mpr (hB1 (by simp)))
  · push_cast; linarith
  · push_cast; linarith

/-- Structured case: a slab of width √n / 200, or 21 n / 25 points on one line. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    ((∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      ∀ p ∈ A, ∀ q ∈ A, |a * (p 0 - q 0) + b * (p 1 - q 1)| ≤ Real.sqrt n / 200) ∨
     (∃ B ⊆ A, 21 * n ≤ 25 * B.card ∧ Collinear ℝ (B : Set ℝ²))) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

/-- The core: no unstructured set has its diameter in the window [n - 2, n - 1). -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
    { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
    (n : ℝ) - 2 ≤ Metric.diam (A : Set ℝ²) →
    (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      ∃ p ∈ A, ∃ q ∈ A, Real.sqrt n / 200 < |a * (p 0 - q 0) + b * (p 1 - q 1)|) →
    (∀ B ⊆ A, Collinear ℝ (B : Set ℝ²) → 25 * B.card < 21 * n) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h1.and h2)
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 * N + 2)] with n hn A hcard hsep _ hunit _ hdiam _ _
  by_contra hlt
  push Not at hlt
  have hnR : 2 * (N : ℝ) + 2 ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨m, B, hBA, hBc, hBD, hm1, hm2⟩ := deletion A hcard (by omega) (by linarith) hlt
  have hNm : N ≤ m := by
    have h : (N : ℝ) ≤ m := by linarith
    exact_mod_cast h
  obtain ⟨g1, g2⟩ := hN m hNm
  have hBsep : Erdos100.DistancesSeparated B := fun p q r s hp hq hr hs =>
    hsep p q r s (hBA hp) (hBA hq) (hBA hr) (hBA hs)
  have hno := mt (g1 B hBc hBsep) (by rw [hBD]; exact not_le.mpr hm2)
  refine absurd (g2 B hBc hBsep (fun p hp q hq => hunit p (hBA hp) q (hBA hq)) ?_
    (by rw [hBD]; exact hm1) ?_ ?_) (by rw [hBD]; exact not_le.mpr hm2)
  · have h := ncard_distances_le_diam B hBsep
    rw [hBD] at h
    have h' : ({ d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q }.ncard : ℝ) + 1 < m := by linarith
    have h'' : { d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q }.ncard + 1 < m := by exact_mod_cast h'
    omega
  · intro a b hab
    by_contra hcon
    push Not at hcon
    exact hno (Or.inl ⟨a, b, hab, hcon⟩)
  · intro C hC hCc
    by_contra hcon
    exact hno (Or.inr ⟨C, hC, not_lt.mp hcon, hCc⟩)

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1
