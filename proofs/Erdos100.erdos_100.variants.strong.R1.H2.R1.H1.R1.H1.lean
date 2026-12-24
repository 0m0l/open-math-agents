import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H1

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

private lemma line_diam (A : Finset ℝ²)
    (hsep : Erdos100.DistancesSeparated A)
    (hcol : Collinear ℝ (A : Set ℝ²)) (hne : A.Nonempty) :
    (A.card : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²) := by
  obtain ⟨p0, hp0⟩ := hne
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show p0 ∈ (A : Set ℝ²) from hp0)).mp hcol
  have hv' : ∀ p ∈ A, ∃ r : ℝ, p = r • v +ᵥ p0 := fun p hp => hv p (Finset.mem_coe.mpr hp)
  choose! r hr using hv'
  obtain ⟨pm, hpm, hmin⟩ := A.exists_min_image r ⟨p0, hp0⟩
  have hdist : ∀ p ∈ A, dist pm p = (r p - r pm) * ‖v‖ := by
    intro p hp
    have e1 := hr p hp
    have e2 := hr pm hpm
    calc dist pm p = dist (r pm • v +ᵥ p0) (r p • v +ᵥ p0) := by rw [← e1, ← e2]
      _ = (r p - r pm) * ‖v‖ := by
        rw [dist_vadd_cancel_right, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmin p hp))]
  have hinj : Set.InjOn (fun p => dist pm p) (A : Set ℝ²) := by
    intro p hp q hq hpq
    have hp' := Finset.mem_coe.mp hp
    have hq' := Finset.mem_coe.mp hq
    have hpq' : dist pm p = dist pm q := hpq
    rw [hdist p hp', hdist q hq'] at hpq'
    by_cases hv0 : v = 0
    · calc p = r p • v +ᵥ p0 := hr p hp'
        _ = r q • v +ᵥ p0 := by rw [hv0, smul_zero, smul_zero]
        _ = q := (hr q hq').symm
    · have h1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hv0) hpq'
      have h2 : r p = r q := by linarith
      calc p = r p • v +ᵥ p0 := hr p hp'
        _ = r q • v +ᵥ p0 := by rw [h2]
        _ = q := (hr q hq').symm
  have hbd : ∀ p ∈ A, dist pm p ≤ Metric.diam (A : Set ℝ²) := fun p hp =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.mpr hpm)
      (Finset.mem_coe.mpr hp)
  have hinj2 : Set.InjOn (fun p => ⌊dist pm p⌋₊) (A : Set ℝ²) := by
    intro p hp q hq hpq
    have hp' := Finset.mem_coe.mp hp
    have hq' := Finset.mem_coe.mp hq
    have hpq' : ⌊dist pm p⌋₊ = ⌊dist pm q⌋₊ := hpq
    apply hinj hp hq
    show dist pm p = dist pm q
    by_contra hneq
    have h1 := hsep pm p pm q hpm hp' hpm hq' hneq
    have h2 := Nat.floor_le (dist_nonneg (x := pm) (y := p))
    have h3 := Nat.floor_le (dist_nonneg (x := pm) (y := q))
    have h4 := Nat.lt_floor_add_one (dist pm p)
    have h5 := Nat.lt_floor_add_one (dist pm q)
    rw [hpq'] at h2 h4
    have h6 : |dist pm p - dist pm q| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    linarith
  have hcard : A.card ≤ ⌊Metric.diam (A : Set ℝ²)⌋₊ + 1 := by
    rw [← Finset.card_image_of_injOn hinj2, ← Finset.card_range (⌊Metric.diam (A : Set ℝ²)⌋₊ + 1)]
    apply Finset.card_le_card
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.floor_le_floor (hbd p hp))
  have h7 : ((⌊Metric.diam (A : Set ℝ²)⌋₊ : ℕ) : ℝ) ≤ Metric.diam (A : Set ℝ²) :=
    Nat.floor_le Metric.diam_nonneg
  have h8 : (A.card : ℝ) ≤ (⌊Metric.diam (A : Set ℝ²)⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

theorem solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1.H1 :=
  ⟨ncard_distances_le_diam, line_diam⟩

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H1.solution
