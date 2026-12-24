import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open scoped EuclideanGeometry

/-- A finite set of reals with gaps at least 1 and all elements at least m reaches m + k - 1. -/
theorem sep_reach (m : ℝ) : ∀ (k : ℕ) (S : Finset ℝ), S.card = k + 1 → (∀ x ∈ S, m ≤ x) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) → ∃ x ∈ S, m + k ≤ x := by
  intro k
  induction k with
  | zero =>
    intro S hS hm _
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨x, hx, by simpa using hm x hx⟩
  | succ k ih =>
    intro S hS hm hsep
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hM := S.max'_mem hne
    obtain ⟨x, hx, hxk⟩ := ih (S.erase (S.max' hne)) (by rw [Finset.card_erase_of_mem hM]; omega)
      (fun x hx => hm x (Finset.mem_of_mem_erase hx))
      (fun x hx y hy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have hxS := Finset.mem_of_mem_erase hx
    have h1 := hsep _ hM x hxS (Finset.ne_of_mem_erase hx).symm
    rw [abs_of_nonneg (sub_nonneg.mpr (S.le_max' x hxS))] at h1
    exact ⟨_, hM, by push_cast; linarith⟩

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  refine Filter.Eventually.of_forall ?_
  rintro n A - hsep ⟨u, hu, v, hv, huv, hm, hn⟩
  set S : Set ℝ := { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q } with hS
  have hfin : S.Finite := by
    refine ((A.finite_toSet.prod A.finite_toSet).image (fun z => dist z.1 z.2)).subset ?_
    rintro d ⟨p, hp, q, hq, _, rfl⟩
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  have hpos : 0 < S.ncard := (Set.ncard_pos hfin).mpr ⟨_, u, hu, v, hv, huv, rfl⟩
  obtain ⟨x, hx, hxk⟩ := sep_reach (dist u v) (S.ncard - 1) hfin.toFinset
    (by rw [← Set.ncard_eq_toFinset_card S hfin]; omega)
    (by
      intro x hx
      obtain ⟨p, hp, q, hq, hpq, rfl⟩ := hfin.mem_toFinset.mp hx
      exact hm p hp q hq hpq)
    (by
      intro x hx y hy hxy
      obtain ⟨p, hp, q, hq, _, rfl⟩ := hfin.mem_toFinset.mp hx
      obtain ⟨r, hr, s, hs, _, rfl⟩ := hfin.mem_toFinset.mp hy
      exact hsep p q r s hp hq hr hs hxy)
  obtain ⟨p, hp, q, hq, _, rfl⟩ := hfin.mem_toFinset.mp hx
  have hd := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  rw [Nat.cast_sub hpos, Nat.cast_one] at hxk
  linarith
