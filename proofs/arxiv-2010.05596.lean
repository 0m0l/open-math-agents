import OMAStatements.S_arxiv_2010_05596
import Mathlib

open OMA.S_arxiv_2010_05596 in
theorem OMA.P2010_05596.dhg : ∀ m1 mi z : ℂ,
      m1 ≠ 0 → mi ≠ 0 → m1 + mi ≠ 0 → m1 - mi ≠ 0 →
      z ^ 2 ≠ mi ^ 2 → z ^ 2 ≠ m1 ^ 2 →
      (-(z * (z ^ 2 - mi ^ 2)) / (z ^ 2 - m1 ^ 2)) ^ 2 =
        QdHG m1 mi ((m1 ^ 2 - mi ^ 2) / (z ^ 2 - mi ^ 2)) := by
  intro m1 mi z h1 hi hp hm hz1 hz2
  have a : z ^ 2 - mi ^ 2 ≠ 0 := sub_ne_zero.mpr hz1
  have b : z ^ 2 - m1 ^ 2 ≠ 0 := sub_ne_zero.mpr hz2
  have c : m1 ^ 2 - mi ^ 2 ≠ 0 := by
    have : m1 ^ 2 - mi ^ 2 = (m1 + mi) * (m1 - mi) := by ring
    rw [this]; exact mul_ne_zero hp hm
  have hx1 : (m1 ^ 2 - mi ^ 2) / (z ^ 2 - mi ^ 2) - 1 = (m1 ^ 2 - z ^ 2) / (z ^ 2 - mi ^ 2) := by
    field_simp; ring
  have hnum : mi ^ 2 * ((m1 ^ 2 - mi ^ 2) / (z ^ 2 - mi ^ 2)) - (mi ^ 2 - m1 ^ 2)
      = (m1 ^ 2 - mi ^ 2) * z ^ 2 / (z ^ 2 - mi ^ 2) := by
    field_simp; ring
  unfold QdHG
  rw [hx1, hnum]
  have d : m1 ^ 2 - z ^ 2 ≠ 0 := fun h => b (by linear_combination -h)
  field_simp
  ring

open OMA.S_arxiv_2010_05596 in
theorem OMA.P2010_05596.hg : ∀ m0 m1 mi s z : ℂ,
      m0 ≠ 0 → m1 ≠ 0 → mi ≠ 0 →
      s ^ 2 = (m0 + m1 + mi) * (m0 + m1 - mi) * (m0 - m1 + mi) * (m0 - m1 - mi) →
      s ≠ 0 → z ≠ 0 →
      z ≠ -((m0 + mi) ^ 2 - m1 ^ 2) / s → z ≠ -((m0 - mi) ^ 2 - m1 ^ 2) / s →
      z ≠ ((m1 + mi) ^ 2 - m0 ^ 2) / s → z ≠ ((m1 - mi) ^ 2 - m0 ^ 2) / s →
      (4 * mi ^ 3 * z ^ 2 * (z - z⁻¹) /
          (s * (z - -((m0 + mi) ^ 2 - m1 ^ 2) / s) * (z - -((m0 - mi) ^ 2 - m1 ^ 2) / s) *
            (z - ((m1 + mi) ^ 2 - m0 ^ 2) / s) * (z - ((m1 - mi) ^ 2 - m0 ^ 2) / s))) ^ 2 =
        QHG m0 m1 mi
          (s / (4 * mi ^ 2) * (z + z⁻¹) + (mi ^ 2 + m0 ^ 2 - m1 ^ 2) / (2 * mi ^ 2)) := by
  intro m0 m1 mi s z _ _ hi hs hs0 hz h1 h2 h3 h4
  have e1 : z - -((m0 + mi) ^ 2 - m1 ^ 2) / s ≠ 0 := sub_ne_zero.mpr h1
  have e2 : z - -((m0 - mi) ^ 2 - m1 ^ 2) / s ≠ 0 := sub_ne_zero.mpr h2
  have e3 : z - ((m1 + mi) ^ 2 - m0 ^ 2) / s ≠ 0 := sub_ne_zero.mpr h3
  have e4 : z - ((m1 - mi) ^ 2 - m0 ^ 2) / s ≠ 0 := sub_ne_zero.mpr h4
  set P1 := z - -((m0 + mi) ^ 2 - m1 ^ 2) / s with hP1
  set P2 := z - -((m0 - mi) ^ 2 - m1 ^ 2) / s with hP2
  set P3 := z - ((m1 + mi) ^ 2 - m0 ^ 2) / s with hP3
  set P4 := z - ((m1 - mi) ^ 2 - m0 ^ 2) / s with hP4
  set x := s / (4 * mi ^ 2) * (z + z⁻¹) + (mi ^ 2 + m0 ^ 2 - m1 ^ 2) / (2 * mi ^ 2) with hx
  have hN : mi ^ 2 * x ^ 2 - (mi ^ 2 - m1 ^ 2 + m0 ^ 2) * x + m0 ^ 2
      = s ^ 2 * (z ^ 2 - 1) ^ 2 / (16 * mi ^ 2 * z ^ 2) := by
    rw [hx]
    field_simp
    linear_combination (256 * z ^ 2) * hs
  have hx1 : x - 1 = s * P3 * P4 / (4 * mi ^ 2 * z) := by
    rw [hx, hP3, hP4]
    field_simp
    linear_combination (2:ℂ) * hs
  have hx0 : x = s * P1 * P2 / (4 * mi ^ 2 * z) := by
    rw [hx, hP1, hP2]
    field_simp
    linear_combination (2:ℂ) * hs
  unfold QHG
  rw [hN, hx1, hx0]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_05596.main :=
  ⟨OMA.P2010_05596.hg, OMA.P2010_05596.dhg⟩
