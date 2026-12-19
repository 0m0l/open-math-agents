import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R4.H1 := by
  intro t s h hne hrel
  have hD : ∀ i, 1 - s i + h * s i ≠ 0 := by
    intro i hD
    obtain ⟨a1, a2, a3, a4, a5⟩ := hne i
    have hr := hrel i
    have hh : h * s i = s i - 1 := by linarith
    have h3 : t i * (1 - s i) = (s i - 1) * (1 - t i) := by rw [hr, hh]
    have h4 : s i = 1 := by nlinarith [h3]
    exact a4 h4
  have ht : ∀ i, t i = h * s i / (1 - s i + h * s i) := by
    intro i
    rw [eq_div_iff (hD i)]
    have := hrel i
    linarith
  have h1 : ∀ i, 1 - t i = (1 - s i) / (1 - s i + h * s i) := by
    intro i
    rw [ht i, eq_div_iff (hD i), sub_mul, div_mul_cancel₀ _ (hD i)]; ring
  have hs : ∀ i, 1 - s i ≠ 0 := fun i h0 => (hne i).2.2.2.1 (by linarith)
  have hsi : ∀ i, s i ≠ 0 := fun i => (hne i).2.2.1
  have hh : h ≠ 0 := by
    intro h0
    have h5 := hrel 0
    rw [h0] at h5
    have : t 0 * (1 - s 0) = 0 := by simpa using h5
    rcases mul_eq_zero.mp this with h6 | h6
    · exact (hne 0).1 h6
    · exact hs 0 h6
  have hh1 : h - 1 ≠ 0 := by
    intro h0
    have hh1 : h = 1 := by linarith
    have h5 := hrel 2
    rw [hh1] at h5
    exact (hne 2).2.2.2.2 (by linarith)
  have e2 : t 2 - s 2 = s 2 * (h - 1) * (1 - s 2) / (1 - s 2 + h * s 2) := by
    rw [ht 2]; have := hD 2; field_simp; ring
  rw [e2, h1 0, h1 1, ht 0, ht 1, ht 2]
  have d0 := hD 0
  have d1 := hD 1
  have d2 := hD 2
  have := hs 0; have := hs 1; have := hs 2
  have := hsi 0; have := hsi 1; have := hsi 2
  generalize hq0 : 1 - s 0 + h * s 0 = D0 at *
  generalize hq1 : 1 - s 1 + h * s 1 = D1 at *
  generalize hq2 : 1 - s 2 + h * s 2 = D2 at *
  field_simp
  subst hq0 hq1 hq2
  ring
