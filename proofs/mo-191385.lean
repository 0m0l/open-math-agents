import OMAStatements.S_mo_191385
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191385.main := by
  intro K _ _ _
  constructor
  · intro hA x
    refine ⟨fun y ⟨q, hq, hy⟩ => hy, fun b hb => ?_⟩
    by_contra hbx
    push Not at hbx
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hbx
    exact absurd (hb ⟨q, rfl, h2.le⟩) (not_le.mpr h1)
  · intro h
    rw [archimedean_iff_nat_lt]
    by_contra hc
    push Not at hc
    obtain ⟨x, hx⟩ := hc
    have hx1 : (1:K) ≤ x := by simpa using hx 1
    have hxpos : 0 < x := lt_of_lt_of_le one_pos hx1
    have hub : (0:K) ∈ upperBounds {y : K | ∃ q : ℚ, y = (q : K) ∧ y ≤ x⁻¹} := by
      rintro y ⟨q, rfl, hq⟩
      by_contra hq0
      push Not at hq0
      obtain ⟨n, hn⟩ := exists_nat_gt q⁻¹
      have h3 : ((q⁻¹ : ℚ) : K) < n := by exact_mod_cast hn
      have h2 := hx n
      have h4 : (q:K)⁻¹ < x := by push_cast at h3; linarith
      have := (inv_lt_comm₀ hq0 hxpos).mp h4
      linarith
    have := (h x⁻¹).2 hub
    have : 0 < x⁻¹ := inv_pos.mpr hxpos
    linarith
