import OMAStatements.S_mo_313544
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313544.main := by
  intro K V _ _ _ s x y hs hr v a b hx hy
  have hss : ∀ u, s (s u) = u := fun u => by
    have := LinearMap.congr_fun hs u
    simpa using this
  have h1 : ∀ u, s (y u) = x (s u) + u := fun u => by
    have := LinearMap.congr_fun hr u
    simpa using this
  have hxs : x (s v) = b • s v - v := by
    have := h1 v
    rw [hy, map_smul] at this
    rw [this]; abel
  have hys : y (s v) = a • s v + v := by
    have h := congrArg s (h1 (s v))
    simp only [map_add, hss] at h
    rw [h, hx, map_smul]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [map_sub, map_smul, hxs, hx]
    module
  · rw [map_sub, map_smul, hys, hy]
    module
  · intro c hv hc
    have hc2 : c * c = 1 := by
      have := hss v
      rw [hc, map_smul, hc, smul_smul] at this
      have h0 : (c * c - 1) • v = 0 := by rw [sub_smul, this, one_smul, sub_self]
      rcases smul_eq_zero.1 h0 with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h hv
    have h3 : (c * (b - a) - 1) • v = 0 := by
      have := hxs
      rw [hc, map_smul, hx] at this
      have e : (c * (b - a) - 1) • v = (b • c • v - v) - c • a • v := by module
      rw [e, ← this, sub_self]
    have h4 : c * (b - a) = 1 := by
      rcases smul_eq_zero.1 h3 with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h hv
    rcases mul_self_eq_one_iff.1 hc2 with h | h
    · left
      refine ⟨h, ?_⟩
      rw [h] at h4
      linear_combination h4
    · right
      refine ⟨h, ?_⟩
      rw [h] at h4
      linear_combination -h4
  · intro p _ i j
    rw [add_right_inj]
    exact CharP.intCast_eq_intCast K p
