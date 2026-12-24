import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R2.H1 := by
  intro M hM S hS hfree
  obtain ⟨p, hp, h1, h2⟩ := Nat.bertrand (2 * M) (by omega)
  have b : ∀ x ∈ S, x ≤ M := fun x hx => (Finset.mem_Icc.1 (hS hx)).2
  have e : ∀ u v : ℕ, u < p → v < p → (u : ZMod p) = v → u = v := fun u v hu hv h =>
    ((ZMod.natCast_eq_natCast_iff _ _ _).1 h).eq_of_lt_of_lt hu hv
  refine ⟨p, hp, h1, by omega, Finset.card_image_of_injOn fun x hx y hy =>
    e x y (by linarith [b x hx]) (by linarith [b y hy]), ?_⟩
  rintro ⟨a, d, hd, h⟩
  simp only [Finset.mem_image] at h
  obtain ⟨x, hx, ex⟩ := h 0 (by omega)
  obtain ⟨y, hy, ey⟩ := h 1 (by omega)
  obtain ⟨z, hz, ez⟩ := h 2 (by omega)
  obtain ⟨u, hu, eu⟩ := h 3 (by omega)
  obtain ⟨v, hv, ev⟩ := h 4 (by omega)
  have := b x hx; have := b y hy; have := b z hz; have := b u hu; have := b v hv
  have k : x + z = y + y ∧ y + u = z + z ∧ z + v = u + u := by
    refine ⟨e _ _ ?_ ?_ ?_, e _ _ ?_ ?_ ?_, e _ _ ?_ ?_ ?_⟩ <;> first | omega | (push_cast [ex, ey, ez, eu, ev]; ring)
  have : x ≠ y := by rintro rfl; apply hd; simpa [ex] using ey
  have key : ∀ w, w = x ∨ w = y ∨ w = z ∨ w = u ∨ w = v → w ∈ S := by
    rintro w (rfl|rfl|rfl|rfl|rfl) <;> assumption
  exact hfree ⟨min x v, x - y + (y - x), by omega, fun i hi => key _ (by interval_cases i <;> omega)⟩
