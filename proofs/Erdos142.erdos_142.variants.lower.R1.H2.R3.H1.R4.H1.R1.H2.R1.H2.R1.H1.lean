import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1_H2_R1
import Mathlib

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1_H2_R1.H1 := by
  intro N hN A hA hfree
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  simp [subset_iff] at hA
  have inj : ∀ u v, u < p → v < p → (u : ZMod p) = v → u = v := fun u v hu hv e =>
    ((ZMod.natCast_eq_natCast_iff _ _ _).1 e).eq_of_lt_of_lt hu hv
  refine ⟨(addEnergy_eq_card_filter A A ▸ le_card_add_mul_addEnergy A A).trans_eq' (by ring),
    p, hp, h1, by omega, card_image_of_injOn fun u hu v hv => inj u v (by linarith [(hA hu).2]) (by linarith [(hA hv).2]), ?_⟩
  rintro ⟨a, d, hd, h⟩
  simp at h
  have ⟨x, hx, ex⟩ := h 0 (by simp)
  have ⟨y, hy, ey⟩ := h 1 (by simp)
  have ⟨z, hz, ez⟩ := h 2 (by simp)
  have ⟨w, hw, ew⟩ := h 3 (by simp)
  have := hA hx; have := hA hy; have := hA hz; have := hA hw
  have key : ∀ u v s t, u ∈ A → v ∈ A → s ∈ A → t ∈ A → u < v → s + u = 2 * v → v + t = 2 * s → False := by
    intro u v s t hu hv hs ht c e1 e2
    obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le c.le
    obtain rfl : s = u + 2 * δ := by omega
    obtain rfl : t = u + 3 * δ := by omega
    simpa using hfree ((range 4).image (u + · * δ)) (by simp [Set.subset_def]; intro i hi; interval_cases i <;> simpa)
      ⟨u, δ, by simp [card_image_of_injective (f := (u + · * δ)) _ fun i j e => by simp_all; omega], by ext; simp⟩
  have e1 := inj (z + x) (2 * y) (by omega) (by omega) (by simp [ex, ey, ez]; ring)
  have e2 := inj (y + w) (2 * z) (by omega) (by omega) (by simp [ey, ez, ew]; ring)
  rcases lt_trichotomy x y with c | rfl | c
  exacts [key x y z w hx hy hz hw c e1 e2, hd (by simpa [ex] using ey), key w z y x hw hz hy hx (by omega) e2 e1]
