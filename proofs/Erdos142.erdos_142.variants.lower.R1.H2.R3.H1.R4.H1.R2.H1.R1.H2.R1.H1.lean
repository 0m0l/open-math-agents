import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R1_H2_R1.H1 := by
  intro N hN S hS hfree
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hS' : ∀ x ∈ S, x ≤ N := fun x hx => (Finset.mem_Icc.mp (hS hx)).2
  have key : ∀ m n : ℕ, m < p → n < p → (m : ZMod p) = n → m = n := fun m n hm hn h =>
    ((ZMod.natCast_eq_natCast_iff ..).1 h).eq_of_lt_of_lt hm hn
  have hnat : ∀ w x y z, w ∈ S → x ∈ S → y ∈ S → z ∈ S → w < x → w + y = x + x → x + z = y + y →
      False := by
    intro w x y z hw hx hy hz hlt r1 r2
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    obtain rfl : y = w + 2 * e := by omega
    obtain rfl : z = w + 3 * e := by omega
    have hf : Function.Injective (w + · * e) := (add_right_injective w).comp (mul_left_injective₀ (by omega))
    simpa using hfree ((Finset.range 4).image (w + · * e)) (by simp; intro i (hi : i < 4); interval_cases i <;> simpa)
      ⟨w, e, by simp [Finset.card_image_of_injective _ hf], by ext; simp⟩
  refine ⟨p, hp, hgt, by omega, Finset.card_image_of_injOn fun x hx y hy h =>
    key x y (by linarith [hS' x hx]) (by linarith [hS' y hy]) h, ?_⟩
  rintro ⟨a, d, hd, h⟩
  simp only [Finset.mem_image] at h
  have ⟨x0, h0, e0⟩ := h 0 (by omega)
  have ⟨x1, h1, e1⟩ := h 1 (by omega)
  have ⟨x2, h2, e2⟩ := h 2 (by omega)
  have ⟨x3, h3, e3⟩ := h 3 (by omega)
  have := hS' _ h0; have := hS' _ h1; have := hS' _ h2; have := hS' _ h3
  have r1 := key (x0 + x2) (x1 + x1) (by omega) (by omega) (by simp [e0, e1, e2]; ring)
  have r2 := key (x1 + x3) (x2 + x2) (by omega) (by omega) (by simp [e1, e2, e3]; ring)
  rcases lt_trichotomy x0 x1 with hlt | rfl | hlt
  exacts [hnat _ _ _ _ h0 h1 h2 h3 hlt r1 r2, hd (by simpa [e1] using e0),
    hnat _ _ _ _ h3 h2 h1 h0 (by omega) (by omega) (by omega)]
