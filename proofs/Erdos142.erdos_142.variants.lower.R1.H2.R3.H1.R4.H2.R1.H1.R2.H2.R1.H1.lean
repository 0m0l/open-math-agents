import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R2_H2_R1
import Mathlib

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R2_H2_R1.H1 := by
  intro N hN S hS hfree
  have hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 5, a + i * d ∈ S := by
    rintro ⟨a, d, hd, h⟩
    exact absurd (hfree ↑((range 5).image (a + · * d)) (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx; exact h i (mem_range.1 hi))
      ⟨a, d, by simp [card_image_of_injective _ fun i j hij =>
        Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)], by ext; simp⟩) (by decide)
  have hN' (x) (hx : x ∈ S) := mem_Icc.1 (hS hx)
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have key (u v : ℕ) (hu : u < p) (hv : v < p) (h : (u : ZMod p) = v) : u = v :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).1 h).eq_of_lt_of_lt hu hv
  refine ⟨?_, p, hp, hgt, by omega, card_image_of_injOn fun x hx y hy h =>
    key x y (by have := hN' x hx; omega) (by have := hN' y hy; omega) h, ?_⟩
  · have := card_le_mul_card_image_of_maps_to (f := fun x => (x - 1) / 5) (t := range ((N + 4) / 5))
      (fun x hx => by have := hN' x hx; simp; omega) 4 fun j _ => by
        by_contra! h
        have e := eq_of_subset_of_card_le (show {x ∈ S | (x - 1) / 5 = j} ⊆ Icc (5 * j + 1) (5 * j + 5)
          from fun x hx => by simp at hx ⊢; have := hN' x hx.1; omega) (by simp; omega)
        exact hno ⟨5 * j + 1, 1, by omega, fun i hi => (mem_filter.1 (e.symm.subset (mem_Icc.2 (by omega)))).1⟩
    simp at this; omega
  · rintro ⟨a, d, hd, h⟩
    have g (i : ℕ) (hi : i < 5) := mem_image.1 (h i hi)
    obtain ⟨x, hx, e0⟩ := g 0 (by norm_num)
    obtain ⟨y, hy, e1⟩ := g 1 (by norm_num)
    obtain ⟨z, hz, e2⟩ := g 2 (by norm_num)
    obtain ⟨u, hu, e3⟩ := g 3 (by norm_num)
    obtain ⟨v, hv, e4⟩ := g 4 (by norm_num)
    have := hN' x hx; have := hN' y hy; have := hN' z hz; have := hN' u hu; have := hN' v hv
    have r1 := key (x + z) (y + y) (by omega) (by omega) (by push_cast; linear_combination e0 + e2 - 2 * e1)
    have r2 := key (y + u) (z + z) (by omega) (by omega) (by push_cast; linear_combination e1 + e3 - 2 * e2)
    have r3 := key (z + v) (u + u) (by omega) (by omega) (by push_cast; linear_combination e2 + e4 - 2 * e3)
    have fin (x y z u v : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hu : u ∈ S) (hv : v ∈ S) (h : x < y)
        (r1 : x + z = y + y) (r2 : y + u = z + z) (r3 : z + v = u + u) : False := by
      obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le h.le
      obtain rfl : z = x + 2 * δ := by omega
      obtain rfl : u = x + 3 * δ := by omega
      obtain rfl : v = x + 4 * δ := by omega
      exact hno ⟨x, δ, by omega, fun i hi => by interval_cases i <;> simpa⟩
    rcases lt_trichotomy x y with h | rfl | h
    · exact fin x y z u v hx hy hz hu hv h r1 r2 r3
    · exact hd (by linear_combination e0 - e1)
    · exact fin v u z y x hv hu hz hy hx (by omega) (by omega) (by omega) (by omega)
