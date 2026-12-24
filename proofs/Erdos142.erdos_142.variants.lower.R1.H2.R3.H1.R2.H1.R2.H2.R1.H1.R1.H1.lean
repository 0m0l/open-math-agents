import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R1.H1 := by
  intro N hN A hA hfree
  obtain ⟨p, hp, h2, h4⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have B : ∀ x ∈ A, 2 * x < p := fun x hx => by linarith [Finset.mem_range.1 (hA hx)]
  have C : ∀ x y, x < p → y < p → (x : ZMod p) = y → x = y := fun x y hx hy e =>
    ((ZMod.natCast_eq_natCast_iff _ _ _).1 e).eq_of_lt_of_lt hx hy
  refine ⟨p, hp, h2, by omega, Finset.card_image_of_injOn fun x hx y hy =>
    C x y (by linarith [B x hx]) (by linarith [B y hy]), ?_⟩
  rintro ⟨a, d, hd, h⟩
  choose! x hx e using fun i (hi : i < 5) => Finset.mem_image.1 (h i hi)
  have E : ∀ i < 3, x i + x (i + 2) = 2 * x (i + 1) := fun i hi => by
    have := B _ (hx i (by omega)); have := B _ (hx (i + 1) (by omega))
    have := B _ (hx (i + 2) (by omega))
    refine C _ _ (by omega) (by omega) ?_
    push_cast [e i (by omega), e (i + 1) (by omega), e (i + 2) (by omega)]
    ring
  have E0 := E 0; have E1 := E 1; have E2 := E 2; simp at E0 E1 E2
  obtain h' | h' | h' := lt_trichotomy (x 0) (x 1)
  · exact hfree ⟨x 0, x 1 - x 0, by omega, fun i hi => by
      convert hx i hi using 1; interval_cases i <;> omega⟩
  · have := e 0 (by norm_num); have := e 1 (by norm_num); simp_all
  · exact hfree ⟨x 4, x 0 - x 1, by omega, fun i hi => by
      convert hx (4 - i) (by omega) using 1; interval_cases i <;> simp <;> omega⟩
