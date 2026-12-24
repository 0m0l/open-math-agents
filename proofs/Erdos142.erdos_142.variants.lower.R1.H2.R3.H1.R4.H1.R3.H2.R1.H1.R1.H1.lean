import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H1_R1.H1 := by
  intro N hN A hA hfree
  refine ⟨by simpa [← pow_add, Finset.add_def, Finset.addEnergy_eq_card_filter] using
    Finset.le_card_add_mul_addEnergy A A, ?_⟩
  have L : ∀ y : ℕ → ℕ, (∀ i < 4, y i ∈ A) → y 0 < y 1 → y 0 + y 2 = y 1 + y 1 →
      y 3 + y 1 = y 2 + y 2 → False := fun y hy h h1 h2 => by
    simpa using hfree ((Finset.range 4).image fun i => y 0 + i * (y 1 - y 0)) (by
      simp [Set.subset_def]
      intro i hi
      convert hy i hi using 2
      interval_cases i <;> omega)
      ⟨y 0, y 1 - y 0, by simp [Finset.card_image_of_injective _ fun i j e =>
        Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt h) (Nat.add_left_cancel e)], by ext; simp⟩
  obtain ⟨p, hp, h1, h2⟩ := Nat.bertrand (2 * N) (by omega)
  simp [Finset.subset_iff] at hA
  have I : ∀ u v : ℕ, u < p → v < p → (u : ZMod p) = v → u = v := fun u v hu hv e =>
    ((ZMod.natCast_eq_natCast_iff ..).1 e).eq_of_lt_of_lt hu hv
  refine ⟨p, hp, h1, by omega, Finset.card_image_of_injOn fun x hx y hy =>
    I x y (by linarith [hA hx]) (by linarith [hA hy]), ?_⟩
  rintro ⟨a, d, hd, h⟩
  simp at h
  choose! x hx e using h
  have := hA (hx 0 (by simp))
  have := hA (hx 1 (by simp))
  have := hA (hx 2 (by simp))
  have := hA (hx 3 (by simp))
  have r1 := I (x 0 + x 2) (x 1 + x 1) (by omega) (by omega) (by push_cast [e]; ring)
  have r2 := I (x 3 + x 1) (x 2 + x 2) (by omega) (by omega) (by push_cast [e]; ring)
  exact (lt_or_gt_of_ne (show x 0 ≠ x 1 from fun r => hd (by simpa [← r, e] using e 1))).elim
    (L x hx · r1 r2) fun r => L (fun i => x (3 - i)) (fun i hi => hx _ (by omega)) (by simp; omega) r2 r1
