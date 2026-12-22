import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

/-! The divisors of `d * p` come from the divisors of `d`, with or without one extra `p`. -/

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R1.H1 := by
  classical
  intro d p hp
  simp only [ArithmeticFunction.sigma_zero_apply]
  by_cases hd : d = 0
  · simp [hd]
  have sub : (d*p).divisors ⊆ d.divisors ∪ d.divisors.image (fun k => p*k) := by
    intro x hx
    obtain ⟨hxd, _⟩ := Nat.mem_divisors.mp hx
    by_cases hpx : p ∣ x
    · obtain ⟨k, hk⟩ := hpx
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨k, Nat.mem_divisors.mpr ⟨?_, hd⟩, hk.symm⟩
      apply (Nat.mul_dvd_mul_iff_left hp.pos).mp
      simpa [hk, mul_comm] using hxd
    · apply Finset.mem_union_left
      exact Nat.mem_divisors.mpr ⟨(hp.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_right hxd, hd⟩
  calc
    (d*p).divisors.card ≤ (d.divisors ∪ d.divisors.image (fun k => p*k)).card := Finset.card_le_card sub
    _ ≤ d.divisors.card + (d.divisors.image (fun k => p*k)).card := Finset.card_union_le _ _
    _ ≤ d.divisors.card * 2 := by have := Finset.card_image_le (s := d.divisors) (f := fun k => p*k); omega

