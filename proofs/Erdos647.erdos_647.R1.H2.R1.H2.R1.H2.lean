import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

/-! Pair every divisor above the square root with its complementary divisor. -/

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R1.H2 := by
  classical
  intro m t hm
  simp only [ArithmeticFunction.sigma_zero_apply]
  by_cases hz : m = 0
  · simp [hz]
  have sub : m.divisors ⊆ Finset.Icc 1 t ∪ (Finset.Icc 1 t).image (fun k => m / k) := by
    intro d hd
    obtain ⟨hdm, _⟩ := Nat.mem_divisors.mp hd
    by_cases hdt : d ≤ t
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hz), hdt⟩)
    · have he : m / d ≤ t := by
        have eq := Nat.div_mul_cancel hdm
        by_contra! h
        have lower := Nat.mul_le_mul (show t+1 ≤ m/d by omega) (show t+1 ≤ d by omega)
        nlinarith
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨m / d, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdm)
          (Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hz)), he⟩, Nat.div_div_self hdm hz⟩
  calc
    m.divisors.card ≤ (Finset.Icc 1 t ∪ (Finset.Icc 1 t).image (fun k => m / k)).card := Finset.card_le_card sub
    _ ≤ (Finset.Icc 1 t).card + ((Finset.Icc 1 t).image (fun k => m / k)).card := Finset.card_union_le _ _
    _ ≤ 2*t := by
      have h := Finset.card_image_le (s := Finset.Icc 1 t) (f := fun k => m / k)
      simp at *
      omega

