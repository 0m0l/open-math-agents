import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1

/- Friedland, Conjecture 5.1. At c=b+a−3 the three width progressions
below follow from the starts (56,697), (57,391) and (57,568).
When a=57 the critical rank changes deficit at widths 981 and 3052.
Both transitions start with an integral panel. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R2

/-- The odd-width tail at 56 and both width parities at 57. -/
def H1 : Prop :=
  ∀ a b : ℕ, ((a=56 ∧ 697≤b ∧ b%2=1) ∨ (a=57 ∧ ((391≤b ∧ b%2=1) ∨ 568≤b))) →
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The remaining strict inputs with the original exceptions. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a - 1) * (b - 1) →
    (a, c) ≠ (4, b + 1) →
    (a, c) ≠ (5, b + 1) →
    (∀ k : ℕ, (a, b, c) ≠ (4, 2 * k, 2 * k + 2)) →
    (∀ k : ℕ, (a, b, c) ≠ (6, 2 * k, 2 * k + 4)) →
    (c=b+(a-3) → ¬ ((a=56 ∧ 697≤b ∧ b%2=1) ∨ (a=57 ∧ ((391≤b ∧ b%2=1) ∨ 568≤b)))) →
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro rows rest a b c ha ab bc bound p q u v
  by_cases hit : c=b+(a-3) ∧ ((a=56 ∧ 697≤b ∧ b%2=1) ∨ (a=57 ∧ ((391≤b ∧ b%2=1) ∨ 568≤b)))
  · obtain ⟨rfl,side⟩ := hit
    intro r D
    exact CriticalReduction.bounded_of_witness (rows a b side)
  exact rest a b c ha ab bc bound p q u v (fun eq side => hit ⟨eq,side⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R2
