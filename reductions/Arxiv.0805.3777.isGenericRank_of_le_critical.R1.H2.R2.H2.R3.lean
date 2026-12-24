import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2

/- Friedland, Conjecture 5.1. At gap a−3, the two width parities
at first dimension 62 have deficit 28 on this interval. The odd
widths at first dimension 63 have deficit 29 on the second one. -/

/- The exceptional gap at first side 62 has one new start of each
parity. At side 63 one more odd start generates the third interval.
Each interval ends immediately before the next change of deficit. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R3

def H1 : Prop :=
  ∀ a b : ℕ, ((a=62 ∧ 556≤b ∧ b<1785) ∨ (a=63 ∧ 703≤b ∧ b<3751 ∧ b%2=1)) →
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

def H2 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    (c=b+(a-3) → ¬ ((a=62 ∧ 556≤b ∧ b<1785) ∨ (a=63 ∧ 703≤b ∧ b<3751 ∧ b%2=1))) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2.H2 := by
  intro rows rest a b c ha ab bc strict
  by_cases hit : c=b+(a-3) ∧ ((a=62 ∧ 556≤b ∧ b<1785) ∨ (a=63 ∧ 703≤b ∧ b<3751 ∧ b%2=1))
  · obtain ⟨rfl,large⟩ := hit
    exact CriticalReduction.bounded_of_witness (rows a b large)
  exact rest a b c ha ab bc strict (fun eq row => hit ⟨eq,row⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R3
