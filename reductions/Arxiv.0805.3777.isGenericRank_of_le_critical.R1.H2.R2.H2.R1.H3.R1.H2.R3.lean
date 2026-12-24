import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1

/- At c=b+a−3 two parity classes on short side 61 give intervals,
and one class on short side 60 is unbounded. The three starts
propagate until the first change in deficit. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R3

def H1 : Prop :=
  ∀ a b : ℕ, ((a=60 ∧ 806≤b ∧ b%2=0) ∨ (a=61 ∧ ((453≤b ∧ b<1131 ∧ b%2=1) ∨ (656≤b ∧ b<3510 ∧ b%2=0)))) →
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

def H2 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a - 1) * (b - 1) →
    (a, c) ≠ (4, b + 1) →
    (a, c) ≠ (5, b + 1) →
    (∀ k : ℕ, (a, b, c) ≠ (4, 2 * k, 2 * k + 2)) →
    (∀ k : ℕ, (a, b, c) ≠ (6, 2 * k, 2 * k + 4)) →
    (c=b+(a-3) → ¬ ((a=60 ∧ 806≤b ∧ b%2=0) ∨ (a=61 ∧ ((453≤b ∧ b<1131 ∧ b%2=1) ∨ (656≤b ∧ b<3510 ∧ b%2=0))))) →
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro rows rest a b c ha ab bc strict four five fourPair sixPair
  by_cases hit : c=b+(a-3) ∧ ((a=60 ∧ 806≤b ∧ b%2=0) ∨ (a=61 ∧ ((453≤b ∧ b<1131 ∧ b%2=1) ∨ (656≤b ∧ b<3510 ∧ b%2=0))))
  · obtain ⟨rfl,large⟩ := hit
    exact CriticalReduction.bounded_of_witness (rows a b large)
  exact rest a b c ha ab bc strict four five fourPair sixPair (fun eq row => hit ⟨eq,row⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R3
