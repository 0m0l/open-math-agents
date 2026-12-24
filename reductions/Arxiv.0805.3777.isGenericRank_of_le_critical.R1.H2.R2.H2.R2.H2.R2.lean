import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2

/- Friedland, Conjecture 5.1. The exceptional gap c=b+a−3 has
two remaining intervals at deficit 26 and one at deficit 27 on
the indicated rows. The upper endpoints stop just before the
next change of deficit. The lower endpoints require two ordinary
tangent trees and one coupled interpolation tree. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R2

/-- Three constant-deficit progressions on rows 58 and 59. -/
def H1 : Prop :=
  ∀ a b : ℕ, ((a=58 ∧ 482≤b ∧ b<1554 ∧ b%2=0) ∨ (a=59 ∧ 420≤b ∧ b<1056 ∧ b%2=0) ∨ (a=59 ∧ 611≤b ∧ b<3277 ∧ b%2=1)) →
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The other inputs with the original exclusions. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b < c → c < (a - 1) * (b - 1) →
    (a, c) ≠ (4, b + 1) →
    (∀ k : ℕ, (a, b, c) ≠ (4, 2 * k, 2 * k + 2)) →
    (∀ k : ℕ, (a, b, c) ≠ (3, 2 * k, 2 * k + 1)) →
    (c=b+(a-3) → ¬ ((a=58 ∧ 482≤b ∧ b<1554 ∧ b%2=0) ∨ (a=59 ∧ 420≤b ∧ b<1056 ∧ b%2=0) ∨ (a=59 ∧ 611≤b ∧ b<3277 ∧ b%2=1))) →
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2.H2 := by
  intro rows rest a b c ha ab bc bound p q u
  by_cases hit : c=b+(a-3) ∧ ((a=58 ∧ 482≤b ∧ b<1554 ∧ b%2=0) ∨ (a=59 ∧ 420≤b ∧ b<1056 ∧ b%2=0) ∨ (a=59 ∧ 611≤b ∧ b<3277 ∧ b%2=1))
  · obtain ⟨rfl,side⟩ := hit
    intro r D
    exact CriticalReduction.bounded_of_witness (rows a b side)
  exact rest a b c ha ab bc bound p q u (fun eq side => hit ⟨eq,side⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R2
