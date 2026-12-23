import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2

/- Friedland, Conjecture 5.1. At c=b+a−3 and a=2d+3 the widths
with deficit d have parity d and satisfy 3b≥d(4d+1). A nonintegral
starting width occurs only at d congruent to one modulo three.
The split of its long side into two near-equal parts reduces it to
repeated panels and a Vandermonde interpolation problem. Growth
supplies every subsequent width of the same parity. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2_H2_R2

/-- The third shifted row at every deficit from 26 onwards. -/
def H1 : Prop :=
  ∀ d b : ℕ, 26≤d → b%2=d%2 → d*(4*d+1)≤3*b →
    let a:=2*d+3
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The other strict-interior inputs with the original exceptions. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b ≤ c → c < (a - 1) * (b - 1) →
    (b = c → 6 ≤ a) →
    ¬(a = 5 ∧ c = b + 1) →
    (∀ k : ℕ, 2 ≤ k → (a, b, c) ≠ (3, 2 * k, 2 * k + 1)) →
    (∀ k : ℕ, 2 ≤ k → (a, b, c) ≠ (3, 2 * k + 1, 2 * k + 3)) →
    (c=b+(a-3) → ∀ d : ℕ, 26≤d → a=2*d+3 → b%2=d%2 → 3*b<d*(4*d+1)) →
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2.H2 := by
  intro rows rest a b c ha ab bc strict sq five u v
  by_cases hit : ∃ d : ℕ, 26≤d ∧ a=2*d+3 ∧ c=b+(a-3) ∧ b%2=d%2 ∧ d*(4*d+1)≤3*b
  · obtain ⟨d,hd,rfl,rfl,par,wide⟩ := hit
    intro r D
    exact CriticalReduction.bounded_of_witness (rows d b hd par wide)
  apply rest a b c ha ab bc strict sq five u v
  intro eq d hd first par
  by_contra! wide
  exact hit ⟨d,hd,first,eq,par,wide⟩

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2_H2_R2
