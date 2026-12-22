import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2

/- Friedland, Conjecture 5.1. At gap a−3 the sixteenth shifted row
starts with surplus one. Adding two to the width adds sixteen to
the surplus and four to the rank denominator. The width bound
below is exactly the condition that the deficit remains d. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R3

/-- The sixteenth shifted row through the last width of its parity. -/
def H1 : Prop :=
  ∀ d y t : ℕ, 42≤d → 16*y+5*d=4*d*d+2 → 1+12*t≤2*(4*d+y+13) →
    let a:=2*d+16
    let b:=2*d+y+2*t
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- All other strict rectangles, retaining the original exceptions. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b < c → c < (a - 1) * (b - 1) →
    (a, c) ≠ (4, b + 1) →
    (∀ k : ℕ, (a, b, c) ≠ (4, 2 * k, 2 * k + 2)) →
    (∀ k : ℕ, (a, b, c) ≠ (3, 2 * k, 2 * k + 1)) →
    (c=b+(a-3) → ∀ d y t : ℕ, 42≤d → 16*y+5*d=4*d*d+2 → 1+12*t≤2*(4*d+y+13) →
      a=2*d+16 → b≠2*d+y+2*t) →
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2.H2 := by
  intro rows rest a b c ha ab bc strict four fourEven threeEven
  by_cases hit : ∃ d y t : ℕ, 42≤d ∧ 16*y+5*d=4*d*d+2 ∧ 1+12*t≤2*(4*d+y+13) ∧
      a=2*d+16 ∧ b=2*d+y+2*t ∧ c=b+(a-3)
  · obtain ⟨d,y,t,hd,area,fit,rfl,rfl,rfl⟩ := hit
    intro r D
    exact CriticalReduction.bounded_of_witness (rows d y t hd area fit)
  apply rest a b c ha ab bc strict four fourEven threeEven
  intro eq d y t hd area fit first second
  exact hit ⟨d,y,t,hd,area,fit,first,second,eq⟩

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R3
