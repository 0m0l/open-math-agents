import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3

/- Friedland, Conjecture 5.1. At gap a−3, the row a=2d+2 reaches its
last deficit d at 2b=d(4d−1). The first width is integral and the next
has only one equation to spare. For d congruent to two modulo four,
a four-row construction proves the latter uniformly. Propagating both
parities gives every width from that threshold onwards. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R3

/-- Unbounded rows with a uniform four-row interpolation proof. -/
def H1 : Prop :=
  ∀ d b : ℕ, 10≤d → d%4=2 → d*(4*d-1)≤2*b →
    let a:=2*d+2
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- All other inputs to the strict-interior grid problem. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b ≤ c → c < (a-1)*(b-1) →
    (b = c → 6 ≤ a) →
    (c=b+(a-3) → ∀ d : ℕ, 10≤d → d%4=2 → a=2*d+2 → 2*b<d*(4*d-1)) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3.H2 := by
  intro rows rest a b c ha ab bc strict square
  by_cases hit : ∃ d : ℕ, 10≤d ∧ d%4=2 ∧ a=2*d+2 ∧ c=b+(a-3) ∧ d*(4*d-1)≤2*b
  · obtain ⟨d,hd,even,rfl,rfl,wide⟩ := hit
    intro r D
    exact CriticalReduction.bounded_of_witness (rows d b hd even wide)
  apply rest a b c ha ab bc strict square
  intro eq d hd even first
  by_contra! width
  exact hit ⟨d,hd,even,first,eq,width⟩

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R3
