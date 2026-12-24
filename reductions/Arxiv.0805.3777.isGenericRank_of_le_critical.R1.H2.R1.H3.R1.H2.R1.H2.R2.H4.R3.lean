import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2

/- Friedland, Conjecture 5.1. The even widths in the specified ranges
at first dimensions 64 and 66 have deficit 30. At first dimension 65
the odd widths in the displayed interval have deficit 29. Throughout
all three progressions the prescribed endpoint is a+b−3. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R3

/-- The three width progressions. -/
def H1 : Prop :=
  ∀ a b : ℕ, ((a=64 ∧ 924≤b ∧ b%2=0) ∨ (a=65 ∧ 519≤b ∧ b<1293 ∧ b%2=1) ∨ (a=66 ∧ 636≤b ∧ b<2032 ∧ b%2=0)) →
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The other endpoints under the original pencil exclusion. -/
def H2 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0<r → r+1<(a-1)*(b-1) →
    let A := a*b
    let d := a+b-2
    let N := r*d/(A-r)
    b+2 ≤ N → (r-1)*d/(A-(r-1))<N →
    let pencil (u v w : ℕ) := ∃ h m : ℕ, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    (N=b+(a-3) → ¬ ((a=64 ∧ 924≤b ∧ b%2=0) ∨ (a=65 ∧ 519≤b ∧ b<1293 ∧ b%2=1) ∨ (a=66 ∧ 636≤b ∧ b<2032 ∧ b%2=0))) →
    let D := 2*(a*b*N)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin N → Fin D,
      ∀ T : Fin a → Fin b → Fin N → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin N → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
          ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
          ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2.H4 := by
  intro rows rest a b r ha ab pos top A d N low prev pencil off
  by_cases hit : N=b+(a-3) ∧ ((a=64 ∧ 924≤b ∧ b%2=0) ∨ (a=65 ∧ 519≤b ∧ b<1293 ∧ b%2=1) ∨ (a=66 ∧ 636≤b ∧ b<2032 ∧ b%2=0))
  · have proper := (CriticalHigher.available_normals (by omega : 3≤a) ab top).1
    have price := (CriticalHigher.count_interval (by dsimp only [d]; omega : 0<d) pos proper).mpr
      ⟨prev,show N ≤ r*d/(A-r) from le_rfl⟩
    have count : r=a*b*N ⌈/⌉ (a+b+N-2) := by
      rw [show a+b+N-2=d+N by dsimp only [d]; omega]
      exact price.symm
    apply CriticalReduction.bounded_of_witness
    rw [hit.1] at count ⊢
    rw [count]
    exact rows a b hit.2
  exact rest a b r ha ab pos top low prev off (fun eq row => hit ⟨eq,row⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R3
