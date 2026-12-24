import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1

/- Friedland, Conjecture 5.1. The odd shifted first side is a parameter.
At c=b+a−3 a unit-surplus start extends by two width positions until
the new surplus exceeds 2c. The original endpoint exclusions stay in
force. The two separately handled shifts 11 and 77 remain in the other step. -/

namespace GapGrid

/-- Isolate any specified family of endpoints from the remaining cases. -/
theorem split_at (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (rows : ∀ a b N r : ℕ, P a b N r →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin N → ℂ,
    ∀ T : Fin a → Fin b → Fin N → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin N → ℂ, ∀ i j k,
      T i j k=∑ t,(u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)))
    (rest : ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0<r → r+1<(a-1)*(b-1) →
    let A := a*b
    let d := a+b-2
    let N := r*d/(A-r)
    b+2 ≤ N → (r-1)*d/(A-(r-1))<N →
    let pencil (u v w : ℕ) := ∃ h m : ℕ, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬ P a b N r →
    let D := 2*(a*b*N)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin N → Fin D,
      ∀ T : Fin a → Fin b → Fin N → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin N → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
          ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
          ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  classical
  intro a b r ha ab pos top A d N low prev pencil off
  by_cases hit : P a b N r
  · exact CriticalReduction.bounded_of_witness (rows a b N r hit)
  exact rest a b r ha ab pos top low prev off hit

end GapGrid

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R3

/-- Cover the progression from each eligible start. -/
def H1 : Prop :=
  ∀ d x y j : ℕ, 7≤x → x%2=1 → 3*x≤d → 5≤d%x → x*y+5*d=4*d*d+2 →
    let a:=2*d+x
    let b:=2*d+y+2*j
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    1+x*j≤2*c →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- All other inputs to this endpoint problem. -/
def H2 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0<r → r+1<(a-1)*(b-1) →
    let A := a*b
    let d := a+b-2
    let N := r*d/(A-r)
    b+2 ≤ N → (r-1)*d/(A-(r-1))<N →
    let pencil (u v w : ℕ) := ∃ h m : ℕ, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬ (∃ d x y j : ℕ, 29≤d ∧ 7≤x ∧ x%2=1 ∧ 3*x≤d ∧ 5≤d%x ∧ x≠11 ∧ x≠77 ∧ x*y+5*d=4*d*d+2 ∧
      a=2*d+x ∧ b=2*d+y+2*j ∧ N=b+(a-3) ∧
      1+x*j≤2*N ∧ r=a*b*N ⌈/⌉ (a+b+N-2)) →
    let D := 2*(a*b*N)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin N → Fin D,
      ∀ T : Fin a → Fin b → Fin N → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin N → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
          ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
          ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro law rest
  refine GapGrid.split_at (fun a b N r => ∃ d x y j : ℕ, 29≤d ∧ 7≤x ∧ x%2=1 ∧ 3*x≤d ∧ 5≤d%x ∧ x≠11 ∧ x≠77 ∧ x*y+5*d=4*d*d+2 ∧
      a=2*d+x ∧ b=2*d+y+2*j ∧ N=b+(a-3) ∧
      1+x*j≤2*N ∧ r=a*b*N ⌈/⌉ (a+b+N-2)) ?_ rest
  rintro a b N r ⟨d,x,y,j,hd0,hx,odd,hd,rem,_,_,area,rfl,rfl,rfl,rfl'⟩
  obtain ⟨fit,rfl⟩ := rfl'
  exact law d x y j hx odd hd rem area fit

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R3
