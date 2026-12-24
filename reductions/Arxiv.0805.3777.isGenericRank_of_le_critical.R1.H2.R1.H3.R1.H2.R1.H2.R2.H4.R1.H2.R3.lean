import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1

/- Friedland, Conjecture 5.1. At c=b+a−3 set a=2d+x and b=2d+y+2j.
For unit surplus with odd x and x≤d<3x the quotient of d by x selects
three or five panels. A remainder at most x/2 permits the full middle
dimension. For larger remainders halve it, taking into account the parity
of the reduced width. Five more progressions start on sides 67 and 68.
The last hypothesis retains the original pencil exclusions. -/

namespace GapShift29

/-- Isolate any specified family of endpoints from the remaining cases. -/
theorem split_at (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (rows : ∀ a b N r : ℕ, P a b N r →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin N → ℂ,
    ∀ T : Fin a → Fin b → Fin N → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin N → ℂ, ∀ i j k,
      T i j k=∑ t,(u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)))
    (rest : ∀ a b r : ℕ, 6 ≤ a → a ≤ b → 0 < r → r+1 < (a-1)*(b-1) →
    let d := a+b-2
    let N := r*d/(a*b-r)
    b+2 ≤ N → (r-1)*d/(a*b-(r-1)) < N →
    let pencil (u v w : ℕ) := ∃ h m, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
      s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(mixed a b N ∨ mixed b N a ∨ mixed a N b) →
    ¬ P a b N r →
    Arxiv.«0805.3777».IsGenericRank [a,b,N] r) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1.H2 := by
  classical
  intro a b r ha ab pos top d N low prev pencil mixed off miss
  by_cases hit : P a b N r
  · have proper := (CriticalHigher.available_normals (by omega : 3≤a) ab top).1
    have price := (CriticalHigher.count_interval (by dsimp only [d]; omega : 0<d) pos proper).mpr
      ⟨prev,show N ≤ r*d/(a*b-r) from le_rfl⟩
    have count : r=a*b*N ⌈/⌉ (a+b+N-2) := by
      rw [show a+b+N-2=d+N by dsimp only [d]; omega]
      exact price.symm
    exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness
      (by omega) ab (by omega) count (rows a b N r hit)
  exact rest a b r ha ab pos top low prev off miss hit

end GapShift29

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1_H2_R3

/-- Full middle width and the additional progressions through side 68. -/
def H1 : Prop :=
  ∀ d x y e j : ℕ, 30≤d → x≤y → x*y+5*d=4*d*d+2*e →
    ((e=1 ∧ x%2=1 ∧ x≠11 ∧ x≠23 ∧ x≠77 ∧
        ((5≤d-x ∧ 2*(d-x)≤x) ∨ (5≤d-2*x ∧ 2*(d-2*x)≤x))) ∨
      (d=30 ∧ x=7 ∧ y=494 ∧ e=4) ∨
      (d=31 ∧ x=5 ∧ y=739 ∧ e=3) ∨
      (d=30 ∧ x=8 ∧ y=432 ∧ e=3) ∨
      (d=30 ∧ x=8 ∧ y=433 ∧ e=7) ∨
      (d=32 ∧ x=4 ∧ y=985 ∧ e=2)) →
    let a:=2*d+x
    let b:=2*d+y+2*j
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    e+x*j≤2*c →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- Halved middle width with an even number of columns. -/
def H2 : Prop :=
  ∀ d x y e j : ℕ, 30≤d → x≤y → x*y+5*d=4*d*d+2*e →
    (e=1 ∧ x%2=1 ∧ x≠11 ∧ x≠23 ∧ x≠77 ∧
        ((5≤d-x ∧ d-x<x ∧ x<2*(d-x) ∧ (4*d+x+y-3-3*(2*d+x-2))%2=0) ∨
         (5≤d-2*x ∧ d-2*x<x ∧ x<2*(d-2*x) ∧ (4*d+x+y-3-5*(2*d+x-2))%2=0))) →
    let a:=2*d+x
    let b:=2*d+y+2*j
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    e+x*j≤2*c →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- Halved middle width with an odd number of columns. -/
def H3 : Prop :=
  ∀ d x y e j : ℕ, 30≤d → x≤y → x*y+5*d=4*d*d+2*e →
    (e=1 ∧ x%2=1 ∧ x≠11 ∧ x≠23 ∧ x≠77 ∧
        ((5≤d-x ∧ d-x<x ∧ x<2*(d-x) ∧ (4*d+x+y-3-3*(2*d+x-2))%2=1) ∨
         (5≤d-2*x ∧ d-2*x<x ∧ x<2*(d-2*x) ∧ (4*d+x+y-3-5*(2*d+x-2))%2=1))) →
    let a:=2*d+x
    let b:=2*d+y+2*j
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    e+x*j≤2*c →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The remaining endpoint problem. -/
def H4 : Prop :=
  ∀ a b r : ℕ, 6 ≤ a → a ≤ b → 0 < r → r+1 < (a-1)*(b-1) →
    let d := a+b-2
    let N := r*d/(a*b-r)
    b+2 ≤ N → (r-1)*d/(a*b-(r-1)) < N →
    let pencil (u v w : ℕ) := ∃ h m, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
      s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(mixed a b N ∨ mixed b N a ∨ mixed a N b) →
    ¬ (∃ d x y e j : ℕ, 30≤d ∧ x≤y ∧ x*y+5*d=4*d*d+2*e ∧
    (((e=1 ∧ x%2=1 ∧ x≠11 ∧ x≠23 ∧ x≠77 ∧
        ((5≤d-x ∧ 2*(d-x)≤x) ∨ (5≤d-2*x ∧ 2*(d-2*x)≤x))) ∨
      (d=30 ∧ x=7 ∧ y=494 ∧ e=4) ∨
      (d=31 ∧ x=5 ∧ y=739 ∧ e=3) ∨
      (d=30 ∧ x=8 ∧ y=432 ∧ e=3) ∨
      (d=30 ∧ x=8 ∧ y=433 ∧ e=7) ∨
      (d=32 ∧ x=4 ∧ y=985 ∧ e=2)) ∨
     (e=1 ∧ x%2=1 ∧ x≠11 ∧ x≠23 ∧ x≠77 ∧
        ((5≤d-x ∧ d-x<x ∧ x<2*(d-x) ∧ (4*d+x+y-3-3*(2*d+x-2))%2=0) ∨
         (5≤d-2*x ∧ d-2*x<x ∧ x<2*(d-2*x) ∧ (4*d+x+y-3-5*(2*d+x-2))%2=0))) ∨
     (e=1 ∧ x%2=1 ∧ x≠11 ∧ x≠23 ∧ x≠77 ∧
        ((5≤d-x ∧ d-x<x ∧ x<2*(d-x) ∧ (4*d+x+y-3-3*(2*d+x-2))%2=1) ∨
         (5≤d-2*x ∧ d-2*x<x ∧ x<2*(d-2*x) ∧ (4*d+x+y-3-5*(2*d+x-2))%2=1)))) ∧
    a=2*d+x ∧ b=2*d+y+2*j ∧ N=b+(a-3) ∧
    e+x*j≤2*N ∧ r=a*b*N ⌈/⌉ (a+b+N-2)) →
    Arxiv.«0805.3777».IsGenericRank [a,b,N] r

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1.H2 := by
  intro wide even odd rest
  refine GapShift29.split_at (fun a b N r => ∃ d x y e j : ℕ, 30≤d ∧ x≤y ∧ x*y+5*d=4*d*d+2*e ∧
    (((e=1 ∧ x%2=1 ∧ x≠11 ∧ x≠23 ∧ x≠77 ∧
        ((5≤d-x ∧ 2*(d-x)≤x) ∨ (5≤d-2*x ∧ 2*(d-2*x)≤x))) ∨
      (d=30 ∧ x=7 ∧ y=494 ∧ e=4) ∨
      (d=31 ∧ x=5 ∧ y=739 ∧ e=3) ∨
      (d=30 ∧ x=8 ∧ y=432 ∧ e=3) ∨
      (d=30 ∧ x=8 ∧ y=433 ∧ e=7) ∨
      (d=32 ∧ x=4 ∧ y=985 ∧ e=2)) ∨
     (e=1 ∧ x%2=1 ∧ x≠11 ∧ x≠23 ∧ x≠77 ∧
        ((5≤d-x ∧ d-x<x ∧ x<2*(d-x) ∧ (4*d+x+y-3-3*(2*d+x-2))%2=0) ∨
         (5≤d-2*x ∧ d-2*x<x ∧ x<2*(d-2*x) ∧ (4*d+x+y-3-5*(2*d+x-2))%2=0))) ∨
     (e=1 ∧ x%2=1 ∧ x≠11 ∧ x≠23 ∧ x≠77 ∧
        ((5≤d-x ∧ d-x<x ∧ x<2*(d-x) ∧ (4*d+x+y-3-3*(2*d+x-2))%2=1) ∨
         (5≤d-2*x ∧ d-2*x<x ∧ x<2*(d-2*x) ∧ (4*d+x+y-3-5*(2*d+x-2))%2=1)))) ∧
    a=2*d+x ∧ b=2*d+y+2*j ∧ N=b+(a-3) ∧
    e+x*j≤2*N ∧ r=a*b*N ⌈/⌉ (a+b+N-2)) ?_ rest
  rintro a b N r ⟨d,x,y,e,j,hd,order,area,kind,rfl,rfl,rfl,fit,rfl⟩
  rcases kind with first|second|third
  · exact wide d x y e j hd order area first fit
  · exact even d x y e j hd order area second fit
  exact odd d x y e j hd order area third fit

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1_H2_R3
