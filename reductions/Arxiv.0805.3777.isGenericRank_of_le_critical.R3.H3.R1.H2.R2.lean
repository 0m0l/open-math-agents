import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1

/- Three constructions in the remaining critical tensor rank problem.
Width-two and width-three panels handle integer bands in any orientation.
At fixed normal height the second construction has a uniform width threshold.
The last construction grows even rectangular formats by simultaneous
specialization. The residual problem still needs unrestricted witnesses.
Source: Friedland, arXiv 0805.3777, Conjecture 5.1. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1_H2_R2

/-- Interpolate in integer bands on any one of the three axes. -/
def H1 : Prop :=
  ∀ a b c r : ℕ,
    let band (i j w : ℕ) := ∃ m : ℕ, 0 < m ∧ 2*m ≤ i ∧ 2*m+1 ≤ j ∧ 2 ≤ w ∧
      m*w ≤ r ∧ i*j-r ≤ m*(i+j-2)
    (band a b c ∨ band a c b ∨ band b c a) →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k=∑ t,(u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))

/-- Height two, the stable range at every larger fixed height, and
weighted marking patterns in all six orientations. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, 4 ≤ a → a ≤ b → b ≤ c → a*b*c ⌈/⌉ (a+b+c-2)=r →
    let h:=(a-1)*(b-1)+1-r
    let p (a b c : ℕ) := ∃ x H s u v w z t e : ℕ,
      let m:=1+(x+b-2)/H
      let R:=(x-1)*(b-1)+1-H
      2≤H ∧ 3≤x ∧ 3≤b ∧ 2*H≤x+b-2 ∧ ¬(H=2 ∧ ((x=3 ∧ b=5) ∨ (x=5 ∧ b=3))) ∧
      a=x+s ∧ r=R+s*(b-1) ∧ c≤r ∧ 2*u+1≤b ∧ u*m+v≤R ∧ v≤ m ∧ H*v≤u*s ∧
      2*w+1≤b ∧ w*m+z≤R ∧ z≤ m ∧ H*z≤w*s ∧ r=t*(u*m+v)+e*(w*m+z) ∧ r-c=u*t+w*e
    ((3≤h ∧ h*h+2≤b ∧ (h+2≤a ∨ h*a*(a+h-2)<a+b-2+h)) ∨ r+1=(a-1)*(b-1) ∨
      (p a b c ∨ p b a c) ∨ (p a c b ∨ p c a b) ∨ (p b c a ∨ p c b a)) →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k=∑ t,(u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))

/-- Positive even gaps up to a−2 for even a from four through ten. -/
def H3 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → (a ≤ 10 ∧ Even a ∧ b < c ∧ Even (c-b) ∧ c-b ≤ a-2) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k=∑ t,(u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))

/-- The remaining endpoints. -/
def H4 : Prop :=
  ∀ a b r : ℕ, 4≤a → a≤b → 0<r → r<(a-1)*(b-1) →
    let c:=min ((a-1)*(b-1)) (r*(a+b-2)/(a*b-r))
    b≤c → a*b*c ⌈/⌉ (a+b+c-2)=r →
    let pen (i j w : ℕ) := ∃ k m : ℕ, w=2*k ∧ k*m ≤ r ∧ 2≤ m ∧ m ≤ i ∧ m ≤ j ∧ m ≤ r ∧ 2*(i*j-r)≤ m*(i+j-2)
    let mix (i j w : ℕ) := ∃ k m l : ℕ, w=2*k+1 ∧ k*m+l ≤ r ∧ 2≤ m ∧ m ≤ i ∧ m ≤ j ∧ m ≤ r ∧
      2*(i*j-r)≤ m*(i+j-2) ∧ l ≤ i ∧ l ≤ j ∧ (i-l)*(j-l)+l ≤ r
    let tri (v w : ℕ) := a=4 ∧ ∃ k : ℕ, w=3*k ∧ 4*k ≤ r ∧ 3*(4*v-r)≤4*(v+2)
    ¬(pen a b c ∨ pen b c a ∨ pen a c b) →
    ¬(mix a b c ∨ mix b c a ∨ mix a c b) →
    ¬(tri b c ∨ tri c b) →
    let band (i j w : ℕ) := ∃ m : ℕ, 0 < m ∧ 2*m ≤ i ∧ 2*m+1 ≤ j ∧ 2 ≤ w ∧
      m*w ≤ r ∧ i*j-r ≤ m*(i+j-2)
    ¬(band a b c ∨ band a c b ∨ band b c a) →
    let h:=(a-1)*(b-1)+1-r
    let p (a b c : ℕ) := ∃ x H s u v w z t e : ℕ,
      let m:=1+(x+b-2)/H
      let R:=(x-1)*(b-1)+1-H
      2≤H ∧ 3≤x ∧ 3≤b ∧ 2*H≤x+b-2 ∧ ¬(H=2 ∧ ((x=3 ∧ b=5) ∨ (x=5 ∧ b=3))) ∧
      a=x+s ∧ r=R+s*(b-1) ∧ c≤r ∧ 2*u+1≤b ∧ u*m+v≤R ∧ v≤ m ∧ H*v≤u*s ∧
      2*w+1≤b ∧ w*m+z≤R ∧ z≤ m ∧ H*z≤w*s ∧ r=t*(u*m+v)+e*(w*m+z) ∧ r-c=u*t+w*e
    ¬((3≤h ∧ h*h+2≤b ∧ (h+2≤a ∨ h*a*(a+h-2)<a+b-2+h)) ∨ r+1=(a-1)*(b-1) ∨
      (p a b c ∨ p b a c) ∨ (p a c b ∨ p c a b) ∨ (p b c a ∨ p c b a)) →
    ¬(a ≤ 10 ∧ Even a ∧ b < c ∧ Even (c-b) ∧ c-b ≤ a-2) →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k=∑ t,(u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1.H2 := by
  intro bands tilts rectangles rest a b r ha ab rp top c bc count pen mix tri off miss none
  apply CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by omega) ab bc count.symm
  let band (i j w : ℕ) := ∃ m : ℕ, 0 < m ∧ 2*m ≤ i ∧ 2*m+1 ≤ j ∧ 2 ≤ w ∧
    m*w ≤ r ∧ i*j-r ≤ m*(i+j-2)
  by_cases ok : band a b c ∨ band a c b ∨ band b c a
  · exact bands a b c r ok
  let h:=(a-1)*(b-1)+1-r
  let p (a b c : ℕ) := ∃ x H s u v w z t e : ℕ,
    let m:=1+(x+b-2)/H
    let R:=(x-1)*(b-1)+1-H
    2≤H ∧ 3≤x ∧ 3≤b ∧ 2*H≤x+b-2 ∧ ¬(H=2 ∧ ((x=3 ∧ b=5) ∨ (x=5 ∧ b=3))) ∧
    a=x+s ∧ r=R+s*(b-1) ∧ c≤r ∧ 2*u+1≤b ∧ u*m+v≤R ∧ v≤ m ∧ H*v≤u*s ∧
    2*w+1≤b ∧ w*m+z≤R ∧ z≤ m ∧ H*z≤w*s ∧ r=t*(u*m+v)+e*(w*m+z) ∧ r-c=u*t+w*e
  by_cases easy : (3≤h ∧ h*h+2≤b ∧ (h+2≤a ∨ h*a*(a+h-2)<a+b-2+h)) ∨ r+1=(a-1)*(b-1) ∨
    (p a b c ∨ p b a c) ∨ (p a c b ∨ p c a b) ∨ (p b c a ∨ p c b a)
  · exact tilts a b c r ha ab bc count easy
  by_cases rectangle : a ≤ 10 ∧ Even a ∧ b < c ∧ Even (c-b) ∧ c-b ≤ a-2
  · rw [← count]
    exact rectangles a b c ha ab rectangle
  exact rest a b r ha ab rp top bc count off miss none ok easy rectangle

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1_H2_R2
