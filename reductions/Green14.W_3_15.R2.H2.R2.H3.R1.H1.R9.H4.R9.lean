import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H1_R9

-- Reduction Green14.W_3_15.R2.H2.R2.H3.R1.H1.R9.H4.R9 of step Green14.W_3_15.R2.H2.R2.H3.R1.H1.R9.H4
-- Credit: @wqty123

/-!
# Reduction Green14.W_3_15.R2.H2.R2.H3.R1.H1.R9.H4.R9

Balanced finite-case decomposition of a W(3,15) cell-cube propagation subtree.
Each child is itself a compact cube proposition; leaves are small enough for lane-parallel kernel certificates.
Generated mechanically.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H1_R9_H4_R9

def H1 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=false→c 114=true→c 88=false→c 92=false→c 84=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H2 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=false→c 114=true→c 88=false→c 92=false→c 84=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H3 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=false→c 114=true→c 88=false→c 92=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H4 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=false→c 114=true→c 88=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H1_R9.H4 := by
  intro h1 h2 h3 h4 c l0 l1 l2 l3 l4 l5 l6 l7 l8 noRed noBlue
  cases hp88 : c 88
  · cases hp92 : c 92
    · cases hp84 : c 84
      · exact h1 c l0 l1 l2 l3 l4 l5 l6 l7 l8 hp88 hp92 hp84 noRed noBlue
      · exact h2 c l0 l1 l2 l3 l4 l5 l6 l7 l8 hp88 hp92 hp84 noRed noBlue
    · exact h3 c l0 l1 l2 l3 l4 l5 l6 l7 l8 hp88 hp92 noRed noBlue
  · exact h4 c l0 l1 l2 l3 l4 l5 l6 l7 l8 hp88 noRed noBlue

end OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H1_R9_H4_R9
