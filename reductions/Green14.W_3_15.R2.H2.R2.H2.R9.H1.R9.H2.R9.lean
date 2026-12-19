import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9

-- Reduction Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H2.R9 of step Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H2
-- Credit: @wqty123

/-!
# Reduction Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H2.R9

Balanced finite-case decomposition of a W(3,15) cell-cube propagation subtree.
Each child is itself a compact cube proposition; leaves are small enough for lane-parallel kernel certificates.
Generated mechanically.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H2_R9

def H1 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=true→c 121=false→c 125=false→c 129=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H2 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=true→c 121=false→c 125=false→c 129=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H3 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=true→c 121=false→c 125=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H4 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=true→c 121=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9.H2 := by
  intro h1 h2 h3 h4 c l0 l1 l2 l3 l4 l5 l6 l7 l8 noRed noBlue
  cases hp121 : c 121
  · cases hp125 : c 125
    · cases hp129 : c 129
      · exact h1 c l0 l1 l2 l3 l4 l5 l6 l7 l8 hp121 hp125 hp129 noRed noBlue
      · exact h2 c l0 l1 l2 l3 l4 l5 l6 l7 l8 hp121 hp125 hp129 noRed noBlue
    · exact h3 c l0 l1 l2 l3 l4 l5 l6 l7 l8 hp121 hp125 noRed noBlue
  · exact h4 c l0 l1 l2 l3 l4 l5 l6 l7 l8 hp121 noRed noBlue

end OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H2_R9
