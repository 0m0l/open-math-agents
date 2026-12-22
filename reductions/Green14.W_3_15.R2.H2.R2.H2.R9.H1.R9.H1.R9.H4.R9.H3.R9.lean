import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9

-- Reduction Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H1.R9.H4.R9.H3.R9 of step Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H1.R9.H4.R9.H3
-- Credit: @wqty123

/-!
# Reduction Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H1.R9.H4.R9.H3.R9

Balanced finite-case decomposition of a W(3,15) cell-cube propagation subtree.
Each child is itself a compact cube proposition; leaves are small enough for lane-parallel kernel certificates.
Generated mechanically.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9_H3_R9

def H1 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=false→c 129=true→c 87=false→c 103=true→c 81=false→c 90=false→c 84=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H2 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=false→c 129=true→c 87=false→c 103=true→c 81=false→c 90=false→c 84=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H3 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=false→c 129=true→c 87=false→c 103=true→c 81=false→c 90=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H4 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=false→c 129=true→c 87=false→c 103=true→c 81=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9.H3 := by
  intro h1 h2 h3 h4 c l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 noRed noBlue
  cases hp81 : c 81
  · cases hp90 : c 90
    · cases hp84 : c 84
      · exact h1 c l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 hp81 hp90 hp84 noRed noBlue
      · exact h2 c l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 hp81 hp90 hp84 noRed noBlue
    · exact h3 c l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 hp81 hp90 noRed noBlue
  · exact h4 c l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 hp81 noRed noBlue

end OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9_H3_R9
