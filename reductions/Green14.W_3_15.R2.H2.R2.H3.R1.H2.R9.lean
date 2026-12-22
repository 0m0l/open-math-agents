import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1

-- Reduction Green14.W_3_15.R2.H2.R2.H3.R1.H2.R9 of step Green14.W_3_15.R2.H2.R2.H3.R1.H2
-- Credit: @wqty123

/-!
# Reduction Green14.W_3_15.R2.H2.R2.H3.R1.H2.R9

Groups the finite W(3,15) cell-cube search tree into four conjunctions of primitive cubes.
The static case split follows the verified unit-propagation search tree; each primitive cube
is small enough for a lane-parallel kernel certificate. Generated mechanically.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9

def H1 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=false→c 126=true→c 109=false→c 115=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=true→c 133=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=true→c 98=false→c 86=false→c 78=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=true→c 133=false→c 141=false→c 127=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=true→c 133=false→c 141=false→c 127=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H2 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=false→c 126=false→c 116=false→c 110=true→c 123=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=false→c 126=true→c 109=false→c 115=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=true→c 133=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=true→c 98=false→c 86=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H3 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=false→c 126=false→c 116=false→c 110=true→c 123=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=false→c 126=false→c 116=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=true→c 98=false→c 86=false→c 78=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=true→c 133=false→c 141=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=true→c 133=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H4 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=false→c 126=false→c 116=false→c 110=false→c 112=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=false→c 126=false→c 116=false→c 110=false→c 112=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=false→c 126=true→c 109=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=true→c 98=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4 c l0 l1 l2 l3 l4 l5 l6 l7 noRed noBlue
  cases hp122 : c 122
  · cases hp124 : c 124
    · cases hp114 : c 114
      · cases hp126 : c 126
        · cases hp116 : c 116
          · cases hp110 : c 110
            · cases hp112 : c 112
              · exact h4.1 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp124 hp114 hp126 hp116 hp110 hp112 noRed noBlue
              · exact h4.2.1 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp124 hp114 hp126 hp116 hp110 hp112 noRed noBlue
            · cases hp123 : c 123
              · exact h2.1 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp124 hp114 hp126 hp116 hp110 hp123 noRed noBlue
              · exact h3.1 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp124 hp114 hp126 hp116 hp110 hp123 noRed noBlue
          · exact h3.2.1 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp124 hp114 hp126 hp116 noRed noBlue
        · cases hp109 : c 109
          · cases hp115 : c 115
            · exact h2.2.1 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp124 hp114 hp126 hp109 hp115 noRed noBlue
            · exact h1.1 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp124 hp114 hp126 hp109 hp115 noRed noBlue
          · exact h4.2.2.1 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp124 hp114 hp126 hp109 noRed noBlue
      · cases hp133 : c 133
        · exact h2.2.2.1 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp124 hp114 hp133 noRed noBlue
        · exact h1.2.1 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp124 hp114 hp133 noRed noBlue
    · cases hp98 : c 98
      · cases hp86 : c 86
        · cases hp78 : c 78
          · exact h1.2.2.1 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp124 hp98 hp86 hp78 noRed noBlue
          · exact h3.2.2.1 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp124 hp98 hp86 hp78 noRed noBlue
        · exact h2.2.2.2 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp124 hp98 hp86 noRed noBlue
      · exact h4.2.2.2 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp124 hp98 noRed noBlue
  · cases hp133 : c 133
    · cases hp141 : c 141
      · cases hp127 : c 127
        · exact h1.2.2.2.1 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp133 hp141 hp127 noRed noBlue
        · exact h1.2.2.2.2 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp133 hp141 hp127 noRed noBlue
      · exact h3.2.2.2.1 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp133 hp141 noRed noBlue
    · exact h3.2.2.2.2 c l0 l1 l2 l3 l4 l5 l6 l7 hp122 hp133 noRed noBlue

end OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9
