import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1

-- Reduction Green14.W_3_15.R2.H2.R2.H3.R1.H3.R9 of step Green14.W_3_15.R2.H2.R2.H3.R1.H3
-- Credit: @wqty123

/-!
# Reduction Green14.W_3_15.R2.H2.R2.H3.R1.H3.R9

Groups the finite W(3,15) cell-cube search tree into four conjunctions of primitive cubes.
The static case split follows the verified unit-propagation search tree; each primitive cube
is small enough for a lane-parallel kernel certificate. Generated mechanically.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9

def H1 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=false→c 97=false→c 91=false→c 103=false→c 115=false→c 127=false→c 133=false→c 79=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=false→c 97=false→c 91=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=true→c 126=false→c 116=false→c 136=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=true→c 94=false→c 99=false→c 84=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=true→c 94=false→c 99=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H2 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=false→c 97=false→c 91=false→c 103=false→c 115=false→c 127=false→c 133=false→c 79=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=false→c 97=false→c 91=false→c 103=false→c 115=false→c 127=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=false→c 97=false→c 91=false→c 103=false→c 115=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=true→c 126=false→c 116=false→c 136=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=true→c 126=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H3 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=false→c 97=false→c 91=false→c 103=false→c 115=false→c 127=false→c 133=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=false→c 97=true→c 123=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=true→c 94=false→c 99=false→c 84=false→c 74=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=true→c 94=false→c 99=false→c 84=false→c 74=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=true→c 94=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H4 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=false→c 97=false→c 91=false→c 103=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=false→c 97=true→c 123=false→c 122=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=false→c 97=true→c 123=false→c 122=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=true→c 126=false→c 116=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1.H3 := by
  intro h1 h2 h3 h4 c l0 l1 l2 l3 l4 l5 l6 noRed noBlue
  cases hp121 : c 121
  · cases hp85 : c 85
    · cases hp97 : c 97
      · cases hp91 : c 91
        · cases hp103 : c 103
          · cases hp115 : c 115
            · cases hp127 : c 127
              · cases hp133 : c 133
                · cases hp79 : c 79
                  · exact h1.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp85 hp97 hp91 hp103 hp115 hp127 hp133 hp79 noRed noBlue
                  · exact h2.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp85 hp97 hp91 hp103 hp115 hp127 hp133 hp79 noRed noBlue
                · exact h3.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp85 hp97 hp91 hp103 hp115 hp127 hp133 noRed noBlue
              · exact h2.2.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp85 hp97 hp91 hp103 hp115 hp127 noRed noBlue
            · exact h2.2.2.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp85 hp97 hp91 hp103 hp115 noRed noBlue
          · exact h4.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp85 hp97 hp91 hp103 noRed noBlue
        · exact h1.2.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp85 hp97 hp91 noRed noBlue
      · cases hp123 : c 123
        · cases hp122 : c 122
          · exact h4.2.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp85 hp97 hp123 hp122 noRed noBlue
          · exact h4.2.2.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp85 hp97 hp123 hp122 noRed noBlue
        · exact h3.2.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp85 hp97 hp123 noRed noBlue
    · cases hp126 : c 126
      · cases hp116 : c 116
        · cases hp136 : c 136
          · exact h2.2.2.2.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp85 hp126 hp116 hp136 noRed noBlue
          · exact h1.2.2.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp85 hp126 hp116 hp136 noRed noBlue
        · exact h4.2.2.2 c l0 l1 l2 l3 l4 l5 l6 hp121 hp85 hp126 hp116 noRed noBlue
      · exact h2.2.2.2.2 c l0 l1 l2 l3 l4 l5 l6 hp121 hp85 hp126 noRed noBlue
  · cases hp94 : c 94
    · cases hp99 : c 99
      · cases hp84 : c 84
        · cases hp74 : c 74
          · exact h3.2.2.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp94 hp99 hp84 hp74 noRed noBlue
          · exact h3.2.2.2.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp94 hp99 hp84 hp74 noRed noBlue
        · exact h1.2.2.2.1 c l0 l1 l2 l3 l4 l5 l6 hp121 hp94 hp99 hp84 noRed noBlue
      · exact h1.2.2.2.2 c l0 l1 l2 l3 l4 l5 l6 hp121 hp94 hp99 noRed noBlue
    · exact h3.2.2.2.2 c l0 l1 l2 l3 l4 l5 l6 hp121 hp94 noRed noBlue

end OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9
