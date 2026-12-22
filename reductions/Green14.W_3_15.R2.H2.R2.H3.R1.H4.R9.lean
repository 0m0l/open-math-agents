import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1

-- Reduction Green14.W_3_15.R2.H2.R2.H3.R1.H4.R9 of step Green14.W_3_15.R2.H2.R2.H3.R1.H4
-- Credit: @wqty123

/-!
# Reduction Green14.W_3_15.R2.H2.R2.H3.R1.H4.R9

Groups the finite W(3,15) cell-cube search tree into four conjunctions of primitive cubes.
The static case split follows the verified unit-propagation search tree; each primitive cube
is small enough for a lane-parallel kernel certificate. Generated mechanically.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9

def H1 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=false→c 82=false→c 110=false→c 78=false→c 114=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=false→c 82=false→c 110=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=true→c 103=false→c 109=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=true→c 121=false→c 97=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=true→c 121=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=true→c 86=false→c 92=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H2 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=false→c 82=false→c 110=false→c 78=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=false→c 82=true→c 97=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=true→c 97=false→c 100=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=true→c 97=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=true→c 103=false→c 109=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=true→c 103=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=true→c 86=false→c 92=false→c 98=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H3 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=false→c 82=false→c 110=false→c 78=false→c 114=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=true→c 97=false→c 100=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=true→c 121=false→c 97=false→c 124=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=true→c 93=false→c 98=false→c 103=false→c 123=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=true→c 93=false→c 98=false→c 103=false→c 123=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=true→c 93=false→c 98=false→c 103=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H4 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=false→c 82=true→c 97=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=true→c 121=false→c 97=false→c 124=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=true→c 93=false→c 98=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=true→c 93=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=true→c 86=false→c 92=false→c 98=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=true→c 86=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1.H4 := by
  intro h1 h2 h3 h4 c l0 l1 l2 l3 l4 l5 noRed noBlue
  cases hp118 : c 118
  · cases hp106 : c 106
    · cases hp98 : c 98
      · cases hp90 : c 90
        · cases hp86 : c 86
          · cases hp82 : c 82
            · cases hp110 : c 110
              · cases hp78 : c 78
                · cases hp114 : c 114
                  · exact h3.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp90 hp86 hp82 hp110 hp78 hp114 noRed noBlue
                  · exact h1.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp90 hp86 hp82 hp110 hp78 hp114 noRed noBlue
                · exact h2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp90 hp86 hp82 hp110 hp78 noRed noBlue
              · exact h1.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp90 hp86 hp82 hp110 noRed noBlue
            · cases hp97 : c 97
              · exact h4.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp90 hp86 hp82 hp97 noRed noBlue
              · exact h2.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp90 hp86 hp82 hp97 noRed noBlue
          · cases hp97 : c 97
            · cases hp100 : c 100
              · exact h3.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp90 hp86 hp97 hp100 noRed noBlue
              · exact h2.2.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp90 hp86 hp97 hp100 noRed noBlue
            · exact h2.2.2.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp90 hp86 hp97 noRed noBlue
        · cases hp103 : c 103
          · cases hp109 : c 109
            · exact h2.2.2.2.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp90 hp103 hp109 noRed noBlue
            · exact h1.2.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp90 hp103 hp109 noRed noBlue
          · exact h2.2.2.2.2.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp90 hp103 noRed noBlue
      · cases hp121 : c 121
        · cases hp97 : c 97
          · cases hp124 : c 124
            · exact h3.2.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp121 hp97 hp124 noRed noBlue
            · exact h4.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp121 hp97 hp124 noRed noBlue
          · exact h1.2.2.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp121 hp97 noRed noBlue
        · exact h1.2.2.2.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp98 hp121 noRed noBlue
    · cases hp93 : c 93
      · cases hp98 : c 98
        · cases hp103 : c 103
          · cases hp123 : c 123
            · exact h3.2.2.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp93 hp98 hp103 hp123 noRed noBlue
            · exact h3.2.2.2.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp93 hp98 hp103 hp123 noRed noBlue
          · exact h3.2.2.2.2.2 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp93 hp98 hp103 noRed noBlue
        · exact h4.2.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp93 hp98 noRed noBlue
      · exact h4.2.2.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp106 hp93 noRed noBlue
  · cases hp86 : c 86
    · cases hp92 : c 92
      · cases hp98 : c 98
        · exact h4.2.2.2.2.1 c l0 l1 l2 l3 l4 l5 hp118 hp86 hp92 hp98 noRed noBlue
        · exact h2.2.2.2.2.2.2 c l0 l1 l2 l3 l4 l5 hp118 hp86 hp92 hp98 noRed noBlue
      · exact h1.2.2.2.2.2 c l0 l1 l2 l3 l4 l5 hp118 hp86 hp92 noRed noBlue
    · exact h4.2.2.2.2.2 c l0 l1 l2 l3 l4 l5 hp118 hp86 noRed noBlue

end OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9

