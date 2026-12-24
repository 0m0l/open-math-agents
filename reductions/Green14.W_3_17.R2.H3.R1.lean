import OMAReductions.R_Green14_W_3_17_R2

/-! # One-cell cube split of the reflection-gluing upper bound for W(3,17)

The parent hypothesis H3 of the reflection reduction is the ordinary
upper bound slice: every coloring whose fold windows all carry a
crossing progression has an ordinary avoided progression inside the
first 279 cells. This is the hard van der Waerden search and is closed
by cube and conquer. This reduction performs one branch on the value of
the coloring at cell 0, leaving the two residual searches as open leaves
for deeper splitting. Lean formalization by @bigdegenenergy. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_17_R2_H3_R1

def H1 : Prop := ∀ c : Nat → Bool,
  (∀ n h o : Nat, ((n=257 ∧ h=129) ∨ (n=280 ∧ h=140)) → o+h ≤ 279 →
    ∃ (b : Bool) (a d : Nat), 0<d ∧ a<h ∧ h≤a+(if b then 2 else 16)*d ∧
      a+(if b then 2 else 16)*d<n ∧ ∀ t≤(if b then 2 else 16),
        c (o+min (a+t*d) (n-1-(a+t*d)))=b) →
  c 0 = true →
  ∃ (b : Bool) (a d : Nat), 0<d ∧ a+(if b then 2 else 16)*d<279 ∧
    ∀ t≤(if b then 2 else 16), c (a+t*d)=b

def H2 : Prop := ∀ c : Nat → Bool,
  (∀ n h o : Nat, ((n=257 ∧ h=129) ∨ (n=280 ∧ h=140)) → o+h ≤ 279 →
    ∃ (b : Bool) (a d : Nat), 0<d ∧ a<h ∧ h≤a+(if b then 2 else 16)*d ∧
      a+(if b then 2 else 16)*d<n ∧ ∀ t≤(if b then 2 else 16),
        c (o+min (a+t*d) (n-1-(a+t*d)))=b) →
  c 0 = false →
  ∃ (b : Bool) (a d : Nat), 0<d ∧ a+(if b then 2 else 16)*d<279 ∧
    ∀ t≤(if b then 2 else 16), c (a+t*d)=b

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R2.H3 := by
  intro h1 h2 c hyp
  cases hc : c 0 with
  | true => exact h1 c hyp hc
  | false => exact h2 c hyp hc

end OMA.R_Green14_W_3_17_R2_H3_R1
