import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1

/-! Minimize the sum of the four color labels. Every vertex then has a
neighbor in each lower color class. Use fractional rounding to recover
the cut floor after choosing this coloring. -/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Colorable 4 →
    ∃ c : G.Coloring (Fin 4), ∀ x (i : Fin 4), i < c x →
      ∃ y, G.Adj x y ∧ c y = i

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (c : G.Coloring (Fin 4)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12≤n → n^2<8*e → 25*e<4*n^2 →
    n*e≤2*(∑ x,d x^2) → 11240*(∑ x,d x^2)+931*n^3<14163*n*e →
    (∀ I,G.IsIndepSet I→5*I.ncard<2*n) → ¬ G.Colorable 3 →
    (¬ ∃ f : V → Fin 5, ∀ x y,G.Adj x y→f x+1=f y∨f y+1=f x) →
    (∀ x y,¬ G.Adj x y→2*(N x∪N y).ncard<n) →
    10*n*e<6*(∑ x,d x^2)+n^3 →
    3*n*(∑ x,d x^2)+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
    (∀ x,4*E (Set.univ\N x)<(n-1-d x)*(n-2*d x)) →
    (∀ x,23*n<200*d x) → (∃ x,1000*d x<313*n) →
    (∀ x y,G.Adj x y→n≤2*(d x+d y)∧500*(d x+d y)<361*n) →
    G.Adj u v → (∀ x y,G.Adj x y→d x+d y≤d u+d v) → 1000*E R<43*n^2 →
    (∃ a b c,¬ G.Adj a b∧¬ G.Adj a c∧¬ G.Adj b c∧n≤2*(N a∪N b∪N c).ncard) →
    (16≤n→∃ a b c d,a≠c∧b≠d∧G.Adj a b∧G.Adj b c∧G.Adj c d∧G.Adj d a) →
    (∀ x∈R,d x+(N x∩R).ncard<R.ncard) →
    (∀ x y,¬ G.Adj x y→let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ\U)) →
    (∃ a : R, ∃ q : (G.induce R).Walk a a,
      q.IsCycle ∧ Odd q.length ∧ 5≤q.length ∧ q.length≤E R) →
    (∀ x (i : Fin 4),i<c x→∃ y,G.Adj x y ∧ c y=i) →
    (∀ w : V → ℚ,(∀ x,0≤w x ∧ w x≤1) →
      ((n/2 : ℕ) : ℚ)≤∑ x,w x →
      (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1.H2 := by
  intro saturation finish V _ _ G _ u v c
  dsimp only
  intro hTF hn hlo hhi hD hmoment hAlpha hnot3 hnot5 hpair hquad hcub hcomp
    hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap _ hodd _
  classical
  by_contra hno
  obtain ⟨c', hs⟩ := saturation V G ⟨c⟩
  refine finish V G u v c' hTF hn hlo hhi hD hmoment hAlpha hnot3 hnot5 hpair
    hquad hcub hcomp hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hodd hs ?_
  intro w hw hm
  by_contra! hcost
  exact hno (fractional_sparse_half G w hw hm hcost)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1
