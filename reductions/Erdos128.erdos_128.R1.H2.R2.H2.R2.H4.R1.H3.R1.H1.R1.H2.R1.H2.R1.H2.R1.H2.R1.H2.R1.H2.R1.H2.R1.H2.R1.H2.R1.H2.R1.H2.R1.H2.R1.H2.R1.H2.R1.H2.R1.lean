import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Project each weighted deletion inequality to an integer budget for the deleted degrees. -/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ A B C p : ℕ, 0 < C → 0 < p → C+p*A ≤ p*B → A+(C-1)/p+1 ≤ B

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (u v a b c:V),
  let n:= Fintype.card V; let e:= G.edgeSet.ncard; let N:= G.neighborSet
  let d:= fun z:V => (N z).ncard; let E:= fun U:Set V => (G.induce U).edgeSet.ncard
  let S:= N u∪ N v; let R:= Set.univ \ S; let k:= n/2; let t:= n^2/50+1; let r:= R.ncard
  let x:= k-d u; let y:= k-d v; let T:= N a∪ N b∪ N c; let D:= ∑ z, d z^2
  G.CliqueFree 3 → 28≤ n → n ≠ 31 → n ≠ 33 → 3*n^2< 25*e → 8*e≤ n^2 →
  n*e≤ 2*D → 11240*D+931*n^3< 14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard< 3*n) →
  (¬ ∃ φ:V → Fin 5, ∀ x y, G.Adj x y → φ x+1 = φ y ∨ φ y+1 = φ x) →
  (∀ x y, ¬G.Adj x y → 2*(N x∪ N y).ncard< n) →
  10*n*e< 6*D+n^3 →
  3*n*D+8*e^2< 2*n^2*e+6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x)< (n-1-d x)*(n-2*d x)) →
  (∀ x, 87*n< 500*d x) → (∃ x, 4*d x≤ n) →
  (∀ x y, G.Adj x y → n≤ 2*(d x+d y) ∧ 100*(d x+d y)< 71*n) →
  G.Adj u v → (∀ x y, G.Adj x y → d x+d y≤ d u+d v) →
  1000*E R< 43*n^2 →
  ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n≤ 2*T.ncard →
  2*T.ncard^2< 25*E T → 2*S.ncard^2< 25*E S →
  (16≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
  11*n< 20*S.ncard → 5*S.ncard≤ 3*n → 91*n^2< 30000*E R →
  (∀ x∈R, d x+(N x∩ R).ncard< r) →
  e≤ E (Set.univ \ N u)+d u*d v →
  e≤ E (Set.univ \ N v)+d u*d v →
  (k≤ r+2 → t≤ E R+1) →
  (∀ P Q:Finset V, let m:= max 1 #Q; Disjoint P Q → k≤ #P+#Q →
    t*m^2≤ m^2*E ↑P+m*(k-#P)*(∑ x∈P, #(Q.filter (G.Adj x)))+
      (k-#P)^2*E ↑Q) →
  (∀ p U, p=u∨p=v → U⊆ R → k≤ d p+U.ncard → let m:= max 1 U.ncard; let b:= k-d p
    t*m^2+b*(m-b)*E U≤ m*b*E (N p∪ U)) →
  (4*t+E S≤ e ∧ t*(max 1 r)*(x+y)+x*y*E S≤ x*y*e) →
  (∀ U ⊆ R, let m:= max 1 U.ncard; max x y≤ U.ncard →
    t*m^2*(x+y)+x*y*(m*(E S+E U))≤ x*y*(m*E (S∪ U)+(x+y)*E U)) →
  (∀ W:Finset V, ↑W ⊆ R → let m := (R\↑W).ncard; let l := x+y
    max x y ≤ m → m ≤ l →
    m*(E S+∑ w∈W,d w)+(l-m)*(∑ w∈W,(N w∩R).ncard)+(t*m^2*l-1)/(x*y)+1
      ≤ m*e+(l-m)*E R+l*E ↑W) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro budget residual V _ G _ u v a b c
  dsimp only
  intro hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem hUbudget hVbudget hRoot F hCut hFull
    hSubset hDelete
  let n := Fintype.card V
  let k := n/2
  let N := G.neighborSet
  let d (w : V) := (N w).ncard
  let S := N u ∪ N v
  let R : Set V := Set.univ \ S
  let x := k-d u
  let y := k-d v
  let t := n^2/50+1
  change 28 ≤ n at hn
  have positive (w : V) : 0 < k-d w := by
    have hd := hind (N w) (G.isIndepSet_neighborSet_of_triangleFree hTF w)
    change 8*d w < 3*n at hd
    dsimp only [k]
    omega
  have hx : 0 < x := positive u
  have hy : 0 < y := positive v
  have hl : 0 < x+y := by omega
  have ht : 0 < t := by dsimp only [t]; omega
  refine residual V G u v a b c hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub
    hcompl hdeg hmin hheavy huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem
    hUbudget hVbudget hRoot F hCut hFull hSubset ?_
  intro W hW
  dsimp only
  intro hsize hml
  let m := (R \ (↑W : Set V)).ncard
  have hm : 0 < m := lt_of_lt_of_le hx ((le_max_left x y).trans hsize)
  exact budget _ _ _ _ (Nat.mul_pos (Nat.mul_pos ht (pow_pos hm _)) hl)
    (Nat.mul_pos hx hy) (hDelete W hW hsize hml).1

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
