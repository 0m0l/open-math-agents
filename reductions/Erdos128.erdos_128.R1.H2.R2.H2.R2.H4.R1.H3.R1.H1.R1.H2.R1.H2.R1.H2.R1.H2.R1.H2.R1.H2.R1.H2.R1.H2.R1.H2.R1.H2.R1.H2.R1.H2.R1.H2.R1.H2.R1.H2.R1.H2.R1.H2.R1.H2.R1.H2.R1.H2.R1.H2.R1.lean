import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the degree product sum using both endpoints of each edge in the remainder. -/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (m q s : ℕ),
  let R := (↑P : Set V)
  let r := R.ncard
  let d := fun p : V => (G.neighborSet p).ncard
  let g := fun p : V => (G.neighborSet p ∩ R).ncard
  (∀ p ∈ P, d p + g p < r) →
  (∀ p z, G.Adj p z → d p + d z ≤ s) →
  (∑ p ∈ P, g p * (m * d p + q * g p)) ≤
    (G.induce R).edgeSet.ncard * ((m - q) * s + q * (2 * (r - 1)))

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (u v a b c:V),
  let J:=G.Adj
  let n:=Fintype.card V; let e:=G.edgeSet.ncard; let N:=G.neighborSet
  let d:=fun z:V => (N z).ncard; let E:=fun U:Set V => (G.induce U).edgeSet.ncard
  let S:=N u∪N v; let R:=Set.univ \ S; let k:=n/2; let t:=n^2/50+1; let r:=R.ncard
  let x:=k-d u; let y:=k-d v; let l:=x+y; let T:=N a∪N b∪N c; let D:=∑ z, d z^2
  let g:=fun p=>(N p∩R).ncard; let f:=fun m p=>m*d p+(l-m)*g p
  let A:=fun m=>m*E S+(t*m^2*l-1)/(x*y)+1
  let B:=fun m=>m*e+(l-m)*E R
  G.CliqueFree 3→ 28≤ n→ n≠31→ n≠33→ 3*n^2< 25*e→ 8*e≤ n^2→
  n*e≤ 2*D→ 11240*D+931*n^3< 14163*n*e→
  (∀ I, G.IsIndepSet I→ 8*I.ncard< 3*n)→
  (¬ ∃ φ:V→ Fin 5, ∀ x y, J x y→ φ x+1 = φ y ∨ φ y+1 = φ x)→
  (∀ x y, ¬J x y→ 2*(N x∪N y).ncard< n)→
  10*n*e< 6*D+n^3→
  3*n*D+8*e^2< 2*n^2*e+6*(∑ x, d x^3)→
  (∀ x, 4*E (Set.univ \ N x)< (n-1-d x)*(n-2*d x))→
  (∀ x, 87*n< 500*d x)→ (∃ x, 4*d x≤ n)→
  (∀ x y, J x y→ n≤ 2*(d x+d y) ∧ 100*(d x+d y)< 71*n)→
  J u v→ (∀ x y, J x y→ d x+d y≤ d u+d v)→
  1000*E R< 43*n^2→
  ¬ J a b→ ¬ J a c→ ¬ J b c→ n≤ 2*T.ncard→
  2*T.ncard^2< 25*E T→ 2*S.ncard^2< 25*E S→
  (16≤ n→ ∃ x y z w, x≠z ∧ y≠w ∧ J x y ∧ J y z ∧ J z w ∧ J w x)→
  11*n< 20*S.ncard→ 5*S.ncard≤ 3*n→ 91*n^2< 30000*E R→
  (∀ x∈R, d x+g x< r)→
  e≤ E (Set.univ \ N u)+d u*d v→
  e≤ E (Set.univ \ N v)+d u*d v→
  (k≤ r+2→ t≤ E R+1)→
  (∀ P Q:Finset V, let m:=max 1 #Q; Disjoint P Q→ k≤ #P+#Q→
    t*m^2≤ m^2*E ↑P+m*(k-#P)*(∑ x∈P, #(Q.filter (J x)))+
      (k-#P)^2*E ↑Q)→
  (∀ p U, p=u∨p=v→ U⊆ R→ k≤ d p+U.ncard→ let m:=max 1 U.ncard; let b:=k-d p
    t*m^2+b*(m-b)*E U≤ m*b*E (N p∪U))→
  (4*t+E S≤ e ∧ t*(max 1 r)*l+x*y*E S≤ x*y*e)→
  (∀ U ⊆ R, let m:=max 1 U.ncard; max x y≤ U.ncard→
    t*m^2*l+x*y*(m*(E S+E U))≤ x*y*(m*E (S∪U)+l*E U))→
  (∀ p∈R, f (r-1) p+A (r-1)≤B (r-1))→
  (let c:=r*(r-1)-2*E R; let m:=r-2; let q:=l-m
   let M:=E R*((m-q)*(d u+d v)+q*(2*(r-1)))
   2*((r-1)*(m*(e+E R-E S)+2*q*E R)-M)+c*A m≤c*B m)→ False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro bound residual V _ G _ u v a b c
  dsimp only
  intro hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem hUbudget hVbudget hRoot F
    hVary hFull hSubset hsingle hpairCut
  let N := G.neighborSet
  let S := N u ∪ N v
  let R := Set.univ \ S
  let P : Finset V := univ.filter fun p => ¬G.Adj u p ∧ ¬G.Adj v p
  let d (p : V) := (N p).ncard
  let g (p : V) := (N p ∩ R).ncard
  let E (U : Set V) := (G.induce U).edgeSet.ncard
  let r := R.ncard
  let k := Fintype.card V / 2
  let l := (k - d u) + (k - d v)
  let m := r - 2
  let q := l - m
  have hP : (↑P : Set V) = R := by
    ext p
    simp [P, R, S, N, SimpleGraph.mem_neighborSet]
  have hbound := bound V G P m q (d u + d v)
  dsimp only at hbound
  rw [hP] at hbound
  have hsum : (∑ p ∈ P, g p * (m * d p + q * g p)) ≤
      E R * ((m - q) * (d u + d v) + q * (2 * (r - 1))) :=
    hbound (fun p hp => by
      have hpR : p ∈ R := hP ▸ hp
      exact hrem p hpR) hmax
  refine residual V G u v a b c hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub
    hcompl hdeg hmin hheavy huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem
    hUbudget hVbudget hRoot F hVary hFull hSubset hsingle ?_
  dsimp only at hpairCut ⊢
  refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ?_) _) hpairCut
  exact Nat.sub_le_sub_left hsum _

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
