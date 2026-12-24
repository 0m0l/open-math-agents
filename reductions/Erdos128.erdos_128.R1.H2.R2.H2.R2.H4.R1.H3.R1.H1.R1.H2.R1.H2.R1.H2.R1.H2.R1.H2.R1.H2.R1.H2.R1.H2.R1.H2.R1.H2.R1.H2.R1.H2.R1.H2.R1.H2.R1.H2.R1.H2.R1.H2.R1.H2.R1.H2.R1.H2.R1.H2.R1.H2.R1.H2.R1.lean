import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Clear the rounding denominators in the two deletion cuts and make the parity terms explicit. -/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ w z a b c : ℕ, 0 < w →
    a + c * ((z-1)/w+1) ≤ b → c*z + w*a ≤ w*b

def H2 : Prop :=
 ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (u v a b c:V),
 let J:=G.Adj
 let n:=Fintype.card V; let e:=G.edgeSet.ncard; let N:=G.neighborSet
 let d:=fun z:V => (N z).ncard; let E:=fun U:Set V => (G.induce U).edgeSet.ncard
 let S:=N u∪N v; let R:=Set.univ \ S; let k:=n/2; let t:=n^2/50+1; let r:=R.ncard
 let x:=k-d u; let y:=k-d v; let l:=x+y; let T:=N a∪N b∪N c; let D:=∑ z, d z^2
 let g:=fun p=>(N p∩R).ncard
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
 S.ncard = d u+d v → S.ncard+r = n → r = l+n%2 → 0 < x*y →
 (∀ p∈R, let m:=r-1; let q:=1-n%2
   t*m^2*l+x*y*(m*(E S+d p)+q*g p)≤ x*y*(m*e+q*E R))→
 (let i:=E R; let c:=r*(r-1)-2*i; let m:=r-2; let q:=2-n%2
  let P:=e-(2*S.ncard^2/25+1)
  c*t*m^2*l+x*y*(2*i*m*(r-1))≤
    x*y*((c-2*(r-1))*m*P+c*q*i+2*i*(m-q)*(d u+d v)))→ False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro clear residual V _ G _ u v a b c
  dsimp only
  intro hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem hUbudget hVbudget hRoot F hVary
    hFull hSubset hsingle hpairCut
  let n := Fintype.card V
  let N := G.neighborSet
  let S := N u ∪ N v
  let R := Set.univ \ S
  let d (p : V) := (N p).ncard
  let E (U : Set V) := (G.induce U).edgeSet.ncard
  let e := G.edgeSet.ncard
  let r := R.ncard
  let k := n/2
  let t := n^2/50+1
  let x := k-d u
  let y := k-d v
  let l := x+y
  let i := E R
  let C := r*(r-1)-2*i
  let P := e-(2*S.ncard^2/25+1)
  have hdisj : Disjoint (N u) (N v) := Set.disjoint_left.mpr fun z hu hv =>
    (G.isIndepSet_neighborSet_of_triangleFree hTF z) hu.symm hv.symm huv.ne huv
  have hS : S.ncard = d u + d v := Set.ncard_union_eq hdisj
  have hcard : S.ncard + r = n := by
    simpa only [R, r, n, Set.compl_eq_univ_sdiff, Set.ncard_univ, Nat.card_eq_fintype_card] using
      Set.ncard_add_ncard_compl S
  have hu : 8*d u < 3*n := hind (N u) (G.isIndepSet_neighborSet_of_triangleFree hTF u)
  have hv : 8*d v < 3*n := hind (N v) (G.isIndepSet_neighborSet_of_triangleFree hTF v)
  change 28 ≤ n at hn
  have hx : 0 < x := by dsimp only [x,k]; omega
  have hy : 0 < y := by dsimp only [y,k]; omega
  have hw := Nat.mul_pos hx hy
  have hr : r = l + n%2 := by dsimp only [l,x,y,k]; omega
  have hl : 2 ≤ l := by dsimp only [l]; omega
  have hq₁ : l-(r-1) = 1-n%2 := by omega
  have hq₂ : l-(r-2) = 2-n%2 := by omega
  refine residual V G u v a b c hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub
    hcompl hdeg hmin hheavy huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem
    hUbudget hVbudget hRoot F hVary hFull hSubset hS hcard hr hw ?_ ?_
  · intro p hp
    let m := r-1
    let q := 1-n%2
    let g := (N p∩R).ncard
    have hh := hsingle p hp
    change m*d p+(l-m)*g+(m*E S+(t*m^2*l-1)/(x*y)+1) ≤ m*e+(l-m)*i at hh
    rw [show l-m = q from hq₁] at hh
    change t*m^2*l+x*y*(m*(E S+d p)+q*g) ≤ x*y*(m*e+q*i)
    refine le_trans ?_ (clear (x*y) (t*m^2*l) (m*(E S+d p)+q*g) (m*e+q*i) 1 hw ?_)
    · rw [one_mul]
    · rw [one_mul]
      calc
        _ = m*d p+q*g+(m*E S+(t*m^2*l-1)/(x*y)+1) := by ring
        _ ≤ _ := hh
  · let m := r-2
    let q := 2-n%2
    change C*((t*m^2*l-1)/(x*y)+1)+2*i*m*(r-1) ≤
      (C-2*(r-1))*m*P+C*(l-m)*i+2*i*(m-(l-m))*(d u+d v) at hpairCut
    rw [show l-m = q from hq₂] at hpairCut
    change C*t*m^2*l+x*y*(2*i*m*(r-1)) ≤
      x*y*((C-2*(r-1))*m*P+C*q*i+2*i*(m-q)*(d u+d v))
    rw [show C*t*m^2*l = C*(t*m^2*l) by ring]
    apply clear _ _ _ _ _ hw
    rw [Nat.add_comm (2*i*m*(r-1))]
    exact hpairCut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
