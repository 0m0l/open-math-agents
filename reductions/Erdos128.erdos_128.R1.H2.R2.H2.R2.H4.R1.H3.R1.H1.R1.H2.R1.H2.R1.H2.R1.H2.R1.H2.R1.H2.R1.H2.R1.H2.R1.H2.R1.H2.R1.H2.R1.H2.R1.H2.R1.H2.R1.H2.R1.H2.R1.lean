import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Specialize the budget to deletion of one vertex or a nonadjacent pair. -/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (not_adj_of_cliqueFree_three)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) (R:Set V) (W:Finset V) (x y t s e q:ℕ),
  let l:= x+y; let r:= R.ncard; let m:= (R\↑W).ncard
  let A:= ∑ w∈W,(G.neighborSet w).ncard; let B:= ∑ w∈W,(G.neighborSet w∩R).ncard
  (↑W:Set V) ⊆ R → G.IsIndepSet ↑W → 2≤x → 2≤y → r=l+Fintype.card V%2 →
  1≤#W → #W≤2 →
  (max x y ≤ m → m ≤ l → m*(s+A)+(l-m)*B+(t*m^2*l-1)/(x*y)+1 ≤
    m*e+(l-m)*q+l*(G.induce (↑W:Set V)).edgeSet.ncard) →
  let j:= r-#W
  j*(s+A)+(l-j)*B+(t*j^2*l-1)/(x*y)+1 ≤ j*e+(l-j)*q

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (u v a b c:V),
  let n:= Fintype.card V; let e:= G.edgeSet.ncard; let N:= G.neighborSet
  let d:= fun z:V => (N z).ncard; let E:= fun U:Set V => (G.induce U).edgeSet.ncard
  let S:= N u∪ N v; let R:= Set.univ \ S; let k:= n/2; let t:= n^2/50+1; let r:= R.ncard
  let x:= k-d u; let y:= k-d v; let l:= x+y; let T:= N a∪ N b∪ N c; let D:= ∑ z, d z^2
  let C:= fun m A B:ℕ => m*(E S+A)+(l-m)*B+(t*m^2*l-1)/(x*y)+1 ≤ m*e+(l-m)*E R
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
  (4*t+E S≤ e ∧ t*(max 1 r)*l+x*y*E S≤ x*y*e) →
  (∀ U ⊆ R, let m:= max 1 U.ncard; max x y≤ U.ncard →
    t*m^2*l+x*y*(m*(E S+E U))≤ x*y*(m*E (S∪ U)+l*E U)) →
  (∀ p∈R, C (r-1) (d p) (N p∩R).ncard) →
  (∀ p∈R, ∀ q∈R, p≠q → ¬G.Adj p q → C (r-2) (d p+d q) ((N p∩R).ncard+(N q∩R).ncard)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro project residual V _ G _ u v a b c
  dsimp only
  intro hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem hUbudget hVbudget hRoot F hCut hFull
    hSubset hDelete
  classical
  let n := Fintype.card V
  let k := n/2
  let N := G.neighborSet
  let d (w : V) := (N w).ncard
  let E (U : Set V) := (G.induce U).edgeSet.ncard
  let S := N u ∪ N v
  let R : Set V := Set.univ \ S
  let x := k-d u
  let y := k-d v
  let t := n^2/50+1
  let r := R.ncard
  let l := x+y
  change 28 ≤ n at hn
  have hd : Disjoint (N u) (N v) := Set.disjoint_left.mpr fun _ hu hv =>
    not_adj_of_cliqueFree_three hTF huv hv hu
  have hS : S.ncard = d u + d v := Set.ncard_union_eq hd
  have hSR := Set.ncard_union_eq (Set.disjoint_sdiff_right (s := S) (t := Set.univ))
  rw [Set.union_sdiff_cancel (Set.subset_univ S), Set.ncard_univ, Nat.card_eq_fintype_card] at hSR
  change n = S.ncard + r at hSR
  have hu : 8*d u < 3*n := hind (N u) (G.isIndepSet_neighborSet_of_triangleFree hTF u)
  have hv : 8*d v < 3*n := hind (N v) (G.isIndepSet_neighborSet_of_triangleFree hTF v)
  have hx : 2 ≤ x := by dsimp only [x,k]; omega
  have hy : 2 ≤ y := by dsimp only [y,k]; omega
  have hl : r = l + n%2 := by dsimp only [l,x,y,k]; omega
  have cut (W : Finset V) (hW : (↑W : Set V) ⊆ R) (hI : G.IsIndepSet ↑W)
      (hOne : 1 ≤ W.card) (hTwo : W.card ≤ 2) :=
    project V G R W x y t (E S) G.edgeSet.ncard (E R) hW hI hx hy hl hOne hTwo (hDelete W hW)
  have single (p : V) (hp : p ∈ R) :
      let m := r-1
      m*(E S+d p)+(l-m)*(N p∩R).ncard+(t*m^2*l-1)/(x*y)+1 ≤
        m*G.edgeSet.ncard+(l-m)*E R := by
    have hsub : (↑({p} : Finset V) : Set V) ⊆ R := by simpa using hp
    have hI : G.IsIndepSet (↑({p} : Finset V) : Set V) := by simp
    simpa only [Finset.card_singleton, Finset.sum_singleton] using
      cut {p} hsub hI (by simp) (by simp)
  have pair (p : V) (hp : p ∈ R) (q : V) (hq : q ∈ R) (hne : p ≠ q) (hna : ¬G.Adj p q) :
      let m := r-2
      m*(E S+(d p+d q))+(l-m)*((N p∩R).ncard+(N q∩R).ncard)+(t*m^2*l-1)/(x*y)+1 ≤
        m*G.edgeSet.ncard+(l-m)*E R := by
    let W : Finset V := {p,q}
    have hsub : (↑W : Set V) ⊆ R := by
      simpa [W, Set.insert_subset_iff] using And.intro hp hq
    have hI : G.IsIndepSet (↑W : Set V) := by
      intro i hi j hj hij
      simp only [W, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hij rfl).elim
      · exact hna
      · exact fun h => hna h.symm
      · exact (hij rfl).elim
    have hcard : W.card = 2 := by simp [W,hne]
    have hc := cut W hsub hI (by omega) (by omega)
    rw [hcard] at hc
    simpa only [W, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
      Nat.add_assoc] using hc
  exact residual V G u v a b c hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl
    hdeg hmin hheavy huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem hUbudget hVbudget
    hRoot F hCut hFull hSubset single pair

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
