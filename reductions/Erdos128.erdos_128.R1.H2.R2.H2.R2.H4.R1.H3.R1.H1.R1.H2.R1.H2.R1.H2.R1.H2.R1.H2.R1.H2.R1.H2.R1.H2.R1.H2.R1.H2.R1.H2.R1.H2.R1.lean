import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Move the removed vertex's degree to the left of the deletion cut and bound the deficit product. -/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x y m t q s e d : ℕ, 0<x → 0<y → d≤e → m≤x+y →
    t*m^2*(x+y)+x*y*(m*(s+q)) ≤ x*y*(m*(e-d)+(x+y)*q) →
    let A := m*(s+d); let B := m*e+(x+y-m)*q
    t*m^2*(x+y)+x*y*A ≤ x*y*B ∧ 4*t*m^2+(x+y)*A ≤ (x+y)*B

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v a b c : V),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun z : V => (N z).ncard; let E := fun U : Set V => (G.induce U).edgeSet.ncard
  let S := N u ∪ N v; let R := Set.univ \ S; let k := n/2; let t := n^2/50+1; let r := R.ncard
  let x := k-d u; let y := k-d v; let T := N a ∪ N b ∪ N c; let D := ∑ z, d z^2
  G.CliqueFree 3 → 28 ≤ n → n ≠ 31 → n ≠ 33 → 3*n^2<25*e → 8*e≤n^2 →
  n*e≤2*D → 11240*D+931*n^3<14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x+1 = φ y ∨ φ y+1 = φ x) →
  (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e<6*D+n^3 →
  3*n*D+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∀ x, 87*n < 500*d x) → (∃ x, 4*d x ≤ n) →
  (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ 100*(d x+d y) < 71*n) →
  G.Adj u v → (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
  1000*E R<43*n^2 →
  ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2*T.ncard →
  2*T.ncard^2 < 25*E T → 2*S.ncard^2 < 25*E S →
  (16 ≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
  11*n<20*S.ncard → 5*S.ncard≤3*n → 91*n^2<30000*E R →
  (∀ x ∈ R, d x+(N x ∩ R).ncard < r) →
  e ≤ E (Set.univ \ N u)+d u*d v →
  e ≤ E (Set.univ \ N v)+d u*d v →
  (k ≤ r+2 → t ≤ E R+1) →
  (∀ P Q : Finset V, let m:=max 1 #Q; Disjoint P Q → k ≤ #P+#Q →
    t*m^2 ≤ m^2*E ↑P+m*(k-#P)*(∑ x ∈ P, #(Q.filter (G.Adj x))) +
      (k-#P)^2*E ↑Q) →
  (∀ p U, p=u∨p=v → U⊆R → k≤d p+U.ncard → let m:=max 1 U.ncard; let b:=k-d p
    t*m^2+b*(m-b)*E U ≤ m*b*E (N p∪U)) →
  (4*t+E S ≤ e ∧ t*(max 1 r)*(x+y)+x*y*E S ≤ x*y*e) →
  (∀ U ⊆ R, let m:=max 1 U.ncard; max x y ≤ U.ncard →
    t*m^2*(x+y)+x*y*(m*(E S+E U)) ≤ x*y*(m*E (S ∪ U)+(x+y)*E U)) →
  (∀ w ∈ R, let m:=r-1; let l:=x+y; let q:=E R-(N w∩R).ncard
    let A:=m*(E S+d w); let B:=m*e+(l-m)*q
    t*m^2*l+x*y*A≤x*y*B ∧ 4*t*m^2+l*A≤l*B) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro arithmetic residual V _ G _ u v a b c
  dsimp only
  intro hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem hUbudget hVbudget hRoot F hCut hFull
    hSubset hDelete
  classical
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d (z : V) := (N z).ncard
  let E (U : Set V) := (G.induce U).edgeSet.ncard
  let S := N u ∪ N v
  let R := Set.univ \ S
  let k := n/2
  let x := k-d u
  let y := k-d v
  let r := R.ncard
  have hdis : Disjoint (N u) (N v) := Set.disjoint_left.mpr fun _ hu hv =>
    not_adj_of_cliqueFree_three hTF huv hv hu
  have hS : S.ncard = d u + d v := Set.ncard_union_eq hdis
  have hSR := Set.ncard_union_eq (Set.disjoint_sdiff_right (s := S) (t := Set.univ))
  rw [Set.union_sdiff_cancel (Set.subset_univ S), Set.ncard_univ, Nat.card_eq_fintype_card] at hSR
  change n = S.ncard + r at hSR
  have hu : 8*d u < 3*n := hind (N u) (G.isIndepSet_neighborSet_of_triangleFree hTF u)
  have hv : 8*d v < 3*n := hind (N v) (G.isIndepSet_neighborSet_of_triangleFree hTF v)
  change 28 ≤ n at hn
  change 5*S.ncard ≤ 3*n at hhi
  have hx : 0 < x := by dsimp [x, k]; omega
  have hy : 0 < y := by dsimp [y, k]; omega
  have hsum : n % 2 + (x+y) = r := by dsimp [x, y, k] at *; omega
  have hsize : max x y ≤ r-1 := max_le (by omega) (by omega)
  have hml : r-1 ≤ x+y := by omega
  have hm : max 1 (r-1) = r-1 := max_eq_right (by omega)
  refine residual V G u v a b c hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub
    hcompl hdeg hmin hheavy huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem
    hUbudget hVbudget hRoot F hCut hFull hSubset ?_
  intro w hw
  dsimp only
  have hwle : d w ≤ e := by
    simpa [d, e, N, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset,
      SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card'] using G.degree_le_card_edgeFinset (v := w)
  have h := hDelete w hw hsize
  change (n^2/50+1)*(max 1 (r-1))^2*(x+y)+x*y*(max 1 (r-1)*(E S+(E R-(N w∩R).ncard))) ≤
    x*y*(max 1 (r-1)*(e-d w)+(x+y)*(E R-(N w∩R).ncard)) at h
  rw [hm] at h
  exact arithmetic x y (r-1) (n^2/50+1) (E R-(N w∩R).ncard) (E S) e (d w)
    hx hy hwle hml h

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
