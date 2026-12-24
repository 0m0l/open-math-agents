import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Specialize the combined cuts to deletion of one remainder vertex, with exact edge counts. -/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (U : Set V) (w : V), w ∈ U →
    (G.induce (U \ {w})).edgeSet.ncard+(G.neighborSet w∩U).ncard = (G.induce U).edgeSet.ncard

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v a b c : V),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun z : V => (N z).ncard; let E := fun U : Set V => (G.induce U).edgeSet.ncard
  let S := N u ∪ N v; let R := Set.univ \ S; let k := n/2; let t := n^2/50+1; let r := R.ncard
  let x := k-d u; let y := k-d v; let T := N a ∪ N b ∪ N c; let D := ∑ z, d z^2
  G.CliqueFree 3 → 28 ≤ n → n ≠ 31 → n ≠ 33 → 3*n^2 < 25*e → 8*e ≤ n^2 →
  n*e≤2*D → 11240*D+931*n^3<14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x+1 = φ y ∨ φ y+1 = φ x) →
  (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*D+n^3 →
  3*n*D+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∀ x, 87*n < 500*d x) → (∃ x, 4*d x ≤ n) →
  (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ 100*(d x+d y) < 71*n) →
  G.Adj u v → (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
  1000*E R < 43*n^2 →
  ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2*T.ncard →
  2*T.ncard^2 < 25*E T → 2*S.ncard^2 < 25*E S →
  (16 ≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
  11*n < 20*S.ncard → 5*S.ncard ≤ 3*n → 91*n^2 < 30000*E R →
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
  (∀ w ∈ R, max x y ≤ r-1 →
    let m:=max 1 (r-1); let q:=E R-(N w∩R).ncard
    t*m^2*(x+y)+x*y*(m*(E S+q)) ≤ x*y*(m*(e-d w)+(x+y)*q)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro deleteVertex residual V _ G _ u v a b c
  dsimp only
  intro hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem hUbudget hVbudget hRoot F hCut hSum hFull hSubset
  classical
  let N := G.neighborSet
  let E (U : Set V) := (G.induce U).edgeSet.ncard
  let S := N u ∪ N v
  let R := Set.univ \ S
  refine residual V G u v a b c hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub
    hcompl hdeg hmin hheavy huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem
    hUbudget hVbudget hRoot F hCut hFull hSubset ?_
  intro w hw
  dsimp only
  intro hsize
  let U : Set V := R \ {w}
  have hcard : U.ncard = R.ncard-1 := Set.ncard_sdiff_singleton_of_mem hw
  have hsubset : U ⊆ R := Set.sdiff_subset
  have hRdel : E U = E R-(N w∩R).ncard := Nat.eq_sub_of_add_eq (deleteVertex V G R w hw)
  have hSw : w ∉ S := hw.2
  have hUniv : S ∪ U = Set.univ \ {w} := by
    ext z
    simp only [U, R, Set.mem_union, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · rintro (hz | ⟨_, hzw⟩)
      · rintro rfl
        exact hSw hz
      · exact hzw
    · intro hzw
      by_cases hz : z ∈ S
      · exact Or.inl hz
      · exact Or.inr ⟨hz, hzw⟩
  have hGdel := deleteVertex V G Set.univ w (Set.mem_univ w)
  rw [Set.inter_univ, Set.ncard_congr' (G.induceUnivIso.mapEdgeSet)] at hGdel
  have hUnionDel : E (S ∪ U) = G.edgeSet.ncard-(N w).ncard := by
    rw [hUniv]
    exact Nat.eq_sub_of_add_eq hGdel
  have h := hSubset U hsubset
  rw [show U.ncard = R.ncard-1 from hcard, show (G.induce U).edgeSet.ncard = E R-(N w∩R).ncard from hRdel,
    show (G.induce (S ∪ U)).edgeSet.ncard = G.edgeSet.ncard-(N w).ncard from hUnionDel] at h
  exact h hsize

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
