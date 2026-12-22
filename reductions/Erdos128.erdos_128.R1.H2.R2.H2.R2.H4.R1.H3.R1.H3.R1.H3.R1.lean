import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1

/-!
Choose two disjoint independent sets with maximum total size. Every
independent set in the remainder has at least as many neighbors in each
part as it has vertices, by swapping it for those neighbors. The
remainder cannot be bipartite, since that would give four colors.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A₀ B₀ : Set V),
    G.IsIndepSet A₀ → G.IsIndepSet B₀ → Disjoint A₀ B₀ → ¬ G.Colorable 4 →
    ∃ A B : Set V,
      let T := (A ∪ B)ᶜ
      let N := fun (S I : Set V) => {y ∈ I | ∃ x ∈ S, G.Adj x y}
      G.IsIndepSet A ∧ G.IsIndepSet B ∧ Disjoint A B ∧
      A₀.ncard+B₀.ncard≤A.ncard+B.ncard ∧ ¬ (G.induce T).Colorable 2 ∧
      (∀ I K,G.IsIndepSet I→G.IsIndepSet K→Disjoint I K→I.ncard+K.ncard≤A.ncard+B.ncard) ∧
      ∀ S, S ⊆ T → G.IsIndepSet S → S.ncard≤(N S A).ncard ∧ S.ncard≤(N S B).ncard

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (A B : Set V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ\(N u∪N v)
    let T := (A∪B)ᶜ
    let J := fun (S I : Set V) => {y ∈ I | ∃ x ∈ S, G.Adj x y}
    G.CliqueFree 3 → 12≤n → n^2<8*e → 25*e<4*n^2 →
    n*e≤2*(∑ x,d x^2) → 11240*(∑ x,d x^2)+931*n^3<14163*n*e →
    (∀ I,G.IsIndepSet I→5*I.ncard<2*n) → ¬ G.Colorable 3 →
    (¬ ∃ f : V → Fin 5,∀ x y,G.Adj x y→f x+1=f y∨f y+1=f x) →
    (∀ x y,¬ G.Adj x y→2*(N x∪N y).ncard<n) →
    10*n*e<6*(∑ x,d x^2)+n^3 → 3*n*(∑ x,d x^2)+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
    (∀ x,4*E (Set.univ\N x)<(n-1-d x)*(n-2*d x)) →
    (∀ x,23*n<200*d x) → (∃ x,1000*d x<313*n) →
    (∀ x y,G.Adj x y→n≤2*(d x+d y)∧500*(d x+d y)<361*n) →
    G.Adj u v → (∀ x y,G.Adj x y→d x+d y≤d u+d v) → 1000*E R<43*n^2 →
    (∃ a b c,¬ G.Adj a b∧¬ G.Adj a c∧¬ G.Adj b c∧n≤2*(N a∪N b∪N c).ncard) →
    (16≤n→∃ a b c d,a≠c∧b≠d∧G.Adj a b∧G.Adj b c∧G.Adj c d∧G.Adj d a) →
    (∀ x∈R,d x+(N x∩R).ncard<R.ncard) →
    (∀ x y,¬ G.Adj x y→let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ\U)) →
    ¬ G.Colorable 4 →
    (∃ a : R,∃ q : (G.induce R).Walk a a,q.IsCycle∧Odd q.length∧5≤q.length∧q.length≤E R) →
    G.IsIndepSet A → G.IsIndepSet B → Disjoint A B → d u+d v≤A.ncard+B.ncard →
    ¬ (G.induce T).Colorable 2 →
    (∀ I K,G.IsIndepSet I→G.IsIndepSet K→Disjoint I K→I.ncard+K.ncard≤A.ncard+B.ncard) →
    (∀ S,S⊆T→G.IsIndepSet S→S.ncard≤(J S A).ncard∧S.ncard≤(J S B).ncard) →
    (∀ w : V → ℚ,(∀ x,0≤w x∧w x≤1)→
      ((n/2 : ℕ) : ℚ)≤∑ x,w x → (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1.H3 := by
  intro exchange finish V _ _ G _ u v
  dsimp only
  intro hTF hn hlo hhi hD hmom hAlpha hnot3 hnot5 hpair hquad hcub hcomp
    hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd _
  classical
  by_contra hno
  have hd : Disjoint (G.neighborSet u) (G.neighborSet v) :=
    Set.disjoint_left.mpr fun z hu hv =>
      hTF {u, v, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hu, hv⟩)
  obtain ⟨A, B, hA, hB, hAB, hcard, hbip, hopt, hswap⟩ :=
    exchange V G _ _ (G.isIndepSet_neighborSet_of_triangleFree hTF u) (G.isIndepSet_neighborSet_of_triangleFree hTF v) hd hnot4
  refine finish V G u v A B hTF hn hlo hhi hD hmom hAlpha hnot3 hnot5 hpair hquad hcub
    hcomp hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd
    hA hB hAB hcard hbip hopt hswap ?_
  intro w hw hm
  by_contra! hcost
  exact hno (fractional_sparse_half G w hw hm hcost)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1
