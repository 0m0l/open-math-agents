import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1

/-!
Two-hit vertices have an index on the residual five-cycle. Adjacent two-hit
vertices have consecutive indices. Split on whether the remaining residual
vertices form an independent set. In that case they provide a fourth
color for the residual graph.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let n := Fintype.card V
 let b := n^2
 let e := G.edgeSet.ncard
 let A := G.Adj
 let N := G.neighborSet
 let d x := (N x).ncard
 let D := d u+d v
 let t := ∑ x,d x^2
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 G.CliqueFree 3 → 12≤n → b<8*e → 500*e<79*b → ¬G.Colorable 4 →
 11240*t+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) →
 (¬∃ c : V→Fin 5,∀ x y,A x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬A x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*b*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,A x y → 500*(d x+d y)<361*n) →
 A u v → d u≤d v → n<2*D → 26*n<125*d u →
 (∀ x y,A x y → d x+d y≤D) → 1000*E R<43*b →
 (∃ x y,A x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬A x y ∧ ¬A x z ∧ ¬A y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ a b c t,a≠c ∧ b≠t ∧ A a b ∧ A b c ∧ A c t ∧ A t a) →
 (∀ x y,¬A x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
 5+d u+d v≤n → ∀ c : Fin 5→R, let g i := (c i).1
 let P x i := A (g (i-1)) x ∧ A (g (i+1)) x
 Function.Injective c → (∀ i,A (g i) (g (i+1))) →
 (∀ f : Fin 5→R,Function.Injective f → (∀ i,A (f i).1 (f (i+1)).1) →
    (∑ i,d (f i).1)≤∑ i,d (g i)) →
 (∀ x∈R,∀ i,P x i → d x≤d (g i)) →
 (∀ x,(univ.filter fun i => A x (g i)).card≤2) →
 (∀ i,4*d (g i)≤n) →
 (∀ x y i j,P x i → P y j → A x y → i+1=j ∨ j+1=i) →
 (G.IsIndepSet {x∈R | ¬∃ i,P x i}) → (G.induce R).Colorable 4 →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤b

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let n := Fintype.card V
 let b := n^2
 let e := G.edgeSet.ncard
 let A := G.Adj
 let N := G.neighborSet
 let d x := (N x).ncard
 let D := d u+d v
 let t := ∑ x,d x^2
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 G.CliqueFree 3 → 12≤n → b<8*e → 500*e<79*b → ¬G.Colorable 4 →
 11240*t+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) →
 (¬∃ c : V→Fin 5,∀ x y,A x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬A x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*b*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,A x y → 500*(d x+d y)<361*n) →
 A u v → d u≤d v → n<2*D → 26*n<125*d u →
 (∀ x y,A x y → d x+d y≤D) → 1000*E R<43*b →
 (∃ x y,A x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬A x y ∧ ¬A x z ∧ ¬A y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ a b c t,a≠c ∧ b≠t ∧ A a b ∧ A b c ∧ A c t ∧ A t a) →
 (∀ x y,¬A x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
 5+d u+d v≤n → ∀ c : Fin 5→R, let g i := (c i).1
 let P x i := A (g (i-1)) x ∧ A (g (i+1)) x
 Function.Injective c → (∀ i,A (g i) (g (i+1))) →
 (∀ f : Fin 5→R,Function.Injective f → (∀ i,A (f i).1 (f (i+1)).1) →
    (∑ i,d (f i).1)≤∑ i,d (g i)) →
 (∀ x∈R,∀ i,P x i → d x≤d (g i)) →
 (∀ x,(univ.filter fun i => A x (g i)).card≤2) →
 (∀ i,4*d (g i)≤n) →
 (∀ x y i j,P x i → P y j → A x y → i+1=j ∨ j+1=i) →
 (∃ x∈R,∃ y∈R,A x y ∧ (¬∃ i,P x i) ∧ ¬∃ i,P y i) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤b

section Helpers
private lemma pair_classes {V : Type} {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (g : Fin 5 → V) (x y : V) (i j : Fin 5)
    (hx : G.Adj (g (i-1)) x ∧ G.Adj (g (i+1)) x)
    (hy : G.Adj (g (j-1)) y ∧ G.Adj (g (j+1)) y)
    (hxy : G.Adj x y) : i+1=j ∨ j+1=i := by
  classical
  have cases : i+1=j ∨ j+1=i ∨ i=j ∨ i-1=j+1 ∨ i+1=j-1 :=
    (by decide : ∀ i j : Fin 5, i+1=j ∨ j+1=i ∨ i=j ∨ i-1=j+1 ∨ i+1=j-1) i j
  have forbid {z : V} (hx : G.Adj z x) (hy : G.Adj z y) : False :=
    ht {z, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩)
  rcases cases with h | h | rfl | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (forbid hx.1 hy.1).elim
  · exact (forbid hx.1 (h ▸ hy.2)).elim
  · exact (forbid hx.2 (h ▸ hy.1)).elim

private lemma color_of_indep {V : Type} {G : SimpleGraph V} {R : Set V}
    (P : V → Fin 5 → Prop) (hT : G.IsIndepSet {x ∈ R | ¬∃ i, P x i})
    (hadj : ∀ x y i j, P x i → P y j → G.Adj x y → i+1=j ∨ j+1=i) :
    (G.induce R).Colorable 4 := by
  classical
  let palette (i : Fin 5) : Fin 4 := if i = 4 then 2 else if i.val % 2 = 0 then 0 else 1
  have hpalette : ∀ i j : Fin 5, i+1=j ∨ j+1=i → palette i ≠ palette j := by decide
  have hthree : ∀ i : Fin 5, palette i ≠ 3 := by decide
  let color (x : R) : Fin 4 :=
    if h : ∃ i, P x.1 i then palette h.choose else 3
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro x y hxy
  change G.Adj x.1 y.1 at hxy
  by_cases hx : ∃ i, P x.1 i <;> by_cases hy : ∃ i, P y.1 i
  · simpa only [color, dif_pos hx, dif_pos hy] using
      hpalette _ _ (hadj _ _ _ _ hx.choose_spec hy.choose_spec hxy)
  · simpa only [color, dif_pos hx, dif_neg hy] using hthree hx.choose
  · simpa only [color, dif_neg hx, dif_pos hy] using (hthree hy.choose).symm
  · exact (hT ⟨x.2, hx⟩ ⟨y.2, hy⟩ hxy.ne hxy).elim

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  classical
  intro hi he V _ G _ u v
  dsimp only
  intro htf hn hlo hhi hcol hm hind hc5 hp hmlo hm3 hcompl hsmall hcap huv hord
    hbig hdu hmax hER hlight htriple h4 hpairR hnot2 hr hfit c hci hca hbest hpatch htwo hl hc
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let P (x : V) (i : Fin 5) := G.Adj (c (i-1)).1 x ∧ G.Adj (c (i+1)).1 x
  let T : Set V := {x∈R | ¬∃ i,P x i}
  have hpatch' (x : V) (hx : x ∈ R) (i : Fin 5) (h : P x i) := hpatch x hx i h.1 h.2
  have hadj (x y : V) (i j : Fin 5) (hx : P x i) (hy : P y j) (h : G.Adj x y) :=
    pair_classes htf (fun i => (c i).1) x y i j hx hy h
  by_cases ht : G.IsIndepSet T
  · have h4R := color_of_indep P ht hadj
    exact hi V G u v htf hn hlo hhi hcol hm hind hc5 hp hmlo hm3 hcompl hsmall hcap huv hord
      hbig hdu hmax hER hlight htriple h4 hpairR hnot2 hr hfit c hci hca hbest hpatch'
      htwo hl hadj ht h4R hc
  · have hw : ∃ x∈R,∃ y∈R,G.Adj x y ∧ (¬∃ i,P x i) ∧ ¬∃ i,P y i := by
      by_contra hw
      apply ht
      intro x hx y hy _ hxy
      exact hw ⟨x, hx.1, y, hy.1, hxy, hx.2, hy.2⟩
    exact he V G u v htf hn hlo hhi hcol hm hind hc5 hp hmlo hm3 hcompl hsmall hcap huv hord
      hbig hdu hmax hER hlight htriple h4 hpairR hnot2 hr hfit c hci hca hbest hpatch'
      htwo hl hadj hw hc

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
