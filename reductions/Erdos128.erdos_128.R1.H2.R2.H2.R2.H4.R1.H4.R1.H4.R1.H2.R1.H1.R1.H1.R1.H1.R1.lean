import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1

/-!
Split the residual graph by its chromatic number. In each minimum coloring,
every color class contains a vertex adjacent to a vertex of each other color.
Otherwise the vertices of that class could be recolored independently.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1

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
 (G.IsIndepSet {x∈R | ¬∃ i,P x i}) → ∀ C : (G.induce R).Coloring (Fin 3),
 (∀ i,∃ x,C x=i ∧ ∀ j,j≠i → ∃ y,A x.1 y.1 ∧ C y=j) →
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
 (G.IsIndepSet {x∈R | ¬∃ i,P x i}) → ¬(G.induce R).Colorable 3 →
 ∀ C : (G.induce R).Coloring (Fin 4),
 (∀ i,∃ x,C x=i ∧ ∀ j,j≠i → ∃ y,A x.1 y.1 ∧ C y=j) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤b

section Helpers

private lemma color_witness {W : Type} {K : SimpleGraph W} {k : ℕ}
    (hmin : ¬K.Colorable k) (C : K.Coloring (Fin (k+1))) (i : Fin (k+1)) :
    ∃ x, C x = i ∧ ∀ j, j ≠ i → ∃ y, K.Adj x y ∧ C y = j := by
  classical
  by_contra h
  have himprove (x : W) (hx : C x = i) :
      ∃ j : Fin (k+1), j ≠ i ∧ ∀ y, K.Adj x y → C y ≠ j := by
    by_contra! hbad
    exact h ⟨x, hx, fun j hj => hbad j hj⟩
  let f (x : W) : {j : Fin (k+1) // j ≠ i} :=
    if hx : C x = i then ⟨(himprove x hx).choose, (himprove x hx).choose_spec.1⟩
    else ⟨C x, hx⟩
  have one {x y : W} (hxy : K.Adj x y) (hx : C x = i) (hy : C y ≠ i) : f x ≠ f y := by
    intro hf
    have he := congrArg Subtype.val hf
    simp only [f, dif_pos hx, dif_neg hy] at he
    exact (himprove x hx).choose_spec.2 y hxy he.symm
  apply hmin
  refine ⟨SimpleGraph.Coloring.mk (fun x => (finSuccAboveEquiv i).symm (f x)) ?_⟩
  intro x y hxy hf
  have he := (finSuccAboveEquiv i).symm.injective hf
  by_cases hx : C x = i
  · exact one hxy hx (fun hy => C.valid hxy (hx.trans hy.symm)) he
  · by_cases hy : C y = i
    · exact one hxy.symm hy hx he.symm
    · have hval := congrArg Subtype.val he
      exact C.valid hxy (by simpa only [f, dif_neg hx, dif_neg hy] using hval)

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h3 h4 V _ G _ u v
  dsimp only
  intro ht hn he hlo hcol hm hind hc5 hp hmlo hm3 hcompl hsmall hcap huv hord
    hbig hdu hmax hER hlight htriple hcycle hpairR hnot2 hr hfit c hci hca hbest hpatch
    htwo hl hadj hlow hcolR hcut
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  by_cases h : (G.induce R).Colorable 3
  · obtain ⟨C⟩ := h
    exact h3 V G u v ht hn he hlo hcol hm hind hc5 hp hmlo hm3 hcompl hsmall hcap huv hord
      hbig hdu hmax hER hlight htriple hcycle hpairR hnot2 hr hfit c hci hca hbest hpatch
      htwo hl hadj hlow C (color_witness (hnot2 u v) C) hcut
  · obtain ⟨C⟩ := hcolR
    exact h4 V G u v ht hn he hlo hcol hm hind hc5 hp hmlo hm3 hcompl hsmall hcap huv hord
      hbig hdu hmax hER hlight htriple hcycle hpairR hnot2 hr hfit c hci hca hbest hpatch
      htwo hl hadj hlow h C (color_witness h C) hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
