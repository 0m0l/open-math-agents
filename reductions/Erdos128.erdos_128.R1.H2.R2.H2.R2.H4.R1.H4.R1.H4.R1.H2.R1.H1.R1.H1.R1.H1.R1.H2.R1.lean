import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Split on whether every exceptional residual vertex meets the chosen 5-cycle.
Each 3-coloring of the five double-neighbor classes has an exceptional vertex
with neighbors in all three colors. If that vertex meets the cycle, its
cycle neighbor must be the singleton color of that 3-coloring.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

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
 (G.IsIndepSet {x∈R | ¬∃ i,P x i}) → ¬(G.induce R).Colorable 3 →
 let X (x : R) := ¬∃ i,P x.1 i
 let Q (x : R) i := ∃ y : R,A x.1 y.1 ∧ P y.1 i
 (∀ x : R,X x → ∃ i,A x.1 (g i)) →
 (∀ i,∃ x : R,X x ∧ A x.1 (g i) ∧ Q x (i+2) ∧ Q x (i+3)) →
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
 let X (x : R) := ¬∃ i,P x.1 i
 let Q (x : R) i := ∃ y : R,A x.1 y.1 ∧ P y.1 i
 (∃ x : R,X x ∧ ∀ i,¬A x.1 (g i)) →
 (∀ i,∃ x : R,X x ∧ Q x i ∧ (Q x (i+1) ∨ Q x (i+3)) ∧ (Q x (i+2) ∨ Q x (i+4))) →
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

private lemma cycle_obstruction {W : Type} {K : SimpleGraph W}
    (P : W → Fin 5 → Prop) (hmin : ¬K.Colorable 3)
    (hind : K.IsIndepSet {x | ¬∃ i, P x i})
    (hedge : ∀ x y i j, P x i → P y j → K.Adj x y → i+1=j ∨ j+1=i)
    (i : Fin 5) :
    ∃ x, (¬∃ k, P x k) ∧
      (∀ j : Fin 4, j ≠ 3 → ∃ y k, K.Adj x y ∧ P y k ∧
        (if k=i then 0 else if k=i+1 ∨ k=i+3 then 1 else 2) = j) := by
  classical
  let f (i k : Fin 5) : Fin 4 := if k=i then 0 else if k=i+1 ∨ k=i+3 then 1 else 2
  have proper : ∀ a b k : Fin 5, b+1=k ∨ k+1=b → f a b ≠ f a k := by decide
  have lower : ∀ a b : Fin 5, f a b ≠ 3 := by decide
  let paint (x : W) : Fin 4 := if h : ∃ k, P x k then f i h.choose else 3
  have hp (x y : W) (hxy : K.Adj x y) : paint x ≠ paint y := by
    by_cases hx : ∃ k, P x k
    · by_cases hy : ∃ k, P y k
      · simpa [paint, hx, hy] using proper i _ _ (hedge x y _ _ hx.choose_spec hy.choose_spec hxy)
      · simpa [paint, hx, hy] using lower i hx.choose
    · by_cases hy : ∃ k, P y k
      · simpa [paint, hx, hy] using (lower i hy.choose).symm
      · exact False.elim (hind hx hy hxy.ne hxy)
  let C : K.Coloring (Fin 4) := SimpleGraph.Coloring.mk paint (fun {x y} => hp x y)
  obtain ⟨x, hx, hall⟩ := color_witness hmin C (3 : Fin 4)
  change paint x = 3 at hx
  have hX : ¬∃ k, P x k := by
    intro h
    exact lower i h.choose (by simpa [paint, h] using hx)
  refine ⟨x, hX, ?_⟩
  intro j hj
  obtain ⟨y, hxy, hy⟩ := hall j hj
  change paint y = j at hy
  by_cases h : ∃ k, P y k
  · exact ⟨y, h.choose, hxy, h.choose_spec, by simpa [paint, h, f] using hy⟩
  · exact False.elim (hj (by simpa [paint, h] using hy.symm))

private lemma witness_indices :
    ∀ i k : Fin 5,
    let f : Fin 4 := if k=i then 0 else if k=i+1 ∨ k=i+3 then 1 else 2
    (f=0 → k=i) ∧ (f=1 → k=i+1 ∨ k=i+3) ∧ (f=2 → k=i+2 ∨ k=i+4) := by
  decide

private lemma attachment_index :
    ∀ i a b k : Fin 5, (b=i+1 ∨ b=i+3) → (k=i+2 ∨ k=i+4) →
    i ≠ a-1 → i ≠ a+1 → b ≠ a-1 → b ≠ a+1 → k ≠ a-1 → k ≠ a+1 →
    a=i ∧ b=i+3 ∧ k=i+2 := by
  decide

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro hAttached hDisjoint V _ G _ u v
  dsimp only
  intro ht hn he hlo hcol hm hind hc5 hp hmlo hm3 hcompl hsmall hcap huv hord
    hbig hdu hmax hER hlight htriple hcycle hpairR hnot2 hr hfit c hci hca hbest hpatch
    htwo hl hadj hlow hnot3 _ _ hcut
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let P (x : R) (i : Fin 5) := G.Adj (c (i-1)).1 x.1 ∧ G.Adj (c (i+1)).1 x.1
  let X (x : R) := ¬∃ i, P x i
  let Q (x : R) (i : Fin 5) := ∃ y : R, G.Adj x.1 y.1 ∧ P y i
  have hi : (G.induce R).IsIndepSet {x | X x} := by
    intro x hx y hy hne hxy
    exact hlow ⟨x.2, hx⟩ ⟨y.2, hy⟩ (fun h => hne (Subtype.ext h)) hxy
  have hQ (i : Fin 5) :
      ∃ x, X x ∧ Q x i ∧ (Q x (i+1) ∨ Q x (i+3)) ∧ (Q x (i+2) ∨ Q x (i+4)) := by
    obtain ⟨x, hx, h⟩ := cycle_obstruction P hnot3 hi
      (fun x y j k hx hy hxy => hadj x.1 y.1 j k hx hy hxy) i
    obtain ⟨y₀, k₀, ha₀, hp₀, hf₀⟩ := h 0 (by decide)
    obtain ⟨y₁, k₁, ha₁, hp₁, hf₁⟩ := h 1 (by decide)
    obtain ⟨y₂, k₂, ha₂, hp₂, hf₂⟩ := h 2 (by decide)
    refine ⟨x, hx, ?_, ?_, ?_⟩
    · have eq := (witness_indices i k₀).1 hf₀
      exact ⟨y₀, ha₀, eq ▸ hp₀⟩
    · rcases (witness_indices i k₁).2.1 hf₁ with eq | eq
      · exact Or.inl ⟨y₁, ha₁, eq ▸ hp₁⟩
      · exact Or.inr ⟨y₁, ha₁, eq ▸ hp₁⟩
    · rcases (witness_indices i k₂).2.2 hf₂ with eq | eq
      · exact Or.inl ⟨y₂, ha₂, eq ▸ hp₂⟩
      · exact Or.inr ⟨y₂, ha₂, eq ▸ hp₂⟩
  by_cases ha : ∀ x : R, X x → ∃ i, G.Adj x.1 (c i).1
  · have avoids (x : R) (a j : Fin 5) (hx : G.Adj x.1 (c a).1) (h : Q x j) :
        j ≠ a-1 ∧ j ≠ a+1 := by
      obtain ⟨y, hxy, hP⟩ := h
      have no (hya : G.Adj (c a).1 y.1) : False :=
        (G.isIndepSet_neighborSet_of_triangleFree ht (c a).1) hx.symm hya hxy.ne hxy
      have subadd : ∀ a j : Fin 5, j=a-1 → j+1=a := by decide
      have addsub : ∀ a j : Fin 5, j=a+1 → j-1=a := by decide
      exact ⟨fun e => no (subadd a j e ▸ hP.2), fun e => no (addsub a j e ▸ hP.1)⟩
    have hw (i : Fin 5) :
        ∃ x, X x ∧ G.Adj x.1 (c i).1 ∧ Q x (i+2) ∧ Q x (i+3) := by
      obtain ⟨x, hx, h0, h1, h2⟩ := hQ i
      obtain ⟨a, hxa⟩ := ha x hx
      have hB : ∃ b, (b=i+1 ∨ b=i+3) ∧ Q x b := by
        rcases h1 with h | h
        · exact ⟨i+1, Or.inl rfl, h⟩
        · exact ⟨i+3, Or.inr rfl, h⟩
      have hK : ∃ k, (k=i+2 ∨ k=i+4) ∧ Q x k := by
        rcases h2 with h | h
        · exact ⟨i+2, Or.inl rfl, h⟩
        · exact ⟨i+4, Or.inr rfl, h⟩
      obtain ⟨b, hb, hqb⟩ := hB
      obtain ⟨k, hk, hqk⟩ := hK
      obtain ⟨h0l, h0r⟩ := avoids x a i hxa h0
      obtain ⟨hbl, hbr⟩ := avoids x a b hxa hqb
      obtain ⟨hkl, hkr⟩ := avoids x a k hxa hqk
      obtain ⟨ea, eb, ek⟩ := attachment_index i a b k hb hk h0l h0r hbl hbr hkl hkr
      exact ⟨x, hx, ea ▸ hxa, ek ▸ hqk, eb ▸ hqb⟩
    exact hAttached V G u v ht hn he hlo hcol hm hind hc5 hp hmlo hm3 hcompl hsmall hcap huv hord
      hbig hdu hmax hER hlight htriple hcycle hpairR hnot2 hr hfit c hci hca hbest hpatch
      htwo hl hadj hlow hnot3 ha hw hcut
  · push Not at ha
    exact hDisjoint V G u v ht hn he hlo hcol hm hind hc5 hp hmlo hm3 hcompl hsmall hcap huv hord
      hbig hdu hmax hER hlight htriple hcycle hpairR hnot2 hr hfit c hci hca hbest hpatch
      htwo hl hadj hlow hnot3 ha hQ hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
