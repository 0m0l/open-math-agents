import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Choose a proper residual coloring that minimizes the sum of color indices.
Every vertex then meets each lower color, since changing to a missing lower
color would decrease the sum. Split on whether a vertex misses a higher color.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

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
 let M (x : R) j := ∃ y : R,A x.1 y.1 ∧ C y=j
 (∀ x j,j≠C x → M x j) →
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
 (G.IsIndepSet {x∈R | ¬∃ i,P x i}) → ∀ C : (G.induce R).Coloring (Fin 3),
 let M (x : R) j := ∃ y : R,A x.1 y.1 ∧ C y=j
 (∀ i,∃ x,C x=i ∧ ∀ j,j≠i → M x j) →
 (∀ x j,j<C x → M x j) → (∃ x j,C x<j ∧ ¬M x j) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤b

section Helpers

private lemma least_coloring {W : Type} [Fintype W] {K : SimpleGraph W}
    (C₀ : K.Coloring (Fin 3)) :
    ∃ C : K.Coloring (Fin 3), ∀ x j, j < C x → ∃ y, K.Adj x y ∧ C y = j := by
  classical
  let : Finite (K.Coloring (Fin 3)) :=
    Finite.of_injective (fun C : K.Coloring (Fin 3) => (C : W → Fin 3)) RelHom.coe_fn_injective
  let : Fintype (K.Coloring (Fin 3)) := Fintype.ofFinite _
  let score (C : K.Coloring (Fin 3)) := ∑ x, (C x).val
  obtain ⟨C, _, hmin⟩ := Finset.exists_min_image Finset.univ score ⟨C₀, Finset.mem_univ _⟩
  refine ⟨C, ?_⟩
  intro x j hj
  by_contra! hmiss
  let f (y : W) := if y = x then j else C y
  have hnew (a b : W) (hab : K.Adj a b) : f a ≠ f b := by
    by_cases ha : a = x
    · subst a
      simpa [f, hab.ne.symm] using (hmiss b hab).symm
    · by_cases hb : b = x
      · subst b
        simpa [f, ha] using hmiss a hab.symm
      · simpa [f, ha, hb] using C.valid hab
  let D : K.Coloring (Fin 3) := SimpleGraph.Coloring.mk f (fun {a b} => hnew a b)
  have hD : score C ≤ score D := hmin D (Finset.mem_univ _)
  have agree (y : W) (hy : y ∈ Finset.univ.erase x) : (D y).val = (C y).val := by
    change (f y).val = _
    simp [f, Finset.ne_of_mem_erase hy]
  have hsum : (∑ y ∈ Finset.univ.erase x, (D y).val) =
      ∑ y ∈ Finset.univ.erase x, (C y).val := Finset.sum_congr rfl agree
  have hx : (D x).val = j.val := by change (f x).val = _; simp [f]
  change (∑ y, (C y).val) ≤ ∑ y, (D y).val at hD
  rw [← Finset.sum_erase_add Finset.univ (fun y => (C y).val) (Finset.mem_univ x),
      ← Finset.sum_erase_add Finset.univ (fun y => (D y).val) (Finset.mem_univ x),
      hsum, hx] at hD
  exact (not_le_of_gt hj) (Nat.le_of_add_le_add_left hD)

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

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro hAll hMiss V _ G _ u v
  dsimp only
  intro ht hn he hlo hcol hm hind hc5 hp hmlo hm3 hcompl hsmall hcap huv hord
    hbig hdu hmax hER hlight htriple hcycle hpairR hnot2 hr hfit c hci hca hbest hpatch
    htwo hl hadj hlow C₀ _ hcut
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let : Fintype R := Fintype.ofFinite _
  obtain ⟨C, hLower⟩ := least_coloring C₀
  let M (x : R) (j : Fin 3) := ∃ y : R, G.Adj x.1 y.1 ∧ C y = j
  by_cases hall : ∀ x j, j ≠ C x → M x j
  · exact hAll V G u v ht hn he hlo hcol hm hind hc5 hp hmlo hm3 hcompl hsmall hcap huv hord
      hbig hdu hmax hER hlight htriple hcycle hpairR hnot2 hr hfit c hci hca hbest hpatch
      htwo hl hadj hlow C hall hcut
  · push Not at hall
    obtain ⟨x, j, hne, hx⟩ := hall
    have hj : C x < j := lt_of_le_of_ne (le_of_not_gt (fun hj => hx (hLower x j hj))) hne.symm
    exact hMiss V G u v ht hn he hlo hcol hm hind hc5 hp hmlo hm3 hcompl hsmall hcap huv hord
      hbig hdu hmax hER hlight htriple hcycle hpairR hnot2 hr hfit c hci hca hbest hpatch
      htwo hl hadj hlow C (color_witness (hnot2 u v) C) hLower ⟨x, j, hj, hx⟩ hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
