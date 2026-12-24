import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1

/-!
Split by whether the remainder of a maximum degree-sum edge is bipartite.
The two nonedge union bounds give a degree bound within the remainder.
The fractional cut inequalities use the two endpoint neighborhoods and
refine them by the bipartition or by two further neighborhoods.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (fractional_sparse_half)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H1_R1

private lemma remainder_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (u v : V) (ht : G.CliqueFree 3) (huv : G.Adj u v)
    (hp : ∀ x y, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) :
    let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
    ∀ x ∈ R, (G.neighborSet x).ncard + (G.neighborSet x ∩ R).ncard < R.ncard := by
  classical
  let A := G.neighborSet u
  let B := G.neighborSet v
  let R := Set.univ \ (A ∪ B)
  intro _ x hx
  change x ∈ R at hx
  have hd : Disjoint A B := by
    refine Set.disjoint_left.mpr fun z hzA hzB => ?_
    exact ht {u, v, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hzA, hzB⟩)
  have hsize : R.ncard + (A.ncard + B.ncard) = Fintype.card V := by
    have h := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ (A ∪ B))
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_union_eq hd] at h
  let X := G.neighborSet x
  have hxu : ¬ G.Adj x u := fun h => hx.2 (Or.inl h.symm)
  have hxv : ¬ G.Adj x v := fun h => hx.2 (Or.inr h.symm)
  have ha : 2 * (X ∪ A).ncard < Fintype.card V := hp x u hxu
  have hb : 2 * (X ∪ B).ncard < Fintype.card V := hp x v hxv
  rw [← Set.ncard_sdiff_add_ncard X A (Set.toFinite X) (Set.toFinite A)] at ha
  rw [← Set.ncard_sdiff_add_ncard X B (Set.toFinite X) (Set.toFinite B)] at hb
  have hUnion : (X \ A) ∪ (X \ B) = X := by
    ext z
    constructor
    · rintro (hz | hz) <;> exact hz.1
    · intro hz
      by_cases hzA : z ∈ A
      · exact Or.inr ⟨hz, fun hzB => Set.disjoint_left.mp hd hzA hzB⟩
      · exact Or.inl ⟨hz, hzA⟩
  have hInter : (X \ A) ∩ (X \ B) = X ∩ R := by
    ext z
    simp only [R, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_union, true_and]
    tauto
  have hadd := Set.ncard_union_add_ncard_inter (X \ A) (X \ B)
  rw [hUnion, hInter] at hadd
  change X.ncard + (X ∩ R).ncard < R.ncard
  omega

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v a b c : V) (P : Set V) [DecidablePred (· ∈ P)],
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun X : Set V => (G.induce X).edgeSet.ncard
    let S := N u ∪ N v
    let R := Set.univ \ S
    let T := N a ∪ N b ∪ N c
    G.CliqueFree 3 → 12 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
    n*e ≤ 2*(∑ x, d x^2) →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 87*n < 500*d x) → (∃ x, 4*d x ≤ n) → G.Adj u v →
    (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ d x+d y ≤ d u+d v) →
    n ≤ 2*S.ncard → 20*S.ncard ≤ 11*n →
    249*n^2 < 22000*E R → 1000*E R < 43*n^2 → 2*S.ncard^2 < 25*E S →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2*T.ncard →
    2*T.ncard^2 < 25*E T →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard < R.ncard) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
      n+2*((N x ∩ R).ncard+(N y ∩ R).ncard) < 4*R.ncard) →
    P ⊆ R → G.IsIndepSet P → G.IsIndepSet (R \ P) →
    (∀ z : V, let p := fun x => (decide (G.Adj u x), decide (G.Adj v x),
            decide (x ∈ P), decide (G.Adj z x))
          ∀ w : Bool × Bool × Bool × Bool → ℚ, (∀ i, w i ∈ Set.Icc 0 1) →
          ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
          (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0)) →
        False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v a b c : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun X : Set V => (G.induce X).edgeSet.ncard
    let S := N u ∪ N v
    let R := Set.univ \ S
    let T := N a ∪ N b ∪ N c
    G.CliqueFree 3 → 12 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
    n*e ≤ 2*(∑ x, d x^2) →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 87*n < 500*d x) → (∃ x, 4*d x ≤ n) → G.Adj u v →
    (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ d x+d y ≤ d u+d v) →
    n ≤ 2*S.ncard → 20*S.ncard ≤ 11*n →
    249*n^2 < 22000*E R → 1000*E R < 43*n^2 → 2*S.ncard^2 < 25*E S →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2*T.ncard →
    2*T.ncard^2 < 25*E T →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard < R.ncard) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
      n+2*((N x ∩ R).ncard+(N y ∩ R).ncard) < 4*R.ncard) →
    ¬ (G.induce R).Colorable 2 →
    (∀ z t : V, let p := fun x => (decide (G.Adj u x), decide (G.Adj v x),
            decide (G.Adj z x), decide (G.Adj t x))
          ∀ w : Bool × Bool × Bool × Bool → ℚ, (∀ i, w i ∈ Set.Icc 0 1) →
          ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
          (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0)) →
        False


theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 V _ G u v a b c
  dsimp only
  intro htf hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin
    hheavy huv hmax hR hS hab hac hbc hT hDT hDS hC4 hsmall hRlo
  classical
  by_contra hno
  let n := Fintype.card V
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  have hlocal := remainder_bound G u v htf huv hpair
  have hsum (x y : V) (hxy : G.Adj x y) :=
    And.intro (hheavy x y hxy).1 (hmax x y hxy)
  have hinside (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ R) (hxy : G.Adj x y) :
      n + 2 * ((G.neighborSet x ∩ R).ncard + (G.neighborSet y ∩ R).ncard) < 4 * R.ncard := by
    have hx' : (G.neighborSet x).ncard + (G.neighborSet x ∩ R).ncard < R.ncard :=
      hlocal x hx
    have hy' : (G.neighborSet y).ncard + (G.neighborSet y ∩ R).ncard < R.ncard :=
      hlocal y hy
    have he : n ≤ 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) :=
      (hsum x y hxy).1
    omega
  have cut (w : V → ℚ) (hw : ∀ x, w x ∈ Set.Icc 0 1)
      (hmass : ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x) :
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0) := by
    by_contra! hcost
    exact hno (fractional_sparse_half G w hw hmass hcost)
  by_cases hbip : (G.induce R).Colorable 2
  · obtain ⟨col⟩ := hbip
    let P : Set V := {x | ∃ h : x ∈ R, col ⟨x, h⟩ = 0}
    have hsub : P ⊆ R := fun _ ⟨h, _⟩ => h
    have hp : G.IsIndepSet P := by
      rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩ _ hxy
      exact col.valid (show (G.induce R).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)
        (hx0.trans hy0.symm)
    have hc (x : V) (hx : x ∈ R \ P) : col ⟨x,hx.1⟩ = 1 := by
      have hne : col ⟨x,hx.1⟩ ≠ 0 := fun h => hx.2 ⟨hx.1,h⟩
      have hval : (col ⟨x,hx.1⟩).val < 2 := (col ⟨x,hx.1⟩).isLt
      apply Fin.ext
      change (col ⟨x,hx.1⟩).val = 1
      have hnonzero : (col ⟨x,hx.1⟩).val ≠ 0 := fun h => hne (Fin.ext h)
      omega
    have hq : G.IsIndepSet (R \ P) := by
      intro x hx y hy _ hxy
      exact col.valid (show (G.induce R).Adj ⟨x,hx.1⟩ ⟨y,hy.1⟩ from hxy)
        ((hc x hx).trans (hc y hy).symm)
    exact h1 V G u v a b c P htf hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub
      hcompl hdeg hmin huv hsum hS hsmall hRlo hR hDS hab hac hbc hT hDT hC4 hlocal hinside
      hsub hp hq (fun z w hw hm => cut _ (fun _ => hw _) hm)
  · exact h2 V G u v a b c htf hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub
      hcompl hdeg hmin huv hsum hS hsmall hRlo hR hDS hab hac hbc hT hDT hC4 hlocal hinside
      hbip (fun z t w hw hm => cut _ (fun _ => hw _) hm)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H1_R1
