import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H3_R1

/-!
Split by the coloring of the remainder and of the whole graph.
The two nonedge union bounds constrain the degrees inside the remainder.
Exact fractional rounding lets all three cases use mass at least the integer half.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (fractional_sparse_half)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1

private lemma remainder_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (u v : V) (ht : G.CliqueFree 3) (huv : G.Adj u v)
    (hp : ∀ x y, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) :
    let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
    ∀ x ∈ R, (G.neighborSet x).ncard + (G.neighborSet x ∩ R).ncard + Fintype.card V ≤
      R.ncard + 2 * ((Fintype.card V - 1) / 2) := by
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
  change X.ncard + (X ∩ R).ncard + Fintype.card V ≤
    R.ncard + 2 * ((Fintype.card V - 1) / 2)
  omega

private lemma color_with_independent_set {V : Type} (G : SimpleGraph V)
    (A : Set V) (hA : G.IsIndepSet A) {k : ℕ}
    (hc : (G.induce (Set.univ \ A)).Colorable k) : G.Colorable (k + 1) := by
  classical
  obtain ⟨col⟩ := hc
  let f (x : V) : Fin (k + 1) :=
    if hx : x ∈ A then 0 else (col ⟨x, Set.mem_univ x, hx⟩).succ
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro x y hxy heq
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · exact hA hx hy (G.ne_of_adj hxy) hxy
  · have he : (0 : Fin (k + 1)) = (col ⟨y, Set.mem_univ y, hy⟩).succ := by
      simpa only [f, dif_pos hx, dif_neg hy] using heq
    exact Fin.succ_ne_zero _ he.symm
  · have he : (col ⟨x, Set.mem_univ x, hx⟩).succ = (0 : Fin (k + 1)) := by
      simpa only [f, dif_neg hx, dif_pos hy] using heq
    exact Fin.succ_ne_zero _ he
  · have he : col ⟨x, Set.mem_univ x, hx⟩ = col ⟨y, Set.mem_univ y, hy⟩ := by
      simpa [f, hx, hy] using heq
    have hadj : (G.induce (Set.univ \ A)).Adj
        ⟨x, Set.mem_univ x, hx⟩ ⟨y, Set.mem_univ y, hy⟩ := hxy
    exact col.valid hadj he

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v a b c : V) (P : Set V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun X : Set V => (G.induce X).edgeSet.ncard
    let S := N u ∪ N v
    let R := Set.univ \ S
    let T := N a ∪ N b ∪ N c
    let r := R.ncard
    let k := (n-1)/2
    let q := fun x => (N x ∩ R).ncard
    G.CliqueFree 3 → 12 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
    n*e ≤ 2*(∑ x, d x^2) →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 87*n < 500*d x) → (∃ x, 4*d x ≤ n) →
    G.Adj u v → (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ d x+d y ≤ d u+d v) →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2*T.ncard →
    2*T.ncard^2 < 25*E T → 2*S.ncard^2 < 25*E S →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    3*n < 5*S.ncard → 3*S.ncard ≤ 2*n → 200*E S < 9*n^2 →
    2*n^2+75*E R < 25*r^2 → 75*E R < 2*n^2 →
    9*n < 40*d u → 9*n < 40*d v →
    (∀ x ∈ R, d x+q x+n ≤ r+2*k) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → 5*n+2*(q x+q y) ≤ 4*r+8*k) →
    P ⊆ R → G.IsIndepSet P → G.IsIndepSet (R \ P) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v a b c : V) (_col : G.Coloring (Fin 4)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun X : Set V => (G.induce X).edgeSet.ncard
    let S := N u ∪ N v
    let R := Set.univ \ S
    let T := N a ∪ N b ∪ N c
    let r := R.ncard
    let k := (n-1)/2
    let q := fun x => (N x ∩ R).ncard
    G.CliqueFree 3 → 12 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
    n*e ≤ 2*(∑ x, d x^2) →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 87*n < 500*d x) → (∃ x, 4*d x ≤ n) →
    G.Adj u v → (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ d x+d y ≤ d u+d v) →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2*T.ncard →
    2*T.ncard^2 < 25*E T → 2*S.ncard^2 < 25*E S →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    3*n < 5*S.ncard → 3*S.ncard ≤ 2*n → 200*E S < 9*n^2 →
    2*n^2+75*E R < 25*r^2 → 75*E R < 2*n^2 →
    9*n < 40*d u → 9*n < 40*d v →
    (∀ x ∈ R, d x+q x+n ≤ r+2*k) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → 5*n+2*(q x+q y) ≤ 4*r+8*k) →
    ¬ (G.induce R).Colorable 2 →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    False

def H3 : Prop :=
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
    let r := R.ncard
    let k := (n-1)/2
    let q := fun x => (N x ∩ R).ncard
    G.CliqueFree 3 → 12 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
    n*e ≤ 2*(∑ x, d x^2) →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 87*n < 500*d x) → (∃ x, 4*d x ≤ n) →
    G.Adj u v → (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ d x+d y ≤ d u+d v) →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2*T.ncard →
    2*T.ncard^2 < 25*E T → 2*S.ncard^2 < 25*E S →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    3*n < 5*S.ncard → 3*S.ncard ≤ 2*n → 200*E S < 9*n^2 →
    2*n^2+75*E R < 25*r^2 → 75*E R < 2*n^2 →
    9*n < 40*d u → 9*n < 40*d v →
    (∀ x ∈ R, d x+q x+n ≤ r+2*k) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → 5*n+2*(q x+q y) ≤ 4*r+8*k) →
    ¬ G.Colorable 4 → (∀ z, ¬ (G.induce (Set.univ \ N z)).Colorable 3) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 V _ G _ u v a b c
  dsimp only
  intro htf hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin
    hheavy huv hmax hab hac hbc hT hDT hDS hC4 hSlo _ hES hER hShi hERhi _
  classical
  by_contra hno
  let n := Fintype.card V
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  have hsum (x y : V) (hxy : G.Adj x y) :=
    And.intro (hheavy x y hxy).1 (hmax x y hxy)
  have hdis : Disjoint (N u) (N v) := by
    refine Set.disjoint_left.mpr fun z hzU hzV => ?_
    exact htf {u, v, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hzU, hzV⟩)
  have hsize : (N u ∪ N v).ncard = (N u).ncard + (N v).ncard :=
    Set.ncard_union_eq hdis
  have hu : 9*n < 40*(N u).ncard := by
    have hv := hind (N v) (G.isIndepSet_neighborSet_of_triangleFree htf v)
    change 3*n < 5*(N u ∪ N v).ncard at hSlo
    change 8*(N v).ncard < 3*n at hv
    omega
  have hv : 9*n < 40*(N v).ncard := by
    have hu' := hind (N u) (G.isIndepSet_neighborSet_of_triangleFree htf u)
    change 3*n < 5*(N u ∪ N v).ncard at hSlo
    change 8*(N u).ncard < 3*n at hu'
    omega
  have hlocal := remainder_bound G u v htf huv hpair
  have hinside (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ R) (hxy : G.Adj x y) :
      5*n+2*((N x ∩ R).ncard+(N y ∩ R).ncard) ≤ 4*R.ncard+8*((n-1)/2) := by
    have hx' : (N x).ncard + (N x ∩ R).ncard + n ≤ R.ncard+2*((n-1)/2) := hlocal x hx
    have hy' : (N y).ncard + (N y ∩ R).ncard + n ≤ R.ncard+2*((n-1)/2) := hlocal y hy
    have he : n ≤ 2*((N x).ncard+(N y).ncard) := (hsum x y hxy).1
    omega
  have cut (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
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
    have hq (x : V) (hx : x ∈ R \ P) : col ⟨x,hx.1⟩ = 1 := by
      have hne : col ⟨x,hx.1⟩ ≠ 0 := fun h => hx.2 ⟨hx.1,h⟩
      have hval := (col ⟨x,hx.1⟩).isLt
      have hnonzero : (col ⟨x,hx.1⟩).val ≠ 0 := fun h => hne (Fin.ext h)
      apply Fin.ext
      change (col ⟨x,hx.1⟩).val = 1
      omega
    have hindQ : G.IsIndepSet (R \ P) := by
      intro x hx y hy _ hxy
      exact col.valid (show (G.induce R).Adj ⟨x,hx.1⟩ ⟨y,hy.1⟩ from hxy)
        ((hq x hx).trans (hq y hy).symm)
    exact h1 V G u v a b c P htf hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub
      hcompl hdeg hmin huv hsum hab hac hbc hT hDT hDS hC4 hSlo hShi hES hER hERhi
      hu hv hlocal hinside hsub hp hindQ cut
  · by_cases h4 : G.Colorable 4
    · obtain ⟨col⟩ := h4
      exact h2 V G u v a b c col htf hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub
        hcompl hdeg hmin huv hsum hab hac hbc hT hDT hDS hC4 hSlo hShi hES hER hERhi
        hu hv hlocal hinside hbip cut
    · have hc (z : V) : ¬ (G.induce (Set.univ \ N z)).Colorable 3 := by
        intro hz
        exact h4 (color_with_independent_set G (N z) (G.isIndepSet_neighborSet_of_triangleFree htf z) hz)
      exact h3 V G u v a b c htf hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub
        hcompl hdeg hmin huv hsum hab hac hbc hT hDT hDS hC4 hSlo hShi hES hER hERhi
        hu hv hlocal hinside h4 hc cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
