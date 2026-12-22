import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1

/-!
Split by whether the vertices outside the neighborhoods of the maximum
degree-sum edge induce an independent set. In both branches the nonedge
neighborhood bounds give a pointwise bound on degrees in the remainder.
The fractional half tests retain the color and adjacency to four vertices.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (fractional_sparse_half)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H3_R1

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
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V).ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 25*e < 4*n^2 →
    C 2 ≤ C 1 → C 1 ≤ C 0 → n < 5*C 2 → 3*n < 10*C 1 →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    (∀ x, 23*n < 200*d x) → (∃ x, 1000*d x < 313*n) →
    G.Adj u v → c u = 1 → c v = 2 → 500*(d u+d v) < 361*n →
    (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ d x+d y ≤ d u+d v) →
    n*e ≤ 2*(∑ x, d x^2) → 10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    1000*E R < 43*n^2 →
    (∃ a b z, ¬ G.Adj a b ∧ ¬ G.Adj a z ∧ ¬ G.Adj b z ∧
      n ≤ 2*(N a ∪ N b ∪ N z).ncard) →
    (16 ≤ n → ∃ a b z t, a ≠ z ∧ b ≠ t ∧ G.Adj a b ∧ G.Adj b z ∧ G.Adj z t ∧ G.Adj t a) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard < R.ncard) →
    G.IsIndepSet R →
    (∀ a b, let p := fun x => (c x, decide (G.Adj u x), decide (G.Adj v x),
        decide (G.Adj a x), decide (G.Adj b x))
      ∀ w : Fin 3 × Bool × Bool × Bool × Bool → ℚ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0)) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V).ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 25*e < 4*n^2 →
    C 2 ≤ C 1 → C 1 ≤ C 0 → n < 5*C 2 → 3*n < 10*C 1 →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    (∀ x, 23*n < 200*d x) → (∃ x, 1000*d x < 313*n) →
    G.Adj u v → c u = 1 → c v = 2 → 500*(d u+d v) < 361*n →
    (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ d x+d y ≤ d u+d v) →
    n*e ≤ 2*(∑ x, d x^2) → 10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    1000*E R < 43*n^2 →
    (∃ a b z, ¬ G.Adj a b ∧ ¬ G.Adj a z ∧ ¬ G.Adj b z ∧
      n ≤ 2*(N a ∪ N b ∪ N z).ncard) →
    (16 ≤ n → ∃ a b z t, a ≠ z ∧ b ≠ t ∧ G.Adj a b ∧ G.Adj b z ∧ G.Adj z t ∧ G.Adj t a) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard < R.ncard) →
    (∃ x ∈ R, ∃ y ∈ R, G.Adj x y) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
      n+2*((N x ∩ R).ncard+(N y ∩ R).ncard) < 4*R.ncard) →
    (∀ a b, let p := fun x => (c x, decide (G.Adj u x), decide (G.Adj v x),
        decide (G.Adj a x), decide (G.Adj b x))
      ∀ w : Fin 3 × Bool × Bool × Bool × Bool → ℚ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0)) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 V _ _ G _ c u v
  dsimp only
  intro htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair
    hdeg hmin hsum hD hquad hcub hmom hcomp huv hu hv hmax hR htriple hC4 _
  classical
  by_contra hno
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  have hlocal := remainder_bound G u v htf huv hpair
  have hsum' (x y : V) (hxy : G.Adj x y) :
      Fintype.card V ≤ 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
      (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
        (G.neighborSet u).ncard + (G.neighborSet v).ncard :=
    ⟨(hsum x y hxy).1, hmax x y hxy⟩
  have hcut (a b : V) :
      let p := fun x => (c x, decide (G.Adj u x), decide (G.Adj v x),
        decide (G.Adj a x), decide (G.Adj b x))
      ∀ w : Fin 3 × Bool × Bool × Bool × Bool → ℚ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (Fintype.card V : ℚ)^2 <
        25*(∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) := by
    dsimp only
    intro w hw hmass
    by_contra! hcost
    exact hno (fractional_sparse_half G _ (fun x => hw _) hmass hcost)
  by_cases hi : G.IsIndepSet R
  · exact hno (h1 V G c u v htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin
      huv hu hv (hsum u v huv).2 hsum' hD hquad hcub hmom hcomp hR htriple hC4 hlocal hi hcut)
  · have hinside (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ R) (hxy : G.Adj x y) :
        Fintype.card V + 2 * ((G.neighborSet x ∩ R).ncard + (G.neighborSet y ∩ R).ncard)
          < 4 * R.ncard := by
      have hleft := hlocal x hx
      have hright := hlocal y hy
      have hsumxy := (hsum x y hxy).1
      change (G.neighborSet x).ncard + (G.neighborSet x ∩ R).ncard < R.ncard at hleft
      change (G.neighborSet y).ncard + (G.neighborSet y ∩ R).ncard < R.ncard at hright
      omega
    have he : ∃ x ∈ R, ∃ y ∈ R, G.Adj x y := by
      by_contra! hf
      apply hi
      intro x hx y hy _
      exact hf x hx y hy
    exact hno (h2 V G c u v htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin
      huv hu hv (hsum u v huv).2 hsum' hD hquad hcub hmom hcomp hR htriple hC4 hlocal he hinside hcut)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H3_R1
