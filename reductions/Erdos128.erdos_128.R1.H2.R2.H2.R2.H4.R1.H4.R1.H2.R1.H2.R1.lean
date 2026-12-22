import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1

/-!
Split at one eighth of the vertex count for the smallest class attainable
in a four-coloring. Each vertex of this class has a neighbor in every
other class, since otherwise it can be recolored and shrink the class.
The complement of the light edge's neighborhoods has more than half
the vertices and must have more than the target edge count.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (fractional_sparse_half)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1


private lemma minimal_color {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : G.Colorable 4) :
    ∃ (c : G.Coloring (Fin 4)) (i : Fin 4),
      (∀ (a : G.Coloring (Fin 4)) j, (c.colorClass i).ncard ≤ (a.colorClass j).ncard) ∧
      (∀ x, c x = i → ∀ j ≠ i, ∃ y, G.Adj x y ∧ c y = j) := by
  classical
  let P (k : ℕ) := ∃ (c : G.Coloring (Fin 4)) (i : Fin 4), (c.colorClass i).ncard = k
  have hex : ∃ k, P k := by
    obtain ⟨c⟩ := h
    exact ⟨_, c, 0, rfl⟩
  obtain ⟨c, i, hi⟩ := Nat.find_spec hex
  have hmin (a : G.Coloring (Fin 4)) (j : Fin 4) :
      (c.colorClass i).ncard ≤ (a.colorClass j).ncard := by
    rw [hi]
    exact Nat.find_min' hex ⟨a, j, rfl⟩
  refine ⟨c, i, hmin, ?_⟩
  intro x hx j hji
  by_contra! hmiss
  let a : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk
    (fun y => if y = x then j else c y) (by
      intro y z hyz
      by_cases hy : y = x
      · subst y
        simpa [hyz.ne.symm] using (hmiss z hyz).symm
      · by_cases hz : z = x
        · subst z
          simpa [hy] using hmiss y hyz.symm
        · simpa [hy, hz] using c.valid hyz)
  have hclass : a.colorClass i = c.colorClass i \ {x} := by
    ext y
    change (if y = x then j else c y) = i ↔ c y = i ∧ y ≠ x
    by_cases hy : y = x <;> simp [hy, hji]
  have hlt : (a.colorClass i).ncard < (c.colorClass i).ncard := by
    rw [hclass]
    exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr (show x ∈ c.colorClass i from hx))
  exact (not_lt_of_ge (hmin a i)) hlt

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v s t : V)
    (c : G.Coloring (Fin 4)) (i : Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let C := fun j => (c.colorClass j).ncard
    G.CliqueFree 3 → 12 ≤ n → n^2 < 9*e → 8*e ≤ n^2 → ¬ G.Colorable 3 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 125*(d x+d y) < 89*n) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    250*E R < 11*n^2 → ¬(G.induce R).Colorable 1 →
    (let q := E (N u ∪ N v)
     n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
    G.Adj s t → 2*(d s+d t) < n →
    (∀ x y, G.Adj x y → 2*(d x+d y) < n → n^2 < 50*E (Set.univ \ (N x ∪ N y))) →
    (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (21 ≤ n → ∃ a b p q, a ≠ p ∧ b ≠ q ∧ G.Adj a b ∧ G.Adj b p ∧ G.Adj p q ∧ G.Adj q a) →
    (∀ (a : G.Coloring (Fin 4)) j, C i ≤ (a.colorClass j).ncard) →
    (∀ x, c x = i → ∀ j ≠ i, ∃ y, G.Adj x y ∧ c y = j) →
    8*C i ≤ n →
    (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v s t : V)
    (c : G.Coloring (Fin 4)) (i : Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let C := fun j => (c.colorClass j).ncard
    G.CliqueFree 3 → 12 ≤ n → n^2 < 9*e → 8*e ≤ n^2 → ¬ G.Colorable 3 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 125*(d x+d y) < 89*n) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    250*E R < 11*n^2 → ¬(G.induce R).Colorable 1 →
    (let q := E (N u ∪ N v)
     n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
    G.Adj s t → 2*(d s+d t) < n →
    (∀ x y, G.Adj x y → 2*(d x+d y) < n → n^2 < 50*E (Set.univ \ (N x ∪ N y))) →
    (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (21 ≤ n → ∃ a b p q, a ≠ p ∧ b ≠ q ∧ G.Adj a b ∧ G.Adj b p ∧ G.Adj p q ∧ G.Adj q a) →
    (∀ (a : G.Coloring (Fin 4)) j, C i ≤ (a.colorClass j).ncard) →
    (∀ x, c x = i → ∀ j ≠ i, ∃ y, G.Adj x y ∧ c y = j) →
    n < 8*C i →
    (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) → False


theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1.H2 := by
  classical
  intro h1 h2 V _ G
  dsimp only
  intro htf hn helo hehi hm ha h3 h4 h5 hpair hq hc hcomp hlo hcap hheavy hlight htri hcycle
  obtain ⟨u, v, huv, huvle, hmass, hdu, hmax, hR, hcuts, hR1⟩ := hheavy
  obtain ⟨s, t, hst, hstlo⟩ := hlight
  obtain ⟨c, i, hmin, hsat⟩ := minimal_color G h4
  by_contra! hno
  have hlightR (x y : V) (hxy : G.Adj x y)
      (hl : 2*((G.neighborSet x).ncard+(G.neighborSet y).ncard) < Fintype.card V) :
      Fintype.card V^2 <
      50*(G.induce (Set.univ \ (G.neighborSet x ∪ G.neighborSet y))).edgeSet.ncard := by
    have hdis : Disjoint (G.neighborSet x) (G.neighborSet y) := by
      refine Set.disjoint_left.mpr ?_
      intro z hx hy
      exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three
        htf hx.symm hxy hy.symm
    have hunion := Set.ncard_union_eq hdis
    have hsum := Set.ncard_add_ncard_compl (G.neighborSet x ∪ G.neighborSet y)
    rw [Nat.card_eq_fintype_card, hunion] at hsum
    apply hno
    rw [← Set.compl_eq_univ_sdiff]
    omega
  have hset (S : Set V) (hS : Fintype.card V ≤ 2*S.ncard+1) :
      Fintype.card V^2/50 < (G.induce S).edgeSet.ncard := by
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [mul_comm] using hno S hS)
  have hweights (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hsize : ((Fintype.card V/2 : ℕ) : ℚ) ≤ ∑ x, w x) :
      (Fintype.card V : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0 := by
    by_contra! hcost
    obtain ⟨S, hS, hE⟩ := fractional_sparse_half G w hw hsize hcost
    exact (not_lt_of_ge hE) (hno S hS)
  by_cases hs : 8*(c.colorClass i).ncard ≤ Fintype.card V
  · exact h1 V G u v s t c i htf hn helo hehi h3 hm ha h5 hpair hq hc hcomp hlo hcap
      huv huvle hmass hdu hmax hR hR1 hcuts hst hstlo hlightR htri hcycle hmin hsat hs hset hweights
  · exact h2 V G u v s t c i htf hn helo hehi h3 hm ha h5 hpair hq hc hcomp hlo hcap
      huv huvle hmass hdu hmax hR hR1 hcuts hst hstlo hlightR htri hcycle hmin hsat
      (Nat.lt_of_not_ge hs) hset hweights

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1
