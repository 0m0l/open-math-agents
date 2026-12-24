import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1
import Mathlib

/-!
# Dirac's edge bound for vertex-6-critical graphs

G. A. Dirac proved the density bound in *A theorem of R. L. Brooks and a
conjecture of H. Hadwiger*, Proceedings of the London Mathematical Society
7 (1957), 161–195. This formalization follows Hudson V. Kronk and John
Mitchem, *On Dirac's generalization of Brooks' theorem*, Canadian Journal
of Mathematics 24 (1972), 805–807, doi:10.4153/CJM-1972-078-3.
Julian Ibarz registered this step and proved the minimum-degree lemma
used here in the parent reduction.

The Lean argument uses the registered vertex-deletion hypotheses directly.
It characterizes the entire low-color component by its distance layers.
For the last degree count, each remaining low color is assigned to a
vertex of the chosen impure color.

Formalization by bdolan02 with Codex.
-/

namespace DiracBridge

open Finset SimpleGraph
open OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem few_high_vertices (order : 7 ≤ Fintype.card V) (hnc : ¬ G.Colorable 5)
    (crit : ∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5)
    (small : 2 * G.edgeFinset.card < 5 * Fintype.card V + 3) :
    (∑ v, (G.degree v - 5)) ≤ 2 ∧ (univ.filter (fun v => 6 ≤ G.degree v)).card ≤ 2 ∧
    ∃ v, G.degree v = 5 := by
  classical
  have lower := min_degree_ge_five G hnc crit
  have total : ∑ v, G.degree v = 5 * Fintype.card V + ∑ v, (G.degree v - 5) := by
    calc
      ∑ v, G.degree v = ∑ v, (5 + (G.degree v - 5)) := by
        apply sum_congr rfl
        intro v _
        have := lower v
        omega
      _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  have excess : (∑ v, (G.degree v - 5)) ≤ 2 := by
    rw [G.sum_degrees_eq_twice_card_edges] at total
    omega
  let high := univ.filter (fun v => 6 ≤ G.degree v)
  have few : high.card ≤ 2 := by
    calc
      high.card = ∑ _v ∈ high, 1 := by simp
      _ ≤ ∑ v ∈ high, (G.degree v - 5) := by
        apply sum_le_sum
        intro v hv
        have h := (mem_filter.mp hv).2
        omega
      _ ≤ ∑ v, (G.degree v - 5) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ ≤ 2 := excess
  refine ⟨excess, few, ?_⟩
  by_contra! none
  have allHigh : high = univ := by
    apply eq_univ_of_forall
    intro v
    have h := lower v
    exact mem_filter.mpr ⟨mem_univ _, by specialize none v; omega⟩
  rw [allHigh, card_univ] at few
  omega

abbrev Deleted (v : V) := {u : V // u ≠ v}

def remainingVertex (v : V) (u : G.neighborSet v) : Deleted v :=
  ⟨u.1, (G.ne_of_adj u.2).symm⟩

def neighborColor (v : V) (f : (G.induce {u : V | u ≠ v}).Coloring (Fin 5))
    (u : G.neighborSet v) : Fin 5 := f (remainingVertex G v u)

theorem neighbor_colors_bijective (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {u : V | u ≠ v}).Coloring (Fin 5)) :
    Function.Bijective (neighborColor G v f) := by
  classical
  apply (Fintype.bijective_iff_surjective_and_card _).2
  refine ⟨?_, by rw [G.card_neighborSet_eq_degree, deg, Fintype.card_fin]⟩
  intro i
  by_contra missing
  apply hnc
  refine ⟨Coloring.mk (fun u => if hu : u = v then i else f ⟨u, hu⟩) ?_⟩
  intro a b hab
  by_cases ha : a = v <;> by_cases hb : b = v
  · exact (hab.ne (ha.trans hb.symm)).elim
  · subst a
    simp only [dif_pos, dif_neg hb]
    intro eq
    exact missing ⟨⟨b, hab⟩, eq.symm⟩
  · subst b
    simp only [dif_neg ha, dif_pos]
    intro eq
    exact missing ⟨⟨a, hab.symm⟩, eq⟩
  · simp only [dif_neg ha, dif_neg hb]
    exact f.valid hab


section Kempe

variable {W : Type*} {J : SimpleGraph W}

def twoColorGraph (f : J.Coloring (Fin 5)) (i j : Fin 5) : SimpleGraph W where
  Adj a b := J.Adj a b ∧ (f a = i ∨ f a = j) ∧ (f b = i ∨ f b = j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private lemma swap_pair {i j x y : Fin 5} (ne : x ≠ y) (eq : Equiv.swap i j x = y) :
    (x = i ∨ x = j) ∧ (y = i ∨ y = j) := by
  by_cases hi : x = i
  · subst x
    exact ⟨Or.inl rfl, Or.inr (eq.symm.trans (Equiv.swap_apply_left _ _))⟩
  by_cases hj : x = j
  · subst x
    exact ⟨Or.inr rfl, Or.inl (eq.symm.trans (Equiv.swap_apply_right _ _))⟩
  exact (ne ((Equiv.swap_apply_of_ne_of_ne hi hj).symm.trans eq)).elim

/-- Interchange two colors on the component of a specified vertex. -/
noncomputable def changeComponent (f : J.Coloring (Fin 5)) (i j : Fin 5) (root : W) :
    J.Coloring (Fin 5) := by
  classical
  let K := twoColorGraph f i j
  refine Coloring.mk (fun w => if K.Reachable root w then Equiv.swap i j (f w) else f w) ?_
  intro a b edge
  by_cases ha : K.Reachable root a <;> by_cases hb : K.Reachable root b
  · simp only [if_pos ha, if_pos hb]
    exact fun eq => f.valid edge ((Equiv.swap i j).injective eq)
  · simp only [if_pos ha, if_neg hb]
    intro eq
    have pair := swap_pair (f.valid edge) eq
    have adj : K.Adj a b := ⟨edge, pair.1, pair.2⟩
    exact hb (ha.trans adj.reachable)
  · simp only [if_neg ha, if_pos hb]
    intro eq
    have pair := swap_pair (f.valid edge.symm) eq.symm
    have adj : K.Adj b a := ⟨edge.symm, pair.1, pair.2⟩
    exact ha (hb.trans adj.reachable)
  · simpa only [if_neg ha, if_neg hb] using f.valid edge

private lemma changeComponent_inside (f : J.Coloring (Fin 5)) (i j : Fin 5) (x w : W)
    (h : (twoColorGraph f i j).Reachable x w) :
    changeComponent f i j x w = Equiv.swap i j (f w) := by
  classical
  simp [changeComponent, Coloring.mk, h]

private lemma changeComponent_outside (f : J.Coloring (Fin 5)) (i j : Fin 5) (x w : W)
    (h : ¬ (twoColorGraph f i j).Reachable x w) : changeComponent f i j x w = f w := by
  classical
  simp [changeComponent, Coloring.mk, h]

/-- The two neighbors of a degree-five vertex in a critical graph are linked
by a path using only their two colors in the vertex-deleted graph. -/
theorem two_color_neighbor_path (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {u : V | u ≠ v}).Coloring (Fin 5)) (a b : G.neighborSet v) :
    (twoColorGraph f (neighborColor G v f a) (neighborColor G v f b)).Reachable
      (remainingVertex G v a) (remainingVertex G v b) := by
  classical
  let x := remainingVertex G v a
  let y := remainingVertex G v b
  let i := f x
  let j := f y
  let K := twoColorGraph f i j
  change K.Reachable x y
  by_contra separate
  let g := changeComponent f i j x
  have collision : neighborColor G v g a = neighborColor G v g b := by
    change changeComponent f i j x x = changeComponent f i j x y
    rw [changeComponent_inside f i j x x (Reachable.refl _),
      changeComponent_outside f i j x y separate]
    exact Equiv.swap_apply_left i j
  have ab : a = b := (neighbor_colors_bijective G v deg hnc g).1 collision
  have xy : x = y := congrArg (remainingVertex G v) ab
  apply separate
  simpa only [← xy] using (Reachable.refl x : K.Reachable x x)

/-- At least three of the five color classes contain only vertices of degree five. -/
theorem three_low_colors (order : 7 ≤ Fintype.card V) (hnc : ¬ G.Colorable 5)
    (crit : ∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5)
    (small : 2 * G.edgeFinset.card < 5 * Fintype.card V + 3) (v : V)
    (f : (G.induce {u : V | u ≠ v}).Coloring (Fin 5)) :
    ∃ colors : Finset (Fin 5), 3 ≤ colors.card ∧
      ∀ w : Deleted v, f w ∈ colors → G.degree w.1 = 5 := by
  classical
  let high := univ.filter (fun w => 6 ≤ G.degree w)
  let extend (w : V) : Fin 5 := if h : w = v then 0 else f ⟨w, h⟩
  let used := high.image extend
  have hh : high.card ≤ 2 := (few_high_vertices G order hnc crit small).2.1
  have hu : used.card ≤ 2 := card_image_le.trans hh
  refine ⟨univ \ used, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ used), card_univ, Fintype.card_fin]
    omega
  · intro w hw
    have lower := min_degree_ge_five G hnc crit w.1
    by_contra wrong
    apply (mem_sdiff.mp hw).2
    apply mem_image.mpr
    refine ⟨w.1, mem_filter.mpr ⟨mem_univ _, by omega⟩, ?_⟩
    simp [extend, w.2]


theorem neighbor_sees_other_color (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {u : V | u ≠ v}).Coloring (Fin 5)) (a : G.neighborSet v)
    (j : Fin 5) (other : neighborColor G v f a ≠ j) :
    ∃ z : Deleted v, G.Adj a.1 z.1 ∧ f z = j := by
  obtain ⟨b, hb⟩ := (neighbor_colors_bijective G v deg hnc f).2 j
  obtain ⟨walk⟩ := two_color_neighbor_path G v deg hnc f a b
  have xy : remainingVertex G v a ≠ remainingVertex G v b := by
    intro h
    exact other ((congrArg f h).trans hb)
  obtain ⟨z, edge, _, _⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne xy walk
  refine ⟨z, edge.1, ?_⟩
  rcases edge.2.2 with hi | hj
  · exact (f.valid edge.1 hi.symm).elim
  · exact hj.trans hb

/-- Around a degree-five neighbor, the deleted vertex can stand for the
neighbor's own color. The other four neighbors then realize the other four
colors exactly once. -/
theorem low_neighbor_palette (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {u : V | u ≠ v}).Coloring (Fin 5)) (a : G.neighborSet v)
    (low : G.degree a.1 = 5) :
    Function.Bijective (fun z : G.neighborSet a.1 =>
      if h : z.1 = v then neighborColor G v f a else f ⟨z.1, h⟩) := by
  classical
  apply (Fintype.bijective_iff_surjective_and_card _).2
  refine ⟨?_, by rw [G.card_neighborSet_eq_degree, low, Fintype.card_fin]⟩
  intro j
  by_cases hj : neighborColor G v f a = j
  · refine ⟨⟨v, (show G.Adj v a.1 from a.2).symm⟩, ?_⟩
    simpa only [dif_pos] using hj
  · obtain ⟨z, haz, hz⟩ := neighbor_sees_other_color G v deg hnc f a j hj
    obtain ⟨w, hw⟩ := z
    refine ⟨⟨w, haz⟩, ?_⟩
    change (if h : w = v then neighborColor G v f a else f ⟨w, h⟩) = j
    rw [dif_neg hw]
    exact hz


/-- If three neighbors have the same color at a vertex of degree at most five,
that vertex can take a third color while every other vertex keeps its color. -/
theorem recolor_branch {A : Type*} [Fintype A] [DecidableEq A] (J : SimpleGraph A)
    [DecidableRel J.Adj] (f : J.Coloring (Fin 5)) (u : A) (j : Fin 5)
    (degree : J.degree u ≤ 5)
    (branch : 3 ≤ ((J.neighborFinset u).filter (fun z => f z = j)).card) :
    ∃ g : J.Coloring (Fin 5), g u ≠ f u ∧ g u ≠ j ∧ ∀ z, z ≠ u → g z = f z := by
  classical
  let rest := (J.neighborFinset u).filter (fun z => ¬ f z = j)
  have split := card_filter_add_card_filter_not (s := J.neighborFinset u) (p := fun z => f z = j)
  rw [J.card_neighborFinset_eq_degree] at split
  have r : rest.card ≤ 2 := by dsimp [rest]; omega
  let used := insert (f u) (insert j (rest.image f))
  have small : used.card ≤ 4 := by
    have h₁ := card_insert_le (f u) (insert j (rest.image f))
    have h₂ := card_insert_le j (rest.image f)
    have h₃ : (rest.image f).card ≤ rest.card := card_image_le
    dsimp [used]
    omega
  have ext : (univ \ used).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, hk⟩ := ext
  have hkn := (mem_sdiff.mp hk).2
  have hd : k ≠ f u ∧ k ≠ j ∧ k ∉ rest.image f := by
    simpa [used] using hkn
  have absent {z : A} (adj : J.Adj u z) : f z ≠ k := by
    intro eq
    apply hd.2.2
    exact mem_image.mpr ⟨z, mem_filter.mpr ⟨(J.mem_neighborFinset u z).mpr adj,
      fun h => hd.2.1 (eq.symm.trans h)⟩, eq⟩
  let g : J.Coloring (Fin 5) := Coloring.mk (fun z => if z = u then k else f z) (by
    intro z w edge
    by_cases hz : z = u <;> by_cases hw : w = u
    · exact (edge.ne (hz.trans hw.symm)).elim
    · subst z
      simpa [hw] using (absent edge).symm
    · subst w
      simpa [hz] using absent edge.symm
    · simpa only [if_neg hz, if_neg hw] using f.valid edge)
  refine ⟨g, ?_, ?_, ?_⟩
  · simpa [g, Coloring.mk] using hd.1
  · simpa [g, Coloring.mk] using hd.2.1
  · intro z hz
    simp [g, Coloring.mk, hz]

private lemma twoColor_after_recolor_le {A : Type*} {J : SimpleGraph A}
    (f g : J.Coloring (Fin 5)) (i j : Fin 5) (u : A)
    (hi : g u ≠ i) (hj : g u ≠ j) (keep : ∀ z, z ≠ u → g z = f z) :
    twoColorGraph g i j ≤ (twoColorGraph f i j).deleteIncidenceSet u := by
  intro x y adj
  obtain ⟨edge, hx, hy⟩ := adj
  have away {z : A} (h : g z = i ∨ g z = j) : z ≠ u := by
    rintro rfl
    exact h.elim hi hj
  have xn := away hx
  have yn := away hy
  apply deleteIncidenceSet_adj.mpr
  refine ⟨⟨edge, ?_, ?_⟩, xn, yn⟩
  · rwa [← keep x xn]
  · rwa [← keep y yn]

/-- A two-color chain between neighbors can avoid an interior vertex of the
first color if it has degree at most five and three neighbors of the second color. -/
theorem two_color_path_avoids_branch (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {u : V | u ≠ v}).Coloring (Fin 5)) (a b : G.neighborSet v)
    (u : Deleted v) (au : remainingVertex G v a ≠ u) (bu : remainingVertex G v b ≠ u)
    (color : f u = neighborColor G v f a) (degree : (G.induce {z : V | z ≠ v}).degree u ≤ 5)
    (branch : 3 ≤ (((G.induce {z : V | z ≠ v}).neighborFinset u).filter
      (fun z => f z = neighborColor G v f b)).card) :
    ((twoColorGraph f (neighborColor G v f a) (neighborColor G v f b)).deleteIncidenceSet u).Reachable
      (remainingVertex G v a) (remainingVertex G v b) := by
  obtain ⟨g, hi, hj, keep⟩ := recolor_branch _ f u (neighborColor G v f b) degree branch
  have path := two_color_neighbor_path G v deg hnc g a b
  have ga : neighborColor G v g a = neighborColor G v f a := keep _ au
  have gb : neighborColor G v g b = neighborColor G v f b := keep _ bu
  rw [ga, gb] at path
  rw [color] at hi
  exact Reachable.mono (twoColor_after_recolor_le f g _ _ u hi hj keep) path

/-- A degree-five neighbor of the deleted vertex is an endpoint of its
two-color component. -/
theorem low_endpoint_unique (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {u : V | u ≠ v}).Coloring (Fin 5)) (a : G.neighborSet v)
    (low : G.degree a.1 = 5) (j : Fin 5) (other : neighborColor G v f a ≠ j) :
    ∃! z : Deleted v, (twoColorGraph f (neighborColor G v f a) j).Adj (remainingVertex G v a) z := by
  obtain ⟨⟨z, zn⟩, haz, hz⟩ := neighbor_sees_other_color G v deg hnc f a j other
  refine ⟨⟨z, zn⟩, ⟨haz, Or.inl rfl, Or.inr hz⟩, ?_⟩
  rintro ⟨w, wn⟩ edge
  have fw : f ⟨w, wn⟩ = j := edge.2.2.resolve_left (fun h => f.valid edge.1 h.symm)
  have eq : (⟨w, edge.1⟩ : G.neighborSet a.1) = ⟨z, haz⟩ := by
    apply (low_neighbor_palette G v deg hnc f a low).1
    change (if h : w = v then neighborColor G v f a else f ⟨w, h⟩) =
      (if h : z = v then neighborColor G v f a else f ⟨z, h⟩)
    rw [dif_neg wn, dif_neg zn]
    exact fw.trans hz.symm
  have sameVertex : w = z := congrArg (fun q : G.neighborSet a.1 => q.1) eq
  exact Subtype.ext sameVertex

/-- If every edge leaving a set ends at one vertex, isolating that vertex
prevents a walk from leaving the set. -/
theorem cut_of_unique_exit {A : Type*} (K : SimpleGraph A) (S : Set A) (u : A)
    (boundary : ∀ x ∈ S, ∀ y, K.Adj x y → y ∉ S → y = u)
    {x y : A} (inside : x ∈ S) (outside : y ∉ S) :
    ¬ (K.deleteIncidenceSet u).Reachable x y := by
  rintro ⟨p⟩
  have transport {a b : A} (w : (K.deleteIncidenceSet u).Walk a b) : a ∈ S → b ∈ S := by
    induction w with
    | nil => exact id
    | @cons a b c edge w ih =>
      intro ha
      apply ih
      by_contra out
      have e := deleteIncidenceSet_adj.mp edge
      exact e.2.2 (boundary a ha b e.1 out)
  exact outside (transport p inside)

/-- Every path from x to a vertex at distance at least k passes through the
unique vertex at distance k, for positive k. -/
theorem singleton_layer_separates {A : Type*} (K : SimpleGraph A) (x y u : A) (k : ℕ)
    (pos : 0 < k) (beyond : k ≤ K.dist x y) (unique : ∀ z, K.dist x z = k → z = u) :
    ¬ (K.deleteIncidenceSet u).Reachable x y := by
  apply cut_of_unique_exit K {z | K.dist x z < k} u
  · intro a ha b edge hb
    change K.dist x a < k at ha
    change ¬ K.dist x b < k at hb
    apply unique
    have step := edge.diff_dist_adj (u := x)
    omega
  · simpa using pos
  · exact Nat.not_lt.mpr beyond

end Kempe

end DiracBridge


/-! A component with forced two-color connectivity and leaves at both ends.
The distance layers are measured from the first endpoint. -/

namespace DiracBridge

open SimpleGraph Finset

section Layers

variable {A : Type*} {K : SimpleGraph A} {x y : A}

/-- A vertex at a given index of a shortest walk is at that distance from its start. -/
theorem dist_getVert_of_shortest (p : K.Walk x y) (shortest : p.length = K.dist x y)
    (i : ℕ) (hi : i ≤ p.length) : K.dist x (p.getVert i) = i := by
  have left := SimpleGraph.dist_le (p.take i)
  have right := SimpleGraph.dist_le (p.drop i)
  have triangle := (p.take i).reachable.dist_triangle_left y
  rw [Walk.take_length, inf_eq_left.mpr hi] at left
  rw [Walk.drop_length] at right
  omega

/-- A positive distance layer has a predecessor edge to the preceding layer. -/
theorem adjacent_predecessor (K : SimpleGraph A) (x z : A) (i : ℕ)
    (distance : K.dist x z = i + 1) : ∃ q, K.dist x q = i ∧ K.Adj q z := by
  obtain ⟨p, shortest⟩ := exists_walk_of_dist_ne_zero (G := K) (u := x) (v := z) (by omega)
  have len : p.length = i + 1 := shortest.trans distance
  refine ⟨p.getVert i, dist_getVert_of_shortest p shortest i (by omega), ?_⟩
  have edge := p.adj_getVert_succ (show i < p.length by omega)
  rwa [← len, p.getVert_length] at edge

/-- An interior vertex separating x from y cannot have three distinct neighbors. -/
def NoBranchAtSeparator (K : SimpleGraph A) (x y : A) : Prop :=
  ∀ u, u ≠ x → u ≠ y → ¬ (K.deleteIncidenceSet u).Reachable x y →
    ∀ a b c, K.Adj u a → K.Adj u b → K.Adj u c → a = b ∨ a = c ∨ b = c

/-- The first leaf and the exclusion of branching separators force each
distance layer up to the far endpoint to contain one vertex in the component. -/
theorem layers_unique (p : K.Walk x y) (shortest : p.length = K.dist x y)
    (leaf : (K.neighborSet x).Subsingleton) (noBranch : NoBranchAtSeparator K x y) :
    ∀ i ≤ p.length, ∀ z, K.Reachable x z → K.dist x z = i → z = p.getVert i := by
  intro i
  induction i with
  | zero =>
    intro _ z reach distance
    rw [p.getVert_zero]
    exact (reach.dist_eq_zero_iff.mp distance).symm
  | succ i ih =>
    intro bound z reach distance
    have ib : i < p.length := by omega
    obtain ⟨q, dq, eqz⟩ := adjacent_predecessor K x z i distance
    have qr : K.Reachable x q := reach.trans eqz.symm.reachable
    have eq := ih (by omega) q qr dq
    rw [eq] at eqz
    have next := p.adj_getVert_succ ib
    by_cases zero : i = 0
    · rw [zero] at next eqz ⊢
      rw [p.getVert_zero] at next eqz
      exact leaf eqz next
    have mid := dist_getVert_of_shortest p shortest i (by omega)
    have dn := dist_getVert_of_shortest p shortest (i+1) bound
    have nx : p.getVert i ≠ x := by
      intro e
      rw [e, K.dist_self] at mid
      omega
    have ny : p.getVert i ≠ y := by
      intro e
      rw [e] at mid
      omega
    have cut := singleton_layer_separates K x y (p.getVert i) i (by omega) (by omega)
      (fun w dw => ih (by omega) w (Reachable.of_dist_ne_zero (by omega)) dw)
    obtain ⟨r, dr, er⟩ := adjacent_predecessor K x (p.getVert i) (i-1) (by omega)
    have opts := noBranch _ nx ny cut r z (p.getVert (i+1)) er.symm eqz next
    rcases opts with e | e | e
    · rw [e] at dr
      omega
    · rw [e] at dr
      omega
    · exact e

/-- With a second leaf at y the component ends there. Every vertex lies on
one simple path, and two of its vertices are adjacent exactly at consecutive indices. -/
theorem leaf_component_is_path (K : SimpleGraph A) (x y : A) (xy : x ≠ y)
    (connected : K.Reachable x y) (first : (K.neighborSet x).Subsingleton)
    (last : (K.neighborSet y).Subsingleton) (noBranch : NoBranchAtSeparator K x y) :
    ∃ p : K.Walk x y, p.IsPath ∧ p.length = K.dist x y ∧
      (∀ z, K.Reachable x z ↔ ∃ i ≤ p.length, z = p.getVert i) ∧
      (∀ i j, i ≤ p.length → j ≤ p.length →
        (K.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i)) := by
  obtain ⟨p, hp, shortest⟩ := connected.exists_path_of_dist
  have layers := layers_unique p shortest first noBranch
  have positive := connected.pos_dist_of_ne xy
  refine ⟨p, hp, shortest, ?_, ?_⟩
  · intro z
    constructor
    · intro reach
      have bound : K.dist x z ≤ p.length := by
        by_contra! far
        obtain ⟨q, hq⟩ := reach.exists_walk_length_eq_dist
        have qfar : p.length < q.length := by omega
        have middle := layers p.length (le_refl _) (q.getVert p.length) (q.take p.length).reachable
          (dist_getVert_of_shortest q hq p.length (by omega))
        rw [p.getVert_length] at middle
        have prev := q.adj_getVert_succ (show p.length - 1 < q.length by omega)
        have next := q.adj_getVert_succ qfar
        have idx : p.length - 1 + 1 = p.length := by omega
        rw [idx, middle] at prev
        rw [middle] at next
        have collision := last prev.symm next
        have dp := dist_getVert_of_shortest q hq (p.length - 1) (by omega)
        have dn := dist_getVert_of_shortest q hq (p.length + 1) (by omega)
        rw [collision] at dp
        omega
      exact ⟨K.dist x z, bound, layers _ bound z reach rfl⟩
    · rintro ⟨i, _, rfl⟩
      exact (p.take i).reachable
  · intro i j hi hj
    constructor
    · intro edge
      have diff := edge.diff_dist_adj (u := x)
      rw [dist_getVert_of_shortest p shortest i hi, dist_getVert_of_shortest p shortest j hj] at diff
      have ne : i ≠ j := fun e => edge.ne (congrArg p.getVert e)
      omega
    · rintro (e | e)
      · subst j
        exact p.adj_getVert_succ (by omega)
      · subst i
        exact (p.adj_getVert_succ (by omega)).symm

/-- An interior vertex of a shortest path containing the whole component
separates its endpoints and has two distinct neighbors along the path. -/
theorem path_interior {A : Type*} {K : SimpleGraph A} {x y : A}
    (p : K.Walk x y) (shortest : p.length = K.dist x y)
    (cover : ∀ z, K.Reachable x z ↔ ∃ i ≤ p.length, z = p.getVert i)
    (u : A) (reach : K.Reachable x u) (nx : u ≠ x) (ny : u ≠ y) :
    ¬ (K.deleteIncidenceSet u).Reachable x y ∧
      ∃ r s, K.Adj u r ∧ K.Adj u s ∧ r ≠ s := by
  obtain ⟨i, hi, hu⟩ := (cover u).mp reach
  have lo : 0 < i := by
    by_contra! h
    have iz : i = 0 := by omega
    rw [iz, p.getVert_zero] at hu
    exact nx hu
  have up : i < p.length := by
    by_contra! h
    have il : i = p.length := by omega
    rw [il, p.getVert_length] at hu
    exact ny hu
  constructor
  · apply singleton_layer_separates K x y u i lo (by omega)
    intro z dz
    obtain ⟨j, hj, hz⟩ := (cover z).mp (Reachable.of_dist_ne_zero (by omega))
    rw [hz, dist_getVert_of_shortest p shortest j hj] at dz
    subst j
    exact hz.trans hu.symm
  · refine ⟨p.getVert (i-1), p.getVert (i+1), ?_, ?_, ?_⟩
    · have prev := p.adj_getVert_succ (show i-1 < p.length by omega)
      have idx : i-1+1 = i := by omega
      rw [idx, ← hu] at prev
      exact prev.symm
    · rw [hu]
      exact p.adj_getVert_succ up
    · intro e
      have prev := dist_getVert_of_shortest p shortest (i-1) (by omega)
      have next := dist_getVert_of_shortest p shortest (i+1) (by omega)
      rw [e] at prev
      omega

private theorem reachable_color {A : Type*} {J : SimpleGraph A} (f : J.Coloring (Fin 5))
    (i j : Fin 5) (x u : A) (root : f x = i)
    (walk : (twoColorGraph f i j).Reachable x u) : f u = i ∨ f u = j := by
  by_cases eq : u = x
  · exact Or.inl ((congrArg f eq).trans root)
  obtain ⟨p⟩ := walk.symm
  obtain ⟨_, edge, _, _⟩ := Walk.exists_eq_cons_of_ne eq p
  exact edge.2.1

/-- Four neighbors using two pairs of colors leave a fresh color distinct
from three specified colors when the vertex has degree at most five. -/
private theorem fresh_color_two_pairs {A : Type*} [Fintype A] [DecidableEq A]
    {J : SimpleGraph A} [DecidableRel J.Adj] (f : J.Coloring (Fin 5)) (u r s t w : A)
    (i j k : Fin 5) (jk : j ≠ k) (degree : J.degree u ≤ 5)
    (er : J.Adj u r) (es : J.Adj u s) (et : J.Adj u t) (ew : J.Adj u w)
    (rs : r ≠ s) (tw : t ≠ w) (cr : f r = j) (cs : f s = j) (ct : f t = k) (cw : f w = k) :
    ∃ l : Fin 5, l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ ∀ z, J.Adj u z → f z ≠ l := by
  classical
  have cross {a b : A} (ca : f a = j) (cb : f b = k) : a ≠ b := by
    rintro rfl
    exact jk (ca.symm.trans cb)
  let marked : Finset A := {r, s, t, w}
  have markedCard : marked.card = 4 := by
    simp [marked, rs, tw, cross cr ct, cross cr cw, cross cs ct, cross cs cw]
  have sub : marked ⊆ J.neighborFinset u := by
    intro z hz
    simp only [marked, mem_insert, mem_singleton] at hz
    apply (J.mem_neighborFinset _ _).mpr
    rcases hz with h | h | h | h <;> subst z <;> assumption
  let rest := J.neighborFinset u \ marked
  have small : rest.card ≤ 1 := by
    dsimp [rest]
    rw [card_sdiff_of_subset sub, markedCard, J.card_neighborFinset_eq_degree]
    omega
  let used := insert i (insert j (insert k (rest.image f)))
  have four : used.card ≤ 4 := by
    have a := card_insert_le i (insert j (insert k (rest.image f)))
    have b := card_insert_le j (insert k (rest.image f))
    have c := card_insert_le k (rest.image f)
    have d : (rest.image f).card ≤ rest.card := card_image_le
    dsimp [used]
    omega
  have outside : (univ \ used).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨l, hl⟩ := outside
  have fresh : l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ l ∉ rest.image f := by
    simpa [used] using (mem_sdiff.mp hl).2
  refine ⟨l, fresh.1, fresh.2.1, fresh.2.2.1, ?_⟩
  intro z e color
  by_cases hz : z ∈ marked
  · have colors : f z = j ∨ f z = k := by
      simp only [marked, mem_insert, mem_singleton] at hz
      rcases hz with h | h | h | h <;> subst z <;> tauto
    exact colors.elim (fun h => fresh.2.1 (color.symm.trans h)) (fun h => fresh.2.2.1 (color.symm.trans h))
  · exact fresh.2.2.2 (mem_image.mpr ⟨z, mem_sdiff.mpr ⟨(J.mem_neighborFinset _ _).mpr e, hz⟩, color⟩)

end Layers

section PureColors

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem twoColorGraph_comm {A : Type*} {J : SimpleGraph A} (f : J.Coloring (Fin 5)) (i j : Fin 5) :
    twoColorGraph f i j = twoColorGraph f j i := by
  ext a b
  change (_ ∧ (_ ∨ _) ∧ (_ ∨ _)) ↔ (_ ∧ (_ ∨ _) ∧ (_ ∨ _))
  tauto

private theorem deleted_degree_le (v : V) (u : Deleted v) :
    (G.induce {w : V | w ≠ v}).degree u ≤ G.degree u.1 := by
  rw [← G.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  let map : (G.induce {w : V | w ≠ v}).neighborSet u → G.neighborSet u.1 := fun z => ⟨z.1.1, z.2⟩
  apply Fintype.card_le_of_injective map
  intro r s eq
  apply Subtype.ext
  exact Subtype.ext (congrArg (fun z : G.neighborSet u.1 => z.1) eq)

private theorem three_other_neighbors {A : Type*} [Fintype A] [DecidableEq A]
    {J : SimpleGraph A} [DecidableRel J.Adj] (f : J.Coloring (Fin 5)) (i j : Fin 5)
    (u r s t : A) (color : f u = i)
    (er : (twoColorGraph f i j).Adj u r) (es : (twoColorGraph f i j).Adj u s)
    (et : (twoColorGraph f i j).Adj u t) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t) :
    3 ≤ ((J.neighborFinset u).filter (fun z => f z = j)).card := by
  classical
  have mem {z : A} (edge : (twoColorGraph f i j).Adj u z) :
      z ∈ (J.neighborFinset u).filter (fun z => f z = j) := by
    refine mem_filter.mpr ⟨(J.mem_neighborFinset _ _).mpr edge.1, ?_⟩
    exact edge.2.2.resolve_left (fun h => f.valid edge.1 (color.trans h.symm))
  have sub : ({r, s, t} : Finset A) ⊆ (J.neighborFinset u).filter (fun z => f z = j) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with h | h | h
    · simpa only [h] using mem er
    · simpa only [h] using mem es
    · simpa only [h] using mem et
  have c : ({r, s, t} : Finset A).card = 3 := by simp [rs, rt, st]
  rw [← c]
  exact card_le_card sub

/-- Item 2 of Kronk and Mitchem (1972), for 6-critical graphs. For two
colors confined to original degree-five vertices, the complete component
through the two neighbors is a simple path with those endpoints. -/
theorem pure_component_is_path (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {u : V | u ≠ v}).Coloring (Fin 5)) (a b : G.neighborSet v)
    (different : neighborColor G v f a ≠ neighborColor G v f b)
    (pure : ∀ z : Deleted v, f z = neighborColor G v f a ∨ f z = neighborColor G v f b →
      G.degree z.1 = 5) :
    let K := twoColorGraph f (neighborColor G v f a) (neighborColor G v f b)
    let x := remainingVertex G v a
    let y := remainingVertex G v b
    ∃ p : K.Walk x y, p.IsPath ∧ p.length = K.dist x y ∧
      (∀ z, K.Reachable x z ↔ ∃ i ≤ p.length, z = p.getVert i) ∧
      (∀ i j, i ≤ p.length → j ≤ p.length →
        (K.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i)) := by
  classical
  let i := neighborColor G v f a
  let j := neighborColor G v f b
  let K := twoColorGraph f i j
  let x := remainingVertex G v a
  let y := remainingVertex G v b
  have reverseGraph : twoColorGraph f j i = K := twoColorGraph_comm f j i
  have lowA : G.degree a.1 = 5 := pure x (Or.inl rfl)
  have lowB : G.degree b.1 = 5 := pure y (Or.inr rfl)
  apply leaf_component_is_path K x y (fun eq => different (congrArg f eq))
    (two_color_neighbor_path G v deg hnc f a b)
  · have leaf := low_endpoint_unique G v deg hnc f a lowA j different
    intro z hz w hw
    exact leaf.unique hz hw
  · have leaf := low_endpoint_unique G v deg hnc f b lowB i different.symm
    intro z hz w hw
    apply leaf.unique
    · change (twoColorGraph f j i).Adj y z
      rwa [reverseGraph]
    · change (twoColorGraph f j i).Adj y w
      rwa [reverseGraph]
  · intro u nx ny cut r s t er es et
    by_cases rs : r = s
    · exact Or.inl rs
    by_cases rt : r = t
    · exact Or.inr (Or.inl rt)
    by_cases st : s = t
    · exact Or.inr (Or.inr st)
    exfalso
    apply cut
    have low : (G.induce {z : V | z ≠ v}).degree u ≤ 5 :=
      (deleted_degree_le G v u).trans (pure u er.2.1).le
    rcases er.2.1 with hi | hj
    · exact two_color_path_avoids_branch G v deg hnc f a b u nx.symm ny.symm hi low
        (three_other_neighbors f i j u r s t hi er es et rs rt st)
    · have n := three_other_neighbors f j i u r s t hj (by rwa [reverseGraph])
          (by rwa [reverseGraph]) (by rwa [reverseGraph]) rs rt st
      have back := two_color_path_avoids_branch G v deg hnc f b a u ny.symm nx.symm hj low n
      change ((twoColorGraph f j i).deleteIncidenceSet u).Reachable y x at back
      rw [reverseGraph] at back
      exact back.symm

private theorem path_avoids_when_color_free (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5)) (a b : G.neighborSet v)
    (u : Deleted v) (au : remainingVertex G v a ≠ u) (bu : remainingVertex G v b ≠ u)
    (l : Fin 5) (li : l ≠ neighborColor G v f a) (lj : l ≠ neighborColor G v f b)
    (absent : ∀ z, (G.induce {w : V | w ≠ v}).Adj u z → f z ≠ l) :
    ((twoColorGraph f (neighborColor G v f a) (neighborColor G v f b)).deleteIncidenceSet u).Reachable
      (remainingVertex G v a) (remainingVertex G v b) := by
  classical
  let i := neighborColor G v f a
  let j := neighborColor G v f b
  let g : (G.induce {w : V | w ≠ v}).Coloring (Fin 5) :=
    Coloring.mk (fun z => if z = u then l else f z) (by
      intro z w edge
      by_cases hz : z = u <;> by_cases hw : w = u
      · exact (edge.ne (hz.trans hw.symm)).elim
      · subst z
        simpa [hw] using (absent w edge).symm
      · subst w
        simpa [hz] using absent z edge.symm
      · simpa [hz, hw] using f.valid edge)
  have hu : g u = l := by simp [g, Coloring.mk]
  have keep {z : Deleted v} (h : z ≠ u) : g z = f z := by simp [g, Coloring.mk, h]
  have reach := two_color_neighbor_path G v deg hnc g a b
  have ga : neighborColor G v g a = i := keep au
  have gb : neighborColor G v g b = j := keep bu
  rw [ga, gb] at reach
  apply Reachable.mono ?_ reach
  intro z w edge
  have outside {s : Deleted v} (h : g s = i ∨ g s = j) : s ≠ u := by
    rintro rfl
    rw [hu] at h
    exact h.elim li lj
  have nz := outside edge.2.1
  have nw := outside edge.2.2
  apply deleteIncidenceSet_adj.mpr
  refine ⟨⟨edge.1, ?_, ?_⟩, nz, nw⟩
  · change f z = i ∨ f z = j
    rw [← keep nz]
    exact edge.2.1
  · change f w = i ∨ f w = j
    rw [← keep nw]
    exact edge.2.2

/-- Item 3 of Kronk and Mitchem. In three colors confined to degree-five
vertices, the two components sharing one root color meet only at its neighbor. -/
theorem pure_components_intersect_at_root (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5)) (a b c : G.neighborSet v)
    (ab : neighborColor G v f a ≠ neighborColor G v f b)
    (ac : neighborColor G v f a ≠ neighborColor G v f c)
    (bc : neighborColor G v f b ≠ neighborColor G v f c)
    (pure : ∀ z : Deleted v, f z = neighborColor G v f a ∨ f z = neighborColor G v f b ∨
      f z = neighborColor G v f c → G.degree z.1 = 5) (u : Deleted v) :
    (twoColorGraph f (neighborColor G v f a) (neighborColor G v f b)).Reachable (remainingVertex G v a) u →
    (twoColorGraph f (neighborColor G v f a) (neighborColor G v f c)).Reachable (remainingVertex G v a) u →
    u = remainingVertex G v a := by
  let i := neighborColor G v f a
  let j := neighborColor G v f b
  let k := neighborColor G v f c
  let x := remainingVertex G v a
  let y := remainingVertex G v b
  let z := remainingVertex G v c
  intro rj rk
  by_contra nx
  have cu : f u = i := by
    rcases reachable_color f i j x u rfl rj with h | hj
    · exact h
    rcases reachable_color f i k x u rfl rk with h | hk
    · exact h
    exact (bc (hj.symm.trans hk)).elim
  have ny : u ≠ y := by
    intro eq
    exact ab (cu.symm.trans (congrArg f eq))
  have nz : u ≠ z := by
    intro eq
    exact ac (cu.symm.trans (congrArg f eq))
  obtain ⟨p, _, sp, coverP, _⟩ := pure_component_is_path G v deg hnc f a b ab
    (fun w h => pure w (h.elim Or.inl (fun h => Or.inr (Or.inl h))))
  obtain ⟨q, _, sq, coverQ, _⟩ := pure_component_is_path G v deg hnc f a c ac
    (fun w h => pure w (h.elim Or.inl (fun h => Or.inr (Or.inr h))))
  obtain ⟨cut, r, s, er, es, rs⟩ := path_interior p sp coverP u rj nx ny
  obtain ⟨_, t, w, et, ew, tw⟩ := path_interior q sq coverQ u rk nx nz
  have other {m : Fin 5} {b' : Deleted v} (e : (twoColorGraph f i m).Adj u b') : f b' = m :=
    e.2.2.resolve_left (fun h => f.valid e.1 (cu.trans h.symm))
  have degree : (G.induce {w : V | w ≠ v}).degree u ≤ 5 :=
    (deleted_degree_le G v u).trans (pure u (Or.inl cu)).le
  obtain ⟨l, li, lj, _, absent⟩ := fresh_color_two_pairs f u r s t w i j k bc degree
    er.1 es.1 et.1 ew.1 rs tw (other er) (other es) (other et) (other ew)
  exact cut (path_avoids_when_color_free G v deg hnc f a b u (fun h => nx h.symm) ny.symm l li lj absent)

private theorem reachable_of_agree_on_walk {A : Type*} {J : SimpleGraph A}
    (f g : J.Coloring (Fin 5)) (i j : Fin 5) {x y : A} (p : (twoColorGraph f i j).Walk x y) :
    (∀ w, w ∈ p.support → g w = f w) → (twoColorGraph g i j).Reachable x y := by
  induction p with
  | nil => intro _; exact Reachable.refl _
  | @cons a b c edge q ih =>
    intro agree
    have tailAgree : ∀ w, w ∈ q.support → g w = f w := by
      intro w hw
      exact agree w (by simp [hw])
    have e : (twoColorGraph g i j).Adj a b := by
      refine ⟨edge.1, ?_, ?_⟩
      · change g a = i ∨ g a = j
        rw [agree a (by simp)]
        exact edge.2.1
      · change g b = i ∨ g b = j
        rw [tailAgree b (by simp)]
        exact edge.2.2
    exact e.reachable.trans (ih tailAgree)

/-- Item 4 of Kronk and Mitchem. The neighbors representing any two of
three colors confined to degree-five vertices are adjacent. -/
theorem pure_neighbors_adjacent (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5)) (a b c : G.neighborSet v)
    (ab : neighborColor G v f a ≠ neighborColor G v f b)
    (ac : neighborColor G v f a ≠ neighborColor G v f c)
    (bc : neighborColor G v f b ≠ neighborColor G v f c)
    (pure : ∀ z : Deleted v, f z = neighborColor G v f a ∨ f z = neighborColor G v f b ∨
      f z = neighborColor G v f c → G.degree z.1 = 5) : G.Adj a.1 b.1 := by
  classical
  let i := neighborColor G v f a
  let j := neighborColor G v f b
  let k := neighborColor G v f c
  let x := remainingVertex G v a
  let y := remainingVertex G v b
  let z := remainingVertex G v c
  let K := twoColorGraph f i j
  let L := twoColorGraph f i k
  let g := changeComponent f i k x
  have on {w : Deleted v} (h : L.Reachable x w) : g w = Equiv.swap i k (f w) := by
    have hw : (twoColorGraph f i k).Reachable x w := h
    simp [g, changeComponent, Coloring.mk, hw]
  have off {w : Deleted v} (h : ¬ L.Reachable x w) : g w = f w := by
    have hw : ¬ (twoColorGraph f i k).Reachable x w := h
    simp [g, changeComponent, Coloring.mk, hw]
  have gx : neighborColor G v g a = k := (on (Reachable.refl x)).trans (Equiv.swap_apply_left i k)
  have rz : L.Reachable x z := two_color_neighbor_path G v deg hnc f a c
  have gz : neighborColor G v g c = i := (on rz).trans (Equiv.swap_apply_right i k)
  have gy : neighborColor G v g b = j := by
    have fy : f y = j := rfl
    by_cases inside : L.Reachable x y
    · exact ((on inside).trans (congrArg (Equiv.swap i k) fy)).trans (Equiv.swap_apply_of_ne_of_ne ab.symm bc)
    · exact (off inside).trans fy
  have newPure : ∀ w : Deleted v, g w = j ∨ g w = k ∨ g w = i → G.degree w.1 = 5 := by
    intro w colors
    apply pure
    by_cases inside : L.Reachable x w
    · rcases reachable_color f i k x w rfl inside with ci | ck
      · exact Or.inl ci
      · exact Or.inr (Or.inr ck)
    · rw [off inside] at colors
      tauto
  obtain ⟨p, _, shortest, cover, _⟩ := pure_component_is_path G v deg hnc f a b ab
    (fun w h => pure w (h.elim Or.inl (fun h => Or.inr (Or.inl h))))
  have ne : x ≠ y := fun e => ab (congrArg f e)
  have pos := (two_color_neighbor_path G v deg hnc f a b).pos_dist_of_ne ne
  have len : 1 ≤ p.length := by omega
  let r := p.getVert 1
  have er : K.Adj x r := by
    have e := p.adj_getVert_succ (show 0 < p.length by omega)
    simpa [r] using e
  have cr : f r = j := er.2.2.resolve_left (fun h => f.valid er.1 h.symm)
  have tailAgree : ∀ w, w ∈ (p.drop 1).support → g w = f w := by
    intro w hw
    apply off
    intro inside
    obtain ⟨t, e, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    rw [Walk.drop_getVert] at e
    rw [Walk.drop_length] at ht
    have original : K.Reachable x w := e ▸ (p.take (1+t)).reachable
    have root := pure_components_intersect_at_root G v deg hnc f a b c ab ac bc pure w original inside
    have d := dist_getVert_of_shortest p shortest (1+t) (by omega)
    change K.dist x (p.getVert (1+t)) = 1+t at d
    rw [e, root, K.dist_self] at d
    omega
  have crg : g r = j := (tailAgree r (p.drop 1).start_mem_support).trans cr
  have ry : (twoColorGraph g i j).Reachable r y :=
    reachable_of_agree_on_walk f g i j (p.drop 1) tailAgree
  have fr : (twoColorGraph g j k).Adj x r := ⟨er.1, Or.inr gx, Or.inl crg⟩
  have yx := two_color_neighbor_path G v deg hnc g b a
  rw [gy, gx] at yx
  have yrr : (twoColorGraph g j i).Reachable y r := by
    rw [twoColorGraph_comm g j i]
    exact ry.symm
  have meet := pure_components_intersect_at_root G v deg hnc g b a c
    (by rwa [gy, gx]) (by rw [gy, gz]; exact ab.symm) (by rw [gx, gz]; exact ac.symm)
    (by simpa only [gy, gx, gz] using newPure) r
  rw [gy, gx, gz] at meet
  have eq : r = y := meet (yx.trans fr.reachable) yrr
  have e := er.1
  change (G.induce {w : V | w ≠ v}).Adj x r at e
  rw [eq] at e
  exact e

/-- With at least seven vertices, the five neighbors of a degree-five
vertex in a vertex-critical graph cannot form a clique. -/
theorem exists_nonadjacent_neighbors (order : 7 ≤ Fintype.card V) (v : V) (deg : G.degree v = 5)
    (critical : ∀ w : V, (G.induce {u : V | u ≠ w}).Colorable 5) :
    ∃ a b : G.neighborSet v, a ≠ b ∧ ¬ G.Adj a.1 b.1 := by
  classical
  let S := insert v (G.neighborFinset v)
  have notMem : v ∉ G.neighborFinset v := by simp
  have size : S.card = 6 := by
    dsimp [S]
    rw [card_insert_of_notMem notMem, G.card_neighborFinset_eq_degree, deg]
  have more : (univ \ S).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, size]
    omega
  obtain ⟨w, hw⟩ := more
  have absent := (mem_sdiff.mp hw).2
  obtain ⟨f⟩ := critical w
  by_contra! clique
  let embed (a : ↥S) : Deleted w := ⟨a.1, fun h => absent (h ▸ a.2)⟩
  have injective : Function.Injective (fun a : ↥S => f (embed a)) := by
    intro a b eq
    by_contra ne
    have nab : a.1 ≠ b.1 := fun h => ne (Subtype.ext h)
    have ha := mem_insert.mp a.2
    have hb := mem_insert.mp b.2
    have edge : G.Adj a.1 b.1 := by
      rcases ha with h | h <;> rcases hb with g | g
      · exact (nab (h.trans g.symm)).elim
      · rw [h]
        exact (G.mem_neighborFinset _ _).mp g
      · rw [g]
        exact ((G.mem_neighborFinset _ _).mp h).symm
      · exact clique ⟨a.1, (G.mem_neighborFinset _ _).mp h⟩ ⟨b.1, (G.mem_neighborFinset _ _).mp g⟩
          (fun e => nab (congrArg (fun z : G.neighborSet v => z.1) e))
    exact f.valid (show (G.induce {u : V | u ≠ w}).Adj (embed a) (embed b) from edge) eq
  have impossible := Fintype.card_le_of_injective _ injective
  simp [size] at impossible

def neighborPalette (v : V) (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5))
    (a : G.neighborSet v) (z : G.neighborSet a.1) : Fin 5 :=
  if h : z.1 = v then neighborColor G v f a else f ⟨z.1, h⟩

theorem palette_surjective (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5)) (a : G.neighborSet v) :
    Function.Surjective (neighborPalette G v f a) := by
  intro j
  by_cases eq : neighborColor G v f a = j
  · refine ⟨⟨v, (show G.Adj v a.1 from a.2).symm⟩, ?_⟩
    simpa [neighborPalette] using eq
  · obtain ⟨⟨w, hw⟩, edge, color⟩ := neighbor_sees_other_color G v deg hnc f a j eq
    refine ⟨⟨w, edge⟩, ?_⟩
    dsimp only [neighborPalette]
    rw [dif_neg hw]
    exact color

/-- Every duplicated color consumes at least one unit of excess above the
five elements required by surjectivity. -/
theorem duplicated_colors_le {A : Type*} [Fintype A] (p : A → Fin 5) (surj : Function.Surjective p) :
    (univ.filter (fun j => 2 ≤ (univ.filter (fun z => p z = j)).card)).card ≤ Fintype.card A - 5 := by
  classical
  let counts (j : Fin 5) := (univ.filter (fun z => p z = j)).card
  let duplicated := univ.filter (fun j => 2 ≤ counts j)
  have positive (j : Fin 5) : 1 ≤ counts j := by
    obtain ⟨z, hz⟩ := surj j
    exact card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
  have sum : (∑ j, counts j) = Fintype.card A := by
    simpa [counts] using sum_card_fiberwise_eq_card_filter (univ : Finset A) (univ : Finset (Fin 5)) p
  have decomp : (∑ j, counts j) = 5 + ∑ j, (counts j - 1) := by
    calc
      (∑ j, counts j) = ∑ j, (1 + (counts j - 1)) := by
        apply sum_congr rfl
        intro j _
        have := positive j
        omega
      _ = _ := by simp [sum_add_distrib]
  have bd : duplicated.card ≤ ∑ j, (counts j - 1) := by
    calc
      duplicated.card = ∑ _j ∈ duplicated, 1 := by simp
      _ ≤ ∑ j ∈ duplicated, (counts j - 1) := by
        apply sum_le_sum
        intro j hj
        have h := (mem_filter.mp hj).2
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
  change duplicated.card ≤ _
  omega

/-- Item 5 of Kronk and Mitchem. Among the three colors other than the
two endpoint colors, one is confined to degree-five vertices and occurs
exactly once around each endpoint. -/
theorem good_third_color (order : 7 ≤ Fintype.card V) (hnc : ¬ G.Colorable 5)
    (critical : ∀ w : V, (G.induce {u : V | u ≠ w}).Colorable 5)
    (small : 2 * G.edgeFinset.card < 5 * Fintype.card V + 3) (v : V) (deg : G.degree v = 5)
    (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5)) (a b : G.neighborSet v)
    (ab : neighborColor G v f a ≠ neighborColor G v f b) :
    ∃ k : Fin 5, k ≠ neighborColor G v f a ∧ k ≠ neighborColor G v f b ∧
      (∀ w : Deleted v, f w = k → G.degree w.1 = 5) ∧
      (univ.filter (fun z => neighborPalette G v f a z = k)).card = 1 ∧
      (univ.filter (fun z => neighborPalette G v f b z = k)).card = 1 := by
  classical
  let i := neighborColor G v f a
  let j := neighborColor G v f b
  let excess (w : V) := G.degree w - 5
  let outside := univ.filter (fun w : V => 6 ≤ G.degree w ∧ w ≠ a.1 ∧ w ≠ b.1)
  let col (w : V) : Fin 5 := if h : w = v then 0 else f ⟨w, h⟩
  let badH := outside.image col
  let dup (q : G.neighborSet v) := univ.filter (fun k => 2 ≤ (univ.filter
    (fun z => neighborPalette G v f q z = k)).card)
  have avb : a.1 ≠ b.1 := fun h => ab (congrArg (neighborColor G v f) (Subtype.ext h))
  have high : outside.card ≤ ∑ w ∈ outside, excess w := by
    calc
      outside.card = ∑ _w ∈ outside, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro w hw
        have := (mem_filter.mp hw).2.1
        dsimp [excess]
        omega
  have bd : (∑ w ∈ insert a.1 (insert b.1 outside), excess w) ≤ ∑ w, excess w :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
  have aOut : a.1 ∉ insert b.1 outside := by simp [outside, avb]
  have bOut : b.1 ∉ outside := by simp [outside]
  rw [sum_insert aOut, sum_insert bOut] at bd
  have total : (∑ w, excess w) ≤ 2 := (few_high_vertices G order hnc critical small).1
  have bh : badH.card ≤ outside.card := card_image_le
  have dq (q : G.neighborSet v) : (dup q).card ≤ excess q.1 := by
    have h := duplicated_colors_le _ (palette_surjective G v deg hnc f q)
    rw [G.card_neighborSet_eq_degree] at h
    exact h
  let banned := insert i (insert j (badH ∪ (dup a ∪ dup b)))
  have four : banned.card ≤ 4 := by
    have one := card_insert_le i (insert j (badH ∪ (dup a ∪ dup b)))
    have two := card_insert_le j (badH ∪ (dup a ∪ dup b))
    have three := card_union_le badH (dup a ∪ dup b)
    have both := card_union_le (dup a) (dup b)
    have ha := dq a
    have hb := dq b
    dsimp [banned]
    omega
  have rest : (univ \ banned).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, hk⟩ := rest
  have free : k ≠ i ∧ k ≠ j ∧ k ∉ badH ∧ k ∉ dup a ∧ k ∉ dup b := by
    simpa [banned] using (mem_sdiff.mp hk).2
  have once (q : G.neighborSet v) (h : k ∉ dup q) :
      (univ.filter (fun z => neighborPalette G v f q z = k)).card = 1 := by
    obtain ⟨z, hz⟩ := palette_surjective G v deg hnc f q k
    have positive : 0 < (univ.filter (fun z => neighborPalette G v f q z = k)).card :=
      card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
    have bound : ¬ 2 ≤ (univ.filter (fun z => neighborPalette G v f q z = k)).card :=
      fun hh => h (mem_filter.mpr ⟨mem_univ _, hh⟩)
    omega
  refine ⟨k, free.1, free.2.1, ?_, once a free.2.2.2.1, once b free.2.2.2.2⟩
  intro w color
  have lo := OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.min_degree_ge_five G hnc critical w.1
  by_contra ne
  have awa : w.1 ≠ a.1 := by
    intro eq
    have same : w = remainingVertex G v a := Subtype.ext eq
    exact free.1 (color.symm.trans (congrArg f same))
  have awb : w.1 ≠ b.1 := by
    intro eq
    have same : w = remainingVertex G v b := Subtype.ext eq
    exact free.2.1 (color.symm.trans (congrArg f same))
  apply free.2.2.1
  exact mem_image.mpr ⟨w.1, mem_filter.mpr ⟨mem_univ _, by omega, awa, awb⟩,
    by simpa [col, w.2] using color⟩

private theorem pair_component {A : Type*} (K : SimpleGraph A) (x y : A)
    (xe : ∀ z, K.Adj x z → z = y) (ye : ∀ z, K.Adj y z → z = x) :
    ∀ w, K.Reachable x w → w = x ∨ w = y := by
  intro w reach
  obtain ⟨p⟩ := reach
  have transfer {a b : A} (q : K.Walk a b) : a = x ∨ a = y → b = x ∨ b = y := by
    induction q with
    | nil => exact id
    | @cons a b c e q ih =>
      rintro (hx | hy)
      · subst a
        exact ih (Or.inr (xe b e))
      · subst a
        exact ih (Or.inl (ye b e))
  exact transfer p (Or.inl rfl)

private theorem palette_at_deleted (v : V) (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5))
    (a : G.neighborSet v) (z : Deleted v) (edge : G.Adj a.1 z.1) :
    neighborPalette G v f a ⟨z.1, edge⟩ = f z := by
  obtain ⟨w, hw⟩ := z
  simp [neighborPalette, hw]

private theorem unique_neighbor_of_once (v : V) (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5))
    (a : G.neighborSet v) (k : Fin 5)
    (once : (univ.filter (fun z => neighborPalette G v f a z = k)).card = 1)
    (z w : Deleted v) (ez : G.Adj a.1 z.1) (ew : G.Adj a.1 w.1)
    (cz : f z = k) (cw : f w = k) : z = w := by
  classical
  let rz : G.neighborSet a.1 := ⟨z.1, ez⟩
  let rw' : G.neighborSet a.1 := ⟨w.1, ew⟩
  have hz := (palette_at_deleted G v f a z ez).trans cz
  have hw := (palette_at_deleted G v f a w ew).trans cw
  have eq : rz = rw' := (card_le_one.mp once.le) _ (mem_filter.mpr ⟨mem_univ _, hz⟩)
    _ (mem_filter.mpr ⟨mem_univ _, hw⟩)
  exact Subtype.ext (congrArg (fun q : G.neighborSet a.1 => q.1) eq)

/-- Item 6 of Kronk and Mitchem. A good third color representative
cannot be adjacent to both members of a nonadjacent pair. -/
theorem good_third_not_adjacent_both (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5)) (a b c : G.neighborSet v)
    (ab : neighborColor G v f a ≠ neighborColor G v f b)
    (ac : neighborColor G v f a ≠ neighborColor G v f c)
    (bc : neighborColor G v f b ≠ neighborColor G v f c)
    (nonadj : ¬ G.Adj a.1 b.1) (low : G.degree c.1 = 5)
    (onceA : (univ.filter (fun z => neighborPalette G v f a z = neighborColor G v f c)).card = 1)
    (onceB : (univ.filter (fun z => neighborPalette G v f b z = neighborColor G v f c)).card = 1) :
    ¬ (G.Adj c.1 a.1 ∧ G.Adj c.1 b.1) := by
  classical
  let i := neighborColor G v f a
  let j := neighborColor G v f b
  let k := neighborColor G v f c
  let x := remainingVertex G v a
  let y := remainingVertex G v b
  let z := remainingVertex G v c
  let K := twoColorGraph f i k
  let g := changeComponent f i k x
  rintro ⟨ca, cb⟩
  have oneX (w : Deleted v) (edge : K.Adj x w) : w = z := by
    have color : f w = k := edge.2.2.resolve_left (fun h => f.valid edge.1 h.symm)
    exact unique_neighbor_of_once G v f a k onceA w z edge.1 ca.symm color rfl
  have oneZ (w : Deleted v) (edge : K.Adj z w) : w = x := by
    have color : f w = i := edge.2.2.resolve_right (fun h => f.valid edge.1 h.symm)
    have inj : Function.Injective (neighborPalette G v f c) := (low_neighbor_palette G v deg hnc f c low).1
    have eq : (⟨w.1, edge.1⟩ : G.neighborSet c.1) = ⟨x.1, ca⟩ := inj
      (((palette_at_deleted G v f c w edge.1).trans color).trans (palette_at_deleted G v f c x ca).symm)
    exact Subtype.ext (congrArg (fun q : G.neighborSet c.1 => q.1) eq)
  have on {w : Deleted v} (h : K.Reachable x w) : g w = Equiv.swap i k (f w) := by
    have hw : (twoColorGraph f i k).Reachable x w := h
    simp [g, changeComponent, Coloring.mk, hw]
  have off {w : Deleted v} (h : ¬ K.Reachable x w) : g w = f w := by
    have hw : ¬ (twoColorGraph f i k).Reachable x w := h
    simp [g, changeComponent, Coloring.mk, hw]
  have rz : K.Reachable x z := two_color_neighbor_path G v deg hnc f a c
  have gy : neighborColor G v g b = j := by
    apply off
    intro reach
    rcases pair_component K x z oneX oneZ y reach with hy | hy
    · exact ab (congrArg f hy.symm)
    · exact bc (congrArg f hy)
  obtain ⟨w, edge, color⟩ := neighbor_sees_other_color G v deg hnc g b k (by rwa [gy])
  by_cases inside : K.Reachable x w
  · rcases pair_component K x z oneX oneZ w inside with wx | wz
    · rw [wx] at edge
      exact nonadj edge.symm
    · rw [wz, on rz] at color
      have swapped : Equiv.swap i k (f z) = i := Equiv.swap_apply_right i k
      exact ac (swapped.symm.trans color)
  · have cw := (off inside).symm.trans color
    have wz := unique_neighbor_of_once G v f b k onceB w z edge cb.symm cw rfl
    exact inside (wz.symm ▸ rz)

end PureColors

end DiracBridge


namespace DiracBridge

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem low_neighbors_equal (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5)) (a : G.neighborSet v) (low : G.degree a.1 = 5)
    (u w : Deleted v) (eu : G.Adj a.1 u.1) (ew : G.Adj a.1 w.1) (same : f u = f w) : u = w := by
  have inj : Function.Injective (neighborPalette G v f a) := (low_neighbor_palette G v deg hnc f a low).1
  have eq : (⟨u.1, eu⟩ : G.neighborSet a.1) = ⟨w.1, ew⟩ := inj
    (((palette_at_deleted G v f a u eu).trans same).trans (palette_at_deleted G v f a w ew).symm)
  exact Subtype.ext (congrArg (fun t : G.neighborSet a.1 => t.1) eq)

/-- If a degree-five root is adjacent to the d-root, its unique β-neighbor
must belong to the β,d component. Otherwise a swap removes its last d-neighbor. -/
theorem beta_neighbor_in_component (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5)) (b d c : G.neighborSet v)
    (bc : neighborColor G v f b ≠ neighborColor G v f c)
    (dc : neighborColor G v f d ≠ neighborColor G v f c)
    (low : G.degree c.1 = 5) (cd : G.Adj c.1 d.1) (u : Deleted v)
    (cu : G.Adj c.1 u.1) (color : f u = neighborColor G v f b) :
    (twoColorGraph f (neighborColor G v f b) (neighborColor G v f d)).Reachable (remainingVertex G v b) u := by
  classical
  let β := neighborColor G v f b
  let j := neighborColor G v f d
  let s := neighborColor G v f c
  let x := remainingVertex G v b
  let y := remainingVertex G v d
  let K := twoColorGraph f β j
  let g := changeComponent f β j x
  have on {w : Deleted v} (h : K.Reachable x w) : g w = Equiv.swap β j (f w) := by
    have hw : (twoColorGraph f β j).Reachable x w := h
    simp [g, changeComponent, Coloring.mk, hw]
  have off {w : Deleted v} (h : ¬ K.Reachable x w) : g w = f w := by
    have hw : ¬ (twoColorGraph f β j).Reachable x w := h
    simp [g, changeComponent, Coloring.mk, hw]
  have gc : neighborColor G v g c = s := by
    by_cases h : K.Reachable x (remainingVertex G v c)
    · exact (on h).trans (Equiv.swap_apply_of_ne_of_ne bc.symm dc.symm)
    · exact off h
  obtain ⟨w, ew, cw⟩ := neighbor_sees_other_color G v deg hnc g c j (gc ▸ dc.symm)
  by_cases h : K.Reachable x w
  · have fβ : f w = β := (Equiv.swap β j).injective (((on h).symm.trans cw).trans (Equiv.swap_apply_left β j).symm)
    have wu := low_neighbors_equal G v deg hnc f c low w u ew cu (fβ.trans color.symm)
    exact wu ▸ h
  · have fj := (off h).symm.trans cw
    have wy := low_neighbors_equal G v deg hnc f c low w y ew cd fj
    exact (h (wy.symm ▸ two_color_neighbor_path G v deg hnc f b d)).elim

/-- A separating β-vertex with a neighbor of the other path color sees
every non-β color. A missing third color would allow a recoloring that avoids it. -/
private theorem separator_sees_colors (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5)) (a b : G.neighborSet v) (u : Deleted v)
    (xu : remainingVertex G v a ≠ u) (yu : remainingVertex G v b ≠ u)
    (cut : ¬ ((twoColorGraph f (neighborColor G v f a) (neighborColor G v f b)).deleteIncidenceSet u).Reachable
      (remainingVertex G v a) (remainingVertex G v b))
    (one : ∃ z : Deleted v, G.Adj u.1 z.1 ∧ f z = neighborColor G v f a) :
    ∀ l : Fin 5, l ≠ neighborColor G v f b → ∃ w : Deleted v, G.Adj u.1 w.1 ∧ f w = l := by
  intro l lb
  by_cases la : l = neighborColor G v f a
  · exact la.symm ▸ one
  by_contra! absent
  exact cut (path_avoids_when_color_free G v deg hnc f a b u xu yu l la lb absent)

def numNeighbors {A : Type*} [Fintype A] {J : SimpleGraph A} [DecidableRel J.Adj]
    (f : J.Coloring (Fin 5)) (u : A) (l : Fin 5) : ℕ :=
  ((J.neighborFinset u).filter (fun z => f z = l)).card

private theorem two_le_of_distinct_neighbors {A : Type*} [Fintype A] [DecidableEq A] {J : SimpleGraph A}
    [DecidableRel J.Adj] (f : J.Coloring (Fin 5)) (u r s : A) (l : Fin 5)
    (er : J.Adj u r) (es : J.Adj u s) (rs : r ≠ s) (cr : f r = l) (cs : f s = l) :
    2 ≤ numNeighbors f u l := by
  classical
  have sub : ({r, s} : Finset A) ⊆ (J.neighborFinset u).filter (fun z => f z = l) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with h | h <;> subst z
    · exact mem_filter.mpr ⟨(J.mem_neighborFinset _ _).mpr er, cr⟩
    · exact mem_filter.mpr ⟨(J.mem_neighborFinset _ _).mpr es, cs⟩
  have size : ({r, s} : Finset A).card = 2 := by simp [rs]
  exact size ▸ card_le_card sub

/-- The unique β-neighbor of a pure color root that is not adjacent to the
β-root sees every non-β color and has two neighbors of the pure color. -/
theorem distinguished_beta_vertex (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5)) (a b : G.neighborSet v)
    (ab : neighborColor G v f a ≠ neighborColor G v f b) (low : G.degree a.1 = 5)
    (nonadj : ¬ G.Adj a.1 b.1) :
    ∃ u : Deleted v, G.Adj a.1 u.1 ∧ f u = neighborColor G v f b ∧ u ≠ remainingVertex G v b ∧
      2 ≤ numNeighbors f u (neighborColor G v f a) ∧
      ∀ l : Fin 5, l ≠ neighborColor G v f b → ∃ w : Deleted v, G.Adj u.1 w.1 ∧ f w = l := by
  let i := neighborColor G v f a
  let β := neighborColor G v f b
  let x := remainingVertex G v a
  let y := remainingVertex G v b
  let K := twoColorGraph f i β
  obtain ⟨u, eu, unique⟩ := low_endpoint_unique G v deg hnc f a low β ab
  have fu : f u = β := eu.2.2.resolve_left (fun e => f.valid eu.1 e.symm)
  have xu : x ≠ u := eu.1.ne
  have uy : u ≠ y := by
    intro e
    apply nonadj
    have edge : (G.induce {w : V | w ≠ v}).Adj x u := eu.1
    rw [e] at edge
    exact edge
  have xy : x ≠ y := fun e => ab (congrArg f e)
  have reach : K.Reachable x y := two_color_neighbor_path G v deg hnc f a b
  have cut : ¬ (K.deleteIncidenceSet u).Reachable x y := by
    apply cut_of_unique_exit K ({x} : Set (Deleted v)) u
    · intro z hz w edge _
      have eq : z = x := hz
      rw [eq] at edge
      exact unique w edge
    · rfl
    · exact fun h => xy h.symm
  obtain ⟨p, shortest⟩ := reach.exists_walk_length_eq_dist
  have one : K.dist x y ≠ 1 := fun h => nonadj (dist_eq_one_iff_adj.mp h).1
  have pos := reach.pos_dist_of_ne xy
  have len : 2 ≤ p.length := by omega
  have efirst : K.Adj x (p.getVert 1) := by simpa using p.adj_getVert_succ (show 0 < p.length by omega)
  have prev := unique _ efirst
  have e := p.adj_getVert_succ (show 1 < p.length by omega)
  rw [prev] at e
  have cs : f (p.getVert 2) = i := e.2.2.resolve_right (fun h => f.valid e.1 (fu.trans h.symm))
  have ne : x ≠ p.getVert 2 := by
    intro eq
    have h := dist_getVert_of_shortest p shortest 2 len
    rw [← eq, K.dist_self] at h
    omega
  refine ⟨u, eu.1, fu, uy, two_le_of_distinct_neighbors f u x (p.getVert 2) i eu.1.symm e.1 ne rfl cs, ?_⟩
  exact separator_sees_colors G v deg hnc f a b u xu uy.symm cut ⟨x, eu.1.symm, rfl⟩

def SeesOtherColors {A : Type*} [Fintype A] {J : SimpleGraph A} [DecidableRel J.Adj]
    (f : J.Coloring (Fin 5)) (u : A) (β : Fin 5) : Prop :=
  ∀ l : Fin 5, l ≠ β → 0 < numNeighbors f u l

theorem seesOther_of_exists {A : Type*} [Fintype A] {J : SimpleGraph A} [DecidableRel J.Adj]
    (f : J.Coloring (Fin 5)) (u : A) (β : Fin 5)
    (h : ∀ l : Fin 5, l ≠ β → ∃ w : A, J.Adj u w ∧ f w = l) : SeesOtherColors f u β := by
  intro l ne
  obtain ⟨w, edge, color⟩ := h l ne
  exact card_pos.mpr ⟨w, mem_filter.mpr ⟨(J.mem_neighborFinset _ _).mpr edge, color⟩⟩

/-- For a pure color i and an impure color β, each β-vertex u different
from the β-root in the mixed component forces a repetition of i. -/
theorem mixed_color_charge (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5)) (a b : G.neighborSet v)
    (ab : neighborColor G v f a ≠ neighborColor G v f b)
    (pure : ∀ w : Deleted v, f w = neighborColor G v f a → G.degree w.1 = 5)
    (u : Deleted v) (fu : f u = neighborColor G v f b) (uy : u ≠ remainingVertex G v b)
    (member : (twoColorGraph f (neighborColor G v f a) (neighborColor G v f b)).Reachable
      (remainingVertex G v a) u) :
    2 ≤ numNeighbors f u (neighborColor G v f a) ∨
    2 ≤ numNeighbors f (remainingVertex G v b) (neighborColor G v f a) ∨
    ∃ w : Deleted v, f w = neighborColor G v f b ∧ SeesOtherColors f w (neighborColor G v f b) ∧
      3 ≤ numNeighbors f w (neighborColor G v f a) := by
  let i := neighborColor G v f a
  let β := neighborColor G v f b
  let x := remainingVertex G v a
  let y := remainingVertex G v b
  let K := twoColorGraph f i β
  by_contra! missing
  obtain ⟨smallU, smallY, none⟩ := missing
  have other {w z : Deleted v} (h : f w = β) (edge : K.Adj w z) : f z = i :=
    edge.2.2.resolve_right (fun zz => f.valid edge.1 (h.trans zz.symm))
  have first : (K.neighborSet x).Subsingleton := by
    have one := low_endpoint_unique G v deg hnc f a (pure x rfl) β ab
    intro z hz w hw
    exact one.unique hz hw
  have last : (K.neighborSet y).Subsingleton := by
    intro z ez w ew
    by_contra ne
    have n := two_le_of_distinct_neighbors f y z w i ez.1 ew.1 ne (other rfl ez) (other rfl ew)
    exact (Nat.not_le_of_lt smallY) n
  have xy : x ≠ y := fun eq => ab (congrArg f eq)
  have noBranch : NoBranchAtSeparator K x y := by
    intro w nx ny cut r s t er es et
    by_cases rs : r = s
    · exact Or.inl rs
    by_cases rt : r = t
    · exact Or.inr (Or.inl rt)
    by_cases st : s = t
    · exact Or.inr (Or.inr st)
    exfalso
    rcases er.2.1 with wi | wb
    · have degW := (deleted_degree_le G v w).trans (pure w wi).le
      exact cut (two_color_path_avoids_branch G v deg hnc f a b w nx.symm ny.symm wi degW
        (three_other_neighbors f i β w r s t wi er es et rs rt st))
    · have see := seesOther_of_exists f w β (separator_sees_colors G v deg hnc f a b w nx.symm ny.symm cut
          ⟨r, er.1, other wb er⟩)
      have comm := twoColorGraph_comm f β i
      have three := three_other_neighbors f β i w r s t wb (by rwa [comm]) (by rwa [comm]) (by rwa [comm]) rs rt st
      have bound := none w wb see
      change 3 ≤ numNeighbors f w i at three
      exact (Nat.not_le_of_lt bound) three
  obtain ⟨p, _, shortest, cover, _⟩ := leaf_component_is_path K x y xy
    (two_color_neighbor_path G v deg hnc f a b) first last noBranch
  have nx : u ≠ x := fun eq => ab ((congrArg f eq).symm.trans fu)
  obtain ⟨_, r, s, er, es, ne⟩ := path_interior p shortest cover u member nx uy
  have n := two_le_of_distinct_neighbors f u r s i er.1 es.1 ne (other fu er) (other fu es)
  exact (Nat.not_le_of_lt smallU) n

private theorem sum_numNeighbors {A : Type*} [Fintype A] {J : SimpleGraph A} [DecidableRel J.Adj]
    (f : J.Coloring (Fin 5)) (u : A) : (∑ l, numNeighbors f u l) = J.degree u := by
  simpa [numNeighbors] using sum_card_fiberwise_eq_card_filter (J.neighborFinset u) (univ : Finset (Fin 5)) f

/-- Four colors have a mandatory first occurrence. Every charged color
in T accounts for q additional occurrences. -/
theorem palette_weight (n : Fin 5 → ℕ) (β : Fin 5) (see : ∀ l, l ≠ β → 0 < n l)
    (T : Finset (Fin 5)) (avoid : β ∉ T) (q : ℕ) (count : ∀ l ∈ T, 1 + q ≤ n l) :
    4 + q * T.card ≤ ∑ l, n l := by
  classical
  let other := univ.erase β
  have sub : T ⊆ other := by
    intro l hl
    exact mem_erase.mpr ⟨fun e => avoid (e ▸ hl), mem_univ _⟩
  have extra : q * T.card ≤ ∑ l ∈ other, (n l - 1) := by
    calc
      q * T.card = ∑ _l ∈ T, q := by simp [Nat.mul_comm]
      _ ≤ ∑ l ∈ T, (n l - 1) := sum_le_sum (by intro l hl; have := count l hl; omega)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have size : other.card = 4 := by simp [other]
  have base : (∑ l ∈ other, n l) = 4 + ∑ l ∈ other, (n l - 1) := by
    calc
      (∑ l ∈ other, n l) = ∑ l ∈ other, (1 + (n l - 1)) := by
        apply sum_congr rfl
        intro l hl
        have := see l (mem_erase.mp hl).1
        omega
      _ = _ := by simp [sum_add_distrib, size]
  have bound : (∑ l ∈ other, n l) ≤ ∑ l, n l :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
  omega

private theorem deleted_root_degree (v : V) (a : G.neighborSet v) :
    (G.induce {w : V | w ≠ v}).degree (remainingVertex G v a) + 1 ≤ G.degree a.1 := by
  classical
  let J := G.induce {w : V | w ≠ v}
  let x := remainingVertex G v a
  let map : Option (J.neighborSet x) → G.neighborSet a.1
    | none => ⟨v, (show G.Adj v a.1 from a.2).symm⟩
    | some z => ⟨z.1.1, z.2⟩
  have inj : Function.Injective map := by
    intro r s eq
    have vals := congrArg (fun t : G.neighborSet a.1 => t.1) eq
    cases r with
    | none =>
      cases s with
      | none => rfl
      | some t => exact (t.1.2 vals.symm).elim
    | some r =>
      cases s with
      | none => exact (r.1.2 vals).elim
      | some t =>
        apply congrArg some
        exact Subtype.ext (Subtype.ext vals)
  have h := Fintype.card_le_of_injective map inj
  simpa only [Fintype.card_option, G.card_neighborSet_eq_degree, J.card_neighborSet_eq_degree] using h

/-- Assign each selected color to a vertex of color β that pays for it
from its excess above five. The two distinguished vertices need two
neighbors of the assigned color, and every other witness needs three. -/
theorem charged_colors_le_excess (v : V) (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5))
    (b : G.neighborSet v) (u : Deleted v) (β c : Fin 5) (S : Finset (Fin 5))
    (distinct : c ≠ β) (skipβ : β ∉ S) (skipC : c ∉ S)
    (uSee : SeesOtherColors f u β) (uTwo : 2 ≤ numNeighbors f u c)
    (ySee : SeesOtherColors f (remainingVertex G v b) β)
    (available : ∀ l ∈ S, ∃ w : Deleted v, f w = β ∧ 2 ≤ numNeighbors f w l ∧
      (w = u ∨ w = remainingVertex G v b ∨ (SeesOtherColors f w β ∧ 3 ≤ numNeighbors f w l))) :
    S.card ≤ ∑ w ∈ univ.filter (fun z : Deleted v => f z = β), (G.degree w.1 - 5) := by
  classical
  let y := remainingVertex G v b
  let B := univ.filter (fun z : Deleted v => f z = β)
  have all (l : Fin 5) : ∃ w : Deleted v, l ∈ S → f w = β ∧ 2 ≤ numNeighbors f w l ∧
      (w = u ∨ w = y ∨ (SeesOtherColors f w β ∧ 3 ≤ numNeighbors f w l)) := by
    by_cases h : l ∈ S
    · obtain ⟨w, hw⟩ := available l h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨u, fun hl => (h hl).elim⟩
  choose dest paid using all
  let T (w : Deleted v) := S.filter (fun l => dest l = w)
  have member {w : Deleted v} {l : Fin 5} (hl : l ∈ T w) :
      2 ≤ numNeighbors f w l ∧ (w = u ∨ w = y ∨ (SeesOtherColors f w β ∧ 3 ≤ numNeighbors f w l)) := by
    obtain ⟨ls, lw⟩ := mem_filter.mp hl
    exact lw ▸ (paid l ls).2
  have per (w : Deleted v) : (T w).card ≤ G.degree w.1 - 5 := by
    have skip : β ∉ T w := fun h => skipβ (mem_filter.mp h).1
    have de := deleted_degree_le G v w
    by_cases wu : w = u
    · subst w
      have nc : c ∉ T u := fun h => skipC (mem_filter.mp h).1
      have block := palette_weight (numNeighbors f u) β uSee (insert c (T u))
        (by simp [distinct.symm, skip]) 1 (by
          intro l hl
          rcases mem_insert.mp hl with eq | h
          · exact eq ▸ uTwo
          · exact (member h).1)
      rw [card_insert_of_notMem nc, Nat.one_mul, sum_numNeighbors] at block
      omega
    by_cases wy : w = y
    · subst w
      have block := palette_weight (numNeighbors f y) β ySee (T y) skip 1 (fun l h => (member h).1)
      rw [Nat.one_mul, sum_numNeighbors] at block
      have root := deleted_root_degree G v b
      change (G.induce {z : V | z ≠ v}).degree y + 1 ≤ G.degree y.1 at root
      omega
    by_cases nonempty : (T w).Nonempty
    · have heavy {l : Fin 5} (h : l ∈ T w) : SeesOtherColors f w β ∧ 3 ≤ numNeighbors f w l :=
        ((member h).2.resolve_left wu).resolve_left wy
      obtain ⟨l, hl⟩ := nonempty
      have block := palette_weight (numNeighbors f w) β (heavy hl).1 (T w) skip 2
        (fun j h => (heavy h).2)
      rw [sum_numNeighbors] at block
      have positive := card_pos.mpr (show (T w).Nonempty from ⟨l, hl⟩)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty, card_empty]
      exact Nat.zero_le _
  have allB : S.filter (fun l => dest l ∈ B) = S := by
    apply filter_true_of_mem
    intro l hl
    exact mem_filter.mpr ⟨mem_univ _, (paid l hl).1⟩
  have total := sum_card_fiberwise_eq_card_filter S B dest
  rw [allB] at total
  calc
    S.card = ∑ w ∈ B, (T w).card := total.symm
    _ ≤ _ := sum_le_sum (fun w _ => per w)

theorem pure_colors_clique (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5)) (P : Finset (Fin 5)) (many : 3 ≤ P.card)
    (pure : ∀ w : Deleted v, f w ∈ P → G.degree w.1 = 5) (a b : G.neighborSet v)
    (ha : neighborColor G v f a ∈ P) (hb : neighborColor G v f b ∈ P)
    (ab : neighborColor G v f a ≠ neighborColor G v f b) : G.Adj a.1 b.1 := by
  let i := neighborColor G v f a
  let j := neighborColor G v f b
  have lt : ({i,j} : Finset (Fin 5)).card < P.card := lt_of_le_of_lt card_le_two (by omega)
  obtain ⟨k, hk, outside⟩ := exists_mem_notMem_of_card_lt_card lt
  have nk : k ≠ i ∧ k ≠ j := by simpa using outside
  obtain ⟨c, hc⟩ := (neighbor_colors_bijective G v deg hnc f).2 k
  apply pure_neighbors_adjacent G v deg hnc f a b c ab
  · rw [hc]
    exact nk.1.symm
  · rw [hc]
    exact nk.2.symm
  · intro w color
    apply pure
    rcases color with h | h | h
    · exact h.symm ▸ ha
    · exact h.symm ▸ hb
    · exact (h.trans hc).symm ▸ hk

/-- The mixed-color witnesses force |P|−1 units of degree excess at vertices
of color β whenever the β-root is not adjacent to a representative in P. -/
theorem beta_excess_lower (v : V) (deg : G.degree v = 5) (hnc : ¬ G.Colorable 5)
    (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5)) (P : Finset (Fin 5)) (many : 3 ≤ P.card)
    (pure : ∀ w : Deleted v, f w ∈ P → G.degree w.1 = 5) (c b : G.neighborSet v)
    (hc : neighborColor G v f c ∈ P) (cb : neighborColor G v f c ≠ neighborColor G v f b)
    (nonadj : ¬ G.Adj c.1 b.1) :
    P.card - 1 ≤ ∑ w ∈ univ.filter (fun z : Deleted v => f z = neighborColor G v f b), (G.degree w.1 - 5) := by
  classical
  let s := neighborColor G v f c
  let β := neighborColor G v f b
  let S := P.erase s
  have low : G.degree c.1 = 5 := pure (remainingVertex G v c) hc
  have nb : β ∉ P := fun h => nonadj (pure_colors_clique G v deg hnc f P many pure c b hc h cb)
  have skipB : β ∉ S := fun h => nb (mem_erase.mp h).2
  have skipC : s ∉ S := notMem_erase _ _
  obtain ⟨u, cu, fu, uy, two, see⟩ := distinguished_beta_vertex G v deg hnc f c b cb low nonadj
  have sb := seesOther_of_exists f (remainingVertex G v b) β
    (fun l ne => neighbor_sees_other_color G v deg hnc f b l ne.symm)
  have enough := charged_colors_le_excess G v f b u β s S cb skipB skipC (seesOther_of_exists f u β see) two sb
  rw [← card_erase_of_mem hc]
  apply enough
  intro l hl
  obtain ⟨ls, lp⟩ := mem_erase.mp hl
  have lb : l ≠ β := fun e => nb (e ▸ lp)
  obtain ⟨d, hd⟩ := (neighbor_colors_bijective G v deg hnc f).2 l
  have dc : neighborColor G v f d ≠ s := fun e => ls (hd.symm.trans e)
  have db : neighborColor G v f d ≠ β := fun e => lb (hd.symm.trans e)
  have dp : neighborColor G v f d ∈ P := hd.symm ▸ lp
  have cd := pure_colors_clique G v deg hnc f P many pure c d hc dp dc.symm
  have hit := beta_neighbor_in_component G v deg hnc f b d c cb.symm dc low cd u cu fu
  rw [twoColorGraph_comm f (neighborColor G v f b) (neighborColor G v f d)] at hit
  have path := (two_color_neighbor_path G v deg hnc f d b).trans hit
  have cases' := mixed_color_charge G v deg hnc f d b db (fun w color => pure w (color.symm ▸ dp)) u fu uy path
  rw [hd] at cases'
  rcases cases' with uCharge | bCharge | ⟨w, wb, sw, three⟩
  · exact ⟨u, fu, uCharge, Or.inl rfl⟩
  · exact ⟨remainingVertex G v b, rfl, bCharge, Or.inr (Or.inl rfl)⟩
  · exact ⟨w, wb, (show 2 ≤ 3 by decide).trans three, Or.inr (Or.inr ⟨sw, three⟩)⟩

/-- Every other impure color contributes excess at a distinct vertex
outside the β-class. Combined with the β-class this forces total excess three. -/
theorem global_excess (v : V) (f : (G.induce {w : V | w ≠ v}).Coloring (Fin 5))
    (P : Finset (Fin 5)) (β : Fin 5) (many : 3 ≤ P.card)
    (witness : ∀ l, l ∉ P → ∃ w : Deleted v, f w = l ∧ 6 ≤ G.degree w.1)
    (lower : P.card - 1 ≤ ∑ w ∈ univ.filter (fun z : Deleted v => f z = β), (G.degree w.1 - 5)) :
    3 ≤ ∑ w, (G.degree w - 5) := by
  classical
  let e (w : V) := G.degree w - 5
  let B := univ.filter (fun z : Deleted v => f z = β)
  let O := univ.filter (fun z : Deleted v => f z ≠ β ∧ 6 ≤ G.degree z.1)
  let colors := univ \ insert β P
  have sub : colors ⊆ O.image f := by
    intro l hl
    have out : l ≠ β ∧ l ∉ P := by simpa using (mem_sdiff.mp hl).2
    obtain ⟨w, fw, high⟩ := witness l out.2
    exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, fun h => out.1 (fw.symm.trans h), high⟩, fw⟩
  have high : O.card ≤ ∑ w ∈ O, e w.1 := by
    calc
      O.card = ∑ _w ∈ O, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro w hw
        have := (mem_filter.mp hw).2.2
        dsimp [e]
        omega
  have count : colors.card ≤ O.card := (card_le_card sub).trans card_image_le
  have disj : Disjoint B O := disjoint_left.mpr (by
    intro w hb ho
    exact (mem_filter.mp ho).2.1 (mem_filter.mp hb).2)
  let inclusion : Deleted v ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have bounds : (∑ w ∈ B, e w.1) + (∑ w ∈ O, e w.1) ≤ ∑ w, e w := by
    calc
      _ = ∑ w ∈ B ∪ O, e w.1 := (sum_union disj).symm
      _ ≤ ∑ w : Deleted v, e w.1 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ = ∑ w ∈ univ.map inclusion, e w := by rw [sum_map]; rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
  have rest : colors.card = 5 - (insert β P).card := by
    rw [show colors = univ \ insert β P from rfl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hb := card_insert_le β P
  change P.card - 1 ≤ ∑ w ∈ B, e w.1 at lower
  change 3 ≤ ∑ w, e w
  omega

/-- Dirac's density bound specialized to the registered vertex-critical
statement. The excess argument follows Kronk and Mitchem, with the last two
counts combined by assigning each pure color to a β-vertex. -/
theorem dirac_bound : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.H1 := by
  classical
  intro V' _ _ J _ order hnc critical
  by_contra! small
  obtain ⟨total, _, v, deg⟩ := few_high_vertices J order hnc critical small
  obtain ⟨f⟩ := critical v
  let P : Finset (Fin 5) := univ.filter (fun l => ∀ w : Deleted v, f w = l → J.degree w.1 = 5)
  have pure (w : Deleted v) (hw : f w ∈ P) : J.degree w.1 = 5 := (mem_filter.mp hw).2 w rfl
  obtain ⟨P₀, n₀, pure₀⟩ := three_low_colors J order hnc critical small v f
  have sub : P₀ ⊆ P := by
    intro l hl
    exact mem_filter.mpr ⟨mem_univ _, fun w hw => pure₀ w (hw.symm ▸ hl)⟩
  have many : 3 ≤ P.card := n₀.trans (card_le_card sub)
  have witness (l : Fin 5) (out : l ∉ P) : ∃ w : Deleted v, f w = l ∧ 6 ≤ J.degree w.1 := by
    have missing : ¬ ∀ w : Deleted v, f w = l → J.degree w.1 = 5 :=
      fun h => out (mem_filter.mpr ⟨mem_univ _, h⟩)
    push_neg at missing
    obtain ⟨w, fw, ne⟩ := missing
    have lo := OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.min_degree_ge_five J hnc critical w.1
    exact ⟨w, fw, by omega⟩
  obtain ⟨a, b, ne, nonadj⟩ := exists_nonadjacent_neighbors J order v deg critical
  have bij := neighbor_colors_bijective J v deg hnc f
  have ab : neighborColor J v f a ≠ neighborColor J v f b := fun e => ne (bij.1 e)
  obtain ⟨k, ka, kb, pk, onceA, onceB⟩ := good_third_color J order hnc critical small v deg f a b ab
  obtain ⟨c, hc⟩ := bij.2 k
  have cp : neighborColor J v f c ∈ P := mem_filter.mpr ⟨mem_univ _, fun w hw => pk w (hw.trans hc)⟩
  have ca : neighborColor J v f c ≠ neighborColor J v f a := fun h => ka (hc.symm.trans h)
  have cb : neighborColor J v f c ≠ neighborColor J v f b := fun h => kb (hc.symm.trans h)
  have bad := good_third_not_adjacent_both J v deg hnc f a b c ab ca.symm cb.symm nonadj
    (pure (remainingVertex J v c) cp) (by simpa only [hc] using onceA) (by simpa only [hc] using onceB)
  have contradiction (z : J.neighborSet v) (cz : neighborColor J v f c ≠ neighborColor J v f z)
      (noEdge : ¬ J.Adj c.1 z.1) : False := by
    have pay := beta_excess_lower J v deg hnc f P many pure c z cp cz noEdge
    have bd := global_excess J v f P (neighborColor J v f z) many witness pay
    omega
  by_cases edge : J.Adj c.1 a.1
  · exact contradiction b cb (fun e => bad ⟨edge, e⟩)
  · exact contradiction a ca edge

end DiracBridge


theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.H1 := DiracBridge.dirac_bound
