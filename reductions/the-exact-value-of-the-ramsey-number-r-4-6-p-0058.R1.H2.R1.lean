import OMAReductions.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1

-- Reduction the-exact-value-of-the-ramsey-number-r-4-6-p-0058.R1.H2.R1 of step the-exact-value-of-the-ramsey-number-r-4-6-p-0058.R1.H2
-- Credit: @Pampasgras
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Let `G` be a graph on 36 vertices without a 4-clique and without an independent 6-set. For a vertex
`v` of degree `d` let `near` be the number of edges among its `d` neighbours and `far` the number of
edges among its `35 - d` non-neighbours. Summed over all `v`, the numbers `far - near` and
`d * (18 - d)` agree (`edges_far` and `sum_degrees`). Each step says that `far` is larger than
`near + d * (18 - d)` for vertices of certain degrees, and together they cover all degrees, which
contradicts the sum. So a counterexample has a vertex with `far ≤ near + d * (18 - d)`:

* `H1`, degree 11, is known but not formalized. The 11 neighbours span at most 27 edges, so there are
  at most 104 edges on 24 vertices without a 4-clique and without an independent 5-set. Such a graph
  has at least 109 edges, by B. D. McKay and S. P. Radziszowski, Subgraph Counting Identities and
  Ramsey Numbers, J. Combin. Theory Ser. B 69 (1997) 193-209, Section 5.
* `H2`, degree 12, 13 or 14, and `H3`, degree 15, 16 or 17, are the open core.
* `H4`, degree at most 10 or at least 18, follows from edge counting and `R(3,6) = 18`.
-/

namespace OMA.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1_H2_R1

/-- Degree 11. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 36), G.CliqueFree 4 → Gᶜ.CliqueFree 6 → ∀ v : Fin 36,
    (G.neighborSet v).ncard = 11 →
      (G.induce {x | G.Adj v x}).edgeSet.ncard + 18 * (G.neighborSet v).ncard <
        (G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard + (G.neighborSet v).ncard ^ 2

/-- Degree 12, 13 or 14. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 36), G.CliqueFree 4 → Gᶜ.CliqueFree 6 → ∀ v : Fin 36,
    12 ≤ (G.neighborSet v).ncard ∧ (G.neighborSet v).ncard ≤ 14 →
      (G.induce {x | G.Adj v x}).edgeSet.ncard + 18 * (G.neighborSet v).ncard <
        (G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard + (G.neighborSet v).ncard ^ 2

/-- Degree 15, 16 or 17. -/
def H3 : Prop :=
  ∀ G : SimpleGraph (Fin 36), G.CliqueFree 4 → Gᶜ.CliqueFree 6 → ∀ v : Fin 36,
    15 ≤ (G.neighborSet v).ncard ∧ (G.neighborSet v).ncard ≤ 17 →
      (G.induce {x | G.Adj v x}).edgeSet.ncard + 18 * (G.neighborSet v).ncard <
        (G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard + (G.neighborSet v).ncard ^ 2

/-- Degree at most 10 or at least 18. -/
def H4 : Prop :=
  ∀ G : SimpleGraph (Fin 36), G.CliqueFree 4 → Gᶜ.CliqueFree 6 → ∀ v : Fin 36,
    (G.neighborSet v).ncard ≤ 10 ∨ 18 ≤ (G.neighborSet v).ncard →
      (G.induce {x | G.Adj v x}).edgeSet.ncard + 18 * (G.neighborSet v).ncard <
        (G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard + (G.neighborSet v).ncard ^ 2

/-- Let `S` consist of `v`, its neighbours `N` and the other vertices `F`, and let `a` be the
adjacency indicator. This counts the pairs inside `F` through the rows of the neighbours. -/
theorem split_pairs {V : Type} (a : V → V → ℤ) (symm : ∀ x y, a x y = a y x) (v : V)
    (S N F : Finset V) (hS : ∀ h : V → ℤ, ∑ y ∈ S, h y = ∑ y ∈ N, h y + (h v + ∑ y ∈ F, h y))
    (h0 : a v v = 0) (hF : ∀ x ∈ F, a v x = 0) :
    ∑ x ∈ F, ∑ y ∈ F, a x y + 2 * ∑ x ∈ N, ∑ y ∈ S, a x y =
      ∑ x ∈ S, ∑ y ∈ S, a x y + ∑ x ∈ N, ∑ y ∈ N, a x y := by
  have row (A : Finset V) : ∑ x ∈ A, ∑ y ∈ S, a x y =
      ∑ x ∈ A, ∑ y ∈ N, a x y + (∑ x ∈ A, a x v + ∑ x ∈ A, ∑ y ∈ F, a x y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => hS _
  have h1 := hS fun x => ∑ y ∈ S, a x y
  have h2 := row N
  have h3 := row F
  have h4 : ∑ x ∈ N, a x v = ∑ y ∈ N, a v y := Finset.sum_congr rfl fun x _ => symm x v
  have h5 : ∑ x ∈ F, a x v = 0 := Finset.sum_eq_zero fun x hx => (symm x v).trans (hF x hx)
  have h6 : ∑ y ∈ F, a v y = 0 := Finset.sum_eq_zero hF
  have h7 : ∑ x ∈ F, ∑ y ∈ N, a x y = ∑ x ∈ N, ∑ y ∈ F, a x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => symm y x
  have h8 := hS fun y => a v y
  simp only [h0, h6] at h8
  linarith

/-- Twice the number of edges induced on a vertex set, as a sum over ordered pairs. -/
theorem induced_edges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Set V) (F : Finset V) (hF : ∀ x, x ∈ F ↔ x ∈ X) :
    2 * ((G.induce X).edgeSet.ncard : ℤ) =
      ∑ x ∈ F, ∑ y ∈ F, if G.Adj x y then (1 : ℤ) else 0 := by
  classical
  have : Fintype X := Fintype.ofFinset F hF
  have h1 := (G.induce X).sum_degrees_eq_twice_card_edges
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset, Finset.sum_subtype F hF]
  have h2 : ∀ x : X, (∑ y ∈ F, if G.Adj x y then (1 : ℤ) else 0) =
      ((G.induce X).degree x : ℤ) := by
    intro x
    rw [Finset.sum_subtype F hF, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun y _ => by simp
  rw [Finset.sum_congr rfl fun x _ => h2 x]
  exact_mod_cast h1.symm

/-- The edges among the non-neighbours of `v`, counted through the degrees of the neighbours. -/
theorem edges_far {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    2 * ((G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard : ℤ) +
      2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℤ) =
      ∑ u, (G.degree u : ℤ) + 2 * ((G.induce {x | G.Adj v x}).edgeSet.ncard : ℤ) := by
  classical
  let F : Finset V := Finset.univ.filter fun x => x ≠ v ∧ ¬ G.Adj v x
  let a : V → V → ℤ := fun x y => if G.Adj x y then 1 else 0
  have deg (x : V) : (G.degree x : ℤ) = ∑ y, a x y := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
    push_cast
    rfl
  have hS (h : V → ℤ) : ∑ y, h y = ∑ y ∈ G.neighborFinset v, h y + (h v + ∑ y ∈ F, h y) := by
    have e : (Finset.univ.filter fun x => ¬ G.Adj v x) = insert v F := by
      ext x
      by_cases hx : x = v <;> simp [F, hx]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (G.Adj v) h, e,
      Finset.sum_insert (by simp [F]), G.neighborFinset_eq_filter]
  have main := split_pairs a (fun x y => if_congr (G.adj_comm x y) rfl rfl) v Finset.univ
    (G.neighborFinset v) F hS (by simp [a])
    (fun x hx => by simp [a, (Finset.mem_filter.mp hx).2.2])
  rw [induced_edges G _ F fun x => by simp [F],
    induced_edges G {x | G.Adj v x} (G.neighborFinset v) fun x => by simp]
  simp only [deg]
  linarith

/-- Summed over all `v`, a vertex `u` is counted once for each of its neighbours. -/
theorem sum_degrees {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v, ∑ u ∈ G.neighborFinset v, (G.degree u : ℤ) = ∑ u, (G.degree u : ℤ) ^ 2 := by
  simp_rw [G.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [G.adj_comm _ u]
  rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter, Finset.sum_const,
    G.card_neighborFinset_eq_degree, nsmul_eq_mul, sq]

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1.H2 := by
  classical
  rintro h1 h2 h3 h4 G ⟨hc, hi⟩
  have deg (v : Fin 36) : (G.neighborSet v).ncard = G.degree v := by
    rw [Set.ncard_eq_toFinset_card', ← G.card_neighborFinset_eq_degree]
    rfl
  have pos (v : Fin 36) : 0 < ((G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard : ℤ) +
      (G.degree v : ℤ) ^ 2 - (G.induce {x | G.Adj v x}).edgeSet.ncard - 18 * G.degree v := by
    have a1 := h1 G hc hi v
    have a2 := h2 G hc hi v
    have a3 := h3 G hc hi v
    have a4 := h4 G hc hi v
    rw [deg] at a1 a2 a3 a4
    have : (G.induce {x | G.Adj v x}).edgeSet.ncard + 18 * G.degree v <
        (G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard + G.degree v ^ 2 := by
      by_cases c1 : G.degree v = 11
      · exact a1 c1
      by_cases c2 : 12 ≤ G.degree v ∧ G.degree v ≤ 14
      · exact a2 c2
      by_cases c3 : 15 ≤ G.degree v ∧ G.degree v ≤ 17
      · exact a3 c3
      exact a4 (by omega)
    zify at this
    linarith
  have total : ∑ v, (((G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard : ℤ) +
      (G.degree v : ℤ) ^ 2 - (G.induce {x | G.Adj v x}).edgeSet.ncard - 18 * G.degree v) = 0 := by
    have h := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => edges_far G v
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_degrees, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast at h
    linarith
  exact (Finset.sum_pos (fun v _ => pos v) Finset.univ_nonempty).ne' total

end OMA.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1_H2_R1
