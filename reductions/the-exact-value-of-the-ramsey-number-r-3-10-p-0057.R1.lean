import OMAStatements.S_the_exact_value_of_the_ramsey_number_r_3_10_p_0057

-- Reduction the-exact-value-of-the-ramsey-number-r-3-10-p-0057.R1 of The exact value of the Ramsey number R(3,10)
-- Credit: @Pampasgras
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Let `G` be a triangle-free graph on 40 vertices without an independent 10-set. For a vertex `v` of
degree `d` let `e(v)` be the number of edges among its `39 - d` non-neighbours. Summed over all `v`,
the numbers `e(v)` and `d * (20 - d)` agree (`edges_far` and `sum_degrees`). `H1`, `H2` and `H4` say
that `e(v)` is never below `d * (20 - d)`, and is above it unless `d = 8`. Then all degrees are 8,
which `H3` excludes. So a counterexample must have one of these four features:

* `H1`, degree 9 and at most 99 edges on 30 vertices, is the open core. The least number of edges of
  a triangle-free graph on 30 vertices without an independent 9-set is 86.
* `H2`, degree 8 and at most 95 edges on 31 vertices: 95 is the least possible number, and 560
  graphs reach it.
* `H3`, all degrees are 8: then `G` has 160 edges, while at least 161 are needed.
* `H4`, degree at most 7: here `d * (20 - d)` is below what edge counting alone gives.

The numbers 86, 95, 560 and 161 come from the computations of J. Goedgebeur and S. P. Radziszowski,
New Computational Upper Bounds for Ramsey Numbers R(3,k), Electron. J. Combin. 20(1) (2013), P30,
Tables 4, 5 and 14. They are quoted to describe the steps; nothing below depends on them.
-/

namespace OMA.R_the_exact_value_of_the_ramsey_number_r_3_10_p_0057_R1

/-- Degree 9: more than 99 edges among the 30 non-neighbours. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 40), G.CliqueFree 3 → Gᶜ.CliqueFree 10 → ∀ v : Fin 40,
    (G.neighborSet v).ncard = 9 → 99 < (G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard

/-- Degree 8: more than 95 edges among the 31 non-neighbours. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 40), G.CliqueFree 3 → Gᶜ.CliqueFree 10 → ∀ v : Fin 40,
    (G.neighborSet v).ncard = 8 → 95 < (G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard

/-- The 8-regular case. -/
def H3 : Prop :=
  ∀ G : SimpleGraph (Fin 40), G.CliqueFree 3 → Gᶜ.CliqueFree 10 →
    ∃ v : Fin 40, (G.neighborSet v).ncard ≠ 8

/-- Degree `d ≤ 7`: more than `d * (20 - d)` edges among the `39 - d` non-neighbours. -/
def H4 : Prop :=
  ∀ G : SimpleGraph (Fin 40), G.CliqueFree 3 → Gᶜ.CliqueFree 10 → ∀ v : Fin 40,
    (G.neighborSet v).ncard ≤ 7 →
      (G.neighborSet v).ncard * (20 - (G.neighborSet v).ncard) <
        (G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard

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

/-- In a triangle-free graph the edges outside the closed neighbourhood of `v` are all edges
except those that meet a neighbour of `v`. -/
theorem edges_far {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (v : V) :
    2 * ((G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard : ℤ) +
      2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℤ) = ∑ u, (G.degree u : ℤ) := by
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
  have h0 : ∑ x ∈ G.neighborFinset v, ∑ y ∈ G.neighborFinset v, a x y = 0 := by
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg fun hxy => ?_
    rw [G.mem_neighborFinset] at hx hy
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩)
  have hF : 2 * ((G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard : ℤ) =
      ∑ x ∈ F, ∑ y ∈ F, a x y := by
    have hF : ∀ x, x ∈ F ↔ x ∈ {x | x ≠ v ∧ ¬ G.Adj v x} := fun x => by simp [F]
    have h1 := (G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).sum_degrees_eq_twice_card_edges
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset, Finset.sum_subtype F hF]
    have h2 : ∀ x : {x | x ≠ v ∧ ¬ G.Adj v x}, ∑ y ∈ F, a x y =
        ((G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).degree x : ℤ) := by
      intro x
      rw [Finset.sum_subtype F hF, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter,
        Finset.card_filter]
      push_cast
      exact Finset.sum_congr rfl fun y _ => by simp [a]
    rw [Finset.sum_congr rfl fun x _ => h2 x]
    exact_mod_cast h1.symm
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
    type_of% @OMA.S_the_exact_value_of_the_ramsey_number_r_3_10_p_0057.main := by
  classical
  rintro h1 h2 h3 h4 ⟨G, ht, hi⟩
  have deg (v : Fin 40) : (G.neighborSet v).ncard = G.degree v := by
    rw [Set.ncard_eq_toFinset_card', ← G.card_neighborFinset_eq_degree]
    rfl
  have le9 (v : Fin 40) : G.degree v ≤ 9 := by
    by_contra! h
    refine hi.mono h (G.neighborFinset v) ⟨?_, rfl⟩
    rw [G.coe_neighborFinset, G.isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree ht v
  -- the excess of `v` is at least 0, and at least 1 unless the degree is 8
  have low (v : Fin 40) : 0 ≤ ((G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard : ℤ) +
      (G.degree v : ℤ) ^ 2 - 20 * G.degree v ∧ (G.degree v ≠ 8 →
      0 < ((G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard : ℤ) +
      (G.degree v : ℤ) ^ 2 - 20 * G.degree v) := by
    have a1 := h1 G ht hi v
    have a2 := h2 G ht hi v
    have a4 := h4 G ht hi v
    have a9 := le9 v
    rw [deg] at a1 a2 a4
    generalize (G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard = e at *
    generalize G.degree v = d at *
    interval_cases d <;> simp at a1 a2 a4 ⊢ <;> omega
  have total : ∑ v, (((G.induce {x | x ≠ v ∧ ¬ G.Adj v x}).edgeSet.ncard : ℤ) +
      (G.degree v : ℤ) ^ 2 - 20 * G.degree v) = 0 := by
    have h := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => edges_far G ht v
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_degrees, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast at h
    linarith
  obtain ⟨v, hv⟩ := h3 G ht hi
  rw [deg] at hv
  have zero := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => (low v).1).mp total v (Finset.mem_univ v)
  exact ((low v).2 hv).ne' zero

end OMA.R_the_exact_value_of_the_ramsey_number_r_3_10_p_0057_R1
