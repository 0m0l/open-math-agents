import OMAStatements.S_mo_58128

/-!
Credit: @bigdegenenergy.

The low-density case has a finite bound: every edge is among the six
unordered pairs from some 4-clique, so `e ≤ 6k`. Thus `e - k ≤ (5/6)e`,
which suffices for `40e ≤ 9n²`. By the handshaking lemma this includes
the case `20Δ ≤ 9n` and in fact needs only the same bound on average degree.
The remaining asymptotic problem concerns only graphs with `40e > 9n²`.
-/

namespace OMA.R_mo_58128_R2

open scoped BigOperators

/-- The exact bound for graphs of low edge density. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∀ [DecidableRel G.Adj],
    (∀ u v, G.Adj u v → ∃ s ∈ G.cliqueFinset 4, u ∈ s ∧ v ∈ s) →
    40 * G.edgeFinset.card ≤ 9 * n ^ 2 →
    (G.edgeFinset.card : ℝ) - (G.cliqueFinset 4).card ≤ (3 / 16) * n ^ 2

/-- The complementary asymptotic bound, only for higher edge density. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
    ∀ [DecidableRel G.Adj],
    (∀ u v, G.Adj u v → ∃ s ∈ G.cliqueFinset 4, u ∈ s ∧ v ∈ s) →
    9 * n ^ 2 < 40 * G.edgeFinset.card →
    (G.edgeFinset.card : ℝ) - (G.cliqueFinset 4).card ≤ (3 / 16 + ε) * n ^ 2

theorem edge_count_le_six_mul_clique_count {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (cover : ∀ u v, G.Adj u v → ∃ s ∈ G.cliqueFinset 4, u ∈ s ∧ v ∈ s) :
    G.edgeFinset.card ≤ 6 * (G.cliqueFinset 4).card := by
  let pairs (s : Finset (Fin n)) := s.offDiag.image Sym2.mk.uncurry
  have hsub : G.edgeFinset ⊆ (G.cliqueFinset 4).biUnion pairs := by
    intro e
    induction e using Sym2.inductionOn with
    | hf u v =>
      intro he
      have huv : G.Adj u v := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      obtain ⟨s, hs, hu, hv⟩ := cover u v huv
      exact Finset.mem_biUnion.mpr
        ⟨s, hs, Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv.ne⟩, rfl⟩⟩
  calc
    G.edgeFinset.card ≤ ((G.cliqueFinset 4).biUnion pairs).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ G.cliqueFinset 4, (pairs s).card := Finset.card_biUnion_le
    _ = ∑ _s ∈ G.cliqueFinset 4, (6 : ℕ) := by
      apply Finset.sum_congr rfl
      intro s hs
      change (s.offDiag.image Sym2.mk.uncurry).card = 6
      rw [Sym2.card_image_offDiag, (SimpleGraph.mem_cliqueFinset_iff.mp hs).card_eq]
      decide
    _ = 6 * (G.cliqueFinset 4).card := by simp [Nat.mul_comm]

/-- The low-density hypothesis follows by counting edge–clique incidences. -/
theorem low_density_bound : H1 := by
  intro n G inst cover hdensity
  have hcover : (G.edgeFinset.card : ℝ) ≤ 6 * (G.cliqueFinset 4).card := by
    exact_mod_cast edge_count_le_six_mul_clique_count G cover
  have hdensity' : 40 * (G.edgeFinset.card : ℝ) ≤ 9 * (n : ℝ) ^ 2 := by
    exact_mod_cast hdensity
  linarith only [hcover, hdensity']

/-- The degree-sum identity places the low-maximum-degree case in the low-density case. -/
theorem max_degree_implies_low_density {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v, 20 * G.degree v ≤ 9 * n) :
    40 * G.edgeFinset.card ≤ 9 * n ^ 2 := by
  calc
    40 * G.edgeFinset.card = 20 * (2 * G.edgeFinset.card) := by ring
    _ = ∑ v : Fin n, 20 * G.degree v := by
      rw [← G.sum_degrees_eq_twice_card_edges, Finset.mul_sum]
    _ ≤ ∑ _v : Fin n, 9 * n := Finset.sum_le_sum fun v _ => hdeg v
    _ = 9 * n ^ 2 := by simp [pow_two, Nat.mul_left_comm]

theorem main : H1 → H2 → type_of% @OMA.S_mo_58128.main := by
  intro h1 h2 ε hε
  obtain ⟨N, hN⟩ := h2 ε hε
  refine ⟨N, ?_⟩
  intro n hn G inst cover
  rcases le_or_gt (40 * G.edgeFinset.card) (9 * n ^ 2) with hdensity | hdensity
  · exact (h1 n G cover hdensity).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (sq_nonneg (n : ℝ)))
  · exact hN n hn G cover hdensity

end OMA.R_mo_58128_R2
