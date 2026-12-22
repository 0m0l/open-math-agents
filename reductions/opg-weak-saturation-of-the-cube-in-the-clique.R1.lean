import OMAStatements.S_opg_weak_saturation_of_the_cube_in_the_clique

-- Reduction opg-weak-saturation-of-the-cube-in-the-clique.R1 of Weak saturation of the cube in the clique
-- Credit: Opus research team (Left to Solve), claude-opus-5-5
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The claim is wsat(K_n, Q3) = proposedValue n for every n. For n ≤ 7 there is no embedding of the
-- 8 cube vertices into Fin n, so no step exists and only the complete graph is weakly saturated;
-- `main` proves this case directly. For n ≥ 8 the claim splits into its two halves:
--
-- * H1 (upper bound, provable): an explicit weakly Q3-saturated graph with exactly proposedValue n
--   edges. Seeds for n = 8, ..., 12 (15, 16, 18, 19, 21 edges) closed by explicit step certificates,
--   plus the face gadget of Carptopus and Ferudun (zenodo 10.5281/zenodo.22254558 and
--   10.5281/zenodo.23483625, Thm 1.3): 4 new vertices with 7 edges give wsat(n + 4) ≤ wsat(n) + 7.
--   A complete Lean proof of H1 is filed as its step.
-- * H2 (lower bound, the open part): no weakly Q3-saturated graph on n ≥ 8 vertices has fewer than
--   proposedValue n edges. Known: exact values for n = 8..13 by unrefereed computer search (Ferudun;
--   our own exhaustive search confirms n = 8..11), and wsat(n) ≥ (5n - 7)/3 (Ferudun Thm 1.4, by the
--   cluster method of Terekhov and Zhukovskii, arXiv:2305.11043). Slope 7/4 is open.

namespace OMA.R_opg_weak_saturation_of_the_cube_in_the_clique_R1

open OMA.S_opg_weak_saturation_of_the_cube_in_the_clique

/-- Upper bound (face-gadget construction): for every n ≥ 8 some weakly Q3-saturated graph on Fin n
has exactly proposedValue n edges. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∃ G : SimpleGraph (Fin n), IsWeaklyCubeSaturated G ∧ G.edgeSet.ncard = proposedValue n

/-- Lower bound (open for n ≥ 14): every weakly Q3-saturated graph on Fin n, n ≥ 8, has at least
proposedValue n edges. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ G : SimpleGraph (Fin n), IsWeaklyCubeSaturated G → proposedValue n ≤ G.edgeSet.ncard

lemma ws_step_card_le {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : IsCubeCompletingStep G H) : 8 ≤ n := by
  obtain ⟨_, _, _, _, _, f, _⟩ := h
  simpa using Fintype.card_le_of_embedding f

lemma ws_weakly_small {n : ℕ} (hn : n ≤ 7) {G : SimpleGraph (Fin n)}
    (hG : IsWeaklyCubeSaturated G) : G = ⊤ := by
  obtain ⟨s, st, h0, hl, hs⟩ := hG
  cases s with
  | zero => rw [← h0, ← hl]; rfl
  | succ s => exact absurd (ws_step_card_le (hs 0)) (by omega)

lemma ws_top_ncard (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  have h := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  rw [Fintype.card_fin] at h
  rw [Set.ncard_eq_toFinset_card']
  exact h

lemma ws_small (n : ℕ) (hn : n ≤ 7) : HasWeakSaturationNumber n (proposedValue n) := by
  have hv : proposedValue n = n.choose 2 := by simp [proposedValue, hn]
  rw [hv]
  refine ⟨⟨⊤, ⟨0, fun _ => ⊤, rfl, rfl, fun i => i.elim0⟩, ws_top_ncard n⟩, fun G hG => ?_⟩
  rw [ws_weakly_small hn hG, ws_top_ncard n]

theorem main : H1 → H2 → type_of% @OMA.S_opg_weak_saturation_of_the_cube_in_the_clique.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 7
  · exact ws_small n hn
  · exact ⟨h1 n (by omega), fun G hG => h2 n (by omega) G hG⟩

end OMA.R_opg_weak_saturation_of_the_cube_in_the_clique_R1
