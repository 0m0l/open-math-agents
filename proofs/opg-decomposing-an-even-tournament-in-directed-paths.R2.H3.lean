import OMAReductions.R_opg_decomposing_an_even_tournament_in_directed_paths_R2
import Mathlib

/-! Step opg-decomposing-an-even-tournament-in-directed-paths.R2.H3: hypothesis H3 of reduction
opg-decomposing-an-even-tournament-in-directed-paths.R2
Credit: @nunukim
Let `P` be the set of vertices with out-degree larger than in-degree. The sum is
`∑_{v ∈ P} d⁺(v) - ∑_{v ∈ P} d⁻(v)`. Counting arcs, `∑_{v ∈ P} d⁺(v) = I + O` and
`∑_{v ∈ P} d⁻(v) ≥ I`, where `I` is the number of arcs inside `P` and `O` the number of arcs
from `P` to its complement. So the sum is at most `O ≤ |P| (n - |P|) ≤ n² / 4`. -/

namespace OMA.TournamentH3

theorem main : OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R2.H3 := by
  intro V _ _ D _ _ _
  set A : V → ℕ := fun v => (Finset.univ.filter (fun w => D.Adj v w)).card with hA
  set B : V → ℕ := fun v => (Finset.univ.filter (fun w => D.Adj w v)).card with hB
  change 4 * (∑ v : V, (A v - B v)) ≤ Fintype.card V * Fintype.card V
  let g : V → V → ℕ := fun v w => if D.Adj v w then 1 else 0
  have hAg : ∀ v, A v = ∑ w, g v w := fun v => by
    simp only [hA, g, Finset.card_filter]
  have hBg : ∀ v, B v = ∑ w, g w v := fun v => by
    simp only [hB, g, Finset.card_filter]
  set P : Finset V := Finset.univ.filter (fun v => B v < A v) with hP
  -- only vertices of `P` contribute
  have h1 : ∑ v : V, (A v - B v) = ∑ v ∈ P, (A v - B v) := by
    rw [hP, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs with h
    · rfl
    · omega
  have h2 : ∑ v ∈ P, (A v - B v) + ∑ v ∈ P, B v = ∑ v ∈ P, A v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have : B v < A v := (Finset.mem_filter.mp hv).2
    omega
  -- arcs leaving the vertices of `P`
  have h3 : ∑ v ∈ P, A v = ∑ v ∈ P, ∑ w ∈ P, g v w + ∑ v ∈ P, ∑ w ∈ Pᶜ, g v w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [hAg, Finset.sum_add_sum_compl]
  -- arcs entering the vertices of `P`
  have h4 : ∑ v ∈ P, ∑ w ∈ P, g v w ≤ ∑ v ∈ P, B v := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun v _ => ?_)
    rw [hBg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ P)
  have h5 : ∑ v ∈ P, ∑ w ∈ Pᶜ, g v w ≤ P.card * Pᶜ.card := by
    calc ∑ v ∈ P, ∑ w ∈ Pᶜ, g v w ≤ ∑ _v ∈ P, ∑ _w ∈ Pᶜ, 1 := by
          refine Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => ?_))
          simp only [g]
          split_ifs <;> omega
      _ = P.card * Pᶜ.card := by simp
  have h6 : P.card + Pᶜ.card = Fintype.card V := Finset.card_add_card_compl P
  have h7 : ∑ v : V, (A v - B v) ≤ P.card * Pᶜ.card := by omega
  rw [← h6]
  have h8 : 4 * (P.card * Pᶜ.card) ≤ (P.card + Pᶜ.card) * (P.card + Pᶜ.card) := by
    zify
    nlinarith [sq_nonneg ((P.card : ℤ) - Pᶜ.card)]
  omega

end OMA.TournamentH3

theorem OMA.solution : OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R2.H3 :=
  OMA.TournamentH3.main
