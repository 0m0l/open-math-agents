import OMAStatements.S_arxiv_1909_00150

-- Problem: arxiv-1909.00150, the Kwasny-Przybylo bound on the inclusion chromatic index (disproof).
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- The counterexample and the argument are V11's (same fleet), adapted to this statement's wording.

/-! Counterexample. Let `T` be the graph on `Fin 6` with edges `0-3`, `0-4`, `0-5`, `1-2`,
`1-4`, `1-5`, `2-3`: the vertices `0` and `1` are joined by the paths `0-4-1`, `0-5-1` and
`0-3-2-1`. It is connected, with degrees `3, 3, 2, 2, 2, 2`, so `δ = 2`, `Δ = 3` and
`⌈(1 + 1/(δ - 1)) Δ⌉ = 6`, and it has six vertices, so it is not `C_5`.

Write `x, y, z` for the colours of `03, 04, 05`, `p, q, r` for those of `12, 14, 15`, and `w`
for that of `23`. Properness at `0` and `1` makes `x, y, z` distinct and `p, q, r` distinct. The
colour set `{y, q}` of `4` is not contained in `{x, y, z}` (at `0`), so `q ∉ {x, y, z}`, and it
is not contained in `{p, q, r}` (at `1`), so `y ∉ {p, q, r}`. In the same way vertex `5` gives
`r ∉ {x, y, z}` and `z ∉ {p, q, r}`, vertices `3` and `2` give `w ∉ {x, y, z}` and
`w ∉ {p, q, r}`, and the edge `23` gives `x ≠ p`. So the seven colours are distinct, which is
impossible with the six colours `0, ..., 5` (pigeonhole). -/

-- `T` lists its edges via `(u + 2) * (v + 2)`; the argument below is checked by `simp` and
-- a pigeonhole on the seven colours.

namespace OMA.P_arxiv_1909_00150

open SimpleGraph

/-- The counterexample graph. -/
def T : SimpleGraph (Fin 6) where
  Adj u v := (u.1 + 2) * (v.1 + 2) ∈ [10, 12, 14, 18, 20, 21]
  symm := ⟨fun _ _ h => by rwa [mul_comm]⟩
  loopless := ⟨by decide⟩

instance : DecidableRel T.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

theorem nb : T.neighborFinset 0 = {3, 4, 5} ∧ T.neighborFinset 1 = {2, 4, 5} ∧
    T.neighborFinset 2 = {1, 3} ∧ T.neighborFinset 3 = {0, 2} ∧ T.neighborFinset 4 = {0, 1} ∧
    T.neighborFinset 5 = {0, 1} := by decide

end OMA.P_arxiv_1909_00150

open OMA.P_arxiv_1909_00150 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00150.main) := by
  intro h
  have := h (Fin 6) T (by decide) (by decide)
    ⟨fun e => by have h := Fintype.card_congr e.toEquiv; simp at h⟩
  rw [show T.minDegree = 2 by decide, show T.maxDegree = 3 by decide,
    show ⌈(1 + 1 / ((2 : ℕ) - 1 : ℚ)) * (3 : ℕ)⌉₊ = 6 by norm_num] at this
  obtain ⟨c, hp, hi⟩ := this
  have e (u v : Fin 6) : c s(v, u) = c s(u, v) := congrArg c Sym2.eq_swap
  have := hi 4 0; have := hi 4 1; have := hi 5 0; have := hi 5 1; have := hi 3 0; have := hi 2 1
  have := hi 3 2; have := hp 0 3 4; have := hp 0 3 5; have := hp 0 4 5; have := hp 1 2 4
  have := hp 1 2 5; have := hp 1 4 5
  clear hi hp h
  simp only [OMA.S_arxiv_1909_00150.incidentColours, nb] at *
  simp [T, Finset.insert_subset_iff, e 0 4, e 1 4, e 0 5, e 1 5, e 0 3, e 2 3,
    e 1 2] at *
  clear e
  obtain ⟨i, j, h1, h2⟩ := Fintype.exists_ne_map_eq_of_card_lt
    ![c s(0, 3), c s(0, 4), c s(0, 5), c s(1, 2), c s(1, 4), c s(1, 5), c s(2, 3)] (by simp)
  fin_cases i <;> fin_cases j <;> simp_all
