import OMAStatements.S_the_exact_value_of_the_ramsey_number_r_4_6_p_0058

-- Reduction the-exact-value-of-the-ramsey-number-r-4-6-p-0058.R1 of The exact value of the Ramsey number R(4,6)
-- Credit: @Pampasgras
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`R(4,6) = 36` has a known half and an open half.

* `H1` is the known lower bound `R(4,6) ≥ 36`: a graph on 35 vertices with no 4-clique and no
  independent 6-set. G. Exoo printed one in Table 1 of On the Ramsey Number R(4,6), Electron. J.
  Combin. 19 (2012), P66.
* `H2` is the open upper bound `R(4,6) ≤ 36`: no such graph exists on 36 vertices. The best published
  bound is `R(4,6) ≤ 41` (B. D. McKay and S. P. Radziszowski, J. Combin. Theory Ser. B 69 (1997)
  193-209). A graph on 36 vertices refutes `H2` and the problem itself, and shows `R(4,6) ≥ 37`.

`lower_half` passes from the graph on 35 vertices to every smaller order by deleting vertices.
-/

namespace OMA.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1

/-- Known half: some graph on 35 vertices has no 4-clique and no independent 6-set. -/
def H1 : Prop :=
  ∃ G : SimpleGraph (Fin 35), G.CliqueFree 4 ∧ Gᶜ.CliqueFree 6

/-- Open half: every graph on 36 vertices has a 4-clique or an independent 6-set. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 36), ¬ (G.CliqueFree 4 ∧ Gᶜ.CliqueFree 6)

/-- `R(4,6) ≥ 36`: restricted to `n ≤ 35` vertices, the graph of `H1` still avoids both. -/
theorem lower_half (h : H1) :
    36 ∈ lowerBounds
      {n : ℕ | OMA.S_the_exact_value_of_the_ramsey_number_r_4_6_p_0058.IsGraphRamsey n 4 6} := by
  obtain ⟨G, hG, hGc⟩ := h
  intro n hn
  by_contra hlt
  let e : Fin n ↪ Fin 35 := Fin.castLEEmb (by omega)
  have emb : G.comap e ↪g G := SimpleGraph.Embedding.comap e G
  have embc : (G.comap e)ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv.toFun emb
  exact hn (G.comap e) ⟨hG.comap emb.isContained, hGc.comap embc.isContained⟩

theorem main : H1 → H2 →
    type_of% @OMA.S_the_exact_value_of_the_ramsey_number_r_4_6_p_0058.main :=
  fun lower upper => ⟨upper, lower_half lower⟩

end OMA.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1
