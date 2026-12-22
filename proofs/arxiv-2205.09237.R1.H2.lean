import OMAReductions.R_arxiv_2205_09237_R1

/-!
# Escalante's Theorem for Clique-Helly Graphs

Proves `OMA.R_arxiv_2205_09237_R1.H2`: if a finite graph `G` is clique-Helly (`IsHelly G`),
then its clique graph `cliqueGraph G` is also clique-Helly.

Following Escalante (1973):
1. Every maximal clique `A` of `cliqueGraph G` is a pairwise-intersecting family of maximal
   cliques of `G`, hence has a common vertex `v` in `G` by `IsHelly G`. Since the star
   `{X : Clique G | v ∈ X.val}` is itself a clique of `cliqueGraph G` containing `A.val`,
   maximality gives `A.val = {X | v ∈ X.val}`.
2. Given a nonempty pairwise-intersecting family `family` of maximal cliques of `cliqueGraph G`,
   the chosen center vertices `{v A | A ∈ family}` form a nonempty clique `S` in `G`, because
   any two centers lie together in any `X ∈ A.val ∩ B.val`.
3. Since `G.Vertex` is finite, `S` extends to a maximal clique `C : Clique G`, which then
   belongs to every `A ∈ family`.
-/

-- Step arxiv-2205.09237.R1.H2: hypothesis H2 of reduction arxiv-2205.09237.R1
-- Credit: @ordinarybob

open OMA.S_arxiv_2205_09237 (Graph Clique cliqueGraph IsHelly)

namespace OMA.P_arxiv_2205_09237_R1_H2

private lemma exists_star_eq (G : Graph) (hH : IsHelly G) (A : Clique (cliqueGraph G)) :
    ∃ v : G.Vertex, ∀ X : Clique G, X ∈ A.val ↔ v ∈ X.val := by
  have hpw : ∀ X ∈ A.val, ∀ Y ∈ A.val, (X.val ∩ Y.val).Nonempty := by
    intro X hX Y hY
    by_cases hXY : X = Y
    · subst hXY
      simpa using X.prop.1
    · exact (A.prop.2.1 hX hY hXY).2
  obtain ⟨v, hv⟩ := hH A.val A.prop.1 hpw
  refine ⟨v, fun X => ⟨fun hX => hv X hX, fun hvX => ?_⟩⟩
  let star : Set (Clique G) := {Y : Clique G | v ∈ Y.val}
  have hsub : A.val ⊆ star := fun Y hY => hv Y hY
  have hclq : (cliqueGraph G).graph.IsClique star := by
    intro Y hY Z hZ hne
    exact ⟨hne, v, hY, hZ⟩
  have heq : star = A.val := A.prop.2.2 star hsub hclq
  rw [← heq]
  exact hvX

private lemma exists_maximal_clique (G : Graph) (hfin : Finite G.Vertex)
    {S : Set G.Vertex} (hSne : S.Nonempty) (hSclq : G.graph.IsClique S) :
    ∃ C : Clique G, S ⊆ C.val := by
  classical
  cases nonempty_fintype G.Vertex
  let M : Finset (Finset G.Vertex) :=
    Finset.univ.filter fun T => S.toFinset ⊆ T ∧ G.graph.IsClique (T : Set G.Vertex)
  have hSmem : S.toFinset ∈ M := by
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, subset_rfl, Set.coe_toFinset]
    exact hSclq
  obtain ⟨T₀, hT₀M, hT₀max⟩ := Finset.exists_max_image M Finset.card ⟨S.toFinset, hSmem⟩
  have hT₀sub : S ⊆ (T₀ : Set G.Vertex) := by
    have h1 : S.toFinset ⊆ T₀ := (Finset.mem_filter.mp hT₀M).2.1
    intro x hx
    exact Finset.mem_coe.mpr (h1 (Set.mem_toFinset.mpr hx))
  have hT₀clq : G.graph.IsClique (T₀ : Set G.Vertex) := (Finset.mem_filter.mp hT₀M).2.2
  refine ⟨⟨(T₀ : Set G.Vertex), hSne.mono hT₀sub, hT₀clq, ?_⟩, hT₀sub⟩
  intro U hUsub hUclq
  have hT₀U : T₀ ⊆ U.toFinset := by
    intro x hx
    exact Set.mem_toFinset.mpr (hUsub (Finset.mem_coe.mp hx))
  have hUM : U.toFinset ∈ M := by
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Set.coe_toFinset]
    exact ⟨(Finset.mem_filter.mp hT₀M).2.1.trans hT₀U, hUclq⟩
  have hcard : U.toFinset.card ≤ T₀.card := hT₀max U.toFinset hUM
  have heq : T₀ = U.toFinset := Finset.eq_of_subset_of_card_le hT₀U hcard
  ext x
  constructor
  · intro hx
    exact Finset.mem_coe.mpr (heq ▸ Set.mem_toFinset.mpr hx)
  · intro hx
    exact hUsub hx

end OMA.P_arxiv_2205_09237_R1_H2

theorem OMA.solution : OMA.R_arxiv_2205_09237_R1.H2 := by
  intro G hfin hH family hne hpw
  classical
  let center : Clique (cliqueGraph G) → G.Vertex :=
    fun A => Classical.choose (OMA.P_arxiv_2205_09237_R1_H2.exists_star_eq G hH A)
  have hcenter : ∀ (A : Clique (cliqueGraph G)) (X : Clique G), X ∈ A.val ↔ center A ∈ X.val :=
    fun A => Classical.choose_spec (OMA.P_arxiv_2205_09237_R1_H2.exists_star_eq G hH A)
  let S : Set G.Vertex := center '' family
  have hSne : S.Nonempty := hne.image center
  have hSclq : G.graph.IsClique S := by
    rintro u ⟨A, hA, rfl⟩ w ⟨B, hB, rfl⟩ hne_uw
    obtain ⟨X, hXA, hXB⟩ := hpw A hA B hB
    exact X.prop.2.1 ((hcenter A X).mp hXA) ((hcenter B X).mp hXB) hne_uw
  obtain ⟨C, hSC⟩ := OMA.P_arxiv_2205_09237_R1_H2.exists_maximal_clique G hfin hSne hSclq
  refine ⟨C, fun A hA => ?_⟩
  exact (hcenter A C).mpr (hSC ⟨A, hA, rfl⟩)
