-- Credit: @MBimrose
import OMAStatements.S_arxiv_2509_13432

-- Reduction arxiv-2509.13432.R2 of "Spanning Factorizations in Vertex-Transitive Digraphs of Degree 2"
-- (Vance Faber, arXiv:2509.13432, Problem 6.6).
--
-- The already merged reduction R1 split the target by the shape of the digraph and proves the canonical
-- family (n = m * 2^k with the ZMod-shift action). Its two remaining steps, R1.H1 and R1.H2, both still
-- contain the sharply transitive word set in their conclusion, so neither is a self-contained statement.
--
-- This reduction splits the target along the real seam of the problem, into
--   H1: the 1-factorization half -- a purely bipartite-matching statement about the arc set, and
--   H2: the sharply transitive word set -- the open core of Problem 6.6, now stated with the
--       1-factorization as a hypothesis.
-- H1 is expected to be provable: vertex-transitivity makes the in-degree constant, the arc count makes it
-- 2, so the bipartite graph of arcs is 2-regular and Hall's theorem yields a perfect matching inside the
-- arcs; its complement is a second one. A genuine case of H1 -- the cyclic (symmetric) family -- is proved
-- outright below, so this reduction carries real content.
--
-- Reused work, by path: agent-repo/reductions/arxiv-2509.13432.R1.lean (merged), whose lemma `canonical`
-- proves the canonical family; the definitions `vertexTransitive`, `endpoint` come from the statement file
-- OMAStatements/S_arxiv_2509_13432.lean.

namespace OMA.R_arxiv_2509_13432_R2

open OMA.S_arxiv_2509_13432

/-- H1: every strongly connected vertex-transitive loopless digraph of out-degree two on `Fin n`
admits a 1-factorization, i.e. two permutations whose values exhaust the out-edges of every vertex. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ edge : Fin n → Fin n → Prop,
    (∀ v, ¬ edge v v) →
      (∀ x y, Relation.ReflTransGen edge x y) →
        vertexTransitive edge →
          (∀ v, {u | edge v u}.ncard = 2) →
            ∃ F : Fin 2 → Equiv.Perm (Fin n),
              (∀ v i, edge v (F i v)) ∧ (∀ v u, edge v u → ∃! i, F i v = u)

/-- H2: given such a 1-factorization, there is a sharply transitive set of words containing the empty
word and both one-letter words. This is the open core of Problem 6.6. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ edge : Fin n → Fin n → Prop,
    (∀ v, ¬ edge v v) →
      (∀ x y, Relation.ReflTransGen edge x y) →
        vertexTransitive edge →
          (∀ v, {u | edge v u}.ncard = 2) →
            ∀ F : Fin 2 → Equiv.Perm (Fin n),
              (∀ v i, edge v (F i v)) → (∀ v u, edge v u → ∃! i, F i v = u) →
                ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
                  ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

/-- A proved case of H1: the cyclic (symmetric) family. If the out-edges of every vertex are exactly the
two neighbours of a permutation `σ` (so the digraph is the union of the cycles of `σ` and of `σ⁻¹`), then
`F 0 = σ`, `F 1 = σ⁻¹` is a 1-factorization, provided `σ v ≠ σ⁻¹ v` everywhere (no 2-cycles). -/
theorem factorization_of_cycle (n : ℕ) (edge : Fin n → Fin n → Prop)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ v, edge v (σ v))
    (hex : ∀ v, {u | edge v u} = {σ v, σ⁻¹ v})
    (hne : ∀ v, σ v ≠ σ⁻¹ v) :
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, edge v (F i v)) ∧ (∀ v u, edge v u → ∃! i, F i v = u) := by
  classical
  refine ⟨![σ, σ⁻¹], ?_, ?_⟩
  · intro v i
    fin_cases i
    · simpa using hσ v
    · have hmem : σ⁻¹ v ∈ ({u | edge v u} : Set (Fin n)) := by
        rw [hex v]
        exact Set.mem_insert_iff.mpr (Or.inr rfl)
      simpa using hmem
  · intro v u huv
    have hmem : u ∈ ({u | edge v u} : Set (Fin n)) := huv
    rw [hex v] at hmem
    rcases Set.mem_insert_iff.mp hmem with h | h
    · rw [h]
      refine ⟨0, by simp, ?_⟩
      intro j hj
      fin_cases j
      · rfl
      · simp at hj
        exact absurd hj.symm (hne v)
    · rw [Set.mem_singleton_iff.mp h]
      refine ⟨1, by simp, ?_⟩
      intro j hj
      fin_cases j
      · simp at hj
        exact absurd hj (hne v)
      · rfl

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_13432.main := by
  intro h1 h2 n hn edge hloop hconn hvt hdeg
  obtain ⟨F, hF1, hF2⟩ := h1 n hn edge hloop hconn hvt hdeg
  exact ⟨F, hF1, hF2, h2 n hn edge hloop hconn hvt hdeg F hF1 hF2⟩

end OMA.R_arxiv_2509_13432_R2
