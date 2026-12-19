import FormalConjectures.Wikipedia.HajosConjecture
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! # Hajós' conjecture for five and six colors: the weakly perfect case -/

-- Credit: @bigdegenenergy
namespace OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R2

open SimpleGraph HajosConjecture

/-- Any clique of size at least `k` supplies a subdivision with single-edge paths. -/
private lemma subdivision_of_le_cliqueNum {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : k ≤ G.cliqueNum) : ContainsSubdivision (completeGraph (Fin k)) G := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hcard : Fintype.card (Fin k) ≤ s.card := by
    simpa only [Fintype.card_fin, hs.card_eq] using hk
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset hcard
  have hmem (u : Fin k) : f u ∈ (s : Set V) := hf ⟨u, rfl⟩
  have hadj (u v : Fin k) (h : (completeGraph (Fin k)).Adj u v) : G.Adj (f u) (f v) :=
    hs.isClique (hmem u) (hmem v) (fun he => (completeGraph (Fin k)).ne_of_adj h (f.injective he))
  refine ⟨f, fun u v h => Walk.cons (hadj u v h) Walk.nil, ⟨f.injective, ?_, ?_, ?_⟩⟩
  · intro u v h
    exact Walk.IsPath.cons Walk.IsPath.nil (by simpa using G.ne_of_adj (hadj u v h))
  · intro u v h x hx
    simp at hx
  · intro u v huv a b hab hne x hx
    simp at hx

/-- The weakly perfect case, where a clique attains the chromatic number. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ), k = 5 ∨ k = 6 →
    (G.cliqueNum : ℕ∞) = G.chromaticNumber →
    (k : ℕ∞) ≤ G.chromaticNumber → ContainsSubdivision (completeGraph (Fin k)) G

/-- The open remainder: the chromatic number exceeds the clique number. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ), k = 5 ∨ k = 6 →
    (G.cliqueNum : ℕ∞) < G.chromaticNumber →
    (k : ℕ∞) ≤ G.chromaticNumber → ContainsSubdivision (completeGraph (Fin k)) G

theorem h1_proof : H1 := by
  intro V _ G k _ heq hk
  rw [← heq] at hk
  exact subdivision_of_le_cliqueNum G k (ENat.natCast_le_natCast.mp hk)

theorem main : H1 → H2 → type_of% @HajosConjecture.hajos_conjecture.variants.five_six := by
  intro h1 h2 V _ G k hk hχ
  rcases lt_or_eq_of_le G.cliqueNum_le_chromaticNumber with hlt | heq
  · exact h2 G k hk hlt hχ
  · exact h1 G k hk heq hχ

end OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R2
