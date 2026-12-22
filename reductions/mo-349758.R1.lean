import OMAStatements.S_mo_349758
import Mathlib

/-!
# Reed's `ω, Δ, χ` conjecture: splitting off the greedy bound and the trivial ranges

Write `Δ` for the maximum degree and `ω` for the clique number of a finite simple graph `G`.
Reed's conjecture says `χ(G) ≤ ⌈(Δ + 1 + ω)/2⌉`.

* `H1` is the classical greedy bound `χ(G) ≤ Δ + 1`: colour the vertices one at a time, always
  choosing one of the `Δ + 1` colours not used by an already coloured neighbour.
* `H2` is the genuinely open core of the conjecture, restricted to the range `2 ≤ ω ≤ Δ` and
  stated purely in natural-number arithmetic: `G` is `⌊(Δ + ω + 2)/2⌋`-colourable.

The proof of `main` combines them.  Using `ω ≤ χ ≤ Δ + 1` (from `H1`) we get `ω ≤ Δ + 1`, so
either `ω = Δ + 1`, where the bound equals the greedy bound `Δ + 1`; or `2 ≤ ω ≤ Δ`, which is
`H2`; or `ω ≤ 1`, where the graph has no edge and one colour suffices.  Finally the real-number
ceiling `⌈(Δ + 1 + ω)/2⌉₊` is identified with `(Δ + ω + 2)/2` in `ℕ`.
-/

-- Credit: @longvvy

namespace OMA.R_mo_349758_R1

open SimpleGraph

/-- The greedy bound: every finite graph is `(Δ + 1)`-colourable. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Colorable (G.maxDegree + 1)

/-- Reed's conjecture in the non-trivial range `2 ≤ ω ≤ Δ`, in natural-number form. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ≤ G.cliqueNum → G.cliqueNum ≤ G.maxDegree →
      G.Colorable ((G.maxDegree + G.cliqueNum + 2) / 2)

section

private lemma ceil_eq_div (a b : ℕ) :
    ⌈(((a : ℝ) + 1 + (b : ℝ)) / 2)⌉₊ = (a + b + 2) / 2 := by
  rw [Nat.ceil_eq_iff (by omega)]
  rcases Nat.even_or_odd' (a + b) with ⟨k, hk | hk⟩
  · have h1 : (a : ℝ) + b = 2 * k := by exact_mod_cast hk
    have h2 : (a + b + 2) / 2 = k + 1 := by omega
    rw [h2]
    simp only [Nat.add_sub_cancel]
    push_cast
    constructor <;> linarith
  · have h1 : (a : ℝ) + b = 2 * k + 1 := by exact_mod_cast hk
    have h2 : (a + b + 2) / 2 = k + 1 := by omega
    rw [h2]
    simp only [Nat.add_sub_cancel]
    push_cast
    constructor <;> linarith

private lemma no_edge_of_cliqueNum_le_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : G.cliqueNum ≤ 1) {u v : V} (huv : G.Adj u v) : False := by
  have hc : G.IsClique (({u, v} : Finset V) : Set V) := by
    rw [Finset.coe_pair]
    exact (SimpleGraph.isClique_pair).2 (fun _ => huv)
  have h2 : ({u, v} : Finset V).card ≤ G.cliqueNum := hc.card_le_cliqueNum
  rw [Finset.card_pair huv.ne] at h2
  omega

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_349758.main := by
  intro h1 h2 V _ _ G _
  rw [ceil_eq_div]
  apply Colorable.chromaticNumber_le
  have hχ : G.cliqueNum ≤ G.maxDegree + 1 := by
    have h3 : (G.cliqueNum : ℕ∞) ≤ G.chromaticNumber := G.cliqueNum_le_chromaticNumber
    have h4 : G.chromaticNumber ≤ ((G.maxDegree + 1 : ℕ) : ℕ∞) :=
      (h1 V G).chromaticNumber_le
    exact_mod_cast h3.trans h4
  by_cases hω : 2 ≤ G.cliqueNum
  · by_cases hd : G.cliqueNum ≤ G.maxDegree
    · exact h2 V G hω hd
    · have he : G.cliqueNum = G.maxDegree + 1 := by omega
      have : (G.maxDegree + G.cliqueNum + 2) / 2 = G.maxDegree + 1 := by omega
      rw [this]
      exact h1 V G
  · have hle : G.cliqueNum ≤ 1 := by omega
    have h1col : G.Colorable 1 :=
      ⟨Coloring.mk (fun _ => (0 : Fin 1)) (fun {u v} huv => (no_edge_of_cliqueNum_le_one G hle huv).elim)⟩
    exact h1col.mono (by omega)

end OMA.R_mo_349758_R1
