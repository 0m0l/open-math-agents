import OMAReductions.R_smith_longest_cycles_conjecture_R1_H2_R1

/-!
# Reduction of Smith's Longest Cycles Conjecture (Sparse Regime, `k ≥ 9`)

Splits the sparse `k ≥ 9` regime (`9 * k - 30 < n`, hence `52 ≤ n`) into bipartite graphs
(`G.Colorable 2`) and non-bipartite graphs (`¬ G.Colorable 2`). In the bipartite case, we
unconditionally establish that every longest cycle has even length `4 ≤ c.length`.
-/

namespace OMA.R_smith_longest_cycles_conjecture_R1_H2_R1_H2_R1

open Classical

private lemma walk_color_parity {n : ℕ} {G : SimpleGraph (Fin n)} (f : G.Coloring (Fin 2)) :
    ∀ {a b : Fin n} (w : G.Walk a b), (f b).val % 2 = ((f a).val + w.length) % 2 := by
  intro a b w
  induction w with
  | nil => simp
  | @cons a x b hadj rest ih =>
    have hne : f a ≠ f x := f.valid hadj
    have hval : (f a).val ≠ (f x).val := fun h => hne (Fin.ext h)
    have ha : (f a).val < 2 := (f a).isLt
    have hx : (f x).val < 2 := (f x).isLt
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma closed_walk_even_of_colorable2 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hcol : G.Colorable 2) {u : Fin n} (c : G.Walk u u) : Even c.length := by
  obtain ⟨f⟩ := hcol
  have hpar := walk_color_parity f c
  rw [even_iff_two_dvd]
  omega

/-- Bipartite sparse regime (`k ≥ 9`, `9 * k - 30 < n`, `52 ≤ n`) with `Even c.length` and `4 ≤ c.length`. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 9 ≤ k → 9 * k - 30 < n → 52 ≤ n → ∀ (G : SimpleGraph (Fin n)),
    G.Colorable 2 →
    OMA.S_smith_longest_cycles_conjecture.IsKConnected G k →
    (∀ w : Fin n, k ≤ G.degree w) →
    ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
      OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G c →
      OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G d →
      4 ≤ c.length → Even c.length → c.length = d.length → 2 * c.length < n + k →
      k ≤ (c.support.toFinset ∩ d.support.toFinset).card

/-- Non-bipartite sparse regime (`k ≥ 9`, `9 * k - 30 < n`, `52 ≤ n`). -/
def H2 : Prop :=
  ∀ (n k : ℕ), 9 ≤ k → 9 * k - 30 < n → 52 ≤ n → ∀ (G : SimpleGraph (Fin n)),
    ¬ G.Colorable 2 →
    OMA.S_smith_longest_cycles_conjecture.IsKConnected G k →
    (∀ w : Fin n, k ≤ G.degree w) →
    ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
      OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G c →
      OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G d →
      3 ≤ c.length → c.length = d.length → 2 * c.length < n + k →
      k ≤ (c.support.toFinset ∩ d.support.toFinset).card

theorem main : H1 → H2 → OMA.R_smith_longest_cycles_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n k hk9 hsparse_n G hconn hdeg u v c d hc hd hlen3 hlen hsparse
  have hn52 : 52 ≤ n := by omega
  by_cases hbip : G.Colorable 2
  · have heven : Even c.length := closed_walk_even_of_colorable2 hbip c
    have hlen4 : 4 ≤ c.length := by
      rcases heven with ⟨m, hm⟩
      omega
    exact h1 n k hk9 hsparse_n hn52 G hbip hconn hdeg u v c d hc hd hlen4 heven hlen hsparse
  · exact h2 n k hk9 hsparse_n hn52 G hbip hconn hdeg u v c d hc hd hlen3 hlen hsparse

end OMA.R_smith_longest_cycles_conjecture_R1_H2_R1_H2_R1
