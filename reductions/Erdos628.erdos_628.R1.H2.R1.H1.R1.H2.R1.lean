import OMAReductions.R_Erdos628_erdos_628_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Sum

-- Reduction Erdos628.erdos_628.R1.H2.R1.H1.R1.H2.R1 of step Erdos628.erdos_628.R1.H2.R1.H1.R1.H2

/-!
# Erdős–Lovász Tihany conjecture (wide range `2a + 2 ≤ k`): structural clique-extension and common-neighborhood strengthening

Step `Erdos628.erdos_628.R1.H2.R1.H1.R1.H2` is the wide-range remainder (`2a + 2 ≤ k`, i.e., `b ≥ a + 3`)
of the Erdős–Lovász Tihany conjecture for `k`-critical, `K_b`-free graphs containing a `K_a` in which
every `a`-clique `s` has at least `b - 1` common neighbors.

In this file we prove **unconditionally** three structural consequences for every graph `G` satisfying
the hypotheses of `H2`:
1. **`clique_succ_of_h2`**: `¬ G.CliqueFree (a + 1)` — since `b - 1 ≥ a + 2 ≥ 5 > 0`, every `a`-clique
   has at least one common neighbor, extending it to an `(a + 1)`-clique.
2. **`common_not_isClique`**: for every `a`-clique `s`, its common neighborhood `N(s)` is **not** a
   clique (otherwise `s ∪ N(s)` would contain a `K_k`, contradicting `G.CliqueFree k`).
3. **`common_cliqueFree_diff`**: for every `a`-clique `s`, `N(s)` contains no `(b - a)`-clique
   (otherwise `s ∪ t` would be a `K_b`, contradicting `G.CliqueFree b`).

We attach these proved structural invariants directly to two complementary, non-vacuous residual
hypotheses splitting on the first open case `a = 3` (`b ≥ 6`, `k ≥ 8`) versus `a ≥ 4` (`b ≥ 7`, `k ≥ 10`):
* `H1`: `a = 3` wide-range remainder (`6 ≤ b`, `3 + b = k + 1`, `¬ G.CliqueFree 4`, non-clique `N(s)`),
  witnessed e.g. by `C_5 ∨ C_5 ∨ C_5` (`n = 15, k = 9, a = 3, b = 7`).
* `H2`: `4 ≤ a` wide-range remainder (`2a + 2 ≤ k`, `¬ G.CliqueFree (a + 1)`, non-clique `N(s)`),
  witnessed e.g. by `C_5 ∨ C_5 ∨ C_5 ∨ C_5` (`n = 20, k = 12, a = 4, b = 9`).
-/

namespace OMA.R_Erdos628_erdos_628_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

section Helpers

private lemma clique_succ_of_h2 {n : ℕ} (G : SimpleGraph (Fin n))
    {a b : ℕ} (hb : 2 ≤ b) (hnotfreeA : ¬ G.CliqueFree a)
    (hcommon : ∀ s : Finset (Fin n), G.IsNClique a s →
      b - 1 ≤ (univ.filter (fun v => ∀ u ∈ s, G.Adj v u)).card) :
    ¬ G.CliqueFree (a + 1) := by
  intro hfree
  apply hnotfreeA
  intro s hs
  have hcard : 0 < (univ.filter (fun v => ∀ u ∈ s, G.Adj v u)).card := by
    have := hcommon s hs
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
  have hv_adj : ∀ u ∈ s, G.Adj v u := (Finset.mem_filter.mp hv).2
  have hv_not_mem : v ∉ s := fun hvs => G.irrefl (hv_adj v hvs)
  have hcl : G.IsNClique (a + 1) (insert v s) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxs
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hys
        · exact absurd rfl hxy
        · exact hv_adj y hys
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hys
        · exact (hv_adj x hxs).symm
        · exact hs.isClique hxs hys hxy
    · rw [Finset.card_insert_of_notMem hv_not_mem, hs.card_eq]
  exact hfree (insert v s) hcl

private lemma common_not_isClique {n : ℕ} (G : SimpleGraph (Fin n))
    {a b k : ℕ} (hk : G.CliqueFree k) (hsum : a + b = k + 1)
    {s : Finset (Fin n)} (hs : G.IsNClique a s)
    (hcommon : b - 1 ≤ (univ.filter (fun v => ∀ u ∈ s, G.Adj v u)).card) :
    ¬ G.IsClique ((univ.filter (fun v => ∀ u ∈ s, G.Adj v u) : Finset (Fin n)) : Set (Fin n)) := by
  intro hNcl
  let N := univ.filter (fun v => ∀ u ∈ s, G.Adj v u)
  have hlinks : ∀ v ∈ N, ∀ u ∈ s, G.Adj v u := fun v hv u hu => (Finset.mem_filter.mp hv).2 u hu
  have hdisj : Disjoint s N := Finset.disjoint_left.mpr fun v hv hv' => G.irrefl (hlinks v hv' v hv)
  have hunion : G.IsClique ((s ∪ N : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu v hv huv
    obtain hu | hu := Finset.mem_union.mp (Finset.mem_coe.mp hu)
    · obtain hv | hv := Finset.mem_union.mp (Finset.mem_coe.mp hv)
      · exact hs.isClique hu hv huv
      · exact (hlinks v hv u hu).symm
    · obtain hv | hv := Finset.mem_union.mp (Finset.mem_coe.mp hv)
      · exact hlinks u hu v hv
      · exact hNcl hu hv huv
  have hNcard : b - 1 ≤ N.card := hcommon
  have hcard : k ≤ (s ∪ N).card := by
    rw [Finset.card_union_of_disjoint hdisj, hs.card_eq]
    omega
  obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq hcard
  exact hk T ⟨hunion.subset (Finset.coe_subset.mpr hT), hTcard⟩

private lemma common_cliqueFree_diff {n : ℕ} (G : SimpleGraph (Fin n))
    {a b : ℕ} (hab : a ≤ b) (hfreeB : G.CliqueFree b)
    {s : Finset (Fin n)} (hs : G.IsNClique a s) :
    ∀ t : Finset (Fin n), t ⊆ univ.filter (fun v => ∀ u ∈ s, G.Adj v u) → ¬ G.IsNClique (b - a) t := by
  intro t ht ht_cl
  have hlinks : ∀ v ∈ t, ∀ u ∈ s, G.Adj v u := fun v hv u hu => (Finset.mem_filter.mp (ht hv)).2 u hu
  have hdisj : Disjoint s t := Finset.disjoint_left.mpr fun v hv hv' => G.irrefl (hlinks v hv' v hv)
  have hunion : G.IsNClique b (s ∪ t) := by
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      obtain hu | hu := Finset.mem_union.mp (Finset.mem_coe.mp hu)
      · obtain hv | hv := Finset.mem_union.mp (Finset.mem_coe.mp hv)
        · exact hs.isClique hu hv huv
        · exact (hlinks v hv u hu).symm
      · obtain hv | hv := Finset.mem_union.mp (Finset.mem_coe.mp hv)
        · exact hlinks u hu v hv
        · exact ht_cl.isClique hu hv huv
    · rw [Finset.card_union_of_disjoint hdisj, hs.card_eq, ht_cl.card_eq]
      omega
  exact hfreeB (s ∪ t) hunion

end Helpers

/-- Wide-range remainder for `a = 3` (`b ≥ 6`, `k ≥ 8`), strengthened with `¬ G.CliqueFree 4`
and non-clique, `K_{b-3}`-free common neighborhoods of every triangle. -/
def H1 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    G.chromaticNumber = (k : ℕ∞) → G.CliqueFree k →
    (∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).chromaticNumber < (k : ℕ∞)) →
    ∀ b : ℕ, 6 ≤ b → 3 + b = k + 1 →
    G.CliqueFree b → (¬ G.CliqueFree 4) →
    (∀ s : Finset (Fin n), G.IsNClique 3 s →
      b - 1 ≤ (univ.filter (fun v => ∀ u ∈ s, G.Adj v u)).card ∧
      ¬ G.IsClique ((univ.filter (fun v => ∀ u ∈ s, G.Adj v u) : Finset (Fin n)) : Set (Fin n)) ∧
      ∀ t : Finset (Fin n), t ⊆ univ.filter (fun v => ∀ u ∈ s, G.Adj v u) →
        ¬ G.IsNClique (b - 3) t) →
    ∃ s : Set (Fin n), (G.induce s).chromaticNumber ≥ (3 : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (b : ℕ∞)

/-- Wide-range remainder for `4 ≤ a` (`2a + 2 ≤ k`), strengthened with `¬ G.CliqueFree (a + 1)`
and non-clique, `K_{b-a}`-free common neighborhoods of every `a`-clique. -/
def H2 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    G.chromaticNumber = (k : ℕ∞) → G.CliqueFree k →
    (∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).chromaticNumber < (k : ℕ∞)) →
    ∀ a b : ℕ, 4 ≤ a → a ≤ b → a + b = k + 1 →
    G.CliqueFree b → (¬ G.CliqueFree (a + 1)) →
    (∀ s : Finset (Fin n), G.IsNClique a s →
      b - 1 ≤ (univ.filter (fun v => ∀ u ∈ s, G.Adj v u)).card ∧
      ¬ G.IsClique ((univ.filter (fun v => ∀ u ∈ s, G.Adj v u) : Finset (Fin n)) : Set (Fin n)) ∧
      ∀ t : Finset (Fin n), t ⊆ univ.filter (fun v => ∀ u ∈ s, G.Adj v u) →
        ¬ G.IsNClique (b - a) t) →
    2 * a + 2 ≤ k →
    ∃ s : Set (Fin n), (G.induce s).chromaticNumber ≥ (a : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (b : ℕ∞)

theorem main : H1 → H2 → OMA.R_Erdos628_erdos_628_R1_H2_R1_H1_R1.H2 := by
  intro h3 h4 n k G hχ hk hcrit a b ha hab hsum hfreeB hnotfreeA hcommon hwide
  have hcommon' : ∀ s : Finset (Fin n), G.IsNClique a s →
      b - 1 ≤ (univ.filter (fun v => ∀ u ∈ s, G.Adj v u)).card := fun s hs => by
    have h := hcommon s hs
    rwa [Finset.filter_congr_decidable] at h
  have hsucc : ¬ G.CliqueFree (a + 1) :=
    clique_succ_of_h2 G (a := a) (b := b) (by omega) hnotfreeA hcommon'
  have hstrong : ∀ s : Finset (Fin n), G.IsNClique a s →
      b - 1 ≤ (univ.filter (fun v => ∀ u ∈ s, G.Adj v u)).card ∧
      ¬ G.IsClique ((univ.filter (fun v => ∀ u ∈ s, G.Adj v u) : Finset (Fin n)) : Set (Fin n)) ∧
      ∀ t : Finset (Fin n), t ⊆ univ.filter (fun v => ∀ u ∈ s, G.Adj v u) →
        ¬ G.IsNClique (b - a) t :=
    fun s hs =>
      ⟨hcommon' s hs, common_not_isClique G hk hsum hs (hcommon' s hs),
        common_cliqueFree_diff G hab hfreeB hs⟩
  by_cases ha3 : a = 3
  · subst ha3
    have hb6 : 6 ≤ b := by omega
    exact h3 n k G hχ hk hcrit b hb6 hsum hfreeB hsucc hstrong
  · exact h4 n k G hχ hk hcrit a b (by omega) hab hsum hfreeB hsucc hstrong hwide

end OMA.R_Erdos628_erdos_628_R1_H2_R1_H1_R1_H2_R1
