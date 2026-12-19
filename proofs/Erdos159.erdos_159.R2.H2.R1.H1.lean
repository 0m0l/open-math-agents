import OMAReductions.R_Erdos159_erdos_159_R2_H2_R1
import Mathlib

/-!
Greedy deletion, by induction on `n`, over a finite set `U` of surviving vertices of `G`.

If every vertex of `U` has at least `d` neighbours in `U`, keep `U`. Otherwise pick `v ∈ U`
with fewer than `d` neighbours in `U` and delete its closed neighbourhood, which costs at
most `d` vertices. The survivors are non-neighbours of `v`. An independent set of size `n - 1`
among them would extend by `v` to one of size `n` in `U`, so the budget drops by one. When
`n = 1`, the vertex `v` alone is already a forbidden independent set.

The final set `W` is relabelled through `W.orderEmbOfFin`. Let `H` be the induced graph
`G.comap f`. The embedding `H ↪g G` carries the `C4` and triangle conditions over. The
same map is also a copy `Hᶜ → Gᶜ`, which carries the independence condition over. Neighbours
of `v` in `H` correspond to neighbours of `f v` inside `W`.
-/

namespace OMA.P_Erdos159_erdos_159_R2_H2_R1_H1

open Finset SimpleGraph
open scoped Classical

theorem coreA {m : ℕ} (G : SimpleGraph (Fin m)) (d : ℕ) :
    ∀ n : ℕ, 1 ≤ n → ∀ U : Finset (Fin m), (∀ s ⊆ U, ¬ Gᶜ.IsNClique n s) →
      ∃ W ⊆ U, U.card ≤ W.card + n * d ∧ ∀ v ∈ W, d ≤ (W.filter (G.Adj v)).card := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ U hU
    by_cases hall : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card
    · exact ⟨U, subset_refl _, by omega, hall⟩
    push Not at hall
    obtain ⟨v, hv, hdeg⟩ := hall
    set U' := U.filter (fun w => w ≠ v ∧ ¬ G.Adj v w) with hU'
    have hcard : U.card ≤ U'.card + d := by
      have hsub : U ⊆ U' ∪ insert v (U.filter (G.Adj v)) := by
        intro w hw
        by_cases h1 : w = v
        · simp [h1]
        by_cases h2 : G.Adj v w
        · simp [h2, hw]
        · simp [hU', hw, h1, h2]
      have h3 := card_le_card hsub
      have h4 := card_union_le U' (insert v (U.filter (G.Adj v)))
      have h5 := card_insert_le v (U.filter (G.Adj v))
      omega
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      exact absurd (isNClique_one.mpr ⟨v, rfl⟩) (hU {v} (by simpa using hv))
    · have hU'free : ∀ s ⊆ U', ¬ Gᶜ.IsNClique n s := by
        intro s hs hcl
        have hins : Gᶜ.IsNClique (n + 1) (insert v s) := hcl.insert (by
          intro b hb
          have := hs hb
          simp only [hU', mem_filter] at this
          exact (compl_adj G v b).mpr ⟨Ne.symm this.2.1, this.2.2⟩)
        apply hU (insert v s) _ hins
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hv
        · exact (mem_filter.mp (hs hx)).1
      obtain ⟨W, hWU, hcW, hdW⟩ := ih hnpos U' hU'free
      refine ⟨W, hWU.trans (filter_subset _ _), ?_, hdW⟩
      have e : (n + 1) * d = n * d + d := by ring
      rw [e]; omega


end OMA.P_Erdos159_erdos_159_R2_H2_R1_H1

open Finset SimpleGraph OMA.P_Erdos159_erdos_159_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos159_erdos_159_R2_H2_R1.H1 := by
  classical
  intro n m d G hn hC4 hC3 hind
  have hfree : ∀ s ⊆ (univ : Finset (Fin m)), ¬ Gᶜ.IsNClique n s := by
    intro s _ hs
    exact hind ((not_cliqueFree_iff_top_isContained n).mp (fun h => h s hs))
  obtain ⟨W, -, hcard, hdeg⟩ := coreA G d n hn univ hfree
  let f : Fin W.card ↪ Fin m := (W.orderEmbOfFin rfl).toEmbedding
  have hmem : ∀ i, f i ∈ W := fun i => W.orderEmbOfFin_mem rfl i
  have hrange : ∀ x ∈ W, ∃ i, f i = x := by
    intro x hx
    have h := W.range_orderEmbOfFin rfl
    have : x ∈ Set.range (W.orderEmbOfFin rfl) := by rw [h]; exact hx
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi⟩
  refine ⟨W.card, G.comap f, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hcard
  · intro h; exact hC4 (h.trans ⟨(Embedding.comap f G).toCopy⟩)
  · exact hC3.comap ⟨(Embedding.comap f G).toCopy⟩
  · intro h
    apply hind
    refine h.trans ⟨⟨⟨f, fun {a b} hab => ?_⟩, f.injective⟩⟩
    rw [compl_adj] at hab ⊢
    exact ⟨fun e => hab.1 (f.injective e), by simpa using hab.2⟩
  · intro v
    refine (hdeg (f v) (hmem v)).trans ?_
    have hsub : W.filter (G.Adj (f v)) ⊆ (univ.filter ((G.comap f).Adj v)).map f := by
      intro x hx
      rw [mem_filter] at hx
      obtain ⟨i, rfl⟩ := hrange x hx.1
      rw [mem_map]
      exact ⟨i, by simpa using hx.2, rfl⟩
    exact (card_le_card hsub).trans (card_map f).le
