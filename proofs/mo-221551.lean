import OMAStatements.S_mo_221551
import Mathlib
-- Credit: @pankajarm

namespace OMA.P5c

open OMA.S_mo_221551

lemma dist_le (a b : V) : Γ.dist a b ≤ 1 := by
  by_cases h : a = b
  · subst h; simp
  · exact (SimpleGraph.dist_eq_one_iff_adj.mpr h).le

lemma perm2 : ∀ x u w : Fin 3, x ≠ 0 → u ≠ w →
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = u ∧ σ x = w := by decide

lemma perm1 : ∀ u w : Fin 3, ∃ σ : Equiv.Perm (Fin 3), σ u = w := by decide

theorem sol :
  (∀ v, act 1 v = v) ∧
  (∀ g h v, act (g * h) v = act g (act h v)) ∧
  (∀ g u v, Γ.Adj (act g u) (act g v) ↔ Γ.Adj u v) ∧
  Γ.Connected ∧ Fine ∧ Hyperbolic ∧ Cocompact ∧
  ¬ Γ.IsTree ∧
  (∃ u v, Γ.Adj u v ∧ Set.Infinite {g : G | act g u = u ∧ act g v = v}) ∧
  Minimal ∧ Acylindrical := by
  refine ⟨fun v => rfl, fun g h v => rfl, ?_, SimpleGraph.connected_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g u v
    simp only [act, SimpleGraph.top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  · intro a b u n _
    exact (Set.toFinite {p : Γ.Walk u u | p.length = n}).subset (fun p hp => hp.2.1)
  · refine ⟨1, fun a b c d => ?_⟩
    have h1 := dist_le a c
    have h2 := dist_le b d
    have : Γ.dist a c + Γ.dist b d ≤ 2 := by omega
    exact le_trans this (by omega)
  · refine ⟨⟨{0}, fun v => ?_⟩, ⟨{((0 : V), (1 : V))}, ?_, ?_⟩⟩
    · obtain ⟨σ, hσ⟩ := perm1 0 v
      exact ⟨0, by simp, (1, σ), hσ⟩
    · intro e he
      simp only [Finset.mem_singleton] at he
      subst he; decide
    · intro u v huv
      obtain ⟨σ, h0, h1⟩ := perm2 1 u v (by decide) huv
      exact ⟨((0 : V), (1 : V)), by simp, (1, σ), h0, h1⟩
  · intro ht
    have := ht.card_edgeFinset
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at this
    simp at this
  · refine ⟨0, 1, by decide, ?_⟩
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℤ => ((Multiplicative.ofAdd k, 1) : G)) ?_ ?_
    · intro x y hxy
      simpa using hxy
    · intro k; exact ⟨rfl, rfl⟩
  · intro H hH hv ha
    obtain ⟨v, hvH⟩ := hH.nonempty
    have hverts : H.verts = Set.univ := by
      ext w
      simp only [Set.mem_univ, iff_true]
      obtain ⟨σ, hσ⟩ := perm1 v w
      have := hv ((1 : Multiplicative ℤ), σ) v hvH
      simpa [act, hσ] using this
    have h0 : (0 : V) ∈ H.verts := by rw [hverts]; trivial
    have h1 : (1 : V) ∈ H.verts := by rw [hverts]; trivial
    obtain ⟨p⟩ := hH.preconnected ⟨0, h0⟩ ⟨1, h1⟩
    obtain ⟨x, hx⟩ : ∃ x : V, H.Adj 0 x := by
      cases p with
      | cons h _ => exact ⟨_, h⟩
    have hx0 : x ≠ 0 := fun h => (H.adj_sub hx) h.symm
    refine SimpleGraph.Subgraph.ext hverts ?_
    funext u w
    apply propext
    constructor
    · intro h; exact H.adj_sub h
    · intro huw
      obtain ⟨σ, h0, h1⟩ := perm2 x u w hx0 huw
      have := ha ((1 : Multiplicative ℤ), σ) 0 x hx
      simpa [act, h0, h1] using this
  · refine ⟨2, fun u v p hl hd => ?_⟩
    have := dist_le u v
    omega

end OMA.P5c

theorem OMA.solution : type_of% @OMA.S_mo_221551.main := OMA.P5c.sol
