import FormalConjectures.ErdosProblems.«911»

/-!
# Erdős 911 via bipartite graphs of large minimum degree

First take a large cut and prune low degrees. It then suffices to colour small hosts
against the remaining bipartite graph. A finite Ramsey argument supplies an actual
minimising host for the original graph, even when it has isolated vertices.
-/

namespace OMA.R_Erdos911_erdos_911_R2

open Filter SimpleGraph Finset
open scoped Classical

/-- Extract a bipartite graph with minimum degree at least d, losing at most
three quarters of the edges. The new vertex type discards isolated vertices. -/
def H1 : Prop :=
  ∀ (d : ℝ), 0 < d → ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
    4 * d * n ≤ (G.edgeSet.ncard : ℝ) →
    ∃ (V : Type) (B : SimpleGraph V), Finite V ∧ Nonempty V ∧ B.IsContained G ∧
      B.IsBipartite ∧ G.edgeSet.ncard ≤ 4 * B.edgeSet.ncard ∧
      ∀ v, d ≤ ((B.neighborSet v).ncard : ℝ)

/-- Colouring problem restricted to bipartite targets of large minimum degree.
The host is arbitrary and both colours must avoid even non-induced copies. -/
def H2 : Prop :=
  ∃ g : ℝ → ℝ, Tendsto (fun x => g x / x) atTop atTop ∧
    ∃ D : ℝ, ∀ d ≥ D, 0 ≤ g d ∧
      ∀ (V : Type) [Finite V] [Nonempty V] (B : SimpleGraph V), B.IsBipartite →
        (∀ v, d ≤ ((B.neighborSet v).ncard : ℝ)) →
        ∀ (k : ℕ) (F : SimpleGraph (Fin k)), (F.edgeSet.ncard : ℝ) ≤ g d * B.edgeSet.ncard →
          ∃ R ≤ F, ¬ B.IsContained R ∧ ¬ B.IsContained (F \ R)

/-- An elementary two-colour Ramsey bound, keeping the clique inside the given set. -/
lemma ramsey {V : Type} (R : SimpleGraph V) (a b : ℕ) (s : Finset V)
    (hs : 2 ^ (a + b) ≤ s.card) :
    (∃ t ⊆ s, R.IsNClique a t) ∨ (∃ t ⊆ s, Rᶜ.IsNClique b t) := by
  induction a generalizing b s with
  | zero => exact .inl ⟨∅, empty_subset _, by simp⟩
  | succ a ia =>
    induction b generalizing s with
    | zero => exact .inr ⟨∅, empty_subset _, by simp⟩
    | succ b ib =>
      obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hs)
      let u := s.erase x
      have sub : u ⊆ s := erase_subset _ _
      have count := card_filter_add_card_filter_not (s := u) (R.Adj x)
      have hu : u.card = s.card - 1 := card_erase_of_mem hx
      by_cases h : 2 ^ (a + (b + 1)) ≤ (u.filter (R.Adj x)).card
      · rcases ia (b + 1) _ h with ⟨t, ht, hc⟩ | ⟨t, ht, hc⟩
        · exact .inl ⟨insert x t, insert_subset hx ((ht.trans (filter_subset _ _)).trans sub),
            hc.insert fun y hy => (mem_filter.mp (ht hy)).2⟩
        · exact .inr ⟨t, (ht.trans (filter_subset _ _)).trans sub, hc⟩
      · have h' : 2 ^ (a + 1 + b) ≤ (u.filter fun y => ¬ R.Adj x y).card := by
          rw [show a.succ + b.succ = (a + (b + 1)) + 1 by omega, pow_succ] at hs
          rw [show a + 1 + b = a + (b + 1) by omega]
          omega
        rcases ib _ h' with ⟨t, ht, hc⟩ | ⟨t, ht, hc⟩
        · exact .inl ⟨t, (ht.trans (filter_subset _ _)).trans sub, hc⟩
        · refine .inr ⟨insert x t, insert_subset hx ((ht.trans (filter_subset _ _)).trans sub),
            hc.insert fun y hy => ?_⟩
          obtain ⟨hyu, hxy⟩ := mem_filter.mp (ht hy)
          exact (R.compl_adj _ _).mpr ⟨(mem_erase.mp hyu).1.symm, hxy⟩

/-- Nonemptiness is essential because the natural infimum of the empty set is zero. -/
lemma minimizing_host {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ (k : ℕ) (F : SimpleGraph (Fin k)), F.edgeSet.ncard = sizeRamsey G G ∧
      ∀ R ≤ F, G.IsContained R ∨ G.IsContained (F \ R) := by
  let S : Set ℕ := {m | ∃ (k : ℕ) (F : SimpleGraph (Fin k)), F.edgeSet.ncard = m ∧
      ∀ R ≤ F, G.IsContained R ∨ G.IsContained (F \ R)}
  suffices S.Nonempty from Nat.sInf_mem this
  let k := 2 ^ (n + n)
  refine ⟨_, k, ⊤, rfl, fun R _ => ?_⟩
  rw [top_sdiff]
  have mono : G.IsContained (completeGraph (Fin n)) := IsContained.of_le le_top
  rcases ramsey R n n univ (by simp [k]) with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
  · exact .inl (mono.trans ((not_cliqueFree_iff_top_isContained n).mp ht.not_cliqueFree))
  · exact .inr (mono.trans ((not_cliqueFree_iff_top_isContained n).mp ht.not_cliqueFree))

theorem main : H1 → H2 → type_of% @Erdos911.erdos_911 := by
  rintro extract ⟨g, hg, D, avoid⟩
  refine ⟨fun C => g (C / 4) / 4, ?_, max 1 (4 * D), ?_⟩
  · have ht : Tendsto (fun x : ℝ => x / 4) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    apply ((hg.comp ht).atTop_div_const (show (0 : ℝ) < 16 by norm_num)).congr'
    filter_upwards with x
    simp only [Function.comp_apply]
    ring
  · intro C hC n G hn he
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hC
    obtain ⟨V, B, hfin, hne, hBG, hb, hcard, hdeg⟩ :=
      extract (C / 4) (by linarith) n G hn (by linarith)
    obtain ⟨hpos, hcol⟩ := avoid (C / 4) (by linarith)
    obtain ⟨k, F, hF, hRam⟩ := minimizing_host G
    by_contra! hsmall
    have bound : (F.edgeSet.ncard : ℝ) ≤ g (C / 4) * B.edgeSet.ncard := by
      rw [hF]
      have h : (G.edgeSet.ncard : ℝ) ≤ 4 * B.edgeSet.ncard := by exact_mod_cast hcard
      linarith [mul_le_mul_of_nonneg_left h hpos]
    obtain ⟨R, hR, hr, hblue⟩ := hcol V B hb hdeg k F bound
    exact (hRam R hR).elim (fun h => hr (hBG.trans h)) (fun h => hblue (hBG.trans h))

end OMA.R_Erdos911_erdos_911_R2
