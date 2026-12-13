import OMAReductions.R_Erdos151_erdos_151_R1
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

-- Credit: @jjbaloo2023
-- The pentagon colouring of K5 discharges the five-colour boundary.
-- Every graph with a proper five-colouring has a triangle-free subgraph
-- meeting every maximal clique of size at least two.
-- The remaining case requiring at least six colours is OPEN.

namespace OMA.R_Erdos151_erdos_151_R1_H1_R2
open SimpleGraph

lemma cycle_no_triangle : ∀ i j k : Fin 5,
    ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val) →
    ((i.val + 1) % 5 = k.val ∨ (k.val + 1) % 5 = i.val) →
    ((j.val + 1) % 5 = k.val ∨ (k.val + 1) % 5 = j.val) → False := by
  decide

lemma cycle_hits_triple : ∀ i j k : Fin 5,
    i ≠ j → i ≠ k → j ≠ k →
    ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val) ∨
    ((i.val + 1) % 5 = k.val ∨ (k.val + 1) % 5 = i.val) ∨
    ((j.val + 1) % 5 = k.val ∨ (k.val + 1) % 5 = j.val) := by
  decide

theorem five_colour_hitting {V : Type*} (G : SimpleGraph V)
    (c : G.Coloring (Fin 5)) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v := by
  classical
  let red (i j : Fin 5) := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  let F : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧
      (red (c u) (c v) ∨ ¬ ∃ w, G.Adj u w ∧ G.Adj v w)
    symm := by
      constructor
      intro u v h
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with hred | hno
      · exact Or.inl hred.symm
      · exact Or.inr (fun ⟨w, hv, hu⟩ => hno ⟨w, hu, hv⟩)
    loopless := by constructor; intro u h; exact G.loopless.irrefl u h.1 }
  have hFG : F ≤ G := fun _ _ h => h.1
  have hfree : F.CliqueFree 3 := by
    intro s hs
    obtain ⟨u, v, w, huv, huw, hvw, _⟩ := F.is3Clique_iff.mp hs
    have hred_uv : red (c u) (c v) :=
      huv.2.resolve_right (fun h => h ⟨w, huw.1, hvw.1⟩)
    have hred_uw : red (c u) (c w) :=
      huw.2.resolve_right (fun h => h ⟨v, huv.1, hvw.1.symm⟩)
    have hred_vw : red (c v) (c w) :=
      hvw.2.resolve_right (fun h => h ⟨u, huv.1.symm, huw.1.symm⟩)
    exact cycle_no_triangle (c u) (c v) (c w) hred_uv hred_uw hred_vw
  refine ⟨F, hFG, hfree, ?_⟩
  intro s hs
  by_cases htwo : s.card = 2
  · obtain ⟨u, v, huv_ne, rfl⟩ := Finset.card_eq_two.mp htwo
    have huv : G.Adj u v := hs.1.1 (by simp) (by simp) huv_ne
    have hno : ¬ ∃ w, G.Adj u w ∧ G.Adj v w := by
      rintro ⟨w, huw, hvw⟩
      have hcl : G.IsClique (↑(insert w ({u, v} : Finset V)) : Set V) := by
        rw [Finset.coe_insert]
        apply G.isClique_insert.mpr
        refine ⟨hs.1.1, ?_⟩
        intro x hx _
        rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
        · exact huw.symm
        · exact hvw.symm
      have hw : w ∈ ({u, v} : Finset V) :=
        hs.1.2 hcl (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
      rcases (show w = u ∨ w = v by simpa using hw) with rfl | rfl
      · exact G.loopless.irrefl _ huw
      · exact G.loopless.irrefl _ hvw
    exact ⟨u, by simp, v, by simp, huv, Or.inr hno⟩
  · have hs2 := hs.2
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ s.card)
    obtain ⟨u, v, w, huv_ne, huw_ne, hvw_ne, rfl⟩ := Finset.card_eq_three.mp ht
    have hu : u ∈ s := hts (by simp)
    have hv : v ∈ s := hts (by simp)
    have hw : w ∈ s := hts (by simp)
    have huv : G.Adj u v := hs.1.1 hu hv huv_ne
    have huw : G.Adj u w := hs.1.1 hu hw huw_ne
    have hvw : G.Adj v w := hs.1.1 hv hw hvw_ne
    rcases cycle_hits_triple (c u) (c v) (c w)
      (c.valid huv) (c.valid huw) (c.valid hvw) with h | h | h
    · exact ⟨u, hu, v, hv, huv, Or.inl h⟩
    · exact ⟨u, hu, w, hw, huw, Or.inl h⟩
    · exact ⟨v, hv, w, hw, hvw, Or.inl h⟩

theorem no_hitting_not_five_colourable {V : Type*} (G : SimpleGraph V)
    (h : ¬ ∃ F : SimpleGraph V, F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) :
    ¬ G.Colorable 5 := by
  rintro ⟨c⟩
  obtain ⟨F, _, hf, hh⟩ := five_colour_hitting G c
  exact h ⟨F, hf, hh⟩


def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
    Erdos151.H n < Erdos151.H (n + 1) →
    G.CliqueFree 4 →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    ¬ G.Colorable 5 →
    cliqueTransversalNumber G ≤ (n + 1) - Erdos151.H (n + 1)

def H2 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.Colorable 5 →
    ∃ F : SimpleGraph (Fin m), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R1.H1 := by
  intro h1 h2 n G hjump hK hno
  apply h1 n G hjump hK hno
  intro hc
  obtain ⟨F, _, hf, hh⟩ := h2 (n + 1) G hc
  exact hno ⟨F, hf, hh⟩

theorem proved_H2 : H2 := by
  intro m G hc
  obtain ⟨c⟩ := hc
  exact five_colour_hitting G c

end OMA.R_Erdos151_erdos_151_R1_H1_R2
