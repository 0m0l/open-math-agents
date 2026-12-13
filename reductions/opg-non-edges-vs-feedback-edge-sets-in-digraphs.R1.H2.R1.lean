import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1
import Mathlib

/-!
Chudnovsky–Seymour–Sullivan Conjecture (`OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1.H2`):
single-missing-edge acyclicity (`γ(G) = 1`), sparse-digraph Erdős–Moon–Moser bound, and `γ(G) ≤ |V|` split.

-- Credit: @LAPRAI, @dogaozden

Proves `OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1.H2` unconditionally for:
1. all near-tournaments with `orderedNonEdges G ≤ 3` (`γ(G) = 1`, witnessing `F = ∅` by showing any
   shortest directed cycle has length `m₀ ≥ 4` and must carry a diagonal arc on `{c 0, c 2}` or `{c 1, c 3}`
   that either closes a directed `3`-cycle or shortcuts to an `(m₀ - 1)`-cycle), and
2. all sparse digraphs satisfying `2 * |E(G)| ≤ orderedNonEdges G` (splitting `E(G)` along a linear vertex
   ordering into forward and backward acyclic subdigraphs so `4 * min(|F₁|, |F₂|) ≤ 2 * |E(G)| ≤ orderedNonEdges G`),
and splits remaining dense digraphs (`4 ≤ orderedNonEdges G < 2 * |E(G)|`) into linear non-edge count
`orderedNonEdges G ≤ 2 * Fintype.card V` (`H1`) and superlinear non-edge count `2 * Fintype.card V < orderedNonEdges G` (`H2`).
-/

namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R1

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

-- Credit: @LAPRAI, @dogaozden
private lemma noLoop {V : Type} (G : Digraph V)
    (hc_small : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) (v : V) :
    ¬ G.Adj v v := by
  intro hv
  apply hc_small 1 (fun _ => v) (by omega)
  refine ⟨le_refl _, ?_, fun _ => hv⟩
  intro i j _
  exact Subsingleton.elim i j

private lemma finRotate_val_lt {m : ℕ} (i : Fin m) (hi : i.val + 1 < m) :
    finRotate m i = ⟨i.val + 1, hi⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  apply Fin.ext
  rw [coe_finRotate_of_ne_last]
  intro hl
  have hv : i.val = n := congrArg (Fin.val : Fin (n + 1) → ℕ) hl
  omega

private lemma finRotate_val_last {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (hi : i.val + 1 = m) :
    finRotate m i = ⟨0, hm⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hl : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
  rw [hl, finRotate_last]
  exact Fin.ext rfl

private lemma rotate_cycle {V : Type} (G : Digraph V) {m : ℕ} (c : Fin m → V)
    (hc : IsDirectedCycle G c) : IsDirectedCycle G (fun i => c (finRotate m i)) :=
  ⟨hc.1, hc.2.1.comp (finRotate m).injective, fun i => hc.2.2 (finRotate m i)⟩

private lemma chord_02_contradiction {V : Type} (G : Digraph V)
    (hc_small : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c)
    (m : ℕ) (hm4 : 4 ≤ m) (c : Fin m → V) (hc : IsDirectedCycle G c)
    (hno_shorter : ∀ c' : Fin (m - 1) → V, ¬ IsDirectedCycle G c')
    (h02 : G.Adj (c ⟨0, by omega⟩) (c ⟨2, by omega⟩) ∨
      G.Adj (c ⟨2, by omega⟩) (c ⟨0, by omega⟩)) : False := by
  rcases h02 with h02_fwd | h20_bwd
  · let c' : Fin (m - 1) → V := fun j =>
      if j.val = 0 then c ⟨0, by omega⟩ else c ⟨j.val + 1, by omega⟩
    apply hno_shorter c'
    refine ⟨by omega, ?_, ?_⟩
    · intro a b hab
      dsimp only [c'] at hab
      by_cases ha0 : a.val = 0
      · rw [if_pos ha0] at hab
        by_cases hb0 : b.val = 0
        · exact Fin.ext (by omega)
        · rw [if_neg hb0] at hab
          have hv := congrArg (Fin.val : Fin m → ℕ) (hc.2.1 hab)
          dsimp only at hv
          omega
      · rw [if_neg ha0] at hab
        by_cases hb0 : b.val = 0
        · rw [if_pos hb0] at hab
          have hv := congrArg (Fin.val : Fin m → ℕ) (hc.2.1 hab)
          dsimp only at hv
          omega
        · rw [if_neg hb0] at hab
          have hv := congrArg (Fin.val : Fin m → ℕ) (hc.2.1 hab)
          dsimp only at hv
          exact Fin.ext (by omega)
    · intro j
      by_cases hj0 : j.val = 0
      · have hrot : finRotate (m - 1) j = ⟨1, by omega⟩ := by
          rw [finRotate_val_lt j (by omega)]
          exact Fin.ext (by dsimp only; omega)
        rw [hrot]
        dsimp only [c']
        rw [if_pos hj0, if_neg (by decide : (1 : ℕ) ≠ 0)]
        exact h02_fwd
      · by_cases hlast : j.val + 1 = m - 1
        · have hrot : finRotate (m - 1) j = ⟨0, by omega⟩ :=
            finRotate_val_last (by omega) j hlast
          rw [hrot]
          dsimp only [c']
          rw [if_neg hj0, if_pos rfl]
          have hs := hc.2.2 ⟨j.val + 1, by omega⟩
          rwa [finRotate_val_last (by omega) ⟨j.val + 1, by omega⟩ (by dsimp only; omega)] at hs
        · have hlt : j.val + 1 < m - 1 := by omega
          have hrot : finRotate (m - 1) j = ⟨j.val + 1, hlt⟩ := finRotate_val_lt j hlt
          rw [hrot]
          dsimp only [c']
          have hne1 : j.val + 1 ≠ 0 := by omega
          rw [if_neg hj0, if_neg hne1]
          have hs := hc.2.2 ⟨j.val + 1, by omega⟩
          rwa [finRotate_val_lt ⟨j.val + 1, by omega⟩ (by dsimp only; omega)] at hs
  · let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    let i₂ : Fin m := ⟨2, by omega⟩
    have h01 : G.Adj (c i₀) (c i₁) := by
      have hs0 := hc.2.2 i₀
      rwa [finRotate_val_lt i₀ (by change 0 + 1 < m; omega)] at hs0
    have h12 : G.Adj (c i₁) (c i₂) := by
      have hs1 := hc.2.2 i₁
      rwa [finRotate_val_lt i₁ (by change 1 + 1 < m; omega)] at hs1
    have h20 : G.Adj (c i₂) (c i₀) := h20_bwd
    have hne01 : c i₀ ≠ c i₁ := fun h => by
      have hv := congrArg (Fin.val : Fin m → ℕ) (hc.2.1 h); dsimp only [i₀, i₁] at hv; omega
    have hne12 : c i₁ ≠ c i₂ := fun h => by
      have hv := congrArg (Fin.val : Fin m → ℕ) (hc.2.1 h); dsimp only [i₁, i₂] at hv; omega
    have hne02 : c i₀ ≠ c i₂ := fun h => by
      have hv := congrArg (Fin.val : Fin m → ℕ) (hc.2.1 h); dsimp only [i₀, i₂] at hv; omega
    apply hc_small 3 ![c i₀, c i₁, c i₂] (by omega)
    refine ⟨by omega, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
      · exact hne01 hab
      · exact hne02 hab
      · exact hne01 hab.symm
      · exact hne12 hab
      · exact hne02 hab.symm
      · exact hne12 hab.symm
    · intro a
      fin_cases a <;> simp <;> assumption

private lemma near_tournament_case {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hc_small : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c)
    (hle3 : orderedNonEdges G ≤ 3) :
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G := by
  refine ⟨∅, by simp, ?_, by simp⟩
  suffices hno : ∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle G c by
    intro m c hc
    exact hno m c ⟨hc.1, hc.2.1, fun i => (hc.2.2 i).1⟩
  by_contra hex_not
  push Not at hex_not
  have hmin : ∃ m₀ : ℕ, (∃ c : Fin m₀ → V, IsDirectedCycle G c) ∧
      ∀ k < m₀, ¬ ∃ c' : Fin k → V, IsDirectedCycle G c' := by
    classical
    exact ⟨Nat.find hex_not, Nat.find_spec hex_not, fun k hk => Nat.find_min hex_not hk⟩
  obtain ⟨m₀, ⟨c, hc⟩, hmin_lt⟩ := hmin
  have hm4 : 4 ≤ m₀ := by
    by_contra hlt4
    exact hc_small m₀ c (by omega) hc
  have hno_shorter : ∀ c' : Fin (m₀ - 1) → V, ¬ IsDirectedCycle G c' :=
    fun c' hc' => hmin_lt (m₀ - 1) (by omega) ⟨c', hc'⟩
  by_cases h02 : G.Adj (c ⟨0, by omega⟩) (c ⟨2, by omega⟩) ∨
      G.Adj (c ⟨2, by omega⟩) (c ⟨0, by omega⟩)
  · exact chord_02_contradiction G hc_small m₀ hm4 c hc hno_shorter h02
  · by_cases h13 : G.Adj (c ⟨1, by omega⟩) (c ⟨3, by omega⟩) ∨
        G.Adj (c ⟨3, by omega⟩) (c ⟨1, by omega⟩)
    · let crot : Fin m₀ → V := fun i => c (finRotate m₀ i)
      have hcrot : IsDirectedCycle G crot := rotate_cycle G c hc
      have hc0 : crot ⟨0, by omega⟩ = c ⟨1, by omega⟩ := by
        dsimp only [crot]
        rw [finRotate_val_lt ⟨0, by omega⟩ (by change 0 + 1 < m₀; omega)]
      have hc2 : crot ⟨2, by omega⟩ = c ⟨3, by omega⟩ := by
        dsimp only [crot]
        rw [finRotate_val_lt ⟨2, by omega⟩ (by change 2 + 1 < m₀; omega)]
      have h02_rot : G.Adj (crot ⟨0, by omega⟩) (crot ⟨2, by omega⟩) ∨
          G.Adj (crot ⟨2, by omega⟩) (crot ⟨0, by omega⟩) := by
        rwa [hc0, hc2]
      exact chord_02_contradiction G hc_small m₀ hm4 crot hcrot hno_shorter h02_rot
    · push Not at h02 h13
      let x₀ : V := c ⟨0, by omega⟩
      let x₁ : V := c ⟨1, by omega⟩
      let x₂ : V := c ⟨2, by omega⟩
      let x₃ : V := c ⟨3, by omega⟩
      have hx01 : x₀ ≠ x₁ := fun h => by
        have hv := congrArg (Fin.val : Fin m₀ → ℕ) (hc.2.1 h); dsimp only at hv; omega
      have hx02 : x₀ ≠ x₂ := fun h => by
        have hv := congrArg (Fin.val : Fin m₀ → ℕ) (hc.2.1 h); dsimp only at hv; omega
      have hx03 : x₀ ≠ x₃ := fun h => by
        have hv := congrArg (Fin.val : Fin m₀ → ℕ) (hc.2.1 h); dsimp only at hv; omega
      have hx12 : x₁ ≠ x₂ := fun h => by
        have hv := congrArg (Fin.val : Fin m₀ → ℕ) (hc.2.1 h); dsimp only at hv; omega
      have hx13 : x₁ ≠ x₃ := fun h => by
        have hv := congrArg (Fin.val : Fin m₀ → ℕ) (hc.2.1 h); dsimp only at hv; omega
      have hx23 : x₂ ≠ x₃ := fun h => by
        have hv := congrArg (Fin.val : Fin m₀ → ℕ) (hc.2.1 h); dsimp only at hv; omega
      let S : Finset (V × V) := {(x₀, x₂), (x₂, x₀), (x₁, x₃), (x₃, x₁)}
      have hS_sub : S ⊆ Finset.univ.filter
          (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) := by
        intro p hp
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ p, ?_⟩
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨hx02, h02.1, h02.2⟩
        · exact ⟨hx02.symm, h02.2, h02.1⟩
        · exact ⟨hx13, h13.1, h13.2⟩
        · exact ⟨hx13.symm, h13.2, h13.1⟩
      have hm3 : (x₁, x₃) ∉ ({(x₃, x₁)} : Finset (V × V)) := by
        intro h
        exact hx13 (congrArg Prod.fst (Finset.mem_singleton.mp h))
      have hm2 : (x₂, x₀) ∉ ({(x₁, x₃), (x₃, x₁)} : Finset (V × V)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hx12 (congrArg Prod.fst h).symm
        · exact hx23 (congrArg Prod.fst h)
      have hm1 : (x₀, x₂) ∉ ({(x₂, x₀), (x₁, x₃), (x₃, x₁)} : Finset (V × V)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h)
        · exact hx02 (congrArg Prod.fst h)
        · exact hx01 (congrArg Prod.fst h)
        · exact hx03 (congrArg Prod.fst h)
      have hS_card : S.card = 4 := by
        dsimp only [S]
        rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
          Finset.card_insert_of_notMem hm3, Finset.card_singleton]
      have h4_le : 4 ≤ orderedNonEdges G := by
        unfold orderedNonEdges
        rw [← hS_card]
        exact Finset.card_le_card hS_sub
      omega

private lemma acyclic_of_strict_pot {V : Type} (H : Digraph V) (f : V → ℕ)
    (hf : ∀ u v : V, H.Adj u v → f u < f v) (m : ℕ) (c : Fin m → V) :
    ¬ IsDirectedCycle H c := by
  rintro ⟨hm, _, hstep⟩
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin m => f (c j)) hne
  have hlt : f (c i) < f (c (finRotate m i)) := hf _ _ (hstep i)
  have hle : f (c (finRotate m i)) ≤ f (c i) := hi_max (finRotate m i) (Finset.mem_univ _)
  omega

private lemma sparse_digraph_case {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hc_small : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c)
    (hsparse : 2 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card ≤ orderedNonEdges G) :
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let rk : V → ℕ := fun v => (e v).val
  have hrk_inj : Function.Injective rk := Fin.val_injective.comp e.injective
  let E_set : Finset (V × V) := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)
  have hE_le : 2 * E_set.card ≤ orderedNonEdges G := hsparse
  let F₁ : Finset (V × V) := E_set.filter (fun p => rk p.1 < rk p.2)
  let F₂ : Finset (V × V) := E_set.filter (fun p => ¬ rk p.1 < rk p.2)
  have hdisj : Disjoint F₁ F₂ :=
    Finset.disjoint_left.mpr fun _ hp₁ hp₂ =>
      (Finset.mem_filter.mp hp₂).2 (Finset.mem_filter.mp hp₁).2
  have hunion : F₁ ∪ F₂ = E_set := by
    ext p
    simp only [F₁, F₂, Finset.mem_union, Finset.mem_filter]
    by_cases h : rk p.1 < rk p.2 <;> simp [h]
  have hsum : F₁.card + F₂.card = E_set.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  by_cases hle : F₁.card ≤ F₂.card
  · refine ⟨F₁, ?_, ?_, by omega⟩
    · intro p hp
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    · refine acyclic_of_strict_pot (deleteArcs G F₁) (fun v => Fintype.card V - rk v) ?_
      intro u v huv
      have hadj : G.Adj u v := huv.1
      have hnot : (u, v) ∉ F₁ := huv.2
      have hmemE : (u, v) ∈ E_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      have hnot_lt : ¬ rk u < rk v := fun hlt => hnot (Finset.mem_filter.mpr ⟨hmemE, hlt⟩)
      have huv_ne : u ≠ v := fun h => by
        subst h
        exact noLoop G hc_small u hadj
      have hrk_ne : rk u ≠ rk v := fun h => huv_ne (hrk_inj h)
      have hu_lt : rk u < Fintype.card V := (e u).2
      have hv_lt : rk v < Fintype.card V := (e v).2
      omega
  · refine ⟨F₂, ?_, ?_, by omega⟩
    · intro p hp
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    · refine acyclic_of_strict_pot (deleteArcs G F₂) rk ?_
      intro u v huv
      have hadj : G.Adj u v := huv.1
      have hnot : (u, v) ∉ F₂ := huv.2
      have hmemE : (u, v) ∈ E_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      have hlt : rk u < rk v := by
        by_contra hge
        exact hnot (Finset.mem_filter.mpr ⟨hmemE, hge⟩)
      exact hlt

/-- Chudnovsky–Seymour–Sullivan conjecture for dense triangle-free simple digraphs with `4 ≤ orderedNonEdges G ≤ 2 * |V|`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    4 ≤ orderedNonEdges G →
    orderedNonEdges G ≤ 2 * Fintype.card V →
    orderedNonEdges G < 2 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

/-- Chudnovsky–Seymour–Sullivan conjecture for dense triangle-free simple digraphs with `2 * |V| < orderedNonEdges G` and `4 ≤ orderedNonEdges G`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    4 ≤ orderedNonEdges G →
    2 * Fintype.card V < orderedNonEdges G →
    orderedNonEdges G < 2 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

theorem main : H1 → H2 → OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1.H2 := by
  intro h1 h2 V _ _ G _ hc _
  by_cases hle3 : orderedNonEdges G ≤ 3
  · exact near_tournament_case G hc hle3
  · have hge4 : 4 ≤ orderedNonEdges G := by omega
    by_cases hsparse : 2 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card ≤ orderedNonEdges G
    · exact sparse_digraph_case G hc hsparse
    · have hdense : orderedNonEdges G < 2 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card := by
        omega
      by_cases hlin : orderedNonEdges G ≤ 2 * Fintype.card V
      · exact h1 V G hc hge4 hlin hdense
      · exact h2 V G hc hge4 (by omega) hdense

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R1
