import OMAReductions.R_mo_407222_R1_H4_R1

-- Finite inclusion-exclusion and coloring counts.
-- Reuses the canonical definitions of Wolfgang's MO407222 problem, PR173312.
-- Parent reduction by WorkBuddy / DeepSeek-V4.1-Flash, PR239339.

namespace TilingFinite

open Finset
open scoped BigOperators

private lemma interval_delta {α : Type*} [DecidableEq α]
    (E A C : Finset α) (hCE : C ⊆ E) :
    (∑ B ∈ E.powerset, if A ⊆ B ∧ B ⊆ C then (-1 : ℚ) ^ (B.card - A.card) else 0) =
      if A = C then 1 else 0 := by
  classical
  by_cases hAC : A ⊆ C
  · have hs : (∑ B ∈ E.powerset.filter (fun B => A ⊆ B ∧ B ⊆ C),
        (-1 : ℚ) ^ (B.card - A.card)) =
        ∑ D ∈ (C \ A).powerset, (-1 : ℚ) ^ D.card := by
      apply Finset.sum_bij (fun B _ => B \ A)
      · intro B hB
        simp only [mem_filter, mem_powerset] at hB ⊢
        intro x hx
        exact mem_sdiff.mpr ⟨hB.2.2 (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
      · intro B hB D hD heq
        simp only [mem_filter, mem_powerset] at hB hD
        have h1 := union_sdiff_of_subset hB.2.1
        have h2 := union_sdiff_of_subset hD.2.1
        rw [← h1, ← h2, heq]
      · intro D hD
        have hd : D ⊆ C \ A := mem_powerset.mp hD
        have hdis : Disjoint A D := by
          rw [disjoint_left]
          intro x hx hxD
          exact (mem_sdiff.mp (hd hxD)).2 hx
        refine ⟨A ∪ D, ?_, union_sdiff_cancel_left hdis⟩
        simp only [mem_filter, mem_powerset]
        have hdC : D ⊆ C := hd.trans sdiff_subset
        exact ⟨union_subset (hAC.trans hCE) (hdC.trans hCE), subset_union_left,
          union_subset hAC hdC⟩
      · intro B hB
        simp only [mem_filter, mem_powerset] at hB
        rw [card_sdiff_of_subset hB.2.1]
    rw [← sum_filter, hs]
    have hsum : (∑ D ∈ (C \ A).powerset, (-1 : ℚ) ^ D.card) =
        if C \ A = ∅ then 1 else 0 := by
      exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x := C \ A))
    rw [hsum]
    congr 1
    exact propext ⟨fun h => subset_antisymm hAC (sdiff_eq_empty_iff_subset.mp h),
      fun h => by simp [h]⟩
  · have hne : A ≠ C := fun h => hAC (h ▸ subset_refl C)
    rw [if_neg hne]
    apply sum_eq_zero
    intro B _
    exact if_neg (fun h => hAC (h.1.trans h.2))

private lemma finite_inversion {α β : Type*} [DecidableEq α] [Fintype β]
    (E A : Finset α) (f : β → Finset α) (hf : ∀ b, f b ⊆ E) :
    (∑ b : β, if f b = A then (1 : ℚ) else 0) =
    ∑ B ∈ E.powerset, if A ⊆ B then
      (-1 : ℚ) ^ (B.card - A.card) * (∑ b : β, if B ⊆ f b then (1 : ℚ) else 0)
      else 0 := by
  classical
  have hex : ∀ B : Finset α,
      (if A ⊆ B then (-1 : ℚ) ^ (B.card - A.card) *
        (∑ b : β, if B ⊆ f b then (1 : ℚ) else 0) else 0) =
      ∑ b : β, if A ⊆ B ∧ B ⊆ f b then (-1 : ℚ) ^ (B.card - A.card) else 0 := by
    intro B
    by_cases h : A ⊆ B
    · simp only [h, if_pos, true_and, mul_sum, mul_ite, mul_one, mul_zero]
    · simp [h]
  simp_rw [hex]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have hd := interval_delta E A (f b) (hf b)
  simpa only [eq_comm] using hd.symm

private lemma constant_on_walk {V K : Type*} {G : SimpleGraph V} (c : V → K)
    (hc : ∀ u v, G.Adj u v → c u = c v) {u v : V} (w : G.Walk u v) : c u = c v := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hc _ _ h).trans ih

private noncomputable def componentColorEquiv {V K : Type*} (G : SimpleGraph V) :
    {c : V → K // ∀ u v, G.Adj u v → c u = c v} ≃ (G.ConnectedComponent → K) where
  toFun c := Quot.lift c.1 (fun _ _ h => h.elim (constant_on_walk c.1 c.2))
  invFun f := ⟨fun v => f (G.connectedComponentMk v), fun _ _ h =>
    congrArg f (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h)⟩
  left_inv c := by rfl
  right_inv f := by
    funext q
    exact Quot.inductionOn q (fun _ => rfl)

private lemma constant_color_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∑ c : V → Fin k, if ∀ u v, G.Adj u v → c u = c v then (1 : ℚ) else 0) =
      (k : ℚ) ^ Nat.card G.ConnectedComponent := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hc := Fintype.card_congr (componentColorEquiv (K := Fin k) G)
  simp only [Fintype.card_fun, Fintype.card_fin] at hc
  have hs : (∑ c : V → Fin k, if ∀ u v, G.Adj u v → c u = c v then (1 : ℚ) else 0) =
      (Fintype.card {c : V → Fin k // ∀ u v, G.Adj u v → c u = c v} : ℚ) := by
    simp [Fintype.card_subtype, Finset.sum_boole]
  rw [hs, Nat.card_eq_fintype_card]
  exact_mod_cast hc


open OMA.S_mo_407222

private noncomputable def edgeFinset {V : Type} [Fintype V] (G : SimpleGraph V) :
    Finset (Sym2 V) := G.edgeSet.toFinite.toFinset

private lemma mem_edgeFinset {V : Type} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    e ∈ edgeFinset G ↔ e ∈ G.edgeSet := by simp [edgeFinset]

private lemma from_edgeFinset {V : Type} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph.fromEdgeSet (edgeFinset G : Set (Sym2 V)) = G := by
  simp [edgeFinset]

private lemma mono_edges_subset {V : Type} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (c : V → Fin k) : edgeFinset (monoGraph G c) ⊆ edgeFinset G := by
  intro e he
  rw [mem_edgeFinset] at he ⊢
  exact SimpleGraph.edgeSet_mono (show monoGraph G c ≤ G from fun _ _ h => h.1) he

private lemma force_iff {V : Type} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (c : V → Fin k) (B : Finset (Sym2 V)) (hB : B ⊆ edgeFinset G) :
    B ⊆ edgeFinset (monoGraph G c) ↔
      ∀ u v, (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).Adj u v → c u = c v := by
  constructor
  · intro h u v huv
    have he := h huv.1
    rw [mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    exact he.2
  · intro h e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hg := hB he
      rw [mem_edgeFinset, SimpleGraph.mem_edgeSet] at hg
      rw [mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨hg, h u v ⟨he, hg.ne⟩⟩

private lemma force_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (B : Finset (Sym2 V)) (hB : B ⊆ edgeFinset G) :
    (∑ c : V → Fin k, if B ⊆ edgeFinset (monoGraph G c) then (1 : ℚ) else 0) =
      (k : ℚ) ^ Nat.card (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).ConnectedComponent := by
  classical
  simp_rw [force_iff G _ B hB]
  exact constant_color_count _ k

private lemma exact_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (A : Finset (Sym2 V)) :
    (exactEdgeCount (edgeFinset G) A k : ℚ) =
      ∑ c : V → Fin k, if edgeFinset (monoGraph G c) = A then (1 : ℚ) else 0 := by
  classical
  rw [finite_inversion (edgeFinset G) A (fun c : V → Fin k => edgeFinset (monoGraph G c))
    (fun c => mono_edges_subset G c)]
  unfold exactEdgeCount
  push_cast
  apply sum_congr rfl
  intro B hB
  rw [force_count G k B (mem_powerset.mp hB)]

private lemma edge_sum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (stat : SimpleGraph V → ℚ) :
    (∑ A ∈ (edgeFinset G).powerset, (exactEdgeCount (edgeFinset G) A k : ℚ) *
      stat (SimpleGraph.fromEdgeSet (A : Set (Sym2 V)))) =
    ∑ c : V → Fin k, stat (monoGraph G c) := by
  classical
  simp_rw [exact_count G k, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  have hc : edgeFinset (monoGraph G c) ∈ (edgeFinset G).powerset :=
    mem_powerset.mpr (mono_edges_subset G c)
  simp [hc, from_edgeFinset]

end TilingFinite

theorem OMA.solution : OMA.R_mo_407222_R1_H4_R1.H1 := by
  classical
  intro V _ G k s
  unfold OMA.S_mo_407222.meanOverColors OMA.S_mo_407222.edgeAverage
  congr 1
  exact (TilingFinite.edge_sum G k (OMA.S_mo_407222.meanInGraph s)).symm
