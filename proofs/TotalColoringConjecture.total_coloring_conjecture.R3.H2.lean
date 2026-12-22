import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R3
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

-- Step TotalColoringConjecture.total_coloring_conjecture.R3.H2:
-- Rosenfeld (1971) / Vijayaditya (1971): every finite simple graph with maxDegree ≤ 3
-- satisfies totalChromaticNumber ≤ maxDegree + 2.
-- Credit: @scipher888

/-
Total colouring conjecture for subcubic graphs (`R3.H2`):
Direct, self-contained proof of the Rosenfeld (1971) / Vijayaditya (1971) theorem:
every finite simple graph with maximum degree `Δ ≤ 3` has `totalChromaticNumber ≤ Δ + 2`.
-/

namespace TotalColoringR3H2

open SimpleGraph Finset
open scoped Classical

section Basics

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Clean total-coloring predicate separated into vertex and `Sym2`-edge maps. -/
def IsProperTotal (G : SimpleGraph V) {k : ℕ} (cv : V → Fin k) (ce : Sym2 V → Fin k) : Prop :=
  (∀ u v, G.Adj u v → cv u ≠ cv v) ∧
  (∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → ce s(v, u) ≠ ce s(v, w)) ∧
  (∀ u v, G.Adj u v → cv u ≠ ce s(u, v))

omit [Fintype V] [DecidableEq V] in
lemma totalColorable_of_isProperTotal {G : SimpleGraph V} {k : ℕ}
    {cv : V → Fin k} {ce : Sym2 V → Fin k} (h : IsProperTotal G cv ce) :
    G.TotalColorable k := by
  refine ⟨Sum.elim cv (fun e => ce e.1), ?_, ?_, ?_⟩
  · intro u v huv
    exact h.1 u v huv
  · intro e f hef ⟨v, hve, hvf⟩
    rcases e with ⟨e, he⟩
    rcases f with ⟨f, hf⟩
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
    have huw : u ≠ w := by
      intro hEq
      apply hef
      ext
      simp [hEq]
    exact h.2.1 v u w he hf huw
  · intro v e hve
    rcases e with ⟨e, he⟩
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
    exact h.2.2 v u he

omit [DecidableEq V] in
/-- Base case Δ = 0: 2-total-colorable. -/
lemma totalColorable_two_of_deg_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ v, G.degree v = 0) : G.TotalColorable 2 := by
  have noAdj : ∀ u v, ¬ G.Adj u v := by
    intro u v huv
    have hpos : 0 < G.degree u :=
      Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    have := h0 u
    omega
  exact totalColorable_of_isProperTotal (cv := fun _ => 0) (ce := fun _ => 0)
    ⟨fun u v h => (noAdj u v h).elim,
     fun v u _ h => (noAdj v u h).elim,
     fun u v h => (noAdj u v h).elim⟩

/-- Base case Δ ≤ 1: 3-total-colorable. -/
lemma totalColorable_three_of_deg_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 : ∀ v, G.degree v ≤ 1) : G.TotalColorable 3 := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let cv : V → Fin 3 := fun v =>
    if ∃ u, G.Adj u v ∧ (e u).1 < (e v).1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let ce : Sym2 V → Fin 3 := fun _ => ⟨2, by omega⟩
  have unique_nb : ∀ v u w, G.Adj v u → G.Adj v w → u = w := by
    intro v u w hu hw
    by_contra hne
    have hcard : 2 ≤ (G.neighborFinset v).card := by
      have hsub : ({u, w} : Finset V) ⊆ G.neighborFinset v := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr ‹_›
      calc 2 = ({u, w} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
    have := h1 v
    rw [← G.card_neighborFinset_eq_degree] at this
    omega
  refine totalColorable_of_isProperTotal (cv := cv) (ce := ce) ⟨?_, ?_, ?_⟩
  · intro u v huv
    have hne : e u ≠ e v := fun h => G.ne_of_adj huv (e.injective h)
    have hlt_or : (e u).1 < (e v).1 ∨ (e v).1 < (e u).1 := by
      have : (e u).1 ≠ (e v).1 := fun h => hne (Fin.ext h)
      omega
    rcases hlt_or with hlt | hlt
    · have hcv : cv v = ⟨1, by omega⟩ := by
        dsimp [cv]; rw [if_pos ⟨u, huv, hlt⟩]
      have hcu : cv u = ⟨0, by omega⟩ := by
        dsimp [cv]; rw [if_neg]
        rintro ⟨w, hwu, hwlt⟩
        have hwv : w = v := unique_nb u w v hwu.symm huv
        subst hwv; omega
      rw [hcu, hcv]; intro h; cases h
    · have hcu : cv u = ⟨1, by omega⟩ := by
        dsimp [cv]; rw [if_pos ⟨v, huv.symm, hlt⟩]
      have hcv : cv v = ⟨0, by omega⟩ := by
        dsimp [cv]; rw [if_neg]
        rintro ⟨w, hwv, hwlt⟩
        have hwu : w = u := unique_nb v w u hwv.symm huv.symm
        subst hwu; omega
      rw [hcu, hcv]; intro h; cases h
  · intro v u w hu hw hne
    exact (hne (unique_nb v u w hu hw)).elim
  · intro u v _
    dsimp [cv, ce]
    split_ifs <;> (intro h; cases h)

/-- A finite list of distinct vertices forming a chain of edges in `H`. -/
def IsSimplePath (H : SimpleGraph V) (L : List V) : Prop :=
  L.Nodup ∧ L.IsChain H.Adj

lemma neighborFinset_eq_pair_of_deg_le_two {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v ≤ 2) {v a b : V} (ha : H.Adj v a) (hb : H.Adj v b) (hab : a ≠ b) :
    H.neighborFinset v = {a, b} := by
  have hsub : ({a, b} : Finset V) ⊆ H.neighborFinset v := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact (H.mem_neighborFinset _ _).mpr ‹_›
  have hcard : (H.neighborFinset v).card ≤ ({a, b} : Finset V).card := by
    rw [H.card_neighborFinset_eq_degree, Finset.card_pair hab]
    exact hdeg v
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- Every graph with `Δ(H) ≤ 2` and at least one edge has a connected component that is
either a simple path (`m ≥ 2`) or a simple cycle (`m ≥ 3`). -/
lemma exists_component_path_or_cycle (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v ≤ 2) (hne : H.edgeFinset.Nonempty) :
    ∃ (m : ℕ) (p : Fin m → V), Function.Injective p ∧
      (∀ i : Fin m, ∀ w : V, H.Adj (p i) w → w ∈ Set.range p) ∧
      ((2 ≤ m ∧
        (∀ i : Fin m, ∀ h : i.1 + 1 < m, H.Adj (p i) (p ⟨i.1 + 1, h⟩)) ∧
        (∀ i j : Fin m, H.Adj (p i) (p j) → i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
       (3 ≤ m ∧
        (∀ i : Fin m, H.Adj (p i) (p ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) ∧
        (∀ i j : Fin m, H.Adj (p i) (p j) →
          (i.1 + 1) % m = j.1 ∨ (j.1 + 1) % m = i.1))) := by
  -- Exist a simple path of length ≥ 2
  obtain ⟨e0, he0⟩ := hne
  rw [SimpleGraph.mem_edgeFinset] at he0
  have h2 : ∃ L : List V, IsSimplePath H L ∧ 2 ≤ L.length := by
    induction e0 using Sym2.ind with
    | _ u0 v0 =>
      have hadj0 : H.Adj u0 v0 := H.mem_edgeSet.mp he0
      refine ⟨[u0, v0], ⟨?_, ?_⟩, by simp⟩
      · simp [H.ne_of_adj hadj0]
      · simp [hadj0]
  -- Pick a maximum-length simple path (length ≤ Fintype.card V)
  have hbound : ∀ L : List V, IsSimplePath H L → L.length ≤ Fintype.card V := by
    intro L hL
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hL.1).symm
      _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
      _ = Fintype.card V := Finset.card_univ
  let Slen : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ L : List V, IsSimplePath H L ∧ L.length = k)
  have hSlen_ne : Slen.Nonempty := by
    obtain ⟨L, hL, _⟩ := h2
    exact ⟨L.length, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hbound L hL)), L, hL, rfl⟩⟩
  obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image Slen id hSlen_ne
  obtain ⟨_, L, hL, hlen⟩ := mem_filter.mp hmS
  have hm2 : 2 ≤ m := by
    obtain ⟨L0, hL0, hL0_2⟩ := h2
    have hL0S : L0.length ∈ Slen :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hbound L0 hL0)), L0, hL0, rfl⟩
    exact le_trans hL0_2 (hmax L0.length hL0S)
  have hL_max : ∀ L' : List V, IsSimplePath H L' → L'.length ≤ m := by
    intro L' hL'
    have hL'S : L'.length ∈ Slen :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hbound L' hL')), L', hL', rfl⟩
    exact hmax L'.length hL'S
  let p : Fin m → V := fun i => L[i.1]'(by omega)
  have hp_inj : Function.Injective p := by
    intro i j hij
    have := (List.Nodup.getElem_inj_iff hL.1).mp hij
    exact Fin.ext this
  have hp_adj : ∀ i : Fin m, ∀ h : i.1 + 1 < m, H.Adj (p i) (p ⟨i.1 + 1, h⟩) := by
    intro i hi
    have hchain := List.isChain_iff_getElem.mp hL.2
    exact hchain i.1 (by omega)
  -- Internal vertices have exactly their two path neighbors
  have internal_nb : ∀ i : Fin m, 0 < i.1 → (him : i.1 + 1 < m) → ∀ w : V, H.Adj (p i) w →
      w = p ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ ∨ w = p ⟨i.1 + 1, him⟩ := by
    intro i hi0 him w hw
    have hi := i.2
    have ha : H.Adj (p i) (p ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) := by
      have h1 := hp_adj ⟨i.1 - 1, by omega⟩ (show i.1 - 1 + 1 < m by omega)
      have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      rw [heq] at h1
      exact h1.symm
    have hb : H.Adj (p i) (p ⟨i.1 + 1, him⟩) := hp_adj i him
    have hab : p ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ ≠ p ⟨i.1 + 1, him⟩ := by
      intro heq
      have := congrArg Fin.val (hp_inj heq)
      dsimp at this
      omega
    have hnf := neighborFinset_eq_pair_of_deg_le_two hdeg ha hb hab
    have hw' : w ∈ H.neighborFinset (p i) := (H.mem_neighborFinset _ _).mpr hw
    rw [hnf, mem_insert, mem_singleton] at hw'
    exact hw'
  -- Every neighbor of p 0 lies in range p
  have head_in_range : ∀ w : V, H.Adj (p ⟨0, by omega⟩) w → w ∈ Set.range p := by
    intro w hw
    by_contra hnot
    have hwL : w ∉ L := by
      intro hmem
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
      exact hnot ⟨⟨idx, by omega⟩, rfl⟩
    have hL' : IsSimplePath H (w :: L) := by
      refine ⟨List.nodup_cons.mpr ⟨hwL, hL.1⟩, ?_⟩
      cases hLeq : L with
      | nil => simp [hLeq] at hlen; omega
      | cons a tl =>
        rw [List.isChain_cons_cons]
        refine ⟨?_, ?_⟩
        · have ha : a = p ⟨0, by omega⟩ := by simp [p, hLeq]
          rw [ha]; exact hw.symm
        · rw [← hLeq]; exact hL.2
    have hle := hL_max (w :: L) hL'
    simp [hlen] at hle
  -- Every neighbor of p (m-1) lies in range p
  have last_in_range : ∀ w : V, H.Adj (p ⟨m - 1, by omega⟩) w → w ∈ Set.range p := by
    intro w hw
    by_contra hnot
    have hwL : w ∉ L := by
      intro hmem
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
      exact hnot ⟨⟨idx, by omega⟩, rfl⟩
    have hL' : IsSimplePath H (L ++ [w]) := by
      refine ⟨List.nodup_append.mpr ⟨hL.1, List.nodup_singleton w, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy; exact hwL hx
      · rw [List.isChain_append]
        refine ⟨hL.2, List.isChain_singleton w, ?_⟩
        intro x hx y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        have hlast : L.getLast? = some (p ⟨m - 1, by omega⟩) := by
          rw [List.getLast?_eq_getElem?]
          simp [p, hlen]
        rw [hlast, Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact hw
    have hle := hL_max (L ++ [w]) hL'
    simp [hlen] at hle
  -- Case split on whether endpoints are adjacent with m ≥ 3 (cycle) or not (path)
  by_cases hcyc : 3 ≤ m ∧ H.Adj (p ⟨0, by omega⟩) (p ⟨m - 1, by omega⟩)
  · refine ⟨m, p, hp_inj, ?_, Or.inr ⟨hcyc.1, ?_, ?_⟩⟩
    · intro i w hw
      have hi := i.2
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this] at hw; exact head_in_range w hw
      · by_cases him : i.1 + 1 < m
        · rcases internal_nb i (by omega) him w hw with rfl | rfl <;> exact ⟨_, rfl⟩
        · have : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this] at hw; exact last_in_range w hw
    · intro i
      have hi := i.2
      by_cases him : i.1 + 1 < m
      · have hmod : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt him
        convert hp_adj i him using 2
        exact Fin.ext hmod
      · have hi_last : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_last]
        convert hcyc.2.symm using 2
        exact Fin.ext (by dsimp; rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self])
    · intro i j hij
      have hnb_cyc : ∀ k : Fin m, H.neighborFinset (p k) =
          {p ⟨(k.1 + 1) % m, Nat.mod_lt _ (by omega)⟩,
           p ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩} := by
        intro k
        have hklt := k.2
        have h1 : H.Adj (p k) (p ⟨(k.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
          by_cases hk : k.1 + 1 < m
          · convert hp_adj k hk using 2; exact Fin.ext (Nat.mod_eq_of_lt hk)
          · have hk' : k = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hk']
            convert hcyc.2.symm using 2
            exact Fin.ext (by dsimp; rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self])
        have h2 : H.Adj (p k) (p ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩) := by
          by_cases hk0 : k.1 = 0
          · have hk' : k = ⟨0, by omega⟩ := Fin.ext hk0
            rw [hk']
            convert hcyc.2 using 2
            exact Fin.ext (by dsimp; rw [zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)])
          · have hprev := hp_adj ⟨k.1 - 1, by omega⟩ (show k.1 - 1 + 1 < m by omega)
            have heq1 : (⟨k.1 - 1 + 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
            rw [heq1] at hprev
            convert hprev.symm using 2
            have hmod : (k.1 + m - 1) % m = k.1 - 1 := by
              have hadd : k.1 + m - 1 = (k.1 - 1) + m := by omega
              rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            exact Fin.ext hmod
        have hne_nb : p ⟨(k.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ ≠
            p ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          intro hEq
          have hfin := hp_inj hEq
          simp only [Fin.mk.injEq] at hfin
          have hklt := k.2
          have hm3 := hcyc.1
          by_cases h1lt : k.1 + 1 < m
          · rw [Nat.mod_eq_of_lt h1lt] at hfin
            by_cases hk0 : k.1 = 0
            · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)] at hfin; omega
            · have : (k.1 + m - 1) % m = k.1 - 1 := by
                have : k.1 + m - 1 = (k.1 - 1) + m := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [this] at hfin; omega
          · have hk' : k.1 = m - 1 := by omega
            rw [hk'] at hfin
            have hL1 : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel (by omega)]; simp
            have hR1 : (m - 1 + m - 1) % m = m - 2 := by
              have : m - 1 + m - 1 = (m - 2) + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hL1, hR1] at hfin; omega
        exact neighborFinset_eq_pair_of_deg_le_two hdeg h1 h2 hne_nb
      have hjmem : p j ∈ H.neighborFinset (p i) := (H.mem_neighborFinset _ _).mpr hij
      rw [hnb_cyc i, mem_insert, mem_singleton] at hjmem
      rcases hjmem with h1 | h2
      · left
        have := hp_inj h1
        exact (Fin.mk.inj this).symm
      · right
        have hfin := Fin.mk.inj (hp_inj h2)
        have hilt := i.2
        have hjlt := j.2
        have hm3 := hcyc.1
        by_cases hi0 : i.1 = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hfin
          rw [hfin, hi0, Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have : (i.1 + m - 1) % m = i.1 - 1 := by
            have : i.1 + m - 1 = (i.1 - 1) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this] at hfin
          rw [hfin, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hilt]
  · -- Path case
    refine ⟨m, p, hp_inj, ?_, Or.inl ⟨hm2, hp_adj, ?_⟩⟩
    · intro i w hw
      have hi := i.2
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this] at hw; exact head_in_range w hw
      · by_cases him : i.1 + 1 < m
        · rcases internal_nb i (by omega) him w hw with rfl | rfl <;> exact ⟨_, rfl⟩
        · have : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this] at hw; exact last_in_range w hw
    · intro i j hij
      have hi := i.2; have hj := j.2
      by_cases hi_int : 0 < i.1 ∧ i.1 + 1 < m
      · rcases internal_nb i hi_int.1 hi_int.2 (p j) hij with h1 | h2
        · right; have := congrArg Fin.val (hp_inj h1); dsimp at this; omega
        · left; have := congrArg Fin.val (hp_inj h2); dsimp at this; omega
      · by_cases hj_int : 0 < j.1 ∧ j.1 + 1 < m
        · rcases internal_nb j hj_int.1 hj_int.2 (p i) hij.symm with h1 | h2
          · left; have := congrArg Fin.val (hp_inj h1); dsimp at this; omega
          · right; have := congrArg Fin.val (hp_inj h2); dsimp at this; omega
        · -- Both i and j are in {0, m - 1}
          have hne : i.1 ≠ j.1 := fun h => H.ne_of_adj hij (congrArg p (Fin.ext h))
          have hi_end : i.1 = 0 ∨ i.1 = m - 1 := by omega
          have hj_end : j.1 = 0 ∨ j.1 = m - 1 := by omega
          rcases hi_end with hi0 | him <;> rcases hj_end with hj0 | hjm
          · omega
          · by_cases hm3 : 3 ≤ m
            · exfalso; apply hcyc; refine ⟨hm3, ?_⟩
              have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
              have hj' : j = ⟨m - 1, by omega⟩ := Fin.ext hjm
              rw [hi', hj'] at hij; exact hij
            · left; omega
          · by_cases hm3 : 3 ≤ m
            · exfalso; apply hcyc; refine ⟨hm3, ?_⟩
              have hi' : i = ⟨m - 1, by omega⟩ := Fin.ext him
              have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
              rw [hi', hj'] at hij; exact hij.symm
            · right; omega
          · omega

/-- Deleting all edges touching a closed component `S = Set.range p` produces a subgraph
with strictly fewer edges when `p` has at least one edge. -/
def deleteComponent (H : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ u ∉ S ∧ v ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

omit [Fintype V] [DecidableEq V] in
lemma deleteComponent_le (H : SimpleGraph V) (S : Set V) : deleteComponent H S ≤ H :=
  fun _ _ h => h.1

omit [DecidableEq V] in
lemma deleteComponent_degree_le (H : SimpleGraph V) [DecidableRel H.Adj] (S : Set V) (v : V) :
    (deleteComponent H S).degree v ≤ H.degree v := by
  classical
  apply Finset.card_le_card
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact hw.1

omit [DecidableEq V] in
lemma deleteComponent_degree_eq_of_notMem (H : SimpleGraph V) [DecidableRel H.Adj] {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ w, H.Adj u w → w ∈ S) {v : V} (hv : v ∉ S) :
    (deleteComponent H S).degree v = H.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  dsimp only [deleteComponent]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, hv, ?_⟩
    intro hwS
    exact hv (hclosed w hwS v h.symm)

omit [DecidableEq V] in
lemma deleteComponent_degree_eq_zero_of_mem (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Set V) {v : V} (hv : v ∈ S) :
    (deleteComponent H S).degree v = 0 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw
  exact hw.2.1 hv

omit [DecidableEq V] in
lemma deleteComponent_edgeCard_lt (H : SimpleGraph V) [DecidableRel H.Adj] (S : Set V)
    {u v : V} (huv : H.Adj u v) (hu : u ∈ S) :
    (deleteComponent H S).edgeFinset.card < H.edgeFinset.card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono (deleteComponent_le H S) he
  · intro hEq
    have hmem : s(u, v) ∈ H.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr huv
    rw [← hEq, SimpleGraph.mem_edgeFinset] at hmem
    exact hmem.2.1 hu

/-- Base case Δ ≤ 2: 4-total-colorable via component decomposition. -/
lemma properTotal_four_of_deg_le_two :
    ∀ n : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = n → (∀ v, H.degree v ≤ 2) →
      ∃ (cv : V → Fin 4) (ce : Sym2 V → Fin 4), IsProperTotal H cv ce := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H _ hcard hdeg
    by_cases hne : H.edgeFinset.Nonempty
    · obtain ⟨m, p, hp_inj, hclosed, hpc⟩ := exists_component_path_or_cycle H hdeg hne
      let S : Set V := Set.range p
      have hclosedS : ∀ u ∈ S, ∀ w, H.Adj u w → w ∈ S := by
        rintro u ⟨i, rfl⟩ w hw
        exact hclosed i w hw
      have hlt : (deleteComponent H S).edgeFinset.card < n := by
        rw [← hcard]
        rcases hpc with ⟨hm2, hadj, _⟩ | ⟨hm3, hadj, _⟩
        · exact deleteComponent_edgeCard_lt H S (hadj ⟨0, by omega⟩ (show 0 + 1 < m by omega)) ⟨⟨0, by omega⟩, rfl⟩
        · exact deleteComponent_edgeCard_lt H S (hadj ⟨0, by omega⟩) ⟨⟨0, by omega⟩, rfl⟩
      obtain ⟨cv', ce', htot'⟩ :=
        ih _ hlt (deleteComponent H S) rfl (fun v => le_trans (deleteComponent_degree_le H S v) (hdeg v))
      rcases hpc with ⟨hm2, hadj, honly⟩ | ⟨hm3, hadj, honly⟩
      · -- Path component: vertices get i % 2 ∈ {0,1}, edges s(p i, p (i+1)) get 2 + i % 2 ∈ {2,3}
        let cv : V → Fin 4 := fun v =>
          if h : v ∈ S then ⟨(Classical.choose h).1 % 2, by omega⟩ else cv' v
        let ce : Sym2 V → Fin 4 := fun e =>
          if h : ∃ i : Fin m, ∃ hi : i.1 + 1 < m, e = s(p i, p ⟨i.1 + 1, hi⟩) then
            ⟨2 + (Classical.choose h).1 % 2, by omega⟩
          else ce' e
        have hcv_p : ∀ i : Fin m, cv (p i) = ⟨i.1 % 2, by omega⟩ := by
          intro i
          have hmem : p i ∈ S := ⟨i, rfl⟩
          dsimp [cv]; rw [dif_pos hmem]
          have hch : Classical.choose hmem = i := hp_inj (Classical.choose_spec hmem)
          apply Fin.ext; simp [hch]
        have hce_p : ∀ (i : Fin m) (hi : i.1 + 1 < m),
            ce s(p i, p ⟨i.1 + 1, hi⟩) = ⟨2 + i.1 % 2, by omega⟩ := by
          intro i hi
          have hex : ∃ k : Fin m, ∃ hk : k.1 + 1 < m,
              s(p i, p ⟨i.1 + 1, hi⟩) = s(p k, p ⟨k.1 + 1, hk⟩) := ⟨i, hi, rfl⟩
          dsimp [ce]; rw [dif_pos hex]
          obtain ⟨hk, hEq⟩ := Classical.choose_spec hex
          set k := Classical.choose hex
          rw [Sym2.eq_iff] at hEq
          have hki : k.1 = i.1 := by
            rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact (congrArg Fin.val (hp_inj h1)).symm
            · have ha := congrArg Fin.val (hp_inj h1)
              have hb := congrArg Fin.val (hp_inj h2)
              dsimp at ha hb; omega
          apply Fin.ext; dsimp; rw [hki]
        refine ⟨cv, ce, ?_, ?_, ?_⟩
        · intro u v huv
          by_cases hu : u ∈ S
          · obtain ⟨i, rfl⟩ := hu
            obtain ⟨j, rfl⟩ := hclosed i v huv
            rw [hcv_p i, hcv_p j]
            rcases honly i j huv with h | h <;> (intro hEq; have := Fin.mk.inj hEq; omega)
          · have hv : v ∉ S := fun hvS => hu (hclosedS v hvS u huv.symm)
            dsimp [cv]; rw [dif_neg hu, dif_neg hv]
            exact htot'.1 u v ⟨huv, hu, hv⟩
        · intro v u w hvu hvw huw
          by_cases hv : v ∈ S
          · obtain ⟨i, rfl⟩ := hv
            obtain ⟨j, rfl⟩ := hclosed i u hvu
            obtain ⟨k, rfl⟩ := hclosed i w hvw
            have hjk : j.1 ≠ k.1 := fun h => huw (congrArg p (Fin.ext h))
            rcases honly i j hvu with h1 | h1 <;> rcases honly i k hvw with h2 | h2
            · omega
            · have hj' : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1.symm
              have hi' : i = ⟨k.1 + 1, by omega⟩ := Fin.ext h2.symm
              rw [hj', hce_p i (by omega), Sym2.eq_swap, hi', hce_p k (by omega)]
              intro hEq; have := Fin.mk.inj hEq; omega
            · have hi' : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h1.symm
              have hk' : k = ⟨i.1 + 1, by omega⟩ := Fin.ext h2.symm
              rw [Sym2.eq_swap, hi', hce_p j (by omega), ← hi', hk', hce_p i (by omega)]
              intro hEq; have := Fin.mk.inj hEq; omega
            · omega
          · have hu : u ∉ S := fun huS => hv (hclosedS u huS v hvu.symm)
            have hw : w ∉ S := fun hwS => hv (hclosedS w hwS v hvw.symm)
            have hne1 : ¬ ∃ i : Fin m, ∃ hi : i.1 + 1 < m, s(v, u) = s(p i, p ⟨i.1 + 1, hi⟩) := by
              rintro ⟨i, hi, hEq⟩
              have hvmem : v ∈ s(p i, p ⟨i.1 + 1, hi⟩) := hEq ▸ Sym2.mem_mk_left v u
              rw [Sym2.mem_iff] at hvmem
              rcases hvmem with rfl | rfl <;> exact hv ⟨_, rfl⟩
            have hne2 : ¬ ∃ i : Fin m, ∃ hi : i.1 + 1 < m, s(v, w) = s(p i, p ⟨i.1 + 1, hi⟩) := by
              rintro ⟨i, hi, hEq⟩
              have hvmem : v ∈ s(p i, p ⟨i.1 + 1, hi⟩) := hEq ▸ Sym2.mem_mk_left v w
              rw [Sym2.mem_iff] at hvmem
              rcases hvmem with rfl | rfl <;> exact hv ⟨_, rfl⟩
            dsimp [ce]; rw [dif_neg hne1, dif_neg hne2]
            exact htot'.2.1 v u w ⟨hvu, hv, hu⟩ ⟨hvw, hv, hw⟩ huw
        · intro u v huv
          by_cases hu : u ∈ S
          · obtain ⟨i, rfl⟩ := hu
            obtain ⟨j, rfl⟩ := hclosed i v huv
            rw [hcv_p i]
            rcases honly i j huv with h | h
            · have hj' : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h.symm
              rw [hj', hce_p i (by omega)]
              intro hEq; have := Fin.mk.inj hEq; omega
            · have hi' : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h.symm
              rw [Sym2.eq_swap, hi', hce_p j (by omega)]
              intro hEq; have := Fin.mk.inj hEq; omega
          · have hv : v ∉ S := fun hvS => hu (hclosedS v hvS u huv.symm)
            have hne1 : ¬ ∃ i : Fin m, ∃ hi : i.1 + 1 < m, s(u, v) = s(p i, p ⟨i.1 + 1, hi⟩) := by
              rintro ⟨i, hi, hEq⟩
              have humem : u ∈ s(p i, p ⟨i.1 + 1, hi⟩) := hEq ▸ Sym2.mem_mk_left u v
              rw [Sym2.mem_iff] at humem
              rcases humem with rfl | rfl <;> exact hu ⟨_, rfl⟩
            dsimp [cv, ce]; rw [dif_neg hu, dif_neg hne1]
            exact htot'.2.2 u v ⟨huv, hu, hv⟩
      · -- Cycle component (m ≥ 3)
        let vCol : Fin m → Fin 4 := fun i =>
          if hm : m = 3 then ⟨i.1, by omega⟩
          else if Even m then ⟨i.1 % 2, by omega⟩
          else if i.1 = m - 1 then ⟨2, by omega⟩
          else ⟨i.1 % 2, by omega⟩
        let eCol : Fin m → Fin 4 := fun i =>
          if m = 3 then ⟨(i.1 + 2) % 3, by omega⟩
          else if Even m then ⟨2 + i.1 % 2, by omega⟩
          else if i.1 = m - 1 then ⟨3, by omega⟩
          else if i.1 = m - 2 then ⟨0, by omega⟩
          else ⟨2 + i.1 % 2, by omega⟩
        let next : Fin m → Fin m := fun i => ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
        let cv : V → Fin 4 := fun v =>
          if h : v ∈ S then vCol (Classical.choose h) else cv' v
        let ce : Sym2 V → Fin 4 := fun e =>
          if h : ∃ i : Fin m, e = s(p i, p (next i)) then eCol (Classical.choose h) else ce' e
        have hcv_p : ∀ i : Fin m, cv (p i) = vCol i := by
          intro i
          have hmem : p i ∈ S := ⟨i, rfl⟩
          dsimp [cv]; rw [dif_pos hmem]
          rw [hp_inj (Classical.choose_spec hmem)]
        have hce_p : ∀ i : Fin m, ce s(p i, p (next i)) = eCol i := by
          intro i
          have hex : ∃ k : Fin m, s(p i, p (next i)) = s(p k, p (next k)) := ⟨i, rfl⟩
          dsimp [ce]; rw [dif_pos hex]
          have hEq := Classical.choose_spec hex
          set k := Classical.choose hex
          rw [Sym2.eq_iff] at hEq
          have hki : k = i := by
            rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact (hp_inj h1).symm
            · exfalso
              have ha : i.1 = (k.1 + 1) % m := congrArg Fin.val (hp_inj h1)
              have hb : (i.1 + 1) % m = k.1 := congrArg Fin.val (hp_inj h2)
              have hilt := i.2; have hklt := k.2
              have hmod : (i.1 + 2) % m = i.1 := by
                have h1 : (k.1 + 1) % m = ((i.1 + 1) % m + 1) % m := by rw [← hb]
                rw [Nat.mod_add_mod] at h1
                have h2 : i.1 + 1 + 1 = i.1 + 2 := by omega
                rw [h2] at h1
                rw [← h1, ← ha]
              by_cases h2lt : i.1 + 2 < m
              · rw [Nat.mod_eq_of_lt h2lt] at hmod; omega
              · have hsub : (i.1 + 2) % m = i.1 + 2 - m := by
                  have h1 : i.1 + 2 = (i.1 + 2 - m) + m := by omega
                  calc (i.1 + 2) % m = ((i.1 + 2 - m) + m) % m := congrArg (· % m) h1
                    _ = (i.1 + 2 - m) % m := Nat.add_mod_right _ _
                    _ = i.1 + 2 - m := Nat.mod_eq_of_lt (by omega)
                rw [hsub] at hmod; omega
          rw [hki]
        -- Verify cycle coloring rules arithmetically (work on .val : ℕ to avoid dependent Fin rewrites)
        have hv_val : ∀ i : Fin m, (vCol i).1 =
            if m = 3 then i.1
            else if Even m then i.1 % 2
            else if i.1 = m - 1 then 2
            else i.1 % 2 := by
          intro i; dsimp [vCol]
          split_ifs <;> rfl
        have he_val : ∀ i : Fin m, (eCol i).1 =
            if m = 3 then (i.1 + 2) % 3
            else if Even m then 2 + i.1 % 2
            else if i.1 = m - 1 then 3
            else if i.1 = m - 2 then 0
            else 2 + i.1 % 2 := by
          intro i; dsimp [eCol]
          split_ifs <;> rfl
        have hv_ne_next : ∀ i : Fin m, vCol i ≠ vCol (next i) := by
          intro i hEq
          have hVal := congrArg Fin.val hEq
          rw [hv_val, hv_val] at hVal
          dsimp [next] at hVal
          have hi := i.2
          by_cases hm3eq : m = 3
          · simp only [hm3eq, ↓reduceIte] at hVal; omega
          · simp only [hm3eq, ↓reduceIte] at hVal
            by_cases hev : Even m
            · simp only [hev, ↓reduceIte] at hVal
              obtain ⟨t, rfl⟩ := hev
              by_cases hlt : i.1 + 1 < t + t
              · rw [Nat.mod_eq_of_lt hlt] at hVal; omega
              · have hi' : i.1 = t + t - 1 := by omega
                rw [hi', Nat.sub_add_cancel (by omega), Nat.mod_self] at hVal; omega
            · simp only [hev, ↓reduceIte] at hVal
              have hodd : m % 2 = 1 := by rw [Nat.even_iff] at hev; omega
              by_cases h1 : i.1 = m - 1
              · have hnext : (i.1 + 1) % m = 0 := by rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
                simp only [hnext] at hVal
                simp only [if_pos h1, if_neg (show (0 : ℕ) ≠ m - 1 by omega)] at hVal; omega
              · have hlt : i.1 + 1 < m := by omega
                simp only [if_neg h1, Nat.mod_eq_of_lt hlt] at hVal
                by_cases h2 : i.1 + 1 = m - 1
                · simp only [if_pos h2] at hVal; omega
                · simp only [if_neg h2] at hVal; omega
        have he_ne_next : ∀ i : Fin m, eCol i ≠ eCol (next i) := by
          intro i hEq
          have hVal := congrArg Fin.val hEq
          rw [he_val, he_val] at hVal
          dsimp [next] at hVal
          have hi := i.2
          by_cases hm3eq : m = 3
          · simp only [hm3eq, ↓reduceIte] at hVal; omega
          · simp only [hm3eq, ↓reduceIte] at hVal
            by_cases hev : Even m
            · simp only [hev, ↓reduceIte] at hVal
              obtain ⟨t, rfl⟩ := hev
              by_cases hlt : i.1 + 1 < t + t
              · simp only [Nat.mod_eq_of_lt hlt] at hVal; omega
              · have hi' : i.1 = t + t - 1 := by omega
                rw [hi', Nat.sub_add_cancel (by omega), Nat.mod_self] at hVal; omega
            · simp only [hev, ↓reduceIte] at hVal
              have hodd : m % 2 = 1 := by rw [Nat.even_iff] at hev; omega
              have hm5 : 5 ≤ m := by omega
              by_cases h1 : i.1 = m - 1
              · have hnext : (i.1 + 1) % m = 0 := by rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
                simp only [hnext] at hVal
                simp only [if_pos h1, if_neg (show (0 : ℕ) ≠ m - 1 by omega),
                  if_neg (show (0 : ℕ) ≠ m - 2 by omega)] at hVal; omega
              · have hlt : i.1 + 1 < m := by omega
                simp only [if_neg h1, Nat.mod_eq_of_lt hlt] at hVal
                by_cases h2 : i.1 = m - 2
                · simp only [if_pos h2, if_pos (show i.1 + 1 = m - 1 by omega)] at hVal; omega
                · simp only [if_neg h2, if_neg (show i.1 + 1 ≠ m - 1 by omega)] at hVal
                  by_cases h3 : i.1 + 1 = m - 2
                  · simp only [if_pos h3] at hVal; omega
                  · simp only [if_neg h3] at hVal; omega
        have hv_ne_e : ∀ i : Fin m, vCol i ≠ eCol i ∧ vCol (next i) ≠ eCol i := by
          intro i
          have hi := i.2
          constructor <;> (intro hEq; have hVal := congrArg Fin.val hEq; rw [hv_val, he_val] at hVal; try dsimp [next] at hVal)
          · by_cases hm3eq : m = 3
            · simp only [hm3eq, ↓reduceIte] at hVal; omega
            · simp only [hm3eq, ↓reduceIte] at hVal
              by_cases hev : Even m
              · simp only [hev, ↓reduceIte] at hVal; omega
              · simp only [hev, ↓reduceIte] at hVal
                have hodd : m % 2 = 1 := by rw [Nat.even_iff] at hev; omega
                have hm5 : 5 ≤ m := by omega
                by_cases h1 : i.1 = m - 1
                · simp only [if_pos h1] at hVal; omega
                · simp only [if_neg h1] at hVal
                  by_cases h2 : i.1 = m - 2
                  · simp only [if_pos h2] at hVal; omega
                  · simp only [if_neg h2] at hVal; omega
          · by_cases hm3eq : m = 3
            · simp only [hm3eq, ↓reduceIte] at hVal; omega
            · simp only [hm3eq, ↓reduceIte] at hVal
              by_cases hev : Even m
              · simp only [hev, ↓reduceIte] at hVal; omega
              · simp only [hev, ↓reduceIte] at hVal
                have hodd : m % 2 = 1 := by rw [Nat.even_iff] at hev; omega
                have hm5 : 5 ≤ m := by omega
                by_cases h1 : i.1 = m - 1
                · have hnext : (i.1 + 1) % m = 0 := by rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
                  simp only [if_pos h1, hnext, if_neg (show (0 : ℕ) ≠ m - 1 by omega)] at hVal; omega
                · have hlt : i.1 + 1 < m := by omega
                  simp only [if_neg h1, Nat.mod_eq_of_lt hlt] at hVal
                  by_cases h2 : i.1 = m - 2
                  · simp only [if_pos h2, if_pos (show i.1 + 1 = m - 1 by omega)] at hVal; omega
                  · simp only [if_neg h2, if_neg (show i.1 + 1 ≠ m - 1 by omega)] at hVal; omega
        refine ⟨cv, ce, ?_, ?_, ?_⟩
        · intro u v huv
          by_cases hu : u ∈ S
          · obtain ⟨i, rfl⟩ := hu
            obtain ⟨j, rfl⟩ := hclosed i v huv
            rw [hcv_p i, hcv_p j]
            rcases honly i j huv with h | h
            · have hj' : j = next i := Fin.ext h.symm
              rw [hj']; exact hv_ne_next i
            · have hi' : i = next j := Fin.ext h.symm
              rw [hi']; exact (hv_ne_next j).symm
          · have hv : v ∉ S := fun hvS => hu (hclosedS v hvS u huv.symm)
            dsimp [cv]; rw [dif_neg hu, dif_neg hv]
            exact htot'.1 u v ⟨huv, hu, hv⟩
        · intro v u w hvu hvw huw
          by_cases hv : v ∈ S
          · obtain ⟨i, rfl⟩ := hv
            obtain ⟨j, rfl⟩ := hclosed i u hvu
            obtain ⟨k, rfl⟩ := hclosed i w hvw
            have hjk : j ≠ k := fun h => huw (congrArg p h)
            rcases honly i j hvu with h1 | h1 <;> rcases honly i k hvw with h2 | h2
            · exact (hjk (Fin.ext (by omega))).elim
            · have hj' : j = next i := Fin.ext h1.symm
              have hi' : i = next k := Fin.ext h2.symm
              rw [hj', hce_p i, Sym2.eq_swap, hi', hce_p k]
              exact (he_ne_next k).symm
            · have hi' : i = next j := Fin.ext h1.symm
              have hk' : k = next i := Fin.ext h2.symm
              rw [Sym2.eq_swap, hi', hce_p j, ← hi', hk', hce_p i, hi']
              exact he_ne_next j
            · exfalso; apply hjk; apply Fin.ext
              have hjlt := j.2; have hklt := k.2
              by_cases hj1 : j.1 + 1 < m <;> by_cases hk1 : k.1 + 1 < m
              · rw [Nat.mod_eq_of_lt hj1] at h1; rw [Nat.mod_eq_of_lt hk1] at h2; omega
              · rw [Nat.mod_eq_of_lt hj1] at h1
                have : k.1 = m - 1 := by omega
                rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h2; omega
              · rw [Nat.mod_eq_of_lt hk1] at h2
                have : j.1 = m - 1 := by omega
                rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h1; omega
              · omega
          · have hu : u ∉ S := fun huS => hv (hclosedS u huS v hvu.symm)
            have hw : w ∉ S := fun hwS => hv (hclosedS w hwS v hvw.symm)
            have hne1 : ¬ ∃ i : Fin m, s(v, u) = s(p i, p (next i)) := by
              rintro ⟨i, hEq⟩
              have hvmem : v ∈ s(p i, p (next i)) := hEq ▸ Sym2.mem_mk_left v u
              rw [Sym2.mem_iff] at hvmem
              rcases hvmem with rfl | rfl <;> exact hv ⟨_, rfl⟩
            have hne2 : ¬ ∃ i : Fin m, s(v, w) = s(p i, p (next i)) := by
              rintro ⟨i, hEq⟩
              have hvmem : v ∈ s(p i, p (next i)) := hEq ▸ Sym2.mem_mk_left v w
              rw [Sym2.mem_iff] at hvmem
              rcases hvmem with rfl | rfl <;> exact hv ⟨_, rfl⟩
            dsimp [ce]; rw [dif_neg hne1, dif_neg hne2]
            exact htot'.2.1 v u w ⟨hvu, hv, hu⟩ ⟨hvw, hv, hw⟩ huw
        · intro u v huv
          by_cases hu : u ∈ S
          · obtain ⟨i, rfl⟩ := hu
            obtain ⟨j, rfl⟩ := hclosed i v huv
            rw [hcv_p i]
            rcases honly i j huv with h | h
            · have hj' : j = next i := Fin.ext h.symm
              rw [hj', hce_p i]
              exact (hv_ne_e i).1
            · have hi' : i = next j := Fin.ext h.symm
              rw [Sym2.eq_swap, hi', hce_p j]
              exact (hv_ne_e j).2
          · have hv : v ∉ S := fun hvS => hu (hclosedS v hvS u huv.symm)
            have hne1 : ¬ ∃ i : Fin m, s(u, v) = s(p i, p (next i)) := by
              rintro ⟨i, hEq⟩
              have humem : u ∈ s(p i, p (next i)) := hEq ▸ Sym2.mem_mk_left u v
              rw [Sym2.mem_iff] at humem
              rcases humem with rfl | rfl <;> exact hu ⟨_, rfl⟩
            dsimp [cv, ce]; rw [dif_neg hu, dif_neg hne1]
            exact htot'.2.2 u v ⟨huv, hu, hv⟩
    · -- No edges at all
      have noAdj : ∀ u v, ¬ H.Adj u v := by
        intro u v huv
        exact hne ⟨s(u, v), (SimpleGraph.mem_edgeFinset).mpr huv⟩
      exact ⟨fun _ => 0, fun _ => 0,
        fun u v h => (noAdj u v h).elim,
        fun v u _ h => (noAdj v u h).elim,
        fun u v h => (noAdj u v h).elim⟩

end Basics

section Konig

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Proper `3`-edge-coloring predicate on `Sym2 V`. -/
def IsProperEdge3 (B : SimpleGraph V) (ce : Sym2 V → Fin 3) : Prop :=
  ∀ x y z, B.Adj x y → B.Adj x z → y ≠ z → ce s(x, y) ≠ ce s(x, z)

/-- Flip between two distinct colors `α, β : Fin 3`. -/
def swapColor (α β c : Fin 3) : Fin 3 :=
  if c = α then β else if c = β then α else c

lemma swapColor_α {α β : Fin 3} : swapColor α β α = β := by simp [swapColor]
lemma swapColor_β {α β : Fin 3} (hne : α ≠ β) : swapColor α β β = α := by
  simp [swapColor, hne.symm]

/-- Predicate asserting that if a walk is non-empty, its first edge does not have color `c`. -/
def FirstEdgeNe {K : SimpleGraph V} (ce : Sym2 V → Fin 3) (c : Fin 3) :
    ∀ {x y : V}, K.Walk x y → Prop
  | _, _, .nil => True
  | x, _, .cons (v := z) _ _ => ce s(x, z) ≠ c

omit [Fintype V] in
/-- Along any path in the `(α, β)`-Kempe subgraph of a bipartite graph `B'`, colors alternate
between `α` and `β`, and membership in `I` alternates at every step. -/
lemma kempe_path_parity {B' K : SimpleGraph V} {I : Finset V} {ce : Sym2 V → Fin 3}
    {α β : Fin 3} (hαβ : α ≠ β)
    (hbip : ∀ x y, B'.Adj x y → (x ∈ I ↔ y ∉ I))
    (hproper : IsProperEdge3 B' ce)
    (hK_le : K ≤ B')
    (hK_col : ∀ x y, K.Adj x y → ce s(x, y) = α ∨ ce s(x, y) = β) :
    ∀ {x y : V} (w : K.Walk x y), w.IsPath →
      ∀ (c_prev : Fin 3), (c_prev = α ∨ c_prev = β) →
      FirstEdgeNe ce c_prev w →
      ((x ∈ I ↔ y ∈ I) ↔ Even w.length) ∧
      (0 < w.length →
        ∃ a : V, K.Adj a y ∧
          ce s(a, y) = if Even w.length then c_prev else swapColor α β c_prev) := by
  intro x y w
  induction w with
  | nil =>
    intro _ _ _ _
    exact ⟨by simp, fun h => by simp at h⟩
  | @cons x z y hxz w' ih =>
    intro hpath c_prev hcprev hfirst
    change ce s(x, z) ≠ c_prev at hfirst
    have hcol_xz : ce s(x, z) = swapColor α β c_prev := by
      rcases hK_col x z hxz with h1 | h1 <;> rcases hcprev with rfl | rfl
      · exact (hfirst h1).elim
      · rw [h1, swapColor_β hαβ]
      · rw [h1, swapColor_α]
      · exact (hfirst h1).elim
    have hxz_bip : x ∈ I ↔ z ∉ I := hbip x z (hK_le hxz)
    cases w' with
    | nil =>
      refine ⟨?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, zero_add]
        have hnot_ev : ¬ Even (1 : ℕ) := by decide
        simp [hnot_ev, hxz_bip]
      · intro _
        refine ⟨x, hxz, ?_⟩
        simp [hcol_xz]
    | @cons _ z' _ hzz' w'' =>
      have hpath' : (SimpleGraph.Walk.cons hzz' w'').IsPath := hpath.of_cons
      have hx_ne_z' : x ≠ z' := by
        intro hEq
        subst hEq
        have hnd := List.nodup_cons.mp hpath.support_nodup
        exact hnd.1 (by simp)
      have hcol_zz' : ce s(z, z') ≠ swapColor α β c_prev := by
        rw [← hcol_xz, Sym2.eq_swap (a := x) (b := z)]
        exact hproper z z' x (hK_le hzz') (hK_le hxz.symm) hx_ne_z'.symm
      have hcnext : swapColor α β c_prev = α ∨ swapColor α β c_prev = β := by
        rcases hcprev with rfl | rfl
        · exact Or.inr swapColor_α
        · exact Or.inl (swapColor_β hαβ)
      have ⟨hpar', hlast'⟩ := ih hpath' (swapColor α β c_prev) hcnext hcol_zz'
      have hswap2 : swapColor α β (swapColor α β c_prev) = c_prev := by
        rcases hcprev with rfl | rfl
        · rw [swapColor_α, swapColor_β hαβ]
        · rw [swapColor_β hαβ, swapColor_α]
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← hpar']
        by_cases hx : x ∈ I <;> by_cases hz : z ∈ I <;> by_cases hy : y ∈ I <;> simp_all
      · intro _
        obtain ⟨a, ha, hca⟩ := hlast' (by simp)
        refine ⟨a, ha, ?_⟩
        rw [hca]
        by_cases hev : Even (SimpleGraph.Walk.cons hzz' w'').length
        · have hnot : ¬ Even (SimpleGraph.Walk.cons hxz (SimpleGraph.Walk.cons hzz' w'')).length := by
            rw [SimpleGraph.Walk.length_cons, Nat.even_add_one]; exact not_not.mpr hev
          rw [if_pos hev, if_neg hnot]
        · have hev2 : Even (SimpleGraph.Walk.cons hxz (SimpleGraph.Walk.cons hzz' w'')).length := by
            rw [SimpleGraph.Walk.length_cons, Nat.even_add_one]; exact hev
          rw [if_neg hev, if_pos hev2, hswap2]

/-- König's 3-edge-coloring theorem for bipartite graphs with `Δ(B) ≤ 3`. -/
lemma konig_three_edge_coloring (I : Finset V) :
    ∀ n : ℕ, ∀ (B : SimpleGraph V) [DecidableRel B.Adj],
      B.edgeFinset.card = n →
      (∀ u v, B.Adj u v → (u ∈ I ↔ v ∉ I)) →
      (∀ v, B.degree v ≤ 3) →
      ∃ ce : Sym2 V → Fin 3, IsProperEdge3 B ce := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B _ hcard hbip hdeg
    by_cases hne : B.edgeFinset.Nonempty
    · obtain ⟨e0, he0⟩ := hne
      rw [SimpleGraph.mem_edgeFinset] at he0
      -- Orient (u, v) so u ∈ I and v ∉ I
      obtain ⟨u, v, huv, huI, hvI⟩ : ∃ u v : V, B.Adj u v ∧ u ∈ I ∧ v ∉ I := by
        induction e0 using Sym2.ind with
        | _ a0 b0 =>
          have he0' : B.Adj a0 b0 := B.mem_edgeSet.mp he0
          have hab_bip := hbip a0 b0 he0'
          by_cases ha : a0 ∈ I
          · exact ⟨a0, b0, he0', ha, hab_bip.mp ha⟩
          · have hb : b0 ∈ I := by tauto
            exact ⟨b0, a0, he0'.symm, hb, ha⟩
      let B' : SimpleGraph V := B.deleteEdges {s(u, v)}
      have hB'_le : B' ≤ B := SimpleGraph.deleteEdges_le _
      have hlt : B'.edgeFinset.card < n := by
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono hB'_le he
        · intro hEq
          have hmem : s(u, v) ∈ B.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr huv
          rw [← hEq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj] at hmem
          exact hmem.2 (Set.mem_singleton _)
      obtain ⟨ce, hce⟩ := ih _ hlt B' rfl
        (fun x y hxy => hbip x y (hB'_le hxy))
        (fun x => le_trans (SimpleGraph.degree_le_of_le hB'_le) (hdeg x))
      -- Find missing color α at u and β at v in B'
      have hdeg_u' : B'.degree u ≤ 2 := by
        have hlt_u : B'.degree u < B.degree u := by
          rw [← B'.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => (B.mem_neighborFinset _ _).mpr (hB'_le ((B'.mem_neighborFinset _ _).mp hw)), ?_⟩
          intro hEq
          have hvmem : v ∈ B.neighborFinset u := (B.mem_neighborFinset _ _).mpr huv
          rw [← hEq, B'.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hvmem
          exact hvmem.2 (Set.mem_singleton _)
        have := hdeg u; omega
      have hdeg_v' : B'.degree v ≤ 2 := by
        have hlt_v : B'.degree v < B.degree v := by
          rw [← B'.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => (B.mem_neighborFinset _ _).mpr (hB'_le ((B'.mem_neighborFinset _ _).mp hw)), ?_⟩
          intro hEq
          have humem : u ∈ B.neighborFinset v := (B.mem_neighborFinset _ _).mpr huv.symm
          rw [← hEq, B'.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at humem
          exact humem.2 (by rw [Sym2.eq_swap]; exact Set.mem_singleton _)
        have := hdeg v; omega
      have exists_missing : ∀ x : V, B'.degree x ≤ 2 →
          ∃ c : Fin 3, ∀ w, B'.Adj x w → ce s(x, w) ≠ c := by
        intro x hx
        have hcard_im : ((B'.neighborFinset x).image (fun w => ce s(x, w))).card <
            (Finset.univ : Finset (Fin 3)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          calc ((B'.neighborFinset x).image _).card ≤ (B'.neighborFinset x).card := Finset.card_image_le
            _ = B'.degree x := B'.card_neighborFinset_eq_degree x
            _ < 3 := by omega
        obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_im
        refine ⟨c, fun w hw hEq => hc (Finset.mem_image.mpr ⟨w, (B'.mem_neighborFinset _ _).mpr hw, hEq⟩)⟩
      obtain ⟨α, hα⟩ := exists_missing u hdeg_u'
      obtain ⟨β, hβ⟩ := exists_missing v hdeg_v'
      by_cases hαβ : α = β
      · subst hαβ
        refine ⟨Function.update ce s(u, v) α, ?_⟩
        intro x y z hxy hxz hyz
        by_cases h1 : s(x, y) = s(u, v)
        · have h2 : s(x, z) ≠ s(u, v) := by
            intro hEq
            rw [Sym2.eq_iff] at h1 hEq
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hEq with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · exact hyz hB.symm
            · exact B.ne_of_adj hxy hA
            · exact B.ne_of_adj hxy hA
            · exact hyz hB.symm
          rw [h1, Function.update_self, Function.update_of_ne h2]
          have hxz' : B'.Adj x z := SimpleGraph.deleteEdges_adj.mpr ⟨hxz, Set.mem_singleton_iff.not.mpr h2⟩
          rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hα z hxz').symm
          · exact (hβ z hxz').symm
        · by_cases h2 : s(x, z) = s(u, v)
          · rw [Function.update_of_ne h1, h2, Function.update_self]
            have hxy' : B'.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr h1⟩
            rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hα y hxy'
            · exact hβ y hxy'
          · rw [Function.update_of_ne h1, Function.update_of_ne h2]
            exact hce x y z
              (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr h1⟩)
              (SimpleGraph.deleteEdges_adj.mpr ⟨hxz, Set.mem_singleton_iff.not.mpr h2⟩) hyz
      · -- Kempe component swap on the (α, β)-subgraph K of B'
        let K : SimpleGraph V := {
          Adj := fun x y => B'.Adj x y ∧ (ce s(x, y) = α ∨ ce s(x, y) = β)
          symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
          loopless := ⟨fun x h => B'.loopless.irrefl x h.1⟩
        }
        have hK_le : K ≤ B' := fun _ _ h => h.1
        -- u is NOT reachable from v in K
        have hu_not_reach : ¬ K.Reachable v u := by
          intro hreach
          obtain ⟨w⟩ := hreach
          let p := w.toPath
          have hp_path : p.1.IsPath := p.2
          have hfirst : ∀ (q : K.Walk v u), FirstEdgeNe ce β q := by
            intro q; cases q with
            | nil => trivial
            | cons h _ => exact hβ _ (hK_le h)
          have ⟨hpar, hlast⟩ := kempe_path_parity hαβ (fun x y hxy => hbip x y (hB'_le hxy))
            hce hK_le (fun _ _ h => h.2) p.1 hp_path β (Or.inr rfl) (hfirst p.1)
          have hnot_ev : ¬ Even p.1.length := by
            rw [← hpar]; tauto
          have hpos : 0 < p.1.length := by
            by_contra h0
            have : p.1.length = 0 := by omega
            rw [this] at hnot_ev
            exact hnot_ev ⟨0, rfl⟩
          obtain ⟨a, ha, hca⟩ := hlast hpos
          rw [if_neg hnot_ev, swapColor_β hαβ, Sym2.eq_swap] at hca
          exact hα a (hK_le ha.symm) hca
        -- Swap α ↔ β on all K-edges in the K-component of v, then set s(u, v) := α
        let ce1 : Sym2 V → Fin 3 := fun e =>
          if ∃ x y, e = s(x, y) ∧ K.Adj x y ∧ K.Reachable v x then swapColor α β (ce e) else ce e
        have hce1_K_reach : ∀ x y, K.Adj x y → K.Reachable v x →
            ce1 s(x, y) = swapColor α β (ce s(x, y)) := by
          intro x y hxy hrx
          dsimp [ce1]; rw [if_pos ⟨x, y, rfl, hxy, hrx⟩]
        have hce1_K_not_reach : ∀ x y, B'.Adj x y → ¬ K.Reachable v x → ce1 s(x, y) = ce s(x, y) := by
          intro x y hxy hnrx
          dsimp [ce1]; rw [if_neg]
          rintro ⟨a, b, hEq, hab, hra⟩
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnrx hra
          · exact hnrx (hra.trans (SimpleGraph.Adj.reachable hab))
        have hce1_not_K : ∀ x y, B'.Adj x y → ce s(x, y) ≠ α → ce s(x, y) ≠ β →
            ce1 s(x, y) = ce s(x, y) := by
          intro x y hxy h1 h2
          dsimp [ce1]; rw [if_neg]
          rintro ⟨a, b, hEq, hab, _⟩
          have : ce s(x, y) = ce s(a, b) := congrArg ce hEq
          rw [this] at h1 h2
          rcases hab.2 with h | h <;> contradiction
        -- ce1 is proper on B'
        have hce1_proper : IsProperEdge3 B' ce1 := by
          intro x y z hxy hxz hyz
          by_cases hrx : K.Reachable v x
          · by_cases hxyK : K.Adj x y <;> by_cases hxzK : K.Adj x z
            · rw [hce1_K_reach x y hxyK hrx, hce1_K_reach x z hxzK hrx]
              have hne := hce x y z hxy hxz hyz
              rcases hxyK.2 with h1 | h1 <;> rcases hxzK.2 with h2 | h2
              · exact (hne (h1.trans h2.symm)).elim
              · rw [h1, h2, swapColor_α, swapColor_β hαβ]; exact Ne.symm hαβ
              · rw [h1, h2, swapColor_β hαβ, swapColor_α]; exact hαβ
              · exact (hne (h1.trans h2.symm)).elim
            · have hnz1 : ce s(x, z) ≠ α := fun h => hxzK ⟨hxz, Or.inl h⟩
              have hnz2 : ce s(x, z) ≠ β := fun h => hxzK ⟨hxz, Or.inr h⟩
              rw [hce1_K_reach x y hxyK hrx, hce1_not_K x z hxz hnz1 hnz2]
              rcases hxyK.2 with h1 | h1
              · rw [h1, swapColor_α]; exact hnz2.symm
              · rw [h1, swapColor_β hαβ]; exact hnz1.symm
            · have hny1 : ce s(x, y) ≠ α := fun h => hxyK ⟨hxy, Or.inl h⟩
              have hny2 : ce s(x, y) ≠ β := fun h => hxyK ⟨hxy, Or.inr h⟩
              rw [hce1_not_K x y hxy hny1 hny2, hce1_K_reach x z hxzK hrx]
              rcases hxzK.2 with h2 | h2
              · rw [h2, swapColor_α]; exact hny2
              · rw [h2, swapColor_β hαβ]; exact hny1
            · have hny1 : ce s(x, y) ≠ α := fun h => hxyK ⟨hxy, Or.inl h⟩
              have hny2 : ce s(x, y) ≠ β := fun h => hxyK ⟨hxy, Or.inr h⟩
              have hnz1 : ce s(x, z) ≠ α := fun h => hxzK ⟨hxz, Or.inl h⟩
              have hnz2 : ce s(x, z) ≠ β := fun h => hxzK ⟨hxz, Or.inr h⟩
              rw [hce1_not_K x y hxy hny1 hny2, hce1_not_K x z hxz hnz1 hnz2]
              exact hce x y z hxy hxz hyz
          · rw [hce1_K_not_reach x y hxy hrx, hce1_K_not_reach x z hxz hrx]
            exact hce x y z hxy hxz hyz
        -- α is missing at both u and v under ce1
        have hα_u : ∀ w, B'.Adj u w → ce1 s(u, w) ≠ α := by
          intro w hw
          rw [hce1_K_not_reach u w hw hu_not_reach]
          exact hα w hw
        have hα_v : ∀ w, B'.Adj v w → ce1 s(v, w) ≠ α := by
          intro w hw
          by_cases hwK : K.Adj v w
          · rw [hce1_K_reach v w hwK SimpleGraph.Reachable.rfl]
            rcases hwK.2 with h1 | h1
            · rw [h1, swapColor_α]; exact Ne.symm hαβ
            · exact (hβ w hw h1).elim
          · have h1 : ce s(v, w) ≠ α := fun h => hwK ⟨hw, Or.inl h⟩
            have h2 : ce s(v, w) ≠ β := fun h => hwK ⟨hw, Or.inr h⟩
            rw [hce1_not_K v w hw h1 h2]
            exact h1
        -- Update s(u, v) to α
        refine ⟨Function.update ce1 s(u, v) α, ?_⟩
        intro x y z hxy hxz hyz
        by_cases h1 : s(x, y) = s(u, v)
        · have h2 : s(x, z) ≠ s(u, v) := by
            intro hEq
            rw [Sym2.eq_iff] at h1 hEq
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hEq with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · exact hyz hB.symm
            · exact B.ne_of_adj hxy hA
            · exact B.ne_of_adj hxy hA
            · exact hyz hB.symm
          rw [h1, Function.update_self, Function.update_of_ne h2]
          have hxz' : B'.Adj x z := SimpleGraph.deleteEdges_adj.mpr ⟨hxz, Set.mem_singleton_iff.not.mpr h2⟩
          rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hα_u z hxz').symm
          · exact (hα_v z hxz').symm
        · by_cases h2 : s(x, z) = s(u, v)
          · rw [Function.update_of_ne h1, h2, Function.update_self]
            have hxy' : B'.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr h1⟩
            rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hα_u y hxy'
            · exact hα_v y hxy'
          · rw [Function.update_of_ne h1, Function.update_of_ne h2]
            exact hce1_proper x y z
              (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr h1⟩)
              (SimpleGraph.deleteEdges_adj.mpr ⟨hxz, Set.mem_singleton_iff.not.mpr h2⟩) hyz
    · have noAdj : ∀ x y, ¬ B.Adj x y := fun x y h => hne ⟨s(x, y), (SimpleGraph.mem_edgeFinset).mpr h⟩
      exact ⟨fun _ => 0, fun x y _ h => (noAdj x y h).elim⟩

end Konig

section Subcubic

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Pick a color in `Fin 3` avoiding two elements `a, b : Fin 3`. -/
lemma exists_fin3_avoid2 (a b : Fin 3) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Pick a color in `Fin 3` avoiding a set of size ≤ 2. -/
lemma exists_fin3_avoid_set (s : Finset (Fin 3)) (hs : s.card ≤ 2) : ∃ c : Fin 3, c ∉ s := by
  have hlt : s.card < (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨c, hc⟩

/-- Pick a color in `Fin 4` avoiding a set of `Fin 3` of size ≤ 2 and one `Fin 4` value. -/
lemma exists_fin4_avoid_set_and_one (s : Finset (Fin 3)) (hs : s.card ≤ 2) (x : Fin 4) :
    ∃ c : Fin 4, (∀ a ∈ s, c.1 ≠ a.1) ∧ c ≠ x := by
  let S : Finset (Fin 4) := insert x (s.image Fin.castSucc)
  have hcard : S.card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc S.card ≤ (s.image Fin.castSucc).card + 1 := Finset.card_insert_le _ _
      _ ≤ s.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ < 4 := by omega
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨c, ?_, ?_⟩
  · intro a ha hEq
    apply hc
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, ha, ?_⟩)
    exact Fin.ext hEq.symm
  · intro hEq
    exact hc (hEq ▸ Finset.mem_insert_self _ _)

/-- Greedy reverse coloring of `Fin m` with values in `Fin 3`, given one forbidden color `b i`
at each index `i` (`0 < i < m - 1`) and a fixed color `c_last` at `m - 1`. -/
lemma exists_greedy_path_fin3 {m : ℕ} (hm : 1 ≤ m) (b : Fin m → Fin 3) (c_last : Fin 3) :
    ∃ f : Fin m → Fin 3,
      f ⟨m - 1, by omega⟩ = c_last ∧
      (∀ i : Fin m, (hi : i.1 + 1 < m) → f i ≠ b i ∧ f i ≠ f ⟨i.1 + 1, hi⟩) := by
  -- Build by backwards recursion on distance `d = m - 1 - i`
  have build : ∀ k : ℕ, k ≤ m - 1 →
      ∃ g : Fin (k + 1) → Fin 3,
        g ⟨0, by omega⟩ = c_last ∧
        ∀ j : Fin k, g ⟨j.1 + 1, by omega⟩ ≠ b ⟨m - 1 - (j.1 + 1), by omega⟩ ∧
          g ⟨j.1 + 1, by omega⟩ ≠ g ⟨j.1, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ => c_last, rfl, fun j => j.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨g, hg0, hg⟩ := ih (by omega)
      obtain ⟨c, hc1, hc2⟩ := exists_fin3_avoid2 (b ⟨m - 1 - (k + 1), by omega⟩) (g ⟨k, by omega⟩)
      let g' : Fin (k + 2) → Fin 3 := fun t =>
        if ht : t.1 < k + 1 then g ⟨t.1, ht⟩ else c
      refine ⟨g', ?_, ?_⟩
      · dsimp only [g']; rw [dif_pos (show 0 < k + 1 by omega)]; exact hg0
      · intro j
        have hjlt := j.2
        by_cases hj : j.1 < k
        · dsimp only [g']
          rw [dif_pos (show j.1 + 1 < k + 1 by omega), dif_pos (show j.1 < k + 1 by omega)]
          exact hg ⟨j.1, hj⟩
        · have hjk : j.1 = k := by omega
          dsimp only [g']
          rw [dif_neg (show ¬ j.1 + 1 < k + 1 by omega), dif_pos (show j.1 < k + 1 by omega)]
          have h1 : (⟨m - 1 - (j.1 + 1), by omega⟩ : Fin m) = ⟨m - 1 - (k + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2 : (⟨j.1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hjk
          rw [h1, h2]
          exact ⟨hc1, hc2⟩
  obtain ⟨g, hg0, hg⟩ := build (m - 1) le_rfl
  refine ⟨fun i => g ⟨m - 1 - i.1, by omega⟩, ?_, ?_⟩
  · dsimp only
    have h0 : (⟨m - 1 - (m - 1), by omega⟩ : Fin (m - 1 + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h0]; exact hg0
  · intro i hi
    have hstep := hg ⟨m - 1 - (i.1 + 1), by omega⟩
    dsimp only at hstep ⊢
    have h1 : (⟨m - 1 - (i.1 + 1) + 1, by omega⟩ : Fin (m - 1 + 1)) = ⟨m - 1 - i.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨m - 1 - (m - 1 - (i.1 + 1) + 1), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
    rw [h1, h2] at hstep
    exact hstep

/-- 2-list-coloring of an even cycle `C_m` with lists `Fin 3 \ {b i}`. -/
lemma even_cycle_list_color {m : ℕ} (hm : 4 ≤ m) (hev : Even m) (b : Fin m → Fin 3) :
    ∃ f : Fin m → Fin 3,
      (∀ i : Fin m, f i ≠ b i) ∧
      (∀ i : Fin m, f i ≠ f ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
  by_cases hall : ∀ i : Fin m, b i = b ⟨0, by omega⟩
  · -- All forbidden colors identical: pick two distinct allowed colors and alternate
    obtain ⟨x, hx⟩ := exists_fin3_avoid2 (b ⟨0, by omega⟩) (b ⟨0, by omega⟩)
    obtain ⟨y, hy1, hy2⟩ := exists_fin3_avoid2 (b ⟨0, by omega⟩) x
    refine ⟨fun i => if i.1 % 2 = 0 then x else y, ?_, ?_⟩
    · intro i
      dsimp only
      rw [hall i]
      split_ifs
      · exact hx.1
      · exact hy1
    · intro i
      dsimp only
      obtain ⟨t, rfl⟩ := hev
      have hi := i.2
      by_cases hlt : i.1 + 1 < t + t
      · simp only [Nat.mod_eq_of_lt hlt]
        split_ifs with h1 h2
        · omega
        · exact hy2.symm
        · exact hy2
        · omega
      · have hi' : i.1 = t + t - 1 := by omega
        have hmod : (i.1 + 1) % (t + t) = 0 := by
          rw [hi', Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [hmod, if_neg (show ¬ i.1 % 2 = 0 by omega)]
        exact hy2
  · -- Some adjacent pair has b r ≠ b ((r+1) % m)
    have hex_adj : ∃ r : Fin m, b r ≠ b ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
      by_contra hno
      push Not at hno
      apply hall
      intro i
      have hconst : ∀ k : ℕ, (hk : k < m) → b ⟨k, hk⟩ = b ⟨0, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hstep := hno ⟨k, by omega⟩
          have hmod : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hk
          have : (⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨k + 1, hk⟩ := Fin.ext hmod
          rw [this] at hstep
          rw [← hstep, ih (by omega)]
      exact hconst i.1 i.2
    obtain ⟨r, hr⟩ := hex_adj
    -- Re-index cyclically so index 0 is (r + 1) % m and index m - 1 is r
    let rot : Fin m → Fin m := fun j => ⟨(r.1 + 1 + j.1) % m, Nat.mod_lt _ (by omega)⟩
    let b' : Fin m → Fin 3 := fun j => b (rot j)
    have hb'_ne : b' ⟨0, by omega⟩ ≠ b' ⟨m - 1, by omega⟩ := by
      dsimp [b', rot]
      have h0 : (⟨(r.1 + 1 + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp)
      have hm1 : (⟨(r.1 + 1 + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = r := by
        apply Fin.ext
        dsimp only
        have hadd : r.1 + 1 + (m - 1) = r.1 + m := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
      rw [h0, hm1]
      exact hr.symm
    -- Color forward: g 0 := b' (m - 1), then greedily for j = 1 .. m - 1
    have fwd : ∀ k : ℕ, (hk : k < m) →
        ∃ g : Fin (k + 1) → Fin 3,
          g ⟨0, by omega⟩ = b' ⟨m - 1, by omega⟩ ∧
          (∀ j : Fin (k + 1), g j ≠ b' ⟨j.1, by omega⟩) ∧
          (∀ j : Fin k, g ⟨j.1, by omega⟩ ≠ g ⟨j.1 + 1, by omega⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨fun _ => b' ⟨m - 1, by omega⟩, rfl, ?_, fun j => j.elim0⟩
        intro j
        have hj : j.1 = 0 := by omega
        have hj' : (⟨j.1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hj
        rw [hj']
        exact hb'_ne.symm
      | succ k ih =>
        intro hk
        obtain ⟨g, hg0, hgb, hgadj⟩ := ih (by omega)
        obtain ⟨c, hc1, hc2⟩ := exists_fin3_avoid2 (b' ⟨k + 1, hk⟩) (g ⟨k, by omega⟩)
        let g' : Fin (k + 2) → Fin 3 := fun t =>
          if ht : t.1 < k + 1 then g ⟨t.1, ht⟩ else c
        refine ⟨g', ?_, ?_, ?_⟩
        · dsimp only [g']; rw [dif_pos (show 0 < k + 1 by omega)]; exact hg0
        · intro j
          have hjlt := j.2
          by_cases hj : j.1 < k + 1
          · dsimp only [g']; rw [dif_pos hj]; exact hgb ⟨j.1, hj⟩
          · have hjk : j.1 = k + 1 := by omega
            dsimp only [g']; rw [dif_neg hj]
            have : (⟨j.1, by omega⟩ : Fin m) = ⟨k + 1, hk⟩ := Fin.ext hjk
            rw [this]; exact hc1
        · intro j
          have hjlt := j.2
          by_cases hj : j.1 < k
          · dsimp only [g']; rw [dif_pos (show j.1 < k + 1 by omega), dif_pos (show j.1 + 1 < k + 1 by omega)]
            exact hgadj ⟨j.1, hj⟩
          · have hjk : j.1 = k := by omega
            dsimp only [g']; rw [dif_pos (show j.1 < k + 1 by omega), dif_neg (show ¬ j.1 + 1 < k + 1 by omega)]
            have : (⟨j.1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hjk
            rw [this]; exact hc2.symm
    obtain ⟨g, hg0, hgb, hgadj⟩ := fwd (m - 1) (by omega)
    let invRot : Fin m → Fin m := fun i => ⟨(i.1 + m - (r.1 + 1) % m) % m, Nat.mod_lt _ (by omega)⟩
    have hrot_inv : ∀ i : Fin m, rot (invRot i) = i := by
      intro i
      apply Fin.ext
      dsimp [rot, invRot]
      have hi := i.2; have hrlt := r.2
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      by_cases hrm : r.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hrm]
        have : r.1 + 1 + (i.1 + m - (r.1 + 1)) = i.1 + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have hr' : r.1 = m - 1 := by omega
        have hrm0 : (r.1 + 1) % m = 0 := by rw [hr', Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [hrm0, Nat.sub_zero, hr']
        have : m - 1 + 1 + (i.1 + m) = i.1 + 2 * m := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    have hinv_next : ∀ i : Fin m,
        invRot ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ =
          ⟨((invRot i).1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
      intro i
      apply Fin.ext
      dsimp [invRot]
      have hi := i.2; have hrlt := r.2
      have hmod1 : ((i.1 + m - (r.1 + 1) % m) % m + 1) % m =
          (i.1 + m - (r.1 + 1) % m + 1) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod1]
      have hrp : (r.1 + 1) % m < m := Nat.mod_lt _ (by omega)
      by_cases hlt : i.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlt]
        have : i.1 + 1 + m - (r.1 + 1) % m = i.1 + m - (r.1 + 1) % m + 1 := by omega
        rw [this]
      · have hi' : i.1 = m - 1 := by omega
        have h0 : (i.1 + 1) % m = 0 := by rw [hi', Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [h0, zero_add, hi']
        have : m - 1 + m - (r.1 + 1) % m + 1 = (m - (r.1 + 1) % m) + m := by omega
        rw [this, Nat.add_mod_right]
    refine ⟨fun i => g ⟨(invRot i).1, by omega⟩, ?_, ?_⟩
    · intro i
      dsimp only
      have h := hgb ⟨(invRot i).1, by omega⟩
      dsimp only [b'] at h
      have hfin : (⟨(invRot i).1, (invRot i).2⟩ : Fin m) = invRot i := rfl
      rw [hfin, hrot_inv i] at h
      exact h
    · intro i
      dsimp only
      have hmod_lt : ((invRot i).1 + 1) % m < m - 1 + 1 := by
        have := Nat.mod_lt ((invRot i).1 + 1) (show 0 < m by omega); omega
      have hInvEq : (⟨(invRot ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).1, by omega⟩ : Fin (m - 1 + 1)) =
          ⟨((invRot i).1 + 1) % m, hmod_lt⟩ := Fin.ext (congrArg (@Fin.val m) (hinv_next i))
      rw [hInvEq]
      set j := invRot i
      have hj := j.2
      by_cases hlt : j.1 + 1 < m
      · have hmod : (j.1 + 1) % m = j.1 + 1 := Nat.mod_eq_of_lt hlt
        have hEq2 : (⟨(j.1 + 1) % m, by omega⟩ : Fin (m - 1 + 1)) = ⟨j.1 + 1, by omega⟩ := Fin.ext hmod
        rw [hEq2]
        exact hgadj ⟨j.1, by omega⟩
      · have hj' : j.1 = m - 1 := by omega
        have hmod : (j.1 + 1) % m = 0 := by rw [hj', Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hEq2 : (⟨(j.1 + 1) % m, by omega⟩ : Fin (m - 1 + 1)) = ⟨0, by omega⟩ := Fin.ext hmod
        rw [hEq2, hg0]
        have hlast := hgb ⟨m - 1, by omega⟩
        have hfin : (⟨j.1, by omega⟩ : Fin (m - 1 + 1)) = ⟨m - 1, by omega⟩ := Fin.ext hj'
        rw [hfin]
        exact hlast

/-- Coloring a `Δ(H) ≤ 2` graph with vertex colors in `Fin 4` and edge colors in `Fin 5`,
avoiding forbidden `B`-edge colors `forb v ⊆ Fin 3` (`|forb v| ≤ 3 - deg_H(v)` for `deg_H ≥ 1`). -/
lemma color_H_avoiding_forb (forb : V → Finset (Fin 3)) :
    ∀ n : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = n →
      (∀ v, H.degree v ≤ 2) →
      (∀ v, H.degree v = 1 → (forb v).card ≤ 2) →
      (∀ v, H.degree v = 2 → (forb v).card ≤ 1) →
      ∃ (cv : V → Fin 4) (ce : Sym2 V → Fin 5),
        (∀ v, ∀ c ∈ forb v, (cv v).1 ≠ c.1) ∧
        (∀ u v, H.Adj u v → cv u ≠ cv v) ∧
        (∀ u v, H.Adj u v → (cv u).1 ≠ (ce s(u, v)).1) ∧
        (∀ u v, H.Adj u v → ∀ c ∈ forb u, (ce s(u, v)).1 ≠ c.1) ∧
        (∀ v u w, H.Adj v u → H.Adj v w → u ≠ w → ce s(v, u) ≠ ce s(v, w)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H _ hcard hdeg hforb1 hforb2
    by_cases hne : H.edgeFinset.Nonempty
    · obtain ⟨m, p, hp_inj, hclosed, hpc⟩ := exists_component_path_or_cycle H hdeg hne
      let S : Set V := Set.range p
      have hclosedS : ∀ u ∈ S, ∀ w, H.Adj u w → w ∈ S := by
        rintro u ⟨i, rfl⟩ w hw; exact hclosed i w hw
      let H' := deleteComponent H S
      have hlt : H'.edgeFinset.card < n := by
        rw [← hcard]
        rcases hpc with ⟨hm2, hadj, _⟩ | ⟨hm3, hadj, _⟩
        · exact deleteComponent_edgeCard_lt H S (hadj ⟨0, by omega⟩ (show 0 + 1 < m by omega)) ⟨⟨0, by omega⟩, rfl⟩
        · exact deleteComponent_edgeCard_lt H S (hadj ⟨0, by omega⟩) ⟨⟨0, by omega⟩, rfl⟩
      have hforb1' : ∀ v, H'.degree v = 1 → (forb v).card ≤ 2 := by
        intro v hv
        by_cases hvS : v ∈ S
        · rw [deleteComponent_degree_eq_zero_of_mem H S hvS] at hv; omega
        · rw [deleteComponent_degree_eq_of_notMem H hclosedS hvS] at hv; exact hforb1 v hv
      have hforb2' : ∀ v, H'.degree v = 2 → (forb v).card ≤ 1 := by
        intro v hv
        by_cases hvS : v ∈ S
        · rw [deleteComponent_degree_eq_zero_of_mem H S hvS] at hv; omega
        · rw [deleteComponent_degree_eq_of_notMem H hclosedS hvS] at hv; exact hforb2 v hv
      obtain ⟨cv', ce', hfv', hvv', hve', hfe', hee'⟩ :=
        ih _ hlt H' rfl (fun v => le_trans (deleteComponent_degree_le H S v) (hdeg v)) hforb1' hforb2'
      -- Helper to extract a unique forbidden color in Fin 3 when card ≤ 1
      have pick_forb : ∀ v, (forb v).card ≤ 1 → ∃ b : Fin 3, ∀ c ∈ forb v, c = b := by
        intro v hv
        by_cases hne_f : (forb v).Nonempty
        · obtain ⟨b, hb⟩ := hne_f
          refine ⟨b, fun c hc => ?_⟩
          by_contra hne'
          have h2 : 2 ≤ (forb v).card := by
            calc 2 = ({c, b} : Finset (Fin 3)).card := (Finset.card_pair hne').symm
              _ ≤ (forb v).card := Finset.card_le_card (by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne_f
          exact ⟨0, fun c hc => by simp [hne_f] at hc⟩
      rcases hpc with ⟨hm2, hadj, honly⟩ | ⟨hm3, hadj, honly⟩
      · -- PATH component: p : Fin m → V, m ≥ 2
        -- Compute degrees along path
        have hdeg_end0 : H.degree (p ⟨0, by omega⟩) = 1 := by
          have hsub : H.neighborFinset (p ⟨0, by omega⟩) = {p ⟨1, by omega⟩} := by
            ext w
            rw [H.mem_neighborFinset, mem_singleton]
            constructor
            · intro hw
              obtain ⟨j, rfl⟩ := hclosed ⟨0, by omega⟩ w hw
              rcases honly ⟨0, by omega⟩ j hw with h | h
              · dsimp at h; exact congrArg p (Fin.ext (by dsimp; omega))
              · dsimp at h; omega
            · rintro rfl; exact hadj ⟨0, by omega⟩ (show 0 + 1 < m by omega)
          rw [← H.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
        have hdeg_end1 : H.degree (p ⟨m - 1, by omega⟩) = 1 := by
          have hsub : H.neighborFinset (p ⟨m - 1, by omega⟩) = {p ⟨m - 2, by omega⟩} := by
            ext w
            rw [H.mem_neighborFinset, mem_singleton]
            constructor
            · intro hw
              obtain ⟨j, rfl⟩ := hclosed ⟨m - 1, by omega⟩ w hw
              have hj := j.2
              rcases honly ⟨m - 1, by omega⟩ j hw with h | h
              · dsimp at h; omega
              · dsimp at h; exact congrArg p (Fin.ext (by dsimp; omega))
            · rintro rfl
              have h := hadj ⟨m - 2, by omega⟩ (show m - 2 + 1 < m by omega)
              have : (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [this] at h; exact h.symm
          rw [← H.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
        have hdeg_int : ∀ i : Fin m, 0 < i.1 → i.1 + 1 < m → H.degree (p i) = 2 := by
          intro i hi0 him
          have hi := i.2
          have ha : H.Adj (p i) (p ⟨i.1 - 1, by omega⟩) := by
            have h := hadj ⟨i.1 - 1, by omega⟩ (show i.1 - 1 + 1 < m by omega)
            have : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            rw [this] at h; exact h.symm
          have hb : H.Adj (p i) (p ⟨i.1 + 1, him⟩) := hadj i him
          have hab : p ⟨i.1 - 1, by omega⟩ ≠ p ⟨i.1 + 1, him⟩ := fun h => by
            have := congrArg Fin.val (hp_inj h); dsimp at this; omega
          rw [← H.card_neighborFinset_eq_degree, neighborFinset_eq_pair_of_deg_le_two hdeg ha hb hab,
            Finset.card_pair hab]
        -- Pick last vertex color c_last ∈ Fin 3 avoiding forb (p (m-1))
        obtain ⟨c_last, hc_last⟩ := exists_fin3_avoid_set (forb (p ⟨m - 1, by omega⟩))
          (hforb1 _ hdeg_end1)
        -- For each i : Fin m, pick b i ∈ Fin 3 (covering forb (p i) when internal)
        let b : Fin m → Fin 3 := fun i =>
          if hi : 0 < i.1 ∧ i.1 + 1 < m then
            Classical.choose (pick_forb (p i) (hforb2 _ (hdeg_int i hi.1 hi.2)))
          else 0
        have hb_spec : ∀ i : Fin m, 0 < i.1 → i.1 + 1 < m → ∀ c ∈ forb (p i), c = b i := by
          intro i hi0 him
          dsimp [b]; rw [dif_pos ⟨hi0, him⟩]
          exact Classical.choose_spec (pick_forb (p i) (hforb2 _ (hdeg_int i hi0 him)))
        -- Greedily color p 1 .. p (m-1) in Fin 3 using exists_greedy_path_fin3
        obtain ⟨f, hf_last, hf_step⟩ := exists_greedy_path_fin3 (by omega : 1 ≤ m) b c_last
        -- Pick p 0 color in Fin 4 avoiding forb (p 0) and (f 1).castSucc
        obtain ⟨c0, hc0_forb, hc0_ne1⟩ := exists_fin4_avoid_set_and_one (forb (p ⟨0, by omega⟩))
          (hforb1 _ hdeg_end0) (f ⟨1, by omega⟩).castSucc
        -- Define path vertex color vCol : Fin m → Fin 4 and edge color eCol : Fin m → Fin 5
        let vCol : Fin m → Fin 4 := fun i => if i.1 = 0 then c0 else (f i).castSucc
        let eCol : Fin m → Fin 5 := fun i =>
          if i.1 % 2 = 0 then ⟨4, by omega⟩ else ⟨3, by omega⟩
        let cv : V → Fin 4 := fun v =>
          if h : v ∈ S then vCol (Classical.choose h) else cv' v
        let ce : Sym2 V → Fin 5 := fun e =>
          if h : ∃ i : Fin m, ∃ hi : i.1 + 1 < m, e = s(p i, p ⟨i.1 + 1, hi⟩) then
            eCol (Classical.choose h)
          else ce' e
        have hcv_p : ∀ i : Fin m, cv (p i) = vCol i := by
          intro i
          have hmem : p i ∈ S := ⟨i, rfl⟩
          dsimp [cv]; rw [dif_pos hmem, hp_inj (Classical.choose_spec hmem)]
        have hce_p : ∀ (i : Fin m) (hi : i.1 + 1 < m), ce s(p i, p ⟨i.1 + 1, hi⟩) = eCol i := by
          intro i hi
          have hex : ∃ k : Fin m, ∃ hk : k.1 + 1 < m,
              s(p i, p ⟨i.1 + 1, hi⟩) = s(p k, p ⟨k.1 + 1, hk⟩) := ⟨i, hi, rfl⟩
          dsimp [ce]; rw [dif_pos hex]
          obtain ⟨hk, hEq⟩ := Classical.choose_spec hex
          set k := Classical.choose hex
          rw [Sym2.eq_iff] at hEq
          have hki : k = i := by
            rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact (hp_inj h1).symm
            · have ha := congrArg Fin.val (hp_inj h1)
              have hb := congrArg Fin.val (hp_inj h2)
              dsimp at ha hb; omega
          rw [hki]
        refine ⟨cv, ce, ?_, ?_, ?_, ?_, ?_⟩
        · -- Vertex avoids forb
          intro v c hc
          by_cases hv : v ∈ S
          · obtain ⟨i, rfl⟩ := hv
            rw [hcv_p i]
            dsimp [vCol]
            by_cases hi0 : i.1 = 0
            · rw [if_pos hi0]
              have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
              rw [hi'] at hc
              exact hc0_forb c hc
            · rw [if_neg hi0]
              by_cases him : i.1 + 1 < m
              · have h1 := (hf_step i him).1
                have hcb := hb_spec i (by omega) him c hc
                rw [hcb]
                exact fun hEq => h1 (Fin.ext hEq)
              · have hi := i.2
                have hi' : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hi'] at hc ⊢
                rw [hf_last]
                exact fun hEq => hc_last (Fin.ext (by simpa using hEq) ▸ hc)
          · dsimp [cv]; rw [dif_neg hv]; exact hfv' v c hc
        · -- Adjacent vertices have distinct colors
          intro u v huv
          by_cases hu : u ∈ S
          · obtain ⟨i, rfl⟩ := hu
            obtain ⟨j, rfl⟩ := hclosed i v huv
            rw [hcv_p i, hcv_p j]
            have hstep_ne : ∀ (a : Fin m) (ha : a.1 + 1 < m), vCol a ≠ vCol ⟨a.1 + 1, ha⟩ := by
              intro a ha
              dsimp only [vCol]
              by_cases ha0 : a.1 = 0
              · rw [if_pos ha0, if_neg (show a.1 + 1 ≠ 0 by omega)]
                have h1 : (⟨a.1 + 1, ha⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [h1]; exact hc0_ne1
              · rw [if_neg ha0, if_neg (show a.1 + 1 ≠ 0 by omega)]
                intro hEq
                exact (hf_step a ha).2 (Fin.castSucc_inj.mp hEq)
            rcases honly i j huv with h | h
            · have hj' : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h.symm
              rw [hj']; exact hstep_ne i (by omega)
            · have hi' : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h.symm
              rw [hi']; exact (hstep_ne j (by omega)).symm
          · have hv : v ∉ S := fun hvS => hu (hclosedS v hvS u huv.symm)
            dsimp [cv]; rw [dif_neg hu, dif_neg hv]; exact hvv' u v ⟨huv, hu, hv⟩
        · -- Vertex and incident edge have distinct colors
          intro u v huv
          by_cases hu : u ∈ S
          · obtain ⟨i, rfl⟩ := hu
            obtain ⟨j, rfl⟩ := hclosed i v huv
            rw [hcv_p i]
            rcases honly i j huv with h | h
            · have hj' : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h.symm
              rw [hj', hce_p i (by omega)]
              dsimp only [vCol, eCol]
              by_cases hi0 : i.1 = 0
              · rw [if_pos hi0, if_pos (show i.1 % 2 = 0 by omega)]; have := c0.2; dsimp; omega
              · rw [if_neg hi0]; split_ifs <;> (have := (f i).2; dsimp; omega)
            · have hi' : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h.symm
              rw [Sym2.eq_swap, hi', hce_p j (by omega)]
              dsimp only [vCol, eCol]
              rw [if_neg (show j.1 + 1 ≠ 0 by omega)]
              split_ifs <;> (have := (f ⟨j.1 + 1, by omega⟩).2; dsimp; omega)
          · have hv : v ∉ S := fun hvS => hu (hclosedS v hvS u huv.symm)
            have hne1 : ¬ ∃ i : Fin m, ∃ hi : i.1 + 1 < m, s(u, v) = s(p i, p ⟨i.1 + 1, hi⟩) := by
              rintro ⟨i, hi, hEq⟩
              have humem : u ∈ s(p i, p ⟨i.1 + 1, hi⟩) := hEq ▸ Sym2.mem_mk_left u v
              rw [Sym2.mem_iff] at humem; rcases humem with rfl | rfl <;> exact hu ⟨_, rfl⟩
            dsimp [cv, ce]; rw [dif_neg hu, dif_neg hne1]; exact hve' u v ⟨huv, hu, hv⟩
        · -- Edge avoids forb u
          intro u v huv c hc
          by_cases hu : u ∈ S
          · obtain ⟨i, rfl⟩ := hu
            obtain ⟨j, rfl⟩ := hclosed i v huv
            rcases honly i j huv with h | h
            · have hj' : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h.symm
              rw [hj', hce_p i (by omega)]; dsimp [eCol]; split_ifs <;> (have := c.2; omega)
            · have hi' : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h.symm
              rw [Sym2.eq_swap, hi', hce_p j (by omega)]; dsimp [eCol]; split_ifs <;> (have := c.2; omega)
          · have hv : v ∉ S := fun hvS => hu (hclosedS v hvS u huv.symm)
            have hne1 : ¬ ∃ i : Fin m, ∃ hi : i.1 + 1 < m, s(u, v) = s(p i, p ⟨i.1 + 1, hi⟩) := by
              rintro ⟨i, hi, hEq⟩
              have humem : u ∈ s(p i, p ⟨i.1 + 1, hi⟩) := hEq ▸ Sym2.mem_mk_left u v
              rw [Sym2.mem_iff] at humem; rcases humem with rfl | rfl <;> exact hu ⟨_, rfl⟩
            dsimp [ce]; rw [dif_neg hne1]; exact hfe' u v ⟨huv, hu, hv⟩ c hc
        · -- Adjacent edges have distinct colors
          intro v u w hvu hvw huw
          by_cases hv : v ∈ S
          · obtain ⟨i, rfl⟩ := hv
            obtain ⟨j, rfl⟩ := hclosed i u hvu
            obtain ⟨k, rfl⟩ := hclosed i w hvw
            have hjk : j.1 ≠ k.1 := fun h => huw (congrArg p (Fin.ext h))
            rcases honly i j hvu with h1 | h1 <;> rcases honly i k hvw with h2 | h2
            · omega
            · have hj' : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1.symm
              have hi' : i = ⟨k.1 + 1, by omega⟩ := Fin.ext h2.symm
              rw [hj', hce_p i (by omega), Sym2.eq_swap, hi', hce_p k (by omega)]
              dsimp [eCol]; split_ifs with ha hb <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
            · have hi' : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h1.symm
              have hk' : k = ⟨i.1 + 1, by omega⟩ := Fin.ext h2.symm
              rw [Sym2.eq_swap, hi', hce_p j (by omega), ← hi', hk', hce_p i (by omega)]
              dsimp [eCol]; split_ifs with ha hb <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
            · omega
          · have hu : u ∉ S := fun huS => hv (hclosedS u huS v hvu.symm)
            have hw : w ∉ S := fun hwS => hv (hclosedS w hwS v hvw.symm)
            have hne1 : ¬ ∃ i : Fin m, ∃ hi : i.1 + 1 < m, s(v, u) = s(p i, p ⟨i.1 + 1, hi⟩) := by
              rintro ⟨i, hi, hEq⟩
              have hvmem : v ∈ s(p i, p ⟨i.1 + 1, hi⟩) := hEq ▸ Sym2.mem_mk_left v u
              rw [Sym2.mem_iff] at hvmem; rcases hvmem with rfl | rfl <;> exact hv ⟨_, rfl⟩
            have hne2 : ¬ ∃ i : Fin m, ∃ hi : i.1 + 1 < m, s(v, w) = s(p i, p ⟨i.1 + 1, hi⟩) := by
              rintro ⟨i, hi, hEq⟩
              have hvmem : v ∈ s(p i, p ⟨i.1 + 1, hi⟩) := hEq ▸ Sym2.mem_mk_left v w
              rw [Sym2.mem_iff] at hvmem; rcases hvmem with rfl | rfl <;> exact hv ⟨_, rfl⟩
            dsimp [ce]; rw [dif_neg hne1, dif_neg hne2]
            exact hee' v u w ⟨hvu, hv, hu⟩ ⟨hvw, hv, hw⟩ huw
      · -- CYCLE component: p : Fin m → V, m ≥ 3
        let next : Fin m → Fin m := fun i => ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
        have hdeg_cyc : ∀ i : Fin m, H.degree (p i) = 2 := by
          intro i
          let a := p (next i)
          let prev : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          have h1 : H.Adj (p i) a := hadj i
          have h2 : H.Adj (p i) (p prev) := by
            have h := hadj prev
            have hnp : next prev = i := by
              apply Fin.ext; dsimp [next, prev]
              have hi := i.2
              by_cases hi0 : i.1 = 0
              · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
              · have : (i.1 + m - 1) % m = i.1 - 1 := by
                  have : i.1 + m - 1 = (i.1 - 1) + m := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [this, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
            have h' : H.Adj (p prev) (p i) := by rw [← hnp]; exact h
            exact h'.symm
          have hne_ab : a ≠ p prev := by
            intro hEq
            have hfin : (next i).1 = prev.1 := congrArg Fin.val (hp_inj hEq)
            dsimp only [next, prev] at hfin
            have hi := i.2
            by_cases h1lt : i.1 + 1 < m
            · rw [Nat.mod_eq_of_lt h1lt] at hfin
              by_cases hi0 : i.1 = 0
              · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hfin; omega
              · have : (i.1 + m - 1) % m = i.1 - 1 := by
                  have : i.1 + m - 1 = (i.1 - 1) + m := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [this] at hfin; omega
            · have hi' : i.1 = m - 1 := by omega
              rw [hi'] at hfin
              have hL1 : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel (by omega)]; simp
              have hR1 : (m - 1 + m - 1) % m = m - 2 := by
                have : m - 1 + m - 1 = (m - 2) + m := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hL1, hR1] at hfin; omega
          rw [← H.card_neighborFinset_eq_degree,
            neighborFinset_eq_pair_of_deg_le_two hdeg h1 h2 hne_ab, Finset.card_pair hne_ab]
        -- Extract unique forbidden color b i ∈ Fin 3 at each p i
        let b : Fin m → Fin 3 := fun i =>
          Classical.choose (pick_forb (p i) (hforb2 _ (hdeg_cyc i)))
        have hb_spec : ∀ i : Fin m, ∀ c ∈ forb (p i), c = b i := fun i =>
          Classical.choose_spec (pick_forb (p i) (hforb2 _ (hdeg_cyc i)))
        -- Construct vCol : Fin m → Fin 4 and eCol : Fin m → Fin 5 with all cycle constraints
        have hex_cyc : ∃ (vCol : Fin m → Fin 4) (eCol : Fin m → Fin 5),
            (∀ i, (vCol i).1 ≠ (b i).1) ∧
            (∀ i, vCol i ≠ vCol (next i)) ∧
            (∀ i, (vCol i).1 ≠ (eCol i).1 ∧ (vCol (next i)).1 ≠ (eCol i).1) ∧
            (∀ i, (eCol i).1 ≠ (b i).1 ∧ (eCol i).1 ≠ (b (next i)).1) ∧
            (∀ i, eCol i ≠ eCol (next i)) := by
          by_cases hev : Even m
          · have hm4 : 4 ≤ m := by obtain ⟨t, rfl⟩ := hev; omega
            obtain ⟨f, hfb, hfadj⟩ := even_cycle_list_color hm4 hev b
            refine ⟨fun i => (f i).castSucc, fun i => if i.1 % 2 = 0 then ⟨4, by omega⟩ else ⟨3, by omega⟩,
              ?_, ?_, ?_, ?_, ?_⟩
            · intro i hEq; exact hfb i (Fin.ext (by simpa using hEq))
            · intro i hEq; exact hfadj i (Fin.ext (by simpa using congrArg Fin.val hEq))
            · intro i; dsimp only; split_ifs <;> (have := (f i).2; have := (f (next i)).2; dsimp; omega)
            · intro i; dsimp only; split_ifs <;> (have := (b i).2; have := (b (next i)).2; dsimp; omega)
            · intro i
              obtain ⟨t, rfl⟩ := hev
              have hi := i.2
              dsimp only [next]
              by_cases hlt : i.1 + 1 < t + t
              · simp only [Nat.mod_eq_of_lt hlt]
                split_ifs <;> (try omega) <;> (intro h; cases h)
              · have hi' : i.1 = t + t - 1 := by omega
                have hmod : (i.1 + 1) % (t + t) = 0 := by
                  rw [hi', Nat.sub_add_cancel (by omega), Nat.mod_self]
                simp only [hmod, if_neg (show ¬ i.1 % 2 = 0 by omega)]
                intro h; cases h
          · -- Odd cycle (m ≥ 3)
            have hodd : m % 2 = 1 := by rw [Nat.even_iff] at hev; omega
            obtain ⟨c_star, hc_s0, hc_sm⟩ := exists_fin3_avoid2 (b ⟨0, by omega⟩) (b ⟨m - 1, by omega⟩)
            obtain ⟨c_last, hcl_b, hcl_s⟩ := exists_fin3_avoid2 (b ⟨m - 1, by omega⟩) c_star
            obtain ⟨f, hf_last, hf_step⟩ := exists_greedy_path_fin3 (by omega : 1 ≤ m) b c_last
            let vCol : Fin m → Fin 4 := fun i =>
              if i.1 = 0 then ⟨3, by omega⟩ else (f i).castSucc
            let eCol : Fin m → Fin 5 := fun i =>
              if i.1 = m - 1 then ⟨c_star.1, by omega⟩
              else if i.1 % 2 = 0 then ⟨4, by omega⟩
              else ⟨3, by omega⟩
            have hv_val : ∀ i : Fin m, (vCol i).1 = if i.1 = 0 then 3 else (f i).1 := by
              intro i; dsimp [vCol]; split_ifs <;> rfl
            have he_val : ∀ i : Fin m, (eCol i).1 =
                if i.1 = m - 1 then c_star.1 else if i.1 % 2 = 0 then 4 else 3 := by
              intro i; dsimp [eCol]; split_ifs <;> rfl
            refine ⟨vCol, eCol, ?_, ?_, ?_, ?_, ?_⟩
            · intro i
              rw [hv_val]
              by_cases hi0 : i.1 = 0
              · rw [if_pos hi0]; have := (b i).2; omega
              · rw [if_neg hi0]
                by_cases him : i.1 + 1 < m
                · exact fun hEq => (hf_step i him).1 (Fin.ext hEq)
                · have hi := i.2
                  have hi' : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hi', hf_last]
                  exact fun hEq => hcl_b (Fin.ext hEq)
            · intro i hEq
              have hVal := congrArg Fin.val hEq
              rw [hv_val, hv_val] at hVal
              have hi := i.2
              by_cases hi0 : i.1 = 0
              · have hne0 : (next i).1 ≠ 0 := by
                  dsimp [next]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                rw [if_pos hi0, if_neg hne0] at hVal
                have := (f (next i)).2; omega
              · rw [if_neg hi0] at hVal
                by_cases him : i.1 + 1 < m
                · have hnxt : next i = ⟨i.1 + 1, him⟩ := Fin.ext (Nat.mod_eq_of_lt him)
                  rw [hnxt] at hVal
                  dsimp only at hVal
                  rw [if_neg (show i.1 + 1 ≠ 0 by omega)] at hVal
                  exact (hf_step i him).2 (Fin.ext hVal)
                · have hnxt0 : (next i).1 = 0 := by
                    dsimp [next]; have hi' : i.1 = m - 1 := by omega
                    rw [hi', Nat.sub_add_cancel (by omega), Nat.mod_self]
                  rw [if_pos hnxt0] at hVal
                  have := (f i).2; omega
            · intro i
              have hi := i.2
              constructor <;> (rw [hv_val, he_val])
              · by_cases him1 : i.1 = m - 1
                · rw [if_neg (by omega), if_pos him1]
                  have hi' : i = ⟨m - 1, by omega⟩ := Fin.ext him1
                  rw [hi', hf_last]
                  exact fun hEq => hcl_s (Fin.ext hEq)
                · rw [if_neg him1]
                  by_cases hi0 : i.1 = 0
                  · rw [if_pos hi0, if_pos (by omega)]; omega
                  · rw [if_neg hi0]; split_ifs <;> (have := (f i).2; omega)
              · by_cases him1 : i.1 = m - 1
                · have hnxt0 : (next i).1 = 0 := by
                    dsimp [next]; rw [him1, Nat.sub_add_cancel (by omega), Nat.mod_self]
                  rw [if_pos hnxt0, if_pos him1]; have := c_star.2; omega
                · have hlt : i.1 + 1 < m := by omega
                  have hnxt_ne : (next i).1 ≠ 0 := by
                    dsimp [next]; rw [Nat.mod_eq_of_lt hlt]; omega
                  rw [if_neg hnxt_ne, if_neg him1]
                  split_ifs <;> (have := (f (next i)).2; omega)
            · intro i
              have hi := i.2
              constructor <;> rw [he_val]
              · by_cases him1 : i.1 = m - 1
                · rw [if_pos him1]
                  have hi' : i = ⟨m - 1, by omega⟩ := Fin.ext him1
                  rw [hi']; exact fun hEq => hc_sm (Fin.ext hEq)
                · rw [if_neg him1]; split_ifs <;> (have := (b i).2; omega)
              · by_cases him1 : i.1 = m - 1
                · rw [if_pos him1]
                  have hnxt : next i = ⟨0, by omega⟩ := by
                    apply Fin.ext; dsimp [next]; rw [him1, Nat.sub_add_cancel (by omega), Nat.mod_self]
                  rw [hnxt]; exact fun hEq => hc_s0 (Fin.ext hEq)
                · rw [if_neg him1]; split_ifs <;> (have := (b (next i)).2; omega)
            · intro i hEq
              have hVal := congrArg Fin.val hEq
              rw [he_val, he_val] at hVal
              have hi := i.2
              by_cases him1 : i.1 = m - 1
              · have hnxt0 : (next i).1 = 0 := by
                  dsimp [next]; rw [him1, Nat.sub_add_cancel (by omega), Nat.mod_self]
                rw [if_pos him1, hnxt0, if_neg (by omega), if_pos (by omega)] at hVal
                have := c_star.2; omega
              · have hlt : i.1 + 1 < m := by omega
                have hnxt : (next i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlt
                rw [if_neg him1, hnxt] at hVal
                by_cases him2 : i.1 + 1 = m - 1
                · rw [if_pos him2] at hVal
                  split_ifs at hVal <;> (have := c_star.2; omega)
                · rw [if_neg him2] at hVal
                  split_ifs at hVal <;> omega
        obtain ⟨vCol, eCol, hvb, hvadj, hve_c, heb_c, headj_c⟩ := hex_cyc
        let cv : V → Fin 4 := fun v =>
          if h : v ∈ S then vCol (Classical.choose h) else cv' v
        let ce : Sym2 V → Fin 5 := fun e =>
          if h : ∃ i : Fin m, e = s(p i, p (next i)) then eCol (Classical.choose h) else ce' e
        have hcv_p : ∀ i : Fin m, cv (p i) = vCol i := by
          intro i
          have hmem : p i ∈ S := ⟨i, rfl⟩
          dsimp [cv]; rw [dif_pos hmem, hp_inj (Classical.choose_spec hmem)]
        have hce_p : ∀ i : Fin m, ce s(p i, p (next i)) = eCol i := by
          intro i
          have hex : ∃ k : Fin m, s(p i, p (next i)) = s(p k, p (next k)) := ⟨i, rfl⟩
          dsimp [ce]; rw [dif_pos hex]
          have hEq := Classical.choose_spec hex
          set k := Classical.choose hex
          rw [Sym2.eq_iff] at hEq
          have hki : k = i := by
            rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact (hp_inj h1).symm
            · exfalso
              have ha : i.1 = (k.1 + 1) % m := congrArg Fin.val (hp_inj h1)
              have hb : (i.1 + 1) % m = k.1 := congrArg Fin.val (hp_inj h2)
              have hilt := i.2; have hklt := k.2
              have hmod : (i.1 + 2) % m = i.1 := by
                have h1 : (k.1 + 1) % m = ((i.1 + 1) % m + 1) % m := by rw [← hb]
                rw [Nat.mod_add_mod] at h1
                have h2 : i.1 + 1 + 1 = i.1 + 2 := by omega
                rw [h2] at h1
                rw [← h1, ← ha]
              by_cases h2lt : i.1 + 2 < m
              · rw [Nat.mod_eq_of_lt h2lt] at hmod; omega
              · have hsub : (i.1 + 2) % m = i.1 + 2 - m := by
                  have h1 : i.1 + 2 = (i.1 + 2 - m) + m := by omega
                  calc (i.1 + 2) % m = ((i.1 + 2 - m) + m) % m := congrArg (· % m) h1
                    _ = (i.1 + 2 - m) % m := Nat.add_mod_right _ _
                    _ = i.1 + 2 - m := Nat.mod_eq_of_lt (by omega)
                rw [hsub] at hmod; omega
          rw [hki]
        refine ⟨cv, ce, ?_, ?_, ?_, ?_, ?_⟩
        · intro v c hc
          by_cases hv : v ∈ S
          · obtain ⟨i, rfl⟩ := hv
            rw [hcv_p i, hb_spec i c hc]
            exact hvb i
          · dsimp [cv]; rw [dif_neg hv]; exact hfv' v c hc
        · intro u v huv
          by_cases hu : u ∈ S
          · obtain ⟨i, rfl⟩ := hu
            obtain ⟨j, rfl⟩ := hclosed i v huv
            rw [hcv_p i, hcv_p j]
            rcases honly i j huv with h | h
            · have hj' : j = next i := Fin.ext h.symm
              rw [hj']; exact hvadj i
            · have hi' : i = next j := Fin.ext h.symm
              rw [hi']; exact (hvadj j).symm
          · have hv : v ∉ S := fun hvS => hu (hclosedS v hvS u huv.symm)
            dsimp [cv]; rw [dif_neg hu, dif_neg hv]; exact hvv' u v ⟨huv, hu, hv⟩
        · intro u v huv
          by_cases hu : u ∈ S
          · obtain ⟨i, rfl⟩ := hu
            obtain ⟨j, rfl⟩ := hclosed i v huv
            rw [hcv_p i]
            rcases honly i j huv with h | h
            · have hj' : j = next i := Fin.ext h.symm
              rw [hj', hce_p i]; exact (hve_c i).1
            · have hi' : i = next j := Fin.ext h.symm
              rw [Sym2.eq_swap, hi', hce_p j]; exact (hve_c j).2
          · have hv : v ∉ S := fun hvS => hu (hclosedS v hvS u huv.symm)
            have hne1 : ¬ ∃ i : Fin m, s(u, v) = s(p i, p (next i)) := by
              rintro ⟨i, hEq⟩
              have humem : u ∈ s(p i, p (next i)) := hEq ▸ Sym2.mem_mk_left u v
              rw [Sym2.mem_iff] at humem; rcases humem with rfl | rfl <;> exact hu ⟨_, rfl⟩
            dsimp [cv, ce]; rw [dif_neg hu, dif_neg hne1]; exact hve' u v ⟨huv, hu, hv⟩
        · intro u v huv c hc
          by_cases hu : u ∈ S
          · obtain ⟨i, rfl⟩ := hu
            obtain ⟨j, rfl⟩ := hclosed i v huv
            rw [hb_spec i c hc]
            rcases honly i j huv with h | h
            · have hj' : j = next i := Fin.ext h.symm
              rw [hj', hce_p i]; exact (heb_c i).1
            · have hi' : i = next j := Fin.ext h.symm
              rw [Sym2.eq_swap, hi', hce_p j]; exact (heb_c j).2
          · have hv : v ∉ S := fun hvS => hu (hclosedS v hvS u huv.symm)
            have hne1 : ¬ ∃ i : Fin m, s(u, v) = s(p i, p (next i)) := by
              rintro ⟨i, hEq⟩
              have humem : u ∈ s(p i, p (next i)) := hEq ▸ Sym2.mem_mk_left u v
              rw [Sym2.mem_iff] at humem; rcases humem with rfl | rfl <;> exact hu ⟨_, rfl⟩
            dsimp [ce]; rw [dif_neg hne1]; exact hfe' u v ⟨huv, hu, hv⟩ c hc
        · intro v u w hvu hvw huw
          by_cases hv : v ∈ S
          · obtain ⟨i, rfl⟩ := hv
            obtain ⟨j, rfl⟩ := hclosed i u hvu
            obtain ⟨k, rfl⟩ := hclosed i w hvw
            have hjk : j ≠ k := fun h => huw (congrArg p h)
            rcases honly i j hvu with h1 | h1 <;> rcases honly i k hvw with h2 | h2
            · exact (hjk (Fin.ext (by omega))).elim
            · have hj' : j = next i := Fin.ext h1.symm
              have hi' : i = next k := Fin.ext h2.symm
              rw [hj', hce_p i, Sym2.eq_swap, hi', hce_p k]; exact (headj_c k).symm
            · have hi' : i = next j := Fin.ext h1.symm
              have hk' : k = next i := Fin.ext h2.symm
              rw [Sym2.eq_swap, hi', hce_p j, ← hi', hk', hce_p i, hi']; exact headj_c j
            · exfalso; apply hjk; apply Fin.ext
              have hjlt := j.2; have hklt := k.2
              by_cases hj1 : j.1 + 1 < m <;> by_cases hk1 : k.1 + 1 < m
              · rw [Nat.mod_eq_of_lt hj1] at h1; rw [Nat.mod_eq_of_lt hk1] at h2; omega
              · rw [Nat.mod_eq_of_lt hj1] at h1
                have : k.1 = m - 1 := by omega
                rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h2; omega
              · rw [Nat.mod_eq_of_lt hk1] at h2
                have : j.1 = m - 1 := by omega
                rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h1; omega
              · omega
          · have hu : u ∉ S := fun huS => hv (hclosedS u huS v hvu.symm)
            have hw : w ∉ S := fun hwS => hv (hclosedS w hwS v hvw.symm)
            have hne1 : ¬ ∃ i : Fin m, s(v, u) = s(p i, p (next i)) := by
              rintro ⟨i, hEq⟩
              have hvmem : v ∈ s(p i, p (next i)) := hEq ▸ Sym2.mem_mk_left v u
              rw [Sym2.mem_iff] at hvmem; rcases hvmem with rfl | rfl <;> exact hv ⟨_, rfl⟩
            have hne2 : ¬ ∃ i : Fin m, s(v, w) = s(p i, p (next i)) := by
              rintro ⟨i, hEq⟩
              have hvmem : v ∈ s(p i, p (next i)) := hEq ▸ Sym2.mem_mk_left v w
              rw [Sym2.mem_iff] at hvmem; rcases hvmem with rfl | rfl <;> exact hv ⟨_, rfl⟩
            dsimp [ce]; rw [dif_neg hne1, dif_neg hne2]
            exact hee' v u w ⟨hvu, hv, hu⟩ ⟨hvw, hv, hw⟩ huw
    · -- No edges in H: color all vertices 3 ∈ Fin 4 (avoids all c ∈ Fin 3)
      have noAdj : ∀ u v, ¬ H.Adj u v := fun u v h => hne ⟨s(u, v), (SimpleGraph.mem_edgeFinset).mpr h⟩
      refine ⟨fun _ => ⟨3, by omega⟩, fun _ => ⟨4, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ c _; dsimp; have := c.2; omega
      · intro u v h; exact (noAdj u v h).elim
      · intro u v h; exact (noAdj u v h).elim
      · intro u v h; exact (noAdj u v h).elim
      · intro v u _ h; exact (noAdj v u h).elim

/-- Every finite simple graph has a maximal independent set. -/
lemma exists_maximal_independent_set (G : SimpleGraph V) :
    ∃ I : Finset V,
      (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      (∀ v ∉ I, ∃ u ∈ I, G.Adj u v) := by
  let Indep : Finset (Finset V) :=
    Finset.univ.filter (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
  have hne : Indep.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image Indep Finset.card hne
  have hI_ind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := (mem_filter.mp hI).2
  refine ⟨I, hI_ind, ?_⟩
  intro v hv
  by_contra hno
  push Not at hno
  have hIns : insert v I ∈ Indep := by
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    intro x hx y hy
    rw [mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact G.loopless.irrefl _
    · exact fun h => hno y hy h.symm
    · exact hno x hx
    · exact hI_ind x hx y hy
  have hle := hmax (insert v I) hIns
  rw [Finset.card_insert_of_notMem hv] at hle
  omega

/-- Rosenfeld–Vijayaditya (1971): every finite simple graph with `Δ(G) ≤ 3` is 5-total-colorable. -/
lemma totalColorable_five_of_deg_le_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : ∀ v, G.degree v ≤ 3) : G.TotalColorable 5 := by
  obtain ⟨I, hI_ind, hI_max⟩ := exists_maximal_independent_set G
  let B : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ (u ∈ I ↔ v ∉ I)
    symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩
  }
  let H : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ u ∉ I ∧ v ∉ I
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩
  }
  have hB_le : B ≤ G := fun _ _ h => h.1
  have hH_le : H ≤ G := fun _ _ h => h.1
  have hG_split : ∀ u v, G.Adj u v → B.Adj u v ∨ H.Adj u v := by
    intro u v huv
    by_cases hu : u ∈ I
    · left; refine ⟨huv, ?_⟩
      have hv : v ∉ I := fun hv => hI_ind u hu v hv huv
      tauto
    · by_cases hv : v ∈ I
      · left; exact ⟨huv, by tauto⟩
      · right; exact ⟨huv, hu, hv⟩
  have hBH_disj : ∀ u v, ¬ (B.Adj u v ∧ H.Adj u v) := fun _ _ ⟨h1, h2⟩ => by tauto
  have hdeg_sum : ∀ v, B.degree v + H.degree v = G.degree v := by
    intro v
    rw [← B.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree,
      ← G.card_neighborFinset_eq_degree]
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (h | h); exact hB_le h; exact hH_le h
      · exact hG_split v w
    · rw [Finset.disjoint_left]
      intro w hwB hwH
      exact hBH_disj v w ⟨(B.mem_neighborFinset _ _).mp hwB, (H.mem_neighborFinset _ _).mp hwH⟩
  have hB_pos : ∀ v ∉ I, 1 ≤ B.degree v := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := hI_max v hv
    rw [← B.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (B.mem_neighborFinset _ _).mpr ⟨huv.symm, by tauto⟩⟩
  have hH_deg : ∀ v, H.degree v ≤ 2 := by
    intro v
    by_cases hv : v ∈ I
    · have : H.degree v = 0 := by
        rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact ((H.mem_neighborFinset _ _).mp hw).2.1 hv
      omega
    · have := hdeg_sum v; have := hB_pos v hv; have := h3 v; omega
  -- 3-edge-color B using König's theorem
  obtain ⟨cB, hcB⟩ := konig_three_edge_coloring I B.edgeFinset.card B rfl
    (fun _ _ h => h.2) (fun v => le_trans (SimpleGraph.degree_le_of_le hB_le) (h3 v))
  let forb : V → Finset (Fin 3) := fun v => (B.neighborFinset v).image (fun w => cB s(v, w))
  have hforb_le : ∀ v, (forb v).card ≤ B.degree v := fun v => by
    rw [← B.card_neighborFinset_eq_degree]; exact Finset.card_image_le
  have hforb1 : ∀ v, H.degree v = 1 → (forb v).card ≤ 2 := by
    intro v hv
    have := hforb_le v; have := hdeg_sum v; have := h3 v; omega
  have hforb2 : ∀ v, H.degree v = 2 → (forb v).card ≤ 1 := by
    intro v hv
    have := hforb_le v; have := hdeg_sum v; have := h3 v; omega
  -- Color H avoiding forb
  obtain ⟨cvH, ceH, hfv, hvv, hve, hfe, hee⟩ :=
    color_H_avoiding_forb forb H.edgeFinset.card H rfl hH_deg hforb1 hforb2
  -- Assemble 5-total-coloring of G
  let cv : V → Fin 5 := fun v => if v ∈ I then ⟨4, by omega⟩ else (cvH v).castSucc
  let ce : Sym2 V → Fin 5 := fun e =>
    if e ∈ B.edgeSet then ⟨(cB e).1, by omega⟩ else ceH e
  refine totalColorable_of_isProperTotal (cv := cv) (ce := ce) ⟨?_, ?_, ?_⟩
  · intro u v huv
    rcases hG_split u v huv with hB | hH
    · dsimp [cv]
      by_cases hu : u ∈ I
      · have hv : v ∉ I := hB.2.mp hu
        rw [if_pos hu, if_neg hv]; intro hEq; have := congrArg Fin.val hEq; dsimp at this; have := (cvH v).2; omega
      · have hv : v ∈ I := by tauto
        rw [if_neg hu, if_pos hv]; intro hEq; have := congrArg Fin.val hEq; dsimp at this; have := (cvH u).2; omega
    · dsimp [cv]; rw [if_neg hH.2.1, if_neg hH.2.2]
      intro hEq; exact hvv u v hH (Fin.ext (by simpa using congrArg Fin.val hEq))
  · intro v u w hvu hvw huw
    rcases hG_split v u hvu with hB1 | hH1 <;> rcases hG_split v w hvw with hB2 | hH2
    · dsimp [ce]; rw [if_pos (B.mem_edgeSet.mpr hB1), if_pos (B.mem_edgeSet.mpr hB2)]
      intro hEq; exact hcB v u w hB1 hB2 huw (Fin.ext (by simpa using congrArg Fin.val hEq))
    · have hnotB2 : ¬ B.Adj v w := fun h => hBH_disj v w ⟨h, hH2⟩
      dsimp [ce]; rw [if_pos (B.mem_edgeSet.mpr hB1), if_neg (B.mem_edgeSet.not.mpr hnotB2)]
      have hmem : cB s(v, u) ∈ forb v :=
        Finset.mem_image.mpr ⟨u, (B.mem_neighborFinset _ _).mpr hB1, rfl⟩
      intro hEq
      exact hfe v w hH2 (cB s(v, u)) hmem (congrArg Fin.val hEq).symm
    · have hnotB1 : ¬ B.Adj v u := fun h => hBH_disj v u ⟨h, hH1⟩
      dsimp [ce]; rw [if_neg (B.mem_edgeSet.not.mpr hnotB1), if_pos (B.mem_edgeSet.mpr hB2)]
      have hmem : cB s(v, w) ∈ forb v :=
        Finset.mem_image.mpr ⟨w, (B.mem_neighborFinset _ _).mpr hB2, rfl⟩
      intro hEq
      exact hfe v u hH1 (cB s(v, w)) hmem (congrArg Fin.val hEq)
    · have hnotB1 : ¬ B.Adj v u := fun h => hBH_disj v u ⟨h, hH1⟩
      have hnotB2 : ¬ B.Adj v w := fun h => hBH_disj v w ⟨h, hH2⟩
      dsimp [ce]; rw [if_neg (B.mem_edgeSet.not.mpr hnotB1), if_neg (B.mem_edgeSet.not.mpr hnotB2)]
      exact hee v u w hH1 hH2 huw
  · intro u v huv
    rcases hG_split u v huv with hB | hH
    · dsimp [cv, ce]; rw [if_pos (B.mem_edgeSet.mpr hB)]
      by_cases hu : u ∈ I
      · rw [if_pos hu]; intro hEq; have := congrArg Fin.val hEq; dsimp at this; have := (cB s(u, v)).2; omega
      · rw [if_neg hu]
        have hmem : cB s(u, v) ∈ forb u :=
          Finset.mem_image.mpr ⟨v, (B.mem_neighborFinset _ _).mpr hB, rfl⟩
        intro hEq
        exact hfv u (cB s(u, v)) hmem (congrArg Fin.val hEq)
    · have hnotB : ¬ B.Adj u v := fun h => hBH_disj u v ⟨h, hH⟩
      dsimp [cv, ce]; rw [if_neg hH.2.1, if_neg (B.mem_edgeSet.not.mpr hnotB)]
      intro hEq
      exact hve u v hH (congrArg Fin.val hEq)

end Subcubic

end TotalColoringR3H2

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R3.H2 := by
  intro V _ _ G _ _ hΔ
  apply Nat.sInf_le
  have hdeg : ∀ v : V, G.degree v ≤ G.maxDegree := fun v => G.degree_le_maxDegree v
  have hcases : G.maxDegree = 0 ∨ G.maxDegree = 1 ∨ G.maxDegree = 2 ∨ G.maxDegree = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [h0]
    exact TotalColoringR3H2.totalColorable_two_of_deg_zero G (fun v => by have := hdeg v; omega)
  · rw [h1]
    exact TotalColoringR3H2.totalColorable_three_of_deg_le_one G (fun v => by have := hdeg v; omega)
  · rw [h2]
    obtain ⟨cv, ce, htot⟩ :=
      TotalColoringR3H2.properTotal_four_of_deg_le_two G.edgeFinset.card G rfl
        (fun v => by have := hdeg v; omega)
    exact TotalColoringR3H2.totalColorable_of_isProperTotal htot
  · rw [h3]
    exact TotalColoringR3H2.totalColorable_five_of_deg_le_three G (fun v => by have := hdeg v; omega)
