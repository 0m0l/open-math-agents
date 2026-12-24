import OMAReductions.R_arxiv_2504_16205_R1
import Mathlib

/-!
# Reduction of `arxiv-2504.16205.R1.H1` (single-spoke connected bicirculants)

This reduction establishes four unconditional results on connected `d`-regular (`d ≥ 3`)
bicirculants on `ZMod m × Fin 2` with a unique spoke (`s = 1`):

1. **Common unit rim step (`hamiltonianCycle_of_common_unit_rim`)**: If there exists a unit
   `r : ZMod m` present in both rim connection sets (`G.Adj (0, 0) (r, 0)` and
   `G.Adj (0, 1) (r, 1)`), then `G` is Hamiltonian via a spanning prism. This settles all
   prisms `G(m, 1)` and all higher-valence single-spoke bicirculants sharing a unit rim step.

2. **Hamiltonicity of `GP2 m` for `m ≥ 3, m % 6 ≠ 5` (`gp2_hamiltonian_of_mod_six_ne_five`)**:
   Constructs explicit Hamiltonian cycles in the generalized Petersen graph `G(m, 2)` across
   all five non-exceptional residue classes modulo `6`:
   * even `m ≥ 4` (`m % 6 ∈ {0, 2, 4}`): direct four-segment alternating outer/inner cycle;
   * `m % 6 = 3` (`m = 3 q` with `q` odd): two-lap periodic width-3 crossed-block cycle;
   * `m % 6 = 1` (`m = 6 t + 1`, `t ≥ 1`): left/right U-turn caps joined by `t - 1` parallel
     width-6 two-strand blocks.
   Lifting along `(x, 0) ↦ (x * r, 0)`, `(y, 1) ↦ (y * r + c, 1)` (and the orbit-swapped version)
   settles every single-spoke bicirculant containing a spanning copy of `GP2 m` with `m % 6 ≠ 5`.

3. **Exact `GP2` classification at `d = 3, m % 6 = 5` (`iso_gp2_of_three_regular`)**: If `d = 3`,
   `s = 1`, `m % 6 = 5`, and `G` contains a unit `r` with `(r ∈ R ∧ 2r ∈ T)` or
   `(2r ∈ R ∧ r ∈ T)`, then `G ≃g GP2 m`, contradicting the exclusion hypothesis.

4. **Valence separation (`not_iso_gp2_of_four_le_reg`)**: Every vertex of `GP2 m'` has degree at
   most `3`, so no `d`-regular graph with `d ≥ 4` is isomorphic to any `GP2 m'`.

Combining these results eliminates the `GP2` exception clause completely and splits
`OMA.R_arxiv_2504_16205_R1.H1` cleanly into:
* `H1`: Cubic single-spoke bicirculants (`d = 3`, I-graphs) with no common unit rim step and no
  spanning `GP2 m` (for any `m`).
* `H2`: Higher-valence single-spoke bicirculants (`d ≥ 4`) with no common unit rim step and no
  spanning `GP2 m` for `m % 6 ≠ 5`.
-/

namespace OMA.R_arxiv_2504_16205_R1_H1_R1

open OMA.S_arxiv_2504_16205 OMA.R_arxiv_2504_16205_R1

/-- Cubic single-spoke regime (`d = 3`, connected I-graphs) with no common unit rim step and no
`GP2`-type `(r, 2r)` or `(2r, r)` rim steps; the `GP2` exception clause is completely discharged. -/
def H1 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = 3) → G.Connected →
    (∃ c : ZMod m, ∀ y : ZMod m, G.Adj (0, 0) (y, 1) ↔ y = c) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1))) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

/-- Higher-valence single-spoke regime (`d ≥ 4`) with no common unit rim step and no non-`5 mod 6`
spanning `GP2` subgraph; the `GP2` exception clause is vacuous for `d ≥ 4`. -/
def H2 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 4 ≤ d → G.Connected →
    (∃ c : ZMod m, ∀ y : ZMod m, G.Adj (0, 0) (y, 1) ↔ y = c) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    (m % 6 ≠ 5 → ∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1))) →
    (m % 6 ≠ 5 → ∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

/-! ### Part 1: List-chain helpers and degree/size lemmas -/

section Helpers

private lemma walk_of_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) {u v : V},
      l.IsChain G.Adj → l.head? = some u → l.getLast? = some v →
      ∃ p : G.Walk u v, p.support = l
  | [], _, _, _, hu, _ => by simp at hu
  | [a], u, v, _, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hu hv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | a :: b :: t, u, v, hch, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    rw [List.isChain_cons_cons] at hch
    have hv' : (b :: t).getLast? = some v := by
      simpa [List.getLast?_cons_cons] using hv
    obtain ⟨q, hq⟩ := walk_of_chain (b :: t) hch.2 rfl hv'
    exact ⟨SimpleGraph.Walk.cons hch.1 q, by simp [hq]⟩

private lemma hamiltonianCycle_of_chain {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {l : List V} {u v : V}
    (hch : l.IsChain G.Adj) (hnodup : l.Nodup)
    (hu : l.head? = some u) (hv : l.getLast? = some v)
    (hadj : G.Adj v u) (hall : ∀ w : V, w ∈ l) (hcard : 3 ≤ Fintype.card V) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨q, hq⟩ := walk_of_chain l hch hu hv
  let p : G.Walk v v := SimpleGraph.Walk.cons hadj q
  have hlen_l : l.length = Fintype.card V := by
    have hperm := List.perm_of_nodup_nodup_toFinset_eq hnodup Finset.univ.nodup_toList (by
      ext w
      simp [hall w])
    simpa [Finset.length_toList] using hperm.length_eq
  have hqlen : q.length + 1 = l.length := by
    rw [← hq, SimpleGraph.Walk.length_support]
  have hplen : p.length = Fintype.card V := by
    simp only [p, SimpleGraph.Walk.length_cons]
    omega
  have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' (hq ▸ hnodup)
  have hcyc : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by omega⟩
    simpa [p] using hqpath
  refine ⟨v, p, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  exact ⟨hcyc, hplen⟩

private lemma chain_reverse {V : Type*} {G : SimpleGraph V} {l : List V}
    (hch : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact hch.imp (fun _ _ h => h.symm)

private lemma chain_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    {l : List V} (hch : l.IsChain G.Adj) : (l.map f).IsChain H.Adj := by
  rw [List.isChain_map]
  exact hch.imp hf

private lemma ne_nil_of_head?_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.head? = some a) : l ≠ [] := by
  intro he; simp [he] at h

private lemma ne_nil_of_getLast?_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.getLast? = some a) : l ≠ [] := by
  intro he; simp [he] at h

private lemma chain_append_of_adj {V : Type*} {G : SimpleGraph V} {l₁ l₂ : List V} {x y : V}
    (h1 : l₁.IsChain G.Adj) (h2 : l₂.IsChain G.Adj)
    (hx : l₁.getLast? = some x) (hy : l₂.head? = some y) (hadj : G.Adj x y) :
    (l₁ ++ l₂).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨h1, h2, ?_⟩
  intro a ha b hb
  rw [hx] at ha; rw [hy] at hb
  simp only [Option.mem_def, Option.some.injEq] at ha hb
  subst ha hb
  exact hadj

private lemma nodup_of_card_le {α : Type*} [DecidableEq α] {l : List α}
    (h : l.length ≤ l.toFinset.card) : l.Nodup := by
  by_contra hnd
  have hlt : l.toFinset.card < l.length := by
    rw [← List.dedup_eq_self] at hnd
    have h1 : l.dedup.Sublist l := List.dedup_sublist l
    have h2 : l.dedup.length < l.length :=
      lt_of_le_of_ne h1.length_le (fun heq => hnd (h1.eq_of_length heq))
    simpa [List.card_toFinset] using h2
  omega

private lemma three_le_of_single_spoke_three_le_reg {m d : ℕ} [NeZero m]
    {G : SimpleGraph (ZMod m × Fin 2)}
    (hreg : ∀ v, (G.neighborSet v).ncard = d) (hd : 3 ≤ d)
    (hs1 : ∃ c : ZMod m, ∀ y : ZMod m, G.Adj (0, 0) (y, 1) ↔ y = c) : 3 ≤ m := by
  obtain ⟨c, hc⟩ := hs1
  by_contra hm
  have hm0 : m ≠ 0 := NeZero.ne m
  have hm12 : m = 1 ∨ m = 2 := by omega
  rcases hm12 with rfl | rfl
  · have hle : (G.neighborSet ((0 : ZMod 1), (0 : Fin 2))).ncard ≤
        (Set.univ : Set (ZMod 1 × Fin 2)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [hreg, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card,
      Fintype.card_fin] at hle
    omega
  · -- For m = 2, (0, 0) has at most 1 rim neighbor (1, 0) and 1 spoke neighbor (c, 1), so deg ≤ 2!
    have hsub : G.neighborSet ((0 : ZMod 2), (0 : Fin 2)) ⊆ {((1 : ZMod 2), (0 : Fin 2)), (c, 1)} := by
      intro w hw
      rw [SimpleGraph.mem_neighborSet] at hw
      rcases w with ⟨x, i⟩
      fin_cases i
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        left
        have hne : x ≠ 0 := by intro h; subst h; simp at hw
        fin_cases x
        · exact absurd rfl hne
        · rfl
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        right
        exact Prod.ext ((hc x).mp hw) rfl
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 : ({((1 : ZMod 2), (0 : Fin 2)), (c, 1)} : Set (ZMod 2 × Fin 2)).ncard ≤ 2 := by
      calc ({((1 : ZMod 2), (0 : Fin 2)), (c, 1)} : Set (ZMod 2 × Fin 2)).ncard
          ≤ ({(c, 1)} : Set (ZMod 2 × Fin 2)).ncard + 1 := Set.ncard_insert_le _ _
        _ = 2 := by simp
    rw [hreg] at hle
    omega

/-- Common unit rim step yields a spanning prism Hamiltonian cycle for `m ≥ 2`. -/
private lemma hamiltonianCycle_of_common_unit_rim {m : ℕ} [NeZero m]
    (G : SimpleGraph (ZMod m × Fin 2))
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    (hm : 2 ≤ m) {r a : ZMod m} (hr : IsUnit r)
    (hr0 : G.Adj (0, 0) (r, 0)) (hr1 : G.Adj (0, 1) (r, 1))
    (ha : G.Adj (0, 0) (a, 1)) :
    ∃ (v : ZMod m × Fin 2) (p : G.Walk v v), p.IsHamiltonianCycle := by
  obtain ⟨u, hu⟩ := hr
  let f0 : ℕ → ZMod m × Fin 2 := fun k => ((k : ZMod m) * r, 0)
  let f1 : ℕ → ZMod m × Fin 2 := fun k => ((k : ZMod m) * r + a, 1)
  let l0 : List (ZMod m × Fin 2) := (List.range m).map f0
  let l1 : List (ZMod m × Fin 2) := (List.range m).reverse.map f1
  let l : List (ZMod m × Fin 2) := l0 ++ l1
  have hshift0 : ∀ x : ZMod m, G.Adj (x, 0) (x + r, 0) := fun x => by
    have := adj_add hinv x (0, 0) (r, 0) hr0
    simpa [add_comm] using this
  have hshift1 : ∀ x : ZMod m, G.Adj (x, 1) (x + r, 1) := fun x => by
    have := adj_add hinv x (0, 1) (r, 1) hr1
    simpa [add_comm] using this
  have hshifta : ∀ x : ZMod m, G.Adj (x, 0) (x + a, 1) := fun x => by
    have := adj_add hinv x (0, 0) (a, 1) ha
    simpa [add_comm] using this
  have hrange_chain : ∀ n : ℕ, ((List.range n).map f0).IsChain G.Adj := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
      refine ⟨ih, by simp, ?_⟩
      intro x hx y hy
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
      subst hy
      cases n with
      | zero => simp at hx
      | succ k =>
        rw [List.range_succ, List.map_append, List.map_singleton,
          List.getLast?_append_of_ne_nil _ (by simp)] at hx
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have hstep : f0 (k + 1) = (((k : ZMod m) * r) + r, 0) := by
          simp only [f0, Nat.cast_add, Nat.cast_one]; ring_nf
        rw [hstep]
        exact hshift0 _
  have hrange_chain1 : ∀ n : ℕ, ((List.range n).map f1).IsChain G.Adj := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
      refine ⟨ih, by simp, ?_⟩
      intro x hx y hy
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
      subst hy
      cases n with
      | zero => simp at hx
      | succ k =>
        rw [List.range_succ, List.map_append, List.map_singleton,
          List.getLast?_append_of_ne_nil _ (by simp)] at hx
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have hstep : f1 (k + 1) = (((k : ZMod m) * r + a) + r, 1) := by
          simp only [f1, Nat.cast_add, Nat.cast_one]; ring_nf
        rw [hstep]
        exact hshift1 _
  have hl0_ch : l0.IsChain G.Adj := hrange_chain m
  have hl1_ch : l1.IsChain G.Adj := by
    have : l1 = ((List.range m).map f1).reverse := by simp [l1, List.map_reverse]
    rw [this]
    exact chain_reverse (hrange_chain1 m)
  have hl0_head : l0.head? = some (0, 0) := by
    cases m with
    | zero => omega
    | succ k => simp [l0, List.range_succ_eq_map, f0]
  have hl0_last : l0.getLast? = some (f0 (m - 1)) := by
    cases m with
    | zero => omega
    | succ k => simp [l0, List.range_succ]
  have hl1_head : l1.head? = some (f1 (m - 1)) := by
    cases m with
    | zero => omega
    | succ k => simp [l1, List.range_succ, List.reverse_append]
  have hl1_last : l1.getLast? = some (a, 1) := by
    cases m with
    | zero => omega
    | succ k =>
      have : l1 = ((List.range (k + 1)).map f1).reverse := by simp [l1, List.map_reverse]
      rw [this, List.getLast?_reverse]
      simp [List.range_succ_eq_map, f1]
  have hl_ch : l.IsChain G.Adj :=
    chain_append_of_adj hl0_ch hl1_ch hl0_last hl1_head (hshifta _)
  have hl_head : l.head? = some (0, 0) := by
    rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hl0_head), hl0_head]
  have hl_last : l.getLast? = some (a, 1) := by
    rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hl1_last), hl1_last]
  have hinj : ∀ j k : ℕ, j < m → k < m → (j : ZMod m) * r = (k : ZMod m) * r → j = k := by
    intro j k hj hk heq
    have h1 : (j : ZMod m) = (k : ZMod m) := by
      have := congrArg (· * (↑u⁻¹ : ZMod m)) heq
      simpa [← hu, mul_assoc] using this
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hk] at h2
  have hl0_nodup : l0.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro j hj k hk hjk
    simp only [List.mem_range] at hj hk
    exact hinj j k hj hk (congrArg Prod.fst hjk)
  have hl1_nodup : l1.Nodup := by
    refine List.Nodup.map_on ?_ (List.nodup_reverse.mpr List.nodup_range)
    intro j hj k hk hjk
    simp only [List.mem_reverse, List.mem_range] at hj hk
    exact hinj j k hj hk (add_right_cancel (congrArg Prod.fst hjk))
  have hl_nodup : l.Nodup := by
    rw [List.nodup_append]
    refine ⟨hl0_nodup, hl1_nodup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [l0, l1, List.mem_map] at hx hy
    obtain ⟨j, _, rfl⟩ := hx
    obtain ⟨k, _, hk⟩ := hy
    exact absurd (congrArg Prod.snd hk) (by simp [f0, f1])
  have hall : ∀ w : ZMod m × Fin 2, w ∈ l := by
    rintro ⟨x, i⟩
    fin_cases i
    · apply List.mem_append_left
      simp only [l0, List.mem_map, List.mem_range]
      refine ⟨(x * (↑u⁻¹ : ZMod m)).val, ZMod.val_lt _, ?_⟩
      simp only [f0, ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one]
      rfl
    · apply List.mem_append_right
      simp only [l1, List.mem_map, List.mem_reverse, List.mem_range]
      refine ⟨((x - a) * (↑u⁻¹ : ZMod m)).val, ZMod.val_lt _, ?_⟩
      simp only [f1, ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one, sub_add_cancel]
      rfl
  have hcard : 3 ≤ Fintype.card (ZMod m × Fin 2) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    omega
  exact hamiltonianCycle_of_chain hl_ch hl_nodup hl_head hl_last ha.symm hall hcard

end Helpers

/-! ### Part 2: Complete Hamiltonicity of `GP2 m` for `m ≥ 3, m % 6 ≠ 5` -/

section GP2Hamiltonian

private lemma gp2_adj_outer {m : ℕ} [NeZero m] (hm : 3 ≤ m) (x : ZMod m) :
    (GP2 m).Adj (x, 0) (x + 1, 0) := by
  rw [GP2, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  intro h
  have h1 : (1 : ZMod m) = 0 := by
    have := congrArg Prod.fst h
    simpa using this.symm
  have hv := congrArg ZMod.val h1
  have : Fact (1 < m) := ⟨by omega⟩
  rw [ZMod.val_one, ZMod.val_zero] at hv
  omega

private lemma gp2_adj_spoke {m : ℕ} (x : ZMod m) : (GP2 m).Adj (x, 0) (x, 1) := by
  rw [GP2, SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩

private lemma gp2_adj_inner {m : ℕ} [NeZero m] (hm : 3 ≤ m) (x : ZMod m) :
    (GP2 m).Adj (x, 1) (x + 2, 1) := by
  rw [GP2, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
  intro h
  have h2 : (2 : ZMod m) = 0 := by
    have := congrArg Prod.fst h
    simpa using this.symm
  have hv := congrArg ZMod.val h2
  have h2lt : (2 : ℕ) < m := by omega
  rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) from rfl, ZMod.val_natCast_of_lt h2lt,
    ZMod.val_zero] at hv
  omega

private lemma zmod_natCast_eq_iff {m : ℕ} [NeZero m] {a b : ℕ} (ha : a < m) (hb : b < m) :
    (a : ZMod m) = (b : ZMod m) ↔ a = b := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  · intro h; subst h; rfl

/-- Helper: map a list of `(ℕ × Fin 2)` indices into `ZMod m × Fin 2`. -/
private def toZModVert (m : ℕ) (v : ℕ × Fin 2) : ZMod m × Fin 2 := ((v.1 : ZMod m), v.2)

/-- Case 1: Even `m = 2 * k ≥ 4`: explicit 4-segment Hamiltonian cycle in `GP2 m`. -/
private lemma gp2_hamiltonian_even {m : ℕ} [NeZero m] (hm : 4 ≤ m) (heven : m % 2 = 0) :
    ∃ (a : ZMod m × Fin 2) (p : (GP2 m).Walk a a), p.IsHamiltonianCycle := by
  have hm3 : 3 ≤ m := by omega
  let k : ℕ := m / 2
  have hk2 : 2 ≤ k := by omega
  have hmk : 2 * k = m := by omega
  let ev1 : List (ℕ × Fin 2) := (List.range k).map (fun i => (2 * i, 1))
  let out : List (ℕ × Fin 2) := (List.range (m - 2)).map (fun i => (m - 2 - i, 0))
  let od1 : List (ℕ × Fin 2) := (List.range k).map (fun i => (2 * i + 1, 1))
  let tail : List (ℕ × Fin 2) := [(m - 1, 0), (0, 0)]
  let raw : List (ℕ × Fin 2) := ev1 ++ out ++ od1 ++ tail
  let l : List (ZMod m × Fin 2) := raw.map (toZModVert m)
  -- Show consecutive elements of each piece are adjacent in GP2 m
  have hev1_ch : (ev1.map (toZModVert m)).IsChain (GP2 m).Adj := by
    have : ∀ n : ℕ, ((List.range n).map (fun i => toZModVert m (2 * i, 1))).IsChain (GP2 m).Adj := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
        refine ⟨ih, by simp, ?_⟩
        intro x hx y hy
        simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy; subst hy
        cases n with
        | zero => simp at hx
        | succ j =>
          rw [List.range_succ, List.map_append, List.map_singleton,
            List.getLast?_append_of_ne_nil _ (by simp)] at hx
          simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx; subst hx
          have hstep : toZModVert m (2 * (j + 1), 1) = (((2 * j : ℕ) : ZMod m) + 2, 1) := by
            simp only [toZModVert]; push_cast; ring_nf
          rw [hstep]
          exact gp2_adj_inner hm3 _
    simpa [ev1, List.map_map, Function.comp_def] using this k
  have hout_ch : (out.map (toZModVert m)).IsChain (GP2 m).Adj := by
    have : ∀ n ≤ m - 2, ((List.range n).map (fun i => toZModVert m (m - 2 - i, 0))).IsChain (GP2 m).Adj := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
        refine ⟨ih (by omega), by simp, ?_⟩
        intro x hx y hy
        simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy; subst hy
        cases n with
        | zero => simp at hx
        | succ j =>
          rw [List.range_succ, List.map_append, List.map_singleton,
            List.getLast?_append_of_ne_nil _ (by simp)] at hx
          simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx; subst hx
          have hadd : (m - 2 - (j + 1)) + 1 = m - 2 - j := by omega
          have hcast : ((m - 2 - (j + 1) : ℕ) : ZMod m) + 1 = ((m - 2 - j : ℕ) : ZMod m) := by
            simpa using congrArg (Nat.cast : ℕ → ZMod m) hadd
          simpa [toZModVert, hcast] using (gp2_adj_outer hm3 ((m - 2 - (j + 1) : ℕ) : ZMod m)).symm
    simpa [out, List.map_map, Function.comp_def] using this (m - 2) le_rfl
  have hod1_ch : (od1.map (toZModVert m)).IsChain (GP2 m).Adj := by
    have : ∀ n : ℕ, ((List.range n).map (fun i => toZModVert m (2 * i + 1, 1))).IsChain (GP2 m).Adj := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
        refine ⟨ih, by simp, ?_⟩
        intro x hx y hy
        simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy; subst hy
        cases n with
        | zero => simp at hx
        | succ j =>
          rw [List.range_succ, List.map_append, List.map_singleton,
            List.getLast?_append_of_ne_nil _ (by simp)] at hx
          simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx; subst hx
          have hstep : toZModVert m (2 * (j + 1) + 1, 1) = (((2 * j + 1 : ℕ) : ZMod m) + 2, 1) := by
            simp only [toZModVert]; push_cast; ring_nf
          rw [hstep]
          exact gp2_adj_inner hm3 _
    simpa [od1, List.map_map, Function.comp_def] using this k
  have htail_ch : (tail.map (toZModVert m)).IsChain (GP2 m).Adj := by
    simp only [tail, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton,
      and_true]
    have hadd : (m - 1) + 1 = m := by omega
    have hcast : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
      simpa [ZMod.natCast_self] using congrArg (Nat.cast : ℕ → ZMod m) hadd
    simpa [toZModVert, hcast] using gp2_adj_outer hm3 ((m - 1 : ℕ) : ZMod m)
  -- Endpoints of the 4 segments
  have hev1_hd : (ev1.map (toZModVert m)).head? = some (0, 1) := by
    have : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k', hk'⟩ := this
    simp [ev1, hk', List.range_succ_eq_map, toZModVert]
  have hev1_lt : (ev1.map (toZModVert m)).getLast? = some (((m - 2 : ℕ) : ZMod m), 1) := by
    have : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k', hk'⟩ := this
    have h2k : 2 * k' = m - 2 := by omega
    simp [ev1, hk', List.range_succ, toZModVert, h2k]
  have hout_hd : (out.map (toZModVert m)).head? = some (((m - 2 : ℕ) : ZMod m), 0) := by
    have : ∃ r, m - 2 = r + 1 := ⟨m - 3, by omega⟩
    obtain ⟨r, hr⟩ := this
    simp [out, hr, List.range_succ_eq_map, toZModVert]
  have hout_lt : (out.map (toZModVert m)).getLast? = some (1, 0) := by
    have : ∃ r, m - 2 = r + 1 := ⟨m - 3, by omega⟩
    obtain ⟨r, hr⟩ := this
    simp [out, hr, List.range_succ, toZModVert]
  have hod1_hd : (od1.map (toZModVert m)).head? = some (1, 1) := by
    have : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k', hk'⟩ := this
    simp [od1, hk', List.range_succ_eq_map, toZModVert]
  have hod1_lt : (od1.map (toZModVert m)).getLast? = some (((m - 1 : ℕ) : ZMod m), 1) := by
    have : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k', hk'⟩ := this
    have h2k : 2 * k' + 1 = m - 1 := by omega
    simp [od1, hk', List.range_succ, toZModVert, h2k]
  have htail_hd : (tail.map (toZModVert m)).head? = some (((m - 1 : ℕ) : ZMod m), 0) := by
    simp [tail, toZModVert]
  have htail_lt : (tail.map (toZModVert m)).getLast? = some (0, 0) := by
    simp [tail, toZModVert]
  have hl_eq : l = ev1.map (toZModVert m) ++ out.map (toZModVert m) ++
      od1.map (toZModVert m) ++ tail.map (toZModVert m) := by
    simp [l, raw]
  have hc12 := chain_append_of_adj hev1_ch hout_ch hev1_lt hout_hd (gp2_adj_spoke _).symm
  have ht12 : (ev1.map (toZModVert m) ++ out.map (toZModVert m)).getLast? = some (1, 0) := by
    rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hout_lt), hout_lt]
  have hc123 := chain_append_of_adj hc12 hod1_ch ht12 hod1_hd (gp2_adj_spoke 1)
  have ht123 : (ev1.map (toZModVert m) ++ out.map (toZModVert m) ++ od1.map (toZModVert m)).getLast? =
      some (((m - 1 : ℕ) : ZMod m), 1) := by
    rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hod1_lt), hod1_lt]
  have hl_ch : l.IsChain (GP2 m).Adj :=
    hl_eq ▸ chain_append_of_adj hc123 htail_ch ht123 htail_hd (gp2_adj_spoke _).symm
  have hl_hd : l.head? = some (0, 1) := by
    rw [hl_eq]
    have h1 : (ev1.map (toZModVert m) ++ out.map (toZModVert m)).head? = some (0, 1) := by
      rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hev1_hd), hev1_hd]
    have h2 : (ev1.map (toZModVert m) ++ out.map (toZModVert m) ++ od1.map (toZModVert m)).head? = some (0, 1) := by
      rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some h1), h1]
    rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some h2), h2]
  have hl_lt : l.getLast? = some (0, 0) := by
    rw [hl_eq, List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some htail_lt), htail_lt]
  -- Every vertex of ZMod m × Fin 2 is in l, and l.length = 2 * m, hence l.Nodup!
  have hl_len : l.length = 2 * m := by
    simp only [l, raw, ev1, out, od1, tail, List.length_map, List.length_append, List.length_range,
      List.length_cons, List.length_nil]
    omega
  have hall : ∀ w : ZMod m × Fin 2, w ∈ l := by
    rintro ⟨x, s⟩
    have hxlt : x.val < m := ZMod.val_lt x
    have hxcast : ((x.val : ℕ) : ZMod m) = x := ZMod.natCast_zmod_val x
    suffices hraw : (x.val, s) ∈ raw by
      exact List.mem_map.mpr ⟨(x.val, s), hraw, by simp [toZModVert, hxcast]⟩
    fin_cases s
    · by_cases h0 : x.val = 0
      · simp [raw, tail, h0]
      · by_cases hm1 : x.val = m - 1
        · simp [raw, tail, hm1]
        · apply List.mem_append_left
          apply List.mem_append_left
          apply List.mem_append_right
          simp only [out, List.mem_map, List.mem_range]
          exact ⟨m - 2 - x.val, by omega, Prod.ext (by omega) rfl⟩
    · by_cases hpar : x.val % 2 = 0
      · apply List.mem_append_left
        apply List.mem_append_left
        apply List.mem_append_left
        simp only [ev1, List.mem_map, List.mem_range]
        exact ⟨x.val / 2, by omega, Prod.ext (by omega) rfl⟩
      · apply List.mem_append_left
        apply List.mem_append_right
        simp only [od1, List.mem_map, List.mem_range]
        exact ⟨x.val / 2, by omega, Prod.ext (by omega) rfl⟩
  have hl_nd : l.Nodup := by
    have hcard_eq : l.length = Fintype.card (ZMod m × Fin 2) := by
      rw [hl_len, Fintype.card_prod, ZMod.card, Fintype.card_fin, mul_comm]
    have hsub : Finset.univ ⊆ l.toFinset := fun w _ => List.mem_toFinset.mpr (hall w)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, ← hcard_eq] at hle
    exact nodup_of_card_le hle
  have hcard3 : 3 ≤ Fintype.card (ZMod m × Fin 2) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]; omega
  exact hamiltonianCycle_of_chain hl_ch hl_nd hl_hd hl_lt (gp2_adj_spoke 0) hall hcard3

/-- Case 2: `m % 6 = 3` (`m = 3 * q`, `q` odd): two-lap periodic width-3 crossed-block cycle! -/
private lemma gp2_hamiltonian_three_mod_six {m : ℕ} [NeZero m] (hmod : m % 6 = 3) :
    ∃ (a : ZMod m × Fin 2) (p : (GP2 m).Walk a a), p.IsHamiltonianCycle := by
  have hm3 : 3 ≤ m := by omega
  let q : ℕ := m / 3
  have hmq : 3 * q = m := by omega
  have hq_odd : q % 2 = 1 := by omega
  let blk : ℕ → List (ZMod m × Fin 2) := fun r =>
    let b : ZMod m := (((r % q) * 3 : ℕ) : ZMod m)
    if r % 2 = 0 then [(b, 1), (b, 0), (b + 1, 0), (b + 2, 0), (b + 2, 1)]
    else [(b + 1, 1)]
  have hblk_ch : ∀ r : ℕ, (blk r).IsChain (GP2 m).Adj := by
    intro r
    dsimp only [blk]
    split_ifs
    · rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons,
        List.isChain_cons_cons]
      refine ⟨(gp2_adj_spoke _).symm, gp2_adj_outer hm3 _, ?_, gp2_adj_spoke _, by simp⟩
      have h12 : (((r % q) * 3 : ℕ) : ZMod m) + 1 + 1 = (((r % q) * 3 : ℕ) : ZMod m) + 2 := by ring
      rw [← h12]
      exact gp2_adj_outer hm3 ((((r % q) * 3 : ℕ) : ZMod m) + 1)
    · simp
  have hblk_step : ∀ r : ℕ,
      ∃ x y, (blk r).getLast? = some x ∧ (blk (r + 1)).head? = some y ∧ (GP2 m).Adj x y := by
    intro r
    have hshift : (((((r + 1) % q) * 3 : ℕ) : ZMod m)) = ((((r % q) * 3 : ℕ) : ZMod m)) + 3 := by
      by_cases hr : r % q + 1 < q
      · have hmod1 : (r + 1) % q = r % q + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < q by omega)]
          exact Nat.mod_eq_of_lt hr
        rw [hmod1]; push_cast; ring
      · have hq1 : r % q + 1 = q := by have := Nat.mod_lt r (show 0 < q by omega); omega
        have hmod1 : (r + 1) % q = 0 := by
          have : q ∣ r + 1 := by
            refine ⟨r / q + 1, ?_⟩
            have hd := Nat.div_add_mod r q
            rw [mul_add, mul_one]
            omega
          exact Nat.mod_eq_zero_of_dvd this
        rw [hmod1]
        have h3q : (r % q) * 3 + 3 = m := by omega
        have hcast : (((r % q) * 3 : ℕ) : ZMod m) + 3 = 0 := by
          have h1 := congrArg (Nat.cast : ℕ → ZMod m) h3q
          simp only [Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_self] at h1
          exact h1
        rw [hcast]; simp
    dsimp only [blk]
    by_cases he : r % 2 = 0
    · have ho : (r + 1) % 2 ≠ 0 := by omega
      simp only [he, ↓reduceIte, ho, List.getLast?_cons_cons, List.getLast?_singleton,
        List.head?_cons]
      refine ⟨_, _, rfl, rfl, ?_⟩
      rw [hshift]
      have h12 : (((r % q) * 3 : ℕ) : ZMod m) + 2 + 2 = (((r % q) * 3 : ℕ) : ZMod m) + 3 + 1 := by ring
      rw [← h12]
      exact gp2_adj_inner hm3 ((((r % q) * 3 : ℕ) : ZMod m) + 2)
    · have he1 : (r + 1) % 2 = 0 := by omega
      simp only [he, ↓reduceIte, he1, List.getLast?_singleton, List.head?_cons]
      refine ⟨_, _, rfl, rfl, ?_⟩
      rw [hshift]
      have h12 : (((r % q) * 3 : ℕ) : ZMod m) + 1 + 2 = (((r % q) * 3 : ℕ) : ZMod m) + 3 := by ring
      rw [← h12]
      exact gp2_adj_inner hm3 ((((r % q) * 3 : ℕ) : ZMod m) + 1)
  -- Concatenate blk 0 ++ blk 1 ++ ... ++ blk (2*q - 1)
  have hconcat : ∀ n : ℕ, 0 < n →
      let L := ((List.range n).map blk).flatten
      L.IsChain (GP2 m).Adj ∧ L.head? = (blk 0).head? ∧ L.getLast? = (blk (n - 1)).getLast? := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      cases n with
      | zero =>
        simp [hblk_ch 0]
      | succ k =>
        obtain ⟨hc, hh, ht⟩ := ih (by omega)
        have hfl : ((List.range (k + 2)).map blk).flatten =
            ((List.range (k + 1)).map blk).flatten ++ blk (k + 1) := by
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton]
        rw [hfl]
        obtain ⟨x, y, hx, hy, hadj⟩ := hblk_step k
        have ht' : ((List.range (k + 1)).map blk).flatten.getLast? = some x := by
          simpa using ht.trans hx
        refine ⟨chain_append_of_adj hc (hblk_ch (k + 1)) ht' hy hadj, ?_, ?_⟩
        · have hne : ((List.range (k + 1)).map blk).flatten ≠ [] := ne_nil_of_getLast?_eq_some ht'
          rw [List.head?_append_of_ne_nil _ hne, hh]
        · have hne : blk (k + 1) ≠ [] := ne_nil_of_head?_eq_some hy
          simpa using List.getLast?_append_of_ne_nil ((List.range (k + 1)).map blk).flatten hne
  let l : List (ZMod m × Fin 2) := ((List.range (2 * q)).map blk).flatten
  obtain ⟨hl_ch, hl_hd_raw, hl_lt_raw⟩ := hconcat (2 * q) (by omega)
  have hl_hd : l.head? = some (0, 1) := by
    rw [hl_hd_raw]; simp [blk]
  have hlast_mod : (2 * q - 1) % q = q - 1 := by
    have : 2 * q - 1 = q + (q - 1) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hlast_odd : (2 * q - 1) % 2 ≠ 0 := by omega
  have hl_lt : l.getLast? = some ((((q - 1) * 3 : ℕ) : ZMod m) + 1, 1) := by
    rw [hl_lt_raw]; dsimp only [blk]; simp [hlast_mod, hlast_odd]
  have hclose : (GP2 m).Adj ((((q - 1) * 3 : ℕ) : ZMod m) + 1, 1) (0, 1) := by
    have h3q : (q - 1) * 3 + 3 = m := by omega
    have hcast : (((q - 1) * 3 : ℕ) : ZMod m) + 1 + 2 = 0 := by
      have h1 := congrArg (Nat.cast : ℕ → ZMod m) h3q
      simp only [Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_self] at h1
      linear_combination h1
    rw [← hcast]
    exact gp2_adj_inner hm3 ((((q - 1) * 3 : ℕ) : ZMod m) + 1)
  -- Length of l is 2 * m = 6 * q (each pair of blocks r, r+q has length 5 + 1 = 6)
  have hpair_len : ∀ n : ℕ, ((List.range (2 * n)).map blk).flatten.length = 6 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2n : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [h2n, List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, List.range_succ, List.map_append, List.map_singleton,
        List.flatten_append, List.flatten_singleton, List.length_append, List.length_append, ih]
      have h1 : (blk (2 * n)).length = 5 := by dsimp only [blk]; simp
      have h2 : (blk (2 * n + 1)).length = 1 := by
        dsimp only [blk]
        simp
      omega
  have hl_len : l.length = 2 * m := by
    have := hpair_len q
    dsimp only [l]
    omega
  -- Every vertex (x, s) ∈ ZMod m × Fin 2 belongs to l
  have hall : ∀ w : ZMod m × Fin 2, w ∈ l := by
    rintro ⟨x, s⟩
    have hxlt : x.val < m := ZMod.val_lt x
    let j : ℕ := x.val / 3
    have hj_lt : j < q := by omega
    -- Choose r ∈ {j, j + q} with desired parity! Since q is odd, j and j + q have opposite parities!
    have hmem_blk : ∀ r < 2 * q, ∀ v ∈ blk r, v ∈ l := fun r hr v hv =>
      List.mem_flatten.mpr ⟨blk r, List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩, hv⟩
    let rEven : ℕ := if j % 2 = 0 then j else j + q
    let rOdd : ℕ := if j % 2 = 1 then j else j + q
    have hrE_lt : rEven < 2 * q := by dsimp only [rEven]; split_ifs <;> omega
    have hrE_mod : rEven % q = j := by
      dsimp only [rEven]; split_ifs
      · exact Nat.mod_eq_of_lt hj_lt
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
    have hrE_par : rEven % 2 = 0 := by dsimp only [rEven]; split_ifs <;> omega
    have hrO_lt : rOdd < 2 * q := by dsimp only [rOdd]; split_ifs <;> omega
    have hrO_mod : rOdd % q = j := by
      dsimp only [rOdd]; split_ifs
      · exact Nat.mod_eq_of_lt hj_lt
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
    have hrO_par : rOdd % 2 ≠ 0 := by dsimp only [rOdd]; split_ifs <;> omega
    have hrem : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
    have hxj : x = ((j * 3 : ℕ) : ZMod m) + ((x.val % 3 : ℕ) : ZMod m) := by
      have hd : j * 3 + x.val % 3 = x.val := by omega
      have hcast := congrArg (Nat.cast : ℕ → ZMod m) hd
      simpa [ZMod.natCast_zmod_val] using hcast.symm
    fin_cases s
    · apply hmem_blk rEven hrE_lt
      dsimp only [blk]; simp only [hrE_mod, hrE_par, ↓reduceIte]
      rcases hrem with h0 | h1 | h2
      · rw [hxj, h0]; simp
      · rw [hxj, h1]; simp
      · rw [hxj, h2]; simp
    · rcases hrem with h0 | h1 | h2
      · apply hmem_blk rEven hrE_lt
        dsimp only [blk]; simp only [hrE_mod, hrE_par, ↓reduceIte]
        rw [hxj, h0]; simp
      · apply hmem_blk rOdd hrO_lt
        dsimp only [blk]; simp only [hrO_mod, hrO_par, ↓reduceIte]
        rw [hxj, h1]; simp
      · apply hmem_blk rEven hrE_lt
        dsimp only [blk]; simp only [hrE_mod, hrE_par, ↓reduceIte]
        rw [hxj, h2]; simp
  have hl_nd : l.Nodup := by
    have hcard_eq : l.length = Fintype.card (ZMod m × Fin 2) := by
      rw [hl_len, Fintype.card_prod, ZMod.card, Fintype.card_fin, mul_comm]
    have hsub : Finset.univ ⊆ l.toFinset := fun w _ => List.mem_toFinset.mpr (hall w)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, ← hcard_eq] at hle
    exact nodup_of_card_le hle
  have hcard3 : 3 ≤ Fintype.card (ZMod m × Fin 2) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]; omega
  exact hamiltonianCycle_of_chain hl_ch hl_nd hl_hd hl_lt hclose hall hcard3

/-- Case 3: `m % 6 = 1` (`m = 6 * t + 1`, `t ≥ 1`): left/right U-turn caps + `t - 1` parallel
width-6 blocks! -/
private lemma gp2_hamiltonian_one_mod_six {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hmod : m % 6 = 1) :
    ∃ (a : ZMod m × Fin 2) (p : (GP2 m).Walk a a), p.IsHamiltonianCycle := by
  have hm7 : 7 ≤ m := by omega
  let t : ℕ := m / 6
  have hmt : 6 * t + 1 = m := by omega
  have ht1 : 1 ≤ t := by omega
  let capL : List (ℕ × Fin 2) :=
    [(0, 1), (0, 0), (1, 0), (2, 0), (2, 1), (4, 1), (4, 0), (3, 0), (3, 1), (1, 1)]
  let capR : List (ℕ × Fin 2) := [(6, 1), (6, 0), (5, 0), (5, 1)]
  let p2rev : ℕ → List (ℕ × Fin 2) := fun b =>
    [(b + 5, 1), (b + 5, 0), (b + 4, 0), (b + 3, 0), (b + 3, 1), (b + 1, 1)]
  let p1fwd : ℕ → List (ℕ × Fin 2) := fun b =>
    [(b, 1), (b, 0), (b + 1, 0), (b + 2, 0), (b + 2, 1), (b + 4, 1)]
  let midBack : List (ℕ × Fin 2) :=
    ((List.range (t - 1)).reverse.map (fun j => p2rev (7 + 6 * j))).flatten
  let midFwd : List (ℕ × Fin 2) :=
    ((List.range (t - 1)).map (fun j => p1fwd (7 + 6 * j))).flatten
  let raw : List (ℕ × Fin 2) := capL ++ midBack ++ capR ++ midFwd
  let l : List (ZMod m × Fin 2) := raw.map (toZModVert m)
  -- Helper adjacency shortcuts on Nat-cast coordinates
  have hout_p : ∀ k : ℕ, (GP2 m).Adj (toZModVert m (k, 0)) (toZModVert m (k + 1, 0)) := fun k => by
    simpa [toZModVert, Nat.cast_add] using gp2_adj_outer hm (k : ZMod m)
  have hout_m : ∀ k : ℕ, (GP2 m).Adj (toZModVert m (k + 1, 0)) (toZModVert m (k, 0)) :=
    fun k => (hout_p k).symm
  have hinn_p : ∀ k : ℕ, (GP2 m).Adj (toZModVert m (k, 1)) (toZModVert m (k + 2, 1)) := fun k => by
    simpa [toZModVert, Nat.cast_add] using gp2_adj_inner hm (k : ZMod m)
  have hinn_m : ∀ k : ℕ, (GP2 m).Adj (toZModVert m (k + 2, 1)) (toZModVert m (k, 1)) :=
    fun k => (hinn_p k).symm
  have hsp01 : ∀ k : ℕ, (GP2 m).Adj (toZModVert m (k, 0)) (toZModVert m (k, 1)) :=
    fun k => gp2_adj_spoke (k : ZMod m)
  have hsp10 : ∀ k : ℕ, (GP2 m).Adj (toZModVert m (k, 1)) (toZModVert m (k, 0)) :=
    fun k => (gp2_adj_spoke (k : ZMod m)).symm
  have hcapL_ch : (capL.map (toZModVert m)).IsChain (GP2 m).Adj := by
    simp only [capL, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton]
    exact ⟨hsp10 0, hout_p 0, hout_p 1, hsp01 2, hinn_p 2, hsp10 4, hout_m 3, hsp01 3, hinn_m 1, trivial⟩
  have hcapR_ch : (capR.map (toZModVert m)).IsChain (GP2 m).Adj := by
    simp only [capR, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton]
    exact ⟨hsp10 6, hout_m 5, hsp01 5, trivial⟩
  have hp2_ch : ∀ b : ℕ, ((p2rev b).map (toZModVert m)).IsChain (GP2 m).Adj := by
    intro b
    simp only [p2rev, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton]
    exact ⟨hsp10 (b + 5), hout_m (b + 4), hout_m (b + 3), hsp01 (b + 3), hinn_m (b + 1), trivial⟩
  have hp1_ch : ∀ b : ℕ, ((p1fwd b).map (toZModVert m)).IsChain (GP2 m).Adj := by
    intro b
    simp only [p1fwd, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton]
    exact ⟨hsp10 b, hout_p b, hout_p (b + 1), hsp01 (b + 2), hinn_p (b + 2), trivial⟩
  -- Prove chain + endpoints for midFwd (for any n) and midBack (for any n)
  have hmidFwd_spec : ∀ n : ℕ, 0 < n →
      let M := (((List.range n).map (fun j => p1fwd (7 + 6 * j))).flatten).map (toZModVert m)
      M.IsChain (GP2 m).Adj ∧
      M.head? = some (toZModVert m (7, 1)) ∧
      M.getLast? = some (toZModVert m (6 * n + 5, 1)) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      cases n with
      | zero =>
        refine ⟨by simpa using hp1_ch 7, by simp [p1fwd], by simp [p1fwd]⟩
      | succ k =>
        obtain ⟨hc, hh, ht⟩ := ih (by omega)
        have hfl : (((List.range (k + 2)).map (fun j => p1fwd (7 + 6 * j))).flatten).map (toZModVert m) =
            (((List.range (k + 1)).map (fun j => p1fwd (7 + 6 * j))).flatten).map (toZModVert m) ++
              (p1fwd (7 + 6 * (k + 1))).map (toZModVert m) := by
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, List.map_append]
        rw [hfl]
        have hne_hd : (p1fwd (7 + 6 * (k + 1))).map (toZModVert m) ≠ [] := by simp [p1fwd]
        have hadj : (GP2 m).Adj (toZModVert m (6 * (k + 1) + 5, 1))
            (toZModVert m (7 + 6 * (k + 1), 1)) := by
          have : 6 * (k + 1) + 5 + 2 = 7 + 6 * (k + 1) := by omega
          simpa [this] using hinn_p (6 * (k + 1) + 5)
        refine ⟨chain_append_of_adj hc (hp1_ch _) ht (by simp [p1fwd]) hadj, ?_, ?_⟩
        · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hh), hh]
        · rw [List.getLast?_append_of_ne_nil _ hne_hd]
          have : 7 + 6 * (k + 1) + 4 = 6 * (k + 2) + 5 := by omega
          simp [p1fwd, this]
  have hmidBack_spec : ∀ n : ℕ, 0 < n →
      let M := (((List.range n).reverse.map (fun j => p2rev (7 + 6 * j))).flatten).map (toZModVert m)
      M.IsChain (GP2 m).Adj ∧
      M.head? = some (toZModVert m (6 * n + 6, 1)) ∧
      M.getLast? = some (toZModVert m (8, 1)) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      cases n with
      | zero =>
        refine ⟨by simpa using hp2_ch 7, by simp [p2rev], by simp [p2rev]⟩
      | succ k =>
        obtain ⟨hc, hh, ht⟩ := ih (by omega)
        have hfl : (((List.range (k + 2)).reverse.map (fun j => p2rev (7 + 6 * j))).flatten).map (toZModVert m) =
            (p2rev (7 + 6 * (k + 1))).map (toZModVert m) ++
              (((List.range (k + 1)).reverse.map (fun j => p2rev (7 + 6 * j))).flatten).map (toZModVert m) := by
          rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append,
            List.map_singleton, List.flatten_append, List.flatten_singleton, List.map_append]
        rw [hfl]
        have htop_lt : ((p2rev (7 + 6 * (k + 1))).map (toZModVert m)).getLast? =
            some (toZModVert m (7 + 6 * (k + 1) + 1, 1)) := by simp [p2rev]
        have hadj : (GP2 m).Adj (toZModVert m (7 + 6 * (k + 1) + 1, 1))
            (toZModVert m (6 * (k + 1) + 6, 1)) := by
          have : 6 * (k + 1) + 6 + 2 = 7 + 6 * (k + 1) + 1 := by omega
          simpa [this] using hinn_m (6 * (k + 1) + 6)
        refine ⟨chain_append_of_adj (hp2_ch _) hc htop_lt hh hadj, ?_, ?_⟩
        · have htop_hd : ((p2rev (7 + 6 * (k + 1))).map (toZModVert m)).head? =
              some (toZModVert m (6 * (k + 2) + 6, 1)) := by
            have : 7 + 6 * (k + 1) + 5 = 6 * (k + 2) + 6 := by omega
            simp [p2rev, this]
          rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some htop_hd), htop_hd]
        · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some ht), ht]
  -- Assemble chain, head, last, closing edge (case t = 1 vs t ≥ 2)
  have hl_eq : l = capL.map (toZModVert m) ++ midBack.map (toZModVert m) ++
      capR.map (toZModVert m) ++ midFwd.map (toZModVert m) := by simp [l, raw]
  have hcapL_hd : (capL.map (toZModVert m)).head? = some (0, 1) := by simp [capL, toZModVert]
  have hcapL_lt : (capL.map (toZModVert m)).getLast? = some (1, 1) := by simp [capL, toZModVert]
  have hcapR_hd : (capR.map (toZModVert m)).head? = some (toZModVert m (6, 1)) := by simp [capR]
  have hcapR_lt : (capR.map (toZModVert m)).getLast? = some (toZModVert m (5, 1)) := by simp [capR]
  have hl_ch_and_close : l.IsChain (GP2 m).Adj ∧ l.head? = some (0, 1) ∧
      ∃ vlast, l.getLast? = some vlast ∧ (GP2 m).Adj vlast (0, 1) := by
    by_cases ht_eq : t = 1
    · have hm_eq : m = 7 := by omega
      have hmb_nil : midBack = [] := by simp [midBack, ht_eq]
      have hmf_nil : midFwd = [] := by simp [midFwd, ht_eq]
      have hl_simple : l = capL.map (toZModVert m) ++ capR.map (toZModVert m) := by
        simp [hl_eq, hmb_nil, hmf_nil]
      have h16 : (GP2 m).Adj (1, 1) (toZModVert m (6, 1)) := by
        have hcast : ((6 : ℕ) : ZMod m) + 2 = 1 := by subst hm_eq; decide
        dsimp only [toZModVert]
        rw [← hcast]
        exact (gp2_adj_inner hm ((6 : ℕ) : ZMod m)).symm
      have h50 : (GP2 m).Adj (toZModVert m (5, 1)) (0, 1) := by
        have hcast : ((5 : ℕ) : ZMod m) + 2 = 0 := by subst hm_eq; decide
        dsimp only [toZModVert]
        rw [← hcast]
        exact gp2_adj_inner hm ((5 : ℕ) : ZMod m)
      rw [hl_simple]
      refine ⟨chain_append_of_adj hcapL_ch hcapR_ch hcapL_lt hcapR_hd h16, ?_, _, ?_, h50⟩
      · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hcapL_hd), hcapL_hd]
      · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hcapR_lt), hcapR_lt]
    · have ht2 : 0 < t - 1 := by omega
      obtain ⟨hB_ch, hB_hd, hB_lt⟩ := hmidBack_spec (t - 1) ht2
      obtain ⟨hF_ch, hF_hd, hF_lt⟩ := hmidFwd_spec (t - 1) ht2
      have h1_top : (GP2 m).Adj (1, 1) (toZModVert m (6 * (t - 1) + 6, 1)) := by
        have hadd : (6 * (t - 1) + 6) + 2 = m + 1 := by omega
        have hcast : ((6 * (t - 1) + 6 : ℕ) : ZMod m) + 2 = 1 := by
          have h1 := congrArg (Nat.cast : ℕ → ZMod m) hadd
          simpa [Nat.cast_add, ZMod.natCast_self] using h1
        dsimp only [toZModVert]
        rw [← hcast]
        exact (gp2_adj_inner hm ((6 * (t - 1) + 6 : ℕ) : ZMod m)).symm
      have h8_6 : (GP2 m).Adj (toZModVert m (8, 1)) (toZModVert m (6, 1)) := hinn_m 6
      have h5_7 : (GP2 m).Adj (toZModVert m (5, 1)) (toZModVert m (7, 1)) := hinn_p 5
      have htop_0 : (GP2 m).Adj (toZModVert m (6 * (t - 1) + 5, 1)) (0, 1) := by
        have hadd : (6 * (t - 1) + 5) + 2 = m := by omega
        have hcast : ((6 * (t - 1) + 5 : ℕ) : ZMod m) + 2 = 0 := by
          have h1 := congrArg (Nat.cast : ℕ → ZMod m) hadd
          simpa [Nat.cast_add, ZMod.natCast_self] using h1
        dsimp only [toZModVert]
        rw [← hcast]
        exact gp2_adj_inner hm ((6 * (t - 1) + 5 : ℕ) : ZMod m)
      have hc12 := chain_append_of_adj hcapL_ch hB_ch hcapL_lt hB_hd h1_top
      have ht12 : (capL.map (toZModVert m) ++ midBack.map (toZModVert m)).getLast? =
          some (toZModVert m (8, 1)) := by
        rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hB_lt), hB_lt]
      have hc123 := chain_append_of_adj hc12 hcapR_ch ht12 hcapR_hd h8_6
      have ht123 : (capL.map (toZModVert m) ++ midBack.map (toZModVert m) ++
          capR.map (toZModVert m)).getLast? = some (toZModVert m (5, 1)) := by
        rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hcapR_lt), hcapR_lt]
      rw [hl_eq]
      refine ⟨chain_append_of_adj hc123 hF_ch ht123 hF_hd h5_7, ?_, _, ?_, htop_0⟩
      · have h1 : (capL.map (toZModVert m) ++ midBack.map (toZModVert m)).head? = some (0, 1) := by
          rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hcapL_hd), hcapL_hd]
        have h2 : (capL.map (toZModVert m) ++ midBack.map (toZModVert m) ++
            capR.map (toZModVert m)).head? = some (0, 1) := by
          rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some h1), h1]
        rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some h2), h2]
      · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hF_lt), hF_lt]
  -- Length of l is 2 * m
  have hlen_p2 : ∀ n : ℕ, (((List.range n).reverse.map (fun j => p2rev (7 + 6 * j))).flatten).length = 6 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append,
        List.map_singleton, List.flatten_append, List.flatten_singleton, List.length_append, ih]
      simp [p2rev]; omega
  have hlen_p1 : ∀ n : ℕ, (((List.range n).map (fun j => p1fwd (7 + 6 * j))).flatten).length = 6 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, List.length_append, ih]
      simp [p1fwd]; omega
  have hl_len : l.length = 2 * m := by
    simp only [l, raw, List.length_map, List.length_append]
    have h1 : capL.length = 10 := rfl
    have h2 : capR.length = 4 := rfl
    have h3 : midBack.length = 6 * (t - 1) := hlen_p2 (t - 1)
    have h4 : midFwd.length = 6 * (t - 1) := hlen_p1 (t - 1)
    omega
  -- Every vertex (x, s) ∈ ZMod m × Fin 2 is in l
  have hall : ∀ w : ZMod m × Fin 2, w ∈ l := by
    rintro ⟨x, s⟩
    have hxlt : x.val < m := ZMod.val_lt x
    have hxcast : ((x.val : ℕ) : ZMod m) = x := ZMod.natCast_zmod_val x
    suffices hraw : (x.val, s) ∈ raw by
      exact List.mem_map.mpr ⟨(x.val, s), hraw, by simp [toZModVert, hxcast]⟩
    by_cases hx7 : x.val < 7
    · interval_cases hxv : x.val <;> fin_cases s <;>
        simp [raw, capL, capR]
    · let j : ℕ := (x.val - 7) / 6
      let r : ℕ := (x.val - 7) % 6
      have hj_lt : j < t - 1 := by omega
      have hxeq : x.val = (7 + 6 * j) + r := by omega
      have hmem_back : ∀ v ∈ p2rev (7 + 6 * j), v ∈ raw := fun v hv =>
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatten.mpr ⟨p2rev (7 + 6 * j),
            List.mem_map.mpr ⟨j, List.mem_reverse.mpr (List.mem_range.mpr hj_lt), rfl⟩, hv⟩)))
      have hmem_fwd : ∀ v ∈ p1fwd (7 + 6 * j), v ∈ raw := fun v hv =>
        List.mem_append_right _
          (List.mem_flatten.mpr ⟨p1fwd (7 + 6 * j),
            List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt, rfl⟩, hv⟩)
      have hr6 : r < 6 := Nat.mod_lt _ (by omega)
      rw [hxeq]
      interval_cases r <;> fin_cases s
      · exact hmem_fwd _ (by simp [p1fwd])
      · exact hmem_fwd _ (by simp [p1fwd])
      · exact hmem_fwd _ (by simp [p1fwd])
      · exact hmem_back _ (by simp [p2rev])
      · exact hmem_fwd _ (by simp [p1fwd])
      · exact hmem_fwd _ (by simp [p1fwd])
      · exact hmem_back _ (by simp [p2rev])
      · exact hmem_back _ (by simp [p2rev])
      · exact hmem_back _ (by simp [p2rev])
      · exact hmem_fwd _ (by simp [p1fwd])
      · exact hmem_back _ (by simp [p2rev])
      · exact hmem_back _ (by simp [p2rev])
  have hl_nd : l.Nodup := by
    have hcard_eq : l.length = Fintype.card (ZMod m × Fin 2) := by
      rw [hl_len, Fintype.card_prod, ZMod.card, Fintype.card_fin, mul_comm]
    have hsub : Finset.univ ⊆ l.toFinset := fun w _ => List.mem_toFinset.mpr (hall w)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, ← hcard_eq] at hle
    exact nodup_of_card_le hle
  obtain ⟨hl_ch, hl_hd, vlast, hl_lt, hclose⟩ := hl_ch_and_close
  have hcard3 : 3 ≤ Fintype.card (ZMod m × Fin 2) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]; omega
  exact hamiltonianCycle_of_chain hl_ch hl_nd hl_hd hl_lt hclose hall hcard3

/-- Every generalized Petersen graph `GP2 m` with `m ≥ 3` and `m % 6 ≠ 5` is Hamiltonian. -/
theorem gp2_hamiltonian_of_mod_six_ne_five {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hmod : m % 6 ≠ 5) :
    ∃ (a : ZMod m × Fin 2) (p : (GP2 m).Walk a a), p.IsHamiltonianCycle := by
  by_cases hev : m % 2 = 0
  · exact gp2_hamiltonian_even (by omega) hev
  · have h13 : m % 6 = 1 ∨ m % 6 = 3 := by omega
    rcases h13 with h1 | h3
    · exact gp2_hamiltonian_one_mod_six hm h1
    · exact gp2_hamiltonian_three_mod_six h3

end GP2Hamiltonian

/-! ### Part 3: Lifting `GP2 m` into bicirculants and `GP2` degree / isomorphism classification -/

section GP2Lifting

private lemma gp2_embed_hamiltonian {m : ℕ} [NeZero m]
    (G : SimpleGraph (ZMod m × Fin 2)) (hm : 3 ≤ m) (hmod : m % 6 ≠ 5)
    (e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2))
    (he : ∀ u v, (GP2 m).Adj u v → G.Adj (e u) (e v)) :
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨a, p, hp⟩ := gp2_hamiltonian_of_mod_six_ne_five hm hmod
  -- Transfer via spanning subgraph `H = GP2.map e.toEmbedding` ≤ G
  let H : SimpleGraph (ZMod m × Fin 2) := (GP2 m).comap e.symm
  have hle : H ≤ G := by
    intro u v huv
    have := he (e.symm u) (e.symm v) huv
    simpa using this
  let iso : GP2 m ≃g H :=
    { toEquiv := e
      map_rel_iff' := by intro u v; simp [H] }
  let q : H.Walk (e a) (e a) := p.map iso.toHom
  have hq : q.IsHamiltonianCycle := by
    rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq] at hp ⊢
    refine ⟨?_, by simpa [q] using hp.2⟩
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length] at hp ⊢
    refine ⟨?_, by simpa [q] using hp.1.2⟩
    have hnd : p.tail.support.Nodup := hp.1.1.support_nodup
    have hsup : q.tail.support = p.tail.support.map e := by
      cases p with
      | nil => simp [q]
      | cons h w => simp [q, SimpleGraph.Walk.support_map, iso]
    exact SimpleGraph.Walk.IsPath.mk' (hsup ▸ hnd.map e.injective)
  exact hamiltonianCycle_mono hle ⟨e a, q, hq⟩

private lemma hamiltonianCycle_of_gp2_rim {m : ℕ} [NeZero m]
    (G : SimpleGraph (ZMod m × Fin 2))
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    (hm : 3 ≤ m) (hmod : m % 6 ≠ 5) {r c : ZMod m} (hr : IsUnit r)
    (hc : G.Adj (0, 0) (c, 1))
    (hrim : (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1)) ∨
            (G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1))) :
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨u, hu⟩ := hr
  rcases hrim with ⟨hr0, h2r1⟩ | ⟨h2r0, hr1⟩
  · let e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2) :=
      { toFun := fun v => if v.2 = 0 then (v.1 * r, 0) else (v.1 * r + c, 1)
        invFun := fun v => if v.2 = 0 then (v.1 * (↑u⁻¹ : ZMod m), 0) else ((v.1 - c) * (↑u⁻¹ : ZMod m), 1)
        left_inv := by
          rintro ⟨x, i⟩
          fin_cases i <;> simp [← hu, mul_assoc]
        right_inv := by
          rintro ⟨x, i⟩
          fin_cases i <;> simp [← hu, mul_assoc] }
    refine gp2_embed_hamiltonian G hm hmod e (fun a b hab => ?_)
    rw [GP2, SimpleGraph.fromRel_adj] at hab
    have hstep : ∀ x y : ZMod m × Fin 2,
        ((x.2 = 0 ∧ y.2 = 0 ∧ y.1 = x.1 + 1) ∨
         (x.2 = 0 ∧ y.2 = 1 ∧ y.1 = x.1) ∨
         (x.2 = 1 ∧ y.2 = 1 ∧ y.1 = x.1 + 2)) → G.Adj (e x) (e y) := by
      rintro ⟨x, ix⟩ ⟨y, iy⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (r, 0) hr0
        have heq : (x + 1) * r = r + x * r := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (c, 1) hc
        have heq : x * r + c = c + x * r := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r + c) (0, 1) (2 * r, 1) h2r1
        have heq : (x + 2) * r + c = 2 * r + (x * r + c) := by ring
        simpa [e, heq] using hsh
    rcases hab.2 with h | h
    · exact hstep a b h
    · exact (hstep b a h).symm
  · -- Orbit-swapped embedding: outer of GP2 maps to orbit 1, inner of GP2 maps to orbit 0!
    let e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2) :=
      { toFun := fun v => if v.2 = 0 then (v.1 * r + c, 1) else (v.1 * r, 0)
        invFun := fun v => if v.2 = 0 then (v.1 * (↑u⁻¹ : ZMod m), 1) else ((v.1 - c) * (↑u⁻¹ : ZMod m), 0)
        left_inv := by
          rintro ⟨x, i⟩
          fin_cases i <;> simp [← hu, mul_assoc]
        right_inv := by
          rintro ⟨x, i⟩
          fin_cases i <;> simp [← hu, mul_assoc] }
    refine gp2_embed_hamiltonian G hm hmod e (fun a b hab => ?_)
    rw [GP2, SimpleGraph.fromRel_adj] at hab
    have hstep : ∀ x y : ZMod m × Fin 2,
        ((x.2 = 0 ∧ y.2 = 0 ∧ y.1 = x.1 + 1) ∨
         (x.2 = 0 ∧ y.2 = 1 ∧ y.1 = x.1) ∨
         (x.2 = 1 ∧ y.2 = 1 ∧ y.1 = x.1 + 2)) → G.Adj (e x) (e y) := by
      rintro ⟨x, ix⟩ ⟨y, iy⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r + c) (0, 1) (r, 1) hr1
        have heq : (x + 1) * r + c = r + (x * r + c) := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (c, 1) hc
        have heq : x * r + c = c + x * r := by ring
        exact (by simpa [e, heq] using hsh : G.Adj (x * r, 0) (x * r + c, 1)).symm
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (2 * r, 0) h2r0
        have heq : (x + 2) * r = 2 * r + x * r := by ring
        simpa [e, heq] using hsh
    rcases hab.2 with h | h
    · exact hstep a b h
    · exact (hstep b a h).symm

/-- Every vertex of `GP2 m'` has degree at most `3`. -/
private lemma gp2_neighborSet_ncard_le_three (m' : ℕ) [NeZero m'] (v : ZMod m' × Fin 2) :
    ((GP2 m').neighborSet v).ncard ≤ 3 := by
  rcases v with ⟨x, i⟩
  fin_cases i
  · have hsub : (GP2 m').neighborSet (x, 0) ⊆ {(x + 1, 0), (x - 1, 0), (x, 1)} := by
      intro w hw
      rw [SimpleGraph.mem_neighborSet, GP2, SimpleGraph.fromRel_adj] at hw
      rcases w with ⟨y, j⟩
      rcases hw.2 with (⟨_, h2, h3⟩ | ⟨_, h2, h3⟩ | ⟨h1, _, _⟩) | (⟨h1, _, h3⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩)
      · subst h2 h3; simp
      · subst h2 h3; simp
      · simp at h1
      · have hy : y = x - 1 := by linear_combination -h3
        have hj : j = 0 := by simpa using h1
        subst hy; simp [hj]
      · simp at h2
      · simp at h2
    calc ((GP2 m').neighborSet (x, 0)).ncard
        ≤ ({(x + 1, 0), (x - 1, 0), (x, 1)} : Set (ZMod m' × Fin 2)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 3 := by
          calc ({(x + 1, 0), (x - 1, 0), (x, 1)} : Set (ZMod m' × Fin 2)).ncard
              ≤ ({(x - 1, 0), (x, 1)} : Set (ZMod m' × Fin 2)).ncard + 1 := Set.ncard_insert_le _ _
            _ ≤ ({(x, 1)} : Set (ZMod m' × Fin 2)).ncard + 1 + 1 :=
                Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
            _ = 3 := by simp
  · have hsub : (GP2 m').neighborSet (x, 1) ⊆ {(x + 2, 1), (x - 2, 1), (x, 0)} := by
      intro w hw
      rw [SimpleGraph.mem_neighborSet, GP2, SimpleGraph.fromRel_adj] at hw
      rcases w with ⟨y, j⟩
      rcases hw.2 with (⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, h3⟩) | (⟨_, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩)
      · simp at h1
      · simp at h1
      · subst h2 h3; simp
      · simp at h2
      · have hj : j = 0 := by simpa using h1
        subst h3; simp [hj]
      · have hy : y = x - 2 := by linear_combination -h3
        have hj : j = 1 := by simpa using h1
        subst hy; simp [hj]
    calc ((GP2 m').neighborSet (x, 1)).ncard
        ≤ ({(x + 2, 1), (x - 2, 1), (x, 0)} : Set (ZMod m' × Fin 2)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 3 := by
          calc ({(x + 2, 1), (x - 2, 1), (x, 0)} : Set (ZMod m' × Fin 2)).ncard
              ≤ ({(x - 2, 1), (x, 0)} : Set (ZMod m' × Fin 2)).ncard + 1 := Set.ncard_insert_le _ _
            _ ≤ ({(x, 0)} : Set (ZMod m' × Fin 2)).ncard + 1 + 1 :=
                Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
            _ = 3 := by simp

/-- No `d`-regular graph with `4 ≤ d` is isomorphic to any `GP2 m'`. -/
theorem not_iso_gp2_of_four_le_reg {m d : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hreg : ∀ v, (G.neighborSet v).ncard = d) (hd : 4 ≤ d) :
    ¬ (∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧ Nonempty (G ≃g GP2 m')) := by
  rintro ⟨m', _, _, ⟨iso⟩⟩
  have h3 := gp2_neighborSet_ncard_le_three m' (iso (0, 0))
  have himg : iso '' G.neighborSet (0, 0) = (GP2 m').neighborSet (iso (0, 0)) := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact iso.map_rel_iff.mpr hu
    · intro hw
      refine ⟨iso.symm w, ?_, iso.apply_symm_apply w⟩
      exact iso.map_rel_iff.mp (by simpa using hw)
  have heq : (G.neighborSet (0, 0)).ncard = ((GP2 m').neighborSet (iso (0, 0))).ncard := by
    rw [← himg, Set.ncard_image_of_injective _ iso.injective]
  rw [hreg (0, 0)] at heq
  omega

/-- Every 3-regular single-spoke bicirculant on `ZMod m × Fin 2` with `m % 6 = 5` and a unit `r`
satisfying `(r ∈ R ∧ 2r ∈ T)` or `(2r ∈ R ∧ r ∈ T)` is isomorphic to `GP2 m`. -/
theorem iso_gp2_of_three_regular {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    (hreg : ∀ v, (G.neighborSet v).ncard = 3) (hmod : m % 6 = 5)
    {r c : ZMod m} (hr : IsUnit r) (hc : G.Adj (0, 0) (c, 1))
    (hrim : (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1)) ∨
            (G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1))) :
    Nonempty (G ≃g GP2 m) := by
  have hm5 : 5 ≤ m := by omega
  obtain ⟨u, hu⟩ := hr
  -- First show GP2 m is 3-regular when m ≥ 5!
  have hgp2_deg : ∀ v : ZMod m × Fin 2, ((GP2 m).neighborSet v).ncard = 3 := by
    have h2ne0 : (2 : ZMod m) ≠ 0 := by
      intro h; have hv := congrArg ZMod.val h
      rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) from rfl,
        ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    have h4ne0 : (4 : ZMod m) ≠ 0 := by
      intro h; have hv := congrArg ZMod.val h
      rw [show (4 : ZMod m) = ((4 : ℕ) : ZMod m) from rfl,
        ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    rintro ⟨x, i⟩
    fin_cases i
    · have hle := gp2_neighborSet_ncard_le_three m (x, 0)
      have hsub : ({(x + 1, 0), (x - 1, 0), (x, 1)} : Set (ZMod m × Fin 2)) ⊆
          (GP2 m).neighborSet (x, 0) := by
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rw [SimpleGraph.mem_neighborSet]
        rcases hw with rfl | rfl | rfl
        · exact gp2_adj_outer (by omega) x
        · have hx1 : x - 1 + 1 = x := sub_add_cancel x 1
          have h := (gp2_adj_outer (by omega) (x - 1)).symm
          rwa [hx1] at h
        · exact gp2_adj_spoke x
      have h3 : ({(x + 1, 0), (x - 1, 0), (x, 1)} : Set (ZMod m × Fin 2)).ncard = 3 := by
        refine Set.ncard_eq_three.mpr ⟨(x + 1, 0), (x - 1, 0), (x, 1), ?_, ?_, ?_, rfl⟩
        · intro h; apply h2ne0; have hf := congrArg Prod.fst h; linear_combination hf
        · simp
        · simp
      have hge := Set.ncard_le_ncard hsub (Set.toFinite _)
      dsimp only [Fin.zero_eta]
      omega
    · have hle := gp2_neighborSet_ncard_le_three m (x, 1)
      have hsub : ({(x + 2, 1), (x - 2, 1), (x, 0)} : Set (ZMod m × Fin 2)) ⊆
          (GP2 m).neighborSet (x, 1) := by
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rw [SimpleGraph.mem_neighborSet]
        rcases hw with rfl | rfl | rfl
        · exact gp2_adj_inner (by omega) x
        · have hx2 : x - 2 + 2 = x := sub_add_cancel x 2
          have h := (gp2_adj_inner (by omega) (x - 2)).symm
          rwa [hx2] at h
        · exact (gp2_adj_spoke x).symm
      have h3 : ({(x + 2, 1), (x - 2, 1), (x, 0)} : Set (ZMod m × Fin 2)).ncard = 3 := by
        refine Set.ncard_eq_three.mpr ⟨(x + 2, 1), (x - 2, 1), (x, 0), ?_, ?_, ?_, rfl⟩
        · intro h; apply h4ne0; have hf := congrArg Prod.fst h; linear_combination hf
        · simp
        · simp
      have hge := Set.ncard_le_ncard hsub (Set.toFinite _)
      dsimp only [Fin.mk_one]
      omega
  -- Any bijection e : GP2 m → G that preserves edges between two 3-regular finite graphs is an iso!
  have iso_of_embed : ∀ (e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2)),
      (∀ a b, (GP2 m).Adj a b → G.Adj (e a) (e b)) → Nonempty (G ≃g GP2 m) := by
    intro e he
    have hiff : ∀ a b, (GP2 m).Adj a b ↔ G.Adj (e a) (e b) := by
      intro a b
      refine ⟨he a b, fun hab => ?_⟩
      have hsub : e '' (GP2 m).neighborSet a ⊆ G.neighborSet (e a) := by
        rintro _ ⟨w, hw, rfl⟩
        exact he a w hw
      have heq_card : (e '' (GP2 m).neighborSet a).ncard = (G.neighborSet (e a)).ncard := by
        rw [Set.ncard_image_of_injective _ e.injective, hgp2_deg a, hreg (e a)]
      have heq_set : e '' (GP2 m).neighborSet a = G.neighborSet (e a) :=
        Set.eq_of_subset_of_ncard_le hsub (le_of_eq heq_card.symm) (Set.toFinite _)
      have hmem : e b ∈ e '' (GP2 m).neighborSet a := heq_set.symm ▸ hab
      obtain ⟨w, hw, hwe⟩ := hmem
      have hwb : w = b := e.injective hwe
      exact hwb ▸ hw
    exact ⟨{ toEquiv := e.symm
             map_rel_iff' := by
               intro x y
               simpa using hiff (e.symm x) (e.symm y) }⟩
  rcases hrim with ⟨hr0, h2r1⟩ | ⟨h2r0, hr1⟩
  · let e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2) :=
      { toFun := fun v => if v.2 = 0 then (v.1 * r, 0) else (v.1 * r + c, 1)
        invFun := fun v => if v.2 = 0 then (v.1 * (↑u⁻¹ : ZMod m), 0) else ((v.1 - c) * (↑u⁻¹ : ZMod m), 1)
        left_inv := by rintro ⟨x, i⟩; fin_cases i <;> simp [← hu, mul_assoc]
        right_inv := by rintro ⟨x, i⟩; fin_cases i <;> simp [← hu, mul_assoc] }
    refine iso_of_embed e (fun a b hab => ?_)
    rw [GP2, SimpleGraph.fromRel_adj] at hab
    have hstep : ∀ x y : ZMod m × Fin 2,
        ((x.2 = 0 ∧ y.2 = 0 ∧ y.1 = x.1 + 1) ∨
         (x.2 = 0 ∧ y.2 = 1 ∧ y.1 = x.1) ∨
         (x.2 = 1 ∧ y.2 = 1 ∧ y.1 = x.1 + 2)) → G.Adj (e x) (e y) := by
      rintro ⟨x, ix⟩ ⟨y, iy⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (r, 0) hr0
        have heq : (x + 1) * r = r + x * r := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (c, 1) hc
        have heq : x * r + c = c + x * r := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r + c) (0, 1) (2 * r, 1) h2r1
        have heq : (x + 2) * r + c = 2 * r + (x * r + c) := by ring
        simpa [e, heq] using hsh
    rcases hab.2 with h | h
    · exact hstep a b h
    · exact (hstep b a h).symm
  · let e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2) :=
      { toFun := fun v => if v.2 = 0 then (v.1 * r + c, 1) else (v.1 * r, 0)
        invFun := fun v => if v.2 = 0 then (v.1 * (↑u⁻¹ : ZMod m), 1) else ((v.1 - c) * (↑u⁻¹ : ZMod m), 0)
        left_inv := by rintro ⟨x, i⟩; fin_cases i <;> simp [← hu, mul_assoc]
        right_inv := by rintro ⟨x, i⟩; fin_cases i <;> simp [← hu, mul_assoc] }
    refine iso_of_embed e (fun a b hab => ?_)
    rw [GP2, SimpleGraph.fromRel_adj] at hab
    have hstep : ∀ x y : ZMod m × Fin 2,
        ((x.2 = 0 ∧ y.2 = 0 ∧ y.1 = x.1 + 1) ∨
         (x.2 = 0 ∧ y.2 = 1 ∧ y.1 = x.1) ∨
         (x.2 = 1 ∧ y.2 = 1 ∧ y.1 = x.1 + 2)) → G.Adj (e x) (e y) := by
      rintro ⟨x, ix⟩ ⟨y, iy⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r + c) (0, 1) (r, 1) hr1
        have heq : (x + 1) * r + c = r + (x * r + c) := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (c, 1) hc
        have heq : x * r + c = c + x * r := by ring
        exact (by simpa [e, heq] using hsh : G.Adj (x * r, 0) (x * r + c, 1)).symm
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (2 * r, 0) h2r0
        have heq : (x + 2) * r = 2 * r + x * r := by ring
        simpa [e, heq] using hsh
    rcases hab.2 with h | h
    · exact hstep a b h
    · exact (hstep b a h).symm

end GP2Lifting

/-! ### Part 4: Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_arxiv_2504_16205_R1.H1 := by
  intro h1 h2 m _ G d hinv hreg hd hconn hGP hs1
  have hm3 : 3 ≤ m := three_le_of_single_spoke_three_le_reg hreg hd hs1
  obtain ⟨c, hc_iff⟩ := hs1
  have hc : G.Adj (0, 0) (c, 1) := (hc_iff c).mpr rfl
  -- Discharge any common unit rim step immediately
  by_cases hrim : ∃ r : ZMod m, IsUnit r ∧ G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (r, 1)
  · obtain ⟨r, hr, hr0, hr1⟩ := hrim
    exact hamiltonianCycle_of_common_unit_rim G hinv (by omega) hr hr0 hr1 hc
  · push Not at hrim
    have hno_common : ∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (r, 1)) :=
      fun r hr ⟨h0, h1⟩ => hrim r hr h0 h1
    -- Split by valence: d = 3 vs d ≥ 4
    by_cases hd3 : d = 3
    · subst hd3
      by_cases hgp1 : ∃ r : ZMod m, IsUnit r ∧ G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1)
      · obtain ⟨r, hr, hr0, h2r1⟩ := hgp1
        by_cases hmod : m % 6 = 5
        · exact absurd ⟨m, inferInstance, hmod,
            iso_gp2_of_three_regular hinv hreg hmod hr hc (Or.inl ⟨hr0, h2r1⟩)⟩ hGP
        · exact hamiltonianCycle_of_gp2_rim G hinv hm3 hmod hr hc (Or.inl ⟨hr0, h2r1⟩)
      · push Not at hgp1
        by_cases hgp2 : ∃ r : ZMod m, IsUnit r ∧ G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1)
        · obtain ⟨r, hr, h2r0, hr1⟩ := hgp2
          by_cases hmod : m % 6 = 5
          · exact absurd ⟨m, inferInstance, hmod,
              iso_gp2_of_three_regular hinv hreg hmod hr hc (Or.inr ⟨h2r0, hr1⟩)⟩ hGP
          · exact hamiltonianCycle_of_gp2_rim G hinv hm3 hmod hr hc (Or.inr ⟨h2r0, hr1⟩)
        · push Not at hgp2
          exact h1 m G hinv hreg hconn ⟨c, hc_iff⟩ hno_common
            (fun r hr ⟨h0, h1⟩ => hgp1 r hr h0 h1)
            (fun r hr ⟨h0, h1⟩ => hgp2 r hr h0 h1)
    · have hd4 : 4 ≤ d := by omega
      by_cases hgp1 : m % 6 ≠ 5 ∧ ∃ r : ZMod m, IsUnit r ∧ G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1)
      · obtain ⟨hmod, r, hr, hr0, h2r1⟩ := hgp1
        exact hamiltonianCycle_of_gp2_rim G hinv hm3 hmod hr hc (Or.inl ⟨hr0, h2r1⟩)
      · by_cases hgp2 : m % 6 ≠ 5 ∧ ∃ r : ZMod m, IsUnit r ∧ G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1)
        · obtain ⟨hmod, r, hr, h2r0, hr1⟩ := hgp2
          exact hamiltonianCycle_of_gp2_rim G hinv hm3 hmod hr hc (Or.inr ⟨h2r0, hr1⟩)
        · exact h2 m G d hinv hreg hd4 hconn ⟨c, hc_iff⟩ hno_common
            (fun hmod r hr ⟨h0, h1⟩ => hgp1 ⟨hmod, r, hr, h0, h1⟩)
            (fun hmod r hr ⟨h0, h1⟩ => hgp2 ⟨hmod, r, hr, h0, h1⟩)

end OMA.R_arxiv_2504_16205_R1_H1_R1
