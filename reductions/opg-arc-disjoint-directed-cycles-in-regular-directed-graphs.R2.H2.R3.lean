import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2

/-!
# Arc-disjoint directed cycles in regular digraphs: the case `k = 2`

Parent leaf `R2.H2`: every `k`-diregular loopless digraph with `k ≥ 2` has `(k + 1).choose 2`
arc-disjoint directed cycles.

This file proves the first case `k = 2` completely, where three arc-disjoint cycles are needed.

* **Short cycle.** Some directed cycle `C₁` is not Hamiltonian. Take any directed cycle. If it is
  Hamiltonian, follow it from `v = c 0`. The second out-neighbour `b ≠ c 1` of `v` is some
  `c j` with `2 ≤ j`. Then `v → c j → c (j+1) → ⋯ → c (n-1) → v` is a shorter directed cycle.
* **Second cycle.** After deleting the arcs of `C₁`, every vertex keeps an out-arc, because a
  cycle uses at most one out-arc at each vertex. So the remaining digraph has a cycle `C₂`.
* **Third cycle.** Delete the arcs of `C₁` and `C₂`. A vertex outside `C₁` still has a free
  out-arc. If `x → y` is free, then `y` has a free out-arc too. Otherwise both out-arcs of `y`
  lie on `C₁` and `C₂`, so `y` is on both cycles. Their in-arcs at `y` are then distinct, and
  they exhaust the two in-arcs of `y`, contradicting the free in-arc `x → y`. Following free arcs
  gives a cycle `C₃`.

The open remainder is split into `H1` (`k = 3`, needing six arc-disjoint cycles) and `H2`
(`k ≥ 4`).
-/

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R3

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

/-- The case `k = 3`: six arc-disjoint directed cycles in a `3`-diregular digraph. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj],
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = 3) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = 3) →
    ∃ (len : Fin ((3 + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- The remaining degrees `k ≥ 4`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

section Basic

private theorem rot_val (m : ℕ) (i : Fin m) : (finRotate m i).val = (i.val + 1) % m := by
  rcases m with _ | n
  · exact i.elim0
  · rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- Following arcs of a relation `R` inside a loopless digraph closes up into a directed cycle
all of whose arcs satisfy `R`. -/
private theorem extract {V : Type} [Fintype V] (G : Digraph V) (loop : ∀ x, ¬ G.Adj x x)
    (R : V → V → Prop) (sub : ∀ x y, R x y → G.Adj x y)
    (start : ∃ x y, R x y) (step : ∀ x y, R x y → ∃ z, R y z) :
    ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧ ∀ p ∈ arcSet c, R p.1 p.2 := by
  let S := {x : V // ∃ y, R x y}
  have nx : ∀ x : S, ∃ y : S, R x.val y.val := by
    intro x
    obtain ⟨y, h⟩ := x.property
    exact ⟨⟨y, step _ _ h⟩, h⟩
  choose f hf using nx
  obtain ⟨x0, hx0⟩ := start
  let v0 : S := ⟨x0, hx0⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∈ Function.periodicPts f := by
    obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] v0)
    have key : ∀ a b : ℕ, a < b → f^[a] v0 = f^[b] v0 → ∃ x, x ∈ Function.periodicPts f := by
      intro a b c h
      refine ⟨f^[a] v0, b - a, by omega, ?_⟩
      show f^[b - a] (f^[a] v0) = f^[a] v0
      rw [← Function.iterate_add_apply, show b - a + a = b by omega, ← h]
    rcases lt_or_gt_of_ne hab with c | c
    · exact key a b c h
    · exact key b a c h.symm
  have pos : 0 < Function.minimalPeriod f x := Function.minimalPeriod_pos_of_mem_periodicPts hx
  have two : 2 ≤ Function.minimalPeriod f x := by
    by_contra c
    have h1 : Function.minimalPeriod f x = 1 := by omega
    have h2 : f x = x := Function.minimalPeriod_eq_one_iff_isFixedPt.1 h1
    have h3 := hf x
    rw [h2] at h3
    exact loop _ (sub _ _ h3)
  have arc : ∀ i : Fin (Function.minimalPeriod f x),
      (f^[(finRotate (Function.minimalPeriod f x) i).val] x) = f (f^[i.val] x) := by
    intro i
    rw [← Function.iterate_succ_apply' f, rot_val, Function.iterate_mod_minimalPeriod_eq]
  refine ⟨Function.minimalPeriod f x, fun i => (f^[i.val] x).val, ⟨two, ?_, ?_⟩, ?_⟩
  · intro i j h
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (Subtype.ext h))
  · intro i
    show G.Adj (f^[i.val] x).val (f^[(finRotate _ i).val] x).val
    rw [arc]
    exact sub _ _ (hf _)
  · rintro p ⟨i, rfl⟩
    show R (f^[i.val] x).val (f^[(finRotate _ i).val] x).val
    rw [arc]
    exact hf _

/-- A directed cycle leaves each vertex along at most one arc. -/
private theorem out_unique {V : Type} {G : Digraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) {x w w' : V} (h : (x, w) ∈ arcSet c) (h' : (x, w') ∈ arcSet c) :
    w = w' := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  simp only [Prod.mk.injEq] at hi hj
  have : i = j := hc.2.1 (hi.1.trans hj.1.symm)
  subst this
  exact hi.2.symm.trans hj.2

/-- A directed cycle enters each vertex along at most one arc. -/
private theorem in_unique {V : Type} {G : Digraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) {x w w' : V} (h : (w, x) ∈ arcSet c) (h' : (w', x) ∈ arcSet c) :
    w = w' := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  simp only [Prod.mk.injEq] at hi hj
  have : i = j := (finRotate m).injective (hc.2.1 (hi.2.trans hj.2.symm))
  subst this
  exact hi.1.symm.trans hj.1

/-- A vertex with an out-arc on a cycle lies on it, and then also has an in-arc on it. -/
private theorem in_of_out {V : Type} {m : ℕ} {c : Fin m → V} {x w : V}
    (h : (x, w) ∈ arcSet c) : ∃ u, (u, x) ∈ arcSet c := by
  obtain ⟨i, hi⟩ := h
  simp only [Prod.mk.injEq] at hi
  refine ⟨c ((finRotate m).symm i), (finRotate m).symm i, ?_⟩
  show (c _, c (finRotate m ((finRotate m).symm i))) = _
  rw [Equiv.apply_symm_apply, hi.1]

/-- An out-neighbourhood of size two minus at most one blocked arc is nonempty. -/
private theorem free_of_two {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (y : V) (hy : (Finset.univ.filter (fun w => G.Adj y w)).card = 2)
    (B : V → Prop) (hB : ∀ w w', B w → B w' → w = w') : ∃ z, G.Adj y z ∧ ¬ B z := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hy
  have ha : G.Adj y a := (Finset.mem_filter.1 (by rw [he]; simp)).2
  have hb : G.Adj y b := (Finset.mem_filter.1 (by rw [he]; simp)).2
  by_cases h : B a
  · exact ⟨b, hb, fun h' => hab (hB _ _ h h')⟩
  · exact ⟨a, ha, h⟩

/-- A cycle of length `m` in `V` has `m ≤ |V|`. -/
private theorem len_le {V : Type} [Fintype V] {G : Digraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) : m ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_injective c hc.2.1

/-- In a loopless digraph with all outdegrees `2`, some directed cycle misses a vertex. -/
private theorem short_cycle {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (loop : ∀ v, ¬ G.Adj v v)
    (out : ∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = 2) :
    ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧ ∃ x, x ∉ Set.range c := by
  obtain ⟨m, c, hc, -⟩ := extract G loop G.Adj (fun _ _ h => h)
    (by
      obtain ⟨v⟩ := (inferInstance : Nonempty V)
      obtain ⟨z, hz, -⟩ := free_of_two G v (out v) (fun _ => False) (fun _ _ h => h.elim)
      exact ⟨v, z, hz⟩)
    (fun _ y _ => by
      obtain ⟨z, hz, -⟩ := free_of_two G y (out y) (fun _ => False) (fun _ _ h => h.elim)
      exact ⟨z, hz⟩)
  by_cases hs : ∃ x, x ∉ Set.range c
  · exact ⟨m, c, hc, hs⟩
  push Not at hs
  have hm2 : 2 ≤ m := hc.1
  let i0 : Fin m := ⟨0, by omega⟩
  -- the second out-neighbour of `c 0`
  obtain ⟨b, hb, hb1⟩ := free_of_two G (c i0) (out (c i0)) (fun z => z = c (finRotate m i0))
    (fun _ _ h h' => h.trans h'.symm)
  obtain ⟨j, rfl⟩ := hs b
  have hj0 : j.val ≠ 0 := by
    intro h
    have : j = i0 := Fin.ext h
    subst this
    exact loop _ hb
  have hj1 : j.val ≠ 1 := by
    intro h
    apply hb1
    congr 1
    apply Fin.ext
    rw [rot_val]
    simp [i0, h, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hjm := j.isLt
  -- the shortcut cycle `c 0 → c j → c (j+1) → ⋯ → c (m-1) → c 0`
  let d : Fin (m - j.val + 1) → V := fun t => c ⟨(j.val + t.val) % m, Nat.mod_lt _ (by omega)⟩
  refine ⟨m - j.val + 1, d, ⟨by omega, ?_, ?_⟩, c ⟨1, by omega⟩, ?_⟩
  · intro s t h
    have := hc.2.1 h
    simp only [Fin.mk.injEq] at this
    have hs := s.isLt
    have ht := t.isLt
    apply Fin.ext
    by_cases hs' : j.val + s.val < m <;> by_cases ht' : j.val + t.val < m
    · rw [Nat.mod_eq_of_lt hs', Nat.mod_eq_of_lt ht'] at this
      omega
    · have e : j.val + t.val = m := by omega
      rw [Nat.mod_eq_of_lt hs', e, Nat.mod_self] at this
      omega
    · have e : j.val + s.val = m := by omega
      rw [Nat.mod_eq_of_lt ht', e, Nat.mod_self] at this
      omega
    · omega
  · intro t
    have ht := t.isLt
    by_cases hlt : t.val + 1 < m - j.val + 1
    · have q1 : d (finRotate (m - j.val + 1) t)
          = c (finRotate m ⟨(j.val + t.val) % m, Nat.mod_lt _ (by omega)⟩) := by
        show c _ = c _
        congr 1
        apply Fin.ext
        show (j.val + (finRotate _ t).val) % m = _
        rw [rot_val, rot_val, Nat.mod_eq_of_lt hlt]
        show (j.val + (t.val + 1)) % m = ((j.val + t.val) % m + 1) % m
        rw [Nat.mod_eq_of_lt (show j.val + t.val < m by omega), Nat.add_assoc]
      rw [q1]
      exact hc.2.2 _
    · have q1 : d (finRotate (m - j.val + 1) t) = c j := by
        show c _ = c j
        congr 1
        apply Fin.ext
        show (j.val + (finRotate _ t).val) % m = j.val
        rw [rot_val, show t.val + 1 = m - j.val + 1 by omega, Nat.mod_self, Nat.add_zero,
          Nat.mod_eq_of_lt hjm]
      have q2 : d t = c i0 := by
        show c _ = c i0
        congr 1
        apply Fin.ext
        show (j.val + t.val) % m = 0
        rw [show j.val + t.val = m by omega, Nat.mod_self]
      rw [q1, q2]
      exact hb
  · rintro ⟨t, ht⟩
    have ht' := t.isLt
    have := hc.2.1 ht
    simp only [Fin.ext_iff] at this
    by_cases hlt : j.val + t.val < m
    · rw [Nat.mod_eq_of_lt hlt] at this
      omega
    · rw [show j.val + t.val = m by omega, Nat.mod_self] at this
      omega

/-- An arc of a directed cycle starts at a vertex of the cycle. -/
private theorem mem_range_of_arc {V : Type} {m : ℕ} {c : Fin m → V} {x w : V}
    (h : (x, w) ∈ arcSet c) : x ∈ Set.range c := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, (Prod.mk.injEq _ _ _ _ ▸ hi).1⟩

/-- The arcs of a directed cycle of `G` are arcs of `G`. -/
private theorem adj_of_arc {V : Type} {G : Digraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) {x w : V} (h : (x, w) ∈ arcSet c) : G.Adj x w := by
  obtain ⟨i, hi⟩ := h
  simp only [Prod.mk.injEq] at hi
  rw [← hi.1, ← hi.2]
  exact hc.2.2 i

/-- **The case `k = 2`**: three arc-disjoint directed cycles. -/
private theorem two_case (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (loop : ∀ v, ¬ G.Adj v v)
    (out : ∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = 2)
    (inn : ∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = 2) :
    ∃ (len : Fin ((2 + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  obtain ⟨m1, c1, hc1, x, hx⟩ := short_cycle G loop out
  -- second cycle: avoid the arcs of `c1`
  obtain ⟨m2, c2, hc2, h2⟩ := extract G loop (fun a b => G.Adj a b ∧ (a, b) ∉ arcSet c1)
    (fun _ _ h => h.1)
    (by
      obtain ⟨z, hz, hz'⟩ := free_of_two G x (out x) (fun z => (x, z) ∈ arcSet c1)
        (fun _ _ h h' => out_unique hc1 h h')
      exact ⟨x, z, hz, hz'⟩)
    (fun _ y _ => by
      obtain ⟨z, hz, hz'⟩ := free_of_two G y (out y) (fun z => (y, z) ∈ arcSet c1)
        (fun _ _ h h' => out_unique hc1 h h')
      exact ⟨z, hz, hz'⟩)
  -- third cycle: avoid the arcs of `c1` and `c2`
  obtain ⟨m3, c3, hc3, h3⟩ := extract G loop
    (fun a b => G.Adj a b ∧ (a, b) ∉ arcSet c1 ∧ (a, b) ∉ arcSet c2) (fun _ _ h => h.1)
    (by
      obtain ⟨z, hz, hz'⟩ := free_of_two G x (out x) (fun z => (x, z) ∈ arcSet c2)
        (fun _ _ h h' => out_unique hc2 h h')
      exact ⟨x, z, hz, fun h => hx (mem_range_of_arc h), hz'⟩)
    (by
      rintro x' y ⟨hxy, hxy1, hxy2⟩
      by_contra hno
      push Not at hno
      obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 (out y)
      have ha : G.Adj y a := (Finset.mem_filter.1 (by rw [he]; simp)).2
      have hb : G.Adj y b := (Finset.mem_filter.1 (by rw [he]; simp)).2
      -- `y` leaves along an arc of `c1` and along an arc of `c2`
      obtain ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ :
          (∃ w, (y, w) ∈ arcSet c1) ∧ (∃ w, (y, w) ∈ arcSet c2) := by
        by_cases ha1 : (y, a) ∈ arcSet c1
        · exact ⟨⟨a, ha1⟩, b, hno b hb (fun hb1 => hab (out_unique hc1 ha1 hb1))⟩
        · have ha2 := hno a ha ha1
          refine ⟨⟨b, ?_⟩, a, ha2⟩
          by_contra hb1
          exact hab (out_unique hc2 ha2 (hno b hb hb1))
      obtain ⟨u1, hu1⟩ := in_of_out hw1
      obtain ⟨u2, hu2⟩ := in_of_out hw2
      have hu12 : u1 ≠ u2 := by
        rintro rfl
        exact (h2 _ hu2).2 hu1
      have hxu1 : x' ≠ u1 := by
        rintro rfl
        exact hxy1 hu1
      have hxu2 : x' ≠ u2 := by
        rintro rfl
        exact hxy2 hu2
      obtain ⟨p, q, -, hpq⟩ := Finset.card_eq_two.1 (inn y)
      have mem : ∀ u, G.Adj u y → u = p ∨ u = q := by
        intro u hu
        have : u ∈ Finset.univ.filter (fun w => G.Adj w y) := by simp [hu]
        rw [hpq] at this
        simpa using this
      rcases mem x' hxy with rfl | rfl <;>
        rcases mem u1 (adj_of_arc hc1 hu1) with rfl | rfl <;>
        rcases mem u2 (adj_of_arc hc2 hu2) with rfl | rfl <;>
        simp_all)
  have d12 : Disjoint (arcSet c1) (arcSet c2) :=
    Set.disjoint_left.mpr fun p hp hp' => (h2 p hp').2 hp
  have d13 : Disjoint (arcSet c1) (arcSet c3) :=
    Set.disjoint_left.mpr fun p hp hp' => (h3 p hp').2.1 hp
  have d23 : Disjoint (arcSet c2) (arcSet c3) :=
    Set.disjoint_left.mpr fun p hp hp' => (h3 p hp').2.2 hp
  let cs : Fin 3 → Σ m : ℕ, (Fin m → V) := ![⟨m1, c1⟩, ⟨m2, c2⟩, ⟨m3, c3⟩]
  refine ⟨fun j => (cs j).1, fun j => (cs j).2, ?_, ?_⟩
  · show ∀ j : Fin 3, IsDirectedCycle G (cs j).2
    intro j
    fin_cases j
    exacts [hc1, hc2, hc3]
  · show ∀ i j : Fin 3, i ≠ j → Disjoint (arcSet (cs i).2) (arcSet (cs j).2)
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact d12 | exact d12.symm | exact d13 | exact d13.symm | exact d23 | exact d23.symm

end Basic

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2.H2 := by
  intro h1 h2 V _ _ _ G _ k hk loop out inn
  by_cases k3 : k = 3
  · subst k3
    exact h1 V G loop out inn
  by_cases k4 : 4 ≤ k
  · exact h2 V G k k4 loop out inn
  obtain rfl : k = 2 := by omega
  exact two_case V G loop out inn

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R3
