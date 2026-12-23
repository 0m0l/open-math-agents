import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H2_R1
import Mathlib


/-!
# Hexagon-intersection dichotomy and honeycomb elimination (Erdős #64, girth-6 non-bipartite VT branch)

Reduction `Erdos64.erdos_64.R4.H2.R1.H2.R1.H2.R1` of step `H2` of
`Erdos64.erdos_64.R4.H2.R1.H2.R1` (connected bridgeless cubic vertex-transitive non-bipartite
girth-6 `{C3, C4, C5, C8}`-free graphs of even order `|V| ≥ 18`, not `2^k` or `2p`, with no
transitive-commuting involution).

This reduction proves four unconditional structural theorems in Lean 4:
1. **No `Theta(3,3,3)` and independent hexagon collars (`no_theta333`, `collar_indep`)**:
   if any `6`-cycle has an antipodal spoke chord `G.Adj (w i) (w (i + 3))`, then vertex-transitivity
   places every vertex at the apex of a `Theta(3,3,3)` subgraph. Absence of `C3, C4, C8` forces each
   vertex `a` to have a unique `Theta(3,3,3)` partner `σ a`, and absence of `C3, C4, C8` forces `σ`
   to preserve adjacency, producing a fixed-point-free graph automorphism `σ : G ≃g G` commuting with
   every automorphism of `G` — contradicting `hinv`. Hence every `6`-cycle collar `w : Fin 6 ↪ V` is
   an independent set (`∀ i j, ¬ G.Adj (w i) (w j)`).
2. **Unique `6`-cycle per `2`-edge path (`no_shared_path2`)**:
   no two distinct `6`-cycles share a `2`-edge path `x - v - y`. Consequently, at every vertex `v`,
   at most `3` pairs of incident edges lie on `6`-cycles.
3. **Complete elimination of the `c = 3` honeycomb case (`sixteen_cycle_of_all_pairs`)**:
   if every pair of distinct edges at a vertex lies on a `6`-cycle, then `G` contains an explicit
   simple `16`-cycle formed by a `4`-hexagon cluster around a base `6`-cycle `c` (or its `+1`
   rotation when the opposite attached hexagons `H2` and `H5` collapse onto a shared antipodal edge,
   as `hpair` forbids simultaneous collapse of adjacent opposite pairs).
4. **Dichotomy into disjoint hexagons (`H1`, `c = 1`) and heavy-edge matching (`H2`, `c = 2`)**:
   - In `H1`, `6`-cycles are pairwise vertex-disjoint. Between any two distinct `6`-cycles, parallel
     spokes can only occur at distances `(2, 3)` or `(3, 2)` (at most `2` spokes total), and
     vertex-transitivity eliminates the asymmetric `(2, 3)` configuration completely. Thus no two
     distinct `6`-cycles share more than one spoke edge, `6 ∣ |V|`, and `42 ≤ |V|` (upgraded from
     `18 ≤ |V|`).
   - In `H2`, the edges lying in two distinct `6`-cycles form a canonical `Aut(G)`-equivariant
     perfect matching `μ`, every `6`-cycle alternates heavy and light edges, and `6 ∣ |V|`.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset Function
open scoped Classical

/-- Disjoint-hexagon branch (`c = 1`): connected bridgeless cubic vertex-transitive non-bipartite
girth-`6` `{C3, C4, C5, C8, C16}`-free graphs covered by pairwise vertex-disjoint `6`-cycles, with
independent `6`-spoke collars, no parallel spoke edges between distinct `6`-cycles, `6 ∣ |V|`, and
upgraded order bound `42 ≤ |V|`. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) →
    cycleGraph 6 ⊑ G →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v) →
    (∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2) →
    (∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)) →
    (∀ c1 c2 : (cycleGraph 6).Copy G, Set.range c1 ≠ Set.range c2 →
      ∀ i1 i2 j1 j2 : Fin 6, G.Adj (c1 i1) (c2 j1) → G.Adj (c1 i2) (c2 j2) →
        i1 = i2 ∧ j1 = j2) →
    6 ∣ Fintype.card V →
    42 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- Heavy-matching branch (`c = 2`): connected bridgeless cubic vertex-transitive non-bipartite
girth-`6` `{C3, C4, C5, C8, C16}`-free graphs where every vertex lies on exactly two `6`-cycles
sharing a unique heavy edge, forming a canonical `Aut(G)`-equivariant perfect matching `μ` with
alternating `6`-cycles, independent `6`-spoke collars, no shared `2`-edge paths between distinct
`6`-cycles, and `6 ∣ |V|`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) →
    cycleGraph 6 ⊑ G →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v) →
    (∀ c1 c2 : (cycleGraph 6).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → Set.range c1 = Set.range c2) →
    (∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)) →
    (∃ μ : V → V,
      (∀ v, G.Adj v (μ v)) ∧
      (∀ v, μ (μ v) = v) ∧
      (∀ g : G ≃g G, ∀ v, g (μ v) = μ (g v)) ∧
      (∀ c : (cycleGraph 6).Copy G,
        (∀ i : Fin 3, μ (c ⟨2 * i.val, by omega⟩) = c ⟨2 * i.val + 1, by omega⟩) ∨
        (∀ i : Fin 3, μ (c ⟨2 * i.val + 1, by omega⟩) = c ⟨(2 * i.val + 2) % 6, by omega⟩))) →
    6 ∣ Fintype.card V →
    18 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

section DecidableHelpers

private lemma fin6_cycle_step : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1) := by decide
private lemma fin6_rot_adj : ∀ k i j : Fin 6, (cycleGraph 6).Adj i j → (cycleGraph 6).Adj (i + k) (j + k) := by decide
private lemma fin6_neg_adj : ∀ i j : Fin 6, (cycleGraph 6).Adj i j → (cycleGraph 6).Adj (-i) (-j) := by decide
private lemma fin6_adj_iff : ∀ i j : Fin 6, (cycleGraph 6).Adj i j ↔ j = i + 1 ∨ j = i + 5 := by decide
private lemma fin6_sub_add : ∀ a b : Fin 6, a - b + b = a := by decide
private lemma fin6_neg_neg : ∀ a : Fin 6, - -a = a := by decide
private lemma fin6_add5_add1 : ∀ i : Fin 6, i + 5 + 1 = i := by decide
private lemma fin6_add1_add1 : ∀ i : Fin 6, i + 1 + 1 = i + 2 := by decide
private lemma fin6_add2_add1 : ∀ i : Fin 6, i + 2 + 1 = i + 3 := by decide
private lemma fin6_add3_add1 : ∀ i : Fin 6, i + 3 + 1 = i + 4 := by decide
private lemma fin6_add4_add1 : ∀ i : Fin 6, i + 4 + 1 = i + 5 := by decide
private lemma fin6_add1_add5 : ∀ i : Fin 6, i + 1 + 5 = i := by decide
private lemma fin6_zero_add : ∀ i : Fin 6, (0 : Fin 6) + i = i := by decide
private lemma fin6_one_add : ∀ i : Fin 6, (1 : Fin 6) + i = i + 1 := by decide
private lemma fin6_two_add : ∀ i : Fin 6, (2 : Fin 6) + i = i + 1 + 1 := by decide
private lemma fin6_align1 : ∀ i : Fin 6,
    (0 : Fin 6) + (i + 5) = i + 5 ∧ (1 : Fin 6) + (i + 5) = i ∧ (2 : Fin 6) + (i + 5) = i + 1 := by decide
private lemma fin6_align2 : ∀ i : Fin 6,
    -((0 : Fin 6) + (-i + 5)) = i + 1 ∧ -((1 : Fin 6) + (-i + 5)) = i ∧ -((2 : Fin 6) + (-i + 5)) = i + 5 := by decide
private lemma fin6_ne_shifts : ∀ i : Fin 6,
    i ≠ i + 1 ∧ i ≠ i + 2 ∧ i ≠ i + 3 ∧ i ≠ i + 4 ∧ i ≠ i + 5 ∧
    i + 1 ≠ i + 2 ∧ i + 1 ≠ i + 3 ∧ i + 1 ≠ i + 4 ∧ i + 1 ≠ i + 5 ∧
    i + 2 ≠ i + 3 ∧ i + 2 ≠ i + 4 ∧ i + 2 ≠ i + 5 ∧
    i + 3 ≠ i + 4 ∧ i + 3 ≠ i + 5 ∧ i + 4 ≠ i + 5 := by decide
private lemma fin6_ne_add3 : ∀ i : Fin 6, i ≠ i + 3 := by decide
private lemma fin6_ne_add1_add5 : ∀ i : Fin 6, i + 1 ≠ i + 5 := by decide
private lemma fin6_ne_add5_add1 : ∀ i : Fin 6, i + 5 ≠ i + 1 := by decide
private lemma fin6_add_anti : ∀ a b i : Fin 6, b + i = a + i ∨ b + i = a + i + 3 → b = a ∨ b = a + 3 := by decide
private lemma fin6_neg_anti : ∀ a b : Fin 6, -b = -a ∨ -b = -a + 3 → b = a ∨ b = a + 3 := by decide
private lemma card_opt_fin6 : Fintype.card (Option (Fin 6)) = 7 := by decide

end DecidableHelpers

open scoped Classical

section Helpers

private lemma copy4_of_four {V : Type} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G :=
  OMA.R_Erdos64_erdos_64_R4.square_of_four ab bc cd da ac bd

private lemma copy5_of_five {V : Type} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0)
    (hnd : ([v0, v1, v2, v3, v4] : List V).Nodup) :
    cycleGraph 5 ⊑ G := by
  have h := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4]
    (by simp) hnd (by simp [e01, e12, e23, e34]) (by simpa using e40)
  simpa using h

private lemma copy8_of_eight {V : Type} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 v6 v7 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e70 : G.Adj v7 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup) :
    cycleGraph 8 ⊑ G := by
  have h := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4, v5, v6, v7]
    (by simp) hnd (by simp [e01, e12, e23, e34, e45, e56, e67]) (by simpa using e70)
  simpa using h

private lemma copy16_of_sixteen {V : Type} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e78 : G.Adj v7 v8)
    (e89 : G.Adj v8 v9) (e9a : G.Adj v9 v10) (eab : G.Adj v10 v11) (ebc : G.Adj v11 v12)
    (ecd : G.Adj v12 v13) (ede : G.Adj v13 v14) (eef : G.Adj v14 v15) (ef0 : G.Adj v15 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] : List V).Nodup) :
    cycleGraph 16 ⊑ G := by
  have h := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G
    [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
    (by simp) hnd
    (by simp [e01, e12, e23, e34, e45, e56, e67, e78, e89, e9a, eab, ebc, ecd, ede, eef])
    (by simpa using ef0)
  simpa using h

private lemma copy6_of_six {V : Type} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e50 : G.Adj v5 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5] : List V).Nodup) :
    ∃ c : (cycleGraph 6).Copy G,
      c 0 = v0 ∧ c 1 = v1 ∧ c 2 = v2 ∧ c 3 = v3 ∧ c 4 = v4 ∧ c 5 = v5 := by
  let f : Fin 6 → V := ![v0, v1, v2, v3, v4, v5]
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;>
      first | rfl | exact absurd hab hnd.1.1 | exact absurd hab.symm hnd.1.1
            | exact absurd hab hnd.1.2.1 | exact absurd hab.symm hnd.1.2.1
            | exact absurd hab hnd.1.2.2.1 | exact absurd hab.symm hnd.1.2.2.1
            | exact absurd hab hnd.1.2.2.2.1 | exact absurd hab.symm hnd.1.2.2.2.1
            | exact absurd hab hnd.1.2.2.2.2 | exact absurd hab.symm hnd.1.2.2.2.2
            | exact absurd hab hnd.2.1.1 | exact absurd hab.symm hnd.2.1.1
            | exact absurd hab hnd.2.1.2.1 | exact absurd hab.symm hnd.2.1.2.1
            | exact absurd hab hnd.2.1.2.2.1 | exact absurd hab.symm hnd.2.1.2.2.1
            | exact absurd hab hnd.2.1.2.2.2 | exact absurd hab.symm hnd.2.1.2.2.2
            | exact absurd hab hnd.2.2.1.1 | exact absurd hab.symm hnd.2.2.1.1
            | exact absurd hab hnd.2.2.1.2.1 | exact absurd hab.symm hnd.2.2.1.2.1
            | exact absurd hab hnd.2.2.1.2.2 | exact absurd hab.symm hnd.2.2.1.2.2
            | exact absurd hab hnd.2.2.2.1.1 | exact absurd hab.symm hnd.2.2.2.1.1
            | exact absurd hab hnd.2.2.2.1.2 | exact absurd hab.symm hnd.2.2.2.1.2
            | exact absurd hab hnd.2.2.2.2.1 | exact absurd hab.symm hnd.2.2.2.2.1
  have hf_adj : ∀ {i j : Fin 6}, (cycleGraph 6).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [fin6_adj_iff] at hij <;>
      first
        | exact absurd hij (by decide)
        | (dsimp only [f]
           first | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact e50
                 | exact e01.symm | exact e12.symm | exact e23.symm
                 | exact e34.symm | exact e45.symm | exact e50.symm)
  exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma copy6_adj {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (i : Fin 6) :
    G.Adj (c i) (c (i + 1)) :=
  c.toHom.map_rel' (fin6_cycle_step i)

private lemma copy6_adj_prev {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (i : Fin 6) :
    G.Adj (c i) (c (i + 5)) := by
  have h := (copy6_adj c (i + 5)).symm
  rwa [fin6_add5_add1 i] at h

private lemma copy6_rotate {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (k : Fin 6) :
    ∃ c' : (cycleGraph 6).Copy G, (∀ i : Fin 6, c' i = c (i + k)) ∧ Set.range c' = Set.range c := by
  let c' : (cycleGraph 6).Copy G :=
    ⟨⟨fun i => c (i + k), fun {_ _} h => c.toHom.map_rel' (fin6_rot_adj k _ _ h)⟩,
      fun i j h => add_right_cancel (c.injective h)⟩
  refine ⟨c', fun _ => rfl, ?_⟩
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i + k, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i - k, ?_⟩
    change c (i - k + k) = c i
    rw [fin6_sub_add]

private lemma copy6_rev {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) :
    ∃ c' : (cycleGraph 6).Copy G, (∀ i : Fin 6, c' i = c (-i)) ∧ Set.range c' = Set.range c := by
  let c' : (cycleGraph 6).Copy G :=
    ⟨⟨fun i => c (-i), fun {_ _} h => c.toHom.map_rel' (fin6_neg_adj _ _ h)⟩,
      fun i j h => neg_inj.mp (c.injective h)⟩
  refine ⟨c', fun _ => rfl, ?_⟩
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨-i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨-i, ?_⟩
    change c (- -i) = c i
    rw [fin6_neg_neg]

private lemma copy6_align_at {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G)
    {i : Fin 6} {x y : V} (hx : x = c (i + 5) ∨ x = c (i + 1))
    (hy : y = c (i + 5) ∨ y = c (i + 1)) (hxy : x ≠ y) :
    ∃ c' : (cycleGraph 6).Copy G, c' 0 = x ∧ c' 1 = c i ∧ c' 2 = y ∧ Set.range c' = Set.range c := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · obtain ⟨c', hc', hr⟩ := copy6_rotate c (i + 5)
    obtain ⟨h0, h1, h2⟩ := fin6_align1 i
    exact ⟨c', by rw [hc' 0, h0], by rw [hc' 1, h1], by rw [hc' 2, h2], hr⟩
  · obtain ⟨cr, hcr, hrr⟩ := copy6_rev c
    obtain ⟨c', hc', hr⟩ := copy6_rotate cr (-i + 5)
    obtain ⟨h0, h1, h2⟩ := fin6_align2 i
    exact ⟨c', by rw [hc' 0, hcr, h0], by rw [hc' 1, hcr, h1], by rw [hc' 2, hcr, h2], hr.trans hrr⟩
  · exact absurd rfl hxy

private lemma cubic_three_nbrs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ x : V, G.Adj v x → x = a ∨ x = b ∨ x = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [G.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have heq : ({a, b, c} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdeg v, hcard])
  intro x hx
  have hxm : x ∈ ({a, b, c} : Finset V) := by rw [heq, G.mem_neighborFinset]; exact hx
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hxm

private lemma cubic_third_nbr {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    ∃ c : V, G.Adj v c ∧ c ≠ a ∧ c ≠ b ∧ ∀ x : V, G.Adj v x → x = a ∨ x = b ∨ x = c := by
  let S : Finset V := (G.neighborFinset v).erase a |>.erase b
  have ha' : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr ha
  have hb' : b ∈ (G.neighborFinset v).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, (G.mem_neighborFinset v b).mpr hb⟩
  have hcard : S.card = 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha', card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcv : G.Adj v c := (G.mem_neighborFinset v c).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  exact ⟨c, hcv, hca, hcb, cubic_three_nbrs hdeg ha hb hcv hab hca.symm hcb.symm⟩

private lemma cubic_exists_three_nbrs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) (v : V) :
    ∃ a b c : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ x : V, G.Adj v x → x = a ∨ x = b ∨ x = c := by
  have hcard : (G.neighborFinset v).card = 3 := by rw [card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
  have h1 : ((G.neighborFinset v).erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase a).card)
  have hab : b ≠ a := (Finset.mem_erase.mp hb).1
  have ha' : G.Adj v a := (G.mem_neighborFinset v a).mp ha
  have hb' : G.Adj v b := (G.mem_neighborFinset v b).mp (Finset.mem_erase.mp hb).2
  obtain ⟨c, hc, hca, hcb, hall⟩ := cubic_third_nbr hdeg ha' hb' hab.symm
  exact ⟨a, b, c, ha', hb', hc, hab.symm, hca.symm, hcb.symm, hall⟩

private lemma collar_nbr_cases {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i)) (i : Fin 6) :
    ∀ x : V, G.Adj (c i) x → x = c (i + 1) ∨ x = c (i + 5) ∨ x = w i := by
  exact cubic_three_nbrs hdeg (copy6_adj c i) (copy6_adj_prev c i) (hspoke i)
    (fun h => fin6_ne_add1_add5 i (c.injective h)) (hdisj (i + 1) i) (hdisj (i + 5) i)

private lemma common_nbr_eq {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {a b x y : V} (hab : a ≠ b)
    (hxa : G.Adj a x) (hxb : G.Adj b x) (hya : G.Adj a y) (hyb : G.Adj b y) :
    x = y := by
  have hx : x ∈ G.neighborFinset a ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a x).mpr hxa, (G.mem_neighborFinset b x).mpr hxb⟩
  have hy : y ∈ G.neighborFinset a ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr hya, (G.mem_neighborFinset b y).mpr hyb⟩
  exact Finset.card_le_one.mp (hpair a b hab) x hx y hy

/- Theorem 1: No `Theta(3,3,3)` via central automorphism contradicting `hinv`, hence `collar_indep` -/

private lemma theta_partner_unique {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    {a b b' u0 u1 u2 v0 v1 v2 u0' u1' u2' v0' v1' v2' : V}
    (hnd : ([a, b, u0, u1, u2, v0, v1, v2] : List V).Nodup)
    (eau0 : G.Adj a u0) (euv0 : G.Adj u0 v0) (evb0 : G.Adj v0 b)
    (eau1 : G.Adj a u1) (euv1 : G.Adj u1 v1) (evb1 : G.Adj v1 b)
    (eau2 : G.Adj a u2) (euv2 : G.Adj u2 v2) (evb2 : G.Adj v2 b)
    (hnd' : ([a, b', u0', u1', u2', v0', v1', v2'] : List V).Nodup)
    (eau0' : G.Adj a u0') (euv0' : G.Adj u0' v0') (evb0' : G.Adj v0' b')
    (eau1' : G.Adj a u1') (euv1' : G.Adj u1' v1') (evb1' : G.Adj v1' b')
    (eau2' : G.Adj a u2') (euv2' : G.Adj u2' v2') (evb2' : G.Adj v2' b') :
    b = b' := by
  by_contra hbb'
  have hbb'_ne : b ≠ b' := hbb'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    ← ne_eq, not_false_eq_true, List.nodup_nil, and_true] at hnd hnd'
  obtain ⟨⟨hab, hau0, hau1, hau2, hav0, hav1, hav2⟩,
    ⟨hbu0, hbu1, hbu2, hbv0, hbv1, hbv2⟩,
    ⟨hu01, hu02, hu0v0, hu0v1, hu0v2⟩,
    ⟨hu12, hu1v0, hu1v1, hu1v2⟩,
    ⟨hu2v0, hu2v1, hu2v2⟩,
    ⟨hv01, hv02⟩, hv12⟩ := hnd
  obtain ⟨⟨hab', hau0', hau1', hau2', hav0', hav1', hav2'⟩,
    ⟨hb'u0', hb'u1', hb'u2', hb'v0', hb'v1', hb'v2'⟩,
    ⟨hu01', hu02', hu0v0', hu0v1', hu0v2'⟩,
    ⟨hu12', hu1v0', hu1v1', hu1v2'⟩,
    ⟨hu2v0', hu2v1', hu2v2'⟩,
    ⟨hv01', hv02'⟩, hv12'⟩ := hnd'
  obtain ⟨s0, es0, hs0a, hs0v0, hallu0⟩ := cubic_third_nbr hdeg eau0.symm euv0 hav0
  obtain ⟨s1, es1, hs1a, hs1v1, hallu1⟩ := cubic_third_nbr hdeg eau1.symm euv1 hav1
  obtain ⟨s2, es2, hs2a, hs2v2, hallu2⟩ := cubic_third_nbr hdeg eau2.symm euv2 hav2
  have halla := cubic_three_nbrs hdeg eau0 eau1 eau2 hu01 hu02 hu12
  have halla' := cubic_three_nbrs hdeg eau0' eau1' eau2' hu01' hu02' hu12'
  have has_mid : ∀ u : V, G.Adj a u → ∃ x : V, G.Adj u x ∧ G.Adj x b' ∧ x ≠ a ∧ x ≠ b' := by
    intro u hau
    rcases halla' u hau with rfl | rfl | rfl
    · exact ⟨v0', euv0', evb0', hav0'.symm, hb'v0'.symm⟩
    · exact ⟨v1', euv1', evb1', hav1'.symm, hb'v1'.symm⟩
    · exact ⟨v2', euv2', evb2', hav2'.symm, hb'v2'.symm⟩
  obtain ⟨x0, ex0u, ex0b', hx0a, hx0b'⟩ := has_mid u0 eau0
  obtain ⟨x1, ex1u, ex1b', hx1a, hx1b'⟩ := has_mid u1 eau1
  obtain ⟨x2, ex2u, ex2b', hx2a, hx2b'⟩ := has_mid u2 eau2
  have hb'u0 : b' ≠ u0 := by
    rcases halla' u0 eau0 with rfl | rfl | rfl <;> assumption
  have hb'u1 : b' ≠ u1 := by
    rcases halla' u1 eau1 with rfl | rfl | rfl <;> assumption
  have hb'u2 : b' ≠ u2 := by
    rcases halla' u2 eau2 with rfl | rfl | rfl <;> assumption
  have hx0_or : x0 = v0 ∨ x0 = s0 := by
    rcases hallu0 x0 ex0u with rfl | h | h
    · exact absurd rfl hx0a
    · exact Or.inl h
    · exact Or.inr h
  have hx1_or : x1 = v1 ∨ x1 = s1 := by
    rcases hallu1 x1 ex1u with rfl | h | h
    · exact absurd rfl hx1a
    · exact Or.inl h
    · exact Or.inr h
  have hx2_or : x2 = v2 ∨ x2 = s2 := by
    rcases hallu2 x2 ex2u with rfl | h | h
    · exact absurd rfl hx2a
    · exact Or.inl h
    · exact Or.inr h
  -- Distinctness of s0, s1, s2 from {a, b, u0, u1, u2, v0, v1, v2} and each other
  have hs0b : s0 ≠ b := fun h => htf u0 v0 b euv0 evb0 (h ▸ es0.symm)
  have hs1b : s1 ≠ b := fun h => htf u1 v1 b euv1 evb1 (h ▸ es1.symm)
  have hs2b : s2 ≠ b := fun h => htf u2 v2 b euv2 evb2 (h ▸ es2.symm)
  have hs0u0 : s0 ≠ u0 := es0.ne.symm
  have hs0u1 : s0 ≠ u1 := fun h => htf a u0 u1 eau0 (h ▸ es0) eau1.symm
  have hs0u2 : s0 ≠ u2 := fun h => htf a u0 u2 eau0 (h ▸ es0) eau2.symm
  have hs1u0 : s1 ≠ u0 := fun h => htf a u1 u0 eau1 (h ▸ es1) eau0.symm
  have hs1u1 : s1 ≠ u1 := es1.ne.symm
  have hs1u2 : s1 ≠ u2 := fun h => htf a u1 u2 eau1 (h ▸ es1) eau2.symm
  have hs2u0 : s2 ≠ u0 := fun h => htf a u2 u0 eau2 (h ▸ es2) eau0.symm
  have hs2u1 : s2 ≠ u1 := fun h => htf a u2 u1 eau2 (h ▸ es2) eau1.symm
  have hs2u2 : s2 ≠ u2 := es2.ne.symm
  have hs0v1 : s0 ≠ v1 := fun h => hc4 (copy4_of_four eau0 (h ▸ es0) euv1.symm eau1.symm hav1 hu01)
  have hs0v2 : s0 ≠ v2 := fun h => hc4 (copy4_of_four eau0 (h ▸ es0) euv2.symm eau2.symm hav2 hu02)
  have hs1v0 : s1 ≠ v0 := fun h => hc4 (copy4_of_four eau1 (h ▸ es1) euv0.symm eau0.symm hav0 hu01.symm)
  have hs1v2 : s1 ≠ v2 := fun h => hc4 (copy4_of_four eau1 (h ▸ es1) euv2.symm eau2.symm hav2 hu12)
  have hs2v0 : s2 ≠ v0 := fun h => hc4 (copy4_of_four eau2 (h ▸ es2) euv0.symm eau0.symm hav0 hu02.symm)
  have hs2v1 : s2 ≠ v1 := fun h => hc4 (copy4_of_four eau2 (h ▸ es2) euv1.symm eau1.symm hav1 hu12.symm)
  have hs01 : s0 ≠ s1 := fun h => hc4 (copy4_of_four eau0 es0 (h ▸ es1.symm) eau1.symm hs0a.symm hu01)
  have hs02 : s0 ≠ s2 := fun h => hc4 (copy4_of_four eau0 es0 (h ▸ es2.symm) eau2.symm hs0a.symm hu02)
  have hs12 : s1 ≠ s2 := fun h => hc4 (copy4_of_four eau1 es1 (h ▸ es2.symm) eau2.symm hs1a.symm hu12)
  -- Helper for 1 v_k + 1 s_j + 1 untouched arm (k, j, l distinct)
  have hb'_ne_v : ∀ (vj sj uj : V), G.Adj uj vj → G.Adj uj sj →
      (G.Adj vj b' ∨ G.Adj sj b') → b' ≠ vj ∧ b' ≠ sj := by
    intro vj sj uj euv eus h
    rcases h with hvb | hsb
    · exact ⟨hvb.ne.symm, fun heq => htf uj vj sj euv (heq ▸ hvb) eus.symm⟩
    · exact ⟨fun heq => htf uj sj vj eus (heq ▸ hsb) euv.symm, hsb.ne.symm⟩
  have ⟨hb'v0, hb's0⟩ := hb'_ne_v v0 s0 u0 euv0 es0 (by rcases hx0_or with rfl | rfl; exact Or.inl ex0b'; exact Or.inr ex0b')
  have ⟨hb'v1, hb's1⟩ := hb'_ne_v v1 s1 u1 euv1 es1 (by rcases hx1_or with rfl | rfl; exact Or.inl ex1b'; exact Or.inr ex1b')
  have ⟨hb'v2, hb's2⟩ := hb'_ne_v v2 s2 u2 euv2 es2 (by rcases hx2_or with rfl | rfl; exact Or.inl ex2b'; exact Or.inr ex2b')
  rcases hx0_or with hx0 | hx0 <;> rcases hx1_or with hx1 | hx1 <;> rcases hx2_or with hx2 | hx2
  · rw [hx0] at ex0b'; rw [hx1] at ex1b'
    exact hc4 (copy4_of_four evb0.symm ex0b' ex1b'.symm evb1 hbb'_ne hv01)
  · rw [hx0] at ex0b'; rw [hx1] at ex1b'
    exact hc4 (copy4_of_four evb0.symm ex0b' ex1b'.symm evb1 hbb'_ne hv01)
  · rw [hx0] at ex0b'; rw [hx2] at ex2b'
    exact hc4 (copy4_of_four evb0.symm ex0b' ex2b'.symm evb2 hbb'_ne hv02)
  · rw [hx0] at ex0b'; rw [hx1] at ex1b'; rw [hx2] at ex2b'
    exact hc8 (copy8_of_eight b' s1 u1 a u2 v2 b v0
      ex1b'.symm es1.symm eau1.symm eau2 euv2 evb2 evb0.symm ex0b'
      (by simp [hb's1, hb'u1, hab'.symm, hb'u2, hb'v2, hbb'_ne.symm, hb'v0,
            hs1u1, hs1a, hs1u2, hs1v2, hs1b, hs1v0,
            hau1.symm, hu12, hu1v2, hbu1.symm, hu1v0,
            hau2, hav2, hab, hav0, hu2v2, hbu2.symm, hu2v0,
            hbv2.symm, hv02.symm, hbv0]))
  · rw [hx1] at ex1b'; rw [hx2] at ex2b'
    exact hc4 (copy4_of_four evb1.symm ex1b' ex2b'.symm evb2 hbb'_ne hv12)
  · rw [hx0] at ex0b'; rw [hx1] at ex1b'; rw [hx2] at ex2b'
    exact hc8 (copy8_of_eight b' s0 u0 a u2 v2 b v1
      ex0b'.symm es0.symm eau0.symm eau2 euv2 evb2 evb1.symm ex1b'
      (by simp [hb's0, hb'u0, hab'.symm, hb'u2, hb'v2, hbb'_ne.symm, hb'v1,
            hs0u0, hs0a, hs0u2, hs0v2, hs0b, hs0v1,
            hau0.symm, hu02, hu0v2, hbu0.symm, hu0v1,
            hau2, hav2, hab, hav1, hu2v2, hbu2.symm, hu2v1,
            hbv2.symm, hv12.symm, hbv1]))
  · rw [hx0] at ex0b'; rw [hx1] at ex1b'; rw [hx2] at ex2b'
    exact hc8 (copy8_of_eight b' s0 u0 a u1 v1 b v2
      ex0b'.symm es0.symm eau0.symm eau1 euv1 evb1 evb2.symm ex2b'
      (by simp [hb's0, hb'u0, hab'.symm, hb'u1, hb'v1, hbb'_ne.symm, hb'v2,
            hs0u0, hs0a, hs0u1, hs0v1, hs0b, hs0v2,
            hau0.symm, hu01, hu0v1, hbu0.symm, hu0v2,
            hau1, hav1, hab, hav2, hu1v1, hbu1.symm, hu1v2,
            hbv1.symm, hv12, hbv2]))
  · rw [hx0] at ex0b'; rw [hx1] at ex1b'; rw [hx2] at ex2b'
    exact hc8 (copy8_of_eight b' s0 u0 v0 b v1 u1 s1
      ex0b'.symm es0.symm euv0 evb0 evb1.symm euv1.symm es1 ex1b'
      (by simp [hb's0, hb'u0, hb'v0, hbb'_ne.symm, hb'v1, hb'u1, hb's1,
            hs0u0, hs0v0, hs0b, hs0v1, hs0u1, hs01,
            hu0v0, hbu0.symm, hu0v1, hu01, hs1u0.symm,
            hbv0.symm, hv01, hu1v0.symm, hs1v0.symm,
            hbv1, hbu1, hs1b.symm, hu1v1.symm, hs1v1.symm, hs1u1.symm]))

private lemma theta_partner_adj_arm {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    {a b u0 u1 u2 v0 v1 v2 b' x0 x1 x2 y0 y1 y2 : V}
    (hnd : ([a, b, u0, u1, u2, v0, v1, v2] : List V).Nodup)
    (eau0 : G.Adj a u0) (euv0 : G.Adj u0 v0) (evb0 : G.Adj v0 b)
    (eau1 : G.Adj a u1) (euv1 : G.Adj u1 v1) (evb1 : G.Adj v1 b)
    (eau2 : G.Adj a u2) (euv2 : G.Adj u2 v2) (evb2 : G.Adj v2 b)
    (hnd' : ([u0, b', x0, x1, x2, y0, y1, y2] : List V).Nodup)
    (ex0 : G.Adj u0 x0) (exy0 : G.Adj x0 y0) (eyb0 : G.Adj y0 b')
    (ex1 : G.Adj u0 x1) (exy1 : G.Adj x1 y1) (eyb1 : G.Adj y1 b')
    (ex2 : G.Adj u0 x2) (exy2 : G.Adj x2 y2) (eyb2 : G.Adj y2 b') :
    G.Adj b b' := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    ← ne_eq, not_false_eq_true, List.nodup_nil, and_true] at hnd hnd'
  obtain ⟨⟨hab, hau0, hau1, hau2, hav0, hav1, hav2⟩,
    ⟨hbu0, hbu1, hbu2, hbv0, hbv1, hbv2⟩,
    ⟨hu01, hu02, hu0v0, hu0v1, hu0v2⟩,
    ⟨hu12, hu1v0, hu1v1, hu1v2⟩,
    ⟨hu2v0, hu2v1, hu2v2⟩,
    ⟨hv01, hv02⟩, hv12⟩ := hnd
  obtain ⟨⟨hu0b', hu0x0, hu0x1, hu0x2, hu0y0, hu0y1, hu0y2⟩,
    ⟨hb'x0, hb'x1, hb'x2, hb'y0, hb'y1, hb'y2⟩,
    ⟨hx01, hx02, hx0y0, hx0y1, hx0y2⟩,
    ⟨hx12, hx1y0, hx1y1, hx1y2⟩,
    ⟨hx2y0, hx2y1, hx2y2⟩,
    ⟨hy01, hy02⟩, hy12⟩ := hnd'
  have hallu0' := cubic_three_nbrs hdeg ex0 ex1 ex2 hx01 hx02 hx12
  have has_mid : ∀ x : V, G.Adj u0 x → ∃ y : V, G.Adj x y ∧ G.Adj y b' ∧ y ≠ u0 ∧ y ≠ b' := by
    intro x hx
    rcases hallu0' x hx with rfl | rfl | rfl
    · exact ⟨y0, exy0, eyb0, hu0y0.symm, hb'y0.symm⟩
    · exact ⟨y1, exy1, eyb1, hu0y1.symm, hb'y1.symm⟩
    · exact ⟨y2, exy2, eyb2, hu0y2.symm, hb'y2.symm⟩
  obtain ⟨ya, eya1, eya2, hya_u0, hya_b'⟩ := has_mid a eau0.symm
  obtain ⟨yv, eyv1, eyv2, hyv_u0, hyv_b'⟩ := has_mid v0 euv0
  have hb'a : b' ≠ a := by
    rcases hallu0' a eau0.symm with rfl | rfl | rfl <;> assumption
  have hb'v0 : b' ≠ v0 := by
    rcases hallu0' v0 euv0 with rfl | rfl | rfl <;> assumption
  obtain ⟨t0, et0, ht0u0, ht0b, hallv0⟩ := cubic_third_nbr hdeg euv0.symm evb0 hbu0.symm
  have hyv_or : yv = b ∨ yv = t0 := by
    rcases hallv0 yv eyv1 with rfl | h | h
    · exact absurd rfl hyv_u0
    · exact Or.inl h
    · exact Or.inr h
  rcases hyv_or with hyv | hyv
  · exact hyv ▸ eyv2
  · rw [hyv] at eyv2
    have halla := cubic_three_nbrs hdeg eau0 eau1 eau2 hu01 hu02 hu12
    have hya_or : ya = u1 ∨ ya = u2 := by
      rcases halla ya eya1 with rfl | h | h
      · exact absurd rfl hya_u0
      · exact Or.inl h
      · exact Or.inr h
    have hkill : ∀ (ui vi uj vj : V),
        G.Adj a ui → G.Adj ui vi → G.Adj vi b →
        G.Adj a uj → G.Adj uj vj → G.Adj vj b →
        G.Adj ui b' →
        a ≠ ui → a ≠ uj → a ≠ vi → a ≠ vj →
        b ≠ ui → b ≠ uj → b ≠ vi → b ≠ vj →
        u0 ≠ ui → u0 ≠ uj → u0 ≠ vi → u0 ≠ vj →
        v0 ≠ ui → v0 ≠ uj → v0 ≠ vi → v0 ≠ vj →
        ui ≠ uj → ui ≠ vi → ui ≠ vj → uj ≠ vj → vi ≠ vj →
        False := by
      intro ui vi uj vj eaui euvi evbi eauj euvj evbj euib'
        haui hauj havi havj hbui hbuj hbvi hbvj hu0i hu0j hu0vi hu0vj
        hv0i hv0j hv0vi hv0vj huij huivi huivj hujvj hvij
      obtain ⟨si, esi, hsia, hsivi, hallui⟩ := cubic_third_nbr hdeg eaui.symm euvi havi
      have hb'_or : b' = vi ∨ b' = si := by
        rcases hallui b' euib' with rfl | h | h
        · exact absurd rfl hb'a
        · exact Or.inl h
        · exact Or.inr h
      rcases hb'_or with hb' | hb'
      · exact hc4 (copy4_of_four evbi evb0.symm et0 (hb' ▸ eyv2) hv0vi.symm ht0b.symm)
      · rw [hb'] at eyv2 hb'v0
        have ht0a : t0 ≠ a := fun h => htf a u0 v0 eau0 euv0 (h ▸ et0)
        have ht0ui : t0 ≠ ui := fun h => hc4 (copy4_of_four eau0 euv0 (h ▸ et0) eaui.symm hav0 hu0i)
        have ht0uj : t0 ≠ uj := fun h => hc4 (copy4_of_four eau0 euv0 (h ▸ et0) eauj.symm hav0 hu0j)
        have ht0vj : t0 ≠ vj := fun h => htf b v0 vj evb0.symm (h ▸ et0) evbj
        have ht0si : t0 ≠ si := eyv2.ne
        have ht0v0 : t0 ≠ v0 := et0.ne.symm
        have hsib : si ≠ b := fun h => htf ui vi b euvi evbi (h ▸ esi.symm)
        have hsiui : si ≠ ui := esi.ne.symm
        have hsiuj : si ≠ uj := fun h => htf a ui uj eaui (h ▸ esi) eauj.symm
        have hsivj : si ≠ vj := fun h => hc4 (copy4_of_four eaui (h ▸ esi) euvj.symm eauj.symm havj huij)
        have hsiv0 : si ≠ v0 := hb'v0
        exact hc8 (copy8_of_eight a ui si t0 v0 b vj uj
          eaui esi eyv2.symm et0.symm evb0 evbj.symm euvj.symm eauj.symm
          (by simp [haui, hsia.symm, ht0a.symm, hav0, hab, havj, hauj,
                hsiui.symm, ht0ui.symm, hv0i.symm, hbui.symm, huivj, huij,
                ht0si.symm, hsiv0, hsib, hsivj, hsiuj,
                ht0v0, ht0b, ht0vj, ht0uj,
                hbv0.symm, hv0vj, hv0j, hbvj, hbuj, hujvj.symm]))
    rcases hya_or with hya | hya
    · rw [hya] at eya2
      exact (hkill u1 v1 u2 v2 eau1 euv1 evb1 eau2 euv2 evb2 eya2
        hau1 hau2 hav1 hav2 hbu1 hbu2 hbv1 hbv2 hu01 hu02 hu0v1 hu0v2
        hu1v0.symm hu2v0.symm hv01 hv02 hu12 hu1v1 hu1v2 hu2v2 hv12).elim
    · rw [hya] at eya2
      exact (hkill u2 v2 u1 v1 eau2 euv2 evb2 eau1 euv1 evb1 eya2
        hau2 hau1 hav2 hav1 hbu2 hbu1 hbv2 hbv1 hu02 hu01 hu0v2 hu0v1
        hu2v0.symm hu1v0.symm hv02 hv01 hu12.symm hu2v2 hu2v1 hu1v1 hv12.symm).elim

private lemma no_theta333 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hinv : ¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z)))
    {a0 b0 u0 u1 u2 v0 v1 v2 : V}
    (hnd : ([a0, b0, u0, u1, u2, v0, v1, v2] : List V).Nodup)
    (eau0 : G.Adj a0 u0) (euv0 : G.Adj u0 v0) (evb0 : G.Adj v0 b0)
    (eau1 : G.Adj a0 u1) (euv1 : G.Adj u1 v1) (evb1 : G.Adj v1 b0)
    (eau2 : G.Adj a0 u2) (euv2 : G.Adj u2 v2) (evb2 : G.Adj v2 b0) : False := by
  let TP (a b : V) : Prop :=
    ∃ (x0 x1 x2 y0 y1 y2 : V),
      ([a, b, x0, x1, x2, y0, y1, y2] : List V).Nodup ∧
      G.Adj a x0 ∧ G.Adj x0 y0 ∧ G.Adj y0 b ∧
      G.Adj a x1 ∧ G.Adj x1 y1 ∧ G.Adj y1 b ∧
      G.Adj a x2 ∧ G.Adj x2 y2 ∧ G.Adj y2 b
  have hTP_ne : ∀ {a b : V}, TP a b → a ≠ b := by
    rintro a b ⟨x0, x1, x2, y0, y1, y2, hnd', _⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
    exact hnd'.1.1
  have hTP_symm : ∀ {a b : V}, TP a b → TP b a := by
    rintro a b ⟨x0, x1, x2, y0, y1, y2, hnd', ea0, e0, eb0, ea1, e1, eb1, ea2, e2, eb2⟩
    refine ⟨y0, y1, y2, x0, x1, x2, ?_, eb0.symm, e0.symm, ea0.symm,
      eb1.symm, e1.symm, ea1.symm, eb2.symm, e2.symm, ea2.symm⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      ← ne_eq, not_false_eq_true, List.nodup_nil, and_true] at hnd' ⊢
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, ⟨h8, h9, h10, h11, h12, h13⟩,
      ⟨h14, h15, h16, h17, h18⟩, ⟨h19, h20, h21, h22⟩, ⟨h23, h24, h25⟩,
      ⟨h26, h27⟩, h28⟩ := hnd'
    exact ⟨⟨h1.symm, h11, h12, h13, h8, h9, h10⟩,
      ⟨h5, h6, h7, h2, h3, h4⟩,
      ⟨h26, h27, h16.symm, h20.symm, h23.symm⟩,
      ⟨h28, h17.symm, h21.symm, h24.symm⟩,
      ⟨h18.symm, h22.symm, h25.symm⟩,
      ⟨h14, h15⟩, h19⟩
  have hTP_iso : ∀ (g : G ≃g G) {a b : V}, TP a b → TP (g a) (g b) := by
    rintro g a b ⟨x0, x1, x2, y0, y1, y2, hnd', ea0, e0, eb0, ea1, e1, eb1, ea2, e2, eb2⟩
    refine ⟨g x0, g x1, g x2, g y0, g y1, g y2, ?_,
      g.map_rel_iff.mpr ea0, g.map_rel_iff.mpr e0, g.map_rel_iff.mpr eb0,
      g.map_rel_iff.mpr ea1, g.map_rel_iff.mpr e1, g.map_rel_iff.mpr eb1,
      g.map_rel_iff.mpr ea2, g.map_rel_iff.mpr e2, g.map_rel_iff.mpr eb2⟩
    simpa using hnd'.map g.injective
  have hTP_base : TP a0 b0 := ⟨u0, u1, u2, v0, v1, v2, hnd, eau0, euv0, evb0, eau1, euv1, evb1, eau2, euv2, evb2⟩
  have hTP_exists : ∀ a : V, ∃ b : V, TP a b := by
    intro a
    obtain ⟨g, hg⟩ := hvt a0 a
    exact ⟨g b0, hg ▸ hTP_iso g hTP_base⟩
  have hTP_uniq : ∀ {a b b' : V}, TP a b → TP a b' → b = b' := by
    rintro a b b' ⟨x0, x1, x2, y0, y1, y2, hnd1, ea0, e0, eb0, ea1, e1, eb1, ea2, e2, eb2⟩
      ⟨x0', x1', x2', y0', y1', y2', hnd2, ea0', e0', eb0', ea1', e1', eb1', ea2', e2', eb2'⟩
    exact theta_partner_unique hdeg htf hc4 hc8 hnd1 ea0 e0 eb0 ea1 e1 eb1 ea2 e2 eb2
      hnd2 ea0' e0' eb0' ea1' e1' eb1' ea2' e2' eb2'
  have hTP_adj : ∀ {a b a' b' : V}, TP a b → TP a' b' → G.Adj a a' → G.Adj b b' := by
    rintro a b a' b' ⟨x0, x1, x2, y0, y1, y2, hnd1, ea0, e0, eb0, ea1, e1, eb1, ea2, e2, eb2⟩
      ⟨z0, z1, z2, w0, w1, w2, hnd2, ez0, ezw0, ew0, ez1, ezw1, ew1, ez2, ezw2, ew2⟩ haa'
    have hnd1_s := hnd1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      ← ne_eq, not_false_eq_true, List.nodup_nil, and_true] at hnd1_s
    obtain ⟨⟨hab, hax0, hax1, hax2, hay0, hay1, hay2⟩,
      ⟨hbx0, hbx1, hbx2, hby0, hby1, hby2⟩,
      ⟨hx01, hx02, hx0y0, hx0y1, hx0y2⟩,
      ⟨hx12, hx1y0, hx1y1, hx1y2⟩,
      ⟨hx2y0, hx2y1, hx2y2⟩,
      ⟨hy01, hy02⟩, hy12⟩ := hnd1_s
    have halla := cubic_three_nbrs hdeg ea0 ea1 ea2 hx01 hx02 hx12
    rcases halla a' haa' with ha' | ha' | ha'
    · subst a'
      exact theta_partner_adj_arm hdeg htf hc4 hc8 hnd1 ea0 e0 eb0 ea1 e1 eb1 ea2 e2 eb2
        hnd2 ez0 ezw0 ew0 ez1 ezw1 ew1 ez2 ezw2 ew2
    · subst a'
      have hnd_p : ([a, b, x1, x0, x2, y1, y0, y2] : List V).Nodup := by
        simp [hab, hax1, hax0, hax2, hay1, hay0, hay2, hbx1, hbx0, hbx2, hby1, hby0, hby2,
          hx01.symm, hx12, hx1y1, hx1y0, hx1y2, hx02, hx0y1, hx0y0, hx0y2,
          hx2y1, hx2y0, hx2y2, hy01.symm, hy12, hy02]
      exact theta_partner_adj_arm hdeg htf hc4 hc8 hnd_p ea1 e1 eb1 ea0 e0 eb0 ea2 e2 eb2
        hnd2 ez0 ezw0 ew0 ez1 ezw1 ew1 ez2 ezw2 ew2
    · subst a'
      have hnd_p : ([a, b, x2, x0, x1, y2, y0, y1] : List V).Nodup := by
        simp [hab, hax2, hax0, hax1, hay2, hay0, hay1, hbx2, hbx0, hbx1, hby2, hby0, hby1,
          hx02.symm, hx12.symm, hx2y2, hx2y0, hx2y1, hx01, hx0y2, hx0y0, hx0y1,
          hx1y2, hx1y0, hx1y1, hy02.symm, hy12.symm, hy01]
      exact theta_partner_adj_arm hdeg htf hc4 hc8 hnd_p ea2 e2 eb2 ea0 e0 eb0 ea1 e1 eb1
        hnd2 ez0 ezw0 ew0 ez1 ezw1 ew1 ez2 ezw2 ew2
  let f : V → V := fun a => (hTP_exists a).choose
  have hf_spec : ∀ a : V, TP a (f a) := fun a => (hTP_exists a).choose_spec
  have hf_inv : ∀ a : V, f (f a) = a := fun a => hTP_uniq (hf_spec (f a)) (hTP_symm (hf_spec a))
  have hf_comm : ∀ (g : G ≃g G) (z : V), g (f z) = f (g z) := fun g z =>
    hTP_uniq (hTP_iso g (hf_spec z)) (hf_spec (g z))
  let σ : G ≃g G :=
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      map_rel_iff' := by
        intro x y
        constructor
        · intro hxy
          have := hTP_adj (hf_spec (f x)) (hf_spec (f y)) hxy
          rwa [hf_inv, hf_inv] at this
        · intro hxy
          exact hTP_adj (hf_spec x) (hf_spec y) hxy }
  have hσ_ne1 : σ ≠ 1 := by
    intro h1
    have hfx : f a0 = a0 := congrArg (fun (φ : G ≃g G) => φ a0) h1
    exact hTP_ne (hf_spec a0) hfx.symm
  exact hinv ⟨σ, hσ_ne1, hf_inv, fun x y =>
    let ⟨g, hg⟩ := hvt x y
    ⟨g, hg, hf_comm g⟩⟩

private lemma no_antipodal_spoke_chord {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hinv : ¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z)))
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i))
    (i : Fin 6) : ¬ G.Adj (w i) (w (i + 3)) := by
  intro hadj
  have hci : ∀ a b : Fin 6, a ≠ b → c a ≠ c b := fun a b h heq => h (c.injective heq)
  have hwi : w i ≠ w (i + 3) := fun h => fin6_ne_add3 i (w.injective h)
  obtain ⟨s01, s02, s03, s04, s05, s12, s13, s14, s15, s23, s24, s25, s34, s35, s45⟩ := fin6_ne_shifts i
  have hnd : ([c i, c (i + 3), c (i + 1), c (i + 5), w i, c (i + 2), c (i + 4), w (i + 3)] : List V).Nodup := by
    simp [hdisj, fun a b => (hdisj a b).symm, hwi,
      hci _ _ s03, hci _ _ s01, hci _ _ s05, hci _ _ s02, hci _ _ s04,
      hci _ _ s13.symm, hci _ _ s35, hci _ _ s23.symm, hci _ _ s34,
      hci _ _ s15, hci _ _ s12, hci _ _ s14, hci _ _ s25.symm, hci _ _ s45.symm, hci _ _ s24]
  have e01 : G.Adj (c i) (c (i + 1)) := copy6_adj c i
  have e12 : G.Adj (c (i + 1)) (c (i + 2)) := by
    have h := copy6_adj c (i + 1); rwa [fin6_add1_add1 i] at h
  have e23 : G.Adj (c (i + 2)) (c (i + 3)) := by
    have h := copy6_adj c (i + 2); rwa [fin6_add2_add1 i] at h
  have e05 : G.Adj (c i) (c (i + 5)) := copy6_adj_prev c i
  have e54 : G.Adj (c (i + 5)) (c (i + 4)) := by
    have h := (copy6_adj c (i + 4)).symm; rwa [fin6_add4_add1 i] at h
  have e43 : G.Adj (c (i + 4)) (c (i + 3)) := by
    have h := (copy6_adj c (i + 3)).symm; rwa [fin6_add3_add1 i] at h
  exact no_theta333 hdeg hvt htf hc4 hc8 hinv hnd
    e01 e12 e23 e05 e54 e43 (hspoke i) hadj (hspoke (i + 3)).symm

private lemma collar_indep {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hinv : ¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z)))
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i))
    (hant : ∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) :
    ∀ i j : Fin 6, ¬ G.Adj (w i) (w j) := by
  intro i j hadj
  have hj := hant i j hadj
  subst hj
  exact no_antipodal_spoke_chord hdeg hvt htf hc4 hc8 hinv c w hdisj hspoke i hadj

/- Theorem 2: No two distinct 6-cycles share a 2-edge path -/

private lemma no_shared_path2 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (c1 c2 : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c1 i ≠ w j) (hspoke : ∀ i, G.Adj (c1 i) (w i))
    (hindep : ∀ i j : Fin 6, ¬ G.Adj (w i) (w j))
    (hext : ∀ u : V, (∀ i, u ≠ c1 i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)
    (h0 : c1 0 = c2 0) (h1 : c1 1 = c2 1) (h2 : c1 2 = c2 2) :
    Set.range c1 = Set.range c2 := by
  have hnb2 := collar_nbr_cases hdeg c1 w hdisj hspoke 2 (c2 3) (h2 ▸ copy6_adj c2 2)
  have hnb0 := collar_nbr_cases hdeg c1 w hdisj hspoke 0 (c2 5) (h0 ▸ copy6_adj_prev c2 0)
  have h23_ne : c2 3 ≠ c1 1 := fun h => absurd (c2.injective (h.trans h1)) (by decide)
  have h05_ne : c2 5 ≠ c1 1 := fun h => absurd (c2.injective (h.trans h1)) (by decide)
  have h3_or : c2 3 = c1 3 ∨ c2 3 = w 2 := by
    rcases hnb2 with h | h | h
    · exact Or.inl h
    · exact absurd h (by simpa using h23_ne)
    · exact Or.inr h
  have h5_or : c2 5 = c1 5 ∨ c2 5 = w 0 := by
    rcases hnb0 with h | h | h
    · exact absurd h (by simpa using h05_ne)
    · exact Or.inl h
    · exact Or.inr h
  have h34 : G.Adj (c2 3) (c2 4) := copy6_adj c2 3
  have h45 : G.Adj (c2 4) (c2 5) := copy6_adj c2 4
  rcases h3_or with h3 | h3 <;> rcases h5_or with h5 | h5
  · have hnb3 := collar_nbr_cases hdeg c1 w hdisj hspoke 3 (c2 4) (h3 ▸ h34)
    have h4_ne2 : c2 4 ≠ c1 2 := fun h => absurd (c2.injective (h.trans h2)) (by decide)
    rcases hnb3 with h4 | h4 | h4
    · ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨0, h0.symm⟩
        · exact ⟨1, h1.symm⟩
        · exact ⟨2, h2.symm⟩
        · exact ⟨3, h3⟩
        · exact ⟨4, h4⟩
        · exact ⟨5, h5⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
        · exact ⟨3, h3.symm⟩
        · exact ⟨4, h4.symm⟩
        · exact ⟨5, h5.symm⟩
    · exact absurd h4 (by simpa using h4_ne2)
    · have hnb5 := collar_nbr_cases hdeg c1 w hdisj hspoke 5 (w 3) (h5 ▸ h4 ▸ h45.symm)
      rcases hnb5 with h | h | h
      · exact (hdisj _ _ h.symm).elim
      · exact (hdisj _ _ h.symm).elim
      · exact absurd (w.injective h) (by decide)
  · have hnb3 := collar_nbr_cases hdeg c1 w hdisj hspoke 3 (c2 4) (h3 ▸ h34)
    have h4_ne2 : c2 4 ≠ c1 2 := fun h => absurd (c2.injective (h.trans h2)) (by decide)
    rcases hnb3 with h4 | h4 | h4
    · have hnb4 := collar_nbr_cases hdeg c1 w hdisj hspoke 4 (w 0) (h4 ▸ h5 ▸ h45)
      rcases hnb4 with h | h | h
      · exact (hdisj _ _ h.symm).elim
      · exact (hdisj _ _ h.symm).elim
      · exact absurd (w.injective h) (by decide)
    · exact absurd h4 (by simpa using h4_ne2)
    · exact (hindep 3 0 (h4 ▸ h5 ▸ h45)).elim
  · have hnb5 := collar_nbr_cases hdeg c1 w hdisj hspoke 5 (c2 4) (h5 ▸ h45.symm)
    have h4_ne0 : c2 4 ≠ c1 0 := fun h => absurd (c2.injective (h.trans h0)) (by decide)
    rcases hnb5 with h4 | h4 | h4
    · exact absurd h4 (by simpa using h4_ne0)
    · have hnb4 := collar_nbr_cases hdeg c1 w hdisj hspoke 4 (w 2) (h4 ▸ h3 ▸ h34.symm)
      rcases hnb4 with h | h | h
      · exact (hdisj _ _ h.symm).elim
      · exact (hdisj _ _ h.symm).elim
      · exact absurd (w.injective h) (by decide)
    · exact (hindep 2 5 (h3 ▸ h4 ▸ h34)).elim
  · have h4_not_w : ∀ i : Fin 6, c2 4 ≠ w i := fun i hi =>
      hindep 2 i (h3 ▸ hi ▸ h34)
    have h4_not_c : ∀ i : Fin 6, c2 4 ≠ c1 i := by
      intro i hi
      have hnbi := collar_nbr_cases hdeg c1 w hdisj hspoke i (w 2) (hi ▸ h3 ▸ h34.symm)
      have hi2 : i = 2 := by
        rcases hnbi with h | h | h
        · exact (hdisj _ _ h.symm).elim
        · exact (hdisj _ _ h.symm).elim
        · exact (w.injective h).symm
      subst hi2
      exact absurd (c2.injective (hi.trans h2)) (by decide)
    exact absurd (hext (c2 4) h4_not_c h4_not_w 2 0 (h3 ▸ h34.symm) (h5 ▸ h45)) (by decide)

private lemma hex_on_spoke {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i))
    (hindep : ∀ i j : Fin 6, ¬ G.Adj (w i) (w j))
    (hext : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)
    (i : Fin 6) (h : (cycleGraph 6).Copy G)
    (hh0 : h 0 = c (i + 1)) (hh1 : h 1 = c i) (hh2 : h 2 = w i) :
    h 5 = w (i + 1) ∧
    (∀ k : Fin 6, h 3 ≠ c k) ∧ (∀ k : Fin 6, h 3 ≠ w k) ∧
    (∀ k : Fin 6, h 4 ≠ c k) ∧ (∀ k : Fin 6, h 4 ≠ w k) := by
  have h5_nbr := collar_nbr_cases hdeg c w hdisj hspoke (i + 1) (h 5)
    (hh0 ▸ copy6_adj_prev h 0)
  have h5_ne_ci : h 5 ≠ c i := fun heq => absurd (h.injective (heq.trans hh1.symm)) (by decide)
  have h5_eq : h 5 = w (i + 1) := by
    rcases h5_nbr with h5 | h5 | h5
    · obtain ⟨c', hc', hrc'⟩ := copy6_rotate c i
      obtain ⟨hr, hhr, hrr⟩ := copy6_rev h
      obtain ⟨h', hh', hrh'⟩ := copy6_rotate hr 5
      have ha0 : c' 0 = h' 0 := by
        rw [hc' 0, hh' 0, hhr, fin6_zero_add i, show -((0 : Fin 6) + 5) = 1 by decide, hh1]
      have ha1 : c' 1 = h' 1 := by
        rw [hc' 1, hh' 1, hhr, fin6_one_add i, show -((1 : Fin 6) + 5) = 0 by decide, hh0]
      have ha2 : c' 2 = h' 2 := by
        rw [hc' 2, hh' 2, hhr, fin6_two_add i, show -((2 : Fin 6) + 5) = 5 by decide, h5]
      let w' : Fin 6 ↪ V := ⟨fun a => w (a + i), fun a b hab => add_right_cancel (w.injective hab)⟩
      have hw'd : ∀ a b, c' a ≠ w' b := fun a b => by
        rw [hc' a]; exact hdisj (a + i) (b + i)
      have hw's : ∀ a, G.Adj (c' a) (w' a) := fun a => by
        rw [hc' a]; exact hspoke (a + i)
      have hw'i : ∀ a b, ¬ G.Adj (w' a) (w' b) := fun a b => hindep (a + i) (b + i)
      have hw'e : ∀ u, (∀ a, u ≠ c' a) → (∀ a, u ≠ w' a) →
          ∀ a b, G.Adj u (w' a) → G.Adj u (w' b) → b = a ∨ b = a + 3 := by
        intro u huc huw a b ha hb
        have huc' : ∀ k, u ≠ c k := fun k => by
          have := huc (k - i)
          rw [hc' (k - i), fin6_sub_add k i] at this
          exact this
        have huw' : ∀ k, u ≠ w k := fun k => by
          have := huw (k - i)
          change u ≠ w (k - i + i) at this
          rwa [fin6_sub_add k i] at this
        exact fin6_add_anti a b i (hext u huc' huw' (a + i) (b + i) ha hb)
      have hrange := no_shared_path2 hdeg c' h' w' hw'd hw's hw'i hw'e ha0 ha1 ha2
      rw [hrc', hrh', hrr] at hrange
      have hwi : w i ∈ Set.range c := by rw [hrange]; exact ⟨2, hh2⟩
      obtain ⟨j, hj⟩ := hwi
      exact (hdisj j i hj).elim
    · rw [fin6_add1_add5 i] at h5
      exact absurd h5 h5_ne_ci
    · exact h5
  have h3_adj : G.Adj (w i) (h 3) := hh2 ▸ copy6_adj h 2
  have h4_adj : G.Adj (h 4) (w (i + 1)) := h5_eq ▸ copy6_adj h 4
  have h3_nw : ∀ k : Fin 6, h 3 ≠ w k := fun k hk => hindep i k (hk ▸ h3_adj)
  have h4_nw : ∀ k : Fin 6, h 4 ≠ w k := fun k hk => hindep k (i + 1) (hk ▸ h4_adj)
  have h3_nc : ∀ k : Fin 6, h 3 ≠ c k := by
    intro k hk
    have hnb := collar_nbr_cases hdeg c w hdisj hspoke k (w i) (hk ▸ h3_adj.symm)
    rcases hnb with h' | h' | h'
    · exact (hdisj _ _ h'.symm).elim
    · exact (hdisj _ _ h'.symm).elim
    · have hki : i = k := w.injective h'
      subst hki
      exact absurd (h.injective (hk.trans hh1.symm)) (by decide)
  have h4_nc : ∀ k : Fin 6, h 4 ≠ c k := by
    intro k hk
    have hnb := collar_nbr_cases hdeg c w hdisj hspoke k (w (i + 1)) (hk ▸ h4_adj)
    rcases hnb with h' | h' | h'
    · exact (hdisj _ _ h'.symm).elim
    · exact (hdisj _ _ h'.symm).elim
    · have hki : i + 1 = k := w.injective h'
      subst hki
      exact absurd (h.injective (hk.trans hh0.symm)) (by decide)
  exact ⟨h5_eq, h3_nc, h3_nw, h4_nc, h4_nw⟩

/- Theorem 3: Complete elimination of the `c = 3` honeycomb case via twin-rotation `16`-cycle -/

private lemma sixteen_cycle_or_opp_collapse {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hcollar_indep : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i))
    (hindep : ∀ i j : Fin 6, ¬ G.Adj (w i) (w j))
    (hext : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)
    (h_all : ∀ v x y : V, G.Adj v x → G.Adj v y → x ≠ y →
      ∃ h : (cycleGraph 6).Copy G, h 0 = x ∧ h 1 = v ∧ h 2 = y) :
    cycleGraph 16 ⊑ G ∨
      ∃ h2 : (cycleGraph 6).Copy G,
        h2 0 = c 5 ∧ h2 1 = c 0 ∧ h2 2 = w 0 ∧ h2 5 = w 5 ∧
        G.Adj (h2 3) (w 0) ∧ G.Adj (h2 3) (w 3) ∧
        G.Adj (h2 4) (w 5) ∧ G.Adj (h2 4) (w 2) := by
  obtain ⟨h1, h10, h11, h12⟩ := h_all (c 0) (c 1) (w 0) (copy6_adj c 0) (hspoke 0) (hdisj 1 0)
  obtain ⟨h15, h13_nc, h13_nw, h14_nc, h14_nw⟩ :=
    hex_on_spoke hdeg c w hdisj hspoke hindep hext 0 h1 h10 h11 h12
  obtain ⟨h3, h30, h31, h32⟩ := h_all (c 2) (c 3) (w 2) (copy6_adj c 2) (hspoke 2) (hdisj 3 2)
  obtain ⟨h35, h33_nc, h33_nw, h34_nc, h34_nw⟩ :=
    hex_on_spoke hdeg c w hdisj hspoke hindep hext 2 h3 h30 h31 h32
  obtain ⟨cr, hcr, _⟩ := copy6_rev c
  let wr : Fin 6 ↪ V := ⟨fun i => w (-i), fun i j hij => neg_inj.mp (w.injective hij)⟩
  have hwr_d : ∀ i j, cr i ≠ wr j := fun i j => by rw [hcr]; exact hdisj (-i) (-j)
  have hwr_s : ∀ i, G.Adj (cr i) (wr i) := fun i => by rw [hcr]; exact hspoke (-i)
  have hwr_i : ∀ i j, ¬ G.Adj (wr i) (wr j) := fun i j => hindep (-i) (-j)
  have hwr_e : ∀ u, (∀ i, u ≠ cr i) → (∀ i, u ≠ wr i) →
      ∀ i j, G.Adj u (wr i) → G.Adj u (wr j) → j = i ∨ j = i + 3 := by
    intro u huc huw i j hi hj
    have huc' : ∀ k, u ≠ c k := fun k => by
      have := huc (-k); rw [hcr, fin6_neg_neg k] at this; exact this
    have huw' : ∀ k, u ≠ w k := fun k => by
      have := huw (-k); change u ≠ w (- -k) at this; rwa [fin6_neg_neg k] at this
    exact fin6_neg_anti i j (hext u huc' huw' (-i) (-j) hi hj)
  have e05 : G.Adj (c 0) (c 5) := copy6_adj_prev c 0
  obtain ⟨h2, h20, h21, h22⟩ := h_all (c 0) (c 5) (w 0) e05 (hspoke 0) (hdisj 5 0)
  have h20' : h2 0 = cr (0 + 1) := by rw [h20, hcr]; rfl
  have h21' : h2 1 = cr 0 := by rw [h21, hcr]; rfl
  have h22' : h2 2 = wr 0 := by rw [h22]; rfl
  obtain ⟨h25', h23_nc', h23_nw', h24_nc', h24_nw'⟩ :=
    hex_on_spoke hdeg cr wr hwr_d hwr_s hwr_i hwr_e 0 h2 h20' h21' h22'
  have h25 : h2 5 = w 5 := by
    change h2 5 = w (-(0 + 1)) at h25'
    rwa [show -((0 : Fin 6) + 1) = 5 by decide] at h25'
  have h23_nc : ∀ k, h2 3 ≠ c k := fun k => by
    have := h23_nc' (-k); rw [hcr, fin6_neg_neg k] at this; exact this
  have h23_nw : ∀ k, h2 3 ≠ w k := fun k => by
    have := h23_nw' (-k); change h2 3 ≠ w (- -k) at this; rwa [fin6_neg_neg k] at this
  have h24_nc : ∀ k, h2 4 ≠ c k := fun k => by
    have := h24_nc' (-k); rw [hcr, fin6_neg_neg k] at this; exact this
  have h24_nw : ∀ k, h2 4 ≠ w k := fun k => by
    have := h24_nw' (-k); change h2 4 ≠ w (- -k) at this; rwa [fin6_neg_neg k] at this
  let b1 := h1 3; let a1 := h1 4
  let b5 := h2 3; let a5 := h2 4
  let b3 := h3 3; let a3 := h3 4
  have eb1 : G.Adj (w 0) b1 := h12 ▸ copy6_adj h1 2
  have eba1 : G.Adj b1 a1 := copy6_adj h1 3
  have ea1 : G.Adj a1 (w 1) := by simpa [h15] using copy6_adj h1 4
  have eb5 : G.Adj (w 0) b5 := h22 ▸ copy6_adj h2 2
  have eba5 : G.Adj b5 a5 := copy6_adj h2 3
  have ea5 : G.Adj a5 (w 5) := h25 ▸ copy6_adj h2 4
  have eb3 : G.Adj (w 2) b3 := h32 ▸ copy6_adj h3 2
  have eba3 : G.Adj b3 a3 := copy6_adj h3 3
  have ea3 : G.Adj a3 (w 3) := by simpa [h35] using copy6_adj h3 4
  -- Pairwise distinctness of {b1, a1, b5, a5, b3, a3} without bipartiteness
  have hb3_b1 : b3 ≠ b1 := fun heq =>
    absurd (hext b3 h33_nc h33_nw 2 0 eb3.symm (heq ▸ eb1.symm)) (by decide)
  have hb3_b5 : b3 ≠ b5 := fun heq =>
    absurd (hext b3 h33_nc h33_nw 2 0 eb3.symm (heq ▸ eb5.symm)) (by decide)
  have ha3_a1 : a3 ≠ a1 := fun heq =>
    absurd (hext a3 h34_nc h34_nw 3 1 ea3 (heq ▸ ea1)) (by decide)
  have ha3_a5 : a3 ≠ a5 := fun heq =>
    absurd (hext a3 h34_nc h34_nw 3 5 ea3 (heq ▸ ea5)) (by decide)
  have ha5_a1 : a5 ≠ a1 := fun heq =>
    absurd (hext a5 h24_nc h24_nw 5 1 ea5 (heq ▸ ea1)) (by decide)
  have hb5_a1 : b5 ≠ a1 := fun heq =>
    absurd (hext b5 h23_nc h23_nw 0 1 eb5.symm (heq ▸ ea1)) (by decide)
  have hb1_a5 : b1 ≠ a5 := fun heq =>
    absurd (hext b1 h13_nc h13_nw 0 5 eb1.symm (heq ▸ ea5)) (by decide)
  have hb3_a1 : b3 ≠ a1 := fun heq =>
    absurd (hext b3 h33_nc h33_nw 2 1 eb3.symm (heq ▸ ea1)) (by decide)
  have hb1_a3 : b1 ≠ a3 := by
    intro heq
    have hw03 : w 0 ≠ w 3 := fun h => absurd (w.injective h) (by decide)
    have hallb1 := cubic_three_nbrs hdeg eb1.symm (heq ▸ ea3) eba1 hw03 (h14_nw 0).symm (h14_nw 3).symm
    rcases hallb1 b3 (heq ▸ eba3.symm) with h | h | h
    · exact h33_nw 0 h
    · exact h33_nw 3 h
    · exact hb3_a1 h
  have hb1_b5 : b1 ≠ b5 := by
    intro heq
    obtain ⟨h1', hh1', hr1'⟩ := copy6_rotate h1 1
    obtain ⟨h2', hh2', hr2'⟩ := copy6_rotate h2 1
    obtain ⟨wh1, hwh1d, hwh1s, hwh1i, hwh1e⟩ := hcollar_indep h1'
    have h0' : h1' 0 = h2' 0 := by rw [hh1' 0, hh2' 0]; exact h11.trans h21.symm
    have h1'eq : h1' 1 = h2' 1 := by rw [hh1' 1, hh2' 1]; exact h12.trans h22.symm
    have h2'eq : h1' 2 = h2' 2 := by rw [hh1' 2, hh2' 2]; exact heq
    have hr := no_shared_path2 hdeg h1' h2' wh1 hwh1d hwh1s hwh1i hwh1e h0' h1'eq h2'eq
    rw [hr1', hr2'] at hr
    have hc1_mem : c 1 ∈ Set.range h2 := by rw [← hr]; exact ⟨0, h10⟩
    obtain ⟨j, hj⟩ := hc1_mem
    fin_cases j
    · exact absurd (c.injective (hj.symm.trans h20)) (by decide)
    · exact absurd (c.injective (hj.symm.trans h21)) (by decide)
    · exact hdisj 1 0 (hj.symm.trans h22)
    · exact h23_nc 1 hj
    · exact h24_nc 1 hj
    · exact hdisj 1 5 (hj.symm.trans h25)
  by_cases hcoll : b5 = a3
  · right
    have hw03 : w 0 ≠ w 3 := fun h => absurd (w.injective h) (by decide)
    have hallb5 := cubic_three_nbrs hdeg eb5.symm (hcoll ▸ ea3) eba5 hw03 (h24_nw 0).symm (h24_nw 3).symm
    have ha5_eq_b3 : b3 = a5 := by
      rcases hallb5 b3 (hcoll ▸ eba3.symm) with h | h | h
      · exact (h33_nw 0 h).elim
      · exact (h33_nw 3 h).elim
      · exact h
    exact ⟨h2, h20, h21, h22, h25, eb5.symm,
      by change G.Adj b5 (w 3); rw [hcoll]; exact ea3,
      ea5,
      by change G.Adj a5 (w 2); rw [← ha5_eq_b3]; exact eb3.symm⟩
  · left
    have hb3_a5 : b3 ≠ a5 := by
      intro heq
      have hw25 : w 2 ≠ w 5 := fun h => absurd (w.injective h) (by decide)
      have hallb3 := cubic_three_nbrs hdeg eb3.symm (heq ▸ ea5) eba3 hw25 (h34_nw 2).symm (h34_nw 5).symm
      rcases hallb3 b5 (heq ▸ eba5.symm) with h | h | h
      · exact h23_nw 2 h
      · exact h23_nw 5 h
      · exact hcoll h
    have hci : ∀ i j : Fin 6, i ≠ j → c i ≠ c j := fun i j hij h => hij (c.injective h)
    have hwi : ∀ i j : Fin 6, i ≠ j → w i ≠ w j := fun i j hij h => hij (w.injective h)
    have hb3_nc : ∀ k, b3 ≠ c k := h33_nc
    have hb3_nw : ∀ k, b3 ≠ w k := h33_nw
    have ha3_nc : ∀ k, a3 ≠ c k := h34_nc
    have ha3_nw : ∀ k, a3 ≠ w k := h34_nw
    have ha5_nc : ∀ k, a5 ≠ c k := h24_nc
    have ha5_nw : ∀ k, a5 ≠ w k := h24_nw
    have hb5_nc : ∀ k, b5 ≠ c k := h23_nc
    have hb5_nw : ∀ k, b5 ≠ w k := h23_nw
    have hb1_nc : ∀ k, b1 ≠ c k := h13_nc
    have hb1_nw : ∀ k, b1 ≠ w k := h13_nw
    have ha1_nc : ∀ k, a1 ≠ c k := h14_nc
    have ha1_nw : ∀ k, a1 ≠ w k := h14_nw
    have hnd16 : ([c 1, c 2, w 2, b3, a3, w 3, c 3, c 4, c 5, w 5, a5, b5, w 0, b1, a1, w 1] : List V).Nodup := by
      simp [hci 1 2 (by decide), hci 1 3 (by decide), hci 1 4 (by decide), hci 1 5 (by decide),
            hci 2 3 (by decide), hci 2 4 (by decide), hci 2 5 (by decide),
            hci 3 4 (by decide), hci 3 5 (by decide), hci 4 5 (by decide),
            hwi 2 3 (by decide), hwi 2 5 (by decide), hwi 2 0 (by decide), hwi 2 1 (by decide),
            hwi 3 5 (by decide), hwi 3 0 (by decide), hwi 3 1 (by decide),
            hwi 5 0 (by decide), hwi 5 1 (by decide), hwi 0 1 (by decide),
            hdisj, fun i j => (hdisj i j).symm,
            hb3_nc, fun k => (hb3_nc k).symm, hb3_nw, fun k => (hb3_nw k).symm,
            ha3_nc, fun k => (ha3_nc k).symm, ha3_nw, fun k => (ha3_nw k).symm,
            fun k => (ha5_nc k).symm, ha5_nw, fun k => (ha5_nw k).symm,
            fun k => (hb5_nc k).symm, hb5_nw, fun k => (hb5_nw k).symm,
            fun k => (hb1_nc k).symm, hb1_nw, fun k => (hb1_nw k).symm,
            fun k => (ha1_nc k).symm, ha1_nw, fun k => (ha1_nw k).symm,
            hb3_b1, hb3_b5, hb1_b5.symm,
            ha3_a1, ha3_a5, ha5_a1,
            eba3.ne, hb3_a5, hb3_a1,
            eba5.ne.symm, hb5_a1,
            eba1.ne,
            (Ne.symm hcoll), (Ne.symm hb1_a3), (Ne.symm hb1_a5)]
    exact copy16_of_sixteen
      (c 1) (c 2) (w 2) b3 a3 (w 3) (c 3) (c 4) (c 5) (w 5) a5 b5 (w 0) b1 a1 (w 1)
      (copy6_adj c 1) (hspoke 2) eb3 eba3 ea3 (hspoke 3).symm
      (copy6_adj c 3) (copy6_adj c 4) (hspoke 5) ea5.symm eba5.symm eb5.symm
      eb1 eba1 ea1 (hspoke 1).symm hnd16

private lemma sixteen_cycle_of_all_pairs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hpair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (hcollar_indep : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (c : (cycleGraph 6).Copy G)
    (h_all : ∀ v x y : V, G.Adj v x → G.Adj v y → x ≠ y →
      ∃ h : (cycleGraph 6).Copy G, h 0 = x ∧ h 1 = v ∧ h 2 = y) :
    cycleGraph 16 ⊑ G := by
  obtain ⟨w, hdisj, hspoke, hindep, hext⟩ := hcollar_indep c
  rcases sixteen_cycle_or_opp_collapse hdeg hcollar_indep c w hdisj hspoke hindep hext h_all with
    hc16 | ⟨h2, h20, h21, h22, h25, eh23_w0, eh23_w3, _, _⟩
  · exact hc16
  · -- Rotate c by +1; opposite collapse there shares common neighbor of w 0 and w 3, contradicting hpair!
    obtain ⟨c', hc', _⟩ := copy6_rotate c 1
    let w' : Fin 6 ↪ V := ⟨fun i => w (i + 1), fun i j hij => add_right_cancel (w.injective hij)⟩
    have hw'd : ∀ i j, c' i ≠ w' j := fun i j => by rw [hc' i]; exact hdisj (i + 1) (j + 1)
    have hw's : ∀ i, G.Adj (c' i) (w' i) := fun i => by rw [hc' i]; exact hspoke (i + 1)
    have hw'i : ∀ i j, ¬ G.Adj (w' i) (w' j) := fun i j => hindep (i + 1) (j + 1)
    have hw'e : ∀ u, (∀ i, u ≠ c' i) → (∀ i, u ≠ w' i) →
        ∀ i j, G.Adj u (w' i) → G.Adj u (w' j) → j = i ∨ j = i + 3 := by
      intro u huc huw i j hi hj
      have huc' : ∀ k, u ≠ c k := fun k => by
        have := huc (k - 1); rw [hc' (k - 1), fin6_sub_add k 1] at this; exact this
      have huw' : ∀ k, u ≠ w k := fun k => by
        have := huw (k - 1); change u ≠ w (k - 1 + 1) at this; rwa [fin6_sub_add k 1] at this
      exact fin6_add_anti i j 1 (hext u huc' huw' (i + 1) (j + 1) hi hj)
    rcases sixteen_cycle_or_opp_collapse hdeg hcollar_indep c' w' hw'd hw's hw'i hw'e h_all with
      hc16' | ⟨h2', h2'0, h2'1, _, h2'5, _, _, eh2'4_w0, eh2'4_w3⟩
    · exact hc16'
    · exfalso
      have hw03 : w 0 ≠ w 3 := fun h => absurd (w.injective h) (by decide)
      have eh2'4_w0' : G.Adj (w 0) (h2' 4) := by
        change G.Adj (h2' 4) (w ((5 : Fin 6) + 1)) at eh2'4_w0
        rw [show (5 : Fin 6) + 1 = 0 by decide] at eh2'4_w0
        exact eh2'4_w0.symm
      have eh2'4_w3' : G.Adj (w 3) (h2' 4) := by
        change G.Adj (h2' 4) (w ((2 : Fin 6) + 1)) at eh2'4_w3
        rw [show (2 : Fin 6) + 1 = 3 by decide] at eh2'4_w3
        exact eh2'4_w3.symm
      have heq_u : h2' 4 = h2 3 :=
        common_nbr_eq hpair hw03 eh2'4_w0' eh2'4_w3' eh23_w0.symm eh23_w3.symm
      have h2'0_c0 : h2' 0 = c 0 := by
        rw [h2'0, hc' 5, show (5 : Fin 6) + 1 = 0 by decide]
      have h2'1_c1 : h2' 1 = c 1 := by
        rw [h2'1, hc' 0, show (0 : Fin 6) + 1 = 1 by decide]
      have h2'5_w0 : h2' 5 = w 0 := by
        rw [h2'5]; change w ((5 : Fin 6) + 1) = w 0; rw [show (5 : Fin 6) + 1 = 0 by decide]
      obtain ⟨h2a, hh2a, hr2a⟩ := copy6_rotate h2 1
      obtain ⟨h2'r, hh2'r, hr2'r⟩ := copy6_rev h2'
      obtain ⟨wh2a, hwhd, hwhs, hwhi, hwhe⟩ := hcollar_indep h2a
      have ha0 : h2a 0 = h2'r 0 := by
        rw [hh2a 0, hh2'r 0, show (0 : Fin 6) + 1 = 1 by decide, show -(0 : Fin 6) = 0 by decide, h21, h2'0_c0]
      have ha1 : h2a 1 = h2'r 1 := by
        rw [hh2a 1, hh2'r 1, show (1 : Fin 6) + 1 = 2 by decide, show -(1 : Fin 6) = 5 by decide, h22, h2'5_w0]
      have ha2 : h2a 2 = h2'r 2 := by
        rw [hh2a 2, hh2'r 2, show (2 : Fin 6) + 1 = 3 by decide, show -(2 : Fin 6) = 4 by decide, heq_u]
      have hr := no_shared_path2 hdeg h2a h2'r wh2a hwhd hwhs hwhi hwhe ha0 ha1 ha2
      rw [hr2a, hr2'r] at hr
      have hc1_mem : c 1 ∈ Set.range h2 := by rw [hr]; exact ⟨1, h2'1_c1⟩
      obtain ⟨j, hj⟩ := hc1_mem
      have h3_nc : h2 3 ≠ c 1 := by
        intro h
        have hnb := collar_nbr_cases hdeg c w hdisj hspoke 1 (w 0) (h ▸ eh23_w0)
        rcases hnb with h' | h' | h'
        · exact hdisj _ _ h'.symm
        · exact hdisj _ _ h'.symm
        · exact absurd (w.injective h') (by decide)
      have h4_nc : h2 4 ≠ c 1 := by
        intro h
        have e54 : G.Adj (w 5) (h2 4) := h25 ▸ (copy6_adj h2 4).symm
        have hnb := collar_nbr_cases hdeg c w hdisj hspoke 1 (w 5) (h ▸ e54.symm)
        rcases hnb with h' | h' | h'
        · exact hdisj _ _ h'.symm
        · exact hdisj _ _ h'.symm
        · exact absurd (w.injective h') (by decide)
      fin_cases j
      · exact absurd (c.injective (hj.symm.trans h20)) (by decide)
      · exact absurd (c.injective (hj.symm.trans h21)) (by decide)
      · exact hdisj 1 0 (hj.symm.trans h22)
      · exact h3_nc hj
      · exact h4_nc hj
      · exact hdisj 1 5 (hj.symm.trans h25)

/- Branch 1 (`H1`, disjoint hexagons) structural lemmas -/

private lemma parallel_spokes_23_only {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc5 : ¬ cycleGraph 5 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    (a1 a2 : (cycleGraph 6).Copy G) (hne : Set.range a1 ≠ Set.range a2)
    (e0 : G.Adj (a1 0) (a2 0))
    (di dj : Fin 6) (ed : G.Adj (a1 di) (a2 dj)) :
    (di = 0 ∧ dj = 0) ∨
    ((di = 2 ∨ di = 4) ∧ dj = 3) ∨
    (di = 3 ∧ (dj = 2 ∨ dj = 4)) := by
  have hdisj : ∀ x y : Fin 6, a1 x ≠ a2 y := fun x y h => hne (huniq a1 a2 ⟨x, y, h⟩)
  have hai1 : ∀ x y : Fin 6, x ≠ y → a1 x ≠ a1 y := fun x y h heq => h (a1.injective heq)
  have hai2 : ∀ x y : Fin 6, x ≠ y → a2 x ≠ a2 y := fun x y h heq => h (a2.injective heq)
  have no_mixed_c6 : ∀ (v0 v1 v2 v3 v4 v5 : V),
      G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 → G.Adj v4 v5 → G.Adj v5 v0 →
      ([v0, v1, v2, v3, v4, v5] : List V).Nodup →
      v0 = a1 0 → v1 = a2 0 → False := by
    intro v0 v1 v2 v3 v4 v5 e01 e12 e23 e34 e45 e50 hnd hv0 hv1
    obtain ⟨cm, hm0, hm1, _, _, _, _⟩ := copy6_of_six v0 v1 v2 v3 v4 v5 e01 e12 e23 e34 e45 e50 hnd
    have h1 := huniq a1 cm ⟨0, 0, hv0.symm.trans hm0.symm⟩
    have h2 := huniq cm a2 ⟨1, 0, hm1.trans hv1⟩
    exact hne (h1.trans h2)
  -- Unique external neighbor of a1 0 is a2 0, and of a2 0 is a1 0
  have ha1_0_ext : ∀ j : Fin 6, G.Adj (a1 0) (a2 j) → j = 0 := by
    intro j hj
    have hall := cubic_three_nbrs hdeg (copy6_adj a1 0) (copy6_adj_prev a1 0) e0
      (hai1 1 5 (by decide)) (hdisj 1 0) (hdisj 5 0)
    rcases hall (a2 j) hj with h | h | h
    · exact (hdisj _ j h.symm).elim
    · exact (hdisj _ j h.symm).elim
    · exact a2.injective h
  have ha2_0_ext : ∀ i : Fin 6, G.Adj (a1 i) (a2 0) → i = 0 := by
    intro i hi
    have hall := cubic_three_nbrs hdeg (copy6_adj a2 0) (copy6_adj_prev a2 0) e0.symm
      (hai2 1 5 (by decide)) (hdisj 0 1).symm (hdisj 0 5).symm
    rcases hall (a1 i) hi.symm with h | h | h
    · exact (hdisj i _ h).elim
    · exact (hdisj i _ h).elim
    · exact a1.injective h
  fin_cases di <;> fin_cases dj
  · exact Or.inl ⟨rfl, rfl⟩
  · exact absurd (ha1_0_ext 1 ed) (by decide)
  · exact absurd (ha1_0_ext 2 ed) (by decide)
  · exact absurd (ha1_0_ext 3 ed) (by decide)
  · exact absurd (ha1_0_ext 4 ed) (by decide)
  · exact absurd (ha1_0_ext 5 ed) (by decide)
  · exact absurd (ha2_0_ext 1 ed) (by decide)
  · exact (hc4 (copy4_of_four e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 0).symm
      (hdisj 0 1) (hdisj 1 0).symm)).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 1) (a2 2) (a1 1)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 1 (by decide), hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 1 2 (by decide)]))).elim
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a2 3) (a1 1)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) (copy6_adj a2 2) ed.symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 1 (by decide), hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 0 3 (by decide),
            hai2 1 2 (by decide), hai2 1 3 (by decide), hai2 2 3 (by decide)]) rfl rfl).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 5) (a2 4) (a1 1)
      e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 1 (by decide), hai2 0 5 (by decide), hai2 0 4 (by decide), hai2 5 4 (by decide)]))).elim
  · exact (hc4 (copy4_of_four e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 0).symm
      (hdisj 0 5) (hdisj 1 0).symm)).elim
  · exact absurd (ha2_0_ext 2 ed) (by decide)
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 1) (a1 2) (a1 1)
      e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 2 (by decide), hai1 0 1 (by decide), hai1 2 1 (by decide), hai2 0 1 (by decide)]))).elim
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a1 2) (a1 1)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 2 (by decide), hai1 0 1 (by decide), hai1 2 1 (by decide),
            hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 1 2 (by decide)]) rfl rfl).elim
  · exact Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 5) (a2 4) (a1 2) (a1 1)
      e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 2 (by decide), hai1 0 1 (by decide), hai1 2 1 (by decide),
            hai2 0 5 (by decide), hai2 0 4 (by decide), hai2 5 4 (by decide)]) rfl rfl).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 5) (a1 2) (a1 1)
      e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 2 (by decide), hai1 0 1 (by decide), hai1 2 1 (by decide), hai2 0 5 (by decide)]))).elim
  · exact absurd (ha2_0_ext 3 ed) (by decide)
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a1 3) (a1 2) (a1 1)
      e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 2).symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 3 (by decide), hai1 0 2 (by decide), hai1 0 1 (by decide),
            hai1 3 2 (by decide), hai1 3 1 (by decide), hai1 2 1 (by decide), hai2 0 1 (by decide)]) rfl rfl).elim
  · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
  · exact (hc8 (copy8_of_eight (a1 0) (a2 0) (a2 1) (a2 2) (a2 3) (a1 3) (a1 2) (a1 1)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) (copy6_adj a2 2) ed.symm
      (copy6_adj a1 2).symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 3 (by decide), hai1 0 2 (by decide), hai1 0 1 (by decide),
            hai1 3 2 (by decide), hai1 3 1 (by decide), hai1 2 1 (by decide),
            hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 0 3 (by decide),
            hai2 1 2 (by decide), hai2 1 3 (by decide), hai2 2 3 (by decide)]))).elim
  · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 5) (a1 3) (a1 2) (a1 1)
      e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 2).symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 3 (by decide), hai1 0 2 (by decide), hai1 0 1 (by decide),
            hai1 3 2 (by decide), hai1 3 1 (by decide), hai1 2 1 (by decide), hai2 0 5 (by decide)]) rfl rfl).elim
  · exact absurd (ha2_0_ext 4 ed) (by decide)
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 1) (a1 4) (a1 5)
      e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 4) (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 4 (by decide), hai1 0 5 (by decide), hai1 4 5 (by decide), hai2 0 1 (by decide)]))).elim
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a1 4) (a1 5)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm (copy6_adj a1 4) (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 4 (by decide), hai1 0 5 (by decide), hai1 4 5 (by decide),
            hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 1 2 (by decide)]) rfl rfl).elim
  · exact Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩)
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 5) (a2 4) (a1 4) (a1 5)
      e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm (copy6_adj a1 4) (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 4 (by decide), hai1 0 5 (by decide), hai1 4 5 (by decide),
            hai2 0 5 (by decide), hai2 0 4 (by decide), hai2 5 4 (by decide)]) rfl rfl).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 5) (a1 4) (a1 5)
      e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 4) (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 4 (by decide), hai1 0 5 (by decide), hai1 4 5 (by decide), hai2 0 5 (by decide)]))).elim
  · exact absurd (ha2_0_ext 5 ed) (by decide)
  · exact (hc4 (copy4_of_four e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 5)
      (hdisj 0 1) (hdisj 5 0).symm)).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 1) (a2 2) (a1 5)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 5 (by decide), hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 1 2 (by decide)]))).elim
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a2 3) (a1 5)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) (copy6_adj a2 2) ed.symm (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 5 (by decide), hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 0 3 (by decide),
            hai2 1 2 (by decide), hai2 1 3 (by decide), hai2 2 3 (by decide)]) rfl rfl).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 5) (a2 4) (a1 5)
      e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 5 (by decide), hai2 0 5 (by decide), hai2 0 4 (by decide), hai2 5 4 (by decide)]))).elim
  · exact (hc4 (copy4_of_four e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 5)
      (hdisj 0 5) (hdisj 5 0).symm)).elim

private lemma disjoint_hex_at_most_two_spokes {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc5 : ¬ cycleGraph 5 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    (a1 a2 : (cycleGraph 6).Copy G) (hne : Set.range a1 ≠ Set.range a2)
    (e0 : G.Adj (a1 0) (a2 0))
    (i1 j1 i2 j2 : Fin 6) (e1 : G.Adj (a1 i1) (a2 j1)) (e2 : G.Adj (a1 i2) (a2 j2))
    (hi1 : i1 ≠ 0) (hi2 : i2 ≠ 0) : i1 = i2 := by
  by_contra h12
  have h1 := parallel_spokes_23_only hdeg hc4 hc5 hc8 huniq a1 a2 hne e0 i1 j1 e1
  have h2 := parallel_spokes_23_only hdeg hc4 hc5 hc8 huniq a1 a2 hne e0 i2 j2 e2
  obtain ⟨b1, hb1, hrb1⟩ := copy6_rotate a1 i1
  obtain ⟨b2, hb2, hrb2⟩ := copy6_rotate a2 j1
  have hne' : Set.range b1 ≠ Set.range b2 := by rwa [hrb1, hrb2]
  have eb0 : G.Adj (b1 0) (b2 0) := by rw [hb1 0, hb2 0, fin6_zero_add, fin6_zero_add]; exact e1
  have ebd : G.Adj (b1 (i2 - i1)) (b2 (j2 - j1)) := by
    rw [hb1 (i2 - i1), hb2 (j2 - j1), fin6_sub_add, fin6_sub_add]; exact e2
  have hd := parallel_spokes_23_only hdeg hc4 hc5 hc8 huniq b1 b2 hne' eb0 (i2 - i1) (j2 - j1) ebd
  rcases h1 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact hi1 rfl
  · rcases h2 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hi2 rfl
    · exact h12 rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
  · rcases h2 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hi2 rfl
    · exact absurd hd (by decide)
    · exact h12 rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
  · rcases h2 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hi2 rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact h12 rfl
    · exact h12 rfl
  · rcases h2 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hi2 rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact h12 rfl
    · exact h12 rfl

private lemma same_hex_dist2_index {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧ (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (c d : (cycleGraph 6).Copy G) (hr : Set.range d = Set.range c) (h0 : d 0 = c 0) :
    (d 2 = c 2 ∨ d 2 = c 4) ∧ (d 4 = c 2 ∨ d 4 = c 4) := by
  obtain ⟨w, hdisj, hspoke, _, _⟩ := hcollar c
  have hd_in : ∀ k : Fin 6, ∃ j : Fin 6, d k = c j := fun k => by
    have : d k ∈ Set.range c := by rw [← hr]; exact ⟨k, rfl⟩
    obtain ⟨j, hj⟩ := this; exact ⟨j, hj.symm⟩
  have hstep : ∀ k j : Fin 6, d k = c j → d (k + 1) = c (j + 1) ∨ d (k + 1) = c (j + 5) := by
    intro k j hkj
    have hnb := collar_nbr_cases hdeg c w hdisj hspoke j (d (k + 1)) (hkj ▸ copy6_adj d k)
    rcases hnb with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨m, hm⟩ := hd_in (k + 1)
      exact (hdisj m j (hm.symm.trans h)).elim
  have hd1 : d 1 = c 1 ∨ d 1 = c 5 := by
    simpa using hstep 0 0 h0
  have hstep_prev : ∀ k j : Fin 6, d k = c j → d (k + 5) = c (j + 1) ∨ d (k + 5) = c (j + 5) := by
    intro k j hkj
    have hnb := collar_nbr_cases hdeg c w hdisj hspoke j (d (k + 5)) (hkj ▸ copy6_adj_prev d k)
    rcases hnb with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨m, hm⟩ := hd_in (k + 5)
      exact (hdisj m j (hm.symm.trans h)).elim
  have hd5 : d 5 = c 1 ∨ d 5 = c 5 := by
    simpa using hstep_prev 0 0 h0
  constructor
  · rcases hd1 with h1 | h1
    · rcases hstep 1 1 h1 with h2 | h2
      · exact Or.inl (by simpa using h2)
      · have : d 2 = d 0 := by simpa [h0] using h2
        exact absurd (d.injective this) (by decide)
    · rcases hstep 1 5 h1 with h2 | h2
      · have : d 2 = d 0 := by simpa [h0] using h2
        exact absurd (d.injective this) (by decide)
      · exact Or.inr (by simpa using h2)
  · rcases hd5 with h5 | h5
    · rcases hstep_prev 5 1 h5 with h4 | h4
      · exact Or.inl (by simpa using h4)
      · have : d 4 = d 0 := by simpa [h0] using h4
        exact absurd (d.injective this) (by decide)
    · rcases hstep_prev 5 5 h5 with h4 | h4
      · have : d 4 = d 0 := by simpa [h0] using h4
        exact absurd (d.injective this) (by decide)
      · exact Or.inr (by simpa using h4)

private lemma disjoint_hex_no_parallel_spokes {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc5 : ¬ cycleGraph 5 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧ (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (c1 c2 : (cycleGraph 6).Copy G) (hne : Set.range c1 ≠ Set.range c2)
    (i1 i2 j1 j2 : Fin 6) (e1 : G.Adj (c1 i1) (c2 j1)) (e2 : G.Adj (c1 i2) (c2 j2)) :
    i1 = i2 ∧ j1 = j2 := by
  obtain ⟨a1, ha1, hra1⟩ := copy6_rotate c1 i1
  obtain ⟨a2, ha2, hra2⟩ := copy6_rotate c2 j1
  have hne' : Set.range a1 ≠ Set.range a2 := by rwa [hra1, hra2]
  have e0 : G.Adj (a1 0) (a2 0) := by
    rw [ha1 0, ha2 0, fin6_zero_add, fin6_zero_add]; exact e1
  have ed0 : G.Adj (a1 (i2 - i1)) (a2 (j2 - j1)) := by
    rw [ha1 (i2 - i1), ha2 (j2 - j1), fin6_sub_add, fin6_sub_add]; exact e2
  have kill_23 : ∀ (b1 b2 : (cycleGraph 6).Copy G), Set.range b1 ≠ Set.range b2 →
      G.Adj (b1 0) (b2 0) → (G.Adj (b1 2) (b2 3) ∨ G.Adj (b1 4) (b2 3)) → False := by
    intro b1 b2 hneb eb0 h23
    obtain ⟨g, hg⟩ := hvt (b1 0) (b2 0)
    let d1 : (cycleGraph 6).Copy G := g.toCopy.comp b1
    let d2 : (cycleGraph 6).Copy G := g.toCopy.comp b2
    have hd10 : d1 0 = b2 0 := hg
    have hrd1 : Set.range d1 = Set.range b2 := huniq d1 b2 ⟨0, 0, hd10⟩
    have hd2_disj : ∀ k : Fin 6, d2 0 ≠ b2 k := by
      intro k hk
      have hne_d : Set.range d1 ≠ Set.range d2 := by
        intro hr
        apply hneb
        ext x
        have hx : g x ∈ Set.range d1 ↔ g x ∈ Set.range d2 := by rw [hr]
        simp only [d1, d2, Set.mem_range] at hx ⊢
        constructor
        · rintro ⟨i, hi⟩
          obtain ⟨j, hj⟩ := hx.mp ⟨i, by simpa using congrArg g hi⟩
          exact ⟨j, g.injective (by simpa using hj)⟩
        · rintro ⟨j, hj⟩
          obtain ⟨i, hi⟩ := hx.mpr ⟨j, by simpa using congrArg g hj⟩
          exact ⟨i, g.injective (by simpa using hi)⟩
      exact hne_d (huniq d1 d2 ⟨0, 0, by
        have := huniq b2 d2 ⟨k, 0, hk.symm⟩
        rw [← hrd1] at this
        exact (hne_d this).elim⟩)
    -- Simpler: d2 0 is adjacent to d1 0 = b2 0 and outside Set.range b2, so d2 0 = b1 0!
    have ed12_0 : G.Adj (b2 0) (d2 0) := by
      rw [← hd10]; exact g.map_rel_iff.mpr eb0
    have hallb2 := cubic_three_nbrs hdeg (copy6_adj b2 0) (copy6_adj_prev b2 0) eb0.symm
      (fun h => absurd (b2.injective h) (by decide))
      (fun h => hneb (huniq b1 b2 ⟨0, 1, h.symm⟩))
      (fun h => hneb (huniq b1 b2 ⟨0, 5, h.symm⟩))
    have hd20 : d2 0 = b1 0 := by
      rcases hallb2 (d2 0) ed12_0 with h | h | h
      · exact (hd2_disj 1 h).elim
      · exact (hd2_disj 5 h).elim
      · exact h
    have hrd2 : Set.range d2 = Set.range b1 := huniq d2 b1 ⟨0, 0, hd20⟩
    have hdist2 := same_hex_dist2_index hdeg hcollar b2 d1 hrd1 hd10
    have hd23_in : ∃ l : Fin 6, d2 3 = b1 l := by
      have : d2 3 ∈ Set.range b1 := by rw [← hrd2]; exact ⟨3, rfl⟩
      obtain ⟨l, hl⟩ := this; exact ⟨l, hl.symm⟩
    obtain ⟨l, hl⟩ := hd23_in
    -- Obtain a spoke from b2 k (k ∈ {2, 4}) to b1 l
    have hsp_k : ∃ k : Fin 6, (k = 2 ∨ k = 4) ∧ G.Adj (b2 k) (b1 l) := by
      rcases h23 with e23 | e43
      · have eg : G.Adj (d1 2) (d2 3) := g.map_rel_iff.mpr e23
        rw [hl] at eg
        rcases hdist2.1 with h | h
        · exact ⟨2, Or.inl rfl, h ▸ eg⟩
        · exact ⟨4, Or.inr rfl, h ▸ eg⟩
      · have eg : G.Adj (d1 4) (d2 3) := g.map_rel_iff.mpr e43
        rw [hl] at eg
        rcases hdist2.2 with h | h
        · exact ⟨2, Or.inl rfl, h ▸ eg⟩
        · exact ⟨4, Or.inr rfl, h ▸ eg⟩
    obtain ⟨k, hk24, ek⟩ := hsp_k
    have h3_spoke : ∃ m : Fin 6, G.Adj (b2 3) (b1 m) := by
      rcases h23 with e23 | e43
      · exact ⟨2, e23.symm⟩
      · exact ⟨4, e43.symm⟩
    obtain ⟨m, em⟩ := h3_spoke
    have hkeq3 : k = 3 :=
      disjoint_hex_at_most_two_spokes hdeg hc4 hc5 hc8 huniq b2 b1 hneb.symm eb0.symm
        k l 3 m ek em (by rcases hk24 with rfl | rfl <;> decide) (by decide)
    rcases hk24 with rfl | rfl <;> exact absurd hkeq3 (by decide)
  rcases parallel_spokes_23_only hdeg hc4 hc5 hc8 huniq a1 a2 hne' e0 (i2 - i1) (j2 - j1) ed0 with
    ⟨hi, hj⟩ | ⟨h24, hj3⟩ | ⟨hi3, h24⟩
  · exact ⟨(sub_eq_zero.mp hi).symm, (sub_eq_zero.mp hj).symm⟩
  · exfalso
    apply kill_23 a1 a2 hne' e0
    rw [hj3] at ed0
    rcases h24 with h2 | h4
    · rw [h2] at ed0; exact Or.inl ed0
    · rw [h4] at ed0; exact Or.inr ed0
  · exfalso
    apply kill_23 a2 a1 hne'.symm e0.symm
    rw [hi3] at ed0
    rcases h24 with h2 | h4
    · rw [h2] at ed0; exact Or.inl ed0.symm
    · rw [h4] at ed0; exact Or.inr ed0.symm

private lemma card_dvd_six_of_unique_hex {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcov6 : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2) :
    6 ∣ Fintype.card V := by
  let blk : V → Finset V := fun v => Finset.univ.image (hcov6 v).choose
  have hmem_self : ∀ v : V, v ∈ blk v := fun v =>
    Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, (hcov6 v).choose_spec⟩
  have hblk_card : ∀ v : V, (blk v).card = 6 := fun v => by
    dsimp only [blk]
    have hinj : Function.Injective (fun i : Fin 6 => (hcov6 v).choose i) :=
      fun a b h => (hcov6 v).choose.injective h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hblk_eq : ∀ u v : V, u ∈ blk v → blk u = blk v := by
    intro u v huv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp huv
    have hr := huniq (hcov6 u).choose (hcov6 v).choose ⟨0, j, (hcov6 u).choose_spec.trans hj.symm⟩
    ext x
    simp only [blk, Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp hr x
  let parts : Finset (Finset V) := Finset.univ.image blk
  have hdisj : (parts : Set (Finset V)).PairwiseDisjoint id := by
    intro s hs t ht hst
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    refine Finset.disjoint_left.mpr fun x hxu hxv => hst ?_
    exact (hblk_eq x u hxu).symm.trans (hblk_eq x v hxv)
  have hbiUnion : parts.biUnion id = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨blk v, Finset.mem_image_of_mem blk (Finset.mem_univ v), hmem_self v⟩
  have hcard : Fintype.card V = 6 * parts.card := by
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ = (parts.biUnion id).card := by rw [hbiUnion]
      _ = ∑ s ∈ parts, s.card := Finset.card_biUnion hdisj
      _ = ∑ _s ∈ parts, 6 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
        exact hblk_card v
      _ = 6 * parts.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨parts.card, hcard⟩

private lemma card_ge_42_of_unique_hex {V : Type} [Fintype V] {G : SimpleGraph V}
    (hc6 : cycleGraph 6 ⊑ G)
    (hcov6 : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧ (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (hnopar : ∀ c1 c2 : (cycleGraph 6).Copy G, Set.range c1 ≠ Set.range c2 →
      ∀ i1 i2 j1 j2 : Fin 6, G.Adj (c1 i1) (c2 j1) → G.Adj (c1 i2) (c2 j2) →
        i1 = i2 ∧ j1 = j2) :
    42 ≤ Fintype.card V := by
  obtain ⟨c0⟩ := id hc6
  obtain ⟨w, hdisj, hspoke, _, _⟩ := hcollar c0
  let hex : Option (Fin 6) → (cycleGraph 6).Copy G
    | none => c0
    | some i => (hcov6 (w i)).choose
  let sets : Option (Fin 6) → Finset V := fun t => Finset.univ.image (hex t)
  have hcard6 : ∀ t : Option (Fin 6), (sets t).card = 6 := fun t => by
    dsimp only [sets]
    have hinj : Function.Injective (fun i : Fin 6 => (hex t) i) :=
      fun a b h => (hex t).injective h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hrange_ne : ∀ t1 t2 : Option (Fin 6), t1 ≠ t2 → Set.range (hex t1) ≠ Set.range (hex t2) := by
    intro t1 t2 hne hreq
    cases t1 with
    | none =>
      cases t2 with
      | none => exact hne rfl
      | some j =>
        have hwj : w j ∈ Set.range c0 := by
          rw [show c0 = hex none from rfl, hreq]
          exact ⟨0, (hcov6 (w j)).choose_spec⟩
        obtain ⟨k, hk⟩ := hwj
        exact hdisj k j hk
    | some i =>
      cases t2 with
      | none =>
        have hwi : w i ∈ Set.range c0 := by
          rw [show c0 = hex none from rfl, ← hreq]
          exact ⟨0, (hcov6 (w i)).choose_spec⟩
        obtain ⟨k, hk⟩ := hwi
        exact hdisj k i hk
      | some j =>
        have hij : i ≠ j := fun h => hne (congrArg some h)
        have hne_c0 : Set.range c0 ≠ Set.range (hex (some i)) := by
          intro hr
          have hwi : w i ∈ Set.range c0 := by rw [hr]; exact ⟨0, (hcov6 (w i)).choose_spec⟩
          obtain ⟨k, hk⟩ := hwi
          exact hdisj k i hk
        have hwj_mem : w j ∈ Set.range (hex (some i)) := by
          rw [hreq]; exact ⟨0, (hcov6 (w j)).choose_spec⟩
        obtain ⟨k, hk⟩ := hwj_mem
        have e_i : G.Adj (c0 i) (hex (some i) 0) := by
          change G.Adj (c0 i) ((hcov6 (w i)).choose 0)
          rw [(hcov6 (w i)).choose_spec]
          exact hspoke i
        have e_j : G.Adj (c0 j) (hex (some i) k) := by
          rw [hk]; exact hspoke j
        exact hij (hnopar c0 (hex (some i)) hne_c0 i j 0 k e_i e_j).1
  have hpw : ((Finset.univ : Finset (Option (Fin 6))) : Set (Option (Fin 6))).PairwiseDisjoint sets := by
    intro t1 _ t2 _ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx2
    exact hrange_ne t1 t2 hne (huniq (hex t1) (hex t2) ⟨a, b, hb.symm⟩)
  have hle : (Finset.univ.biUnion sets).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [Finset.card_biUnion hpw] at hle
  have hsum : ∑ t : Option (Fin 6), (sets t).card = 42 := by
    calc ∑ t : Option (Fin 6), (sets t).card = ∑ _t : Option (Fin 6), 6 :=
          Finset.sum_congr rfl fun t _ => hcard6 t
      _ = 7 * 6 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, card_opt_fin6]
      _ = 42 := by norm_num
  omega

/- Branch 2 (`H2`, heavy-edge matching) structural lemmas -/

private lemma card_dvd_six_of_heavy_matching {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (heven : Even (Fintype.card V))
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧ (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (hnoshare : ∀ c1 c2 : (cycleGraph 6).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → Set.range c1 = Set.range c2)
    (μ : V → V)
    (hμ_adj : ∀ v, G.Adj v (μ v))
    (hμ_inv : ∀ v, μ (μ v) = v)
    (hμ_heavy : ∀ v w : V, G.Adj v w → w ≠ μ v →
      ∃ c : (cycleGraph 6).Copy G, c 0 = μ v ∧ c 1 = v ∧ c 2 = w)
    (hμ_alt : ∀ c : (cycleGraph 6).Copy G,
      (∀ i : Fin 3, μ (c ⟨2 * i.val, by omega⟩) = c ⟨2 * i.val + 1, by omega⟩) ∨
      (∀ i : Fin 3, μ (c ⟨2 * i.val + 1, by omega⟩) = c ⟨(2 * i.val + 2) % 6, by omega⟩)) :
    6 ∣ Fintype.card V := by
  let HexSets : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V => ∃ c : (cycleGraph 6).Copy G, S = Finset.univ.image c
  have hS_card : ∀ S ∈ HexSets, S.card = 6 := by
    intro S hS
    obtain ⟨c, rfl⟩ := (Finset.mem_filter.mp hS).2
    have hinj : Function.Injective (fun i : Fin 6 => c i) := fun a b h => c.injective h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hv_count : ∀ v : V, (HexSets.filter fun S => v ∈ S).card = 2 := by
    intro v
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hall⟩ := cubic_exists_three_nbrs hdeg v
    have hμv_cases := hall (μ v) (hμ_adj v)
    have hex_two : ∃ w1 w2 : V, G.Adj v w1 ∧ G.Adj v w2 ∧ w1 ≠ μ v ∧ w2 ≠ μ v ∧ w1 ≠ w2 ∧
        ∀ x : V, G.Adj v x → x = μ v ∨ x = w1 ∨ x = w2 := by
      rcases hμv_cases with h | h | h
      · exact ⟨b, c, hb, hc, h ▸ hab.symm, h ▸ hac.symm, hbc, fun x hx => h ▸ hall x hx⟩
      · exact ⟨a, c, ha, hc, h ▸ hab, h ▸ hbc.symm, hac, fun x hx => by
          rcases hall x hx with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr rfl)⟩
      · exact ⟨a, b, ha, hb, h ▸ hac, h ▸ hbc, hab, fun x hx => by
          rcases hall x hx with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl h.symm⟩
    obtain ⟨w1, w2, hw1, hw2, hw1μ, hw2μ, hw12, hallv⟩ := hex_two
    obtain ⟨c1, hc10, hc11, hc12⟩ := hμ_heavy v w1 hw1 hw1μ
    obtain ⟨c2, hc20, hc21, hc22⟩ := hμ_heavy v w2 hw2 hw2μ
    let S1 : Finset V := Finset.univ.image c1
    let S2 : Finset V := Finset.univ.image c2
    have hS1_ne_S2 : S1 ≠ S2 := by
      intro hEq
      obtain ⟨wc2, hwc2d, hwc2s, _, _⟩ := hcollar c2
      have hnb := collar_nbr_cases hdeg c2 wc2 hwc2d hwc2s 1 w1 (hc21 ▸ hw1)
      have hw1_eq : w1 = wc2 1 := by
        rcases hnb with h | h | h
        · exact absurd (h.trans hc22) hw12
        · have h15 : (1 : Fin 6) + 5 = 0 := by decide
          rw [h15, hc20] at h
          exact absurd h hw1μ
        · exact h
      have hw1_in : w1 ∈ S2 := by
        rw [← hEq]; exact Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, hc12⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw1_in
      exact hwc2d j 1 (hj.trans hw1_eq)
    have hset_eq : (HexSets.filter fun S => v ∈ S) = {S1, S2} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, HexSets]
      constructor
      · rintro ⟨⟨h, rfl⟩, hvS⟩
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hvS
        have hμ_in : h (k + 5) = μ v ∨ h (k + 1) = μ v := by
          rcases hμ_alt h with h_even | h_odd
          · fin_cases k
            · right; rw [← hk]; exact (h_even 0).symm
            · left; rw [← hk]; have := congrArg μ (h_even 0); rw [hμ_inv] at this; exact this
            · right; rw [← hk]; exact (h_even 1).symm
            · left; rw [← hk]; have := congrArg μ (h_even 1); rw [hμ_inv] at this; exact this
            · right; rw [← hk]; exact (h_even 2).symm
            · left; rw [← hk]; have := congrArg μ (h_even 2); rw [hμ_inv] at this; exact this
          · fin_cases k
            · left; rw [← hk]; have := congrArg μ (h_odd 2); rw [hμ_inv] at this; exact this
            · right; rw [← hk]; exact (h_odd 0).symm
            · left; rw [← hk]; have := congrArg μ (h_odd 0); rw [hμ_inv] at this; exact this
            · right; rw [← hk]; exact (h_odd 1).symm
            · left; rw [← hk]; have := congrArg μ (h_odd 1); rw [hμ_inv] at this; exact this
            · right; rw [← hk]; exact (h_odd 2).symm
        have hk_ne : h (k + 5) ≠ h (k + 1) := fun heq => fin6_ne_add5_add1 k (h.injective heq)
        have halign : ∃ y : V, y ≠ μ v ∧ G.Adj v y ∧
            ∃ h' : (cycleGraph 6).Copy G, h' 0 = μ v ∧ h' 1 = v ∧ h' 2 = y ∧
              Set.range h' = Set.range h := by
          rcases hμ_in with hm | hm
          · obtain ⟨h', h'0, h'1, h'2, h'r⟩ :=
              copy6_align_at h (i := k) (x := μ v) (y := h (k + 1)) (Or.inl hm.symm) (Or.inr rfl)
                (hm ▸ hk_ne)
            exact ⟨h (k + 1), fun heq => hk_ne (hm.trans heq.symm), hk ▸ copy6_adj h k,
              h', h'0, h'1.trans hk, h'2, h'r⟩
          · obtain ⟨h', h'0, h'1, h'2, h'r⟩ :=
              copy6_align_at h (i := k) (x := μ v) (y := h (k + 5)) (Or.inr hm.symm) (Or.inl rfl)
                (hm ▸ hk_ne.symm)
            exact ⟨h (k + 5), fun heq => hk_ne (heq.trans hm.symm), hk ▸ copy6_adj_prev h k,
              h', h'0, h'1.trans hk, h'2, h'r⟩
        obtain ⟨y, hyμ, hvy, h', h'0, h'1, h'2, h'r⟩ := halign
        have hy_cases := hallv y hvy
        rcases hy_cases with rfl | rfl | rfl
        · exact absurd rfl hyμ
        · left
          have hreq := hnoshare h' c1 (h'0.trans hc10.symm) (h'1.trans hc11.symm) (h'2.trans hc12.symm)
          rw [h'r] at hreq
          ext z
          simp only [S1, Finset.mem_image, Finset.mem_univ, true_and]
          exact Set.ext_iff.mp hreq z
        · right
          have hreq := hnoshare h' c2 (h'0.trans hc20.symm) (h'1.trans hc21.symm) (h'2.trans hc22.symm)
          rw [h'r] at hreq
          ext z
          simp only [S2, Finset.mem_image, Finset.mem_univ, true_and]
          exact Set.ext_iff.mp hreq z
      · rintro (rfl | rfl)
        · exact ⟨⟨c1, rfl⟩, Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, hc11⟩⟩
        · exact ⟨⟨c2, rfl⟩, Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, hc21⟩⟩
    rw [hset_eq, Finset.card_pair hS1_ne_S2]
  have hdouble : ∑ S ∈ HexSets, S.card = ∑ v : V, (HexSets.filter fun S => v ∈ S).card := by
    calc ∑ S ∈ HexSets, S.card
        = ∑ S ∈ HexSets, ∑ v : V, if v ∈ S then 1 else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          simp
      _ = ∑ v : V, ∑ S ∈ HexSets, if v ∈ S then 1 else 0 := Finset.sum_comm
      _ = ∑ v : V, (HexSets.filter fun S => v ∈ S).card := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp [Finset.sum_boole]
  have hlhs : ∑ S ∈ HexSets, S.card = 6 * HexSets.card := by
    calc ∑ S ∈ HexSets, S.card = ∑ _S ∈ HexSets, 6 := Finset.sum_congr rfl hS_card
      _ = 6 * HexSets.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hrhs : ∑ v : V, (HexSets.filter fun S => v ∈ S).card = 2 * Fintype.card V := by
    calc ∑ v : V, (HexSets.filter fun S => v ∈ S).card = ∑ _v : V, 2 :=
          Finset.sum_congr rfl fun v _ => hv_count v
      _ = 2 * Fintype.card V := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_comm]
  have h3dvd : 3 ∣ Fintype.card V := ⟨HexSets.card, by omega⟩
  obtain ⟨m, hm⟩ := heven
  have h2dvd : 2 ∣ Fintype.card V := ⟨m, by omega⟩
  obtain ⟨a, ha⟩ := h3dvd
  obtain ⟨b, hb⟩ := h2dvd
  exact ⟨b - a, by omega⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1.H2 := by
  intro h1 h2 V G _ _ hconn hnobr hdeg hvt hnbip htf hpair hc4 hc5 hc6 hc8 _hext8 hcov6 hcollar
    heven hge18 hpow h2p hinv
  by_cases hc16 : cycleGraph 16 ⊑ G
  · exact ⟨4, by norm_num, by simpa using hc16⟩
  have hcollar_indep : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3) := by
    intro c
    obtain ⟨w, hdisj, hspoke, hant, _, hext⟩ := hcollar c
    exact ⟨w, hdisj, hspoke, collar_indep hdeg hvt htf hc4 hc8 hinv c w hdisj hspoke hant, hext⟩
  have hnoshare : ∀ c1 c2 : (cycleGraph 6).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → Set.range c1 = Set.range c2 := by
    intro c1 c2 h0 h1 h2
    obtain ⟨w, hd, hs, hi, he⟩ := hcollar_indep c1
    exact no_shared_path2 hdeg c1 c2 w hd hs hi he h0 h1 h2
  let HasHex (x v y : V) : Prop :=
    ∃ c : (cycleGraph 6).Copy G, c 0 = x ∧ c 1 = v ∧ c 2 = y
  have hHex_symm : ∀ {x v y : V}, HasHex x v y → HasHex y v x := by
    rintro x v y ⟨c, h0, h1, h2⟩
    obtain ⟨cr, hcr, _⟩ := copy6_rev c
    obtain ⟨c', hc', _⟩ := copy6_rotate cr 4
    refine ⟨c', ?_, ?_, ?_⟩
    · rw [hc' 0, hcr, show -((0 : Fin 6) + 4) = 2 by decide]; exact h2
    · rw [hc' 1, hcr, show -((1 : Fin 6) + 4) = 1 by decide]; exact h1
    · rw [hc' 2, hcr, show -((2 : Fin 6) + 4) = 0 by decide]; exact h0
  have hHex_iso : ∀ (g : G ≃g G) {x v y : V}, HasHex x v y → HasHex (g x) (g v) (g y) := by
    rintro g x v y ⟨c, h0, h1, h2⟩
    exact ⟨g.toCopy.comp c, by simp [h0], by simp [h1], by simp [h2]⟩
  obtain ⟨c_base⟩ := id hc6
  by_cases hall3 : ∀ v x y : V, G.Adj v x → G.Adj v y → x ≠ y → HasHex x v y
  · exact (hc16 (sixteen_cycle_of_all_pairs hdeg hpair hcollar_indep c_base hall3)).elim
  · by_cases htwo : ∃ v u w1 w2 : V,
        G.Adj v u ∧ G.Adj v w1 ∧ G.Adj v w2 ∧ u ≠ w1 ∧ u ≠ w2 ∧ w1 ≠ w2 ∧
        HasHex u v w1 ∧ HasHex u v w2
    · have h_not_all_at : ∀ v : V, ¬ (∀ x y : V, G.Adj v x → G.Adj v y → x ≠ y → HasHex x v y) := by
        intro v hv
        apply hall3
        intro u x y hux huy hxy
        obtain ⟨g, hgv⟩ := hvt v u
        have hgu : g.symm u = v := by rw [← hgv, g.symm_apply_apply]
        have h1 : G.Adj v (g.symm x) := by rw [← hgu]; exact g.symm.map_rel_iff.mpr hux
        have h2 : G.Adj v (g.symm y) := by rw [← hgu]; exact g.symm.map_rel_iff.mpr huy
        have hne : g.symm x ≠ g.symm y := fun h => hxy (g.symm.injective h)
        have hh := hHex_iso g (hv _ _ h1 h2 hne)
        simpa [hgv] using hh
      have hex_heavy : ∀ v : V, ∃! u : V,
          G.Adj v u ∧ ∀ w : V, G.Adj v w → w ≠ u → HasHex u v w := by
        intro v
        obtain ⟨v', u', w1', w2', hu', hw1', hw2', huw1', huw2', hw12', hH1', hH2'⟩ := htwo
        obtain ⟨g, hgv'⟩ := hvt v' v
        let u := g u'; let w1 := g w1'; let w2 := g w2'
        have hu : G.Adj v u := by simpa [hgv', u] using g.map_rel_iff.mpr hu'
        have hw1 : G.Adj v w1 := by simpa [hgv', w1] using g.map_rel_iff.mpr hw1'
        have hw2 : G.Adj v w2 := by simpa [hgv', w2] using g.map_rel_iff.mpr hw2'
        have huw1 : u ≠ w1 := fun h => huw1' (g.injective h)
        have huw2 : u ≠ w2 := fun h => huw2' (g.injective h)
        have hw12 : w1 ≠ w2 := fun h => hw12' (g.injective h)
        have hH1 : HasHex u v w1 := by simpa [hgv', u, w1] using hHex_iso g hH1'
        have hH2 : HasHex u v w2 := by simpa [hgv', u, w2] using hHex_iso g hH2'
        have hallv := cubic_three_nbrs hdeg hu hw1 hw2 huw1 huw2 hw12
        have hno12 : ¬ HasHex w1 v w2 := by
          intro hH12
          apply h_not_all_at v
          intro x y hx hy hxy
          rcases hallv x hx with rfl | rfl | rfl <;> rcases hallv y hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact hH1
          · exact hH2
          · exact hHex_symm hH1
          · exact absurd rfl hxy
          · exact hH12
          · exact hHex_symm hH2
          · exact hHex_symm hH12
          · exact absurd rfl hxy
        refine ⟨u, ⟨hu, fun w hw hwu => ?_⟩, ?_⟩
        · rcases hallv w hw with rfl | rfl | rfl
          · exact absurd rfl hwu
          · exact hH1
          · exact hH2
        · rintro u2 ⟨hu2, hfor⟩
          rcases hallv u2 hu2 with rfl | rfl | rfl
          · rfl
          · exact (hno12 (hfor w2 hw2 hw12.symm)).elim
          · exact (hno12 (hHex_symm (hfor w1 hw1 hw12))).elim
      let μ : V → V := fun v => (hex_heavy v).choose
      have hμ_spec : ∀ v : V, G.Adj v (μ v) ∧ ∀ w : V, G.Adj v w → w ≠ μ v → HasHex (μ v) v w :=
        fun v => (hex_heavy v).choose_spec.1
      have hμ_uniq : ∀ v u : V, (G.Adj v u ∧ ∀ w : V, G.Adj v w → w ≠ u → HasHex u v w) → u = μ v :=
        fun v u hu => (hex_heavy v).choose_spec.2 u hu
      have hμ_adj : ∀ v : V, G.Adj v (μ v) := fun v => (hμ_spec v).1
      have hμ_inv : ∀ v : V, μ (μ v) = v := by
        intro v
        have hspec := hμ_spec v
        obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hallv⟩ := cubic_exists_three_nbrs hdeg v
        have htwo_v : ∃ w1 w2 : V, G.Adj v w1 ∧ G.Adj v w2 ∧ w1 ≠ μ v ∧ w2 ≠ μ v ∧ w1 ≠ w2 := by
          rcases hallv (μ v) hspec.1 with h | h | h
          · exact ⟨b, c, hb, hc, h ▸ hab.symm, h ▸ hac.symm, hbc⟩
          · exact ⟨a, c, ha, hc, h ▸ hab, h ▸ hbc.symm, hac⟩
          · exact ⟨a, b, ha, hb, h ▸ hac, h ▸ hbc, hab⟩
        obtain ⟨w1, w2, hw1, hw2, hw1μ, hw2μ, hw12⟩ := htwo_v
        obtain ⟨c1, hc10, hc11, hc12⟩ := hspec.2 w1 hw1 hw1μ
        obtain ⟨c2, hc20, hc21, hc22⟩ := hspec.2 w2 hw2 hw2μ
        let z1 := c1 5; let z2 := c2 5
        have ez1 : G.Adj (μ v) z1 := hc10 ▸ copy6_adj_prev c1 0
        have ez2 : G.Adj (μ v) z2 := hc20 ▸ copy6_adj_prev c2 0
        have hz1v : z1 ≠ v := fun h => absurd (c1.injective (h.trans hc11.symm)) (by decide)
        have hz2v : z2 ≠ v := fun h => absurd (c2.injective (h.trans hc21.symm)) (by decide)
        have hz12 : z1 ≠ z2 := by
          intro heq
          obtain ⟨c1', hc10', hc11', hc12', hr1'⟩ := copy6_align_at c1 (i := 0) (x := z1) (y := v)
            (Or.inl rfl) (Or.inr hc11.symm) hz1v
          obtain ⟨c2', hc20', hc21', hc22', hr2'⟩ := copy6_align_at c2 (i := 0) (x := z1) (y := v)
            (Or.inl heq) (Or.inr hc21.symm) hz1v
          have hreq := hnoshare c1' c2' (hc10'.trans hc20'.symm)
            (by rw [hc11', hc21', hc10, hc20]) (hc12'.trans hc22'.symm)
          rw [hr1', hr2'] at hreq
          obtain ⟨wc2, hwc2d, hwc2s, _, _⟩ := hcollar_indep c2
          have hnb := collar_nbr_cases hdeg c2 wc2 hwc2d hwc2s 1 w1 (hc21 ▸ hw1)
          have hw1_eq : w1 = wc2 1 := by
            rcases hnb with h | h | h
            · exact absurd (h.trans hc22) hw12
            · have h15 : (1 : Fin 6) + 5 = 0 := by decide
              rw [h15, hc20] at h; exact absurd h hw1μ
            · exact h
          have hw1_in : w1 ∈ Set.range c2 := by rw [← hreq]; exact ⟨2, hc12⟩
          obtain ⟨j, hj⟩ := hw1_in
          exact hwc2d j 1 (hj.trans hw1_eq)
        have hallu := cubic_three_nbrs hdeg hspec.1.symm ez1 ez2 hz1v.symm hz2v.symm hz12
        have hH1u : HasHex v (μ v) z1 := by
          obtain ⟨c1', h0, h1, h2, _⟩ := copy6_align_at c1 (i := 0) (x := v) (y := z1)
            (Or.inr hc11.symm) (Or.inl rfl) hz1v.symm
          exact ⟨c1', h0, h1.trans hc10, h2⟩
        have hH2u : HasHex v (μ v) z2 := by
          obtain ⟨c2', h0, h1, h2, _⟩ := copy6_align_at c2 (i := 0) (x := v) (y := z2)
            (Or.inr hc21.symm) (Or.inl rfl) hz2v.symm
          exact ⟨c2', h0, h1.trans hc20, h2⟩
        have hv_heavy : G.Adj (μ v) v ∧ ∀ w : V, G.Adj (μ v) w → w ≠ v → HasHex v (μ v) w := by
          refine ⟨hspec.1.symm, fun w hw hwv => ?_⟩
          rcases hallu w hw with rfl | rfl | rfl
          · exact absurd rfl hwv
          · exact hH1u
          · exact hH2u
        exact (hμ_uniq (μ v) v hv_heavy).symm
      have hμ_eqv : ∀ g : G ≃g G, ∀ v : V, g (μ v) = μ (g v) := by
        intro g v
        apply hμ_uniq (g v) (g (μ v))
        refine ⟨g.map_rel_iff.mpr (hμ_adj v), fun w hw hne => ?_⟩
        have hpre : G.Adj v (g.symm w) := by simpa using g.symm.map_rel_iff.mpr hw
        have hne' : g.symm w ≠ μ v := fun h => hne (by simpa [h] using (g.apply_symm_apply w).symm)
        have hh := hHex_iso g ((hμ_spec v).2 (g.symm w) hpre hne')
        simpa using hh
      have hμ_on_hex : ∀ (c : (cycleGraph 6).Copy G) (i : Fin 6),
          μ (c i) = c (i + 5) ∨ μ (c i) = c (i + 1) := by
        intro c i
        by_contra hneither
        push Not at hneither
        obtain ⟨h5, h1⟩ := hneither
        have h15 : c (i + 1) ≠ c (i + 5) := fun h => fin6_ne_add1_add5 i (c.injective h)
        have halli := cubic_three_nbrs hdeg (hμ_adj (c i)) (copy6_adj c i) (copy6_adj_prev c i)
          h1 h5 h15
        have hH15 : HasHex (c (i + 1)) (c i) (c (i + 5)) := by
          obtain ⟨c', h0, h1', h2, _⟩ := copy6_align_at c (i := i) (x := c (i + 1)) (y := c (i + 5))
            (Or.inr rfl) (Or.inl rfl) h15
          exact ⟨c', h0, h1', h2⟩
        have hHμ1 := (hμ_spec (c i)).2 (c (i + 1)) (copy6_adj c i) (Ne.symm h1)
        have hHμ5 := (hμ_spec (c i)).2 (c (i + 5)) (copy6_adj_prev c i) (Ne.symm h5)
        apply h_not_all_at (c i)
        intro x y hx hy hxy
        rcases halli x hx with rfl | rfl | rfl <;> rcases halli y hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hHμ1
        · exact hHμ5
        · exact hHex_symm hHμ1
        · exact absurd rfl hxy
        · exact hH15
        · exact hHex_symm hHμ5
        · exact hHex_symm hH15
        · exact absurd rfl hxy
      have hμ_alt : ∀ c : (cycleGraph 6).Copy G,
          (∀ i : Fin 3, μ (c ⟨2 * i.val, by omega⟩) = c ⟨2 * i.val + 1, by omega⟩) ∨
          (∀ i : Fin 3, μ (c ⟨2 * i.val + 1, by omega⟩) = c ⟨(2 * i.val + 2) % 6, by omega⟩) := by
        intro c
        have hci : ∀ a b : Fin 6, a ≠ b → c a ≠ c b := fun a b h heq => h (c.injective heq)
        rcases hμ_on_hex c 0 with h05 | h01
        · right
          have h05' : μ (c 0) = c 5 := by simpa using h05
          have h50 : μ (c 5) = c 0 := by rw [← h05', hμ_inv]
          have h12 : μ (c 1) = c 2 := by
            rcases hμ_on_hex c 1 with h10 | h12
            · have h10' : μ (c 1) = c 0 := by simpa using h10
              have := congrArg μ (h10'.trans h50.symm)
              rw [hμ_inv, hμ_inv] at this
              exact (hci 1 5 (by decide) this).elim
            · simpa using h12
          have h34 : μ (c 3) = c 4 := by
            rcases hμ_on_hex c 3 with h32 | h34
            · have h32' : μ (c 3) = c 2 := by simpa using h32
              have := congrArg μ (h32'.trans h12.symm)
              rw [hμ_inv, hμ_inv] at this
              exact (hci 3 1 (by decide) this).elim
            · simpa using h34
          intro i; fin_cases i
          · exact h12
          · exact h34
          · exact h50
        · left
          have h01' : μ (c 0) = c 1 := by simpa using h01
          have h23 : μ (c 2) = c 3 := by
            rcases hμ_on_hex c 2 with h21 | h23
            · have h21' : μ (c 2) = c 1 := by simpa using h21
              have := congrArg μ (h21'.trans h01'.symm)
              rw [hμ_inv, hμ_inv] at this
              exact (hci 2 0 (by decide) this).elim
            · simpa using h23
          have h45 : μ (c 4) = c 5 := by
            rcases hμ_on_hex c 4 with h43 | h45
            · have h43' : μ (c 4) = c 3 := by simpa using h43
              have := congrArg μ (h43'.trans h23.symm)
              rw [hμ_inv, hμ_inv] at this
              exact (hci 4 2 (by decide) this).elim
            · simpa using h45
          intro i; fin_cases i
          · exact h01'
          · exact h23
          · exact h45
      have h6dvd : 6 ∣ Fintype.card V :=
        card_dvd_six_of_heavy_matching hdeg heven hcollar_indep hnoshare μ hμ_adj hμ_inv
          (fun v w hw hne => (hμ_spec v).2 w hw hne) hμ_alt
      exact h2 V G hconn hnobr hdeg hvt hnbip htf hpair hc4 hc5 hc6 hc8 hc16 hcov6 hnoshare
        hcollar_indep ⟨μ, hμ_adj, hμ_inv, hμ_eqv, hμ_alt⟩ h6dvd hge18 hpow h2p hinv
    · have huniq : ∀ c1 c2 : (cycleGraph 6).Copy G,
          (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2 := by
        rintro c1 c2 ⟨i, j, hij⟩
        let v := c1 i
        have hi1 : G.Adj v (c1 (i + 1)) := copy6_adj c1 i
        have hi5 : G.Adj v (c1 (i + 5)) := copy6_adj_prev c1 i
        have hi15 : c1 (i + 1) ≠ c1 (i + 5) := fun h => fin6_ne_add1_add5 i (c1.injective h)
        have hj1 : G.Adj v (c2 (j + 1)) := by dsimp [v]; rw [hij]; exact copy6_adj c2 j
        have hj5 : G.Adj v (c2 (j + 5)) := by dsimp [v]; rw [hij]; exact copy6_adj_prev c2 j
        have hj15 : c2 (j + 1) ≠ c2 (j + 5) := fun h => fin6_ne_add1_add5 j (c2.injective h)
        obtain ⟨z, ez, hz1, hz5, hallv⟩ := cubic_third_nbr hdeg hi1 hi5 hi15
        have hHi : HasHex (c1 (i + 1)) v (c1 (i + 5)) := by
          obtain ⟨c1', h0, h1', h2, _⟩ := copy6_align_at c1 (i := i) (x := c1 (i + 1)) (y := c1 (i + 5))
            (Or.inr rfl) (Or.inl rfl) hi15
          exact ⟨c1', h0, h1', h2⟩
        have hHj : HasHex (c2 (j + 1)) v (c2 (j + 5)) := by
          obtain ⟨c2', h0, h1', h2, _⟩ := copy6_align_at c2 (i := j) (x := c2 (j + 1)) (y := c2 (j + 5))
            (Or.inr rfl) (Or.inl rfl) hj15
          exact ⟨c2', h0, h1'.trans hij.symm, h2⟩
        have hz_no1 : ¬ HasHex (c1 (i + 1)) v z := fun h =>
          htwo ⟨v, c1 (i + 1), c1 (i + 5), z, hi1, hi5, ez, hi15, hz1.symm, hz5.symm, hHi, h⟩
        have hz_no5 : ¬ HasHex (c1 (i + 5)) v z := fun h =>
          htwo ⟨v, c1 (i + 5), c1 (i + 1), z, hi5, hi1, ez, hi15.symm, hz5.symm, hz1.symm,
            hHex_symm hHi, h⟩
        have hj1_or : c2 (j + 1) = c1 (i + 1) ∨ c2 (j + 1) = c1 (i + 5) := by
          rcases hallv (c2 (j + 1)) hj1 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · rcases hallv (c2 (j + 5)) hj5 with h' | h' | h'
            · exact (hz_no1 (hHex_symm (h ▸ h' ▸ hHj))).elim
            · exact (hz_no5 (hHex_symm (h ▸ h' ▸ hHj))).elim
            · exact (hj15 (h.trans h'.symm)).elim
        have hj5_or : c2 (j + 5) = c1 (i + 1) ∨ c2 (j + 5) = c1 (i + 5) := by
          rcases hallv (c2 (j + 5)) hj5 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · rcases hj1_or with h' | h'
            · exact (hz_no1 (h' ▸ h ▸ hHj)).elim
            · exact (hz_no5 (h' ▸ h ▸ hHj)).elim
        obtain ⟨c1', hc10', hc11', hc12', hr1'⟩ := copy6_align_at c1 (i := i)
          (x := c2 (j + 1)) (y := c2 (j + 5))
          hj1_or.symm hj5_or.symm hj15
        obtain ⟨c2', hc20', hc21', hc22', hr2'⟩ := copy6_align_at c2 (i := j)
          (x := c2 (j + 1)) (y := c2 (j + 5)) (Or.inr rfl) (Or.inl rfl) hj15
        have hreq := hnoshare c1' c2' (hc10'.trans hc20'.symm)
          (hc11'.trans (hij.trans hc21'.symm)) (hc12'.trans hc22'.symm)
        rwa [hr1', hr2'] at hreq
      have hnopar : ∀ c1 c2 : (cycleGraph 6).Copy G, Set.range c1 ≠ Set.range c2 →
          ∀ i1 i2 j1 j2 : Fin 6, G.Adj (c1 i1) (c2 j1) → G.Adj (c1 i2) (c2 j2) →
            i1 = i2 ∧ j1 = j2 :=
        fun c1 c2 hne i1 i2 j1 j2 e1 e2 =>
          disjoint_hex_no_parallel_spokes hdeg hvt hc4 hc5 hc8 huniq hcollar_indep c1 c2 hne i1 i2 j1 j2 e1 e2
      have h6dvd : 6 ∣ Fintype.card V := card_dvd_six_of_unique_hex hcov6 huniq
      have hge42 : 42 ≤ Fintype.card V :=
        card_ge_42_of_unique_hex hc6 hcov6 huniq hcollar_indep hnopar
      exact h1 V G hconn hnobr hdeg hvt hnbip htf hpair hc4 hc5 hc6 hc8 hc16 hcov6 huniq
        hcollar_indep hnopar h6dvd hge42 hpow h2p hinv

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H2_R1



/-! Power-of-two cycles in the alternating matching branch.

In the single-cover case, DisjointProof reproduces the companion H1 proof from
this worktree. The helper lemmas for disjoint hexagons come from the merged
parent reduction, Apache-2.0.

In the double-cover case, the six-cycle ranges form a cubic graph. A cycle in
its signed double cover projects injectively with at most one chord. Short and
long paths through its six-cycles allow a power-of-two length, with a short path
at a chord endpoint keeping the lifted cycle simple. -/


open SimpleGraph
open scoped Classical


private def matchedPair {V : Type} (μ : V → V) (a : V) : Set V := {a, μ a}

private lemma pair_eq {V : Type} (μ : V → V) (hi : ∀ a, μ (μ a) = a) (a : V) :
    matchedPair μ (μ a) = matchedPair μ a := by
  ext v
  simp only [matchedPair, Set.mem_insert_iff, Set.mem_singleton_iff, hi, or_comm]

private def pairOf {V : Type} (μ : V → V) (a : V) : Set.range (matchedPair μ) :=
  ⟨matchedPair μ a, a, rfl⟩

private lemma pairOf_eq {V : Type} (μ : V → V) (hi : ∀ a, μ (μ a) = a) (x y : V) :
    pairOf μ x = pairOf μ y ↔ x = y ∨ x = μ y := by
  constructor
  · intro e
    have h : x ∈ (pairOf μ x).val := Or.inl rfl
    rw [e] at h
    exact h
  · rintro (rfl | rfl)
    · rfl
    · exact Subtype.ext (pair_eq μ hi y)


namespace DisjointProof

/- The hexagon arc lists adapt forwardArc from the Apache-2.0 reduction
Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H2.R2.

The cubic_three_nbrs lemma is from the Apache-2.0 parent reduction.

Assemble a graph cycle from disjoint paths through a cyclic sequence of hexagons. -/

open SimpleGraph
open scoped Classical

private lemma ringOfPieces {V : Type} {G : SimpleGraph V} {m : ℕ}
    (p : Fin (m+1) → List V) (a b : Fin (m+1) → V)
    (start : ∀ i, (p i).head? = some (a i)) (finish : ∀ i, (p i).getLast? = some (b i))
    (chain : ∀ i, (p i).IsChain G.Adj) (nd : ∀ i, (p i).Nodup)
    (apart : ∀ i j, i ≠ j → (p i).Disjoint (p j))
    (next : ∀ i, G.Adj (b i) (a (i+1)))
    (size : 3 ≤ ∑ i, (p i).length) : cycleGraph (∑ i, (p i).length) ⊑ G := by
  let L := (List.ofFn p).flatten
  have len : L.length = ∑ i, (p i).length := by
    simp only [L, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [← len]
  apply OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G L (len ▸ size)
  · apply List.nodup_flatten.mpr
    constructor
    · simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
      exact nd
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa only [List.getElem_ofFn] using apart ⟨i, by simpa using hi⟩
        ⟨j, by simpa using hj⟩ (by intro he; exact (Nat.ne_of_lt hij) (congrArg Fin.val he))
  · have nonempty (i) : p i ≠ [] := by
      intro he
      simpa [he] using start i
    apply (List.isChain_flatten (by intro h; obtain ⟨i, hi⟩ := List.mem_ofFn.mp h; exact nonempty i hi)).mpr
    constructor
    · intro l hl
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact chain i
    · apply List.isChain_ofFn.mpr
      intro i hi x hx y hy
      simp only [finish, start, Option.mem_some_iff] at hx hy
      subst x
      subst y
      let t : Fin (m+1) := ⟨i, by omega⟩
      have e : t + 1 = ⟨i+1, hi⟩ := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt]
        show i < m
        omega
      exact e ▸ next t
  · intro h
    have n₁ : p 0 ≠ [] := by intro e; simpa [e] using start 0
    have n₂ : p (Fin.last m) ≠ [] := by intro e; simpa [e] using finish (Fin.last m)
    have first : L.head h = a 0 := by
      have he : L.head? = some (a 0) := by
        dsimp only [L]
        rw [List.ofFn_succ, List.flatten_cons, List.head?_append_of_ne_nil _ n₁, start]
      simpa [List.head?_eq_some_head h] using he
    have last : L.getLast h = b (Fin.last m) := by
      have he : L.getLast? = some (b (Fin.last m)) := by
        dsimp only [L]
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
        simpa [List.getLast?_append_of_ne_nil _ n₂] using finish (Fin.last m)
      simpa [List.getLast?_eq_some_getLast h] using he
    rw [first, last]
    simpa using next (Fin.last m)

private lemma cubic_three_nbrs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ x : V, G.Adj v x → x = a ∨ x = b ∨ x = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [G.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have heq : ({a, b, c} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdeg v, hcard])
  intro x hx
  have hxm : x ∈ ({a, b, c} : Finset V) := by rw [heq, G.mem_neighborFinset]; exact hx
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hxm


/- Six-cycle rotation. Sources for the cubic-neighborhood count and graph automorphism
subgroup: open-math-agents, Erdos64.erdos_64.R4 and Erdos64.erdos_64.R4.H2.R1.H2.R1.H2.R1,
Apache-2.0. -/

open SimpleGraph

private lemma rt_adj : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1) := by decide
private lemma rt_prev : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 5) := by decide

private lemma rt_neighbors {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hd : ∀ x, G.degree x = 3) (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (apart : ∀ i j, c i ≠ w j) (sp : ∀ i, G.Adj (c i) (w i)) (i : Fin 6)
    {x : V} (hx : G.Adj (c i) x) : x = c (i+1) ∨ x = c (i+5) ∨ x = w i := by
  classical
  let S : Finset V := {c (i+1), c (i+5), w i}
  have dis : ∀ i : Fin 6, i+1 ≠ i+5 := by decide
  have hs : S.card = 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨c.injective.ne (dis i), apart _ _⟩),
      Finset.card_insert_of_notMem (by simp [apart]), Finset.card_singleton]
  have hsub : S ⊆ G.neighborFinset (c i) := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [G.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl
    · exact c.toHom.map_rel' (rt_adj i)
    · exact c.toHom.map_rel' (rt_prev i)
    · exact sp i
  have eq := Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hd, hs])
  have hm : x ∈ S := eq.symm ▸ ((G.mem_neighborFinset _ _).mpr hx)
  simpa only [S, Finset.mem_insert, Finset.mem_singleton] using hm

private lemma rt_map {V : Type} {G : SimpleGraph V} (g : G ≃g G)
    (uniq : ∀ c d : (cycleGraph 6).Copy G, (∃ i j, c i = d j) → Set.range c = Set.range d)
    (c : (cycleGraph 6).Copy G) {i j : Fin 6} (h : g (c i) = c j) :
    Set.range (g ∘ c) = Set.range c := uniq (g.toCopy.comp c) c ⟨i,j,h⟩

private lemma rt_affine (f : Fin 6 → Fin 6) (inj : Function.Injective f)
    (adj : ∀ i : Fin 6, (cycleGraph 6).Adj (f i) (f (i+1))) :
    (∀ i, f i = f 0 + i) ∨ (∀ i, f i = f 0 - i) := by
  have nxt : ∀ a b d e : Fin 6, (cycleGraph 6).Adj a b → (cycleGraph 6).Adj b d →
      (cycleGraph 6).Adj b e → a ≠ d → a ≠ e → d = e := by decide
  have align (h : Fin 6 → Fin 6) (had : ∀ i, (cycleGraph 6).Adj (h i) (h (i+1)))
      (hi : Function.Injective h) (hz : f 0 = h 0) (ho : f 1 = h 1) : ∀ i, f i = h i := by
    have step (i : Fin 6) (a : f i = h i) (b : f (i+1) = h (i+1)) :
        f ((i+1)+1) = h ((i+1)+1) := by
      have ne : ∀ i : Fin 6, i ≠ (i+1)+1 := by decide
      exact nxt (f i) (f (i+1)) _ _ (adj i) (adj (i+1)) (b ▸ had (i+1))
        (inj.ne (ne i)) (a ▸ hi.ne (ne i))
    have h2 := step 0 hz ho
    have h3 := step 1 ho h2
    have h4 := step 2 h2 h3
    have h5 := step 3 h3 h4
    intro i
    fin_cases i <;> assumption
  have cases1 : ∀ a b : Fin 6, (cycleGraph 6).Adj a b → b = a+1 ∨ b = a-1 := by decide
  rcases cases1 _ _ (adj 0) with h | h
  · left
    exact align (fun i ↦ f 0 + i) (by intro i; simpa [add_assoc] using rt_adj (f 0 + i))
      (add_right_injective _) (by simp) h
  · right
    have a : ∀ x i : Fin 6, (cycleGraph 6).Adj (x-i) (x-(i+1)) := by decide
    exact align (fun i ↦ f 0 - i) (a _) (fun x y eq ↦ by simpa using eq) (by simp) h

private def RtCollar {V : Type} (G : SimpleGraph V) :=
  ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧ ∀ i, G.Adj (c i) (w i)

private lemma rt_three {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) (col : RtCollar G)
    (c : (cycleGraph 6).Copy G) (g : G ≃g G) (h3 : ∀ v, g (g (g v)) = v)
    (same : Set.range (g ∘ c) = Set.range c) :
    (∀ i, g (c i) = c i) ∨ (∀ i, g (c i) = c (i+2)) ∨ (∀ i, g (c i) = c (i+4)) := by
  classical
  have ex (i : Fin 6) : ∃ j, c j = g (c i) := by
    change g (c i) ∈ Set.range c
    rw [← same]
    exact ⟨i,rfl⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j eq
    exact c.injective (g.injective ((hf i).symm.trans ((congrArg c eq).trans (hf j))))
  obtain ⟨w, apart, sp⟩ := col c
  have adj (i : Fin 6) : (cycleGraph 6).Adj (f i) (f (i+1)) := by
    have ha : G.Adj (c (f i)) (c (f (i+1))) := by
      rw [hf, hf]
      exact g.map_rel_iff.mpr (c.toHom.map_rel' (rt_adj i))
    rcases rt_neighbors hd c w apart sp (f i) ha with h | h | h
    · rw [c.injective h]
      exact rt_adj _
    · rw [c.injective h]
      exact rt_prev _
    · exact False.elim (apart _ _ h)
  have cub (i : Fin 6) : f (f (f i)) = i := c.injective (show c (f (f (f i))) = c i by rw [hf, hf, hf, h3])
  rcases rt_affine f inj adj with h | h
  · have hz := cub 0
    rw [h (f (f 0)), h (f 0)] at hz
    have poss : ∀ a : Fin 6, a+(a+a)=0 → a=0 ∨ a=2 ∨ a=4 := by decide
    rcases poss _ hz with eq | eq | eq
    · exact Or.inl (fun i ↦ by rw [← hf, h, eq, zero_add])
    · exact Or.inr (Or.inl (fun i ↦ by rw [← hf, h, eq, add_comm]))
    · exact Or.inr (Or.inr (fun i ↦ by rw [← hf, h, eq, add_comm]))
  · left
    intro i
    have h0 := cub i
    rw [h (f (f i)), h (f i)] at h0
    have e : f i = i := by simpa using h0
    rw [← hf, e]

private lemma rt_propagate {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (conn : G.Connected) (hd : ∀ v, G.degree v = 3) (col : RtCollar G)
    (cover : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v)
    (uniq : ∀ c d : (cycleGraph 6).Copy G, (∃ i j, c i = d j) → Set.range c = Set.range d)
    (g : G ≃g G) (h3 : ∀ v, g (g (g v)) = v) (x : V) (fix : g x = x) :
    ∀ y, g y = y := by
  have step {a b : V} (ha : g a = a) (hab : G.Adj a b) : g b = b := by
    obtain ⟨c, rfl⟩ := cover a
    have hc : ∀ i, g (c i) = c i := by
      rcases rt_three hd col c g h3 (rt_map g uniq c ha) with h | h | h
      · exact h
      · exact False.elim ((by decide : (0:Fin 6)+2 ≠ 0) (c.injective ((h 0).symm.trans ha)))
      · exact False.elim ((by decide : (0:Fin 6)+4 ≠ 0) (c.injective ((h 0).symm.trans ha)))
    obtain ⟨w, apart, sp⟩ := col c
    rcases rt_neighbors hd c w apart sp 0 hab with rfl | rfl | rfl
    · exact hc _
    · exact hc _
    · have hwb := g.map_rel_iff.mpr (sp 0)
      rw [ha] at hwb
      rcases rt_neighbors hd c w apart sp 0 hwb with h | h | h
      · exact False.elim (apart _ _ (g.injective ((hc _).trans h.symm)))
      · exact False.elim (apart _ _ (g.injective ((hc _).trans h.symm)))
      · exact h
  intro y
  have path := (G.reachable_iff_reflTransGen x y).mp (conn.preconnected x y)
  induction path with
  | refl => exact fix
  | tail _ last ih => exact step ih last

private theorem rt_rotate {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (conn : G.Connected) (hd : ∀ v, G.degree v = 3) (col : RtCollar G)
    (cover : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v)
    (uniq : ∀ c d : (cycleGraph 6).Copy G, (∃ i j, c i = d j) → Set.range c = Set.range d)
    (vt : ∀ x y, ∃ g : G ≃g G, g x = y) (c : (cycleGraph 6).Copy G) :
    ∃ g : G ≃g G, (∀ v, g (g (g v)) = v) ∧ ∀ i : Fin 6, g (c i) = c (i+2) := by
  classical
  let R := Set.range c
  let A : Subgroup (Equiv.Perm V) :=
    { carrier := {g | (∀ x y, G.Adj (g x) (g y) ↔ G.Adj x y) ∧
          (∀ x, g x ∈ R ↔ x ∈ R)}
      mul_mem' := fun hg hh ↦ ⟨fun x y ↦ (hg.1 _ _).trans (hh.1 x y),
        fun x ↦ (hg.2 _).trans (hh.2 x)⟩
      one_mem' := ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
      inv_mem' := fun {g} hg ↦ ⟨fun x y ↦ by simpa using (hg.1 (g.symm x) (g.symm y)).symm,
        fun x ↦ by simpa using (hg.2 (g.symm x)).symm⟩ }
  have orb : MulAction.orbit A (c 0) = R := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact (a.property.2 _).mpr (Set.mem_range_self 0)
    · rintro ⟨i,rfl⟩
      obtain ⟨g, hg⟩ := vt (c 0) (c i)
      have same := rt_map g uniq c hg
      have keeps (x : V) : g x ∈ R ↔ x ∈ R := by
        change g x ∈ Set.range c ↔ x ∈ Set.range c
        conv_lhs => rw [← same]
        constructor
        · rintro ⟨j,h⟩
          exact ⟨j,g.injective h⟩
        · rintro ⟨j,rfl⟩
          exact ⟨j,rfl⟩
      exact ⟨⟨g.toEquiv, ⟨fun _ _ ↦ g.map_rel_iff, keeps⟩⟩, hg⟩
  have dv := (MulAction.stabilizer A (c 0)).index_dvd_card
  rw [MulAction.index_stabilizer, orb, show R.ncard = 6 by
    exact (Set.ncard_range_of_injective (f := (c : Fin 6 → V)) c.injective).trans (Nat.card_fin 6)] at dv
  have d3 : 3 ∣ Nat.card A := (by decide : 3 ∣ 6).trans dv
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G:=A) 3 d3
  let g : G ≃g G := ⟨a.val, a.property.1 _ _⟩
  have gp : ∀ v, g (g (g v)) = v := by
    intro v
    have one : a^3 = 1 := ha ▸ pow_orderOf_eq_one a
    exact congrArg (fun b : A ↦ b.val v) one
  have same : Set.range (g ∘ c) = Set.range c := by
    have mem : g (c 0) ∈ R := (a.property.2 _).mpr (Set.mem_range_self 0)
    obtain ⟨j, hj⟩ := mem
    exact rt_map g uniq c hj.symm
  rcases rt_three hd col c g gp same with fixed | pos | neg
  · have afix := rt_propagate conn hd col cover uniq g gp (c 0) (fixed 0)
    have eq : a = 1 := Subtype.ext (Equiv.ext afix)
    rw [eq, orderOf_one] at ha
    contradiction
  · exact ⟨g, gp, pos⟩
  · refine ⟨g.trans g, fun x ↦ ?_, fun i ↦ ?_⟩
    · exact (gp (g (g (g x)))).trans (gp x)
    · change g (g (c i)) = c (i+2)
      rw [neg, neg]
      exact congrArg c ((by decide : ∀ i : Fin 6, i+4+4 = i+2) i)

private structure PortGraph (B : Type) where
  dest : B → Fin 6 → B
  port : B → Fin 6 → Fin 6
  newBlock : ∀ x i, dest x i ≠ x
  separate : ∀ x, Function.Injective (dest x)
  returnBlock : ∀ x i, dest (dest x i) (port x i) = x
  returnPort : ∀ x i, port (dest x i) (port x i) = i

private def aperture (i j : Fin 6) : ℕ := min (i - j).val (j - i).val

private def stepWidth (n : ℕ) : ℕ := if n % 3 = 0 then 2 else 1


private def anglePower (p q r : ℕ) : Prop :=
  ∃ k a b : ℕ, 2 ≤ k ∧ a ≤ p ∧ b ≤ q ∧ 2*p + 3*q + 4*r + 4*a + 2*b = 2^k

private theorem anglePower_of_window {p q r k : ℕ} (hk : 2 ≤ k)
    (hq : 1 ≤ q) (hpar : q % 2 = 0)
    (hl : 2*p + 3*q + 4*r ≤ 2^k) (hu : 2^k ≤ 6*p + 5*q + 4*r) :
    anglePower p q r := by
  have hmod : 2^k % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  let x := (2^k - (2*p + 3*q + 4*r)) / 2
  have hx : 2*x + (2*p + 3*q + 4*r) = 2^k := by dsimp [x]; omega
  by_cases h : x / 2 ≤ p
  · exact ⟨k, x/2, x%2, hk, h, by omega, by omega⟩
  · exact ⟨k, p, x - 2*p, hk, le_rfl, by omega, by omega⟩

private theorem anglePower_of_wide_window {p q r : ℕ} (hq : 1 ≤ q) (he : q % 2 = 0)
    (hs : 3 ≤ p+q+r) (hw : q + 4*r ≤ 2*p) : anglePower p q r := by
  let n := 2*p + 3*q + 4*r
  have hn : 4 ≤ n := by dsimp [n]; omega
  let k := Nat.log 2 n + 1
  have lower := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have upper := Nat.pow_log_le_self 2 (x := n) (by omega)
  have hk : 2 ≤ k := by
    have hh : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simp; omega)
    dsimp [k]
    omega
  apply anglePower_of_window hk hq he
  · exact lower.le
  · dsimp [k]
    rw [pow_succ]
    dsimp [n] at upper ⊢
    omega

private theorem anglePower_of_periodic_path
    {ones twos e₁ e₂ e₃ : ℕ}
    (h₁ : ones ≤ 2*twos+2) (h₂ : 2*twos ≤ ones+2)
    (he : e₁+e₂+e₃=1 ∨ (e₁+e₂+e₃=3 ∧ 1 ≤ e₂))
    (hn : 3 ≤ ones+e₁+(twos+e₂)+e₃) (hp : (twos+e₂)%2=0) :
    anglePower (ones+e₁) (twos+e₂) e₃ ∨
    (ones=2 ∧ twos=0 ∧ e₁=1 ∧ e₂=0 ∧ e₃=0) ∨
    (ones=0 ∧ twos=0 ∧ e₁=0 ∧ e₂=2 ∧ e₃=1) ∨
    (ones=2 ∧ twos=1 ∧ e₁=0 ∧ e₂=1 ∧ e₃=2) := by
  by_cases hq : twos+e₂=0
  · by_cases hr : e₃=0
    · right; left; omega
    · left
      refine ⟨3,0,0,by decide,by omega,by omega,?_⟩
      norm_num
      omega
  by_cases hw : twos+e₂ + 4*e₃ ≤ 2*(ones+e₁)
  · exact Or.inl (anglePower_of_wide_window (by omega) hp hn hw)
  let lo := 2*(ones+e₁)+3*(twos+e₂)+4*e₃
  let hi := 6*(ones+e₁)+5*(twos+e₂)+4*e₃
  by_cases h : lo ≤ 16 ∧ 16 ≤ hi
  · exact Or.inl (anglePower_of_window (k:=4) (by decide) (by omega) hp h.1 h.2)
  by_cases h' : lo ≤ 32 ∧ 32 ≤ hi
  · exact Or.inl (anglePower_of_window (k:=5) (by decide) (by omega) hp h'.1 h'.2)
  dsimp [lo, hi] at h h'
  right; right
  omega
private def turnClass {I : Type} [Fintype I] (u v : I → Fin 6) (d : ℕ) : Finset I :=
  Finset.univ.filter (fun t ↦ aperture (u t) (v t) = d)

private def turnRev (i j : Fin 6) (long : Bool) : Bool :=
  if long then decide ((j-i).val ≤ (i-j).val) else decide ((i-j).val ≤ (j-i).val)

private theorem turnCost : ∀ (i j : Fin 6) (a b : Bool), i ≠ j →
    (a = true → aperture i j = 1) → (b = true → aperture i j = 2) →
    (if turnRev i j (a || b) then (i-j).val else (j-i).val) + 1 =
      (if aperture i j = 1 then 2 else 0) + (if aperture i j = 2 then 3 else 0) +
      (if aperture i j = 3 then 4 else 0) + (if a then 4 else 0) + (if b then 2 else 0) := by
  decide

private theorem chooseTurns {I : Type} [Fintype I] (u v : I → Fin 6) (hne : ∀ i, u i ≠ v i)
    {a b : ℕ} (ha : a ≤ (turnClass u v 1).card) (hb : b ≤ (turnClass u v 2).card) :
    ∃ which : I → Bool,
      (∑ i, ((if which i then (u i-v i).val else (v i-u i).val) + 1)) =
      2*(turnClass u v 1).card + 3*(turnClass u v 2).card + 4*(turnClass u v 3).card +
        4*a + 2*b := by
  classical
  obtain ⟨A, hA, hcardA⟩ := Finset.exists_subset_card_eq ha
  obtain ⟨B, hB, hcardB⟩ := Finset.exists_subset_card_eq hb
  refine ⟨fun i ↦ turnRev (u i) (v i) (decide (i ∈ A) || decide (i ∈ B)), ?_⟩
  have eq (i : I) := turnCost (u i) (v i) (decide (i ∈ A)) (decide (i ∈ B)) (hne i)
    (fun h ↦ (Finset.mem_filter.mp (hA (of_decide_eq_true h))).2)
    (fun h ↦ (Finset.mem_filter.mp (hB (of_decide_eq_true h))).2)
  simp only [eq, Finset.sum_add_distrib, decide_eq_true_eq]
  have count (p : I → Prop) [DecidablePred p] (k : ℕ) :
      (∑ i, if p i then k else 0) = k * (Finset.univ.filter p).card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  simp only [count, turnClass, Finset.filter_mem_eq_inter, Finset.univ_inter, hcardA, hcardB]

private theorem countTwosInRun (s n : ℕ) :
    (∑ i : Fin n, if stepWidth (s+i.val) = 2 then 1 else 0) =
      (s+n+2)/3 - (s+2)/3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    by_cases h : (s+n)%3=0 <;> simp [stepWidth,h] <;> omega

private theorem countOnesInRun (s n : ℕ) :
    (∑ i : Fin n, if stepWidth (s+i.val) = 1 then 1 else 0) =
      n - ((s+n+2)/3 - (s+2)/3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    by_cases h : (s+n)%3=0 <;> simp [stepWidth,h] <;> omega

private theorem countsInRun (s n : ℕ) :
    let p := (Finset.univ.filter (fun i : Fin n ↦ stepWidth (s+i.val) = 1)).card
    let q := (Finset.univ.filter (fun i : Fin n ↦ stepWidth (s+i.val) = 2)).card
    p+q=n ∧ p ≤ 2*q+2 ∧ 2*q ≤ p+2 := by
  classical
  simp only
  have h1 := countOnesInRun s n
  have h2 := countTwosInRun s n
  rw [Finset.sum_boole] at h1 h2
  simp only [Nat.cast_id] at h1 h2
  rw [h1,h2]
  omega

private structure PortTrail {B : Type} (P : PortGraph B) (m : ℕ) where
  point : ℕ → B
  leave : ℕ → Fin 6
  distinct : ∀ {i j}, i ≤ m → j ≤ m → point i = point j → i = j
  edge : ∀ i, i < m → P.dest (point i) (leave i) = point (i+1)
  pattern : ∀ i, i+1 < m →
    aperture (P.port (point i) (leave i)) (leave (i+1)) = stepWidth (i+1)

private lemma longestTrail {B : Type} [Fintype B] [Nonempty B] (P : PortGraph B) :
    ∃ (m : ℕ) (t : PortTrail P m), 1 ≤ m ∧
      ∀ j, aperture (P.port (t.point (m-1)) (t.leave (m-1))) j = stepWidth m →
        ∃ i, i + 1 < m ∧ t.point i = P.dest (t.point m) j := by
  classical
  let size := Fintype.card B
  let x : B := Classical.choice ‹Nonempty B›
  let y := P.dest x 0
  have hy : y ≠ x := P.newBlock x 0
  have t1 : PortTrail P 1 := {
    point := fun i ↦ if i=0 then x else y
    leave := fun _ ↦ 0
    distinct := by intro i j hi hj he; interval_cases i <;> interval_cases j <;> simp_all
    edge := by
      intro i hi
      have he : i=0 := by omega
      subst i
      rfl
    pattern := by intro i hi; omega }
  have bound {m : ℕ} (p : PortTrail P m) : m+1 ≤ size := by
    have h := Fintype.card_le_of_injective (fun i : Fin (m+1) ↦ p.point i.val)
      (fun a b h ↦ Fin.ext (p.distinct (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) h))
    simpa [size] using h
  have terms : ∃ n : ℕ, ∃ m, 1 ≤ m ∧ Nonempty (PortTrail P m) ∧ m+n=size :=
    ⟨size-1, 1, le_rfl, ⟨t1⟩, by have := bound t1; omega⟩
  obtain ⟨m, hm, ⟨t⟩, ht⟩ := Nat.find_spec terms
  refine ⟨m, t, hm, ?_⟩
  intro j hj
  let z := P.dest (t.point m) j
  have found : ∃ i, i ≤ m ∧ t.point i = z := by
    by_contra no
    push Not at no
    let p' (i : ℕ) := if i ≤ m then t.point i else z
    let e' (i : ℕ) := if i < m then t.leave i else j
    let t' : PortTrail P (m+1) := {
      point := p'
      leave := e'
      distinct := by
        intro i k hi hk eq
        dsimp only [p'] at eq
        split at eq <;> split at eq
        · exact t.distinct (by assumption) (by assumption) eq
        · exact (no _ (by assumption) eq).elim
        · exact (no _ (by assumption) eq.symm).elim
        · omega
      edge := by
        intro i hi
        by_cases h : i < m
        · simpa [p',e',h,show i ≤ m by omega,show i+1 ≤ m by omega] using t.edge i h
        · have : i=m := by omega
          subst i
          simp [p',e',z]
      pattern := by
        intro i hi
        have h : i < m := by omega
        by_cases hl : i+1 < m
        · simpa [p',e',h,hl,show i ≤ m by omega] using t.pattern i hl
        · have hu : i+1=m := by omega
          have hv : m-1=i := by omega
          simpa [p',e',h,hu,hv,show i ≤ m by omega] using hj }
    have hb := bound t'
    have hh := Nat.find_min' terms
      (show ∃ n, 1 ≤ n ∧ Nonempty (PortTrail P n) ∧ n + (size-(m+1)) = size from
        ⟨m+1, by omega, ⟨t'⟩, by omega⟩)
    omega
  obtain ⟨i, hi, e⟩ := found
  have im : i ≠ m := by rintro rfl; exact P.newBlock _ _ e.symm
  have ip : i+1 ≠ m := by
    intro eq
    have back := P.returnBlock (t.point i) (t.leave i)
    rw [t.edge i (by omega), eq] at back
    have same := P.separate (t.point m) (back.trans e)
    have hnot : ∀ k : Fin 6, aperture k k = 0 := by decide
    have sub : m-1=i := by omega
    rw [sub, same, hnot] at hj
    unfold stepWidth at hj
    split at hj <;> omega
  exact ⟨i, by omega, e⟩

private def arcList (i j : Fin 6) (rev : Bool) : List (Fin 6) :=
  if rev then ((List.range ((i-j).val+1)).map (fun k : ℕ ↦ j + Fin.ofNat 6 k)).reverse
  else (List.range ((j-i).val+1)).map (fun k : ℕ ↦ i + Fin.ofNat 6 k)

private lemma arcSpec : ∀ (i j : Fin 6) (rev : Bool),
    (arcList i j rev).head? = some i ∧ (arcList i j rev).getLast? = some j ∧
    (arcList i j rev).IsChain (cycleGraph 6).Adj ∧ (arcList i j rev).Nodup ∧
    (arcList i j rev).length = (if rev then (i-j).val else (j-i).val) + 1 := by
  decide

private lemma portLiftDisjoint {B V : Type} {G : SimpleGraph V} (P : PortGraph B)
    (c : B → (cycleGraph 6).Copy G) (disj : ∀ {x y : B}, x ≠ y → ∀ i j, c x i ≠ c y j)
    (spoke : ∀ x i, G.Adj (c x i) (c (P.dest x i) (P.port x i)))
    {m : ℕ} (x : Fin (m+1) → B) 
    (u v : Fin (m+1) → Fin 6) (which : Fin (m+1) → Bool)
    (fresh : ∀ {i j}, i ≠ j → x i = x j →
      (arcList (u i) (v i) (which i)).Disjoint (arcList (u j) (v j) (which j)))
    (link : ∀ i, P.dest (x i) (v i) = x (i+1))
    (back : ∀ i, P.port (x i) (v i) = u (i+1))
    (n : ℕ) (hn : 3 ≤ n)
    (hlen : (∑ i, ((if which i then (u i-v i).val else (v i-u i).val) + 1)) = n) :
    cycleGraph n ⊑ G := by
  let idx (i) := arcList (u i) (v i) (which i)
  let p (i) := (idx i).map (c (x i))
  have cert i := arcSpec (u i) (v i) (which i)
  have pn : ∑ i, (p i).length = n := by
    simp only [p, idx, List.length_map, fun i ↦ (cert i).2.2.2.2]
    exact hlen
  rw [← pn]
  apply ringOfPieces p (fun i ↦ c (x i) (u i)) (fun i ↦ c (x i) (v i))
  · intro i
    simp only [p, idx, List.head?_map, (cert i).1, Option.map_some]
  · intro i
    simp only [p, idx, List.getLast?_map, (cert i).2.1, Option.map_some]
  · intro i
    exact List.isChain_map_of_isChain _ (fun _ _ h ↦ (c (x i)).toHom.map_adj h) (cert i).2.2.1
  · intro i
    exact (cert i).2.2.2.1.map (c (x i)).injective
  · intro i j ne
    apply List.disjoint_left.mpr
    intro z hi hj
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hj
    by_cases eqx : x i = x j
    · rw [← eqx] at he
      have eqts := (c _).injective he
      subst t
      exact List.disjoint_left.mp (fresh ne eqx) hs ht
    · exact disj eqx s t he.symm
  · intro i
    simpa only [link, back] using spoke (x i) (v i)
  · omega


private lemma portLift {B V : Type} {G : SimpleGraph V} (P : PortGraph B)
    (c : B → (cycleGraph 6).Copy G) (disj : ∀ {x y : B}, x ≠ y → ∀ i j, c x i ≠ c y j)
    (spoke : ∀ x i, G.Adj (c x i) (c (P.dest x i) (P.port x i)))
    {m : ℕ} (x : Fin (m+1) → B) (xin : Function.Injective x)
    (u v : Fin (m+1) → Fin 6) (which : Fin (m+1) → Bool)
    (link : ∀ i, P.dest (x i) (v i) = x (i+1))
    (back : ∀ i, P.port (x i) (v i) = u (i+1))
    (n : ℕ) (hn : 3 ≤ n)
    (hlen : (∑ i, ((if which i then (u i-v i).val else (v i-u i).val) + 1)) = n) :
    cycleGraph n ⊑ G := by
  let idx (i) := arcList (u i) (v i) (which i)
  let p (i) := (idx i).map (c (x i))
  have cert i := arcSpec (u i) (v i) (which i)
  have pn : ∑ i, (p i).length = n := by
    simp only [p, idx, List.length_map, fun i ↦ (cert i).2.2.2.2]
    exact hlen
  rw [← pn]
  apply ringOfPieces p (fun i ↦ c (x i) (u i)) (fun i ↦ c (x i) (v i))
  · intro i
    simp only [p, idx, List.head?_map, (cert i).1, Option.map_some]
  · intro i
    simp only [p, idx, List.getLast?_map, (cert i).2.1, Option.map_some]
  · intro i
    exact List.isChain_map_of_isChain _ (fun _ _ h ↦ (c (x i)).toHom.map_adj h) (cert i).2.2.1
  · intro i
    exact (cert i).2.2.2.1.map (c (x i)).injective
  · intro i j ne
    apply List.disjoint_left.mpr
    intro z hi hj
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨t, _, he⟩ := List.mem_map.mp hj
    exact disj (fun e ↦ ne (xin e)) s t he.symm
  · intro i
    simpa only [link, back] using spoke (x i) (v i)
  · omega

private lemma terminalPair (i : Fin 6) (m : ℕ) : ∃ a b : Fin 6,
    aperture i a = stepWidth m ∧ aperture i b = stepWidth m ∧ aperture a b = 2 ∧ a ≠ b := by
  have tab : ∀ (i : Fin 6) (d : Fin 3), d.val = 1 ∨ d.val = 2 →
      ∃ a b : Fin 6, aperture i a = d.val ∧ aperture i b = d.val ∧ aperture a b = 2 ∧ a ≠ b := by
    decide
  unfold stepWidth
  split
  · exact tab i 2 (Or.inr rfl)
  · exact tab i 1 (Or.inl rfl)

private structure BackEdges {B : Type} {P : PortGraph B} {m : ℕ} (t : PortTrail P m) where
  a : Fin 6
  b : Fin 6
  i : ℕ
  j : ℕ
  lt : i < j
  inner : j+1 < m
  closeA : t.point i = P.dest (t.point m) a
  closeB : t.point j = P.dest (t.point m) b
  widthA : aperture (P.port (t.point (m-1)) (t.leave (m-1))) a = stepWidth m
  widthB : aperture (P.port (t.point (m-1)) (t.leave (m-1))) b = stepWidth m
  tip : aperture a b = 2

private lemma takeBackEdges {B : Type} [Fintype B] [Nonempty B] (P : PortGraph B) :
    ∃ (m : ℕ) (t : PortTrail P m), Nonempty (BackEdges t) := by
  obtain ⟨m, t, _, terminal⟩ := longestTrail P
  obtain ⟨a,b,ha,hb,hab,hne⟩ := terminalPair (P.port (t.point (m-1)) (t.leave (m-1))) m
  obtain ⟨i,hi,ea⟩ := terminal a ha
  obtain ⟨j,hj,eb⟩ := terminal b hb
  have ij : i ≠ j := by
    rintro rfl
    exact hne (P.separate _ (ea.symm.trans eb))
  rcases lt_or_gt_of_ne ij with l | l
  · exact ⟨m,t,⟨⟨a,b,i,j,l,hj,ea,eb,ha,hb,hab⟩⟩⟩
  · have hab' : aperture b a = 2 := by simpa [aperture,min_comm] using hab
    exact ⟨m,t,⟨⟨b,a,j,i,l,hi,eb,ea,hb,ha,hab'⟩⟩⟩

private structure PortRing {B : Type} (P : PortGraph B) (n : ℕ) [NeZero n] where
  pos : Fin n → B
  u : Fin n → Fin 6
  v : Fin n → Fin 6
  injective : Function.Injective pos
  ahead : ∀ i, P.dest (pos i) (v i) = pos (i+1)
  back : ∀ i, P.port (pos i) (v i) = u (i+1)

private lemma PortRing.different {B : Type} {P : PortGraph B} {n : ℕ} [NeZero n]
    (R : PortRing P n) (hn : 3 ≤ n) (i : Fin n) : R.u i ≠ R.v i := by
  let j := i-1
  have hj : j+1=i := sub_add_cancel _ _
  have ha := P.returnBlock (R.pos j) (R.v j)
  rw [R.ahead, R.back, hj] at ha
  intro he
  rw [he, R.ahead] at ha
  have eq := R.injective ha
  have eq' : i+1+1=i := by rw [eq,hj]
  have one : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have eq2 : (1 : Fin n) + 1 = 0 := by
    apply add_left_cancel (a:=i)
    simpa [add_assoc] using eq'
  have hv := congrArg Fin.val eq2
  simp only [Fin.val_add, one, Fin.val_zero, Nat.mod_eq_of_lt (show 1+1 < n by omega)] at hv
  omega

private lemma powerOfRing {B V : Type} {G : SimpleGraph V} (P : PortGraph B)
    (c : B → (cycleGraph 6).Copy G) (disj : ∀ {x y : B}, x ≠ y → ∀ i j, c x i ≠ c y j)
    (spoke : ∀ x i, G.Adj (c x i) (c (P.dest x i) (P.port x i)))
    {n : ℕ} [NeZero n] (R : PortRing P n) (hn : 3 ≤ n)
    (pow : anglePower (turnClass R.u R.v 1).card (turnClass R.u R.v 2).card
      (turnClass R.u R.v 3).card) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨k,a,b,hk,ha,hb,he⟩ := pow
    obtain ⟨ch, hch⟩ := chooseTurns _ _ (R.different hn) ha hb
    refine ⟨k,hk,portLift P c disj spoke R.pos R.injective R.u R.v ch R.ahead R.back _
      (le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hk)) (hch.trans he)⟩

private def intervalRing {B : Type} {P : PortGraph B} {m : ℕ} (t : PortTrail P m)
    (s l : ℕ) (a b : Fin 6) (hsm : s+l+1 < m)
    (ha : P.dest (t.point m) a = t.point s)
    (hb : P.dest (t.point m) b = t.point (s+l+1)) : PortRing P (l+3) := by
  let x (i : Fin (l+3)) := if i.val = l+2 then t.point m else t.point (s+i.val)
  let u (i : Fin (l+3)) := if i.val = 0 then P.port (t.point m) a else
    if i.val = l+2 then b else P.port (t.point (s+i.val-1)) (t.leave (s+i.val-1))
  let v (i : Fin (l+3)) := if i.val = l+2 then a else
    if i.val = l+1 then P.port (t.point m) b else t.leave (s+i.val)
  have inj : Function.Injective x := by
    intro i j he
    dsimp only [x] at he
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    split at he <;> split at he
    · omega
    · have := t.distinct (le_refl m) (by omega) he
      omega
    · have := t.distinct (by omega) (le_refl m) he
      omega
    · have := t.distinct (by omega) (by omega) he
      omega
  have cyclic (i : Fin (l+3)) :
      P.dest (x i) (v i) = x (i+1) ∧ P.port (x i) (v i) = u (i+1) := by
    have hi := i.isLt
    have val : (i+1 : Fin (l+3)).val = (i.val+1) % (l+3) := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < l+3 by omega)]
    by_cases endPt : i.val = l+2
    · have h0 : (i+1 : Fin (l+3)).val = 0 := by rw [val,endPt]; exact Nat.mod_self _
      simpa [x,v,u,endPt,h0, (Fin.ext h0 : i+1 = 0)] using ha
    have inc : (i+1 : Fin (l+3)).val = i.val+1 := by rw [val,Nat.mod_eq_of_lt (by omega)]
    have nonz : (i+1 : Fin (l+3)) ≠ 0 := by
      intro hz
      have hh := congrArg Fin.val hz
      rw [inc] at hh
      exact Nat.succ_ne_zero _ hh
    by_cases lastPt : i.val = l+1
    · have h1 := P.returnBlock (t.point m) b
      have h2 := P.returnPort (t.point m) b
      rw [hb] at h1 h2
      simpa [x,v,u,endPt,lastPt,inc,nonz,Nat.add_assoc] using And.intro h1 h2
    · have h2 : i.val+1 ≠ l+2 := by omega
      have e := t.edge (s+i.val) (by omega)
      simpa [x,v,u,endPt,lastPt,inc,h2,nonz,Nat.add_assoc] using e
  exact ⟨x,u,v,inj,fun i ↦ (cyclic i).1,fun i ↦ (cyclic i).2⟩

private def fanAngles (s l : ℕ) (left right tip : ℕ) (i : Fin (l+3)) : ℕ :=
  if i.val=0 then left else if i.val=l+2 then tip else
    if i.val=l+1 then right else stepWidth (s+i.val)

private theorem intervalAngles {B : Type} {P : PortGraph B} {m : ℕ} (t : PortTrail P m)
    (s l : ℕ) (a b : Fin 6) (hsm : s+l+1 < m)
    (ha : P.dest (t.point m) a = t.point s)
    (hb : P.dest (t.point m) b = t.point (s+l+1)) :
    let R := intervalRing t s l a b hsm ha hb
    ∀ i, aperture (R.u i) (R.v i) =
      fanAngles s l (aperture (P.port (t.point m) a) (t.leave s))
        (aperture (P.port (t.point (s+l)) (t.leave (s+l))) (P.port (t.point m) b))
        (aperture b a) i := by
  intro R i
  have hi := i.isLt
  dsimp only [R,intervalRing,fanAngles]
  by_cases z : i.val=0
  · simp [z]
  by_cases w : i.val=l+2
  · simp [z,w]
  by_cases y : i.val=l+1
  · simp [z,w,y, Nat.add_assoc]
  · simp only [z,w,y,if_false]
    have e : s+i.val-1+1 = s+i.val := by omega
    have h := t.pattern (s+i.val-1) (by omega)
    rwa [e] at h

private def marks (d x : ℕ) : ℕ := if x=d then 1 else 0

private def runCount (d s l : ℕ) := ∑ i : Fin l, marks d (stepWidth (s+i.val))

private def fanCount (d s l a b c : ℕ) :=
  runCount d (s+1) l + marks d a + marks d b + marks d c

private lemma fanSum (d s l a b c : ℕ) :
    (∑ i : Fin (l+3), marks d (fanAngles s l a b c i)) = fanCount d s l a b c := by
  unfold fanCount
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  have hj (i : Fin l) : fanAngles s l a b c i.succ.castSucc.castSucc =
      stepWidth (s+1+i.val) := by
    have hi := i.isLt
    simp only [fanAngles,Fin.val_castSucc,Fin.val_succ]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 1
    omega
  simp only [hj]
  unfold runCount
  have h0 : fanAngles s l a b c (0 : Fin (l+1)).castSucc.castSucc = a := by simp [fanAngles]
  have hb : fanAngles s l a b c (Fin.last (l+1)).castSucc = b := by simp [fanAngles]
  have hc : fanAngles s l a b c (Fin.last (l+2)) = c := by simp [fanAngles]
  rw [h0,hb,hc]
  omega

private lemma ringCount {B : Type} {P : PortGraph B} {s l a b c : ℕ} (R : PortRing P (l+3))
    (h : ∀ i, aperture (R.u i) (R.v i) = fanAngles s l a b c i) (d : ℕ) :
    (turnClass R.u R.v d).card = fanCount d s l a b c := by
  rw [← fanSum]
  simp only [turnClass, marks, ← h, Finset.sum_boole, Nat.cast_id]

private lemma runCount_one (s l : ℕ) : runCount 1 s l = l - ((s+l+2)/3 - (s+2)/3) :=
  countOnesInRun s l

private lemma runCount_two (s l : ℕ) : runCount 2 s l = (s+l+2)/3 - (s+2)/3 :=
  countTwosInRun s l

private lemma runCount_three (s l : ℕ) : runCount 3 s l = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  unfold marks stepWidth
  split <;> rfl

private lemma runCount_succ (d s l : ℕ) :
    runCount d s (l+1) = runCount d s l + marks d (stepWidth (s+l)) := by
  unfold runCount
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem unitCount {I : Type} [Fintype I] (u v : I → Fin 6)
    (h : (turnClass u v 1).card = Fintype.card I) (i : I) : aperture (u i) (v i) = 1 := by
  have eq : turnClass u v 1 = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h])
  exact (Finset.mem_filter.mp (show i ∈ turnClass u v 1 from eq ▸ Finset.mem_univ _)).2

private theorem singleCount {B : Type} {P : PortGraph B} {n m : ℕ}
    (R : PortRing P (n+3)) (s a : ℕ) (hs : m=s+n+2)
    (width : ∀ i, aperture (R.u i) (R.v i) =
      fanAngles s n a (stepWidth (m-1)) (stepWidth m) i)
    (d : ℕ) : (turnClass R.u R.v d).card = runCount d (s+1) (n+2) + marks d a := by
  rw [ringCount R width,fanCount,runCount_succ,runCount_succ]
  have h1 : m-1 = s+1+n := by omega
  have h2 : s+1+(n+1)=m := by omega
  rw [h1,h2]
  omega

private theorem singleOdd {B : Type} {P : PortGraph B} {m s l : ℕ}
    (R : PortRing P (l+3)) (a : ℕ) (hm : m=s+l+2)
    (width : ∀ i, aperture (R.u i) (R.v i) = fanAngles s l a (stepWidth (m-1)) (stepWidth m) i)
    (bad : ∀ {n} [NeZero n] (D : PortRing P n), 3 ≤ n →
      ¬ anglePower (turnClass D.u D.v 1).card (turnClass D.u D.v 2).card (turnClass D.u D.v 3).card)
    (no111 : ∀ D : PortRing P 3, (∀ i, aperture (D.u i) (D.v i) = 1) → False) :
    (runCount 2 (s+1) (l+2) + marks 2 a)%2 = 1 := by
  have angle := width 0
  simp [fanAngles] at angle
  have apos : 1 ≤ a ∧ a ≤ 3 := by
    rw [← angle]
    exact (by decide : ∀ i j : Fin 6, i ≠ j → 1 ≤ aperture i j ∧ aperture i j ≤ 3) _ _
      (R.different (by omega) 0)
  have tol : marks 1 a + marks 2 a + marks 3 a = 1 := by
    obtain ⟨alo,ahi⟩ := apos
    interval_cases a <;> decide
  have c1 := singleCount R s a hm width 1
  have c2 := singleCount R s a hm width 2
  have c3 := singleCount R s a hm width 3
  rw [runCount_three, zero_add] at c3
  have win : runCount 1 (s+1) (l+2) + runCount 2 (s+1) (l+2) = l+2 ∧
      runCount 1 (s+1) (l+2) ≤ 2*runCount 2 (s+1) (l+2)+2 ∧
      2*runCount 2 (s+1) (l+2) ≤ runCount 1 (s+1) (l+2)+2 := by
    rw [runCount_one,runCount_two]
    omega
  by_contra hn
  have p := anglePower_of_periodic_path win.2.1 win.2.2 (Or.inl tol) (by omega) (by omega)
  have hbad := bad R (by omega)
  rw [c1,c2,c3] at hbad
  rcases p with p | ⟨h1,h2,h3,h4,h5⟩ | ex | ex
  · exact hbad p
  · have z : l=0 := by omega
    subst l
    apply no111 R
    apply unitCount
    simpa using (show (turnClass R.u R.v 1).card = 3 by omega)
  · omega
  · omega

private lemma singleBackOdd {B : Type} {P : PortGraph B} {m s : ℕ} (t : PortTrail P m)
    (a : Fin 6) (hs : s+1 < m) (ha : P.dest (t.point m) a = t.point s)
    (htip : aperture (P.port (t.point (m-1)) (t.leave (m-1))) a = stepWidth m)
    (bad : ∀ {n} [NeZero n] (D : PortRing P n), 3 ≤ n →
      ¬ anglePower (turnClass D.u D.v 1).card (turnClass D.u D.v 2).card (turnClass D.u D.v 3).card)
    (no111 : ∀ D : PortRing P 3, (∀ i, aperture (D.u i) (D.v i) = 1) → False) :
    (runCount 2 (s+1) (m-s) + marks 2 (aperture (P.port (t.point m) a) (t.leave s)))%2=1 := by
  let l := m-s-2
  have hm : m=s+l+2 := by dsimp [l]; omega
  have he : m-1=s+l+1 := by omega
  let b := P.port (t.point (m-1)) (t.leave (m-1))
  have e := t.edge (m-1) (by omega)
  rw [show m-1+1=m by omega] at e
  have hb := P.returnBlock (t.point (m-1)) (t.leave (m-1))
  rw [e] at hb
  change P.dest (t.point m) b = t.point (m-1) at hb
  have hP := P.returnPort (t.point (m-1)) (t.leave (m-1))
  rw [e] at hP
  change P.port (t.point m) b = t.leave (m-1) at hP
  let R := intervalRing t s l a b (by omega) ha (hb.trans (congrArg t.point he))
  have width := intervalAngles t s l a b (by omega) ha (hb.trans (congrArg t.point he))
  have inner : aperture (P.port (t.point (s+l)) (t.leave (s+l))) (P.port (t.point m) b)
      = stepWidth (m-1) := by
    rw [hP,he]
    exact t.pattern (s+l) (by omega)
  rw [inner] at width
  have heq : aperture b a = stepWidth m := htip
  rw [heq] at width
  simpa [show m-s=l+2 by omega] using singleOdd R _ hm width bad no111

private def isTwoTurn (i j : Fin 6) : ℕ := if aperture i j = 2 then 1 else 0

private theorem oddTriple (a b c : Fin 6) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (isTwoTurn a b + isTwoTurn b c + isTwoTurn c a) % 2 = 1 := by
  exact (by decide : ∀ a b c : Fin 6, a ≠ b → b ≠ c → c ≠ a →
    (isTwoTurn a b + isTwoTurn b c + isTwoTurn c a) % 2 = 1) a b c hab hbc hca

private lemma doubleBackEven {B : Type} {P : PortGraph B} {m : ℕ} (t : PortTrail P m)
    (E : BackEdges t) (l : ℕ) (hl : E.j = E.i+l+1)
    (bad : ∀ {n} [NeZero n] (D : PortRing P n), 3 ≤ n →
      ¬ anglePower (turnClass D.u D.v 1).card (turnClass D.u D.v 2).card (turnClass D.u D.v 3).card)
    (no111 : ∀ D : PortRing P 3, (∀ i, aperture (D.u i) (D.v i) = 1) → False) :
    let L := aperture (P.port (t.point m) E.a) (t.leave E.i)
    let H := aperture (P.port (t.point (E.i+l)) (t.leave (E.i+l))) (P.port (t.point m) E.b)
    (fanCount 2 E.i l L H 2)%2=0 := by
  intro L H
  have h₁ := E.lt
  have h₂ := E.inner
  let x := P.port (t.point (E.i+l)) (t.leave (E.i+l))
  let y := t.leave E.j
  let z := P.port (t.point m) E.b
  have hed := t.edge (E.i+l) (by omega)
  rw [← hl] at hed
  have dx : P.dest (t.point E.j) x = t.point (E.i+l) := by
    have h := P.returnBlock (t.point (E.i+l)) (t.leave (E.i+l))
    rwa [hed] at h
  have dy := t.edge E.j (by omega)
  have dz : P.dest (t.point E.j) z = t.point m := by
    have h := P.returnBlock (t.point m) E.b
    rwa [← E.closeB] at h
  have xy : x ≠ y := by
    intro he
    rw [he, dy] at dx
    have := t.distinct (by omega) (by omega) dx
    omega
  have yz : y ≠ z := by
    intro he
    rw [← he, dy] at dz
    have := t.distinct (by omega) (by omega) dz
    omega
  have zx : z ≠ x := by
    intro he
    rw [he, dx] at dz
    have := t.distinct (by omega) (by omega) dz
    omega
  have tab := oddTriple x y z xy yz zx
  have width : aperture x y = stepWidth E.j := by
    have h := t.pattern (E.i+l) (by omega)
    rwa [← hl] at h
  have qa := singleBackOdd t E.a (by omega) E.closeA.symm E.widthA bad no111
  have qb := singleBackOdd t E.b h₂ E.closeB.symm E.widthB bad no111
  change (runCount 2 (E.i+1) (m-E.i) + marks 2 L)%2=1 at qa
  change (runCount 2 (E.j+1) (m-E.j) + marks 2 (aperture z y))%2=1 at qb
  have sym (a b : Fin 6) : aperture a b = aperture b a := min_comm _ _
  change (marks 2 (aperture x y) + marks 2 (aperture y z) + marks 2 (aperture z x))%2=1 at tab
  rw [width,sym y z,sym z x] at tab
  change (marks 2 (stepWidth E.j) + marks 2 (aperture z y) + marks 2 H)%2=1 at tab
  rw [runCount_two] at qa qb
  rw [fanCount, runCount_two]
  have h : (E.i+1+(m-E.i)+2)/3=(E.j+1+(m-E.j)+2)/3 := by congr 1; omega
  rw [h] at qa
  have count : (E.j+1+2)/3 = (E.i+1+l+2)/3 + marks 2 (stepWidth E.j) := by
    by_cases he : E.j % 3 = 0 <;> simp [marks,stepWidth,he] <;> omega
  have m₂ : marks 2 2 = 1 := rfl
  rw [m₂]
  omega


private def PortGraph.join {B : Type} (P : PortGraph B) (x y : B) : Prop :=
  ∃ i, P.dest x i = y

private noncomputable def PortGraph.dir {B : Type} (P : PortGraph B) (x y : B) : Fin 6 :=
  open Classical in if h : P.join x y then h.choose else 0

private noncomputable def PortGraph.turn {B : Type} (P : PortGraph B) (x y z : B) : ℕ :=
  aperture (P.dir y x) (P.dir y z)

private theorem PortGraph.dir_dest {B : Type} (P : PortGraph B) (x : B) (i : Fin 6) :
    P.dir x (P.dest x i) = i := by
  have h : P.join x (P.dest x i) := ⟨i, rfl⟩
  rw [PortGraph.dir, dif_pos h]
  exact P.separate _ h.choose_spec

private theorem PortGraph.dest_dir {B : Type} (P : PortGraph B) {x y : B} (h : P.join x y) :
    P.dest x (P.dir x y) = y := by
  obtain ⟨i,rfl⟩ := h
  rw [P.dir_dest]

private theorem PortGraph.port_dir {B : Type} (P : PortGraph B) {x y : B} (h : P.join x y) :
    P.port x (P.dir x y) = P.dir y x := by
  obtain ⟨i,rfl⟩ := h
  rw [P.dir_dest]
  have eq := P.dir_dest (P.dest x i) (P.port x i)
  rw [P.returnBlock] at eq
  exact eq.symm

private theorem orderedRing {B : Type} (P : PortGraph B) {n : ℕ} [NeZero n]
    (x : Fin n → B) (nd : Function.Injective x) (join : ∀ i, P.join (x i) (x (i+1))) :
    ∃ R : PortRing P n, R.pos = x ∧
      ∀ i, aperture (R.u i) (R.v i) = P.turn (x (i-1)) (x i) (x (i+1)) := by
  refine ⟨⟨x, fun i ↦ P.dir (x i) (x (i-1)), fun i ↦ P.dir (x i) (x (i+1)), nd,
    fun i ↦ P.dest_dir (join i), ?_⟩, rfl, fun _ ↦ rfl⟩
  intro i
  simpa only [add_sub_cancel_right] using P.port_dir (join i)

private structure PortMotion {B : Type} (P : PortGraph B) where
  f : B → B
  inj : Function.Injective f
  join : ∀ {x y}, P.join x y → P.join (f x) (f y)
  turn : ∀ {x y z}, P.join y x → P.join y z →
    P.turn (f x) (f y) (f z) = P.turn x y z

private theorem sumTurnClasses {I : Type} [Fintype I] (u v : I → Fin 6) (h : ∀ i, u i ≠ v i) :
    (turnClass u v 1).card + (turnClass u v 2).card + (turnClass u v 3).card = Fintype.card I := by
  classical
  have hsum i : (if aperture (u i) (v i) = 1 then 1 else 0) +
      (if aperture (u i) (v i) = 2 then 1 else 0) + (if aperture (u i) (v i) = 3 then 1 else 0)
      = (1 : ℕ) :=
    (by decide : ∀ a b : Fin 6, a ≠ b → (if aperture a b = 1 then 1 else 0) +
      (if aperture a b = 2 then 1 else 0) + (if aperture a b = 3 then 1 else 0) = (1 : ℕ))
      (u i) (v i) (h i)
  have e := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ ↦ hsum i)
  simpa only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_univ, turnClass] using e

private theorem midpointTurns {I : Type} [Fintype I] (u v : I → Fin 6) (h : ∀ i, u i ≠ v i)
    (hq : 1 ≤ (turnClass u v 2).card) (he : (turnClass u v 2).card % 2 = 0) :
    ∃ which : I → Bool,
      (∑ i, ((if which i then (u i-v i).val else (v i-u i).val) + 1)) = 4*Fintype.card I := by
  let p := (turnClass u v 1).card
  let q := (turnClass u v 2).card
  let r := (turnClass u v 3).card
  have hs : p+q+r = Fintype.card I := sumTurnClasses u v h
  change 1 ≤ q at hq
  change q%2 = 0 at he
  obtain ⟨w, len⟩ := chooseTurns u v h (a := p/2) (b := q/2+p%2)
    (show p/2 ≤ p by omega) (show q/2 + p%2 ≤ q by omega)
  refine ⟨w, len.trans ?_⟩
  change 2*p + 3*q + 4*r + 4*(p/2) + 2*(q/2+p%2) = _
  omega

private theorem costAtTurn : ∀ a b : Fin 6, a ≠ b → ∀ t : Bool,
    (if turnRev a b t then (a-b).val else (b-a).val) + 1 =
       if t then 7 - aperture a b else 1 + aperture a b := by decide

private theorem outerTurnCost (sw : Bool) (inside : ℕ) (sz : inside=4 ∨ inside=6) :
    let ds : Fin 6 → ℕ := ![if sw then 3 else 1,2,if sw then 1 else 3,1,2,3]
    let longs : Fin 6 → Bool := ![!sw,false,sw,true,decide (inside=4),false]
    inside + ∑ i, (if longs i then 7-ds i else 1+ds i) = 32 := by
  rcases sz with rfl | rfl <;> cases sw <;> decide

private theorem adjacentTurnCost : ∀ (p q z : Fin 6) (l m r : ℕ),
    l+m+r=4 → (l=1 ∨ l=2) → (m=1 ∨ m=2) → (r=1 ∨ r=2) →
    p ≠ q → aperture z p = l → aperture z q = r →
    (m=2 ∧ aperture p q=2) ∨ (m=1 ∧ (aperture p q=1 ∨ aperture p q=3)) := by
  intro p q z l m r hl h1 h2 h3 hp hzp hzq
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    try omega
  all_goals
    revert hp hzp hzq
    revert p q z
    decide


private lemma joinedBack {B : Type} {P : PortGraph B} {a b : B} (hab : P.join a b) :
    P.join b a := by
  obtain ⟨i,rfl⟩ := hab
  exact ⟨_,P.returnBlock a i⟩

private lemma portsApart {B : Type} {P : PortGraph B} {a b : B} (hab : P.join a b) : a ≠ b := by
  obtain ⟨i,rfl⟩ := hab
  exact (P.newBlock a i).symm

private lemma turnFlip {B : Type} (P : PortGraph B) (a b c : B) :
    P.turn a b c = P.turn c b a := min_comm _ _

private lemma straightTwo {B : Type} {P : PortGraph B} {a b c d : B}
    (h3 : P.turn a b c = 3) (h2 : P.turn c b d = 2) : P.turn a b d = 1 :=
  (by decide : ∀ i j k : Fin 6, aperture i j = 3 → aperture j k = 2 → aperture i k = 1) _ _ _ h3 h2

private theorem noPortTriangle {B : Type} (P : PortGraph B)
    (trans : ∀ (s t : B) (i j : Fin 6), ∃ M : PortMotion P,
      M.f s = t ∧ M.f (P.dest s i) = P.dest t j)
    (no4 : ∀ R : PortRing P 4, 1 ≤ (turnClass R.u R.v 2).card →
      (turnClass R.u R.v 2).card % 2 = 0 → False)
    {a b c : B} (ab : P.join a b) (bc : P.join b c) (ca : P.join c a)
    (atB : P.turn a b c = 3) (atC : P.turn b c a = 2) (atA : P.turn c a b = 2) :
    False := by
  classical
  have ba := joinedBack ab
  have cb := joinedBack bc
  obtain ⟨M, mb, ma⟩ := trans b c (P.dir b a) (P.dir c b)
  rw [P.dest_dir ba, P.dest_dir cb] at ma
  let d := M.f c
  have cd : P.join c d := mb ▸ M.join bc
  have db : P.join d b := ma ▸ M.join ca
  have atC' : P.turn b c d = 3 := by
    simpa only [ma, mb, d] using (M.turn ba bc).trans atB
  have atD : P.turn c d b = 2 := by
    simpa only [ma, mb, d] using (M.turn cb ca).trans atC
  have atB' : P.turn d b c = 2 := by
    simpa only [ma, mb, d] using (M.turn (joinedBack ca) ab).trans atA
  have ad : a ≠ d := by
    intro e
    rw [← e] at atC'
    omega
  have w1 : P.turn a b d = 1 := straightTwo atB ((turnFlip P c b d).trans atB')
  have w3 : P.turn d c a = 1 := straightTwo ((turnFlip P d c b).trans atC') atC
  let x : Fin 4 → B := ![a,b,d,c]
  have inj : Function.Injective x := by
    have ab' := portsApart ab
    have bc' := portsApart bc
    have ca' := portsApart ca
    have cd' := portsApart cd
    have db' := portsApart db
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [x] at eq ⊢ <;> tauto
  have edges (i : Fin 4) : P.join (x i) (x (i+1)) := by
    fin_cases i
    · exact ab
    · exact joinedBack db
    · exact joinedBack cd
    · exact ca
  obtain ⟨R, _, coeff⟩ := orderedRing P x inj edges
  have width (i : Fin 4) : aperture (R.u i) (R.v i) = (![2,1,2,1] : Fin 4 → ℕ) i := by
    rw [coeff]
    fin_cases i
    · exact atA
    · exact w1
    · exact (turnFlip P b d c).trans atD
    · exact w3
  have count : (turnClass R.u R.v 2).card = 2 := by
    simp only [turnClass, width]
    decide
  exact no4 R (by omega) (by omega)

private theorem joinFlip {B : Type} {P : PortGraph B} {x y : B} (e : P.join x y) : P.join y x := by
  obtain ⟨i,rfl⟩ := e
  exact ⟨P.port x i,P.returnBlock x i⟩

private structure SpokeFace {B : Type} (P : PortGraph B) (t a b z d c : B) : Prop where
  simple : [t,a,b,z,d,c].Nodup
  ta : P.join t a
  ab : P.join a b
  bz : P.join b z
  zd : P.join z d
  dc : P.join d c
  ct : P.join c t
  tip : P.turn a t c = 2
  leftStraight : P.turn t a b = 3
  rightStraight : P.turn t c d = 3
  widths :
    let l := P.turn a b z
    let m := P.turn b z d
    let r := P.turn z d c
    (l=1 ∨ l=2) ∧ (m=1 ∨ m=2) ∧ (r=1 ∨ r=2) ∧ l+m+r=4


private theorem SpokeFace.move {B : Type} {P : PortGraph B} {t a b z d c : B}
    (s : SpokeFace P t a b z d c) (g : PortMotion P) :
    SpokeFace P (g.f t) (g.f a) (g.f b) (g.f z) (g.f d) (g.f c) := by
  refine ⟨s.simple.map g.inj, g.join s.ta, g.join s.ab, g.join s.bz, g.join s.zd,
    g.join s.dc, g.join s.ct, (g.turn s.ta (joinFlip s.ct)).trans s.tip,
    (g.turn (joinFlip s.ta) s.ab).trans s.leftStraight,
    (g.turn s.ct (joinFlip s.dc)).trans s.rightStraight, ?_⟩
  simp only [g.turn (joinFlip s.ab) s.bz, g.turn (joinFlip s.bz) s.zd,
    g.turn (joinFlip s.zd) s.dc]
  exact s.widths

private theorem oppositeIsUnique {B : Type} {P : PortGraph B} {t a b d : B}
    (hb : P.join a b) (hd : P.join a d) (h1 : P.turn t a b=3) (h2 : P.turn t a d=3) :
    b = d := by
  have tab : ∀ u v w : Fin 6, aperture u v=3 → aperture u w=3 → v=w := by decide
  have e := tab _ _ _ h1 h2
  exact (P.dest_dir hb).symm.trans ((congrArg (P.dest a) e).trans (P.dest_dir hd))

private def orbitTriple {B : Type} (f : B → B) (x : B) : Fin 3 → B := ![x,f x,f (f x)]

private theorem orbitTriple_next {B : Type} (f : B → B) (x : B) (h3 : f (f (f x))=x) :
    ∀ i : Fin 3, f (orbitTriple f x i) = orbitTriple f x (i+1) := by
  intro i
  fin_cases i <;> first | rfl | exact h3

private theorem rotateFace {B : Type} {P : PortGraph B} {t a b z d c : B}
    (s : SpokeFace P t a b z d c) (g : PortMotion P) (gt : g.f t=t)
    (ga : g.f a=c) (ga₃ : g.f (g.f (g.f a))=a) :
    g.f b = d ∧ g.f (g.f (g.f b))=b ∧
    ∀ i : Fin 3, SpokeFace P t (orbitTriple g.f a i) (orbitTriple g.f b i)
      (orbitTriple g.f z i) (orbitTriple g.f b (i+1)) (orbitTriple g.f a (i+1)) := by
  have img := s.move g
  rw [gt,ga] at img
  have gb : g.f b = d := oppositeIsUnique img.ab (joinFlip s.dc) img.leftStraight s.rightStraight
  have img₃ := ((s.move g).move g).move g
  rw [gt,ga₃] at img₃
  simp only [gt] at img₃
  have gb₃ : g.f (g.f (g.f b))=b := oppositeIsUnique img₃.ab s.ab img₃.leftStraight s.leftStraight
  refine ⟨gb,gb₃,?_⟩
  intro i
  fin_cases i
  · change SpokeFace P t a b z (g.f b) (g.f a)
    rwa [gb,ga]
  · change SpokeFace P t (g.f a) (g.f b) (g.f z) (g.f (g.f b)) (g.f (g.f a))
    simpa only [gt,gb,ga] using s.move g
  · change SpokeFace P t (g.f (g.f a)) (g.f (g.f b)) (g.f (g.f z)) b a
    have img₂ := (s.move g).move g
    rw [← ga,← gb,ga₃,gb₃] at img₂
    simpa only [gt] using img₂

private theorem SpokeFace.flipTurn {B : Type} (P : PortGraph B) (x y z : B) :
    P.turn x y z = P.turn z y x := min_comm _ _

private theorem frameOuter {B : Type} {P : PortGraph B}
    {t a b z d c e w z' z'' : B}
    (s : SpokeFace P t a b z d c)
    (s' : SpokeFace P t c d z' w e)
    (s'' : SpokeFace P t e w z'' b a)
    (g : PortMotion P) (gz : g.f z=z') (ge : g.f e=a) (gw : g.f w=b)
    (hn : z ≠ e) (hr : z ≠ w) (hz : z ≠ z') :
    [t,a,b,z,d,z',w,e].Nodup := by
  have hza : z' ≠ a := by rw [← gz,← ge]; exact g.inj.ne hn
  have hzb : z' ≠ b := by rw [← gz,← gw]; exact g.inj.ne hr
  have h := s.simple
  have h' := s'.simple
  have h'' := s''.simple
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h h' h'' ⊢
  grind

private theorem frameOuterEdges {B : Type} {P : PortGraph B}
    {t a b z d c e w z' z'' : B}
    (s : SpokeFace P t a b z d c) (s' : SpokeFace P t c d z' w e)
    (s'' : SpokeFace P t e w z'' b a) :
    let v : Fin 8 → B := ![t,a,b,z,d,z',w,e]
    ∀ i, P.join (v i) (v (i+1)) := by
  intro v i
  fin_cases i <;> first | exact s.ta | exact s.ab | exact s.bz | exact s.zd | exact s'.bz | exact s'.zd | exact s'.dc | exact joinFlip s''.ta

private theorem frameOuterAngles {B : Type} {P : PortGraph B}
    {t a b z d c e w z' z'' : B}
    (s : SpokeFace P t a b z d c) (s' : SpokeFace P t c d z' w e)
    (s'' : SpokeFace P t e w z'' b a)
    (g : PortMotion P) (ga : g.f a = c) (gb : g.f b = d) (gz : g.f z = z')
    (gd : g.f d=w) (gc : g.f c=e) :
    let v : Fin 8 → B := ![t,a,b,z,d,z',w,e]
    let ds : Fin 8 → ℕ := ![2,3,P.turn a b z,P.turn b z d,
      P.turn z d z',P.turn b z d,P.turn z d c,3]
    ∀ i, P.turn (v (i-1)) (v i) (v (i+1)) = ds i := by
  intro v ds i
  have mid := g.turn (joinFlip s.bz) s.zd
  have right := g.turn (joinFlip s.zd) s.dc
  rw [gb,gz,gd] at mid
  rw [gz,gd,gc] at right
  fin_cases i <;> first | exact s''.tip | exact s.leftStraight | rfl | exact mid | exact right | exact (SpokeFace.flipTurn _ _ _ _).trans s'.rightStraight

private structure SpokeHub {B : Type} (P : PortGraph B) (t z : B) (ns rs : Fin 3 → B) : Prop where
  core : [t,ns 0,rs 0,ns 1,rs 1,ns 2,rs 2,z].Nodup
  edge1 : ∀ i, P.join t (ns i)
  edge2 : ∀ i, P.join (ns i) (rs i)
  edge3 : ∀ i, P.join (rs i) z
  firstAngle : ∀ i, P.turn t (ns i) (rs i) = 3
  secondAngle : ∀ i, P.turn (ns i) (rs i) z = 1
  rootAngle : ∀ i, P.turn (ns i) t (ns (i+1))=2
  endAngle : ∀ i, P.turn (rs i) z (rs (i+1))=2

private theorem makeHub {B : Type} {P : PortGraph B} {t z : B} {ns rs : Fin 3 → B}
    (f : ∀ i : Fin 3, SpokeFace P t (ns i) (rs i) z (rs (i+1)) (ns (i+1)))
    (g : PortMotion P) (gz : g.f z=z)
    (gn : ∀ i, g.f (ns i)=ns (i+1)) (gr : ∀ i, g.f (rs i)=rs (i+1)) :
    SpokeHub P t z ns rs := by
  have l m := (f m).widths
  have equal (i : Fin 3) : P.turn (ns i) (rs i) z = P.turn z (rs (i+1)) (ns (i+1)) := by
    have h := g.turn (joinFlip (f i).ab) (f i).bz
    rw [gn,gr,gz] at h
    exact h.symm.trans (SpokeFace.flipTurn _ _ _ _)
  have ends i : P.turn (ns i) (rs i) z = 1 ∧ P.turn (rs i) z (rs (i+1)) = 2 := by
    have h := l i
    have he := equal i
    dsimp only at h
    omega
  refine ⟨?_,fun i ↦ (f i).ta,fun i ↦ (f i).ab,fun i ↦ (f i).bz,
    fun i ↦ (f i).leftStraight,fun i ↦ (ends i).1,fun i ↦ (f i).tip,fun i ↦ (ends i).2⟩
  have h0 := (f 0).simple
  have h1 := (f 1).simple
  have h2 := (f 2).simple
  change [t, ns 0, rs 0, z, rs 1, ns 1].Nodup at h0
  change [t, ns 1, rs 1, z, rs 2, ns 2].Nodup at h1
  change [t, ns 2, rs 2, z, rs 0, ns 0].Nodup at h2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h0 h1 h2 ⊢
  grind

private theorem firstLayerCollision {B : Type} {P : PortGraph B} {t : B} {n r : Fin 3 → B}
    (s : ∀ i : Fin 3, SpokeFace P t (n i) (r i) (n (i+2)) (r (i+1)) (n (i+1))) :
    t ≠ r 0 ∧ ∀ i : Fin 3, P.join t (n i) ∧ P.join (n i) (r 0) ∧
      P.turn (n i) t (n (i+1))=2 := by
  refine ⟨?_,fun i ↦ ⟨(s i).ta,?_,(s i).tip⟩⟩
  · have h := (s 0).simple
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    exact h.1.2.1
  · fin_cases i
    · exact (s 0).ab
    · exact (s 2).zd
    · exact joinFlip (s 0).bz

private theorem secondLayerCollision {B : Type} {P : PortGraph B} {t : B} {n r : Fin 3 → B}
    (s : ∀ i : Fin 3, SpokeFace P t (n i) (r i) (r (i+2)) (r (i+1)) (n (i+1)))
    (g : PortMotion P) (gr : ∀ i, g.f (r i)=r (i+1)) :
    ∃ d : ℕ, (d=1 ∨ d=2) ∧ ∀ i : Fin 3, P.join (r i) (r (i+1)) ∧
      P.turn (r (i+1)) (r i) (r (i+2)) = d := by
  let d := P.turn (r 1) (r 0) (r 2)
  have hw := (s 1).widths
  have dsmall : d=1 ∨ d=2 := hw.2.1
  have edge (i : Fin 3) : P.join (r i) (r (i+1)) := by
    fin_cases i <;> first | exact (s 1).zd | exact (s 2).zd | exact (s 0).zd | exact joinFlip (s 1).zd | exact joinFlip (s 2).zd | exact joinFlip (s 0).zd
  refine ⟨d,dsmall,fun i ↦ ⟨edge i,?_⟩⟩
  have h := g.turn (edge 0) (joinFlip (edge 2))
  change P.turn (g.f (r 1)) (g.f (r 0)) (g.f (r 2)) = d at h
  rw [gr,gr,gr] at h
  have h' := g.turn (edge 1) (joinFlip (edge 0))
  change P.turn (g.f (r 2)) (g.f (r 1)) (g.f (r 0)) = P.turn (r 2) (r 1) (r 0) at h'
  rw [gr,gr,gr] at h'
  fin_cases i <;> first | rfl | exact h | exact h'.trans h

private def ThreePaths {B : Type} (P : PortGraph B) : Prop :=
  ∃ t u : B, t ≠ u ∧ ∃ n : Fin 3 → B, ∀ i : Fin 3,
    P.join t (n i) ∧ P.join (n i) u ∧ P.turn (n i) t (n (i+1))=2

private def UniformTri {B : Type} (P : PortGraph B) : Prop :=
  ∃ (r : Fin 3 → B) (d : ℕ), (d=1 ∨ d=2) ∧
    ∀ i : Fin 3, P.join (r i) (r (i+1)) ∧ P.turn (r (i+1)) (r i) (r (i+2))=d

private def ShortOuter {B : Type} (P : PortGraph B) : Prop :=
  ∃ (v : Fin 8 → B) (l m j r : ℕ), Function.Injective v ∧ (∀ i, P.join (v i) (v (i+1))) ∧
    (l=1 ∨ l=2) ∧ (r=1 ∨ r=2) ∧ (l+m+r=4) ∧
    ((m=2 ∧ j=2) ∨ (m=1 ∧ (j=1 ∨ j=3))) ∧
    ∀ i, P.turn (v (i-1)) (v i) (v (i+1)) = (![2,3,l,m,j,m,r,3] : Fin 8 → ℕ) i

private theorem completeFan {B : Type} {P : PortGraph B} {t a b z d c : B}
    (s : SpokeFace P t a b z d c) (g : PortMotion P)
    (gt : g.f t=t) (ga : g.f a=c) (ga₃ : g.f (g.f (g.f a))=a)
    (no4 : ¬ ThreePaths P) (noTri : ¬ UniformTri P) (no8 : ¬ ShortOuter P) :
    g.f z=z ∧ g.f b=d ∧ g.f (g.f (g.f b))=b ∧
      SpokeHub P t z (orbitTriple g.f a) (orbitTriple g.f b) := by
  obtain ⟨gb,gb₃,faces⟩ := rotateFace s g gt ga ga₃
  let n := orbitTriple g.f a
  let r := orbitTriple g.f b
  have f (i : Fin 3) : SpokeFace P t (n i) (r i) (orbitTriple g.f z i) (r (i+1)) (n (i+1)) :=
    faces i
  have fn := orbitTriple_next g.f a ga₃
  have fr := orbitTriple_next g.f b gb₃
  have negN : z ≠ n 2 := by
    intro eq
    have h (i : Fin 3) : orbitTriple g.f z i=n (i+2) := by
      fin_cases i
      · exact eq
      · change g.f z = a
        rw [eq]
        exact ga₃
      · change g.f (g.f z) = g.f a
        rw [eq]
        exact congrArg g.f ga₃
    have inc := firstLayerCollision (fun i ↦ h i ▸ f i)
    exact no4 ⟨t,r 0,inc.1,n,inc.2⟩
  have negR : z ≠ r 2 := by
    intro eq
    have h (i : Fin 3) : orbitTriple g.f z i=r (i+2) := by
      fin_cases i
      · exact eq
      · change g.f z = b
        rw [eq]
        exact gb₃
      · change g.f (g.f z) = g.f b
        rw [eq]
        exact congrArg g.f gb₃
    have inc := secondLayerCollision (fun i ↦ h i ▸ f i) g fr
    exact noTri ⟨r,inc⟩
  have fixed : g.f z=z := by
    by_contra hn
    let v : Fin 8 → B := ![t,n 0,r 0,z,r 1,g.f z,r 2,n 2]
    have simpF := frameOuter (f 0) (f 1) (f 2) g rfl ga₃ gb₃ negN negR (Ne.symm hn)
    have inj : Function.Injective v := by
      have hn' : (List.ofFn v).Nodup := by exact simpF
      exact List.nodup_ofFn.mp hn'
    let l := P.turn (n 0) (r 0) z
    let m := P.turn (r 0) z (r 1)
    let q := P.turn z (r 1) (n 1)
    let j := P.turn z (r 1) (g.f z)
    have h := (f 0).widths
    have hl : l=1 ∨ l=2 := h.1
    have hm : m=1 ∨ m=2 := h.2.1
    have hq : q=1 ∨ q=2 := h.2.2.1
    have hsum : l+m+q=4 := h.2.2.2
    have htarget : (m=2 ∧ j=2) ∨ (m=1 ∧ (j=1 ∨ j=3)) := by
      have tab : ∀ p u v : Fin 6, u ≠ v →
          ((aperture p u=1 ∧ aperture p v=1) → aperture u v=2) ∧
          ((aperture p u+aperture p v=3) → aperture u v=1 ∨ aperture u v=3) := by decide
      have hd : P.dir (r 1) z ≠ P.dir (r 1) (g.f z) := by
        intro eq
        apply hn
        have hh := congrArg (P.dest (r 1)) eq
        exact (P.dest_dir (f 1).bz).symm.trans (hh.symm.trans (P.dest_dir (joinFlip (f 0).zd)))
      have hb := tab (P.dir (r 1) (n 1)) _ _ hd
      have q' : aperture (P.dir (r 1) (n 1)) (P.dir (r 1) z) = q :=
        SpokeFace.flipTurn _ _ _ _
      have l' : aperture (P.dir (r 1) (n 1)) (P.dir (r 1) (g.f z)) = l :=
        g.turn (joinFlip (f 0).ab) (f 0).bz
      change ((_=1 ∧ _=1) → j=2) ∧ (_+_=3 → j=1 ∨ j=3) at hb
      rw [q',l'] at hb
      rcases hm with hm | hm
      · exact Or.inr ⟨hm,hb.2 (by omega)⟩
      · exact Or.inl ⟨hm,hb.1 ⟨by omega, by omega⟩⟩
    apply no8
    exact ⟨v,l,m,j,q,inj, frameOuterEdges (f 0) (f 1) (f 2),hl,hq,hsum,htarget,
      frameOuterAngles (f 0) (f 1) (f 2) g rfl rfl rfl rfl rfl⟩
  refine ⟨fixed,gb,gb₃,makeHub (fun i ↦ ?_) g fixed fn fr⟩
  have e : orbitTriple g.f z i=z := by fin_cases i <;> simp [orbitTriple,fixed]
  exact e ▸ f i

private theorem fixedTurnDirections {I : Type} [Fintype I] (u v : I → Fin 6)
    (ds : I → ℕ) (longs : I → Bool) (angles : ∀ i, aperture (u i) (v i) = ds i)
    (pos : ∀ i, 0 < ds i) (n : ℕ)
    (arithmetic : (∑ i, (if longs i then 7 - ds i else 1 + ds i)) = n) :
    ∃ which : I → Bool, (∑ i, ((if which i then (u i-v i).val else (v i-u i).val) + 1)) = n := by
  refine ⟨fun i ↦ turnRev (u i) (v i) (longs i), ?_⟩
  have h i : u i ≠ v i := by
    intro eq
    have hh := angles i
    rw [eq] at hh
    simp [aperture] at hh
    exact (Nat.ne_of_gt (pos i)) hh.symm
  have hf i := costAtTurn (u i) (v i) (h i) (longs i)
  simp only [hf,angles]
  exact arithmetic

private def firstOuterAngles (l m j r : ℕ) : Fin 8 → ℕ := ![2,3,l,m,j,m,r,3]
private def firstOuterLong (m j : ℕ) : Fin 8 → Bool :=
  ![decide (m=1 ∧ j=1),false,decide (m=2),decide (m=1),false,decide (m=1),decide (m=2),false]

private theorem firstOuterSpec (l m j r : ℕ) (hl : l=1 ∨ l=2) (hr : r=1 ∨ r=2)
    (hst : l+m+r=4) (hj : (m=2 ∧ j=2) ∨ (m=1 ∧ (j=1 ∨ j=3))) :
    (∀ i, 0 < firstOuterAngles l m j r i) ∧
    (∑ i, (if firstOuterLong m j i then 7-firstOuterAngles l m j r i
      else 1+firstOuterAngles l m j r i)) = 32 := by
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,(rfl|rfl)⟩ <;> first | omega | decide

private theorem secondOuterSpec :
    let ds : Fin 8 → ℕ := ![2,3,2,1,2,1,2,3]
    let longs : Fin 8 → Bool := ![false,false,false,true,false,true,false,false]
    (∀ i, 0 < ds i) ∧ (∑ i, (if longs i then 7-ds i else 1+ds i)) = 32 := by decide

private lemma cornerTransport {B : Type} (P : PortGraph B)
    (trans : ∀ (s t : B) (i j : Fin 6), ∃ M : PortMotion P,
      M.f s = t ∧ M.f (P.dest s i) = P.dest t j)
    {t a c t' a' c' : B} (ta : P.join t a) (tc : P.join t c)
    (ta' : P.join t' a') (tc' : P.join t' c')
    (ap : P.turn a t c = 2) (ap' : P.turn a' t' c' = 2) :
    ∃ M : PortMotion P, M.f t=t' ∧
      ((M.f a=a' ∧ M.f c=c') ∨ (M.f a=c' ∧ M.f c=a')) := by
  have tab : ∀ i j : Fin 6, aperture i j=2 → ∃ k, aperture i k=1 ∧ aperture j k=1 := by decide
  obtain ⟨k,hk₁,hk₂⟩ := tab _ _ ap
  obtain ⟨q,hq₁,hq₂⟩ := tab _ _ ap'
  obtain ⟨M,mt,mk⟩ := trans t t' k q
  have he : P.join t (P.dest t k) := ⟨k,rfl⟩
  have key (x) (h : P.join t x) (hx : aperture (P.dir t x) k=1) :
      aperture (P.dir t' (M.f x)) q=1 := by
    have T := M.turn h he
    rw [mt,mk] at T
    simpa only [PortGraph.turn,P.dir_dest,hx] using T
  have pa := key a ta hk₁
  have pc := key c tc hk₂
  have ha : P.join t' (M.f a) := mt ▸ M.join ta
  have hc : P.join t' (M.f c) := mt ▸ M.join tc
  have tt := M.turn ta tc
  rw [mt, ap] at tt
  have cases : ∀ i j k l q : Fin 6, aperture i j=2 → aperture k l=2 →
      aperture i q=1 → aperture j q=1 → aperture k q=1 → aperture l q=1 →
      (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by decide
  refine ⟨M,mt,?_⟩
  rcases cases _ _ _ _ _ tt ap' pa pc hq₁ hq₂ with ⟨e,f⟩|⟨e,f⟩
  · left
    exact ⟨(P.dest_dir ha).symm.trans ((congrArg _ e).trans (P.dest_dir ta')),
      (P.dest_dir hc).symm.trans ((congrArg _ f).trans (P.dest_dir tc'))⟩
  · right
    exact ⟨(P.dest_dir ha).symm.trans ((congrArg _ e).trans (P.dest_dir tc')),
      (P.dest_dir hc).symm.trans ((congrArg _ f).trans (P.dest_dir ta'))⟩

private lemma SpokeFace.reverse {B : Type} {P : PortGraph B} {t a b z d c : B}
    (F : SpokeFace P t a b z d c) : SpokeFace P t c d z b a := by
  have nd := F.simple
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil,and_true] at nd
  refine ⟨?_,joinFlip F.ct,joinFlip F.dc,joinFlip F.zd,joinFlip F.bz,joinFlip F.ab,
    joinFlip F.ta,(turnFlip _ _ _ _).trans F.tip,F.rightStraight,F.leftStraight,?_⟩
  · simp_all [List.nodup_cons, List.mem_cons, not_or, ne_comm]
  · have h := F.widths
    dsimp only at h ⊢
    rw [turnFlip P c d z, turnFlip P d z b,turnFlip P z b a]
    exact ⟨h.2.2.1,h.2.1,h.1,by omega⟩

private theorem transferFace {B : Type} (P : PortGraph B)
    (trans : ∀ (s t : B) (i j : Fin 6), ∃ M : PortMotion P,
      M.f s = t ∧ M.f (P.dest s i) = P.dest t j)
    {t a b z d c t' a' c' : B} (F : SpokeFace P t a b z d c)
    (ta' : P.join t' a') (tc' : P.join t' c') (ap' : P.turn a' t' c'=2) :
    ∃ b' z' d', SpokeFace P t' a' b' z' d' c' := by
  obtain ⟨M,mt,h⟩ := cornerTransport P trans F.ta (joinFlip F.ct) ta' tc' F.tip ap'
  have F' := F.move M
  rw [mt] at F'
  rcases h with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h'] at F'
  · exact ⟨_,_,_,F'⟩
  · exact ⟨_,_,_,F'.reverse⟩

private theorem pointRotation {B : Type} (P : PortGraph B)
    (rot : ∀ s : B, ∃ M : PortMotion P, M.f s=s ∧
      (∀ i, M.f (P.dest s i)=P.dest s (i+2)) ∧ ∀ y, M.f (M.f (M.f y))=y)
    {t a c : B} (ta : P.join t a) (tc : P.join t c) (turn : P.turn a t c=2) :
    ∃ M : PortMotion P, M.f t=t ∧ M.f a=c ∧ ∀ y, M.f (M.f (M.f y))=y := by
  obtain ⟨i,rfl⟩ := ta
  obtain ⟨j,rfl⟩ := tc
  simp only [PortGraph.turn,P.dir_dest] at turn
  obtain ⟨M,mt,mi,cycle⟩ := rot t
  rcases (by decide : ∀ i j : Fin 6, aperture i j=2 → i+2=j ∨ i+2+2=j) i j turn with e|e
  · exact ⟨M,mt,e ▸ mi i,cycle⟩
  · let N : PortMotion P := {
      f := fun y ↦ M.f (M.f y)
      inj := M.inj.comp M.inj
      join := fun h ↦ M.join (M.join h)
      turn := fun h k ↦ (M.turn (M.join h) (M.join k)).trans (M.turn h k) }
    exact ⟨N,by simp [N,mt],by simp [N,mi,e], fun y ↦ (cycle _).trans (cycle y)⟩

private def crossArcOK (a b c d : Fin 6) (sw x y : Bool) : Bool :=
  let l := arcList a (if sw then c else d) x
  let r := arcList (if sw then d else c) b y
  l.all (fun z ↦ !r.contains z) && (l.length+r.length == 4 || l.length+r.length == 6)

set_option maxHeartbeats 800000 in
private theorem crossArcs : ∀ a b c d : Fin 6,
    a ≠ c → b ≠ d → a.val%2=c.val%2 → b.val%2=d.val%2 → a.val%2 ≠ b.val%2 →
    ∃ sw x y : Bool, crossArcOK a b c d sw x y = true := by
  decide

private theorem crossArcsSpec (a b c d : Fin 6) (hac : a ≠ c) (hbd : b ≠ d)
    (hac' : a.val%2=c.val%2) (hbd' : b.val%2=d.val%2) (hab : a.val%2 ≠ b.val%2) :
    ∃ sw x y : Bool,
      let l := arcList a (if sw then c else d) x
      let r := arcList (if sw then d else c) b y
      l.Disjoint r ∧ (l.length + r.length = 4 ∨ l.length + r.length = 6) := by
  obtain ⟨sw,x,y,h⟩ := crossArcs a b c d hac hbd hac' hbd' hab
  refine ⟨sw,x,y,?_⟩
  simp only [crossArcOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨List.disjoint_left.mpr h.1,h.2⟩
private def outsidePositions : Fin 6 → Fin 8 := ![1,2,3,5,6,7]

private def outsideAngles (sw : Bool) : Fin 6 → ℕ :=
  ![if sw then 3 else 1, 2, if sw then 1 else 3, 1, 2, 3]

private def outsideLong (sw : Bool) (inside : ℕ) : Fin 8 → Bool :=
  ![false,!sw,false,sw,false,true,decide (inside=4),false]

private theorem doubleVisitChoices (a b c d : Fin 6) (hac : a ≠ c) (hbd : b ≠ d)
    (hac' : a.val%2=c.val%2) (hbd' : b.val%2=d.val%2) (hab : a.val%2 ≠ b.val%2)
    (u v : Bool → Fin 8 → Fin 6)
    (central : ∀ sw, u sw 0 = a ∧ v sw 0 = (if sw then c else d) ∧
      u sw 4 = (if sw then d else c) ∧ v sw 4 = b)
    (angles : ∀ sw i, aperture (u sw (outsidePositions i)) (v sw (outsidePositions i)) =
      outsideAngles sw i) :
    ∃ (sw : Bool) (w : Fin 8 → Bool),
      (arcList (u sw 0) (v sw 0) (w 0)).Disjoint (arcList (u sw 4) (v sw 4) (w 4)) ∧
      (∑ i, ((if w i then (u sw i - v sw i).val else (v sw i - u sw i).val) + 1)) = 32 := by
  obtain ⟨sw,x,y,hh,sz⟩ := crossArcsSpec a b c d hac hbd hac' hbd' hab
  obtain ⟨e0,e1,e2,e3⟩ := central sw
  rw [←e0,←e1,←e2,←e3] at hh sz
  let inside := (arcList (u sw 0) (v sw 0) x).length + (arcList (u sw 4) (v sw 4) y).length
  let w (i : Fin 8) := if i=0 then x else if i=4 then y
    else turnRev (u sw i) (v sw i) (outsideLong sw inside i)
  refine ⟨sw,w,by simpa [w] using hh,?_⟩
  let len (i : Fin 8) := (if w i then (u sw i-v sw i).val else (v sw i-u sw i).val) + 1
  change (∑ i, len i) = 32
  have heq : (∑ i : Fin 8, len i) = len 0 + len 4 + ∑ i, len (outsidePositions i) := by
    simp [Fin.sum_univ_succ, outsidePositions]
    omega
  have hcentral : len 0 + len 4 = inside := by
    simp [len, w, inside, (arcSpec _ _ _).2.2.2.2]
  rw [heq,hcentral]
  have hout (i : Fin 6) :
      len (outsidePositions i) =
        if outsideLong sw inside (outsidePositions i) then 7 - outsideAngles sw i
        else 1 + outsideAngles sw i := by
    have avoid := (by decide : ∀ i : Fin 6, outsidePositions i ≠ 0 ∧ outsidePositions i ≠ 4) i
    have pos := (by decide : ∀ z i, 0 < outsideAngles z i) sw i
    have ne : u sw (outsidePositions i) ≠ v sw (outsidePositions i) := by
      intro h
      have h' := angles sw i
      rw [h] at h'
      simp [aperture] at h'
      omega
    simpa [len, w, avoid, angles] using
      costAtTurn (u sw (outsidePositions i)) (v sw (outsidePositions i)) ne
        (outsideLong sw inside (outsidePositions i))
  simp only [hout]
  have fin (i : Fin 6) : outsideLong sw inside (outsidePositions i) =
      ![!sw,false,sw,true,decide (inside=4),false] i := by fin_cases i <;> rfl
  simp only [fin]
  exact outerTurnCost sw inside sz
private theorem evenTheta (a b : Fin 3 → Fin 6)
    (ha : Function.Injective a) (hb : Function.Injective b) (q : Fin 3 → ℕ) :
    let turns (i j : Fin 3) := q i + q j + isTwoTurn (a i) (a j) + isTwoTurn (b i) (b j)
    turns 0 1 % 2 = 0 ∨ turns 1 2 % 2 = 0 ∨ turns 2 0 % 2 = 0 := by
  have h₁ := oddTriple (a 0) (a 1) (a 2) (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
  have h₂ := oddTriple (b 0) (b 1) (b 2) (hb.ne (by decide)) (hb.ne (by decide)) (hb.ne (by decide))
  dsimp only
  omega
private theorem joinNe {B : Type} {P : PortGraph B} {x y : B} (h : P.join x y) : x ≠ y := by
  obtain ⟨i,rfl⟩ := h
  exact (P.newBlock x i).symm

private theorem squareOfThreePaths {B : Type} (P : PortGraph B) (h : ThreePaths P) :
    ∃ R : PortRing P 4, 1 ≤ (turnClass R.u R.v 2).card ∧ (turnClass R.u R.v 2).card % 2=0 := by
  obtain ⟨t,u,htu,n,h⟩ := h
  let a (i : Fin 3) := P.dir t (n i)
  let b (i : Fin 3) := P.dir u (n i)
  let q (i : Fin 3) := isTwoTurn (P.dir (n i) t) (P.dir (n i) u)
  have aSucc (i : Fin 3) : a i ≠ a (i+1) := by
    intro e
    have ht : aperture (a i) (a (i+1))=2 := (h i).2.2
    simp [e,aperture] at ht
  have ai : Function.Injective a := by
    intro i j he
    have h0 := aSucc 0
    have h1 := aSucc 1
    have h2 := aSucc 2
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h0 he).elim | exact (h0 he.symm).elim | exact (h1 he).elim | exact (h1 he.symm).elim | exact (h2 he).elim | exact (h2 he.symm).elim
  have ni : Function.Injective n := fun i j e ↦ ai (congrArg (P.dir t) e)
  have bi : Function.Injective b := by
    intro i j he
    exact ni ((P.dest_dir (joinFlip (h i).2.1)).symm.trans
      ((congrArg (P.dest u) he).trans (P.dest_dir (joinFlip (h j).2.1))))
  have ev := evenTheta a b ai bi q
  have find : ∃ i : Fin 3,
      (q i + q (i+1) + isTwoTurn (a i) (a (i+1)) + isTwoTurn (b i) (b (i+1)))%2=0 := by
    rcases ev with he | he | he
    · exact ⟨0,he⟩
    · exact ⟨1,he⟩
    · exact ⟨2,he⟩
  obtain ⟨i,he⟩ := find
  let j := i+1
  let vs : Fin 4 → B := ![t,n i,u,n j]
  have nij : n i ≠ n j := by
    apply ni.ne
    exact (by decide : ∀ i : Fin 3, i ≠ i+1) i
  have niT := joinNe (h i).1
  have njT := joinNe (h j).1
  have niU := joinNe (h i).2.1
  have njU := joinNe (h j).2.1
  have vi : Function.Injective vs := by
    apply List.nodup_ofFn.mp
    change [t,n i,u,n j].Nodup
    simp [htu,niT,njT,niU,njU.symm,nij]
  have links (k : Fin 4) : P.join (vs k) (vs (k+1)) := by
    fin_cases k <;> first | exact (h i).1 | exact (h i).2.1 | exact joinFlip (h j).2.1 | exact joinFlip (h j).1
  obtain ⟨R,_,dists⟩ := orderedRing P vs vi links
  refine ⟨R,?_⟩
  have eq : (turnClass R.u R.v 2).card =
      q i + q j + isTwoTurn (a i) (a j) + isTwoTurn (b i) (b j) := by
    unfold turnClass
    conv_lhs =>
      rw [← Nat.cast_id (Finset.univ.filter _).card, ← Finset.sum_boole]
    simp only [dists, Fin.sum_univ_succ, Fin.isValue, Fin.default_eq_zero, Matrix.cons_val_zero,
      Fin.val_zero, Fin.succ_zero_eq_one]
    change ((if P.turn (n j) t (n i)=2 then 1 else 0) +
      ((if P.turn t (n i) u=2 then 1 else 0) + ((if P.turn (n i) u (n j)=2 then 1 else 0) +
       ((if P.turn u (n j) t=2 then 1 else 0) + 0)))) = _
    rw [SpokeFace.flipTurn P (n j) t (n i), SpokeFace.flipTurn P u (n j) t]
    simp only [q,a,b,isTwoTurn,PortGraph.turn,add_zero]
    ac_rfl
  have htip : isTwoTurn (a i) (a j)=1 := by
    unfold isTwoTurn
    rw [show aperture (a i) (a j) = 2 from (h i).2.2]
    rfl
  rw [eq]
  exact ⟨by omega,he⟩

private lemma farAndNear {B : Type} {P : PortGraph B} {n r z s : B}
    (hn : P.turn n r z = 1) (hs : P.turn z r s = 3) : P.turn n r s = 2 :=
  (by decide : ∀ a b c : Fin 6, aperture a b = 1 → aperture b c = 3 → aperture a c = 2) _ _ _ hn hs

private lemma dirDiff {B : Type} {P : PortGraph B} {t x y : B}
    (hx : P.join t x) (hy : P.join t y) (ne : x ≠ y) : P.dir t x ≠ P.dir t y :=
  fun eq ↦ ne ((P.dest_dir hx).symm.trans ((congrArg (P.dest t) eq).trans (P.dest_dir hy)))

private def twoLoopPermutation (sw : Bool) : Fin 8 → Fin 7 :=
  ![0, if sw then 4 else 6, 5, if sw then 6 else 4, 0, 3, 2, 1]

set_option maxHeartbeats 1300000 in
private lemma doubledRoot {B V : Type} {P : PortGraph B} {G : SimpleGraph V}
    (emb : B → (cycleGraph 6).Copy G) (disj : ∀ {x y : B}, x ≠ y → ∀ i j, emb x i ≠ emb y j)
    (spoke : ∀ x i, G.Adj (emb x i) (emb (P.dest x i) (P.port x i)))
    {t z : B} {n r s : Fin 3 → B} (H : SpokeHub P t z n r) (K : SpokeHub P z t r s)
    (apart : ∀ i j, n i ≠ s j) : cycleGraph 32 ⊑ G := by
  let vlist := [t,n 0,r 0,s 0,n 1,r 1,s 1]
  have uniq : vlist.Nodup := by
    have u := H.core
    have v := K.core
    dsimp only [vlist]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true] at u v ⊢
    grind
  let v (i : Fin 7) : B := vlist.get i
  let x (sw : Bool) (i : Fin 8) := v (twoLoopPermutation sw i)
  let u (sw : Bool) (i : Fin 8) := P.dir (x sw i) (x sw (i-1))
  let w (sw : Bool) (i : Fin 8) := P.dir (x sw i) (x sw (i+1))
  have fresh (sw : Bool) {i j : Fin 8} (ne : i ≠ j) (eq : x sw i = x sw j) :
      i = 0 ∧ j = 4 ∨ i = 4 ∧ j = 0 :=
    (by decide : ∀ sw i j, i ≠ j → twoLoopPermutation sw i = twoLoopPermutation sw j →
      i = 0 ∧ j = 4 ∨ i = 4 ∧ j = 0) _ _ _ ne (uniq.injective_get eq)
  have edges (sw : Bool) (i : Fin 8) : P.join (x sw i) (x sw (i+1)) := by
    cases sw <;> fin_cases i <;> first
      | exact H.edge1 _ | exact H.edge2 _ | exact K.edge2 _ | exact K.edge3 _
      | exact joinFlip (H.edge1 _) | exact joinFlip (H.edge2 _)
      | exact joinFlip (K.edge2 _) | exact joinFlip (K.edge3 _)
  have middle (i : Fin 3) := farAndNear (H.secondAngle i) (K.firstAngle i)
  have flip (a b c : B) : P.turn a b c = P.turn c b a := min_comm _ _
  have outer (sw : Bool) (i : Fin 6) : aperture (u sw (outsidePositions i)) (w sw (outsidePositions i))
      = outsideAngles sw i := by
    change P.turn _ _ _ = _
    cases sw <;> fin_cases i <;> first
      | exact H.firstAngle _ | exact K.secondAngle _ | exact middle _
      | exact (flip _ _ _).trans (H.firstAngle _) | exact (flip _ _ _).trans (K.secondAngle _)
      | exact (flip _ _ _).trans (middle _)
  let a := P.dir t (n 0)
  let b := P.dir t (s 0)
  let c := P.dir t (n 1)
  let d := P.dir t (s 1)
  have n01 : aperture a c = 2 := H.rootAngle 0
  have s01 : aperture b d = 2 := K.endAngle 0
  have par : ∀ a b : Fin 6, aperture a b = 2 → a ≠ b ∧ a.val%2=b.val%2 := by decide
  have nsp (i : Fin 3) : b ≠ P.dir t (n i) :=
    dirDiff (joinFlip (K.edge3 0)) (H.edge1 i) (apart i 0).symm
  have opp : a.val%2 ≠ b.val%2 :=
    (by decide : ∀ a c e b : Fin 6, aperture a c = 2 → aperture c e = 2 → aperture e a = 2 →
      b ≠ a → b ≠ c → b ≠ e → a.val%2 ≠ b.val%2) _ _ _ _
      n01 (H.rootAngle 1) (H.rootAngle 2) (nsp 0) (nsp 1) (nsp 2)
  obtain ⟨sw, choice, cross, total⟩ := doubleVisitChoices a b c d (par _ _ n01).1 (par _ _ s01).1
    (par _ _ n01).2 (par _ _ s01).2 opp u w (fun sw ↦ by cases sw <;> exact ⟨rfl,rfl,rfl,rfl⟩) outer
  apply portLiftDisjoint P emb disj spoke (x sw) (u sw) (w sw) choice _ _ _ 32 (by decide) total
  · intro i j ne eq
    rcases fresh sw ne eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact cross
    · exact cross.symm
  · exact fun i ↦ P.dest_dir (edges sw i)
  · intro i
    simpa only [u,w,add_sub_cancel_right] using P.port_dir (edges sw i)

private lemma orbitHits {B : Type} {n s : Fin 3 → B} (g : B → B)
    (gn : ∀ i, g (n i) = n (i+1)) (gs : ∀ i, g (s i) = s (i+1))
    {i j : Fin 3} (h : n i = s j) (k : Fin 3) : ∃ l, n k = s l := by
  have h1 := congrArg g h
  rw [gn, gs] at h1
  have h2 := congrArg g h1
  rw [gn, gs] at h2
  rcases (by decide : ∀ a k : Fin 3, k=a ∨ k=a+1 ∨ k=a+1+1) i k with e | e | e <;> subst k
  · exact ⟨_,h⟩
  · exact ⟨_,h1⟩
  · exact ⟨_,h2⟩

private lemma movingTriple {B : Type} {f : B → B} {y : B} {n : Fin 3 → B}
    (fy : f y = y) (fn : ∀ i, f (n i) = n (i+1)) {i : Fin 3} (ne : n i ≠ n (i+1)) :
    y ≠ n i := by
  intro e
  have h := congrArg f e
  rw [fy, fn, e] at h
  exact ne h

set_option maxHeartbeats 1000000 in
private lemma distinctHubEnds {B : Type} {P : PortGraph B} {t z y : B} {n r s : Fin 3 → B}
    (H : SpokeHub P t z n r) (K : SpokeHub P z y r s)
    (g : PortMotion P) (gt : g.f t=t) (gy : g.f y=y)
    (gn : ∀ i, g.f (n i)=n (i+1)) (gs : ∀ i, g.f (s i)=s (i+1))
    (nt : t ≠ y) (apart : ∀ i j, n i ≠ s j)
    (no8 : ∀ R : PortRing P 8, 1 ≤ (turnClass R.u R.v 2).card →
      (turnClass R.u R.v 2).card % 2 = 0 → False) : False := by
  let list := [t,n 0,r 0,s 0,y,s 1,r 1,n 1]
  have distinct : list.Nodup := by
    have h := H.core
    have k := K.core
    dsimp only [list]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true] at h k ⊢
    have hn0 := movingTriple gy gn (i:=0) (by change n 0 ≠ n 1; tauto)
    have hn1 := movingTriple gy gn (i:=1) (by change n 1 ≠ n 2; tauto)
    have hs0 := movingTriple gt gs (i:=0) (by change s 0 ≠ s 1; tauto)
    have hs1 := movingTriple gt gs (i:=1) (by change s 1 ≠ s 2; tauto)
    grind
  let x (i : Fin 8) := list.get i
  have edges (i : Fin 8) : P.join (x i) (x (i+1)) := by
    fin_cases i <;> first | exact H.edge1 _ | exact H.edge2 _ | exact K.edge2 _ | exact K.edge3 _
                          | exact joinFlip (H.edge1 _) | exact joinFlip (H.edge2 _)
                          | exact joinFlip (K.edge2 _) | exact joinFlip (K.edge3 _)
  obtain ⟨R, _, coeff⟩ := orderedRing P x distinct.injective_get edges
  have mid (i : Fin 3) := farAndNear (H.secondAngle i) (K.firstAngle i)
  have flip (a b c : B) : P.turn a b c = P.turn c b a := min_comm _ _
  have angles (i : Fin 8) : aperture (R.u i) (R.v i) = (![2,3,2,1,2,1,2,3] : Fin 8 → ℕ) i := by
    rw [coeff]
    fin_cases i
    · exact (flip _ _ _).trans (H.rootAngle 0)
    · exact H.firstAngle 0
    · exact mid 0
    · exact K.secondAngle 0
    · exact K.endAngle 0
    · exact (flip _ _ _).trans (K.secondAngle 1)
    · exact (flip _ _ _).trans (mid 1)
    · exact (flip _ _ _).trans (H.firstAngle 1)
  have ct : (turnClass R.u R.v 2).card = 4 := by
    simp only [turnClass, angles]
    decide
  exact no8 R (by omega) (by omega)

private lemma shortHubCollision {B : Type} {P : PortGraph B} {t z : B} {n r s : Fin 3 → B}
    (H : SpokeHub P t z n r) (K : SpokeHub P z t r s)
    {j : Fin 3} (eq : s 0 = n j)
    (no4 : ∀ R : PortRing P 4, 1 ≤ (turnClass R.u R.v 2).card →
      (turnClass R.u R.v 2).card % 2 = 0 → False) : False := by
  have mid := farAndNear (H.secondAngle 0) (K.firstAngle 0)
  have n0 : n 0 ≠ s 0 := by
    intro e
    rw [e] at mid
    simp [PortGraph.turn, aperture] at mid
  have jnz : j ≠ 0 := by rintro rfl; exact n0 eq.symm
  have flip (a b c : B) : P.turn a b c = P.turn c b a := min_comm _ _
  have atT : P.turn (s 0) t (n 0) = 2 := by
    rw [eq]
    fin_cases j
    · contradiction
    · exact (flip _ _ _).trans (H.rootAngle 0)
    · exact H.rootAngle 2
  let list := [t,n 0,r 0,s 0]
  have nodup : list.Nodup := by
    have h := H.core
    have k := K.core
    dsimp only [list]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true] at h k ⊢
    grind
  let x (i : Fin 4) := list.get i
  have edges (i : Fin 4) : P.join (x i) (x (i+1)) := by
    fin_cases i
    · exact H.edge1 0
    · exact H.edge2 0
    · exact K.edge2 0
    · exact K.edge3 0
  obtain ⟨R, _, coeff⟩ := orderedRing P x nodup.injective_get edges
  have angles (i : Fin 4) : aperture (R.u i) (R.v i) = (![2,3,2,1] : Fin 4 → ℕ) i := by
    rw [coeff]
    fin_cases i
    · exact atT
    · exact H.firstAngle 0
    · exact mid
    · exact K.secondAngle 0
  have ct : (turnClass R.u R.v 2).card = 2 := by
    simp only [turnClass,angles]
    decide
  exact no4 R (by omega) (by omega)

private lemma twoHubsElim {B V : Type} {P : PortGraph B} {G : SimpleGraph V}
    (emb : B → (cycleGraph 6).Copy G) (disj : ∀ {x y : B}, x ≠ y → ∀ i j, emb x i ≠ emb y j)
    (spoke : ∀ x i, G.Adj (emb x i) (emb (P.dest x i) (P.port x i)))
    (no32 : ¬ cycleGraph 32 ⊑ G)
    (no3p : ¬ ThreePaths P)
    (no4 : ∀ R : PortRing P 4, 1 ≤ (turnClass R.u R.v 2).card →
      (turnClass R.u R.v 2).card % 2 = 0 → False)
    (no8 : ∀ R : PortRing P 8, 1 ≤ (turnClass R.u R.v 2).card →
      (turnClass R.u R.v 2).card % 2 = 0 → False)
    {t z y : B} {n r s : Fin 3 → B}
    (H : SpokeHub P t z n r) (K : SpokeHub P z y r s) (g : PortMotion P)
    (gt : g.f t=t) (gy : g.f y=y) (gn : ∀ i, g.f (n i)=n (i+1))
    (gs : ∀ i, g.f (s i)=s (i+1)) : False := by
  classical
  by_cases ne : ∀ i j, n i ≠ s j
  · by_cases eq : y=t
    · subst y
      exact no32 (doubledRoot emb disj spoke H K ne)
    · exact distinctHubEnds H K g gt gy gn gs (Ne.symm eq) ne no8
  · push Not at ne
    obtain ⟨i,j,ij⟩ := ne
    by_cases eq : y=t
    · subst y
      obtain ⟨k,hk⟩ := orbitHits g.f gs gn ij.symm 0
      exact shortHubCollision H K hk no4
    · apply no3p
      refine ⟨t,y,Ne.symm eq,n,fun k ↦ ⟨H.edge1 k,?_,H.rootAngle k⟩⟩
      obtain ⟨l,hl⟩ := orbitHits g.f gn gs ij k
      rw [hl]
      exact K.edge3 l

private theorem squareOfTwoTriangle {B : Type} (P : PortGraph B)
    (rotate : ∀ {t a b : B}, P.join t a → P.join t b → P.turn a t b=2 →
      ∃ g : PortMotion P, g.f t=t ∧ g.f a=b ∧ g.f (g.f (g.f a))=a)
    {t a b : B} (ta : P.join t a) (tb : P.join t b) (ab : P.join a b)
    (two : P.turn a t b=2) :
    ∃ R : PortRing P 4, 1 ≤ (turnClass R.u R.v 2).card ∧ (turnClass R.u R.v 2).card % 2=0 := by
  obtain ⟨g,fix,step,revolve⟩ := rotate ta tb two
  let c := g.f b
  have back : g.f c = a := by
    change g.f (g.f b) = a
    rwa [step] at revolve
  have tc : P.join t c := by simpa only [fix] using g.join tb
  have bc : P.join b c := by simpa only [step] using g.join ab
  have ca : P.join c a := by simpa only [back] using g.join bc
  have angle1 : P.turn b t c = 2 := by
    have h := g.turn ta tb
    rw [fix,step,two] at h
    exact h
  have angle2 : P.turn c t a = 2 := by
    have h := g.turn tb tc
    rw [fix,back,angle1] at h
    exact h
  let vs : Fin 4 → B := ![t,a,b,c]
  have simple : Function.Injective vs := by
    apply List.nodup_ofFn.mp
    change [t,a,b,c].Nodup
    simp [joinNe ta,joinNe tb,joinNe tc,joinNe ab,(joinNe ca).symm,joinNe bc]
  have links (i : Fin 4) : P.join (vs i) (vs (i+1)) := by
    fin_cases i <;> first | exact ta | exact ab | exact bc | exact joinFlip tc
  obtain ⟨R,_,dists⟩ := orderedRing P vs simple links
  let pa := P.dir b a
  let pt := P.dir b t
  let pc := P.dir b c
  have vone : P.turn t a b = P.turn t b c := by
    have h := g.turn (joinFlip ta) ab
    rw [fix,step] at h
    exact h.symm
  have vthree : P.turn b c t = P.turn a b t := by
    have h := g.turn (joinFlip ab) (joinFlip tb)
    rwa [fix,step] at h
  have edge_eq : ∀ {x y : B}, P.join b x → P.join b y → P.dir b x=P.dir b y → x=y := by
    intro x y hx hy eq
    exact (P.dest_dir hx).symm.trans ((congrArg (P.dest b) eq).trans (P.dest_dir hy))
  have weights := oddTriple pa pc pt
    (fun e ↦ (joinNe ca).symm (edge_eq (joinFlip ab) bc e))
    (fun e ↦ (joinNe tc).symm (edge_eq bc (joinFlip tb) e))
    (fun e ↦ joinNe ta (edge_eq (joinFlip tb) (joinFlip ab) e))
  have eq : (turnClass R.u R.v 2).card =
      1 + (isTwoTurn pa pc + isTwoTurn pc pt + isTwoTurn pt pa) := by
    unfold turnClass
    conv_lhs => rw [← Nat.cast_id (Finset.univ.filter _).card, ← Finset.sum_boole]
    simp only [dists, Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one]
    change ((if P.turn c t a=2 then 1 else 0) +
      ((if P.turn t a b=2 then 1 else 0) + ((if P.turn a b c=2 then 1 else 0) +
       ((if P.turn b c t=2 then 1 else 0) + 0)))) = _
    rw [angle2,vone,vthree,SpokeFace.flipTurn P t b c,SpokeFace.flipTurn P a b t]
    simp only [if_true,add_zero,pa,pt,pc,isTwoTurn,PortGraph.turn]
    ac_rfl
  exact ⟨R,by omega,by omega⟩

private theorem uniformTriangleExcluded {B : Type} (P : PortGraph B)
    (rot : ∀ s : B, ∃ M : PortMotion P, M.f s=s ∧
      (∀ i, M.f (P.dest s i)=P.dest s (i+2)) ∧ ∀ y, M.f (M.f (M.f y))=y)
    (no111 : ∀ R : PortRing P 3, (∀ i, aperture (R.u i) (R.v i)=1) → False)
    (no4 : ∀ R : PortRing P 4, 1 ≤ (turnClass R.u R.v 2).card →
      (turnClass R.u R.v 2).card%2=0 → False) : ¬ UniformTri P := by
  rintro ⟨r,d,hd,h⟩
  rcases hd with rfl | rfl
  · have h0 := joinNe (h 0).1
    have h1 := joinNe (h 1).1
    have h2 := joinNe (h 2).1
    have inj : Function.Injective r := by
      intro i j e
      fin_cases i <;> fin_cases j <;> first | rfl | exact (h0 e).elim | exact (h0 e.symm).elim | exact (h1 e).elim | exact (h1 e.symm).elim | exact (h2 e).elim | exact (h2 e.symm).elim
    obtain ⟨R,_,angs⟩ := orderedRing P r inj (fun i ↦ (h i).1)
    apply no111 R
    intro i
    rw [angs,SpokeFace.flipTurn,show i-1=i+2 from (by decide : ∀ i : Fin 3, i-1=i+2) i]
    exact (h i).2
  · have point {t a b : B} (ta : P.join t a) (tb : P.join t b) (turn : P.turn a t b=2) :
        ∃ M : PortMotion P, M.f t=t ∧ M.f a=b ∧ M.f (M.f (M.f a))=a := by
      obtain ⟨M,h₁,h₂,h₃⟩ := pointRotation P rot ta tb turn
      exact ⟨M,h₁,h₂,h₃ a⟩
    obtain ⟨R,hp,he⟩ := squareOfTwoTriangle P (fun ha hb ht ↦ point ha hb ht)
      (h 0).1 (joinFlip (h 2).1) (h 1).1 (h 0).2
    exact no4 R hp he

private lemma fanExceptional {l s A H : ℕ}
    (a₁ : 1 ≤ A) (a₃ : A ≤ 3) (h₁ : 1 ≤ H) (h₃ : H ≤ 3)
    (even : fanCount 2 s l A H 2 % 2 = 0)
    (absent : ¬ anglePower (fanCount 1 s l A H 2) (fanCount 2 s l A H 2)
      (fanCount 3 s l A H 2)) :
    (l=0 ∧ ((A=2 ∧ H=3) ∨ (A=3 ∧ H=2))) ∨ (l=3 ∧ A=3 ∧ H=3) := by
  let p := runCount 1 (s+1) l
  let q := runCount 2 (s+1) l
  let e (d : ℕ) := marks d A + marks d H + marks d 2
  have prop : p+q=l ∧ p ≤ 2*q+2 ∧ 2*q ≤ p+2 := by
    dsimp only [p,q]
    rw [runCount_one,runCount_two]
    omega
  have three : e 1 + e 2 + e 3 = 3 ∧ 1 ≤ e 2 := by
    dsimp only [e]
    interval_cases A <;> interval_cases H <;> decide
  have fa (d) : fanCount d s l A H 2 = runCount d (s+1) l + e d := by
    simp [e,fanCount,Nat.add_assoc]
  rw [fa,fa,fa,runCount_three,zero_add] at absent
  rw [fa] at even
  have res := anglePower_of_periodic_path prop.2.1 prop.2.2 (Or.inr three) (by omega) even
  rcases res with pow | case₁ | case₂ | case₃
  · exact (absent pow).elim
  · omega
  · left
    refine ⟨by omega,?_⟩
    obtain ⟨_,_,e1,e2,e3⟩ := case₂
    dsimp only [e,marks] at e1 e2 e3
    interval_cases A <;> interval_cases H <;> norm_num at *
  · right
    refine ⟨by omega,?_⟩
    obtain ⟨_,_,e1,e2,e3⟩ := case₃
    dsimp only [e,marks] at e1 e2 e3
    interval_cases A <;> interval_cases H <;> norm_num at *

private lemma PortRing.link {B : Type} {P : PortGraph B} {n : ℕ} [NeZero n] (R : PortRing P n)
    (i : Fin n) : P.join (R.pos i) (R.pos (i+1)) := ⟨_,R.ahead i⟩

private lemma PortRing.turn_eq {B : Type} {P : PortGraph B} {n : ℕ} [NeZero n] (R : PortRing P n)
    (i : Fin n) : P.turn (R.pos (i-1)) (R.pos i) (R.pos (i+1)) = aperture (R.u i) (R.v i) := by
  have next (j : Fin n) : P.dir (R.pos j) (R.pos (j+1)) = R.v j := by
    conv_lhs => arg 3; rw [← R.ahead j]
    exact P.dir_dest _ _
  have prev := P.port_dir (R.link (i-1))
  rw [next,R.back,sub_add_cancel] at prev
  rw [PortGraph.turn,← prev,next]

private theorem getSpokeFace {B : Type} {P : PortGraph B} {m : ℕ} (t : PortTrail P m)
    (E : BackEdges t)
    (bad : ∀ {n} [NeZero n] (D : PortRing P n), 3 ≤ n →
      ¬ anglePower (turnClass D.u D.v 1).card (turnClass D.u D.v 2).card (turnClass D.u D.v 3).card)
    (no111 : ∀ D : PortRing P 3, (∀ i, aperture (D.u i) (D.v i) = 1) → False)
    (noT : ∀ {a b c : B}, P.join a b → P.join b c → P.join c a →
      P.turn a b c = 3 → P.turn b c a = 2 → P.turn c a b = 2 → False) :
    ∃ t a b z d c, SpokeFace P t a b z d c := by
  obtain ⟨l, hl⟩ : ∃ l : ℕ, E.j = E.i+l+1 := ⟨E.j-E.i-1, by have := E.lt; omega⟩
  have small : E.i+l+1 < m := by have := E.inner; omega
  let R := intervalRing t E.i l E.a E.b small E.closeA.symm (E.closeB.symm.trans (congrArg t.point hl))
  let A := aperture (P.port (t.point m) E.a) (t.leave E.i)
  let H := aperture (P.port (t.point (E.i+l)) (t.leave (E.i+l))) (P.port (t.point m) E.b)
  have width : ∀ i, aperture (R.u i) (R.v i) = fanAngles E.i l A H 2 i := by
    have w := intervalAngles t E.i l E.a E.b small E.closeA.symm (E.closeB.symm.trans (congrArg t.point hl))
    have e : aperture E.b E.a = 2 := (min_comm _ _).trans E.tip
    simpa only [e] using w
  have crit (i : Fin (l+3)) : 1 ≤ fanAngles E.i l A H 2 i ∧ fanAngles E.i l A H 2 i ≤ 3 := by
    rw [← width]
    exact (by decide : ∀ x y : Fin 6, x ≠ y → 1 ≤ aperture x y ∧ aperture x y ≤ 3) _ _
      (R.different (by omega) i)
  have aa : 1 ≤ A ∧ A ≤ 3 := by simpa [fanAngles] using crit 0
  have hh : 1 ≤ H ∧ H ≤ 3 := by simpa [fanAngles] using crit ⟨l+1, by omega⟩
  have absent := bad R (by omega)
  rw [ringCount R width,ringCount R width,ringCount R width] at absent
  have ex := fanExceptional aa.1 aa.2 hh.1 hh.2 (doubleBackEven t E l hl bad no111) absent
  have w (i) := (R.turn_eq i).trans (width i)
  rcases ex with ⟨rfl,u⟩ | ⟨rfl,hA,hH⟩
  · rcases u with ⟨e,f⟩ | ⟨e,f⟩
    · exact (noT (R.link 0) (R.link 1) (R.link 2)
        ((w 1).trans f)
        (w 2)
        ((w 0).trans e)).elim
    · exact (noT (R.link 2) (R.link 0) (R.link 1)
        ((w 0).trans e)
        ((w 1).trans f)
        (w 2)).elim
  · refine ⟨R.pos 5,R.pos 0,R.pos 1,R.pos 2,R.pos 3,R.pos 4, ?_,R.link 5,R.link 0,
      R.link 1,R.link 2,R.link 3,R.link 4,?_,?_,?_,?_⟩
    · exact (show ([5,0,1,2,3,4] : List (Fin 6)).Nodup by decide).map R.injective
    · exact (turnFlip P _ _ _).trans (show P.turn (R.pos 4) (R.pos 5) (R.pos 0)=2 from w 5)
    · exact (w 0).trans hA
    · exact (turnFlip P _ _ _).trans ((w 4).trans hH)
    · have e1 : P.turn (R.pos 0) (R.pos 1) (R.pos 2) = stepWidth (E.i+1) := w 1
      have e2 : P.turn (R.pos 1) (R.pos 2) (R.pos 3) = stepWidth (E.i+2) := w 2
      have e3 : P.turn (R.pos 2) (R.pos 3) (R.pos 4) = stepWidth (E.i+3) := w 3
      dsimp only
      rw [e1,e2,e3]
      unfold stepWidth
      split <;> split <;> split <;> omega

private lemma noUnitTriangle {B V : Type} {G : SimpleGraph V} (P : PortGraph B)
    (c : B → (cycleGraph 6).Copy G) (disj : ∀ {x y : B}, x ≠ y → ∀ i j, c x i ≠ c y j)
    (spoke : ∀ x i, G.Adj (c x i) (c (P.dest x i) (P.port x i)))
    (uniq : ∀ f g : (cycleGraph 6).Copy G,
      (∃ i j, f i = g j) → Set.range f = Set.range g)
    (R : PortRing P 3) (unit : ∀ i, aperture (R.u i) (R.v i) = 1) : False := by
  let a (i : Fin 3) := c (R.pos i) (R.u i)
  let b (i : Fin 3) := c (R.pos i) (R.v i)
  have ab (i) : G.Adj (a i) (b i) :=
    (c (R.pos i)).toHom.map_adj ((by decide :
      ∀ x y : Fin 6, aperture x y = 1 → (cycleGraph 6).Adj x y) _ _ (unit i))
  have ba (i) : G.Adj (b i) (a (i+1)) := by
    simpa only [a,b,R.ahead,R.back] using spoke (R.pos i) (R.v i)
  let owner (i : Fin 6) : Fin 3 := ⟨i.val/2, by omega⟩
  let pin (i : Fin 6) := if i.val%2=0 then R.u (owner i) else R.v (owner i)
  let f (i : Fin 6) := c (R.pos (owner i)) (pin i)
  have inj : Function.Injective f := by
    intro i j e
    by_cases h : owner i = owner j
    · have eq : pin i = pin j := by
        dsimp only [f] at e
        rw [h] at e
        exact (c _).injective e
      dsimp only [pin] at eq
      rw [h] at eq
      have ne := R.different (by decide) (owner j)
      have hv : i.val/2=j.val/2 := congrArg Fin.val h
      apply Fin.ext
      split at eq <;> split at eq <;> first | omega | exact (ne eq).elim | exact (ne eq.symm).elim
    · exact (disj (R.injective.ne h) _ _ e).elim
  have consec (i : Fin 6) : G.Adj (f i) (f (i+1)) := by
    fin_cases i <;> first | exact ab 0 | exact ba 0 | exact ab 1 | exact ba 1 | exact ab 2 | exact ba 2
  let d : (cycleGraph 6).Copy G := ⟨⟨f, by
      intro i j h
      have h' := (by decide : ∀ i j : Fin 6, (cycleGraph 6).Adj i j →
        j=i+1 ∨ i=j+1) i j h
      rcases h' with rfl | rfl
      · exact consec _
      · exact (consec _).symm⟩, inj⟩
  have he := uniq d (c (R.pos 0)) ⟨0,R.u 0,rfl⟩
  have mem : a 1 ∈ Set.range (c (R.pos 0)) := he ▸ (show a 1 ∈ Set.range d from ⟨2,rfl⟩)
  obtain ⟨j, eq⟩ := mem
  exact disj (R.injective.ne (by decide : (0 : Fin 3) ≠ 1)) _ _ eq

private lemma distinctBlocks {V : Type} {G : SimpleGraph V}
    (h : ∀ c d : (cycleGraph 6).Copy G, (∃ i j, c i = d j) → Set.range c = Set.range d)
    {c d : (cycleGraph 6).Copy G} (hne : Set.range c ≠ Set.range d) :
    ∀ i j, c i ≠ d j := fun i j he ↦ hne (h c d ⟨i,j,he⟩)

theorem uniqueHexCase : OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro V G _ _ hc hb hd ht hn h3 hpair h4 h5 h6 h8 h16 hcover huniq hcollar hlink
    hdiv hlo hpow hprime hinv
  classical
  let B := {S : Set V // ∃ c : (cycleGraph 6).Copy G, Set.range c = S}
  let c (s : B) : (cycleGraph 6).Copy G := s.property.choose
  have cr (s : B) : Set.range (c s) = s.val := s.property.choose_spec
  let around (v : V) := (hcover v).choose
  let owner (v : V) : B := ⟨Set.range (around v), around v, rfl⟩
  have belongs (v : V) : v ∈ (owner v).val := ⟨0, (hcover v).choose_spec⟩
  have same {s : B} {v : V} (hv : v ∈ s.val) : owner v = s := by
    apply Subtype.ext
    rw [← cr s] at hv ⊢
    obtain ⟨i, hi⟩ := hv
    exact huniq (around v) (c s) ⟨0, i, (hcover v).choose_spec.trans hi.symm⟩
  have inC (v : V) : ∃ i, c (owner v) i = v := by
    change v ∈ Set.range (c (owner v))
    rw [cr]
    exact belongs v
  let idx (v : V) := (inC v).choose
  have ci (v : V) : c (owner v) (idx v) = v := (inC v).choose_spec
  let w (s : B) := (hcollar (c s)).choose
  have hW (s : B) := (hcollar (c s)).choose_spec
  have od (s : B) (i : Fin 6) : owner (w s i) ≠ s := by
    intro h
    have e := ci (w s i)
    rw [h] at e
    exact (hW s).1 _ i e
  have ad (s : B) (i : Fin 6) : G.Adj (c s i) (c (owner (w s i)) (idx (w s i))) := by
    rw [ci]
    exact (hW s).2.1 i
  have neq {s t : B} (h : s ≠ t) : Set.range (c s) ≠ Set.range (c t) := by
    rw [cr, cr]
    exact fun e ↦ h (Subtype.ext e)
  have oi (s : B) (i : Fin 6) : owner (c s i) = s := by
    apply same
    rw [← cr]
    exact ⟨i,rfl⟩
  have wi (s : B) (i : Fin 6) : w (owner (w s i)) (idx (w s i)) = c s i := by
    let t := owner (w s i)
    have hthird (u : B) (j : Fin 6) (v : V) (hv : G.Adj (c u j) v) :
        v = c u (j+1) ∨ v = c u (j+5) ∨ v = w u j := by
      have plus : ∀ k : Fin 6, (cycleGraph 6).Adj k (k+1) ∧ (cycleGraph 6).Adj k (k+5) := by decide
      have diff : ∀ k : Fin 6, k+1 ≠ k+5 := by decide
      exact cubic_three_nbrs hd ((c u).toHom.map_adj (plus j).1)
        ((c u).toHom.map_adj (plus j).2) ((hW u).2.1 j) ((c u).injective.ne (diff j))
        ((hW u).1 _ j) ((hW u).1 _ j) v hv
    have hy := hthird t (idx (w s i)) (c s i) (ad s i).symm
    rcases hy with h | h | h
    · exact False.elim ((od s i) ((oi t (idx (w s i)+1)).symm.trans ((congrArg owner h.symm).trans (oi s i))))
    · exact False.elim ((od s i) ((oi t (idx (w s i)+5)).symm.trans ((congrArg owner h.symm).trans (oi s i))))
    · exact h.symm
  let P : PortGraph B := {
    dest := fun s i ↦ owner (w s i)
    port := fun s i ↦ idx (w s i)
    newBlock := od
    separate := by
      intro s i j he
      change owner (w s i) = owner (w s j) at he
      have e := ad s j
      rw [← he] at e
      exact (hlink _ _ (neq (od s i).symm) _ _ _ _ (ad s i) e).1
    returnBlock := by
      intro s i
      rw [wi, oi]
    returnPort := by
      intro s i
      rw [wi]
      apply (c s).injective
      have hu := ci (c s i)
      rwa [oi] at hu }
  have pairwiseC : ∀ {s t : B}, s ≠ t → ∀ i j, c s i ≠ c t j :=
    fun {_ _} h ↦ distinctBlocks huniq (neq h)
  have lift := @portLift B V G P c pairwiseC ad
  let : Fintype B := Fintype.ofFinite _
  let : Nonempty B := ⟨owner (h6.some 0)⟩
  obtain ⟨m, t, ⟨junction⟩⟩ := takeBackEdges P
  have rot (s : B) := rt_rotate hc hd (fun d ↦ by
    obtain ⟨r,h₁,h₂,_⟩ := hcollar d
    exact ⟨r,h₁,h₂⟩) hcover huniq ht (c s)
  have motion (g : G ≃g G) : ∃ M : PortMotion P,
      (∀ s, M.f s = owner (g (c s 0))) ∧
      (∀ v, M.f (owner v) = owner (g v)) ∧
      (∀ s i, M.f (P.dest s i) = P.dest (M.f s) (idx (g (c s i)))) ∧
      ((∀ v, g (g (g v)) = v) → ∀ s, M.f (M.f (M.f s)) = s) := by
    let act (a : G ≃g G) (s : B) := owner (a (c s 0))
    have own (a : G ≃g G) (s : B) (i : Fin 6) : owner (a (c s i)) = act a s := by
      apply same
      rw [← cr]
      have re : Set.range (a ∘ c s) = Set.range (c (act a s)) :=
        huniq (a.toCopy.comp (c s)) (c (act a s)) ⟨0, idx (a (c s 0)), (ci _).symm⟩
      rw [← re]
      exact ⟨i, rfl⟩
    have on (a : G ≃g G) (v : V) : act a (owner v) = owner (a v) := by
      have hh := (own a (owner v) (idx v)).symm
      rwa [ci] at hh
    have inj : Function.Injective (act g) := by
      intro s t he
      have e := congrArg (act g.symm) he
      change act g.symm (owner (g (c s 0))) = act g.symm (owner (g (c t 0))) at e
      simpa only [on, g.symm_apply_apply, oi] using e
    let d (s : B) (i : Fin 6) := idx (g (c s i))
    have coord (s : B) (i : Fin 6) : c (act g s) (d s i) = g (c s i) := by
      have e := ci (g (c s i))
      rwa [own] at e
    have dest (s : B) (i : Fin 6) : act g (P.dest s i) = P.dest (act g s) (d s i) := by
      change act g (owner (w s i)) = owner (w (act g s) (d s i))
      rw [on]
      apply congrArg owner
      have ha := g.map_rel_iff.mpr ((hW s).2.1 i)
      rw [← coord s i] at ha
      have outside : owner (g (w s i)) ≠ act g s := (on g _ ▸ inj.ne (od s i))
      rcases rt_neighbors hd (c (act g s)) (w (act g s)) (hW _).1 (hW _).2.1 (d s i) ha with h | h | h
      · exact False.elim (outside ((congrArg owner h).trans (oi _ _)))
      · exact False.elim (outside ((congrArg owner h).trans (oi _ _)))
      · exact h
    have widths (s : B) (i j : Fin 6) : aperture (d s i) (d s j) = aperture i j := by
      have di : Function.Injective (d s) := by
        intro u v h
        exact (c s).injective (g.injective ((coord s u).symm.trans
          ((congrArg (c (act g s)) h).trans (coord s v))))
      have da (u : Fin 6) : (cycleGraph 6).Adj (d s u) (d s (u+1)) := by
        have e : G.Adj (g (c s u)) (g (c s (u+1))) := g.map_rel_iff.mpr ((c s).toHom.map_adj (rt_adj u))
        rw [← coord, ← coord] at e
        rcases rt_neighbors hd (c (act g s)) (w (act g s)) (hW _).1 (hW _).2.1 (d s u) e with h | h | h
        · rw [(c _).injective h]
          exact rt_adj _
        · rw [(c _).injective h]
          exact rt_prev _
        · exact False.elim ((hW _).1 _ _ h)
      rcases rt_affine (d s) di da with h | h
      · rw [h i, h j]
        exact (by decide : ∀ a k l : Fin 6, aperture (a+k) (a+l) = aperture k l) _ _ _
      · rw [h i, h j]
        exact (by decide : ∀ a k l : Fin 6, aperture (a-k) (a-l) = aperture k l) _ _ _
    let M : PortMotion P := {
      f := act g
      inj := inj
      join := by
        rintro x y ⟨i,rfl⟩
        exact ⟨d x i, (dest x i).symm⟩
      turn := by
        rintro x y z ⟨i,rfl⟩ ⟨j,rfl⟩
        simp only [PortGraph.turn, dest, P.dir_dest, widths] }
    refine ⟨M, fun _ ↦ rfl, on g, dest, ?_⟩
    intro hg s
    change act g (act g (owner (g (c s 0)))) = s
    calc
      _ = act g (owner (g (g (c s 0)))) := congrArg (act g) (on g (g (c s 0)))
      _ = owner (g (g (g (c s 0)))) := on g _
      _ = s := by rw [hg, oi]
  have coordinates (s : B) (i : Fin 6) : idx (c s i) = i := by
    apply (c s).injective
    have e := ci (c s i)
    rwa [oi] at e
  have portRotate (s : B) : ∃ M : PortMotion P, M.f s = s ∧
      (∀ i : Fin 6, M.f (P.dest s i) = P.dest s (i+2)) ∧ (∀ t, M.f (M.f (M.f t)) = t) := by
    obtain ⟨g, hg, step⟩ := rot s
    obtain ⟨M, mf, _, dest, cub⟩ := motion g
    have hs : M.f s = s := by rw [mf, step, oi]
    exact ⟨M, hs, fun i ↦ by rw [dest, hs, step, coordinates], cub hg⟩
  have portTrans (s t : B) (i j : Fin 6) : ∃ M : PortMotion P,
      M.f s = t ∧ M.f (P.dest s i) = P.dest t j := by
    obtain ⟨g, hg⟩ := ht (c s i) (c t j)
    obtain ⟨M, _, on, dest, _⟩ := motion g
    have hs := on (c s i)
    rw [oi, hg, oi] at hs
    exact ⟨M, hs, by rw [dest, hs, hg, coordinates]⟩

  have no111 := noUnitTriangle P c pairwiseC ad huniq
  have getPower := @powerOfRing B V G P c pairwiseC ad
  by_contra unavailable
  have bad {n} [NeZero n] (D : PortRing P n) (hn : 3 ≤ n) := fun h ↦ unavailable (getPower D hn h)
  have no4 (R : PortRing P 4) (hq : 1 ≤ (turnClass R.u R.v 2).card)
      (he : (turnClass R.u R.v 2).card%2=0) : False := by
    obtain ⟨ch,len⟩ := midpointTurns R.u R.v (R.different (by decide)) hq he
    exact h16 (lift R.pos R.injective R.u R.v ch R.ahead R.back 16 (by decide) (by simpa using len))
  obtain ⟨x,a,b,z,d,e,face⟩ := getSpokeFace t junction (@bad) no111
    (noPortTriangle P portTrans no4)
  have no32 : ¬ cycleGraph 32 ⊑ G := fun h ↦ unavailable ⟨5, by decide,h⟩
  have no8 (R : PortRing P 8) (hq : 1 ≤ (turnClass R.u R.v 2).card)
      (he : (turnClass R.u R.v 2).card%2=0) : False := by
    obtain ⟨ch,len⟩ := midpointTurns R.u R.v (R.different (by decide)) hq he
    exact no32 (lift R.pos R.injective R.u R.v ch R.ahead R.back 32 (by decide) (by simpa using len))
  have noPaths : ¬ ThreePaths P := by
    intro h
    obtain ⟨R, hp, he⟩ := squareOfThreePaths P h
    exact no4 R hp he
  have noOuter : ¬ ShortOuter P := by
    rintro ⟨v,l,m,j,r,hin,edges,hl,hr,hs,hj,angles⟩
    obtain ⟨R,he,coeff⟩ := orderedRing P v hin edges
    obtain ⟨pos,sum⟩ := firstOuterSpec l m j r hl hr hs hj
    obtain ⟨ch,hw⟩ := fixedTurnDirections R.u R.v _ _ (fun k ↦ (coeff k).trans (angles k)) pos 32 sum
    exact no32 (lift R.pos R.injective R.u R.v ch R.ahead R.back 32 (by decide) hw)
  have noUniform : ¬ UniformTri P := uniformTriangleExcluded P portRotate no111 no4
  obtain ⟨M,mt,ma,mp⟩ := pointRotation P portRotate face.ta (joinFlip face.ct) face.tip
  obtain ⟨mz,mb,_,hub⟩ := completeFan face M mt ma (mp a) noPaths noUniform noOuter
  obtain ⟨b',y,d',face'⟩ := transferFace P portTrans face (joinFlip (hub.edge3 0))
    (joinFlip (hub.edge3 1)) (hub.endAngle 0)
  obtain ⟨my,mb',_,hub'⟩ := completeFan face' M mz rfl (mp b) noPaths noUniform noOuter
  exact twoHubsElim c pairwiseC ad no32 noPaths no4 no8 hub hub' M mt my
    (orbitTriple_next M.f a (mp a)) (orbitTriple_next M.f b' (mp b'))

end DisjointProof


namespace DisjointHelpers
open SimpleGraph Finset Function
open scoped Classical

private lemma fin6_cycle_step : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1) := by decide

private lemma fin6_rot_adj : ∀ k i j : Fin 6, (cycleGraph 6).Adj i j → (cycleGraph 6).Adj (i + k) (j + k) := by decide

private lemma fin6_adj_iff : ∀ i j : Fin 6, (cycleGraph 6).Adj i j ↔ j = i + 1 ∨ j = i + 5 := by decide

private lemma fin6_sub_add : ∀ a b : Fin 6, a - b + b = a := by decide

private lemma fin6_add5_add1 : ∀ i : Fin 6, i + 5 + 1 = i := by decide

private lemma fin6_zero_add : ∀ i : Fin 6, (0 : Fin 6) + i = i := by decide

private lemma fin6_ne_add1_add5 : ∀ i : Fin 6, i + 1 ≠ i + 5 := by decide

private lemma card_opt_fin6 : Fintype.card (Option (Fin 6)) = 7 := by decide


private lemma copy4_of_four {V : Type} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G :=
  OMA.R_Erdos64_erdos_64_R4.square_of_four ab bc cd da ac bd


private lemma copy5_of_five {V : Type} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0)
    (hnd : ([v0, v1, v2, v3, v4] : List V).Nodup) :
    cycleGraph 5 ⊑ G := by
  have h := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4]
    (by simp) hnd (by simp [e01, e12, e23, e34]) (by simpa using e40)
  simpa using h


private lemma copy8_of_eight {V : Type} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 v6 v7 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e70 : G.Adj v7 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup) :
    cycleGraph 8 ⊑ G := by
  have h := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4, v5, v6, v7]
    (by simp) hnd (by simp [e01, e12, e23, e34, e45, e56, e67]) (by simpa using e70)
  simpa using h


private lemma copy6_of_six {V : Type} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e50 : G.Adj v5 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5] : List V).Nodup) :
    ∃ c : (cycleGraph 6).Copy G,
      c 0 = v0 ∧ c 1 = v1 ∧ c 2 = v2 ∧ c 3 = v3 ∧ c 4 = v4 ∧ c 5 = v5 := by
  let f : Fin 6 → V := ![v0, v1, v2, v3, v4, v5]
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;>
      first | rfl | exact absurd hab hnd.1.1 | exact absurd hab.symm hnd.1.1
            | exact absurd hab hnd.1.2.1 | exact absurd hab.symm hnd.1.2.1
            | exact absurd hab hnd.1.2.2.1 | exact absurd hab.symm hnd.1.2.2.1
            | exact absurd hab hnd.1.2.2.2.1 | exact absurd hab.symm hnd.1.2.2.2.1
            | exact absurd hab hnd.1.2.2.2.2 | exact absurd hab.symm hnd.1.2.2.2.2
            | exact absurd hab hnd.2.1.1 | exact absurd hab.symm hnd.2.1.1
            | exact absurd hab hnd.2.1.2.1 | exact absurd hab.symm hnd.2.1.2.1
            | exact absurd hab hnd.2.1.2.2.1 | exact absurd hab.symm hnd.2.1.2.2.1
            | exact absurd hab hnd.2.1.2.2.2 | exact absurd hab.symm hnd.2.1.2.2.2
            | exact absurd hab hnd.2.2.1.1 | exact absurd hab.symm hnd.2.2.1.1
            | exact absurd hab hnd.2.2.1.2.1 | exact absurd hab.symm hnd.2.2.1.2.1
            | exact absurd hab hnd.2.2.1.2.2 | exact absurd hab.symm hnd.2.2.1.2.2
            | exact absurd hab hnd.2.2.2.1.1 | exact absurd hab.symm hnd.2.2.2.1.1
            | exact absurd hab hnd.2.2.2.1.2 | exact absurd hab.symm hnd.2.2.2.1.2
            | exact absurd hab hnd.2.2.2.2.1 | exact absurd hab.symm hnd.2.2.2.2.1
  have hf_adj : ∀ {i j : Fin 6}, (cycleGraph 6).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [fin6_adj_iff] at hij <;>
      first
        | exact absurd hij (by decide)
        | (dsimp only [f]
           first | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact e50
                 | exact e01.symm | exact e12.symm | exact e23.symm
                 | exact e34.symm | exact e45.symm | exact e50.symm)
  exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩


private lemma copy6_adj {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (i : Fin 6) :
    G.Adj (c i) (c (i + 1)) :=
  c.toHom.map_rel' (fin6_cycle_step i)


private lemma copy6_adj_prev {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (i : Fin 6) :
    G.Adj (c i) (c (i + 5)) := by
  have h := (copy6_adj c (i + 5)).symm
  rwa [fin6_add5_add1 i] at h


private lemma copy6_rotate {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (k : Fin 6) :
    ∃ c' : (cycleGraph 6).Copy G, (∀ i : Fin 6, c' i = c (i + k)) ∧ Set.range c' = Set.range c := by
  let c' : (cycleGraph 6).Copy G :=
    ⟨⟨fun i => c (i + k), fun {_ _} h => c.toHom.map_rel' (fin6_rot_adj k _ _ h)⟩,
      fun i j h => add_right_cancel (c.injective h)⟩
  refine ⟨c', fun _ => rfl, ?_⟩
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i + k, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i - k, ?_⟩
    change c (i - k + k) = c i
    rw [fin6_sub_add]


private lemma cubic_three_nbrs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ x : V, G.Adj v x → x = a ∨ x = b ∨ x = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [G.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have heq : ({a, b, c} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdeg v, hcard])
  intro x hx
  have hxm : x ∈ ({a, b, c} : Finset V) := by rw [heq, G.mem_neighborFinset]; exact hx
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hxm


private lemma collar_nbr_cases {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i)) (i : Fin 6) :
    ∀ x : V, G.Adj (c i) x → x = c (i + 1) ∨ x = c (i + 5) ∨ x = w i := by
  exact cubic_three_nbrs hdeg (copy6_adj c i) (copy6_adj_prev c i) (hspoke i)
    (fun h => fin6_ne_add1_add5 i (c.injective h)) (hdisj (i + 1) i) (hdisj (i + 5) i)


private lemma parallel_spokes_23_only {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc5 : ¬ cycleGraph 5 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    (a1 a2 : (cycleGraph 6).Copy G) (hne : Set.range a1 ≠ Set.range a2)
    (e0 : G.Adj (a1 0) (a2 0))
    (di dj : Fin 6) (ed : G.Adj (a1 di) (a2 dj)) :
    (di = 0 ∧ dj = 0) ∨
    ((di = 2 ∨ di = 4) ∧ dj = 3) ∨
    (di = 3 ∧ (dj = 2 ∨ dj = 4)) := by
  have hdisj : ∀ x y : Fin 6, a1 x ≠ a2 y := fun x y h => hne (huniq a1 a2 ⟨x, y, h⟩)
  have hai1 : ∀ x y : Fin 6, x ≠ y → a1 x ≠ a1 y := fun x y h heq => h (a1.injective heq)
  have hai2 : ∀ x y : Fin 6, x ≠ y → a2 x ≠ a2 y := fun x y h heq => h (a2.injective heq)
  have no_mixed_c6 : ∀ (v0 v1 v2 v3 v4 v5 : V),
      G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 → G.Adj v4 v5 → G.Adj v5 v0 →
      ([v0, v1, v2, v3, v4, v5] : List V).Nodup →
      v0 = a1 0 → v1 = a2 0 → False := by
    intro v0 v1 v2 v3 v4 v5 e01 e12 e23 e34 e45 e50 hnd hv0 hv1
    obtain ⟨cm, hm0, hm1, _, _, _, _⟩ := copy6_of_six v0 v1 v2 v3 v4 v5 e01 e12 e23 e34 e45 e50 hnd
    have h1 := huniq a1 cm ⟨0, 0, hv0.symm.trans hm0.symm⟩
    have h2 := huniq cm a2 ⟨1, 0, hm1.trans hv1⟩
    exact hne (h1.trans h2)
  -- Unique external neighbor of a1 0 is a2 0, and of a2 0 is a1 0
  have ha1_0_ext : ∀ j : Fin 6, G.Adj (a1 0) (a2 j) → j = 0 := by
    intro j hj
    have hall := cubic_three_nbrs hdeg (copy6_adj a1 0) (copy6_adj_prev a1 0) e0
      (hai1 1 5 (by decide)) (hdisj 1 0) (hdisj 5 0)
    rcases hall (a2 j) hj with h | h | h
    · exact (hdisj _ j h.symm).elim
    · exact (hdisj _ j h.symm).elim
    · exact a2.injective h
  have ha2_0_ext : ∀ i : Fin 6, G.Adj (a1 i) (a2 0) → i = 0 := by
    intro i hi
    have hall := cubic_three_nbrs hdeg (copy6_adj a2 0) (copy6_adj_prev a2 0) e0.symm
      (hai2 1 5 (by decide)) (hdisj 0 1).symm (hdisj 0 5).symm
    rcases hall (a1 i) hi.symm with h | h | h
    · exact (hdisj i _ h).elim
    · exact (hdisj i _ h).elim
    · exact a1.injective h
  fin_cases di <;> fin_cases dj
  · exact Or.inl ⟨rfl, rfl⟩
  · exact absurd (ha1_0_ext 1 ed) (by decide)
  · exact absurd (ha1_0_ext 2 ed) (by decide)
  · exact absurd (ha1_0_ext 3 ed) (by decide)
  · exact absurd (ha1_0_ext 4 ed) (by decide)
  · exact absurd (ha1_0_ext 5 ed) (by decide)
  · exact absurd (ha2_0_ext 1 ed) (by decide)
  · exact (hc4 (copy4_of_four e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 0).symm
      (hdisj 0 1) (hdisj 1 0).symm)).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 1) (a2 2) (a1 1)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 1 (by decide), hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 1 2 (by decide)]))).elim
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a2 3) (a1 1)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) (copy6_adj a2 2) ed.symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 1 (by decide), hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 0 3 (by decide),
            hai2 1 2 (by decide), hai2 1 3 (by decide), hai2 2 3 (by decide)]) rfl rfl).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 5) (a2 4) (a1 1)
      e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 1 (by decide), hai2 0 5 (by decide), hai2 0 4 (by decide), hai2 5 4 (by decide)]))).elim
  · exact (hc4 (copy4_of_four e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 0).symm
      (hdisj 0 5) (hdisj 1 0).symm)).elim
  · exact absurd (ha2_0_ext 2 ed) (by decide)
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 1) (a1 2) (a1 1)
      e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 2 (by decide), hai1 0 1 (by decide), hai1 2 1 (by decide), hai2 0 1 (by decide)]))).elim
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a1 2) (a1 1)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 2 (by decide), hai1 0 1 (by decide), hai1 2 1 (by decide),
            hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 1 2 (by decide)]) rfl rfl).elim
  · exact Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 5) (a2 4) (a1 2) (a1 1)
      e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 2 (by decide), hai1 0 1 (by decide), hai1 2 1 (by decide),
            hai2 0 5 (by decide), hai2 0 4 (by decide), hai2 5 4 (by decide)]) rfl rfl).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 5) (a1 2) (a1 1)
      e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 2 (by decide), hai1 0 1 (by decide), hai1 2 1 (by decide), hai2 0 5 (by decide)]))).elim
  · exact absurd (ha2_0_ext 3 ed) (by decide)
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a1 3) (a1 2) (a1 1)
      e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 2).symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 3 (by decide), hai1 0 2 (by decide), hai1 0 1 (by decide),
            hai1 3 2 (by decide), hai1 3 1 (by decide), hai1 2 1 (by decide), hai2 0 1 (by decide)]) rfl rfl).elim
  · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
  · exact (hc8 (copy8_of_eight (a1 0) (a2 0) (a2 1) (a2 2) (a2 3) (a1 3) (a1 2) (a1 1)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) (copy6_adj a2 2) ed.symm
      (copy6_adj a1 2).symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 3 (by decide), hai1 0 2 (by decide), hai1 0 1 (by decide),
            hai1 3 2 (by decide), hai1 3 1 (by decide), hai1 2 1 (by decide),
            hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 0 3 (by decide),
            hai2 1 2 (by decide), hai2 1 3 (by decide), hai2 2 3 (by decide)]))).elim
  · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 5) (a1 3) (a1 2) (a1 1)
      e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 2).symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 3 (by decide), hai1 0 2 (by decide), hai1 0 1 (by decide),
            hai1 3 2 (by decide), hai1 3 1 (by decide), hai1 2 1 (by decide), hai2 0 5 (by decide)]) rfl rfl).elim
  · exact absurd (ha2_0_ext 4 ed) (by decide)
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 1) (a1 4) (a1 5)
      e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 4) (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 4 (by decide), hai1 0 5 (by decide), hai1 4 5 (by decide), hai2 0 1 (by decide)]))).elim
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a1 4) (a1 5)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm (copy6_adj a1 4) (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 4 (by decide), hai1 0 5 (by decide), hai1 4 5 (by decide),
            hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 1 2 (by decide)]) rfl rfl).elim
  · exact Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩)
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 5) (a2 4) (a1 4) (a1 5)
      e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm (copy6_adj a1 4) (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 4 (by decide), hai1 0 5 (by decide), hai1 4 5 (by decide),
            hai2 0 5 (by decide), hai2 0 4 (by decide), hai2 5 4 (by decide)]) rfl rfl).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 5) (a1 4) (a1 5)
      e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 4) (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 4 (by decide), hai1 0 5 (by decide), hai1 4 5 (by decide), hai2 0 5 (by decide)]))).elim
  · exact absurd (ha2_0_ext 5 ed) (by decide)
  · exact (hc4 (copy4_of_four e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 5)
      (hdisj 0 1) (hdisj 5 0).symm)).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 1) (a2 2) (a1 5)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 5 (by decide), hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 1 2 (by decide)]))).elim
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a2 3) (a1 5)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) (copy6_adj a2 2) ed.symm (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 5 (by decide), hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 0 3 (by decide),
            hai2 1 2 (by decide), hai2 1 3 (by decide), hai2 2 3 (by decide)]) rfl rfl).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 5) (a2 4) (a1 5)
      e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 5 (by decide), hai2 0 5 (by decide), hai2 0 4 (by decide), hai2 5 4 (by decide)]))).elim
  · exact (hc4 (copy4_of_four e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 5)
      (hdisj 0 5) (hdisj 5 0).symm)).elim


private lemma disjoint_hex_at_most_two_spokes {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc5 : ¬ cycleGraph 5 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    (a1 a2 : (cycleGraph 6).Copy G) (hne : Set.range a1 ≠ Set.range a2)
    (e0 : G.Adj (a1 0) (a2 0))
    (i1 j1 i2 j2 : Fin 6) (e1 : G.Adj (a1 i1) (a2 j1)) (e2 : G.Adj (a1 i2) (a2 j2))
    (hi1 : i1 ≠ 0) (hi2 : i2 ≠ 0) : i1 = i2 := by
  by_contra h12
  have h1 := parallel_spokes_23_only hdeg hc4 hc5 hc8 huniq a1 a2 hne e0 i1 j1 e1
  have h2 := parallel_spokes_23_only hdeg hc4 hc5 hc8 huniq a1 a2 hne e0 i2 j2 e2
  obtain ⟨b1, hb1, hrb1⟩ := copy6_rotate a1 i1
  obtain ⟨b2, hb2, hrb2⟩ := copy6_rotate a2 j1
  have hne' : Set.range b1 ≠ Set.range b2 := by rwa [hrb1, hrb2]
  have eb0 : G.Adj (b1 0) (b2 0) := by rw [hb1 0, hb2 0, fin6_zero_add, fin6_zero_add]; exact e1
  have ebd : G.Adj (b1 (i2 - i1)) (b2 (j2 - j1)) := by
    rw [hb1 (i2 - i1), hb2 (j2 - j1), fin6_sub_add, fin6_sub_add]; exact e2
  have hd := parallel_spokes_23_only hdeg hc4 hc5 hc8 huniq b1 b2 hne' eb0 (i2 - i1) (j2 - j1) ebd
  rcases h1 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact hi1 rfl
  · rcases h2 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hi2 rfl
    · exact h12 rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
  · rcases h2 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hi2 rfl
    · exact absurd hd (by decide)
    · exact h12 rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
  · rcases h2 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hi2 rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact h12 rfl
    · exact h12 rfl
  · rcases h2 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hi2 rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact h12 rfl
    · exact h12 rfl


private lemma same_hex_dist2_index {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧ (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (c d : (cycleGraph 6).Copy G) (hr : Set.range d = Set.range c) (h0 : d 0 = c 0) :
    (d 2 = c 2 ∨ d 2 = c 4) ∧ (d 4 = c 2 ∨ d 4 = c 4) := by
  obtain ⟨w, hdisj, hspoke, _, _⟩ := hcollar c
  have hd_in : ∀ k : Fin 6, ∃ j : Fin 6, d k = c j := fun k => by
    have : d k ∈ Set.range c := by rw [← hr]; exact ⟨k, rfl⟩
    obtain ⟨j, hj⟩ := this; exact ⟨j, hj.symm⟩
  have hstep : ∀ k j : Fin 6, d k = c j → d (k + 1) = c (j + 1) ∨ d (k + 1) = c (j + 5) := by
    intro k j hkj
    have hnb := collar_nbr_cases hdeg c w hdisj hspoke j (d (k + 1)) (hkj ▸ copy6_adj d k)
    rcases hnb with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨m, hm⟩ := hd_in (k + 1)
      exact (hdisj m j (hm.symm.trans h)).elim
  have hd1 : d 1 = c 1 ∨ d 1 = c 5 := by
    simpa using hstep 0 0 h0
  have hstep_prev : ∀ k j : Fin 6, d k = c j → d (k + 5) = c (j + 1) ∨ d (k + 5) = c (j + 5) := by
    intro k j hkj
    have hnb := collar_nbr_cases hdeg c w hdisj hspoke j (d (k + 5)) (hkj ▸ copy6_adj_prev d k)
    rcases hnb with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨m, hm⟩ := hd_in (k + 5)
      exact (hdisj m j (hm.symm.trans h)).elim
  have hd5 : d 5 = c 1 ∨ d 5 = c 5 := by
    simpa using hstep_prev 0 0 h0
  constructor
  · rcases hd1 with h1 | h1
    · rcases hstep 1 1 h1 with h2 | h2
      · exact Or.inl (by simpa using h2)
      · have : d 2 = d 0 := by simpa [h0] using h2
        exact absurd (d.injective this) (by decide)
    · rcases hstep 1 5 h1 with h2 | h2
      · have : d 2 = d 0 := by simpa [h0] using h2
        exact absurd (d.injective this) (by decide)
      · exact Or.inr (by simpa using h2)
  · rcases hd5 with h5 | h5
    · rcases hstep_prev 5 1 h5 with h4 | h4
      · exact Or.inl (by simpa using h4)
      · have : d 4 = d 0 := by simpa [h0] using h4
        exact absurd (d.injective this) (by decide)
    · rcases hstep_prev 5 5 h5 with h4 | h4
      · have : d 4 = d 0 := by simpa [h0] using h4
        exact absurd (d.injective this) (by decide)
      · exact Or.inr (by simpa using h4)


private lemma disjoint_hex_no_parallel_spokes {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc5 : ¬ cycleGraph 5 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧ (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (c1 c2 : (cycleGraph 6).Copy G) (hne : Set.range c1 ≠ Set.range c2)
    (i1 i2 j1 j2 : Fin 6) (e1 : G.Adj (c1 i1) (c2 j1)) (e2 : G.Adj (c1 i2) (c2 j2)) :
    i1 = i2 ∧ j1 = j2 := by
  obtain ⟨a1, ha1, hra1⟩ := copy6_rotate c1 i1
  obtain ⟨a2, ha2, hra2⟩ := copy6_rotate c2 j1
  have hne' : Set.range a1 ≠ Set.range a2 := by rwa [hra1, hra2]
  have e0 : G.Adj (a1 0) (a2 0) := by
    rw [ha1 0, ha2 0, fin6_zero_add, fin6_zero_add]; exact e1
  have ed0 : G.Adj (a1 (i2 - i1)) (a2 (j2 - j1)) := by
    rw [ha1 (i2 - i1), ha2 (j2 - j1), fin6_sub_add, fin6_sub_add]; exact e2
  have kill_23 : ∀ (b1 b2 : (cycleGraph 6).Copy G), Set.range b1 ≠ Set.range b2 →
      G.Adj (b1 0) (b2 0) → (G.Adj (b1 2) (b2 3) ∨ G.Adj (b1 4) (b2 3)) → False := by
    intro b1 b2 hneb eb0 h23
    obtain ⟨g, hg⟩ := hvt (b1 0) (b2 0)
    let d1 : (cycleGraph 6).Copy G := g.toCopy.comp b1
    let d2 : (cycleGraph 6).Copy G := g.toCopy.comp b2
    have hd10 : d1 0 = b2 0 := hg
    have hrd1 : Set.range d1 = Set.range b2 := huniq d1 b2 ⟨0, 0, hd10⟩
    have hd2_disj : ∀ k : Fin 6, d2 0 ≠ b2 k := by
      intro k hk
      have hne_d : Set.range d1 ≠ Set.range d2 := by
        intro hr
        apply hneb
        ext x
        have hx : g x ∈ Set.range d1 ↔ g x ∈ Set.range d2 := by rw [hr]
        simp only [d1, d2, Set.mem_range] at hx ⊢
        constructor
        · rintro ⟨i, hi⟩
          obtain ⟨j, hj⟩ := hx.mp ⟨i, by simpa using congrArg g hi⟩
          exact ⟨j, g.injective (by simpa using hj)⟩
        · rintro ⟨j, hj⟩
          obtain ⟨i, hi⟩ := hx.mpr ⟨j, by simpa using congrArg g hj⟩
          exact ⟨i, g.injective (by simpa using hi)⟩
      exact hne_d (huniq d1 d2 ⟨0, 0, by
        have := huniq b2 d2 ⟨k, 0, hk.symm⟩
        rw [← hrd1] at this
        exact (hne_d this).elim⟩)
    -- Simpler: d2 0 is adjacent to d1 0 = b2 0 and outside Set.range b2, so d2 0 = b1 0!
    have ed12_0 : G.Adj (b2 0) (d2 0) := by
      rw [← hd10]; exact g.map_rel_iff.mpr eb0
    have hallb2 := cubic_three_nbrs hdeg (copy6_adj b2 0) (copy6_adj_prev b2 0) eb0.symm
      (fun h => absurd (b2.injective h) (by decide))
      (fun h => hneb (huniq b1 b2 ⟨0, 1, h.symm⟩))
      (fun h => hneb (huniq b1 b2 ⟨0, 5, h.symm⟩))
    have hd20 : d2 0 = b1 0 := by
      rcases hallb2 (d2 0) ed12_0 with h | h | h
      · exact (hd2_disj 1 h).elim
      · exact (hd2_disj 5 h).elim
      · exact h
    have hrd2 : Set.range d2 = Set.range b1 := huniq d2 b1 ⟨0, 0, hd20⟩
    have hdist2 := same_hex_dist2_index hdeg hcollar b2 d1 hrd1 hd10
    have hd23_in : ∃ l : Fin 6, d2 3 = b1 l := by
      have : d2 3 ∈ Set.range b1 := by rw [← hrd2]; exact ⟨3, rfl⟩
      obtain ⟨l, hl⟩ := this; exact ⟨l, hl.symm⟩
    obtain ⟨l, hl⟩ := hd23_in
    -- Obtain a spoke from b2 k (k ∈ {2, 4}) to b1 l
    have hsp_k : ∃ k : Fin 6, (k = 2 ∨ k = 4) ∧ G.Adj (b2 k) (b1 l) := by
      rcases h23 with e23 | e43
      · have eg : G.Adj (d1 2) (d2 3) := g.map_rel_iff.mpr e23
        rw [hl] at eg
        rcases hdist2.1 with h | h
        · exact ⟨2, Or.inl rfl, h ▸ eg⟩
        · exact ⟨4, Or.inr rfl, h ▸ eg⟩
      · have eg : G.Adj (d1 4) (d2 3) := g.map_rel_iff.mpr e43
        rw [hl] at eg
        rcases hdist2.2 with h | h
        · exact ⟨2, Or.inl rfl, h ▸ eg⟩
        · exact ⟨4, Or.inr rfl, h ▸ eg⟩
    obtain ⟨k, hk24, ek⟩ := hsp_k
    have h3_spoke : ∃ m : Fin 6, G.Adj (b2 3) (b1 m) := by
      rcases h23 with e23 | e43
      · exact ⟨2, e23.symm⟩
      · exact ⟨4, e43.symm⟩
    obtain ⟨m, em⟩ := h3_spoke
    have hkeq3 : k = 3 :=
      disjoint_hex_at_most_two_spokes hdeg hc4 hc5 hc8 huniq b2 b1 hneb.symm eb0.symm
        k l 3 m ek em (by rcases hk24 with rfl | rfl <;> decide) (by decide)
    rcases hk24 with rfl | rfl <;> exact absurd hkeq3 (by decide)
  rcases parallel_spokes_23_only hdeg hc4 hc5 hc8 huniq a1 a2 hne' e0 (i2 - i1) (j2 - j1) ed0 with
    ⟨hi, hj⟩ | ⟨h24, hj3⟩ | ⟨hi3, h24⟩
  · exact ⟨(sub_eq_zero.mp hi).symm, (sub_eq_zero.mp hj).symm⟩
  · exfalso
    apply kill_23 a1 a2 hne' e0
    rw [hj3] at ed0
    rcases h24 with h2 | h4
    · rw [h2] at ed0; exact Or.inl ed0
    · rw [h4] at ed0; exact Or.inr ed0
  · exfalso
    apply kill_23 a2 a1 hne'.symm e0.symm
    rw [hi3] at ed0
    rcases h24 with h2 | h4
    · rw [h2] at ed0; exact Or.inl ed0.symm
    · rw [h4] at ed0; exact Or.inr ed0.symm


private lemma card_ge_42_of_unique_hex {V : Type} [Fintype V] {G : SimpleGraph V}
    (hc6 : cycleGraph 6 ⊑ G)
    (hcov6 : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧ (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (hnopar : ∀ c1 c2 : (cycleGraph 6).Copy G, Set.range c1 ≠ Set.range c2 →
      ∀ i1 i2 j1 j2 : Fin 6, G.Adj (c1 i1) (c2 j1) → G.Adj (c1 i2) (c2 j2) →
        i1 = i2 ∧ j1 = j2) :
    42 ≤ Fintype.card V := by
  obtain ⟨c0⟩ := id hc6
  obtain ⟨w, hdisj, hspoke, _, _⟩ := hcollar c0
  let hex : Option (Fin 6) → (cycleGraph 6).Copy G
    | none => c0
    | some i => (hcov6 (w i)).choose
  let sets : Option (Fin 6) → Finset V := fun t => Finset.univ.image (hex t)
  have hcard6 : ∀ t : Option (Fin 6), (sets t).card = 6 := fun t => by
    dsimp only [sets]
    have hinj : Function.Injective (fun i : Fin 6 => (hex t) i) :=
      fun a b h => (hex t).injective h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hrange_ne : ∀ t1 t2 : Option (Fin 6), t1 ≠ t2 → Set.range (hex t1) ≠ Set.range (hex t2) := by
    intro t1 t2 hne hreq
    cases t1 with
    | none =>
      cases t2 with
      | none => exact hne rfl
      | some j =>
        have hwj : w j ∈ Set.range c0 := by
          rw [show c0 = hex none from rfl, hreq]
          exact ⟨0, (hcov6 (w j)).choose_spec⟩
        obtain ⟨k, hk⟩ := hwj
        exact hdisj k j hk
    | some i =>
      cases t2 with
      | none =>
        have hwi : w i ∈ Set.range c0 := by
          rw [show c0 = hex none from rfl, ← hreq]
          exact ⟨0, (hcov6 (w i)).choose_spec⟩
        obtain ⟨k, hk⟩ := hwi
        exact hdisj k i hk
      | some j =>
        have hij : i ≠ j := fun h => hne (congrArg some h)
        have hne_c0 : Set.range c0 ≠ Set.range (hex (some i)) := by
          intro hr
          have hwi : w i ∈ Set.range c0 := by rw [hr]; exact ⟨0, (hcov6 (w i)).choose_spec⟩
          obtain ⟨k, hk⟩ := hwi
          exact hdisj k i hk
        have hwj_mem : w j ∈ Set.range (hex (some i)) := by
          rw [hreq]; exact ⟨0, (hcov6 (w j)).choose_spec⟩
        obtain ⟨k, hk⟩ := hwj_mem
        have e_i : G.Adj (c0 i) (hex (some i) 0) := by
          change G.Adj (c0 i) ((hcov6 (w i)).choose 0)
          rw [(hcov6 (w i)).choose_spec]
          exact hspoke i
        have e_j : G.Adj (c0 j) (hex (some i) k) := by
          rw [hk]; exact hspoke j
        exact hij (hnopar c0 (hex (some i)) hne_c0 i j 0 k e_i e_j).1
  have hpw : ((Finset.univ : Finset (Option (Fin 6))) : Set (Option (Fin 6))).PairwiseDisjoint sets := by
    intro t1 _ t2 _ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx2
    exact hrange_ne t1 t2 hne (huniq (hex t1) (hex t2) ⟨a, b, hb.symm⟩)
  have hle : (Finset.univ.biUnion sets).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [Finset.card_biUnion hpw] at hle
  have hsum : ∑ t : Option (Fin 6), (sets t).card = 42 := by
    calc ∑ t : Option (Fin 6), (sets t).card = ∑ _t : Option (Fin 6), 6 :=
          Finset.sum_congr rfl fun t _ => hcard6 t
      _ = 7 * 6 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, card_opt_fin6]
      _ = 42 := by norm_num
  omega

end DisjointHelpers


/- The finite relabellings, copy6 helpers, cubic_three_nbrs and collar_nbr_cases
come from the merged Erdos64.erdos_64.R4.H2.R1.H2.R1.H2.R1 reduction, Apache-2.0. -/


namespace HexagonIncidence
open scoped Classical

private def baseGraph {T W : Type} (faces : T → Finset W) : SimpleGraph T where
  Adj s t := s ≠ t ∧ ∃ e, e ∈ faces s ∧ e ∈ faces t
  symm := ⟨fun _ _ ⟨ne,e,ha,hb⟩ ↦ ⟨ne.symm,e,hb,ha⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma base_degree {T W : Type} [Fintype T] (faces : T → Finset W)
    (three : ∀ t, (faces t).card = 3)
    (partner : ∀ t, ∀ e ∈ faces t, ∃! s, s ≠ t ∧ e ∈ faces s)
    (one : ∀ t s, t ≠ s → ∀ e ∈ faces t, e ∈ faces s → ∀ f ∈ faces t, f ∈ faces s → e=f)
    [DecidableRel (baseGraph faces).Adj] (t : T) : (baseGraph faces).degree t = 3 := by
  classical
  let E := ↥(faces t)
  let dst := fun e : E ↦ (partner t e.val e.property).choose
  have adj (e : E) : (baseGraph faces).Adj t (dst e) := by
    have spec := (partner t e.val e.property).choose_spec.1
    exact ⟨spec.1.symm,e.val,e.property,spec.2⟩
  let f : E → ↥((baseGraph faces).neighborFinset t) :=
    fun e ↦ ⟨dst e, ((baseGraph faces).mem_neighborFinset t _).mpr (adj e)⟩
  have inj : Function.Injective f := by
    intro a b eq
    have eq' : dst a = dst b := congrArg Subtype.val eq
    have ha := (partner t a.val a.property).choose_spec.1
    have hb := (partner t b.val b.property).choose_spec.1
    have hba : b.val ∈ faces (dst a) := eq' ▸ hb.2
    exact Subtype.ext (one t (dst a) ha.1.symm a.val a.property ha.2 b.val b.property hba)
  have sur : Function.Surjective f := by
    rintro ⟨s,hs⟩
    rcases ((baseGraph faces).mem_neighborFinset t s).mp hs with ⟨ne,e,ht,hs⟩
    exact ⟨⟨e,ht⟩,Subtype.ext ((partner t e ht).choose_spec.2 s ⟨ne.symm,hs⟩).symm⟩
  have h := Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  simpa only [E,Fintype.card_coe,three,SimpleGraph.card_neighborFinset_eq_degree] using h.symm

private lemma base_connected {T W V : Type} (faces : T → Finset W)
    (G : SimpleGraph V) (connected : G.Connected) (p : V → W)
    (cover : ∀ v, ∃ t, p v ∈ faces t) (hit : ∀ t, ∃ v, p v ∈ faces t)
    (light : ∀ ⦃v w⦄, G.Adj v w → ∃ t, p v ∈ faces t ∧ p w ∈ faces t) :
    (baseGraph faces).Connected := by
  classical
  let T₀ := fun v ↦ (cover v).choose
  have join {a b : T} {w : W} (ha : w ∈ faces a) (hb : w ∈ faces b) :
      (baseGraph faces).Reachable a b := by
    by_cases h : a=b
    · subst b; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (G := baseGraph faces) ⟨h,w,ha,hb⟩
  have ed {v w : V} (e : G.Adj v w) : (baseGraph faces).Reachable (T₀ v) (T₀ w) := by
    obtain ⟨t,a,b⟩ := light e
    exact (join (cover v).choose_spec a).trans (join b (cover w).choose_spec)
  have walk {v w : V} (P : G.Walk v w) : (baseGraph faces).Reachable (T₀ v) (T₀ w) := by
    induction P with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons e _ ih => exact (ed e).trans ih
  let _ : Nonempty T := ⟨T₀ connected.nonempty.some⟩
  constructor
  intro a b
  obtain ⟨v,hv⟩ := hit a
  obtain ⟨w,hw⟩ := hit b
  obtain ⟨p⟩ := connected v w
  exact (join hv (cover v).choose_spec).trans ((walk p).trans (join (cover w).choose_spec hw))

private lemma base_size {T V : Type} [Fintype T] [Fintype V] (support : T → Finset V)
    (six : ∀ t, (support t).card = 6)
    (twice : ∀ v, (Finset.univ.filter (fun t ↦ v ∈ support t)).card = 2)
    (big : 18 ≤ Fintype.card V) : 4 < Fintype.card T := by
  classical
  have a : ∑ t, (support t).card = 6 * Fintype.card T := by simp [six,mul_comm]
  have b : ∑ t, (support t).card = 2 * Fintype.card V := by
    calc
      _ = ∑ t, ∑ v : V, (if v ∈ support t then 1 else 0 : ℕ) := by simp
      _ = ∑ v : V, ∑ t, (if v ∈ support t then 1 else 0 : ℕ) := Finset.sum_comm
      _ = 2 * Fintype.card V := by simp [Finset.sum_boole,twice,mul_comm]
  omega

end HexagonIncidence

namespace HexagonAssembly
open SimpleGraph Finset
open scoped Classical

private lemma fin6_cycle_step : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1) := by decide
private lemma fin6_rot_adj : ∀ k i j : Fin 6, (cycleGraph 6).Adj i j → (cycleGraph 6).Adj (i + k) (j + k) := by decide
private lemma fin6_neg_adj : ∀ i j : Fin 6, (cycleGraph 6).Adj i j → (cycleGraph 6).Adj (-i) (-j) := by decide
private lemma fin6_sub_add : ∀ a b : Fin 6, a - b + b = a := by decide
private lemma fin6_neg_neg : ∀ a : Fin 6, - -a = a := by decide
private lemma fin6_add5_add1 : ∀ i : Fin 6, i + 5 + 1 = i := by decide
private lemma fin6_align1 : ∀ i : Fin 6,
    (0 : Fin 6) + (i + 5) = i + 5 ∧ (1 : Fin 6) + (i + 5) = i ∧ (2 : Fin 6) + (i + 5) = i + 1 := by decide
private lemma fin6_align2 : ∀ i : Fin 6,
    -((0 : Fin 6) + (-i + 5)) = i + 1 ∧ -((1 : Fin 6) + (-i + 5)) = i ∧ -((2 : Fin 6) + (-i + 5)) = i + 5 := by decide
private lemma fin6_ne_add1_add5 : ∀ i : Fin 6, i + 1 ≠ i + 5 := by decide
private lemma copy6_adj {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (i : Fin 6) :
    G.Adj (c i) (c (i + 1)) :=
  c.toHom.map_rel' (fin6_cycle_step i)

private lemma copy6_adj_prev {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (i : Fin 6) :
    G.Adj (c i) (c (i + 5)) := by
  have h := (copy6_adj c (i + 5)).symm
  rwa [fin6_add5_add1 i] at h

private lemma copy6_rotate {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (k : Fin 6) :
    ∃ c' : (cycleGraph 6).Copy G, (∀ i : Fin 6, c' i = c (i + k)) ∧ Set.range c' = Set.range c := by
  let c' : (cycleGraph 6).Copy G :=
    ⟨⟨fun i => c (i + k), fun {_ _} h => c.toHom.map_rel' (fin6_rot_adj k _ _ h)⟩,
      fun i j h => add_right_cancel (c.injective h)⟩
  refine ⟨c', fun _ => rfl, ?_⟩
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i + k, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i - k, ?_⟩
    change c (i - k + k) = c i
    rw [fin6_sub_add]

private lemma copy6_rev {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) :
    ∃ c' : (cycleGraph 6).Copy G, (∀ i : Fin 6, c' i = c (-i)) ∧ Set.range c' = Set.range c := by
  let c' : (cycleGraph 6).Copy G :=
    ⟨⟨fun i => c (-i), fun {_ _} h => c.toHom.map_rel' (fin6_neg_adj _ _ h)⟩,
      fun i j h => neg_inj.mp (c.injective h)⟩
  refine ⟨c', fun _ => rfl, ?_⟩
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨-i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨-i, ?_⟩
    change c (- -i) = c i
    rw [fin6_neg_neg]

private lemma copy6_align_at {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G)
    {i : Fin 6} {x y : V} (hx : x = c (i + 5) ∨ x = c (i + 1))
    (hy : y = c (i + 5) ∨ y = c (i + 1)) (hxy : x ≠ y) :
    ∃ c' : (cycleGraph 6).Copy G, c' 0 = x ∧ c' 1 = c i ∧ c' 2 = y ∧ Set.range c' = Set.range c := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · obtain ⟨c', hc', hr⟩ := copy6_rotate c (i + 5)
    obtain ⟨h0, h1, h2⟩ := fin6_align1 i
    exact ⟨c', by rw [hc' 0, h0], by rw [hc' 1, h1], by rw [hc' 2, h2], hr⟩
  · obtain ⟨cr, hcr, hrr⟩ := copy6_rev c
    obtain ⟨c', hc', hr⟩ := copy6_rotate cr (-i + 5)
    obtain ⟨h0, h1, h2⟩ := fin6_align2 i
    exact ⟨c', by rw [hc' 0, hcr, h0], by rw [hc' 1, hcr, h1], by rw [hc' 2, hcr, h2], hr.trans hrr⟩
  · exact absurd rfl hxy

private lemma cubic_three_nbrs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ x : V, G.Adj v x → x = a ∨ x = b ∨ x = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [G.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have heq : ({a, b, c} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdeg v, hcard])
  intro x hx
  have hxm : x ∈ ({a, b, c} : Finset V) := by rw [heq, G.mem_neighborFinset]; exact hx
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hxm

private lemma collar_nbr_cases {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i)) (i : Fin 6) :
    ∀ x : V, G.Adj (c i) x → x = c (i + 1) ∨ x = c (i + 5) ∨ x = w i := by
  exact cubic_three_nbrs hdeg (copy6_adj c i) (copy6_adj_prev c i) (hspoke i)
    (fun h => fin6_ne_add1_add5 i (c.injective h)) (hdisj (i + 1) i) (hdisj (i + 5) i)

private abbrev Hex {V : Type} (G : SimpleGraph V) := (cycleGraph 6).Copy G
private def leftPort (i : Fin 3) : Fin 6 := ⟨2*i.val,by omega⟩
private def rightPort (i : Fin 3) : Fin 6 := ⟨2*i.val+1,by omega⟩
private def sector (i : Fin 6) : Fin 3 := ⟨i.val/2,by omega⟩
private def Alternate {V : Type} {G : SimpleGraph V} (μ : V → V) (c : Hex G) : Prop :=
  (∀ i : Fin 3, μ (c (leftPort i)) = c (rightPort i)) ∨
  (∀ i : Fin 3, μ (c (rightPort i)) = c ⟨(2*i.val+2)%6,by omega⟩)

private lemma normalize {V : Type} {G : SimpleGraph V} (μ : V → V) (c : Hex G)
    (alt : Alternate μ c) : ∃ d : Hex G, Set.range d = Set.range c ∧
      ∀ i, μ (d (leftPort i)) = d (rightPort i) := by
  rcases alt with h|h
  · exact ⟨c,rfl,h⟩
  obtain ⟨d,hd,hr⟩ := copy6_rotate c 1
  refine ⟨d,hr,?_⟩
  intro i
  rw [hd,hd]
  fin_cases i <;> first | exact h 0 | exact h 1 | exact h 2

private lemma closed_under_matching {V : Type} {G : SimpleGraph V} (μ : V → V)
    (hin : ∀ v, μ (μ v) = v) (c : Hex G) (alt : Alternate μ c)
    {v : V} (hv : v ∈ Set.range c) : μ v ∈ Set.range c := by
  obtain ⟨d,hr,hd⟩ := normalize μ c alt
  rw [← hr] at hv ⊢
  obtain ⟨i,rfl⟩ := hv
  have rev (k : Fin 3) : μ (d (rightPort k)) = d (leftPort k) := by rw [← hd, hin]
  fin_cases i
  · exact ⟨_,(hd 0).symm⟩
  · exact ⟨_,(rev 0).symm⟩
  · exact ⟨_,(hd 1).symm⟩
  · exact ⟨_,(rev 1).symm⟩
  · exact ⟨_,(hd 2).symm⟩
  · exact ⟨_,(rev 2).symm⟩

private def Collar {V : Type} {G : SimpleGraph V} (c : Hex G) : Prop :=
  ∃ w : Fin 6 ↪ V, (∀ i j, c i ≠ w j) ∧ (∀ i, G.Adj (c i) (w i))

private def PathUnique {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ c d : Hex G, c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → Set.range c = Set.range d

private lemma equal_of_adjacent_triple {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hd : ∀ v, G.degree v = 3) (path : PathUnique G)
    (c d : Hex G) (collar : Collar d) (i : Fin 6) (a : c (i+5) ∈ Set.range d)
    (b : c i ∈ Set.range d) (e : c (i+1) ∈ Set.range d) : Set.range c = Set.range d := by
  obtain ⟨w,disj,spoke⟩ := collar
  obtain ⟨j,hj⟩ := b
  have choices {x : V} (mem : x ∈ Set.range d) (ed : G.Adj (c i) x) :
      x=d (j+5) ∨ x=d (j+1) := by
    rcases collar_nbr_cases hd d w disj spoke j x (hj ▸ ed) with h|h|h
    · exact Or.inr h
    · exact Or.inl h
    · obtain ⟨a,ea⟩ := mem
      exact (disj a j (ea.trans h)).elim
  have ne : c (i+5) ≠ c (i+1) := fun eq ↦ fin6_ne_add1_add5 i (c.injective eq).symm
  obtain ⟨c',c₀,c₁,c₂,cr⟩ := copy6_align_at c (Or.inl rfl) (Or.inr rfl) ne
  obtain ⟨d',d₀,d₁,d₂,dr⟩ := copy6_align_at d (choices a (copy6_adj_prev c i))
    (choices e (copy6_adj c i)) ne
  rw [← cr, ← dr]
  exact path c' d' (c₀.trans d₀.symm) (c₁.trans (hj.symm.trans d₁.symm)) (c₂.trans d₂.symm)

private lemma three_sectors : ∀ p q : Fin 3, p ≠ q → ∃ i : Fin 6,
    ∀ j : Fin 6, j=i ∨ j=i+5 ∨ j=i+1 → sector j=p ∨ sector j=q := by decide

private lemma label_sectors {V W : Type} {G : SimpleGraph V} (μ : V → V) (L : V → W)
    (pair : ∀ x, L (μ x) = L x) (c : Hex G) (norm : ∀ i, μ (c (leftPort i)) = c (rightPort i))
    (i : Fin 6) : L (c i) = L (c (leftPort (sector i))) := by
  have eq (j : Fin 3) : L (c (rightPort j)) = L (c (leftPort j)) := by rw [← norm,pair]
  fin_cases i <;> first | rfl | exact eq 0 | exact eq 1 | exact eq 2

private lemma one_common_label {V W : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (deg : ∀ v, G.degree v = 3) (path : PathUnique G) (μ : V → V)
    (hin : ∀ v, μ (μ v)=v) (L : V → W) (pair : ∀ x, L (μ x)=L x)
    (fib : ∀ x y, L x=L y → x=y ∨ x=μ y) (c d : Hex G) (ca : Alternate μ c)
    (da : Alternate μ d) (collar : Collar d) (ne : Set.range c ≠ Set.range d)
    {w z : W} (wc : w ∈ Set.range (fun i ↦ L (c i))) (wd : w ∈ Set.range (fun i ↦ L (d i)))
    (zc : z ∈ Set.range (fun i ↦ L (c i))) (zd : z ∈ Set.range (fun i ↦ L (d i))) : w=z := by
  by_contra diff
  obtain ⟨c',hr,norm⟩ := normalize μ c ca
  have relabel (t : W) (mem : t ∈ Set.range (fun i ↦ L (c i))) : ∃ i, L (c' i) = t := by
    obtain ⟨i,hi⟩ := mem
    obtain ⟨j,he⟩ := hr ▸ (Set.mem_range_self i : c i ∈ Set.range c)
    exact ⟨j,(congrArg L he).trans hi⟩
  obtain ⟨i,ei⟩ := relabel w wc
  obtain ⟨j,ej⟩ := relabel z zc
  have eqs := label_sectors μ L pair c' norm
  have sn : sector i ≠ sector j := by
    intro h
    exact diff (ei.symm.trans ((eqs i).trans (h ▸ (eqs j).symm.trans ej)))
  obtain ⟨k,hk⟩ := three_sectors _ _ sn
  have recover {t : W} (mem : t ∈ Set.range (fun i ↦ L (d i))) {x : V}
      (eq : L x=t) : x ∈ Set.range d := by
    obtain ⟨u,hu⟩ := mem
    rcases fib _ _ (eq.trans hu.symm) with rfl|rfl
    · exact Set.mem_range_self u
    · exact closed_under_matching μ hin d da (Set.mem_range_self u)
  have inD (a : Fin 6) (ha : a=k ∨ a=k+5 ∨ a=k+1) : c' a ∈ Set.range d := by
    rcases hk a ha with h|h
    · exact recover wd ((eqs a).trans (h ▸ (eqs i).symm.trans ei))
    · exact recover zd ((eqs a).trans (h ▸ (eqs j).symm.trans ej))
  exact ne (hr.symm.trans (equal_of_adjacent_triple deg path c' d collar k (inD _ (Or.inr (Or.inl rfl)))
    (inD _ (Or.inl rfl)) (inD _ (Or.inr (Or.inr rfl)))))

private def Tags {V : Type} (G : SimpleGraph V) :=
  {s : Finset V // ∃ c : Hex G, s = Finset.univ.image c}

private noncomputable instance tagFinite {V : Type} [Fintype V] {G : SimpleGraph V} :
    Fintype (Tags G) := by unfold Tags; infer_instance

private noncomputable def tag {V : Type} {G : SimpleGraph V} (c : Hex G) : Tags G :=
  ⟨Finset.univ.image c,c,rfl⟩

private noncomputable def reprHex {V : Type} {G : SimpleGraph V} (a : Tags G) : Hex G :=
  a.property.choose

private lemma mem_tag {V : Type} {G : SimpleGraph V} (c : Hex G) (x : V) :
    x ∈ (tag c).val ↔ x ∈ Set.range c := by simp [tag,Set.mem_range]

private lemma mem_repr {V : Type} {G : SimpleGraph V} (a : Tags G) (x : V) :
    x ∈ a.val ↔ x ∈ Set.range (reprHex a) := by
  calc
    _ ↔ x ∈ Finset.univ.image (reprHex a) := Iff.of_eq (congrArg (fun S : Finset V ↦ x ∈ S) a.property.choose_spec)
    _ ↔ _ := by simp [Set.mem_range]

private noncomputable def faceLabels {V W : Type} {G : SimpleGraph V}
    (L : V → W) (a : Tags G) : Finset W := a.val.image L

private lemma mem_labels {V W : Type} {G : SimpleGraph V} (L : V → W) (s : Tags G) (w : W) :
    w ∈ faceLabels L s ↔ w ∈ Set.range (fun i ↦ L (reprHex s i)) := by
  simp only [faceLabels,Finset.mem_image,mem_repr,Set.mem_range]
  constructor
  · rintro ⟨x,⟨i,rfl⟩,eq⟩
    exact ⟨i,eq⟩
  · rintro ⟨i,eq⟩
    exact ⟨_,⟨i,rfl⟩,eq⟩

private lemma face_three {V W : Type} {G : SimpleGraph V} (μ : V → V) (L : V → W)
    (pair : ∀ x, L (μ x)=L x) (fib : ∀ x y, L x=L y → x=y ∨ x=μ y) (s : Tags G)
    (alt : Alternate μ (reprHex s)) : (faceLabels L s).card = 3 := by
  obtain ⟨d,hr,hn⟩ := normalize μ (reprHex s) alt
  let f := fun i : Fin 3 ↦ L (d (leftPort i))
  have eq : faceLabels L s = Finset.univ.image f := by
    ext w
    rw [mem_labels]
    constructor
    · rintro ⟨i,he⟩
      obtain ⟨j,hj⟩ := hr ▸ (Set.mem_range_self i : reprHex s i ∈ Set.range (reprHex s))
      refine Finset.mem_image.mpr ⟨sector j,Finset.mem_univ _,?_⟩
      exact (label_sectors μ L pair d hn j).symm.trans ((congrArg L hj).trans he)
    · intro h
      obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
      obtain ⟨i,hi⟩ := hr ▸ (Set.mem_range_self (leftPort j) : d (leftPort j) ∈ Set.range d)
      exact ⟨i,(congrArg L hi).trans e⟩
  have inj : Function.Injective f := by
    intro a b eq
    rcases fib _ _ eq with e|e
    · have h := congrArg Fin.val (d.injective e)
      dsimp [leftPort] at h
      exact Fin.ext (by omega)
    · rw [hn] at e
      have h := congrArg Fin.val (d.injective e)
      dsimp [leftPort,rightPort] at h
      omega
  rw [eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

private lemma tag_single_label {V W : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (deg : ∀ v, G.degree v=3) (path : PathUnique G) (μ : V → V)
    (hin : ∀ x, μ (μ x)=x) (L : V → W) (pair : ∀ x, L (μ x)=L x)
    (fib : ∀ x y, L x=L y → x=y ∨ x=μ y) (alternate : ∀ c : Hex G, Alternate μ c)
    (collar : ∀ c : Hex G, Collar c) (s t : Tags G) (st : s ≠ t) (e : W)
    (es : e ∈ faceLabels L s) (et : e ∈ faceLabels L t) (f : W)
    (fs : f ∈ faceLabels L s) (ft : f ∈ faceLabels L t) : e=f := by
  have ne : Set.range (reprHex s) ≠ Set.range (reprHex t) := by
    intro h
    apply st
    apply Subtype.ext
    ext v
    rw [mem_repr,mem_repr,h]
  exact one_common_label deg path μ hin L pair fib _ _ (alternate _) (alternate _) (collar _) ne
    ((mem_labels L s e).mp es) ((mem_labels L t e).mp et) ((mem_labels L s f).mp fs)
    ((mem_labels L t f).mp ft)

private lemma tag_fiber {V W : Type} {G : SimpleGraph V} (μ : V → V) (hin : ∀ x, μ (μ x)=x)
    (L : V → W) (fib : ∀ x y, L x=L y → x=y ∨ x=μ y) (alternate : ∀ c : Hex G, Alternate μ c)
    (v : V) (s : Tags G) : L v ∈ faceLabels L s ↔ v ∈ s.val := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (mem_labels L s _).mp h
    rcases fib v _ hi.symm with rfl | rfl
    · exact (mem_repr s _).mpr (Set.mem_range_self _)
    · exact (mem_repr s _).mpr (closed_under_matching μ hin _ (alternate _) (Set.mem_range_self i))
  · intro h
    exact Finset.mem_image.mpr ⟨v,h,rfl⟩

private lemma other_port {V W : Type} {G : SimpleGraph V} (μ : V → V)
    (L : V → W) (fib : ∀ x y, L x=L y → x=y ∨ x=μ y)
    (s : Tags G) {x : V} (hx : x ∈ s.val) :
    ∃ y, y ∈ s.val ∧ G.Adj x y ∧ L y ≠ L x := by
  obtain ⟨i,rfl⟩ := (mem_repr s x).mp hx
  let d := reprHex s
  have one : ∀ i : Fin 6, i+1≠i ∧ i+5≠i := by decide
  by_cases h : L (d (i+1)) = L (d i)
  · have eq := (fib _ _ h).resolve_left (fun e ↦ (one i).1 (d.injective e))
    refine ⟨d (i+5),(mem_repr s _).mpr (Set.mem_range_self _),copy6_adj_prev _ _,?_⟩
    intro h'
    have eq' := (fib _ _ h').resolve_left (fun e ↦ (one i).2 (d.injective e))
    exact fin6_ne_add1_add5 i (d.injective (eq.trans eq'.symm))
  · exact ⟨d (i+1),(mem_repr s _).mpr (Set.mem_range_self _),copy6_adj _ _,h⟩

private def DoubleAt {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ x : V, ∃ s t : Tags G, s ≠ t ∧ x ∈ s.val ∧ x ∈ t.val

private lemma supports_at {V W : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v = 3) (μ : V → V) (hm : ∀ x, G.Adj x (μ x))
    (L : V → W) (lp : ∀ x, L (μ x)=L x) (fib : ∀ x y, L x=L y → x=y ∨ x=μ y)
    (whole : ∀ (v : V) (s : Tags G), L v ∈ faceLabels L s ↔ v ∈ s.val)
    (uniq : ∀ s t : Tags G, s ≠ t → ∀ e ∈ faceLabels L s, e ∈ faceLabels L t →
      ∀ f ∈ faceLabels L s, f ∈ faceLabels L t → e=f)
    (two : DoubleAt G) (x : V) :
    ∃ s t : Tags G, s ≠ t ∧ x∈s.val ∧ x∈t.val ∧
      (∀ u : Tags G, x∈u.val ↔ u=s ∨ u=t) ∧
      (∀ y, G.Adj x y → y∈s.val ∨ y∈t.val) := by
  obtain ⟨s,t,st,xs,xt⟩ := two x
  have agree {u v : Tags G} {y : V} (hs : x∈u.val) (ht : x∈v.val)
      (a : y∈u.val) (b : y∈v.val) (ne : L y ≠ L x) : u=v := by
    by_contra hn
    apply ne
    exact uniq u v hn _ ((whole _ _).mpr a) ((whole _ _).mpr b) _
      ((whole _ _).mpr hs) ((whole _ _).mpr ht)
  obtain ⟨a,as',ea,ax⟩ := other_port μ L fib s xs
  obtain ⟨b,bt,eb,bx⟩ := other_port μ L fib t xt
  have ab : a≠b := by rintro rfl; exact st (agree xs xt as' bt ax)
  have neA : μ x ≠ a := fun eq ↦ ax ((congrArg L eq.symm).trans (lp x))
  have neB : μ x ≠ b := fun eq ↦ bx ((congrArg L eq.symm).trans (lp x))
  have neighbors := cubic_three_nbrs deg (hm x) ea eb neA neB ab
  refine ⟨s,t,st,xs,xt,?_,?_⟩
  · intro u
    constructor
    · intro xu
      obtain ⟨c,cu,ec,cx⟩ := other_port μ L fib u xu
      rcases neighbors _ ec with rfl|rfl|rfl
      · exact (cx (lp x)).elim
      · exact Or.inl (agree xu xs cu as' cx)
      · exact Or.inr (agree xu xt cu bt cx)
    · rintro (rfl|rfl) <;> assumption
  · intro y ey
    rcases neighbors _ ey with rfl|rfl|rfl
    · left
      exact (whole _ _).mp ((lp x) ▸ (whole _ _).mpr xs)
    · exact Or.inl as'
    · exact Or.inr bt

private noncomputable def actualBase {V W : Type} (G : SimpleGraph V) (L : V → W) :
    SimpleGraph (Tags G) := HexagonIncidence.baseGraph (faceLabels L)

/-- Recover the simple cubic graph whose vertices are the distinct six-cycle ranges.
The hypothesis DoubleAt is the genuine twice-covered branch. -/
private lemma base_from_double {V W : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (connected : G.Connected) (deg : ∀ v, G.degree v=3) (path : PathUnique G)
    (μ : V → V) (hm : ∀ x, G.Adj x (μ x)) (hin : ∀ x, μ (μ x)=x)
    (L : V → W) (pair : ∀ x, L (μ x)=L x) (fib : ∀ x y, L x=L y → x=y ∨ x=μ y)
    (alt : ∀ c : Hex G, Alternate μ c) (collar : ∀ c : Hex G, Collar c)
    (two : DoubleAt G) (large : 18 ≤ Fintype.card V) :
    (∀ s, (actualBase G L).degree s = 3) ∧ (actualBase G L).Connected ∧
      4 < Fintype.card (Tags G) := by
  classical
  have whole := tag_fiber μ hin L fib alt
  have one := tag_single_label deg path μ hin L pair fib alt collar
  have data := supports_at deg μ hm L pair fib whole one two
  constructor
  · apply HexagonIncidence.base_degree (faceLabels L) (fun t ↦ face_three μ L pair fib t (alt _)) _ one
    intro t e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a,b,ab,xa,xb,cases',_⟩ := data x
    rcases (cases' t).mp hx with rfl|rfl
    · refine ⟨b,⟨ab.symm,(whole _ _).mpr xb⟩,?_⟩
      intro u hu
      exact ((cases' u).mp ((whole _ _).mp hu.2)).resolve_left hu.1
    · refine ⟨a,⟨ab,(whole _ _).mpr xa⟩,?_⟩
      intro u hu
      exact ((cases' u).mp ((whole _ _).mp hu.2)).resolve_right hu.1
  constructor
  · apply HexagonIncidence.base_connected (faceLabels L) G connected L
    · intro v
      obtain ⟨a,b,ab,va,vb⟩ := two v
      exact ⟨a,(whole _ _).mpr va⟩
    · intro a
      exact ⟨reprHex a 0,(whole _ _).mpr ((mem_repr a _).mpr (Set.mem_range_self 0))⟩
    · intro v w vw
      obtain ⟨a,b,_,va,vb,_,cases'⟩ := data v
      rcases cases' w vw with h|h
      · exact ⟨a,(whole _ _).mpr va,(whole _ _).mpr h⟩
      · exact ⟨b,(whole _ _).mpr vb,(whole _ _).mpr h⟩
  · apply HexagonIncidence.base_size (fun t : Tags G ↦ t.val) _ _ large
    · intro t
      have eq := t.property.choose_spec
      have inj : Function.Injective (fun i ↦ t.property.choose i) := fun x y h ↦ t.property.choose.injective h
      rw [eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    · intro v
      obtain ⟨a,b,ab,_,_,cases',_⟩ := data v
      have eq : (Finset.univ.filter (fun t : Tags G ↦ v∈t.val)) = {a,b} := by
        ext t
        simp [cases']
      rw [eq,Finset.card_pair ab]

end HexagonAssembly

namespace HexagonAssembly

private lemma unique_of_not_double {V : Type} {G : SimpleGraph V}
    (ht : ∀ x y : V, ∃ g : G ≃g G, g x = y) (hne : ¬ DoubleAt G)
    (a b : Hex G) (meet : ∃ i j, a i = b j) : Set.range a = Set.range b := by
  obtain ⟨i,j,hij⟩ := meet
  by_contra different
  apply hne
  intro x
  obtain ⟨g,hg⟩ := ht (a i) x
  let c := g.toCopy.comp a
  let d := g.toCopy.comp b
  refine ⟨tag c,tag d,?_,(mem_tag c x).mpr ⟨i,hg⟩,(mem_tag d x).mpr ⟨j,?_⟩⟩
  · intro eq
    apply different
    ext z
    have one : g z ∈ (tag c).val ↔ g z ∈ (tag d).val := by rw [eq]
    rw [mem_tag,mem_tag] at one
    change (∃ i, g (a i) = g z) ↔ (∃ i, g (b i) = g z) at one
    simpa only [Set.mem_range,EmbeddingLike.apply_eq_iff_eq] using one
  · change g (b j) = x
    rwa [← hij]

end HexagonAssembly


namespace SignedHexagonBase

private def nextIndex (n i : ℕ) := if i + 1 < n then i + 1 else 0

/-- A cycle in the signed double cover with injective projection to the base. -/
private structure Ring {V : Type} (R : V × Bool → V × Bool → Prop) where
  length : ℕ
  three : 3 ≤ length
  point : ℕ → V × Bool
  distinct : ∀ i j, i < length → j < length → (point i).1 = (point j).1 → i = j
  step : ∀ i < length, R (point i) (point (nextIndex length i))

private def flip {V : Type} (p : V × Bool) : V × Bool := (p.1, !p.2)

private lemma flip_flip {V : Type} (p : V × Bool) : flip (flip p) = p := by
  simp [flip]

private lemma join_arcs {V : Type} {R : V × Bool → V × Bool → Prop}
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (f g : ℕ → V × Bool)
    (fi : ∀ i j, i ≤ a → j ≤ a → (f i).1 = (f j).1 → i = j)
    (gi : ∀ i j, i ≤ b → j ≤ b → (g i).1 = (g j).1 → i = j)
    (sep : ∀ i j, i ≤ a → j ≤ b → (f i).1 ≠ (g j).1)
    (e : ∀ i < a, R (f i) (f (i+1))) (e' : ∀ j < b, R (g j) (g (j+1)))
    (uv : R (f a) (g 0)) (vu : R (g b) (f 0)) :
    ∃ s : Ring R, s.length = a+b+2 := by
  let p := fun i : ℕ ↦ if i ≤ a then f i else g (i-(a+1))
  refine ⟨⟨a+b+2, by omega, p, ?_, ?_⟩, rfl⟩
  · intro i j hi hj eq
    dsimp only [p] at eq
    split_ifs at eq with hi' hj' hj'
    · exact fi i j hi' hj' eq
    · exact (sep _ _ hi' (by omega) eq).elim
    · exact (sep _ _ hj' (by omega) eq.symm).elim
    · have h := gi _ _ (by omega) (by omega) eq
      omega
  · intro i hi
    by_cases h₁ : i < a
    · simpa [p,nextIndex,show i ≤ a by omega, show i + 1 < a+b+2 by omega,
        show i+1 ≤ a by omega] using e i h₁
    by_cases h₂ : i = a
    · subst i
      simpa [p,nextIndex,show a+1 < a+b+2 by omega] using uv
    by_cases h₃ : i + 1 < a+b+2
    · simpa [p,nextIndex,h₃,show ¬ i ≤ a by omega,show ¬ i+1 ≤ a by omega,
        show i+1-(a+1) = i-(a+1)+1 by omega] using e' (i-(a+1)) (by omega)
    · simpa [p,nextIndex,h₃,show ¬ i ≤ a by omega,show i-(a+1)=b by omega] using vu

private lemma step_linear {V : Type} {R : V × Bool → V × Bool → Prop}
    (C : Ring R) {i : ℕ} (hi : i + 1 < C.length) :
    R (C.point i) (C.point (i + 1)) := by
  simpa [nextIndex,hi] using C.step i (by omega)

private lemma step_wrap {V : Type} {R : V × Bool → V × Bool → Prop}
    (C : Ring R) {i : ℕ} (hi : i + 1 = C.length) : R (C.point i) (C.point 0) := by
  simpa [nextIndex,hi] using C.step i (by omega)

private def shiftIndex (n d i : ℕ) := if d+i < n then d+i else d+i-n

private def rotate {V : Type} {R : V × Bool → V × Bool → Prop}
    (C : Ring R) (d : ℕ) (hd : d < C.length) : Ring R := by
  let n := C.length
  have bound {i : ℕ} (hi : i < n) : shiftIndex n d i < n := by
    unfold shiftIndex
    split <;> dsimp [n] at * <;> omega
  refine ⟨n, C.three, fun i ↦ C.point (shiftIndex n d i), ?_, ?_⟩
  · intro i j hi hj eq
    have h := C.distinct _ _ (bound hi) (bound hj) eq
    unfold shiftIndex at h
    split_ifs at h <;> dsimp [n] at * <;> omega
  · intro i hi
    have h : nextIndex n (shiftIndex n d i) = shiftIndex n d (nextIndex n i) := by
      unfold nextIndex shiftIndex
      split_ifs <;> dsimp [n] at * <;> omega
    simpa only [← h] using C.step _ (bound hi)

private lemma straight_pair {V : Type} {R : V × Bool → V × Bool → Prop}
    (mirror : ∀ {a b}, R a b → R (flip a) (flip b))
    (C : Ring R) {p q r s : ℕ} (pq : p < q) (qr : q < r) (rs : r < s) (sn : s < C.length)
    (e₁ : R (C.point q) (flip (C.point r))) (e₂ : R (flip (C.point s)) (C.point p)) :
    ∃ B : Ring R, B.length = (q-p)+(s-r)+2 := by
  apply join_arcs (a := q-p) (b := s-r) (by omega) (by omega)
    (fun i ↦ C.point (p+i)) (fun i ↦ flip (C.point (r+i)))
  · intro i j hi hj eq
    have := C.distinct _ _ (by omega) (by omega) eq
    omega
  · intro i j hi hj eq
    have h := C.distinct (r+i) (r+j) (by omega) (by omega) eq
    omega
  · intro i j hi hj eq
    have h := C.distinct (p+i) (r+j) (by omega) (by omega) eq
    omega
  · intro i hi
    exact step_linear C (i := p+i) (by omega)
  · intro i hi
    exact mirror (step_linear C (i := r+i) (by omega))
  · simpa only [Nat.add_zero, show p + (q-p) = q by omega] using e₁
  · simpa only [Nat.add_zero, show r + (s-r) = s by omega] using e₂

private lemma reverse_pair {V : Type} {R : V × Bool → V × Bool → Prop}
    (sym : ∀ {a b}, R a b → R b a) (mirror : ∀ {a b}, R a b → R (flip a) (flip b))
    (C : Ring R) {p q r s : ℕ} (pq : p < q) (qr : q < r) (rs : r < s) (sn : s < C.length)
    (e₁ : R (C.point q) (flip (C.point s))) (e₂ : R (flip (C.point r)) (C.point p)) :
    ∃ B : Ring R, B.length = (q-p)+(s-r)+2 := by
  apply join_arcs (a := q-p) (b := s-r) (by omega) (by omega)
    (fun i ↦ C.point (p+i)) (fun i ↦ flip (C.point (s-i)))
  · intro i j hi hj eq
    have h := C.distinct (p+i) (p+j) (by omega) (by omega) eq
    omega
  · intro i j hi hj eq
    have h := C.distinct (s-i) (s-j) (by omega) (by omega) eq
    omega
  · intro i j hi hj eq
    have h := C.distinct (p+i) (s-j) (by omega) (by omega) eq
    omega
  · intro i hi
    exact step_linear C (i := p+i) (by omega)
  · intro i hi
    have h := step_linear C (i := s-(i+1)) (by omega)
    rw [show s - (i+1) + 1 = s-i by omega] at h
    exact mirror (sym h)
  · simpa only [Nat.sub_zero, show p + (q-p) = q by omega] using e₁
  · simpa only [Nat.add_zero, show s - (s-r) = r by omega] using e₂

private lemma one_chord {V : Type} {R : V × Bool → V × Bool → Prop}
    (C : Ring R) {i j : ℕ} (gap : i+2 ≤ j) (jn : j < C.length)
    (e : R (C.point j) (C.point i)) :
    ∃ B : Ring R, B.length = j-i+1 := by
  refine ⟨⟨j-i+1, by omega, fun k ↦ C.point (i+k), ?_, ?_⟩, rfl⟩
  · intro a b ha hb eq
    have h := C.distinct (i+a) (i+b) (by omega) (by omega) eq
    omega
  · intro a ha
    simp only [nextIndex]
    split
    · exact step_linear C (i := i+a) (by omega)
    · simpa only [Nat.add_zero,show i+a=j by omega] using e

/-- In a shortest signed cycle a proper chord is forced to change sheets. -/
private lemma bad_chord {V : Type} {R : V × Bool → V × Bool → Prop}
    (sym : ∀ {a b}, R a b → R b a) (C : Ring R) (shortest : ∀ B : Ring R, C.length ≤ B.length)
    {i j : ℕ} (gap : i+2 ≤ j) (outer : C.length-j+i ≥ 2) (jn : j < C.length)
    (chord : R (C.point i) (C.point j) ∨ R (C.point i) (flip (C.point j))) :
    R (C.point i) (flip (C.point j)) := by
  rcases chord with good | bad
  · obtain ⟨B,hB⟩ := one_chord C gap jn (sym good)
    have h := shortest B
    omega
  · exact bad

/-- The four endpoints of two chords are listed in increasing order. Each clause
is one of the three possible pairings, with the necessary nonconsecutivity data. -/
private lemma shorter_of_two_bad {V : Type} {R : V × Bool → V × Bool → Prop}
    (sym : ∀ {a b}, R a b → R b a) (mirror : ∀ {a b}, R a b → R (flip a) (flip b))
    (C : Ring R) (long : 4 < C.length) {i j k l : ℕ} (ij : i<j) (jk : j<k)
    (kl : k<l) (ln : l<C.length)
    (pairs :
      (R (C.point i) (flip (C.point j)) ∧ R (C.point k) (flip (C.point l)) ∧
        i+2 ≤ j ∧ k+2 ≤ l) ∨
      (R (C.point i) (flip (C.point k)) ∧ R (C.point j) (flip (C.point l))) ∨
      (R (C.point i) (flip (C.point l)) ∧ R (C.point j) (flip (C.point k)) ∧
        j+2 ≤ k ∧ 2 ≤ C.length-l+i)) : ∃ B : Ring R, B.length < C.length := by
  let D := rotate C j (by omega)
  have e0 : D.point 0 = C.point j := by
    change C.point (shiftIndex C.length j 0) = _
    simp [shiftIndex,show j<C.length by omega]
  have e1 : D.point (k-j) = C.point k := by
    change C.point (shiftIndex C.length j (k-j)) = _
    simp [shiftIndex,show j+(k-j)=k by omega, show k<C.length by omega]
  have e2 : D.point (l-j) = C.point l := by
    change C.point (shiftIndex C.length j (l-j)) = _
    simp [shiftIndex,show j+(l-j)=l by omega,ln]
  have e3 : D.point (C.length-j+i) = C.point i := by
    change C.point (shiftIndex C.length j (C.length-j+i)) = _
    simp [shiftIndex, show ¬ j+(C.length-j+i)<C.length by omega,
      show j+(C.length-j+i)-C.length = i by omega]
  have len : D.length = C.length := rfl
  rcases pairs with ⟨ab,cd,g₁,g₂⟩ | ⟨ac,bd⟩ | ⟨ad,bc,g₁,g₂⟩
  · obtain ⟨B,hB⟩ := straight_pair (R := R) mirror D (p := 0) (q := k-j) (r := l-j)
      (s := C.length-j+i) (by omega) (by omega) (by omega) (by omega)
      (by simpa only [e1,e2] using cd)
      (by simpa only [e3,e0,flip_flip] using mirror ab)
    exact ⟨B,by omega⟩
  · by_cases hs : (j-i)+(l-k)+2 < C.length
    · obtain ⟨B,hB⟩ := reverse_pair (R := R) sym mirror C ij jk kl ln bd (sym ac)
      exact ⟨B,by omega⟩
    · obtain ⟨B,hB⟩ := reverse_pair (R := R) sym mirror D (p := 0) (q := k-j) (r := l-j)
        (s := C.length-j+i) (by omega) (by omega) (by omega) (by omega)
        (by simpa only [e1,e3,flip_flip] using mirror (sym ac))
        (by simpa only [e2,e0] using sym bd)
      exact ⟨B,by omega⟩
  · obtain ⟨B,hB⟩ := straight_pair (R := R) mirror C ij jk kl ln bc (sym ad)
    exact ⟨B,by omega⟩

private structure Chord {V : Type} {R : V × Bool → V × Bool → Prop} (C : Ring R) where
  i : ℕ
  j : ℕ
  gap : i + 2 ≤ j
  outer : 2 ≤ C.length - j + i
  bound : j < C.length
  link : R (C.point i) (C.point j) ∨ R (C.point i) (flip (C.point j))

private lemma meet_ordered {V : Type} {R : V × Bool → V × Bool → Prop}
    (sym : ∀ {a b}, R a b → R b a) (mirror : ∀ {a b}, R a b → R (flip a) (flip b))
    (C : Ring R) (shortest : ∀ B : Ring R, C.length ≤ B.length) (long : 4 < C.length)
    (u v : Chord C) (start : u.i < v.i) : u.j = v.i ∨ u.j = v.j := by
  by_contra! hn
  have a := u.gap
  have b := u.bound
  have c := v.gap
  have d := v.bound
  have q := bad_chord (R := R) sym C shortest u.gap u.outer u.bound u.link
  have q' := bad_chord (R := R) sym C shortest v.gap v.outer v.bound v.link
  have short : ∃ B : Ring R, B.length < C.length := by
    by_cases h : u.j < v.i
    · exact shorter_of_two_bad (R := R) sym mirror C long (by omega) h (by omega) d
        (Or.inl ⟨q,q',a,c⟩)
    by_cases g : u.j < v.j
    · exact shorter_of_two_bad (R := R) sym mirror C long start (by omega) g d
        (Or.inr (Or.inl ⟨q,q'⟩))
    · exact shorter_of_two_bad (R := R) sym mirror C long start (by omega) (by omega) b
        (Or.inr (Or.inr ⟨q,q',c,u.outer⟩))
  obtain ⟨B,hB⟩ := short
  exact (not_lt_of_ge (shortest B)) hB

private lemma any_chords_meet {V : Type} {R : V × Bool → V × Bool → Prop}
    (sym : ∀ {a b}, R a b → R b a) (mirror : ∀ {a b}, R a b → R (flip a) (flip b))
    (C : Ring R) (shortest : ∀ B : Ring R, C.length ≤ B.length) (long : 4 < C.length)
    (u v : Chord C) : u.i=v.i ∨ u.i=v.j ∨ u.j=v.i ∨ u.j=v.j := by
  rcases lt_trichotomy u.i v.i with h | h | h
  · have h' := meet_ordered (R := R) sym mirror C shortest long u v h
    omega
  · exact Or.inl h
  · have h' := meet_ordered (R := R) sym mirror C shortest long v u h
    omega

private def previousIndex (n i : ℕ) := if i=0 then n-1 else i-1

private lemma third_unique {V : Type} {R : V × Bool → V × Bool → Prop}
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (deg : ∀ v, G.degree v ≤ 3)
    (project : ∀ {a b}, R a b → G.Adj a.1 b.1) (C : Ring R) {i j k : ℕ}
    (hi : i < C.length) (hj : j < C.length) (hk : k < C.length)
    (aj : G.Adj (C.point i).1 (C.point j).1) (ak : G.Adj (C.point i).1 (C.point k).1)
    (sj : j ≠ nextIndex C.length i) (sk : k ≠ nextIndex C.length i)
    (pj : j ≠ previousIndex C.length i) (pk : k ≠ previousIndex C.length i) : j = k := by
  classical
  by_contra jk
  let x := nextIndex C.length i
  let y := previousIndex C.length i
  have hn := C.three
  have hx : x < C.length := by dsimp [x,nextIndex]; split <;> omega
  have hy : y < C.length := by dsimp [y,previousIndex]; split <;> omega
  have hxy : x ≠ y := by dsimp [x,y,nextIndex,previousIndex]; split_ifs <;> omega
  have succprev : nextIndex C.length y = i := by
    dsimp [y,nextIndex,previousIndex]
    split_ifs <;> omega
  have ax : G.Adj (C.point i).1 (C.point x).1 := project (C.step i hi)
  have ay : G.Adj (C.point i).1 (C.point y).1 := by
    have h := project (C.step y hy)
    rw [succprev] at h
    exact h.symm
  let v := fun n ↦ (C.point n).1
  have distinct {a b : ℕ} (ha : a < C.length) (hb : b < C.length) (ne : a ≠ b) :
      v a ≠ v b := fun e ↦ ne (C.distinct _ _ ha hb e)
  have S : ({v j, v k, v x, v y} : Finset V) ⊆ G.neighborFinset (v i) := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rw [G.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl | rfl
    · exact aj
    · exact ak
    · exact ax
    · exact ay
  have card : ({v j, v k, v x, v y} : Finset V).card = 4 := by
    simp [distinct hj hk jk, distinct hj hx sj, distinct hj hy pj, distinct hk hx sk,
      distinct hk hy pk, distinct hx hy hxy]
  have h := Finset.card_le_card S
  rw [card, SimpleGraph.card_neighborFinset_eq_degree] at h
  exact (by have := deg (v i); omega)

private structure OtherNeighbor {V : Type} {R : V × Bool → V × Bool → Prop}
    (G : SimpleGraph V) (C : Ring R) (i j : ℕ) : Prop where
  origin : i < C.length
  target : j < C.length
  edge : G.Adj (C.point i).1 (C.point j).1
  succ : j ≠ nextIndex C.length i
  pred : j ≠ previousIndex C.length i

private lemma chord_endpoints {V : Type} {R : V × Bool → V × Bool → Prop}
    (G : SimpleGraph V) (project : ∀ {a b}, R a b → G.Adj a.1 b.1)
    (C : Ring R) (u : Chord C) : OtherNeighbor G C u.i u.j ∧ OtherNeighbor G C u.j u.i := by
  have a := u.gap
  have b := u.bound
  have c := u.outer
  have h : G.Adj (C.point u.i).1 (C.point u.j).1 := by
    rcases u.link with e | e
    · exact project e
    · exact project (b := flip (C.point u.j)) e
  constructor
  · refine ⟨by omega,b,h,?_,?_⟩
    · dsimp [nextIndex]; split <;> omega
    · dsimp [previousIndex]; split <;> omega
  · refine ⟨b,by omega,h.symm,?_,?_⟩
    · dsimp [nextIndex]; split <;> omega
    · dsimp [previousIndex]; split <;> omega

private lemma unique_chord_long {V : Type} {R : V × Bool → V × Bool → Prop}
    (sym : ∀ {a b}, R a b → R b a) (mirror : ∀ {a b}, R a b → R (flip a) (flip b))
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (deg : ∀ v, G.degree v ≤ 3)
    (project : ∀ {a b}, R a b → G.Adj a.1 b.1) (C : Ring R)
    (shortest : ∀ B : Ring R, C.length ≤ B.length) (long : 4 < C.length)
    (u v : Chord C) : u.i=v.i ∧ u.j=v.j := by
  have same {i j k : ℕ} (a : OtherNeighbor G C i j) (b : OtherNeighbor G C i k) : j=k :=
    third_unique G deg project C a.origin a.target b.target a.edge b.edge a.succ b.succ a.pred b.pred
  obtain ⟨ui,uj⟩ := chord_endpoints G project C u
  obtain ⟨vi,vj⟩ := chord_endpoints G project C v
  have a := u.gap
  have b := v.gap
  rcases any_chords_meet (R := R) sym mirror C shortest long u v with h | h | h | h
  · rw [← h] at vi
    exact ⟨h,same ui vi⟩
  · rw [← h] at vj
    have := same ui vj
    omega
  · rw [← h] at vi
    have := same uj vi
    omega
  · rw [← h] at vj
    exact ⟨same uj vj,h⟩

private lemma unique_chord {V : Type} {R : V × Bool → V × Bool → Prop}
    (sym : ∀ {a b}, R a b → R b a) (mirror : ∀ {a b}, R a b → R (flip a) (flip b))
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (deg : ∀ v, G.degree v ≤ 3)
    (project : ∀ {a b}, R a b → G.Adj a.1 b.1)
    (nok4 : ∀ a b c d : V, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → G.Adj c d → False)
    (C : Ring R) (shortest : ∀ B : Ring R, C.length ≤ B.length)
    (u v : Chord C) : u.i=v.i ∧ u.j=v.j := by
  by_cases h : 4 < C.length
  · exact unique_chord_long (R := R) sym mirror G deg project C shortest h u v
  by_contra! diff
  have ug := u.gap
  have uo := u.outer
  have ub := u.bound
  have vg := v.gap
  have vo := v.outer
  have vb := v.bound
  have n : C.length = 4 := by omega
  have c01 := project (step_linear C (i := 0) (by omega))
  have c12 := project (step_linear C (i := 1) (by omega))
  have c23 := project (step_linear C (i := 2) (by omega))
  have c30 := project (step_wrap C (i := 3) (by omega))
  apply nok4 (C.point 0).1 (C.point 1).1 (C.point 2).1 (C.point 3).1 c01 _ c30.symm c12 _ c23
  all_goals
    have a := (chord_endpoints G project C u).1.edge
    have b := (chord_endpoints G project C v).1.edge
    rcases (show (u.i=0 ∧ u.j=2 ∧ v.i=1 ∧ v.j=3) ∨
        (u.i=1 ∧ u.j=3 ∧ v.i=0 ∧ v.j=2) by omega) with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
    all_goals rw [h₁,h₂] at a; rw [h₃,h₄] at b; assumption

private lemma no_four_clique {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v ≤ 3) (connected : G.Connected) (large : 4 < Fintype.card V)
    (a b c d : V) (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  classical
  let S : Finset V := {a,b,c,d}
  have card : S.card = 4 := by simp [S,ab.ne,ac.ne,ad.ne,bc.ne,bd.ne,cd.ne]
  have joined (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : G.Adj x y := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | contradiction | assumption | apply SimpleGraph.Adj.symm; assumption
  have closed {x y : V} (hx : x ∈ S) (e : G.Adj x y) : y ∈ S := by
    have sub : S.erase x ⊆ G.neighborFinset x := by
      intro v hv
      rw [G.mem_neighborFinset]
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hv
      exact joined x v hx mem ne.symm
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hx, card]
      exact deg x)
    have hy : y ∈ S.erase x := eq ▸ ((G.mem_neighborFinset x y).mpr e)
    exact Finset.mem_of_mem_erase hy
  have whole {x y : V} (p : G.Walk x y) : x ∈ S → y ∈ S := by
    induction p with
    | nil => exact id
    | cons e _ ih => exact fun hx ↦ ih (closed hx e)
  have all : S = Finset.univ := Finset.eq_univ_of_forall fun x ↦ by
    obtain ⟨p⟩ := connected a x
    exact whole p (by simp [S])
  rw [all,Finset.card_univ] at card
  omega

private lemma thin_ring_of_ring {V : Type} {R : V × Bool → V × Bool → Prop}
    (sym : ∀ {a b}, R a b → R b a) (mirror : ∀ {a b}, R a b → R (flip a) (flip b))
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (deg : ∀ v, G.degree v ≤ 3)
    (project : ∀ {a b}, R a b → G.Adj a.1 b.1) (connected : G.Connected)
    (large : 4 < Fintype.card V) (existsRing : Nonempty (Ring R)) :
    ∃ C : Ring R, ∀ u v : Chord C, u.i=v.i ∧ u.j=v.j := by
  classical
  obtain ⟨B⟩ := existsRing
  have occurs : ∃ n : ℕ, ∃ C : Ring R, C.length = n := ⟨B.length,B,rfl⟩
  obtain ⟨C,hC⟩ := Nat.find_spec occurs
  refine ⟨C,unique_chord (R := R) sym mirror G deg project
    (no_four_clique G deg connected large) C ?_⟩
  intro B
  rw [hC]
  exact Nat.find_min' occurs ⟨B,rfl⟩

private structure Trace {V : Type} (R : V × Bool → V × Bool → Prop) where
  last : ℕ
  point : ℕ → V × Bool
  distinct : ∀ i j, i ≤ last → j ≤ last → (point i).1 = (point j).1 → i = j
  step : ∀ i < last, R (point i) (point (i+1))

private lemma trace_bound {V : Type} [Fintype V] {R : V × Bool → V × Bool → Prop}
    (P : Trace R) : P.last+1 ≤ Fintype.card V := by
  have h := Fintype.card_le_of_injective (fun i : Fin (P.last+1) ↦ (P.point i).1) (by
    intro i j eq
    exact Fin.ext (P.distinct i j (by omega) (by omega) eq))
  simpa using h

private lemma trace_extension {V : Type} {R : V × Bool → V × Bool → Prop}
    (P : Trace R) (z : V × Bool) (e : R (P.point P.last) z)
    (fresh : ∀ i ≤ P.last, (P.point i).1 ≠ z.1) : ∃ Q : Trace R, Q.last = P.last+1 := by
  let f := fun i ↦ if i ≤ P.last then P.point i else z
  refine ⟨⟨P.last+1,f,?_,?_⟩,rfl⟩
  · intro i j hi hj eq
    dsimp only [f] at eq
    split_ifs at eq with a b b
    · exact P.distinct i j a b eq
    · exact (fresh i a eq).elim
    · exact (fresh j b eq.symm).elim
    · omega
  · intro i hi
    by_cases h : i = P.last
    · subst i
      simpa [f] using e
    · simpa [f,show i ≤ P.last by omega,show i+1 ≤ P.last by omega] using P.step i (by omega)

private lemma arc_with_apex {V : Type} {R : V × Bool → V × Bool → Prop}
    (P : Trace R) {i j : ℕ} (hij : i < j) (hj : j ≤ P.last) (z : V × Bool)
    (e₁ : R (P.point j) z) (e₂ : R z (P.point i))
    (fresh : ∀ a, i ≤ a → a ≤ j → (P.point a).1 ≠ z.1) : Nonempty (Ring R) := by
  let f := fun a ↦ if a ≤ j-i then P.point (i+a) else z
  refine ⟨⟨j-i+2, by omega, f, ?_, ?_⟩⟩
  · intro a b ha hb eq
    dsimp only [f] at eq
    split_ifs at eq with h g g
    · have h' := P.distinct (i+a) (i+b) (by omega) (by omega) eq
      omega
    · exact (fresh _ (by omega) (by omega) eq).elim
    · exact (fresh _ (by omega) (by omega) eq.symm).elim
    · omega
  · intro a ha
    by_cases h : a < j-i
    · simpa [f,nextIndex,show a ≤ j-i by omega,show a+1<j-i+2 by omega,
        show a+1≤j-i by omega, Nat.add_assoc] using P.step (i+a) (by omega)
    by_cases he : a=j-i
    · subst a
      simpa [f,nextIndex,show i+(j-i)=j by omega] using e₁
    · simpa [f,nextIndex,show ¬ a+1<j-i+2 by omega,show ¬ a≤j-i by omega] using e₂

private lemma ring_exists {V : Type} {R : V × Bool → V × Bool → Prop}
    (sym : ∀ {a b}, R a b → R b a) (mirror : ∀ {a b}, R a b → R (flip a) (flip b))
    (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (deg : ∀ v, 3 ≤ G.degree v)
    (liftEdge : ∀ (x : V × Bool) (y : V), G.Adj x.1 y → ∃ b, R x (y,b)) :
    Nonempty (Ring R) := by
  classical
  let occurs := fun n ↦ ∃ P : Trace R, P.last = n
  have initial : occurs 0 := ⟨⟨0,fun _ ↦ (Classical.arbitrary V,false),by omega,by omega⟩,rfl⟩
  obtain ⟨P,hP⟩ := Nat.findGreatest_spec (P := occurs) (Nat.zero_le (Fintype.card V)) initial
  have maximal (Q : Trace R) : Q.last ≤ P.last := by
    rw [hP]
    exact Nat.le_findGreatest (by have := trace_bound Q; omega) ⟨Q,rfl⟩
  let last := P.point P.last
  have seen (v : V) (e : G.Adj last.1 v) : ∃ i ≤ P.last, (P.point i).1 = v := by
    by_contra! hn
    obtain ⟨b,hb⟩ := liftEdge last v e
    obtain ⟨Q,hQ⟩ := trace_extension P (v,b) hb hn
    have := maximal Q
    omega
  let S := (G.neighborFinset last.1).erase (P.point (P.last-1)).1
  have many : 1 < S.card := by
    have h := deg last.1
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
    dsimp only [S]
    by_cases hq : (P.point (P.last-1)).1 ∈ G.neighborFinset last.1
    · rw [Finset.card_erase_of_mem hq]; omega
    · rw [Finset.erase_eq_of_notMem hq]; omega
  have locate {v : V} (hv : v ∈ S) :
      ∃ i, i+1<P.last ∧ (P.point i).1=v ∧
        (R last (P.point i) ∨ R last (flip (P.point i))) := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hv
    have adj := (G.mem_neighborFinset _ _).mp mem
    obtain ⟨i,hi,eq⟩ := seen v adj
    have neLast : i ≠ P.last := by rintro rfl; exact adj.ne eq
    have nePrior : i ≠ P.last-1 := by rintro rfl; exact ne eq.symm
    obtain ⟨b,hb⟩ := liftEdge last _ adj
    refine ⟨i,by omega,eq,?_⟩
    have same : (v,b) = P.point i ∨ (v,b) = flip (P.point i) := by
      cases h : P.point i with
      | mk x c =>
        simp [h] at eq
        subst x
        cases c <;> cases b <;> simp [flip]
    rcases same with h | h <;> rw [h] at hb
    · exact Or.inl hb
    · exact Or.inr hb
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp many
  obtain ⟨i,hi,ei,ai⟩ := locate ha
  obtain ⟨j,hj,ej,aj⟩ := locate hb
  have ne : i ≠ j := fun e ↦ ab (ei.symm.trans ((congrArg (fun u ↦ (P.point u).1) e).trans ej))
  have good {k : ℕ} (hk : k+1<P.last) (g : R last (P.point k)) : Nonempty (Ring R) := by
    refine arc_with_apex P (i := k) (j := P.last-1) (by omega) (by omega) last ?_ g ?_
    · have h := P.step (P.last-1) (by omega)
      simpa only [show P.last-1+1=P.last by omega] using h
    · intro n hkn hn eq
      have h := P.distinct n P.last (by omega) (by omega) eq
      omega
  rcases ai with g | g
  · exact good hi g
  rcases aj with f | f
  · exact good hj f
  have bad {a b : ℕ} (hab : a<b) (hbl : b<P.last) (x : R last (flip (P.point a)))
      (y : R last (flip (P.point b))) : Nonempty (Ring R) := by
    apply arc_with_apex P hab (by omega) (flip last)
    · simpa only [flip_flip] using sym (mirror y)
    · simpa only [flip_flip] using mirror x
    · intro n hna hnb eq
      have h := P.distinct n P.last (by omega) (by omega) eq
      omega
  by_cases less : i<j
  · exact bad less (by omega) g f
  · exact bad (a := j) (b := i) (by omega) (by omega) f g

/-- Any signed double cover of a finite connected cubic graph on more than four
vertices admits a cycle with injective projection and at most one projected chord. -/
private lemma thin_ring {V : Type} {R : V × Bool → V × Bool → Prop}
    (sym : ∀ {a b}, R a b → R b a) (mirror : ∀ {a b}, R a b → R (flip a) (flip b))
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (deg : ∀ v, G.degree v = 3)
    (project : ∀ {a b}, R a b → G.Adj a.1 b.1)
    (liftEdge : ∀ (x : V × Bool) (y : V), G.Adj x.1 y → ∃ b, R x (y,b))
    (connected : G.Connected) (large : 4 < Fintype.card V) :
    ∃ C : Ring R, ∀ u v : Chord C, u.i=v.i ∧ u.j=v.j := by
  let _ : Nonempty V := connected.nonempty
  exact thin_ring_of_ring (R := R) sym mirror G (fun v ↦ (deg v).le) project connected large
    (ring_exists (R := R) sym mirror G (fun v ↦ (deg v).ge) liftEdge)

end SignedHexagonBase
namespace HexagonAssembly
open scoped Classical

private noncomputable def normHex {V : Type} {G : SimpleGraph V} (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) (s : Tags G) : Hex G :=
  (normalize μ (reprHex s) (alt _)).choose

private lemma normRange {V : Type} {G : SimpleGraph V} (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) (s : Tags G) :
    Set.range (normHex μ alt s) = Set.range (reprHex s) :=
  (normalize μ (reprHex s) (alt _)).choose_spec.1

private lemma normMate {V : Type} {G : SimpleGraph V} (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) (s : Tags G) :
    ∀ i, μ (normHex μ alt s (leftPort i)) = normHex μ alt s (rightPort i) :=
  (normalize μ (reprHex s) (alt _)).choose_spec.2

private lemma normMem {V : Type} {G : SimpleGraph V} (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) (s : Tags G) (i : Fin 6) :
    normHex μ alt s i ∈ s.val :=
  (mem_repr s _).mpr (normRange μ alt s ▸ Set.mem_range_self i)

private noncomputable def blockColor {V : Type} {G : SimpleGraph V} (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) (s : Tags G) (v : V) : Bool :=
  decide (∃ i : Fin 3, normHex μ alt s (rightPort i)=v)

private lemma color_left {V : Type} {G : SimpleGraph V} (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) (s : Tags G) (j : Fin 3) :
    blockColor μ alt s (normHex μ alt s (leftPort j)) = false := by
  simp only [blockColor,decide_eq_false_iff_not]
  rintro ⟨i,h⟩
  have e := congrArg Fin.val ((normHex μ alt s).injective h)
  dsimp [rightPort,leftPort] at e
  omega

private lemma color_right {V : Type} {G : SimpleGraph V} (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) (s : Tags G) (j : Fin 3) :
    blockColor μ alt s (normHex μ alt s (rightPort j)) = true :=
  decide_eq_true ⟨j,rfl⟩

private lemma color_mate {V : Type} {G : SimpleGraph V} (μ : V → V) (hin : ∀ x, μ (μ x)=x)
    (alt : ∀ c : Hex G, Alternate μ c) (s : Tags G) {v : V} (hv : v ∈ s.val) :
    blockColor μ alt s (μ v) = !blockColor μ alt s v := by
  have r : v ∈ Set.range (normHex μ alt s) := (normRange μ alt s) ▸ (mem_repr s v).mp hv
  obtain ⟨i,rfl⟩ := r
  have left (j : Fin 3) : blockColor μ alt s (μ (normHex μ alt s (leftPort j))) =
      !blockColor μ alt s (normHex μ alt s (leftPort j)) := by
    simp only [normMate μ alt s,color_left,color_right,Bool.not_false]
  have right (j : Fin 3) : blockColor μ alt s (μ (normHex μ alt s (rightPort j))) =
      !blockColor μ alt s (normHex μ alt s (rightPort j)) := by
    rw [← normMate μ alt s,hin,color_left,normMate μ alt s,color_right]
    rfl
  fin_cases i <;> first | exact left 0 | exact right 0 | exact left 1 | exact right 1 | exact left 2 | exact right 2

private def signedBase {V W : Type} (G : SimpleGraph V) (L : V → W) (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) (s t : Tags G × Bool) : Prop :=
  (actualBase G L).Adj s.1 t.1 ∧ ∀ v, v ∈ s.1.val → v ∈ t.1.val →
    (blockColor μ alt s.1 v ^^ s.2) = (blockColor μ alt t.1 v ^^ t.2)

private lemma signed_symm {V W : Type} {G : SimpleGraph V} (L : V → W) (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) {s t : Tags G × Bool}
    (h : signedBase G L μ alt s t) : signedBase G L μ alt t s :=
  ⟨h.1.symm,fun v hv hw ↦ (h.2 v hw hv).symm⟩

private lemma signed_mirror {V W : Type} {G : SimpleGraph V} (L : V → W) (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) {s t : Tags G × Bool}
    (h : signedBase G L μ alt s t) :
    signedBase G L μ alt (SignedHexagonBase.flip s) (SignedHexagonBase.flip t) := by
  refine ⟨h.1,?_⟩
  intro v hv hw
  have e := h.2 v hv hw
  change (blockColor μ alt s.1 v ^^ !s.2) = (blockColor μ alt t.1 v ^^ !t.2)
  simpa only [Bool.xor_not] using congrArg Bool.not e

private lemma signed_lift {V W : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v = 3) (path : PathUnique G) (μ : V → V) (hin : ∀ v, μ (μ v)=v)
    (L : V → W) (pair : ∀ x, L (μ x)=L x) (fib : ∀ x y, L x=L y → x=y ∨ x=μ y)
    (alt : ∀ c : Hex G, Alternate μ c) (collar : ∀ c : Hex G, Collar c)
    (s : Tags G × Bool) (t : Tags G) (e : (actualBase G L).Adj s.1 t) :
    ∃ b, signedBase G L μ alt s (t,b) := by
  obtain ⟨w,ws,wt⟩ := e.2
  obtain ⟨x,xs,lab⟩ := Finset.mem_image.mp ws
  have xt : x ∈ t.val := (tag_fiber μ hin L fib alt x t).mp (lab ▸ wt)
  have equiv (a p c : Bool) : ∃ q, (a ^^ p) = (c ^^ q) := by
    cases a <;> cases p <;> cases c <;> decide
  obtain ⟨q,hq⟩ := equiv (blockColor μ alt s.1 x) s.2 (blockColor μ alt t x)
  refine ⟨q,e,?_⟩
  intro y ys yt
  have eq : L y = L x := tag_single_label deg path μ hin L pair fib alt collar _ _ e.1 _
    (Finset.mem_image.mpr ⟨y,ys,rfl⟩) (Finset.mem_image.mpr ⟨y,yt,rfl⟩) _
    (Finset.mem_image.mpr ⟨x,xs,rfl⟩) (Finset.mem_image.mpr ⟨x,xt,rfl⟩)
  rcases fib _ _ eq with rfl|rfl
  · exact hq
  · change (blockColor μ alt s.1 (μ x) ^^ s.2) = (blockColor μ alt t (μ x) ^^ q)
    rw [color_mate μ hin alt _ xs,color_mate μ hin alt _ xt,Bool.not_xor,Bool.not_xor,hq]

private noncomputable def sectorLab {V W : Type} {G : SimpleGraph V} (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) (L : V → W) (s : Tags G) (j : Fin 3) : W :=
  L (normHex μ alt s (leftPort j))

private lemma sector_injective {V W : Type} {G : SimpleGraph V} (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) (L : V → W)
    (fib : ∀ x y, L x=L y → x=y ∨ x=μ y) (s : Tags G) : Function.Injective (sectorLab μ alt L s) := by
  intro a b eq
  rcases fib _ _ eq with h|h
  · have e := congrArg Fin.val ((normHex μ alt s).injective h)
    dsimp [leftPort] at e
    exact Fin.ext (by omega)
  · rw [normMate μ alt s b] at h
    have e := congrArg Fin.val ((normHex μ alt s).injective h)
    dsimp [leftPort,rightPort] at e
    omega

private lemma sector_range {V W : Type} {G : SimpleGraph V} (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) (L : V → W) (pair : ∀ x, L (μ x)=L x)
    (s : Tags G) (w : W) : w ∈ Set.range (sectorLab μ alt L s) ↔ w ∈ faceLabels L s := by
  constructor
  · rintro ⟨j,rfl⟩
    exact Finset.mem_image.mpr ⟨_,normMem μ alt s _,rfl⟩
  · intro h
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp h
    obtain ⟨i,hi⟩ := (normRange μ alt s) ▸ (mem_repr s x).mp hx
    exact ⟨sector i,(label_sectors μ L pair _ (normMate μ alt s) i).symm.trans
      ((congrArg L hi).trans eq)⟩

private lemma get_signed_ring {V W : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (connected : G.Connected) (deg : ∀ v, G.degree v=3) (path : PathUnique G)
    (μ : V → V) (hm : ∀ v, G.Adj v (μ v)) (hin : ∀ v, μ (μ v)=v)
    (L : V → W) (pair : ∀ x, L (μ x)=L x) (fib : ∀ x y, L x=L y → x=y ∨ x=μ y)
    (alt : ∀ c : Hex G, Alternate μ c) (collar : ∀ c : Hex G, Collar c)
    (two : DoubleAt G) (large : 18 ≤ Fintype.card V) :
    ∃ C : SignedHexagonBase.Ring (signedBase G L μ alt),
      ∀ u v : SignedHexagonBase.Chord C, u.i=v.i ∧ u.j=v.j := by
  classical
  obtain ⟨degree,conn,size⟩ :=
    base_from_double connected deg path μ hm hin L pair fib alt collar two large
  exact SignedHexagonBase.thin_ring (R := signedBase G L μ alt) (signed_symm L μ alt)
    (signed_mirror L μ alt) (actualBase G L) degree (fun h ↦ h.1)
    (signed_lift deg path μ hin L pair fib alt collar) conn size

end HexagonAssembly

namespace SignedHexagonBase
private theorem normalized_ring_of_chords {V : Type} {R : V × Bool → V × Bool → Prop}
    (G : SimpleGraph V) (liftEdge : ∀ (x : V × Bool) (y : V), G.Adj x.1 y → ∃ b, R x (y,b))
    (C : Ring R) (unique : ∀ u v : Chord C, u.i=v.i ∧ u.j=v.j) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ p : Fin (n+1) → V × Bool,
      Function.Injective (fun i ↦ (p i).1) ∧ (∀ i, R (p i) (p (i+1))) ∧
      ∀ i j, G.Adj (p i).1 (p j).1 → i+1=j ∨ j+1=i ∨ i=0 ∨ j=0 := by
  classical
  have length := C.three
  cases size : C.length with
  | zero => omega
  | succ n =>
    have valNext (i : Fin (n+1)) : (i+1).val = nextIndex C.length i.val := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n+1 by omega),size]
      unfold nextIndex
      split
      · next h => exact Nat.mod_eq_of_lt h
      · next h => rw [show i.val+1=n+1 by have := i.isLt; omega,Nat.mod_self]
    have center : ∃ s : Fin (n+1), ∀ u : Chord C, u.i=s.val := by
      by_cases h : Nonempty (Chord C)
      · let v := h.some
        have hj := v.bound
        have hi := v.gap
        exact ⟨⟨v.i,by omega⟩,fun u ↦ (unique u v).1⟩
      · exact ⟨0,fun u ↦ False.elim (h ⟨u⟩)⟩
    obtain ⟨s,all⟩ := center
    let q (i : Fin (n+1)) := C.point i.val
    have projectInj : Function.Injective (fun i ↦ (q i).1) := by
      intro i j e
      exact Fin.ext (C.distinct _ _ (by rw [size]; exact i.isLt) (by rw [size]; exact j.isLt) e)
    have signed (i : Fin (n+1)) : R (q i) (q (i+1)) := by
      simpa only [q,valNext] using C.step i.val (by rw [size]; exact i.isLt)
    have sorted (i j : Fin (n+1)) (less : i.val < j.val)
        (h : G.Adj (q i).1 (q j).1) (f : i+1 ≠ j) (b : j+1 ≠ i) : i=s := by
      have f' : nextIndex C.length i.val ≠ j.val := by
        intro eq
        exact f (Fin.ext ((valNext i).trans eq))
      have b' : nextIndex C.length j.val ≠ i.val := by
        intro eq
        exact b (Fin.ext ((valNext j).trans eq))
      have hi := i.isLt
      have hj := j.isLt
      unfold nextIndex at f' b'
      have gap : i.val+2 ≤ j.val := by split_ifs at f' <;> omega
      have outer : 2 ≤ C.length-j.val+i.val := by split_ifs at b' <;> omega
      obtain ⟨w,edge⟩ := liftEdge (q i) (q j).1 h
      have dich : ((q j).1,w) = q j ∨ ((q j).1,w) = flip (q j) := by
        cases eq : q j with
        | mk x v => cases w <;> cases v <;> simp [flip]
      have link : R (C.point i.val) (C.point j.val) ∨ R (C.point i.val) (flip (C.point j.val)) := by
        rcases dich with e | e <;> rw [e] at edge
        · exact Or.inl edge
        · exact Or.inr edge
      exact Fin.ext (all ⟨i.val,j.val,gap,outer,(by rw [size]; exact j.isLt),link⟩)
    have chord (i j : Fin (n+1)) (h : G.Adj (q i).1 (q j).1) :
        i+1=j ∨ j+1=i ∨ i=s ∨ j=s := by
      by_cases f : i+1=j
      · exact Or.inl f
      by_cases b : j+1=i
      · exact Or.inr (Or.inl b)
      have ne : i.val ≠ j.val := by
        intro e
        exact h.ne (congrArg (fun k ↦ (q k).1) (Fin.ext e))
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact Or.inr (Or.inr (Or.inl (sorted i j lt h f b)))
      · exact Or.inr (Or.inr (Or.inr (sorted j i lt h.symm b f)))
    refine ⟨n,by omega,fun i ↦ q (i+s),fun i j e ↦ add_right_cancel (projectInj e),?_,?_⟩
    · intro i
      simpa only [add_right_comm i s 1] using signed (i+s)
    · intro i j edge
      rcases chord (i+s) (j+s) edge with h | h | h | h
      · exact Or.inl (add_right_cancel ((add_right_comm i s 1).symm.trans h))
      · exact Or.inr (Or.inl (add_right_cancel ((add_right_comm j s 1).symm.trans h)))
      · exact Or.inr (Or.inr (Or.inl (add_right_cancel (h.trans (zero_add s).symm))))
      · exact Or.inr (Or.inr (Or.inr (add_right_cancel (h.trans (zero_add s).symm))))

end SignedHexagonBase

namespace HexagonAssembly

private def railOther (i j : Fin 3) := -i-j
private def railMate (x : Fin 6) := if x.val % 2 = 0 then x+1 else x-1

private def railFront (i j : Fin 3) (long : Bool) : Fin 6 :=
  if (decide (j = i+1)) != long then rightPort i else leftPort i

private def railBack (i j : Fin 3) (long : Bool) : Fin 6 :=
  if (decide (j = i+1)) != long then leftPort j else rightPort j

private def railList (i j : Fin 3) (long : Bool) : List (Fin 6) :=
  let a := railFront i j long
  let b := railBack i j long
  let k := railOther i j
  if !long then [a,b] else
    if j=i+1 then [a,rightPort k,leftPort k,b]
    else [a,leftPort k,rightPort k,b]


private lemma railTable : ∀ (i j : Fin 3) (long : Bool), i ≠ j →
    let l := railList i j long
    let a := railFront i j long
    let b := railBack i j long
    l.head? = some a ∧ l.getLast? = some b ∧ l.length = (if long then 4 else 2) ∧
    l.IsChain (cycleGraph 6).Adj ∧ l.Nodup ∧ sector a = i ∧ sector b = j ∧
    railMate a = railFront i j (!long) ∧ railMate b = railBack i j (!long) ∧
    a.val%2 ≠ b.val%2 ∧
    ∀ v, v ∈ l ↔ v = a ∨ v = b ∨ (long = true ∧ sector v = railOther i j) := by decide

private lemma railMateMap {V : Type} {G : SimpleGraph V} (c : Hex G) (μ : V → V)
    (inv : ∀ v, μ (μ v) = v) (norm : ∀ i, μ (c (leftPort i)) = c (rightPort i)) (x : Fin 6) :
    μ (c x) = c (railMate x) := by
  have rev (i : Fin 3) : μ (c (rightPort i)) = c (leftPort i) := by rw [← norm, inv]
  fin_cases x <;> first | exact norm 0 | exact norm 1 | exact norm 2
                         | exact rev 0 | exact rev 1 | exact rev 2

private lemma railEndpoints {V : Type} {G : SimpleGraph V} (c : Hex G) (μ : V → V)
    (inv : ∀ v, μ (μ v) = v) (norm : ∀ i, μ (c (leftPort i)) = c (rightPort i))
    {i j : Fin 3} (ne : i ≠ j) (long : Bool) :
    μ (c (railFront i j long)) = c (railFront i j (!long)) ∧
    μ (c (railBack i j long)) = c (railBack i j (!long)) := by
  obtain ⟨_,_,_,_,_,_,_,front,back,_⟩ := railTable i j long ne
  exact ⟨(railMateMap c μ inv norm _).trans (congrArg c front),
    (railMateMap c μ inv norm _).trans (congrArg c back)⟩


private def railPiece (i j : Fin 3) (long across : Bool) : List (Fin 6) :=
  let p := railList i j long
  if across then p else p.dropLast

private def railExit (i j : Fin 3) (long across : Bool) : Fin 6 :=
  if across then railBack i j long
  else if long then
    if j=i+1 then leftPort (railOther i j) else rightPort (railOther i j)
  else railFront i j long

private lemma railPieceTable : ∀ (i j : Fin 3) (long across : Bool), i ≠ j →
    let l := railPiece i j long across
    let a := railFront i j long
    let b := railBack i j long
    let e := railExit i j long across
    l.head? = some a ∧ l.getLast? = some e ∧
      l.length = (if long then 3 else 1) + (if across then 1 else 0) ∧
      l.IsChain (cycleGraph 6).Adj ∧ l.Nodup ∧
      (across = true → e = b) ∧ (across = false → (cycleGraph 6).Adj e b) ∧
      ∀ v, v ∈ l ↔ v = a ∨ (across = true ∧ v = b) ∨
        (long = true ∧ sector v = railOther i j) := by
  intro i j long across h
  fin_cases i <;> fin_cases j <;> cases long <;> cases across <;> first | contradiction | decide

private def railUses (i j : Fin 3) (long across : Bool) (v : Fin 6) : Prop :=
  v = railFront i j long ∨ (across = true ∧ v = railBack i j long) ∨
    (long = true ∧ sector v = railOther i j)

private lemma bandFromRails {V : Type} {G : SimpleGraph V} {m : ℕ}
    (F : Fin (m+1) → Hex G) (u v : Fin (m+1) → Fin 3) (long across : Fin (m+1) → Bool)
    (different : ∀ i, u i ≠ v i)
    (next : ∀ i, let b := F i (railBack (u i) (v i) (long i))
                 let a := F (i+1) (railFront (u (i+1)) (v (i+1)) (long (i+1)))
                 (across i = true → G.Adj b a) ∧ (across i = false → b = a))
    (fresh : ∀ i j, i ≠ j → ∀ x y, railUses (u i) (v i) (long i) (across i) x →
      railUses (u j) (v j) (long j) (across j) y → F i x ≠ F j y)
    (n : ℕ) (big : 3 ≤ n)
    (size : ∑ i, ((if long i then 3 else 1) + (if across i then 1 else 0)) = n) :
    cycleGraph n ⊑ G := by
  let pieces i := (railPiece (u i) (v i) (long i) (across i)).map (F i)
  let a i := F i (railFront (u i) (v i) (long i))
  let e i := F i (railExit (u i) (v i) (long i) (across i))
  have table i := railPieceTable (u i) (v i) (long i) (across i) (different i)
  have sumLen : ∑ i, (pieces i).length = n := by
    simpa only [pieces, List.length_map, fun i ↦ (table i).2.2.1] using size
  rw [← sumLen]
  apply DisjointProof.ringOfPieces pieces a e
  · intro i
    simp only [pieces, a, List.head?_map, (table i).1, Option.map_some]
  · intro i
    simp only [pieces, e, List.getLast?_map, (table i).2.1, Option.map_some]
  · intro i
    exact List.isChain_map_of_isChain _ (fun _ _ h ↦ (F i).toHom.map_adj h) (table i).2.2.2.1
  · exact fun i ↦ (table i).2.2.2.2.1.map (F i).injective
  · intro i j ij
    apply List.disjoint_left.mpr
    intro x hi hj
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hi
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp hj
    exact fresh i j ij l k (((table i).2.2.2.2.2.2.2 _).mp hl)
      (((table j).2.2.2.2.2.2.2 _).mp hk) eq.symm
  · intro i
    obtain ⟨cross, stay⟩ := next i
    cases ha : across i
    · dsimp only [e, a]
      rw [← stay ha]
      exact (F i).toHom.map_adj ((table i).2.2.2.2.2.2.1 ha)
    · dsimp only [e]
      rw [(table i).2.2.2.2.2.1 ha]
      exact cross ha
  · omega

private lemma railUsageCases : ∀ (i j : Fin 3), i ≠ j → ∀ (long across : Bool) (x : Fin 6),
    railUses i j long across x →
      (sector x = i → x = railFront i j long) ∧
      (sector x = j → across = true ∧ x = railBack i j long) ∧
      (long = false → sector x = i ∨ sector x = j) := by
  unfold railUses
  decide

private lemma bandFromThinRails {V W : Type} {G : SimpleGraph V} {m : ℕ}
    (F : Fin (m+1) → Hex G) (u v : Fin (m+1) → Fin 3) (long across : Fin (m+1) → Bool)
    (different : ∀ i, u i ≠ v i)
    (L : V → W) (Q : Fin (m+1) → Fin 3 → W)
    (tag : ∀ i x, L (F i x) = Q i (sector x))
    (sharedAdjacent : ∀ i k l, Q i k = Q (i+1) l → k = v i ∧ l = u (i+1))
    (onlyNext : ∀ i j k, i ≠ j → Q i (v i) = Q j k → j = i+1)
    (nextLabel : ∀ i, Q i (v i) = Q (i+1) (u (i+1)))
    (thin : ∀ i j k l, i ≠ j → j ≠ i+1 → i ≠ j+1 → Q i k = Q j l →
      long i = false ∨ long j = false)
    (next : ∀ i, let b := F i (railBack (u i) (v i) (long i))
                 let a := F (i+1) (railFront (u (i+1)) (v (i+1)) (long (i+1)))
                 (across i = true → G.Adj b a) ∧ (across i = false → b = a))
    (n : ℕ) (big : 3 ≤ n)
    (size : ∑ i, ((if long i then 3 else 1) + (if across i then 1 else 0)) = n) :
    cycleGraph n ⊑ G := by
  let Use i x := railUses (u i) (v i) (long i) (across i) x
  have tags {i j : Fin (m+1)} {x y : Fin 6} (eq : F i x = F j y) :
      Q i (sector x) = Q j (sector y) :=
    (tag i x).symm.trans ((congrArg L eq).trans (tag j y))
  have adjacentCollision (i : Fin (m+1)) (x y : Fin 6)
      (hx : Use i x) (hy : Use (i+1) y) (eq : F i x = F (i+1) y) : False := by
    obtain ⟨xs, ys⟩ := sharedAdjacent i _ _ (tags eq)
    obtain ⟨cross, xb⟩ := (railUsageCases _ _ (different i) _ _ _ hx).2.1 xs
    have yf := (railUsageCases _ _ (different (i+1)) _ _ _ hy).1 ys
    rw [xb,yf] at eq
    exact ((next i).1 cross).ne eq
  have shortHits {i j : Fin (m+1)} {x y : Fin 6} (ij : i ≠ j)
      (hx : Use i x) (hl : long i = false) (eq : Q i (sector x) = Q j (sector y)) :
      j = i+1 ∨ i = j+1 := by
    rcases (railUsageCases _ _ (different i) _ _ _ hx).2.2 hl with xu | xv
    · rw [xu] at eq
      let p := i-1
      have pi : p+1=i := sub_add_cancel _ _
      by_cases jp : j=p
      · exact Or.inr (by rw [jp,pi])
      · have pre : Q p (v p) = Q i (u i) := by simpa only [pi] using nextLabel p
        have hit := onlyNext p j (sector y) (Ne.symm jp) (pre.trans eq)
        exact (ij (pi.symm.trans hit.symm)).elim
    · rw [xv] at eq
      exact Or.inl (onlyNext i j _ ij eq)
  apply bandFromRails F u v long across different next _ n big size
  intro i j ij x y hx hy eq
  by_cases f : j=i+1
  · subst j
    exact adjacentCollision i x y hx hy eq
  by_cases b : i=j+1
  · subst i
    exact adjacentCollision j y x hy hx eq.symm
  have rel := tags eq
  rcases thin i j _ _ ij f b rel with hs | hs
  · exact (shortHits ij hx hs rel).elim f b
  · exact (shortHits (Ne.symm ij) hy hs rel.symm).elim b f

end HexagonAssembly

namespace HexagonAssembly
private structure RingSectors {W : Type} {m : ℕ}
    (Q : Fin (m+1) → Fin 3 → W) where
  u : Fin (m+1) → Fin 3
  v : Fin (m+1) → Fin 3
  different : ∀ i, u i ≠ v i
  nextLabel : ∀ i, Q i (v i) = Q (i+1) (u (i+1))
  sharedAdjacent : ∀ i k l, Q i k = Q (i+1) l → k=v i ∧ l=u (i+1)
  onlyNext : ∀ i j k, i≠j → Q i (v i) = Q j k → j=i+1
  thin : ∀ i j k l, i≠j → j≠i+1 → i≠j+1 → Q i k = Q j l → i=0 ∨ j=0

private lemma makeRingSectors {V W : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v=3) (path : PathUnique G) (μ : V → V)
    (hm : ∀ x, G.Adj x (μ x)) (hin : ∀ x, μ (μ x)=x)
    (L : V → W) (pair : ∀ x, L (μ x)=L x) (fib : ∀ x y, L x=L y → x=y ∨ x=μ y)
    (alt : ∀ c : Hex G, Alternate μ c) (collar : ∀ c : Hex G, Collar c) (two : DoubleAt G)
    {m : ℕ} (len : 2 ≤ m) (p : Fin (m+1) → Tags G) (pinj : Function.Injective p)
    (edge : ∀ i, (actualBase G L).Adj (p i) (p (i+1)))
    (noChord : ∀ i j, (actualBase G L).Adj (p i) (p j) → i+1=j ∨ j+1=i ∨ i=0 ∨ j=0) :
    Nonempty (RingSectors (fun i ↦ sectorLab μ alt L (p i))) := by
  classical
  let Q (i : Fin (m+1)) := sectorLab μ alt L (p i)
  have mem (i : Fin (m+1)) (k : Fin 3) : Q i k ∈ faceLabels L (p i) :=
    (sector_range μ alt L pair (p i) _).mp (Set.mem_range_self k)
  have port (i : Fin (m+1)) : ∃ k l, Q i k = Q (i+1) l := by
    obtain ⟨w,ha,hb⟩ := (edge i).2
    obtain ⟨k,ea⟩ := (sector_range μ alt L pair (p i) w).mpr ha
    obtain ⟨l,eb⟩ := (sector_range μ alt L pair (p (i+1)) w).mpr hb
    exact ⟨k,l,ea.trans eb.symm⟩
  choose v w hw using port
  let u (i : Fin (m+1)) := w (i-1)
  have nextLabel (i : Fin (m+1)) : Q i (v i) = Q (i+1) (u (i+1)) := by
    simpa [u] using hw i
  have whole := tag_fiber μ hin L fib alt
  have one := tag_single_label deg path μ hin L pair fib alt collar
  have data := supports_at deg μ hm L pair fib whole one two
  have onlyNext (i j : Fin (m+1)) (k : Fin 3) (ne : i≠j) (eq : Q i (v i)=Q j k) : j=i+1 := by
    let x := normHex μ alt (p i) (leftPort (v i))
    have xs := normMem μ alt (p i) (leftPort (v i))
    have xt : x ∈ (p (i+1)).val :=
      (whole x _).mp (by change Q i (v i) ∈ _; rw [nextLabel]; exact mem _ _)
    have xj : x ∈ (p j).val := (whole x _).mp (by change Q i (v i) ∈ _; rw [eq]; exact mem _ _)
    obtain ⟨a,b,ab,xa,xb,cases',_⟩ := data x
    have h1 := (cases' _).mp xs
    have h2 := (cases' _).mp xt
    have h3 := (cases' _).mp xj
    apply pinj
    have hs := (edge i).1
    have hn := pinj.ne ne
    grind
  have diff (i : Fin (m+1)) : u i ≠ v i := by
    intro eq
    let j := i-1
    have ji : j+1=i := sub_add_cancel _ _
    have lab := nextLabel j
    rw [ji,eq] at lab
    have ni : i ≠ j := by rintro e; exact (edge j).ne (congrArg p (e.symm.trans ji.symm))
    have clash := onlyNext i j (v j) ni lab.symm
    have h1 : (1 : Fin (m+1)).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    have hx : (1 : Fin (m+1))+1=0 := by
      apply add_left_cancel (a:=i)
      simpa [←add_assoc,←clash,ji]
    have e := congrArg Fin.val hx
    rw [Fin.val_add,h1,Nat.mod_eq_of_lt (by omega),Fin.val_zero] at e
    omega
  refine ⟨⟨u,v,diff,nextLabel,?_,onlyNext,?_⟩⟩
  · intro i k l eq
    change Q i k = Q (i+1) l at eq
    have shared := one _ _ (edge i).1 (Q i k) (mem i k) (by rw [eq]; exact mem _ _)
      (Q i (v i)) (mem i (v i)) (by rw [nextLabel]; exact mem _ _)
    exact ⟨sector_injective μ alt L fib _ shared,
      sector_injective μ alt L fib _ (eq.symm.trans (shared.trans (nextLabel i)))⟩
  · intro i j k l ne hsucc hprev eq
    change Q i k = Q j l at eq
    have adj : (actualBase G L).Adj (p i) (p j) :=
      ⟨pinj.ne ne,Q i k,mem i k,by rw [eq]; exact mem _ _⟩
    exact ((noChord i j adj).resolve_left (Ne.symm hsucc)).resolve_left (Ne.symm hprev)

private theorem ringTagEq {V W : Type} {G : SimpleGraph V} (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) (L : V → W) (pair : ∀ x, L (μ x)=L x)
    {m : ℕ} (p : Fin (m+1) → Tags G) (i : Fin (m+1)) (x : Fin 6) :
    L (normHex μ alt (p i) x) = sectorLab μ alt L (p i) (sector x) :=
  label_sectors μ L pair _ (normMate μ alt (p i)) x

end HexagonAssembly


namespace HexagonBand

private def gain (t : ℕ → ℕ) (i j : ℕ) : ℕ := j - i + 1 - t i - t j

private lemma change_between {t : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j) (h : t i ≠ t j) :
    ∃ k, i ≤ k ∧ k < j ∧ t k ≠ t (k + 1) := by
  by_contra! hall
  apply h
  clear h
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    exact (ih (fun k hk hkj ↦ hall k hk (by omega))).trans (hall j hj (by omega))

private lemma band_interval {m q A : ℕ} (t : ℕ → ℕ) (ht : ∀ i < m, t i ≤ 1)
    (P : ℕ → Prop)
    (one : ∀ i j, i < j → j < m → P (A + 2 * gain t i j))
    (two : ∀ i j k l, i < j → j < k → k < l → l < m →
      P (A + 2 * (gain t i j + gain t k l)))
    (lo : 2 ≤ q) (hi : q + 2 ≤ m) : P (A + 2 * q) := by
  have single {i j : ℕ} (hij : i < j) (hjm : j < m)
      (e : j - i + 1 - t i - t j = q) : P (A + 2 * q) := by
    simpa only [gain, e] using one i j hij hjm
  have z := ht 0 (by omega)
  have a := ht 1 (by omega)
  have b := ht q (by omega)
  have c := ht (q + 1) (by omega)
  by_cases h₀ : t 0 = t q
  · by_cases h₁ : t 1 = t (q + 1)
    · by_cases h : t 0 = t 1
      · by_cases hz : t 0 = 0
        · apply single (i := 1) (j := q) (by omega) (by omega)
          omega
        · apply single (i := 0) (j := q + 1) (by omega) (by omega)
          omega
      · obtain ⟨k,hk,he,hk'⟩ := change_between (i := 1) (j := q)
          (by omega) (by omega : t 1 ≠ t q)
        have u := ht k (by omega)
        have v := ht (k+1) (by omega)
        convert two 0 k (k+1) (q+1) (by omega) (by omega) (by omega) (by omega) using 1
        unfold gain
        omega
    · apply single (i := 1) (j := q + 1) (by omega) (by omega)
      omega
  · apply single (i := 0) (j := q) (by omega) (by omega)
    omega

private lemma dyadic_ceiling (A : ℕ) (hA : 3 ≤ A) :
    ∃ k, 2 ≤ k ∧ A ≤ 2 ^ k ∧ 2 ^ k < 2 * A := by
  let k := Nat.clog 2 A
  have top : A ≤ 2 ^ k := Nat.le_pow_clog (by decide) A
  have bot : 2 ≤ k := by
    by_contra! h
    have h' : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have small : 2 ^ k.pred < A := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have e : k = k.pred + 1 := (Nat.succ_pred_eq_of_pos (by omega)).symm
  refine ⟨k, bot, top, ?_⟩
  conv_lhs => rw [e, pow_succ]
  omega

/-- The all-short winding and the windings with at most two nonadjacent intervals
of long sides suffice. Index zero is excluded from those intervals. Each interval
is of the form (i,j] with 0 ≤ i < j < m. -/
private lemma band_dyadic {m A : ℕ} (t : ℕ → ℕ) (hm : 3 ≤ m)
    (ht : ∀ i < m, t i ≤ 1) (size : A = m + ∑ i ∈ Finset.range m, t i)
    (parity : Even A) (P : ℕ → Prop) (base : P A)
    (one : ∀ i j, i < j → j < m → P (A + 2 * gain t i j))
    (two : ∀ i j k l, i < j → j < k → k < l → l < m →
      P (A + 2 * (gain t i j + gain t k l))) :
    ∃ k, 2 ≤ k ∧ P (2 ^ k) := by
  have tot : ∑ i ∈ Finset.range m, t i ≤ m := by
    calc
      _ ≤ ∑ _i ∈ Finset.range m, 1 := Finset.sum_le_sum fun i hi ↦ ht i (Finset.mem_range.mp hi)
      _ = m := by simp
  obtain ⟨k, hk, hlow, hupp⟩ := dyadic_ceiling A (by omega)
  have kform : k = k - 2 + 2 := by omega
  have h4 : 4 ∣ 2 ^ k := ⟨2 ^ (k-2), by
    conv_lhs => rw [kform, pow_add]
    exact Nat.mul_comm _ _⟩
  obtain ⟨w, hw⟩ := h4
  obtain ⟨x, hx⟩ := parity
  let q := (2 ^ k - A) / 2
  have hq : 2 ^ k = A + 2 * q := by dsimp [q]; omega
  have hqm : q + 2 ≤ m := by omega
  by_cases h0 : q = 0
  · exact ⟨k,hk,by simpa [hq,h0] using base⟩
  by_cases h1 : q = 1
  · have step : 2 ^ k = A + 2 := by omega
    by_cases hc : ∀ i < m, t i = t 0
    · by_cases hz : t 0 = 0
      · have Az : A = m := by
          rw [size, Finset.sum_eq_zero (fun i hi ↦ (hc i (Finset.mem_range.mp hi)).trans hz)]
          omega
        have large : 6 ≤ m := by
          by_contra! small
          interval_cases m <;> omega
        let r := m / 2 + 1
        have hr : 0 < r := by dsimp [r]; omega
        have hrm : r < m := by dsimp [r]; omega
        refine ⟨k+1, by omega, ?_⟩
        have h := one 0 r hr hrm
        convert h using 1
        rw [pow_succ]
        dsimp [gain, r]
        rw [hc _ hrm, hz]
        omega
      · have h2 := hc 2 (by omega)
        have b := ht 0 (by omega)
        refine ⟨k, hk, ?_⟩
        convert one 0 2 (by decide) (by omega) using 1
        dsimp [gain]
        omega
    · push Not at hc
      obtain ⟨j,hj,hj'⟩ := hc
      obtain ⟨i,_,hi,hd⟩ := change_between (i := 0) (j := j) (Nat.zero_le _) (Ne.symm hj')
      have a := ht i (by omega)
      have b := ht (i+1) (by omega)
      refine ⟨k,hk,?_⟩
      convert one i (i+1) (by omega) (by omega) using 1
      dsimp [gain]
      omega
  · refine ⟨k,hk,?_⟩
    rw [hq]
    exact band_interval t ht P one two (by omega) hqm

private def ends (m : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range m).filter fun i ↦ ¬ (i ∈ S ↔ i + 1 ∈ S)

/-- The long track in hexagon i contributes three edges and the short track one.
At the common matching edge a change of tracks reverses the switch cost. -/
private def windingLength (m : ℕ) (t : ℕ → ℕ) (S : Finset ℕ) : ℕ :=
  m + 2 * S.card + ∑ i ∈ Finset.range m, if i ∈ ends m S then 1 - t i else t i

private lemma flip_sum {m : ℕ} (t : ℕ → ℕ) (ht : ∀ i < m, t i ≤ 1)
    (D : Finset ℕ) (hd : D ⊆ Finset.range m) :
    (∑ i ∈ Finset.range m, if i ∈ D then 1 - t i else t i) + 2 * (∑ i ∈ D, t i) =
    (∑ i ∈ Finset.range m, t i) + D.card := by
  have restr (f : ℕ → ℕ) : (∑ i ∈ Finset.range m, if i ∈ D then f i else 0) =
      ∑ i ∈ D, f i := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hd]
  have step : ∀ i ∈ Finset.range m,
      (if i ∈ D then 1 - t i else t i) + (if i ∈ D then 2 * t i else 0) =
      t i + (if i ∈ D then 1 else 0) := by
    intro i hi
    have h := ht i (Finset.mem_range.mp hi)
    split <;> omega
  have h := Finset.sum_congr rfl step
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, restr, restr] at h
  simpa [← Finset.mul_sum] using h

private lemma ends_one {i j m : ℕ} (h : i < j) (hm : j < m) :
    ends m (Finset.Ioc i j) = {i,j} := by
  ext x
  simp only [ends, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Finset.mem_insert,
    Finset.mem_singleton]
  omega

private lemma ends_two {i j k l m : ℕ} (h₁ : i < j) (h₂ : j < k)
    (h₃ : k < l) (h₄ : l < m) :
    ends m (Finset.Ioc i j ∪ Finset.Ioc k l) = {i,j,k,l} := by
  ext x
  simp only [ends, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma winding_dyadic {m : ℕ} (t : ℕ → ℕ) (hm : 3 ≤ m)
    (ht : ∀ i < m, t i ≤ 1) (parity : Even (m + ∑ i ∈ Finset.range m, t i)) :
    ∃ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i < m) ∧
      ∃ k, 2 ≤ k ∧ windingLength m t S = 2 ^ k := by
  let P := fun n : ℕ ↦ ∃ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i < m) ∧ windingLength m t S = n
  suffices res : ∃ k, 2 ≤ k ∧ P (2 ^ k) by
    obtain ⟨k,hk,S,hS,e⟩ := res
    exact ⟨S,hS,k,hk,e⟩
  apply band_dyadic t hm ht rfl parity P
  · refine ⟨∅,by simp,?_⟩
    simp [windingLength, ends]
  · intro i j hij hjm
    refine ⟨Finset.Ioc i j, ?_, ?_⟩
    · intro a ha
      have := Finset.mem_Ioc.mp ha
      omega
    · let D := ends m (Finset.Ioc i j)
      have e := flip_sum t ht D (Finset.filter_subset _ _)
      have card : D.card = 2 := by simp [D, ends_one hij hjm, ne_of_lt hij]
      have sm : (∑ a ∈ D, t a) = t i + t j := by simp [D, ends_one hij hjm, ne_of_lt hij]
      rw [card, sm] at e
      dsimp only [D] at e
      unfold windingLength gain
      rw [Nat.card_Ioc]
      have a := ht i (by omega)
      have b := ht j (by omega)
      omega
  · intro i j k l hij hjk hkl hlm
    refine ⟨Finset.Ioc i j ∪ Finset.Ioc k l, ?_, ?_⟩
    · intro a ha
      simp only [Finset.mem_union, Finset.mem_Ioc] at ha
      omega
    · let D := ends m (Finset.Ioc i j ∪ Finset.Ioc k l)
      have e := flip_sum t ht D (Finset.filter_subset _ _)
      have oi : i ≠ j := by omega
      have ik : i ≠ k := by omega
      have il : i ≠ l := by omega
      have jk : j ≠ k := by omega
      have jl : j ≠ l := by omega
      have kl : k ≠ l := by omega
      have card : D.card = 4 := by simp [D, ends_two hij hjk hkl hlm,oi,ik,il,jk,jl,kl]
      have sm : (∑ a ∈ D, t a) = t i + (t j + (t k + t l)) := by
        simp [D, ends_two hij hjk hkl hlm,oi,ik,il,jk,jl,kl]
      rw [card, sm] at e
      dsimp only [D] at e
      have dis : Disjoint (Finset.Ioc i j) (Finset.Ioc k l) := by
        apply Finset.disjoint_left.mpr
        simp only [Finset.mem_Ioc]
        omega
      unfold windingLength gain
      rw [Finset.card_union_of_disjoint dis, Nat.card_Ioc, Nat.card_Ioc]
      have a := ht i (by omega)
      have b := ht j (by omega)
      have c := ht k (by omega)
      have d := ht l (by omega)
      omega

end HexagonBand
namespace HexagonBand

open Fin.NatCast
private lemma advanceParity (A : ℕ → Bool) (m : ℕ) :
    (m + (∑ i ∈ Finset.range m, if A i = A (i+1) then 1 else 0) +
      (A 0).toNat + (A m).toNat) % 2 = 0 := by
  induction m with
  | zero => cases h : A 0 <;> simp [h]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    cases h : A m <;> cases h' : A (m+1) <;> simp only [h,h',Bool.toNat_true,
      Bool.toNat_false, Bool.true_eq_false, Bool.false_eq_true, if_true, if_false] at * <;> omega

private lemma cyclicSwitches {m : ℕ} (hm : 2 ≤ m) (a : Fin (m+1) → Bool) :
    ∃ long : Fin (m+1) → Bool, long 0 = false ∧ ∃ k, 2 ≤ k ∧
      (∑ i : Fin (m+1), ((if long i then 3 else 1) +
        (if (a i ^^ long i) = (a (i+1) ^^ long (i+1)) then 1 else 0) : ℕ)) = 2^k := by
  let A (i : ℕ) := a (i : Fin (m+1))
  let t (i : ℕ) : ℕ := if A i = A (i+1) then 1 else 0
  have he := advanceParity A (m+1)
  have wrap : A (m+1) = A 0 := by simp [A]
  rw [wrap] at he
  have par : Even (m+1 + ∑ i ∈ Finset.range (m+1), t i) := by
    apply Nat.even_iff.mpr
    dsimp only [t]
    omega
  obtain ⟨S,hs,k,hk,hpow⟩ := winding_dyadic t (by omega : 3 ≤ m+1)
    (fun i _ ↦ by dsimp only [t]; split <;> decide) par
  let b (i : ℕ) := decide (i ∈ S)
  let long (i : Fin (m+1)) := b i.val
  have h0 : 0 ∉ S := fun h ↦ Nat.lt_irrefl _ (hs 0 h).1
  have hm' : m+1 ∉ S := fun h ↦ Nat.lt_irrefl _ (hs _ h).2
  have val (i : ℕ) (hi : i < m+1) : long (i : Fin (m+1)) = b i := by
    simp [long, Fin.val_natCast, Nat.mod_eq_of_lt hi]
  have next (i : ℕ) (hi : i < m+1) : long ((i+1 : ℕ) : Fin (m+1)) = b (i+1) := by
    by_cases h : i+1 < m+1
    · exact val _ h
    · have eq : i+1=m+1 := by omega
      rw [eq]
      simp [long, b, hm', h0]
  refine ⟨long, by simp [long,b,h0], k,hk,?_⟩
  rw [← hpow]
  let f (i : ℕ) := ((if long (i : Fin (m+1)) then 3 else 1) +
    (if (A i ^^ long (i : Fin (m+1))) = (A (i+1) ^^ long ((i+1 : ℕ) : Fin (m+1)))
    then 1 else 0) : ℕ)
  have eqsum : (∑ i : Fin (m+1), ((if long i then 3 else 1) +
      (if (a i ^^ long i) = (a (i+1) ^^ long (i+1)) then 1 else 0) : ℕ)) =
      ∑ i ∈ Finset.range (m+1), f i := by
    rw [← Fin.sum_univ_eq_sum_range f]
    simp [f,A]
  rw [eqsum]
  have term (i : ℕ) (hi : i ∈ Finset.range (m+1)) : f i =
      (1 + (if i ∈ S then 2 else 0)) + (if i ∈ ends (m+1) S then 1-t i else t i) := by
    have hi' := Finset.mem_range.mp hi
    simp only [f,val i hi',next i hi',b,ends,Finset.mem_filter,hi,true_and,t]
    by_cases ha : i ∈ S <;> by_cases hb : i+1 ∈ S <;> cases hc : A i <;> cases hd : A (i+1) <;>
      simp [ha,hb,hc,hd]
  rw [Finset.sum_congr rfl term,Finset.sum_add_distrib,Finset.sum_add_distrib]
  have sub : S ⊆ Finset.range (m+1) := fun i hi ↦ Finset.mem_range.mpr (hs i hi).2
  simp [windingLength,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,
    Nat.mul_comm]
end HexagonBand
namespace HexagonAssembly

private def portBit (x : Fin 6) : Bool := decide (x.val % 2 = 1)

private lemma normalizedBit {V : Type} {G : SimpleGraph V} (μ : V → V)
    (alt : ∀ c : Hex G, Alternate μ c) (s : Tags G) (x : Fin 6) :
    blockColor μ alt s (normHex μ alt s x) = portBit x := by
  fin_cases x <;> first | exact color_left μ alt s 0 | exact color_right μ alt s 0
                         | exact color_left μ alt s 1 | exact color_right μ alt s 1
                         | exact color_left μ alt s 2 | exact color_right μ alt s 2

private lemma signedRails : ∀ (u v : Fin 3) (s b : Bool), u ≠ v →
    let a := portBit (railFront u v false) ^^ s
    (portBit (railFront u v b) ^^ s) = (a ^^ b) ∧
    (portBit (railBack u v b) ^^ s) = !(a ^^ b) := by decide

private lemma powerOnStrip {V W : Type} {G : SimpleGraph V} {m : ℕ} (hm : 2 ≤ m)
    (F : Fin (m+1) → Hex G) (u v : Fin (m+1) → Fin 3) (sgn : Fin (m+1) → Bool)
    (diff : ∀ i, u i ≠ v i)
    (μ : V → V) (hi : ∀ x, μ (μ x)=x) (hmate : ∀ x, G.Adj x (μ x))
    (norm : ∀ i j, μ (F i (leftPort j)) = F i (rightPort j))
    (L : V → W) (Q : Fin (m+1) → Fin 3 → W)
    (fib : ∀ x y, L x=L y → x=y ∨ x=μ y)
    (tag : ∀ i x, L (F i x)=Q i (sector x))
    (shared : ∀ i k l, Q i k=Q (i+1) l → k=v i ∧ l=u (i+1))
    (onlyNext : ∀ i j k, i ≠ j → Q i (v i)=Q j k → j=i+1)
    (nextLabel : ∀ i, Q i (v i)=Q (i+1) (u (i+1)))
    (thin : ∀ i j k l, i ≠ j → j ≠ i+1 → i ≠ j+1 → Q i k=Q j l → i=0 ∨ j=0)
    (coherent : ∀ i x y, F i x = F (i+1) y →
      (portBit x ^^ sgn i) = (portBit y ^^ sgn (i+1))) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  let a i := portBit (railFront (u i) (v i) false) ^^ sgn i
  obtain ⟨long,short0,k,hk,length⟩ := HexagonBand.cyclicSwitches hm a
  let z i := a i ^^ long i
  let across i := decide (z i = z (i+1))
  refine ⟨k,hk,bandFromThinRails F u v long across diff L Q tag shared onlyNext nextLabel ?_ ?_
    (2^k) (by have h : 2^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk; omega) ?_⟩
  · intro i j p q neq forward backward same
    rcases thin i j p q neq forward backward same with rfl | rfl
    · exact Or.inl short0
    · exact Or.inr short0
  · intro i
    let x := railBack (u i) (v i) (long i)
    let y := railFront (u (i+1)) (v (i+1)) (long (i+1))
    let y' := railFront (u (i+1)) (v (i+1)) (!(long (i+1)))
    have xb : (portBit x ^^ sgn i) = !(z i) :=
      (signedRails _ _ _ _ (diff i)).2
    have yf : (portBit y ^^ sgn (i+1)) = z (i+1) :=
      (signedRails _ _ _ _ (diff (i+1))).1
    have yf' : (portBit y' ^^ sgn (i+1)) = !(z (i+1)) := by
      simpa only [y',z,a,Bool.xor_not] using
        (signedRails _ _ (sgn (i+1)) (!(long (i+1))) (diff (i+1))).1
    have xt : sector x = v i := (railTable _ _ _ (diff i)).2.2.2.2.2.2.1
    have yt : sector y = u (i+1) := (railTable _ _ _ (diff (i+1))).2.2.2.2.2.1
    have eqLab : L (F i x) = L (F (i+1) y) := by rw [tag,tag,xt,yt,nextLabel]
    have eqMate : μ (F (i+1) y) = F (i+1) y' :=
      (railEndpoints _ μ hi (norm _) (diff (i+1)) (long (i+1))).1
    rcases fib _ _ eqLab with same | mate
    · have e := coherent i x y same
      rw [xb,yf] at e
      refine ⟨?_,fun _ ↦ same⟩
      intro h
      have eq := of_decide_eq_true h
      change z i = z (i+1) at eq
      rw [← eq] at e
      exact ((Bool.not_eq_self _).mp e).elim
    · have e := coherent i x y' (mate.trans eqMate)
      rw [xb,yf'] at e
      have eq := Bool.not_inj e
      refine ⟨fun _ ↦ ?_,?_⟩
      · change G.Adj (F i x) (F (i+1) y)
        rw [mate]
        exact (hmate _).symm
      · intro h
        have hf : z i ≠ z (i+1) := of_decide_eq_false h
        exact (hf eq).elim
  · simpa only [across,decide_eq_true_eq,z] using length

end HexagonAssembly

theorem sub_H2 : OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H2_R1.H2 := by
  intro V G _ _ hc hb hd ht hn h3 hpair h4 h5 h6 h8 h16 hcover hpath hcollar hmatch
    hdiv hlo hpow hprime hinv
  classical
  by_cases two : HexagonAssembly.DoubleAt G
  · obtain ⟨μ,hm,hi,_,halt⟩ := hmatch
    let L := pairOf μ
    have lp (x : V) : L (μ x) = L x := Subtype.ext (pair_eq μ hi x)
    have fib (x y : V) : L x = L y → x=y ∨ x=μ y := (pairOf_eq μ hi _ _).mp
    have col (c : HexagonAssembly.Hex G) : HexagonAssembly.Collar c := by
      obtain ⟨w,dis,ad,_,_⟩ := hcollar c
      exact ⟨w,dis,ad⟩
    obtain ⟨C,sparse⟩ := HexagonAssembly.get_signed_ring hc hd hpath μ hm hi L lp fib halt col two hlo
    obtain ⟨m,len,p,inj,step,thin⟩ := SignedHexagonBase.normalized_ring_of_chords
      (HexagonAssembly.actualBase G L) (HexagonAssembly.signed_lift hd hpath μ hi L lp fib halt col)
      C sparse
    let t (i : Fin (m+1)) := (p i).1
    let F (i : Fin (m+1)) := HexagonAssembly.normHex μ halt (t i)
    obtain ⟨D⟩ := HexagonAssembly.makeRingSectors hd hpath μ hm hi L lp fib halt col two len t
      inj (fun i ↦ (step i).1) thin
    apply HexagonAssembly.powerOnStrip len F D.u D.v (fun i ↦ (p i).2) D.different μ hi hm
      (fun i ↦ HexagonAssembly.normMate μ halt (t i)) L _ fib
      (HexagonAssembly.ringTagEq μ halt L lp t) D.sharedAdjacent D.onlyNext D.nextLabel D.thin
    intro i x y eq
    have left := HexagonAssembly.normMem μ halt (t i) x
    have right := HexagonAssembly.normMem μ halt (t (i+1)) y
    have e := (step i).2 (F i x) left (eq ▸ right)
    change (HexagonAssembly.blockColor μ halt (t i) (F i x) ^^ (p i).2) =
      (HexagonAssembly.blockColor μ halt (t (i+1)) (F i x) ^^ (p (i+1)).2) at e
    have ca := congrArg (fun c : Bool ↦ c ^^ (p i).2)
      (HexagonAssembly.normalizedBit μ halt (t i) x)
    have cb := congrArg (fun c : Bool ↦ c ^^ (p (i+1)).2)
      (HexagonAssembly.normalizedBit μ halt (t (i+1)) y)
    have changeVertex := congrArg
      (fun z : V ↦ HexagonAssembly.blockColor μ halt (t (i+1)) z ^^ (p (i+1)).2) eq
    exact ca.symm.trans (e.trans (changeVertex.trans cb))
  · have uniq := HexagonAssembly.unique_of_not_double ht two
    have nopar := DisjointHelpers.disjoint_hex_no_parallel_spokes hd ht h4 h5 h8 uniq hcollar
    have size := DisjointHelpers.card_ge_42_of_unique_hex h6 hcover uniq hcollar nopar
    exact DisjointProof.uniqueHexCase V G hc hb hd ht hn h3 hpair h4 h5 h6 h8 h16 hcover uniq
      hcollar nopar hdiv size hpow hprime hinv

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1.H2 :=
  OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H2_R1.main DisjointProof.uniqueHexCase sub_H2
