import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
Unpack a four-coloring `c4` of `G` and sort its color classes `a 3 ≤ a 2 ≤ a 1 ≤ a 0`.
Because `G[R]` is not 3-colorable, every pair of colors has an edge inside `R`.
Exact color-class pair and triple cuts split into Case 4B (`2 * (a 1 + a 2) ≤ n`)
and Case 4A (`n < 2 * (a 1 + a 2)`), and each splits further on whether some
vertex `z ∈ C 0` satisfies `n ≤ 2 * (a 0 + d z)`:
- `H1` (4B-low): `200 * a 0 < 53 * n`, `59 * n^2 < 500 * e`, `125 * |R| < 66 * n`,
  `41 * n < 200 * a 3`.
- `H2` (4B-high): `233 * n^2 < 2000 * e`, `500 * |R| < 267 * n`, `1000 * a 0 < 355 * n`,
  `29 * n < 200 * a 3`, plus both codegree floors for every covering `z ∈ C 0`.
- `H3` (4A-low): `11196 * n^2 < 100000 * e`, `6250 * |R| < 3451 * n`, `40 * a 0 < 13 * n`,
  `7 * n < 40 * a 2`, `n < 10 * a 3`.
- `H4` (4A-high): `11196 * n^2 < 100000 * e`, `6250 * |R| < 3451 * n`, `1000 * a 0 < 359 * n`,
  `26 * a 1 < 9 * n`, `2 * n < 13 * a 2`, plus both codegree floors for every covering `z ∈ C 0`.
Every branch retains the universal vertex-weight fractional cut floor.
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-- Case 4B-low: middle classes at most half and no vertex of `C 0` covers half with `C 0`. -/
def H1 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v : V) (c4 : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let C := fun i => univ.filter (c4 · = i)
  let a := fun i => #(C i); let b := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 59 * n ^ 2 < 500 * e → 8 * e ≤ n ^ 2 →
  2 * (∑ x, d x ^ 2) ≤ n * e → 11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
  10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 125 * R.ncard < 66 * n →
  n ^ 2 < 50 * E R → 1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 3 →
  (∀ i j : Fin 4, i ≠ j → ∃ x ∈ R, ∃ y ∈ R, c4 x = i ∧ c4 y = j ∧ G.Adj x y) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
   (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 ∧ 2 * (a 1 + a 2) ≤ n ∧
   200 * a 0 < 53 * n ∧ 41 * n < 200 * a 3 ∧ n ^ 3 * (n - a 0) < 50 * a 0 * (n - 2 * a 0) * e ∧
   (∀ i : Fin 4, i ≠ 0 → n ^ 2 * a i < 25 * (n - 2 * a 0) * b 0 i) ∧
   (∀ z ∈ C 0, 2 * (a 0 + d z) < n) →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- Case 4B-high: middle classes at most half and some vertex of `C 0` covers half with `C 0`. -/
def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v : V) (c4 : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let C := fun i => univ.filter (c4 · = i)
  let a := fun i => #(C i); let b := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 233 * n ^ 2 < 2000 * e → 8 * e ≤ n ^ 2 →
  2 * (∑ x, d x ^ 2) ≤ n * e → 11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
  10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 500 * R.ncard < 267 * n →
  n ^ 2 < 50 * E R → 1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 3 →
  (∀ i j : Fin 4, i ≠ j → ∃ x ∈ R, ∃ y ∈ R, c4 x = i ∧ c4 y = j ∧ G.Adj x y) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
   (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 ∧ 2 * (a 1 + a 2) ≤ n ∧
   50 * a 0 ^ 2 + 4 * n ^ 2 < 29 * a 0 * n ∧ 1000 * a 0 < 355 * n ∧ 29 * n < 200 * a 3 ∧
   n ^ 3 * (n - a 0) < 50 * a 0 * (n - 2 * a 0) * e ∧
   (∀ i : Fin 4, i ≠ 0 → n ^ 2 * a i < 25 * (n - 2 * a 0) * b 0 i) ∧
   (∃ z ∈ C 0, n ≤ 2 * (a 0 + d z)) ∧
   (∀ z ∈ C 0, n ≤ 2 * (a 0 + d z) →
    let q := ∑ x ∈ C 0, #(univ.filter fun y => G.Adj x y ∧ G.Adj z y)
    n ^ 2 * d z < 25 * (n - 2 * a 0) * q ∧ n ^ 2 * a 0 < 25 * (n - 2 * d z) * q) →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- Case 4A-low: middle classes over half and no vertex of `C 0` covers half with `C 0`. -/
def H3 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v : V) (c4 : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let C := fun i => univ.filter (c4 · = i)
  let a := fun i => #(C i)
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 11196 * n ^ 2 < 100000 * e → 8 * e ≤ n ^ 2 →
  2 * (∑ x, d x ^ 2) ≤ n * e → 11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
  10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 6250 * R.ncard < 3451 * n →
  n ^ 2 < 50 * E R → 1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 3 →
  (∀ i j : Fin 4, i ≠ j → ∃ x ∈ R, ∃ y ∈ R, c4 x = i ∧ c4 y = j ∧ G.Adj x y) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
   (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 ∧ n < 2 * (a 1 + a 2) ∧ n < 4 * a 1 ∧
   40 * a 0 < 13 * n ∧ 7 * n < 40 * a 2 ∧ n < 10 * a 3 ∧ 4 * a 3 < n ∧
   3 * n ^ 3 * (n - a 3) < 25 * (n - 2 * a 3) * (n + 2 * a 3) * e ∧
   (∀ z ∈ C 0, 2 * (a 0 + d z) < n) →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- Case 4A-high: middle classes over half and some vertex of `C 0` covers half with `C 0`. -/
def H4 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v : V) (c4 : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let C := fun i => univ.filter (c4 · = i)
  let a := fun i => #(C i)
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 11196 * n ^ 2 < 100000 * e → 8 * e ≤ n ^ 2 →
  2 * (∑ x, d x ^ 2) ≤ n * e → 11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
  10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 6250 * R.ncard < 3451 * n →
  n ^ 2 < 50 * E R → 1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 3 →
  (∀ i j : Fin 4, i ≠ j → ∃ x ∈ R, ∃ y ∈ R, c4 x = i ∧ c4 y = j ∧ G.Adj x y) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
   (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 ∧ n < 2 * (a 1 + a 2) ∧ 0 < a 3 ∧ 4 * a 3 < n ∧
   n < 4 * a 1 ∧ 1000 * a 0 < 359 * n ∧ 26 * a 1 < 9 * n ∧ 2 * n < 13 * a 2 ∧
   3 * n ^ 3 * (n - a 3) < 25 * (n - 2 * a 3) * (n + 2 * a 3) * e ∧
   (∃ z ∈ C 0, n ≤ 2 * (a 0 + d z)) ∧
   (∀ z ∈ C 0, n ≤ 2 * (a 0 + d z) →
    let q := ∑ x ∈ C 0, #(univ.filter fun y => G.Adj x y ∧ G.Adj z y)
    n ^ 2 * d z < 25 * (n - 2 * a 0) * q ∧ n ^ 2 * a 0 < 25 * (n - 2 * d z) * q) →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

section Helpers

private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
  simp only [crossEdges, Finset.card_filter]

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_univ_eq_two_mul {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    crossEdges G Finset.univ Finset.univ = 2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard G]
  dsimp only [crossEdges]
  refine Finset.sum_congr rfl fun v _ => (ncard_neighborSet_eq_card_filter G v).symm

private lemma crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    crossEdges G S S = 0 := by
  rw [crossEdges_eq_sum_ite]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  simp [hS x hx y hy]

private lemma col_sum_weight {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : V → Fin k) (w : Fin k → ℚ) :
    (∑ v : V, w (c v)) = ∑ i : Fin k, w i * (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) := by
  have hpart : (∑ v : V, w (c v)) =
      ∑ i : Fin k, ∑ v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w (c v) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∀ v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w (c v) = w i :=
    fun v hv => congrArg w (Finset.mem_filter.mp hv).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma col_quad_sum {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin k)) (w : Fin k → ℚ) :
    (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      ∑ i : Fin k, ∑ j : Fin k, w i * w j *
        (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                      ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => c u) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∀ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
      (∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      ∑ j : Fin k, w i * w j *
        (#(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u)) : ℚ) := by
    intro u hu
    have hcu : c u = i := (Finset.mem_filter.mp hu).2
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => c v) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ v ∈ (Finset.univ : Finset V).filter (fun v => c v = j),
        (if G.Adj u v then w (c u) * w (c v) else 0) =
        if G.Adj u v then w i * w j else 0 := fun v hv => by rw [hcu, (Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]; congr 1
  dsimp [crossEdges]; push_cast; rfl

private lemma col_pair_cut {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (c : G.Coloring (Fin k)) (hn_pos : (0 : ℚ) < (Fintype.card V : ℚ))
    {i j : Fin k} (hij : i ≠ j)
    (hai : (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) < 1 / 2)
    (haj : 0 < (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ))
    (hge : 1 / 2 ≤ (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) :
    (Fintype.card V : ℚ) ^ 2 *
      ((#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) <
    50 * (1 / 2 - (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ)) *
      (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                    ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) := by
  set n := Fintype.card V
  let C : Fin k → Finset V := fun p => (Finset.univ : Finset V).filter (fun v => c v = p)
  let a : Fin k → ℚ := fun p => (#(C p) : ℚ) / (n : ℚ)
  let E : Fin k → Fin k → ℚ := fun p q => (crossEdges G (C p) (C q) : ℚ)
  let r : ℚ := (1 / 2 - a i) / a j
  have hr0 : 0 ≤ r := div_nonneg (by linarith) haj.le
  have hr1 : r ≤ 1 := (div_le_one haj).mpr (by linarith)
  let w : Fin k → ℚ := fun p => if p = i then 1 else if p = j then r else 0
  have hbox : ∀ v : V, 0 ≤ w (c v) ∧ w (c v) ≤ 1 := fun v => by
    dsimp [w]; split_ifs <;> constructor <;> linarith
  have hw_sum : (n : ℚ) / 2 ≤ ∑ v : V, w (c v) := by
    rw [col_sum_weight (fun v => c v) w]
    change (n : ℚ) / 2 ≤ ∑ p : Fin k, w p * (#(C p) : ℚ)
    have h1 : ∀ p : Fin k, w p * (#(C p) : ℚ) =
        (if p = i then (#(C p) : ℚ) else 0) + (if p = j then r * (#(C p) : ℚ) else 0) := by
      intro p; dsimp [w]; by_cases hpi : p = i
      · subst hpi; simp [hij]
      · by_cases hpj : p = j <;> simp [hpi, hpj, hij.symm]
    simp_rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCi : (#(C i) : ℚ) = a i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCj : (#(C j) : ℚ) = a j * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have haj' : a j ≠ 0 := haj.ne'
    rw [hCi, hCj]; dsimp [r]; field_simp [haj']; linarith
  have hw_quad : (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) = 2 * r * E i j := by
    rw [col_quad_sum G c w]
    change (∑ p1 : Fin k, ∑ p2 : Fin k, w p1 * w p2 * E p1 p2) = 2 * r * E i j
    have hsym : ∀ p q : Fin k, E p q = E q p := fun p q => by
      dsimp [E]; exact_mod_cast crossEdges_comm G (C p) (C q)
    have hdiag : ∀ p : Fin k, E p p = 0 := fun p => by
      dsimp [E]
      have : crossEdges G (C p) (C p) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
        c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      exact_mod_cast this
    have hout : ∀ p1 : Fin k, (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
        (if p1 = i then r * E i j else 0) + (if p1 = j then r * E j i else 0) := by
      intro p1
      have hin : ∀ c1 : ℚ, w p1 = c1 → (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
          c1 * (E p1 i + r * E p1 j) := by
        intro c1 hc1
        have h2 : ∀ p2 : Fin k, w p1 * w p2 * E p1 p2 =
            (if p2 = i then c1 * E p1 p2 else 0) + (if p2 = j then c1 * r * E p1 p2 else 0) := by
          intro p2; rw [hc1]; dsimp [w]; by_cases h2i : p2 = i
          · subst h2i; simp [hij]
          · by_cases h2j : p2 = j <;> simp [h2i, h2j, hij.symm]
        simp_rw [h2, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      by_cases h1i : p1 = i
      · subst h1i; rw [hin 1 (by dsimp [w]; simp), hdiag p1]; simp [hij]
      · by_cases h1j : p1 = j
        · subst h1j; rw [hin r (by dsimp [w]; simp [h1i]), hdiag p1]; simp [h1i]
        · rw [hin 0 (by dsimp [w]; simp [h1i, h1j])]; simp [h1i, h1j]
    simp_rw [hout, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsym j i]; ring
  have hgt : (n : ℚ) ^ 2 < 25 * (2 * r * E i j) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (c v)) hbox hw_sum
      (by rw [hw_quad]; exact hle)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hmul := mul_lt_mul_of_pos_right hgt haj
  have haj' : a j ≠ 0 := haj.ne'
  have hs : 25 * (2 * r * E i j) * a j = 50 * (1 / 2 - a i) * E i j := by
    dsimp [r]; field_simp [haj']; ring
  change (n : ℚ) ^ 2 * a j < 50 * (1 / 2 - a i) * E i j
  rw [← hs]; exact hmul

private lemma col_triple_cut {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (c : G.Coloring (Fin k)) (hn_pos : (0 : ℚ) < (Fintype.card V : ℚ))
    {i j t : Fin k} (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (hat : 0 < (#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ))
    (hle : (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ) ≤ 1 / 2)
    (hge : 1 / 2 ≤ (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) :
    (Fintype.card V : ℚ) ^ 2 *
      ((#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) <
    50 * (((#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) *
        (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                      ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) +
      (1 / 2 - (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) -
        (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) *
        ((crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                       ((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) +
         (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = j))
                       ((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ))) := by
  set n := Fintype.card V
  let C : Fin k → Finset V := fun p => (Finset.univ : Finset V).filter (fun v => c v = p)
  let a : Fin k → ℚ := fun p => (#(C p) : ℚ) / (n : ℚ)
  let E : Fin k → Fin k → ℚ := fun p q => (crossEdges G (C p) (C q) : ℚ)
  let r : ℚ := (1 / 2 - a i - a j) / a t
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hat.le
  have hr1 : r ≤ 1 := (div_le_one hat).mpr (by linarith)
  let w : Fin k → ℚ := fun p => if p = i ∨ p = j then 1 else if p = t then r else 0
  have hbox : ∀ v : V, 0 ≤ w (c v) ∧ w (c v) ≤ 1 := fun v => by
    dsimp [w]; split_ifs <;> constructor <;> linarith
  have hw_sum : (n : ℚ) / 2 ≤ ∑ v : V, w (c v) := by
    rw [col_sum_weight (fun v => c v) w]
    change (n : ℚ) / 2 ≤ ∑ p : Fin k, w p * (#(C p) : ℚ)
    have h1 : ∀ p : Fin k, w p * (#(C p) : ℚ) =
        (if p = i then (#(C p) : ℚ) else 0) + (if p = j then (#(C p) : ℚ) else 0) +
        (if p = t then r * (#(C p) : ℚ) else 0) := by
      intro p; dsimp [w]; by_cases hpi : p = i
      · subst hpi; simp [hij, hit]
      · by_cases hpj : p = j
        · subst hpj; simp [hpi, hjt]
        · by_cases hpt : p = t <;> simp [hpi, hpj, hpt, hit.symm, hjt.symm]
    simp_rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCi : (#(C i) : ℚ) = a i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCj : (#(C j) : ℚ) = a j * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCt : (#(C t) : ℚ) = a t * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hat' : a t ≠ 0 := hat.ne'
    rw [hCi, hCj, hCt]; dsimp [r]; field_simp [hat']; linarith
  have hw_quad : (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      2 * (E i j + r * (E i t + E j t)) := by
    rw [col_quad_sum G c w]
    change (∑ p1 : Fin k, ∑ p2 : Fin k, w p1 * w p2 * E p1 p2) = 2 * (E i j + r * (E i t + E j t))
    have hsym : ∀ p q : Fin k, E p q = E q p := fun p q => by
      dsimp [E]; exact_mod_cast crossEdges_comm G (C p) (C q)
    have hdiag : ∀ p : Fin k, E p p = 0 := fun p => by
      dsimp [E]
      have : crossEdges G (C p) (C p) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
        c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      exact_mod_cast this
    have hout : ∀ p1 : Fin k, (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
        (if p1 = i then E i j + r * E i t else 0) +
        (if p1 = j then E j i + r * E j t else 0) +
        (if p1 = t then r * E t i + r * E t j else 0) := by
      intro p1
      have hin : ∀ c1 : ℚ, w p1 = c1 → (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
          c1 * (E p1 i + E p1 j + r * E p1 t) := by
        intro c1 hc1
        have h2 : ∀ p2 : Fin k, w p1 * w p2 * E p1 p2 =
            (if p2 = i then c1 * E p1 p2 else 0) + (if p2 = j then c1 * E p1 p2 else 0) +
            (if p2 = t then c1 * r * E p1 p2 else 0) := by
          intro p2; rw [hc1]; dsimp [w]; by_cases h2i : p2 = i
          · subst h2i; simp [hij, hit]
          · by_cases h2j : p2 = j
            · subst h2j; simp [h2i, hjt]
            · by_cases h2t : p2 = t <;> simp [h2i, h2j, h2t, hit.symm, hjt.symm]
        simp_rw [h2, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      by_cases h1i : p1 = i
      · subst h1i; rw [hin 1 (by dsimp [w]; simp), hdiag p1]; simp [hij, hit]
      · by_cases h1j : p1 = j
        · subst h1j; rw [hin 1 (by dsimp [w]; simp [h1i]), hdiag p1]; simp [h1i, hjt]
        · by_cases h1t : p1 = t
          · subst h1t; rw [hin r (by dsimp [w]; simp [h1i, h1j]), hdiag p1]; simp [h1i, h1j]; ring
          · rw [hin 0 (by dsimp [w]; simp [h1i, h1j, h1t])]; simp [h1i, h1j, h1t]
    simp_rw [hout, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsym j i, hsym t i, hsym t j]; ring
  have hgt : (n : ℚ) ^ 2 < 25 * (2 * (E i j + r * (E i t + E j t))) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (c v)) hbox hw_sum
      (by rw [hw_quad]; exact hle)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hmul := mul_lt_mul_of_pos_right hgt hat
  have hat' : a t ≠ 0 := hat.ne'
  have hs : 25 * (2 * (E i j + r * (E i t + E j t))) * a t =
      50 * (a t * E i j + (1 / 2 - a i - a j) * (E i t + E j t)) := by
    dsimp [r]; field_simp [hat']; ring
  change (n : ℚ) ^ 2 * a t < 50 * (a t * E i j + (1 / 2 - a i - a j) * (E i t + E j t))
  rw [← hs]; exact hmul

private lemma titu_three' {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    9 / (x + y + z) ≤ 1 / x + 1 / y + 1 / z := by
  have hsum : 0 < x + y + z := by linarith
  rw [div_le_iff₀ hsum]
  have hid : (1 / x + 1 / y + 1 / z) * (x + y + z) - 9 =
      (x - y) ^ 2 / (x * y) + (y - z) ^ 2 / (y * z) + (z - x) ^ 2 / (z * x) := by
    field_simp [hx.ne', hy.ne', hz.ne']; ring
  have hnn : 0 ≤ (x - y) ^ 2 / (x * y) + (y - z) ^ 2 / (y * z) + (z - x) ^ 2 / (z * x) := by
    positivity
  linarith

private lemma weighted_rectangle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
      (∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ)) * (s * t) := by
  have h (x : V) : (∑ y : V, if G.Adj x y then
      (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
      if x ∈ A then (#(B.filter (G.Adj x)) : ℚ) * (s * t) else 0 := by
    by_cases hx : x ∈ A
    · simp only [hx, if_true]
      have hs : (∑ y : V, if y ∈ B then (if G.Adj x y then s * t else 0) else 0) =
          ∑ y ∈ B, if G.Adj x y then s * t else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter]
      simp only [Nat.cast_one, one_mul]
      rw [← hs]
      refine sum_congr rfl fun y _ => ?_
      by_cases hB : y ∈ B <;> by_cases hxy : G.Adj x y <;> simp [hB, hxy]
    · simp [hx]
  simp_rw [h, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_mul]

private lemma pair_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hAB : Disjoint A B) (hb : 0 < #B)
    (hsmall : 2 * #A ≤ Fintype.card V) (hcover : Fintype.card V ≤ 2 * (#A + #B))
    (hfloor : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) :
    (Fintype.card V : ℚ) ^ 2 * #B < 25 * ((Fintype.card V : ℚ) - 2 * #A) *
      ∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ) := by
  let n : ℚ := Fintype.card V
  let t : ℚ := (n / 2 - #A) / #B
  have hbq : (0 : ℚ) < #B := by exact_mod_cast hb
  have ha := (show 2 * (#A : ℚ) ≤ n by dsimp [n]; exact_mod_cast hsmall)
  have hc := (show n ≤ 2 * ((#A : ℚ) + #B) by dsimp [n]; exact_mod_cast hcover)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hbq.le
  have ht1 : t ≤ 1 := (div_le_one hbq).mpr (by linarith)
  have ht : t * #B = n / 2 - #A := div_mul_cancel₀ _ hbq.ne'
  let f : V → ℚ := fun x => if x ∈ A then 1 else 0
  let g : V → ℚ := fun x => if x ∈ B then t else 0
  let w : V → ℚ := fun x => f x + g x
  have hw (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    by_cases hx : x ∈ A
    · have hx' : x ∉ B := fun hy => disjoint_left.mp hAB hx hy
      simp [w, f, g, hx, hx']
    · by_cases hx' : x ∈ B <;> simp [w, f, g, hx, hx', ht0, ht1]
  have hm : ∑ x, w x = n / 2 := by
    dsimp only [w, f, g]
    rw [sum_add_distrib, ← sum_filter, ← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hhalf : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x := by
    rw [hm]
    have hnat : 2 * (Fintype.card V / 2) ≤ Fintype.card V := Nat.mul_div_le _ 2
    have hq : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ n := by
      dsimp [n]; exact_mod_cast hnat
    linarith
  have hsplit : (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
      (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) +
      (∑ x : V, ∑ y : V, if G.Adj x y then f x * g y else 0) +
      (∑ x : V, ∑ y : V, if G.Adj x y then g x * f y else 0) +
      (∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0) := by
    have hterm (x y : V) : (if G.Adj x y then w x * w y else 0) =
        (if G.Adj x y then f x * f y else 0) + (if G.Adj x y then f x * g y else 0) +
        (if G.Adj x y then g x * f y else 0) + (if G.Adj x y then g x * g y else 0) := by
      by_cases hxy : G.Adj x y <;> simp [hxy, w]; ring
    simp_rw [hterm, sum_add_distrib]
  have hff : (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) = 0 := by
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    by_cases hxy : G.Adj x y
    · by_cases hx : x ∈ A
      · by_cases hy : y ∈ A
        · exact (hA x hx y hy hxy).elim
        · simp [hxy, f, hx, hy]
      · simp [hxy, f, hx]
    · simp [hxy]
  have hgg : (∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0) = 0 := by
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    by_cases hxy : G.Adj x y
    · by_cases hx : x ∈ B
      · by_cases hy : y ∈ B
        · exact (hB x hx y hy hxy).elim
        · simp [hxy, g, hx, hy]
      · simp [hxy, g, hx]
    · simp [hxy]
  have hgf : (∑ x : V, ∑ y : V, if G.Adj x y then g x * f y else 0) =
      ∑ x : V, ∑ y : V, if G.Adj x y then f x * g y else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hxy : G.Adj x y
    · simp [hxy, hxy.symm, mul_comm]
    · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
      simp [hxy, hyx]
  have hfg : (∑ x : V, ∑ y : V, if G.Adj x y then f x * g y else 0) =
      (∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ)) * t := by
    simpa [f, g, one_mul] using weighted_rectangle G A B 1 t
  have hcut := hfloor w hw hhalf
  rw [hsplit, hff, hgg, hgf, hfg] at hcut
  have hmul := mul_lt_mul_of_pos_right hcut hbq
  have hrhs : 25 * (0 + (∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ)) * t +
      (∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ)) * t + 0) * (#B : ℚ) =
      25 * (n - 2 * (#A : ℚ)) * ∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ) := by
    linear_combination 50 * (∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ)) * ht
  linarith

private lemma codegree_floors {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c4 : G.Coloring (Fin 4))
    (hTF : G.CliqueFree 3)
    (hα : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * Fintype.card V)
    (hdeg : ∀ x, 1000 * (G.neighborSet x).ncard < 312 * Fintype.card V)
    (hfloor : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0)
    (z : V) (hz : z ∈ univ.filter (fun x => c4 x = 0))
    (hcov : Fintype.card V ≤ 2 * (#(univ.filter (fun x => c4 x = 0)) + (G.neighborSet z).ncard)) :
    let n := Fintype.card V
    let C0 := univ.filter (fun x => c4 x = 0)
    let a0 := #C0
    let dz := (G.neighborSet z).ncard
    let q := ∑ x ∈ C0, #(univ.filter fun y => G.Adj x y ∧ G.Adj z y)
    n ^ 2 * dz < 25 * (n - 2 * a0) * q ∧ n ^ 2 * a0 < 25 * (n - 2 * dz) * q := by
  set n := Fintype.card V
  let C0 : Finset V := univ.filter (fun x => c4 x = 0)
  let B : Finset V := univ.filter (G.Adj z)
  have hB : #B = (G.neighborSet z).ncard := (ncard_neighborSet_eq_card_filter G z).symm
  have hC0 : ∀ x ∈ C0, ∀ y ∈ C0, ¬ G.Adj x y := fun x hx y hy hxy =>
    c4.valid hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hIB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy hxy =>
    not_adj_of_cliqueFree_three hTF (mem_filter.mp hx).2 hxy (mem_filter.mp hy).2
  have hdis : Disjoint C0 B := disjoint_left.mpr fun x hx hy =>
    hC0 z hz x hx (mem_filter.mp hy).2
  have hC0_lt : 8 * #C0 < 3 * n := by
    have hind : G.IsIndepSet (C0 : Set V) := fun x hx y hy _ =>
      hC0 x (mem_coe.mp hx) y (mem_coe.mp hy)
    have h := hα (C0 : Set V) hind
    rwa [Set.ncard_coe_finset] at h
  have hsmall : 2 * #C0 ≤ n := by omega
  have hdz : 2 * (G.neighborSet z).ncard ≤ n := by have := hdeg z; omega
  have hBa : 2 * #B ≤ n := by rw [hB]; exact hdz
  have hcv : n ≤ 2 * (#C0 + #B) := by rw [hB]; exact hcov
  have hBp : 0 < #B := by omega
  have hAp : 0 < #C0 := card_pos.mpr ⟨z, hz⟩
  have hforward := pair_floor G C0 B hC0 hIB hdis hBp hsmall hcv hfloor
  have hreverse := pair_floor G B C0 hIB hC0 hdis.symm hAp hBa (by rw [add_comm]; exact hcv) hfloor
  have hsym : (∑ x ∈ B, (#(C0.filter (G.Adj x)) : ℚ)) = ∑ x ∈ C0, (#(B.filter (G.Adj x)) : ℚ) := by
    simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [G.adj_comm y x]
  rw [hsym] at hreverse
  let q := ∑ x ∈ C0, #(univ.filter fun y => G.Adj x y ∧ G.Adj z y)
  have hq : (∑ x ∈ C0, (#(B.filter (G.Adj x)) : ℚ)) = (q : ℚ) := by
    dsimp [q]; push_cast
    refine sum_congr rfl fun x _ => congrArg (fun s : Finset V => (s.card : ℚ)) ?_
    ext y; simp [B, and_comm]
  rw [hB, hq] at hforward hreverse
  constructor
  · exact_mod_cast (show ((n ^ 2 * (G.neighborSet z).ncard : ℕ) : ℚ) <
      ((25 * (n - 2 * #C0) * q : ℕ) : ℚ) by push_cast [Nat.cast_sub hsmall]; exact hforward)
  · exact_mod_cast (show ((n ^ 2 * #C0 : ℕ) : ℚ) <
      ((25 * (n - 2 * (G.neighborSet z).ncard) * q : ℕ) : ℚ) by
      push_cast [Nat.cast_sub hdz]; exact hreverse)

private lemma residual_all_pairs {V : Type} (G : SimpleGraph V) (R : Set V)
    (c4 : G.Coloring (Fin 4)) (hnot3R : ¬ (G.induce R).Colorable 3) :
    ∀ i j : Fin 4, i ≠ j → ∃ x ∈ R, ∃ y ∈ R, c4 x = i ∧ c4 y = j ∧ G.Adj x y := by
  classical
  intro i j hij
  by_contra hnone
  push Not at hnone
  apply hnot3R
  let m : Fin 4 → {k : Fin 4 // k ≠ j} := fun k =>
    if hk : k = j then ⟨i, hij⟩ else ⟨k, hk⟩
  have hcard : Fintype.card {k : Fin 4 // k ≠ j} = 3 := by
    rw [Fintype.card_subtype_compl (fun k : Fin 4 => k = j), Fintype.card_subtype_eq]
    decide
  let f := Fintype.equivFinOfCardEq hcard
  refine ⟨SimpleGraph.Coloring.mk (fun x : R => f (m (c4 x.1))) ?_⟩
  intro x y hxy heq
  have hval := congrArg Subtype.val (f.injective heq)
  by_cases hx : c4 x.1 = j <;> by_cases hy : c4 y.1 = j
  · exact c4.valid hxy (hx.trans hy.symm)
  · have hi : i = c4 y.1 := by simpa [m, hx, hy] using hval
    exact hnone y.1 y.2 x.1 x.2 hi.symm hx hxy.symm
  · have hi : c4 x.1 = i := by simpa [m, hx, hy] using hval
    exact hnone x.1 x.2 y.1 y.2 hi hy hxy
  · exact c4.valid hxy (by simpa [m, hx, hy] using hval)

private lemma degree_sum_color_class {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c4 : G.Coloring (Fin 4)) :
    let C := fun i => univ.filter (fun x => c4 x = i)
    crossEdges G (C 0) (C 1) + crossEdges G (C 0) (C 2) + crossEdges G (C 0) (C 3) =
      ∑ x ∈ C 0, (G.neighborSet x).ncard := by
  dsimp only
  let C := fun i : Fin 4 => univ.filter (fun x => c4 x = i)
  have hdiag : crossEdges G (C 0) (C 0) = 0 := crossEdges_indep_self G (fun x hx y hy hxy =>
    c4.valid hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  have hsum : ∑ j : Fin 4, crossEdges G (C 0) (C j) = ∑ x ∈ C 0, (G.neighborSet x).ncard := by
    dsimp only [crossEdges]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ncard_neighborSet_eq_card_filter]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact (Finset.sum_fiberwise_of_maps_to (g := fun y => c4 y) (t := (Finset.univ : Finset (Fin 4)))
      (fun _ _ => Finset.mem_univ _) (fun y => if G.Adj x y then 1 else 0))
  rw [Fin.sum_univ_four, hdiag, zero_add] at hsum
  exact hsum

private lemma case4A_partB {n e a0 a1 a2 a3 E01 E02 E03 E12 E13 E23 : ℚ}
    (hn : 0 < n) (he8 : 50 * e ≤ (25 / 4 : ℚ) * n ^ 2)
    (hsum : a0 + a1 + a2 + a3 = 1) (ha0_pos : 0 < a0) (ha3 : 0 < a3) (ha2 : 0 < a2)
    (h10 : a1 ≤ a0) (ha0 : a0 < 1 / 2) (ha1 : a1 < 1 / 2)
    (hE23 : 0 ≤ E23) (htot : E01 + E02 + E03 + E12 + E13 + E23 = e)
    (ht02 : n ^ 2 * a2 < 50 * (a2 * E03 + (1 / 2 - a0 - a3) * (E02 + E23)))
    (ht12 : n ^ 2 * a2 < 50 * (a2 * E13 + (1 / 2 - a1 - a3) * (E12 + E23)))
    (hp01 : n ^ 2 * (a1 / (1 / 2 - a0)) < 50 * E01)
    (hp02 : n ^ 2 * (a2 / (1 / 2 - a0)) < 50 * E02)
    (hp12 : n ^ 2 * (a2 / (1 / 2 - a1)) < 50 * E12) :
    a1 < 9 / 26 := by
  have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
  let x0 : ℚ := 1 / 2 - a0
  let x1 : ℚ := 1 / 2 - a1
  have hx0 : 0 < x0 := by dsimp [x0]; linarith
  have hx1 : 0 < x1 := by dsimp [x1]; linarith
  change n ^ 2 * (a1 / x0) < 50 * E01 at hp01
  change n ^ 2 * (a2 / x0) < 50 * E02 at hp02
  change n ^ 2 * (a2 / x1) < 50 * E12 at hp12
  have ha0_eq : a0 = 1 - a1 - a2 - a3 := by linarith
  have ht02' := div_lt_div_of_pos_right ht02 ha2
  have ht12' := div_lt_div_of_pos_right ht12 ha2
  have h5cut : n ^ 2 * (2 + 1 / (2 * x0) + x0 / x1) < 50 * e := by
    have hA : n ^ 2 < 50 * (E03 + ((1 / 2 - a0 - a3) / a2) * (E02 + E23)) := by
      have hL : n ^ 2 * a2 / a2 = n ^ 2 := mul_div_cancel_right₀ _ ha2.ne'
      have hR : 50 * (a2 * E03 + (1 / 2 - a0 - a3) * (E02 + E23)) / a2 =
          50 * (E03 + ((1 / 2 - a0 - a3) / a2) * (E02 + E23)) := by field_simp [ha2.ne']
      linarith
    have hB : n ^ 2 < 50 * (E13 + ((1 / 2 - a1 - a3) / a2) * (E12 + E23)) := by
      have hL : n ^ 2 * a2 / a2 = n ^ 2 := mul_div_cancel_right₀ _ ha2.ne'
      have hR : 50 * (a2 * E13 + (1 / 2 - a1 - a3) * (E12 + E23)) / a2 =
          50 * (E13 + ((1 / 2 - a1 - a3) / a2) * (E12 + E23)) := by field_simp [ha2.ne']
      linarith
    have hC : n ^ 2 * (x1 / x0) < 50 * ((x1 / a2) * E02) := by
      have hmul := mul_lt_mul_of_pos_right hp02 (div_pos hx1 ha2)
      have hL : n ^ 2 * (a2 / x0) * (x1 / a2) = n ^ 2 * (x1 / x0) := by
        field_simp [ha2.ne', hx0.ne']
      linarith
    have hD : n ^ 2 * (x0 / x1) < 50 * ((x0 / a2) * E12) := by
      have hmul := mul_lt_mul_of_pos_right hp12 (div_pos hx0 ha2)
      have hL : n ^ 2 * (a2 / x1) * (x0 / a2) = n ^ 2 * (x0 / x1) := by
        field_simp [ha2.ne', hx1.ne']
      linarith
    have hLsum : n ^ 2 + n ^ 2 + n ^ 2 * (a1 / x0) +
        n ^ 2 * (x1 / x0) + n ^ 2 * (x0 / x1) =
        n ^ 2 * (2 + 1 / (2 * x0) + x0 / x1) := by
      have hax : a1 + x1 = 1 / 2 := by dsimp [x1]; ring
      field_simp [hx0.ne', hx1.ne']
      linear_combination 2 * n ^ 2 * x1 * hax
    have hRsum : (E03 + ((1 / 2 - a0 - a3) / a2) * (E02 + E23)) +
        (E13 + ((1 / 2 - a1 - a3) / a2) * (E12 + E23)) +
        E01 + (x1 / a2) * E02 + (x0 / a2) * E12 + (a3 / a2) * E23 =
        E01 + E02 + E03 + E12 + E13 + E23 := by
      dsimp [x0, x1]
      field_simp [ha2.ne']
      rw [ha0_eq]; ring
    have he23_nn : 0 ≤ (a3 / a2) * E23 := mul_nonneg (div_nonneg ha3.le ha2.le) hE23
    rw [← htot, ← hRsum]
    linarith
  have hx_le : x0 ≤ x1 := by dsimp [x0, x1]; linarith
  have h2x0 : 2 * x0 < 1 := by dsimp [x0]; linarith
  have hstep : 3 + 1 / (2 * x1) ≤ 2 + 1 / (2 * x0) + x0 / x1 := by
    have hdiff : (2 + 1 / (2 * x0) + x0 / x1) - (3 + 1 / (2 * x1)) =
        (x1 - x0) * (1 - 2 * x0) / (2 * x0 * x1) := by
      field_simp [hx0.ne', hx1.ne']; ring
    have hnn : 0 ≤ (x1 - x0) * (1 - 2 * x0) / (2 * x0 * x1) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  have hlt : 3 + 1 / (2 * x1) < 25 / 4 := by nlinarith only [h5cut, hstep, he8, hn2]
  have h1 : 1 / (2 * x1) < 13 / 4 := by linarith
  have h2 : 4 < 26 * x1 := by
    have := (div_lt_iff₀ (show (0 : ℚ) < 2 * x1 by linarith)).mp h1
    linarith
  dsimp [x1] at h2; linarith

private lemma case4A_partC {n e a0 a1 a2 a3 E01 E02 E03 E12 E13 E23 : ℚ}
    (hn : 0 < n) (he8 : 50 * e ≤ (25 / 4 : ℚ) * n ^ 2)
    (hsum : a0 + a1 + a2 + a3 = 1) (ha0_pos : 0 < a0) (ha3 : 0 < a3) (ha21 : a2 ≤ a1)
    (ha0 : a0 < 1 / 2) (ha1 : a1 < 1 / 2) (ha3h : a3 < 1 / 2)
    (h4A : 1 / 2 < a1 + a2)
    (htot : E01 + E02 + E03 + E12 + E13 + E23 = e)
    (ht01 : n ^ 2 * a1 < 50 * (a1 * E03 + (1 / 2 - a0 - a3) * (E01 + E13)))
    (ht02 : n ^ 2 * a2 < 50 * (a2 * E03 + (1 / 2 - a0 - a3) * (E02 + E23)))
    (ht12 : n ^ 2 * a2 < 50 * (a2 * E13 + (1 / 2 - a1 - a3) * (E12 + E23)))
    (ht21 : n ^ 2 * a1 < 50 * (a1 * E23 + (1 / 2 - a2 - a3) * (E12 + E13)))
    (hp01 : n ^ 2 * (a1 / (1 / 2 - a0)) < 50 * E01)
    (hp02 : n ^ 2 * (a2 / (1 / 2 - a0)) < 50 * E02)
    (hp12 : n ^ 2 * (a2 / (1 / 2 - a1)) < 50 * E12) :
    a0 < 359 / 1000 := by
  have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
  have ha0_eq : a0 = 1 - a1 - a2 - a3 := by linarith
  let x0 : ℚ := 1 / 2 - a0
  let x1 : ℚ := 1 / 2 - a1
  have hx0 : 0 < x0 := by dsimp [x0]; linarith
  have hx1 : 0 < x1 := by dsimp [x1]; linarith
  change n ^ 2 * (a1 / x0) < 50 * E01 at hp01
  change n ^ 2 * (a2 / x0) < 50 * E02 at hp02
  change n ^ 2 * (a2 / x1) < 50 * E12 at hp12
  let m : ℚ := a1 + a2
  have hm_gt : 1 / 2 < m := h4A
  have hm_pos : 0 < m := by linarith
  have h1m : 1 - m = a0 + a3 := by dsimp [m]; linarith
  have h1m_pos : 0 < 1 - m := by rw [h1m]; linarith
  have hx3 : 0 < 1 / 2 - a3 := by linarith
  have hden2 : 0 < 2 * m * (1 / 2 - a3) := mul_pos (mul_pos two_pos hm_pos) hx3
  have h1 : n ^ 2 < 50 * (E03 + ((m - 1 / 2) / m) * (E01 + E02 + E13 + E23)) := by
    have hadd : n ^ 2 * m < 50 * (m * E03 + (m - 1 / 2) * (E01 + E02 + E13 + E23)) := by
      have hL : n ^ 2 * a1 + n ^ 2 * a2 = n ^ 2 * m := by dsimp [m]; ring
      have hR : (a1 * E03 + (1 / 2 - a0 - a3) * (E01 + E13)) +
          (a2 * E03 + (1 / 2 - a0 - a3) * (E02 + E23)) =
          m * E03 + (m - 1 / 2) * (E01 + E02 + E13 + E23) := by dsimp [m]; rw [ha0_eq]; ring
      linarith
    have hdiv := div_lt_div_of_pos_right hadd hm_pos
    have hL : n ^ 2 * m / m = n ^ 2 := mul_div_cancel_right₀ _ hm_pos.ne'
    have hR : 50 * (m * E03 + (m - 1 / 2) * (E01 + E02 + E13 + E23)) / m =
        50 * (E03 + ((m - 1 / 2) / m) * (E01 + E02 + E13 + E23)) := by field_simp [hm_pos.ne']
    linarith
  have h2 : n ^ 2 * (1 / (2 * (1 / 2 - a3))) <
      50 * ((1 / (2 * m)) * (E13 + E23) + ((a0 - a3) / (2 * m * (1 / 2 - a3))) * E12) := by
    have hadd : n ^ 2 * m < 50 * ((1 / 2 - a3) * (E13 + E23) + (a0 - a3) * E12) := by
      have hL : n ^ 2 * a2 + n ^ 2 * a1 = n ^ 2 * m := by dsimp [m]; ring
      have hR : (a2 * E13 + (1 / 2 - a1 - a3) * (E12 + E23)) +
          (a1 * E23 + (1 / 2 - a2 - a3) * (E12 + E13)) =
          (1 / 2 - a3) * (E13 + E23) + (a0 - a3) * E12 := by rw [ha0_eq]; ring
      linarith
    have hdiv := div_lt_div_of_pos_right hadd hden2
    have hL : n ^ 2 * m / (2 * m * (1 / 2 - a3)) = n ^ 2 * (1 / (2 * (1 / 2 - a3))) := by
      field_simp [hm_pos.ne', hx3.ne']
    have hR : 50 * ((1 / 2 - a3) * (E13 + E23) + (a0 - a3) * E12) / (2 * m * (1 / 2 - a3)) =
        50 * ((1 / (2 * m)) * (E13 + E23) + ((a0 - a3) / (2 * m * (1 / 2 - a3))) * E12) := by
      rw [div_eq_iff hden2.ne']
      have hm2 : (1 / (2 * m)) * (2 * m * (1 / 2 - a3)) = 1 / 2 - a3 := by
        have := div_mul_cancel₀ (1 : ℚ) (show 2 * m ≠ 0 by linarith)
        linear_combination (1 / 2 - a3) * this
      have hm3 : ((a0 - a3) / (2 * m * (1 / 2 - a3))) * (2 * m * (1 / 2 - a3)) = a0 - a3 :=
        div_mul_cancel₀ _ hden2.ne'
      linear_combination -(50 * (E13 + E23)) * hm2 - (50 * E12) * hm3
    linarith
  have h3 : n ^ 2 * (1 / (2 * x0)) < 50 * ((1 / (2 * m)) * (E01 + E02)) := by
    have hadd : n ^ 2 * (m / x0) < 50 * (E01 + E02) := by
      have hL : n ^ 2 * (a1 / x0) + n ^ 2 * (a2 / x0) = n ^ 2 * (m / x0) := by dsimp [m]; ring
      linarith
    have hdiv := div_lt_div_of_pos_right hadd (show (0 : ℚ) < 2 * m by linarith)
    have hL : n ^ 2 * (m / x0) / (2 * m) = n ^ 2 * (1 / (2 * x0)) := by
      field_simp [hm_pos.ne', hx0.ne']
    have hR : 50 * (E01 + E02) / (2 * m) = 50 * ((1 / (2 * m)) * (E01 + E02)) := by ring
    linarith
  let c12 : ℚ := 1 - (a0 - a3) / (2 * m * (1 / 2 - a3))
  have hc12_pos : 0 < c12 := by
    dsimp [c12]
    rw [sub_pos, div_lt_one hden2]
    nlinarith only [hm_gt, ha0, hx3]
  have h4 : n ^ 2 * (c12 * (m / (1 - m))) < 50 * (c12 * E12) := by
    have hcomp : m / (1 - m) ≤ a2 / x1 := by
      rw [div_le_div_iff₀ h1m_pos hx1]
      have hid : a2 * (1 - m) - m * x1 = (2 * m - 1) * (a1 - a2) / 2 := by dsimp [m, x1]; ring
      have hnn : 0 ≤ (2 * m - 1) * (a1 - a2) / 2 :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) two_pos.le
      linarith
    have hbase : n ^ 2 * (m / (1 - m)) < 50 * E12 := by
      nlinarith only [hp12, hcomp, hn2]
    have hmul := mul_lt_mul_of_pos_right hbase hc12_pos
    linarith
  have h6cut : n ^ 2 * (1 / (2 * (1 / 2 - a0)) + 1 / (2 * (1 / 2 - a3) * (a0 + a3))) < 50 * e := by
    have hLsum : n ^ 2 + n ^ 2 * (1 / (2 * (1 / 2 - a3))) +
        n ^ 2 * (1 / (2 * x0)) + n ^ 2 * (c12 * (m / (1 - m))) =
        n ^ 2 * (1 / (2 * (1 / 2 - a0)) + 1 / (2 * (1 / 2 - a3) * (a0 + a3))) := by
      have hcore : 1 + 1 / (2 * (1 / 2 - a3)) + c12 * (m / (1 - m)) =
          1 / (2 * (1 / 2 - a3) * (a0 + a3)) := by
        let D : ℚ := 2 * (1 / 2 - a3) * (a0 + a3)
        have hD : D ≠ 0 := by dsimp [D]; positivity
        apply mul_right_cancel₀ hD
        have hA : (1 / (2 * (1 / 2 - a3))) * (2 * (1 / 2 - a3)) = 1 :=
          div_mul_cancel₀ 1 (by linarith)
        have hB : (m / (1 - m)) * (1 - m) = m := div_mul_cancel₀ m h1m_pos.ne'
        have hBm : (m / (1 - m)) * D = 2 * m * (1 / 2 - a3) := by
          dsimp [D]; rw [← h1m]; linear_combination (2 * (1 / 2 - a3)) * hB
        have hC : ((a0 - a3) / (2 * m * (1 / 2 - a3))) * (2 * m * (1 / 2 - a3)) = a0 - a3 :=
          div_mul_cancel₀ _ hden2.ne'
        have hE : (1 / D) * D = 1 := div_mul_cancel₀ 1 hD
        have hm_eq : m = 1 - (a0 + a3) := by dsimp [m]; linarith
        change (1 + 1 / (2 * (1 / 2 - a3)) + (1 - (a0 - a3) / (2 * m * (1 / 2 - a3))) * (m / (1 - m))) * D =
          (1 / D) * D
        rw [hE]
        have hstep : (1 + 1 / (2 * (1 / 2 - a3)) + (1 - (a0 - a3) / (2 * m * (1 / 2 - a3))) * (m / (1 - m))) * D =
            D + (1 / (2 * (1 / 2 - a3))) * (2 * (1 / 2 - a3)) * (a0 + a3) + (m / (1 - m)) * D -
              ((a0 - a3) / (2 * m * (1 / 2 - a3))) * ((m / (1 - m)) * D) := by dsimp [D]; ring
        rw [hstep, hA, hBm, hC]; dsimp [D]; rw [hm_eq]; ring
      change n ^ 2 + n ^ 2 * (1 / (2 * (1 / 2 - a3))) +
          n ^ 2 * (1 / (2 * (1 / 2 - a0))) + n ^ 2 * (c12 * (m / (1 - m))) =
          n ^ 2 * (1 / (2 * (1 / 2 - a0)) + 1 / (2 * (1 / 2 - a3) * (a0 + a3)))
      linear_combination n ^ 2 * hcore
    have hRsum : (E03 + ((m - 1 / 2) / m) * (E01 + E02 + E13 + E23)) +
        ((1 / (2 * m)) * (E13 + E23) + ((a0 - a3) / (2 * m * (1 / 2 - a3))) * E12) +
        ((1 / (2 * m)) * (E01 + E02)) + c12 * E12 =
        E01 + E02 + E03 + E12 + E13 + E23 := by
      dsimp [c12]; field_simp [hm_pos.ne', hx3.ne']; ring
    rw [← htot, ← hRsum]; linarith
  have hprod_le : (1 / 2 - a3) * (a0 + a3) ≤ (1 / 2 + a0) ^ 2 / 4 := by
    nlinarith only [sq_nonneg (1 / 2 - a0 - 2 * a3)]
  have hprod_pos : 0 < (1 / 2 - a3) * (a0 + a3) := mul_pos hx3 (by linarith)
  have hinv_le : 2 / (1 / 2 + a0) ^ 2 ≤ 1 / (2 * (1 / 2 - a3) * (a0 + a3)) := by
    have hsq_pos : 0 < (1 / 2 + a0) ^ 2 := by positivity
    rw [div_le_div_iff₀ hsq_pos (by linarith)]; linarith
  have h1var : 1 / (2 * (1 / 2 - a0)) + 2 / (1 / 2 + a0) ^ 2 < 25 / 4 := by
    nlinarith only [h6cut, hinv_le, he8, hn2]
  have hpoly_lt : 2 * (1 / 2 + a0) ^ 2 + 8 * (1 / 2 - a0) <
      25 * (1 / 2 - a0) * (1 / 2 + a0) ^ 2 := by
    have hden3 : 0 < 4 * (1 / 2 - a0) * (1 / 2 + a0) ^ 2 := by positivity
    have hmul := mul_lt_mul_of_pos_right h1var hden3
    have hL : (1 / (2 * (1 / 2 - a0)) + 2 / (1 / 2 + a0) ^ 2) *
        (4 * (1 / 2 - a0) * (1 / 2 + a0) ^ 2) =
        2 * (1 / 2 + a0) ^ 2 + 8 * (1 / 2 - a0) := by
      have h1 : (1 / (2 * (1 / 2 - a0))) * (2 * (1 / 2 - a0)) = 1 :=
        div_mul_cancel₀ 1 (by linarith)
      have h2 : (2 / (1 / 2 + a0) ^ 2) * (1 / 2 + a0) ^ 2 = 2 :=
        div_mul_cancel₀ 2 (by positivity)
      linear_combination (2 * (1 / 2 + a0) ^ 2) * h1 + (4 * (1 / 2 - a0)) * h2
    linarith
  by_contra! hge
  have hq : 0 ≤ 25 * a0 ^ 2 + (939 / 40 : ℚ) * a0 - 152899 / 40000 := by
    nlinarith only [hge, sq_nonneg (a0 - 359 / 1000)]
  have hid : 2 * (1 / 2 + a0) ^ 2 + 8 * (1 / 2 - a0) -
      25 * (1 / 2 - a0) * (1 / 2 + a0) ^ 2 =
      (a0 - 359 / 1000) * (25 * a0 ^ 2 + 939 / 40 * a0 - 152899 / 40000) +
      109259 / 40000000 := by ring
  nlinarith only [hpoly_lt, hge, hq, hid]

set_option maxHeartbeats 1200000 in
private lemma sorted_four_coloring_bounds {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (he8 : 8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * Fintype.card V)
    (h4 : G.Colorable 4) (hnot3 : ¬ G.Colorable 3) :
    ∃ c4 : G.Coloring (Fin 4),
      let C : Fin 4 → Finset V := fun i => univ.filter (fun v => c4 v = i)
      let a : Fin 4 → ℕ := fun i => #(C i)
      let b : Fin 4 → Fin 4 → ℕ := fun i j => crossEdges G (C i) (C j)
      let n := Fintype.card V
      let e := G.edgeSet.ncard
      a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 ∧ 0 < a 3 ∧
      ((2 * (a 1 + a 2) ≤ n ∧ 233 * n ^ 2 < 2000 * e ∧
        n ^ 3 * (n - a 0) < 50 * a 0 * (n - 2 * a 0) * e ∧
        (∀ i : Fin 4, i ≠ 0 → n ^ 2 * a i < 25 * (n - 2 * a 0) * b 0 i)) ∨
       (n < 2 * (a 1 + a 2) ∧ 11196 * n ^ 2 < 100000 * e ∧
        3 * n ^ 3 * (n - a 3) < 25 * (n - 2 * a 3) * (n + 2 * a 3) * e ∧
        1000 * a 0 < 359 * n ∧ 26 * a 1 < 9 * n ∧ 2 * n < 13 * a 2 ∧
        n ^ 2 * (a 1 + a 2) < 25 * (n - 2 * a 0) * (b 0 1 + b 0 2))) := by
  obtain ⟨c0⟩ := h4
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hn2 : (0 : ℚ) < (n : ℚ) ^ 2 := sq_pos_of_pos hn_pos
  let sz0 : Fin 4 → ℕ := fun i => #((Finset.univ : Finset V).filter (fun v => c0 v = i))
  let ord : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 => OrderDual.toDual (sz0 i))
  let c : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk (fun v => ord.symm (c0 v))
    (fun {u v} huv h => c0.valid huv (ord.symm.injective h))
  let Cf : Fin 4 → Finset V := fun i => (Finset.univ : Finset V).filter (fun v => c v = i)
  have hC_card : ∀ i : Fin 4, #(Cf i) = sz0 (ord i) := by
    intro i; dsimp [Cf, sz0]; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ord.symm (c0 v) = i ↔ c0 v = ord i
    exact Equiv.symm_apply_eq ord
  have hmono : ∀ i j : Fin 4, i ≤ j → #(Cf j) ≤ #(Cf i) := fun i j hij => by
    rw [hC_card i, hC_card j]
    exact Tuple.monotone_sort (fun t : Fin 4 => OrderDual.toDual (sz0 t)) hij
  have hC3_pos : 0 < #(Cf 3) := by
    by_contra h0; push Not at h0
    apply hnot3
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(c v).val, ?_⟩) ?_⟩
    · have hne3 : c v ≠ 3 := fun hv3 => by
        have hmem : v ∈ Cf 3 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩
        have := Finset.card_pos.mpr ⟨v, hmem⟩; omega
      have := (c v).isLt; omega
    · intro u v huv heq; exact c.valid huv (Fin.ext (Fin.mk.inj heq))
  have hC_lt_38 : ∀ i : Fin 4, 8 * #(Cf i) < 3 * n := fun i => by
    have hind : G.IsIndepSet (Cf i : Set V) := fun u hu v hv _ huv =>
      c.valid huv ((Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.symm)
    have h := hα (Cf i : Set V) hind
    rwa [Set.ncard_coe_finset] at h
  have hC_lt_half : ∀ i : Fin 4, 2 * #(Cf i) < n := fun i => by have := hC_lt_38 i; omega
  let a : Fin 4 → ℚ := fun i => (#(Cf i) : ℚ) / (n : ℚ)
  have ha_mono : a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 := ⟨
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 2 3 (by decide)) hn_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 1 2 (by decide)) hn_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 0 1 (by decide)) hn_pos.le⟩
  have ha3_pos : 0 < a 3 := div_pos (by exact_mod_cast hC3_pos) hn_pos
  have ha2_pos : 0 < a 2 := lt_of_lt_of_le ha3_pos ha_mono.1
  have ha1_pos : 0 < a 1 := lt_of_lt_of_le ha2_pos ha_mono.2.1
  have ha0_pos : 0 < a 0 := lt_of_lt_of_le ha1_pos ha_mono.2.2
  have ha_lt_half : ∀ i : Fin 4, a i < 1 / 2 := fun i => by
    dsimp [a]; rw [div_lt_iff₀ hn_pos]
    have : (2 * #(Cf i) : ℚ) < (n : ℚ) := by exact_mod_cast hC_lt_half i
    linarith
  have hcard : #(Cf 0) + #(Cf 1) + #(Cf 2) + #(Cf 3) = n := by
    have h := col_sum_weight (fun v => c v) (fun _ => (1 : ℚ))
    simp only [Fin.sum_univ_four, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    have : ((#(Cf 0) + #(Cf 1) + #(Cf 2) + #(Cf 3) : ℕ) : ℚ) = (n : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hsum_a : a 0 + a 1 + a 2 + a 3 = 1 := by
    dsimp [a]; field_simp [hn_pos.ne']
    have : (#(Cf 0) : ℚ) + (#(Cf 1) : ℚ) + (#(Cf 2) : ℚ) + (#(Cf 3) : ℚ) = (n : ℚ) := by exact_mod_cast hcard
    linarith
  let E : Fin 4 → Fin 4 → ℚ := fun i j => (crossEdges G (Cf i) (Cf j) : ℚ)
  have hE_symm : ∀ i j : Fin 4, E i j = E j i := fun i j => by
    dsimp [E]; exact_mod_cast crossEdges_comm G (Cf i) (Cf j)
  have hE_diag : ∀ i : Fin 4, E i i = 0 := fun i => by
    dsimp [E]
    have : crossEdges G (Cf i) (Cf i) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
      c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
    exact_mod_cast this
  have hE_nn : ∀ i j : Fin 4, 0 ≤ E i j := fun i j => Nat.cast_nonneg _
  have htotE : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = (e : ℚ) := by
    have hq := col_quad_sum G c (fun _ => (1 : ℚ))
    simp only [one_mul, Fin.sum_univ_four] at hq
    have hL : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) else 0) = 2 * (e : ℚ) := by
      have hnat : (∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0) = 2 * e := by
        rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
      exact_mod_cast hnat
    rw [hL] at hq
    change 2 * (e : ℚ) =
      (E 0 0 + E 0 1 + E 0 2 + E 0 3) + (E 1 0 + E 1 1 + E 1 2 + E 1 3) +
      (E 2 0 + E 2 1 + E 2 2 + E 2 3) + (E 3 0 + E 3 1 + E 3 2 + E 3 3) at hq
    rw [hE_diag 0, hE_diag 1, hE_diag 2, hE_diag 3,
      hE_symm 1 0, hE_symm 2 0, hE_symm 2 1, hE_symm 3 0, hE_symm 3 1, hE_symm 3 2] at hq
    linarith
  have he8q : (50 : ℚ) * (e : ℚ) ≤ (25 / 4 : ℚ) * (n : ℚ) ^ 2 := by
    have h : (8 : ℚ) * (e : ℚ) ≤ (n : ℚ) ^ 2 := by exact_mod_cast he8
    linarith
  have hdiv_step : ∀ {p q r : ℚ}, 0 < q → (n : ℚ) ^ 2 * p < 50 * q * r → (n : ℚ) ^ 2 * (p / q) < 50 * r := by
    intro p q r hq hlt
    have h1 : (n : ℚ) ^ 2 * p / q < 50 * r := (div_lt_iff₀ hq).mpr (by linarith)
    linarith [mul_div_assoc ((n : ℚ) ^ 2) p q]
  have hpair_nat : ∀ {i : Fin 4}, (n : ℚ) ^ 2 * a i < 50 * (1 / 2 - a 0) * E 0 i →
      n ^ 2 * #(Cf i) < 25 * (n - 2 * #(Cf 0)) * crossEdges G (Cf 0) (Cf i) := by
    intro i hlt
    have hmul := mul_lt_mul_of_pos_right hlt hn_pos
    have hai : a i * (n : ℚ) = (#(Cf i) : ℚ) := div_mul_cancel₀ _ hn_pos.ne'
    have ha0 : a 0 * (n : ℚ) = (#(Cf 0) : ℚ) := div_mul_cancel₀ _ hn_pos.ne'
    have hL : (n : ℚ) ^ 2 * a i * (n : ℚ) = (n : ℚ) ^ 2 * (#(Cf i) : ℚ) := by
      linear_combination (n : ℚ) ^ 2 * hai
    have hR : 50 * (1 / 2 - a 0) * E 0 i * (n : ℚ) =
        25 * ((n : ℚ) - 2 * (#(Cf 0) : ℚ)) * E 0 i := by
      linear_combination -50 * E 0 i * ha0
    rw [hL, hR] at hmul
    have hle2 : 2 * #(Cf 0) ≤ n := (hC_lt_half 0).le
    have hcast : ((n ^ 2 * #(Cf i) : ℕ) : ℚ) <
        ((25 * (n - 2 * #(Cf 0)) * crossEdges G (Cf 0) (Cf i) : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hle2]; exact hmul
    exact_mod_cast hcast
  refine ⟨c, hmono 2 3 (by decide), hmono 1 2 (by decide), hmono 0 1 (by decide), hC3_pos, ?_⟩
  by_cases h4B : 2 * (#(Cf 1) + #(Cf 2)) ≤ n
  · have ha12_le : a 1 + a 2 ≤ 1 / 2 := by
      dsimp [a]; rw [← add_div, div_le_iff₀ hn_pos]
      have : (2 * (#(Cf 1) + #(Cf 2)) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h4B
      linarith
    have h03 : 1 / 2 ≤ a 0 + a 3 := by linarith
    have h02 : 1 / 2 ≤ a 0 + a 2 := by linarith [ha_mono.1]
    have h01 : 1 / 2 ≤ a 0 + a 1 := by linarith [ha_mono.2.1]
    have hp01 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 1 by decide) (ha_lt_half 0) ha1_pos h01
    have hp02 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 2 by decide) (ha_lt_half 0) ha2_pos h02
    have hp03 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (ha_lt_half 0) ha3_pos h03
    have h123 : 1 / 2 ≤ a 1 + a 2 + a 3 := by linarith [ha_lt_half 0]
    have ht3 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 2 by decide) (by decide) (by decide) ha3_pos ha12_le h123
    have ht2 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos (by linarith [ha_mono.1]) (by linarith)
    have ht1 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos (by linarith [ha_mono.1, ha_mono.2.1]) (by linarith)
    change (n : ℚ) ^ 2 * a 1 < 50 * (1 / 2 - a 0) * E 0 1 at hp01
    change (n : ℚ) ^ 2 * a 2 < 50 * (1 / 2 - a 0) * E 0 2 at hp02
    change (n : ℚ) ^ 2 * a 3 < 50 * (1 / 2 - a 0) * E 0 3 at hp03
    change (n : ℚ) ^ 2 * a 3 < 50 * (a 3 * E 1 2 + (1 / 2 - a 1 - a 2) * (E 1 3 + E 2 3)) at ht3
    change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 3 2)) at ht2
    change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 1 + E 3 1)) at ht1
    rw [hE_symm 3 2] at ht2; rw [hE_symm 2 1, hE_symm 3 1] at ht1
    have hx0 : 0 < 1 / 2 - a 0 := by linarith [ha_lt_half 0]
    have hsum0 : (n : ℚ) ^ 2 * (1 - a 0) < 50 * (1 / 2 - a 0) * (E 0 1 + E 0 2 + E 0 3) := by
      have h123' : a 1 + a 2 + a 3 = 1 - a 0 := by linarith
      nlinarith only [hp01, hp02, hp03, h123']
    have hsum1 : (n : ℚ) ^ 2 * (1 - a 0) < 50 * a 0 * (E 1 2 + E 1 3 + E 2 3) := by
      have ha1_eq : a 1 = 1 - a 0 - a 2 - a 3 := by linarith
      have hL : (n : ℚ) ^ 2 * a 3 + (n : ℚ) ^ 2 * a 2 + (n : ℚ) ^ 2 * a 1 = (n : ℚ) ^ 2 * (1 - a 0) := by
        rw [ha1_eq]; ring
      have hR : (a 3 * E 1 2 + (1 / 2 - a 1 - a 2) * (E 1 3 + E 2 3)) +
          (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 2 3)) +
          (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 1 2 + E 1 3)) =
          a 0 * (E 1 2 + E 1 3 + E 2 3) := by rw [ha1_eq]; ring
      linarith
    have hdiv0 := hdiv_step hx0 hsum0
    have hdiv1 := hdiv_step ha0_pos hsum1
    have hsum_all : (n : ℚ) ^ 2 * ((1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0) < 50 * (e : ℚ) := by
      rw [← htotE]; linarith
    have hden : 0 < 2 * a 0 * (1 / 2 - a 0) := mul_pos (mul_pos two_pos ha0_pos) hx0
    have hid : (1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0 = (1 - a 0) / (2 * a 0 * (1 / 2 - a 0)) := by
      have h1 : (1 - a 0) / (1 / 2 - a 0) * (1 / 2 - a 0) = 1 - a 0 := div_mul_cancel₀ _ hx0.ne'
      have h2 : (1 - a 0) / a 0 * a 0 = 1 - a 0 := div_mul_cancel₀ _ ha0_pos.ne'
      rw [eq_div_iff hden.ne']
      linear_combination 2 * a 0 * h1 + 2 * (1 / 2 - a 0) * h2
    have hcoeff : (233 / 40 : ℚ) ≤ (1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0 := by
      rw [hid, le_div_iff₀ hden]
      nlinarith only [sq_nonneg (932 * a 0 - 273)]
    have he233 : 233 * n ^ 2 < 2000 * e := by
      have hq : (233 : ℚ) * (n : ℚ) ^ 2 < 2000 * (e : ℚ) := by nlinarith only [hsum_all, hcoeff, hn2]
      exact_mod_cast hq
    have h4B_exact : n ^ 3 * (n - #(Cf 0)) < 50 * #(Cf 0) * (n - 2 * #(Cf 0)) * e := by
      rw [hid] at hsum_all
      have hmul := mul_lt_mul_of_pos_right hsum_all hden
      have hL : (n : ℚ) ^ 2 * ((1 - a 0) / (2 * a 0 * (1 / 2 - a 0))) * (2 * a 0 * (1 / 2 - a 0)) =
          (n : ℚ) ^ 2 * (1 - a 0) := by
        have := div_mul_cancel₀ (1 - a 0) hden.ne'
        linear_combination (n : ℚ) ^ 2 * this
      rw [hL] at hmul
      have hmul2 := mul_lt_mul_of_pos_right hmul hn2
      have ha0n : a 0 * (n : ℚ) = (#(Cf 0) : ℚ) := div_mul_cancel₀ _ hn_pos.ne'
      have hL2 : (n : ℚ) ^ 2 * (1 - a 0) * (n : ℚ) ^ 2 = (n : ℚ) ^ 3 * ((n : ℚ) - (#(Cf 0) : ℚ)) := by
        linear_combination -((n : ℚ) ^ 3) * ha0n
      have hR2 : 50 * (e : ℚ) * (2 * a 0 * (1 / 2 - a 0)) * (n : ℚ) ^ 2 =
          50 * (#(Cf 0) : ℚ) * ((n : ℚ) - 2 * (#(Cf 0) : ℚ)) * (e : ℚ) := by
        linear_combination (50 * (e : ℚ) * ((n : ℚ) - 2 * (a 0 * (n : ℚ) + (#(Cf 0) : ℚ)))) * ha0n
      rw [hL2, hR2] at hmul2
      have hle1 : #(Cf 0) ≤ n := by have := hC_lt_half 0; omega
      have hle2 : 2 * #(Cf 0) ≤ n := by have := hC_lt_half 0; omega
      have hcast : ((n ^ 3 * (n - #(Cf 0)) : ℕ) : ℚ) <
          ((50 * #(Cf 0) * (n - 2 * #(Cf 0)) * e : ℕ) : ℚ) := by
        push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]; exact hmul2
      exact_mod_cast hcast
    have hpair_all : ∀ i : Fin 4, i ≠ 0 → n ^ 2 * #(Cf i) < 25 * (n - 2 * #(Cf 0)) * crossEdges G (Cf 0) (Cf i) := by
      intro i hi
      fin_cases i
      · exact (hi rfl).elim
      · exact hpair_nat hp01
      · exact hpair_nat hp02
      · exact hpair_nat hp03
    exact Or.inl ⟨h4B, he233, h4B_exact, hpair_all⟩
  · push Not at h4B
    have h4A_strict : 1 / 2 < a 1 + a 2 := by
      dsimp [a]; rw [← add_div, lt_div_iff₀ hn_pos]
      have : (n : ℚ) < 2 * ((#(Cf 1) : ℚ) + (#(Cf 2) : ℚ)) := by exact_mod_cast h4B
      linarith
    have h03 : a 0 + a 3 ≤ 1 / 2 := by linarith
    have h13 : a 1 + a 3 ≤ 1 / 2 := by linarith [ha_mono.2.2]
    have h23 : a 2 + a 3 ≤ 1 / 2 := by linarith [ha_mono.2.1]
    have ht01 := col_triple_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos h03 (by linarith [ha_lt_half 2])
    have ht02 := col_triple_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos h03 (by linarith [ha_lt_half 1])
    have ht10 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha0_pos h13 (by linarith [ha_lt_half 2])
    have ht12 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos h13 (by linarith [ha_lt_half 0])
    have ht20 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha0_pos h23 (by linarith [ha_lt_half 1])
    have ht21 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos h23 (by linarith [ha_lt_half 0])
    change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 1 + E 3 1)) at ht01
    change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 2 + E 3 2)) at ht02
    change (n : ℚ) ^ 2 * a 0 < 50 * (a 0 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 0 + E 3 0)) at ht10
    change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 3 2)) at ht12
    change (n : ℚ) ^ 2 * a 0 < 50 * (a 0 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 0 + E 3 0)) at ht20
    change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 1 + E 3 1)) at ht21
    rw [hE_symm 3 1] at ht01; rw [hE_symm 3 2] at ht02
    rw [hE_symm 1 0, hE_symm 3 0] at ht10; rw [hE_symm 3 2] at ht12
    rw [hE_symm 2 0, hE_symm 3 0] at ht20; rw [hE_symm 2 1, hE_symm 3 1] at ht21
    let x0 : ℚ := 1 / 2 - a 0
    let x1 : ℚ := 1 / 2 - a 1
    let x2 : ℚ := 1 / 2 - a 2
    have hx0 : 0 < x0 := by dsimp [x0]; linarith [ha_lt_half 0]
    have hx1 : 0 < x1 := by dsimp [x1]; linarith [ha_lt_half 1]
    have hx2 : 0 < x2 := by dsimp [x2]; linarith [ha_lt_half 2]
    have hp01_raw := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 1 by decide) (ha_lt_half 0) ha1_pos (by linarith [ha_mono.1, ha_mono.2.2])
    have hp02_raw := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 2 by decide) (ha_lt_half 0) ha2_pos (by linarith [ha_mono.2.1])
    have hp01_1 := hdiv_step hx0 hp01_raw
    have hp01_2 := hdiv_step hx1 (col_pair_cut G hH c hn_pos (show (1 : Fin 4) ≠ 0 by decide) (ha_lt_half 1) ha0_pos (by linarith [ha_mono.1, ha_mono.2.2]))
    have hp02_1 := hdiv_step hx0 hp02_raw
    have hp02_2 := hdiv_step hx2 (col_pair_cut G hH c hn_pos (show (2 : Fin 4) ≠ 0 by decide) (ha_lt_half 2) ha0_pos (by linarith [ha_mono.2.1]))
    have hp12_1 := hdiv_step hx1 (col_pair_cut G hH c hn_pos (show (1 : Fin 4) ≠ 2 by decide) (ha_lt_half 1) ha2_pos h4A_strict.le)
    have hp12_2 := hdiv_step hx2 (col_pair_cut G hH c hn_pos (show (2 : Fin 4) ≠ 1 by decide) (ha_lt_half 2) ha1_pos (by linarith))
    change (n : ℚ) ^ 2 * (a 1 / x0) < 50 * E 0 1 at hp01_1
    change (n : ℚ) ^ 2 * (a 0 / x1) < 50 * E 1 0 at hp01_2
    change (n : ℚ) ^ 2 * (a 2 / x0) < 50 * E 0 2 at hp02_1
    change (n : ℚ) ^ 2 * (a 0 / x2) < 50 * E 2 0 at hp02_2
    change (n : ℚ) ^ 2 * (a 2 / x1) < 50 * E 1 2 at hp12_1
    change (n : ℚ) ^ 2 * (a 1 / x2) < 50 * E 2 1 at hp12_2
    rw [hE_symm 1 0] at hp01_2; rw [hE_symm 2 0] at hp02_2; rw [hE_symm 2 1] at hp12_2
    -- Pair sum bound for 4A-low
    have hp01_nat := hpair_nat hp01_raw
    have hp02_nat := hpair_nat hp02_raw
    have hp012_nat : n ^ 2 * (#(Cf 1) + #(Cf 2)) <
        25 * (n - 2 * #(Cf 0)) * (crossEdges G (Cf 0) (Cf 1) + crossEdges G (Cf 0) (Cf 2)) := by
      simp only [mul_add]; omega
    -- Part A: cubic C_3 bound and 11196/100000 density floor
    have ha0_eq : a 0 = 1 - a 1 - a 2 - a 3 := by linarith
    have htri_sum : (n : ℚ) ^ 2 * (2 * (a 0 + a 1 + a 2)) <
        50 * ((1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
          (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2) := by
      have hL : (n : ℚ) ^ 2 * a 1 + (n : ℚ) ^ 2 * a 2 + (n : ℚ) ^ 2 * a 0 +
          (n : ℚ) ^ 2 * a 2 + (n : ℚ) ^ 2 * a 0 + (n : ℚ) ^ 2 * a 1 =
          (n : ℚ) ^ 2 * (2 * (a 0 + a 1 + a 2)) := by ring
      have hR : (a 1 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 1 + E 1 3)) +
          (a 2 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 2 + E 2 3)) +
          (a 0 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 0 1 + E 0 3)) +
          (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 2 3)) +
          (a 0 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 0 2 + E 0 3)) +
          (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 1 2 + E 1 3)) =
          (1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
          (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2 := by rw [ha0_eq]; ring
      linarith
    have hp01 : (n : ℚ) ^ 2 * ((a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2) < 50 * ((a 0 + a 1) * E 0 1) := by
      have hp : 0 < a 0 + a 1 := by linarith
      nlinarith only [hp01_1, hp01_2, hp]
    have hp02 : (n : ℚ) ^ 2 * ((a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2) < 50 * ((a 0 + a 2) * E 0 2) := by
      have hp : 0 < a 0 + a 2 := by linarith
      nlinarith only [hp02_1, hp02_2, hp]
    have hp12 : (n : ℚ) ^ 2 * ((a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2) < 50 * ((a 1 + a 2) * E 1 2) := by
      have hp : 0 < a 1 + a 2 := by linarith
      nlinarith only [hp12_1, hp12_2, hp]
    let s : ℚ := a 0 + a 1 + a 2
    have hs_eq : s = 1 - a 3 := by dsimp [s]; linarith
    have hcomb : (n : ℚ) ^ 2 * (2 * s +
        ((a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
         (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
         (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2)) <
        50 * (1 - 2 * a 3) * (e : ℚ) := by
      have hR : ((1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
          (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2) +
          (a 0 + a 1) * E 0 1 + (a 0 + a 2) * E 0 2 + (a 1 + a 2) * E 1 2 =
          (1 - 2 * a 3) * (E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3) := by rw [ha0_eq]; ring
      rw [← htotE, mul_assoc (50 : ℚ), ← hR]
      dsimp only [s]
      linarith only [htri_sum, hp01, hp02, hp12]
    have hN0 : (s ^ 2 - a 0 ^ 2) / 4 ≤ ((a 0 + a 1) * a 1 + (a 0 + a 2) * a 2) / 2 := by
      dsimp [s]; nlinarith only [sq_nonneg (a 1 - a 2)]
    have hN1 : (s ^ 2 - a 1 ^ 2) / 4 ≤ ((a 0 + a 1) * a 0 + (a 1 + a 2) * a 2) / 2 := by
      dsimp [s]; nlinarith only [sq_nonneg (a 0 - a 2)]
    have hN2 : (s ^ 2 - a 2 ^ 2) / 4 ≤ ((a 0 + a 2) * a 0 + (a 1 + a 2) * a 1) / 2 := by
      dsimp [s]; nlinarith only [sq_nonneg (a 0 - a 1)]
    have hSp_ge : ((s ^ 2 - a 0 ^ 2) / x0 + (s ^ 2 - a 1 ^ 2) / x1 + (s ^ 2 - a 2 ^ 2) / x2) / 4 ≤
        (a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
        (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
        (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2 := by
      have h0 := div_le_div_of_nonneg_right hN0 hx0.le
      have h1 := div_le_div_of_nonneg_right hN1 hx1.le
      have h2 := div_le_div_of_nonneg_right hN2 hx2.le
      have hid : ((a 0 + a 1) * a 1 + (a 0 + a 2) * a 2) / 2 / x0 +
          ((a 0 + a 1) * a 0 + (a 1 + a 2) * a 2) / 2 / x1 +
          ((a 0 + a 2) * a 0 + (a 1 + a 2) * a 1) / 2 / x2 =
          (a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
          (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
          (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2 := by
        field_simp [hx0.ne', hx1.ne', hx2.ne']; ring
      have hdiv4 : ∀ u v : ℚ, u / 4 / v = (u / v) / 4 := fun _ _ => by ring
      rw [hdiv4] at h0 h1 h2; linarith
    have hdecomp : ∀ t x : ℚ, x = 1 / 2 - t → 0 < x → (s ^ 2 - t ^ 2) / x = (t + 1 / 2) + (s ^ 2 - 1 / 4) / x := by
      intro t x hxt hx; rw [div_eq_iff hx.ne', add_mul, div_mul_cancel₀ _ hx.ne', hxt]; ring
    have hSp_eq : 2 * s + ((s ^ 2 - a 0 ^ 2) / x0 + (s ^ 2 - a 1 ^ 2) / x1 + (s ^ 2 - a 2 ^ 2) / x2) / 4 =
        (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (1 / x0 + 1 / x1 + 1 / x2) := by
      rw [hdecomp (a 0) x0 rfl hx0, hdecomp (a 1) x1 rfl hx1, hdecomp (a 2) x2 rfl hx2, hs_eq]
      have h0eq : a 0 = 1 - a 3 - a 1 - a 2 := by linarith
      rw [h0eq]; simp only [div_eq_mul_inv]; ring
    have hinv_lt : (n : ℚ) ^ 2 * ((9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 *
        (1 / x0 + 1 / x1 + 1 / x2)) < 50 * (1 - 2 * a 3) * (e : ℚ) := by
      rw [← hSp_eq]; nlinarith only [hcomb, hSp_ge, hn2]
    have hxs : x0 + x1 + x2 = 1 / 2 + a 3 := by dsimp [x0, x1, x2]; linarith
    have hxsum_pos : 0 < 1 / 2 + a 3 := by linarith
    have hs2_nn : 0 ≤ (1 - a 3) ^ 2 - 1 / 4 := by nlinarith only [ha_lt_half 3]
    have htitu := titu_three' hx0 hx1 hx2
    rw [hxs] at htitu
    have hmain_lt : (n : ℚ) ^ 2 * (3 * (1 - a 3) / (1 / 2 + a 3)) <
        50 * (1 - 2 * a 3) * (e : ℚ) := by
      have hstep1 : 3 * (1 - a 3) / (1 / 2 + a 3) =
          (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (9 / (1 / 2 + a 3)) := by
        have h1 : (9 / (1 / 2 + a 3) : ℚ) * (1 / 2 + a 3) = 9 := div_mul_cancel₀ 9 hxsum_pos.ne'
        rw [div_eq_iff hxsum_pos.ne']
        linear_combination -(((1 - a 3) ^ 2 - 1 / 4) / 4) * h1
      have h1 : 3 * (1 - a 3) / (1 / 2 + a 3) ≤
          (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (1 / x0 + 1 / x1 + 1 / x2) := by
        rw [hstep1]; nlinarith only [htitu, hs2_nn]
      nlinarith only [hinv_lt, h1, hn2]
    have he11196 : 11196 * n ^ 2 < 100000 * e := by
      have hmul := mul_lt_mul_of_pos_right hmain_lt hxsum_pos
      have hcancel : (n : ℚ) ^ 2 * (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) =
          (n : ℚ) ^ 2 * (3 * (1 - a 3)) := by
        have h1 : (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) = 3 * (1 - a 3) :=
          div_mul_cancel₀ _ hxsum_pos.ne'
        linear_combination (n : ℚ) ^ 2 * h1
      rw [hcancel] at hmul
      have hpoly : (2799 / 500 : ℚ) * (1 / 2 + a 3) * (1 - 2 * a 3) < 3 * (1 - a 3) := by
        nlinarith only [sq_nonneg (5598 * a 3 - 750)]
      have he_nn : (0 : ℚ) ≤ (e : ℚ) := Nat.cast_nonneg _
      have hq : (11196 : ℚ) * (n : ℚ) ^ 2 < 100000 * (e : ℚ) := by
        have h1 : (n : ℚ) ^ 2 * (3 * (1 - a 3)) <
            (50 * (e : ℚ)) * ((1 / 2 + a 3) * (1 - 2 * a 3)) := by linarith
        have h2 : (50 * (e : ℚ)) * ((1 / 2 + a 3) * (1 - 2 * a 3)) ≤
            (50 * (e : ℚ)) * (3 * (1 - a 3) / (2799 / 500 : ℚ)) := by
          have : (1 / 2 + a 3) * (1 - 2 * a 3) ≤ 3 * (1 - a 3) / (2799 / 500 : ℚ) := by linarith
          nlinarith only [this, he_nn]
        have h3 : (n : ℚ) ^ 2 * (3 * (1 - a 3)) < (50 * (e : ℚ)) * (3 * (1 - a 3) / (2799 / 500 : ℚ)) :=
          lt_of_lt_of_le h1 h2
        have h1m : 0 < 1 - a 3 := by linarith [ha_lt_half 3]
        nlinarith only [h3, h1m]
      exact_mod_cast hq
    have h4A_exact : 3 * n ^ 3 * (n - #(Cf 3)) < 25 * (n - 2 * #(Cf 3)) * (n + 2 * #(Cf 3)) * e := by
      have hmul := mul_lt_mul_of_pos_right hmain_lt hxsum_pos
      have hcancel : (n : ℚ) ^ 2 * (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) =
          (n : ℚ) ^ 2 * (3 * (1 - a 3)) := by
        have h1 : (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) = 3 * (1 - a 3) :=
          div_mul_cancel₀ _ hxsum_pos.ne'
        linear_combination (n : ℚ) ^ 2 * h1
      rw [hcancel] at hmul
      have hmul2 := mul_lt_mul_of_pos_right hmul hn2
      have ha3n : a 3 * (n : ℚ) = (#(Cf 3) : ℚ) := div_mul_cancel₀ _ hn_pos.ne'
      have hL2 : (n : ℚ) ^ 2 * (3 * (1 - a 3)) * (n : ℚ) ^ 2 =
          3 * (n : ℚ) ^ 3 * ((n : ℚ) - (#(Cf 3) : ℚ)) := by
        linear_combination -(3 * (n : ℚ) ^ 3) * ha3n
      have hR2 : 50 * (1 - 2 * a 3) * (e : ℚ) * (1 / 2 + a 3) * (n : ℚ) ^ 2 =
          25 * ((n : ℚ) - 2 * (#(Cf 3) : ℚ)) * ((n : ℚ) + 2 * (#(Cf 3) : ℚ)) * (e : ℚ) := by
        linear_combination -(100 * (e : ℚ) * (a 3 * (n : ℚ) + (#(Cf 3) : ℚ))) * ha3n
      rw [hL2, hR2] at hmul2
      have hle1 : #(Cf 3) ≤ n := by have := hC_lt_half 3; omega
      have hle2 : 2 * #(Cf 3) ≤ n := by have := hC_lt_half 3; omega
      have hcast : ((3 * n ^ 3 * (n - #(Cf 3)) : ℕ) : ℚ) <
          ((25 * (n - 2 * #(Cf 3)) * (n + 2 * #(Cf 3)) * e : ℕ) : ℚ) := by
        push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]; exact hmul2
      exact_mod_cast hcast
    -- Part B: 5-cut exact tight bounds 26 * a 1 < 9 * n and 2 * n < 13 * a 2
    have ha1_926 : 26 * #(Cf 1) < 9 * n := by
      have hlt : a 1 < 9 / 26 :=
        case4A_partB hn_pos he8q hsum_a ha0_pos ha3_pos ha2_pos ha_mono.2.2 (ha_lt_half 0) (ha_lt_half 1)
          (hE_nn 2 3) htotE ht02 ht12 hp01_1 hp02_1 hp12_1
      have hq : (26 : ℚ) * (#(Cf 1) : ℚ) < 9 * (n : ℚ) := by
        dsimp [a] at hlt; rw [div_lt_iff₀ hn_pos] at hlt; linarith
      exact_mod_cast hq
    have ha2_213 : 2 * n < 13 * #(Cf 2) := by omega
    -- Part C: 6-cut miracle bound 1000 * a 0 < 359 * n
    have ha0_359 : 1000 * #(Cf 0) < 359 * n := by
      have hlt : a 0 < 359 / 1000 :=
        case4A_partC hn_pos he8q hsum_a ha0_pos ha3_pos ha_mono.2.1 (ha_lt_half 0) (ha_lt_half 1)
          (ha_lt_half 3) h4A_strict htotE ht01 ht02 ht12 ht21 hp01_1 hp02_1 hp12_1
      have hq : (1000 : ℚ) * (#(Cf 0) : ℚ) < 359 * (n : ℚ) := by
        dsimp [a] at hlt; rw [div_lt_iff₀ hn_pos] at hlt; linarith
      exact_mod_cast hq
    exact Or.inr ⟨h4B, he11196, h4A_exact, ha0_359, ha1_926, ha2_213, hp012_nat⟩

private lemma case4B_common_bounds {n e du dv r a0 a1 a2 a3 : ℕ}
    (hn : 12 ≤ n) (he8 : 8 * e ≤ n ^ 2) (h4e : 4 * e ≤ n * (du + dv)) (hsumR : du + dv + r = n)
    (hcard : a0 + a1 + a2 + a3 = n) (hsmall : 2 * a0 ≤ n) (hmid : 2 * (a1 + a2) ≤ n)
    (he233 : 233 * n ^ 2 < 2000 * e) (h4B_exact : n ^ 3 * (n - a0) < 50 * a0 * (n - 2 * a0) * e) :
    500 * r < 267 * n ∧ 50 * a0 ^ 2 + 4 * n ^ 2 < 29 * a0 * n ∧
      1000 * a0 < 355 * n ∧ 29 * n < 200 * a3 := by
  have hR267 : 500 * r < 267 * n := by
    have h1 : n * (233 * n) < n * (500 * (du + dv)) := by
      calc
        n * (233 * n) = 233 * n ^ 2 := by ring
        _ < 2000 * e := he233
        _ = 500 * (4 * e) := by ring
        _ ≤ 500 * (n * (du + dv)) := Nat.mul_le_mul_left 500 h4e
        _ = n * (500 * (du + dv)) := by ring
    have : 233 * n < 500 * (du + dv) := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hquad0 : 50 * a0 ^ 2 + 4 * n ^ 2 < 29 * a0 * n := by
    have h1 : 4 * n ^ 3 * (n - a0) < 25 * a0 * (n - 2 * a0) * n ^ 2 := by
      calc
        4 * n ^ 3 * (n - a0) = 4 * (n ^ 3 * (n - a0)) := by ring
        _ < 4 * (50 * a0 * (n - 2 * a0) * e) := by omega
        _ = 25 * a0 * (n - 2 * a0) * (8 * e) := by ring
        _ ≤ 25 * a0 * (n - 2 * a0) * n ^ 2 := Nat.mul_le_mul_left _ he8
    have h2 : 4 * n * (n - a0) < 25 * a0 * (n - 2 * a0) := by
      have hn2p : 0 < n ^ 2 := by positivity
      nlinarith
    have hq1 : (4 : ℚ) * (n : ℚ) * ((n : ℚ) - (a0 : ℚ)) <
        25 * (a0 : ℚ) * ((n : ℚ) - 2 * (a0 : ℚ)) := by
      have hcast : ((4 * n * (n - a0) : ℕ) : ℚ) < ((25 * a0 * (n - 2 * a0) : ℕ) : ℚ) := by
        exact_mod_cast h2
      push_cast [Nat.cast_sub (show a0 ≤ n by omega), Nat.cast_sub hsmall] at hcast
      exact hcast
    have hq2 : (50 : ℚ) * (a0 : ℚ) ^ 2 + 4 * (n : ℚ) ^ 2 < 29 * (a0 : ℚ) * (n : ℚ) := by linarith
    exact_mod_cast hq2
  have ha355 : 1000 * a0 < 355 * n := by
    by_contra! hge
    have h1 : (50 : ℚ) * (a0 : ℚ) ^ 2 + 4 * (n : ℚ) ^ 2 < 29 * (a0 : ℚ) * (n : ℚ) := by
      exact_mod_cast hquad0
    have h2 : (355 : ℚ) * (n : ℚ) ≤ 1000 * (a0 : ℚ) := by exact_mod_cast hge
    have h3 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    nlinarith only [h1, h2, h3]
  have ha3_29 : 29 * n < 200 * a3 := by omega
  exact ⟨hR267, hquad0, ha355, ha3_29⟩

private lemma case4B_low_bounds {n e du dv r a0 a1 a2 a3 s : ℕ}
    (hn : 12 ≤ n) (h4e : 4 * e ≤ n * (du + dv)) (hsumR : du + dv + r = n)
    (hcard : a0 + a1 + a2 + a3 = n) (hsmall : 2 * a0 ≤ n) (h21 : a2 ≤ a1) (h10 : a1 ≤ a0)
    (h4B_exact : n ^ 3 * (n - a0) < 50 * a0 * (n - 2 * a0) * e)
    (htotal : n ^ 2 * (a1 + a2 + a3) < 25 * (n - 2 * a0) * s)
    (hsum0 : 2 * s ≤ a0 * (n - 2 * a0)) :
    200 * a0 < 53 * n ∧ 59 * n ^ 2 < 500 * e ∧ 125 * r < 66 * n ∧ 41 * n < 200 * a3 := by
  have ha53 : 200 * a0 < 53 * n := by
    by_contra! hbig
    let x : ℚ := a0
    let m : ℚ := n
    let sq : ℚ := s
    have ha' : 2 * x ≤ m := by dsimp [x, m]; exact_mod_cast hsmall
    have hbig' : 53 * m ≤ 200 * x := by dsimp [m, x]; exact_mod_cast hbig
    have htotal' : m ^ 2 * (m - x) < 25 * (m - 2 * x) * sq := by
      have hcard' : (a1 : ℚ) + a2 + a3 = m - x := by
        have hc : (a0 : ℚ) + a1 + a2 + a3 = n := by exact_mod_cast hcard
        dsimp [m, x]; linarith
      have hcast : (n : ℚ) ^ 2 * ((a1 : ℚ) + a2 + a3) <
          25 * ((n : ℚ) - 2 * (a0 : ℚ)) * sq := by
        have h : ((n ^ 2 * (a1 + a2 + a3) : ℕ) : ℚ) <
            ((25 * (n - 2 * a0) * s : ℕ) : ℚ) := by exact_mod_cast htotal
        push_cast [Nat.cast_sub hsmall] at h
        exact h
      simpa only [hcard'] using hcast
    have hsum' : 2 * sq ≤ x * (m - 2 * x) := by
      have hcast : ((2 * s : ℕ) : ℚ) ≤ ((a0 * (n - 2 * a0) : ℕ) : ℚ) := by exact_mod_cast hsum0
      push_cast [Nat.cast_sub hsmall] at hcast
      exact hcast
    have hprod : x * (m - 2 * x) ≤ (2491 / 20000 : ℚ) * m ^ 2 := by
      have h1 : 0 ≤ (x - 53 * m / 200) * (2 * x - 47 * m / 100) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith only [h1]
    have hlin : 25 * (2491 / 20000 : ℚ) * (m - 2 * x) ≤ 2 * (m - x) := by linarith
    have hmul1 := mul_le_mul_of_nonneg_left hsum' (show 0 ≤ 25 * (m - 2 * x) by linarith)
    have hmul2 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 25 * (m - 2 * x) by linarith)
    have hmul3 := mul_le_mul_of_nonneg_left hlin (sq_nonneg m)
    linarith only [htotal', hmul1, hmul2, hmul3]
  have he59 : 59 * n ^ 2 < 500 * e := by
    let x : ℚ := (a0 : ℚ) / (n : ℚ)
    have hnp : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    have hx53 : x < 53 / 200 := by
      dsimp [x]; rw [div_lt_iff₀ hnp]
      have : (200 : ℚ) * (a0 : ℚ) < 53 * (n : ℚ) := by exact_mod_cast ha53
      linarith
    have hpoly : 59 * x * (1 - 2 * x) < 10 * (1 - x) := by
      have hid : 10 * (1 - x) - 59 * x * (1 - 2 * x) =
          (53 / 200 - x) * (3773 / 100 - 118 * x) + 31 / 20000 := by ring
      have h1 : 0 < 53 / 200 - x := by linarith
      have h2 : 0 < 3773 / 100 - 118 * x := by linarith
      nlinarith only [hid, h1, h2]
    have hpoly_n : (59 : ℚ) * (a0 : ℚ) * ((n : ℚ) - 2 * (a0 : ℚ)) <
        10 * (n : ℚ) * ((n : ℚ) - (a0 : ℚ)) := by
      have hmul := mul_lt_mul_of_pos_right hpoly (sq_pos_of_pos hnp)
      have hxn : x * (n : ℚ) = (a0 : ℚ) := div_mul_cancel₀ _ hnp.ne'
      have hL : 59 * x * (1 - 2 * x) * (n : ℚ) ^ 2 =
          59 * (a0 : ℚ) * ((n : ℚ) - 2 * (a0 : ℚ)) := by
        linear_combination (59 * (n : ℚ) - 118 * (x * (n : ℚ) + (a0 : ℚ))) * hxn
      have hR : 10 * (1 - x) * (n : ℚ) ^ 2 = 10 * (n : ℚ) * ((n : ℚ) - (a0 : ℚ)) := by
        linear_combination -(10 * (n : ℚ)) * hxn
      linarith
    have hexq : (n : ℚ) ^ 3 * ((n : ℚ) - (a0 : ℚ)) <
        50 * (a0 : ℚ) * ((n : ℚ) - 2 * (a0 : ℚ)) * (e : ℚ) := by
      have hcast : ((n ^ 3 * (n - a0) : ℕ) : ℚ) < ((50 * a0 * (n - 2 * a0) * e : ℕ) : ℚ) := by
        exact_mod_cast h4B_exact
      push_cast [Nat.cast_sub (show a0 ≤ n by omega), Nat.cast_sub hsmall] at hcast
      exact hcast
    have hpos_m : 0 < (n : ℚ) - (a0 : ℚ) := by
      have : (a0 : ℚ) < (n : ℚ) := by exact_mod_cast (show a0 < n by omega)
      linarith
    have he_nn : (0 : ℚ) ≤ (e : ℚ) := Nat.cast_nonneg _
    have hq : (59 : ℚ) * (n : ℚ) ^ 2 < 500 * (e : ℚ) := by
      have h1 : 59 * ((n : ℚ) ^ 3 * ((n : ℚ) - (a0 : ℚ))) <
          59 * (50 * (a0 : ℚ) * ((n : ℚ) - 2 * (a0 : ℚ)) * (e : ℚ)) := by linarith
      have h2 : 59 * (50 * (a0 : ℚ) * ((n : ℚ) - 2 * (a0 : ℚ)) * (e : ℚ)) ≤
          500 * (n : ℚ) * ((n : ℚ) - (a0 : ℚ)) * (e : ℚ) := by
        have hmul := mul_le_mul_of_nonneg_right hpoly_n.le (show (0 : ℚ) ≤ 50 * (e : ℚ) by linarith)
        have hL : (59 * (a0 : ℚ) * ((n : ℚ) - 2 * (a0 : ℚ))) * (50 * (e : ℚ)) =
            59 * (50 * (a0 : ℚ) * ((n : ℚ) - 2 * (a0 : ℚ)) * (e : ℚ)) := by ring
        have hR : (10 * (n : ℚ) * ((n : ℚ) - (a0 : ℚ))) * (50 * (e : ℚ)) =
            500 * (n : ℚ) * ((n : ℚ) - (a0 : ℚ)) * (e : ℚ) := by ring
        linarith
      have h3 : (59 * (n : ℚ) ^ 2) * ((n : ℚ) * ((n : ℚ) - (a0 : ℚ))) <
          (500 * (e : ℚ)) * ((n : ℚ) * ((n : ℚ) - (a0 : ℚ))) := by
        have hL : (59 * (n : ℚ) ^ 2) * ((n : ℚ) * ((n : ℚ) - (a0 : ℚ))) =
            59 * ((n : ℚ) ^ 3 * ((n : ℚ) - (a0 : ℚ))) := by ring
        have hR : (500 * (e : ℚ)) * ((n : ℚ) * ((n : ℚ) - (a0 : ℚ))) =
            500 * (n : ℚ) * ((n : ℚ) - (a0 : ℚ)) * (e : ℚ) := by ring
        linarith
      exact lt_of_mul_lt_mul_right h3 (mul_pos hnp hpos_m).le
    exact_mod_cast hq
  have hR66 : 125 * r < 66 * n := by
    have h1 : n * (59 * n) < n * (125 * (du + dv)) := by
      calc
        n * (59 * n) = 59 * n ^ 2 := by ring
        _ < 500 * e := he59
        _ = 125 * (4 * e) := by ring
        _ ≤ 125 * (n * (du + dv)) := Nat.mul_le_mul_left 125 h4e
        _ = n * (125 * (du + dv)) := by ring
    have : 59 * n < 125 * (du + dv) := Nat.lt_of_mul_lt_mul_left h1
    omega
  have ha3_41 : 41 * n < 200 * a3 := by omega
  exact ⟨ha53, he59, hR66, ha3_41⟩

private lemma case4A_common_bounds {n e du dv r a0 a1 a2 a3 : ℕ}
    (_hn : 12 ≤ n) (h4e : 4 * e ≤ n * (du + dv)) (hsumR : du + dv + r = n)
    (hcard : a0 + a1 + a2 + a3 = n) (_h32 : a3 ≤ a2) (h21 : a2 ≤ a1) (h10 : a1 ≤ a0)
    (hmid : n < 2 * (a1 + a2)) (he11196 : 11196 * n ^ 2 < 100000 * e) :
    6250 * r < 3451 * n ∧ 4 * a3 < n ∧ n < 4 * a1 := by
  have hR3451 : 6250 * r < 3451 * n := by
    have h1 : n * (11196 * n) < n * (25000 * (du + dv)) := by
      calc
        n * (11196 * n) = 11196 * n ^ 2 := by ring
        _ < 100000 * e := he11196
        _ = 25000 * (4 * e) := by ring
        _ ≤ 25000 * (n * (du + dv)) := Nat.mul_le_mul_left 25000 h4e
        _ = n * (25000 * (du + dv)) := by ring
    have : 11196 * n < 25000 * (du + dv) := Nat.lt_of_mul_lt_mul_left h1
    omega
  exact ⟨hR3451, by omega, by omega⟩

private lemma case4A_low_bounds {n a0 a1 a2 a3 b01 b02 s : ℕ}
    (hn : 12 ≤ n) (hcard : a0 + a1 + a2 + a3 = n) (hsmall : 2 * a0 ≤ n)
    (h21 : a2 ≤ a1) (h10 : a1 ≤ a0) (hmid : n < 2 * (a1 + a2))
    (hp012 : n ^ 2 * (a1 + a2) < 25 * (n - 2 * a0) * (b01 + b02))
    (hle_deg : b01 + b02 ≤ s) (hsum0 : 2 * s ≤ a0 * (n - 2 * a0)) :
    40 * a0 < 13 * n ∧ 7 * n < 40 * a2 ∧ n < 10 * a3 := by
  have hbd12 : 2 * n ^ 2 * (a1 + a2) < 25 * a0 * (n - 2 * a0) ^ 2 := by
    have h1 : 2 * n ^ 2 * (a1 + a2) < 25 * (n - 2 * a0) * (2 * s) := by
      have h2 := Nat.mul_le_mul_left (25 * (n - 2 * a0)) (Nat.mul_le_mul_left 2 hle_deg)
      have h3 : 2 * (n ^ 2 * (a1 + a2)) < 2 * (25 * (n - 2 * a0) * (b01 + b02)) := by omega
      calc
        2 * n ^ 2 * (a1 + a2) = 2 * (n ^ 2 * (a1 + a2)) := by ring
        _ < 2 * (25 * (n - 2 * a0) * (b01 + b02)) := h3
        _ = 25 * (n - 2 * a0) * (2 * (b01 + b02)) := by ring
        _ ≤ 25 * (n - 2 * a0) * (2 * s) := h2
    have h4 := Nat.mul_le_mul_left (25 * (n - 2 * a0)) hsum0
    calc
      2 * n ^ 2 * (a1 + a2) < 25 * (n - 2 * a0) * (2 * s) := h1
      _ ≤ 25 * (n - 2 * a0) * (a0 * (n - 2 * a0)) := h4
      _ = 25 * a0 * (n - 2 * a0) ^ 2 := by ring
  have hnp : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  let x : ℚ := (a0 : ℚ) / (n : ℚ)
  have hx_le : x ≤ 1 / 2 := by
    dsimp [x]; rw [div_le_iff₀ hnp]
    have : (2 : ℚ) * (a0 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hsmall
    linarith
  have hxn : x * (n : ℚ) = (a0 : ℚ) := div_mul_cancel₀ _ hnp.ne'
  have ha0_1340 : 40 * a0 < 13 * n := by
    by_contra! hge
    have hx_ge : 13 / 40 ≤ x := by
      dsimp [x]; rw [le_div_iff₀ hnp]
      have : (13 : ℚ) * (n : ℚ) ≤ 40 * (a0 : ℚ) := by exact_mod_cast hge
      linarith
    have hcub_nat : n ^ 3 < 25 * a0 * (n - 2 * a0) ^ 2 := by
      have : n ^ 3 < 2 * n ^ 2 * (a1 + a2) := by
        have hn2p : 0 < n ^ 2 := by positivity
        nlinarith
      omega
    have hcub_q : (1 : ℚ) < 25 * x * (1 - 2 * x) ^ 2 := by
      have hcast : ((n ^ 3 : ℕ) : ℚ) < ((25 * a0 * (n - 2 * a0) ^ 2 : ℕ) : ℚ) := by
        exact_mod_cast hcub_nat
      push_cast [Nat.cast_sub hsmall] at hcast
      have hn3 : (0 : ℚ) < (n : ℚ) ^ 3 := by positivity
      have hR : 25 * x * (1 - 2 * x) ^ 2 * (n : ℚ) ^ 3 =
          25 * (a0 : ℚ) * ((n : ℚ) - 2 * (a0 : ℚ)) ^ 2 := by
        have h1 : (1 - 2 * x) * (n : ℚ) = (n : ℚ) - 2 * (a0 : ℚ) := by
          linear_combination -2 * hxn
        calc
          25 * x * (1 - 2 * x) ^ 2 * (n : ℚ) ^ 3 =
              25 * (x * (n : ℚ)) * ((1 - 2 * x) * (n : ℚ)) ^ 2 := by ring
          _ = 25 * (a0 : ℚ) * ((n : ℚ) - 2 * (a0 : ℚ)) ^ 2 := by rw [hxn, h1]
      nlinarith only [hcast, hn3, hR]
    have hid : 1 - 25 * x * (1 - 2 * x) ^ 2 =
        (x - 13 / 40) * ((x - 1 / 20) * (125 / 2 - 100 * x) + 1 / 16) + 3 / 640 := by ring
    have hpos1 : 0 ≤ x - 13 / 40 := by linarith
    have hpos2 : 0 ≤ (x - 1 / 20) * (125 / 2 - 100 * x) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hcub_q, hid, hpos1, hpos2]
  have ha2_740 : 7 * n < 40 * a2 := by omega
  have ha3_10 : n < 10 * a3 := by
    by_cases h30 : 10 * a0 < 3 * n
    · omega
    · push Not at h30
      have hx30 : 3 / 10 ≤ x := by
        dsimp [x]; rw [le_div_iff₀ hnp]
        have : (3 : ℚ) * (n : ℚ) ≤ 10 * (a0 : ℚ) := by exact_mod_cast h30
        linarith
      have hpoly : 25 * x * (1 - 2 * x) ^ 2 + 2 * x ≤ 9 / 5 := by
        have hid : 9 / 5 - (25 * x * (1 - 2 * x) ^ 2 + 2 * x) =
            (10 * x - 3) * (10 * x - 1) * (3 - 5 * x) / 5 := by ring
        have h1 : 0 ≤ 10 * x - 3 := by linarith
        have h2 : 0 ≤ 10 * x - 1 := by linarith
        have h3 : 0 ≤ 3 - 5 * x := by linarith
        have hprod : 0 ≤ (10 * x - 3) * (10 * x - 1) * (3 - 5 * x) :=
          mul_nonneg (mul_nonneg h1 h2) h3
        linarith
      have hbd_q : 2 * (n : ℚ) ^ 2 * ((a1 : ℚ) + (a2 : ℚ)) <
          25 * (a0 : ℚ) * ((n : ℚ) - 2 * (a0 : ℚ)) ^ 2 := by
        have hcast : ((2 * n ^ 2 * (a1 + a2) : ℕ) : ℚ) <
            ((25 * a0 * (n - 2 * a0) ^ 2 : ℕ) : ℚ) := by exact_mod_cast hbd12
        push_cast [Nat.cast_sub hsmall] at hcast
        exact hcast
      have hscale : 25 * (a0 : ℚ) * ((n : ℚ) - 2 * (a0 : ℚ)) ^ 2 + 2 * (n : ℚ) ^ 2 * (a0 : ℚ) ≤
          (9 / 5 : ℚ) * (n : ℚ) ^ 3 := by
        have h1 : (1 - 2 * x) * (n : ℚ) = (n : ℚ) - 2 * (a0 : ℚ) := by
          linear_combination -2 * hxn
        have hL : (25 * x * (1 - 2 * x) ^ 2 + 2 * x) * (n : ℚ) ^ 3 =
            25 * (a0 : ℚ) * ((n : ℚ) - 2 * (a0 : ℚ)) ^ 2 + 2 * (n : ℚ) ^ 2 * (a0 : ℚ) := by
          calc
            (25 * x * (1 - 2 * x) ^ 2 + 2 * x) * (n : ℚ) ^ 3 =
                25 * (x * (n : ℚ)) * ((1 - 2 * x) * (n : ℚ)) ^ 2 + 2 * (n : ℚ) ^ 2 * (x * (n : ℚ)) := by ring
            _ = 25 * (a0 : ℚ) * ((n : ℚ) - 2 * (a0 : ℚ)) ^ 2 + 2 * (n : ℚ) ^ 2 * (a0 : ℚ) := by rw [hxn, h1]
        have hn3 : (0 : ℚ) ≤ (n : ℚ) ^ 3 := by positivity
        nlinarith only [hpoly, hn3, hL]
      have hsum3 : 2 * (n : ℚ) ^ 2 * ((a0 : ℚ) + (a1 : ℚ) + (a2 : ℚ)) < (9 / 5 : ℚ) * (n : ℚ) ^ 3 := by
        have hEq : 2 * (n : ℚ) ^ 2 * ((a0 : ℚ) + (a1 : ℚ) + (a2 : ℚ)) =
            2 * (n : ℚ) ^ 2 * (a0 : ℚ) + 2 * (n : ℚ) ^ 2 * ((a1 : ℚ) + (a2 : ℚ)) := by ring
        linarith
      have hn2p : (0 : ℚ) < (n : ℚ) ^ 2 := sq_pos_of_pos hnp
      have hlt3 : 10 * ((a0 : ℚ) + (a1 : ℚ) + (a2 : ℚ)) < 9 * (n : ℚ) := by
        nlinarith only [hsum3, hn2p]
      have hnat3 : 10 * (a0 + a1 + a2) < 9 * n := by exact_mod_cast hlt3
      omega
  exact ⟨ha0_1340, ha2_740, ha3_10⟩

end Helpers

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 V _ _ G _ u v _c n e N d E R _p _F _bE
    hTF hn hcol4 hnot3 _he9 he8 hD hmom hα hpair hquad hdeg hmin hsum _hC4
    huv hduv h41 h4e hmax hsumR hR2 hER50 _hR59 hER47 _hRnb hnot3R _hcutp
  classical
  by_contra hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * (G.induce V').edgeSet.ncard > n ^ 2 := by
    intro V' hV'
    by_contra hle; push Not at hle
    exact hno ⟨V', hV', hle⟩
  have hfloor : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0 := by
    intro w hw hmass
    by_contra! hcost
    exact hno (fractional_sparse_half G w hw hmass hcost)
  have hmaxboth : ∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ d x + d y ≤ d u + d v :=
    fun x y hxy => ⟨hsum x y hxy, hmax x y hxy⟩
  obtain ⟨c4, h32, h21, h10, ha3_pos, hcases⟩ :=
    sorted_four_coloring_bounds G (by omega) he8 hH hα hcol4 hnot3
  let C : Fin 4 → Finset V := fun i => univ.filter (fun v => c4 v = i)
  let a : Fin 4 → ℕ := fun i => #(C i)
  have h32' : a 3 ≤ a 2 := h32
  have h21' : a 2 ≤ a 1 := h21
  have h10' : a 1 ≤ a 0 := h10
  have ha3_pos' : 0 < a 3 := ha3_pos
  have hallR := residual_all_pairs G R c4 hnot3R
  have hcard : a 0 + a 1 + a 2 + a 3 = n := by
    have h := col_sum_weight (fun x => c4 x) (fun _ => (1 : ℚ))
    simp only [Fin.sum_univ_four, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    have : ((a 0 + a 1 + a 2 + a 3 : ℕ) : ℚ) = (n : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hC0_lt : 8 * a 0 < 3 * n := by
    have hind : G.IsIndepSet (C 0 : Set V) := fun x hx y hy _ hxy =>
      c4.valid hxy ((mem_filter.mp (mem_coe.mp hx)).2.trans (mem_filter.mp (mem_coe.mp hy)).2.symm)
    have h := hα (C 0 : Set V) hind
    rwa [Set.ncard_coe_finset] at h
  have hsmall : 2 * a 0 ≤ n := by omega
  have hbrow : crossEdges G (C 0) (C 1) + crossEdges G (C 0) (C 2) + crossEdges G (C 0) (C 3) =
      ∑ x ∈ C 0, d x := degree_sum_color_class G c4
  rcases hcases with ⟨hmid, he233, h4B_exact, hpair0⟩ | ⟨hmid, he11196, h4A_exact, ha0_359, ha1_926, ha2_213, hp012⟩
  · have hmid' : 2 * (a 1 + a 2) ≤ n := hmid
    have he233' : 233 * n ^ 2 < 2000 * e := he233
    have h4B_exact' : n ^ 3 * (n - a 0) < 50 * a 0 * (n - 2 * a 0) * e := h4B_exact
    have hpair0' : ∀ i : Fin 4, i ≠ 0 → n ^ 2 * a i < 25 * (n - 2 * a 0) * crossEdges G (C 0) (C i) := hpair0
    obtain ⟨hR267, hquad0, ha355, ha3_29⟩ :=
      case4B_common_bounds hn he8 h4e hsumR hcard hsmall hmid' he233' h4B_exact'
    by_cases hcover : ∃ z ∈ C 0, n ≤ 2 * (a 0 + d z)
    · exact hno (h2 V G u v c4 hTF hn hnot3 he233' he8 hD hmom hquad hα hpair hdeg hmin hmaxboth
        huv hduv h41 h4e hsumR hR2 hR267 hER50 hER47 hnot3R hallR hfloor
        ⟨h32', h21', h10', hmid', hquad0, ha355, ha3_29, h4B_exact', hpair0', hcover,
          fun z hz hcov => codegree_floors G c4 hTF hα hdeg hfloor z hz hcov⟩)
    · have hlowdeg : ∀ z ∈ C 0, 2 * (a 0 + d z) < n := fun z hz =>
        Nat.lt_of_not_ge fun h => hcover ⟨z, hz, h⟩
      have hsum0 : 2 * (∑ x ∈ C 0, d x) ≤ a 0 * (n - 2 * a 0) := by
        rw [mul_sum]
        calc
          (∑ x ∈ C 0, 2 * d x) ≤ ∑ _x ∈ C 0, (n - 2 * a 0) :=
            sum_le_sum fun x hx => by have := hlowdeg x hx; omega
          _ = a 0 * (n - 2 * a 0) := by rw [sum_const, smul_eq_mul]
      have htotal : n ^ 2 * (a 1 + a 2 + a 3) < 25 * (n - 2 * a 0) * (∑ x ∈ C 0, d x) := by
        have hp1 := hpair0' 1 (by decide)
        have hp2 := hpair0' 2 (by decide)
        have hp3 := hpair0' 3 (by decide)
        rw [← hbrow]
        simp only [mul_add]
        linarith only [hp1, hp2, hp3]
      obtain ⟨ha53, he59, hR66, ha3_41⟩ :=
        case4B_low_bounds hn h4e hsumR hcard hsmall h21' h10' h4B_exact' htotal hsum0
      exact hno (h1 V G u v c4 hTF hn hnot3 he59 he8 hD hmom hquad hα hpair hdeg hmin hmaxboth
        huv hduv h41 h4e hsumR hR2 hR66 hER50 hER47 hnot3R hallR hfloor
        ⟨h32', h21', h10', hmid', ha53, ha3_41, h4B_exact', hpair0', hlowdeg⟩)
  · have hmid' : n < 2 * (a 1 + a 2) := hmid
    have he11196' : 11196 * n ^ 2 < 100000 * e := he11196
    have h4A_exact' : 3 * n ^ 3 * (n - a 3) < 25 * (n - 2 * a 3) * (n + 2 * a 3) * e := h4A_exact
    have ha0_359' : 1000 * a 0 < 359 * n := ha0_359
    have ha1_926' : 26 * a 1 < 9 * n := ha1_926
    have ha2_213' : 2 * n < 13 * a 2 := ha2_213
    have hp012' : n ^ 2 * (a 1 + a 2) <
        25 * (n - 2 * a 0) * (crossEdges G (C 0) (C 1) + crossEdges G (C 0) (C 2)) := hp012
    obtain ⟨hR3451, ha3_lt, ha1_gt⟩ :=
      case4A_common_bounds hn h4e hsumR hcard h32' h21' h10' hmid' he11196'
    by_cases hcover : ∃ z ∈ C 0, n ≤ 2 * (a 0 + d z)
    · exact hno (h4 V G u v c4 hTF hn hnot3 he11196' he8 hD hmom hquad hα hpair hdeg hmin hmaxboth
        huv hduv h41 h4e hsumR hR2 hR3451 hER50 hER47 hnot3R hallR hfloor
        ⟨h32', h21', h10', hmid', ha3_pos', ha3_lt, ha1_gt, ha0_359', ha1_926', ha2_213', h4A_exact',
          hcover, fun z hz hcov => codegree_floors G c4 hTF hα hdeg hfloor z hz hcov⟩)
    · have hlowdeg : ∀ z ∈ C 0, 2 * (a 0 + d z) < n := fun z hz =>
        Nat.lt_of_not_ge fun h => hcover ⟨z, hz, h⟩
      have hsum0 : 2 * (∑ x ∈ C 0, d x) ≤ a 0 * (n - 2 * a 0) := by
        rw [mul_sum]
        calc
          (∑ x ∈ C 0, 2 * d x) ≤ ∑ _x ∈ C 0, (n - 2 * a 0) :=
            sum_le_sum fun x hx => by have := hlowdeg x hx; omega
          _ = a 0 * (n - 2 * a 0) := by rw [sum_const, smul_eq_mul]
      have hle_deg : crossEdges G (C 0) (C 1) + crossEdges G (C 0) (C 2) ≤ ∑ x ∈ C 0, d x := by
        rw [← hbrow]; exact Nat.le_add_right _ _
      obtain ⟨ha0_1340, ha2_740, ha3_10⟩ :=
        case4A_low_bounds hn hcard hsmall h21' h10' hmid' hp012' hle_deg hsum0
      exact hno (h3 V G u v c4 hTF hn hnot3 he11196' he8 hD hmom hquad hα hpair hdeg hmin hmaxboth
        huv hduv h41 h4e hsumR hR2 hR3451 hER50 hER47 hnot3R hallR hfloor
        ⟨h32', h21', h10', hmid', ha1_gt, ha0_1340, ha2_740, ha3_10, ha3_lt, h4A_exact', hlowdeg⟩)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
