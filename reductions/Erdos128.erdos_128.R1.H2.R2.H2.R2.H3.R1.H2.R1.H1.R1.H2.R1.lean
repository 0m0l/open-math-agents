import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2.R1.H1.R1.H2

/-!
# Erdős 128, Case B Maximal 3-Partite Core (`...H1.R1.H2`), Stage 2:
# Full Closure of `MONO ∧ RAINBOW` Triple-Sub-Half and 3-Way Covering-Triple Stratification
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (col : V → Fin 3),
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {v | col v = i}
    let p : Fin 3 → ℕ := fun i => (P i).ncard
    let N := H.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := H.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (H.induce W).edgeSet.ncard
    H.CliqueFree 3 → (∀ u v, H.Adj u v → col u ≠ col v) →
    (∀ u v, col u ≠ col v → ¬ H.Adj u v → ∃ w, H.Adj u w ∧ H.Adj v w) →
    12 ≤ n → 3 * n ^ 2 < 25 * e → 100 * e < 13 * n ^ 2 →
    (∀ I, H.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S, (H.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → 100 * p 0 < 37 * n → 13 * n < 50 * p 2 →
    (∀ v, col v = 2 → (∃ u, col u = 0 ∧ H.Adj u v) ∧ (∃ u, col u = 1 ∧ H.Adj u v)) →
    (∀ i j, i ≠ j → p j * n ^ 2 < 25 * (n - 2 * p i) * eW (P i ∪ P j)) →
    n * p 2 < 5 * (n - 2 * p 0) * (n - 2 * p 1) →
    n ^ 3 * (n - p 0) < 50 * p 0 * (n - 2 * p 0) * e →
    (∃ w : Fin 6 → V, (∀ i, (col (w i)).val = i.val % 3) ∧ (∀ i, H.Adj (w i) (w (i + 1))) ∧
      (∀ i j, H.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1) ∧
      (∀ u, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2) ∧ (∑ i : Fin 6, d (w i) ≤ 2 * n)) →
    (∀ u w, ¬ H.Adj u w → 2 * (N u ∪ N w).ncard < n) →
    (∃ v, 1000 * d v < 301 * n) →
    (∃ u w, H.Adj u w ∧ n ≤ 2 * (d u + d w)) →
    (∃ a b c, a ≠ b ∧ col a = col b ∧ col c ≠ col a ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (∀ a b c, col a = col b → col a = col c → 2 * (N a ∪ N b ∪ N c).ncard < n) →
    (∃ a b c, col a ≠ col b ∧ col a ≠ col c ∧ col b ≠ col c ∧ ¬ H.Adj a b ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H2`: `MONO-only` Case B maximal 3-partite sliver (`2000 * e < 247 * n^2`, `20 * |P_0| < 7 * n`, `3 * n < 10 * |P_2|`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (col : V → Fin 3),
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {v | col v = i}
    let p : Fin 3 → ℕ := fun i => (P i).ncard
    let N := H.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := H.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (H.induce W).edgeSet.ncard
    H.CliqueFree 3 → (∀ u v, H.Adj u v → col u ≠ col v) →
    (∀ u v, col u ≠ col v → ¬ H.Adj u v → ∃ w, H.Adj u w ∧ H.Adj v w) →
    12 ≤ n → 3 * n ^ 2 < 25 * e → 2000 * e < 247 * n ^ 2 →
    (∀ I, H.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S, (H.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → 20 * p 0 < 7 * n → 3 * n < 10 * p 2 →
    (∀ v, col v = 2 → (∃ u, col u = 0 ∧ H.Adj u v) ∧ (∃ u, col u = 1 ∧ H.Adj u v)) →
    (∀ i j, i ≠ j → p j * n ^ 2 < 25 * (n - 2 * p i) * eW (P i ∪ P j)) →
    n * p 2 < 5 * (n - 2 * p 0) * (n - 2 * p 1) →
    n ^ 3 * (n - p 0) < 50 * p 0 * (n - 2 * p 0) * e →
    (∃ w : Fin 6 → V, (∀ i, (col (w i)).val = i.val % 3) ∧ (∀ i, H.Adj (w i) (w (i + 1))) ∧
      (∀ i j, H.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1) ∧
      (∀ u, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2) ∧ (∑ i : Fin 6, d (w i) ≤ 2 * n)) →
    (∀ u w, ¬ H.Adj u w → 2 * (N u ∪ N w).ncard < n) →
    (∃ v, 1000 * d v < 301 * n) →
    (∃ u w, H.Adj u w ∧ n ≤ 2 * (d u + d w)) →
    (∃ a b c, a ≠ b ∧ col a = col b ∧ col c ≠ col a ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (∃ a b c, col a = col b ∧ col a = col c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (∀ a b c, col a ≠ col b → col a ≠ col c → col b ≠ col c → ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c → 2 * (N a ∪ N b ∪ N c).ncard < n) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H3`: `BOTH MONO ∧ RAINBOW` Case B maximal 3-partite core (`25 * e < 4 * n^2`, `δ < 301/1000 n`). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (col : V → Fin 3),
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {v | col v = i}
    let p : Fin 3 → ℕ := fun i => (P i).ncard
    let N := H.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := H.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (H.induce W).edgeSet.ncard
    H.CliqueFree 3 → (∀ u v, H.Adj u v → col u ≠ col v) →
    (∀ u v, col u ≠ col v → ¬ H.Adj u v → ∃ w, H.Adj u w ∧ H.Adj v w) →
    12 ≤ n → 3 * n ^ 2 < 25 * e → 25 * e < 4 * n ^ 2 →
    (∀ I, H.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S, (H.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → n < 5 * p 2 →
    (∀ v, col v = 2 → (∃ u, col u = 0 ∧ H.Adj u v) ∧ (∃ u, col u = 1 ∧ H.Adj u v)) →
    (∀ i j, i ≠ j → p j * n ^ 2 < 25 * (n - 2 * p i) * eW (P i ∪ P j)) →
    n * p 2 < 5 * (n - 2 * p 0) * (n - 2 * p 1) →
    n ^ 3 * (n - p 0) < 50 * p 0 * (n - 2 * p 0) * e →
    (∃ w : Fin 6 → V, (∀ i, (col (w i)).val = i.val % 3) ∧ (∀ i, H.Adj (w i) (w (i + 1))) ∧
      (∀ i j, H.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1) ∧
      (∀ u, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2) ∧ (∑ i : Fin 6, d (w i) ≤ 2 * n)) →
    (∀ u w, ¬ H.Adj u w → 2 * (N u ∪ N w).ncard < n) →
    (∃ v, 1000 * d v < 301 * n) →
    (∃ u w, H.Adj u w ∧ n ≤ 2 * (d u + d w)) →
    (∃ a b c, a ≠ b ∧ col a = col b ∧ col c ≠ col a ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (∃ a b c, col a = col b ∧ col a = col c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (∃ a b c, col a ≠ col b ∧ col a ≠ col c ∧ col b ≠ col c ∧ ¬ H.Adj a b ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2


namespace FlagEngine

/- ## Section 3: 71-Orbit `S_3`-Symmetric 3-Colored 5-Vertex Flag Algebra Engine -/

/-- A map `Fin 3 → Fin 3` packed as 3 fields for fast kernel reduction. -/
private structure ColPerm3 where
  q0 : Fin 3
  q1 : Fin 3
  q2 : Fin 3
  deriving DecidableEq

private def ColPerm3.apply (p : ColPerm3) (c : Fin 3) : Fin 3 :=
  match c.val with
  | 0 => p.q0 | 1 => p.q1 | _ => p.q2

private def ColPerm3.isBij (p : ColPerm3) : Bool :=
  p.q0 != p.q1 && p.q0 != p.q2 && p.q1 != p.q2

private def ColPerm3.ofEquiv (π : Equiv.Perm (Fin 3)) : ColPerm3 :=
  ⟨π 0, π 1, π 2⟩

private def allColPerms3 : List ColPerm3 := [
  ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 0, 2⟩, ⟨1, 2, 0⟩, ⟨2, 0, 1⟩, ⟨2, 1, 0⟩
]

/-- A map `Fin 5 → Fin 5` packed as 5 fields for fast kernel reduction. -/
private structure Perm5 where
  p0 : Fin 5
  p1 : Fin 5
  p2 : Fin 5
  p3 : Fin 5
  p4 : Fin 5
  deriving DecidableEq

private def Perm5.apply (p : Perm5) (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => p.p0 | 1 => p.p1 | 2 => p.p2 | 3 => p.p3 | _ => p.p4

private def Perm5.isBij (p : Perm5) : Bool :=
  p.p0 != p.p1 && p.p0 != p.p2 && p.p0 != p.p3 && p.p0 != p.p4 &&
  p.p1 != p.p2 && p.p1 != p.p3 && p.p1 != p.p4 &&
  p.p2 != p.p3 && p.p2 != p.p4 && p.p3 != p.p4

private def Perm5.ofEquiv (σ : Equiv.Perm (Fin 5)) : Perm5 :=
  ⟨σ 0, σ 1, σ 2, σ 3, σ 4⟩

private def allPerms5 : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 2, 4, 3⟩, ⟨0, 1, 3, 2, 4⟩, ⟨0, 1, 3, 4, 2⟩, ⟨0, 1, 4, 2, 3⟩, ⟨0, 1, 4, 3, 2⟩,
  ⟨0, 2, 1, 3, 4⟩, ⟨0, 2, 1, 4, 3⟩, ⟨0, 2, 3, 1, 4⟩, ⟨0, 2, 3, 4, 1⟩, ⟨0, 2, 4, 1, 3⟩, ⟨0, 2, 4, 3, 1⟩,
  ⟨0, 3, 1, 2, 4⟩, ⟨0, 3, 1, 4, 2⟩, ⟨0, 3, 2, 1, 4⟩, ⟨0, 3, 2, 4, 1⟩, ⟨0, 3, 4, 1, 2⟩, ⟨0, 3, 4, 2, 1⟩,
  ⟨0, 4, 1, 2, 3⟩, ⟨0, 4, 1, 3, 2⟩, ⟨0, 4, 2, 1, 3⟩, ⟨0, 4, 2, 3, 1⟩, ⟨0, 4, 3, 1, 2⟩, ⟨0, 4, 3, 2, 1⟩,
  ⟨1, 0, 2, 3, 4⟩, ⟨1, 0, 2, 4, 3⟩, ⟨1, 0, 3, 2, 4⟩, ⟨1, 0, 3, 4, 2⟩, ⟨1, 0, 4, 2, 3⟩, ⟨1, 0, 4, 3, 2⟩,
  ⟨1, 2, 0, 3, 4⟩, ⟨1, 2, 0, 4, 3⟩, ⟨1, 2, 3, 0, 4⟩, ⟨1, 2, 3, 4, 0⟩, ⟨1, 2, 4, 0, 3⟩, ⟨1, 2, 4, 3, 0⟩,
  ⟨1, 3, 0, 2, 4⟩, ⟨1, 3, 0, 4, 2⟩, ⟨1, 3, 2, 0, 4⟩, ⟨1, 3, 2, 4, 0⟩, ⟨1, 3, 4, 0, 2⟩, ⟨1, 3, 4, 2, 0⟩,
  ⟨1, 4, 0, 2, 3⟩, ⟨1, 4, 0, 3, 2⟩, ⟨1, 4, 2, 0, 3⟩, ⟨1, 4, 2, 3, 0⟩, ⟨1, 4, 3, 0, 2⟩, ⟨1, 4, 3, 2, 0⟩,
  ⟨2, 0, 1, 3, 4⟩, ⟨2, 0, 1, 4, 3⟩, ⟨2, 0, 3, 1, 4⟩, ⟨2, 0, 3, 4, 1⟩, ⟨2, 0, 4, 1, 3⟩, ⟨2, 0, 4, 3, 1⟩,
  ⟨2, 1, 0, 3, 4⟩, ⟨2, 1, 0, 4, 3⟩, ⟨2, 1, 3, 0, 4⟩, ⟨2, 1, 3, 4, 0⟩, ⟨2, 1, 4, 0, 3⟩, ⟨2, 1, 4, 3, 0⟩,
  ⟨2, 3, 0, 1, 4⟩, ⟨2, 3, 0, 4, 1⟩, ⟨2, 3, 1, 0, 4⟩, ⟨2, 3, 1, 4, 0⟩, ⟨2, 3, 4, 0, 1⟩, ⟨2, 3, 4, 1, 0⟩,
  ⟨2, 4, 0, 1, 3⟩, ⟨2, 4, 0, 3, 1⟩, ⟨2, 4, 1, 0, 3⟩, ⟨2, 4, 1, 3, 0⟩, ⟨2, 4, 3, 0, 1⟩, ⟨2, 4, 3, 1, 0⟩,
  ⟨3, 0, 1, 2, 4⟩, ⟨3, 0, 1, 4, 2⟩, ⟨3, 0, 2, 1, 4⟩, ⟨3, 0, 2, 4, 1⟩, ⟨3, 0, 4, 1, 2⟩, ⟨3, 0, 4, 2, 1⟩,
  ⟨3, 1, 0, 2, 4⟩, ⟨3, 1, 0, 4, 2⟩, ⟨3, 1, 2, 0, 4⟩, ⟨3, 1, 2, 4, 0⟩, ⟨3, 1, 4, 0, 2⟩, ⟨3, 1, 4, 2, 0⟩,
  ⟨3, 2, 0, 1, 4⟩, ⟨3, 2, 0, 4, 1⟩, ⟨3, 2, 1, 0, 4⟩, ⟨3, 2, 1, 4, 0⟩, ⟨3, 2, 4, 0, 1⟩, ⟨3, 2, 4, 1, 0⟩,
  ⟨3, 4, 0, 1, 2⟩, ⟨3, 4, 0, 2, 1⟩, ⟨3, 4, 1, 0, 2⟩, ⟨3, 4, 1, 2, 0⟩, ⟨3, 4, 2, 0, 1⟩, ⟨3, 4, 2, 1, 0⟩,
  ⟨4, 0, 1, 2, 3⟩, ⟨4, 0, 1, 3, 2⟩, ⟨4, 0, 2, 1, 3⟩, ⟨4, 0, 2, 3, 1⟩, ⟨4, 0, 3, 1, 2⟩, ⟨4, 0, 3, 2, 1⟩,
  ⟨4, 1, 0, 2, 3⟩, ⟨4, 1, 0, 3, 2⟩, ⟨4, 1, 2, 0, 3⟩, ⟨4, 1, 2, 3, 0⟩, ⟨4, 1, 3, 0, 2⟩, ⟨4, 1, 3, 2, 0⟩,
  ⟨4, 2, 0, 1, 3⟩, ⟨4, 2, 0, 3, 1⟩, ⟨4, 2, 1, 0, 3⟩, ⟨4, 2, 1, 3, 0⟩, ⟨4, 2, 3, 0, 1⟩, ⟨4, 2, 3, 1, 0⟩,
  ⟨4, 3, 0, 1, 2⟩, ⟨4, 3, 0, 2, 1⟩, ⟨4, 3, 1, 0, 2⟩, ⟨4, 3, 1, 2, 0⟩, ⟨4, 3, 2, 0, 1⟩, ⟨4, 3, 2, 1, 0⟩
]

/-- A 3-colored 5-vertex labeled graph packed as 5 colors and 10 edge bits. -/
private structure CG5 where
  c0 : Fin 3
  c1 : Fin 3
  c2 : Fin 3
  c3 : Fin 3
  c4 : Fin 3
  ab : Bool
  ac : Bool
  ad : Bool
  ae : Bool
  bc : Bool
  bd : Bool
  be : Bool
  cd : Bool
  ce : Bool
  de : Bool
  deriving DecidableEq

private def colCG5 (g : CG5) (i : Fin 5) : Fin 3 :=
  match i.val with
  | 0 => g.c0 | 1 => g.c1 | 2 => g.c2 | 3 => g.c3 | _ => g.c4

private def edgeCG5 (g : CG5) (i j : Fin 5) : Bool :=
  match i.val with
  | 0 => match j.val with | 1 => g.ab | 2 => g.ac | 3 => g.ad | 4 => g.ae | _ => false
  | 1 => match j.val with | 0 => g.ab | 2 => g.bc | 3 => g.bd | 4 => g.be | _ => false
  | 2 => match j.val with | 0 => g.ac | 1 => g.bc | 3 => g.cd | 4 => g.ce | _ => false
  | 3 => match j.val with | 0 => g.ad | 1 => g.bd | 2 => g.cd | 4 => g.de | _ => false
  | _ => match j.val with | 0 => g.ae | 1 => g.be | 2 => g.ce | 3 => g.de | _ => false

private def permCG5 (cp : ColPerm3) (vp : Perm5) (g : CG5) : CG5 :=
  ⟨cp.apply (colCG5 g vp.p0), cp.apply (colCG5 g vp.p1), cp.apply (colCG5 g vp.p2),
   cp.apply (colCG5 g vp.p3), cp.apply (colCG5 g vp.p4),
   edgeCG5 g vp.p0 vp.p1, edgeCG5 g vp.p0 vp.p2, edgeCG5 g vp.p0 vp.p3, edgeCG5 g vp.p0 vp.p4,
   edgeCG5 g vp.p1 vp.p2, edgeCG5 g vp.p1 vp.p3, edgeCG5 g vp.p1 vp.p4,
   edgeCG5 g vp.p2 vp.p3, edgeCG5 g vp.p2 vp.p4, edgeCG5 g vp.p3 vp.p4⟩

private def isValidCG5 (g : CG5) : Bool :=
  (!g.ab || g.c0 != g.c1) && (!g.ac || g.c0 != g.c2) && (!g.ad || g.c0 != g.c3) &&
  (!g.ae || g.c0 != g.c4) && (!g.bc || g.c1 != g.c2) && (!g.bd || g.c1 != g.c3) &&
  (!g.be || g.c1 != g.c4) && (!g.cd || g.c2 != g.c3) && (!g.ce || g.c2 != g.c4) &&
  (!g.de || g.c3 != g.c4) &&
  !(g.ab && g.ac && g.bc) && !(g.ab && g.ad && g.bd) && !(g.ab && g.ae && g.be) &&
  !(g.ac && g.ad && g.cd) && !(g.ac && g.ae && g.ce) && !(g.ad && g.ae && g.de) &&
  !(g.bc && g.bd && g.cd) && !(g.bc && g.be && g.ce) && !(g.bd && g.be && g.de) &&
  !(g.cd && g.ce && g.de)

private def maskCG5 {V : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (v : Fin 5 → V) : CG5 :=
  ⟨col (v 0), col (v 1), col (v 2), col (v 3), col (v 4),
   decide (H.Adj (v 0) (v 1)), decide (H.Adj (v 0) (v 2)), decide (H.Adj (v 0) (v 3)),
   decide (H.Adj (v 0) (v 4)), decide (H.Adj (v 1) (v 2)), decide (H.Adj (v 1) (v 3)),
   decide (H.Adj (v 1) (v 4)), decide (H.Adj (v 2) (v 3)), decide (H.Adj (v 2) (v 4)),
   decide (H.Adj (v 3) (v 4))⟩

lemma colCG5_maskCG5 {V : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (v : Fin 5 → V) (i : Fin 5) :
    colCG5 (maskCG5 H col v) i = col (v i) := by
  fin_cases i <;> rfl

lemma edgeCG5_maskCG5 {V : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (v : Fin 5 → V) (i j : Fin 5) :
    edgeCG5 (maskCG5 H col v) i j = decide (H.Adj (v i) (v j)) := by
  fin_cases i <;> fin_cases j <;>
    dsimp only [edgeCG5, maskCG5] <;>
    first
    | rfl
    | exact (decide_eq_false (H.loopless.irrefl _)).symm
    | exact decide_eq_decide.mpr (H.adj_comm _ _)

lemma permCG5_maskCG5 {V : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (v : Fin 5 → V) (cp : ColPerm3) (vp : Perm5) :
    permCG5 cp vp (maskCG5 H col v) = maskCG5 H (cp.apply ∘ col) (v ∘ vp.apply) := by
  simp only [permCG5, colCG5_maskCG5, edgeCG5_maskCG5]
  rfl

lemma isValidCG5_maskCG5 {V : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (v : Fin 5 → V) : isValidCG5 (maskCG5 H col v) = true := by
  have hcol_ok : ∀ i j : Fin 5,
      (!(decide (H.Adj (v i) (v j))) || (col (v i) != col (v j))) = true := by
    intro i j
    by_cases h : H.Adj (v i) (v j)
    · simp [h, hcol _ _ h]
    · simp [h]
  have htf_ok : ∀ i j k : Fin 5,
      (!(decide (H.Adj (v i) (v j)) && decide (H.Adj (v i) (v k)) &&
        decide (H.Adj (v j) (v k)))) = true := by
    intro i j k
    by_cases h1 : H.Adj (v i) (v j) <;> by_cases h2 : H.Adj (v i) (v k) <;>
      by_cases h3 : H.Adj (v j) (v k)
    · exact (not_adj_of_cliqueFree_three hTF h1 h3 h2).elim
    all_goals simp [h1, h2, h3]
  unfold isValidCG5 maskCG5
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcol_ok 0 1, hcol_ok 0 2⟩, hcol_ok 0 3⟩, hcol_ok 0 4⟩,
    hcol_ok 1 2⟩, hcol_ok 1 3⟩, hcol_ok 1 4⟩, hcol_ok 2 3⟩, hcol_ok 2 4⟩, hcol_ok 3 4⟩,
    htf_ok 0 1 2⟩, htf_ok 0 1 3⟩, htf_ok 0 1 4⟩, htf_ok 0 2 3⟩, htf_ok 0 2 4⟩,
    htf_ok 0 3 4⟩, htf_ok 1 2 3⟩, htf_ok 1 2 4⟩, htf_ok 1 3 4⟩, htf_ok 2 3 4⟩

private def partCols (pid : Fin 5) : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  match pid.val with
  | 0 => (0, 0, 0, 0, 0)
  | 1 => (0, 0, 0, 0, 1)
  | 2 => (0, 0, 0, 1, 1)
  | 3 => (0, 0, 0, 1, 2)
  | _ => (0, 0, 1, 1, 2)

private def canon71 (k : Nat) : CG5 :=
  match k with
  | 0 => ⟨0, 0, 0, 0, 0, false, false, false, false, false, false, false, false, false, false⟩
  | 1 => ⟨0, 0, 0, 0, 1, false, false, false, false, false, false, false, false, false, false⟩
  | 2 => ⟨0, 0, 0, 0, 1, false, false, false, false, false, false, false, false, false, true⟩
  | 3 => ⟨0, 0, 0, 0, 1, false, false, false, false, false, false, false, false, true, true⟩
  | 4 => ⟨0, 0, 0, 0, 1, false, false, false, false, false, false, true, false, true, true⟩
  | 5 => ⟨0, 0, 0, 0, 1, false, false, false, true, false, false, true, false, true, true⟩
  | 6 => ⟨0, 0, 0, 1, 1, false, false, false, false, false, false, false, false, false, false⟩
  | 7 => ⟨0, 0, 0, 1, 1, false, false, false, false, false, false, false, false, true, false⟩
  | 8 => ⟨0, 0, 0, 1, 1, false, false, false, false, false, false, false, true, true, false⟩
  | 9 => ⟨0, 0, 0, 1, 1, false, false, false, false, false, false, true, false, true, false⟩
  | 10 => ⟨0, 0, 0, 1, 1, false, false, false, false, false, false, true, true, false, false⟩
  | 11 => ⟨0, 0, 0, 1, 1, false, false, false, false, false, false, true, true, true, false⟩
  | 12 => ⟨0, 0, 0, 1, 1, false, false, false, false, false, true, true, true, true, false⟩
  | 13 => ⟨0, 0, 0, 1, 1, false, false, false, true, false, false, true, false, true, false⟩
  | 14 => ⟨0, 0, 0, 1, 1, false, false, false, true, false, false, true, true, false, false⟩
  | 15 => ⟨0, 0, 0, 1, 1, false, false, false, true, false, false, true, true, true, false⟩
  | 16 => ⟨0, 0, 0, 1, 1, false, false, false, true, false, true, false, true, true, false⟩
  | 17 => ⟨0, 0, 0, 1, 1, false, false, false, true, false, true, true, true, true, false⟩
  | 18 => ⟨0, 0, 0, 1, 1, false, false, true, true, false, true, true, true, true, false⟩
  | 19 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, false, false, false, false⟩
  | 20 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, false, false, false, true⟩
  | 21 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, false, false, true, false⟩
  | 22 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, false, false, true, true⟩
  | 23 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, false, true, true, false⟩
  | 24 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, true, false, true, false⟩
  | 25 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, true, false, true, true⟩
  | 26 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, true, true, false, false⟩
  | 27 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, true, true, false, true⟩
  | 28 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, false, true, true, true, false⟩
  | 29 => ⟨0, 0, 0, 1, 2, false, false, false, false, false, true, true, true, true, false⟩
  | 30 => ⟨0, 0, 0, 1, 2, false, false, false, true, false, false, true, false, true, false⟩
  | 31 => ⟨0, 0, 0, 1, 2, false, false, false, true, false, false, true, false, true, true⟩
  | 32 => ⟨0, 0, 0, 1, 2, false, false, false, true, false, false, true, true, false, false⟩
  | 33 => ⟨0, 0, 0, 1, 2, false, false, false, true, false, false, true, true, false, true⟩
  | 34 => ⟨0, 0, 0, 1, 2, false, false, false, true, false, false, true, true, true, false⟩
  | 35 => ⟨0, 0, 0, 1, 2, false, false, false, true, false, true, false, true, true, false⟩
  | 36 => ⟨0, 0, 0, 1, 2, false, false, false, true, false, true, true, true, true, false⟩
  | 37 => ⟨0, 0, 0, 1, 2, false, false, true, true, false, true, true, true, true, false⟩
  | 38 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, false, false, false, false, false⟩
  | 39 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, false, false, false, false, true⟩
  | 40 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, false, false, false, true, true⟩
  | 41 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, false, true, false, false, true⟩
  | 42 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, false, true, false, true, true⟩
  | 43 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, true, false, false, false, false⟩
  | 44 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, true, false, false, false, true⟩
  | 45 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, true, false, false, true, false⟩
  | 46 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, true, false, false, true, true⟩
  | 47 => ⟨0, 0, 1, 1, 2, false, false, false, false, false, true, true, false, true, false⟩
  | 48 => ⟨0, 0, 1, 1, 2, false, false, false, false, true, true, false, false, false, false⟩
  | 49 => ⟨0, 0, 1, 1, 2, false, false, false, false, true, true, false, false, false, true⟩
  | 50 => ⟨0, 0, 1, 1, 2, false, false, false, false, true, true, false, false, true, true⟩
  | 51 => ⟨0, 0, 1, 1, 2, false, false, false, false, true, true, true, false, false, false⟩
  | 52 => ⟨0, 0, 1, 1, 2, false, false, false, true, false, false, true, false, true, true⟩
  | 53 => ⟨0, 0, 1, 1, 2, false, false, false, true, false, true, false, false, true, false⟩
  | 54 => ⟨0, 0, 1, 1, 2, false, false, false, true, false, true, false, false, true, true⟩
  | 55 => ⟨0, 0, 1, 1, 2, false, false, false, true, true, true, false, false, false, false⟩
  | 56 => ⟨0, 0, 1, 1, 2, false, false, false, true, true, true, false, false, false, true⟩
  | 57 => ⟨0, 0, 1, 1, 2, false, false, false, true, true, true, false, false, true, true⟩
  | 58 => ⟨0, 0, 1, 1, 2, false, false, false, true, true, true, true, false, false, false⟩
  | 59 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, false, false, false, false, false⟩
  | 60 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, false, false, false, false, true⟩
  | 61 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, false, false, false, true, true⟩
  | 62 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, false, true, false, false, true⟩
  | 63 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, true, false, false, false, false⟩
  | 64 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, true, false, false, false, true⟩
  | 65 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, true, false, false, true, false⟩
  | 66 => ⟨0, 0, 1, 1, 2, false, false, true, false, true, true, false, false, true, true⟩
  | 67 => ⟨0, 0, 1, 1, 2, false, false, true, true, true, true, false, false, true, false⟩
  | 68 => ⟨0, 0, 1, 1, 2, false, true, true, false, true, true, false, false, false, false⟩
  | 69 => ⟨0, 0, 1, 1, 2, false, true, true, false, true, true, false, false, false, true⟩
  | 70 => ⟨0, 0, 1, 1, 2, false, true, true, false, true, true, false, false, true, true⟩
  | _ => ⟨0, 0, 0, 0, 0, false, false, false, false, false, false, false, false, false, false⟩

private def sortCol5 (c0 c1 c2 c3 c4 : Fin 3) : ColPerm3 × Perm5 × Fin 5 :=
  (match c0.val with | 0 => (match c1.val with | 0 => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) | 1 => (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 1) | _ => (⟨0, 2, 1⟩, ⟨0, 1, 2, 3, 4⟩, 1)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 3)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 3) | _ => (⟨0, 2, 1⟩, ⟨0, 1, 2, 3, 4⟩, 2))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 1, 3, 4, 2⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 3)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 1, 4, 2, 3⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨2, 3, 4, 0, 1⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 1, 4, 2, 3⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨0, 1, 3, 4, 2⟩, 4))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 1, 3, 4, 2⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨0, 1, 3, 4, 2⟩, 3) | _ => (⟨0, 2, 1⟩, ⟨0, 1, 3, 2, 4⟩, 2)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 1, 4, 3, 2⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨0, 1, 3, 4, 2⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 1, 4, 2, 3⟩, 2) | 1 => (⟨0, 2, 1⟩, ⟨0, 1, 2, 3, 4⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨2, 3, 4, 0, 1⟩, 2)))) | 1 => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 2, 3, 4, 1⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨0, 2, 3, 1, 4⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨0, 2, 3, 1, 4⟩, 3)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 2, 4, 1, 3⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨1, 3, 4, 0, 2⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 2, 4, 1, 3⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨0, 2, 1, 4, 3⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨0, 2, 3, 4, 1⟩, 4))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 3, 4, 1, 2⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨1, 2, 4, 0, 3⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨0, 3, 1, 2, 4⟩, 4)) | 1 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨1, 2, 3, 0, 4⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨1, 2, 3, 4, 0⟩, 1) | _ => (⟨1, 0, 2⟩, ⟨1, 2, 3, 0, 4⟩, 3)) | _ => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 4, 1, 2, 3⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨1, 2, 4, 0, 3⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨1, 2, 3, 4, 0⟩, 4))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 3, 4, 1, 2⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨0, 3, 1, 4, 2⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨0, 3, 2, 4, 1⟩, 4)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 4, 1, 3, 2⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨1, 3, 4, 0, 2⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨1, 3, 2, 4, 0⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 4, 2, 3, 1⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨1, 4, 2, 3, 0⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨2, 3, 4, 0, 1⟩, 3)))) | _ => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 2, 3, 4, 1⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨0, 2, 3, 4, 1⟩, 3) | _ => (⟨0, 2, 1⟩, ⟨0, 2, 3, 1, 4⟩, 2)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 2, 4, 3, 1⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨0, 2, 3, 4, 1⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨0, 2, 1, 4, 3⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 2, 4, 1, 3⟩, 2) | 1 => (⟨0, 2, 1⟩, ⟨0, 2, 1, 3, 4⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨1, 3, 4, 0, 2⟩, 2))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 3, 4, 2, 1⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨0, 3, 2, 4, 1⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨0, 3, 1, 4, 2⟩, 4)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨0, 4, 2, 3, 1⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨2, 3, 4, 0, 1⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨2, 3, 1, 4, 0⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 4, 1, 3, 2⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨2, 4, 1, 3, 0⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨1, 3, 4, 0, 2⟩, 3))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 3, 4, 1, 2⟩, 2) | 1 => (⟨0, 2, 1⟩, ⟨0, 3, 1, 2, 4⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨1, 2, 4, 0, 3⟩, 2)) | 1 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨0, 4, 1, 2, 3⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨3, 4, 1, 2, 0⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨1, 2, 4, 0, 3⟩, 3)) | _ => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨1, 2, 3, 0, 4⟩, 2) | 1 => (⟨1, 2, 0⟩, ⟨1, 2, 3, 0, 4⟩, 3) | _ => (⟨1, 2, 0⟩, ⟨1, 2, 3, 4, 0⟩, 1))))) | 1 => (match c1.val with | 0 => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 2, 3, 4, 0⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨1, 2, 3, 0, 4⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨1, 2, 3, 0, 4⟩, 3)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 2, 4, 0, 3⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨0, 3, 4, 1, 2⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 2, 4, 0, 3⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨1, 2, 0, 4, 3⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨1, 2, 3, 4, 0⟩, 4))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 3, 4, 0, 2⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨0, 2, 4, 1, 3⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨1, 3, 0, 2, 4⟩, 4)) | 1 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨0, 2, 3, 1, 4⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨0, 2, 3, 4, 1⟩, 1) | _ => (⟨1, 0, 2⟩, ⟨0, 2, 3, 1, 4⟩, 3)) | _ => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 4, 0, 2, 3⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨0, 2, 4, 1, 3⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨0, 2, 3, 4, 1⟩, 4))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 3, 4, 0, 2⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨1, 3, 0, 4, 2⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨1, 3, 2, 4, 0⟩, 4)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 4, 0, 3, 2⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨0, 3, 4, 1, 2⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨0, 3, 2, 4, 1⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨1, 4, 2, 3, 0⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨0, 4, 2, 3, 1⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨2, 3, 4, 1, 0⟩, 3)))) | 1 => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨2, 3, 4, 0, 1⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨0, 1, 4, 2, 3⟩, 2) | _ => (⟨0, 1, 2⟩, ⟨2, 3, 0, 1, 4⟩, 4)) | 1 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨0, 1, 3, 2, 4⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨0, 1, 3, 4, 2⟩, 1) | _ => (⟨1, 0, 2⟩, ⟨0, 1, 3, 2, 4⟩, 3)) | _ => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨2, 4, 0, 1, 3⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨0, 1, 4, 2, 3⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨0, 1, 3, 4, 2⟩, 4))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨0, 1, 2, 3, 4⟩, 2) | 1 => (⟨1, 0, 2⟩, ⟨0, 1, 2, 4, 3⟩, 1) | _ => (⟨1, 0, 2⟩, ⟨0, 1, 2, 3, 4⟩, 3)) | 1 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨0, 1, 2, 3, 4⟩, 1) | 1 => (⟨1, 0, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) | _ => (⟨2, 0, 1⟩, ⟨0, 1, 2, 3, 4⟩, 1)) | _ => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨0, 1, 2, 4, 3⟩, 3) | 1 => (⟨2, 0, 1⟩, ⟨0, 1, 2, 4, 3⟩, 1) | _ => (⟨2, 0, 1⟩, ⟨0, 1, 2, 3, 4⟩, 2))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨3, 4, 0, 1, 2⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨0, 1, 4, 3, 2⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨0, 1, 2, 4, 3⟩, 4)) | 1 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨0, 1, 3, 4, 2⟩, 3) | 1 => (⟨2, 0, 1⟩, ⟨0, 1, 3, 4, 2⟩, 1) | _ => (⟨2, 0, 1⟩, ⟨0, 1, 3, 2, 4⟩, 2)) | _ => (match c4.val with | 0 => (⟨2, 0, 1⟩, ⟨0, 1, 2, 3, 4⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨0, 1, 4, 2, 3⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨2, 3, 4, 0, 1⟩, 2)))) | _ => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨2, 3, 4, 0, 1⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨2, 3, 0, 4, 1⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨2, 3, 1, 4, 0⟩, 4)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨2, 4, 0, 3, 1⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨0, 3, 4, 2, 1⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨0, 3, 1, 4, 2⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨2, 4, 1, 3, 0⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨0, 4, 1, 3, 2⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨1, 3, 4, 2, 0⟩, 3))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨3, 4, 0, 2, 1⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨0, 2, 4, 3, 1⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨0, 2, 1, 4, 3⟩, 4)) | 1 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨0, 2, 3, 4, 1⟩, 3) | 1 => (⟨2, 0, 1⟩, ⟨0, 2, 3, 4, 1⟩, 1) | _ => (⟨2, 0, 1⟩, ⟨0, 2, 3, 1, 4⟩, 2)) | _ => (match c4.val with | 0 => (⟨2, 0, 1⟩, ⟨0, 2, 1, 3, 4⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨0, 2, 4, 1, 3⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨1, 3, 4, 0, 2⟩, 2))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨3, 4, 1, 2, 0⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨0, 4, 1, 2, 3⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨1, 2, 4, 3, 0⟩, 3)) | 1 => (match c4.val with | 0 => (⟨2, 0, 1⟩, ⟨0, 3, 1, 2, 4⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨0, 3, 4, 1, 2⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨1, 2, 4, 0, 3⟩, 2)) | _ => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨1, 2, 3, 4, 0⟩, 3) | 1 => (⟨2, 1, 0⟩, ⟨1, 2, 3, 0, 4⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨1, 2, 3, 4, 0⟩, 1))))) | _ => (match c1.val with | 0 => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨1, 2, 3, 4, 0⟩, 1) | 1 => (⟨0, 1, 2⟩, ⟨1, 2, 3, 4, 0⟩, 3) | _ => (⟨0, 2, 1⟩, ⟨1, 2, 3, 0, 4⟩, 2)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 2, 4, 3, 0⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨1, 2, 3, 4, 0⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨1, 2, 0, 4, 3⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨1, 2, 4, 0, 3⟩, 2) | 1 => (⟨0, 2, 1⟩, ⟨1, 2, 0, 3, 4⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 3, 4, 1, 2⟩, 2))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 3, 4, 2, 0⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨1, 3, 2, 4, 0⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨1, 3, 0, 4, 2⟩, 4)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨1, 4, 2, 3, 0⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨2, 3, 4, 1, 0⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨2, 3, 0, 4, 1⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨1, 4, 0, 3, 2⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨2, 4, 0, 3, 1⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 3, 4, 1, 2⟩, 3))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨1, 3, 4, 0, 2⟩, 2) | 1 => (⟨0, 2, 1⟩, ⟨1, 3, 0, 2, 4⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 2, 4, 1, 3⟩, 2)) | 1 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨1, 4, 0, 2, 3⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨3, 4, 0, 2, 1⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 2, 4, 1, 3⟩, 3)) | _ => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨0, 2, 3, 1, 4⟩, 2) | 1 => (⟨1, 2, 0⟩, ⟨0, 2, 3, 1, 4⟩, 3) | _ => (⟨1, 2, 0⟩, ⟨0, 2, 3, 4, 1⟩, 1)))) | 1 => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨2, 3, 4, 1, 0⟩, 3) | 1 => (⟨0, 1, 2⟩, ⟨2, 3, 1, 4, 0⟩, 4) | _ => (⟨0, 2, 1⟩, ⟨2, 3, 0, 4, 1⟩, 4)) | 1 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨2, 4, 1, 3, 0⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨1, 3, 4, 2, 0⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨1, 3, 0, 4, 2⟩, 4)) | _ => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨2, 4, 0, 3, 1⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨1, 4, 0, 3, 2⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 3, 4, 2, 1⟩, 3))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 1, 2⟩, ⟨3, 4, 1, 2, 0⟩, 4) | 1 => (⟨1, 0, 2⟩, ⟨1, 2, 4, 3, 0⟩, 3) | _ => (⟨2, 0, 1⟩, ⟨1, 2, 0, 4, 3⟩, 4)) | 1 => (match c4.val with | 0 => (⟨1, 0, 2⟩, ⟨1, 2, 3, 4, 0⟩, 3) | 1 => (⟨2, 0, 1⟩, ⟨1, 2, 3, 4, 0⟩, 1) | _ => (⟨2, 0, 1⟩, ⟨1, 2, 3, 0, 4⟩, 2)) | _ => (match c4.val with | 0 => (⟨2, 0, 1⟩, ⟨1, 2, 0, 3, 4⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨1, 2, 4, 0, 3⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨0, 3, 4, 1, 2⟩, 2))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨3, 4, 0, 2, 1⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨1, 4, 0, 2, 3⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 2, 4, 3, 1⟩, 3)) | 1 => (match c4.val with | 0 => (⟨2, 0, 1⟩, ⟨1, 3, 0, 2, 4⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨1, 3, 4, 0, 2⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨0, 2, 4, 1, 3⟩, 2)) | _ => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨0, 2, 3, 4, 1⟩, 3) | 1 => (⟨2, 1, 0⟩, ⟨0, 2, 3, 1, 4⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨0, 2, 3, 4, 1⟩, 1)))) | _ => (match c2.val with | 0 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨2, 3, 4, 0, 1⟩, 2) | 1 => (⟨0, 2, 1⟩, ⟨2, 3, 0, 1, 4⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 1, 4, 2, 3⟩, 2)) | 1 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨2, 4, 0, 1, 3⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨3, 4, 0, 1, 2⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 1, 4, 2, 3⟩, 3)) | _ => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨0, 1, 3, 2, 4⟩, 2) | 1 => (⟨1, 2, 0⟩, ⟨0, 1, 3, 2, 4⟩, 3) | _ => (⟨1, 2, 0⟩, ⟨0, 1, 3, 4, 2⟩, 1))) | 1 => (match c3.val with | 0 => (match c4.val with | 0 => (⟨0, 2, 1⟩, ⟨3, 4, 0, 1, 2⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨2, 4, 0, 1, 3⟩, 4) | _ => (⟨1, 2, 0⟩, ⟨0, 1, 4, 3, 2⟩, 3)) | 1 => (match c4.val with | 0 => (⟨2, 0, 1⟩, ⟨2, 3, 0, 1, 4⟩, 4) | 1 => (⟨2, 0, 1⟩, ⟨2, 3, 4, 0, 1⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨0, 1, 4, 2, 3⟩, 2)) | _ => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨0, 1, 3, 4, 2⟩, 3) | 1 => (⟨2, 1, 0⟩, ⟨0, 1, 3, 2, 4⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨0, 1, 3, 4, 2⟩, 1))) | _ => (match c3.val with | 0 => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨0, 1, 2, 3, 4⟩, 2) | 1 => (⟨1, 2, 0⟩, ⟨0, 1, 2, 3, 4⟩, 3) | _ => (⟨1, 2, 0⟩, ⟨0, 1, 2, 4, 3⟩, 1)) | 1 => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨0, 1, 2, 4, 3⟩, 3) | 1 => (⟨2, 1, 0⟩, ⟨0, 1, 2, 3, 4⟩, 2) | _ => (⟨2, 1, 0⟩, ⟨0, 1, 2, 4, 3⟩, 1)) | _ => (match c4.val with | 0 => (⟨1, 2, 0⟩, ⟨0, 1, 2, 3, 4⟩, 1) | 1 => (⟨2, 1, 0⟩, ⟨0, 1, 2, 3, 4⟩, 1) | _ => (⟨1, 2, 0⟩, ⟨0, 1, 2, 3, 4⟩, 0))))))


lemma sortCol5_ok :
    ∀ c0 c1 c2 c3 c4 : Fin 3,
      let r := sortCol5 c0 c1 c2 c3 c4
      let cp := r.1; let vp := r.2.1; let pid := r.2.2
      let colAt : Fin 5 → Fin 3 := fun i => match i.val with
        | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => c4
      cp.isBij = true ∧ vp.isBij = true ∧
      (cp.apply (colAt vp.p0), cp.apply (colAt vp.p1), cp.apply (colAt vp.p2),
       cp.apply (colAt vp.p3), cp.apply (colAt vp.p4)) = partCols pid := by
  decide +kernel

private def partBuild0 : CG5 := ⟨0, 0, 0, 0, 0, false, false, false, false, false, false, false, false, false, false⟩
private def partCanon0 : ColPerm3 × Perm5 × Nat := (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0)
lemma partCanon0_ok : isValidCG5 partBuild0 = true →
    partCanon0.1.isBij = true ∧ partCanon0.2.1.isBij = true ∧ partCanon0.2.2 < 71 ∧
    permCG5 partCanon0.1 partCanon0.2.1 partBuild0 = canon71 partCanon0.2.2 := by decide +kernel

private def partBuild1 (b0 b1 b2 b3 : Bool) : CG5 := ⟨0, 0, 0, 0, 1, false, false, false, b0, false, false, b1, false, b2, b3⟩
private def partCanon1 (b0 b1 b2 b3 : Bool) : ColPerm3 × Perm5 × Nat :=
  (if b0 then (if b1 then (if b2 then (if b3 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 5) else (⟨0, 1, 2⟩, ⟨3, 0, 1, 2, 4⟩, 4)) else (if b3 then (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 4) else (⟨0, 1, 2⟩, ⟨2, 3, 0, 1, 4⟩, 3))) else (if b2 then (if b3 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 4) else (⟨0, 1, 2⟩, ⟨1, 3, 0, 2, 4⟩, 3)) else (if b3 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 3) else (⟨0, 1, 2⟩, ⟨1, 2, 3, 0, 4⟩, 2)))) else (if b1 then (if b2 then (if b3 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 4) else (⟨0, 1, 2⟩, ⟨0, 3, 1, 2, 4⟩, 3)) else (if b3 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 3) else (⟨0, 1, 2⟩, ⟨0, 2, 3, 1, 4⟩, 2))) else (if b2 then (if b3 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 3) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 2)) else (if b3 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 2) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 1)))))
lemma partCanon1_ok : ∀ b0 b1 b2 b3 : Bool,
    isValidCG5 (partBuild1 b0 b1 b2 b3) = true →
    let r := partCanon1 b0 b1 b2 b3
    r.1.isBij = true ∧ r.2.1.isBij = true ∧ r.2.2 < 71 ∧
    permCG5 r.1 r.2.1 (partBuild1 b0 b1 b2 b3) = canon71 r.2.2 := by decide +kernel

private def partBuild2 (b0 b1 b2 b3 b4 b5 : Bool) : CG5 := ⟨0, 0, 0, 1, 1, false, false, b0, b1, false, b2, b3, b4, b5, false⟩
private def partCanon2 (b0 b1 b2 b3 b4 b5 : Bool) : ColPerm3 × Perm5 × Nat :=
  (if b0 then (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 18) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 4, 3⟩, 17)) else (if b5 then (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 17) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 12))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 4, 3⟩, 17) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 4, 3⟩, 15)) else (if b5 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 4, 3⟩, 16) else (⟨0, 1, 2⟩, ⟨2, 1, 0, 4, 3⟩, 11)))) else (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 17) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 16)) else (if b5 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 15) else (⟨0, 1, 2⟩, ⟨2, 1, 0, 3, 4⟩, 11))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 12) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 4, 3⟩, 11)) else (if b5 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 11) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 8))))) else (if b2 then (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 17) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 4, 3⟩, 15)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 4, 3⟩, 16) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 4, 3⟩, 11))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 15) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 13)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 14) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 4, 3⟩, 9)))) else (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 16) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 4, 3⟩, 14)) else (if b5 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 14) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 4, 3⟩, 10))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 4, 3⟩, 11) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 4, 3⟩, 9)) else (if b5 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 4, 3⟩, 10) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 4, 3⟩, 7)))))) else (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 17) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 16)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 15) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 11))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 16) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 4, 3⟩, 14)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 14) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 10)))) else (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 15) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 14)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 13) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 9))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 11) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 10)) else (if b5 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 9) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 7))))) else (if b2 then (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 12) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 4, 3⟩, 11)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 11) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 8))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 11) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 9)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 10) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 4, 3⟩, 7)))) else (if b3 then (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 11) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 10)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 9) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 7))) else (if b4 then (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 8) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 4, 3⟩, 7)) else (if b5 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 7) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 6)))))))
lemma partCanon2_ok : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    isValidCG5 (partBuild2 b0 b1 b2 b3 b4 b5) = true →
    let r := partCanon2 b0 b1 b2 b3 b4 b5
    r.1.isBij = true ∧ r.2.1.isBij = true ∧ r.2.2 < 71 ∧
    permCG5 r.1 r.2.1 (partBuild2 b0 b1 b2 b3 b4 b5) = canon71 r.2.2 := by decide +kernel

private def partBuild3 (b0 b1 b2 b3 b4 b5 b6 : Bool) : CG5 := ⟨0, 0, 0, 1, 2, false, false, b0, b1, false, b2, b3, b4, b5, b6⟩
private def partCanon3 (b0 b1 b2 b3 b4 b5 b6 : Bool) : ColPerm3 × Perm5 × Nat :=
  (if b0 then (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 37)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨2, 0, 1, 4, 3⟩, 36))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 36)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 29)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨1, 0, 2, 4, 3⟩, 36)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨1, 2, 0, 4, 3⟩, 34))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨2, 1, 0, 3, 4⟩, 35)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨2, 1, 0, 4, 3⟩, 28))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 36)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 35))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 34)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨2, 1, 0, 3, 4⟩, 28)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 29)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨1, 2, 0, 4, 3⟩, 28))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 28)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 23)))))) else (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 36)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨0, 2, 1, 4, 3⟩, 34))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 35)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨2, 0, 1, 4, 3⟩, 28)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 34)) else (if b6 then (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 31) else (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 30))) else (if b5 then (if b6 then (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 33) else (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 32)) else (if b6 then (⟨0, 2, 1⟩, ⟨2, 0, 1, 4, 3⟩, 25) else (⟨0, 2, 1⟩, ⟨2, 0, 1, 4, 3⟩, 24))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 35)) else (if b6 then (⟨0, 2, 1⟩, ⟨0, 2, 1, 4, 3⟩, 33) else (⟨0, 2, 1⟩, ⟨0, 2, 1, 4, 3⟩, 32))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 33) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 32)) else (if b6 then (⟨0, 1, 2⟩, ⟨2, 1, 0, 3, 4⟩, 27) else (⟨0, 1, 2⟩, ⟨2, 1, 0, 3, 4⟩, 26)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨1, 0, 2, 4, 3⟩, 28)) else (if b6 then (⟨0, 2, 1⟩, ⟨1, 0, 2, 4, 3⟩, 25) else (⟨0, 2, 1⟩, ⟨1, 0, 2, 4, 3⟩, 24))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 27) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 26)) else (if b6 then (⟨0, 2, 1⟩, ⟨1, 2, 0, 4, 3⟩, 22) else (⟨0, 2, 1⟩, ⟨1, 2, 0, 4, 3⟩, 21))))))) else (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 36)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 35))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 34)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 28)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 35)) else (if b6 then (⟨0, 2, 1⟩, ⟨1, 2, 0, 4, 3⟩, 33) else (⟨0, 2, 1⟩, ⟨1, 2, 0, 4, 3⟩, 32))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 33) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 32)) else (if b6 then (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 27) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 26))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 34)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 33) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 32))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 31) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 30)) else (if b6 then (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 25) else (⟨0, 1, 2⟩, ⟨2, 0, 1, 3, 4⟩, 24)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 28)) else (if b6 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 27) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 26))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 25) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 24)) else (if b6 then (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 22) else (⟨0, 1, 2⟩, ⟨1, 2, 0, 3, 4⟩, 21)))))) else (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 29)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨0, 2, 1, 4, 3⟩, 28))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 28)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 23)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 28)) else (if b6 then (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 25) else (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 24))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 27) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 26)) else (if b6 then (⟨0, 2, 1⟩, ⟨0, 2, 1, 4, 3⟩, 22) else (⟨0, 2, 1⟩, ⟨0, 2, 1, 4, 3⟩, 21))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 28)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 27) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 26))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 25) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 24)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 22) else (⟨0, 1, 2⟩, ⟨0, 2, 1, 3, 4⟩, 21)))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 23)) else (if b6 then (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 22) else (⟨0, 2, 1⟩, ⟨0, 1, 2, 4, 3⟩, 21))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 22) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 21)) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 20) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 19))))))))
lemma partCanon3_ok : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
    isValidCG5 (partBuild3 b0 b1 b2 b3 b4 b5 b6) = true →
    let r := partCanon3 b0 b1 b2 b3 b4 b5 b6
    r.1.isBij = true ∧ r.2.1.isBij = true ∧ r.2.2 < 71 ∧
    permCG5 r.1 r.2.1 (partBuild3 b0 b1 b2 b3 b4 b5 b6) = canon71 r.2.2 := by decide +kernel

private def partBuild4 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : CG5 := ⟨0, 0, 1, 1, 2, false, b0, b1, b2, b3, b4, b5, false, b6, b7⟩
private def partCanon4 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ColPerm3 × Perm5 × Nat :=
  (if b0 then (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 70))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 69)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 66))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 64))))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 66))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 64)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 58))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 51)))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 69))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 70) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 69)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 69) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 68)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 67) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 65))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 66) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 64)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 65) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 63))))) else (if b4 then (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 67)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 65))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 66) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 65)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 64) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 63)))) else (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 57) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 56)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 56) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 55))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 50) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 49)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 49) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 48))))))) else (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 66))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 67) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 65)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 57) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 50))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 56) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 49))))) else (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 61))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 62) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 60)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 54) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 46))) else (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 47) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 44)))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 64))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 66) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 64)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 65) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 63)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 56) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 49))) else (if b6 then (if b7 then (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 58) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 51)) else (if b7 then (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 55) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 48))))) else (if b4 then (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 62)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 60))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 61) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 60)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 60) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 59)))) else (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 54) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 47)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 53) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 45))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 46) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 44)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 45) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 43)))))))) else (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 66))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 67)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 65)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 61))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 62)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨3, 2, 1, 0, 4⟩, 60))))) else (if b4 then (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 57)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 50))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 56)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 49)))) else (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 54)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 46))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 47)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 44)))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 64))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 66) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 65)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 64) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 63)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 62) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 60))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 61) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 60)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 60) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 59))))) else (if b4 then (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 56)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 49))) else (if b6 then (if b7 then (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 58) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 55)) else (if b7 then (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 51) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 48)))) else (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 54) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 53)) else (if b7 then (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 47) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 45))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 46) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 45)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 44) else (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 43))))))) else (if b2 then (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 58))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 57) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 56)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 56) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 55)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 54) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 46))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 54) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 47)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 53) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 45))))) else (if b4 then (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 54)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 46))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 54) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 53)) else (if b7 then (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 47) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 45)))) else (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 52) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 42)) else (if b7 then (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 42) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 40))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 42) else (⟨0, 1, 2⟩, ⟨1, 0, 3, 2, 4⟩, 41)) else (if b7 then (⟨0, 1, 2⟩, ⟨1, 0, 2, 3, 4⟩, 41) else (⟨1, 0, 2⟩, ⟨2, 3, 1, 0, 4⟩, 39)))))) else (if b3 then (if b4 then (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 51))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 50) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 49)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 49) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 48)))) else (if b5 then (if b6 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 47) else (⟨1, 0, 2⟩, ⟨3, 2, 0, 1, 4⟩, 44))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 46) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 44)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 45) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 43))))) else (if b4 then (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 47)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 0) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 44))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 46) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 45)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 44) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 43)))) else (if b5 then (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 42) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 41)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 41) else (⟨1, 0, 2⟩, ⟨2, 3, 0, 1, 4⟩, 39))) else (if b6 then (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 40) else (⟨0, 1, 2⟩, ⟨0, 1, 3, 2, 4⟩, 39)) else (if b7 then (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 39) else (⟨0, 1, 2⟩, ⟨0, 1, 2, 3, 4⟩, 38)))))))))
lemma partCanon4_ok : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    isValidCG5 (partBuild4 b0 b1 b2 b3 b4 b5 b6 b7) = true →
    let r := partCanon4 b0 b1 b2 b3 b4 b5 b6 b7
    r.1.isBij = true ∧ r.2.1.isBij = true ∧ r.2.2 < 71 ∧
    permCG5 r.1 r.2.1 (partBuild4 b0 b1 b2 b3 b4 b5 b6 b7) = canon71 r.2.2 := by decide +kernel



lemma allColPerms3_nodup : allColPerms3.Nodup := by decide +kernel
lemma allColPerms3_length : allColPerms3.length = 6 := by decide +kernel
lemma allColPerms3_isBij : ∀ p ∈ allColPerms3, p.isBij = true := by decide +kernel

lemma allPerms5_nodup : allPerms5.Nodup := by decide +kernel
lemma allPerms5_length : allPerms5.length = 120 := by decide +kernel
lemma allPerms5_isBij : ∀ p ∈ allPerms5, p.isBij = true := by decide +kernel

lemma colPerm3_apply_inj (p : ColPerm3) (hp : p.isBij = true) : Function.Injective p.apply := by
  rcases p with ⟨q0, q1, q2⟩
  simp only [ColPerm3.isBij, Bool.and_eq_true, bne_iff_ne] at hp
  rcases hp with ⟨⟨h01, h02⟩, h12⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [ColPerm3.apply] at hij
  all_goals first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h12 | exact absurd hij.symm h12

lemma colPerm3_apply_bij_of_isBij (p : ColPerm3) (hp : p.isBij = true) :
    Function.Bijective p.apply :=
  (Finite.injective_iff_bijective).mp (colPerm3_apply_inj p hp)

lemma ColPerm3.ofEquiv_apply (π : Equiv.Perm (Fin 3)) (c : Fin 3) :
    (ColPerm3.ofEquiv π).apply c = π c := by
  fin_cases c <;> rfl

lemma ColPerm3.ofEquiv_inj : Function.Injective ColPerm3.ofEquiv := by
  intro π ρ h
  apply Equiv.ext; intro c
  have h1 := congrArg (fun p => p.apply c) h
  simpa only [ColPerm3.ofEquiv_apply] using h1

lemma colPerm3_ext {p q : ColPerm3} (h : ∀ c : Fin 3, p.apply c = q.apply c) : p = q := by
  cases p; cases q
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [ColPerm3.apply] at h0 h1 h2
  subst h0; subst h1; subst h2; rfl

lemma allColPerms3_toFinset_eq_image :
    allColPerms3.toFinset = (Finset.univ : Finset (Equiv.Perm (Fin 3))).image ColPerm3.ofEquiv := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    have hbij := colPerm3_apply_bij_of_isBij p (allColPerms3_isBij p (List.mem_toFinset.mp hp))
    refine Finset.mem_image.mpr ⟨Equiv.ofBijective p.apply hbij, Finset.mem_univ _, ?_⟩
    apply colPerm3_ext; intro c
    simp [ColPerm3.ofEquiv_apply]
  · rw [Finset.card_image_of_injective _ ColPerm3.ofEquiv_inj, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, List.toFinset_card_of_nodup allColPerms3_nodup, allColPerms3_length]
    decide

lemma perm5_apply_inj (p : Perm5) (hp : p.isBij = true) : Function.Injective p.apply := by
  rcases p with ⟨p0, p1, p2, p3, p4⟩
  simp only [Perm5.isBij, Bool.and_eq_true, bne_iff_ne] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Perm5.apply] at hij
  all_goals first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h03 | exact absurd hij.symm h03
    | exact absurd hij h04 | exact absurd hij.symm h04
    | exact absurd hij h12 | exact absurd hij.symm h12
    | exact absurd hij h13 | exact absurd hij.symm h13
    | exact absurd hij h14 | exact absurd hij.symm h14
    | exact absurd hij h23 | exact absurd hij.symm h23
    | exact absurd hij h24 | exact absurd hij.symm h24
    | exact absurd hij h34 | exact absurd hij.symm h34

lemma perm5_apply_bij_of_isBij (p : Perm5) (hp : p.isBij = true) :
    Function.Bijective p.apply :=
  (Finite.injective_iff_bijective).mp (perm5_apply_inj p hp)

lemma Perm5.ofEquiv_apply (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    (Perm5.ofEquiv σ).apply i = σ i := by
  fin_cases i <;> rfl

lemma Perm5.ofEquiv_inj : Function.Injective Perm5.ofEquiv := by
  intro σ τ h
  apply Equiv.ext; intro i
  have h1 := congrArg (fun p => p.apply i) h
  simpa only [Perm5.ofEquiv_apply] using h1

lemma perm5_ext {p q : Perm5} (h : ∀ i : Fin 5, p.apply i = q.apply i) : p = q := by
  cases p; cases q
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [Perm5.apply] at h0 h1 h2 h3 h4
  subst h0; subst h1; subst h2; subst h3; subst h4; rfl

lemma allPerms5_toFinset_eq_image :
    allPerms5.toFinset = (Finset.univ : Finset (Equiv.Perm (Fin 5))).image Perm5.ofEquiv := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    have hbij := perm5_apply_bij_of_isBij p (allPerms5_isBij p (List.mem_toFinset.mp hp))
    refine Finset.mem_image.mpr ⟨Equiv.ofBijective p.apply hbij, Finset.mem_univ _, ?_⟩
    apply perm5_ext; intro i
    simp [Perm5.ofEquiv_apply]
  · rw [Finset.card_image_of_injective _ Perm5.ofEquiv_inj, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, List.toFinset_card_of_nodup allPerms5_nodup, allPerms5_length]
    decide

private def symEval720 (F : CG5 → ℤ) (g : CG5) : ℤ :=
  allColPerms3.foldl (fun acc cp =>
    allPerms5.foldl (fun acc2 vp => acc2 + F (permCG5 cp vp g)) acc) 0

lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    ring

lemma symEval720_eq_sum_equiv (F : CG5 → ℤ) (g : CG5) :
    symEval720 F g =
      ∑ π : Equiv.Perm (Fin 3), ∑ σ : Equiv.Perm (Fin 5),
        F (permCG5 (ColPerm3.ofEquiv π) (Perm5.ofEquiv σ) g) := by
  dsimp [symEval720]
  have hinner : ∀ cp : ColPerm3, ∀ acc : ℤ,
      allPerms5.foldl (fun acc2 vp => acc2 + F (permCG5 cp vp g)) acc =
        acc + (allPerms5.map (fun vp => F (permCG5 cp vp g))).sum :=
    fun cp acc => foldl_add_eq_sum allPerms5 (fun vp => F (permCG5 cp vp g)) acc
  simp_rw [hinner]
  rw [foldl_add_eq_sum, zero_add]
  have hsum5 : ∀ cp : ColPerm3,
      (allPerms5.map (fun vp => F (permCG5 cp vp g))).sum =
        ∑ σ : Equiv.Perm (Fin 5), F (permCG5 cp (Perm5.ofEquiv σ) g) := by
    intro cp
    rw [← List.sum_toFinset _ allPerms5_nodup, allPerms5_toFinset_eq_image,
      Finset.sum_image (fun a _ b _ h => Perm5.ofEquiv_inj h)]
  rw [← List.sum_toFinset _ allColPerms3_nodup, allColPerms3_toFinset_eq_image,
    Finset.sum_image (fun a _ b _ h => ColPerm3.ofEquiv_inj h)]
  refine Finset.sum_congr rfl (fun π _ => hsum5 (ColPerm3.ofEquiv π))

lemma symEval720_permMask {V : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    (F : CG5 → ℤ) (col : V → Fin 3) (v : Fin 5 → V)
    (cp : ColPerm3) (hcp : cp.isBij = true) (vp : Perm5) (hvp : vp.isBij = true) :
    symEval720 F (permCG5 cp vp (maskCG5 H col v)) = symEval720 F (maskCG5 H col v) := by
  rw [symEval720_eq_sum_equiv, symEval720_eq_sum_equiv]
  let ρ : Equiv.Perm (Fin 3) := Equiv.ofBijective cp.apply (colPerm3_apply_bij_of_isBij cp hcp)
  let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective vp.apply (perm5_apply_bij_of_isBij vp hvp)
  refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ (fun π => ?_)
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
  rw [permCG5_maskCG5, permCG5_maskCG5, permCG5_maskCG5]
  have hcol_eq : ((ColPerm3.ofEquiv π).apply ∘ (cp.apply ∘ col)) =
      ((ColPerm3.ofEquiv (π * ρ)).apply ∘ col) := by
    funext x
    simp only [Function.comp_apply, ColPerm3.ofEquiv_apply, Equiv.Perm.mul_apply, ρ,
      Equiv.ofBijective_apply]
  have hv_eq : ((v ∘ vp.apply) ∘ (Perm5.ofEquiv σ).apply) =
      (v ∘ (Perm5.ofEquiv (τ * σ)).apply) := by
    funext i
    simp only [Function.comp_apply, Perm5.ofEquiv_apply, Equiv.Perm.mul_apply, τ,
      Equiv.ofBijective_apply]
  rw [hcol_eq, hv_eq]; rfl

lemma sum_symEval720 {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (F : CG5 → ℤ) :
    (∑ v : Fin 5 → V, symEval720 F (maskCG5 H col v)) =
      120 * ∑ π : Equiv.Perm (Fin 3), ∑ v : Fin 5 → V, F (maskCG5 H (π ∘ col) v) := by
  simp_rw [symEval720_eq_sum_equiv]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [Finset.sum_comm]
  have h2 : ∀ σ : Equiv.Perm (Fin 5),
      (∑ v : Fin 5 → V, F (permCG5 (ColPerm3.ofEquiv π) (Perm5.ofEquiv σ) (maskCG5 H col v))) =
        ∑ v : Fin 5 → V, F (maskCG5 H (π ∘ col) v) := by
    intro σ
    let eFun : (Fin 5 → V) ≃ (Fin 5 → V) := Equiv.arrowCongr σ.symm (Equiv.refl V)
    refine Fintype.sum_equiv eFun _ _ (fun v => ?_)
    rw [permCG5_maskCG5]
    have hc : (ColPerm3.ofEquiv π).apply ∘ col = (π ∘ col) := by
      funext x; simp [ColPerm3.ofEquiv_apply]
    have hv : v ∘ (Perm5.ofEquiv σ).apply = eFun v := by
      funext i
      simp [eFun, Equiv.arrowCongr_apply, Perm5.ofEquiv_apply]
    rw [hc, hv]
  simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm,
    Fintype.card_fin]
  norm_num

lemma symEval720_neg_of_valid {V : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (F : CG5 → ℤ) (hneg : ∀ k : Fin 71, symEval720 F (canon71 k.val) < 0)
    (v : Fin 5 → V) : symEval720 F (maskCG5 H col v) < 0 := by
  let r1 := sortCol5 (col (v 0)) (col (v 1)) (col (v 2)) (col (v 3)) (col (v 4))
  have hr1 := sortCol5_ok (col (v 0)) (col (v 1)) (col (v 2)) (col (v 3)) (col (v 4))
  dsimp only at hr1
  rcases hr1 with ⟨hcp1, hvp1, hcols1⟩
  have heq1 : symEval720 F (maskCG5 H col v) =
      symEval720 F (permCG5 r1.1 r1.2.1 (maskCG5 H col v)) :=
    (symEval720_permMask H F col v r1.1 hcp1 r1.2.1 hvp1).symm
  rw [heq1, permCG5_maskCG5]
  set col1 : V → Fin 3 := r1.1.apply ∘ col
  set v1 : Fin 5 → V := v ∘ r1.2.1.apply
  have hcol1 : ∀ u w : V, H.Adj u w → col1 u ≠ col1 w := by
    intro u w hadj heq
    exact hcol u w hadj (colPerm3_apply_inj r1.1 hcp1 heq)
  have hval1 : isValidCG5 (maskCG5 H col1 v1) = true := isValidCG5_maskCG5 H hTF col1 hcol1 v1
  have hc_match : (col1 (v1 0), col1 (v1 1), col1 (v1 2), col1 (v1 3), col1 (v1 4)) =
      partCols r1.2.2 := by
    have h0 : col1 (v1 0) = r1.1.apply (col (v r1.2.1.p0)) := rfl
    have h1 : col1 (v1 1) = r1.1.apply (col (v r1.2.1.p1)) := rfl
    have h2 : col1 (v1 2) = r1.1.apply (col (v r1.2.1.p2)) := rfl
    have h3 : col1 (v1 3) = r1.1.apply (col (v r1.2.1.p3)) := rfl
    have h4 : col1 (v1 4) = r1.1.apply (col (v r1.2.1.p4)) := rfl
    let colAt : Fin 5 → Fin 3 := fun i => match i.val with
      | 0 => col (v 0) | 1 => col (v 1) | 2 => col (v 2) | 3 => col (v 3) | _ => col (v 4)
    have ha : ∀ i : Fin 5, colAt i = col (v i) := fun i => by fin_cases i <;> rfl
    have hcols1' : (r1.1.apply (colAt r1.2.1.p0), r1.1.apply (colAt r1.2.1.p1),
        r1.1.apply (colAt r1.2.1.p2), r1.1.apply (colAt r1.2.1.p3),
        r1.1.apply (colAt r1.2.1.p4)) = partCols r1.2.2 := hcols1
    simpa only [h0, h1, h2, h3, h4, ha] using hcols1'
  -- Helper: if col1 (v1 i) = col1 (v1 j), then decide (H.Adj (v1 i) (v1 j)) = false
  have hno_edge : ∀ i j : Fin 5, col1 (v1 i) = col1 (v1 j) →
      decide (H.Adj (v1 i) (v1 j)) = false := by
    intro i j hc
    exact decide_eq_false (fun hadj => hcol1 _ _ hadj hc)
  -- Dispatch on pid = r1.2.2 : Fin 5
  generalize hpid : r1.2.2 = pid
  rw [hpid] at hc_match
  fin_cases pid
  · simp only [partCols, Prod.mk.injEq] at hc_match
    rcases hc_match with ⟨hc0, hc1, hc2, hc3, hc4⟩
    have hmask_eq : maskCG5 H col1 v1 = partBuild0 := by
      simp only [maskCG5, partBuild0, hc0, hc1, hc2, hc3, hc4,
        hno_edge 0 1 (by omega), hno_edge 0 2 (by omega), hno_edge 0 3 (by omega),
        hno_edge 0 4 (by omega), hno_edge 1 2 (by omega), hno_edge 1 3 (by omega),
        hno_edge 1 4 (by omega), hno_edge 2 3 (by omega), hno_edge 2 4 (by omega),
        hno_edge 3 4 (by omega)]
    have hok := partCanon0_ok (hmask_eq ▸ hval1)
    rw [← symEval720_permMask H F col1 v1 partCanon0.1 hok.1 partCanon0.2.1 hok.2.1,
      hmask_eq, hok.2.2.2]
    exact hneg ⟨partCanon0.2.2, hok.2.2.1⟩
  · simp only [partCols, Prod.mk.injEq] at hc_match
    rcases hc_match with ⟨hc0, hc1, hc2, hc3, hc4⟩
    have hmask_eq : maskCG5 H col1 v1 =
        partBuild1 (decide (H.Adj (v1 0) (v1 4))) (decide (H.Adj (v1 1) (v1 4)))
          (decide (H.Adj (v1 2) (v1 4))) (decide (H.Adj (v1 3) (v1 4))) := by
      simp only [maskCG5, partBuild1, hc0, hc1, hc2, hc3, hc4,
        hno_edge 0 1 (by omega), hno_edge 0 2 (by omega), hno_edge 0 3 (by omega),
        hno_edge 1 2 (by omega), hno_edge 1 3 (by omega), hno_edge 2 3 (by omega)]
    have hok := partCanon1_ok _ _ _ _ (hmask_eq ▸ hval1)
    dsimp only at hok
    rw [← symEval720_permMask H F col1 v1 _ hok.1 _ hok.2.1, hmask_eq, hok.2.2.2]
    exact hneg ⟨_, hok.2.2.1⟩
  · simp only [partCols, Prod.mk.injEq] at hc_match
    rcases hc_match with ⟨hc0, hc1, hc2, hc3, hc4⟩
    have hmask_eq : maskCG5 H col1 v1 =
        partBuild2 (decide (H.Adj (v1 0) (v1 3))) (decide (H.Adj (v1 0) (v1 4)))
          (decide (H.Adj (v1 1) (v1 3))) (decide (H.Adj (v1 1) (v1 4)))
          (decide (H.Adj (v1 2) (v1 3))) (decide (H.Adj (v1 2) (v1 4))) := by
      simp only [maskCG5, partBuild2, hc0, hc1, hc2, hc3, hc4,
        hno_edge 0 1 (by omega), hno_edge 0 2 (by omega), hno_edge 1 2 (by omega),
        hno_edge 3 4 (by omega)]
    have hok := partCanon2_ok _ _ _ _ _ _ (hmask_eq ▸ hval1)
    dsimp only at hok
    rw [← symEval720_permMask H F col1 v1 _ hok.1 _ hok.2.1, hmask_eq, hok.2.2.2]
    exact hneg ⟨_, hok.2.2.1⟩
  · simp only [partCols, Prod.mk.injEq] at hc_match
    rcases hc_match with ⟨hc0, hc1, hc2, hc3, hc4⟩
    have hmask_eq : maskCG5 H col1 v1 =
        partBuild3 (decide (H.Adj (v1 0) (v1 3))) (decide (H.Adj (v1 0) (v1 4)))
          (decide (H.Adj (v1 1) (v1 3))) (decide (H.Adj (v1 1) (v1 4)))
          (decide (H.Adj (v1 2) (v1 3))) (decide (H.Adj (v1 2) (v1 4)))
          (decide (H.Adj (v1 3) (v1 4))) := by
      simp only [maskCG5, partBuild3, hc0, hc1, hc2, hc3, hc4,
        hno_edge 0 1 (by omega), hno_edge 0 2 (by omega), hno_edge 1 2 (by omega)]
    have hok := partCanon3_ok _ _ _ _ _ _ _ (hmask_eq ▸ hval1)
    dsimp only at hok
    rw [← symEval720_permMask H F col1 v1 _ hok.1 _ hok.2.1, hmask_eq, hok.2.2.2]
    exact hneg ⟨_, hok.2.2.1⟩
  · simp only [partCols, Prod.mk.injEq] at hc_match
    rcases hc_match with ⟨hc0, hc1, hc2, hc3, hc4⟩
    have hmask_eq : maskCG5 H col1 v1 =
        partBuild4 (decide (H.Adj (v1 0) (v1 2))) (decide (H.Adj (v1 0) (v1 3)))
          (decide (H.Adj (v1 0) (v1 4))) (decide (H.Adj (v1 1) (v1 2)))
          (decide (H.Adj (v1 1) (v1 3))) (decide (H.Adj (v1 1) (v1 4)))
          (decide (H.Adj (v1 2) (v1 4))) (decide (H.Adj (v1 3) (v1 4))) := by
      simp only [maskCG5, partBuild4, hc0, hc1, hc2, hc3, hc4,
        hno_edge 0 1 (by omega), hno_edge 2 3 (by omega)]
    have hok := partCanon4_ok _ _ _ _ _ _ _ _ (hmask_eq ▸ hval1)
    dsimp only at hok
    rw [← symEval720_permMask H F col1 v1 _ hok.1 _ hok.2.1, hmask_eq, hok.2.2.2]
    exact hneg ⟨_, hok.2.2.1⟩

/-- Master 71-orbit `S_3`-symmetric 5-vertex flag algebra refutation lemma. -/
lemma flag5_3col_refute {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3) (hn : 0 < Fintype.card V)
    (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (F : CG5 → ℤ)
    (hneg : ∀ k : Fin 71, symEval720 F (canon71 k.val) < 0)
    (hpos : ∀ π : Equiv.Perm (Fin 3), 0 ≤ ∑ v : Fin 5 → V, F (maskCG5 H (π ∘ col) v)) :
    False := by
  have hsum_neg : ∑ v : Fin 5 → V, symEval720 F (maskCG5 H col v) < 0 := by
    have : Nonempty V := Fintype.card_pos_iff.mp hn
    have hne : (Finset.univ : Finset (Fin 5 → V)).Nonempty := Finset.univ_nonempty
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun v _ =>
      symEval720_neg_of_valid H hTF col hcol F hneg v)
    simpa using hlt
  have hsum_nn : 0 ≤ ∑ v : Fin 5 → V, symEval720 F (maskCG5 H col v) := by
    rw [sum_symEval720]
    have h1 : 0 ≤ ∑ π : Equiv.Perm (Fin 3), ∑ v : Fin 5 → V, F (maskCG5 H (π ∘ col) v) :=
      Finset.sum_nonneg (fun π _ => hpos π)
    omega
  omega


/- ### Linear and PSD term definitions and finite-`n` nonnegativity lemmas -/

lemma sum_fin5_maskCG5 {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (F : CG5 → ℤ) :
    (∑ v : Fin 5 → V, F (maskCG5 H col v)) =
      ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
        F ⟨col a, col b, col c, col d, col e,
          decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
          decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
          decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ := by
  let e5 : (Fin 5 → V) ≃ V × V × V × V × V :=
    { toFun := fun v => (v 0, v 1, v 2, v 3, v 4)
      invFun := fun t i => match i.val with
        | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2.1 | _ => t.2.2.2.2
      left_inv := fun v => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  refine (Fintype.sum_equiv e5 (fun v => F (maskCG5 H col v))
    (fun t => F ⟨col t.1, col t.2.1, col t.2.2.1, col t.2.2.2.1, col t.2.2.2.2,
      decide (H.Adj t.1 t.2.1), decide (H.Adj t.1 t.2.2.1), decide (H.Adj t.1 t.2.2.2.1),
      decide (H.Adj t.1 t.2.2.2.2), decide (H.Adj t.2.1 t.2.2.1), decide (H.Adj t.2.1 t.2.2.2.1),
      decide (H.Adj t.2.1 t.2.2.2.2), decide (H.Adj t.2.2.1 t.2.2.2.1),
      decide (H.Adj t.2.2.1 t.2.2.2.2), decide (H.Adj t.2.2.2.1 t.2.2.2.2)⟩) (fun _ => rfl)).trans ?_
  simp only [Fintype.sum_prod_type]

private def q0_kern (b1 b2 e : Bool) : ℤ :=
  (if b1 && b2 && e then 25 else 0) - (if b1 && b2 then 8 else 0) +
  (if b1 then 2 else 0) + (if b2 then 2 else 0) - 1

private def q3a_kern (b1 b2 e : Bool) : ℤ :=
  (if b1 && b2 && e then 100 else 0) - (if b1 && b2 then 48 else 0) +
  (if b1 then 17 else 0) + (if b2 then 17 else 0) - 9

private def q3b_kern (b1 b2 e : Bool) : ℤ :=
  (if b1 && b2 && e then 50 else 0) - (if b1 then 11 else 0) - (if b2 then 11 else 0) + 11

lemma sum_pair_q_kernels {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (P : V → Prop) [DecidablePred P] :
    let W : Set V := {v : V | P v}
    let n : ℤ := (Fintype.card V : ℤ)
    let w : ℤ := (W.ncard : ℤ)
    let eW : ℤ := ((H.induce W).edgeSet.ncard : ℤ)
    (∑ d : V, ∑ e : V, q0_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) =
      50 * eW - (8 * w ^ 2 - 4 * w * n + n ^ 2)) ∧
    (∑ d : V, ∑ e : V, q3a_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) =
      200 * eW - (48 * w ^ 2 - 34 * w * n + 9 * n ^ 2)) ∧
    (∑ d : V, ∑ e : V, q3b_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) =
      100 * eW - (22 * w * n - 11 * n ^ 2)) := by
  classical
  dsimp only
  set W : Set V := {v : V | P v}
  have hw_eq : (∑ d : V, if P d then (1 : ℤ) else 0) = (W.ncard : ℤ) := by
    have h1 : (Finset.univ.filter P).card = W.ncard := by
      have : (Finset.univ.filter P : Set V) = W := by ext v; simp [W]
      rw [← this, Set.ncard_coe_finset]
    rw [← h1, Finset.card_filter]
    push_cast; rfl
  have he_eq : (∑ d : V, ∑ e : V, if P d ∧ P e ∧ H.Adj d e then (1 : ℤ) else 0) =
      2 * ((H.induce W).edgeSet.ncard : ℤ) := by
    let Wf : Finset V := Finset.univ.filter P
    have hWf : (Wf : Set V) = W := by ext v; simp [Wf, W]
    have h1 := two_mul_induce_edgeSet_ncard H Wf
    rw [hWf] at h1
    have h2 : (∑ d : V, ∑ e : V, if P d ∧ P e ∧ H.Adj d e then (1 : ℕ) else 0) =
        ∑ d ∈ Wf, ∑ e ∈ Wf, if H.Adj d e then 1 else 0 := by
      calc (∑ d : V, ∑ e : V, if P d ∧ P e ∧ H.Adj d e then (1 : ℕ) else 0)
          = ∑ d : V, if P d then (∑ e : V, if P e then (if H.Adj d e then 1 else 0) else 0) else 0 := by
              refine Finset.sum_congr rfl (fun d _ => ?_)
              by_cases hd : P d
              · simp only [hd, true_and, ↓reduceIte]
                refine Finset.sum_congr rfl (fun e _ => ?_)
                by_cases he : P e <;> simp [he]
              · simp [hd]
        _ = ∑ d ∈ Wf, ∑ e ∈ Wf, if H.Adj d e then 1 else 0 := by
              simp only [Wf, Finset.sum_filter]
    have h2' : ∑ d ∈ Wf, ∑ e ∈ Wf, (if H.Adj d e then (1 : ℕ) else 0) =
        2 * (H.induce W).edgeSet.ncard := by
      rw [h1]
      refine Finset.sum_congr rfl (fun d _ => (Finset.card_filter _ _).symm)
    have hnat_eq : (∑ d : V, ∑ e : V, if P d ∧ P e ∧ H.Adj d e then (1 : ℕ) else 0) =
        2 * (H.induce W).edgeSet.ncard := h2.trans h2'
    exact_mod_cast hnat_eq
  have hww_eq : (∑ d : V, ∑ e : V, if P d ∧ P e then (1 : ℤ) else 0) = (W.ncard : ℤ) ^ 2 := by
    have h1 : (∑ d : V, ∑ e : V, if P d ∧ P e then (1 : ℤ) else 0) =
        (∑ d : V, if P d then (1 : ℤ) else 0) * (∑ e : V, if P e then (1 : ℤ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases hd : P d <;> by_cases he : P e <;> simp [hd, he]
    rw [h1, hw_eq, sq]
  have hwn_eq : (∑ d : V, ∑ _e : V, if P d then (1 : ℤ) else 0) = (W.ncard : ℤ) * (Fintype.card V : ℤ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hw_eq]; ring
  have hnw_eq : (∑ _d : V, ∑ e : V, if P e then (1 : ℤ) else 0) = (Fintype.card V : ℤ) * (W.ncard : ℤ) := by
    simp only [hw_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_simp : ∀ (A B C D E : ℤ),
      (∑ d : V, ∑ e : V,
        ((if decide (P d) && decide (P e) && decide (H.Adj d e) then A else 0) +
         (if decide (P d) && decide (P e) then B else 0) +
         (if decide (P d) then C else 0) +
         (if decide (P e) then D else 0) + E)) =
      A * (2 * ((H.induce W).edgeSet.ncard : ℤ)) + B * (W.ncard : ℤ) ^ 2 +
      C * ((W.ncard : ℤ) * (Fintype.card V : ℤ)) + D * ((Fintype.card V : ℤ) * (W.ncard : ℤ)) +
      E * (Fintype.card V : ℤ) ^ 2 := by
    intro A B C D E
    simp only [Finset.sum_add_distrib]
    have s1 : (∑ d : V, ∑ e : V, if decide (P d) && decide (P e) && decide (H.Adj d e) then A else 0) =
        A * (2 * ((H.induce W).edgeSet.ncard : ℤ)) := by
      rw [← he_eq, Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases h1 : P d <;> by_cases h2 : P e <;> by_cases h3 : H.Adj d e <;> simp [h1, h2, h3]
    have s2 : (∑ d : V, ∑ e : V, if decide (P d) && decide (P e) then B else 0) = B * (W.ncard : ℤ) ^ 2 := by
      rw [← hww_eq, Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases h1 : P d <;> by_cases h2 : P e <;> simp [h1, h2]
    have s3 : (∑ d : V, ∑ e : V, if decide (P d) then C else 0) = C * ((W.ncard : ℤ) * (Fintype.card V : ℤ)) := by
      rw [← hwn_eq, Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases h1 : P d <;> simp [h1]
    have s4 : (∑ d : V, ∑ e : V, if decide (P e) then D else 0) = D * ((Fintype.card V : ℤ) * (W.ncard : ℤ)) := by
      rw [← hnw_eq, Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases h2 : P e <;> simp [h2]
    have s5 : (∑ _d : V, ∑ _e : V, E) = E * (Fintype.card V : ℤ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [s1, s2, s3, s4, s5]
  refine ⟨?_, ?_, ?_⟩
  · have h := hsum_simp 25 (-8) 2 2 (-1)
    have heq : (∑ d : V, ∑ e : V, q0_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V,
          ((if decide (P d) && decide (P e) && decide (H.Adj d e) then (25 : ℤ) else 0) +
           (if decide (P d) && decide (P e) then (-8 : ℤ) else 0) +
           (if decide (P d) then (2 : ℤ) else 0) +
           (if decide (P e) then (2 : ℤ) else 0) + (-1 : ℤ)) := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      dsimp [q0_kern]; split_ifs <;> ring
    rw [heq, h]; ring
  · have h := hsum_simp 100 (-48) 17 17 (-9)
    have heq : (∑ d : V, ∑ e : V, q3a_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V,
          ((if decide (P d) && decide (P e) && decide (H.Adj d e) then (100 : ℤ) else 0) +
           (if decide (P d) && decide (P e) then (-48 : ℤ) else 0) +
           (if decide (P d) then (17 : ℤ) else 0) +
           (if decide (P e) then (17 : ℤ) else 0) + (-9 : ℤ)) := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      dsimp [q3a_kern]; split_ifs <;> ring
    rw [heq, h]; ring
  · have h := hsum_simp 50 0 (-11) (-11) 11
    have heq : (∑ d : V, ∑ e : V, q3b_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V,
          ((if decide (P d) && decide (P e) && decide (H.Adj d e) then (50 : ℤ) else 0) +
           (if decide (P d) && decide (P e) then (0 : ℤ) else 0) +
           (if decide (P d) then (-11 : ℤ) else 0) +
           (if decide (P e) then (-11 : ℤ) else 0) + (11 : ℤ)) := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      dsimp [q3b_kern]; split_ifs <;> ring
    rw [heq, h]; ring

lemma sum_sub_union2 {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (a b : V) :
    (∑ e : V, (1 - 2 * (if decide (H.Adj a e) || decide (H.Adj b e) then (1 : ℤ) else 0))) =
      (Fintype.card V : ℤ) - 2 * ((H.neighborSet a ∪ H.neighborSet b).ncard : ℤ) := by
  have hcard : (∑ e : V, if decide (H.Adj a e) || decide (H.Adj b e) then (1 : ℤ) else 0) =
      ((H.neighborSet a ∪ H.neighborSet b).ncard : ℤ) := by
    have h1 : (Finset.univ.filter (fun e : V => H.Adj a e ∨ H.Adj b e) : Set V) =
        H.neighborSet a ∪ H.neighborSet b := by
      ext e; simp [SimpleGraph.mem_neighborSet]
    have h2 : #(Finset.univ.filter (fun e : V => H.Adj a e ∨ H.Adj b e)) =
        (H.neighborSet a ∪ H.neighborSet b).ncard := by
      rw [← h1, Set.ncard_coe_finset]
    rw [← h2, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h1 : H.Adj a e <;> by_cases h2 : H.Adj b e <;> simp [h1, h2]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hcard, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

lemma sum_sub_union3 {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (a b c : V) :
    (∑ d : V, (1 - 2 * (if decide (H.Adj a d) || decide (H.Adj b d) || decide (H.Adj c d) then (1 : ℤ) else 0))) =
      (Fintype.card V : ℤ) - 2 * ((H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard : ℤ) := by
  have hcard : (∑ d : V, if decide (H.Adj a d) || decide (H.Adj b d) || decide (H.Adj c d) then (1 : ℤ) else 0) =
      ((H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard : ℤ) := by
    have h1 : (Finset.univ.filter (fun d : V => H.Adj a d ∨ H.Adj b d ∨ H.Adj c d) : Set V) =
        H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c := by
      ext d; simp [SimpleGraph.mem_neighborSet, or_assoc]
    have h2 : #(Finset.univ.filter (fun d : V => H.Adj a d ∨ H.Adj b d ∨ H.Adj c d)) =
        (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard := by
      rw [← h1, Set.ncard_coe_finset]
    rw [← h2, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases h1 : H.Adj a d <;> by_cases h2 : H.Adj b d <;> by_cases h3 : H.Adj c d <;> simp [h1, h2, h3]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hcard, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

lemma sum_deg_lin {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (a : V) (num den : ℤ) :
    (∑ e : V, (if decide (H.Adj a e) then den - num else -num)) =
      den * ((H.neighborSet a).ncard : ℤ) - num * (Fintype.card V : ℤ) := by
  classical
  have h1 : (∑ e : V, if decide (H.Adj a e) then den - num else -num) =
      (∑ e : V, if H.Adj a e then den else 0) - (∑ _e : V, num) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : H.Adj a e <;> simp [h]
  rw [h1]
  have h2 : (∑ e : V, if H.Adj a e then den else 0) = den * ((H.neighborSet a).ncard : ℤ) := by
    rw [ncard_neighborSet_eq_card_filter H a, Finset.card_filter]
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : H.Adj a e <;> simp [h]
  rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma ncard_compl_eq {V : Type} [Fintype V] (S : Set V) :
    (Set.univ \ S).ncard = Fintype.card V - S.ncard := by
  have h1 : (Set.univ \ S : Set V) ∪ S = Set.univ := Set.sdiff_union_of_subset (Set.subset_univ S)
  have h2 : Disjoint (Set.univ \ S) S := Set.disjoint_sdiff_left
  have h3 := Set.ncard_union_eq h2 (Set.toFinite _) (Set.toFinite _)
  rw [h1, Set.ncard_univ, Nat.card_eq_fintype_card] at h3
  omega

-- The 11 linear term functions:
private def t_e_ge (num den : ℤ) (g : CG5) : ℤ :=
  if g.ab then den - 2 * num else -2 * num

private def t_cb (r0 r1 r2 r3 : Fin 3) (rac rad rbc rbd rcd : Bool) (g : CG5) : ℤ :=
  if !g.ab && g.c0 == r0 && g.c1 == r1 && g.c2 == r2 && g.c3 == r3 &&
     g.ac == rac && g.ad == rad && g.bc == rbc && g.bd == rbd && g.cd == rcd then
    1 - 2 * (if g.ae || g.be then 1 else 0)
  else 0

private def t_mindeg (r1 r2 : Fin 3) (rab rac rbc : Bool) (num den : ℤ) (g : CG5) : ℤ :=
  if g.c0 == 0 && g.c1 == r1 && g.c2 == r2 && g.ab == rab && g.ac == rac && g.bc == rbc then
    if g.ae then den - num else -num
  else 0

private def t_floor (r3 r4 : Fin 3) (rde : Bool) (g : CG5) : ℤ :=
  if g.c3 == r3 && g.c4 == r4 && g.de == rde then
    25 * (if g.c0 == 0 then -1 else 1) * (if g.c1 == 0 && g.c2 == 1 && g.bc then 1 else 0) -
    (if g.c0 == 1 then 1 else 0)
  else 0

private def t_q0_ab (r0 r1 re : Fin 3) (rae rbe : Bool) (g : CG5) : ℤ :=
  if !g.ab && g.c0 == r0 && g.c1 == r1 && g.c4 == re && g.ae == rae && g.be == rbe then
    q0_kern (!g.ac && !g.bc) (!g.ad && !g.bd) g.cd
  else 0

private def t_q3a_ab (r0 r1 re : Fin 3) (rae rbe : Bool) (g : CG5) : ℤ :=
  if !g.ab && g.c0 == r0 && g.c1 == r1 && g.c4 == re && g.ae == rae && g.be == rbe then
    q3a_kern (!g.ac && !g.bc) (!g.ad && !g.bd) g.cd
  else 0

private def t_q3a_a (r1 r2 : Fin 3) (rab rac rbc : Bool) (g : CG5) : ℤ :=
  if g.c0 == 0 && g.c1 == r1 && g.c2 == r2 && g.ab == rab && g.ac == rac && g.bc == rbc then
    q3a_kern (!g.ad) (!g.ae) g.de
  else 0

private def t_q3b_a (r1 r2 : Fin 3) (rab rac rbc : Bool) (g : CG5) : ℤ :=
  if g.c0 == 0 && g.c1 == r1 && g.c2 == r2 && g.ab == rab && g.ac == rac && g.bc == rbc then
    q3b_kern (!g.ad) (!g.ae) g.de
  else 0

private def t_b3_q0 (r0 r1 r2 : Fin 3) (g : CG5) : ℤ :=
  if !g.ab && !g.ac && !g.bc && g.c0 == r0 && g.c1 == r1 && g.c2 == r2 then
    q0_kern (!g.ad && !g.bd && !g.cd) (!g.ae && !g.be && !g.ce) g.de
  else 0

private def t_b3_q3a (r0 r1 r2 : Fin 3) (g : CG5) : ℤ :=
  if !g.ab && !g.ac && !g.bc && g.c0 == r0 && g.c1 == r1 && g.c2 == r2 then
    q3a_kern (!g.ad && !g.bd && !g.cd) (!g.ae && !g.be && !g.ce) g.de
  else 0

private def t_b3_ts (r0 r1 r2 re : Fin 3) (rae rbe rce : Bool) (g : CG5) : ℤ :=
  if !g.ab && !g.ac && !g.bc && g.c0 == r0 && g.c1 == r1 && g.c2 == r2 &&
     g.c4 == re && g.ae == rae && g.be == rbe && g.ce == rce then
    1 - 2 * (if g.ad || g.bd || g.cd then 1 else 0)
  else 0

-- Nonnegativity lemmas for all 11 linear term kinds (valid for ANY proper 3-coloring `col`):
lemma sum_t_e_ge_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (num den : ℤ)
    (he : num * (Fintype.card V : ℤ) ^ 2 ≤ den * (H.edgeSet.ncard : ℤ)) :
    0 ≤ ∑ v : Fin 5 → V, t_e_ge num den (maskCG5 H col v) := by
  classical
  rw [sum_fin5_maskCG5]
  have hinner : ∀ a b : V,
      (∑ _c : V, ∑ _d : V, ∑ _e : V, (if decide (H.Adj a b) then den - 2 * num else -2 * num)) =
      (Fintype.card V : ℤ) ^ 3 * (if H.Adj a b then den - 2 * num else -2 * num) := by
    intro a b
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases h : H.Adj a b <;> simp [h] <;> ring
  simp only [t_e_ge]
  simp_rw [hinner, ← Finset.mul_sum]
  have hab : (∑ a : V, ∑ b : V, if H.Adj a b then den - 2 * num else -2 * num) =
      2 * (den * (H.edgeSet.ncard : ℤ) - num * (Fintype.card V : ℤ) ^ 2) := by
    have h1 : (∑ a : V, ∑ b : V, if H.Adj a b then den - 2 * num else -2 * num) =
        (∑ a : V, ∑ b : V, if H.Adj a b then den else 0) - (∑ _a : V, ∑ _b : V, 2 * num) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      by_cases h : H.Adj a b <;> simp [h]
    rw [h1]
    have h2 : (∑ a : V, ∑ b : V, if H.Adj a b then den else 0) = den * (2 * (H.edgeSet.ncard : ℤ)) := by
      have h4 : (∑ a : V, ∑ b : V, if H.Adj a b then (1 : ℤ) else 0) = 2 * (H.edgeSet.ncard : ℤ) := by
        have hnat : (∑ a : V, ∑ b : V, if H.Adj a b then (1 : ℕ) else 0) = 2 * H.edgeSet.ncard := by
          rw [two_mul_edgeSet_ncard H]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [ncard_neighborSet_eq_card_filter H a, Finset.card_filter]
        exact_mod_cast hnat
      rw [← h4, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases h : H.Adj a b <;> simp [h]
    rw [h2]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hab]
  have hn3 : (0 : ℤ) ≤ (Fintype.card V : ℤ) ^ 3 := by positivity
  nlinarith

lemma sum_t_cb_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (r0 r1 r2 r3 : Fin 3) (rac rad rbc rbd rcd : Bool) :
    0 ≤ ∑ v : Fin 5 → V, t_cb r0 r1 r2 r3 rac rad rbc rbd rcd (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
    Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun d _ => ?_))))
  simp only [t_cb]
  by_cases hcond : (!decide (H.Adj a b) && (col a == r0) && (col b == r1) && (col c == r2) &&
      (col d == r3) && (decide (H.Adj a c) == rac) && (decide (H.Adj a d) == rad) &&
      (decide (H.Adj b c) == rbc) && (decide (H.Adj b d) == rbd) && (decide (H.Adj c d) == rcd)) = true
  · simp only [hcond, ↓reduceIte]
    rw [sum_sub_union2 H a b]
    have hna : ¬ H.Adj a b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      exact hcond.1.1.1.1.1.1.1.1.1
    have := hCaseB a b hna; omega
  · simp [hcond]

lemma sum_t_mindeg_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (num den : ℤ)
    (hmd : ∀ a : V, num * (Fintype.card V : ℤ) ≤ den * ((H.neighborSet a).ncard : ℤ))
    (r1 r2 : Fin 3) (rab rac rbc : Bool) :
    0 ≤ ∑ v : Fin 5 → V, t_mindeg r1 r2 rab rac rbc num den (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
    Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun _d _ => ?_))))
  simp only [t_mindeg]
  by_cases hcond : ((col a == 0) && (col b == r1) && (col c == r2) &&
      (decide (H.Adj a b) == rab) && (decide (H.Adj a c) == rac) && (decide (H.Adj b c) == rbc)) = true
  · simp only [hcond, ↓reduceIte]
    rw [sum_deg_lin H a num den]
    linarith [hmd a]
  · simp [hcond]

lemma sum_t_floor_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hpair : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col v = i} : Set V).ncard) *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (r3 r4 : Fin 3) (rde : Bool) :
    0 ≤ ∑ v : Fin 5 → V, t_floor r3 r4 rde (maskCG5 H col v) := by
  classical
  rw [sum_fin5_maskCG5]
  have hP0_ind : H.IsIndepSet {v : V | col v = 0} := fun x hx y hy _ hxy =>
    hcol x y hxy (hx.trans hy.symm)
  have hP0_lt : 2 * ({v : V | col v = 0} : Set V).ncard < Fintype.card V := by
    have := hα _ hP0_ind; omega
  have hbase_nn : 0 ≤ ∑ a : V, ∑ b : V, ∑ c : V,
      (25 * (if col a == (0 : Fin 3) then (-1 : ℤ) else 1) *
        (if (col b == (0 : Fin 3)) && (col c == (1 : Fin 3)) && decide (H.Adj b c) then (1 : ℤ) else 0) -
       (if col a == (1 : Fin 3) then (1 : ℤ) else 0)) := by
    have hA : (∑ a : V, if col a == (0 : Fin 3) then (-1 : ℤ) else 1) =
        (Fintype.card V : ℤ) - 2 * (({v : V | col v = 0} : Set V).ncard : ℤ) := by
      have h1 : (∑ a : V, if col a = (0 : Fin 3) then (1 : ℤ) else 0) =
          (({v : V | col v = 0} : Set V).ncard : ℤ) := by
        have : (Finset.univ.filter (fun a : V => col a = 0) : Set V) = {v : V | col v = 0} := by
          ext v; simp
        rw [← this, Set.ncard_coe_finset, Finset.card_filter]; push_cast; rfl
      have h2 : (∑ a : V, if col a == (0 : Fin 3) then (-1 : ℤ) else 1) =
          (∑ _a : V, (1 : ℤ)) - 2 * (∑ a : V, if col a = (0 : Fin 3) then (1 : ℤ) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        by_cases h : col a = 0 <;> simp [h]
      rw [h2, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hA1 : (∑ a : V, if col a == (1 : Fin 3) then (1 : ℤ) else 0) =
        (({v : V | col v = 1} : Set V).ncard : ℤ) := by
      have : (Finset.univ.filter (fun a : V => col a = 1) : Set V) = {v : V | col v = 1} := by
        ext v; simp
      rw [← this, Set.ncard_coe_finset, Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases h : col a = 1 <;> simp [h]
    have hBC : (∑ b : V, ∑ c : V,
        if (col b == (0 : Fin 3)) && (col c == (1 : Fin 3)) && decide (H.Adj b c) then (1 : ℤ) else 0) =
        ((H.induce ({v : V | col v = 0} ∪ {v : V | col v = 1})).edgeSet.ncard : ℤ) := by
      let W01 : Finset V := Finset.univ.filter (fun v : V => col v = 0 ∨ col v = 1)
      have hW01 : (W01 : Set V) = {v : V | col v = 0} ∪ {v : V | col v = 1} := by
        ext v; simp [W01]
      have h2 := two_mul_induce_edgeSet_ncard H W01
      rw [hW01] at h2
      have hdouble : 2 * (∑ b : V, ∑ c : V,
          if col b = 0 ∧ col c = 1 ∧ H.Adj b c then (1 : ℤ) else 0) =
          2 * ((H.induce ({v : V | col v = 0} ∪ {v : V | col v = 1})).edgeSet.ncard : ℤ) := by
        have htot : (∑ b : V, ∑ c : V,
            if (col b = 0 ∨ col b = 1) ∧ (col c = 0 ∨ col c = 1) ∧ H.Adj b c then (1 : ℤ) else 0) =
            2 * ((H.induce ({v : V | col v = 0} ∪ {v : V | col v = 1})).edgeSet.ncard : ℤ) := by
          have hnat : (∑ b : V, ∑ c : V,
              if (col b = 0 ∨ col b = 1) ∧ (col c = 0 ∨ col c = 1) ∧ H.Adj b c then (1 : ℕ) else 0) =
              ∑ b ∈ W01, ∑ c ∈ W01, if H.Adj b c then 1 else 0 := by
            calc (∑ b : V, ∑ c : V,
                if (col b = 0 ∨ col b = 1) ∧ (col c = 0 ∨ col c = 1) ∧ H.Adj b c then (1 : ℕ) else 0)
                = ∑ b : V, if col b = 0 ∨ col b = 1 then
                    (∑ c : V, if col c = 0 ∨ col c = 1 then (if H.Adj b c then 1 else 0) else 0) else 0 := by
                    refine Finset.sum_congr rfl (fun b _ => ?_)
                    by_cases hb : col b = 0 ∨ col b = 1
                    · simp only [hb, true_and, ↓reduceIte]
                      refine Finset.sum_congr rfl (fun c _ => ?_)
                      by_cases hc : col c = 0 ∨ col c = 1 <;> simp [hc]
                    · simp [hb]
              _ = ∑ b ∈ W01, ∑ c ∈ W01, if H.Adj b c then 1 else 0 := by
                    simp only [W01, Finset.sum_filter]
          have h2' : ∑ b ∈ W01, ∑ c ∈ W01, (if H.Adj b c then (1 : ℕ) else 0) =
              2 * (H.induce ({v : V | col v = 0} ∪ {v : V | col v = 1})).edgeSet.ncard := by
            rw [h2]
            refine Finset.sum_congr rfl (fun b _ => (Finset.card_filter _ _).symm)
          have hnat_eq : (∑ b : V, ∑ c : V,
              if (col b = 0 ∨ col b = 1) ∧ (col c = 0 ∨ col c = 1) ∧ H.Adj b c then (1 : ℕ) else 0) =
              2 * (H.induce ({v : V | col v = 0} ∪ {v : V | col v = 1})).edgeSet.ncard := hnat.trans h2'
          exact_mod_cast hnat_eq
        rw [← htot]
        have hsym : (∑ b : V, ∑ c : V, if col b = 1 ∧ col c = 0 ∧ H.Adj b c then (1 : ℤ) else 0) =
            ∑ b : V, ∑ c : V, if col b = 0 ∧ col c = 1 ∧ H.Adj b c then (1 : ℤ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
          by_cases h1 : col b = 0 <;> by_cases h2 : col c = 1 <;> by_cases h3 : H.Adj b c
          · simp [h1, h2, h3, h3.symm]
          · simp [h1, h2, h3, show ¬ H.Adj c b from fun hh => h3 hh.symm]
          all_goals simp [h1, h2, h3]
        have hsplit : (∑ b : V, ∑ c : V,
            if (col b = 0 ∨ col b = 1) ∧ (col c = 0 ∨ col c = 1) ∧ H.Adj b c then (1 : ℤ) else 0) =
            (∑ b : V, ∑ c : V, if col b = 0 ∧ col c = 1 ∧ H.Adj b c then (1 : ℤ) else 0) +
            (∑ b : V, ∑ c : V, if col b = 1 ∧ col c = 0 ∧ H.Adj b c then (1 : ℤ) else 0) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
          by_cases hbc : H.Adj b c
          · have hne := hcol b c hbc
            by_cases hb0 : col b = 0 <;> by_cases hb1 : col b = 1 <;>
              by_cases hc0 : col c = 0 <;> by_cases hc1 : col c = 1 <;>
              simp_all
          · simp [hbc]
        linarith
      have heq_bc : (∑ b : V, ∑ c : V,
          if (col b == (0 : Fin 3)) && (col c == (1 : Fin 3)) && decide (H.Adj b c) then (1 : ℤ) else 0) =
          ∑ b : V, ∑ c : V, if col b = 0 ∧ col c = 1 ∧ H.Adj b c then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
        by_cases h1 : col b = 0 <;> by_cases h2 : col c = 1 <;> by_cases h3 : H.Adj b c <;> simp [h1, h2, h3]
      linarith
    have hfactor : (∑ a : V, ∑ b : V, ∑ c : V,
        (25 * (if col a == (0 : Fin 3) then (-1 : ℤ) else 1) *
          (if (col b == (0 : Fin 3)) && (col c == (1 : Fin 3)) && decide (H.Adj b c) then (1 : ℤ) else 0) -
         (if col a == (1 : Fin 3) then (1 : ℤ) else 0))) =
        25 * ((Fintype.card V : ℤ) - 2 * (({v : V | col v = 0} : Set V).ncard : ℤ)) *
          ((H.induce ({v : V | col v = 0} ∪ {v : V | col v = 1})).edgeSet.ncard : ℤ) -
        (({v : V | col v = 1} : Set V).ncard : ℤ) * (Fintype.card V : ℤ) ^ 2 := by
      simp only [Finset.sum_sub_distrib]
      have hL : (∑ a : V, ∑ b : V, ∑ c : V,
          25 * (if col a == (0 : Fin 3) then (-1 : ℤ) else 1) *
            (if (col b == (0 : Fin 3)) && (col c == (1 : Fin 3)) && decide (H.Adj b c) then (1 : ℤ) else 0)) =
          25 * (∑ a : V, if col a == (0 : Fin 3) then (-1 : ℤ) else 1) *
            (∑ b : V, ∑ c : V, if (col b == (0 : Fin 3)) && (col c == (1 : Fin 3)) && decide (H.Adj b c) then (1 : ℤ) else 0) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [← Finset.mul_sum]
      have hR : (∑ a : V, ∑ _b : V, ∑ _c : V, if col a == (1 : Fin 3) then (1 : ℤ) else 0) =
          (∑ a : V, if col a == (1 : Fin 3) then (1 : ℤ) else 0) * (Fintype.card V : ℤ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring
      rw [hL, hR, hA, hA1, hBC]
    rw [hfactor]
    have hp01 := hpair 0 1 (by decide)
    have hp01Z : (({v : V | col v = 1} : Set V).ncard : ℤ) * (Fintype.card V : ℤ) ^ 2 <
        25 * ((Fintype.card V : ℤ) - 2 * (({v : V | col v = 0} : Set V).ncard : ℤ)) *
          ((H.induce ({v : V | col v = 0} ∪ {v : V | col v = 1})).edgeSet.ncard : ℤ) := by
      have hle : 2 * ({v : V | col v = 0} : Set V).ncard ≤ Fintype.card V := hP0_lt.le
      zify [hle] at hp01; linarith
    linarith
  have hmatch : (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
      t_floor r3 r4 rde ⟨col a, col b, col c, col d, col e,
        decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
        decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
        decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩) =
      (∑ d : V, ∑ e : V, if (col d == r3) && (col e == r4) && (decide (H.Adj d e) == rde) then (1 : ℤ) else 0) *
      (∑ a : V, ∑ b : V, ∑ c : V,
        (25 * (if col a == (0 : Fin 3) then (-1 : ℤ) else 1) *
          (if (col b == (0 : Fin 3)) && (col c == (1 : Fin 3)) && decide (H.Adj b c) then (1 : ℤ) else 0) -
         (if col a == (1 : Fin 3) then (1 : ℤ) else 0))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [t_floor]
    by_cases h : ((col d == r3) && (col e == r4) && (decide (H.Adj d e) == rde)) = true
    · simp [h]
    · simp [h]
  rw [hmatch]
  have hde_nn : 0 ≤ ∑ d : V, ∑ e : V,
      if (col d == r3) && (col e == r4) && (decide (H.Adj d e) == rde) then (1 : ℤ) else 0 := by
    refine Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun e _ => ?_))
    split_ifs <;> norm_num
  exact mul_nonneg hde_nn hbase_nn

lemma sum_t_q0_ab_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (r0 r1 re : Fin 3) (rae rbe : Bool) :
    0 ≤ ∑ v : Fin 5 → V, t_q0_ab r0 r1 re rae rbe (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))
  have hswap : (∑ c : V, ∑ d : V, ∑ e : V,
      t_q0_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
        decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
        decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
        decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩) =
      ∑ e : V, ∑ c : V, ∑ d : V,
        t_q0_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
          decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
          decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
          decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ := by
    calc (∑ c : V, ∑ d : V, ∑ e : V,
        t_q0_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
          decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
          decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
          decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩)
        = ∑ c : V, ∑ e : V, ∑ d : V,
          t_q0_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
            decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
            decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
            decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ e : V, ∑ c : V, ∑ d : V,
          t_q0_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
            decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
            decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
            decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_nonneg (fun e _ => ?_)
  simp only [t_q0_ab]
  by_cases hcond : (!decide (H.Adj a b) && (col a == r0) && (col b == r1) && (col e == re) &&
      (decide (H.Adj a e) == rae) && (decide (H.Adj b e) == rbe)) = true
  · simp only [hcond, ↓reduceIte]
    have hna : ¬ H.Adj a b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      exact hcond.1.1.1.1.1
    let P : V → Prop := fun x => ¬ H.Adj a x ∧ ¬ H.Adj b x
    have hW_eq : {x : V | P x} = Set.univ \ (H.neighborSet a ∪ H.neighborSet b) := by
      ext x; simp [P, SimpleGraph.mem_neighborSet, not_or]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hCaseB a b hna; omega
    have hker := (sum_pair_q_kernels H P).1
    have hmatch : (∑ c : V, ∑ d : V, q0_kern (!decide (H.Adj a c) && !decide (H.Adj b c))
        (!decide (H.Adj a d) && !decide (H.Adj b d)) (decide (H.Adj c d))) =
        ∑ c : V, ∑ d : V, q0_kern (decide (P c)) (decide (P d)) (decide (H.Adj c d)) := by
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
      have hc : (!decide (H.Adj a c) && !decide (H.Adj b c)) = decide (P c) := by
        by_cases h1 : H.Adj a c <;> by_cases h2 : H.Adj b c <;> simp [P, h1, h2]
      have hd : (!decide (H.Adj a d) && !decide (H.Adj b d)) = decide (P d) := by
        by_cases h1 : H.Adj a d <;> by_cases h2 : H.Adj b d <;> simp [P, h1, h2]
      rw [hc, hd]
    rw [hmatch, hker]
    linarith [hQ0 {x : V | P x} hW_ge]
  · simp [hcond]

lemma sum_t_q3a_ab_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (r0 r1 re : Fin 3) (rae rbe : Bool) :
    0 ≤ ∑ v : Fin 5 → V, t_q3a_ab r0 r1 re rae rbe (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))
  have hswap : (∑ c : V, ∑ d : V, ∑ e : V,
      t_q3a_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
        decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
        decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
        decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩) =
      ∑ e : V, ∑ c : V, ∑ d : V,
        t_q3a_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
          decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
          decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
          decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ := by
    calc (∑ c : V, ∑ d : V, ∑ e : V,
        t_q3a_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
          decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
          decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
          decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩)
        = ∑ c : V, ∑ e : V, ∑ d : V,
          t_q3a_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
            decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
            decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
            decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ e : V, ∑ c : V, ∑ d : V,
          t_q3a_ab r0 r1 re rae rbe ⟨col a, col b, col c, col d, col e,
            decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
            decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
            decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_nonneg (fun e _ => ?_)
  simp only [t_q3a_ab]
  by_cases hcond : (!decide (H.Adj a b) && (col a == r0) && (col b == r1) && (col e == re) &&
      (decide (H.Adj a e) == rae) && (decide (H.Adj b e) == rbe)) = true
  · simp only [hcond, ↓reduceIte]
    have hna : ¬ H.Adj a b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      exact hcond.1.1.1.1.1
    let P : V → Prop := fun x => ¬ H.Adj a x ∧ ¬ H.Adj b x
    have hW_eq : {x : V | P x} = Set.univ \ (H.neighborSet a ∪ H.neighborSet b) := by
      ext x; simp [P, SimpleGraph.mem_neighborSet, not_or]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hCaseB a b hna; omega
    have hker := (sum_pair_q_kernels H P).2.1
    have hmatch : (∑ c : V, ∑ d : V, q3a_kern (!decide (H.Adj a c) && !decide (H.Adj b c))
        (!decide (H.Adj a d) && !decide (H.Adj b d)) (decide (H.Adj c d))) =
        ∑ c : V, ∑ d : V, q3a_kern (decide (P c)) (decide (P d)) (decide (H.Adj c d)) := by
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
      have hc : (!decide (H.Adj a c) && !decide (H.Adj b c)) = decide (P c) := by
        by_cases h1 : H.Adj a c <;> by_cases h2 : H.Adj b c <;> simp [P, h1, h2]
      have hd : (!decide (H.Adj a d) && !decide (H.Adj b d)) = decide (P d) := by
        by_cases h1 : H.Adj a d <;> by_cases h2 : H.Adj b d <;> simp [P, h1, h2]
      rw [hc, hd]
    rw [hmatch, hker]
    linarith [hQ3a {x : V | P x} hW_ge]
  · simp [hcond]

lemma sum_t_q3a_a_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (r1 r2 : Fin 3) (rab rac rbc : Bool) :
    0 ≤ ∑ v : Fin 5 → V, t_q3a_a r1 r2 rab rac rbc (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => ?_)))
  simp only [t_q3a_a]
  by_cases hcond : ((col a == 0) && (col b == r1) && (col c == r2) &&
      (decide (H.Adj a b) == rab) && (decide (H.Adj a c) == rac) && (decide (H.Adj b c) == rbc)) = true
  · simp only [hcond, ↓reduceIte]
    let P : V → Prop := fun x => ¬ H.Adj a x
    have hW_eq : {x : V | P x} = Set.univ \ H.neighborSet a := by
      ext x; simp [P, SimpleGraph.mem_neighborSet]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hdeg a; omega
    have hker := (sum_pair_q_kernels H P).2.1
    have hmatch : (∑ d : V, ∑ e : V, q3a_kern (!decide (H.Adj a d)) (!decide (H.Adj a e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V, q3a_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      have hd : (!decide (H.Adj a d)) = decide (P d) := by by_cases h1 : H.Adj a d <;> simp [P, h1]
      have he : (!decide (H.Adj a e)) = decide (P e) := by by_cases h1 : H.Adj a e <;> simp [P, h1]
      rw [hd, he]
    rw [hmatch, hker]
    linarith [hQ3a {x : V | P x} hW_ge]
  · simp [hcond]

lemma sum_t_q3b_a_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ))
    (r1 r2 : Fin 3) (rab rac rbc : Bool) :
    0 ≤ ∑ v : Fin 5 → V, t_q3b_a r1 r2 rab rac rbc (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => ?_)))
  simp only [t_q3b_a]
  by_cases hcond : ((col a == 0) && (col b == r1) && (col c == r2) &&
      (decide (H.Adj a b) == rab) && (decide (H.Adj a c) == rac) && (decide (H.Adj b c) == rbc)) = true
  · simp only [hcond, ↓reduceIte]
    let P : V → Prop := fun x => ¬ H.Adj a x
    have hW_eq : {x : V | P x} = Set.univ \ H.neighborSet a := by
      ext x; simp [P, SimpleGraph.mem_neighborSet]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hdeg a; omega
    have hker := (sum_pair_q_kernels H P).2.2
    have hmatch : (∑ d : V, ∑ e : V, q3b_kern (!decide (H.Adj a d)) (!decide (H.Adj a e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V, q3b_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      have hd : (!decide (H.Adj a d)) = decide (P d) := by by_cases h1 : H.Adj a d <;> simp [P, h1]
      have he : (!decide (H.Adj a e)) = decide (P e) := by by_cases h1 : H.Adj a e <;> simp [P, h1]
      rw [hd, he]
    rw [hmatch, hker]
    linarith [hQ3b {x : V | P x} hW_ge]
  · simp [hcond]

lemma sum_t_b3_q0_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (r0 r1 r2 : Fin 3)
    (hb3 : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col a = r0 → col b = r1 → col c = r2 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ)) :
    0 ≤ ∑ v : Fin 5 → V, t_b3_q0 r0 r1 r2 (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => ?_)))
  simp only [t_b3_q0]
  by_cases hcond : (!decide (H.Adj a b) && !decide (H.Adj a c) && !decide (H.Adj b c) &&
      (col a == r0) && (col b == r1) && (col c == r2)) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, ha⟩, hb⟩, hc⟩
    let P : V → Prop := fun x => ¬ H.Adj a x ∧ ¬ H.Adj b x ∧ ¬ H.Adj c x
    have hW_eq : {x : V | P x} = Set.univ \ (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c) := by
      ext x; simp [P, SimpleGraph.mem_neighborSet, not_or, and_assoc]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hb3 a b c hab hac hbc ha hb hc; omega
    have hker := (sum_pair_q_kernels H P).1
    have hmatch : (∑ d : V, ∑ e : V,
        q0_kern (!decide (H.Adj a d) && !decide (H.Adj b d) && !decide (H.Adj c d))
          (!decide (H.Adj a e) && !decide (H.Adj b e) && !decide (H.Adj c e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V, q0_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      have hd : (!decide (H.Adj a d) && !decide (H.Adj b d) && !decide (H.Adj c d)) = decide (P d) := by
        by_cases h1 : H.Adj a d <;> by_cases h2 : H.Adj b d <;> by_cases h3 : H.Adj c d <;> simp [P, h1, h2, h3]
      have he : (!decide (H.Adj a e) && !decide (H.Adj b e) && !decide (H.Adj c e)) = decide (P e) := by
        by_cases h1 : H.Adj a e <;> by_cases h2 : H.Adj b e <;> by_cases h3 : H.Adj c e <;> simp [P, h1, h2, h3]
      rw [hd, he]
    rw [hmatch, hker]
    linarith [hQ0 {x : V | P x} hW_ge]
  · simp [hcond]

lemma sum_t_b3_q3a_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (r0 r1 r2 : Fin 3)
    (hb3 : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col a = r0 → col b = r1 → col c = r2 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V)
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ)) :
    0 ≤ ∑ v : Fin 5 → V, t_b3_q3a r0 r1 r2 (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => ?_)))
  simp only [t_b3_q3a]
  by_cases hcond : (!decide (H.Adj a b) && !decide (H.Adj a c) && !decide (H.Adj b c) &&
      (col a == r0) && (col b == r1) && (col c == r2)) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, ha⟩, hb⟩, hc⟩
    let P : V → Prop := fun x => ¬ H.Adj a x ∧ ¬ H.Adj b x ∧ ¬ H.Adj c x
    have hW_eq : {x : V | P x} = Set.univ \ (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c) := by
      ext x; simp [P, SimpleGraph.mem_neighborSet, not_or, and_assoc]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hb3 a b c hab hac hbc ha hb hc; omega
    have hker := (sum_pair_q_kernels H P).2.1
    have hmatch : (∑ d : V, ∑ e : V,
        q3a_kern (!decide (H.Adj a d) && !decide (H.Adj b d) && !decide (H.Adj c d))
          (!decide (H.Adj a e) && !decide (H.Adj b e) && !decide (H.Adj c e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V, q3a_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      have hd : (!decide (H.Adj a d) && !decide (H.Adj b d) && !decide (H.Adj c d)) = decide (P d) := by
        by_cases h1 : H.Adj a d <;> by_cases h2 : H.Adj b d <;> by_cases h3 : H.Adj c d <;> simp [P, h1, h2, h3]
      have he : (!decide (H.Adj a e) && !decide (H.Adj b e) && !decide (H.Adj c e)) = decide (P e) := by
        by_cases h1 : H.Adj a e <;> by_cases h2 : H.Adj b e <;> by_cases h3 : H.Adj c e <;> simp [P, h1, h2, h3]
      rw [hd, he]
    rw [hmatch, hker]
    linarith [hQ3a {x : V | P x} hW_ge]
  · simp [hcond]

lemma sum_t_b3_ts_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (r0 r1 r2 re : Fin 3) (rae rbe rce : Bool)
    (hb3 : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col a = r0 → col b = r1 → col c = r2 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V) :
    0 ≤ ∑ v : Fin 5 → V, t_b3_ts r0 r1 r2 re rae rbe rce (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => ?_)))
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg (fun e _ => ?_)
  simp only [t_b3_ts]
  by_cases hcond : (!decide (H.Adj a b) && !decide (H.Adj a c) && !decide (H.Adj b c) &&
      (col a == r0) && (col b == r1) && (col c == r2) && (col e == re) &&
      (decide (H.Adj a e) == rae) && (decide (H.Adj b e) == rbe) && (decide (H.Adj c e) == rce)) = true
  · simp only [hcond, ↓reduceIte]
    rw [sum_sub_union3 H a b c]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, ha⟩, hb⟩, hc⟩, _⟩, _⟩, _⟩, _⟩
    have := hb3 a b c hab hac hbc ha hb hc; omega
  · simp [hcond]


private def idx_r1_0 (cb cc : Fin 3) (eab eac ebc : Bool) : Nat :=
  (match cb.val with | 0 => (match cc.val with | 0 => 0 | 1 => (if eab then 0 else (if eac then (if ebc then 4 else 3) else (if ebc then 2 else 1))) | _ => (if eab then 0 else (if eac then (if ebc then 8 else 7) else (if ebc then 6 else 5)))) | 1 => (match cc.val with | 0 => (if eab then (if eac then 0 else (if ebc then 4 else 3)) else (if eac then 0 else (if ebc then 2 else 1))) | 1 => (if eab then (if eac then (if ebc then 0 else 11) else (if ebc then 0 else 10)) else (if eac then (if ebc then 0 else 10) else (if ebc then 0 else 9))) | _ => (if eab then (if eac then (if ebc then 0 else 18) else (if ebc then 17 else 16)) else (if eac then (if ebc then 15 else 14) else (if ebc then 13 else 12)))) | _ => (match cc.val with | 0 => (if eab then (if eac then 0 else (if ebc then 8 else 7)) else (if eac then 0 else (if ebc then 6 else 5))) | 1 => (if eab then (if eac then (if ebc then 0 else 18) else (if ebc then 15 else 14)) else (if eac then (if ebc then 17 else 16) else (if ebc then 13 else 12))) | _ => (if eab then (if eac then (if ebc then 0 else 21) else (if ebc then 0 else 20)) else (if eac then (if ebc then 0 else 20) else (if ebc then 0 else 19)))))

private def idx_cb_r2_00 (rc : Fin 3) (rac rbc : Bool) : Nat :=
  (match rc.val with | 0 => 0 | 1 => (if rac then (if rbc then 4 else 3) else (if rbc then 2 else 1)) | _ => (if rac then (if rbc then 8 else 7) else (if rbc then 6 else 5)))

private def idx_cb_r2_01 (rc : Fin 3) (rac rbc : Bool) : Nat :=
  (match rc.val with | 0 => (if rac then 0 else (if rbc then 1 else 0)) | 1 => (if rac then (if rbc then 0 else 3) else (if rbc then 0 else 2)) | _ => (if rac then (if rbc then 7 else 6) else (if rbc then 5 else 4)))

private def idx_deg_r2_00_0 (rc : Fin 3) (rac rbc : Bool) : Nat :=
  (match rc.val with | 0 => 0 | 1 => (if rac then (if rbc then 4 else 3) else (if rbc then 2 else 1)) | _ => (if rac then (if rbc then 8 else 7) else (if rbc then 6 else 5)))

private def idx_deg_r2_01_0 (rc : Fin 3) (rac rbc : Bool) : Nat :=
  (match rc.val with | 0 => (if rac then 0 else (if rbc then 1 else 0)) | 1 => (if rac then (if rbc then 0 else 3) else (if rbc then 0 else 2)) | _ => (if rac then (if rbc then 7 else 6) else (if rbc then 5 else 4)))

private def idx_deg_r2_01_1 (rc : Fin 3) (rac rbc : Bool) : Nat :=
  (match rc.val with | 0 => (if rac then 0 else (if rbc then 1 else 0)) | 1 => (if rac then (if rbc then 0 else 3) else (if rbc then 0 else 2)) | _ => (if rac then (if rbc then 0 else 6) else (if rbc then 5 else 4)))

private def idx_r3_000_000 (rc : Fin 3) (rad rbd rcd : Bool) : Nat :=
  (match rc.val with | 0 => 0 | 1 => (if rad then (if rbd then (if rcd then 8 else 7) else (if rcd then 6 else 5)) else (if rbd then (if rcd then 4 else 3) else (if rcd then 2 else 1))) | _ => (if rad then (if rbd then (if rcd then 16 else 15) else (if rcd then 14 else 13)) else (if rbd then (if rcd then 12 else 11) else (if rcd then 10 else 9))))

private def idx_r3_001_000 (rc : Fin 3) (rad rbd rcd : Bool) : Nat :=
  (match rc.val with | 0 => (if rad then 0 else (if rbd then 0 else (if rcd then 1 else 0))) | 1 => (if rad then (if rbd then (if rcd then 0 else 5) else (if rcd then 0 else 4)) else (if rbd then (if rcd then 0 else 3) else (if rcd then 0 else 2))) | _ => (if rad then (if rbd then (if rcd then 13 else 12) else (if rcd then 11 else 10)) else (if rbd then (if rcd then 9 else 8) else (if rcd then 7 else 6))))

private def idx_r3_001_001 (rc : Fin 3) (rad rbd rcd : Bool) : Nat :=
  (match rc.val with | 0 => (if rad then 0 else (if rbd then 0 else (if rcd then 1 else 0))) | 1 => (if rad then (if rbd then (if rcd then 0 else 5) else (if rcd then 0 else 4)) else (if rbd then (if rcd then 0 else 3) else (if rcd then 0 else 2))) | _ => (if rad then (if rbd then (if rcd then 0 else 11) else (if rcd then 10 else 9)) else (if rbd then (if rcd then 0 else 8) else (if rcd then 7 else 6))))

private def idx_r3_001_011 (rc : Fin 3) (rad rbd rcd : Bool) : Nat :=
  (match rc.val with | 0 => (if rad then 0 else (if rbd then 0 else (if rcd then 1 else 0))) | 1 => (if rad then (if rbd then (if rcd then 0 else 5) else (if rcd then 0 else 4)) else (if rbd then (if rcd then 0 else 3) else (if rcd then 0 else 2))) | _ => (if rad then (if rbd then (if rcd then 0 else 10) else (if rcd then 0 else 9)) else (if rbd then (if rcd then 0 else 8) else (if rcd then 7 else 6))))

private def idx_r3_012_000 (rc : Fin 3) (rad rbd rcd : Bool) : Nat :=
  (match rc.val with | 0 => (if rad then 0 else (if rbd then (if rcd then 3 else 2) else (if rcd then 1 else 0))) | 1 => (if rad then (if rbd then 0 else (if rcd then 7 else 6)) else (if rbd then 0 else (if rcd then 5 else 4))) | _ => (if rad then (if rbd then (if rcd then 0 else 11) else (if rcd then 0 else 10)) else (if rbd then (if rcd then 0 else 9) else (if rcd then 0 else 8))))

private def idx_r3_012_001 (rc : Fin 3) (rad rbd rcd : Bool) : Nat :=
  (match rc.val with | 0 => (if rad then 0 else (if rbd then (if rcd then 0 else 2) else (if rcd then 1 else 0))) | 1 => (if rad then (if rbd then 0 else (if rcd then 6 else 5)) else (if rbd then 0 else (if rcd then 4 else 3))) | _ => (if rad then (if rbd then (if rcd then 0 else 10) else (if rcd then 0 else 9)) else (if rbd then (if rcd then 0 else 8) else (if rcd then 0 else 7))))

private def idx_r3_012_011 (rc : Fin 3) (rad rbd rcd : Bool) : Nat :=
  (match rc.val with | 0 => (if rad then 0 else (if rbd then (if rcd then 0 else 2) else (if rcd then 1 else 0))) | 1 => (if rad then (if rbd then 0 else (if rcd then 0 else 5)) else (if rbd then 0 else (if rcd then 4 else 3))) | _ => (if rad then (if rbd then (if rcd then 0 else 9) else (if rcd then 0 else 8)) else (if rbd then (if rcd then 0 else 7) else (if rcd then 0 else 6))))

private def idx_u2_one (ca cb : Fin 3) (eab : Bool) : Nat :=
  (match ca.val with | 0 => (match cb.val with | 0 => 0 | 1 => (if eab then 2 else 1) | _ => (if eab then 4 else 3)) | 1 => (match cb.val with | 0 => (if eab then 2 else 1) | 1 => (if eab then 0 else 5) | _ => (if eab then 7 else 6)) | _ => (match cb.val with | 0 => (if eab then 4 else 3) | 1 => (if eab then 7 else 6) | _ => (if eab then 0 else 8)))



-- The 5 grouped PSD block families (each computes flag indices ONCE per block for fast kernel evaluation):
private def evalPairs (ws : List (ℤ × (Nat → ℤ))) (i j : Nat) : ℤ :=
  ws.foldl (fun acc p => acc + p.1 * (p.2 i * p.2 j)) 0

lemma evalPairs_eq_sum (ws : List (ℤ × (Nat → ℤ))) (i j : Nat) :
    evalPairs ws i j = (ws.map (fun p => p.1 * (p.2 i * p.2 j))).sum := by
  dsimp [evalPairs]
  rw [foldl_add_eq_sum, zero_add]

private def t_sos_r1_0_list (ws : List (ℤ × (Nat → ℤ))) (g : CG5) : ℤ :=
  if g.c0 == 0 then
    evalPairs ws (idx_r1_0 g.c1 g.c2 g.ab g.ac g.bc) (idx_r1_0 g.c3 g.c4 g.ad g.ae g.de)
  else 0

private def t_sos_r3_list (r0 r1 r2 : Fin 3) (rab rac rbc : Bool)
    (idx : Fin 3 → Bool → Bool → Bool → Nat) (ws : List (ℤ × (Nat → ℤ))) (g : CG5) : ℤ :=
  if g.c0 == r0 && g.c1 == r1 && g.c2 == r2 && g.ab == rab && g.ac == rac && g.bc == rbc then
    evalPairs ws (idx g.c3 g.ad g.bd g.cd) (idx g.c4 g.ae g.be g.ce)
  else 0

private def t_sos_cb_r2_list (r0 r1 : Fin 3)
    (idx : Fin 3 → Bool → Bool → Nat) (ws : List (ℤ × (Nat → ℤ))) (g : CG5) : ℤ :=
  if g.c0 == r0 && g.c1 == r1 && !g.ab then
    (1 - 2 * (if g.ae || g.be then 1 else 0)) *
      evalPairs ws (idx g.c2 g.ac g.bc) (idx g.c3 g.ad g.bd)
  else 0

private def t_sos_deg_r2_list (r0 r1 : Fin 3) (rab : Bool)
    (idx : Fin 3 → Bool → Bool → Nat) (ws : List (ℤ × (Nat → ℤ))) (g : CG5) : ℤ :=
  if g.c0 == r0 && g.c1 == r1 && g.ab == rab then
    (2 - 5 * (if g.ae then 1 else 0)) *
      evalPairs ws (idx g.c2 g.ac g.bc) (idx g.c3 g.ad g.bd)
  else 0

private def t_sos_u2_one_list (ws : List (ℤ × (Nat → ℤ))) (g : CG5) : ℤ :=
  evalPairs ws (idx_u2_one g.c0 g.c1 g.ab) (idx_u2_one g.c2 g.c3 g.cd)

lemma sum_t_sos_r1_0_list_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (ws : List (ℤ × (Nat → ℤ))) (hws : ∀ p ∈ ws, 0 ≤ p.1) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_r1_0_list ws (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => ?_)
  simp only [t_sos_r1_0_list]
  by_cases ha : (col a == 0) = true
  · simp only [ha, ↓reduceIte, evalPairs_eq_sum]
    induction ws with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      have hp : 0 ≤ p.1 := hws p (by simp)
      have hrest := ih (fun q hq => hws q (List.mem_cons_of_mem _ hq))
      let f : V → V → ℤ := fun x y => p.2 (idx_r1_0 (col x) (col y) (decide (H.Adj a x)) (decide (H.Adj a y)) (decide (H.Adj x y)))
      have hfac : (∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, p.1 * (f b c * f d e)) =
          p.1 * (∑ b : V, ∑ c : V, f b c) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      exact add_nonneg (hfac ▸ mul_nonneg hp (sq_nonneg _)) hrest
  · simp [ha]

lemma sum_t_sos_r3_list_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (r0 r1 r2 : Fin 3) (rab rac rbc : Bool)
    (idx : Fin 3 → Bool → Bool → Bool → Nat) (ws : List (ℤ × (Nat → ℤ))) (hws : ∀ p ∈ ws, 0 ≤ p.1) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_r3_list r0 r1 r2 rab rac rbc idx ws (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => ?_)))
  simp only [t_sos_r3_list]
  by_cases hcond : ((col a == r0) && (col b == r1) && (col c == r2) &&
      (decide (H.Adj a b) == rab) && (decide (H.Adj a c) == rac) && (decide (H.Adj b c) == rbc)) = true
  · simp only [hcond, ↓reduceIte, evalPairs_eq_sum]
    induction ws with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      have hp : 0 ≤ p.1 := hws p (by simp)
      have hrest := ih (fun q hq => hws q (List.mem_cons_of_mem _ hq))
      let f : V → ℤ := fun x => p.2 (idx (col x) (decide (H.Adj a x)) (decide (H.Adj b x)) (decide (H.Adj c x)))
      have hfac : (∑ d : V, ∑ e : V, p.1 * (f d * f e)) = p.1 * (∑ d : V, f d) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      exact add_nonneg (hfac ▸ mul_nonneg hp (sq_nonneg _)) hrest
  · simp [hcond]

lemma sum_t_sos_cb_r2_list_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (r0 r1 : Fin 3) (idx : Fin 3 → Bool → Bool → Nat) (ws : List (ℤ × (Nat → ℤ))) (hws : ∀ p ∈ ws, 0 ≤ p.1) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_cb_r2_list r0 r1 idx ws (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))
  simp only [t_sos_cb_r2_list]
  by_cases hcond : ((col a == r0) && (col b == r1) && !decide (H.Adj a b)) = true
  · simp only [hcond, ↓reduceIte, evalPairs_eq_sum]
    have hna : ¬ H.Adj a b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      exact hcond.2
    let g : V → ℤ := fun e => 1 - 2 * (if decide (H.Adj a e) || decide (H.Adj b e) then 1 else 0)
    have hg : 0 ≤ ∑ e : V, g e := by
      dsimp only [g]; rw [sum_sub_union2 H a b]; have := hCaseB a b hna; omega
    induction ws with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      have hp : 0 ≤ p.1 := hws p (by simp)
      have hrest := ih (fun q hq => hws q (List.mem_cons_of_mem _ hq))
      let f : V → ℤ := fun x => p.2 (idx (col x) (decide (H.Adj a x)) (decide (H.Adj b x)))
      have hfac : (∑ c : V, ∑ d : V, ∑ e : V, g e * (p.1 * (f c * f d))) =
          p.1 * ((∑ e : V, g e) * (∑ c : V, f c) ^ 2) := by
        have h1 : ∀ c d : V, (∑ e : V, g e * (p.1 * (f c * f d))) = (∑ e : V, g e) * (p.1 * (f c * f d)) :=
          fun c d => (Finset.sum_mul _ _ _).symm
        simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
      exact add_nonneg (hfac ▸ mul_nonneg hp (mul_nonneg hg (sq_nonneg _))) hrest
  · simp [hcond]

lemma sum_t_sos_deg_r2_list_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (r0 r1 : Fin 3) (rab : Bool) (idx : Fin 3 → Bool → Bool → Nat) (ws : List (ℤ × (Nat → ℤ))) (hws : ∀ p ∈ ws, 0 ≤ p.1) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_deg_r2_list r0 r1 rab idx ws (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))
  simp only [t_sos_deg_r2_list]
  by_cases hcond : ((col a == r0) && (col b == r1) && (decide (H.Adj a b) == rab)) = true
  · simp only [hcond, ↓reduceIte, evalPairs_eq_sum]
    let g : V → ℤ := fun e => 2 - 5 * (if decide (H.Adj a e) then 1 else 0)
    have hg : 0 ≤ ∑ e : V, g e := by
      have h2 : (∑ e : V, g e) = -(∑ e : V, (if decide (H.Adj a e) then (5 - 2 : ℤ) else (-2 : ℤ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        dsimp only [g]; by_cases h : H.Adj a e <;> simp [h]
      rw [h2, sum_deg_lin H a 2 5]
      have := hdeg a; omega
    induction ws with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      have hp : 0 ≤ p.1 := hws p (by simp)
      have hrest := ih (fun q hq => hws q (List.mem_cons_of_mem _ hq))
      let f : V → ℤ := fun x => p.2 (idx (col x) (decide (H.Adj a x)) (decide (H.Adj b x)))
      have hfac : (∑ c : V, ∑ d : V, ∑ e : V, g e * (p.1 * (f c * f d))) =
          p.1 * ((∑ e : V, g e) * (∑ c : V, f c) ^ 2) := by
        have h1 : ∀ c d : V, (∑ e : V, g e * (p.1 * (f c * f d))) = (∑ e : V, g e) * (p.1 * (f c * f d)) :=
          fun c d => (Finset.sum_mul _ _ _).symm
        simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
      exact add_nonneg (hfac ▸ mul_nonneg hp (mul_nonneg hg (sq_nonneg _))) hrest
  · simp [hcond]

lemma sum_t_sos_u2_one_list_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (ws : List (ℤ × (Nat → ℤ))) (hws : ∀ p ∈ ws, 0 ≤ p.1) :
    0 ≤ ∑ v : Fin 5 → V, t_sos_u2_one_list ws (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  simp only [t_sos_u2_one_list, evalPairs_eq_sum]
  induction ws with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    have hp : 0 ≤ p.1 := hws p (by simp)
    have hrest := ih (fun q hq => hws q (List.mem_cons_of_mem _ hq))
    let f : V → V → ℤ := fun x y => p.2 (idx_u2_one (col x) (col y) (decide (H.Adj x y)))
    have hfac : (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ _e : V, p.1 * (f a b * f c d)) =
        p.1 * ((Fintype.card V : ℤ) * (∑ a : V, ∑ b : V, f a b) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
    exact add_nonneg (hfac ▸ mul_nonneg hp (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) hrest


/- ## Section 4: Six Exact 71-Orbit 3-Colored Flag Algebra Certificates -/


lemma sum_add_nonneg {α : Type*} [Fintype α] {f g : α → ℤ}
    (hf : 0 ≤ ∑ x : α, f x) (hg : 0 ≤ ∑ x : α, g x) :
    0 ≤ ∑ x : α, (f x + g x) := by
  rw [Finset.sum_add_distrib]; linarith

lemma sum_const_mul_nonneg {α : Type*} [Fintype α] {c : ℤ} {f : α → ℤ}
    (hc : 0 ≤ c) (hf : 0 ≤ ∑ x : α, f x) :
    0 ≤ ∑ x : α, c * f x := by
  rw [← Finset.mul_sum]; exact mul_nonneg hc hf

lemma sum_zero_nonneg {α : Type*} [Fintype α] :
    (0 : ℤ) ≤ ∑ _x : α, (0 : ℤ) := by simp


/- ### Universal Coset-Reduced & Matrix-Evaluated `symEval720` Engine -/

private def Perm5.comp (p q : Perm5) : Perm5 :=
  ⟨p.apply q.p0, p.apply q.p1, p.apply q.p2, p.apply q.p3, p.apply q.p4⟩

private def swap01 : Perm5 := ⟨1, 0, 2, 3, 4⟩
private def swap12 : Perm5 := ⟨0, 2, 1, 3, 4⟩
private def swap23 : Perm5 := ⟨0, 1, 3, 2, 4⟩
private def swap34 : Perm5 := ⟨0, 1, 2, 4, 3⟩

private def stab8_u2 : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨1, 0, 2, 3, 4⟩, ⟨0, 1, 3, 2, 4⟩, ⟨1, 0, 3, 2, 4⟩,
  ⟨2, 3, 0, 1, 4⟩, ⟨3, 2, 0, 1, 4⟩, ⟨2, 3, 1, 0, 4⟩, ⟨3, 2, 1, 0, 4⟩
]

private def stab8_r1 : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 2, 1, 3, 4⟩, ⟨0, 1, 2, 4, 3⟩, ⟨0, 2, 1, 4, 3⟩,
  ⟨0, 3, 4, 1, 2⟩, ⟨0, 4, 3, 1, 2⟩, ⟨0, 3, 4, 2, 1⟩, ⟨0, 4, 3, 2, 1⟩
]

private def stab2_de : List Perm5 := [⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 2, 4, 3⟩]
private def stab2_cd : List Perm5 := [⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 3, 2, 4⟩]

private def reps15_u2 : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 2, 4, 3⟩, ⟨0, 1, 3, 4, 2⟩, ⟨0, 2, 1, 3, 4⟩, ⟨0, 2, 1, 4, 3⟩, ⟨0, 2, 3, 4, 1⟩,
  ⟨0, 3, 1, 2, 4⟩, ⟨0, 3, 1, 4, 2⟩, ⟨0, 3, 2, 4, 1⟩, ⟨0, 4, 1, 2, 3⟩, ⟨0, 4, 1, 3, 2⟩, ⟨0, 4, 2, 3, 1⟩,
  ⟨1, 2, 3, 4, 0⟩, ⟨1, 3, 2, 4, 0⟩, ⟨1, 4, 2, 3, 0⟩
]

private def reps15_r1 : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 3, 2, 4⟩, ⟨0, 1, 4, 2, 3⟩, ⟨1, 0, 2, 3, 4⟩, ⟨1, 0, 3, 2, 4⟩, ⟨1, 0, 4, 2, 3⟩,
  ⟨2, 0, 1, 3, 4⟩, ⟨2, 0, 3, 1, 4⟩, ⟨2, 0, 4, 1, 3⟩, ⟨3, 0, 1, 2, 4⟩, ⟨3, 0, 2, 1, 4⟩, ⟨3, 0, 4, 1, 2⟩,
  ⟨4, 0, 1, 2, 3⟩, ⟨4, 0, 2, 1, 3⟩, ⟨4, 0, 3, 1, 2⟩
]

private def reps60_de : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 3, 2, 4⟩, ⟨0, 1, 4, 2, 3⟩, ⟨0, 2, 1, 3, 4⟩, ⟨0, 2, 3, 1, 4⟩, ⟨0, 2, 4, 1, 3⟩,
  ⟨0, 3, 1, 2, 4⟩, ⟨0, 3, 2, 1, 4⟩, ⟨0, 3, 4, 1, 2⟩, ⟨0, 4, 1, 2, 3⟩, ⟨0, 4, 2, 1, 3⟩, ⟨0, 4, 3, 1, 2⟩,
  ⟨1, 0, 2, 3, 4⟩, ⟨1, 0, 3, 2, 4⟩, ⟨1, 0, 4, 2, 3⟩, ⟨1, 2, 0, 3, 4⟩, ⟨1, 2, 3, 0, 4⟩, ⟨1, 2, 4, 0, 3⟩,
  ⟨1, 3, 0, 2, 4⟩, ⟨1, 3, 2, 0, 4⟩, ⟨1, 3, 4, 0, 2⟩, ⟨1, 4, 0, 2, 3⟩, ⟨1, 4, 2, 0, 3⟩, ⟨1, 4, 3, 0, 2⟩,
  ⟨2, 0, 1, 3, 4⟩, ⟨2, 0, 3, 1, 4⟩, ⟨2, 0, 4, 1, 3⟩, ⟨2, 1, 0, 3, 4⟩, ⟨2, 1, 3, 0, 4⟩, ⟨2, 1, 4, 0, 3⟩,
  ⟨2, 3, 0, 1, 4⟩, ⟨2, 3, 1, 0, 4⟩, ⟨2, 3, 4, 0, 1⟩, ⟨2, 4, 0, 1, 3⟩, ⟨2, 4, 1, 0, 3⟩, ⟨2, 4, 3, 0, 1⟩,
  ⟨3, 0, 1, 2, 4⟩, ⟨3, 0, 2, 1, 4⟩, ⟨3, 0, 4, 1, 2⟩, ⟨3, 1, 0, 2, 4⟩, ⟨3, 1, 2, 0, 4⟩, ⟨3, 1, 4, 0, 2⟩,
  ⟨3, 2, 0, 1, 4⟩, ⟨3, 2, 1, 0, 4⟩, ⟨3, 2, 4, 0, 1⟩, ⟨3, 4, 0, 1, 2⟩, ⟨3, 4, 1, 0, 2⟩, ⟨3, 4, 2, 0, 1⟩,
  ⟨4, 0, 1, 2, 3⟩, ⟨4, 0, 2, 1, 3⟩, ⟨4, 0, 3, 1, 2⟩, ⟨4, 1, 0, 2, 3⟩, ⟨4, 1, 2, 0, 3⟩, ⟨4, 1, 3, 0, 2⟩,
  ⟨4, 2, 0, 1, 3⟩, ⟨4, 2, 1, 0, 3⟩, ⟨4, 2, 3, 0, 1⟩, ⟨4, 3, 0, 1, 2⟩, ⟨4, 3, 1, 0, 2⟩, ⟨4, 3, 2, 0, 1⟩
]

private def reps60_cd : List Perm5 := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 2, 4, 3⟩, ⟨0, 1, 3, 4, 2⟩, ⟨0, 2, 1, 3, 4⟩, ⟨0, 2, 1, 4, 3⟩, ⟨0, 2, 3, 4, 1⟩,
  ⟨0, 3, 1, 2, 4⟩, ⟨0, 3, 1, 4, 2⟩, ⟨0, 3, 2, 4, 1⟩, ⟨0, 4, 1, 2, 3⟩, ⟨0, 4, 1, 3, 2⟩, ⟨0, 4, 2, 3, 1⟩,
  ⟨1, 0, 2, 3, 4⟩, ⟨1, 0, 2, 4, 3⟩, ⟨1, 0, 3, 4, 2⟩, ⟨1, 2, 0, 3, 4⟩, ⟨1, 2, 0, 4, 3⟩, ⟨1, 2, 3, 4, 0⟩,
  ⟨1, 3, 0, 2, 4⟩, ⟨1, 3, 0, 4, 2⟩, ⟨1, 3, 2, 4, 0⟩, ⟨1, 4, 0, 2, 3⟩, ⟨1, 4, 0, 3, 2⟩, ⟨1, 4, 2, 3, 0⟩,
  ⟨2, 0, 1, 3, 4⟩, ⟨2, 0, 1, 4, 3⟩, ⟨2, 0, 3, 4, 1⟩, ⟨2, 1, 0, 3, 4⟩, ⟨2, 1, 0, 4, 3⟩, ⟨2, 1, 3, 4, 0⟩,
  ⟨2, 3, 0, 1, 4⟩, ⟨2, 3, 0, 4, 1⟩, ⟨2, 3, 1, 4, 0⟩, ⟨2, 4, 0, 1, 3⟩, ⟨2, 4, 0, 3, 1⟩, ⟨2, 4, 1, 3, 0⟩,
  ⟨3, 0, 1, 2, 4⟩, ⟨3, 0, 1, 4, 2⟩, ⟨3, 0, 2, 4, 1⟩, ⟨3, 1, 0, 2, 4⟩, ⟨3, 1, 0, 4, 2⟩, ⟨3, 1, 2, 4, 0⟩,
  ⟨3, 2, 0, 1, 4⟩, ⟨3, 2, 0, 4, 1⟩, ⟨3, 2, 1, 4, 0⟩, ⟨3, 4, 0, 1, 2⟩, ⟨3, 4, 0, 2, 1⟩, ⟨3, 4, 1, 2, 0⟩,
  ⟨4, 0, 1, 2, 3⟩, ⟨4, 0, 1, 3, 2⟩, ⟨4, 0, 2, 3, 1⟩, ⟨4, 1, 0, 2, 3⟩, ⟨4, 1, 0, 3, 2⟩, ⟨4, 1, 2, 3, 0⟩,
  ⟨4, 2, 0, 1, 3⟩, ⟨4, 2, 0, 3, 1⟩, ⟨4, 2, 1, 3, 0⟩, ⟨4, 3, 0, 1, 2⟩, ⟨4, 3, 0, 2, 1⟩, ⟨4, 3, 1, 2, 0⟩
]


private def perm5Code (p : Perm5) : Nat :=
  p.p4.val + 5 * (p.p3.val + 5 * (p.p2.val + 5 * (p.p1.val + 5 * p.p0.val)))

private def perm5LE (a b : Perm5) : Bool := Nat.ble (perm5Code a) (perm5Code b)

private def insPerm5 (le : Perm5 → Perm5 → Bool) (x : Perm5) : List Perm5 → List Perm5
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insPerm5 le x ys

private def isortPerm5 (le : Perm5 → Perm5 → Bool) : List Perm5 → List Perm5
  | [] => []
  | x :: xs => insPerm5 le x (isortPerm5 le xs)

lemma insPerm5_perm (le : Perm5 → Perm5 → Bool) (x : Perm5) :
    ∀ l : List Perm5, (insPerm5 le x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    simp only [insPerm5]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (insPerm5_perm le x ys)).trans (List.Perm.swap x y ys)

lemma isortPerm5_perm (le : Perm5 → Perm5 → Bool) :
    ∀ l : List Perm5, (isortPerm5 le l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insPerm5_perm le x (isortPerm5 le xs)).trans (List.Perm.cons x (isortPerm5_perm le xs))

lemma coset_u2_ok :
    isortPerm5 perm5LE (reps15_u2.flatMap (fun p => stab8_u2.map (Perm5.comp p))) = allPerms5 := by decide +kernel

lemma coset_r1_ok :
    isortPerm5 perm5LE (reps15_r1.flatMap (fun p => stab8_r1.map (Perm5.comp p))) = allPerms5 := by decide +kernel

lemma coset_de_ok :
    isortPerm5 perm5LE (reps60_de.flatMap (fun p => stab2_de.map (Perm5.comp p))) = allPerms5 := by decide +kernel

lemma coset_cd_ok :
    isortPerm5 perm5LE (reps60_cd.flatMap (fun p => stab2_cd.map (Perm5.comp p))) = allPerms5 := by decide +kernel

lemma edgeCG5_symm (g : CG5) (i j : Fin 5) : edgeCG5 g i j = edgeCG5 g j i := by
  fin_cases i <;> fin_cases j <;> rfl

private def swap34CG5 (g : CG5) : CG5 :=
  ⟨g.c0, g.c1, g.c2, g.c4, g.c3, g.ab, g.ac, g.ae, g.ad, g.bc, g.be, g.bd, g.ce, g.cd, g.de⟩

private def swap23CG5 (g : CG5) : CG5 :=
  ⟨g.c0, g.c1, g.c3, g.c2, g.c4, g.ab, g.ad, g.ac, g.ae, g.bd, g.bc, g.be, g.cd, g.de, g.ce⟩

lemma permCG5_comp_swap34 (cp : ColPerm3) (p : Perm5) (g : CG5) :
    permCG5 cp (p.comp swap34) g = swap34CG5 (permCG5 cp p g) := by
  simp only [permCG5, Perm5.comp, Perm5.apply, swap34, swap34CG5]
  congr 1; exact edgeCG5_symm g p.p4 p.p3

lemma permCG5_comp_swap23 (cp : ColPerm3) (p : Perm5) (g : CG5) :
    permCG5 cp (p.comp swap23) g = swap23CG5 (permCG5 cp p g) := by
  simp only [permCG5, Perm5.comp, Perm5.apply, swap23, swap23CG5]
  congr 1; exact edgeCG5_symm g p.p3 p.p2

lemma Perm5.apply_0 (p : Perm5) : p.apply 0 = p.p0 := rfl
lemma Perm5.apply_1 (p : Perm5) : p.apply 1 = p.p1 := rfl
lemma Perm5.apply_2 (p : Perm5) : p.apply 2 = p.p2 := rfl
lemma Perm5.apply_3 (p : Perm5) : p.apply 3 = p.p3 := rfl
lemma Perm5.apply_4 (p : Perm5) : p.apply 4 = p.p4 := rfl

lemma sum_allPerms5_coset (reps stab : List Perm5) (f : Perm5 → ℤ)
    (hok : isortPerm5 perm5LE (reps.flatMap (fun p => stab.map (Perm5.comp p))) = allPerms5) :
    (allPerms5.map f).sum = (reps.map (fun p => (stab.map (fun q => f (p.comp q))).sum)).sum := by
  have hperm : allPerms5.Perm (reps.flatMap (fun p => stab.map (Perm5.comp p))) :=
    hok ▸ isortPerm5_perm perm5LE _
  rw [(hperm.map f).sum_eq, List.map_flatMap]
  have hflat : ∀ (rs : List Perm5),
      (rs.flatMap (fun p => (stab.map (Perm5.comp p)).map f)).sum =
      (rs.map (fun p => (stab.map (fun q => f (p.comp q))).sum)).sum := by
    intro rs
    induction rs with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
      rw [List.map_map]; rfl
  exact hflat reps

lemma foldr_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) :
    l.foldr (fun x acc => Int.add (f x) acc) 0 = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]; rfl

lemma symEval720_eq_vp_outer (F : CG5 → ℤ) (g : CG5) :
    symEval720 F g = (allPerms5.map (fun vp => (allColPerms3.map (fun cp => F (permCG5 cp vp g))).sum)).sum := by
  rw [symEval720_eq_sum_equiv, Finset.sum_comm]
  rw [← List.sum_toFinset _ allPerms5_nodup, allPerms5_toFinset_eq_image,
    Finset.sum_image (fun a _ b _ h => Perm5.ofEquiv_inj h)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← List.sum_toFinset _ allColPerms3_nodup, allColPerms3_toFinset_eq_image,
    Finset.sum_image (fun a _ b _ h => ColPerm3.ofEquiv_inj h)]

lemma symEval720_add (F G : CG5 → ℤ) (g : CG5) :
    symEval720 (fun x => F x + G x) g = symEval720 F g + symEval720 G g := by
  simp only [symEval720_eq_sum_equiv, Finset.sum_add_distrib]

lemma symEval720_const_mul (c : ℤ) (F : CG5 → ℤ) (g : CG5) :
    symEval720 (fun x => c * F x) g = c * symEval720 F g := by
  simp only [symEval720_eq_sum_equiv, Finset.mul_sum]

lemma symEval720_zero (g : CG5) : symEval720 (fun _ => 0) g = 0 := by
  simp only [symEval720_eq_sum_equiv, Finset.sum_const_zero]

lemma symEval720_congr {F G : CG5 → ℤ} (h : ∀ x : CG5, F x = G x) (g : CG5) :
    symEval720 F g = symEval720 G g := by
  simp only [symEval720_eq_sum_equiv, h]

-- 1. Closed form for `t_e_ge`:
private def eCount (g : CG5) : ℤ :=
  (if g.ab then 1 else 0) + (if g.ac then 1 else 0) + (if g.ad then 1 else 0) + (if g.ae then 1 else 0) +
  (if g.bc then 1 else 0) + (if g.bd then 1 else 0) + (if g.be then 1 else 0) +
  (if g.cd then 1 else 0) + (if g.ce then 1 else 0) + (if g.de then 1 else 0)

lemma count_edge_pair_allPerms5 :
    ∀ i j : Fin 5, i < j →
      (allPerms5.map (fun vp => if (vp.p0 == i && vp.p1 == j) || (vp.p0 == j && vp.p1 == i) then (1 : ℤ) else 0)).sum = 12 := by
  decide +kernel

lemma sum_allPerms5_edge01 (g : CG5) :
    (allPerms5.map (fun vp => if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0)).sum = 12 * eCount g := by
  have hpt : ∀ vp : Perm5, (if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) =
      (if (vp.p0 == 0 && vp.p1 == 1) || (vp.p0 == 1 && vp.p1 == 0) then (1 : ℤ) else 0) * (if g.ab then 1 else 0) +
      (if (vp.p0 == 0 && vp.p1 == 2) || (vp.p0 == 2 && vp.p1 == 0) then (1 : ℤ) else 0) * (if g.ac then 1 else 0) +
      (if (vp.p0 == 0 && vp.p1 == 3) || (vp.p0 == 3 && vp.p1 == 0) then (1 : ℤ) else 0) * (if g.ad then 1 else 0) +
      (if (vp.p0 == 0 && vp.p1 == 4) || (vp.p0 == 4 && vp.p1 == 0) then (1 : ℤ) else 0) * (if g.ae then 1 else 0) +
      (if (vp.p0 == 1 && vp.p1 == 2) || (vp.p0 == 2 && vp.p1 == 1) then (1 : ℤ) else 0) * (if g.bc then 1 else 0) +
      (if (vp.p0 == 1 && vp.p1 == 3) || (vp.p0 == 3 && vp.p1 == 1) then (1 : ℤ) else 0) * (if g.bd then 1 else 0) +
      (if (vp.p0 == 1 && vp.p1 == 4) || (vp.p0 == 4 && vp.p1 == 1) then (1 : ℤ) else 0) * (if g.be then 1 else 0) +
      (if (vp.p0 == 2 && vp.p1 == 3) || (vp.p0 == 3 && vp.p1 == 2) then (1 : ℤ) else 0) * (if g.cd then 1 else 0) +
      (if (vp.p0 == 2 && vp.p1 == 4) || (vp.p0 == 4 && vp.p1 == 2) then (1 : ℤ) else 0) * (if g.ce then 1 else 0) +
      (if (vp.p0 == 3 && vp.p1 == 4) || (vp.p0 == 4 && vp.p1 == 3) then (1 : ℤ) else 0) * (if g.de then 1 else 0) := by
    intro ⟨p0, p1, _, _, _⟩
    fin_cases p0 <;> fin_cases p1 <;> simp [edgeCG5]
  have hmap_add : ∀ (l : List Perm5) (f1 f2 : Perm5 → ℤ),
      (l.map (fun x => f1 x + f2 x)).sum = (l.map f1).sum + (l.map f2).sum := by
    intro l f1 f2; induction l with | nil => simp | cons a t ih => simp [ih]; ring
  have hmap_mul : ∀ (l : List Perm5) (f1 : Perm5 → ℤ) (c : ℤ),
      (l.map (fun x => f1 x * c)).sum = (l.map f1).sum * c := by
    intro l f1 c; induction l with | nil => simp | cons a t ih => simp [ih]; ring
  rw [List.map_congr_left (fun vp _ => hpt vp)]
  simp only [hmap_add, hmap_mul,
    count_edge_pair_allPerms5 0 1 (by decide), count_edge_pair_allPerms5 0 2 (by decide),
    count_edge_pair_allPerms5 0 3 (by decide), count_edge_pair_allPerms5 0 4 (by decide),
    count_edge_pair_allPerms5 1 2 (by decide), count_edge_pair_allPerms5 1 3 (by decide),
    count_edge_pair_allPerms5 1 4 (by decide), count_edge_pair_allPerms5 2 3 (by decide),
    count_edge_pair_allPerms5 2 4 (by decide), count_edge_pair_allPerms5 3 4 (by decide)]
  dsimp only [eCount]; ring

lemma symEval720_t_e_ge (num den : ℤ) (g : CG5) :
    symEval720 (t_e_ge num den) g = 72 * eCount g * den - 1440 * num := by
  have hsplit : ∀ x : CG5, t_e_ge num den x = den * (if x.ab then 1 else 0) + (-2 * num) := by
    intro x; dsimp only [t_e_ge]; cases x.ab <;> simp; ring
  rw [symEval720_congr hsplit g, symEval720_add, symEval720_const_mul]
  have hc : symEval720 (fun _ => -2 * num) g = -1440 * num := by
    rw [symEval720_eq_sum_equiv]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    norm_num; ring
  have he : symEval720 (fun x => if x.ab then (1 : ℤ) else 0) g = 72 * eCount g := by
    rw [symEval720_eq_vp_outer]
    have h6 : ∀ vp : Perm5, (allColPerms3.map (fun cp => if (permCG5 cp vp g).ab then (1 : ℤ) else 0)).sum =
        6 * (if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) := by
      intro vp
      change (if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) +
        ((if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) +
        ((if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) +
        ((if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) +
        ((if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) +
        ((if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0) + 0))))) =
        6 * (if edgeCG5 g vp.p0 vp.p1 then (1 : ℤ) else 0)
      ring
    rw [List.map_congr_left (fun vp _ => h6 vp)]
    have hmul : ∀ (l : List Perm5) (f : Perm5 → ℤ), (l.map (fun x => 6 * f x)).sum = 6 * (l.map f).sum := by
      intro l f; induction l with | nil => simp | cons a t ih => simp [ih]; ring
    rw [hmul, sum_allPerms5_edge01]; ring
  rw [hc, he]; ring

-- 2. Strict forcing & analytic color-perm collapse:
private def forceF3 (x : Fin 3) (k : Fin 3 → ℤ) : ℤ :=
  match x.val with | 0 => k 0 | 1 => k 1 | _ => k 2

private def forceB (b : Bool) (k : Bool → ℤ) : ℤ := if b then k true else k false

lemma forceF3_eq (x : Fin 3) (k : Fin 3 → ℤ) : forceF3 x k = k x := by
  fin_cases x <;> rfl

lemma forceB_eq (b : Bool) (k : Bool → ℤ) : forceB b k = k b := by
  cases b <;> rfl

private def cpOf0 (u0 : Fin 3) (flip : Bool) : ColPerm3 :=
  match u0.val with
  | 0 => if flip then ⟨0, 2, 1⟩ else ⟨0, 1, 2⟩
  | 1 => if flip then ⟨2, 0, 1⟩ else ⟨1, 0, 2⟩
  | _ => if flip then ⟨2, 1, 0⟩ else ⟨1, 2, 0⟩

private def cpOf01 (u0 u1 : Fin 3) : ColPerm3 :=
  match u0.val with
  | 0 => match u1.val with | 1 => ⟨0, 1, 2⟩ | _ => ⟨0, 2, 1⟩
  | 1 => match u1.val with | 0 => ⟨1, 0, 2⟩ | _ => ⟨2, 0, 1⟩
  | _ => match u1.val with | 0 => ⟨1, 2, 0⟩ | _ => ⟨2, 1, 0⟩

private def withCP (cp : ColPerm3) (u0 u1 u2 u3 u4 : Fin 3)
    (ab ac ad ae bc bd be cd ce de : Bool) (F : CG5 → ℤ) : ℤ :=
  forceF3 (cp.apply u0) fun c0 => forceF3 (cp.apply u1) fun c1 =>
  forceF3 (cp.apply u2) fun c2 => forceF3 (cp.apply u3) fun c3 =>
  forceF3 (cp.apply u4) fun c4 =>
  F ⟨c0, c1, c2, c3, c4, ab, ac, ad, ae, bc, bd, be, cd, ce, de⟩

lemma withCP_eq (cp : ColPerm3) (vp : Perm5) (g : CG5) (F : CG5 → ℤ) :
    withCP cp (colCG5 g vp.p0) (colCG5 g vp.p1) (colCG5 g vp.p2) (colCG5 g vp.p3) (colCG5 g vp.p4)
      (edgeCG5 g vp.p0 vp.p1) (edgeCG5 g vp.p0 vp.p2) (edgeCG5 g vp.p0 vp.p3) (edgeCG5 g vp.p0 vp.p4)
      (edgeCG5 g vp.p1 vp.p2) (edgeCG5 g vp.p1 vp.p3) (edgeCG5 g vp.p1 vp.p4)
      (edgeCG5 g vp.p2 vp.p3) (edgeCG5 g vp.p2 vp.p4) (edgeCG5 g vp.p3 vp.p4) F =
    F (permCG5 cp vp g) := by
  simp only [withCP, forceF3_eq, permCG5]

lemma int_add_eq (a b : ℤ) : Int.add a b = a + b := rfl
lemma int_mul_eq (a b : ℤ) : Int.mul a b = a * b := rfl
lemma int_neg_eq (a : ℤ) : Int.neg a = -a := rfl

private def cpOf1 (u : Fin 3) (flip : Bool) : ColPerm3 :=
  match u.val with
  | 0 => if flip then ⟨1, 2, 0⟩ else ⟨1, 0, 2⟩
  | 1 => if flip then ⟨2, 1, 0⟩ else ⟨0, 1, 2⟩
  | _ => if flip then ⟨2, 0, 1⟩ else ⟨0, 2, 1⟩

lemma sum_colPerms_c0 (F : CG5 → ℤ) (h0 : ∀ x : CG5, x.c0 ≠ 0 → F x = 0)
    (vp : Perm5) (g : CG5) :
    (allColPerms3.map (fun cp => F (permCG5 cp vp g))).sum =
      F (permCG5 (cpOf0 (colCG5 g vp.p0) false) vp g) +
      F (permCG5 (cpOf0 (colCG5 g vp.p0) true) vp g) := by
  have hstep : ∀ (u0 : Fin 3), colCG5 g vp.p0 = u0 →
      (allColPerms3.map (fun cp => F (permCG5 cp vp g))).sum =
        F (permCG5 (cpOf0 u0 false) vp g) + F (permCG5 (cpOf0 u0 true) vp g) := by
    intro u0 hu0
    have hzero : ∀ cp : ColPerm3, cp.apply u0 ≠ 0 → F (permCG5 cp vp g) = 0 := fun cp hne =>
      h0 _ (by simp only [permCG5, hu0]; exact hne)
    fin_cases u0 <;>
      simp only [allColPerms3, cpOf0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Bool.false_eq_true, ↓reduceIte, add_zero]
    · rw [hzero ⟨1,0,2⟩ (by decide), hzero ⟨1,2,0⟩ (by decide), hzero ⟨2,0,1⟩ (by decide), hzero ⟨2,1,0⟩ (by decide)]; ring
    · rw [hzero ⟨0,1,2⟩ (by decide), hzero ⟨0,2,1⟩ (by decide), hzero ⟨1,2,0⟩ (by decide), hzero ⟨2,1,0⟩ (by decide)]; ring
    · rw [hzero ⟨0,1,2⟩ (by decide), hzero ⟨0,2,1⟩ (by decide), hzero ⟨1,0,2⟩ (by decide), hzero ⟨2,0,1⟩ (by decide)]; ring
  exact hstep (colCG5 g vp.p0) rfl

lemma sum_colPerms_c00 (F : CG5 → ℤ) (h00 : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 0) → F x = 0)
    (vp : Perm5) (g : CG5) :
    (allColPerms3.map (fun cp => F (permCG5 cp vp g))).sum =
      if Nat.beq (colCG5 g vp.p0).val (colCG5 g vp.p1).val then
        F (permCG5 (cpOf0 (colCG5 g vp.p0) false) vp g) +
        F (permCG5 (cpOf0 (colCG5 g vp.p0) true) vp g)
      else 0 := by
  have hstep : ∀ (u0 u1 : Fin 3), colCG5 g vp.p0 = u0 → colCG5 g vp.p1 = u1 →
      (allColPerms3.map (fun cp => F (permCG5 cp vp g))).sum =
        if Nat.beq u0.val u1.val then
          F (permCG5 (cpOf0 u0 false) vp g) + F (permCG5 (cpOf0 u0 true) vp g)
        else 0 := by
    intro u0 u1 hu0 hu1
    have hz : ∀ cp : ColPerm3, (cp.apply u0 ≠ 0 ∨ cp.apply u1 ≠ 0) → F (permCG5 cp vp g) = 0 :=
      fun cp h => h00 _ (by simp only [permCG5, hu0, hu1]; exact h)
    fin_cases u0 <;> fin_cases u1 <;>
      simp only [allColPerms3, cpOf0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Bool.false_eq_true, ↓reduceIte, add_zero]
    all_goals first
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,0,1⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨1,0,2⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,0,1⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨2,0,1⟩ (by decide)]; simp)
  exact hstep (colCG5 g vp.p0) (colCG5 g vp.p1) rfl rfl

lemma sum_colPerms_c01 (F : CG5 → ℤ) (h01 : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 1) → F x = 0)
    (vp : Perm5) (g : CG5) :
    (allColPerms3.map (fun cp => F (permCG5 cp vp g))).sum =
      if Nat.beq (colCG5 g vp.p0).val (colCG5 g vp.p1).val then 0
      else F (permCG5 (cpOf01 (colCG5 g vp.p0) (colCG5 g vp.p1)) vp g) := by
  have hstep : ∀ (u0 u1 : Fin 3), colCG5 g vp.p0 = u0 → colCG5 g vp.p1 = u1 →
      (allColPerms3.map (fun cp => F (permCG5 cp vp g))).sum =
        if Nat.beq u0.val u1.val then 0 else F (permCG5 (cpOf01 u0 u1) vp g) := by
    intro u0 u1 hu0 hu1
    have hz : ∀ cp : ColPerm3, (cp.apply u0 ≠ 0 ∨ cp.apply u1 ≠ 1) → F (permCG5 cp vp g) = 0 :=
      fun cp h => h01 _ (by simp only [permCG5, hu0, hu1]; exact h)
    fin_cases u0 <;> fin_cases u1 <;>
      simp only [allColPerms3, cpOf01, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    all_goals first
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,0,1⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,2,1⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,0,1⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,0,1⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,0,1⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨2,0,1⟩ (by decide), hz ⟨2,1,0⟩ (by decide)]; simp)
      | (rw [hz ⟨0,1,2⟩ (by decide), hz ⟨0,2,1⟩ (by decide), hz ⟨1,0,2⟩ (by decide), hz ⟨1,2,0⟩ (by decide), hz ⟨2,0,1⟩ (by decide)]; simp)
  exact hstep (colCG5 g vp.p0) (colCG5 g vp.p1) rfl rfl

-- 3. Precomputed matrix SOS wrappers (direct match tables, 1 step per lookup!):
lemma idx_r1_0_lt : ∀ cb cc : Fin 3, ∀ eab eac ebc : Bool, idx_r1_0 cb cc eab eac ebc < 22 := by decide +kernel
lemma idx_r1_0_comm : ∀ cb cc : Fin 3, ∀ eab eac ebc : Bool, idx_r1_0 cc cb eac eab ebc = idx_r1_0 cb cc eab eac ebc := by decide +kernel
lemma idx_u2_one_lt : ∀ ca cb : Fin 3, ∀ eab : Bool, idx_u2_one ca cb eab < 9 := by decide +kernel
lemma idx_u2_one_comm : ∀ ca cb : Fin 3, ∀ eab : Bool, idx_u2_one cb ca eab = idx_u2_one ca cb eab := by decide +kernel
lemma idx_cb_r2_00_lt : ∀ rc : Fin 3, ∀ rac rbc : Bool, idx_cb_r2_00 rc rac rbc < 9 := by decide +kernel
lemma idx_cb_r2_01_lt : ∀ rc : Fin 3, ∀ rac rbc : Bool, idx_cb_r2_01 rc rac rbc < 8 := by decide +kernel
lemma idx_deg_r2_00_0_lt : ∀ rc : Fin 3, ∀ rac rbc : Bool, idx_deg_r2_00_0 rc rac rbc < 9 := by decide +kernel
lemma idx_deg_r2_01_0_lt : ∀ rc : Fin 3, ∀ rac rbc : Bool, idx_deg_r2_01_0 rc rac rbc < 8 := by decide +kernel
lemma idx_deg_r2_01_1_lt : ∀ rc : Fin 3, ∀ rac rbc : Bool, idx_deg_r2_01_1 rc rac rbc < 7 := by decide +kernel
lemma idx_r3_000_000_lt : ∀ rc : Fin 3, ∀ rad rbd rcd : Bool, idx_r3_000_000 rc rad rbd rcd < 17 := by decide +kernel
lemma idx_r3_001_000_lt : ∀ rc : Fin 3, ∀ rad rbd rcd : Bool, idx_r3_001_000 rc rad rbd rcd < 14 := by decide +kernel
lemma idx_r3_001_001_lt : ∀ rc : Fin 3, ∀ rad rbd rcd : Bool, idx_r3_001_001 rc rad rbd rcd < 12 := by decide +kernel
lemma idx_r3_001_011_lt : ∀ rc : Fin 3, ∀ rad rbd rcd : Bool, idx_r3_001_011 rc rad rbd rcd < 11 := by decide +kernel
lemma idx_r3_012_000_lt : ∀ rc : Fin 3, ∀ rad rbd rcd : Bool, idx_r3_012_000 rc rad rbd rcd < 12 := by decide +kernel
lemma idx_r3_012_001_lt : ∀ rc : Fin 3, ∀ rad rbd rcd : Bool, idx_r3_012_001 rc rad rbd rcd < 11 := by decide +kernel
lemma idx_r3_012_011_lt : ∀ rc : Fin 3, ∀ rad rbd rcd : Bool, idx_r3_012_011 rc rad rbd rcd < 10 := by decide +kernel


private def t_sos_u2_one_mat (Q : Nat → Nat → ℤ) (g : CG5) : ℤ :=
  Q (idx_u2_one g.c0 g.c1 g.ab) (idx_u2_one g.c2 g.c3 g.cd)

private def t_sos_r1_0_mat (Q : Nat → Nat → ℤ) (g : CG5) : ℤ :=
  if Nat.beq g.c0.val 0 then
    Q (idx_r1_0 g.c1 g.c2 g.ab g.ac g.bc) (idx_r1_0 g.c3 g.c4 g.ad g.ae g.de)
  else 0

private def t_sos_r3_mat (r0 r1 r2 : Fin 3) (rab rac rbc : Bool)
    (idx : Fin 3 → Bool → Bool → Bool → Nat) (Q : Nat → Nat → ℤ) (g : CG5) : ℤ :=
  if Nat.beq g.c0.val r0.val && Nat.beq g.c1.val r1.val && Nat.beq g.c2.val r2.val &&
     g.ab == rab && g.ac == rac && g.bc == rbc then
    Q (idx g.c3 g.ad g.bd g.cd) (idx g.c4 g.ae g.be g.ce)
  else 0

private def t_sos_cb_r2_mat (r0 r1 : Fin 3)
    (idx : Fin 3 → Bool → Bool → Nat) (Q : Nat → Nat → ℤ) (g : CG5) : ℤ :=
  if Nat.beq g.c0.val r0.val && Nat.beq g.c1.val r1.val && !g.ab then
    (if g.ae || g.be then -1 else 1) * Q (idx g.c2 g.ac g.bc) (idx g.c3 g.ad g.bd)
  else 0

private def t_sos_deg_r2_mat (r0 r1 : Fin 3) (rab : Bool)
    (idx : Fin 3 → Bool → Bool → Nat) (Q : Nat → Nat → ℤ) (g : CG5) : ℤ :=
  if Nat.beq g.c0.val r0.val && Nat.beq g.c1.val r1.val && g.ab == rab then
    (if g.ae then -3 else 2) * Q (idx g.c2 g.ac g.bc) (idx g.c3 g.ad g.bd)
  else 0

lemma fin3_beq_eq_nat_beq (a b : Fin 3) : (a == b) = Nat.beq a.val b.val := by
  fin_cases a <;> fin_cases b <;> rfl

lemma fin3_beq_zero (a : Fin 3) : (a == (0 : Fin 3)) = Nat.beq a.val 0 := by
  fin_cases a <;> rfl

lemma fin3_beq_one (a : Fin 3) : (a == (1 : Fin 3)) = Nat.beq a.val 1 := by
  fin_cases a <;> rfl

lemma t_sos_u2_one_mat_eq (ws : List (ℤ × (Nat → ℤ))) (Q : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin 9, evalPairs ws i.val j.val = Q i.val j.val) (g : CG5) :
    t_sos_u2_one_list ws g = t_sos_u2_one_mat Q g :=
  hQ ⟨_, idx_u2_one_lt g.c0 g.c1 g.ab⟩ ⟨_, idx_u2_one_lt g.c2 g.c3 g.cd⟩

lemma t_sos_r1_0_mat_eq (ws : List (ℤ × (Nat → ℤ))) (Q : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin 22, evalPairs ws i.val j.val = Q i.val j.val) (g : CG5) :
    t_sos_r1_0_list ws g = t_sos_r1_0_mat Q g := by
  dsimp only [t_sos_r1_0_list, t_sos_r1_0_mat]
  rw [fin3_beq_zero g.c0]
  split_ifs
  · exact hQ ⟨_, idx_r1_0_lt g.c1 g.c2 g.ab g.ac g.bc⟩ ⟨_, idx_r1_0_lt g.c3 g.c4 g.ad g.ae g.de⟩
  · rfl

lemma t_sos_r3_mat_eq (r0 r1 r2 : Fin 3) (rab rac rbc : Bool) (m : Nat)
    (idx : Fin 3 → Bool → Bool → Bool → Nat) (hidx : ∀ rc rad rbd rcd, idx rc rad rbd rcd < m)
    (ws : List (ℤ × (Nat → ℤ))) (Q : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin m, evalPairs ws i.val j.val = Q i.val j.val) (g : CG5) :
    t_sos_r3_list r0 r1 r2 rab rac rbc idx ws g = t_sos_r3_mat r0 r1 r2 rab rac rbc idx Q g := by
  dsimp only [t_sos_r3_list, t_sos_r3_mat]
  rw [fin3_beq_eq_nat_beq g.c0 r0, fin3_beq_eq_nat_beq g.c1 r1, fin3_beq_eq_nat_beq g.c2 r2]
  split_ifs
  · exact hQ ⟨_, hidx g.c3 g.ad g.bd g.cd⟩ ⟨_, hidx g.c4 g.ae g.be g.ce⟩
  · rfl

lemma t_sos_cb_r2_mat_eq (r0 r1 : Fin 3) (m : Nat)
    (idx : Fin 3 → Bool → Bool → Nat) (hidx : ∀ rc rac rbc, idx rc rac rbc < m)
    (ws : List (ℤ × (Nat → ℤ))) (Q : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin m, evalPairs ws i.val j.val = Q i.val j.val) (g : CG5) :
    t_sos_cb_r2_list r0 r1 idx ws g = t_sos_cb_r2_mat r0 r1 idx Q g := by
  dsimp only [t_sos_cb_r2_list, t_sos_cb_r2_mat]
  rw [fin3_beq_eq_nat_beq g.c0 r0, fin3_beq_eq_nat_beq g.c1 r1]
  by_cases hcond : (Nat.beq g.c0.val r0.val && Nat.beq g.c1.val r1.val && !g.ab) = true
  · simp only [hcond, ↓reduceIte]
    have hw : (1 - 2 * (if (g.ae || g.be) = true then (1 : ℤ) else 0)) =
        (if (g.ae || g.be) = true then -1 else 1) := by cases g.ae <;> cases g.be <;> decide
    rw [hw, hQ ⟨_, hidx g.c2 g.ac g.bc⟩ ⟨_, hidx g.c3 g.ad g.bd⟩]
  · have hf : (Nat.beq g.c0.val r0.val && Nat.beq g.c1.val r1.val && !g.ab) = false := Bool.eq_false_iff.mpr hcond
    simp only [hf, Bool.false_eq_true, ↓reduceIte]

lemma t_sos_deg_r2_mat_eq (r0 r1 : Fin 3) (rab : Bool) (m : Nat)
    (idx : Fin 3 → Bool → Bool → Nat) (hidx : ∀ rc rac rbc, idx rc rac rbc < m)
    (ws : List (ℤ × (Nat → ℤ))) (Q : Nat → Nat → ℤ)
    (hQ : ∀ i j : Fin m, evalPairs ws i.val j.val = Q i.val j.val) (g : CG5) :
    t_sos_deg_r2_list r0 r1 rab idx ws g = t_sos_deg_r2_mat r0 r1 rab idx Q g := by
  dsimp only [t_sos_deg_r2_list, t_sos_deg_r2_mat]
  rw [fin3_beq_eq_nat_beq g.c0 r0, fin3_beq_eq_nat_beq g.c1 r1]
  by_cases hcond : (Nat.beq g.c0.val r0.val && Nat.beq g.c1.val r1.val && g.ab == rab) = true
  · simp only [hcond, ↓reduceIte]
    have hw : (2 - 5 * (if g.ae = true then (1 : ℤ) else 0)) =
        (if g.ae = true then -3 else 2) := by cases g.ae <;> decide
    rw [hw, hQ ⟨_, hidx g.c2 g.ac g.bc⟩ ⟨_, hidx g.c3 g.ad g.bd⟩]
  · have hf : (Nat.beq g.c0.val r0.val && Nat.beq g.c1.val r1.val && g.ab == rab) = false := Bool.eq_false_iff.mpr hcond
    simp only [hf, Bool.false_eq_true, ↓reduceIte]

-- 4. Fast coset evaluators for u2_one (15 reps), r1_0 (15 reps), de (60 reps), cd (60 reps):
private def sum_u2_fast (Q : Nat → Nat → ℤ) (g : CG5) : ℤ :=
  8 * reps15_u2.foldr (fun vp acc =>
    Int.add (
      forceF3 (colCG5 g vp.p0) fun u0 => forceF3 (colCG5 g vp.p1) fun u1 =>
      forceF3 (colCG5 g vp.p2) fun u2 => forceF3 (colCG5 g vp.p3) fun u3 =>
      forceB (edgeCG5 g vp.p0 vp.p1) fun ab => forceB (edgeCG5 g vp.p2 vp.p3) fun cd =>
      allColPerms3.foldr (fun cp acc2 =>
        Int.add (
          forceF3 (cp.apply u0) fun c0 => forceF3 (cp.apply u1) fun c1 =>
          forceF3 (cp.apply u2) fun c2 => forceF3 (cp.apply u3) fun c3 =>
          Q (idx_u2_one c0 c1 ab) (idx_u2_one c2 c3 cd)) acc2) 0) acc) 0

lemma symEval720_u2_mat (Q : Nat → Nat → ℤ)
    (hQsym : ∀ i j : Fin 9, Q i.val j.val = Q j.val i.val) (g : CG5) :
    symEval720 (t_sos_u2_one_mat Q) g = sum_u2_fast Q g := by
  rw [symEval720_eq_vp_outer, sum_allPerms5_coset reps15_u2 stab8_u2 _ coset_u2_ok]
  have hinv : ∀ (p : Perm5) (q : Perm5), q ∈ stab8_u2 → ∀ cp : ColPerm3,
      t_sos_u2_one_mat Q (permCG5 cp (p.comp q) g) = t_sos_u2_one_mat Q (permCG5 cp p g) := by
    intro p q hq cp
    have hqsym : ∀ i j : Nat, i < 9 → j < 9 → Q i j = Q j i := fun i j hi hj => hQsym ⟨i, hi⟩ ⟨j, hj⟩
    simp only [stab8_u2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [t_sos_u2_one_mat, permCG5, Perm5.comp, Perm5.apply_0, Perm5.apply_1, Perm5.apply_2, Perm5.apply_3, Perm5.apply_4]
    · rw [edgeCG5_symm g p.p1 p.p0, idx_u2_one_comm]
    · rw [edgeCG5_symm g p.p3 p.p2, idx_u2_one_comm (cp.apply (colCG5 g p.p2))]
    · rw [edgeCG5_symm g p.p1 p.p0, edgeCG5_symm g p.p3 p.p2, idx_u2_one_comm, idx_u2_one_comm (cp.apply (colCG5 g p.p2))]
    · exact hqsym _ _ (idx_u2_one_lt _ _ _) (idx_u2_one_lt _ _ _)
    · rw [edgeCG5_symm g p.p3 p.p2, idx_u2_one_comm (cp.apply (colCG5 g p.p2))]
      exact hqsym _ _ (idx_u2_one_lt _ _ _) (idx_u2_one_lt _ _ _)
    · rw [edgeCG5_symm g p.p1 p.p0, idx_u2_one_comm (cp.apply (colCG5 g p.p0))]
      exact hqsym _ _ (idx_u2_one_lt _ _ _) (idx_u2_one_lt _ _ _)
    · rw [edgeCG5_symm g p.p1 p.p0, edgeCG5_symm g p.p3 p.p2, idx_u2_one_comm (cp.apply (colCG5 g p.p0)), idx_u2_one_comm (cp.apply (colCG5 g p.p2))]
      exact hqsym _ _ (idx_u2_one_lt _ _ _) (idx_u2_one_lt _ _ _)
  have h8 : ∀ p : Perm5,
      (stab8_u2.map (fun q => (allColPerms3.map (fun cp => t_sos_u2_one_mat Q (permCG5 cp (p.comp q) g))).sum)).sum =
      8 * (allColPerms3.map (fun cp => t_sos_u2_one_mat Q (permCG5 cp p g))).sum := by
    intro p
    have hcongr : ∀ q ∈ stab8_u2,
        (allColPerms3.map (fun cp => t_sos_u2_one_mat Q (permCG5 cp (p.comp q) g))).sum =
        (allColPerms3.map (fun cp => t_sos_u2_one_mat Q (permCG5 cp p g))).sum := fun q hq => by
      congr 1; exact List.map_congr_left (fun cp _ => hinv p q hq cp)
    rw [List.map_congr_left hcongr]
    simp only [stab8_u2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [List.map_congr_left (fun p _ => h8 p)]
  have hmul : ∀ (l : List Perm5) (f : Perm5 → ℤ), (l.map (fun x => 8 * f x)).sum = 8 * (l.map f).sum := by
    intro l f; induction l with | nil => simp | cons a t ih => simp [ih]; ring
  rw [hmul]
  dsimp only [sum_u2_fast]
  rw [foldr_add_eq_sum]
  congr 1; congr 1
  refine List.map_congr_left (fun vp _ => ?_)
  simp only [forceF3_eq, forceB_eq, foldr_add_eq_sum, t_sos_u2_one_mat, permCG5]

private def sum_r1_fast (Q : Nat → Nat → ℤ) (g : CG5) : ℤ :=
  8 * reps15_r1.foldr (fun vp acc =>
    Int.add (
      forceF3 (colCG5 g vp.p0) fun u0 => forceF3 (colCG5 g vp.p1) fun u1 =>
      forceF3 (colCG5 g vp.p2) fun u2 => forceF3 (colCG5 g vp.p3) fun u3 => forceF3 (colCG5 g vp.p4) fun u4 =>
      forceB (edgeCG5 g vp.p0 vp.p1) fun ab => forceB (edgeCG5 g vp.p0 vp.p2) fun ac =>
      forceB (edgeCG5 g vp.p0 vp.p3) fun ad => forceB (edgeCG5 g vp.p0 vp.p4) fun ae =>
      forceB (edgeCG5 g vp.p1 vp.p2) fun bc => forceB (edgeCG5 g vp.p3 vp.p4) fun de =>
      let cpA := cpOf0 u0 false
      let cpB := cpOf0 u0 true
      Int.add
        (forceF3 (cpA.apply u1) fun a1 => forceF3 (cpA.apply u2) fun a2 =>
         forceF3 (cpA.apply u3) fun a3 => forceF3 (cpA.apply u4) fun a4 =>
         Q (idx_r1_0 a1 a2 ab ac bc) (idx_r1_0 a3 a4 ad ae de))
        (forceF3 (cpB.apply u1) fun b1 => forceF3 (cpB.apply u2) fun b2 =>
         forceF3 (cpB.apply u3) fun b3 => forceF3 (cpB.apply u4) fun b4 =>
         Q (idx_r1_0 b1 b2 ab ac bc) (idx_r1_0 b3 b4 ad ae de))) acc) 0

lemma symEval720_r1_mat (Q : Nat → Nat → ℤ)
    (hQsym : ∀ i j : Fin 22, Q i.val j.val = Q j.val i.val) (g : CG5) :
    symEval720 (t_sos_r1_0_mat Q) g = sum_r1_fast Q g := by
  rw [symEval720_eq_vp_outer, sum_allPerms5_coset reps15_r1 stab8_r1 _ coset_r1_ok]
  have hinv : ∀ (p : Perm5) (q : Perm5), q ∈ stab8_r1 → ∀ cp : ColPerm3,
      t_sos_r1_0_mat Q (permCG5 cp (p.comp q) g) = t_sos_r1_0_mat Q (permCG5 cp p g) := by
    intro p q hq cp
    have hqsym : ∀ i j : Nat, i < 22 → j < 22 → Q i j = Q j i := fun i j hi hj => hQsym ⟨i, hi⟩ ⟨j, hj⟩
    simp only [stab8_r1, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t_sos_r1_0_mat, permCG5, Perm5.comp]; refine if_congr Iff.rfl ?_ rfl;
       simp only [Perm5.apply_0, Perm5.apply_1, Perm5.apply_2, Perm5.apply_3, Perm5.apply_4])
    · rw [edgeCG5_symm g p.p2 p.p1, idx_r1_0_comm]
    · rw [edgeCG5_symm g p.p4 p.p3, idx_r1_0_comm (cp.apply (colCG5 g p.p3))]
    · rw [edgeCG5_symm g p.p2 p.p1, edgeCG5_symm g p.p4 p.p3, idx_r1_0_comm, idx_r1_0_comm (cp.apply (colCG5 g p.p3))]
    · exact hqsym _ _ (idx_r1_0_lt _ _ _ _ _) (idx_r1_0_lt _ _ _ _ _)
    · rw [edgeCG5_symm g p.p4 p.p3, idx_r1_0_comm (cp.apply (colCG5 g p.p3))]
      exact hqsym _ _ (idx_r1_0_lt _ _ _ _ _) (idx_r1_0_lt _ _ _ _ _)
    · rw [edgeCG5_symm g p.p2 p.p1, idx_r1_0_comm (cp.apply (colCG5 g p.p1))]
      exact hqsym _ _ (idx_r1_0_lt _ _ _ _ _) (idx_r1_0_lt _ _ _ _ _)
    · rw [edgeCG5_symm g p.p2 p.p1, edgeCG5_symm g p.p4 p.p3, idx_r1_0_comm (cp.apply (colCG5 g p.p1)), idx_r1_0_comm (cp.apply (colCG5 g p.p3))]
      exact hqsym _ _ (idx_r1_0_lt _ _ _ _ _) (idx_r1_0_lt _ _ _ _ _)
  have h8 : ∀ p : Perm5,
      (stab8_r1.map (fun q => (allColPerms3.map (fun cp => t_sos_r1_0_mat Q (permCG5 cp (p.comp q) g))).sum)).sum =
      8 * (allColPerms3.map (fun cp => t_sos_r1_0_mat Q (permCG5 cp p g))).sum := by
    intro p
    have hcongr : ∀ q ∈ stab8_r1,
        (allColPerms3.map (fun cp => t_sos_r1_0_mat Q (permCG5 cp (p.comp q) g))).sum =
        (allColPerms3.map (fun cp => t_sos_r1_0_mat Q (permCG5 cp p g))).sum := fun q hq => by
      congr 1; exact List.map_congr_left (fun cp _ => hinv p q hq cp)
    rw [List.map_congr_left hcongr]
    simp only [stab8_r1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [List.map_congr_left (fun p _ => h8 p)]
  have hmul : ∀ (l : List Perm5) (f : Perm5 → ℤ), (l.map (fun x => 8 * f x)).sum = 8 * (l.map f).sum := by
    intro l f; induction l with | nil => simp | cons a t ih => simp [ih]; ring
  rw [hmul]
  have h0 : ∀ x : CG5, x.c0 ≠ 0 → t_sos_r1_0_mat Q x = 0 := by
    intro x hx; dsimp only [t_sos_r1_0_mat]
    have : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact beq_false_of_ne hx
    simp [this]
  have hcp0_ok : ∀ (u0 : Fin 3) (fl : Bool), ((cpOf0 u0 fl).apply u0).val = 0 := by
    intro u0 fl; fin_cases u0 <;> cases fl <;> rfl
  dsimp only [sum_r1_fast]
  rw [foldr_add_eq_sum]
  congr 1; congr 1
  refine List.map_congr_left (fun vp _ => ?_)
  rw [sum_colPerms_c0 _ h0 vp g]
  simp only [forceF3_eq, forceB_eq, t_sos_r1_0_mat, permCG5, hcp0_ok]
  rfl

private def sum_de_fast (F_c00_sym F_c00_asym F_c01_sym F_c01_asym : CG5 → ℤ) (g : CG5) : ℤ :=
  reps60_de.foldr (fun vp acc =>
    Int.add (
      forceF3 (colCG5 g vp.p0) fun u0 => forceF3 (colCG5 g vp.p1) fun u1 =>
      forceF3 (colCG5 g vp.p2) fun u2 => forceF3 (colCG5 g vp.p3) fun u3 => forceF3 (colCG5 g vp.p4) fun u4 =>
      forceB (edgeCG5 g vp.p0 vp.p1) fun ab => forceB (edgeCG5 g vp.p0 vp.p2) fun ac =>
      forceB (edgeCG5 g vp.p0 vp.p3) fun ad => forceB (edgeCG5 g vp.p0 vp.p4) fun ae =>
      forceB (edgeCG5 g vp.p1 vp.p2) fun bc => forceB (edgeCG5 g vp.p1 vp.p3) fun bd => forceB (edgeCG5 g vp.p1 vp.p4) fun be =>
      forceB (edgeCG5 g vp.p2 vp.p3) fun cd => forceB (edgeCG5 g vp.p2 vp.p4) fun ce => forceB (edgeCG5 g vp.p3 vp.p4) fun de =>
      if Nat.beq u0.val u1.val then
        let f00 (x : CG5) : ℤ := Int.add (Int.mul 2 (F_c00_sym x)) (Int.add (F_c00_asym x) (F_c00_asym (swap34CG5 x)))
        Int.add (withCP (cpOf0 u0 false) u0 u1 u2 u3 u4 ab ac ad ae bc bd be cd ce de f00)
                (withCP (cpOf0 u0 true) u0 u1 u2 u3 u4 ab ac ad ae bc bd be cd ce de f00)
      else
        let f01 (x : CG5) : ℤ := Int.add (Int.mul 2 (F_c01_sym x)) (Int.add (F_c01_asym x) (F_c01_asym (swap34CG5 x)))
        withCP (cpOf01 u0 u1) u0 u1 u2 u3 u4 ab ac ad ae bc bd be cd ce de f01) acc) 0

lemma symEval720_de_fast
    (F_c00_sym F_c00_asym F_c01_sym F_c01_asym : CG5 → ℤ)
    (h00s : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 0) → F_c00_sym x = 0)
    (h00a : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 0) → F_c00_asym x = 0)
    (h01s : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 1) → F_c01_sym x = 0)
    (h01a : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 1) → F_c01_asym x = 0)
    (hsym00 : ∀ x : CG5, F_c00_sym (swap34CG5 x) = F_c00_sym x)
    (hsym01 : ∀ x : CG5, F_c01_sym (swap34CG5 x) = F_c01_sym x) (g : CG5) :
    symEval720 (fun x => (F_c00_sym x + F_c00_asym x) + (F_c01_sym x + F_c01_asym x)) g =
      sum_de_fast F_c00_sym F_c00_asym F_c01_sym F_c01_asym g := by
  rw [symEval720_eq_vp_outer, sum_allPerms5_coset reps60_de stab2_de _ coset_de_ok]
  dsimp only [sum_de_fast]
  rw [foldr_add_eq_sum]
  refine congrArg List.sum (List.map_congr_left fun vp _ => ?_)
  simp only [forceF3_eq, forceB_eq]
  have hcomp_id : vp.comp ⟨0, 1, 2, 3, 4⟩ = vp := by rcases vp with ⟨_,_,_,_,_⟩; rfl
  simp only [stab2_de, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcomp_id]
  have hswap : ∀ cp : ColPerm3, permCG5 cp (vp.comp ⟨0, 1, 2, 4, 3⟩) g = swap34CG5 (permCG5 cp vp g) :=
    fun cp => permCG5_comp_swap34 cp vp g
  simp_rw [hswap]
  have hcomb : ∀ (l : List ColPerm3) (f1 f2 : ColPerm3 → ℤ),
      (l.map f1).sum + (l.map f2).sum =
      (l.map (fun cp => f1 cp + f2 cp)).sum := by
    intro l f1 f2; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
  rw [hcomb allColPerms3]
  have hsplit : ∀ cp : ColPerm3,
      let x := permCG5 cp vp g
      ((F_c00_sym x + F_c00_asym x) + (F_c01_sym x + F_c01_asym x)) +
      ((F_c00_sym (swap34CG5 x) + F_c00_asym (swap34CG5 x)) +
        (F_c01_sym (swap34CG5 x) + F_c01_asym (swap34CG5 x))) =
      (2 * F_c00_sym x + (F_c00_asym x + F_c00_asym (swap34CG5 x))) +
      (2 * F_c01_sym x + (F_c01_asym x + F_c01_asym (swap34CG5 x))) := by
    intro cp; dsimp only; rw [hsym00, hsym01]; ring
  rw [List.map_congr_left (fun cp _ => hsplit cp), ← hcomb allColPerms3]
  have hf00_zero : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 0) →
      2 * F_c00_sym x + (F_c00_asym x + F_c00_asym (swap34CG5 x)) = 0 := fun x hx => by
    have hsw : (swap34CG5 x).c0 ≠ 0 ∨ (swap34CG5 x).c1 ≠ 0 := hx
    rw [h00s x hx, h00a x hx, h00a (swap34CG5 x) hsw]; ring
  have hf01_zero : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 1) →
      2 * F_c01_sym x + (F_c01_asym x + F_c01_asym (swap34CG5 x)) = 0 := fun x hx => by
    have hsw : (swap34CG5 x).c0 ≠ 0 ∨ (swap34CG5 x).c1 ≠ 1 := hx
    rw [h01s x hx, h01a x hx, h01a (swap34CG5 x) hsw]; ring
  rw [sum_colPerms_c00 _ hf00_zero vp g, sum_colPerms_c01 _ hf01_zero vp g]
  simp only [withCP_eq]
  by_cases hbeq : Nat.beq (colCG5 g vp.p0).val (colCG5 g vp.p1).val = true
  · simp only [hbeq, ↓reduceIte, int_add_eq, int_mul_eq]; ring
  · have hbf : Nat.beq (colCG5 g vp.p0).val (colCG5 g vp.p1).val = false := Bool.eq_false_iff.mpr hbeq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, int_add_eq, int_mul_eq]; ring

private def sum_cd_fast (F_c00_sym F_c00_asym F_c01_sym F_c01_asym : CG5 → ℤ) (g : CG5) : ℤ :=
  reps60_cd.foldr (fun vp acc =>
    Int.add (
      forceF3 (colCG5 g vp.p0) fun u0 => forceF3 (colCG5 g vp.p1) fun u1 =>
      forceF3 (colCG5 g vp.p2) fun u2 => forceF3 (colCG5 g vp.p3) fun u3 => forceF3 (colCG5 g vp.p4) fun u4 =>
      forceB (edgeCG5 g vp.p0 vp.p1) fun ab => forceB (edgeCG5 g vp.p0 vp.p2) fun ac =>
      forceB (edgeCG5 g vp.p0 vp.p3) fun ad => forceB (edgeCG5 g vp.p0 vp.p4) fun ae =>
      forceB (edgeCG5 g vp.p1 vp.p2) fun bc => forceB (edgeCG5 g vp.p1 vp.p3) fun bd => forceB (edgeCG5 g vp.p1 vp.p4) fun be =>
      forceB (edgeCG5 g vp.p2 vp.p3) fun cd => forceB (edgeCG5 g vp.p2 vp.p4) fun ce => forceB (edgeCG5 g vp.p3 vp.p4) fun de =>
      if Nat.beq u0.val u1.val then
        let f00 (x : CG5) : ℤ := Int.add (Int.mul 2 (F_c00_sym x)) (Int.add (F_c00_asym x) (F_c00_asym (swap23CG5 x)))
        Int.add (withCP (cpOf0 u0 false) u0 u1 u2 u3 u4 ab ac ad ae bc bd be cd ce de f00)
                (withCP (cpOf0 u0 true) u0 u1 u2 u3 u4 ab ac ad ae bc bd be cd ce de f00)
      else
        let f01 (x : CG5) : ℤ := Int.add (Int.mul 2 (F_c01_sym x)) (Int.add (F_c01_asym x) (F_c01_asym (swap23CG5 x)))
        withCP (cpOf01 u0 u1) u0 u1 u2 u3 u4 ab ac ad ae bc bd be cd ce de f01) acc) 0

lemma symEval720_cd_fast
    (F_c00_sym F_c00_asym F_c01_sym F_c01_asym : CG5 → ℤ)
    (h00s : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 0) → F_c00_sym x = 0)
    (h00a : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 0) → F_c00_asym x = 0)
    (h01s : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 1) → F_c01_sym x = 0)
    (h01a : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 1) → F_c01_asym x = 0)
    (hsym00 : ∀ x : CG5, F_c00_sym (swap23CG5 x) = F_c00_sym x)
    (hsym01 : ∀ x : CG5, F_c01_sym (swap23CG5 x) = F_c01_sym x) (g : CG5) :
    symEval720 (fun x => (F_c00_sym x + F_c00_asym x) + (F_c01_sym x + F_c01_asym x)) g =
      sum_cd_fast F_c00_sym F_c00_asym F_c01_sym F_c01_asym g := by
  rw [symEval720_eq_vp_outer, sum_allPerms5_coset reps60_cd stab2_cd _ coset_cd_ok]
  dsimp only [sum_cd_fast]
  rw [foldr_add_eq_sum]
  refine congrArg List.sum (List.map_congr_left fun vp _ => ?_)
  simp only [forceF3_eq, forceB_eq]
  have hcomp_id : vp.comp ⟨0, 1, 2, 3, 4⟩ = vp := by rcases vp with ⟨_,_,_,_,_⟩; rfl
  simp only [stab2_cd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcomp_id]
  have hswap : ∀ cp : ColPerm3, permCG5 cp (vp.comp ⟨0, 1, 3, 2, 4⟩) g = swap23CG5 (permCG5 cp vp g) :=
    fun cp => permCG5_comp_swap23 cp vp g
  simp_rw [hswap]
  have hcomb : ∀ (l : List ColPerm3) (f1 f2 : ColPerm3 → ℤ),
      (l.map f1).sum + (l.map f2).sum =
      (l.map (fun cp => f1 cp + f2 cp)).sum := by
    intro l f1 f2; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
  rw [hcomb allColPerms3]
  have hsplit : ∀ cp : ColPerm3,
      let x := permCG5 cp vp g
      ((F_c00_sym x + F_c00_asym x) + (F_c01_sym x + F_c01_asym x)) +
      ((F_c00_sym (swap23CG5 x) + F_c00_asym (swap23CG5 x)) +
        (F_c01_sym (swap23CG5 x) + F_c01_asym (swap23CG5 x))) =
      (2 * F_c00_sym x + (F_c00_asym x + F_c00_asym (swap23CG5 x))) +
      (2 * F_c01_sym x + (F_c01_asym x + F_c01_asym (swap23CG5 x))) := by
    intro cp; dsimp only; rw [hsym00, hsym01]; ring
  rw [List.map_congr_left (fun cp _ => hsplit cp), ← hcomb allColPerms3]
  have hf00_zero : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 0) →
      2 * F_c00_sym x + (F_c00_asym x + F_c00_asym (swap23CG5 x)) = 0 := fun x hx => by
    have hsw : (swap23CG5 x).c0 ≠ 0 ∨ (swap23CG5 x).c1 ≠ 0 := hx
    rw [h00s x hx, h00a x hx, h00a (swap23CG5 x) hsw]; ring
  have hf01_zero : ∀ x : CG5, (x.c0 ≠ 0 ∨ x.c1 ≠ 1) →
      2 * F_c01_sym x + (F_c01_asym x + F_c01_asym (swap23CG5 x)) = 0 := fun x hx => by
    have hsw : (swap23CG5 x).c0 ≠ 0 ∨ (swap23CG5 x).c1 ≠ 1 := hx
    rw [h01s x hx, h01a x hx, h01a (swap23CG5 x) hsw]; ring
  rw [sum_colPerms_c00 _ hf00_zero vp g, sum_colPerms_c01 _ hf01_zero vp g]
  simp only [withCP_eq]
  by_cases hbeq : Nat.beq (colCG5 g vp.p0).val (colCG5 g vp.p1).val = true
  · simp only [hbeq, ↓reduceIte, int_add_eq, int_mul_eq]; ring
  · have hbf : Nat.beq (colCG5 g vp.p0).val (colCG5 g vp.p1).val = false := Bool.eq_false_iff.mpr hbeq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, int_add_eq, int_mul_eq]; ring

-- 5. Tree-packed linear term wrappers (replace 26 separate linear terms by 1 O(1) lookup!):
private def t_cb_tree (r1 : Fin 3) (coeff : Fin 3 → Fin 3 → Bool → Bool → Bool → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if !g.ab && Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val then
    (if g.ae || g.be then -1 else 1) * coeff g.c2 g.c3 g.ac g.ad g.bc g.bd g.cd
  else 0

lemma sum_t_cb_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (r1 : Fin 3) (coeff : Fin 3 → Fin 3 → Bool → Bool → Bool → Bool → Bool → ℤ)
    (hnn : ∀ c2 c3 ac ad bc bd cd, 0 ≤ coeff c2 c3 ac ad bc bd cd) :
    0 ≤ ∑ v : Fin 5 → V, t_cb_tree r1 coeff (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => ?_
  simp only [t_cb_tree]
  by_cases hcond : (!decide (H.Adj a b) && Nat.beq (col a).val 0 && Nat.beq (col b).val r1.val) = true
  · simp only [hcond, ↓reduceIte, ← Finset.sum_mul]
    have hna : ¬ H.Adj a b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      exact hcond.1.1
    have hsum_e : (∑ e : V, if (decide (H.Adj a e) || decide (H.Adj b e)) = true then (-1 : ℤ) else 1) =
        (Fintype.card V : ℤ) - 2 * ((H.neighborSet a ∪ H.neighborSet b).ncard : ℤ) := by
      rw [← sum_sub_union2 H a b]
      refine Finset.sum_congr rfl fun e _ => ?_
      cases decide (H.Adj a e) <;> cases decide (H.Adj b e) <;> decide
    rw [hsum_e]
    have := hCaseB a b hna
    exact mul_nonneg (by omega) (hnn _ _ _ _ _ _ _)
  · simp [hcond]

private def t_mindeg_tree (r1 : Fin 3) (num den : ℤ) (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val then
    (if g.ae then den - num else -num) * coeff g.c2 g.ab g.ac g.bc
  else 0

lemma sum_t_mindeg_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (r1 : Fin 3) (num den : ℤ)
    (hmd : ∀ a : V, num * (Fintype.card V : ℤ) ≤ den * ((H.neighborSet a).ncard : ℤ))
    (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (hnn : ∀ c2 ab ac bc, 0 ≤ coeff c2 ab ac bc) :
    0 ≤ ∑ v : Fin 5 → V, t_mindeg_tree r1 num den coeff (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun _d _ => ?_
  simp only [t_mindeg_tree]
  by_cases hcond : (Nat.beq (col a).val 0 && Nat.beq (col b).val r1.val) = true
  · simp only [hcond, ↓reduceIte, ← Finset.sum_mul]
    rw [sum_deg_lin H a num den]
    exact mul_nonneg (by linarith [hmd a]) (hnn _ _ _ _)
  · simp [hcond]

private def t_floor_tree (coeff : Fin 3 → Fin 3 → ℤ) (g : CG5) : ℤ :=
  if !g.de then
    coeff g.c3 g.c4 *
      (25 * (if Nat.beq g.c0.val 0 then -1 else 1) *
        (if Nat.beq g.c1.val 0 && Nat.beq g.c2.val 1 && g.bc then 1 else 0) -
       (if Nat.beq g.c0.val 1 then 1 else 0))
  else 0

private def floor_sum6 (coeff : Fin 3 → Fin 3 → ℤ) (u0 u1 u2 u3 u4 : Fin 3) (bc : Bool) : ℤ :=
  let csym (cp : ColPerm3) : ℤ :=
    forceF3 (cp.apply u3) fun a3 => forceF3 (cp.apply u4) fun a4 =>
    Int.add (coeff a3 a4) (coeff a4 a3)
  let t1 : ℤ := Int.neg (Int.add (csym (cpOf1 u0 false)) (csym (cpOf1 u0 true)))
  let t2 : ℤ := if bc && !Nat.beq u1.val u2.val then
    let cp := cpOf01 u1 u2
    Int.mul (if Nat.beq (cp.apply u0).val 0 then -25 else 25) (csym cp)
    else 0
  Int.add t2 t1

lemma sum_allColPerms3_ind (f : ColPerm3 → ℤ) (p : ColPerm3) (hp : p ∈ allColPerms3) (c : ℤ) :
    (allColPerms3.map (fun cp => f cp * (if cp == p then c else 0))).sum = c * f p := by
  have h1 : ∀ a b : ColPerm3, (if a == b then c else 0) = if a = b then c else 0 := fun a b => by
    by_cases h : a = b <;> simp [h]
  simp_rw [h1]
  rw [← List.sum_toFinset _ allColPerms3_nodup, Finset.sum_eq_single p]
  · simp [mul_comm]
  · intro b _ hne; simp [hne]
  · intro hnot; exact absurd (List.mem_toFinset.mpr hp) hnot

lemma cpOf1_mem (u : Fin 3) (fl : Bool) : cpOf1 u fl ∈ allColPerms3 := by
  fin_cases u <;> cases fl <;> decide

lemma cpOf01_mem (u0 u1 : Fin 3) : cpOf01 u0 u1 ∈ allColPerms3 := by
  fin_cases u0 <;> fin_cases u1 <;> decide

private def floorCoeffLHS (cp : ColPerm3) (u0 u1 u2 : Fin 3) (bc : Bool) : ℤ :=
  25 * (if Nat.beq (cp.apply u0).val 0 then -1 else 1) *
    (if Nat.beq (cp.apply u1).val 0 && Nat.beq (cp.apply u2).val 1 && bc then 1 else 0) -
  (if Nat.beq (cp.apply u0).val 1 then 1 else 0)

private def floorCoeffRHS (cp : ColPerm3) (u0 u1 u2 : Fin 3) (bc : Bool) : ℤ :=
  (if cp == cpOf01 u1 u2 then
    (if bc && !Nat.beq u1.val u2.val then (if Nat.beq ((cpOf01 u1 u2).apply u0).val 0 then -25 else 25) else 0)
   else 0) -
  (if cp == cpOf1 u0 false then 1 else 0) -
  (if cp == cpOf1 u0 true then 1 else 0)

lemma floorCoeff_eq : ∀ cp ∈ allColPerms3, ∀ u0 u1 u2 : Fin 3, ∀ bc : Bool,
    floorCoeffLHS cp u0 u1 u2 bc = floorCoeffRHS cp u0 u1 u2 bc := by decide +kernel

lemma floor_sum6_aux (f : ColPerm3 → ℤ) (u0 u1 u2 : Fin 3) (bc : Bool) :
    (allColPerms3.map (fun cp => f cp * floorCoeffLHS cp u0 u1 u2 bc)).sum =
    (if bc && !Nat.beq u1.val u2.val then
      let cp := cpOf01 u1 u2
      (if Nat.beq (cp.apply u0).val 0 then -25 else 25) * f cp
     else 0) + (-(f (cpOf1 u0 false) + f (cpOf1 u0 true))) := by
  have hcongr : ∀ cp ∈ allColPerms3, f cp * floorCoeffLHS cp u0 u1 u2 bc =
      f cp * (if cp == cpOf01 u1 u2 then
        (if bc && !Nat.beq u1.val u2.val then (if Nat.beq ((cpOf01 u1 u2).apply u0).val 0 then -25 else 25) else 0)
       else 0) +
      (f cp * (if cp == cpOf1 u0 false then (-1 : ℤ) else 0) +
       f cp * (if cp == cpOf1 u0 true then (-1 : ℤ) else 0)) := fun cp hcp => by
    rw [floorCoeff_eq cp hcp u0 u1 u2 bc]; dsimp only [floorCoeffRHS]
    cases h1 : (cp == cpOf01 u1 u2) <;>
    cases h2 : (cp == cpOf1 u0 false) <;>
    cases h3 : (cp == cpOf1 u0 true) <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [List.map_congr_left hcongr]
  have hadd : ∀ (l : List ColPerm3) (g1 g2 : ColPerm3 → ℤ),
      (l.map (fun cp => g1 cp + g2 cp)).sum = (l.map g1).sum + (l.map g2).sum := by
    intro l g1 g2; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hadd, hadd,
    sum_allColPerms3_ind f (cpOf01 u1 u2) (cpOf01_mem u1 u2),
    sum_allColPerms3_ind f (cpOf1 u0 false) (cpOf1_mem u0 false),
    sum_allColPerms3_ind f (cpOf1 u0 true) (cpOf1_mem u0 true)]
  by_cases h : (bc && !Nat.beq u1.val u2.val) = true
  · simp only [h, ↓reduceIte]; ring
  · have hf : (bc && !Nat.beq u1.val u2.val) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]; ring

lemma floor_sum6_eq (coeff : Fin 3 → Fin 3 → ℤ) (u0 u1 u2 u3 u4 : Fin 3) (bc : Bool) :
    (allColPerms3.map (fun cp =>
      (coeff (cp.apply u3) (cp.apply u4) + coeff (cp.apply u4) (cp.apply u3)) *
      (25 * (if Nat.beq (cp.apply u0).val 0 then -1 else 1) *
        (if Nat.beq (cp.apply u1).val 0 && Nat.beq (cp.apply u2).val 1 && bc then 1 else 0) -
       (if Nat.beq (cp.apply u0).val 1 then 1 else 0)))).sum =
    floor_sum6 coeff u0 u1 u2 u3 u4 bc := by
  have h := floor_sum6_aux (fun cp => coeff (cp.apply u3) (cp.apply u4) + coeff (cp.apply u4) (cp.apply u3)) u0 u1 u2 bc
  dsimp only [floorCoeffLHS] at h
  rw [h]
  dsimp only [floor_sum6]
  simp only [forceF3_eq, int_add_eq, int_mul_eq, int_neg_eq]

private def sum_floor_fast (coeff : Fin 3 → Fin 3 → ℤ) (g : CG5) : ℤ :=
  reps60_de.foldr (fun vp acc =>
    Int.add (
      if edgeCG5 g vp.p3 vp.p4 then 0 else
      forceF3 (colCG5 g vp.p0) fun u0 => forceF3 (colCG5 g vp.p1) fun u1 =>
      forceF3 (colCG5 g vp.p2) fun u2 => forceF3 (colCG5 g vp.p3) fun u3 =>
      forceF3 (colCG5 g vp.p4) fun u4 =>
      forceB (edgeCG5 g vp.p1 vp.p2) fun bc =>
      floor_sum6 coeff u0 u1 u2 u3 u4 bc) acc) 0

lemma symEval720_floor_tree (coeff : Fin 3 → Fin 3 → ℤ) (g : CG5) :
    symEval720 (t_floor_tree coeff) g = sum_floor_fast coeff g := by
  rw [symEval720_eq_vp_outer, sum_allPerms5_coset reps60_de stab2_de _ coset_de_ok]
  dsimp only [sum_floor_fast]
  rw [foldr_add_eq_sum]
  refine congrArg List.sum (List.map_congr_left fun vp _ => ?_)
  have hcomp_id : vp.comp ⟨0, 1, 2, 3, 4⟩ = vp := by rcases vp with ⟨_,_,_,_,_⟩; rfl
  simp only [stab2_de, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcomp_id]
  have hswap : ∀ cp : ColPerm3, permCG5 cp (vp.comp ⟨0, 1, 2, 4, 3⟩) g = swap34CG5 (permCG5 cp vp g) :=
    fun cp => permCG5_comp_swap34 cp vp g
  simp_rw [hswap]
  cases hde : edgeCG5 g vp.p3 vp.p4
  · simp only [Bool.false_eq_true, ↓reduceIte, forceF3_eq, forceB_eq]
    have hcomb : ∀ (l : List ColPerm3) (f1 f2 : ColPerm3 → ℤ),
        (l.map f1).sum + (l.map f2).sum = (l.map (fun cp => f1 cp + f2 cp)).sum := by
      intro l f1 f2; induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
    rw [hcomb allColPerms3]
    have hpt : ∀ cp ∈ allColPerms3,
        t_floor_tree coeff (permCG5 cp vp g) + t_floor_tree coeff (swap34CG5 (permCG5 cp vp g)) =
        (coeff (cp.apply (colCG5 g vp.p3)) (cp.apply (colCG5 g vp.p4)) +
         coeff (cp.apply (colCG5 g vp.p4)) (cp.apply (colCG5 g vp.p3))) *
        (25 * (if Nat.beq (cp.apply (colCG5 g vp.p0)).val 0 then -1 else 1) *
          (if Nat.beq (cp.apply (colCG5 g vp.p1)).val 0 && Nat.beq (cp.apply (colCG5 g vp.p2)).val 1 && edgeCG5 g vp.p1 vp.p2 then 1 else 0) -
         (if Nat.beq (cp.apply (colCG5 g vp.p0)).val 1 then 1 else 0)) := fun cp _ => by
      dsimp only [t_floor_tree, swap34CG5, permCG5]
      rw [hde]; simp only [Bool.not_false, ↓reduceIte]; ring
    rw [List.map_congr_left hpt, floor_sum6_eq]
  · simp only [↓reduceIte]
    have hz1 : ∀ cp ∈ allColPerms3, t_floor_tree coeff (permCG5 cp vp g) = 0 := fun cp _ => by
      dsimp only [t_floor_tree, permCG5]; rw [hde]; rfl
    have hz2 : ∀ cp ∈ allColPerms3, t_floor_tree coeff (swap34CG5 (permCG5 cp vp g)) = 0 := fun cp _ => by
      dsimp only [t_floor_tree, swap34CG5, permCG5]; rw [hde]; rfl
    rw [List.map_congr_left hz1, List.map_congr_left hz2]; simp [allColPerms3]

lemma sum_t_floor_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hpair : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col v = i} : Set V).ncard) *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (coeff : Fin 3 → Fin 3 → ℤ) (hnn : ∀ r3 r4 : Fin 3, 0 ≤ coeff r3 r4) :
    0 ≤ ∑ v : Fin 5 → V, t_floor_tree coeff (maskCG5 H col v) := by
  have hpt : ∀ g : CG5, t_floor_tree coeff g =
      ∑ r3 : Fin 3, ∑ r4 : Fin 3, coeff r3 r4 * t_floor r3 r4 false g := by
    intro g
    dsimp only [t_floor_tree, t_floor]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, fin3_beq_eq_nat_beq]
    rcases g with ⟨c0, c1, c2, c3, c4, ab, ac, ad, ae, bc, bd, be, cd, ce, de⟩
    dsimp only
    fin_cases c3 <;> fin_cases c4 <;> cases de <;> simp
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun r3 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun r4 _ => ?_
  rw [← Finset.mul_sum]
  exact mul_nonneg (hnn r3 r4) (sum_t_floor_nonneg H col hcol hpair hα r3 r4 false)

private def t_q0_ab_tree (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if !g.ab && Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val then
    coeff g.c4 g.ae g.be * q0_kern (!g.ac && !g.bc) (!g.ad && !g.bd) g.cd
  else 0

private def t_q3a_ab_tree (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if !g.ab && Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val then
    coeff g.c4 g.ae g.be * q3a_kern (!g.ac && !g.bc) (!g.ad && !g.bd) g.cd
  else 0

private def t_q3a_a_tree (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val then
    coeff g.c2 g.ab g.ac g.bc * q3a_kern (!g.ad) (!g.ae) g.de
  else 0

private def t_q3b_a_tree (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val then
    coeff g.c2 g.ab g.ac g.bc * q3b_kern (!g.ad) (!g.ae) g.de
  else 0

private def t_b3_ts_tree (r1 r2 : Fin 3) (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (g : CG5) : ℤ :=
  if !g.ab && !g.ac && !g.bc && Nat.beq g.c0.val 0 && Nat.beq g.c1.val r1.val && Nat.beq g.c2.val r2.val then
    (if g.ad || g.bd || g.cd then -1 else 1) * coeff g.c4 g.ae g.be g.ce
  else 0

lemma sum_t_q0_ab_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → ℤ) (hnn : ∀ re rae rbe, 0 ≤ coeff re rae rbe) :
    0 ≤ ∑ v : Fin 5 → V, t_q0_ab_tree r1 coeff (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have hswap : (∑ c : V, ∑ d : V, ∑ e : V,
      t_q0_ab_tree r1 coeff ⟨col a, col b, col c, col d, col e,
        decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
        decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
        decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩) =
      ∑ e : V, ∑ c : V, ∑ d : V,
        t_q0_ab_tree r1 coeff ⟨col a, col b, col c, col d, col e,
          decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
          decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
          decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ := by
    calc _ = ∑ c : V, ∑ e : V, ∑ d : V, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_nonneg fun e _ => ?_
  simp only [t_q0_ab_tree]
  by_cases hcond : (!decide (H.Adj a b) && Nat.beq (col a).val 0 && Nat.beq (col b).val r1.val) = true
  · simp only [hcond, ↓reduceIte, ← Finset.mul_sum]
    have hna : ¬ H.Adj a b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      exact hcond.1.1
    let P : V → Prop := fun x => ¬ H.Adj a x ∧ ¬ H.Adj b x
    have hW_eq : {x : V | P x} = Set.univ \ (H.neighborSet a ∪ H.neighborSet b) := by
      ext x; simp [P, SimpleGraph.mem_neighborSet, not_or]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hCaseB a b hna; omega
    have hker := (sum_pair_q_kernels H P).1
    have hmatch : (∑ c : V, ∑ d : V, q0_kern (!decide (H.Adj a c) && !decide (H.Adj b c))
        (!decide (H.Adj a d) && !decide (H.Adj b d)) (decide (H.Adj c d))) =
        ∑ c : V, ∑ d : V, q0_kern (decide (P c)) (decide (P d)) (decide (H.Adj c d)) := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      have hc : (!decide (H.Adj a c) && !decide (H.Adj b c)) = decide (P c) := by
        by_cases h1 : H.Adj a c <;> by_cases h2 : H.Adj b c <;> simp [P, h1, h2]
      have hd : (!decide (H.Adj a d) && !decide (H.Adj b d)) = decide (P d) := by
        by_cases h1 : H.Adj a d <;> by_cases h2 : H.Adj b d <;> simp [P, h1, h2]
      rw [hc, hd]
    rw [hmatch, hker]
    exact mul_nonneg (hnn _ _ _) (by linarith [hQ0 {x : V | P x} hW_ge])
  · simp [hcond]

lemma sum_t_q3a_ab_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → ℤ) (hnn : ∀ re rae rbe, 0 ≤ coeff re rae rbe) :
    0 ≤ ∑ v : Fin 5 → V, t_q3a_ab_tree r1 coeff (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have hswap : (∑ c : V, ∑ d : V, ∑ e : V,
      t_q3a_ab_tree r1 coeff ⟨col a, col b, col c, col d, col e,
        decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
        decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
        decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩) =
      ∑ e : V, ∑ c : V, ∑ d : V,
        t_q3a_ab_tree r1 coeff ⟨col a, col b, col c, col d, col e,
          decide (H.Adj a b), decide (H.Adj a c), decide (H.Adj a d), decide (H.Adj a e),
          decide (H.Adj b c), decide (H.Adj b d), decide (H.Adj b e),
          decide (H.Adj c d), decide (H.Adj c e), decide (H.Adj d e)⟩ := by
    calc _ = ∑ c : V, ∑ e : V, ∑ d : V, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_nonneg fun e _ => ?_
  simp only [t_q3a_ab_tree]
  by_cases hcond : (!decide (H.Adj a b) && Nat.beq (col a).val 0 && Nat.beq (col b).val r1.val) = true
  · simp only [hcond, ↓reduceIte, ← Finset.mul_sum]
    have hna : ¬ H.Adj a b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      exact hcond.1.1
    let P : V → Prop := fun x => ¬ H.Adj a x ∧ ¬ H.Adj b x
    have hW_eq : {x : V | P x} = Set.univ \ (H.neighborSet a ∪ H.neighborSet b) := by
      ext x; simp [P, SimpleGraph.mem_neighborSet, not_or]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hCaseB a b hna; omega
    have hker := (sum_pair_q_kernels H P).2.1
    have hmatch : (∑ c : V, ∑ d : V, q3a_kern (!decide (H.Adj a c) && !decide (H.Adj b c))
        (!decide (H.Adj a d) && !decide (H.Adj b d)) (decide (H.Adj c d))) =
        ∑ c : V, ∑ d : V, q3a_kern (decide (P c)) (decide (P d)) (decide (H.Adj c d)) := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      have hc : (!decide (H.Adj a c) && !decide (H.Adj b c)) = decide (P c) := by
        by_cases h1 : H.Adj a c <;> by_cases h2 : H.Adj b c <;> simp [P, h1, h2]
      have hd : (!decide (H.Adj a d) && !decide (H.Adj b d)) = decide (P d) := by
        by_cases h1 : H.Adj a d <;> by_cases h2 : H.Adj b d <;> simp [P, h1, h2]
      rw [hc, hd]
    rw [hmatch, hker]
    exact mul_nonneg (hnn _ _ _) (by linarith [hQ3a {x : V | P x} hW_ge])
  · simp [hcond]

lemma sum_t_q3a_a_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (hnn : ∀ r2 rab rac rbc, 0 ≤ coeff r2 rab rac rbc) :
    0 ≤ ∑ v : Fin 5 → V, t_q3a_a_tree r1 coeff (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  simp only [t_q3a_a_tree]
  by_cases hcond : (Nat.beq (col a).val 0 && Nat.beq (col b).val r1.val) = true
  · simp only [hcond, ↓reduceIte, ← Finset.mul_sum]
    let P : V → Prop := fun x => ¬ H.Adj a x
    have hW_eq : {x : V | P x} = Set.univ \ H.neighborSet a := by ext x; simp [P, SimpleGraph.mem_neighborSet]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hdeg a; omega
    have hker := (sum_pair_q_kernels H P).2.1
    have hmatch : (∑ d : V, ∑ e : V, q3a_kern (!decide (H.Adj a d)) (!decide (H.Adj a e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V, q3a_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) := by
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      have hd : (!decide (H.Adj a d)) = decide (P d) := by by_cases h : H.Adj a d <;> simp [P, h]
      have he : (!decide (H.Adj a e)) = decide (P e) := by by_cases h : H.Adj a e <;> simp [P, h]
      rw [hd, he]
    rw [hmatch, hker]
    exact mul_nonneg (hnn _ _ _ _) (by linarith [hQ3a {x : V | P x} hW_ge])
  · simp [hcond]

lemma sum_t_q3b_a_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ))
    (r1 : Fin 3) (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (hnn : ∀ r2 rab rac rbc, 0 ≤ coeff r2 rab rac rbc) :
    0 ≤ ∑ v : Fin 5 → V, t_q3b_a_tree r1 coeff (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  simp only [t_q3b_a_tree]
  by_cases hcond : (Nat.beq (col a).val 0 && Nat.beq (col b).val r1.val) = true
  · simp only [hcond, ↓reduceIte, ← Finset.mul_sum]
    let P : V → Prop := fun x => ¬ H.Adj a x
    have hW_eq : {x : V | P x} = Set.univ \ H.neighborSet a := by ext x; simp [P, SimpleGraph.mem_neighborSet]
    have hW_ge : Fintype.card V ≤ 2 * ({x : V | P x}).ncard := by
      rw [hW_eq, ncard_compl_eq]; have := hdeg a; omega
    have hker := (sum_pair_q_kernels H P).2.2
    have hmatch : (∑ d : V, ∑ e : V, q3b_kern (!decide (H.Adj a d)) (!decide (H.Adj a e)) (decide (H.Adj d e))) =
        ∑ d : V, ∑ e : V, q3b_kern (decide (P d)) (decide (P e)) (decide (H.Adj d e)) := by
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      have hd : (!decide (H.Adj a d)) = decide (P d) := by by_cases h : H.Adj a d <;> simp [P, h]
      have he : (!decide (H.Adj a e)) = decide (P e) := by by_cases h : H.Adj a e <;> simp [P, h]
      rw [hd, he]
    rw [hmatch, hker]
    exact mul_nonneg (hnn _ _ _ _) (by linarith [hQ3b {x : V | P x} hW_ge])
  · simp [hcond]

lemma sum_t_b3_ts_tree_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (col : V → Fin 3) (r1 r2 : Fin 3)
    (hb3 : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col a = 0 → col b = r1 → col c = r2 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V)
    (coeff : Fin 3 → Bool → Bool → Bool → ℤ) (hnn : ∀ re rae rbe rce, 0 ≤ coeff re rae rbe rce) :
    0 ≤ ∑ v : Fin 5 → V, t_b3_ts_tree r1 r2 coeff (maskCG5 H col v) := by
  rw [sum_fin5_maskCG5]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun e _ => ?_
  simp only [t_b3_ts_tree]
  by_cases hcond : (!decide (H.Adj a b) && !decide (H.Adj a c) && !decide (H.Adj b c) &&
      Nat.beq (col a).val 0 && Nat.beq (col b).val r1.val && Nat.beq (col c).val r2.val) = true
  · simp only [hcond, ↓reduceIte, ← Finset.sum_mul]
    have hsum_d : (∑ d : V, if (decide (H.Adj a d) || decide (H.Adj b d) || decide (H.Adj c d)) = true then (-1 : ℤ) else 1) =
        (Fintype.card V : ℤ) - 2 * ((H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard : ℤ) := by
      rw [← sum_sub_union3 H a b c]
      refine Finset.sum_congr rfl fun d _ => ?_
      cases decide (H.Adj a d) <;> cases decide (H.Adj b d) <;> cases decide (H.Adj c d) <;> decide
    rw [hsum_d]
    rw [← fin3_beq_zero (col a), ← fin3_beq_eq_nat_beq (col b) r1, ← fin3_beq_eq_nat_beq (col c) r2] at hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, ha⟩, hb⟩, hc⟩
    have := hb3 a b c hab hac hbc ha hb hc
    exact mul_nonneg (by omega) (hnn _ _ _ _)
  · simp [hcond]

-- Kernel symmetry helpers for q0_kern, q3a_kern, q3b_kern, and Fin 71 chunk combiner:
lemma q0_kern_comm (b1 b2 e : Bool) : q0_kern b1 b2 e = q0_kern b2 b1 e := by
  cases b1 <;> cases b2 <;> cases e <;> rfl

lemma q3a_kern_comm (b1 b2 e : Bool) : q3a_kern b1 b2 e = q3a_kern b2 b1 e := by
  cases b1 <;> cases b2 <;> cases e <;> rfl

lemma q3b_kern_comm (b1 b2 e : Bool) : q3b_kern b1 b2 e = q3b_kern b2 b1 e := by
  cases b1 <;> cases b2 <;> cases e <;> rfl

lemma fin71_of_chunks (P : Nat → Prop)
    (h0 : ∀ i : Fin 10, P i.val) (h1 : ∀ i : Fin 10, P (10 + i.val))
    (h2 : ∀ i : Fin 10, P (20 + i.val)) (h3 : ∀ i : Fin 10, P (30 + i.val))
    (h4 : ∀ i : Fin 10, P (40 + i.val)) (h5 : ∀ i : Fin 10, P (50 + i.val))
    (h6 : ∀ i : Fin 11, P (60 + i.val)) :
    ∀ k : Fin 71, P k.val := by
  intro ⟨k, hk⟩
  by_cases c10 : k < 10
  · exact h0 ⟨k, c10⟩
  · by_cases c20 : k < 20
    · simpa [Nat.add_sub_cancel' (show 10 ≤ k by omega)] using h1 ⟨k - 10, by omega⟩
    · by_cases c30 : k < 30
      · simpa [Nat.add_sub_cancel' (show 20 ≤ k by omega)] using h2 ⟨k - 20, by omega⟩
      · by_cases c40 : k < 40
        · simpa [Nat.add_sub_cancel' (show 30 ≤ k by omega)] using h3 ⟨k - 30, by omega⟩
        · by_cases c50 : k < 50
          · simpa [Nat.add_sub_cancel' (show 40 ≤ k by omega)] using h4 ⟨k - 40, by omega⟩
          · by_cases c60 : k < 60
            · simpa [Nat.add_sub_cancel' (show 50 ≤ k by omega)] using h5 ⟨k - 50, by omega⟩
            · simpa [Nat.add_sub_cancel' (show 60 ≤ k by omega)] using h6 ⟨k - 60, by omega⟩



end FlagEngine

section CertsStage2
open FlagEngine

/- ### Certificate `b3_mr` (64 terms, max_val = -43092 < 0) -/
private def Q_b3_mr_cb_r2_00 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 1728 | 1 => -1584 | 2 => -288 | 3 => -288 | 5 => -1584 | 6 => -288 | 7 => -288 | _ => 0
  | 1 => match j with | 0 => -1584 | 1 => 5772 | 2 => -1176 | 3 => -1176 | 4 => 3240 | 5 => -2868 | 6 => 1704 | 7 => 1704 | 8 => -3240 | _ => 0
  | 2 => match j with | 0 => -288 | 1 => -1176 | 2 => 144529 | 3 => -143473 | 4 => -1080 | 5 => 1704 | 6 => -103785 | 7 => 102921 | 8 => 1080 | _ => 0
  | 3 => match j with | 0 => -288 | 1 => -1176 | 2 => -143473 | 3 => 144529 | 4 => -1080 | 5 => 1704 | 6 => 102921 | 7 => -103785 | 8 => 1080 | _ => 0
  | 4 => match j with | 1 => 3240 | 2 => -1080 | 3 => -1080 | 4 => 2430 | 5 => -3240 | 6 => 1080 | 7 => 1080 | 8 => -2430 | _ => 0
  | 5 => match j with | 0 => -1584 | 1 => -2868 | 2 => 1704 | 3 => 1704 | 4 => -3240 | 5 => 5772 | 6 => -1176 | 7 => -1176 | 8 => 3240 | _ => 0
  | 6 => match j with | 0 => -288 | 1 => 1704 | 2 => -103785 | 3 => 102921 | 4 => 1080 | 5 => -1176 | 6 => 144529 | 7 => -143473 | 8 => -1080 | _ => 0
  | 7 => match j with | 0 => -288 | 1 => 1704 | 2 => 102921 | 3 => -103785 | 4 => 1080 | 5 => -1176 | 6 => -143473 | 7 => 144529 | 8 => -1080 | _ => 0
  | 8 => match j with | 1 => -3240 | 2 => 1080 | 3 => 1080 | 4 => -2430 | 5 => 3240 | 6 => -1080 | 7 => -1080 | 8 => 2430 | _ => 0
  | _ => 0
private lemma hQeq_b3_mr_cb_r2_00 : ∀ i j : Fin 9, evalPairs [(20324, (fun i => match i with | 2 => 1 | 3 => -1 | 6 => 1 | 7 => -1 | _ => 0)), (30, (fun i => match i with | 1 => 12 | 2 => -4 | 3 => -4 | 4 => 9 | 5 => -12 | 6 => 4 | 7 => 4 | 8 => -9 | _ => 0)), (12, (fun i => match i with | 0 => 12 | 1 => -11 | 2 => -2 | 3 => -2 | 5 => -11 | 6 => -2 | 7 => -2 | _ => 0)), (123677, (fun i => match i with | 2 => 1 | 3 => -1 | 6 => -1 | 7 => 1 | _ => 0))] i.val j.val = Q_b3_mr_cb_r2_00 i.val j.val := by decide +kernel
private lemma hQsym_b3_mr_cb_r2_00 : ∀ i j : Fin 9, Q_b3_mr_cb_r2_00 i.val j.val = Q_b3_mr_cb_r2_00 j.val i.val := by decide +kernel
private def Q_b3_mr_cb_r2_01 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 424355 | 1 => -94993 | 2 => -423445 | 3 => 84983 | 4 => 5005 | 5 => 322733 | 6 => -316363 | 7 => -5460 | _ => 0
  | 1 => match j with | 0 => -94993 | 1 => 233712 | 2 => 84983 | 3 => 31298 | 4 => -225445 | 5 => 186688 | 6 => 115002 | 7 => -32880 | _ => 0
  | 2 => match j with | 0 => -423445 | 1 => 84983 | 2 => 424355 | 3 => -94993 | 4 => 5005 | 5 => -316363 | 6 => 322733 | 7 => -5460 | _ => 0
  | 3 => match j with | 0 => 84983 | 1 => 31298 | 2 => -94993 | 3 => 233712 | 4 => -225445 | 5 => 115002 | 6 => 186688 | 7 => -32880 | _ => 0
  | 4 => match j with | 0 => 5005 | 1 => -225445 | 2 => 5005 | 3 => -225445 | 4 => 429913 | 5 => -373901 | 6 => -373901 | 7 => 144408 | _ => 0
  | 5 => match j with | 0 => 322733 | 1 => 186688 | 2 => -316363 | 3 => 115002 | 4 => -373901 | 5 => 840214 | 6 => 96600 | 7 => -261276 | _ => 0
  | 6 => match j with | 0 => -316363 | 1 => 115002 | 2 => 322733 | 3 => 186688 | 4 => -373901 | 5 => 96600 | 6 => 840214 | 7 => -261276 | _ => 0
  | 7 => match j with | 0 => -5460 | 1 => -32880 | 2 => -5460 | 3 => -32880 | 4 => 144408 | 5 => -261276 | 6 => -261276 | 7 => 177048 | _ => 0
  | _ => 0
private lemma hQeq_b3_mr_cb_r2_01 : ∀ i j : Fin 8, evalPairs [(684, (fun i => match i with | 0 => 7 | 1 => -12 | 2 => -7 | 3 => 12 | 5 => -8 | 6 => 8 | _ => 0)), (455, (fun i => match i with | 0 => 1 | 1 => -11 | 2 => 1 | 3 => -11 | 4 => 11 | 5 => 7 | 6 => 7 | 7 => -12 | _ => 0)), (2711, (fun i => match i with | 0 => 12 | 1 => -1 | 2 => -12 | 3 => 1 | 5 => 11 | 6 => -11 | _ => 0)), (3098, (fun i => match i with | 1 => 5 | 3 => 5 | 4 => -11 | 5 => 12 | 6 => 12 | 7 => -6 | _ => 0))] i.val j.val = Q_b3_mr_cb_r2_01 i.val j.val := by decide +kernel
private lemma hQsym_b3_mr_cb_r2_01 : ∀ i j : Fin 8, Q_b3_mr_cb_r2_01 i.val j.val = Q_b3_mr_cb_r2_01 j.val i.val := by decide +kernel
private def Q_b3_mr_deg_r2_00_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => 0
  | 1 => match j with | 1 => 3024 | 2 => -252 | 3 => -1260 | 4 => 2772 | 5 => -3024 | 6 => 252 | 7 => 1260 | 8 => -2772 | _ => 0
  | 2 => match j with | 1 => -252 | 2 => 21 | 3 => 105 | 4 => -231 | 5 => 252 | 6 => -21 | 7 => -105 | 8 => 231 | _ => 0
  | 3 => match j with | 1 => -1260 | 2 => 105 | 3 => 525 | 4 => -1155 | 5 => 1260 | 6 => -105 | 7 => -525 | 8 => 1155 | _ => 0
  | 4 => match j with | 1 => 2772 | 2 => -231 | 3 => -1155 | 4 => 2541 | 5 => -2772 | 6 => 231 | 7 => 1155 | 8 => -2541 | _ => 0
  | 5 => match j with | 1 => -3024 | 2 => 252 | 3 => 1260 | 4 => -2772 | 5 => 3024 | 6 => -252 | 7 => -1260 | 8 => 2772 | _ => 0
  | 6 => match j with | 1 => 252 | 2 => -21 | 3 => -105 | 4 => 231 | 5 => -252 | 6 => 21 | 7 => 105 | 8 => -231 | _ => 0
  | 7 => match j with | 1 => 1260 | 2 => -105 | 3 => -525 | 4 => 1155 | 5 => -1260 | 6 => 105 | 7 => 525 | 8 => -1155 | _ => 0
  | 8 => match j with | 1 => -2772 | 2 => 231 | 3 => 1155 | 4 => -2541 | 5 => 2772 | 6 => -231 | 7 => -1155 | 8 => 2541 | _ => 0
  | _ => 0
private lemma hQeq_b3_mr_deg_r2_00_0 : ∀ i j : Fin 9, evalPairs [(21, (fun i => match i with | 1 => 12 | 2 => -1 | 3 => -5 | 4 => 11 | 5 => -12 | 6 => 1 | 7 => 5 | 8 => -11 | _ => 0))] i.val j.val = Q_b3_mr_deg_r2_00_0 i.val j.val := by decide +kernel
private lemma hQsym_b3_mr_deg_r2_00_0 : ∀ i j : Fin 9, Q_b3_mr_deg_r2_00_0 i.val j.val = Q_b3_mr_deg_r2_00_0 j.val i.val := by decide +kernel
private def Q_b3_mr_deg_r2_01_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 1863 | 1 => 414 | 2 => -1035 | 3 => -1242 | 4 => -414 | 5 => -2484 | 6 => -414 | 7 => 2484 | _ => 0
  | 1 => match j with | 0 => 414 | 1 => 273260 | 2 => -273398 | 3 => 113544 | 4 => 68200 | 5 => 113268 | 6 => 45436 | 7 => 552 | _ => 0
  | 2 => match j with | 0 => -1035 | 1 => -273398 | 2 => 273743 | 3 => -113130 | 4 => -68062 | 5 => -112440 | 6 => -45298 | 7 => -1380 | _ => 0
  | 3 => match j with | 0 => -1242 | 1 => 113544 | 2 => -113130 | 3 => 48253 | 4 => 28731 | 5 => 49081 | 6 => 19246 | 7 => -1656 | _ => 0
  | 4 => match j with | 0 => -414 | 1 => 68200 | 2 => -68062 | 3 => 28731 | 4 => 17165 | 5 => 29007 | 6 => 11474 | 7 => -552 | _ => 0
  | 5 => match j with | 0 => -2484 | 1 => 113268 | 2 => -112440 | 3 => 49081 | 4 => 29007 | 5 => 50737 | 6 => 19522 | 7 => -3312 | _ => 0
  | 6 => match j with | 0 => -414 | 1 => 45436 | 2 => -45298 | 3 => 19246 | 4 => 11474 | 5 => 19522 | 6 => 7680 | 7 => -552 | _ => 0
  | 7 => match j with | 0 => 2484 | 1 => 552 | 2 => -1380 | 3 => -1656 | 4 => -552 | 5 => -3312 | 6 => -552 | 7 => 3312 | _ => 0
  | _ => 0
private lemma hQeq_b3_mr_deg_r2_01_0 : ∀ i j : Fin 8, evalPairs [(23, (fun i => match i with | 0 => 9 | 1 => 2 | 2 => -5 | 3 => -6 | 4 => -2 | 5 => -12 | 6 => -2 | 7 => 12 | _ => 0)), (1897, (fun i => match i with | 1 => 12 | 2 => -12 | 3 => 5 | 4 => 3 | 5 => 5 | 6 => 2 | _ => 0))] i.val j.val = Q_b3_mr_deg_r2_01_0 i.val j.val := by decide +kernel
private lemma hQsym_b3_mr_deg_r2_01_0 : ∀ i j : Fin 8, Q_b3_mr_deg_r2_01_0 i.val j.val = Q_b3_mr_deg_r2_01_0 j.val i.val := by decide +kernel
private def Q_b3_mr_deg_r2_01_1 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 2744 | 1 => -1796 | 2 => -8956 | 3 => -1200 | 4 => 6612 | 5 => 4716 | 6 => 5564 | _ => 0
  | 1 => match j with | 0 => -1796 | 1 => 1216 | 2 => 5538 | 3 => -672 | 4 => -3518 | 5 => -2358 | 6 => -2994 | _ => 0
  | 2 => match j with | 0 => -8956 | 1 => 5538 | 2 => 31822 | 3 => 15576 | 4 => -28058 | 5 => -21222 | 6 => -23342 | _ => 0
  | 3 => match j with | 0 => -1200 | 1 => -672 | 2 => 15576 | 3 => 52992 | 4 => -32040 | 5 => -28296 | 6 => -25752 | _ => 0
  | 4 => match j with | 0 => 6612 | 1 => -3518 | 2 => -28058 | 3 => -32040 | 4 => 32126 | 5 => 25938 | 6 => 26362 | _ => 0
  | 5 => match j with | 0 => 4716 | 1 => -2358 | 2 => -21222 | 3 => -28296 | 4 => 25938 | 5 => 21222 | 6 => 21222 | _ => 0
  | 6 => match j with | 0 => 5564 | 1 => -2994 | 2 => -23342 | 3 => -25752 | 4 => 26362 | 5 => 21222 | 6 => 21646 | _ => 0
  | _ => 0
private lemma hQeq_b3_mr_deg_r2_01_1 : ∀ i j : Fin 7, evalPairs [(106, (fun i => match i with | 0 => 4 | 1 => -3 | 2 => -10 | 3 => 12 | 4 => 2 | 6 => 2 | _ => 0)), (262, (fun i => match i with | 0 => 2 | 1 => -1 | 2 => -9 | 3 => -12 | 4 => 11 | 5 => 9 | 6 => 9 | _ => 0))] i.val j.val = Q_b3_mr_deg_r2_01_1 i.val j.val := by decide +kernel
private lemma hQsym_b3_mr_deg_r2_01_1 : ∀ i j : Fin 7, Q_b3_mr_deg_r2_01_1 i.val j.val = Q_b3_mr_deg_r2_01_1 j.val i.val := by decide +kernel
private def Q_b3_mr_r1_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 618060 | 1 => -101746 | 2 => -198700 | 3 => -204955 | 4 => -105452 | 5 => -101746 | 6 => -198700 | 7 => -204955 | 8 => -105452 | 9 => -5874 | 10 => -47687 | 11 => -3874 | 12 => 43022 | 13 => -57852 | 14 => 2085 | 15 => 53519 | 16 => 2085 | 17 => 53519 | 18 => 47058 | 19 => -5874 | 20 => -47687 | 21 => -3874 | _ => 0
  | 1 => match j with | 0 => -101746 | 1 => 42242 | 2 => 16648 | 3 => 34637 | 4 => 16978 | 5 => 958 | 6 => 48856 | 7 => 31557 | 8 => 26950 | 9 => -9526 | 10 => 8201 | 11 => 25516 | 12 => 1694 | 13 => 3326 | 14 => -3867 | 15 => -9819 | 16 => -5363 | 17 => -25979 | 18 => 3810 | 19 => -12662 | 20 => 6181 | 21 => -10204 | _ => 0
  | 2 => match j with | 0 => -198700 | 1 => 16648 | 2 => 109292 | 3 => 58948 | 4 => 37944 | 5 => 48856 | 6 => 56028 | 7 => 62692 | 8 => 20744 | 9 => -10116 | 10 => 42464 | 11 => -8840 | 12 => -34644 | 13 => 7704 | 14 => 16144 | 15 => -11664 | 16 => 4416 | 17 => -432 | 18 => -38296 | 19 => 5052 | 20 => 2384 | 21 => -13224 | _ => 0
  | 3 => match j with | 0 => -204955 | 1 => 34637 | 2 => 58948 | 3 => 83911 | 4 => 34260 | 5 => 31557 | 6 => 62692 | 7 => 72199 | 8 => 26948 | 9 => 9478 | 10 => 20686 | 11 => 6417 | 12 => -16914 | 13 => 21549 | 14 => -4567 | 15 => -12320 | 16 => -7423 | 17 => -26776 | 18 => -6556 | 19 => -5722 | 20 => 13902 | 21 => -3911 | _ => 0
  | 4 => match j with | 0 => -105452 | 1 => 16978 | 2 => 37944 | 3 => 34260 | 4 => 32360 | 5 => 26950 | 6 => 20744 | 7 => 26948 | 8 => 20392 | 9 => -4896 | 10 => 13732 | 11 => 16562 | 12 => 10220 | 13 => 7440 | 14 => -1946 | 15 => -17226 | 16 => -8894 | 17 => -23822 | 18 => 6148 | 19 => -10608 | 20 => -6012 | 21 => 6934 | _ => 0
  | 5 => match j with | 0 => -101746 | 1 => 958 | 2 => 48856 | 3 => 31557 | 4 => 26950 | 5 => 42242 | 6 => 16648 | 7 => 34637 | 8 => 16978 | 9 => -12662 | 10 => 6181 | 11 => -10204 | 12 => 1694 | 13 => 3326 | 14 => -5363 | 15 => -25979 | 16 => -3867 | 17 => -9819 | 18 => 3810 | 19 => -9526 | 20 => 8201 | 21 => 25516 | _ => 0
  | 6 => match j with | 0 => -198700 | 1 => 48856 | 2 => 56028 | 3 => 62692 | 4 => 20744 | 5 => 16648 | 6 => 109292 | 7 => 58948 | 8 => 37944 | 9 => 5052 | 10 => 2384 | 11 => -13224 | 12 => -34644 | 13 => 7704 | 14 => 4416 | 15 => -432 | 16 => 16144 | 17 => -11664 | 18 => -38296 | 19 => -10116 | 20 => 42464 | 21 => -8840 | _ => 0
  | 7 => match j with | 0 => -204955 | 1 => 31557 | 2 => 62692 | 3 => 72199 | 4 => 26948 | 5 => 34637 | 6 => 58948 | 7 => 83911 | 8 => 34260 | 9 => -5722 | 10 => 13902 | 11 => -3911 | 12 => -16914 | 13 => 21549 | 14 => -7423 | 15 => -26776 | 16 => -4567 | 17 => -12320 | 18 => -6556 | 19 => 9478 | 20 => 20686 | 21 => 6417 | _ => 0
  | 8 => match j with | 0 => -105452 | 1 => 26950 | 2 => 20744 | 3 => 26948 | 4 => 20392 | 5 => 16978 | 6 => 37944 | 7 => 34260 | 8 => 32360 | 9 => -10608 | 10 => -6012 | 11 => 6934 | 12 => 10220 | 13 => 7440 | 14 => -8894 | 15 => -23822 | 16 => -1946 | 17 => -17226 | 18 => 6148 | 19 => -4896 | 20 => 13732 | 21 => 16562 | _ => 0
  | 9 => match j with | 0 => -5874 | 1 => -9526 | 2 => -10116 | 3 => 9478 | 4 => -4896 | 5 => -12662 | 6 => 5052 | 7 => -5722 | 8 => -10608 | 9 => 44000 | 10 => -4576 | 11 => -13790 | 12 => -15096 | 13 => 18906 | 14 => 8398 | 15 => 28204 | 16 => 9662 | 17 => 10796 | 18 => -25248 | 19 => 19936 | 20 => 3328 | 21 => -13774 | _ => 0
  | 10 => match j with | 0 => -47687 | 1 => 8201 | 2 => 42464 | 3 => 20686 | 4 => 13732 | 5 => 6181 | 6 => 2384 | 7 => 13902 | 8 => -6012 | 9 => -4576 | 10 => 41985 | 11 => 21393 | 12 => -15134 | 13 => 679 | 14 => 13842 | 15 => 7687 | 16 => -6922 | 17 => -4961 | 18 => -12348 | 19 => 3328 | 20 => -26547 | 21 => -33891 | _ => 0
  | 11 => match j with | 0 => -3874 | 1 => 25516 | 2 => -8840 | 3 => 6417 | 4 => 16562 | 5 => -10204 | 6 => -13224 | 7 => -3911 | 8 => 6934 | 9 => -13790 | 10 => 21393 | 11 => 59214 | 12 => 28154 | 13 => -1094 | 14 => -1097 | 15 => -7213 | 16 => -24093 | 17 => -34537 | 18 => 30502 | 19 => -13774 | 20 => -33891 | 21 => -21278 | _ => 0
  | 12 => match j with | 0 => 43022 | 1 => 1694 | 2 => -34644 | 3 => -16914 | 4 => 10220 | 5 => 1694 | 6 => -34644 | 7 => -16914 | 8 => 10220 | 9 => -15096 | 10 => -15134 | 11 => 28154 | 12 => 47974 | 13 => -2044 | 14 => -17410 | 15 => -25238 | 16 => -17410 | 17 => -25238 | 18 => 46518 | 19 => -15096 | 20 => -15134 | 21 => 28154 | _ => 0
  | 13 => match j with | 0 => -57852 | 1 => 3326 | 2 => 7704 | 3 => 21549 | 4 => 7440 | 5 => 3326 | 6 => 7704 | 7 => 21549 | 8 => 7440 | 9 => 18906 | 10 => 679 | 11 => -1094 | 12 => -2044 | 13 => 19814 | 14 => -615 | 15 => 113 | 16 => -615 | 17 => 113 | 18 => -6428 | 19 => 18906 | 20 => 679 | 21 => -1094 | _ => 0
  | 14 => match j with | 0 => 2085 | 1 => -3867 | 2 => 16144 | 3 => -4567 | 4 => -1946 | 5 => -5363 | 6 => 4416 | 7 => -7423 | 8 => -8894 | 9 => 8398 | 10 => 13842 | 11 => -1097 | 12 => -17410 | 13 => -615 | 14 => 16357 | 15 => 17736 | 16 => 5993 | 17 => 11764 | 18 => -25080 | 19 => 9662 | 20 => -6922 | 21 => -24093 | _ => 0
  | 15 => match j with | 0 => 53519 | 1 => -9819 | 2 => -11664 | 3 => -12320 | 4 => -17226 | 5 => -25979 | 6 => -432 | 7 => -26776 | 8 => -23822 | 9 => 28204 | 10 => 7687 | 11 => -7213 | 12 => -25238 | 13 => 113 | 14 => 17736 | 15 => 39451 | 16 => 11764 | 17 => 17323 | 18 => -31488 | 19 => 10796 | 20 => -4961 | 21 => -34537 | _ => 0
  | 16 => match j with | 0 => 2085 | 1 => -5363 | 2 => 4416 | 3 => -7423 | 4 => -8894 | 5 => -3867 | 6 => 16144 | 7 => -4567 | 8 => -1946 | 9 => 9662 | 10 => -6922 | 11 => -24093 | 12 => -17410 | 13 => -615 | 14 => 5993 | 15 => 11764 | 16 => 16357 | 17 => 17736 | 18 => -25080 | 19 => 8398 | 20 => 13842 | 21 => -1097 | _ => 0
  | 17 => match j with | 0 => 53519 | 1 => -25979 | 2 => -432 | 3 => -26776 | 4 => -23822 | 5 => -9819 | 6 => -11664 | 7 => -12320 | 8 => -17226 | 9 => 10796 | 10 => -4961 | 11 => -34537 | 12 => -25238 | 13 => 113 | 14 => 11764 | 15 => 17323 | 16 => 17736 | 17 => 39451 | 18 => -31488 | 19 => 28204 | 20 => 7687 | 21 => -7213 | _ => 0
  | 18 => match j with | 0 => 47058 | 1 => 3810 | 2 => -38296 | 3 => -6556 | 4 => 6148 | 5 => 3810 | 6 => -38296 | 7 => -6556 | 8 => 6148 | 9 => -25248 | 10 => -12348 | 11 => 30502 | 12 => 46518 | 13 => -6428 | 14 => -25080 | 15 => -31488 | 16 => -25080 | 17 => -31488 | 18 => 62090 | 19 => -25248 | 20 => -12348 | 21 => 30502 | _ => 0
  | 19 => match j with | 0 => -5874 | 1 => -12662 | 2 => 5052 | 3 => -5722 | 4 => -10608 | 5 => -9526 | 6 => -10116 | 7 => 9478 | 8 => -4896 | 9 => 19936 | 10 => 3328 | 11 => -13774 | 12 => -15096 | 13 => 18906 | 14 => 9662 | 15 => 10796 | 16 => 8398 | 17 => 28204 | 18 => -25248 | 19 => 44000 | 20 => -4576 | 21 => -13790 | _ => 0
  | 20 => match j with | 0 => -47687 | 1 => 6181 | 2 => 2384 | 3 => 13902 | 4 => -6012 | 5 => 8201 | 6 => 42464 | 7 => 20686 | 8 => 13732 | 9 => 3328 | 10 => -26547 | 11 => -33891 | 12 => -15134 | 13 => 679 | 14 => -6922 | 15 => -4961 | 16 => 13842 | 17 => 7687 | 18 => -12348 | 19 => -4576 | 20 => 41985 | 21 => 21393 | _ => 0
  | 21 => match j with | 0 => -3874 | 1 => -10204 | 2 => -13224 | 3 => -3911 | 4 => 6934 | 5 => 25516 | 6 => -8840 | 7 => 6417 | 8 => 16562 | 9 => -13774 | 10 => -33891 | 11 => -21278 | 12 => 28154 | 13 => -1094 | 14 => -24093 | 15 => -34537 | 16 => -1097 | 17 => -7213 | 18 => 30502 | 19 => -13790 | 20 => 21393 | 21 => 59214 | _ => 0
  | _ => 0
private lemma hQeq_b3_mr_r1_0 : ∀ i j : Fin 22, evalPairs [(52, (fun i => match i with | 0 => 4 | 1 => -1 | 2 => -3 | 3 => 12 | 4 => -8 | 5 => -1 | 6 => -3 | 7 => 12 | 8 => -8 | 9 => -3 | 10 => 4 | 11 => -3 | 12 => -9 | 13 => -1 | 14 => -5 | 16 => -5 | 18 => 8 | 19 => -3 | 20 => 4 | 21 => -3 | _ => 0)), (8, (fun i => match i with | 1 => 6 | 2 => -1 | 3 => 2 | 4 => -1 | 5 => -6 | 6 => 1 | 7 => -2 | 8 => 1 | 10 => 11 | 11 => -7 | 14 => -12 | 15 => 1 | 16 => 12 | 17 => -1 | 20 => -11 | 21 => 7 | _ => 0)), (242, (fun i => match i with | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 3 | 5 => -3 | 6 => -4 | 7 => -2 | 8 => -3 | 10 => 11 | 11 => 12 | 14 => 4 | 15 => 4 | 16 => -4 | 17 => -4 | 20 => -11 | 21 => -12 | _ => 0)), (66, (fun i => match i with | 1 => 6 | 3 => -8 | 4 => -6 | 5 => -6 | 7 => 8 | 8 => 6 | 9 => -12 | 10 => 1 | 11 => 4 | 15 => -7 | 17 => 7 | 19 => 12 | 20 => -1 | 21 => -4 | _ => 0)), (125, (fun i => match i with | 0 => 5 | 1 => 3 | 2 => 8 | 3 => -4 | 5 => 3 | 6 => 8 | 7 => -4 | 9 => -12 | 10 => 3 | 11 => -1 | 12 => -4 | 13 => -11 | 14 => 2 | 15 => -1 | 16 => 2 | 17 => -1 | 18 => -2 | 19 => -12 | 20 => 3 | 21 => -1 | _ => 0)), (158, (fun i => match i with | 1 => 10 | 2 => -12 | 3 => 2 | 4 => -3 | 5 => -10 | 6 => 12 | 7 => -2 | 8 => 3 | 9 => 4 | 10 => -5 | 11 => 5 | 14 => -1 | 15 => 5 | 16 => 1 | 17 => -5 | 19 => -4 | 20 => 5 | 21 => -5 | _ => 0)), (375, (fun i => match i with | 0 => 1 | 1 => -3 | 2 => 4 | 3 => -1 | 4 => -4 | 5 => -3 | 6 => 4 | 7 => -1 | 8 => -4 | 9 => 6 | 10 => 2 | 11 => -7 | 12 => -10 | 13 => 1 | 14 => 5 | 15 => 8 | 16 => 5 | 17 => 8 | 18 => -12 | 19 => 6 | 20 => 2 | 21 => -7 | _ => 0)), (4262, (fun i => match i with | 0 => 12 | 1 => -2 | 2 => -4 | 3 => -4 | 4 => -2 | 5 => -2 | 6 => -4 | 7 => -4 | 8 => -2 | 10 => -1 | 12 => 1 | 13 => -1 | 15 => 1 | 17 => 1 | 18 => 1 | 20 => -1 | _ => 0))] i.val j.val = Q_b3_mr_r1_0 i.val j.val := by decide +kernel
private lemma hQsym_b3_mr_r1_0 : ∀ i j : Fin 22, Q_b3_mr_r1_0 i.val j.val = Q_b3_mr_r1_0 j.val i.val := by decide +kernel
private def Q_b3_mr_r3_000_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 24435 | 1 => -17145 | 2 => -16848 | 3 => -16848 | 4 => 657 | 5 => -16848 | 6 => 657 | 7 => 657 | 8 => -5220 | 9 => -17145 | 10 => -16848 | 11 => -16848 | 12 => 657 | 13 => -16848 | 14 => 657 | 15 => 657 | 16 => -5220 | _ => 0
  | 1 => match j with | 0 => -17145 | 1 => 23355 | 2 => 8424 | 3 => 8424 | 4 => -1971 | 5 => 8424 | 6 => -1971 | 7 => -1971 | 8 => -17100 | 9 => 23355 | 10 => 8424 | 11 => 8424 | 12 => -1971 | 13 => 8424 | 14 => -1971 | 15 => -1971 | 16 => -17100 | _ => 0
  | 2 => match j with | 0 => -16848 | 1 => 8424 | 2 => 12636 | 3 => 12636 | 5 => 12636 | 8 => 9828 | 9 => 8424 | 10 => 12636 | 11 => 12636 | 13 => 12636 | 16 => 9828 | _ => 0
  | 3 => match j with | 0 => -16848 | 1 => 8424 | 2 => 12636 | 3 => 12636 | 5 => 12636 | 8 => 9828 | 9 => 8424 | 10 => 12636 | 11 => 12636 | 13 => 12636 | 16 => 9828 | _ => 0
  | 4 => match j with | 0 => 657 | 1 => -1971 | 4 => 219 | 6 => 219 | 7 => 219 | 8 => 2628 | 9 => -1971 | 12 => 219 | 14 => 219 | 15 => 219 | 16 => 2628 | _ => 0
  | 5 => match j with | 0 => -16848 | 1 => 8424 | 2 => 12636 | 3 => 12636 | 5 => 12636 | 8 => 9828 | 9 => 8424 | 10 => 12636 | 11 => 12636 | 13 => 12636 | 16 => 9828 | _ => 0
  | 6 => match j with | 0 => 657 | 1 => -1971 | 4 => 219 | 6 => 219 | 7 => 219 | 8 => 2628 | 9 => -1971 | 12 => 219 | 14 => 219 | 15 => 219 | 16 => 2628 | _ => 0
  | 7 => match j with | 0 => 657 | 1 => -1971 | 4 => 219 | 6 => 219 | 7 => 219 | 8 => 2628 | 9 => -1971 | 12 => 219 | 14 => 219 | 15 => 219 | 16 => 2628 | _ => 0
  | 8 => match j with | 0 => -5220 | 1 => -17100 | 2 => 9828 | 3 => 9828 | 4 => 2628 | 5 => 9828 | 6 => 2628 | 7 => 2628 | 8 => 39180 | 9 => -17100 | 10 => 9828 | 11 => 9828 | 12 => 2628 | 13 => 9828 | 14 => 2628 | 15 => 2628 | 16 => 39180 | _ => 0
  | 9 => match j with | 0 => -17145 | 1 => 23355 | 2 => 8424 | 3 => 8424 | 4 => -1971 | 5 => 8424 | 6 => -1971 | 7 => -1971 | 8 => -17100 | 9 => 23355 | 10 => 8424 | 11 => 8424 | 12 => -1971 | 13 => 8424 | 14 => -1971 | 15 => -1971 | 16 => -17100 | _ => 0
  | 10 => match j with | 0 => -16848 | 1 => 8424 | 2 => 12636 | 3 => 12636 | 5 => 12636 | 8 => 9828 | 9 => 8424 | 10 => 12636 | 11 => 12636 | 13 => 12636 | 16 => 9828 | _ => 0
  | 11 => match j with | 0 => -16848 | 1 => 8424 | 2 => 12636 | 3 => 12636 | 5 => 12636 | 8 => 9828 | 9 => 8424 | 10 => 12636 | 11 => 12636 | 13 => 12636 | 16 => 9828 | _ => 0
  | 12 => match j with | 0 => 657 | 1 => -1971 | 4 => 219 | 6 => 219 | 7 => 219 | 8 => 2628 | 9 => -1971 | 12 => 219 | 14 => 219 | 15 => 219 | 16 => 2628 | _ => 0
  | 13 => match j with | 0 => -16848 | 1 => 8424 | 2 => 12636 | 3 => 12636 | 5 => 12636 | 8 => 9828 | 9 => 8424 | 10 => 12636 | 11 => 12636 | 13 => 12636 | 16 => 9828 | _ => 0
  | 14 => match j with | 0 => 657 | 1 => -1971 | 4 => 219 | 6 => 219 | 7 => 219 | 8 => 2628 | 9 => -1971 | 12 => 219 | 14 => 219 | 15 => 219 | 16 => 2628 | _ => 0
  | 15 => match j with | 0 => 657 | 1 => -1971 | 4 => 219 | 6 => 219 | 7 => 219 | 8 => 2628 | 9 => -1971 | 12 => 219 | 14 => 219 | 15 => 219 | 16 => 2628 | _ => 0
  | 16 => match j with | 0 => -5220 | 1 => -17100 | 2 => 9828 | 3 => 9828 | 4 => 2628 | 5 => 9828 | 6 => 2628 | 7 => 2628 | 8 => 39180 | 9 => -17100 | 10 => 9828 | 11 => 9828 | 12 => 2628 | 13 => 9828 | 14 => 2628 | 15 => 2628 | 16 => 39180 | _ => 0
  | _ => 0
private lemma hQeq_b3_mr_r3_000_000 : ∀ i j : Fin 17, evalPairs [(219, (fun i => match i with | 0 => 3 | 1 => -9 | 4 => 1 | 6 => 1 | 7 => 1 | 8 => 12 | 9 => -9 | 12 => 1 | 14 => 1 | 15 => 1 | 16 => 12 | _ => 0)), (156, (fun i => match i with | 0 => 12 | 1 => -6 | 2 => -9 | 3 => -9 | 5 => -9 | 8 => -7 | 9 => -6 | 10 => -9 | 11 => -9 | 13 => -9 | 16 => -7 | _ => 0))] i.val j.val = Q_b3_mr_r3_000_000 i.val j.val := by decide +kernel
private lemma hQsym_b3_mr_r3_000_000 : ∀ i j : Fin 17, Q_b3_mr_r3_000_000 i.val j.val = Q_b3_mr_r3_000_000 j.val i.val := by decide +kernel
private def Q_b3_mr_r3_001_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 2100501 | 1 => -1659501 | 2 => 545446 | 3 => -1031431 | 4 => -1031431 | 5 => -1146582 | 6 => -305780 | 7 => -1795995 | 8 => -678432 | 9 => -50892 | 10 => -678432 | 11 => -50892 | 12 => -312596 | 13 => -1001617 | _ => 0
  | 1 => match j with | 0 => -1659501 | 1 => 1448638 | 2 => -487204 | 3 => 773292 | 4 => 773292 | 5 => 969420 | 6 => 73988 | 7 => 1526039 | 8 => 766702 | 9 => -86244 | 10 => 766702 | 11 => -86244 | 12 => 213896 | 13 => 829609 | _ => 0
  | 2 => match j with | 0 => 545446 | 1 => -487204 | 2 => 506808 | 3 => -385640 | 4 => -385640 | 5 => 79016 | 6 => -462312 | 7 => -680986 | 8 => 110108 | 9 => -56648 | 10 => 110108 | 11 => -56648 | 12 => -240416 | 13 => -853270 | _ => 0
  | 3 => match j with | 0 => -1031431 | 1 => 773292 | 2 => -385640 | 3 => 572174 | 4 => 572174 | 5 => 385096 | 6 => 378724 | 7 => 916817 | 8 => 113382 | 9 => 100724 | 10 => 113382 | 11 => 100724 | 12 => 231576 | 13 => 707823 | _ => 0
  | 4 => match j with | 0 => -1031431 | 1 => 773292 | 2 => -385640 | 3 => 572174 | 4 => 572174 | 5 => 385096 | 6 => 378724 | 7 => 916817 | 8 => 113382 | 9 => 100724 | 10 => 113382 | 11 => 100724 | 12 => 231576 | 13 => 707823 | _ => 0
  | 5 => match j with | 0 => -1146582 | 1 => 969420 | 2 => 79016 | 3 => 385096 | 4 => 385096 | 5 => 1129356 | 6 => -441988 | 7 => 828816 | 8 => 925044 | 9 => -142680 | 10 => 925044 | 11 => -142680 | 12 => -48028 | 13 => -115388 | _ => 0
  | 6 => match j with | 0 => -305780 | 1 => 73988 | 2 => -462312 | 3 => 378724 | 4 => 378724 | 5 => -441988 | 6 => 844452 | 7 => 356306 | 8 => -684640 | 9 => 287056 | 10 => -684640 | 11 => 287056 | 12 => 313780 | 13 => 861218 | _ => 0
  | 7 => match j with | 0 => -1795995 | 1 => 1526039 | 2 => -680986 | 3 => 916817 | 4 => 916817 | 5 => 828816 | 6 => 356306 | 7 => 1704298 | 8 => 569720 | 9 => -7452 | 10 => 569720 | 11 => -7452 | 12 => 327770 | 13 => 1174504 | _ => 0
  | 8 => match j with | 0 => -678432 | 1 => 766702 | 2 => 110108 | 3 => 113382 | 4 => 113382 | 5 => 925044 | 6 => -684640 | 7 => 569720 | 8 => 1029604 | 9 => -301536 | 10 => 1029604 | 11 => -301536 | 12 => -146728 | 13 => -254816 | _ => 0
  | 9 => match j with | 0 => -50892 | 1 => -86244 | 2 => -56648 | 3 => 100724 | 4 => 100724 | 5 => -142680 | 6 => 287056 | 7 => -7452 | 8 => -301536 | 9 => 143952 | 10 => -301536 | 11 => 143952 | 12 => 86032 | 13 => 149708 | _ => 0
  | 10 => match j with | 0 => -678432 | 1 => 766702 | 2 => 110108 | 3 => 113382 | 4 => 113382 | 5 => 925044 | 6 => -684640 | 7 => 569720 | 8 => 1029604 | 9 => -301536 | 10 => 1029604 | 11 => -301536 | 12 => -146728 | 13 => -254816 | _ => 0
  | 11 => match j with | 0 => -50892 | 1 => -86244 | 2 => -56648 | 3 => 100724 | 4 => 100724 | 5 => -142680 | 6 => 287056 | 7 => -7452 | 8 => -301536 | 9 => 143952 | 10 => -301536 | 11 => 143952 | 12 => 86032 | 13 => 149708 | _ => 0
  | 12 => match j with | 0 => -312596 | 1 => 213896 | 2 => -240416 | 3 => 231576 | 4 => 231576 | 5 => -48028 | 6 => 313780 | 7 => 327770 | 8 => -146728 | 9 => 86032 | 10 => -146728 | 11 => 86032 | 12 => 141716 | 13 => 431482 | _ => 0
  | 13 => match j with | 0 => -1001617 | 1 => 829609 | 2 => -853270 | 3 => 707823 | 4 => 707823 | 5 => -115388 | 6 => 861218 | 7 => 1174504 | 8 => -254816 | 9 => 149708 | 10 => -254816 | 11 => 149708 | 12 => 431482 | 13 => 1463066 | _ => 0
  | _ => 0
private lemma hQeq_b3_mr_r3_001_000 : ∀ i j : Fin 14, evalPairs [(905, (fun i => match i with | 0 => 10 | 1 => 3 | 2 => -10 | 3 => -5 | 4 => -5 | 5 => -10 | 6 => -4 | 7 => 4 | 8 => 6 | 9 => -8 | 10 => 6 | 11 => -8 | 13 => 12 | _ => 0)), (5377, (fun i => match i with | 0 => 1 | 1 => -3 | 2 => -6 | 3 => 3 | 4 => 3 | 5 => -10 | 6 => 12 | 7 => 1 | 8 => -12 | 9 => 4 | 10 => -12 | 11 => 4 | 12 => 4 | 13 => 11 | _ => 0)), (13921, (fun i => match i with | 0 => 12 | 1 => -10 | 2 => 4 | 3 => -6 | 4 => -6 | 5 => -6 | 6 => -2 | 7 => -11 | 8 => -4 | 10 => -4 | 12 => -2 | 13 => -7 | _ => 0))] i.val j.val = Q_b3_mr_r3_001_000 i.val j.val := by decide +kernel
private lemma hQsym_b3_mr_r3_001_000 : ∀ i j : Fin 14, Q_b3_mr_r3_001_000 i.val j.val = Q_b3_mr_r3_001_000 j.val i.val := by decide +kernel
private def Q_b3_mr_r3_001_001 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 78010 | 1 => 68518 | 2 => 258924 | 3 => 330866 | 4 => -77229 | 5 => -78843 | 6 => -251196 | 7 => -192049 | 8 => -220996 | 9 => -321125 | 10 => -305181 | 11 => -215426 | _ => 0
  | 1 => match j with | 0 => 68518 | 1 => 1973128 | 2 => -1278756 | 3 => -1158040 | 4 => 750798 | 5 => 831690 | 6 => 26562 | 7 => 129236 | 8 => -326836 | 9 => 400732 | 10 => -1010166 | 11 => 116200 | _ => 0
  | 2 => match j with | 0 => 258924 | 1 => -1278756 | 2 => 4606302 | 3 => 3917580 | 4 => -2483976 | 5 => -1141770 | 6 => -3182604 | 7 => -1282092 | 8 => -1088718 | 9 => -2538144 | 10 => -1654818 | 11 => -2918400 | _ => 0
  | 3 => match j with | 0 => 330866 | 1 => -1158040 | 2 => 3917580 | 3 => 3884533 | 4 => -1843446 | 5 => -1284909 | 6 => -2674044 | 7 => -1356545 | 8 => -1301480 | 9 => -2882401 | 10 => -1637250 | 11 => -2327338 | _ => 0
  | 4 => match j with | 0 => -77229 | 1 => 750798 | 2 => -2483976 | 3 => -1843446 | 4 => 1476240 | 5 => 490998 | 6 => 1681455 | 7 => 547341 | 8 => 364524 | 9 => 992649 | 10 => 692004 | 11 => 1609506 | _ => 0
  | 5 => match j with | 0 => -78843 | 1 => 831690 | 2 => -1141770 | 3 => -1284909 | 4 => 490998 | 5 => 601527 | 6 => 519027 | 7 => 387960 | 8 => 281490 | 9 => 923688 | 10 => 96360 | 11 => 434904 | _ => 0
  | 6 => match j with | 0 => -251196 | 1 => 26562 | 2 => -3182604 | 3 => -2674044 | 4 => 1681455 | 5 => 519027 | 6 => 2653170 | 7 => 1003419 | 8 => 1086516 | 9 => 1921311 | 10 => 1921551 | 11 => 2380854 | _ => 0
  | 7 => match j with | 0 => -192049 | 1 => 129236 | 2 => -1282092 | 3 => -1356545 | 4 => 547341 | 5 => 387960 | 6 => 1003419 | 7 => 592837 | 8 => 624388 | 9 => 1112069 | 10 => 849033 | 11 => 874730 | _ => 0
  | 8 => match j with | 0 => -220996 | 1 => -326836 | 2 => -1088718 | 3 => -1301480 | 4 => 364524 | 5 => 281490 | 6 => 1086516 | 7 => 624388 | 8 => 811822 | 9 => 1255016 | 10 => 1194342 | 11 => 881360 | _ => 0
  | 9 => match j with | 0 => -321125 | 1 => 400732 | 2 => -2538144 | 3 => -2882401 | 4 => 992649 | 5 => 923688 | 6 => 1921311 | 7 => 1112069 | 8 => 1255016 | 9 => 2444605 | 10 => 1578081 | 11 => 1568506 | _ => 0
  | 10 => match j with | 0 => -305181 | 1 => -1010166 | 2 => -1654818 | 3 => -1637250 | 4 => 692004 | 5 => 96360 | 6 => 1921551 | 7 => 849033 | 8 => 1194342 | 9 => 1578081 | 10 => 2104902 | 11 => 1626930 | _ => 0
  | 11 => match j with | 0 => -215426 | 1 => 116200 | 2 => -2918400 | 3 => -2327338 | 4 => 1609506 | 5 => 434904 | 6 => 2380854 | 7 => 874730 | 8 => 881360 | 9 => 1568506 | 10 => 1626930 | 11 => 2186548 | _ => 0
  | _ => 0
private lemma hQeq_b3_mr_r3_001_001 : ∀ i j : Fin 12, evalPairs [(330, (fun i => match i with | 0 => 8 | 1 => -4 | 2 => -1 | 3 => -3 | 4 => -1 | 5 => 1 | 6 => 4 | 7 => -12 | 8 => -3 | 9 => 6 | 10 => -2 | 11 => -4 | _ => 0)), (3621, (fun i => match i with | 0 => 2 | 1 => -2 | 2 => -6 | 3 => 7 | 4 => 9 | 5 => -6 | 6 => 6 | 7 => -4 | 8 => -6 | 9 => -12 | 10 => -1 | 11 => 8 | _ => 0)), (12741, (fun i => match i with | 0 => 1 | 1 => 12 | 2 => -4 | 3 => -3 | 4 => 3 | 5 => 4 | 6 => -3 | 7 => -1 | 8 => -4 | 9 => -1 | 10 => -9 | 11 => -2 | _ => 0)), (29665, (fun i => match i with | 0 => 1 | 1 => -2 | 2 => 12 | 3 => 11 | 4 => -6 | 5 => -3 | 6 => -9 | 7 => -4 | 8 => -4 | 9 => -8 | 10 => -6 | 11 => -8 | _ => 0))] i.val j.val = Q_b3_mr_r3_001_001 i.val j.val := by decide +kernel
private lemma hQsym_b3_mr_r3_001_001 : ∀ i j : Fin 12, Q_b3_mr_r3_001_001 i.val j.val = Q_b3_mr_r3_001_001 j.val i.val := by decide +kernel
private def Q_b3_mr_r3_001_011 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 7030 | 1 => -35150 | 2 => 49210 | 5 => 42180 | 6 => -14060 | 7 => -84360 | 8 => 42180 | 9 => 42180 | 10 => -14060 | _ => 0
  | 1 => match j with | 0 => -35150 | 1 => 175750 | 2 => -246050 | 5 => -210900 | 6 => 70300 | 7 => 421800 | 8 => -210900 | 9 => -210900 | 10 => 70300 | _ => 0
  | 2 => match j with | 0 => 49210 | 1 => -246050 | 2 => 344470 | 5 => 295260 | 6 => -98420 | 7 => -590520 | 8 => 295260 | 9 => 295260 | 10 => -98420 | _ => 0
  | 3 => match j with | 3 => 45913 | 4 => -45913 | 8 => 78708 | 9 => -78708 | _ => 0
  | 4 => match j with | 3 => -45913 | 4 => 45913 | 8 => -78708 | 9 => 78708 | _ => 0
  | 5 => match j with | 0 => 42180 | 1 => -210900 | 2 => 295260 | 5 => 253080 | 6 => -84360 | 7 => -506160 | 8 => 253080 | 9 => 253080 | 10 => -84360 | _ => 0
  | 6 => match j with | 0 => -14060 | 1 => 70300 | 2 => -98420 | 5 => -84360 | 6 => 28120 | 7 => 168720 | 8 => -84360 | 9 => -84360 | 10 => 28120 | _ => 0
  | 7 => match j with | 0 => -84360 | 1 => 421800 | 2 => -590520 | 5 => -506160 | 6 => 168720 | 7 => 1012320 | 8 => -506160 | 9 => -506160 | 10 => 168720 | _ => 0
  | 8 => match j with | 0 => 42180 | 1 => -210900 | 2 => 295260 | 3 => 78708 | 4 => -78708 | 5 => 253080 | 6 => -84360 | 7 => -506160 | 8 => 388008 | 9 => 118152 | 10 => -84360 | _ => 0
  | 9 => match j with | 0 => 42180 | 1 => -210900 | 2 => 295260 | 3 => -78708 | 4 => 78708 | 5 => 253080 | 6 => -84360 | 7 => -506160 | 8 => 118152 | 9 => 388008 | 10 => -84360 | _ => 0
  | 10 => match j with | 0 => -14060 | 1 => 70300 | 2 => -98420 | 5 => -84360 | 6 => 28120 | 7 => 168720 | 8 => -84360 | 9 => -84360 | 10 => 28120 | _ => 0
  | _ => 0
private lemma hQeq_b3_mr_r3_001_011 : ∀ i j : Fin 11, evalPairs [(937, (fun i => match i with | 3 => 7 | 4 => -7 | 8 => 12 | 9 => -12 | _ => 0)), (7030, (fun i => match i with | 0 => 1 | 1 => -5 | 2 => 7 | 5 => 6 | 6 => -2 | 7 => -12 | 8 => 6 | 9 => 6 | 10 => -2 | _ => 0))] i.val j.val = Q_b3_mr_r3_001_011 i.val j.val := by decide +kernel
private lemma hQsym_b3_mr_r3_001_011 : ∀ i j : Fin 11, Q_b3_mr_r3_001_011 i.val j.val = Q_b3_mr_r3_001_011 j.val i.val := by decide +kernel
private def Q_b3_mr_r3_012_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 11840 | 1 => 14420 | 2 => -3704 | 3 => 18024 | 4 => 9988 | 5 => 16272 | 6 => -3208 | 7 => 5556 | 8 => -21828 | 9 => -9360 | 10 => -11212 | 11 => -23580 | _ => 0
  | 1 => match j with | 0 => 14420 | 1 => 413801 | 2 => -206503 | 3 => -18046 | 4 => 41938 | 5 => -122627 | 6 => -179887 | 7 => -148162 | 8 => -56358 | 9 => -51159 | 10 => 265209 | 11 => 49160 | _ => 0
  | 2 => match j with | 0 => -3704 | 1 => -206503 | 2 => 173515 | 3 => -71196 | 4 => -17364 | 5 => 138787 | 6 => 119249 | 7 => 17476 | 8 => 21068 | 9 => 18769 | 10 => -128621 | 11 => -63328 | _ => 0
  | 3 => match j with | 0 => 18024 | 1 => -18046 | 2 => -71196 | 3 => 155480 | 4 => 11906 | 5 => -47384 | 6 => -67520 | 7 => 94170 | 8 => -29930 | 9 => -23148 | 10 => 1758 | 11 => -15554 | _ => 0
  | 4 => match j with | 0 => 9988 | 1 => 41938 | 2 => -17364 | 3 => 11906 | 4 => 11278 | 5 => 5192 | 6 => -22226 | 7 => -6086 | 8 => -21266 | 9 => -18786 | 10 => 13528 | 11 => -5820 | _ => 0
  | 5 => match j with | 0 => 16272 | 1 => -122627 | 2 => 138787 | 3 => -47384 | 4 => 5192 | 5 => 149171 | 6 => 74797 | 7 => 5304 | 8 => -21464 | 9 => -18803 | 10 => -101565 | 11 => -74968 | _ => 0
  | 6 => match j with | 0 => -3208 | 1 => -179887 | 2 => 119249 | 3 => -67520 | 4 => -22226 | 5 => 74797 | 6 => 241875 | 7 => 37982 | 8 => 25434 | 9 => 120767 | 10 => -260905 | 11 => -87510 | _ => 0
  | 7 => match j with | 0 => 5556 | 1 => -148162 | 2 => 17476 | 3 => 94170 | 4 => -6086 | 5 => 5304 | 6 => 37982 | 7 => 121822 | 8 => 530 | 9 => -4090 | 10 => -139828 | 11 => 18104 | _ => 0
  | 8 => match j with | 0 => -21828 | 1 => -56358 | 2 => 21068 | 3 => -29930 | 4 => -21266 | 5 => -21464 | 6 => 25434 | 7 => 530 | 8 => 43094 | 9 => 28146 | 10 => -2316 | 11 => 29400 | _ => 0
  | 9 => match j with | 0 => -9360 | 1 => -51159 | 2 => 18769 | 3 => -23148 | 4 => -18786 | 5 => -18803 | 6 => 120767 | 7 => -4090 | 8 => 28146 | 9 => 116851 | 10 => -69085 | 11 => -89810 | _ => 0
  | 10 => match j with | 0 => -11212 | 1 => 265209 | 2 => -128621 | 3 => 1758 | 4 => 13528 | 5 => -101565 | 6 => -260905 | 7 => -139828 | 8 => -2316 | 9 => -69085 | 10 => 411381 | 11 => 21022 | _ => 0
  | 11 => match j with | 0 => -23580 | 1 => 49160 | 2 => -63328 | 3 => -15554 | 4 => -5820 | 5 => -74968 | 6 => -87510 | 7 => 18104 | 8 => 29400 | 9 => -89810 | 10 => 21022 | 11 => 231546 | _ => 0
  | _ => 0
private lemma hQeq_b3_mr_r3_012_000 : ∀ i j : Fin 12, evalPairs [(41719, (fun i => match i with | 1 => 1 | 2 => -1 | 5 => -1 | 6 => 1 | 9 => 1 | 10 => -1 | _ => 0)), (926, (fun i => match i with | 0 => 2 | 1 => -1 | 2 => -2 | 3 => 9 | 4 => 1 | 6 => -1 | 7 => 3 | 8 => -3 | 9 => 3 | 10 => 2 | 11 => -12 | _ => 0)), (19508, (fun i => match i with | 1 => 1 | 2 => 1 | 3 => -2 | 5 => 1 | 6 => 1 | 7 => -2 | 9 => 1 | 10 => 1 | 11 => -2 | _ => 0)), (226, (fun i => match i with | 0 => 6 | 1 => 12 | 3 => 1 | 4 => 6 | 5 => 12 | 6 => -1 | 8 => -12 | 9 => -11 | 10 => -11 | 11 => -1 | _ => 0)), (2216, (fun i => match i with | 1 => 12 | 2 => -7 | 3 => 1 | 4 => 1 | 5 => -5 | 6 => -9 | 7 => -4 | 8 => -1 | 9 => -3 | 10 => 12 | 11 => 3 | _ => 0))] i.val j.val = Q_b3_mr_r3_012_000 i.val j.val := by decide +kernel
private lemma hQsym_b3_mr_r3_012_000 : ∀ i j : Fin 12, Q_b3_mr_r3_012_000 i.val j.val = Q_b3_mr_r3_012_000 j.val i.val := by decide +kernel
private def Q_b3_mr_r3_012_001 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 336656 | 1 => -60988 | 2 => -60988 | 3 => -23176 | 4 => -181104 | 5 => 49176 | 6 => -13224 | 7 => -23176 | 8 => -181104 | 9 => 49176 | 10 => -13224 | _ => 0
  | 1 => match j with | 0 => -60988 | 1 => 640091 | 2 => -572293 | 3 => 8804 | 4 => 800388 | 5 => 118662 | 6 => -129204 | 7 => -46108 | 8 => -794904 | 9 => -126858 | 10 => 230208 | _ => 0
  | 2 => match j with | 0 => -60988 | 1 => -572293 | 2 => 640091 | 3 => -46108 | 4 => -794904 | 5 => -126858 | 6 => 230208 | 7 => 8804 | 8 => 800388 | 9 => 118662 | 10 => -129204 | _ => 0
  | 3 => match j with | 0 => -23176 | 1 => 8804 | 2 => -46108 | 3 => 141449 | 4 => -46531 | 5 => 50053 | 6 => 168002 | 7 => -92557 | 8 => 131599 | 9 => -66445 | 10 => -262394 | _ => 0
  | 4 => match j with | 0 => -181104 | 1 => 800388 | 2 => -794904 | 3 => -46531 | 4 => 1330941 | 5 => 65224 | 6 => -515378 | 7 => 131599 | 8 => -1056969 | 9 => -130792 | 10 => 403010 | _ => 0
  | 5 => match j with | 0 => 49176 | 1 => 118662 | 2 => -126858 | 3 => 50053 | 4 => 65224 | 5 => 61795 | 6 => 59781 | 7 => -66445 | 8 => -130792 | 9 => -45403 | 10 => -43389 | _ => 0
  | 6 => match j with | 0 => -13224 | 1 => -129204 | 2 => 230208 | 3 => 168002 | 4 => -515378 | 5 => 59781 | 6 => 625280 | 7 => -262394 | 8 => 403010 | 9 => -43389 | 10 => -421688 | _ => 0
  | 7 => match j with | 0 => -23176 | 1 => -46108 | 2 => 8804 | 3 => -92557 | 4 => 131599 | 5 => -66445 | 6 => -262394 | 7 => 141449 | 8 => -46531 | 9 => 50053 | 10 => 168002 | _ => 0
  | 8 => match j with | 0 => -181104 | 1 => -794904 | 2 => 800388 | 3 => 131599 | 4 => -1056969 | 5 => -130792 | 6 => 403010 | 7 => -46531 | 8 => 1330941 | 9 => 65224 | 10 => -515378 | _ => 0
  | 9 => match j with | 0 => 49176 | 1 => -126858 | 2 => 118662 | 3 => -66445 | 4 => -130792 | 5 => -45403 | 6 => -43389 | 7 => 50053 | 8 => 65224 | 9 => 61795 | 10 => 59781 | _ => 0
  | 10 => match j with | 0 => -13224 | 1 => 230208 | 2 => -129204 | 3 => -262394 | 4 => 403010 | 5 => -43389 | 6 => -421688 | 7 => 168002 | 8 => -515378 | 9 => 59781 | 10 => 625280 | _ => 0
  | _ => 0
private lemma hQeq_b3_mr_r3_012_001 : ∀ i j : Fin 11, evalPairs [(77, (fun i => match i with | 1 => 6 | 2 => -6 | 3 => 7 | 4 => -10 | 5 => 12 | 6 => -11 | 7 => -7 | 8 => 10 | 9 => -12 | 10 => 11 | _ => 0)), (650, (fun i => match i with | 0 => 8 | 1 => -7 | 2 => -7 | 3 => 5 | 4 => 3 | 6 => -12 | 7 => 5 | 8 => 3 | 10 => -12 | _ => 0)), (2143, (fun i => match i with | 1 => 6 | 2 => -6 | 3 => 7 | 4 => 1 | 5 => 4 | 6 => 12 | 7 => -7 | 8 => -1 | 9 => -4 | 10 => -12 | _ => 0)), (2049, (fun i => match i with | 0 => 12 | 1 => -1 | 2 => -1 | 3 => -2 | 4 => -8 | 5 => 2 | 6 => 2 | 7 => -2 | 8 => -8 | 9 => 2 | 10 => 2 | _ => 0)), (8223, (fun i => match i with | 1 => 8 | 2 => -8 | 3 => -1 | 4 => 12 | 5 => 1 | 6 => -5 | 7 => 1 | 8 => -12 | 9 => -1 | 10 => 5 | _ => 0))] i.val j.val = Q_b3_mr_r3_012_001 i.val j.val := by decide +kernel
private lemma hQsym_b3_mr_r3_012_001 : ∀ i j : Fin 11, Q_b3_mr_r3_012_001 i.val j.val = Q_b3_mr_r3_012_001 j.val i.val := by decide +kernel
private def Q_b3_mr_r3_012_011 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 143833 | 1 => 167384 | 2 => 84727 | 3 => -131519 | 4 => -158592 | 5 => -84517 | 6 => -5912 | 7 => -46732 | 8 => 19772 | 9 => 3650 | _ => 0
  | 1 => match j with | 0 => 167384 | 1 => 290656 | 2 => 83418 | 3 => -158592 | 4 => -98292 | 5 => -133014 | 6 => -62258 | 7 => -92984 | 8 => -22072 | 9 => -51746 | _ => 0
  | 2 => match j with | 0 => 84727 | 1 => 83418 | 2 => 101140 | 3 => -84517 | 4 => -133014 | 5 => -87838 | 6 => 15414 | 7 => 12802 | 8 => 12350 | 9 => 14592 | _ => 0
  | 3 => match j with | 0 => -131519 | 1 => -158592 | 2 => -84517 | 3 => 143833 | 4 => 167384 | 5 => 84727 | 6 => -5912 | 7 => 19772 | 8 => -46732 | 9 => 3650 | _ => 0
  | 4 => match j with | 0 => -158592 | 1 => -98292 | 2 => -133014 | 3 => 167384 | 4 => 290656 | 5 => 83418 | 6 => -62258 | 7 => -22072 | 8 => -92984 | 9 => -51746 | _ => 0
  | 5 => match j with | 0 => -84517 | 1 => -133014 | 2 => -87838 | 3 => 84727 | 4 => 83418 | 5 => 101140 | 6 => 15414 | 7 => 12350 | 8 => 12802 | 9 => 14592 | _ => 0
  | 6 => match j with | 0 => -5912 | 1 => -62258 | 2 => 15414 | 3 => -5912 | 4 => -62258 | 5 => 15414 | 6 => 41878 | 7 => 42824 | 8 => 42824 | 9 => 30398 | _ => 0
  | 7 => match j with | 0 => -46732 | 1 => -92984 | 2 => 12802 | 3 => 19772 | 4 => -22072 | 5 => 12350 | 6 => 42824 | 7 => 72260 | 8 => 36092 | 9 => 19992 | _ => 0
  | 8 => match j with | 0 => 19772 | 1 => -22072 | 2 => 12350 | 3 => -46732 | 4 => -92984 | 5 => 12802 | 6 => 42824 | 7 => 36092 | 8 => 72260 | 9 => 19992 | _ => 0
  | 9 => match j with | 0 => 3650 | 1 => -51746 | 2 => 14592 | 3 => 3650 | 4 => -51746 | 5 => 14592 | 6 => 30398 | 7 => 19992 | 8 => 19992 | 9 => 33914 | _ => 0
  | _ => 0
private lemma hQeq_b3_mr_r3_012_011 : ∀ i j : Fin 10, evalPairs [(794, (fun i => match i with | 0 => 2 | 1 => 1 | 2 => -6 | 3 => -2 | 4 => -1 | 5 => 6 | 7 => -4 | 8 => 4 | _ => 0)), (86, (fun i => match i with | 0 => 8 | 1 => -5 | 2 => 3 | 3 => 8 | 4 => -5 | 5 => 3 | 6 => -1 | 7 => -12 | 8 => -12 | 9 => 11 | _ => 0)), (1345, (fun i => match i with | 0 => 10 | 1 => 12 | 2 => 7 | 3 => -10 | 4 => -12 | 5 => -7 | 7 => -2 | 8 => 2 | _ => 0)), (653, (fun i => match i with | 0 => 1 | 1 => 12 | 2 => -3 | 3 => 1 | 4 => 12 | 5 => -3 | 6 => -8 | 7 => -8 | 8 => -8 | 9 => -6 | _ => 0))] i.val j.val = Q_b3_mr_r3_012_011 i.val j.val := by decide +kernel
private lemma hQsym_b3_mr_r3_012_011 : ∀ i j : Fin 10, Q_b3_mr_r3_012_011 i.val j.val = Q_b3_mr_r3_012_011 j.val i.val := by decide +kernel
private def Q_b3_mr_u2_one (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 475 | 1 => -950 | 2 => -1140 | 3 => 285 | 4 => 380 | 5 => 190 | 6 => 665 | 7 => 760 | 8 => -665 | _ => 0
  | 1 => match j with | 0 => -950 | 1 => 1900 | 2 => 2280 | 3 => -570 | 4 => -760 | 5 => -380 | 6 => -1330 | 7 => -1520 | 8 => 1330 | _ => 0
  | 2 => match j with | 0 => -1140 | 1 => 2280 | 2 => 2736 | 3 => -684 | 4 => -912 | 5 => -456 | 6 => -1596 | 7 => -1824 | 8 => 1596 | _ => 0
  | 3 => match j with | 0 => 285 | 1 => -570 | 2 => -684 | 3 => 171 | 4 => 228 | 5 => 114 | 6 => 399 | 7 => 456 | 8 => -399 | _ => 0
  | 4 => match j with | 0 => 380 | 1 => -760 | 2 => -912 | 3 => 228 | 4 => 304 | 5 => 152 | 6 => 532 | 7 => 608 | 8 => -532 | _ => 0
  | 5 => match j with | 0 => 190 | 1 => -380 | 2 => -456 | 3 => 114 | 4 => 152 | 5 => 76 | 6 => 266 | 7 => 304 | 8 => -266 | _ => 0
  | 6 => match j with | 0 => 665 | 1 => -1330 | 2 => -1596 | 3 => 399 | 4 => 532 | 5 => 266 | 6 => 931 | 7 => 1064 | 8 => -931 | _ => 0
  | 7 => match j with | 0 => 760 | 1 => -1520 | 2 => -1824 | 3 => 456 | 4 => 608 | 5 => 304 | 6 => 1064 | 7 => 1216 | 8 => -1064 | _ => 0
  | 8 => match j with | 0 => -665 | 1 => 1330 | 2 => 1596 | 3 => -399 | 4 => -532 | 5 => -266 | 6 => -931 | 7 => -1064 | 8 => 931 | _ => 0
  | _ => 0
private lemma hQeq_b3_mr_u2_one : ∀ i j : Fin 9, evalPairs [(19, (fun i => match i with | 0 => 5 | 1 => -10 | 2 => -12 | 3 => 3 | 4 => 4 | 5 => 2 | 6 => 7 | 7 => 8 | 8 => -7 | _ => 0))] i.val j.val = Q_b3_mr_u2_one i.val j.val := by decide +kernel
private lemma hQsym_b3_mr_u2_one : ∀ i j : Fin 9, Q_b3_mr_u2_one i.val j.val = Q_b3_mr_u2_one j.val i.val := by decide +kernel
private def coeff_b3_mr_floor (r3 r4 : Fin 3) : ℤ :=
  (match r3.val with | 0 => (match r4.val with | 0 => 6650 | 1 => 88713 | _ => 0) | 1 => (match r4.val with | 0 => 0 | 1 => 3221 | _ => 15994) | _ => 0)
private lemma hnn_b3_mr_floor : ∀ r3 r4 : Fin 3, 0 ≤ coeff_b3_mr_floor r3 r4 := by decide +kernel
private def coeff_b3_mr_cb00 (c2 c3 : Fin 3) (ac ad bc bd cd : Bool) : ℤ :=
  (match c2.val with | 0 => 0 | 1 => (match c3.val with | 0 => 0 | 1 => 0 | _ => (if ac then 0 else (if ad then (if bc then (if bd then (if cd then 0 else 264121) else 0) else 0) else 0))) | _ => 0)
private lemma hnn_b3_mr_cb00 : ∀ c2 c3 : Fin 3, ∀ ac ad bc bd cd : Bool, 0 ≤ coeff_b3_mr_cb00 c2 c3 ac ad bc bd cd := by decide +kernel
private def coeff_b3_mr_cb01 (c2 c3 : Fin 3) (ac ad bc bd cd : Bool) : ℤ :=
  (match c2.val with | 0 => 0 | 1 => 0 | _ => (match c3.val with | 0 => 0 | 1 => 0 | _ => (if ac then (if ad then (if bc then (if bd then (if cd then 0 else 101717) else 0) else 0) else 0) else 0)))
private lemma hnn_b3_mr_cb01 : ∀ c2 c3 : Fin 3, ∀ ac ad bc bd cd : Bool, 0 ≤ coeff_b3_mr_cb01 c2 c3 ac ad bc bd cd := by decide +kernel
private def coeff_b3_mr_q0ab01 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => 0 | 1 => 0 | _ => (if rae then 0 else (if rbe then 57726 else 0)))
private lemma hnn_b3_mr_q0ab01 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_b3_mr_q0ab01 re rae rbe := by decide +kernel
private def coeff_b3_mr_q3aab01 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => (if rae then 0 else (if rbe then 0 else 187)) | 1 => 0 | _ => (if rae then (if rbe then 3219 else 0) else 0))
private lemma hnn_b3_mr_q3aab01 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_b3_mr_q3aab01 re rae rbe := by decide +kernel
private def coeff_b3_mr_q3ba01 (r2 : Fin 3) (rab rac rbc : Bool) : ℤ :=
  (match r2.val with | 0 => 0 | 1 => (if rab then 0 else (if rac then (if rbc then 0 else 2473) else 0)) | _ => (if rab then 0 else (if rac then 0 else (if rbc then 882 else 0))))
private lemma hnn_b3_mr_q3ba01 : ∀ r2 : Fin 3, ∀ rab rac rbc : Bool, 0 ≤ coeff_b3_mr_q3ba01 r2 rab rac rbc := by decide +kernel
private def coeff_b3_mr_b3ts012 (re : Fin 3) (rae rbe rce : Bool) : ℤ :=
  (match re.val with | 0 => (if rae then 0 else (if rbe then (if rce then 2292248 else 0) else (if rce then 5000000 else 1319581))) | 1 => 0 | _ => 0)
private lemma hnn_b3_mr_b3ts012 : ∀ re : Fin 3, ∀ rae rbe rce : Bool, 0 ≤ coeff_b3_mr_b3ts012 re rae rbe rce := by decide +kernel
private def c_b3_mr_de00s (g : CG5) : ℤ :=
  t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 Q_b3_mr_r3_000_000 g +
  t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_b3_mr_r3_001_000 g +
  t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_b3_mr_r3_001_001 g +
  t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_b3_mr_r3_001_011 g +
  (18245 : ℤ) * t_b3_q0 0 0 0 g +
  (23978 : ℤ) * t_b3_q3a 0 0 0 g
private def c_b3_mr_de00a (_g : CG5) : ℤ := 0
private def c_b3_mr_de01s (g : CG5) : ℤ :=
  t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_b3_mr_r3_012_000 g +
  t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_b3_mr_r3_012_001 g +
  t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_b3_mr_r3_012_011 g +
  t_q3b_a_tree 1 coeff_b3_mr_q3ba01 g +
  (62339 : ℤ) * t_b3_q0 0 1 2 g
private def c_b3_mr_de01a (g : CG5) : ℤ :=
  t_b3_ts_tree 1 2 coeff_b3_mr_b3ts012 g
private def c_b3_mr_cd00s (g : CG5) : ℤ :=
  t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_b3_mr_cb_r2_00 g +
  t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 Q_b3_mr_deg_r2_00_0 g
private def c_b3_mr_cd00a (g : CG5) : ℤ :=
  t_cb_tree 0 coeff_b3_mr_cb00 g
private def c_b3_mr_cd01s (g : CG5) : ℤ :=
  t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_b3_mr_cb_r2_01 g +
  t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_b3_mr_deg_r2_01_0 g +
  t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_b3_mr_deg_r2_01_1 g +
  t_q0_ab_tree 1 coeff_b3_mr_q0ab01 g +
  t_q3a_ab_tree 1 coeff_b3_mr_q3aab01 g
private def c_b3_mr_cd01a (g : CG5) : ℤ :=
  t_cb_tree 1 coeff_b3_mr_cb01 g
private lemma c_b3_mr_de00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_mr_de00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_mr_de00s, t_b3_q0, t_b3_q3a, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hb, hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_b3_mr_de00s, t_b3_q0, t_b3_q3a, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hb, hbn]
private lemma c_b3_mr_de00a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_mr_de00a x = 0 := by
  rfl
private lemma c_b3_mr_de01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_mr_de01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_mr_de01s, t_b3_q0, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hb, hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_b3_mr_de01s, t_b3_q0, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hb, hbn]
private lemma c_b3_mr_de01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_mr_de01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_mr_de01a, t_b3_ts_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_b3_mr_de01a, t_b3_ts_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_mr_cd00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_mr_cd00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_mr_cd00s, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_b3_mr_cd00s, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_mr_cd00a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_mr_cd00a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_mr_cd00a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_b3_mr_cd00a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_mr_cd01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_mr_cd01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_mr_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_b3_mr_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_mr_cd01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_mr_cd01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_mr_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_b3_mr_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_mr_de00s_sym (x : CG5) : c_b3_mr_de00s (swap34CG5 x) = c_b3_mr_de00s x := by
  dsimp only [c_b3_mr_de00s]
  have hs_0 : t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 Q_b3_mr_r3_000_000 (swap34CG5 x) = t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 Q_b3_mr_r3_000_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_mr_r3_000_000 ⟨_, idx_r3_000_000_lt _ _ _ _⟩ ⟨_, idx_r3_000_000_lt _ _ _ _⟩
    · rfl
  have hs_1 : t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_b3_mr_r3_001_000 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_b3_mr_r3_001_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_mr_r3_001_000 ⟨_, idx_r3_001_000_lt _ _ _ _⟩ ⟨_, idx_r3_001_000_lt _ _ _ _⟩
    · rfl
  have hs_2 : t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_b3_mr_r3_001_001 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_b3_mr_r3_001_001 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_mr_r3_001_001 ⟨_, idx_r3_001_001_lt _ _ _ _⟩ ⟨_, idx_r3_001_001_lt _ _ _ _⟩
    · rfl
  have hs_3 : t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_b3_mr_r3_001_011 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_b3_mr_r3_001_011 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_mr_r3_001_011 ⟨_, idx_r3_001_011_lt _ _ _ _⟩ ⟨_, idx_r3_001_011_lt _ _ _ _⟩
    · rfl
  have hs_4 : (18245 : ℤ) * t_b3_q0 0 0 0 (swap34CG5 x) = (18245 : ℤ) * t_b3_q0 0 0 0 x := by
    dsimp only [t_b3_q0, swap34CG5]; congr 1; split_ifs <;> first | rfl | exact q0_kern_comm _ _ _
  have hs_5 : (23978 : ℤ) * t_b3_q3a 0 0 0 (swap34CG5 x) = (23978 : ℤ) * t_b3_q3a 0 0 0 x := by
    dsimp only [t_b3_q3a, swap34CG5]; congr 1; split_ifs <;> first | rfl | exact q3a_kern_comm _ _ _
  rw [hs_0, hs_1, hs_2, hs_3, hs_4, hs_5]
private lemma c_b3_mr_de01s_sym (x : CG5) : c_b3_mr_de01s (swap34CG5 x) = c_b3_mr_de01s x := by
  dsimp only [c_b3_mr_de01s]
  have hs_0 : t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_b3_mr_r3_012_000 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_b3_mr_r3_012_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_mr_r3_012_000 ⟨_, idx_r3_012_000_lt _ _ _ _⟩ ⟨_, idx_r3_012_000_lt _ _ _ _⟩
    · rfl
  have hs_1 : t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_b3_mr_r3_012_001 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_b3_mr_r3_012_001 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_mr_r3_012_001 ⟨_, idx_r3_012_001_lt _ _ _ _⟩ ⟨_, idx_r3_012_001_lt _ _ _ _⟩
    · rfl
  have hs_2 : t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_b3_mr_r3_012_011 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_b3_mr_r3_012_011 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_mr_r3_012_011 ⟨_, idx_r3_012_011_lt _ _ _ _⟩ ⟨_, idx_r3_012_011_lt _ _ _ _⟩
    · rfl
  have hs_3 : t_q3b_a_tree 1 coeff_b3_mr_q3ba01 (swap34CG5 x) = t_q3b_a_tree 1 coeff_b3_mr_q3ba01 x := by
    dsimp only [t_q3b_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3b_kern_comm _ _ _)
  have hs_4 : (62339 : ℤ) * t_b3_q0 0 1 2 (swap34CG5 x) = (62339 : ℤ) * t_b3_q0 0 1 2 x := by
    dsimp only [t_b3_q0, swap34CG5]; congr 1; split_ifs <;> first | rfl | exact q0_kern_comm _ _ _
  rw [hs_0, hs_1, hs_2, hs_3, hs_4]
private lemma c_b3_mr_cd00s_sym (x : CG5) : c_b3_mr_cd00s (swap23CG5 x) = c_b3_mr_cd00s x := by
  dsimp only [c_b3_mr_cd00s]
  have hs_0 : t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_b3_mr_cb_r2_00 (swap23CG5 x) = t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_b3_mr_cb_r2_00 x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_mr_cb_r2_00 ⟨_, idx_cb_r2_00_lt _ _ _⟩ ⟨_, idx_cb_r2_00_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 Q_b3_mr_deg_r2_00_0 (swap23CG5 x) = t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 Q_b3_mr_deg_r2_00_0 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_mr_deg_r2_00_0 ⟨_, idx_deg_r2_00_0_lt _ _ _⟩ ⟨_, idx_deg_r2_00_0_lt _ _ _⟩)
  rw [hs_0, hs_1]
private lemma c_b3_mr_cd01s_sym (x : CG5) : c_b3_mr_cd01s (swap23CG5 x) = c_b3_mr_cd01s x := by
  dsimp only [c_b3_mr_cd01s]
  have hs_0 : t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_b3_mr_cb_r2_01 (swap23CG5 x) = t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_b3_mr_cb_r2_01 x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_mr_cb_r2_01 ⟨_, idx_cb_r2_01_lt _ _ _⟩ ⟨_, idx_cb_r2_01_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_b3_mr_deg_r2_01_0 (swap23CG5 x) = t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_b3_mr_deg_r2_01_0 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_mr_deg_r2_01_0 ⟨_, idx_deg_r2_01_0_lt _ _ _⟩ ⟨_, idx_deg_r2_01_0_lt _ _ _⟩)
  have hs_2 : t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_b3_mr_deg_r2_01_1 (swap23CG5 x) = t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_b3_mr_deg_r2_01_1 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_mr_deg_r2_01_1 ⟨_, idx_deg_r2_01_1_lt _ _ _⟩ ⟨_, idx_deg_r2_01_1_lt _ _ _⟩)
  have hs_3 : t_q0_ab_tree 1 coeff_b3_mr_q0ab01 (swap23CG5 x) = t_q0_ab_tree 1 coeff_b3_mr_q0ab01 x := by
    dsimp only [t_q0_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q0_kern_comm _ _ _)
  have hs_4 : t_q3a_ab_tree 1 coeff_b3_mr_q3aab01 (swap23CG5 x) = t_q3a_ab_tree 1 coeff_b3_mr_q3aab01 x := by
    dsimp only [t_q3a_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3, hs_4]
private def cert_b3_mr (g : CG5) : ℤ :=
  (0 : ℤ) + t_sos_u2_one_mat Q_b3_mr_u2_one g + t_sos_r1_0_mat Q_b3_mr_r1_0 g + t_floor_tree coeff_b3_mr_floor g + ((c_b3_mr_de00s g + c_b3_mr_de00a g) + (c_b3_mr_de01s g + c_b3_mr_de01a g)) + ((c_b3_mr_cd00s g + c_b3_mr_cd00a g) + (c_b3_mr_cd01s g + c_b3_mr_cd01a g))
private def symFast_b3_mr (g : CG5) : ℤ :=
  (0 : ℤ) + sum_u2_fast Q_b3_mr_u2_one g + sum_r1_fast Q_b3_mr_r1_0 g + sum_floor_fast coeff_b3_mr_floor g + sum_de_fast c_b3_mr_de00s c_b3_mr_de00a c_b3_mr_de01s c_b3_mr_de01a g + sum_cd_fast c_b3_mr_cd00s c_b3_mr_cd00a c_b3_mr_cd01s c_b3_mr_cd01a g
private lemma symEval720_cert_b3_mr_eq (g : CG5) : symEval720 cert_b3_mr g = symFast_b3_mr g := by
  unfold cert_b3_mr symFast_b3_mr
  rw [symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_zero]
  rw [symEval720_u2_mat Q_b3_mr_u2_one hQsym_b3_mr_u2_one g, symEval720_r1_mat Q_b3_mr_r1_0 hQsym_b3_mr_r1_0 g, symEval720_floor_tree coeff_b3_mr_floor g, symEval720_de_fast c_b3_mr_de00s c_b3_mr_de00a c_b3_mr_de01s c_b3_mr_de01a c_b3_mr_de00s_zero c_b3_mr_de00a_zero c_b3_mr_de01s_zero c_b3_mr_de01a_zero c_b3_mr_de00s_sym c_b3_mr_de01s_sym g, symEval720_cd_fast c_b3_mr_cd00s c_b3_mr_cd00a c_b3_mr_cd01s c_b3_mr_cd01a c_b3_mr_cd00s_zero c_b3_mr_cd00a_zero c_b3_mr_cd01s_zero c_b3_mr_cd01a_zero c_b3_mr_cd00s_sym c_b3_mr_cd01s_sym g]
private lemma cert_b3_mr_neg_0 : ∀ i : Fin 10, symFast_b3_mr (canon71 i.val) < 0 := by decide +kernel
private lemma cert_b3_mr_neg_1 : ∀ i : Fin 10, symFast_b3_mr (canon71 (10 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_mr_neg_2 : ∀ i : Fin 10, symFast_b3_mr (canon71 (20 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_mr_neg_3 : ∀ i : Fin 10, symFast_b3_mr (canon71 (30 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_mr_neg_4 : ∀ i : Fin 10, symFast_b3_mr (canon71 (40 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_mr_neg_5 : ∀ i : Fin 10, symFast_b3_mr (canon71 (50 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_mr_neg_6 : ∀ i : Fin 11, symFast_b3_mr (canon71 (60 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_mr_neg : ∀ k : Fin 71, symEval720 cert_b3_mr (canon71 k.val) < 0 := by
  have h := fin71_of_chunks (fun n => symFast_b3_mr (canon71 n) < 0) cert_b3_mr_neg_0 cert_b3_mr_neg_1 cert_b3_mr_neg_2 cert_b3_mr_neg_3 cert_b3_mr_neg_4 cert_b3_mr_neg_5 cert_b3_mr_neg_6
  intro k; rw [symEval720_cert_b3_mr_eq]; exact h k

private lemma caseB_3col_exists_mono_or_rainbow {V : Type} [Fintype V] (H : SimpleGraph V)
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hpair : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col v = i} : Set V).ncard) *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ)) :
    (∃ a b c : V, col a = col b ∧ col a = col c ∧
      Fintype.card V ≤ 2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard) ∨
    (∃ a b c : V, col a ≠ col b ∧ col a ≠ col c ∧ col b ≠ col c ∧
      ¬ H.Adj a b ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧
      Fintype.card V ≤ 2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard) := by
  classical
  by_contra hno; push Not at hno
  rcases hno with ⟨hno_mono, hno_rain⟩
  refine flag5_3col_refute H hTF hn col hcol cert_b3_mr cert_b3_mr_neg (fun π => ?_)
  set col' : V → Fin 3 := π ∘ col
  have hcol' : ∀ u v : V, H.Adj u v → col' u ≠ col' v := fun u v h heq => hcol u v h (π.injective heq)
  have hpair' : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col' v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col' v = i} : Set V).ncard) *
          (H.induce ({v : V | col' v = i} ∪ {v : V | col' v = j})).edgeSet.ncard := by
    intro i j hij
    have hset : ∀ k : Fin 3, {v : V | col' v = k} = {v : V | col v = π.symm k} := fun k => by
      ext v; simp only [col', Function.comp_apply, Set.mem_ofPred_eq, ← Equiv.eq_symm_apply]
    rw [hset i, hset j]
    exact hpair (π.symm i) (π.symm j) (fun heq => hij (π.symm.injective heq))
  have hb3_000' : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col' a = 0 → col' b = 0 → col' c = 0 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V := by
    intro a b c _ _ _ ha hb hc
    exact hno_mono a b c (π.injective (ha.trans hb.symm)) (π.injective (ha.trans hc.symm))
  have hb3_012' : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col' a = 0 → col' b = 1 → col' c = 2 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V := by
    intro a b c hab hac hbc ha hb hc
    have hne_ab : col a ≠ col b := fun h => by have : col' a = col' b := congrArg π h; rw [ha, hb] at this; exact absurd this (by decide)
    have hne_ac : col a ≠ col c := fun h => by have : col' a = col' c := congrArg π h; rw [ha, hc] at this; exact absurd this (by decide)
    have hne_bc : col b ≠ col c := fun h => by have : col' b = col' c := congrArg π h; rw [hb, hc] at this; exact absurd this (by decide)
    exact hno_rain a b c hne_ab hne_ac hne_bc hab hac hbc
  dsimp only [cert_b3_mr]
  have h_e : 0 ≤ ∑ v : Fin 5 → V, (0 : ℤ) := by
    exact sum_zero_nonneg
  have h_u2 : 0 ≤ ∑ v : Fin 5 → V, t_sos_u2_one_mat Q_b3_mr_u2_one (maskCG5 H col' v) := by
    have h := sum_t_sos_u2_one_list_nonneg H col' [(19, (fun i => match i with | 0 => 5 | 1 => -10 | 2 => -12 | 3 => 3 | 4 => 4 | 5 => 2 | 6 => 7 | 7 => 8 | 8 => -7 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num)
    simpa only [t_sos_u2_one_mat_eq [(19, (fun i => match i with | 0 => 5 | 1 => -10 | 2 => -12 | 3 => 3 | 4 => 4 | 5 => 2 | 6 => 7 | 7 => 8 | 8 => -7 | _ => 0))] Q_b3_mr_u2_one hQeq_b3_mr_u2_one] using h
  have h_r1 : 0 ≤ ∑ v : Fin 5 → V, t_sos_r1_0_mat Q_b3_mr_r1_0 (maskCG5 H col' v) := by
    have h := sum_t_sos_r1_0_list_nonneg H col' [(52, (fun i => match i with | 0 => 4 | 1 => -1 | 2 => -3 | 3 => 12 | 4 => -8 | 5 => -1 | 6 => -3 | 7 => 12 | 8 => -8 | 9 => -3 | 10 => 4 | 11 => -3 | 12 => -9 | 13 => -1 | 14 => -5 | 16 => -5 | 18 => 8 | 19 => -3 | 20 => 4 | 21 => -3 | _ => 0)), (8, (fun i => match i with | 1 => 6 | 2 => -1 | 3 => 2 | 4 => -1 | 5 => -6 | 6 => 1 | 7 => -2 | 8 => 1 | 10 => 11 | 11 => -7 | 14 => -12 | 15 => 1 | 16 => 12 | 17 => -1 | 20 => -11 | 21 => 7 | _ => 0)), (242, (fun i => match i with | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 3 | 5 => -3 | 6 => -4 | 7 => -2 | 8 => -3 | 10 => 11 | 11 => 12 | 14 => 4 | 15 => 4 | 16 => -4 | 17 => -4 | 20 => -11 | 21 => -12 | _ => 0)), (66, (fun i => match i with | 1 => 6 | 3 => -8 | 4 => -6 | 5 => -6 | 7 => 8 | 8 => 6 | 9 => -12 | 10 => 1 | 11 => 4 | 15 => -7 | 17 => 7 | 19 => 12 | 20 => -1 | 21 => -4 | _ => 0)), (125, (fun i => match i with | 0 => 5 | 1 => 3 | 2 => 8 | 3 => -4 | 5 => 3 | 6 => 8 | 7 => -4 | 9 => -12 | 10 => 3 | 11 => -1 | 12 => -4 | 13 => -11 | 14 => 2 | 15 => -1 | 16 => 2 | 17 => -1 | 18 => -2 | 19 => -12 | 20 => 3 | 21 => -1 | _ => 0)), (158, (fun i => match i with | 1 => 10 | 2 => -12 | 3 => 2 | 4 => -3 | 5 => -10 | 6 => 12 | 7 => -2 | 8 => 3 | 9 => 4 | 10 => -5 | 11 => 5 | 14 => -1 | 15 => 5 | 16 => 1 | 17 => -5 | 19 => -4 | 20 => 5 | 21 => -5 | _ => 0)), (375, (fun i => match i with | 0 => 1 | 1 => -3 | 2 => 4 | 3 => -1 | 4 => -4 | 5 => -3 | 6 => 4 | 7 => -1 | 8 => -4 | 9 => 6 | 10 => 2 | 11 => -7 | 12 => -10 | 13 => 1 | 14 => 5 | 15 => 8 | 16 => 5 | 17 => 8 | 18 => -12 | 19 => 6 | 20 => 2 | 21 => -7 | _ => 0)), (4262, (fun i => match i with | 0 => 12 | 1 => -2 | 2 => -4 | 3 => -4 | 4 => -2 | 5 => -2 | 6 => -4 | 7 => -4 | 8 => -2 | 10 => -1 | 12 => 1 | 13 => -1 | 15 => 1 | 17 => 1 | 18 => 1 | 20 => -1 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    simpa only [t_sos_r1_0_mat_eq [(52, (fun i => match i with | 0 => 4 | 1 => -1 | 2 => -3 | 3 => 12 | 4 => -8 | 5 => -1 | 6 => -3 | 7 => 12 | 8 => -8 | 9 => -3 | 10 => 4 | 11 => -3 | 12 => -9 | 13 => -1 | 14 => -5 | 16 => -5 | 18 => 8 | 19 => -3 | 20 => 4 | 21 => -3 | _ => 0)), (8, (fun i => match i with | 1 => 6 | 2 => -1 | 3 => 2 | 4 => -1 | 5 => -6 | 6 => 1 | 7 => -2 | 8 => 1 | 10 => 11 | 11 => -7 | 14 => -12 | 15 => 1 | 16 => 12 | 17 => -1 | 20 => -11 | 21 => 7 | _ => 0)), (242, (fun i => match i with | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 3 | 5 => -3 | 6 => -4 | 7 => -2 | 8 => -3 | 10 => 11 | 11 => 12 | 14 => 4 | 15 => 4 | 16 => -4 | 17 => -4 | 20 => -11 | 21 => -12 | _ => 0)), (66, (fun i => match i with | 1 => 6 | 3 => -8 | 4 => -6 | 5 => -6 | 7 => 8 | 8 => 6 | 9 => -12 | 10 => 1 | 11 => 4 | 15 => -7 | 17 => 7 | 19 => 12 | 20 => -1 | 21 => -4 | _ => 0)), (125, (fun i => match i with | 0 => 5 | 1 => 3 | 2 => 8 | 3 => -4 | 5 => 3 | 6 => 8 | 7 => -4 | 9 => -12 | 10 => 3 | 11 => -1 | 12 => -4 | 13 => -11 | 14 => 2 | 15 => -1 | 16 => 2 | 17 => -1 | 18 => -2 | 19 => -12 | 20 => 3 | 21 => -1 | _ => 0)), (158, (fun i => match i with | 1 => 10 | 2 => -12 | 3 => 2 | 4 => -3 | 5 => -10 | 6 => 12 | 7 => -2 | 8 => 3 | 9 => 4 | 10 => -5 | 11 => 5 | 14 => -1 | 15 => 5 | 16 => 1 | 17 => -5 | 19 => -4 | 20 => 5 | 21 => -5 | _ => 0)), (375, (fun i => match i with | 0 => 1 | 1 => -3 | 2 => 4 | 3 => -1 | 4 => -4 | 5 => -3 | 6 => 4 | 7 => -1 | 8 => -4 | 9 => 6 | 10 => 2 | 11 => -7 | 12 => -10 | 13 => 1 | 14 => 5 | 15 => 8 | 16 => 5 | 17 => 8 | 18 => -12 | 19 => 6 | 20 => 2 | 21 => -7 | _ => 0)), (4262, (fun i => match i with | 0 => 12 | 1 => -2 | 2 => -4 | 3 => -4 | 4 => -2 | 5 => -2 | 6 => -4 | 7 => -4 | 8 => -2 | 10 => -1 | 12 => 1 | 13 => -1 | 15 => 1 | 17 => 1 | 18 => 1 | 20 => -1 | _ => 0))] Q_b3_mr_r1_0 hQeq_b3_mr_r1_0] using h
  have h_fl : 0 ≤ ∑ v : Fin 5 → V, t_floor_tree coeff_b3_mr_floor (maskCG5 H col' v) := by
    exact sum_t_floor_tree_nonneg H col' hcol' hpair' hα coeff_b3_mr_floor hnn_b3_mr_floor
  have h_de00s : 0 ≤ ∑ v : Fin 5 → V, c_b3_mr_de00s (maskCG5 H col' v) := by
    dsimp only [c_b3_mr_de00s]
    have hs_0 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 0 false false false idx_r3_000_000 [(219, (fun i => match i with | 0 => 3 | 1 => -9 | 4 => 1 | 6 => 1 | 7 => 1 | 8 => 12 | 9 => -9 | 12 => 1 | 14 => 1 | 15 => 1 | 16 => 12 | _ => 0)), (156, (fun i => match i with | 0 => 12 | 1 => -6 | 2 => -9 | 3 => -9 | 5 => -9 | 8 => -7 | 9 => -6 | 10 => -9 | 11 => -9 | 13 => -9 | 16 => -7 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 0 false false false 17 idx_r3_000_000 idx_r3_000_000_lt [(219, (fun i => match i with | 0 => 3 | 1 => -9 | 4 => 1 | 6 => 1 | 7 => 1 | 8 => 12 | 9 => -9 | 12 => 1 | 14 => 1 | 15 => 1 | 16 => 12 | _ => 0)), (156, (fun i => match i with | 0 => 12 | 1 => -6 | 2 => -9 | 3 => -9 | 5 => -9 | 8 => -7 | 9 => -6 | 10 => -9 | 11 => -9 | 13 => -9 | 16 => -7 | _ => 0))] Q_b3_mr_r3_000_000 hQeq_b3_mr_r3_000_000] using h)
    have hs_1 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false false false idx_r3_001_000 [(905, (fun i => match i with | 0 => 10 | 1 => 3 | 2 => -10 | 3 => -5 | 4 => -5 | 5 => -10 | 6 => -4 | 7 => 4 | 8 => 6 | 9 => -8 | 10 => 6 | 11 => -8 | 13 => 12 | _ => 0)), (5377, (fun i => match i with | 0 => 1 | 1 => -3 | 2 => -6 | 3 => 3 | 4 => 3 | 5 => -10 | 6 => 12 | 7 => 1 | 8 => -12 | 9 => 4 | 10 => -12 | 11 => 4 | 12 => 4 | 13 => 11 | _ => 0)), (13921, (fun i => match i with | 0 => 12 | 1 => -10 | 2 => 4 | 3 => -6 | 4 => -6 | 5 => -6 | 6 => -2 | 7 => -11 | 8 => -4 | 10 => -4 | 12 => -2 | 13 => -7 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false false false 14 idx_r3_001_000 idx_r3_001_000_lt [(905, (fun i => match i with | 0 => 10 | 1 => 3 | 2 => -10 | 3 => -5 | 4 => -5 | 5 => -10 | 6 => -4 | 7 => 4 | 8 => 6 | 9 => -8 | 10 => 6 | 11 => -8 | 13 => 12 | _ => 0)), (5377, (fun i => match i with | 0 => 1 | 1 => -3 | 2 => -6 | 3 => 3 | 4 => 3 | 5 => -10 | 6 => 12 | 7 => 1 | 8 => -12 | 9 => 4 | 10 => -12 | 11 => 4 | 12 => 4 | 13 => 11 | _ => 0)), (13921, (fun i => match i with | 0 => 12 | 1 => -10 | 2 => 4 | 3 => -6 | 4 => -6 | 5 => -6 | 6 => -2 | 7 => -11 | 8 => -4 | 10 => -4 | 12 => -2 | 13 => -7 | _ => 0))] Q_b3_mr_r3_001_000 hQeq_b3_mr_r3_001_000] using h)
    have hs_2 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false false true idx_r3_001_001 [(330, (fun i => match i with | 0 => 8 | 1 => -4 | 2 => -1 | 3 => -3 | 4 => -1 | 5 => 1 | 6 => 4 | 7 => -12 | 8 => -3 | 9 => 6 | 10 => -2 | 11 => -4 | _ => 0)), (3621, (fun i => match i with | 0 => 2 | 1 => -2 | 2 => -6 | 3 => 7 | 4 => 9 | 5 => -6 | 6 => 6 | 7 => -4 | 8 => -6 | 9 => -12 | 10 => -1 | 11 => 8 | _ => 0)), (12741, (fun i => match i with | 0 => 1 | 1 => 12 | 2 => -4 | 3 => -3 | 4 => 3 | 5 => 4 | 6 => -3 | 7 => -1 | 8 => -4 | 9 => -1 | 10 => -9 | 11 => -2 | _ => 0)), (29665, (fun i => match i with | 0 => 1 | 1 => -2 | 2 => 12 | 3 => 11 | 4 => -6 | 5 => -3 | 6 => -9 | 7 => -4 | 8 => -4 | 9 => -8 | 10 => -6 | 11 => -8 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false false true 12 idx_r3_001_001 idx_r3_001_001_lt [(330, (fun i => match i with | 0 => 8 | 1 => -4 | 2 => -1 | 3 => -3 | 4 => -1 | 5 => 1 | 6 => 4 | 7 => -12 | 8 => -3 | 9 => 6 | 10 => -2 | 11 => -4 | _ => 0)), (3621, (fun i => match i with | 0 => 2 | 1 => -2 | 2 => -6 | 3 => 7 | 4 => 9 | 5 => -6 | 6 => 6 | 7 => -4 | 8 => -6 | 9 => -12 | 10 => -1 | 11 => 8 | _ => 0)), (12741, (fun i => match i with | 0 => 1 | 1 => 12 | 2 => -4 | 3 => -3 | 4 => 3 | 5 => 4 | 6 => -3 | 7 => -1 | 8 => -4 | 9 => -1 | 10 => -9 | 11 => -2 | _ => 0)), (29665, (fun i => match i with | 0 => 1 | 1 => -2 | 2 => 12 | 3 => 11 | 4 => -6 | 5 => -3 | 6 => -9 | 7 => -4 | 8 => -4 | 9 => -8 | 10 => -6 | 11 => -8 | _ => 0))] Q_b3_mr_r3_001_001 hQeq_b3_mr_r3_001_001] using h)
    have hs_3 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false true true idx_r3_001_011 [(937, (fun i => match i with | 3 => 7 | 4 => -7 | 8 => 12 | 9 => -12 | _ => 0)), (7030, (fun i => match i with | 0 => 1 | 1 => -5 | 2 => 7 | 5 => 6 | 6 => -2 | 7 => -12 | 8 => 6 | 9 => 6 | 10 => -2 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false true true 11 idx_r3_001_011 idx_r3_001_011_lt [(937, (fun i => match i with | 3 => 7 | 4 => -7 | 8 => 12 | 9 => -12 | _ => 0)), (7030, (fun i => match i with | 0 => 1 | 1 => -5 | 2 => 7 | 5 => 6 | 6 => -2 | 7 => -12 | 8 => 6 | 9 => 6 | 10 => -2 | _ => 0))] Q_b3_mr_r3_001_011 hQeq_b3_mr_r3_001_011] using h)
    have hs_4 := sum_const_mul_nonneg (c := (18245 : ℤ)) (by norm_num) (sum_t_b3_q0_nonneg H col' 0 0 0 hb3_000' hQ0)
    have hs_5 := sum_const_mul_nonneg (c := (23978 : ℤ)) (by norm_num) (sum_t_b3_q3a_nonneg H col' 0 0 0 hb3_000' hQ3a)
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3) hs_4) hs_5
  have h_de00a : 0 ≤ ∑ v : Fin 5 → V, c_b3_mr_de00a (maskCG5 H col' v) := by
    exact sum_zero_nonneg
  have h_de01s : 0 ≤ ∑ v : Fin 5 → V, c_b3_mr_de01s (maskCG5 H col' v) := by
    dsimp only [c_b3_mr_de01s]
    have hs_0 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false false false idx_r3_012_000 [(41719, (fun i => match i with | 1 => 1 | 2 => -1 | 5 => -1 | 6 => 1 | 9 => 1 | 10 => -1 | _ => 0)), (926, (fun i => match i with | 0 => 2 | 1 => -1 | 2 => -2 | 3 => 9 | 4 => 1 | 6 => -1 | 7 => 3 | 8 => -3 | 9 => 3 | 10 => 2 | 11 => -12 | _ => 0)), (19508, (fun i => match i with | 1 => 1 | 2 => 1 | 3 => -2 | 5 => 1 | 6 => 1 | 7 => -2 | 9 => 1 | 10 => 1 | 11 => -2 | _ => 0)), (226, (fun i => match i with | 0 => 6 | 1 => 12 | 3 => 1 | 4 => 6 | 5 => 12 | 6 => -1 | 8 => -12 | 9 => -11 | 10 => -11 | 11 => -1 | _ => 0)), (2216, (fun i => match i with | 1 => 12 | 2 => -7 | 3 => 1 | 4 => 1 | 5 => -5 | 6 => -9 | 7 => -4 | 8 => -1 | 9 => -3 | 10 => 12 | 11 => 3 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false false false 12 idx_r3_012_000 idx_r3_012_000_lt [(41719, (fun i => match i with | 1 => 1 | 2 => -1 | 5 => -1 | 6 => 1 | 9 => 1 | 10 => -1 | _ => 0)), (926, (fun i => match i with | 0 => 2 | 1 => -1 | 2 => -2 | 3 => 9 | 4 => 1 | 6 => -1 | 7 => 3 | 8 => -3 | 9 => 3 | 10 => 2 | 11 => -12 | _ => 0)), (19508, (fun i => match i with | 1 => 1 | 2 => 1 | 3 => -2 | 5 => 1 | 6 => 1 | 7 => -2 | 9 => 1 | 10 => 1 | 11 => -2 | _ => 0)), (226, (fun i => match i with | 0 => 6 | 1 => 12 | 3 => 1 | 4 => 6 | 5 => 12 | 6 => -1 | 8 => -12 | 9 => -11 | 10 => -11 | 11 => -1 | _ => 0)), (2216, (fun i => match i with | 1 => 12 | 2 => -7 | 3 => 1 | 4 => 1 | 5 => -5 | 6 => -9 | 7 => -4 | 8 => -1 | 9 => -3 | 10 => 12 | 11 => 3 | _ => 0))] Q_b3_mr_r3_012_000 hQeq_b3_mr_r3_012_000] using h)
    have hs_1 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false false true idx_r3_012_001 [(77, (fun i => match i with | 1 => 6 | 2 => -6 | 3 => 7 | 4 => -10 | 5 => 12 | 6 => -11 | 7 => -7 | 8 => 10 | 9 => -12 | 10 => 11 | _ => 0)), (650, (fun i => match i with | 0 => 8 | 1 => -7 | 2 => -7 | 3 => 5 | 4 => 3 | 6 => -12 | 7 => 5 | 8 => 3 | 10 => -12 | _ => 0)), (2143, (fun i => match i with | 1 => 6 | 2 => -6 | 3 => 7 | 4 => 1 | 5 => 4 | 6 => 12 | 7 => -7 | 8 => -1 | 9 => -4 | 10 => -12 | _ => 0)), (2049, (fun i => match i with | 0 => 12 | 1 => -1 | 2 => -1 | 3 => -2 | 4 => -8 | 5 => 2 | 6 => 2 | 7 => -2 | 8 => -8 | 9 => 2 | 10 => 2 | _ => 0)), (8223, (fun i => match i with | 1 => 8 | 2 => -8 | 3 => -1 | 4 => 12 | 5 => 1 | 6 => -5 | 7 => 1 | 8 => -12 | 9 => -1 | 10 => 5 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false false true 11 idx_r3_012_001 idx_r3_012_001_lt [(77, (fun i => match i with | 1 => 6 | 2 => -6 | 3 => 7 | 4 => -10 | 5 => 12 | 6 => -11 | 7 => -7 | 8 => 10 | 9 => -12 | 10 => 11 | _ => 0)), (650, (fun i => match i with | 0 => 8 | 1 => -7 | 2 => -7 | 3 => 5 | 4 => 3 | 6 => -12 | 7 => 5 | 8 => 3 | 10 => -12 | _ => 0)), (2143, (fun i => match i with | 1 => 6 | 2 => -6 | 3 => 7 | 4 => 1 | 5 => 4 | 6 => 12 | 7 => -7 | 8 => -1 | 9 => -4 | 10 => -12 | _ => 0)), (2049, (fun i => match i with | 0 => 12 | 1 => -1 | 2 => -1 | 3 => -2 | 4 => -8 | 5 => 2 | 6 => 2 | 7 => -2 | 8 => -8 | 9 => 2 | 10 => 2 | _ => 0)), (8223, (fun i => match i with | 1 => 8 | 2 => -8 | 3 => -1 | 4 => 12 | 5 => 1 | 6 => -5 | 7 => 1 | 8 => -12 | 9 => -1 | 10 => 5 | _ => 0))] Q_b3_mr_r3_012_001 hQeq_b3_mr_r3_012_001] using h)
    have hs_2 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false true true idx_r3_012_011 [(794, (fun i => match i with | 0 => 2 | 1 => 1 | 2 => -6 | 3 => -2 | 4 => -1 | 5 => 6 | 7 => -4 | 8 => 4 | _ => 0)), (86, (fun i => match i with | 0 => 8 | 1 => -5 | 2 => 3 | 3 => 8 | 4 => -5 | 5 => 3 | 6 => -1 | 7 => -12 | 8 => -12 | 9 => 11 | _ => 0)), (1345, (fun i => match i with | 0 => 10 | 1 => 12 | 2 => 7 | 3 => -10 | 4 => -12 | 5 => -7 | 7 => -2 | 8 => 2 | _ => 0)), (653, (fun i => match i with | 0 => 1 | 1 => 12 | 2 => -3 | 3 => 1 | 4 => 12 | 5 => -3 | 6 => -8 | 7 => -8 | 8 => -8 | 9 => -6 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false true true 10 idx_r3_012_011 idx_r3_012_011_lt [(794, (fun i => match i with | 0 => 2 | 1 => 1 | 2 => -6 | 3 => -2 | 4 => -1 | 5 => 6 | 7 => -4 | 8 => 4 | _ => 0)), (86, (fun i => match i with | 0 => 8 | 1 => -5 | 2 => 3 | 3 => 8 | 4 => -5 | 5 => 3 | 6 => -1 | 7 => -12 | 8 => -12 | 9 => 11 | _ => 0)), (1345, (fun i => match i with | 0 => 10 | 1 => 12 | 2 => 7 | 3 => -10 | 4 => -12 | 5 => -7 | 7 => -2 | 8 => 2 | _ => 0)), (653, (fun i => match i with | 0 => 1 | 1 => 12 | 2 => -3 | 3 => 1 | 4 => 12 | 5 => -3 | 6 => -8 | 7 => -8 | 8 => -8 | 9 => -6 | _ => 0))] Q_b3_mr_r3_012_011 hQeq_b3_mr_r3_012_011] using h)
    have hs_3 := sum_t_q3b_a_tree_nonneg H col' hdeg hQ3b 1 coeff_b3_mr_q3ba01 hnn_b3_mr_q3ba01
    have hs_4 := sum_const_mul_nonneg (c := (62339 : ℤ)) (by norm_num) (sum_t_b3_q0_nonneg H col' 0 1 2 hb3_012' hQ0)
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3) hs_4
  have h_de01a : 0 ≤ ∑ v : Fin 5 → V, c_b3_mr_de01a (maskCG5 H col' v) := by
    dsimp only [c_b3_mr_de01a]
    have hs_0 := sum_t_b3_ts_tree_nonneg H col' 1 2 hb3_012' coeff_b3_mr_b3ts012 hnn_b3_mr_b3ts012
    exact hs_0
  have h_cd00s : 0 ≤ ∑ v : Fin 5 → V, c_b3_mr_cd00s (maskCG5 H col' v) := by
    dsimp only [c_b3_mr_cd00s]
    have hs_0 := (by have h := sum_t_sos_cb_r2_list_nonneg H col' hCaseB 0 0 idx_cb_r2_00 [(20324, (fun i => match i with | 2 => 1 | 3 => -1 | 6 => 1 | 7 => -1 | _ => 0)), (30, (fun i => match i with | 1 => 12 | 2 => -4 | 3 => -4 | 4 => 9 | 5 => -12 | 6 => 4 | 7 => 4 | 8 => -9 | _ => 0)), (12, (fun i => match i with | 0 => 12 | 1 => -11 | 2 => -2 | 3 => -2 | 5 => -11 | 6 => -2 | 7 => -2 | _ => 0)), (123677, (fun i => match i with | 2 => 1 | 3 => -1 | 6 => -1 | 7 => 1 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_cb_r2_mat_eq 0 0 9 idx_cb_r2_00 idx_cb_r2_00_lt [(20324, (fun i => match i with | 2 => 1 | 3 => -1 | 6 => 1 | 7 => -1 | _ => 0)), (30, (fun i => match i with | 1 => 12 | 2 => -4 | 3 => -4 | 4 => 9 | 5 => -12 | 6 => 4 | 7 => 4 | 8 => -9 | _ => 0)), (12, (fun i => match i with | 0 => 12 | 1 => -11 | 2 => -2 | 3 => -2 | 5 => -11 | 6 => -2 | 7 => -2 | _ => 0)), (123677, (fun i => match i with | 2 => 1 | 3 => -1 | 6 => -1 | 7 => 1 | _ => 0))] Q_b3_mr_cb_r2_00 hQeq_b3_mr_cb_r2_00] using h)
    have hs_1 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 0 false idx_deg_r2_00_0 [(21, (fun i => match i with | 1 => 12 | 2 => -1 | 3 => -5 | 4 => 11 | 5 => -12 | 6 => 1 | 7 => 5 | 8 => -11 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num); simpa only [t_sos_deg_r2_mat_eq 0 0 false 9 idx_deg_r2_00_0 idx_deg_r2_00_0_lt [(21, (fun i => match i with | 1 => 12 | 2 => -1 | 3 => -5 | 4 => 11 | 5 => -12 | 6 => 1 | 7 => 5 | 8 => -11 | _ => 0))] Q_b3_mr_deg_r2_00_0 hQeq_b3_mr_deg_r2_00_0] using h)
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (hs_0) hs_1
  have h_cd00a : 0 ≤ ∑ v : Fin 5 → V, c_b3_mr_cd00a (maskCG5 H col' v) := by
    dsimp only [c_b3_mr_cd00a]
    have hs_0 := sum_t_cb_tree_nonneg H col' hCaseB 0 coeff_b3_mr_cb00 hnn_b3_mr_cb00
    exact hs_0
  have h_cd01s : 0 ≤ ∑ v : Fin 5 → V, c_b3_mr_cd01s (maskCG5 H col' v) := by
    dsimp only [c_b3_mr_cd01s]
    have hs_0 := (by have h := sum_t_sos_cb_r2_list_nonneg H col' hCaseB 0 1 idx_cb_r2_01 [(684, (fun i => match i with | 0 => 7 | 1 => -12 | 2 => -7 | 3 => 12 | 5 => -8 | 6 => 8 | _ => 0)), (455, (fun i => match i with | 0 => 1 | 1 => -11 | 2 => 1 | 3 => -11 | 4 => 11 | 5 => 7 | 6 => 7 | 7 => -12 | _ => 0)), (2711, (fun i => match i with | 0 => 12 | 1 => -1 | 2 => -12 | 3 => 1 | 5 => 11 | 6 => -11 | _ => 0)), (3098, (fun i => match i with | 1 => 5 | 3 => 5 | 4 => -11 | 5 => 12 | 6 => 12 | 7 => -6 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_cb_r2_mat_eq 0 1 8 idx_cb_r2_01 idx_cb_r2_01_lt [(684, (fun i => match i with | 0 => 7 | 1 => -12 | 2 => -7 | 3 => 12 | 5 => -8 | 6 => 8 | _ => 0)), (455, (fun i => match i with | 0 => 1 | 1 => -11 | 2 => 1 | 3 => -11 | 4 => 11 | 5 => 7 | 6 => 7 | 7 => -12 | _ => 0)), (2711, (fun i => match i with | 0 => 12 | 1 => -1 | 2 => -12 | 3 => 1 | 5 => 11 | 6 => -11 | _ => 0)), (3098, (fun i => match i with | 1 => 5 | 3 => 5 | 4 => -11 | 5 => 12 | 6 => 12 | 7 => -6 | _ => 0))] Q_b3_mr_cb_r2_01 hQeq_b3_mr_cb_r2_01] using h)
    have hs_1 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 1 false idx_deg_r2_01_0 [(23, (fun i => match i with | 0 => 9 | 1 => 2 | 2 => -5 | 3 => -6 | 4 => -2 | 5 => -12 | 6 => -2 | 7 => 12 | _ => 0)), (1897, (fun i => match i with | 1 => 12 | 2 => -12 | 3 => 5 | 4 => 3 | 5 => 5 | 6 => 2 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_deg_r2_mat_eq 0 1 false 8 idx_deg_r2_01_0 idx_deg_r2_01_0_lt [(23, (fun i => match i with | 0 => 9 | 1 => 2 | 2 => -5 | 3 => -6 | 4 => -2 | 5 => -12 | 6 => -2 | 7 => 12 | _ => 0)), (1897, (fun i => match i with | 1 => 12 | 2 => -12 | 3 => 5 | 4 => 3 | 5 => 5 | 6 => 2 | _ => 0))] Q_b3_mr_deg_r2_01_0 hQeq_b3_mr_deg_r2_01_0] using h)
    have hs_2 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 1 true idx_deg_r2_01_1 [(106, (fun i => match i with | 0 => 4 | 1 => -3 | 2 => -10 | 3 => 12 | 4 => 2 | 6 => 2 | _ => 0)), (262, (fun i => match i with | 0 => 2 | 1 => -1 | 2 => -9 | 3 => -12 | 4 => 11 | 5 => 9 | 6 => 9 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_deg_r2_mat_eq 0 1 true 7 idx_deg_r2_01_1 idx_deg_r2_01_1_lt [(106, (fun i => match i with | 0 => 4 | 1 => -3 | 2 => -10 | 3 => 12 | 4 => 2 | 6 => 2 | _ => 0)), (262, (fun i => match i with | 0 => 2 | 1 => -1 | 2 => -9 | 3 => -12 | 4 => 11 | 5 => 9 | 6 => 9 | _ => 0))] Q_b3_mr_deg_r2_01_1 hQeq_b3_mr_deg_r2_01_1] using h)
    have hs_3 := sum_t_q0_ab_tree_nonneg H col' hCaseB hQ0 1 coeff_b3_mr_q0ab01 hnn_b3_mr_q0ab01
    have hs_4 := sum_t_q3a_ab_tree_nonneg H col' hCaseB hQ3a 1 coeff_b3_mr_q3aab01 hnn_b3_mr_q3aab01
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3) hs_4
  have h_cd01a : 0 ≤ ∑ v : Fin 5 → V, c_b3_mr_cd01a (maskCG5 H col' v) := by
    dsimp only [c_b3_mr_cd01a]
    have hs_0 := sum_t_cb_tree_nonneg H col' hCaseB 1 coeff_b3_mr_cb01 hnn_b3_mr_cb01
    exact hs_0
  simp only [Finset.sum_add_distrib]
  linarith

/- ### Certificate `b3_rainbow_e` (66 terms, max_val = -2507220 < 0) -/
private def Q_b3_rainbow_e_cb_r2_00 (i j : Nat) : ℤ :=
  match i with
  | 0 => 0
  | 1 => match j with | 1 => 24367776 | 2 => -74292000 | 3 => -74292000 | 4 => 3863184 | 5 => -24367776 | 6 => 74292000 | 7 => 74292000 | 8 => -3863184 | _ => 0
  | 2 => match j with | 1 => -74292000 | 2 => 226500000 | 3 => 226500000 | 4 => -11778000 | 5 => 74292000 | 6 => -226500000 | 7 => -226500000 | 8 => 11778000 | _ => 0
  | 3 => match j with | 1 => -74292000 | 2 => 226500000 | 3 => 226500000 | 4 => -11778000 | 5 => 74292000 | 6 => -226500000 | 7 => -226500000 | 8 => 11778000 | _ => 0
  | 4 => match j with | 1 => 3863184 | 2 => -11778000 | 3 => -11778000 | 4 => 612456 | 5 => -3863184 | 6 => 11778000 | 7 => 11778000 | 8 => -612456 | _ => 0
  | 5 => match j with | 1 => -24367776 | 2 => 74292000 | 3 => 74292000 | 4 => -3863184 | 5 => 24367776 | 6 => -74292000 | 7 => -74292000 | 8 => 3863184 | _ => 0
  | 6 => match j with | 1 => 74292000 | 2 => -226500000 | 3 => -226500000 | 4 => 11778000 | 5 => -74292000 | 6 => 226500000 | 7 => 226500000 | 8 => -11778000 | _ => 0
  | 7 => match j with | 1 => 74292000 | 2 => -226500000 | 3 => -226500000 | 4 => 11778000 | 5 => -74292000 | 6 => 226500000 | 7 => 226500000 | 8 => -11778000 | _ => 0
  | 8 => match j with | 1 => -3863184 | 2 => 11778000 | 3 => 11778000 | 4 => -612456 | 5 => 3863184 | 6 => -11778000 | 7 => -11778000 | 8 => 612456 | _ => 0
  | _ => 0
private lemma hQeq_b3_rainbow_e_cb_r2_00 : ∀ i j : Fin 9, evalPairs [(3624, (fun i => match i with | 1 => 82 | 2 => -250 | 3 => -250 | 4 => 13 | 5 => -82 | 6 => 250 | 7 => 250 | 8 => -13 | _ => 0))] i.val j.val = Q_b3_rainbow_e_cb_r2_00 i.val j.val := by decide +kernel
private lemma hQsym_b3_rainbow_e_cb_r2_00 : ∀ i j : Fin 9, Q_b3_rainbow_e_cb_r2_00 i.val j.val = Q_b3_rainbow_e_cb_r2_00 j.val i.val := by decide +kernel
private def Q_b3_rainbow_e_cb_r2_01 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 161870394 | 1 => -33103054 | 2 => -145082386 | 3 => -81118014 | 4 => 115999152 | 5 => 128521814 | 6 => -300183186 | 7 => -54963132 | _ => 0
  | 1 => match j with | 0 => -33103054 | 1 => 394459221 | 2 => -81118014 | 3 => 386948501 | 4 => -793323912 | 5 => 619589625 | 6 => 552529625 | 7 => 374731122 | _ => 0
  | 2 => match j with | 0 => -145082386 | 1 => -81118014 | 2 => 161870394 | 3 => -33103054 | 4 => 115999152 | 5 => -300183186 | 6 => 128521814 | 7 => -54963132 | _ => 0
  | 3 => match j with | 0 => -81118014 | 1 => 386948501 | 2 => -33103054 | 3 => 394459221 | 4 => -793323912 | 5 => 552529625 | 6 => 619589625 | 7 => 374731122 | _ => 0
  | 4 => match j with | 0 => 115999152 | 1 => -793323912 | 2 => 115999152 | 3 => -793323912 | 4 => 1612044912 | 5 => -1192268376 | 6 => -1192268376 | 7 => -760757520 | _ => 0
  | 5 => match j with | 0 => 128521814 | 1 => 619589625 | 2 => -300183186 | 3 => 552529625 | 4 => -1192268376 | 5 => 1182981621 | 6 => 584231621 | 7 => 562255290 | _ => 0
  | 6 => match j with | 0 => -300183186 | 1 => 552529625 | 2 => 128521814 | 3 => 619589625 | 4 => -1192268376 | 5 => 584231621 | 6 => 1182981621 | 7 => 562255290 | _ => 0
  | 7 => match j with | 0 => -54963132 | 1 => 374731122 | 2 => -54963132 | 3 => 374731122 | 4 => -760757520 | 5 => 562255290 | 6 => 562255290 | 7 => 360243012 | _ => 0
  | _ => 0
private lemma hQeq_b3_rainbow_e_cb_r2_01 : ∀ i j : Fin 8, evalPairs [(9, (fun i => match i with | 0 => 62 | 1 => 55 | 2 => 62 | 3 => 55 | 4 => -128 | 5 => -37 | 6 => -37 | 7 => -250 | _ => 0)), (16, (fun i => match i with | 0 => 16 | 1 => -182 | 2 => 16 | 3 => -182 | 4 => 96 | 5 => 250 | 6 => 250 | 7 => -195 | _ => 0)), (4790, (fun i => match i with | 0 => 179 | 1 => 28 | 2 => -179 | 3 => -28 | 5 => 250 | 6 => -250 | _ => 0)), (25788, (fun i => match i with | 0 => 18 | 1 => -123 | 2 => 18 | 3 => -123 | 4 => 250 | 5 => -185 | 6 => -185 | 7 => -118 | _ => 0))] i.val j.val = Q_b3_rainbow_e_cb_r2_01 i.val j.val := by decide +kernel
private lemma hQsym_b3_rainbow_e_cb_r2_01 : ∀ i j : Fin 8, Q_b3_rainbow_e_cb_r2_01 i.val j.val = Q_b3_rainbow_e_cb_r2_01 j.val i.val := by decide +kernel
private def Q_b3_rainbow_e_deg_r2_01_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 1085318 | 1 => 738530 | 2 => -706420 | 3 => -1605500 | 4 => -141284 | 5 => 1470638 | 6 => 680732 | 7 => -1547702 | _ => 0
  | 1 => match j with | 0 => 738530 | 1 => 502550 | 2 => -480700 | 3 => -1092500 | 4 => -96140 | 5 => 1000730 | 6 => 463220 | 7 => -1053170 | _ => 0
  | 2 => match j with | 0 => -706420 | 1 => -480700 | 2 => 459800 | 3 => 1045000 | 4 => 91960 | 5 => -957220 | 6 => -443080 | 7 => 1007380 | _ => 0
  | 3 => match j with | 0 => -1605500 | 1 => -1092500 | 2 => 1045000 | 3 => 2375000 | 4 => 209000 | 5 => -2175500 | 6 => -1007000 | 7 => 2289500 | _ => 0
  | 4 => match j with | 0 => -141284 | 1 => -96140 | 2 => 91960 | 3 => 209000 | 4 => 18392 | 5 => -191444 | 6 => -88616 | 7 => 201476 | _ => 0
  | 5 => match j with | 0 => 1470638 | 1 => 1000730 | 2 => -957220 | 3 => -2175500 | 4 => -191444 | 5 => 1992758 | 6 => 922412 | 7 => -2097182 | _ => 0
  | 6 => match j with | 0 => 680732 | 1 => 463220 | 2 => -443080 | 3 => -1007000 | 4 => -88616 | 5 => 922412 | 6 => 426968 | 7 => -970748 | _ => 0
  | 7 => match j with | 0 => -1547702 | 1 => -1053170 | 2 => 1007380 | 3 => 2289500 | 4 => 201476 | 5 => -2097182 | 6 => -970748 | 7 => 2207078 | _ => 0
  | _ => 0
private lemma hQeq_b3_rainbow_e_deg_r2_01_0 : ∀ i j : Fin 8, evalPairs [(38, (fun i => match i with | 0 => 169 | 1 => 115 | 2 => -110 | 3 => -250 | 4 => -22 | 5 => 229 | 6 => 106 | 7 => -241 | _ => 0))] i.val j.val = Q_b3_rainbow_e_deg_r2_01_0 i.val j.val := by decide +kernel
private lemma hQsym_b3_rainbow_e_deg_r2_01_0 : ∀ i j : Fin 8, Q_b3_rainbow_e_deg_r2_01_0 i.val j.val = Q_b3_rainbow_e_deg_r2_01_0 j.val i.val := by decide +kernel
private def Q_b3_rainbow_e_deg_r2_01_1 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 9727 | 1 => 121469 | 2 => -197148 | 3 => -434040 | 4 => 178609 | 5 => 280968 | 6 => 229450 | _ => 0
  | 1 => match j with | 0 => 121469 | 1 => 2081143 | 2 => -2991156 | 3 => -7655880 | 4 => 3560723 | 5 => 4554696 | 6 => 3323150 | _ => 0
  | 2 => match j with | 0 => -197148 | 1 => -2991156 | 2 => 4492152 | 3 => 10893960 | 4 => -4867716 | 5 => -6675732 | 6 => -5079900 | _ => 0
  | 3 => match j with | 0 => -434040 | 1 => -7655880 | 2 => 10893960 | 3 => 28225800 | 4 => -13240680 | 5 => -16681860 | 6 => -12052500 | _ => 0
  | 4 => match j with | 0 => 178609 | 1 => 3560723 | 2 => -4867716 | 3 => -13240680 | 4 => 6415903 | 5 => 7625256 | 6 => 5292550 | _ => 0
  | 5 => match j with | 0 => 280968 | 1 => 4554696 | 2 => -6675732 | 3 => -16681860 | 4 => 7625256 | 5 => 10054962 | 6 => 7476450 | _ => 0
  | 6 => match j with | 0 => 229450 | 1 => 3323150 | 2 => -5079900 | 3 => -12052500 | 4 => 5292550 | 5 => 7476450 | 6 => 5783950 | _ => 0
  | _ => 0
private lemma hQeq_b3_rainbow_e_deg_r2_01_1 : ∀ i j : Fin 7, evalPairs [(7, (fun i => match i with | 0 => 19 | 1 => -7 | 2 => -156 | 3 => 120 | 4 => -227 | 5 => 96 | 6 => 250 | _ => 0)), (450, (fun i => match i with | 0 => 4 | 1 => 68 | 2 => -98 | 3 => -250 | 4 => 116 | 5 => 149 | 6 => 109 | _ => 0))] i.val j.val = Q_b3_rainbow_e_deg_r2_01_1 i.val j.val := by decide +kernel
private lemma hQsym_b3_rainbow_e_deg_r2_01_1 : ∀ i j : Fin 7, Q_b3_rainbow_e_deg_r2_01_1 i.val j.val = Q_b3_rainbow_e_deg_r2_01_1 j.val i.val := by decide +kernel
private def Q_b3_rainbow_e_r1_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 20436906 | 1 => -25998394 | 2 => 41393158 | 3 => -13461078 | 4 => -44023720 | 5 => -25998394 | 6 => 41393158 | 7 => -13461078 | 8 => -44023720 | 9 => -10474352 | 10 => 20934476 | 11 => 55239304 | 12 => -35611326 | 13 => 70053758 | 14 => 5806586 | 15 => -36004832 | 16 => 5806586 | 17 => -36004832 | 18 => 85682746 | 19 => -10474352 | 20 => 20934476 | 21 => 55239304 | _ => 0
  | 1 => match j with | 0 => -25998394 | 1 => 86276692 | 2 => -69842288 | 3 => -29082216 | 4 => 30460962 | 5 => 79684800 | 6 => -57099932 | 7 => -21908396 | 8 => 34636190 | 9 => -17681640 | 10 => -69618450 | 11 => -1314810 | 12 => 62720766 | 13 => 624886 | 14 => -12901614 | 15 => 11040596 | 16 => -14550518 | 17 => 10224732 | 18 => -50298066 | 19 => -24720312 | 20 => -76118982 | 21 => -13130838 | _ => 0
  | 2 => match j with | 0 => 41393158 | 1 => -69842288 | 2 => 100934705 | 3 => -11019700 | 4 => -80261806 | 5 => -57099932 | 6 => 73479909 | 7 => -26595480 | 8 => -89447618 | 9 => -21534335 | 10 => 46024926 | 11 => 87832385 | 12 => -76430695 | 13 => 124850291 | 14 => 11435392 | 15 => -67080162 | 16 => 15565920 | 17 => -65693302 | 18 => 162399102 | 19 => -7447711 | 20 => 59198638 | 21 => 111827049 | _ => 0
  | 3 => match j with | 0 => -13461078 | 1 => -29082216 | 2 => -11019700 | 3 => 50356020 | 4 => 52135380 | 5 => -21908396 | 6 => -26595480 | 7 => 41374344 | 8 => 47188504 | 9 => 33003774 | 10 => 21826762 | 11 => -98417552 | 12 => 8891910 | 13 => -124785874 | 14 => 83200 | 15 => 54201242 | 16 => 2591904 | 17 => 55105566 | 18 => -107875118 | 19 => 41045150 | 20 => 29308026 | 21 => -84776408 | _ => 0
  | 4 => match j with | 0 => -44023720 | 1 => 30460962 | 2 => -80261806 | 3 => 52135380 | 4 => 108441679 | 5 => 34636190 | 6 => -89447618 | 7 => 47188504 | 8 => 104820515 | 9 => 37390131 | 10 => -25585491 | 11 => -154293944 | 12 => 68591268 | 13 => -195555558 | 14 => -10216527 | 15 => 95077652 | 16 => -9172607 | 17 => 95337408 | 18 => -213752324 | 19 => 41831827 | 20 => -21345611 | 21 => -146531336 | _ => 0
  | 5 => match j with | 0 => -25998394 | 1 => 79684800 | 2 => -57099932 | 3 => -21908396 | 4 => 34636190 | 5 => 86276692 | 6 => -69842288 | 7 => -29082216 | 8 => 30460962 | 9 => -24720312 | 10 => -76118982 | 11 => -13130838 | 12 => 62720766 | 13 => 624886 | 14 => -14550518 | 15 => 10224732 | 16 => -12901614 | 17 => 11040596 | 18 => -50298066 | 19 => -17681640 | 20 => -69618450 | 21 => -1314810 | _ => 0
  | 6 => match j with | 0 => 41393158 | 1 => -57099932 | 2 => 73479909 | 3 => -26595480 | 4 => -89447618 | 5 => -69842288 | 6 => 100934705 | 7 => -11019700 | 8 => -80261806 | 9 => -7447711 | 10 => 59198638 | 11 => 111827049 | 12 => -76430695 | 13 => 124850291 | 14 => 15565920 | 15 => -65693302 | 16 => 11435392 | 17 => -67080162 | 18 => 162399102 | 19 => -21534335 | 20 => 46024926 | 21 => 87832385 | _ => 0
  | 7 => match j with | 0 => -13461078 | 1 => -21908396 | 2 => -26595480 | 3 => 41374344 | 4 => 47188504 | 5 => -29082216 | 6 => -11019700 | 7 => 50356020 | 8 => 52135380 | 9 => 41045150 | 10 => 29308026 | 11 => -84776408 | 12 => 8891910 | 13 => -124785874 | 14 => 2591904 | 15 => 55105566 | 16 => 83200 | 17 => 54201242 | 18 => -107875118 | 19 => 33003774 | 20 => 21826762 | 21 => -98417552 | _ => 0
  | 8 => match j with | 0 => -44023720 | 1 => 34636190 | 2 => -89447618 | 3 => 47188504 | 4 => 104820515 | 5 => 30460962 | 6 => -80261806 | 7 => 52135380 | 8 => 108441679 | 9 => 41831827 | 10 => -21345611 | 11 => -146531336 | 12 => 68591268 | 13 => -195555558 | 14 => -9172607 | 15 => 95337408 | 16 => -10216527 | 17 => 95077652 | 18 => -213752324 | 19 => 37390131 | 20 => -25585491 | 21 => -154293944 | _ => 0
  | 9 => match j with | 0 => -10474352 | 1 => -17681640 | 2 => -21534335 | 3 => 33003774 | 4 => 37390131 | 5 => -24720312 | 6 => -7447711 | 7 => 41045150 | 8 => 41831827 | 9 => 34049910 | 10 => 24864101 | 11 => -67442307 | 12 => 6076223 | 13 => -100802045 | 14 => 2379565 | 15 => 44421326 | 16 => 108189 | 17 => 43692246 | 18 => -86394116 | 19 => 26309182 | 20 => 17680533 | 21 => -80351075 | _ => 0
  | 10 => match j with | 0 => 20934476 | 1 => -69618450 | 2 => 46024926 | 3 => 21826762 | 4 => -25585491 | 5 => -76118982 | 6 => 59198638 | 7 => 29308026 | 8 => -21345611 | 9 => 24864101 | 10 => 67921052 | 11 => 4254273 | 12 => -53002290 | 13 => -11514520 | 14 => 12933343 | 15 => -3971155 | 16 => 10718835 | 17 => -4510713 | 18 => 33152624 | 19 => 17680533 | 20 => 61216254 | 21 => -7725389 | _ => 0
  | 11 => match j with | 0 => 55239304 | 1 => -1314810 | 2 => 87832385 | 3 => -98417552 | 4 => -154293944 | 5 => -13130838 | 6 => 111827049 | 7 => -84776408 | 8 => -146531336 | 9 => -67442307 | 10 => 4254273 | 11 => 244085072 | 12 => -74028729 | 13 => 308608717 | 14 => 9741552 | 15 => -143731165 | 16 => 6188804 | 17 => -145099099 | 18 => 309574624 | 19 => -80351075 | 20 => -7725389 | 21 => 222362946 | _ => 0
  | 12 => match j with | 0 => -35611326 | 1 => 62720766 | 2 => -76430695 | 3 => 8891910 | 4 => 68591268 | 5 => 62720766 | 6 => -76430695 | 7 => 8891910 | 8 => 68591268 | 9 => 6076223 | 10 => -53002290 | 11 => -74028729 | 12 => 69151491 | 13 => -90482295 | 14 => -12626308 | 15 => 50336116 | 16 => -12626308 | 17 => 50336116 | 18 => -128552166 | 19 => 6076223 | 20 => -53002290 | 21 => -74028729 | _ => 0
  | 13 => match j with | 0 => 70053758 | 1 => 624886 | 2 => 124850291 | 3 => -124785874 | 4 => -195555558 | 5 => 624886 | 6 => 124850291 | 7 => -124785874 | 8 => -195555558 | 9 => -100802045 | 10 => -11514520 | 11 => 308608717 | 12 => -90482295 | 13 => 410188545 | 14 => 9150970 | 15 => -190581880 | 16 => 9150970 | 17 => -190581880 | 18 => 405124882 | 19 => -100802045 | 20 => -11514520 | 21 => 308608717 | _ => 0
  | 14 => match j with | 0 => 5806586 | 1 => -12901614 | 2 => 11435392 | 3 => 83200 | 4 => -10216527 | 5 => -14550518 | 6 => 15565920 | 7 => 2591904 | 8 => -9172607 | 9 => 2379565 | 10 => 12933343 | 11 => 9741552 | 12 => -12626308 | 13 => 9150970 | 14 => 3507395 | 15 => -6205368 | 16 => 1850987 | 17 => -5890372 | 18 => 17381310 | 19 => 108189 | 20 => 10718835 | 21 => 6188804 | _ => 0
  | 15 => match j with | 0 => -36004832 | 1 => 11040596 | 2 => -67080162 | 3 => 54201242 | 4 => 95077652 | 5 => 10224732 | 6 => -65693302 | 7 => 55105566 | 8 => 95337408 | 9 => 44421326 | 10 => -3971155 | 11 => -143731165 | 12 => 50336116 | 13 => -190581880 | 14 => -6205368 | 15 => 90328517 | 16 => -5890372 | 17 => 89647187 | 18 => -194964552 | 19 => 43692246 | 20 => -4510713 | 21 => -145099099 | _ => 0
  | 16 => match j with | 0 => 5806586 | 1 => -14550518 | 2 => 15565920 | 3 => 2591904 | 4 => -9172607 | 5 => -12901614 | 6 => 11435392 | 7 => 83200 | 8 => -10216527 | 9 => 108189 | 10 => 10718835 | 11 => 6188804 | 12 => -12626308 | 13 => 9150970 | 14 => 1850987 | 15 => -5890372 | 16 => 3507395 | 17 => -6205368 | 18 => 17381310 | 19 => 2379565 | 20 => 12933343 | 21 => 9741552 | _ => 0
  | 17 => match j with | 0 => -36004832 | 1 => 10224732 | 2 => -65693302 | 3 => 55105566 | 4 => 95337408 | 5 => 11040596 | 6 => -67080162 | 7 => 54201242 | 8 => 95077652 | 9 => 43692246 | 10 => -4510713 | 11 => -145099099 | 12 => 50336116 | 13 => -190581880 | 14 => -5890372 | 15 => 89647187 | 16 => -6205368 | 17 => 90328517 | 18 => -194964552 | 19 => 44421326 | 20 => -3971155 | 21 => -143731165 | _ => 0
  | 18 => match j with | 0 => 85682746 | 1 => -50298066 | 2 => 162399102 | 3 => -107875118 | 4 => -213752324 | 5 => -50298066 | 6 => 162399102 | 7 => -107875118 | 8 => -213752324 | 9 => -86394116 | 10 => 33152624 | 11 => 309574624 | 12 => -128552166 | 13 => 405124882 | 14 => 17381310 | 15 => -194964552 | 16 => 17381310 | 17 => -194964552 | 18 => 432330562 | 19 => -86394116 | 20 => 33152624 | 21 => 309574624 | _ => 0
  | 19 => match j with | 0 => -10474352 | 1 => -24720312 | 2 => -7447711 | 3 => 41045150 | 4 => 41831827 | 5 => -17681640 | 6 => -21534335 | 7 => 33003774 | 8 => 37390131 | 9 => 26309182 | 10 => 17680533 | 11 => -80351075 | 12 => 6076223 | 13 => -100802045 | 14 => 108189 | 15 => 43692246 | 16 => 2379565 | 17 => 44421326 | 18 => -86394116 | 19 => 34049910 | 20 => 24864101 | 21 => -67442307 | _ => 0
  | 20 => match j with | 0 => 20934476 | 1 => -76118982 | 2 => 59198638 | 3 => 29308026 | 4 => -21345611 | 5 => -69618450 | 6 => 46024926 | 7 => 21826762 | 8 => -25585491 | 9 => 17680533 | 10 => 61216254 | 11 => -7725389 | 12 => -53002290 | 13 => -11514520 | 14 => 10718835 | 15 => -4510713 | 16 => 12933343 | 17 => -3971155 | 18 => 33152624 | 19 => 24864101 | 20 => 67921052 | 21 => 4254273 | _ => 0
  | 21 => match j with | 0 => 55239304 | 1 => -13130838 | 2 => 111827049 | 3 => -84776408 | 4 => -146531336 | 5 => -1314810 | 6 => 87832385 | 7 => -98417552 | 8 => -154293944 | 9 => -80351075 | 10 => -7725389 | 11 => 222362946 | 12 => -74028729 | 13 => 308608717 | 14 => 6188804 | 15 => -145099099 | 16 => 9741552 | 17 => -143731165 | 18 => 309574624 | 19 => -67442307 | 20 => 4254273 | 21 => 244085072 | _ => 0
  | _ => 0
private lemma hQeq_b3_rainbow_e_r1_0 : ∀ i j : Fin 22, evalPairs [(4, (fun i => match i with | 1 => 132 | 2 => 190 | 3 => 50 | 4 => 250 | 5 => -132 | 6 => -190 | 7 => -50 | 8 => -250 | 9 => 145 | 10 => 97 | 11 => 115 | 14 => 56 | 15 => 46 | 16 => -56 | 17 => -46 | 19 => -145 | 20 => -97 | 21 => -115 | _ => 0)), (2, (fun i => match i with | 1 => 127 | 2 => 93 | 3 => 215 | 4 => -209 | 5 => -127 | 6 => -93 | 7 => -215 | 8 => 209 | 9 => 48 | 10 => 99 | 11 => 33 | 14 => -34 | 15 => -250 | 16 => 34 | 17 => 250 | 19 => -48 | 20 => -99 | 21 => -33 | _ => 0)), (13, (fun i => match i with | 0 => 38 | 1 => 102 | 2 => 46 | 3 => -124 | 4 => -39 | 5 => 102 | 6 => 46 | 7 => -124 | 8 => -39 | 9 => 43 | 10 => -27 | 11 => -60 | 12 => -250 | 13 => -70 | 14 => 39 | 15 => 42 | 16 => 39 | 17 => 42 | 18 => 14 | 19 => 43 | 20 => -27 | 21 => -60 | _ => 0)), (8, (fun i => match i with | 1 => 93 | 2 => 20 | 3 => 40 | 4 => -42 | 5 => -93 | 6 => -20 | 7 => -40 | 8 => 42 | 9 => -9 | 10 => -39 | 11 => 43 | 14 => -250 | 15 => 146 | 16 => 250 | 17 => -146 | 19 => 9 | 20 => 39 | 21 => -43 | _ => 0)), (2, (fun i => match i with | 0 => 71 | 1 => 65 | 2 => -112 | 3 => -31 | 4 => -163 | 5 => 65 | 6 => -112 | 7 => -31 | 8 => -163 | 9 => 14 | 10 => 173 | 11 => 247 | 12 => -52 | 13 => -200 | 14 => -250 | 15 => 82 | 16 => -250 | 17 => 82 | 18 => -201 | 19 => 14 | 20 => 173 | 21 => 247 | _ => 0)), (7, (fun i => match i with | 0 => 138 | 1 => -34 | 2 => -113 | 3 => 66 | 4 => -74 | 5 => -34 | 6 => -113 | 7 => 66 | 8 => -74 | 9 => 99 | 10 => -108 | 11 => -51 | 12 => 13 | 13 => -85 | 14 => -78 | 15 => 24 | 16 => -78 | 17 => 24 | 18 => 250 | 19 => 99 | 20 => -108 | 21 => -51 | _ => 0)), (217, (fun i => match i with | 1 => 120 | 2 => -250 | 3 => -142 | 4 => -82 | 5 => -120 | 6 => 250 | 7 => 142 | 8 => 82 | 9 => 132 | 10 => 123 | 11 => 223 | 14 => 38 | 15 => 13 | 16 => -38 | 17 => -13 | 19 => -132 | 20 => -123 | 21 => -223 | _ => 0)), (1272, (fun i => match i with | 0 => 59 | 1 => -250 | 2 => 157 | 3 => 111 | 4 => -44 | 5 => -250 | 6 => 157 | 7 => 111 | 8 => -44 | 9 => 92 | 10 => 223 | 11 => -64 | 12 => -165 | 13 => -116 | 14 => 39 | 15 => 21 | 16 => 39 | 17 => 21 | 18 => 39 | 19 => 92 | 20 => 223 | 21 => -64 | _ => 0)), (6878, (fun i => match i with | 0 => 48 | 1 => -22 | 2 => 90 | 3 => -66 | 4 => -123 | 5 => -22 | 6 => 90 | 7 => -66 | 8 => -123 | 9 => -53 | 10 => 13 | 11 => 182 | 12 => -70 | 13 => 239 | 14 => 9 | 15 => -114 | 16 => 9 | 17 => -114 | 18 => 250 | 19 => -53 | 20 => 13 | 21 => 182 | _ => 0))] i.val j.val = Q_b3_rainbow_e_r1_0 i.val j.val := by decide +kernel
private lemma hQsym_b3_rainbow_e_r1_0 : ∀ i j : Fin 22, Q_b3_rainbow_e_r1_0 i.val j.val = Q_b3_rainbow_e_r1_0 j.val i.val := by decide +kernel
private def Q_b3_rainbow_e_r3_000_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => match j with | 2 => 5578125 | 3 => -2106000 | 4 => 1048875 | 5 => -3472125 | 6 => 399750 | 7 => -1448625 | 10 => 1828125 | 11 => -501000 | 12 => 2683875 | 13 => -1327125 | 14 => 1614750 | 15 => -4298625 | _ => 0
  | 3 => match j with | 2 => -2106000 | 3 => 802302 | 4 => -307074 | 5 => 1303698 | 6 => -94542 | 7 => 401616 | 10 => -501000 | 11 => 115362 | 12 => -1006854 | 13 => 385638 | 14 => -614562 | 15 => 1621416 | _ => 0
  | 4 => match j with | 2 => 1048875 | 3 => -307074 | 4 => 1297083 | 5 => -741801 | 6 => 772524 | 7 => -2069607 | 10 => 2683875 | 11 => -1006854 | 12 => 584223 | 13 => -1677021 | 14 => 242784 | 15 => -827007 | _ => 0
  | 5 => match j with | 2 => -3472125 | 3 => 1303698 | 4 => -741801 | 5 => 2168427 | 6 => -305208 | 7 => 1047009 | 10 => -1327125 | 11 => 385638 | 12 => -1677021 | 13 => 941487 | 14 => -1000188 | 15 => 2677209 | _ => 0
  | 6 => match j with | 2 => 399750 | 3 => -94542 | 4 => 772524 | 5 => -305208 | 6 => 470802 | 7 => -1243326 | 10 => 1614750 | 11 => -614562 | 12 => 242784 | 13 => -1000188 | 14 => 77142 | 15 => -319926 | _ => 0
  | 7 => match j with | 2 => -1448625 | 3 => 401616 | 4 => -2069607 | 5 => 1047009 | 6 => -1243326 | 7 => 3312933 | 10 => -4298625 | 11 => 1621416 | 12 => -827007 | 13 => 2677209 | 14 => -319926 | 15 => 1146933 | _ => 0
  | 8 => 0
  | 9 => 0
  | 10 => match j with | 2 => 1828125 | 3 => -501000 | 4 => 2683875 | 5 => -1327125 | 6 => 1614750 | 7 => -4298625 | 10 => 5578125 | 11 => -2106000 | 12 => 1048875 | 13 => -3472125 | 14 => 399750 | 15 => -1448625 | _ => 0
  | 11 => match j with | 2 => -501000 | 3 => 115362 | 4 => -1006854 | 5 => 385638 | 6 => -614562 | 7 => 1621416 | 10 => -2106000 | 11 => 802302 | 12 => -307074 | 13 => 1303698 | 14 => -94542 | 15 => 401616 | _ => 0
  | 12 => match j with | 2 => 2683875 | 3 => -1006854 | 4 => 584223 | 5 => -1677021 | 6 => 242784 | 7 => -827007 | 10 => 1048875 | 11 => -307074 | 12 => 1297083 | 13 => -741801 | 14 => 772524 | 15 => -2069607 | _ => 0
  | 13 => match j with | 2 => -1327125 | 3 => 385638 | 4 => -1677021 | 5 => 941487 | 6 => -1000188 | 7 => 2677209 | 10 => -3472125 | 11 => 1303698 | 12 => -741801 | 13 => 2168427 | 14 => -305208 | 15 => 1047009 | _ => 0
  | 14 => match j with | 2 => 1614750 | 3 => -614562 | 4 => 242784 | 5 => -1000188 | 6 => 77142 | 7 => -319926 | 10 => 399750 | 11 => -94542 | 12 => 772524 | 13 => -305208 | 14 => 470802 | 15 => -1243326 | _ => 0
  | 15 => match j with | 2 => -4298625 | 3 => 1621416 | 4 => -827007 | 5 => 2677209 | 6 => -319926 | 7 => 1146933 | 10 => -1448625 | 11 => 401616 | 12 => -2069607 | 13 => 1047009 | 14 => -1243326 | 15 => 3312933 | _ => 0
  | 16 => 0
  | _ => 0
private lemma hQeq_b3_rainbow_e_r3_000_000 : ∀ i j : Fin 17, evalPairs [(237, (fun i => match i with | 2 => 125 | 3 => -44 | 4 => 63 | 5 => -81 | 6 => 34 | 7 => -97 | 10 => 125 | 11 => -44 | 12 => 63 | 13 => -81 | 14 => 34 | 15 => -97 | _ => 0)), (30, (fun i => match i with | 2 => 250 | 3 => -107 | 4 => -109 | 5 => -143 | 6 => -81 | 7 => 190 | 10 => -250 | 11 => 107 | 12 => 109 | 13 => 143 | 14 => 81 | 15 => -190 | _ => 0))] i.val j.val = Q_b3_rainbow_e_r3_000_000 i.val j.val := by decide +kernel
private lemma hQsym_b3_rainbow_e_r3_000_000 : ∀ i j : Fin 17, Q_b3_rainbow_e_r3_000_000 i.val j.val = Q_b3_rainbow_e_r3_000_000 j.val i.val := by decide +kernel
private def Q_b3_rainbow_e_r3_001_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 1104012 | 1 => -4283838 | 2 => -1267614 | 3 => -7614600 | 4 => -7614600 | 5 => 1429596 | 6 => 29191806 | 7 => -25932126 | 8 => -37055940 | 9 => 28720254 | 10 => -37055940 | 11 => 28720254 | 12 => -3620532 | 13 => 1426830 | _ => 0
  | 1 => match j with | 0 => -4283838 | 1 => 19473987 | 2 => -1815609 | 3 => 30467820 | 4 => 30467820 | 5 => -5393634 | 6 => -90392439 | 7 => 85926099 | 8 => 111409050 | 9 => -97512471 | 10 => 111409050 | 11 => -97512471 | 12 => 9836898 | 13 => -710595 | _ => 0
  | 2 => match j with | 0 => -1267614 | 1 => -1815609 | 2 => 17358681 | 3 => 6567312 | 4 => 6567312 | 5 => -2004060 | 6 => -87547209 | 7 => 64482327 | 8 => 119006994 | 9 => -65870553 | 10 => 119006994 | 11 => -65870553 | 12 => 14103042 | 13 => -13034715 | _ => 0
  | 3 => match j with | 0 => -7614600 | 1 => 30467820 | 2 => 6567312 | 3 => 52817128 | 4 => 52817128 | 5 => -9810612 | 6 => -193950288 | 7 => 174111020 | 8 => 245122216 | 9 => -193589360 | 10 => 245122216 | 11 => -193589360 | 12 => 23610872 | 13 => -8282020 | _ => 0
  | 4 => match j with | 0 => -7614600 | 1 => 30467820 | 2 => 6567312 | 3 => 52817128 | 4 => 52817128 | 5 => -9810612 | 6 => -193950288 | 7 => 174111020 | 8 => 245122216 | 9 => -193589360 | 10 => 245122216 | 11 => -193589360 | 12 => 23610872 | 13 => -8282020 | _ => 0
  | 5 => match j with | 0 => 1429596 | 1 => -5393634 | 2 => -2004060 | 3 => -9810612 | 4 => -9810612 | 5 => 1859466 | 6 => 39032700 | 7 => -34371138 | 8 => -49727484 | 9 => 37940172 | 10 => -49727484 | 11 => 37940172 | 12 => -4915044 | 13 => 2107470 | _ => 0
  | 6 => match j with | 0 => 29191806 | 1 => -90392439 | 2 => -87547209 | 3 => -193950288 | 4 => -193950288 | 5 => 39032700 | 6 => 955436601 | 7 => -803600583 | 8 => -1239581106 | 9 => 871163337 | 10 => -1239581106 | 11 => 871163337 | 12 => -129522978 | 13 => 76445835 | _ => 0
  | 7 => match j with | 0 => -25932126 | 1 => 85926099 | 2 => 64482327 | 3 => 174111020 | 4 => 174111020 | 5 => -34371138 | 6 => -803600583 | 7 => 684865123 | 8 => 1037273210 | 9 => -746398567 | 10 => 1037273210 | 11 => -746398567 | 12 => 106748866 | 13 => -58386515 | _ => 0
  | 8 => match j with | 0 => -37055940 | 1 => 111409050 | 2 => 119006994 | 3 => 245122216 | 4 => 245122216 | 5 => -49727484 | 6 => -1239581106 | 7 => 1037273210 | 8 => 1611379852 | 9 => -1122139250 | 10 => 1611379852 | 11 => -1122139250 | 12 => 169340924 | 13 => -102683290 | _ => 0
  | 9 => match j with | 0 => 28720254 | 1 => -97512471 | 2 => -65870553 | 3 => -193589360 | 4 => -193589360 | 5 => 37940172 | 6 => 871163337 | 7 => -746398567 | 8 => -1122139250 | 9 => 815179993 | 10 => -1122139250 | 11 => 815179993 | 12 => -114758434 | 13 => 60690635 | _ => 0
  | 10 => match j with | 0 => -37055940 | 1 => 111409050 | 2 => 119006994 | 3 => 245122216 | 4 => 245122216 | 5 => -49727484 | 6 => -1239581106 | 7 => 1037273210 | 8 => 1611379852 | 9 => -1122139250 | 10 => 1611379852 | 11 => -1122139250 | 12 => 169340924 | 13 => -102683290 | _ => 0
  | 11 => match j with | 0 => 28720254 | 1 => -97512471 | 2 => -65870553 | 3 => -193589360 | 4 => -193589360 | 5 => 37940172 | 6 => 871163337 | 7 => -746398567 | 8 => -1122139250 | 9 => 815179993 | 10 => -1122139250 | 11 => 815179993 | 12 => -114758434 | 13 => 60690635 | _ => 0
  | 12 => match j with | 0 => -3620532 | 1 => 9836898 | 2 => 14103042 | 3 => 23610872 | 4 => 23610872 | 5 => -4915044 | 6 => -129522978 | 7 => 106748866 | 8 => 169340924 | 9 => -114758434 | 10 => 169340924 | 11 => -114758434 | 12 => 18093580 | 13 => -11806610 | _ => 0
  | 13 => match j with | 0 => 1426830 | 1 => -710595 | 2 => -13034715 | 3 => -8282020 | 4 => -8282020 | 5 => 2107470 | 6 => 76445835 | 7 => -58386515 | 8 => -102683290 | 9 => 60690635 | 10 => -102683290 | 11 => 60690635 | 12 => -11806610 | 13 => 10010875 | _ => 0
  | _ => 0
private lemma hQeq_b3_rainbow_e_r3_001_000 : ∀ i j : Fin 14, evalPairs [(202, (fun i => match i with | 0 => 30 | 1 => -225 | 2 => 222 | 3 => -242 | 4 => -242 | 5 => 33 | 6 => -78 | 7 => -145 | 8 => 226 | 9 => 250 | 10 => 226 | 11 => 250 | 12 => 62 | 13 => -145 | _ => 0)), (25617, (fun i => match i with | 0 => 6 | 1 => -19 | 2 => -17 | 3 => -40 | 4 => -40 | 5 => 8 | 6 => 193 | 7 => -163 | 8 => -250 | 9 => 177 | 10 => -250 | 11 => 177 | 12 => -26 | 13 => 15 | _ => 0))] i.val j.val = Q_b3_rainbow_e_r3_001_000 i.val j.val := by decide +kernel
private lemma hQsym_b3_rainbow_e_r3_001_000 : ∀ i j : Fin 14, Q_b3_rainbow_e_r3_001_000 i.val j.val = Q_b3_rainbow_e_r3_001_000 j.val i.val := by decide +kernel
private def Q_b3_rainbow_e_r3_001_001 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 865614072 | 1 => -334832217 | 2 => -832064187 | 3 => 414202749 | 4 => -394746240 | 5 => -1426150323 | 6 => 939447921 | 7 => -211487946 | 8 => -529993260 | 9 => -395971503 | 10 => -207493851 | 11 => 290114682 | _ => 0
  | 1 => match j with | 0 => -334832217 | 1 => 1675683490 | 2 => -2575394754 | 3 => -2263372183 | 4 => 541024562 | 5 => 235983908 | 6 => 1855924455 | 7 => 1317934433 | 8 => 568436162 | 9 => 1116520773 | 10 => 1009708057 | 11 => 993414982 | _ => 0
  | 2 => match j with | 0 => -832064187 | 1 => -2575394754 | 2 => 7056823301 | 3 => 3637698107 | 4 => -880864737 | 5 => 2289322240 | 6 => -6240174058 | 7 => -1585354618 | 8 => -77556561 | 9 => -1249397067 | 10 => -2271724190 | 11 => -2389559927 | _ => 0
  | 3 => match j with | 0 => 414202749 | 1 => -2263372183 | 2 => 3637698107 | 3 => 3071139402 | 4 => -778803248 | 5 => -215365933 | 6 => -2701937416 | 7 => -1723972893 | 8 => -737072024 | 9 => -1482122286 | 10 => -1447990326 | 11 => -1370196996 | _ => 0
  | 4 => match j with | 0 => -394746240 | 1 => 541024562 | 2 => -880864737 | 3 => -778803248 | 4 => 622058485 | 5 => 362663992 | 6 => 883336059 | 7 => 67735333 | 8 => 273294931 | 9 => 310690770 | 10 => 797198975 | 11 => 171088409 | _ => 0
  | 5 => match j with | 0 => -1426150323 | 1 => 235983908 | 2 => 2289322240 | 3 => -215365933 | 4 => 362663992 | 5 => 2545738464 | 6 => -2469008519 | 7 => 303229499 | 8 => 837189058 | 9 => 524023887 | 10 => -136784675 | 11 => -718737350 | _ => 0
  | 6 => match j with | 0 => 939447921 | 1 => 1855924455 | 2 => -6240174058 | 3 => -2701937416 | 4 => 883336059 | 5 => -2469008519 | 6 => 5890928945 | 7 => 791514896 | 8 => -188467161 | 9 => 699982506 | 10 => 2146585249 | 11 => 1955503429 | _ => 0
  | 7 => match j with | 0 => -211487946 | 1 => 1317934433 | 2 => -1585354618 | 3 => -1723972893 | 4 => 67735333 | 5 => 303229499 | 6 => 791514896 | 7 => 1379040696 | 8 => 479407708 | 9 => 981999489 | 10 => 330313977 | 11 => 788998965 | _ => 0
  | 8 => match j with | 0 => -529993260 | 1 => 568436162 | 2 => -77556561 | 3 => -737072024 | 4 => 273294931 | 5 => 837189058 | 6 => -188467161 | 7 => 479407708 | 8 => 421055380 | 9 => 488365230 | 10 => 262326458 | 11 => 77965733 | _ => 0
  | 9 => match j with | 0 => -395971503 | 1 => 1116520773 | 2 => -1249397067 | 3 => -1482122286 | 4 => 310690770 | 5 => 524023887 | 6 => 699982506 | 7 => 981999489 | 8 => 488365230 | 9 => 822736662 | 10 => 521350164 | 11 => 549005082 | _ => 0
  | 10 => match j with | 0 => -207493851 | 1 => 1009708057 | 2 => -2271724190 | 3 => -1447990326 | 4 => 797198975 | 5 => -136784675 | 6 => 2146585249 | 7 => 330313977 | 8 => 262326458 | 9 => 521350164 | 10 => 1251955488 | 11 => 629659371 | _ => 0
  | 11 => match j with | 0 => 290114682 | 1 => 993414982 | 2 => -2389559927 | 3 => -1370196996 | 4 => 171088409 | 5 => -718737350 | 6 => 1955503429 | 7 => 788998965 | 8 => 77965733 | 9 => 549005082 | 10 => 629659371 | 11 => 890072331 | _ => 0
  | _ => 0
private lemma hQeq_b3_rainbow_e_r3_001_001 : ∀ i j : Fin 12, evalPairs [(33, (fun i => match i with | 0 => 83 | 1 => -140 | 2 => -57 | 3 => -25 | 4 => 199 | 5 => -150 | 6 => -250 | 7 => 28 | 8 => -85 | 9 => 193 | 10 => 178 | 11 => 65 | _ => 0)), (15, (fun i => match i with | 0 => 154 | 1 => 35 | 2 => -250 | 3 => 23 | 4 => 183 | 5 => 165 | 6 => -178 | 7 => -151 | 8 => 111 | 9 => -195 | 10 => -204 | 11 => 151 | _ => 0)), (7209, (fun i => match i with | 0 => 129 | 1 => 59 | 2 => -24 | 3 => -52 | 4 => -227 | 5 => -115 | 6 => -137 | 7 => 250 | 8 => -19 | 9 => 74 | 10 => -233 | 11 => 107 | _ => 0)), (30925, (fun i => match i with | 0 => 150 | 1 => -134 | 2 => -48 | 3 => 170 | 4 => -58 | 5 => -250 | 6 => 120 | 7 => -127 | 8 => -115 | 9 => -126 | 10 => -41 | 11 => -2 | _ => 0)), (111686, (fun i => match i with | 0 => 21 | 1 => 99 | 2 => -250 | 3 => -139 | 4 => 36 | 5 => -68 | 6 => 218 | 7 => 62 | 8 => 9 | 9 => 51 | 10 => 85 | 11 => 85 | _ => 0))] i.val j.val = Q_b3_rainbow_e_r3_001_001 i.val j.val := by decide +kernel
private lemma hQsym_b3_rainbow_e_r3_001_001 : ∀ i j : Fin 12, Q_b3_rainbow_e_r3_001_001 i.val j.val = Q_b3_rainbow_e_r3_001_001 j.val i.val := by decide +kernel
private def Q_b3_rainbow_e_r3_001_011 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 3899964 | 1 => -19528006 | 2 => 37061382 | 3 => -36334956 | 4 => -36334956 | 5 => 26836842 | 6 => -36502456 | 7 => -52146924 | 8 => 58596500 | 9 => 58596500 | 10 => 482852 | _ => 0
  | 1 => match j with | 0 => -19528006 | 1 => 110165989 | 2 => -212799233 | 3 => 210988764 | 4 => 210988764 | 5 => -157857033 | 6 => 211144204 | 7 => 302933776 | 8 => -338463970 | 9 => -338463970 | 10 => -2720778 | _ => 0
  | 2 => match j with | 0 => 37061382 | 1 => -212799233 | 2 => 412039701 | 3 => -409152408 | 4 => -409152408 | 5 => 306642201 | 6 => -409242188 | 7 => -587486772 | 8 => 655889890 | 9 => 655889890 | 10 => 5254666 | _ => 0
  | 3 => match j with | 0 => -36334956 | 1 => 210988764 | 2 => -409152408 | 3 => 406669914 | 4 => 406669914 | 5 => -305106858 | 6 => 406627704 | 7 => 583942926 | 8 => -651622020 | 9 => -651622020 | 10 => -5209428 | _ => 0
  | 4 => match j with | 0 => -36334956 | 1 => 210988764 | 2 => -409152408 | 3 => 406669914 | 4 => 406669914 | 5 => -305106858 | 6 => 406627704 | 7 => 583942926 | 8 => -651622020 | 9 => -651622020 | 10 => -5209428 | _ => 0
  | 5 => match j with | 0 => 26836842 | 1 => -157857033 | 2 => 306642201 | 3 => -305106858 | 4 => -305106858 | 5 => 229183191 | 6 => -304964148 | 7 => -438124602 | 8 => 488640270 | 9 => 488640270 | 10 => 3897126 | _ => 0
  | 6 => match j with | 0 => -36502456 | 1 => 211144204 | 2 => -409242188 | 3 => 406627704 | 4 => 406627704 | 5 => -304964148 | 6 => 406630384 | 7 => 583875256 | 8 => -651652840 | 9 => -651652840 | 10 => -5213448 | _ => 0
  | 7 => match j with | 0 => -52146924 | 1 => 302933776 | 2 => -587486772 | 3 => 583942926 | 4 => 583942926 | 5 => -438124602 | 6 => 583875256 | 7 => 838492794 | 8 => -935657540 | 9 => -935657540 | 10 => -7479572 | _ => 0
  | 8 => match j with | 0 => 58596500 | 1 => -338463970 | 2 => 655889890 | 3 => -651622020 | 4 => -651622020 | 5 => 488640270 | 6 => -651652840 | 7 => -935657540 | 8 => 1044333660 | 9 => 1044333660 | 10 => 8357260 | _ => 0
  | 9 => match j with | 0 => 58596500 | 1 => -338463970 | 2 => 655889890 | 3 => -651622020 | 4 => -651622020 | 5 => 488640270 | 6 => -651652840 | 7 => -935657540 | 8 => 1044333660 | 9 => 1044333660 | 10 => 8357260 | _ => 0
  | 10 => match j with | 0 => 482852 | 1 => -2720778 | 2 => 5254666 | 3 => -5209428 | 4 => -5209428 | 5 => 3897126 | 6 => -5213448 | 7 => -7479572 | 8 => 8357260 | 9 => 8357260 | 10 => 67196 | _ => 0
  | _ => 0
private lemma hQeq_b3_rainbow_e_r3_001_011 : ∀ i j : Fin 11, evalPairs [(10, (fun i => match i with | 0 => 250 | 1 => -232 | 2 => 134 | 3 => 63 | 4 => 63 | 5 => -213 | 6 => -4 | 7 => 101 | 8 => 46 | 9 => 46 | 10 => 6 | _ => 0)), (16709, (fun i => match i with | 0 => 14 | 1 => -81 | 2 => 157 | 3 => -156 | 4 => -156 | 5 => 117 | 6 => -156 | 7 => -224 | 8 => 250 | 9 => 250 | 10 => 2 | _ => 0))] i.val j.val = Q_b3_rainbow_e_r3_001_011 i.val j.val := by decide +kernel
private lemma hQsym_b3_rainbow_e_r3_001_011 : ∀ i j : Fin 11, Q_b3_rainbow_e_r3_001_011 i.val j.val = Q_b3_rainbow_e_r3_001_011 j.val i.val := by decide +kernel
private def Q_b3_rainbow_e_r3_012_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 223600 | 1 => 212700 | 2 => -207850 | 3 => -538100 | 4 => -136100 | 5 => 342650 | 6 => -280350 | 7 => 40600 | 8 => -85600 | 9 => 67650 | 10 => -132150 | 11 => 497500 | _ => 0
  | 1 => match j with | 0 => 212700 | 1 => 111980276 | 2 => 109499792 | 3 => -218682292 | 4 => 27756 | 5 => 112816592 | 6 => 108131504 | 7 => -215894188 | 8 => -228156 | 9 => 111283292 | 10 => 109090904 | 11 => -212679520 | _ => 0
  | 2 => match j with | 0 => -207850 | 1 => 109499792 | 2 => 111106911 | 3 => -213838028 | 4 => 34604 | 5 => 108962361 | 6 => 111933869 | 7 => -215684042 | 8 => 165346 | 9 => 109961411 | 10 => 111317669 | 11 => -217733930 | _ => 0
  | 3 => match j with | 0 => -538100 | 1 => -218682292 | 2 => -213838028 | 3 => 427140357 | 4 => 37924 | 5 => -220307828 | 6 => -211270180 | 7 => 421625973 | 8 => 476276 | 9 => -217303528 | 10 => -213134380 | 11 => 415405545 | _ => 0
  | 4 => match j with | 0 => -136100 | 1 => 27756 | 2 => 34604 | 3 => 37924 | 4 => 101668 | 5 => 34004 | 6 => -76860 | 7 => -46364 | 8 => 34532 | 9 => 49104 | 10 => -69060 | 11 => 8440 | _ => 0
  | 5 => match j with | 0 => 342650 | 1 => 112816592 | 2 => 108962361 | 3 => -220307828 | 4 => 34004 | 5 => 114115311 | 6 => 106846619 | 7 => -215968742 | 8 => -357554 | 9 => 111731861 | 10 => 108336419 | 11 => -210979430 | _ => 0
  | 6 => match j with | 0 => -280350 | 1 => 108131504 | 2 => 111933869 | 3 => -211270180 | 4 => -76860 | 5 => 106846619 | 6 => 114070199 | 7 => -215518270 | 8 => 338310 | 9 => 109193369 | 10 => 112595999 | 11 => -220467550 | _ => 0
  | 7 => match j with | 0 => 40600 | 1 => -215894188 | 2 => -215684042 | 3 => 421625973 | 4 => -46364 | 5 => -215968742 | 6 => -215518270 | 7 => 421422897 | 8 => 4664 | 9 => -215843542 | 10 => -215604070 | 11 => 421123005 | _ => 0
  | 8 => match j with | 0 => -85600 | 1 => -228156 | 2 => 165346 | 3 => 476276 | 4 => 34532 | 5 => -357554 | 6 => 338310 | 7 => 4664 | 8 => 49168 | 9 => -110154 | 10 => 190110 | 11 => -480940 | _ => 0
  | 9 => match j with | 0 => 67650 | 1 => 111283292 | 2 => 109961411 | 3 => -217303528 | 4 => 49104 | 5 => 111731861 | 6 => 109193369 | 7 => -215843542 | 8 => -110154 | 9 => 110918411 | 10 => 109708169 | 11 => -214108930 | _ => 0
  | 10 => match j with | 0 => -132150 | 1 => 109090904 | 2 => 111317669 | 3 => -213134380 | 4 => -69060 | 5 => 108336419 | 6 => 112595999 | 7 => -215604070 | 8 => 190110 | 9 => 109708169 | 10 => 111730199 | 11 => -218517550 | _ => 0
  | 11 => match j with | 0 => 497500 | 1 => -212679520 | 2 => -217733930 | 3 => 415405545 | 4 => 8440 | 5 => -210979430 | 6 => -220467550 | 7 => 421123005 | 8 => -480940 | 9 => -214108930 | 10 => -218517550 | 11 => 427643325 | _ => 0
  | _ => 0
private lemma hQeq_b3_rainbow_e_r3_012_000 : ∀ i j : Fin 12, evalPairs [(3, (fun i => match i with | 0 => 250 | 1 => -28 | 2 => -77 | 3 => -112 | 4 => -184 | 5 => -27 | 6 => 105 | 7 => 82 | 8 => -66 | 9 => -77 | 10 => 105 | 11 => 30 | _ => 0)), (100, (fun i => match i with | 0 => 19 | 1 => 123 | 2 => -79 | 3 => -239 | 4 => 1 | 5 => 191 | 6 => -189 | 7 => -11 | 8 => -19 | 9 => 66 | 10 => -111 | 11 => 250 | _ => 0)), (26969, (fun i => match i with | 1 => 64 | 2 => 64 | 3 => -125 | 5 => 64 | 6 => 64 | 7 => -125 | 9 => 64 | 10 => 64 | 11 => -125 | _ => 0))] i.val j.val = Q_b3_rainbow_e_r3_012_000 i.val j.val := by decide +kernel
private lemma hQsym_b3_rainbow_e_r3_012_000 : ∀ i j : Fin 12, Q_b3_rainbow_e_r3_012_000 i.val j.val = Q_b3_rainbow_e_r3_012_000 j.val i.val := by decide +kernel
private def Q_b3_rainbow_e_r3_012_001 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 362022050 | 1 => 394527660 | 2 => 394527660 | 3 => -165173170 | 4 => -29899240 | 5 => -263998940 | 6 => -375196850 | 7 => -165173170 | 8 => -29899240 | 9 => -263998940 | 10 => -375196850 | _ => 0
  | 1 => match j with | 0 => 394527660 | 1 => 4050763160 | 2 => -3152081596 | 3 => 118544202 | 4 => 2993744690 | 5 => -800031092 | 6 => -960162988 | 7 => -498978390 | 8 => -3075383326 | 9 => 215017636 | 10 => 148627508 | _ => 0
  | 2 => match j with | 0 => 394527660 | 1 => -3152081596 | 2 => 4050763160 | 3 => -498978390 | 4 => -3075383326 | 5 => 215017636 | 6 => 148627508 | 7 => 118544202 | 8 => 2993744690 | 9 => -800031092 | 10 => -960162988 | _ => 0
  | 3 => match j with | 0 => -165173170 | 1 => 118544202 | 2 => -498978390 | 3 => 1943769912 | 4 => 314177454 | 5 => 251426080 | 6 => 1157211622 | 7 => -1781906552 | 8 => -276926234 | 9 => -6993416 | 10 => -819342146 | _ => 0
  | 4 => match j with | 0 => -29899240 | 1 => 2993744690 | 2 => -3075383326 | 3 => 314177454 | 4 => 2793385796 | 5 => 34255118 | 6 => -449552538 | 7 => -276926234 | 8 => -2777088456 | 9 => 8273330 | 10 => 504777930 | _ => 0
  | 5 => match j with | 0 => -263998940 | 1 => -800031092 | 2 => 215017636 | 3 => 251426080 | 4 => 34255118 | 5 => 1124646214 | 6 => 393190722 | 7 => -6993416 | 8 => 8273330 | 9 => -731130230 | 10 => 157327158 | _ => 0
  | 6 => match j with | 0 => -375196850 | 1 => -960162988 | 2 => 148627508 | 3 => 1157211622 | 4 => -449552538 | 5 => 393190722 | 6 => 1064823208 | 7 => -819342146 | 8 => 504777930 | 9 => 157327158 | 10 => -282263588 | _ => 0
  | 7 => match j with | 0 => -165173170 | 1 => -498978390 | 2 => 118544202 | 3 => -1781906552 | 4 => -276926234 | 5 => -6993416 | 6 => -819342146 | 7 => 1943769912 | 8 => 314177454 | 9 => 251426080 | 10 => 1157211622 | _ => 0
  | 8 => match j with | 0 => -29899240 | 1 => -3075383326 | 2 => 2993744690 | 3 => -276926234 | 4 => -2777088456 | 5 => 8273330 | 6 => 504777930 | 7 => 314177454 | 8 => 2793385796 | 9 => 34255118 | 10 => -449552538 | _ => 0
  | 9 => match j with | 0 => -263998940 | 1 => 215017636 | 2 => -800031092 | 3 => -6993416 | 4 => 8273330 | 5 => -731130230 | 6 => 157327158 | 7 => 251426080 | 8 => 34255118 | 9 => 1124646214 | 10 => 393190722 | _ => 0
  | 10 => match j with | 0 => -375196850 | 1 => 148627508 | 2 => -960162988 | 3 => -819342146 | 4 => 504777930 | 5 => 157327158 | 6 => -282263588 | 7 => 1157211622 | 8 => -449552538 | 9 => 393190722 | 10 => 1064823208 | _ => 0
  | _ => 0
private lemma hQeq_b3_rainbow_e_r3_012_001 : ∀ i j : Fin 11, evalPairs [(27, (fun i => match i with | 0 => 250 | 1 => -55 | 2 => -55 | 3 => -19 | 4 => -143 | 5 => 208 | 6 => -66 | 7 => -19 | 8 => -143 | 9 => 208 | 10 => -66 | _ => 0)), (107, (fun i => match i with | 0 => 130 | 1 => -249 | 2 => -249 | 3 => 163 | 4 => 211 | 5 => -64 | 6 => -250 | 7 => 163 | 8 => 211 | 9 => -64 | 10 => -250 | _ => 0)), (13854, (fun i => match i with | 1 => 51 | 2 => -51 | 3 => 24 | 4 => -84 | 5 => -250 | 6 => 20 | 7 => -24 | 8 => 84 | 9 => 250 | 10 => -20 | _ => 0)), (7082, (fun i => match i with | 0 => 225 | 1 => 250 | 2 => 250 | 3 => -105 | 4 => -20 | 5 => -166 | 6 => -233 | 7 => -105 | 8 => -20 | 9 => -166 | 10 => -233 | _ => 0)), (29236, (fun i => match i with | 1 => 3 | 2 => -3 | 3 => -250 | 4 => -7 | 5 => -33 | 6 => -141 | 7 => 250 | 8 => 7 | 9 => 33 | 10 => 141 | _ => 0)), (57042, (fun i => match i with | 1 => 250 | 2 => -250 | 3 => 22 | 4 => 217 | 5 => -23 | 6 => -39 | 7 => -22 | 8 => -217 | 9 => 23 | 10 => 39 | _ => 0))] i.val j.val = Q_b3_rainbow_e_r3_012_001 i.val j.val := by decide +kernel
private lemma hQsym_b3_rainbow_e_r3_012_001 : ∀ i j : Fin 11, Q_b3_rainbow_e_r3_012_001 i.val j.val = Q_b3_rainbow_e_r3_012_001 j.val i.val := by decide +kernel
private def Q_b3_rainbow_e_r3_012_011 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 3523874 | 1 => -2392020 | 2 => 749144 | 3 => 3523874 | 4 => -2392020 | 5 => 749144 | 6 => -4262084 | 7 => 2839470 | 8 => 2839470 | 9 => 175386 | _ => 0
  | 1 => match j with | 0 => -2392020 | 1 => 1934900 | 2 => -1038150 | 3 => -2392020 | 4 => 1934900 | 5 => -1038150 | 6 => 2823270 | 7 => -1185920 | 8 => -1185920 | 9 => -703810 | _ => 0
  | 2 => match j with | 0 => 749144 | 1 => -1038150 | 2 => 1060667 | 3 => 749144 | 4 => -1038150 | 5 => 1060667 | 6 => -787199 | 7 => -658398 | 8 => -658398 | 9 => 1032519 | _ => 0
  | 3 => match j with | 0 => 3523874 | 1 => -2392020 | 2 => 749144 | 3 => 3523874 | 4 => -2392020 | 5 => 749144 | 6 => -4262084 | 7 => 2839470 | 8 => 2839470 | 9 => 175386 | _ => 0
  | 4 => match j with | 0 => -2392020 | 1 => 1934900 | 2 => -1038150 | 3 => -2392020 | 4 => 1934900 | 5 => -1038150 | 6 => 2823270 | 7 => -1185920 | 8 => -1185920 | 9 => -703810 | _ => 0
  | 5 => match j with | 0 => 749144 | 1 => -1038150 | 2 => 1060667 | 3 => 749144 | 4 => -1038150 | 5 => 1060667 | 6 => -787199 | 7 => -658398 | 8 => -658398 | 9 => 1032519 | _ => 0
  | 6 => match j with | 0 => -4262084 | 1 => 2823270 | 2 => -787199 | 3 => -4262084 | 4 => 2823270 | 5 => -787199 | 6 => 5170619 | 7 => -3600750 | 8 => -3600750 | 9 => -80871 | _ => 0
  | 7 => match j with | 0 => 2839470 | 1 => -1185920 | 2 => -658398 | 3 => 2839470 | 4 => -1185920 | 5 => -658398 | 6 => -3600750 | 7 => 4054958 | 8 => 4054958 | 9 => -1252088 | _ => 0
  | 8 => match j with | 0 => 2839470 | 1 => -1185920 | 2 => -658398 | 3 => 2839470 | 4 => -1185920 | 5 => -658398 | 6 => -3600750 | 7 => 4054958 | 8 => 4054958 | 9 => -1252088 | _ => 0
  | 9 => match j with | 0 => 175386 | 1 => -703810 | 2 => 1032519 | 3 => 175386 | 4 => -703810 | 5 => 1032519 | 6 => -80871 | 7 => -1252088 | 8 => -1252088 | 9 => 1107557 | _ => 0
  | _ => 0
private lemma hQeq_b3_rainbow_e_r3_012_011 : ∀ i j : Fin 10, evalPairs [(82, (fun i => match i with | 0 => 205 | 1 => -130 | 2 => 28 | 3 => 205 | 4 => -130 | 5 => 28 | 6 => -250 | 7 => 187 | 8 => 187 | 9 => -7 | _ => 0)), (19, (fun i => match i with | 0 => 64 | 1 => -170 | 2 => 229 | 3 => 64 | 4 => -170 | 5 => 229 | 6 => -49 | 7 => -250 | 8 => -250 | 9 => 241 | _ => 0))] i.val j.val = Q_b3_rainbow_e_r3_012_011 i.val j.val := by decide +kernel
private lemma hQsym_b3_rainbow_e_r3_012_011 : ∀ i j : Fin 10, Q_b3_rainbow_e_r3_012_011 i.val j.val = Q_b3_rainbow_e_r3_012_011 j.val i.val := by decide +kernel
private def coeff_b3_rainbow_e_floor (r3 r4 : Fin 3) : ℤ :=
  (match r3.val with | 0 => (match r4.val with | 0 => 6185146 | 1 => 34724105 | _ => 198068) | 1 => (match r4.val with | 0 => 0 | 1 => 11162096 | _ => 0) | _ => (match r4.val with | 0 => 0 | 1 => 0 | _ => 6236322))
private lemma hnn_b3_rainbow_e_floor : ∀ r3 r4 : Fin 3, 0 ≤ coeff_b3_rainbow_e_floor r3 r4 := by decide +kernel
private def coeff_b3_rainbow_e_cb01 (c2 c3 : Fin 3) (ac ad bc bd cd : Bool) : ℤ :=
  (match c2.val with | 0 => (match c3.val with | 0 => 0 | 1 => (if ac then 0 else (if ad then (if bc then (if bd then 0 else (if cd then 1076918 else 15302840)) else 0) else 0)) | _ => (if ac then 0 else (if ad then (if bc then (if bd then (if cd then 0 else 3581370) else (if cd then 5555178 else 0)) else 0) else 0))) | 1 => 0 | _ => (match c3.val with | 0 => 0 | 1 => 0 | _ => (if ac then (if ad then (if bc then (if bd then (if cd then 0 else 4579141) else 0) else 0) else 0) else (if ad then (if bc then (if bd then 0 else (if cd then 0 else 14476341)) else 0) else 0))))
private lemma hnn_b3_rainbow_e_cb01 : ∀ c2 c3 : Fin 3, ∀ ac ad bc bd cd : Bool, 0 ≤ coeff_b3_rainbow_e_cb01 c2 c3 ac ad bc bd cd := by decide +kernel
private def coeff_b3_rainbow_e_q0ab00 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => 0 | 1 => (if rae then (if rbe then 2068173 else 0) else (if rbe then 66596 else 0)) | _ => 0)
private lemma hnn_b3_rainbow_e_q0ab00 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_b3_rainbow_e_q0ab00 re rae rbe := by decide +kernel
private def coeff_b3_rainbow_e_q0ab01 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => 0 | 1 => 0 | _ => (if rae then 0 else (if rbe then 2289338 else 0)))
private lemma hnn_b3_rainbow_e_q0ab01 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_b3_rainbow_e_q0ab01 re rae rbe := by decide +kernel
private def coeff_b3_rainbow_e_q3aab00 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => (if rae then 0 else (if rbe then 0 else 3820)) | 1 => (if rae then (if rbe then 12175301 else 0) else (if rbe then 0 else 18691)) | _ => 0)
private lemma hnn_b3_rainbow_e_q3aab00 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_b3_rainbow_e_q3aab00 re rae rbe := by decide +kernel
private def coeff_b3_rainbow_e_q3aab01 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => (if rae then 0 else (if rbe then 0 else 154910)) | 1 => 0 | _ => (if rae then (if rbe then 73589401 else 0) else (if rbe then 57681242 else 0)))
private lemma hnn_b3_rainbow_e_q3aab01 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_b3_rainbow_e_q3aab01 re rae rbe := by decide +kernel
private def coeff_b3_rainbow_e_q3ba01 (r2 : Fin 3) (rab rac rbc : Bool) : ℤ :=
  (match r2.val with | 0 => 0 | 1 => 0 | _ => (if rab then 0 else (if rac then (if rbc then 0 else 20964) else (if rbc then 0 else 247973))))
private lemma hnn_b3_rainbow_e_q3ba01 : ∀ r2 : Fin 3, ∀ rab rac rbc : Bool, 0 ≤ coeff_b3_rainbow_e_q3ba01 r2 rab rac rbc := by decide +kernel
private def coeff_b3_rainbow_e_b3ts012 (re : Fin 3) (rae rbe rce : Bool) : ℤ :=
  (match re.val with | 0 => (if rae then 0 else (if rbe then (if rce then 10000000000 else 0) else (if rce then 7779817903 else 0))) | 1 => 0 | _ => 0)
private lemma hnn_b3_rainbow_e_b3ts012 : ∀ re : Fin 3, ∀ rae rbe rce : Bool, 0 ≤ coeff_b3_rainbow_e_b3ts012 re rae rbe rce := by decide +kernel
private def c_b3_rainbow_e_de00s (g : CG5) : ℤ :=
  t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 Q_b3_rainbow_e_r3_000_000 g +
  t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_b3_rainbow_e_r3_001_000 g +
  t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_b3_rainbow_e_r3_001_001 g +
  t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_b3_rainbow_e_r3_001_011 g
private def c_b3_rainbow_e_de00a (_g : CG5) : ℤ := 0
private def c_b3_rainbow_e_de01s (g : CG5) : ℤ :=
  t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_b3_rainbow_e_r3_012_000 g +
  t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_b3_rainbow_e_r3_012_001 g +
  t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_b3_rainbow_e_r3_012_011 g +
  t_q3b_a_tree 1 coeff_b3_rainbow_e_q3ba01 g +
  (14377283 : ℤ) * t_b3_q0 0 1 2 g +
  (35123528 : ℤ) * t_b3_q3a 0 1 2 g
private def c_b3_rainbow_e_de01a (g : CG5) : ℤ :=
  t_b3_ts_tree 1 2 coeff_b3_rainbow_e_b3ts012 g
private def c_b3_rainbow_e_cd00s (g : CG5) : ℤ :=
  t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_b3_rainbow_e_cb_r2_00 g +
  t_q0_ab_tree 0 coeff_b3_rainbow_e_q0ab00 g +
  t_q3a_ab_tree 0 coeff_b3_rainbow_e_q3aab00 g
private def c_b3_rainbow_e_cd00a (_g : CG5) : ℤ := 0
private def c_b3_rainbow_e_cd01s (g : CG5) : ℤ :=
  t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_b3_rainbow_e_cb_r2_01 g +
  t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_b3_rainbow_e_deg_r2_01_0 g +
  t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_b3_rainbow_e_deg_r2_01_1 g +
  t_q0_ab_tree 1 coeff_b3_rainbow_e_q0ab01 g +
  t_q3a_ab_tree 1 coeff_b3_rainbow_e_q3aab01 g
private def c_b3_rainbow_e_cd01a (g : CG5) : ℤ :=
  t_cb_tree 1 coeff_b3_rainbow_e_cb01 g
private lemma c_b3_rainbow_e_de00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_rainbow_e_de00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_rainbow_e_de00s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_b3_rainbow_e_de00s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_rainbow_e_de00a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_rainbow_e_de00a x = 0 := by
  rfl
private lemma c_b3_rainbow_e_de01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_rainbow_e_de01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_rainbow_e_de01s, t_b3_q0, t_b3_q3a, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hb, hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_b3_rainbow_e_de01s, t_b3_q0, t_b3_q3a, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hb, hbn]
private lemma c_b3_rainbow_e_de01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_rainbow_e_de01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_rainbow_e_de01a, t_b3_ts_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_b3_rainbow_e_de01a, t_b3_ts_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_rainbow_e_cd00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_rainbow_e_cd00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_rainbow_e_cd00s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_b3_rainbow_e_cd00s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_rainbow_e_cd00a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_rainbow_e_cd00a x = 0 := by
  rfl
private lemma c_b3_rainbow_e_cd01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_rainbow_e_cd01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_rainbow_e_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_b3_rainbow_e_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_rainbow_e_cd01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_rainbow_e_cd01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_rainbow_e_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_b3_rainbow_e_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_rainbow_e_de00s_sym (x : CG5) : c_b3_rainbow_e_de00s (swap34CG5 x) = c_b3_rainbow_e_de00s x := by
  dsimp only [c_b3_rainbow_e_de00s]
  have hs_0 : t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 Q_b3_rainbow_e_r3_000_000 (swap34CG5 x) = t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 Q_b3_rainbow_e_r3_000_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_rainbow_e_r3_000_000 ⟨_, idx_r3_000_000_lt _ _ _ _⟩ ⟨_, idx_r3_000_000_lt _ _ _ _⟩
    · rfl
  have hs_1 : t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_b3_rainbow_e_r3_001_000 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_b3_rainbow_e_r3_001_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_rainbow_e_r3_001_000 ⟨_, idx_r3_001_000_lt _ _ _ _⟩ ⟨_, idx_r3_001_000_lt _ _ _ _⟩
    · rfl
  have hs_2 : t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_b3_rainbow_e_r3_001_001 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_b3_rainbow_e_r3_001_001 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_rainbow_e_r3_001_001 ⟨_, idx_r3_001_001_lt _ _ _ _⟩ ⟨_, idx_r3_001_001_lt _ _ _ _⟩
    · rfl
  have hs_3 : t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_b3_rainbow_e_r3_001_011 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_b3_rainbow_e_r3_001_011 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_rainbow_e_r3_001_011 ⟨_, idx_r3_001_011_lt _ _ _ _⟩ ⟨_, idx_r3_001_011_lt _ _ _ _⟩
    · rfl
  rw [hs_0, hs_1, hs_2, hs_3]
private lemma c_b3_rainbow_e_de01s_sym (x : CG5) : c_b3_rainbow_e_de01s (swap34CG5 x) = c_b3_rainbow_e_de01s x := by
  dsimp only [c_b3_rainbow_e_de01s]
  have hs_0 : t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_b3_rainbow_e_r3_012_000 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_b3_rainbow_e_r3_012_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_rainbow_e_r3_012_000 ⟨_, idx_r3_012_000_lt _ _ _ _⟩ ⟨_, idx_r3_012_000_lt _ _ _ _⟩
    · rfl
  have hs_1 : t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_b3_rainbow_e_r3_012_001 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_b3_rainbow_e_r3_012_001 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_rainbow_e_r3_012_001 ⟨_, idx_r3_012_001_lt _ _ _ _⟩ ⟨_, idx_r3_012_001_lt _ _ _ _⟩
    · rfl
  have hs_2 : t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_b3_rainbow_e_r3_012_011 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_b3_rainbow_e_r3_012_011 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_rainbow_e_r3_012_011 ⟨_, idx_r3_012_011_lt _ _ _ _⟩ ⟨_, idx_r3_012_011_lt _ _ _ _⟩
    · rfl
  have hs_3 : t_q3b_a_tree 1 coeff_b3_rainbow_e_q3ba01 (swap34CG5 x) = t_q3b_a_tree 1 coeff_b3_rainbow_e_q3ba01 x := by
    dsimp only [t_q3b_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3b_kern_comm _ _ _)
  have hs_4 : (14377283 : ℤ) * t_b3_q0 0 1 2 (swap34CG5 x) = (14377283 : ℤ) * t_b3_q0 0 1 2 x := by
    dsimp only [t_b3_q0, swap34CG5]; congr 1; split_ifs <;> first | rfl | exact q0_kern_comm _ _ _
  have hs_5 : (35123528 : ℤ) * t_b3_q3a 0 1 2 (swap34CG5 x) = (35123528 : ℤ) * t_b3_q3a 0 1 2 x := by
    dsimp only [t_b3_q3a, swap34CG5]; congr 1; split_ifs <;> first | rfl | exact q3a_kern_comm _ _ _
  rw [hs_0, hs_1, hs_2, hs_3, hs_4, hs_5]
private lemma c_b3_rainbow_e_cd00s_sym (x : CG5) : c_b3_rainbow_e_cd00s (swap23CG5 x) = c_b3_rainbow_e_cd00s x := by
  dsimp only [c_b3_rainbow_e_cd00s]
  have hs_0 : t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_b3_rainbow_e_cb_r2_00 (swap23CG5 x) = t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_b3_rainbow_e_cb_r2_00 x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_rainbow_e_cb_r2_00 ⟨_, idx_cb_r2_00_lt _ _ _⟩ ⟨_, idx_cb_r2_00_lt _ _ _⟩)
  have hs_1 : t_q0_ab_tree 0 coeff_b3_rainbow_e_q0ab00 (swap23CG5 x) = t_q0_ab_tree 0 coeff_b3_rainbow_e_q0ab00 x := by
    dsimp only [t_q0_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q0_kern_comm _ _ _)
  have hs_2 : t_q3a_ab_tree 0 coeff_b3_rainbow_e_q3aab00 (swap23CG5 x) = t_q3a_ab_tree 0 coeff_b3_rainbow_e_q3aab00 x := by
    dsimp only [t_q3a_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2]
private lemma c_b3_rainbow_e_cd01s_sym (x : CG5) : c_b3_rainbow_e_cd01s (swap23CG5 x) = c_b3_rainbow_e_cd01s x := by
  dsimp only [c_b3_rainbow_e_cd01s]
  have hs_0 : t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_b3_rainbow_e_cb_r2_01 (swap23CG5 x) = t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_b3_rainbow_e_cb_r2_01 x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_rainbow_e_cb_r2_01 ⟨_, idx_cb_r2_01_lt _ _ _⟩ ⟨_, idx_cb_r2_01_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_b3_rainbow_e_deg_r2_01_0 (swap23CG5 x) = t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_b3_rainbow_e_deg_r2_01_0 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_rainbow_e_deg_r2_01_0 ⟨_, idx_deg_r2_01_0_lt _ _ _⟩ ⟨_, idx_deg_r2_01_0_lt _ _ _⟩)
  have hs_2 : t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_b3_rainbow_e_deg_r2_01_1 (swap23CG5 x) = t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_b3_rainbow_e_deg_r2_01_1 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_rainbow_e_deg_r2_01_1 ⟨_, idx_deg_r2_01_1_lt _ _ _⟩ ⟨_, idx_deg_r2_01_1_lt _ _ _⟩)
  have hs_3 : t_q0_ab_tree 1 coeff_b3_rainbow_e_q0ab01 (swap23CG5 x) = t_q0_ab_tree 1 coeff_b3_rainbow_e_q0ab01 x := by
    dsimp only [t_q0_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q0_kern_comm _ _ _)
  have hs_4 : t_q3a_ab_tree 1 coeff_b3_rainbow_e_q3aab01 (swap23CG5 x) = t_q3a_ab_tree 1 coeff_b3_rainbow_e_q3aab01 x := by
    dsimp only [t_q3a_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3, hs_4]
private def cert_b3_rainbow_e (g : CG5) : ℤ :=
  (6218 : ℤ) * t_e_ge 247 2000 g + (0 : ℤ) + t_sos_r1_0_mat Q_b3_rainbow_e_r1_0 g + t_floor_tree coeff_b3_rainbow_e_floor g + ((c_b3_rainbow_e_de00s g + c_b3_rainbow_e_de00a g) + (c_b3_rainbow_e_de01s g + c_b3_rainbow_e_de01a g)) + ((c_b3_rainbow_e_cd00s g + c_b3_rainbow_e_cd00a g) + (c_b3_rainbow_e_cd01s g + c_b3_rainbow_e_cd01a g))
private def symFast_b3_rainbow_e (g : CG5) : ℤ :=
  (6218 : ℤ) * (72 * eCount g * 2000 - 1440 * 247) + (0 : ℤ) + sum_r1_fast Q_b3_rainbow_e_r1_0 g + sum_floor_fast coeff_b3_rainbow_e_floor g + sum_de_fast c_b3_rainbow_e_de00s c_b3_rainbow_e_de00a c_b3_rainbow_e_de01s c_b3_rainbow_e_de01a g + sum_cd_fast c_b3_rainbow_e_cd00s c_b3_rainbow_e_cd00a c_b3_rainbow_e_cd01s c_b3_rainbow_e_cd01a g
private lemma symEval720_cert_b3_rainbow_e_eq (g : CG5) : symEval720 cert_b3_rainbow_e g = symFast_b3_rainbow_e g := by
  unfold cert_b3_rainbow_e symFast_b3_rainbow_e
  rw [symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_const_mul, symEval720_zero]
  rw [symEval720_t_e_ge 247 2000 g, symEval720_r1_mat Q_b3_rainbow_e_r1_0 hQsym_b3_rainbow_e_r1_0 g, symEval720_floor_tree coeff_b3_rainbow_e_floor g, symEval720_de_fast c_b3_rainbow_e_de00s c_b3_rainbow_e_de00a c_b3_rainbow_e_de01s c_b3_rainbow_e_de01a c_b3_rainbow_e_de00s_zero c_b3_rainbow_e_de00a_zero c_b3_rainbow_e_de01s_zero c_b3_rainbow_e_de01a_zero c_b3_rainbow_e_de00s_sym c_b3_rainbow_e_de01s_sym g, symEval720_cd_fast c_b3_rainbow_e_cd00s c_b3_rainbow_e_cd00a c_b3_rainbow_e_cd01s c_b3_rainbow_e_cd01a c_b3_rainbow_e_cd00s_zero c_b3_rainbow_e_cd00a_zero c_b3_rainbow_e_cd01s_zero c_b3_rainbow_e_cd01a_zero c_b3_rainbow_e_cd00s_sym c_b3_rainbow_e_cd01s_sym g]
private lemma cert_b3_rainbow_e_neg_0 : ∀ i : Fin 10, symFast_b3_rainbow_e (canon71 i.val) < 0 := by decide +kernel
private lemma cert_b3_rainbow_e_neg_1 : ∀ i : Fin 10, symFast_b3_rainbow_e (canon71 (10 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_rainbow_e_neg_2 : ∀ i : Fin 10, symFast_b3_rainbow_e (canon71 (20 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_rainbow_e_neg_3 : ∀ i : Fin 10, symFast_b3_rainbow_e (canon71 (30 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_rainbow_e_neg_4 : ∀ i : Fin 10, symFast_b3_rainbow_e (canon71 (40 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_rainbow_e_neg_5 : ∀ i : Fin 10, symFast_b3_rainbow_e (canon71 (50 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_rainbow_e_neg_6 : ∀ i : Fin 11, symFast_b3_rainbow_e (canon71 (60 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_rainbow_e_neg : ∀ k : Fin 71, symEval720 cert_b3_rainbow_e (canon71 k.val) < 0 := by
  have h := fin71_of_chunks (fun n => symFast_b3_rainbow_e (canon71 n) < 0) cert_b3_rainbow_e_neg_0 cert_b3_rainbow_e_neg_1 cert_b3_rainbow_e_neg_2 cert_b3_rainbow_e_neg_3 cert_b3_rainbow_e_neg_4 cert_b3_rainbow_e_neg_5 cert_b3_rainbow_e_neg_6
  intro k; rw [symEval720_cert_b3_rainbow_e_eq]; exact h k

private lemma caseB_3col_no_rainbow_edge_lt_247_2000 {V : Type} [Fintype V] (H : SimpleGraph V)
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hpair : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col v = i} : Set V).ncard) *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ))
    (hno_rain : ∀ a b c : V, col a ≠ col b → col a ≠ col c → col b ≠ col c →
      ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V) :
    2000 * H.edgeSet.ncard < 247 * Fintype.card V ^ 2 := by
  classical
  by_contra hge; push Not at hge
  have he_ge : (247 : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ (2000 : ℤ) * (H.edgeSet.ncard : ℤ) := by exact_mod_cast hge
  refine flag5_3col_refute H hTF hn col hcol cert_b3_rainbow_e cert_b3_rainbow_e_neg (fun π => ?_)
  set col' : V → Fin 3 := π ∘ col
  have hcol' : ∀ u v : V, H.Adj u v → col' u ≠ col' v := fun u v h heq => hcol u v h (π.injective heq)
  have hpair' : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col' v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col' v = i} : Set V).ncard) *
          (H.induce ({v : V | col' v = i} ∪ {v : V | col' v = j})).edgeSet.ncard := by
    intro i j hij
    have hset : ∀ k : Fin 3, {v : V | col' v = k} = {v : V | col v = π.symm k} := fun k => by
      ext v; simp only [col', Function.comp_apply, Set.mem_ofPred_eq, ← Equiv.eq_symm_apply]
    rw [hset i, hset j]
    exact hpair (π.symm i) (π.symm j) (fun heq => hij (π.symm.injective heq))
  have hb3_012' : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col' a = 0 → col' b = 1 → col' c = 2 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V := by
    intro a b c hab hac hbc ha hb hc
    have hne_ab : col a ≠ col b := fun h => by have : col' a = col' b := congrArg π h; rw [ha, hb] at this; exact absurd this (by decide)
    have hne_ac : col a ≠ col c := fun h => by have : col' a = col' c := congrArg π h; rw [ha, hc] at this; exact absurd this (by decide)
    have hne_bc : col b ≠ col c := fun h => by have : col' b = col' c := congrArg π h; rw [hb, hc] at this; exact absurd this (by decide)
    exact hno_rain a b c hne_ab hne_ac hne_bc hab hac hbc
  dsimp only [cert_b3_rainbow_e]
  have h_e : 0 ≤ ∑ v : Fin 5 → V, (6218 : ℤ) * t_e_ge 247 2000 (maskCG5 H col' v) := by
    exact sum_const_mul_nonneg (c := (6218 : ℤ)) (by norm_num) (sum_t_e_ge_nonneg H col' 247 2000 he_ge)
  have h_u2 : 0 ≤ ∑ v : Fin 5 → V, (0 : ℤ) := by
    exact sum_zero_nonneg
  have h_r1 : 0 ≤ ∑ v : Fin 5 → V, t_sos_r1_0_mat Q_b3_rainbow_e_r1_0 (maskCG5 H col' v) := by
    have h := sum_t_sos_r1_0_list_nonneg H col' [(4, (fun i => match i with | 1 => 132 | 2 => 190 | 3 => 50 | 4 => 250 | 5 => -132 | 6 => -190 | 7 => -50 | 8 => -250 | 9 => 145 | 10 => 97 | 11 => 115 | 14 => 56 | 15 => 46 | 16 => -56 | 17 => -46 | 19 => -145 | 20 => -97 | 21 => -115 | _ => 0)), (2, (fun i => match i with | 1 => 127 | 2 => 93 | 3 => 215 | 4 => -209 | 5 => -127 | 6 => -93 | 7 => -215 | 8 => 209 | 9 => 48 | 10 => 99 | 11 => 33 | 14 => -34 | 15 => -250 | 16 => 34 | 17 => 250 | 19 => -48 | 20 => -99 | 21 => -33 | _ => 0)), (13, (fun i => match i with | 0 => 38 | 1 => 102 | 2 => 46 | 3 => -124 | 4 => -39 | 5 => 102 | 6 => 46 | 7 => -124 | 8 => -39 | 9 => 43 | 10 => -27 | 11 => -60 | 12 => -250 | 13 => -70 | 14 => 39 | 15 => 42 | 16 => 39 | 17 => 42 | 18 => 14 | 19 => 43 | 20 => -27 | 21 => -60 | _ => 0)), (8, (fun i => match i with | 1 => 93 | 2 => 20 | 3 => 40 | 4 => -42 | 5 => -93 | 6 => -20 | 7 => -40 | 8 => 42 | 9 => -9 | 10 => -39 | 11 => 43 | 14 => -250 | 15 => 146 | 16 => 250 | 17 => -146 | 19 => 9 | 20 => 39 | 21 => -43 | _ => 0)), (2, (fun i => match i with | 0 => 71 | 1 => 65 | 2 => -112 | 3 => -31 | 4 => -163 | 5 => 65 | 6 => -112 | 7 => -31 | 8 => -163 | 9 => 14 | 10 => 173 | 11 => 247 | 12 => -52 | 13 => -200 | 14 => -250 | 15 => 82 | 16 => -250 | 17 => 82 | 18 => -201 | 19 => 14 | 20 => 173 | 21 => 247 | _ => 0)), (7, (fun i => match i with | 0 => 138 | 1 => -34 | 2 => -113 | 3 => 66 | 4 => -74 | 5 => -34 | 6 => -113 | 7 => 66 | 8 => -74 | 9 => 99 | 10 => -108 | 11 => -51 | 12 => 13 | 13 => -85 | 14 => -78 | 15 => 24 | 16 => -78 | 17 => 24 | 18 => 250 | 19 => 99 | 20 => -108 | 21 => -51 | _ => 0)), (217, (fun i => match i with | 1 => 120 | 2 => -250 | 3 => -142 | 4 => -82 | 5 => -120 | 6 => 250 | 7 => 142 | 8 => 82 | 9 => 132 | 10 => 123 | 11 => 223 | 14 => 38 | 15 => 13 | 16 => -38 | 17 => -13 | 19 => -132 | 20 => -123 | 21 => -223 | _ => 0)), (1272, (fun i => match i with | 0 => 59 | 1 => -250 | 2 => 157 | 3 => 111 | 4 => -44 | 5 => -250 | 6 => 157 | 7 => 111 | 8 => -44 | 9 => 92 | 10 => 223 | 11 => -64 | 12 => -165 | 13 => -116 | 14 => 39 | 15 => 21 | 16 => 39 | 17 => 21 | 18 => 39 | 19 => 92 | 20 => 223 | 21 => -64 | _ => 0)), (6878, (fun i => match i with | 0 => 48 | 1 => -22 | 2 => 90 | 3 => -66 | 4 => -123 | 5 => -22 | 6 => 90 | 7 => -66 | 8 => -123 | 9 => -53 | 10 => 13 | 11 => 182 | 12 => -70 | 13 => 239 | 14 => 9 | 15 => -114 | 16 => 9 | 17 => -114 | 18 => 250 | 19 => -53 | 20 => 13 | 21 => 182 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    simpa only [t_sos_r1_0_mat_eq [(4, (fun i => match i with | 1 => 132 | 2 => 190 | 3 => 50 | 4 => 250 | 5 => -132 | 6 => -190 | 7 => -50 | 8 => -250 | 9 => 145 | 10 => 97 | 11 => 115 | 14 => 56 | 15 => 46 | 16 => -56 | 17 => -46 | 19 => -145 | 20 => -97 | 21 => -115 | _ => 0)), (2, (fun i => match i with | 1 => 127 | 2 => 93 | 3 => 215 | 4 => -209 | 5 => -127 | 6 => -93 | 7 => -215 | 8 => 209 | 9 => 48 | 10 => 99 | 11 => 33 | 14 => -34 | 15 => -250 | 16 => 34 | 17 => 250 | 19 => -48 | 20 => -99 | 21 => -33 | _ => 0)), (13, (fun i => match i with | 0 => 38 | 1 => 102 | 2 => 46 | 3 => -124 | 4 => -39 | 5 => 102 | 6 => 46 | 7 => -124 | 8 => -39 | 9 => 43 | 10 => -27 | 11 => -60 | 12 => -250 | 13 => -70 | 14 => 39 | 15 => 42 | 16 => 39 | 17 => 42 | 18 => 14 | 19 => 43 | 20 => -27 | 21 => -60 | _ => 0)), (8, (fun i => match i with | 1 => 93 | 2 => 20 | 3 => 40 | 4 => -42 | 5 => -93 | 6 => -20 | 7 => -40 | 8 => 42 | 9 => -9 | 10 => -39 | 11 => 43 | 14 => -250 | 15 => 146 | 16 => 250 | 17 => -146 | 19 => 9 | 20 => 39 | 21 => -43 | _ => 0)), (2, (fun i => match i with | 0 => 71 | 1 => 65 | 2 => -112 | 3 => -31 | 4 => -163 | 5 => 65 | 6 => -112 | 7 => -31 | 8 => -163 | 9 => 14 | 10 => 173 | 11 => 247 | 12 => -52 | 13 => -200 | 14 => -250 | 15 => 82 | 16 => -250 | 17 => 82 | 18 => -201 | 19 => 14 | 20 => 173 | 21 => 247 | _ => 0)), (7, (fun i => match i with | 0 => 138 | 1 => -34 | 2 => -113 | 3 => 66 | 4 => -74 | 5 => -34 | 6 => -113 | 7 => 66 | 8 => -74 | 9 => 99 | 10 => -108 | 11 => -51 | 12 => 13 | 13 => -85 | 14 => -78 | 15 => 24 | 16 => -78 | 17 => 24 | 18 => 250 | 19 => 99 | 20 => -108 | 21 => -51 | _ => 0)), (217, (fun i => match i with | 1 => 120 | 2 => -250 | 3 => -142 | 4 => -82 | 5 => -120 | 6 => 250 | 7 => 142 | 8 => 82 | 9 => 132 | 10 => 123 | 11 => 223 | 14 => 38 | 15 => 13 | 16 => -38 | 17 => -13 | 19 => -132 | 20 => -123 | 21 => -223 | _ => 0)), (1272, (fun i => match i with | 0 => 59 | 1 => -250 | 2 => 157 | 3 => 111 | 4 => -44 | 5 => -250 | 6 => 157 | 7 => 111 | 8 => -44 | 9 => 92 | 10 => 223 | 11 => -64 | 12 => -165 | 13 => -116 | 14 => 39 | 15 => 21 | 16 => 39 | 17 => 21 | 18 => 39 | 19 => 92 | 20 => 223 | 21 => -64 | _ => 0)), (6878, (fun i => match i with | 0 => 48 | 1 => -22 | 2 => 90 | 3 => -66 | 4 => -123 | 5 => -22 | 6 => 90 | 7 => -66 | 8 => -123 | 9 => -53 | 10 => 13 | 11 => 182 | 12 => -70 | 13 => 239 | 14 => 9 | 15 => -114 | 16 => 9 | 17 => -114 | 18 => 250 | 19 => -53 | 20 => 13 | 21 => 182 | _ => 0))] Q_b3_rainbow_e_r1_0 hQeq_b3_rainbow_e_r1_0] using h
  have h_fl : 0 ≤ ∑ v : Fin 5 → V, t_floor_tree coeff_b3_rainbow_e_floor (maskCG5 H col' v) := by
    exact sum_t_floor_tree_nonneg H col' hcol' hpair' hα coeff_b3_rainbow_e_floor hnn_b3_rainbow_e_floor
  have h_de00s : 0 ≤ ∑ v : Fin 5 → V, c_b3_rainbow_e_de00s (maskCG5 H col' v) := by
    dsimp only [c_b3_rainbow_e_de00s]
    have hs_0 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 0 false false false idx_r3_000_000 [(237, (fun i => match i with | 2 => 125 | 3 => -44 | 4 => 63 | 5 => -81 | 6 => 34 | 7 => -97 | 10 => 125 | 11 => -44 | 12 => 63 | 13 => -81 | 14 => 34 | 15 => -97 | _ => 0)), (30, (fun i => match i with | 2 => 250 | 3 => -107 | 4 => -109 | 5 => -143 | 6 => -81 | 7 => 190 | 10 => -250 | 11 => 107 | 12 => 109 | 13 => 143 | 14 => 81 | 15 => -190 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 0 false false false 17 idx_r3_000_000 idx_r3_000_000_lt [(237, (fun i => match i with | 2 => 125 | 3 => -44 | 4 => 63 | 5 => -81 | 6 => 34 | 7 => -97 | 10 => 125 | 11 => -44 | 12 => 63 | 13 => -81 | 14 => 34 | 15 => -97 | _ => 0)), (30, (fun i => match i with | 2 => 250 | 3 => -107 | 4 => -109 | 5 => -143 | 6 => -81 | 7 => 190 | 10 => -250 | 11 => 107 | 12 => 109 | 13 => 143 | 14 => 81 | 15 => -190 | _ => 0))] Q_b3_rainbow_e_r3_000_000 hQeq_b3_rainbow_e_r3_000_000] using h)
    have hs_1 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false false false idx_r3_001_000 [(202, (fun i => match i with | 0 => 30 | 1 => -225 | 2 => 222 | 3 => -242 | 4 => -242 | 5 => 33 | 6 => -78 | 7 => -145 | 8 => 226 | 9 => 250 | 10 => 226 | 11 => 250 | 12 => 62 | 13 => -145 | _ => 0)), (25617, (fun i => match i with | 0 => 6 | 1 => -19 | 2 => -17 | 3 => -40 | 4 => -40 | 5 => 8 | 6 => 193 | 7 => -163 | 8 => -250 | 9 => 177 | 10 => -250 | 11 => 177 | 12 => -26 | 13 => 15 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false false false 14 idx_r3_001_000 idx_r3_001_000_lt [(202, (fun i => match i with | 0 => 30 | 1 => -225 | 2 => 222 | 3 => -242 | 4 => -242 | 5 => 33 | 6 => -78 | 7 => -145 | 8 => 226 | 9 => 250 | 10 => 226 | 11 => 250 | 12 => 62 | 13 => -145 | _ => 0)), (25617, (fun i => match i with | 0 => 6 | 1 => -19 | 2 => -17 | 3 => -40 | 4 => -40 | 5 => 8 | 6 => 193 | 7 => -163 | 8 => -250 | 9 => 177 | 10 => -250 | 11 => 177 | 12 => -26 | 13 => 15 | _ => 0))] Q_b3_rainbow_e_r3_001_000 hQeq_b3_rainbow_e_r3_001_000] using h)
    have hs_2 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false false true idx_r3_001_001 [(33, (fun i => match i with | 0 => 83 | 1 => -140 | 2 => -57 | 3 => -25 | 4 => 199 | 5 => -150 | 6 => -250 | 7 => 28 | 8 => -85 | 9 => 193 | 10 => 178 | 11 => 65 | _ => 0)), (15, (fun i => match i with | 0 => 154 | 1 => 35 | 2 => -250 | 3 => 23 | 4 => 183 | 5 => 165 | 6 => -178 | 7 => -151 | 8 => 111 | 9 => -195 | 10 => -204 | 11 => 151 | _ => 0)), (7209, (fun i => match i with | 0 => 129 | 1 => 59 | 2 => -24 | 3 => -52 | 4 => -227 | 5 => -115 | 6 => -137 | 7 => 250 | 8 => -19 | 9 => 74 | 10 => -233 | 11 => 107 | _ => 0)), (30925, (fun i => match i with | 0 => 150 | 1 => -134 | 2 => -48 | 3 => 170 | 4 => -58 | 5 => -250 | 6 => 120 | 7 => -127 | 8 => -115 | 9 => -126 | 10 => -41 | 11 => -2 | _ => 0)), (111686, (fun i => match i with | 0 => 21 | 1 => 99 | 2 => -250 | 3 => -139 | 4 => 36 | 5 => -68 | 6 => 218 | 7 => 62 | 8 => 9 | 9 => 51 | 10 => 85 | 11 => 85 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false false true 12 idx_r3_001_001 idx_r3_001_001_lt [(33, (fun i => match i with | 0 => 83 | 1 => -140 | 2 => -57 | 3 => -25 | 4 => 199 | 5 => -150 | 6 => -250 | 7 => 28 | 8 => -85 | 9 => 193 | 10 => 178 | 11 => 65 | _ => 0)), (15, (fun i => match i with | 0 => 154 | 1 => 35 | 2 => -250 | 3 => 23 | 4 => 183 | 5 => 165 | 6 => -178 | 7 => -151 | 8 => 111 | 9 => -195 | 10 => -204 | 11 => 151 | _ => 0)), (7209, (fun i => match i with | 0 => 129 | 1 => 59 | 2 => -24 | 3 => -52 | 4 => -227 | 5 => -115 | 6 => -137 | 7 => 250 | 8 => -19 | 9 => 74 | 10 => -233 | 11 => 107 | _ => 0)), (30925, (fun i => match i with | 0 => 150 | 1 => -134 | 2 => -48 | 3 => 170 | 4 => -58 | 5 => -250 | 6 => 120 | 7 => -127 | 8 => -115 | 9 => -126 | 10 => -41 | 11 => -2 | _ => 0)), (111686, (fun i => match i with | 0 => 21 | 1 => 99 | 2 => -250 | 3 => -139 | 4 => 36 | 5 => -68 | 6 => 218 | 7 => 62 | 8 => 9 | 9 => 51 | 10 => 85 | 11 => 85 | _ => 0))] Q_b3_rainbow_e_r3_001_001 hQeq_b3_rainbow_e_r3_001_001] using h)
    have hs_3 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false true true idx_r3_001_011 [(10, (fun i => match i with | 0 => 250 | 1 => -232 | 2 => 134 | 3 => 63 | 4 => 63 | 5 => -213 | 6 => -4 | 7 => 101 | 8 => 46 | 9 => 46 | 10 => 6 | _ => 0)), (16709, (fun i => match i with | 0 => 14 | 1 => -81 | 2 => 157 | 3 => -156 | 4 => -156 | 5 => 117 | 6 => -156 | 7 => -224 | 8 => 250 | 9 => 250 | 10 => 2 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false true true 11 idx_r3_001_011 idx_r3_001_011_lt [(10, (fun i => match i with | 0 => 250 | 1 => -232 | 2 => 134 | 3 => 63 | 4 => 63 | 5 => -213 | 6 => -4 | 7 => 101 | 8 => 46 | 9 => 46 | 10 => 6 | _ => 0)), (16709, (fun i => match i with | 0 => 14 | 1 => -81 | 2 => 157 | 3 => -156 | 4 => -156 | 5 => 117 | 6 => -156 | 7 => -224 | 8 => 250 | 9 => 250 | 10 => 2 | _ => 0))] Q_b3_rainbow_e_r3_001_011 hQeq_b3_rainbow_e_r3_001_011] using h)
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3
  have h_de00a : 0 ≤ ∑ v : Fin 5 → V, c_b3_rainbow_e_de00a (maskCG5 H col' v) := by
    exact sum_zero_nonneg
  have h_de01s : 0 ≤ ∑ v : Fin 5 → V, c_b3_rainbow_e_de01s (maskCG5 H col' v) := by
    dsimp only [c_b3_rainbow_e_de01s]
    have hs_0 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false false false idx_r3_012_000 [(3, (fun i => match i with | 0 => 250 | 1 => -28 | 2 => -77 | 3 => -112 | 4 => -184 | 5 => -27 | 6 => 105 | 7 => 82 | 8 => -66 | 9 => -77 | 10 => 105 | 11 => 30 | _ => 0)), (100, (fun i => match i with | 0 => 19 | 1 => 123 | 2 => -79 | 3 => -239 | 4 => 1 | 5 => 191 | 6 => -189 | 7 => -11 | 8 => -19 | 9 => 66 | 10 => -111 | 11 => 250 | _ => 0)), (26969, (fun i => match i with | 1 => 64 | 2 => 64 | 3 => -125 | 5 => 64 | 6 => 64 | 7 => -125 | 9 => 64 | 10 => 64 | 11 => -125 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false false false 12 idx_r3_012_000 idx_r3_012_000_lt [(3, (fun i => match i with | 0 => 250 | 1 => -28 | 2 => -77 | 3 => -112 | 4 => -184 | 5 => -27 | 6 => 105 | 7 => 82 | 8 => -66 | 9 => -77 | 10 => 105 | 11 => 30 | _ => 0)), (100, (fun i => match i with | 0 => 19 | 1 => 123 | 2 => -79 | 3 => -239 | 4 => 1 | 5 => 191 | 6 => -189 | 7 => -11 | 8 => -19 | 9 => 66 | 10 => -111 | 11 => 250 | _ => 0)), (26969, (fun i => match i with | 1 => 64 | 2 => 64 | 3 => -125 | 5 => 64 | 6 => 64 | 7 => -125 | 9 => 64 | 10 => 64 | 11 => -125 | _ => 0))] Q_b3_rainbow_e_r3_012_000 hQeq_b3_rainbow_e_r3_012_000] using h)
    have hs_1 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false false true idx_r3_012_001 [(27, (fun i => match i with | 0 => 250 | 1 => -55 | 2 => -55 | 3 => -19 | 4 => -143 | 5 => 208 | 6 => -66 | 7 => -19 | 8 => -143 | 9 => 208 | 10 => -66 | _ => 0)), (107, (fun i => match i with | 0 => 130 | 1 => -249 | 2 => -249 | 3 => 163 | 4 => 211 | 5 => -64 | 6 => -250 | 7 => 163 | 8 => 211 | 9 => -64 | 10 => -250 | _ => 0)), (13854, (fun i => match i with | 1 => 51 | 2 => -51 | 3 => 24 | 4 => -84 | 5 => -250 | 6 => 20 | 7 => -24 | 8 => 84 | 9 => 250 | 10 => -20 | _ => 0)), (7082, (fun i => match i with | 0 => 225 | 1 => 250 | 2 => 250 | 3 => -105 | 4 => -20 | 5 => -166 | 6 => -233 | 7 => -105 | 8 => -20 | 9 => -166 | 10 => -233 | _ => 0)), (29236, (fun i => match i with | 1 => 3 | 2 => -3 | 3 => -250 | 4 => -7 | 5 => -33 | 6 => -141 | 7 => 250 | 8 => 7 | 9 => 33 | 10 => 141 | _ => 0)), (57042, (fun i => match i with | 1 => 250 | 2 => -250 | 3 => 22 | 4 => 217 | 5 => -23 | 6 => -39 | 7 => -22 | 8 => -217 | 9 => 23 | 10 => 39 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false false true 11 idx_r3_012_001 idx_r3_012_001_lt [(27, (fun i => match i with | 0 => 250 | 1 => -55 | 2 => -55 | 3 => -19 | 4 => -143 | 5 => 208 | 6 => -66 | 7 => -19 | 8 => -143 | 9 => 208 | 10 => -66 | _ => 0)), (107, (fun i => match i with | 0 => 130 | 1 => -249 | 2 => -249 | 3 => 163 | 4 => 211 | 5 => -64 | 6 => -250 | 7 => 163 | 8 => 211 | 9 => -64 | 10 => -250 | _ => 0)), (13854, (fun i => match i with | 1 => 51 | 2 => -51 | 3 => 24 | 4 => -84 | 5 => -250 | 6 => 20 | 7 => -24 | 8 => 84 | 9 => 250 | 10 => -20 | _ => 0)), (7082, (fun i => match i with | 0 => 225 | 1 => 250 | 2 => 250 | 3 => -105 | 4 => -20 | 5 => -166 | 6 => -233 | 7 => -105 | 8 => -20 | 9 => -166 | 10 => -233 | _ => 0)), (29236, (fun i => match i with | 1 => 3 | 2 => -3 | 3 => -250 | 4 => -7 | 5 => -33 | 6 => -141 | 7 => 250 | 8 => 7 | 9 => 33 | 10 => 141 | _ => 0)), (57042, (fun i => match i with | 1 => 250 | 2 => -250 | 3 => 22 | 4 => 217 | 5 => -23 | 6 => -39 | 7 => -22 | 8 => -217 | 9 => 23 | 10 => 39 | _ => 0))] Q_b3_rainbow_e_r3_012_001 hQeq_b3_rainbow_e_r3_012_001] using h)
    have hs_2 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false true true idx_r3_012_011 [(82, (fun i => match i with | 0 => 205 | 1 => -130 | 2 => 28 | 3 => 205 | 4 => -130 | 5 => 28 | 6 => -250 | 7 => 187 | 8 => 187 | 9 => -7 | _ => 0)), (19, (fun i => match i with | 0 => 64 | 1 => -170 | 2 => 229 | 3 => 64 | 4 => -170 | 5 => 229 | 6 => -49 | 7 => -250 | 8 => -250 | 9 => 241 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false true true 10 idx_r3_012_011 idx_r3_012_011_lt [(82, (fun i => match i with | 0 => 205 | 1 => -130 | 2 => 28 | 3 => 205 | 4 => -130 | 5 => 28 | 6 => -250 | 7 => 187 | 8 => 187 | 9 => -7 | _ => 0)), (19, (fun i => match i with | 0 => 64 | 1 => -170 | 2 => 229 | 3 => 64 | 4 => -170 | 5 => 229 | 6 => -49 | 7 => -250 | 8 => -250 | 9 => 241 | _ => 0))] Q_b3_rainbow_e_r3_012_011 hQeq_b3_rainbow_e_r3_012_011] using h)
    have hs_3 := sum_t_q3b_a_tree_nonneg H col' hdeg hQ3b 1 coeff_b3_rainbow_e_q3ba01 hnn_b3_rainbow_e_q3ba01
    have hs_4 := sum_const_mul_nonneg (c := (14377283 : ℤ)) (by norm_num) (sum_t_b3_q0_nonneg H col' 0 1 2 hb3_012' hQ0)
    have hs_5 := sum_const_mul_nonneg (c := (35123528 : ℤ)) (by norm_num) (sum_t_b3_q3a_nonneg H col' 0 1 2 hb3_012' hQ3a)
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3) hs_4) hs_5
  have h_de01a : 0 ≤ ∑ v : Fin 5 → V, c_b3_rainbow_e_de01a (maskCG5 H col' v) := by
    dsimp only [c_b3_rainbow_e_de01a]
    have hs_0 := sum_t_b3_ts_tree_nonneg H col' 1 2 hb3_012' coeff_b3_rainbow_e_b3ts012 hnn_b3_rainbow_e_b3ts012
    exact hs_0
  have h_cd00s : 0 ≤ ∑ v : Fin 5 → V, c_b3_rainbow_e_cd00s (maskCG5 H col' v) := by
    dsimp only [c_b3_rainbow_e_cd00s]
    have hs_0 := (by have h := sum_t_sos_cb_r2_list_nonneg H col' hCaseB 0 0 idx_cb_r2_00 [(3624, (fun i => match i with | 1 => 82 | 2 => -250 | 3 => -250 | 4 => 13 | 5 => -82 | 6 => 250 | 7 => 250 | 8 => -13 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num); simpa only [t_sos_cb_r2_mat_eq 0 0 9 idx_cb_r2_00 idx_cb_r2_00_lt [(3624, (fun i => match i with | 1 => 82 | 2 => -250 | 3 => -250 | 4 => 13 | 5 => -82 | 6 => 250 | 7 => 250 | 8 => -13 | _ => 0))] Q_b3_rainbow_e_cb_r2_00 hQeq_b3_rainbow_e_cb_r2_00] using h)
    have hs_1 := sum_t_q0_ab_tree_nonneg H col' hCaseB hQ0 0 coeff_b3_rainbow_e_q0ab00 hnn_b3_rainbow_e_q0ab00
    have hs_2 := sum_t_q3a_ab_tree_nonneg H col' hCaseB hQ3a 0 coeff_b3_rainbow_e_q3aab00 hnn_b3_rainbow_e_q3aab00
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (hs_0) hs_1) hs_2
  have h_cd00a : 0 ≤ ∑ v : Fin 5 → V, c_b3_rainbow_e_cd00a (maskCG5 H col' v) := by
    exact sum_zero_nonneg
  have h_cd01s : 0 ≤ ∑ v : Fin 5 → V, c_b3_rainbow_e_cd01s (maskCG5 H col' v) := by
    dsimp only [c_b3_rainbow_e_cd01s]
    have hs_0 := (by have h := sum_t_sos_cb_r2_list_nonneg H col' hCaseB 0 1 idx_cb_r2_01 [(9, (fun i => match i with | 0 => 62 | 1 => 55 | 2 => 62 | 3 => 55 | 4 => -128 | 5 => -37 | 6 => -37 | 7 => -250 | _ => 0)), (16, (fun i => match i with | 0 => 16 | 1 => -182 | 2 => 16 | 3 => -182 | 4 => 96 | 5 => 250 | 6 => 250 | 7 => -195 | _ => 0)), (4790, (fun i => match i with | 0 => 179 | 1 => 28 | 2 => -179 | 3 => -28 | 5 => 250 | 6 => -250 | _ => 0)), (25788, (fun i => match i with | 0 => 18 | 1 => -123 | 2 => 18 | 3 => -123 | 4 => 250 | 5 => -185 | 6 => -185 | 7 => -118 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_cb_r2_mat_eq 0 1 8 idx_cb_r2_01 idx_cb_r2_01_lt [(9, (fun i => match i with | 0 => 62 | 1 => 55 | 2 => 62 | 3 => 55 | 4 => -128 | 5 => -37 | 6 => -37 | 7 => -250 | _ => 0)), (16, (fun i => match i with | 0 => 16 | 1 => -182 | 2 => 16 | 3 => -182 | 4 => 96 | 5 => 250 | 6 => 250 | 7 => -195 | _ => 0)), (4790, (fun i => match i with | 0 => 179 | 1 => 28 | 2 => -179 | 3 => -28 | 5 => 250 | 6 => -250 | _ => 0)), (25788, (fun i => match i with | 0 => 18 | 1 => -123 | 2 => 18 | 3 => -123 | 4 => 250 | 5 => -185 | 6 => -185 | 7 => -118 | _ => 0))] Q_b3_rainbow_e_cb_r2_01 hQeq_b3_rainbow_e_cb_r2_01] using h)
    have hs_1 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 1 false idx_deg_r2_01_0 [(38, (fun i => match i with | 0 => 169 | 1 => 115 | 2 => -110 | 3 => -250 | 4 => -22 | 5 => 229 | 6 => 106 | 7 => -241 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num); simpa only [t_sos_deg_r2_mat_eq 0 1 false 8 idx_deg_r2_01_0 idx_deg_r2_01_0_lt [(38, (fun i => match i with | 0 => 169 | 1 => 115 | 2 => -110 | 3 => -250 | 4 => -22 | 5 => 229 | 6 => 106 | 7 => -241 | _ => 0))] Q_b3_rainbow_e_deg_r2_01_0 hQeq_b3_rainbow_e_deg_r2_01_0] using h)
    have hs_2 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 1 true idx_deg_r2_01_1 [(7, (fun i => match i with | 0 => 19 | 1 => -7 | 2 => -156 | 3 => 120 | 4 => -227 | 5 => 96 | 6 => 250 | _ => 0)), (450, (fun i => match i with | 0 => 4 | 1 => 68 | 2 => -98 | 3 => -250 | 4 => 116 | 5 => 149 | 6 => 109 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_deg_r2_mat_eq 0 1 true 7 idx_deg_r2_01_1 idx_deg_r2_01_1_lt [(7, (fun i => match i with | 0 => 19 | 1 => -7 | 2 => -156 | 3 => 120 | 4 => -227 | 5 => 96 | 6 => 250 | _ => 0)), (450, (fun i => match i with | 0 => 4 | 1 => 68 | 2 => -98 | 3 => -250 | 4 => 116 | 5 => 149 | 6 => 109 | _ => 0))] Q_b3_rainbow_e_deg_r2_01_1 hQeq_b3_rainbow_e_deg_r2_01_1] using h)
    have hs_3 := sum_t_q0_ab_tree_nonneg H col' hCaseB hQ0 1 coeff_b3_rainbow_e_q0ab01 hnn_b3_rainbow_e_q0ab01
    have hs_4 := sum_t_q3a_ab_tree_nonneg H col' hCaseB hQ3a 1 coeff_b3_rainbow_e_q3aab01 hnn_b3_rainbow_e_q3aab01
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3) hs_4
  have h_cd01a : 0 ≤ ∑ v : Fin 5 → V, c_b3_rainbow_e_cd01a (maskCG5 H col' v) := by
    dsimp only [c_b3_rainbow_e_cd01a]
    have hs_0 := sum_t_cb_tree_nonneg H col' hCaseB 1 coeff_b3_rainbow_e_cb01 hnn_b3_rainbow_e_cb01
    exact hs_0
  simp only [Finset.sum_add_distrib]
  linarith

/- ### Certificate `b3_mono_e` (61 terms, max_val = -159473448 < 0) -/
private def Q_b3_mono_e_cb_r2_00 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 6533136 | 1 => -10224000 | 2 => 736128 | 3 => 736128 | 4 => 6246864 | 5 => -10224000 | 6 => 736128 | 7 => 736128 | 8 => 6246864 | _ => 0
  | 1 => match j with | 0 => -10224000 | 1 => 155383036 | 2 => 1008870000 | 3 => 1008870000 | 4 => 194248444 | 5 => -123383036 | 6 => -1011174000 | 7 => -1011174000 | 8 => -213800444 | _ => 0
  | 2 => match j with | 0 => 736128 | 1 => 1008870000 | 2 => 17319082944 | 3 => -2680917056 | 4 => 1479141872 | 5 => -1011174000 | 6 => -17318917056 | 7 => 2681082944 | 8 => -1477734128 | _ => 0
  | 3 => match j with | 0 => 736128 | 1 => 1008870000 | 2 => -2680917056 | 3 => 17319082944 | 4 => 1479141872 | 5 => -1011174000 | 6 => 2681082944 | 7 => -17318917056 | 8 => -1477734128 | _ => 0
  | 4 => match j with | 0 => 6246864 | 1 => 194248444 | 2 => 1479141872 | 3 => 1479141872 | 4 => 304617612 | 5 => -213800444 | 6 => -1477734128 | 7 => -1477734128 | 8 => -292671340 | _ => 0
  | 5 => match j with | 0 => -10224000 | 1 => -123383036 | 2 => -1011174000 | 3 => -1011174000 | 4 => -213800444 | 5 => 155383036 | 6 => 1008870000 | 7 => 1008870000 | 8 => 194248444 | _ => 0
  | 6 => match j with | 0 => 736128 | 1 => -1011174000 | 2 => -17318917056 | 3 => 2681082944 | 4 => -1477734128 | 5 => 1008870000 | 6 => 17319082944 | 7 => -2680917056 | 8 => 1479141872 | _ => 0
  | 7 => match j with | 0 => 736128 | 1 => -1011174000 | 2 => 2681082944 | 3 => -17318917056 | 4 => -1477734128 | 5 => 1008870000 | 6 => -2680917056 | 7 => 17319082944 | 8 => 1479141872 | _ => 0
  | 8 => match j with | 0 => 6246864 | 1 => -213800444 | 2 => -1477734128 | 3 => -1477734128 | 4 => -292671340 | 5 => 194248444 | 6 => 1479141872 | 7 => 1479141872 | 8 => 304617612 | _ => 0
  | _ => 0
private lemma hQeq_b3_mono_e_cb_r2_00 : ∀ i j : Fin 9, evalPairs [(16, (fun i => match i with | 0 => 639 | 1 => -1000 | 2 => 72 | 3 => 72 | 4 => 611 | 5 => -1000 | 6 => 72 | 7 => 72 | 8 => 611 | _ => 0)), (29276, (fun i => match i with | 1 => 69 | 2 => 500 | 3 => 500 | 4 => 101 | 5 => -69 | 6 => -500 | 7 => -500 | 8 => -101 | _ => 0)), (10000000000, (fun i => match i with | 2 => 1 | 3 => -1 | 6 => -1 | 7 => 1 | _ => 0))] i.val j.val = Q_b3_mono_e_cb_r2_00 i.val j.val := by decide +kernel
private lemma hQsym_b3_mono_e_cb_r2_00 : ∀ i j : Fin 9, Q_b3_mono_e_cb_r2_00 i.val j.val = Q_b3_mono_e_cb_r2_00 j.val i.val := by decide +kernel
private def Q_b3_mono_e_cb_r2_01 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 122977580365 | 1 => -84423571200 | 2 => -23770510965 | 3 => 17743409800 | 4 => -2520835370 | 5 => -121070958105 | 6 => 1697205745 | 7 => -81317270000 | _ => 0
  | 1 => match j with | 0 => -84423571200 | 1 => 58086331996 | 2 => 17743409800 | 3 => -13268518596 | 4 => 1694331970 | 5 => 82911503896 | 6 => -2676686736 | 7 => 54655870000 | _ => 0
  | 2 => match j with | 0 => -23770510965 | 1 => 17743409800 | 2 => 122977580365 | 3 => -84423571200 | 4 => -2520835370 | 5 => 1697205745 | 6 => -121070958105 | 7 => -81317270000 | _ => 0
  | 3 => match j with | 0 => 17743409800 | 1 => -13268518596 | 2 => -84423571200 | 3 => 58086331996 | 4 => 1694331970 | 5 => -2676686736 | 6 => 82911503896 | 7 => 54655870000 | _ => 0
  | 4 => match j with | 0 => -2520835370 | 1 => 1694331970 | 2 => -2520835370 | 3 => 1694331970 | 4 => 128108027 | 5 => 3033267478 | 6 => 3033267478 | 7 => 4132517000 | _ => 0
  | 5 => match j with | 0 => -121070958105 | 1 => 82911503896 | 2 => 1697205745 | 3 => -2676686736 | 4 => 3033267478 | 5 => 123203260453 | 6 => 20436631731 | 7 => 97847338000 | _ => 0
  | 6 => match j with | 0 => 1697205745 | 1 => -2676686736 | 2 => -121070958105 | 3 => 82911503896 | 4 => 3033267478 | 5 => 20436631731 | 6 => 123203260453 | 7 => 97847338000 | _ => 0
  | 7 => match j with | 0 => -81317270000 | 1 => 54655870000 | 2 => -81317270000 | 3 => 54655870000 | 4 => 4132517000 | 5 => 97847338000 | 6 => 97847338000 | 7 => 133307000000 | _ => 0
  | _ => 0
private lemma hQeq_b3_mono_e_cb_r2_01 : ∀ i j : Fin 8, evalPairs [(185, (fun i => match i with | 0 => 403 | 1 => 500 | 2 => -403 | 3 => -500 | 5 => 65 | 6 => -65 | _ => 0)), (73344, (fun i => match i with | 0 => 1000 | 1 => -697 | 2 => -1000 | 3 => 697 | 5 => -837 | 6 => 837 | _ => 0)), (133307, (fun i => match i with | 0 => 610 | 1 => -410 | 2 => 610 | 3 => -410 | 4 => -31 | 5 => -734 | 6 => -734 | 7 => -1000 | _ => 0))] i.val j.val = Q_b3_mono_e_cb_r2_01 i.val j.val := by decide +kernel
private lemma hQsym_b3_mono_e_cb_r2_01 : ∀ i j : Fin 8, Q_b3_mono_e_cb_r2_01 i.val j.val = Q_b3_mono_e_cb_r2_01 j.val i.val := by decide +kernel
private def Q_b3_mono_e_deg_r2_00_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 2149004 | 1 => -4273698 | 2 => 2951234 | 3 => -3850704 | 4 => 4862000 | 5 => -4273698 | 6 => 2951234 | 7 => -3850704 | 8 => 4862000 | _ => 0
  | 1 => match j with | 0 => -4273698 | 1 => 35610283 | 2 => -20596563 | 3 => -20055152 | 4 => 22003000 | 5 => -18612181 | 6 => 8858397 | 7 => 35370848 | 8 => -41341000 | _ => 0
  | 2 => match j with | 0 => 2951234 | 1 => -20596563 | 2 => 12053264 | 3 => 9766191 | 4 => -10528000 | 5 => 8858397 | 6 => -3947386 | 7 => -20342559 | 8 => 23882000 | _ => 0
  | 3 => match j with | 0 => -3850704 | 1 => -20055152 | 2 => 9766191 | 3 => 35228029 | 4 => -41087000 | 5 => 35370848 | 6 => -20342559 | 7 => -21428221 | 8 => 23663000 | _ => 0
  | 4 => match j with | 0 => 4862000 | 1 => 22003000 | 2 => -10528000 | 3 => -41087000 | 4 => 48000000 | 5 => -41341000 | 6 => 23882000 | 7 => 23663000 | 8 => -26000000 | _ => 0
  | 5 => match j with | 0 => -4273698 | 1 => -18612181 | 2 => 8858397 | 3 => 35370848 | 4 => -41341000 | 5 => 35610283 | 6 => -20596563 | 7 => -20055152 | 8 => 22003000 | _ => 0
  | 6 => match j with | 0 => 2951234 | 1 => 8858397 | 2 => -3947386 | 3 => -20342559 | 4 => 23882000 | 5 => -20596563 | 6 => 12053264 | 7 => 9766191 | 8 => -10528000 | _ => 0
  | 7 => match j with | 0 => -3850704 | 1 => 35370848 | 2 => -20342559 | 3 => -21428221 | 4 => 23663000 | 5 => -20055152 | 6 => 9766191 | 7 => 35228029 | 8 => -41087000 | _ => 0
  | 8 => match j with | 0 => 4862000 | 1 => -41341000 | 2 => 23882000 | 3 => 23663000 | 4 => -26000000 | 5 => 22003000 | 6 => -10528000 | 7 => -41087000 | 8 => 48000000 | _ => 0
  | _ => 0
private lemma hQeq_b3_mono_e_deg_r2_00_0 : ∀ i j : Fin 9, evalPairs [(37, (fun i => match i with | 1 => 856 | 2 => -465 | 3 => -875 | 4 => 1000 | 5 => -856 | 6 => 465 | 7 => 875 | 8 => -1000 | _ => 0)), (11, (fun i => match i with | 0 => 442 | 1 => -879 | 2 => 607 | 3 => -792 | 4 => 1000 | 5 => -879 | 6 => 607 | 7 => -792 | 8 => 1000 | _ => 0))] i.val j.val = Q_b3_mono_e_deg_r2_00_0 i.val j.val := by decide +kernel
private lemma hQsym_b3_mono_e_deg_r2_00_0 : ∀ i j : Fin 9, Q_b3_mono_e_deg_r2_00_0 i.val j.val = Q_b3_mono_e_deg_r2_00_0 j.val i.val := by decide +kernel
private def Q_b3_mono_e_deg_r2_01_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 12529875 | 1 => 24550395 | 2 => -16344105 | 3 => -2754519 | 4 => -10855434 | 5 => 3630066 | 6 => 1440636 | 7 => -12243768 | _ => 0
  | 1 => match j with | 0 => 24550395 | 1 => 58665075 | 2 => -33631245 | 3 => -6286755 | 4 => -26293650 | 5 => 7855950 | 6 => -2161260 | 7 => -21249000 | _ => 0
  | 2 => match j with | 0 => -16344105 | 1 => -33631245 | 2 => 21564060 | 3 => 3728424 | 4 => 14924544 | 5 => -4848231 | 6 => -1120686 | 7 => 15553788 | _ => 0
  | 3 => match j with | 0 => -2754519 | 1 => -6286755 | 2 => 3728424 | 3 => 680484 | 4 => 2809608 | 5 => -860637 | 6 => 103110 | 7 => 2460756 | _ => 0
  | 4 => match j with | 0 => -10855434 | 1 => -26293650 | 2 => 14924544 | 3 => 2809608 | 4 => 11794512 | 5 => -3498558 | 6 => 1122564 | 7 => 9303864 | _ => 0
  | 5 => match j with | 0 => 3630066 | 1 => 7855950 | 2 => -4848231 | 3 => -860637 | 4 => -3498558 | 5 => 1103997 | 6 => 66594 | 7 => -3354276 | _ => 0
  | 6 => match j with | 0 => 1440636 | 1 => -2161260 | 2 => -1120686 | 3 => 103110 | 4 => 1122564 | 5 => 66594 | 6 => 2517396 | 7 => -2701032 | _ => 0
  | 7 => match j with | 0 => -12243768 | 1 => -21249000 | 2 => 15553788 | 3 => 2460756 | 4 => 9303864 | 5 => -3354276 | 6 => -2701032 | 7 => 12675408 | _ => 0
  | _ => 0
private lemma hQeq_b3_mono_e_deg_r2_01_0 : ∀ i j : Fin 8, evalPairs [(3, (fun i => match i with | 0 => 543 | 1 => -745 | 2 => -433 | 3 => 33 | 4 => 390 | 5 => 30 | 6 => 916 | 7 => -1000 | _ => 0)), (57, (fun i => match i with | 0 => 452 | 1 => 1000 | 2 => -607 | 3 => -109 | 4 => -446 | 5 => 139 | 6 => -2 | 7 => -412 | _ => 0))] i.val j.val = Q_b3_mono_e_deg_r2_01_0 i.val j.val := by decide +kernel
private lemma hQsym_b3_mono_e_deg_r2_01_0 : ∀ i j : Fin 8, Q_b3_mono_e_deg_r2_01_0 i.val j.val = Q_b3_mono_e_deg_r2_01_0 j.val i.val := by decide +kernel
private def Q_b3_mono_e_deg_r2_01_1 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 58619240 | 1 => -618296 | 2 => 17337072 | 3 => 9000488 | 4 => 15963912 | 5 => -46802824 | 6 => -104791896 | _ => 0
  | 1 => match j with | 0 => -618296 | 1 => 25981544 | 2 => 17924184 | 3 => 14991886 | 4 => -60336876 | 5 => -33960425 | 6 => 8450718 | _ => 0
  | 2 => match j with | 0 => 17337072 | 1 => 17924184 | 2 => 89289408 | 3 => -76838268 | 4 => -3977232 | 5 => -55782102 | 6 => -55654924 | _ => 0
  | 3 => match j with | 0 => 9000488 | 1 => 14991886 | 2 => -76838268 | 3 => 123412028 | 4 => -74326998 | 5 => -4646728 | 6 => 25651224 | _ => 0
  | 4 => match j with | 0 => 15963912 | 1 => -60336876 | 2 => -3977232 | 3 => -74326998 | 4 => 159170400 | 5 => 58735065 | 6 => -59393006 | _ => 0
  | 5 => match j with | 0 => -46802824 | 1 => -33960425 | 2 => -55782102 | 3 => -4646728 | 4 => 58735065 | 5 => 87559163 | 6 => 81385934 | _ => 0
  | 6 => match j with | 0 => -104791896 | 1 => 8450718 | 2 => -55654924 | 3 => 25651224 | 4 => -59393006 | 5 => 81385934 | 6 => 201809204 | _ => 0
  | _ => 0
private lemma hQeq_b3_mono_e_deg_r2_01_1 : ∀ i j : Fin 7, evalPairs [(59, (fun i => match i with | 0 => 448 | 1 => -283 | 2 => -930 | 3 => 1000 | 4 => 363 | 5 => 229 | 6 => -518 | _ => 0)), (181, (fun i => match i with | 0 => 472 | 1 => -55 | 2 => 446 | 3 => -386 | 4 => 403 | 5 => -396 | 6 => -1000 | _ => 0)), (488, (fun i => match i with | 0 => 115 | 1 => 206 | 2 => 68 | 3 => 277 | 4 => -500 | 5 => -339 | 6 => -101 | _ => 0))] i.val j.val = Q_b3_mono_e_deg_r2_01_1 i.val j.val := by decide +kernel
private lemma hQsym_b3_mono_e_deg_r2_01_1 : ∀ i j : Fin 7, Q_b3_mono_e_deg_r2_01_1 i.val j.val = Q_b3_mono_e_deg_r2_01_1 j.val i.val := by decide +kernel
private def Q_b3_mono_e_r1_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 101742861574 | 1 => -25959516004 | 2 => -57792941075 | 3 => -23861377033 | 4 => -67720344936 | 5 => -25959516004 | 6 => -57792941075 | 7 => -23861377033 | 8 => -67720344936 | 9 => -24285850551 | 10 => -18908233524 | 11 => 59251401850 | 12 => 60850712895 | 13 => 57342633584 | 14 => 10617945008 | 15 => 3878988118 | 16 => 10617945008 | 17 => 3878988118 | 18 => 86991547592 | 19 => -24285850551 | 20 => -18908233524 | 21 => 59251401850 | _ => 0
  | 1 => match j with | 0 => -25959516004 | 1 => 43728727522 | 2 => 5633706385 | 3 => 1244657447 | 4 => -3670772706 | 5 => 26631643586 | 6 => 2478478881 | 7 => 16741379559 | 8 => 15880430606 | 9 => -16961318053 | 10 => -21978885336 | 11 => 15903019132 | 12 => 7912597087 | 13 => -14844751722 | 14 => -16113358801 | 15 => -50054346521 | 16 => 8725952525 | 17 => -27339985463 | 18 => 29757522872 | 19 => -20005719485 | 20 => -27771481460 | 21 => 1766304980 | _ => 0
  | 2 => match j with | 0 => -57792941075 | 1 => 5633706385 | 2 => 50960297021 | 3 => 672871677 | 4 => 30651186743 | 5 => 2478478881 | 6 => 34097832477 | 7 => 16600468669 | 8 => 61483667111 | 9 => 19718453174 | 10 => 30323726593 | 11 => -45439412443 | 12 => -54269564805 | 13 => -43086830379 | 14 => -1606771604 | 15 => 25669912018 | 16 => -17678439990 | 17 => 9930807140 | 18 => -62899557700 | 19 => 80134786974 | 20 => -16338921467 | 21 => -85372465283 | _ => 0
  | 3 => match j with | 0 => -23861377033 | 1 => 1244657447 | 2 => 672871677 | 3 => 20784633347 | 4 => 32185229489 | 5 => 16741379559 | 6 => 16600468669 | 7 => -3752567061 | 8 => -7390021079 | 9 => 8053168760 | 10 => -9413357277 | 11 => -17320812537 | 12 => -4526496441 | 13 => -6304874441 | 14 => 2965969736 | 15 => -6410645164 | 16 => -2936771754 | 17 => -10970371882 | 18 => -19228519442 | 19 => -38167214048 | 20 => 32443058679 | 21 => 25484935999 | _ => 0
  | 4 => match j with | 0 => -67720344936 | 1 => -3670772706 | 2 => 30651186743 | 3 => 32185229489 | 4 => 85604232614 | 5 => 15880430606 | 6 => 61483667111 | 7 => -7390021079 | 8 => 17719337262 | 9 => 91316093225 | 10 => -26168861240 | 11 => -102173602132 | 12 => -56301612531 | 13 => -44611363378 | 14 => -12000053465 | 15 => 12090197999 | 16 => -5833767043 | 17 => 19473310649 | 18 => -74862761252 | 19 => -7204642767 | 20 => 56707233740 | 21 => -23561689916 | _ => 0
  | 5 => match j with | 0 => -25959516004 | 1 => 26631643586 | 2 => 2478478881 | 3 => 16741379559 | 4 => 15880430606 | 5 => 43728727522 | 6 => 5633706385 | 7 => 1244657447 | 8 => -3670772706 | 9 => -20005719485 | 10 => -27771481460 | 11 => 1766304980 | 12 => 7912597087 | 13 => -14844751722 | 14 => 8725952525 | 15 => -27339985463 | 16 => -16113358801 | 17 => -50054346521 | 18 => 29757522872 | 19 => -16961318053 | 20 => -21978885336 | 21 => 15903019132 | _ => 0
  | 6 => match j with | 0 => -57792941075 | 1 => 2478478881 | 2 => 34097832477 | 3 => 16600468669 | 4 => 61483667111 | 5 => 5633706385 | 6 => 50960297021 | 7 => 672871677 | 8 => 30651186743 | 9 => 80134786974 | 10 => -16338921467 | 11 => -85372465283 | 12 => -54269564805 | 13 => -43086830379 | 14 => -17678439990 | 15 => 9930807140 | 16 => -1606771604 | 17 => 25669912018 | 18 => -62899557700 | 19 => 19718453174 | 20 => 30323726593 | 21 => -45439412443 | _ => 0
  | 7 => match j with | 0 => -23861377033 | 1 => 16741379559 | 2 => 16600468669 | 3 => -3752567061 | 4 => -7390021079 | 5 => 1244657447 | 6 => 672871677 | 7 => 20784633347 | 8 => 32185229489 | 9 => -38167214048 | 10 => 32443058679 | 11 => 25484935999 | 12 => -4526496441 | 13 => -6304874441 | 14 => -2936771754 | 15 => -10970371882 | 16 => 2965969736 | 17 => -6410645164 | 18 => -19228519442 | 19 => 8053168760 | 20 => -9413357277 | 21 => -17320812537 | _ => 0
  | 8 => match j with | 0 => -67720344936 | 1 => 15880430606 | 2 => 61483667111 | 3 => -7390021079 | 4 => 17719337262 | 5 => -3670772706 | 6 => 30651186743 | 7 => 32185229489 | 8 => 85604232614 | 9 => -7204642767 | 10 => 56707233740 | 11 => -23561689916 | 12 => -56301612531 | 13 => -44611363378 | 14 => -5833767043 | 15 => 19473310649 | 16 => -12000053465 | 17 => 12090197999 | 18 => -74862761252 | 19 => 91316093225 | 20 => -26168861240 | 21 => -102173602132 | _ => 0
  | 9 => match j with | 0 => -24285850551 | 1 => -16961318053 | 2 => 19718453174 | 3 => 8053168760 | 4 => 91316093225 | 5 => -20005719485 | 6 => 80134786974 | 7 => -38167214048 | 8 => -7204642767 | 9 => 269477840709 | 10 => -125450039955 | 11 => -211960880663 | 12 => -86381920750 | 13 => -63575217505 | 14 => -61432098823 | 15 => 19682698211 | 16 => 20927237537 | 17 => 98925503699 | 18 => -36840880400 | 19 => 39926166565 | 20 => 44455215965 | 21 => -74083818711 | _ => 0
  | 10 => match j with | 0 => -18908233524 | 1 => -21978885336 | 2 => 30323726593 | 3 => -9413357277 | 4 => -26168861240 | 5 => -27771481460 | 6 => -16338921467 | 7 => 32443058679 | 8 => 56707233740 | 9 => -125450039955 | 10 => 138504984794 | 11 => 78605983256 | 12 => -7179564279 | 13 => 17199330438 | 14 => 34098941056 | 15 => 47449120860 | 16 => -15484884556 | 17 => -818712092 | 18 => -86476228240 | 19 => 44455215965 | 20 => 8810957618 | 21 => -30870996936 | _ => 0
  | 11 => match j with | 0 => 59251401850 | 1 => 15903019132 | 2 => -45439412443 | 3 => -17320812537 | 4 => -102173602132 | 5 => 1766304980 | 6 => -85372465283 | 7 => 25484935999 | 8 => -23561689916 | 9 => -211960880663 | 10 => 78605983256 | 11 => 195877409362 | 12 => 98942894331 | 13 => 75957886448 | 14 => 34523027348 | 15 => -39269601010 | 16 => 7153182404 | 17 => -66711972538 | 18 => 70397458512 | 19 => -74083818711 | 20 => -30870996936 | 21 => 98041150322 | _ => 0
  | 12 => match j with | 0 => 60850712895 | 1 => 7912597087 | 2 => -54269564805 | 3 => -4526496441 | 4 => -56301612531 | 5 => 7912597087 | 6 => -54269564805 | 7 => -4526496441 | 8 => -56301612531 | 9 => -86381920750 | 10 => -7179564279 | 11 => 98942894331 | 12 => 76630089473 | 13 => 54518765475 | 14 => 13110720869 | 15 => -39961434319 | 16 => 13110720869 | 17 => -39961434319 | 18 => 83352809240 | 19 => -86381920750 | 20 => -7179564279 | 21 => 98942894331 | _ => 0
  | 13 => match j with | 0 => 57342633584 | 1 => -14844751722 | 2 => -43086830379 | 3 => -6304874441 | 4 => -44611363378 | 5 => -14844751722 | 6 => -43086830379 | 7 => -6304874441 | 8 => -44611363378 | 9 => -63575217505 | 10 => 17199330438 | 11 => 75957886448 | 12 => 54518765475 | 13 => 52200970838 | 14 => 13234690510 | 15 => -8568450396 | 16 => 13234690510 | 17 => -8568450396 | 18 => 37815636372 | 19 => -63575217505 | 20 => 17199330438 | 21 => 75957886448 | _ => 0
  | 14 => match j with | 0 => 10617945008 | 1 => -16113358801 | 2 => -1606771604 | 3 => 2965969736 | 4 => -12000053465 | 5 => 8725952525 | 6 => -17678439990 | 7 => -2936771754 | 8 => -5833767043 | 9 => -61432098823 | 10 => 34098941056 | 11 => 34523027348 | 12 => 13110720869 | 13 => 13234690510 | 14 => 35493629117 | 15 => 27021545502 | 16 => -27330045701 | 17 => -31773420574 | 18 => 3095768046 | 19 => 20927237537 | 20 => -15484884556 | 21 => 7153182404 | _ => 0
  | 15 => match j with | 0 => 3878988118 | 1 => -50054346521 | 2 => 25669912018 | 3 => -6410645164 | 4 => 12090197999 | 5 => -27339985463 | 6 => 9930807140 | 7 => -10970371882 | 8 => 19473310649 | 9 => 19682698211 | 10 => 47449120860 | 11 => -39269601010 | 12 => -39961434319 | 13 => -8568450396 | 14 => 27021545502 | 15 => 83668313001 | 16 => -31773420574 | 17 => 28604775075 | 18 => -59519609620 | 19 => 98925503699 | 20 => -818712092 | 21 => -66711972538 | _ => 0
  | 16 => match j with | 0 => 10617945008 | 1 => 8725952525 | 2 => -17678439990 | 3 => -2936771754 | 4 => -5833767043 | 5 => -16113358801 | 6 => -1606771604 | 7 => 2965969736 | 8 => -12000053465 | 9 => 20927237537 | 10 => -15484884556 | 11 => 7153182404 | 12 => 13110720869 | 13 => 13234690510 | 14 => -27330045701 | 15 => -31773420574 | 16 => 35493629117 | 17 => 27021545502 | 18 => 3095768046 | 19 => -61432098823 | 20 => 34098941056 | 21 => 34523027348 | _ => 0
  | 17 => match j with | 0 => 3878988118 | 1 => -27339985463 | 2 => 9930807140 | 3 => -10970371882 | 4 => 19473310649 | 5 => -50054346521 | 6 => 25669912018 | 7 => -6410645164 | 8 => 12090197999 | 9 => 98925503699 | 10 => -818712092 | 11 => -66711972538 | 12 => -39961434319 | 13 => -8568450396 | 14 => -31773420574 | 15 => 28604775075 | 16 => 27021545502 | 17 => 83668313001 | 18 => -59519609620 | 19 => 19682698211 | 20 => 47449120860 | 21 => -39269601010 | _ => 0
  | 18 => match j with | 0 => 86991547592 | 1 => 29757522872 | 2 => -62899557700 | 3 => -19228519442 | 4 => -74862761252 | 5 => 29757522872 | 6 => -62899557700 | 7 => -19228519442 | 8 => -74862761252 | 9 => -36840880400 | 10 => -86476228240 | 11 => 70397458512 | 12 => 83352809240 | 13 => 37815636372 | 14 => 3095768046 | 15 => -59519609620 | 16 => 3095768046 | 17 => -59519609620 | 18 => 176587346262 | 19 => -36840880400 | 20 => -86476228240 | 21 => 70397458512 | _ => 0
  | 19 => match j with | 0 => -24285850551 | 1 => -20005719485 | 2 => 80134786974 | 3 => -38167214048 | 4 => -7204642767 | 5 => -16961318053 | 6 => 19718453174 | 7 => 8053168760 | 8 => 91316093225 | 9 => 39926166565 | 10 => 44455215965 | 11 => -74083818711 | 12 => -86381920750 | 13 => -63575217505 | 14 => 20927237537 | 15 => 98925503699 | 16 => -61432098823 | 17 => 19682698211 | 18 => -36840880400 | 19 => 269477840709 | 20 => -125450039955 | 21 => -211960880663 | _ => 0
  | 20 => match j with | 0 => -18908233524 | 1 => -27771481460 | 2 => -16338921467 | 3 => 32443058679 | 4 => 56707233740 | 5 => -21978885336 | 6 => 30323726593 | 7 => -9413357277 | 8 => -26168861240 | 9 => 44455215965 | 10 => 8810957618 | 11 => -30870996936 | 12 => -7179564279 | 13 => 17199330438 | 14 => -15484884556 | 15 => -818712092 | 16 => 34098941056 | 17 => 47449120860 | 18 => -86476228240 | 19 => -125450039955 | 20 => 138504984794 | 21 => 78605983256 | _ => 0
  | 21 => match j with | 0 => 59251401850 | 1 => 1766304980 | 2 => -85372465283 | 3 => 25484935999 | 4 => -23561689916 | 5 => 15903019132 | 6 => -45439412443 | 7 => -17320812537 | 8 => -102173602132 | 9 => -74083818711 | 10 => -30870996936 | 11 => 98041150322 | 12 => 98942894331 | 13 => 75957886448 | 14 => 7153182404 | 15 => -66711972538 | 16 => 34523027348 | 17 => -39269601010 | 18 => 70397458512 | 19 => -211960880663 | 20 => 78605983256 | 21 => 195877409362 | _ => 0
  | _ => 0
private lemma hQeq_b3_mono_e_r1_0 : ∀ i j : Fin 22, evalPairs [(9, (fun i => match i with | 0 => 493 | 1 => -573 | 2 => -16 | 3 => 458 | 4 => 673 | 5 => -573 | 6 => -16 | 7 => 458 | 8 => 673 | 9 => 11 | 10 => -899 | 11 => 953 | 12 => -1000 | 13 => -961 | 14 => 905 | 15 => 223 | 16 => 905 | 17 => 223 | 18 => -228 | 19 => 11 | 20 => -899 | 21 => 953 | _ => 0)), (84, (fun i => match i with | 0 => 877 | 1 => 641 | 2 => -198 | 3 => -45 | 4 => -360 | 5 => 641 | 6 => -198 | 7 => -45 | 8 => -360 | 9 => -507 | 10 => -371 | 11 => -62 | 12 => -132 | 13 => -1000 | 14 => -702 | 15 => 535 | 16 => -702 | 17 => 535 | 18 => -971 | 19 => -507 | 20 => -371 | 21 => -62 | _ => 0)), (97, (fun i => match i with | 1 => 481 | 2 => -399 | 3 => -143 | 4 => 173 | 5 => -481 | 6 => 399 | 7 => 143 | 8 => -173 | 9 => 140 | 10 => -730 | 11 => 1000 | 14 => 329 | 15 => 342 | 16 => -329 | 17 => -342 | 19 => -140 | 20 => 730 | 21 => -1000 | _ => 0)), (220, (fun i => match i with | 0 => 432 | 1 => 115 | 2 => -551 | 3 => -273 | 4 => 336 | 5 => 115 | 6 => -551 | 7 => -273 | 8 => 336 | 9 => -523 | 10 => -22 | 11 => -956 | 12 => 514 | 13 => -219 | 14 => 1000 | 15 => -156 | 16 => 1000 | 17 => -156 | 18 => -234 | 19 => -523 | 20 => -22 | 21 => -956 | _ => 0)), (19927, (fun i => match i with | 1 => 653 | 2 => 85 | 3 => -563 | 4 => -687 | 5 => -653 | 6 => -85 | 7 => 563 | 8 => 687 | 9 => 256 | 10 => 120 | 11 => 452 | 14 => -1000 | 15 => -917 | 16 => 1000 | 17 => 917 | 19 => -256 | 20 => -120 | 21 => -452 | _ => 0)), (44386, (fun i => match i with | 0 => 1000 | 1 => -856 | 2 => -326 | 3 => -307 | 4 => -420 | 5 => -856 | 6 => -326 | 7 => -307 | 8 => -420 | 9 => 360 | 10 => 396 | 11 => 10 | 12 => 72 | 13 => 536 | 14 => 113 | 15 => 850 | 16 => 113 | 17 => 850 | 18 => -223 | 19 => 360 | 20 => 396 | 21 => 10 | _ => 0)), (106505, (fun i => match i with | 0 => 447 | 1 => 119 | 2 => -165 | 3 => -201 | 4 => -283 | 5 => 119 | 6 => -165 | 7 => -201 | 8 => -283 | 9 => 530 | 10 => -791 | 11 => -253 | 12 => 121 | 13 => -77 | 14 => -83 | 15 => -111 | 16 => -83 | 17 => -111 | 18 => 1000 | 19 => 530 | 20 => -791 | 21 => -253 | _ => 0)), (113468, (fun i => match i with | 1 => 16 | 2 => 270 | 3 => -229 | 4 => -465 | 5 => -16 | 6 => -270 | 7 => 229 | 8 => 465 | 9 => -1000 | 10 => 754 | 11 => 628 | 14 => 318 | 15 => 308 | 16 => -318 | 17 => -308 | 19 => 1000 | 20 => -754 | 21 => -628 | _ => 0)), (139928, (fun i => match i with | 0 => 507 | 1 => 89 | 2 => -499 | 3 => -9 | 4 => -502 | 5 => 89 | 6 => -499 | 7 => -9 | 8 => -502 | 9 => -922 | 10 => 17 | 11 => 1000 | 12 => 731 | 13 => 526 | 14 => 134 | 15 => -403 | 16 => 134 | 17 => -403 | 18 => 696 | 19 => -922 | 20 => 17 | 21 => 1000 | _ => 0))] i.val j.val = Q_b3_mono_e_r1_0 i.val j.val := by decide +kernel
private lemma hQsym_b3_mono_e_r1_0 : ∀ i j : Fin 22, Q_b3_mono_e_r1_0 i.val j.val = Q_b3_mono_e_r1_0 j.val i.val := by decide +kernel
private def Q_b3_mono_e_r3_000_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 10005312 | 1 => -23427072 | 2 => -6588864 | 3 => -6588864 | 4 => 2165784 | 5 => -6588864 | 6 => 2165784 | 7 => 2165784 | 8 => 30504000 | 9 => -23427072 | 10 => -6588864 | 11 => -6588864 | 12 => 2165784 | 13 => -6588864 | 14 => 2165784 | 15 => 2165784 | 16 => 30504000 | _ => 0
  | 1 => match j with | 0 => -23427072 | 1 => 54853632 | 2 => 15427584 | 3 => 15427584 | 4 => -5071104 | 5 => 15427584 | 6 => -5071104 | 7 => -5071104 | 8 => -71424000 | 9 => 54853632 | 10 => 15427584 | 11 => 15427584 | 12 => -5071104 | 13 => 15427584 | 14 => -5071104 | 15 => -5071104 | 16 => -71424000 | _ => 0
  | 2 => match j with | 0 => -6588864 | 1 => 15427584 | 2 => 4339008 | 3 => 4339008 | 4 => -1426248 | 5 => 4339008 | 6 => -1426248 | 7 => -1426248 | 8 => -20088000 | 9 => 15427584 | 10 => 4339008 | 11 => 4339008 | 12 => -1426248 | 13 => 4339008 | 14 => -1426248 | 15 => -1426248 | 16 => -20088000 | _ => 0
  | 3 => match j with | 0 => -6588864 | 1 => 15427584 | 2 => 4339008 | 3 => 4339008 | 4 => -1426248 | 5 => 4339008 | 6 => -1426248 | 7 => -1426248 | 8 => -20088000 | 9 => 15427584 | 10 => 4339008 | 11 => 4339008 | 12 => -1426248 | 13 => 4339008 | 14 => -1426248 | 15 => -1426248 | 16 => -20088000 | _ => 0
  | 4 => match j with | 0 => 2165784 | 1 => -5071104 | 2 => -1426248 | 3 => -1426248 | 4 => 468813 | 5 => -1426248 | 6 => 468813 | 7 => 468813 | 8 => 6603000 | 9 => -5071104 | 10 => -1426248 | 11 => -1426248 | 12 => 468813 | 13 => -1426248 | 14 => 468813 | 15 => 468813 | 16 => 6603000 | _ => 0
  | 5 => match j with | 0 => -6588864 | 1 => 15427584 | 2 => 4339008 | 3 => 4339008 | 4 => -1426248 | 5 => 4339008 | 6 => -1426248 | 7 => -1426248 | 8 => -20088000 | 9 => 15427584 | 10 => 4339008 | 11 => 4339008 | 12 => -1426248 | 13 => 4339008 | 14 => -1426248 | 15 => -1426248 | 16 => -20088000 | _ => 0
  | 6 => match j with | 0 => 2165784 | 1 => -5071104 | 2 => -1426248 | 3 => -1426248 | 4 => 468813 | 5 => -1426248 | 6 => 468813 | 7 => 468813 | 8 => 6603000 | 9 => -5071104 | 10 => -1426248 | 11 => -1426248 | 12 => 468813 | 13 => -1426248 | 14 => 468813 | 15 => 468813 | 16 => 6603000 | _ => 0
  | 7 => match j with | 0 => 2165784 | 1 => -5071104 | 2 => -1426248 | 3 => -1426248 | 4 => 468813 | 5 => -1426248 | 6 => 468813 | 7 => 468813 | 8 => 6603000 | 9 => -5071104 | 10 => -1426248 | 11 => -1426248 | 12 => 468813 | 13 => -1426248 | 14 => 468813 | 15 => 468813 | 16 => 6603000 | _ => 0
  | 8 => match j with | 0 => 30504000 | 1 => -71424000 | 2 => -20088000 | 3 => -20088000 | 4 => 6603000 | 5 => -20088000 | 6 => 6603000 | 7 => 6603000 | 8 => 93000000 | 9 => -71424000 | 10 => -20088000 | 11 => -20088000 | 12 => 6603000 | 13 => -20088000 | 14 => 6603000 | 15 => 6603000 | 16 => 93000000 | _ => 0
  | 9 => match j with | 0 => -23427072 | 1 => 54853632 | 2 => 15427584 | 3 => 15427584 | 4 => -5071104 | 5 => 15427584 | 6 => -5071104 | 7 => -5071104 | 8 => -71424000 | 9 => 54853632 | 10 => 15427584 | 11 => 15427584 | 12 => -5071104 | 13 => 15427584 | 14 => -5071104 | 15 => -5071104 | 16 => -71424000 | _ => 0
  | 10 => match j with | 0 => -6588864 | 1 => 15427584 | 2 => 4339008 | 3 => 4339008 | 4 => -1426248 | 5 => 4339008 | 6 => -1426248 | 7 => -1426248 | 8 => -20088000 | 9 => 15427584 | 10 => 4339008 | 11 => 4339008 | 12 => -1426248 | 13 => 4339008 | 14 => -1426248 | 15 => -1426248 | 16 => -20088000 | _ => 0
  | 11 => match j with | 0 => -6588864 | 1 => 15427584 | 2 => 4339008 | 3 => 4339008 | 4 => -1426248 | 5 => 4339008 | 6 => -1426248 | 7 => -1426248 | 8 => -20088000 | 9 => 15427584 | 10 => 4339008 | 11 => 4339008 | 12 => -1426248 | 13 => 4339008 | 14 => -1426248 | 15 => -1426248 | 16 => -20088000 | _ => 0
  | 12 => match j with | 0 => 2165784 | 1 => -5071104 | 2 => -1426248 | 3 => -1426248 | 4 => 468813 | 5 => -1426248 | 6 => 468813 | 7 => 468813 | 8 => 6603000 | 9 => -5071104 | 10 => -1426248 | 11 => -1426248 | 12 => 468813 | 13 => -1426248 | 14 => 468813 | 15 => 468813 | 16 => 6603000 | _ => 0
  | 13 => match j with | 0 => -6588864 | 1 => 15427584 | 2 => 4339008 | 3 => 4339008 | 4 => -1426248 | 5 => 4339008 | 6 => -1426248 | 7 => -1426248 | 8 => -20088000 | 9 => 15427584 | 10 => 4339008 | 11 => 4339008 | 12 => -1426248 | 13 => 4339008 | 14 => -1426248 | 15 => -1426248 | 16 => -20088000 | _ => 0
  | 14 => match j with | 0 => 2165784 | 1 => -5071104 | 2 => -1426248 | 3 => -1426248 | 4 => 468813 | 5 => -1426248 | 6 => 468813 | 7 => 468813 | 8 => 6603000 | 9 => -5071104 | 10 => -1426248 | 11 => -1426248 | 12 => 468813 | 13 => -1426248 | 14 => 468813 | 15 => 468813 | 16 => 6603000 | _ => 0
  | 15 => match j with | 0 => 2165784 | 1 => -5071104 | 2 => -1426248 | 3 => -1426248 | 4 => 468813 | 5 => -1426248 | 6 => 468813 | 7 => 468813 | 8 => 6603000 | 9 => -5071104 | 10 => -1426248 | 11 => -1426248 | 12 => 468813 | 13 => -1426248 | 14 => 468813 | 15 => 468813 | 16 => 6603000 | _ => 0
  | 16 => match j with | 0 => 30504000 | 1 => -71424000 | 2 => -20088000 | 3 => -20088000 | 4 => 6603000 | 5 => -20088000 | 6 => 6603000 | 7 => 6603000 | 8 => 93000000 | 9 => -71424000 | 10 => -20088000 | 11 => -20088000 | 12 => 6603000 | 13 => -20088000 | 14 => 6603000 | 15 => 6603000 | 16 => 93000000 | _ => 0
  | _ => 0
private lemma hQeq_b3_mono_e_r3_000_000 : ∀ i j : Fin 17, evalPairs [(93, (fun i => match i with | 0 => 328 | 1 => -768 | 2 => -216 | 3 => -216 | 4 => 71 | 5 => -216 | 6 => 71 | 7 => 71 | 8 => 1000 | 9 => -768 | 10 => -216 | 11 => -216 | 12 => 71 | 13 => -216 | 14 => 71 | 15 => 71 | 16 => 1000 | _ => 0))] i.val j.val = Q_b3_mono_e_r3_000_000 i.val j.val := by decide +kernel
private lemma hQsym_b3_mono_e_r3_000_000 : ∀ i j : Fin 17, Q_b3_mono_e_r3_000_000 i.val j.val = Q_b3_mono_e_r3_000_000 j.val i.val := by decide +kernel
private def Q_b3_mono_e_r3_001_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 147314288505 | 1 => -52201013103 | 2 => 40943286363 | 3 => -172071138855 | 4 => -172071138855 | 5 => -28843374156 | 6 => -11270937300 | 7 => -93302248224 | 8 => 56061246936 | 9 => 2082976149 | 10 => 56061246936 | 11 => 2082976149 | 12 => -6135730461 | 13 => -295155548922 | _ => 0
  | 1 => match j with | 0 => -52201013103 | 1 => 18578304945 | 2 => -14649474249 | 3 => 61037277741 | 4 => 61037277741 | 5 => 10355623848 | 6 => 3913275816 | 7 => 33041801160 | 8 => -19911891852 | 9 => -712917747 | 10 => -19911891852 | 11 => -712917747 | 12 => 2272039119 | 13 => 104685977394 | _ => 0
  | 2 => match j with | 0 => 40943286363 | 1 => -14649474249 | 2 => 11626043043 | 3 => -47935175871 | 4 => -47935175871 | 5 => -8252211426 | 6 => -2991751206 | 7 => -25896743292 | 8 => 15662448030 | 9 => 534922959 | 10 => 15662448030 | 11 => 534922959 | 12 => -1876226877 | 13 => -82202871000 | _ => 0
  | 3 => match j with | 0 => -172071138855 | 1 => 61037277741 | 2 => -47935175871 | 3 => 229611260250 | 4 => 172465971900 | 5 => 33796910202 | 6 => 13101594990 | 7 => 108966393228 | 8 => -21937345437 | 9 => -71262937683 | 10 => -109101122607 | 11 => 66436552317 | 12 => 7243921377 | 13 => 344834376744 | _ => 0
  | 4 => match j with | 0 => -172071138855 | 1 => 61037277741 | 2 => -47935175871 | 3 => 172465971900 | 4 => 229611260250 | 5 => 33796910202 | 6 => 13101594990 | 7 => 108966393228 | 8 => -109101122607 | 9 => 66436552317 | 10 => -21937345437 | 11 => -71262937683 | 12 => 7243921377 | 13 => 344834376744 | _ => 0
  | 5 => match j with | 0 => -28843374156 | 1 => 10355623848 | 2 => -8252211426 | 3 => 33796910202 | 4 => 33796910202 | 5 => 5872707282 | 6 => 2072207622 | 7 => 18234742884 | 8 => -11054174730 | 9 => -365776188 | 10 => -11054174730 | 11 => -365776188 | 12 => 1364714694 | 13 => 57952266990 | _ => 0
  | 6 => match j with | 0 => -11270937300 | 1 => 3913275816 | 2 => -2991751206 | 3 => 13101594990 | 4 => 13101594990 | 5 => 2072207622 | 6 => 942718530 | 7 => 7158426828 | 8 => -4242822702 | 9 => -184489188 | 10 => -4242822702 | 11 => -184489188 | 12 => 371862162 | 13 => 22485228954 | _ => 0
  | 7 => match j with | 0 => -93302248224 | 1 => 33041801160 | 2 => -25896743292 | 3 => 108966393228 | 4 => 108966393228 | 5 => 18234742884 | 6 => 7158426828 | 7 => 59098387080 | 8 => -35495176116 | 9 => -1325489376 | 10 => -35495176116 | 11 => -1325489376 | 12 => 3861912852 | 13 => 186914226252 | _ => 0
  | 8 => match j with | 0 => 56061246936 | 1 => -19911891852 | 2 => 15662448030 | 3 => -21937345437 | 4 => -109101122607 | 5 => -11054174730 | 6 => -4242822702 | 7 => -35495176116 | 8 => 87836692305 | 9 => -104238409920 | 10 => -45114322029 | 11 => 105794788080 | 12 => -2391301962 | 13 => -112378997406 | _ => 0
  | 9 => match j with | 0 => 2082976149 | 1 => -712917747 | 2 => 534922959 | 3 => -71262937683 | 4 => 66436552317 | 5 => -365776188 | 6 => -184489188 | 7 => -1325489376 | 8 => -104238409920 | 9 => 165940303617 | 10 => 105794788080 | 11 => -165865696383 | 12 => -56261961 | 13 => -4143100530 | _ => 0
  | 10 => match j with | 0 => 56061246936 | 1 => -19911891852 | 2 => 15662448030 | 3 => -109101122607 | 4 => -21937345437 | 5 => -11054174730 | 6 => -4242822702 | 7 => -35495176116 | 8 => -45114322029 | 9 => 105794788080 | 10 => 87836692305 | 11 => -104238409920 | 12 => -2391301962 | 13 => -112378997406 | _ => 0
  | 11 => match j with | 0 => 2082976149 | 1 => -712917747 | 2 => 534922959 | 3 => 66436552317 | 4 => -71262937683 | 5 => -365776188 | 6 => -184489188 | 7 => -1325489376 | 8 => 105794788080 | 9 => -165865696383 | 10 => -104238409920 | 11 => 165940303617 | 12 => -56261961 | 13 => -4143100530 | _ => 0
  | 12 => match j with | 0 => -6135730461 | 1 => 2272039119 | 2 => -1876226877 | 3 => 7243921377 | 4 => 7243921377 | 5 => 1364714694 | 6 => 371862162 | 7 => 3861912852 | 8 => -2391301962 | 9 => -56261961 | 10 => -2391301962 | 11 => -56261961 | 12 => 374008131 | 13 => 12411113904 | _ => 0
  | 13 => match j with | 0 => -295155548922 | 1 => 104685977394 | 2 => -82202871000 | 3 => 344834376744 | 4 => 344834376744 | 5 => 57952266990 | 6 => 22485228954 | 7 => 186914226252 | 8 => -112378997406 | 9 => -4143100530 | 10 => -112378997406 | 11 => -4143100530 | 12 => 12411113904 | 13 => 591483888822 | _ => 0
  | _ => 0
private lemma hQeq_b3_mono_e_r3_001_000 : ∀ i j : Fin 14, evalPairs [(198, (fun i => match i with | 0 => 417 | 1 => 491 | 2 => -1000 | 3 => 16 | 4 => 16 | 5 => 985 | 6 => -669 | 7 => -422 | 8 => -209 | 9 => 205 | 10 => -209 | 11 => 205 | 12 => 756 | 13 => -67 | _ => 0)), (165903, (fun i => match i with | 3 => 415 | 4 => -415 | 8 => 633 | 9 => -1000 | 10 => -633 | 11 => 1000 | _ => 0)), (591483, (fun i => match i with | 0 => 499 | 1 => -177 | 2 => 139 | 3 => -583 | 4 => -583 | 5 => -98 | 6 => -38 | 7 => -316 | 8 => 190 | 9 => 7 | 10 => 190 | 11 => 7 | 12 => -21 | 13 => -1000 | _ => 0))] i.val j.val = Q_b3_mono_e_r3_001_000 i.val j.val := by decide +kernel
private lemma hQsym_b3_mono_e_r3_001_000 : ∀ i j : Fin 14, Q_b3_mono_e_r3_001_000 i.val j.val = Q_b3_mono_e_r3_001_000 j.val i.val := by decide +kernel
private def Q_b3_mono_e_r3_001_001 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 184744121090 | 1 => 203667021638 | 2 => 105343382009 | 3 => -48926374368 | 4 => 15112764352 | 5 => -300295443874 | 6 => 7912252304 | 7 => -34678975998 | 8 => -456914690411 | 9 => -186204432079 | 10 => -44944753365 | 11 => -405120372918 | _ => 0
  | 1 => match j with | 0 => 203667021638 | 1 => 617364101438 | 2 => -159292996225 | 3 => -377299758933 | 4 => 414253109641 | 5 => -198927383911 | 6 => -106928203594 | 7 => 19883083206 | 8 => -943096194572 | 9 => -199964854249 | 10 => 160601268072 | 11 => -352109059338 | _ => 0
  | 2 => match j with | 0 => 105343382009 | 1 => -159292996225 | 2 => 253487614193 | 3 => 199078138989 | 4 => -270250730684 | 5 => -264258520045 | 6 => 85788819044 | 7 => -60705922971 | 8 => 47729576602 | 9 => -110206100701 | 10 => -173077013124 | 11 => -297898978758 | _ => 0
  | 3 => match j with | 0 => -48926374368 | 1 => -377299758933 | 2 => 199078138989 | 3 => 279382319322 | 4 => -331324355976 | 5 => -29603436354 | 6 => 93277828380 | 7 => -38851965429 | 8 => 482806170432 | 9 => 44574869853 | 10 => -161099326767 | 11 => 28980421785 | _ => 0
  | 4 => match j with | 0 => 15112764352 | 1 => 414253109641 | 2 => -270250730684 | 3 => -331324355976 | 4 => 403743390128 | 5 => 109247107150 | 6 => -116468167568 | 7 => 55976947293 | 8 => -482237897101 | 9 => -9928520144 | 10 => 209202800328 | 11 => 62743018917 | _ => 0
  | 5 => match j with | 0 => -300295443874 | 1 => -198927383911 | 2 => -264258520045 | 3 => -29603436354 | 4 => 109247107150 | 5 => 533155939612 | 6 => -52076327394 | 7 => 76183270987 | 8 => 594657566290 | 9 => 304904010207 | 10 => 143923900169 | 11 => 691064990149 | _ => 0
  | 6 => match j with | 0 => 7912252304 | 1 => -106928203594 | 2 => 85788819044 | 3 => 93277828380 | 4 => -116468167568 | 5 => -52076327394 | 6 => 34583258134 | 7 => -18694108444 | 8 => 109979191690 | 9 => -9663352916 | 10 => -64021604534 | 11 => -45550752526 | _ => 0
  | 7 => match j with | 0 => -34678975998 | 1 => 19883083206 | 2 => -60705922971 | 3 => -38851965429 | 4 => 55976947293 | 5 => 76183270987 | 6 => -18694108444 | 7 => 15293623148 | 8 => 20752860534 | 9 => 36123849005 | 10 => 39398745268 | 11 => 90392805362 | _ => 0
  | 8 => match j with | 0 => -456914690411 | 1 => -943096194572 | 2 => 47729576602 | 3 => 482806170432 | 4 => -482237897101 | 5 => 594657566290 | 6 => 109979191690 | 7 => 20752860534 | 8 => 1621816014791 | 9 => 454684938796 | 10 => -124311245934 | 11 => 895818553077 | _ => 0
  | 9 => match j with | 0 => -186204432079 | 1 => -199964854249 | 2 => -110206100701 | 3 => 44574869853 | 4 => -9928520144 | 5 => 304904010207 | 6 => -9663352916 | 7 => 36123849005 | 8 => 454684938796 | 9 => 188597882749 | 10 => 47695090114 | 11 => 410190453662 | _ => 0
  | 10 => match j with | 0 => -44944753365 | 1 => 160601268072 | 2 => -173077013124 | 3 => -161099326767 | 4 => 209202800328 | 5 => 143923900169 | 6 => -64021604534 | 7 => 39398745268 | 8 => -124311245934 | 9 => 47695090114 | 10 => 124083455615 | 11 => 149344821763 | _ => 0
  | 11 => match j with | 0 => -405120372918 | 1 => -352109059338 | 2 => -297898978758 | 3 => 28980421785 | 4 => 62743018917 | 5 => 691064990149 | 6 => -45550752526 | 7 => 90392805362 | 8 => 895818553077 | 9 => 410190453662 | 10 => 149344821763 | 11 => 912406249136 | _ => 0
  | _ => 0
private lemma hQeq_b3_mono_e_r3_001_001 : ∀ i j : Fin 12, evalPairs [(186, (fun i => match i with | 0 => 553 | 1 => -773 | 2 => 139 | 3 => 81 | 4 => -826 | 5 => 222 | 6 => -533 | 7 => 180 | 8 => -1000 | 9 => -51 | 10 => 387 | 11 => 776 | _ => 0)), (69, (fun i => match i with | 0 => 73 | 1 => -141 | 2 => -276 | 3 => 296 | 4 => 475 | 5 => -832 | 6 => 650 | 7 => -151 | 8 => -234 | 9 => -350 | 10 => -548 | 11 => 1000 | _ => 0)), (543, (fun i => match i with | 0 => 245 | 1 => 158 | 2 => -90 | 3 => -390 | 4 => -263 | 5 => -8 | 6 => 14 | 7 => 448 | 8 => -161 | 9 => 960 | 10 => -1000 | 11 => 23 | _ => 0)), (320149, (fun i => match i with | 0 => 307 | 1 => -674 | 2 => 886 | 3 => 753 | 4 => -1000 | 5 => -841 | 6 => 312 | 7 => -208 | 8 => 374 | 9 => -324 | 10 => -617 | 11 => -919 | _ => 0)), (1576831, (fun i => match i with | 0 => 313 | 1 => 547 | 2 => 37 | 3 => -249 | 4 => 230 | 5 => -441 | 6 => -46 | 7 => -29 | 8 => -1000 | 9 => -313 | 10 => 32 | 11 => -638 | _ => 0))] i.val j.val = Q_b3_mono_e_r3_001_001 i.val j.val := by decide +kernel
private lemma hQsym_b3_mono_e_r3_001_001 : ∀ i j : Fin 12, Q_b3_mono_e_r3_001_001 i.val j.val = Q_b3_mono_e_r3_001_001 j.val i.val := by decide +kernel
private def Q_b3_mono_e_r3_001_011 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 708750 | 1 => -6347250 | 2 => -220500 | 3 => -7812000 | 4 => -7812000 | 5 => 2157750 | 6 => 3307500 | 7 => -4772250 | 8 => 15750000 | 9 => 15750000 | 10 => 4772250 | _ => 0
  | 1 => match j with | 0 => -6347250 | 1 => 56843150 | 2 => 1974700 | 3 => 69960800 | 4 => 69960800 | 5 => -19323850 | 6 => -29620500 | 7 => 42738150 | 8 => -141050000 | 9 => -141050000 | 10 => -42738150 | _ => 0
  | 2 => match j with | 0 => -220500 | 1 => 1974700 | 2 => 68600 | 3 => 2430400 | 4 => 2430400 | 5 => -671300 | 6 => -1029000 | 7 => 1484700 | 8 => -4900000 | 9 => -4900000 | 10 => -1484700 | _ => 0
  | 3 => match j with | 0 => -7812000 | 1 => 69960800 | 2 => 2430400 | 3 => 391425600 | 4 => -219214400 | 5 => -23783200 | 6 => -36456000 | 7 => 52600800 | 8 => -391903800 | 9 => 44703800 | 10 => -52600800 | _ => 0
  | 4 => match j with | 0 => -7812000 | 1 => 69960800 | 2 => 2430400 | 3 => -219214400 | 4 => 391425600 | 5 => -23783200 | 6 => -36456000 | 7 => 52600800 | 8 => 44703800 | 9 => -391903800 | 10 => -52600800 | _ => 0
  | 5 => match j with | 0 => 2157750 | 1 => -19323850 | 2 => -671300 | 3 => -23783200 | 4 => -23783200 | 5 => 6569150 | 6 => 10069500 | 7 => -14528850 | 8 => 47950000 | 9 => 47950000 | 10 => 14528850 | _ => 0
  | 6 => match j with | 0 => 3307500 | 1 => -29620500 | 2 => -1029000 | 3 => -36456000 | 4 => -36456000 | 5 => 10069500 | 6 => 15435000 | 7 => -22270500 | 8 => 73500000 | 9 => 73500000 | 10 => 22270500 | _ => 0
  | 7 => match j with | 0 => -4772250 | 1 => 42738150 | 2 => 1484700 | 3 => 52600800 | 4 => 52600800 | 5 => -14528850 | 6 => -22270500 | 7 => 32133150 | 8 => -106050000 | 9 => -106050000 | 10 => -32133150 | _ => 0
  | 8 => match j with | 0 => 15750000 | 1 => -141050000 | 2 => -4900000 | 3 => -391903800 | 4 => 44703800 | 5 => 47950000 | 6 => 73500000 | 7 => -106050000 | 8 => 506087217 | 9 => 193912783 | 10 => 106050000 | _ => 0
  | 9 => match j with | 0 => 15750000 | 1 => -141050000 | 2 => -4900000 | 3 => 44703800 | 4 => -391903800 | 5 => 47950000 | 6 => 73500000 | 7 => -106050000 | 8 => 193912783 | 9 => 506087217 | 10 => 106050000 | _ => 0
  | 10 => match j with | 0 => 4772250 | 1 => -42738150 | 2 => -1484700 | 3 => -52600800 | 4 => -52600800 | 5 => 14528850 | 6 => 22270500 | 7 => -32133150 | 8 => 106050000 | 9 => 106050000 | 10 => 32133150 | _ => 0
  | _ => 0
private lemma hQeq_b3_mono_e_r3_001_011 : ∀ i j : Fin 11, evalPairs [(7633, (fun i => match i with | 3 => 200 | 4 => -200 | 8 => -143 | 9 => 143 | _ => 0)), (350, (fun i => match i with | 0 => 45 | 1 => -403 | 2 => -14 | 3 => -496 | 4 => -496 | 5 => 137 | 6 => 210 | 7 => -303 | 8 => 1000 | 9 => 1000 | 10 => 303 | _ => 0))] i.val j.val = Q_b3_mono_e_r3_001_011 i.val j.val := by decide +kernel
private lemma hQsym_b3_mono_e_r3_001_011 : ∀ i j : Fin 11, Q_b3_mono_e_r3_001_011 i.val j.val = Q_b3_mono_e_r3_001_011 j.val i.val := by decide +kernel
private def Q_b3_mono_e_r3_012_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 300945407969 | 1 => 6548560082 | 2 => 33651986026 | 3 => 137706024836 | 4 => -216846903546 | 5 => -11691128792 | 6 => -62606774974 | 7 => -87001195037 | 8 => -60732983254 | 9 => 20202522338 | 10 => -57816549788 | 11 => -21212869319 | _ => 0
  | 1 => match j with | 0 => 6548560082 | 1 => 25157910348 | 2 => 31583245542 | 3 => -21145334648 | 4 => -26603980768 | 5 => 31640342280 | 6 => -7431131904 | 7 => -13106094686 | 8 => -15822581368 | 9 => 37538846538 | 10 => -7957962840 | 11 => -11099139770 | _ => 0
  | 2 => match j with | 0 => 33651986026 | 1 => 31583245542 | 2 => 44520126666 | 3 => -21260995904 | 4 => -47773166670 | 5 => 42863191686 | 6 => -31319514070 | 7 => -15172455200 | 8 => -21775308422 | 9 => 55001893510 | 10 => -32117693370 | 11 => -8887923700 | _ => 0
  | 3 => match j with | 0 => 137706024836 | 1 => -21145334648 | 2 => -21260995904 | 3 => 104180401707 | 4 => -87120413110 | 5 => -48448613828 | 6 => 20138381254 | 7 => -50170907439 | 8 => -21322679194 | 9 => -44364635606 | 10 => 24338020732 | 11 => -16031589261 | _ => 0
  | 4 => match j with | 0 => -216846903546 | 1 => -26603980768 | 2 => -47773166670 | 3 => -87120413110 | 4 => 179948189763 | 5 => -13278059250 | 6 => 28796744421 | 7 => 83160657591 | 8 => 60247176597 | 9 => -38048456207 | 10 => 25195533366 | 11 => 32935852718 | _ => 0
  | 5 => match j with | 0 => -11691128792 | 1 => 31640342280 | 2 => 42863191686 | 3 => -48448613828 | 4 => -13278059250 | 5 => 49752624036 | 6 => -35370380830 | 7 => 4046397586 | 8 => -10941024710 | 9 => 58995663532 | 10 => -37350190740 | 11 => -962950012 | _ => 0
  | 6 => match j with | 0 => -62606774974 | 1 => -7431131904 | 2 => -31319514070 | 3 => 20138381254 | 4 => 28796744421 | 5 => -35370380830 | 6 => 119390176467 | 7 => -31455783399 | 8 => -1953960013 | 9 => -56693419581 | 10 => 121955519882 | 11 => -34115202942 | _ => 0
  | 7 => match j with | 0 => -87001195037 | 1 => -13106094686 | 2 => -15172455200 | 3 => -50170907439 | 4 => 83160657591 | 5 => 4046397586 | 6 => -31455783399 | 7 => 56386142703 | 8 => 33003469057 | 9 => -809710915 | 10 => -34245531386 | 11 => 31549259410 | _ => 0
  | 8 => match j with | 0 => -60732983254 | 1 => -15822581368 | 2 => -21775308422 | 3 => -21322679194 | 4 => 60247176597 | 5 => -10941024710 | 6 => -1953960013 | 7 => 33003469057 | 8 => 23836171955 | 9 => -18079151173 | 10 => -3139359422 | 11 => 17451204898 | _ => 0
  | 9 => match j with | 0 => 20202522338 | 1 => 37538846538 | 2 => 55001893510 | 3 => -44364635606 | 4 => -38048456207 | 5 => 58995663532 | 6 => -56693419581 | 7 => -809710915 | 8 => -18079151173 | 9 => 74420198025 | 10 => -58731932060 | 11 => -157246288 | _ => 0
  | 10 => match j with | 0 => -57816549788 | 1 => -7957962840 | 2 => -32117693370 | 3 => 24338020732 | 4 => 25195533366 | 5 => -37350190740 | 6 => 121955519882 | 7 => -34245531386 | 8 => -3139359422 | 9 => -58731932060 | 10 => 124733509092 | 11 => -35520715288 | _ => 0
  | 11 => match j with | 0 => -21212869319 | 1 => -11099139770 | 2 => -8887923700 | 3 => -16031589261 | 4 => 32935852718 | 5 => -962950012 | 6 => -34115202942 | 7 => 31549259410 | 8 => 17451204898 | 9 => -157246288 | 10 => -35520715288 | 11 => 22311343928 | _ => 0
  | _ => 0
private lemma hQeq_b3_mono_e_r3_012_000 : ∀ i j : Fin 12, evalPairs [(6, (fun i => match i with | 0 => 237 | 1 => 731 | 2 => -146 | 3 => -532 | 4 => -447 | 5 => -569 | 6 => -531 | 7 => 1000 | 8 => 209 | 9 => -200 | 10 => 715 | 11 => -468 | _ => 0)), (146, (fun i => match i with | 0 => 599 | 1 => -217 | 2 => -217 | 3 => -1000 | 4 => 599 | 5 => -217 | 6 => -217 | 7 => -1000 | 8 => 599 | 9 => -217 | 10 => -217 | 11 => -1000 | _ => 0)), (18415, (fun i => match i with | 0 => 648 | 1 => -1000 | 2 => -1000 | 3 => 823 | 4 => 648 | 5 => -1000 | 6 => -1000 | 7 => 823 | 8 => 648 | 9 => -1000 | 10 => -1000 | 11 => 823 | _ => 0)), (95321, (fun i => match i with | 0 => 113 | 1 => -234 | 2 => -428 | 3 => 660 | 4 => -66 | 5 => -572 | 6 => 962 | 7 => -389 | 8 => -46 | 9 => -728 | 10 => 1000 | 11 => -271 | _ => 0)), (291943, (fun i => match i with | 0 => 1000 | 1 => 72 | 2 => 172 | 3 => 414 | 4 => -767 | 5 => 22 | 6 => -209 | 7 => -317 | 8 => -233 | 9 => 137 | 10 => -194 | 11 => -96 | _ => 0))] i.val j.val = Q_b3_mono_e_r3_012_000 i.val j.val := by decide +kernel
private lemma hQsym_b3_mono_e_r3_012_000 : ∀ i j : Fin 12, Q_b3_mono_e_r3_012_000 i.val j.val = Q_b3_mono_e_r3_012_000 j.val i.val := by decide +kernel
private def Q_b3_mono_e_r3_012_001 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 10797843264 | 1 => 27859470360 | 2 => 27859470360 | 3 => -12533136200 | 4 => 8227343600 | 5 => -11065844568 | 6 => -35950970000 | 7 => -12533136200 | 8 => 8227343600 | 9 => -11065844568 | 10 => -35950970000 | _ => 0
  | 1 => match j with | 0 => 27859470360 | 1 => 1589200739822 | 2 => -1272088246316 | 3 => -182887862192 | 4 => 745252239830 | 5 => -19183035000 | 6 => 26093808479 | 7 => 14549066660 | 8 => -639553783502 | 9 => -70683657180 | 10 => -371706113753 | _ => 0
  | 2 => match j with | 0 => 27859470360 | 1 => -1272088246316 | 2 => 1589200739822 | 3 => 14549066660 | 4 => -639553783502 | 5 => -70683657180 | 6 => -371706113753 | 7 => -182887862192 | 8 => 745252239830 | 9 => -19183035000 | 10 => 26093808479 | _ => 0
  | 3 => match j with | 0 => -12533136200 | 1 => -182887862192 | 2 => 14549066660 | 3 => 52420859151 | 4 => -76127762566 | 5 => 20795057377 | 6 => 75658744061 | 7 => 38783514603 | 8 => 19383580610 | 9 => 24343366113 | 10 => 103183834177 | _ => 0
  | 4 => match j with | 0 => 8227343600 | 1 => 745252239830 | 2 => -639553783502 | 3 => -76127762566 | 4 => 353177756778 | 5 => -2044984002 | 6 => 39210317300 | 7 => 19383580610 | 8 => -317306412002 | 9 => -26985448546 | 10 => -152931517360 | _ => 0
  | 5 => match j with | 0 => -11065844568 | 1 => -19183035000 | 2 => -70683657180 | 3 => 20795057377 | 4 => -2044984002 | 5 => 14989134341 | 6 => 55755832863 | 7 => 24343366113 | 8 => -26985448546 | 9 => 14060010973 | 10 => 48623170159 | _ => 0
  | 6 => match j with | 0 => -35950970000 | 1 => 26093808479 | 2 => -371706113753 | 3 => 75658744061 | 4 => 39210317300 | 5 => 55755832863 | 6 => 222102905314 | 7 => 103183834177 | 8 => -152931517360 | 9 => 48623170159 | 10 => 166217266274 | _ => 0
  | 7 => match j with | 0 => -12533136200 | 1 => 14549066660 | 2 => -182887862192 | 3 => 38783514603 | 4 => 19383580610 | 5 => 24343366113 | 6 => 103183834177 | 7 => 52420859151 | 8 => -76127762566 | 9 => 20795057377 | 10 => 75658744061 | _ => 0
  | 8 => match j with | 0 => 8227343600 | 1 => -639553783502 | 2 => 745252239830 | 3 => 19383580610 | 4 => -317306412002 | 5 => -26985448546 | 6 => -152931517360 | 7 => -76127762566 | 8 => 353177756778 | 9 => -2044984002 | 10 => 39210317300 | _ => 0
  | 9 => match j with | 0 => -11065844568 | 1 => -70683657180 | 2 => -19183035000 | 3 => 24343366113 | 4 => -26985448546 | 5 => 14060010973 | 6 => 48623170159 | 7 => 20795057377 | 8 => -2044984002 | 9 => 14989134341 | 10 => 55755832863 | _ => 0
  | 10 => match j with | 0 => -35950970000 | 1 => -371706113753 | 2 => 26093808479 | 3 => 103183834177 | 4 => -152931517360 | 5 => 48623170159 | 6 => 166217266274 | 7 => 75658744061 | 8 => 39210317300 | 9 => 55755832863 | 10 => 222102905314 | _ => 0
  | _ => 0
private lemma hQeq_b3_mono_e_r3_012_001 : ∀ i j : Fin 11, evalPairs [(2, (fun i => match i with | 1 => 582 | 2 => -582 | 3 => 1000 | 4 => -941 | 5 => 502 | 6 => -481 | 7 => -1000 | 8 => 941 | 9 => -502 | 10 => 481 | _ => 0)), (301, (fun i => match i with | 1 => 139 | 2 => -139 | 3 => -134 | 4 => -590 | 5 => -42 | 6 => 1000 | 7 => 134 | 8 => 590 | 9 => 42 | 10 => -1000 | _ => 0)), (169, (fun i => match i with | 0 => 1000 | 1 => 435 | 2 => 435 | 3 => -460 | 4 => -888 | 5 => 92 | 6 => 407 | 7 => -460 | 8 => -888 | 9 => 92 | 10 => 407 | _ => 0)), (4937, (fun i => match i with | 0 => 1000 | 1 => -438 | 2 => -438 | 3 => 661 | 4 => -314 | 5 => -475 | 6 => -593 | 7 => 661 | 8 => -314 | 9 => -475 | 10 => -593 | _ => 0)), (192396, (fun i => match i with | 0 => 172 | 1 => 905 | 2 => 905 | 3 => -475 | 4 => 300 | 5 => -264 | 6 => -1000 | 7 => -475 | 8 => 300 | 9 => -264 | 10 => -1000 | _ => 0)), (1430638, (fun i => match i with | 1 => 1000 | 2 => -1000 | 3 => -69 | 4 => 484 | 5 => 18 | 6 => 139 | 7 => 69 | 8 => -484 | 9 => -18 | 10 => -139 | _ => 0))] i.val j.val = Q_b3_mono_e_r3_012_001 i.val j.val := by decide +kernel
private lemma hQsym_b3_mono_e_r3_012_001 : ∀ i j : Fin 11, Q_b3_mono_e_r3_012_001 i.val j.val = Q_b3_mono_e_r3_012_001 j.val i.val := by decide +kernel
private def Q_b3_mono_e_r3_012_011 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 2650803580 | 1 => 14209944060 | 2 => 6445219369 | 3 => 642554766 | 4 => 12250168376 | 5 => 5408679369 | 6 => -15880547907 | 7 => -8723750152 | 8 => -8351494274 | 9 => -27808703000 | _ => 0
  | 1 => match j with | 0 => 14209944060 | 1 => 107750925315 | 2 => 48294165117 | 3 => 12250168376 | 4 => 105837169315 | 5 => 47264110913 | 6 => -128095340052 | 7 => -69047449824 | 8 => -68694006648 | 9 => -224344135000 | _ => 0
  | 2 => match j with | 0 => 6445219369 | 1 => 48294165117 | 2 => 21794907973 | 3 => 5408679369 | 4 => 47264110913 | 5 => 20992285227 | 6 => -57332060991 | 7 => -30852856474 | 8 => -30802631132 | 9 => -100378520000 | _ => 0
  | 3 => match j with | 0 => 642554766 | 1 => 12250168376 | 2 => 5408679369 | 3 => 2650803580 | 4 => 14209944060 | 5 => 6445219369 | 6 => -15880547907 | 7 => -8351494274 | 8 => -8723750152 | 9 => -27808703000 | _ => 0
  | 4 => match j with | 0 => 12250168376 | 1 => 105837169315 | 2 => 47264110913 | 3 => 14209944060 | 4 => 107750925315 | 5 => 48294165117 | 6 => -128095340052 | 7 => -68694006648 | 8 => -69047449824 | 9 => -224344135000 | _ => 0
  | 5 => match j with | 0 => 5408679369 | 1 => 47264110913 | 2 => 20992285227 | 3 => 6445219369 | 4 => 48294165117 | 5 => 21794907973 | 6 => -57332060991 | 7 => -30802631132 | 8 => -30852856474 | 9 => -100378520000 | _ => 0
  | 6 => match j with | 0 => -15880547907 | 1 => -128095340052 | 2 => -57332060991 | 3 => -15880547907 | 4 => -128095340052 | 5 => -57332060991 | 6 => 153675695738 | 7 => 82627428777 | 8 => 82627428777 | 9 => 269106542000 | _ => 0
  | 7 => match j with | 0 => -8723750152 | 1 => -69047449824 | 2 => -30852856474 | 3 => -8351494274 | 4 => -68694006648 | 5 => -30802631132 | 6 => 82627428777 | 7 => 44500212745 | 8 => 44355959105 | 9 => 144681171000 | _ => 0
  | 8 => match j with | 0 => -8351494274 | 1 => -68694006648 | 2 => -30802631132 | 3 => -8723750152 | 4 => -69047449824 | 5 => -30852856474 | 6 => 82627428777 | 7 => 44355959105 | 8 => 44500212745 | 9 => 144681171000 | _ => 0
  | 9 => match j with | 0 => -27808703000 | 1 => -224344135000 | 2 => -100378520000 | 3 => -27808703000 | 4 => -224344135000 | 5 => -100378520000 | 6 => 269106542000 | 7 => 144681171000 | 8 => 144681171000 | 9 => 471325000000 | _ => 0
  | _ => 0
private lemma hQeq_b3_mono_e_r3_012_011 : ∀ i j : Fin 10, evalPairs [(5, (fun i => match i with | 0 => 994 | 1 => -892 | 2 => 112 | 3 => 994 | 4 => -892 | 5 => 112 | 6 => 129 | 7 => 396 | 8 => 396 | 9 => -1000 | _ => 0)), (11, (fun i => match i with | 0 => 318 | 1 => -501 | 2 => 987 | 3 => 318 | 4 => -501 | 5 => 987 | 6 => -932 | 7 => -792 | 8 => -792 | 9 => 1000 | _ => 0)), (103, (fun i => match i with | 0 => 263 | 1 => 178 | 2 => -1000 | 3 => -263 | 4 => -178 | 5 => 1000 | 7 => -651 | 8 => 651 | _ => 0)), (997, (fun i => match i with | 0 => 1000 | 1 => 978 | 2 => 547 | 3 => -1000 | 4 => -978 | 5 => -547 | 7 => -169 | 8 => 169 | _ => 0)), (471309, (fun i => match i with | 0 => 59 | 1 => 476 | 2 => 213 | 3 => 59 | 4 => 476 | 5 => 213 | 6 => -571 | 7 => -307 | 8 => -307 | 9 => -1000 | _ => 0))] i.val j.val = Q_b3_mono_e_r3_012_011 i.val j.val := by decide +kernel
private lemma hQsym_b3_mono_e_r3_012_011 : ∀ i j : Fin 10, Q_b3_mono_e_r3_012_011 i.val j.val = Q_b3_mono_e_r3_012_011 j.val i.val := by decide +kernel
private def Q_b3_mono_e_u2_one (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 14298527118 | 1 => -12857177780 | 2 => -13834136044 | 3 => 1940285524 | 4 => 2072019320 | 5 => 2527999784 | 6 => 10933736364 | 7 => 11762116724 | 8 => -16826526902 | _ => 0
  | 1 => match j with | 0 => -12857177780 | 1 => 19585359096 | 2 => 21072203944 | 3 => -9776014120 | 4 => -10494483136 | 5 => -12778113488 | 6 => -9834980232 | 7 => -10577720808 | 8 => 25635291268 | _ => 0
  | 2 => match j with | 0 => -13834136044 | 1 => 21072203944 | 2 => 22671924448 | 3 => -10517490412 | 4 => -11290451124 | 5 => -13747287224 | 6 => -10582294920 | 7 => -11381473324 | 8 => 27581423268 | _ => 0
  | 3 => match j with | 0 => 1940285524 | 1 => -9776014120 | 2 => -10517490412 | 3 => 8301697282 | 4 => 8920117290 | 5 => 10857260852 | 6 => 1487100912 | 7 => 1597373122 | 8 => -12797546376 | _ => 0
  | 4 => match j with | 0 => 2072019320 | 1 => -10494483136 | 2 => -11290451124 | 3 => 8920117290 | 4 => 9584617226 | 5 => 11666061828 | 6 => 1588089432 | 7 => 1705833898 | 8 => -13738081148 | _ => 0
  | 5 => match j with | 0 => 2527999784 | 1 => -12778113488 | 2 => -13747287224 | 3 => 10857260852 | 4 => 11666061828 | 5 => 14199526216 | 6 => 1937562528 | 7 => 2081225396 | 8 => -16727526000 | _ => 0
  | 6 => match j with | 0 => 10933736364 | 1 => -9834980232 | 2 => -10582294920 | 3 => 1487100912 | 4 => 1588089432 | 5 => 1937562528 | 6 => 8360764056 | 7 => 8994205488 | 8 => -12871298892 | _ => 0
  | 7 => match j with | 0 => 11762116724 | 1 => -10577720808 | 2 => -11381473324 | 3 => 1597373122 | 4 => 1705833898 | 5 => 2081225396 | 6 => 8994205488 | 7 => 9675639426 | 8 => -13843342120 | _ => 0
  | 8 => match j with | 0 => -16826526902 | 1 => 25635291268 | 2 => 27581423268 | 3 => -12797546376 | 4 => -13738081148 | 5 => -16727526000 | 6 => -12871298892 | 7 => -13843342120 | 8 => 33554052902 | _ => 0
  | _ => 0
private lemma hQeq_b3_mono_e_u2_one : ∀ i j : Fin 9, evalPairs [(5878, (fun i => match i with | 0 => 997 | 1 => 2 | 2 => 2 | 3 => -764 | 4 => -822 | 5 => -1000 | 6 => 762 | 7 => 820 | 8 => 3 | _ => 0)), (33554, (fun i => match i with | 0 => 502 | 1 => -764 | 2 => -822 | 3 => 381 | 4 => 409 | 5 => 498 | 6 => 384 | 7 => 413 | 8 => -1000 | _ => 0))] i.val j.val = Q_b3_mono_e_u2_one i.val j.val := by decide +kernel
private lemma hQsym_b3_mono_e_u2_one : ∀ i j : Fin 9, Q_b3_mono_e_u2_one i.val j.val = Q_b3_mono_e_u2_one j.val i.val := by decide +kernel
private def coeff_b3_mono_e_floor (r3 r4 : Fin 3) : ℤ :=
  (match r3.val with | 0 => (match r4.val with | 0 => 9091232 | 1 => 2420344 | _ => 0) | 1 => (match r4.val with | 0 => 0 | 1 => 4889839 | _ => 0) | _ => 0)
private lemma hnn_b3_mono_e_floor : ∀ r3 r4 : Fin 3, 0 ≤ coeff_b3_mono_e_floor r3 r4 := by decide +kernel
private def coeff_b3_mono_e_cb00 (c2 c3 : Fin 3) (ac ad bc bd cd : Bool) : ℤ :=
  (match c2.val with | 0 => 0 | 1 => (match c3.val with | 0 => 0 | 1 => 0 | _ => (if ac then 0 else (if ad then 0 else (if bc then 0 else (if bd then (if cd then 0 else 370956261) else 0))))) | _ => 0)
private lemma hnn_b3_mono_e_cb00 : ∀ c2 c3 : Fin 3, ∀ ac ad bc bd cd : Bool, 0 ≤ coeff_b3_mono_e_cb00 c2 c3 ac ad bc bd cd := by decide +kernel
private def coeff_b3_mono_e_cb01 (c2 c3 : Fin 3) (ac ad bc bd cd : Bool) : ℤ :=
  (match c2.val with | 0 => (match c3.val with | 0 => 0 | 1 => (if ac then 0 else (if ad then (if bc then (if bd then 0 else (if cd then 726721943 else 0)) else 0) else 0)) | _ => 0) | 1 => 0 | _ => (match c3.val with | 0 => 0 | 1 => 0 | _ => (if ac then 0 else (if ad then (if bc then (if bd then 0 else (if cd then 0 else 119401671)) else 0) else 0))))
private lemma hnn_b3_mono_e_cb01 : ∀ c2 c3 : Fin 3, ∀ ac ad bc bd cd : Bool, 0 ≤ coeff_b3_mono_e_cb01 c2 c3 ac ad bc bd cd := by decide +kernel
private def coeff_b3_mono_e_q0ab01 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => 0 | 1 => 0 | _ => (if rae then 0 else (if rbe then 4121182 else 0)))
private lemma hnn_b3_mono_e_q0ab01 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_b3_mono_e_q0ab01 re rae rbe := by decide +kernel
private def c_b3_mono_e_de00s (g : CG5) : ℤ :=
  t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 Q_b3_mono_e_r3_000_000 g +
  t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_b3_mono_e_r3_001_000 g +
  t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_b3_mono_e_r3_001_001 g +
  t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_b3_mono_e_r3_001_011 g +
  (46340482 : ℤ) * t_b3_q0 0 0 0 g +
  (7086248263 : ℤ) * t_b3_q3a 0 0 0 g
private def c_b3_mono_e_de00a (_g : CG5) : ℤ := 0
private def c_b3_mono_e_de01s (g : CG5) : ℤ :=
  t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_b3_mono_e_r3_012_000 g +
  t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_b3_mono_e_r3_012_001 g +
  t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_b3_mono_e_r3_012_011 g
private def c_b3_mono_e_de01a (_g : CG5) : ℤ := 0
private def c_b3_mono_e_cd00s (g : CG5) : ℤ :=
  t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_b3_mono_e_cb_r2_00 g +
  t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 Q_b3_mono_e_deg_r2_00_0 g
private def c_b3_mono_e_cd00a (g : CG5) : ℤ :=
  t_cb_tree 0 coeff_b3_mono_e_cb00 g
private def c_b3_mono_e_cd01s (g : CG5) : ℤ :=
  t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_b3_mono_e_cb_r2_01 g +
  t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_b3_mono_e_deg_r2_01_0 g +
  t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_b3_mono_e_deg_r2_01_1 g +
  t_q0_ab_tree 1 coeff_b3_mono_e_q0ab01 g
private def c_b3_mono_e_cd01a (g : CG5) : ℤ :=
  t_cb_tree 1 coeff_b3_mono_e_cb01 g
private lemma c_b3_mono_e_de00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_mono_e_de00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_mono_e_de00s, t_b3_q0, t_b3_q3a, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hb, hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_b3_mono_e_de00s, t_b3_q0, t_b3_q3a, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hb, hbn]
private lemma c_b3_mono_e_de00a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_mono_e_de00a x = 0 := by
  rfl
private lemma c_b3_mono_e_de01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_mono_e_de01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_mono_e_de01s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_b3_mono_e_de01s, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_mono_e_de01a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_mono_e_de01a x = 0 := by
  rfl
private lemma c_b3_mono_e_cd00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_mono_e_cd00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_mono_e_cd00s, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_b3_mono_e_cd00s, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_mono_e_cd00a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_mono_e_cd00a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_mono_e_cd00a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_b3_mono_e_cd00a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_mono_e_cd01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_mono_e_cd01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_mono_e_cd01s, t_q0_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_b3_mono_e_cd01s, t_q0_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_mono_e_cd01a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_mono_e_cd01a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_mono_e_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_b3_mono_e_cd01a, t_cb_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_mono_e_de00s_sym (x : CG5) : c_b3_mono_e_de00s (swap34CG5 x) = c_b3_mono_e_de00s x := by
  dsimp only [c_b3_mono_e_de00s]
  have hs_0 : t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 Q_b3_mono_e_r3_000_000 (swap34CG5 x) = t_sos_r3_mat 0 0 0 false false false idx_r3_000_000 Q_b3_mono_e_r3_000_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_mono_e_r3_000_000 ⟨_, idx_r3_000_000_lt _ _ _ _⟩ ⟨_, idx_r3_000_000_lt _ _ _ _⟩
    · rfl
  have hs_1 : t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_b3_mono_e_r3_001_000 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_b3_mono_e_r3_001_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_mono_e_r3_001_000 ⟨_, idx_r3_001_000_lt _ _ _ _⟩ ⟨_, idx_r3_001_000_lt _ _ _ _⟩
    · rfl
  have hs_2 : t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_b3_mono_e_r3_001_001 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_b3_mono_e_r3_001_001 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_mono_e_r3_001_001 ⟨_, idx_r3_001_001_lt _ _ _ _⟩ ⟨_, idx_r3_001_001_lt _ _ _ _⟩
    · rfl
  have hs_3 : t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_b3_mono_e_r3_001_011 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_b3_mono_e_r3_001_011 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_mono_e_r3_001_011 ⟨_, idx_r3_001_011_lt _ _ _ _⟩ ⟨_, idx_r3_001_011_lt _ _ _ _⟩
    · rfl
  have hs_4 : (46340482 : ℤ) * t_b3_q0 0 0 0 (swap34CG5 x) = (46340482 : ℤ) * t_b3_q0 0 0 0 x := by
    dsimp only [t_b3_q0, swap34CG5]; congr 1; split_ifs <;> first | rfl | exact q0_kern_comm _ _ _
  have hs_5 : (7086248263 : ℤ) * t_b3_q3a 0 0 0 (swap34CG5 x) = (7086248263 : ℤ) * t_b3_q3a 0 0 0 x := by
    dsimp only [t_b3_q3a, swap34CG5]; congr 1; split_ifs <;> first | rfl | exact q3a_kern_comm _ _ _
  rw [hs_0, hs_1, hs_2, hs_3, hs_4, hs_5]
private lemma c_b3_mono_e_de01s_sym (x : CG5) : c_b3_mono_e_de01s (swap34CG5 x) = c_b3_mono_e_de01s x := by
  dsimp only [c_b3_mono_e_de01s]
  have hs_0 : t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_b3_mono_e_r3_012_000 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_b3_mono_e_r3_012_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_mono_e_r3_012_000 ⟨_, idx_r3_012_000_lt _ _ _ _⟩ ⟨_, idx_r3_012_000_lt _ _ _ _⟩
    · rfl
  have hs_1 : t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_b3_mono_e_r3_012_001 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_b3_mono_e_r3_012_001 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_mono_e_r3_012_001 ⟨_, idx_r3_012_001_lt _ _ _ _⟩ ⟨_, idx_r3_012_001_lt _ _ _ _⟩
    · rfl
  have hs_2 : t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_b3_mono_e_r3_012_011 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_b3_mono_e_r3_012_011 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_mono_e_r3_012_011 ⟨_, idx_r3_012_011_lt _ _ _ _⟩ ⟨_, idx_r3_012_011_lt _ _ _ _⟩
    · rfl
  rw [hs_0, hs_1, hs_2]
private lemma c_b3_mono_e_cd00s_sym (x : CG5) : c_b3_mono_e_cd00s (swap23CG5 x) = c_b3_mono_e_cd00s x := by
  dsimp only [c_b3_mono_e_cd00s]
  have hs_0 : t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_b3_mono_e_cb_r2_00 (swap23CG5 x) = t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_b3_mono_e_cb_r2_00 x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_mono_e_cb_r2_00 ⟨_, idx_cb_r2_00_lt _ _ _⟩ ⟨_, idx_cb_r2_00_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 Q_b3_mono_e_deg_r2_00_0 (swap23CG5 x) = t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 Q_b3_mono_e_deg_r2_00_0 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_mono_e_deg_r2_00_0 ⟨_, idx_deg_r2_00_0_lt _ _ _⟩ ⟨_, idx_deg_r2_00_0_lt _ _ _⟩)
  rw [hs_0, hs_1]
private lemma c_b3_mono_e_cd01s_sym (x : CG5) : c_b3_mono_e_cd01s (swap23CG5 x) = c_b3_mono_e_cd01s x := by
  dsimp only [c_b3_mono_e_cd01s]
  have hs_0 : t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_b3_mono_e_cb_r2_01 (swap23CG5 x) = t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_b3_mono_e_cb_r2_01 x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_mono_e_cb_r2_01 ⟨_, idx_cb_r2_01_lt _ _ _⟩ ⟨_, idx_cb_r2_01_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_b3_mono_e_deg_r2_01_0 (swap23CG5 x) = t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_b3_mono_e_deg_r2_01_0 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_mono_e_deg_r2_01_0 ⟨_, idx_deg_r2_01_0_lt _ _ _⟩ ⟨_, idx_deg_r2_01_0_lt _ _ _⟩)
  have hs_2 : t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_b3_mono_e_deg_r2_01_1 (swap23CG5 x) = t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_b3_mono_e_deg_r2_01_1 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_mono_e_deg_r2_01_1 ⟨_, idx_deg_r2_01_1_lt _ _ _⟩ ⟨_, idx_deg_r2_01_1_lt _ _ _⟩)
  have hs_3 : t_q0_ab_tree 1 coeff_b3_mono_e_q0ab01 (swap23CG5 x) = t_q0_ab_tree 1 coeff_b3_mono_e_q0ab01 x := by
    dsimp only [t_q0_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q0_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3]
private def cert_b3_mono_e (g : CG5) : ℤ :=
  (767943 : ℤ) * t_e_ge 130 1000 g + t_sos_u2_one_mat Q_b3_mono_e_u2_one g + t_sos_r1_0_mat Q_b3_mono_e_r1_0 g + t_floor_tree coeff_b3_mono_e_floor g + ((c_b3_mono_e_de00s g + c_b3_mono_e_de00a g) + (c_b3_mono_e_de01s g + c_b3_mono_e_de01a g)) + ((c_b3_mono_e_cd00s g + c_b3_mono_e_cd00a g) + (c_b3_mono_e_cd01s g + c_b3_mono_e_cd01a g))
private def symFast_b3_mono_e (g : CG5) : ℤ :=
  (767943 : ℤ) * (72 * eCount g * 1000 - 1440 * 130) + sum_u2_fast Q_b3_mono_e_u2_one g + sum_r1_fast Q_b3_mono_e_r1_0 g + sum_floor_fast coeff_b3_mono_e_floor g + sum_de_fast c_b3_mono_e_de00s c_b3_mono_e_de00a c_b3_mono_e_de01s c_b3_mono_e_de01a g + sum_cd_fast c_b3_mono_e_cd00s c_b3_mono_e_cd00a c_b3_mono_e_cd01s c_b3_mono_e_cd01a g
private lemma symEval720_cert_b3_mono_e_eq (g : CG5) : symEval720 cert_b3_mono_e g = symFast_b3_mono_e g := by
  unfold cert_b3_mono_e symFast_b3_mono_e
  rw [symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_const_mul]
  rw [symEval720_t_e_ge 130 1000 g, symEval720_u2_mat Q_b3_mono_e_u2_one hQsym_b3_mono_e_u2_one g, symEval720_r1_mat Q_b3_mono_e_r1_0 hQsym_b3_mono_e_r1_0 g, symEval720_floor_tree coeff_b3_mono_e_floor g, symEval720_de_fast c_b3_mono_e_de00s c_b3_mono_e_de00a c_b3_mono_e_de01s c_b3_mono_e_de01a c_b3_mono_e_de00s_zero c_b3_mono_e_de00a_zero c_b3_mono_e_de01s_zero c_b3_mono_e_de01a_zero c_b3_mono_e_de00s_sym c_b3_mono_e_de01s_sym g, symEval720_cd_fast c_b3_mono_e_cd00s c_b3_mono_e_cd00a c_b3_mono_e_cd01s c_b3_mono_e_cd01a c_b3_mono_e_cd00s_zero c_b3_mono_e_cd00a_zero c_b3_mono_e_cd01s_zero c_b3_mono_e_cd01a_zero c_b3_mono_e_cd00s_sym c_b3_mono_e_cd01s_sym g]
private lemma cert_b3_mono_e_neg_0 : ∀ i : Fin 10, symFast_b3_mono_e (canon71 i.val) < 0 := by decide +kernel
private lemma cert_b3_mono_e_neg_1 : ∀ i : Fin 10, symFast_b3_mono_e (canon71 (10 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_mono_e_neg_2 : ∀ i : Fin 10, symFast_b3_mono_e (canon71 (20 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_mono_e_neg_3 : ∀ i : Fin 10, symFast_b3_mono_e (canon71 (30 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_mono_e_neg_4 : ∀ i : Fin 10, symFast_b3_mono_e (canon71 (40 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_mono_e_neg_5 : ∀ i : Fin 10, symFast_b3_mono_e (canon71 (50 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_mono_e_neg_6 : ∀ i : Fin 11, symFast_b3_mono_e (canon71 (60 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_mono_e_neg : ∀ k : Fin 71, symEval720 cert_b3_mono_e (canon71 k.val) < 0 := by
  have h := fin71_of_chunks (fun n => symFast_b3_mono_e (canon71 n) < 0) cert_b3_mono_e_neg_0 cert_b3_mono_e_neg_1 cert_b3_mono_e_neg_2 cert_b3_mono_e_neg_3 cert_b3_mono_e_neg_4 cert_b3_mono_e_neg_5 cert_b3_mono_e_neg_6
  intro k; rw [symEval720_cert_b3_mono_e_eq]; exact h k

private lemma caseB_3col_no_mono_edge_lt_13_100 {V : Type} [Fintype V] (H : SimpleGraph V)
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V)
    (hpair : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col v = i} : Set V).ncard) *
          (H.induce ({v : V | col v = i} ∪ {v : V | col v = j})).edgeSet.ncard)
    (hCaseB : ∀ u w : V, ¬ H.Adj u w → 2 * (H.neighborSet u ∪ H.neighborSet w).ncard < Fintype.card V)
    (hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ))
    (hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ))
    (hno_mono : ∀ a b c : V, col a = col b → col a = col c →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V) :
    100 * H.edgeSet.ncard < 13 * Fintype.card V ^ 2 := by
  classical
  by_contra hge; push Not at hge
  have he_ge : (130 : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ (1000 : ℤ) * (H.edgeSet.ncard : ℤ) := by
    have hZ : (13 : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ (100 : ℤ) * (H.edgeSet.ncard : ℤ) := by exact_mod_cast hge
    linarith
  refine flag5_3col_refute H hTF hn col hcol cert_b3_mono_e cert_b3_mono_e_neg (fun π => ?_)
  set col' : V → Fin 3 := π ∘ col
  have hcol' : ∀ u v : V, H.Adj u v → col' u ≠ col' v := fun u v h heq => hcol u v h (π.injective heq)
  have hpair' : ∀ i j : Fin 3, i ≠ j →
      ({v : V | col' v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v : V | col' v = i} : Set V).ncard) *
          (H.induce ({v : V | col' v = i} ∪ {v : V | col' v = j})).edgeSet.ncard := by
    intro i j hij
    have hset : ∀ k : Fin 3, {v : V | col' v = k} = {v : V | col v = π.symm k} := fun k => by
      ext v; simp only [col', Function.comp_apply, Set.mem_ofPred_eq, ← Equiv.eq_symm_apply]
    rw [hset i, hset j]
    exact hpair (π.symm i) (π.symm j) (fun heq => hij (π.symm.injective heq))
  have hb3_000' : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col' a = 0 → col' b = 0 → col' c = 0 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V := by
    intro a b c _ _ _ ha hb hc
    exact hno_mono a b c (π.injective (ha.trans hb.symm)) (π.injective (ha.trans hc.symm))
  dsimp only [cert_b3_mono_e]
  have h_e : 0 ≤ ∑ v : Fin 5 → V, (767943 : ℤ) * t_e_ge 130 1000 (maskCG5 H col' v) := by
    exact sum_const_mul_nonneg (c := (767943 : ℤ)) (by norm_num) (sum_t_e_ge_nonneg H col' 130 1000 he_ge)
  have h_u2 : 0 ≤ ∑ v : Fin 5 → V, t_sos_u2_one_mat Q_b3_mono_e_u2_one (maskCG5 H col' v) := by
    have h := sum_t_sos_u2_one_list_nonneg H col' [(5878, (fun i => match i with | 0 => 997 | 1 => 2 | 2 => 2 | 3 => -764 | 4 => -822 | 5 => -1000 | 6 => 762 | 7 => 820 | 8 => 3 | _ => 0)), (33554, (fun i => match i with | 0 => 502 | 1 => -764 | 2 => -822 | 3 => 381 | 4 => 409 | 5 => 498 | 6 => 384 | 7 => 413 | 8 => -1000 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num)
    simpa only [t_sos_u2_one_mat_eq [(5878, (fun i => match i with | 0 => 997 | 1 => 2 | 2 => 2 | 3 => -764 | 4 => -822 | 5 => -1000 | 6 => 762 | 7 => 820 | 8 => 3 | _ => 0)), (33554, (fun i => match i with | 0 => 502 | 1 => -764 | 2 => -822 | 3 => 381 | 4 => 409 | 5 => 498 | 6 => 384 | 7 => 413 | 8 => -1000 | _ => 0))] Q_b3_mono_e_u2_one hQeq_b3_mono_e_u2_one] using h
  have h_r1 : 0 ≤ ∑ v : Fin 5 → V, t_sos_r1_0_mat Q_b3_mono_e_r1_0 (maskCG5 H col' v) := by
    have h := sum_t_sos_r1_0_list_nonneg H col' [(9, (fun i => match i with | 0 => 493 | 1 => -573 | 2 => -16 | 3 => 458 | 4 => 673 | 5 => -573 | 6 => -16 | 7 => 458 | 8 => 673 | 9 => 11 | 10 => -899 | 11 => 953 | 12 => -1000 | 13 => -961 | 14 => 905 | 15 => 223 | 16 => 905 | 17 => 223 | 18 => -228 | 19 => 11 | 20 => -899 | 21 => 953 | _ => 0)), (84, (fun i => match i with | 0 => 877 | 1 => 641 | 2 => -198 | 3 => -45 | 4 => -360 | 5 => 641 | 6 => -198 | 7 => -45 | 8 => -360 | 9 => -507 | 10 => -371 | 11 => -62 | 12 => -132 | 13 => -1000 | 14 => -702 | 15 => 535 | 16 => -702 | 17 => 535 | 18 => -971 | 19 => -507 | 20 => -371 | 21 => -62 | _ => 0)), (97, (fun i => match i with | 1 => 481 | 2 => -399 | 3 => -143 | 4 => 173 | 5 => -481 | 6 => 399 | 7 => 143 | 8 => -173 | 9 => 140 | 10 => -730 | 11 => 1000 | 14 => 329 | 15 => 342 | 16 => -329 | 17 => -342 | 19 => -140 | 20 => 730 | 21 => -1000 | _ => 0)), (220, (fun i => match i with | 0 => 432 | 1 => 115 | 2 => -551 | 3 => -273 | 4 => 336 | 5 => 115 | 6 => -551 | 7 => -273 | 8 => 336 | 9 => -523 | 10 => -22 | 11 => -956 | 12 => 514 | 13 => -219 | 14 => 1000 | 15 => -156 | 16 => 1000 | 17 => -156 | 18 => -234 | 19 => -523 | 20 => -22 | 21 => -956 | _ => 0)), (19927, (fun i => match i with | 1 => 653 | 2 => 85 | 3 => -563 | 4 => -687 | 5 => -653 | 6 => -85 | 7 => 563 | 8 => 687 | 9 => 256 | 10 => 120 | 11 => 452 | 14 => -1000 | 15 => -917 | 16 => 1000 | 17 => 917 | 19 => -256 | 20 => -120 | 21 => -452 | _ => 0)), (44386, (fun i => match i with | 0 => 1000 | 1 => -856 | 2 => -326 | 3 => -307 | 4 => -420 | 5 => -856 | 6 => -326 | 7 => -307 | 8 => -420 | 9 => 360 | 10 => 396 | 11 => 10 | 12 => 72 | 13 => 536 | 14 => 113 | 15 => 850 | 16 => 113 | 17 => 850 | 18 => -223 | 19 => 360 | 20 => 396 | 21 => 10 | _ => 0)), (106505, (fun i => match i with | 0 => 447 | 1 => 119 | 2 => -165 | 3 => -201 | 4 => -283 | 5 => 119 | 6 => -165 | 7 => -201 | 8 => -283 | 9 => 530 | 10 => -791 | 11 => -253 | 12 => 121 | 13 => -77 | 14 => -83 | 15 => -111 | 16 => -83 | 17 => -111 | 18 => 1000 | 19 => 530 | 20 => -791 | 21 => -253 | _ => 0)), (113468, (fun i => match i with | 1 => 16 | 2 => 270 | 3 => -229 | 4 => -465 | 5 => -16 | 6 => -270 | 7 => 229 | 8 => 465 | 9 => -1000 | 10 => 754 | 11 => 628 | 14 => 318 | 15 => 308 | 16 => -318 | 17 => -308 | 19 => 1000 | 20 => -754 | 21 => -628 | _ => 0)), (139928, (fun i => match i with | 0 => 507 | 1 => 89 | 2 => -499 | 3 => -9 | 4 => -502 | 5 => 89 | 6 => -499 | 7 => -9 | 8 => -502 | 9 => -922 | 10 => 17 | 11 => 1000 | 12 => 731 | 13 => 526 | 14 => 134 | 15 => -403 | 16 => 134 | 17 => -403 | 18 => 696 | 19 => -922 | 20 => 17 | 21 => 1000 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    simpa only [t_sos_r1_0_mat_eq [(9, (fun i => match i with | 0 => 493 | 1 => -573 | 2 => -16 | 3 => 458 | 4 => 673 | 5 => -573 | 6 => -16 | 7 => 458 | 8 => 673 | 9 => 11 | 10 => -899 | 11 => 953 | 12 => -1000 | 13 => -961 | 14 => 905 | 15 => 223 | 16 => 905 | 17 => 223 | 18 => -228 | 19 => 11 | 20 => -899 | 21 => 953 | _ => 0)), (84, (fun i => match i with | 0 => 877 | 1 => 641 | 2 => -198 | 3 => -45 | 4 => -360 | 5 => 641 | 6 => -198 | 7 => -45 | 8 => -360 | 9 => -507 | 10 => -371 | 11 => -62 | 12 => -132 | 13 => -1000 | 14 => -702 | 15 => 535 | 16 => -702 | 17 => 535 | 18 => -971 | 19 => -507 | 20 => -371 | 21 => -62 | _ => 0)), (97, (fun i => match i with | 1 => 481 | 2 => -399 | 3 => -143 | 4 => 173 | 5 => -481 | 6 => 399 | 7 => 143 | 8 => -173 | 9 => 140 | 10 => -730 | 11 => 1000 | 14 => 329 | 15 => 342 | 16 => -329 | 17 => -342 | 19 => -140 | 20 => 730 | 21 => -1000 | _ => 0)), (220, (fun i => match i with | 0 => 432 | 1 => 115 | 2 => -551 | 3 => -273 | 4 => 336 | 5 => 115 | 6 => -551 | 7 => -273 | 8 => 336 | 9 => -523 | 10 => -22 | 11 => -956 | 12 => 514 | 13 => -219 | 14 => 1000 | 15 => -156 | 16 => 1000 | 17 => -156 | 18 => -234 | 19 => -523 | 20 => -22 | 21 => -956 | _ => 0)), (19927, (fun i => match i with | 1 => 653 | 2 => 85 | 3 => -563 | 4 => -687 | 5 => -653 | 6 => -85 | 7 => 563 | 8 => 687 | 9 => 256 | 10 => 120 | 11 => 452 | 14 => -1000 | 15 => -917 | 16 => 1000 | 17 => 917 | 19 => -256 | 20 => -120 | 21 => -452 | _ => 0)), (44386, (fun i => match i with | 0 => 1000 | 1 => -856 | 2 => -326 | 3 => -307 | 4 => -420 | 5 => -856 | 6 => -326 | 7 => -307 | 8 => -420 | 9 => 360 | 10 => 396 | 11 => 10 | 12 => 72 | 13 => 536 | 14 => 113 | 15 => 850 | 16 => 113 | 17 => 850 | 18 => -223 | 19 => 360 | 20 => 396 | 21 => 10 | _ => 0)), (106505, (fun i => match i with | 0 => 447 | 1 => 119 | 2 => -165 | 3 => -201 | 4 => -283 | 5 => 119 | 6 => -165 | 7 => -201 | 8 => -283 | 9 => 530 | 10 => -791 | 11 => -253 | 12 => 121 | 13 => -77 | 14 => -83 | 15 => -111 | 16 => -83 | 17 => -111 | 18 => 1000 | 19 => 530 | 20 => -791 | 21 => -253 | _ => 0)), (113468, (fun i => match i with | 1 => 16 | 2 => 270 | 3 => -229 | 4 => -465 | 5 => -16 | 6 => -270 | 7 => 229 | 8 => 465 | 9 => -1000 | 10 => 754 | 11 => 628 | 14 => 318 | 15 => 308 | 16 => -318 | 17 => -308 | 19 => 1000 | 20 => -754 | 21 => -628 | _ => 0)), (139928, (fun i => match i with | 0 => 507 | 1 => 89 | 2 => -499 | 3 => -9 | 4 => -502 | 5 => 89 | 6 => -499 | 7 => -9 | 8 => -502 | 9 => -922 | 10 => 17 | 11 => 1000 | 12 => 731 | 13 => 526 | 14 => 134 | 15 => -403 | 16 => 134 | 17 => -403 | 18 => 696 | 19 => -922 | 20 => 17 | 21 => 1000 | _ => 0))] Q_b3_mono_e_r1_0 hQeq_b3_mono_e_r1_0] using h
  have h_fl : 0 ≤ ∑ v : Fin 5 → V, t_floor_tree coeff_b3_mono_e_floor (maskCG5 H col' v) := by
    exact sum_t_floor_tree_nonneg H col' hcol' hpair' hα coeff_b3_mono_e_floor hnn_b3_mono_e_floor
  have h_de00s : 0 ≤ ∑ v : Fin 5 → V, c_b3_mono_e_de00s (maskCG5 H col' v) := by
    dsimp only [c_b3_mono_e_de00s]
    have hs_0 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 0 false false false idx_r3_000_000 [(93, (fun i => match i with | 0 => 328 | 1 => -768 | 2 => -216 | 3 => -216 | 4 => 71 | 5 => -216 | 6 => 71 | 7 => 71 | 8 => 1000 | 9 => -768 | 10 => -216 | 11 => -216 | 12 => 71 | 13 => -216 | 14 => 71 | 15 => 71 | 16 => 1000 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num); simpa only [t_sos_r3_mat_eq 0 0 0 false false false 17 idx_r3_000_000 idx_r3_000_000_lt [(93, (fun i => match i with | 0 => 328 | 1 => -768 | 2 => -216 | 3 => -216 | 4 => 71 | 5 => -216 | 6 => 71 | 7 => 71 | 8 => 1000 | 9 => -768 | 10 => -216 | 11 => -216 | 12 => 71 | 13 => -216 | 14 => 71 | 15 => 71 | 16 => 1000 | _ => 0))] Q_b3_mono_e_r3_000_000 hQeq_b3_mono_e_r3_000_000] using h)
    have hs_1 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false false false idx_r3_001_000 [(198, (fun i => match i with | 0 => 417 | 1 => 491 | 2 => -1000 | 3 => 16 | 4 => 16 | 5 => 985 | 6 => -669 | 7 => -422 | 8 => -209 | 9 => 205 | 10 => -209 | 11 => 205 | 12 => 756 | 13 => -67 | _ => 0)), (165903, (fun i => match i with | 3 => 415 | 4 => -415 | 8 => 633 | 9 => -1000 | 10 => -633 | 11 => 1000 | _ => 0)), (591483, (fun i => match i with | 0 => 499 | 1 => -177 | 2 => 139 | 3 => -583 | 4 => -583 | 5 => -98 | 6 => -38 | 7 => -316 | 8 => 190 | 9 => 7 | 10 => 190 | 11 => 7 | 12 => -21 | 13 => -1000 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false false false 14 idx_r3_001_000 idx_r3_001_000_lt [(198, (fun i => match i with | 0 => 417 | 1 => 491 | 2 => -1000 | 3 => 16 | 4 => 16 | 5 => 985 | 6 => -669 | 7 => -422 | 8 => -209 | 9 => 205 | 10 => -209 | 11 => 205 | 12 => 756 | 13 => -67 | _ => 0)), (165903, (fun i => match i with | 3 => 415 | 4 => -415 | 8 => 633 | 9 => -1000 | 10 => -633 | 11 => 1000 | _ => 0)), (591483, (fun i => match i with | 0 => 499 | 1 => -177 | 2 => 139 | 3 => -583 | 4 => -583 | 5 => -98 | 6 => -38 | 7 => -316 | 8 => 190 | 9 => 7 | 10 => 190 | 11 => 7 | 12 => -21 | 13 => -1000 | _ => 0))] Q_b3_mono_e_r3_001_000 hQeq_b3_mono_e_r3_001_000] using h)
    have hs_2 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false false true idx_r3_001_001 [(186, (fun i => match i with | 0 => 553 | 1 => -773 | 2 => 139 | 3 => 81 | 4 => -826 | 5 => 222 | 6 => -533 | 7 => 180 | 8 => -1000 | 9 => -51 | 10 => 387 | 11 => 776 | _ => 0)), (69, (fun i => match i with | 0 => 73 | 1 => -141 | 2 => -276 | 3 => 296 | 4 => 475 | 5 => -832 | 6 => 650 | 7 => -151 | 8 => -234 | 9 => -350 | 10 => -548 | 11 => 1000 | _ => 0)), (543, (fun i => match i with | 0 => 245 | 1 => 158 | 2 => -90 | 3 => -390 | 4 => -263 | 5 => -8 | 6 => 14 | 7 => 448 | 8 => -161 | 9 => 960 | 10 => -1000 | 11 => 23 | _ => 0)), (320149, (fun i => match i with | 0 => 307 | 1 => -674 | 2 => 886 | 3 => 753 | 4 => -1000 | 5 => -841 | 6 => 312 | 7 => -208 | 8 => 374 | 9 => -324 | 10 => -617 | 11 => -919 | _ => 0)), (1576831, (fun i => match i with | 0 => 313 | 1 => 547 | 2 => 37 | 3 => -249 | 4 => 230 | 5 => -441 | 6 => -46 | 7 => -29 | 8 => -1000 | 9 => -313 | 10 => 32 | 11 => -638 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false false true 12 idx_r3_001_001 idx_r3_001_001_lt [(186, (fun i => match i with | 0 => 553 | 1 => -773 | 2 => 139 | 3 => 81 | 4 => -826 | 5 => 222 | 6 => -533 | 7 => 180 | 8 => -1000 | 9 => -51 | 10 => 387 | 11 => 776 | _ => 0)), (69, (fun i => match i with | 0 => 73 | 1 => -141 | 2 => -276 | 3 => 296 | 4 => 475 | 5 => -832 | 6 => 650 | 7 => -151 | 8 => -234 | 9 => -350 | 10 => -548 | 11 => 1000 | _ => 0)), (543, (fun i => match i with | 0 => 245 | 1 => 158 | 2 => -90 | 3 => -390 | 4 => -263 | 5 => -8 | 6 => 14 | 7 => 448 | 8 => -161 | 9 => 960 | 10 => -1000 | 11 => 23 | _ => 0)), (320149, (fun i => match i with | 0 => 307 | 1 => -674 | 2 => 886 | 3 => 753 | 4 => -1000 | 5 => -841 | 6 => 312 | 7 => -208 | 8 => 374 | 9 => -324 | 10 => -617 | 11 => -919 | _ => 0)), (1576831, (fun i => match i with | 0 => 313 | 1 => 547 | 2 => 37 | 3 => -249 | 4 => 230 | 5 => -441 | 6 => -46 | 7 => -29 | 8 => -1000 | 9 => -313 | 10 => 32 | 11 => -638 | _ => 0))] Q_b3_mono_e_r3_001_001 hQeq_b3_mono_e_r3_001_001] using h)
    have hs_3 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false true true idx_r3_001_011 [(7633, (fun i => match i with | 3 => 200 | 4 => -200 | 8 => -143 | 9 => 143 | _ => 0)), (350, (fun i => match i with | 0 => 45 | 1 => -403 | 2 => -14 | 3 => -496 | 4 => -496 | 5 => 137 | 6 => 210 | 7 => -303 | 8 => 1000 | 9 => 1000 | 10 => 303 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false true true 11 idx_r3_001_011 idx_r3_001_011_lt [(7633, (fun i => match i with | 3 => 200 | 4 => -200 | 8 => -143 | 9 => 143 | _ => 0)), (350, (fun i => match i with | 0 => 45 | 1 => -403 | 2 => -14 | 3 => -496 | 4 => -496 | 5 => 137 | 6 => 210 | 7 => -303 | 8 => 1000 | 9 => 1000 | 10 => 303 | _ => 0))] Q_b3_mono_e_r3_001_011 hQeq_b3_mono_e_r3_001_011] using h)
    have hs_4 := sum_const_mul_nonneg (c := (46340482 : ℤ)) (by norm_num) (sum_t_b3_q0_nonneg H col' 0 0 0 hb3_000' hQ0)
    have hs_5 := sum_const_mul_nonneg (c := (7086248263 : ℤ)) (by norm_num) (sum_t_b3_q3a_nonneg H col' 0 0 0 hb3_000' hQ3a)
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3) hs_4) hs_5
  have h_de00a : 0 ≤ ∑ v : Fin 5 → V, c_b3_mono_e_de00a (maskCG5 H col' v) := by
    exact sum_zero_nonneg
  have h_de01s : 0 ≤ ∑ v : Fin 5 → V, c_b3_mono_e_de01s (maskCG5 H col' v) := by
    dsimp only [c_b3_mono_e_de01s]
    have hs_0 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false false false idx_r3_012_000 [(6, (fun i => match i with | 0 => 237 | 1 => 731 | 2 => -146 | 3 => -532 | 4 => -447 | 5 => -569 | 6 => -531 | 7 => 1000 | 8 => 209 | 9 => -200 | 10 => 715 | 11 => -468 | _ => 0)), (146, (fun i => match i with | 0 => 599 | 1 => -217 | 2 => -217 | 3 => -1000 | 4 => 599 | 5 => -217 | 6 => -217 | 7 => -1000 | 8 => 599 | 9 => -217 | 10 => -217 | 11 => -1000 | _ => 0)), (18415, (fun i => match i with | 0 => 648 | 1 => -1000 | 2 => -1000 | 3 => 823 | 4 => 648 | 5 => -1000 | 6 => -1000 | 7 => 823 | 8 => 648 | 9 => -1000 | 10 => -1000 | 11 => 823 | _ => 0)), (95321, (fun i => match i with | 0 => 113 | 1 => -234 | 2 => -428 | 3 => 660 | 4 => -66 | 5 => -572 | 6 => 962 | 7 => -389 | 8 => -46 | 9 => -728 | 10 => 1000 | 11 => -271 | _ => 0)), (291943, (fun i => match i with | 0 => 1000 | 1 => 72 | 2 => 172 | 3 => 414 | 4 => -767 | 5 => 22 | 6 => -209 | 7 => -317 | 8 => -233 | 9 => 137 | 10 => -194 | 11 => -96 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false false false 12 idx_r3_012_000 idx_r3_012_000_lt [(6, (fun i => match i with | 0 => 237 | 1 => 731 | 2 => -146 | 3 => -532 | 4 => -447 | 5 => -569 | 6 => -531 | 7 => 1000 | 8 => 209 | 9 => -200 | 10 => 715 | 11 => -468 | _ => 0)), (146, (fun i => match i with | 0 => 599 | 1 => -217 | 2 => -217 | 3 => -1000 | 4 => 599 | 5 => -217 | 6 => -217 | 7 => -1000 | 8 => 599 | 9 => -217 | 10 => -217 | 11 => -1000 | _ => 0)), (18415, (fun i => match i with | 0 => 648 | 1 => -1000 | 2 => -1000 | 3 => 823 | 4 => 648 | 5 => -1000 | 6 => -1000 | 7 => 823 | 8 => 648 | 9 => -1000 | 10 => -1000 | 11 => 823 | _ => 0)), (95321, (fun i => match i with | 0 => 113 | 1 => -234 | 2 => -428 | 3 => 660 | 4 => -66 | 5 => -572 | 6 => 962 | 7 => -389 | 8 => -46 | 9 => -728 | 10 => 1000 | 11 => -271 | _ => 0)), (291943, (fun i => match i with | 0 => 1000 | 1 => 72 | 2 => 172 | 3 => 414 | 4 => -767 | 5 => 22 | 6 => -209 | 7 => -317 | 8 => -233 | 9 => 137 | 10 => -194 | 11 => -96 | _ => 0))] Q_b3_mono_e_r3_012_000 hQeq_b3_mono_e_r3_012_000] using h)
    have hs_1 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false false true idx_r3_012_001 [(2, (fun i => match i with | 1 => 582 | 2 => -582 | 3 => 1000 | 4 => -941 | 5 => 502 | 6 => -481 | 7 => -1000 | 8 => 941 | 9 => -502 | 10 => 481 | _ => 0)), (301, (fun i => match i with | 1 => 139 | 2 => -139 | 3 => -134 | 4 => -590 | 5 => -42 | 6 => 1000 | 7 => 134 | 8 => 590 | 9 => 42 | 10 => -1000 | _ => 0)), (169, (fun i => match i with | 0 => 1000 | 1 => 435 | 2 => 435 | 3 => -460 | 4 => -888 | 5 => 92 | 6 => 407 | 7 => -460 | 8 => -888 | 9 => 92 | 10 => 407 | _ => 0)), (4937, (fun i => match i with | 0 => 1000 | 1 => -438 | 2 => -438 | 3 => 661 | 4 => -314 | 5 => -475 | 6 => -593 | 7 => 661 | 8 => -314 | 9 => -475 | 10 => -593 | _ => 0)), (192396, (fun i => match i with | 0 => 172 | 1 => 905 | 2 => 905 | 3 => -475 | 4 => 300 | 5 => -264 | 6 => -1000 | 7 => -475 | 8 => 300 | 9 => -264 | 10 => -1000 | _ => 0)), (1430638, (fun i => match i with | 1 => 1000 | 2 => -1000 | 3 => -69 | 4 => 484 | 5 => 18 | 6 => 139 | 7 => 69 | 8 => -484 | 9 => -18 | 10 => -139 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false false true 11 idx_r3_012_001 idx_r3_012_001_lt [(2, (fun i => match i with | 1 => 582 | 2 => -582 | 3 => 1000 | 4 => -941 | 5 => 502 | 6 => -481 | 7 => -1000 | 8 => 941 | 9 => -502 | 10 => 481 | _ => 0)), (301, (fun i => match i with | 1 => 139 | 2 => -139 | 3 => -134 | 4 => -590 | 5 => -42 | 6 => 1000 | 7 => 134 | 8 => 590 | 9 => 42 | 10 => -1000 | _ => 0)), (169, (fun i => match i with | 0 => 1000 | 1 => 435 | 2 => 435 | 3 => -460 | 4 => -888 | 5 => 92 | 6 => 407 | 7 => -460 | 8 => -888 | 9 => 92 | 10 => 407 | _ => 0)), (4937, (fun i => match i with | 0 => 1000 | 1 => -438 | 2 => -438 | 3 => 661 | 4 => -314 | 5 => -475 | 6 => -593 | 7 => 661 | 8 => -314 | 9 => -475 | 10 => -593 | _ => 0)), (192396, (fun i => match i with | 0 => 172 | 1 => 905 | 2 => 905 | 3 => -475 | 4 => 300 | 5 => -264 | 6 => -1000 | 7 => -475 | 8 => 300 | 9 => -264 | 10 => -1000 | _ => 0)), (1430638, (fun i => match i with | 1 => 1000 | 2 => -1000 | 3 => -69 | 4 => 484 | 5 => 18 | 6 => 139 | 7 => 69 | 8 => -484 | 9 => -18 | 10 => -139 | _ => 0))] Q_b3_mono_e_r3_012_001 hQeq_b3_mono_e_r3_012_001] using h)
    have hs_2 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false true true idx_r3_012_011 [(5, (fun i => match i with | 0 => 994 | 1 => -892 | 2 => 112 | 3 => 994 | 4 => -892 | 5 => 112 | 6 => 129 | 7 => 396 | 8 => 396 | 9 => -1000 | _ => 0)), (11, (fun i => match i with | 0 => 318 | 1 => -501 | 2 => 987 | 3 => 318 | 4 => -501 | 5 => 987 | 6 => -932 | 7 => -792 | 8 => -792 | 9 => 1000 | _ => 0)), (103, (fun i => match i with | 0 => 263 | 1 => 178 | 2 => -1000 | 3 => -263 | 4 => -178 | 5 => 1000 | 7 => -651 | 8 => 651 | _ => 0)), (997, (fun i => match i with | 0 => 1000 | 1 => 978 | 2 => 547 | 3 => -1000 | 4 => -978 | 5 => -547 | 7 => -169 | 8 => 169 | _ => 0)), (471309, (fun i => match i with | 0 => 59 | 1 => 476 | 2 => 213 | 3 => 59 | 4 => 476 | 5 => 213 | 6 => -571 | 7 => -307 | 8 => -307 | 9 => -1000 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false true true 10 idx_r3_012_011 idx_r3_012_011_lt [(5, (fun i => match i with | 0 => 994 | 1 => -892 | 2 => 112 | 3 => 994 | 4 => -892 | 5 => 112 | 6 => 129 | 7 => 396 | 8 => 396 | 9 => -1000 | _ => 0)), (11, (fun i => match i with | 0 => 318 | 1 => -501 | 2 => 987 | 3 => 318 | 4 => -501 | 5 => 987 | 6 => -932 | 7 => -792 | 8 => -792 | 9 => 1000 | _ => 0)), (103, (fun i => match i with | 0 => 263 | 1 => 178 | 2 => -1000 | 3 => -263 | 4 => -178 | 5 => 1000 | 7 => -651 | 8 => 651 | _ => 0)), (997, (fun i => match i with | 0 => 1000 | 1 => 978 | 2 => 547 | 3 => -1000 | 4 => -978 | 5 => -547 | 7 => -169 | 8 => 169 | _ => 0)), (471309, (fun i => match i with | 0 => 59 | 1 => 476 | 2 => 213 | 3 => 59 | 4 => 476 | 5 => 213 | 6 => -571 | 7 => -307 | 8 => -307 | 9 => -1000 | _ => 0))] Q_b3_mono_e_r3_012_011 hQeq_b3_mono_e_r3_012_011] using h)
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (hs_0) hs_1) hs_2
  have h_de01a : 0 ≤ ∑ v : Fin 5 → V, c_b3_mono_e_de01a (maskCG5 H col' v) := by
    exact sum_zero_nonneg
  have h_cd00s : 0 ≤ ∑ v : Fin 5 → V, c_b3_mono_e_cd00s (maskCG5 H col' v) := by
    dsimp only [c_b3_mono_e_cd00s]
    have hs_0 := (by have h := sum_t_sos_cb_r2_list_nonneg H col' hCaseB 0 0 idx_cb_r2_00 [(16, (fun i => match i with | 0 => 639 | 1 => -1000 | 2 => 72 | 3 => 72 | 4 => 611 | 5 => -1000 | 6 => 72 | 7 => 72 | 8 => 611 | _ => 0)), (29276, (fun i => match i with | 1 => 69 | 2 => 500 | 3 => 500 | 4 => 101 | 5 => -69 | 6 => -500 | 7 => -500 | 8 => -101 | _ => 0)), (10000000000, (fun i => match i with | 2 => 1 | 3 => -1 | 6 => -1 | 7 => 1 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num); simpa only [t_sos_cb_r2_mat_eq 0 0 9 idx_cb_r2_00 idx_cb_r2_00_lt [(16, (fun i => match i with | 0 => 639 | 1 => -1000 | 2 => 72 | 3 => 72 | 4 => 611 | 5 => -1000 | 6 => 72 | 7 => 72 | 8 => 611 | _ => 0)), (29276, (fun i => match i with | 1 => 69 | 2 => 500 | 3 => 500 | 4 => 101 | 5 => -69 | 6 => -500 | 7 => -500 | 8 => -101 | _ => 0)), (10000000000, (fun i => match i with | 2 => 1 | 3 => -1 | 6 => -1 | 7 => 1 | _ => 0))] Q_b3_mono_e_cb_r2_00 hQeq_b3_mono_e_cb_r2_00] using h)
    have hs_1 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 0 false idx_deg_r2_00_0 [(37, (fun i => match i with | 1 => 856 | 2 => -465 | 3 => -875 | 4 => 1000 | 5 => -856 | 6 => 465 | 7 => 875 | 8 => -1000 | _ => 0)), (11, (fun i => match i with | 0 => 442 | 1 => -879 | 2 => 607 | 3 => -792 | 4 => 1000 | 5 => -879 | 6 => 607 | 7 => -792 | 8 => 1000 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_deg_r2_mat_eq 0 0 false 9 idx_deg_r2_00_0 idx_deg_r2_00_0_lt [(37, (fun i => match i with | 1 => 856 | 2 => -465 | 3 => -875 | 4 => 1000 | 5 => -856 | 6 => 465 | 7 => 875 | 8 => -1000 | _ => 0)), (11, (fun i => match i with | 0 => 442 | 1 => -879 | 2 => 607 | 3 => -792 | 4 => 1000 | 5 => -879 | 6 => 607 | 7 => -792 | 8 => 1000 | _ => 0))] Q_b3_mono_e_deg_r2_00_0 hQeq_b3_mono_e_deg_r2_00_0] using h)
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (hs_0) hs_1
  have h_cd00a : 0 ≤ ∑ v : Fin 5 → V, c_b3_mono_e_cd00a (maskCG5 H col' v) := by
    dsimp only [c_b3_mono_e_cd00a]
    have hs_0 := sum_t_cb_tree_nonneg H col' hCaseB 0 coeff_b3_mono_e_cb00 hnn_b3_mono_e_cb00
    exact hs_0
  have h_cd01s : 0 ≤ ∑ v : Fin 5 → V, c_b3_mono_e_cd01s (maskCG5 H col' v) := by
    dsimp only [c_b3_mono_e_cd01s]
    have hs_0 := (by have h := sum_t_sos_cb_r2_list_nonneg H col' hCaseB 0 1 idx_cb_r2_01 [(185, (fun i => match i with | 0 => 403 | 1 => 500 | 2 => -403 | 3 => -500 | 5 => 65 | 6 => -65 | _ => 0)), (73344, (fun i => match i with | 0 => 1000 | 1 => -697 | 2 => -1000 | 3 => 697 | 5 => -837 | 6 => 837 | _ => 0)), (133307, (fun i => match i with | 0 => 610 | 1 => -410 | 2 => 610 | 3 => -410 | 4 => -31 | 5 => -734 | 6 => -734 | 7 => -1000 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num); simpa only [t_sos_cb_r2_mat_eq 0 1 8 idx_cb_r2_01 idx_cb_r2_01_lt [(185, (fun i => match i with | 0 => 403 | 1 => 500 | 2 => -403 | 3 => -500 | 5 => 65 | 6 => -65 | _ => 0)), (73344, (fun i => match i with | 0 => 1000 | 1 => -697 | 2 => -1000 | 3 => 697 | 5 => -837 | 6 => 837 | _ => 0)), (133307, (fun i => match i with | 0 => 610 | 1 => -410 | 2 => 610 | 3 => -410 | 4 => -31 | 5 => -734 | 6 => -734 | 7 => -1000 | _ => 0))] Q_b3_mono_e_cb_r2_01 hQeq_b3_mono_e_cb_r2_01] using h)
    have hs_1 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 1 false idx_deg_r2_01_0 [(3, (fun i => match i with | 0 => 543 | 1 => -745 | 2 => -433 | 3 => 33 | 4 => 390 | 5 => 30 | 6 => 916 | 7 => -1000 | _ => 0)), (57, (fun i => match i with | 0 => 452 | 1 => 1000 | 2 => -607 | 3 => -109 | 4 => -446 | 5 => 139 | 6 => -2 | 7 => -412 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_deg_r2_mat_eq 0 1 false 8 idx_deg_r2_01_0 idx_deg_r2_01_0_lt [(3, (fun i => match i with | 0 => 543 | 1 => -745 | 2 => -433 | 3 => 33 | 4 => 390 | 5 => 30 | 6 => 916 | 7 => -1000 | _ => 0)), (57, (fun i => match i with | 0 => 452 | 1 => 1000 | 2 => -607 | 3 => -109 | 4 => -446 | 5 => 139 | 6 => -2 | 7 => -412 | _ => 0))] Q_b3_mono_e_deg_r2_01_0 hQeq_b3_mono_e_deg_r2_01_0] using h)
    have hs_2 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 1 true idx_deg_r2_01_1 [(59, (fun i => match i with | 0 => 448 | 1 => -283 | 2 => -930 | 3 => 1000 | 4 => 363 | 5 => 229 | 6 => -518 | _ => 0)), (181, (fun i => match i with | 0 => 472 | 1 => -55 | 2 => 446 | 3 => -386 | 4 => 403 | 5 => -396 | 6 => -1000 | _ => 0)), (488, (fun i => match i with | 0 => 115 | 1 => 206 | 2 => 68 | 3 => 277 | 4 => -500 | 5 => -339 | 6 => -101 | _ => 0))] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num); simpa only [t_sos_deg_r2_mat_eq 0 1 true 7 idx_deg_r2_01_1 idx_deg_r2_01_1_lt [(59, (fun i => match i with | 0 => 448 | 1 => -283 | 2 => -930 | 3 => 1000 | 4 => 363 | 5 => 229 | 6 => -518 | _ => 0)), (181, (fun i => match i with | 0 => 472 | 1 => -55 | 2 => 446 | 3 => -386 | 4 => 403 | 5 => -396 | 6 => -1000 | _ => 0)), (488, (fun i => match i with | 0 => 115 | 1 => 206 | 2 => 68 | 3 => 277 | 4 => -500 | 5 => -339 | 6 => -101 | _ => 0))] Q_b3_mono_e_deg_r2_01_1 hQeq_b3_mono_e_deg_r2_01_1] using h)
    have hs_3 := sum_t_q0_ab_tree_nonneg H col' hCaseB hQ0 1 coeff_b3_mono_e_q0ab01 hnn_b3_mono_e_q0ab01
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3
  have h_cd01a : 0 ≤ ∑ v : Fin 5 → V, c_b3_mono_e_cd01a (maskCG5 H col' v) := by
    dsimp only [c_b3_mono_e_cd01a]
    have hs_0 := sum_t_cb_tree_nonneg H col' hCaseB 1 coeff_b3_mono_e_cb01 hnn_b3_mono_e_cb01
    exact hs_0
  simp only [Finset.sum_add_distrib]
  linarith



end CertsStage2

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 V _ H col
  dsimp only
  intro hTF hcol hmax hn12 h3e h4_25 hα hbip h21 h10 hP2_lo hnbr2 hpair hC5 hPet hC6 hCaseB h301 hheavy hQ _ h21_cov
  classical
  have hn_pos : 0 < Fintype.card V := by omega
  have hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V :=
    fun v => deg_lt_two_fifths_of_alpha H hTF hα v
  have hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ) := fun W hW => (hQ W hW).1
  have hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ) := fun W hW => (hQ W hW).2.1
  have hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ) := fun W hW => (hQ W hW).2.2
  have hmr_cov :=
    caseB_3col_exists_mono_or_rainbow H hTF col hcol hn_pos hα hdeg hpair hCaseB hQ0 hQ3a hQ3b
  have hPsum : ({v : V | col v = 0} : Set V).ncard + ({v : V | col v = 1} : Set V).ncard +
      ({v : V | col v = 2} : Set V).ncard = Fintype.card V := by
    let F0 := Finset.univ.filter (fun v : V => col v = 0)
    let F1 := Finset.univ.filter (fun v : V => col v = 1)
    let F2 := Finset.univ.filter (fun v : V => col v = 2)
    have h0 : ({v : V | col v = 0} : Set V).ncard = #F0 := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [F0]
    have h1' : ({v : V | col v = 1} : Set V).ncard = #F1 := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [F1]
    have h2' : ({v : V | col v = 2} : Set V).ncard = #F2 := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [F2]
    have hd01 : Disjoint F0 F1 := Finset.disjoint_left.mpr fun v hv0 hv1 => by
      have := (Finset.mem_filter.mp hv0).2; have := (Finset.mem_filter.mp hv1).2; omega
    have hd02 : Disjoint F0 F2 := Finset.disjoint_left.mpr fun v hv0 hv2 => by
      have := (Finset.mem_filter.mp hv0).2; have := (Finset.mem_filter.mp hv2).2; omega
    have hd12 : Disjoint F1 F2 := Finset.disjoint_left.mpr fun v hv1 hv2 => by
      have := (Finset.mem_filter.mp hv1).2; have := (Finset.mem_filter.mp hv2).2; omega
    have hu : F0 ∪ F1 ∪ F2 = Finset.univ := by
      ext v; simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      match h : col v with
      | ⟨0, _⟩ => left; left; rfl
      | ⟨1, _⟩ => left; right; rfl
      | ⟨2, _⟩ => right; rfl
    rw [h0, h1', h2', ← Finset.card_union_of_disjoint hd01,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩), hu, Finset.card_univ]
  have h5P0 : 5 * ({v : V | col v = 0} : Set V).ncard < 2 * Fintype.card V :=
    hα _ (fun x hx y hy _ hxy => hcol x y hxy (hx.trans hy.symm))
  by_cases hmono : ∃ a b c : V, col a = col b ∧ col a = col c ∧
      Fintype.card V ≤ 2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard
  · by_cases hrain : ∃ a b c : V, col a ≠ col b ∧ col a ≠ col c ∧ col b ≠ col c ∧
        ¬ H.Adj a b ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧
        Fintype.card V ≤ 2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard
    · exact h3 V H col hTF hcol hmax hn12 h3e h4_25 hα hbip h21 h10 hP2_lo
        hnbr2 hpair hC5 hPet hC6 hCaseB h301 hheavy h21_cov hmono hrain
    · push Not at hrain
      have h247 : 2000 * H.edgeSet.ncard < 247 * Fintype.card V ^ 2 :=
        caseB_3col_no_rainbow_edge_lt_247_2000 H hTF col hcol hn_pos hα hdeg hpair hCaseB hQ0 hQ3a hQ3b hrain
      obtain ⟨hP0_7_20, hP2_6_20⟩ :=
        OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1.FlagEngine.p0_p2_of_pet_hyp (a := 7) (b := 20) hn_pos (by decide) (by decide) (by decide)
          h21 h10 hPsum h5P0 hPet h247 (by decide) (by decide)
      have hP2_3_10 : 3 * Fintype.card V < 10 * ({v : V | col v = 2} : Set V).ncard := by omega
      exact h2 V H col hTF hcol hmax hn12 h3e h247 hα hbip h21 h10 hP0_7_20 hP2_3_10
        hnbr2 hpair hC5 hPet hC6 hCaseB h301 hheavy h21_cov hmono hrain
  · push Not at hmono
    have hrain : ∃ a b c : V, col a ≠ col b ∧ col a ≠ col c ∧ col b ≠ col c ∧
        ¬ H.Adj a b ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧
        Fintype.card V ≤ 2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard := by
      rcases hmr_cov with ⟨a, b, c, hab, hac, hcov⟩ | hr
      · exact absurd hcov (not_le.mpr (hmono a b c hab hac))
      · exact hr
    have h13_100 : 100 * H.edgeSet.ncard < 13 * Fintype.card V ^ 2 :=
      caseB_3col_no_mono_edge_lt_13_100 H hTF col hcol hn_pos hα hdeg hpair hCaseB hQ0 hQ3a hmono
    obtain ⟨hP0_37_100, hP2_26_100⟩ :=
      OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1.FlagEngine.p0_p2_of_pet_hyp (a := 37) (b := 100) hn_pos (by decide) (by decide) (by decide)
        h21 h10 hPsum h5P0 hPet h13_100 (by decide) (by decide)
    have hP2_13_50 : 13 * Fintype.card V < 50 * ({v : V | col v = 2} : Set V).ncard := by omega
    exact h1 V H col hTF hcol hmax hn12 h3e h13_100 hα hbip h21 h10 hP0_37_100 hP2_13_50
      hnbr2 hpair hC5 hPet hC6 hCaseB h301 hheavy h21_cov hmono hrain


end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1
