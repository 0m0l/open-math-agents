import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

-- Proof of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2.R1.H1.R1.H1

namespace OMA.P_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1_H1

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1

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

section CertsB3_21
open FlagEngine

/- ### Certificate `b3_21` (70 terms, max_val = -23568 < 0) -/
private def w_b3_21_58 (i : Nat) : ℤ :=
  match i with
  | 1 => 3
  | 2 => 12
  | 3 => 12
  | 4 => -5
  | 5 => -3
  | 6 => -12
  | 7 => -12
  | 8 => 5
  | _ => 0
private def w_b3_21_59 (i : Nat) : ℤ :=
  match i with
  | 0 => 4
  | 1 => -12
  | 2 => 9
  | 3 => 9
  | 4 => 3
  | 5 => -12
  | 6 => 9
  | 7 => 9
  | 8 => 3
  | _ => 0
private def Q_b3_21_cb_r2_00 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 1408 | 1 => -4224 | 2 => 3168 | 3 => 3168 | 4 => 1056 | 5 => -4224 | 6 => 3168 | 7 => 3168 | 8 => 1056 | _ => 0
  | 1 => match j with | 0 => -4224 | 1 => 13482 | 2 => -6264 | 3 => -6264 | 4 => -4518 | 5 => 11862 | 6 => -12744 | 7 => -12744 | 8 => -1818 | _ => 0
  | 2 => match j with | 0 => 3168 | 1 => -6264 | 2 => 20088 | 3 => 20088 | 4 => -3024 | 5 => -12744 | 6 => -5832 | 7 => -5832 | 8 => 7776 | _ => 0
  | 3 => match j with | 0 => 3168 | 1 => -6264 | 2 => 20088 | 3 => 20088 | 4 => -3024 | 5 => -12744 | 6 => -5832 | 7 => -5832 | 8 => 7776 | _ => 0
  | 4 => match j with | 0 => 1056 | 1 => -4518 | 2 => -3024 | 3 => -3024 | 4 => 3042 | 5 => -1818 | 6 => 7776 | 7 => 7776 | 8 => -1458 | _ => 0
  | 5 => match j with | 0 => -4224 | 1 => 11862 | 2 => -12744 | 3 => -12744 | 4 => -1818 | 5 => 13482 | 6 => -6264 | 7 => -6264 | 8 => -4518 | _ => 0
  | 6 => match j with | 0 => 3168 | 1 => -12744 | 2 => -5832 | 3 => -5832 | 4 => 7776 | 5 => -6264 | 6 => 20088 | 7 => 20088 | 8 => -3024 | _ => 0
  | 7 => match j with | 0 => 3168 | 1 => -12744 | 2 => -5832 | 3 => -5832 | 4 => 7776 | 5 => -6264 | 6 => 20088 | 7 => 20088 | 8 => -3024 | _ => 0
  | 8 => match j with | 0 => 1056 | 1 => -1818 | 2 => 7776 | 3 => 7776 | 4 => -1458 | 5 => -4518 | 6 => -3024 | 7 => -3024 | 8 => 3042 | _ => 0
  | _ => 0
private lemma hQeq_b3_21_cb_r2_00 : ∀ i j : Fin 9, evalPairs [(90, w_b3_21_58), (88, w_b3_21_59)] i.val j.val = Q_b3_21_cb_r2_00 i.val j.val := by decide +kernel
private lemma hQsym_b3_21_cb_r2_00 : ∀ i j : Fin 9, Q_b3_21_cb_r2_00 i.val j.val = Q_b3_21_cb_r2_00 j.val i.val := by decide +kernel
private def w_b3_21_60 (i : Nat) : ℤ :=
  match i with
  | 0 => 7
  | 1 => 12
  | 2 => -7
  | 3 => -12
  | 5 => 7
  | 6 => -7
  | _ => 0
private def w_b3_21_61 (i : Nat) : ℤ :=
  match i with
  | 0 => 3
  | 1 => 6
  | 2 => 3
  | 3 => 6
  | 4 => -6
  | 5 => -12
  | 6 => -12
  | 7 => -2
  | _ => 0
private def w_b3_21_62 (i : Nat) : ℤ :=
  match i with
  | 0 => 5
  | 1 => -6
  | 2 => 5
  | 3 => -6
  | 4 => -4
  | 7 => -12
  | _ => 0
private def Q_b3_21_cb_r2_01 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 122257 | 1 => -128874 | 2 => 118141 | 3 => -135930 | 4 => -100598 | 5 => -12738 | 6 => -16854 | 7 => -282066 | _ => 0
  | 1 => match j with | 0 => -128874 | 1 => 188604 | 2 => -135930 | 3 => 176508 | 4 => 97044 | 5 => -26064 | 6 => -33120 | 7 => 330588 | _ => 0
  | 2 => match j with | 0 => 118141 | 1 => -135930 | 2 => 122257 | 3 => -128874 | 4 => -100598 | 5 => -16854 | 6 => -12738 | 7 => -282066 | _ => 0
  | 3 => match j with | 0 => -135930 | 1 => 176508 | 2 => -128874 | 3 => 188604 | 4 => 97044 | 5 => -33120 | 6 => -26064 | 7 => 330588 | _ => 0
  | 4 => match j with | 0 => -100598 | 1 => 97044 | 2 => -100598 | 3 => 97044 | 4 => 89356 | 5 => 29592 | 6 => 29592 | 7 => 228612 | _ => 0
  | 5 => match j with | 0 => -12738 | 1 => -26064 | 2 => -16854 | 3 => -33120 | 4 => 29592 | 5 => 61242 | 6 => 57126 | 7 => 9864 | _ => 0
  | 6 => match j with | 0 => -16854 | 1 => -33120 | 2 => -12738 | 3 => -26064 | 4 => 29592 | 5 => 57126 | 6 => 61242 | 7 => 9864 | _ => 0
  | 7 => match j with | 0 => -282066 | 1 => 330588 | 2 => -282066 | 3 => 330588 | 4 => 228612 | 5 => 9864 | 6 => 9864 | 7 => 672684 | _ => 0
  | _ => 0
private lemma hQeq_b3_21_cb_r2_01 : ∀ i j : Fin 8, evalPairs [(42, w_b3_21_60), (411, w_b3_21_61), (4660, w_b3_21_62)] i.val j.val = Q_b3_21_cb_r2_01 i.val j.val := by decide +kernel
private lemma hQsym_b3_21_cb_r2_01 : ∀ i j : Fin 8, Q_b3_21_cb_r2_01 i.val j.val = Q_b3_21_cb_r2_01 j.val i.val := by decide +kernel
private def w_b3_21_63 (i : Nat) : ℤ :=
  match i with
  | 1 => 6
  | 2 => 3
  | 3 => 2
  | 4 => 12
  | 5 => -6
  | 6 => -3
  | 7 => -2
  | 8 => -12
  | _ => 0
private def w_b3_21_64 (i : Nat) : ℤ :=
  match i with
  | 1 => 3
  | 2 => 11
  | 3 => 12
  | 4 => -7
  | 5 => -3
  | 6 => -11
  | 7 => -12
  | 8 => 7
  | _ => 0
private def Q_b3_21_deg_r2_00_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => 0
  | 1 => match j with | 1 => 2133 | 2 => 1437 | 3 => 1140 | 4 => 3759 | 5 => -2133 | 6 => -1437 | 7 => -1140 | 8 => -3759 | _ => 0
  | 2 => match j with | 1 => 1437 | 2 => 2077 | 3 => 2052 | 4 => 1015 | 5 => -1437 | 6 => -2077 | 7 => -2052 | 8 => -1015 | _ => 0
  | 3 => match j with | 1 => 1140 | 2 => 2052 | 3 => 2096 | 4 => 252 | 5 => -1140 | 6 => -2052 | 7 => -2096 | 8 => -252 | _ => 0
  | 4 => match j with | 1 => 3759 | 2 => 1015 | 3 => 252 | 4 => 8701 | 5 => -3759 | 6 => -1015 | 7 => -252 | 8 => -8701 | _ => 0
  | 5 => match j with | 1 => -2133 | 2 => -1437 | 3 => -1140 | 4 => -3759 | 5 => 2133 | 6 => 1437 | 7 => 1140 | 8 => 3759 | _ => 0
  | 6 => match j with | 1 => -1437 | 2 => -2077 | 3 => -2052 | 4 => -1015 | 5 => 1437 | 6 => 2077 | 7 => 2052 | 8 => 1015 | _ => 0
  | 7 => match j with | 1 => -1140 | 2 => -2052 | 3 => -2096 | 4 => -252 | 5 => 1140 | 6 => 2052 | 7 => 2096 | 8 => 252 | _ => 0
  | 8 => match j with | 1 => -3759 | 2 => -1015 | 3 => -252 | 4 => -8701 | 5 => 3759 | 6 => 1015 | 7 => 252 | 8 => 8701 | _ => 0
  | _ => 0
private lemma hQeq_b3_21_deg_r2_00_0 : ∀ i j : Fin 9, evalPairs [(56, w_b3_21_63), (13, w_b3_21_64)] i.val j.val = Q_b3_21_deg_r2_00_0 i.val j.val := by decide +kernel
private lemma hQsym_b3_21_deg_r2_00_0 : ∀ i j : Fin 9, Q_b3_21_deg_r2_00_0 i.val j.val = Q_b3_21_deg_r2_00_0 j.val i.val := by decide +kernel
private def w_b3_21_65 (i : Nat) : ℤ :=
  match i with
  | 0 => 7
  | 1 => 5
  | 2 => -12
  | 4 => -1
  | 5 => -1
  | 6 => 10
  | 7 => 7
  | _ => 0
private def w_b3_21_66 (i : Nat) : ℤ :=
  match i with
  | 0 => 6
  | 1 => 10
  | 2 => -1
  | 3 => 4
  | 4 => -7
  | 5 => -12
  | 6 => -11
  | _ => 0
private def Q_b3_21_deg_r2_01_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 24120 | 1 => 26760 | 2 => -25860 | 3 => 6672 | 4 => -13692 | 5 => -22032 | 6 => 1812 | 7 => 14112 | _ => 0
  | 1 => match j with | 0 => 26760 | 1 => 35000 | 2 => -20060 | 3 => 11120 | 4 => -20900 | 5 => -34800 | 6 => -16180 | 7 => 10080 | _ => 0
  | 2 => match j with | 0 => -25860 | 1 => -20060 | 2 => 41750 | 3 => -1112 | 4 => 5402 | 5 => 6792 | 6 => -31502 | 7 => -24192 | _ => 0
  | 3 => match j with | 0 => 6672 | 1 => 11120 | 2 => -1112 | 3 => 4448 | 4 => -7784 | 5 => -13344 | 6 => -12232 | _ => 0
  | 4 => match j with | 0 => -13692 | 1 => -20900 | 2 => 5402 | 3 => -7784 | 4 => 13910 | 5 => 23640 | 6 => 18526 | 7 => -2016 | _ => 0
  | 5 => match j with | 0 => -22032 | 1 => -34800 | 2 => 6792 | 3 => -13344 | 4 => 23640 | 5 => 40320 | 6 => 33816 | 7 => -2016 | _ => 0
  | 6 => match j with | 0 => 1812 | 1 => -16180 | 2 => -31502 | 3 => -12232 | 4 => 18526 | 5 => 33816 | 6 => 62438 | 7 => 20160 | _ => 0
  | 7 => match j with | 0 => 14112 | 1 => 10080 | 2 => -24192 | 4 => -2016 | 5 => -2016 | 6 => 20160 | 7 => 14112 | _ => 0
  | _ => 0
private lemma hQeq_b3_21_deg_r2_01_0 : ∀ i j : Fin 8, evalPairs [(288, w_b3_21_65), (278, w_b3_21_66)] i.val j.val = Q_b3_21_deg_r2_01_0 i.val j.val := by decide +kernel
private lemma hQsym_b3_21_deg_r2_01_0 : ∀ i j : Fin 8, Q_b3_21_deg_r2_01_0 i.val j.val = Q_b3_21_deg_r2_01_0 j.val i.val := by decide +kernel
private def w_b3_21_67 (i : Nat) : ℤ :=
  match i with
  | 0 => 7
  | 1 => 12
  | 2 => -11
  | 3 => -12
  | 4 => -4
  | 5 => 7
  | 6 => 7
  | _ => 0
private def w_b3_21_68 (i : Nat) : ℤ :=
  match i with
  | 0 => 6
  | 1 => 9
  | 2 => -1
  | 3 => 8
  | 4 => -12
  | 5 => -11
  | 6 => -5
  | _ => 0
private def Q_b3_21_deg_r2_01_1 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 4842 | 1 => 7452 | 2 => -2046 | 3 => 3768 | 4 => -8424 | 5 => -6378 | 6 => -2418 | _ => 0
  | 1 => match j with | 0 => 7452 | 1 => 11502 | 2 => -3366 | 3 => 5328 | 4 => -12744 | 5 => -9378 | 6 => -3438 | _ => 0
  | 2 => match j with | 0 => -2046 | 1 => -3366 | 2 => 2288 | 3 => 1496 | 4 => 2112 | 5 => -176 | 6 => -836 | _ => 0
  | 3 => match j with | 0 => 3768 | 1 => 5328 | 2 => 1496 | 3 => 9632 | 4 => -9696 | 5 => -11192 | 6 => -5912 | _ => 0
  | 4 => match j with | 0 => -8424 | 1 => -12744 | 2 => 2112 | 3 => -9696 | 4 => 16128 | 5 => 14016 | 6 => 6096 | _ => 0
  | 5 => match j with | 0 => -6378 | 1 => -9378 | 2 => -176 | 3 => -11192 | 4 => 14016 | 5 => 14192 | 6 => 6932 | _ => 0
  | 6 => match j with | 0 => -2418 | 1 => -3438 | 2 => -836 | 3 => -5912 | 4 => 6096 | 5 => 6932 | 6 => 3632 | _ => 0
  | _ => 0
private lemma hQeq_b3_21_deg_r2_01_1 : ∀ i j : Fin 7, evalPairs [(18, w_b3_21_67), (110, w_b3_21_68)] i.val j.val = Q_b3_21_deg_r2_01_1 i.val j.val := by decide +kernel
private lemma hQsym_b3_21_deg_r2_01_1 : ∀ i j : Fin 7, Q_b3_21_deg_r2_01_1 i.val j.val = Q_b3_21_deg_r2_01_1 j.val i.val := by decide +kernel
private def w_b3_21_30 (i : Nat) : ℤ :=
  match i with
  | 2 => 1
  | 3 => 7
  | 4 => 11
  | 6 => -1
  | 7 => -7
  | 8 => -11
  | 9 => -6
  | 10 => -4
  | 11 => -12
  | 15 => 10
  | 17 => -10
  | 19 => 6
  | 20 => 4
  | 21 => 12
  | _ => 0
private def w_b3_21_31 (i : Nat) : ℤ :=
  match i with
  | 0 => 3
  | 1 => -3
  | 2 => -2
  | 3 => 3
  | 4 => -4
  | 5 => -3
  | 6 => -2
  | 7 => 3
  | 8 => -4
  | 9 => 6
  | 10 => 12
  | 12 => -7
  | 13 => -8
  | 14 => -7
  | 16 => -7
  | 18 => -3
  | 19 => 6
  | 20 => 12
  | _ => 0
private def w_b3_21_32 (i : Nat) : ℤ :=
  match i with
  | 0 => 2
  | 1 => -10
  | 2 => -3
  | 3 => -3
  | 4 => -1
  | 5 => -10
  | 6 => -3
  | 7 => -3
  | 8 => -1
  | 9 => 5
  | 10 => 4
  | 11 => -2
  | 12 => 12
  | 13 => -2
  | 14 => 10
  | 15 => 3
  | 16 => 10
  | 17 => 3
  | 18 => 6
  | 19 => 5
  | 20 => 4
  | 21 => -2
  | _ => 0
private def w_b3_21_33 (i : Nat) : ℤ :=
  match i with
  | 1 => 2
  | 2 => 1
  | 3 => 12
  | 5 => -2
  | 6 => -1
  | 7 => -12
  | 9 => 8
  | 10 => 4
  | 11 => 3
  | 14 => 8
  | 15 => -1
  | 16 => -8
  | 17 => 1
  | 19 => -8
  | 20 => -4
  | 21 => -3
  | _ => 0
private def w_b3_21_34 (i : Nat) : ℤ :=
  match i with
  | 1 => 1
  | 2 => 12
  | 4 => 3
  | 5 => -1
  | 6 => -12
  | 8 => -3
  | 9 => 2
  | 10 => 10
  | 11 => 3
  | 14 => -9
  | 15 => 4
  | 16 => 9
  | 17 => -4
  | 19 => -2
  | 20 => -10
  | 21 => -3
  | _ => 0
private def w_b3_21_35 (i : Nat) : ℤ :=
  match i with
  | 0 => 3
  | 1 => -7
  | 2 => 10
  | 3 => 9
  | 5 => -7
  | 6 => 10
  | 7 => 9
  | 9 => -12
  | 10 => 6
  | 11 => -3
  | 12 => 2
  | 13 => 4
  | 14 => 2
  | 15 => -4
  | 16 => 2
  | 17 => -4
  | 18 => -3
  | 19 => -12
  | 20 => 6
  | 21 => -3
  | _ => 0
private def Q_b3_21_r1_0 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 3540 | 1 => -8412 | 2 => 11178 | 3 => 10134 | 4 => -114 | 5 => -8412 | 6 => 11178 | 7 => 10134 | 8 => -114 | 9 => -13290 | 10 => 7188 | 11 => -3486 | 12 => 2646 | 13 => 4308 | 14 => 2562 | 15 => -4410 | 16 => 2562 | 17 => -4410 | 18 => -3204 | 19 => -13290 | 20 => 7188 | 21 => -3486 | _ => 0
  | 1 => match j with | 0 => -8412 | 1 => 20877 | 2 => -24992 | 3 => -22398 | 4 => 465 | 5 => 20475 | 6 => -26596 | 7 => -24078 | 8 => 99 | 9 => 31276 | 10 => -16042 | 11 => 8751 | 12 => -7686 | 13 => -10020 | 14 => -7255 | 15 => 10128 | 16 => -7277 | 17 => 9780 | 18 => 6732 | 19 => 29912 | 20 => -17822 | 21 => 7965 | _ => 0
  | 2 => match j with | 0 => 11178 | 1 => -24992 | 2 => 46923 | 3 => 35230 | 4 => 3308 | 5 => -26596 | 6 => 29103 | 7 => 33116 | 8 => -3086 | 9 => -44549 | 10 => 29380 | 11 => -10005 | 12 => 6888 | 13 => 15342 | 14 => 706 | 15 => -11506 | 16 => 13322 | 17 => -19112 | 18 => -11682 | 19 => -46945 | 20 => 15188 | 21 => -12423 | _ => 0
  | 3 => match j with | 0 => 10134 | 1 => -22398 | 2 => 35230 | 3 => 40360 | 4 => 6998 | 5 => -24078 | 6 => 33116 | 7 => 21362 | 8 => -7016 | 9 => -41493 | 10 => 19508 | 11 => -16464 | 12 => 5922 | 13 => 13590 | 14 => 9408 | 15 => -7847 | 16 => 2688 | 17 => -19747 | 18 => -10638 | 19 => -40569 | 20 => 21244 | 21 => -3696 | _ => 0
  | 4 => match j with | 0 => -114 | 1 => 465 | 2 => 3308 | 3 => 6998 | 4 => 11677 | 5 => 99 | 6 => -3086 | 7 => -7016 | 8 => -11443 | 9 => -5889 | 10 => -2546 | 11 => -11421 | 12 => -84 | 13 => 234 | 14 => -1689 | 15 => 10679 | 16 => 1605 | 17 => -10805 | 18 => -54 | 19 => 5391 | 20 => 1802 | 21 => 11505 | _ => 0
  | 5 => match j with | 0 => -8412 | 1 => 20475 | 2 => -26596 | 3 => -24078 | 4 => 99 | 5 => 20877 | 6 => -24992 | 7 => -22398 | 8 => 465 | 9 => 29912 | 10 => -17822 | 11 => 7965 | 12 => -7686 | 13 => -10020 | 14 => -7277 | 15 => 9780 | 16 => -7255 | 17 => 10128 | 18 => 6732 | 19 => 31276 | 20 => -16042 | 21 => 8751 | _ => 0
  | 6 => match j with | 0 => 11178 | 1 => -26596 | 2 => 29103 | 3 => 33116 | 4 => -3086 | 5 => -24992 | 6 => 46923 | 7 => 35230 | 8 => 3308 | 9 => -46945 | 10 => 15188 | 11 => -12423 | 12 => 6888 | 13 => 15342 | 14 => 13322 | 15 => -19112 | 16 => 706 | 17 => -11506 | 18 => -11682 | 19 => -44549 | 20 => 29380 | 21 => -10005 | _ => 0
  | 7 => match j with | 0 => 10134 | 1 => -24078 | 2 => 33116 | 3 => 21362 | 4 => -7016 | 5 => -22398 | 6 => 35230 | 7 => 40360 | 8 => 6998 | 9 => -40569 | 10 => 21244 | 11 => -3696 | 12 => 5922 | 13 => 13590 | 14 => 2688 | 15 => -19747 | 16 => 9408 | 17 => -7847 | 18 => -10638 | 19 => -41493 | 20 => 19508 | 21 => -16464 | _ => 0
  | 8 => match j with | 0 => -114 | 1 => 99 | 2 => -3086 | 3 => -7016 | 4 => -11443 | 5 => 465 | 6 => 3308 | 7 => 6998 | 8 => 11677 | 9 => 5391 | 10 => 1802 | 11 => 11505 | 12 => -84 | 13 => 234 | 14 => 1605 | 15 => -10805 | 16 => -1689 | 17 => 10679 | 18 => -54 | 19 => -5889 | 20 => -2546 | 21 => -11421 | _ => 0
  | 9 => match j with | 0 => -13290 | 1 => 31276 | 2 => -44549 | 3 => -41493 | 4 => -5889 | 5 => 29912 | 6 => -46945 | 7 => -40569 | 8 => 5391 | 9 => 60933 | 10 => -21840 | 11 => 21156 | 12 => -8064 | 13 => -18642 | 14 => -7132 | 15 => 13207 | 16 => -9416 | 17 => 23711 | 18 => 14130 | 19 => 49413 | 20 => -30888 | 21 => 5640 | _ => 0
  | 10 => match j with | 0 => 7188 | 1 => -16042 | 2 => 29380 | 3 => 19508 | 4 => -2546 | 5 => -17822 | 6 => 15188 | 7 => 21244 | 8 => 1802 | 9 => -21840 | 10 => 22924 | 11 => -354 | 12 => 5040 | 13 => 8328 | 14 => 502 | 15 => -10160 | 16 => 9242 | 17 => -7480 | 18 => -6516 | 19 => -30888 | 20 => 6692 | 21 => -13590 | _ => 0
  | 11 => match j with | 0 => -3486 | 1 => 8751 | 2 => -10005 | 3 => -16464 | 4 => -11421 | 5 => 7965 | 6 => -12423 | 7 => -3696 | 8 => 11505 | 9 => 21156 | 10 => -354 | 11 => 17454 | 12 => -2772 | 13 => -4452 | 14 => -3495 | 15 => -5883 | 16 => -1881 | 17 => 14703 | 18 => 3150 | 19 => 5640 | 20 => -13590 | 21 => -10482 | _ => 0
  | 12 => match j with | 0 => 2646 | 1 => -7686 | 2 => 6888 | 3 => 5922 | 4 => -84 | 5 => -7686 | 6 => 6888 | 7 => 5922 | 8 => -84 | 9 => -8064 | 10 => 5040 | 11 => -2772 | 12 => 4830 | 13 => 2856 | 14 => 4326 | 15 => -2268 | 16 => 4326 | 17 => -2268 | 18 => -630 | 19 => -8064 | 20 => 5040 | 21 => -2772 | _ => 0
  | 13 => match j with | 0 => 4308 | 1 => -10020 | 2 => 15342 | 3 => 13590 | 4 => 234 | 5 => -10020 | 6 => 15342 | 7 => 13590 | 8 => 234 | 9 => -18642 | 10 => 8328 | 11 => -4452 | 12 => 2856 | 13 => 6516 | 14 => 2940 | 15 => -6174 | 16 => 2940 | 17 => -6174 | 18 => -4644 | 19 => -18642 | 20 => 8328 | 21 => -4452 | _ => 0
  | 14 => match j with | 0 => 2562 | 1 => -7255 | 2 => 706 | 3 => 9408 | 4 => -1689 | 5 => -7277 | 6 => 13322 | 7 => 2688 | 8 => 1605 | 9 => -7132 | 10 => 502 | 11 => -3495 | 12 => 4326 | 13 => 2940 | 14 => 11087 | 15 => -4870 | 16 => -3275 | 17 => 82 | 18 => -882 | 19 => -9416 | 20 => 9242 | 21 => -1881 | _ => 0
  | 15 => match j with | 0 => -4410 | 1 => 10128 | 2 => -11506 | 3 => -7847 | 4 => 10679 | 5 => 9780 | 6 => -19112 | 7 => -19747 | 8 => -10805 | 9 => 13207 | 10 => -10160 | 11 => -5883 | 12 => -2268 | 13 => -6174 | 14 => -4870 | 15 => 16348 | 16 => 82 | 17 => -3874 | 18 => 4914 | 19 => 23711 | 20 => -7480 | 21 => 14703 | _ => 0
  | 16 => match j with | 0 => 2562 | 1 => -7277 | 2 => 13322 | 3 => 2688 | 4 => 1605 | 5 => -7255 | 6 => 706 | 7 => 9408 | 8 => -1689 | 9 => -9416 | 10 => 9242 | 11 => -1881 | 12 => 4326 | 13 => 2940 | 14 => -3275 | 15 => 82 | 16 => 11087 | 17 => -4870 | 18 => -882 | 19 => -7132 | 20 => 502 | 21 => -3495 | _ => 0
  | 17 => match j with | 0 => -4410 | 1 => 9780 | 2 => -19112 | 3 => -19747 | 4 => -10805 | 5 => 10128 | 6 => -11506 | 7 => -7847 | 8 => 10679 | 9 => 23711 | 10 => -7480 | 11 => 14703 | 12 => -2268 | 13 => -6174 | 14 => 82 | 15 => -3874 | 16 => -4870 | 17 => 16348 | 18 => 4914 | 19 => 13207 | 20 => -10160 | 21 => -5883 | _ => 0
  | 18 => match j with | 0 => -3204 | 1 => 6732 | 2 => -11682 | 3 => -10638 | 4 => -54 | 5 => 6732 | 6 => -11682 | 7 => -10638 | 8 => -54 | 9 => 14130 | 10 => -6516 | 11 => 3150 | 12 => -630 | 13 => -4644 | 14 => -882 | 15 => 4914 | 16 => -882 | 17 => 4914 | 18 => 4212 | 19 => 14130 | 20 => -6516 | 21 => 3150 | _ => 0
  | 19 => match j with | 0 => -13290 | 1 => 29912 | 2 => -46945 | 3 => -40569 | 4 => 5391 | 5 => 31276 | 6 => -44549 | 7 => -41493 | 8 => -5889 | 9 => 49413 | 10 => -30888 | 11 => 5640 | 12 => -8064 | 13 => -18642 | 14 => -9416 | 15 => 23711 | 16 => -7132 | 17 => 13207 | 18 => 14130 | 19 => 60933 | 20 => -21840 | 21 => 21156 | _ => 0
  | 20 => match j with | 0 => 7188 | 1 => -17822 | 2 => 15188 | 3 => 21244 | 4 => 1802 | 5 => -16042 | 6 => 29380 | 7 => 19508 | 8 => -2546 | 9 => -30888 | 10 => 6692 | 11 => -13590 | 12 => 5040 | 13 => 8328 | 14 => 9242 | 15 => -7480 | 16 => 502 | 17 => -10160 | 18 => -6516 | 19 => -21840 | 20 => 22924 | 21 => -354 | _ => 0
  | 21 => match j with | 0 => -3486 | 1 => 7965 | 2 => -12423 | 3 => -3696 | 4 => 11505 | 5 => 8751 | 6 => -10005 | 7 => -16464 | 8 => -11421 | 9 => 5640 | 10 => -13590 | 11 => -10482 | 12 => -2772 | 13 => -4452 | 14 => -1881 | 15 => 14703 | 16 => -3495 | 17 => -5883 | 18 => 3150 | 19 => 21156 | 20 => -354 | 21 => 17454 | _ => 0
  | _ => 0
private lemma hQeq_b3_21_r1_0 : ∀ i j : Fin 22, evalPairs [(91, w_b3_21_30), (6, w_b3_21_31), (21, w_b3_21_32), (35, w_b3_21_33), (61, w_b3_21_34), (378, w_b3_21_35)] i.val j.val = Q_b3_21_r1_0 i.val j.val := by decide +kernel
private lemma hQsym_b3_21_r1_0 : ∀ i j : Fin 22, Q_b3_21_r1_0 i.val j.val = Q_b3_21_r1_0 j.val i.val := by decide +kernel
private def w_b3_21_36 (i : Nat) : ℤ :=
  match i with
  | 3 => 6
  | 4 => -6
  | 8 => 5
  | 9 => 1
  | 10 => -5
  | 11 => -1
  | _ => 0
private def w_b3_21_37 (i : Nat) : ℤ :=
  match i with
  | 0 => 9
  | 1 => 8
  | 2 => -8
  | 3 => -1
  | 4 => -1
  | 5 => 3
  | 6 => -12
  | 7 => -1
  | 8 => -1
  | 9 => -3
  | 10 => -1
  | 11 => -3
  | 12 => 10
  | 13 => -12
  | _ => 0
private def w_b3_21_38 (i : Nat) : ℤ :=
  match i with
  | 0 => 5
  | 1 => 3
  | 2 => -4
  | 3 => -2
  | 4 => -2
  | 5 => -6
  | 6 => 4
  | 7 => -12
  | 8 => -7
  | 9 => 2
  | 10 => -7
  | 11 => 2
  | 12 => 3
  | 13 => 6
  | _ => 0
private def w_b3_21_39 (i : Nat) : ℤ :=
  match i with
  | 0 => 1
  | 1 => 1
  | 2 => -3
  | 3 => -12
  | 4 => -12
  | 5 => 7
  | 6 => 4
  | 7 => -3
  | 8 => 5
  | 9 => 11
  | 10 => 5
  | 11 => 11
  | 12 => -2
  | 13 => -5
  | _ => 0
private def Q_b3_21_r3_001_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 10725 | 1 => 9474 | 2 => -13266 | 3 => -22923 | 4 => -22923 | 5 => 14235 | 6 => -2748 | 7 => -8469 | 8 => 6879 | 9 => 17553 | 10 => 6879 | 11 => 17553 | 12 => 5838 | 13 => -18642 | _ => 0
  | 1 => match j with | 0 => 9474 | 1 => 8466 | 2 => -12186 | 3 => -22680 | 4 => -22680 | 5 => 14370 | 6 => -1848 | 7 => -7506 | 8 => 7482 | 9 => 17706 | 10 => 7482 | 11 => 17706 | 12 => 4632 | 13 => -17886 | _ => 0
  | 2 => match j with | 0 => -13266 | 1 => -12186 | 2 => 23166 | 3 => 66096 | 4 => 66096 | 5 => -39438 | 6 => -12744 | 7 => 18774 | 8 => -25290 | 9 => -57510 | 10 => -25290 | 11 => -57510 | 12 => 2484 | 13 => 35730 | _ => 0
  | 3 => match j with | 0 => -22923 | 1 => -22680 | 2 => 66096 | 3 => 283995 | 4 => 236619 | 5 => -151569 | 6 => -85788 | 7 => 65979 | 8 => -88017 | 9 => -234291 | 10 => -127497 | 11 => -242187 | 12 => 42138 | 13 => 109116 | _ => 0
  | 4 => match j with | 0 => -22923 | 1 => -22680 | 2 => 66096 | 3 => 236619 | 4 => 283995 | 5 => -151569 | 6 => -85788 | 7 => 65979 | 8 => -127497 | 9 => -242187 | 10 => -88017 | 11 => -234291 | 12 => 42138 | 13 => 109116 | _ => 0
  | 5 => match j with | 0 => 14235 | 1 => 14370 | 2 => -39438 | 3 => -151569 | 4 => -151569 | 5 => 90681 | 6 => 46140 | 7 => -35631 | 8 => 64425 | 9 => 137739 | 10 => 64425 | 11 => 137739 | 12 => -22962 | 13 => -68070 | _ => 0
  | 6 => match j with | 0 => -2748 | 1 => -1848 | 2 => -12744 | 3 => -85788 | 4 => -85788 | 5 => 46140 | 6 => 43728 | 7 => -22212 | 8 => 36300 | 9 => 83316 | 10 => 36300 | 11 => 83316 | 12 => -25896 | 13 => -21000 | _ => 0
  | 7 => match j with | 0 => -8469 | 1 => -7506 | 2 => 18774 | 3 => 65979 | 4 => 65979 | 5 => -35631 | 6 => -22212 | 7 => 21537 | 8 => -23967 | 9 => -60165 | 10 => -23967 | 11 => -60165 | 12 => 8550 | 13 => 25686 | _ => 0
  | 8 => match j with | 0 => 6879 | 1 => 7482 | 2 => -25290 | 3 => -88017 | 4 => -127497 | 5 => 64425 | 6 => 36300 | 7 => -23967 | 8 => 63463 | 9 => 102413 | 10 => 30563 | 11 => 95833 | 12 => -19806 | 13 => -45474 | _ => 0
  | 9 => match j with | 0 => 17553 | 1 => 17706 | 2 => -57510 | 3 => -234291 | 4 => -242187 | 5 => 137739 | 6 => 83316 | 7 => -60165 | 8 => 102413 | 9 => 220219 | 10 => 95833 | 11 => 218903 | 12 => -42486 | 13 => -95334 | _ => 0
  | 10 => match j with | 0 => 6879 | 1 => 7482 | 2 => -25290 | 3 => -127497 | 4 => -88017 | 5 => 64425 | 6 => 36300 | 7 => -23967 | 8 => 30563 | 9 => 95833 | 10 => 63463 | 11 => 102413 | 12 => -19806 | 13 => -45474 | _ => 0
  | 11 => match j with | 0 => 17553 | 1 => 17706 | 2 => -57510 | 3 => -242187 | 4 => -234291 | 5 => 137739 | 6 => 83316 | 7 => -60165 | 8 => 95833 | 9 => 218903 | 10 => 102413 | 11 => 220219 | 12 => -42486 | 13 => -95334 | _ => 0
  | 12 => match j with | 0 => 5838 | 1 => 4632 | 2 => 2484 | 3 => 42138 | 4 => 42138 | 5 => -22962 | 6 => -25896 | 7 => 8550 | 8 => -19806 | 9 => -42486 | 10 => -19806 | 11 => -42486 | 12 => 17448 | 13 => 6828 | _ => 0
  | 13 => match j with | 0 => -18642 | 1 => -17886 | 2 => 35730 | 3 => 109116 | 4 => 109116 | 5 => -68070 | 6 => -21000 | 7 => 25686 | 8 => -45474 | 9 => -95334 | 10 => -45474 | 11 => -95334 | 12 => 6828 | 13 => 60702 | _ => 0
  | _ => 0
private lemma hQeq_b3_21_r3_001_000 : ∀ i j : Fin 14, evalPairs [(658, w_b3_21_36), (99, w_b3_21_37), (36, w_b3_21_38), (1806, w_b3_21_39)] i.val j.val = Q_b3_21_r3_001_000 i.val j.val := by decide +kernel
private lemma hQsym_b3_21_r3_001_000 : ∀ i j : Fin 14, Q_b3_21_r3_001_000 i.val j.val = Q_b3_21_r3_001_000 j.val i.val := by decide +kernel
private def w_b3_21_40 (i : Nat) : ℤ :=
  match i with
  | 0 => 6
  | 1 => -4
  | 2 => -4
  | 4 => -4
  | 5 => 12
  | 6 => -7
  | 7 => -9
  | 8 => 7
  | 9 => -1
  | 10 => 1
  | 11 => 8
  | _ => 0
private def w_b3_21_41 (i : Nat) : ℤ :=
  match i with
  | 0 => 3
  | 1 => 4
  | 2 => -6
  | 3 => -7
  | 4 => -9
  | 5 => -2
  | 6 => -2
  | 7 => 7
  | 8 => 5
  | 9 => 12
  | _ => 0
private def w_b3_21_42 (i : Nat) : ℤ :=
  match i with
  | 0 => 6
  | 1 => 8
  | 2 => -2
  | 3 => -5
  | 4 => -6
  | 5 => -1
  | 7 => -8
  | 8 => -2
  | 9 => -7
  | 10 => 4
  | 11 => -12
  | _ => 0
private def w_b3_21_43 (i : Nat) : ℤ :=
  match i with
  | 0 => 5
  | 1 => 8
  | 2 => -7
  | 3 => -4
  | 4 => 5
  | 5 => -4
  | 6 => -3
  | 7 => -1
  | 8 => -12
  | 9 => -1
  | 10 => -3
  | 11 => 11
  | _ => 0
private def w_b3_21_44 (i : Nat) : ℤ :=
  match i with
  | 1 => 4
  | 2 => 4
  | 3 => 3
  | 4 => 3
  | 5 => 9
  | 6 => -12
  | 7 => 3
  | 8 => -5
  | 9 => 4
  | 10 => -10
  | 11 => -8
  | _ => 0
private def Q_b3_21_r3_001_001 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 258133 | 1 => 341272 | 2 => -313223 | 3 => -190610 | 4 => 141229 | 5 => -110090 | 6 => -154167 | 7 => -110525 | 8 => -447432 | 9 => -62615 | 10 => -95871 | 11 => 418279 | _ => 0
  | 1 => match j with | 0 => 341272 | 1 => 724400 | 2 => -307160 | 3 => -185988 | 4 => 389052 | 5 => 30692 | 6 => -614280 | 7 => 36380 | 8 => -973100 | 9 => 62608 | 10 => -537360 | 11 => 304984 | _ => 0
  | 2 => match j with | 0 => -313223 | 1 => -307160 | 2 => 566605 | 3 => 357562 | 4 => -124203 | 5 => 523162 | 6 => -248755 | 7 => 189715 | 8 => 452540 | 9 => 188173 | 10 => -210915 | 11 => -912701 | _ => 0
  | 3 => match j with | 0 => -190610 | 1 => -185988 | 2 => 357562 | 3 => 249044 | 4 => -27491 | 5 => 385302 | 6 => -230656 | 7 => 126159 | 8 => 236965 | 9 => 135907 | 10 => -196530 | 11 => -524024 | _ => 0
  | 4 => match j with | 0 => 141229 | 1 => 389052 | 2 => -124203 | 3 => -27491 | 4 => 354312 | 5 => 64411 | 6 => -421843 | 7 => 83206 | 8 => -645269 | 9 => 63345 | 10 => -417257 | 11 => 247023 | _ => 0
  | 5 => match j with | 0 => -110090 | 1 => 30692 | 2 => 523162 | 3 => 385302 | 4 => 64411 | 5 => 987332 | 6 => -963032 | 7 => 197285 | 8 => 29603 | 9 => 349903 | 10 => -727446 | 11 => -928952 | _ => 0
  | 6 => match j with | 0 => -154167 | 1 => -614280 | 2 => -248755 | 3 => -230656 | 4 => -421843 | 5 => -963032 | 6 => 1437513 | 7 => -264473 | 8 => 796656 | 9 => -422461 | 10 => 1171393 | 11 => 578615 | _ => 0
  | 7 => match j with | 0 => -110525 | 1 => 36380 | 2 => 189715 | 3 => 126159 | 4 => 83206 | 5 => 197285 | 6 => -264473 | 7 => 223028 | 8 => -65281 | 9 => 202573 | 10 => -284343 | 11 => -289739 | _ => 0
  | 8 => match j with | 0 => -447432 | 1 => -973100 | 2 => 452540 | 3 => 236965 | 4 => -645269 | 5 => 29603 | 6 => 796656 | 7 => -65281 | 8 => 1425487 | 9 => -59434 | 10 => 745786 | 11 => -618196 | _ => 0
  | 9 => match j with | 0 => -62615 | 1 => 62608 | 2 => 188173 | 3 => 135907 | 4 => 63345 | 5 => 349903 | 6 => -422461 | 7 => 202573 | 8 => -59434 | 9 => 251770 | 10 => -367137 | 11 => -323087 | _ => 0
  | 10 => match j with | 0 => -95871 | 1 => -537360 | 2 => -210915 | 3 => -196530 | 4 => -417257 | 5 => -727446 | 6 => 1171393 | 7 => -284343 | 8 => 745786 | 9 => -367137 | 10 => 1005813 | 11 => 443607 | _ => 0
  | 11 => match j with | 0 => 418279 | 1 => 304984 | 2 => -912701 | 3 => -524024 | 4 => 247023 | 5 => -928952 | 6 => 578615 | 7 => -289739 | 8 => -618196 | 9 => -323087 | 10 => 443607 | 11 => 1712401 | _ => 0
  | _ => 0
private lemma hQeq_b3_21_r3_001_001 : ∀ i j : Fin 12, evalPairs [(776, w_b3_21_40), (400, w_b3_21_41), (777, w_b3_21_42), (7945, w_b3_21_43), (9211, w_b3_21_44)] i.val j.val = Q_b3_21_r3_001_001 i.val j.val := by decide +kernel
private lemma hQsym_b3_21_r3_001_001 : ∀ i j : Fin 12, Q_b3_21_r3_001_001 i.val j.val = Q_b3_21_r3_001_001 j.val i.val := by decide +kernel
private def w_b3_21_45 (i : Nat) : ℤ :=
  match i with
  | 0 => 12
  | 1 => -11
  | 2 => -2
  | 3 => 2
  | 4 => 2
  | 6 => 1
  | 7 => 4
  | 10 => -1
  | _ => 0
private def w_b3_21_46 (i : Nat) : ℤ :=
  match i with
  | 0 => 2
  | 1 => -3
  | 2 => 2
  | 3 => -11
  | 4 => -11
  | 5 => 6
  | 8 => 12
  | 9 => 12
  | 10 => -6
  | _ => 0
private def Q_b3_21_r3_001_011 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 10112 | 1 => -9708 | 2 => -808 | 3 => -2576 | 4 => -2576 | 5 => 2256 | 6 => 780 | 7 => 3120 | 8 => 4512 | 9 => 4512 | 10 => -3036 | _ => 0
  | 1 => match j with | 0 => -9708 | 1 => 9557 | 2 => 302 | 3 => 4774 | 4 => 4774 | 5 => -3384 | 6 => -715 | 7 => -2860 | 8 => -6768 | 9 => -6768 | 10 => 4099 | _ => 0
  | 2 => match j with | 0 => -808 | 1 => 302 | 2 => 1012 | 3 => -4396 | 4 => -4396 | 5 => 2256 | 6 => -130 | 7 => -520 | 8 => 4512 | 9 => 4512 | 10 => -2126 | _ => 0
  | 3 => match j with | 0 => -2576 | 1 => 4774 | 2 => -4396 | 3 => 23008 | 4 => 23008 | 5 => -12408 | 6 => 130 | 7 => 520 | 8 => -24816 | 9 => -24816 | 10 => 12278 | _ => 0
  | 4 => match j with | 0 => -2576 | 1 => 4774 | 2 => -4396 | 3 => 23008 | 4 => 23008 | 5 => -12408 | 6 => 130 | 7 => 520 | 8 => -24816 | 9 => -24816 | 10 => 12278 | _ => 0
  | 5 => match j with | 0 => 2256 | 1 => -3384 | 2 => 2256 | 3 => -12408 | 4 => -12408 | 5 => 6768 | 8 => 13536 | 9 => 13536 | 10 => -6768 | _ => 0
  | 6 => match j with | 0 => 780 | 1 => -715 | 2 => -130 | 3 => 130 | 4 => 130 | 6 => 65 | 7 => 260 | 10 => -65 | _ => 0
  | 7 => match j with | 0 => 3120 | 1 => -2860 | 2 => -520 | 3 => 520 | 4 => 520 | 6 => 260 | 7 => 1040 | 10 => -260 | _ => 0
  | 8 => match j with | 0 => 4512 | 1 => -6768 | 2 => 4512 | 3 => -24816 | 4 => -24816 | 5 => 13536 | 8 => 27072 | 9 => 27072 | 10 => -13536 | _ => 0
  | 9 => match j with | 0 => 4512 | 1 => -6768 | 2 => 4512 | 3 => -24816 | 4 => -24816 | 5 => 13536 | 8 => 27072 | 9 => 27072 | 10 => -13536 | _ => 0
  | 10 => match j with | 0 => -3036 | 1 => 4099 | 2 => -2126 | 3 => 12278 | 4 => 12278 | 5 => -6768 | 6 => -65 | 7 => -260 | 8 => -13536 | 9 => -13536 | 10 => 6833 | _ => 0
  | _ => 0
private lemma hQeq_b3_21_r3_001_011 : ∀ i j : Fin 11, evalPairs [(65, w_b3_21_45), (188, w_b3_21_46)] i.val j.val = Q_b3_21_r3_001_011 i.val j.val := by decide +kernel
private lemma hQsym_b3_21_r3_001_011 : ∀ i j : Fin 11, Q_b3_21_r3_001_011 i.val j.val = Q_b3_21_r3_001_011 j.val i.val := by decide +kernel
private def w_b3_21_47 (i : Nat) : ℤ :=
  match i with
  | 0 => 8
  | 1 => -7
  | 2 => -8
  | 3 => 2
  | 4 => -4
  | 5 => -4
  | 6 => 12
  | 7 => -1
  | 8 => -4
  | 9 => -5
  | 10 => 12
  | 11 => -1
  | _ => 0
private def w_b3_21_48 (i : Nat) : ℤ :=
  match i with
  | 0 => 1
  | 1 => 3
  | 2 => 3
  | 3 => -12
  | 4 => 1
  | 5 => 3
  | 6 => 3
  | 7 => -12
  | 8 => 1
  | 9 => 3
  | 10 => 3
  | 11 => -12
  | _ => 0
private def w_b3_21_49 (i : Nat) : ℤ :=
  match i with
  | 0 => 2
  | 1 => 6
  | 2 => 11
  | 3 => -4
  | 5 => -9
  | 6 => 6
  | 7 => 1
  | 8 => -2
  | 9 => -12
  | 10 => -3
  | 11 => 3
  | _ => 0
private def w_b3_21_50 (i : Nat) : ℤ :=
  match i with
  | 0 => 2
  | 1 => -2
  | 2 => -2
  | 3 => -1
  | 4 => 2
  | 5 => -2
  | 6 => -2
  | 7 => -1
  | 8 => 2
  | 9 => -2
  | 10 => -2
  | 11 => -1
  | _ => 0
private def Q_b3_21_r3_012_000 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 244153 | 1 => -237157 | 2 => -233869 | 3 => -128626 | 4 => 242441 | 5 => -247021 | 6 => -236549 | 7 => -125402 | 8 => 241113 | 9 => -249045 | 10 => -242525 | 11 => -124074 | _ => 0
  | 1 => match j with | 0 => -237157 | 1 => 258021 | 2 => 268009 | 3 => 98186 | 4 => -240805 | 5 => 228057 | 6 => 257489 | 7 => 108230 | 8 => -244789 | 9 => 222109 | 10 => 239561 | 11 => 112214 | _ => 0
  | 2 => match j with | 0 => -233869 | 1 => 268009 | 2 => 286301 | 3 => 91538 | 4 => -240789 | 5 => 213133 | 6 => 267401 | 7 => 109894 | 8 => -248093 | 9 => 202209 | 10 => 234533 | 11 => 117198 | _ => 0
  | 3 => match j with | 0 => -128626 | 1 => 98186 | 2 => 91538 | 3 => 125339 | 4 => -126066 | 5 => 118130 | 6 => 98338 | 7 => 118675 | 8 => -123410 | 9 => 122106 | 10 => 110290 | 11 => 116019 | _ => 0
  | 4 => match j with | 0 => 242441 | 1 => -240805 | 2 => -240789 | 3 => -126066 | 4 => 242633 | 5 => -240853 | 6 => -241109 | 7 => -126018 | 8 => 242633 | 9 => -240837 | 10 => -241109 | 11 => -126018 | _ => 0
  | 5 => match j with | 0 => -247021 | 1 => 228057 | 2 => 213133 | 3 => 118130 | 4 => -240853 | 5 => 272829 | 6 => 227753 | 7 => 103238 | 8 => -234877 | 9 => 281809 | 10 => 254645 | 11 => 97262 | _ => 0
  | 6 => match j with | 0 => -236549 | 1 => 257489 | 2 => 267401 | 3 => 98338 | 4 => -241109 | 5 => 227753 | 6 => 258401 | 7 => 108154 | 8 => -245093 | 9 => 221729 | 10 => 240473 | 11 => 112138 | _ => 0
  | 7 => match j with | 0 => -125402 | 1 => 108230 | 2 => 109894 | 3 => 118675 | 4 => -126018 | 5 => 103238 | 6 => 108154 | 7 => 120347 | 8 => -126682 | 9 => 102246 | 10 => 105166 | 11 => 121011 | _ => 0
  | 8 => match j with | 0 => 241113 | 1 => -244789 | 2 => -248093 | 3 => -123410 | 4 => 242633 | 5 => -234877 | 6 => -245093 | 7 => -126682 | 8 => 243961 | 9 => -232869 | 10 => -239117 | 11 => -128010 | _ => 0
  | 9 => match j with | 0 => -249045 | 1 => 222109 | 2 => 202209 | 3 => 122106 | 4 => -240837 | 5 => 281809 | 6 => 221729 | 7 => 102246 | 8 => -232869 | 9 => 293781 | 10 => 257585 | 11 => 94278 | _ => 0
  | 10 => match j with | 0 => -242525 | 1 => 239561 | 2 => 234533 | 3 => 110290 | 4 => -241109 | 5 => 254645 | 6 => 240473 | 7 => 105166 | 8 => -239117 | 9 => 257585 | 10 => 249437 | 11 => 103174 | _ => 0
  | 11 => match j with | 0 => -124074 | 1 => 112214 | 2 => 117198 | 3 => 116019 | 4 => -126018 | 5 => 97262 | 6 => 112138 | 7 => 121011 | 8 => -128010 | 9 => 94278 | 10 => 103174 | 11 => 123003 | _ => 0
  | _ => 0
private lemma hQeq_b3_21_r3_012_000 : ∀ i j : Fin 12, evalPairs [(4, w_b3_21_47), (413, w_b3_21_48), (332, w_b3_21_49), (60539, w_b3_21_50)] i.val j.val = Q_b3_21_r3_012_000 i.val j.val := by decide +kernel
private lemma hQsym_b3_21_r3_012_000 : ∀ i j : Fin 12, Q_b3_21_r3_012_000 i.val j.val = Q_b3_21_r3_012_000 j.val i.val := by decide +kernel
private def w_b3_21_51 (i : Nat) : ℤ :=
  match i with
  | 1 => 6
  | 2 => -6
  | 3 => 12
  | 4 => -7
  | 5 => 5
  | 6 => -8
  | 7 => -12
  | 8 => 7
  | 9 => -5
  | 10 => 8
  | _ => 0
private def w_b3_21_52 (i : Nat) : ℤ :=
  match i with
  | 3 => 2
  | 4 => -2
  | 5 => -3
  | 6 => 3
  | 7 => -2
  | 8 => 2
  | 9 => 3
  | 10 => -3
  | _ => 0
private def w_b3_21_53 (i : Nat) : ℤ :=
  match i with
  | 0 => 3
  | 1 => 5
  | 2 => 5
  | 3 => -8
  | 4 => 3
  | 5 => 12
  | 6 => -8
  | 7 => -8
  | 8 => 3
  | 9 => 12
  | 10 => -8
  | _ => 0
private def Q_b3_21_r3_012_001 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 10647 | 1 => 17745 | 2 => 17745 | 3 => -28392 | 4 => 10647 | 5 => 42588 | 6 => -28392 | 7 => -28392 | 8 => 10647 | 9 => 42588 | 10 => -28392 | _ => 0
  | 1 => match j with | 0 => 17745 | 1 => 31519 | 2 => 27631 | 3 => -43432 | 4 => 15477 | 5 => 72600 | 6 => -49912 | 7 => -51208 | 8 => 20013 | 9 => 69360 | 10 => -44728 | _ => 0
  | 2 => match j with | 0 => 17745 | 1 => 27631 | 2 => 31519 | 3 => -51208 | 4 => 20013 | 5 => 69360 | 6 => -44728 | 7 => -43432 | 8 => 15477 | 9 => 72600 | 10 => -49912 | _ => 0
  | 3 => match j with | 0 => -28392 | 1 => -43432 | 2 => -51208 | 3 => 126896 | 4 => -76336 | 5 => -175440 | 6 => 135640 | 7 => 24528 | 8 => 19552 | 9 => -51696 | 10 => 15784 | _ => 0
  | 4 => match j with | 0 => 10647 | 1 => 15477 | 2 => 20013 | 3 => -76336 | 4 => 56701 | 5 => 105810 | 6 => -90480 | 7 => 19552 | 8 => -35407 | 9 => -20634 | 10 => 33696 | _ => 0
  | 5 => match j with | 0 => 42588 | 1 => 72600 | 2 => 69360 | 3 => -175440 | 4 => 105810 | 5 => 269370 | 6 => -213396 | 7 => -51696 | 8 => -20634 | 9 => 71334 | 10 => -13740 | _ => 0
  | 6 => match j with | 0 => -28392 | 1 => -49912 | 2 => -44728 | 3 => 135640 | 4 => -90480 | 5 => -213396 | 6 => 176836 | 7 => 15784 | 8 => 33696 | 9 => -13740 | 10 => -25412 | _ => 0
  | 7 => match j with | 0 => -28392 | 1 => -51208 | 2 => -43432 | 3 => 24528 | 4 => 19552 | 5 => -51696 | 6 => 15784 | 7 => 126896 | 8 => -76336 | 9 => -175440 | 10 => 135640 | _ => 0
  | 8 => match j with | 0 => 10647 | 1 => 20013 | 2 => 15477 | 3 => 19552 | 4 => -35407 | 5 => -20634 | 6 => 33696 | 7 => -76336 | 8 => 56701 | 9 => 105810 | 10 => -90480 | _ => 0
  | 9 => match j with | 0 => 42588 | 1 => 69360 | 2 => 72600 | 3 => -51696 | 4 => -20634 | 5 => 71334 | 6 => -13740 | 7 => -175440 | 8 => 105810 | 9 => 269370 | 10 => -213396 | _ => 0
  | 10 => match j with | 0 => -28392 | 1 => -44728 | 2 => -49912 | 3 => 15784 | 4 => 33696 | 5 => -13740 | 6 => -25412 | 7 => 135640 | 8 => -90480 | 9 => -213396 | 10 => 176836 | _ => 0
  | _ => 0
private lemma hQeq_b3_21_r3_012_001 : ∀ i j : Fin 11, evalPairs [(54, w_b3_21_51), (10852, w_b3_21_52), (1183, w_b3_21_53)] i.val j.val = Q_b3_21_r3_012_001 i.val j.val := by decide +kernel
private lemma hQsym_b3_21_r3_012_001 : ∀ i j : Fin 11, Q_b3_21_r3_012_001 i.val j.val = Q_b3_21_r3_012_001 j.val i.val := by decide +kernel
private def w_b3_21_54 (i : Nat) : ℤ :=
  match i with
  | 0 => 5
  | 1 => -12
  | 2 => 6
  | 3 => -5
  | 4 => 12
  | 5 => -6
  | 7 => -5
  | 8 => 5
  | _ => 0
private def w_b3_21_55 (i : Nat) : ℤ :=
  match i with
  | 0 => 2
  | 1 => -3
  | 2 => 2
  | 3 => 2
  | 4 => -3
  | 5 => 2
  | 6 => 12
  | 7 => -1
  | 8 => -1
  | 9 => -10
  | _ => 0
private def w_b3_21_56 (i : Nat) : ℤ :=
  match i with
  | 0 => 6
  | 1 => 5
  | 2 => 6
  | 3 => -6
  | 4 => -5
  | 5 => -6
  | _ => 0
private def w_b3_21_57 (i : Nat) : ℤ :=
  match i with
  | 0 => 1
  | 1 => 8
  | 3 => 1
  | 4 => 8
  | 6 => -6
  | 7 => -5
  | 8 => -5
  | 9 => -12
  | _ => 0
private def Q_b3_21_r3_012_011 (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 50711 | 1 => 84854 | 2 => 44320 | 3 => -36037 | 4 => 17414 | 5 => -42728 | 6 => -34470 | 7 => -33853 | 8 => -32353 | 9 => -82472 | _ => 0
  | 1 => match j with | 0 => 84854 | 1 => 454335 | 2 => 32166 | 3 => 17414 | 4 => 386495 | 5 => -34554 | 6 => -321132 | 7 => -259243 | 8 => -262843 | 9 => -621966 | _ => 0
  | 2 => match j with | 0 => 44320 | 1 => 32166 | 2 => 44500 | 3 => -42728 | 4 => -34554 | 5 => -42908 | 6 => 4776 | 7 => -1298 | 8 => 502 | 9 => -3980 | _ => 0
  | 3 => match j with | 0 => -36037 | 1 => 17414 | 2 => -42728 | 3 => 50711 | 4 => 84854 | 5 => 44320 | 6 => -34470 | 7 => -32353 | 8 => -33853 | 9 => -82472 | _ => 0
  | 4 => match j with | 0 => 17414 | 1 => 386495 | 2 => -34554 | 3 => 84854 | 4 => 454335 | 5 => 32166 | 6 => -321132 | 7 => -262843 | 8 => -259243 | 9 => -621966 | _ => 0
  | 5 => match j with | 0 => -42728 | 1 => -34554 | 2 => -42908 | 3 => 44320 | 4 => 32166 | 5 => 44500 | 6 => 4776 | 7 => 502 | 8 => -1298 | 9 => -3980 | _ => 0
  | 6 => match j with | 0 => -34470 | 1 => -321132 | 2 => 4776 | 3 => -34470 | 4 => -321132 | 5 => 4776 | 6 => 264132 | 7 => 193842 | 8 => 193842 | 9 => 447072 | _ => 0
  | 7 => match j with | 0 => -33853 | 1 => -259243 | 2 => -1298 | 3 => -32353 | 4 => -262843 | 5 => 502 | 6 => 193842 | 7 => 164474 | 8 => 162974 | 9 => 394450 | _ => 0
  | 8 => match j with | 0 => -32353 | 1 => -262843 | 2 => 502 | 3 => -33853 | 4 => -259243 | 5 => -1298 | 6 => 193842 | 7 => 162974 | 8 => 164474 | 9 => 394450 | _ => 0
  | 9 => match j with | 0 => -82472 | 1 => -621966 | 2 => -3980 | 3 => -82472 | 4 => -621966 | 5 => -3980 | 6 => 447072 | 7 => 394450 | 8 => 394450 | 9 => 961804 | _ => 0
  | _ => 0
private lemma hQeq_b3_21_r3_012_011 : ∀ i j : Fin 10, evalPairs [(30, w_b3_21_54), (199, w_b3_21_55), (1184, w_b3_21_56), (6541, w_b3_21_57)] i.val j.val = Q_b3_21_r3_012_011 i.val j.val := by decide +kernel
private lemma hQsym_b3_21_r3_012_011 : ∀ i j : Fin 10, Q_b3_21_r3_012_011 i.val j.val = Q_b3_21_r3_012_011 j.val i.val := by decide +kernel
private def w_b3_21_69 (i : Nat) : ℤ :=
  match i with
  | 0 => 5
  | 1 => 1
  | 2 => 1
  | 3 => 11
  | 4 => 9
  | 5 => -5
  | 6 => -12
  | 7 => -10
  | _ => 0
private def Q_b3_21_u2_one (i j : Nat) : ℤ :=
  match i with
  | 0 => match j with | 0 => 450 | 1 => 90 | 2 => 90 | 3 => 990 | 4 => 810 | 5 => -450 | 6 => -1080 | 7 => -900 | _ => 0
  | 1 => match j with | 0 => 90 | 1 => 18 | 2 => 18 | 3 => 198 | 4 => 162 | 5 => -90 | 6 => -216 | 7 => -180 | _ => 0
  | 2 => match j with | 0 => 90 | 1 => 18 | 2 => 18 | 3 => 198 | 4 => 162 | 5 => -90 | 6 => -216 | 7 => -180 | _ => 0
  | 3 => match j with | 0 => 990 | 1 => 198 | 2 => 198 | 3 => 2178 | 4 => 1782 | 5 => -990 | 6 => -2376 | 7 => -1980 | _ => 0
  | 4 => match j with | 0 => 810 | 1 => 162 | 2 => 162 | 3 => 1782 | 4 => 1458 | 5 => -810 | 6 => -1944 | 7 => -1620 | _ => 0
  | 5 => match j with | 0 => -450 | 1 => -90 | 2 => -90 | 3 => -990 | 4 => -810 | 5 => 450 | 6 => 1080 | 7 => 900 | _ => 0
  | 6 => match j with | 0 => -1080 | 1 => -216 | 2 => -216 | 3 => -2376 | 4 => -1944 | 5 => 1080 | 6 => 2592 | 7 => 2160 | _ => 0
  | 7 => match j with | 0 => -900 | 1 => -180 | 2 => -180 | 3 => -1980 | 4 => -1620 | 5 => 900 | 6 => 2160 | 7 => 1800 | _ => 0
  | 8 => 0
  | _ => 0
private lemma hQeq_b3_21_u2_one : ∀ i j : Fin 9, evalPairs [(18, w_b3_21_69)] i.val j.val = Q_b3_21_u2_one i.val j.val := by decide +kernel
private lemma hQsym_b3_21_u2_one : ∀ i j : Fin 9, Q_b3_21_u2_one i.val j.val = Q_b3_21_u2_one j.val i.val := by decide +kernel
private def coeff_b3_21_floor (r3 r4 : Fin 3) : ℤ :=
  (match r3.val with | 0 => (match r4.val with | 0 => 2995 | 1 => 60808 | _ => 3122) | 1 => (match r4.val with | 0 => 0 | 1 => 1871 | _ => 22103) | _ => (match r4.val with | 0 => 0 | 1 => 0 | _ => 7417))
private lemma hnn_b3_21_floor : ∀ r3 r4 : Fin 3, 0 ≤ coeff_b3_21_floor r3 r4 := by decide +kernel
private def coeff_b3_21_q0ab01 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => 0 | 1 => 0 | _ => (if rae then (if rbe then 11605 else 0) else (if rbe then 2645 else 0)))
private lemma hnn_b3_21_q0ab01 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_b3_21_q0ab01 re rae rbe := by decide +kernel
private def coeff_b3_21_q3aab00 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => (if rae then 0 else (if rbe then 0 else 133)) | 1 => (if rae then (if rbe then 864 else 0) else (if rbe then 18097 else 0)) | _ => 0)
private lemma hnn_b3_21_q3aab00 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_b3_21_q3aab00 re rae rbe := by decide +kernel
private def coeff_b3_21_q3aab01 (re : Fin 3) (rae rbe : Bool) : ℤ :=
  (match re.val with | 0 => 0 | 1 => 0 | _ => (if rae then (if rbe then 18990 else 0) else (if rbe then 875 else 0)))
private lemma hnn_b3_21_q3aab01 : ∀ re : Fin 3, ∀ rae rbe : Bool, 0 ≤ coeff_b3_21_q3aab01 re rae rbe := by decide +kernel
private def coeff_b3_21_q3aa01 (r2 : Fin 3) (rab rac rbc : Bool) : ℤ :=
  (match r2.val with | 0 => 0 | 1 => 0 | _ => (if rab then (if rac then (if rbc then 0 else 268) else 0) else 0))
private lemma hnn_b3_21_q3aa01 : ∀ r2 : Fin 3, ∀ rab rac rbc : Bool, 0 ≤ coeff_b3_21_q3aa01 r2 rab rac rbc := by decide +kernel
private def coeff_b3_21_q3ba00 (r2 : Fin 3) (rab rac rbc : Bool) : ℤ :=
  (match r2.val with | 0 => 0 | 1 => (if rab then 0 else (if rac then (if rbc then 541 else 0) else 0)) | _ => 0)
private lemma hnn_b3_21_q3ba00 : ∀ r2 : Fin 3, ∀ rab rac rbc : Bool, 0 ≤ coeff_b3_21_q3ba00 r2 rab rac rbc := by decide +kernel
private def coeff_b3_21_q3ba01 (r2 : Fin 3) (rab rac rbc : Bool) : ℤ :=
  (match r2.val with | 0 => 0 | 1 => (if rab then (if rac then (if rbc then 0 else 997) else 0) else 0) | _ => (if rab then (if rac then (if rbc then 0 else 18657) else 0) else (if rac then (if rbc then 260 else 478) else (if rbc then 0 else 506))))
private lemma hnn_b3_21_q3ba01 : ∀ r2 : Fin 3, ∀ rab rac rbc : Bool, 0 ≤ coeff_b3_21_q3ba01 r2 rab rac rbc := by decide +kernel
private def coeff_b3_21_b3ts001 (re : Fin 3) (rae rbe rce : Bool) : ℤ :=
  (match re.val with | 0 => (if rae then 0 else (if rbe then 0 else (if rce then 1077773 else 0))) | 1 => (if rae then (if rbe then (if rce then 0 else 1209218) else 0) else (if rbe then (if rce then 0 else 152240) else (if rce then 0 else 76162))) | _ => (if rae then (if rbe then (if rce then 299299 else 0) else 0) else (if rbe then (if rce then 5000000 else 1481366) else (if rce then 275558 else 0))))
private lemma hnn_b3_21_b3ts001 : ∀ re : Fin 3, ∀ rae rbe rce : Bool, 0 ≤ coeff_b3_21_b3ts001 re rae rbe rce := by decide +kernel
private def c_b3_21_de00s (g : CG5) : ℤ :=
  t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_b3_21_r3_001_000 g +
  t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_b3_21_r3_001_001 g +
  t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_b3_21_r3_001_011 g +
  t_q3b_a_tree 0 coeff_b3_21_q3ba00 g +
  (13714 : ℤ) * t_b3_q3a 0 0 1 g
private def c_b3_21_de00a (g : CG5) : ℤ :=
  t_b3_ts_tree 0 1 coeff_b3_21_b3ts001 g
private def c_b3_21_de01s (g : CG5) : ℤ :=
  t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_b3_21_r3_012_000 g +
  t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_b3_21_r3_012_001 g +
  t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_b3_21_r3_012_011 g +
  t_q3a_a_tree 1 coeff_b3_21_q3aa01 g +
  t_q3b_a_tree 1 coeff_b3_21_q3ba01 g
private def c_b3_21_de01a (_g : CG5) : ℤ := 0
private def c_b3_21_cd00s (g : CG5) : ℤ :=
  t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_b3_21_cb_r2_00 g +
  t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 Q_b3_21_deg_r2_00_0 g +
  t_q3a_ab_tree 0 coeff_b3_21_q3aab00 g
private def c_b3_21_cd00a (_g : CG5) : ℤ := 0
private def c_b3_21_cd01s (g : CG5) : ℤ :=
  t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_b3_21_cb_r2_01 g +
  t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_b3_21_deg_r2_01_0 g +
  t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_b3_21_deg_r2_01_1 g +
  t_q0_ab_tree 1 coeff_b3_21_q0ab01 g +
  t_q3a_ab_tree 1 coeff_b3_21_q3aab01 g
private def c_b3_21_cd01a (_g : CG5) : ℤ := 0
private lemma c_b3_21_de00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_21_de00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_21_de00s, t_b3_q3a, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hb, hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_b3_21_de00s, t_b3_q3a, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hb, hbn]
private lemma c_b3_21_de00a_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_21_de00a x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_21_de00a, t_b3_ts_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_b3_21_de00a, t_b3_ts_tree, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_21_de01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_21_de01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_21_de01s, t_q3a_a_tree, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_b3_21_de01s, t_q3a_a_tree, t_q3b_a_tree, t_sos_r3_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_21_de01a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_21_de01a x = 0 := by
  rfl
private lemma c_b3_21_cd00s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_21_cd00s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_21_cd00s, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (0 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 0 = false := by rw [← fin3_beq_zero x.c1]; exact hb
    dsimp only [c_b3_21_cd00s, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_21_cd00a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 0) : c_b3_21_cd00a x = 0 := by
  rfl
private lemma c_b3_21_cd01s_zero (x : CG5) (h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_21_cd01s x = 0 := by
  rcases h with h0 | h1
  · have hb : (x.c0 == (0 : Fin 3)) = false := beq_false_of_ne h0
    have hbn : Nat.beq x.c0.val 0 = false := by rw [← fin3_beq_zero x.c0]; exact hb
    dsimp only [c_b3_21_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
  · have hb : (x.c1 == (1 : Fin 3)) = false := beq_false_of_ne h1
    have hbn : Nat.beq x.c1.val 1 = false := by rw [← fin3_beq_one x.c1]; exact hb
    dsimp only [c_b3_21_cd01s, t_q0_ab_tree, t_q3a_ab_tree, t_sos_cb_r2_mat, t_sos_deg_r2_mat, Fin.val_zero, Fin.val_one]
    simp [hbn]
private lemma c_b3_21_cd01a_zero (x : CG5) (_h : x.c0 ≠ 0 ∨ x.c1 ≠ 1) : c_b3_21_cd01a x = 0 := by
  rfl
private lemma c_b3_21_de00s_sym (x : CG5) : c_b3_21_de00s (swap34CG5 x) = c_b3_21_de00s x := by
  dsimp only [c_b3_21_de00s]
  have hs_0 : t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_b3_21_r3_001_000 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false false idx_r3_001_000 Q_b3_21_r3_001_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_21_r3_001_000 ⟨_, idx_r3_001_000_lt _ _ _ _⟩ ⟨_, idx_r3_001_000_lt _ _ _ _⟩
    · rfl
  have hs_1 : t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_b3_21_r3_001_001 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false false true idx_r3_001_001 Q_b3_21_r3_001_001 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_21_r3_001_001 ⟨_, idx_r3_001_001_lt _ _ _ _⟩ ⟨_, idx_r3_001_001_lt _ _ _ _⟩
    · rfl
  have hs_2 : t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_b3_21_r3_001_011 (swap34CG5 x) = t_sos_r3_mat 0 0 1 false true true idx_r3_001_011 Q_b3_21_r3_001_011 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_21_r3_001_011 ⟨_, idx_r3_001_011_lt _ _ _ _⟩ ⟨_, idx_r3_001_011_lt _ _ _ _⟩
    · rfl
  have hs_3 : t_q3b_a_tree 0 coeff_b3_21_q3ba00 (swap34CG5 x) = t_q3b_a_tree 0 coeff_b3_21_q3ba00 x := by
    dsimp only [t_q3b_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3b_kern_comm _ _ _)
  have hs_4 : (13714 : ℤ) * t_b3_q3a 0 0 1 (swap34CG5 x) = (13714 : ℤ) * t_b3_q3a 0 0 1 x := by
    dsimp only [t_b3_q3a, swap34CG5]; congr 1; split_ifs <;> first | rfl | exact q3a_kern_comm _ _ _
  rw [hs_0, hs_1, hs_2, hs_3, hs_4]
private lemma c_b3_21_de01s_sym (x : CG5) : c_b3_21_de01s (swap34CG5 x) = c_b3_21_de01s x := by
  dsimp only [c_b3_21_de01s]
  have hs_0 : t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_b3_21_r3_012_000 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false false idx_r3_012_000 Q_b3_21_r3_012_000 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_21_r3_012_000 ⟨_, idx_r3_012_000_lt _ _ _ _⟩ ⟨_, idx_r3_012_000_lt _ _ _ _⟩
    · rfl
  have hs_1 : t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_b3_21_r3_012_001 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false false true idx_r3_012_001 Q_b3_21_r3_012_001 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_21_r3_012_001 ⟨_, idx_r3_012_001_lt _ _ _ _⟩ ⟨_, idx_r3_012_001_lt _ _ _ _⟩
    · rfl
  have hs_2 : t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_b3_21_r3_012_011 (swap34CG5 x) = t_sos_r3_mat 0 1 2 false true true idx_r3_012_011 Q_b3_21_r3_012_011 x := by
    dsimp only [t_sos_r3_mat, swap34CG5]; split_ifs
    · exact hQsym_b3_21_r3_012_011 ⟨_, idx_r3_012_011_lt _ _ _ _⟩ ⟨_, idx_r3_012_011_lt _ _ _ _⟩
    · rfl
  have hs_3 : t_q3a_a_tree 1 coeff_b3_21_q3aa01 (swap34CG5 x) = t_q3a_a_tree 1 coeff_b3_21_q3aa01 x := by
    dsimp only [t_q3a_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  have hs_4 : t_q3b_a_tree 1 coeff_b3_21_q3ba01 (swap34CG5 x) = t_q3b_a_tree 1 coeff_b3_21_q3ba01 x := by
    dsimp only [t_q3b_a_tree, swap34CG5]; split_ifs <;> first | rfl | (congr 1; exact q3b_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3, hs_4]
private lemma c_b3_21_cd00s_sym (x : CG5) : c_b3_21_cd00s (swap23CG5 x) = c_b3_21_cd00s x := by
  dsimp only [c_b3_21_cd00s]
  have hs_0 : t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_b3_21_cb_r2_00 (swap23CG5 x) = t_sos_cb_r2_mat 0 0 idx_cb_r2_00 Q_b3_21_cb_r2_00 x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_21_cb_r2_00 ⟨_, idx_cb_r2_00_lt _ _ _⟩ ⟨_, idx_cb_r2_00_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 Q_b3_21_deg_r2_00_0 (swap23CG5 x) = t_sos_deg_r2_mat 0 0 false idx_deg_r2_00_0 Q_b3_21_deg_r2_00_0 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_21_deg_r2_00_0 ⟨_, idx_deg_r2_00_0_lt _ _ _⟩ ⟨_, idx_deg_r2_00_0_lt _ _ _⟩)
  have hs_2 : t_q3a_ab_tree 0 coeff_b3_21_q3aab00 (swap23CG5 x) = t_q3a_ab_tree 0 coeff_b3_21_q3aab00 x := by
    dsimp only [t_q3a_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2]
private lemma c_b3_21_cd01s_sym (x : CG5) : c_b3_21_cd01s (swap23CG5 x) = c_b3_21_cd01s x := by
  dsimp only [c_b3_21_cd01s]
  have hs_0 : t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_b3_21_cb_r2_01 (swap23CG5 x) = t_sos_cb_r2_mat 0 1 idx_cb_r2_01 Q_b3_21_cb_r2_01 x := by
    dsimp only [t_sos_cb_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_21_cb_r2_01 ⟨_, idx_cb_r2_01_lt _ _ _⟩ ⟨_, idx_cb_r2_01_lt _ _ _⟩)
  have hs_1 : t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_b3_21_deg_r2_01_0 (swap23CG5 x) = t_sos_deg_r2_mat 0 1 false idx_deg_r2_01_0 Q_b3_21_deg_r2_01_0 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_21_deg_r2_01_0 ⟨_, idx_deg_r2_01_0_lt _ _ _⟩ ⟨_, idx_deg_r2_01_0_lt _ _ _⟩)
  have hs_2 : t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_b3_21_deg_r2_01_1 (swap23CG5 x) = t_sos_deg_r2_mat 0 1 true idx_deg_r2_01_1 Q_b3_21_deg_r2_01_1 x := by
    dsimp only [t_sos_deg_r2_mat, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact hQsym_b3_21_deg_r2_01_1 ⟨_, idx_deg_r2_01_1_lt _ _ _⟩ ⟨_, idx_deg_r2_01_1_lt _ _ _⟩)
  have hs_3 : t_q0_ab_tree 1 coeff_b3_21_q0ab01 (swap23CG5 x) = t_q0_ab_tree 1 coeff_b3_21_q0ab01 x := by
    dsimp only [t_q0_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q0_kern_comm _ _ _)
  have hs_4 : t_q3a_ab_tree 1 coeff_b3_21_q3aab01 (swap23CG5 x) = t_q3a_ab_tree 1 coeff_b3_21_q3aab01 x := by
    dsimp only [t_q3a_ab_tree, swap23CG5]; split_ifs <;> first | rfl | (congr 1; exact q3a_kern_comm _ _ _)
  rw [hs_0, hs_1, hs_2, hs_3, hs_4]
private def cert_b3_21 (g : CG5) : ℤ :=
  (60 : ℤ) * t_e_ge 3 25 g + t_sos_u2_one_mat Q_b3_21_u2_one g + t_sos_r1_0_mat Q_b3_21_r1_0 g + t_floor_tree coeff_b3_21_floor g + ((c_b3_21_de00s g + c_b3_21_de00a g) + (c_b3_21_de01s g + c_b3_21_de01a g)) + ((c_b3_21_cd00s g + c_b3_21_cd00a g) + (c_b3_21_cd01s g + c_b3_21_cd01a g))
private def symFast_b3_21 (g : CG5) : ℤ :=
  (60 : ℤ) * (72 * eCount g * 25 - 1440 * 3) + sum_u2_fast Q_b3_21_u2_one g + sum_r1_fast Q_b3_21_r1_0 g + sum_floor_fast coeff_b3_21_floor g + sum_de_fast c_b3_21_de00s c_b3_21_de00a c_b3_21_de01s c_b3_21_de01a g + sum_cd_fast c_b3_21_cd00s c_b3_21_cd00a c_b3_21_cd01s c_b3_21_cd01a g
private lemma symEval720_cert_b3_21_eq (g : CG5) : symEval720 cert_b3_21 g = symFast_b3_21 g := by
  unfold cert_b3_21 symFast_b3_21
  rw [symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_add, symEval720_const_mul]
  rw [symEval720_t_e_ge 3 25 g, symEval720_u2_mat Q_b3_21_u2_one hQsym_b3_21_u2_one g, symEval720_r1_mat Q_b3_21_r1_0 hQsym_b3_21_r1_0 g, symEval720_floor_tree coeff_b3_21_floor g, symEval720_de_fast c_b3_21_de00s c_b3_21_de00a c_b3_21_de01s c_b3_21_de01a c_b3_21_de00s_zero c_b3_21_de00a_zero c_b3_21_de01s_zero c_b3_21_de01a_zero c_b3_21_de00s_sym c_b3_21_de01s_sym g, symEval720_cd_fast c_b3_21_cd00s c_b3_21_cd00a c_b3_21_cd01s c_b3_21_cd01a c_b3_21_cd00s_zero c_b3_21_cd00a_zero c_b3_21_cd01s_zero c_b3_21_cd01a_zero c_b3_21_cd00s_sym c_b3_21_cd01s_sym g]
private lemma cert_b3_21_neg_0 : ∀ i : Fin 10, symFast_b3_21 (canon71 i.val) < 0 := by decide +kernel
private lemma cert_b3_21_neg_1 : ∀ i : Fin 10, symFast_b3_21 (canon71 (10 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_21_neg_2 : ∀ i : Fin 10, symFast_b3_21 (canon71 (20 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_21_neg_3 : ∀ i : Fin 10, symFast_b3_21 (canon71 (30 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_21_neg_4 : ∀ i : Fin 10, symFast_b3_21 (canon71 (40 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_21_neg_5 : ∀ i : Fin 10, symFast_b3_21 (canon71 (50 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_21_neg_6 : ∀ i : Fin 11, symFast_b3_21 (canon71 (60 + i.val)) < 0 := by decide +kernel
private lemma cert_b3_21_neg : ∀ k : Fin 71, symEval720 cert_b3_21 (canon71 k.val) < 0 := by
  have h := fin71_of_chunks (fun n => symFast_b3_21 (canon71 n) < 0) cert_b3_21_neg_0 cert_b3_21_neg_1 cert_b3_21_neg_2 cert_b3_21_neg_3 cert_b3_21_neg_4 cert_b3_21_neg_5 cert_b3_21_neg_6
  intro k; rw [symEval720_cert_b3_21_eq]; exact h k

private lemma caseB_3col_exists_21_cov {V : Type} [Fintype V] (H : SimpleGraph V)
    (hTF : H.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (h3e : 3 * Fintype.card V ^ 2 < 25 * H.edgeSet.ncard)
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
    ∃ a b c : V, a ≠ b ∧ col a = col b ∧ col c ≠ col a ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c ∧
      Fintype.card V ≤ 2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard := by
  classical
  by_contra hno; push Not at hno
  have he_ge : (3 : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ (25 : ℤ) * (H.edgeSet.ncard : ℤ) := by exact_mod_cast h3e.le
  refine flag5_3col_refute H hTF hn col hcol cert_b3_21 cert_b3_21_neg (fun π => ?_)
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
  have hb3_001' : ∀ a b c : V, ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj b c →
      col' a = 0 → col' b = 0 → col' c = 1 →
      2 * (H.neighborSet a ∪ H.neighborSet b ∪ H.neighborSet c).ncard < Fintype.card V := by
    intro a b c _ hac hbc ha hb hc
    by_cases hab : a = b
    · subst hab; rw [Set.union_self]; exact hCaseB a c hac
    · have hcab : col a = col b := π.injective (ha.trans hb.symm)
      have hcca : col c ≠ col a := fun h => by
        have : col' c = col' a := congrArg π h; rw [ha, hc] at this; exact absurd this (by decide)
      exact hno a b c hab hcab hcca hac hbc
  dsimp only [cert_b3_21]
  have h_e : 0 ≤ ∑ v : Fin 5 → V, (60 : ℤ) * t_e_ge 3 25 (maskCG5 H col' v) := by
    exact sum_const_mul_nonneg (c := (60 : ℤ)) (by norm_num) (sum_t_e_ge_nonneg H col' 3 25 he_ge)
  have h_u2 : 0 ≤ ∑ v : Fin 5 → V, t_sos_u2_one_mat Q_b3_21_u2_one (maskCG5 H col' v) := by
    have h := sum_t_sos_u2_one_list_nonneg H col' [(18, w_b3_21_69)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num)
    simpa only [t_sos_u2_one_mat_eq [(18, w_b3_21_69)] Q_b3_21_u2_one hQeq_b3_21_u2_one] using h
  have h_r1 : 0 ≤ ∑ v : Fin 5 → V, t_sos_r1_0_mat Q_b3_21_r1_0 (maskCG5 H col' v) := by
    have h := sum_t_sos_r1_0_list_nonneg H col' [(91, w_b3_21_30), (6, w_b3_21_31), (21, w_b3_21_32), (35, w_b3_21_33), (61, w_b3_21_34), (378, w_b3_21_35)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    simpa only [t_sos_r1_0_mat_eq [(91, w_b3_21_30), (6, w_b3_21_31), (21, w_b3_21_32), (35, w_b3_21_33), (61, w_b3_21_34), (378, w_b3_21_35)] Q_b3_21_r1_0 hQeq_b3_21_r1_0] using h
  have h_fl : 0 ≤ ∑ v : Fin 5 → V, t_floor_tree coeff_b3_21_floor (maskCG5 H col' v) := by
    exact sum_t_floor_tree_nonneg H col' hcol' hpair' hα coeff_b3_21_floor hnn_b3_21_floor
  have h_de00s : 0 ≤ ∑ v : Fin 5 → V, c_b3_21_de00s (maskCG5 H col' v) := by
    dsimp only [c_b3_21_de00s]
    have hs_0 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false false false idx_r3_001_000 [(658, w_b3_21_36), (99, w_b3_21_37), (36, w_b3_21_38), (1806, w_b3_21_39)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false false false 14 idx_r3_001_000 idx_r3_001_000_lt [(658, w_b3_21_36), (99, w_b3_21_37), (36, w_b3_21_38), (1806, w_b3_21_39)] Q_b3_21_r3_001_000 hQeq_b3_21_r3_001_000] using h)
    have hs_1 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false false true idx_r3_001_001 [(776, w_b3_21_40), (400, w_b3_21_41), (777, w_b3_21_42), (7945, w_b3_21_43), (9211, w_b3_21_44)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false false true 12 idx_r3_001_001 idx_r3_001_001_lt [(776, w_b3_21_40), (400, w_b3_21_41), (777, w_b3_21_42), (7945, w_b3_21_43), (9211, w_b3_21_44)] Q_b3_21_r3_001_001 hQeq_b3_21_r3_001_001] using h)
    have hs_2 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 0 1 false true true idx_r3_001_011 [(65, w_b3_21_45), (188, w_b3_21_46)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 0 1 false true true 11 idx_r3_001_011 idx_r3_001_011_lt [(65, w_b3_21_45), (188, w_b3_21_46)] Q_b3_21_r3_001_011 hQeq_b3_21_r3_001_011] using h)
    have hs_3 := sum_t_q3b_a_tree_nonneg H col' hdeg hQ3b 0 coeff_b3_21_q3ba00 hnn_b3_21_q3ba00
    have hs_4 := sum_const_mul_nonneg (c := (13714 : ℤ)) (by norm_num) (sum_t_b3_q3a_nonneg H col' 0 0 1 hb3_001' hQ3a)
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3) hs_4
  have h_de00a : 0 ≤ ∑ v : Fin 5 → V, c_b3_21_de00a (maskCG5 H col' v) := by
    dsimp only [c_b3_21_de00a]
    have hs_0 := sum_t_b3_ts_tree_nonneg H col' 0 1 hb3_001' coeff_b3_21_b3ts001 hnn_b3_21_b3ts001
    exact hs_0
  have h_de01s : 0 ≤ ∑ v : Fin 5 → V, c_b3_21_de01s (maskCG5 H col' v) := by
    dsimp only [c_b3_21_de01s]
    have hs_0 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false false false idx_r3_012_000 [(4, w_b3_21_47), (413, w_b3_21_48), (332, w_b3_21_49), (60539, w_b3_21_50)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false false false 12 idx_r3_012_000 idx_r3_012_000_lt [(4, w_b3_21_47), (413, w_b3_21_48), (332, w_b3_21_49), (60539, w_b3_21_50)] Q_b3_21_r3_012_000 hQeq_b3_21_r3_012_000] using h)
    have hs_1 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false false true idx_r3_012_001 [(54, w_b3_21_51), (10852, w_b3_21_52), (1183, w_b3_21_53)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false false true 11 idx_r3_012_001 idx_r3_012_001_lt [(54, w_b3_21_51), (10852, w_b3_21_52), (1183, w_b3_21_53)] Q_b3_21_r3_012_001 hQeq_b3_21_r3_012_001] using h)
    have hs_2 := (by have h := sum_t_sos_r3_list_nonneg H col' 0 1 2 false true true idx_r3_012_011 [(30, w_b3_21_54), (199, w_b3_21_55), (1184, w_b3_21_56), (6541, w_b3_21_57)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num); simpa only [t_sos_r3_mat_eq 0 1 2 false true true 10 idx_r3_012_011 idx_r3_012_011_lt [(30, w_b3_21_54), (199, w_b3_21_55), (1184, w_b3_21_56), (6541, w_b3_21_57)] Q_b3_21_r3_012_011 hQeq_b3_21_r3_012_011] using h)
    have hs_3 := sum_t_q3a_a_tree_nonneg H col' hdeg hQ3a 1 coeff_b3_21_q3aa01 hnn_b3_21_q3aa01
    have hs_4 := sum_t_q3b_a_tree_nonneg H col' hdeg hQ3b 1 coeff_b3_21_q3ba01 hnn_b3_21_q3ba01
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3) hs_4
  have h_de01a : 0 ≤ ∑ v : Fin 5 → V, c_b3_21_de01a (maskCG5 H col' v) := by
    exact sum_zero_nonneg
  have h_cd00s : 0 ≤ ∑ v : Fin 5 → V, c_b3_21_cd00s (maskCG5 H col' v) := by
    dsimp only [c_b3_21_cd00s]
    have hs_0 := (by have h := sum_t_sos_cb_r2_list_nonneg H col' hCaseB 0 0 idx_cb_r2_00 [(90, w_b3_21_58), (88, w_b3_21_59)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_cb_r2_mat_eq 0 0 9 idx_cb_r2_00 idx_cb_r2_00_lt [(90, w_b3_21_58), (88, w_b3_21_59)] Q_b3_21_cb_r2_00 hQeq_b3_21_cb_r2_00] using h)
    have hs_1 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 0 false idx_deg_r2_00_0 [(56, w_b3_21_63), (13, w_b3_21_64)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_deg_r2_mat_eq 0 0 false 9 idx_deg_r2_00_0 idx_deg_r2_00_0_lt [(56, w_b3_21_63), (13, w_b3_21_64)] Q_b3_21_deg_r2_00_0 hQeq_b3_21_deg_r2_00_0] using h)
    have hs_2 := sum_t_q3a_ab_tree_nonneg H col' hCaseB hQ3a 0 coeff_b3_21_q3aab00 hnn_b3_21_q3aab00
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (hs_0) hs_1) hs_2
  have h_cd00a : 0 ≤ ∑ v : Fin 5 → V, c_b3_21_cd00a (maskCG5 H col' v) := by
    exact sum_zero_nonneg
  have h_cd01s : 0 ≤ ∑ v : Fin 5 → V, c_b3_21_cd01s (maskCG5 H col' v) := by
    dsimp only [c_b3_21_cd01s]
    have hs_0 := (by have h := sum_t_sos_cb_r2_list_nonneg H col' hCaseB 0 1 idx_cb_r2_01 [(42, w_b3_21_60), (411, w_b3_21_61), (4660, w_b3_21_62)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num); simpa only [t_sos_cb_r2_mat_eq 0 1 8 idx_cb_r2_01 idx_cb_r2_01_lt [(42, w_b3_21_60), (411, w_b3_21_61), (4660, w_b3_21_62)] Q_b3_21_cb_r2_01 hQeq_b3_21_cb_r2_01] using h)
    have hs_1 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 1 false idx_deg_r2_01_0 [(288, w_b3_21_65), (278, w_b3_21_66)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_deg_r2_mat_eq 0 1 false 8 idx_deg_r2_01_0 idx_deg_r2_01_0_lt [(288, w_b3_21_65), (278, w_b3_21_66)] Q_b3_21_deg_r2_01_0 hQeq_b3_21_deg_r2_01_0] using h)
    have hs_2 := (by have h := sum_t_sos_deg_r2_list_nonneg H col' hdeg 0 1 true idx_deg_r2_01_1 [(18, w_b3_21_67), (110, w_b3_21_68)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num); simpa only [t_sos_deg_r2_mat_eq 0 1 true 7 idx_deg_r2_01_1 idx_deg_r2_01_1_lt [(18, w_b3_21_67), (110, w_b3_21_68)] Q_b3_21_deg_r2_01_1 hQeq_b3_21_deg_r2_01_1] using h)
    have hs_3 := sum_t_q0_ab_tree_nonneg H col' hCaseB hQ0 1 coeff_b3_21_q0ab01 hnn_b3_21_q0ab01
    have hs_4 := sum_t_q3a_ab_tree_nonneg H col' hCaseB hQ3a 1 coeff_b3_21_q3aab01 hnn_b3_21_q3aab01
    simp only [Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (hs_0) hs_1) hs_2) hs_3) hs_4
  have h_cd01a : 0 ≤ ∑ v : Fin 5 → V, c_b3_21_cd01a (maskCG5 H col' v) := by
    exact sum_zero_nonneg
  simp only [Finset.sum_add_distrib]
  linarith



end CertsB3_21

end OMA.P_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro V _ H col
  dsimp only
  intro hTF hcol _ hn12 h3e _ hα _ _ _ _ _ hpair _ _ _ hCaseB _ _ hQ _ hno21
  classical
  exfalso
  have hn_pos : 0 < Fintype.card V := by omega
  have hdeg : ∀ v : V, 5 * (H.neighborSet v).ncard < 2 * Fintype.card V :=
    fun v => OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.deg_lt_two_fifths_of_alpha H hTF hα v
  have hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
        50 * ((H.induce W).edgeSet.ncard : ℤ) := fun W hW => (hQ W hW).1
  have hQ3a : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((H.induce W).edgeSet.ncard : ℤ) := fun W hW => (hQ W hW).2.1
  have hQ3b : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
      22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((H.induce W).edgeSet.ncard : ℤ) := fun W hW => (hQ W hW).2.2
  obtain ⟨a, b, c, hab, hca, hcb, hnac, hnbc, hcov⟩ :=
    OMA.P_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1_H1.caseB_3col_exists_21_cov
      H hTF col hcol hn_pos h3e hα hdeg hpair hCaseB hQ0 hQ3a hQ3b
  have hlt := hno21 a b c hab hca hcb hnac hnbc
  omega
