import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H1_R1
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
/-!
# Erdős–Oler, one circle fewer: a counterexample gives a configuration

This corresponds to Sections 2.1 and 2.2 and the face count of Section 2.3 of
G. Wang, J. Yue, X. Zeng, A proof of the Erdős–Oler conjecture, arXiv:2612.21789v1 (14 December 2026);
the argument here differs in places and proves the cited results
that it needs.
Version 2 withdraws the paper; its authors write that they found a Japanese computer-assisted proof posted on GitHub on
December 1, 2026, and are therefore withdrawing that version. No new result is claimed; this is a formalization,
prepared with AI assistance.

The step uses the polygonal bound of Oler and of Folkman and Graham and the corner lemma of Davis, as the paper does;
both are proved here.

The plane geometry and the triangulations of a finite point set, including their construction, edge flips and the local
Folkman–Graham inequality, are adapted from the merged proof of wp-erdos-oler-conjecture.R1.H1 in this repository:
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/269695
-- This file is generated from many modules; comments and unused declarations are removed.
namespace ErdosOler.Close1
end ErdosOler.Close1
namespace ErdosOler.Close1B
end ErdosOler.Close1B
namespace ErdosOler.Disk
end ErdosOler.Disk
namespace ErdosOler.Foundations.F1
end ErdosOler.Foundations.F1
namespace ErdosOler.GlueA
end ErdosOler.GlueA
namespace ErdosOler.GlueB
end ErdosOler.GlueB
namespace ErdosOler.M1
end ErdosOler.M1
namespace ErdosOler.M2
end ErdosOler.M2
namespace ErdosOler.M3
end ErdosOler.M3
namespace ErdosOler.M3.PlaneMap
end ErdosOler.M3.PlaneMap
namespace ErdosOler.M4
end ErdosOler.M4
namespace ErdosOler.M6Struct
end ErdosOler.M6Struct
namespace ErdosOler.Metric
end ErdosOler.Metric
namespace ErdosOler.Structure
end ErdosOler.Structure
section
namespace ErdosOler.Split.Half
open Finset OMA.S_wp_erdos_oler_conjecture
def W1 : Prop :=
 ∀ (k : ℕ) (a : ℝ), 3 ≤ k → 0 ≤ a → Packs (k * (k + 1) / 2 - 1) a → a < 2 * (k - 1) + 2 * √3 →
 ∃ (k n s : ℕ) (_ : NeZero (s * k)) (q : Fin n → ℂ) (c : ZMod (s * k) → Fin n) (r : ℂ)
 (o : ZMod (s * k) → ℂ) (u : ZMod (s * k) → ℝ),
 let D := fun x y z : ℂ => (star (y - x) * (z - x)).im
 let j := fun i : ZMod (s * k) => if s = 3 then 2 * (i.val / k) else [0, 1, 3, 4].getD (i.val / k) 0
 let e := fun i => r * Complex.exp (Real.pi / 3 * Complex.I) ^ j i
 let h := fun i x => (star (e i) * (x - q (c i))).re
 let l := fun i => h i (q (c (i + 1)))
 3 ≤ k ∧ (s = 3 ∧ 2 * n = k * (k + 3) ∨ s = 4 ∧ n = k * (k + 2)) ∧ ‖r‖ = 1 ∧ c.Injective ∧
 (∀ x y, x ≠ y → 1 ≤ dist (q x) (q y)) ∧
 (∀ i, let d := fun x => D (o i) (o i + e i) (q x)
  0 ≤ u i ∧ u i < 1 / 2 ∧ (j (i + 1) ≠ j i → u (i + 1) = 0) ∧ d (c i) = u i ∧ d (c (i + 1)) = u (i + 1) ∧
  0 < l i ∧ dist (q (c i)) (q (c (i + 1))) < √3 ∧ ∀ x, 0 ≤ d x ∧ (x ≠ c i → x ≠ c (i + 1) →
   h i (q x) ≤ 0 ∨ l i ≤ h i (q x) ∨ 0 < D (q (c i)) (q (c (i + 1))) (q x))) ∧
 ∑ i, l i ≤ s * k ∧
 ∑ i, (2 / √3 * (D 0 (q (c i)) (q (c (i + 1))) + l i * (u i + u (i + 1))) + l i) < 2 * n ∧
 ∃ K, Convex ℝ K ∧ (∀ x, q x ∈ K) ∧ ∀ z ∈ K, ∃ x, dist z (q x) < 1
def W2 : Prop :=
 ∀ (k n s : ℕ) (_ : NeZero (s * k)) (q : Fin n → ℂ) (c : ZMod (s * k) → Fin n) (r : ℂ)
 (o : ZMod (s * k) → ℂ) (u : ZMod (s * k) → ℝ),
 let D := fun x y z : ℂ => (star (y - x) * (z - x)).im
 let j := fun i : ZMod (s * k) => if s = 3 then 2 * (i.val / k) else [0, 1, 3, 4].getD (i.val / k) 0
 let e := fun i => r * Complex.exp (Real.pi / 3 * Complex.I) ^ j i
 let h := fun i x => (star (e i) * (x - q (c i))).re
 let l := fun i => h i (q (c (i + 1)))
 (3 ≤ k ∧ (s = 3 ∧ 2 * n = k * (k + 3) ∨ s = 4 ∧ n = k * (k + 2)) ∧ ‖r‖ = 1 ∧ c.Injective ∧
 (∀ x y, x ≠ y → 1 ≤ dist (q x) (q y)) ∧
 (∀ i, let d := fun x => D (o i) (o i + e i) (q x)
  0 ≤ u i ∧ u i < 1 / 2 ∧ (j (i + 1) ≠ j i → u (i + 1) = 0) ∧ d (c i) = u i ∧ d (c (i + 1)) = u (i + 1) ∧
  0 < l i ∧ dist (q (c i)) (q (c (i + 1))) < √3 ∧ ∀ x, 0 ≤ d x ∧ (x ≠ c i → x ≠ c (i + 1) →
   h i (q x) ≤ 0 ∨ l i ≤ h i (q x) ∨ 0 < D (q (c i)) (q (c (i + 1))) (q x))) ∧
 ∑ i, l i ≤ s * k ∧
 ∑ i, (2 / √3 * (D 0 (q (c i)) (q (c (i + 1))) + l i * (u i + u (i + 1))) + l i) < 2 * n ∧
  ∃ K, Convex ℝ K ∧ (∀ x, q x ∈ K) ∧ ∀ z ∈ K, ∃ x, dist z (q x) < 1) →
 ∃ F : Finset (Fin n × Fin n × Fin n),
  let T := fun t : Fin n × Fin n × Fin n => {p | 0 < D (q t.1) (q t.2.1) p ∧ 0 < D (q t.2.1) (q t.2.2) p ∧
   0 < D (q t.2.2) (q t.1) p}
  let N := fun x y => #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]}
  let M := fun x y => #{i | x = c i ∧ y = c (i + 1)}
 (∀ t ∈ F, t.1 < t.2.1 ∧ t.1 < t.2.2 ∧ 0 < D (q t.1) (q t.2.1) (q t.2.2) ∧ ∃ z R, R < 1 ∧
  dist (q t.1) z = R ∧ dist (q t.2.1) z = R ∧ dist (q t.2.2) z = R ∧ ∀ x, R ≤ dist (q x) z) ∧
 (F : Set _).PairwiseDisjoint T ∧
 (∀ x y, N x y ≤ 1 ∧ N x y + M y x = N y x + M x y) ∧
 (∀ v, ∃ t ∈ F, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) ∧ #F + s * k + 2 = 2 * n
end ErdosOler.Split.Half
end
section
namespace ErdosOler.M2
open OMA.S_wp_erdos_oler_conjecture
open scoped BigOperators
abbrev P2 := EuclideanSpace ℝ (Fin 2)
@[simp] lemma vec2_zero (x y : ℝ) : (!₂[x, y] : P2).ofLp 0 = x := rfl
@[simp] lemma vec2_one (x y : ℝ) : (!₂[x, y] : P2).ofLp 1 = y := rfl
lemma p2_ext {u v : P2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption
lemma norm_sq_eq (u : P2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]
lemma dist_sq_eq (u v : P2) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  rfl
def det2 (u v : P2) : ℝ := u 0 * v 1 - u 1 * v 0
def dot2 (u v : P2) : ℝ := u 0 * v 0 + u 1 * v 1
def normSq2 (u : P2) : ℝ := u 0 ^ 2 + u 1 ^ 2
lemma normSq2_sub_eq_dist_sq (u v : P2) : normSq2 (u - v) = dist u v ^ 2 := by
  rw [dist_sq_eq]
  rfl
lemma normSq2_nonneg (u : P2) : 0 ≤ normSq2 u :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)
lemma det2_lagrange (u v : P2) : det2 u v ^ 2 + dot2 u v ^ 2 = normSq2 u * normSq2 v := by
  dsimp [det2, dot2, normSq2]
  ring
lemma det2_vertex_shift (A B C : P2) : det2 (A - C) (B - C) = det2 (B - A) (C - A) := by
  dsimp [det2]
  ring
lemma det2_cycle (A B C : P2) : det2 (C - B) (A - B) = det2 (B - A) (C - A) := by
  dsimp [det2]
  ring
def crossO (O u v : P2) : ℝ := det2 (u - O) (v - O)
lemma det2_eq_crossO_sum (O A B C : P2) :
    det2 (B - A) (C - A) = crossO O A B + crossO O B C + crossO O C A := by
  dsimp [crossO, det2]
  ring
lemma crossO_swap (O u v : P2) : crossO O v u = -crossO O u v := by
  dsimp [crossO, det2]
  ring
noncomputable def triAreaPt (A B C : P2) : ℝ := (1 / 2 : ℝ) * det2 (B - A) (C - A)
noncomputable def cosAngle (A B C : P2) : ℝ := dot2 (A - C) (B - C) / (dist A C * dist B C)
noncomputable def edgeTau (A B C : P2) : ℝ := -(1 / 2 : ℝ) * (dist A B - 1) * cosAngle A B C
lemma dist_pos_of_det2_pos {A B C : P2} (h : 0 < det2 (B - A) (C - A)) :
    0 < dist A B ∧ 0 < dist A C ∧ 0 < dist B C := by
  have h1 : A ≠ B := by
    rintro rfl
    have : det2 (A - A) (C - A) = 0 := by dsimp [det2]; ring
    linarith
  have h2 : A ≠ C := by
    rintro rfl
    have : det2 (B - A) (A - A) = 0 := by dsimp [det2]; ring
    linarith
  have h3 : B ≠ C := by
    rintro rfl
    have : det2 (B - A) (B - A) = 0 := by dsimp [det2]; ring
    linarith
  exact ⟨dist_pos.mpr h1, dist_pos.mpr h2, dist_pos.mpr h3⟩
lemma sin_cos_sq_eq_one {A B C : P2} (h : 0 < det2 (B - A) (C - A)) :
    (det2 (B - A) (C - A) / (dist A C * dist B C)) ^ 2 + cosAngle A B C ^ 2 = 1 := by
  rcases dist_pos_of_det2_pos h with ⟨_, hb, ha⟩
  have hprod : dist A C * dist B C ≠ 0 := (mul_pos hb ha).ne'
  dsimp [cosAngle]
  rw [← det2_vertex_shift]
  have hlag := det2_lagrange (A - C) (B - C)
  rw [normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq] at hlag
  field_simp [hprod]
  linarith
def eqTriHalf (a : ℝ) : Set P2 :=
  {z | 0 ≤ z 1 ∧ 0 ≤ Real.sqrt 3 * z 0 - z 1 ∧ 0 ≤ Real.sqrt 3 * (a - z 0) - z 1}
def rhombusHalf (a : ℝ) : Set P2 :=
  {z | 0 ≤ Real.sqrt 3 * z 0 - z 1 ∧ 0 ≤ Real.sqrt 3 * z 0 + z 1 ∧
       0 ≤ Real.sqrt 3 * (a - z 0) - z 1 ∧ 0 ≤ Real.sqrt 3 * (a - z 0) + z 1}
def hexagonHalf (a : ℝ) : Set P2 :=
  {z | |z 1| ≤ a * Real.sqrt 3 / 2 ∧
       |Real.sqrt 3 * z 0 - z 1| ≤ a * Real.sqrt 3 ∧
       |Real.sqrt 3 * z 0 + z 1| ≤ a * Real.sqrt 3}
noncomputable def circumcenter (A B C : P2) : P2 :=
  let d := 2 * det2 (B - A) (C - A)
  let b2 := normSq2 (B - A)
  let c2 := normSq2 (C - A)
  let ux := (b2 * ((C - A) 1) - c2 * ((B - A) 1)) / d
  let uy := (c2 * ((B - A) 0) - b2 * ((C - A) 0)) / d
  A + !₂[ux, uy]
noncomputable def circumradiusSq (A B C : P2) : ℝ :=
  (normSq2 (B - C) * normSq2 (A - C) * normSq2 (A - B)) / (4 * det2 (B - A) (C - A) ^ 2)
noncomputable def liftPlane (A B C p : P2) : ℝ :=
  2 * dot2 (circumcenter A B C) p - (normSq2 (circumcenter A B C) - circumradiusSq A B C)
@[simp] lemma p2_sub_zero (u v : P2) : (u - v) 0 = u 0 - v 0 := rfl
@[simp] lemma p2_sub_one (u v : P2) : (u - v) 1 = u 1 - v 1 := rfl
@[simp] lemma p2_add_zero (u v : P2) : (u + v) 0 = u 0 + v 0 := rfl
@[simp] lemma p2_add_one (u v : P2) : (u + v) 1 = u 1 + v 1 := rfl
lemma circumcenter_zero (A B C : P2) :
    (circumcenter A B C) 0 =
      A 0 + (normSq2 (B - A) * (C 1 - A 1) - normSq2 (C - A) * (B 1 - A 1)) /
        (2 * det2 (B - A) (C - A)) := rfl
lemma circumcenter_one (A B C : P2) :
    (circumcenter A B C) 1 =
      A 1 + (normSq2 (C - A) * (B 0 - A 0) - normSq2 (B - A) * (C 0 - A 0)) /
        (2 * det2 (B - A) (C - A)) := rfl
lemma circumcenter_dist_sq {A B C : P2} (h : det2 (B - A) (C - A) ≠ 0) :
    normSq2 (A - circumcenter A B C) = circumradiusSq A B C ∧
    normSq2 (B - circumcenter A B C) = circumradiusSq A B C ∧
    normSq2 (C - circumcenter A B C) = circumradiusSq A B C := by
  have hd : 2 * det2 (B - A) (C - A) ≠ 0 := mul_ne_zero (by norm_num) h
  have h0 := circumcenter_zero A B C
  have h1 := circumcenter_one A B C
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [normSq2, circumradiusSq, p2_sub_zero, p2_sub_one, h0, h1]
    simp only [det2, p2_sub_zero, p2_sub_one] at hd h ⊢
    field_simp [hd, h]
    ring
lemma normSq2_sub_liftPlane {A B C : P2} (p : P2) :
    normSq2 p - liftPlane A B C p =
    normSq2 (p - circumcenter A B C) - circumradiusSq A B C := by
  simp only [liftPlane, normSq2, dot2, p2_sub_zero, p2_sub_one]
  ring
lemma liftPlane_eq_at_vertices {A B C : P2} (h : det2 (B - A) (C - A) ≠ 0) :
    liftPlane A B C A = normSq2 A ∧
    liftPlane A B C B = normSq2 B ∧
    liftPlane A B C C = normSq2 C := by
  rcases circumcenter_dist_sq h with ⟨hA, hB, hC⟩
  refine ⟨?_, ?_, ?_⟩
  · linarith [normSq2_sub_liftPlane (A := A) (B := B) (C := C) A]
  · linarith [normSq2_sub_liftPlane (A := A) (B := B) (C := C) B]
  · linarith [normSq2_sub_liftPlane (A := A) (B := B) (C := C) C]
lemma liftPlane_incircle_identity {A B C D : P2} (h : det2 (B - A) (C - A) ≠ 0) :
    det2 (B - A) (C - A) * (normSq2 D - liftPlane A B C D) =
    det2 (A - C) (B - C) * dot2 (B - D) (A - D) +
      dot2 (A - C) (B - C) * det2 (B - D) (A - D) := by
  have hd : 2 * det2 (B - A) (C - A) ≠ 0 := mul_ne_zero (by norm_num) h
  have h0 := circumcenter_zero A B C
  have h1 := circumcenter_one A B C
  rw [normSq2_sub_liftPlane]
  simp only [normSq2, circumradiusSq, det2, dot2, p2_sub_zero, p2_sub_one, h0, h1]
  simp only [det2, p2_sub_zero, p2_sub_one] at hd h ⊢
  field_simp [hd, h]
  ring
lemma liftPlane_affine (A B C p q : P2) (t : ℝ) :
    liftPlane A B C ((1 - t) • p + t • q) =
    (1 - t) * liftPlane A B C p + t * liftPlane A B C q := by
  dsimp [liftPlane, dot2]
  change 2 * ((circumcenter A B C) 0 * ((1 - t) * p 0 + t * q 0) +
      (circumcenter A B C) 1 * ((1 - t) * p 1 + t * q 1)) - _ = _
  ring
lemma sin_sum_neg_of_cos_sum_neg {sC cC sD cD : ℝ}
    (hsC : 0 < sC) (hsD : 0 < sD)
    (hC : sC ^ 2 + cC ^ 2 = 1) (hD : sD ^ 2 + cD ^ 2 = 1)
    (hsum : cC + cD < 0) :
    sC * cD + cC * sD < 0 := by
  by_cases hcD : 0 ≤ cD
  · have hcC_neg : cC < -cD := by linarith
    have hcC_sq : cD ^ 2 < cC ^ 2 := by nlinarith
    have hsC_lt : sC ≤ sD := by nlinarith
    have hid : sC * cD + cC * sD = cD * (sC - sD) + sD * (cC + cD) := by ring
    nlinarith
  · have hcD' : cD < 0 := lt_of_not_ge hcD
    by_cases hcC : 0 ≤ cC
    · have hcD_neg : cD < -cC := by linarith
      have hcD_sq : cC ^ 2 < cD ^ 2 := by nlinarith
      have hsD_lt : sD ≤ sC := by nlinarith
      have hid : sC * cD + cC * sD = cC * (sD - sC) + sC * (cC + cD) := by ring
      nlinarith
    · have hcC' : cC < 0 := lt_of_not_ge hcC
      nlinarith
lemma circumradiusSq_cycle (A B C : P2) :
    circumradiusSq B C A = circumradiusSq A B C := by
  unfold circumradiusSq
  simp only [det2_cycle, normSq2_sub_eq_dist_sq, dist_comm C A, dist_comm B A]
  ring
end ErdosOler.M2
end
section
namespace ErdosOler.M2
open scoped BigOperators Interval
def triNum (k : ℕ) : ℕ := (k + 1) * (k + 2) / 2
noncomputable def triV0 : P2 := !₂[0, 0]
noncomputable def triV1 (L : ℝ) : P2 := !₂[L, 0]
noncomputable def triV2 (L : ℝ) : P2 := !₂[L / 2, L * Real.sqrt 3 / 2]
abbrev Tri (m : ℕ) := Fin m × Fin m × Fin m
def openTriPt (A B C p : P2) : Prop :=
  0 < det2 (B - A) (p - A) ∧ 0 < det2 (C - B) (p - B) ∧ 0 < det2 (A - C) (p - C)
lemma openTriPt_cycle (A B C p : P2) : openTriPt B C A p ↔ openTriPt A B C p := by
  dsimp [openTriPt]
  tauto
def triEdges {m : ℕ} (t : Tri m) : Finset (Fin m × Fin m) :=
  {(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)}
lemma tri_distinct_of_det2_pos {m : ℕ} {q : Fin m → P2} {a b c : Fin m}
    (h : 0 < det2 (q b - q a) (q c - q a)) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; have : det2 (q a - q a) (q c - q a) = 0 := by dsimp [det2]; ring
    linarith
  · rintro rfl; have : det2 (q b - q a) (q b - q a) = 0 := by dsimp [det2]; ring
    linarith
  · rintro rfl; have : det2 (q b - q a) (q a - q a) = 0 := by dsimp [det2]; ring
    linarith
lemma sum_triEdges {m : ℕ} {t : Tri m} (hab : t.1 ≠ t.2.1) (hbc : t.2.1 ≠ t.2.2)
    (_hac : t.1 ≠ t.2.2)
    (f : Fin m × Fin m → ℝ) :
    ∑ e ∈ triEdges t, f e = f (t.1, t.2.1) + f (t.2.1, t.2.2) + f (t.2.2, t.1) := by
  dsimp [triEdges]
  have h1 : (t.1, t.2.1) ∉ ({(t.2.1, t.2.2), (t.2.2, t.1)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact hab h
    · exact hab h.symm
  have h2 : (t.2.1, t.2.2) ≠ (t.2.2, t.1) := by
    intro h
    injection h with h' _
    exact hbc h'
  rw [Finset.sum_insert h1, Finset.sum_pair h2, add_assoc]
structure IsValidTri {m : ℕ} (q : Fin m → P2) (B : Finset (Fin m × Fin m))
    (F : Finset (Tri m)) : Prop where
  canon : ∀ t ∈ F, t.1 < t.2.1 ∧ t.1 < t.2.2
  orient : ∀ t ∈ F, 0 < det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1)
  disj : ∀ t1 ∈ F, ∀ t2 ∈ F, t1 ≠ t2 → ∀ p : P2,
    ¬ (openTriPt (q t1.1) (q t1.2.1) (q t1.2.2) p ∧ openTriPt (q t2.1) (q t2.2.1) (q t2.2.2) p)
  edge_le_one : ∀ e : Fin m × Fin m, (F.filter (fun t => e ∈ triEdges t)).card ≤ 1
  edge_bdry : ∀ e ∈ B,
    (F.filter (fun t => e ∈ triEdges t)).card = 1 ∧
    (F.filter (fun t => e.swap ∈ triEdges t)).card = 0
  edge_int : ∀ e : Fin m × Fin m, e ∉ B → e.swap ∉ B →
    (F.filter (fun t => e ∈ triEdges t)).card = (F.filter (fun t => e.swap ∈ triEdges t)).card
lemma valid_shoelace_sum {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F : Finset (Tri m)} (hV : IsValidTri q B F) (O : P2) :
    ∑ t ∈ F, det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1) =
    ∑ e ∈ B, crossO O (q e.1) (q e.2) := by
  have ht_sum : ∀ t ∈ F, det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1) =
      ∑ e ∈ triEdges t, crossO O (q e.1) (q e.2) := by
    intro t ht
    rcases tri_distinct_of_det2_pos (hV.orient t ht) with ⟨hab, hbc, hac⟩
    rw [sum_triEdges hab hbc hac, det2_eq_crossO_sum O]
  rw [Finset.sum_congr rfl ht_sum]
  have hdisj : (F : Set (Tri m)).PairwiseDisjoint triEdges := by
    intro t1 ht1 t2 ht2 hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hsub : ({t1, t2} : Finset (Tri m)) ⊆ F.filter (fun t => e ∈ triEdges t) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
    have h2 : 2 ≤ (F.filter (fun t => e ∈ triEdges t)).card := by
      rw [← Finset.card_pair hne]
      exact Finset.card_le_card hsub
    exact absurd (hV.edge_le_one e) (by omega)
  rw [← Finset.sum_biUnion hdisj]
  set allE := F.biUnion triEdges
  have hmem_allE : ∀ e, e ∈ allE ↔ 1 ≤ (F.filter (fun t => e ∈ triEdges t)).card := by
    intro e
    rw [Finset.one_le_card]
    simp only [allE, Finset.mem_biUnion, Finset.Nonempty, Finset.mem_filter]
  have hB_sub : B ⊆ allE := by
    intro e he
    rw [hmem_allE, (hV.edge_bdry e he).1]
  set intE := allE \ B
  have hunion : allE = B ∪ intE := (Finset.union_sdiff_of_subset hB_sub).symm
  rw [hunion, Finset.sum_union disjoint_sdiff_self_right]
  suffices hint0 : ∑ e ∈ intE, crossO O (q e.1) (q e.2) = 0 by linarith
  have hswap_mem : ∀ e, e ∈ intE ↔ e.swap ∈ intE := by
    intro e
    suffices hdir : ∀ x, x ∈ intE → x.swap ∈ intE by
      exact ⟨hdir e, fun h => by simpa using hdir e.swap h⟩
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx_all, hx_notB⟩
    have hx_swap_notB : x.swap ∉ B := by
      intro hswB
      have h0 := (hV.edge_bdry x.swap hswB).2
      have hsw2 : x.swap.swap = x := Prod.swap_swap x
      rw [hsw2] at h0
      have h1 := (hmem_allE x).mp hx_all
      omega
    rw [Finset.mem_sdiff]
    refine ⟨?_, hx_swap_notB⟩
    rw [hmem_allE, ← hV.edge_int x hx_notB hx_swap_notB]
    exact (hmem_allE x).mp hx_all
  have hsum_swap : ∑ e ∈ intE, crossO O (q e.1) (q e.2) =
      ∑ e ∈ intE, crossO O (q e.2) (q e.1) := by
    refine Finset.sum_equiv (Equiv.prodComm _ _) (fun e => ?_) (fun e _ => rfl)
    exact hswap_mem e
  have hsum_neg : ∑ e ∈ intE, crossO O (q e.2) (q e.1)
      = - ∑ e ∈ intE, crossO O (q e.1) (q e.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun e _ => crossO_swap O (q e.1) (q e.2))
  linarith
noncomputable def oppIdx {m : ℕ} (t : Tri m) (e : Fin m × Fin m) : Fin m :=
  if e = (t.1, t.2.1) then t.2.2
  else if e = (t.2.1, t.2.2) then t.1
  else t.2.1
end ErdosOler.M2
end
section
namespace ErdosOler.M4
structure Eisenstein where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr
namespace Eisenstein
lemma ext {u v : Eisenstein} (hre : u.re = v.re) (him : u.im = v.im) : u = v := by
  cases u; cases v; congr
def zeta : Eisenstein := ⟨0, 1⟩
instance : Zero Eisenstein := ⟨⟨0, 0⟩⟩
instance : One Eisenstein := ⟨⟨1, 0⟩⟩
instance : Add Eisenstein := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
instance : Neg Eisenstein := ⟨fun u => ⟨-u.re, -u.im⟩⟩
instance : Sub Eisenstein := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩
instance : Mul Eisenstein :=
  ⟨fun u v => ⟨u.re * v.re - u.im * v.im, u.re * v.im + u.im * v.re + u.im * v.im⟩⟩
@[simp] lemma zero_re : (0 : Eisenstein).re = 0 := rfl
@[simp] lemma zero_im : (0 : Eisenstein).im = 0 := rfl
@[simp] lemma one_re : (1 : Eisenstein).re = 1 := rfl
@[simp] lemma one_im : (1 : Eisenstein).im = 0 := rfl
@[simp] lemma zeta_re : zeta.re = 0 := rfl
@[simp] lemma zeta_im : zeta.im = 1 := rfl
@[simp] lemma add_re (u v : Eisenstein) : (u + v).re = u.re + v.re := rfl
@[simp] lemma add_im (u v : Eisenstein) : (u + v).im = u.im + v.im := rfl
@[simp] lemma neg_re (u : Eisenstein) : (-u).re = -u.re := rfl
@[simp] lemma neg_im (u : Eisenstein) : (-u).im = -u.im := rfl
@[simp] lemma sub_re (u v : Eisenstein) : (u - v).re = u.re - v.re := rfl
@[simp] lemma sub_im (u v : Eisenstein) : (u - v).im = u.im - v.im := rfl
@[simp] lemma mul_re (u v : Eisenstein) : (u * v).re = u.re * v.re - u.im * v.im := rfl
@[simp] lemma mul_im (u v : Eisenstein) :
    (u * v).im = u.re * v.im + u.im * v.re + u.im * v.im := rfl
instance : CommRing Eisenstein where
  add_assoc a b c := by apply Eisenstein.ext <;> simp <;> ring
  zero_add a := by apply Eisenstein.ext <;> simp
  add_zero a := by apply Eisenstein.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Eisenstein.ext <;> simp
  add_comm a b := by apply Eisenstein.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply Eisenstein.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply Eisenstein.ext <;> simp <;> ring
  one_mul a := by apply Eisenstein.ext <;> simp
  mul_one a := by apply Eisenstein.ext <;> simp
  left_distrib a b c := by apply Eisenstein.ext <;> simp <;> ring
  right_distrib a b c := by apply Eisenstein.ext <;> simp <;> ring
  zero_mul a := by apply Eisenstein.ext <;> simp
  mul_zero a := by apply Eisenstein.ext <;> simp
  mul_comm a b := by apply Eisenstein.ext <;> simp <;> ring
def rot (k : ZMod 6) : Eisenstein :=
  match k.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 1⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨0, -1⟩
  | _ => ⟨1, -1⟩
@[simp] lemma rot_zero : rot 0 = 1 := rfl
@[simp] lemma rot_one : rot 1 = zeta := rfl
@[simp] lemma rot_two : rot 2 = ⟨-1, 1⟩ := rfl
@[simp] lemma rot_three : rot 3 = -1 := rfl
@[simp] lemma rot_four : rot 4 = -zeta := rfl
@[simp] lemma rot_five : rot 5 = ⟨1, -1⟩ := rfl
lemma rot_add_three (k : ZMod 6) : rot (k + 3) = -rot k := by
  fin_cases k <;> decide
lemma rot_triangle_sum (k : ZMod 6) : rot k + rot (k + 2) + rot (k + 4) = 0 := by
  fin_cases k <;> decide
end Eisenstein
end ErdosOler.M4
end
section
namespace ErdosOler.M4
structure DartTriangulation (V : Type*) (D : Type*) where
  tail : D → V
  rev : Equiv.Perm D
  fnext : Equiv.Perm D
  rev_rev : ∀ d, rev (rev d) = d
  rev_ne : ∀ d, rev d ≠ d
  fnext_cube : ∀ d, fnext (fnext (fnext d)) = d
  fnext_ne : ∀ d, fnext d ≠ d
  tail_fnext : ∀ d, tail (fnext d) = tail (rev d)
  fiber_finite : ∀ v : V, { d : D | tail d = v }.Finite
  vrot_transitive : ∀ d₁ d₂, tail d₁ = tail d₂ →
    ∃ n : ℕ, ((fnext.symm.trans rev) ^[n]) d₁ = d₂
  nonempty_fiber : ∀ v : V, ∃ d : D, tail d = v
namespace DartTriangulation
variable {V D : Type*} (T : DartTriangulation V D)
@[simp] lemma fnext_symm_eq (d : D) : T.fnext.symm d = T.fnext (T.fnext d) := by
  apply T.fnext.injective
  simp [T.fnext_cube]
end DartTriangulation
def stdRev : Equiv.Perm (Eisenstein × ZMod 6) where
  toFun p := (p.1 + Eisenstein.rot p.2, p.2 + 3)
  invFun p := (p.1 + Eisenstein.rot p.2, p.2 + 3)
  left_inv p := by
    apply Prod.ext
    · dsimp; rw [Eisenstein.rot_add_three]; ring
    · dsimp
      have h33 : (3 : ZMod 6) + 3 = 0 := by decide
      calc p.2 + 3 + 3 = p.2 + (3 + 3) := by ring
        _ = p.2 := by rw [h33, add_zero]
  right_inv p := by
    apply Prod.ext
    · dsimp; rw [Eisenstein.rot_add_three]; ring
    · dsimp
      have h33 : (3 : ZMod 6) + 3 = 0 := by decide
      calc p.2 + 3 + 3 = p.2 + (3 + 3) := by ring
        _ = p.2 := by rw [h33, add_zero]
def stdFnext : Equiv.Perm (Eisenstein × ZMod 6) where
  toFun p := (p.1 + Eisenstein.rot p.2, p.2 + 2)
  invFun p := (p.1 + Eisenstein.rot (p.2 + 1), p.2 + 4)
  left_inv p := by
    dsimp
    have h1 : p.2 + 2 + 1 = p.2 + 3 := by ring
    have h2 : p.2 + 2 + 4 = p.2 := by
      have : (2 : ZMod 6) + 4 = 0 := by decide
      calc p.2 + 2 + 4 = p.2 + (2 + 4) := by ring
        _ = p.2 + 0 := by rw [this]
        _ = p.2 := add_zero _
    apply Prod.ext
    · dsimp; rw [h1, Eisenstein.rot_add_three]; ring
    · exact h2
  right_inv p := by
    dsimp
    have h1 : p.2 + 4 + 2 = p.2 := by
      have : (4 : ZMod 6) + 2 = 0 := by decide
      calc p.2 + 4 + 2 = p.2 + (4 + 2) := by ring
        _ = p.2 + 0 := by rw [this]
        _ = p.2 := add_zero _
    apply Prod.ext
    · dsimp
      rw [add_assoc, show Eisenstein.rot (p.2 + 1) + Eisenstein.rot (p.2 + 4) = 0 by
        have h4 : p.2 + 4 = (p.2 + 1) + 3 := by ring
        rw [h4, Eisenstein.rot_add_three]; ring]
      simp
    · exact h1
lemma stdVrot_eq (p : Eisenstein × ZMod 6) :
    (stdFnext.symm.trans stdRev) p = (p.1, p.2 + 1) := by
  change stdRev (stdFnext.symm p) = (p.1, p.2 + 1)
  dsimp [stdRev, stdFnext]
  have h1 : Eisenstein.rot (p.2 + 1) + Eisenstein.rot (p.2 + 4) = 0 := by
    have h4 : p.2 + 4 = (p.2 + 1) + 3 := by ring
    rw [h4, Eisenstein.rot_add_three]; ring
  have h2 : p.2 + 4 + 3 = p.2 + 1 := by
    have : (4 : ZMod 6) + 3 = 1 := by decide
    calc p.2 + 4 + 3 = p.2 + (4 + 3) := by ring
      _ = p.2 + 1 := by rw [this]
  apply Prod.ext
  · dsimp; rw [add_assoc, h1, add_zero]
  · exact h2
lemma stdVrot_iterate (n : ℕ) (p : Eisenstein × ZMod 6) :
    ((stdFnext.symm.trans stdRev) ^[n]) p = (p.1, p.2 + (n : ZMod 6)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, stdVrot_eq]
    apply Prod.ext
    · rfl
    · dsimp; push_cast; ring
def stdLattice : DartTriangulation Eisenstein (Eisenstein × ZMod 6) where
  tail := Prod.fst
  rev := stdRev
  fnext := stdFnext
  rev_rev p := by
    dsimp [stdRev]
    apply Prod.ext
    · dsimp; rw [Eisenstein.rot_add_three]; ring
    · dsimp
      have : (3 : ZMod 6) + 3 = 0 := by decide
      calc p.2 + 3 + 3 = p.2 + (3 + 3) := by ring
        _ = p.2 := by rw [this, add_zero]
  rev_ne p h := by
    have h2 := congrArg Prod.snd h
    dsimp [stdRev] at h2
    have h3 : (3 : ZMod 6) = 0 := by
      have := add_left_cancel (a := p.2) (by simpa using h2)
      exact this
    exact absurd h3 (by decide)
  fnext_cube p := by
    dsimp [stdFnext]
    apply Prod.ext
    · dsimp
      rw [add_assoc, add_assoc]
      have := Eisenstein.rot_triangle_sum p.2
      have h4 : p.2 + 2 + 2 = p.2 + 4 := by ring
      rw [h4, ← add_assoc (Eisenstein.rot p.2), this, add_zero]
    · dsimp
      have : (2 : ZMod 6) + 2 + 2 = 0 := by decide
      calc p.2 + 2 + 2 + 2 = p.2 + (2 + 2 + 2) := by ring
        _ = p.2 := by rw [this, add_zero]
  fnext_ne p h := by
    have h2 := congrArg Prod.snd h
    dsimp [stdFnext] at h2
    have h3 : (2 : ZMod 6) = 0 := add_left_cancel (a := p.2) (by simpa using h2)
    exact absurd h3 (by decide)
  tail_fnext p := rfl
  fiber_finite v := by
    have hsub : { p : Eisenstein × ZMod 6 | p.1 = v } ⊆ (Finset.univ.image fun k : ZMod 6 => (v, k) : Set _) := by
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨p.2, Prod.ext hp.symm rfl⟩
    exact (Finset.finite_toSet _).subset hsub
  vrot_transitive p₁ p₂ h := by
    refine ⟨(p₂.2 - p₁.2).val, ?_⟩
    rw [stdVrot_iterate]
    apply Prod.ext
    · exact h
    · dsimp; rw [ZMod.natCast_zmod_val]; ring
  nonempty_fiber v := ⟨(v, 0), rfl⟩
def isStdTriangleDart (R : ℕ) (p : Eisenstein × ZMod 6) : Prop :=
  if p.2 = 0 then 0 ≤ p.1.re ∧ 0 ≤ p.1.im ∧ p.1.re + p.1.im < R
  else if p.2 = 1 then 1 ≤ p.1.re ∧ 0 ≤ p.1.im ∧ p.1.re + p.1.im < R
  else if p.2 = 2 then 1 ≤ p.1.re ∧ 0 ≤ p.1.im ∧ p.1.re + p.1.im ≤ R
  else if p.2 = 3 then 1 ≤ p.1.re ∧ 1 ≤ p.1.im ∧ p.1.re + p.1.im ≤ R
  else if p.2 = 4 then 0 ≤ p.1.re ∧ 1 ≤ p.1.im ∧ p.1.re + p.1.im ≤ R
  else 0 ≤ p.1.re ∧ 1 ≤ p.1.im ∧ p.1.re + p.1.im < R
instance (R : ℕ) : DecidablePred (isStdTriangleDart R) := by
  intro p; unfold isStdTriangleDart; infer_instance
def stdTriangleBoundary (R : ℕ) : Finset (Eisenstein × ZMod 6) :=
  ((Finset.range R).image fun i : ℕ => (Eisenstein.mk (i : ℤ) 0, (0 : ZMod 6))) ∪
  ((Finset.range R).image fun i : ℕ => (Eisenstein.mk ((R : ℤ) - (i : ℤ)) (i : ℤ), (2 : ZMod 6))) ∪
  ((Finset.range R).image fun i : ℕ => (Eisenstein.mk 0 ((R : ℤ) - (i : ℤ)), (4 : ZMod 6)))
namespace LatticeExterior
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {T : DartTriangulation V D}
end LatticeExterior
end ErdosOler.M4
end
section
namespace ErdosOler.M2
open scoped BigOperators
open ErdosOler.M4
theorem gabriel_edge_in_delaunay {n : ℕ} {q : Fin n → P2}
    {v0 v1 v2 i j : Fin n} (hij : i ≠ j) (hq_ne : q i ≠ q j)
    (hpos : 0 < det2 (q v1 - q v0) (q v2 - q v0))
    (hempty : ∀ x : Fin n, liftPlane (q v0) (q v1) (q v2) (q x) ≤ normSq2 (q x))
    {O : P2} {Rsq : ℝ}
    (hOi : normSq2 (q i - O) = Rsq) (hOj : normSq2 (q j - O) = Rsq)
    (hO_out : ∀ x : Fin n, x ≠ i → x ≠ j → Rsq < normSq2 (q x - O))
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1)
    (hM : (1 / 2 : ℝ) • (q i + q j) = α • q v0 + β • q v1 + γ • q v2) :
    (i = v0 ∨ i = v1 ∨ i = v2) ∧ (j = v0 ∨ j = v1 ∨ j = v2) := by
  let L : P2 → ℝ := liftPlane (q v0) (q v1) (q v2)
  let g : P2 → ℝ := fun x => L x - 2 * dot2 x O + normSq2 O - Rsq
  have hnorm_sub : ∀ x : P2, normSq2 (x - O) = normSq2 x - 2 * dot2 x O + normSq2 O := by
    intro x; simp only [normSq2, dot2, p2_sub_zero, p2_sub_one]; ring
  have hg_le : ∀ x : Fin n, g (q x) ≤ normSq2 (q x - O) - Rsq := by
    intro x; dsimp [g, L]; rw [hnorm_sub]; linarith [hempty x]
  have hLv := liftPlane_eq_at_vertices hpos.ne'
  have hg_v0 : g (q v0) = normSq2 (q v0 - O) - Rsq := by
    dsimp [g, L]; rw [hLv.1, hnorm_sub]
  have hg_v1 : g (q v1) = normSq2 (q v1 - O) - Rsq := by
    dsimp [g, L]; rw [hLv.2.1, hnorm_sub]
  have hg_v2 : g (q v2) = normSq2 (q v2 - O) - Rsq := by
    dsimp [g, L]; rw [hLv.2.2, hnorm_sub]
  have hge_O : ∀ x : Fin n, Rsq ≤ normSq2 (q x - O) := by
    intro x
    by_cases hxi : x = i
    · rw [hxi, hOi]
    · by_cases hxj : x = j
      · rw [hxj, hOj]
      · exact (hO_out x hxi hxj).le
  have hg0_nn : 0 ≤ g (q v0) := by linarith [hg_v0, hge_O v0]
  have hg1_nn : 0 ≤ g (q v1) := by linarith [hg_v1, hge_O v1]
  have hg2_nn : 0 ≤ g (q v2) := by linarith [hg_v2, hge_O v2]
  have hgi : g (q i) ≤ 0 := by linarith [hg_le i, hOi]
  have hgj : g (q j) ≤ 0 := by linarith [hg_le j, hOj]
  have haff2 : ∀ (c1 c2 : ℝ) (x1 x2 : P2), c1 + c2 = 1 →
      g (c1 • x1 + c2 • x2) = c1 * g x1 + c2 * g x2 := by
    intro c1 c2 x1 x2 hc
    have hc1 : c1 = 1 - c2 := by linarith
    have hL : liftPlane (q v0) (q v1) (q v2) (c1 • x1 + c2 • x2) =
        c1 * liftPlane (q v0) (q v1) (q v2) x1 + c2 * liftPlane (q v0) (q v1) (q v2) x2 := by
      rw [hc1]; exact liftPlane_affine (q v0) (q v1) (q v2) x1 x2 c2
    have hdot : dot2 (c1 • x1 + c2 • x2) O = c1 * dot2 x1 O + c2 * dot2 x2 O := by
      simp only [dot2, p2_add_zero, p2_add_one, PiLp.smul_apply, smul_eq_mul]; ring
    dsimp [g, L]
    rw [hL, hdot]
    calc c1 * liftPlane (q v0) (q v1) (q v2) x1 + c2 * liftPlane (q v0) (q v1) (q v2) x2 -
            2 * (c1 * dot2 x1 O + c2 * dot2 x2 O) + normSq2 O - Rsq
        = c1 * (liftPlane (q v0) (q v1) (q v2) x1 - 2 * dot2 x1 O) +
            c2 * (liftPlane (q v0) (q v1) (q v2) x2 - 2 * dot2 x2 O) +
            (c1 + c2) * (normSq2 O - Rsq) := by rw [hc]; ring
      _ = _ := by ring
  have haff3 : g (α • q v0 + β • q v1 + γ • q v2) = α * g (q v0) + β * g (q v1) + γ * g (q v2) := by
    rcases eq_or_lt_of_le (add_nonneg hα hβ) with h0 | hposAB
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      have hγ1 : γ = 1 := by linarith
      simp [hα0, hβ0, hγ1]
    · have hcomb : α • q v0 + β • q v1 = (α + β) • ((α / (α + β)) • q v0 + (β / (α + β)) • q v1) := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hposAB.ne', mul_div_cancel₀ _ hposAB.ne']
      rw [hcomb, haff2 (α + β) γ _ _ hsum,
        haff2 (α / (α + β)) (β / (α + β)) _ _ (by field_simp [hposAB.ne'])]
      field_simp [hposAB.ne']
  have hgM_le : g ((1 / 2 : ℝ) • (q i + q j)) ≤ 0 := by
    have hsplit : (1 / 2 : ℝ) • (q i + q j) = (1 / 2 : ℝ) • q i + (1 / 2 : ℝ) • q j := smul_add _ _ _
    rw [hsplit, haff2 (1 / 2) (1 / 2) (q i) (q j) (by norm_num)]
    linarith
  rw [hM, haff3] at hgM_le
  have h0_zero : α * g (q v0) = 0 := by
    have t1 : 0 ≤ α * g (q v0) := mul_nonneg hα hg0_nn
    have t2 : 0 ≤ β * g (q v1) := mul_nonneg hβ hg1_nn
    have t3 : 0 ≤ γ * g (q v2) := mul_nonneg hγ hg2_nn
    linarith
  have h1_zero : β * g (q v1) = 0 := by
    have t1 : 0 ≤ α * g (q v0) := mul_nonneg hα hg0_nn
    have t2 : 0 ≤ β * g (q v1) := mul_nonneg hβ hg1_nn
    have t3 : 0 ≤ γ * g (q v2) := mul_nonneg hγ hg2_nn
    linarith
  have h2_zero : γ * g (q v2) = 0 := by
    have t1 : 0 ≤ α * g (q v0) := mul_nonneg hα hg0_nn
    have t2 : 0 ≤ β * g (q v1) := mul_nonneg hβ hg1_nn
    have t3 : 0 ≤ γ * g (q v2) := mul_nonneg hγ hg2_nn
    linarith
  have hv0_ij : 0 < α → v0 = i ∨ v0 = j := fun h => by
    have hg0 : g (q v0) = 0 := (mul_eq_zero.mp h0_zero).resolve_left h.ne'
    by_contra hnot; push Not at hnot; linarith [hO_out v0 hnot.1 hnot.2, hg_v0]
  have hv1_ij : 0 < β → v1 = i ∨ v1 = j := fun h => by
    have hg1 : g (q v1) = 0 := (mul_eq_zero.mp h1_zero).resolve_left h.ne'
    by_contra hnot; push Not at hnot; linarith [hO_out v1 hnot.1 hnot.2, hg_v1]
  have hv2_ij : 0 < γ → v2 = i ∨ v2 = j := fun h => by
    have hg2 : g (q v2) = 0 := (mul_eq_zero.mp h2_zero).resolve_left h.ne'
    by_contra hnot; push Not at hnot; linarith [hO_out v2 hnot.1 hnot.2, hg_v2]
  have hM_ne_q : ∀ v : Fin n, (1 / 2 : ℝ) • (q i + q j) ≠ q v := by
    intro v heq
    have hpar : normSq2 ((1 / 2 : ℝ) • (q i + q j) - O) =
        (normSq2 (q i - O) + normSq2 (q j - O)) / 2 - normSq2 (q i - q j) / 4 := by
      simp only [normSq2, p2_sub_zero, p2_sub_one, PiLp.smul_apply, smul_eq_mul,
        p2_add_zero, p2_add_one]
      ring
    have hdiff_pos : 0 < normSq2 (q i - q j) := by
      rw [normSq2_sub_eq_dist_sq]
      exact pow_pos (dist_pos.mpr hq_ne) 2
    rw [heq, hOi, hOj] at hpar
    linarith [hge_O v]
  have hα_lt1 : α < 1 := by
    by_contra hge; push Not at hge
    have hα1 : α = 1 := by linarith
    have hβ0 : β = 0 := by linarith
    have hγ0 : γ = 0 := by linarith
    apply hM_ne_q v0
    rw [hM, hα1, hβ0, hγ0]; simp
  have hβ_lt1 : β < 1 := by
    by_contra hge; push Not at hge
    have hβ1 : β = 1 := by linarith
    have hα0 : α = 0 := by linarith
    have hγ0 : γ = 0 := by linarith
    apply hM_ne_q v1
    rw [hM, hα0, hβ1, hγ0]; simp
  have hγ_lt1 : γ < 1 := by
    by_contra hge; push Not at hge
    have hγ1 : γ = 1 := by linarith
    have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    apply hM_ne_q v2
    rw [hM, hα0, hβ0, hγ1]; simp
  rcases tri_distinct_of_det2_pos hpos with ⟨h01, h12, h02⟩
  by_cases hαp : 0 < α
  · rcases hv0_ij hαp with rfl | rfl
    · by_cases hβp : 0 < β
      · rcases hv1_ij hβp with h | rfl
        · exact absurd h.symm h01
        · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · have hγp : 0 < γ := by linarith
        rcases hv2_ij hγp with h | rfl
        · exact absurd h.symm h02
        · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · by_cases hβp : 0 < β
      · rcases hv1_ij hβp with rfl | h
        · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        · exact absurd h.symm h01
      · have hγp : 0 < γ := by linarith
        rcases hv2_ij hγp with rfl | h
        · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
        · exact absurd h.symm h02
  · have hβp : 0 < β := by linarith
    have hγp : 0 < γ := by linarith
    rcases hv1_ij hβp with rfl | rfl
    · rcases hv2_ij hγp with h | rfl
      · exact absurd h.symm h12
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · rcases hv2_ij hγp with rfl | h
      · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
      · exact absurd h.symm h12
private lemma stdFnext_cube (p : Eisenstein × ZMod 6) :
    stdFnext (stdFnext (stdFnext p)) = p := stdLattice.fnext_cube p
private lemma stdRev_rev (p : Eisenstein × ZMod 6) :
    stdRev (stdRev p) = p := stdLattice.rev_rev p
private def sh : ZMod 6 → ℤ × ℤ := ![(0, 0), (1, 0), (1, 0), (1, 1), (0, 1), (0, 1)]
private def par : ZMod 6 → ℕ := ![0, 1, 0, 1, 0, 1]
private def st : ZMod 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
private lemma sh_nonneg :
    ∀ d : ZMod 6, 0 ≤ (sh d).1 ∧ 0 ≤ (sh d).2 ∧ (sh d).1 ≤ 1 ∧ (sh d).2 ≤ 1 := by decide
private lemma zmod6_cases : ∀ d : ZMod 6,
    d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by decide
private lemma isStd_iff (R : ℕ) (a b : ℤ) (d : ZMod 6) :
    isStdTriangleDart R (⟨a, b⟩, d) ↔
      (sh d).1 ≤ a ∧ (sh d).2 ≤ b ∧ a - (sh d).1 + (b - (sh d).2) < (R : ℤ) - par d := by
  rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [isStdTriangleDart, sh, par] <;> omega
private lemma add_rot (a b : ℤ) (d : ZMod 6) :
    Eisenstein.mk a b + Eisenstein.rot d = ⟨a + (st d).1, b + (st d).2⟩ := by
  rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
def stdTriangleDarts (R : ℕ) : Finset (Eisenstein × ZMod 6) :=
  let coords := (Finset.range (R + 1)).product (Finset.range (R + 1))
  let pts := coords.image (fun ab : ℕ × ℕ => Eisenstein.mk (ab.1 : ℤ) (ab.2 : ℤ))
  (pts.product (Finset.univ : Finset (ZMod 6))).filter (fun p => isStdTriangleDart R p)
lemma mem_stdTriangleDarts {R : ℕ} {p : Eisenstein × ZMod 6} :
    p ∈ stdTriangleDarts R ↔ isStdTriangleDart R p := by
  refine ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp => ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, hp⟩
  rcases p with ⟨⟨a, b⟩, d⟩
  rw [isStd_iff] at hp
  have := sh_nonneg d
  refine Finset.mem_image.mpr ⟨(a.toNat, b.toNat),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
  apply Eisenstein.ext <;> dsimp <;> omega
lemma mem_stdTriangleBoundary_iff {R : ℕ} {p : Eisenstein × ZMod 6} :
    p ∈ stdTriangleBoundary R ↔ isStdTriangleDart R p ∧ ¬ isStdTriangleDart R (stdRev p) := by
  rcases p with ⟨⟨a, b⟩, d⟩
  have h : (Eisenstein.mk a b, d) ∈ stdTriangleBoundary R ↔
      d = 0 ∧ b = 0 ∧ 0 ≤ a ∧ a < R ∨ d = 2 ∧ a + b = R ∧ 0 ≤ b ∧ b < R ∨
        d = 4 ∧ a = 0 ∧ 0 < b ∧ b ≤ R := by
    simp only [stdTriangleBoundary, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq, Eisenstein.mk.injEq]
    constructor
    · rintro ((⟨i, hi, ⟨rfl, rfl⟩, rfl⟩ | ⟨i, hi, ⟨rfl, rfl⟩, rfl⟩) | ⟨i, hi, ⟨rfl, rfl⟩, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, by omega, by omega⟩)
    · rintro (⟨rfl, hb, ha, ha'⟩ | ⟨rfl, hs, hb, hb'⟩ | ⟨rfl, ha, hb, hb'⟩)
      · exact Or.inl (Or.inl ⟨a.toNat, by omega, ⟨by omega, by omega⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨b.toNat, by omega, ⟨by omega, by omega⟩, rfl⟩)
      · exact Or.inr ⟨(R - b).toNat, by omega, ⟨by omega, by omega⟩, rfl⟩
  change _ ↔ _ ∧ ¬ isStdTriangleDart R (Eisenstein.mk a b + Eisenstein.rot d, d + 3)
  rw [h, add_rot]
  rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;>
    simp +decide [isStd_iff, sh, par, st] <;> omega
lemma stdTriangleDarts_card (R : ℕ) : (stdTriangleDarts R).card = 3 * R ^ 2 := by
  let T (m : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.range m ×ˢ Finset.range m).filter (fun x => x.1 + x.2 < m)
  have hT : (T R).card + (T (R - 1)).card = R ^ 2 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.range R ×ˢ Finset.range R) (fun x => x.1 + x.2 < R)
    rw [Finset.card_product, Finset.card_range, ← pow_two] at h
    rw [← h]
    congr 1
    refine Finset.card_nbij' (fun x => (R - 1 - x.1, R - 1 - x.2))
      (fun x => (R - 1 - x.1, R - 1 - x.2)) ?_ ?_ ?_ ?_ <;>
    · intro x hx
      simp [T, Prod.ext_iff] at hx ⊢
      omega
  have h : stdTriangleDarts R = Finset.univ.biUnion fun d : ZMod 6 =>
      (T (R - par d)).image fun x => (⟨x.1 + (sh d).1, x.2 + (sh d).2⟩, d) := by
    ext ⟨⟨a, b⟩, d⟩
    simp only [mem_stdTriangleDarts, isStd_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq, Eisenstein.mk.injEq, T, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · intro hp
      exact ⟨d, (a - (sh d).1).toNat, (b - (sh d).2).toNat, by omega, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨e, x, y, hx, ⟨rfl, rfl⟩, rfl⟩
      omega
  rw [h, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun d _ => Finset.card_image_of_injective _ fun x y hxy => by
      simpa [Prod.ext_iff] using hxy]
    change ∑ d : Fin 6, (T (R - par d)).card = _
    simp only [Fin.sum_univ_six]
    change (T R).card + (T (R - 1)).card + (T R).card + (T (R - 1)).card +
      (T R).card + (T (R - 1)).card = _
    omega
  · intro d _ e _ hde
    refine Finset.disjoint_left.mpr fun x hx hy => hde ?_
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, -, h⟩ := Finset.mem_image.mp hy
    exact (Prod.mk.inj h).2.symm
structure PhysicalDisk (V_phys D_phys : Type*)
    [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys] where
  patchDarts : Finset (Eisenstein × ZMod 6)
  patch_fnext : ∀ p ∈ patchDarts, stdFnext p ∈ patchDarts
  threshold : ℕ
  patch_sub_stdTriangle : ∀ R ≥ threshold, patchDarts ⊆ stdTriangleDarts R
  patch_disj_bdy : ∀ R ≥ threshold, ∀ p ∈ stdTriangleBoundary R,
    p ∉ patchDarts ∧ stdRev p ∉ patchDarts
  dart_deficit : Fintype.card D_phys + 6 = patchDarts.card
  tail : D_phys → V_phys
  fnext : Equiv.Perm D_phys
  fnext_cube : ∀ d, fnext (fnext (fnext d)) = d
  fnext_ne : ∀ d, fnext d ≠ d
  isBdy : D_phys → Prop
  [decIsBdy : DecidablePred isBdy]
  intRev : { d : D_phys // ¬ isBdy d } ≃ { d : D_phys // ¬ isBdy d }
  intRev_invol : ∀ d, intRev (intRev d) = d
  intRev_ne : ∀ d, intRev d ≠ d
  tail_fnext_int : ∀ d : { d : D_phys // ¬ isBdy d }, tail (fnext d.1) = tail (intRev d).1
  seamEquiv : { d : D_phys // isBdy d } ≃
    { p : Eisenstein × ZMod 6 // p ∈ patchDarts ∧ stdRev p ∉ patchDarts }
  vMap : V_phys → Option Eisenstein
  seam_tail : ∀ d : { d : D_phys // isBdy d }, vMap (tail d.1) = some (seamEquiv d).1.1
  seam_head : ∀ d : { d : D_phys // isBdy d },
    vMap (tail (fnext d.1)) = some (stdRev (seamEquiv d).1).1
  vMap_ext : ∀ v : V_phys, ∀ z : Eisenstein, vMap v = some z → ∃ dir : ZMod 6, (z, dir) ∉ patchDarts
  nonempty_int_fiber : ∀ v : V_phys, vMap v = none → ∃ d : D_phys, tail d = v
instance {V_phys D_phys : Type*}
    [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
    (P : PhysicalDisk V_phys D_phys) : DecidablePred P.isBdy := P.decIsBdy
namespace PhysicalDisk
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  (P : PhysicalDisk V_phys D_phys)
abbrev ExtLatV := { z : Eisenstein // ∃ dir : ZMod 6, (z, dir) ∉ P.patchDarts }
abbrev GluedV := { v : V_phys // P.vMap v = none } ⊕ P.ExtLatV
abbrev GluedD := D_phys ⊕ { p : Eisenstein × ZMod 6 // p ∉ P.patchDarts }
def embedV (v : V_phys) : P.GluedV :=
  match h : P.vMap v with
  | none => Sum.inl ⟨v, h⟩
  | some z => Sum.inr ⟨z, P.vMap_ext v z h⟩
def gluedTail : P.GluedD → P.GluedV
  | Sum.inl d => P.embedV (P.tail d)
  | Sum.inr p => Sum.inr ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
def gluedFnext : Equiv.Perm P.GluedD where
  toFun
    | Sum.inl d => Sum.inl (P.fnext d)
    | Sum.inr p => Sum.inr ⟨stdFnext p.1, fun h => p.2 (by
        have h3 := P.patch_fnext _ (P.patch_fnext _ h)
        rwa [stdFnext_cube] at h3)⟩
  invFun
    | Sum.inl d => Sum.inl (P.fnext.symm d)
    | Sum.inr p => Sum.inr ⟨stdFnext.symm p.1, fun h => p.2 (by
        have h1 := P.patch_fnext _ h
        simpa using h1)⟩
  left_inv d := by
    cases d with
    | inl d => simp
    | inr p => apply congrArg Sum.inr; apply Subtype.ext; simp
  right_inv d := by
    cases d with
    | inl d => simp
    | inr p => apply congrArg Sum.inr; apply Subtype.ext; simp
def gluedRevFun (x : P.GluedD) : P.GluedD :=
  match x with
  | Sum.inl d =>
    if h : P.isBdy d then
      Sum.inr ⟨stdRev (P.seamEquiv ⟨d, h⟩).1, (P.seamEquiv ⟨d, h⟩).2.2⟩
    else
      Sum.inl (P.intRev ⟨d, h⟩).1
  | Sum.inr p =>
    if h : stdRev p.1 ∈ P.patchDarts then
      Sum.inl (P.seamEquiv.symm ⟨stdRev p.1, h, by simpa [stdRev_rev] using p.2⟩).1
    else
      Sum.inr ⟨stdRev p.1, h⟩
lemma gluedRevFun_invol (x : P.GluedD) : P.gluedRevFun (P.gluedRevFun x) = x := by
  cases x with
  | inl d =>
    dsimp only [gluedRevFun]
    split_ifs with h1
    · dsimp only
      have hmem : stdRev (stdRev (P.seamEquiv ⟨d, h1⟩).1) ∈ P.patchDarts := by
        simpa [stdRev_rev] using (P.seamEquiv ⟨d, h1⟩).2.1
      rw [dif_pos hmem]
      apply congrArg Sum.inl
      have hsub : (⟨stdRev (stdRev (P.seamEquiv ⟨d, h1⟩).1), hmem,
          by simpa [stdRev_rev] using (P.seamEquiv ⟨d, h1⟩).2.2⟩ :
          { p // p ∈ P.patchDarts ∧ stdRev p ∉ P.patchDarts }) = P.seamEquiv ⟨d, h1⟩ := by
        apply Subtype.ext; exact stdRev_rev _
      rw [hsub, Equiv.symm_apply_apply]
    · dsimp only
      have hnb : ¬ P.isBdy (P.intRev ⟨d, h1⟩).1 := (P.intRev ⟨d, h1⟩).2
      rw [dif_neg hnb]
      apply congrArg Sum.inl
      exact congrArg Subtype.val (P.intRev_invol ⟨d, h1⟩)
  | inr p =>
    dsimp only [gluedRevFun]
    split_ifs with h1
    · dsimp only
      set q : { p // p ∈ P.patchDarts ∧ stdRev p ∉ P.patchDarts } :=
        ⟨stdRev p.1, h1, by simpa [stdRev_rev] using p.2⟩
      have hb : P.isBdy (P.seamEquiv.symm q).1 := (P.seamEquiv.symm q).2
      rw [dif_pos hb]
      apply congrArg Sum.inr
      apply Subtype.ext
      dsimp only
      have hsub : (⟨(P.seamEquiv.symm q).1, hb⟩ : { d // P.isBdy d }) = P.seamEquiv.symm q := rfl
      rw [hsub, Equiv.apply_symm_apply]
      exact stdRev_rev p.1
    · dsimp only
      have hnot : stdRev (stdRev p.1) ∉ P.patchDarts := by
        simpa [stdRev_rev] using p.2
      rw [dif_neg hnot]
      apply congrArg Sum.inr
      apply Subtype.ext
      exact stdRev_rev p.1
def gluedRev : Equiv.Perm P.GluedD where
  toFun := P.gluedRevFun
  invFun := P.gluedRevFun
  left_inv := P.gluedRevFun_invol
  right_inv := P.gluedRevFun_invol
end PhysicalDisk
end ErdosOler.M2
end
section
namespace ErdosOler.Close1
open ErdosOler.M2 ErdosOler.M4
def isStdRhombusDart (k : ℕ) (p : Eisenstein × ZMod 6) : Prop :=
  if p.2 = 0 then 0 ≤ p.1.re ∧ p.1.re < k ∧ 0 ≤ p.1.im ∧ p.1.im < k
  else if p.2 = 1 then 1 ≤ p.1.re ∧ p.1.re ≤ k ∧ 0 ≤ p.1.im ∧ p.1.im < k
  else if p.2 = 2 then 1 ≤ p.1.re ∧ p.1.re ≤ k ∧ 0 ≤ p.1.im ∧ p.1.im < k
  else if p.2 = 3 then 1 ≤ p.1.re ∧ p.1.re ≤ k ∧ 1 ≤ p.1.im ∧ p.1.im ≤ k
  else if p.2 = 4 then 0 ≤ p.1.re ∧ p.1.re < k ∧ 1 ≤ p.1.im ∧ p.1.im ≤ k
  else 0 ≤ p.1.re ∧ p.1.re < k ∧ 1 ≤ p.1.im ∧ p.1.im ≤ k
instance (k : ℕ) : DecidablePred (isStdRhombusDart k) := by
  intro p; unfold isStdRhombusDart; infer_instance
private lemma zmod6_cases' (d : ZMod 6) :
    d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
  fin_cases d
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
private lemma isRh_0 (k : ℕ) (z : Eisenstein) :
    isStdRhombusDart k (z, 0) ↔ 0 ≤ z.re ∧ z.re < k ∧ 0 ≤ z.im ∧ z.im < k := by
  simp [isStdRhombusDart]
private lemma isRh_1 (k : ℕ) (z : Eisenstein) :
    isStdRhombusDart k (z, 1) ↔ 1 ≤ z.re ∧ z.re ≤ k ∧ 0 ≤ z.im ∧ z.im < k := by
  simp [isStdRhombusDart, show (1 : ZMod 6) ≠ 0 by decide]
private lemma isRh_2 (k : ℕ) (z : Eisenstein) :
    isStdRhombusDart k (z, 2) ↔ 1 ≤ z.re ∧ z.re ≤ k ∧ 0 ≤ z.im ∧ z.im < k := by
  simp [isStdRhombusDart, show (2 : ZMod 6) ≠ 0 by decide, show (2 : ZMod 6) ≠ 1 by decide]
private lemma isRh_3 (k : ℕ) (z : Eisenstein) :
    isStdRhombusDart k (z, 3) ↔ 1 ≤ z.re ∧ z.re ≤ k ∧ 1 ≤ z.im ∧ z.im ≤ k := by
  simp [isStdRhombusDart, show (3 : ZMod 6) ≠ 0 by decide, show (3 : ZMod 6) ≠ 1 by decide,
    show (3 : ZMod 6) ≠ 2 by decide]
private lemma isRh_4 (k : ℕ) (z : Eisenstein) :
    isStdRhombusDart k (z, 4) ↔ 0 ≤ z.re ∧ z.re < k ∧ 1 ≤ z.im ∧ z.im ≤ k := by
  simp [isStdRhombusDart, show (4 : ZMod 6) ≠ 0 by decide, show (4 : ZMod 6) ≠ 1 by decide,
    show (4 : ZMod 6) ≠ 2 by decide, show (4 : ZMod 6) ≠ 3 by decide]
private lemma isRh_5 (k : ℕ) (z : Eisenstein) :
    isStdRhombusDart k (z, 5) ↔ 0 ≤ z.re ∧ z.re < k ∧ 1 ≤ z.im ∧ z.im ≤ k := by
  simp [isStdRhombusDart, show (5 : ZMod 6) ≠ 0 by decide, show (5 : ZMod 6) ≠ 1 by decide,
    show (5 : ZMod 6) ≠ 2 by decide, show (5 : ZMod 6) ≠ 3 by decide,
    show (5 : ZMod 6) ≠ 4 by decide]
def stdRhombusDarts (k : ℕ) : Finset (Eisenstein × ZMod 6) :=
  let coords := Finset.range (k + 1) ×ˢ Finset.range (k + 1)
  let pts := coords.image (fun ab : ℕ × ℕ => Eisenstein.mk (ab.1 : ℤ) (ab.2 : ℤ))
  (pts ×ˢ (Finset.univ : Finset (ZMod 6))).filter (fun p => isStdRhombusDart k p)
lemma mem_stdRhombusDarts {k : ℕ} {p : Eisenstein × ZMod 6} :
    p ∈ stdRhombusDarts k ↔ isStdRhombusDart k p := by
  constructor
  · intro hp; exact (Finset.mem_filter.mp hp).2
  · intro hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, hp⟩
    rcases p with ⟨⟨a, b⟩, dir⟩
    have hbounds : 0 ≤ a ∧ a ≤ k ∧ 0 ≤ b ∧ b ≤ k := by
      rcases zmod6_cases' dir with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [isRh_0] at hp; dsimp at hp; omega
      · rw [isRh_1] at hp; dsimp at hp; omega
      · rw [isRh_2] at hp; dsimp at hp; omega
      · rw [isRh_3] at hp; dsimp at hp; omega
      · rw [isRh_4] at hp; dsimp at hp; omega
      · rw [isRh_5] at hp; dsimp at hp; omega
    refine Finset.mem_image.mpr ⟨(a.toNat, b.toNat),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
    apply Eisenstein.ext <;> dsimp <;> omega
lemma stdRhombusDarts_card (k : ℕ) : (stdRhombusDarts k).card = 6 * k ^ 2 := by
  have hpart : (stdRhombusDarts k).card =
      ∑ dir : ZMod 6, ((stdRhombusDarts k).filter (fun p => p.2 = dir)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp
    · intro d1 _ d2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  rw [hpart]
  have hsq_card : (Finset.range k ×ˢ Finset.range k).card = k ^ 2 := by
    rw [Finset.card_product, Finset.card_range, sq]
  have hfiber : ∀ dir : ZMod 6, ((stdRhombusDarts k).filter (fun p => p.2 = dir)).card = k ^ 2 := by
    intro dir
    rw [← hsq_card]
    rcases zmod6_cases' dir with rfl | rfl | rfl | rfl | rfl | rfl
    · refine Finset.card_bij (fun p _ => (p.1.re.toNat, p.1.im.toNat)) ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, d⟩ hp
        simp only [Finset.mem_filter, mem_stdRhombusDarts] at hp
        rcases hp with ⟨hstd, rfl⟩; rw [isRh_0] at hstd; dsimp only at hstd ⊢
        simp only [Finset.mem_product, Finset.mem_range]; omega
      · intro ⟨⟨a1, b1⟩, d1⟩ h1 ⟨⟨a2, b2⟩, d2⟩ h2 heq
        simp only [Finset.mem_filter, mem_stdRhombusDarts] at h1 h2
        rcases h1 with ⟨hs1, rfl⟩; rcases h2 with ⟨hs2, rfl⟩
        rw [isRh_0] at hs1 hs2; dsimp only at hs1 hs2 heq
        rcases Prod.mk.inj heq with ⟨hre, him⟩
        apply Prod.ext; apply Eisenstein.ext <;> dsimp only <;> omega; rfl
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_product, Finset.mem_range] at hab
        refine ⟨(Eisenstein.mk a b, 0), ?_, by simp⟩
        simp only [Finset.mem_filter, mem_stdRhombusDarts, isRh_0]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, trivial⟩
    · refine Finset.card_bij (fun p _ => ((p.1.re - 1).toNat, p.1.im.toNat)) ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, d⟩ hp
        simp only [Finset.mem_filter, mem_stdRhombusDarts] at hp
        rcases hp with ⟨hstd, rfl⟩; rw [isRh_1] at hstd; dsimp only at hstd ⊢
        simp only [Finset.mem_product, Finset.mem_range]; omega
      · intro ⟨⟨a1, b1⟩, d1⟩ h1 ⟨⟨a2, b2⟩, d2⟩ h2 heq
        simp only [Finset.mem_filter, mem_stdRhombusDarts] at h1 h2
        rcases h1 with ⟨hs1, rfl⟩; rcases h2 with ⟨hs2, rfl⟩
        rw [isRh_1] at hs1 hs2; dsimp only at hs1 hs2 heq
        rcases Prod.mk.inj heq with ⟨hre, him⟩
        apply Prod.ext; apply Eisenstein.ext <;> dsimp only <;> omega; rfl
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_product, Finset.mem_range] at hab
        refine ⟨(Eisenstein.mk (a + 1) b, 1), ?_, by apply Prod.ext <;> dsimp only <;> omega⟩
        simp only [Finset.mem_filter, mem_stdRhombusDarts, isRh_1]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, trivial⟩
    · refine Finset.card_bij (fun p _ => ((p.1.re - 1).toNat, p.1.im.toNat)) ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, d⟩ hp
        simp only [Finset.mem_filter, mem_stdRhombusDarts] at hp
        rcases hp with ⟨hstd, rfl⟩; rw [isRh_2] at hstd; dsimp only at hstd ⊢
        simp only [Finset.mem_product, Finset.mem_range]; omega
      · intro ⟨⟨a1, b1⟩, d1⟩ h1 ⟨⟨a2, b2⟩, d2⟩ h2 heq
        simp only [Finset.mem_filter, mem_stdRhombusDarts] at h1 h2
        rcases h1 with ⟨hs1, rfl⟩; rcases h2 with ⟨hs2, rfl⟩
        rw [isRh_2] at hs1 hs2; dsimp only at hs1 hs2 heq
        rcases Prod.mk.inj heq with ⟨hre, him⟩
        apply Prod.ext; apply Eisenstein.ext <;> dsimp only <;> omega; rfl
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_product, Finset.mem_range] at hab
        refine ⟨(Eisenstein.mk (a + 1) b, 2), ?_, by apply Prod.ext <;> dsimp only <;> omega⟩
        simp only [Finset.mem_filter, mem_stdRhombusDarts, isRh_2]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, trivial⟩
    · refine Finset.card_bij (fun p _ => ((p.1.re - 1).toNat, (p.1.im - 1).toNat)) ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, d⟩ hp
        simp only [Finset.mem_filter, mem_stdRhombusDarts] at hp
        rcases hp with ⟨hstd, rfl⟩; rw [isRh_3] at hstd; dsimp only at hstd ⊢
        simp only [Finset.mem_product, Finset.mem_range]; omega
      · intro ⟨⟨a1, b1⟩, d1⟩ h1 ⟨⟨a2, b2⟩, d2⟩ h2 heq
        simp only [Finset.mem_filter, mem_stdRhombusDarts] at h1 h2
        rcases h1 with ⟨hs1, rfl⟩; rcases h2 with ⟨hs2, rfl⟩
        rw [isRh_3] at hs1 hs2; dsimp only at hs1 hs2 heq
        rcases Prod.mk.inj heq with ⟨hre, him⟩
        apply Prod.ext; apply Eisenstein.ext <;> dsimp only <;> omega; rfl
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_product, Finset.mem_range] at hab
        refine ⟨(Eisenstein.mk (a + 1) (b + 1), 3), ?_, by apply Prod.ext <;> dsimp only <;> omega⟩
        simp only [Finset.mem_filter, mem_stdRhombusDarts, isRh_3]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, trivial⟩
    · refine Finset.card_bij (fun p _ => (p.1.re.toNat, (p.1.im - 1).toNat)) ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, d⟩ hp
        simp only [Finset.mem_filter, mem_stdRhombusDarts] at hp
        rcases hp with ⟨hstd, rfl⟩; rw [isRh_4] at hstd; dsimp only at hstd ⊢
        simp only [Finset.mem_product, Finset.mem_range]; omega
      · intro ⟨⟨a1, b1⟩, d1⟩ h1 ⟨⟨a2, b2⟩, d2⟩ h2 heq
        simp only [Finset.mem_filter, mem_stdRhombusDarts] at h1 h2
        rcases h1 with ⟨hs1, rfl⟩; rcases h2 with ⟨hs2, rfl⟩
        rw [isRh_4] at hs1 hs2; dsimp only at hs1 hs2 heq
        rcases Prod.mk.inj heq with ⟨hre, him⟩
        apply Prod.ext; apply Eisenstein.ext <;> dsimp only <;> omega; rfl
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_product, Finset.mem_range] at hab
        refine ⟨(Eisenstein.mk a (b + 1), 4), ?_, by apply Prod.ext <;> dsimp only <;> omega⟩
        simp only [Finset.mem_filter, mem_stdRhombusDarts, isRh_4]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, trivial⟩
    · refine Finset.card_bij (fun p _ => (p.1.re.toNat, (p.1.im - 1).toNat)) ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, d⟩ hp
        simp only [Finset.mem_filter, mem_stdRhombusDarts] at hp
        rcases hp with ⟨hstd, rfl⟩; rw [isRh_5] at hstd; dsimp only at hstd ⊢
        simp only [Finset.mem_product, Finset.mem_range]; omega
      · intro ⟨⟨a1, b1⟩, d1⟩ h1 ⟨⟨a2, b2⟩, d2⟩ h2 heq
        simp only [Finset.mem_filter, mem_stdRhombusDarts] at h1 h2
        rcases h1 with ⟨hs1, rfl⟩; rcases h2 with ⟨hs2, rfl⟩
        rw [isRh_5] at hs1 hs2; dsimp only at hs1 hs2 heq
        rcases Prod.mk.inj heq with ⟨hre, him⟩
        apply Prod.ext; apply Eisenstein.ext <;> dsimp only <;> omega; rfl
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_product, Finset.mem_range] at hab
        refine ⟨(Eisenstein.mk a (b + 1), 5), ?_, by apply Prod.ext <;> dsimp only <;> omega⟩
        simp only [Finset.mem_filter, mem_stdRhombusDarts, isRh_5]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, trivial⟩
  rw [Finset.sum_congr rfl (fun d _ => hfiber d), Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]
def shiftedPatch (shift : Eisenstein) (S : Finset (Eisenstein × ZMod 6)) :
    Finset (Eisenstein × ZMod 6) :=
  S.image (fun p => (p.1 + shift, p.2))
lemma shiftedPatch_card (shift : Eisenstein) (S : Finset (Eisenstein × ZMod 6)) :
    (shiftedPatch shift S).card = S.card := by
  refine Finset.card_image_of_injective S ?_
  intro p1 p2 h
  rcases Prod.mk.inj h with ⟨h1, h2⟩
  exact Prod.ext (add_right_cancel h1) h2
lemma shifted_stdTriangle_sub_and_disj (k R : ℕ) (hR : k + 3 ≤ R) :
    let P := shiftedPatch ⟨1, 1⟩ (stdTriangleDarts k)
    P ⊆ stdTriangleDarts R ∧
    ∀ p ∈ stdTriangleBoundary R, p ∉ P ∧ stdRev p ∉ P := by
  intro P
  have hbound : ∀ q ∈ P, 1 ≤ q.1.re ∧ 1 ≤ q.1.im ∧ q.1.re + q.1.im ≤ k + 2 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨⟨a, b⟩, dir⟩, hp, rfl⟩
    have hstd := mem_stdTriangleDarts.mp hp
    have hb : 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ k := by
      rcases zmod6_cases' dir with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [isStdTriangleDart, show (1 : ZMod 6) ≠ 0 by decide, show (2 : ZMod 6) ≠ 0 by decide,
          show (2 : ZMod 6) ≠ 1 by decide, show (3 : ZMod 6) ≠ 0 by decide,
          show (3 : ZMod 6) ≠ 1 by decide, show (3 : ZMod 6) ≠ 2 by decide,
          show (4 : ZMod 6) ≠ 0 by decide, show (4 : ZMod 6) ≠ 1 by decide,
          show (4 : ZMod 6) ≠ 2 by decide, show (4 : ZMod 6) ≠ 3 by decide,
          show (5 : ZMod 6) ≠ 0 by decide, show (5 : ZMod 6) ≠ 1 by decide,
          show (5 : ZMod 6) ≠ 2 by decide, show (5 : ZMod 6) ≠ 3 by decide,
          show (5 : ZMod 6) ≠ 4 by decide] at hstd <;> omega
    dsimp [Eisenstein.add_re, Eisenstein.add_im]
    omega
  constructor
  · intro q hq
    have hb := hbound q hq
    rw [mem_stdTriangleDarts]
    rcases q with ⟨z, dir⟩
    rcases zmod6_cases' dir with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [isStdTriangleDart, show (1 : ZMod 6) ≠ 0 by decide, show (2 : ZMod 6) ≠ 0 by decide,
        show (2 : ZMod 6) ≠ 1 by decide, show (3 : ZMod 6) ≠ 0 by decide,
        show (3 : ZMod 6) ≠ 1 by decide, show (3 : ZMod 6) ≠ 2 by decide,
        show (4 : ZMod 6) ≠ 0 by decide, show (4 : ZMod 6) ≠ 1 by decide,
        show (4 : ZMod 6) ≠ 2 by decide, show (4 : ZMod 6) ≠ 3 by decide,
        show (5 : ZMod 6) ≠ 0 by decide, show (5 : ZMod 6) ≠ 1 by decide,
        show (5 : ZMod 6) ≠ 2 by decide, show (5 : ZMod 6) ≠ 3 by decide,
        show (5 : ZMod 6) ≠ 4 by decide] <;> dsimp at hb <;> omega
  · intro p hp
    simp only [stdTriangleBoundary, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · constructor
      · intro h; have := hbound _ h; dsimp at this; omega
      · intro h; have := hbound _ h; dsimp [stdRev, Eisenstein.rot_zero] at this; omega
    · constructor
      · intro h; have := hbound _ h; dsimp at this; omega
      · intro h; have := hbound _ h; dsimp [stdRev, Eisenstein.rot_two] at this; omega
    · constructor
      · intro h; have := hbound _ h; dsimp at this; omega
      · intro h; have := hbound _ h; dsimp [stdRev, Eisenstein.rot_four] at this; omega
lemma shifted_stdRhombus_sub_and_disj (k R : ℕ) (hR : 2 * k + 3 ≤ R) :
    let P := shiftedPatch ⟨1, 1⟩ (stdRhombusDarts k)
    P ⊆ stdTriangleDarts R ∧
    ∀ p ∈ stdTriangleBoundary R, p ∉ P ∧ stdRev p ∉ P := by
  intro P
  have hbound : ∀ q ∈ P, 1 ≤ q.1.re ∧ 1 ≤ q.1.im ∧ q.1.re + q.1.im ≤ 2 * k + 2 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨⟨a, b⟩, dir⟩, hp, rfl⟩
    have hstd := mem_stdRhombusDarts.mp hp
    have hb : 0 ≤ a ∧ a ≤ k ∧ 0 ≤ b ∧ b ≤ k := by
      rcases zmod6_cases' dir with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [isRh_0] at hstd; dsimp at hstd; omega
      · rw [isRh_1] at hstd; dsimp at hstd; omega
      · rw [isRh_2] at hstd; dsimp at hstd; omega
      · rw [isRh_3] at hstd; dsimp at hstd; omega
      · rw [isRh_4] at hstd; dsimp at hstd; omega
      · rw [isRh_5] at hstd; dsimp at hstd; omega
    dsimp [Eisenstein.add_re, Eisenstein.add_im]
    omega
  constructor
  · intro q hq
    have hb := hbound q hq
    rw [mem_stdTriangleDarts]
    rcases q with ⟨z, dir⟩
    rcases zmod6_cases' dir with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [isStdTriangleDart, show (1 : ZMod 6) ≠ 0 by decide, show (2 : ZMod 6) ≠ 0 by decide,
        show (2 : ZMod 6) ≠ 1 by decide, show (3 : ZMod 6) ≠ 0 by decide,
        show (3 : ZMod 6) ≠ 1 by decide, show (3 : ZMod 6) ≠ 2 by decide,
        show (4 : ZMod 6) ≠ 0 by decide, show (4 : ZMod 6) ≠ 1 by decide,
        show (4 : ZMod 6) ≠ 2 by decide, show (4 : ZMod 6) ≠ 3 by decide,
        show (5 : ZMod 6) ≠ 0 by decide, show (5 : ZMod 6) ≠ 1 by decide,
        show (5 : ZMod 6) ≠ 2 by decide, show (5 : ZMod 6) ≠ 3 by decide,
        show (5 : ZMod 6) ≠ 4 by decide] <;> dsimp at hb <;> omega
  · intro p hp
    simp only [stdTriangleBoundary, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · constructor
      · intro h; have := hbound _ h; dsimp at this; omega
      · intro h; have := hbound _ h; dsimp [stdRev, Eisenstein.rot_zero] at this; omega
    · constructor
      · intro h; have := hbound _ h; dsimp at this; omega
      · intro h; have := hbound _ h; dsimp [stdRev, Eisenstein.rot_two] at this; omega
    · constructor
      · intro h; have := hbound _ h; dsimp at this; omega
      · intro h; have := hbound _ h; dsimp [stdRev, Eisenstein.rot_four] at this; omega
end ErdosOler.Close1
end
section
namespace ErdosOler.Foundations.F1
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4 ErdosOler.Close1
def triPatchDarts (k : ℕ) : Finset (Eisenstein × ZMod 6) :=
  shiftedPatch ⟨1, 1⟩ (stdTriangleDarts k)
lemma triPatchDarts_card (k : ℕ) : (triPatchDarts k).card = 3 * k ^ 2 := by
  rw [triPatchDarts, shiftedPatch_card, stdTriangleDarts_card]
lemma mem_triPatchDarts_iff (k : ℕ) (p : Eisenstein × ZMod 6) :
    p ∈ triPatchDarts k ↔ isStdTriangleDart k (p.1 - ⟨1, 1⟩, p.2) := by
  simp only [triPatchDarts, shiftedPatch, Finset.mem_image, mem_stdTriangleDarts]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have : (q.1 + ⟨1, 1⟩ - ⟨1, 1⟩, q.2) = q := Prod.ext (add_sub_cancel_right _ _) rfl
    rwa [this]
  · intro hp
    refine ⟨(p.1 - ⟨1, 1⟩, p.2), hp, ?_⟩
    exact Prod.ext (sub_add_cancel _ _) rfl
lemma triPatch_bdy_iff (k : ℕ) (p : Eisenstein × ZMod 6) :
    (p ∈ triPatchDarts k ∧ stdRev p ∉ triPatchDarts k) ↔
      (p.1 - ⟨1, 1⟩, p.2) ∈ stdTriangleBoundary k := by
  rw [mem_triPatchDarts_iff, mem_triPatchDarts_iff, mem_stdTriangleBoundary_iff]
  have hrev_sub : ((stdRev p).1 - ⟨1, 1⟩, (stdRev p).2) = stdRev (p.1 - ⟨1, 1⟩, p.2) := by
    apply Prod.ext
    · dsimp [stdRev]; ring
    · rfl
  rw [hrev_sub]
def triPatchBdyFun (k : ℕ) (i : Fin (3 * k)) : Eisenstein × ZMod 6 :=
  if i.1 < k then (⟨(i.1 : ℤ) + 1, 1⟩, 0)
  else if i.1 < 2 * k then (⟨(k : ℤ) + 1 - ((i.1 - k : ℕ) : ℤ), ((i.1 - k : ℕ) : ℤ) + 1⟩, 2)
  else (⟨1, (k : ℤ) + 1 - ((i.1 - 2 * k : ℕ) : ℤ)⟩, 4)
lemma triPatchBdyFun_mem (k : ℕ) (i : Fin (3 * k)) :
    triPatchBdyFun k i ∈ triPatchDarts k ∧ stdRev (triPatchBdyFun k i) ∉ triPatchDarts k := by
  rw [triPatch_bdy_iff]
  dsimp only [triPatchBdyFun]
  split_ifs with h1 h2
  · simp only [stdTriangleBoundary, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    left; left; refine ⟨i.1, h1, ?_⟩
    apply Prod.ext
    · apply Eisenstein.ext <;> simp
    · rfl
  · simp only [stdTriangleBoundary, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    left; right; refine ⟨i.1 - k, by omega, ?_⟩
    apply Prod.ext
    · apply Eisenstein.ext <;> (simp; try ring)
    · rfl
  · simp only [stdTriangleBoundary, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    right; refine ⟨i.1 - 2 * k, by omega, ?_⟩
    apply Prod.ext
    · apply Eisenstein.ext <;> (simp; try ring)
    · rfl
lemma triPatchBdyFun_inj (k : ℕ) : Function.Injective (triPatchBdyFun k) := by
  intro i j h
  dsimp only [triPatchBdyFun] at h
  split_ifs at h with hi1 hj1 hj2 hi2 hj1' hj2' hi2' hj1''
  · have hre := congrArg (fun p => p.1.re) h; dsimp at hre; ext; omega
  · have hs : (0 : ZMod 6) = 2 := congrArg Prod.snd h; exact absurd hs (by decide)
  · have hs : (0 : ZMod 6) = 4 := congrArg Prod.snd h; exact absurd hs (by decide)
  · have hs : (2 : ZMod 6) = 0 := congrArg Prod.snd h; exact absurd hs (by decide)
  · have him := congrArg (fun p => p.1.im) h; dsimp at him; ext; omega
  · have hs : (2 : ZMod 6) = 4 := congrArg Prod.snd h; exact absurd hs (by decide)
  · have hs : (4 : ZMod 6) = 0 := congrArg Prod.snd h; exact absurd hs (by decide)
  · have hs : (4 : ZMod 6) = 2 := congrArg Prod.snd h; exact absurd hs (by decide)
  · have him := congrArg (fun p => p.1.im) h; dsimp at him; ext; omega
noncomputable def triPatchBdyEquiv (k : ℕ) :
    Fin (3 * k) ≃ { p : Eisenstein × ZMod 6 // p ∈ triPatchDarts k ∧ stdRev p ∉ triPatchDarts k } :=
  Equiv.ofBijective (fun i => ⟨triPatchBdyFun k i, triPatchBdyFun_mem k i⟩)
    ⟨fun i j h => triPatchBdyFun_inj k (congrArg Subtype.val h), by
      intro ⟨p, hp⟩
      rw [triPatch_bdy_iff] at hp
      simp only [stdTriangleBoundary, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hp
      rcases hp with ((⟨i, hi, heq⟩ | ⟨i, hi, heq⟩) | ⟨i, hi, heq⟩)
      · refine ⟨⟨i, by omega⟩, Subtype.ext ?_⟩
        dsimp only [triPatchBdyFun]
        rw [if_pos hi]
        have hre : p.1.re - 1 = (i : ℤ) := (congrArg (fun x => x.1.re) heq).symm
        have him : p.1.im - 1 = 0 := (congrArg (fun x => x.1.im) heq).symm
        have hdir : p.2 = 0 := (congrArg Prod.snd heq).symm
        apply Prod.ext
        · apply Eisenstein.ext <;> dsimp <;> omega
        · exact hdir.symm
      · refine ⟨⟨k + i, by omega⟩, Subtype.ext ?_⟩
        dsimp only [triPatchBdyFun]
        rw [if_neg (by omega), if_pos (by omega)]
        have hre : p.1.re - 1 = (k : ℤ) - (i : ℤ) := (congrArg (fun x => x.1.re) heq).symm
        have him : p.1.im - 1 = (i : ℤ) := (congrArg (fun x => x.1.im) heq).symm
        have hdir : p.2 = 2 := (congrArg Prod.snd heq).symm
        apply Prod.ext
        · apply Eisenstein.ext <;> dsimp <;> omega
        · exact hdir.symm
      · refine ⟨⟨2 * k + i, by omega⟩, Subtype.ext ?_⟩
        dsimp only [triPatchBdyFun]
        rw [if_neg (by omega), if_neg (by omega)]
        have hre : p.1.re - 1 = 0 := (congrArg (fun x => x.1.re) heq).symm
        have him : p.1.im - 1 = (k : ℤ) - (i : ℤ) := (congrArg (fun x => x.1.im) heq).symm
        have hdir : p.2 = 4 := (congrArg Prod.snd heq).symm
        apply Prod.ext
        · apply Eisenstein.ext <;> dsimp <;> omega
        · exact hdir.symm⟩
end ErdosOler.Foundations.F1
end
section
namespace ErdosOler.Close1
open ErdosOler.M2 ErdosOler.M4
variable {n : ℕ}
abbrev FaceDart (F : Finset (Tri n)) := { t : Tri n // t ∈ F } × Fin 3
def dartTail {F : Finset (Tri n)} (d : FaceDart F) : Fin n :=
  match d.2 with
  | ⟨0, _⟩ => d.1.1.1
  | ⟨1, _⟩ => d.1.1.2.1
  | ⟨2, _⟩ => d.1.1.2.2
def dartHead {F : Finset (Tri n)} (d : FaceDart F) : Fin n :=
  match d.2 with
  | ⟨0, _⟩ => d.1.1.2.1
  | ⟨1, _⟩ => d.1.1.2.2
  | ⟨2, _⟩ => d.1.1.1
def dartOpp {F : Finset (Tri n)} (d : FaceDart F) : Fin n :=
  match d.2 with
  | ⟨0, _⟩ => d.1.1.2.2
  | ⟨1, _⟩ => d.1.1.1
  | ⟨2, _⟩ => d.1.1.2.1
def dartEdge {F : Finset (Tri n)} (d : FaceDart F) : Fin n × Fin n :=
  (dartTail d, dartHead d)
def dartFnext (F : Finset (Tri n)) : Equiv.Perm (FaceDart F) where
  toFun d := (d.1, d.2 + 1)
  invFun d := (d.1, d.2 - 1)
  left_inv d := by rcases d with ⟨t, i⟩; fin_cases i <;> rfl
  right_inv d := by rcases d with ⟨t, i⟩; fin_cases i <;> rfl
lemma dartEdge_mem_triEdges {F : Finset (Tri n)} (d : FaceDart F) :
    dartEdge d ∈ triEdges d.1.1 := by
  rcases d with ⟨⟨⟨a, b, c⟩, ht⟩, i⟩
  fin_cases i <;> simp [dartEdge, dartTail, dartHead, triEdges]
lemma dartEdge_injective {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F) {d1 d2 : FaceDart F} (h : dartEdge d1 = dartEdge d2) :
    d1 = d2 := by
  have hmem1 : dartEdge d1 ∈ triEdges d1.1.1 := dartEdge_mem_triEdges d1
  have hmem2 : dartEdge d1 ∈ triEdges d2.1.1 := h ▸ dartEdge_mem_triEdges d2
  have hcard : (F.filter (fun t => dartEdge d1 ∈ triEdges t)).card ≤ 1 := hV.edge_le_one _
  have ht_eq : d1.1.1 = d2.1.1 :=
    Finset.card_le_one.mp hcard d1.1.1
      (Finset.mem_filter.mpr ⟨d1.1.2, hmem1⟩)
      d2.1.1
      (Finset.mem_filter.mpr ⟨d2.1.2, hmem2⟩)
  have hsub : d1.1 = d2.1 := Subtype.ext ht_eq
  rcases d1 with ⟨⟨⟨a, b, c⟩, ht1⟩, i1⟩
  rcases d2 with ⟨⟨t2, ht2⟩, i2⟩
  dsimp only at ht_eq
  subst ht_eq
  have hpos := hV.orient (a, b, c) ht1
  rcases tri_distinct_of_det2_pos hpos with ⟨hab, hbc, hac⟩
  have htail := congrArg Prod.fst h
  dsimp [dartEdge, dartTail] at htail
  have hi : i1 = i2 := by
    fin_cases i1 <;> fin_cases i2 <;> simp only at htail ⊢
    all_goals first | rfl | exact absurd htail hab | exact absurd htail hbc |
      exact absurd htail hac | exact absurd htail.symm hab | exact absurd htail.symm hbc |
      exact absurd htail.symm hac
  subst hi
  rfl
lemma exists_dart_of_mem_triEdges {F : Finset (Tri n)} {t : Tri n} (ht : t ∈ F)
    {e : Fin n × Fin n} (he : e ∈ triEdges t) :
    ∃ d : FaceDart F, d.1.1 = t ∧ dartEdge d = e := by
  rcases t with ⟨a, b, c⟩
  simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨(⟨(a, b, c), ht⟩, 0), rfl, rfl⟩
  · exact ⟨(⟨(a, b, c), ht⟩, 1), rfl, rfl⟩
  · exact ⟨(⟨(a, b, c), ht⟩, 2), rfl, rfl⟩
end ErdosOler.Close1
end
section
namespace ErdosOler.M1
open Real Set Finset
noncomputable def degToRad (t : ℝ) : ℝ := t * Real.pi / 180
noncomputable def radToDeg (x : ℝ) : ℝ := x * 180 / Real.pi
noncomputable def sinDeg (t : ℝ) : ℝ := Real.sin (degToRad t)
noncomputable def cosDeg (t : ℝ) : ℝ := Real.cos (degToRad t)
lemma degToRad_radToDeg (x : ℝ) : degToRad (radToDeg x) = x := by
  unfold degToRad radToDeg
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
lemma radToDeg_degToRad (t : ℝ) : radToDeg (degToRad t) = t := by
  unfold degToRad radToDeg
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
lemma degToRad_add (a c : ℝ) : degToRad (a + c) = degToRad a + degToRad c := by
  unfold degToRad; ring
lemma degToRad_sub (a c : ℝ) : degToRad (a - c) = degToRad a - degToRad c := by
  unfold degToRad; ring
lemma degToRad_180 : degToRad 180 = Real.pi := by unfold degToRad; ring
lemma cosDeg_180_sub (t : ℝ) : cosDeg (180 - t) = -cosDeg t := by
  unfold cosDeg; rw [degToRad_sub, degToRad_180, Real.cos_pi_sub]
lemma sinDeg_sq_add_cosDeg_sq (t : ℝ) : sinDeg t ^ 2 + cosDeg t ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq (degToRad t)
end ErdosOler.M1
end
section
namespace ErdosOler.Close1B
open ErdosOler.M1 ErdosOler.M2 ErdosOler.GlueB
noncomputable def angleDeg (A B C : P2) : ℝ :=
  radToDeg (Real.arccos (cosAngle A B C))
lemma dist_pos_of_det2_ne {A B C : P2} (hne : det2 (B - A) (C - A) ≠ 0) :
    0 < dist A B ∧ 0 < dist A C ∧ 0 < dist B C := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hpos' : 0 < det2 (C - A) (B - A) := by
      have : det2 (C - A) (B - A) = -det2 (B - A) (C - A) := by unfold det2; ring
      linarith
    rcases dist_pos_of_det2_pos hpos' with ⟨h1, h2, h3⟩
    exact ⟨h2, h1, by rwa [dist_comm]⟩
  · exact dist_pos_of_det2_pos hpos
lemma sin_cos_sq_eq_one_of_ne {A B C : P2} (hne : det2 (B - A) (C - A) ≠ 0) :
    (det2 (B - A) (C - A) / (dist A C * dist B C)) ^ 2 + cosAngle A B C ^ 2 = 1 := by
  rcases dist_pos_of_det2_ne hne with ⟨_, hb_pos, ha_pos⟩
  have hden : dist A C * dist B C ≠ 0 := (mul_pos hb_pos ha_pos).ne'
  have hlag := det2_lagrange (A - C) (B - C)
  rw [det2_vertex_shift, normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq] at hlag
  unfold cosAngle
  rw [div_pow, div_pow, ← add_div, hlag]
  have hsq : dist A C ^ 2 * dist B C ^ 2 = (dist A C * dist B C) ^ 2 := by ring
  rw [hsq, div_self (pow_ne_zero 2 hden)]
lemma abs_cosAngle_lt_one {A B C : P2} (hne : det2 (B - A) (C - A) ≠ 0) :
    |cosAngle A B C| < 1 := by
  rcases dist_pos_of_det2_ne hne with ⟨_, hb_pos, ha_pos⟩
  have hs_ne : det2 (B - A) (C - A) / (dist A C * dist B C) ≠ 0 :=
    div_ne_zero hne (mul_pos hb_pos ha_pos).ne'
  have hs_pos : 0 < (det2 (B - A) (C - A) / (dist A C * dist B C)) ^ 2 := sq_pos_of_ne_zero hs_ne
  have hsc := sin_cos_sq_eq_one_of_ne hne
  have hc2 : cosAngle A B C ^ 2 < 1 := by linarith
  rw [abs_lt]
  constructor <;> nlinarith
lemma cosDeg_angleDeg {A B C : P2} (hne : det2 (B - A) (C - A) ≠ 0) :
    cosDeg (angleDeg A B C) = cosAngle A B C := by
  have habs := abs_cosAngle_lt_one hne
  rw [abs_lt] at habs
  unfold cosDeg angleDeg
  rw [degToRad_radToDeg, Real.cos_arccos (le_of_lt habs.1) (le_of_lt habs.2)]
lemma sinDeg_angleDeg_abs {A B C : P2} (hne : det2 (B - A) (C - A) ≠ 0) :
    sinDeg (angleDeg A B C) = |det2 (B - A) (C - A)| / (dist A C * dist B C) := by
  rcases dist_pos_of_det2_ne hne with ⟨_, hb_pos, ha_pos⟩
  have hden_pos : 0 < dist A C * dist B C := mul_pos hb_pos ha_pos
  have hsc := sin_cos_sq_eq_one_of_ne hne
  unfold sinDeg angleDeg
  rw [degToRad_radToDeg, Real.sin_arccos]
  have hsub : 1 - cosAngle A B C ^ 2 =
      (|det2 (B - A) (C - A)| / (dist A C * dist B C)) ^ 2 := by
    rw [div_pow, sq_abs, ← div_pow]
    linarith
  rw [hsub, Real.sqrt_sq (by positivity)]
lemma angleDeg_pos {A B C : P2} (hne : det2 (B - A) (C - A) ≠ 0) :
    0 < angleDeg A B C := by
  have habs := abs_cosAngle_lt_one hne
  rw [abs_lt] at habs
  unfold angleDeg radToDeg
  have harc : 0 < Real.arccos (cosAngle A B C) := Real.arccos_pos.mpr habs.2
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity
lemma angleDeg_lt_180 {A B C : P2} (hne : det2 (B - A) (C - A) ≠ 0) :
    angleDeg A B C < 180 := by
  have habs := abs_cosAngle_lt_one hne
  rw [abs_lt] at habs
  unfold angleDeg radToDeg
  have harc : Real.arccos (cosAngle A B C) < Real.pi := Real.arccos_lt_pi.mpr habs.1
  rw [div_lt_iff₀ Real.pi_pos]
  linarith
lemma two_dot2_eq_dist_sq (A B C : P2) :
    2 * dot2 (A - C) (B - C) = dist B C ^ 2 + dist A C ^ 2 - dist A B ^ 2 := by
  rw [dist_sq_eq B C, dist_sq_eq A C, dist_sq_eq A B]
  unfold dot2
  simp only [PiLp.sub_apply]
  ring
lemma cosAngle_eq_dist_sq {A B C : P2} :
    cosAngle A B C = (dist B C ^ 2 + dist A C ^ 2 - dist A B ^ 2) / (2 * dist A C * dist B C) := by
  unfold cosAngle
  rw [← two_dot2_eq_dist_sq A B C]
  ring
theorem angleDeg_sum_eq_180 {A B C : P2} (hne : det2 (B - A) (C - A) ≠ 0) :
    angleDeg B C A + angleDeg C A B + angleDeg A B C = 180 := by
  have hneA : det2 (C - B) (A - B) ≠ 0 := by rwa [det2_cycle]
  have hneB : det2 (A - C) (B - C) ≠ 0 := by rwa [det2_vertex_shift]
  rcases dist_pos_of_det2_ne hne with ⟨hc_pos, hb_pos, ha_pos⟩
  set a := dist B C
  set b := dist A C
  set c := dist A B
  set D := |det2 (B - A) (C - A)|
  have hD_pos : 0 < D := abs_pos.mpr hne
  set α := angleDeg B C A
  set β := angleDeg C A B
  set γ := angleDeg A B C
  have hα_pos : 0 < α := angleDeg_pos hneA
  have hβ_pos : 0 < β := angleDeg_pos hneB
  have hγ_pos : 0 < γ := angleDeg_pos hne
  have hα_lt : α < 180 := angleDeg_lt_180 hneA
  have hβ_lt : β < 180 := angleDeg_lt_180 hneB
  have hγ_lt : γ < 180 := angleDeg_lt_180 hne
  have hcos_α : cosDeg α = (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) := by
    rw [cosDeg_angleDeg hneA, cosAngle_eq_dist_sq]
    simp only [a, b, c, dist_comm C A, dist_comm B A]; ring
  have hcos_β : cosDeg β = (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a) := by
    rw [cosDeg_angleDeg hneB, cosAngle_eq_dist_sq]
    simp only [a, b, c, dist_comm C B, dist_comm A B, dist_comm C A]; ring
  have hcos_γ : cosDeg γ = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) := by
    rw [cosDeg_angleDeg hne, cosAngle_eq_dist_sq]
    simp only [a, b, c]; ring
  have hsin_α : sinDeg α = D / (b * c) := by
    rw [sinDeg_angleDeg_abs hneA, det2_cycle]
    simp only [b, c, D, dist_comm B A, dist_comm C A]; ring
  have hsin_β : sinDeg β = D / (c * a) := by
    rw [sinDeg_angleDeg_abs hneB, det2_vertex_shift]
    simp only [c, a, D, dist_comm C B]; ring
  have hsin_γ : sinDeg γ = D / (a * b) := by
    rw [sinDeg_angleDeg_abs hne]
    simp only [a, b, D]; ring
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hsin_ab : sinDeg (α + β) = sinDeg γ := by
    unfold sinDeg
    rw [degToRad_add, Real.sin_add]
    change sinDeg α * cosDeg β + cosDeg α * sinDeg β = sinDeg γ
    rw [hsin_α, hcos_β, hcos_α, hsin_β, hsin_γ]
    field_simp
    ring
  have hsin_ab_pos : 0 < Real.sin (degToRad (α + β)) := by
    change 0 < sinDeg (α + β)
    rw [hsin_ab, hsin_γ]
    positivity
  have hab_lt_180 : α + β < 180 := by
    by_contra hge
    push Not at hge
    have hlo : 0 ≤ degToRad (α + β) - Real.pi := by
      unfold degToRad; nlinarith [Real.pi_pos]
    have hhi : degToRad (α + β) - Real.pi ≤ Real.pi := by
      unfold degToRad; nlinarith [Real.pi_pos]
    have hnn : 0 ≤ Real.sin (degToRad (α + β) - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hlo hhi
    rw [Real.sin_sub_pi] at hnn
    linarith
  have hD2 : 4 * D ^ 2 = 4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2 := by
    have hsc := sinDeg_sq_add_cosDeg_sq γ
    rw [hsin_γ, hcos_γ] at hsc
    have h1 : (D / (a * b)) ^ 2 + ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)) ^ 2 = 1 := hsc
    have h2 : (2 * a * b) ^ 2 * ((D / (a * b)) ^ 2 + ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)) ^ 2) =
        (2 * a * b) ^ 2 * 1 := congrArg (fun t => (2 * a * b) ^ 2 * t) h1
    have h3 : (2 * a * b) ^ 2 * ((D / (a * b)) ^ 2 + ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)) ^ 2) =
        4 * D ^ 2 + (a ^ 2 + b ^ 2 - c ^ 2) ^ 2 := by
      field_simp
      ring
    linarith
  have hcos_ab : cosDeg (α + β) = cosDeg (180 - γ) := by
    rw [cosDeg_180_sub]
    unfold cosDeg
    rw [degToRad_add, Real.cos_add]
    change cosDeg α * cosDeg β - sinDeg α * sinDeg β = -cosDeg γ
    rw [hcos_α, hcos_β, hsin_α, hsin_β, hcos_γ]
    field_simp
    have hnum : (b ^ 2 + c ^ 2 - a ^ 2) * (c ^ 2 + a ^ 2 - b ^ 2) - 4 * D ^ 2 =
        -(2 * c ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2)) := by
      rw [hD2]; ring
    linarith
  have hmem1 : degToRad (α + β) ∈ Set.Icc 0 Real.pi := by
    unfold degToRad
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hmem2 : degToRad (180 - γ) ∈ Set.Icc 0 Real.pi := by
    unfold degToRad
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hrad_eq : degToRad (α + β) = degToRad (180 - γ) :=
    Real.injOn_cos hmem1 hmem2 hcos_ab
  have hdeg_eq : α + β = 180 - γ := by
    have := congrArg radToDeg hrad_eq
    rwa [radToDeg_degToRad, radToDeg_degToRad] at this
  linarith
end ErdosOler.Close1B
end
section
namespace ErdosOler.Close1
open scoped BigOperators
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M3 ErdosOler.M3.PlaneMap ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.GlueB ErdosOler.Close1B
instance (m : ℕ) : DecidableEq (Tri m) :=
  inferInstanceAs (DecidableEq (Fin m × Fin m × Fin m))
end ErdosOler.Close1
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
abbrev LDart := Eisenstein × ZMod 6
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
def InHex (a a' b b' c c' : ℤ) (z : Eisenstein) : Prop :=
  (a ≤ z.re ∧ z.re ≤ a') ∧ (b ≤ z.im ∧ z.im ≤ b') ∧ (c ≤ z.re + z.im ∧ z.re + z.im ≤ c')
def IsHexPatch (Q : Finset LDart) : Prop :=
  ∃ a a' b b' c c' : ℤ, ∀ z k, ((z, k) : LDart) ∈ Q ↔ InHex a a' b b' c c' z ∧
    InHex a a' b b' c c' (z + Eisenstein.rot k) ∧ InHex a a' b b' c c' (z + Eisenstein.rot (k + 1))
theorem stdTriangle_hex (n : ℕ) : IsHexPatch (stdTriangleDarts n) := by
  refine ⟨0, n, 0, n, 0, n, ?_⟩
  rintro ⟨a, b⟩ k
  rw [mem_stdTriangleDarts]
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by revert k; decide
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · change (0 ≤ a ∧ 0 ≤ b ∧ a + b < n) ↔ InHex _ _ _ _ _ _ ⟨a, b⟩ ∧
      InHex _ _ _ _ _ _ ⟨a + 1, b + 0⟩ ∧ InHex _ _ _ _ _ _ ⟨a + 0, b + 1⟩
    unfold InHex; dsimp only; omega
  · change (1 ≤ a ∧ 0 ≤ b ∧ a + b < n) ↔ InHex _ _ _ _ _ _ ⟨a, b⟩ ∧
      InHex _ _ _ _ _ _ ⟨a + 0, b + 1⟩ ∧ InHex _ _ _ _ _ _ ⟨a + -1, b + 1⟩
    unfold InHex; dsimp only; omega
  · change (1 ≤ a ∧ 0 ≤ b ∧ a + b ≤ n) ↔ InHex _ _ _ _ _ _ ⟨a, b⟩ ∧
      InHex _ _ _ _ _ _ ⟨a + -1, b + 1⟩ ∧ InHex _ _ _ _ _ _ ⟨a + -1, b + 0⟩
    unfold InHex; dsimp only; omega
  · change (1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ n) ↔ InHex _ _ _ _ _ _ ⟨a, b⟩ ∧
      InHex _ _ _ _ _ _ ⟨a + -1, b + 0⟩ ∧ InHex _ _ _ _ _ _ ⟨a + 0, b + -1⟩
    unfold InHex; dsimp only; omega
  · change (0 ≤ a ∧ 1 ≤ b ∧ a + b ≤ n) ↔ InHex _ _ _ _ _ _ ⟨a, b⟩ ∧
      InHex _ _ _ _ _ _ ⟨a + 0, b + -1⟩ ∧ InHex _ _ _ _ _ _ ⟨a + 1, b + -1⟩
    unfold InHex; dsimp only; omega
  · change (0 ≤ a ∧ 1 ≤ b ∧ a + b < n) ↔ InHex _ _ _ _ _ _ ⟨a, b⟩ ∧
      InHex _ _ _ _ _ _ ⟨a + 1, b + -1⟩ ∧ InHex _ _ _ _ _ _ ⟨a + 1, b + 0⟩
    unfold InHex; dsimp only; omega
theorem stdRhombus_hex (n : ℕ) : IsHexPatch (Close1.stdRhombusDarts n) := by
  refine ⟨0, n, 0, n, 0, 2 * n, ?_⟩
  rintro ⟨a, b⟩ k
  rw [Close1.mem_stdRhombusDarts]
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by revert k; decide
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · change (0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n) ↔ InHex _ _ _ _ _ _ ⟨a, b⟩ ∧
      InHex _ _ _ _ _ _ ⟨a + 1, b + 0⟩ ∧ InHex _ _ _ _ _ _ ⟨a + 0, b + 1⟩
    unfold InHex; dsimp only; omega
  · change (1 ≤ a ∧ a ≤ n ∧ 0 ≤ b ∧ b < n) ↔ InHex _ _ _ _ _ _ ⟨a, b⟩ ∧
      InHex _ _ _ _ _ _ ⟨a + 0, b + 1⟩ ∧ InHex _ _ _ _ _ _ ⟨a + -1, b + 1⟩
    unfold InHex; dsimp only; omega
  · change (1 ≤ a ∧ a ≤ n ∧ 0 ≤ b ∧ b < n) ↔ InHex _ _ _ _ _ _ ⟨a, b⟩ ∧
      InHex _ _ _ _ _ _ ⟨a + -1, b + 1⟩ ∧ InHex _ _ _ _ _ _ ⟨a + -1, b + 0⟩
    unfold InHex; dsimp only; omega
  · change (1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n) ↔ InHex _ _ _ _ _ _ ⟨a, b⟩ ∧
      InHex _ _ _ _ _ _ ⟨a + -1, b + 0⟩ ∧ InHex _ _ _ _ _ _ ⟨a + 0, b + -1⟩
    unfold InHex; dsimp only; omega
  · change (0 ≤ a ∧ a < n ∧ 1 ≤ b ∧ b ≤ n) ↔ InHex _ _ _ _ _ _ ⟨a, b⟩ ∧
      InHex _ _ _ _ _ _ ⟨a + 0, b + -1⟩ ∧ InHex _ _ _ _ _ _ ⟨a + 1, b + -1⟩
    unfold InHex; dsimp only; omega
  · change (0 ≤ a ∧ a < n ∧ 1 ≤ b ∧ b ≤ n) ↔ InHex _ _ _ _ _ _ ⟨a, b⟩ ∧
      InHex _ _ _ _ _ _ ⟨a + 1, b + -1⟩ ∧ InHex _ _ _ _ _ _ ⟨a + 1, b + 0⟩
    unfold InHex; dsimp only; omega
section Glued
variable {V_phys D_phys : Type*} [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys]
  [Fintype D_phys] {P : PhysicalDisk V_phys D_phys}
  (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
    ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
end Glued
end ErdosOler.Structure
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Close1B ErdosOler.Foundations.F1
open ErdosOler.Structure
noncomputable def unitVec (t : ℝ) : P2 := !₂[Real.cos (degToRad t), Real.sin (degToRad t)]
structure Walls (m : ℕ) [NeZero m] where
  n : ℕ
  q : Fin n → P2
  hq_sep : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)
  hm : 9 ≤ m
  c : ZMod m → Fin n
  c_inj : Function.Injective c
  hR : ∀ F : Finset (Tri n), IsValidTri q (Finset.univ.image fun i => (c i, c (i + 1))) F →
    (∀ t ∈ F, ∀ x : Fin n, circumradiusSq (q t.1) (q t.2.1) (q t.2.2) ≤
      normSq2 (q x - circumcenter (q t.1) (q t.2.1) (q t.2.2))) →
    (∀ {t1 t2 : Tri n}, t1 ∈ F → t2 ∈ F → ∀ {a b : Fin n},
      (a, b) ∈ triEdges t1 → (b, a) ∈ triEdges t2 →
      0 ≤ cosAngle (q a) (q b) (q (oppIdx t1 (a, b))) +
          cosAngle (q b) (q a) (q (oppIdx t2 (b, a)))) →
    ∀ t ∈ F, circumradiusSq (q t.1) (q t.2.1) (q t.2.2) < 1
  p : ZMod m → Eisenstein × ZMod 6
  patchDarts : Finset (Eisenstein × ZMod 6)
  patch_hex : IsHexPatch patchDarts
  threshold : ℕ
  patch_sub : ∀ R ≥ threshold, patchDarts ⊆ stdTriangleDarts R
  patch_disj : ∀ R ≥ threshold, ∀ p ∈ stdTriangleBoundary R,
    p ∉ patchDarts ∧ stdRev p ∉ patchDarts
  p_tail_inj : Function.Injective fun i => (p i).1
  p_mem : ∀ i, p i ∈ patchDarts ∧ stdRev (p i) ∉ patchDarts
  p_surj : ∀ x ∈ patchDarts, stdRev x ∉ patchDarts → ∃ i, p i = x
  p_next : ∀ i, (p (i + 1)).1 = (p i).1 + Eisenstein.rot (p i).2
  patch_card : patchDarts.card + 3 * m = 6 * n
  turn : ZMod m → ℕ
  turn_le : ∀ i, turn i ≤ 2
  p_turn : ∀ i, (p (i + 1)).2 = (p i).2 + turn i
  turn_sum : ∑ i, turn i = 6
  θ : ℝ
  o : ZMod m → P2
  q_side : ∀ i x, 0 ≤ det2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (q x - o i)
  u : ZMod m → ℝ
  u_nonneg : ∀ i, 0 ≤ u i
  u_lt : ∀ i, u i < 1 / 2
  u_left : ∀ i, det2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (q (c i) - o i) = u i
  u_right : ∀ i, det2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (q (c (i + 1)) - o i) = u (i + 1)
  u_corner : ∀ i, turn i ≠ 0 → u (i + 1) = 0
  link_pos : ∀ i, 0 < dot2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (q (c (i + 1)) - q (c i))
  link_lt : ∀ i, dist (q (c i)) (q (c (i + 1))) < Real.sqrt 3
  link_side : ∀ i x, x ≠ c i → x ≠ c (i + 1) →
    dot2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (q x - q (c i)) ≤ 0 ∨
    0 ≤ dot2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (q x - q (c (i + 1))) ∨
    0 < det2 (q (c (i + 1)) - q (c i)) (q x - q (c i))
  A0 : ℝ
  p0 : ℝ
  hp0 : p0 = ∑ i, dot2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (q (c (i + 1)) - q (c i))
  hA0 : A0 = (1 / 2 : ℝ) * ∑ i, crossO 0 (q (c i)) (q (c (i + 1))) +
    ∑ i, dot2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (q (c (i + 1)) - q (c i)) *
      (u i + u (i + 1)) / 2
  p0_le : p0 ≤ m
  hE0_lt : (4 / Real.sqrt 3) * A0 + p0 + 2 - 2 * (n : ℝ) < 2
namespace Walls
variable {m : ℕ} [NeZero m] (W : Walls m)
noncomputable def e (i : ZMod m) : P2 := unitVec (60 * ((W.p i).2.val : ℝ) + W.θ)
def B : Finset (Fin W.n × Fin W.n) := Finset.univ.image fun i => (W.c i, W.c (i + 1))
end Walls
structure Tiling {m : ℕ} [NeZero m] (W : Walls m) where
  F : Finset (Tri W.n)
  hV : IsValidTri W.q W.B F
  hempty : ∀ t ∈ F, ∀ x : Fin W.n,
    circumradiusSq (W.q t.1) (W.q t.2.1) (W.q t.2.2) ≤
      normSq2 (W.q x - circumcenter (W.q t.1) (W.q t.2.1) (W.q t.2.2))
  hDel : ∀ {t1 t2 : Tri W.n}, t1 ∈ F → t2 ∈ F → ∀ {a b : Fin W.n},
    (a, b) ∈ triEdges t1 → (b, a) ∈ triEdges t2 →
    0 ≤ cosAngle (W.q a) (W.q b) (W.q (oppIdx t1 (a, b))) +
        cosAngle (W.q b) (W.q a) (W.q (oppIdx t2 (b, a)))
  hused : ∀ v : Fin W.n, ∃ d : FaceDart F, dartTail d = v
  hcard : F.card + m + 2 = 2 * W.n
noncomputable def tailAngle {n : ℕ} (q : Fin n → P2) {F : Finset (Tri n)} (d : FaceDart F) : ℝ :=
  angleDeg (q (dartHead d)) (q (dartOpp d)) (q (dartTail d))
def ChainBound : Prop := ∀ (n : ℕ) (ℓ : ℝ) (q : Fin n → P2), 2 ≤ ℓ →
  (∀ i, q i ∈ eqTriHalf ℓ) → (∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)) →
  (∃ i, q i = triV0) → (∃ i, q i = triV1 ℓ) → (∃ i, q i = triV2 ℓ) →
  ∀ (r : ℕ) (f : ℕ → Fin n), (∀ j < r, (q (f j)) 0 < (q (f (j + 1))) 0) →
    (∀ i, (q i) 1 < 1 / 2 ↔ ∃ j ≤ r, f j = i) →
    2 * ∑ j ∈ Finset.range r,
      (((q (f (j + 1))) 0 - (q (f j)) 0) * ((q (f j)) 1 + (q (f (j + 1))) 1) / Real.sqrt 3 -
        (dist (q (f j)) (q (f (j + 1))) - ((q (f (j + 1))) 0 - (q (f j)) 0)) / 2) ≤
      ℓ ^ 2 + 3 * ℓ + 2 - 2 * (n : ℝ)
def DelaunayExists : Prop := ∀ (n : ℕ) (q : Fin n → P2),
  (∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)) →
  (∃ i j k, det2 (q j - q i) (q k - q i) ≠ 0) →
  ∃ (F : Finset (Tri n)) (B : Finset (Fin n × Fin n)), F.Nonempty ∧ IsValidTri q B F ∧
    (∀ e ∈ B, e.1 ≠ e.2 ∧ ∀ x, 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1)) ∧
    (∀ t ∈ F, ∀ x : Fin n, circumradiusSq (q t.1) (q t.2.1) (q t.2.2) ≤
      normSq2 (q x - circumcenter (q t.1) (q t.2.1) (q t.2.2))) ∧
    (∀ {t1 t2 : Tri n}, t1 ∈ F → t2 ∈ F → ∀ {a b : Fin n},
      (a, b) ∈ triEdges t1 → (b, a) ∈ triEdges t2 →
      0 ≤ cosAngle (q a) (q b) (q (oppIdx t1 (a, b))) +
          cosAngle (q b) (q a) (q (oppIdx t2 (b, a)))) ∧
    ∀ v, ∃ t ∈ F, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2
def TilingExists : Prop := ∀ (m : ℕ) [NeZero m] (W : Walls m), Nonempty (Tiling W)
def InteriorFan : Prop := ∀ (n : ℕ) (q : Fin n → P2) (B : Finset (Fin n × Fin n))
  (F : Finset (Tri n)) (_ : IsValidTri q B F) (v : Fin n), (∀ e ∈ B, e.1 ≠ v ∧ e.2 ≠ v) →
  (∀ d d' : FaceDart F, dartTail d = v → dartTail d' = v → ∃ (r : ℕ) (g : ℕ → FaceDart F),
    g 0 = d ∧ g r = d' ∧ ∀ j < r, dartEdge (g (j + 1)) = (dartEdge ((dartFnext F).symm (g j))).swap) ∧
  ((∃ d : FaceDart F, dartTail d = v) →
    ∑ d : FaceDart F with dartTail d = v, tailAngle q d = 360)
def BoundaryFan : Prop := ∀ (n : ℕ) (q : Fin n → P2) (B : Finset (Fin n × Fin n))
  (F : Finset (Tri n)) (_ : IsValidTri q B F) (a v b : Fin n), (a, v) ∈ B → (v, b) ∈ B →
  (∀ e ∈ B, (e.1 = v → e.2 = b) ∧ (e.2 = v → e.1 = a)) →
  ∃ (r : ℕ) (g : ℕ → FaceDart F), dartEdge (g 0) = (v, b) ∧
    dartEdge ((dartFnext F).symm (g r)) = (a, v) ∧
    (∀ j < r, dartEdge (g (j + 1)) = (dartEdge ((dartFnext F).symm (g j))).swap) ∧
    (∀ d : FaceDart F, dartTail d = v → ∃ j ≤ r, g j = d) ∧
    (∀ i ≤ r, ∀ j ≤ r, g i = g j → i = j) ∧
    ∑ d : FaceDart F with dartTail d = v, tailAngle q d ≤ 360 ∧
    ∃ s : ℕ, ∑ d : FaceDart F with dartTail d = v, tailAngle q d =
      angleDeg (q b) (q a) (q v) + (if det2 (q b - q v) (q a - q v) < 0 then
        360 - 2 * angleDeg (q b) (q a) (q v) else 0) + 360 * s
end ErdosOler.Disk
end
section
namespace ErdosOler.Split.Half
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Close1B
open ErdosOler.Foundations.F1 ErdosOler.Structure ErdosOler.Disk
noncomputable def toC (z : P2) : ℂ := ⟨z 0, z 1⟩
noncomputable def ofC : ℂ →ₗ[ℝ] P2 where
  toFun z := !₂[z.re, z.im]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' a x := by
    ext i
    fin_cases i <;> simp
lemma dist_toC (a b : P2) : dist (toC a) (toC b) = dist a b := by
  rw [Complex.dist_eq_re_im, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [toC, Real.dist_eq, sq_abs]
end ErdosOler.Split.Half
end
section
namespace ErdosOler.M2
open scoped BigOperators Interval
lemma sum_edge_diff_zero {m : ℕ} (B : Finset (Fin m × Fin m))
    (hB_bal : ∀ w : Fin m, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card)
    (g : Fin m → ℝ) :
    ∑ e ∈ B, (g e.2 - g e.1) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero, ← Finset.sum_fiberwise' B Prod.snd g,
    ← Finset.sum_fiberwise' B Prod.fst g]
  simp only [Finset.sum_const, hB_bal]
lemma openTriPt_barycentric {A B C p : P2}
    (hs : 0 < det2 (B - A) (C - A)) (hp : openTriPt A B C p) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ p = α • A + β • B + γ • C := by
  rcases hp with ⟨hγ, hα, hβ⟩
  set s := det2 (B - A) (C - A)
  have hs_ne : s ≠ 0 := hs.ne'
  set α := det2 (C - B) (p - B) / s
  set β := det2 (A - C) (p - C) / s
  set γ := det2 (B - A) (p - A) / s
  refine ⟨α, β, γ, div_pos hα hs, div_pos hβ hs, div_pos hγ hs, ?_, ?_⟩
  · dsimp only [α, β, γ]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hs_ne]
    dsimp [s, det2]
    ring
  · apply p2_ext
    · change p.ofLp 0 = α * A.ofLp 0 + β * B.ofLp 0 + γ * C.ofLp 0
      dsimp only [α, β, γ]
      have hne : s ≠ 0 := hs_ne
      field_simp [hne]
      dsimp [s, det2]
      ring
    · change p.ofLp 1 = α * A.ofLp 1 + β * B.ofLp 1 + γ * C.ofLp 1
      dsimp only [α, β, γ]
      have hne : s ≠ 0 := hs_ne
      field_simp [hne]
      dsimp [s, det2]
      ring
def canonTri {m : ℕ} (a b c : Fin m) : Tri m :=
  if a ≤ b ∧ a ≤ c then (a, b, c)
  else if b ≤ a ∧ b ≤ c then (b, c, a)
  else (c, a, b)
lemma canonTri_canon {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (canonTri a b c).1 < (canonTri a b c).2.1 ∧ (canonTri a b c).1 < (canonTri a b c).2.2 := by
  dsimp [canonTri]
  split_ifs with h1 h2
  · exact ⟨lt_of_le_of_ne h1.1 hab, lt_of_le_of_ne h1.2 hac⟩
  · exact ⟨lt_of_le_of_ne h2.2 hbc, lt_of_le_of_ne h2.1 hab.symm⟩
  · have hca : c ≤ a := by
      by_contra h
      have hac' : a ≤ c := le_of_not_ge h
      by_cases hab' : a ≤ b
      · exact h1 ⟨hab', hac'⟩
      · exact h2 ⟨le_of_not_ge hab', le_trans (le_of_not_ge hab') hac'⟩
    have hcb : c ≤ b := by
      by_contra h
      have hbc' : b ≤ c := le_of_not_ge h
      exact h2 ⟨le_trans hbc' hca, hbc'⟩
    exact ⟨lt_of_le_of_ne hca hac.symm, lt_of_le_of_ne hcb hbc.symm⟩
lemma canonTri_edges {m : ℕ} (a b c : Fin m) :
    triEdges (canonTri a b c) = {(a, b), (b, c), (c, a)} := by
  ext e
  dsimp [canonTri, triEdges]
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
lemma canonTri_det2 {m : ℕ} (q : Fin m → P2) (a b c : Fin m) :
    det2 (q (canonTri a b c).2.1 - q (canonTri a b c).1)
      (q (canonTri a b c).2.2 - q (canonTri a b c).1) =
    det2 (q b - q a) (q c - q a) := by
  dsimp [canonTri, det2]
  split_ifs <;> ring
lemma canonTri_open {m : ℕ} (q : Fin m → P2) (a b c : Fin m) (p : P2) :
    openTriPt (q (canonTri a b c).1) (q (canonTri a b c).2.1) (q (canonTri a b c).2.2) p ↔
    openTriPt (q a) (q b) (q c) p := by
  dsimp [canonTri, openTriPt]
  split_ifs <;> tauto
lemma canonTri_eq_self {m : ℕ} {t : Tri m} (h : t.1 < t.2.1 ∧ t.1 < t.2.2) :
    canonTri t.1 t.2.1 t.2.2 = t := by
  rcases t with ⟨a, b, c⟩
  dsimp at h
  have hle : a ≤ b ∧ a ≤ c := ⟨h.1.le, h.2.le⟩
  dsimp [canonTri]
  rw [if_pos hle]
lemma canonTri_cycle {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    canonTri b c a = canonTri a b c ∧ canonTri c a b = canonTri a b c := by
  have h1 : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  have h2 : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
  have h3 : a.1 ≠ c.1 := fun h => hac (Fin.ext h)
  constructor
  · dsimp [canonTri]
    split_ifs <;> try rfl
    all_goals { exfalso; change _ at *; omega }
  · dsimp [canonTri]
    split_ifs <;> try rfl
    all_goals { exfalso; change _ at *; omega }
lemma cramer_2d (A B C : P2) :
    det2 A B • C = det2 C B • A + det2 A C • B := by
  apply p2_ext
  · change det2 A B * C.ofLp 0 = det2 C B * A.ofLp 0 + det2 A C * B.ofLp 0
    dsimp [det2]; ring
  · change det2 A B * C.ofLp 1 = det2 C B * A.ofLp 1 + det2 A C * B.ofLp 1
    dsimp [det2]; ring
structure StageState {m : ℕ} (q : Fin m → P2) (r : ℕ) : Prop where
  exists_FB : ∃ (F : Finset (Tri m)) (B : Finset (Fin m × Fin m)),
    (∀ t ∈ F, t.1.1 < r ∧ t.2.1.1 < r ∧ t.2.2.1 < r) ∧
    (∀ e ∈ B, e.1.1 < r ∧ e.2.1 < r ∧ e.1 ≠ e.2) ∧
    IsValidTri q B F ∧
    (∀ w : Fin m, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card ∧
      (B.filter (fun e => e.1 = w)).card ≤ 1) ∧
    (∀ e ∈ B, ∀ x : Fin m, x.1 < r → 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1)) ∧
    2 * r = 2 + F.card + B.card ∧
    F.Nonempty
set_option maxHeartbeats 800000 in
lemma stage_step {m : ℕ} {q : Fin m → P2}
    (hq_x : ∀ i j : Fin m, i < j → (q i) 0 < (q j) 0)
    (hq_nocol : ∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0)
    {r : ℕ} (hr3 : 3 ≤ r) (hrm : r + 1 ≤ m) (hS : StageState q r) :
    StageState q (r + 1) := by
  rcases hS.exists_FB with ⟨F, B, hF_sub, hB_sub, hV, hB_deg, hB_supp, heuler, hF_ne⟩
  set vr : Fin m := ⟨r, by omega⟩
  have hdx_pos : ∀ x : Fin m, x.1 < r → 0 < (q vr) 0 - (q x) 0 := by
    intro x hx
    exact sub_pos.mpr (hq_x x vr hx)
  let slp (x : Fin m) : ℝ := ((q x) 1 - (q vr) 1) / ((q x) 0 - (q vr) 0)
  have det2_vr_slope : ∀ a b : Fin m, a.1 < r → b.1 < r →
      det2 (q b - q a) (q vr - q a) =
      ((q vr) 0 - (q a) 0) * ((q vr) 0 - (q b) 0) * (slp b - slp a) := by
    intro a b ha hb
    have hda : (q a) 0 - (q vr) 0 ≠ 0 := (neg_pos.mp (by simpa using hdx_pos a ha)).ne
    have hdb : (q b) 0 - (q vr) 0 ≠ 0 := (neg_pos.mp (by simpa using hdx_pos b hb)).ne
    dsimp [det2, slp]
    field_simp [hda, hdb]
    ring
  have slp_inj : ∀ a b : Fin m, a.1 < r → b.1 < r → slp a = slp b → a = b := by
    intro a b ha hb hslp
    by_contra hab
    have hdet0 : det2 (q b - q a) (q vr - q a) = 0 := by
      rw [det2_vr_slope a b ha hb, hslp, sub_self, mul_zero]
    have hav : a ≠ vr := by intro h; have := congrArg Fin.val h; dsimp [vr] at this; omega
    have hbv : b ≠ vr := by intro h; have := congrArg Fin.val h; dsimp [vr] at this; omega
    exact hq_nocol a b vr hab hbv hav hdet0
  have hB_det_ne : ∀ e ∈ B, det2 (q e.2 - q e.1) (q vr - q e.1) ≠ 0 := by
    intro e he
    rcases hB_sub e he with ⟨h1, h2, hne⟩
    have h1v : e.1 ≠ vr := by intro h; have := congrArg Fin.val h; dsimp [vr] at this; omega
    have h2v : e.2 ≠ vr := by intro h; have := congrArg Fin.val h; dsimp [vr] at this; omega
    exact hq_nocol e.1 e.2 vr hne h2v h1v
  set B_vis := B.filter (fun e => det2 (q e.2 - q e.1) (q vr - q e.1) < 0)
  set B_keep := B.filter (fun e => 0 < det2 (q e.2 - q e.1) (q vr - q e.1))
  have hB_part : B = B_vis ∪ B_keep ∧ Disjoint B_vis B_keep := by
    constructor
    · ext e
      simp only [B_vis, B_keep, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he
        rcases lt_or_gt_of_ne (hB_det_ne e he) with hlt | hgt
        · exact Or.inl ⟨he, hlt⟩
        · exact Or.inr ⟨he, hgt⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · rw [Finset.disjoint_left]
      intro e h1 h2
      have l1 := (Finset.mem_filter.mp h1).2
      have l2 := (Finset.mem_filter.mp h2).2
      linarith
  have hvis_slp : ∀ e ∈ B_vis, slp e.2 < slp e.1 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heB, hneg⟩
    rcases hB_sub e heB with ⟨h1, h2, _⟩
    rw [det2_vr_slope e.1 e.2 h1 h2] at hneg
    have hp : 0 < ((q vr) 0 - (q e.1) 0) * ((q vr) 0 - (q e.2) 0) :=
      mul_pos (hdx_pos e.1 h1) (hdx_pos e.2 h2)
    have : slp e.2 - slp e.1 < 0 := neg_of_mul_neg_right hneg hp.le
    linarith
  have hkeep_slp : ∀ e ∈ B_keep, slp e.1 < slp e.2 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heB, hpos⟩
    rcases hB_sub e heB with ⟨h1, h2, _⟩
    rw [det2_vr_slope e.1 e.2 h1 h2] at hpos
    have hp : 0 < ((q vr) 0 - (q e.1) 0) * ((q vr) 0 - (q e.2) 0) :=
      mul_pos (hdx_pos e.1 h1) (hdx_pos e.2 h2)
    have : 0 < slp e.2 - slp e.1 := pos_of_mul_pos_right hpos hp.le
    linarith
  have hkeep_ne : B_keep.Nonempty := by
    have hshoe := valid_shoelace_sum hV (q vr)
    have hpos_F : 0 < ∑ t ∈ F, det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1) :=
      Finset.sum_pos (fun t ht => hV.orient t ht) hF_ne
    have hcross_eq : ∀ e : Fin m × Fin m, crossO (q vr) (q e.1) (q e.2) = det2 (q e.2 - q e.1) (q vr - q e.1) := by
      intro e; dsimp [crossO, det2]; ring
    simp_rw [hcross_eq] at hshoe
    rw [hB_part.1, Finset.sum_union hB_part.2] at hshoe
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp h_empty, Finset.sum_empty, add_zero] at hshoe
    have hle0 : ∑ e ∈ B_vis, det2 (q e.2 - q e.1) (q vr - q e.1) ≤ 0 :=
      Finset.sum_nonpos (fun e he => (Finset.mem_filter.mp he).2.le)
    linarith
  have hvis_ne : B_vis.Nonempty := by
    have hbal_slp := sum_edge_diff_zero B (fun w => (hB_deg w).1) slp
    rw [hB_part.1, Finset.sum_union hB_part.2] at hbal_slp
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp h_empty, Finset.sum_empty, zero_add] at hbal_slp
    have hpos : 0 < ∑ e ∈ B_keep, (slp e.2 - slp e.1) :=
      Finset.sum_pos (fun e he => sub_pos.mpr (hkeep_slp e he)) hkeep_ne
    linarith
  let S_lt : Finset (Fin m) := Finset.univ.filter (fun x => x.1 < r)
  have hS_lt_ne : S_lt.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 0 < r by omega⟩⟩
  rcases S_lt.exists_max_image slp hS_lt_ne with ⟨w_top, hw_top_mem, hw_top_max⟩
  rcases S_lt.exists_min_image slp hS_lt_ne with ⟨w_bot, hw_bot_mem, hw_bot_min⟩
  have hw_top_lt : w_top.1 < r := (Finset.mem_filter.mp hw_top_mem).2
  have hw_bot_lt : w_bot.1 < r := (Finset.mem_filter.mp hw_bot_mem).2
  have htop_ne_bot : w_top ≠ w_bot := by
    intro heq
    let z0 : Fin m := ⟨0, by omega⟩
    let z1 : Fin m := ⟨1, by omega⟩
    have hz0 : z0 ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 0 < r by omega⟩
    have hz1 : z1 ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 1 < r by omega⟩
    have hle0 : slp z0 ≤ slp w_top := hw_top_max z0 hz0
    have hge0 : slp w_bot ≤ slp z0 := hw_bot_min z0 hz0
    have hle1 : slp z1 ≤ slp w_top := hw_top_max z1 hz1
    have hge1 : slp w_bot ≤ slp z1 := hw_bot_min z1 hz1
    rw [heq] at hle0 hle1
    have h01_slp : slp z0 = slp z1 := by linarith
    have hz01 : z0 = z1 := slp_inj z0 z1 (by change 0 < r; omega) (by change 1 < r; omega) h01_slp
    injection hz01; omega
  have hB_no_rev : ∀ u w : Fin m, (u, w) ∈ B → (w, u) ∉ B := by
    intro u w huw hwu
    have hcard := (hV.edge_bdry (u, w) huw).2
    have hcard' := (hV.edge_bdry (w, u) hwu).1
    dsimp [Prod.swap] at hcard
    omega
  have htrans_top : ∀ u w v : Fin m, (u, w) ∈ B_keep → (w, v) ∈ B_vis → w = w_top := by
    intro u w v huw hwv
    rcases Finset.mem_filter.mp huw with ⟨huwB, hdet_uw⟩
    rcases Finset.mem_filter.mp hwv with ⟨hwvB, hdet_wv⟩
    rcases hB_sub (u, w) huwB with ⟨hu_lt, hw_lt, hu_ne_w⟩
    rcases hB_sub (w, v) hwvB with ⟨_, hv_lt, hw_ne_v⟩
    have hu_ne_v : u ≠ v := fun h => hB_no_rev u w huwB (h ▸ hwvB)
    set A := q w - q u
    set Bv := q v - q w
    set C := q vr - q w
    have hAB_ge : 0 ≤ det2 A Bv := by
      have hid : det2 A Bv = det2 (q w - q u) (q v - q u) := by dsimp [A, Bv, det2]; ring
      rw [hid]
      exact hB_supp (u, w) huwB v hv_lt
    have hAB_ne : det2 A Bv ≠ 0 := by
      intro h0
      have hid : det2 (q w - q u) (q v - q u) = det2 A Bv := by dsimp [A, Bv, det2]; ring
      exact hq_nocol u w v hu_ne_w hw_ne_v hu_ne_v (hid.trans h0)
    have hAB_pos : 0 < det2 A Bv := lt_of_le_of_ne hAB_ge hAB_ne.symm
    have hAC_pos : 0 < det2 A C := by
      have hid : det2 A C = det2 (q w - q u) (q vr - q u) := by dsimp [A, C, det2]; ring
      rw [hid]; exact hdet_uw
    have hCB_pos : 0 < det2 C Bv := by
      have hid : det2 C Bv = -det2 (q v - q w) (q vr - q w) := by dsimp [C, Bv, det2]; ring
      rw [hid]; linarith
    have hall_le : ∀ x ∈ S_lt, slp x ≤ slp w := by
      intro x hxS
      have hx_lt : x.1 < r := (Finset.mem_filter.mp hxS).2
      have hAx : 0 ≤ det2 A (q x - q w) := by
        have hid : det2 A (q x - q w) = det2 (q w - q u) (q x - q u) := by dsimp [A, det2]; ring
        rw [hid]; exact hB_supp (u, w) huwB x hx_lt
      have hBx : 0 ≤ det2 Bv (q x - q w) := hB_supp (w, v) hwvB x hx_lt
      have hcram := cramer_2d A Bv C
      have hdet_cram : det2 A Bv * det2 C (q x - q w) =
          det2 C Bv * det2 A (q x - q w) + det2 A C * det2 Bv (q x - q w) := by
        have h1 : det2 (det2 A Bv • C) (q x - q w) =
            det2 (det2 C Bv • A + det2 A C • Bv) (q x - q w) := by rw [hcram]
        dsimp [det2] at h1 ⊢
        change (det2 A Bv * C.ofLp 0) * ((q x).ofLp 1 - (q w).ofLp 1) -
            (det2 A Bv * C.ofLp 1) * ((q x).ofLp 0 - (q w).ofLp 0) =
          (det2 C Bv * A.ofLp 0 + det2 A C * Bv.ofLp 0) * ((q x).ofLp 1 - (q w).ofLp 1) -
            (det2 C Bv * A.ofLp 1 + det2 A C * Bv.ofLp 1) * ((q x).ofLp 0 - (q w).ofLp 0) at h1
        dsimp [det2] at h1
        linarith [show (det2 A Bv * C.ofLp 0) * ((q x).ofLp 1 - (q w).ofLp 1) -
            (det2 A Bv * C.ofLp 1) * ((q x).ofLp 0 - (q w).ofLp 0) =
            (A.ofLp 0 * Bv.ofLp 1 - A.ofLp 1 * Bv.ofLp 0) *
              (C.ofLp 0 * ((q x).ofLp 1 - (q w).ofLp 1) - C.ofLp 1 * ((q x).ofLp 0 - (q w).ofLp 0)) by dsimp [det2]; ring,
          show (det2 C Bv * A.ofLp 0 + det2 A C * Bv.ofLp 0) * ((q x).ofLp 1 - (q w).ofLp 1) -
            (det2 C Bv * A.ofLp 1 + det2 A C * Bv.ofLp 1) * ((q x).ofLp 0 - (q w).ofLp 0) =
            (C.ofLp 0 * Bv.ofLp 1 - C.ofLp 1 * Bv.ofLp 0) *
              (A.ofLp 0 * ((q x).ofLp 1 - (q w).ofLp 1) - A.ofLp 1 * ((q x).ofLp 0 - (q w).ofLp 0)) +
            (A.ofLp 0 * C.ofLp 1 - A.ofLp 1 * C.ofLp 0) *
              (Bv.ofLp 0 * ((q x).ofLp 1 - (q w).ofLp 1) - Bv.ofLp 1 * ((q x).ofLp 0 - (q w).ofLp 0)) by dsimp [det2]; ring]
      have hCx_nn : 0 ≤ det2 C (q x - q w) :=
        nonneg_of_mul_nonneg_right (by nlinarith) hAB_pos
      have hCx_slp : det2 C (q x - q w) = ((q vr) 0 - (q w) 0) * ((q vr) 0 - (q x) 0) * (slp w - slp x) := by
        have hid : det2 C (q x - q w) = -det2 (q x - q w) (q vr - q w) := by dsimp [C, det2]; ring
        rw [hid, det2_vr_slope w x hw_lt hx_lt]; ring
      rw [hCx_slp] at hCx_nn
      have hp : 0 < ((q vr) 0 - (q w) 0) * ((q vr) 0 - (q x) 0) :=
        mul_pos (hdx_pos w hw_lt) (hdx_pos x hx_lt)
      have : 0 ≤ slp w - slp x := nonneg_of_mul_nonneg_right hCx_nn hp
      linarith
    have hw_S : w ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lt⟩
    have hslp_eq : slp w = slp w_top := le_antisymm (hw_top_max w hw_S) (hall_le w_top hw_top_mem)
    exact slp_inj w w_top hw_lt hw_top_lt hslp_eq
  have htrans_bot : ∀ u w v : Fin m, (u, w) ∈ B_vis → (w, v) ∈ B_keep → w = w_bot := by
    intro u w v huw hwv
    rcases Finset.mem_filter.mp huw with ⟨huwB, hdet_uw⟩
    rcases Finset.mem_filter.mp hwv with ⟨hwvB, hdet_wv⟩
    rcases hB_sub (u, w) huwB with ⟨hu_lt, hw_lt, hu_ne_w⟩
    rcases hB_sub (w, v) hwvB with ⟨_, hv_lt, hw_ne_v⟩
    have hu_ne_v : u ≠ v := fun h => hB_no_rev u w huwB (h ▸ hwvB)
    set A := q w - q u
    set Bv := q v - q w
    set C := q w - q vr
    have hAB_ge : 0 ≤ det2 A Bv := by
      have hid : det2 A Bv = det2 (q w - q u) (q v - q u) := by dsimp [A, Bv, det2]; ring
      rw [hid]; exact hB_supp (u, w) huwB v hv_lt
    have hAB_ne : det2 A Bv ≠ 0 := by
      intro h0
      have hid : det2 (q w - q u) (q v - q u) = det2 A Bv := by dsimp [A, Bv, det2]; ring
      exact hq_nocol u w v hu_ne_w hw_ne_v hu_ne_v (hid.trans h0)
    have hAB_pos : 0 < det2 A Bv := lt_of_le_of_ne hAB_ge hAB_ne.symm
    have hAC_pos : 0 < det2 A C := by
      have hid : det2 A C = -det2 (q w - q u) (q vr - q u) := by dsimp [A, C, det2]; ring
      rw [hid]; linarith
    have hCB_pos : 0 < det2 C Bv := by
      have hid : det2 C Bv = det2 (q v - q w) (q vr - q w) := by dsimp [C, Bv, det2]; ring
      rw [hid]; exact hdet_wv
    have hall_ge : ∀ x ∈ S_lt, slp w ≤ slp x := by
      intro x hxS
      have hx_lt : x.1 < r := (Finset.mem_filter.mp hxS).2
      have hAx : 0 ≤ det2 A (q x - q w) := by
        have hid : det2 A (q x - q w) = det2 (q w - q u) (q x - q u) := by dsimp [A, det2]; ring
        rw [hid]; exact hB_supp (u, w) huwB x hx_lt
      have hBx : 0 ≤ det2 Bv (q x - q w) := hB_supp (w, v) hwvB x hx_lt
      have hdet_cram : det2 A Bv * det2 C (q x - q w) =
          det2 C Bv * det2 A (q x - q w) + det2 A C * det2 Bv (q x - q w) := by
        dsimp [det2]; ring
      have hCx_nn : 0 ≤ det2 C (q x - q w) :=
        nonneg_of_mul_nonneg_right (by nlinarith) hAB_pos
      have hCx_slp : det2 C (q x - q w) = ((q vr) 0 - (q w) 0) * ((q vr) 0 - (q x) 0) * (slp x - slp w) := by
        have hid : det2 C (q x - q w) = det2 (q x - q w) (q vr - q w) := by dsimp [C, det2]; ring
        rw [hid, det2_vr_slope w x hw_lt hx_lt]
      rw [hCx_slp] at hCx_nn
      have hp : 0 < ((q vr) 0 - (q w) 0) * ((q vr) 0 - (q x) 0) :=
        mul_pos (hdx_pos w hw_lt) (hdx_pos x hx_lt)
      have : 0 ≤ slp x - slp w := nonneg_of_mul_nonneg_right hCx_nn hp
      linarith
    have hw_S : w ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lt⟩
    have hslp_eq : slp w = slp w_bot := le_antisymm (hall_ge w_bot hw_bot_mem) (hw_bot_min w hw_S)
    exact slp_inj w w_bot hw_lt hw_bot_lt hslp_eq
  let inV (w : Fin m) : ℕ := (B_vis.filter (fun e => e.2 = w)).card
  let outV (w : Fin m) : ℕ := (B_vis.filter (fun e => e.1 = w)).card
  let inK (w : Fin m) : ℕ := (B_keep.filter (fun e => e.2 = w)).card
  let outK (w : Fin m) : ℕ := (B_keep.filter (fun e => e.1 = w)).card
  have hin_sum : ∀ w : Fin m, inV w + inK w = (B.filter (fun e => e.2 = w)).card := by
    intro w
    dsimp [inV, inK]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hB_part.2), ← Finset.filter_union, ← hB_part.1]
  have hout_sum : ∀ w : Fin m, outV w + outK w = (B.filter (fun e => e.1 = w)).card := by
    intro w
    dsimp [outV, outK]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hB_part.2), ← Finset.filter_union, ← hB_part.1]
  have hdeg_le : ∀ w : Fin m, inV w + inK w = outV w + outK w ∧ outV w + outK w ≤ 1 := by
    intro w
    rw [hin_sum, hout_sum]
    exact hB_deg w
  have hnot_top : ∀ w : Fin m, w ≠ w_top → ¬ (inK w = 1 ∧ outV w = 1) := by
    intro w hw ⟨h1, h2⟩
    rcases Finset.card_eq_one.mp h1 with ⟨⟨u, w'⟩, huw⟩
    rcases Finset.card_eq_one.mp h2 with ⟨⟨w'', v⟩, hwv⟩
    have m1 : (u, w') ∈ B_keep.filter (fun e => e.2 = w) := huw ▸ Finset.mem_singleton_self _
    have m2 : (w'', v) ∈ B_vis.filter (fun e => e.1 = w) := hwv ▸ Finset.mem_singleton_self _
    rcases Finset.mem_filter.mp m1 with ⟨m1K, hw'⟩
    rcases Finset.mem_filter.mp m2 with ⟨m2V, hw''⟩
    dsimp at hw' hw''
    rw [hw'] at m1K
    rw [hw''] at m2V
    exact hw (htrans_top u w v m1K m2V)
  have hnot_bot : ∀ w : Fin m, w ≠ w_bot → ¬ (inV w = 1 ∧ outK w = 1) := by
    intro w hw ⟨h1, h2⟩
    rcases Finset.card_eq_one.mp h1 with ⟨⟨u, w'⟩, huw⟩
    rcases Finset.card_eq_one.mp h2 with ⟨⟨w'', v⟩, hwv⟩
    have m1 : (u, w') ∈ B_vis.filter (fun e => e.2 = w) := huw ▸ Finset.mem_singleton_self _
    have m2 : (w'', v) ∈ B_keep.filter (fun e => e.1 = w) := hwv ▸ Finset.mem_singleton_self _
    rcases Finset.mem_filter.mp m1 with ⟨m1V, hw'⟩
    rcases Finset.mem_filter.mp m2 with ⟨m2K, hw''⟩
    dsimp at hw' hw''
    rw [hw'] at m1V
    rw [hw''] at m2K
    exact hw (htrans_bot u w v m1V m2K)
  have hother_eq : ∀ w : Fin m, w ≠ w_top → w ≠ w_bot → inV w = outV w ∧ inK w = outK w := by
    intro w h1 h2
    have hd := hdeg_le w
    have nt := hnot_top w h1
    have nb := hnot_bot w h2
    omega
  have hnot_all_eq : ¬ (∀ w : Fin m, inV w = outV w) := by
    intro hall
    have hsum0 := sum_edge_diff_zero B_vis hall slp
    have hneg : ∑ e ∈ B_vis, (slp e.2 - slp e.1) < 0 :=
      Finset.sum_neg (fun e he => sub_neg.mpr (hvis_slp e he)) hvis_ne
    linarith
  have hsum_inV : ∑ w : Fin m, inV w = B_vis.card := by
    dsimp [inV]
    exact Finset.card_eq_sum_card_fiberwise (f := fun e : Fin m × Fin m => e.2)
      (fun _ _ => Finset.mem_univ _) |>.symm
  have hsum_outV : ∑ w : Fin m, outV w = B_vis.card := by
    dsimp [outV]
    exact Finset.card_eq_sum_card_fiberwise (f := fun e : Fin m × Fin m => e.1)
      (fun _ _ => Finset.mem_univ _) |>.symm
  have htop_bot_deg :
      inV w_top = 0 ∧ outV w_top = 1 ∧ inK w_top = 1 ∧ outK w_top = 0 ∧
      inV w_bot = 1 ∧ outV w_bot = 0 ∧ inK w_bot = 0 ∧ outK w_bot = 1 := by
    have hd_top := hdeg_le w_top
    have nb_top := hnot_bot w_top htop_ne_bot
    have hd_bot := hdeg_le w_bot
    have nt_bot := hnot_top w_bot htop_ne_bot.symm
    have hdiff_z : ∑ w : Fin m, ((inV w : ℤ) - (outV w : ℤ)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ w : Fin m, (inV w : ℤ) = (B_vis.card : ℤ) := by exact_mod_cast hsum_inV
      have h2 : ∑ w : Fin m, (outV w : ℤ) = (B_vis.card : ℤ) := by exact_mod_cast hsum_outV
      linarith
    have hrest_z : ∑ w ∈ (Finset.univ \ {w_top, w_bot}), ((inV w : ℤ) - (outV w : ℤ)) = 0 := by
      refine Finset.sum_eq_zero (fun w hw => ?_)
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hw
      rw [(hother_eq w hw.1 hw.2).1, sub_self]
    have hpair_sub : ({w_top, w_bot} : Finset (Fin m)) ⊆ Finset.univ := fun _ _ => Finset.mem_univ _
    rw [← Finset.union_sdiff_of_subset hpair_sub, Finset.sum_union disjoint_sdiff_self_right,
      hrest_z, add_zero, Finset.sum_pair htop_ne_bot] at hdiff_z
    by_cases htop_eq : inV w_top = outV w_top
    · exfalso
      apply hnot_all_eq
      intro w
      by_cases hwt : w = w_top
      · subst hwt; exact htop_eq
      · by_cases hwb : w = w_bot
        · subst hwb; omega
        · exact (hother_eq w hwt hwb).1
    · omega
  rcases htop_bot_deg with ⟨hinV_top, houtV_top, hinK_top, houtK_top, hinV_bot, houtV_bot, hinK_bot, houtK_bot⟩
  let mkTri (e : Fin m × Fin m) : Tri m := canonTri e.2 e.1 vr
  let F_new : Finset (Tri m) := B_vis.image mkTri
  let F' : Finset (Tri m) := F ∪ F_new
  let B' : Finset (Fin m × Fin m) := insert (w_top, vr) (insert (vr, w_bot) B_keep)
  have hmk_orient : ∀ e ∈ B_vis, 0 < det2 (q (mkTri e).2.1 - q (mkTri e).1) (q (mkTri e).2.2 - q (mkTri e).1) := by
    intro e he
    dsimp [mkTri]
    rw [canonTri_det2]
    have hneg := (Finset.mem_filter.mp he).2
    dsimp [det2] at hneg ⊢; linarith
  have hmk_canon : ∀ e ∈ B_vis, (mkTri e).1 < (mkTri e).2.1 ∧ (mkTri e).1 < (mkTri e).2.2 := by
    intro e he
    rcases hB_sub e (Finset.mem_filter.mp he).1 with ⟨h1, h2, hne⟩
    have h1v : e.1 ≠ vr := by intro h; have := congrArg Fin.val h; dsimp [vr] at this; omega
    have h2v : e.2 ≠ vr := by intro h; have := congrArg Fin.val h; dsimp [vr] at this; omega
    exact canonTri_canon hne.symm h1v h2v
  have hmk_has_vr : ∀ e ∈ B_vis, (mkTri e).1 = vr ∨ (mkTri e).2.1 = vr ∨ (mkTri e).2.2 = vr := by
    intro e _
    dsimp [mkTri, canonTri]
    split_ifs <;> simp
  have hF_disj_Fnew : Disjoint F F_new := by
    rw [Finset.disjoint_left]
    intro t htF htN
    rcases Finset.mem_image.mp htN with ⟨e, he, rfl⟩
    rcases hF_sub _ htF with ⟨h1, h2, h3⟩
    rcases hmk_has_vr e he with h | h | h
    · rw [h] at h1; dsimp [vr] at h1; omega
    · rw [h] at h2; dsimp [vr] at h2; omega
    · rw [h] at h3; dsimp [vr] at h3; omega
  have hmk_inj : Set.InjOn mkTri B_vis := by
    intro e1 he1 e2 he2 heq
    have hedges : triEdges (mkTri e1) = triEdges (mkTri e2) := by rw [heq]
    dsimp [mkTri] at hedges
    rw [canonTri_edges, canonTri_edges] at hedges
    rcases hB_sub e1 (Finset.mem_filter.mp he1).1 with ⟨h11, h12, _⟩
    rcases hB_sub e2 (Finset.mem_filter.mp he2).1 with ⟨h21, h22, _⟩
    have hmem : (e1.2, e1.1) ∈ ({(e2.2, e2.1), (e2.1, vr), (vr, e2.2)} : Finset _) := by
      rw [← hedges]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hA, hB⟩ | ⟨_, hB⟩ | ⟨hA, _⟩
    · exact Prod.ext hB hA
    · rw [hB] at h11; dsimp [vr] at h11; omega
    · rw [hA] at h12; dsimp [vr] at h12; omega
  have hsupp_top : ∀ x : Fin m, x.1 < r + 1 → 0 ≤ det2 (q vr - q w_top) (q x - q w_top) := by
    intro x hx
    rcases eq_or_lt_of_le (by omega : x.1 ≤ r) with hxr | hx_lt
    · have : x = vr := Fin.ext hxr
      subst this; dsimp [det2]; ring_nf; exact le_rfl
    · have hxS : x ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lt⟩
      have hslp_le : slp x ≤ slp w_top := hw_top_max x hxS
      have hid : det2 (q vr - q w_top) (q x - q w_top) = -det2 (q x - q w_top) (q vr - q w_top) := by
        dsimp [det2]; ring
      rw [hid, det2_vr_slope w_top x hw_top_lt hx_lt]
      have hp : 0 ≤ ((q vr) 0 - (q w_top) 0) * ((q vr) 0 - (q x) 0) :=
        mul_nonneg (hdx_pos w_top hw_top_lt).le (hdx_pos x hx_lt).le
      have : 0 ≤ slp w_top - slp x := by linarith
      nlinarith
  have hsupp_bot : ∀ x : Fin m, x.1 < r + 1 → 0 ≤ det2 (q w_bot - q vr) (q x - q vr) := by
    intro x hx
    rcases eq_or_lt_of_le (by omega : x.1 ≤ r) with hxr | hx_lt
    · have : x = vr := Fin.ext hxr
      subst this; simp [det2]
    · have hxS : x ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lt⟩
      have hslp_ge : slp w_bot ≤ slp x := hw_bot_min x hxS
      have hid : det2 (q w_bot - q vr) (q x - q vr) = det2 (q x - q w_bot) (q vr - q w_bot) := by
        dsimp [det2]; ring
      rw [hid, det2_vr_slope w_bot x hw_bot_lt hx_lt]
      have hp : 0 ≤ ((q vr) 0 - (q w_bot) 0) * ((q vr) 0 - (q x) 0) :=
        mul_nonneg (hdx_pos w_bot hw_bot_lt).le (hdx_pos x hx_lt).le
      have : 0 ≤ slp x - slp w_bot := by linarith
      nlinarith
  have hdisj_old_new : ∀ t1 ∈ F, ∀ e ∈ B_vis, ∀ p : P2,
      ¬ (openTriPt (q t1.1) (q t1.2.1) (q t1.2.2) p ∧
         openTriPt (q (mkTri e).1) (q (mkTri e).2.1) (q (mkTri e).2.2) p) := by
    intro t1 ht1 e he p ⟨hp1, hp2⟩
    dsimp [mkTri] at hp2
    rw [canonTri_open] at hp2
    have hside_neg : det2 (q e.2 - q e.1) (p - q e.1) < 0 := by
      have h1 := hp2.1
      dsimp [det2] at h1 ⊢; linarith
    rcases openTriPt_barycentric (hV.orient t1 ht1) hp1 with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    rcases hF_sub t1 ht1 with ⟨hx1, hx2, hx3⟩
    have heB := (Finset.mem_filter.mp he).1
    have s1 := hB_supp e heB t1.1 hx1
    have s2 := hB_supp e heB t1.2.1 hx2
    have s3 := hB_supp e heB t1.2.2 hx3
    have hid : det2 (q e.2 - q e.1) ((α • q t1.1 + β • q t1.2.1 + γ • q t1.2.2) - q e.1) =
        α * det2 (q e.2 - q e.1) (q t1.1 - q e.1) +
        β * det2 (q e.2 - q e.1) (q t1.2.1 - q e.1) +
        γ * det2 (q e.2 - q e.1) (q t1.2.2 - q e.1) := by
      dsimp [det2]
      change ((q e.2).ofLp 0 - (q e.1).ofLp 0) *
          ((α * (q t1.1).ofLp 1 + β * (q t1.2.1).ofLp 1 + γ * (q t1.2.2).ofLp 1) - (q e.1).ofLp 1) -
        ((q e.2).ofLp 1 - (q e.1).ofLp 1) *
          ((α * (q t1.1).ofLp 0 + β * (q t1.2.1).ofLp 0 + γ * (q t1.2.2).ofLp 0) - (q e.1).ofLp 0) = _
      have hγ_eq : γ = 1 - α - β := by linarith
      rw [hγ_eq]
      ring
    rw [hid] at hside_neg
    have h_nn : 0 ≤ α * det2 (q e.2 - q e.1) (q t1.1 - q e.1) +
        β * det2 (q e.2 - q e.1) (q t1.2.1 - q e.1) +
        γ * det2 (q e.2 - q e.1) (q t1.2.2 - q e.1) :=
      add_nonneg (add_nonneg (mul_nonneg hα.le s1) (mul_nonneg hβ.le s2)) (mul_nonneg hγ.le s3)
    linarith
  have hdisj_new_new : ∀ e1 ∈ B_vis, ∀ e2 ∈ B_vis, e1 ≠ e2 → ∀ p : P2,
      ¬ (openTriPt (q (mkTri e1).1) (q (mkTri e1).2.1) (q (mkTri e1).2.2) p ∧
         openTriPt (q (mkTri e2).1) (q (mkTri e2).2.1) (q (mkTri e2).2.2) p) := by
    intro e1 he1 e2 he2 hne p ⟨hp1, hp2⟩
    dsimp [mkTri] at hp1 hp2
    rw [canonTri_open] at hp1 hp2
    have ho1 : 0 < det2 (q e1.1 - q e1.2) (q vr - q e1.2) := by
      have := (Finset.mem_filter.mp he1).2; dsimp [det2] at this ⊢; linarith
    have ho2 : 0 < det2 (q e2.1 - q e2.2) (q vr - q e2.2) := by
      have := (Finset.mem_filter.mp he2).2; dsimp [det2] at this ⊢; linarith
    rcases openTriPt_barycentric ho1 hp1 with ⟨α1, β1, γ1, hα1, hβ1, hγ1, hsum1, hp_eq1⟩
    rcases openTriPt_barycentric ho2 hp2 with ⟨α2, β2, γ2, hα2, hβ2, hγ2, hsum2, hp_eq2⟩
    set t1 := α1 + β1
    set t2 := α2 + β2
    have ht1_pos : 0 < t1 := by dsimp [t1]; linarith
    have ht2_pos : 0 < t2 := by dsimp [t2]; linarith
    set p1 : P2 := (α1 / t1) • q e1.2 + (β1 / t1) • q e1.1
    set p2 : P2 := (α2 / t2) • q e2.2 + (β2 / t2) • q e2.1
    have hray1 : p - q vr = t1 • (p1 - q vr) := by
      rw [hp_eq1]
      apply p2_ext
      · change (α1 * (q e1.2).ofLp 0 + β1 * (q e1.1).ofLp 0 + γ1 * (q vr).ofLp 0) - (q vr).ofLp 0 =
          t1 * (((α1 / t1) * (q e1.2).ofLp 0 + (β1 / t1) * (q e1.1).ofLp 0) - (q vr).ofLp 0)
        have hγ1_eq : γ1 = 1 - t1 := by dsimp [t1]; linarith
        rw [hγ1_eq]; field_simp [ht1_pos.ne']; ring
      · change (α1 * (q e1.2).ofLp 1 + β1 * (q e1.1).ofLp 1 + γ1 * (q vr).ofLp 1) - (q vr).ofLp 1 =
          t1 * (((α1 / t1) * (q e1.2).ofLp 1 + (β1 / t1) * (q e1.1).ofLp 1) - (q vr).ofLp 1)
        have hγ1_eq : γ1 = 1 - t1 := by dsimp [t1]; linarith
        rw [hγ1_eq]; field_simp [ht1_pos.ne']; ring
    have hray2 : p - q vr = t2 • (p2 - q vr) := by
      rw [hp_eq2]
      apply p2_ext
      · change (α2 * (q e2.2).ofLp 0 + β2 * (q e2.1).ofLp 0 + γ2 * (q vr).ofLp 0) - (q vr).ofLp 0 =
          t2 * (((α2 / t2) * (q e2.2).ofLp 0 + (β2 / t2) * (q e2.1).ofLp 0) - (q vr).ofLp 0)
        have hγ2_eq : γ2 = 1 - t2 := by dsimp [t2]; linarith
        rw [hγ2_eq]; field_simp [ht2_pos.ne']; ring
      · change (α2 * (q e2.2).ofLp 1 + β2 * (q e2.1).ofLp 1 + γ2 * (q vr).ofLp 1) - (q vr).ofLp 1 =
          t2 * (((α2 / t2) * (q e2.2).ofLp 1 + (β2 / t2) * (q e2.1).ofLp 1) - (q vr).ofLp 1)
        have hγ2_eq : γ2 = 1 - t2 := by dsimp [t2]; linarith
        rw [hγ2_eq]; field_simp [ht2_pos.ne']; ring
    have he1B := (Finset.mem_filter.mp he1).1
    have he2B := (Finset.mem_filter.mp he2).1
    rcases hB_sub e1 he1B with ⟨he1_1, he1_2, he1_ne⟩
    rcases hB_sub e2 he2B with ⟨he2_1, he2_2, he2_ne⟩
    have hp1_on_e1 : det2 (q e1.2 - q e1.1) (p1 - q e1.1) = 0 := by
      dsimp [p1, det2]
      change ((q e1.2).ofLp 0 - (q e1.1).ofLp 0) *
          (((α1 / t1) * (q e1.2).ofLp 1 + (β1 / t1) * (q e1.1).ofLp 1) - (q e1.1).ofLp 1) -
        ((q e1.2).ofLp 1 - (q e1.1).ofLp 1) *
          (((α1 / t1) * (q e1.2).ofLp 0 + (β1 / t1) * (q e1.1).ofLp 0) - (q e1.1).ofLp 0) = 0
      have h_ab : α1 + β1 = t1 := rfl
      field_simp [ht1_pos.ne']
      linear_combination ((q e1.2).ofLp 0 - (q e1.1).ofLp 0) * (q e1.1).ofLp 1 * h_ab -
        ((q e1.2).ofLp 1 - (q e1.1).ofLp 1) * (q e1.1).ofLp 0 * h_ab
    have hp2_on_e2 : det2 (q e2.2 - q e2.1) (p2 - q e2.1) = 0 := by
      dsimp [p2, det2]
      change ((q e2.2).ofLp 0 - (q e2.1).ofLp 0) *
          (((α2 / t2) * (q e2.2).ofLp 1 + (β2 / t2) * (q e2.1).ofLp 1) - (q e2.1).ofLp 1) -
        ((q e2.2).ofLp 1 - (q e2.1).ofLp 1) *
          (((α2 / t2) * (q e2.2).ofLp 0 + (β2 / t2) * (q e2.1).ofLp 0) - (q e2.1).ofLp 0) = 0
      have h_ab : α2 + β2 = t2 := rfl
      field_simp [ht2_pos.ne']
      linear_combination ((q e2.2).ofLp 0 - (q e2.1).ofLp 0) * (q e2.1).ofLp 1 * h_ab -
        ((q e2.2).ofLp 1 - (q e2.1).ofLp 1) * (q e2.1).ofLp 0 * h_ab
    have hp2_supp_e1 : det2 (q e1.2 - q e1.1) (p2 - q e1.1) =
        (α2 / t2) * det2 (q e1.2 - q e1.1) (q e2.2 - q e1.1) +
        (β2 / t2) * det2 (q e1.2 - q e1.1) (q e2.1 - q e1.1) := by
      dsimp [p2, det2]
      change ((q e1.2).ofLp 0 - (q e1.1).ofLp 0) *
          (((α2 / t2) * (q e2.2).ofLp 1 + (β2 / t2) * (q e2.1).ofLp 1) - (q e1.1).ofLp 1) -
        ((q e1.2).ofLp 1 - (q e1.1).ofLp 1) *
          (((α2 / t2) * (q e2.2).ofLp 0 + (β2 / t2) * (q e2.1).ofLp 0) - (q e1.1).ofLp 0) = _
      have h_ab : α2 + β2 = t2 := rfl
      field_simp [ht2_pos.ne']
      linear_combination ((q e1.2).ofLp 0 - (q e1.1).ofLp 0) * (q e1.1).ofLp 1 * h_ab -
        ((q e1.2).ofLp 1 - (q e1.1).ofLp 1) * (q e1.1).ofLp 0 * h_ab
    have hp1_supp_e2 : det2 (q e2.2 - q e2.1) (p1 - q e2.1) =
        (α1 / t1) * det2 (q e2.2 - q e2.1) (q e1.2 - q e2.1) +
        (β1 / t1) * det2 (q e2.2 - q e2.1) (q e1.1 - q e2.1) := by
      dsimp [p1, det2]
      change ((q e2.2).ofLp 0 - (q e2.1).ofLp 0) *
          (((α1 / t1) * (q e1.2).ofLp 1 + (β1 / t1) * (q e1.1).ofLp 1) - (q e2.1).ofLp 1) -
        ((q e2.2).ofLp 1 - (q e2.1).ofLp 1) *
          (((α1 / t1) * (q e1.2).ofLp 0 + (β1 / t1) * (q e1.1).ofLp 0) - (q e2.1).ofLp 0) = _
      have h_ab : α1 + β1 = t1 := rfl
      field_simp [ht1_pos.ne']
      linear_combination ((q e2.2).ofLp 0 - (q e2.1).ofLp 0) * (q e2.1).ofLp 1 * h_ab -
        ((q e2.2).ofLp 1 - (q e2.1).ofLp 1) * (q e2.1).ofLp 0 * h_ab
    have hp2_ge0 : 0 ≤ det2 (q e1.2 - q e1.1) (p2 - q e1.1) := by
      rw [hp2_supp_e1]
      exact add_nonneg (mul_nonneg (div_nonneg hα2.le ht2_pos.le) (hB_supp e1 he1B e2.2 he2_2))
        (mul_nonneg (div_nonneg hβ2.le ht2_pos.le) (hB_supp e1 he1B e2.1 he2_1))
    have hp1_ge0 : 0 ≤ det2 (q e2.2 - q e2.1) (p1 - q e2.1) := by
      rw [hp1_supp_e2]
      exact add_nonneg (mul_nonneg (div_nonneg hα1.le ht1_pos.le) (hB_supp e2 he2B e1.2 he1_2))
        (mul_nonneg (div_nonneg hβ1.le ht1_pos.le) (hB_supp e2 he2B e1.1 he1_1))
    have hray_eq : t1 • (p1 - q vr) = t2 • (p2 - q vr) := hray1.symm.trans hray2
    have ht_eq : t1 = t2 := by
      have h1 : t2 * det2 (q e1.2 - q e1.1) (p2 - q e1.1) =
          (t2 - t1) * det2 (q e1.2 - q e1.1) (q vr - q e1.1) + t1 * det2 (q e1.2 - q e1.1) (p1 - q e1.1) := by
        have h0 := congrArg (fun v : P2 => v.ofLp 0) hray_eq
        have h1' := congrArg (fun v : P2 => v.ofLp 1) hray_eq
        change t1 * (p1.ofLp 0 - (q vr).ofLp 0) = t2 * (p2.ofLp 0 - (q vr).ofLp 0) at h0
        change t1 * (p1.ofLp 1 - (q vr).ofLp 1) = t2 * (p2.ofLp 1 - (q vr).ofLp 1) at h1'
        dsimp [det2]
        linear_combination -((q e1.2).ofLp 0 - (q e1.1).ofLp 0) * h1' + ((q e1.2).ofLp 1 - (q e1.1).ofLp 1) * h0
      have h2 : t1 * det2 (q e2.2 - q e2.1) (p1 - q e2.1) =
          (t1 - t2) * det2 (q e2.2 - q e2.1) (q vr - q e2.1) + t2 * det2 (q e2.2 - q e2.1) (p2 - q e2.1) := by
        have h0 := congrArg (fun v : P2 => v.ofLp 0) hray_eq
        have h1' := congrArg (fun v : P2 => v.ofLp 1) hray_eq
        change t1 * (p1.ofLp 0 - (q vr).ofLp 0) = t2 * (p2.ofLp 0 - (q vr).ofLp 0) at h0
        change t1 * (p1.ofLp 1 - (q vr).ofLp 1) = t2 * (p2.ofLp 1 - (q vr).ofLp 1) at h1'
        dsimp [det2]
        linear_combination ((q e2.2).ofLp 0 - (q e2.1).ofLp 0) * h1' - ((q e2.2).ofLp 1 - (q e2.1).ofLp 1) * h0
      rw [hp1_on_e1, mul_zero, add_zero] at h1
      rw [hp2_on_e2, mul_zero, add_zero] at h2
      have hvis1 := (Finset.mem_filter.mp he1).2
      have hvis2 := (Finset.mem_filter.mp he2).2
      have hnn1 : 0 ≤ det2 (q e1.2 - q e1.1) (q vr - q e1.1) * (t2 - t1) := by
        rw [mul_comm, ← h1]; exact mul_nonneg ht2_pos.le hp2_ge0
      have hnn2 : 0 ≤ det2 (q e2.2 - q e2.1) (q vr - q e2.1) * (t1 - t2) := by
        rw [mul_comm, ← h2]; exact mul_nonneg ht1_pos.le hp1_ge0
      have hle1 : t2 - t1 ≤ 0 := nonpos_of_mul_nonneg_right hnn1 hvis1
      have hle2 : t1 - t2 ≤ 0 := nonpos_of_mul_nonneg_right hnn2 hvis2
      linarith
    have hp12_eq : p1 = p2 := by
      rw [ht_eq] at hray_eq
      have := smul_right_injective P2 ht2_pos.ne' hray_eq
      exact sub_left_injective this
    rw [← hp12_eq, hp1_on_e1] at hp2_supp_e1
    have hw_a2_pos : 0 < α2 / t2 := div_pos hα2 ht2_pos
    have hw_b2_pos : 0 < β2 / t2 := div_pos hβ2 ht2_pos
    have hs_22 := hB_supp e1 he1B e2.2 he2_2
    have hs_21 := hB_supp e1 he1B e2.1 he2_1
    have ht1_nn := mul_nonneg hw_a2_pos.le hs_22
    have ht2_nn := mul_nonneg hw_b2_pos.le hs_21
    have hd_22 : det2 (q e1.2 - q e1.1) (q e2.2 - q e1.1) = 0 := by
      have : (α2 / t2) * det2 (q e1.2 - q e1.1) (q e2.2 - q e1.1) = 0 :=
        le_antisymm (by linarith) ht1_nn
      exact (mul_eq_zero.mp this).resolve_left hw_a2_pos.ne'
    have hd_21 : det2 (q e1.2 - q e1.1) (q e2.1 - q e1.1) = 0 := by
      have : (β2 / t2) * det2 (q e1.2 - q e1.1) (q e2.1 - q e1.1) = 0 :=
        le_antisymm (by linarith) ht2_nn
      exact (mul_eq_zero.mp this).resolve_left hw_b2_pos.ne'
    have m22 : e2.2 = e1.1 ∨ e2.2 = e1.2 := by
      by_contra h
      rcases not_or.mp h with ⟨n1, n2⟩
      exact hq_nocol e1.1 e1.2 e2.2 he1_ne (Ne.symm n2) (Ne.symm n1) hd_22
    have m21 : e2.1 = e1.1 ∨ e2.1 = e1.2 := by
      by_contra h
      rcases not_or.mp h with ⟨n1, n2⟩
      exact hq_nocol e1.1 e1.2 e2.1 he1_ne (Ne.symm n2) (Ne.symm n1) hd_21
    have hslp1 := hvis_slp e1 he1
    have hslp2 := hvis_slp e2 he2
    rcases m21 with hA | hA <;> rcases m22 with hB | hB
    · exact he2_ne (hA.trans hB.symm)
    · exact hne (Prod.ext hA.symm hB.symm)
    · rw [hA, hB] at hslp2; linarith
    · exact he2_ne (hA.trans hB.symm)
  have hcard_Fnew : ∀ d : Fin m × Fin m,
      (F_new.filter (fun t => d ∈ triEdges t)).card =
      if d.1.1 < r ∧ d.2.1 < r then (if d.swap ∈ B_vis then 1 else 0)
      else if d.2 = vr then outV d.1
      else if d.1 = vr then inV d.2
      else 0 := by
    intro ⟨u, v⟩
    dsimp [F_new]
    rw [Finset.filter_image, Finset.card_image_of_injOn (hmk_inj.mono (Finset.filter_subset _ _))]
    have hmem_edges : ∀ e ∈ B_vis,
        (u, v) ∈ triEdges (mkTri e) ↔ (u = e.2 ∧ v = e.1) ∨ (u = e.1 ∧ v = vr) ∨ (u = vr ∧ v = e.2) := by
      intro e _
      dsimp [mkTri]
      rw [canonTri_edges]
      simp [Prod.mk.injEq]
    by_cases huv_lt : u.1 < r ∧ v.1 < r
    · rw [if_pos huv_lt]
      have huv_vr1 : v ≠ vr := by intro h; rw [h] at huv_lt; dsimp [vr] at huv_lt; omega
      have huv_vr2 : u ≠ vr := by intro h; rw [h] at huv_lt; dsimp [vr] at huv_lt; omega
      have hfilt_eq : B_vis.filter (fun e => (u, v) ∈ triEdges (mkTri e)) =
          if (v, u) ∈ B_vis then {(v, u)} else ∅ := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨habV, hmem⟩
          rw [hmem_edges (a, b) habV] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · rw [if_pos habV]; exact Finset.mem_singleton_self _
          · exact absurd h huv_vr1
          · exact absurd h huv_vr2
        · intro h
          split_ifs at h with hvu
          · rw [Finset.mem_singleton.mp h]
            exact ⟨hvu, (hmem_edges (v, u) hvu).mpr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact absurd h (Finset.notMem_empty _)
      rw [hfilt_eq]
      split_ifs <;> simp
    · rw [if_neg huv_lt]
      by_cases hv_vr : v = vr
      · rw [if_pos hv_vr]
        subst hv_vr
        by_cases hu_vr : u = vr
        · subst hu_vr
          have h1 : (B_vis.filter (fun e => (vr, vr) ∈ triEdges (mkTri e))) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e hm
            rcases Finset.mem_filter.mp hm with ⟨he, hmem⟩
            rcases hB_sub e (Finset.mem_filter.mp he).1 with ⟨h1, h2, _⟩
            rw [hmem_edges e he] at hmem
            rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
            · rw [← h] at h1; dsimp [vr] at h1; omega
            · rw [← h] at h1; dsimp [vr] at h1; omega
            · rw [← h] at h2; dsimp [vr] at h2; omega
          have h2 : outV vr = 0 := by
            dsimp [outV]; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heV, he1⟩
            have := (hB_sub e (Finset.mem_filter.mp heV).1).1
            rw [he1] at this; dsimp [vr] at this; omega
          rw [h1, Finset.card_empty, h2]
        · dsimp [outV]
          congr 1; ext e
          simp only [Finset.mem_filter]
          refine and_congr_right (fun he => ?_)
          rw [hmem_edges e he]
          rcases hB_sub e (Finset.mem_filter.mp he).1 with ⟨h1, h2, _⟩
          have ne1 : e.1 ≠ vr := by intro h; rw [h] at h1; dsimp [vr] at h1; omega
          have ne2 : e.2 ≠ vr := by intro h; rw [h] at h2; dsimp [vr] at h2; omega
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
            · exact absurd h.symm ne1
            · exact h.symm
            · exact absurd h hu_vr
          · intro h; exact Or.inr (Or.inl ⟨h.symm, rfl⟩)
      · rw [if_neg hv_vr]
        by_cases hu_vr : u = vr
        · rw [if_pos hu_vr]
          subst hu_vr
          dsimp [inV]
          congr 1; ext e
          simp only [Finset.mem_filter]
          refine and_congr_right (fun he => ?_)
          rw [hmem_edges e he]
          rcases hB_sub e (Finset.mem_filter.mp he).1 with ⟨h1, h2, _⟩
          have ne1 : e.1 ≠ vr := by intro h; rw [h] at h1; dsimp [vr] at h1; omega
          have ne2 : e.2 ≠ vr := by intro h; rw [h] at h2; dsimp [vr] at h2; omega
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
            · exact absurd h.symm ne2
            · exact absurd h.symm ne1
            · exact h.symm
          · intro h; exact Or.inr (Or.inr ⟨rfl, h.symm⟩)
        · rw [if_neg hu_vr, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heV, hmem⟩
          rcases hB_sub e (Finset.mem_filter.mp heV).1 with ⟨h1, h2, _⟩
          rw [hmem_edges e heV] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · exact huv_lt ⟨h2, h1⟩
          · exact hv_vr h
          · exact hu_vr h
  have hcard_Fold_outside : ∀ d : Fin m × Fin m, ¬ (d.1.1 < r ∧ d.2.1 < r) →
      (F.filter (fun t => d ∈ triEdges t)).card = 0 := by
    intro ⟨u, v⟩ hnot
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htF, hmem⟩
    rcases hF_sub t htF with ⟨h1, h2, h3⟩
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hnot ⟨by assumption, by assumption⟩
  have hcard_Fprime : ∀ d : Fin m × Fin m,
      (F'.filter (fun t => d ∈ triEdges t)).card =
      (F.filter (fun t => d ∈ triEdges t)).card + (F_new.filter (fun t => d ∈ triEdges t)).card := by
    intro d
    dsimp [F']
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hF_disj_Fnew)]
  have htop_not_Bkeep : (w_top, vr) ∉ B_keep := by
    intro h; have := (hB_sub _ (Finset.mem_filter.mp h).1).2.1; dsimp [vr] at this; omega
  have hbot_not_Bkeep : (vr, w_bot) ∉ B_keep := by
    intro h; have := (hB_sub _ (Finset.mem_filter.mp h).1).1; dsimp [vr] at this; omega
  have htop_ne_bot_edge : (w_top, vr) ≠ (vr, w_bot) := by
    intro h; injection h with h1 _; rw [h1] at hw_top_lt; dsimp [vr] at hw_top_lt; omega
  have hB'_card : B'.card = B_keep.card + 2 := by
    dsimp [B']
    rw [Finset.card_insert_of_notMem (by simp [htop_ne_bot_edge, htop_not_Bkeep]),
      Finset.card_insert_of_notMem hbot_not_Bkeep]
  refine ⟨⟨F', B', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro t ht
    rcases Finset.mem_union.mp ht with htF | htN
    · rcases hF_sub t htF with ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by omega⟩
    · rcases Finset.mem_image.mp htN with ⟨e, he, rfl⟩
      rcases hB_sub e (Finset.mem_filter.mp he).1 with ⟨h1, h2, _⟩
      dsimp [mkTri, canonTri]
      split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp [vr] <;> omega
  ·
    intro e he
    simp only [B', Finset.mem_insert] at he
    rcases he with rfl | rfl | heK
    · dsimp only; exact ⟨by omega, by dsimp [vr]; omega, by intro h; rw [h] at hw_top_lt; dsimp [vr] at hw_top_lt; omega⟩
    · dsimp only; exact ⟨by dsimp [vr]; omega, by omega, by intro h; rw [← h] at hw_bot_lt; dsimp [vr] at hw_bot_lt; omega⟩
    · rcases hB_sub e (Finset.mem_filter.mp heK).1 with ⟨h1, h2, hne⟩
      exact ⟨by omega, by omega, hne⟩
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_union.mp ht with htF | htN
      · exact hV.canon t htF
      · rcases Finset.mem_image.mp htN with ⟨e, he, rfl⟩; exact hmk_canon e he
    · intro t ht
      rcases Finset.mem_union.mp ht with htF | htN
      · exact hV.orient t htF
      · rcases Finset.mem_image.mp htN with ⟨e, he, rfl⟩; exact hmk_orient e he
    · intro t1 ht1 t2 ht2 hne p ⟨hp1, hp2⟩
      rcases Finset.mem_union.mp ht1 with ht1F | ht1N <;> rcases Finset.mem_union.mp ht2 with ht2F | ht2N
      · exact hV.disj t1 ht1F t2 ht2F hne p ⟨hp1, hp2⟩
      · rcases Finset.mem_image.mp ht2N with ⟨e2, he2, rfl⟩
        exact hdisj_old_new t1 ht1F e2 he2 p ⟨hp1, hp2⟩
      · rcases Finset.mem_image.mp ht1N with ⟨e1, he1, rfl⟩
        exact hdisj_old_new t2 ht2F e1 he1 p ⟨hp2, hp1⟩
      · rcases Finset.mem_image.mp ht1N with ⟨e1, he1, rfl⟩
        rcases Finset.mem_image.mp ht2N with ⟨e2, he2, rfl⟩
        exact hdisj_new_new e1 he1 e2 he2 (fun h => hne (congrArg mkTri h)) p ⟨hp1, hp2⟩
    ·
      intro d
      rw [hcard_Fprime, hcard_Fnew]
      by_cases hlt : d.1.1 < r ∧ d.2.1 < r
      · rw [if_pos hlt]
        by_cases hsw : d.swap ∈ B_vis
        · rw [if_pos hsw]
          have hd_zero : (F.filter (fun t => d ∈ triEdges t)).card = 0 := by
            have := (hV.edge_bdry d.swap (Finset.mem_filter.mp hsw).1).2
            rwa [Prod.swap_swap] at this
          omega
        · rw [if_neg hsw, add_zero]; exact hV.edge_le_one d
      · rw [if_neg hlt, hcard_Fold_outside d hlt, zero_add]
        split_ifs with h1 h2
        · exact le_trans (Nat.le_add_right _ _) (hdeg_le d.1).2
        · have := (hdeg_le d.2).1; have := (hdeg_le d.2).2; omega
        · omega
    ·
      intro e he
      simp only [B', Finset.mem_insert] at he
      rcases he with rfl | rfl | heK
      ·
        have hnot1 : ¬ (w_top.1 < r ∧ vr.1 < r) := by dsimp [vr]; omega
        have hnot2 : ¬ (vr.1 < r ∧ w_top.1 < r) := by dsimp [vr]; omega
        have hw_ne_vr : w_top ≠ vr := by intro h; rw [h] at hw_top_lt; dsimp [vr] at hw_top_lt; omega
        rw [hcard_Fprime, hcard_Fold_outside _ hnot1, zero_add, hcard_Fnew, if_neg hnot1, if_pos rfl, houtV_top]
        dsimp [Prod.swap]
        rw [hcard_Fprime, hcard_Fold_outside _ hnot2, zero_add, hcard_Fnew, if_neg hnot2, if_neg hw_ne_vr, if_pos rfl, hinV_top]
        exact ⟨rfl, rfl⟩
      ·
        have hnot1 : ¬ (vr.1 < r ∧ w_bot.1 < r) := by dsimp [vr]; omega
        have hnot2 : ¬ (w_bot.1 < r ∧ vr.1 < r) := by dsimp [vr]; omega
        have hw_ne_vr : w_bot ≠ vr := by intro h; rw [h] at hw_bot_lt; dsimp [vr] at hw_bot_lt; omega
        rw [hcard_Fprime, hcard_Fold_outside _ hnot1, zero_add, hcard_Fnew, if_neg hnot1, if_neg hw_ne_vr, if_pos rfl, hinV_bot]
        dsimp [Prod.swap]
        rw [hcard_Fprime, hcard_Fold_outside _ hnot2, zero_add, hcard_Fnew, if_neg hnot2, if_pos rfl, houtV_bot]
        exact ⟨rfl, rfl⟩
      ·
        have heB := (Finset.mem_filter.mp heK).1
        rcases hB_sub e heB with ⟨h1, h2, _⟩
        have hlt1 : e.1.1 < r ∧ e.2.1 < r := ⟨h1, h2⟩
        have hlt2 : e.swap.1.1 < r ∧ e.swap.2.1 < r := ⟨h2, h1⟩
        have hsw_not_vis : e.swap ∉ B_vis := fun h => hB_no_rev e.1 e.2 heB (Finset.mem_filter.mp h).1
        have he_not_vis : e ∉ B_vis := Finset.disjoint_left.mp hB_part.2 |> fun f => fun h => f h heK
        rw [hcard_Fprime, hcard_Fnew, if_pos hlt1, if_neg hsw_not_vis, add_zero, (hV.edge_bdry e heB).1]
        rw [hcard_Fprime, hcard_Fnew, if_pos hlt2, Prod.swap_swap, if_neg he_not_vis, add_zero, (hV.edge_bdry e heB).2]
        exact ⟨rfl, rfl⟩
    ·
      intro e he_notB' hsw_notB'
      simp only [B', Finset.mem_insert, not_or] at he_notB' hsw_notB'
      rcases he_notB' with ⟨he_ne_top, he_ne_bot, he_notK⟩
      rcases hsw_notB' with ⟨hsw_ne_top, hsw_ne_bot, hsw_notK⟩
      rw [hcard_Fprime, hcard_Fprime, hcard_Fnew, hcard_Fnew]
      by_cases hlt : e.1.1 < r ∧ e.2.1 < r
      · have hlt_sw : e.swap.1.1 < r ∧ e.swap.2.1 < r := ⟨hlt.2, hlt.1⟩
        rw [if_pos hlt, if_pos hlt_sw, Prod.swap_swap]
        by_cases heV : e ∈ B_vis
        · have heB := (Finset.mem_filter.mp heV).1
          have hsw_notV : e.swap ∉ B_vis := fun h => hB_no_rev e.1 e.2 heB (Finset.mem_filter.mp h).1
          rw [if_neg hsw_notV, if_pos heV, (hV.edge_bdry e heB).1, (hV.edge_bdry e heB).2]
        · by_cases hswV : e.swap ∈ B_vis
          · have hswB := (Finset.mem_filter.mp hswV).1
            rw [if_pos hswV, if_neg heV, (hV.edge_bdry e.swap hswB).1]
            have h0 := (hV.edge_bdry e.swap hswB).2
            rw [Prod.swap_swap] at h0; rw [h0]
          · rw [if_neg hswV, if_neg heV, add_zero, add_zero]
            have he_notB : e ∉ B := by rw [hB_part.1, Finset.mem_union]; exact not_or.mpr ⟨heV, he_notK⟩
            have hsw_notB : e.swap ∉ B := by rw [hB_part.1, Finset.mem_union]; exact not_or.mpr ⟨hswV, hsw_notK⟩
            exact hV.edge_int e he_notB hsw_notB
      · have hlt_sw : ¬ (e.swap.1.1 < r ∧ e.swap.2.1 < r) := fun h => hlt ⟨h.2, h.1⟩
        rw [if_neg hlt, if_neg hlt_sw, hcard_Fold_outside e hlt, hcard_Fold_outside e.swap hlt_sw, zero_add, zero_add]
        rcases e with ⟨u, v⟩
        dsimp [Prod.swap] at *
        by_cases hv : v = vr
        · subst hv
          by_cases hu : u = vr
          · subst hu
            simp only [ite_true]
          · simp only [ite_true, hu, ite_false]
            have hu_ne_top : u ≠ w_top := fun h => he_ne_top (Prod.ext h rfl)
            have hu_ne_bot : u ≠ w_bot := fun h => hsw_ne_bot (Prod.ext rfl h)
            exact (hother_eq u hu_ne_top hu_ne_bot).1.symm
        · by_cases hu : u = vr
          · subst hu
            simp only [hv, ite_false, ite_true]
            have hv_ne_bot : v ≠ w_bot := fun h => he_ne_bot (Prod.ext rfl h)
            have hv_ne_top : v ≠ w_top := fun h => hsw_ne_top (Prod.ext h rfl)
            exact (hother_eq v hv_ne_top hv_ne_bot).1
          · simp [hv, hu]
  ·
    intro w
    have hinB' : (B'.filter (fun e => e.2 = w)).card =
        (if vr = w then 1 else 0) + (if w_bot = w then 1 else 0) + inK w := by
      dsimp only [B', inK]
      rw [Finset.filter_insert, Finset.filter_insert]
      dsimp only
      by_cases h1 : vr = w <;> by_cases h2 : w_bot = w
      · exfalso; rw [← h1] at h2; rw [h2] at hw_bot_lt; dsimp [vr] at hw_bot_lt; omega
      · subst h1
        simp only [ite_true, h2, ite_false]
        have hnot : (w_top, vr) ∉ B_keep.filter (fun e => e.2 = vr) := fun h => htop_not_Bkeep (Finset.mem_filter.mp h).1
        rw [Finset.card_insert_of_notMem hnot]; omega
      · subst h2
        simp only [h1, ite_false, ite_true]
        have hnot : (vr, w_bot) ∉ B_keep.filter (fun e => e.2 = w_bot) := fun h => hbot_not_Bkeep (Finset.mem_filter.mp h).1
        rw [Finset.card_insert_of_notMem hnot]; omega
      · simp only [h1, h2, ite_false]; omega
    have houtB' : (B'.filter (fun e => e.1 = w)).card =
        (if w_top = w then 1 else 0) + (if vr = w then 1 else 0) + outK w := by
      dsimp only [B', outK]
      rw [Finset.filter_insert, Finset.filter_insert]
      dsimp only
      by_cases h1 : w_top = w <;> by_cases h2 : vr = w
      · exfalso; rw [← h2] at h1; rw [h1] at hw_top_lt; dsimp [vr] at hw_top_lt; omega
      · subst h1
        simp only [ite_true, h2, ite_false]
        have hnot : (w_top, vr) ∉ B_keep.filter (fun e => e.1 = w_top) := fun h => htop_not_Bkeep (Finset.mem_filter.mp h).1
        rw [Finset.card_insert_of_notMem hnot]; omega
      · subst h2
        simp only [h1, ite_false, ite_true]
        have hnot : (vr, w_bot) ∉ B_keep.filter (fun e => e.1 = vr) := fun h => hbot_not_Bkeep (Finset.mem_filter.mp h).1
        rw [Finset.card_insert_of_notMem hnot]; omega
      · simp only [h1, h2, ite_false]; omega
    rw [hinB', houtB']
    by_cases hw_vr : vr = w
    · subst hw_vr
      have hinK_vr : inK vr = 0 := by
        dsimp [inK]; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; have := (hB_sub x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2.1
        rw [(Finset.mem_filter.mp hx).2] at this; dsimp [vr] at this; omega
      have houtK_vr : outK vr = 0 := by
        dsimp [outK]; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; have := (hB_sub x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
        rw [(Finset.mem_filter.mp hx).2] at this; dsimp [vr] at this; omega
      have hbot_ne_vr : w_bot ≠ vr := by intro h; rw [h] at hw_bot_lt; dsimp [vr] at hw_bot_lt; omega
      have htop_ne_vr : w_top ≠ vr := by intro h; rw [h] at hw_top_lt; dsimp [vr] at hw_top_lt; omega
      simp [hbot_ne_vr, htop_ne_vr, hinK_vr, houtK_vr]
    · by_cases hw_t : w_top = w
      · subst hw_t
        simp [hw_vr, htop_ne_bot.symm, hinK_top, houtK_top]
      · by_cases hw_b : w_bot = w
        · subst hw_b
          simp [hw_vr, htop_ne_bot, hinK_bot, houtK_bot]
        · have hk_eq := (hother_eq w (Ne.symm hw_t) (Ne.symm hw_b)).2
          have hk_le := (hdeg_le w).2
          simp only [hw_vr, hw_t, hw_b, ite_false, zero_add]
          omega
  ·
    intro e he x hx
    simp only [B', Finset.mem_insert] at he
    rcases he with rfl | rfl | heK
    · exact hsupp_top x hx
    · exact hsupp_bot x hx
    · rcases Finset.mem_filter.mp heK with ⟨heB, hvr_pos⟩
      rcases eq_or_lt_of_le (by omega : x.1 ≤ r) with hxr | hx_lt
      · have : x = vr := Fin.ext hxr; subst this; exact hvr_pos.le
      · exact hB_supp e heB x hx_lt
  ·
    have hB_card_split : B.card = B_vis.card + B_keep.card := by
      rw [hB_part.1, Finset.card_union_of_disjoint hB_part.2]
    have hF'_card : F'.card = F.card + B_vis.card := by
      dsimp [F', F_new]
      rw [Finset.card_union_of_disjoint hF_disj_Fnew, Finset.card_image_of_injOn hmk_inj]
    rw [hF'_card, hB'_card]
    omega
  ·
    exact hF_ne.mono Finset.subset_union_left
noncomputable def psiTri {m : ℕ} (q : Fin m → P2) (t : Tri m) : ℝ :=
  triAreaPt (q t.1) (q t.2.1) (q t.2.2) *
    (normSq2 (q t.1) + normSq2 (q t.2.1) + normSq2 (q t.2.2))
noncomputable def psi {m : ℕ} (q : Fin m → P2) (F : Finset (Tri m)) : ℝ :=
  ∑ t ∈ F, psiTri q t
lemma oppIdx_spec {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F : Finset (Tri m)} (hV : IsValidTri q B F) {t : Tri m} (ht : t ∈ F)
    {e : Fin m × Fin m} (he : e ∈ triEdges t) :
    0 < det2 (q e.2 - q e.1) (q (oppIdx t e) - q e.1) ∧
    t = canonTri e.1 e.2 (oppIdx t e) := by
  have hc := hV.canon t ht
  have ho := hV.orient t ht
  rcases tri_distinct_of_det2_pos ho with ⟨hab, hbc, hac⟩
  have ht_self := (canonTri_eq_self hc).symm
  rcases canonTri_cycle hab hbc hac with ⟨hcyc1, hcyc2⟩
  simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · dsimp [oppIdx]; rw [if_pos rfl]
    exact ⟨ho, ht_self⟩
  · have ne1 : (t.2.1, t.2.2) ≠ (t.1, t.2.1) := by intro h; injection h with h' _; exact hab h'.symm
    dsimp [oppIdx]; rw [if_neg ne1, if_pos rfl]
    refine ⟨by dsimp [det2] at ho ⊢; linarith, ?_⟩
    rw [hcyc1]; exact ht_self
  · have ne1 : (t.2.2, t.1) ≠ (t.1, t.2.1) := by intro h; injection h with h' _; exact hac h'.symm
    have ne2 : (t.2.2, t.1) ≠ (t.2.1, t.2.2) := by intro h; injection h with h' _; exact hbc h'.symm
    dsimp [oppIdx]; rw [if_neg ne1, if_neg ne2]
    refine ⟨by dsimp [det2] at ho ⊢; linarith, ?_⟩
    rw [hcyc2]; exact ht_self
end ErdosOler.M2
end
section
namespace ErdosOler.M2
open scoped BigOperators Interval
open MeasureTheory
noncomputable def triMap (a b : P2) : P2 →ₗ[ℝ] P2 :=
  (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.smulRight a +
    (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.smulRight b
private def unitTri : Set P2 := {v | 0 < v 0 ∧ 0 < v 1 ∧ v 0 + v 1 < 1}
private def triImage (O a b : P2) (s : Set P2) : Set P2 := (fun z => O + z) '' (triMap a b '' s)
end ErdosOler.M2
end
section
namespace ErdosOler.M2
open scoped BigOperators
def reflectY (z : P2) : P2 := !₂[z 0, -z 1]
end ErdosOler.M2
end
section
namespace ErdosOler.M2
open scoped BigOperators
private lemma no_point_in_upper_unit_cap {u v w : P2}
    (hu : normSq2 u = 1) (hv : normSq2 v = 1)
    (hd : normSq2 (v - u) < 3)
    (hdet_vu : 0 < det2 v u)
    (hw_le : normSq2 w ≤ 1)
    (hwu : 1 ≤ normSq2 (w - u)) (hwv : 1 ≤ normSq2 (w - v))
    (habove : 0 < det2 (v - u) (w - u)) : False := by
  set c := dot2 u v
  have hc_eq : normSq2 (v - u) = 2 - 2 * c := by
    dsimp [c]; simp only [normSq2, dot2, p2_sub_zero, p2_sub_one] at hu hv ⊢; linarith
  have hc_gt : -(1 / 2 : ℝ) < c := by linarith
  have huw : 2 * dot2 u w ≤ normSq2 w := by
    have hid : normSq2 (w - u) = normSq2 w + normSq2 u - 2 * dot2 u w := by
      simp only [normSq2, dot2, p2_sub_zero, p2_sub_one]; ring
    linarith
  have hvw : 2 * dot2 v w ≤ normSq2 w := by
    have hid : normSq2 (w - v) = normSq2 w + normSq2 v - 2 * dot2 v w := by
      simp only [normSq2, dot2, p2_sub_zero, p2_sub_one]; ring
    linarith
  have hdet_ne : det2 v u ≠ 0 := hdet_vu.ne'
  set α := det2 v w / det2 v u
  set β := det2 w u / det2 v u
  have hw0 : w 0 = α * u 0 + β * v 0 := by
    dsimp [α, β, det2] at hdet_ne ⊢; field_simp [hdet_ne]; ring
  have hw1 : w 1 = α * u 1 + β * v 1 := by
    dsimp [α, β, det2] at hdet_ne ⊢; field_simp [hdet_ne]; ring
  have hab_gt : 1 < α + β := by
    have hid : det2 (v - u) (w - u) = det2 v w + det2 w u - det2 v u := by
      simp only [det2, p2_sub_zero, p2_sub_one]; ring
    have hsum : (α + β - 1) * det2 v u = det2 (v - u) (w - u) := by
      rw [hid]; dsimp [α, β]; field_simp [hdet_ne]
    have hpos : 0 < α + β - 1 := pos_of_mul_pos_left (hsum.symm ▸ habove) hdet_vu.le
    linarith
  have huw_eq : dot2 u w = α + c * β := by
    simp only [dot2, c, normSq2] at hu ⊢; rw [hw0, hw1]
    linear_combination α * hu
  have hvw_eq : dot2 v w = c * α + β := by
    simp only [dot2, c, normSq2] at hv ⊢; rw [hw0, hw1]
    linear_combination β * hv
  have hnw_eq : normSq2 w = α * dot2 u w + β * dot2 v w := by
    simp only [normSq2, dot2]; rw [hw0, hw1]; ring
  have hsum_dot : (1 + c) * (α + β) = dot2 u w + dot2 v w := by
    rw [huw_eq, hvw_eq]; ring
  have h1c_pos : 0 < 1 + c := by linarith
  have hnw_pos : 0 < normSq2 w := by
    have : 0 < (1 + c) * (α + β) := mul_pos h1c_pos (by linarith)
    linarith
  have hc_neg : c < 0 := by
    have : 1 + c < (1 + c) * (α + β) := by nlinarith
    linarith
  have hα_pos : 0 < α := by
    by_contra hle; push Not at hle
    have hβ_gt : 1 < β := by linarith
    have hcα_nn : 0 ≤ c * α := mul_nonneg_of_nonpos_of_nonpos hc_neg.le hle
    linarith
  have hβ_pos : 0 < β := by
    by_contra hle; push Not at hle
    have hα_gt : 1 < α := by linarith
    have hcβ_nn : 0 ≤ c * β := mul_nonneg_of_nonpos_of_nonpos hc_neg.le hle
    linarith
  have h2_le : 2 ≤ α + β := by
    have h1 : normSq2 w ≤ (α + β) * (normSq2 w / 2) := by
      have t1 : α * dot2 u w ≤ α * (normSq2 w / 2) := mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
      have t2 : β * dot2 v w ≤ β * (normSq2 w / 2) := mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le
      calc normSq2 w = α * dot2 u w + β * dot2 v w := hnw_eq
        _ ≤ α * (normSq2 w / 2) + β * (normSq2 w / 2) := add_le_add t1 t2
        _ = (α + β) * (normSq2 w / 2) := by ring
    have h2 : 2 * normSq2 w ≤ (α + β) * normSq2 w := by linarith
    exact le_of_mul_le_mul_right h2 hnw_pos
  have hfinal : 2 * (1 + c) ≤ (1 + c) * (α + β) := by nlinarith
  have hle1 : (1 + c) * (α + β) ≤ 1 := by linarith
  linarith
private lemma normSq2_gt_one_of_outer {A O P : P2}
    (hAO : normSq2 (A - O) = 1) (hAu0 : 0 ≤ A 1) (hAu : A 1 < 1 / 2)
    (hO_below : O 1 < A 1) (hAO_y_le1 : A 1 - O 1 ≤ 1)
    (hPy : 0 ≤ P 1) (hPA : 1 ≤ dist P A)
    (hx : (P 0 - A 0) * (O 0 - A 0) ≤ 0) :
    1 < normSq2 (P - O) := by
  have hdot : dot2 (P - A) (O - A) < 1 / 2 := by
    simp only [dot2, p2_sub_zero, p2_sub_one]
    have hy : (P 1 - A 1) * (O 1 - A 1) < 1 / 2 := by
      have h1 : (P 1 - A 1) * (O 1 - A 1) = (A 1 - P 1) * (A 1 - O 1) := by ring
      rw [h1]
      have h2 : (A 1 - P 1) * (A 1 - O 1) ≤ A 1 * (A 1 - O 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h3 : A 1 * (A 1 - O 1) ≤ A 1 * 1 := mul_le_mul_of_nonneg_left hAO_y_le1 hAu0
      linarith
    linarith
  have hid : normSq2 (P - O) = normSq2 (P - A) + normSq2 (A - O) - 2 * dot2 (P - A) (O - A) := by
    simp only [normSq2, dot2, p2_sub_zero, p2_sub_one]; ring
  have hPA2 : 1 ≤ normSq2 (P - A) := by
    rw [normSq2_sub_eq_dist_sq]; nlinarith only [hPA]
  linarith
theorem lower_unit_circle_empty {A B : P2}
    (hAx : A 0 < B 0) (hAu0 : 0 ≤ A 1) (hAu : A 1 < 1 / 2) (hBv0 : 0 ≤ B 1) (hBv : B 1 < 1 / 2)
    (hd1 : 1 ≤ dist A B) (hd3 : dist A B < Real.sqrt 3) :
    ∃ O : P2,
      normSq2 (A - O) = 1 ∧ normSq2 (B - O) = 1 ∧
      ∀ P : P2, 0 ≤ P 1 → 1 ≤ dist P A → 1 ≤ dist P B →
        (P 0 ≤ A 0 ∨ B 0 ≤ P 0 ∨ 0 < det2 (B - A) (P - A)) →
        1 < normSq2 (P - O) := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set d := dist A B
  have hd_pos : 0 < d := by linarith
  have hd_sq : d ^ 2 = (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
    dsimp [d]; rw [dist_sq_eq]; ring
  have hd_sq_lt3 : d ^ 2 < 3 := by
    have : d ^ 2 < Real.sqrt 3 ^ 2 := sq_lt_sq' (by linarith) hd3
    linarith
  have hd_sq_ge1 : 1 ≤ d ^ 2 := by nlinarith
  set h := Real.sqrt (1 - d ^ 2 / 4)
  have hh_sq : h ^ 2 = 1 - d ^ 2 / 4 := Real.sq_sqrt (by linarith)
  have hh_gt_half : 1 / 2 < h := by
    have : (1 / 2 : ℝ) ^ 2 < h ^ 2 := by linarith
    exact (abs_lt_of_sq_lt_sq' this (Real.sqrt_nonneg _)).2
  have hh_le : h ≤ Real.sqrt 3 / 2 := by
    have : h ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by nlinarith
    exact (abs_le_of_sq_le_sq' this (div_nonneg hs3_pos.le (by norm_num))).2
  set g := B 0 - A 0
  have hg_pos : 0 < g := by dsimp [g]; linarith
  have hvu_lt : |B 1 - A 1| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith
  have hvu_sq : (B 1 - A 1) ^ 2 < 1 / 4 := by
    have : |B 1 - A 1| ^ 2 < (1 / 2 : ℝ) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (B 1 - A 1)]) hvu_lt
    rw [sq_abs] at this; linarith
  have hg_sq : 3 / 4 < g ^ 2 := by nlinarith
  have hg_gt : Real.sqrt 3 / 2 < g := by
    have : (Real.sqrt 3 / 2) ^ 2 < g ^ 2 := by nlinarith
    exact (abs_lt_of_sq_lt_sq' this hg_pos.le).2
  let O : P2 := !₂[(A 0 + B 0) / 2 + (h / d) * (B 1 - A 1),
                   (A 1 + B 1) / 2 - (h / d) * g]
  have hO0 : O 0 = (A 0 + B 0) / 2 + (h / d) * (B 1 - A 1) := rfl
  have hO1 : O 1 = (A 1 + B 1) / 2 - (h / d) * g := rfl
  have hAO : normSq2 (A - O) = 1 := by
    simp only [normSq2, p2_sub_zero, p2_sub_one, hO0, hO1]
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have hcalc : (A 0 - ((A 0 + B 0) / 2 + h / d * (B 1 - A 1))) ^ 2 +
        (A 1 - ((A 1 + B 1) / 2 - h / d * g)) ^ 2 =
        (g ^ 2 + (B 1 - A 1) ^ 2) / 4 + (h / d) ^ 2 * (g ^ 2 + (B 1 - A 1) ^ 2) := by
      dsimp [g]; ring
    rw [hcalc, ← hd_sq, div_pow, hh_sq]
    field_simp [hd_ne]; ring
  have hBO : normSq2 (B - O) = 1 := by
    simp only [normSq2, p2_sub_zero, p2_sub_one, hO0, hO1]
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have hcalc : (B 0 - ((A 0 + B 0) / 2 + h / d * (B 1 - A 1))) ^ 2 +
        (B 1 - ((A 1 + B 1) / 2 - h / d * g)) ^ 2 =
        (g ^ 2 + (B 1 - A 1) ^ 2) / 4 + (h / d) ^ 2 * (g ^ 2 + (B 1 - A 1) ^ 2) := by
      dsimp [g]; ring
    rw [hcalc, ← hd_sq, div_pow, hh_sq]
    field_simp [hd_ne]; ring
  have hO_between : A 0 < O 0 ∧ O 0 < B 0 := by
    have hbound : |(h / d) * (B 1 - A 1)| < g / 2 := by
      rw [abs_mul, abs_of_pos (div_pos (by linarith) hd_pos)]
      have hhd : h / d ≤ Real.sqrt 3 / 2 := by
        rw [div_le_iff₀ hd_pos]; nlinarith
      calc (h / d) * |B 1 - A 1| < (h / d) * (1 / 2) :=
            mul_lt_mul_of_pos_left hvu_lt (div_pos (by linarith) hd_pos)
        _ ≤ (Real.sqrt 3 / 2) * (1 / 2) := mul_le_mul_of_nonneg_right hhd (by norm_num)
        _ < g / 2 := by linarith
    rcases abs_lt.mp hbound with ⟨hb1, hb2⟩
    rw [hO0]; dsimp [g] at hb1 hb2; constructor <;> linarith
  have hO_below : O 1 < A 1 ∧ O 1 < B 1 := by
    have hdrop : 1 / 4 < (h / d) * g := by
      have h14 : (1 / 4 : ℝ) = (1 / 2 / Real.sqrt 3) * (Real.sqrt 3 / 2) := by
        field_simp [hs3_pos.ne']; norm_num
      have hhd : 1 / 2 / Real.sqrt 3 < h / d := by
        rw [div_lt_div_iff₀ hs3_pos hd_pos]; nlinarith
      have hmul : (1 / 2 / Real.sqrt 3) * (Real.sqrt 3 / 2) < (h / d) * g :=
        mul_lt_mul hhd hg_gt.le (by positivity) (div_pos (by linarith) hd_pos).le
      linarith
    rw [hO1]
    rcases abs_lt.mp hvu_lt with ⟨h1, h2⟩
    constructor <;> linarith
  have hAO_y_le1 : A 1 - O 1 ≤ 1 := by
    have h1 : (A 1 - O 1) ^ 2 ≤ 1 ^ 2 := by
      simp only [normSq2, p2_sub_zero, p2_sub_one] at hAO; linarith [sq_nonneg (A 0 - O 0)]
    exact (abs_le_of_sq_le_sq' h1 zero_le_one).2
  have hBO_y_le1 : B 1 - O 1 ≤ 1 := by
    have h1 : (B 1 - O 1) ^ 2 ≤ 1 ^ 2 := by
      simp only [normSq2, p2_sub_zero, p2_sub_one] at hBO; linarith [sq_nonneg (B 0 - O 0)]
    exact (abs_le_of_sq_le_sq' h1 zero_le_one).2
  refine ⟨O, hAO, hBO, ?_⟩
  intro P hPy hPA hPB hloc
  rcases hloc with hleft | hright | habove
  ·
    exact normSq2_gt_one_of_outer hAO hAu0 hAu hO_below.1 hAO_y_le1 hPy hPA
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  ·
    exact normSq2_gt_one_of_outer hBO hBv0 hBv hO_below.2 hBO_y_le1 hPy hPB
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  ·
    by_contra hle; push Not at hle
    have hdet_vu : 0 < det2 (B - O) (A - O) := by
      have hid : det2 (B - O) (A - O) = d * h := by
        simp only [det2, p2_sub_zero, p2_sub_one, hO0, hO1]
        have hd_ne : d ≠ 0 := hd_pos.ne'
        have h1 : (B 0 - ((A 0 + B 0) / 2 + h / d * (B 1 - A 1))) *
            (A 1 - ((A 1 + B 1) / 2 - h / d * g)) -
            (B 1 - ((A 1 + B 1) / 2 - h / d * g)) *
            (A 0 - ((A 0 + B 0) / 2 + h / d * (B 1 - A 1))) =
            (h / d) * (g ^ 2 + (B 1 - A 1) ^ 2) := by dsimp [g]; ring
        rw [h1, ← hd_sq]; field_simp [hd_ne]
      rw [hid]; exact mul_pos hd_pos (by linarith)
    have hsub_BA : (B - O) - (A - O) = B - A := sub_sub_sub_cancel_right B A O
    have hsub_PA : (P - O) - (A - O) = P - A := sub_sub_sub_cancel_right P A O
    have hsub_PB : (P - O) - (B - O) = P - B := sub_sub_sub_cancel_right P B O
    apply no_point_in_upper_unit_cap hAO hBO
      (by rw [hsub_BA, normSq2_sub_eq_dist_sq, dist_comm]; exact hd_sq_lt3)
      hdet_vu hle
      (by rw [hsub_PA, normSq2_sub_eq_dist_sq]; nlinarith only [hPA])
      (by rw [hsub_PB, normSq2_sub_eq_dist_sq]; nlinarith only [hPB])
      (by rw [hsub_BA, hsub_PA]; exact habove)
lemma obtuse_of_circumcenter_not_mem_convex {A B C : P2} {K : Set P2}
    (hK : Convex ℝ K) (hA : A ∈ K) (hB : B ∈ K) (hC : C ∈ K)
    (hpos : 0 < det2 (B - A) (C - A)) (hO : circumcenter A B C ∉ K) :
    cosAngle A B C < 0 ∨ cosAngle B C A < 0 ∨ cosAngle C A B < 0 := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨hcosC, hcosA, hcosB⟩
  set O := circumcenter A B C
  set D := det2 (B - A) (C - A)
  set a := dist B C; set b := dist A C; set c := dist A B
  rcases dist_pos_of_det2_pos hpos with ⟨hc_pos, hb_pos, ha_pos⟩
  have hdotC : 0 ≤ dot2 (A - C) (B - C) := by
    dsimp [cosAngle] at hcosC; exact (div_nonneg_iff.mp hcosC).resolve_right (fun h => by linarith [mul_pos hb_pos ha_pos]) |>.1
  have hdotA : 0 ≤ dot2 (B - A) (C - A) := by
    dsimp [cosAngle] at hcosA
    have hpos' : 0 < dist B A * dist C A := mul_pos (by rwa [dist_comm]) (by rwa [dist_comm])
    exact (div_nonneg_iff.mp hcosA).resolve_right (fun h => by linarith) |>.1
  have hdotB : 0 ≤ dot2 (C - B) (A - B) := by
    dsimp [cosAngle] at hcosB
    have hpos' : 0 < dist C B * dist A B := mul_pos (by rwa [dist_comm]) hc_pos
    exact (div_nonneg_iff.mp hcosB).resolve_right (fun h => by linarith) |>.1
  set wA := det2 (C - B) (O - B) / D
  set wB := det2 (A - C) (O - C) / D
  set wC := det2 (B - A) (O - A) / D
  have hO0 := circumcenter_zero A B C
  have hO1 := circumcenter_one A B C
  have hD_ne : D ≠ 0 := hpos.ne'
  have hwA_id : det2 (C - B) (O - B) = normSq2 (B - C) * dot2 (B - A) (C - A) / (2 * D) := by
    simp only [det2, O, p2_sub_zero, p2_sub_one, hO0, hO1]
    change (C 0 - B 0) * (A 1 + _ / (2 * D) - B 1) - (C 1 - B 1) * (A 0 + _ / (2 * D) - B 0) = _
    field_simp [hD_ne]
    simp only [D, det2, normSq2, dot2, p2_sub_zero, p2_sub_one]; ring
  have hwB_id : det2 (A - C) (O - C) = normSq2 (A - C) * dot2 (C - B) (A - B) / (2 * D) := by
    simp only [det2, O, p2_sub_zero, p2_sub_one, hO0, hO1]
    change (A 0 - C 0) * (A 1 + _ / (2 * D) - C 1) - (A 1 - C 1) * (A 0 + _ / (2 * D) - C 0) = _
    field_simp [hD_ne]
    simp only [D, det2, normSq2, dot2, p2_sub_zero, p2_sub_one]; ring
  have hwC_id : det2 (B - A) (O - A) = normSq2 (A - B) * dot2 (A - C) (B - C) / (2 * D) := by
    simp only [det2, O, p2_sub_zero, p2_sub_one, hO0, hO1]
    change (B 0 - A 0) * (A 1 + _ / (2 * D) - A 1) - (B 1 - A 1) * (A 0 + _ / (2 * D) - A 0) = _
    field_simp [hD_ne]
    simp only [D, det2, normSq2, dot2, p2_sub_zero, p2_sub_one]; ring
  have hwA : 0 ≤ wA := div_nonneg (by rw [hwA_id]; exact div_nonneg (mul_nonneg (normSq2_nonneg _) hdotA) (by linarith)) hpos.le
  have hwB : 0 ≤ wB := div_nonneg (by rw [hwB_id]; exact div_nonneg (mul_nonneg (normSq2_nonneg _) hdotB) (by linarith)) hpos.le
  have hwC : 0 ≤ wC := div_nonneg (by rw [hwC_id]; exact div_nonneg (mul_nonneg (normSq2_nonneg _) hdotC) (by linarith)) hpos.le
  have hws : wA + wB + wC = 1 := by
    dsimp [wA, wB, wC]
    field_simp [hD_ne]
    simp only [D, det2, p2_sub_zero, p2_sub_one]; ring
  have hO_eq : wA • A + wB • B + wC • C = O := by
    apply p2_ext
    · change wA * A 0 + wB * B 0 + wC * C 0 = O 0
      dsimp [wA, wB, wC]
      field_simp [hD_ne]
      simp only [D, det2, p2_sub_zero, p2_sub_one]; ring
    · change wA * A 1 + wB * B 1 + wC * C 1 = O 1
      dsimp [wA, wB, wC]
      field_simp [hD_ne]
      simp only [D, det2, p2_sub_zero, p2_sub_one]; ring
  have hO_mem : O ∈ K := by
    rw [← hO_eq]
    rcases eq_or_lt_of_le (add_nonneg hwA hwB) with h0 | hposAB
    · have hwA0 : wA = 0 := by linarith
      have hwB0 : wB = 0 := by linarith
      have hwC1 : wC = 1 := by linarith
      simpa [hwA0, hwB0, hwC1] using hC
    · have hAB : (wA / (wA + wB)) • A + (wB / (wA + wB)) • B ∈ K :=
        hK hA hB (div_nonneg hwA hposAB.le) (div_nonneg hwB hposAB.le) (by field_simp [hposAB.ne'])
      have hAll := hK hAB hC hposAB.le hwC hws
      have hcomb : (wA + wB) • ((wA / (wA + wB)) • A + (wB / (wA + wB)) • B) = wA • A + wB • B := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hposAB.ne', mul_div_cancel₀ _ hposAB.ne']
      rwa [hcomb] at hAll
  exact hO hO_mem
lemma obtuse_edge_ge_sqrt3 {A B C : P2}
    (hpos : 0 < det2 (B - A) (C - A))
    (ha : 1 ≤ dist B C) (hb : 1 ≤ dist A C)
    (hR : 1 ≤ circumradiusSq A B C) (hobt : cosAngle A B C < 0) :
    3 ≤ dist A B ^ 2 ∧ dist A C < dist A B ∧ dist B C < dist A B := by
  set a := dist B C; set b := dist A C; set c := dist A B
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hc_pos : 0 < c := (dist_pos_of_det2_pos hpos).1
  have hcos_eq : dot2 (A - C) (B - C) = (a ^ 2 + b ^ 2 - c ^ 2) / 2 := by
    dsimp [a, b, c]; rw [dist_sq_eq B C, dist_sq_eq A C, dist_sq_eq A B]; dsimp [dot2]; ring
  have hdot_neg : dot2 (A - C) (B - C) < 0 := by
    dsimp [cosAngle] at hobt
    exact (div_neg_iff.mp hobt).resolve_left (fun h => by linarith [mul_pos hb_pos ha_pos]) |>.1
  have hc_gt_ab : a ^ 2 + b ^ 2 < c ^ 2 := by linarith
  have hbc_lt : b < c := by nlinarith
  have hac_lt : a < c := by nlinarith
  have hc3 : 3 ≤ c ^ 2 := by
    by_cases h120 : cosAngle A B C ≤ -(1 / 2 : ℝ)
    · have hdot : dot2 (A - C) (B - C) = b * a * cosAngle A B C := by
        have hne : b * a ≠ 0 := (mul_pos hb_pos ha_pos).ne'
        change dot2 (A - C) (B - C) = b * a * (dot2 (A - C) (B - C) / (b * a))
        field_simp [hne]
      have hab : 1 ≤ b * a := one_le_mul_of_one_le_of_one_le hb ha
      nlinarith
    · push Not at h120
      have hsin_sq : 3 / 4 < (det2 (B - A) (C - A) / (b * a)) ^ 2 := by
        have := sin_cos_sq_eq_one hpos
        have hcos2 : cosAngle A B C ^ 2 < 1 / 4 := by nlinarith
        linarith
      have hR' : 4 * det2 (B - A) (C - A) ^ 2 ≤ a ^ 2 * b ^ 2 * c ^ 2 := by
        unfold circumradiusSq at hR
        rw [normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq] at hR
        exact (one_le_div (by positivity)).mp hR
      rw [div_pow, lt_div_iff₀ (pow_pos (mul_pos hb_pos ha_pos) 2)] at hsin_sq
      have hab2 : 0 < a ^ 2 * b ^ 2 := by positivity
      nlinarith
  exact ⟨hc3, hbc_lt, hac_lt⟩
theorem all_faces_circumradius_lt_one {n : ℕ} {p : Fin n → P2} {K : Set P2}
    (hK : Convex ℝ K) (hp_mem : ∀ i, p i ∈ K)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hsat : ∀ z ∈ K, ∃ i : Fin n, dist z (p i) < 1)
    {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri p B F)
    (hB_short : ∀ e ∈ B, dist (p e.1) (p e.2) ^ 2 < 3)
    (hempty : ∀ t ∈ F, ∀ x : Fin n,
      circumradiusSq (p t.1) (p t.2.1) (p t.2.2) ≤ normSq2 (p x - circumcenter (p t.1) (p t.2.1) (p t.2.2)))
    (hDel : ∀ {t1 t2 : Tri n}, t1 ∈ F → t2 ∈ F → ∀ {a b : Fin n},
      (a, b) ∈ triEdges t1 → (b, a) ∈ triEdges t2 →
      0 ≤ cosAngle (p a) (p b) (p (oppIdx t1 (a, b))) +
          cosAngle (p b) (p a) (p (oppIdx t2 (b, a)))) :
    ∀ t ∈ F, circumradiusSq (p t.1) (p t.2.1) (p t.2.2) < 1 := by
  by_contra hnot; push Not at hnot
  let badF : Finset (Tri n) := F.filter (fun t => 1 ≤ circumradiusSq (p t.1) (p t.2.1) (p t.2.2))
  have hbad_ne : badF.Nonempty := by
    rcases hnot with ⟨t0, ht0F, ht0R⟩
    exact ⟨t0, Finset.mem_filter.mpr ⟨ht0F, ht0R⟩⟩
  let badE : Finset (Fin n × Fin n) := badF.biUnion triEdges
  have hbadE_ne : badE.Nonempty := by
    rcases hbad_ne with ⟨t0, ht0⟩
    exact ⟨(t0.1, t0.2.1), Finset.mem_biUnion.mpr ⟨t0, ht0, by simp [triEdges]⟩⟩
  rcases Finset.exists_max_image badE (fun e => dist (p e.1) (p e.2)) hbadE_ne with ⟨e, he_mem, he_max⟩
  rcases Finset.mem_biUnion.mp he_mem with ⟨t1, ht1_bad, he_t1⟩
  rcases Finset.mem_filter.mp ht1_bad with ⟨ht1F, ht1R⟩
  rcases e with ⟨a, b⟩
  set c := oppIdx t1 (a, b)
  rcases oppIdx_spec hV ht1F he_t1 with ⟨hs1, ht1_canon⟩
  rcases tri_distinct_of_det2_pos hs1 with ⟨hab, hbc, hac⟩
  have hR_t1_eq : circumradiusSq (p a) (p b) (p c) = circumradiusSq (p t1.1) (p t1.2.1) (p t1.2.2) := by
    have hsplit : t1 = (a, b, c) ∨ t1 = (b, c, a) ∨ t1 = (c, a, b) := by
      have ht := ht1_canon; dsimp [canonTri] at ht; split_ifs at ht <;> tauto
    rcases hsplit with h | h | h
    · rw [h]
    · rw [h]; exact (circumradiusSq_cycle _ _ _).symm
    · rw [h]; exact ((circumradiusSq_cycle _ _ _).trans (circumradiusSq_cycle _ _ _)).symm
  have hR1 : 1 ≤ circumradiusSq (p a) (p b) (p c) := hR_t1_eq.symm ▸ ht1R
  have hobt_of_bad : ∀ {x y z : Fin n} {t : Tri n}, t ∈ F →
      0 < det2 (p y - p x) (p z - p x) → t = canonTri x y z →
      1 ≤ circumradiusSq (p x) (p y) (p z) →
      cosAngle (p x) (p y) (p z) < 0 ∨ cosAngle (p y) (p z) (p x) < 0 ∨ cosAngle (p z) (p x) (p y) < 0 := by
    intro x y z t htF hpos htc hR
    apply obtuse_of_circumcenter_not_mem_convex hK (hp_mem x) (hp_mem y) (hp_mem z) hpos
    intro hO_mem
    rcases hsat (circumcenter (p x) (p y) (p z)) hO_mem with ⟨k, hk⟩
    have hO_eq : circumcenter (p x) (p y) (p z) = circumcenter (p t.1) (p t.2.1) (p t.2.2) ∧
        circumradiusSq (p x) (p y) (p z) = circumradiusSq (p t.1) (p t.2.1) (p t.2.2) := by
      have hO_cyc : ∀ U V W : P2, det2 (V - U) (W - U) ≠ 0 → circumcenter V W U = circumcenter U V W := by
        intro U V W hd
        have h1 := circumcenter_dist_sq hd
        have h2 := circumcenter_dist_sq (show det2 (W - V) (U - V) ≠ 0 by rwa [det2_cycle])
        have hR_eq := circumradiusSq_cycle U V W
        have h_eq : ∀ O1 O2 : P2,
            normSq2 (U - O1) = normSq2 (V - O1) → normSq2 (U - O1) = normSq2 (W - O1) →
            normSq2 (U - O2) = normSq2 (V - O2) → normSq2 (U - O2) = normSq2 (W - O2) → O1 = O2 := by
          intro O1 O2 e1 e2 f1 f2
          have l1 : dot2 (V - U) (O1 - O2) = 0 := by
            simp only [normSq2, dot2, p2_sub_zero, p2_sub_one] at e1 f1 ⊢; linarith
          have l2 : dot2 (W - U) (O1 - O2) = 0 := by
            simp only [normSq2, dot2, p2_sub_zero, p2_sub_one] at e2 f2 ⊢; linarith
          apply p2_ext
          · have : det2 (V - U) (W - U) * (O1 0 - O2 0) =
                (W - U) 1 * dot2 (V - U) (O1 - O2) - (V - U) 1 * dot2 (W - U) (O1 - O2) := by
              simp only [det2, dot2, p2_sub_zero, p2_sub_one]; ring
            rw [l1, l2, mul_zero, mul_zero, sub_self] at this
            linarith [(mul_eq_zero.mp this).resolve_left hd]
          · have : det2 (V - U) (W - U) * (O1 1 - O2 1) =
                (V - U) 0 * dot2 (W - U) (O1 - O2) - (W - U) 0 * dot2 (V - U) (O1 - O2) := by
              simp only [det2, dot2, p2_sub_zero, p2_sub_one]; ring
            rw [l1, l2, mul_zero, mul_zero, sub_self] at this
            linarith [(mul_eq_zero.mp this).resolve_left hd]
        exact h_eq _ _ (by rw [h2.2.2, h2.1]) (by rw [h2.2.2, h2.2.1]) (by rw [h1.1, h1.2.1]) (by rw [h1.1, h1.2.2])
      have hsplit : t = (x, y, z) ∨ t = (y, z, x) ∨ t = (z, x, y) := by
        have ht' := htc; dsimp [canonTri] at ht'; split_ifs at ht' <;> tauto
      rcases hsplit with h | h | h
      · rw [h]; exact ⟨rfl, rfl⟩
      · rw [h]; exact ⟨(hO_cyc _ _ _ hpos.ne').symm, (circumradiusSq_cycle _ _ _).symm⟩
      · rw [h]
        have hd1 : det2 (p z - p y) (p x - p y) ≠ 0 := by rw [det2_cycle]; exact hpos.ne'
        exact ⟨((hO_cyc _ _ _ hd1).trans (hO_cyc _ _ _ hpos.ne')).symm,
          ((circumradiusSq_cycle _ _ _).trans (circumradiusSq_cycle _ _ _)).symm⟩
    have hemp := hempty t htF k
    rw [← hO_eq.1, ← hO_eq.2, normSq2_sub_eq_dist_sq, dist_comm] at hemp
    have hk2 : dist (circumcenter (p x) (p y) (p z)) (p k) ^ 2 < 1 := by
      nlinarith [dist_nonneg (x := circumcenter (p x) (p y) (p z)) (y := p k)]
    linarith
  have hmax_bc : dist (p b) (p c) ≤ dist (p a) (p b) :=
    he_max (b, c) (Finset.mem_biUnion.mpr ⟨t1, ht1_bad, by rw [ht1_canon, canonTri_edges]; simp [c]⟩)
  have hmax_ca : dist (p c) (p a) ≤ dist (p a) (p b) :=
    he_max (c, a) (Finset.mem_biUnion.mpr ⟨t1, ht1_bad, by rw [ht1_canon, canonTri_edges]; simp [c]⟩)
  have hobt1 : cosAngle (p a) (p b) (p c) < 0 := by
    rcases hobt_of_bad ht1F hs1 ht1_canon hR1 with hC | hA | hB
    · exact hC
    · have hposA : 0 < det2 (p c - p b) (p a - p b) := by rwa [det2_cycle]
      have hRA : 1 ≤ circumradiusSq (p b) (p c) (p a) := by rwa [circumradiusSq_cycle]
      have h := (obtuse_edge_ge_sqrt3 hposA (hp_sep c a hac.symm) (hp_sep b a hab.symm) hRA hA).2.1
      rw [dist_comm (p b) (p a)] at h; linarith
    · have hposB : 0 < det2 (p a - p c) (p b - p c) := by rwa [det2_vertex_shift]
      have hRB : 1 ≤ circumradiusSq (p c) (p a) (p b) := by rwa [circumradiusSq_cycle, circumradiusSq_cycle]
      have h := (obtuse_edge_ge_sqrt3 hposB (hp_sep a b hab) (hp_sep c b hbc.symm) hRB hB).2.2
      linarith
  have he_ge3 : 3 ≤ dist (p a) (p b) ^ 2 :=
    (obtuse_edge_ge_sqrt3 hs1 (hp_sep b c hbc) (hp_sep a c hac) hR1 hobt1).1
  have hab_notB : (a, b) ∉ B := fun h => by linarith [hB_short (a, b) h]
  have hba_notB : (b, a) ∉ B := fun h => by
    have := hB_short (b, a) h; rw [dist_comm] at this; linarith
  have hc1 : (F.filter (fun t => (a, b) ∈ triEdges t)).card = 1 :=
    le_antisymm (hV.edge_le_one (a, b)) (Finset.card_pos.mpr ⟨t1, Finset.mem_filter.mpr ⟨ht1F, he_t1⟩⟩)
  have hc2 : (F.filter (fun t => (b, a) ∈ triEdges t)).card = 1 := by
    have := hV.edge_int (a, b) hab_notB hba_notB
    dsimp [Prod.swap] at this; omega
  rcases Finset.card_eq_one.mp hc2 with ⟨t2, ht2_eq⟩
  rcases Finset.mem_filter.mp (ht2_eq ▸ Finset.mem_singleton_self t2) with ⟨ht2F, hba_t2⟩
  set d := oppIdx t2 (b, a)
  rcases oppIdx_spec hV ht2F hba_t2 with ⟨hs2, ht2_canon⟩
  rcases tri_distinct_of_det2_pos hs2 with ⟨_, had, hbd⟩
  have hdel := hDel ht1F ht2F he_t1 hba_t2
  have hcosD_pos : 0 < cosAngle (p b) (p a) (p d) := by linarith
  have hsin_le : (det2 (p a - p b) (p d - p b) / (dist (p b) (p d) * dist (p a) (p d))) ^ 2 ≤
      (det2 (p b - p a) (p c - p a) / (dist (p a) (p c) * dist (p b) (p c))) ^ 2 := by
    have h1 := sin_cos_sq_eq_one hs1
    have h2 := sin_cos_sq_eq_one hs2
    have hcos_sq : cosAngle (p a) (p b) (p c) ^ 2 ≤ cosAngle (p b) (p a) (p d) ^ 2 := by nlinarith
    linarith
  have hR2 : 1 ≤ circumradiusSq (p b) (p a) (p d) := by
    have hR1_eq : circumradiusSq (p a) (p b) (p c) =
        dist (p a) (p b) ^ 2 / (4 * (det2 (p b - p a) (p c - p a) / (dist (p a) (p c) * dist (p b) (p c))) ^ 2) := by
      unfold circumradiusSq
      simp only [normSq2_sub_eq_dist_sq]
      rcases dist_pos_of_det2_pos hs1 with ⟨_, hb1, ha1⟩
      have hne1 : dist (p a) (p c) ≠ 0 := hb1.ne'
      have hne2 : dist (p b) (p c) ≠ 0 := ha1.ne'
      have hne3 : det2 (p b - p a) (p c - p a) ≠ 0 := hs1.ne'
      field_simp [hne1, hne2, hne3]
    have hR2_eq : circumradiusSq (p b) (p a) (p d) =
        dist (p a) (p b) ^ 2 / (4 * (det2 (p a - p b) (p d - p b) / (dist (p b) (p d) * dist (p a) (p d))) ^ 2) := by
      unfold circumradiusSq
      simp only [normSq2_sub_eq_dist_sq]
      rw [dist_comm (p b) (p a)]
      rcases dist_pos_of_det2_pos hs2 with ⟨_, hb2, ha2⟩
      have hne1 : dist (p b) (p d) ≠ 0 := hb2.ne'
      have hne2 : dist (p a) (p d) ≠ 0 := ha2.ne'
      have hne3 : det2 (p a - p b) (p d - p b) ≠ 0 := hs2.ne'
      field_simp [hne1, hne2, hne3]
    rw [hR1_eq] at hR1
    rw [hR2_eq]
    have hden2 : 0 < 4 * (det2 (p a - p b) (p d - p b) / (dist (p b) (p d) * dist (p a) (p d))) ^ 2 := by
      rcases dist_pos_of_det2_pos hs2 with ⟨_, hb2, ha2⟩
      exact mul_pos (by norm_num) (pow_pos (div_pos hs2 (mul_pos hb2 ha2)) 2)
    have hle : dist (p a) (p b) ^ 2 / (4 * (det2 (p b - p a) (p c - p a) / (dist (p a) (p c) * dist (p b) (p c))) ^ 2) ≤
        dist (p a) (p b) ^ 2 / (4 * (det2 (p a - p b) (p d - p b) / (dist (p b) (p d) * dist (p a) (p d))) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden2 (by linarith)
    linarith
  have ht2_bad : t2 ∈ badF := by
    refine Finset.mem_filter.mpr ⟨ht2F, ?_⟩
    have hsplit : t2 = (b, a, d) ∨ t2 = (a, d, b) ∨ t2 = (d, b, a) := by
      have ht := ht2_canon; dsimp [canonTri] at ht; split_ifs at ht <;> tauto
    rcases hsplit with h | h | h
    · rwa [h]
    · rw [h, circumradiusSq_cycle]; exact hR2
    · rw [h, circumradiusSq_cycle, circumradiusSq_cycle]; exact hR2
  rcases hobt_of_bad ht2F hs2 ht2_canon hR2 with hD | hB | hA
  · linarith
  ·
    have hposB : 0 < det2 (p d - p a) (p b - p a) := by rwa [det2_cycle]
    have hRB : 1 ≤ circumradiusSq (p a) (p d) (p b) := by rwa [circumradiusSq_cycle]
    have hlt := (obtuse_edge_ge_sqrt3 hposB (hp_sep d b hbd.symm) (hp_sep a b hab) hRB hB).2.1
    have hmax := he_max (a, d) (Finset.mem_biUnion.mpr ⟨t2, ht2_bad, by rw [ht2_canon, canonTri_edges]; simp [d]⟩)
    linarith
  ·
    have hposA : 0 < det2 (p b - p d) (p a - p d) := by rwa [det2_vertex_shift]
    have hRA : 1 ≤ circumradiusSq (p d) (p b) (p a) := by rwa [circumradiusSq_cycle, circumradiusSq_cycle]
    have hlt := (obtuse_edge_ge_sqrt3 hposA (hp_sep b a hab.symm) (hp_sep d a had.symm) hRA hA).2.2
    rw [dist_comm (p b) (p a)] at hlt
    have hmax := he_max (d, b) (Finset.mem_biUnion.mpr ⟨t2, ht2_bad, by rw [ht2_canon, canonTri_edges]; simp [d]⟩)
    linarith
end ErdosOler.M2
end
section
namespace ErdosOler.Foundations.F1
open scoped BigOperators
open ErdosOler.M2 ErdosOler.Close1
noncomputable def sideCoord (L : ℝ) (s : Fin 3) (z : P2) : ℝ :=
  match s with
  | 0 => z 0
  | 1 => ((L - z 0) + Real.sqrt 3 * z 1) / 2
  | 2 => L - (z 0 + Real.sqrt 3 * z 1) / 2
noncomputable def rot120 (L : ℝ) (z : P2) : P2 :=
  !₂[L - z 0 / 2 - Real.sqrt 3 / 2 * z 1, Real.sqrt 3 / 2 * z 0 - z 1 / 2]
end ErdosOler.Foundations.F1
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.Close1 ErdosOler.Foundations.F1
open ErdosOler.Structure
lemma succ_side_pos {s k x : ℕ} (hk : 0 < k) (hx : x < s * k) :
    (x % k + 1 < k ∧ (x + 1) % (s * k) / k = x / k ∧ (x + 1) % (s * k) % k = x % k + 1) ∨
    (x % k + 1 = k ∧ (x + 1) % (s * k) / k = (x / k + 1) % s ∧ (x + 1) % (s * k) % k = 0) := by
  have hdm := Nat.div_add_mod x k
  have hb := Nat.mod_lt x hk
  have ha : x / k < s := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hx)
  generalize x / k = a at hdm ha ⊢
  generalize x % k = b at hdm hb ⊢
  have has : k * (a + 1) ≤ k * s := Nat.mul_le_mul_left k ha
  have hks : k * s = s * k := Nat.mul_comm _ _
  have hsucc : k * (a + 1) = k * a + k := by ring
  by_cases h : b + 1 < k
  · left
    have hy : (x + 1) % (s * k) = k * a + (b + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hy, Nat.mul_add_div hk, Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    exact ⟨h, by omega, rfl⟩
  · right
    have hx1 : x + 1 = k * (a + 1) := by omega
    refine ⟨by omega, ?_⟩
    by_cases hs : a + 1 < s
    · have hlt : k * (a + 1) < s * k := by
        rw [Nat.mul_comm s k]; exact Nat.mul_lt_mul_of_pos_left hs hk
      rw [hx1, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left _ hk, Nat.mul_mod_right,
        Nat.mod_eq_of_lt hs]
      exact ⟨rfl, rfl⟩
    · have has' : a + 1 = s := by omega
      rw [hx1, has', Nat.mul_comm k s, Nat.mod_self]
      simp
lemma finEquiv_val (m : ℕ) [NeZero m] (x : Fin m) : (ZMod.finEquiv m x).val = x.val := by
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl
lemma sum_side_pos (s k : ℕ) [NeZero (s * k)] (F : ℕ → ℕ → ℝ) :
    ∑ i : ZMod (s * k), F (i.val / k) (i.val % k) =
      ∑ a : Fin s, ∑ b ∈ Finset.range k, F a.val b := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => NeZero.ne (s * k) (by rw [h, Nat.mul_zero])
  let e : Fin s × Fin k ≃ ZMod (s * k) :=
    finProdFinEquiv.trans (ZMod.finEquiv (s * k)).toEquiv
  have he : ∀ p, (e p).val = p.2.val + k * p.1.val := fun p =>
    finEquiv_val _ (finProdFinEquiv p)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun b => F a.val b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [he, Nat.add_mul_div_left _ _ hk, Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt b.isLt, Nat.mod_eq_of_lt b.isLt, Nat.zero_add]
noncomputable def corner (L : ℝ) : Fin 3 → P2 := ![triV0, triV1 L, triV2 L]
noncomputable def turnSide (L : ℝ) : Fin 3 → P2 → P2 :=
  ![id, fun z => rot120 L (rot120 L z), rot120 L]
def triDir : Fin 3 → ZMod 6 := ![0, 2, 4]
noncomputable def triE : Fin 3 → P2 :=
  ![!₂[1, 0], !₂[-(1 / 2), Real.sqrt 3 / 2], !₂[-(1 / 2), -(Real.sqrt 3 / 2)] ]
lemma triPatch_next (k : ℕ) (i j : Fin (3 * k)) (h : j.val = (i.val + 1) % (3 * k)) :
    (triPatchBdyFun k j).1 = (triPatchBdyFun k i).1 + Eisenstein.rot (triPatchBdyFun k i).2 := by
  have hi := i.isLt
  have hj : (i.val + 1 < 3 * k ∧ j.val = i.val + 1) ∨ (i.val + 1 = 3 * k ∧ j.val = 0) := by
    rcases Nat.lt_or_ge (i.val + 1) (3 * k) with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h; exact Or.inl ⟨h', h⟩
    · have he : i.val + 1 = 3 * k := by omega
      rw [he, Nat.mod_self] at h; exact Or.inr ⟨he, h⟩
  unfold triPatchBdyFun
  split_ifs <;> apply Eisenstein.ext <;>
    simp [Eisenstein.rot_two, Eisenstein.rot_four] <;> omega
lemma triPatch_tail_inj (k : ℕ) : Function.Injective fun i => (triPatchBdyFun k i).1 := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have h1 := congrArg Eisenstein.re h
  have h2 := congrArg Eisenstein.im h
  apply Fin.ext
  revert h1 h2
  dsimp only [triPatchBdyFun]
  split_ifs <;> intro h1 h2 <;> dsimp only at h1 h2 <;> omega
def rhBdyFun (k : ℕ) (i : Fin (4 * k)) : Eisenstein × ZMod 6 :=
  if i.val < k then (⟨(k : ℤ) + 1, (i.val : ℤ) + 1⟩, 1)
  else if i.val < 2 * k then (⟨2 * (k : ℤ) + 1 - (i.val : ℤ), (k : ℤ) + 1⟩, 3)
  else if i.val < 3 * k then (⟨1, 3 * (k : ℤ) + 1 - (i.val : ℤ)⟩, 4)
  else (⟨(i.val : ℤ) - 3 * (k : ℤ) + 1, 1⟩, 0)
def rhPatch (k : ℕ) : Finset (Eisenstein × ZMod 6) := shiftedPatch ⟨1, 1⟩ (stdRhombusDarts k)
lemma mem_rhPatch (k : ℕ) (z : Eisenstein) (d : ZMod 6) :
    (z, d) ∈ rhPatch k ↔ isStdRhombusDart k (z - ⟨1, 1⟩, d) := by
  simp only [rhPatch, shiftedPatch, Finset.mem_image, mem_stdRhombusDarts]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    subst h1 h2
    rwa [add_sub_cancel_right]
  · intro h
    exact ⟨(z - ⟨1, 1⟩, d), h, by rw [sub_add_cancel]⟩
lemma isRh_iff (k : ℕ) (z : Eisenstein) :
    (isStdRhombusDart k (z, 0) ↔ 0 ≤ z.re ∧ z.re < k ∧ 0 ≤ z.im ∧ z.im < k) ∧
    (isStdRhombusDart k (z, 1) ↔ 1 ≤ z.re ∧ z.re ≤ k ∧ 0 ≤ z.im ∧ z.im < k) ∧
    (isStdRhombusDart k (z, 2) ↔ 1 ≤ z.re ∧ z.re ≤ k ∧ 0 ≤ z.im ∧ z.im < k) ∧
    (isStdRhombusDart k (z, 3) ↔ 1 ≤ z.re ∧ z.re ≤ k ∧ 1 ≤ z.im ∧ z.im ≤ k) ∧
    (isStdRhombusDart k (z, 4) ↔ 0 ≤ z.re ∧ z.re < k ∧ 1 ≤ z.im ∧ z.im ≤ k) ∧
    (isStdRhombusDart k (z, 5) ↔ 0 ≤ z.re ∧ z.re < k ∧ 1 ≤ z.im ∧ z.im ≤ k) := by
  refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
lemma rhBdy_mem (k : ℕ) (i : Fin (4 * k)) :
    rhBdyFun k i ∈ rhPatch k ∧ stdRev (rhBdyFun k i) ∉ rhPatch k := by
  have hi := i.isLt
  unfold rhBdyFun
  split_ifs <;>
    simp only [stdRev, Equiv.coe_fn_mk, mem_rhPatch,
      show (1 : ZMod 6) + 3 = 4 by decide, show (3 : ZMod 6) + 3 = 0 by decide,
      show (4 : ZMod 6) + 3 = 1 by decide, show (0 : ZMod 6) + 3 = 3 by decide, isRh_iff,
      Eisenstein.sub_re, Eisenstein.sub_im, Eisenstein.add_re, Eisenstein.add_im,
      Eisenstein.rot_zero, Eisenstein.rot_one, Eisenstein.rot_three, Eisenstein.rot_four,
      Eisenstein.one_re, Eisenstein.one_im, Eisenstein.neg_re, Eisenstein.neg_im,
      Eisenstein.zeta_re, Eisenstein.zeta_im] <;>
    omega
lemma rhBdy_surj (k : ℕ) (x : Eisenstein × ZMod 6) (hx : x ∈ rhPatch k)
    (hx' : stdRev x ∉ rhPatch k) : ∃ i, rhBdyFun k i = x := by
  obtain ⟨⟨a, b⟩, d⟩ := x
  have key : ∀ (t : ℕ) (ht : t < 4 * k), (rhBdyFun k ⟨t, ht⟩).1.re = a →
      (rhBdyFun k ⟨t, ht⟩).1.im = b → (rhBdyFun k ⟨t, ht⟩).2 = d →
      ∃ i, rhBdyFun k i = (⟨a, b⟩, d) := fun t ht h1 h2 h3 =>
    ⟨⟨t, ht⟩, Prod.ext (Eisenstein.ext h1 h2) h3⟩
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
    clear hx hx' key
    revert d; decide
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [stdRev, Equiv.coe_fn_mk, mem_rhPatch,
      show (0 : ZMod 6) + 3 = 3 by decide, show (1 : ZMod 6) + 3 = 4 by decide,
      show (2 : ZMod 6) + 3 = 5 by decide, show (3 : ZMod 6) + 3 = 0 by decide,
      show (4 : ZMod 6) + 3 = 1 by decide, show (5 : ZMod 6) + 3 = 2 by decide, isRh_iff,
      Eisenstein.sub_re, Eisenstein.sub_im, Eisenstein.add_re, Eisenstein.add_im,
      Eisenstein.rot_zero, Eisenstein.rot_one, Eisenstein.rot_two, Eisenstein.rot_three,
      Eisenstein.rot_four, Eisenstein.rot_five, Eisenstein.one_re, Eisenstein.one_im,
      Eisenstein.neg_re, Eisenstein.neg_im, Eisenstein.zeta_re, Eisenstein.zeta_im] at hx hx'
  · refine key (3 * k + (a - 1).toNat) (by omega) ?_ ?_ ?_ <;> unfold rhBdyFun <;>
      rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
        if_neg (by dsimp only; omega)]
    · dsimp only; omega
    · dsimp only; omega
  · refine key (b - 1).toNat (by omega) ?_ ?_ ?_ <;> unfold rhBdyFun <;>
      rw [if_pos (by dsimp only; omega)]
    · dsimp only; omega
    · dsimp only; omega
  · omega
  · refine key (2 * k + 1 - a).toNat (by omega) ?_ ?_ ?_ <;> unfold rhBdyFun <;>
      rw [if_neg (by dsimp only; omega), if_pos (by dsimp only; omega)]
    · dsimp only; omega
    · dsimp only; omega
  · refine key (3 * k + 1 - b).toNat (by omega) ?_ ?_ ?_ <;> unfold rhBdyFun <;>
      rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
        if_pos (by dsimp only; omega)]
    · dsimp only; omega
    · dsimp only; omega
  · omega
lemma rhBdy_next (k : ℕ) (i j : Fin (4 * k)) (h : j.val = (i.val + 1) % (4 * k)) :
    (rhBdyFun k j).1 = (rhBdyFun k i).1 + Eisenstein.rot (rhBdyFun k i).2 := by
  have hi := i.isLt
  have hj : (i.val + 1 < 4 * k ∧ j.val = i.val + 1) ∨ (i.val + 1 = 4 * k ∧ j.val = 0) := by
    rcases Nat.lt_or_ge (i.val + 1) (4 * k) with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h; exact Or.inl ⟨h', h⟩
    · have he : i.val + 1 = 4 * k := by omega
      rw [he, Nat.mod_self] at h; exact Or.inr ⟨he, h⟩
  unfold rhBdyFun
  split_ifs <;> apply Eisenstein.ext <;>
    simp [Eisenstein.rot_three, Eisenstein.rot_four] <;> omega
lemma rhBdy_tail_inj (k : ℕ) : Function.Injective fun i => (rhBdyFun k i).1 := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have h1 := congrArg Eisenstein.re h
  have h2 := congrArg Eisenstein.im h
  apply Fin.ext
  revert h1 h2
  dsimp only [rhBdyFun]
  split_ifs <;> intro h1 h2 <;> dsimp only at h1 h2 <;> omega
lemma rhPatch_hex (k : ℕ) : IsHexPatch (rhPatch k) := by
  obtain ⟨a, a', b, b', c, c', h⟩ := stdRhombus_hex k
  refine ⟨a + 1, a' + 1, b + 1, b' + 1, c + 2, c' + 2, fun z d => ?_⟩
  rw [mem_rhPatch, ← mem_stdRhombusDarts, h]
  have hshift : ∀ w : Eisenstein, InHex a a' b b' c c' (w - ⟨1, 1⟩) ↔
      InHex (a + 1) (a' + 1) (b + 1) (b' + 1) (c + 2) (c' + 2) w := by
    intro w
    simp only [InHex, Eisenstein.sub_re, Eisenstein.sub_im]
    omega
  simp only [sub_add_eq_add_sub, hshift]
lemma rhBdy_dir (k : ℕ) (i : Fin (4 * k)) (a : Fin 4) (ha : a.val = i.val / k) :
    (rhBdyFun k i).2 = ![1, 3, 4, 0] a := by
  have hi := i.isLt
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by subst h; omega
  have h1 : i.val / k < 1 ↔ i.val < 1 * k := Nat.div_lt_iff_lt_mul hk0
  have h2 : i.val / k < 2 ↔ i.val < 2 * k := Nat.div_lt_iff_lt_mul hk0
  have h3 : i.val / k < 3 ↔ i.val < 3 * k := Nat.div_lt_iff_lt_mul hk0
  have h4 := a.isLt
  unfold rhBdyFun
  split_ifs with c1 c2 c3
  · obtain rfl : a = 0 := Fin.ext (by
      have := h1.mpr (by omega); rw [ha, Fin.val_zero]; omega)
    rfl
  · obtain rfl : a = 1 := Fin.ext (by
      have e1 : ¬ i.val / k < 1 := fun h => by have := h1.mp h; omega
      have := h2.mpr c2; rw [ha, Fin.val_one]; omega)
    rfl
  · obtain rfl : a = 2 := Fin.ext (by
      have e2 : ¬ i.val / k < 2 := fun h => c2 (h2.mp h)
      have := h3.mpr c3; rw [ha, Fin.val_two]; omega)
    rfl
  · obtain rfl : a = 3 := Fin.ext (by
      have e3 : ¬ i.val / k < 3 := fun h => c3 (h3.mp h)
      change a.val = 3; omega)
    rfl
noncomputable def rhE : Fin 4 → P2 :=
  ![!₂[1 / 2, -(Real.sqrt 3 / 2)], !₂[1 / 2, Real.sqrt 3 / 2], !₂[-(1 / 2), Real.sqrt 3 / 2],
    !₂[-(1 / 2), -(Real.sqrt 3 / 2)] ]
noncomputable def rhO (L : ℝ) : Fin 4 → P2 :=
  ![triV0, reflectY (triV2 L), triV1 L, triV2 L]
end ErdosOler.Disk
end
section
namespace ErdosOler.Foundations.F1
open scoped BigOperators
open ErdosOler.M2
def onSeg (A B q : P2) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ q = (1 - t) • A + t • B
lemma onSeg_symm {A B q : P2} : onSeg A B q ↔ onSeg B A q := by
  constructor <;> rintro ⟨t, ht0, ht1, hq⟩
  · refine ⟨1 - t, by linarith, by linarith, ?_⟩
    rw [hq, show 1 - (1 - t) = t by ring, add_comm]
  · refine ⟨1 - t, by linarith, by linarith, ?_⟩
    rw [hq, show 1 - (1 - t) = t by ring, add_comm]
lemma left_mem_onSeg (A B : P2) : onSeg A B A :=
  ⟨0, le_rfl, by norm_num, by simp⟩
lemma right_mem_onSeg (A B : P2) : onSeg A B B :=
  ⟨1, by norm_num, le_rfl, by simp⟩
lemma det2_eq_zero_of_onSeg {A B q : P2} (h : onSeg A B q) :
    det2 (B - A) (q - A) = 0 := by
  rcases h with ⟨t, _, _, rfl⟩
  unfold det2
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
def nextIdx {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩
def onPoly {m : ℕ} (hm : 0 < m) (γ : Fin m → P2) (q : P2) : Prop :=
  ∃ i : Fin m, onSeg (γ i) (γ (nextIdx hm i)) q
noncomputable def edgeWind (A B q : P2) : ℤ :=
  if A 1 ≤ q 1 ∧ q 1 < B 1 ∧ 0 < det2 (B - A) (q - A) then 1
  else if B 1 ≤ q 1 ∧ q 1 < A 1 ∧ det2 (B - A) (q - A) < 0 then -1
  else 0
lemma det2_rev_edge (A B q : P2) :
    det2 (A - B) (q - B) = -det2 (B - A) (q - A) := by
  unfold det2
  simp only [PiLp.sub_apply]
  ring
lemma edgeWind_symm (A B q : P2) : edgeWind B A q = -edgeWind A B q := by
  unfold edgeWind
  rw [det2_rev_edge]
  simp only [neg_pos, neg_lt_zero]
  by_cases h1 : B 1 ≤ q 1 ∧ q 1 < A 1 ∧ det2 (B - A) (q - A) < 0
  · have h2 : ¬ (A 1 ≤ q 1 ∧ q 1 < B 1 ∧ 0 < det2 (B - A) (q - A)) := fun h => by linarith [h1.2.2, h.2.2]
    simp [h1, h2]
  · by_cases h2 : A 1 ≤ q 1 ∧ q 1 < B 1 ∧ 0 < det2 (B - A) (q - A)
    · simp [h1, h2]
    · simp [h1, h2]
noncomputable def plWinding {m : ℕ} (hm : 0 < m) (γ : Fin m → P2) (q : P2) : ℤ :=
  ∑ i : Fin m, edgeWind (γ i) (γ (nextIdx hm i)) q
noncomputable def triWind (A B C q : P2) : ℤ :=
  edgeWind A B q + edgeWind B C q + edgeWind C A q
lemma edgeWind_eq_zero_of_y_le {A B q : P2} (hA : A 1 ≤ q 1) (hB : B 1 ≤ q 1) :
    edgeWind A B q = 0 := by
  unfold edgeWind
  have h1 : ¬ (q 1 < B 1) := not_lt.mpr hB
  have h2 : ¬ (q 1 < A 1) := not_lt.mpr hA
  simp [h1, h2]
lemma edgeWind_eq_zero_of_y_gt {A B q : P2} (hA : q 1 < A 1) (hB : q 1 < B 1) :
    edgeWind A B q = 0 := by
  unfold edgeWind
  have h1 : ¬ (A 1 ≤ q 1) := not_le.mpr hA
  have h2 : ¬ (B 1 ≤ q 1) := not_le.mpr hB
  simp [h1, h2]
lemma edgeWind_eq_zero_of_x_le {A B q : P2} (hA : A 0 ≤ q 0) (hB : B 0 ≤ q 0) :
    edgeWind A B q = 0 := by
  unfold edgeWind
  split_ifs with h1 h2
  · rcases h1 with ⟨hy1, hy2, hdet⟩
    have hdet' : det2 (B - A) (q - A) =
        (B 0 - q 0) * (q 1 - A 1) + (A 0 - q 0) * (B 1 - q 1) := by
      unfold det2; simp only [PiLp.sub_apply]; ring
    nlinarith
  · rcases h2 with ⟨hy1, hy2, hdet⟩
    have hdet' : det2 (B - A) (q - A) =
        (B 0 - q 0) * (q 1 - A 1) + (A 0 - q 0) * (B 1 - q 1) := by
      unfold det2; simp only [PiLp.sub_apply]; ring
    nlinarith
  · rfl
theorem plWinding_eq_zero_of_all_y_le {m : ℕ} (hm : 0 < m) (γ : Fin m → P2) {q : P2}
    (h : ∀ i : Fin m, (γ i) 1 ≤ q 1) : plWinding hm γ q = 0 := by
  unfold plWinding
  exact Finset.sum_eq_zero fun i _ => edgeWind_eq_zero_of_y_le (h i) (h (nextIdx hm i))
theorem plWinding_eq_zero_of_all_y_gt {m : ℕ} (hm : 0 < m) (γ : Fin m → P2) {q : P2}
    (h : ∀ i : Fin m, q 1 < (γ i) 1) : plWinding hm γ q = 0 := by
  unfold plWinding
  exact Finset.sum_eq_zero fun i _ => edgeWind_eq_zero_of_y_gt (h i) (h (nextIdx hm i))
theorem plWinding_eq_zero_of_all_x_le {m : ℕ} (hm : 0 < m) (γ : Fin m → P2) {q : P2}
    (h : ∀ i : Fin m, (γ i) 0 ≤ q 0) : plWinding hm γ q = 0 := by
  unfold plWinding
  exact Finset.sum_eq_zero fun i _ => edgeWind_eq_zero_of_x_le (h i) (h (nextIdx hm i))
private noncomputable def vCobdy (V q q' : P2) : ℤ :=
  if V 1 = q 1 ∧ q 0 < V 0 ∧ q' 1 < V 1 then 1 else 0
private noncomputable def edgeWindShift (A B q q' : P2) : ℤ :=
  edgeWind A B q' + vCobdy A q q' - vCobdy B q q'
private lemma edgeWindShift_symm (A B q q' : P2) :
    edgeWindShift B A q q' = -edgeWindShift A B q q' := by
  unfold edgeWindShift
  rw [edgeWind_symm]
  ring
private lemma sum_edgeWindShift_eq_plWinding {m : ℕ} (hm : 0 < m) (γ : Fin m → P2) (q q' : P2) :
    ∑ i : Fin m, edgeWindShift (γ i) (γ (nextIdx hm i)) q q' = plWinding hm γ q' := by
  unfold edgeWindShift plWinding
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hbij : ∑ i : Fin m, vCobdy (γ (nextIdx hm i)) q q' = ∑ i : Fin m, vCobdy (γ i) q q' := by
    refine Finset.sum_bij (fun i _ => nextIdx hm i) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro i _ j _ h
      have h1 : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val h
      apply Fin.ext
      by_cases hi : i.1 + 1 < m <;> by_cases hj : j.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1; omega
      · have hj' : j.1 + 1 = m := by omega
        rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at h1; omega
      · have hi' : i.1 + 1 = m := by omega
        rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at h1; omega
      · omega
    · intro j _
      by_cases hj : j.1 = 0
      · refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        simp only [nextIdx, Nat.sub_add_cancel hm, Nat.mod_self, hj]
      · refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        simp only [nextIdx, Nat.sub_add_cancel (show 1 ≤ j.1 by omega), Nat.mod_eq_of_lt j.2]
  rw [hbij]
  ring
private lemma abs_coord_sub_le_dist (p q : P2) (i : Fin 2) : |p i - q i| ≤ dist p q := by
  have h1 : (p i - q i) ^ 2 ≤ dist p q ^ 2 := by
    rw [dist_sq_eq]
    fin_cases i
    · change (p 0 - q 0) ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2
      nlinarith [sq_nonneg (p 1 - q 1)]
    · change (p 1 - q 1) ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2
      nlinarith [sq_nonneg (p 0 - q 0)]
  exact (abs_le_of_sq_le_sq' (by nlinarith [sq_abs (p i - q i)]) dist_nonneg).2
private lemma onSeg_of_det2_zero_of_y_between {A B q : P2}
    (hdet : det2 (B - A) (q - A) = 0)
    (hy : (A 1 ≤ q 1 ∧ q 1 ≤ B 1) ∨ (B 1 ≤ q 1 ∧ q 1 ≤ A 1))
    (hne : A 1 ≠ B 1) : onSeg A B q := by
  let t : ℝ := (q 1 - A 1) / (B 1 - A 1)
  have hden : B 1 - A 1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have ht0 : 0 ≤ t := by
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  have ht1 : t ≤ 1 := by
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt : A 1 < B 1 := lt_of_le_of_ne (le_trans h1 h2) hne
      rw [div_le_one (by linarith)]; linarith
    · have hlt : B 1 < A 1 := lt_of_le_of_ne (le_trans h1 h2) hne.symm
      rw [div_le_iff_of_neg (by linarith)]; linarith
  refine ⟨t, ht0, ht1, ?_⟩
  apply p2_ext
  · change q 0 = (1 - t) * A 0 + t * B 0
    unfold det2 at hdet
    simp only [PiLp.sub_apply] at hdet
    dsimp [t]
    field_simp
    linarith
  · change q 1 = (1 - t) * A 1 + t * B 1
    dsimp [t]
    field_simp
    ring
private lemma same_side_x_of_horiz_not_onSeg {A B q : P2}
    (hA : A 1 = q 1) (hB : B 1 = q 1) (hnot : ¬ onSeg A B q) :
    (A 0 < q 0 ∧ B 0 < q 0) ∨ (q 0 < A 0 ∧ q 0 < B 0) := by
  by_contra h
  push Not at h
  have hbetween : (A 0 ≤ q 0 ∧ q 0 ≤ B 0) ∨ (B 0 ≤ q 0 ∧ q 0 ≤ A 0) := by
    by_cases h1 : A 0 ≤ q 0
    · by_cases h2 : q 0 ≤ B 0
      · exact Or.inl ⟨h1, h2⟩
      · exfalso
        have hltB : B 0 < q 0 := lt_of_not_ge h2
        rcases eq_or_lt_of_le h1 with heq | hltA
        · exact hnot (by
            have : q = A := p2_ext heq.symm hA.symm
            rw [this]; exact left_mem_onSeg A B)
        · linarith [h.1 hltA]
    · push Not at h1
      by_cases h2 : B 0 ≤ q 0
      · exact Or.inr ⟨h2, le_of_lt h1⟩
      · push Not at h2
        exfalso; linarith [h.2 h1]
  apply hnot
  by_cases hAB : A 0 = B 0
  · have hq0 : q 0 = A 0 := by rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have : q = A := p2_ext hq0 hA.symm
    rw [this]; exact left_mem_onSeg A B
  · let t : ℝ := (q 0 - A 0) / (B 0 - A 0)
    have hden : B 0 - A 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
    have ht0 : 0 ≤ t := by
      rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    have ht1 : t ≤ 1 := by
      rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hlt : A 0 < B 0 := lt_of_le_of_ne (le_trans h1 h2) hAB
        rw [div_le_one (by linarith)]; linarith
      · have hlt : B 0 < A 0 := lt_of_le_of_ne (le_trans h1 h2) (Ne.symm hAB)
        rw [div_le_iff_of_neg (by linarith)]; linarith
    refine ⟨t, ht0, ht1, ?_⟩
    apply p2_ext
    · change q 0 = (1 - t) * A 0 + t * B 0; dsimp [t]; field_simp; ring
    · change q 1 = (1 - t) * A 1 + t * B 1; rw [hA, hB]; ring
private lemma exists_ball_det2_pos {A B q : P2} (h : 0 < det2 (B - A) (q - A)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q' : P2, dist q' q < ε → 0 < det2 (B - A) (q' - A) := by
  let M : ℝ := |B 0 - A 0| + |B 1 - A 1| + 1
  have hM : 0 < M := by positivity
  refine ⟨det2 (B - A) (q - A) / M, div_pos h hM, fun q' hq' => ?_⟩
  have hdiff : det2 (B - A) (q' - A) - det2 (B - A) (q - A) =
      (B 0 - A 0) * (q' 1 - q 1) - (B 1 - A 1) * (q' 0 - q 0) := by
    unfold det2; simp only [PiLp.sub_apply]; ring
  have h0 := abs_coord_sub_le_dist q' q 0
  have h1 := abs_coord_sub_le_dist q' q 1
  have habs : |det2 (B - A) (q' - A) - det2 (B - A) (q - A)| ≤
      (|B 0 - A 0| + |B 1 - A 1|) * dist q' q := by
    rw [hdiff]
    calc |(B 0 - A 0) * (q' 1 - q 1) - (B 1 - A 1) * (q' 0 - q 0)|
        ≤ |(B 0 - A 0) * (q' 1 - q 1)| + |(B 1 - A 1) * (q' 0 - q 0)| := abs_sub _ _
      _ = |B 0 - A 0| * |q' 1 - q 1| + |B 1 - A 1| * |q' 0 - q 0| := by rw [abs_mul, abs_mul]
      _ ≤ |B 0 - A 0| * dist q' q + |B 1 - A 1| * dist q' q := by
            gcongr
      _ = (|B 0 - A 0| + |B 1 - A 1|) * dist q' q := by ring
  have hlt : (|B 0 - A 0| + |B 1 - A 1|) * dist q' q < det2 (B - A) (q - A) := by
    have hlt1 : M * dist q' q < det2 (B - A) (q - A) := by
      rwa [lt_div_iff₀ hM, mul_comm] at hq'
    have hnn : 0 ≤ dist q' q := dist_nonneg
    nlinarith
  have := (abs_le.mp habs).1
  linarith
private lemma exists_ball_det2_neg {A B q : P2} (h : det2 (B - A) (q - A) < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q' : P2, dist q' q < ε → det2 (B - A) (q' - A) < 0 := by
  have hpos : 0 < det2 (A - B) (q - B) := by rw [det2_rev_edge]; linarith
  obtain ⟨ε, hε, hball⟩ := exists_ball_det2_pos hpos
  refine ⟨ε, hε, fun q' hq' => ?_⟩
  have := hball q' hq'
  rw [det2_rev_edge] at this
  linarith
private lemma edgeWindShift_locally_constant_aux {A B q : P2}
    (hA : A 1 = q 1) (hB_ne : B 1 ≠ q 1) (hnot : ¬ onSeg A B q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q' : P2, dist q' q < ε →
      edgeWindShift A B q q' = edgeWindShift A B q q := by
  have hAx_ne : A 0 ≠ q 0 := by
    intro heq
    apply hnot
    have : q = A := p2_ext heq.symm hA.symm
    rw [this]; exact left_mem_onSeg A B
  have hdet_eq : det2 (B - A) (q - A) = -(B 1 - A 1) * (q 0 - A 0) := by
    unfold det2; simp only [PiLp.sub_apply]; rw [hA]; ring
  rcases lt_or_gt_of_ne hB_ne with hBlt | hBgt
  ·
    rcases lt_or_gt_of_ne hAx_ne with hAx_lt | hAx_gt
    ·
      have hdet_pos : 0 < det2 (B - A) (q - A) := by rw [hdet_eq]; nlinarith
      obtain ⟨ε1, hε1, hball⟩ := exists_ball_det2_pos hdet_pos
      refine ⟨min ε1 (q 1 - B 1), lt_min hε1 (by linarith), fun q' hq' => ?_⟩
      have hd1 : dist q' q < ε1 := lt_of_lt_of_le hq' (min_le_left _ _)
      have hd2 : dist q' q < q 1 - B 1 := lt_of_lt_of_le hq' (min_le_right _ _)
      have hyB : B 1 < q' 1 := by
        have := (abs_le.mp (abs_coord_sub_le_dist q' q 1)).1; linarith
      have hdet' := hball q' hd1
      unfold edgeWindShift edgeWind vCobdy
      have hnotAx : ¬ (q 0 < A 0) := not_lt.mpr (le_of_lt hAx_lt)
      have hnotB : ¬ (B 1 = q 1) := hB_ne
      simp [hnotAx, hnotB, not_lt.mpr (le_of_lt hyB), not_lt.mpr (le_of_lt hdet'),
        not_lt.mpr (le_of_lt hdet_pos), not_lt.mpr (le_of_lt hBlt)]
    ·
      have hdet_neg : det2 (B - A) (q - A) < 0 := by rw [hdet_eq]; nlinarith
      obtain ⟨ε1, hε1, hball⟩ := exists_ball_det2_neg hdet_neg
      refine ⟨min ε1 (q 1 - B 1), lt_min hε1 (by linarith), fun q' hq' => ?_⟩
      have hd1 : dist q' q < ε1 := lt_of_lt_of_le hq' (min_le_left _ _)
      have hd2 : dist q' q < q 1 - B 1 := lt_of_lt_of_le hq' (min_le_right _ _)
      have hyB : B 1 < q' 1 := by
        have := (abs_le.mp (abs_coord_sub_le_dist q' q 1)).1; linarith
      have hdet' := hball q' hd1
      unfold edgeWindShift edgeWind vCobdy
      have hnotB : ¬ (B 1 = q 1) := hB_ne
      by_cases hlt : q' 1 < q 1
      · simp [hA, hAx_gt, hlt, hnotB, le_of_lt hyB, hdet', not_lt.mpr (le_of_lt hyB),
          not_lt.mpr (le_of_lt hBlt)]
      · simp [hA, hAx_gt, hlt, hnotB, not_lt.mpr (le_of_lt hyB), not_lt.mpr (le_of_lt hBlt)]
  ·
    rcases lt_or_gt_of_ne hAx_ne with hAx_lt | hAx_gt
    ·
      have hdet_neg : det2 (B - A) (q - A) < 0 := by rw [hdet_eq]; nlinarith
      obtain ⟨ε1, hε1, hball⟩ := exists_ball_det2_neg hdet_neg
      refine ⟨min ε1 (B 1 - q 1), lt_min hε1 (by linarith), fun q' hq' => ?_⟩
      have hd1 : dist q' q < ε1 := lt_of_lt_of_le hq' (min_le_left _ _)
      have hd2 : dist q' q < B 1 - q 1 := lt_of_lt_of_le hq' (min_le_right _ _)
      have hyB : q' 1 < B 1 := by
        have := (abs_le.mp (abs_coord_sub_le_dist q' q 1)).2; linarith
      have hdet' := hball q' hd1
      unfold edgeWindShift edgeWind vCobdy
      have hnotAx : ¬ (q 0 < A 0) := not_lt.mpr (le_of_lt hAx_lt)
      have hnotB : ¬ (B 1 = q 1) := hB_ne
      simp [hnotAx, hnotB, not_le.mpr hyB, not_lt.mpr (le_of_lt hdet'),
        not_lt.mpr (le_of_lt hdet_neg), not_le.mpr hBgt]
    ·
      have hdet_pos : 0 < det2 (B - A) (q - A) := by rw [hdet_eq]; nlinarith
      obtain ⟨ε1, hε1, hball⟩ := exists_ball_det2_pos hdet_pos
      refine ⟨min ε1 (B 1 - q 1), lt_min hε1 (by linarith), fun q' hq' => ?_⟩
      have hd1 : dist q' q < ε1 := lt_of_lt_of_le hq' (min_le_left _ _)
      have hd2 : dist q' q < B 1 - q 1 := lt_of_lt_of_le hq' (min_le_right _ _)
      have hyB : q' 1 < B 1 := by
        have := (abs_le.mp (abs_coord_sub_le_dist q' q 1)).2; linarith
      have hdet' := hball q' hd1
      unfold edgeWindShift edgeWind vCobdy
      have hnotB : ¬ (B 1 = q 1) := hB_ne
      by_cases hlt : q' 1 < q 1
      · simp [hA, hAx_gt, hlt, hnotB, not_le.mpr hlt, not_le.mpr hyB, hBgt, hdet_pos]
      · have hle : q 1 ≤ q' 1 := le_of_not_gt hlt
        simp [hA, hAx_gt, hlt, hle, hnotB, hyB, hdet', hBgt, hdet_pos]
private lemma edgeWindShift_locally_constant {A B q : P2} (hnot : ¬ onSeg A B q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q' : P2, dist q' q < ε →
      edgeWindShift A B q q' = edgeWindShift A B q q := by
  by_cases hA : A 1 = q 1
  · by_cases hB : B 1 = q 1
    ·
      refine ⟨1, by norm_num, fun q' _ => ?_⟩
      have hside := same_side_x_of_horiz_not_onSeg hA hB hnot
      have hew : ∀ p : P2, edgeWind A B p = 0 := fun p => by
        unfold edgeWind; rw [hA, hB]; split_ifs with h1 h2 <;> linarith
      unfold edgeWindShift vCobdy
      rw [hew q', hew q, hA, hB]
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [not_lt.mpr (le_of_lt h1), not_lt.mpr (le_of_lt h2)]
      · simp [h1, h2]
    · exact edgeWindShift_locally_constant_aux hA hB hnot
  · by_cases hB : B 1 = q 1
    · have hnot' : ¬ onSeg B A q := fun h => hnot (onSeg_symm.mp h)
      obtain ⟨ε, hε, hball⟩ := edgeWindShift_locally_constant_aux hB hA hnot'
      refine ⟨ε, hε, fun q' hq' => ?_⟩
      have h := hball q' hq'
      rw [edgeWindShift_symm A B q q', edgeWindShift_symm A B q q] at h
      exact neg_inj.mp h
    ·
      let δy : ℝ := min |q 1 - A 1| |q 1 - B 1|
      have hδy : 0 < δy := lt_min (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hA)))
        (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hB)))
      have hy_same : ∀ q' : P2, dist q' q < δy →
          (A 1 ≤ q' 1 ↔ A 1 ≤ q 1) ∧ (q' 1 < A 1 ↔ q 1 < A 1) ∧
          (B 1 ≤ q' 1 ↔ B 1 ≤ q 1) ∧ (q' 1 < B 1 ↔ q 1 < B 1) := by
        intro q' hq'
        have h1 : |q' 1 - q 1| < |q 1 - A 1| :=
          lt_of_le_of_lt (abs_coord_sub_le_dist q' q 1) (lt_of_lt_of_le hq' (min_le_left _ _))
        have h2 : |q' 1 - q 1| < |q 1 - B 1| :=
          lt_of_le_of_lt (abs_coord_sub_le_dist q' q 1) (lt_of_lt_of_le hq' (min_le_right _ _))
        rw [abs_lt] at h1 h2
        rcases lt_or_gt_of_ne hA with hAlt | hAgt <;>
        rcases lt_or_gt_of_ne hB with hBlt | hBgt
        · rw [abs_of_pos (by linarith)] at h1; rw [abs_of_pos (by linarith)] at h2
          exact ⟨by constructor <;> intro _ <;> linarith, by constructor <;> intro _ <;> linarith,
                 by constructor <;> intro _ <;> linarith, by constructor <;> intro _ <;> linarith⟩
        · rw [abs_of_pos (by linarith)] at h1; rw [abs_of_neg (by linarith)] at h2
          exact ⟨by constructor <;> intro _ <;> linarith, by constructor <;> intro _ <;> linarith,
                 by constructor <;> intro _ <;> linarith, by constructor <;> intro _ <;> linarith⟩
        · rw [abs_of_neg (by linarith)] at h1; rw [abs_of_pos (by linarith)] at h2
          exact ⟨by constructor <;> intro _ <;> linarith, by constructor <;> intro _ <;> linarith,
                 by constructor <;> intro _ <;> linarith, by constructor <;> intro _ <;> linarith⟩
        · rw [abs_of_neg (by linarith)] at h1; rw [abs_of_neg (by linarith)] at h2
          exact ⟨by constructor <;> intro _ <;> linarith, by constructor <;> intro _ <;> linarith,
                 by constructor <;> intro _ <;> linarith, by constructor <;> intro _ <;> linarith⟩
      by_cases hbetween : (A 1 ≤ q 1 ∧ q 1 < B 1) ∨ (B 1 ≤ q 1 ∧ q 1 < A 1)
      · have hdet_ne : det2 (B - A) (q - A) ≠ 0 := by
          intro h0
          have hAB_ne : A 1 ≠ B 1 := by rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
          exact hnot (onSeg_of_det2_zero_of_y_between h0
            (by rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨h1, le_of_lt h2⟩
                · exact Or.inr ⟨h1, le_of_lt h2⟩) hAB_ne)
        rcases lt_or_gt_of_ne hdet_ne with hdet_neg | hdet_pos
        · obtain ⟨ε1, hε1, hball⟩ := exists_ball_det2_neg hdet_neg
          refine ⟨min δy ε1, lt_min hδy hε1, fun q' hq' => ?_⟩
          have hy := hy_same q' (lt_of_lt_of_le hq' (min_le_left _ _))
          have hd := hball q' (lt_of_lt_of_le hq' (min_le_right _ _))
          unfold edgeWindShift edgeWind vCobdy
          simp [hA, hB, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2,
            not_lt.mpr (le_of_lt hd), not_lt.mpr (le_of_lt hdet_neg), hd, hdet_neg]
        · obtain ⟨ε1, hε1, hball⟩ := exists_ball_det2_pos hdet_pos
          refine ⟨min δy ε1, lt_min hδy hε1, fun q' hq' => ?_⟩
          have hy := hy_same q' (lt_of_lt_of_le hq' (min_le_left _ _))
          have hd := hball q' (lt_of_lt_of_le hq' (min_le_right _ _))
          unfold edgeWindShift edgeWind vCobdy
          simp [hA, hB, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2,
            not_lt.mpr (le_of_lt hd), not_lt.mpr (le_of_lt hdet_pos), hd, hdet_pos]
      · refine ⟨δy, hδy, fun q' hq' => ?_⟩
        have hy := hy_same q' hq'
        push Not at hbetween
        have h1 : ¬ (A 1 ≤ q 1 ∧ q 1 < B 1 ∧ 0 < det2 (B - A) (q - A)) :=
          fun h => not_le.mpr h.2.1 (hbetween.1 h.1)
        have h2 : ¬ (B 1 ≤ q 1 ∧ q 1 < A 1 ∧ det2 (B - A) (q - A) < 0) :=
          fun h => not_le.mpr h.2.1 (hbetween.2 h.1)
        have h1' : ¬ (A 1 ≤ q' 1 ∧ q' 1 < B 1 ∧ 0 < det2 (B - A) (q' - A)) :=
          fun h => not_le.mpr (hy.2.2.2.mp h.2.1) (hbetween.1 (hy.1.mp h.1))
        have h2' : ¬ (B 1 ≤ q' 1 ∧ q' 1 < A 1 ∧ det2 (B - A) (q' - A) < 0) :=
          fun h => not_le.mpr (hy.2.1.mp h.2.1) (hbetween.2 (hy.2.2.1.mp h.1))
        unfold edgeWindShift edgeWind vCobdy
        simp [hA, hB, h1, h2, h1', h2']
theorem plWinding_locally_constant {m : ℕ} (hm : 0 < m) (γ : Fin m → P2)
    {q : P2} (hq : ¬ onPoly hm γ q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q' : P2, dist q' q < ε → plWinding hm γ q' = plWinding hm γ q := by
  have hex : ∀ i : Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ q' : P2, dist q' q < ε →
      edgeWindShift (γ i) (γ (nextIdx hm i)) q q' = edgeWindShift (γ i) (γ (nextIdx hm i)) q q := by
    intro i
    exact edgeWindShift_locally_constant (fun h => hq ⟨i, h⟩)
  choose εf hεf_pos hεf_eq using hex
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let ε : ℝ := (Finset.univ : Finset (Fin m)).inf' hne εf
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun i _ => hεf_pos i
  refine ⟨ε, hε_pos, fun q' hq' => ?_⟩
  rw [← sum_edgeWindShift_eq_plWinding hm γ q q', ← sum_edgeWindShift_eq_plWinding hm γ q q]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact hεf_eq i q' (lt_of_lt_of_le hq' (Finset.inf'_le εf (Finset.mem_univ i)))
theorem plWinding_eq_of_path {m : ℕ} (hm : 0 < m) (γ : Fin m → P2)
    {a b : ℝ} (hab : a ≤ b) {c : ℝ → P2}
    (hc_cont : ContinuousOn c (Set.Icc a b))
    (hc_disj : ∀ t ∈ Set.Icc a b, ¬ onPoly hm γ (c t)) :
    plWinding hm γ (c a) = plWinding hm γ (c b) := by
  let f : ℝ → ℤ := fun t => plWinding hm γ (c t)
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    intro t ht
    obtain ⟨ε, hε, hball⟩ := plWinding_locally_constant hm γ (hc_disj t ht)
    have hcont_t := Metric.continuousWithinAt_iff.mp (hc_cont t ht) ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := hcont_t
    rw [ContinuousWithinAt, tendsto_nhds]
    intro s _ hft
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ), self_mem_nhdsWithin] with r hr hrmem
    have heq : f r = f t := hball (c r) (hδ_ball hrmem hr)
    show f r ∈ s
    rwa [heq]
  have hpre : IsPreconnected (f '' Set.Icc a b) := isPreconnected_Icc.image f hf_cont
  have hsub : (f '' Set.Icc a b).Subsingleton := by
    intro x hx y hy
    by_contra hne
    have hcov : f '' Set.Icc a b ⊆ {x} ∪ {x}ᶜ := fun z _ => by by_cases hz : z = x <;> simp [hz]
    have hne1 : (f '' Set.Icc a b ∩ {x}).Nonempty := ⟨x, hx, rfl⟩
    have hne2 : (f '' Set.Icc a b ∩ {x}ᶜ).Nonempty := ⟨y, hy, fun h => hne h.symm⟩
    rcases hpre {x} {x}ᶜ (isOpen_discrete _) (isOpen_discrete _) hcov hne1 hne2 with ⟨z, _, hz1, hz2⟩
    exact hz2 hz1
  exact hsub ⟨a, ⟨le_rfl, hab⟩, rfl⟩ ⟨b, ⟨hab, le_rfl⟩, rfl⟩
theorem plWinding_eq_of_seg {m : ℕ} (hm : 0 < m) (γ : Fin m → P2) {p₁ p₂ : P2}
    (hdisj : ∀ q : P2, onSeg p₁ p₂ q → ¬ onPoly hm γ q) :
    plWinding hm γ p₁ = plWinding hm γ p₂ := by
  let c : ℝ → P2 := fun t => (1 - t) • p₁ + t • p₂
  have hc_cont : ContinuousOn c (Set.Icc 0 1) := by
    unfold c; fun_prop
  have h := plWinding_eq_of_path hm γ (by norm_num : (0 : ℝ) ≤ 1) hc_cont
    (fun t ht => hdisj (c t) ⟨t, ht.1, ht.2, rfl⟩)
  simpa [c] using h
open Classical in
theorem triWind_eq_ite_openTriPt {A B C q : P2}
    (hpos : 0 < det2 (B - A) (C - A))
    (hAB : ¬ onSeg A B q) (hBC : ¬ onSeg B C q) (hCA : ¬ onSeg C A q) :
    triWind A B C q = if openTriPt A B C q then 1 else 0 := by
  by_cases hin : openTriPt A B C q
  · rw [if_pos hin]
    rcases hin with ⟨hd1, hd2, hd3⟩
    have hsum_det : det2 (C - B) (q - B) + det2 (A - C) (q - C) + det2 (B - A) (q - A) =
        det2 (B - A) (C - A) := by
      unfold det2; simp only [PiLp.sub_apply]; ring
    have hq1_id : det2 (B - A) (C - A) * q 1 =
        det2 (C - B) (q - B) * A 1 + det2 (A - C) (q - C) * B 1 + det2 (B - A) (q - A) * C 1 := by
      unfold det2; simp only [PiLp.sub_apply]; ring
    have hnot_all_le : ¬ (A 1 ≤ q 1 ∧ B 1 ≤ q 1 ∧ C 1 ≤ q 1) := by
      rintro ⟨h1, h2, h3⟩
      have hA_nn : 0 ≤ det2 (C - B) (q - B) * (q 1 - A 1) := mul_nonneg hd2.le (by linarith)
      have hB_nn : 0 ≤ det2 (A - C) (q - C) * (q 1 - B 1) := mul_nonneg hd3.le (by linarith)
      have hC_nn : 0 ≤ det2 (B - A) (q - A) * (q 1 - C 1) := mul_nonneg hd1.le (by linarith)
      have hzero : det2 (C - B) (q - B) * (q 1 - A 1) + det2 (A - C) (q - C) * (q 1 - B 1) +
          det2 (B - A) (q - A) * (q 1 - C 1) = 0 := by linear_combination hq1_id + q 1 * hsum_det
      have heqA : A 1 = q 1 := by nlinarith
      have heqB : B 1 = q 1 := by nlinarith
      have heqC : C 1 = q 1 := by nlinarith
      have hdet0 : det2 (B - A) (C - A) = 0 := by
        unfold det2; simp only [PiLp.sub_apply]; rw [heqA, heqB, heqC]; ring
      linarith
    have hnot_all_gt : ¬ (q 1 < A 1 ∧ q 1 < B 1 ∧ q 1 < C 1) := by
      rintro ⟨h1, h2, h3⟩
      have hA_p : 0 < det2 (C - B) (q - B) * (A 1 - q 1) := mul_pos hd2 (by linarith)
      have hB_p : 0 < det2 (A - C) (q - C) * (B 1 - q 1) := mul_pos hd3 (by linarith)
      have hC_p : 0 < det2 (B - A) (q - A) * (C 1 - q 1) := mul_pos hd1 (by linarith)
      have hzero : det2 (C - B) (q - B) * (A 1 - q 1) + det2 (A - C) (q - C) * (B 1 - q 1) +
          det2 (B - A) (q - A) * (C 1 - q 1) = 0 := by linear_combination -hq1_id - q 1 * hsum_det
      linarith
    unfold triWind edgeWind
    by_cases hA : A 1 ≤ q 1 <;> by_cases hB : B 1 ≤ q 1 <;> by_cases hC : C 1 ≤ q 1
    · exact absurd ⟨hA, hB, hC⟩ hnot_all_le
    · have hC' : q 1 < C 1 := lt_of_not_ge hC
      simp [hA, hB, hC, hC', hd1, hd2, hd3, not_lt.mpr hA, not_lt.mpr hB, not_lt.mpr (le_of_lt hd3)]
    · have hB' : q 1 < B 1 := lt_of_not_ge hB
      simp [hA, hB, hB', hC, hd1, hd2, hd3, not_lt.mpr hA, not_lt.mpr hC, not_lt.mpr (le_of_lt hd2)]
    · have hB' : q 1 < B 1 := lt_of_not_ge hB
      have hC' : q 1 < C 1 := lt_of_not_ge hC
      simp [hA, hB, hB', hC, hC', hd1, hd2, hd3, not_lt.mpr hA, not_lt.mpr (le_of_lt hd3)]
    · have hA' : q 1 < A 1 := lt_of_not_ge hA
      simp [hA, hA', hB, hC, hd1, hd2, hd3, not_lt.mpr hB, not_lt.mpr hC, not_lt.mpr (le_of_lt hd1)]
    · have hA' : q 1 < A 1 := lt_of_not_ge hA
      have hC' : q 1 < C 1 := lt_of_not_ge hC
      simp [hA, hA', hB, hC, hC', hd1, hd2, hd3, not_lt.mpr hB, not_lt.mpr (le_of_lt hd1)]
    · have hA' : q 1 < A 1 := lt_of_not_ge hA
      have hB' : q 1 < B 1 := lt_of_not_ge hB
      simp [hA, hA', hB, hB', hC, hd1, hd2, hd3, not_lt.mpr hC, not_lt.mpr (le_of_lt hd2)]
    · exact absurd ⟨lt_of_not_ge hA, lt_of_not_ge hB, lt_of_not_ge hC⟩ hnot_all_gt
  · rw [if_neg hin]
    let γ : Fin 3 → P2 := ![A, B, C]
    have htw : triWind A B C q = plWinding (by norm_num : 0 < 3) γ q := by
      unfold triWind plWinding
      rw [Fin.sum_univ_three]
      rfl
    rw [htw]
    have hnot_poly : ¬ onPoly (by norm_num : 0 < 3) γ q := by
      rintro ⟨i, hi⟩
      fin_cases i
      · exact hAB hi
      · exact hBC hi
      · exact hCA hi
    have hwalk : ∀ (P Q R : P2),
        0 < det2 (Q - P) (R - P) → det2 (Q - P) (q - P) ≤ 0 →
        (∀ x : P2, onPoly (by norm_num : 0 < 3) γ x → 0 ≤ det2 (Q - P) (x - P)) →
        plWinding (by norm_num : 0 < 3) γ q = 0 := by
      intro P Q R hPQR hq_le hpoly_nn
      let nOut : P2 := !₂[Q 1 - P 1, -(Q 0 - P 0)]
      have hQP_ne : P ≠ Q := by
        intro heq; subst heq
        have : det2 (P - P) (R - P) = 0 := by unfold det2; simp
        linarith
      have hnorm_pos : 0 < normSq2 (Q - P) := by
        rw [normSq2_sub_eq_dist_sq]; exact sq_pos_of_pos (dist_pos.mpr hQP_ne.symm)
      have hdet_ray : ∀ t : ℝ, det2 (Q - P) ((q + t • nOut) - P) =
          det2 (Q - P) (q - P) - t * normSq2 (Q - P) := by
        intro t
        unfold det2 normSq2 nOut
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      let M : ℝ := 1 + ∑ i : Fin 3, (|(γ i) 0| + |(γ i) 1|)
      have hM_pos : 0 < M := by
        have hnn : 0 ≤ ∑ i : Fin 3, (|(γ i) 0| + |(γ i) 1|) :=
          Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
        linarith
      have hM_bound : ∀ i : Fin 3, |(γ i) 0| ≤ M ∧ |(γ i) 1| ≤ M := fun i => by
        have hle : |(γ i) 0| + |(γ i) 1| ≤ ∑ j : Fin 3, (|(γ j) 0| + |(γ j) 1|) :=
          Finset.single_le_sum (f := fun j : Fin 3 => |(γ j) 0| + |(γ j) 1|)
            (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
        have h0 := abs_nonneg ((γ i) 0)
        have h1 := abs_nonneg ((γ i) 1)
        exact ⟨by linarith, by linarith⟩
      have hM_zero : ∀ p : P2, (M < p 0 ∨ M < p 1 ∨ p 1 < -M) →
          plWinding (by norm_num : 0 < 3) γ p = 0 := by
        intro p hp
        rcases hp with hx | hyhi | hylo
        · exact plWinding_eq_zero_of_all_x_le (by norm_num) γ fun i => by
            have := (abs_le.mp (hM_bound i).1).2; linarith
        · exact plWinding_eq_zero_of_all_y_le (by norm_num) γ fun i => by
            have := (abs_le.mp (hM_bound i).2).2; linarith
        · exact plWinding_eq_zero_of_all_y_gt (by norm_num) γ fun i => by
            have := (abs_le.mp (hM_bound i).2).1; linarith
      have hnOut_ne : nOut 0 ≠ 0 ∨ nOut 1 ≠ 0 := by
        by_contra h0; push Not at h0
        have h1 : Q 1 - P 1 = 0 := by simpa [nOut] using h0.1
        have h2 : Q 0 - P 0 = 0 := by
          have : -(Q 0 - P 0) = 0 := by simpa [nOut] using h0.2
          linarith
        exact hQP_ne (p2_ext (by linarith) (by linarith))
      let T : ℝ := (|q 0| + |q 1| + M + 1) / (max |nOut 0| |nOut 1|)
      have hmax_pos : 0 < max |nOut 0| |nOut 1| := by
        rcases hnOut_ne with h0 | h1
        · exact lt_of_lt_of_le (abs_pos.mpr h0) (le_max_left _ _)
        · exact lt_of_lt_of_le (abs_pos.mpr h1) (le_max_right _ _)
      have hT_pos : 0 < T := div_pos (by positivity) hmax_pos
      have hdisj : ∀ t ∈ Set.Icc (0 : ℝ) T, ¬ onPoly (by norm_num : 0 < 3) γ (q + t • nOut) := by
        intro t ht hon
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simp only [zero_smul, add_zero] at hon; exact hnot_poly hon
        · have h1 := hpoly_nn _ hon
          rw [hdet_ray t] at h1
          nlinarith
      have hpath := plWinding_eq_of_path (by norm_num : 0 < 3) γ hT_pos.le
        (c := fun t => q + t • nOut) (by fun_prop) hdisj
      simp only [zero_smul, add_zero] at hpath
      rw [hpath]
      by_cases h1 : |nOut 1| ≥ |nOut 0|
      · have hmax_eq : max |nOut 0| |nOut 1| = |nOut 1| := max_eq_right h1
        have hT_mul : T * |nOut 1| = |q 0| + |q 1| + M + 1 := by
          dsimp [T]; rw [hmax_eq]; exact div_mul_cancel₀ _ (by linarith)
        have h1_pos : 0 < |nOut 1| := by linarith
        rcases lt_or_gt_of_ne (abs_pos.mp h1_pos) with hn | hp
        · apply hM_zero; right; right
          change q 1 + T * nOut 1 < -M
          rw [abs_of_neg hn] at hT_mul
          have := (abs_le.mp (le_refl |q 1|)).2
          have := abs_nonneg (q 0)
          linarith
        · apply hM_zero; right; left
          change M < q 1 + T * nOut 1
          rw [abs_of_pos hp] at hT_mul
          have := (abs_le.mp (le_refl |q 1|)).1
          have := abs_nonneg (q 0)
          linarith
      · push Not at h1
        have hmax_eq : max |nOut 0| |nOut 1| = |nOut 0| := max_eq_left h1.le
        have hT_mul : T * |nOut 0| = |q 0| + |q 1| + M + 1 := by
          dsimp [T]; rw [hmax_eq]; exact div_mul_cancel₀ _ (by linarith)
        have h0_pos : 0 < |nOut 0| := by linarith
        rcases lt_or_gt_of_ne (abs_pos.mp h0_pos) with hn | hp
        ·
          let pEnd : P2 := q + T • nOut
          have hpEnd_x : pEnd 0 < -M := by
            change q 0 + T * nOut 0 < -M
            rw [abs_of_neg hn] at hT_mul
            have := (abs_le.mp (le_refl |q 0|)).2
            have := abs_nonneg (q 1)
            linarith
          let pTop : P2 := !₂[pEnd 0, M + 1]
          have hseg_disj : ∀ x : P2, onSeg pEnd pTop x → ¬ onPoly (by norm_num : 0 < 3) γ x := by
            rintro x ⟨s, _, _, rfl⟩ ⟨i, u, hu0, hu1, hxi⟩
            have hx0 : ((1 - s) • pEnd + s • pTop) 0 = pEnd 0 := by
              change (1 - s) * pEnd 0 + s * pEnd 0 = pEnd 0; ring
            have hγ0 : -M ≤ ((1 - u) • γ i + u • γ (nextIdx (by norm_num) i)) 0 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              have ha := (abs_le.mp (hM_bound i).1).1
              have hb := (abs_le.mp (hM_bound (nextIdx (by norm_num) i)).1).1
              nlinarith
            have heq0 := congrArg (fun z : P2 => z 0) hxi
            linarith
          rw [plWinding_eq_of_seg (by norm_num) γ hseg_disj]
          apply hM_zero; right; left
          change M < M + 1; linarith
        · apply hM_zero; left
          change M < q 0 + T * nOut 0
          rw [abs_of_pos hp] at hT_mul
          have := (abs_le.mp (le_refl |q 0|)).1
          have := abs_nonneg (q 1)
          linarith
    have hpoly_nonneg : ∀ (P Q R : P2),
        0 < det2 (Q - P) (R - P) →
        (∀ i : Fin 3, 0 ≤ det2 (Q - P) (γ i - P)) →
        ∀ x : P2, onPoly (by norm_num : 0 < 3) γ x → 0 ≤ det2 (Q - P) (x - P) := by
      rintro P Q R _ hall x ⟨i, t, ht0, ht1, rfl⟩
      have hid : det2 (Q - P) (((1 - t) • γ i + t • γ (nextIdx (by norm_num) i)) - P) =
          (1 - t) * det2 (Q - P) (γ i - P) + t * det2 (Q - P) (γ (nextIdx (by norm_num) i) - P) := by
        unfold det2; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hid]
      exact add_nonneg (mul_nonneg (by linarith) (hall i)) (mul_nonneg ht0 (hall (nextIdx (by norm_num) i)))
    have hcases : det2 (B - A) (q - A) ≤ 0 ∨ det2 (C - B) (q - B) ≤ 0 ∨ det2 (A - C) (q - C) ≤ 0 := by
      by_contra h; push Not at h
      exact hin ⟨h.1, h.2.1, h.2.2⟩
    rcases hcases with h1 | h2 | h3
    · refine hwalk A B C hpos h1 (hpoly_nonneg A B C hpos fun i => ?_)
      fin_cases i
      · simp [γ, det2]
      · unfold det2; simp [γ]; ring_nf; linarith
      · exact hpos.le
    · have hposB : 0 < det2 (C - B) (A - B) := by rwa [det2_cycle]
      refine hwalk B C A hposB h2 (hpoly_nonneg B C A hposB fun i => ?_)
      fin_cases i
      · exact hposB.le
      · simp [γ, det2]
      · unfold det2; simp [γ]; ring_nf; linarith
    · have hposC : 0 < det2 (A - C) (B - C) := by rwa [det2_vertex_shift]
      refine hwalk C A B hposC h3 (hpoly_nonneg C A B hposC fun i => ?_)
      fin_cases i
      · unfold det2; simp [γ]; ring_nf; linarith
      · exact hposC.le
      · simp [γ, det2]
theorem winding_sum_validTri {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F : Finset (Tri m)} (hV : IsValidTri q B F) (p : P2) :
    ∑ t ∈ F, triWind (q t.1) (q t.2.1) (q t.2.2) p =
      ∑ e ∈ B, edgeWind (q e.1) (q e.2) p := by
  have ht_sum : ∀ t ∈ F, triWind (q t.1) (q t.2.1) (q t.2.2) p =
      ∑ e ∈ triEdges t, edgeWind (q e.1) (q e.2) p := by
    intro t ht
    rcases tri_distinct_of_det2_pos (hV.orient t ht) with ⟨hab, hbc, hac⟩
    unfold triEdges triWind
    have h1 : (t.1, t.2.1) ∉ ({(t.2.1, t.2.2), (t.2.2, t.1)} : Finset (Fin m × Fin m)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hab h.1, fun h => hac h.1⟩
    have h2 : (t.2.1, t.2.2) ≠ (t.2.2, t.1) := fun h => hbc (Prod.mk.inj h).1
    rw [Finset.sum_insert h1, Finset.sum_pair h2, add_assoc]
  rw [Finset.sum_congr rfl ht_sum]
  have hdisj : (F : Set (Tri m)).PairwiseDisjoint triEdges := by
    intro t1 ht1 t2 ht2 hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hsub : ({t1, t2} : Finset (Tri m)) ⊆ F.filter (fun t => e ∈ triEdges t) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
    have h2 : 2 ≤ (F.filter (fun t => e ∈ triEdges t)).card := by
      rw [← Finset.card_pair hne]
      exact Finset.card_le_card hsub
    exact absurd (hV.edge_le_one e) (by omega)
  rw [← Finset.sum_biUnion hdisj]
  set allE := F.biUnion triEdges
  have hmem_allE : ∀ e, e ∈ allE ↔ 1 ≤ (F.filter (fun t => e ∈ triEdges t)).card := by
    intro e
    rw [Finset.one_le_card]
    simp only [allE, Finset.mem_biUnion, Finset.Nonempty, Finset.mem_filter]
  have hB_sub : B ⊆ allE := by
    intro e he
    rw [hmem_allE, (hV.edge_bdry e he).1]
  rw [← Finset.sum_sdiff hB_sub]
  have h_sdiff_zero : ∑ e ∈ allE \ B, edgeWind (q e.1) (q e.2) p = 0 := by
    have hswap_mem : ∀ e ∈ allE \ B, e.swap ∈ allE \ B := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨he_all, he_notB⟩
      have he_swap_notB : e.swap ∉ B := by
        intro hsb
        have h0 := (hV.edge_bdry e.swap hsb).2
        rw [Prod.swap_swap] at h0
        have h1 := (hmem_allE e).mp he_all
        omega
      refine Finset.mem_sdiff.mpr ⟨?_, he_swap_notB⟩
      rw [hmem_allE, ← hV.edge_int e he_notB he_swap_notB]
      exact (hmem_allE e).mp he_all
    have hsum_swap : ∑ e ∈ allE \ B, edgeWind (q e.1) (q e.2) p =
        ∑ e ∈ allE \ B, edgeWind (q e.swap.1) (q e.swap.2) p := by
      refine Finset.sum_bij (fun e _ => e.swap) (fun e he => hswap_mem e he)
        (fun _ _ _ _ h => Prod.swap_injective h)
        (fun e he => ⟨e.swap, hswap_mem e he, Prod.swap_swap e⟩) (fun _ _ => rfl)
    have hneg : ∑ e ∈ allE \ B, edgeWind (q e.swap.1) (q e.swap.2) p =
        -(∑ e ∈ allE \ B, edgeWind (q e.1) (q e.2) p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      exact edgeWind_symm (q e.1) (q e.2) p
    omega
  omega
open Classical in
theorem validTri_tiles_interior {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F : Finset (Tri m)} (hV : IsValidTri q B F) {p : P2}
    (hoff : ∀ t ∈ F, ∀ e ∈ triEdges t, ¬ onSeg (q e.1) (q e.2) p) :
    ((F.filter (fun t : Tri m => openTriPt (q t.1) (q t.2.1) (q t.2.2) p)).card : ℤ) =
      ∑ e ∈ B, edgeWind (q e.1) (q e.2) p ∧
    ((∃ t ∈ F, openTriPt (q t.1) (q t.2.1) (q t.2.2) p) ↔
      ∑ e ∈ B, edgeWind (q e.1) (q e.2) p = 1) := by
  have hcard_le : (F.filter (fun t : Tri m => openTriPt (q t.1) (q t.2.1) (q t.2.2) p)).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro t1 t2 h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨ht1, ho1⟩
    rcases Finset.mem_filter.mp h2 with ⟨ht2, ho2⟩
    by_contra hne
    exact hV.disj t1 ht1 t2 ht2 hne p ⟨ho1, ho2⟩
  have hsum_eq : ∑ t ∈ F, triWind (q t.1) (q t.2.1) (q t.2.2) p =
      ((F.filter (fun t : Tri m => openTriPt (q t.1) (q t.2.1) (q t.2.2) p)).card : ℤ) := by
    have hcongr : ∀ t ∈ F, triWind (q t.1) (q t.2.1) (q t.2.2) p =
        if openTriPt (q t.1) (q t.2.1) (q t.2.2) p then (1 : ℤ) else 0 := by
      intro t ht
      exact triWind_eq_ite_openTriPt (hV.orient t ht)
        (hoff t ht (t.1, t.2.1) (by simp [triEdges]))
        (hoff t ht (t.2.1, t.2.2) (by simp [triEdges]))
        (hoff t ht (t.2.2, t.1) (by simp [triEdges]))
    rw [Finset.sum_congr rfl hcongr, Finset.sum_boole]
  rw [winding_sum_validTri hV p] at hsum_eq
  refine ⟨hsum_eq.symm, ?_⟩
  constructor
  · rintro ⟨t, ht, ho⟩
    have h1 : 1 ≤ (F.filter (fun t : Tri m => openTriPt (q t.1) (q t.2.1) (q t.2.2) p)).card :=
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, ho⟩⟩
    omega
  · intro hw
    have h1 : 0 < (F.filter (fun t : Tri m => openTriPt (q t.1) (q t.2.1) (q t.2.2) p)).card := by omega
    rcases Finset.card_pos.mp h1 with ⟨t, ht⟩
    rcases Finset.mem_filter.mp ht with ⟨htF, ho⟩
    exact ⟨t, htF, ho⟩
theorem validTri_bdy_unique_face {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F : Finset (Tri m)} (hV : IsValidTri q B F) {e : Fin m × Fin m} (he : e ∈ B) :
    (∃! t : Tri m, t ∈ F ∧ e ∈ triEdges t) ∧ ∀ t ∈ F, e.swap ∉ triEdges t := by
  rcases hV.edge_bdry e he with ⟨h1, h0⟩
  rcases Finset.card_eq_one.mp h1 with ⟨t0, ht0⟩
  have hmem0 : t0 ∈ F.filter (fun t => e ∈ triEdges t) := by rw [ht0]; exact Finset.mem_singleton_self t0
  rcases Finset.mem_filter.mp hmem0 with ⟨ht0F, ht0e⟩
  refine ⟨⟨t0, ⟨ht0F, ht0e⟩, fun t ⟨htF, hte⟩ => ?_⟩, ?_⟩
  · have hmem : t ∈ F.filter (fun t => e ∈ triEdges t) := Finset.mem_filter.mpr ⟨htF, hte⟩
    rw [ht0] at hmem
    exact Finset.mem_singleton.mp hmem
  · intro t htF hswap
    have hmem : t ∈ F.filter (fun t => e.swap ∈ triEdges t) := Finset.mem_filter.mpr ⟨htF, hswap⟩
    have hpos : 0 < (F.filter (fun t => e.swap ∈ triEdges t)).card := Finset.card_pos.mpr ⟨t, hmem⟩
    omega
theorem validTri_int_edge_pair {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F : Finset (Tri m)} (hV : IsValidTri q B F) {t : Tri m} (ht : t ∈ F)
    {e : Fin m × Fin m} (he : e ∈ triEdges t) (hnotB : e ∉ B) :
    e.swap ∉ B ∧ ∃! t' : Tri m, t' ∈ F ∧ t' ≠ t ∧ e.swap ∈ triEdges t' := by
  have hswap_notB : e.swap ∉ B := by
    intro hsb
    have h0 := (hV.edge_bdry e.swap hsb).2
    rw [Prod.swap_swap] at h0
    have hpos : 0 < (F.filter (fun t => e ∈ triEdges t)).card :=
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, he⟩⟩
    omega
  have hcard1 : (F.filter (fun t => e ∈ triEdges t)).card = 1 :=
    le_antisymm (hV.edge_le_one e) (Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, he⟩⟩)
  have hswap_card : (F.filter (fun t => e.swap ∈ triEdges t)).card = 1 := by
    rw [← hV.edge_int e hnotB hswap_notB, hcard1]
  rcases Finset.card_eq_one.mp hswap_card with ⟨t', ht'⟩
  have hmem' : t' ∈ F.filter (fun t => e.swap ∈ triEdges t) := by rw [ht']; exact Finset.mem_singleton_self t'
  rcases Finset.mem_filter.mp hmem' with ⟨ht'F, ht'e⟩
  have hne : t' ≠ t := by
    intro heq; subst heq
    rcases tri_distinct_of_det2_pos (hV.orient t' ht'F) with ⟨h12, h23, h13⟩
    rcases t' with ⟨a, b, c⟩
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at he ht'e
    rcases he with rfl | rfl | rfl <;> rcases ht'e with h | h | h <;>
      simp only [Prod.swap, Prod.mk.injEq] at h <;>
      first | exact h12 h.1 | exact h12 h.1.symm | exact h23 h.1 | exact h23 h.1.symm |
              exact h13 h.1 | exact h13 h.1.symm | exact h12 h.2 | exact h12 h.2.symm |
              exact h23 h.2 | exact h23 h.2.symm | exact h13 h.2
  refine ⟨hswap_notB, t', ⟨ht'F, hne, ht'e⟩, fun t'' ⟨ht''F, _, ht''e⟩ => ?_⟩
  have hmem'' : t'' ∈ F.filter (fun t => e.swap ∈ triEdges t) := Finset.mem_filter.mpr ⟨ht''F, ht''e⟩
  rw [ht'] at hmem''
  exact Finset.mem_singleton.mp hmem''
end ErdosOler.Foundations.F1
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open Filter Topology
open ErdosOler.M2
def closedTri {n : ℕ} (q : Fin n → P2) (t : Tri n) : Set P2 :=
  {p | 0 ≤ det2 (q t.2.1 - q t.1) (p - q t.1) ∧ 0 ≤ det2 (q t.2.2 - q t.2.1) (p - q t.2.1) ∧
    0 ≤ det2 (q t.1 - q t.2.2) (p - q t.2.2)}
lemma closedTri_bary {A B C p : P2} (hs : 0 < det2 (B - A) (C - A))
    (h1 : 0 ≤ det2 (B - A) (p - A)) (h2 : 0 ≤ det2 (C - B) (p - B))
    (h3 : 0 ≤ det2 (A - C) (p - C)) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1
      ∧ p = α • A + β • B + γ • C := by
  have hs' := hs.ne'
  refine ⟨det2 (C - B) (p - B) / det2 (B - A) (C - A),
    det2 (A - C) (p - C) / det2 (B - A) (C - A),
    det2 (B - A) (p - A) / det2 (B - A) (C - A), div_nonneg h2 hs.le, div_nonneg h3 hs.le,
    div_nonneg h1 hs.le, ?_, ?_⟩
  · rw [← add_div, ← add_div, div_eq_one_iff_eq hs']
    simp only [det2, p2_sub_zero, p2_sub_one]; ring
  · apply p2_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      simp only [det2, p2_sub_zero, p2_sub_one]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      simp only [det2, p2_sub_zero, p2_sub_one]; ring
def EmptyDisk {n : ℕ} (q : Fin n → P2) (t : Tri n) : Prop :=
  ∀ x : Fin n, circumradiusSq (q t.1) (q t.2.1) (q t.2.2) ≤
    normSq2 (q x - circumcenter (q t.1) (q t.2.1) (q t.2.2))
lemma mem_closedTri_vertex {n : ℕ} {q : Fin n → P2} (hq : Function.Injective q) {t : Tri n}
    (hpos : 0 < det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1)) (he : EmptyDisk q t) {x : Fin n}
    (hx : q x ∈ closedTri q t) : x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩ := closedTri_bary hpos hx.1 hx.2.1 hx.2.2
  have hv : ∀ v : P2, liftPlane (q t.1) (q t.2.1) (q t.2.2) v = normSq2 v →
      normSq2 (v - circumcenter (q t.1) (q t.2.1) (q t.2.2)) =
        circumradiusSq (q t.1) (q t.2.1) (q t.2.2) := by
    intro v hv
    have := normSq2_sub_liftPlane (A := q t.1) (B := q t.2.1) (C := q t.2.2) v
    linarith
  have hL := liftPlane_eq_at_vertices hpos.ne'
  have ha := hv _ hL.1
  have hb := hv _ hL.2.1
  have hc := hv _ hL.2.2
  have hxo := he x
  generalize circumcenter (q t.1) (q t.2.1) (q t.2.2) = O at ha hb hc hxo
  generalize circumradiusSq (q t.1) (q t.2.1) (q t.2.2) = R at ha hb hc hxo
  have hid : normSq2 (q x - O) = α * normSq2 (q t.1 - O) + β * normSq2 (q t.2.1 - O) +
      γ * normSq2 (q t.2.2 - O) - (α * β * normSq2 (q t.1 - q t.2.1) +
      β * γ * normSq2 (q t.2.1 - q t.2.2) + α * γ * normSq2 (q t.1 - q t.2.2)) := by
    have hγ' : γ = 1 - α - β := by linarith
    rw [hp, hγ']
    simp only [normSq2, p2_sub_zero, p2_sub_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [ha, hb, hc] at hid
  have hR : α * R + β * R + γ * R = R := by rw [← add_mul, ← add_mul, hsum, one_mul]
  have hpos' : ∀ u v : Fin n, u ≠ v → 0 < normSq2 (q u - q v) := by
    intro u v huv
    rw [normSq2_sub_eq_dist_sq]
    exact pow_pos (dist_pos.mpr fun h => huv (hq h)) 2
  obtain ⟨h12, h23, h13⟩ := tri_distinct_of_det2_pos hpos
  have n1 := hpos' _ _ h12
  have n2 := hpos' _ _ h23
  have n3 := hpos' _ _ h13
  have z1 : 0 ≤ α * β * normSq2 (q t.1 - q t.2.1) := mul_nonneg (mul_nonneg hα hβ) n1.le
  have z2 : 0 ≤ β * γ * normSq2 (q t.2.1 - q t.2.2) := mul_nonneg (mul_nonneg hβ hγ) n2.le
  have z3 : 0 ≤ α * γ * normSq2 (q t.1 - q t.2.2) := mul_nonneg (mul_nonneg hα hγ) n3.le
  have e1 : α * β = 0 := (mul_eq_zero.mp (show α * β * normSq2 (q t.1 - q t.2.1) = 0 by
    linarith)).resolve_right n1.ne'
  have e2 : β * γ = 0 := (mul_eq_zero.mp (show β * γ * normSq2 (q t.2.1 - q t.2.2) = 0 by
    linarith)).resolve_right n2.ne'
  have e3 : α * γ = 0 := (mul_eq_zero.mp (show α * γ * normSq2 (q t.1 - q t.2.2) = 0 by
    linarith)).resolve_right n3.ne'
  have hone : ∀ (v : Fin n), q x = q v → x = v := fun v h => hq h
  rcases mul_eq_zero.mp e1 with h | h
  · rcases mul_eq_zero.mp e2 with h' | h'
    · have : γ = 1 := by linarith
      refine Or.inr (Or.inr (hone _ ?_))
      rw [hp, h, h', this]; simp
    · have : β = 1 := by linarith
      refine Or.inr (Or.inl (hone _ ?_))
      rw [hp, h, h', this]; simp
  · rcases mul_eq_zero.mp e3 with h' | h'
    · have : γ = 1 := by linarith
      refine Or.inr (Or.inr (hone _ ?_))
      rw [hp, h, h', this]; simp
    · have : α = 1 := by linarith
      refine Or.inl (hone _ ?_)
      rw [hp, h, h', this]; simp
lemma eventually_open_of_edge {n : ℕ} {q : Fin n → P2} {t : Tri n}
    (hpos : 0 < det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1)) {f : Fin n × Fin n}
    (hf : f ∈ triEdges t) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {v : P2}
    (hv : 0 < det2 (q f.2 - q f.1) v) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      openTriPt (q t.1) (q t.2.1) (q t.2.2) (((1 - s) • q f.1 + s • q f.2) + δ • v) := by
  have key : ∀ A B C : P2, 0 < det2 (B - A) (C - A) → 0 < det2 (B - A) v →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), openTriPt A B C (((1 - s) • A + s • B) + δ • v) := by
    intro A B C hABC hAB
    have h1 : ∀ δ : ℝ, det2 (B - A) ((((1 - s) • A + s • B) + δ • v) - A) =
        δ * det2 (B - A) v := by
      intro δ
      simp only [det2, p2_sub_zero, p2_sub_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have h2 : ∀ δ : ℝ, det2 (C - B) ((((1 - s) • A + s • B) + δ • v) - B) =
        (1 - s) * det2 (B - A) (C - A) + δ * det2 (C - B) v := by
      intro δ
      simp only [det2, p2_sub_zero, p2_sub_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have h3 : ∀ δ : ℝ, det2 (A - C) ((((1 - s) • A + s • B) + δ • v) - C) =
        s * det2 (B - A) (C - A) + δ * det2 (A - C) v := by
      intro δ
      simp only [det2, p2_sub_zero, p2_sub_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have ev : ∀ a b : ℝ, 0 < a → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < a + δ * b := by
      intro a b ha
      apply nhdsWithin_le_nhds
      have : Tendsto (fun δ : ℝ => a + δ * b) (𝓝 0) (𝓝 (a + 0 * b)) :=
        tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
      rw [zero_mul, add_zero] at this
      exact this.eventually_const_lt ha
    filter_upwards [ev _ (det2 (C - B) v) (mul_pos (sub_pos.mpr hs1) hABC),
      ev _ (det2 (A - C) v) (mul_pos hs0 hABC), self_mem_nhdsWithin] with δ d2 d3 d1
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; exact mul_pos d1 hAB
    · rw [h2]; exact d2
    · rw [h3]; exact d3
  simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · exact key _ _ _ hpos hv
  · have := key (q t.2.1) (q t.2.2) (q t.1) (by rwa [det2_cycle]) hv
    filter_upwards [this] with δ h
    exact (openTriPt_cycle _ _ _ _).mp h
  · have := key (q t.2.2) (q t.1) (q t.2.1) (by rwa [det2_vertex_shift]) hv
    filter_upwards [this] with δ h
    exact (openTriPt_cycle _ _ _ _).mp ((openTriPt_cycle _ _ _ _).mp h)
lemma edge_inner_not_other {n : ℕ} {q : Fin n → P2} {t : Tri n}
    (hpos : 0 < det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1)) {f g : Fin n × Fin n}
    (hf : f ∈ triEdges t) (hg : g ∈ triEdges t) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hD : det2 (q f.2 - q f.1) (q g.2 - q g.1) ≠ 0)
    (h : det2 (q g.2 - q g.1) (((1 - s) • q f.1 + s • q f.2) - q g.1) = 0) : False := by
  have key : ∀ (A B : P2), det2 (B - A) (((1 - s) • q f.1 + s • q f.2) - A) =
      (1 - s) * det2 (B - A) (q f.1 - A) + s * det2 (B - A) (q f.2 - A) := by
    intro A B
    simp only [det2, p2_sub_zero, p2_sub_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [key] at h
  have hdiff : det2 (q f.2 - q f.1) (q g.2 - q g.1) =
      det2 (q g.2 - q g.1) (q f.1 - q g.1) - det2 (q g.2 - q g.1) (q f.2 - q g.1) := by
    simp only [det2, p2_sub_zero, p2_sub_one]; ring
  have hnn : ∀ v : Fin n, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 →
      0 ≤ det2 (q g.2 - q g.1) (q v - q g.1) := by
    intro v hv
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      (simp only [det2, p2_sub_zero, p2_sub_one] at hpos ⊢; linarith only [hpos])
  have hv : (f.1 = t.1 ∨ f.1 = t.2.1 ∨ f.1 = t.2.2) ∧
      (f.2 = t.1 ∨ f.2 = t.2.1 ∨ f.2 = t.2.2) := by
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> simp
  have a := hnn _ hv.1
  have b := hnn _ hv.2
  have a0 : det2 (q g.2 - q g.1) (q f.1 - q g.1) = 0 := by
    have := mul_nonneg (sub_pos.mpr hs1).le a
    have := mul_nonneg hs0.le b
    exact (mul_eq_zero.mp (show (1 - s) * det2 (q g.2 - q g.1) (q f.1 - q g.1) = 0 by
      linarith)).resolve_left (sub_pos.mpr hs1).ne'
  have b0 : det2 (q g.2 - q g.1) (q f.2 - q g.1) = 0 := by
    rw [a0, mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left hs0.ne'
  rw [a0, b0, sub_zero] at hdiff
  exact hD hdiff
lemma no_cross {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F) {t t' : Tri n} (ht : t ∈ F) (ht' : t' ∈ F)
    {f g : Fin n × Fin n} (hf : f ∈ triEdges t) (hg : g ∈ triEdges t') {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hz : (1 - s) • q f.1 + s • q f.2 = (1 - r) • q g.1 + r • q g.2)
    (hD : det2 (q f.2 - q f.1) (q g.2 - q g.1) ≠ 0) : False := by
  have hne : t ≠ t' := by
    rintro rfl
    refine edge_inner_not_other (hV.orient t ht) hf hg hs0 hs1 hD ?_
    rw [hz]
    simp only [det2, p2_sub_zero, p2_sub_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  set D := det2 (q f.2 - q f.1) (q g.2 - q g.1) with hDdef
  set v : P2 := D • ((q g.2 - q g.1) - (q f.2 - q f.1)) with hv
  have h1 : det2 (q f.2 - q f.1) v = D ^ 2 := by
    rw [hv, hDdef]
    simp only [det2, p2_sub_zero, p2_sub_one, PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : det2 (q g.2 - q g.1) v = D ^ 2 := by
    rw [hv, hDdef]
    simp only [det2, p2_sub_zero, p2_sub_one, PiLp.smul_apply, smul_eq_mul]; ring
  have hD2 : 0 < D ^ 2 := by positivity
  have e1 := eventually_open_of_edge (hV.orient t ht) hf hs0 hs1 (h1 ▸ hD2)
  have e2 := eventually_open_of_edge (hV.orient t' ht') hg hr0 hr1 (h2 ▸ hD2)
  obtain ⟨δ, a, b⟩ := (e1.and e2).exists
  rw [← hz] at b
  exact hV.disj t ht t' ht' hne _ ⟨a, b⟩
end ErdosOler.Disk
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open Filter Topology
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Close1B ErdosOler.Foundations.F1
lemma continuous_det2_sub (u a : P2) : Continuous fun p : P2 => det2 u (p - a) := by
  unfold det2
  simp only [p2_sub_zero, p2_sub_one]
  fun_prop
lemma continuous_dot2_sub (u a : P2) : Continuous fun p : P2 => dot2 u (p - a) := by
  unfold dot2
  simp only [p2_sub_zero, p2_sub_one]
  fun_prop
lemma isClosed_closedTri {n : ℕ} (q : Fin n → P2) (t : Tri n) : IsClosed (closedTri q t) := by
  refine IsClosed.and (isClosed_le continuous_const (continuous_det2_sub _ _)) ?_
  exact IsClosed.and (isClosed_le continuous_const (continuous_det2_sub _ _))
    (isClosed_le continuous_const (continuous_det2_sub _ _))
lemma emptyDisk_lift {n : ℕ} {q : Fin n → P2} {t : Tri n} (h : EmptyDisk q t) (x : Fin n) :
    liftPlane (q t.1) (q t.2.1) (q t.2.2) (q x) ≤ normSq2 (q x) := by
  have h1 := normSq2_sub_liftPlane (A := q t.1) (B := q t.2.1) (C := q t.2.2) (q x)
  have h2 := h x
  linarith
lemma open_off_edges {n : ℕ} {q : Fin n → P2} (hq : Function.Injective q)
    {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)} (hV : IsValidTri q B F)
    (he : ∀ t ∈ F, EmptyDisk q t) {t t' : Tri n} (ht : t ∈ F) (ht' : t' ∈ F)
    {f : Fin n × Fin n} (hf : f ∈ triEdges t') {p : P2}
    (hp : openTriPt (q t.1) (q t.2.1) (q t.2.2) p) : ¬ onSeg (q f.1) (q f.2) p := by
  rintro ⟨s, hs0, hs1, hps⟩
  have hpos := hV.orient t ht
  have hvert : ∀ x : Fin n, p ≠ q x := by
    intro x hx
    rw [hx] at hp
    rcases mem_closedTri_vertex hq hpos (he t ht) (x := x) ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩ with
      rfl | rfl | rfl
    · have := hp.1; simp [det2] at this
    · have := hp.2.1; simp [det2] at this
    · have := hp.2.2; simp [det2] at this
  have hs0' : 0 < s := by
    refine lt_of_le_of_ne hs0 fun h => hvert f.1 ?_
    rw [hps, ← h]; simp
  have hs1' : s < 1 := by
    refine lt_of_le_of_ne hs1 fun h => hvert f.2 ?_
    rw [hps, h]; simp
  have hne : t ≠ t' := by
    rintro rfl
    have h0 : det2 (q f.2 - q f.1) (p - q f.1) = 0 := by
      rw [hps]
      simp only [det2, p2_sub_zero, p2_sub_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact hp.1.ne' h0
    · exact hp.2.1.ne' h0
    · exact hp.2.2.ne' h0
  have hfne : q f.2 ≠ q f.1 := by
    intro h
    refine hvert f.1 ?_
    rw [hps, h, ← add_smul]; simp
  set v : P2 := !₂[-((q f.2) 1 - (q f.1) 1), (q f.2) 0 - (q f.1) 0] with hv
  have hpos' : 0 < det2 (q f.2 - q f.1) v := by
    have : det2 (q f.2 - q f.1) v = normSq2 (q f.2 - q f.1) := by
      simp [det2, normSq2, hv]; ring
    rw [this, normSq2_sub_eq_dist_sq]
    exact pow_pos (dist_pos.mpr hfne) 2
  have e1 := eventually_open_of_edge (hV.orient t' ht') hf hs0' hs1' hpos'
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), openTriPt (q t.1) (q t.2.1) (q t.2.2) (p + δ • v) := by
    apply nhdsWithin_le_nhds
    have hc : Tendsto (fun δ : ℝ => p + δ • v) (𝓝 0) (𝓝 p) := by
      have : Continuous fun δ : ℝ => p + δ • v := by fun_prop
      simpa using this.tendsto 0
    have ev : ∀ u a : P2, 0 < det2 u (p - a) →
        ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < det2 u (p + δ • v - a) := fun u a h =>
      (((continuous_det2_sub u a).tendsto p).comp hc).eventually_const_lt h
    filter_upwards [ev _ _ hp.1, ev _ _ hp.2.1, ev _ _ hp.2.2] with δ a b c
    exact ⟨a, b, c⟩
  obtain ⟨δ, a, b⟩ := (e1.and e2).exists
  rw [← hps] at a
  exact hV.disj t ht t' ht' hne _ ⟨b, a⟩
lemma sum_faces_antisymm {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)}
    {F : Finset (Tri n)} (hV : IsValidTri q B F) (g : Fin n × Fin n → ℤ)
    (hg : ∀ e, g e.swap = -g e) : ∑ t ∈ F, ∑ e ∈ triEdges t, g e = ∑ e ∈ B, g e := by
  have hdisj : (F : Set (Tri n)).PairwiseDisjoint triEdges := by
    intro t1 ht1 t2 ht2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    exact hne (Finset.card_le_one.mp (hV.edge_le_one e) t1 (Finset.mem_filter.mpr ⟨ht1, he1⟩) t2
      (Finset.mem_filter.mpr ⟨ht2, he2⟩))
  rw [← Finset.sum_biUnion hdisj]
  have hmem : ∀ e, e ∈ F.biUnion triEdges ↔ 0 < (F.filter fun t => e ∈ triEdges t).card := by
    intro e
    rw [Finset.card_pos]
    simp only [Finset.mem_biUnion, Finset.Nonempty, Finset.mem_filter]
  have hsub : B ⊆ F.biUnion triEdges := by
    intro e he
    rw [hmem, (hV.edge_bdry e he).1]; exact one_pos
  rw [← Finset.sum_sdiff hsub]
  have hswap : ∀ e ∈ F.biUnion triEdges \ B, e.swap ∈ F.biUnion triEdges \ B := by
    intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
    have h3 : e.swap ∉ B := by
      intro h
      have h0 := (hV.edge_bdry e.swap h).2
      rw [Prod.swap_swap] at h0
      have := (hmem e).mp h1
      omega
    refine Finset.mem_sdiff.mpr ⟨?_, h3⟩
    rw [hmem, ← hV.edge_int e h2 h3]
    exact (hmem e).mp h1
  have h0 : ∑ e ∈ F.biUnion triEdges \ B, g e = 0 := by
    have h1 : ∑ e ∈ F.biUnion triEdges \ B, g e = ∑ e ∈ F.biUnion triEdges \ B, g e.swap :=
      Finset.sum_bij' (fun e _ => e.swap) (fun e _ => e.swap) hswap hswap
        (fun e _ => Prod.swap_swap e) (fun e _ => Prod.swap_swap e)
        (fun e _ => by rw [Prod.swap_swap])
    simp only [hg, Finset.sum_neg_distrib] at h1
    omega
  rw [h0, zero_add]
lemma validTri_balanced {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)}
    {F : Finset (Tri n)} (hV : IsValidTri q B F) (f : Fin n → ℤ) :
    ∑ e ∈ B, f e.1 = ∑ e ∈ B, f e.2 := by
  have h := sum_faces_antisymm hV (fun e => f e.1 - f e.2) (fun e => by simp [Prod.swap])
  have h0 : ∑ t ∈ F, ∑ e ∈ triEdges t, (f e.1 - f e.2) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    obtain ⟨hab, hbc, hac⟩ := tri_distinct_of_det2_pos (hV.orient t ht)
    have h1 : (t.1, t.2.1) ∉ ({(t.2.1, t.2.2), (t.2.2, t.1)} : Finset (Fin n × Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hab h.1, fun h => hac h.1⟩
    have h2 : (t.2.1, t.2.2) ≠ (t.2.2, t.1) := fun h => hbc (Prod.mk.inj h).1
    rw [triEdges, Finset.sum_insert h1, Finset.sum_pair h2]
    ring
  rw [h0, Finset.sum_sub_distrib] at h
  omega
noncomputable def windSum {n : ℕ} (q : Fin n → P2) (B : Finset (Fin n × Fin n)) (p : P2) : ℤ :=
  ∑ e ∈ B, edgeWind (q e.1) (q e.2) p
lemma windSum_eq_tri {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)}
    (hb : ∀ f : Fin n → ℤ, ∑ e ∈ B, f e.1 = ∑ e ∈ B, f e.2) (O p : P2) :
    windSum q B p = ∑ e ∈ B, triWind O (q e.1) (q e.2) p := by
  unfold windSum triWind
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h : ∀ e : Fin n × Fin n, edgeWind (q e.2) O p = -edgeWind O (q e.2) p :=
    fun e => edgeWind_symm _ _ _
  rw [Finset.sum_congr rfl fun e _ => h e, Finset.sum_neg_distrib,
    hb fun x => edgeWind O (q x) p]
  ring
lemma exists_apex {n : ℕ} (q : Fin n → P2) (X : Finset (Fin n)) (z v w : P2)
    (hvw : det2 w v ≠ 0) (hz : ∀ x ∈ X, q x ≠ z) :
    ∃ s : ℝ, ∀ x ∈ X, ¬ onSeg (z + v + s • w) (q x) z := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    (X.image fun x => -det2 v (z - q x) / det2 w (z - q x))
  refine ⟨s, fun x hx h => ?_⟩
  obtain ⟨t, ht0, ht1, h⟩ := h
  have h0 := congrArg (fun y : P2 => y 0) h
  have h1 := congrArg (fun y : P2 => y 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  have htlt : t < 1 := by
    refine lt_of_le_of_ne ht1 fun ht => hz x hx ?_
    rw [ht] at h
    simp at h
    exact h.symm
  have key : det2 v (z - q x) + s * det2 w (z - q x) = 0 := by
    have : (1 - t) * (det2 v (z - q x) + s * det2 w (z - q x)) = 0 := by
      simp only [det2, p2_sub_zero, p2_sub_one]
      linear_combination (-(z 1 - (q x) 1)) * h0 + (z 0 - (q x) 0) * h1
    exact (mul_eq_zero.mp this).resolve_left (sub_pos.mpr htlt).ne'
  by_cases hw : det2 w (z - q x) = 0
  · rw [hw, mul_zero, add_zero] at key
    have hne := hz x hx
    have hx0 : det2 w v * (z - q x) 0 = 0 := by
      have : det2 w v * (z - q x) 0 =
          det2 w (z - q x) * v 0 - det2 v (z - q x) * w 0 := by
        simp only [det2, p2_sub_zero, p2_sub_one]; ring
      rw [this, hw, key]; ring
    have hx1 : det2 w v * (z - q x) 1 = 0 := by
      have : det2 w v * (z - q x) 1 =
          det2 w (z - q x) * v 1 - det2 v (z - q x) * w 1 := by
        simp only [det2, p2_sub_zero, p2_sub_one]; ring
      rw [this, hw, key]; ring
    have a := (mul_eq_zero.mp hx0).resolve_left hvw
    have b := (mul_eq_zero.mp hx1).resolve_left hvw
    simp only [p2_sub_zero, p2_sub_one] at a b
    exact hne (p2_ext (by linarith) (by linarith))
  · refine hs (Finset.mem_image.mpr ⟨x, hx, ?_⟩)
    rw [div_eq_iff hw]; linarith
lemma triWind_eventually {A B C z : P2} (h1 : ¬ onSeg A B z) (h2 : ¬ onSeg B C z)
    (h3 : ¬ onSeg C A z) : ∀ᶠ p in 𝓝 z, triWind A B C p = triWind A B C z := by
  have htw : ∀ p : P2, triWind A B C p = plWinding (by norm_num : 0 < 3) ![A, B, C] p := by
    intro p
    unfold triWind plWinding
    rw [Fin.sum_univ_three]
    rfl
  have hon : ¬ onPoly (by norm_num : 0 < 3) ![A, B, C] z := by
    rintro ⟨i, hi⟩
    fin_cases i
    · exact h1 hi
    · exact h2 hi
    · exact h3 hi
  obtain ⟨ε, hε, h⟩ := plWinding_locally_constant _ _ hon
  filter_upwards [Metric.ball_mem_nhds z hε] with p hp
  rw [htw, htw, h p hp]
lemma windSum_eventually {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)}
    (hb : ∀ f : Fin n → ℤ, ∑ e ∈ B, f e.1 = ∑ e ∈ B, f e.2) {z : P2}
    (hoff : ∀ e ∈ B, ¬ onSeg (q e.1) (q e.2) z) :
    ∀ᶠ p in 𝓝 z, windSum q B p = windSum q B z := by
  classical
  have hz : ∀ x ∈ B.image Prod.fst ∪ B.image Prod.snd, q x ≠ z := by
    intro x hx h
    rcases Finset.mem_union.mp hx with hx | hx <;>
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    · exact hoff e he (h ▸ left_mem_onSeg _ _)
    · exact hoff e he (h ▸ right_mem_onSeg _ _)
  obtain ⟨s, hs⟩ := exists_apex q _ z !₂[(1 : ℝ), 0] !₂[(0 : ℝ), 1] (by simp [det2]) hz
  set O : P2 := z + !₂[(1 : ℝ), 0] + s • !₂[(0 : ℝ), 1]
  have h : ∀ e ∈ B, ∀ᶠ p in 𝓝 z, triWind O (q e.1) (q e.2) p = triWind O (q e.1) (q e.2) z := by
    intro e he
    refine triWind_eventually ?_ (hoff e he) ?_
    · exact hs _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
    · rw [onSeg_symm]
      exact hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
  filter_upwards [(Filter.eventually_all_finset B).mpr h] with p hp
  rw [windSum_eq_tri hb O, windSum_eq_tri hb O]
  exact Finset.sum_congr rfl hp
lemma windSum_convex {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)}
    (hb : ∀ f : Fin n → ℤ, ∑ e ∈ B, f e.1 = ∑ e ∈ B, f e.2) {C : Set P2} (hC : Convex ℝ C)
    (hoff : ∀ z ∈ C, ∀ e ∈ B, ¬ onSeg (q e.1) (q e.2) z) {x y : P2} (hx : x ∈ C) (hy : y ∈ C) :
    windSum q B x = windSum q B y := by
  have : PreconnectedSpace C := Subtype.preconnectedSpace hC.isPreconnected
  have hl : IsLocallyConstant fun z : C => windSum q B z.1 := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    exact (continuous_subtype_val.tendsto z).eventually (windSum_eventually hb (hoff z.1 z.2))
  exact hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩
lemma windSum_outside {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)}
    (hb : ∀ f : Fin n → ℤ, ∑ e ∈ B, f e.1 = ∑ e ∈ B, f e.2) {v o : P2} (hv : v ≠ 0)
    (h : ∀ x, 0 ≤ det2 v (q x - o)) {p : P2} (hp : det2 v (p - o) < 0) : windSum q B p = 0 := by
  have hconv : Convex ℝ {z : P2 | det2 v (z - o) < 0} := by
    intro x hx y hy a b ha hb' hab
    have : det2 v (a • x + b • y - o) = a * det2 v (x - o) + b * det2 v (y - o) := by
      have hb1 : b = 1 - a := by linarith
      simp only [det2, p2_sub_zero, p2_sub_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1]
      ring
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [this]
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith only [mul_neg_of_pos_of_neg ha' hx, mul_nonpos_of_nonneg_of_nonpos hb' hy.le]
    · have : b = 1 := by linarith
      simp [← ha', this, hy]
  have hoff : ∀ z ∈ {z : P2 | det2 v (z - o) < 0}, ∀ e ∈ B, ¬ onSeg (q e.1) (q e.2) z := by
    rintro z hz e _ ⟨t, ht0, ht1, rfl⟩
    have : det2 v ((1 - t) • q e.1 + t • q e.2 - o) =
        (1 - t) * det2 v (q e.1 - o) + t * det2 v (q e.2 - o) := by
      simp only [det2, p2_sub_zero, p2_sub_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [Set.mem_ofPred_eq, this] at hz
    have := mul_nonneg (sub_nonneg.mpr ht1) (h e.1)
    have := mul_nonneg ht0 (h e.2)
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, |(q x) 1| ≤ M :=
    ⟨∑ x, |(q x) 1|, fun x =>
      Finset.single_le_sum (f := fun x => |(q x) 1|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)⟩
  have hfar : ∃ z : P2, det2 v (z - o) < 0 ∧ ((∀ x, (q x) 1 ≤ z 1) ∨ ∀ x, z 1 < (q x) 1) := by
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h0
        exact hv (p2_ext (by simpa using h0) (by simpa using h1))
      have hM0 : ∑ x, |(q x) 1| ≥ 0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
      set S := ∑ x, |(q x) 1| with hS
      have hS' : ∀ x, |(q x) 1| ≤ S := fun x =>
        Finset.single_le_sum (f := fun x => |(q x) 1|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
      have ho := abs_nonneg (o 1)
      have ho1 := le_abs_self (o 1)
      have ho2 := neg_abs_le (o 1)
      have hdet : ∀ y : ℝ, det2 v (!₂[o 0, y] - o) = v 0 * (y - o 1) := by
        intro y; simp [det2, h1]
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · refine ⟨!₂[o 0, S + |o 1| + o 1 + 1], ?_, Or.inl fun x => ?_⟩
        · rw [hdet]; exact mul_neg_of_neg_of_pos hneg (by linarith)
        · have := (abs_le.mp (hS' x)).2
          simp; linarith
      · refine ⟨!₂[o 0, -S - |o 1| + o 1 - 1], ?_, Or.inr fun x => ?_⟩
        · rw [hdet]; exact mul_neg_of_pos_of_neg hpos (by linarith)
        · have := (abs_le.mp (hS' x)).1
          simp; linarith
    · refine ⟨!₂[o 0 + (v 0 * (|M| + 1 - o 1) + 1) / v 1, |M| + 1], ?_, Or.inl fun x => ?_⟩
      · have : det2 v (!₂[o 0 + (v 0 * (|M| + 1 - o 1) + 1) / v 1, |M| + 1] - o) = -1 := by
          simp [det2]; field_simp; ring
        rw [this]; norm_num
      · have := (abs_le.mp (hM x)).2
        have := le_abs_self M
        simp; linarith
  obtain ⟨z, hz, hzq⟩ := hfar
  rw [windSum_convex hb hconv hoff hp hz]
  refine Finset.sum_eq_zero fun e _ => ?_
  rcases hzq with h' | h'
  · exact edgeWind_eq_zero_of_y_le (h' _) (h' _)
  · exact edgeWind_eq_zero_of_y_gt (h' _) (h' _)
namespace Walls
variable {m : ℕ} [NeZero m] (W : Walls m)
def pt (j : ZMod m) : P2 := W.q (W.c j)
noncomputable def along (j : ZMod m) (x : P2) : ℝ := dot2 (W.e j) (x - W.pt j)
noncomputable def ht (j : ZMod m) (x : P2) : ℝ := det2 (W.e j) (x - W.o j)
noncomputable def left (j : ZMod m) (x : P2) : ℝ :=
  det2 (W.pt (j + 1) - W.pt j) (x - W.pt j)
noncomputable def wid (j : ZMod m) : ℝ := W.along j (W.pt (j + 1))
lemma q_inj : Function.Injective W.q := by
  intro a b h
  by_contra hab
  have := W.hq_sep a b hab
  rw [h, dist_self] at this
  linarith
include W in
lemma two_ne (j : ZMod m) : j + 1 + 1 ≠ j := by
  intro h
  have h2 : ((2 : ℕ) : ZMod m) = 0 := by
    push_cast
    linear_combination h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd two_pos h2
  have := W.hm
  omega
include W in
lemma one_ne (j : ZMod m) : j + 1 ≠ j := by
  intro h
  exact W.two_ne j (by rw [h, h])
lemma e_unit (j : ZMod m) : (W.e j) 0 ^ 2 + (W.e j) 1 ^ 2 = 1 := by
  simp [Walls.e, unitVec]
lemma norm_split (j : ZMod m) (x y : P2) :
    dist x y ^ 2 = dot2 (W.e j) (x - y) ^ 2 + det2 (W.e j) (x - y) ^ 2 := by
  rw [← normSq2_sub_eq_dist_sq]
  have h := W.e_unit j
  simp only [normSq2, dot2, det2]
  linear_combination (-((x - y) 0 ^ 2 + (x - y) 1 ^ 2)) * h
lemma dot_sub (j : ZMod m) (x y : P2) :
    dot2 (W.e j) (x - y) = W.along j x - W.along j y := by
  simp only [along, dot2, p2_sub_zero, p2_sub_one]; ring
lemma det_sub (j : ZMod m) (x y : P2) : det2 (W.e j) (x - y) = W.ht j x - W.ht j y := by
  simp only [ht, det2, p2_sub_zero, p2_sub_one]; ring
lemma ht_pt (j : ZMod m) : W.ht j (W.pt j) = W.u j := W.u_left j
lemma ht_pt_succ (j : ZMod m) : W.ht j (W.pt (j + 1)) = W.u (j + 1) := W.u_right j
lemma along_pt (j : ZMod m) : W.along j (W.pt j) = 0 := by simp [along, dot2]
lemma wid_pos (j : ZMod m) : 0 < W.wid j := W.link_pos j
lemma left_eq (j : ZMod m) (x : P2) :
    W.left j x = W.wid j * (W.ht j x - W.u j) - (W.u (j + 1) - W.u j) * W.along j x := by
  have h := W.e_unit j
  rw [← W.ht_pt_succ, ← W.ht_pt]
  simp only [left, wid, along, ht, det2, dot2, p2_sub_zero, p2_sub_one]
  linear_combination (-((W.pt (j + 1) 0 - W.pt j 0) * (x 1 - W.pt j 1) -
    (W.pt (j + 1) 1 - W.pt j 1) * (x 0 - W.pt j 0))) * h
lemma link_sq (j : ZMod m) : dist (W.pt j) (W.pt (j + 1)) ^ 2 < 3 := by
  have h := W.link_lt j
  have h0 : 0 ≤ dist (W.pt j) (W.pt (j + 1)) := dist_nonneg
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  change dist (W.pt j) (W.pt (j + 1)) < Real.sqrt 3 at h
  nlinarith only [h, h0, h3]
lemma gap (j : ZMod m) {x y : P2} (hd : 1 ≤ dist x y) (h1 : W.ht j x - W.ht j y < 1 / 2)
    (h2 : W.ht j y - W.ht j x < 1 / 2) (hle : W.along j y ≤ W.along j x) :
    Real.sqrt 3 / 2 < W.along j x - W.along j y := by
  have h := W.norm_split j x y
  rw [W.dot_sub, W.det_sub] at h
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 := Real.sqrt_nonneg 3
  have h5 : 1 ≤ dist x y ^ 2 := by nlinarith only [hd]
  have h6 : (W.ht j x - W.ht j y) ^ 2 < 1 / 4 := by nlinarith only [h1, h2]
  by_contra hc
  push Not at hc
  nlinarith only [hc, h, h3, h4, h5, h6, hle]
lemma no_span (j : ZMod m) {x y : P2} (hd : dist x y ^ 2 < 3)
    (h : Real.sqrt 3 ≤ W.along j x - W.along j y) : False := by
  have h' := W.norm_split j x y
  rw [W.dot_sub] at h'
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 := Real.sqrt_nonneg 3
  nlinarith only [h', h3, h4, h, hd, sq_nonneg (det2 (W.e j) (x - y))]
lemma pt_sep {a b : ZMod m} (h : a ≠ b) : 1 ≤ dist (W.pt a) (W.pt b) :=
  W.hq_sep _ _ fun h' => h (W.c_inj h')
lemma ht_nonneg (j : ZMod m) (k : ZMod m) : 0 ≤ W.ht j (W.pt k) :=
  W.q_side j _
lemma wid_gt (j : ZMod m) : Real.sqrt 3 / 2 < W.wid j := by
  have h := W.gap j (W.pt_sep (W.one_ne j)) (x := W.pt (j + 1)) (y := W.pt j)
    (by rw [W.ht_pt, W.ht_pt_succ]; linarith [W.u_lt (j + 1), W.u_nonneg j])
    (by rw [W.ht_pt, W.ht_pt_succ]; linarith [W.u_lt j, W.u_nonneg (j + 1)])
    (by rw [W.along_pt]; exact (W.wid_pos j).le)
  rwa [W.along_pt, sub_zero] at h
lemma left_pos_before (j k : ZMod m) (hk : k ≠ j) (ha : W.along j (W.pt k) ≤ 0)
    (hd : dist (W.pt k) (W.pt (j + 1)) ^ 2 < 3) : 0 < W.left j (W.pt k) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 := Real.sqrt_nonneg 3
  have hw := W.wid_gt j
  have hu0 := W.u_nonneg j
  have hu := W.u_lt j
  have hv0 := W.u_nonneg (j + 1)
  have hv := W.u_lt (j + 1)
  have hsep := W.pt_sep hk
  have hh : 1 / 2 ≤ W.ht j (W.pt k) := by
    by_contra hc
    push Not at hc
    have := W.ht_nonneg j k
    have g := W.gap j (by rwa [dist_comm]) (x := W.pt j) (y := W.pt k)
      (by rw [W.ht_pt]; linarith) (by rw [W.ht_pt]; linarith) (by rwa [W.along_pt])
    rw [W.along_pt] at g
    refine W.no_span j (x := W.pt (j + 1)) (y := W.pt k) (by rwa [dist_comm]) ?_
    unfold wid at hw
    linarith
  have hs : -W.along j (W.pt k) < Real.sqrt 3 / 2 := by
    by_contra hc
    push Not at hc
    refine W.no_span j (x := W.pt (j + 1)) (y := W.pt k) (by rwa [dist_comm]) ?_
    unfold wid at hw
    linarith
  have hg : 1 / 2 < W.ht j (W.pt k) - W.u j := by
    have h := W.norm_split j (W.pt k) (W.pt j)
    rw [W.dot_sub, W.det_sub, W.along_pt, W.ht_pt, sub_zero] at h
    have h5 : 1 ≤ dist (W.pt k) (W.pt j) ^ 2 := by nlinarith only [hsep]
    have h6 : W.along j (W.pt k) ^ 2 < 3 / 4 := by nlinarith only [hs, ha, h3]
    by_contra hc
    push Not at hc
    nlinarith only [h, h5, h6, hc, hh, hu, hu0]
  rw [W.left_eq]
  have a1 : Real.sqrt 3 / 2 * (1 / 2) ≤ W.wid j * (W.ht j (W.pt k) - W.u j) :=
    mul_le_mul hw.le hg.le (by norm_num) (W.wid_pos j).le
  have a2 : -(1 / 2 * (Real.sqrt 3 / 2)) ≤ (W.u (j + 1) - W.u j) * -W.along j (W.pt k) := by
    have b1 := mul_nonneg (show 0 ≤ W.u (j + 1) - W.u j + 1 / 2 by linarith)
      (neg_nonneg.mpr ha)
    linarith only [b1, hs]
  have a3 : 0 ≤ (W.u (j + 1) - W.u j) * -W.along j (W.pt k) ∨
      -(1 / 2 * (Real.sqrt 3 / 2)) < (W.u (j + 1) - W.u j) * -W.along j (W.pt k) := by
    rcases le_or_gt 0 (W.u (j + 1) - W.u j) with b | b
    · exact Or.inl (mul_nonneg b (neg_nonneg.mpr ha))
    · right
      have b1 := mul_le_mul_of_nonneg_left hs.le (neg_nonneg.mpr b.le)
      have b2 := mul_lt_mul_of_pos_right (show -(W.u (j + 1) - W.u j) < 1 / 2 by linarith)
        (show 0 < Real.sqrt 3 / 2 by positivity)
      linarith only [b1, b2]
  have h4' : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases a3 with a3 | a3 <;> linarith only [a1, a3, h4']
lemma left_pos_after (j k : ZMod m) (hk : k ≠ j + 1) (ha : W.wid j ≤ W.along j (W.pt k))
    (hd : dist (W.pt k) (W.pt j) ^ 2 < 3) : 0 < W.left j (W.pt k) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 := Real.sqrt_nonneg 3
  have hw := W.wid_gt j
  have hu0 := W.u_nonneg j
  have hu := W.u_lt j
  have hv0 := W.u_nonneg (j + 1)
  have hv := W.u_lt (j + 1)
  have hsep := W.pt_sep hk
  have hh : 1 / 2 ≤ W.ht j (W.pt k) := by
    by_contra hc
    push Not at hc
    have := W.ht_nonneg j k
    have g := W.gap j hsep (x := W.pt k) (y := W.pt (j + 1))
      (by rw [W.ht_pt_succ]; linarith) (by rw [W.ht_pt_succ]; linarith) ha
    refine W.no_span j (x := W.pt k) (y := W.pt j) hd ?_
    rw [W.along_pt]
    unfold wid at hw g
    linarith
  have hs : W.along j (W.pt k) - W.wid j < Real.sqrt 3 / 2 := by
    by_contra hc
    push Not at hc
    refine W.no_span j (x := W.pt k) (y := W.pt j) hd ?_
    rw [W.along_pt]
    linarith
  have hg : 1 / 2 < W.ht j (W.pt k) - W.u (j + 1) := by
    have h := W.norm_split j (W.pt k) (W.pt (j + 1))
    rw [W.dot_sub, W.det_sub, W.ht_pt_succ] at h
    have h5 : 1 ≤ dist (W.pt k) (W.pt (j + 1)) ^ 2 := by nlinarith only [hsep]
    change dist (W.pt k) (W.pt (j + 1)) ^ 2 = (W.along j (W.pt k) - W.wid j) ^ 2 + _ at h
    have h6 : (W.along j (W.pt k) - W.wid j) ^ 2 < 3 / 4 := by nlinarith only [hs, ha, h3]
    by_contra hc
    push Not at hc
    nlinarith only [h, h5, h6, hc, hh, hv, hv0]
  rw [W.left_eq]
  have a1 : Real.sqrt 3 / 2 * (1 / 2) ≤ W.wid j * (W.ht j (W.pt k) - W.u (j + 1)) :=
    mul_le_mul hw.le hg.le (by norm_num) (W.wid_pos j).le
  have a3 : -(1 / 2 * (Real.sqrt 3 / 2)) <
      -((W.u (j + 1) - W.u j) * (W.along j (W.pt k) - W.wid j)) ∨
      0 ≤ -((W.u (j + 1) - W.u j) * (W.along j (W.pt k) - W.wid j)) := by
    have hs' : 0 ≤ W.along j (W.pt k) - W.wid j := by linarith
    rcases le_or_gt 0 (W.u (j + 1) - W.u j) with b | b
    · left
      have b1 := mul_le_mul_of_nonneg_left hs.le b
      have b2 := mul_lt_mul_of_pos_right (show W.u (j + 1) - W.u j < 1 / 2 by linarith)
        (show 0 < Real.sqrt 3 / 2 by positivity)
      linarith only [b1, b2]
    · right
      have b1 := mul_nonneg (neg_nonneg.mpr b.le) hs'
      linarith only [b1]
  have h4' : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have e : W.wid j * (W.ht j (W.pt k) - W.u j) - (W.u (j + 1) - W.u j) * W.along j (W.pt k) =
      W.wid j * (W.ht j (W.pt k) - W.u (j + 1)) -
        (W.u (j + 1) - W.u j) * (W.along j (W.pt k) - W.wid j) := by ring
  rw [e]
  rcases a3 with a3 | a3 <;> linarith only [a1, a3, h4']
lemma side_cases (j k : ZMod m) :
    W.along j (W.pt k) ≤ 0 ∨ W.wid j ≤ W.along j (W.pt k) ∨
      (0 < W.along j (W.pt k) ∧ W.along j (W.pt k) < W.wid j ∧ 0 < W.left j (W.pt k)) := by
  rcases le_or_gt (W.along j (W.pt k)) 0 with h0 | h0
  · exact Or.inl h0
  rcases le_or_gt (W.wid j) (W.along j (W.pt k)) with h1 | h1
  · exact Or.inr (Or.inl h1)
  refine Or.inr (Or.inr ⟨h0, h1, ?_⟩)
  have hk : k ≠ j := by
    rintro rfl
    rw [W.along_pt] at h0
    exact lt_irrefl _ h0
  have hk' : k ≠ j + 1 := by
    rintro rfl
    exact lt_irrefl _ h1
  rcases W.link_side j (W.c k) (fun h => hk (W.c_inj h)) (fun h => hk' (W.c_inj h)) with h | h | h
  · exact absurd h0 (not_lt.mpr h)
  · change 0 ≤ dot2 (W.e j) (W.pt k - W.pt (j + 1)) at h
    rw [W.dot_sub] at h
    unfold wid at h1
    linarith
  · exact h
lemma along_comb (j : ZMod m) (x y : P2) (t : ℝ) :
    W.along j ((1 - t) • x + t • y) = (1 - t) * W.along j x + t * W.along j y := by
  simp only [along, dot2, p2_sub_zero, p2_sub_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
lemma ht_comb (j : ZMod m) (x y : P2) (t : ℝ) :
    W.ht j ((1 - t) • x + t • y) = (1 - t) * W.ht j x + t * W.ht j y := by
  simp only [ht, det2, p2_sub_zero, p2_sub_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
lemma left_comb (j : ZMod m) (x y : P2) (t : ℝ) :
    W.left j ((1 - t) • x + t • y) = (1 - t) * W.left j x + t * W.left j y := by
  simp only [left, det2, p2_sub_zero, p2_sub_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
lemma left_start (j : ZMod m) : W.left j (W.pt j) = 0 := by simp [left, det2]
lemma left_end (j : ZMod m) : W.left j (W.pt (j + 1)) = 0 := by
  simp only [left, det2]; ring
lemma eq_comb_of_left_zero (j : ZMod m) {p : P2} (h : W.left j p = 0) :
    p = (1 - W.along j p / W.wid j) • W.pt j + (W.along j p / W.wid j) • W.pt (j + 1) := by
  have hw := (W.wid_pos j).ne'
  have he := W.e_unit j
  have hA : W.along j p * (W.pt (j + 1) - W.pt j) 0 = W.wid j * (p - W.pt j) 0 := by
    unfold left at h
    simp only [along, wid, det2, dot2, p2_sub_zero, p2_sub_one] at h ⊢
    linear_combination (W.e j) 1 * h
  have hB : W.along j p * (W.pt (j + 1) - W.pt j) 1 = W.wid j * (p - W.pt j) 1 := by
    unfold left at h
    simp only [along, wid, det2, dot2, p2_sub_zero, p2_sub_one] at h ⊢
    linear_combination (-(W.e j) 0) * h
  simp only [p2_sub_zero, p2_sub_one] at hA hB
  apply p2_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -hA
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -hB
def dir (j : ZMod m) : ZMod 6 := (W.p j).2
lemma dir_succ (j : ZMod m) : W.dir (j + 1) = W.dir j + W.turn j := W.p_turn j
lemma e_rot (j : ZMod m) :
    (W.e (j + 1)) 0 = Real.cos (W.turn j * (Real.pi / 3)) * (W.e j) 0 -
        Real.sin (W.turn j * (Real.pi / 3)) * (W.e j) 1 ∧
      (W.e (j + 1)) 1 = Real.sin (W.turn j * (Real.pi / 3)) * (W.e j) 0 +
        Real.cos (W.turn j * (Real.pi / 3)) * (W.e j) 1 := by
  have hval : (W.dir (j + 1)).val = ((W.dir j).val + W.turn j) % 6 := by
    rw [W.dir_succ, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hang : degToRad (60 * ((W.p (j + 1)).2.val : ℝ) + W.θ) =
      (degToRad (60 * ((W.p j).2.val : ℝ) + W.θ) + W.turn j * (Real.pi / 3)) -
        ((((W.dir j).val + W.turn j) / 6 : ℕ) : ℝ) * (2 * Real.pi) := by
    have h := Nat.mod_add_div ((W.dir j).val + W.turn j) 6
    rw [← hval] at h
    have h' := congrArg (fun k : ℕ => (k : ℝ)) h
    push_cast at h'
    change degToRad (60 * ((W.dir (j + 1)).val : ℝ) + W.θ) =
      (degToRad (60 * ((W.dir j).val : ℝ) + W.θ) + _) - _
    unfold degToRad
    linear_combination (Real.pi / 3) * h'
  constructor
  · simp only [Walls.e, unitVec, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hang, Real.cos_sub_nat_mul_two_pi, Real.cos_add]; ring
  · simp only [Walls.e, unitVec, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hang, Real.sin_sub_nat_mul_two_pi, Real.sin_add]; ring
lemma side_step {j : ZMod m} (h : W.turn j = 0) :
    W.e (j + 1) = W.e j ∧ ∀ x, W.ht (j + 1) x = W.ht j x := by
  have he : W.e (j + 1) = W.e j := by
    have h' := W.e_rot j
    rw [h] at h'
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero] at h'
    exact p2_ext (by rw [h'.1]; ring) (by rw [h'.2]; ring)
  refine ⟨he, fun x => ?_⟩
  have h1 := W.det_sub (j + 1) x (W.pt (j + 1))
  have h2 := W.det_sub j x (W.pt (j + 1))
  rw [he] at h1
  rw [W.ht_pt] at h1
  rw [W.ht_pt_succ] at h2
  linarith
lemma side_steps (j : ZMod m) (n : ℕ) (h : ∀ i < n, W.turn (j + i) = 0) :
    W.dir (j + n) = W.dir j ∧ ∀ x, W.ht (j + n) x = W.ht j x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih fun i hi => h i (by omega)
    have h0 := h n (by omega)
    have hc : j + ((n + 1 : ℕ) : ZMod m) = j + n + 1 := by push_cast; ring
    rw [hc]
    refine ⟨?_, fun x => ?_⟩
    · rw [W.dir_succ, h0, Nat.cast_zero, add_zero, ih'.1]
    · rw [(W.side_step h0).2, ih'.2]
lemma dir_steps (j : ZMod m) (n : ℕ) :
    W.dir (j + n) = W.dir j + ((∑ i ∈ Finset.range n, W.turn (j + i) : ℕ) : ZMod 6) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : j + ((n + 1 : ℕ) : ZMod m) = j + n + 1 := by push_cast; ring
    rw [hc, W.dir_succ, ih, Finset.sum_range_succ]
    push_cast
    ring
lemma ht_eq_of_dir {j l : ZMod m} (h : W.dir l = W.dir j) (x : P2) : W.ht l x = W.ht j x := by
  set n := (l - j).val with hn
  have hl : j + (n : ZMod m) = l := by rw [hn, ZMod.natCast_zmod_val]; ring
  have hnm : n < m := ZMod.val_lt _
  have htot : ∑ i ∈ Finset.range m, W.turn (j + i) = 6 := by
    rw [← W.turn_sum]
    refine Finset.sum_bij' (fun i _ => j + (i : ZMod m)) (fun k _ => (k - j).val)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_range.mpr (ZMod.val_lt _))
      (fun i hi => ?_) (fun k _ => ?_) (fun _ _ => rfl)
    · rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]
    · rw [ZMod.natCast_zmod_val]; ring
  have hsplit : ∑ i ∈ Finset.range m, W.turn (j + i) =
      ∑ i ∈ Finset.range n, W.turn (j + i) +
        ∑ i ∈ Finset.range (m - n), W.turn (l + i) := by
    have key : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.range m, f i =
        ∑ i ∈ Finset.range n, f i + ∑ i ∈ Finset.range (m - n), f (n + i) := fun f => by
      rw [← Finset.sum_range_add, Nat.add_sub_cancel' hnm.le]
    rw [key fun i => W.turn (j + i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hl]; push_cast; rw [add_assoc]
  have h0 : ((∑ i ∈ Finset.range n, W.turn (j + i) : ℕ) : ZMod 6) = 0 := by
    have h' := W.dir_steps j n
    rw [hl, h] at h'
    exact left_eq_add.mp h'
  rw [ZMod.natCast_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  rcases (show ∑ i ∈ Finset.range n, W.turn (j + i) = 0 ∨
      ∑ i ∈ Finset.range (m - n), W.turn (l + i) = 0 by omega) with h1 | h1
  · rw [← hl]
    exact (W.side_steps j n fun i hi =>
      Finset.sum_eq_zero_iff.mp h1 i (Finset.mem_range.mpr hi)).2 x
  · have hback : l + ((m - n : ℕ) : ZMod m) = j := by
      rw [← hl, Nat.cast_sub hnm.le, ZMod.natCast_self]; ring
    have := (W.side_steps l (m - n) fun i hi =>
      Finset.sum_eq_zero_iff.mp h1 i (Finset.mem_range.mpr hi)).2 x
    rw [hback] at this
    exact this.symm
lemma exists_turn (j : ZMod m) : ∃ n : ℕ, W.turn (j + n) ≠ 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, W.turn i ≠ 0 by rw [W.turn_sum]; norm_num)
  exact ⟨(k - j).val, by rwa [ZMod.natCast_zmod_val, add_sub_cancel]⟩
lemma exists_turn_back (j : ZMod m) : ∃ n : ℕ, W.turn (j - n - 1) ≠ 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, W.turn i ≠ 0 by rw [W.turn_sum]; norm_num)
  refine ⟨(j - 1 - k).val, ?_⟩
  rwa [ZMod.natCast_zmod_val, show j - (j - 1 - k) - 1 = k by ring]
lemma walk_fwd (X : ℝ) (j : ZMod m) (h : dot2 (W.e j) (W.pt j) ≤ X) :
    (∃ l, W.dir l = W.dir j ∧ W.e l = W.e j ∧ dot2 (W.e j) (W.pt l) ≤ X ∧
        X ≤ dot2 (W.e j) (W.pt (l + 1))) ∨
      ∃ k, W.turn k ≠ 0 ∧ W.dir k = W.dir j ∧ W.e k = W.e j ∧
        dot2 (W.e j) (W.pt (k + 1)) ≤ X := by
  obtain ⟨n, hn⟩ := W.exists_turn j
  induction n generalizing j with
  | zero =>
    rcases le_or_gt X (dot2 (W.e j) (W.pt (j + 1))) with h1 | h1
    · exact Or.inl ⟨j, rfl, rfl, h, h1⟩
    · exact Or.inr ⟨j, by simpa using hn, rfl, rfl, h1.le⟩
  | succ n ih =>
    rcases le_or_gt X (dot2 (W.e j) (W.pt (j + 1))) with h1 | h1
    · exact Or.inl ⟨j, rfl, rfl, h, h1⟩
    by_cases h0 : W.turn j = 0
    · have he := (W.side_step h0).1
      have hd : W.dir (j + 1) = W.dir j := by rw [W.dir_succ, h0, Nat.cast_zero, add_zero]
      have := ih (j + 1) (by rw [he]; exact h1.le)
        (by rwa [show j + 1 + (n : ZMod m) = j + ((n + 1 : ℕ) : ZMod m) by push_cast; ring])
      rwa [he, hd] at this
    · exact Or.inr ⟨j, h0, rfl, rfl, h1.le⟩
lemma walk_bwd (X : ℝ) (j : ZMod m) (h : X ≤ dot2 (W.e j) (W.pt j)) :
    (∃ l, W.dir l = W.dir j ∧ W.e l = W.e j ∧ dot2 (W.e j) (W.pt l) ≤ X ∧
        X ≤ dot2 (W.e j) (W.pt (l + 1))) ∨
      ∃ k, W.turn k ≠ 0 ∧ W.dir (k + 1) = W.dir j ∧ W.e (k + 1) = W.e j ∧
        X ≤ dot2 (W.e j) (W.pt (k + 1)) := by
  obtain ⟨n, hn⟩ := W.exists_turn_back j
  induction n generalizing j with
  | zero =>
    have hj : j - 1 + 1 = j := by ring
    exact Or.inr ⟨j - 1, by simpa using hn, by rw [hj], by rw [hj], by rwa [hj]⟩
  | succ n ih =>
    have hj : j - 1 + 1 = j := by ring
    by_cases h0 : W.turn (j - 1) = 0
    · have he := (W.side_step h0).1
      rw [hj] at he
      have hd : W.dir (j - 1) = W.dir j := by
        have := W.dir_succ (j - 1)
        rw [hj, h0, Nat.cast_zero, add_zero] at this
        exact this.symm
      rcases le_or_gt (dot2 (W.e j) (W.pt (j - 1))) X with h1 | h1
      · exact Or.inl ⟨j - 1, hd, he.symm, h1, by rwa [hj]⟩
      have := ih (j - 1) (by rw [← he]; exact h1.le)
        (by rwa [show j - 1 - (n : ZMod m) - 1 = j - ((n + 1 : ℕ) : ZMod m) - 1 by
          push_cast; ring])
      rwa [← he, hd] at this
    · exact Or.inr ⟨j - 1, h0, by rw [hj], by rw [hj], by rwa [hj]⟩
lemma cos_sin_turn {k : ZMod m} (h : W.turn k ≠ 0) :
    (Real.cos (W.turn k * (Real.pi / 3)) = 1 / 2 ∨
        Real.cos (W.turn k * (Real.pi / 3)) = -(1 / 2)) ∧
      Real.sin (W.turn k * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
  have h2 := W.turn_le k
  rcases (show W.turn k = 1 ∨ W.turn k = 2 by omega) with h1 | h1
  · rw [h1]; simp
  · rw [h1, show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.sin_pi_sub]
    simp
lemma ht_next {k : ZMod m} (h : W.turn k ≠ 0) (x : P2) :
    W.ht (k + 1) x = Real.cos (W.turn k * (Real.pi / 3)) *
        det2 (W.e k) (x - W.pt (k + 1)) -
      Real.sin (W.turn k * (Real.pi / 3)) * dot2 (W.e k) (x - W.pt (k + 1)) := by
  have h1 := W.det_sub (k + 1) x (W.pt (k + 1))
  rw [W.ht_pt, W.u_corner k h, sub_zero] at h1
  rw [← h1]
  have hr := W.e_rot k
  simp only [det2, dot2]
  rw [hr.1, hr.2]; ring
lemma ht_corner {k : ZMod m} (h : W.turn k ≠ 0) (x : P2) :
    W.ht k x = det2 (W.e k) (x - W.pt (k + 1)) := by
  rw [W.det_sub, W.ht_pt_succ, W.u_corner k h, sub_zero]
lemma ht_prev {k : ZMod m} (h : W.turn k ≠ 0) (x : P2) :
    W.ht k x = Real.cos (W.turn k * (Real.pi / 3)) * det2 (W.e (k + 1)) (x - W.pt (k + 1)) +
      Real.sin (W.turn k * (Real.pi / 3)) * dot2 (W.e (k + 1)) (x - W.pt (k + 1)) := by
  rw [W.ht_corner h]
  have hr := W.e_rot k
  have h1 := Real.cos_sq_add_sin_sq (W.turn k * (Real.pi / 3))
  simp only [det2, dot2]
  rw [hr.1, hr.2]
  linear_combination (-((W.e k) 0 * (x - W.pt (k + 1)) 1 -
    (W.e k) 1 * (x - W.pt (k + 1)) 0)) * h1
lemma near_side (j : ZMod m) (v : Fin W.n) (hv : W.ht j (W.q v) < 1 / 2) :
    ∃ t, W.c t = v ∧ (W.dir t = W.dir j ∨ W.dir (t - 1) = W.dir j) := by
  by_contra hcon
  push Not at hcon
  set x := W.q v with hx
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 := Real.sqrt_nonneg 3
  have hx0 : 0 ≤ W.ht j x := W.q_side j _
  have hfar : ∀ t, (W.dir t = W.dir j ∨ W.dir (t - 1) = W.dir j) → 1 ≤ dist x (W.pt t) := by
    intro t ht'
    refine W.hq_sep _ _ fun h => ?_
    rcases ht' with h' | h'
    · exact (hcon t h.symm).1 h'
    · exact (hcon t h.symm).2 h'
  have hstrip : ∀ l, W.dir l = W.dir j → W.e l = W.e j → dot2 (W.e j) (W.pt l) ≤ dot2 (W.e j) x →
      dot2 (W.e j) x ≤ dot2 (W.e j) (W.pt (l + 1)) → False := by
    intro l hd he h1 h2
    have a1 : W.along l (W.pt l) ≤ W.along l x := by
      have := W.dot_sub l x (W.pt l)
      rw [he] at this
      simp only [dot2, p2_sub_zero, p2_sub_one] at this h1 ⊢
      linarith
    have a2 : W.along l x ≤ W.along l (W.pt (l + 1)) := by
      have := W.dot_sub l (W.pt (l + 1)) x
      rw [he] at this
      simp only [dot2, p2_sub_zero, p2_sub_one] at this h2 ⊢
      linarith
    have hh : W.ht l x = W.ht j x := W.ht_eq_of_dir hd x
    have g1 := W.gap l (hfar l (Or.inl hd)) (x := x) (y := W.pt l)
      (by rw [hh, W.ht_pt]; linarith [W.u_nonneg l])
      (by rw [hh, W.ht_pt]; linarith [W.u_lt l]) a1
    have hsucc := hfar (l + 1) (Or.inr (by rwa [add_sub_cancel_right]))
    have g2 := W.gap l (by rwa [dist_comm] at hsucc)
      (x := W.pt (l + 1)) (y := x)
      (by rw [hh, W.ht_pt_succ]; linarith [W.u_lt (l + 1)])
      (by rw [hh, W.ht_pt_succ]; linarith [W.u_nonneg (l + 1)]) a2
    refine W.no_span l (x := W.pt (l + 1)) (y := W.pt l) (by rw [dist_comm]; exact W.link_sq l) ?_
    linarith
  have hcorner : ∀ (t : ZMod m) (a h : ℝ), 0 ≤ h → h < 1 / 2 → 0 ≤ a →
      dist x (W.pt t) ^ 2 = a ^ 2 + h ^ 2 → 1 ≤ dist x (W.pt t) → ∀ C : ℝ,
      (C = 1 / 2 ∨ C = -(1 / 2)) → Real.sqrt 3 / 2 * a ≤ C * h → False := by
    intro t a h h0 h1 ha hd hsep C hC hle
    have hsq : 1 ≤ a ^ 2 + h ^ 2 := by rw [← hd]; nlinarith only [hsep]
    have : (Real.sqrt 3 / 2 * a) ^ 2 ≤ (C * h) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    rcases hC with rfl | rfl <;> nlinarith only [this, hsq, h0, h1,
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rcases le_total (dot2 (W.e j) (W.pt j)) (dot2 (W.e j) x) with hle | hle
  · rcases W.walk_fwd _ j hle with ⟨l, hd, he, h1, h2⟩ | ⟨k, hk, hd, he, h1⟩
    · exact hstrip l hd he h1 h2
    have hh : W.ht k x = W.ht j x := W.ht_eq_of_dir hd x
    have hsep := hfar (k + 1) (Or.inr (by rwa [add_sub_cancel_right]))
    have ha : 0 ≤ dot2 (W.e k) (x - W.pt (k + 1)) := by
      rw [he]; simp only [dot2, p2_sub_zero, p2_sub_one] at h1 ⊢; linarith
    have hdet := W.ht_corner hk x
    have hn := W.ht_next hk x
    have hk0 : 0 ≤ W.ht (k + 1) x := W.q_side (k + 1) _
    obtain ⟨hC, hS⟩ := W.cos_sin_turn hk
    rw [← hdet, hh, hS] at hn
    have hd2 := W.norm_split k x (W.pt (k + 1))
    rw [← hdet, hh] at hd2
    exact hcorner (k + 1) _ _ hx0 hv ha hd2 hsep _ hC (by linarith)
  · rcases W.walk_bwd _ j hle with ⟨l, hd, he, h1, h2⟩ | ⟨k, hk, hd, he, h1⟩
    · exact hstrip l hd he h1 h2
    have hh : W.ht (k + 1) x = W.ht j x := W.ht_eq_of_dir hd x
    have hsep := hfar (k + 1) (Or.inl hd)
    have ha : 0 ≤ -dot2 (W.e (k + 1)) (x - W.pt (k + 1)) := by
      rw [he]; simp only [dot2, p2_sub_zero, p2_sub_one] at h1 ⊢; linarith
    have hdet : W.ht (k + 1) x = det2 (W.e (k + 1)) (x - W.pt (k + 1)) := by
      rw [W.det_sub, W.ht_pt, W.u_corner k hk, sub_zero]
    have hn := W.ht_prev hk x
    have hk0 : 0 ≤ W.ht k x := W.q_side k _
    obtain ⟨hC, hS⟩ := W.cos_sin_turn hk
    rw [← hdet, hh, hS] at hn
    have hd2 := W.norm_split (k + 1) x (W.pt (k + 1))
    rw [← hdet, hh, ← neg_sq (dot2 _ _)] at hd2
    exact hcorner (k + 1) _ _ hx0 hv ha hd2 hsep _ hC (by linarith)
lemma balanced (f : Fin W.n → ℤ) : ∑ e ∈ W.B, f e.1 = ∑ e ∈ W.B, f e.2 := by
  have hinj : Set.InjOn (fun i => (W.c i, W.c (i + 1))) (Finset.univ : Finset (ZMod m)) :=
    fun a _ b _ h => W.c_inj (Prod.mk.inj h).1
  unfold Walls.B
  rw [Finset.sum_image hinj, Finset.sum_image hinj]
  exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) fun i => f (W.c i)).symm
lemma mem_B (j : ZMod m) : (W.c j, W.c (j + 1)) ∈ W.B :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)
lemma off_links {p : P2} (h : ∀ l, ¬ onSeg (W.pt l) (W.pt (l + 1)) p) :
    ∀ e ∈ W.B, ¬ onSeg (W.q e.1) (W.q e.2) p := by
  intro e he
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp he
  exact h l
def LinksIn (F : Finset (Tri W.n)) : Prop :=
  ∀ l : ZMod m, ∃ t ∈ F, (W.c l, W.c (l + 1)) ∈ triEdges t ∨ (W.c (l + 1), W.c l) ∈ triEdges t
lemma strip_free {F : Finset (Tri W.n)} {B : Finset (Fin W.n × Fin W.n)}
    (hV : IsValidTri W.q B F) (hL : W.LinksIn F) {j l : ZMod m} (hlj : l ≠ j) {z : P2}
    (ha0 : 0 < W.along j z) (ha1 : W.along j z < W.wid j) (hc : W.left j z ≤ 0) :
    ¬ onSeg (W.pt l) (W.pt (l + 1)) z := by
  rintro ⟨t, ht0, ht1, hz⟩
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 := Real.sqrt_nonneg 3
  have haz : W.along j z =
      (1 - t) * W.along j (W.pt l) + t * W.along j (W.pt (l + 1)) := by rw [hz, W.along_comb]
  have hcz : W.left j z = (1 - t) * W.left j (W.pt l) + t * W.left j (W.pt (l + 1)) := by
    rw [hz, W.left_comb]
  have ht1' : 0 ≤ 1 - t := by linarith
  have hw := W.wid_pos j
  by_cases hxQ : l = j + 1
  · have hax : W.along j (W.pt l) = W.wid j := by rw [hxQ]; rfl
    have hcx : W.left j (W.pt l) = 0 := by rw [hxQ, W.left_end]
    rw [hax] at haz
    rw [hcx, mul_zero, zero_add] at hcz
    have htpos : 0 < t := by
      refine lt_of_le_of_ne ht0 fun h => ?_
      rw [← h] at haz; simp at haz; linarith
    have hcy : 0 < W.left j (W.pt (l + 1)) := by
      rcases W.side_cases j (l + 1) with h | h | h
      · refine W.left_pos_before j (l + 1) ?_ h ?_
        · rw [hxQ]; exact W.two_ne j
        · rw [← hxQ, dist_comm]; exact W.link_sq l
      · exfalso
        linarith only [haz, ha1, mul_le_mul_of_nonneg_left h ht0]
      · exact h.2.2
    have := mul_pos htpos hcy
    linarith
  by_cases hyP : l + 1 = j
  · have hay : W.along j (W.pt (l + 1)) = 0 := by rw [hyP, W.along_pt]
    have hcy : W.left j (W.pt (l + 1)) = 0 := by rw [hyP, W.left_start]
    rw [hay, mul_zero, add_zero] at haz
    rw [hcy, mul_zero, add_zero] at hcz
    have htlt : 0 < 1 - t := by
      refine lt_of_le_of_ne ht1' fun h => ?_
      rw [← h] at haz; simp at haz; linarith
    have hcx : 0 < W.left j (W.pt l) := by
      rcases W.side_cases j l with h | h | h
      · exfalso
        linarith only [haz, ha0, mul_nonpos_of_nonneg_of_nonpos ht1' h]
      · refine W.left_pos_after j l hxQ h ?_
        rw [← hyP]; exact W.link_sq l
      · exact h.2.2
    have := mul_pos htlt hcx
    linarith
  have hxy : dist (W.pt l) (W.pt (l + 1)) ^ 2 < 3 := W.link_sq l
  have hLR : ∀ x y : ZMod m, x ≠ j → x ≠ j + 1 → y ≠ j → y ≠ j + 1 →
      dist (W.pt x) (W.pt y) ^ 2 < 3 → W.along j (W.pt x) ≤ 0 → W.wid j ≤ W.along j (W.pt y) →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < (1 - s) * W.along j (W.pt x) + s * W.along j (W.pt y) →
      (1 - s) * W.along j (W.pt x) + s * W.along j (W.pt y) < W.wid j →
      0 < (1 - s) * W.left j (W.pt x) + s * W.left j (W.pt y) := by
    intro x y hxj hxj1 hyj hyj1 hd hax hay s hs0 hs1 hz0 hz1
    have hwg := W.wid_gt j
    have hhx : 1 / 2 ≤ W.ht j (W.pt x) := by
      by_contra hcon
      push Not at hcon
      have := W.ht_nonneg j x
      have g := W.gap j (by rw [dist_comm]; exact W.pt_sep hxj) (x := W.pt j) (y := W.pt x)
        (by rw [W.ht_pt]; linarith [W.u_lt j]) (by rw [W.ht_pt]; linarith [W.u_nonneg j])
        (by rwa [W.along_pt])
      rw [W.along_pt] at g
      refine W.no_span j (x := W.pt y) (y := W.pt x) (by rwa [dist_comm]) ?_
      linarith
    have hhy : 1 / 2 ≤ W.ht j (W.pt y) := by
      by_contra hcon
      push Not at hcon
      have := W.ht_nonneg j y
      have g := W.gap j (W.pt_sep hyj1) (x := W.pt y) (y := W.pt (j + 1))
        (by rw [W.ht_pt_succ]; linarith [W.u_nonneg (j + 1)])
        (by rw [W.ht_pt_succ]; linarith [W.u_lt (j + 1)]) hay
      refine W.no_span j (x := W.pt y) (y := W.pt x) (by rwa [dist_comm]) ?_
      unfold wid at hwg g
      linarith
    set p := (1 - s) • W.pt x + s • W.pt y with hp
    have hhp : 1 / 2 ≤ W.ht j p := by
      rw [hp, W.ht_comb]
      nlinarith only [mul_le_mul_of_nonneg_left hhx (sub_nonneg.mpr hs1),
        mul_le_mul_of_nonneg_left hhy hs0]
    have hap : W.along j p = (1 - s) * W.along j (W.pt x) + s * W.along j (W.pt y) := by
      rw [hp, W.along_comb]
    rw [← W.left_comb, ← hp, W.left_eq]
    rw [← hap] at hz0 hz1
    have a1 : W.u j * (W.wid j - W.along j p) < 1 / 2 * (W.wid j - W.along j p) :=
      mul_lt_mul_of_pos_right (W.u_lt j) (by linarith)
    have a2 : W.u (j + 1) * W.along j p ≤ 1 / 2 * W.along j p :=
      mul_le_mul_of_nonneg_right (W.u_lt (j + 1)).le hz0.le
    have a3 : W.wid j * (1 / 2) ≤ W.wid j * W.ht j p := mul_le_mul_of_nonneg_left hhp hw.le
    nlinarith only [a1, a2, a3, hz0, hz1]
  have hX : ∀ x y : ZMod m, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → z = (1 - s) • W.pt x + s • W.pt y →
      (∃ f ∈ F, (W.c x, W.c y) ∈ triEdges f ∨ (W.c y, W.c x) ∈ triEdges f) →
      W.along j (W.pt x) ≤ 0 ∨ W.wid j ≤ W.along j (W.pt x) →
      0 < W.along j (W.pt y) → W.along j (W.pt y) < W.wid j → 0 < W.left j (W.pt y) → False := by
    intro x y s hs0 hs1 hzs hf hax hay0 hay1 hcy
    have haz' : W.along j z = (1 - s) * W.along j (W.pt x) + s * W.along j (W.pt y) := by
      rw [hzs, W.along_comb]
    have hcz' : W.left j z = (1 - s) * W.left j (W.pt x) + s * W.left j (W.pt y) := by
      rw [hzs, W.left_comb]
    have hs1' : s < 1 := by
      refine lt_of_le_of_ne hs1 fun h => ?_
      rw [h] at hcz'; simp at hcz'; linarith
    have hs0' : 0 < s := by
      refine lt_of_le_of_ne hs0 fun h => ?_
      rw [← h] at haz'; simp at haz'
      rcases hax with h' | h' <;> linarith
    have hcx : W.left j (W.pt x) < 0 := by
      by_contra hcon
      push Not at hcon
      have := mul_nonneg (sub_nonneg.mpr hs1) hcon
      have := mul_pos hs0' hcy
      linarith
    set cx := W.left j (W.pt x) with hcxd
    set cy := W.left j (W.pt y) with hcyd
    set τ := -cx / (cy - cx) with hτ
    have hden : 0 < cy - cx := by linarith
    have hτ0 : 0 < τ := div_pos (by linarith) hden
    have hτ1 : τ < 1 := by rw [hτ, div_lt_one hden]; linarith
    have hsτ : s ≤ τ := by
      rw [hτ, le_div_iff₀ hden]
      have e : -cx - s * (cy - cx) = -W.left j z := by rw [hcz']; ring
      linarith only [e, hc]
    set p := (1 - τ) • W.pt x + τ • W.pt y with hp
    have hcp : W.left j p = 0 := by
      rw [hp, W.left_comb, ← hcxd, ← hcyd, hτ]
      field_simp
      ring
    have hap : W.along j p = (1 - τ) * W.along j (W.pt x) + τ * W.along j (W.pt y) := by
      rw [hp, W.along_comb]
    have hap' : 0 < W.along j p ∧ W.along j p < W.wid j := by
      set ax := W.along j (W.pt x)
      set ay := W.along j (W.pt y)
      rw [hap]
      rw [haz'] at ha0 ha1
      rcases hax with h' | h'
      · have m1 : 0 ≤ (τ - s) * (ay - ax) := mul_nonneg (by linarith) (by linarith)
        have m2 : 0 ≤ (1 - τ) * (-ax) := mul_nonneg (by linarith) (by linarith)
        have m3 : τ * ay < τ * W.wid j := mul_lt_mul_of_pos_left hay1 hτ0
        have m4 : τ * W.wid j ≤ 1 * W.wid j := mul_le_mul_of_nonneg_right hτ1.le hw.le
        constructor <;> linarith only [ha0, ha1, m1, m2, m3, m4]
      · have m1 : 0 ≤ (τ - s) * (ax - ay) := mul_nonneg (by linarith) (by linarith)
        have m3 : 0 < τ * ay := mul_pos hτ0 hay0
        have m4 : 0 ≤ (1 - τ) * ax := mul_nonneg (by linarith) (by linarith)
        constructor <;> linarith only [ha0, ha1, m1, m3, m4]
    have hpj := W.eq_comb_of_left_zero j hcp
    set r := W.along j p / W.wid j with hr
    have hr0 : 0 < r := div_pos hap'.1 hw
    have hr1 : r < 1 := by rw [hr, div_lt_one hw]; exact hap'.2
    have hD : det2 (W.pt (j + 1) - W.pt j) (W.pt y - W.pt x) ≠ 0 := by
      have : det2 (W.pt (j + 1) - W.pt j) (W.pt y - W.pt x) = cy - cx := by
        rw [hcxd, hcyd]; simp only [left, det2, p2_sub_zero, p2_sub_one]; ring
      rw [this]; exact hden.ne'
    obtain ⟨g, hg, hge⟩ := hL j
    obtain ⟨f, hf, hfe⟩ := hf
    have hgen : ∀ (e' : Fin W.n × Fin W.n) (σ : ℝ), e' ∈ triEdges g → 0 < σ → σ < 1 →
        (1 - σ) • W.q e'.1 + σ • W.q e'.2 = p →
        (det2 (W.q e'.2 - W.q e'.1) (W.pt y - W.pt x) ≠ 0) → False := by
      intro e' σ he' hσ0 hσ1 hpe hD'
      rcases hfe with hfe | hfe
      · exact no_cross hV hg hf he' hfe hσ0 hσ1 hτ0 hτ1 (by rw [hpe]; exact hp) hD'
      · refine no_cross hV hg hf he' hfe hσ0 hσ1 (r := 1 - τ) (by linarith) (by linarith) ?_ ?_
        · rw [hpe, hp, sub_sub_cancel, add_comm]; rfl
        · intro h
          apply hD'
          change det2 _ (W.pt x - W.pt y) = 0 at h
          simp only [det2, p2_sub_zero, p2_sub_one] at h ⊢
          linarith
    rcases hge with hge | hge
    · exact hgen _ r hge hr0 hr1 hpj.symm hD
    · refine hgen _ (1 - r) hge (by linarith) (by linarith) ?_ ?_
      · rw [sub_sub_cancel, add_comm]; exact hpj.symm
      · intro h
        apply hD
        change det2 (W.pt j - W.pt (j + 1)) _ = 0 at h
        simp only [det2, p2_sub_zero, p2_sub_one] at h ⊢
        linarith
  have hxj : l ≠ j := hlj
  have hyj1 : l + 1 ≠ j + 1 := fun h => hlj (add_right_cancel h)
  have hz' : z = (1 - (1 - t)) • W.pt (l + 1) + (1 - t) • W.pt l := by
    rw [hz, sub_sub_cancel, add_comm]
  have hfl := hL l
  have hfl' : ∃ f ∈ F, (W.c (l + 1), W.c l) ∈ triEdges f ∨ (W.c l, W.c (l + 1)) ∈ triEdges f := by
    obtain ⟨f, hf, h⟩ := hfl; exact ⟨f, hf, h.symm⟩
  rcases W.side_cases j l with hx | hx | hx <;> rcases W.side_cases j (l + 1) with hy | hy | hy
  · linarith only [haz, ha0, mul_nonpos_of_nonneg_of_nonpos ht1' hx,
      mul_nonpos_of_nonneg_of_nonpos ht0 hy]
  · have := hLR l (l + 1) hxj hxQ hyP hyj1 hxy hx hy t ht0 ht1 (haz ▸ ha0) (haz ▸ ha1)
    linarith
  · exact hX l (l + 1) t ht0 ht1 hz hfl (Or.inl hx) hy.1 hy.2.1 hy.2.2
  · have := hLR (l + 1) l hyP hyj1 hxj hxQ (by rwa [dist_comm]) hy hx (1 - t) ht1' (by linarith)
      (by rw [sub_sub_cancel]; linarith) (by rw [sub_sub_cancel]; linarith)
    rw [sub_sub_cancel] at this
    linarith
  · linarith only [haz, ha1, mul_le_mul_of_nonneg_left hx ht1', mul_le_mul_of_nonneg_left hy ht0]
  · exact hX l (l + 1) t ht0 ht1 hz hfl (Or.inr hx) hy.1 hy.2.1 hy.2.2
  · exact hX (l + 1) l (1 - t) ht1' (by linarith) hz' hfl' (Or.inl hy) hx.1 hx.2.1 hx.2.2
  · exact hX (l + 1) l (1 - t) ht1' (by linarith) hz' hfl' (Or.inr hy) hx.1 hx.2.1 hx.2.2
  · linarith only [hc, hcz, mul_nonneg ht1' hx.2.2.le, mul_nonneg ht0 hy.2.2.le,
      show 0 < (1 - t) * W.left j (W.pt l) + t * W.left j (W.pt (l + 1)) by
        rcases ht0.lt_or_eq with h | h
        · exact add_pos_of_nonneg_of_pos (mul_nonneg ht1' hx.2.2.le) (mul_pos h hy.2.2)
        · rw [← h]; simpa using hx.2.2]
noncomputable def S (p : P2) : ℤ := windSum W.q W.B p
lemma S_right {F : Finset (Tri W.n)} {B : Finset (Fin W.n × Fin W.n)}
    (hV : IsValidTri W.q B F) (hL : W.LinksIn F) (j : ZMod m) {z : P2}
    (ha0 : 0 < W.along j z) (ha1 : W.along j z < W.wid j) (hc : W.left j z < 0) : W.S z = 0 := by
  set R : Set P2 := {p | 0 < W.along j p ∧ W.along j p < W.wid j ∧ W.left j p < 0} with hR
  have hconv : Convex ℝ R := by
    intro x hx y hy a b ha hb hab
    have hb1 : a = 1 - b := by linarith
    have hb1' : b ≤ 1 := by linarith
    simp only [hR, Set.mem_ofPred_eq, hb1, W.along_comb, W.left_comb] at hx hy ⊢
    rcases hb.lt_or_eq with h | h
    · have h1 := mul_nonneg (sub_nonneg.mpr hb1') hx.1.le
      have h2 := mul_pos h hy.1
      have h3 := mul_le_mul_of_nonneg_left hx.2.1.le (sub_nonneg.mpr hb1')
      have h4 := mul_lt_mul_of_pos_left hy.2.1 h
      have h5 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb1') hx.2.2.le
      have h6 := mul_neg_of_pos_of_neg h hy.2.2
      refine ⟨by linarith, by linarith, by linarith⟩
    · rw [← h]; simpa using hx
  have hoff : ∀ p ∈ R, ∀ e ∈ W.B, ¬ onSeg (W.q e.1) (W.q e.2) p := by
    intro p hp
    refine W.off_links fun l h => ?_
    by_cases hlj : l = j
    · rw [hlj] at h
      obtain ⟨t, _, _, rfl⟩ := h
      have := hp.2.2
      rw [W.left_comb, W.left_start, W.left_end] at this
      simp at this
    · exact W.strip_free hV hL hlj hp.1 hp.2.1 hp.2.2.le h
  set n : P2 := !₂[-(W.e j) 1, (W.e j) 0] with hn
  set z0 : P2 := W.pt j + (W.wid j / 2) • W.e j + (-W.u j - 1) • n with hz0
  have he := W.e_unit j
  have ha : W.along j z0 = W.wid j / 2 := by
    simp only [along, dot2, hz0, hn, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination (W.wid j / 2) * he
  have hh : W.ht j z0 = -1 := by
    have h1 : det2 (W.e j) (z0 - W.pt j) = -W.u j - 1 := by
      simp only [det2, hz0, hn, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination (-W.u j - 1) * he
    rw [W.det_sub, W.ht_pt] at h1
    linarith
  have hw := W.wid_pos j
  have hz0R : z0 ∈ R := by
    refine ⟨by rw [ha]; linarith, by rw [ha]; linarith, ?_⟩
    rw [W.left_eq, ha, hh]
    have h1 := mul_nonneg (W.u_nonneg j) hw.le
    have h2 := mul_nonneg (W.u_nonneg (j + 1)) hw.le
    nlinarith only [h1, h2, hw]
  unfold S
  rw [windSum_convex W.balanced hconv hoff (show z ∈ R from ⟨ha0, ha1, hc⟩) hz0R]
  refine windSum_outside W.balanced (v := W.e j) (o := W.o j) ?_
    (fun x => W.q_side j x) (by change W.ht j z0 < 0; rw [hh]; norm_num)
  intro h
  rw [h] at he
  simp at he
lemma S_left {F : Finset (Tri W.n)} {B : Finset (Fin W.n × Fin W.n)}
    (hV : IsValidTri W.q B F) (hL : W.LinksIn F) (j : ZMod m) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {v : P2} (hv : 0 < det2 (W.pt (j + 1) - W.pt j) v) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), W.S (((1 - s) • W.pt j + s • W.pt (j + 1)) + δ • v) = 1 ∧
      W.S (((1 - s) • W.pt j + s • W.pt (j + 1)) + (-δ) • v) = 0 := by
  classical
  set z := (1 - s) • W.pt j + s • W.pt (j + 1) with hz
  set P := W.pt j with hP
  set Q := W.pt (j + 1) with hQ
  have hw := W.wid_pos j
  have haz : W.along j z = s * W.wid j := by
    rw [hz, W.along_comb, W.along_pt, mul_zero, zero_add]; rfl
  have haz0 : 0 < W.along j z := by rw [haz]; exact mul_pos hs0 hw
  have haz1 : W.along j z < W.wid j := by
    rw [haz]; exact mul_lt_of_lt_one_left hw hs1
  have hcz : W.left j z = 0 := by rw [hz, W.left_comb, W.left_start, W.left_end]; ring
  have hother : ∀ l, l ≠ j → ¬ onSeg (W.pt l) (W.pt (l + 1)) z :=
    fun l hl => W.strip_free hV hL hl haz0 haz1 hcz.le
  have hzv : ∀ x ∈ Finset.univ.image W.c, W.q x ≠ z := by
    intro x hx h
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    by_cases hk : k = j
    · rw [hk] at h
      change P = z at h
      rw [← h, hP, W.along_pt] at haz0
      exact lt_irrefl _ haz0
    · exact hother k hk (h ▸ left_mem_onSeg _ _)
  set ν : P2 := !₂[-(Q - P) 1, (Q - P) 0] with hν
  have hQP : 0 < normSq2 (Q - P) := by
    rw [normSq2_sub_eq_dist_sq]
    exact pow_pos (lt_of_lt_of_le one_pos (W.pt_sep (W.one_ne j))) 2
  have hνd : det2 (Q - P) ν = normSq2 (Q - P) := by
    simp only [det2, normSq2, hν, p2_sub_zero, p2_sub_one, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  obtain ⟨r, hr⟩ := exists_apex W.q _ z ν (Q - P) (by rw [hνd]; exact hQP.ne') hzv
  set O := z + ν + r • (Q - P) with hO
  set D := det2 (Q - P) (O - P) with hD
  have hDpos : 0 < D := by
    have : D = normSq2 (Q - P) := by
      rw [hD, hO, hz]
      simp only [det2, normSq2, hν, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [this]; exact hQP
  set rest := W.B.erase (W.c j, W.c (j + 1)) with hrest
  have hsplit : ∀ p, W.S p =
      triWind O P Q p + ∑ e ∈ rest, triWind O (W.q e.1) (W.q e.2) p := by
    intro p
    unfold S
    rw [windSum_eq_tri W.balanced O, hrest, ← Finset.add_sum_erase _ _ (W.mem_B j)]
    rfl
  have hconst : ∀ᶠ p in 𝓝 z, ∑ e ∈ rest, triWind O (W.q e.1) (W.q e.2) p =
      ∑ e ∈ rest, triWind O (W.q e.1) (W.q e.2) z := by
    have h : ∀ e ∈ rest, ∀ᶠ p in 𝓝 z,
        triWind O (W.q e.1) (W.q e.2) p = triWind O (W.q e.1) (W.q e.2) z := by
      intro e he
      obtain ⟨hne, heB⟩ := Finset.mem_erase.mp he
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp heB
      have hl : l ≠ j := fun h => hne (by rw [h])
      refine triWind_eventually ?_ (hother l hl) ?_
      · exact hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · rw [onSeg_symm]; exact hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    filter_upwards [(Filter.eventually_all_finset rest).mpr h] with p hp
    exact Finset.sum_congr rfl hp
  have hline : ∀ u : P2, Tendsto (fun δ : ℝ => z + δ • u) (𝓝[>] 0) (𝓝 z) := by
    intro u
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous fun δ : ℝ => z + δ • u := by fun_prop
    simpa using this.tendsto 0
  have h2 : 0 < det2 (O - Q) (z - Q) := by
    have : det2 (O - Q) (z - Q) = (1 - s) * D := by
      rw [hD, hz]
      simp only [det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [this]; exact mul_pos (sub_pos.mpr hs1) hDpos
  have h3 : 0 < det2 (P - O) (z - O) := by
    have : det2 (P - O) (z - O) = s * D := by
      rw [hD, hz]
      simp only [det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [this]; exact mul_pos hs0 hDpos
  have hnear : ∀ u : P2, ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < det2 (O - Q) (z + δ • u - Q) ∧
      0 < det2 (P - O) (z + δ • u - O) := by
    intro u
    exact ((hline u).eventually
        (((continuous_det2_sub _ _).tendsto z).eventually_const_lt h2)).and
      ((hline u).eventually (((continuous_det2_sub _ _).tendsto z).eventually_const_lt h3))
  have hdet : ∀ δ : ℝ, det2 (Q - P) (z + δ • v - P) = δ * det2 (Q - P) v := by
    intro δ
    rw [hz]
    simp only [det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have htri : ∀ p : P2, 0 < det2 (O - Q) (p - Q) → 0 < det2 (P - O) (p - O) →
      det2 (Q - P) (p - P) ≠ 0 →
      triWind O P Q p = if 0 < det2 (Q - P) (p - P) then 1 else 0 := by
    intro p a b c
    have hcyc : triWind O P Q p = triWind P Q O p := by unfold triWind; ring
    have hoffQ : ∀ A C : P2, det2 (C - A) (p - A) ≠ 0 → ¬ onSeg A C p :=
      fun A C h h' => h (det2_eq_zero_of_onSeg h')
    rw [hcyc, triWind_eq_ite_openTriPt (show 0 < det2 (Q - P) (O - P) from hDpos) (hoffQ _ _ c)
      (hoffQ _ _ a.ne') (hoffQ _ _ b.ne')]
    by_cases h : 0 < det2 (Q - P) (p - P)
    · rw [if_pos h, if_pos]; exact ⟨h, a, b⟩
    · rw [if_neg h, if_neg]; exact fun h' => h h'.1
  have hneg : Tendsto (fun δ : ℝ => z + (-δ) • v) (𝓝[>] 0) (𝓝 z) := by
    simpa only [neg_smul, smul_neg] using hline (-v)
  have hR : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < W.along j (z + (-δ) • v) ∧
      W.along j (z + (-δ) • v) < W.wid j := by
    have hc : Continuous (W.along j) := continuous_dot2_sub _ _
    exact hneg.eventually (((hc.tendsto z).eventually_const_lt haz0).and
      ((hc.tendsto z).eventually_lt_const haz1))
  filter_upwards [(hline v).eventually hconst, hneg.eventually hconst, hnear v, hnear (-v), hR,
    self_mem_nhdsWithin] with δ c1 c2 n1 n2 hR' hδ
  have hδ' : (0 : ℝ) < δ := hδ
  rw [show z + δ • -v = z + (-δ) • v by rw [neg_smul, smul_neg] ] at n2
  have p1 : 0 < det2 (Q - P) (z + δ • v - P) := by rw [hdet]; exact mul_pos hδ' hv
  have p2 : det2 (Q - P) (z + (-δ) • v - P) < 0 := by
    rw [hdet]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hδ') hv
  have hS0 : W.S (z + (-δ) • v) = 0 := W.S_right hV hL j hR'.1 hR'.2 p2
  refine ⟨?_, hS0⟩
  have e1 := hsplit (z + δ • v)
  have e2 := hsplit (z + (-δ) • v)
  rw [c1, htri _ n1.1 n1.2 p1.ne', if_pos p1] at e1
  rw [c2, htri _ n2.1 n2.2 p2.ne, if_neg (not_lt.mpr p2.le), hS0] at e2
  omega
lemma above_free (j : ZMod m) {z : P2} (ha0 : 0 < W.along j z) (ha1 : W.along j z < W.wid j)
    (hc : 0 < W.left j z) (hmin : ∀ l, W.ht j z ≤ W.ht l z) (l : ZMod m) :
    ¬ onSeg (W.pt l) (W.pt (l + 1)) z := by
  rintro ⟨t, ht0, ht1, hz⟩
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 := Real.sqrt_nonneg 3
  have ht1' : 0 ≤ 1 - t := by linarith
  have haz : W.along j z =
      (1 - t) * W.along j (W.pt l) + t * W.along j (W.pt (l + 1)) := by rw [hz, W.along_comb]
  have hw := W.wid_pos j
  by_cases hlj : l = j
  · rw [hz, hlj, W.left_comb, W.left_start, W.left_end] at hc
    simp at hc
  have hhl : ∀ k, k = l ∨ k = l + 1 → W.ht l (W.pt k) < 1 / 2 := by
    rintro k (h | h)
    · rw [h, W.ht_pt]; exact W.u_lt _
    · rw [h, W.ht_pt_succ]; exact W.u_lt _
  by_cases hdir : W.dir l = W.dir j
  · have hout : ∀ k, k = l ∨ k = l + 1 → k ≠ j → k ≠ j + 1 →
        W.along j (W.pt k) ≤ -(Real.sqrt 3 / 2) ∨
          W.wid j + Real.sqrt 3 / 2 ≤ W.along j (W.pt k) := by
      intro k hk h1 h2
      have hh : W.ht j (W.pt k) < 1 / 2 := by
        rw [← W.ht_eq_of_dir hdir]; exact hhl k hk
      have h0 := W.ht_nonneg j k
      rcases le_total (W.along j (W.pt k)) 0 with h | h
      · have g := W.gap j (by rw [dist_comm]; exact W.pt_sep h1) (x := W.pt j) (y := W.pt k)
          (by rw [W.ht_pt]; linarith [W.u_lt j]) (by rw [W.ht_pt]; linarith [W.u_nonneg j])
          (by rwa [W.along_pt])
        rw [W.along_pt] at g
        left; linarith
      rcases le_total (W.wid j) (W.along j (W.pt k)) with h' | h'
      · have g := W.gap j (W.pt_sep h2) (x := W.pt k) (y := W.pt (j + 1))
          (by rw [W.ht_pt_succ]; linarith [W.u_nonneg (j + 1)])
          (by rw [W.ht_pt_succ]; linarith [W.u_lt (j + 1)]) h'
        right; unfold wid; linarith
      exfalso
      have g1 := W.gap j (W.pt_sep h1) (x := W.pt k) (y := W.pt j)
        (by rw [W.ht_pt]; linarith [W.u_nonneg j]) (by rw [W.ht_pt]; linarith [W.u_lt j])
        (by rwa [W.along_pt])
      have g2 := W.gap j (by rw [dist_comm]; exact W.pt_sep h2) (x := W.pt (j + 1)) (y := W.pt k)
        (by rw [W.ht_pt_succ]; linarith [W.u_lt (j + 1)])
        (by rw [W.ht_pt_succ]; linarith [W.u_nonneg (j + 1)]) h'
      rw [W.along_pt] at g1
      refine W.no_span j (x := W.pt (j + 1)) (y := W.pt j)
        (by rw [dist_comm]; exact W.link_sq j) ?_
      rw [W.along_pt]
      linarith
    have hwg := W.wid_gt j
    have hlen := W.link_sq l
    by_cases hxQ : l = j + 1
    · have hax : W.along j (W.pt l) = W.wid j := by rw [hxQ]; rfl
      have hy1 : l + 1 ≠ j := by rw [hxQ]; exact W.two_ne j
      have hy2 : l + 1 ≠ j + 1 := fun h => hlj (add_right_cancel h)
      rcases hout (l + 1) (Or.inr rfl) hy1 hy2 with h | h
      · refine W.no_span j (x := W.pt l) (y := W.pt (l + 1)) hlen ?_
        linarith
      · rw [hax] at haz
        nlinarith only [haz, ha1, mul_le_mul_of_nonneg_left
          (show W.wid j ≤ W.along j (W.pt (l + 1)) by
          linarith) ht0]
    have hx1 : l ≠ j + 1 := hxQ
    by_cases hyP : l + 1 = j
    · have hay : W.along j (W.pt (l + 1)) = 0 := by rw [hyP, W.along_pt]
      rcases hout l (Or.inl rfl) hlj hx1 with h | h
      · rw [hay] at haz
        nlinarith only [haz, ha0, mul_nonpos_of_nonneg_of_nonpos ht1'
          (show W.along j (W.pt l) ≤ 0 by linarith)]
      · refine W.no_span j (x := W.pt l) (y := W.pt (l + 1)) hlen ?_
        linarith
    have hy2 : l + 1 ≠ j + 1 := fun h => hlj (add_right_cancel h)
    rcases hout l (Or.inl rfl) hlj hx1 with hx | hx <;>
      rcases hout (l + 1) (Or.inr rfl) hyP hy2 with hy | hy
    · nlinarith only [haz, ha0, mul_nonpos_of_nonneg_of_nonpos ht1'
        (show W.along j (W.pt l) ≤ 0 by linarith),
        mul_nonpos_of_nonneg_of_nonpos ht0 (show W.along j (W.pt (l + 1)) ≤ 0 by linarith)]
    · refine W.no_span j (x := W.pt (l + 1)) (y := W.pt l) (by rwa [dist_comm]) ?_
      linarith
    · refine W.no_span j (x := W.pt l) (y := W.pt (l + 1)) hlen ?_
      linarith
    · nlinarith only [haz, ha1, mul_le_mul_of_nonneg_left
        (show W.wid j ≤ W.along j (W.pt l) by linarith) ht1',
        mul_le_mul_of_nonneg_left (show W.wid j ≤ W.along j (W.pt (l + 1)) by linarith) ht0]
  have hend : ∀ k, k = l ∨ k = l + 1 → W.ht l (W.pt k) ≤ W.ht j (W.pt k) ∧
      (W.ht l (W.pt k) = W.ht j (W.pt k) → W.ht j (W.pt k) = 0) := by
    intro k hk
    have h1 := hhl k hk
    rcases lt_or_ge (W.ht j (W.pt k)) (1 / 2) with h | h
    swap
    · exact ⟨by linarith, fun h' => by linarith⟩
    obtain ⟨t', ht', hd⟩ := W.near_side j (W.c k) h
    have hkt : t' = k := W.c_inj ht'
    rw [hkt] at hd
    have hdl : W.dir k = W.dir l ∨ W.dir (k - 1) = W.dir l := by
      rcases hk with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h, add_sub_cancel_right])
    have hk1 : k - 1 + 1 = k := by ring
    have hne : W.dir (k - 1) ≠ W.dir k := by
      intro h'
      rcases hd with a | a <;> rcases hdl with b | b
      · exact hdir (b.symm.trans a)
      · exact hdir (b.symm.trans (h'.trans a))
      · exact hdir (b.symm.trans (h'.symm.trans a))
      · exact hdir (b.symm.trans a)
    have hturn : W.turn (k - 1) ≠ 0 := by
      intro h'
      have := W.dir_succ (k - 1)
      rw [hk1, h', Nat.cast_zero, add_zero] at this
      exact hne this.symm
    have hu : W.u k = 0 := by
      have := W.u_corner (k - 1) hturn
      rwa [hk1] at this
    have z1 : W.ht k (W.pt k) = 0 := by rw [W.ht_pt, hu]
    have z2 : W.ht (k - 1) (W.pt k) = 0 := by
      have := W.ht_pt_succ (k - 1)
      rwa [hk1, hu] at this
    have hzero : ∀ i, W.dir k = W.dir i ∨ W.dir (k - 1) = W.dir i → W.ht i (W.pt k) = 0 := by
      rintro i (h | h)
      · rw [← W.ht_eq_of_dir h]; exact z1
      · rw [← W.ht_eq_of_dir h]; exact z2
    rw [hzero j hd, hzero l hdl]
    exact ⟨le_rfl, fun _ => rfl⟩
  have ex := hend l (Or.inl rfl)
  have ey := hend (l + 1) (Or.inr rfl)
  have hdiff : W.ht j z - W.ht l z =
      (1 - t) * (W.ht j (W.pt l) - W.ht l (W.pt l)) +
        t * (W.ht j (W.pt (l + 1)) - W.ht l (W.pt (l + 1))) := by
    rw [hz, W.ht_comb, W.ht_comb]; ring
  have a1 := mul_nonneg ht1' (sub_nonneg.mpr ex.1)
  have a2 := mul_nonneg ht0 (sub_nonneg.mpr ey.1)
  have hmin' := hmin l
  have z1 : (1 - t) * (W.ht j (W.pt l) - W.ht l (W.pt l)) = 0 := by linarith
  have z2 : t * (W.ht j (W.pt (l + 1)) - W.ht l (W.pt (l + 1))) = 0 := by linarith
  have w1 : (1 - t) * W.ht j (W.pt l) = 0 := by
    rcases mul_eq_zero.mp z1 with h | h
    · rw [h, zero_mul]
    · rw [ex.2 (by linarith), mul_zero]
  have w2 : t * W.ht j (W.pt (l + 1)) = 0 := by
    rcases mul_eq_zero.mp z2 with h | h
    · rw [h, zero_mul]
    · rw [ey.2 (by linarith), mul_zero]
  have hz0 : W.ht j z = 0 := by rw [hz, W.ht_comb, w1, w2, add_zero]
  rw [W.left_eq, hz0] at hc
  have h1 := mul_nonneg (W.u_nonneg j) (sub_nonneg.mpr ha1.le)
  have h2 := mul_nonneg (W.u_nonneg (j + 1)) ha0.le
  linarith only [hc, h1, h2]
lemma S_interior {F : Finset (Tri W.n)} {B : Finset (Fin W.n × Fin W.n)}
    (hV : IsValidTri W.q B F) (hL : W.LinksIn F) {v : Fin W.n} (hv : ∀ k, W.c k ≠ v) :
    W.S (W.q v) = 1 := by
  classical
  set x := W.q v with hx
  have hhigh : ∀ j, 1 / 2 ≤ W.ht j x := by
    intro j
    by_contra h
    push Not at h
    obtain ⟨t, ht', _⟩ := W.near_side j v h
    exact hv t ht'
  have hoffx : ∀ e ∈ W.B, ¬ onSeg (W.q e.1) (W.q e.2) x := by
    refine W.off_links fun l h => ?_
    obtain ⟨t, ht0, ht1, h⟩ := h
    have h1 := hhigh l
    rw [h, W.ht_comb, W.ht_pt, W.ht_pt_succ] at h1
    nlinarith only [h1, mul_le_mul_of_nonneg_left (W.u_lt l).le (sub_nonneg.mpr ht1),
      mul_le_mul_of_nonneg_left (W.u_lt (l + 1)).le ht0, W.u_lt l, W.u_lt (l + 1)]
  set y : ℝ → P2 := fun σ => x + !₂[σ, σ ^ 2] with hy
  have hylim : Tendsto y (𝓝[≠] 0) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hc : Continuous y := by
      have : Continuous fun σ : ℝ => (!₂[σ, σ ^ 2] : P2) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop
      exact continuous_const.add this
    have h0 : y 0 = x := by
      have : (!₂[(0 : ℝ), 0 ^ 2] : P2) = 0 := p2_ext (by simp) (by simp)
      simp only [hy, this, add_zero]
    simpa only [h0] using hc.tendsto 0
  have hgen : ∀ j k : ZMod m, ∀ᶠ σ in 𝓝[≠] (0 : ℝ),
      dot2 (W.e j) (y σ - W.pt k) ≠ 0 ∧ W.u k < W.ht j (y σ) := by
    intro j k
    refine Filter.Eventually.and ?_ ?_
    swap
    · have hc : Continuous (W.ht j) := continuous_det2_sub _ _
      exact hylim.eventually ((hc.tendsto x).eventually_const_lt
        (lt_of_lt_of_le (W.u_lt k) (hhigh j)))
    have he : ∀ σ, dot2 (W.e j) (y σ - W.pt k) =
        dot2 (W.e j) (x - W.pt k) + σ * ((W.e j) 0 + σ * (W.e j) 1) := by
      intro σ
      simp only [hy, dot2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    simp only [he]
    have hlim : ∀ f : ℝ → ℝ, Continuous f → f 0 ≠ 0 → ∀ᶠ σ in 𝓝[≠] (0 : ℝ), f σ ≠ 0 :=
      fun f hf h => nhdsWithin_le_nhds (hf.continuousAt.eventually_ne h)
    by_cases hk : dot2 (W.e j) (x - W.pt k) = 0
    swap
    · exact hlim (fun σ => dot2 (W.e j) (x - W.pt k) + σ * ((W.e j) 0 + σ * (W.e j) 1))
        (by fun_prop) (by simpa using hk)
    have h2 : ∀ᶠ σ in 𝓝[≠] (0 : ℝ), (W.e j) 0 + σ * (W.e j) 1 ≠ 0 := by
      by_cases h0 : (W.e j) 0 = 0
      · have h1 : (W.e j) 1 ≠ 0 := by
          intro h1
          have := W.e_unit j
          rw [h0, h1] at this
          norm_num at this
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        rw [h0, zero_add]
        exact mul_ne_zero hσ h1
      · exact hlim (fun σ => (W.e j) 0 + σ * (W.e j) 1) (by fun_prop) (by simpa using h0)
    filter_upwards [h2, self_mem_nhdsWithin] with σ h hσ
    rw [hk, zero_add]
    exact mul_ne_zero hσ h
  have hall : ∀ᶠ σ in 𝓝[≠] (0 : ℝ), (∀ j k : ZMod m,
      dot2 (W.e j) (y σ - W.pt k) ≠ 0 ∧ W.u k < W.ht j (y σ)) ∧ W.S (y σ) = W.S x := by
    refine Filter.Eventually.and ?_ (hylim.eventually (windSum_eventually W.balanced hoffx))
    exact Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun k => hgen j k
  obtain ⟨σ, hσ, hSσ⟩ := hall.exists
  rw [← hSσ]
  set p := y σ with hp
  obtain ⟨j0, _, hj0⟩ := Finset.exists_min_image Finset.univ (fun j => W.ht j p)
    Finset.univ_nonempty
  have hj0' : ∀ l, W.ht j0 p ≤ W.ht l p := fun l => hj0 l (Finset.mem_univ l)
  have hpos : 0 < W.ht j0 p := lt_of_le_of_lt (W.u_nonneg j0) (hσ j0 j0).2
  have hcorner : ∀ k, W.turn k ≠ 0 → W.dir k = W.dir j0 → W.e k = W.e j0 →
      dot2 (W.e j0) (W.pt (k + 1)) ≤ dot2 (W.e j0) p → False := by
    intro k hk hd he h1
    have hh : W.ht k p = W.ht j0 p := W.ht_eq_of_dir hd p
    have ha : 0 ≤ dot2 (W.e k) (p - W.pt (k + 1)) := by
      rw [he]; simp only [dot2, p2_sub_zero, p2_sub_one] at h1 ⊢; linarith
    have ha' : dot2 (W.e k) (p - W.pt (k + 1)) ≠ 0 := (hσ k (k + 1)).1
    have hn := W.ht_next hk p
    obtain ⟨hC, hS⟩ := W.cos_sin_turn hk
    rw [← W.ht_corner hk, hh, hS] at hn
    have := hj0' (k + 1)
    have h3 : 0 < Real.sqrt 3 / 2 * dot2 (W.e k) (p - W.pt (k + 1)) :=
      mul_pos (by positivity) (lt_of_le_of_ne ha ha'.symm)
    rcases hC with hC | hC <;> rw [hC] at hn <;> linarith
  have hcorner' : ∀ k, W.turn k ≠ 0 → W.dir (k + 1) = W.dir j0 → W.e (k + 1) = W.e j0 →
      dot2 (W.e j0) p ≤ dot2 (W.e j0) (W.pt (k + 1)) → False := by
    intro k hk hd he h1
    have hh : W.ht (k + 1) p = W.ht j0 p := W.ht_eq_of_dir hd p
    have ha : dot2 (W.e (k + 1)) (p - W.pt (k + 1)) ≤ 0 := by
      rw [he]; simp only [dot2, p2_sub_zero, p2_sub_one] at h1 ⊢; linarith
    have ha' : dot2 (W.e (k + 1)) (p - W.pt (k + 1)) ≠ 0 := (hσ (k + 1) (k + 1)).1
    have hdet : W.ht (k + 1) p = det2 (W.e (k + 1)) (p - W.pt (k + 1)) := by
      rw [W.det_sub, W.ht_pt, W.u_corner k hk, sub_zero]
    have hn := W.ht_prev hk p
    obtain ⟨hC, hS⟩ := W.cos_sin_turn hk
    rw [← hdet, hh, hS] at hn
    have := hj0' k
    have h3 : Real.sqrt 3 / 2 * dot2 (W.e (k + 1)) (p - W.pt (k + 1)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (lt_of_le_of_ne ha ha')
    rcases hC with hC | hC <;> rw [hC] at hn <;> linarith
  have hfound : ∃ j, W.dir j = W.dir j0 ∧ W.e j = W.e j0 ∧
      dot2 (W.e j0) (W.pt j) ≤ dot2 (W.e j0) p ∧
      dot2 (W.e j0) p ≤ dot2 (W.e j0) (W.pt (j + 1)) := by
    rcases le_total (dot2 (W.e j0) (W.pt j0)) (dot2 (W.e j0) p) with hle | hle
    · rcases W.walk_fwd _ j0 hle with h | ⟨k, hk, hd, he, h1⟩
      · exact h
      · exact (hcorner k hk hd he h1).elim
    · rcases W.walk_bwd _ j0 hle with h | ⟨k, hk, hd, he, h1⟩
      · exact h
      · exact (hcorner' k hk hd he h1).elim
  obtain ⟨j, hd, he, h1, h2⟩ := hfound
  have haj0 : 0 < W.along j p := by
    refine lt_of_le_of_ne ?_ (hσ j j).1.symm
    change 0 ≤ dot2 (W.e j) (p - W.pt j)
    rw [he]; simp only [dot2, p2_sub_zero, p2_sub_one] at h1 ⊢; linarith
  have haj1 : W.along j p < W.wid j := by
    have hne : dot2 (W.e j) (p - W.pt (j + 1)) ≠ 0 := (hσ j (j + 1)).1
    have hle : dot2 (W.e j) (p - W.pt (j + 1)) ≤ 0 := by
      rw [he]; simp only [dot2, p2_sub_zero, p2_sub_one] at h2 ⊢; linarith
    have := lt_of_le_of_ne hle hne
    rw [W.dot_sub] at this
    unfold wid
    linarith
  have hmin : ∀ l, W.ht j p ≤ W.ht l p := fun l => by
    rw [W.ht_eq_of_dir hd]; exact hj0' l
  have hw := W.wid_pos j
  have hcp : 0 < W.left j p := by
    have u1 := (hσ j j).2
    have u2 := (hσ j (j + 1)).2
    rw [W.left_eq]
    have a1 := mul_lt_mul_of_pos_right u1 (sub_pos.mpr haj1)
    have a2 := mul_lt_mul_of_pos_right u2 haj0
    linarith only [a1, a2]
  set nv : P2 := !₂[-(W.e j) 1, (W.e j) 0] with hnv
  have heu := W.e_unit j
  have hnv_along : ∀ τ : ℝ, W.along j (p + (-τ) • nv) = W.along j p := by
    intro τ
    simp only [along, dot2, hnv, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hnv_ht : ∀ (l : ZMod m) (τ : ℝ), W.ht l (p + (-τ) • nv) =
      W.ht l p - τ * ((W.e l) 0 * (W.e j) 0 + (W.e l) 1 * (W.e j) 1) := by
    intro l τ
    simp only [ht, det2, hnv, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hhj : ∀ τ : ℝ, W.ht j (p + (-τ) • nv) = W.ht j p - τ := by
    intro τ
    rw [hnv_ht]
    linear_combination (-τ) * heu
  have hleft : ∀ τ : ℝ, W.left j (p + (-τ) • nv) = W.left j p - τ * W.wid j := by
    intro τ
    rw [W.left_eq, W.left_eq, hnv_along, hhj]
    ring
  set τ0 := W.left j p / W.wid j with hτ0
  have hτpos : 0 < τ0 := div_pos hcp hw
  have hτw : τ0 * W.wid j = W.left j p := div_mul_cancel₀ _ hw.ne'
  set zs := p + (-τ0) • nv with hzs
  set s := W.along j p / W.wid j with hs
  have hs0 : 0 < s := div_pos haj0 hw
  have hs1 : s < 1 := by rw [hs, div_lt_one hw]; exact haj1
  have hzs' : zs = (1 - s) • W.pt j + s • W.pt (j + 1) := by
    have h0 : W.left j zs = 0 := by rw [hzs, hleft, hτw, sub_self]
    have h := W.eq_comb_of_left_zero j h0
    rwa [hzs, hnv_along, ← hzs] at h
  have hv' : 0 < det2 (W.pt (j + 1) - W.pt j) nv := by
    have : det2 (W.pt (j + 1) - W.pt j) nv = W.wid j := by
      simp only [wid, along, det2, dot2, hnv, p2_sub_zero, p2_sub_one, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [this]; exact hw
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < τ0 := nhdsWithin_le_nhds (eventually_lt_nhds hτpos)
  obtain ⟨δ, ⟨hS1, -⟩, hδτ, hδ⟩ := ((W.S_left hV hL j hs0 hs1 hv').and
    (hsmall.and self_mem_nhdsWithin)).exists
  have hδ' : (0 : ℝ) < δ := hδ
  have hend : zs + δ • nv = p + (-(τ0 - δ)) • nv := by
    rw [hzs, add_assoc, ← add_smul]; congr 2; ring
  rw [← hzs', hend] at hS1
  rw [← hS1]
  refine windSum_convex W.balanced (convex_segment p (p + (-(τ0 - δ)) • nv)) ?_
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  have hz : a • p + b • (p + (-(τ0 - δ)) • nv) = p + (-(b * (τ0 - δ))) • nv := by
    rw [show a = 1 - b by linarith]; module
  rw [hz]
  set τ := b * (τ0 - δ) with hτ
  have hτ0' : 0 ≤ τ := mul_nonneg hb (by linarith)
  have hτlt : τ < τ0 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (by linarith) (by linarith)) (by linarith)
  refine W.off_links fun l => W.above_free j (by rwa [hnv_along]) (by rwa [hnv_along]) ?_ ?_ l
  · rw [hleft, ← hτw, ← sub_mul]
    exact mul_pos (sub_pos.mpr hτlt) hw
  · intro l'
    rw [hhj, hnv_ht]
    have h1 := hmin l'
    have h2 := W.e_unit l'
    have h3 : (W.e l') 0 * (W.e j) 0 + (W.e l') 1 * (W.e j) 1 ≤ 1 := by
      nlinarith only [h2, heu, sq_nonneg ((W.e l') 0 - (W.e j) 0),
        sq_nonneg ((W.e l') 1 - (W.e j) 1)]
    have h4 := mul_le_mul_of_nonneg_left h3 hτ0'
    linarith
end Walls
namespace Walls
variable {m : ℕ} [NeZero m] (W : Walls m)
noncomputable def len (j : ZMod m) : ℝ := dist (W.pt j) (W.pt (j + 1))
noncomputable def incl (j : ZMod m) : ℝ := Real.arcsin ((W.u (j + 1) - W.u j) / W.len j)
noncomputable def bend (j : ZMod m) : ℝ :=
  Real.pi - W.turn j * (Real.pi / 3) + W.incl j - W.incl (j + 1)
include W in
lemma one_le_len (j : ZMod m) : 1 ≤ W.len j := W.pt_sep (W.one_ne j).symm
lemma incl_ratio (j : ZMod m) : |(W.u (j + 1) - W.u j) / W.len j| < 1 / 2 := by
  have h := W.one_le_len j
  rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos h), div_lt_iff₀ (lt_of_lt_of_le one_pos h)]
  have : |W.u (j + 1) - W.u j| < 1 / 2 := by
    rw [abs_lt]
    constructor <;> linarith [W.u_nonneg j, W.u_lt j, W.u_nonneg (j + 1), W.u_lt (j + 1)]
  linarith
lemma abs_incl (j : ZMod m) : -(Real.pi / 6) < W.incl j ∧ W.incl j < Real.pi / 6 := by
  have h := abs_lt.mp (W.incl_ratio j)
  have h1 : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  have h2 : Real.arcsin (-(1 / 2)) = -(Real.pi / 6) := by rw [Real.arcsin_neg, h1]
  unfold incl
  refine ⟨h2 ▸ Real.arcsin_lt_arcsin (by norm_num) h.1 (by linarith),
    h1 ▸ Real.arcsin_lt_arcsin (by linarith) h.2 (by norm_num)⟩
lemma link_vec (j : ZMod m) :
    (W.pt (j + 1) - W.pt j) 0 =
        W.len j * (Real.cos (W.incl j) * (W.e j) 0 - Real.sin (W.incl j) * (W.e j) 1) ∧
      (W.pt (j + 1) - W.pt j) 1 =
        W.len j * (Real.sin (W.incl j) * (W.e j) 0 + Real.cos (W.incl j) * (W.e j) 1) := by
  have hd : 0 < W.len j := lt_of_lt_of_le one_pos (W.one_le_len j)
  have h := abs_lt.mp (W.incl_ratio j)
  set D := W.u (j + 1) - W.u j with hD
  have hsin : Real.sin (W.incl j) = D / W.len j :=
    Real.sin_arcsin (by rw [← hD]; linarith) (by rw [← hD]; linarith)
  have hdet : det2 (W.e j) (W.pt (j + 1) - W.pt j) = D := by
    rw [W.det_sub, W.ht_pt, W.ht_pt_succ]
  have hdot : dot2 (W.e j) (W.pt (j + 1) - W.pt j) = W.wid j := by
    rw [W.dot_sub, W.along_pt, sub_zero]; rfl
  have hsq : W.len j ^ 2 = W.wid j ^ 2 + D ^ 2 := by
    unfold len
    rw [dist_comm, W.norm_split j, hdot, hdet]
  have hcos : Real.cos (W.incl j) = W.wid j / W.len j := by
    unfold incl
    rw [Real.cos_arcsin, ← hD,
      show 1 - (D / W.len j) ^ 2 = (W.wid j / W.len j) ^ 2 by
        field_simp
        linear_combination hsq]
    exact Real.sqrt_sq (div_nonneg (W.wid_pos j).le hd.le)
  have he := W.e_unit j
  rw [hcos, hsin]
  have hd' := hd.ne'
  simp only [det2, dot2] at hdet hdot
  constructor
  · field_simp
    linear_combination (W.e j) 0 * hdot - (W.e j) 1 * hdet -
      (W.pt (j + 1) - W.pt j) 0 * he
  · field_simp
    linear_combination (W.e j) 1 * hdot + (W.e j) 0 * hdet -
      (W.pt (j + 1) - W.pt j) 1 * he
lemma bend_det_dot (j : ZMod m) :
    det2 (W.pt (j + 1 + 1) - W.pt (j + 1)) (W.pt j - W.pt (j + 1)) =
        W.len (j + 1) * W.len j * Real.sin (W.bend j) ∧
      dot2 (W.pt (j + 1 + 1) - W.pt (j + 1)) (W.pt j - W.pt (j + 1)) =
        W.len (j + 1) * W.len j * Real.cos (W.bend j) := by
  have h1 := W.link_vec j
  have h2 := W.link_vec (j + 1)
  have hr := W.e_rot j
  have he := W.e_unit j
  set τ := (W.turn j : ℝ) * (Real.pi / 3) with hτ
  have hb : W.bend j = Real.pi - ((τ + W.incl (j + 1)) - W.incl j) := by
    unfold bend; rw [← hτ]; ring
  have hback : (W.pt j - W.pt (j + 1)) 0 = -(W.pt (j + 1) - W.pt j) 0 ∧
      (W.pt j - W.pt (j + 1)) 1 = -(W.pt (j + 1) - W.pt j) 1 := by
    simp
  rw [hb, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_sub, Real.cos_sub, Real.sin_add, Real.cos_add]
  unfold det2 dot2
  rw [h2.1, h2.2, hback.1, hback.2, h1.1, h1.2, hr.1, hr.2]
  constructor
  · linear_combination (W.len (j + 1) * W.len j *
      ((Real.sin τ * Real.cos (W.incl (j + 1)) + Real.cos τ * Real.sin (W.incl (j + 1))) *
          Real.cos (W.incl j) -
        (Real.cos τ * Real.cos (W.incl (j + 1)) - Real.sin τ * Real.sin (W.incl (j + 1))) *
          Real.sin (W.incl j))) * he
  · linear_combination (-(W.len (j + 1) * W.len j *
      ((Real.cos τ * Real.cos (W.incl (j + 1)) - Real.sin τ * Real.sin (W.incl (j + 1))) *
          Real.cos (W.incl j) +
        (Real.sin τ * Real.cos (W.incl (j + 1)) + Real.cos τ * Real.sin (W.incl (j + 1))) *
          Real.sin (W.incl j)))) * he
lemma bend_range (j : ZMod m) : 0 < W.bend j ∧ W.bend j < 2 * Real.pi ∧
    (W.turn j ≠ 0 → W.bend j < Real.pi) := by
  have h1 := W.abs_incl j
  have h2 := W.abs_incl (j + 1)
  have h3 : (W.turn j : ℝ) ≤ 2 := by exact_mod_cast W.turn_le j
  have h4 : (0 : ℝ) ≤ W.turn j := Nat.cast_nonneg _
  have hpi := Real.pi_pos
  have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ Real.pi / 3 by positivity)
  have h6 := mul_nonneg h4 (show 0 ≤ Real.pi / 3 by positivity)
  unfold bend
  refine ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1], fun h => ?_⟩
  have h7 : (1 : ℝ) ≤ W.turn j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have h8 := mul_le_mul_of_nonneg_right h7 (show 0 ≤ Real.pi / 3 by positivity)
  linarith [h1.2, h2.1]
lemma sum_bend : ∑ j, W.bend j = m * Real.pi - 2 * Real.pi := by
  have h1 : ∑ j : ZMod m, W.incl (j + 1) = ∑ j, W.incl j :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) W.incl
  have h2 : ∑ j : ZMod m, (W.turn j : ℝ) = 6 := by exact_mod_cast W.turn_sum
  unfold bend
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1,
    ← Finset.sum_mul, h2, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring
lemma noncollinear : ∃ i j k, det2 (W.q j - W.q i) (W.q k - W.q i) ≠ 0 := by
  obtain ⟨j, hj⟩ := W.exists_turn 0
  set l : ZMod m := 0 + (j : ZMod m)
  refine ⟨W.c (l + 1), W.c (l + 1 + 1), W.c l, ?_⟩
  change det2 (W.pt (l + 1 + 1) - W.pt (l + 1)) (W.pt l - W.pt (l + 1)) ≠ 0
  rw [(W.bend_det_dot l).1]
  have h := W.bend_range l
  have h1 := lt_of_lt_of_le one_pos (W.one_le_len l)
  have h2 := lt_of_lt_of_le one_pos (W.one_le_len (l + 1))
  exact (mul_pos (mul_pos h2 h1) (Real.sin_pos_of_pos_of_lt_pi h.1 (h.2.2 hj))).ne'
lemma fan_value (j : ZMod m) :
    angleDeg (W.pt (j + 1 + 1)) (W.pt j) (W.pt (j + 1)) +
      (if det2 (W.pt (j + 1 + 1) - W.pt (j + 1)) (W.pt j - W.pt (j + 1)) < 0 then
        360 - 2 * angleDeg (W.pt (j + 1 + 1)) (W.pt j) (W.pt (j + 1)) else 0) =
      W.bend j * 180 / Real.pi := by
  have hpi := Real.pi_pos
  have h1 := lt_of_lt_of_le one_pos (W.one_le_len j)
  have h2 := lt_of_lt_of_le one_pos (W.one_le_len (j + 1))
  have h := W.bend_range j
  have hd := W.bend_det_dot j
  have hcos : cosAngle (W.pt (j + 1 + 1)) (W.pt j) (W.pt (j + 1)) = Real.cos (W.bend j) := by
    unfold cosAngle
    rw [hd.2, dist_comm (W.pt (j + 1 + 1))]
    change W.len (j + 1) * W.len j * Real.cos (W.bend j) / (W.len (j + 1) * W.len j) = _
    exact mul_div_cancel_left₀ _ (mul_pos h2 h1).ne'
  rw [hd.1]
  unfold angleDeg radToDeg
  rw [hcos]
  rcases le_or_gt (W.bend j) Real.pi with hle | hgt
  · rw [Real.arccos_cos h.1.le hle, if_neg, add_zero]
    exact not_lt.mpr (mul_nonneg (mul_pos h2 h1).le
      (Real.sin_nonneg_of_nonneg_of_le_pi h.1.le hle))
  · have ha : Real.arccos (Real.cos (W.bend j)) = 2 * Real.pi - W.bend j := by
      rw [← Real.cos_two_pi_sub, Real.arccos_cos (by linarith [h.2.1]) (by linarith)]
    have hsin : Real.sin (W.bend j) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (show 0 < W.bend j - Real.pi by linarith)
        (by linarith [h.2.1])
      rw [Real.sin_sub_pi] at this
      linarith
    rw [ha, if_pos (mul_neg_of_pos_of_neg (mul_pos h2 h1) hsin)]
    field_simp
    ring
lemma link_circle (j : ZMod m) :
    ∃ O : P2, normSq2 (W.pt j - O) = 1 ∧ normSq2 (W.pt (j + 1) - O) = 1 ∧
      ∀ x : Fin W.n, x ≠ W.c j → x ≠ W.c (j + 1) → 1 < normSq2 (W.q x - O) := by
  set Φ : P2 → P2 := fun z => !₂[dot2 (W.e j) (z - W.o j), det2 (W.e j) (z - W.o j)] with hΦ
  have he := W.e_unit j
  have hdist : ∀ a b : P2, dist (Φ a) (Φ b) = dist a b := by
    intro a b
    have h : dist (Φ a) (Φ b) ^ 2 = dist a b ^ 2 := by
      rw [← normSq2_sub_eq_dist_sq, ← normSq2_sub_eq_dist_sq]
      simp only [hΦ, normSq2, dot2, det2, p2_sub_zero, p2_sub_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) * he
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h
  have h0 : ∀ z, (Φ z) 0 = W.along j z + dot2 (W.e j) (W.pt j - W.o j) := by
    intro z
    simp only [hΦ, along, dot2, p2_sub_zero, p2_sub_one, Matrix.cons_val_zero]
    ring
  have h1 : ∀ z, (Φ z) 1 = W.ht j z := fun z => rfl
  have hA : (Φ (W.pt j)) 1 = W.u j := by rw [h1, W.ht_pt]
  have hB : (Φ (W.pt (j + 1))) 1 = W.u (j + 1) := by rw [h1, W.ht_pt_succ]
  obtain ⟨O, hOA, hOB, hO⟩ := lower_unit_circle_empty (A := Φ (W.pt j)) (B := Φ (W.pt (j + 1)))
    (by rw [h0, h0, W.along_pt]; change _ < W.wid j + _; linarith [W.wid_pos j])
    (hA ▸ W.u_nonneg j) (hA ▸ W.u_lt j) (hB ▸ W.u_nonneg (j + 1)) (hB ▸ W.u_lt (j + 1))
    (by rw [hdist]; exact W.one_le_len j) (by rw [hdist]; exact W.link_lt j)
  set O' : P2 := W.o j + !₂[(W.e j) 0 * O 0 - (W.e j) 1 * O 1,
    (W.e j) 1 * O 0 + (W.e j) 0 * O 1] with hO'
  have hn : ∀ z, normSq2 (z - O') = normSq2 (Φ z - O) := by
    intro z
    simp only [hΦ, hO', normSq2, dot2, det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (-((z 0 - W.o j 0) ^ 2 + (z 1 - W.o j 1) ^ 2 - O 0 ^ 2 - O 1 ^ 2)) * he
  refine ⟨O', by rw [hn]; exact hOA, by rw [hn]; exact hOB, fun x hx hx' => ?_⟩
  rw [hn]
  refine hO (Φ (W.q x)) (by rw [h1]; exact W.q_side j x)
    (by rw [hdist]; exact W.hq_sep _ _ hx) (by rw [hdist]; exact W.hq_sep _ _ hx') ?_
  have hdet : det2 (Φ (W.pt (j + 1)) - Φ (W.pt j)) (Φ (W.q x) - Φ (W.pt j)) =
      W.left j (W.q x) := by
    simp only [hΦ, left, det2, dot2, p2_sub_zero, p2_sub_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination ((W.pt (j + 1) 0 - W.pt j 0) * (W.q x 1 - W.pt j 1) -
      (W.pt (j + 1) 1 - W.pt j 1) * (W.q x 0 - W.pt j 0)) * he
  rw [h0, h0, h0, W.along_pt, hdet]
  rcases W.link_side j x hx hx' with h | h | h
  · left
    change W.along j (W.q x) ≤ 0 at h
    linarith
  · right; left
    change 0 ≤ dot2 (W.e j) (W.q x - W.pt (j + 1)) at h
    rw [W.dot_sub] at h
    change W.wid j + _ ≤ _
    unfold wid
    linarith
  · exact Or.inr (Or.inr h)
end Walls
lemma cover_hull {n : ℕ} {q : Fin n → P2} (hq : Function.Injective q)
    {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)} (hV : IsValidTri q B F) (hne : F.Nonempty)
    (hB : ∀ e ∈ B, e.1 ≠ e.2 ∧ ∀ x, 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1))
    (hemp : ∀ t ∈ F, EmptyDisk q t) {p : P2}
    (hp : ∀ e ∈ B, 0 ≤ det2 (q e.2 - q e.1) (p - q e.1)) : ∃ t ∈ F, p ∈ closedTri q t := by
  obtain ⟨t0, ht0⟩ := hne
  set a := q t0.1
  set b := q t0.2.1
  set c := q t0.2.2
  have hpos : 0 < det2 (b - a) (c - a) := hV.orient t0 ht0
  set p0 : P2 := (1 / 3 : ℝ) • (a + b + c) with hp0
  have hopen : openTriPt a b c p0 := by
    have h : ∀ u v : P2, det2 (v - u) (p0 - u) =
        (1 / 3) * (det2 (v - u) (a - u) + det2 (v - u) (b - u) + det2 (v - u) (c - u)) := by
      intro u v
      simp only [hp0, det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
        smul_eq_mul]
      ring
    refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;> simp only [det2, p2_sub_zero, p2_sub_one] at hpos ⊢ <;>
      linarith
  set Ω : Set P2 := {z | ∀ e ∈ B, 0 < det2 (q e.2 - q e.1) (z - q e.1)} with hΩ
  have hcomb : ∀ (u v x y : P2) (s : ℝ), det2 (v - u) ((1 - s) • x + s • y - u) =
      (1 - s) * det2 (v - u) (x - u) + s * det2 (v - u) (y - u) := by
    intro u v x y s
    simp only [det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hp0Ω : p0 ∈ Ω := by
    intro e he
    have h : det2 (q e.2 - q e.1) (p0 - q e.1) = (1 / 3) *
        (det2 (q e.2 - q e.1) (a - q e.1) + det2 (q e.2 - q e.1) (b - q e.1) +
          det2 (q e.2 - q e.1) (c - q e.1)) := by
      simp only [hp0, det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
        smul_eq_mul]
      ring
    have ha : 0 ≤ det2 (q e.2 - q e.1) (a - q e.1) := (hB e he).2 _
    have hb : 0 ≤ det2 (q e.2 - q e.1) (b - q e.1) := (hB e he).2 _
    have hc : 0 ≤ det2 (q e.2 - q e.1) (c - q e.1) := (hB e he).2 _
    rw [h]
    refine mul_pos (by norm_num) (lt_of_le_of_ne (by linarith) fun h0 => ?_)
    have a0 : det2 (q e.2 - q e.1) (a - q e.1) = 0 := by linarith
    have b0 : det2 (q e.2 - q e.1) (b - q e.1) = 0 := by linarith
    have c0 : det2 (q e.2 - q e.1) (c - q e.1) = 0 := by linarith
    have hw : q e.2 - q e.1 ≠ 0 := fun h => (hB e he).1 (hq (sub_eq_zero.mp h).symm)
    apply hw
    have k0 : det2 (b - a) (c - a) * (q e.2 - q e.1) 0 = 0 := by
      have : det2 (b - a) (c - a) * (q e.2 - q e.1) 0 =
          (det2 (q e.2 - q e.1) (c - q e.1) - det2 (q e.2 - q e.1) (a - q e.1)) * (b - a) 0 -
          (det2 (q e.2 - q e.1) (b - q e.1) - det2 (q e.2 - q e.1) (a - q e.1)) * (c - a) 0 := by
        simp only [det2, p2_sub_zero, p2_sub_one]; ring
      rw [this, a0, b0, c0]; ring
    have k1 : det2 (b - a) (c - a) * (q e.2 - q e.1) 1 = 0 := by
      have : det2 (b - a) (c - a) * (q e.2 - q e.1) 1 =
          (det2 (q e.2 - q e.1) (c - q e.1) - det2 (q e.2 - q e.1) (a - q e.1)) * (b - a) 1 -
          (det2 (q e.2 - q e.1) (b - q e.1) - det2 (q e.2 - q e.1) (a - q e.1)) * (c - a) 1 := by
        simp only [det2, p2_sub_zero, p2_sub_one]; ring
      rw [this, a0, b0, c0]; ring
    exact p2_ext (by simpa using (mul_eq_zero.mp k0).resolve_left hpos.ne')
      (by simpa using (mul_eq_zero.mp k1).resolve_left hpos.ne')
  have hconv : Convex ℝ Ω := by
    intro x hx y hy r s hr hs hrs e he
    have hr' : r = 1 - s := by linarith
    rw [hr', hcomb]
    rcases hs.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hx e he).le)
        (mul_pos h (hy e he))
    · rw [← h]; simpa using hx e he
  have hoffB : ∀ z ∈ Ω, ∀ e ∈ B, ¬ onSeg (q e.1) (q e.2) z := fun z hz e he h =>
    (hz e he).ne' (det2_eq_zero_of_onSeg h)
  have hclosed : IsClosed (⋃ t ∈ F, closedTri q t) :=
    F.finite_toSet.isClosed_biUnion fun t _ => isClosed_closedTri q t
  have hsub : Ω ⊆ ⋃ t ∈ F, closedTri q t := by
    intro z hz
    rw [Set.mem_iUnion₂]
    by_cases hon : ∃ t ∈ F, ∃ e ∈ triEdges t, onSeg (q e.1) (q e.2) z
    · obtain ⟨t, ht, f, hf, s, hs0, hs1, h⟩ := hon
      refine ⟨t, ht, ?_⟩
      have hv : ∀ v : Fin n, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 → q v ∈ closedTri q t := by
        have ho := hV.orient t ht
        rintro v (rfl | rfl | rfl) <;> refine ⟨?_, ?_, ?_⟩ <;>
          simp only [det2, p2_sub_zero, p2_sub_one] at ho ⊢ <;> linarith
      have hf12 : (f.1 = t.1 ∨ f.1 = t.2.1 ∨ f.1 = t.2.2) ∧
          (f.2 = t.1 ∨ f.2 = t.2.1 ∨ f.2 = t.2.2) := by
        simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl <;> simp
      have e1 := hv _ hf12.1
      have e2 := hv _ hf12.2
      have hc : ∀ u v : P2, 0 ≤ det2 (v - u) (q f.1 - u) → 0 ≤ det2 (v - u) (q f.2 - u) →
          0 ≤ det2 (v - u) (z - u) := by
        intro u v h1 h2
        rw [h, hcomb]
        exact add_nonneg (mul_nonneg (by linarith) h1) (mul_nonneg hs0 h2)
      exact ⟨hc _ _ e1.1 e2.1, hc _ _ e1.2.1 e2.2.1, hc _ _ e1.2.2 e2.2.2⟩
    · push Not at hon
      have h0 : windSum q B p0 = 1 := by
        have hoff0 : ∀ t ∈ F, ∀ e ∈ triEdges t, ¬ onSeg (q e.1) (q e.2) p0 := fun t ht e he =>
          open_off_edges hq hV hemp ht0 ht he hopen
        exact (validTri_tiles_interior hV hoff0).2.mp ⟨t0, ht0, hopen⟩
      have h1 : windSum q B z = 1 := by
        rw [← h0]
        exact windSum_convex (validTri_balanced hV) hconv hoffB hz hp0Ω
      obtain ⟨t, ht, ho⟩ := (validTri_tiles_interior hV hon).2.mpr h1
      exact ⟨t, ht, ho.1.le, ho.2.1.le, ho.2.2.le⟩
  have hlim : Tendsto (fun s : ℝ => (1 - s) • p + s • p0) (𝓝[>] 0) (𝓝 p) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hc : Continuous fun s : ℝ => (1 - s) • p + s • p0 := by fun_prop
    simpa using hc.tendsto 0
  have hmem : p ∈ ⋃ t ∈ F, closedTri q t := by
    refine hclosed.mem_of_tendsto hlim ?_
    have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 := nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
    filter_upwards [h1, self_mem_nhdsWithin] with s hs1 hs0
    have hs0' : (0 : ℝ) < s := hs0
    refine hsub fun e he => ?_
    rw [hcomb]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hp e he))
      (mul_pos hs0' (hp0Ω e he))
  simpa only [Set.mem_iUnion₂, exists_prop] using hmem
namespace Walls
variable {m : ℕ} [NeZero m] (W : Walls m)
lemma links_in {B : Finset (Fin W.n × Fin W.n)} {F : Finset (Tri W.n)}
    (hV : IsValidTri W.q B F) (hne : F.Nonempty)
    (hB : ∀ e ∈ B, e.1 ≠ e.2 ∧ ∀ x, 0 ≤ det2 (W.q e.2 - W.q e.1) (W.q x - W.q e.1))
    (hemp : ∀ t ∈ F, EmptyDisk W.q t) : W.LinksIn F := by
  intro j
  have hmid : ∀ e ∈ B, 0 ≤ det2 (W.q e.2 - W.q e.1)
      ((1 / 2 : ℝ) • (W.pt j + W.pt (j + 1)) - W.q e.1) := by
    intro e he
    have h : det2 (W.q e.2 - W.q e.1) ((1 / 2 : ℝ) • (W.pt j + W.pt (j + 1)) - W.q e.1) =
        (1 / 2) * (det2 (W.q e.2 - W.q e.1) (W.pt j - W.q e.1) +
          det2 (W.q e.2 - W.q e.1) (W.pt (j + 1) - W.q e.1)) := by
      simp only [det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
        smul_eq_mul]
      ring
    have h1 : 0 ≤ det2 (W.q e.2 - W.q e.1) (W.pt j - W.q e.1) := (hB e he).2 _
    have h2 : 0 ≤ det2 (W.q e.2 - W.q e.1) (W.pt (j + 1) - W.q e.1) := (hB e he).2 _
    rw [h]; linarith
  obtain ⟨t, ht, hm⟩ := cover_hull W.q_inj hV hne hB hemp hmid
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hM⟩ :=
    closedTri_bary (hV.orient t ht) hm.1 hm.2.1 hm.2.2
  obtain ⟨O, hOi, hOj, hO⟩ := W.link_circle j
  have hij : W.c j ≠ W.c (j + 1) := fun h => W.one_ne j (W.c_inj h).symm
  obtain ⟨hi, hj⟩ := gabriel_edge_in_delaunay hij (fun h => hij (W.q_inj h)) (hV.orient t ht)
    (emptyDisk_lift (hemp t ht)) hOi hOj hO hα hβ hγ hsum hM
  refine ⟨t, ht, ?_⟩
  simp only [triEdges, Finset.mem_insert, Finset.mem_singleton]
  rcases hi with h | h | h <;> rcases hj with h' | h' | h' <;> rw [h, h'] at hij ⊢ <;>
    first
    | exact absurd rfl hij
    | simp
lemma link_face {B : Finset (Fin W.n × Fin W.n)} {F : Finset (Tri W.n)}
    (hV : IsValidTri W.q B F)
    (hB : ∀ e ∈ B, e.1 ≠ e.2 ∧ ∀ x, 0 ≤ det2 (W.q e.2 - W.q e.1) (W.q x - W.q e.1))
    (hL : W.LinksIn F) (j : ZMod m) : ∃ t ∈ F, (W.c j, W.c (j + 1)) ∈ triEdges t := by
  have hex : ∀ e : Fin W.n × Fin W.n, 0 < (F.filter fun t => e ∈ triEdges t).card →
      ∃ t ∈ F, e ∈ triEdges t := by
    intro e h
    obtain ⟨t, ht⟩ := Finset.card_pos.mp h
    exact ⟨t, (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩
  by_cases h1 : (W.c j, W.c (j + 1)) ∈ B
  · exact hex _ (by rw [(hV.edge_bdry _ h1).1]; exact one_pos)
  by_cases h2 : (W.c (j + 1), W.c j) ∈ B
  swap
  · obtain ⟨t, ht, h | h⟩ := hL j
    · exact ⟨t, ht, h⟩
    refine hex _ ?_
    rw [hV.edge_int (W.c j, W.c (j + 1)) h1 h2]
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩⟩
  exfalso
  set v : P2 := !₂[-(W.pt (j + 1) - W.pt j) 1, (W.pt (j + 1) - W.pt j) 0] with hv
  have hv' : 0 < det2 (W.pt (j + 1) - W.pt j) v := by
    have : det2 (W.pt (j + 1) - W.pt j) v = normSq2 (W.pt (j + 1) - W.pt j) := by
      simp only [det2, normSq2, hv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [this, normSq2_sub_eq_dist_sq]
    exact pow_pos (lt_of_lt_of_le one_pos (W.pt_sep (W.one_ne j))) 2
  obtain ⟨δ, ⟨hS, -⟩, hδ⟩ := ((W.S_left hV hL j (s := 1 / 2) (by norm_num) (by norm_num)
    hv').and self_mem_nhdsWithin).exists
  have hδ' : (0 : ℝ) < δ := hδ
  have h0 : W.S (((1 - (1 / 2 : ℝ)) • W.pt j + (1 / 2 : ℝ) • W.pt (j + 1)) + δ • v) = 0 := by
    refine windSum_outside W.balanced (v := W.pt j - W.pt (j + 1)) (o := W.pt (j + 1)) ?_
      (hB _ h2).2 ?_
    · intro h
      have := W.pt_sep (W.one_ne j).symm
      rw [sub_eq_zero.mp h, dist_self] at this
      linarith
    · have : det2 (W.pt j - W.pt (j + 1))
          (((1 - (1 / 2 : ℝ)) • W.pt j + (1 / 2 : ℝ) • W.pt (j + 1)) + δ • v - W.pt (j + 1)) =
          -(δ * det2 (W.pt (j + 1) - W.pt j) v) := by
        simp only [det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
          smul_eq_mul]
        ring
      rw [this]
      exact neg_neg_of_pos (mul_pos hδ' hv')
  omega
noncomputable def faceWind (t : Tri W.n) : ℤ :=
  W.S ((1 / 3 : ℝ) • (W.q t.1 + W.q t.2.1 + W.q t.2.2))
noncomputable def inner (F : Finset (Tri W.n)) : Finset (Tri W.n) :=
  F.filter fun t => W.faceWind t = 1
variable {B : Finset (Fin W.n × Fin W.n)} {F : Finset (Tri W.n)}
lemma S_open (hV : IsValidTri W.q B F) (hemp : ∀ t ∈ F, EmptyDisk W.q t) (hL : W.LinksIn F)
    {t : Tri W.n} (ht : t ∈ F) {p : P2} (hp : openTriPt (W.q t.1) (W.q t.2.1) (W.q t.2.2) p) :
    W.S p = W.faceWind t := by
  set a := W.q t.1
  set b := W.q t.2.1
  set c := W.q t.2.2
  have hpos : 0 < det2 (b - a) (c - a) := hV.orient t ht
  have hcen : openTriPt a b c ((1 / 3 : ℝ) • (a + b + c)) := by
    have h : ∀ u v : P2, det2 (v - u) ((1 / 3 : ℝ) • (a + b + c) - u) =
        (1 / 3) * (det2 (v - u) (a - u) + det2 (v - u) (b - u) + det2 (v - u) (c - u)) := by
      intro u v
      simp only [det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
        smul_eq_mul]
      ring
    refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;> simp only [det2, p2_sub_zero, p2_sub_one] at hpos ⊢ <;>
      linarith
  have hconv : Convex ℝ {z : P2 | openTriPt a b c z} := by
    intro x hx y hy r s hr hs hrs
    have hr' : r = 1 - s := by linarith
    have hcomb : ∀ u v : P2, det2 (v - u) (r • x + s • y - u) =
        (1 - s) * det2 (v - u) (x - u) + s * det2 (v - u) (y - u) := by
      intro u v
      rw [hr']
      simp only [det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
        smul_eq_mul]
      ring
    have key : ∀ X Y : ℝ, 0 < X → 0 < Y → 0 < (1 - s) * X + s * Y := by
      intro X Y hX hY
      rcases hs.lt_or_eq with h | h
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hX.le) (mul_pos h hY)
      · rw [← h]; simpa using hX
    refine ⟨?_, ?_, ?_⟩ <;> rw [hcomb]
    · exact key _ _ hx.1 hy.1
    · exact key _ _ hx.2.1 hy.2.1
    · exact key _ _ hx.2.2 hy.2.2
  refine windSum_convex W.balanced hconv (fun z hz => W.off_links fun l => ?_) hp hcen
  obtain ⟨t', ht', h | h⟩ := hL l
  · exact open_off_edges W.q_inj hV hemp ht ht' h hz
  · rw [onSeg_symm]
    exact open_off_edges W.q_inj hV hemp ht ht' h hz
lemma faceWind_edge (hV : IsValidTri W.q B F) (hemp : ∀ t ∈ F, EmptyDisk W.q t)
    (hL : W.LinksIn F) {t : Tri W.n} (ht : t ∈ F) {f : Fin W.n × Fin W.n} (hf : f ∈ triEdges t)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {v : P2} (hv : 0 < det2 (W.q f.2 - W.q f.1) v) {k : ℤ}
    (hk : ∀ᶠ δ in 𝓝[>] (0 : ℝ), W.S (((1 - s) • W.q f.1 + s • W.q f.2) + δ • v) = k) :
    W.faceWind t = k := by
  obtain ⟨δ, h1, h2⟩ := ((eventually_open_of_edge (hV.orient t ht) hf hs0 hs1 hv).and hk).exists
  rw [← h2, W.S_open hV hemp hL ht h1]
lemma inner_free {F : Finset (Tri W.n)} {B : Finset (Fin W.n × Fin W.n)}
    (hV : IsValidTri W.q B F) (hemp : ∀ t ∈ F, EmptyDisk W.q t) {t : Tri W.n} (ht : t ∈ F)
    {f : Fin W.n × Fin W.n} (hf : f ∈ triEdges t) (v : Fin W.n) (r : ℝ) (hr0 : 0 < r)
    (hr1 : r < 1) : W.q v ≠ (1 - r) • W.q f.1 + r • W.q f.2 := by
  intro hv
  have hpos := hV.orient t ht
  have hf12 : f.1 ≠ f.2 := by
    obtain ⟨a, b, c⟩ := tri_distinct_of_det2_pos hpos
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    exacts [a, b, c.symm]
  set A := W.q f.1 with hA
  set B' := W.q f.2 with hB'
  have hAB : A ≠ B' := fun h => hf12 (W.q_inj h)
  have hmem : W.q v ∈ closedTri W.q t := by
    have key : ∀ (u u' : P2), 0 ≤ det2 (u' - u) (A - u) → 0 ≤ det2 (u' - u) (B' - u) →
        0 ≤ det2 (u' - u) (W.q v - u) := by
      intro u u' h1 h2
      have : det2 (u' - u) (W.q v - u) =
          (1 - r) * det2 (u' - u) (A - u) + r * det2 (u' - u) (B' - u) := by
        rw [hv]
        simp only [det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
          smul_eq_mul]
        ring
      rw [this]
      exact add_nonneg (mul_nonneg (by linarith) h1) (mul_nonneg hr0.le h2)
    have hc : ∀ w : Fin W.n, w = t.1 ∨ w = t.2.1 ∨ w = t.2.2 → W.q w ∈ closedTri W.q t := by
      rintro w (rfl | rfl | rfl) <;> refine ⟨?_, ?_, ?_⟩ <;>
        simp only [det2, p2_sub_zero, p2_sub_one] at hpos ⊢ <;> linarith
    have h12 : (f.1 = t.1 ∨ f.1 = t.2.1 ∨ f.1 = t.2.2) ∧
        (f.2 = t.1 ∨ f.2 = t.2.1 ∨ f.2 = t.2.2) := by
      simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> simp
    have e1 := hc _ h12.1
    have e2 := hc _ h12.2
    exact ⟨key _ _ e1.1 e2.1, key _ _ e1.2.1 e2.2.1, key _ _ e1.2.2 e2.2.2⟩
  have hcol : det2 (B' - A) (W.q v - A) = 0 := by
    rw [hv]
    simp only [det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hv3 := mem_closedTri_vertex W.q_inj hpos (hemp t ht) hmem
  have hv12 : v = f.1 ∨ v = f.2 := by
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> rcases hv3 with rfl | rfl | rfl <;>
      first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | (refine absurd hcol (ne_of_gt ?_)
         simp only [hA, hB', det2, p2_sub_zero, p2_sub_one] at hpos ⊢
         linarith)
  have hne : B' - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  rcases hv12 with rfl | rfl
  · have : r • (B' - A) = 0 := by
      have e : r • (B' - A) = ((1 - r) • A + r • B') - A := by module
      rw [e, ← hv, sub_self]
    exact hne ((smul_eq_zero.mp this).resolve_left hr0.ne')
  · have : (1 - r) • (B' - A) = 0 := by
      have e : (1 - r) • (B' - A) = B' - ((1 - r) • A + r • B') := by module
      rw [e, ← hv, sub_self]
    exact hne ((smul_eq_zero.mp this).resolve_left (by linarith))
lemma span_edge {f : Fin W.n × Fin W.n} (hf12 : f.1 ≠ f.2) (l : ZMod m) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : (1 - 1 / 2 : ℝ) • W.q f.1 + (1 / 2 : ℝ) • W.q f.2 =
      (1 - s) • W.pt l + s • W.pt (l + 1))
    (hD : det2 (W.pt (l + 1) - W.pt l) (W.q f.2 - W.q f.1) = 0)
    (hinner : ∀ (v : Fin W.n) (r : ℝ), 0 < r → r < 1 →
      W.q v ≠ (1 - r) • W.q f.1 + r • W.q f.2) : f ∈ W.B ∨ f.swap ∈ W.B := by
  set A := W.q f.1 with hA
  set B' := W.q f.2 with hB'
  have hAB : A ≠ B' := fun h => hf12 (W.q_inj h)
  set d := B' - A with hd
  have hdd : normSq2 d ≠ 0 := by
    rw [hd, normSq2_sub_eq_dist_sq]
    exact pow_ne_zero 2 (dist_ne_zero.mpr hAB.symm)
  set μ := dot2 (W.pt (l + 1) - W.pt l) d / normSq2 d with hμ
  have hXY : W.pt (l + 1) - W.pt l = μ • d := by
    apply p2_ext <;> simp only [PiLp.smul_apply, smul_eq_mul, hμ] <;> field_simp <;>
      simp only [det2, dot2, normSq2, p2_sub_zero, p2_sub_one] at hD ⊢
    · linear_combination d 1 * hD
    · linear_combination -(d 0) * hD
  have hY : W.pt (l + 1) = W.pt l + μ • d := by rw [← hXY]; abel
  set lx := 1 / 2 - s * μ with hlx
  have hX : W.pt l = A + lx • d := by
    have h' : (1 - 1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B' = W.pt l + (s * μ) • d := by
      rw [h, hY]; module
    have e : A + lx • d = ((1 - 1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B') - (s * μ) • d := by
      rw [hlx, hd]; module
    rw [e, h']; abel
  have hY' : W.pt (l + 1) = A + (lx + μ) • d := by rw [hY, hX]; module
  have hdpos : 1 ≤ ‖d‖ := by
    rw [hd, ← dist_eq_norm, dist_comm]
    exact W.hq_sep _ _ hf12
  have hdist : ∀ a b : ℝ, dist (A + a • d) (A + b • d) = |a - b| * ‖d‖ := by
    intro a b
    rw [dist_eq_norm, show A + a • d - (A + b • d) = (a - b) • d by module, norm_smul,
      Real.norm_eq_abs]
  have hlen : |μ| * ‖d‖ < 2 := by
    have h1 := W.link_sq l
    rw [hX, hY', hdist, show lx - (lx + μ) = -μ by ring, abs_neg] at h1
    nlinarith only [h1, mul_nonneg (abs_nonneg μ) (norm_nonneg d)]
  have hout : ∀ (v : Fin W.n) (a : ℝ), W.q v = A + a • d → a ≤ 0 ∨ 1 ≤ a := by
    intro v a hv
    by_contra hc
    push Not at hc
    refine hinner v a hc.1 hc.2 ?_
    rw [hv, hd]; module
  have hA0 : W.q f.1 = A + (0 : ℝ) • d := by rw [zero_smul, add_zero]
  have hB1 : W.q f.2 = A + (1 : ℝ) • d := by rw [hd, ← hB']; module
  have hsep : ∀ (v w : Fin W.n) (a b : ℝ), W.q v = A + a • d → W.q w = A + b • d → a ≠ b →
      1 ≤ |a - b| * ‖d‖ := by
    intro v w a b hv hw hab
    have hvw : v ≠ w := by
      intro h0
      rw [h0, hw] at hv
      have : (b - a) • d = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel hv
      exact hab (sub_eq_zero.mp
        ((smul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hAB.symm))).symm
    have h1 := W.hq_sep _ _ hvw
    rwa [hv, hw, hdist] at h1
  have main : ∀ (v w : Fin W.n) (a b : ℝ), W.q v = A + a • d → W.q w = A + b • d →
      a ≤ 0 → 1 ≤ b → (b - a) * ‖d‖ < 2 → v = f.1 ∧ w = f.2 := by
    intro v w a b hv hw ha hb h2
    have n0 := norm_nonneg d
    have ha0 : a = 0 := by
      by_contra hne
      have h3 := hsep v f.1 a 0 hv hA0 hne
      rw [sub_zero, abs_of_nonpos ha] at h3
      nlinarith only [h2, h3, hdpos, mul_le_mul_of_nonneg_right hb n0]
    have hb1 : b = 1 := by
      by_contra hne
      have h3 := hsep w f.2 b 1 hw hB1 hne
      rw [abs_of_nonneg (by linarith)] at h3
      nlinarith only [h2, h3, hdpos,
        mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 - a by linarith) n0]
    exact ⟨W.q_inj (by rw [hv, hA0, ha0]), W.q_inj (by rw [hw, hB1, hb1])⟩
  have hmid : lx + s * μ = 1 / 2 := by rw [hlx]; ring
  have hcomb : (1 - s) * lx + s * (lx + μ) = 1 / 2 := by rw [← hmid]; ring
  have h1s : 0 ≤ 1 - s := by linarith
  have hμ' := le_abs_self μ
  have hμ'' := neg_le_abs μ
  rcases hout _ _ hX with h1 | h1 <;> rcases hout _ _ hY' with h2 | h2
  · nlinarith only [hcomb, mul_nonpos_of_nonneg_of_nonpos h1s h1,
      mul_nonpos_of_nonneg_of_nonpos hs0 h2]
  · obtain ⟨e1, e2⟩ := main _ _ _ _ hX hY' h1 h2
      (by nlinarith only [hlen, mul_le_mul_of_nonneg_right hμ' (norm_nonneg d)])
    refine Or.inl ?_
    rw [show f = (W.c l, W.c (l + 1)) from Prod.ext e1.symm e2.symm]
    exact W.mem_B l
  · obtain ⟨e1, e2⟩ := main _ _ _ _ hY' hX h2 h1
      (by nlinarith only [hlen, mul_le_mul_of_nonneg_right hμ'' (norm_nonneg d)])
    refine Or.inr ?_
    rw [show f.swap = (W.c l, W.c (l + 1)) from Prod.ext e2.symm e1.symm]
    exact W.mem_B l
  · nlinarith only [hcomb, mul_le_mul_of_nonneg_left h1 h1s, mul_le_mul_of_nonneg_left h2 hs0]
lemma mid_off (hV : IsValidTri W.q B F) (hemp : ∀ t ∈ F, EmptyDisk W.q t) (hL : W.LinksIn F)
    {t : Tri W.n} (ht : t ∈ F) {f : Fin W.n × Fin W.n} (hf : f ∈ triEdges t) (hfB : f ∉ W.B)
    (hfB' : f.swap ∉ W.B) (l : ZMod m) :
    ¬ onSeg (W.pt l) (W.pt (l + 1)) ((1 - 1 / 2 : ℝ) • W.q f.1 + (1 / 2 : ℝ) • W.q f.2) := by
  rintro ⟨s, hs0, hs1, h⟩
  have hpos := hV.orient t ht
  have hf12 : f.1 ≠ f.2 := by
    obtain ⟨a, b, c⟩ := tri_distinct_of_det2_pos hpos
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    exacts [a, b, c.symm]
  have hinner := W.inner_free hV hemp ht hf
  by_cases hD : det2 (W.pt (l + 1) - W.pt l) (W.q f.2 - W.q f.1) = 0
  · rcases W.span_edge hf12 l hs0 hs1 h hD hinner with h' | h'
    exacts [hfB h', hfB' h']
  · have hs0' : 0 < s := by
      refine lt_of_le_of_ne hs0 fun h0 => hinner (W.c l) (1 / 2) (by norm_num) (by norm_num) ?_
      rw [← h0] at h
      rw [h, sub_zero, one_smul, zero_smul, add_zero]
      rfl
    have hs1' : s < 1 := by
      refine lt_of_le_of_ne hs1 fun h0 =>
        hinner (W.c (l + 1)) (1 / 2) (by norm_num) (by norm_num) ?_
      rw [h0] at h
      rw [h, sub_self, zero_smul, zero_add, one_smul]
      rfl
    obtain ⟨t', ht', h' | h'⟩ := hL l
    · exact no_cross hV ht' ht h' hf hs0' hs1' (by norm_num) (by norm_num) h.symm hD
    · refine no_cross hV ht' ht h' hf (s := 1 - s) (by linarith) (by linarith)
        (r := 1 / 2) (by norm_num) (by norm_num) ?_ ?_
      · rw [sub_sub_cancel, add_comm]; exact h.symm
      · intro h0
        apply hD
        change det2 (W.pt l - W.pt (l + 1)) (W.q f.2 - W.q f.1) = 0 at h0
        simp only [det2, p2_sub_zero, p2_sub_one] at h0 ⊢
        linarith
lemma inner_valid {B : Finset (Fin W.n × Fin W.n)} {F : Finset (Tri W.n)}
    (hV : IsValidTri W.q B F)
    (hBs : ∀ e ∈ B, e.1 ≠ e.2 ∧ ∀ x, 0 ≤ det2 (W.q e.2 - W.q e.1) (W.q x - W.q e.1))
    (hemp : ∀ t ∈ F, EmptyDisk W.q t) (hL : W.LinksIn F) : IsValidTri W.q W.B (W.inner F) := by
  have hsub : W.inner F ⊆ F := Finset.filter_subset _ _
  have hle : ∀ e, ((W.inner F).filter fun t => e ∈ triEdges t).card ≤
      (F.filter fun t => e ∈ triEdges t).card := fun e =>
    Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  have hnormal : ∀ f : Fin W.n × Fin W.n, f.1 ≠ f.2 → ∃ v : P2,
      0 < det2 (W.q f.2 - W.q f.1) v := by
    intro f hf
    refine ⟨!₂[-(W.q f.2 - W.q f.1) 1, (W.q f.2 - W.q f.1) 0], ?_⟩
    have : det2 (W.q f.2 - W.q f.1)
        !₂[-(W.q f.2 - W.q f.1) 1, (W.q f.2 - W.q f.1) 0] = normSq2 (W.q f.2 - W.q f.1) := by
      simp only [det2, normSq2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [this, normSq2_sub_eq_dist_sq]
    exact pow_pos (dist_pos.mpr fun h => hf (W.q_inj h).symm) 2
  have hne12 : ∀ t ∈ F, ∀ f ∈ triEdges t, f.1 ≠ f.2 := by
    intro t ht f hf
    obtain ⟨a, b, c⟩ := tri_distinct_of_det2_pos (hV.orient t ht)
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    exacts [a, b, c.symm]
  refine ⟨fun t ht => hV.canon t (hsub ht), fun t ht => hV.orient t (hsub ht),
    fun t1 h1 t2 h2 => hV.disj t1 (hsub h1) t2 (hsub h2),
    fun e => (hle e).trans (hV.edge_le_one e), ?_, ?_⟩
  · intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    constructor
    · refine le_antisymm ((hle _).trans (hV.edge_le_one _)) (Finset.card_pos.mpr ?_)
      obtain ⟨t, ht, hf⟩ := W.link_face hV hBs hL j
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht, ?_⟩, hf⟩⟩
      obtain ⟨v, hv⟩ := hnormal _ (hne12 t ht _ hf)
      refine W.faceWind_edge hV hemp hL ht hf (s := 1 / 2) (by norm_num) (by norm_num) hv ?_
      exact (W.S_left hV hL j (s := 1 / 2) (by norm_num) (by norm_num) hv).mono
        fun δ h => h.1
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht hf
      obtain ⟨htF, h1⟩ := Finset.mem_filter.mp ht
      obtain ⟨v, hv⟩ := hnormal _ (hne12 t htF _ hf)
      have hv' : 0 < det2 (W.pt (j + 1) - W.pt j) (-v) := by
        change 0 < det2 (W.pt j - W.pt (j + 1)) v at hv
        have : det2 (W.pt (j + 1) - W.pt j) (-v) = det2 (W.pt j - W.pt (j + 1)) v := by
          simp only [det2, p2_sub_zero, p2_sub_one, PiLp.neg_apply]; ring
        rwa [this]
      have h0 : W.faceWind t = 0 := by
        refine W.faceWind_edge hV hemp hL htF hf (s := 1 / 2) (by norm_num) (by norm_num) hv ?_
        refine (W.S_left hV hL j (s := 1 / 2) (by norm_num) (by norm_num) hv').mono
          fun δ h => ?_
        have e : ((1 - 1 / 2 : ℝ) • W.q (W.c (j + 1)) + (1 / 2 : ℝ) • W.q (W.c j)) + δ • v =
            ((1 - 1 / 2 : ℝ) • W.pt j + (1 / 2 : ℝ) • W.pt (j + 1)) + (-δ) • -v := by
          unfold pt; module
        change W.S _ = 0
        rw [Prod.swap_prod_mk, e]
        exact h.2
      rw [h0] at h1
      exact zero_ne_one h1
  · intro e heB heB'
    have key : ∀ f : Fin W.n × Fin W.n, f ∉ W.B → f.swap ∉ W.B →
        ((W.inner F).filter fun t => f ∈ triEdges t).card ≤
          ((W.inner F).filter fun t => f.swap ∈ triEdges t).card := by
      intro f hf hf'
      by_cases h : ((W.inner F).filter fun t => f ∈ triEdges t).card = 0
      · omega
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
      obtain ⟨htI, hft⟩ := Finset.mem_filter.mp ht
      obtain ⟨htF, h1⟩ := Finset.mem_filter.mp htI
      have hf12 := hne12 t htF f hft
      obtain ⟨v, hv⟩ := hnormal f hf12
      set M := (1 - 1 / 2 : ℝ) • W.q f.1 + (1 / 2 : ℝ) • W.q f.2 with hM
      have hoff : ∀ e ∈ W.B, ¬ onSeg (W.q e.1) (W.q e.2) M :=
        W.off_links (W.mid_off hV hemp hL htF hft hf hf')
      have hconst : ∀ u : P2, ∀ᶠ δ in 𝓝[>] (0 : ℝ), W.S (M + δ • u) = W.S M := by
        intro u
        have hc : Tendsto (fun δ : ℝ => M + δ • u) (𝓝[>] 0) (𝓝 M) := by
          apply tendsto_nhdsWithin_of_tendsto_nhds
          have : Continuous fun δ : ℝ => M + δ • u := by fun_prop
          simpa using this.tendsto 0
        exact hc.eventually (windSum_eventually W.balanced hoff)
      have hSM : W.S M = 1 := by
        rw [← h1]
        exact (W.faceWind_edge hV hemp hL htF hft (s := 1 / 2) (by norm_num) (by norm_num) hv
          (hconst v)).symm
      have hswap : 0 < (F.filter fun t => f.swap ∈ triEdges t).card := by
        have hpos : 0 < (F.filter fun t => f ∈ triEdges t).card :=
          Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htF, hft⟩⟩
        have hfB : f ∉ B := by
          intro hfB
          obtain ⟨δ, hδS, hδ⟩ := ((hconst (-v)).and self_mem_nhdsWithin).exists
          have hδ' : (0 : ℝ) < δ := hδ
          have h0 : W.S (M + δ • -v) = 0 := by
            refine windSum_outside W.balanced (v := W.q f.2 - W.q f.1) (o := W.q f.1)
              (sub_ne_zero.mpr fun h => hf12 (W.q_inj h).symm) (hBs f hfB).2 ?_
            have : det2 (W.q f.2 - W.q f.1) (M + δ • -v - W.q f.1) =
                -(δ * det2 (W.q f.2 - W.q f.1) v) := by
              rw [hM]
              simp only [det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
                PiLp.neg_apply, smul_eq_mul]
              ring
            rw [this]
            exact neg_neg_of_pos (mul_pos hδ' hv)
          rw [hδS, hSM] at h0
          exact one_ne_zero h0
        have hfB' : f.swap ∉ B := by
          intro h'
          have := (hV.edge_bdry f.swap h').2
          rw [Prod.swap_swap] at this
          omega
        rw [← hV.edge_int f hfB hfB']
        exact hpos
      obtain ⟨t', ht'⟩ := Finset.card_pos.mp hswap
      obtain ⟨ht'F, hft'⟩ := Finset.mem_filter.mp ht'
      have h1' : W.faceWind t' = 1 := by
        have hv' : 0 < det2 (W.q f.swap.2 - W.q f.swap.1) (-v) := by
          have : det2 (W.q f.swap.2 - W.q f.swap.1) (-v) = det2 (W.q f.2 - W.q f.1) v := by
            simp only [Prod.fst_swap, Prod.snd_swap, det2, p2_sub_zero, p2_sub_one,
              PiLp.neg_apply]
            ring
          rwa [this]
        refine W.faceWind_edge hV hemp hL ht'F hft' (s := 1 / 2) (by norm_num) (by norm_num) hv' ?_
        have e : (1 - 1 / 2 : ℝ) • W.q f.swap.1 + (1 / 2 : ℝ) • W.q f.swap.2 = M := by
          rw [hM, Prod.fst_swap, Prod.snd_swap]; module
        rw [e]
        exact (hconst (-v)).mono fun δ h => h.trans hSM
      have hc1 : ((W.inner F).filter fun t => f ∈ triEdges t).card ≤ 1 :=
        (hle f).trans (hV.edge_le_one f)
      have hc2 : 0 < ((W.inner F).filter fun t => f.swap ∈ triEdges t).card :=
        Finset.card_pos.mpr ⟨t', Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨ht'F, h1'⟩, hft'⟩⟩
      omega
    refine le_antisymm (key e heB heB') ?_
    have := key e.swap heB' (by rwa [Prod.swap_swap])
    rwa [Prod.swap_swap] at this
lemma face_card (h2 : InteriorFan) (h3 : BoundaryFan) {F : Finset (Tri W.n)}
    (hV : IsValidTri W.q W.B F) (hused : ∀ v : Fin W.n, ∃ d : FaceDart F, dartTail d = v) :
    F.card + m + 2 = 2 * W.n := by
  classical
  have htri : ∑ d : FaceDart F, tailAngle W.q d = 180 * F.card := by
    rw [Fintype.sum_prod_type]
    have h : ∀ t : { t : Tri W.n // t ∈ F }, ∑ i : Fin 3, tailAngle W.q (t, i) = 180 := by
      intro t
      rw [Fin.sum_univ_three]
      exact angleDeg_sum_eq_180 (hV.orient t.1 t.2).ne'
    rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, mul_comm]
  set g : Fin W.n → ℝ := fun v => ∑ d : FaceDart F with dartTail d = v, tailAngle W.q d with hg
  have hfib : ∑ v, g v = ∑ d : FaceDart F, tailAngle W.q d :=
    Finset.sum_fiberwise _ _ _
  set I := Finset.univ.image W.c with hI
  have hint : ∀ v ∈ Iᶜ, g v = 360 := by
    intro v hv
    have hvc : ∀ k, W.c k ≠ v := fun k h =>
      Finset.mem_compl.mp hv (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h⟩)
    refine (h2 W.n W.q W.B F hV v fun e he => ?_).2 (hused v)
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨hvc k, hvc (k + 1)⟩
  have hbd : ∀ j : ZMod m, g (W.c (j + 1)) = W.bend j * 180 / Real.pi := by
    intro j
    have huniq : ∀ e ∈ W.B, (e.1 = W.c (j + 1) → e.2 = W.c (j + 1 + 1)) ∧
        (e.2 = W.c (j + 1) → e.1 = W.c j) := by
      intro e he
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
      refine ⟨fun h => ?_, fun h => ?_⟩
      · change W.c (k + 1) = _
        rw [W.c_inj h]
      · change W.c k = _
        rw [add_right_cancel (W.c_inj h)]
    obtain ⟨_, _, _, _, _, _, _, hle, s, hs⟩ := h3 W.n W.q W.B F hV (W.c j) (W.c (j + 1))
      (W.c (j + 1 + 1)) (W.mem_B j) (W.mem_B (j + 1)) huniq
    have hval := W.fan_value j
    change g (W.c (j + 1)) ≤ 360 at hle
    change g (W.c (j + 1)) = angleDeg (W.pt (j + 1 + 1)) (W.pt j) (W.pt (j + 1)) +
      (if det2 (W.pt (j + 1 + 1) - W.pt (j + 1)) (W.pt j - W.pt (j + 1)) < 0 then
        360 - 2 * angleDeg (W.pt (j + 1 + 1)) (W.pt j) (W.pt (j + 1)) else 0) + 360 * s at hs
    rw [hval] at hs
    have hb : 0 < W.bend j * 180 / Real.pi :=
      div_pos (mul_pos (W.bend_range j).1 (by norm_num)) Real.pi_pos
    have hs0 : s = 0 := by
      by_contra h
      have : (1 : ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      linarith
    rw [hs, hs0]
    simp
  have hsumI : ∑ v ∈ I, g v = 180 * m - 360 := by
    rw [hI, Finset.sum_image W.c_inj.injOn,
      ← Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) fun i => g (W.c i)]
    change ∑ j : ZMod m, g (W.c (j + 1)) = _
    rw [Finset.sum_congr rfl fun j _ => hbd j, ← Finset.sum_div, ← Finset.sum_mul, W.sum_bend]
    field_simp [Real.pi_ne_zero]
    ring
  have hIcard : I.card = m := by
    rw [hI, Finset.card_image_of_injective _ W.c_inj, Finset.card_univ, ZMod.card]
  have hIn : m ≤ W.n := by
    have := Finset.card_le_univ I
    rwa [hIcard, Fintype.card_fin] at this
  have hsumC : ∑ v ∈ Iᶜ, g v = 360 * ((W.n : ℝ) - m) := by
    rw [Finset.sum_congr rfl hint, Finset.sum_const, Finset.card_compl, Fintype.card_fin, hIcard,
      nsmul_eq_mul, Nat.cast_sub hIn, mul_comm]
  have htot := Finset.sum_add_sum_compl I g
  rw [hsumI, hsumC, hfib, htri] at htot
  have h : (F.card : ℝ) + m + 2 = 2 * W.n := by linarith
  exact_mod_cast h
end Walls
theorem tilingExists (h1 : DelaunayExists) (h2 : InteriorFan) (h3 : BoundaryFan) :
    TilingExists := by
  intro m _ W
  obtain ⟨F, B, hne, hV, hB, hemp, hDel, hcorner⟩ := h1 W.n W.q W.hq_sep W.noncollinear
  have hemp' : ∀ t ∈ F, EmptyDisk W.q t := hemp
  have hL := W.links_in hV hne hB hemp'
  have hI := W.inner_valid hV hB hemp' hL
  have hsub : W.inner F ⊆ F := Finset.filter_subset _ _
  have hused : ∀ v : Fin W.n, ∃ d : FaceDart (W.inner F), dartTail d = v := by
    intro v
    by_cases hv : ∃ k, W.c k = v
    · obtain ⟨k, rfl⟩ := hv
      obtain ⟨t, ht⟩ := Finset.card_pos.mp
        (show 0 < ((W.inner F).filter fun t => (W.c k, W.c (k + 1)) ∈ triEdges t).card by
          rw [(hI.edge_bdry _ (W.mem_B k)).1]; exact one_pos)
      obtain ⟨htI, hf⟩ := Finset.mem_filter.mp ht
      obtain ⟨d, _, hd⟩ := exists_dart_of_mem_triEdges htI hf
      exact ⟨d, congrArg Prod.fst hd⟩
    · push Not at hv
      obtain ⟨t, ht, hvt⟩ := hcorner v
      have hpos := hV.orient t ht
      obtain ⟨f, hf, hfv⟩ : ∃ f ∈ triEdges t, f.1 = v := by
        rcases hvt with h | h | h
        exacts [⟨(t.1, t.2.1), by simp [triEdges], h.symm⟩,
          ⟨(t.2.1, t.2.2), by simp [triEdges], h.symm⟩,
          ⟨(t.2.2, t.1), by simp [triEdges], h.symm⟩]
      have htI : t ∈ W.inner F := by
        refine Finset.mem_filter.mpr ⟨ht, ?_⟩
        have hoff : ∀ e ∈ W.B, ¬ onSeg (W.q e.1) (W.q e.2) (W.q v) := by
          refine W.off_links fun l h => ?_
          obtain ⟨s, hs0, hs1, h⟩ := h
          have hlen := W.link_sq l
          have d1 : dist (W.q v) (W.pt l) = s * dist (W.pt l) (W.pt (l + 1)) := by
            rw [h, dist_eq_norm, dist_comm, dist_eq_norm,
              show (1 - s) • W.pt l + s • W.pt (l + 1) - W.pt l = s • (W.pt (l + 1) - W.pt l) by
                module, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
          have d2 : dist (W.q v) (W.pt (l + 1)) = (1 - s) * dist (W.pt l) (W.pt (l + 1)) := by
            rw [h, dist_eq_norm, dist_eq_norm,
              show (1 - s) • W.pt l + s • W.pt (l + 1) - W.pt (l + 1) =
                (1 - s) • (W.pt l - W.pt (l + 1)) by module,
              norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)]
          have a1 : 1 ≤ dist (W.q v) (W.pt l) := W.hq_sep _ _ (hv l).symm
          have a2 : 1 ≤ dist (W.q v) (W.pt (l + 1)) := W.hq_sep _ _ (hv (l + 1)).symm
          have h4 : 2 ≤ dist (W.pt l) (W.pt (l + 1)) := by linarith
          nlinarith only [h4, hlen]
        have hf12 : f.1 ≠ f.2 := by
          obtain ⟨a, b, c⟩ := tri_distinct_of_det2_pos hpos
          simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl
          exacts [a, b, c.symm]
        set c := (1 / 3 : ℝ) • (W.q t.1 + W.q t.2.1 + W.q t.2.2) with hc
        have hopen : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
            openTriPt (W.q t.1) (W.q t.2.1) (W.q t.2.2) ((1 - δ) • W.q v + δ • c) := by
          have key : ∀ X Y : P2, 0 ≤ det2 (Y - X) (W.q v - X) → 0 < det2 (Y - X) (c - X) →
              ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < det2 (Y - X) ((1 - δ) • W.q v + δ • c - X) := by
            intro X Y hX hY
            have hlt : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 :=
              nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
            filter_upwards [hlt, self_mem_nhdsWithin] with δ h1 h0
            have h0' : (0 : ℝ) < δ := h0
            have : det2 (Y - X) ((1 - δ) • W.q v + δ • c - X) =
                (1 - δ) * det2 (Y - X) (W.q v - X) + δ * det2 (Y - X) (c - X) := by
              simp only [det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
                smul_eq_mul]
              ring
            rw [this]
            exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hX) (mul_pos h0' hY)
          have hcen : ∀ X Y : P2, det2 (Y - X) (c - X) = (1 / 3) *
              (det2 (Y - X) (W.q t.1 - X) + det2 (Y - X) (W.q t.2.1 - X) +
                det2 (Y - X) (W.q t.2.2 - X)) := by
            intro X Y
            simp only [hc, det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
              smul_eq_mul]
            ring
          have hvc : ∀ X Y : P2, 0 ≤ det2 (Y - X) (W.q t.1 - X) →
              0 ≤ det2 (Y - X) (W.q t.2.1 - X) → 0 ≤ det2 (Y - X) (W.q t.2.2 - X) →
              0 ≤ det2 (Y - X) (W.q v - X) := by
            intro X Y a b c'
            rcases hvt with h | h | h <;> rw [h] <;> assumption
          have side : ∀ X Y : P2, 0 ≤ det2 (Y - X) (W.q t.1 - X) →
              0 ≤ det2 (Y - X) (W.q t.2.1 - X) → 0 ≤ det2 (Y - X) (W.q t.2.2 - X) →
              0 < det2 (Y - X) (c - X) →
              ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < det2 (Y - X) ((1 - δ) • W.q v + δ • c - X) :=
            fun X Y a b c' d => key X Y (hvc X Y a b c') d
          have e1 := side (W.q t.1) (W.q t.2.1)
          have e2 := side (W.q t.2.1) (W.q t.2.2)
          have e3 := side (W.q t.2.2) (W.q t.1)
          rw [hcen] at e1 e2 e3
          simp only [det2, p2_sub_zero, p2_sub_one] at hpos e1 e2 e3
          have f1 := e1 (by linarith) (by linarith) (by linarith) (by linarith)
          have f2 := e2 (by linarith) (by linarith) (by linarith) (by linarith)
          have f3 := e3 (by linarith) (by linarith) (by linarith) (by linarith)
          filter_upwards [f1, f2, f3] with δ a b c'
          refine ⟨?_, ?_, ?_⟩ <;> simp only [det2, p2_sub_zero, p2_sub_one] <;> assumption
        have hlim : Tendsto (fun δ : ℝ => (1 - δ) • W.q v + δ • c) (𝓝[>] 0) (𝓝 (W.q v)) := by
          apply tendsto_nhdsWithin_of_tendsto_nhds
          have : Continuous fun δ : ℝ => (1 - δ) • W.q v + δ • c := by fun_prop
          simpa using this.tendsto 0
        obtain ⟨δ, a, b⟩ := (hopen.and
          (hlim.eventually (windSum_eventually W.balanced hoff))).exists
        rw [← W.S_open hV hemp' hL ht a, ← W.S_interior hV hL hv]
        exact b
      obtain ⟨d, _, hd⟩ := exists_dart_of_mem_triEdges htI hf
      exact ⟨d, (congrArg Prod.fst hd).trans hfv⟩
  exact ⟨{
    F := W.inner F
    hV := hI
    hempty := fun t ht => hemp t (hsub ht)
    hDel := fun ht1 ht2 => hDel (hsub ht1) (hsub ht2)
    hused := hused
    hcard := W.face_card h2 h3 hI hused }⟩
end ErdosOler.Disk
end
section
namespace ErdosOler.Split
open Finset OMA.S_wp_erdos_oler_conjecture
def H1 : Prop :=
 ∀ (k : ℕ) (a : ℝ), 3 ≤ k → 0 ≤ a → Packs (k * (k + 1) / 2 - 1) a → a < 2 * (k - 1) + 2 * √3 →
∃ (k n s : ℕ) (_ : NeZero (s * k)) (q : Fin n → ℂ) (c : ZMod (s * k) → Fin n) (r : ℂ)
 (o : ZMod (s * k) → ℂ) (u : ZMod (s * k) → ℝ) (F : Finset (Fin n × Fin n × Fin n)),
 let D := fun x y z : ℂ => (star (y - x) * (z - x)).im
 let T := fun t : Fin n × Fin n × Fin n => {p | 0 < D (q t.1) (q t.2.1) p ∧ 0 < D (q t.2.1) (q t.2.2) p ∧
  0 < D (q t.2.2) (q t.1) p}
 let j := fun i : ZMod (s * k) => if s = 3 then 2 * (i.val / k) else [0, 1, 3, 4].getD (i.val / k) 0
 let e := fun i => r * Complex.exp (Real.pi / 3 * Complex.I) ^ j i
 let N := fun x y => #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]}
 let M := fun x y => #{i | x = c i ∧ y = c (i + 1)}
 let h := fun i x => (star (e i) * (x - q (c i))).re
 let l := fun i => h i (q (c (i + 1)))
 3 ≤ k ∧ (s = 3 ∧ 2 * n = k * (k + 3) ∨ s = 4 ∧ n = k * (k + 2)) ∧ ‖r‖ = 1 ∧ c.Injective ∧
 (∀ x y, x ≠ y → 1 ≤ dist (q x) (q y)) ∧
 (∀ i, let d := fun x => D (o i) (o i + e i) (q x)
  0 ≤ u i ∧ u i < 1 / 2 ∧ (j (i + 1) ≠ j i → u (i + 1) = 0) ∧ d (c i) = u i ∧ d (c (i + 1)) = u (i + 1) ∧
  0 < l i ∧ dist (q (c i)) (q (c (i + 1))) < √3 ∧ ∀ x, 0 ≤ d x ∧ (x ≠ c i → x ≠ c (i + 1) →
   h i (q x) ≤ 0 ∨ l i ≤ h i (q x) ∨ 0 < D (q (c i)) (q (c (i + 1))) (q x))) ∧
 ∑ i, l i ≤ s * k ∧
 ∑ i, (2 / √3 * (D 0 (q (c i)) (q (c (i + 1))) + l i * (u i + u (i + 1))) + l i) < 2 * n ∧
 (∀ t ∈ F, t.1 < t.2.1 ∧ t.1 < t.2.2 ∧ 0 < D (q t.1) (q t.2.1) (q t.2.2) ∧ ∃ z R, R < 1 ∧
  dist (q t.1) z = R ∧ dist (q t.2.1) z = R ∧ dist (q t.2.2) z = R ∧ ∀ x, R ≤ dist (q x) z) ∧
 (F : Set _).PairwiseDisjoint T ∧
 (∀ x y, N x y ≤ 1 ∧ N x y + M y x = N y x + M x y) ∧
 (∀ v, ∃ t ∈ F, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) ∧ #F + s * k + 2 = 2 * n
end ErdosOler.Split
end
section
namespace ErdosOler.Split
open scoped BigOperators
open Finset OMA.S_wp_erdos_oler_conjecture
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Close1B ErdosOler.Foundations.F1
open ErdosOler.Structure ErdosOler.Disk
def jf (k s : ℕ) (i : ZMod (s * k)) : ℕ :=
  if s = 3 then 2 * (i.val / k) else [0, 1, 3, 4].getD (i.val / k) 0
noncomputable def pl (z : ℂ) : P2 := !₂[z.re, z.im]
lemma pl_zero (z : ℂ) : pl z 0 = z.re := rfl
lemma pl_one (z : ℂ) : pl z 1 = z.im := rfl
lemma dist_pl (a b : ℂ) : dist (pl a) (pl b) = dist a b := by
  rw [EuclideanSpace.dist_eq, Complex.dist_eq_re_im, Fin.sum_univ_two]
  simp only [pl_zero, pl_one, Real.dist_eq, sq_abs]
lemma im_eq_det (x y z : ℂ) :
    (star (y - x) * (z - x)).im = det2 (pl y - pl x) (pl z - pl x) := by
  simp only [det2, p2_sub_zero, p2_sub_one, pl_zero, pl_one, Complex.star_def, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring
lemma re_eq_dot (e x y : ℂ) : (star e * (x - y)).re = dot2 (pl e) (pl x - pl y) := by
  simp only [ErdosOler.M2.dot2, p2_sub_zero, p2_sub_one, pl_zero, pl_one, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring
lemma pl_dir {r : ℂ} (hr : ‖r‖ = 1) (j d : ℕ) (hd : d = j) :
    pl (r * Complex.exp (Real.pi / 3 * Complex.I) ^ j) =
      unitVec (60 * (d : ℝ) + r.arg * 180 / Real.pi) := by
  subst hd
  have h : r * Complex.exp (Real.pi / 3 * Complex.I) ^ d =
      Complex.exp (((r.arg + d * (Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
    have h0 := Complex.norm_mul_exp_arg_mul_I r
    rw [hr, Complex.ofReal_one, one_mul] at h0
    conv_lhs => rw [← h0]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h' : degToRad (60 * (d : ℝ) + r.arg * 180 / Real.pi) = r.arg + d * (Real.pi / 3) := by
    unfold degToRad
    field_simp
    ring
  rw [h]
  unfold unitVec
  rw [h']
  refine p2_ext ?_ ?_
  · rw [pl_zero, Complex.exp_ofReal_mul_I_re]; rfl
  · rw [pl_one, Complex.exp_ofReal_mul_I_im]; rfl
end ErdosOler.Split
end
section
namespace ErdosOler.Disk
open scoped BigOperators ComplexConjugate
open ErdosOler.M2 ErdosOler.M1 ErdosOler.Close1 ErdosOler.Close1B
open ErdosOler.Foundations.F1
variable {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
noncomputable def fanVec (q : Fin n → P2) (v x : Fin n) : ℂ :=
  ⟨q x 0 - q v 0, q x 1 - q v 1⟩
noncomputable def fanAngle (q : Fin n → P2) (v : Fin n) (d : FaceDart F) : ℝ :=
  Complex.arg (fanVec q v (dartOpp d) / fanVec q v (dartHead d))
def InSector (q : Fin n → P2) (v : Fin n) (d : FaceDart F) (w : ℂ) : Prop :=
  0 < (conj (fanVec q v (dartHead d)) * w).im ∧ 0 < (conj w * fanVec q v (dartOpp d)).im
lemma fan_orient (hV : IsValidTri q B F) (d : FaceDart F) :
    0 < det2 (q (dartHead d) - q (dartTail d)) (q (dartOpp d) - q (dartTail d)) := by
  have h := hV.orient d.1.1 d.1.2
  rcases d with ⟨⟨⟨a, b, c⟩, ht⟩, i⟩
  fin_cases i <;> simp only [dartHead, dartTail, dartOpp, det2, PiLp.sub_apply] at h ⊢ <;>
    nlinarith
lemma fan_det (q : Fin n → P2) (v x y : Fin n) :
    det2 (q x - q v) (q y - q v) = (conj (fanVec q v x) * fanVec q v y).im := by
  simp [det2, fanVec, Complex.mul_im]
  ring
lemma fanVec_ne (hV : IsValidTri q B F) {v : Fin n} {d : FaceDart F} (hd : dartTail d = v) :
    fanVec q v (dartHead d) ≠ 0 ∧ fanVec q v (dartOpp d) ≠ 0 := by
  have h := fan_orient hV d
  rw [hd, fan_det] at h
  constructor <;> intro h0 <;> simp [h0] at h
lemma fanAngle_mem (hV : IsValidTri q B F) {v : Fin n} {d : FaceDart F} (hd : dartTail d = v) :
    0 < fanAngle q v d ∧ fanAngle q v d < Real.pi := by
  have h := fan_orient hV d
  rw [hd, fan_det] at h
  have hz := (fanVec_ne hV hd).1
  have him : 0 < (fanVec q v (dartOpp d) / fanVec q v (dartHead d)).im := by
    have e : (fanVec q v (dartOpp d) / fanVec q v (dartHead d)).im =
        (conj (fanVec q v (dartHead d)) * fanVec q v (dartOpp d)).im /
          Complex.normSq (fanVec q v (dartHead d)) := by
      simp [Complex.div_im, Complex.mul_im]
      ring
    rw [e]
    exact div_pos h (Complex.normSq_pos.2 hz)
  unfold fanAngle
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h0 => ?_,
    Complex.arg_lt_pi_iff.2 (Or.inr him.ne')⟩
  have := (Complex.arg_eq_zero_iff.1 h0.symm).2
  linarith
lemma fan_polar {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ y = ρ * x * Complex.exp (Complex.arg (y / x) * Complex.I) := by
  refine ⟨‖y / x‖, norm_pos_iff.2 (div_ne_zero hy hx), ?_⟩
  rw [mul_right_comm, Complex.norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ hx]
lemma fan_angleDeg {v x y : Fin n} (hx : fanVec q v x ≠ 0) (hy : fanVec q v y ≠ 0) :
    angleDeg (q x) (q y) (q v) = radToDeg |Complex.arg (fanVec q v y / fanVec q v x)| := by
  have hn : ∀ z : Fin n, dist (q z) (q v) = ‖fanVec q v z‖ := by
    intro z
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq]
    simp [fanVec, Real.dist_eq, sq_abs]
  have hc : cosAngle (q x) (q y) (q v) =
      Real.cos (Complex.arg (fanVec q v y / fanVec q v x)) := by
    rw [Complex.cos_arg (div_ne_zero hy hx), norm_div]
    unfold cosAngle
    rw [hn, hn, Complex.div_re, Complex.normSq_eq_norm_sq]
    have h1 : ‖fanVec q v x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have h2 : ‖fanVec q v y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    have hd : dot2 (q x - q v) (q y - q v) =
        (fanVec q v y).re * (fanVec q v x).re + (fanVec q v y).im * (fanVec q v x).im := by
      simp [dot2, fanVec]
      ring
    rw [hd]
    field_simp
  unfold angleDeg
  rw [hc, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]
lemma fan_tailAngle (hV : IsValidTri q B F) {v : Fin n} {d : FaceDart F} (hd : dartTail d = v) :
    tailAngle q d = radToDeg (fanAngle q v d) := by
  unfold tailAngle
  rw [hd, fan_angleDeg (fanVec_ne hV hd).1 (fanVec_ne hV hd).2]
  congr 1
  exact abs_of_pos (fanAngle_mem hV hd).1
lemma inSector_of_turn (hV : IsValidTri q B F) {v : Fin n} {d : FaceDart F}
    (hd : dartTail d = v) {ρ φ : ℝ} (hρ : 0 < ρ) (h0 : 0 < φ) (h1 : φ < fanAngle q v d) :
    InSector q v d (ρ * fanVec q v (dartHead d) * Complex.exp (φ * Complex.I)) := by
  obtain ⟨hz, ho⟩ := fanVec_ne hV hd
  obtain ⟨σ, hσ, e⟩ := fan_polar hz ho
  change _ = _ * _ * Complex.exp (fanAngle q v d * Complex.I) at e
  have hπ := (fanAngle_mem hV hd).2
  have hN := Complex.normSq_pos.2 hz
  unfold InSector
  generalize fanVec q v (dartHead d) = z at *
  constructor
  · have : (conj z * (ρ * z * Complex.exp (φ * Complex.I))).im =
        ρ * Complex.normSq z * Real.sin φ := by
      simp [Complex.mul_im, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.normSq_apply]
      ring
    rw [this]
    exact mul_pos (mul_pos hρ hN) (Real.sin_pos_of_pos_of_lt_pi h0 (h1.trans hπ))
  · have : (conj (ρ * z * Complex.exp (φ * Complex.I)) * fanVec q v (dartOpp d)).im =
        ρ * σ * Complex.normSq z * Real.sin (fanAngle q v d - φ) := by
      rw [e, Real.sin_sub]
      simp [Complex.mul_im, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.normSq_apply]
      ring
    rw [this]
    exact mul_pos (mul_pos (mul_pos hρ hσ) hN)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
lemma fan_openTri (hV : IsValidTri q B F) {v : Fin n} {d : FaceDart F} (hd : dartTail d = v)
    {w : ℂ} (hw : InSector q v d w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      openTriPt (q d.1.1.1) (q d.1.1.2.1) (q d.1.1.2.2) (q v + ε • !₂[w.re, w.im]) := by
  have hor := fan_orient hV d
  rw [hd] at hor
  set u : P2 := !₂[w.re, w.im] with hu
  set A := q (dartHead d) - q v with hA
  set C := q (dartOpp d) - q v with hC
  set D := det2 A C with hD
  set c := det2 (C - A) u with hc
  have h1 : 0 < det2 A u := by
    have := hw.1
    simp [Complex.mul_im, fanVec] at this
    simp [det2, hA, hu]
    linarith
  have h2 : 0 < det2 u C := by
    have := hw.2
    simp [Complex.mul_im, fanVec] at this
    simp [det2, hC, hu]
    linarith
  refine ⟨D / (|c| + 1), div_pos hor (by positivity), fun ε hε hεδ => ?_⟩
  have hb : ε * (|c| + 1) ≤ D := (le_div_iff₀ (by positivity)).1 hεδ
  have h3 : 0 < D + ε * c := by nlinarith [neg_abs_le c]
  have key : openTriPt (q v) (q (dartHead d)) (q (dartOpp d)) (q v + ε • u) := by
    refine ⟨?_, ?_, ?_⟩
    · have : det2 (q (dartHead d) - q v) (q v + ε • u - q v) = ε * det2 A u := by
        simp [det2, hA]
        ring
      rw [this]
      exact mul_pos hε h1
    · have : det2 (q (dartOpp d) - q (dartHead d)) (q v + ε • u - q (dartHead d)) =
          D + ε * c := by
        simp [det2, hD, hc, hA, hC]
        ring
      rw [this]
      exact h3
    · have : det2 (q v - q (dartOpp d)) (q v + ε • u - q (dartOpp d)) = ε * det2 u C := by
        simp [det2, hC]
        ring
      rw [this]
      exact mul_pos hε h2
  subst hd
  rcases d with ⟨⟨⟨a, b, e⟩, ht⟩, i⟩
  fin_cases i
  · exact key
  · exact (openTriPt_cycle _ _ _ _).1 key
  · exact (openTriPt_cycle _ _ _ _).1 ((openTriPt_cycle _ _ _ _).1 key)
lemma fan_disjoint (hV : IsValidTri q B F) {v : Fin n} {d d' : FaceDart F}
    (hd : dartTail d = v) (hd' : dartTail d' = v) {w : ℂ} (hw : InSector q v d w)
    (hw' : InSector q v d' w) : d = d' := by
  obtain ⟨δ, hδ, h⟩ := fan_openTri hV hd hw
  obtain ⟨δ', hδ', h'⟩ := fan_openTri hV hd' hw'
  have ht : d.1.1 = d'.1.1 := by
    by_contra hne
    exact hV.disj _ d.1.2 _ d'.1.2 hne _ ⟨h _ (lt_min hδ hδ') (min_le_left _ _),
      h' _ (lt_min hδ hδ') (min_le_right _ _)⟩
  obtain ⟨hab, hbc, hac⟩ := tri_distinct_of_det2_pos (hV.orient _ d'.1.2)
  have htail := hd.trans hd'.symm
  rcases d with ⟨⟨t, m⟩, i⟩
  rcases d' with ⟨⟨⟨a, b, c⟩, m'⟩, i'⟩
  dsimp only at ht
  subst ht
  have hi : i = i' := by
    fin_cases i <;> fin_cases i' <;> simp only [dartTail] at htail ⊢
    all_goals first | rfl | exact absurd htail hab | exact absurd htail hbc |
      exact absurd htail hac | exact absurd htail.symm hab | exact absurd htail.symm hbc |
      exact absurd htail.symm hac
  subst hi
  rfl
def FanStep (d e : FaceDart F) : Prop :=
  dartEdge e = (dartEdge ((dartFnext F).symm d)).swap
lemma fan_prev_edge (d : FaceDart F) :
    dartEdge ((dartFnext F).symm d) = (dartOpp d, dartTail d) := by
  rcases d with ⟨⟨⟨a, b, c⟩, ht⟩, i⟩
  fin_cases i <;> rfl
lemma fanStep_iff {d e : FaceDart F} :
    FanStep d e ↔ dartTail e = dartTail d ∧ dartHead e = dartOpp d := by
  unfold FanStep
  rw [fan_prev_edge]
  exact Prod.ext_iff
lemma fanStep_left_unique (hV : IsValidTri q B F) {d d' e : FaceDart F} (h : FanStep d e)
    (h' : FanStep d' e) : d = d' :=
  (dartFnext F).symm.injective (dartEdge_injective hV (Prod.swap_injective (h.symm.trans h')))
lemma fanStep_exists (hV : IsValidTri q B F) (d : FaceDart F)
    (h : (dartOpp d, dartTail d) ∉ B) : ∃ e : FaceDart F, FanStep d e := by
  have hm := dartEdge_mem_triEdges ((dartFnext F).symm d)
  rw [fan_prev_edge] at hm
  obtain ⟨-, t, ⟨ht, -, hs⟩, -⟩ := validTri_int_edge_pair hV (t := d.1.1) d.1.2 hm h
  obtain ⟨e, -, he⟩ := exists_dart_of_mem_triEdges ht hs
  exact ⟨e, by rw [FanStep, fan_prev_edge, he]⟩
noncomputable def fanSum (q : Fin n → P2) (v : Fin n) (g : ℕ → FaceDart F) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, fanAngle q v (g i)
lemma fan_walk_tail {v : Fin n} {g : ℕ → FaceDart F} {r : ℕ} (h0 : dartTail (g 0) = v)
    (hg : ∀ j < r, FanStep (g j) (g (j + 1))) : ∀ j ≤ r, dartTail (g j) = v := by
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih => exact fun hj => (fanStep_iff.1 (hg j hj)).1.trans (ih (Nat.le_of_succ_le hj))
lemma fan_walk_head (hV : IsValidTri q B F) {v : Fin n} {g : ℕ → FaceDart F} {r : ℕ}
    (h0 : dartTail (g 0) = v) (hg : ∀ j < r, FanStep (g j) (g (j + 1))) :
    ∀ j ≤ r, ∃ ρ : ℝ, 0 < ρ ∧ fanVec q v (dartHead (g j)) =
      ρ * fanVec q v (dartHead (g 0)) * Complex.exp (fanSum q v g j * Complex.I) := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨1, one_pos, by simp [fanSum]⟩
  | succ j ih =>
    intro hj
    obtain ⟨ρ, hρ, e⟩ := ih (Nat.le_of_succ_le hj)
    have ht := fan_walk_tail h0 hg j (Nat.le_of_succ_le hj)
    obtain ⟨σ, hσ, e'⟩ := fan_polar (fanVec_ne hV ht).1 (fanVec_ne hV ht).2
    change _ = _ * _ * Complex.exp (fanAngle q v (g j) * Complex.I) at e'
    refine ⟨σ * ρ, mul_pos hσ hρ, ?_⟩
    rw [(fanStep_iff.1 (hg j hj)).2, e', e, fanSum, fanSum, Finset.sum_range_succ]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
lemma fan_walk_sector (hV : IsValidTri q B F) {v : Fin n} {g : ℕ → FaceDart F} {r j : ℕ}
    (h0 : dartTail (g 0) = v) (hg : ∀ j < r, FanStep (g j) (g (j + 1))) (hj : j ≤ r)
    {ψ : ℝ} (h1 : fanSum q v g j < ψ) (h2 : ψ < fanSum q v g (j + 1)) :
    InSector q v (g j) (fanVec q v (dartHead (g 0)) * Complex.exp (ψ * Complex.I)) := by
  obtain ⟨ρ, hρ, e⟩ := fan_walk_head hV h0 hg j hj
  rw [fanSum, Finset.sum_range_succ, ← fanSum] at h2
  have h := inSector_of_turn hV (fan_walk_tail h0 hg j hj) (inv_pos.2 hρ)
    (sub_pos.2 h1) (by linarith : ψ - fanSum q v g j < fanAngle q v (g j))
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  convert h using 1
  rw [e]
  push_cast
  rw [sub_mul, Complex.exp_sub]
  field_simp [Complex.exp_ne_zero]
lemma fan_locate (S : ℕ → ℝ) (x : ℝ) (h0 : S 0 ≤ x) :
    ∀ m, x < S m → ∃ j < m, S j ≤ x ∧ x < S (j + 1) := by
  intro m
  induction m with
  | zero => exact fun h => absurd h (not_lt.2 h0)
  | succ m ih =>
    intro h
    by_cases hm : x < S m
    · obtain ⟨j, hj, hh⟩ := ih hm
      exact ⟨j, by omega, hh⟩
    · exact ⟨m, by omega, not_lt.1 hm, h⟩
lemma fan_walk_le (hV : IsValidTri q B F) {v : Fin n} {g : ℕ → FaceDart F} {r : ℕ}
    (h0 : dartTail (g 0) = v) (hg : ∀ j < r, FanStep (g j) (g (j + 1)))
    (hinj : ∀ j ≤ r, g j = g 0 → j = 0) : fanSum q v g (r + 1) ≤ 2 * Real.pi := by
  by_contra hlt
  push Not at hlt
  have hπ := Real.pi_pos
  obtain ⟨j, hj, h1, h2⟩ := fan_locate (fanSum q v g) (2 * Real.pi)
    (by simp [fanSum, hπ.le]) _ hlt
  have hA := fanAngle_mem hV h0
  have hone : fanSum q v g 1 = fanAngle q v (g 0) := by simp [fanSum]
  set ψ := min (fanAngle q v (g 0)) (fanSum q v g (j + 1) - 2 * Real.pi) / 2 with hψ
  have hpos : 0 < min (fanAngle q v (g 0)) (fanSum q v g (j + 1) - 2 * Real.pi) :=
    lt_min hA.1 (by linarith)
  have hm1 := min_le_left (fanAngle q v (g 0)) (fanSum q v g (j + 1) - 2 * Real.pi)
  have hm2 := min_le_right (fanAngle q v (g 0)) (fanSum q v g (j + 1) - 2 * Real.pi)
  have hs0 := fan_walk_sector hV h0 hg (Nat.zero_le r) (ψ := ψ)
    (by simp only [fanSum, Finset.range_zero, Finset.sum_empty]; linarith)
    (by rw [zero_add, hone]; linarith)
  have hsj := fan_walk_sector hV h0 hg (Nat.lt_succ_iff.1 hj) (ψ := ψ + 2 * Real.pi)
    (by linarith) (by linarith)
  have hper : Complex.exp ((ψ + 2 * Real.pi : ℝ) * Complex.I) =
      Complex.exp (ψ * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hper] at hsj
  have := hinj j (Nat.lt_succ_iff.1 hj)
    (fan_disjoint hV (fan_walk_tail h0 hg j (Nat.lt_succ_iff.1 hj)) h0 hsj hs0)
  subst this
  rw [zero_add, hone] at h2
  linarith [hA.2]
lemma fan_walk_cover (hV : IsValidTri q B F) {v : Fin n} {g : ℕ → FaceDart F} {r : ℕ}
    (h0 : dartTail (g 0) = v) (hg : ∀ j < r, FanStep (g j) (g (j + 1)))
    (hfull : fanSum q v g r = 2 * Real.pi) {d : FaceDart F} (hd : dartTail d = v) :
    ∃ j < r, g j = d := by
  have hz0 := (fanVec_ne hV h0).1
  have hz := (fanVec_ne hV hd).1
  obtain ⟨ρ, hρ, e⟩ := fan_polar hz0 hz
  set a := Complex.arg (fanVec q v (dartHead d) / fanVec q v (dartHead (g 0))) with ha
  have hπ := Real.pi_pos
  obtain ⟨x, hx0, hx1, hx⟩ : ∃ x : ℝ, 0 ≤ x ∧ x < 2 * Real.pi ∧
      Complex.exp (x * Complex.I) = Complex.exp (a * Complex.I) := by
    have h1 := Complex.neg_pi_lt_arg
      (fanVec q v (dartHead d) / fanVec q v (dartHead (g 0)))
    have h2 := Complex.arg_le_pi
      (fanVec q v (dartHead d) / fanVec q v (dartHead (g 0)))
    rw [← ha] at h1 h2
    by_cases hs : 0 ≤ a
    · exact ⟨a, hs, by linarith, rfl⟩
    · refine ⟨a + 2 * Real.pi, by linarith, by linarith [not_le.1 hs], ?_⟩
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨j, hj, h1, h2⟩ := fan_locate (fanSum q v g) x (by simpa [fanSum] using hx0) r
    (by rw [hfull]; exact hx1)
  have hA := fanAngle_mem hV hd
  set m := min (fanAngle q v d) (fanSum q v g (j + 1) - x) with hm
  have hpos : 0 < m := lt_min hA.1 (by linarith)
  have hm1 : m ≤ fanAngle q v d := min_le_left _ _
  have hm2 : m ≤ fanSum q v g (j + 1) - x := min_le_right _ _
  have hs1 := fan_walk_sector hV h0 hg hj.le (ψ := x + m / 2) (by linarith) (by linarith)
  have hs2 := inSector_of_turn hV hd (inv_pos.2 hρ) (half_pos hpos)
    (by linarith : m / 2 < fanAngle q v d)
  have hsame : ((ρ⁻¹ : ℝ) : ℂ) * fanVec q v (dartHead d) *
      Complex.exp ((m / 2 : ℝ) * Complex.I) =
      fanVec q v (dartHead (g 0)) * Complex.exp ((x + m / 2 : ℝ) * Complex.I) := by
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    rw [e]
    push_cast
    rw [add_mul, Complex.exp_add, hx]
    field_simp
  rw [hsame] at hs2
  exact ⟨j, hj, fan_disjoint hV (fan_walk_tail h0 hg j hj.le) hd hs1 hs2⟩
lemma fan_cycle (hV : IsValidTri q B F) {v : Fin n} {g : ℕ → FaceDart F}
    (h0 : dartTail (g 0) = v) (hg : ∀ j, FanStep (g j) (g (j + 1))) :
    ∃ p, fanSum q v g p = 2 * Real.pi ∧ (∀ i < p, ∀ j < p, g i = g j → i = j) ∧
      ∀ d : FaceDart F, dartTail d = v → ∃ j < p, g j = d := by
  classical
  have cancel : ∀ i k, g i = g (i + k) → g 0 = g k := by
    intro i
    induction i with
    | zero => intro k h; rwa [zero_add] at h
    | succ i ih =>
      intro k h
      refine ih k (fanStep_left_unique hV (hg i) ?_)
      rw [h, Nat.add_right_comm]
      exact hg (i + k)
  have hex : ∃ p, 0 < p ∧ g 0 = g p := by
    obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite g
    rcases Nat.lt_or_ge i j with hij | hij
    · refine ⟨j - i, by omega, cancel i _ ?_⟩
      rwa [Nat.add_sub_cancel' hij.le]
    · refine ⟨i - j, by omega, cancel j _ ?_⟩
      rw [Nat.add_sub_cancel' hij]
      exact h.symm
  obtain ⟨hp, hret⟩ := Nat.find_spec hex
  have hmin : ∀ k, 0 < k → k < Nat.find hex → g 0 ≠ g k := fun k hk hk' h =>
    Nat.find_min hex hk' ⟨hk, h⟩
  generalize Nat.find hex = p at hp hret hmin
  have hfull : fanSum q v g p = 2 * Real.pi := by
    have hle : fanSum q v g p ≤ 2 * Real.pi := by
      have h := fan_walk_le hV (r := p - 1) h0 (fun j _ => hg j) (fun j hj h => by
        by_contra hj0
        exact hmin j (Nat.pos_of_ne_zero hj0) (by omega) h.symm)
      rwa [Nat.sub_add_cancel hp] at h
    have hpos : 0 < fanSum q v g p := by
      refine Finset.sum_pos (fun j _ => ?_) (Finset.nonempty_range_iff.2 hp.ne')
      exact (fanAngle_mem hV (fan_walk_tail h0 (r := j) (fun i _ => hg i) j le_rfl)).1
    obtain ⟨ρ, hρ, e⟩ := fan_walk_head hV h0 (r := p) (fun j _ => hg j) p le_rfl
    rw [← hret] at e
    have hz := (fanVec_ne hV h0).1
    have h1 : (ρ : ℂ) * Complex.exp (fanSum q v g p * Complex.I) = 1 := by
      refine mul_right_cancel₀ hz ?_
      rw [one_mul, mul_right_comm]
      exact e.symm
    have hρ1 : ρ = 1 := by
      have := congrArg norm h1
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hρ.le] at this
    rw [hρ1, Complex.ofReal_one, one_mul, Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hk' : fanSum q v g p = k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simpa using this
    have hπ := Real.pi_pos
    have hk0 : (0 : ℝ) < k := by
      rw [hk'] at hpos
      exact pos_of_mul_pos_left hpos (by positivity)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 0 < k by exact_mod_cast hk0)
    refine le_antisymm hle ?_
    rw [hk']
    nlinarith
  refine ⟨p, hfull, ?_, fun d hd => fan_walk_cover hV h0 (fun j _ => hg j) hfull hd⟩
  have aux : ∀ i j, i < j → j < p → g i ≠ g j := by
    intro i j hij hj h
    refine hmin (j - i) (by omega) (by omega) (cancel i _ ?_)
    rwa [Nat.add_sub_cancel' hij.le]
  intro i hi j hj h
  rcases lt_trichotomy i j with hl | hl | hl
  · exact absurd h (aux i j hl hj)
  · exact hl
  · exact absurd h.symm (aux j i hl hi)
lemma fan_total (hV : IsValidTri q B F) {v : Fin n} {g : ℕ → FaceDart F} {p : ℕ}
    (htail : ∀ j < p, dartTail (g j) = v) (hinj : ∀ i < p, ∀ j < p, g i = g j → i = j)
    (hall : ∀ d : FaceDart F, dartTail d = v → ∃ j < p, g j = d) :
    ∑ d : FaceDart F with dartTail d = v, tailAngle q d = radToDeg (fanSum q v g p) := by
  classical
  have himg : Finset.univ.filter (fun d : FaceDart F => dartTail d = v) =
      (Finset.range p).image g := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_range]
    constructor
    · exact hall d
    · rintro ⟨j, hj, rfl⟩
      exact htail j hj
  rw [himg, Finset.sum_image (fun i hi j hj h =>
    hinj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) h),
    Finset.sum_congr rfl (fun j hj => fan_tailAngle hV (htail j (Finset.mem_range.1 hj)))]
  unfold radToDeg fanSum
  rw [Finset.sum_mul, Finset.sum_div]
theorem interiorFan : InteriorFan := by
  classical
  intro n q B F hV v hB
  have key : ∀ d : FaceDart F, dartTail d = v → ∃ g : ℕ → FaceDart F, g 0 = d ∧
      (∀ j, FanStep (g j) (g (j + 1))) := by
    intro d hd
    have hnext : ∀ e : FaceDart F, dartTail e = v → ∃ e', FanStep e e' := fun e he =>
      fanStep_exists hV e (fun h => (hB _ h).2 he)
    let next : {e : FaceDart F // dartTail e = v} → {e : FaceDart F // dartTail e = v} :=
      fun e => ⟨(hnext e.1 e.2).choose,
        (fanStep_iff.1 (hnext e.1 e.2).choose_spec).1.trans e.2⟩
    refine ⟨fun j => (next^[j] ⟨d, hd⟩).1, rfl, fun j => ?_⟩
    simp only [Function.iterate_succ_apply']
    exact (hnext _ (next^[j] ⟨d, hd⟩).2).choose_spec
  constructor
  · intro d d' hd hd'
    obtain ⟨g, g0, hg⟩ := key d hd
    obtain ⟨p, -, -, hall⟩ := fan_cycle hV (g0 ▸ hd) hg
    obtain ⟨j, -, hj⟩ := hall d' hd'
    exact ⟨j, g, g0, hj, fun i _ => hg i⟩
  · rintro ⟨d, hd⟩
    obtain ⟨g, g0, hg⟩ := key d hd
    have h0 : dartTail (g 0) = v := g0 ▸ hd
    obtain ⟨p, hfull, hinj, hall⟩ := fan_cycle hV h0 hg
    rw [fan_total hV (fun j _ => fan_walk_tail h0 (r := j) (fun i _ => hg i) j le_rfl)
      hinj hall, hfull]
    unfold radToDeg
    field_simp
    ring
lemma fan_boundary_walk (hV : IsValidTri q B F) {a v b : Fin n} (ha : (a, v) ∈ B)
    (hb : (v, b) ∈ B) (hB : ∀ e ∈ B, (e.1 = v → e.2 = b) ∧ (e.2 = v → e.1 = a)) :
    ∃ (r : ℕ) (g : ℕ → FaceDart F), dartEdge (g 0) = (v, b) ∧ dartOpp (g r) = a ∧
      (∀ j < r, FanStep (g j) (g (j + 1))) ∧ (∀ i ≤ r, ∀ j ≤ r, g i = g j → i = j) ∧
      (∀ d : FaceDart F, dartTail d = v → ∃ j ≤ r, g j = d) := by
  classical
  obtain ⟨t, ⟨ht, hbt⟩, -⟩ := (validTri_bdy_unique_face hV hb).1
  obtain ⟨d0, -, hd0⟩ := exists_dart_of_mem_triEdges ht hbt
  have h0 : dartTail d0 = v := congrArg Prod.fst hd0
  have hh0 : dartHead d0 = b := congrArg Prod.snd hd0
  have hnob : ∀ d : FaceDart F, dartTail d = v → dartOpp d ≠ b := by
    intro d hd h
    have hm := dartEdge_mem_triEdges ((dartFnext F).symm d)
    rw [fan_prev_edge, hd, h] at hm
    exact (validTri_bdy_unique_face hV hb).2 _ ((dartFnext F).symm d).1.2 hm
  have honea : ∀ d d' : FaceDart F, dartTail d = v → dartTail d' = v → dartOpp d = a →
      dartOpp d' = a → d = d' := by
    intro d d' hd hd' h h'
    exact (dartFnext F).symm.injective (dartEdge_injective hV (by
      rw [fan_prev_edge, fan_prev_edge, hd, hd', h, h']))
  have hnext : ∀ d : FaceDart F, dartTail d = v → dartOpp d ≠ a → ∃ e, FanStep d e := by
    intro d hd h
    refine fanStep_exists hV d fun hm => h ?_
    exact (hB _ hm).2 hd
  let next : FaceDart F → FaceDart F := fun d =>
    if h : ∃ e, FanStep d e then h.choose else d
  have hstep : ∀ d : FaceDart F, dartTail d = v → dartOpp d ≠ a → FanStep d (next d) := by
    intro d hd h
    simp only [next, dif_pos (hnext d hd h)]
    exact (hnext d hd h).choose_spec
  let g : ℕ → FaceDart F := fun j => next^[j] d0
  have hgs : ∀ j, g (j + 1) = next (g j) := fun j => Function.iterate_succ_apply' _ _ _
  have hex : ∃ r, dartOpp (g r) = a := by
    by_contra hne
    push Not at hne
    have hg : ∀ j, FanStep (g j) (g (j + 1)) := by
      intro j
      have htj : dartTail (g j) = v := by
        induction j with
        | zero => exact h0
        | succ j ih =>
          rw [hgs]
          exact (fanStep_iff.1 (hstep _ ih (hne j))).1.trans ih
      rw [hgs]
      exact hstep _ htj (hne j)
    obtain ⟨p, -, -, hall⟩ := fan_cycle hV (g := g) h0 hg
    obtain ⟨t', ⟨ht', hat⟩, -⟩ := (validTri_bdy_unique_face hV ha).1
    obtain ⟨d1, -, hd1⟩ := exists_dart_of_mem_triEdges ht' hat
    have hd2 := fan_prev_edge (dartFnext F d1)
    rw [Equiv.symm_apply_apply, hd1] at hd2
    obtain ⟨j, -, hj⟩ := hall (dartFnext F d1) (congrArg Prod.snd hd2).symm
    exact hne j (hj ▸ (congrArg Prod.fst hd2).symm)
  obtain ⟨r, hr, hmin⟩ : ∃ r, dartOpp (g r) = a ∧ ∀ j < r, dartOpp (g j) ≠ a :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have htail : ∀ j ≤ r, dartTail (g j) = v := by
    intro j
    induction j with
    | zero => exact fun _ => h0
    | succ j ih =>
      intro hj
      have ht' := ih (Nat.le_of_succ_le hj)
      rw [hgs]
      exact (fanStep_iff.1 (hstep _ ht' (hmin j hj))).1.trans ht'
  have hg : ∀ j < r, FanStep (g j) (g (j + 1)) := by
    intro j hj
    rw [hgs]
    exact hstep _ (htail j hj.le) (hmin j hj)
  have hfirst : ∀ d : FaceDart F, dartTail d = v → ¬ FanStep d (g 0) := fun d hd h =>
    hnob d hd ((fanStep_iff.1 h).2.symm.trans hh0)
  have aux : ∀ i j, i < j → j ≤ r → g i ≠ g j := by
    intro i
    induction i with
    | zero =>
      intro j hij hj h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact hfirst (g k) (htail k (by omega)) (h ▸ hg k (by omega))
    | succ i ih =>
      intro j hij hj h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      refine ih k (by omega) (by omega) (fanStep_left_unique hV (hg i (by omega)) ?_)
      rw [h]
      exact hg k (by omega)
  refine ⟨r, g, hd0, hr, hg, ?_, fun d hd => ?_⟩
  · intro i hi j hj h
    rcases lt_trichotomy i j with hl | hl | hl
    · exact absurd h (aux i j hl hj)
    · exact hl
    · exact absurd h.symm (aux j i hl hi)
  by_contra hoff
  push Not at hoff
  let Off : FaceDart F → Prop := fun e => dartTail e = v ∧ ∀ j ≤ r, g j ≠ e
  have hoffa : ∀ e, Off e → dartOpp e ≠ a := fun e he h =>
    he.2 r le_rfl (honea _ _ (htail r le_rfl) he.1 hr h)
  have hoffn : ∀ e, Off e → Off (next e) := by
    intro e he
    have hs := hstep e he.1 (hoffa e he)
    refine ⟨(fanStep_iff.1 hs).1.trans he.1, fun j hj h => ?_⟩
    rw [← h] at hs
    cases j with
    | zero => exact hfirst e he.1 hs
    | succ k => exact he.2 k (by omega) (fanStep_left_unique hV (hg k hj) hs)
  have horb : ∀ j, Off (next^[j] d) := by
    intro j
    induction j with
    | zero => exact ⟨hd, hoff⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hoffn _ ih
  obtain ⟨p, -, -, hall⟩ := fan_cycle hV (g := fun j => next^[j] d) (v := v) hd (fun j => by
    simp only [Function.iterate_succ_apply']
    exact hstep _ (horb j).1 (hoffa _ (horb j)))
  obtain ⟨j, -, hj⟩ := hall d0 h0
  exact (horb j).2 0 (Nat.zero_le r) hj.symm
theorem boundaryFan : BoundaryFan := by
  intro n q B F hV a v b ha hb hB
  obtain ⟨r, g, hg0, hr, hg, hinj, hall⟩ := fan_boundary_walk hV ha hb hB
  have h0 : dartTail (g 0) = v := congrArg Prod.fst hg0
  have hh0 : dartHead (g 0) = b := congrArg Prod.snd hg0
  have htail := fan_walk_tail h0 hg
  have htot : ∑ d : FaceDart F with dartTail d = v, tailAngle q d =
      radToDeg (fanSum q v g (r + 1)) := by
    refine fan_total hV (fun j hj => htail j (by omega))
      (fun i hi j hj h => hinj i (by omega) j (by omega) h) (fun d hd => ?_)
    obtain ⟨j, hj, h⟩ := hall d hd
    exact ⟨j, by omega, h⟩
  have hle : fanSum q v g (r + 1) ≤ 2 * Real.pi :=
    fan_walk_le hV h0 hg (fun j hj h => hinj j hj 0 (Nat.zero_le r) h)
  have hpos : 0 < fanSum q v g (r + 1) :=
    Finset.sum_pos (fun j hj => (fanAngle_mem hV (htail j
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))).1) (Finset.nonempty_range_iff.2 (by omega))
  refine ⟨r, g, hg0, by rw [fan_prev_edge, hr, htail r le_rfl], hg, hall, hinj, ?_, ?_⟩
  · rw [htot]
    unfold radToDeg
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  have hzb : fanVec q v b ≠ 0 := hh0 ▸ (fanVec_ne hV h0).1
  have hza : fanVec q v a ≠ 0 := hr ▸ (fanVec_ne hV (htail r le_rfl)).2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, fanSum q v g (r + 1) =
      Complex.arg (fanVec q v a / fanVec q v b) + k * (2 * Real.pi) := by
    obtain ⟨ρ, hρ, e⟩ := fan_walk_head hV h0 hg r le_rfl
    have ht := htail r le_rfl
    obtain ⟨σ, hσ, e'⟩ := fan_polar (fanVec_ne hV ht).1 (fanVec_ne hV ht).2
    change _ = _ * _ * Complex.exp (fanAngle q v (g r) * Complex.I) at e'
    rw [hh0] at e
    rw [hr] at e'
    have hquot : fanVec q v a / fanVec q v b =
        ((σ * ρ : ℝ) : ℂ) * Complex.exp (fanSum q v g (r + 1) * Complex.I) := by
      rw [div_eq_iff hzb, e', e, fanSum, fanSum, Finset.sum_range_succ]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring
    have harg := congrArg (fun z : ℂ => ((Complex.arg z : ℝ) : Real.Angle)) hquot
    rw [Complex.arg_real_mul _ (mul_pos hσ hρ), Complex.arg_exp_mul_I,
      Real.Angle.coe_toIocMod] at harg
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 harg.symm
    exact ⟨k, by linarith⟩
  have hdet : det2 (q b - q v) (q a - q v) < 0 ↔
      Complex.arg (fanVec q v a / fanVec q v b) < 0 := by
    have e : (fanVec q v a / fanVec q v b).im =
        det2 (q b - q v) (q a - q v) / Complex.normSq (fanVec q v b) := by
      rw [fan_det]
      simp [Complex.div_im, Complex.mul_im]
      ring
    rw [Complex.arg_neg_iff, e, div_lt_iff₀ (Complex.normSq_pos.2 hzb), zero_mul]
  rw [htot, fan_angleDeg hzb hza, hk]
  have hπ := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg (fanVec q v a / fanVec q v b)
  have h2 := Complex.arg_le_pi (fanVec q v a / fanVec q v b)
  by_cases hs : det2 (q b - q v) (q a - q v) < 0
  · have hs' := hdet.1 hs
    have hk1 : 1 ≤ k := by
      by_contra h
      have : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
      nlinarith
    obtain ⟨s, hs2⟩ : ∃ s : ℕ, (s : ℤ) = k - 1 := ⟨(k - 1).toNat, by omega⟩
    have hs3 : (s : ℝ) = k - 1 := by exact_mod_cast hs2
    refine ⟨s, ?_⟩
    rw [if_pos hs, abs_of_neg hs', hs3]
    unfold radToDeg
    field_simp
    ring
  · have hs' := not_lt.1 (mt hdet.2 hs)
    have hk0 : 0 ≤ k := by
      by_contra h
      have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith
    obtain ⟨s, hs2⟩ : ∃ s : ℕ, (s : ℤ) = k := ⟨k.toNat, by omega⟩
    have hs3 : (s : ℝ) = k := by exact_mod_cast hs2
    refine ⟨s, ?_⟩
    rw [if_neg hs, abs_of_nonneg hs', hs3]
    unfold radToDeg
    field_simp
    ring
end ErdosOler.Disk
end
section
namespace ErdosOler.Split
open scoped BigOperators
open Finset OMA.S_wp_erdos_oler_conjecture
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Close1B ErdosOler.Foundations.F1
open ErdosOler.Structure ErdosOler.Disk ErdosOler.Metric
lemma jf_side {k s : ℕ} [NeZero (s * k)] (hs : s = 3 ∨ s = 4) :
    ∃ (J τ : ℕ → ℕ), (∀ i : ZMod (s * k), jf k s i = J (i.val / k)) ∧ (∀ a, J a < 6) ∧
      (∀ a < s, τ a ≤ 2 ∧ (J ((a + 1) % s) + 6 - J a) % 6 = τ a) ∧
      ∑ a ∈ Finset.range s, τ a = 6 := by
  rcases hs with rfl | rfl
  · refine ⟨fun a => if a < 3 then 2 * a else 0, fun _ => 2, fun i => ?_, fun a => ?_, ?_, ?_⟩
    · have h : i.val / k < 3 := Nat.div_lt_of_lt_mul ((ZMod.val_lt i).trans_eq (Nat.mul_comm _ _))
      simp [jf, h]
    · dsimp only; split_ifs <;> omega
    · intro a ha
      interval_cases a <;> simp
    · simp
  · refine ⟨fun a => [0, 1, 3, 4].getD a 0, fun a => [1, 2, 1, 2].getD a 0, fun i => ?_,
      fun a => ?_, ?_, ?_⟩
    · simp [jf]
    · rcases a with _ | _ | _ | _ | a <;> simp
    · intro a ha
      interval_cases a <;> simp
    · simp [Finset.sum_range_succ]
lemma patch_exists {k n s : ℕ} [NeZero (s * k)] (hk : 3 ≤ k)
    (hs : s = 3 ∧ 2 * n = k * (k + 3) ∨ s = 4 ∧ n = k * (k + 2)) :
    ∃ (patch : Finset (Eisenstein × ZMod 6)) (threshold : ℕ)
      (b : Fin (s * k) → Eisenstein × ZMod 6),
      IsHexPatch patch ∧ (∀ R ≥ threshold, patch ⊆ stdTriangleDarts R) ∧
      (∀ R ≥ threshold, ∀ p ∈ stdTriangleBoundary R, p ∉ patch ∧ stdRev p ∉ patch) ∧
      patch.card + 3 * (s * k) = 6 * n ∧ (Function.Injective fun i => (b i).1) ∧
      (∀ i, b i ∈ patch ∧ stdRev (b i) ∉ patch) ∧
      (∀ x ∈ patch, stdRev x ∉ patch → ∃ i, b i = x) ∧
      (∀ i j : Fin (s * k), j.val = (i.val + 1) % (s * k) →
        (b j).1 = (b i).1 + Eisenstein.rot (b i).2) ∧
      ∀ i : Fin (s * k), (b i).2 = (jf k s (i.val : ZMod (s * k)) : ZMod 6) := by
  have hk0 : 0 < k := by omega
  have hval : ∀ i : Fin (s * k), ((i.val : ZMod (s * k))).val = i.val := fun i =>
    ZMod.val_natCast_of_lt i.isLt
  rcases hs with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · refine ⟨triPatchDarts k, k + 3, triPatchBdyFun k, ?_,
      fun R hR => (shifted_stdTriangle_sub_and_disj k R hR).1,
      fun R hR => (shifted_stdTriangle_sub_and_disj k R hR).2, ?_, triPatch_tail_inj k,
      triPatchBdyFun_mem k, ?_, triPatch_next k, ?_⟩
    · obtain ⟨a, a', b, b', c, c', h⟩ := stdTriangle_hex k
      refine ⟨a + 1, a' + 1, b + 1, b' + 1, c + 2, c' + 2, fun z d => ?_⟩
      rw [mem_triPatchDarts_iff, ← mem_stdTriangleDarts, h]
      have hshift : ∀ w : Eisenstein, InHex a a' b b' c c' (w - ⟨1, 1⟩) ↔
          InHex (a + 1) (a' + 1) (b + 1) (b' + 1) (c + 2) (c' + 2) w := by
        intro w
        simp only [InHex, Eisenstein.sub_re, Eisenstein.sub_im]
        omega
      simp only [sub_add_eq_add_sub, hshift]
    · rw [triPatchDarts_card]
      nlinarith
    · intro x hx hx'
      refine ⟨(triPatchBdyEquiv k).symm ⟨x, hx, hx'⟩, ?_⟩
      exact congrArg Subtype.val ((triPatchBdyEquiv k).apply_symm_apply ⟨x, hx, hx'⟩)
    · intro i
      have h1 : i.val / k < 1 ↔ i.val < 1 * k := Nat.div_lt_iff_lt_mul hk0
      have h2 : i.val / k < 2 ↔ i.val < 2 * k := Nat.div_lt_iff_lt_mul hk0
      have h3 : i.val / k < 3 := Nat.div_lt_of_lt_mul (i.isLt.trans_eq (Nat.mul_comm _ _))
      simp only [jf, hval, if_true]
      unfold triPatchBdyFun
      split_ifs with c1 c2
      · have : i.val / k = 0 := Nat.div_eq_of_lt c1
        rw [this]; rfl
      · have : i.val / k = 1 := by
          have := h2.mpr c2
          have e1 : ¬ i.val / k < 1 := fun h => by have := h1.mp h; omega
          omega
        rw [this]; rfl
      · have : i.val / k = 2 := by
          have e2 : ¬ i.val / k < 2 := fun h => c2 (h2.mp h)
          omega
        rw [this]; rfl
  ·
    have hm : 0 < 4 * k := by omega
    set σ : Fin (4 * k) → Fin (4 * k) := fun i => ⟨(i.val + 3 * k) % (4 * k), Nat.mod_lt _ hm⟩
      with hσ
    have hσv : ∀ i, (σ i).val = if i.val < k then i.val + 3 * k else i.val - k := by
      intro i
      have := i.isLt
      simp only [hσ]
      split_ifs
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have hσinj : Function.Injective σ := by
      intro i j h
      have h' := congrArg Fin.val h
      rw [hσv, hσv] at h'
      have := i.isLt
      have := j.isLt
      apply Fin.ext
      split_ifs at h' <;> omega
    refine ⟨rhPatch k, 2 * k + 3, fun i => rhBdyFun k (σ i), rhPatch_hex k,
      fun R hR => (shifted_stdRhombus_sub_and_disj k R hR).1,
      fun R hR => (shifted_stdRhombus_sub_and_disj k R hR).2, ?_,
      (rhBdy_tail_inj k).comp hσinj, fun i => rhBdy_mem k _, ?_, ?_, ?_⟩
    · rw [rhPatch, shiftedPatch_card, stdRhombusDarts_card]
      nlinarith
    · intro x hx hx'
      obtain ⟨i, hi⟩ := rhBdy_surj k x hx hx'
      obtain ⟨j, hj⟩ := Finite.surjective_of_injective hσinj i
      exact ⟨j, by change rhBdyFun k (σ j) = x; rw [hj, hi]⟩
    · intro i j h
      refine rhBdy_next k (σ i) (σ j) ?_
      simp only [hσ, h, Nat.mod_add_mod]
      congr 1
      omega
    · intro i
      have hlt : (σ i).val / k < 4 :=
        Nat.div_lt_of_lt_mul ((σ i).isLt.trans_eq (Nat.mul_comm _ _))
      rw [rhBdy_dir k (σ i) ⟨_, hlt⟩ rfl]
      have h4 : i.val / k < 4 := Nat.div_lt_of_lt_mul (i.isLt.trans_eq (Nat.mul_comm _ _))
      have hd : (σ i).val / k = (i.val / k + 3) % 4 := by
        rw [hσv]
        split_ifs with c
        · rw [Nat.add_mul_div_right _ _ hk0, Nat.div_eq_of_lt c]
        · have h1 : 1 ≤ i.val / k := (Nat.le_div_iff_mul_le hk0).mpr (by omega)
          have h2 := Nat.div_eq_sub_div hk0 (show k ≤ i.val by omega)
          omega
      have h3 : (⟨(σ i).val / k, hlt⟩ : Fin 4) =
          ⟨(i.val / k + 3) % 4, Nat.mod_lt _ (by norm_num)⟩ := Fin.ext hd
      simp only [jf, hval, if_neg (show ¬ (4 : ℕ) = 3 by norm_num), h3]
      have key : ∀ a < 4, (![1, 3, 4, 0] : Fin 4 → ZMod 6)
          ⟨(a + 3) % 4, Nat.mod_lt _ (by norm_num)⟩ = ((([0, 1, 3, 4].getD a 0 : ℕ)) : ZMod 6) := by
        decide
      exact key _ h4
end ErdosOler.Split
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open ErdosOler.M2
variable {n : ℕ} (q : Fin n → P2)
private def area (a b c : Fin n) : ℝ := det2 (q b - q a) (q c - q a)
private def heightAt (w : Fin n → ℝ) (a b c : Fin n) (p : P2) (z : ℝ) : ℝ :=
  area q a b c * z - (det2 (q b - p) (q c - p) * w a + det2 (q c - p) (q a - p) * w b +
    det2 (q a - p) (q b - p) * w c)
private def height (w : Fin n → ℝ) (a b c x : Fin n) : ℝ := heightAt q w a b c (q x) (w x)
private def Lower (w : Fin n → ℝ) (a b c : Fin n) : Prop :=
  0 < area q a b c ∧ ∀ x, 0 ≤ height q w a b c x
private def Generic (w : Fin n → ℝ) : Prop :=
  ∀ a b c x, area q a b c ≠ 0 → x ≠ a → x ≠ b → x ≠ c → height q w a b c x ≠ 0
private lemma area_cycle (a b c : Fin n) : area q b c a = area q a b c := by
  simp only [area, det2, p2_sub_zero, p2_sub_one]; ring
private lemma area_swap (a b c : Fin n) : area q b a c = -area q a b c := by
  simp only [area, det2, p2_sub_zero, p2_sub_one]; ring
private lemma height_cycle (w : Fin n → ℝ) (a b c x : Fin n) :
    height q w b c a x = height q w a b c x := by
  simp only [height, heightAt, area, det2, p2_sub_zero, p2_sub_one]; ring
private lemma height_swap (w : Fin n → ℝ) (a b c x : Fin n) :
    height q w b a c x = -height q w a b c x := by
  simp only [height, heightAt, area, det2, p2_sub_zero, p2_sub_one]; ring
private lemma height_exchange (w : Fin n → ℝ) (a b c d : Fin n) :
    height q w a b d c = -height q w a b c d := by
  simp only [height, heightAt, area, det2, p2_sub_zero, p2_sub_one]; ring
private lemma height_corner (w : Fin n → ℝ) (a b c x : Fin n) (h : x = a ∨ x = b ∨ x = c) :
    height q w a b c x = 0 := by
  rcases h with rfl | rfl | rfl <;>
  · simp only [height, heightAt, area, det2, p2_sub_zero, p2_sub_one]; ring
private lemma height_pluecker (w : Fin n → ℝ) (a b c d y : Fin n) :
    area q b a c * height q w b a d y =
      area q b a d * height q w b a c y - area q b a y * height q w b a c d := by
  simp only [height, heightAt, area, det2, p2_sub_zero, p2_sub_one]; ring
private lemma corner_of_height_eq_zero {w : Fin n → ℝ} (hg : Generic q w) {a b c x : Fin n}
    (hs : area q a b c ≠ 0) (h : height q w a b c x = 0) : x = a ∨ x = b ∨ x = c := by
  by_contra hc
  simp only [not_or] at hc
  exact hg a b c x hs hc.1 hc.2.1 hc.2.2 h
private lemma Lower.cycle {w : Fin n → ℝ} {a b c : Fin n} (h : Lower q w a b c) :
    Lower q w b c a :=
  ⟨by rw [area_cycle]; exact h.1, fun x => by rw [height_cycle]; exact h.2 x⟩
private lemma Lower.unique {w : Fin n → ℝ} (hg : Generic q w) {a b c d : Fin n}
    (hc : Lower q w a b c) (hd : Lower q w a b d) : c = d := by
  by_contra hne
  have hdc := tri_distinct_of_det2_pos hd.1
  have h0 : height q w a b c d = 0 := by
    have h1 := hc.2 d
    have h2 := hd.2 c
    rw [height_exchange] at h2
    linarith
  rcases corner_of_height_eq_zero q hg hc.1.ne' h0 with h | h | h
  · exact hdc.2.2 h.symm
  · exact hdc.2.1 h.symm
  · exact hne h.symm
private lemma Lower.neighbour {w : Fin n → ℝ} {a b c x : Fin n} (h : Lower q w a b c)
    (hx : area q a b x < 0) : ∃ d, Lower q w b a d := by
  have hbac : area q b a c < 0 := by rw [area_swap]; linarith [h.1]
  have hc : ∀ y, height q w b a c y ≤ 0 := fun y => by
    rw [height_swap]; linarith [h.2 y]
  set S := Finset.univ.filter fun y => 0 < area q b a y with hS
  have hne : S.Nonempty := ⟨x, by
    rw [hS, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [area_swap]; linarith⟩⟩
  obtain ⟨d, hd, hmax⟩ :=
    S.exists_max_image (fun y => height q w b a c y / area q b a y) hne
  have hbad : 0 < area q b a d := (Finset.mem_filter.mp hd).2
  refine ⟨d, hbad, fun y => ?_⟩
  have key := height_pluecker q w a b c d y
  have hrhs : area q b a d * height q w b a c y - area q b a y * height q w b a c d ≤ 0 := by
    rcases lt_or_ge 0 (area q b a y) with hy | hy
    · have hm := hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
      rw [div_le_div_iff₀ hy hbad] at hm
      linarith
    · have h1 := mul_nonpos_of_nonneg_of_nonpos hbad.le (hc y)
      have h2 := mul_nonneg_of_nonpos_of_nonpos hy (hc d)
      linarith
  rw [← key] at hrhs
  by_contra hneg
  exact absurd hrhs (not_le.mpr (mul_pos_of_neg_of_neg hbac (not_le.mp hneg)))
private lemma heightAt_comb (w : Fin n → ℝ) (a b c : Fin n) (x y z : Fin n) (α β γ : ℝ)
    (hs : α + β + γ = 1) :
    heightAt q w a b c (α • q x + β • q y + γ • q z) (α * w x + β * w y + γ * w z) =
      α * height q w a b c x + β * height q w a b c y + γ * height q w a b c z := by
  obtain rfl : γ = 1 - α - β := by linarith
  simp only [height, heightAt, area, det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one,
    PiLp.smul_apply, smul_eq_mul]
  ring
private lemma heightAt_sub (w : Fin n → ℝ) (a b c : Fin n) (p : P2) (z z' : ℝ) :
    heightAt q w a b c p z - heightAt q w a b c p z' = area q a b c * (z - z') := by
  simp only [heightAt]; ring
private lemma Lower.corners_of_common {w : Fin n → ℝ} (hg : Generic q w)
    {a b c a' b' c' : Fin n} (h : Lower q w a b c) (h' : Lower q w a' b' c') {p : P2}
    (hp : openTriPt (q a) (q b) (q c) p) (hp' : openTriPt (q a') (q b') (q c') p) :
    (a' = a ∨ a' = b ∨ a' = c) ∧ (b' = a ∨ b' = b ∨ b' = c) ∧
      (c' = a ∨ c' = b ∨ c' = c) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, hpe⟩ := openTriPt_barycentric h.1 hp
  obtain ⟨α', β', γ', hα', hβ', hγ', hs', hpe'⟩ := openTriPt_barycentric h'.1 hp'
  set z := α * w a + β * w b + γ * w c with hz
  set z' := α' * w a' + β' * w b' + γ' * w c' with hz'
  have h0 : heightAt q w a b c p z = 0 := by
    rw [hpe, hz, heightAt_comb q w a b c a b c α β γ hs,
      height_corner q w a b c a (by simp), height_corner q w a b c b (by simp),
      height_corner q w a b c c (by simp)]
    ring
  have h0' : heightAt q w a' b' c' p z' = 0 := by
    rw [hpe', hz', heightAt_comb q w a' b' c' a' b' c' α' β' γ' hs',
      height_corner q w a' b' c' a' (by simp), height_corner q w a' b' c' b' (by simp),
      height_corner q w a' b' c' c' (by simp)]
    ring
  have h1 : heightAt q w a b c p z' = α' * height q w a b c a' + β' * height q w a b c b' +
      γ' * height q w a b c c' := by
    rw [hpe', hz', heightAt_comb q w a b c a' b' c' α' β' γ' hs']
  have h2 : heightAt q w a' b' c' p z = α * height q w a' b' c' a + β * height q w a' b' c' b +
      γ * height q w a' b' c' c := by
    rw [hpe, hz, heightAt_comb q w a' b' c' a b c α β γ hs]
  have n1 := mul_nonneg hα'.le (h.2 a')
  have n2 := mul_nonneg hβ'.le (h.2 b')
  have n3 := mul_nonneg hγ'.le (h.2 c')
  have e1 : area q a b c * (z' - z) = heightAt q w a b c p z' := by
    rw [← heightAt_sub q w a b c p, h0, sub_zero]
  have e2 : area q a' b' c' * (z - z') = heightAt q w a' b' c' p z := by
    rw [← heightAt_sub q w a' b' c' p, h0', sub_zero]
  have z1 : 0 ≤ z' - z := by
    refine nonneg_of_mul_nonneg_right ?_ h.1
    rw [e1, h1]; linarith
  have z2 : 0 ≤ z - z' := by
    refine nonneg_of_mul_nonneg_right ?_ h'.1
    rw [e2, h2]
    have := mul_nonneg hα.le (h'.2 a)
    have := mul_nonneg hβ.le (h'.2 b)
    have := mul_nonneg hγ.le (h'.2 c)
    linarith
  have hzz : z' - z = 0 := by linarith
  rw [hzz, mul_zero, h1] at e1
  refine ⟨corner_of_height_eq_zero q hg h.1.ne' ?_, corner_of_height_eq_zero q hg h.1.ne' ?_,
    corner_of_height_eq_zero q hg h.1.ne' ?_⟩
  · have : α' * height q w a b c a' = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hα'.ne'
  · have : β' * height q w a b c b' = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hβ'.ne'
  · have : γ' * height q w a b c c' = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hγ'.ne'
private lemma exists_off_line (hnc : ∃ i j k, det2 (q j - q i) (q k - q i) ≠ 0)
    {v b : Fin n} (hne : q b ≠ q v) : ∃ x, area q v b x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i, j, k, h⟩ := hnc
  have hi := hcon i
  have hj := hcon j
  have hk := hcon k
  simp only [area, det2, p2_sub_zero, p2_sub_one] at hi hj hk h
  apply hne
  apply p2_ext
  · have : (q b 0 - q v 0) * ((q j 0 - q i 0) * (q k 1 - q i 1) -
        (q j 1 - q i 1) * (q k 0 - q i 0)) = 0 := by
      linear_combination (q k 0 - q j 0) * hi + (q i 0 - q k 0) * hj + (q j 0 - q i 0) * hk
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h)
  · have : (q b 1 - q v 1) * ((q j 0 - q i 0) * (q k 1 - q i 1) -
        (q j 1 - q i 1) * (q k 0 - q i 0)) = 0 := by
      linear_combination (q k 1 - q j 1) * hi + (q i 1 - q k 1) * hj + (q j 1 - q i 1) * hk
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h)
private lemma exists_lower_at (hq : Function.Injective q)
    (hnc : ∃ i j k, det2 (q j - q i) (q k - q i) ≠ 0) (w : Fin n → ℝ) (v : Fin n) (g : P2)
    (hconv : ∀ x, x ≠ v → w v + dot2 g (q x - q v) < w x) :
    ∃ b c, Lower q w v b c := by
  set φ : Fin n → ℝ := fun x => w x - w v - dot2 g (q x - q v) with hφ
  have hφv : φ v = 0 := by simp [hφ, dot2]
  have hφpos : ∀ x, x ≠ v → 0 < φ x := fun x hx => by
    have := hconv x hx
    simp only [hφ]; linarith
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => by
    rcases eq_or_ne x v with rfl | hx
    · exact hφv.ge
    · exact (hφpos x hx).le
  have hx0 : ∃ x0, x0 ≠ v := by
    obtain ⟨i, j, k, h⟩ := hnc
    by_contra hcon
    push Not at hcon
    apply h
    rw [hcon i, hcon j]
    simp [det2]
  obtain ⟨x0, hx0⟩ := hx0
  set e : P2 := q x0 - q v with he
  set f1 : Fin n → ℝ := fun x => dot2 e (q x - q v) / φ x with hf1
  set S := Finset.univ.erase v with hS
  have hmemS : ∀ x, x ∈ S ↔ x ≠ v := fun x => by simp [hS]
  obtain ⟨b, hb, hbmax⟩ := S.exists_max_image f1 ⟨x0, (hmemS x0).mpr hx0⟩
  have hbv := (hmemS b).mp hb
  have hMpos : 0 < f1 b := by
    refine lt_of_lt_of_le ?_ (hbmax x0 ((hmemS x0).mpr hx0))
    refine div_pos ?_ (hφpos x0 hx0)
    have hne : q x0 - q v ≠ 0 := sub_ne_zero.mpr fun h => hx0 (hq h)
    have : 0 < ‖q x0 - q v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
    rw [norm_sq_eq] at this
    simp only [dot2, he]; nlinarith
  set M := f1 b with hM
  set r : Fin n → ℝ := fun x => φ x - dot2 e (q x - q v) / M with hr
  have hr0 : ∀ x, 0 ≤ r x := fun x => by
    rcases eq_or_ne x v with rfl | hx
    · simp [hr, hφv, dot2]
    · have h1 := hbmax x ((hmemS x).mpr hx)
      rw [hf1] at h1
      simp only at h1
      rw [div_le_iff₀ (hφpos x hx)] at h1
      simp only [hr, sub_nonneg]
      rw [div_le_iff₀ hMpos]; linarith
  have hrb : r b = 0 := by
    have h1 : M * φ b = dot2 e (q b - q v) := by
      rw [hM, hf1]
      exact div_mul_cancel₀ _ (hφpos b hbv).ne'
    simp only [hr, ← h1]
    rw [mul_div_cancel_left₀ _ hMpos.ne', sub_self]
  obtain ⟨x1, hx1⟩ := exists_off_line q hnc (v := v) (b := b) fun h => hbv (hq h)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, 0 < σ * area q v b x1 := by
    rcases lt_or_gt_of_ne hx1 with h | h
    · exact ⟨-1, by linarith⟩
    · exact ⟨1, by linarith⟩
  set d : Fin n → ℝ := fun x => σ * area q v b x with hd
  set T := Finset.univ.filter fun x => 0 < d x with hT
  have hTne : T.Nonempty := ⟨x1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩
  obtain ⟨c, hc, hcmin⟩ := T.exists_min_image (fun x => r x / d x) hTne
  have hdc : 0 < d c := (Finset.mem_filter.mp hc).2
  set τ := r c / d c with hτ
  have hτ0 : 0 ≤ τ := div_nonneg (hr0 c) hdc.le
  have hdb : d b = 0 := by
    simp only [hd, area, det2]; ring
  have hdv : d v = 0 := by
    simp only [hd, area, det2, p2_sub_zero, p2_sub_one]; ring
  have hlow : ∀ x, 0 ≤ r x - τ * d x := fun x => by
    rcases lt_or_ge 0 (d x) with h | h
    · have := hcmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [le_div_iff₀ h] at this
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos hτ0 h
      linarith [hr0 x]
  have hrc : r c - τ * d c = 0 := by
    rw [hτ, div_mul_cancel₀ _ hdc.ne', sub_self]
  have hplane : ∀ x, height q w v b c x = area q v b c * (r x - τ * d x) := by
    intro x
    have hwb : w b = w v + dot2 g (q b - q v) + dot2 e (q b - q v) / M := by
      have := hrb
      simp only [hr, hφ] at this
      linarith
    have hwc : w c = w v + dot2 g (q c - q v) + dot2 e (q c - q v) / M + τ * d c := by
      have := hrc
      simp only [hr, hφ] at this
      linarith
    have hwx : w x = w v + dot2 g (q x - q v) + dot2 e (q x - q v) / M + r x := by
      simp only [hr, hφ]; ring
    simp only [height, heightAt, hwb, hwc, hwx]
    simp only [hd, area, det2, dot2, p2_sub_zero, p2_sub_one]
    ring
  have hvbc : area q v b c ≠ 0 := fun h => by
    simp only [hd, h, mul_zero, lt_self_iff_false] at hdc
  rcases lt_or_gt_of_ne hvbc with hneg | hpos
  · have hs : area q v c b = -area q v b c := by
      simp only [area, det2]; ring
    refine ⟨c, b, by linarith, fun x => ?_⟩
    rw [← height_cycle q w v c b, height_swap, height_cycle q w v b c, hplane]
    have := mul_nonpos_of_nonpos_of_nonneg hneg.le (hlow x)
    linarith
  · exact ⟨b, c, hpos, fun x => by rw [hplane]; exact mul_nonneg hpos.le (hlow x)⟩
private lemma exists_generic (w0 : Fin n → ℝ) (g : Fin n → P2)
    (hconv : ∀ v x, x ≠ v → w0 v + dot2 (g v) (q x - q v) < w0 x) :
    ∃ w, Generic q w ∧ (∀ a b c x, height q w0 a b c x < 0 → height q w a b c x < 0) ∧
      ∀ v x, x ≠ v → w v + dot2 (g v) (q x - q v) < w x := by
  set W : ℝ → Fin n → ℝ := fun s x => w0 x + s ^ (x.val + 1) with hW
  have hWc : ∀ x, Continuous fun s => W s x := fun x => by
    simp only [hW]; fun_prop
  have hW0 : W 0 = w0 := by
    funext x; simp [hW]
  have hHc : ∀ a b c x, Continuous fun s => height q (W s) a b c x := fun a b c x => by
    have := hWc a
    have := hWc b
    have := hWc c
    have := hWc x
    simp only [height, heightAt]; fun_prop
  have h1 : ∀ᶠ s in nhds (0 : ℝ), ∀ a b c x, height q w0 a b c x < 0 →
      height q (W s) a b c x < 0 := by
    simp only [Filter.eventually_all]
    intro a b c x h
    refine (hHc a b c x).continuousAt.eventually_lt_const ?_
    change height q (W 0) a b c x < 0
    rw [hW0]; exact h
  have h2 : ∀ᶠ s in nhds (0 : ℝ), ∀ v x, x ≠ v → W s v + dot2 (g v) (q x - q v) < W s x := by
    simp only [Filter.eventually_all]
    intro v x h
    exact ((hWc v).add continuous_const).continuousAt.eventually_lt (hWc x).continuousAt
      (by change W 0 v + dot2 (g v) (q x - q v) < W 0 x; rw [hW0]; exact hconv v x h)
  have h3 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), Generic q (W s) := by
    unfold Generic
    simp only [Filter.eventually_all]
    intro a b c x hs ha hb hc
    set P : Polynomial ℝ := Polynomial.C (height q w0 a b c x) +
      Polynomial.C (area q a b c) * Polynomial.X ^ (x.val + 1) -
      (Polynomial.C (det2 (q b - q x) (q c - q x)) * Polynomial.X ^ (a.val + 1) +
        Polynomial.C (det2 (q c - q x) (q a - q x)) * Polynomial.X ^ (b.val + 1) +
        Polynomial.C (det2 (q a - q x) (q b - q x)) * Polynomial.X ^ (c.val + 1)) with hP
    have heval : ∀ s, P.eval s = height q (W s) a b c x := fun s => by
      simp only [hP, hW, height, heightAt, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    have hP0 : P ≠ 0 := fun h => by
      have hcoeff : P.coeff (x.val + 1) = area q a b c := by
        have hxa : x.val ≠ a.val := fun h => ha (Fin.ext h)
        have hxb : x.val ≠ b.val := fun h => hb (Fin.ext h)
        have hxc : x.val ≠ c.val := fun h => hc (Fin.ext h)
        simp [hP, Polynomial.coeff_X_pow, hxa, hxb, hxc]
      rw [h, Polynomial.coeff_zero] at hcoeff
      exact hs hcoeff.symm
    have hfin : {s : ℝ | P.IsRoot s}.Finite := Polynomial.finite_setOfPred_isRoot hP0
    have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s ∉ {s : ℝ | P.IsRoot s} \ {0} := by
      refine nhdsWithin_le_nhds ?_
      exact (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [hev, self_mem_nhdsWithin] with s hs' hs0
    intro h
    exact hs' ⟨by rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, heval, h], (Set.mem_Ioi.mp hs0).ne'⟩
  obtain ⟨s, hs3, hs1, hs2⟩ :=
    (h3.and (nhdsWithin_le_nhds (h1.and h2))).exists
  exact ⟨W s, hs3, hs1, hs2⟩
private lemma cos_sum_nonneg_of_liftPlane_le {A B C D : P2}
    (hs1 : 0 < det2 (B - A) (C - A)) (hs2 : 0 < det2 (A - B) (D - B))
    (hD : liftPlane A B C D ≤ normSq2 D) :
    0 ≤ cosAngle A B C + cosAngle B A D := by
  by_contra hcon
  have hcos : cosAngle A B C + cosAngle B A D < 0 := not_le.mp hcon
  obtain ⟨_, hb1, ha1⟩ := dist_pos_of_det2_pos hs1
  obtain ⟨_, hb2, ha2⟩ := dist_pos_of_det2_pos hs2
  set d1 := dist A C * dist B C
  set d2 := dist B D * dist A D
  have hd1 : 0 < d1 := mul_pos hb1 ha1
  have hd2 : 0 < d2 := mul_pos hb2 ha2
  set sC := det2 (B - A) (C - A) / d1
  set sD := det2 (A - B) (D - B) / d2
  have hsin : sC * cosAngle B A D + cosAngle A B C * sD < 0 :=
    sin_sum_neg_of_cos_sum_neg (div_pos hs1 hd1) (div_pos hs2 hd2)
      (sin_cos_sq_eq_one hs1) (sin_cos_sq_eq_one hs2) hcos
  have hexpr : det2 (A - C) (B - C) * dot2 (B - D) (A - D) +
      dot2 (A - C) (B - C) * det2 (B - D) (A - D) =
      d1 * d2 * (sC * cosAngle B A D + cosAngle A B C * sD) := by
    dsimp [sC, sD, cosAngle, d1, d2]
    rw [det2_vertex_shift A B C, det2_vertex_shift B A D]
    have hd1_ne : dist A C * dist B C ≠ 0 := hd1.ne'
    have hd2_ne : dist B D * dist A D ≠ 0 := hd2.ne'
    field_simp
  have h1 := liftPlane_incircle_identity (D := D) hs1.ne'
  rw [hexpr] at h1
  have h2 := mul_neg_of_pos_of_neg (mul_pos hd1 hd2) hsin
  have h3 := mul_nonneg hs1.le (sub_nonneg.mpr hD)
  linarith
private lemma height_normSq {a b c : Fin n} (hs : area q a b c ≠ 0) (x : Fin n) :
    height q (fun y => normSq2 (q y)) a b c x =
      area q a b c * (normSq2 (q x) - liftPlane (q a) (q b) (q c) (q x)) := by
  obtain ⟨ha, hb, hc⟩ := liftPlane_eq_at_vertices (A := q a) (B := q b) (C := q c) hs
  simp only [height, heightAt]
  rw [← ha, ← hb, ← hc]
  simp only [liftPlane, dot2, area, det2, p2_sub_zero, p2_sub_one]
  ring
theorem delaunayExists : DelaunayExists := by
  intro n q hsep hnc
  have hq : Function.Injective q := fun i j h => by
    by_contra hij
    have := hsep i j hij
    rw [h, dist_self] at this
    linarith
  set w0 : Fin n → ℝ := fun y => normSq2 (q y) with hw0
  obtain ⟨w, hg, hclose, hconv⟩ := exists_generic q w0 (fun v => (2 : ℝ) • q v) (fun v x h => by
    have : 0 < normSq2 (q x - q v) := by
      rw [normSq2_sub_eq_dist_sq]
      exact pow_pos (lt_of_lt_of_le one_pos (hsep x v h)) 2
    simp only [hw0, normSq2, dot2, p2_sub_zero, p2_sub_one, PiLp.smul_apply,
      smul_eq_mul] at this ⊢
    nlinarith)
  classical
  set F : Finset (Tri n) := Finset.univ.filter fun t =>
    (t.1 < t.2.1 ∧ t.1 < t.2.2) ∧ Lower q w t.1 t.2.1 t.2.2 with hF
  have hmemF : ∀ t : Tri n, t ∈ F ↔
      (t.1 < t.2.1 ∧ t.1 < t.2.2) ∧ Lower q w t.1 t.2.1 t.2.2 := fun t => by
    simp [hF]
  have hedge : ∀ t ∈ F, ∀ a b, (a, b) ∈ triEdges t →
      ∃ c, Lower q w a b c ∧ t = canonTri a b c := by
    intro t ht a b he
    obtain ⟨hcan, hl⟩ := (hmemF t).mp ht
    obtain ⟨hab, hbc, hac⟩ := tri_distinct_of_det2_pos hl.1
    have hself := (canonTri_eq_self hcan).symm
    obtain ⟨hc1, hc2⟩ := canonTri_cycle hab hbc hac
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, hl, hself⟩
    · exact ⟨_, hl.cycle, by rw [hc1]; exact hself⟩
    · exact ⟨_, hl.cycle.cycle, by rw [hc2]; exact hself⟩
  have hface : ∀ a b c, Lower q w a b c →
      canonTri a b c ∈ F ∧ (a, b) ∈ triEdges (canonTri a b c) := by
    intro a b c hl
    obtain ⟨hab, hbc, hac⟩ := tri_distinct_of_det2_pos hl.1
    refine ⟨(hmemF _).mpr ⟨canonTri_canon hab hbc hac, ?_⟩, by rw [canonTri_edges]; simp⟩
    unfold canonTri
    split_ifs
    exacts [hl, hl.cycle, hl.cycle.cycle]
  have hle : ∀ e : Fin n × Fin n, (F.filter (fun t => e ∈ triEdges t)).card ≤ 1 := by
    intro e
    refine Finset.card_le_one.mpr fun t ht t' ht' => ?_
    rw [Finset.mem_filter] at ht ht'
    obtain ⟨c, hc, rfl⟩ := hedge t ht.1 e.1 e.2 ht.2
    obtain ⟨d, hd, rfl⟩ := hedge t' ht'.1 e.1 e.2 ht'.2
    rw [Lower.unique q hg hc hd]
  set B : Finset (Fin n × Fin n) := Finset.univ.filter fun e =>
    (∃ t ∈ F, e ∈ triEdges t) ∧ ∀ t ∈ F, e.swap ∉ triEdges t with hB
  have hmemB : ∀ e, e ∈ B ↔ (∃ t ∈ F, e ∈ triEdges t) ∧ ∀ t ∈ F, e.swap ∉ triEdges t :=
    fun e => by simp [hB]
  have hone : ∀ e : Fin n × Fin n, (∃ t ∈ F, e ∈ triEdges t) →
      (F.filter (fun t => e ∈ triEdges t)).card = 1 := by
    rintro e ⟨t, ht, he⟩
    exact le_antisymm (hle e) (Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, he⟩⟩)
  have hzero : ∀ e : Fin n × Fin n, (∀ t ∈ F, e ∉ triEdges t) →
      (F.filter (fun t => e ∈ triEdges t)).card = 0 := fun e h => by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun t ht => h t ht
  have hV : IsValidTri q B F := by
    refine ⟨fun t ht => ((hmemF t).mp ht).1, fun t ht => ((hmemF t).mp ht).2.1, ?_, hle, ?_, ?_⟩
    · intro t1 ht1 t2 ht2 hne p ⟨hp1, hp2⟩
      obtain ⟨hc1, hl1⟩ := (hmemF t1).mp ht1
      obtain ⟨hc2, hl2⟩ := (hmemF t2).mp ht2
      obtain ⟨m1, m2, m3⟩ := Lower.corners_of_common q hg hl1 hl2 hp1 hp2
      obtain ⟨k1, k2, k3⟩ := Lower.corners_of_common q hg hl2 hl1 hp2 hp1
      apply hne
      obtain ⟨a, b, c⟩ := t1
      obtain ⟨a', b', c'⟩ := t2
      dsimp only at *
      have haa : a' = a := by
        refine le_antisymm ?_ ?_
        · rcases k1 with h | h | h
          · exact h.ge
          · exact h ▸ hc2.1.le
          · exact h ▸ hc2.2.le
        · rcases m1 with h | h | h
          · exact h.ge
          · exact h ▸ hc1.1.le
          · exact h ▸ hc1.2.le
      subst a'
      have hbc' := (tri_distinct_of_det2_pos hl2.1).2.1
      rcases m2 with h | h | h
      · exact absurd h hc2.1.ne'
      · subst b'
        rcases m3 with h | h | h
        · exact absurd h hc2.2.ne'
        · exact absurd h.symm hbc'
        · rw [h]
      · subst b'
        rcases m3 with h | h | h
        · exact absurd h hc2.2.ne'
        · subst c'
          have h1 := hl1.1
          have h2 := hl2.1
          have h3 : area q a c b = -area q a b c := by
            simp only [area, det2]; ring
          linarith
        · exact absurd h.symm hbc'
    · intro e he
      obtain ⟨h1, h2⟩ := (hmemB e).mp he
      exact ⟨hone e h1, hzero _ h2⟩
    · intro e h1 h2
      by_cases he : ∃ t ∈ F, e ∈ triEdges t
      · have hs : ∃ t ∈ F, e.swap ∈ triEdges t := by
          by_contra hcon
          push Not at hcon
          exact h1 ((hmemB e).mpr ⟨he, hcon⟩)
        rw [hone e he, hone _ hs]
      · have hs : ∀ t ∈ F, e.swap ∉ triEdges t := fun t ht h =>
          h2 ((hmemB _).mpr ⟨⟨t, ht, h⟩, fun t' ht' h' =>
            he ⟨t', ht', by simpa using h'⟩⟩)
        push Not at he
        rw [hzero e he, hzero _ hs]
  have hlow0 : ∀ a b c, Lower q w a b c → ∀ x,
      liftPlane (q a) (q b) (q c) (q x) ≤ normSq2 (q x) := by
    intro a b c hl x
    have h0 : 0 ≤ height q w0 a b c x :=
      not_lt.mp fun h => (hl.2 x).not_gt (hclose a b c x h)
    rw [hw0, height_normSq q hl.1.ne'] at h0
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 hl.1)
  have hcorner : ∀ v, ∃ t ∈ F, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro v
    obtain ⟨b, c, hl⟩ := exists_lower_at q hq hnc w v _ (hconv v)
    obtain ⟨hF', he⟩ := hface v b c hl
    refine ⟨_, hF', ?_⟩
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
    rcases he with h | h | h
    exacts [Or.inl h.1, Or.inr (Or.inl h.1), Or.inr (Or.inr h.1)]
  refine ⟨F, B, ?_, hV, ?_, ?_, ?_, hcorner⟩
  · obtain ⟨i, _⟩ := hnc
    obtain ⟨t, ht, _⟩ := hcorner i
    exact ⟨t, ht⟩
  · intro e he
    obtain ⟨⟨t, ht, het⟩, hno⟩ := (hmemB e).mp he
    obtain ⟨c, hl, _⟩ := hedge t ht e.1 e.2 het
    refine ⟨(tri_distinct_of_det2_pos hl.1).1, fun x => ?_⟩
    by_contra hneg
    obtain ⟨d, hd⟩ := Lower.neighbour q hl (x := x) (not_le.mp hneg)
    obtain ⟨hF', he'⟩ := hface e.2 e.1 d hd
    exact hno _ hF' he'
  · intro t ht x
    have hl := ((hmemF t).mp ht).2
    have h := hlow0 _ _ _ hl x
    have := normSq2_sub_liftPlane (A := q t.1) (B := q t.2.1) (C := q t.2.2) (q x)
    linarith
  · intro t1 t2 ht1 ht2 a b he1 he2
    obtain ⟨-, ho1⟩ := oppIdx_spec hV ht1 he1
    obtain ⟨-, ho2⟩ := oppIdx_spec hV ht2 he2
    obtain ⟨c, hc, hc'⟩ := hedge t1 ht1 a b he1
    obtain ⟨d, hd, hd'⟩ := hedge t2 ht2 b a he2
    have key : ∀ (t : Tri n), t ∈ F → ∀ x y z z', Lower q w x y z → t = canonTri x y z →
        0 < det2 (q y - q x) (q z' - q x) → t = canonTri x y z' → z' = z := by
      intro t ht x y z z' hl _ _ h'
      have he : (x, y) ∈ triEdges t := by rw [h', canonTri_edges]; simp
      obtain ⟨u, hu, hu'⟩ := hedge t ht x y he
      have hz' : Lower q w x y z' := by
        have hm : canonTri x y z' ∈ F := h' ▸ ht
        obtain ⟨-, hl'⟩ := (hmemF _).mp hm
        unfold canonTri at hl'
        split_ifs at hl'
        exacts [hl', hl'.cycle.cycle, hl'.cycle]
      exact Lower.unique q hg hz' hl
    have ec : oppIdx t1 (a, b) = c :=
      key t1 ht1 a b c _ hc hc' (oppIdx_spec hV ht1 he1).1 ho1
    have ed : oppIdx t2 (b, a) = d :=
      key t2 ht2 b a d _ hd hd' (oppIdx_spec hV ht2 he2).1 ho2
    rw [ec, ed]
    exact cos_sum_nonneg_of_liftPlane_le hc.1 hd.1 (hlow0 _ _ _ hc d)
end ErdosOler.Disk
end
section
namespace ErdosOler.Split.Half
open scoped BigOperators
open Finset OMA.S_wp_erdos_oler_conjecture
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Close1B ErdosOler.Foundations.F1
open ErdosOler.Structure ErdosOler.Disk
lemma tiling_of_data {k n s : ℕ} [NeZero (s * k)] {q : Fin n → ℂ} {c : ZMod (s * k) → Fin n}
    {r : ℂ} {o : ZMod (s * k) → ℂ} {u : ZMod (s * k) → ℝ} (hk : 3 ≤ k)
    (hs : s = 3 ∧ 2 * n = k * (k + 3) ∨ s = 4 ∧ n = k * (k + 2)) (hr : ‖r‖ = 1)
    (hcinj : Function.Injective c) (hsep : ∀ x y, x ≠ y → 1 ≤ dist (q x) (q y))
    (hlink : ∀ i,
      let D := fun x y z : ℂ => (star (y - x) * (z - x)).im
      let j := jf k s
      let e := fun i => r * Complex.exp (Real.pi / 3 * Complex.I) ^ j i
      let h := fun i x => (star (e i) * (x - q (c i))).re
      let l := fun i => h i (q (c (i + 1)))
      let d := fun x => D (o i) (o i + e i) (q x)
      0 ≤ u i ∧ u i < 1 / 2 ∧ (j (i + 1) ≠ j i → u (i + 1) = 0) ∧ d (c i) = u i ∧
      d (c (i + 1)) = u (i + 1) ∧ 0 < l i ∧ dist (q (c i)) (q (c (i + 1))) < √3 ∧
      ∀ x, 0 ≤ d x ∧ (x ≠ c i → x ≠ c (i + 1) →
        h i (q x) ≤ 0 ∨ l i ≤ h i (q x) ∨ 0 < D (q (c i)) (q (c (i + 1))) (q x)))
    (hlen : ∑ i, (star (r * Complex.exp (Real.pi / 3 * Complex.I) ^ jf k s i) *
      (q (c (i + 1)) - q (c i))).re ≤ s * k)
    (hE : ∑ i, (2 / √3 * ((star (q (c i) - 0) * (q (c (i + 1)) - 0)).im +
      (star (r * Complex.exp (Real.pi / 3 * Complex.I) ^ jf k s i) *
        (q (c (i + 1)) - q (c i))).re * (u i + u (i + 1))) +
      (star (r * Complex.exp (Real.pi / 3 * Complex.I) ^ jf k s i) *
        (q (c (i + 1)) - q (c i))).re) < 2 * (n : ℝ))
    (hreg : ∃ K : Set ℂ, Convex ℝ K ∧ (∀ x, q x ∈ K) ∧ ∀ z ∈ K, ∃ x, dist z (q x) < 1) :
    ∃ F : Finset (Tri n),
      IsValidTri (fun x => pl (q x)) (Finset.univ.image fun i => (c i, c (i + 1))) F ∧
      (∀ t ∈ F, ∀ x : Fin n, circumradiusSq (pl (q t.1)) (pl (q t.2.1)) (pl (q t.2.2)) ≤
        normSq2 (pl (q x) - circumcenter (pl (q t.1)) (pl (q t.2.1)) (pl (q t.2.2)))) ∧
      (∀ t ∈ F, circumradiusSq (pl (q t.1)) (pl (q t.2.1)) (pl (q t.2.2)) < 1) ∧
      (∀ v : Fin n, ∃ d : FaceDart F, dartTail d = v) ∧ F.card + s * k + 2 = 2 * n := by
  classical
  have hs' : s = 3 ∨ s = 4 := hs.imp And.left And.left
  have hk0 : 0 < k := by omega
  have hm : 9 ≤ s * k := Nat.mul_le_mul (show 3 ≤ s by omega) hk
  have : Fact (1 < s * k) := ⟨by omega⟩
  set Q : Fin n → P2 := fun x => pl (q x) with hQ
  have hQsep : ∀ x y, x ≠ y → 1 ≤ dist (Q x) (Q y) := fun x y h => by
    simp only [hQ, dist_pl]; exact hsep x y h
  set θ : ℝ := r.arg * 180 / Real.pi with hθ
  set dir : ZMod (s * k) → ℕ := jf k s with hdirdef
  obtain ⟨J, τ, hJ, hJ6, hτ, hτsum⟩ := jf_side (k := k) hs'
  have hd6 : ∀ i, dir i < 6 := fun i => by rw [hdirdef, hJ]; exact hJ6 _
  have hdirval : ∀ i, ((dir i : ZMod 6)).val = dir i := fun i => ZMod.val_natCast_of_lt (hd6 i)
  have hunit : ∀ i, pl (r * Complex.exp (Real.pi / 3 * Complex.I) ^ jf k s i) =
      unitVec (60 * (((dir i : ZMod 6)).val : ℝ) + θ) := fun i =>
    pl_dir hr _ _ (hdirval i)
  obtain ⟨patch, threshold, b, hex, psub, pdisj, pcard, binj, bmem, bsurj, bnext, bdir⟩ :=
    patch_exists (k := k) (n := n) (s := s) hk hs
  set p : ZMod (s * k) → Eisenstein × ZMod 6 := fun i => b ⟨i.val, ZMod.val_lt i⟩ with hp
  have hp2 : ∀ i, (p i).2 = (dir i : ZMod 6) := by
    intro i
    simp only [hp]
    rw [bdir]
    simp only [ZMod.natCast_zmod_val, hdirdef]
  have hnext : ∀ i : ZMod (s * k), (i + 1).val = (i.val + 1) % (s * k) := fun i => by
    rw [ZMod.val_add, ZMod.val_one]
  have hturn : ∀ i : ZMod (s * k), (dir (i + 1) + 6 - dir i) % 6 =
      if i.val % k + 1 = k then τ (i.val / k) else 0 := by
    intro i
    have hb : i.val / k < s :=
      Nat.div_lt_of_lt_mul ((ZMod.val_lt i).trans_eq (Nat.mul_comm s k))
    rw [hdirdef, hJ, hJ]
    rcases succ_side_pos hk0 (ZMod.val_lt i) with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · rw [hnext, h2, if_neg (by omega)]
      have := hJ6 (i.val / k)
      omega
    · rw [hnext, h2, if_pos h1]
      exact (hτ _ hb).2
  set turn : ZMod (s * k) → ℕ := fun i => (dir (i + 1) + 6 - dir i) % 6 with hturndef
  have turn_le : ∀ i, turn i ≤ 2 := fun i => by
    simp only [hturndef]
    rw [hturn]
    split_ifs
    · exact (hτ _ (Nat.div_lt_of_lt_mul ((ZMod.val_lt i).trans_eq (Nat.mul_comm s k)))).1
    · exact Nat.zero_le _
  have turn_sum : ∑ i, turn i = 6 := by
    simp only [hturndef]
    rw [Finset.sum_congr rfl fun i _ => hturn i]
    have key := sum_side_pos s k fun a j => if j + 1 = k then (τ a : ℝ) else 0
    have hside : ∀ a, ∑ j ∈ Finset.range k, (if j + 1 = k then (τ a : ℝ) else 0) = τ a := by
      intro a
      rw [Finset.sum_eq_single (k - 1)]
      · rw [if_pos (by omega)]
      · intro j _ hj; rw [if_neg (by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [Finset.sum_congr rfl fun (a : Fin s) _ => hside a.val,
      Fin.sum_univ_eq_sum_range (fun a => (τ a : ℝ)), ← Nat.cast_sum, hτsum] at key
    have : ((∑ i : ZMod (s * k), if i.val % k + 1 = k then τ (i.val / k) else 0 : ℕ) : ℝ) =
        6 := by
      rw [Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_zero]
      exact_mod_cast key
    exact_mod_cast this
  have p_turn : ∀ i, (p (i + 1)).2 = (p i).2 + (turn i : ZMod 6) := by
    intro i
    rw [hp2, hp2]
    simp only [hturndef]
    have h6 : (6 : ZMod 6) = 0 := by decide
    rw [ZMod.natCast_mod, Nat.cast_sub (by have := hd6 i; omega), Nat.cast_add]
    push_cast
    rw [h6]
    ring
  have hqside : ∀ i x, 0 ≤ det2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (Q x - pl (o i)) := by
    intro i x
    have h := ((hlink i).2.2.2.2.2.2.2 x).1
    dsimp only at h
    rw [im_eq_det] at h
    have hpl : ∀ a b : ℂ, pl (a + b) - pl a = pl b := fun a b =>
      p2_ext (by simp [pl_zero]) (by simp [pl_one])
    rw [hpl] at h
    change 0 ≤ det2 _ (pl (q x) - pl (o i))
    rwa [hp2, ← hunit]
  obtain ⟨K0, hK0, hqK0, hsat0⟩ := hreg
  have hKc : Convex ℝ (ofC '' K0) := hK0.linear_image ofC
  have hQK : ∀ x, Q x ∈ ofC '' K0 := fun x => ⟨q x, hqK0 x, rfl⟩
  have hKsat : ∀ z ∈ ofC '' K0, ∃ x, dist z (Q x) < 1 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx⟩ := hsat0 z hz
    refine ⟨x, ?_⟩
    change dist (pl z) (pl (q x)) < 1
    rwa [dist_pl]
  have hshort : ∀ b ∈ Finset.univ.image (fun i => (c i, c (i + 1))),
      dist (Q b.1) (Q b.2) ^ 2 < 3 := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    have h := pow_lt_pow_left₀ (show dist (Q (c i)) (Q (c (i + 1))) < √3 by
      simp only [hQ, dist_pl]; exact (hlink i).2.2.2.2.2.2.1) dist_nonneg two_ne_zero
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h
  have hside : ∀ i, unitVec (60 * ((p i).2.val : ℝ) + θ) =
      pl (r * Complex.exp (Real.pi / 3 * Complex.I) ^ jf k s i) := fun i => by rw [hp2, hunit]
  have hg : ∀ i x, dot2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (Q x - Q (c i)) =
      (star (r * Complex.exp (Real.pi / 3 * Complex.I) ^ jf k s i) * (q x - q (c i))).re :=
    fun i x => by rw [hside, re_eq_dot]
  have hdet : ∀ i x, det2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (Q x - pl (o i)) =
      (star (o i + r * Complex.exp (Real.pi / 3 * Complex.I) ^ jf k s i - o i) *
        (q x - o i)).im := fun i x => by
    have hpl : ∀ a b : ℂ, pl (a + b) - pl a = pl b := fun a b =>
      p2_ext (by simp [pl_zero]) (by simp [pl_one])
    rw [hside, im_eq_det, hpl]
  have hcross : ∀ i, crossO 0 (Q (c i)) (Q (c (i + 1))) =
      (star (q (c i) - 0) * (q (c (i + 1)) - 0)).im := fun i => by
    rw [im_eq_det]
    have : pl 0 = 0 := p2_ext rfl rfl
    rw [this]
    rfl
  set g : ZMod (s * k) → ℝ := fun i =>
    dot2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (Q (c (i + 1)) - Q (c i)) with hgdef
  set A0 : ℝ := (1 / 2 : ℝ) * ∑ i, crossO 0 (Q (c i)) (Q (c (i + 1))) +
    ∑ i, g i * (u i + u (i + 1)) / 2 with hA0
  set p0 : ℝ := ∑ i, g i with hp0
  have p0_le : p0 ≤ ((s * k : ℕ) : ℝ) := by
    rw [hp0]
    simp only [hgdef, hg]
    push_cast
    exact hlen
  have hE0 : (4 / Real.sqrt 3) * A0 + p0 + 2 - 2 * (n : ℝ) < 2 := by
    have key : (4 / Real.sqrt 3) * A0 + p0 = ∑ i, (2 / Real.sqrt 3 *
        (crossO 0 (Q (c i)) (Q (c (i + 1))) + g i * (u i + u (i + 1))) + g i) := by
      rw [hA0, hp0, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [key]
    simp only [hgdef, hg, hcross]
    have hE' : ∑ i : ZMod (s * k), (2 / Real.sqrt 3 *
        ((star (q (c i) - 0) * (q (c (i + 1)) - 0)).im +
          (star (r * Complex.exp (Real.pi / 3 * Complex.I) ^ jf k s i) *
            (q (c (i + 1)) - q (c i))).re * (u i + u (i + 1))) +
        (star (r * Complex.exp (Real.pi / 3 * Complex.I) ^ jf k s i) *
          (q (c (i + 1)) - q (c i))).re) < 2 * (n : ℝ) := hE
    linarith
  let W : Walls (s * k) :=
    { n := n, q := Q, hq_sep := hQsep, hm := hm, c := c, c_inj := hcinj
      hR := fun _ hV he hd => all_faces_circumradius_lt_one hKc hQK hQsep hKsat hV hshort he hd
      p := p, patchDarts := patch, patch_hex := hex, threshold := threshold
      patch_sub := psub, patch_disj := pdisj
      p_tail_inj := fun i j h => ZMod.val_injective _ (congrArg Fin.val (binj h))
      p_mem := fun i => bmem _
      p_surj := fun x hx hx' => by
        obtain ⟨t, ht⟩ := bsurj x hx hx'
        refine ⟨(t.val : ZMod (s * k)), ?_⟩
        have : (t.val : ZMod (s * k)).val = t.val := ZMod.val_natCast_of_lt t.isLt
        simp only [hp, this, Fin.eta]
        exact ht
      p_next := fun i => bnext _ _ (hnext i)
      patch_card := pcard, turn := turn, turn_le := turn_le, p_turn := p_turn
      turn_sum := turn_sum, θ := θ, o := fun i => pl (o i), q_side := hqside, u := u
      u_nonneg := fun i => (hlink i).1
      u_lt := fun i => (hlink i).2.1
      u_left := fun i => (hdet i _).trans (hlink i).2.2.2.1
      u_right := fun i => (hdet i _).trans (hlink i).2.2.2.2.1
      u_corner := fun i hi => (hlink i).2.2.1 fun h => hi (by
        change (dir (i + 1) + 6 - dir i) % 6 = 0
        have h' : dir (i + 1) = dir i := h
        rw [h', Nat.add_sub_cancel_left])
      link_pos := fun i => by rw [hg]; exact (hlink i).2.2.2.2.2.1
      link_lt := fun i => by
        simp only [hQ, dist_pl]; exact (hlink i).2.2.2.2.2.2.1
      link_side := fun i x h1 h2 => by
        rcases ((hlink i).2.2.2.2.2.2.2 x).2 h1 h2 with h | h | h
        · left; rw [hg]; exact h
        · right; left
          have e : dot2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (Q x - Q (c (i + 1))) =
              dot2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (Q x - Q (c i)) -
                dot2 (unitVec (60 * ((p i).2.val : ℝ) + θ)) (Q (c (i + 1)) - Q (c i)) := by
            simp only [ErdosOler.M2.dot2, p2_sub_zero, p2_sub_one]
            ring
          rw [e, hg, hg]
          dsimp only at h
          linarith
        · right; right
          rw [← im_eq_det]
          exact h
      A0 := A0, p0 := p0, hp0 := rfl, hA0 := rfl, p0_le := p0_le, hE0_lt := hE0 }
  obtain ⟨T⟩ := tilingExists delaunayExists interiorFan boundaryFan (s * k) W
  exact ⟨T.F, T.hV, T.hempty, W.hR T.F T.hV T.hempty T.hDel, T.hused, T.hcard⟩
theorem w2 : W2 := by
  intro k n s _ q c r o u D j e h l
  rintro ⟨hk, hs, hr, hcinj, hsep, hlink, hlen, hE, hreg⟩
  obtain ⟨F, hV, hempty, hlt, hused, hcard⟩ :=
    tiling_of_data (o := o) (u := u) hk hs hr hcinj hsep hlink hlen hE hreg
  refine ⟨F, ?_⟩
  intro Tr N M
  set Q : Fin n → P2 := fun x => pl (q x) with hQ
  set B : Finset (Fin n × Fin n) := Finset.univ.image fun i => (c i, c (i + 1)) with hB
  have hD : ∀ x y z : Fin n, D (q x) (q y) (q z) = det2 (Q y - Q x) (Q z - Q x) :=
    fun x y z => im_eq_det _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hR := hlt t ht
    have ho := hV.orient t ht
    refine ⟨(hV.canon t ht).1, (hV.canon t ht).2, by rw [hD]; exact ho,
      toC (circumcenter (Q t.1) (Q t.2.1) (Q t.2.2)),
      √(circumradiusSq (Q t.1) (Q t.2.1) (Q t.2.2)), ?_, ?_⟩
    · rw [Real.sqrt_lt' one_pos, one_pow]; exact hR
    have hsq : ∀ a b : P2, normSq2 (a - b) = dist a b ^ 2 := normSq2_sub_eq_dist_sq
    have heq : ∀ a : P2, normSq2 (a - circumcenter (Q t.1) (Q t.2.1) (Q t.2.2)) =
          circumradiusSq (Q t.1) (Q t.2.1) (Q t.2.2) →
        dist (toC a) (toC (circumcenter (Q t.1) (Q t.2.1) (Q t.2.2))) =
          √(circumradiusSq (Q t.1) (Q t.2.1) (Q t.2.2)) := by
      intro a ha
      rw [dist_toC, ← ha, hsq, Real.sqrt_sq dist_nonneg]
    have hc := circumcenter_dist_sq ho.ne'
    refine ⟨heq _ hc.1, heq _ hc.2.1, heq _ hc.2.2, fun x => ?_⟩
    have := Real.sqrt_le_sqrt (hempty t ht x)
    rwa [hsq, Real.sqrt_sq dist_nonneg, ← dist_toC] at this
  · intro t1 h1 t2 h2 hne
    refine Set.disjoint_left.mpr fun z hz1 hz2 => ?_
    have key : ∀ t : Tri n, z ∈ Tr t → openTriPt (Q t.1) (Q t.2.1) (Q t.2.2) (pl z) := by
      intro t hz
      simp only [openTriPt, hQ, ← im_eq_det]
      exact hz
    exact hV.disj t1 h1 t2 h2 hne (pl z) ⟨key t1 hz1, key t2 hz2⟩
  · intro x y
    have hN : ∀ x y, N x y = (F.filter fun t => (x, y) ∈ triEdges t).card := by
      intro x y
      refine congrArg Finset.card (Finset.filter_congr fun t _ => ?_)
      simp [triEdges]
    have hM : ∀ x y, M x y = if (x, y) ∈ B then 1 else 0 := by
      intro x y
      split_ifs with hb
      · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
        refine Finset.card_eq_one.mpr ⟨a, Finset.eq_singleton_iff_unique_mem.mpr ?_⟩
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, fun i hi => ?_⟩
        exact hcinj (Finset.mem_filter.mp hi).2.1.symm
      · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hi => hb ?_)
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
        rw [hi.1, hi.2]
    refine ⟨by rw [hN]; exact hV.edge_le_one (x, y), ?_⟩
    rw [hN, hN, hM, hM]
    by_cases h1 : (x, y) ∈ B
    · have a := hV.edge_bdry _ h1
      have h2 : (y, x) ∉ B := fun h2 => by
        have b := (hV.edge_bdry _ h2).1
        have c : (F.filter fun t => (y, x) ∈ triEdges t).card = 0 := a.2
        omega
      have c : (F.filter fun t => (y, x) ∈ triEdges t).card = 0 := a.2
      rw [if_pos h1, if_neg h2, a.1, c]
    by_cases h2 : (y, x) ∈ B
    · have a := hV.edge_bdry _ h2
      have c : (F.filter fun t => (x, y) ∈ triEdges t).card = 0 := a.2
      rw [if_neg h1, if_pos h2, a.1, c]
    · have a : (F.filter fun t => (x, y) ∈ triEdges t).card =
          (F.filter fun t => (y, x) ∈ triEdges t).card := hV.edge_int (x, y) h1 h2
      rw [if_neg h1, if_neg h2, a]
  · intro v
    obtain ⟨⟨t, i⟩, hd⟩ := hused v
    refine ⟨t.1, t.2, ?_⟩
    subst hd
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · exact hcard
end ErdosOler.Split.Half
end
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H1_R1.H2 :=
  ErdosOler.Split.Half.w2
