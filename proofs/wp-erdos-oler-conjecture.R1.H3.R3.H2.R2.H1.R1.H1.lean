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
lemma edgeTau_symm (A B C : P2) : edgeTau B A C = edgeTau A B C := by
  dsimp [edgeTau, cosAngle, dot2]
  rw [dist_comm B A, mul_comm (dist B C) (dist A C)]
  ring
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
lemma cosAngle_ge_neg_one {A B C : P2} (h : 0 < det2 (B - A) (C - A)) :
    -1 ≤ cosAngle A B C := by
  have hsq := sin_cos_sq_eq_one h
  nlinarith [sq_nonneg (det2 (B - A) (C - A) / (dist A C * dist B C)),
    sq_nonneg (cosAngle A B C + 1)]
lemma edgeTau_le_boundary {A B C : P2} (h : 0 < det2 (B - A) (C - A)) (hlen : 1 ≤ dist A B) :
    edgeTau A B C ≤ (1 / 2 : ℝ) * (dist A B - 1) := by
  dsimp [edgeTau]
  have hc := cosAngle_ge_neg_one h
  nlinarith
def eqTriHalf (a : ℝ) : Set P2 :=
  {z | 0 ≤ z 1 ∧ 0 ≤ Real.sqrt 3 * z 0 - z 1 ∧ 0 ≤ Real.sqrt 3 * (a - z 0) - z 1}
def rhombusHalf (a : ℝ) : Set P2 :=
  {z | 0 ≤ Real.sqrt 3 * z 0 - z 1 ∧ 0 ≤ Real.sqrt 3 * z 0 + z 1 ∧
       0 ≤ Real.sqrt 3 * (a - z 0) - z 1 ∧ 0 ≤ Real.sqrt 3 * (a - z 0) + z 1}
def hexagonHalf (a : ℝ) : Set P2 :=
  {z | |z 1| ≤ a * Real.sqrt 3 / 2 ∧
       |Real.sqrt 3 * z 0 - z 1| ≤ a * Real.sqrt 3 ∧
       |Real.sqrt 3 * z 0 + z 1| ≤ a * Real.sqrt 3}
lemma convex_eqTriHalf (a : ℝ) : Convex ℝ (eqTriHalf a) := by
  intro x hx y hy u v hu hv huv
  rcases hx with ⟨hx1, hx2, hx3⟩
  rcases hy with ⟨hy1, hy2, hy3⟩
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ u * x 1 + v * y 1; nlinarith
  · change 0 ≤ Real.sqrt 3 * (u * x 0 + v * y 0) - (u * x 1 + v * y 1)
    have : Real.sqrt 3 * (u * x 0 + v * y 0) - (u * x 1 + v * y 1) =
        u * (Real.sqrt 3 * x 0 - x 1) + v * (Real.sqrt 3 * y 0 - y 1) := by ring
    nlinarith
  · change 0 ≤ Real.sqrt 3 * (a - (u * x 0 + v * y 0)) - (u * x 1 + v * y 1)
    have : Real.sqrt 3 * (a - (u * x 0 + v * y 0)) - (u * x 1 + v * y 1) =
        u * (Real.sqrt 3 * (a - x 0) - x 1) + v * (Real.sqrt 3 * (a - y 0) - y 1) := by
      calc Real.sqrt 3 * (a - (u * x 0 + v * y 0)) - (u * x 1 + v * y 1)
        _ = Real.sqrt 3 * ((u + v) * a - (u * x 0 + v * y 0)) - (u * x 1 + v * y 1) := by
            rw [huv, one_mul]
        _ = u * (Real.sqrt 3 * (a - x 0) - x 1) + v * (Real.sqrt 3 * (a - y 0) - y 1) := by ring
    nlinarith
lemma eqTriangle_subset_half {a : ℝ} (ha : 0 ≤ a) : eqTriangle a ⊆ eqTriHalf a := by
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  apply convexHull_min _ (convex_eqTriHalf a)
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · refine ⟨by simp, by simp, ?_⟩
    change 0 ≤ Real.sqrt 3 * (a - 0) - 0; nlinarith
  · refine ⟨by simp, ?_, by simp⟩
    change 0 ≤ Real.sqrt 3 * a - 0; nlinarith
  · refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ a * Real.sqrt 3 / 2; positivity
    · change 0 ≤ Real.sqrt 3 * (a / 2) - a * Real.sqrt 3 / 2; linarith
    · change 0 ≤ Real.sqrt 3 * (a - a / 2) - a * Real.sqrt 3 / 2; linarith
lemma half_subset_eqTriangle {a : ℝ} (ha : 0 ≤ a) : eqTriHalf a ⊆ eqTriangle a := by
  intro z ⟨hz1, hz2, hz3⟩
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hy0 : z 1 = 0 := by nlinarith
    have hx0 : z 0 = 0 := by nlinarith
    have hz_eq : z = !₂[0, 0] := p2_ext hx0 hy0
    rw [hz_eq]
    exact subset_convexHull ℝ _ (by simp)
  · set d := a * Real.sqrt 3
    have hd : 0 < d := mul_pos ha_pos hs3_pos
    set w0 := (Real.sqrt 3 * (a - z 0) - z 1) / d
    set w1 := (Real.sqrt 3 * z 0 - z 1) / d
    set w2 := 2 * z 1 / d
    have hw0 : 0 ≤ w0 := div_nonneg hz3 hd.le
    have hw1 : 0 ≤ w1 := div_nonneg hz2 hd.le
    have hw2 : 0 ≤ w2 := div_nonneg (by linarith) hd.le
    have hw_sum : w0 + w1 + w2 = 1 := by
      have hd_ne : d ≠ 0 := hd.ne'
      dsimp [w0, w1, w2, d]; field_simp; ring
    have hz_comb : w0 • (!₂[0, 0] : P2) + w1 • (!₂[a, 0] : P2) +
        w2 • (!₂[a / 2, a * Real.sqrt 3 / 2] : P2) = z := by
      have hd_ne : d ≠ 0 := hd.ne'
      have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
      apply p2_ext
      · change w0 * 0 + w1 * a + w2 * (a / 2) = z 0
        dsimp [w0, w1, w2, d]; field_simp; ring
      · change w0 * 0 + w1 * 0 + w2 * (a * Real.sqrt 3 / 2) = z 1
        dsimp [w0, w1, w2, d]; field_simp; ring
    rw [← hz_comb]
    have hv0 : (!₂[0, 0] : P2) ∈ eqTriangle a := subset_convexHull ℝ _ (by simp)
    have hv1 : (!₂[a, 0] : P2) ∈ eqTriangle a := subset_convexHull ℝ _ (by simp)
    have hv2 : (!₂[a / 2, a * Real.sqrt 3 / 2] : P2) ∈ eqTriangle a := subset_convexHull ℝ _ (by simp)
    have hconv : Convex ℝ (eqTriangle a) := convex_convexHull ℝ _
    rcases eq_or_lt_of_le (add_nonneg hw0 hw1) with hw01_zero | hw01_pos
    · have hw0_z : w0 = 0 := by linarith
      have hw1_z : w1 = 0 := by linarith
      have hw2_1 : w2 = 1 := by linarith
      simp [hw0_z, hw1_z, hw2_1, hv2]
    · have h01_mem : (w0 / (w0 + w1)) • (!₂[0, 0] : P2) +
          (w1 / (w0 + w1)) • (!₂[a, 0] : P2) ∈ eqTriangle a := by
        apply hconv hv0 hv1 (div_nonneg hw0 hw01_pos.le) (div_nonneg hw1 hw01_pos.le)
        field_simp [hw01_pos.ne']
      have h_all := hconv h01_mem hv2 hw01_pos.le hw2 hw_sum
      have h_eq : (w0 + w1) • ((w0 / (w0 + w1)) • (!₂[0, 0] : P2) +
          (w1 / (w0 + w1)) • (!₂[a, 0] : P2)) =
          w0 • (!₂[0, 0] : P2) + w1 • (!₂[a, 0] : P2) := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw01_pos.ne',
          mul_div_cancel₀ _ hw01_pos.ne']
      rwa [h_eq] at h_all
lemma mem_eqTriangle_iff {a : ℝ} (ha : 0 ≤ a) (z : P2) :
    z ∈ eqTriangle a ↔ z ∈ eqTriHalf a :=
  ⟨fun h => eqTriangle_subset_half ha h, fun h => half_subset_eqTriangle ha h⟩
lemma packs_shrink {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : 0 ≤ a) (hp : Packs m a) :
    2 * Real.sqrt 3 < a ∧
      ∃ p : Fin m → P2,
        (∀ i, p i ∈ eqTriHalf ((a - 2 * Real.sqrt 3) / 2)) ∧
        (∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) := by
  rcases hp with ⟨c, hc_mem, hc_sep⟩
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc_ineq : ∀ i, 1 ≤ (c i) 1 ∧ 2 ≤ Real.sqrt 3 * (c i) 0 - (c i) 1 ∧
      2 ≤ Real.sqrt 3 * (a - (c i) 0) - (c i) 1 := by
    intro i
    have hball := fun u (hu : ‖u‖ ≤ 1) =>
      (mem_eqTriangle_iff ha (c i + u)).mp (hc_mem i (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact hu))
    have h1 : 1 ≤ (c i) 1 := by
      have h := (hball !₂[0, -1] (by
        have : ‖(!₂[0, -1] : P2)‖ ^ 2 = 1 := by rw [norm_sq_eq]; simp
        nlinarith [norm_nonneg (!₂[0, -1] : P2)])).1
      change 0 ≤ (c i) 1 + (-1) at h; linarith
    have h2 : 2 ≤ Real.sqrt 3 * (c i) 0 - (c i) 1 := by
      let u2 : P2 := !₂[-Real.sqrt 3 / 2, 1 / 2]
      have hu2 : ‖u2‖ ≤ 1 := by
        have : ‖u2‖ ^ 2 = 1 := by
          rw [norm_sq_eq]; change (-Real.sqrt 3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1; nlinarith
        nlinarith [norm_nonneg u2]
      have h := (hball u2 hu2).2.1
      change 0 ≤ Real.sqrt 3 * ((c i) 0 + (-Real.sqrt 3 / 2)) - ((c i) 1 + 1 / 2) at h; nlinarith
    have h3 : 2 ≤ Real.sqrt 3 * (a - (c i) 0) - (c i) 1 := by
      let u3 : P2 := !₂[Real.sqrt 3 / 2, 1 / 2]
      have hu3 : ‖u3‖ ≤ 1 := by
        have : ‖u3‖ ^ 2 = 1 := by
          rw [norm_sq_eq]; change (Real.sqrt 3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1; nlinarith
        nlinarith [norm_nonneg u3]
      have h := (hball u3 hu3).2.2
      change 0 ≤ Real.sqrt 3 * (a - ((c i) 0 + Real.sqrt 3 / 2)) - ((c i) 1 + 1 / 2) at h; nlinarith
    exact ⟨h1, h2, h3⟩
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  have ha_ge : 2 * Real.sqrt 3 ≤ a := by
    rcases hc_ineq i0 with ⟨h1, h2, h3⟩; nlinarith
  set L := (a - 2 * Real.sqrt 3) / 2
  have hL_nn : 0 ≤ L := by dsimp [L]; linarith
  let p : Fin m → P2 := fun i => (1 / 2 : ℝ) • (c i - !₂[Real.sqrt 3, 1])
  have hp_mem : ∀ i, p i ∈ eqTriHalf L := by
    intro i
    rcases hc_ineq i with ⟨h1, h2, h3⟩
    have hp0 : (p i) 0 = ((c i) 0 - Real.sqrt 3) / 2 := by
      change (1 / 2 : ℝ) * ((c i) 0 - Real.sqrt 3) = _; ring
    have hp1 : (p i) 1 = ((c i) 1 - 1) / 2 := by
      change (1 / 2 : ℝ) * ((c i) 1 - 1) = _; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hp1]; linarith
    · rw [hp0, hp1]; nlinarith
    · rw [hp0, hp1]; dsimp [L]; nlinarith
  have hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j) := by
    intro i j hij
    have h_dist : dist (p i) (p j) = (1 / 2 : ℝ) * dist (c i) (c j) := by
      dsimp [p]
      rw [dist_smul₀, Real.norm_of_nonneg (by norm_num), dist_sub_right]
    linarith [hc_sep i j hij]
  have ha_gt : 2 * Real.sqrt 3 < a := by
    rcases lt_or_eq_of_le ha_ge with hlt | heq
    · exact hlt
    · exfalso
      have hL0 : L = 0 := by dsimp [L]; linarith
      have hp0_eq : ∀ i, p i = !₂[0, 0] := by
        intro i
        have hm_i := hp_mem i
        rw [hL0] at hm_i
        rcases hm_i with ⟨hy, hx1, hx2⟩
        apply p2_ext <;> (change _ = (0 : ℝ); nlinarith)
      have hd := hp_sep i0 i1 (by intro h; injection h; omega)
      rw [hp0_eq i0, hp0_eq i1, dist_self] at hd
      linarith
  exact ⟨ha_gt, p, hp_mem, hp_sep⟩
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
lemma delaunay_flip_algebra {A B C D : P2}
    (hs1 : 0 < det2 (B - A) (C - A))
    (hs2 : 0 < det2 (A - B) (D - B))
    (hcos : cosAngle A B C + cosAngle B A D < 0) :
    0 < det2 (D - A) (C - A) ∧
    0 < det2 (B - D) (C - D) ∧
    triAreaPt A D C * (normSq2 A + normSq2 D + normSq2 C) +
      triAreaPt D B C * (normSq2 D + normSq2 B + normSq2 C) <
    triAreaPt A B C * (normSq2 A + normSq2 B + normSq2 C) +
      triAreaPt B A D * (normSq2 B + normSq2 A + normSq2 D) := by
  rcases dist_pos_of_det2_pos hs1 with ⟨hc_pos, hb1_pos, ha1_pos⟩
  rcases dist_pos_of_det2_pos hs2 with ⟨_, hb2_pos, ha2_pos⟩
  set d1 := dist A C * dist B C
  set d2 := dist B D * dist A D
  have hd1 : 0 < d1 := mul_pos hb1_pos ha1_pos
  have hd2 : 0 < d2 := mul_pos hb2_pos ha2_pos
  set sC := det2 (B - A) (C - A) / d1
  set sD := det2 (A - B) (D - B) / d2
  have hsin_sum : sC * cosAngle B A D + cosAngle A B C * sD < 0 :=
    sin_sum_neg_of_cos_sum_neg (div_pos hs1 hd1) (div_pos hs2 hd2)
      (sin_cos_sq_eq_one hs1) (sin_cos_sq_eq_one hs2) hcos
  set expr := det2 (A - C) (B - C) * dot2 (B - D) (A - D) +
      dot2 (A - C) (B - C) * det2 (B - D) (A - D)
  have hexpr_eq : expr = d1 * d2 * (sC * cosAngle B A D + cosAngle A B C * sD) := by
    dsimp [expr, sC, sD, cosAngle, d1, d2]
    rw [det2_vertex_shift A B C, det2_vertex_shift B A D]
    have hd1_ne : dist A C * dist B C ≠ 0 := hd1.ne'
    have hd2_ne : dist B D * dist A D ≠ 0 := hd2.ne'
    field_simp
  have hexpr_neg : expr < 0 := by
    rw [hexpr_eq]; exact mul_neg_of_pos_of_neg (mul_pos hd1 hd2) hsin_sum
  have hid_t1 : expr = det2 (B - A) (C - A) * normSq2 (D - A) +
      det2 (A - B) (D - B) * normSq2 (C - A) - normSq2 (B - A) * det2 (D - A) (C - A) := by
    dsimp [expr, det2, dot2, normSq2]; ring
  have hid_t2 : expr = det2 (B - A) (C - A) * normSq2 (B - D) +
      det2 (A - B) (D - B) * normSq2 (B - C) - normSq2 (B - A) * det2 (B - D) (C - D) := by
    dsimp [expr, det2, dot2, normSq2]; ring
  have hid_psi : (triAreaPt A B C * (normSq2 A + normSq2 B + normSq2 C) +
      triAreaPt B A D * (normSq2 B + normSq2 A + normSq2 D)) -
      (triAreaPt A D C * (normSq2 A + normSq2 D + normSq2 C) +
      triAreaPt D B C * (normSq2 D + normSq2 B + normSq2 C)) = -(1 / 2 : ℝ) * expr := by
    dsimp [triAreaPt, expr, det2, dot2, normSq2]; ring
  have hu_pos : 0 < normSq2 (B - A) := by
    rw [normSq2_sub_eq_dist_sq, dist_comm B A]; exact pow_pos hc_pos 2
  refine ⟨?_, ?_, by linarith⟩
  · have : 0 < normSq2 (B - A) * det2 (D - A) (C - A) := by
      nlinarith [normSq2_nonneg (D - A), normSq2_nonneg (C - A)]
    exact (mul_pos_iff_of_pos_left hu_pos).mp this
  · have : 0 < normSq2 (B - A) * det2 (B - D) (C - D) := by
      nlinarith [normSq2_nonneg (B - D), normSq2_nonneg (B - C)]
    exact (mul_pos_iff_of_pos_left hu_pos).mp this
lemma folkman_graham_local_ineq {A B C : P2}
    (hpos : 0 < det2 (B - A) (C - A))
    (ha : 1 ≤ dist B C) (hb : 1 ≤ dist A C) (hc : 1 ≤ dist A B) :
    0 ≤ (2 / Real.sqrt 3) * triAreaPt A B C - 1 / 2 +
      edgeTau B C A + edgeTau A C B + edgeTau A B C := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set a := dist B C; set b := dist A C; set c := dist A B
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hc_pos : 0 < c := by linarith
  set s := (a + b + c) / 2
  set x := s - a; set y := s - b; set z := s - c
  have hx_nn : 0 ≤ x := by
    dsimp [x, s, a, b, c]; have := dist_triangle B A C; rw [dist_comm B A] at this; linarith
  have hy_nn : 0 ≤ y := by
    dsimp [y, s, a, b, c]; have := dist_triangle A B C; linarith
  have hz_nn : 0 ≤ z := by
    dsimp [z, s, a, b, c]; have := dist_triangle A C B; rw [dist_comm C B] at this; linarith
  have hcosC : dot2 (A - C) (B - C) = (a ^ 2 + b ^ 2 - c ^ 2) / 2 := by
    dsimp [a, b, c]; rw [dist_sq_eq B C, dist_sq_eq A C, dist_sq_eq A B]; dsimp [dot2]; ring
  have hcosA : dot2 (B - A) (C - A) = (b ^ 2 + c ^ 2 - a ^ 2) / 2 := by
    dsimp [a, b, c]; rw [dist_sq_eq B C, dist_sq_eq A C, dist_sq_eq A B]; dsimp [dot2]; ring
  have hcosB : dot2 (A - B) (C - B) = (a ^ 2 + c ^ 2 - b ^ 2) / 2 := by
    dsimp [a, b, c]; rw [dist_sq_eq B C, dist_sq_eq A C, dist_sq_eq A B]; dsimp [dot2]; ring
  have hheron : triAreaPt A B C ^ 2 = s * x * y * z := by
    have hlag := det2_lagrange (A - C) (B - C)
    rw [det2_vertex_shift, normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq, hcosC] at hlag
    have h_area : det2 (B - A) (C - A) = 2 * triAreaPt A B C := by dsimp [triAreaPt]; ring
    rw [h_area] at hlag
    change (2 * triAreaPt A B C) ^ 2 + ((a ^ 2 + b ^ 2 - c ^ 2) / 2) ^ 2 = b ^ 2 * a ^ 2 at hlag
    have h_poly : b ^ 2 * a ^ 2 - ((a ^ 2 + b ^ 2 - c ^ 2) / 2) ^ 2 = 4 * (s * x * y * z) := by
      dsimp [s, x, y, z]; ring
    linarith
  have hrhs_eq : 1 / 2 - (edgeTau B C A + edgeTau A C B + edgeTau A B C) =
      2 * x * y * z * (2 * s - 1) / (a * b * c) := by
    dsimp [edgeTau, cosAngle]
    rw [hcosA, hcosB, hcosC, dist_comm B A, dist_comm C A, dist_comm C B]
    change 1 / 2 - (-(1 / 2) * (a - 1) * ((b ^ 2 + c ^ 2 - a ^ 2) / 2 / (c * b)) +
      -(1 / 2) * (b - 1) * ((a ^ 2 + c ^ 2 - b ^ 2) / 2 / (c * a)) +
      -(1 / 2) * (c - 1) * ((a ^ 2 + b ^ 2 - c ^ 2) / 2 / (b * a))) = _
    have ha_ne : a ≠ 0 := ha_pos.ne'; have hb_ne : b ≠ 0 := hb_pos.ne'; have hc_ne : c ≠ 0 := hc_pos.ne'
    dsimp [x, y, z, s]; field_simp; ring
  have h_amgm : 8 * x * y * z ≤ a * b * c := by
    have h1 : 4 * y * z ≤ a ^ 2 := by
      have : a = y + z := by dsimp [y, z, s]; ring
      rw [this]; nlinarith [sq_nonneg (y - z)]
    have h2 : 4 * x * z ≤ b ^ 2 := by
      have : b = x + z := by dsimp [x, z, s]; ring
      rw [this]; nlinarith [sq_nonneg (x - z)]
    have h3 : 4 * x * y ≤ c ^ 2 := by
      have : c = x + y := by dsimp [x, y, s]; ring
      rw [this]; nlinarith [sq_nonneg (x - y)]
    have hprod12 := mul_le_mul h1 h2 (by nlinarith) (sq_nonneg a)
    have hprod123 := mul_le_mul hprod12 h3 (by nlinarith) (mul_nonneg (sq_nonneg a) (sq_nonneg b))
    have hsq : (8 * x * y * z) ^ 2 ≤ (a * b * c) ^ 2 := by
      have hL : (4 * y * z * (4 * x * z)) * (4 * x * y) = (8 * x * y * z) ^ 2 := by ring
      have hR : a ^ 2 * b ^ 2 * c ^ 2 = (a * b * c) ^ 2 := by ring
      linarith
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have h_cubic : 3 * (2 * s - 1) ^ 2 ≤ 8 * s * (a * b * c) := by
    set u := a - 1; set v := b - 1; set w := c - 1
    have hu : 0 ≤ u := by linarith
    have hv : 0 ≤ v := by linarith
    have hw : 0 ≤ w := by linarith
    have h_diff : 8 * s * (a * b * c) - 3 * (2 * s - 1) ^ 2 =
        4 * (u + v + w) + (u + v + w) ^ 2 + 12 * (u * v + v * w + w * u) +
        4 * (u + v + w) * (u * v + v * w + w * u) + 12 * (u * v * w) +
        4 * (u + v + w) * (u * v * w) := by dsimp [s, u, v, w]; ring
    have hsum_nn : 0 ≤ u + v + w := by linarith
    have hp2_nn : 0 ≤ u * v + v * w + w * u :=
      add_nonneg (add_nonneg (mul_nonneg hu hv) (mul_nonneg hv hw)) (mul_nonneg hw hu)
    have hp3_nn : 0 ≤ u * v * w := mul_nonneg (mul_nonneg hu hv) hw
    have hp_prod1 : 0 ≤ (u + v + w) * (u * v + v * w + w * u) := mul_nonneg hsum_nn hp2_nn
    have hp_prod2 : 0 ≤ (u + v + w) * (u * v * w) := mul_nonneg hsum_nn hp3_nn
    have hsq_nn : 0 ≤ (u + v + w) ^ 2 := sq_nonneg _
    linarith
  have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha_pos hb_pos) hc_pos
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hxyz_nn : 0 ≤ x * y * z := mul_nonneg (mul_nonneg hx_nn hy_nn) hz_nn
  have h_key : 3 * (x * y * z) * (2 * s - 1) ^ 2 ≤ s * (a * b * c) ^ 2 := by
    have hA := mul_le_mul h_amgm h_cubic (mul_nonneg (by norm_num) (sq_nonneg _)) habc_pos.le
    linarith
  have h_lhs_pos : 0 < (2 / Real.sqrt 3) * triAreaPt A B C := by
    have : 0 < triAreaPt A B C := by dsimp [triAreaPt]; linarith
    exact mul_pos (div_pos (by norm_num) hs3_pos) this
  have h_sq_cmp : (2 * x * y * z * (2 * s - 1) / (a * b * c)) ^ 2 ≤
      ((2 / Real.sqrt 3) * triAreaPt A B C) ^ 2 := by
    have h_lhs_sq : ((2 / Real.sqrt 3) * triAreaPt A B C) ^ 2 = 4 / 3 * (s * x * y * z) := by
      rw [mul_pow, div_pow, hs3_sq, hheron]; ring
    rw [h_lhs_sq, div_pow, div_le_iff₀ (pow_pos habc_pos 2)]
    have h_mul := mul_le_mul_of_nonneg_left h_key (show 0 ≤ 4 * (x * y * z) / 3 by linarith)
    linarith
  have h_le := (abs_le_of_sq_le_sq' h_sq_cmp h_lhs_pos.le).2
  linarith [hrhs_eq]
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
lemma boundary_link_estimates {d g u v : ℝ}
    (hd : 1 ≤ d) (hg : 0 ≤ g) (hu0 : 0 ≤ u) (hu : u < 1 / 2) (hv0 : 0 ≤ v) (hv : v < 1 / 2)
    (hpyth : g ^ 2 + (u - v) ^ 2 = d ^ 2) :
    let z := |u - v|
    Real.sqrt 3 / 2 ≤ Real.sqrt (1 - z ^ 2) ∧
    Real.sqrt (1 - z ^ 2) ≤ g ∧
    d - g ≤ 1 - Real.sqrt (1 - z ^ 2) ∧
    1 - Real.sqrt (1 - z ^ 2) ≤ (2 - Real.sqrt 3) * z ∧
    ((Real.sqrt 3 - 1) / 2) * (u + v) ≤ g * (u + v) / Real.sqrt 3 - (d - g) / 2 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp only
  set z := |u - v|
  have hz_nn : 0 ≤ z := abs_nonneg _
  have hz_lt : z < 1 / 2 := by dsimp [z]; rw [abs_lt]; constructor <;> linarith
  have hz_sq_eq : z ^ 2 = (u - v) ^ 2 := sq_abs _
  have h1z : 3 / 4 ≤ 1 - z ^ 2 := by nlinarith
  have hsqrt_ge : Real.sqrt 3 / 2 ≤ Real.sqrt (1 - z ^ 2) := by
    have : Real.sqrt 3 / 2 = Real.sqrt (3 / 4) := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    rw [this]; exact Real.sqrt_le_sqrt h1z
  have hsqrt_le_g : Real.sqrt (1 - z ^ 2) ≤ g := by
    have hsq : 1 - z ^ 2 ≤ g ^ 2 := by nlinarith
    exact Real.sqrt_le_iff.mpr ⟨hg, hsq⟩
  have hdg_le1 : d - g ≤ 1 - Real.sqrt (1 - z ^ 2) := by
    have hdg_pos : 0 < d + g := by linarith
    have h1s_pos : 0 < 1 + Real.sqrt (1 - z ^ 2) := by linarith [Real.sqrt_nonneg (1 - z ^ 2)]
    have hid1 : (d - g) * (d + g) = z ^ 2 := by nlinarith
    have hid2 : (1 - Real.sqrt (1 - z ^ 2)) * (1 + Real.sqrt (1 - z ^ 2)) = z ^ 2 := by
      have hsq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith)
      nlinarith
    have hden : 1 + Real.sqrt (1 - z ^ 2) ≤ d + g := by linarith
    have hprod : (d - g) * (1 + Real.sqrt (1 - z ^ 2))
        ≤ (1 - Real.sqrt (1 - z ^ 2)) * (1 + Real.sqrt (1 - z ^ 2)) := by
      have hdg_nn : 0 ≤ d - g := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_right hprod h1s_pos
  have h1s_le2 : 1 - Real.sqrt (1 - z ^ 2) ≤ (2 - Real.sqrt 3) * z := by
    have h1s_pos : 0 < 1 + Real.sqrt (1 - z ^ 2) := by linarith [Real.sqrt_nonneg (1 - z ^ 2)]
    have hcoeff : (2 - Real.sqrt 3) * (1 + Real.sqrt 3 / 2) = 1 / 2 := by
      linear_combination -(1 / 2 : ℝ) * hs3_sq
    have h2s3_nn : 0 ≤ 2 - Real.sqrt 3 := by nlinarith
    have hmul : (1 - Real.sqrt (1 - z ^ 2)) * (1 + Real.sqrt (1 - z ^ 2)) ≤
        ((2 - Real.sqrt 3) * z) * (1 + Real.sqrt (1 - z ^ 2)) := by
      have hsq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith)
      have hL : (1 - Real.sqrt (1 - z ^ 2)) * (1 + Real.sqrt (1 - z ^ 2)) = z ^ 2 := by nlinarith
      have hR1 : (1 / 2 : ℝ) ≤ (2 - Real.sqrt 3) * (1 + Real.sqrt (1 - z ^ 2)) := by nlinarith
      rw [hL]; nlinarith
    exact le_of_mul_le_mul_right hmul h1s_pos
  have hF_ge : ((Real.sqrt 3 - 1) / 2) * (u + v) ≤ g * (u + v) / Real.sqrt 3 - (d - g) / 2 := by
    have hz_le_uv : z ≤ u + v := by dsimp [z]; rw [abs_le]; constructor <;> linarith
    have hg_div : (1 / 2 : ℝ) * (u + v) ≤ g * (u + v) / Real.sqrt 3 := by
      rw [le_div_iff₀ hs3_pos]
      have hg_ge : Real.sqrt 3 / 2 ≤ g := le_trans hsqrt_ge hsqrt_le_g
      nlinarith
    have h2s3_nn : 0 ≤ 2 - Real.sqrt 3 := by nlinarith
    have hdg_uv : d - g ≤ (2 - Real.sqrt 3) * (u + v) :=
      le_trans (le_trans hdg_le1 h1s_le2) (mul_le_mul_of_nonneg_left hz_le_uv h2s3_nn)
    linarith
  exact ⟨hsqrt_ge, hsqrt_le_g, hdg_le1, h1s_le2, hF_ge⟩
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
lemma toC_ofC (z : ℂ) : toC (ofC z) = z := Complex.ext rfl rfl
lemma ofC_toC (p : P2) : ofC (toC p) = p := by
  ext i
  fin_cases i <;> rfl
lemma dist_toC (a b : P2) : dist (toC a) (toC b) = dist a b := by
  rw [Complex.dist_eq_re_im, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [toC, Real.dist_eq, sq_abs]
lemma im_toC (a b c d : P2) :
    (star (toC b - toC a) * (toC d - toC c)).im = det2 (b - a) (d - c) := by
  simp only [toC, det2, p2_sub_zero, p2_sub_one, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring
lemma re_toC (e a b : P2) : (star (toC e) * (toC a - toC b)).re = dot2 e (a - b) := by
  simp only [toC, dot2, p2_sub_zero, p2_sub_one, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring
lemma im_toC_side (o e x : P2) :
    (star (toC o + toC e - toC o) * (toC x - toC o)).im = det2 e (x - o) := by
  rw [add_sub_cancel_left]
  simp only [toC, det2, p2_sub_zero, p2_sub_one, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring
lemma im_toC_zero (a b : P2) : (star (toC a - 0) * (toC b - 0)).im = crossO 0 a b := by
  simp only [toC, crossO, det2, sub_zero, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring
lemma toC_unitVec (t : ℝ) :
    toC (unitVec t) = Complex.exp ((degToRad t : ℂ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]; simp [toC, unitVec]
  · rw [Complex.exp_ofReal_mul_I_im]; simp [toC, unitVec]
lemma toC_unitVec_pow (a θ : ℝ) (j : ℕ) (b : ℝ) (m : ℤ)
    (h : a + θ = b + 60 * j + 360 * m) :
    toC (unitVec (a + θ)) = Complex.exp ((degToRad b : ℂ) * Complex.I) *
      Complex.exp (Real.pi / 3 * Complex.I) ^ j := by
  rw [toC_unitVec, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨m, ?_⟩
  rw [h]
  unfold degToRad
  push_cast
  ring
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
private lemma eq_of_cross_level {m : ℕ} {q : Fin m → P2}
    (h_nocol : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0)
    {B : Finset (Fin m × Fin m)}
    (hB_irrefl : ∀ e ∈ B, e.1 ≠ e.2)
    (hB_supp : ∀ e ∈ B, ∀ x : Fin m, 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1))
    (u : P2) (t : ℝ) {e e' : Fin m × Fin m} (he : e ∈ B) (he' : e' ∈ B)
    (h1 : dot2 (q e.1) u < t) (h2 : t < dot2 (q e.2) u)
    (h3 : dot2 (q e'.1) u < t) (h4 : t < dot2 (q e'.2) u) : e = e' := by
  obtain ⟨a, b⟩ := e
  obtain ⟨c, d⟩ := e'
  simp only at h1 h2 h3 h4
  have hpt : ∀ a b : Fin m, dot2 (q a) u < t → t < dot2 (q b) u → ∃ l : ℝ, 0 < l ∧ l < 1 ∧
      dot2 ((1 - l) • q a + l • q b) u = t := by
    intro a b ha hb
    have hd : 0 < dot2 (q b) u - dot2 (q a) u := by linarith
    refine ⟨(t - dot2 (q a) u) / (dot2 (q b) u - dot2 (q a) u), div_pos (sub_pos.2 ha) hd,
      (div_lt_one hd).2 (by linarith), ?_⟩
    have e : ∀ l : ℝ, dot2 ((1 - l) • q a + l • q b) u =
        dot2 (q a) u + l * (dot2 (q b) u - dot2 (q a) u) := fun l => by
      simp only [dot2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e, div_mul_cancel₀ _ hd.ne']
    ring
  obtain ⟨l, hl0, hl1, hl⟩ := hpt a b h1 h2
  obtain ⟨k, hk0, hk1, hk⟩ := hpt c d h3 h4
  have side : ∀ a b c d : Fin m, (a, b) ∈ B → ∀ k : ℝ, 0 ≤ k → k ≤ 1 →
      0 ≤ det2 (q b - q a) ((1 - k) • q c + k • q d - q a) := by
    intro a b c d hab k hk0 hk1
    have e : det2 (q b - q a) ((1 - k) • q c + k • q d - q a) =
        (1 - k) * det2 (q b - q a) (q c - q a) + k * det2 (q b - q a) (q d - q a) := by
      simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hk1) (hB_supp _ hab c))
      (mul_nonneg hk0 (hB_supp _ hab d))
  have s1 := side a b c d he k hk0.le hk1.le
  have s2 := side c d a b he' l hl0.le hl1.le
  set P := (1 - l) • q a + l • q b with hP
  set Q := (1 - k) • q c + k • q d with hQ
  have key : ∀ a b : Fin m, ∀ X Y : P2, dot2 X u = t → dot2 Y u = t →
      det2 (q b - q a) (X - Y) * normSq2 u =
        (u 0 * (X - Y) 1 - u 1 * (X - Y) 0) * dot2 (q b - q a) u := by
    intro a b X Y hX hY
    have h0 : (X - Y) 0 * u 0 + (X - Y) 1 * u 1 = 0 := by
      simp only [dot2] at hX hY
      simp only [PiLp.sub_apply]
      linear_combination hX - hY
    simp only [det2, dot2, normSq2]
    linear_combination ((q b - q a) 0 * u 1 - (q b - q a) 1 * u 0) * h0
  have hu : 0 < normSq2 u := by
    refine (normSq2_nonneg u).lt_of_ne' fun h => ?_
    have h0 : u 0 = 0 ∧ u 1 = 0 := by
      simp only [normSq2] at h
      constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    simp only [dot2, h0.1, h0.2, mul_zero, add_zero] at h1 h2
    linarith
  have hdot : ∀ a b : Fin m, dot2 (q a) u < t → t < dot2 (q b) u → 0 < dot2 (q b - q a) u := by
    intro a b ha hb
    have e : dot2 (q b - q a) u = dot2 (q b) u - dot2 (q a) u := by
      simp only [dot2, PiLp.sub_apply]; ring
    linarith
  set w := u 0 * (Q - P) 1 - u 1 * (Q - P) 0 with hw
  have e1 : det2 (q b - q a) (Q - q a) = det2 (q b - q a) (Q - P) := by
    simp only [hP, det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e2 : det2 (q d - q c) (P - q c) = -det2 (q d - q c) (Q - P) := by
    simp only [hQ, det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hw0 : 0 ≤ w := by
    refine nonneg_of_mul_nonneg_left ?_ (hdot a b h1 h2)
    rw [← key a b Q P hk hl, ← e1]
    exact mul_nonneg s1 hu.le
  have hw1 : w ≤ 0 := by
    refine nonpos_of_mul_nonpos_left ?_ (hdot c d h3 h4)
    rw [← key c d Q P hk hl]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
  have hz : det2 (q b - q a) (Q - q a) = 0 := by
    have := key a b Q P hk hl
    rw [← hw, le_antisymm hw1 hw0, zero_mul] at this
    rw [e1]
    exact (mul_eq_zero.1 this).resolve_right hu.ne'
  have hsum : (1 - k) * det2 (q b - q a) (q c - q a) + k * det2 (q b - q a) (q d - q a) = 0 := by
    rw [← hz, hQ]
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hc0 := mul_nonneg (sub_nonneg.2 hk1.le) (hB_supp _ he c)
  have hd0 := mul_nonneg hk0.le (hB_supp _ he d)
  have hon : ∀ x : Fin m, det2 (q b - q a) (q x - q a) = 0 → x = a ∨ x = b := by
    intro x hx
    by_contra h
    rw [not_or] at h
    exact h_nocol a b x (hB_irrefl _ he) (Ne.symm h.2) (Ne.symm h.1) hx
  have hc := hon c ((mul_eq_zero.1 (le_antisymm (by linarith) hc0)).resolve_left
    (sub_pos.2 hk1).ne')
  have hd := hon d ((mul_eq_zero.1 (le_antisymm (by linarith) hd0)).resolve_left hk0.ne')
  rcases hc with rfl | rfl
  · rcases hd with rfl | rfl
    · exact absurd rfl (hB_irrefl _ he')
    · rfl
  · linarith
lemma sum_abs_proj_le {m : ℕ} {q : Fin m → P2}
    (h_nocol : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0)
    {B : Finset (Fin m × Fin m)}
    (hB_irrefl : ∀ e ∈ B, e.1 ≠ e.2)
    (hB_bal : ∀ w : Fin m, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card)
    (hB_supp : ∀ e ∈ B, ∀ x : Fin m, 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1))
    (u : P2) {lo hi : ℝ} (h_lohi : lo ≤ hi)
    (hq_lu : ∀ x : Fin m, lo ≤ dot2 (q x) u ∧ dot2 (q x) u ≤ hi) :
    ∑ e ∈ B, |dot2 (q e.2 - q e.1) u| ≤ 2 * (hi - lo) := by
  set f : Fin m → ℝ := fun x => dot2 (q x) u with hf
  have habs : ∀ e : Fin m × Fin m,
      |dot2 (q e.2 - q e.1) u| = 2 * max (f e.2 - f e.1) 0 - (f e.2 - f e.1) := fun e => by
    have h : dot2 (q e.2 - q e.1) u = f e.2 - f e.1 := by
      simp only [hf, dot2, PiLp.sub_apply]; ring
    rw [h]
    rcases le_total 0 (f e.2 - f e.1) with hd | hd
    · rw [abs_of_nonneg hd, max_eq_left hd]; ring
    · rw [abs_of_nonpos hd, max_eq_right hd]; ring
  have hup : ∑ e ∈ B, max (f e.2 - f e.1) 0 ≤ hi - lo := by
    rw [← ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 h_lohi),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => le_max_right _ _]
    have hvol : ∀ e : Fin m × Fin m, ENNReal.ofReal (max (f e.2 - f e.1) 0) =
        MeasureTheory.volume (Set.Ioo (f e.1) (f e.2)) := fun e => by
      rw [Real.volume_Ioo, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le)]
    simp only [hvol, ← Real.volume_Ioo (a := lo)]
    rw [← MeasureTheory.measure_biUnion_finset (fun e he e' he' hne => ?_) fun _ _ =>
      measurableSet_Ioo]
    · exact MeasureTheory.measure_mono (Set.iUnion₂_subset fun e _ =>
        Set.Ioo_subset_Ioo (hq_lu _).1 (hq_lu _).2)
    · exact Set.disjoint_left.2 fun t h h' => hne (eq_of_cross_level h_nocol hB_irrefl hB_supp u t
        he he' h.1 h.2 h'.1 h'.2)
  simp only [habs, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_edge_diff_zero B hB_bal f]
  linarith
lemma integral_abs_cos_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont : Continuous (fun θ : ℝ => |Real.cos θ|) := continuous_abs.comp Real.continuous_cos
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := Real.pi / 2) (c := 2 * Real.pi)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| = 1 := by
    have hcongr : Set.EqOn (fun θ => |Real.cos θ|) Real.cos (Set.uIcc 0 (Real.pi / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
    rw [intervalIntegral.integral_congr hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have h2 : 0 ≤ ∫ θ in (Real.pi / 2)..(2 * Real.pi), |Real.cos θ| :=
    intervalIntegral.integral_nonneg (by linarith) (fun θ _ => abs_nonneg _)
  linarith
lemma integral_abs_dot_unit (w : P2) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |dot2 w !₂[Real.cos θ, Real.sin θ]| =
    (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ|) * ‖w‖ := by
  by_cases hw : w = 0
  · subst hw
    have : (fun θ : ℝ => |dot2 (0 : P2) !₂[Real.cos θ, Real.sin θ]|) = fun _ => 0 := by
      ext θ; simp [dot2]
    rw [this, intervalIntegral.integral_zero, norm_zero, mul_zero]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set c := w 0 / ‖w‖
    set s := w 1 / ‖w‖
    have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]
      have hne : ‖w‖ ≠ 0 := hw_pos.ne'
      field_simp
      exact (norm_sq_eq w).symm
    have hc_le : |c| ≤ 1 := by
      have : c ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg s]
      exact (sq_le_sq.mp this).trans_eq (abs_one)
    rcases abs_le.mp hc_le with ⟨hc_lo, hc_hi⟩
    set α : ℝ := if 0 ≤ s then Real.arccos c else -Real.arccos c
    have hcos_α : Real.cos α = c := by
      dsimp [α]
      split_ifs
      · exact Real.cos_arccos hc_lo hc_hi
      · rw [Real.cos_neg, Real.cos_arccos hc_lo hc_hi]
    have hsin_α : Real.sin α = s := by
      have hsin_acos : Real.sin (Real.arccos c) = |s| := by
        rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      dsimp [α]
      split_ifs with hs
      · rw [hsin_acos, abs_of_nonneg hs]
      · rw [Real.sin_neg, hsin_acos, abs_of_neg (lt_of_not_ge hs), neg_neg]
    have hpt : ∀ θ : ℝ, |dot2 w !₂[Real.cos θ, Real.sin θ]| = ‖w‖ * |Real.cos (θ - α)| := by
      intro θ
      have hw0 : w 0 = ‖w‖ * Real.cos α := by rw [hcos_α]; dsimp [c]; field_simp [hw_pos.ne']
      have hw1 : w 1 = ‖w‖ * Real.sin α := by rw [hsin_α]; dsimp [s]; field_simp [hw_pos.ne']
      have hd : dot2 w !₂[Real.cos θ, Real.sin θ] = ‖w‖ * Real.cos (θ - α) := by
        dsimp [dot2]
        rw [hw0, hw1, Real.cos_sub]
        ring
      rw [hd, abs_mul, abs_of_pos hw_pos]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, mul_comm]
    congr 1
    rw [intervalIntegral.integral_comp_sub_right (fun u => |Real.cos u|) α]
    have hper : Function.Periodic (fun u : ℝ => |Real.cos u|) (2 * Real.pi) := by
      intro u
      simp [Real.cos_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq (-α) 0
    simpa [sub_eq_add_neg, add_comm] using hshift
lemma exists_fin_not_mem {α : Type*} [DecidableEq α] {N : ℕ}
    (f : Fin (N + 1) → α) (hf : Function.Injective f)
    (bad : Finset α) (hbad : bad.card ≤ N) :
    ∃ t : Fin (N + 1), f t ∉ bad := by
  by_contra hall
  have hsub : Finset.univ.image f ⊆ bad := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
    by_contra hnot
    exact hall ⟨t, hnot⟩
  have hcard1 : (Finset.univ.image f).card = N + 1 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hcard2 : (Finset.univ.image f).card ≤ bad.card := Finset.card_le_card hsub
  omega
lemma det2_collinear_symm {A B C : P2} (h : det2 (B - A) (C - A) ≠ 0) :
    det2 (A - B) (C - B) ≠ 0 ∧ det2 (C - A) (B - A) ≠ 0 ∧
    det2 (B - C) (A - C) ≠ 0 ∧ det2 (A - C) (B - C) ≠ 0 ∧ det2 (C - B) (A - B) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0; apply h; dsimp [det2] at h0 ⊢; linarith
  · intro h0; apply h; dsimp [det2] at h0 ⊢; linarith
  · intro h0; apply h; dsimp [det2] at h0 ⊢; linarith
  · intro h0; apply h; dsimp [det2] at h0 ⊢; linarith
  · intro h0; apply h; dsimp [det2] at h0 ⊢; linarith
lemma perturb_prefix {m : ℕ} (p : Fin m → P2) {δ : ℝ} (hδ : 0 < δ) :
    ∀ r : ℕ, (hr : r ≤ m) →
      ∃ q : Fin r → P2,
        (∀ i : Fin r, ‖q i - p ⟨i.1, by omega⟩‖ ≤ δ) ∧
        (∀ i j : Fin r, i ≠ j → (q i) 0 ≠ (q j) 0) ∧
        (∀ i j k : Fin r, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0) := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro hr
    rcases ih (by omega) with ⟨q, hq_norm, hq_x, hq_col⟩
    set pr : P2 := p ⟨r, by omega⟩
    let stepX : ℝ := δ / (2 * ((r : ℝ) + 1))
    have hstepX : 0 < stepX := div_pos hδ (by positivity)
    let xCand (t : Fin (r + 1)) : ℝ := pr 0 + (t.1 : ℝ) * stepX
    have hxCand_inj : Function.Injective xCand := by
      intro t1 t2 heq
      dsimp [xCand] at heq
      have hmul : (t1.1 : ℝ) * stepX = (t2.1 : ℝ) * stepX := by linarith
      have hnat : (t1.1 : ℝ) = (t2.1 : ℝ) := mul_right_cancel₀ hstepX.ne' hmul
      exact Fin.ext (Nat.cast_injective hnat)
    let badX : Finset ℝ := Finset.univ.image (fun i : Fin r => (q i) 0)
    have hbadX : badX.card ≤ r := by
      calc badX.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := Finset.card_fin r
    rcases exists_fin_not_mem xCand hxCand_inj badX hbadX with ⟨t0, ht0⟩
    set xr := xCand t0
    have hxr_ne : ∀ i : Fin r, xr ≠ (q i) 0 := by
      intro i heq
      apply ht0
      rw [heq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hxr_dist : |xr - pr 0| ≤ δ / 2 := by
      have hdiff : xr - pr 0 = (t0.1 : ℝ) * stepX := by dsimp [xr, xCand]; ring
      rw [hdiff, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hstepX.le)]
      have ht_le : (t0.1 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : t0.1 ≤ r + 1)
      calc (t0.1 : ℝ) * stepX ≤ ((r : ℝ) + 1) * stepX := mul_le_mul_of_nonneg_right ht_le hstepX.le
        _ = δ / 2 := by dsimp [stepX]; field_simp
    set M := r * r
    let stepY : ℝ := δ / (2 * ((M : ℝ) + 1))
    have hstepY : 0 < stepY := div_pos hδ (by positivity)
    let yCand (s : Fin (M + 1)) : ℝ := pr 1 + (s.1 : ℝ) * stepY
    have hyCand_inj : Function.Injective yCand := by
      intro s1 s2 heq
      dsimp [yCand] at heq
      have hmul : (s1.1 : ℝ) * stepY = (s2.1 : ℝ) * stepY := by linarith
      have hnat : (s1.1 : ℝ) = (s2.1 : ℝ) := mul_right_cancel₀ hstepY.ne' hmul
      exact Fin.ext (Nat.cast_injective hnat)
    let badYOf (ij : Fin r × Fin r) : ℝ :=
      (q ij.1) 1 + ((q ij.2) 1 - (q ij.1) 1) / ((q ij.2) 0 - (q ij.1) 0) * (xr - (q ij.1) 0)
    let badY : Finset ℝ := (Finset.univ : Finset (Fin r × Fin r)).image badYOf
    have hbadY : badY.card ≤ M := by
      calc badY.card ≤ (Finset.univ : Finset (Fin r × Fin r)).card := Finset.card_image_le
        _ = r * r := by simp
    rcases exists_fin_not_mem yCand hyCand_inj badY hbadY with ⟨s0, hs0⟩
    set yr := yCand s0
    have hyr_dist : |yr - pr 1| ≤ δ / 2 := by
      have hdiff : yr - pr 1 = (s0.1 : ℝ) * stepY := by dsimp [yr, yCand]; ring
      rw [hdiff, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hstepY.le)]
      have hs_le : (s0.1 : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : s0.1 ≤ M + 1)
      calc (s0.1 : ℝ) * stepY ≤ ((M : ℝ) + 1) * stepY := mul_le_mul_of_nonneg_right hs_le hstepY.le
        _ = δ / 2 := by dsimp [stepY]; field_simp
    set qr : P2 := !₂[xr, yr]
    have hqr_norm : ‖qr - pr‖ ≤ δ := by
      have hsq : ‖qr - pr‖ ^ 2 ≤ δ ^ 2 := by
        rw [norm_sq_eq]
        change (xr - pr 0) ^ 2 + (yr - pr 1) ^ 2 ≤ δ ^ 2
        have hx2 : (xr - pr 0) ^ 2 ≤ (δ / 2) ^ 2 :=
          sq_le_sq.mpr (hxr_dist.trans_eq (abs_of_pos (half_pos hδ)).symm)
        have hy2 : (yr - pr 1) ^ 2 ≤ (δ / 2) ^ 2 :=
          sq_le_sq.mpr (hyr_dist.trans_eq (abs_of_pos (half_pos hδ)).symm)
        linarith [sq_nonneg δ]
      exact (abs_le_of_sq_le_sq' hsq hδ.le).2
    have hqr_nocol : ∀ i j : Fin r, i ≠ j → det2 (q j - q i) (qr - q i) ≠ 0 := by
      intro i j hij hdet0
      apply hs0
      have hdx : (q j) 0 - (q i) 0 ≠ 0 := sub_ne_zero.mpr (hq_x j i hij.symm)
      have hy_eq : yr = badYOf (i, j) := by
        dsimp [det2, qr] at hdet0
        change ((q j) 0 - (q i) 0) * (yr - (q i) 1) - ((q j) 1 - (q i) 1) * (xr - (q i) 0) = 0 at hdet0
        dsimp [badYOf]
        field_simp [hdx]
        linarith
      rw [hy_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))
    let q' : Fin (r + 1) → P2 := fun i =>
      if h : i.1 < r then q ⟨i.1, h⟩ else qr
    have cast_ne : ∀ {a b : Fin (r + 1)} (ha : a.1 < r) (hb : b.1 < r),
        a ≠ b → (⟨a.1, ha⟩ : Fin r) ≠ ⟨b.1, hb⟩ := by
      intro a b ha hb hab heq
      apply hab
      ext
      exact congrArg (Fin.val : Fin r → ℕ) heq
    refine ⟨q', ?_, ?_, ?_⟩
    · intro i
      dsimp [q']
      split_ifs with hi
      · exact hq_norm ⟨i.1, hi⟩
      · have hir : i.1 = r := by omega
        have hp_eq : p ⟨i.1, by omega⟩ = pr := by congr 1; ext; exact hir
        rw [hp_eq]
        exact hqr_norm
    · intro i j hij
      by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> simp only [q', hi, hj, dite_true, dite_false]
      · exact hq_x _ _ (cast_ne hi hj hij)
      · exact (hxr_ne ⟨i.1, hi⟩).symm
      · exact hxr_ne ⟨j.1, hj⟩
      · exfalso; apply hij; ext; omega
    · intro i j k hij hjk hik
      by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> by_cases hk : k.1 < r <;>
        simp only [q', hi, hj, hk, dite_true, dite_false]
      · exact hq_col _ _ _ (cast_ne hi hj hij) (cast_ne hj hk hjk) (cast_ne hi hk hik)
      · exact hqr_nocol _ _ (cast_ne hi hj hij)
      · exact (det2_collinear_symm (hqr_nocol _ _ (cast_ne hi hk hik))).2.1
      · exfalso; apply hjk; ext; omega
      · exact (det2_collinear_symm (hqr_nocol _ _ (cast_ne hj hk hjk))).2.2.2.1
      · exfalso; apply hik; ext; omega
      · exfalso; apply hij; ext; omega
      · exfalso; apply hij; ext; omega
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
lemma stage_base {m : ℕ} (hm : 3 ≤ m) {q : Fin m → P2}
    (hq_nocol : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0) :
    StageState q 3 := by
  let v0 : Fin m := ⟨0, by omega⟩
  let v1 : Fin m := ⟨1, by omega⟩
  let v2 : Fin m := ⟨2, by omega⟩
  have h01 : v0 ≠ v1 := by intro h; injection h; omega
  have h12 : v1 ≠ v2 := by intro h; injection h; omega
  have h02 : v0 ≠ v2 := by intro h; injection h; omega
  have build_single : ∀ (a b : Fin m), a.1 < 3 → b.1 < 3 → v0 < a → v0 < b → a ≠ b →
      (∀ x : Fin m, x.1 < 3 → x = v0 ∨ x = a ∨ x = b) →
      0 < det2 (q a - q v0) (q b - q v0) → StageState q 3 := by
    intro a b ha3 hb3 hv0a hv0b hab hcover hpos
    let t0 : Tri m := (v0, a, b)
    let F : Finset (Tri m) := {t0}
    let B : Finset (Fin m × Fin m) := {(v0, a), (a, b), (b, v0)}
    have hv0_ne_a : v0 ≠ a := hv0a.ne
    have hv0_ne_b : v0 ≠ b := hv0b.ne
    have he12 : (v0, a) ≠ (a, b) := by intro h; injection h with h' _; exact hv0_ne_a h'
    have he23 : (a, b) ≠ (b, v0) := by intro h; injection h with h' _; exact hab h'
    have he13 : (v0, a) ≠ (b, v0) := by intro h; injection h with h' _; exact hv0_ne_b h'
    have hB_card : B.card = 3 := by
      dsimp [B]
      rw [Finset.card_insert_of_notMem (by simp [he12, he13]), Finset.card_pair he23]
    have hB_eq_edges : triEdges t0 = B := rfl
    have hswap_not_B : ∀ e ∈ B, e.swap ∉ B := by
      intro e he
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with rfl | rfl | rfl <;> simp only [Prod.swap, Prod.mk.injEq, not_or]
      · exact ⟨fun h => hv0_ne_a h.1.symm, fun h => hv0_ne_b h.2, fun h => hab h.1⟩
      · exact ⟨fun h => hv0_ne_b h.1.symm, fun h => hab h.1.symm, fun h => hv0_ne_a h.2.symm⟩
      · exact ⟨fun h => hab h.2.symm, fun h => hv0_ne_a h.1, fun h => hv0_ne_b h.1⟩
    have hfilt_card : ∀ e : Fin m × Fin m,
        (F.filter (fun t => e ∈ triEdges t)).card = if e ∈ B then 1 else 0 := by
      intro e
      dsimp [F]
      rw [Finset.filter_singleton, hB_eq_edges]
      split_ifs <;> simp
    refine ⟨⟨F, B, ?_, ?_, ?_, ?_, ?_, ?_, ⟨t0, Finset.mem_singleton_self t0⟩⟩⟩
    · intro t ht
      rw [Finset.mem_singleton.mp ht]
      exact ⟨by change 0 < 3; omega, ha3, hb3⟩
    · intro e he
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨by change 0 < 3; omega, ha3, hv0_ne_a⟩
      · exact ⟨ha3, hb3, hab⟩
      · exact ⟨hb3, by change 0 < 3; omega, hv0_ne_b.symm⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht; rw [Finset.mem_singleton.mp ht]; exact ⟨hv0a, hv0b⟩
      · intro t ht; rw [Finset.mem_singleton.mp ht]; exact hpos
      · intro t1 ht1 t2 ht2 hne
        exfalso; exact hne ((Finset.mem_singleton.mp ht1).trans (Finset.mem_singleton.mp ht2).symm)
      · intro e; rw [hfilt_card]; split_ifs <;> omega
      · intro e he
        rw [hfilt_card, if_pos he, hfilt_card, if_neg (hswap_not_B e he)]
        exact ⟨rfl, rfl⟩
      · intro e he1 he2
        rw [hfilt_card, if_neg he1, hfilt_card, if_neg he2]
    · intro w
      dsimp only [B]
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton,
          Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      dsimp only
      by_cases hw0 : v0 = w
      · subst hw0
        have ha0 : a ≠ v0 := hv0_ne_a.symm
        have hb0 : b ≠ v0 := hv0_ne_b.symm
        simp [ha0, hb0]
      · by_cases hwa : a = w
        · subst hwa
          have h0a : v0 ≠ a := hv0_ne_a
          have hba : b ≠ a := hab.symm
          simp [h0a, hba]
        · by_cases hwb : b = w
          · subst hwb
            simp [hv0_ne_b, hab]
          · simp [hw0, hwa, hwb]
    · intro e he x hx3
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at he
      rcases hcover x hx3 with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;>
        (dsimp [det2] at hpos ⊢; linarith)
    · rw [Finset.card_singleton, hB_card]
  have hdet_ne := hq_nocol v0 v1 v2 h01 h12 h02
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · apply build_single v2 v1 (by change 2 < 3; omega) (by change 1 < 3; omega)
      (by change 0 < 2; omega) (by change 0 < 1; omega) h12.symm
    · intro x hx3
      rcases (by omega : x.1 = 0 ∨ x.1 = 2 ∨ x.1 = 1) with hx | hx | hx
      · left; ext; exact hx
      · right; left; ext; exact hx
      · right; right; ext; exact hx
    · dsimp [det2] at hneg ⊢; linarith
  · apply build_single v1 v2 (by change 1 < 3; omega) (by change 2 < 3; omega)
      (by change 0 < 1; omega) (by change 0 < 2; omega) h12
    · intro x hx3
      rcases (by omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with hx | hx | hx
      · left; ext; exact hx
      · right; left; ext; exact hx
      · right; right; ext; exact hx
    · exact hpos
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
lemma exists_initial_triangulation {m : ℕ} (hm : 3 ≤ m) {q : Fin m → P2}
    (hq_x : ∀ i j : Fin m, i < j → (q i) 0 < (q j) 0)
    (hq_nocol : ∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0) :
    ∃ (F : Finset (Tri m)) (B : Finset (Fin m × Fin m)),
      IsValidTri q B F ∧
      (∀ e ∈ B, e.1 ≠ e.2) ∧
      (∀ w : Fin m, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card) ∧
      (∀ e ∈ B, ∀ x : Fin m, 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1)) ∧
      2 * m = 2 + F.card + B.card := by
  have hall : ∀ k : ℕ, k + 3 ≤ m → StageState q (k + 3) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq0 : 0 + 3 = 3 := rfl
      rw [heq0]
      exact stage_base hm hq_nocol
    | succ k ih =>
      intro hk
      have hstep := stage_step hq_x hq_nocol (show 3 ≤ k + 3 by omega) (show (k + 3) + 1 ≤ m by omega) (ih (by omega))
      have heq1 : (k + 1) + 3 = (k + 3) + 1 := by omega
      rwa [heq1]
  have hm_eq : (m - 3) + 3 = m := by omega
  have hSm : StageState q m := by
    have := hall (m - 3) (by omega)
    rwa [hm_eq] at this
  rcases hSm.exists_FB with ⟨F, B, _, hB_sub, hV, hB_deg, hB_supp, heuler, _⟩
  exact ⟨F, B, hV, fun e he => (hB_sub e he).2.2, fun w => (hB_deg w).1,
    fun e he x => hB_supp e he x x.2, heuler⟩
noncomputable def psiTri {m : ℕ} (q : Fin m → P2) (t : Tri m) : ℝ :=
  triAreaPt (q t.1) (q t.2.1) (q t.2.2) *
    (normSq2 (q t.1) + normSq2 (q t.2.1) + normSq2 (q t.2.2))
noncomputable def psi {m : ℕ} (q : Fin m → P2) (F : Finset (Tri m)) : ℝ :=
  ∑ t ∈ F, psiTri q t
lemma barycentric_mem_openTriPt {A B C : P2} (hs : 0 < det2 (B - A) (C - A))
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = 1) :
    openTriPt A B C (α • A + β • B + γ • C) := by
  refine ⟨?_, ?_, ?_⟩
  · have hid : det2 (B - A) ((α • A + β • B + γ • C) - A) = γ * det2 (B - A) (C - A) := by
      have ha : α = 1 - β - γ := by linarith
      dsimp [det2]
      change (B.ofLp 0 - A.ofLp 0) * ((α * A.ofLp 1 + β * B.ofLp 1 + γ * C.ofLp 1) - A.ofLp 1) -
        (B.ofLp 1 - A.ofLp 1) * ((α * A.ofLp 0 + β * B.ofLp 0 + γ * C.ofLp 0) - A.ofLp 0) = _
      rw [ha]; ring
    rw [hid]; exact mul_pos hγ hs
  · have hid : det2 (C - B) ((α • A + β • B + γ • C) - B) = α * det2 (B - A) (C - A) := by
      have hb : β = 1 - α - γ := by linarith
      dsimp [det2]
      change (C.ofLp 0 - B.ofLp 0) * ((α * A.ofLp 1 + β * B.ofLp 1 + γ * C.ofLp 1) - B.ofLp 1) -
        (C.ofLp 1 - B.ofLp 1) * ((α * A.ofLp 0 + β * B.ofLp 0 + γ * C.ofLp 0) - B.ofLp 0) = _
      rw [hb]; ring
    rw [hid]; exact mul_pos hα hs
  · have hid : det2 (A - C) ((α • A + β • B + γ • C) - C) = β * det2 (B - A) (C - A) := by
      have hc : γ = 1 - α - β := by linarith
      dsimp [det2]
      change (A.ofLp 0 - C.ofLp 0) * ((α * A.ofLp 1 + β * B.ofLp 1 + γ * C.ofLp 1) - C.ofLp 1) -
        (A.ofLp 1 - C.ofLp 1) * ((α * A.ofLp 0 + β * B.ofLp 0 + γ * C.ofLp 0) - C.ofLp 0) = _
      rw [hc]; ring
    rw [hid]; exact mul_pos hβ hs
lemma canonTri_psiTri {m : ℕ} (q : Fin m → P2) (a b c : Fin m) :
    psiTri q (canonTri a b c) =
    triAreaPt (q a) (q b) (q c) * (normSq2 (q a) + normSq2 (q b) + normSq2 (q c)) := by
  dsimp [psiTri, triAreaPt]
  rw [canonTri_det2]
  congr 1
  dsimp [canonTri]
  split_ifs <;> ring
lemma exists_small_pos_five {a1 a2 a3 a4 a5 : ℝ}
    (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3) (h4 : 0 < a4) (h5 : 0 < a5)
    (b1 b2 b3 b4 b5 : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      0 < a1 + ε * b1 ∧ 0 < a2 + ε * b2 ∧ 0 < a3 + ε * b3 ∧ 0 < a4 + ε * b4 ∧ 0 < a5 + ε * b5 := by
  set m0 := min a1 (min a2 (min a3 (min a4 a5)))
  have hm0 : 0 < m0 := lt_min h1 (lt_min h2 (lt_min h3 (lt_min h4 h5)))
  set M := 1 + |b1| + |b2| + |b3| + |b4| + |b5|
  have hM : 0 < M := by
    have := abs_nonneg b1; have := abs_nonneg b2; have := abs_nonneg b3
    have := abs_nonneg b4; have := abs_nonneg b5
    dsimp [M]; linarith
  set ε := min (1 / 2 : ℝ) (m0 / (2 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hm0 (by linarith))
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεM : ε * M ≤ m0 / 2 := by
    have hle : ε ≤ m0 / (2 * M) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right hle hM.le
    have hne : M ≠ 0 := hM.ne'
    have heq : m0 / (2 * M) * M = m0 / 2 := by field_simp [hne]
    linarith
  have bound_one : ∀ {a b : ℝ}, m0 ≤ a → |b| ≤ M - 1 → 0 < a + ε * b := by
    intro a b ha hb
    have hneg_b : -M ≤ b := by have := neg_abs_le b; linarith
    have hmul : - (ε * M) ≤ ε * b := by
      have := mul_le_mul_of_nonneg_left hneg_b hε_pos.le
      linarith
    linarith
  have hm1 : m0 ≤ a1 := min_le_left _ _
  have hm2 : m0 ≤ a2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm3 : m0 ≤ a3 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hm4 : m0 ≤ a4 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hm5 : m0 ≤ a5 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hb_nonneg : 0 ≤ |b1| ∧ 0 ≤ |b2| ∧ 0 ≤ |b3| ∧ 0 ≤ |b4| ∧ 0 ≤ |b5| :=
    ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _⟩
  refine ⟨ε, hε_pos, hε_lt1,
    bound_one hm1 (by dsimp [M]; linarith),
    bound_one hm2 (by dsimp [M]; linarith),
    bound_one hm3 (by dsimp [M]; linarith),
    bound_one hm4 (by dsimp [M]; linarith),
    bound_one hm5 (by dsimp [M]; linarith)⟩
lemma quad_outer_pos {A B C D p : P2}
    (hs1 : 0 < det2 (B - A) (C - A))
    (hs2 : 0 < det2 (A - B) (D - B))
    (hu1 : 0 < det2 (D - A) (C - A))
    (hu2 : 0 < det2 (B - D) (C - D))
    (hp : openTriPt A D C p ∨ openTriPt D B C p) :
    0 < det2 (D - A) (p - A) ∧ 0 < det2 (B - D) (p - D) ∧
    0 < det2 (C - B) (p - B) ∧ 0 < det2 (A - C) (p - C) := by
  rcases hp with hp1 | hp2
  · refine ⟨hp1.1, ?_, ?_, hp1.2.2⟩
    · rcases openTriPt_barycentric hu1 hp1 with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hid : det2 (B - D) ((α • A + β • D + γ • C) - D) =
          α * det2 (A - B) (D - B) + γ * det2 (B - D) (C - D) := by
        have hb : β = 1 - α - γ := by linarith
        dsimp [det2]
        change (B.ofLp 0 - D.ofLp 0) * ((α * A.ofLp 1 + β * D.ofLp 1 + γ * C.ofLp 1) - D.ofLp 1) -
          (B.ofLp 1 - D.ofLp 1) * ((α * A.ofLp 0 + β * D.ofLp 0 + γ * C.ofLp 0) - D.ofLp 0) = _
        rw [hb]; ring
      rw [hid]; exact add_pos (mul_pos hα hs2) (mul_pos hγ hu2)
    · rcases openTriPt_barycentric hu1 hp1 with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hid : det2 (C - B) ((α • A + β • D + γ • C) - B) =
          α * det2 (B - A) (C - A) + β * det2 (B - D) (C - D) := by
        have hc : γ = 1 - α - β := by linarith
        dsimp [det2]
        change (C.ofLp 0 - B.ofLp 0) * ((α * A.ofLp 1 + β * D.ofLp 1 + γ * C.ofLp 1) - B.ofLp 1) -
          (C.ofLp 1 - B.ofLp 1) * ((α * A.ofLp 0 + β * D.ofLp 0 + γ * C.ofLp 0) - B.ofLp 0) = _
        rw [hc]; ring
      rw [hid]; exact add_pos (mul_pos hα hs1) (mul_pos hβ hu2)
  · refine ⟨?_, hp2.1, hp2.2.1, ?_⟩
    · rcases openTriPt_barycentric hu2 hp2 with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hid : det2 (D - A) ((α • D + β • B + γ • C) - A) =
          β * det2 (A - B) (D - B) + γ * det2 (D - A) (C - A) := by
        have ha : α = 1 - β - γ := by linarith
        dsimp [det2]
        change (D.ofLp 0 - A.ofLp 0) * ((α * D.ofLp 1 + β * B.ofLp 1 + γ * C.ofLp 1) - A.ofLp 1) -
          (D.ofLp 1 - A.ofLp 1) * ((α * D.ofLp 0 + β * B.ofLp 0 + γ * C.ofLp 0) - A.ofLp 0) = _
        rw [ha]; ring
      rw [hid]; exact add_pos (mul_pos hβ hs2) (mul_pos hγ hu1)
    · rcases openTriPt_barycentric hu2 hp2 with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hid : det2 (A - C) ((α • D + β • B + γ • C) - C) =
          α * det2 (D - A) (C - A) + β * det2 (B - A) (C - A) := by
        have hc : γ = 1 - α - β := by linarith
        dsimp [det2]
        change (A.ofLp 0 - C.ofLp 0) * ((α * D.ofLp 1 + β * B.ofLp 1 + γ * C.ofLp 1) - C.ofLp 1) -
          (A.ofLp 1 - C.ofLp 1) * ((α * D.ofLp 0 + β * B.ofLp 0 + γ * C.ofLp 0) - C.ofLp 0) = _
        rw [hc]; ring
      rw [hid]; exact add_pos (mul_pos hα hu1) (mul_pos hβ hs1)
lemma quad_open_disj_third {A B C D E1 E2 E3 p : P2}
    (hs1 : 0 < det2 (B - A) (C - A))
    (hs2 : 0 < det2 (A - B) (D - B))
    (hu1 : 0 < det2 (D - A) (C - A))
    (hu2 : 0 < det2 (B - D) (C - D))
    (hp_new : openTriPt A D C p ∨ openTriPt D B C p)
    (hp_E : openTriPt E1 E2 E3 p) :
    (∃ q' : P2, openTriPt A B C q' ∧ openTriPt E1 E2 E3 q') ∨
    (∃ q' : P2, openTriPt B A D q' ∧ openTriPt E1 E2 E3 q') := by
  rcases quad_outer_pos hs1 hs2 hu1 hu2 hp_new with ⟨ho1, ho2, ho3, ho4⟩
  rcases lt_trichotomy 0 (det2 (B - A) (p - A)) with hpos | hzero | hneg
  · exact Or.inl ⟨p, ⟨hpos, ho3, ho4⟩, hp_E⟩
  ·
    let n : P2 := !₂[-(B.ofLp 1 - A.ofLp 1), B.ofLp 0 - A.ofLp 0]
    have hAB_pos : 0 < (B.ofLp 0 - A.ofLp 0) ^ 2 + (B.ofLp 1 - A.ofLp 1) ^ 2 := by
      by_contra hle
      have h0 : B.ofLp 0 - A.ofLp 0 = 0 := by nlinarith [sq_nonneg (B.ofLp 0 - A.ofLp 0), sq_nonneg (B.ofLp 1 - A.ofLp 1)]
      have h1 : B.ofLp 1 - A.ofLp 1 = 0 := by nlinarith [sq_nonneg (B.ofLp 0 - A.ofLp 0), sq_nonneg (B.ofLp 1 - A.ofLp 1)]
      dsimp [det2] at hs1
      rw [h0, h1] at hs1
      linarith
    rcases hp_E with ⟨he1, he2, he3⟩
    rcases exists_small_pos_five ho3 ho4 he1 he2 he3
      (det2 (C - B) n) (det2 (A - C) n) (det2 (E2 - E1) n) (det2 (E3 - E2) n) (det2 (E1 - E3) n) with
      ⟨ε, hε_pos, _, g1, g2, g3, g4, g5⟩
    let q' : P2 := p + ε • n
    have hlin : ∀ X Y : P2, det2 (Y - X) (q' - X) = det2 (Y - X) (p - X) + ε * det2 (Y - X) n := by
      intro X Y
      dsimp [q', det2]
      change (Y.ofLp 0 - X.ofLp 0) * ((p.ofLp 1 + ε * n.ofLp 1) - X.ofLp 1) -
        (Y.ofLp 1 - X.ofLp 1) * ((p.ofLp 0 + ε * n.ofLp 0) - X.ofLp 0) = _
      ring
    have hBA_pos : 0 < det2 (B - A) (q' - A) := by
      rw [hlin A B, ← hzero, zero_add]
      have hid : det2 (B - A) n = (B.ofLp 0 - A.ofLp 0) ^ 2 + (B.ofLp 1 - A.ofLp 1) ^ 2 := by
        dsimp [det2, n]; ring
      rw [hid]
      exact mul_pos hε_pos hAB_pos
    refine Or.inl ⟨q', ⟨hBA_pos, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [hlin B C]; exact g1
    · rw [hlin C A]; exact g2
    · rw [hlin E1 E2]; exact g3
    · rw [hlin E2 E3]; exact g4
    · rw [hlin E3 E1]; exact g5
  · have hAB_pos : 0 < det2 (A - B) (p - B) := by
      dsimp [det2] at hneg ⊢; linarith
    exact Or.inr ⟨p, ⟨hAB_pos, ho1, ho2⟩, hp_E⟩
lemma quad_diag_probe_dc {A B C D E : P2}
    (hs1 : 0 < det2 (B - A) (C - A))
    (hs2 : 0 < det2 (A - B) (D - B))
    (hu1 : 0 < det2 (D - A) (C - A))
    (hE : 0 < det2 (C - D) (E - D)) :
    ∃ p : P2, openTriPt A D C p ∧ openTriPt D C E p := by
  set s1 := det2 (B - A) (C - A)
  set s2 := det2 (A - B) (D - B)
  have hs12 : 0 < s1 + s2 := add_pos hs1 hs2
  set wC := s2 / (s1 + s2)
  set wD := s1 / (s1 + s2)
  have hwC : 0 < wC := div_pos hs2 hs12
  have hwD : 0 < wD := div_pos hs1 hs12
  have hw_sum : wC + wD = 1 := by dsimp [wC, wD]; field_simp [hs12.ne']; ring
  set M : P2 := wC • C + wD • D
  have hM1 : 0 < det2 (D - A) (M - A) := by
    have hid : det2 (D - A) (M - A) = wC * det2 (D - A) (C - A) := by
      have hd : wD = 1 - wC := by linarith
      dsimp [M, det2]
      change (D.ofLp 0 - A.ofLp 0) * ((wC * C.ofLp 1 + wD * D.ofLp 1) - A.ofLp 1) -
        (D.ofLp 1 - A.ofLp 1) * ((wC * C.ofLp 0 + wD * D.ofLp 0) - A.ofLp 0) = _
      rw [hd]; ring
    rw [hid]; exact mul_pos hwC hu1
  have hM3 : 0 < det2 (A - C) (M - C) := by
    have hid : det2 (A - C) (M - C) = wD * det2 (D - A) (C - A) := by
      have hc : wC = 1 - wD := by linarith
      dsimp [M, det2]
      change (A.ofLp 0 - C.ofLp 0) * ((wC * C.ofLp 1 + wD * D.ofLp 1) - C.ofLp 1) -
        (A.ofLp 1 - C.ofLp 1) * ((wC * C.ofLp 0 + wD * D.ofLp 0) - C.ofLp 0) = _
      rw [hc]; ring
    rw [hid]; exact mul_pos hwD hu1
  rcases exists_small_pos_five hM1 hM3 one_pos one_pos one_pos
    (det2 (D - A) (E - M)) (det2 (A - C) (E - M)) 0 0 0 with
    ⟨ε, hε_pos, hε_lt1, hp1, hp3, _, _, _⟩
  set p : P2 := (1 - ε) • M + ε • E
  have hlin : ∀ X Y : P2, det2 (Y - X) (p - X) = det2 (Y - X) (M - X) + ε * det2 (Y - X) (E - M) := by
    intro X Y
    dsimp [p, det2]
    change (Y.ofLp 0 - X.ofLp 0) * (((1 - ε) * M.ofLp 1 + ε * E.ofLp 1) - X.ofLp 1) -
      (Y.ofLp 1 - X.ofLp 1) * (((1 - ε) * M.ofLp 0 + ε * E.ofLp 0) - X.ofLp 0) = _
    ring
  have hp2 : 0 < det2 (C - D) (p - D) := by
    have hid : det2 (C - D) (p - D) = ε * det2 (C - D) (E - D) := by
      have hd : wD = 1 - wC := by linarith
      dsimp [p, M, det2]
      change (C.ofLp 0 - D.ofLp 0) * (((1 - ε) * (wC * C.ofLp 1 + wD * D.ofLp 1) + ε * E.ofLp 1) - D.ofLp 1) -
        (C.ofLp 1 - D.ofLp 1) * (((1 - ε) * (wC * C.ofLp 0 + wD * D.ofLp 0) + ε * E.ofLp 0) - D.ofLp 0) = _
      rw [hd]; ring
    rw [hid]; exact mul_pos hε_pos hE
  have hp_bary : p = ((1 - ε) * wD) • D + ((1 - ε) * wC) • C + ε • E := by
    dsimp [p, M]
    apply p2_ext
    · change (1 - ε) * (wC * C.ofLp 0 + wD * D.ofLp 0) + ε * E.ofLp 0 =
        ((1 - ε) * wD) * D.ofLp 0 + ((1 - ε) * wC) * C.ofLp 0 + ε * E.ofLp 0
      ring
    · change (1 - ε) * (wC * C.ofLp 1 + wD * D.ofLp 1) + ε * E.ofLp 1 =
        ((1 - ε) * wD) * D.ofLp 1 + ((1 - ε) * wC) * C.ofLp 1 + ε * E.ofLp 1
      ring
  have hp_DCE : openTriPt D C E p := by
    rw [hp_bary]
    exact barycentric_mem_openTriPt hE (mul_pos (by linarith) hwD) (mul_pos (by linarith) hwC) hε_pos
      (by linear_combination (1 - ε) * hw_sum)
  refine ⟨p, ⟨?_, hp2, ?_⟩, hp_DCE⟩
  · rw [hlin A D]; exact hp1
  · rw [hlin C A]; exact hp3
lemma quad_diag_probe_cd {A B C D E : P2}
    (hs1 : 0 < det2 (B - A) (C - A))
    (hs2 : 0 < det2 (A - B) (D - B))
    (hu2 : 0 < det2 (B - D) (C - D))
    (hE : 0 < det2 (D - C) (E - C)) :
    ∃ p : P2, openTriPt D B C p ∧ openTriPt C D E p := by
  have hu1' : 0 < det2 (C - B) (D - B) := by dsimp [det2] at hu2 ⊢; linarith
  rcases quad_diag_probe_dc hs2 hs1 hu1' hE with ⟨p, hp1, hp2⟩
  refine ⟨p, ?_, hp2⟩
  dsimp [openTriPt] at hp1 ⊢
  tauto
lemma opp_of_mem_triEdges {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F : Finset (Tri m)} (hV : IsValidTri q B F) {t : Tri m} (ht : t ∈ F)
    {u v : Fin m} (huv : (u, v) ∈ triEdges t) :
    ∃ w : Fin m, 0 < det2 (q v - q u) (q w - q u) ∧ t = canonTri u v w ∧
      triEdges t = {(u, v), (v, w), (w, u)} := by
  have hc := hV.canon t ht
  have ho := hV.orient t ht
  rcases tri_distinct_of_det2_pos ho with ⟨hab, hbc, hac⟩
  have ht_self := (canonTri_eq_self hc).symm
  rcases canonTri_cycle hab hbc hac with ⟨hcyc1, hcyc2⟩
  have hmem := huv
  simp only [triEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨t.2.2, ho, ht_self, rfl⟩
  · refine ⟨t.1, ?_, ?_, ?_⟩
    · dsimp [det2] at ho ⊢; linarith
    · rw [hcyc1]; exact ht_self
    · ext x; simp only [triEdges, Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨t.2.1, ?_, ?_, ?_⟩
    · dsimp [det2] at ho ⊢; linarith
    · rw [hcyc2]; exact ht_self
    · ext x; simp only [triEdges, Finset.mem_insert, Finset.mem_singleton]; tauto
lemma flip_valid {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F : Finset (Tri m)} (hV : IsValidTri q B F)
    {t1 t2 : Tri m} (ht1 : t1 ∈ F) (ht2 : t2 ∈ F)
    {a b c d : Fin m}
    (hs1 : 0 < det2 (q b - q a) (q c - q a))
    (hs2 : 0 < det2 (q a - q b) (q d - q b))
    (ht1_eq : t1 = canonTri a b c)
    (ht2_eq : t2 = canonTri b a d)
    (hu1 : 0 < det2 (q d - q a) (q c - q a))
    (hu2 : 0 < det2 (q b - q d) (q c - q d))
    (hpsi_lt : triAreaPt (q a) (q d) (q c) * (normSq2 (q a) + normSq2 (q d) + normSq2 (q c)) +
        triAreaPt (q d) (q b) (q c) * (normSq2 (q d) + normSq2 (q b) + normSq2 (q c)) <
      triAreaPt (q a) (q b) (q c) * (normSq2 (q a) + normSq2 (q b) + normSq2 (q c)) +
        triAreaPt (q b) (q a) (q d) * (normSq2 (q b) + normSq2 (q a) + normSq2 (q d))) :
    ∃ F' : Finset (Tri m), IsValidTri q B F' ∧ F'.card = F.card ∧ psi q F' < psi q F := by
  rcases tri_distinct_of_det2_pos hs1 with ⟨hab, hbc, hac⟩
  rcases tri_distinct_of_det2_pos hs2 with ⟨_, had_sym, hbd⟩
  have had : a ≠ d := had_sym
  have hcd : c ≠ d := by
    rintro rfl
    dsimp [det2] at hs1 hs2; linarith
  set t1' : Tri m := canonTri a d c
  set t2' : Tri m := canonTri d b c
  have ht1_edges : triEdges t1 = {(a, b), (b, c), (c, a)} := by rw [ht1_eq, canonTri_edges]
  have ht2_edges : triEdges t2 = {(b, a), (a, d), (d, b)} := by rw [ht2_eq, canonTri_edges]
  have ht1'_edges : triEdges t1' = {(a, d), (d, c), (c, a)} := canonTri_edges a d c
  have ht2'_edges : triEdges t2' = {(d, b), (b, c), (c, d)} := canonTri_edges d b c
  have ht1_ne_t2 : t1 ≠ t2 := by
    intro heq
    have hmem : (a, b) ∈ triEdges t2 := by rw [← heq, ht1_edges]; simp
    rw [ht2_edges] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact hab h
    · exact hbd h
    · exact had h
  have ht1'_ne_t2' : t1' ≠ t2' := by
    intro heq
    have hmem : (d, c) ∈ triEdges t2' := by rw [← heq, ht1'_edges]; simp
    rw [ht2'_edges] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hbc h.symm
    · exact hbd h.symm
    · exact hcd h.symm
  set F_rem := (F.erase t1).erase t2
  have ht1_not_rem : t1 ∉ F_rem := by
    simp [F_rem]
  have ht2_not_rem : t2 ∉ F_rem := Finset.notMem_erase t2 _
  have hF_decomp : F = insert t1 (insert t2 F_rem) := by
    ext t
    simp only [F_rem, Finset.mem_insert, Finset.mem_erase]
    by_cases h1 : t = t1
    · subst h1; simp [ht1]
    · by_cases h2 : t = t2
      · subst h2; simp [ht2, h1]
      · simp [h1, h2]
  have hdisj_rem : ∀ t3 ∈ F_rem, ∀ p : P2,
      ¬ ((openTriPt (q a) (q d) (q c) p ∨ openTriPt (q d) (q b) (q c) p) ∧
         openTriPt (q t3.1) (q t3.2.1) (q t3.2.2) p) := by
    intro t3 ht3 p ⟨hp_new, hp3⟩
    have ht3F : t3 ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht3)
    have hne1 : t1 ≠ t3 := fun h => ht1_not_rem (h ▸ ht3)
    have hne2 : t2 ≠ t3 := fun h => ht2_not_rem (h ▸ ht3)
    rcases quad_open_disj_third hs1 hs2 hu1 hu2 hp_new hp3 with ⟨q', hq1, hq3⟩ | ⟨q', hq2, hq3⟩
    · apply hV.disj t1 ht1 t3 ht3F hne1 q'
      rw [ht1_eq, canonTri_open]
      exact ⟨hq1, hq3⟩
    · apply hV.disj t2 ht2 t3 ht3F hne2 q'
      rw [ht2_eq, canonTri_open]
      exact ⟨hq2, hq3⟩
  have hdc_not_t12 : (d, c) ∉ triEdges t1 ∧ (d, c) ∉ triEdges t2 ∧
      (c, d) ∉ triEdges t1 ∧ (c, d) ∉ triEdges t2 := by
    rw [ht1_edges, ht2_edges]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · exact fun h => had h.1.symm
    · exact fun h => hbd h.1.symm
    · exact fun h => hcd h.1.symm
    · exact fun h => hbd h.1.symm
    · exact fun h => had h.1.symm
    · exact fun h => hbc h.2.symm
    · exact fun h => hac h.1.symm
    · exact fun h => hbc h.1.symm
    · exact fun h => had h.2.symm
    · exact fun h => hbc h.1.symm
    · exact fun h => hac h.1.symm
    · exact fun h => hcd h.1
  have hdc_not_F : ∀ t ∈ F, (d, c) ∉ triEdges t ∧ (c, d) ∉ triEdges t := by
    intro t ht
    rw [hF_decomp] at ht
    simp only [Finset.mem_insert] at ht
    rcases ht with rfl | rfl | ht_rem
    · exact ⟨hdc_not_t12.1, hdc_not_t12.2.2.1⟩
    · exact ⟨hdc_not_t12.2.1, hdc_not_t12.2.2.2⟩
    · have htF : t ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht_rem)
      constructor
      · intro hdc
        rcases opp_of_mem_triEdges hV htF hdc with ⟨e, hE_pos, ht_eq_e, _⟩
        rcases quad_diag_probe_dc hs1 hs2 hu1 hE_pos with ⟨p, hp_adc, hp_dce⟩
        apply hdisj_rem t ht_rem p ⟨Or.inl hp_adc, ?_⟩
        rw [ht_eq_e, canonTri_open]
        exact hp_dce
      · intro hcd_mem
        rcases opp_of_mem_triEdges hV htF hcd_mem with ⟨e, hE_pos, ht_eq_e, _⟩
        rcases quad_diag_probe_cd hs1 hs2 hu2 hE_pos with ⟨p, hp_dbc, hp_cde⟩
        apply hdisj_rem t ht_rem p ⟨Or.inr hp_dbc, ?_⟩
        rw [ht_eq_e, canonTri_open]
        exact hp_cde
  have ht1'_not_rem : t1' ∉ F_rem := by
    intro h
    have hF : t1' ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
    apply (hdc_not_F t1' hF).1
    rw [ht1'_edges]; simp
  have ht2'_not_rem : t2' ∉ F_rem := by
    intro h
    have hF : t2' ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
    apply (hdc_not_F t2' hF).2
    rw [ht2'_edges]; simp
  set F' : Finset (Tri m) := insert t1' (insert t2' F_rem)
  have hcard_eq : F'.card = F.card := by
    dsimp [F']
    rw [hF_decomp,
      Finset.card_insert_of_notMem (by simp [ht1'_ne_t2', ht1'_not_rem]),
      Finset.card_insert_of_notMem ht2'_not_rem,
      Finset.card_insert_of_notMem (by simp [ht1_ne_t2, ht1_not_rem]),
      Finset.card_insert_of_notMem ht2_not_rem]
  have hpsi_drop : psi q F' < psi q F := by
    dsimp [psi, F']
    rw [hF_decomp,
      Finset.sum_insert (by simp [ht1'_ne_t2', ht1'_not_rem]),
      Finset.sum_insert ht2'_not_rem,
      Finset.sum_insert (by simp [ht1_ne_t2, ht1_not_rem]),
      Finset.sum_insert ht2_not_rem]
    dsimp [t1', t2']
    rw [ht1_eq, ht2_eq, canonTri_psiTri, canonTri_psiTri, canonTri_psiTri, canonTri_psiTri]
    linarith
  have hcount_pair : ∀ (x y : Tri m) (hxy : x ≠ y) (hx : x ∉ F_rem) (hy : y ∉ F_rem) (e : Fin m × Fin m),
      ((insert x (insert y F_rem)).filter (fun t => e ∈ triEdges t)).card =
      (if e ∈ triEdges x then 1 else 0) + (if e ∈ triEdges y then 1 else 0) +
      (F_rem.filter (fun t => e ∈ triEdges t)).card := by
    intro x y hxy hx hy e
    rw [Finset.filter_insert, Finset.filter_insert]
    have hy_not : y ∉ F_rem.filter (fun t => e ∈ triEdges t) := fun h => hy (Finset.mem_filter.mp h).1
    have hx_not_rem : x ∉ F_rem.filter (fun t => e ∈ triEdges t) := fun h => hx (Finset.mem_filter.mp h).1
    have hx_not_ins : x ∉ insert y (F_rem.filter (fun t => e ∈ triEdges t)) := by
      simp [hxy, hx_not_rem]
    by_cases hx_e : e ∈ triEdges x <;> by_cases hy_e : e ∈ triEdges y <;>
      simp only [hx_e, hy_e, ite_true, ite_false]
    · rw [Finset.card_insert_of_notMem hx_not_ins, Finset.card_insert_of_notMem hy_not]; omega
    · rw [Finset.card_insert_of_notMem hx_not_rem]; omega
    · rw [Finset.card_insert_of_notMem hy_not]; omega
    · omega
  have hcount_F : ∀ e, (F.filter (fun t => e ∈ triEdges t)).card =
      (if e ∈ triEdges t1 then 1 else 0) + (if e ∈ triEdges t2 then 1 else 0) +
      (F_rem.filter (fun t => e ∈ triEdges t)).card := by
    intro e; rw [hF_decomp]; exact hcount_pair t1 t2 ht1_ne_t2 ht1_not_rem ht2_not_rem e
  have hcount_F' : ∀ e, (F'.filter (fun t => e ∈ triEdges t)).card =
      (if e ∈ triEdges t1' then 1 else 0) + (if e ∈ triEdges t2' then 1 else 0) +
      (F_rem.filter (fun t => e ∈ triEdges t)).card :=
    hcount_pair t1' t2' ht1'_ne_t2' ht1'_not_rem ht2'_not_rem
  have hab_rem0 : (F_rem.filter (fun t => (a, b) ∈ triEdges t)).card = 0 := by
    have hle := hV.edge_le_one (a, b)
    rw [hcount_F, ht1_edges] at hle
    have : (a, b) ∈ ({(a, b), (b, c), (c, a)} : Finset _) := by simp
    rw [if_pos this] at hle; omega
  have hba_rem0 : (F_rem.filter (fun t => (b, a) ∈ triEdges t)).card = 0 := by
    have hle := hV.edge_le_one (b, a)
    rw [hcount_F, ht2_edges] at hle
    have : (b, a) ∈ ({(b, a), (a, d), (d, b)} : Finset _) := by simp
    rw [if_pos this] at hle; omega
  have hdc_rem0 : (F_rem.filter (fun t => (d, c) ∈ triEdges t)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htR, hmem⟩
    exact (hdc_not_F t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase htR))).1 hmem
  have hcd_rem0 : (F_rem.filter (fun t => (c, d) ∈ triEdges t)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htR, hmem⟩
    exact (hdc_not_F t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase htR))).2 hmem
  have hab_notB : (a, b) ∉ B ∧ (b, a) ∉ B := by
    constructor
    · intro hB
      have h0 := (hV.edge_bdry (a, b) hB).2
      dsimp [Prod.swap] at h0
      rw [hcount_F, ht2_edges] at h0
      have : (b, a) ∈ ({(b, a), (a, d), (d, b)} : Finset _) := by simp
      rw [if_pos this] at h0; omega
    · intro hB
      have h0 := (hV.edge_bdry (b, a) hB).2
      dsimp [Prod.swap] at h0
      rw [hcount_F, ht1_edges] at h0
      have : (a, b) ∈ ({(a, b), (b, c), (c, a)} : Finset _) := by simp
      rw [if_pos this] at h0; omega
  have hdc_notB : (d, c) ∉ B ∧ (c, d) ∉ B := by
    constructor
    · intro hB
      have h1 := (hV.edge_bdry (d, c) hB).1
      have h0 : (F.filter (fun t => (d, c) ∈ triEdges t)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro t ht; exact (hdc_not_F t (Finset.mem_filter.mp ht).1).1 (Finset.mem_filter.mp ht).2
      omega
    · intro hB
      have h1 := (hV.edge_bdry (c, d) hB).1
      have h0 : (F.filter (fun t => (c, d) ∈ triEdges t)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro t ht; exact (hdc_not_F t (Finset.mem_filter.mp ht).1).2 (Finset.mem_filter.mp ht).2
      omega
  have hcount_exact : ∀ e : Fin m × Fin m,
      (F'.filter (fun t => e ∈ triEdges t)).card =
      if e = (a, b) ∨ e = (b, a) then 0
      else if e = (d, c) ∨ e = (c, d) then 1
      else (F.filter (fun t => e ∈ triEdges t)).card := by
    intro e
    rw [hcount_F', hcount_F, ht1_edges, ht2_edges, ht1'_edges, ht2'_edges]
    by_cases h1 : e = (a, b)
    · subst h1
      rw [if_pos (Or.inl rfl), hab_rem0]
      have n1 : (a, b) ∉ ({(a, d), (d, c), (c, a)} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun h => hbd h.2, fun h => had h.1, fun h => hac h.1⟩
      have n2 : (a, b) ∉ ({(d, b), (b, c), (c, d)} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun h => had h.1, fun h => hab h.1, fun h => hac h.1⟩
      rw [if_neg n1, if_neg n2]
    · by_cases h2 : e = (b, a)
      · subst h2
        rw [if_pos (Or.inr rfl), hba_rem0]
        have n1 : (b, a) ∉ ({(a, d), (d, c), (c, a)} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
          exact ⟨fun h => hab h.1.symm, fun h => hbd h.1, fun h => hbc h.1⟩
        have n2 : (b, a) ∉ ({(d, b), (b, c), (c, d)} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
          exact ⟨fun h => hbd h.1, fun h => hac h.2, fun h => hbc h.1⟩
        rw [if_neg n1, if_neg n2]
      · rw [if_neg (not_or.mpr ⟨h1, h2⟩)]
        by_cases h3 : e = (d, c)
        · subst h3
          rw [if_pos (Or.inl rfl), hdc_rem0]
          have m1 : (d, c) ∈ ({(a, d), (d, c), (c, a)} : Finset _) := by simp
          have n2 : (d, c) ∉ ({(d, b), (b, c), (c, d)} : Finset _) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
            exact ⟨fun h => hbc h.2.symm, fun h => hbd h.1.symm, fun h => hcd h.1.symm⟩
          rw [if_pos m1, if_neg n2]
        · by_cases h4 : e = (c, d)
          · subst h4
            rw [if_pos (Or.inr rfl), hcd_rem0]
            have n1 : (c, d) ∉ ({(a, d), (d, c), (c, a)} : Finset _) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
              exact ⟨fun h => hac h.1.symm, fun h => hcd h.1, fun h => had h.2.symm⟩
            have m2 : (c, d) ∈ ({(d, b), (b, c), (c, d)} : Finset _) := by simp
            rw [if_neg n1, if_pos m2]
          · rw [if_neg (not_or.mpr ⟨h3, h4⟩)]
            have hsum_same :
                (if e ∈ ({(a, d), (d, c), (c, a)} : Finset _) then 1 else 0) +
                (if e ∈ ({(d, b), (b, c), (c, d)} : Finset _) then 1 else 0) =
                (if e ∈ ({(a, b), (b, c), (c, a)} : Finset _) then 1 else 0) +
                (if e ∈ ({(b, a), (a, d), (d, b)} : Finset _) then 1 else 0) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2, h3, h4, or_false, false_or]
              by_cases had_e : e = (a, d)
              · simp [had_e, hab, hac, had, had.symm, hbd.symm, hcd.symm]
              · by_cases hdb_e : e = (d, b)
                · simp [hdb_e, hbc, hbd, hab.symm, had.symm, hbd.symm, hcd.symm]
                · by_cases hbc_e : e = (b, c)
                  · simp [hbc_e, hbc, hbd, hcd, hab.symm, hbc.symm, hac.symm]
                  · by_cases hca_e : e = (c, a)
                    · simp [hca_e, hab, hac, had, hcd, hbc.symm, hac.symm]
                    · simp [had_e, hdb_e, hbc_e, hca_e]
            omega
  refine ⟨F', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hcard_eq, hpsi_drop⟩
  ·
    intro t ht
    simp only [F', Finset.mem_insert] at ht
    rcases ht with rfl | rfl | htR
    · exact canonTri_canon had hcd.symm hac
    · exact canonTri_canon hbd.symm hbc hcd.symm
    · exact hV.canon t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase htR))
  ·
    intro t ht
    simp only [F', Finset.mem_insert] at ht
    rcases ht with rfl | rfl | htR
    · dsimp [t1']; rw [canonTri_det2]; exact hu1
    · dsimp [t2']; rw [canonTri_det2]; exact hu2
    · exact hV.orient t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase htR))
  ·
    intro x hx y hy hxy p ⟨hpx, hpy⟩
    simp only [F', Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hxR <;> rcases hy with rfl | rfl | hyR
    · exact hxy rfl
    · dsimp [t1'] at hpx; dsimp [t2'] at hpy
      rw [canonTri_open] at hpx; rw [canonTri_open] at hpy
      have l1 := hpx.2.1; have l2 := hpy.2.2
      dsimp [det2] at l1 l2; linarith
    · dsimp [t1'] at hpx; rw [canonTri_open] at hpx
      exact hdisj_rem y hyR p ⟨Or.inl hpx, hpy⟩
    · dsimp [t2'] at hpx; dsimp [t1'] at hpy
      rw [canonTri_open] at hpx; rw [canonTri_open] at hpy
      have l1 := hpy.2.1; have l2 := hpx.2.2
      dsimp [det2] at l1 l2; linarith
    · exact hxy rfl
    · dsimp [t2'] at hpx; rw [canonTri_open] at hpx
      exact hdisj_rem y hyR p ⟨Or.inr hpx, hpy⟩
    · dsimp [t1'] at hpy; rw [canonTri_open] at hpy
      exact hdisj_rem x hxR p ⟨Or.inl hpy, hpx⟩
    · dsimp [t2'] at hpy; rw [canonTri_open] at hpy
      exact hdisj_rem x hxR p ⟨Or.inr hpy, hpx⟩
    · exact hV.disj x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxR))
        y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyR)) hxy p ⟨hpx, hpy⟩
  ·
    intro e
    rw [hcount_exact]
    split_ifs
    · omega
    · omega
    · exact hV.edge_le_one e
  ·
    intro e heB
    have h1 : ¬ (e = (a, b) ∨ e = (b, a)) := by
      rintro (rfl | rfl)
      · exact hab_notB.1 heB
      · exact hab_notB.2 heB
    have h2 : ¬ (e = (d, c) ∨ e = (c, d)) := by
      rintro (rfl | rfl)
      · exact hdc_notB.1 heB
      · exact hdc_notB.2 heB
    have h1_sw : ¬ (e.swap = (a, b) ∨ e.swap = (b, a)) := by
      rintro (h | h)
      · have : e = (b, a) := by rw [← Prod.swap_swap e, h]; rfl
        exact hab_notB.2 (this ▸ heB)
      · have : e = (a, b) := by rw [← Prod.swap_swap e, h]; rfl
        exact hab_notB.1 (this ▸ heB)
    have h2_sw : ¬ (e.swap = (d, c) ∨ e.swap = (c, d)) := by
      rintro (h | h)
      · have : e = (c, d) := by rw [← Prod.swap_swap e, h]; rfl
        exact hdc_notB.2 (this ▸ heB)
      · have : e = (d, c) := by rw [← Prod.swap_swap e, h]; rfl
        exact hdc_notB.1 (this ▸ heB)
    rw [hcount_exact e, if_neg h1, if_neg h2, hcount_exact e.swap, if_neg h1_sw, if_neg h2_sw]
    exact hV.edge_bdry e heB
  ·
    intro e he1 he2
    rw [hcount_exact e, hcount_exact e.swap]
    have hiff1 : (e.swap = (a, b) ∨ e.swap = (b, a)) ↔ (e = (a, b) ∨ e = (b, a)) := by
      rcases e with ⟨u, v⟩; dsimp [Prod.swap]; simp [Prod.mk.injEq, and_comm, or_comm]
    have hiff2 : (e.swap = (d, c) ∨ e.swap = (c, d)) ↔ (e = (d, c) ∨ e = (c, d)) := by
      rcases e with ⟨u, v⟩; dsimp [Prod.swap]; simp [Prod.mk.injEq, and_comm, or_comm]
    by_cases c1 : e = (a, b) ∨ e = (b, a)
    · rw [if_pos c1, if_pos (hiff1.mpr c1)]
    · rw [if_neg c1, if_neg (mt hiff1.mp c1)]
      by_cases c2 : e = (d, c) ∨ e = (c, d)
      · rw [if_pos c2, if_pos (hiff2.mpr c2)]
      · rw [if_neg c2, if_neg (mt hiff2.mp c2)]
        exact hV.edge_int e he1 he2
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
lemma exists_psi_min_tri {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F0 : Finset (Tri m)} (hV0 : IsValidTri q B F0) :
    ∃ F : Finset (Tri m), IsValidTri q B F ∧ F.card = F0.card ∧
      ∀ {t1 t2 : Tri m}, t1 ∈ F → t2 ∈ F → ∀ {a b : Fin m},
        (a, b) ∈ triEdges t1 → (b, a) ∈ triEdges t2 →
        0 ≤ cosAngle (q a) (q b) (q (oppIdx t1 (a, b))) +
            cosAngle (q b) (q a) (q (oppIdx t2 (b, a))) := by
  classical
  let validSet : Finset (Finset (Tri m)) :=
    Finset.univ.filter (fun F => IsValidTri q B F ∧ F.card = F0.card)
  have hF0_mem : F0 ∈ validSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV0, rfl⟩
  rcases validSet.exists_min_image (psi q) ⟨F0, hF0_mem⟩ with ⟨F, hF_mem, hF_min⟩
  rcases Finset.mem_filter.mp hF_mem with ⟨_, hV, hcard⟩
  refine ⟨F, hV, hcard, ?_⟩
  intro t1 t2 ht1 ht2 a b he1 he2
  by_contra hneg_not
  have hneg : cosAngle (q a) (q b) (q (oppIdx t1 (a, b))) +
      cosAngle (q b) (q a) (q (oppIdx t2 (b, a))) < 0 := lt_of_not_ge hneg_not
  rcases oppIdx_spec hV ht1 he1 with ⟨hs1, ht1_canon⟩
  rcases oppIdx_spec hV ht2 he2 with ⟨hs2, ht2_canon⟩
  rcases delaunay_flip_algebra hs1 hs2 hneg with ⟨hu1, hu2, hpsi_lt⟩
  rcases flip_valid hV ht1 ht2 hs1 hs2 ht1_canon ht2_canon hu1 hu2 hpsi_lt with
    ⟨F', hVF', hcardF', hpsi_drop⟩
  have hmin_le := hF_min F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVF', hcardF'.trans hcard⟩)
  linarith
lemma folkman_graham_of_valid_tri {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F0 : Finset (Tri m)} (hV0 : IsValidTri q B F0)
    (hB_irrefl : ∀ e ∈ B, e.1 ≠ e.2)
    (heuler0 : 2 * m = 2 + F0.card + B.card)
    (hq_sep : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)) :
    (m : ℝ) ≤ (2 / Real.sqrt 3) * ((1 / 2 : ℝ) * ∑ e ∈ B, crossO 0 (q e.1) (q e.2)) +
      (1 / 2 : ℝ) * (∑ e ∈ B, dist (q e.1) (q e.2)) + 1 := by
  rcases exists_psi_min_tri hV0 with ⟨F, hV, hF_card, hDel⟩
  have heuler : 2 * m = 2 + F.card + B.card := by rw [hF_card]; exact heuler0
  let tauGlobal (e : Fin m × Fin m) : ℝ :=
    ∑ t ∈ F.filter (fun t => e ∈ triEdges t), edgeTau (q e.1) (q e.2) (q (oppIdx t e))
  have htau_of_mem : ∀ {t : Tri m}, t ∈ F → ∀ {e : Fin m × Fin m}, e ∈ triEdges t →
      tauGlobal e = edgeTau (q e.1) (q e.2) (q (oppIdx t e)) := by
    intro t ht e he
    have hsub : {t} ⊆ F.filter (fun t' => e ∈ triEdges t') := by
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨ht, he⟩
    have hcard1 : (F.filter (fun t' => e ∈ triEdges t')).card = 1 :=
      le_antisymm (hV.edge_le_one e) (by simpa using Finset.card_le_card hsub)
    have heq_sing : F.filter (fun t' => e ∈ triEdges t') = {t} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, Finset.card_singleton])).symm
    dsimp [tauGlobal]; rw [heq_sing, Finset.sum_singleton]
  have htri_ineq : ∀ t ∈ F,
      0 ≤ (2 / Real.sqrt 3) * triAreaPt (q t.1) (q t.2.1) (q t.2.2) - 1 / 2 +
        ∑ e ∈ triEdges t, tauGlobal e := by
    intro t ht
    have ho := hV.orient t ht
    rcases tri_distinct_of_det2_pos ho with ⟨hab, hbc, hac⟩
    have hsum_e : ∑ e ∈ triEdges t, tauGlobal e =
        edgeTau (q t.2.1) (q t.2.2) (q t.1) + edgeTau (q t.1) (q t.2.2) (q t.2.1) +
        edgeTau (q t.1) (q t.2.1) (q t.2.2) := by
      rw [sum_triEdges hab hbc hac]
      have m1 : (t.1, t.2.1) ∈ triEdges t := by simp [triEdges]
      have m2 : (t.2.1, t.2.2) ∈ triEdges t := by simp [triEdges]
      have m3 : (t.2.2, t.1) ∈ triEdges t := by simp [triEdges]
      rw [htau_of_mem ht m1, htau_of_mem ht m2, htau_of_mem ht m3]
      have o1 : oppIdx t (t.1, t.2.1) = t.2.2 := by dsimp [oppIdx]; rw [if_pos rfl]
      have ne21 : (t.2.1, t.2.2) ≠ (t.1, t.2.1) := by intro h; injection h with h' _; exact hab h'.symm
      have o2 : oppIdx t (t.2.1, t.2.2) = t.1 := by dsimp [oppIdx]; rw [if_neg ne21, if_pos rfl]
      have ne31 : (t.2.2, t.1) ≠ (t.1, t.2.1) := by intro h; injection h with h' _; exact hac h'.symm
      have ne32 : (t.2.2, t.1) ≠ (t.2.1, t.2.2) := by intro h; injection h with h' _; exact hbc h'.symm
      have o3 : oppIdx t (t.2.2, t.1) = t.2.1 := by dsimp [oppIdx]; rw [if_neg ne31, if_neg ne32]
      rw [o1, o2, o3, edgeTau_symm (q t.2.2) (q t.1) (q t.2.1)]
      ring
    rw [hsum_e]
    have hloc := folkman_graham_local_ineq ho (hq_sep _ _ hbc) (hq_sep _ _ hac) (hq_sep _ _ hab)
    linarith
  have hsum_F := Finset.sum_nonneg htri_ineq
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hsum_F
  have hdisj : (F : Set (Tri m)).PairwiseDisjoint triEdges := by
    intro t1 ht1 t2 ht2 hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro e he1 he2
    have hsub : ({t1, t2} : Finset (Tri m)) ⊆ F.filter (fun t => e ∈ triEdges t) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
    have h2 : 2 ≤ (F.filter (fun t => e ∈ triEdges t)).card := by
      rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub
    exact absurd (hV.edge_le_one e) (by omega)
  rw [← Finset.sum_biUnion hdisj] at hsum_F
  set allE := F.biUnion triEdges
  have hmem_allE : ∀ e, e ∈ allE ↔ 1 ≤ (F.filter (fun t => e ∈ triEdges t)).card := by
    intro e; rw [Finset.one_le_card]
    simp only [allE, Finset.mem_biUnion, Finset.Nonempty, Finset.mem_filter]
  have hB_sub : B ⊆ allE := fun e he => (hmem_allE e).mpr (by rw [(hV.edge_bdry e he).1])
  set intE := allE \ B
  have hunion : allE = B ∪ intE := (Finset.union_sdiff_of_subset hB_sub).symm
  rw [hunion, Finset.sum_union disjoint_sdiff_self_right] at hsum_F
  have hbdry_tau : ∀ e ∈ B, tauGlobal e ≤ (1 / 2 : ℝ) * (dist (q e.1) (q e.2) - 1) := by
    intro e he
    rcases Finset.card_eq_one.mp (hV.edge_bdry e he).1 with ⟨t0, ht0_eq⟩
    rcases Finset.mem_filter.mp (ht0_eq ▸ Finset.mem_singleton_self t0) with ⟨ht0F, he_t0⟩
    rw [htau_of_mem ht0F he_t0]
    exact edgeTau_le_boundary (oppIdx_spec hV ht0F he_t0).1 (hq_sep _ _ (hB_irrefl e he))
  have hsum_bdry_le : ∑ e ∈ B, tauGlobal e ≤
      (1 / 2 : ℝ) * (∑ e ∈ B, dist (q e.1) (q e.2)) - (B.card : ℝ) * (1 / 2 : ℝ) := by
    have h1 := Finset.sum_le_sum hbdry_tau
    have h2 : ∑ e ∈ B, (1 / 2 : ℝ) * (dist (q e.1) (q e.2) - 1) =
        (1 / 2 : ℝ) * (∑ e ∈ B, dist (q e.1) (q e.2)) - (B.card : ℝ) * (1 / 2 : ℝ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hswap_mem : ∀ e, e ∈ intE ↔ e.swap ∈ intE := by
    intro e
    suffices hdir : ∀ x, x ∈ intE → x.swap ∈ intE by
      exact ⟨hdir e, fun h => by simpa using hdir e.swap h⟩
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx_all, hx_notB⟩
    have hx_swap_notB : x.swap ∉ B := by
      intro hswB
      have h0 := (hV.edge_bdry x.swap hswB).2
      rw [Prod.swap_swap] at h0
      have h1 := (hmem_allE x).mp hx_all
      omega
    rw [Finset.mem_sdiff]
    refine ⟨?_, hx_swap_notB⟩
    rw [hmem_allE, ← hV.edge_int x hx_notB hx_swap_notB]
    exact (hmem_allE x).mp hx_all
  have hint_pair_le : ∀ e ∈ intE, tauGlobal e + tauGlobal e.swap ≤ 0 := by
    intro e he
    have he_sw := (hswap_mem e).mp he
    have hc1 : (F.filter (fun t => e ∈ triEdges t)).card = 1 :=
      le_antisymm (hV.edge_le_one e) ((hmem_allE e).mp (Finset.mem_sdiff.mp he).1)
    have hc2 : (F.filter (fun t => e.swap ∈ triEdges t)).card = 1 :=
      le_antisymm (hV.edge_le_one e.swap) ((hmem_allE e.swap).mp (Finset.mem_sdiff.mp he_sw).1)
    rcases Finset.card_eq_one.mp hc1 with ⟨t1, ht1_eq⟩
    rcases Finset.card_eq_one.mp hc2 with ⟨t2, ht2_eq⟩
    rcases Finset.mem_filter.mp (ht1_eq ▸ Finset.mem_singleton_self t1) with ⟨ht1F, he_t1⟩
    rcases Finset.mem_filter.mp (ht2_eq ▸ Finset.mem_singleton_self t2) with ⟨ht2F, hsw_t2⟩
    rcases e with ⟨a, b⟩
    dsimp [Prod.swap] at hsw_t2 ⊢
    rw [htau_of_mem ht1F he_t1, htau_of_mem ht2F hsw_t2]
    have hab : a ≠ b := (tri_distinct_of_det2_pos (oppIdx_spec hV ht1F he_t1).1).1
    have hlen : 1 ≤ dist (q a) (q b) := hq_sep a b hab
    have hcos_nn := hDel ht1F ht2F he_t1 hsw_t2
    have hpair_eq : edgeTau (q a) (q b) (q (oppIdx t1 (a, b))) +
        edgeTau (q b) (q a) (q (oppIdx t2 (b, a))) =
        -(1 / 2 : ℝ) * (dist (q a) (q b) - 1) *
          (cosAngle (q a) (q b) (q (oppIdx t1 (a, b))) +
           cosAngle (q b) (q a) (q (oppIdx t2 (b, a)))) := by
      dsimp [edgeTau]; rw [dist_comm (q b) (q a)]; ring
    dsimp only at hpair_eq ⊢
    rw [hpair_eq]
    nlinarith [mul_nonneg (show 0 ≤ dist (q a) (q b) - 1 by linarith) hcos_nn]
  have hsum_int_le : ∑ e ∈ intE, tauGlobal e ≤ 0 := by
    have hswap_sum : ∑ e ∈ intE, tauGlobal e = ∑ e ∈ intE, tauGlobal e.swap :=
      Finset.sum_equiv (Equiv.prodComm _ _) (fun e => hswap_mem e) (fun _ _ => rfl)
    have h2 : 2 * ∑ e ∈ intE, tauGlobal e ≤ 0 := by
      calc 2 * ∑ e ∈ intE, tauGlobal e
        _ = ∑ e ∈ intE, tauGlobal e + ∑ e ∈ intE, tauGlobal e.swap := by linarith
        _ = ∑ e ∈ intE, (tauGlobal e + tauGlobal e.swap) := Finset.sum_add_distrib.symm
        _ ≤ ∑ _e ∈ intE, (0 : ℝ) := Finset.sum_le_sum hint_pair_le
        _ = 0 := Finset.sum_const_zero
    linarith
  have harea_eq : ∑ t ∈ F, triAreaPt (q t.1) (q t.2.1) (q t.2.2) =
      (1 / 2 : ℝ) * ∑ e ∈ B, crossO 0 (q e.1) (q e.2) := by
    dsimp [triAreaPt]
    rw [← Finset.mul_sum, valid_shoelace_sum hV 0]
  have heuler_real : (2 : ℝ) * (m : ℝ) = 2 + (F.card : ℝ) + (B.card : ℝ) := by exact_mod_cast heuler
  rw [harea_eq] at hsum_F
  linarith
private lemma cycle_path_le {r : ℕ} [NeZero r] (f : Fin r → ℝ) (a b : Fin r) :
    f b - f a ≤
      ∑ k ∈ (Finset.range ((b.1 + r - a.1) % r)).image
        (fun t => (⟨(a.1 + t) % r, Nat.mod_lt _ (NeZero.pos r)⟩ : Fin r)),
        |f (k + 1) - f k| := by
  set d := (b.1 + r - a.1) % r
  have hr : 0 < r := NeZero.pos r
  have hd_lt : d < r := Nat.mod_lt _ hr
  have hbd : (a.1 + d) % r = b.1 := by
    have ha := a.2; have hb := b.2
    by_cases h : a.1 ≤ b.1
    · have : d = b.1 - a.1 := by
        dsimp [d]; rw [show b.1 + r - a.1 = (b.1 - a.1) + r by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [this, show a.1 + (b.1 - a.1) = b.1 by omega, Nat.mod_eq_of_lt hb]
    · have : d = b.1 + r - a.1 := by dsimp [d]; exact Nat.mod_eq_of_lt (by omega)
      rw [this, show a.1 + (b.1 + r - a.1) = b.1 + r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hb]
  let g : ℕ → Fin r := fun t => ⟨(a.1 + t) % r, Nat.mod_lt _ hr⟩
  have hginj : Set.InjOn g (Finset.range d : Set ℕ) := by
    intro t1 ht1 t2 ht2 heq
    simp only [Finset.coe_range, Set.mem_Iio] at ht1 ht2
    have hv : (a.1 + t1) % r = (a.1 + t2) % r := congrArg Fin.val heq
    have ha := a.2
    rcases lt_trichotomy t1 t2 with hlt | heqt | hgt
    · have hdvd : r ∣ (a.1 + t2) - (a.1 + t1) := (Nat.modEq_iff_dvd' (by omega)).mp hv
      have hdiff : (a.1 + t2) - (a.1 + t1) = t2 - t1 := by omega
      rw [hdiff] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · exact heqt
    · have hdvd : r ∣ (a.1 + t1) - (a.1 + t2) := (Nat.modEq_iff_dvd' (by omega)).mp hv.symm
      have hdiff : (a.1 + t1) - (a.1 + t2) = t1 - t2 := by omega
      rw [hdiff] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  rw [Finset.sum_image hginj]
  have hstep : ∀ t, g (t + 1) = g t + 1 := by
    intro t; ext
    simp only [g, Fin.val_add, Fin.val_one']
    rw [show a.1 + (t + 1) = (a.1 + t) + 1 by omega, Nat.add_mod]
  have htel : f (g d) - f (g 0) = ∑ t ∈ Finset.range d, (f (g (t + 1)) - f (g t)) := by
    induction d with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hg0 : g 0 = a := by ext; simp [g, Nat.mod_eq_of_lt a.2]
  have hgd : g d = b := by ext; simp [g, hbd]
  rw [← hg0, ← hgd, htel]
  calc ∑ t ∈ Finset.range d, (f (g (t + 1)) - f (g t))
    _ ≤ ∑ t ∈ Finset.range d, |f (g (t + 1)) - f (g t)| :=
        Finset.sum_le_sum fun t _ => le_abs_self _
    _ = ∑ t ∈ Finset.range d, |f (g t + 1) - f (g t)| :=
        Finset.sum_congr rfl fun t _ => by rw [hstep t]
lemma two_mul_sub_le_cycle_variation {r : ℕ} [NeZero r] (f : Fin r → ℝ) (i j : Fin r) :
    2 * (f j - f i) ≤ ∑ k : Fin r, |f (k + 1) - f k| := by
  have h1 := cycle_path_le f i j
  have h2_raw := cycle_path_le (fun k => -f k) j i
  have habs : ∀ k : Fin r, |-f (k + 1) - -f k| = |f (k + 1) - f k| := by
    intro k; rw [show -f (k + 1) - -f k = -(f (k + 1) - f k) by ring, abs_neg]
  simp_rw [habs] at h2_raw
  have h2' : f j - f i ≤
      ∑ k ∈ (Finset.range ((i.1 + r - j.1) % r)).image
        (fun t => (⟨(j.1 + t) % r, Nat.mod_lt _ (NeZero.pos r)⟩ : Fin r)),
        |f (k + 1) - f k| := by linarith
  set S1 := (Finset.range ((j.1 + r - i.1) % r)).image
    (fun t => (⟨(i.1 + t) % r, Nat.mod_lt _ (NeZero.pos r)⟩ : Fin r))
  set S2 := (Finset.range ((i.1 + r - j.1) % r)).image
    (fun t => (⟨(j.1 + t) % r, Nat.mod_lt _ (NeZero.pos r)⟩ : Fin r))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_image.mp hk1 with ⟨t1, ht1, rfl⟩
    rcases Finset.mem_image.mp hk2 with ⟨t2, ht2, heq⟩
    simp only [Finset.mem_range] at ht1 ht2
    have hv : (j.1 + t2) % r = (i.1 + t1) % r := congrArg Fin.val heq
    have hi := i.2; have hj := j.2
    by_cases hij : i.1 ≤ j.1
    · have hd1 : (j.1 + r - i.1) % r = j.1 - i.1 := by
        rw [show j.1 + r - i.1 = (j.1 - i.1) + r by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hd1] at ht1
      by_cases heqij : i.1 = j.1
      · omega
      · have hd2 : (i.1 + r - j.1) % r = i.1 + r - j.1 := Nat.mod_eq_of_lt (by omega)
        rw [hd2] at ht2
        have h1 : (i.1 + t1) % r = i.1 + t1 := Nat.mod_eq_of_lt (by omega)
        by_cases hwrap : j.1 + t2 < r
        · rw [Nat.mod_eq_of_lt hwrap, h1] at hv; omega
        · have h2 : (j.1 + t2) % r = j.1 + t2 - r := by
            conv_lhs => rw [show j.1 + t2 = (j.1 + t2 - r) + r by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h2, h1] at hv; omega
    · have hd1 : (j.1 + r - i.1) % r = j.1 + r - i.1 := Nat.mod_eq_of_lt (by omega)
      have hd2 : (i.1 + r - j.1) % r = i.1 - j.1 := by
        rw [show i.1 + r - j.1 = (i.1 - j.1) + r by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hd1] at ht1; rw [hd2] at ht2
      have h2 : (j.1 + t2) % r = j.1 + t2 := Nat.mod_eq_of_lt (by omega)
      by_cases hwrap : i.1 + t1 < r
      · rw [Nat.mod_eq_of_lt hwrap, h2] at hv; omega
      · have h1 : (i.1 + t1) % r = i.1 + t1 - r := by
          conv_lhs => rw [show i.1 + t1 = (i.1 + t1 - r) + r by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hv; omega
  have hsum_le : ∑ k ∈ S1, |f (k + 1) - f k| + ∑ k ∈ S2, |f (k + 1) - f k| ≤
      ∑ k : Fin r, |f (k + 1) - f k| := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
  linarith
lemma perimeter_le_poly {m r : ℕ} [NeZero r] {q : Fin m → P2}
    (h_nocol : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0)
    (V : Fin r → P2)
    (h_proj : ∀ (u : P2), ∃ i_lo i_hi : Fin r,
      ∀ x : Fin m, dot2 (V i_lo) u ≤ dot2 (q x) u ∧ dot2 (q x) u ≤ dot2 (V i_hi) u)
    {B : Finset (Fin m × Fin m)}
    (hB_irrefl : ∀ e ∈ B, e.1 ≠ e.2)
    (hB_bal : ∀ w : Fin m, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card)
    (hB_supp : ∀ e ∈ B, ∀ x : Fin m, 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1)) :
    ∑ e ∈ B, dist (q e.1) (q e.2) ≤ ∑ k : Fin r, dist (V k) (V (k + 1)) := by
  let uθ (θ : ℝ) : P2 := !₂[Real.cos θ, Real.sin θ]
  have huθ_norm : ∀ θ : ℝ, normSq2 (uθ θ) = 1 := fun θ => Real.cos_sq_add_sin_sq θ
  have hpt_bound : ∀ θ : ℝ,
      ∑ e ∈ B, |dot2 (q e.2 - q e.1) (uθ θ)| ≤
      ∑ k : Fin r, |dot2 (V (k + 1) - V k) (uθ θ)| := by
    intro θ
    rcases h_proj (uθ θ) with ⟨i_lo, i_hi, hbound⟩
    by_cases hm : m = 0
    · subst hm
      have hB0 : B = ∅ := Finset.eq_empty_of_forall_notMem (fun e _ => Fin.elim0 e.1)
      rw [hB0, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · have hx0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      have hlohi : dot2 (V i_lo) (uθ θ) ≤ dot2 (V i_hi) (uθ θ) :=
        (hbound hx0).1.trans (hbound hx0).2
      have h1 := sum_abs_proj_le h_nocol hB_irrefl hB_bal hB_supp (uθ θ) hlohi hbound
      have h2 := two_mul_sub_le_cycle_variation (fun k => dot2 (V k) (uθ θ)) i_lo i_hi
      have hcongr : ∑ k : Fin r, |dot2 (V (k + 1)) (uθ θ) - dot2 (V k) (uθ θ)| =
          ∑ k : Fin r, |dot2 (V (k + 1) - V k) (uθ θ)| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; dsimp [dot2]; change _ = ((V (k + 1)) 0 - (V k) 0) * _ + ((V (k + 1)) 1 - (V k) 1) * _; ring
      linarith
  have hcont_dot : ∀ w : P2, Continuous (fun θ : ℝ => |dot2 w (uθ θ)|) := by
    intro w; dsimp [dot2, uθ]; continuity
  have hint_le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
    (f := fun θ => ∑ e ∈ B, |dot2 (q e.2 - q e.1) (uθ θ)|)
    (g := fun θ => ∑ k : Fin r, |dot2 (V (k + 1) - V k) (uθ θ)|)
    (by linarith [Real.pi_pos])
    ((continuous_finsetSum B (fun e _ => hcont_dot (q e.2 - q e.1))).intervalIntegrable _ _)
    ((continuous_finsetSum Finset.univ (fun k _ => hcont_dot (V (k + 1) - V k))).intervalIntegrable _ _)
    (fun θ _ => hpt_bound θ)
  rw [intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)
      (fun e _ => (hcont_dot (q e.2 - q e.1)).intervalIntegrable _ _),
      intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)
      (fun k _ => (hcont_dot (V (k + 1) - V k)).intervalIntegrable _ _)] at hint_le
  dsimp only [uθ] at hint_le
  simp_rw [integral_abs_dot_unit, ← Finset.mul_sum] at hint_le
  have hC_pos := integral_abs_cos_pos
  have hdist_L : ∑ e ∈ B, ‖q e.2 - q e.1‖ = ∑ e ∈ B, dist (q e.1) (q e.2) :=
    Finset.sum_congr rfl fun e _ => by rw [← dist_eq_norm, dist_comm]
  have hdist_R : ∑ k : Fin r, ‖V (k + 1) - V k‖ = ∑ k : Fin r, dist (V k) (V (k + 1)) :=
    Finset.sum_congr rfl fun k _ => by rw [← dist_eq_norm, dist_comm]
  rw [hdist_L, hdist_R] at hint_le
  exact le_of_mul_le_mul_left hint_le hC_pos
open MeasureTheory
noncomputable def triMap (a b : P2) : P2 →ₗ[ℝ] P2 :=
  (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.smulRight a +
    (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.smulRight b
private lemma triMap_apply (a b v : P2) : triMap a b v = v 0 • a + v 1 • b := rfl
private lemma det_triMap (a b : P2) : LinearMap.det (triMap a b) = det2 a b := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, triMap_apply, det2]
  ring
private def unitTri : Set P2 := {v | 0 < v 0 ∧ 0 < v 1 ∧ v 0 + v 1 < 1}
private def triImage (O a b : P2) (s : Set P2) : Set P2 := (fun z => O + z) '' (triMap a b '' s)
private lemma volume_triImage (O a b : P2) (s : Set P2) (h : 0 ≤ det2 a b) :
    volume (triImage O a b s) = ENNReal.ofReal (det2 a b) * volume s := by
  rw [triImage, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    det_triMap, abs_of_nonneg h]
private lemma convex_unitTri : Convex ℝ unitTri := by
  intro x hx y hy a b ha hb hab
  have key : ∀ u v : ℝ, 0 < u → 0 < v → 0 < a * u + b * v := fun u v hu hv => by
    rcases ha.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_add, show b = 1 by linarith, one_mul]; exact hv
    · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)
  refine ⟨key _ _ hx.1 hy.1, key _ _ hx.2.1 hy.2.1, ?_⟩
  have := key _ _ (sub_pos.2 hx.2.2) (sub_pos.2 hy.2.2)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination this + hab
private lemma isOpen_unitTri : IsOpen unitTri := by
  have h (i : Fin 2) : Continuous fun v : P2 => v i := PiLp.continuous_apply 2 _ i
  exact (isOpen_lt continuous_const (h 0)).inter
    ((isOpen_lt continuous_const (h 1)).inter (isOpen_lt ((h 0).add (h 1)) continuous_const))
private lemma mem_closure_unitTri {v : P2} (h0 : 0 ≤ v 0) (h1 : 0 ≤ v 1) (h : v 0 + v 1 ≤ 1) :
    v ∈ closure unitTri := by
  have hlim : Filter.Tendsto (fun t : ℝ => (1 - t) • v + t • (!₂[1 / 3, 1 / 3] : P2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds v) := by
    have hc : Continuous fun t : ℝ => (1 - t) • v + t • (!₂[1 / 3, 1 / 3] : P2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ⟨ht0, ht1⟩
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linarith [mul_nonneg h1t.le h0]
  · linarith [mul_nonneg h1t.le h1]
  · linarith [mul_le_mul_of_nonneg_left h h1t.le]
open Fin.NatCast in
private lemma polygon_cover {r : ℕ} [NeZero r] (V : Fin r → P2) (O : P2)
    (hO : (r : ℝ) • O = ∑ k, V k) (hdet : ∀ k, 0 < det2 (V k - O) (V (k + 1) - O)) (z : P2)
    (hz : ∀ k, 0 ≤ det2 (V (k + 1) - V k) (z - V k)) :
    ∃ k, z ∈ triImage O (V k - O) (V (k + 1) - O) (closure unitTri) := by
  set f : Fin r → ℝ := fun k => det2 (V k - O) (z - O) with hf
  have hsum : ∑ k, f k = 0 := by
    have h0 : ∑ k, (V k 0 - O 0) = 0 ∧ ∑ k, (V k 1 - O 1) = 0 := by
      constructor <;> [have h := congrArg (fun v : P2 => v 0) hO;
        have h := congrArg (fun v : P2 => v 1) hO] <;>
      simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply] at h <;>
      simp [← h]
    simp only [hf, det2, PiLp.sub_apply]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h0.1, h0.2]
    ring
  have hk : ∃ k, 0 ≤ f k ∧ f (k + 1) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨k0, -, hk0⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := f) Finset.univ_nonempty (by simp [hsum])
    have hstep : ∀ j : ℕ, 0 < f (k0 + (j : Fin r) + 1) := by
      intro j
      induction j with
      | zero => simpa using hcon k0 hk0
      | succ j ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact hcon _ ih.le
    have hpos : ∀ k, 0 < f k := fun k => by
      have := hstep (k - k0 - 1).val
      rwa [Fin.cast_val_eq_self, show k0 + (k - k0 - 1) + 1 = k by abel] at this
    exact (Finset.sum_pos (fun k _ => hpos k) Finset.univ_nonempty).ne' hsum
  obtain ⟨k, h1, h2⟩ := hk
  set d := det2 (V k - O) (V (k + 1) - O) with hd
  have hd0 : 0 < d := hdet k
  refine ⟨k, _, ⟨!₂[-f (k + 1) / d, f k / d], mem_closure_unitTri ?_ ?_ ?_, rfl⟩, ?_⟩
  · exact div_nonneg (neg_nonneg.2 h2) hd0.le
  · exact div_nonneg h1 hd0.le
  · rw [vec2_zero, vec2_one, ← add_div, div_le_one hd0]
    have he : d - (-f (k + 1) + f k) = det2 (V (k + 1) - V k) (z - V k) := by
      simp only [hd, hf, det2, PiLp.sub_apply]; ring
    linarith [hz k]
  · have hc : d • (z - O) = (-f (k + 1)) • (V k - O) + f k • (V (k + 1) - O) := by
      rw [hd, cramer_2d]
      congr 2
      simp only [hf, det2, PiLp.sub_apply]; ring
    change O + triMap _ _ _ = z
    rw [triMap_apply, vec2_zero, vec2_one, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul,
      ← smul_add, ← hc, inv_smul_smul₀ hd0.ne', add_sub_cancel]
private lemma sum_det_le_polygon {m r : ℕ} [NeZero r] {q : Fin m → P2}
    {B : Finset (Fin m × Fin m)} {F : Finset (Tri m)} (hV : IsValidTri q B F)
    (V : Fin r → P2) (O : P2) (hO : (r : ℝ) • O = ∑ k, V k)
    (hdet : ∀ k, 0 < det2 (V k - O) (V (k + 1) - O))
    (hq : ∀ i k, 0 ≤ det2 (V (k + 1) - V k) (q i - V k)) :
    ∑ t ∈ F, det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1) ≤
      ∑ k, det2 (V k - O) (V (k + 1) - O) := by
  set D : Tri m → ℝ := fun t => det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1) with hD
  set S : Tri m → Set P2 := fun t =>
    triImage (q t.1) (q t.2.1 - q t.1) (q t.2.2 - q t.1) unitTri with hS
  have hmem : ∀ t ∈ F, ∀ p ∈ S t, openTriPt (q t.1) (q t.2.1) (q t.2.2) p ∧
      ∀ k, 0 ≤ det2 (V (k + 1) - V k) (p - V k) := by
    rintro t ht p ⟨_, ⟨v, ⟨h0, h1, h⟩, rfl⟩, rfl⟩
    have hd : 0 < D t := hV.orient t ht
    set a := q t.1 with ha
    set b := q t.2.1 with hb
    set c := q t.2.2 with hc
    refine ⟨?_, fun k => ?_⟩
    · have e1 : det2 (b - a) (a + triMap (b - a) (c - a) v - a) = v 1 * D t := by
        simp only [hD, ← ha, ← hb, ← hc, triMap_apply, det2, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      have e2 : det2 (c - b) (a + triMap (b - a) (c - a) v - b) = (1 - v 0 - v 1) * D t := by
        simp only [hD, ← ha, ← hb, ← hc, triMap_apply, det2, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      have e3 : det2 (a - c) (a + triMap (b - a) (c - a) v - c) = v 0 * D t := by
        simp only [hD, ← ha, ← hb, ← hc, triMap_apply, det2, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      exact ⟨e1 ▸ mul_pos h1 hd, e2 ▸ mul_pos (by linarith) hd, e3 ▸ mul_pos h0 hd⟩
    · have e : det2 (V (k + 1) - V k) (a + triMap (b - a) (c - a) v - V k) =
          (1 - v 0 - v 1) * det2 (V (k + 1) - V k) (a - V k) +
          v 0 * det2 (V (k + 1) - V k) (b - V k) + v 1 * det2 (V (k + 1) - V k) (c - V k) := by
        simp only [triMap_apply, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      rw [e]
      exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (hq _ k)) (mul_nonneg h0.le (hq _ k)))
        (mul_nonneg h1.le (hq _ k))
  have hpos : volume unitTri ≠ 0 := (isOpen_unitTri.measure_pos volume
    ⟨!₂[1 / 4, 1 / 4], by simp [unitTri]; norm_num⟩).ne'
  have htop : volume unitTri ≠ ⊤ := by
    refine ((measure_mono fun v hv => ?_).trans_lt
      (measure_closedBall_lt_top (x := (0 : P2)) (r := 2))).ne
    obtain ⟨h0, h1, h⟩ := hv
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_two,
      norm_sq_eq]
    nlinarith
  have hcl : volume (closure unitTri) ≤ volume unitTri := by
    rw [closure_eq_self_union_frontier]
    exact (measure_union_le _ _).trans (by rw [convex_unitTri.addHaar_frontier volume, add_zero])
  have hsum : ∑ t ∈ F, volume (S t) ≤
      ∑ k, volume (triImage O (V k - O) (V (k + 1) - O) (closure unitTri)) := by
    rw [← measure_biUnion_finset₀ (fun t ht u hu htu => ?_) fun t _ => ?_]
    · refine (measure_mono (Set.iUnion₂_subset fun t ht p hp => ?_)).trans
        (measure_iUnion_fintype_le _ _)
      exact Set.mem_iUnion.2 (polygon_cover V O hO hdet p (hmem t ht p hp).2)
    · exact (Set.disjoint_left.2 fun p h1 h2 =>
        hV.disj t ht u hu htu p ⟨(hmem t ht p h1).1, (hmem u hu p h2).1⟩).aedisjoint
    · exact Convex.nullMeasurableSet (μ := volume) ((convex_unitTri.linear_image _).translate _)
  have h1 : ∑ t ∈ F, volume (S t) = ENNReal.ofReal (∑ t ∈ F, D t) * volume unitTri := by
    rw [ENNReal.ofReal_sum_of_nonneg fun t ht => (hV.orient t ht).le, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t ht => volume_triImage _ _ _ _ (hV.orient t ht).le
  have h2 : ∑ k, volume (triImage O (V k - O) (V (k + 1) - O) (closure unitTri)) ≤
      ENNReal.ofReal (∑ k, det2 (V k - O) (V (k + 1) - O)) * volume unitTri := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => (hdet k).le, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [volume_triImage _ _ _ _ (hdet k).le]
    gcongr
  have := (h1.symm.le.trans hsum).trans h2
  rw [ENNReal.mul_le_mul_iff_left hpos htop] at this
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun k _ => (hdet k).le)).1 this
private lemma oler_polygon_gp {m r : ℕ} [NeZero r] (hm : 3 ≤ m) {q : Fin m → P2}
    (hq_sep : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j))
    (hq_x : ∀ i j, i < j → (q i) 0 < (q j) 0)
    (hq_nocol : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0)
    (V : Fin r → P2) (O : P2) (hO : (r : ℝ) • O = ∑ k, V k)
    (hdet : ∀ k, 0 < det2 (V k - O) (V (k + 1) - O))
    (hq : ∀ i k, 0 ≤ det2 (V (k + 1) - V k) (q i - V k)) :
    (m : ℝ) ≤ (∑ k, det2 (V k - O) (V (k + 1) - O)) / Real.sqrt 3 +
      (∑ k, dist (V k) (V (k + 1))) / 2 + 1 := by
  obtain ⟨F, B, hV, hB_irrefl, hB_bal, hB_supp, heuler⟩ :=
    exists_initial_triangulation hm hq_x hq_nocol
  have hfg := folkman_graham_of_valid_tri hV hB_irrefl heuler hq_sep
  have hproj : ∀ u : P2, ∃ i_lo i_hi : Fin r,
      ∀ x : Fin m, dot2 (V i_lo) u ≤ dot2 (q x) u ∧ dot2 (q x) u ≤ dot2 (V i_hi) u := by
    have hmax : ∀ u : P2, ∃ j, ∀ x, dot2 (q x) u ≤ dot2 (V j) u := by
      intro u
      obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun k => dot2 (V k) u)
        Finset.univ_nonempty
      refine ⟨j, fun x => ?_⟩
      set M := dot2 (V j) u
      have hjk : ∀ k, dot2 (V k) u ≤ M := fun k => hj k (Finset.mem_univ _)
      have hOM : dot2 O u ≤ M := by
        have e : (r : ℝ) * dot2 O u = ∑ k, dot2 (V k) u := by
          have h0 := congrArg (fun v : P2 => v 0) hO
          have h1 := congrArg (fun v : P2 => v 1) hO
          simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply] at h0 h1
          simp only [dot2, Finset.sum_add_distrib, ← Finset.sum_mul, ← h0, ← h1]
          ring
        have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hjk k
        rw [← e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        exact le_of_mul_le_mul_left this (by exact_mod_cast Nat.pos_of_neZero r)
      obtain ⟨k, _, ⟨v, hv, rfl⟩, hx⟩ := polygon_cover V O hO hdet (q x) (hq x)
      have hsub : closure unitTri ⊆
          {v : P2 | dot2 (O + triMap (V k - O) (V (k + 1) - O) v) u ≤ M} := by
        refine closure_minimal (fun v ⟨h0, h1, h⟩ => ?_) (isClosed_le ?_ continuous_const)
        · have e : dot2 (O + triMap (V k - O) (V (k + 1) - O) v) u =
              (1 - v 0 - v 1) * dot2 O u + v 0 * dot2 (V k) u + v 1 * dot2 (V (k + 1)) u := by
            simp only [dot2, triMap_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]; ring
          change dot2 _ u ≤ M
          rw [e]
          have h2 : 0 ≤ 1 - v 0 - v 1 := by linarith
          linarith [mul_le_mul_of_nonneg_left hOM h2, mul_le_mul_of_nonneg_left (hjk k) h0.le,
            mul_le_mul_of_nonneg_left (hjk (k + 1)) h1.le]
        · have h (i : Fin 2) : Continuous fun v : P2 => v i := PiLp.continuous_apply 2 _ i
          simp only [dot2, triMap_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          fun_prop
      rw [← hx]
      exact hsub hv
    intro u
    obtain ⟨hi, hhi⟩ := hmax u
    obtain ⟨lo, hlo⟩ := hmax (-u)
    have hneg : ∀ z : P2, dot2 z (-u) = -dot2 z u := fun z => by
      simp only [dot2, PiLp.neg_apply]; ring
    exact ⟨lo, hi, fun x => ⟨by simpa only [hneg, neg_le_neg_iff] using hlo x, hhi x⟩⟩
  have hper := perimeter_le_poly hq_nocol V hproj hB_irrefl hB_bal hB_supp
  have harea := sum_det_le_polygon hV V O hO hdet hq
  rw [valid_shoelace_sum hV 0] at harea
  refine hfg.trans ?_
  have : 2 / Real.sqrt 3 * (1 / 2 * ∑ e ∈ B, crossO 0 (q e.1) (q e.2)) ≤
      (∑ k, det2 (V k - O) (V (k + 1) - O)) / Real.sqrt 3 := by
    rw [show ∀ x : ℝ, 2 / Real.sqrt 3 * (1 / 2 * x) = x / Real.sqrt 3 from fun x => by ring]
    gcongr
  linarith
theorem oler_polygon {m r : ℕ} [NeZero r] (hm : 3 ≤ m) (p : Fin m → P2)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (V : Fin r → P2) (O : P2) (hO : (r : ℝ) • O = ∑ k, V k)
    (hdet : ∀ k, 0 < det2 (V k - O) (V (k + 1) - O))
    (hp : ∀ i k, 0 ≤ det2 (V (k + 1) - V k) (p i - V k)) :
    (m : ℝ) ≤ (∑ k, det2 (V k - O) (V (k + 1) - O)) / Real.sqrt 3 +
      (∑ k, dist (V k) (V (k + 1))) / 2 + 1 := by
  set A := (∑ k, det2 (V k - O) (V (k + 1) - O)) / Real.sqrt 3 with hA
  set P := (∑ k, dist (V k) (V (k + 1))) / 2 with hP
  set e : Fin r → P2 := fun k => V (k + 1) - V k with he
  set d : Fin r → ℝ := fun k => det2 (e k) (O - V k) with hd
  have hd0 : ∀ k, 0 < d k := fun k => by
    refine (hdet k).trans_eq ?_
    simp only [hd, he, det2, PiLp.sub_apply]; ring
  set M := ∑ k, (|e k 0| + |e k 1|) with hM
  set C := M * ∑ k, (d k)⁻¹ with hC
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ => by positivity
  have hC0 : 0 ≤ C := mul_nonneg hM0 (Finset.sum_nonneg fun k _ => (inv_pos.2 (hd0 k)).le)
  have hCd : ∀ k, M ≤ C * d k := fun k => by
    have h1 : (d k)⁻¹ ≤ ∑ j, (d j)⁻¹ := Finset.single_le_sum
      (f := fun j => (d j)⁻¹) (fun j _ => (inv_pos.2 (hd0 j)).le) (Finset.mem_univ k)
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (hd0 k).le) hM0
    rwa [inv_mul_cancel₀ (hd0 k).ne', mul_one, ← mul_assoc] at this
  set s : ℝ → ℝ := fun δ => (1 + C * δ) / (1 - 2 * δ) with hs
  have key : ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 8), (m : ℝ) ≤ s δ ^ 2 * A + s δ * P + 1 := by
    rintro δ ⟨hδ, hδ8⟩
    obtain ⟨p', hp'_norm, hp'_x, hp'_col⟩ := perturb_prefix p hδ m le_rfl
    have h12 : 0 < 1 - 2 * δ := by linarith
    have hs0 : 0 < s δ := div_pos (by linarith [mul_nonneg hC0 hδ.le]) h12
    set a := (1 - 2 * δ)⁻¹ with ha
    have ha0 : 0 < a := inv_pos.2 h12
    set q0 : Fin m → P2 := fun i => O + a • (p' i - O) with hq0
    set W : Fin r → P2 := fun k => O + s δ • (V k - O) with hW
    have hWO : ∀ k, W k - O = s δ • (V k - O) := fun k => add_sub_cancel_left _ _
    have hdetW : ∀ k, det2 (W k - O) (W (k + 1) - O) =
        s δ ^ 2 * det2 (V k - O) (V (k + 1) - O) := by
      intro k
      simp only [hWO, det2, PiLp.smul_apply, smul_eq_mul]; ring
    have hdistW : ∀ k, dist (W k) (W (k + 1)) = s δ * dist (V k) (V (k + 1)) := fun k => by
      simp only [hW, dist_add_left, dist_smul₀, dist_sub_right, Real.norm_of_nonneg hs0.le]
    have hOW : (r : ℝ) • O = ∑ k, W k := by
      simp only [hW, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, ← hO,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul, sub_self,
        smul_zero, add_zero]
    have hq0_mem : ∀ i k, 0 ≤ det2 (W (k + 1) - W k) (q0 i - W k) := by
      intro i k
      have hu : |p' i 0 - p i 0| ≤ δ ∧ |p' i 1 - p i 1| ≤ δ :=
        ⟨(PiLp.norm_apply_le (p' i - p i) 0).trans (hp'_norm i),
          (PiLp.norm_apply_le (p' i - p i) 1).trans (hp'_norm i)⟩
      have hek : |e k 0| + |e k 1| ≤ M := Finset.single_le_sum
        (f := fun j => |e j 0| + |e j 1|) (fun j _ => by positivity) (Finset.mem_univ k)
      have herr : -(M * δ) ≤ det2 (e k) (p' i - p i) := by
        have h1 := abs_sub (e k 0 * (p' i 1 - p i 1)) (e k 1 * (p' i 0 - p i 0))
        rw [abs_mul, abs_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg (e k 0))
        have h3 := mul_le_mul_of_nonneg_left hu.1 (abs_nonneg (e k 1))
        have h4 := mul_le_mul_of_nonneg_right hek hδ.le
        refine (abs_le.1 (show |det2 (e k) (p' i - p i)| ≤ M * δ from ?_)).1
        simp only [det2, PiLp.sub_apply]
        linarith
      have hid : det2 (W (k + 1) - W k) (q0 i - W k) =
          s δ * (a * (det2 (e k) (p i - V k) + det2 (e k) (p' i - p i) - d k) + s δ * d k) := by
        simp only [hW, hq0, hd, he, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      have hsa : s δ = a * (1 + C * δ) := by rw [ha, hs]; exact div_eq_inv_mul _ _
      rw [hid]
      refine mul_nonneg hs0.le ?_
      rw [hsa, mul_assoc, ← mul_add]
      refine mul_nonneg ha0.le ?_
      linarith [mul_le_mul_of_nonneg_right (hCd k) hδ.le, hp i k]
    have hq0_dist : ∀ i j, i ≠ j → 1 ≤ dist (q0 i) (q0 j) := by
      intro i j hij
      have h1 := dist_triangle4 (p i) (p' i) (p' j) (p j)
      have h2 : dist (p i) (p' i) ≤ δ := by rw [dist_comm, dist_eq_norm]; exact hp'_norm i
      have h3 : dist (p' j) (p j) ≤ δ := by rw [dist_eq_norm]; exact hp'_norm j
      rw [show dist (q0 i) (q0 j) = a * dist (p' i) (p' j) by
        simp only [hq0, dist_add_left, dist_smul₀, dist_sub_right, Real.norm_of_nonneg ha0.le],
        ha, le_inv_mul_iff₀ h12]
      linarith [hp_sep i j hij]
    have hq0_x : ∀ i j, i ≠ j → q0 i 0 ≠ q0 j 0 := by
      intro i j hij h
      apply hp'_x i j hij
      simp only [hq0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      simpa [ha0.ne'] using h
    have hq0_col : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q0 j - q0 i) (q0 k - q0 i) ≠ 0 := by
      intro i j k hij hjk hik h
      have hid : det2 (q0 j - q0 i) (q0 k - q0 i) = a ^ 2 * det2 (p' j - p' i) (p' k - p' i) := by
        simp only [hq0, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hid] at h
      exact hp'_col i j k hij hjk hik ((mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 ha0.ne'))
    set σ : Equiv.Perm (Fin m) := Tuple.sort fun i => q0 i 0
    have hgp := oler_polygon_gp hm (q := fun i => q0 (σ i))
      (fun i j hij => hq0_dist _ _ (σ.injective.ne hij))
      (fun i j hij => lt_of_le_of_ne (Tuple.monotone_sort (fun i => q0 i 0) hij.le)
        (hq0_x _ _ (σ.injective.ne hij.ne)))
      (fun i j k hij hjk hik => hq0_col _ _ _ (σ.injective.ne hij) (σ.injective.ne hjk)
        (σ.injective.ne hik))
      W O hOW (fun k => (hdetW k).symm ▸ mul_pos (pow_pos hs0 2) (hdet k))
      (fun i k => hq0_mem (σ i) k)
    simp only [hdetW, hdistW, ← Finset.mul_sum] at hgp
    refine hgp.trans_eq ?_
    rw [hA, hP]; ring
  have hlim : Filter.Tendsto (fun δ => s δ ^ 2 * A + s δ * P + 1) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (A + P + 1)) := by
    have h0 : s 0 = 1 := by simp [hs]
    have hc : ContinuousAt s 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have := (((hc.pow 2).mul_const A).add (hc.mul_const P)).add_const 1
    simpa [h0] using this.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with δ hδ using key δ hδ
theorem oler_triangle {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (hL : 0 < L)
    (p : Fin m → P2) (hp_mem : ∀ i, p i ∈ eqTriHalf L)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) :
    (m : ℝ) ≤ (L + 1) * (L + 2) / 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set V : Fin 3 → P2 := ![!₂[0, 0], !₂[L, 0], !₂[L / 2, L * Real.sqrt 3 / 2] ] with hV
  set O : P2 := !₂[L / 2, L * Real.sqrt 3 / 6] with hOd
  have hpos : 0 < L ^ 2 * Real.sqrt 3 := by positivity
  have hd : ∀ k, det2 (V k - O) (V (k + 1) - O) = L ^ 2 * Real.sqrt 3 / 6 := by
    intro k; fin_cases k <;> simp [hV, hOd, det2] <;> ring
  have hl : ∀ k, dist (V k) (V (k + 1)) = L := by
    intro k
    rw [← sq_eq_sq₀ dist_nonneg hL.le, dist_sq_eq]
    fin_cases k <;> simp [hV] <;> linear_combination (L ^ 2 / 4) * h3
  have h := oler_polygon hm p hp_sep V O (by
      apply p2_ext <;> simp [hV, hOd, Fin.sum_univ_three] <;> ring)
    (fun k => by rw [hd]; positivity) (fun i k => by
      obtain ⟨h1, h2, h4⟩ := hp_mem i
      fin_cases k <;> simp [hV, det2]
      · exact mul_nonneg hL.le h1
      · linarith [mul_nonneg hL.le h4]
      · linarith [mul_nonneg hL.le h2])
  simp only [hd, hl, Fin.sum_univ_three] at h
  refine h.trans_eq ?_
  field_simp
  ring
theorem oler_rhombus {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (hL : 0 < L)
    (p : Fin m → P2) (hp_mem : ∀ i, p i ∈ rhombusHalf L)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) :
    (m : ℝ) ≤ L ^ 2 + 2 * L + 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set V : Fin 4 → P2 := ![!₂[0, 0], !₂[L / 2, -(L * Real.sqrt 3 / 2)], !₂[L, 0],
    !₂[L / 2, L * Real.sqrt 3 / 2] ] with hV
  set O : P2 := !₂[L / 2, 0] with hOd
  have hpos : 0 < L ^ 2 * Real.sqrt 3 := by positivity
  have hd : ∀ k, det2 (V k - O) (V (k + 1) - O) = L ^ 2 * Real.sqrt 3 / 4 := by
    intro k; fin_cases k <;> simp [hV, hOd, det2] <;> ring
  have hl : ∀ k, dist (V k) (V (k + 1)) = L := by
    intro k
    rw [← sq_eq_sq₀ dist_nonneg hL.le, dist_sq_eq]
    fin_cases k <;> (simp [hV]; linear_combination (L ^ 2 / 4) * h3)
  have h := oler_polygon hm p hp_sep V O (by
      apply p2_ext
      · simp [hV, hOd, Fin.sum_univ_four]; ring
      · simp [hV, hOd, Fin.sum_univ_four])
    (fun k => by rw [hd]; positivity) (fun i k => by
      obtain ⟨h1, h2, h4, h5⟩ := hp_mem i
      fin_cases k <;> simp [hV, det2]
      · linarith [mul_nonneg hL.le h2]
      · linarith [mul_nonneg hL.le h5]
      · linarith [mul_nonneg hL.le h4]
      · linarith [mul_nonneg hL.le h1])
  simp only [hd, hl, Fin.sum_univ_four] at h
  refine h.trans_eq ?_
  field_simp
  ring
theorem oler_hexagon {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (hL : 0 < L)
    (p : Fin m → P2) (hp_mem : ∀ i, p i ∈ hexagonHalf L)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) :
    (m : ℝ) ≤ 3 * L ^ 2 + 3 * L + 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set V : Fin 6 → P2 := ![!₂[L, 0], !₂[L / 2, L * Real.sqrt 3 / 2],
    !₂[-L / 2, L * Real.sqrt 3 / 2], !₂[-L, 0], !₂[-L / 2, -(L * Real.sqrt 3 / 2)],
    !₂[L / 2, -(L * Real.sqrt 3 / 2)] ] with hV
  have hpos : 0 < L ^ 2 * Real.sqrt 3 := by positivity
  have hd : ∀ k, det2 (V k - 0) (V (k + 1) - 0) = L ^ 2 * Real.sqrt 3 / 2 := by
    intro k; fin_cases k <;> simp [hV, det2] <;> ring
  have hl : ∀ k, dist (V k) (V (k + 1)) = L := by
    intro k
    rw [← sq_eq_sq₀ dist_nonneg hL.le, dist_sq_eq]
    fin_cases k <;> simp [hV] <;> first | ring1 | linear_combination (L ^ 2 / 4) * h3
  have h := oler_polygon hm p hp_sep V 0 (by
      apply p2_ext <;> simp [hV, Fin.sum_univ_six] <;> ring)
    (fun k => by rw [hd]; positivity) (fun i k => by
      obtain ⟨h1, h2, h4⟩ := hp_mem i
      rw [abs_le] at h1 h2 h4
      fin_cases k <;> simp [hV, det2]
      · linarith [mul_le_mul_of_nonneg_left h4.2 hL.le]
      · linarith [mul_le_mul_of_nonneg_left h1.2 hL.le]
      · linarith [mul_le_mul_of_nonneg_left h2.1 hL.le]
      · linarith [mul_le_mul_of_nonneg_left h4.1 hL.le]
      · linarith [mul_le_mul_of_nonneg_left h1.1 hL.le]
      · linarith [mul_le_mul_of_nonneg_left h2.2 hL.le])
  simp only [hd, hl, Fin.sum_univ_six] at h
  refine h.trans_eq ?_
  field_simp
  ring
end ErdosOler.M2
end
section
namespace ErdosOler.M2
open scoped BigOperators
lemma two_mul_triNum (k : ℕ) : 2 * triNum k = (k + 1) * (k + 2) := by
  unfold triNum
  have heven : 2 ∣ (k + 1) * (k + 2) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    · exact ⟨(m + 1) * (2 * m + 3), by ring⟩
  exact Nat.mul_div_cancel' heven
noncomputable def sideHeight (L : ℝ) (s : Fin 3) (z : P2) : ℝ :=
  match s with
  | 0 => z 1
  | 1 => (Real.sqrt 3 * (L - z 0) - z 1) / 2
  | 2 => (Real.sqrt 3 * z 0 - z 1) / 2
lemma mem_eqTriHalf_iff_heights {L : ℝ} (z : P2) :
    z ∈ eqTriHalf L ↔
      0 ≤ sideHeight L 0 z ∧ 0 ≤ sideHeight L 1 z ∧ 0 ≤ sideHeight L 2 z := by
  simp only [eqTriHalf, Set.mem_ofPred_eq, sideHeight]
  constructor
  · rintro ⟨h0, h2, h1⟩; exact ⟨h0, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, by linarith, by linarith⟩
lemma sum_sideHeights (L : ℝ) (z : P2) :
    sideHeight L 0 z + sideHeight L 1 z + sideHeight L 2 z = L * Real.sqrt 3 / 2 := by
  simp only [sideHeight]; ring
lemma dist_sq_triV0_eq_heights (L : ℝ) (z : P2) :
    dist z triV0 ^ 2 = (4 / 3 : ℝ) *
      (sideHeight L 0 z ^ 2 + sideHeight L 0 z * sideHeight L 2 z + sideHeight L 2 z ^ 2) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_sq_eq]
  simp only [triV0, sideHeight, vec2_zero, vec2_one]
  linear_combination -(z 0 ^ 2 / 3) * hs3
lemma dist_sq_triV1_eq_heights (L : ℝ) (z : P2) :
    dist z (triV1 L) ^ 2 = (4 / 3 : ℝ) *
      (sideHeight L 0 z ^ 2 + sideHeight L 0 z * sideHeight L 1 z + sideHeight L 1 z ^ 2) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_sq_eq]
  simp only [triV1, sideHeight, vec2_zero, vec2_one]
  linear_combination -((L - z 0) ^ 2 / 3) * hs3
lemma dist_sq_triV2_eq_heights (L : ℝ) (z : P2) :
    dist z (triV2 L) ^ 2 = (4 / 3 : ℝ) *
      (sideHeight L 1 z ^ 2 + sideHeight L 1 z * sideHeight L 2 z + sideHeight L 2 z ^ 2) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_sq_eq]
  simp only [triV2, sideHeight, vec2_zero, vec2_one]
  linear_combination -((L / 2 - z 0) ^ 2 / 3) * hs3
private lemma sum_sq_le_of_sum_zero {a b c M : ℝ}
    (habc : a + b + c = 0) (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ 2 * M ^ 2 := by
  have ha2 : a ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp ha]
  have hb2 : b ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hb]
  have hc2 : c ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hc]
  by_cases h1 : 0 ≤ a * b
  · have : c = -(a + b) := by linarith
    have : a ^ 2 + b ^ 2 + c ^ 2 = 2 * c ^ 2 - 2 * (a * b) := by rw [this]; ring
    linarith
  · by_cases h2 : 0 ≤ b * c
    · have : a = -(b + c) := by linarith
      have : a ^ 2 + b ^ 2 + c ^ 2 = 2 * a ^ 2 - 2 * (b * c) := by rw [this]; ring
      linarith
    · have h3 : 0 ≤ c * a := by
        have hab_neg : a * b < 0 := lt_of_not_ge h1
        have hbc_neg : b * c < 0 := lt_of_not_ge h2
        have hprod : 0 < (a * b) * (b * c) := mul_pos_of_neg_of_neg hab_neg hbc_neg
        have hid : (a * b) * (b * c) = b ^ 2 * (c * a) := by ring
        rw [hid] at hprod
        have hb_pos : 0 < b ^ 2 := by
          have hb_ne : b ≠ 0 := by intro hb0; rw [hb0, mul_zero] at hab_neg; exact lt_irrefl _ hab_neg
          exact sq_pos_of_ne_zero hb_ne
        exact (pos_of_mul_pos_right hprod hb_pos.le).le
      have : b = -(c + a) := by linarith
      have : a ^ 2 + b ^ 2 + c ^ 2 = 2 * b ^ 2 - 2 * (c * a) := by rw [this]; ring
      linarith
lemma dist_le_of_mem_eqTriHalf {L : ℝ} (hL : 0 ≤ L) {u v : P2}
    (hu : u ∈ eqTriHalf L) (hv : v ∈ eqTriHalf L) : dist u v ≤ L := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases hu with ⟨hu0, hu2, hu1⟩
  rcases hv with ⟨hv0, hv2, hv1⟩
  have hsq : dist u v ^ 2 ≤ L ^ 2 := by
    rw [dist_sq_eq]
    set dx := u 0 - v 0
    set dy := u 1 - v 1
    set a := 2 * (u 1 - v 1)
    set b := Real.sqrt 3 * (u 0 - v 0) - (u 1 - v 1)
    set c := -Real.sqrt 3 * (u 0 - v 0) - (u 1 - v 1)
    have habc : a + b + c = 0 := by dsimp [a, b, c]; ring
    have ha : |a| ≤ L * Real.sqrt 3 := by dsimp [a]; rw [abs_le]; constructor <;> linarith
    have hb : |b| ≤ L * Real.sqrt 3 := by dsimp [b]; rw [abs_le]; constructor <;> linarith
    have hc : |c| ≤ L * Real.sqrt 3 := by dsimp [c]; rw [abs_le]; constructor <;> linarith
    have hsum_sq := sum_sq_le_of_sum_zero habc ha hb hc
    have hid' : a ^ 2 + b ^ 2 + c ^ 2 = 6 * (dx ^ 2 + dy ^ 2) := by
      dsimp [a, b, c, dx, dy]
      linear_combination 2 * dx ^ 2 * hs3
    have hR : 2 * (L * Real.sqrt 3) ^ 2 = 6 * L ^ 2 := by
      linear_combination 2 * L ^ 2 * hs3
    linarith
  exact (abs_le_of_sq_le_sq' hsq hL).2
theorem counterexample_params {k : ℕ} (hk1 : 1 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < (k : ℝ))
    (p : Fin (triNum k - 1) → P2) (hp_mem : ∀ i, p i ∈ eqTriHalf ℓ)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) :
    3 ≤ k ∧ 0 < ℓ ∧
      let δ := (k : ℝ) - ℓ
      let E := ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((triNum k - 1 : ℕ) : ℝ)
      0 < δ ∧ δ < 1 / 4 ∧ 0 ≤ E ∧ E < 2 ∧ E = 2 - (2 * (k : ℝ) + 3) * δ + δ ^ 2 := by
  have hℓ_nn : 0 ≤ ℓ := by
    have hN : 1 ≤ triNum k - 1 := by
      have h2 := two_mul_triNum k
      have : 6 ≤ (k + 1) * (k + 2) := by nlinarith
      omega
    rcases hp_mem ⟨0, by omega⟩ with ⟨h1, h2, h3⟩
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hk_ne1 : k ≠ 1 := by
    intro h; subst h
    have hN : triNum 1 - 1 = 2 := by decide
    have h01 : (⟨0, by omega⟩ : Fin (triNum 1 - 1)) ≠ ⟨1, by omega⟩ := by intro heq; simp at heq
    have hd := hp_sep ⟨0, by omega⟩ ⟨1, by omega⟩ h01
    have hle := dist_le_of_mem_eqTriHalf hℓ_nn (hp_mem ⟨0, by omega⟩) (hp_mem ⟨1, by omega⟩)
    push_cast at hℓ_lt; linarith
  have hk_ne2 : k ≠ 2 := by
    intro h; subst h
    have hN : triNum 2 - 1 = 5 := by decide
    let bin : Fin (triNum 2 - 1) → Fin 4 := fun i =>
      if ℓ * Real.sqrt 3 / 4 ≤ sideHeight ℓ 0 (p i) then 0
      else if ℓ * Real.sqrt 3 / 4 ≤ sideHeight ℓ 1 (p i) then 1
      else if ℓ * Real.sqrt 3 / 4 ≤ sideHeight ℓ 2 (p i) then 2
      else 3
    have hnotinj : ¬ Function.Injective bin := by
      intro hinj
      have hcard := Fintype.card_le_of_injective bin hinj
      simp [hN] at hcard
    rw [Function.not_injective_iff] at hnotinj
    rcases hnotinj with ⟨i, j, hbin, hij⟩
    have hsep := hp_sep i j hij
    have hdist_half : dist (p i) (p j) ≤ ℓ / 2 := by
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hhi := (mem_eqTriHalf_iff_heights (p i)).mp (hp_mem i)
      have hhj := (mem_eqTriHalf_iff_heights (p j)).mp (hp_mem j)
      have hsumi := sum_sideHeights ℓ (p i)
      have hsumj := sum_sideHeights ℓ (p j)
      have hcase : (ℓ * Real.sqrt 3 / 4 ≤ sideHeight ℓ 0 (p i) ∧ ℓ * Real.sqrt 3 / 4 ≤ sideHeight ℓ 0 (p j)) ∨
          (ℓ * Real.sqrt 3 / 4 ≤ sideHeight ℓ 1 (p i) ∧ ℓ * Real.sqrt 3 / 4 ≤ sideHeight ℓ 1 (p j)) ∨
          (ℓ * Real.sqrt 3 / 4 ≤ sideHeight ℓ 2 (p i) ∧ ℓ * Real.sqrt 3 / 4 ≤ sideHeight ℓ 2 (p j)) ∨
          (sideHeight ℓ 0 (p i) < ℓ * Real.sqrt 3 / 4 ∧ sideHeight ℓ 1 (p i) < ℓ * Real.sqrt 3 / 4 ∧
           sideHeight ℓ 2 (p i) < ℓ * Real.sqrt 3 / 4 ∧
           sideHeight ℓ 0 (p j) < ℓ * Real.sqrt 3 / 4 ∧ sideHeight ℓ 1 (p j) < ℓ * Real.sqrt 3 / 4 ∧
           sideHeight ℓ 2 (p j) < ℓ * Real.sqrt 3 / 4) := by
        dsimp [bin] at hbin
        split_ifs at hbin <;>
          first
          | exact Or.inl ⟨by assumption, by assumption⟩
          | exact Or.inr (Or.inl ⟨by assumption, by assumption⟩)
          | exact Or.inr (Or.inr (Or.inl ⟨by assumption, by assumption⟩))
          | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩))
          | exact absurd hbin (by decide)
      have h0 : |sideHeight ℓ 0 (p i) - sideHeight ℓ 0 (p j)| ≤ ℓ * Real.sqrt 3 / 4 := by
        rw [abs_le]; rcases hcase with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a0, a1, a2, b0, b1, b2⟩ <;> constructor <;> linarith
      have h1 : |sideHeight ℓ 1 (p i) - sideHeight ℓ 1 (p j)| ≤ ℓ * Real.sqrt 3 / 4 := by
        rw [abs_le]; rcases hcase with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a0, a1, a2, b0, b1, b2⟩ <;> constructor <;> linarith
      have h2 : |sideHeight ℓ 2 (p i) - sideHeight ℓ 2 (p j)| ≤ ℓ * Real.sqrt 3 / 4 := by
        rw [abs_le]; rcases hcase with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a0, a1, a2, b0, b1, b2⟩ <;> constructor <;> linarith
      set a := 2 * (sideHeight ℓ 0 (p i) - sideHeight ℓ 0 (p j))
      set b := 2 * (sideHeight ℓ 1 (p i) - sideHeight ℓ 1 (p j))
      set c := 2 * (sideHeight ℓ 2 (p i) - sideHeight ℓ 2 (p j))
      have habc : a + b + c = 0 := by dsimp [a, b, c]; linarith
      have ha : |a| ≤ (ℓ / 2) * Real.sqrt 3 := by
        dsimp [a]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      have hb : |b| ≤ (ℓ / 2) * Real.sqrt 3 := by
        dsimp [b]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      have hc : |c| ≤ (ℓ / 2) * Real.sqrt 3 := by
        dsimp [c]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      have hsum_sq := sum_sq_le_of_sum_zero habc ha hb hc
      have hid : a ^ 2 + b ^ 2 + c ^ 2 = 6 * dist (p i) (p j) ^ 2 := by
        rw [dist_sq_eq]; dsimp [a, b, c, sideHeight]
        linear_combination 2 * ((p i) 0 - (p j) 0) ^ 2 * hs3
      have hR : 2 * ((ℓ / 2) * Real.sqrt 3) ^ 2 = 6 * (ℓ / 2) ^ 2 := by
        linear_combination 2 * (ℓ / 2) ^ 2 * hs3
      have hsq : dist (p i) (p j) ^ 2 ≤ (ℓ / 2) ^ 2 := by linarith
      exact (abs_le_of_sq_le_sq' hsq (by linarith)).2
    push_cast at hℓ_lt; linarith
  have hk3 : 3 ≤ k := by omega
  have hN3 : 3 ≤ triNum k - 1 := by
    have h2 := two_mul_triNum k
    have : 20 ≤ (k + 1) * (k + 2) := by nlinarith
    omega
  have hℓ_pos : 0 < ℓ := by
    have h01 : (⟨0, by omega⟩ : Fin (triNum k - 1)) ≠ ⟨1, by omega⟩ := by intro heq; simp at heq
    have hd := hp_sep ⟨0, by omega⟩ ⟨1, by omega⟩ h01
    have hle := dist_le_of_mem_eqTriHalf hℓ_nn (hp_mem ⟨0, by omega⟩) (hp_mem ⟨1, by omega⟩)
    linarith
  have holer := oler_triangle hN3 hℓ_pos p hp_mem hp_sep
  have h2N : (2 : ℝ) * ((triNum k - 1 : ℕ) : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 2) - 2 := by
    have hpos : 1 ≤ triNum k := by have := two_mul_triNum k; nlinarith
    have hcast : ((triNum k - 1 : ℕ) : ℝ) = (triNum k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hpos
    have h2 : (2 : ℝ) * (triNum k : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 2) := by exact_mod_cast two_mul_triNum k
    linarith
  dsimp only
  set δ := (k : ℝ) - ℓ
  set E := ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((triNum k - 1 : ℕ) : ℝ)
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hE_nn : 0 ≤ E := by dsimp [E]; linarith
  have hE_eq : E = 2 - (2 * (k : ℝ) + 3) * δ + δ ^ 2 := by
    dsimp [E, δ]; rw [h2N]; ring
  have hkr : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hE_lt : E < 2 := by
    have hδ_lt_k : δ < (k : ℝ) := by dsimp [δ]; linarith
    nlinarith
  have hδ_lt : δ < 1 / 4 := by
    by_contra hge; push Not at hge
    have hδ_lt_k : δ < (k : ℝ) := by dsimp [δ]; linarith
    have hf1 : 2 - (2 * (k : ℝ) + 3) * (1 / 4) + (1 / 4 : ℝ) ^ 2 < 0 := by linarith
    have hfk : 2 - (2 * (k : ℝ) + 3) * (k : ℝ) + (k : ℝ) ^ 2 < 0 := by nlinarith
    have hconv : (δ - 1 / 4) * ((k : ℝ) - δ) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact ⟨hk3, hℓ_pos, hδ_pos, hδ_lt, hE_nn, hE_lt, hE_eq⟩
lemma isSaturated_eqTri {n : ℕ} (hn : 2 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : Fin n → P2) (hp_mem : ∀ i, p i ∈ eqTriHalf ℓ)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hE : ℓ ^ 2 + 3 * ℓ + 2 - 2 * (n : ℝ) < 2) :
    ∀ z ∈ eqTriHalf ℓ, ∃ i : Fin n, dist z (p i) < 1 := by
  intro z hz
  by_contra hall
  push Not at hall
  let p' : Fin (n + 1) → P2 := fun i => if h : i.1 < n then p ⟨i.1, h⟩ else z
  have hp'_mem : ∀ i, p' i ∈ eqTriHalf ℓ := by
    intro i; dsimp [p']; split_ifs with h
    · exact hp_mem ⟨i.1, h⟩
    · exact hz
  have hp'_sep : ∀ i j, i ≠ j → 1 ≤ dist (p' i) (p' j) := by
    intro i j hij; dsimp [p']
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;> simp only [hi, hj, dite_true, dite_false]
    · exact hp_sep ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)))
    · rw [dist_comm]; exact hall ⟨i.1, hi⟩
    · exact hall ⟨j.1, hj⟩
    · exfalso; apply hij; ext; omega
  have holer := oler_triangle (by omega) hℓ p' hp'_mem hp'_sep
  push_cast at holer
  linarith
lemma isSaturated_rhombus {n : ℕ} (hn : 2 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : Fin n → P2) (hp_mem : ∀ i, p i ∈ rhombusHalf ℓ)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hE : 2 * (ℓ ^ 2 + 2 * ℓ + 1) - 2 * (n : ℝ) < 2) :
    ∀ z ∈ rhombusHalf ℓ, ∃ i : Fin n, dist z (p i) < 1 := by
  intro z hz
  by_contra hall
  push Not at hall
  let p' : Fin (n + 1) → P2 := fun i => if h : i.1 < n then p ⟨i.1, h⟩ else z
  have hp'_mem : ∀ i, p' i ∈ rhombusHalf ℓ := by
    intro i; dsimp [p']; split_ifs with h
    · exact hp_mem ⟨i.1, h⟩
    · exact hz
  have hp'_sep : ∀ i j, i ≠ j → 1 ≤ dist (p' i) (p' j) := by
    intro i j hij; dsimp [p']
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;> simp only [hi, hj, dite_true, dite_false]
    · exact hp_sep ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)))
    · rw [dist_comm]; exact hall ⟨i.1, hi⟩
    · exact hall ⟨j.1, hj⟩
    · exfalso; apply hij; ext; omega
  have holer := oler_rhombus (by omega) hℓ p' hp'_mem hp'_sep
  push_cast at holer
  linarith
private lemma corner_angle_le_60 {ℓ : ℝ} (_hℓ : 0 ≤ ℓ) (c : Fin 3) {A B : P2}
    (hA : A ∈ eqTriHalf ℓ) (hB : B ∈ eqTriHalf ℓ) :
    let O := match c with | 0 => triV0 | 1 => triV1 ℓ | 2 => triV2 ℓ
    dist A O * dist B O ≤ 2 * dot2 (A - O) (B - O) := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcone : ∀ a1 a2 b1 b2 : ℝ, 0 ≤ a1 → 0 ≤ a2 → 0 ≤ b1 → 0 ≤ b2 →
      0 ≤ a1 * b1 + a2 * b2 + (a1 * b2 + a2 * b1) / 2 ∧
      (a1 ^ 2 + a1 * a2 + a2 ^ 2) * (b1 ^ 2 + b1 * b2 + b2 ^ 2) ≤
      4 * (a1 * b1 + a2 * b2 + (a1 * b2 + a2 * b1) / 2) ^ 2 := by
    intro a1 a2 b1 b2 ha1 ha2 hb1 hb2
    constructor
    · positivity
    · have hid : 4 * (a1 * b1 + a2 * b2 + (a1 * b2 + a2 * b1) / 2) ^ 2 -
          (a1 ^ 2 + a1 * a2 + a2 ^ 2) * (b1 ^ 2 + b1 * b2 + b2 ^ 2) =
          3 * (a1 * b1 + a2 * b2) ^ 2 + 3 * (a1 * b1 + a2 * b2) * (a1 * b2 + a2 * b1) +
          3 * (a1 * b1) * (a2 * b2) := by ring
      have hnn : 0 ≤ 3 * (a1 * b1 + a2 * b2) ^ 2 + 3 * (a1 * b1 + a2 * b2) * (a1 * b2 + a2 * b1) +
          3 * (a1 * b1) * (a2 * b2) := by positivity
      linarith
  have hfinish : ∀ (O : P2) (a1 a2 b1 b2 : ℝ), 0 ≤ a1 → 0 ≤ a2 → 0 ≤ b1 → 0 ≤ b2 →
      dist A O ^ 2 = a1 ^ 2 + a1 * a2 + a2 ^ 2 →
      dist B O ^ 2 = b1 ^ 2 + b1 * b2 + b2 ^ 2 →
      dot2 (A - O) (B - O) = a1 * b1 + a2 * b2 + (a1 * b2 + a2 * b1) / 2 →
      dist A O * dist B O ≤ 2 * dot2 (A - O) (B - O) := by
    intro O a1 a2 b1 b2 ha1 ha2 hb1 hb2 hda hdb hdot
    rcases hcone a1 a2 b1 b2 ha1 ha2 hb1 hb2 with ⟨hdot_nn, hsq⟩
    have hsq' : (dist A O * dist B O) ^ 2 ≤ (2 * dot2 (A - O) (B - O)) ^ 2 := by
      rw [mul_pow, hda, hdb, hdot]; linarith
    exact (abs_le_of_sq_le_sq' hsq' (by linarith)).2
  rcases hA with ⟨hA0, hA2, hA1⟩
  rcases hB with ⟨hB0, hB2, hB1⟩
  have hs3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs3_sq]
  have hs3_4 : Real.sqrt 3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3_sq]; norm_num
  fin_cases c
  ·
    apply hfinish triV0 ((Real.sqrt 3 * A 0 - A 1) / Real.sqrt 3) (2 * A 1 / Real.sqrt 3)
      ((Real.sqrt 3 * B 0 - B 1) / Real.sqrt 3) (2 * B 1 / Real.sqrt 3)
      (div_nonneg hA2 hs3_pos.le) (div_nonneg (by linarith) hs3_pos.le)
      (div_nonneg hB2 hs3_pos.le) (div_nonneg (by linarith) hs3_pos.le)
    · rw [dist_sq_eq]; simp only [triV0, vec2_zero, vec2_one]; field_simp [hs3_pos.ne']; ring_nf; simp only [hs3_sq]
    · rw [dist_sq_eq]; simp only [triV0, vec2_zero, vec2_one]; field_simp [hs3_pos.ne']; ring_nf; simp only [hs3_sq]
    · simp only [dot2, triV0, p2_sub_zero, p2_sub_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hs3_pos.ne']; ring_nf; simp only [hs3_sq]
  ·
    apply hfinish (triV1 ℓ) ((Real.sqrt 3 * (ℓ - A 0) - A 1) / Real.sqrt 3) (2 * A 1 / Real.sqrt 3)
      ((Real.sqrt 3 * (ℓ - B 0) - B 1) / Real.sqrt 3) (2 * B 1 / Real.sqrt 3)
      (div_nonneg hA1 hs3_pos.le) (div_nonneg (by linarith) hs3_pos.le)
      (div_nonneg hB1 hs3_pos.le) (div_nonneg (by linarith) hs3_pos.le)
    · rw [dist_sq_eq]; simp only [triV1, vec2_zero, vec2_one]; field_simp [hs3_pos.ne']; ring_nf; simp only [hs3_sq]
    · rw [dist_sq_eq]; simp only [triV1, vec2_zero, vec2_one]; field_simp [hs3_pos.ne']; ring_nf; simp only [hs3_sq]
    · simp only [dot2, triV1, p2_sub_zero, p2_sub_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hs3_pos.ne']; ring_nf; simp only [hs3_sq]
  ·
    apply hfinish (triV2 ℓ) ((Real.sqrt 3 * (ℓ - A 0) - A 1) / Real.sqrt 3)
      ((Real.sqrt 3 * A 0 - A 1) / Real.sqrt 3)
      ((Real.sqrt 3 * (ℓ - B 0) - B 1) / Real.sqrt 3)
      ((Real.sqrt 3 * B 0 - B 1) / Real.sqrt 3)
      (div_nonneg hA1 hs3_pos.le) (div_nonneg hA2 hs3_pos.le)
      (div_nonneg hB1 hs3_pos.le) (div_nonneg hB2 hs3_pos.le)
    · rw [dist_sq_eq]; simp only [triV2, vec2_zero, vec2_one]; field_simp [hs3_pos.ne']; ring_nf; simp only [hs3_sq, hs3_3, hs3_4]; ring
    · rw [dist_sq_eq]; simp only [triV2, vec2_zero, vec2_one]; field_simp [hs3_pos.ne']; ring_nf; simp only [hs3_sq, hs3_3, hs3_4]; ring
    · simp only [dot2, triV2, p2_sub_zero, p2_sub_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hs3_pos.ne']; ring_nf; simp only [hs3_sq, hs3_3, hs3_4]; ring
private lemma occupy_one_corner {n : ℕ} (hn : 1 ≤ n) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (p : Fin n → P2) (hp_mem : ∀ i, p i ∈ eqTriHalf ℓ)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hsat : ∀ z ∈ eqTriHalf ℓ, ∃ i : Fin n, dist z (p i) < 1)
    (c : Fin 3) :
    let O := match c with | 0 => triV0 | 1 => triV1 ℓ | 2 => triV2 ℓ
    ∃ p' : Fin n → P2,
      (∀ i, p' i ∈ eqTriHalf ℓ) ∧
      (∀ i j, i ≠ j → 1 ≤ dist (p' i) (p' j)) ∧
      (∃ i, p' i = O) ∧
      (∀ c' : Fin 3, let O' := match c' with | 0 => triV0 | 1 => triV1 ℓ | 2 => triV2 ℓ
        (∃ i, p i = O') → (∃ i, p' i = O')) := by
  intro O
  have hO_mem : O ∈ eqTriHalf ℓ := by
    have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    dsimp only [O]
    fin_cases c <;> simp only [eqTriHalf, Set.mem_ofPred_eq, triV0, triV1, triV2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact ⟨le_rfl, by linarith, by nlinarith⟩
    · exact ⟨le_rfl, by nlinarith, by linarith⟩
    · exact ⟨by positivity, by linarith, by linarith⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ (fun i : Fin n => dist (p i) O) hne with ⟨i0, _, hi0_min⟩
  have hi0_lt : dist (p i0) O < 1 := by
    rcases hsat O hO_mem with ⟨j, hj⟩
    rw [dist_comm] at hj
    exact lt_of_le_of_lt (hi0_min j (Finset.mem_univ j)) hj
  let p' : Fin n → P2 := Function.update p i0 O
  refine ⟨p', ?_, ?_, ⟨i0, by simp [p']⟩, ?_⟩
  · intro i
    by_cases hi : i = i0
    · subst hi; simpa [p'] using hO_mem
    · simpa [p', hi] using hp_mem i
  · intro i j hij
    by_cases hi : i = i0
    · rw [hi] at hij ⊢
      have hj : j ≠ i0 := hij.symm
      simp only [p', Function.update_self, Function.update_of_ne hj]
      rw [dist_comm O (p j)]
      have hsep := hp_sep i0 j hij
      have hmin := hi0_min j (Finset.mem_univ j)
      have hang := corner_angle_le_60 (by linarith) c (hp_mem i0) (hp_mem j)
      have hcos_id : dist (p i0) (p j) ^ 2 =
          dist (p i0) O ^ 2 + dist (p j) O ^ 2 - 2 * dot2 (p i0 - O) (p j - O) := by
        simp only [dist_sq_eq, dot2, p2_sub_zero, p2_sub_one]; ring
      have hsq : 1 ≤ dist (p j) O ^ 2 := by
        have h1 : 1 ≤ dist (p i0) (p j) ^ 2 := by nlinarith
        nlinarith [dist_nonneg (x := p i0) (y := O), dist_nonneg (x := p j) (y := O)]
      nlinarith [dist_nonneg (x := p j) (y := O)]
    · by_cases hj : j = i0
      · rw [hj] at hij ⊢
        simp only [p', Function.update_self, Function.update_of_ne hi]
        have hsep := hp_sep i0 i hij.symm
        have hmin := hi0_min i (Finset.mem_univ i)
        have hang := corner_angle_le_60 (by linarith) c (hp_mem i0) (hp_mem i)
        have hcos_id : dist (p i0) (p i) ^ 2 =
            dist (p i0) O ^ 2 + dist (p i) O ^ 2 - 2 * dot2 (p i0 - O) (p i - O) := by
          simp only [dist_sq_eq, dot2, p2_sub_zero, p2_sub_one]; ring
        have hsq : 1 ≤ dist (p i) O ^ 2 := by
          have h1 : 1 ≤ dist (p i0) (p i) ^ 2 := by nlinarith
          nlinarith [dist_nonneg (x := p i0) (y := O), dist_nonneg (x := p i) (y := O)]
        nlinarith [dist_nonneg (x := p i) (y := O)]
      · simp only [p', Function.update_of_ne hi, Function.update_of_ne hj]
        exact hp_sep i j hij
  · intro c' O' ⟨k, hk⟩
    by_cases hcc' : c' = c
    · subst hcc'; exact ⟨i0, by simp [p', O, O']⟩
    · have hk_ne : k ≠ i0 := by
        intro heq; subst heq
        have hdist_corners : dist O' O = ℓ := by
          have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hsq : dist O' O ^ 2 = ℓ ^ 2 := by
            dsimp only [O, O']
            fin_cases c <;> fin_cases c' <;> try exact absurd rfl hcc'
            all_goals
              rw [dist_sq_eq]
              simp only [triV0, triV1, triV2, vec2_zero, vec2_one]
              ring_nf; try simp only [hs3]; try ring
          exact (sq_eq_sq₀ dist_nonneg (by linarith)).mp hsq
        rw [hk] at hi0_lt
        linarith
      exact ⟨k, by simp [p', Function.update_of_ne hk_ne, hk]⟩
theorem davis_occupy_corners {n : ℕ} (hn : 2 ≤ n) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (p : Fin n → P2) (hp_mem : ∀ i, p i ∈ eqTriHalf ℓ)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hE : ℓ ^ 2 + 3 * ℓ + 2 - 2 * (n : ℝ) < 2) :
    ∃ p' : Fin n → P2,
      (∀ i, p' i ∈ eqTriHalf ℓ) ∧
      (∀ i j, i ≠ j → 1 ≤ dist (p' i) (p' j)) ∧
      (∃ i, p' i = triV0) ∧ (∃ i, p' i = triV1 ℓ) ∧ (∃ i, p' i = triV2 ℓ) := by
  have hsat0 := isSaturated_eqTri hn (by linarith) p hp_mem hp_sep hE
  rcases occupy_one_corner (by omega) hℓ p hp_mem hp_sep hsat0 0 with ⟨p1, h1m, h1s, h1v0, _⟩
  have hsat1 := isSaturated_eqTri hn (by linarith) p1 h1m h1s hE
  rcases occupy_one_corner (by omega) hℓ p1 h1m h1s hsat1 1 with ⟨p2, h2m, h2s, h2v1, h2keep⟩
  have h2v0 := h2keep 0 h1v0
  have hsat2 := isSaturated_eqTri hn (by linarith) p2 h2m h2s hE
  rcases occupy_one_corner (by omega) hℓ p2 h2m h2s hsat2 2 with ⟨p3, h3m, h3s, h3v2, h3keep⟩
  exact ⟨p3, h3m, h3s, h3keep 0 h2v0, h3keep 1 h2v1, h3v2⟩
lemma noncorner_at_most_one_side {L : ℝ} {z : P2} (hz : z ∈ eqTriHalf L)
    (hV0 : 1 ≤ dist z triV0) (hV1 : 1 ≤ dist z (triV1 L)) (hV2 : 1 ≤ dist z (triV2 L))
    {s1 s2 : Fin 3} (hne : s1 ≠ s2)
    (hs1 : sideHeight L s1 z < 1 / 2) (hs2 : sideHeight L s2 z < 1 / 2) : False := by
  rcases (mem_eqTriHalf_iff_heights z).mp hz with ⟨h0, h1, h2⟩
  fin_cases s1 <;> fin_cases s2 <;> try exact absurd rfl hne
  · have := dist_sq_triV1_eq_heights L z
    change sideHeight L 0 z < 1 / 2 at hs1; change sideHeight L 1 z < 1 / 2 at hs2; nlinarith
  · have := dist_sq_triV0_eq_heights L z
    change sideHeight L 0 z < 1 / 2 at hs1; change sideHeight L 2 z < 1 / 2 at hs2; nlinarith
  · have := dist_sq_triV1_eq_heights L z
    change sideHeight L 1 z < 1 / 2 at hs1; change sideHeight L 0 z < 1 / 2 at hs2; nlinarith
  · have := dist_sq_triV2_eq_heights L z
    change sideHeight L 1 z < 1 / 2 at hs1; change sideHeight L 2 z < 1 / 2 at hs2; nlinarith
  · have := dist_sq_triV0_eq_heights L z
    change sideHeight L 2 z < 1 / 2 at hs1; change sideHeight L 0 z < 1 / 2 at hs2; nlinarith
  · have := dist_sq_triV2_eq_heights L z
    change sideHeight L 2 z < 1 / 2 at hs1; change sideHeight L 1 z < 1 / 2 at hs2; nlinarith
def reflectY (z : P2) : P2 := !₂[z 0, -z 1]
lemma reflectY_mem_rhombus {L : ℝ} {z : P2} (hz : z ∈ eqTriHalf L) :
    z ∈ rhombusHalf L ∧ reflectY z ∈ rhombusHalf L := by
  rcases hz with ⟨h0, h2, h1⟩
  refine ⟨⟨h2, by linarith, h1, by linarith⟩, ?_⟩
  simp only [rhombusHalf, Set.mem_ofPred_eq, reflectY, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, h2, by linarith, h1⟩
lemma dist_reflectY_ge_of_nonneg {u v : P2} (hu : 0 ≤ u 1) (hv : 0 ≤ v 1) :
    dist u v ≤ dist u (reflectY v) := by
  have hsq : dist u v ^ 2 ≤ dist u (reflectY v) ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]; simp only [reflectY, vec2_zero, vec2_one]; nlinarith
  exact (abs_le_of_sq_le_sq' hsq dist_nonneg).2
lemma dist_self_reflectY {z : P2} (hz : 0 ≤ z 1) : dist z (reflectY z) = 2 * z 1 := by
  have hsq : dist z (reflectY z) ^ 2 = (2 * z 1) ^ 2 := by
    rw [dist_sq_eq]; simp only [reflectY, vec2_zero, vec2_one]; ring
  exact (sq_eq_sq₀ dist_nonneg (by linarith)).mp hsq
theorem single_reflection_bound {N : ℕ} (hN : 2 ≤ N) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : Fin N → P2) (hp_mem : ∀ i, p i ∈ eqTriHalf ℓ)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) :
    let S0 := Finset.univ.filter (fun i : Fin N => (p i) 1 < 1 / 2)
    ((2 * N - S0.card : ℕ) : ℝ) ≤ ℓ ^ 2 + 2 * ℓ + 1 := by
  intro S0
  let Sfar := Finset.univ.filter (fun i : Fin N => ¬ (p i) 1 < 1 / 2)
  have hcard_far : Sfar.card = N - S0.card := by
    have hdisj : Disjoint S0 Sfar := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : S0 ∪ Sfar = Finset.univ := by
      ext i; simp only [S0, Sfar, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  let M := N + Sfar.card
  have hM_eq : M = 2 * N - S0.card := by
    have hle : S0.card ≤ N := by
      calc S0.card ≤ Finset.univ.card := Finset.card_le_univ _
        _ = N := Fintype.card_fin N
    dsimp [M]; omega
  let e : (Fin N ⊕ Sfar) ≃ Fin M :=
    (Equiv.sumCongr (Equiv.refl (Fin N)) (Fintype.equivFinOfCardEq (Fintype.card_coe Sfar))).trans
      finSumFinEquiv
  let q : Fin M → P2 := fun idx =>
    match e.symm idx with
    | Sum.inl i => p i
    | Sum.inr j => reflectY (p j.1)
  have hq_mem : ∀ idx, q idx ∈ rhombusHalf ℓ := by
    intro idx; dsimp [q]
    cases h : e.symm idx with
    | inl i => exact (reflectY_mem_rhombus (hp_mem i)).1
    | inr j => exact (reflectY_mem_rhombus (hp_mem j.1)).2
  have hq_sep : ∀ idx1 idx2, idx1 ≠ idx2 → 1 ≤ dist (q idx1) (q idx2) := by
    intro idx1 idx2 hne
    have hne' : e.symm idx1 ≠ e.symm idx2 := e.symm.injective.ne hne
    dsimp [q]
    cases h1 : e.symm idx1 with
    | inl i1 =>
      cases h2 : e.symm idx2 with
      | inl i2 =>
        rw [h1, h2] at hne'
        exact hp_sep i1 i2 (fun h => hne' (congrArg Sum.inl h))
      | inr j2 =>
        by_cases hij : i1 = j2.1
        · rw [hij]
          have hge : 1 / 2 ≤ (p j2.1) 1 := not_lt.mp (Finset.mem_filter.mp j2.2).2
          rw [dist_self_reflectY (hp_mem j2.1).1]; linarith
        · exact le_trans (hp_sep i1 j2.1 hij) (dist_reflectY_ge_of_nonneg (hp_mem i1).1 (hp_mem j2.1).1)
    | inr j1 =>
      cases h2 : e.symm idx2 with
      | inl i2 =>
        rw [dist_comm]
        by_cases hij : i2 = j1.1
        · rw [hij]
          have hge : 1 / 2 ≤ (p j1.1) 1 := not_lt.mp (Finset.mem_filter.mp j1.2).2
          rw [dist_self_reflectY (hp_mem j1.1).1]; linarith
        · exact le_trans (hp_sep i2 j1.1 hij) (dist_reflectY_ge_of_nonneg (hp_mem i2).1 (hp_mem j1.1).1)
      | inr j2 =>
        rw [h1, h2] at hne'
        have hij : j1.1 ≠ j2.1 := fun h => hne' (congrArg Sum.inr (Subtype.ext h))
        have hdist_eq : dist (reflectY (p j1.1)) (reflectY (p j2.1)) = dist (p j1.1) (p j2.1) := by
          have hsq : dist (reflectY (p j1.1)) (reflectY (p j2.1)) ^ 2 = dist (p j1.1) (p j2.1) ^ 2 := by
            rw [dist_sq_eq, dist_sq_eq]; simp only [reflectY, vec2_zero, vec2_one]; ring
          exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
        rw [hdist_eq]; exact hp_sep j1.1 j2.1 hij
  by_cases hM3 : 3 ≤ M
  · rw [← hM_eq]
    exact oler_rhombus hM3 hℓ q hq_mem hq_sep
  · rw [← hM_eq]
    have hM2 : M ≤ 2 := by omega
    have h1 : (M : ℝ) ≤ 2 := by exact_mod_cast hM2
    have hℓ_ge1 : 1 ≤ ℓ := by
      have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by intro h; simp at h
      have := hp_sep ⟨0, by omega⟩ ⟨1, by omega⟩ h01
      have := dist_le_of_mem_eqTriHalf hℓ.le (hp_mem ⟨0, by omega⟩) (hp_mem ⟨1, by omega⟩)
      linarith
    nlinarith
noncomputable def hexMap (s : Fin 6) (z : P2) : P2 :=
  let s3 := Real.sqrt 3
  match s with
  | 0 => z
  | 1 => !₂[(-z 0 + s3 * z 1) / 2, (s3 * z 0 + z 1) / 2]
  | 2 => !₂[(-z 0 - s3 * z 1) / 2, (s3 * z 0 - z 1) / 2]
  | 3 => !₂[(-z 0 - s3 * z 1) / 2, (-s3 * z 0 + z 1) / 2]
  | 4 => !₂[(-z 0 + s3 * z 1) / 2, (-s3 * z 0 - z 1) / 2]
  | 5 => !₂[z 0, -z 1]
lemma hexMap_mem_hexagon {L : ℝ} (s : Fin 6) {z : P2} (hz : z ∈ eqTriHalf L) :
    hexMap s z ∈ hexagonHalf L := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases hz with ⟨h0, h2, h1⟩
  fin_cases s <;>
  · simp only [hexagonHalf, Set.mem_ofPred_eq, hexMap, Matrix.cons_val_zero, Matrix.cons_val_one, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (ring_nf at h1 ⊢; (try simp only [hs3]); linarith)
lemma dist_hexMap_self (s : Fin 6) (u v : P2) :
    dist (hexMap s u) (hexMap s v) = dist u v := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : dist (hexMap s u) (hexMap s v) ^ 2 = dist u v ^ 2 := by
    fin_cases s <;>
    · rw [dist_sq_eq, dist_sq_eq]
      simp only [hexMap, vec2_zero, vec2_one]
      try (ring_nf; try simp only [hs3]; try ring)
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
private def hexInv (s : Fin 6) : Fin 6 :=
  match s with
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 5
private def hexMul (s1 s2 : Fin 6) : Fin 6 :=
  if s1.1 % 2 = 0 then ⟨(s1.1 + s2.1) % 6, Nat.mod_lt _ (by omega)⟩
  else ⟨(s1.1 + 6 - s2.1) % 6, Nat.mod_lt _ (by omega)⟩
private lemma hexMap_mul (s1 s2 : Fin 6) (z : P2) :
    hexMap s1 (hexMap s2 z) = hexMap (hexMul s1 s2) z := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases s1 <;> fin_cases s2 <;>
  · apply p2_ext <;>
    · simp only [hexMul, hexMap, vec2_zero, vec2_one]
      norm_num
      try (ring_nf; try simp only [hs3]; try ring)
private lemma hexMap_inv (s : Fin 6) (z : P2) : hexMap (hexInv s) (hexMap s z) = z := by
  rw [hexMap_mul]
  fin_cases s <;> rfl
private lemma dist_hexMap_zero_ge {L : ℝ} (s : Fin 6) {u v : P2}
    (hu : u ∈ eqTriHalf L) (hv : v ∈ eqTriHalf L) :
    dist u v ≤ dist u (hexMap s v) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases hu with ⟨hu0, hu2, _⟩
  rcases hv with ⟨hv0, hv2, _⟩
  have hsq : dist u v ^ 2 ≤ dist u (hexMap s v) ^ 2 := by
    have hnorm : normSq2 (hexMap s v) = normSq2 v := by
      have := dist_hexMap_self s v 0
      have h0 : hexMap s 0 = 0 := by fin_cases s <;> apply p2_ext <;> simp [hexMap]
      rw [h0] at this
      have hsq' : dist (hexMap s v) 0 ^ 2 = dist v 0 ^ 2 := by rw [this]
      rw [dist_sq_eq, dist_sq_eq] at hsq'
      simpa [normSq2] using hsq'
    have hdiff : dist u (hexMap s v) ^ 2 - dist u v ^ 2 = 2 * (dot2 u v - dot2 u (hexMap s v)) := by
      rw [dist_sq_eq, dist_sq_eq]; simp only [normSq2, dot2] at hnorm ⊢; linarith
    suffices hdot : 0 ≤ dot2 u v - dot2 u (hexMap s v) by linarith
    set a := Real.sqrt 3 * u 0 - u 1
    set b := u 1
    set c := Real.sqrt 3 * v 0 - v 1
    set d := v 1
    have hu0_eq : u 0 = (a + b) / Real.sqrt 3 := by dsimp [a, b]; field_simp [hs3_pos.ne']; ring
    have hv0_eq : v 0 = (c + d) / Real.sqrt 3 := by dsimp [c, d]; field_simp [hs3_pos.ne']; ring
    have hu1_eq : u 1 = b := rfl
    have hv1_eq : v 1 = d := rfl
    have ha : 0 ≤ a := hu2; have hb : 0 ≤ b := hu0; have hc : 0 ≤ c := hv2; have hd : 0 ≤ d := hv0
    fin_cases s <;>
    · simp only [dot2, hexMap, vec2_zero, vec2_one]
      rw [hu0_eq, hv0_eq, hu1_eq, hv1_eq]
      field_simp [hs3_pos.ne']
      ring_nf; try simp only [hs3]
      nlinarith [mul_nonneg ha hc, mul_nonneg ha hd, mul_nonneg hb hc, mul_nonneg hb hd]
  exact (abs_le_of_sq_le_sq' hsq dist_nonneg).2
lemma dist_hexMap_ge {L : ℝ} (s1 s2 : Fin 6) {u v : P2}
    (hu : u ∈ eqTriHalf L) (hv : v ∈ eqTriHalf L) :
    dist u v ≤ dist (hexMap s1 u) (hexMap s2 v) := by
  rw [← dist_hexMap_self (hexInv s1) (hexMap s1 u) (hexMap s2 v), hexMap_inv, hexMap_mul]
  exact dist_hexMap_zero_ge (hexMul (hexInv s1) s2) hu hv
private lemma dist_hexMap_self_sq_ge_one {z : P2} {s : Fin 6} (hs : s ≠ 0)
    (hrad : 1 ≤ normSq2 z) (hh0 : 1 / 2 ≤ z 1) (hh2 : 1 / 2 ≤ (Real.sqrt 3 * z 0 - z 1) / 2) :
    1 ≤ dist z (hexMap s z) ^ 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [normSq2] at hrad
  fin_cases s
  · exact absurd rfl hs
  ·
    rw [dist_sq_eq]; simp only [hexMap, vec2_zero, vec2_one]
    ring_nf; simp only [hs3]; nlinarith
  ·
    rw [dist_sq_eq]; simp only [hexMap, vec2_zero, vec2_one]
    ring_nf; simp only [hs3]; linarith
  ·
    rw [dist_sq_eq]; simp only [hexMap, vec2_zero, vec2_one]
    ring_nf; simp only [hs3]; nlinarith
  ·
    rw [dist_sq_eq]; simp only [hexMap, vec2_zero, vec2_one]
    ring_nf; simp only [hs3]; linarith
  ·
    rw [dist_sq_eq]; simp only [hexMap, vec2_zero, vec2_one]
    ring_nf; nlinarith
theorem sixfold_reflection_bound {N : ℕ} (_hN : 3 ≤ N) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (p : Fin N → P2) (hp_mem : ∀ i, p i ∈ eqTriHalf ℓ)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hV0 : ∃ i0, p i0 = triV0) :
    let S0 := Finset.univ.filter (fun i : Fin N => sideHeight ℓ 0 (p i) < 1 / 2)
    let S2 := Finset.univ.filter (fun i : Fin N => sideHeight ℓ 2 (p i) < 1 / 2)
    (6 * (N : ℝ) - 3 * ((S0.card : ℝ) + (S2.card : ℝ)) + 1) ≤ 3 * ℓ ^ 2 + 3 * ℓ + 1 := by
  intro S0 S2
  rcases hV0 with ⟨i0, hi0⟩
  have hi0_S0 : i0 ∈ S0 := by simp [S0, sideHeight, hi0, triV0]
  have hi0_S2 : i0 ∈ S2 := by simp [S2, sideHeight, hi0, triV0]
  have hS0_inter_S2 : S0 ∩ S2 = {i0} := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_singleton, S0, S2, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h0, h2⟩
      by_contra hne
      have hd := hp_sep i i0 hne
      rw [hi0] at hd
      have hsq := dist_sq_triV0_eq_heights ℓ (p i)
      rcases (mem_eqTriHalf_iff_heights (p i)).mp (hp_mem i) with ⟨ha, _, hc⟩
      nlinarith
    · rintro rfl; exact ⟨by simp [sideHeight, hi0, triV0], by simp [sideHeight, hi0, triV0]⟩
  let Swall := (S0 ∪ S2).erase i0
  let Sint := Finset.univ \ (S0 ∪ S2)
  have hcard_union : (S0 ∪ S2).card = S0.card + S2.card - 1 := by
    have := Finset.card_union_add_card_inter S0 S2
    rw [hS0_inter_S2, Finset.card_singleton] at this
    omega
  have hi0_union : i0 ∈ S0 ∪ S2 := Finset.mem_union_left _ hi0_S0
  have hcard_wall : Swall.card = S0.card + S2.card - 2 := by
    rw [Finset.card_erase_of_mem hi0_union, hcard_union]; omega
  have hcard_int : Sint.card = N - (S0.card + S2.card - 1) := by
    have hsub : S0 ∪ S2 ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, hcard_union]
  let T := (Unit ⊕ (Fin 3 × Swall)) ⊕ (Fin 6 × Sint)
  set M := Fintype.card T
  have hM_real : (M : ℝ) = 6 * (N : ℝ) - 3 * ((S0.card : ℝ) + (S2.card : ℝ)) + 1 := by
    have hcard_le : S0.card + S2.card - 1 ≤ N := by
      rw [← hcard_union]
      calc (S0 ∪ S2).card ≤ Finset.univ.card := Finset.card_le_univ _
        _ = N := Fintype.card_fin N
    have hS0_pos : 1 ≤ S0.card := Finset.card_pos.mpr ⟨i0, hi0_S0⟩
    have hS2_pos : 1 ≤ S2.card := Finset.card_pos.mpr ⟨i0, hi0_S2⟩
    have hM_nat : M = 1 + 3 * Swall.card + 6 * Sint.card := by
      dsimp [M, T]; simp [Fintype.card_sum, Fintype.card_prod]
    rw [hM_nat, hcard_wall, hcard_int]
    have h1 : (S0.card + S2.card - 2 : ℕ) + 2 = S0.card + S2.card := by omega
    have h2 : (S0.card + S2.card - 1 : ℕ) + 1 = S0.card + S2.card := by omega
    have h3 : (N - (S0.card + S2.card - 1) : ℕ) + (S0.card + S2.card - 1) = N := by omega
    have hcast1 : ((S0.card + S2.card - 2 : ℕ) : ℝ) = (S0.card : ℝ) + (S2.card : ℝ) - 2 := by
      have : ((S0.card + S2.card - 2 : ℕ) : ℝ) + 2 = (S0.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast h1
      linarith
    have hcast2 : ((N - (S0.card + S2.card - 1) : ℕ) : ℝ) = (N : ℝ) - ((S0.card : ℝ) + (S2.card : ℝ) - 1) := by
      have : ((N - (S0.card + S2.card - 1) : ℕ) : ℝ) + ((S0.card + S2.card - 1 : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast h3
      have h' : ((S0.card + S2.card - 1 : ℕ) : ℝ) + 1 = (S0.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast h2
      linarith
    push_cast
    rw [hcast1, hcast2]
    ring
  let e : T ≃ Fin M := Fintype.equivFin T
  let sectorOf : T → Fin 6
    | Sum.inl (Sum.inl ()) => 0
    | Sum.inl (Sum.inr (k, _)) => ⟨2 * k.1, by omega⟩
    | Sum.inr (s, _) => s
  let siteOf : T → Fin N
    | Sum.inl (Sum.inl ()) => i0
    | Sum.inl (Sum.inr (_, j)) => j.1
    | Sum.inr (_, j) => j.1
  let q : Fin M → P2 := fun idx => hexMap (sectorOf (e.symm idx)) (p (siteOf (e.symm idx)))
  have hq_mem : ∀ idx, q idx ∈ hexagonHalf ℓ := fun idx =>
    hexMap_mem_hexagon _ (hp_mem _)
  have hq_sep : ∀ idx1 idx2, idx1 ≠ idx2 → 1 ≤ dist (q idx1) (q idx2) := by
    intro idx1 idx2 hne
    have htne : e.symm idx1 ≠ e.symm idx2 := e.symm.injective.ne hne
    dsimp only [q]
    generalize e.symm idx1 = t1 at htne ⊢
    generalize e.symm idx2 = t2 at htne ⊢
    by_cases hsame : siteOf t1 = siteOf t2
    ·
      have hsne : sectorOf t1 ≠ sectorOf t2 := by
        intro heq
        apply htne
        rcases t1 with (⟨⟩ | ⟨k1, j1⟩) | ⟨s1, j1⟩ <;> rcases t2 with (⟨⟩ | ⟨k2, j2⟩) | ⟨s2, j2⟩ <;>
          dsimp only [siteOf, sectorOf] at hsame heq
        · rfl
        · exact absurd hsame.symm (Finset.mem_erase.mp j2.2).1
        · exact absurd (hsame ▸ hi0_union) (Finset.mem_sdiff.mp j2.2).2
        · exact absurd hsame (Finset.mem_erase.mp j1.2).1
        · have hk : k1 = k2 := Fin.ext (by have := congrArg Fin.val heq; simp only at this; omega)
          rw [hk, Subtype.ext hsame]
        · exact absurd (hsame ▸ (Finset.mem_erase.mp j1.2).2) (Finset.mem_sdiff.mp j2.2).2
        · exact absurd (hsame.symm ▸ hi0_union) (Finset.mem_sdiff.mp j1.2).2
        · exact absurd (hsame.symm ▸ (Finset.mem_erase.mp j2.2).2) (Finset.mem_sdiff.mp j1.2).2
        · rw [heq, Subtype.ext hsame]
      have hi_ne0 : siteOf t1 ≠ i0 := by
        intro heq
        apply hsne
        rcases t1 with (⟨⟩ | ⟨k1, j1⟩) | ⟨s1, j1⟩ <;> rcases t2 with (⟨⟩ | ⟨k2, j2⟩) | ⟨s2, j2⟩ <;>
          dsimp only [siteOf] at hsame heq
        · rfl
        · exact absurd (hsame.symm.trans heq) (Finset.mem_erase.mp j2.2).1
        · exact absurd ((hsame.symm.trans heq) ▸ hi0_union) (Finset.mem_sdiff.mp j2.2).2
        · exact absurd heq (Finset.mem_erase.mp j1.2).1
        · exact absurd heq (Finset.mem_erase.mp j1.2).1
        · exact absurd heq (Finset.mem_erase.mp j1.2).1
        · exact absurd (heq ▸ hi0_union) (Finset.mem_sdiff.mp j1.2).2
        · exact absurd (heq ▸ hi0_union) (Finset.mem_sdiff.mp j1.2).2
        · exact absurd (heq ▸ hi0_union) (Finset.mem_sdiff.mp j1.2).2
      have hrad : 1 ≤ dist (p (siteOf t1)) triV0 := by rw [← hi0]; exact hp_sep (siteOf t1) i0 hi_ne0
      have hrad_sq : 1 ≤ normSq2 (p (siteOf t1)) := by
        have h1 : 1 ≤ dist (p (siteOf t1)) triV0 ^ 2 := by nlinarith
        simpa [dist_sq_eq, normSq2, triV0] using h1
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [← hsame]
      have hsq : 1 ≤ dist (hexMap (sectorOf t1) (p (siteOf t1))) (hexMap (sectorOf t2) (p (siteOf t1))) ^ 2 := by
        rw [← dist_hexMap_self (hexInv (sectorOf t1)), hexMap_inv, hexMap_mul]
        by_cases heven : ((sectorOf t1).1 % 2 = 0 ∧ (sectorOf t2).1 % 2 = 0)
        · have hdec : ∀ s1 s2 : Fin 6, s1.1 % 2 = 0 → s2.1 % 2 = 0 → s1 ≠ s2 →
              hexMul (hexInv s1) s2 = 2 ∨ hexMul (hexInv s1) s2 = 4 := by decide
          have hs' := hdec (sectorOf t1) (sectorOf t2) heven.1 heven.2 hsne
          rcases hs' with h2 | h4
          · rw [h2, dist_sq_eq]; simp only [hexMap, vec2_zero, vec2_one]
            simp only [normSq2] at hrad_sq; ring_nf; simp only [hs3]; linarith
          · rw [h4, dist_sq_eq]; simp only [hexMap, vec2_zero, vec2_one]
            simp only [normSq2] at hrad_sq; ring_nf; simp only [hs3]; linarith
        · have hi_int : siteOf t1 ∈ Sint := by
            rcases t1 with (⟨⟩ | ⟨k1, j1⟩) | ⟨s1, j1⟩
            · exact absurd rfl hi_ne0
            · rcases t2 with (⟨⟩ | ⟨k2, j2⟩) | ⟨s2, j2⟩
              · exact absurd hsame hi_ne0
              · exfalso; apply heven; dsimp only [sectorOf]; omega
              · change j1.1 ∈ Sint; dsimp only [siteOf] at hsame; rw [hsame]; exact j2.2
            · exact j1.2
          have hnot_u : siteOf t1 ∉ S0 ∪ S2 := (Finset.mem_sdiff.mp hi_int).2
          have hh0 : 1 / 2 ≤ sideHeight ℓ 0 (p (siteOf t1)) := by
            by_contra hlt; push Not at hlt
            exact hnot_u (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
          have hh2 : 1 / 2 ≤ sideHeight ℓ 2 (p (siteOf t1)) := by
            by_contra hlt; push Not at hlt
            exact hnot_u (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
          simp only [sideHeight] at hh0 hh2
          have hdec2 : ∀ s1 s2 : Fin 6, s1 ≠ s2 → hexMul (hexInv s1) s2 ≠ 0 := by decide
          exact dist_hexMap_self_sq_ge_one (hdec2 (sectorOf t1) (sectorOf t2) hsne) hrad_sq hh0 hh2
      nlinarith [dist_nonneg (x := hexMap (sectorOf t1) (p (siteOf t1))) (y := hexMap (sectorOf t2) (p (siteOf t1)))]
    · exact le_trans (hp_sep (siteOf t1) (siteOf t2) hsame)
        (dist_hexMap_ge _ _ (hp_mem _) (hp_mem _))
  by_cases hM3 : 3 ≤ M
  · rw [← hM_real]
    exact oler_hexagon hM3 (by linarith) q hq_mem hq_sep
  · rw [← hM_real]
    have hM2 : (M : ℝ) ≤ 2 := by exact_mod_cast (show M ≤ 2 by omega)
    nlinarith
lemma side_count_le_succ {k : ℕ} {ℓ E H_i : ℝ} {C_i : ℕ}
    (hℓ_lt : ℓ < (k : ℝ)) (hE_lt : E < 2)
    (hH_bound : 2 * (Real.sqrt 3 - 1) * H_i ≤ E)
    (hsum_d : (C_i : ℝ) - 1 ≤ ℓ + 2 * (2 - Real.sqrt 3) * H_i) :
    C_i ≤ k + 1 := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt : (17 : ℝ) / 10 < Real.sqrt 3 := by
    have : ((17 : ℝ) / 10) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hs3_sq]; norm_num
    exact (abs_lt_of_sq_lt_sq' this hs3_pos.le).2
  have hratio : 2 * (2 - Real.sqrt 3) * H_i < 1 := by
    have h1 : (2 - Real.sqrt 3) * (2 * (Real.sqrt 3 - 1) * H_i) ≤ (2 - Real.sqrt 3) * E :=
      mul_le_mul_of_nonneg_left hH_bound (by nlinarith)
    have h2 : (2 - Real.sqrt 3) * E < (2 - Real.sqrt 3) * 2 :=
      mul_lt_mul_of_pos_left hE_lt (by nlinarith)
    have h3 : 2 * (2 - Real.sqrt 3) < Real.sqrt 3 - 1 := by nlinarith
    have hs3_1 : 0 < Real.sqrt 3 - 1 := by linarith
    have h4 : (Real.sqrt 3 - 1) * (2 * (2 - Real.sqrt 3) * H_i) < (Real.sqrt 3 - 1) * 1 := by linarith
    exact lt_of_mul_lt_mul_left h4 hs3_1.le
  have hlt : (C_i : ℝ) < (k : ℝ) + 2 := by linarith
  have hlt_nat : C_i < k + 2 := by exact_mod_cast hlt
  omega
lemma counts_arithmetic {k C0 C1 C2 : ℕ} {ℓ E : ℝ}
    (hk3 : 3 ≤ k) (hδ_pos : 0 < (k : ℝ) - ℓ) (hδ_lt : (k : ℝ) - ℓ < 1 / 4)
    (hE_eq : E = 2 - (2 * (k : ℝ) + 3) * ((k : ℝ) - ℓ) + ((k : ℝ) - ℓ) ^ 2)
    (hu0 : C0 ≤ k + 1) (hu1 : C1 ≤ k + 1) (hu2 : C2 ≤ k + 1)
    (hl0 : ℓ + 1 - E ≤ (C0 : ℝ)) (hl1 : ℓ + 1 - E ≤ (C1 : ℝ)) (hl2 : ℓ + 1 - E ≤ (C2 : ℝ))
    (hp01 : 2 * ℓ + 2 - E ≤ (C0 : ℝ) + (C1 : ℝ))
    (hp12 : 2 * ℓ + 2 - E ≤ (C1 : ℝ) + (C2 : ℝ))
    (hp20 : 2 * ℓ + 2 - E ≤ (C2 : ℝ) + (C0 : ℝ)) :
    (C0 = k ∨ C0 = k + 1) ∧ (C1 = k ∨ C1 = k + 1) ∧ (C2 = k ∨ C2 = k + 1) ∧
    (C0 = k → C1 = k + 1 ∧ C2 = k + 1) ∧
    (C1 = k → C0 = k + 1 ∧ C2 = k + 1) ∧
    (C2 = k → C0 = k + 1 ∧ C1 = k + 1) := by
  set δ := (k : ℝ) - ℓ
  have hkr : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hE2δ : E + 2 * δ < 2 := by
    have : E + 2 * δ = 2 - δ * (2 * (k : ℝ) + 1 - δ) := by rw [hE_eq]; ring
    nlinarith
  have hgt0 : (k : ℝ) - 1 < (C0 : ℝ) := by linarith
  have hgt1 : (k : ℝ) - 1 < (C1 : ℝ) := by linarith
  have hgt2 : (k : ℝ) - 1 < (C2 : ℝ) := by linarith
  have hge0 : k ≤ C0 := by
    have : (k : ℝ) < (C0 : ℝ) + 1 := by linarith
    have : k < C0 + 1 := by exact_mod_cast this
    omega
  have hge1 : k ≤ C1 := by
    have : (k : ℝ) < (C1 : ℝ) + 1 := by linarith
    have : k < C1 + 1 := by exact_mod_cast this
    omega
  have hge2 : k ≤ C2 := by
    have : (k : ℝ) < (C2 : ℝ) + 1 := by linarith
    have : k < C2 + 1 := by exact_mod_cast this
    omega
  have hsum01 : 2 * k < C0 + C1 := by
    have : 2 * (k : ℝ) < (C0 : ℝ) + (C1 : ℝ) := by linarith
    exact_mod_cast this
  have hsum12 : 2 * k < C1 + C2 := by
    have : 2 * (k : ℝ) < (C1 : ℝ) + (C2 : ℝ) := by linarith
    exact_mod_cast this
  have hsum20 : 2 * k < C2 + C0 := by
    have : 2 * (k : ℝ) < (C2 : ℝ) + (C0 : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
lemma rhombus_reflection_surplus {k : ℕ} (hk3 : 3 ≤ k) {ℓ : ℝ}
    (hδ_pos : 0 < (k : ℝ) - ℓ) (hδ_lt : (k : ℝ) - ℓ < 1 / 4) :
    let N := triNum k - 1
    let N' := 2 * N - k
    let E := ℓ ^ 2 + 3 * ℓ + 2 - 2 * (N : ℝ)
    let E0 := 2 * (ℓ ^ 2 + 2 * ℓ + 1) - 2 * (N' : ℝ)
    N' = (k + 1) ^ 2 - 1 ∧
    E0 = 2 * (E - 1 + ((k : ℝ) - ℓ)) ∧
    E0 < 2 := by
  dsimp only
  have h2T := two_mul_triNum k
  have hT_ge : k + 1 ≤ triNum k := by nlinarith
  have hN'_eq : 2 * (triNum k - 1) - k = (k + 1) ^ 2 - 1 := by
    have hsq : (k + 1) ^ 2 = k * k + 2 * k + 1 := by ring
    have h2T' : 2 * triNum k = k * k + 3 * k + 2 := by nlinarith
    omega
  have hkr : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  set δ := (k : ℝ) - ℓ
  have h2N : (2 : ℝ) * ((triNum k - 1 : ℕ) : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 2) - 2 := by
    have hpos : 1 ≤ triNum k := by omega
    have hcast : ((triNum k - 1 : ℕ) : ℝ) = (triNum k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hpos
    have h2 : (2 : ℝ) * (triNum k : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 2) := by exact_mod_cast h2T
    linarith
  have h2N' : (2 : ℝ) * ((2 * (triNum k - 1) - k : ℕ) : ℝ) = 2 * (((k : ℝ) + 1) ^ 2 - 1) := by
    rw [hN'_eq]
    have hpos : 1 ≤ (k + 1) ^ 2 := by nlinarith
    rw [Nat.cast_sub hpos]; push_cast; ring
  have hE0_eq : 2 * (ℓ ^ 2 + 2 * ℓ + 1) - 2 * ((2 * (triNum k - 1) - k : ℕ) : ℝ) =
      2 * ((ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((triNum k - 1 : ℕ) : ℝ)) - 1 + δ) := by
    rw [h2N, h2N']; dsimp [δ]; ring
  have hE0_lt : 2 * (ℓ ^ 2 + 2 * ℓ + 1) - 2 * ((2 * (triNum k - 1) - k : ℕ) : ℝ) < 2 := by
    rw [hE0_eq]
    have hE_eq : ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((triNum k - 1 : ℕ) : ℝ) =
        2 - (2 * (k : ℝ) + 3) * δ + δ ^ 2 := by rw [h2N]; dsimp [δ]; ring
    rw [hE_eq]
    nlinarith
  exact ⟨hN'_eq, hE0_eq, hE0_lt⟩
lemma reflected_point_far_from_upper_sides {L : ℝ} {z : P2} (hz : z ∈ eqTriHalf L)
    (hy : 1 / 2 ≤ z 1) :
    1 / 2 ≤ sideHeight L 1 (reflectY z) ∧ 1 / 2 ≤ sideHeight L 2 (reflectY z) := by
  rcases hz with ⟨_, h2, h1⟩
  simp only [sideHeight, reflectY, vec2_zero, vec2_one]
  constructor <;> linarith
end ErdosOler.M2
end
section
namespace ErdosOler.M2
open scoped BigOperators
lemma link_length_lt_sqrt3 {E_b δ d_excess : ℝ}
    (hEb : E_b < 2) (hδ : 0 < δ)
    (hsum : d_excess ≤ ((2 - Real.sqrt 3) / (Real.sqrt 3 - 1)) * E_b - δ) :
    d_excess < Real.sqrt 3 - 1 := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt : (17 : ℝ) / 10 < Real.sqrt 3 := by
    have : ((17 : ℝ) / 10) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hs3_sq]; norm_num
    exact (abs_lt_of_sq_lt_sq' this hs3_pos.le).2
  have hden : 0 < Real.sqrt 3 - 1 := by linarith
  have hnum : 0 < 2 - Real.sqrt 3 := by nlinarith
  have hratio : ((2 - Real.sqrt 3) / (Real.sqrt 3 - 1)) * 2 = Real.sqrt 3 - 1 := by
    field_simp [hden.ne']; linear_combination -hs3_sq
  have h1 : ((2 - Real.sqrt 3) / (Real.sqrt 3 - 1)) * E_b <
      ((2 - Real.sqrt 3) / (Real.sqrt 3 - 1)) * 2 :=
    mul_lt_mul_of_pos_left hEb (div_pos hnum hden)
  linarith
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
namespace ErdosOler.M2
open scoped BigOperators
open ErdosOler.M4
theorem packs_counterexample_reduction
    {k_H3 : ℕ} (hk3 : 3 ≤ k_H3) {a : ℝ} (ha : 0 ≤ a)
    (hpack : OMA.S_wp_erdos_oler_conjecture.Packs (k_H3 * (k_H3 + 1) / 2 - 1) a)
    (ha_lt : a < 2 * ((k_H3 : ℝ) - 1) + 2 * Real.sqrt 3) :
    let k : ℕ := k_H3 - 1
    let ℓ : ℝ := (a - 2 * Real.sqrt 3) / 2
    3 ≤ k ∧ 0 < ℓ ∧ 0 < (k : ℝ) - ℓ ∧ (k : ℝ) - ℓ < 1 / 4 ∧
    0 ≤ ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((triNum k - 1 : ℕ) : ℝ) ∧
    ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((triNum k - 1 : ℕ) : ℝ) < 2 ∧
    ∃ p : Fin (triNum k - 1) → P2,
      (∀ i, p i ∈ eqTriHalf ℓ) ∧
      (∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) := by
  intro k ℓ
  have htri_eq : triNum k = k_H3 * (k_H3 + 1) / 2 := by
    dsimp [triNum, k]
    have h1 : k_H3 - 1 + 1 = k_H3 := by omega
    have h2 : k_H3 - 1 + 2 = k_H3 + 1 := by omega
    rw [h1, h2]
  have hpack' : OMA.S_wp_erdos_oler_conjecture.Packs (triNum k - 1) a := by
    rwa [htri_eq]
  have hN_ge2 : 2 ≤ triNum k - 1 := by
    have : 6 ≤ triNum k := by
      rw [htri_eq]
      have : 3 * 4 ≤ k_H3 * (k_H3 + 1) := Nat.mul_le_mul hk3 (by omega)
      omega
    omega
  obtain ⟨_, p, hp_mem, hp_sep⟩ := packs_shrink hN_ge2 ha hpack'
  have hℓ_lt_k : ℓ < (k : ℝ) := by
    dsimp [ℓ, k]
    have hcast : ((k_H3 - 1 : ℕ) : ℝ) = (k_H3 : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ k_H3 by omega), Nat.cast_one]
    rw [hcast]
    linarith
  have hparams := counterexample_params (show 1 ≤ k by omega) hℓ_lt_k p hp_mem hp_sep
  refine ⟨hparams.1, hparams.2.1, hparams.2.2.1, hparams.2.2.2.1,
    hparams.2.2.2.2.1, hparams.2.2.2.2.2.1, p, hp_mem, hp_sep⟩
end ErdosOler.M2
end
section
namespace ErdosOler.Close1
open ErdosOler.M2
theorem occupied_counterexample {k : ℕ} (hk3 : 3 ≤ k) {ℓ : ℝ}
    (hδ_pos : 0 < (k : ℝ) - ℓ) (hδ_lt : (k : ℝ) - ℓ < 1 / 4)
    (p : Fin (triNum k - 1) → P2)
    (hp_mem : ∀ i, p i ∈ eqTriHalf ℓ)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hE_lt : ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((triNum k - 1 : ℕ) : ℝ) < 2) :
    ∃ (p' : Fin (triNum k - 1) → P2) (i0 i1 i2 : Fin (triNum k - 1)),
      (∀ i, p' i ∈ eqTriHalf ℓ) ∧
      (∀ i j, i ≠ j → 1 ≤ dist (p' i) (p' j)) ∧
      p' i0 = triV0 ∧ p' i1 = triV1 ℓ ∧ p' i2 = triV2 ℓ ∧
      i0 ≠ i1 ∧ i1 ≠ i2 ∧ i2 ≠ i0 := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hN2 : 2 ≤ triNum k - 1 := by
    have h2T := two_mul_triNum k
    have : 10 ≤ triNum k := by nlinarith
    omega
  obtain ⟨p', hp'_mem, hp'_sep, ⟨i0, hi0⟩, ⟨i1, hi1⟩, ⟨i2, hi2⟩⟩ :=
    davis_occupy_corners hN2 hℓ1 p hp_mem hp_sep hE_lt
  have h01 : i0 ≠ i1 := by
    intro h; subst h; rw [hi0] at hi1
    have := congrArg (fun z : P2 => z 0) hi1
    simp [triV0, triV1] at this; linarith
  have h12 : i1 ≠ i2 := by
    intro h; subst h; rw [hi1] at hi2
    have := congrArg (fun z : P2 => z 0) hi2
    simp [triV1, triV2] at this; linarith
  have h20 : i2 ≠ i0 := by
    intro h; subst h; rw [hi2] at hi0
    have := congrArg (fun z : P2 => z 0) hi0
    simp [triV0, triV2] at this; linarith
  exact ⟨p', i0, i1, i2, hp'_mem, hp'_sep, hi0, hi1, hi2, h01, h12, h20⟩
noncomputable def sideList {n : ℕ} (ℓ : ℝ) (p : Fin n → P2) (s : Fin 3) : Finset (Fin n) :=
  Finset.univ.filter (fun i => sideHeight ℓ s (p i) < 1 / 2)
lemma sideList_lower_bounds {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ1 : 1 ≤ ℓ)
    {p : Fin n → P2} (hp_mem : ∀ i, p i ∈ eqTriHalf ℓ)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    {i0 : Fin n} (hi0 : p i0 = triV0) :
    let E := ℓ ^ 2 + 3 * ℓ + 2 - 2 * (n : ℝ)
    ℓ + 1 - E ≤ ((sideList ℓ p 0).card : ℝ) ∧
    2 * ℓ + 2 - E ≤ ((sideList ℓ p 0).card : ℝ) + ((sideList ℓ p 2).card : ℝ) := by
  intro E
  have h1 := single_reflection_bound (by omega) (by linarith) p hp_mem hp_sep
  have h6 := sixfold_reflection_bound hn hℓ1 p hp_mem hp_sep ⟨i0, hi0⟩
  have hS0 : sideList ℓ p 0 = Finset.univ.filter (fun i => (p i) 1 < 1 / 2) := by
    ext i; simp [sideList, sideHeight]
  have hS0_le : (sideList ℓ p 0).card ≤ n := by
    calc (sideList ℓ p 0).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := Fintype.card_fin n
  rw [← hS0] at h1
  dsimp only at h1 h6
  have hcast1 : ((2 * n - (sideList ℓ p 0).card : ℕ) : ℝ) = 2 * (n : ℝ) - ((sideList ℓ p 0).card : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast1] at h1
  constructor
  · dsimp [E]; linarith
  · dsimp [E]; dsimp [sideList] at h6 ⊢; linarith
end ErdosOler.Close1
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
lemma dist_sq_eq_sideCoord_height (L : ℝ) (s : Fin 3) (A B : P2) :
    dist A B ^ 2 =
      (sideCoord L s B - sideCoord L s A) ^ 2 +
      (sideHeight L s B - sideHeight L s A) ^ 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_sq_eq]
  fin_cases s <;> dsimp [sideCoord, sideHeight]
  · ring
  · ring_nf; rw [hs3]; ring
  · ring_nf; rw [hs3]; ring
lemma sideCoord_bounds {L : ℝ} (s : Fin 3) {z : P2} (hz : z ∈ eqTriHalf L) :
    0 ≤ sideCoord L s z ∧ sideCoord L s z ≤ L := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases hz with ⟨hy, hleft, hright⟩
  fin_cases s <;> dsimp [sideCoord]
  · constructor <;> nlinarith
  · constructor <;> nlinarith
  · constructor <;> nlinarith
lemma sideCoord_gap_gt {n : ℕ} {L : ℝ} {p : Fin n → P2}
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (s : Fin 3) {i j : Fin n} (hij : i ≠ j)
    (hi : i ∈ sideList L p s) (hj : j ∈ sideList L p s)
    (hi0 : 0 ≤ sideHeight L s (p i)) (hj0 : 0 ≤ sideHeight L s (p j)) :
    Real.sqrt 3 / 2 < |sideCoord L s (p j) - sideCoord L s (p i)| := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hi_lt : sideHeight L s (p i) < 1 / 2 := (Finset.mem_filter.mp hi).2
  have hj_lt : sideHeight L s (p j) < 1 / 2 := (Finset.mem_filter.mp hj).2
  have hdiff_h : |sideHeight L s (p j) - sideHeight L s (p i)| < 1 / 2 := by
    rw [abs_lt]; constructor <;> linarith
  have hh_sq : (sideHeight L s (p j) - sideHeight L s (p i)) ^ 2 < 1 / 4 := by
    have h1 : |sideHeight L s (p j) - sideHeight L s (p i)| ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      sq_lt_sq' (by linarith [abs_nonneg (sideHeight L s (p j) - sideHeight L s (p i))]) hdiff_h
    rw [sq_abs] at h1; linarith
  have hd : 1 ≤ dist (p i) (p j) ^ 2 := by have := hp_sep i j hij; nlinarith
  have hpyth := dist_sq_eq_sideCoord_height L s (p i) (p j)
  have hc_sq : (Real.sqrt 3 / 2) ^ 2 < |sideCoord L s (p j) - sideCoord L s (p i)| ^ 2 := by
    rw [sq_abs]
    have : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by ring_nf; rw [hs3_sq]; norm_num
    linarith
  exact (abs_lt_of_sq_lt_sq' hc_sq (abs_nonneg _)).2
lemma sideCoord_injOn_sideList {n : ℕ} {L : ℝ} {p : Fin n → P2}
    (hp_mem : ∀ i, p i ∈ eqTriHalf L)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) (s : Fin 3) :
    Set.InjOn (fun i => sideCoord L s (p i)) (sideList L p s : Set (Fin n)) := by
  intro i hi j hj heq
  dsimp only at heq
  by_contra hne
  have hi0 : 0 ≤ sideHeight L s (p i) := by
    rcases (mem_eqTriHalf_iff_heights (p i)).mp (hp_mem i) with ⟨h0, h1, h2⟩
    fin_cases s <;> assumption
  have hj0 : 0 ≤ sideHeight L s (p j) := by
    rcases (mem_eqTriHalf_iff_heights (p j)).mp (hp_mem j) with ⟨h0, h1, h2⟩
    fin_cases s <;> assumption
  have hgap := sideCoord_gap_gt hp_sep s hne hi hj hi0 hj0
  rw [heq, sub_self, abs_zero] at hgap
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith
noncomputable def rot120 (L : ℝ) (z : P2) : P2 :=
  !₂[L - z 0 / 2 - Real.sqrt 3 / 2 * z 1, Real.sqrt 3 / 2 * z 0 - z 1 / 2]
lemma rot120_isometry (L : ℝ) (A B : P2) : dist (rot120 L A) (rot120 L B) = dist A B := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : dist (rot120 L A) (rot120 L B) ^ 2 = dist A B ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]
    simp only [rot120, vec2_zero, vec2_one]
    ring_nf; rw [hs3]; ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
lemma rot120_sideHeight (L : ℝ) (z : P2) :
    sideHeight L 0 (rot120 L z) = sideHeight L 2 z ∧
    sideHeight L 1 (rot120 L z) = sideHeight L 0 z ∧
    sideHeight L 2 (rot120 L z) = sideHeight L 1 z := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [sideHeight, rot120, vec2_zero, vec2_one]
  refine ⟨by ring, ?_, ?_⟩
  · ring_nf; rw [hs3]; ring
  · ring_nf; rw [hs3]; ring
lemma rot120_mem_eqTriHalf {L : ℝ} {z : P2} (hz : z ∈ eqTriHalf L) :
    rot120 L z ∈ eqTriHalf L := by
  rw [mem_eqTriHalf_iff_heights] at hz ⊢
  rcases rot120_sideHeight L z with ⟨h0, h1, h2⟩
  rw [h0, h1, h2]
  exact ⟨hz.2.2, hz.1, hz.2.1⟩
lemma rot120_corners (L : ℝ) :
    rot120 L triV0 = triV1 L ∧ rot120 L (triV1 L) = triV2 L ∧ rot120 L (triV2 L) = triV0 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · apply p2_ext <;> simp [rot120, triV0, triV1]
  · apply p2_ext <;> simp [rot120, triV1, triV2] <;> ring
  · apply p2_ext <;> simp [rot120, triV2, triV0]
    · ring_nf; rw [hs3]; ring
    · ring
theorem all_sideList_lower_bounds {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ1 : 1 ≤ ℓ)
    {p : Fin n → P2} (hp_mem : ∀ i, p i ∈ eqTriHalf ℓ)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    {i0 i1 i2 : Fin n} (hi0 : p i0 = triV0) (hi1 : p i1 = triV1 ℓ) (hi2 : p i2 = triV2 ℓ) :
    let E := ℓ ^ 2 + 3 * ℓ + 2 - 2 * (n : ℝ)
    let C0 := (sideList ℓ p 0).card
    let C1 := (sideList ℓ p 1).card
    let C2 := (sideList ℓ p 2).card
    (ℓ + 1 - E ≤ (C0 : ℝ) ∧ ℓ + 1 - E ≤ (C1 : ℝ) ∧ ℓ + 1 - E ≤ (C2 : ℝ)) ∧
    (2 * ℓ + 2 - E ≤ (C0 : ℝ) + (C1 : ℝ) ∧
     2 * ℓ + 2 - E ≤ (C1 : ℝ) + (C2 : ℝ) ∧
     2 * ℓ + 2 - E ≤ (C2 : ℝ) + (C0 : ℝ)) := by
  intro E C0 C1 C2
  have hb0 := sideList_lower_bounds hn hℓ1 hp_mem hp_sep hi0
  let p1 : Fin n → P2 := fun i => rot120 ℓ (p i)
  have hp1_mem : ∀ i, p1 i ∈ eqTriHalf ℓ := fun i => rot120_mem_eqTriHalf (hp_mem i)
  have hp1_sep : ∀ i j, i ≠ j → 1 ≤ dist (p1 i) (p1 j) := fun i j h => by
    dsimp [p1]; rw [rot120_isometry]; exact hp_sep i j h
  have hp1_i2 : p1 i2 = triV0 := by dsimp [p1]; rw [hi2]; exact (rot120_corners ℓ).2.2
  have hb1 := sideList_lower_bounds hn hℓ1 hp1_mem hp1_sep hp1_i2
  have hS10 : sideList ℓ p1 0 = sideList ℓ p 2 := by
    ext i; simp only [sideList, Finset.mem_filter, Finset.mem_univ, true_and, p1,
      (rot120_sideHeight ℓ _).1]
  have hS12 : sideList ℓ p1 2 = sideList ℓ p 1 := by
    ext i; simp only [sideList, Finset.mem_filter, Finset.mem_univ, true_and, p1,
      (rot120_sideHeight ℓ _).2.2]
  rw [hS10, hS12] at hb1
  let p2 : Fin n → P2 := fun i => rot120 ℓ (p1 i)
  have hp2_mem : ∀ i, p2 i ∈ eqTriHalf ℓ := fun i => rot120_mem_eqTriHalf (hp1_mem i)
  have hp2_sep : ∀ i j, i ≠ j → 1 ≤ dist (p2 i) (p2 j) := fun i j h => by
    dsimp [p2]; rw [rot120_isometry]; exact hp1_sep i j h
  have hp2_i1 : p2 i1 = triV0 := by
    dsimp [p2, p1]; rw [hi1, (rot120_corners ℓ).2.1, (rot120_corners ℓ).2.2]
  have hb2 := sideList_lower_bounds hn hℓ1 hp2_mem hp2_sep hp2_i1
  have hS20 : sideList ℓ p2 0 = sideList ℓ p 1 := by
    ext i; simp only [sideList, Finset.mem_filter, Finset.mem_univ, true_and, p2, p1,
      (rot120_sideHeight ℓ _).1, (rot120_sideHeight ℓ _).2.2]
  have hS22 : sideList ℓ p2 2 = sideList ℓ p 0 := by
    ext i; simp only [sideList, Finset.mem_filter, Finset.mem_univ, true_and, p2, p1,
      (rot120_sideHeight ℓ _).2.2, (rot120_sideHeight ℓ _).2.1]
  rw [hS20, hS22] at hb2
  exact ⟨⟨hb0.1, hb2.1, hb1.1⟩, ⟨by linarith [hb2.2], by linarith [hb1.2], by linarith [hb0.2]⟩⟩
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
lemma lt_of_step_lt {r : ℕ} {g : ℕ → ℝ} (h : ∀ j < r, g j < g (j + 1)) {a b : ℕ}
    (hab : a < b) (hb : b ≤ r) : g a < g b := by
  induction b, hab using Nat.le_induction with
  | base => exact h a (by omega)
  | succ b _ ih => exact lt_trans (ih (by omega)) (h b (by omega))
lemma eq_of_step_lt {r : ℕ} {g : ℕ → ℝ} (h : ∀ j < r, g j < g (j + 1)) {a b : ℕ}
    (ha : a ≤ r) (hb : b ≤ r) (hab : g a = g b) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd hab (lt_of_step_lt h hlt hb).ne
  · exact heq
  · exact absurd hab (lt_of_step_lt h hgt ha).ne'
theorem walls_of_sides {s k n : ℕ} [NeZero (s * k)] (hm : 9 ≤ s * k)
    (q : Fin n → P2) (K : Set P2) (hK : Convex ℝ K) (hq_mem : ∀ i, q i ∈ K)
    (hq_sep : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j))
    (hsat : ∀ z ∈ K, ∃ i : Fin n, dist z (q i) < 1)
    (patch : Finset (Eisenstein × ZMod 6)) (hex : IsHexPatch patch) (threshold : ℕ)
    (psub : ∀ R ≥ threshold, patch ⊆ stdTriangleDarts R)
    (pdisj : ∀ R ≥ threshold, ∀ p ∈ stdTriangleBoundary R, p ∉ patch ∧ stdRev p ∉ patch)
    (pcard : patch.card + 3 * (s * k) = 6 * n)
    (b : Fin (s * k) → Eisenstein × ZMod 6)
    (b_inj : Function.Injective fun i => (b i).1)
    (b_mem : ∀ i, b i ∈ patch ∧ stdRev (b i) ∉ patch)
    (b_surj : ∀ x ∈ patch, stdRev x ∉ patch → ∃ i, b i = x)
    (b_next : ∀ i j : Fin (s * k), j.val = (i.val + 1) % (s * k) →
      (b j).1 = (b i).1 + Eisenstein.rot (b i).2)
    (dir : Fin s → ZMod 6) (b_dir : ∀ (i : Fin (s * k)) (a : Fin s), a.val = i.val / k →
      (b i).2 = dir a)
    (τ : Fin s → ℕ) (hτ : ∀ a, τ a ≤ 2) (hτsum : ∑ a, τ a = 6)
    (hdir : ∀ a a' : Fin s, a'.val = (a.val + 1) % s → dir a' = dir a + τ a)
    (θ : ℝ) (o e : Fin s → P2) (he : ∀ a, e a = unitVec (60 * ((dir a).val : ℝ) + θ))
    (hK_side : ∀ a, ∀ z ∈ K, 0 ≤ det2 (e a) (z - o a))
    (l : ℝ) (hlk : l ≤ (k : ℝ)) (v : Fin s → ℕ → Fin n)
    (ha0 : ∀ a, dot2 (e a) (q (v a 0) - o a) = 0)
    (hak : ∀ a, dot2 (e a) (q (v a k) - o a) = l)
    (h0 : ∀ a, det2 (e a) (q (v a 0) - o a) = 0)
    (hhk : ∀ a, det2 (e a) (q (v a k) - o a) = 0)
    (hmono : ∀ a, ∀ j < k, dot2 (e a) (q (v a j) - o a) < dot2 (e a) (q (v a (j + 1)) - o a))
    (hlow : ∀ a, ∀ j ≤ k, det2 (e a) (q (v a j) - o a) < 1 / 2)
    (hcover : ∀ a x, det2 (e a) (q x - o a) < 1 / 2 → ∃ j ≤ k, v a j = x)
    (hcorner : ∀ a a' : Fin s, a'.val = (a.val + 1) % s → v a k = v a' 0)
    (hinj : ∀ a a' j j', j < k → j' < k → v a j = v a' j' → a = a')
    (hdist : ∀ a, ∀ j < k, dist (q (v a j)) (q (v a (j + 1))) < Real.sqrt 3)
    (hE : (4 / Real.sqrt 3) * (l / 2 * ∑ a, det2 (o a) (e a)) + (s : ℝ) * l + 2 -
      2 * (n : ℝ) < 2) :
    ∃ W : Walls (s * k), W.n = n ∧ W.θ = θ ∧
      (∃ K : Set P2, Convex ℝ K ∧ (∀ i, W.q i ∈ K) ∧ ∀ z ∈ K, ∃ i, dist z (W.q i) < 1) ∧
      ∀ (i : ZMod (s * k)) (a : Fin s), a.val = i.val / k → (W.p i).2 = dir a := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hm; omega
  have : Fact (1 < s * k) := ⟨by omega⟩
  have hbound : ∀ i : ZMod (s * k), i.val / k < s := fun i =>
    Nat.div_lt_of_lt_mul ((ZMod.val_lt i).trans_eq (Nat.mul_comm s k))
  set σ : ZMod (s * k) → Fin s := fun i => ⟨i.val / k, hbound i⟩ with hσ
  have hpos : ∀ i : ZMod (s * k), i.val % k < k := fun i => Nat.mod_lt _ hk
  have hnext : ∀ i : ZMod (s * k), (i + 1).val = (i.val + 1) % (s * k) := fun i => by
    rw [ZMod.val_add, ZMod.val_one]
  have hsucc : ∀ i : ZMod (s * k),
      (i.val % k + 1 < k ∧ σ (i + 1) = σ i ∧ (i + 1).val % k = i.val % k + 1) ∨
      (i.val % k + 1 = k ∧ (σ (i + 1)).val = ((σ i).val + 1) % s ∧ (i + 1).val % k = 0) := by
    intro i
    rcases succ_side_pos hk (ZMod.val_lt i) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; exact ⟨h1, Fin.ext (by simp only [hσ]; rw [hnext]; exact h2), by rw [hnext]; exact h3⟩
    · right; exact ⟨h1, by simp only [hσ]; rw [hnext]; exact h2, by rw [hnext]; exact h3⟩
  set c : ZMod (s * k) → Fin n := fun i => v (σ i) (i.val % k) with hc
  have hc1 : ∀ i, c (i + 1) = v (σ i) (i.val % k + 1) := by
    intro i
    rcases hsucc i with ⟨_, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [hc]; rw [h2, h3]
    · simp only [hc]; rw [h3, h1]; exact (hcorner _ _ h2).symm
  set p : ZMod (s * k) → Eisenstein × ZMod 6 := fun i => b ⟨i.val, ZMod.val_lt i⟩ with hp
  have hp2 : ∀ i, (p i).2 = dir (σ i) := fun i => b_dir _ _ rfl
  have hunit : ∀ i, unitVec (60 * ((p i).2.val : ℝ) + θ) = e (σ i) := fun i => by
    rw [hp2, he]
  set u : ZMod (s * k) → ℝ := fun i => det2 (e (σ i)) (q (c i) - o (σ i)) with hu
  have hright : ∀ i, det2 (e (σ i)) (q (c (i + 1)) - o (σ i)) = u (i + 1) := by
    intro i
    rcases hsucc i with ⟨_, h2, _⟩ | ⟨h1, h2, h3⟩
    · simp only [hu]; rw [h2]
    · simp only [hu]
      have hz : det2 (e (σ (i + 1))) (q (c (i + 1)) - o (σ (i + 1))) = 0 := by
        have : c (i + 1) = v (σ (i + 1)) 0 := by simp only [hc]; rw [h3]
        rw [this]; exact h0 _
      rw [hz, hc1, h1]; exact hhk _
  have hg : ∀ i, dot2 (e (σ i)) (q (c (i + 1)) - q (c i)) =
      dot2 (e (σ i)) (q (v (σ i) (i.val % k + 1)) - o (σ i)) -
        dot2 (e (σ i)) (q (v (σ i) (i.val % k)) - o (σ i)) := by
    intro i
    rw [hc1]
    simp only [hc, dot2, p2_sub_zero, p2_sub_one]
    ring
  have hunit1 : ∀ a, e a 0 * e a 0 + e a 1 * e a 1 = 1 := by
    intro a
    rw [he]
    simp only [unitVec, vec2_zero, vec2_one]
    nlinarith [Real.sin_sq_add_cos_sq (degToRad (60 * ((dir a).val : ℝ) + θ))]
  have hsumg : ∑ i, dot2 (e (σ i)) (q (c (i + 1)) - q (c i)) = (s : ℝ) * l := by
    rw [Finset.sum_congr rfl fun i _ => hg i]
    have key := sum_side_pos s k fun a j => if h : a < s then
      dot2 (e ⟨a, h⟩) (q (v ⟨a, h⟩ (j + 1)) - o ⟨a, h⟩) -
        dot2 (e ⟨a, h⟩) (q (v ⟨a, h⟩ j) - o ⟨a, h⟩) else 0
    simp only [hbound, dif_pos, Fin.is_lt, Fin.eta] at key
    rw [key]
    have : ∀ a : Fin s, ∑ j ∈ Finset.range k,
        (dot2 (e a) (q (v a (j + 1)) - o a) - dot2 (e a) (q (v a j) - o a)) = l := by
      intro a
      rw [Finset.sum_range_sub (fun j => dot2 (e a) (q (v a j) - o a)), hak, ha0, sub_zero]
    rw [Finset.sum_congr rfl fun a _ => this a]
    simp
  have harea : (1 / 2 : ℝ) * ∑ i, crossO 0 (q (c i)) (q (c (i + 1))) +
      ∑ i, dot2 (e (σ i)) (q (c (i + 1)) - q (c i)) * (u i + u (i + 1)) / 2 =
      l / 2 * ∑ a, det2 (o a) (e a) := by
    set Φ : Fin s → ℕ → ℝ := fun a j =>
      dot2 (e a) (q (v a j) - o a) * det2 (o a) (e a) +
      det2 (e a) (q (v a j) - o a) * dot2 (o a) (e a) +
      dot2 (e a) (q (v a j) - o a) * det2 (e a) (q (v a j) - o a) with hΦ
    have hterm : ∀ i, crossO 0 (q (c i)) (q (c (i + 1))) +
        dot2 (e (σ i)) (q (c (i + 1)) - q (c i)) * (u i + u (i + 1)) =
        Φ (σ i) (i.val % k + 1) - Φ (σ i) (i.val % k) := by
      intro i
      rw [← hright, hg]
      simp only [hu, hΦ]
      rw [hc1]
      have h1 := hunit1 (σ i)
      simp only [hc]
      generalize q (v (σ i) (i.val % k)) = A
      generalize q (v (σ i) (i.val % k + 1)) = B
      generalize o (σ i) = O
      generalize e (σ i) = E at h1 ⊢
      simp only [crossO, det2, dot2, p2_sub_zero, p2_sub_one, sub_zero]
      linear_combination (-(A 0 * B 1 - A 1 * B 0)) * h1
    have hsum : ∑ i, (Φ (σ i) (i.val % k + 1) - Φ (σ i) (i.val % k)) =
        l * ∑ a, det2 (o a) (e a) := by
      have key := sum_side_pos s k fun a j => if h : a < s then
        Φ ⟨a, h⟩ (j + 1) - Φ ⟨a, h⟩ j else 0
      simp only [hbound, dif_pos, Fin.is_lt, Fin.eta] at key
      rw [key, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_range_sub (Φ a)]
      simp only [hΦ, ha0, hak, h0, hhk]
      ring
    have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_add_distrib, hsum] at h
    rw [← Finset.sum_div]
    linarith
  refine ⟨{
    n := n, q := q, hq_sep := hq_sep
    hR := fun _ hV hempty hDel => all_faces_circumradius_lt_one hK hq_mem hq_sep hsat hV
      (fun e he => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
        have h := pow_lt_pow_left₀ (show dist (q (c i)) (q (c (i + 1))) < Real.sqrt 3 by
          rw [hc1]; exact hdist _ _ (hpos i))
          dist_nonneg two_ne_zero
        rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h) hempty hDel
    hm := hm, c := c, c_inj := ?_, p := p, patchDarts := patch, patch_hex := hex
    threshold := threshold, patch_sub := psub, patch_disj := pdisj, p_tail_inj := ?_
    p_mem := fun i => b_mem _, p_surj := ?_, p_next := fun i => b_next _ _ (hnext i)
    patch_card := pcard
    turn := fun i => if i.val % k + 1 = k then τ (σ i) else 0
    turn_le := ?_, p_turn := ?_, turn_sum := ?_
    θ := θ, o := fun i => o (σ i), q_side := ?_, u := u, u_nonneg := ?_, u_lt := ?_
    u_left := ?_, u_right := ?_, u_corner := ?_, link_pos := ?_, link_lt := ?_
    link_side := ?_
    A0 := l / 2 * ∑ a, det2 (o a) (e a)
    p0 := (s : ℝ) * l
    hp0 := ?_, hA0 := ?_, p0_le := ?_, hE0_lt := hE }, rfl, rfl, ⟨K, hK, hq_mem, hsat⟩,
    fun _ _ ha => b_dir _ _ ha⟩
  · intro i i' h
    have hσσ : σ i = σ i' := hinj _ _ _ _ (hpos i) (hpos i') h
    have hj : i.val % k = i'.val % k := by
      have h' : v (σ i) (i.val % k) = v (σ i) (i'.val % k) := by
        simp only [hc] at h; rw [h, hσσ]
      exact eq_of_step_lt (g := fun j => dot2 (e (σ i)) (q (v (σ i) j) - o (σ i))) (hmono _)
        (hpos i).le (hpos i').le (by simp only [h'])
    have hd : i.val / k = i'.val / k := congrArg Fin.val hσσ
    apply ZMod.val_injective
    rw [← Nat.div_add_mod i.val k, ← Nat.div_add_mod i'.val k, hd, hj]
  · intro i i' h
    have := congrArg Fin.val (b_inj h)
    exact ZMod.val_injective _ this
  · intro x hx hx'
    obtain ⟨t, ht⟩ := b_surj x hx hx'
    refine ⟨(t.val : ZMod (s * k)), ?_⟩
    have : (t.val : ZMod (s * k)).val = t.val := ZMod.val_natCast_of_lt t.isLt
    simp only [hp, this, Fin.eta]
    exact ht
  · intro i
    split_ifs
    · exact hτ _
    · exact Nat.zero_le _
  · intro i
    rw [hp2, hp2]
    rcases hsucc i with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · rw [h2, if_neg (by omega), Nat.cast_zero, add_zero]
    · rw [if_pos h1]; exact hdir _ _ h2
  · have key := sum_side_pos s k fun a j => if h : a < s then
      (if j + 1 = k then (τ ⟨a, h⟩ : ℝ) else 0) else 0
    simp only [hbound, dif_pos, Fin.is_lt, Fin.eta] at key
    have hside : ∀ a : Fin s,
        ∑ j ∈ Finset.range k, (if j + 1 = k then (τ a : ℝ) else 0) = τ a := by
      intro a
      rw [Finset.sum_eq_single (k - 1)]
      · rw [if_pos (by omega)]
      · intro j _ hj; rw [if_neg (by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [Finset.sum_congr rfl fun a _ => hside a] at key
    have h6 : ∑ a, (τ a : ℝ) = 6 := by exact_mod_cast hτsum
    rw [h6] at key
    have : ((∑ i : ZMod (s * k), if i.val % k + 1 = k then τ (σ i) else 0 : ℕ) : ℝ) = 6 := by
      rw [Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_zero]
      exact key
    exact_mod_cast this
  · intro i x
    rw [hunit]
    exact hK_side _ _ (hq_mem x)
  · intro i
    exact hK_side _ _ (hq_mem _)
  · intro i
    exact hlow _ _ (hpos i).le
  · intro i
    rw [hunit]
  · intro i
    rw [hunit]
    exact hright i
  · intro i hi
    have h1 : i.val % k + 1 = k := by
      by_contra h; exact hi (if_neg h)
    rcases hsucc i with ⟨h1', _⟩ | ⟨_, _, h3⟩
    · omega
    · have : c (i + 1) = v (σ (i + 1)) 0 := by simp only [hc]; rw [h3]
      simp only [hu]; rw [this]; exact h0 _
  · intro i
    rw [hunit, hg, sub_pos]
    exact hmono _ _ (hpos i)
  · intro i
    rw [hc1]
    exact hdist _ _ (hpos i)
  · intro i x hx hx1
    rw [hunit]
    rw [hc1] at hx1 ⊢
    change x ≠ v (σ i) (i.val % k) at hx
    change dot2 (e (σ i)) (q x - q (v (σ i) (i.val % k))) ≤ 0 ∨
      0 ≤ dot2 (e (σ i)) (q x - q (v (σ i) (i.val % k + 1))) ∨
      0 < det2 (q (v (σ i) (i.val % k + 1)) - q (v (σ i) (i.val % k)))
        (q x - q (v (σ i) (i.val % k)))
    have hj := hpos i
    have hunit' := hunit1 (σ i)
    have hsub : ∀ y z : P2, dot2 (e (σ i)) (y - z) =
        dot2 (e (σ i)) (y - o (σ i)) - dot2 (e (σ i)) (z - o (σ i)) := fun y z => by
      simp only [dot2, p2_sub_zero, p2_sub_one]; ring
    have hdet : ∀ A B X : P2, det2 (B - A) (X - A) =
        (dot2 (e (σ i)) (X - o (σ i)) - dot2 (e (σ i)) (A - o (σ i))) *
          (det2 (e (σ i)) (X - o (σ i)) - det2 (e (σ i)) (B - o (σ i))) +
        (dot2 (e (σ i)) (B - o (σ i)) - dot2 (e (σ i)) (X - o (σ i))) *
          (det2 (e (σ i)) (X - o (σ i)) - det2 (e (σ i)) (A - o (σ i))) := by
      intro A B X
      generalize e (σ i) = E at hunit' ⊢
      simp only [det2, dot2, p2_sub_zero, p2_sub_one]
      linear_combination (-((B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0))) * hunit'
    by_cases hA : dot2 (e (σ i)) (q x - o (σ i)) ≤
        dot2 (e (σ i)) (q (v (σ i) (i.val % k)) - o (σ i))
    · left; rw [hsub]; linarith
    by_cases hB : dot2 (e (σ i)) (q (v (σ i) (i.val % k + 1)) - o (σ i)) ≤
        dot2 (e (σ i)) (q x - o (σ i))
    · right; left; rw [hsub]; linarith
    right; right
    push Not at hA hB
    have hhigh : 1 / 2 ≤ det2 (e (σ i)) (q x - o (σ i)) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨j', hj', rfl⟩ := hcover _ _ hlt
      set g := fun j => dot2 (e (σ i)) (q (v (σ i) j) - o (σ i)) with hgdef
      have hstep : ∀ j < k, g j < g (j + 1) := hmono _
      have h1 : i.val % k < j' := by
        by_contra h
        rcases Nat.lt_or_ge j' (i.val % k) with h' | h'
        · exact absurd (lt_of_step_lt hstep h' hj.le) (not_lt.mpr hA.le)
        · exact hx (by rw [show j' = i.val % k by omega])
      have h2 : j' < i.val % k + 1 := by
        by_contra h
        rcases Nat.lt_or_ge (i.val % k + 1) j' with h' | h'
        · exact absurd (lt_of_step_lt hstep h' hj') (not_lt.mpr hB.le)
        · exact hx1 (by rw [show j' = i.val % k + 1 by omega])
      omega
    rw [hdet]
    have hu1 := hlow (σ i) (i.val % k) hj.le
    have hu2 := hlow (σ i) (i.val % k + 1) hj
    exact add_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  · rw [← hsumg]
    exact Finset.sum_congr rfl fun i _ => by rw [hunit]
  · rw [← harea]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hunit]
  · push_cast
    exact mul_le_mul_of_nonneg_left hlk (Nat.cast_nonneg _)
noncomputable def corner (L : ℝ) : Fin 3 → P2 := ![triV0, triV1 L, triV2 L]
noncomputable def turnSide (L : ℝ) : Fin 3 → P2 → P2 :=
  ![id, fun z => rot120 L (rot120 L z), rot120 L]
lemma turnSide_zero (L : ℝ) (t : Fin 3) (z : P2) : (turnSide L t z) 0 = sideCoord L t z := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases t
  · rfl
  · change (rot120 L (rot120 L z)) 0 = ((L - z 0) + Real.sqrt 3 * z 1) / 2
    simp only [rot120, vec2_zero, vec2_one]
    linear_combination (-(z 0) / 4) * hs3
  · change (rot120 L z) 0 = L - (z 0 + Real.sqrt 3 * z 1) / 2
    simp only [rot120, vec2_zero]
    ring
lemma turnSide_height (L : ℝ) (t s : Fin 3) (z : P2) :
    sideHeight L s (turnSide L t z) = sideHeight L (s + t) z := by
  fin_cases t <;> fin_cases s
  all_goals
    first
    | rfl
    | exact (rot120_sideHeight L z).1
    | exact (rot120_sideHeight L z).2.1
    | exact (rot120_sideHeight L z).2.2
    | exact ((rot120_sideHeight L _).1.trans (rot120_sideHeight L z).2.2)
    | exact ((rot120_sideHeight L _).2.1.trans (rot120_sideHeight L z).1)
    | exact ((rot120_sideHeight L _).2.2.trans (rot120_sideHeight L z).2.1)
lemma turnSide_one (L : ℝ) (t : Fin 3) (z : P2) : (turnSide L t z) 1 = sideHeight L t z := by
  have := turnSide_height L t 0 z
  rwa [zero_add] at this
lemma turnSide_dist (L : ℝ) (t : Fin 3) (A B : P2) :
    dist (turnSide L t A) (turnSide L t B) = dist A B := by
  fin_cases t
  · rfl
  · exact (rot120_isometry L _ _).trans (rot120_isometry L A B)
  · exact rot120_isometry L A B
lemma turnSide_mem {L : ℝ} (t : Fin 3) {z : P2} (hz : z ∈ eqTriHalf L) :
    turnSide L t z ∈ eqTriHalf L := by
  fin_cases t
  · exact hz
  · exact rot120_mem_eqTriHalf (rot120_mem_eqTriHalf hz)
  · exact rot120_mem_eqTriHalf hz
lemma turnSide_corner (L : ℝ) (t c : Fin 3) : turnSide L t (corner L (c + t)) = corner L c := by
  have h := rot120_corners L
  fin_cases t <;> fin_cases c <;> simp [turnSide, corner, h.1, h.2.1, h.2.2]
lemma sideCoord_corner (L : ℝ) (t : Fin 3) :
    sideCoord L t (corner L t) = 0 ∧ sideCoord L t (corner L (t + 1)) = L := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases t
  · exact ⟨rfl, rfl⟩
  · change ((L - L) + Real.sqrt 3 * 0) / 2 = 0 ∧
      ((L - L / 2) + Real.sqrt 3 * (L * Real.sqrt 3 / 2)) / 2 = L
    exact ⟨by ring, by linear_combination (L / 4) * hs3⟩
  · change L - (L / 2 + Real.sqrt 3 * (L * Real.sqrt 3 / 2)) / 2 = 0 ∧
      L - (0 + Real.sqrt 3 * 0) / 2 = L
    exact ⟨by linear_combination (-L / 4) * hs3, by ring⟩
lemma sideHeight_corner {L : ℝ} (hL : 1 ≤ L) (t c : Fin 3) :
    sideHeight L t (corner L c) < 1 / 2 ↔ c = t ∨ c = t + 1 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_gt : 1 < Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3]
  have hbig : 1 / 2 ≤ L * Real.sqrt 3 / 2 := by nlinarith
  have h00 : sideHeight L 0 (corner L 0) = 0 := rfl
  have h01 : sideHeight L 0 (corner L 1) = 0 := rfl
  have h02 : sideHeight L 0 (corner L 2) = L * Real.sqrt 3 / 2 := rfl
  have h10 : sideHeight L 1 (corner L 0) = L * Real.sqrt 3 / 2 := by
    change (Real.sqrt 3 * (L - 0) - 0) / 2 = _; ring
  have h11 : sideHeight L 1 (corner L 1) = 0 := by
    change (Real.sqrt 3 * (L - L) - 0) / 2 = 0; ring
  have h12 : sideHeight L 1 (corner L 2) = 0 := by
    change (Real.sqrt 3 * (L - L / 2) - L * Real.sqrt 3 / 2) / 2 = 0; ring
  have h20 : sideHeight L 2 (corner L 0) = 0 := by
    change (Real.sqrt 3 * 0 - 0) / 2 = 0; ring
  have h21 : sideHeight L 2 (corner L 1) = L * Real.sqrt 3 / 2 := by
    change (Real.sqrt 3 * L - 0) / 2 = _; ring
  have h22 : sideHeight L 2 (corner L 2) = 0 := by
    change (Real.sqrt 3 * (L / 2) - L * Real.sqrt 3 / 2) / 2 = 0; ring
  have hn : ¬ (L * Real.sqrt 3 / 2 < 1 / 2) := not_lt.mpr hbig
  have hy : (0 : ℝ) < 1 / 2 := by norm_num
  fin_cases t <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h00, h01, h02, h10, h11, h12, h20, h21,
      h22, hn, hy, true_iff, false_iff] <;> decide
lemma mem_sideList {n : ℕ} {L : ℝ} {p : Fin n → P2} {s : Fin 3} {i : Fin n} :
    i ∈ sideList L p s ↔ sideHeight L s (p i) < 1 / 2 := by
  simp [sideList]
lemma eq_of_pos_eq {n : ℕ} {p : Fin n → P2} (hsep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    {i j : Fin n} (h : p i = p j) : i = j := by
  by_contra hne
  have := hsep i j hne
  rw [h, dist_self] at this
  linarith
lemma on_two_sides {n : ℕ} {L : ℝ} (hL : 1 ≤ L) {p : Fin n → P2}
    (hmem : ∀ i, p i ∈ eqTriHalf L) (hsep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hcor : ∀ c, ∃ i, p i = corner L c) {s t : Fin 3} (hst : s ≠ t) {x : Fin n}
    (hs : x ∈ sideList L p s) (ht : x ∈ sideList L p t) :
    ∃ c, p x = corner L c ∧ (c = s ∨ c = s + 1) ∧ (c = t ∨ c = t + 1) := by
  rw [mem_sideList] at hs ht
  by_cases h : ∃ c, p x = corner L c
  · obtain ⟨c, hc⟩ := h
    rw [hc] at hs ht
    exact ⟨c, hc, (sideHeight_corner hL _ _).mp hs, (sideHeight_corner hL _ _).mp ht⟩
  · exfalso
    have hfar : ∀ c, 1 ≤ dist (p x) (corner L c) := by
      intro c
      obtain ⟨i, hi⟩ := hcor c
      rw [← hi]
      exact hsep _ _ fun hxi => h ⟨c, hxi ▸ hi⟩
    exact noncorner_at_most_one_side (hmem x) (hfar 0) (hfar 1) (hfar 2) hst hs ht
lemma link_estimate {n : ℕ} {L : ℝ} {p : Fin n → P2}
    (hmem : ∀ i, p i ∈ eqTriHalf L) (hsep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (t : Fin 3) {a b : Fin n} (ha : a ∈ sideList L p t) (hb : b ∈ sideList L p t)
    (hlt : sideCoord L t (p a) < sideCoord L t (p b)) :
    let g := sideCoord L t (p b) - sideCoord L t (p a)
    let h := sideHeight L t (p a) + sideHeight L t (p b)
    1 ≤ dist (p a) (p b) ∧ dist (p a) (p b) - g ≤ (2 - Real.sqrt 3) * h ∧
      (Real.sqrt 3 - 1) * h ≤
        2 * (g * h / Real.sqrt 3 - (dist (p a) (p b) - g) / 2) := by
  intro g h
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2s : 0 ≤ 2 - Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hnn : ∀ i, 0 ≤ sideHeight L t (p i) := by
    intro i
    rcases (mem_eqTriHalf_iff_heights (p i)).mp (hmem i) with ⟨h0, h1, h2⟩
    fin_cases t <;> assumption
  have hab : a ≠ b := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hd := hsep a b hab
  have H := boundary_link_estimates (d := dist (p a) (p b)) (g := g)
    (u := sideHeight L t (p a)) (v := sideHeight L t (p b)) hd (sub_pos.mpr hlt).le (hnn a)
    (mem_sideList.mp ha) (hnn b) (mem_sideList.mp hb) (by
      rw [dist_sq_eq_sideCoord_height L t (p a) (p b)]
      dsimp only [g]
      ring)
  dsimp only at H
  obtain ⟨_, _, H3, H4, H5⟩ := H
  have habs : |sideHeight L t (p a) - sideHeight L t (p b)| ≤ h := by
    rw [abs_le]; dsimp only [h]; constructor <;> linarith [hnn a, hnn b]
  refine ⟨hd, le_trans (le_trans H3 H4) (mul_le_mul_of_nonneg_left habs h2s), ?_⟩
  dsimp only [h]
  linarith
lemma sorted_side {n : ℕ} {L : ℝ} {p : Fin n → P2}
    (hmem : ∀ i, p i ∈ eqTriHalf L) (hsep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (t : Fin 3) (hne : (sideList L p t).Nonempty) :
    ∃ (r : ℕ) (f : ℕ → Fin n), r + 1 = (sideList L p t).card ∧
      (∀ i, i ∈ sideList L p t ↔ ∃ j ≤ r, f j = i) ∧
      (∀ j < r, sideCoord L t (p (f j)) < sideCoord L t (p (f (j + 1)))) := by
  classical
  set S := sideList L p t with hS
  set T := S.image (fun i => sideCoord L t (p i)) with hT
  have hinj : Set.InjOn (fun i => sideCoord L t (p i)) (S : Set (Fin n)) :=
    sideCoord_injOn_sideList hmem hsep t
  have hcard : T.card = S.card := Finset.card_image_of_injOn hinj
  obtain ⟨r, hr⟩ : ∃ r, S.card = r + 1 := ⟨S.card - 1, by
    have := hne.card_pos; omega⟩
  have hTc : T.card = r + 1 := by omega
  set w := T.orderEmbOfFin hTc with hw
  have hpre : ∀ x : Fin (r + 1), ∃ i ∈ S, sideCoord L t (p i) = w x := fun x =>
    Finset.mem_image.mp (T.orderEmbOfFin_mem hTc x)
  choose g hgS hg using hpre
  refine ⟨r, fun j => g ⟨min j r, by omega⟩, hr.symm, fun i => ⟨fun hi => ?_, ?_⟩, ?_⟩
  · have : sideCoord L t (p i) ∈ Set.range w := by
      rw [hw, Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem _ hi
    obtain ⟨x, hx⟩ := this
    refine ⟨x.val, by omega, ?_⟩
    have hx' : (⟨min x.val r, by omega⟩ : Fin (r + 1)) = x := Fin.ext (by
      change min x.val r = x.val; omega)
    simp only [hx']
    exact hinj (hgS x) hi (by simp only [hg]; exact hx)
  · rintro ⟨j, _, rfl⟩
    exact hgS _
  · intro j hj
    simp only [hg]
    apply w.strictMono
    change min j r < min (j + 1) r
    omega
lemma side_chain (hCB : ChainBound) {k n : ℕ} (hk3 : 3 ≤ k) {ℓ : ℝ}
    (hδ : 0 < (k : ℝ) - ℓ) (hδ4 : (k : ℝ) - ℓ < 1 / 4)
    (hE : ℓ ^ 2 + 3 * ℓ + 2 - 2 * (n : ℝ) < 2)
    {p : Fin n → P2} (hmem : ∀ i, p i ∈ eqTriHalf ℓ)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hcor : ∀ c, ∃ i, p i = corner ℓ c) (t : Fin 3) :
    ∃ (r : ℕ) (f : ℕ → Fin n), r + 1 = (sideList ℓ p t).card ∧ r ≤ k ∧
      (∀ i, i ∈ sideList ℓ p t ↔ ∃ j ≤ r, f j = i) ∧
      (∀ j < r, sideCoord ℓ t (p (f j)) < sideCoord ℓ t (p (f (j + 1)))) ∧
      p (f 0) = corner ℓ t ∧ p (f r) = corner ℓ (t + 1) ∧
      (r = k → ∀ j < r, dist (p (f j)) (p (f (j + 1))) < Real.sqrt 3) := by
  have hkr : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_gt : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hs3_lt : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  obtain ⟨i0, hi0⟩ := hcor t
  obtain ⟨i1, hi1⟩ := hcor (t + 1)
  have hS0 : i0 ∈ sideList ℓ p t := by
    rw [mem_sideList, hi0]; exact (sideHeight_corner hℓ1 _ _).mpr (Or.inl rfl)
  have hS1 : i1 ∈ sideList ℓ p t := by
    rw [mem_sideList, hi1]; exact (sideHeight_corner hℓ1 _ _).mpr (Or.inr rfl)
  obtain ⟨r, f, hr, hf, hstep⟩ := sorted_side hmem hsep t ⟨i0, hS0⟩
  have hfS : ∀ j ≤ r, f j ∈ sideList ℓ p t := fun j hj => (hf _).mpr ⟨j, hj, rfl⟩
  have h0 : f 0 = i0 := by
    obtain ⟨j, hj, hji⟩ := (hf i0).mp hS0
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact hji
    have h1 := lt_of_step_lt (g := fun j => sideCoord ℓ t (p (f j))) hstep hpos hj
    rw [hji, hi0, (sideCoord_corner ℓ t).1] at h1
    exact absurd h1 (not_lt.mpr (sideCoord_bounds t (hmem _)).1)
  have h1 : f r = i1 := by
    obtain ⟨j, hj, hji⟩ := (hf i1).mp hS1
    rcases Nat.lt_or_ge j r with hlt | hge
    · have h1 := lt_of_step_lt (g := fun j => sideCoord ℓ t (p (f j))) hstep hlt le_rfl
      rw [hji, hi1, (sideCoord_corner ℓ t).2] at h1
      exact absurd h1 (not_lt.mpr (sideCoord_bounds t (hmem _)).2)
    · rw [show r = j by omega]; exact hji
  have hp0 : p (f 0) = corner ℓ t := by rw [h0, hi0]
  have hp1 : p (f r) = corner ℓ (t + 1) := by rw [h1, hi1]
  have hcb := hCB n ℓ (fun i => turnSide ℓ t (p i)) (by linarith)
    (fun i => turnSide_mem t (hmem i))
    (fun i j h => by rw [turnSide_dist]; exact hsep i j h)
    (by
      obtain ⟨i, hi⟩ := hcor (0 + t)
      exact ⟨i, by simp only [hi]; exact turnSide_corner ℓ t 0⟩)
    (by
      obtain ⟨i, hi⟩ := hcor (1 + t)
      exact ⟨i, by simp only [hi]; exact turnSide_corner ℓ t 1⟩)
    (by
      obtain ⟨i, hi⟩ := hcor (2 + t)
      exact ⟨i, by simp only [hi]; exact turnSide_corner ℓ t 2⟩)
    r f (fun j hj => by simp only [turnSide_zero]; exact hstep j hj)
    (fun i => by simp only [turnSide_one]; rw [← mem_sideList]; exact hf i)
  simp only [turnSide_zero, turnSide_one, turnSide_dist] at hcb
  set h : ℕ → ℝ := fun j => sideHeight ℓ t (p (f j)) + sideHeight ℓ t (p (f (j + 1))) with hh
  set d : ℕ → ℝ := fun j => dist (p (f j)) (p (f (j + 1))) with hd
  set U := ∑ j ∈ Finset.range r, h j with hU
  have hest := fun j (hj : j ∈ Finset.range r) =>
    have hj' : j < r := Finset.mem_range.mp hj
    link_estimate hmem hsep t (hfS j hj'.le) (hfS (j + 1) hj') (hstep j hj')
  have hUE : (Real.sqrt 3 - 1) * U ≤ ℓ ^ 2 + 3 * ℓ + 2 - 2 * (n : ℝ) := by
    refine le_trans ?_ hcb
    rw [hU, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => (hest j hj).2.2
  have htel : ∑ j ∈ Finset.range r,
      (sideCoord ℓ t (p (f (j + 1))) - sideCoord ℓ t (p (f j))) = ℓ := by
    rw [Finset.sum_range_sub (fun j => sideCoord ℓ t (p (f j))), hp0, hp1,
      (sideCoord_corner ℓ t).1, (sideCoord_corner ℓ t).2, sub_zero]
  have hdsum : ∑ j ∈ Finset.range r, d j ≤ ℓ + (2 - Real.sqrt 3) * U := by
    have := Finset.sum_le_sum fun j hj => (hest j hj).2.1
    rw [Finset.sum_sub_distrib, htel, ← Finset.mul_sum] at this
    simp only [hU, hh, hd]
    linarith
  have hr_le : (r : ℝ) ≤ ∑ j ∈ Finset.range r, d j := by
    have := Finset.sum_le_sum fun j hj => (hest j hj).1
    simpa using this
  have hrk : r ≤ k := by
    have := side_count_le_succ (k := k) (ℓ := ℓ) (E := ℓ ^ 2 + 3 * ℓ + 2 - 2 * (n : ℝ))
      (H_i := U / 2) (C_i := r + 1) (by linarith) hE (by linarith) (by push_cast; linarith)
    omega
  refine ⟨r, f, hr, hrk, hf, hstep, hp0, hp1, fun hrk' j hj => ?_⟩
  have hex : ∑ j ∈ Finset.range r, (d j - 1) ≤
      ((2 - Real.sqrt 3) / (Real.sqrt 3 - 1)) * (ℓ ^ 2 + 3 * ℓ + 2 - 2 * (n : ℝ)) -
        ((k : ℝ) - ℓ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hrR : (r : ℝ) = (k : ℝ) := by exact_mod_cast hrk'
    have h1 : (2 - Real.sqrt 3) * U ≤
        ((2 - Real.sqrt 3) / (Real.sqrt 3 - 1)) * (ℓ ^ 2 + 3 * ℓ + 2 - 2 * (n : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hUE (show 0 ≤ 2 - Real.sqrt 3 by linarith)
      linarith
    linarith
  have hlt := link_length_lt_sqrt3 hE hδ hex
  have hsingle : d j - 1 ≤ ∑ j ∈ Finset.range r, (d j - 1) :=
    Finset.single_le_sum (f := fun j => d j - 1)
      (fun i hi => sub_nonneg.mpr (hest i hi).1) (Finset.mem_range.mpr hj)
  simp only [hd] at hsingle hlt
  linarith
lemma unitVec_eq {t x c s : ℝ} (h : degToRad t = x) (hc : Real.cos x = c) (hs : Real.sin x = s) :
    unitVec t = !₂[c, s] := by
  rw [unitVec, h, hc, hs]
lemma unitVec_0 : unitVec 0 = !₂[1, 0] :=
  unitVec_eq (x := 0) (by simp [degToRad]) Real.cos_zero Real.sin_zero
lemma unitVec_60 : unitVec 60 = !₂[1 / 2, Real.sqrt 3 / 2] :=
  unitVec_eq (x := Real.pi / 3) (by unfold degToRad; ring) Real.cos_pi_div_three
    Real.sin_pi_div_three
lemma unitVec_120 : unitVec 120 = !₂[-(1 / 2), Real.sqrt 3 / 2] :=
  unitVec_eq (x := Real.pi - Real.pi / 3) (by unfold degToRad; ring)
    (by rw [Real.cos_pi_sub, Real.cos_pi_div_three])
    (by rw [Real.sin_pi_sub, Real.sin_pi_div_three])
lemma unitVec_240 : unitVec 240 = !₂[-(1 / 2), -(Real.sqrt 3 / 2)] :=
  unitVec_eq (x := Real.pi / 3 + Real.pi) (by unfold degToRad; ring)
    (by rw [Real.cos_add_pi, Real.cos_pi_div_three])
    (by rw [Real.sin_add_pi, Real.sin_pi_div_three])
lemma unitVec_neg60 : unitVec (-60) = !₂[1 / 2, -(Real.sqrt 3 / 2)] :=
  unitVec_eq (x := -(Real.pi / 3)) (by unfold degToRad; ring)
    (by rw [Real.cos_neg, Real.cos_pi_div_three])
    (by rw [Real.sin_neg, Real.sin_pi_div_three])
lemma unitVec_neg120 : unitVec (-120) = !₂[-(1 / 2), -(Real.sqrt 3 / 2)] :=
  unitVec_eq (x := -(Real.pi - Real.pi / 3)) (by unfold degToRad; ring)
    (by rw [Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three])
    (by rw [Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three])
def triDir : Fin 3 → ZMod 6 := ![0, 2, 4]
noncomputable def triE : Fin 3 → P2 :=
  ![!₂[1, 0], !₂[-(1 / 2), Real.sqrt 3 / 2], !₂[-(1 / 2), -(Real.sqrt 3 / 2)]]
lemma triE_unit (a : Fin 3) : triE a = unitVec (60 * ((triDir a).val : ℝ) + 0) := by
  have h0 : 60 * ((triDir 0).val : ℝ) + 0 = 0 := by
    rw [show (triDir 0).val = 0 from rfl]; norm_num
  have h1 : 60 * ((triDir 1).val : ℝ) + 0 = 120 := by
    rw [show (triDir 1).val = 2 from rfl]; norm_num
  have h2 : 60 * ((triDir 2).val : ℝ) + 0 = 240 := by
    rw [show (triDir 2).val = 4 from rfl]; norm_num
  fin_cases a
  · exact (unitVec_0.symm).trans (congrArg unitVec h0.symm)
  · exact (unitVec_120.symm).trans (congrArg unitVec h1.symm)
  · exact (unitVec_240.symm).trans (congrArg unitVec h2.symm)
lemma tri_coords (L : ℝ) (a : Fin 3) (z : P2) :
    det2 (triE a) (z - corner L a) = sideHeight L a z ∧
    dot2 (triE a) (z - corner L a) = sideCoord L a z := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases a
  · change det2 !₂[1, 0] (z - triV0) = z 1 ∧ dot2 !₂[1, 0] (z - triV0) = z 0
    constructor <;> simp [triV0, det2, dot2]
  · change det2 !₂[-(1 / 2), Real.sqrt 3 / 2] (z - triV1 L) =
        (Real.sqrt 3 * (L - z 0) - z 1) / 2 ∧
      dot2 !₂[-(1 / 2), Real.sqrt 3 / 2] (z - triV1 L) = ((L - z 0) + Real.sqrt 3 * z 1) / 2
    simp only [triV1, det2, dot2, p2_sub_zero, p2_sub_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> ring
  · change det2 !₂[-(1 / 2), -(Real.sqrt 3 / 2)] (z - triV2 L) =
        (Real.sqrt 3 * z 0 - z 1) / 2 ∧
      dot2 !₂[-(1 / 2), -(Real.sqrt 3 / 2)] (z - triV2 L) = L - (z 0 + Real.sqrt 3 * z 1) / 2
    simp only [triV2, det2, dot2, p2_sub_zero, p2_sub_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · ring
    · linear_combination (L / 4) * hs3
lemma tri_area (L : ℝ) : ∑ a, det2 (corner L a) (triE a) = L * (Real.sqrt 3 / 2) := by
  have h0 : det2 (corner L 0) (triE 0) = 0 := by
    change det2 triV0 !₂[1, 0] = 0
    simp [triV0, det2]
  have h1 : det2 (corner L 1) (triE 1) = L * (Real.sqrt 3 / 2) := by
    change det2 (triV1 L) !₂[-(1 / 2), Real.sqrt 3 / 2] = _
    simp [triV1, det2]
  have h2 : det2 (corner L 2) (triE 2) = 0 := by
    change det2 (triV2 L) !₂[-(1 / 2), -(Real.sqrt 3 / 2)] = 0
    simp only [triV2, det2, vec2_zero, vec2_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [Fin.sum_univ_three, h0, h1, h2, zero_add, add_zero]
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
theorem walls_triangle (hCB : ChainBound) {k : ℕ} [NeZero (3 * k)] (hk3 : 3 ≤ k) {ℓ : ℝ}
    (hδ : 0 < (k : ℝ) - ℓ) (hδ4 : (k : ℝ) - ℓ < 1 / 4)
    {p : Fin (triNum k - 1) → P2}
    (hE : ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((triNum k - 1 : ℕ) : ℝ) < 2)
    (hmem : ∀ i, p i ∈ eqTriHalf ℓ) (hsep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hcor : ∀ c, ∃ i, p i = corner ℓ c)
    (hcard : ∀ t, (sideList ℓ p t).card = k + 1) :
    ∃ W : Walls (3 * k), W.n = triNum k - 1 ∧ W.θ = 0 ∧
      (∃ K : Set P2, Convex ℝ K ∧ (∀ i, W.q i ∈ K) ∧ ∀ z ∈ K, ∃ i, dist z (W.q i) < 1) ∧
      ∀ (i : ZMod (3 * k)) (a : Fin 3), a.val = i.val / k → (W.p i).2 = triDir a := by
  have hkr : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hℓ1 : 1 ≤ ℓ := by linarith
  have h2T := two_mul_triNum k
  have hT : 10 ≤ triNum k := by
    have : 4 * 5 ≤ (k + 1) * (k + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hchain : ∀ t : Fin 3, ∃ f : ℕ → Fin (triNum k - 1),
      (∀ i, i ∈ sideList ℓ p t ↔ ∃ j ≤ k, f j = i) ∧
      (∀ j < k, sideCoord ℓ t (p (f j)) < sideCoord ℓ t (p (f (j + 1)))) ∧
      p (f 0) = corner ℓ t ∧ p (f k) = corner ℓ (t + 1) ∧
      (∀ j < k, dist (p (f j)) (p (f (j + 1))) < Real.sqrt 3) := by
    intro t
    obtain ⟨r, f, hr, _, hf, hstep, h0, h1, hd⟩ :=
      side_chain hCB hk3 hδ hδ4 hE hmem hsep hcor t
    obtain rfl : k = r := by rw [hcard t] at hr; omega
    exact ⟨f, hf, hstep, h0, h1, hd rfl⟩
  choose v hv hstep h0 h1 hd using hchain
  have hmemS : ∀ a, ∀ j ≤ k, v a j ∈ sideList ℓ p a := fun a j hj => (hv a _).mpr ⟨j, hj, rfl⟩
  have hnext : ∀ a a' : Fin 3, a'.val = (a.val + 1) % 3 → a' = a + 1 := fun a a' h =>
    Fin.ext (by rw [h, Fin.val_add]; rfl)
  refine walls_of_sides (s := 3) (k := k) (by omega) p (eqTriHalf ℓ) (convex_eqTriHalf ℓ) hmem
    hsep (isSaturated_eqTri (by omega) (by linarith) p hmem hsep hE)
    (triPatchDarts k) ?_ (k + 3)
    (fun R hR => (shifted_stdTriangle_sub_and_disj k R hR).1)
    (fun R hR => (shifted_stdTriangle_sub_and_disj k R hR).2)
    ?_ (triPatchBdyFun k) (triPatch_tail_inj k) (triPatchBdyFun_mem k) ?_ (triPatch_next k)
    triDir ?_ (fun _ => 2) (fun _ => le_rfl) (by simp) ?_ 0 (corner ℓ) triE triE_unit ?_
    ℓ (by linarith) v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd ?_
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
    have h6 : 6 * (triNum k - 1) + 6 = 3 * ((k + 1) * (k + 2)) := by rw [← h2T]; omega
    nlinarith
  · intro x hx hx'
    refine ⟨(triPatchBdyEquiv k).symm ⟨x, hx, hx'⟩, ?_⟩
    exact congrArg Subtype.val ((triPatchBdyEquiv k).apply_symm_apply ⟨x, hx, hx'⟩)
  · intro i a ha
    have hi := i.isLt
    have hk0 : 0 < k := by omega
    have h1' : i.val / k < 1 ↔ i.val < 1 * k := Nat.div_lt_iff_lt_mul hk0
    have h2' : i.val / k < 2 ↔ i.val < 2 * k := Nat.div_lt_iff_lt_mul hk0
    have h3 := a.isLt
    unfold triPatchBdyFun
    split_ifs with c1 c2
    · obtain rfl : a = 0 := Fin.ext (by
        have := h1'.mpr (by omega); rw [ha, Fin.val_zero]; omega)
      rfl
    · obtain rfl : a = 1 := Fin.ext (by
        have e1 : ¬ i.val / k < 1 := fun h => by have := h1'.mp h; omega
        have := h2'.mpr c2
        rw [ha, Fin.val_one]; omega)
      rfl
    · obtain rfl : a = 2 := Fin.ext (by
        have e2 : ¬ i.val / k < 2 := fun h => c2 (h2'.mp h)
        rw [Fin.val_two]; omega)
      rfl
  · intro a a' h
    rw [hnext a a' h]
    fin_cases a <;> decide
  · intro a z hz
    rw [(tri_coords ℓ a z).1]
    rcases (mem_eqTriHalf_iff_heights z).mp hz with ⟨z0, z1, z2⟩
    fin_cases a <;> assumption
  · intro a
    rw [(tri_coords ℓ a _).2, h0]; exact (sideCoord_corner ℓ a).1
  · intro a
    rw [(tri_coords ℓ a _).2, h1]; exact (sideCoord_corner ℓ a).2
  · intro a
    rw [(tri_coords ℓ a _).1, h0]
    have := turnSide_one ℓ a (corner ℓ (0 + a))
    rw [turnSide_corner, zero_add] at this
    exact this.symm
  · intro a
    rw [(tri_coords ℓ a _).1, h1]
    have := turnSide_one ℓ a (corner ℓ (1 + a))
    rw [turnSide_corner, add_comm] at this
    exact this.symm
  · intro a j hj
    rw [(tri_coords ℓ a _).2, (tri_coords ℓ a _).2]
    exact hstep a j hj
  · intro a j hj
    rw [(tri_coords ℓ a _).1]
    exact mem_sideList.mp (hmemS a j hj)
  · intro a x hx
    rw [(tri_coords ℓ a _).1] at hx
    exact (hv a x).mp (mem_sideList.mpr hx)
  · intro a a' h
    rw [hnext a a' h]
    exact eq_of_pos_eq hsep (by rw [h1, h0])
  · intro a a' j j' hj hj' h
    by_contra hne
    have key : ∀ (b : Fin 3) (i i' : ℕ), i < k → i' ≤ k → v b i = v (b + 1) i' → False := by
      intro b i i' hi hi' hb
      have hbne : b ≠ b + 1 := (by decide : ∀ b : Fin 3, b ≠ b + 1) b
      obtain ⟨c, hc, hc1, hc2⟩ := on_two_sides hℓ1 hmem hsep hcor hbne
        (hmemS b i hi.le) (hb ▸ hmemS (b + 1) i' hi')
      have hcb : c = b + 1 := (by decide : ∀ b c : Fin 3, (c = b ∨ c = b + 1) →
        (c = b + 1 ∨ c = b + 1 + 1) → c = b + 1) b c hc1 hc2
      have h1' : v b i = v b k := eq_of_pos_eq hsep (by rw [hc, h1, hcb])
      have := eq_of_step_lt (g := fun j => sideCoord ℓ b (p (v b j))) (hstep b) hi.le le_rfl
        (by simp only [h1'])
      omega
    have hcase : a' = a + 1 ∨ a = a' + 1 := by
      clear h
      revert a a'; decide
    rcases hcase with rfl | rfl
    · exact key a j j' hj hj'.le h
    · exact key a' j' j hj' hj.le h.symm
  · rw [tri_area]
    have hs : (4 / Real.sqrt 3) * (ℓ / 2 * (ℓ * (Real.sqrt 3 / 2))) = ℓ ^ 2 := by
      have : Real.sqrt 3 ≠ 0 := by positivity
      field_simp
      ring
    rw [hs]
    push_cast
    linarith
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
    !₂[-(1 / 2), -(Real.sqrt 3 / 2)]]
noncomputable def rhO (L : ℝ) : Fin 4 → P2 :=
  ![triV0, reflectY (triV2 L), triV1 L, triV2 L]
lemma rhE_unit (a : Fin 4) :
    rhE a = unitVec (60 * (((![1, 3, 4, 0] : Fin 4 → ZMod 6) a).val : ℝ) + (-120)) := by
  have h0 : 60 * (((![1, 3, 4, 0] : Fin 4 → ZMod 6) 0).val : ℝ) + (-120) = -60 := by
    rw [show ((![1, 3, 4, 0] : Fin 4 → ZMod 6) 0).val = 1 from rfl]; norm_num
  have h1 : 60 * (((![1, 3, 4, 0] : Fin 4 → ZMod 6) 1).val : ℝ) + (-120) = 60 := by
    rw [show ((![1, 3, 4, 0] : Fin 4 → ZMod 6) 1).val = 3 from rfl]; norm_num
  have h2 : 60 * (((![1, 3, 4, 0] : Fin 4 → ZMod 6) 2).val : ℝ) + (-120) = 120 := by
    rw [show ((![1, 3, 4, 0] : Fin 4 → ZMod 6) 2).val = 4 from rfl]; norm_num
  have h3 : 60 * (((![1, 3, 4, 0] : Fin 4 → ZMod 6) 3).val : ℝ) + (-120) = -120 := by
    rw [show ((![1, 3, 4, 0] : Fin 4 → ZMod 6) 3).val = 0 from rfl]; norm_num
  fin_cases a
  · exact (unitVec_neg60.symm).trans (congrArg unitVec h0.symm)
  · exact (unitVec_60.symm).trans (congrArg unitVec h1.symm)
  · exact (unitVec_120.symm).trans (congrArg unitVec h2.symm)
  · exact (unitVec_neg120.symm).trans (congrArg unitVec h3.symm)
lemma rh_upper (L : ℝ) (z : P2) :
    (det2 (rhE 2) (z - rhO L 2) = sideHeight L 1 z ∧
      dot2 (rhE 2) (z - rhO L 2) = sideCoord L 1 z) ∧
    (det2 (rhE 3) (z - rhO L 3) = sideHeight L 2 z ∧
      dot2 (rhE 3) (z - rhO L 3) = sideCoord L 2 z) :=
  ⟨tri_coords L 1 z, tri_coords L 2 z⟩
lemma rh_lower (L : ℝ) (z : P2) :
    (det2 (rhE 0) (reflectY z - rhO L 0) = sideHeight L 2 z ∧
      dot2 (rhE 0) (reflectY z - rhO L 0) = L - sideCoord L 2 z) ∧
    (det2 (rhE 1) (reflectY z - rhO L 1) = sideHeight L 1 z ∧
      dot2 (rhE 1) (reflectY z - rhO L 1) = L - sideCoord L 1 z) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have r0 : (reflectY z) 0 = z 0 := rfl
  have r1 : (reflectY z) 1 = -(z 1) := rfl
  constructor
  · change det2 !₂[1 / 2, -(Real.sqrt 3 / 2)] (reflectY z - triV0) =
        (Real.sqrt 3 * z 0 - z 1) / 2 ∧
      dot2 !₂[1 / 2, -(Real.sqrt 3 / 2)] (reflectY z - triV0) =
        L - (L - (z 0 + Real.sqrt 3 * z 1) / 2)
    simp only [triV0, det2, dot2, p2_sub_zero, p2_sub_one, r0, r1,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> ring
  · change det2 !₂[1 / 2, Real.sqrt 3 / 2] (reflectY z - reflectY (triV2 L)) =
        (Real.sqrt 3 * (L - z 0) - z 1) / 2 ∧
      dot2 !₂[1 / 2, Real.sqrt 3 / 2] (reflectY z - reflectY (triV2 L)) =
        L - ((L - z 0) + Real.sqrt 3 * z 1) / 2
    have o0 : (reflectY (triV2 L)) 0 = L / 2 := rfl
    have o1 : (reflectY (triV2 L)) 1 = -(L * Real.sqrt 3 / 2) := rfl
    simp only [det2, dot2, p2_sub_zero, p2_sub_one, r0, r1, o0, o1,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · ring
    · linear_combination (L / 4) * hs3
lemma reflectY_reflectY (z : P2) : reflectY (reflectY z) = z := by
  apply p2_ext <;> simp [reflectY]
lemma dist_reflectY (a b : P2) : dist (reflectY a) (reflectY b) = dist a b := by
  have : dist (reflectY a) (reflectY b) ^ 2 = dist a b ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]; simp only [reflectY, vec2_zero, vec2_one]; ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp this
lemma convex_rhombusHalf (L : ℝ) : Convex ℝ (rhombusHalf L) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  obtain rfl : b = 1 - a := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · nlinarith [mul_nonneg ha x1, mul_nonneg hb y1]
  · nlinarith [mul_nonneg ha x2, mul_nonneg hb y2]
  · nlinarith [mul_nonneg ha x3, mul_nonneg hb y3]
  · nlinarith [mul_nonneg ha x4, mul_nonneg hb y4]
lemma rh_area (L : ℝ) : ∑ a, det2 (rhO L a) (rhE a) = L * Real.sqrt 3 := by
  have h0 : det2 (rhO L 0) (rhE 0) = 0 := by
    change det2 triV0 !₂[1 / 2, -(Real.sqrt 3 / 2)] = 0
    simp [triV0, det2]
  have h1 : det2 (rhO L 1) (rhE 1) = L * Real.sqrt 3 / 2 := by
    change det2 (reflectY (triV2 L)) !₂[1 / 2, Real.sqrt 3 / 2] = _
    have o0 : (reflectY (triV2 L)) 0 = L / 2 := rfl
    have o1 : (reflectY (triV2 L)) 1 = -(L * Real.sqrt 3 / 2) := rfl
    simp only [det2, o0, o1, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h2 : det2 (rhO L 2) (rhE 2) = L * Real.sqrt 3 / 2 := by
    change det2 (triV1 L) !₂[-(1 / 2), Real.sqrt 3 / 2] = _
    simp only [triV1, det2, vec2_zero, vec2_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h3 : det2 (rhO L 3) (rhE 3) = 0 := by
    change det2 (triV2 L) !₂[-(1 / 2), -(Real.sqrt 3 / 2)] = 0
    simp only [triV2, det2, vec2_zero, vec2_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  ring
lemma reflected_config {N n : ℕ} {ℓ : ℝ} {p : Fin N → P2}
    (hmem : ∀ i, p i ∈ eqTriHalf ℓ) (hsep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hn : n + (sideList ℓ p 0).card = 2 * N) :
    ∃ (q : Fin n → P2) (ι μ : Fin N → Fin n),
      Function.Injective ι ∧ Function.Injective μ ∧
      (∀ a, q (ι a) = p a) ∧ (∀ a, a ∉ sideList ℓ p 0 → q (μ a) = reflectY (p a)) ∧
      (∀ a ∈ sideList ℓ p 0, μ a = ι a) ∧ (∀ a b, ι a = μ b → a = b ∧ b ∈ sideList ℓ p 0) ∧
      (∀ x, (∃ a, x = ι a) ∨ ∃ a, a ∉ sideList ℓ p 0 ∧ x = μ a) ∧
      (∀ x, q x ∈ rhombusHalf ℓ) ∧ (∀ x y, x ≠ y → 1 ≤ dist (q x) (q y)) := by
  classical
  set S := sideList ℓ p 0 with hS
  let T := Fin N ⊕ { a : Fin N // a ∉ S }
  have hcardT : Fintype.card T = n := by
    have h1 : Fintype.card { a : Fin N // a ∉ S } = N - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have h2 : S.card ≤ N := by
      simpa using Finset.card_le_univ S
    rw [Fintype.card_sum, Fintype.card_fin, h1]
    omega
  let e : T ≃ Fin n := Fintype.equivFinOfCardEq hcardT
  let Q : T → P2 := Sum.elim p fun b => reflectY (p b.1)
  let ι : Fin N → Fin n := fun a => e (Sum.inl a)
  let μ : Fin N → Fin n := fun a => if h : a ∈ S then ι a else e (Sum.inr ⟨a, h⟩)
  have hQ : ∀ t, Q (e.symm (e t)) = Q t := fun t => by rw [e.symm_apply_apply]
  have hμS : ∀ a ∈ S, μ a = ι a := fun a ha => dif_pos ha
  have hμN : ∀ a (ha : a ∉ S), μ a = e (Sum.inr ⟨a, ha⟩) := fun a ha => dif_neg ha
  have hιμ : ∀ a b, ι a = μ b → a = b ∧ b ∈ S := by
    intro a b h
    by_cases hb : b ∈ S
    · rw [hμS b hb] at h
      exact ⟨Sum.inl.inj (e.injective h), hb⟩
    · rw [hμN b hb] at h
      exact absurd (e.injective h) Sum.inl_ne_inr
  have hhigh : ∀ a, a ∉ S → 1 / 2 ≤ (p a) 1 := by
    intro a ha
    by_contra h
    exact ha (mem_sideList.mpr (not_le.mp h))
  have hmix : ∀ (a : Fin N) (b : { a : Fin N // a ∉ S }), 1 ≤ dist (p a) (reflectY (p b.1)) := by
    intro a b
    have hb := hhigh _ b.2
    by_cases h : a = b.1
    · rw [h, dist_self_reflectY (hmem _).1]; linarith
    · exact le_trans (hsep _ _ h) (dist_reflectY_ge_of_nonneg (hmem _).1 (hmem _).1)
  refine ⟨fun x => Q (e.symm x), ι, μ, fun a b h => Sum.inl.inj (e.injective h), ?_,
    fun a => hQ _, fun a ha => by simp only [hμN a ha]; exact hQ _, hμS, hιμ, ?_, ?_, ?_⟩
  · intro a b h
    by_cases ha : a ∈ S
    · rw [hμS a ha] at h; exact (hιμ a b h).1
    by_cases hb : b ∈ S
    · rw [hμS b hb] at h; exact (hιμ b a h.symm).1.symm
    rw [hμN a ha, hμN b hb] at h
    exact congrArg Subtype.val (Sum.inr.inj (e.injective h))
  · intro x
    obtain ⟨t, rfl⟩ := e.surjective x
    rcases t with a | ⟨a, ha⟩
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨a, ha, (hμN a ha).symm⟩
  · intro x
    change Q (e.symm x) ∈ rhombusHalf ℓ
    rcases e.symm x with a | b
    · exact (reflectY_mem_rhombus (hmem a)).1
    · exact (reflectY_mem_rhombus (hmem b.1)).2
  · intro x y hxy
    have hne : e.symm x ≠ e.symm y := e.symm.injective.ne hxy
    change 1 ≤ dist (Q (e.symm x)) (Q (e.symm y))
    revert hne
    generalize e.symm x = s
    generalize e.symm y = t
    intro hne
    rcases s with a | b <;> rcases t with c | d
    · exact hsep a c fun h => hne (congrArg _ h)
    · exact hmix a d
    · rw [dist_comm]; exact hmix c b
    · change 1 ≤ dist (reflectY (p b.1)) (reflectY (p d.1))
      rw [dist_reflectY]
      exact hsep _ _ fun h => hne (congrArg _ (Subtype.ext h))
theorem walls_rhombus (hCB : ChainBound) {k : ℕ} [NeZero (4 * k)] (hk3 : 3 ≤ k) {ℓ : ℝ}
    (hδ : 0 < (k : ℝ) - ℓ) (hδ4 : (k : ℝ) - ℓ < 1 / 4)
    {p : Fin (triNum k - 1) → P2}
    (hE : ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((triNum k - 1 : ℕ) : ℝ) < 2)
    (hmem : ∀ i, p i ∈ eqTriHalf ℓ) (hsep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hcor : ∀ c, ∃ i, p i = corner ℓ c)
    (hC0 : (sideList ℓ p 0).card = k)
    (hC1 : (sideList ℓ p 1).card = k + 1) (hC2 : (sideList ℓ p 2).card = k + 1) :
    ∃ W : Walls (4 * k), W.n = (k + 1) ^ 2 - 1 ∧ W.θ = -120 ∧
      (∃ K : Set P2, Convex ℝ K ∧ (∀ i, W.q i ∈ K) ∧ ∀ z ∈ K, ∃ i, dist z (W.q i) < 1) ∧
      ∀ (i : ZMod (4 * k)) (a : Fin 4), a.val = i.val / k →
        (W.p i).2 = (![1, 3, 4, 0] : Fin 4 → ZMod 6) a := by
  have hkr : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hℓ1 : 1 ≤ ℓ := by linarith
  have h2T := two_mul_triNum k
  have hT : 10 ≤ triNum k := by
    have : 4 * 5 ≤ (k + 1) * (k + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hTk : k + 1 ≤ triNum k := by
    have : (k + 1) * 2 ≤ (k + 1) * (k + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsur := rhombus_reflection_surplus hk3 hδ hδ4
  dsimp only at hsur
  obtain ⟨hN', _, hE0⟩ := hsur
  rw [hN'] at hE0
  obtain ⟨n, hn⟩ : ∃ n, n = (k + 1) ^ 2 - 1 := ⟨_, rfl⟩
  rw [← hn] at hE0 hN'
  have hsq : n + 1 = (k + 1) ^ 2 := by
    have : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hn15 : 15 ≤ n := by
    have : 4 ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hchain : ∀ t : Fin 3, (sideList ℓ p t).card = k + 1 → ∃ f : ℕ → Fin (triNum k - 1),
      (∀ i, i ∈ sideList ℓ p t ↔ ∃ j ≤ k, f j = i) ∧
      (∀ j < k, sideCoord ℓ t (p (f j)) < sideCoord ℓ t (p (f (j + 1)))) ∧
      p (f 0) = corner ℓ t ∧ p (f k) = corner ℓ (t + 1) ∧
      (∀ j < k, dist (p (f j)) (p (f (j + 1))) < Real.sqrt 3) := by
    intro t ht
    obtain ⟨r, f, hr, _, hf, hstep, h0, h1, hd⟩ :=
      side_chain hCB hk3 hδ hδ4 hE hmem hsep hcor t
    obtain rfl : k = r := by omega
    exact ⟨f, hf, hstep, h0, h1, hd rfl⟩
  obtain ⟨f, hf, hfs, hf0, hfk, hfd⟩ := hchain 1 hC1
  obtain ⟨g, hg, hgs, hg0, hgk, hgd⟩ := hchain 2 hC2
  change p (f k) = corner ℓ 2 at hfk
  change p (g k) = corner ℓ 0 at hgk
  obtain ⟨q, ι, μ, ιinj, μinj, hqι, hqμ', hμS, hιμ, hcov, hqmem, hqsep⟩ :=
    reflected_config (n := n) hmem hsep (by rw [hC0, ← hN']; omega)
  have hfS : ∀ j ≤ k, f j ∈ sideList ℓ p 1 := fun j hj => (hf _).mpr ⟨j, hj, rfl⟩
  have hgS : ∀ j ≤ k, g j ∈ sideList ℓ p 2 := fun j hj => (hg _).mpr ⟨j, hj, rfl⟩
  have hflat : ∀ t : Fin 3, t ≠ 0 → ∀ a, a ∈ sideList ℓ p t → a ∈ sideList ℓ p 0 →
      (p a) 1 = 0 := by
    intro t ht a hat ha0
    obtain ⟨c, hc, hc0, _⟩ := on_two_sides hℓ1 hmem hsep hcor (Ne.symm ht) ha0 hat
    rw [hc]
    rcases hc0 with rfl | rfl <;> rfl
  have hqμ : ∀ t : Fin 3, t ≠ 0 → ∀ a, a ∈ sideList ℓ p t → q (μ a) = reflectY (p a) := by
    intro t ht a hat
    by_cases ha : a ∈ sideList ℓ p 0
    · rw [hμS a ha, hqι]
      have h := hflat t ht a hat ha
      apply p2_ext <;> simp [reflectY, h]
    · exact hqμ' a ha
  obtain ⟨v, v0, v1, v2, v3⟩ : ∃ v : Fin 4 → ℕ → Fin n,
      (∀ j, v 0 j = μ (g (k - j))) ∧ (∀ j, v 1 j = μ (f (k - j))) ∧
      (∀ j, v 2 j = ι (f j)) ∧ (∀ j, v 3 j = ι (g j)) :=
    ⟨![fun j => μ (g (k - j)), fun j => μ (f (k - j)), fun j => ι (f j), fun j => ι (g j)],
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have q0 : ∀ j, q (v 0 j) = reflectY (p (g (k - j))) := fun j => by
    rw [v0]; exact hqμ 2 (by decide) _ (hgS _ (by omega))
  have q1 : ∀ j, q (v 1 j) = reflectY (p (f (k - j))) := fun j => by
    rw [v1]; exact hqμ 1 (by decide) _ (hfS _ (by omega))
  have q2 : ∀ j, q (v 2 j) = p (f j) := fun j => by rw [v2, hqι]
  have q3 : ∀ j, q (v 3 j) = p (g j) := fun j => by rw [v3, hqι]
  have hzero : ∀ t : Fin 3, sideHeight ℓ t (corner ℓ t) = 0 ∧
      sideHeight ℓ t (corner ℓ (t + 1)) = 0 := by
    intro t
    constructor
    · have h1 := turnSide_one ℓ t (corner ℓ (0 + t))
      rw [turnSide_corner, zero_add] at h1
      exact h1.symm
    · have h1 := turnSide_one ℓ t (corner ℓ (1 + t))
      rw [turnSide_corner, add_comm] at h1
      exact h1.symm
  have hstart := fun t => (sideCoord_corner ℓ t).1
  have hend := fun t => (sideCoord_corner ℓ t).2
  rw [← hn]
  refine walls_of_sides (s := 4) (k := k) (by omega) q (rhombusHalf ℓ) (convex_rhombusHalf ℓ)
    hqmem hqsep (isSaturated_rhombus (by omega) (by linarith) q hqmem hqsep hE0)
    (rhPatch k) (rhPatch_hex k) (2 * k + 3)
    (fun R hR => (shifted_stdRhombus_sub_and_disj k R hR).1)
    (fun R hR => (shifted_stdRhombus_sub_and_disj k R hR).2)
    ?_ (rhBdyFun k) (rhBdy_tail_inj k) (rhBdy_mem k) (rhBdy_surj k) (rhBdy_next k)
    ![1, 3, 4, 0] (rhBdy_dir k) ![2, 1, 2, 1] (by decide) (by decide) ?_ (-120) (rhO ℓ) rhE
    rhE_unit ?_ ℓ (by linarith) v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [rhPatch, shiftedPatch_card, stdRhombusDarts_card]
    nlinarith
  · intro a a' h
    have : a' = a + 1 := Fin.ext (by rw [h, Fin.val_add]; rfl)
    subst this
    clear h
    revert a; decide
  · intro a z hz
    obtain ⟨z1, z2, z3, z4⟩ := hz
    have hz' : reflectY (reflectY z) = z := reflectY_reflectY z
    have hr0 : (reflectY z) 0 = z 0 := rfl
    have hr1 : (reflectY z) 1 = -(z 1) := rfl
    fin_cases a
    · change 0 ≤ det2 (rhE 0) (z - rhO ℓ 0)
      rw [← hz', (rh_lower ℓ _).1.1]
      simp only [sideHeight, hr0, hr1]; linarith
    · change 0 ≤ det2 (rhE 1) (z - rhO ℓ 1)
      rw [← hz', (rh_lower ℓ _).2.1]
      simp only [sideHeight, hr0, hr1]; linarith
    · change 0 ≤ det2 (rhE 2) (z - rhO ℓ 2)
      rw [(rh_upper ℓ z).1.1]
      simp only [sideHeight]; linarith
    · change 0 ≤ det2 (rhE 3) (z - rhO ℓ 3)
      rw [(rh_upper ℓ z).2.1]
      simp only [sideHeight]; linarith
  · intro a
    fin_cases a
    · change dot2 (rhE 0) (q (v 0 0) - rhO ℓ 0) = 0
      rw [q0, (rh_lower ℓ _).1.2, Nat.sub_zero, hgk]
      exact sub_eq_zero.mpr (hend 2).symm
    · change dot2 (rhE 1) (q (v 1 0) - rhO ℓ 1) = 0
      rw [q1, (rh_lower ℓ _).2.2, Nat.sub_zero, hfk]
      exact sub_eq_zero.mpr (hend 1).symm
    · change dot2 (rhE 2) (q (v 2 0) - rhO ℓ 2) = 0
      rw [q2, (rh_upper ℓ _).1.2, hf0]
      exact hstart 1
    · change dot2 (rhE 3) (q (v 3 0) - rhO ℓ 3) = 0
      rw [q3, (rh_upper ℓ _).2.2, hg0]
      exact hstart 2
  · intro a
    fin_cases a
    · change dot2 (rhE 0) (q (v 0 k) - rhO ℓ 0) = ℓ
      rw [q0, (rh_lower ℓ _).1.2, Nat.sub_self, hg0, hstart, sub_zero]
    · change dot2 (rhE 1) (q (v 1 k) - rhO ℓ 1) = ℓ
      rw [q1, (rh_lower ℓ _).2.2, Nat.sub_self, hf0, hstart, sub_zero]
    · change dot2 (rhE 2) (q (v 2 k) - rhO ℓ 2) = ℓ
      rw [q2, (rh_upper ℓ _).1.2, hfk]
      exact hend 1
    · change dot2 (rhE 3) (q (v 3 k) - rhO ℓ 3) = ℓ
      rw [q3, (rh_upper ℓ _).2.2, hgk]
      exact hend 2
  · intro a
    fin_cases a
    · change det2 (rhE 0) (q (v 0 0) - rhO ℓ 0) = 0
      rw [q0, (rh_lower ℓ _).1.1, Nat.sub_zero, hgk]
      exact (hzero 2).2
    · change det2 (rhE 1) (q (v 1 0) - rhO ℓ 1) = 0
      rw [q1, (rh_lower ℓ _).2.1, Nat.sub_zero, hfk]
      exact (hzero 1).2
    · change det2 (rhE 2) (q (v 2 0) - rhO ℓ 2) = 0
      rw [q2, (rh_upper ℓ _).1.1, hf0]
      exact (hzero 1).1
    · change det2 (rhE 3) (q (v 3 0) - rhO ℓ 3) = 0
      rw [q3, (rh_upper ℓ _).2.1, hg0]
      exact (hzero 2).1
  · intro a
    fin_cases a
    · change det2 (rhE 0) (q (v 0 k) - rhO ℓ 0) = 0
      rw [q0, (rh_lower ℓ _).1.1, Nat.sub_self, hg0]
      exact (hzero 2).1
    · change det2 (rhE 1) (q (v 1 k) - rhO ℓ 1) = 0
      rw [q1, (rh_lower ℓ _).2.1, Nat.sub_self, hf0]
      exact (hzero 1).1
    · change det2 (rhE 2) (q (v 2 k) - rhO ℓ 2) = 0
      rw [q2, (rh_upper ℓ _).1.1, hfk]
      exact (hzero 1).2
    · change det2 (rhE 3) (q (v 3 k) - rhO ℓ 3) = 0
      rw [q3, (rh_upper ℓ _).2.1, hgk]
      exact (hzero 2).2
  · intro a j hj
    have hk1 : k - (j + 1) < k := by omega
    have hk2 : k - (j + 1) + 1 = k - j := by omega
    fin_cases a
    · change dot2 (rhE 0) (q (v 0 j) - rhO ℓ 0) < dot2 (rhE 0) (q (v 0 (j + 1)) - rhO ℓ 0)
      rw [q0, q0, (rh_lower ℓ _).1.2, (rh_lower ℓ _).1.2]
      have := hgs _ hk1
      rw [hk2] at this
      linarith
    · change dot2 (rhE 1) (q (v 1 j) - rhO ℓ 1) < dot2 (rhE 1) (q (v 1 (j + 1)) - rhO ℓ 1)
      rw [q1, q1, (rh_lower ℓ _).2.2, (rh_lower ℓ _).2.2]
      have := hfs _ hk1
      rw [hk2] at this
      linarith
    · change dot2 (rhE 2) (q (v 2 j) - rhO ℓ 2) < dot2 (rhE 2) (q (v 2 (j + 1)) - rhO ℓ 2)
      rw [q2, q2, (rh_upper ℓ _).1.2, (rh_upper ℓ _).1.2]
      exact hfs j hj
    · change dot2 (rhE 3) (q (v 3 j) - rhO ℓ 3) < dot2 (rhE 3) (q (v 3 (j + 1)) - rhO ℓ 3)
      rw [q3, q3, (rh_upper ℓ _).2.2, (rh_upper ℓ _).2.2]
      exact hgs j hj
  · intro a j hj
    have hkj : k - j ≤ k := by omega
    fin_cases a
    · change det2 (rhE 0) (q (v 0 j) - rhO ℓ 0) < 1 / 2
      rw [q0, (rh_lower ℓ _).1.1]
      exact mem_sideList.mp (hgS _ hkj)
    · change det2 (rhE 1) (q (v 1 j) - rhO ℓ 1) < 1 / 2
      rw [q1, (rh_lower ℓ _).2.1]
      exact mem_sideList.mp (hfS _ hkj)
    · change det2 (rhE 2) (q (v 2 j) - rhO ℓ 2) < 1 / 2
      rw [q2, (rh_upper ℓ _).1.1]
      exact mem_sideList.mp (hfS _ hj)
    · change det2 (rhE 3) (q (v 3 j) - rhO ℓ 3) < 1 / 2
      rw [q3, (rh_upper ℓ _).2.1]
      exact mem_sideList.mp (hgS _ hj)
  · intro a x hx
    have up : ∀ t : Fin 3, (t = 1 ∨ t = 2) → sideHeight ℓ t (q x) < 1 / 2 →
        ∃ b ∈ sideList ℓ p t, x = ι b := by
      intro t ht h
      rcases hcov x with ⟨b, rfl⟩ | ⟨b, hb, rfl⟩
      · rw [hqι] at h
        exact ⟨b, mem_sideList.mpr h, rfl⟩
      · rw [hqμ' b hb] at h
        have hb1 : 1 / 2 ≤ (p b) 1 := not_lt.mp fun c => hb (mem_sideList.mpr c)
        have := reflected_point_far_from_upper_sides (hmem b) hb1
        rcases ht with rfl | rfl
        · exact absurd h (not_lt.mpr this.1)
        · exact absurd h (not_lt.mpr this.2)
    have low : ∀ t : Fin 3, (t = 1 ∨ t = 2) → sideHeight ℓ t (reflectY (q x)) < 1 / 2 →
        ∃ b ∈ sideList ℓ p t, x = μ b := by
      intro t ht h
      rcases hcov x with ⟨b, rfl⟩ | ⟨b, hb, rfl⟩
      · rw [hqι] at h
        by_cases hb : b ∈ sideList ℓ p 0
        · refine ⟨b, mem_sideList.mpr (lt_of_le_of_lt ?_ h), (hμS b hb).symm⟩
          have hb0 := (hmem b).1
          have hr0 : (reflectY (p b)) 0 = (p b) 0 := rfl
          have hr1 : (reflectY (p b)) 1 = -((p b) 1) := rfl
          have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
          rcases ht with rfl | rfl <;> simp only [sideHeight, hr0, hr1] <;> linarith
        · have hb1 : 1 / 2 ≤ (p b) 1 := not_lt.mp fun c => hb (mem_sideList.mpr c)
          have := reflected_point_far_from_upper_sides (hmem b) hb1
          rcases ht with rfl | rfl
          · exact absurd h (not_lt.mpr this.1)
          · exact absurd h (not_lt.mpr this.2)
      · rw [hqμ' b hb, reflectY_reflectY] at h
        exact ⟨b, mem_sideList.mpr h, rfl⟩
    fin_cases a
    · change det2 (rhE 0) (q x - rhO ℓ 0) < 1 / 2 at hx
      rw [← reflectY_reflectY (q x), (rh_lower ℓ _).1.1] at hx
      obtain ⟨b, hb, rfl⟩ := low 2 (Or.inr rfl) hx
      obtain ⟨j, hj, rfl⟩ := (hg b).mp hb
      refine ⟨k - j, by omega, ?_⟩
      change v 0 (k - j) = μ (g j)
      rw [v0, show k - (k - j) = j by omega]
    · change det2 (rhE 1) (q x - rhO ℓ 1) < 1 / 2 at hx
      rw [← reflectY_reflectY (q x), (rh_lower ℓ _).2.1] at hx
      obtain ⟨b, hb, rfl⟩ := low 1 (Or.inl rfl) hx
      obtain ⟨j, hj, rfl⟩ := (hf b).mp hb
      refine ⟨k - j, by omega, ?_⟩
      change v 1 (k - j) = μ (f j)
      rw [v1, show k - (k - j) = j by omega]
    · change det2 (rhE 2) (q x - rhO ℓ 2) < 1 / 2 at hx
      rw [(rh_upper ℓ _).1.1] at hx
      obtain ⟨b, hb, rfl⟩ := up 1 (Or.inl rfl) hx
      obtain ⟨j, hj, rfl⟩ := (hf b).mp hb
      exact ⟨j, hj, v2 j⟩
    · change det2 (rhE 3) (q x - rhO ℓ 3) < 1 / 2 at hx
      rw [(rh_upper ℓ _).2.1] at hx
      obtain ⟨b, hb, rfl⟩ := up 2 (Or.inr rfl) hx
      obtain ⟨j, hj, rfl⟩ := (hg b).mp hb
      exact ⟨j, hj, v3 j⟩
  · intro a a' h
    have ha' : a' = a + 1 := Fin.ext (by rw [h, Fin.val_add]; rfl)
    subst ha'
    have hfg : f k = g 0 := eq_of_pos_eq hsep (by rw [hfk, hg0])
    have hC : ∀ c b, p b = corner ℓ c → (c = 0 ∨ c = 1) → μ b = ι b := by
      intro c b hb hc
      refine hμS b (mem_sideList.mpr ?_)
      rw [hb]
      exact (sideHeight_corner hℓ1 _ _).mpr (by simpa using hc)
    fin_cases a
    · change v 0 k = v 1 0
      rw [v0, v1, Nat.sub_self, Nat.sub_zero, hfg]
    · change v 1 k = v 2 0
      rw [v1, v2, Nat.sub_self]
      exact hC 1 _ hf0 (Or.inr rfl)
    · change v 2 k = v 3 0
      rw [v2, v3, hfg]
    · change v 3 k = v 0 0
      rw [v3, v0, Nat.sub_zero]
      exact (hC 0 _ hgk (Or.inl rfl)).symm
  · intro a a' j j' hj hj' h
    have fend : ∀ i ≤ k, p (f i) = corner ℓ 2 → i = k := by
      intro i hi hp
      exact eq_of_step_lt (g := fun j => sideCoord ℓ 1 (p (f j))) hfs hi le_rfl
        (by simp only [hp, hfk])
    have fstart : ∀ i ≤ k, p (f i) = corner ℓ 1 → i = 0 := by
      intro i hi hp
      exact eq_of_step_lt (g := fun j => sideCoord ℓ 1 (p (f j))) hfs hi (Nat.zero_le _)
        (by simp only [hp, hf0])
    have gend : ∀ i ≤ k, p (g i) = corner ℓ 0 → i = k := by
      intro i hi hp
      exact eq_of_step_lt (g := fun j => sideCoord ℓ 2 (p (g j))) hgs hi le_rfl
        (by simp only [hp, hgk])
    have gstart : ∀ i ≤ k, p (g i) = corner ℓ 2 → i = 0 := by
      intro i hi hp
      exact eq_of_step_lt (g := fun j => sideCoord ℓ 2 (p (g j))) hgs hi (Nat.zero_le _)
        (by simp only [hp, hg0])
    have both : ∀ i i' : ℕ, i ≤ k → i' ≤ k → f i = g i' → i = k ∧ i' = 0 := by
      intro i i' hi hi' he
      obtain ⟨c, hc, hc1, hc2⟩ := on_two_sides hℓ1 hmem hsep hcor (s := 1) (t := 2)
        (by decide) (hfS i hi) (he ▸ hgS i' hi')
      have : c = 2 := by
        clear hc
        revert c; decide
      subst this
      exact ⟨fend i hi hc, gstart i' hi' (he ▸ hc)⟩
    have on0f : ∀ i ≤ k, f i ∈ sideList ℓ p 0 → i = 0 := by
      intro i hi h0
      obtain ⟨c, hc, hc1, hc2⟩ := on_two_sides hℓ1 hmem hsep hcor (s := 0) (t := 1)
        (by decide) h0 (hfS i hi)
      have : c = 1 := by
        clear hc
        revert c; decide
      subst this
      exact fstart i hi hc
    have on0g : ∀ i ≤ k, g i ∈ sideList ℓ p 0 → i = k := by
      intro i hi h0
      obtain ⟨c, hc, hc1, hc2⟩ := on_two_sides hℓ1 hmem hsep hcor (s := 0) (t := 2)
        (by decide) h0 (hgS i hi)
      have : c = 0 := by
        clear hc
        revert c; decide
      subst this
      exact gend i hi hc
    have x01 : ∀ i i', i < k → i' < k → v 0 i ≠ v 1 i' := by
      intro i i' hi hi' he
      rw [v0, v1] at he
      have := both (k - i') (k - i) (by omega) (by omega) (μinj he).symm
      omega
    have x02 : ∀ i i', i < k → i' < k → v 0 i ≠ v 2 i' := by
      intro i i' hi hi' he
      rw [v0, v2] at he
      obtain ⟨e1, _⟩ := hιμ _ _ he.symm
      have h1 := both i' (k - i) hi'.le (by omega) e1
      omega
    have x03 : ∀ i i', i < k → i' < k → v 0 i ≠ v 3 i' := by
      intro i i' hi hi' he
      rw [v0, v3] at he
      obtain ⟨e1, e2⟩ := hιμ _ _ he.symm
      have h1 := on0g i' hi'.le (e1 ▸ e2)
      omega
    have x12 : ∀ i i', i < k → i' < k → v 1 i ≠ v 2 i' := by
      intro i i' hi hi' he
      rw [v1, v2] at he
      obtain ⟨e1, e2⟩ := hιμ _ _ he.symm
      have h1 := on0f i' hi'.le (e1 ▸ e2)
      have h2 := on0f (k - i) (by omega) e2
      omega
    have x13 : ∀ i i', i < k → i' < k → v 1 i ≠ v 3 i' := by
      intro i i' hi hi' he
      rw [v1, v3] at he
      obtain ⟨e1, e2⟩ := hιμ _ _ he.symm
      have h1 := both (k - i) i' (by omega) hi'.le e1.symm
      have h2 := on0f (k - i) (by omega) e2
      omega
    have x23 : ∀ i i', i < k → i' < k → v 2 i ≠ v 3 i' := by
      intro i i' hi hi' he
      rw [v2, v3] at he
      have := both i i' hi.le hi'.le (ιinj he)
      omega
    fin_cases a <;> fin_cases a'
    · rfl
    · exact absurd h (x01 _ _ hj hj')
    · exact absurd h (x02 _ _ hj hj')
    · exact absurd h (x03 _ _ hj hj')
    · exact absurd h.symm (x01 _ _ hj' hj)
    · rfl
    · exact absurd h (x12 _ _ hj hj')
    · exact absurd h (x13 _ _ hj hj')
    · exact absurd h.symm (x02 _ _ hj' hj)
    · exact absurd h.symm (x12 _ _ hj' hj)
    · rfl
    · exact absurd h (x23 _ _ hj hj')
    · exact absurd h.symm (x03 _ _ hj' hj)
    · exact absurd h.symm (x13 _ _ hj' hj)
    · exact absurd h.symm (x23 _ _ hj' hj)
    · rfl
  · intro a j hj
    have hk1 : k - (j + 1) < k := by omega
    have hk2 : k - (j + 1) + 1 = k - j := by omega
    fin_cases a
    · change dist (q (v 0 j)) (q (v 0 (j + 1))) < Real.sqrt 3
      rw [q0, q0, dist_reflectY, dist_comm]
      have := hgd _ hk1
      rwa [hk2] at this
    · change dist (q (v 1 j)) (q (v 1 (j + 1))) < Real.sqrt 3
      rw [q1, q1, dist_reflectY, dist_comm]
      have := hfd _ hk1
      rwa [hk2] at this
    · change dist (q (v 2 j)) (q (v 2 (j + 1))) < Real.sqrt 3
      rw [q2, q2]; exact hfd j hj
    · change dist (q (v 3 j)) (q (v 3 (j + 1))) < Real.sqrt 3
      rw [q3, q3]; exact hgd j hj
  · rw [rh_area]
    have hs : (4 / Real.sqrt 3) * (ℓ / 2 * (ℓ * Real.sqrt 3)) = 2 * ℓ ^ 2 := by
      have : Real.sqrt 3 ≠ 0 := by positivity
      field_simp
      ring
    rw [hs]
    push_cast
    linarith
theorem shaped_exists (h : ChainBound) {k : ℕ} [NeZero (3 * k)] [NeZero (4 * k)] {ℓ : ℝ}
    (hk3 : 3 ≤ k) (hδ : 0 < (k : ℝ) - ℓ) (hδ4 : (k : ℝ) - ℓ < 1 / 4)
    (hE : ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((triNum k - 1 : ℕ) : ℝ) < 2)
    (hex0 : ∃ p : Fin (triNum k - 1) → P2,
      (∀ i, p i ∈ eqTriHalf ℓ) ∧ (∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))) :
    (∃ W : Walls (3 * k), W.n = triNum k - 1 ∧ W.θ = 0 ∧
      (∃ K : Set P2, Convex ℝ K ∧ (∀ i, W.q i ∈ K) ∧ ∀ z ∈ K, ∃ i, dist z (W.q i) < 1) ∧
      ∀ (i : ZMod (3 * k)) (a : Fin 3), a.val = i.val / k → (W.p i).2 = triDir a) ∨
    ∃ W : Walls (4 * k), W.n = (k + 1) ^ 2 - 1 ∧ W.θ = -120 ∧
      (∃ K : Set P2, Convex ℝ K ∧ (∀ i, W.q i ∈ K) ∧ ∀ z ∈ K, ∃ i, dist z (W.q i) < 1) ∧
      ∀ (i : ZMod (4 * k)) (a : Fin 4), a.val = i.val / k →
        (W.p i).2 = (![1, 3, 4, 0] : Fin 4 → ZMod 6) a := by
  obtain ⟨p0, hmem0, hsep0⟩ := hex0
  have hkr : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hℓ1 : 1 ≤ ℓ := by linarith
  have h2T := two_mul_triNum k
  have hT : 10 ≤ triNum k := by
    have : 4 * 5 ≤ (k + 1) * (k + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨p, i0, i1, i2, hmem, hsep, hi0, hi1, hi2, _⟩ :=
    occupied_counterexample hk3 hδ hδ4 p0 hmem0 hsep0 hE
  have hcor : ∀ c, ∃ i, p i = corner ℓ c := by
    intro c
    fin_cases c
    exacts [⟨i0, hi0⟩, ⟨i1, hi1⟩, ⟨i2, hi2⟩]
  have hlow := all_sideList_lower_bounds (by omega) hℓ1 hmem hsep hi0 hi1 hi2
  dsimp only at hlow
  obtain ⟨⟨l0, l1, l2⟩, p01, p12, p20⟩ := hlow
  have hup : ∀ t, (sideList ℓ p t).card ≤ k + 1 := by
    intro t
    obtain ⟨r, _, hr, hrk, _⟩ := side_chain h hk3 hδ hδ4 hE hmem hsep hcor t
    omega
  have hEeq : ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((triNum k - 1 : ℕ) : ℝ) =
      2 - (2 * (k : ℝ) + 3) * ((k : ℝ) - ℓ) + ((k : ℝ) - ℓ) ^ 2 := by
    have hcast : ((triNum k - 1 : ℕ) : ℝ) = (triNum k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : (2 : ℝ) * (triNum k : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 2) := by exact_mod_cast h2T
    rw [hcast]
    linear_combination -h2
  have hcount := counts_arithmetic hk3 hδ hδ4 hEeq (hup 0) (hup 1) (hup 2) l0 l1 l2 p01 p12 p20
  obtain ⟨c0, c1, c2, n0, n1, n2⟩ := hcount
  by_cases hall : ∀ t, (sideList ℓ p t).card = k + 1
  · exact Or.inl <| walls_triangle h hk3 hδ hδ4 hE hmem hsep hcor hall
  have hex : ∃ t : Fin 3, (sideList ℓ p t).card = k ∧ (sideList ℓ p (1 + t)).card = k + 1 ∧
      (sideList ℓ p (2 + t)).card = k + 1 := by
    obtain ⟨t, ht⟩ := not_forall.mp hall
    fin_cases t
    · have hk0 : (sideList ℓ p 0).card = k := c0.resolve_right ht
      exact ⟨0, hk0, (n0 hk0).1, (n0 hk0).2⟩
    · have hk1 : (sideList ℓ p 1).card = k := c1.resolve_right ht
      exact ⟨1, hk1, (n1 hk1).2, (n1 hk1).1⟩
    · have hk2 : (sideList ℓ p 2).card = k := c2.resolve_right ht
      exact ⟨2, hk2, (n2 hk2).1, (n2 hk2).2⟩
  obtain ⟨t, h0, h1, h2⟩ := hex
  have hrot : ∀ s, sideList ℓ (fun i => turnSide ℓ t (p i)) s = sideList ℓ p (s + t) := by
    intro s
    ext i
    rw [mem_sideList, mem_sideList, turnSide_height]
  refine Or.inr <| walls_rhombus h hk3 hδ hδ4 (p := fun i => turnSide ℓ t (p i)) hE
    (fun i => turnSide_mem t (hmem i))
    (fun i j hij => by rw [turnSide_dist]; exact hsep i j hij) (fun c => ?_) ?_ ?_ ?_
  · obtain ⟨i, hi⟩ := hcor (c + t)
    exact ⟨i, by rw [hi]; exact turnSide_corner ℓ t c⟩
  · rw [hrot, zero_add]; exact h0
  · rw [hrot]; exact h1
  · rw [hrot]; exact h2
end ErdosOler.Disk
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open ErdosOler.M2
variable {n : ℕ}
def ClosedTri (A B C p : P2) : Prop :=
  0 ≤ det2 (B - A) (p - A) ∧ 0 ≤ det2 (C - B) (p - B) ∧ 0 ≤ det2 (A - C) (p - C)
lemma closedTri_cycle (A B C p : P2) : ClosedTri B C A p ↔ ClosedTri A B C p := by
  unfold ClosedTri
  tauto
lemma closedTri_canonTri (q : Fin n → P2) (a b c : Fin n) (p : P2) :
    ClosedTri (q (canonTri a b c).1) (q (canonTri a b c).2.1) (q (canonTri a b c).2.2) p ↔
      ClosedTri (q a) (q b) (q c) p := by
  unfold canonTri
  split_ifs
  · rfl
  · exact closedTri_cycle _ _ _ _
  · exact (closedTri_cycle _ _ _ _).symm
lemma det2_sides_sum (A B C p : P2) :
    det2 (B - A) (p - A) + det2 (C - B) (p - B) + det2 (A - C) (p - C) =
      det2 (B - A) (C - A) := by
  simp only [det2, PiLp.sub_apply]
  ring
lemma det2_bary (A B C p : P2) (i : Fin 2) :
    det2 (B - A) (C - A) * p i = det2 (C - B) (p - B) * A i +
      det2 (A - C) (p - C) * B i + det2 (B - A) (p - A) * C i := by
  fin_cases i <;> simp only [det2, PiLp.sub_apply, Fin.zero_eta, Fin.mk_one] <;> ring
lemma closedTri_cover_inner {A B C X p : P2}
    (h1 : 0 < det2 (B - A) (X - A)) (h2 : 0 < det2 (C - B) (X - B))
    (h3 : 0 < det2 (A - C) (X - C)) (hp : ClosedTri A B C p) :
    ClosedTri A B X p ∨ ClosedTri B C X p ∨ ClosedTri C A X p := by
  have key : det2 (C - B) (X - B) * det2 (A - X) (p - X) +
      det2 (A - C) (X - C) * det2 (B - X) (p - X) +
      det2 (B - A) (X - A) * det2 (C - X) (p - X) = 0 := by
    simp only [det2, PiLp.sub_apply]
    ring
  have e1 : det2 (X - B) (p - B) = -det2 (B - X) (p - X) := by
    simp only [det2, PiLp.sub_apply]
    ring
  have e2 : det2 (X - C) (p - C) = -det2 (C - X) (p - X) := by
    simp only [det2, PiLp.sub_apply]
    ring
  have e3 : det2 (X - A) (p - A) = -det2 (A - X) (p - X) := by
    simp only [det2, PiLp.sub_apply]
    ring
  obtain ⟨p1, p2, p3⟩ := hp
  unfold ClosedTri
  rw [e1, e2, e3]
  set a := det2 (A - X) (p - X)
  set b := det2 (B - X) (p - X)
  set c := det2 (C - X) (p - X)
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb <;>
    rcases le_or_gt 0 c with hc | hc
  · have hb0 : b = 0 := by
      nlinarith [mul_nonneg h2.le ha, mul_nonneg h1.le hc, mul_nonneg h3.le hb]
    exact Or.inl ⟨p1, by linarith, ha⟩
  · exact Or.inr (Or.inl ⟨p2, by linarith, hb⟩)
  · exact Or.inl ⟨p1, by linarith, ha⟩
  · exact Or.inl ⟨p1, by linarith, ha⟩
  · exact Or.inr (Or.inr ⟨p3, by linarith, hc⟩)
  · exact Or.inr (Or.inl ⟨p2, by linarith, hb⟩)
  · exact Or.inr (Or.inr ⟨p3, by linarith, hc⟩)
  · nlinarith [mul_neg_of_pos_of_neg h2 ha, mul_neg_of_pos_of_neg h3 hb,
      mul_neg_of_pos_of_neg h1 hc]
lemma closedTri_cover_side {A B C X p : P2} (hs : 0 < det2 (B - A) (C - A))
    (h1 : det2 (B - A) (X - A) = 0) (h2 : 0 < det2 (C - B) (X - B))
    (h3 : 0 < det2 (A - C) (X - C)) (hp : ClosedTri A B C p) :
    ClosedTri B C X p ∨ ClosedTri C A X p := by
  have hsum := det2_sides_sum A B C X
  have ka : det2 (B - A) (C - A) * det2 (A - X) (p - X) =
      -(det2 (A - C) (X - C) * det2 (B - A) (p - A)) := by
    have : det2 (B - A) (C - A) * det2 (A - X) (p - X) =
        -(det2 (A - C) (X - C) * det2 (B - A) (p - A)) +
          det2 (B - A) (X - A) * det2 (A - C) (p - C) := by
      simp only [det2, PiLp.sub_apply]
      ring
    rw [this, h1, zero_mul, add_zero]
  have kb : det2 (B - A) (C - A) * det2 (B - X) (p - X) =
      det2 (C - B) (X - B) * det2 (B - A) (p - A) := by
    have : det2 (B - A) (C - A) * det2 (B - X) (p - X) =
        det2 (C - B) (X - B) * det2 (B - A) (p - A) -
          det2 (B - A) (X - A) * det2 (C - B) (p - B) := by
      simp only [det2, PiLp.sub_apply]
      ring
    rw [this, h1, zero_mul, sub_zero]
  have e2 : det2 (X - C) (p - C) = -det2 (C - X) (p - X) := by
    simp only [det2, PiLp.sub_apply]
    ring
  have e3 : det2 (X - A) (p - A) = -det2 (A - X) (p - X) := by
    simp only [det2, PiLp.sub_apply]
    ring
  obtain ⟨p1, p2, p3⟩ := hp
  have ha : det2 (A - X) (p - X) ≤ 0 := by
    refine nonpos_of_mul_nonpos_right ?_ hs
    rw [ka]
    exact neg_nonpos.mpr (mul_nonneg h3.le p1)
  have hb : 0 ≤ det2 (B - X) (p - X) := by
    refine nonneg_of_mul_nonneg_right ?_ hs
    rw [kb]
    exact mul_nonneg h2.le p1
  unfold ClosedTri
  rw [e2, e3]
  rcases le_total 0 (det2 (C - X) (p - X)) with hc | hc
  · exact Or.inr ⟨p3, by linarith, hc⟩
  · exact Or.inl ⟨p2, by linarith, hb⟩
lemma openTriPt_sub {A B C X p : P2} (hs : 0 < det2 (B - A) (C - A))
    (hX : ClosedTri A B C X) (h : 0 < det2 (B - A) (X - A)) (hp : openTriPt A B X p) :
    openTriPt A B C p := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := openTriPt_barycentric h hp
  have haff : ∀ U V : P2, det2 U (α • A + β • B + γ • X - V) =
      α * det2 U (A - V) + β * det2 U (B - V) + γ * det2 U (X - V) := by
    intro U V
    have hg : γ = 1 - α - β := by linarith
    simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hg]
    ring
  have z1 : det2 (B - A) (A - A) = 0 := by simp only [det2, PiLp.sub_apply]; ring
  have z2 : det2 (B - A) (B - A) = 0 := by simp only [det2]; ring
  have z3 : det2 (C - B) (A - B) = det2 (B - A) (C - A) := det2_cycle A B C
  have z4 : det2 (C - B) (B - B) = 0 := by simp only [det2, PiLp.sub_apply]; ring
  have z5 : det2 (A - C) (A - C) = 0 := by simp only [det2]; ring
  have z6 : det2 (A - C) (B - C) = det2 (B - A) (C - A) := det2_vertex_shift A B C
  obtain ⟨_, x2, x3⟩ := hX
  refine ⟨?_, ?_, ?_⟩
  · rw [haff, z1, z2]
    nlinarith [mul_pos hγ h]
  · rw [haff, z3, z4]
    nlinarith [mul_pos hα hs, mul_nonneg hγ.le x2]
  · rw [haff, z5, z6]
    nlinarith [mul_pos hβ hs, mul_nonneg hγ.le x3]
def edgeCount (F : Finset (Tri n)) (e : Fin n × Fin n) : ℕ :=
  (F.filter (fun t => e ∈ triEdges t)).card
def signedInd (E : Finset (Fin n × Fin n)) (e : Fin n × Fin n) : ℤ :=
  (if e ∈ E then 1 else 0) - (if e.swap ∈ E then 1 else 0)
lemma signedInd_union {E E' : Finset (Fin n × Fin n)} (h : Disjoint E E') (e : Fin n × Fin n) :
    signedInd (E ∪ E') e = signedInd E e + signedInd E' e := by
  have key : ∀ d : Fin n × Fin n, (if d ∈ E ∪ E' then (1 : ℤ) else 0) =
      (if d ∈ E then 1 else 0) + (if d ∈ E' then 1 else 0) := by
    intro d
    by_cases h1 : d ∈ E
    · have h2 : d ∉ E' := Finset.disjoint_left.mp h h1
      simp [h1, h2]
    · simp [h1]
  unfold signedInd
  rw [key, key]
  ring
lemma signedInd_symm {E : Finset (Fin n × Fin n)} (h : ∀ d ∈ E, d.swap ∈ E)
    (e : Fin n × Fin n) : signedInd E e = 0 := by
  have : e ∈ E ↔ e.swap ∈ E := ⟨h e, fun h' => by simpa using h e.swap h'⟩
  unfold signedInd
  simp only [this, sub_self]
def InTri (q : Fin n → P2) (t : Tri n) (p : P2) : Prop :=
  ClosedTri (q t.1) (q t.2.1) (q t.2.2) p
lemma tri_of_edge {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F) {t : Tri n} (ht : t ∈ F) {u v : Fin n}
    (huv : (u, v) ∈ triEdges t) :
    ∃ w, 0 < det2 (q v - q u) (q w - q u) ∧ triEdges t = {(u, v), (v, w), (w, u)} ∧
      (∀ p, InTri q t p ↔ ClosedTri (q u) (q v) (q w) p) ∧
      (∀ p, openTriPt (q t.1) (q t.2.1) (q t.2.2) p ↔ openTriPt (q u) (q v) (q w) p) := by
  obtain ⟨w, hw, ht_eq, hE⟩ := opp_of_mem_triEdges hV ht huv
  refine ⟨w, hw, hE, fun p => ?_, fun p => ?_⟩
  · unfold InTri
    rw [ht_eq, closedTri_canonTri]
  · rw [ht_eq, canonTri_open]
def coneEdges (S : Finset (Fin n × Fin n)) (x : Fin n) : Finset (Fin n × Fin n) :=
  S ∪ (S.image (fun e => (e.2, x)) ∪ S.image (fun e => (x, e.1)))
lemma cone_valid {q : Fin n → P2} {B B' S : Finset (Fin n × Fin n)} {F R : Finset (Tri n)}
    {x : Fin n} (hV : IsValidTri q B F) (hx : ∀ t ∈ F, ∀ e ∈ triEdges t, e.1 ≠ x ∧ e.2 ≠ x)
    (hR : R ⊆ F) (hxR : ∀ t ∈ R, InTri q t (q x))
    (hS : ∀ e ∈ S, (∃ t ∈ R, e ∈ triEdges t) ∧ 0 < det2 (q e.2 - q e.1) (q x - q e.1))
    (h1 : Set.InjOn Prod.fst (S : Set (Fin n × Fin n)))
    (h2 : Set.InjOn Prod.snd (S : Set (Fin n × Fin n)))
    (hsg : ∀ e, signedInd (coneEdges S x) e - signedInd (R.biUnion triEdges) e =
      signedInd B' e - signedInd B e)
    (hB' : ∀ e ∈ B', e.swap ∉ B') :
    IsValidTri q B' (F \ R ∪ S.image (fun e => canonTri e.1 e.2 x)) ∧
      (F \ R ∪ S.image (fun e => canonTri e.1 e.2 x)).card + R.card = F.card + S.card := by
  classical
  set N := S.image (fun e => canonTri e.1 e.2 x) with hN
  have hSx : ∀ e ∈ S, e.1 ≠ x ∧ e.2 ≠ x := by
    intro e he
    obtain ⟨t, ht, het⟩ := (hS e he).1
    exact hx t (hR ht) e het
  have hNE : ∀ e ∈ S, triEdges (canonTri e.1 e.2 x) = {(e.1, e.2), (e.2, x), (x, e.1)} :=
    fun e _ => canonTri_edges _ _ _
  have hinj : ∀ e ∈ S, ∀ e' ∈ S, ∀ d, d ∈ triEdges (canonTri e.1 e.2 x) →
      d ∈ triEdges (canonTri e'.1 e'.2 x) → e = e' := by
    intro e he e' he' d hd hd'
    rw [hNE e he] at hd
    rw [hNE e' he'] at hd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd hd'
    have a1 := (hSx e he).1
    have a2 := (hSx e he).2
    have b1 := (hSx e' he').1
    have b2 := (hSx e' he').2
    rcases hd with rfl | rfl | rfl <;> rcases hd' with h | h | h <;>
      simp only [Prod.mk.injEq] at h
    · exact Prod.ext h.1 h.2
    · exact absurd h.2 a2
    · exact absurd h.1 a1
    · exact absurd h.2.symm b2
    · exact h2 he he' h.1
    · exact absurd h.1 a2
    · exact absurd h.1.symm b1
    · exact absurd h.1.symm b2
    · exact h1 he he' h.2
  have hNF : Disjoint (F \ R) N := by
    rw [Finset.disjoint_left]
    intro t ht htN
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp htN
    refine (hx _ (Finset.mem_sdiff.mp ht).1 (x, e.1) ?_).1 rfl
    rw [hNE e he]
    simp
  have hNcard : N.card = S.card := by
    refine Finset.card_image_of_injOn fun e he e' he' h => ?_
    refine hinj e he e' he' (e.1, e.2) (by rw [hNE e he]; simp) ?_
    have h' : canonTri e.1 e.2 x = canonTri e'.1 e'.2 x := h
    rw [← h', hNE e he]
    simp
  have hcard : (F \ R ∪ N).card + R.card = F.card + S.card := by
    rw [Finset.card_union_of_disjoint hNF, hNcard, ← Finset.card_sdiff_add_card_eq_card hR]
    omega
  refine ⟨?_, hcard⟩
  have hpar : ∀ e ∈ S, ∃ t ∈ R, e ∈ triEdges t ∧ ∀ p, openTriPt (q e.1) (q e.2) (q x) p →
      openTriPt (q t.1) (q t.2.1) (q t.2.2) p := by
    intro e he
    obtain ⟨⟨t, ht, het⟩, hpos⟩ := hS e he
    obtain ⟨w, hw, _, hcl, hop⟩ := tri_of_edge hV (hR ht) (u := e.1) (v := e.2) het
    exact ⟨t, ht, het, fun p hp =>
      (hop p).mpr (openTriPt_sub hw ((hcl _).mp (hxR t ht)) hpos hp)⟩
  have hsame : ∀ e ∈ S, ∀ e' ∈ S, ∀ p, openTriPt (q e.1) (q e.2) (q x) p →
      openTriPt (q e'.1) (q e'.2) (q x) p → e.2 ≠ e'.1 := by
    intro e _ e' _ p hp hp' h
    have l1 := hp.2.1
    have l2 := hp'.2.2
    rw [← h] at l2
    have : det2 (q x - q e.2) (p - q e.2) = -det2 (q e.2 - q x) (p - q x) := by
      simp only [det2, PiLp.sub_apply]
      ring
    linarith
  have hNdisj : ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → ∀ p, openTriPt (q e.1) (q e.2) (q x) p →
      openTriPt (q e'.1) (q e'.2) (q x) p → False := by
    intro e he e' he' hne p hp hp'
    obtain ⟨t, ht, het, hsub⟩ := hpar e he
    obtain ⟨t', ht', het', hsub'⟩ := hpar e' he'
    by_cases htt : t = t'
    · subst htt
      obtain ⟨w, _, hE, _, _⟩ := tri_of_edge hV (hR ht) (u := e.1) (v := e.2) het
      rw [hE] at het'
      simp only [Finset.mem_insert, Finset.mem_singleton] at het'
      rcases het' with h | h | h
      · exact hne h.symm
      · exact hsame e he e' he' p hp hp' (by rw [h])
      · exact hsame e' he' e he p hp' hp (by rw [h])
    · exact hV.disj t (hR ht) t' (hR ht') htt p ⟨hsub p hp, hsub' p hp'⟩
  have hOle : ∀ e, edgeCount R e ≤ edgeCount F e := fun e =>
    Finset.card_le_card (Finset.filter_subset_filter _ hR)
  have hRcount : ∀ e, edgeCount R e = if e ∈ R.biUnion triEdges then 1 else 0 := by
    intro e
    have hle : edgeCount R e ≤ 1 := (hOle e).trans (hV.edge_le_one e)
    by_cases h : e ∈ R.biUnion triEdges
    · obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp h
      have : 0 < edgeCount R e := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, het⟩⟩
      rw [if_pos h]
      omega
    · rw [if_neg h, edgeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun t ht het => h (Finset.mem_biUnion.mpr ⟨t, ht, het⟩)
  have hEunion : ∀ e, e ∈ coneEdges S x ↔ ∃ t ∈ N, e ∈ triEdges t := by
    intro e
    constructor
    · intro h
      simp only [coneEdges, Finset.mem_union, Finset.mem_image] at h
      rcases h with h | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · exact ⟨_, Finset.mem_image_of_mem _ h, by rw [hNE e h]; simp⟩
      · exact ⟨_, Finset.mem_image_of_mem _ hd, by rw [hNE d hd]; simp⟩
      · exact ⟨_, Finset.mem_image_of_mem _ hd, by rw [hNE d hd]; simp⟩
    · rintro ⟨t, ht, het⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
      rw [hNE d hd] at het
      simp only [Finset.mem_insert, Finset.mem_singleton] at het
      simp only [coneEdges, Finset.mem_union, Finset.mem_image]
      rcases het with rfl | rfl | rfl
      · exact Or.inl hd
      · exact Or.inr (Or.inl ⟨d, hd, rfl⟩)
      · exact Or.inr (Or.inr ⟨d, hd, rfl⟩)
  have hNcount : ∀ e, edgeCount N e = if e ∈ coneEdges S x then 1 else 0 := by
    intro e
    have hle : edgeCount N e ≤ 1 := by
      refine Finset.card_le_one.mpr fun s hs s' hs' => ?_
      obtain ⟨hsN, hse⟩ := Finset.mem_filter.mp hs
      obtain ⟨hsN', hse'⟩ := Finset.mem_filter.mp hs'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hsN
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hsN'
      rw [hinj d hd d' hd' e hse hse']
    by_cases h : e ∈ coneEdges S x
    · obtain ⟨t, ht, het⟩ := (hEunion e).mp h
      have : 0 < edgeCount N e := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, het⟩⟩
      rw [if_pos h]
      omega
    · rw [if_neg h, edgeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun t ht het => h ((hEunion e).mpr ⟨t, ht, het⟩)
  have hcount : ∀ e, edgeCount (F \ R ∪ N) e + edgeCount R e = edgeCount F e + edgeCount N e := by
    intro e
    have a : edgeCount (F \ R ∪ N) e = edgeCount (F \ R) e + edgeCount N e := by
      unfold edgeCount
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hNF)]
    have b : edgeCount (F \ R) e + edgeCount R e = edgeCount F e := by
      unfold edgeCount
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter Finset.sdiff_disjoint), ← Finset.filter_union,
        Finset.sdiff_union_of_subset hR]
    omega
  have hle1 : ∀ e, edgeCount (F \ R ∪ N) e ≤ 1 := by
    intro e
    have hc := hcount e
    have hF1 : edgeCount F e ≤ 1 := hV.edge_le_one e
    have hRF := hOle e
    have hN1 : edgeCount N e ≤ 1 := by rw [hNcount]; split_ifs <;> omega
    by_cases h : e ∈ coneEdges S x
    · have : edgeCount F e ≤ edgeCount R e := by
        by_cases hex : e.1 = x ∨ e.2 = x
        · have : edgeCount F e = 0 := by
            rw [edgeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro t ht het
            rcases hex with h' | h'
            · exact (hx t ht e het).1 h'
            · exact (hx t ht e het).2 h'
          omega
        · have heS : e ∈ S := by
            simp only [coneEdges, Finset.mem_union, Finset.mem_image] at h
            rcases h with h | ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩
            · exact h
            · exact absurd (Or.inr rfl) hex
            · exact absurd (Or.inl rfl) hex
          have : edgeCount R e = 1 := by
            rw [hRcount, if_pos (Finset.mem_biUnion.mpr (hS e heS).1)]
          omega
      omega
    · have : edgeCount N e = 0 := by rw [hNcount, if_neg h]
      omega
  have hdiff : ∀ e, (edgeCount (F \ R ∪ N) e : ℤ) - edgeCount (F \ R ∪ N) e.swap =
      signedInd B' e := by
    intro e
    have hF : (edgeCount F e : ℤ) - edgeCount F e.swap = signedInd B e := by
      unfold signedInd
      by_cases ha : e ∈ B
      · have a1 : edgeCount F e = 1 := (hV.edge_bdry e ha).1
        have a2 : edgeCount F e.swap = 0 := (hV.edge_bdry e ha).2
        have hb : e.swap ∉ B := by
          intro hb
          have : edgeCount F e.swap = 1 := (hV.edge_bdry _ hb).1
          omega
        simp [ha, hb, a1, a2]
      · by_cases hb : e.swap ∈ B
        · have a1 : edgeCount F e.swap = 1 := (hV.edge_bdry _ hb).1
          have a2 : edgeCount F e = 0 := by
            have := (hV.edge_bdry _ hb).2
            rwa [Prod.swap_swap] at this
          simp [ha, hb, a1, a2]
        · have : edgeCount F e = edgeCount F e.swap := hV.edge_int e ha hb
          simp [ha, hb, this]
    have hs := hsg e
    have c1 := hcount e
    have c2 := hcount e.swap
    have r : ∀ d, (edgeCount R d : ℤ) = if d ∈ R.biUnion triEdges then 1 else 0 := by
      intro d
      rw [hRcount]
      push_cast
      rfl
    have m : ∀ d, (edgeCount N d : ℤ) = if d ∈ coneEdges S x then 1 else 0 := by
      intro d
      rw [hNcount]
      push_cast
      rfl
    have i1 : signedInd (coneEdges S x) e = (edgeCount N e : ℤ) - edgeCount N e.swap := by
      rw [m, m]; rfl
    have i2 : signedInd (R.biUnion triEdges) e = (edgeCount R e : ℤ) - edgeCount R e.swap := by
      rw [r, r]; rfl
    omega
  refine ⟨?_, ?_, ?_, hle1, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact hV.canon t (Finset.mem_sdiff.mp ht).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨d1, d2, d3⟩ := tri_distinct_of_det2_pos (q := q) (hS e he).2
      exact canonTri_canon d1 d2 d3
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact hV.orient t (Finset.mem_sdiff.mp ht).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
      rw [canonTri_det2]
      exact (hS e he).2
  · have hold : ∀ t ∈ F \ R, ∀ e ∈ S, ∀ p, openTriPt (q t.1) (q t.2.1) (q t.2.2) p →
        openTriPt (q e.1) (q e.2) (q x) p → False := by
      intro t ht e he p hp hp'
      obtain ⟨htF, htR⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨t', ht', _, hsub⟩ := hpar e he
      exact hV.disj t htF t' (hR ht') (fun h => htR (h ▸ ht')) p ⟨hp, hsub p hp'⟩
    intro t ht t' ht' hne p ⟨hp, hp'⟩
    rcases Finset.mem_union.mp ht with ht | ht <;> rcases Finset.mem_union.mp ht' with ht' | ht'
    · exact hV.disj t (Finset.mem_sdiff.mp ht).1 t' (Finset.mem_sdiff.mp ht').1 hne p ⟨hp, hp'⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht'
      rw [canonTri_open] at hp'
      exact hold t ht e he p hp hp'
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
      rw [canonTri_open] at hp
      exact hold t' ht' e he p hp' hp
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp ht'
      rw [canonTri_open] at hp hp'
      exact hNdisj e he e' he' (fun h => hne (by rw [h])) p hp hp'
  · intro e he
    have hd := hdiff e
    have a := hle1 e
    have b := hle1 e.swap
    have : signedInd B' e = 1 := by simp [signedInd, he, hB' e he]
    change edgeCount (F \ R ∪ N) e = 1 ∧ edgeCount (F \ R ∪ N) e.swap = 0
    omega
  · intro e ha hb
    have hd := hdiff e
    have : signedInd B' e = 0 := by simp [signedInd, ha, hb]
    change edgeCount (F \ R ∪ N) e = edgeCount (F \ R ∪ N) e.swap
    omega
lemma signed_inner {x a b c : Fin n} (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c)
    (e : Fin n × Fin n) :
    signedInd (coneEdges {(a, b), (b, c), (c, a)} x) e =
      signedInd {(a, b), (b, c), (c, a)} e := by
  have hE : coneEdges {(a, b), (b, c), (c, a)} x = {(a, b), (b, c), (c, a)} ∪
      {(a, x), (x, a), (b, x), (x, b), (c, x), (x, c)} := by
    ext d
    simp only [coneEdges, Finset.image_insert, Finset.image_singleton, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hd : Disjoint ({(a, b), (b, c), (c, a)} : Finset (Fin n × Fin n))
      {(a, x), (x, a), (b, x), (x, b), (c, x), (x, c)} := by
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    grind (splits := 40)
  have h0 : signedInd {(a, x), (x, a), (b, x), (x, b), (c, x), (x, c)} e = 0 := by
    refine signedInd_symm (fun d hd => ?_) e
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [hE, signedInd_union hd, h0, add_zero]
lemma signed_edge {x a b c d : Fin n} (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (xd : x ≠ d)
    (nab : a ≠ b) (nbc : b ≠ c) (nac : a ≠ c) (nad : a ≠ d) (nbd : b ≠ d)
    (e : Fin n × Fin n) :
    signedInd (coneEdges {(b, c), (c, a), (a, d), (d, b)} x) e =
      signedInd ({(a, b), (b, c), (c, a)} ∪ {(b, a), (a, d), (d, b)}) e := by
  have h1 : coneEdges {(b, c), (c, a), (a, d), (d, b)} x = {(b, c), (c, a), (a, d), (d, b)} ∪
      {(a, x), (x, a), (b, x), (x, b), (c, x), (x, c), (d, x), (x, d)} := by
    ext f
    simp only [coneEdges, Finset.image_insert, Finset.image_singleton, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h2 : ({(a, b), (b, c), (c, a)} ∪ {(b, a), (a, d), (d, b)} : Finset (Fin n × Fin n)) =
      {(b, c), (c, a), (a, d), (d, b)} ∪ {(a, b), (b, a)} := by
    ext f
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have d1 : Disjoint ({(b, c), (c, a), (a, d), (d, b)} : Finset (Fin n × Fin n))
      {(a, x), (x, a), (b, x), (x, b), (c, x), (x, c), (d, x), (x, d)} := by
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    grind (splits := 40)
  have d2 : Disjoint ({(b, c), (c, a), (a, d), (d, b)} : Finset (Fin n × Fin n))
      {(a, b), (b, a)} := by
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    grind (splits := 40)
  have z1 : signedInd {(a, x), (x, a), (b, x), (x, b), (c, x), (x, c), (d, x), (x, d)} e = 0 := by
    refine signedInd_symm (fun f hf => ?_) e
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf ⊢
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have z2 : signedInd {(a, b), (b, a)} e = 0 := by
    refine signedInd_symm (fun f hf => ?_) e
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf ⊢
    rcases hf with rfl | rfl <;> simp
  rw [h1, h2, signedInd_union d1, signedInd_union d2, z1, z2]
lemma signed_side {x a b c : Fin n} (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c)
    (nab : a ≠ b) (nbc : b ≠ c) (nac : a ≠ c) {B0 : Finset (Fin n × Fin n)}
    (h1 : Disjoint B0 {(a, x), (x, b)}) (h2 : Disjoint B0 {(a, b)}) (e : Fin n × Fin n) :
    signedInd (coneEdges {(b, c), (c, a)} x) e - signedInd {(a, b), (b, c), (c, a)} e =
      signedInd (B0 ∪ {(a, x), (x, b)}) e - signedInd (B0 ∪ {(a, b)}) e := by
  have e1 : coneEdges {(b, c), (c, a)} x =
      {(b, c), (c, a)} ∪ ({(c, x), (x, c)} ∪ {(a, x), (x, b)}) := by
    ext f
    simp only [coneEdges, Finset.image_insert, Finset.image_singleton, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have e2 : ({(a, b), (b, c), (c, a)} : Finset (Fin n × Fin n)) =
      {(b, c), (c, a)} ∪ {(a, b)} := by
    ext f
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have d1 : Disjoint ({(b, c), (c, a)} : Finset (Fin n × Fin n))
      ({(c, x), (x, c)} ∪ {(a, x), (x, b)}) := by
    rw [Finset.disjoint_left]
    intro f hf hf'
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hf hf'
    rcases hf with rfl | rfl <;> rcases hf' with (h | h) | (h | h) <;>
      simp only [Prod.mk.injEq] at h <;> grind
  have d2 : Disjoint ({(c, x), (x, c)} : Finset (Fin n × Fin n)) {(a, x), (x, b)} := by
    rw [Finset.disjoint_left]
    intro f hf hf'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf hf'
    rcases hf with rfl | rfl <;> rcases hf' with h | h <;>
      simp only [Prod.mk.injEq] at h <;> grind
  have d3 : Disjoint ({(b, c), (c, a)} : Finset (Fin n × Fin n)) {(a, b)} := by
    rw [Finset.disjoint_left]
    intro f hf hf'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf hf'
    rcases hf with rfl | rfl <;> simp only [Prod.mk.injEq] at hf' <;> grind
  have z : signedInd {(c, x), (x, c)} e = 0 := by
    refine signedInd_symm (fun f hf => ?_) e
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf ⊢
    rcases hf with rfl | rfl <;> simp
  rw [e1, e2, signedInd_union d1, signedInd_union d2, signedInd_union d3,
    signedInd_union h1, signedInd_union h2, z]
  ring
structure Stage (q : Fin n → P2) (Ω : Set P2) (D C : ℝ) (U : Finset (Fin n))
    (F : Finset (Tri n)) (B : Finset (Fin n × Fin n)) : Prop where
  valid : IsValidTri q B F
  irrefl : ∀ e ∈ B, e.1 ≠ e.2
  verts : ∀ t ∈ F, ∀ e ∈ triEdges t, e.1 ∈ U ∧ e.2 ∈ U
  cover : ∀ p ∈ Ω, ∃ t ∈ F, InTri q t p
  euler : 2 * U.card = 2 + F.card + B.card
  len : ∑ e ∈ B, dist (q e.1) (q e.2) = D
  area : ∑ e ∈ B, crossO 0 (q e.1) (q e.2) = C
lemma stage_cone {q : Fin n → P2} {Ω : Set P2} {D C : ℝ} {U : Finset (Fin n)}
    {F R : Finset (Tri n)} {B B' S : Finset (Fin n × Fin n)} {x : Fin n}
    (h : Stage q Ω D C U F B) (hxU : x ∉ U) (hR : R ⊆ F) (hxR : ∀ t ∈ R, InTri q t (q x))
    (hS : ∀ e ∈ S, (∃ t ∈ R, e ∈ triEdges t) ∧ 0 < det2 (q e.2 - q e.1) (q x - q e.1))
    (h1 : Set.InjOn Prod.fst (S : Set (Fin n × Fin n)))
    (h2 : Set.InjOn Prod.snd (S : Set (Fin n × Fin n)))
    (hsg : ∀ e, signedInd (coneEdges S x) e - signedInd (R.biUnion triEdges) e =
      signedInd B' e - signedInd B e)
    (hB' : ∀ e ∈ B', e.swap ∉ B') (hirr : ∀ e ∈ B', e.1 ≠ e.2)
    (hcov : ∀ t ∈ R, ∀ p, InTri q t p → ∃ e ∈ S, ClosedTri (q e.1) (q e.2) (q x) p)
    (hcount : S.card + B'.card = R.card + B.card + 2)
    (hlen : ∑ e ∈ B', dist (q e.1) (q e.2) = ∑ e ∈ B, dist (q e.1) (q e.2))
    (harea : ∑ e ∈ B', crossO 0 (q e.1) (q e.2) = ∑ e ∈ B, crossO 0 (q e.1) (q e.2)) :
    ∃ F' B'', Stage q Ω D C (insert x U) F' B'' := by
  classical
  have hx : ∀ t ∈ F, ∀ e ∈ triEdges t, e.1 ≠ x ∧ e.2 ≠ x := fun t ht e he =>
    ⟨fun h' => hxU (h' ▸ (h.verts t ht e he).1), fun h' => hxU (h' ▸ (h.verts t ht e he).2)⟩
  obtain ⟨hv, hc⟩ := cone_valid h.valid hx hR hxR hS h1 h2 hsg hB'
  refine ⟨_, B', hv, hirr, ?_, ?_, ?_, hlen.trans h.len, harea.trans h.area⟩
  · intro t ht e he
    rcases Finset.mem_union.mp ht with ht | ht
    · have := h.verts t (Finset.mem_sdiff.mp ht).1 e he
      exact ⟨Finset.mem_insert_of_mem this.1, Finset.mem_insert_of_mem this.2⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨s, hs, hds⟩ := (hS d hd).1
      have hd' := h.verts s (hR hs) d hds
      rw [canonTri_edges] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [hd'.1, hd'.2]
  · intro p hp
    obtain ⟨t, ht, htp⟩ := h.cover p hp
    by_cases htR : t ∈ R
    · obtain ⟨e, he, hcl⟩ := hcov t htR p htp
      refine ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), ?_⟩
      unfold InTri
      rw [closedTri_canonTri]
      exact hcl
    · exact ⟨t, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, htR⟩), htp⟩
  · have := h.euler
    rw [Finset.card_insert_of_notMem hxU]
    omega
lemma stage_inner {q : Fin n → P2} {Ω : Set P2} {D C : ℝ} {U : Finset (Fin n)}
    {F : Finset (Tri n)} {B : Finset (Fin n × Fin n)} {x a b c : Fin n} {t : Tri n}
    (h : Stage q Ω D C U F B) (hxU : x ∉ U) (ht : t ∈ F) (hab : (a, b) ∈ triEdges t)
    (hs : 0 < det2 (q b - q a) (q c - q a)) (hE : triEdges t = {(a, b), (b, c), (c, a)})
    (hcl : ∀ p, InTri q t p ↔ ClosedTri (q a) (q b) (q c) p)
    (d1 : 0 < det2 (q b - q a) (q x - q a)) (d2 : 0 < det2 (q c - q b) (q x - q b))
    (d3 : 0 < det2 (q a - q c) (q x - q c)) :
    ∃ F' B', Stage q Ω D C (insert x U) F' B' := by
  classical
  obtain ⟨nab, nbc, nac⟩ := tri_distinct_of_det2_pos (q := q) hs
  have va := (h.verts t ht (a, b) hab).1
  have vb := (h.verts t ht (a, b) hab).2
  have vc : c ∈ U := (h.verts t ht (c, a) (by rw [hE]; simp)).1
  have xa : x ≠ a := fun e => hxU (e ▸ va)
  have xb : x ≠ b := fun e => hxU (e ▸ vb)
  have xc : x ≠ c := fun e => hxU (e ▸ vc)
  refine stage_cone (R := {t}) (B' := B) (S := {(a, b), (b, c), (c, a)}) h hxU
    (by simpa using ht) ?_ ?_ ?_ ?_ ?_ ?_ h.irrefl ?_ ?_ rfl rfl
  · intro s hs'
    rw [Finset.mem_singleton.mp hs', hcl]
    exact ⟨d1.le, d2.le, d3.le⟩
  · intro e he
    refine ⟨⟨t, Finset.mem_singleton_self t, by rw [hE]; exact he⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    exacts [d1, d2, d3]
  · intro e he e' he' hee
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he he'
    grind (splits := 40)
  · intro e he e' he' hee
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he he'
    grind (splits := 40)
  · intro e
    rw [Finset.singleton_biUnion, hE, signed_inner xa xb xc]
    ring
  · intro e he hsw
    have c1 := (h.valid.edge_bdry e he).2
    have c2 := (h.valid.edge_bdry _ hsw).1
    omega
  · intro s hs' p hp
    rw [Finset.mem_singleton.mp hs', hcl] at hp
    rcases closedTri_cover_inner d1 d2 d3 hp with h' | h' | h'
    · exact ⟨(a, b), by simp, h'⟩
    · exact ⟨(b, c), by simp, h'⟩
    · exact ⟨(c, a), by simp, h'⟩
  · have : ({(a, b), (b, c), (c, a)} : Finset (Fin n × Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · simp [nbc]
      · simp [nab, nac]
    rw [this, Finset.card_singleton]
    omega
lemma stage_edge {q : Fin n → P2} {Ω : Set P2} {D C : ℝ} {U : Finset (Fin n)}
    {F : Finset (Tri n)} {B : Finset (Fin n × Fin n)} {x a b c d : Fin n} {t t' : Tri n}
    (h : Stage q Ω D C U F B) (hxU : x ∉ U) (ht : t ∈ F) (ht' : t' ∈ F)
    (hs : 0 < det2 (q b - q a) (q c - q a)) (hE : triEdges t = {(a, b), (b, c), (c, a)})
    (hcl : ∀ p, InTri q t p ↔ ClosedTri (q a) (q b) (q c) p)
    (hs' : 0 < det2 (q a - q b) (q d - q b)) (hE' : triEdges t' = {(b, a), (a, d), (d, b)})
    (hcl' : ∀ p, InTri q t' p ↔ ClosedTri (q b) (q a) (q d) p)
    (d1 : det2 (q b - q a) (q x - q a) = 0) (d2 : 0 < det2 (q c - q b) (q x - q b))
    (d3 : 0 < det2 (q a - q c) (q x - q c)) (d4 : 0 < det2 (q d - q a) (q x - q a))
    (d5 : 0 < det2 (q b - q d) (q x - q d)) :
    ∃ F' B', Stage q Ω D C (insert x U) F' B' := by
  classical
  obtain ⟨nab, nbc, nac⟩ := tri_distinct_of_det2_pos (q := q) hs
  obtain ⟨_, nad, nbd⟩ := tri_distinct_of_det2_pos (q := q) hs'
  have ncd : c ≠ d := by
    rintro rfl
    have : det2 (q a - q b) (q c - q b) = -det2 (q b - q a) (q c - q a) := by
      simp only [det2, PiLp.sub_apply]
      ring
    linarith
  have va : a ∈ U := (h.verts t ht (a, b) (by rw [hE]; simp)).1
  have vb : b ∈ U := (h.verts t ht (a, b) (by rw [hE]; simp)).2
  have vc : c ∈ U := (h.verts t ht (c, a) (by rw [hE]; simp)).1
  have vd : d ∈ U := (h.verts t' ht' (d, b) (by rw [hE']; simp)).1
  have xa : x ≠ a := fun e => hxU (e ▸ va)
  have xb : x ≠ b := fun e => hxU (e ▸ vb)
  have xc : x ≠ c := fun e => hxU (e ▸ vc)
  have xd : x ≠ d := fun e => hxU (e ▸ vd)
  have d1' : det2 (q a - q b) (q x - q b) = 0 := by
    have : det2 (q a - q b) (q x - q b) = -det2 (q b - q a) (q x - q a) := by
      simp only [det2, PiLp.sub_apply]
      ring
    rw [this, d1, neg_zero]
  have htt : t ≠ t' := by
    intro e
    have : (b, a) ∈ triEdges t := by rw [e, hE']; simp
    rw [hE] at this
    simp [nab.symm, nac, nbc] at this
  refine stage_cone (R := {t, t'}) (B' := B) (S := {(b, c), (c, a), (a, d), (d, b)}) h hxU
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h.irrefl ?_ ?_ rfl rfl
  · simp [Finset.insert_subset_iff, ht, ht']
  · intro s hs''
    rcases Finset.mem_insert.mp hs'' with rfl | hs''
    · rw [hcl]
      exact ⟨d1.ge, d2.le, d3.le⟩
    · rw [Finset.mem_singleton.mp hs'', hcl']
      exact ⟨d1'.ge, d4.le, d5.le⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨⟨t, by simp, by rw [hE]; simp⟩, d2⟩
    · exact ⟨⟨t, by simp, by rw [hE]; simp⟩, d3⟩
    · exact ⟨⟨t', by simp, by rw [hE']; simp⟩, d4⟩
    · exact ⟨⟨t', by simp, by rw [hE']; simp⟩, d5⟩
  · intro e he e' he' hee
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he he'
    grind (splits := 40)
  · intro e he e' he' hee
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he he'
    grind (splits := 40)
  · intro e
    rw [Finset.biUnion_insert, Finset.singleton_biUnion, hE, hE',
      signed_edge xa xb xc xd nab nbc nac nad nbd]
    ring
  · intro e he hsw
    have c1 := (h.valid.edge_bdry e he).2
    have c2 := (h.valid.edge_bdry _ hsw).1
    omega
  · intro s hs'' p hp
    rcases Finset.mem_insert.mp hs'' with rfl | hs''
    · rw [hcl] at hp
      rcases closedTri_cover_side hs d1 d2 d3 hp with h' | h'
      · exact ⟨(b, c), by simp, h'⟩
      · exact ⟨(c, a), by simp, h'⟩
    · rw [Finset.mem_singleton.mp hs'', hcl'] at hp
      rcases closedTri_cover_side hs' d1' d4 d5 hp with h' | h'
      · exact ⟨(a, d), by simp, h'⟩
      · exact ⟨(d, b), by simp, h'⟩
  · have : ({(b, c), (c, a), (a, d), (d, b)} : Finset (Fin n × Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · simp [nad]
      · simp [nac.symm, ncd]
      · simp [nbc, nab.symm, nbd]
    rw [this, Finset.card_pair htt]
    omega
lemma stage_side {q : Fin n → P2} {Ω : Set P2} {D C : ℝ} {U : Finset (Fin n)}
    {F : Finset (Tri n)} {B : Finset (Fin n × Fin n)} {x a b c : Fin n} {t : Tri n}
    (h : Stage q Ω D C U F B) (hxU : x ∉ U) (ht : t ∈ F) (hB : (a, b) ∈ B)
    (hs : 0 < det2 (q b - q a) (q c - q a)) (hE : triEdges t = {(a, b), (b, c), (c, a)})
    (hcl : ∀ p, InTri q t p ↔ ClosedTri (q a) (q b) (q c) p)
    (d1 : det2 (q b - q a) (q x - q a) = 0) (d2 : 0 < det2 (q c - q b) (q x - q b))
    (d3 : 0 < det2 (q a - q c) (q x - q c)) :
    ∃ F' B', Stage q Ω D C (insert x U) F' B' := by
  classical
  obtain ⟨nab, nbc, nac⟩ := tri_distinct_of_det2_pos (q := q) hs
  have va : a ∈ U := (h.verts t ht (a, b) (by rw [hE]; simp)).1
  have vb : b ∈ U := (h.verts t ht (a, b) (by rw [hE]; simp)).2
  have vc : c ∈ U := (h.verts t ht (c, a) (by rw [hE]; simp)).1
  have xa : x ≠ a := fun e => hxU (e ▸ va)
  have xb : x ≠ b := fun e => hxU (e ▸ vb)
  have xc : x ≠ c := fun e => hxU (e ▸ vc)
  have hBx : ∀ e ∈ B, e.1 ≠ x ∧ e.2 ≠ x := by
    intro e he
    obtain ⟨s, hs'⟩ := Finset.card_pos.mp
      (by rw [(h.valid.edge_bdry e he).1]; exact Nat.one_pos)
    obtain ⟨hsF, hse⟩ := Finset.mem_filter.mp hs'
    have := h.verts s hsF e hse
    exact ⟨fun h' => hxU (h' ▸ this.1), fun h' => hxU (h' ▸ this.2)⟩
  set B0 := B.erase (a, b) with hB0
  have hB0B : B = B0 ∪ {(a, b)} := by
    rw [Finset.union_singleton, hB0, Finset.insert_erase hB]
  have hdisj : Disjoint B0 {(a, x), (x, b)} := by
    rw [Finset.disjoint_left]
    intro e he he'
    have := hBx e (Finset.mem_of_mem_erase he)
    simp only [Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl
    · exact this.2 rfl
    · exact this.1 rfl
  have hdisj1 : Disjoint B0 {(a, b)} := by simp [hB0]
  have hne : (a, x) ≠ (x, b) := by simp [xa.symm]
  have hsum : ∀ f : Fin n × Fin n → ℝ, f (a, x) + f (x, b) = f (a, b) →
      ∑ e ∈ B0 ∪ {(a, x), (x, b)}, f e = ∑ e ∈ B, f e := by
    intro f hf
    conv_rhs => rw [hB0B]
    rw [Finset.sum_union hdisj, Finset.sum_union hdisj1, Finset.sum_pair hne,
      Finset.sum_singleton, hf]
  set S0 := det2 (q b - q a) (q c - q a) with hS0
  have hsides := det2_sides_sum (q a) (q b) (q c) (q x)
  rw [d1, zero_add] at hsides
  set lam := det2 (q a - q c) (q x - q c) / S0 with hlam
  have hlam0 : 0 ≤ lam := (div_pos d3 hs).le
  have hlam1 : lam ≤ 1 := by
    rw [hlam, div_le_one hs]
    linarith
  have hx : q x = AffineMap.lineMap (q a) (q b) lam := by
    have hb : ∀ i : Fin 2, q x i = (1 - lam) * q a i + lam * q b i := by
      intro i
      have hbar := det2_bary (q a) (q b) (q c) (q x) i
      rw [d1, zero_mul, add_zero, ← hS0] at hbar
      have h2 : det2 (q c - q b) (q x - q b) = S0 - det2 (q a - q c) (q x - q c) := by
        linarith
      rw [h2] at hbar
      have hS0ne : S0 ≠ 0 := hs.ne'
      rw [hlam]
      field_simp
      linear_combination hbar
    rw [AffineMap.lineMap_apply_module]
    refine p2_ext ?_ ?_ <;> simp [hb]
  have hlen : dist (q a) (q x) + dist (q x) (q b) = dist (q a) (q b) := by
    rw [hx, dist_left_lineMap, dist_lineMap_right, Real.norm_of_nonneg hlam0,
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - lam)]
    ring
  have harea : crossO 0 (q a) (q x) + crossO 0 (q x) (q b) = crossO 0 (q a) (q b) := by
    rw [hx, AffineMap.lineMap_apply_module]
    simp only [crossO, det2, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  refine stage_cone (R := {t}) (B' := B0 ∪ {(a, x), (x, b)}) (S := {(b, c), (c, a)}) h hxU
    (by simpa using ht) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (hsum (fun e => dist (q e.1) (q e.2)) hlen) (hsum (fun e => crossO 0 (q e.1) (q e.2)) harea)
  · intro s hs'
    rw [Finset.mem_singleton.mp hs', hcl]
    exact ⟨d1.ge, d2.le, d3.le⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨⟨t, by simp, by rw [hE]; simp⟩, d2⟩
    · exact ⟨⟨t, by simp, by rw [hE]; simp⟩, d3⟩
  · intro e he e' he' hee
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he he'
    grind (splits := 40)
  · intro e he e' he' hee
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he he'
    grind (splits := 40)
  · intro e
    rw [Finset.singleton_biUnion, hE]
    conv_rhs => arg 2; rw [hB0B]
    exact signed_side xa xb xc nab nbc nac hdisj hdisj1 e
  · intro e he hsw
    rcases Finset.mem_union.mp he with he1 | he1
    · rcases Finset.mem_union.mp hsw with hw | hw
      · have c1 := (h.valid.edge_bdry e (Finset.mem_of_mem_erase he1)).2
        have c2 := (h.valid.edge_bdry _ (Finset.mem_of_mem_erase hw)).1
        omega
      · have := hBx e (Finset.mem_of_mem_erase he1)
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.swap_eq_iff_eq_swap,
          Prod.swap_prod_mk] at hw
        rcases hw with rfl | rfl
        · exact this.1 rfl
        · exact this.2 rfl
    · rcases Finset.mem_union.mp hsw with hw | hw
      · have := hBx _ (Finset.mem_of_mem_erase hw)
        simp only [Finset.mem_insert, Finset.mem_singleton] at he1
        rcases he1 with rfl | rfl
        · exact this.1 rfl
        · exact this.2 rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he1 hw
        rcases he1 with rfl | rfl <;> simp [xa, xb, xa.symm, xb.symm, nab, nab.symm] at hw
  · intro e he
    rcases Finset.mem_union.mp he with he1 | he1
    · exact h.irrefl e (Finset.mem_of_mem_erase he1)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he1
      rcases he1 with rfl | rfl
      · exact xa.symm
      · exact xb
  · intro s hs' p hp
    rw [Finset.mem_singleton.mp hs', hcl] at hp
    rcases closedTri_cover_side hs d1 d2 d3 hp with h' | h'
    · exact ⟨(b, c), by simp, h'⟩
    · exact ⟨(c, a), by simp, h'⟩
  · have hS2 : ({(b, c), (c, a)} : Finset (Fin n × Fin n)).card = 2 :=
      Finset.card_pair (by simp [nac.symm])
    have hB2 : (B0 ∪ {(a, x), (x, b)}).card = B.card + 1 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne, hB0,
        Finset.card_erase_of_mem hB]
      have : 0 < B.card := Finset.card_pos.mpr ⟨_, hB⟩
      omega
    rw [hS2, hB2, Finset.card_singleton]
    omega
lemma stage_insert {q : Fin n → P2} {Ω : Set P2} {D C : ℝ} {U : Finset (Fin n)}
    {F : Finset (Tri n)} {B : Finset (Fin n × Fin n)} {x : Fin n}
    (hinj : Function.Injective q) (h : Stage q Ω D C U F B) (hxU : x ∉ U) (hxΩ : q x ∈ Ω) :
    ∃ F' B', Stage q Ω D C (insert x U) F' B' := by
  obtain ⟨t, ht, htx⟩ := h.cover _ hxΩ
  have corner : ∀ a b c : Fin n, b ∈ U → 0 < det2 (q b - q a) (q c - q a) →
      det2 (q b - q a) (q x - q a) = 0 → det2 (q c - q b) (q x - q b) = 0 → False := by
    intro a b c hb hs z1 z2
    have hsum := det2_sides_sum (q a) (q b) (q c) (q x)
    rw [z1, z2, zero_add, zero_add] at hsum
    have : q x = q b := by
      have key : ∀ i : Fin 2, q x i = q b i := by
        intro i
        have hbar := det2_bary (q a) (q b) (q c) (q x) i
        rw [z1, z2, hsum, zero_mul, zero_mul, zero_add, add_zero] at hbar
        exact mul_left_cancel₀ hs.ne' hbar
      exact p2_ext (key 0) (key 1)
    exact hxU (hinj this ▸ hb)
  have side : ∀ a b : Fin n, (a, b) ∈ triEdges t → det2 (q b - q a) (q x - q a) = 0 →
      ∃ F' B', Stage q Ω D C (insert x U) F' B' := by
    intro a b hab z
    obtain ⟨c, hs, hE, hcl, _⟩ := tri_of_edge h.valid ht hab
    have hx := (hcl _).mp htx
    have vb : b ∈ U := (h.verts t ht (a, b) hab).2
    have vc : c ∈ U := (h.verts t ht (c, a) (by rw [hE]; simp)).1
    have va : a ∈ U := (h.verts t ht (a, b) hab).1
    have d2 : 0 < det2 (q c - q b) (q x - q b) :=
      lt_of_le_of_ne hx.2.1 fun e => corner a b c vb hs z e.symm
    have d3 : 0 < det2 (q a - q c) (q x - q c) := by
      refine lt_of_le_of_ne hx.2.2 fun e => corner c a b va ?_ e.symm z
      rw [det2_vertex_shift]
      exact hs
    by_cases hB : (a, b) ∈ B
    · exact stage_side h hxU ht hB hs hE hcl z d2 d3
    · have hcount : edgeCount F (a, b) ≠ 0 :=
        (Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hab⟩⟩).ne'
      have hBs : (b, a) ∉ B := fun hb => hcount (h.valid.edge_bdry _ hb).2
      have heq : edgeCount F (a, b) = edgeCount F (b, a) := h.valid.edge_int _ hB hBs
      obtain ⟨t', ht'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (heq ▸ hcount))
      obtain ⟨ht'F, hba⟩ := Finset.mem_filter.mp ht'
      obtain ⟨d, hs', hE', hcl', hop'⟩ := tri_of_edge h.valid ht'F hba
      have htt : t ≠ t' := by
        intro e
        obtain ⟨nab, nbc, nac⟩ := tri_distinct_of_det2_pos (q := q) hs
        have : (b, a) ∈ triEdges t := e ▸ hba
        rw [hE] at this
        simp [nab.symm, nac, nbc] at this
      have z' : det2 (q a - q b) (q x - q b) = 0 := by
        have : det2 (q a - q b) (q x - q b) = -det2 (q b - q a) (q x - q a) := by
          simp only [det2, PiLp.sub_apply]
          ring
        rw [this, z, neg_zero]
      have vd : d ∈ U := (h.verts t' ht'F (d, b) (by rw [hE']; simp)).1
      have hsum := det2_sides_sum (q a) (q b) (q c) (q x)
      rw [z, zero_add] at hsum
      set S0 := det2 (q b - q a) (q c - q a) with hS0
      have k4 : det2 (q d - q a) (q x - q a) * S0 =
          det2 (q a - q c) (q x - q c) * det2 (q a - q b) (q d - q b) := by
        have : det2 (q d - q a) (q x - q a) * S0 =
            det2 (q a - q c) (q x - q c) * det2 (q a - q b) (q d - q b) +
              det2 (q b - q a) (q x - q a) * det2 (q d - q a) (q c - q a) := by
          simp only [hS0, det2, PiLp.sub_apply]
          ring
        rw [this, z, zero_mul, add_zero]
      have k5 : det2 (q b - q d) (q x - q d) * S0 =
          det2 (q c - q b) (q x - q b) * det2 (q a - q b) (q d - q b) := by
        have : det2 (q b - q d) (q x - q d) * S0 =
            det2 (q c - q b) (q x - q b) * det2 (q a - q b) (q d - q b) +
              det2 (q b - q a) (q x - q a) * det2 (q b - q d) (q c - q d) := by
          simp only [hS0, det2, PiLp.sub_apply]
          ring
        rw [this, z, zero_mul, add_zero]
      have d4 : 0 < det2 (q d - q a) (q x - q a) :=
        pos_of_mul_pos_left (k4 ▸ mul_pos d3 hs') hs.le
      have d5 : 0 < det2 (q b - q d) (q x - q d) :=
        pos_of_mul_pos_left (k5 ▸ mul_pos d2 hs') hs.le
      exact stage_edge h hxU ht ht'F hs hE hcl hs' hE' hcl' z d2 d3 d4 d5
  have h12 : (t.1, t.2.1) ∈ triEdges t := by simp [triEdges]
  have h23 : (t.2.1, t.2.2) ∈ triEdges t := by simp [triEdges]
  have h31 : (t.2.2, t.1) ∈ triEdges t := by simp [triEdges]
  obtain ⟨p1, p2, p3⟩ := htx
  rcases p1.eq_or_lt with z1 | d1
  · exact side _ _ h12 z1.symm
  rcases p2.eq_or_lt with z2 | d2
  · exact side _ _ h23 z2.symm
  rcases p3.eq_or_lt with z3 | d3
  · exact side _ _ h31 z3.symm
  exact stage_inner h hxU ht h12 (h.valid.orient t ht) rfl (fun _ => Iff.rfl) d1 d2 d3
lemma stage_univ {q : Fin n → P2} {Ω : Set P2} {D C : ℝ} {U : Finset (Fin n)}
    {F : Finset (Tri n)} {B : Finset (Fin n × Fin n)} (hinj : Function.Injective q)
    (h : Stage q Ω D C U F B) (hΩ : ∀ x ∉ U, q x ∈ Ω) :
    ∃ F' B', Stage q Ω D C Finset.univ F' B' := by
  classical
  have key : ∀ W : Finset (Fin n), (∀ x ∈ W, x ∉ U) → ∃ F' B', Stage q Ω D C (U ∪ W) F' B' := by
    intro W
    induction W using Finset.induction_on with
    | empty => intro _; exact ⟨F, B, by rwa [Finset.union_empty]⟩
    | insert x W hxW ih =>
      intro hW
      obtain ⟨F', B', h'⟩ := ih fun y hy => hW y (Finset.mem_insert_of_mem hy)
      have hxU := hW x (Finset.mem_insert_self _ _)
      rw [Finset.union_insert]
      exact stage_insert hinj h' (by simp [hxU, hxW]) (hΩ x hxU)
  have := key (Finset.univ \ U) fun x hx => (Finset.mem_sdiff.mp hx).2
  rwa [Finset.union_sdiff_of_subset (Finset.subset_univ _)] at this
lemma triV0_apply (i : Fin 2) : triV0 i = 0 := by
  fin_cases i <;> simp [triV0]
lemma triV1_zero (ℓ : ℝ) : triV1 ℓ 0 = ℓ := rfl
lemma triV1_one (ℓ : ℝ) : triV1 ℓ 1 = 0 := rfl
lemma triV2_zero (ℓ : ℝ) : triV2 ℓ 0 = ℓ / 2 := rfl
lemma triV2_one (ℓ : ℝ) : triV2 ℓ 1 = ℓ * Real.sqrt 3 / 2 := rfl
structure Fan (q : Fin n → P2) (ℓ : ℝ) (r : ℕ) (f : ℕ → Fin n) (v : Fin n) : Prop where
  hℓ : 2 ≤ ℓ
  hr : 0 < r
  apex : q v = triV2 ℓ
  mem : ∀ j ≤ r, q (f j) ∈ eqTriHalf ℓ
  low : ∀ j ≤ r, q (f j) 1 < 1 / 2
  mono : ∀ j < r, q (f j) 0 < q (f (j + 1)) 0
  sep : ∀ j < r, 1 ≤ dist (q (f j)) (q (f (j + 1)))
  first : q (f 0) = triV0
  last : q (f r) = triV1 ℓ
namespace Fan
variable {q : Fin n → P2} {ℓ : ℝ} {r : ℕ} {f : ℕ → Fin n} {v : Fin n}
lemma apex_high (h : Fan q ℓ r f v) : (3 : ℝ) / 2 < ℓ * Real.sqrt 3 / 2 := by
  have h3 : (3 : ℝ) / 2 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  nlinarith [h.hℓ]
lemma apex_ne (h : Fan q ℓ r f v) {j : ℕ} (hj : j ≤ r) : f j ≠ v := by
  intro e
  have h1 := h.low j hj
  rw [e, h.apex] at h1
  simp only [triV2_one] at h1
  linarith [h.apex_high]
lemma x_lt (h : Fan q ℓ r f v) {j k : ℕ} (hjk : j < k) (hk : k ≤ r) :
    q (f j) 0 < q (f k) 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h' | rfl
    · exact (ih h' (by omega)).trans (h.mono k (by omega))
    · exact h.mono j (by omega)
lemma inj (h : Fan q ℓ r f v) {j k : ℕ} (hj : j ≤ r) (hk : k ≤ r) (e : f j = f k) : j = k := by
  rcases lt_trichotomy j k with h' | h' | h'
  · have := h.x_lt h' hk
    rw [e] at this
    exact absurd this (lt_irrefl _)
  · exact h'
  · have := h.x_lt h' hj
    rw [e] at this
    exact absurd this (lt_irrefl _)
lemma orient (h : Fan q ℓ r f v) {j : ℕ} (hj : j < r) :
    0 < det2 (q (f (j + 1)) - q (f j)) (q v - q (f j)) := by
  have hA := h.mem j hj.le
  have hB := h.mem (j + 1) hj
  have yA := h.low j hj.le
  have yB := h.low (j + 1) hj
  have hw := h.mono j hj
  have hd := h.sep j hj
  have hd2 : 1 ≤ (q (f j) 0 - q (f (j + 1)) 0) ^ 2 + (q (f j) 1 - q (f (j + 1)) 1) ^ 2 := by
    rw [← dist_sq_eq]
    nlinarith
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s0 := Real.sqrt_nonneg 3
  have s17 : (17 : ℝ) / 10 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have xA0 : 0 ≤ q (f j) 0 := by
    have h1 := hA.1
    have h2 := hA.2.1
    nlinarith
  have xA1 : q (f j) 0 ≤ ℓ := by
    have h1 := hA.1
    have h2 := hA.2.2
    nlinarith
  have hdy : (q (f j) 1 - q (f (j + 1)) 1) ^ 2 < 1 / 4 := by
    nlinarith [hA.1, hB.1]
  have hw' : (86 : ℝ) / 100 < q (f (j + 1)) 0 - q (f j) 0 := by nlinarith
  have hH : (17 : ℝ) / 20 * ℓ - 1 / 2 ≤ ℓ * Real.sqrt 3 / 2 - q (f j) 1 := by
    nlinarith [h.hℓ]
  have h1 : (86 : ℝ) / 100 * (17 / 20 * ℓ - 1 / 2) <
      (q (f (j + 1)) 0 - q (f j) 0) * (ℓ * Real.sqrt 3 / 2 - q (f j) 1) := by
    have hpos : (0 : ℝ) < 17 / 20 * ℓ - 1 / 2 := by linarith [h.hℓ]
    exact mul_lt_mul hw' hH hpos (by linarith)
  have h2 : (q (f (j + 1)) 1 - q (f j) 1) * (ℓ / 2 - q (f j) 0) ≤ 1 / 2 * (ℓ / 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num)
    · rw [abs_le]
      constructor <;> linarith [hA.1, hB.1]
    · rw [abs_le]
      constructor <;> linarith
  rw [h.apex]
  simp only [det2, triV2_zero, triV2_one, PiLp.sub_apply]
  linarith [h.hℓ]
noncomputable def slope (ℓ : ℝ) (p : P2) : ℝ := (p 0 - ℓ / 2) / (ℓ * Real.sqrt 3 / 2 - p 1)
lemma slope_mono (h : Fan q ℓ r f v) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ r) :
    slope ℓ (q (f j)) ≤ slope ℓ (q (f k)) := by
  induction k with
  | zero =>
    rw [Nat.le_zero.mp hjk]
  | succ k ih =>
    rcases Nat.of_le_succ hjk with h' | rfl
    · refine (ih h' (by omega)).trans ?_
      have ho := h.orient (j := k) (by omega)
      have yA := h.low k (by omega)
      have yB := h.low (k + 1) hk
      have hH := h.apex_high
      unfold slope
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      rw [h.apex] at ho
      simp only [det2, triV2_zero, triV2_one, PiLp.sub_apply] at ho
      nlinarith
    · exact le_rfl
lemma slope_open (h : Fan q ℓ r f v) {j : ℕ} (hj : j < r) {p : P2}
    (hp : openTriPt (q (f j)) (q (f (j + 1))) (q v) p) :
    slope ℓ (q (f j)) < slope ℓ p ∧ slope ℓ p < slope ℓ (q (f (j + 1))) := by
  have ho := h.orient hj
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hpe⟩ := openTriPt_barycentric ho hp
  have yA := h.low j hj.le
  have yB := h.low (j + 1) hj
  have hH := h.apex_high
  have p0 : p 0 = α * q (f j) 0 + β * q (f (j + 1)) 0 + γ * (ℓ / 2) := by
    rw [hpe, h.apex]; simp [triV2_zero]
  have p1 : p 1 = α * q (f j) 1 + β * q (f (j + 1)) 1 + γ * (ℓ * Real.sqrt 3 / 2) := by
    rw [hpe, h.apex]; simp [triV2_one]
  have hg : γ = 1 - α - β := by linarith
  have q0 : p 0 - ℓ / 2 = α * (q (f j) 0 - ℓ / 2) + β * (q (f (j + 1)) 0 - ℓ / 2) := by
    rw [p0, hg]; ring
  have q1 : ℓ * Real.sqrt 3 / 2 - p 1 = α * (ℓ * Real.sqrt 3 / 2 - q (f j) 1) +
      β * (ℓ * Real.sqrt 3 / 2 - q (f (j + 1)) 1) := by
    rw [p1, hg]; ring
  have hpH : 0 < ℓ * Real.sqrt 3 / 2 - p 1 := by
    rw [q1]
    exact add_pos (mul_pos hα (by linarith)) (mul_pos hβ (by linarith))
  rw [h.apex] at ho
  simp only [det2, triV2_zero, triV2_one, PiLp.sub_apply] at ho
  have key : (q (f j) 0 - ℓ / 2) * (ℓ * Real.sqrt 3 / 2 - q (f (j + 1)) 1) <
      (q (f (j + 1)) 0 - ℓ / 2) * (ℓ * Real.sqrt 3 / 2 - q (f j) 1) := by
    nlinarith
  unfold slope
  constructor
  · rw [div_lt_div_iff₀ (by linarith) hpH, q0, q1]
    nlinarith [mul_lt_mul_of_pos_left key hβ]
  · rw [div_lt_div_iff₀ hpH (by linarith), q0, q1]
    nlinarith [mul_lt_mul_of_pos_left key hα]
lemma cover (h : Fan q ℓ r f v) {p : P2} (hp : p ∈ eqTriHalf ℓ) (hy : 1 / 2 ≤ p 1) :
    ∃ j < r, ClosedTri (q (f j)) (q (f (j + 1))) (q v) p := by
  set g : ℕ → ℝ := fun j => det2 (q (f j) - q v) (p - q v) with hg
  have g0 : 0 ≤ g 0 := by
    have e : g 0 = ℓ / 2 * (Real.sqrt 3 * p 0 - p 1) := by
      simp only [hg, h.first, h.apex, det2, triV0_apply, triV2_zero, triV2_one, PiLp.sub_apply]
      ring
    rw [e]
    exact mul_nonneg (by linarith [h.hℓ]) hp.2.1
  have gr : g r ≤ 0 := by
    have e : g r = -(ℓ / 2 * (Real.sqrt 3 * (ℓ - p 0) - p 1)) := by
      simp only [hg, h.last, h.apex, det2, triV1_zero, triV1_one, triV2_zero, triV2_one,
        PiLp.sub_apply]
      ring
    rw [e]
    exact neg_nonpos.mpr (mul_nonneg (by linarith [h.hℓ]) hp.2.2)
  have ivt : ∀ k, 0 < k → g k ≤ 0 → ∃ j < k, 0 ≤ g j ∧ g (j + 1) ≤ 0 := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro _ hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact ⟨0, by omega, g0, hk⟩
      · rcases le_or_gt (g k) 0 with h' | h'
        · obtain ⟨j, hj, hjj⟩ := ih hk0 h'
          exact ⟨j, by omega, hjj⟩
        · exact ⟨k, by omega, h'.le, hk⟩
  obtain ⟨j, hj, a, b⟩ := ivt r h.hr gr
  refine ⟨j, hj, ?_⟩
  have ho := h.orient hj
  have e2 : det2 (q v - q (f (j + 1))) (p - q (f (j + 1))) = -g (j + 1) := by
    simp only [hg, det2, PiLp.sub_apply]
    ring
  have hsum := det2_sides_sum (q (f j)) (q (f (j + 1))) (q v) p
  rw [e2] at hsum
  refine ⟨?_, by rw [e2]; linarith, a⟩
  by_contra hc
  have hbar := det2_bary (q (f j)) (q (f (j + 1))) (q v) p 1
  rw [e2] at hbar
  change det2 (q (f (j + 1)) - q (f j)) (q v - q (f j)) * p 1 = -g (j + 1) * q (f j) 1 +
    g j * q (f (j + 1)) 1 + _ * q v 1 at hbar
  change det2 (q (f (j + 1)) - q (f j)) (p - q (f j)) + -g (j + 1) + g j = _ at hsum
  have yA := h.low j hj.le
  have yB := h.low (j + 1) hj
  have hH := h.apex_high
  have hv : q v 1 = ℓ * Real.sqrt 3 / 2 := by rw [h.apex]; simp [triV2_one]
  rw [hv] at hbar
  set S0 := det2 (q (f (j + 1)) - q (f j)) (q v - q (f j))
  set d := det2 (q (f (j + 1)) - q (f j)) (p - q (f j))
  have hd : d < 0 := lt_of_not_ge hc
  nlinarith [mul_le_mul_of_nonneg_left hy ho.le, mul_le_mul_of_nonneg_left yA.le
    (neg_nonneg.mpr b), mul_le_mul_of_nonneg_left yB.le a,
    mul_neg_of_neg_of_pos hd (show (0 : ℝ) < ℓ * Real.sqrt 3 / 2 - 1 / 2 by linarith)]
end Fan
def fanTris (f : ℕ → Fin n) (v : Fin n) (r : ℕ) : Finset (Tri n) :=
  (Finset.range r).image fun j => canonTri (f j) (f (j + 1)) v
def fanBdry (f : ℕ → Fin n) (v : Fin n) (r : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.range r).image (fun j => (f j, f (j + 1))) ∪ {(f r, v), (v, f 0)}
lemma fanBdry_sum {q : Fin n → P2} {ℓ : ℝ} {r : ℕ} {f : ℕ → Fin n} {v : Fin n}
    (h : Fan q ℓ r f v) (g : Fin n × Fin n → ℝ) :
    ∑ e ∈ fanBdry f v r, g e =
      (∑ j ∈ Finset.range r, g (f j, f (j + 1))) + (g (f r, v) + g (v, f 0)) := by
  have hdisj : Disjoint ((Finset.range r).image (fun j => (f j, f (j + 1))))
      {(f r, v), (v, f 0)} := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    have hj' := Finset.mem_range.mp hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he'
    rcases he' with ⟨_, e⟩ | ⟨e, _⟩
    · exact h.apex_ne hj' e
    · exact h.apex_ne hj'.le e
  have hne : (f r, v) ≠ (v, f 0) := by
    intro e
    exact h.apex_ne le_rfl (Prod.mk.inj e).1
  rw [fanBdry, Finset.sum_union hdisj, Finset.sum_pair hne, Finset.sum_image]
  intro j hj k hk e
  exact h.inj (Finset.mem_range.mp hj).le (Finset.mem_range.mp hk).le (Prod.mk.inj e).1
lemma fan_valid {q : Fin n → P2} {ℓ : ℝ} {r : ℕ} {f : ℕ → Fin n} {v : Fin n}
    (h : Fan q ℓ r f v) : IsValidTri q (fanBdry f v r) (fanTris f v r) := by
  classical
  have mem : ∀ t ∈ fanTris f v r, ∃ j < r, t = canonTri (f j) (f (j + 1)) v := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨j, Finset.mem_range.mp hj, rfl⟩
  have tmem : ∀ j < r, canonTri (f j) (f (j + 1)) v ∈ fanTris f v r := fun j hj =>
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
  have edges : ∀ j (d : Fin n × Fin n), d ∈ triEdges (canonTri (f j) (f (j + 1)) v) ↔
      d = (f j, f (j + 1)) ∨ d = (f (j + 1), v) ∨ d = (v, f j) := by
    intro j d
    rw [canonTri_edges]
    simp
  have uniq : ∀ j < r, ∀ k < r, ∀ d, d ∈ triEdges (canonTri (f j) (f (j + 1)) v) →
      d ∈ triEdges (canonTri (f k) (f (k + 1)) v) → j = k := by
    intro j hj k hk d h1 h2
    rw [edges] at h1 h2
    have a1 := h.apex_ne (j := j) hj.le
    have a2 := h.apex_ne (j := j + 1) hj
    have b1 := h.apex_ne (j := k) hk.le
    have b2 := h.apex_ne (j := k + 1) hk
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with e | e | e <;>
      simp only [Prod.mk.injEq] at e
    · exact h.inj hj.le hk.le e.1
    · exact absurd e.2 a2
    · exact absurd e.1 a1
    · exact absurd e.2.symm b2
    · have := h.inj (j := j + 1) (k := k + 1) hj hk e.1
      omega
    · exact absurd e.1 a2
    · exact absurd e.1.symm b1
    · exact absurd e.1.symm b2
    · exact h.inj hj.le hk.le e.2
  have le_one : ∀ d, ((fanTris f v r).filter (fun t => d ∈ triEdges t)).card ≤ 1 := by
    intro d
    refine Finset.card_le_one.mpr fun s hs s' hs' => ?_
    obtain ⟨hsF, hse⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsF', hse'⟩ := Finset.mem_filter.mp hs'
    obtain ⟨j, hj, rfl⟩ := mem s hsF
    obtain ⟨k, hk, rfl⟩ := mem s' hsF'
    rw [uniq j hj k hk d hse hse']
  have one : ∀ d, ∀ j < r, d ∈ triEdges (canonTri (f j) (f (j + 1)) v) →
      ((fanTris f v r).filter (fun t => d ∈ triEdges t)).card = 1 := by
    intro d j hj hd
    refine le_antisymm (le_one d) (Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨tmem j hj, hd⟩⟩)
  have zero : ∀ d, (∀ j < r, d ∉ triEdges (canonTri (f j) (f (j + 1)) v)) →
      ((fanTris f v r).filter (fun t => d ∈ triEdges t)).card = 0 := by
    intro d hd
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht
    obtain ⟨j, hj, rfl⟩ := mem t ht
    exact hd j hj
  refine ⟨?_, ?_, ?_, le_one, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := mem t ht
    obtain ⟨d1, d2, d3⟩ := tri_distinct_of_det2_pos (q := q) (h.orient hj)
    exact canonTri_canon d1 d2 d3
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := mem t ht
    rw [canonTri_det2]
    exact h.orient hj
  · intro t ht t' ht' hne p ⟨hp, hp'⟩
    obtain ⟨j, hj, rfl⟩ := mem t ht
    obtain ⟨k, hk, rfl⟩ := mem t' ht'
    rw [canonTri_open] at hp hp'
    have a := h.slope_open hj hp
    have b := h.slope_open hk hp'
    rcases lt_trichotomy j k with hjk | hjk | hjk
    · have := h.slope_mono (j := j + 1) (k := k) hjk hk.le
      linarith [a.2, b.1]
    · exact hne (by rw [hjk])
    · have := h.slope_mono (j := k + 1) (k := j) hjk hj.le
      linarith [a.1, b.2]
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      have hj' := Finset.mem_range.mp hj
      refine ⟨one _ j hj' ((edges _ _).mpr (Or.inl rfl)), zero _ fun k hk hm => ?_⟩
      rw [edges] at hm
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hm
      rcases hm with ⟨e1, e2⟩ | ⟨_, e⟩ | ⟨e, _⟩
      · have x1 := h.inj (j := j + 1) (k := k) hj' hk.le e1
        have x2 := h.inj (j := j) (k := k + 1) hj'.le hk e2
        omega
      · exact h.apex_ne hj'.le e
      · exact h.apex_ne (j := j + 1) hj' e
    · have hr := h.hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · have hr1 : r - 1 + 1 = r := by omega
        refine ⟨one _ (r - 1) (by omega) ((edges _ _).mpr (by rw [hr1]; simp)),
          zero _ fun k hk hm => ?_⟩
        rw [edges] at hm
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hm
        rcases hm with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, e⟩
        · exact h.apex_ne hk.le e.symm
        · exact h.apex_ne (j := k + 1) hk e.symm
        · have := h.inj (j := r) (k := k) le_rfl hk.le e
          omega
      · refine ⟨one _ 0 hr ((edges _ _).mpr (by simp)), zero _ fun k hk hm => ?_⟩
        rw [edges] at hm
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hm
        rcases hm with ⟨_, e⟩ | ⟨e, _⟩ | ⟨e, _⟩
        · exact h.apex_ne (j := k + 1) hk e.symm
        · have := h.inj (j := 0) (k := k + 1) (by omega) hk e
          omega
        · exact h.apex_ne (Nat.zero_le r) e
  · have half : ∀ e : Fin n × Fin n, e ∉ fanBdry f v r →
        ((fanTris f v r).filter (fun t => e ∈ triEdges t)).card = 1 →
        ((fanTris f v r).filter (fun t => e.swap ∈ triEdges t)).card = 1 := by
      intro e he hc
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (by rw [hc]; exact Nat.one_pos)
      obtain ⟨htF, het⟩ := Finset.mem_filter.mp ht
      obtain ⟨j, hj, rfl⟩ := mem t htF
      rw [edges] at het
      rcases het with rfl | rfl | rfl
      · exact absurd (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)) he
      · have hj1 : j + 1 < r := by
          rcases Nat.lt_or_ge (j + 1) r with h' | h'
          · exact h'
          · have e : j + 1 = r := by omega
            exact absurd (Finset.mem_union_right _ (by rw [e]; simp)) he
        exact one _ (j + 1) hj1 ((edges _ _).mpr (by simp))
      · have hj0 : 0 < j := by
          rcases Nat.eq_zero_or_pos j with rfl | h'
          · exact absurd (Finset.mem_union_right _ (by simp)) he
          · exact h'
        have e : j - 1 + 1 = j := by omega
        exact one _ (j - 1) (by omega) ((edges _ _).mpr (by rw [e]; simp))
    intro e he hs
    have a := le_one e
    have b := le_one e.swap
    have c := half e he
    have d := half e.swap hs
    rw [Prod.swap_swap] at d
    omega
lemma fan_stage {q : Fin n → P2} {ℓ : ℝ} {r : ℕ} {f : ℕ → Fin n} {v : Fin n}
    (h : Fan q ℓ r f v) :
    Stage q {p | p ∈ eqTriHalf ℓ ∧ 1 / 2 ≤ p 1}
      (∑ e ∈ fanBdry f v r, dist (q e.1) (q e.2))
      (∑ e ∈ fanBdry f v r, crossO 0 (q e.1) (q e.2))
      (insert v ((Finset.range (r + 1)).image f)) (fanTris f v r) (fanBdry f v r) := by
  classical
  refine ⟨fan_valid h, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      have hj' := Finset.mem_range.mp hj
      intro e
      have := h.inj (j := j) (k := j + 1) hj'.le hj' e
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact h.apex_ne le_rfl
      · exact (h.apex_ne (Nat.zero_le r)).symm
  · intro t ht e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    have hj' := Finset.mem_range.mp hj
    have m : ∀ k ≤ r, f k ∈ insert v ((Finset.range (r + 1)).image f) := fun k hk =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    rw [canonTri_edges] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨m j hj'.le, m (j + 1) hj'⟩
    · exact ⟨m (j + 1) hj', Finset.mem_insert_self _ _⟩
    · exact ⟨Finset.mem_insert_self _ _, m j hj'.le⟩
  · rintro p ⟨hp, hy⟩
    obtain ⟨j, hj, hc⟩ := h.cover hp hy
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj), ?_⟩
    unfold InTri
    rw [closedTri_canonTri]
    exact hc
  · have hU : (insert v ((Finset.range (r + 1)).image f)).card = r + 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Finset.card_range]
      · intro j hj k hk e
        simp only [Finset.coe_range, Set.mem_Iio] at hj hk
        exact h.inj (by omega) (by omega) e
      · rw [Finset.mem_image]
        rintro ⟨j, hj, e⟩
        exact h.apex_ne (by have := Finset.mem_range.mp hj; omega) e
    have hF : (fanTris f v r).card = r := by
      rw [fanTris, Finset.card_image_of_injOn, Finset.card_range]
      intro j hj k hk e
      simp only [Finset.coe_range, Set.mem_Iio] at hj hk
      have m : (f j, f (j + 1)) ∈ triEdges (canonTri (f k) (f (k + 1)) v) := by
        have e' : canonTri (f j) (f (j + 1)) v = canonTri (f k) (f (k + 1)) v := e
        rw [← e', canonTri_edges]
        simp
      rw [canonTri_edges] at m
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at m
      rcases m with ⟨e1, _⟩ | ⟨_, e2⟩ | ⟨e1, _⟩
      · exact h.inj hj.le hk.le e1
      · exact absurd e2 (h.apex_ne hj)
      · exact absurd e1 (h.apex_ne hj.le)
    have hB : (fanBdry f v r).card = r + 2 := by
      have := fanBdry_sum h (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
      have e : ((fanBdry f v r).card : ℝ) = ((r + 2 : ℕ) : ℝ) := by
        rw [this]; push_cast; ring
      exact_mod_cast e
    omega
theorem chainBound : ChainBound := by
  intro n ℓ q hℓ hmem hsep ⟨i0, h0⟩ ⟨i1, h1⟩ ⟨v, h2⟩ r f hmono hlow
  have hinj : Function.Injective q := by
    intro i j e
    by_contra hne
    have := hsep i j hne
    rw [e, dist_self] at this
    linarith
  have low : ∀ j ≤ r, q (f j) 1 < 1 / 2 := fun j hj => (hlow _).mpr ⟨j, hj, rfl⟩
  have x_lt : ∀ j k, j < k → k ≤ r → q (f j) 0 < q (f k) 0 := by
    intro j k hjk hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h' | rfl
      · exact (ih h' (by omega)).trans (hmono k (by omega))
      · exact hmono j (by omega)
  have s0 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have xbounds : ∀ i, 0 ≤ q i 0 ∧ q i 0 ≤ ℓ := by
    intro i
    obtain ⟨a, b, c⟩ := hmem i
    constructor <;> nlinarith
  obtain ⟨j0, hj0, e0⟩ := (hlow i0).mp (by rw [h0]; simp [triV0_apply])
  obtain ⟨j1, hj1, e1⟩ := (hlow i1).mp (by rw [h1]; simp [triV1_one])
  have first : q (f 0) = triV0 := by
    rcases Nat.eq_zero_or_pos j0 with rfl | hpos
    · rw [e0, h0]
    · have := x_lt 0 j0 hpos hj0
      rw [e0, h0] at this
      simp only [triV0_apply] at this
      linarith [(xbounds (f 0)).1]
  have last : q (f r) = triV1 ℓ := by
    rcases hj1.eq_or_lt with rfl | hlt
    · rw [e1, h1]
    · have := x_lt j1 r hlt le_rfl
      rw [e1, h1] at this
      simp only [triV1_zero] at this
      linarith [(xbounds (f r)).2]
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · have e : (triV1 ℓ) 0 = triV0 0 := by rw [← last, first]
      simp only [triV0_apply, triV1_zero] at e
      linarith
    · exact h
  have hfan : Fan q ℓ r f v :=
    { hℓ := hℓ
      hr := hr
      apex := h2
      mem := fun j _ => hmem _
      low := low
      mono := hmono
      sep := fun j hj => hsep _ _ fun e => by
        have := hmono j hj
        rw [e] at this
        exact lt_irrefl _ this
      first := first
      last := last }
  have hΩ : ∀ x ∉ insert v ((Finset.range (r + 1)).image f),
      q x ∈ {p | p ∈ eqTriHalf ℓ ∧ 1 / 2 ≤ p 1} := by
    intro x hx
    refine ⟨hmem x, le_of_not_gt fun h => hx ?_⟩
    obtain ⟨j, hj, e⟩ := (hlow x).mp h
    exact Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), e⟩)
  obtain ⟨F, B, hst⟩ := stage_univ hinj (fan_stage hfan) hΩ
  have heuler : 2 * n = 2 + F.card + B.card := by
    have := hst.euler
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hfg := folkman_graham_of_valid_tri hst.valid hst.irrefl heuler hsep
  rw [hst.len, hst.area, fanBdry_sum hfan (fun e => dist (q e.1) (q e.2)),
    fanBdry_sum hfan (fun e => crossO 0 (q e.1) (q e.2))] at hfg
  simp only [first, last, h2] at hfg
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have side1 : dist (triV1 ℓ) (triV2 ℓ) = ℓ := by
    have e : dist (triV1 ℓ) (triV2 ℓ) ^ 2 = ℓ ^ 2 := by
      rw [dist_sq_eq]
      simp only [triV1_zero, triV1_one, triV2_zero, triV2_one]
      linear_combination (ℓ ^ 2 / 4) * s3
    exact (sq_eq_sq₀ dist_nonneg (by linarith)).mp e
  have side2 : dist (triV2 ℓ) triV0 = ℓ := by
    have e : dist (triV2 ℓ) triV0 ^ 2 = ℓ ^ 2 := by
      rw [dist_sq_eq]
      simp only [triV0_apply, triV2_zero, triV2_one]
      linear_combination (ℓ ^ 2 / 4) * s3
    exact (sq_eq_sq₀ dist_nonneg (by linarith)).mp e
  have cr1 : crossO 0 (triV1 ℓ) (triV2 ℓ) = ℓ ^ 2 * Real.sqrt 3 / 2 := by
    simp only [crossO, det2, sub_zero, triV1_zero, triV1_one, triV2_zero, triV2_one]
    ring
  have cr2 : crossO 0 (triV2 ℓ) triV0 = 0 := by
    simp only [crossO, det2, sub_zero, triV0_apply, triV2_zero, triV2_one]
    ring
  rw [side1, side2, cr1, cr2] at hfg
  set T := ∑ j ∈ Finset.range r,
    (q (f (j + 1)) 0 - q (f j) 0) * (q (f j) 1 + q (f (j + 1)) 1) with hT
  set L := ∑ j ∈ Finset.range r, dist (q (f j)) (q (f (j + 1))) with hL
  have hW : ∑ j ∈ Finset.range r, (q (f (j + 1)) 0 - q (f j) 0) = ℓ := by
    rw [Finset.sum_range_sub (fun j => q (f j) 0), first, last]
    simp [triV0_apply, triV1_zero]
  have hcross : ∑ j ∈ Finset.range r, crossO 0 (q (f j)) (q (f (j + 1))) = -T := by
    have e : ∀ j, crossO 0 (q (f j)) (q (f (j + 1))) =
        -((q (f (j + 1)) 0 - q (f j) 0) * (q (f j) 1 + q (f (j + 1)) 1)) +
          (q (f (j + 1)) 0 * q (f (j + 1)) 1 - q (f j) 0 * q (f j) 1) := by
      intro j
      simp only [crossO, det2, sub_zero]
      ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_range_sub (fun j => q (f j) 0 * q (f j) 1), first, last]
    simp [triV0_apply, triV1_zero, triV1_one, hT]
  rw [hcross] at hfg
  have hfg' : (n : ℝ) ≤ -T / Real.sqrt 3 + ℓ ^ 2 / 2 + L / 2 + ℓ + 1 := by
    refine hfg.trans (le_of_eq ?_)
    field_simp
    ring
  have hgoal : ∑ j ∈ Finset.range r,
      ((q (f (j + 1)) 0 - q (f j) 0) * (q (f j) 1 + q (f (j + 1)) 1) / Real.sqrt 3 -
        (dist (q (f j)) (q (f (j + 1))) - (q (f (j + 1)) 0 - q (f j) 0)) / 2) =
      T / Real.sqrt 3 - (L - ℓ) / 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_sub_distrib, hW]
  rw [hgoal]
  rw [neg_div] at hfg'
  linarith
end ErdosOler.Disk
end
section
namespace ErdosOler.Split.Half
open scoped BigOperators
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.Close1 ErdosOler.Close1B ErdosOler.Foundations.F1
open ErdosOler.Structure ErdosOler.Disk
lemma side_nonneg {m : ℕ} [NeZero m] (W : Walls m) (i : ZMod m) (x : Fin W.n) :
    0 ≤ det2 (W.e i) (W.q x - W.o i) :=
  W.q_side i x
lemma region {m : ℕ} [NeZero m] (W : Walls m)
    (hsat : ∃ K : Set P2, Convex ℝ K ∧ (∀ i, W.q i ∈ K) ∧ ∀ z ∈ K, ∃ i, dist z (W.q i) < 1) :
    ∃ K : Set ℂ, Convex ℝ K ∧ (∀ x, toC (W.q x) ∈ K) ∧ ∀ z ∈ K, ∃ x, dist z (toC (W.q x)) < 1 := by
  obtain ⟨K, hK, hmem, hsat⟩ := hsat
  refine ⟨ofC ⁻¹' K, hK.linear_preimage ofC, fun x => ?_, fun z hz => ?_⟩
  · rw [Set.mem_preimage, ofC_toC]
    exact hmem x
  · obtain ⟨x, hx⟩ := hsat _ hz
    refine ⟨x, ?_⟩
    rwa [← toC_ofC z, dist_toC]
lemma config {k s : ℕ} [NeZero (s * k)] (W : Walls (s * k)) (hk : 3 ≤ k)
    (hsat : ∃ K : Set P2, Convex ℝ K ∧ (∀ i, W.q i ∈ K) ∧ ∀ z ∈ K, ∃ i, dist z (W.q i) < 1)
    (hn : s = 3 ∧ 2 * W.n = k * (k + 3) ∨ s = 4 ∧ W.n = k * (k + 2))
    (δ : ZMod (s * k)) (r : ℂ) (hr : ‖r‖ = 1) (j : ZMod (s * k) → ℕ)
    (hj : j = fun i : ZMod (s * k) =>
      if s = 3 then 2 * (i.val / k) else [0, 1, 3, 4].getD (i.val / k) 0)
    (he : ∀ i, toC (W.e (i + δ)) = r * Complex.exp (Real.pi / 3 * Complex.I) ^ j i)
    (hu : ∀ i, j (i + 1) ≠ j i → W.u (i + 1 + δ) = 0) :
    ∃ (k n s : ℕ) (_ : NeZero (s * k)) (q : Fin n → ℂ) (c : ZMod (s * k) → Fin n) (r : ℂ)
     (o : ZMod (s * k) → ℂ) (u : ZMod (s * k) → ℝ),
     let D := fun x y z : ℂ => (star (y - x) * (z - x)).im
     let j := fun i : ZMod (s * k) =>
      if s = 3 then 2 * (i.val / k) else [0, 1, 3, 4].getD (i.val / k) 0
     let e := fun i => r * Complex.exp (Real.pi / 3 * Complex.I) ^ j i
     let h := fun i x => (star (e i) * (x - q (c i))).re
     let l := fun i => h i (q (c (i + 1)))
     3 ≤ k ∧ (s = 3 ∧ 2 * n = k * (k + 3) ∨ s = 4 ∧ n = k * (k + 2)) ∧ ‖r‖ = 1 ∧
     c.Injective ∧
     (∀ x y, x ≠ y → 1 ≤ dist (q x) (q y)) ∧
     (∀ i, let d := fun x => D (o i) (o i + e i) (q x)
      0 ≤ u i ∧ u i < 1 / 2 ∧ (j (i + 1) ≠ j i → u (i + 1) = 0) ∧ d (c i) = u i ∧
      d (c (i + 1)) = u (i + 1) ∧
      0 < l i ∧ dist (q (c i)) (q (c (i + 1))) < √3 ∧ ∀ x, 0 ≤ d x ∧ (x ≠ c i →
       x ≠ c (i + 1) →
       h i (q x) ≤ 0 ∨ l i ≤ h i (q x) ∨ 0 < D (q (c i)) (q (c (i + 1))) (q x))) ∧
     ∑ i, l i ≤ s * k ∧
     ∑ i, (2 / √3 * (D 0 (q (c i)) (q (c (i + 1))) + l i * (u i + u (i + 1))) + l i) < 2 * n ∧
     ∃ K : Set ℂ, Convex ℝ K ∧ (∀ x, q x ∈ K) ∧ ∀ z ∈ K, ∃ x, dist z (q x) < 1 := by
  subst hj
  have hsucc : ∀ i : ZMod (s * k), i + 1 + δ = i + δ + 1 := fun i => add_right_comm _ _ _
  have hcinj : Function.Injective fun i => W.c (i + δ) :=
    W.c_inj.comp (add_left_injective δ)
  refine ⟨k, W.n, s, inferInstance, fun v => toC (W.q v), fun i => W.c (i + δ), r,
    fun i => toC (W.o (i + δ)), fun i => W.u (i + δ), ?_⟩
  intro D j e h l
  have hD : ∀ a b c : P2, D (toC a) (toC b) (toC c) = det2 (b - a) (c - a) :=
    fun a b c => im_toC a b a c
  have hee : ∀ i, e i = toC (W.e (i + δ)) := fun i => (he i).symm
  have hh : ∀ i (x : P2), h i (toC x) = dot2 (W.e (i + δ)) (x - W.q (W.c (i + δ))) := by
    intro i x
    change (star (e i) * (toC x - toC (W.q (W.c (i + δ))))).re = _
    rw [hee, re_toC]
  have hl : ∀ i, l i =
      dot2 (W.e (i + δ)) (W.q (W.c (i + δ + 1)) - W.q (W.c (i + δ))) := by
    intro i
    change h i (toC (W.q (W.c (i + 1 + δ)))) = _
    rw [hh, hsucc]
  have hsuml : ∑ i, l i = W.p0 := by
    rw [W.hp0, Finset.sum_congr rfl fun i _ => hl i]
    exact Equiv.sum_comp (Equiv.addRight δ) fun i =>
      dot2 (W.e i) (W.q (W.c (i + 1)) - W.q (W.c i))
  refine ⟨hk, hn, hr, hcinj, fun x y hxy => ?_, fun i => ?_, ?_, ?_, region W hsat⟩
  · rw [dist_toC]; exact W.hq_sep x y hxy
  · intro d
    beta_reduce
    have hd : ∀ v, d v = det2 (W.e (i + δ)) (W.q v - W.o (i + δ)) := by
      intro v
      change D (toC (W.o (i + δ))) (toC (W.o (i + δ)) + e i) (toC (W.q v)) = _
      rw [hee]
      exact im_toC_side _ _ _
    refine ⟨W.u_nonneg _, W.u_lt _, hu i, ?_, ?_, ?_, ?_, fun x => ⟨?_, fun hx hx1 => ?_⟩⟩
    · rw [hd]; exact W.u_left _
    · rw [hd]
      rw [hsucc]
      exact W.u_right _
    · rw [hl]; exact W.link_pos _
    · rw [dist_toC, hsucc]; exact W.link_lt _
    · rw [hd]; exact side_nonneg W _ _
    · rw [hsucc] at hx1 ⊢
      rcases W.link_side (i + δ) x hx hx1 with h1 | h1 | h1
      · left; rw [hh]; exact h1
      · right; left
        rw [hh, hl]
        have : ∀ e a b x : P2, dot2 e (x - a) = dot2 e (b - a) + dot2 e (x - b) := by
          intro e a b x
          simp only [dot2, p2_sub_zero, p2_sub_one]
          ring
        rw [this _ (W.q (W.c (i + δ))) (W.q (W.c (i + δ + 1))) (W.q x)]
        exact le_add_of_nonneg_right h1
      · right; right; rw [hD]; exact h1
  · rw [hsuml]; exact_mod_cast W.p0_le
  · have hterm : ∀ i, 2 / √3 * (D 0 (toC (W.q (W.c (i + δ)))) (toC (W.q (W.c (i + 1 + δ)))) +
          l i * (W.u (i + δ) + W.u (i + 1 + δ))) + l i =
        (fun a => 2 / √3 * (crossO 0 (W.q (W.c a)) (W.q (W.c (a + 1))) +
          dot2 (W.e a) (W.q (W.c (a + 1)) - W.q (W.c a)) * (W.u a + W.u (a + 1))) +
          dot2 (W.e a) (W.q (W.c (a + 1)) - W.q (W.c a))) (i + δ) := by
      intro i
      rw [hl, hsucc]
      congr 3
      exact im_toC_zero _ _
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    refine lt_of_eq_of_lt (Equiv.sum_comp (Equiv.addRight δ) (fun a =>
      2 / √3 * (crossO 0 (W.q (W.c a)) (W.q (W.c (a + 1))) +
        dot2 (W.e a) (W.q (W.c (a + 1)) - W.q (W.c a)) * (W.u a + W.u (a + 1))) +
        dot2 (W.e a) (W.q (W.c (a + 1)) - W.q (W.c a)))) ?_
    have hA : 4 / √3 * W.A0 + W.p0 = ∑ a, (2 / √3 * (crossO 0 (W.q (W.c a)) (W.q (W.c (a + 1))) +
        dot2 (W.e a) (W.q (W.c (a + 1)) - W.q (W.c a)) * (W.u a + W.u (a + 1))) +
        dot2 (W.e a) (W.q (W.c (a + 1)) - W.q (W.c a))) := by
      rw [W.hA0, W.hp0, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.sum_div]
      simp only [Walls.e]
      ring
    rw [← hA]
    have := W.hE0_lt
    linarith
theorem w1 : W1 := by
  intro k0 a hk0 ha hpack hlt
  obtain ⟨hk, -, hδ0, hδ4, -, hE, hp⟩ := packs_counterexample_reduction hk0 ha hpack hlt
  generalize k0 - 1 = k at hk hδ0 hδ4 hE hp
  have : NeZero (3 * k) := ⟨by omega⟩
  have : NeZero (4 * k) := ⟨by omega⟩
  rcases shaped_exists chainBound hk hδ0 hδ4 hE hp with ⟨W, hn, hθ, hsat, hdir⟩ | ⟨W, hn, hθ, hsat, hdir⟩
  · have hn' : 2 * W.n = k * (k + 3) := by
      have h2 := two_mul_triNum k
      have h3 : (k + 1) * (k + 2) = k * (k + 3) + 2 := by ring
      omega
    have hbound : ∀ i : ZMod (3 * k), i.val / k < 3 := fun i =>
      Nat.div_lt_of_lt_mul ((ZMod.val_lt i).trans_eq (Nat.mul_comm 3 k))
    have hp2 : ∀ i : ZMod (3 * k), (W.p i).2.val = 2 * (i.val / k) := by
      intro i
      rw [hdir i ⟨i.val / k, hbound i⟩ rfl]
      exact (by decide : ∀ a : Fin 3, (triDir a).val = 2 * a.val) _
    refine config W hk hsat (Or.inl ⟨rfl, hn'⟩) 0 1 norm_one (fun i => 2 * (i.val / k))
      (funext fun i => (if_pos rfl).symm) (fun i => ?_) (fun i hi => ?_)
    · rw [add_zero, Walls.e, hp2, hθ]
      have := toC_unitVec_pow (60 * ((2 * (i.val / k) : ℕ) : ℝ)) 0 (2 * (i.val / k)) 0 0
        (by push_cast; ring)
      simpa [degToRad] using this
    · rw [add_zero]
      refine W.u_corner i fun h0 => hi ?_
      have := W.p_turn i
      rw [h0, Nat.cast_zero, add_zero] at this
      rw [← hp2, ← hp2, this]
  · have hn' : W.n = k * (k + 2) := by
      have h3 : (k + 1) ^ 2 = k * (k + 2) + 1 := by ring
      omega
    have hbound : ∀ i : ZMod (4 * k), i.val / k < 4 := fun i =>
      Nat.div_lt_of_lt_mul ((ZMod.val_lt i).trans_eq (Nat.mul_comm 4 k))
    set δ : ZMod (4 * k) := (k : ZMod (4 * k)) with hδ
    have hshift : ∀ i : ZMod (4 * k), (i + δ).val / k = (i.val / k + 1) % 4 := by
      intro i
      have hδv : δ.val = k := ZMod.val_natCast_of_lt (by omega)
      rw [ZMod.val_add, hδv, Nat.mod_mul_left_div_self, Nat.add_div_right _ (by omega)]
    set j : ZMod (4 * k) → ℕ := fun i => [0, 1, 3, 4].getD (i.val / k) 0 with hj
    have hp2 : ∀ i : ZMod (4 * k), (W.p (i + δ)).2 = (j i : ZMod 6) + 3 := by
      intro i
      rw [hdir (i + δ) ⟨(i.val / k + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ (hshift i).symm]
      have key : ∀ a : Fin 4, (![1, 3, 4, 0] : Fin 4 → ZMod 6) ⟨(a.val + 1) % 4,
          Nat.mod_lt _ (by norm_num)⟩ = (([0, 1, 3, 4].getD a.val 0 : ℕ) : ZMod 6) + 3 := by
        decide
      exact key ⟨i.val / k, hbound i⟩
    refine config W hk hsat (Or.inr ⟨rfl, hn'⟩) δ (Complex.exp ((degToRad 60 : ℂ) * Complex.I))
      (Complex.norm_exp_ofReal_mul_I _) j (funext fun i => (if_neg (by norm_num)).symm)
      (fun i => ?_) (fun i hi => ?_)
    · have key : ∀ a : Fin 4, ∃ m : ℤ,
          60 * (((((([0, 1, 3, 4].getD a.val 0 : ℕ) : ZMod 6) + 3).val : ℕ)) : ℝ) + (-120) =
          60 + 60 * (([0, 1, 3, 4].getD a.val 0 : ℕ) : ℝ) + 360 * m := by
        intro a
        fin_cases a
        · exact ⟨0, by
            rw [show (((([0, 1, 3, 4].getD 0 0 : ℕ) : ZMod 6) + 3).val) = 3 from rfl]
            norm_num⟩
        · exact ⟨0, by
            rw [show (((([0, 1, 3, 4].getD 1 0 : ℕ) : ZMod 6) + 3).val) = 4 from rfl]
            norm_num⟩
        · exact ⟨-1, by
            rw [show (((([0, 1, 3, 4].getD 2 0 : ℕ) : ZMod 6) + 3).val) = 0 from rfl]
            norm_num⟩
        · exact ⟨-1, by
            rw [show (((([0, 1, 3, 4].getD 3 0 : ℕ) : ZMod 6) + 3).val) = 1 from rfl]
            norm_num⟩
      obtain ⟨m, hm⟩ := key ⟨i.val / k, hbound i⟩
      rw [Walls.e, hp2, hθ]
      exact toC_unitVec_pow _ _ (j i) 60 m hm
    · rw [show i + 1 + δ = i + δ + 1 from add_right_comm _ _ _]
      refine W.u_corner _ fun h0 => hi ?_
      have h := W.p_turn (i + δ)
      rw [h0, Nat.cast_zero, add_zero,
        show i + δ + 1 = i + 1 + δ from add_right_comm _ _ _, hp2, hp2] at h
      have hlt : ∀ i : ZMod (4 * k), j i < 6 := fun i =>
        (by decide : ∀ a : Fin 4, [0, 1, 3, 4].getD a.val 0 < 6) ⟨i.val / k, hbound i⟩
      have h' := congrArg ZMod.val (add_right_cancel h)
      rwa [ZMod.val_natCast_of_lt (hlt _), ZMod.val_natCast_of_lt (hlt _)] at h'
end ErdosOler.Split.Half
end
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H1_R1.H1 :=
  ErdosOler.Split.Half.w1
