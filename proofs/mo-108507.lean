/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @AkiRA-COM-FP (upstream commit b519aa821fa2079d4d78eedf50e936c87fcd065e).
Proof from @apullin (PR #193146, commit 6b041e1eed80b4c56d5f63493503b8e1b0f961bb).
Source: https://github.com/apullin/open-math-agents/blob/6b041e1eed80b4c56d5f63493503b8e1b0f961bb/proofs/mo-108507.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_108507
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Prod

-- Problem: mo-108507
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- The compact-subset argument is due to Sean Eberhard in the MathOverflow discussion.
-- The contact counting follows Section 4 of Themis Mitsis, On a Problem Related to Sphere and Circle Packing,
-- https://fourier.math.uoc.gr/~mitsis/article/paper0.pdf
-- and Sections 2 and 3 of Wilhelm Schlag, A geometric proof of the circular maximal theorem,
-- https://gauss.math.yale.edu/~ws442/papers/dukecircles.pdf

/-! Geometry of upper arcs and their near contacts. -/
section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace OMA.MO108507

noncomputable section

abbrev XY := ℝ × ℝ

structure Arc where
  p : XY
  r : ℝ

structure Arc.Good (c : Arc) : Prop where
  x : |c.p.1| ≤ 1 / 32
  y : |c.p.2| ≤ 1 / 32
  lo : 3 / 4 ≤ c.r
  hi : c.r ≤ 5 / 4

def arcI : Set ℝ := Icc (-1 / 4) (1 / 4)

def up (s : ℝ) : ℝ := Real.sqrt (1 - s ^ 2)

def Arc.u (c : Arc) (w : ℝ) : ℝ := (w - c.p.1) / c.r

def Arc.height (c : Arc) (w : ℝ) : ℝ := c.p.2 + c.r * up (c.u w)

def Arc.strip (c : Arc) (δ : ℝ) : Set XY := {p | p.1 ∈ arcI ∧ |p.2 - c.height p.1| ≤ δ}

def Arc.slopeGap (c d : Arc) (w : ℝ) : ℝ := c.u w - d.u w

def Arc.qform (c d : Arc) : ℝ :=
  (c.p.1 - d.p.1) ^ 2 + (c.p.2 - d.p.2) ^ 2 - (c.r - d.r) ^ 2

lemma Arc.Good.pos {c : Arc} (hc : c.Good) : 0 < c.r := by linarith [hc.lo]

lemma Arc.abs_u_le {c : Arc} (hc : c.Good) {w : ℝ} (hw : w ∈ arcI) : |c.u w| ≤ 1 / 2 := by
  have hw' : |w| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
  have h := (abs_sub w c.p.1).trans (add_le_add hw' hc.x)
  rw [Arc.u, abs_div, abs_of_pos hc.pos]
  exact (div_le_iff₀ hc.pos).2 (by linarith [hc.lo])

lemma up_sq {s : ℝ} (hs : |s| ≤ 1 / 2) : (up s) ^ 2 = 1 - s ^ 2 := by
  rw [up, Real.sq_sqrt]
  nlinarith [abs_le.mp hs, sq_nonneg s]

lemma up_bounds {s : ℝ} (hs : |s| ≤ 1 / 2) : 3 / 4 ≤ up s ∧ up s ≤ 1 := by
  have h := up_sq hs
  have h₀ : 0 ≤ up s := Real.sqrt_nonneg _
  have hs' : s ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using hs)
  constructor <;> nlinarith [sq_nonneg s]

lemma abs_up_sub_le {s t : ℝ} (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2) :
    |up s - up t| ≤ |s - t| := by
  have H : (up s - up t) * (up s + up t) = (t - s) * (t + s) := by
    nlinarith [up_sq hs, up_sq ht]
  have habs : |up s - up t| * |up s + up t| = |t - s| * |t + s| := by
    simpa only [abs_mul] using congrArg abs H
  have hsum : 1 ≤ |up s + up t| := by linarith [le_abs_self (up s + up t),
    (up_bounds hs).1, (up_bounds ht).1]
  calc
    |up s - up t| ≤ |up s - up t| * |up s + up t| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum (abs_nonneg (up s - up t))
    _ = |t - s| * |t + s| := habs
    _ ≤ |s - t| := by
      rw [abs_sub_comm t s]
      have H' : |t + s| ≤ 1 := by linarith [(abs_add_le t s).trans (add_le_add ht hs)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left H' (abs_nonneg (s - t))

lemma slope_increase {s t : ℝ} (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2) (hst : s ≤ t) :
    (t - s) / 4 ≤ t / up t - s / up s := by
  have Hs := up_bounds hs
  have Ht := up_bounds ht
  have hs0 : 0 < up s := by linarith
  have ht0 : 0 < up t := by linarith
  have e : t * up s - s * up t = (t - s) * up s + s * (up s - up t) := by ring
  have hdiff : |up s - up t| ≤ t - s := by
    simpa only [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)] using abs_up_sub_le hs ht
  have hprod : |s * (up s - up t)| ≤ 1 / 2 * (t - s) := by
    rw [abs_mul]
    exact mul_le_mul hs hdiff (abs_nonneg _) (by norm_num)
  have H : (t - s) / 4 ≤ t * up s - s * up t := by
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left Hs.1 (sub_nonneg.mpr hst),
      neg_abs_le (s * (up s - up t))]
  rw [div_sub_div _ _ ht0.ne' hs0.ne']
  apply (le_div_iff₀ (mul_pos ht0 hs0)).2
  calc
    (t - s) / 4 * (up t * up s) ≤ (t - s) / 4 * 1 :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right Ht.2 hs0.le]) (by linarith)
    _ ≤ t * up s - up t * s := by simpa only [mul_one, mul_comm (up t) s] using H

lemma hasDerivAt_up {s : ℝ} (hs : |s| ≤ 1 / 2) : HasDerivAt up (-s / up s) s := by
  have hspos : 0 < 1 - s ^ 2 := by
    have : s ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using hs)
    linarith
  have h₂ : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s ^ (2 - 1)) s := by
    exact hasDerivAt_pow 2 s
  have h₁ := (hasDerivAt_const s (1 : ℝ)).sub h₂
  have h := h₁.sqrt (by exact hspos.ne')
  unfold up
  convert h using 1
  · funext t
    rfl
  · change -s / Real.sqrt (1 - s ^ 2) =
        (0 - 2 * s ^ (2 - 1)) / (2 * Real.sqrt (1 - s ^ 2))
    ring

lemma Arc.hasDerivAt_height {c : Arc} (hc : c.Good) {w : ℝ} (hw : w ∈ arcI) :
    HasDerivAt c.height (-(c.u w) / up (c.u w)) w := by
  have hu : HasDerivAt c.u (1 / c.r) w := by
    unfold Arc.u
    exact ((hasDerivAt_id w).sub_const c.p.1).div_const c.r
  have h := ((hasDerivAt_up (c.abs_u_le hc hw)).comp w hu).const_mul c.r |>.const_add c.p.2
  convert h using 1 <;> try rfl
  ring_nf
  field_simp [hc.pos.ne']

lemma Arc.slopeGap_affine (c d : Arc) (w z : ℝ) :
    c.slopeGap d z - c.slopeGap d w = (z - w) * (1 / c.r - 1 / d.r) := by
  simp only [Arc.slopeGap, Arc.u]
  ring

lemma Arc.strip_overlap_separated {c d : Arc} (hc : c.Good) (hd : d.Good) {δ L : ℝ}
    (hL : 0 < L) {p q : XY} (hp : p ∈ c.strip δ ∩ d.strip δ) (hq : q ∈ c.strip δ ∩ d.strip δ)
    (hp' : L ≤ c.slopeGap d p.1) (hq' : L ≤ c.slopeGap d q.1) :
    |p.1 - q.1| ≤ 16 * δ / L := by
  have stripdiff : ∀ {v : XY}, v ∈ c.strip δ ∩ d.strip δ →
      |c.height v.1 - d.height v.1| ≤ 2 * δ := by
    intro v hv
    have hcv := hv.1.2
    have hdv := hv.2.2
    rw [show c.height v.1 - d.height v.1 = (v.2 - d.height v.1) - (v.2 - c.height v.1) by ring]
    linarith [abs_sub (v.2 - d.height v.1) (v.2 - c.height v.1)]
  suffices oneDir : ∀ {v w : XY}, v ∈ c.strip δ ∩ d.strip δ → w ∈ c.strip δ ∩ d.strip δ →
      L ≤ c.slopeGap d v.1 → L ≤ c.slopeGap d w.1 → v.1 ≤ w.1 → w.1 - v.1 ≤ 16 * δ / L by
    rcases le_total p.1 q.1 with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact oneDir hp hq hp' hq' h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact oneDir hq hp hq' hp' h
  intro v w hv hw hv' hw' hle
  obtain he | hlt := hle.eq_or_lt
  · rw [he, sub_self]
    exact div_nonneg (by linarith [stripdiff hv, abs_nonneg (c.height v.1 - d.height v.1)]) hL.le
  set f : ℝ → ℝ := fun t => c.height t - d.height t
  set f' : ℝ → ℝ := fun t => -(c.u t) / up (c.u t) - (-(d.u t) / up (d.u t))
  have hI : Icc v.1 w.1 ⊆ arcI := fun _ ht => ⟨hv.1.1.1.trans ht.1, ht.2.trans hw.1.1.2⟩
  have hder : ∀ t ∈ Icc v.1 w.1, HasDerivAt f (f' t) t := fun t ht =>
    (c.hasDerivAt_height hc (hI ht)).sub (d.hasDerivAt_height hd (hI ht))
  obtain ⟨t, ht, hmean⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun a ha => (hder a ha).continuousAt.continuousWithinAt)
    (fun a ha => hder a (Ioo_subset_Icc_self ha))
  have hgap : L ≤ c.slopeGap d t := by
    by_cases hsl : 0 ≤ 1 / c.r - 1 / d.r
    · linarith [c.slopeGap_affine d v.1 t,
        mul_nonneg (sub_nonneg.mpr ht.1.le) hsl]
    · linarith [c.slopeGap_affine d w.1 t,
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2.le) (le_of_not_ge hsl)]
  have Ht := hI (Ioo_subset_Icc_self ht)
  have hneg : f' t ≤ -(L / 4) := by
    have hincr := slope_increase (d.abs_u_le hd Ht) (c.abs_u_le hc Ht)
      (by have := hgap; unfold Arc.slopeGap at this; linarith)
    unfold Arc.slopeGap at hgap
    simp only [f', neg_div]
    linarith
  have hW := (div_le_iff₀ (sub_pos.mpr hlt)).1 (hmean ▸ hneg)
  dsimp [f] at hW
  have Hv := abs_le.mp (stripdiff hv)
  have Hw := abs_le.mp (stripdiff hw)
  apply (le_div_iff₀ hL).2
  nlinarith [Hv.1, Hv.2, Hw.1, Hw.2]

lemma up_secant {s t : ℝ} (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2) (hst : s < t) :
    (up t - up s) / (t - s) = -(s + t) / (up s + up t) := by
  have hu : 0 < up s + up t := by linarith [(up_bounds hs).1, (up_bounds ht).1]
  apply (div_eq_div_iff (sub_ne_zero.mpr hst.ne') hu.ne').2
  nlinarith [up_sq hs, up_sq ht]

lemma up_secant_gap {s t v : ℝ} (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2)
    (hv : |v| ≤ 1 / 2) (hst : s < t) (htv : t < v) :
    (v - s) / 8 ≤ (up t - up s) / (t - s) - (up v - up t) / (v - t) := by
  rw [up_secant hs ht hst, up_secant ht hv htv]
  have hst' : 0 < up s + up t := by linarith [(up_bounds hs).1, (up_bounds ht).1]
  have htv' : 0 < up t + up v := by linarith [(up_bounds ht).1, (up_bounds hv).1]
  rw [div_sub_div _ _ hst'.ne' htv'.ne']
  apply (le_div_iff₀ (mul_pos hst' htv')).2
  have hU : (up s + up t) * (up t + up v) ≤ 4 := by
    calc
      _ ≤ 2 * 2 := mul_le_mul (by linarith [(up_bounds hs).2, (up_bounds ht).2])
        (by linarith [(up_bounds ht).2, (up_bounds hv).2]) htv'.le (by norm_num)
      _ = 4 := by norm_num
  have hD : |up s - up v| ≤ v - s := by
    simpa only [abs_sub_comm s v, abs_of_pos (sub_pos.mpr (hst.trans htv))] using abs_up_sub_le hs hv
  have hB : |s + t| ≤ 1 := by linarith [(abs_add_le s t).trans (add_le_add hs ht)]
  have hP : |(s + t) * (up s - up v)| ≤ v - s := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hB hD (abs_nonneg _) (by norm_num)
  have hP' : -(v - s) ≤ (s + t) * (up s - up v) := (neg_le_neg hP).trans (neg_abs_le _)
  have hL : 3 / 2 ≤ up s + up t := by linarith [(up_bounds hs).1, (up_bounds ht).1]
  have hR := sub_pos.mpr (hst.trans htv)
  calc
    (v - s) / 8 * ((up s + up t) * (up t + up v)) ≤ (v - s) / 8 * 4 :=
      mul_le_mul_of_nonneg_left hU (by positivity)
    _ ≤ - (s + t) * (up t + up v) - (up s + up t) * (-(t + v)) := by
      have he : - (s + t) * (up t + up v) - (up s + up t) * (-(t + v)) =
          (v - s) * (up s + up t) + (s + t) * (up s - up v) := by ring
      rw [he]
      linarith [mul_le_mul_of_nonneg_left hL hR.le]

lemma up_secant_abs {s t : ℝ} (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2) (hst : s < t) :
    |(up t - up s) / (t - s)| ≤ 1 := by
  rw [abs_div, abs_of_pos (sub_pos.mpr hst)]
  apply (div_le_iff₀ (sub_pos.mpr hst)).2
  simpa only [one_mul, abs_of_pos (sub_pos.mpr hst)] using abs_up_sub_le ht hs

lemma up_affine_bound {s t v a b e k H : ℝ} (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2)
    (hv : |v| ≤ 1 / 2) (hk : 0 < k) (hk' : k ≤ 1)
    (hst : k ≤ t - s) (htv : k ≤ v - t) (hH : 0 ≤ H)
    (h₁ : |a * s + b * up s + e| ≤ H) (h₂ : |a * t + b * up t + e| ≤ H)
    (h₃ : |a * v + b * up v + e| ≤ H) : (|a| + |b| + |e|) * k ^ 2 ≤ 128 * H := by
  have hslt : s < t := by linarith
  have htlt : t < v := by linarith
  let f (x : ℝ) := a * x + b * up x + e
  let m (x y : ℝ) := (up y - up x) / (y - x)
  have sec {x y : ℝ} (hxy : 0 < y - x) (hx : |f x| ≤ H) (hy : |f y| ≤ H)
      (hgap : k ≤ y - x) : |a + b * m x y| ≤ 2 * H / k := by
    have heq : a + b * m x y = (f y - f x) / (y - x) := by
      dsimp [f, m]
      field_simp [hxy.ne']
      ring
    rw [heq, abs_div, abs_of_pos hxy]
    have hxy' : |f y - f x| ≤ 2 * H := by linarith [(abs_sub (f y) (f x)).trans (add_le_add hy hx)]
    exact (div_le_div_of_nonneg_right hxy' hxy.le).trans
      (div_le_div_of_nonneg_left (by positivity) hk hgap)
  have ha₁ := sec (sub_pos.mpr hslt) h₁ h₂ hst
  have ha₂ := sec (sub_pos.mpr htlt) h₂ h₃ htv
  have hm : k / 4 ≤ m s t - m t v := by
    have hh := up_secant_gap hs ht hv hslt htlt
    dsimp [m]
    linarith
  have hB₀ : |b| * (k / 4) ≤ 4 * H / k := calc
    _ ≤ |b| * |m s t - m t v| :=
      mul_le_mul_of_nonneg_left (hm.trans (le_abs_self _)) (abs_nonneg _)
    _ = |(a + b * m s t) - (a + b * m t v)| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ 2 * H / k + 2 * H / k :=
      (abs_sub (a + b * m s t) (a + b * m t v)).trans (add_le_add ha₁ ha₂)
    _ = 4 * H / k := by ring
  have hB₁ := (le_div_iff₀ hk).1 hB₀
  have hB : |b| * k ^ 2 ≤ 16 * H := by nlinarith only [hB₁]
  have hk2 : k ^ 2 ≤ k := by nlinarith only [mul_le_mul_of_nonneg_left hk' hk.le]
  have hk22 : k ^ 2 ≤ 1 := hk2.trans hk'
  have hm₁ : |b * m s t| ≤ |b| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (up_secant_abs hs ht hslt) (abs_nonneg b)
  have hA₀ : |a| ≤ 2 * H / k + |b| := by
    have heq : a = (a + b * m s t) - b * m s t := by ring
    nth_rw 1 [heq]
    exact (abs_sub _ _).trans (add_le_add ha₁ hm₁)
  have hA₁ : (2 * H / k) * k ^ 2 ≤ 2 * H := calc
    _ ≤ (2 * H / k) * k := mul_le_mul_of_nonneg_left hk2 (by positivity)
    _ = 2 * H := div_mul_cancel₀ _ hk.ne'
  have hA : |a| * k ^ 2 ≤ 18 * H := by
    linarith [mul_le_mul_of_nonneg_right hA₀ (sq_nonneg k)]
  have hE₀ : |e| ≤ H + (|a| + |b|) := by
    have heq : e = f s - (a * s + b * up s) := by dsimp [f]; ring
    have hsa : |a * s| ≤ |a| := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hs.trans (show (1 / 2 : ℝ) ≤ 1 by norm_num)) (abs_nonneg a)
    have hsb : |b * up s| ≤ |b| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ up s from Real.sqrt_nonneg _)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (up_bounds hs).2 (abs_nonneg b)
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add h₁ ((abs_add_le _ _).trans (add_le_add hsa hsb)))
  have hE : |e| * k ^ 2 ≤ 35 * H := by
    linarith [mul_le_mul_of_nonneg_right hE₀ (sq_nonneg k), mul_le_mul_of_nonneg_left hk22 hH]
  linarith [hA, hB, hE]

lemma Arc.strip_height_diff {c d : Arc} {δ : ℝ} {p : XY}
    (hp : p ∈ c.strip δ ∩ d.strip δ) : |c.height p.1 - d.height p.1| ≤ 2 * δ := by
  have h₁ := hp.1.2
  have h₂ := hp.2.2
  rw [show c.height p.1 - d.height p.1 = (p.2 - d.height p.1) - (p.2 - c.height p.1) by ring]
  exact (abs_sub _ _).trans (by linarith)

lemma Arc.center_dist_bounds {c d : Arc} {t : ℝ} (ht : dist c.p d.p ≤ t) :
    |c.p.1 - d.p.1| ≤ t ∧ |c.p.2 - d.p.2| ≤ t := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at ht
  exact ht

lemma Arc.center_x {c : Arc} (hc : c.Good) (w : ℝ) : c.r * c.u w = w - c.p.1 := by
  rw [Arc.u, mul_div_cancel₀ _ hc.pos.ne']

lemma Arc.overlap_identity {c d : Arc} (hc : c.Good) (hd : d.Good) {w : ℝ} (hw : w ∈ arcI) :
    (c.p.1 - d.p.1) ^ 2 +
      (c.p.2 - d.p.2 - (c.height w - d.height w)) ^ 2 - (c.r - d.r) ^ 2 =
    c.r * d.r * ((c.u w - d.u w) ^ 2 + (up (c.u w) - up (d.u w)) ^ 2) := by
  have h₁ : c.p.1 - d.p.1 = d.r * d.u w - c.r * c.u w := by
    linarith only [c.center_x hc w, d.center_x hd w]
  have h₂ : c.p.2 - d.p.2 - (c.height w - d.height w) =
      d.r * up (d.u w) - c.r * up (c.u w) := by unfold Arc.height; ring
  rw [h₁, h₂]
  linear_combination (c.r ^ 2 - c.r * d.r) * up_sq (c.abs_u_le hc hw) +
    (d.r ^ 2 - c.r * d.r) * up_sq (d.abs_u_le hd hw)

lemma Arc.radius_diff_le {c d : Arc} (hc : c.Good) (hd : d.Good) {w : ℝ} (hw : w ∈ arcI) :
    |c.r - d.r| ≤ |c.p.1 - d.p.1| + |c.p.2 - d.p.2| + |c.height w - d.height w| := by
  have hh := c.overlap_identity hc hd hw
  let x := c.p.1 - d.p.1
  let y := c.p.2 - d.p.2 - (c.height w - d.height w)
  have H : 0 ≤ c.r * d.r * ((c.u w - d.u w) ^ 2 + (up (c.u w) - up (d.u w)) ^ 2) := by
    have := hc.pos
    have := hd.pos
    positivity
  have hh₁ : (c.r - d.r)^2 ≤ x^2+y^2 := by dsimp [x, y]; linarith only [hh, H]
  have hh₂ : x^2+y^2 ≤ (|x|+|y|)^2 := by
    rw [add_sq, sq_abs, sq_abs]
    nlinarith only [mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have hh₃ := sq_le_sq.mp (hh₁.trans hh₂)
  rw [abs_of_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y))] at hh₃
  refine hh₃.trans ?_
  dsimp [x, y]
  linarith only [abs_sub (c.p.2 - d.p.2) (c.height w - d.height w)]

lemma Arc.slopeGap_le {c d : Arc} (hc : c.Good) (hd : d.Good) {p : XY} {δ t : ℝ}
    (hp : p ∈ c.strip (2 * δ) ∩ d.strip (2 * δ)) (hδ : δ ≤ t)
    (ht : dist c.p d.p ≤ t) : |c.slopeGap d p.1| ≤ 8 * t := by
  have hp' := c.strip_height_diff hp
  have hxy := c.center_dist_bounds ht
  have hrad : |c.r - d.r| ≤ 6 * t := by
    linarith only [c.radius_diff_le hc hd hp.1.1, hp', hxy.1, hxy.2, hδ]
  have hgap : c.r * c.slopeGap d p.1 = (d.p.1 - c.p.1) + (d.r - c.r) * d.u p.1 := by
    unfold Arc.slopeGap
    linear_combination c.center_x hc p.1 - d.center_x hd p.1
  have h1 : |(d.r - c.r) * d.u p.1| ≤ 3 * t := by
    rw [abs_mul, abs_sub_comm d.r c.r]
    calc
      _ ≤ (6 * t) * (1 / 2) := mul_le_mul hrad (d.abs_u_le hd hp.1.1) (abs_nonneg _)
        (le_trans (abs_nonneg _) hrad)
      _ = _ := by ring
  have h2 : c.r * |c.slopeGap d p.1| ≤ 4 * t := by
    calc
      c.r * |c.slopeGap d p.1| = |c.r * c.slopeGap d p.1| := by rw [abs_mul, abs_of_pos hc.pos]
      _ ≤ 4 * t := ?_
    rw [hgap]
    linarith only [abs_add_le (d.p.1 - c.p.1) ((d.r - c.r) * d.u p.1),
      h1, show |d.p.1 - c.p.1| ≤ t by simpa only [abs_sub_comm] using hxy.1]
  nlinarith only [h2, mul_le_mul_of_nonneg_right hc.lo (abs_nonneg (c.slopeGap d p.1)),
    abs_nonneg (c.p.1 - d.p.1), hxy.1]

lemma Arc.near_normal {c d : Arc} (hc : c.Good) (hd : d.Good) {w : ℝ}
    (hw : w ∈ arcI) {η : ℝ} (hh : |c.height w - d.height w| ≤ η) :
    |c.p.1 - d.p.1 + (c.r - d.r) * c.u w| ≤ 2 * |c.slopeGap d w| ∧
    |c.p.2 - d.p.2 + (c.r - d.r) * up (c.u w)| ≤ 2 * |c.slopeGap d w| + η := by
  have hx : c.p.1 - d.p.1 + (c.r - d.r) * c.u w = -(d.r * c.slopeGap d w) := by
    unfold Arc.slopeGap
    linear_combination c.center_x hc w - d.center_x hd w
  have hy : c.p.2 - d.p.2 + (c.r - d.r) * up (c.u w) = c.height w - d.height w +
      d.r * (up (d.u w) - up (c.u w)) := by unfold Arc.height; ring
  constructor
  · rw [hx, abs_neg, abs_mul, abs_of_pos hd.pos]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd.hi]) (abs_nonneg _)
  · rw [hy]
    have hp : |d.r * (up (d.u w) - up (c.u w))| ≤ 2 * |c.slopeGap d w| := by
      rw [abs_mul, abs_of_pos hd.pos, Arc.slopeGap, abs_sub_comm (c.u w) (d.u w)]
      exact mul_le_mul (by linarith only [hd.hi]) (abs_up_sub_le (d.abs_u_le hd hw) (c.abs_u_le hc hw))
        (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith only [hp, hh])

lemma Arc.near_cone {c d : Arc} (hc : c.Good) (hd : d.Good) {w : ℝ}
    (hw : w ∈ arcI) {δ t b : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hδ' : δ ≤ t * b ^ 2) (hcd : dist c.p d.p ≤ t)
    (hh : |c.height w - d.height w| ≤ 4 * δ) (hg : |c.slopeGap d w| ≤ 8 * t * b) :
    |c.qform d| ≤ 1000 * t ^ 2 * b ^ 2 := by
  let e := c.height w - d.height w
  let v := c.p.2 - d.p.2
  let g := c.u w - d.u w
  let k := up (c.u w) - up (d.u w)
  have he : |e| ≤ 4 * δ := hh
  have hv : |v| ≤ t := (c.center_dist_bounds hcd).2
  have h₁ : |g| ≤ 8 * t * b := hg
  have h₂ : |k| ≤ 8 * t * b := (abs_up_sub_le (c.abs_u_le hc hw) (d.abs_u_le hd hw)).trans h₁
  have H : c.qform d = c.r * d.r * (g ^ 2 + k ^ 2) + 2 * v * e - e ^ 2 := by
    unfold Arc.qform
    dsimp [e, v, k, g]
    linear_combination c.overlap_identity hc hd hw
  have hr : c.r * d.r ≤ 2 :=
    (mul_le_mul hc.hi hd.hi hd.pos.le (by norm_num)).trans (by norm_num)
  have Hp : 0 ≤ c.r * d.r * (g ^ 2 + k ^ 2) := by have := hc.pos; have := hd.pos; positivity
  have hg2 : g ^ 2 ≤ (8 * t * b) ^ 2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg (show 0 ≤ 8 * t * b by positivity)] using h₁)
  have hk2 : k ^ 2 ≤ (8 * t * b) ^ 2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg (show 0 ≤ 8 * t * b by positivity)] using h₂)
  have Hprod : |c.r * d.r * (g ^ 2 + k ^ 2)| ≤ 256 * t ^ 2 * b ^ 2 := by
    rw [abs_of_nonneg Hp]
    calc
      _ ≤ 2 * ((8 * t * b) ^ 2 + (8 * t * b) ^ 2) :=
        mul_le_mul hr (add_le_add hg2 hk2) (by positivity) (by norm_num)
      _ = _ := by ring
  have hb2 : b ^ 2 ≤ 1 := by nlinarith only [mul_le_mul hb' hb' hb (by norm_num)]
  have hδt : δ ≤ t := hδ'.trans (by nlinarith only [mul_le_mul_of_nonneg_left hb2 ht])
  have hve : |2 * v * e| ≤ 8 * t ^ 2 * b ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    calc
      _ ≤ (2 * t) * (4 * δ) := mul_le_mul (by linarith only [hv]) he (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hδ' ht]
  have he2 : |e ^ 2| ≤ 16 * t ^ 2 * b ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hes : e ^ 2 ≤ (4 * δ) ^ 2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg (show 0 ≤ 4 * δ by positivity)] using he)
    have Hδ : δ * δ ≤ t * (t * b ^ 2) := mul_le_mul hδt hδ' hδ ht
    nlinarith only [hes, Hδ]
  rw [H]
  have hh := abs_sub (c.r * d.r * (g ^ 2 + k ^ 2) + 2 * v * e) (e ^ 2)
  linarith only [hh, abs_add_le (c.r * d.r * (g ^ 2 + k ^ 2)) (2 * v * e), Hprod, hve, he2,
    mul_nonneg (sq_nonneg t) (sq_nonneg b)]


/-- Both centres are separated on scale `t` and the height difference is small at `w`. -/
def Arc.contact (c d : Arc) (δ t : ℝ) (w : ℝ) : Prop :=
  w ∈ arcI ∧ |c.height w - d.height w| ≤ 2 * δ ∧
    t / 2 < dist c.p d.p ∧ dist c.p d.p ≤ t

lemma Arc.contact.swap {c d : Arc} {δ t w : ℝ} (h : c.contact d δ t w) :
    d.contact c δ t w := by simpa only [Arc.contact, abs_sub_comm, dist_comm] using h

lemma Arc.contact.strips {c d : Arc} {δ t w : ℝ} (h : c.contact d δ t w)
    (hδ : 0 ≤ δ) : (w, c.height w) ∈ c.strip (2 * δ) ∩ d.strip (2 * δ) := by
  exact ⟨⟨h.1, by simp [hδ]⟩, ⟨h.1, h.2.1⟩⟩

lemma Arc.contact.radius_upper {c d : Arc} (hc : c.Good) (hd : d.Good) {δ t w : ℝ}
    (h : c.contact d δ t w) (hδt : δ ≤ t) : |c.r - d.r| ≤ 4 * t := by
  have hxy := c.center_dist_bounds h.2.2.2
  linarith only [c.radius_diff_le hc hd h.1, hxy.1, hxy.2, h.2.1, hδt]

lemma Arc.contact.radius_lower {c d : Arc} (hc : c.Good) (hd : d.Good) {δ t b w : ℝ}
    (ht : 0 < t) (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 256)
    (hδt : δ ≤ t * b^2) (h : c.contact d δ t w) (hg : |c.slopeGap d w| ≤ 8 * t * b) :
    t / 4 ≤ |c.r - d.r| := by
  obtain ⟨hx, hy⟩ := c.near_normal hc hd h.1 h.2.1
  have htb : t * b ≤ t / 256 := by nlinarith only [mul_le_mul_of_nonneg_left hb₁ ht.le]
  have hb₂ : b ^ 2 ≤ b := by nlinarith only [mul_le_mul_of_nonneg_left (show b ≤ 1 by linarith) hb]
  have hδb : δ ≤ t * b := hδt.trans (mul_le_mul_of_nonneg_left hb₂ ht.le)
  have xeq : c.p.1 - d.p.1 = (c.p.1 - d.p.1 + (c.r - d.r) * c.u w) - (c.r - d.r) * c.u w := by ring
  have yeq : c.p.2 - d.p.2 = (c.p.2 - d.p.2 + (c.r - d.r) * up (c.u w)) -
      (c.r - d.r) * up (c.u w) := by ring
  have hux : |c.u w| ≤ 1 := (c.abs_u_le hc h.1).trans (by norm_num)
  have huy : |up (c.u w)| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ up (c.u w) from Real.sqrt_nonneg _)]; exact (up_bounds (c.abs_u_le hc h.1)).2
  have hX : |c.p.1 - d.p.1| ≤ |c.r - d.r| + 18 * (t * b) := by
    rw [xeq]
    have H := abs_sub (c.p.1 - d.p.1 + (c.r - d.r) * c.u w) ((c.r - d.r) * c.u w)
    rw [abs_mul (c.r - d.r)] at H
    linarith only [H, hx, hg, mul_le_mul_of_nonneg_left hux (abs_nonneg (c.r - d.r)),
      mul_nonneg ht.le hb]
  have hY : |c.p.2 - d.p.2| ≤ |c.r - d.r| + 18 * (t * b) := by
    rw [yeq]
    have H := abs_sub (c.p.2 - d.p.2 + (c.r - d.r) * up (c.u w)) ((c.r - d.r) * up (c.u w))
    rw [abs_mul (c.r - d.r)] at H
    linarith only [H, hy, hg, hδb, mul_le_mul_of_nonneg_left huy (abs_nonneg (c.r - d.r))]
  have H := h.2.2.1
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at H
  have hm := max_le hX hY
  linarith only [H, hm, htb, ht]

lemma Arc.contact.qform_bound {c d : Arc} (hc : c.Good) (hd : d.Good) {δ t b w : ℝ}
    (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hδt : δ ≤ t * b ^ 2) (h : c.contact d δ t w) (hg : |c.slopeGap d w| ≤ 8 * t * b) :
    |c.qform d| ≤ 1000 * t ^ 2 * b ^ 2 :=
  c.near_cone hc hd h.1 hδ ht hb hb' hδt h.2.2.2 (by linarith only [h.2.1, hδ]) hg

lemma Arc.contact.overlap_length {c d : Arc} (hc : c.Good) (hd : d.Good) {δ t b : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (hb : 0 < b) (hδt : δ ≤ t * b^2) (_hb₁ : b ≤ 1)
    (bot : Prop) (hbot : bot → t * b^2 ≤ 4 * δ) :
    (volume {w | c.contact d δ t w ∧ |c.slopeGap d w| ≤ 8 * t * b ∧
        (bot ∨ 4 * t * b ≤ |c.slopeGap d w|)} : ℝ≥0∞) ≤
        ENNReal.ofReal (2^20 * δ / (t * b)) := by
  have htb : 0 < t * b := mul_pos ht hb
  have hx : 0 < δ / (t * b) := div_pos hδ htb
  have hab : ∀ S : Set ℝ, (∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ (2^18 : ℝ) * δ / (t * b)) →
      volume S ≤ ENNReal.ofReal (2^19 * δ / (t * b)) := by
    intro S H
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hxS⟩
    · simp
    let L : ℝ := 2^18 * δ / (t * b)
    have hs : S ⊆ Icc (x - L) (x + L) := by
      intro y hy
      have h := abs_le.mp (H y hy x hxS)
      change -L ≤ y - x ∧ y - x ≤ L at h
      change x - L ≤ y ∧ y ≤ x + L
      constructor <;> linarith only [h.1, h.2]
    calc
      volume S ≤ volume (Icc (x - L) (x + L)) := measure_mono hs
      _ = ENNReal.ofReal (2^19 * δ / (t * b)) := by rw [Real.volume_Icc]; congr 1; dsimp [L]; ring
  by_cases h : bot
  · refine (hab _ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · rintro x ⟨hx1, hx2, _⟩ y ⟨hy1, hy2, _⟩
      by_cases hbsmall : b ≤ 1 / 256
      · have hr := hx1.radius_lower hc hd ht hb.le hbsmall hδt hx2
        have hdif : t / 8 ≤ |1 / c.r - 1 / d.r| := by
          rw [div_sub_div _ _ hc.pos.ne' hd.pos.ne', abs_div, abs_of_pos (mul_pos hc.pos hd.pos)]
          have hcd : c.r * d.r ≤ 2 :=
            (mul_le_mul hc.hi hd.hi hd.pos.le (by norm_num)).trans (by norm_num)
          apply (le_div_iff₀ (mul_pos hc.pos hd.pos)).2
          rw [mul_one, one_mul, abs_sub_comm]
          exact (mul_le_mul_of_nonneg_left hcd (show 0 ≤ t / 8 by positivity)).trans
            (by linarith only [hr])
        have H : |x - y| * (t / 8) ≤ 16 * (t * b) := calc
          _ ≤ |x - y| * |1 / c.r - 1 / d.r| := mul_le_mul_of_nonneg_left hdif (abs_nonneg _)
          _ = |c.slopeGap d x - c.slopeGap d y| := by rw [c.slopeGap_affine d y x, abs_mul]
          _ ≤ _ := by linarith only [abs_sub (c.slopeGap d x) (c.slopeGap d y), hx2, hy2]
        have H' : |x - y| ≤ 128 * b := (mul_le_mul_iff_of_pos_right ht).mp
          (show |x-y| * t ≤ (128*b) * t by nlinarith only [H])
        apply H'.trans
        apply (le_div_iff₀ htb).2
        nlinarith only [hbot h, hδ]
      · have hxI := hx1.1
        have hyI := hy1.1
        have hxy : |x-y| ≤ 1/2 := abs_le.2 ⟨by linarith [hxI.1, hyI.2], by linarith [hxI.2, hyI.1]⟩
        apply hxy.trans
        have hbb : t * b ≤ 1024 * δ := by
          have hbb := mul_le_mul_of_nonneg_left (show 1/256 ≤ b by linarith only [not_le.mp hbsmall]) htb.le
          nlinarith only [hbb, hbot h]
        exact (le_div_iff₀ htb).2 (by nlinarith only [hbb, hδ])
    · rw [div_le_div_iff_of_pos_right htb]
      nlinarith only [hδ]
  · let S : Set ℝ := {w | c.contact d δ t w ∧ 4 * t * b ≤ c.slopeGap d w}
    let T : Set ℝ := {w | d.contact c δ t w ∧ 4 * t * b ≤ d.slopeGap c w}
    have H {c d : Arc} (hc : c.Good) (hd : d.Good) :
        ∀ x ∈ {w | c.contact d δ t w ∧ 4 * t * b ≤ c.slopeGap d w},
          ∀ y ∈ {w | c.contact d δ t w ∧ 4 * t * b ≤ c.slopeGap d w},
            |x - y| ≤ (2^18 : ℝ) * δ / (t * b) := by
      rintro x ⟨hx, hxg⟩ y ⟨hy, hyg⟩
      have H' := c.strip_overlap_separated hc hd (show 0 < 4 * t * b by positivity)
        (hx.strips hδ.le) (hy.strips hδ.le) hxg hyg
      apply H'.trans
      rw [show 4 * t * b = 4 * (t * b) by ring, div_mul_eq_div_div_swap]
      calc
        16 * (2 * δ) / (t * b) / 4 ≤ 16 * (2 * δ) / (t * b) := by
          exact div_le_self (by positivity) (by norm_num)
        _ ≤ _ := (div_le_div_iff_of_pos_right htb).2 (by nlinarith only [hδ])
    have hsub : {w | c.contact d δ t w ∧ |c.slopeGap d w| ≤ 8 * t * b ∧
        (bot ∨ 4 * t * b ≤ |c.slopeGap d w|)} ⊆ S ∪ T := by
      rintro w ⟨hw, _, h' | hh⟩
      · exact (h h').elim
      by_cases hsg : 0 ≤ c.slopeGap d w
      · exact Or.inl ⟨hw, (abs_of_nonneg hsg) ▸ hh⟩
      · right
        refine ⟨hw.swap, ?_⟩
        rw [abs_of_neg (lt_of_not_ge hsg)] at hh
        exact hh.trans_eq (by unfold Arc.slopeGap; ring)
    calc
      _ ≤ volume (S ∪ T) := measure_mono hsub
      _ ≤ volume S + volume T := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2^19 * δ / (t * b)) + ENNReal.ofReal (2^19 * δ / (t * b)) :=
        add_le_add (hab S (H hc hd)) (hab T (H hd hc))
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring


/-- The coordinate distance of two points in circle parameter space. -/
def Arc.paramDist (c d : Arc) : ℝ :=
  |c.p.1 - d.p.1| + |c.p.2 - d.p.2| + |c.r - d.r|

lemma Arc.paramDist_nonneg (c d : Arc) : 0 ≤ c.paramDist d := by
  unfold Arc.paramDist
  positivity

lemma Arc.dist_le_paramDist (c d : Arc) : dist c.p d.p ≤ c.paramDist d := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  unfold Arc.paramDist
  exact max_le (by linarith only [abs_nonneg (c.p.2 - d.p.2), abs_nonneg (c.r - d.r)])
    (by linarith only [abs_nonneg (c.p.1 - d.p.1), abs_nonneg (c.r - d.r)])

lemma Arc.abs_qform_le_sq_paramDist (c d : Arc) : |c.qform d| ≤ (c.paramDist d)^2 := by
  let a := c.p.1 - d.p.1
  let b := c.p.2 - d.p.2
  let e := c.r - d.r
  change |a ^ 2 + b ^ 2 - e ^ 2| ≤ (|a| + |b| + |e|)^2
  calc
    _ ≤ a^2 + b^2 + e^2 := by
      have H := abs_sub (a^2+b^2) (e^2)
      rw [abs_of_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)), abs_of_nonneg (sq_nonneg e)] at H
      exact H
    _ ≤ _ := by
      rw [add_sq, add_sq, sq_abs, sq_abs, sq_abs]
      nlinarith only [mul_nonneg (abs_nonneg a) (abs_nonneg b),
        mul_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg e)]

/-- Quantitative linearization at a near contact. -/
lemma Arc.contact.linear_bound {c c' d : Arc} (hc : c.Good) (hd : d.Good) {δ t b w : ℝ}
    (hδ : 0 ≤ δ) (ht : 0 < t) (hb : 0 ≤ b) (hb' : b ≤ 1 / 256)
    (hδt : δ ≤ t * b^2) (h : c.contact d δ t w) (hg : |c.slopeGap d w| ≤ 8 * t * b)
    (hq' : |c'.qform d| ≤ 1000 * t^2 * b^2) :
    let D := c'.paramDist c
    |(c'.p.1 - c.p.1) * c.u w + (c'.p.2 - c.p.2) * up (c.u w) + (c'.r - c.r)| ≤
      (4096*t^2*b^2 + 2*D^2 + 72*t*b*D) / t := by
  let A := c'.p.1 - c.p.1
  let B := c'.p.2 - c.p.2
  let E := c'.r - c.r
  let R := c.r - d.r
  let X := c.p.1 - d.p.1 + R * c.u w
  let Y := c.p.2 - d.p.2 + R * up (c.u w)
  let F := A * c.u w + B * up (c.u w) + E
  let D := c'.paramDist c
  change |F| ≤ (4096*t^2*b^2 + 2*D^2 + 72*t*b*D) / t
  obtain ⟨hX, hY⟩ := c.near_normal hc hd h.1 h.2.1
  change |X| ≤ 2 * |c.slopeGap d w| at hX
  change |Y| ≤ 2 * |c.slopeGap d w| + 2 * δ at hY
  have hb₁ : b ≤ 1 := by linarith only [hb']
  have hb₂ : b^2 ≤ b := by nlinarith only [mul_le_mul_of_nonneg_left hb₁ hb]
  have hδb : δ ≤ t * b := hδt.trans (mul_le_mul_of_nonneg_left hb₂ ht.le)
  have hx : |X| ≤ 18 * (t*b) := by linarith only [hX, hg, mul_nonneg ht.le hb]
  have hy : |Y| ≤ 18 * (t*b) := by linarith only [hY, hg, hδb]
  have heq : 2*R*F = (2*A*X + 2*B*Y) - ((c'.qform d - c.qform d) - c'.qform c) := by
    dsimp [R, F, X, Y, A, B, E, Arc.qform]
    ring
  have H : |2*R*F| ≤ 36*(t*b)*D + (2000*t^2*b^2 + D^2) := by
    rw [heq]
    apply (abs_sub _ _).trans
    apply add_le_add
    · have hx' : |2*A*X| ≤ 36*(t*b)*|A| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
        nlinarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg A)]
      have hy' : |2*B*Y| ≤ 36*(t*b)*|B| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
        nlinarith only [mul_le_mul_of_nonneg_left hy (abs_nonneg B)]
      have hD : |A| + |B| ≤ D := by
        change |A| + |B| ≤ |A| + |B| + |E|
        linarith only [abs_nonneg E]
      have hDT := mul_le_mul_of_nonneg_left hD (show 0 ≤ 36*(t*b) by positivity)
      nlinarith only [abs_add_le (2*A*X) (2*B*Y), hx', hy', hDT]
    · have hq := h.qform_bound hc hd hδ ht.le hb hb₁ hδt hg
      have H₁ := abs_sub (c'.qform d - c.qform d) (c'.qform c)
      have H₂ := abs_sub (c'.qform d) (c.qform d)
      linarith only [H₁, H₂, hq, hq', c'.abs_qform_le_sq_paramDist c]
  rw [abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at H
  have hr : t/4 ≤ |R| := h.radius_lower hc hd ht hb hb' hδt hg
  apply (le_div_iff₀ ht).2
  nlinarith only [H, mul_le_mul_of_nonneg_right hr (abs_nonneg F),
    mul_nonneg (sq_nonneg t) (sq_nonneg b)]

/-- Three separated near contacts force nearby solutions of the three cone equations to be close. -/
lemma Arc.three_contacts_local {c c' d₁ d₂ d₃ : Arc} (hc : c.Good)
    (h₁ : d₁.Good) (h₂ : d₂.Good) (h₃ : d₃.Good) {δ t b k w₁ w₂ w₃ : ℝ}
    (hδ : 0 ≤ δ) (ht : 0 < t) (hb : 0 ≤ b) (hk : 0 < k) (hk₁ : k ≤ 1)
    (hsmall : b ≤ k^2 / 2^20) (hδt : δ ≤ t*b^2)
    (hw₁ : c.contact d₁ δ t w₁) (hw₂ : c.contact d₂ δ t w₂) (hw₃ : c.contact d₃ δ t w₃)
    (hg₁ : |c.slopeGap d₁ w₁| ≤ 8*t*b) (hg₂ : |c.slopeGap d₂ w₂| ≤ 8*t*b)
    (hg₃ : |c.slopeGap d₃ w₃| ≤ 8*t*b) (h₁₂ : k ≤ w₂-w₁) (h₂₃ : k ≤ w₃-w₂)
    (hq₁ : |c'.qform d₁| ≤ 1000*t^2*b^2) (hq₂ : |c'.qform d₂| ≤ 1000*t^2*b^2)
    (hq₃ : |c'.qform d₃| ≤ 1000*t^2*b^2) (hclose : c'.paramDist c ≤ t*k^2 / 2^20) :
    c'.paramDist c * k^2 ≤ 2^22 * t * b^2 := by
  let D := c'.paramDist c
  have hD : 0 ≤ D := c'.paramDist_nonneg c
  have hkk : k^2 ≤ 1 := by nlinarith only [mul_le_mul hk₁ hk₁ hk.le (by norm_num)]
  have hb' : b ≤ 1/256 := by linarith only [hsmall, hkk]
  let H := (4096*t^2*b^2 + 2*D^2 + 72*t*b*D) / t
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hgaps (x y : ℝ) (h : k ≤ y-x) : k/2 ≤ c.u y - c.u x := by
    unfold Arc.u
    rw [← sub_div]
    apply (le_div_iff₀ hc.pos).2
    nlinarith only [h, mul_le_mul_of_nonneg_left (hc.hi.trans (by norm_num : (5:ℝ)/4 ≤ 2))
      (show 0 ≤ k/2 by positivity)]
  have hlin := up_affine_bound (c.abs_u_le hc hw₁.1) (c.abs_u_le hc hw₂.1) (c.abs_u_le hc hw₃.1)
    (show 0 < k/2 by positivity) (show k/2 ≤ 1 by linarith only [hk₁])
    (hgaps w₁ w₂ h₁₂) (hgaps w₂ w₃ h₂₃) hH
    (hw₁.linear_bound hc h₁ hδ ht hb hb' hδt hg₁ hq₁)
    (hw₂.linear_bound hc h₂ hδ ht hb hb' hδt hg₂ hq₂)
    (hw₃.linear_bound hc h₃ hδ ht hb hb' hδt hg₃ hq₃)
  change D * (k/2)^2 ≤ 128 * H at hlin
  have Ht : H * t = 4096*t^2*b^2 + 2*D^2 + 72*t*b*D := div_mul_cancel₀ _ ht.ne'
  have Hbig : D*(k/2)^2*t ≤ 128*(4096*t^2*b^2 + 2*D^2 + 72*t*b*D) := by
    linarith only [mul_le_mul_of_nonneg_right hlin ht.le, Ht]
  have hDd : D^2 ≤ D*(t*k^2 / 2^20) := by
    nlinarith only [mul_le_mul_of_nonneg_left hclose hD]
  have htbd : t*b*D ≤ D*(t*k^2 / 2^20) := by
    nlinarith only [mul_le_mul_of_nonneg_left hsmall (mul_nonneg ht.le hD)]
  have Hlast : (D * k^2) * t ≤ (2^22 * t * b^2) * t := by
    nlinarith only [Hbig, hDd, htbd, mul_nonneg hD (mul_nonneg ht.le (sq_nonneg k))]
  exact (mul_le_mul_iff_of_pos_right ht).mp Hlast

end
end OMA.MO108507

end

/-! Covering the possible centres of three separated contacts. -/
section

open Set MeasureTheory
open scoped ENNReal

namespace OMA.MO108507

noncomputable section

lemma volume_closedBall_XY (x : XY) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (4 * r^2) := by
  have h : Metric.closedBall x r = Icc (x.1-r) (x.1+r) ×ˢ Icc (x.2-r) (x.2+r) := by
    ext y
    simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, Set.mem_prod, mem_Icc, abs_le]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> constructor <;> constructor <;>
      linarith only [h₁,h₂,h₃,h₄]
  rw [h]
  change ((volume : Measure ℝ).prod volume) _ = _
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith : 0 ≤ x.1+r-(x.1-r))]
  congr 1
  ring

lemma volume_le_of_dist_bound {T : Set XY} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ R) : volume T ≤ ENNReal.ofReal (4*R^2) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  rw [← volume_closedBall_XY y hR]
  exact measure_mono (fun x hx => h x hx y hy)

/-- A parameter box of diameter proportional to `t` broken into smaller boxes. -/
lemma parameter_grid_bound (f : XY → Arc) (hf : ∀ x, (f x).p = x) {T : Set XY}
    (base : Arc) {t s R : ℝ} (ht : 0 < t) (hs : 0 < s) (hR : 0 ≤ R)
    (hb : ∀ x ∈ T, dist x base.p ≤ t ∧ |(f x).r - base.r| ≤ 4*t)
    (hnear : ∀ x ∈ T, ∀ y ∈ T, (f x).paramDist (f y) ≤ 3*s → dist x y ≤ R) :
    volume T ≤ ENNReal.ofReal ((8*t/s+1)^3 * (4*R^2)) := by
  let F₁ (x : XY) := (x.1-(base.p.1-4*t))/s
  let F₂ (x : XY) := (x.2-(base.p.2-4*t))/s
  let F₃ (x : XY) := ((f x).r-(base.r-4*t))/s
  let n := ⌊8*t/s⌋₊ + 1
  let J := Fin n × Fin n × Fin n
  let T' (j : J) : Set XY := {x ∈ T | ⌊F₁ x⌋₊ = j.1.val ∧ ⌊F₂ x⌋₊ = j.2.1.val ∧ ⌊F₃ x⌋₊ = j.2.2.val}
  have hb' (x) (hx : x ∈ T) : 0 ≤ F₁ x ∧ F₁ x ≤ 8*t/s ∧
      0 ≤ F₂ x ∧ F₂ x ≤ 8*t/s ∧ 0 ≤ F₃ x ∧ F₃ x ≤ 8*t/s := by
    obtain ⟨hc, hr⟩ := hb x hx
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hc
    obtain ⟨h₁,h₂⟩ := hc
    have h₁' := abs_le.mp h₁
    have h₂' := abs_le.mp h₂
    have h₃' := abs_le.mp hr
    dsimp [F₁,F₂,F₃]
    exact ⟨div_nonneg (by linarith only [h₁'.1,ht]) hs.le,
      div_le_div_of_nonneg_right (by linarith only [h₁'.2,ht]) hs.le,
      div_nonneg (by linarith only [h₂'.1,ht]) hs.le,
      div_le_div_of_nonneg_right (by linarith only [h₂'.2,ht]) hs.le,
      div_nonneg (by linarith only [h₃'.1]) hs.le,
      div_le_div_of_nonneg_right (by linarith only [h₃'.2]) hs.le⟩
  have hT : T ⊆ ⋃ j, T' j := by
    intro x hx
    obtain ⟨_, h₁, _, h₂, _, h₃⟩ := hb' x hx
    have B {u : ℝ} (hu : u ≤ 8*t/s) : ⌊u⌋₊ < n := Nat.lt_succ_of_le (Nat.floor_mono hu)
    exact mem_iUnion.mpr ⟨(⟨_, B h₁⟩, ⟨_, B h₂⟩, ⟨_, B h₃⟩), hx, rfl, rfl, rfl⟩
  have hcell {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (h : ⌊v⌋₊ = ⌊w⌋₊) : |v-w| ≤ 1 := by
    have hv₀ := Nat.floor_le hv
    have hv₁ := Nat.lt_floor_add_one v
    have hw₀ := Nat.floor_le hw
    have hw₁ := Nat.lt_floor_add_one w
    rw [h] at hv₀ hv₁
    exact abs_le.mpr ⟨by linarith only [hv₀,hw₁], by linarith only [hv₁,hw₀]⟩
  have hscaled {a x y : ℝ} (h : |(x-a)/s-(y-a)/s| ≤ 1) : |x-y| ≤ s := by
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul] at h
    exact h
  have hvol (j : J) : volume (T' j) ≤ ENNReal.ofReal (4*R^2) := by
    apply volume_le_of_dist_bound hR
    rintro x ⟨hx, hx₁,hx₂,hx₃⟩ y ⟨hy, hy₁,hy₂,hy₃⟩
    obtain ⟨hx₀₁, _, hx₀₂, _, hx₀₃, _⟩ := hb' x hx
    obtain ⟨hy₀₁, _, hy₀₂, _, hy₀₃, _⟩ := hb' y hy
    have h₁ := hscaled (hcell hx₀₁ hy₀₁ (hx₁.trans hy₁.symm))
    have h₂ := hscaled (hcell hx₀₂ hy₀₂ (hx₂.trans hy₂.symm))
    have h₃ := hscaled (hcell hx₀₃ hy₀₃ (hx₃.trans hy₃.symm))
    apply hnear x hx y hy
    unfold Arc.paramDist
    rw [hf,hf]
    linarith only [h₁,h₂,h₃]
  have hn : (n:ℝ) ≤ 8*t/s+1 := by
    dsimp [n]
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (show 0 ≤ 8*t/s by positivity)) le_rfl
  calc
    volume T ≤ volume (⋃ j, T' j) := measure_mono hT
    _ ≤ ∑' j, volume (T' j) := measure_iUnion_le _
    _ ≤ ∑' _ : J, ENNReal.ofReal (4*R^2) := ENNReal.tsum_le_tsum hvol
    _ = ENNReal.ofReal ((n:ℝ)^3 * (4*R^2)) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [J, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_succ, pow_zero, one_mul]
      rw [ENNReal.ofReal_mul (by positivity)]
      simp [ENNReal.ofReal_mul, mul_assoc]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn 3) (by positivity)

/-- Slopes are close at three separated contacts. The resulting bound concerns only their centre coordinates. -/
lemma three_contact_centres (f : XY → Arc) (hf : ∀ x, (f x).p = x)
    (d₁ d₂ d₃ : Arc) (h₁ : d₁.Good) (h₂ : d₂.Good) (h₃ : d₃.Good) {δ t b k : ℝ}
    (hδ : 0 ≤ δ) (ht : 0 < t) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hk : 0 < k) (hk₁ : k ≤ 1) (hδt : δ ≤ t*b^2) :
    volume {x | (f x).Good ∧ ∃ w₁ w₂ w₃,
      (f x).contact d₁ δ t w₁ ∧ (f x).contact d₂ δ t w₂ ∧ (f x).contact d₃ δ t w₃ ∧
      |(f x).slopeGap d₁ w₁| ≤ 8*t*b ∧ |(f x).slopeGap d₂ w₂| ≤ 8*t*b ∧
      |(f x).slopeGap d₃ w₃| ≤ 8*t*b ∧ k ≤ w₂-w₁ ∧ k ≤ w₃-w₂} ≤
    ENNReal.ofReal (2^128*t^2*b^4/k^10) := by
  let T : Set XY := {x | (f x).Good ∧ ∃ w₁ w₂ w₃,
      (f x).contact d₁ δ t w₁ ∧ (f x).contact d₂ δ t w₂ ∧ (f x).contact d₃ δ t w₃ ∧
      |(f x).slopeGap d₁ w₁| ≤ 8*t*b ∧ |(f x).slopeGap d₂ w₂| ≤ 8*t*b ∧
      |(f x).slopeGap d₃ w₃| ≤ 8*t*b ∧ k ≤ w₂-w₁ ∧ k ≤ w₃-w₂}
  change volume T ≤ _
  have hb₂ : b^2 ≤ 1 := by nlinarith only [mul_le_mul hb₁ hb₁ hb (by norm_num)]
  have hδt' : δ ≤ t := hδt.trans (by nlinarith only [mul_le_mul_of_nonneg_left hb₂ ht.le])
  have hbox : ∀ x ∈ T, dist x d₁.p ≤ t ∧ |(f x).r - d₁.r| ≤ 4*t := by
    rintro x ⟨hx, w₁, _, _, hw₁, _, _, _, _, _, _, _⟩
    exact ⟨by simpa only [hf] using hw₁.2.2.2, hw₁.radius_upper hx h₁ hδt'⟩
  have kk : 0 < k^2 := by positivity
  have hkk : k^2 ≤ 1 := by nlinarith only [mul_le_mul hk₁ hk₁ hk.le (by norm_num)]
  by_cases hs : b ≤ k^2 / 2^20
  · let s := t*k^2/(3*2^20)
    let R := 2^22*t*b^2/k^2
    have hbvol := parameter_grid_bound f hf d₁ ht (show 0 < s by dsimp [s]; positivity)
      (show 0 ≤ R by dsimp [R]; positivity) hbox
    apply (hbvol ?_).trans
    · apply ENNReal.ofReal_le_ofReal
      have hN : 8*t/s+1 ≤ 2^26/k^2 := by
        dsimp [s]
        have he : 8*t/(t*k^2/(3*2^20)) = (24*2^20)/k^2 := by
          field_simp [ht.ne', hk.ne']
          ring
        rw [he]
        apply (le_div_iff₀ kk).2
        rw [add_mul, div_mul_cancel₀ _ kk.ne', one_mul]
        linarith only [hkk]
      calc
        _ ≤ (2^26/k^2)^3 * (4*R^2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [s]; positivity) hN 3) (by positivity)
        _ ≤ _ := by
          dsimp [R]
          rw [div_pow, div_pow]
          have he : (2^26)^3 / (k^2)^3 * (4*((2^22*t*b^2)^2/(k^2)^2)) = 2^124*t^2*b^4/k^10 := by ring
          rw [he]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg t)) (by positivity)) (by positivity)
    · rintro x ⟨hx, w₁, w₂, w₃, hc₁, hc₂, hc₃, hg₁, hg₂, hg₃, hk₁₂, hk₂₃⟩
      rintro y ⟨hy, v₁, v₂, v₃, hd₁, hd₂, hd₃, hh₁, hh₂, hh₃, _, _⟩ hclose
      have hc : (f y).paramDist (f x) ≤ t*k^2/2^20 := by
        have he : (f y).paramDist (f x) = (f x).paramDist (f y) := by
          unfold Arc.paramDist; rw [abs_sub_comm (f y).p.1, abs_sub_comm (f y).p.2, abs_sub_comm (f y).r]
        rw [he]
        exact hclose.trans_eq (by dsimp [s]; ring)
      have H := Arc.three_contacts_local hx h₁ h₂ h₃ hδ ht hb hk hk₁ hs hδt hc₁ hc₂ hc₃ hg₁ hg₂ hg₃ hk₁₂ hk₂₃
        (hd₁.qform_bound hy h₁ hδ ht.le hb hb₁ hδt hh₁)
        (hd₂.qform_bound hy h₂ hδ ht.le hb hb₁ hδt hh₂)
        (hd₃.qform_bound hy h₃ hδ ht.le hb hb₁ hδt hh₃) hc
      rw [dist_comm]
      have hd : dist y x ≤ (f y).paramDist (f x) := by simpa only [hf] using (f y).dist_le_paramDist (f x)
      exact hd.trans ((le_div_iff₀ kk).2 H)
  · have hvol : volume T ≤ ENNReal.ofReal (4*t^2) := by
      rw [← volume_closedBall_XY d₁.p ht.le]
      exact measure_mono (fun x hx => (hbox x hx).1)
    apply hvol.trans (ENNReal.ofReal_le_ofReal ?_)
    apply (le_div_iff₀ (by positivity : 0 < k^10)).2
    have h := pow_le_pow_left₀ (show 0 ≤ k^2/2^20 by positivity) (le_of_not_ge hs) 4
    have h' : k^8 ≤ 2^80*b^4 := by
      rw [div_pow, ← pow_mul, show ((2:ℝ)^20)^4 = (2:ℝ)^80 by norm_num] at h
      have H := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^80)).1 h
      change k^8 ≤ b^4 * (2:ℝ)^80 at H
      simpa only [mul_comm] using H
    have hk₈ : k^10 ≤ k^8 := by nlinarith only [mul_le_mul_of_nonneg_left hkk (show 0 ≤ k^8 by positivity)]
    have H := mul_le_mul_of_nonneg_left (hk₈.trans h') (show 0 ≤ 4*t^2 by positivity)
    nlinarith only [H, (show 0 ≤ t^2*b^4 by positivity)]

end
end OMA.MO108507

end

/-! Plane coordinates and measurable choices of avoiding strips. -/
section

open Set MeasureTheory Filter
open OMA.S_mo_108507 (Plane)
open scoped ENNReal Topology

namespace OMA.MO108507

noncomputable section

def centreBox : Set XY := Metric.closedBall 0 (1/32)
def centreMeasure : Measure XY := volume.restrict centreBox
def arcMeasure : Measure ℝ := volume.restrict arcI

def arcOf (r : XY → ℝ) (x : XY) : Arc := ⟨x, r x⟩
def constArc (r : ℝ) (x : XY) : Arc := ⟨x, r⟩

lemma centreBox_coords {x : XY} : x ∈ centreBox ↔ |x.1| ≤ 1/32 ∧ |x.2| ≤ 1/32 := by
  rw [centreBox, Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  simp

lemma arcOf_good {r : XY → ℝ} {x : XY} (hx : x ∈ centreBox)
    (hlo : 3/4 ≤ r x) (hhi : r x ≤ 5/4) : (arcOf r x).Good :=
  ⟨(centreBox_coords.1 hx).1, (centreBox_coords.1 hx).2, hlo, hhi⟩

lemma constArc_good {r : ℝ} {x : XY} (hx : x ∈ centreBox)
    (hlo : 3/4 ≤ r) (hhi : r ≤ 5/4) : (constArc r x).Good :=
  arcOf_good (r := fun _ => r) hx hlo hhi

instance : IsFiniteMeasure centreMeasure := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
instance : IsFiniteMeasure arcMeasure := isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne

lemma arcMeasure_univ : arcMeasure univ = ENNReal.ofReal (1/2) := by
  rw [arcMeasure, Measure.restrict_apply_univ, arcI, Real.volume_Icc]
  norm_num

lemma arcMeasure_apply_of_subset {s : Set ℝ} (hs : s ⊆ arcI) : arcMeasure s = volume s := by
  rw [arcMeasure, Measure.restrict_apply' (show MeasurableSet arcI from measurableSet_Icc), inter_eq_left.mpr hs]

lemma centreMeasure_apply_of_subset {s : Set XY} (hs : s ⊆ centreBox) : centreMeasure s = volume s := by
  rw [centreMeasure, Measure.restrict_apply' (show MeasurableSet centreBox from Metric.isClosed_closedBall.measurableSet),
    inter_eq_left.mpr hs]

lemma measurable_arc_u {α : Type*} [MeasurableSpace α] {x : α → XY} {r w : α → ℝ}
    (hx : Measurable x) (hr : Measurable r) (hw : Measurable w) :
    Measurable (fun z => (Arc.mk (x z) (r z)).u (w z)) := by
  change Measurable (fun z => (w z - (x z).1) / r z)
  exact (hw.sub hx.fst).div hr

lemma measurable_arc_height {α : Type*} [MeasurableSpace α] {x : α → XY} {r w : α → ℝ}
    (hx : Measurable x) (hr : Measurable r) (hw : Measurable w) :
    Measurable (fun z => (Arc.mk (x z) (r z)).height (w z)) := by
  have hU : Continuous up := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  exact hx.snd.add (hr.mul (hU.measurable.comp (measurable_arc_u hx hr hw)))

lemma continuous_arc_height_const {r : ℝ} (_hr : r ≠ 0) :
    Continuous (fun z : XY × ℝ => (constArc r z.1).height z.2) := by
  have hu : Continuous (fun z : XY × ℝ => (z.2-z.1.1)/r) := (continuous_snd.sub continuous_fst.fst).div_const r
  have hU : Continuous up := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  exact continuous_fst.snd.add (continuous_const.mul (hU.comp hu))

def cart : Plane ≃ᵐ XY := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
  (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))

lemma cart_preserving : MeasurePreserving cart :=
  (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

def euclidSq (y x : XY) : ℝ := (y.1 - x.1)^2 + (y.2 - x.2)^2

lemma cart_dist_sq (y x : Plane) : (dist y x)^2 = euclidSq (cart y) (cart x) := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euclidSq, cart, ← sq_abs]

lemma Arc.height_euclidSq {c : Arc} (hc : c.Good) {w : ℝ} (hw : w ∈ arcI) :
    euclidSq (w, c.height w) c.p = c.r^2 := by
  have he := c.center_x hc w
  have hu := up_sq (c.abs_u_le hc hw)
  unfold euclidSq
  change (w-c.p.1)^2 + (c.height w-c.p.2)^2 = c.r^2
  rw [← he]
  unfold Arc.height
  linear_combination c.r^2 * hu

lemma Arc.height_radius_diff {x : XY} (hx : x ∈ centreBox) {r w ε : ℝ}
    (hr : r ∈ Icc (1-ε) 1) (hε : ε ≤ 1/4) (hw : w ∈ arcI) :
    |(constArc r x).height w - (constArc 1 x).height w| ≤ 2*ε := by
  let c := constArc r x
  let d := constArc 1 x
  have hc : c.Good := constArc_good hx (by linarith only [hr.1,hε]) (by linarith only [hr.2])
  have hd : d.Good := constArc_good hx (by norm_num) (by norm_num)
  have hrad : |r-1| ≤ ε := by rw [abs_of_nonpos (sub_nonpos.mpr hr.2)]; linarith only [hr.1]
  have hε₀ : 0 ≤ ε := (abs_nonneg _).trans hrad
  have he : c.u w - d.u w = (1-r)*c.u w := by
    have hu := c.center_x hc w
    have hv : d.u w = w-x.1 := by simp [d, constArc, Arc.u]
    change r*c.u w = w-x.1 at hu
    rw [hv, ← hu]
    ring
  have hgap : |c.u w-d.u w| ≤ ε/2 := by
    rw [he,abs_mul,abs_sub_comm]
    exact (mul_le_mul hrad (c.abs_u_le hc hw) (abs_nonneg _) hε₀).trans_eq (by ring)
  have hU : |up (c.u w)| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ up (c.u w) from Real.sqrt_nonneg _)]
    exact (up_bounds (c.abs_u_le hc hw)).2
  have he' : c.height w-d.height w = (r-1)*up (c.u w) + (up (c.u w)-up (d.u w)) := by
    unfold Arc.height
    change x.2+r*up (c.u w) - (x.2+1*up (d.u w)) = _
    ring
  change |c.height w-d.height w| ≤ _
  rw [he']
  have H := abs_add_le ((r-1)*up (c.u w)) (up (c.u w)-up (d.u w))
  rw [abs_mul] at H
  linarith only [H, (abs_up_sub_le (c.abs_u_le hc hw) (d.abs_u_le hd hw)).trans hgap,
    (mul_le_mul hrad hU (abs_nonneg _) hε₀ : |r-1| * |up (c.u w)| ≤ ε * 1), hε₀]

lemma exists_finite_const_patch {X ι : Type*} [MeasurableSpace X] (U : ι → Set X)
    (hU : ∀ i, MeasurableSet (U i)) (a : ι → ℝ) (s : Finset ι) :
    ∃ f : X → ℝ, Measurable f ∧ ∀ x ∈ ⋃ i ∈ s, U i, ∃ i ∈ s, x ∈ U i ∧ f x = a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, measurable_const, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f, hf, H⟩ := ih
    refine ⟨(U i).piecewise (fun _ => a i) f, measurable_const.piecewise (hU i) hf, ?_⟩
    intro x hx
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at hx
    by_cases hx' : x ∈ U i
    · exact ⟨i, Finset.mem_insert_self .., hx', by simp [hx']⟩
    · have hs : x ∈ ⋃ j ∈ s, U j := hx.resolve_left hx'
      obtain ⟨j,hj,hxj,hf'⟩ := H x hs
      exact ⟨j, Finset.mem_insert_of_mem hj, hxj, by simp [hx',hf']⟩

def avoids (K : Set XY) : Prop :=
  ∀ x : XY, ∀ ε > (0 : ℝ), ∃ r ∈ Icc (1-ε) 1, ∀ y ∈ K, euclidSq y x ≠ r^2

lemma exists_avoiding_strips {K : Set XY} (hK : IsCompact K) (ha : avoids K)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/4) :
    ∃ r : XY → ℝ, Measurable r ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ x ∈ centreBox, r x ∈ Icc (1-ε) 1 ∧ Disjoint ((arcOf r x).strip δ) K := by
  let U (r δ : ℝ) : Set XY := {x | ∀ z : XY, z ∈ arcI ×ˢ Icc (-δ) δ →
       (z.1, (constArc r x).height z.1 + z.2) ∉ K}
  have hc (r : ℝ) (hr : r ≠ 0) : Continuous (fun p : XY × XY =>
       (p.2.1, (constArc r p.1).height p.2.1 + p.2.2)) :=
    continuous_snd.fst.prodMk (((continuous_arc_height_const hr).comp
      (continuous_fst.prodMk continuous_snd.fst)).add continuous_snd.snd)
  have hU (r δ : ℝ) (hr : r ≠ 0) : IsOpen (U r δ) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (fun z hz => ((hc r hr).isOpen_preimage _ hK.isClosed.isOpen_compl).mem_nhds (hx z hz))
  have hcover : ∀ x ∈ centreBox, ∃ r ∈ Icc (1-ε) 1, ∃ δ > 0, x ∈ U r δ := by
    intro x hx
    obtain ⟨r,hr,hra⟩ := ha x ε hε
    have hg : (constArc r x).Good := constArc_good hx (by linarith only [hr.1,hε']) (by linarith only [hr.2])
    let f : ℝ → XY := fun w => (w, (constArc r x).height w)
    have hfc : Continuous f := continuous_id.prodMk ((continuous_arc_height_const hg.pos.ne').comp
      (continuous_const.prodMk continuous_id))
    have hsub : f '' arcI ⊆ Kᶜ := by
      rintro _ ⟨w,hw,rfl⟩
      intro hyn
      exact hra _ hyn ((constArc r x).height_euclidSq hg hw)
    obtain ⟨δ,hδ,hD⟩ := (isCompact_Icc.image hfc).exists_cthickening_subset_open hK.isClosed.isOpen_compl hsub
    refine ⟨r,hr,δ,hδ, ?_⟩
    intro z hz
    apply hD
    have hz' : f z.1 ∈ f '' arcI := ⟨z.1,hz.1,rfl⟩
    apply Metric.mem_cthickening_of_dist_le _ (f z.1) _ _ hz'
    change dist (z.1, (constArc r x).height z.1 + z.2) (z.1, (constArc r x).height z.1) ≤ δ
    rw [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, max_le_iff]
    exact ⟨hδ.le, abs_le.2 hz.2⟩
  let J := {j : ℝ × ℝ // j.1 ∈ Icc (1-ε) 1 ∧ 0 < j.2}
  let V (j : J) : Set XY := U j.val.1 j.val.2
  have hv (j : J) : IsOpen (V j) := hU _ _ (by have := j.property.1.1; linarith only [this,hε'])
  have hcov : centreBox ⊆ ⋃ j, V j := by
    intro x hx
    obtain ⟨r,hr,δ,hδ,hx'⟩ := hcover x hx
    exact mem_iUnion.mpr ⟨⟨(r,δ),hr,hδ⟩,hx'⟩
  obtain ⟨s,hs⟩ := (isCompact_closedBall (x := (0:XY)) (r := 1/32)).elim_finite_subcover V hv hcov
  obtain ⟨r,hr,hp⟩ := exists_finite_const_patch V (fun j => (hv j).measurableSet) (fun j => j.val.1) s
  classical
  have hδfin (s : Finset J) : ∃ δ > 0, δ ≤ ε ∧ ∀ j ∈ s, δ ≤ j.val.2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨ε,hε,le_rfl,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨δ,hδ,hδε,hlim⟩ := ih
      refine ⟨min δ j.val.2, lt_min hδ j.property.2, (min_le_left ..).trans hδε, ?_⟩
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact min_le_right ..
      · exact (min_le_left ..).trans (hlim _ hi)
  obtain ⟨δ,hδ,hδε,hmin⟩ := hδfin s
  refine ⟨r,hr,δ,hδ,hδε,?_⟩
  intro x hx
  obtain ⟨j,hj,hxj,hxr⟩ := hp x (hs hx)
  refine ⟨hxr ▸ j.property.1, Set.disjoint_left.mpr ?_⟩
  intro y hy hyK
  change y.1 ∈ arcI ∧ |y.2 - (constArc (r x) x).height y.1| ≤ δ at hy
  rw [hxr] at hy
  let z : XY := (y.1, y.2 - (constArc j.val.1 x).height y.1)
  have hz : z ∈ arcI ×ˢ Icc (-j.val.2) j.val.2 := ⟨hy.1, abs_le.1 (hy.2.trans (hmin j hj))⟩
  exact hxj z hz (by simpa [z] using hyK)

end
end OMA.MO108507

end

/-! Product measure estimates for sections. -/
section

open Set MeasureTheory
open scoped ENNReal

namespace OMA.MO108507

noncomputable section

section Product
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

lemma prod_le_of_sections (μ : Measure X) (ν : Measure Y) [SFinite ν] {S : Set (X × Y)}
    (hS : MeasurableSet S) (A : Set X) (C : ℝ≥0∞)
    (hb : ∀ x, ν (Prod.mk x ⁻¹' S) ≤ C) (hz : ∀ x ∉ A, ν (Prod.mk x ⁻¹' S) = 0) :
    (μ.prod ν) S ≤ μ A * C := by
  classical
  rw [Measure.prod_apply hS, mul_comm (μ A) C, ← measure_toMeasurable A,
    ← lintegral_indicator_const (measurableSet_toMeasurable μ A)]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ toMeasurable μ A
  · rw [Set.indicator_of_mem hx]
    exact hb x
  · rw [Set.indicator_of_notMem hx]
    exact (hz x (fun h => hx (subset_toMeasurable _ _ h))).le

lemma le_prod_of_sections (μ : Measure X) (ν : Measure Y) [SFinite ν] {S : Set (X × Y)}
    (hS : MeasurableSet S) {A : Set X} (hA : MeasurableSet A) (C : ℝ≥0∞)
    (hb : ∀ x ∈ A, C ≤ ν (Prod.mk x ⁻¹' S)) : μ A * C ≤ (μ.prod ν) S := by
  classical
  rw [Measure.prod_apply hS, mul_comm (μ A), ← lintegral_indicator_const hA]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    exact hb x hx
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

def cycle : X × (Y × Z) ≃ᵐ Z × (X × Y) := MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm

lemma cycle_preserving (μ : Measure X) (ν : Measure Y) (τ : Measure Z)
    [SFinite μ] [SFinite ν] [SFinite τ] :
    MeasurePreserving (cycle : X × (Y × Z) ≃ᵐ _) (μ.prod (ν.prod τ)) (τ.prod (μ.prod ν)) :=
  Measure.measurePreserving_swap.comp ((measurePreserving_prodAssoc μ ν τ).symm _)

end Product

abbrev Triple (X : Type*) := X × X × X

def triMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) : Measure (Triple X) :=
  μ.prod (μ.prod μ)

instance {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    IsFiniteMeasure (triMeasure μ) := by unfold triMeasure; infer_instance

lemma triMeasure_prod {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] (A B C : Set X) :
    triMeasure μ (A ×ˢ B ×ˢ C) = μ A * μ B * μ C := by
  rw [triMeasure, Measure.prod_prod, Measure.prod_prod, mul_assoc]

def anglesApart (k : ℝ) (w : Triple ℝ) : Prop := k ≤ |w.1-w.2.1| ∧ k ≤ |w.1-w.2.2| ∧ k ≤ |w.2.1-w.2.2|

lemma measurable_real_abs {X : Type*} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun x => |f x|) := continuous_abs.measurable.comp hf

lemma measurable_anglesApart (k : ℝ) : MeasurableSet {w : Triple ℝ | anglesApart k w} := by
  unfold anglesApart
  exact (measurableSet_le measurable_const (measurable_real_abs (measurable_fst.sub measurable_snd.fst))).inter
    ((measurableSet_le measurable_const (measurable_real_abs (measurable_fst.sub measurable_snd.snd))).inter
      (measurableSet_le measurable_const (measurable_real_abs (measurable_snd.fst.sub measurable_snd.snd))))

lemma triple_angle_lower (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν ≤ volume)
    {B : Set ℝ} (hB : MeasurableSet B) {k : ℝ} (hk : 0 < k) (hm : ENNReal.ofReal (8*k) ≤ ν B) :
    ENNReal.ofReal (k^3) ≤ triMeasure ν {w | w.1 ∈ B ∧ w.2.1 ∈ B ∧ w.2.2 ∈ B ∧ anglesApart k w} := by
  let E (x : ℝ) : Set ℝ := {y | |x-y| < k}
  have he (x : ℝ) : MeasurableSet (E x) := measurableSet_lt (measurable_real_abs (measurable_const.sub measurable_id)) measurable_const
  have hE (x : ℝ) : ν (E x) ≤ ENNReal.ofReal (2*k) := by
    have hsub : E x ⊆ Icc (x-k) (x+k) := by
      intro y hy
      change |x-y| < k at hy
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hy
      exact ⟨by linarith only [h₂],by linarith only [h₁]⟩
    calc
      ν (E x) ≤ volume (Icc (x-k) (x+k)) := (hν _).trans (measure_mono hsub)
      _ = _ := by rw [Real.volume_Icc]; congr 1; ring
  have hcut (x y : ℝ) : ENNReal.ofReal k ≤ ν (B \ (E x ∪ E y)) := by
    have hs : B ⊆ (B \ (E x ∪ E y)) ∪ (E x ∪ E y) := by
      intro z hz
      by_cases h : z ∈ E x ∪ E y
      · exact Or.inr h
      · exact Or.inl ⟨hz,h⟩
    have hM := calc
      ENNReal.ofReal (8*k) ≤ ν B := hm
      _ ≤ ν (B \ (E x ∪ E y)) + ν (E x ∪ E y) := (measure_mono hs).trans (measure_union_le _ _)
      _ ≤ ν (B \ (E x ∪ E y)) + (ENNReal.ofReal (2*k) + ENNReal.ofReal (2*k)) :=
        add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add (hE x) (hE y)))
    rw [←ENNReal.ofReal_add (by positivity) (by positivity), show 2*k+2*k=4*k by ring] at hM
    have hN : ENNReal.ofReal k + ENNReal.ofReal (4*k) ≤ ENNReal.ofReal (8*k) := by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hk])
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (hN.trans hM)
  let S : Set (Triple ℝ) := {w | w.1 ∈ B ∧ w.2.1 ∈ B ∧ w.2.2 ∈ B ∧ anglesApart k w}
  have hS : MeasurableSet S := (hB.preimage measurable_fst).inter
    ((hB.preimage measurable_snd.fst).inter ((hB.preimage measurable_snd.snd).inter (measurable_anglesApart k)))
  unfold triMeasure
  calc
    ENNReal.ofReal (k^3) = (ENNReal.ofReal k)^3 := ENNReal.ofReal_pow hk.le _
    _ ≤ ν B * (ENNReal.ofReal k * ENNReal.ofReal k) := by
      rw [pow_succ, pow_succ, pow_one, mul_assoc]
      exact mul_le_mul_left ((ENNReal.ofReal_le_ofReal (by linarith only [hk] : k ≤ 8*k)).trans hm) _
    _ ≤ (ν.prod (ν.prod ν)) S := by
      apply le_prod_of_sections ν (ν.prod ν) hS hB
      intro x hx
      have hX : ENNReal.ofReal k ≤ ν (B \ E x) :=
        (hcut x x).trans_eq (by rw [union_self])
      refine (mul_le_mul_left hX _).trans ?_
      apply le_prod_of_sections ν ν (hS.preimage measurable_prodMk_left) (hB.diff (he x))
      rintro y ⟨hy, hxy⟩
      refine (hcut x y).trans (measure_mono ?_)
      rintro z ⟨hz, hxz⟩
      change (x,y,z) ∈ S
      exact ⟨hx, hy, hz, le_of_not_gt hxy,
        le_of_not_gt (fun h => hxz (Or.inl h)), le_of_not_gt (fun h => hxz (Or.inr h))⟩

end
end OMA.MO108507

end

/-! Counting high overlap in one bin of centre distances and slope gaps. -/
section

open Set MeasureTheory
open scoped ENNReal

namespace OMA.MO108507

noncomputable section

lemma centreMeasure_le : centreMeasure ≤ volume := Measure.restrict_le_self
lemma arcMeasure_le : arcMeasure ≤ volume := Measure.restrict_le_self
lemma centreMeasure_univ_le : centreMeasure univ ≤ 1 := by
  rw [centreMeasure, Measure.restrict_apply_univ, centreBox, volume_closedBall_XY _ (by norm_num)]
  norm_num
lemma arcMeasure_univ_le : arcMeasure univ ≤ 1 := by rw [arcMeasure_univ]; norm_num

lemma centreMeasure_ball_le (x : XY) {t : ℝ} (ht : 0 ≤ t) :
    centreMeasure (Metric.closedBall x t) ≤ ENNReal.ofReal (4*t^2) :=
  (centreMeasure_le _).trans_eq (volume_closedBall_XY x ht)

def adj (r : XY → ℝ) (δ t b : ℝ) (bot : Prop) (x y : XY) (w : ℝ) : Prop :=
  x ∈ centreBox ∧ y ∈ centreBox ∧ (arcOf r x).contact (arcOf r y) δ t w ∧
    |(arcOf r x).slopeGap (arcOf r y) w| ≤ 8*t*b ∧
    (bot ∨ 4*t*b ≤ |(arcOf r x).slopeGap (arcOf r y) w|)

lemma measurable_adj {X : Type*} [MeasurableSpace X] {r : XY → ℝ} (hr : Measurable r)
    {x y : X → XY} {w : X → ℝ} (hx : Measurable x) (hy : Measurable y) (hw : Measurable w)
    (δ t b : ℝ) (bot : Prop) : MeasurableSet {z | adj r δ t b bot (x z) (y z) (w z)} := by
  have hBox : MeasurableSet centreBox := Metric.isClosed_closedBall.measurableSet
  have hI : MeasurableSet arcI := measurableSet_Icc
  have hh := measurable_real_abs ((measurable_arc_height hx (hr.comp hx) hw).sub
    (measurable_arc_height hy (hr.comp hy) hw))
  have hd := hx.dist hy
  have hgap : Measurable (fun z => |(arcOf r (x z)).slopeGap (arcOf r (y z)) (w z)|) :=
    measurable_real_abs ((measurable_arc_u hx (hr.comp hx) hw).sub (measurable_arc_u hy (hr.comp hy) hw))
  have hcontact : MeasurableSet {z | (arcOf r (x z)).contact (arcOf r (y z)) δ t (w z)} :=
    (hI.preimage hw).inter ((measurableSet_le hh measurable_const).inter
      ((measurableSet_lt measurable_const hd).inter (measurableSet_le hd measurable_const)))
  have hbot : MeasurableSet {z | bot ∨ 4*t*b ≤ |(arcOf r (x z)).slopeGap (arcOf r (y z)) (w z)|} := by
    by_cases h : bot
    · simp [h]
    · simpa only [h, false_or] using measurableSet_le measurable_const hgap
  exact (hBox.preimage hx).inter ((hBox.preimage hy).inter
    (hcontact.inter ((measurableSet_le hgap measurable_const).inter hbot)))

def contactMass (r : XY → ℝ) (δ t b : ℝ) (bot : Prop) (z : XY × ℝ) : ℝ≥0∞ :=
  centreMeasure {y | adj r δ t b bot z.1 y z.2}

lemma measurable_contactMass {r : XY → ℝ} (hr : Measurable r) (δ t b : ℝ) (bot : Prop) :
    Measurable (contactMass r δ t b bot) :=
  measurable_measure_prodMk_left (ν := centreMeasure)
    (measurable_adj hr measurable_fst.fst measurable_snd measurable_fst.snd δ t b bot)

def badMass (r : XY → ℝ) (δ t b : ℝ) (bot : Prop) (a : ℝ) : Set (XY × ℝ) :=
  {z | ENNReal.ofReal (δ*a) < contactMass r δ t b bot z}

lemma measurable_badMass {r : XY → ℝ} (hr : Measurable r) (δ t b : ℝ) (bot : Prop) (a : ℝ) :
    MeasurableSet (badMass r δ t b bot a) := measurableSet_lt measurable_const (measurable_contactMass hr ..)

/-- The witnesses may be given in any order. -/
lemma unordered_contact_centres (r : XY → ℝ) (d : Triple XY) {δ t b k : ℝ} (bot : Prop)
    (hg : ∀ x ∈ centreBox, (arcOf r x).Good)
    (hδ : 0 ≤ δ) (ht : 0 < t) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hk : 0 < k) (hk₁ : k ≤ 1) (hδt : δ ≤ t*b^2) :
    centreMeasure {x | ∃ w : Triple ℝ, adj r δ t b bot x d.1 w.1 ∧
      adj r δ t b bot x d.2.1 w.2.1 ∧ adj r δ t b bot x d.2.2 w.2.2 ∧ anglesApart k w} ≤
      ENNReal.ofReal (6 * (2^128*t^2*b^4/k^10)) := by
  let S (a₁ a₂ a₃ : XY) : Set XY := {x | ∃ w₁ w₂ w₃,
    adj r δ t b bot x a₁ w₁ ∧ adj r δ t b bot x a₂ w₂ ∧ adj r δ t b bot x a₃ w₃ ∧
    k ≤ w₂-w₁ ∧ k ≤ w₃-w₂}
  let U := S d.1 d.2.1 d.2.2 ∪ S d.1 d.2.2 d.2.1 ∪ S d.2.1 d.1 d.2.2 ∪
    S d.2.1 d.2.2 d.1 ∪ S d.2.2 d.1 d.2.1 ∪ S d.2.2 d.2.1 d.1
  have hS (a₁ a₂ a₃ : XY) : centreMeasure (S a₁ a₂ a₃) ≤
      ENNReal.ofReal (2^128*t^2*b^4/k^10) := by
    rcases (S a₁ a₂ a₃).eq_empty_or_nonempty with h | ⟨x,hx⟩
    · rw [h,measure_empty]; exact zero_le
    obtain ⟨w₁,w₂,w₃,h₁,h₂,h₃,_,_⟩ := hx
    apply (centreMeasure_le _).trans
    refine le_trans (measure_mono ?_) (three_contact_centres (arcOf r) (fun _ => rfl)
      (arcOf r a₁) (arcOf r a₂) (arcOf r a₃) (hg _ h₁.2.1) (hg _ h₂.2.1) (hg _ h₃.2.1)
      hδ ht hb hb₁ hk hk₁ hδt)
    rintro y ⟨u₁,u₂,u₃,ha₁,ha₂,ha₃,hu₁,hu₂⟩
    exact ⟨hg _ ha₁.1,u₁,u₂,u₃,ha₁.2.2.1,ha₂.2.2.1,ha₃.2.2.1,
      ha₁.2.2.2.1,ha₂.2.2.2.1,ha₃.2.2.2.1,hu₁,hu₂⟩
  have hs : {x | ∃ w : Triple ℝ, adj r δ t b bot x d.1 w.1 ∧
      adj r δ t b bot x d.2.1 w.2.1 ∧ adj r δ t b bot x d.2.2 w.2.2 ∧ anglesApart k w} ⊆ U := by
    rintro x ⟨⟨w₁,w₂,w₃⟩,h₁,h₂,h₃,h₁₂,h₁₃,h₂₃⟩
    have gap {a b : ℝ} (h : k ≤ |a-b|) (hab : a ≤ b) : k ≤ b-a := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at h
      exact h
    have gap' {a b : ℝ} (h : k ≤ |a-b|) (hba : b ≤ a) : k ≤ a-b := by
      rwa [← abs_of_nonneg (sub_nonneg.mpr hba)]
    simp only [U, mem_union]
    rcases le_total w₁ w₂ with h12 | h21
    · rcases le_total w₂ w₃ with h23 | h32
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨w₁,w₂,w₃,h₁,h₂,h₃,gap h₁₂ h12,gap h₂₃ h23⟩))))
      · rcases le_total w₁ w₃ with h13 | h31
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨w₁,w₃,w₂,h₁,h₃,h₂,gap h₁₃ h13,gap' h₂₃ h32⟩))))
        · exact Or.inl (Or.inr ⟨w₃,w₁,w₂,h₃,h₁,h₂,gap' h₁₃ h31,gap h₁₂ h12⟩)
    · rcases le_total w₁ w₃ with h13 | h31
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨w₂,w₁,w₃,h₂,h₁,h₃,gap' h₁₂ h21,gap h₁₃ h13⟩)))
      · rcases le_total w₂ w₃ with h23 | h32
        · exact Or.inl (Or.inl (Or.inr ⟨w₂,w₃,w₁,h₂,h₃,h₁,gap h₂₃ h23,gap' h₁₃ h31⟩))
        · exact Or.inr ⟨w₃,w₂,w₁,h₃,h₂,h₁,gap' h₂₃ h32,gap' h₁₂ h21⟩
  let L := ENNReal.ofReal (2^128*t^2*b^4/k^10)
  calc
    _ ≤ centreMeasure U := measure_mono hs
    _ ≤ L+L+L+L+L+L := by
      unfold U
      apply (measure_union_le _ _).trans (add_le_add ?_ (hS ..))
      apply (measure_union_le _ _).trans (add_le_add ?_ (hS ..))
      apply (measure_union_le _ _).trans (add_le_add ?_ (hS ..))
      apply (measure_union_le _ _).trans (add_le_add ?_ (hS ..))
      exact (measure_union_le _ _).trans (add_le_add (hS ..) (hS ..))
    _ = _ := by
      dsimp [L]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

lemma two_neighbours_bound {t : ℝ} (ht : 0 ≤ t) :
    triMeasure centreMeasure {d | dist d.1 d.2.1 ≤ 2*t ∧ dist d.1 d.2.2 ≤ 2*t} ≤
       ENNReal.ofReal (2^8*t^4) := by
  have hm : MeasurableSet {d : Triple XY | dist d.1 d.2.1 ≤ 2*t ∧ dist d.1 d.2.2 ≤ 2*t} :=
    (measurableSet_le (measurable_fst.dist measurable_snd.fst) measurable_const).inter
    (measurableSet_le (measurable_fst.dist measurable_snd.snd) measurable_const)
  unfold triMeasure
  refine (prod_le_of_sections centreMeasure _ hm univ (ENNReal.ofReal (2^8*t^4)) ?_ (by simp)).trans ?_
  · intro x
    let S := Metric.closedBall x (2*t)
    have hs : Prod.mk x ⁻¹' {d : Triple XY | dist d.1 d.2.1 ≤ 2*t ∧ dist d.1 d.2.2 ≤ 2*t} = S ×ˢ S := by
      ext d
      simp [S, Metric.mem_closedBall, dist_comm x]
    rw [hs, Measure.prod_prod]
    have h' := centreMeasure_ball_le x (by positivity : 0 ≤ 2*t)
    calc
      _ ≤ ENNReal.ofReal (4*(2*t)^2) * ENNReal.ofReal (4*(2*t)^2) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · simpa only [one_mul] using mul_le_mul_left centreMeasure_univ_le (ENNReal.ofReal (2^8*t^4))

lemma badMass_bound {r : XY → ℝ} (hr : Measurable r)
    (hg : ∀ x ∈ centreBox, (arcOf r x).Good) {δ t b k a : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hk : 0 < k) (hk₁ : k ≤ 1) (ha : 0 < a) (hδt : δ ≤ t*b^2)
    (bot : Prop) (hbot : bot → t*b^2 ≤ 4*δ) :
    (centreMeasure.prod arcMeasure) (badMass r δ t b bot a) ≤
      ENNReal.ofReal (8*k + 2^200*t^3*b/(k^13*a^3)) := by
  let μ := centreMeasure
  let ν := arcMeasure
  let B := badMass r δ t b bot a
  let G : Set XY := {x | ENNReal.ofReal (8*k) ≤ ν (Prod.mk x ⁻¹' B)}
  let α := ENNReal.ofReal (δ*a)
  let C := ENNReal.ofReal (2^20*δ/(t*b))
  let P := ENNReal.ofReal (6*(2^128*t^2*b^4/k^10))
  let D : Set (Triple XY) := {d | dist d.1 d.2.1 ≤ 2*t ∧ dist d.1 d.2.2 ≤ 2*t}
  let rel (x : XY) (w : Triple ℝ) (d : Triple XY) : Prop :=
    adj r δ t b bot x d.1 w.1 ∧ adj r δ t b bot x d.2.1 w.2.1 ∧
      adj r δ t b bot x d.2.2 w.2.2 ∧ anglesApart k w
  let S : Set (XY × (Triple ℝ × Triple XY)) := {z | rel z.1 z.2.1 z.2.2}
  let S' : Set (Triple XY × (XY × Triple ℝ)) := {z | rel z.2.1 z.2.2 z.1}
  let M := μ.prod ((triMeasure ν).prod (triMeasure μ))
  let M' := (triMeasure μ).prod (μ.prod (triMeasure ν))
  have hB : MeasurableSet B := measurable_badMass hr ..
  have hG : MeasurableSet G := measurableSet_le measurable_const
    (measurable_measure_prodMk_left (ν := ν) hB)
  have hS : MeasurableSet S := by
    exact (measurable_adj hr measurable_fst measurable_snd.snd.fst measurable_snd.fst.fst ..).inter
      ((measurable_adj hr measurable_fst measurable_snd.snd.snd.fst measurable_snd.fst.snd.fst ..).inter
      ((measurable_adj hr measurable_fst measurable_snd.snd.snd.snd measurable_snd.fst.snd.snd ..).inter
        ((measurable_anglesApart k).preimage measurable_snd.fst)))
  have hS' : MeasurableSet S' := hS.preimage (cycle : XY × (Triple ℝ × Triple XY) ≃ᵐ _).symm.measurable
  have hperm : M S = M' S' := (cycle_preserving μ (triMeasure ν) (triMeasure μ)).measure_preimage hS'.nullMeasurableSet
  have hlow : μ G * (ENNReal.ofReal (k^3) * α^3) ≤ M S := by
    apply le_prod_of_sections μ _ hS hG
    intro x hx
    let A : Set (Triple ℝ) := {w | w.1 ∈ Prod.mk x ⁻¹' B ∧ w.2.1 ∈ Prod.mk x ⁻¹' B ∧
      w.2.2 ∈ Prod.mk x ⁻¹' B ∧ anglesApart k w}
    have hBx : MeasurableSet (Prod.mk x ⁻¹' B) := hB.preimage measurable_prodMk_left
    have hA : MeasurableSet A := (hBx.preimage measurable_fst).inter
      ((hBx.preimage measurable_snd.fst).inter ((hBx.preimage measurable_snd.snd).inter (measurable_anglesApart k)))
    apply (mul_le_mul_left (triple_angle_lower ν arcMeasure_le hBx hk hx) _).trans
    apply le_prod_of_sections (triMeasure ν) (triMeasure μ) (hS.preimage measurable_prodMk_left) hA
    rintro w ⟨hw₁,hw₂,hw₃,hwk⟩
    let L (u : ℝ) : Set XY := {y | adj r δ t b bot x y u}
    have h1 : α ≤ μ (L w.1) := (show α < contactMass r δ t b bot (x,w.1) from hw₁).le
    have h2 : α ≤ μ (L w.2.1) := (show α < contactMass r δ t b bot (x,w.2.1) from hw₂).le
    have h3 : α ≤ μ (L w.2.2) := (show α < contactMass r δ t b bot (x,w.2.2) from hw₃).le
    calc
      α^3 ≤ μ (L w.1) * μ (L w.2.1) * μ (L w.2.2) := by rw [show α^3 = α*α*α by ring]; gcongr
      _ = triMeasure μ (L w.1 ×ˢ L w.2.1 ×ˢ L w.2.2) := (triMeasure_prod ..).symm
      _ ≤ _ := by
        apply measure_mono
        intro d hd
        change rel x w d
        exact ⟨hd.1,hd.2.1,hd.2.2,hwk⟩
  have hu : M' S' ≤ (triMeasure μ) D * (P * C^3) := by
    apply prod_le_of_sections (triMeasure μ) _ hS' D _
    · intro d
      let A : Set XY := {x | ∃ w : Triple ℝ, rel x w d}
      let T := Prod.mk d ⁻¹' S'
      have hT : MeasurableSet T := hS'.preimage measurable_prodMk_left
      have hA : μ A ≤ P := unordered_contact_centres r d bot hg hδ.le ht hb.le hb₁ hk hk₁ hδt
      apply (prod_le_of_sections μ (triMeasure ν) hT A (C^3) ?_ ?_).trans (mul_le_mul_left hA _)
      · intro x
        let W (y : XY) : Set ℝ := {w | adj r δ t b bot x y w}
        have hw (y : XY) : ν (W y) ≤ C := by
          rcases (W y).eq_empty_or_nonempty with h | ⟨w,hw⟩
          · rw [h,measure_empty]; exact zero_le
          obtain ⟨hxc,hyc,_,_,_⟩ := (show adj r δ t b bot x y w from hw)
          exact ((arcMeasure_le _).trans (measure_mono (fun q hq => (show adj r δ t b bot x y q from hq).2.2))).trans
            (Arc.contact.overlap_length (hg x hxc) (hg y hyc) hδ ht hb hδt hb₁ bot hbot)
        calc
          _ ≤ triMeasure ν (W d.1 ×ˢ W d.2.1 ×ˢ W d.2.2) := measure_mono
            (fun w (h : rel x w d) => ⟨h.1,h.2.1,h.2.2.1⟩)
          _ = _ := triMeasure_prod ..
          _ ≤ C^3 := by rw [show C^3 = C*C*C by ring]; gcongr <;> apply hw
      · intro x hx
        apply measure_mono_null (t := ∅) _ (measure_empty)
        intro w hw
        exact hx ⟨w,hw⟩
    · intro d hd
      apply measure_mono_null (t := ∅) _ (measure_empty)
      rintro ⟨x,w⟩ (hw : rel x w d)
      have ha : dist x d.1 ≤ t := hw.1.2.2.1.2.2.2
      have hb : dist x d.2.1 ≤ t := hw.2.1.2.2.1.2.2.2
      have hc : dist x d.2.2 ≤ t := hw.2.2.1.2.2.1.2.2.2
      have H (z : XY) (hz : dist x z ≤ t) : dist d.1 z ≤ 2*t := calc
        _ ≤ dist d.1 x + dist x z := dist_triangle ..
        _ ≤ t+t := add_le_add (dist_comm d.1 x ▸ ha) hz
        _ = _ := by ring
      exact hd ⟨H _ hb,H _ hc⟩
  have H : μ G * (ENNReal.ofReal (k^3) * α^3) ≤
      ENNReal.ofReal (2^8*t^4) * (P*C^3) :=
    hlow.trans (hperm ▸ hu.trans (mul_le_mul_left (two_neighbours_bound ht.le) _))
  have hGbound : μ G ≤ ENNReal.ofReal (2^200*t^3*b/(k^13*a^3)) := by
    have hp : 0 < ENNReal.ofReal (k^3) * α^3 := by dsimp [α]; positivity
    have hf : ENNReal.ofReal (k^3) * α^3 ≠ ∞ := by dsimp [α]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    apply (ENNReal.mul_le_mul_iff_left hp.ne' hf).1
    refine H.trans ?_
    dsimp [P, C, α]
    rw [← ENNReal.ofReal_pow (by positivity) 3, ← ENNReal.ofReal_pow (by positivity) 3]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hleft : 2^8*t^4 * (6*(2^128*t^2*b^4/k^10)*(2^20*δ/(t*b))^3) =
        (6*2^196) * (t^3*b*δ^3/k^10) := by
      field_simp [ht.ne',hb.ne',hk.ne']
    have hright : 2^200*t^3*b/(k^13*a^3) * (k^3*(δ*a)^3) =
        2^200 * (t^3*b*δ^3/k^10) := by
      field_simp [hk.ne',ha.ne']
    rw [hleft,hright]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  let L : Set (XY × ℝ) := B ∩ Prod.fst ⁻¹' G
  let R : Set (XY × ℝ) := B \ Prod.fst ⁻¹' G
  have hL : MeasurableSet L := hB.inter (hG.preimage measurable_fst)
  have hR : MeasurableSet R := hB.diff (hG.preimage measurable_fst)
  have hL' : (μ.prod ν) L ≤ μ G := by
    rw [← mul_one (μ G)]
    exact prod_le_of_sections μ ν hL G 1 (fun x => (measure_mono (subset_univ _)).trans arcMeasure_univ_le)
      (by intro x hx; exact measure_mono_null (t := ∅) (fun w hw => hx hw.2) measure_empty)
  have hR' : (μ.prod ν) R ≤ ENNReal.ofReal (8*k) := by
    refine (prod_le_of_sections μ ν hR univ (ENNReal.ofReal (8*k)) ?_ (by simp)).trans ?_
    · intro x
      by_cases hx : x ∈ G
      · exact (measure_mono_null (t := ∅) (fun w hw => hw.2 hx) measure_empty).le.trans zero_le
      · exact (measure_mono (fun w hw => hw.1)).trans (le_of_lt (lt_of_not_ge hx))
    · simpa only [one_mul] using mul_le_mul_left centreMeasure_univ_le (ENNReal.ofReal (8*k))
  have e : B = R ∪ L := by ext p; simp [R,L]
  calc
    _ ≤ (μ.prod ν) R + (μ.prod ν) L := by change (μ.prod ν) B ≤ _; rw [e]; exact measure_union_le ..
    _ ≤ ENNReal.ofReal (8*k) + ENNReal.ofReal (2^200*t^3*b/(k^13*a^3)) := add_le_add hR' (hL'.trans hGbound)
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

end
end OMA.MO108507

end

/-! Summing the overlap bounds over decreasing scales. -/
section

open Set MeasureTheory
open scoped ENNReal

namespace OMA.MO108507

noncomputable section

def dyad (n : ℕ) : ℝ := (1/2)^n
lemma dyad_pos (n : ℕ) : 0 < dyad n := by unfold dyad; positivity
lemma dyad_le_one (n : ℕ) : dyad n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma dyad_succ (n : ℕ) : dyad (n+1) = dyad n/2 := by unfold dyad; rw [pow_succ]; ring

lemma dist_scale {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ n : ℕ, dyad n / 2 < u ∧ u ≤ dyad n := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hu (by norm_num : (1/2:ℝ) < 1)
  have step (n : ℕ) : dyad n < u → ∃ i : ℕ, dyad i / 2 < u ∧ u ≤ dyad i := by
    induction n with
    | zero => intro H; exact ((show 1 < u from H).not_ge hu').elim
    | succ n ih =>
      intro h
      by_cases h' : u ≤ dyad n
      · exact ⟨n, (dyad_succ n) ▸ h, h'⟩
      · exact ih (lt_of_not_ge h')
  exact step N hN

lemma slope_scale {δ t s : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (hδt : δ ≤ t) (hs : s ≤ 8*t) :
    ∃ n : ℕ, δ ≤ t * (dyad n)^2 ∧ s ≤ 8*t*dyad n ∧
      (t*(dyad n)^2 ≤ 4*δ ∨ 4*t*dyad n ≤ s) := by
  let P (n : ℕ) := δ ≤ t * (dyad n)^2 ∧ s ≤ 8*t*dyad n
  have hP : P 0 := by simpa [P,dyad] using And.intro hδt hs
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ ht) (by norm_num : (1/2:ℝ) < 1)
  have hbad : ¬P N := by
    intro h
    have hN' : t*dyad N < δ := by
      have H := (lt_div_iff₀ ht).mp (show dyad N < δ/t from hN)
      linarith only [H, mul_comm t (dyad N)]
    have hw : (dyad N)^2 ≤ dyad N := by
      nlinarith only [mul_le_mul_of_nonneg_left (dyad_le_one N) (dyad_pos N).le]
    exact (not_lt_of_ge h.1) ((mul_le_mul_of_nonneg_left hw ht.le).trans_lt hN')
  have step (n : ℕ) : ¬P n → ∃ i : ℕ, P i ∧ ¬P (i+1) := by
    induction n with
    | zero => intro h; exact (h hP).elim
    | succ n ih =>
      intro h
      by_cases h' : P n
      · exact ⟨n,h',h⟩
      · exact ih h'
  obtain ⟨n,hn,hnext⟩ := step N hbad
  refine ⟨n,hn.1,hn.2,?_⟩
  unfold P at hnext
  rw [dyad_succ] at hnext
  by_contra! h
  exact hnext ⟨by nlinarith only [h.1],by nlinarith only [h.2]⟩

/-- Removing an incidence set of arbitrarily small measure makes strip multiplicity uniformly bounded. -/
lemma uniform_multiplicity {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ C > 0,
    ∀ {r : XY → ℝ}, Measurable r → (∀ x ∈ centreBox, (arcOf r x).Good) →
    ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∃ B : Set (XY × ℝ), MeasurableSet B ∧
      (centreMeasure.prod arcMeasure) B ≤ ENNReal.ofReal ℓ ∧
      ∀ z ∉ B, z.1 ∈ centreBox → z.2 ∈ arcI →
        centreMeasure {y ∈ centreBox | |(arcOf r z.1).height z.2-(arcOf r y).height z.2| ≤ 2*δ} ≤
        ENNReal.ofReal (C*δ) := by
  let q : ℝ := (1/2 : ℝ)^((1:ℝ)/64)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hq64 : q^64 = 1/2 := by
    dsimp [q]
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  let W (p : ℕ × ℕ) := q^p.1*q^p.2
  have hW (p : ℕ × ℕ) : 0 < W p := by dsimp [W]; positivity
  have hW' (p : ℕ × ℕ) : W p ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ hq.le hq'.le) (by positivity) (pow_le_one₀ hq.le hq'.le)
  have hW64 (p : ℕ × ℕ) : (W p)^64 = dyad p.1*dyad p.2 := by
    dsimp [W,dyad]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm p.1, Nat.mul_comm p.2, pow_mul, pow_mul,hq64]
  let Q : ℝ≥0∞ := (∑' n : ℕ, (ENNReal.ofReal q)^n)^2
  have hQ : Q ≠ ∞ := ENNReal.pow_ne_top ((tsum_geometric_lt_top.mpr
    (by simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).2 hq')).ne)
  have hsum : (∑' p : ℕ × ℕ, ENNReal.ofReal (W p)) = Q := by
    rw [ENNReal.tsum_prod']
    simp only [W, ENNReal.ofReal_mul (pow_nonneg hq.le _), ENNReal.ofReal_pow hq.le,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, Q, pow_two]
  have hscale (c : ℝ) (hc : 0 ≤ c) : (∑' p : ℕ × ℕ, ENNReal.ofReal (c*W p)) =
      ENNReal.ofReal (c*Q.toReal) := by
    simp only [ENNReal.ofReal_mul hc, ENNReal.tsum_mul_left, hsum, ENNReal.ofReal_toReal hQ]
  let η := min 1 (ℓ/(32*(Q.toReal+1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η ≤ 1 := min_le_left ..
  have hηv : 9*η*Q.toReal ≤ ℓ := by
    have H : η ≤ ℓ/(32*(Q.toReal+1)) := min_le_right ..
    have H' := (le_div_iff₀ (by positivity : 0 < 32*(Q.toReal+1))).1 H
    nlinarith only [H',hη, mul_nonneg hη.le (ENNReal.toReal_nonneg (a := Q))]
  let A : ℝ := 1+2^200/η^14
  have hA1 : 1 ≤ A := by
    have := div_nonneg (by norm_num : (0:ℝ)≤2^200) (pow_nonneg hη.le 14)
    dsimp [A]; linarith only [this]
  have hA : 0 < A := by linarith only [hA1]
  have hbound : 2^200/(η^13*A^3) ≤ η := by
    apply (div_le_iff₀ (by positivity : 0 < η^13*A^3)).2
    have HA : 2^200 ≤ η^14*A := by
      dsimp [A]
      have e : η^14*((2:ℝ)^200/η^14) = 2^200 := by field_simp
      rw [mul_add, mul_one, e]
      linarith only [pow_nonneg hη.le 14]
    have HA' : A ≤ A^3 := by
      have h := pow_le_pow_right₀ hA1 (show (1:ℕ) ≤ 3 by decide)
      simpa only [pow_one] using h
    calc
      _ ≤ η^14*A := HA
      _ ≤ η^14*A^3 := mul_le_mul_of_nonneg_left HA' (by positivity)
      _ = _ := by ring
  refine ⟨4+A*Q.toReal,(by positivity),?_⟩
  intro r hr hg δ hδ hδ'
  let bad (p : ℕ × ℕ) : Set (XY × ℝ) :=
    if δ ≤ dyad p.1*(dyad p.2)^2 then
      badMass r δ (dyad p.1) (dyad p.2) (dyad p.1*(dyad p.2)^2 ≤ 4*δ) (A*W p) else ∅
  let B := ⋃ p, bad p
  have hb (p : ℕ × ℕ) : MeasurableSet (bad p) := by
    dsimp [bad]
    split
    · exact measurable_badMass hr ..
    · exact MeasurableSet.empty
  have hM (p : ℕ × ℕ) : (centreMeasure.prod arcMeasure) (bad p) ≤ ENNReal.ofReal (9*η*W p) := by
    dsimp [bad]
    split
    next hδt =>
      apply (badMass_bound hr hg hδ (dyad_pos _) (dyad_pos _) (dyad_le_one _)
        (show 0 < η*W p by have := hW p; positivity)
        (mul_le_one₀ hη' (hW p).le (hW' p)) (show 0 < A*W p by have := hW p; positivity)
        hδt _ id).trans
      apply ENNReal.ofReal_le_ofReal
      have H : (dyad p.1)^3*dyad p.2 ≤ (W p)^17 := by
        calc
          _ ≤ dyad p.1 * dyad p.2 := mul_le_mul_of_nonneg_right
            (pow_le_of_le_one (dyad_pos _).le (dyad_le_one _) (by decide)) (dyad_pos _).le
          _ = (W p)^64 := (hW64 p).symm
          _ ≤ _ := pow_le_pow_of_le_one (hW p).le (hW' p) (by decide)
      exact (by
        have hW₀ := hW p
        have e : 2^200*(dyad p.1)^3*dyad p.2/((η*W p)^13*(A*W p)^3) =
            (2^200/(η^13*A^3))*((dyad p.1)^3*dyad p.2/(W p)^16) := by
          field_simp [hη.ne',hA.ne',hW₀.ne']
        rw [e]
        have h' : (dyad p.1)^3*dyad p.2/(W p)^16 ≤ W p := by
          apply (div_le_iff₀ (by positivity : 0 < (W p)^16)).2
          calc
            _ ≤ (W p)^17 := H
            _ = _ := by ring
        have hHH := mul_le_mul hbound h' (by have := dyad_pos p.1; have := dyad_pos p.2; positivity)
          (show 0 ≤ η by positivity)
        linarith only [hHH])
    next => simp
  refine ⟨B,MeasurableSet.iUnion hb,?_ ,?_⟩
  · calc
      _ ≤ ∑' p, (centreMeasure.prod arcMeasure) (bad p) := measure_iUnion_le _
      _ ≤ ∑' p, ENNReal.ofReal (9*η*W p) := ENNReal.tsum_le_tsum hM
      _ = ENNReal.ofReal (9*η*Q.toReal) := hscale _ (by positivity)
      _ ≤ _ := ENNReal.ofReal_le_ofReal hηv
  · intro z hz hzc hzi
    let Near := Metric.closedBall z.1 δ
    let Far (p : ℕ × ℕ) := if δ ≤ dyad p.1*(dyad p.2)^2 then
      {y | adj r δ (dyad p.1) (dyad p.2) (dyad p.1*(dyad p.2)^2 ≤ 4*δ) z.1 y z.2} else ∅
    have hsub : {y ∈ centreBox | |(arcOf r z.1).height z.2-(arcOf r y).height z.2| ≤ 2*δ} ⊆
        Near ∪ ⋃ p, Far p := by
      intro y hy
      rcases le_or_gt (dist y z.1) δ with hD | hD
      · exact Or.inl hD
      · have ht : dist z.1 y ≤ 1 := by
          have h := dist_triangle z.1 (0:XY) y
          have h₁ : dist z.1 (0:XY) ≤ 1/32 := hzc
          have h₂ : dist y (0:XY) ≤ 1/32 := hy.1
          rw [dist_comm (0:XY) y] at h
          linarith only [h,h₁,h₂]
        rw [dist_comm] at hD
        obtain ⟨i,hi,hi'⟩ := dist_scale (hδ.trans hD) ht
        have hδt : δ ≤ dyad i := hD.le.trans hi'
        have hc : (arcOf r z.1).contact (arcOf r y) δ (dyad i) z.2 := ⟨hzi,hy.2,hi,hi'⟩
        have hgap := (arcOf r z.1).slopeGap_le (hg _ hzc) (hg _ hy.1) (hc.strips hδ.le) hδt hi'
        change |(arcOf r z.1).slopeGap (arcOf r y) z.2| ≤ 8*dyad i at hgap
        obtain ⟨j,hj,hj',hb⟩ := slope_scale hδ (dyad_pos i) hδt hgap
        right
        apply mem_iUnion.mpr
        refine ⟨(i,j),?_⟩
        dsimp [Far]
        rw [if_pos hj]
        exact ⟨hzc,hy.1,hc,hj',hb⟩
    have hfar (p : ℕ × ℕ) : centreMeasure (Far p) ≤ ENNReal.ofReal ((δ*A)*W p) := by
      by_cases hp : δ ≤ dyad p.1*(dyad p.2)^2
      · have H : z ∉ bad p := fun H => hz (mem_iUnion.mpr ⟨p,H⟩)
        dsimp [bad] at H
        rw [if_pos hp] at H
        dsimp [Far]
        rw [if_pos hp]
        rw [mul_assoc]
        exact le_of_not_gt H
      · simp [Far,hp]
    calc
      _ ≤ centreMeasure (Near ∪ ⋃ p, Far p) := measure_mono hsub
      _ ≤ centreMeasure Near + ∑' p, centreMeasure (Far p) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _))
      _ ≤ ENNReal.ofReal (4*δ^2) + ∑' p, ENNReal.ofReal ((δ*A)*W p) :=
        add_le_add (centreMeasure_ball_le _ hδ.le) (ENNReal.tsum_le_tsum hfar)
      _ ≤ ENNReal.ofReal (4*δ) + ENNReal.ofReal ((δ*A)*Q.toReal) := by
        rw [hscale _ (by positivity)]
        exact add_le_add (ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_left hδ' hδ.le])) le_rfl
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end
end OMA.MO108507

end

/-! Localizing the compact set and measuring its incidences with unit arcs. -/
section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace OMA.MO108507

noncomputable section

lemma translate_XY_preserving (d : XY) : MeasurePreserving (fun y : XY => y+d) volume volume := by
  change MeasurePreserving (fun y : XY => y+d) ((volume : Measure ℝ).prod volume) (volume.prod volume)
  exact measurePreserving_add_right _ d

lemma compact_localize {K : Set XY} (hK : IsCompact K) (hp : 0 < volume K) (ha : avoids K) :
    ∃ L : Set XY, IsCompact L ∧ 0 < volume L ∧ avoids L ∧
      L ⊆ Metric.closedBall (0,1) (1/128) := by
  let ρ : ℝ := 1/128
  have hρ : 0 < ρ := by norm_num [ρ]
  have hx : ∃ x : XY, 0 < volume (K ∩ Metric.closedBall x ρ) := by
    by_contra! h
    have hnull (x : XY) : volume (K ∩ Metric.ball x ρ) = 0 := by
      exact nonpos_iff_eq_zero.1 ((measure_mono (inter_subset_inter_right _ Metric.ball_subset_closedBall)).trans (h x))
    have hcov : K ⊆ ⋃ x : XY, Metric.ball x ρ := fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self hρ⟩
    obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun x : XY => Metric.ball x ρ) (fun _ => Metric.isOpen_ball) hcov
    have hsub : K ⊆ ⋃ x : s, K ∩ Metric.ball x ρ := by
      intro x hKx
      obtain ⟨y,hy⟩ := mem_iUnion.1 (hs hKx)
      obtain ⟨hy,hxy⟩ := mem_iUnion.1 hy
      exact mem_iUnion.mpr ⟨⟨y,hy⟩,hKx,hxy⟩
    exact hp.ne' (measure_mono_null hsub (measure_iUnion_null fun x => hnull x))
  obtain ⟨x,hx⟩ := hx
  let B := K ∩ Metric.closedBall x ρ
  let d : XY := x-(0,1)
  let L := (fun y : XY => y+d) ⁻¹' B
  have hB : IsCompact B := hK.inter_right Metric.isClosed_closedBall
  have e : L = (fun y : XY => y-d) '' B := by
    ext y
    constructor
    · intro hy
      exact ⟨y+d,hy,add_sub_cancel_right y d⟩
    · rintro ⟨z,hz,rfl⟩
      change z-d+d ∈ B
      simpa only [sub_add_cancel] using hz
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · rw [e]; exact hB.image (continuous_id.sub continuous_const)
  · change 0 < volume ((fun y : XY => y+d) ⁻¹' B)
    rw [(translate_XY_preserving d).measure_preimage hB.measurableSet.nullMeasurableSet]
    exact hx
  · intro c ε hε
    obtain ⟨r,hr,h⟩ := ha (c+d) ε hε
    refine ⟨r,hr,?_⟩
    intro y hy he
    have hy' : y+d ∈ K := (show y+d ∈ B from hy).1
    apply h (y+d) hy'
    calc
      euclidSq (y+d) (c+d) = euclidSq y c := by simp [euclidSq]
      _ = r^2 := he
  · intro y hy
    have H : dist (y + d) x ≤ ρ := (show y+d ∈ B from hy).2
    have ex : x = (0,1)+d := by simp [d]
    rwa [ex, dist_add_right] at H

def unitHits (K : Set XY) : Set (XY × ℝ) := {z | z.1 ∈ centreBox ∧ z.2 ∈ arcI ∧
  (z.2,(constArc 1 z.1).height z.2) ∈ K}

lemma measurable_unitHits {K : Set XY} (hK : MeasurableSet K) : MeasurableSet (unitHits K) := by
  have hBox : MeasurableSet centreBox := Metric.isClosed_closedBall.measurableSet
  have hI : MeasurableSet arcI := measurableSet_Icc
  exact (hBox.preimage measurable_fst).inter ((hI.preimage measurable_snd).inter
    (hK.preimage (measurable_snd.prodMk (continuous_arc_height_const one_ne_zero).measurable)))

lemma shift_angle_preserving :
    MeasurePreserving (fun p : XY × ℝ => (p.1,p.2+p.1.1)) (volume.prod volume) (volume.prod volume) := by
  have hf : Measurable (fun p : XY × ℝ => (p.1,p.2+p.1.1)) :=
    measurable_fst.prodMk (measurable_snd.add measurable_fst.fst)
  refine ⟨hf,Measure.ext (fun S hS => ?_)⟩
  rw [Measure.map_apply hf hS, Measure.prod_apply (hf hS), Measure.prod_apply hS]
  apply lintegral_congr
  intro x
  exact (measurePreserving_add_right volume x.1).measure_preimage (hS.preimage measurable_prodMk_left).nullMeasurableSet

lemma unitHits_pos {K : Set XY} (hK : MeasurableSet K) (hp : 0 < volume K)
    (hsmall : K ⊆ Metric.closedBall (0,1) (1/128)) :
    0 < (centreMeasure.prod arcMeasure) (unitHits K) := by
  let I : Set ℝ := Icc (-1/128) (1/128)
  let S := unitHits K
  let f : XY × ℝ → XY × ℝ := fun p => (p.1,p.2+p.1.1)
  have hS : MeasurableSet S := measurable_unitHits hK
  have hpre : MeasurableSet (f ⁻¹' S) := shift_angle_preserving.measurable hS
  have hrep : (centreMeasure.prod arcMeasure) S = (volume.prod volume) S := by
    rw [centreMeasure,arcMeasure,Measure.prod_restrict,Measure.restrict_apply hS,inter_eq_left.mpr]
    exact fun z hz => ⟨hz.1,hz.2.1⟩
  change 0 < (centreMeasure.prod arcMeasure) S
  rw [hrep,← shift_angle_preserving.measure_preimage hS.nullMeasurableSet,Measure.prod_apply_symm hpre]
  have hI : MeasurableSet I := measurableSet_Icc
  have hpos : 0 < volume K * (volume I) := by
    apply ENNReal.mul_pos hp.ne'
    dsimp [I]
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.2 (by norm_num : (0:ℝ) < 1/128-(-1/128))).ne'
  refine hpos.trans_le ?_
  rw [← lintegral_indicator_const hI]
  apply lintegral_mono
  intro v
  classical
  by_cases hv : v ∈ I
  · rw [indicator_of_mem hv]
    let e : XY := (v,up v)
    have H : (fun x : XY => x+e) ⁻¹' K ⊆ (fun x : XY => (x,v)) ⁻¹' (f ⁻¹' S) := by
      intro x hx
      have hxe : x+e ∈ K := hx
      have hc := hsmall hxe
      change dist (x+e) (0,1) ≤ 1/128 at hc
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq,max_le_iff] at hc
      have hv' : |v| ≤ 1/128 := abs_le.mpr ⟨by linarith [hv.1],hv.2⟩
      have hU : |up v-1| ≤ 1/128 := by
        have ht := abs_up_sub_le (hv'.trans (by norm_num)) (by norm_num : |(0:ℝ)| ≤ 1/2)
        have ho : up 0 = 1 := by norm_num [up]
        rw [ho,sub_zero] at ht
        exact ht.trans hv'
      have hc₁ : |x.1+v| ≤ 1/128 := by simpa [e] using hc.1
      have hc₂ : |x.2+up v-1| ≤ 1/128 := hc.2
      have hX : x ∈ centreBox := by
        apply centreBox_coords.2
        constructor
        · have he : x.1=(x.1+v)-v := by ring
          nth_rw 1 [he]
          linarith only [abs_sub (x.1+v) v, hc₁, hv']
        · have he : x.2=(x.2+up v-1)-(up v-1) := by ring
          nth_rw 1 [he]
          linarith only [abs_sub (x.2+up v-1) (up v-1), hc₂, hU]
      have hW : v+x.1 ∈ arcI := by
        have H := abs_le.1 hc₁
        change (-1 / 4 : ℝ) ≤ v+x.1 ∧ v+x.1 ≤ 1/4
        exact ⟨by linarith only [H.1], by linarith only [H.2]⟩
      have htar : (v+x.1,(constArc 1 x).height (v+x.1)) = x+e := by
        ext <;> simp [constArc, Arc.height, Arc.u, e, add_comm v x.1, add_sub_cancel_left]
      exact ⟨hX,hW,htar.symm ▸ hxe⟩
    exact ((translate_XY_preserving e).measure_preimage hK.nullMeasurableSet).symm.le.trans (measure_mono H)
  · rw [indicator_of_notMem hv]
    exact zero_le

end
end OMA.MO108507

end

/-! Comparing the mass of avoiding strips with the area of a shrinking shell. -/
section

open Set MeasureTheory Filter
open OMA.S_mo_108507 (Plane)
open scoped ENNReal Topology

namespace OMA.MO108507

noncomputable section

lemma strips_area_bound {r : XY → ℝ} (hr : Measurable r) {δ C : ℝ} (_hδ : 0 < δ)
    {G : Set (XY × ℝ)} (hG : MeasurableSet G) (hGc : ∀ x ∈ G, x.1 ∈ centreBox)
    (hGb : ∀ z ∈ G,
      centreMeasure {y ∈ centreBox | |(arcOf r z.1).height z.2-(arcOf r y).height z.2| ≤ 2*δ} ≤
        ENNReal.ofReal (C*δ))
    {E : Set XY} (hE : ∀ z ∈ G, ∀ w : ℝ, |w-(arcOf r z.1).height z.2| ≤ δ → (z.2,w) ∈ E) :
    (centreMeasure.prod arcMeasure) G * ENNReal.ofReal (2*δ) ≤ volume E * ENNReal.ofReal (C*δ) := by
  let μ := centreMeasure
  let ν := arcMeasure
  let τ : Measure ℝ := volume
  let F : Set ((XY × ℝ) × ℝ) := {p | p.1 ∈ G ∧ |p.2-(arcOf r p.1.1).height p.1.2| ≤ δ}
  let F' : Set (XY × XY) := {p | (p.2,p.1.1) ∈ G ∧ |p.1.2-(arcOf r p.2).height p.1.1| ≤ δ}
  have hF : MeasurableSet F := (hG.preimage measurable_fst).inter
    (measurableSet_le (measurable_real_abs (measurable_snd.sub
      (measurable_arc_height measurable_fst.fst (hr.comp measurable_fst.fst) measurable_fst.snd))) measurable_const)
  let e : ((XY × ℝ) × ℝ) ≃ᵐ (XY × XY) := MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e ((μ.prod ν).prod τ) ((ν.prod τ).prod μ) :=
    Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc μ ν τ)
  have hF' : MeasurableSet F' := hF.preimage e.symm.measurable
  have hs : ((μ.prod ν).prod τ) F = ((ν.prod τ).prod μ) F' := he.measure_preimage hF'.nullMeasurableSet
  have hlow : (μ.prod ν) G * ENNReal.ofReal (2*δ) ≤ ((μ.prod ν).prod τ) F := by
    apply le_prod_of_sections (μ.prod ν) τ hF hG
    intro z hz
    let a := (arcOf r z.1).height z.2
    have e₀ : Prod.mk z ⁻¹' F = Icc (a-δ) (a+δ) := by
      ext w
      change (z ∈ G ∧ |w-a| ≤ δ) ↔ a-δ ≤ w ∧ w ≤ a+δ
      rw [abs_le, and_iff_right hz]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
    rw [e₀,show τ = volume from rfl,Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    ring_nf; rfl
  have hup : ((ν.prod τ).prod μ) F' ≤ (ν.prod τ) E * ENNReal.ofReal (C*δ) := by
    apply prod_le_of_sections (ν.prod τ) μ hF' E _
    · intro p
      let B := Prod.mk p ⁻¹' F'
      rcases B.eq_empty_or_nonempty with h | ⟨x,hx⟩
      · change μ B ≤ _
        rw [h,measure_empty]; exact zero_le
      have Hx : (x,p.1) ∈ G ∧ |p.2-(arcOf r x).height p.1| ≤ δ := hx
      refine (measure_mono ?_).trans (hGb (x,p.1) Hx.1)
      intro y hy
      have Hy : (y,p.1) ∈ G ∧ |p.2-(arcOf r y).height p.1| ≤ δ := hy
      refine ⟨hGc (y,p.1) Hy.1,?_⟩
      have hd := abs_sub (p.2-(arcOf r y).height p.1) (p.2-(arcOf r x).height p.1)
      rw [show p.2-(arcOf r y).height p.1-(p.2-(arcOf r x).height p.1) =
        (arcOf r x).height p.1-(arcOf r y).height p.1 by ring] at hd
      linarith only [hd,Hx.2,Hy.2]
    · intro p hp
      apply measure_mono_null (t := ∅) _ measure_empty
      intro x hx
      have Hx : (x,p.1) ∈ G ∧ |p.2-(arcOf r x).height p.1| ≤ δ := hx
      exact hp (hE (x,p.1) Hx.1 p.2 Hx.2)
  have hvol : (ν.prod τ) E ≤ volume E := by
    change ((volume.restrict arcI).prod (volume : Measure ℝ)) E ≤ _
    rw [show (volume.restrict arcI).prod (volume : Measure ℝ) =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (arcI ×ˢ univ) by
        rw [← Measure.prod_restrict, Measure.restrict_univ]]
    exact Measure.restrict_le_self _
  exact hlow.trans (hs ▸ hup.trans (mul_le_mul_left hvol _))

lemma no_positive_compact_avoids {K : Set XY} (hK : IsCompact K) (hp : 0 < volume K) (ha : avoids K) : False := by
  obtain ⟨K,hK,hp,ha,hsmall⟩ := compact_localize hK hp ha
  let μ := centreMeasure.prod arcMeasure
  let H := unitHits K
  let L := (μ H).toReal
  have hH : MeasurableSet H := measurable_unitHits hK.measurableSet
  have hL : 0 < L := ENNReal.toReal_pos (unitHits_pos hK.measurableSet hp hsmall).ne' (measure_ne_top _ _)
  have hLe : ENNReal.ofReal L = μ H := ENNReal.ofReal_toReal (measure_ne_top _ _)
  obtain ⟨C,hC,hCprop⟩ := uniform_multiplicity (show 0 < L/2 by positivity)
  have hlim : Tendsto (fun ε : ℝ => volume (Metric.cthickening (3*ε) K)) (𝓝 0) (𝓝 (volume K)) := by
    have hc : Continuous (fun ε : ℝ => 3*ε) := continuous_const.mul continuous_id
    have h := hc.continuousAt (x := (0:ℝ))
    have h' : Tendsto (fun ε : ℝ => 3*ε) (𝓝 0) (𝓝 0) := by simpa [ContinuousAt] using h
    exact (tendsto_measure_cthickening_of_isCompact hK).comp h'
  have hz : 0 < ENNReal.ofReal (L/C) := ENNReal.ofReal_pos.2 (div_pos hL hC)
  have hev := hlim.eventually_lt_const (ENNReal.lt_add_right hK.measure_lt_top.ne hz.ne')
  obtain ⟨ρ,hρ,hρsub⟩ := Metric.mem_nhds_iff.1 hev
  let ε : ℝ := min (ρ/2) (1/4)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε' : ε ≤ 1/4 := min_le_right ..
  have hvol : volume (Metric.cthickening (3*ε) K) < volume K + ENNReal.ofReal (L/C) := by
    apply hρsub
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hε]
    exact (min_le_left ..).trans_lt (half_lt_self hρ)
  obtain ⟨r,hr,δ,hδ,hδε,hs⟩ := exists_avoiding_strips hK ha hε hε'
  have hg (x : XY) (hx : x ∈ centreBox) : (arcOf r x).Good :=
    arcOf_good hx (by linarith only [(hs x hx).1.1,hε']) (by linarith only [(hs x hx).1.2])
  obtain ⟨B,hB,hBm,hBprop⟩ := hCprop hr hg hδ (by linarith only [hδε,hε'])
  let G := H \ B
  let E := Metric.cthickening (3*ε) K \ K
  have hG : MeasurableSet G := hH.diff hB
  have hGm : ENNReal.ofReal (L/2) ≤ μ G := by
    have hAB : μ H ≤ μ G + μ B := (measure_mono (subset_sdiff_union H B)).trans (measure_union_le _ _)
    have he : ENNReal.ofReal (L/2)+ENNReal.ofReal (L/2) = μ H := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),show L/2+L/2=L by ring,hLe]
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (he.le.trans (hAB.trans (add_le_add le_rfl hBm)))
  have Harea := strips_area_bound hr hδ hG (fun z hz => hz.1.1)
    (fun z hz => hBprop z hz.2 hz.1.1 hz.1.2.1) (E := E) ?_
  · have hf : ENNReal.ofReal (C*δ) ≠ 0 := (ENNReal.ofReal_pos.2 (mul_pos hC hδ)).ne'
    have hE : ENNReal.ofReal (L/C) ≤ volume E := by
      apply (ENNReal.mul_le_mul_iff_left hf ENNReal.ofReal_ne_top).1
      refine le_trans ?_ (le_trans (mul_le_mul_left hGm _) Harea)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hcancel : (L/C)*(C*δ) = (L/2)*(2*δ) := by
        field_simp [hC.ne']
      exact hcancel.le
    have hev : volume K + volume E = volume (Metric.cthickening (3*ε) K) := by
      have he := measure_inter_add_sdiff (Metric.cthickening (3*ε) K) hK.measurableSet (μ := volume)
      rw [inter_eq_right.mpr (Metric.self_subset_cthickening K)] at he
      exact he
    exact (not_lt_of_ge (hev ▸ add_le_add le_rfl hE)) hvol
  · intro z hz w hw
    have hzc : z.1 ∈ centreBox := hz.1.1
    have hzw : z.2 ∈ arcI := hz.1.2.1
    have hyK : (z.2,(constArc 1 z.1).height z.2) ∈ K := hz.1.2.2
    have hΔ := Arc.height_radius_diff hzc (hs _ hzc).1 hε' hzw
    change |(arcOf r z.1).height z.2 - (constArc 1 z.1).height z.2| ≤ 2*ε at hΔ
    have hd : dist (z.2,w) (z.2,(constArc 1 z.1).height z.2) ≤ 3*ε := by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,max_le_iff]
      constructor
      · positivity
      · have H := abs_add_le (w-(arcOf r z.1).height z.2)
          ((arcOf r z.1).height z.2-(constArc 1 z.1).height z.2)
        rw [show w-(arcOf r z.1).height z.2+((arcOf r z.1).height z.2-(constArc 1 z.1).height z.2)=
          w-(constArc 1 z.1).height z.2 by ring] at H
        linarith only [H,hw,hΔ,hδε]
    refine ⟨Metric.mem_cthickening_of_dist_le _ _ _ K hyK hd,?_⟩
    exact Set.disjoint_left.1 (hs _ hzc).2 (show (z.2,w) ∈ (arcOf r z.1).strip δ from ⟨hzw,hw⟩)

end
end OMA.MO108507

open Set MeasureTheory OMA.MO108507

theorem OMA.solution : type_of% @OMA.S_mo_108507.main := by
  intro S hS havo
  by_contra! hn
  obtain ⟨A,hA,hAm,hAeq⟩ := hS.exists_measurable_subset_ae_eq
  have hp : 0 < volume A := by rw [measure_congr hAeq]; exact pos_iff_ne_zero.2 hn
  obtain ⟨K,hKA,hK,hKp⟩ := hAm.exists_lt_isCompact (μ := volume) hp
  let K' := cart '' K
  have hKc : IsCompact K' := hK.image (by
    change Continuous (fun p : Plane => (p.ofLp 0,p.ofLp 1))
    have h : Continuous (fun p : Plane => p.ofLp) := PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)
    exact ((continuous_apply 0).comp h).prodMk ((continuous_apply 1).comp h))
  have hc : MeasurableSet K' := cart.measurableSet_image.mpr hK.measurableSet
  have hep : 0 < volume K' := by
    rw [← cart_preserving.measure_preimage hc.nullMeasurableSet, MeasurableEquiv.preimage_image]
    exact hKp
  apply no_positive_compact_avoids hKc hep
  intro x ε hε
  obtain ⟨r,hr,hr',hsp⟩ := havo (cart.symm x) ε hε
  refine ⟨r,hr',?_⟩
  rintro _ ⟨y,hy,rfl⟩ he
  have H := cart_dist_sq y (cart.symm x)
  rw [MeasurableEquiv.apply_symm_apply,he] at H
  have hdist : dist y (cart.symm x) = r := by
    have ha := (sq_eq_sq_iff_abs_eq_abs _ _).mp H
    simpa only [abs_of_nonneg dist_nonneg, abs_of_pos hr] using ha
  exact hA (hKA hy) (hsp (Metric.mem_sphere.mpr hdist))

end
