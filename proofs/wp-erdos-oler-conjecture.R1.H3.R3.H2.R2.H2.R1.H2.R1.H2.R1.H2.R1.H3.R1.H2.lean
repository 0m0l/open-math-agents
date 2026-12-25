import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/- Extracted from drdedge/erdos-oler-lean (Claude Code, claude-opus-5-6).
Gluing adapted by Codex (gpt-6) and Claude Code (claude-opus-5-6) for the 7–7–4 case. -/
/-!
# Erdős–Oler, one circle fewer: a point of degree 8 and two of degree 5 form a fan

This corresponds to Sections 2.3, 3 to 6 and 9 of
G. Wang, J. Yue, X. Zeng, A proof of the Erdős–Oler conjecture, arXiv:2612.21789v1 (14 December 2026);
the arguments of Sections 5 and 6 are replaced by
combinatorial ones.
Version 2 withdraws the paper; its authors write that they found a Japanese computer-assisted proof posted on GitHub on
December 1, 2026, and are therefore withdrawing that version. No new result is claimed; this is a formalization,
prepared with AI assistance.

The basic plane geometry and the definition of a triangulation of a finite point set, with its shoelace formula, are
adapted from the merged proof of wp-erdos-oler-conjecture.R1.H1 in this repository:
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/269695
-- This file is generated from many modules; comments and unused declarations are removed.

/- One edge forces the fan. The surface glued from unit triangles closes up, so the point of degree
eight has both points of degree five as neighbours once it has one, and the two edges are four steps
apart; the triangles on one side of them lie in the disk. No length or angle estimate is used.
Classification adapted from drdedge/erdos-oler-lean; the finite form by Claude Code. -/
namespace ErdosOler.Close1
end ErdosOler.Close1
namespace ErdosOler.Close1B
end ErdosOler.Close1B
namespace ErdosOler.Close2
end ErdosOler.Close2
namespace ErdosOler.Close3
end ErdosOler.Close3
namespace ErdosOler.Disk
end ErdosOler.Disk
namespace ErdosOler.Foundations.F1
end ErdosOler.Foundations.F1
namespace ErdosOler.Foundations.F3
end ErdosOler.Foundations.F3
namespace ErdosOler.GlueA
end ErdosOler.GlueA
namespace ErdosOler.GlueB
end ErdosOler.GlueB
namespace ErdosOler.GlueD
end ErdosOler.GlueD
namespace ErdosOler.Integration
end ErdosOler.Integration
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
namespace ErdosOler.M5
end ErdosOler.M5
namespace ErdosOler.M6
end ErdosOler.M6
namespace ErdosOler.M6Struct
end ErdosOler.M6Struct
namespace ErdosOler.M7
end ErdosOler.M7
namespace ErdosOler.Metric
end ErdosOler.Metric
namespace ErdosOler.Structure
end ErdosOler.Structure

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
noncomputable def cosAngle (A B C : P2) : ℝ := dot2 (A - C) (B - C) / (dist A C * dist B C)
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
end ErdosOler.M2
end
section
namespace ErdosOler.M2
open scoped BigOperators Interval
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
def head (d : D) : V := T.tail (T.rev d)
def vrot : Equiv.Perm D := T.fnext.symm.trans T.rev
@[simp] lemma vrot_apply (d : D) : T.vrot d = T.rev (T.fnext.symm d) := rfl
@[simp] lemma fnext_symm_eq (d : D) : T.fnext.symm d = T.fnext (T.fnext d) := by
  apply T.fnext.injective
  simp [T.fnext_cube]
lemma fnext_sq_ne (d : D) : T.fnext (T.fnext d) ≠ d := by
  intro h
  have := congrArg T.fnext h
  rw [T.fnext_cube] at this
  exact T.fnext_ne d this.symm
@[simp] lemma tail_vrot (d : D) : T.tail (T.vrot d) = T.tail d := by
  have h := T.tail_fnext (T.fnext.symm d)
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm
@[simp] lemma tail_vrot_iterate (n : ℕ) (d : D) :
    T.tail ((T.vrot ^[n]) d) = T.tail d := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', T.tail_vrot, ih]
@[simp] lemma head_rev (d : D) : T.head (T.rev d) = T.tail d := by
  simp [head, T.rev_rev]
@[simp] lemma tail_fnext_eq_head (d : D) : T.tail (T.fnext d) = T.head d :=
  T.tail_fnext d
@[simp] lemma head_fnext_sq (d : D) : T.head (T.fnext (T.fnext d)) = T.tail d := by
  rw [← T.tail_fnext_eq_head, T.fnext_cube]
noncomputable def dartFiber (v : V) : Finset D :=
  (T.fiber_finite v).toFinset
@[simp] lemma mem_dartFiber {v : V} {d : D} : d ∈ T.dartFiber v ↔ T.tail d = v := by
  simp [dartFiber]
noncomputable def deg (v : V) : ℕ := (T.dartFiber v).card
lemma deg_pos (v : V) : 0 < T.deg v := by
  rcases T.nonempty_fiber v with ⟨d, hd⟩
  exact Finset.card_pos.mpr ⟨d, (T.mem_dartFiber).mpr hd⟩
noncomputable def defect (v : V) : ℤ := (T.deg v : ℤ) - 6
def Adj (u v : V) : Prop := ∃ d : D, T.tail d = u ∧ T.head d = v
lemma adj_symm {u v : V} (h : T.Adj u v) : T.Adj v u := by
  rcases h with ⟨d, h1, h2⟩
  exact ⟨T.rev d, h2, by simp [h1]⟩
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
end ErdosOler.M4
end
section
namespace ErdosOler.M2
open scoped BigOperators
open ErdosOler.M4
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
lemma gluedRev_ne (x : P.GluedD) : P.gluedRev x ≠ x := by
  cases x with
  | inl d =>
    change P.gluedRevFun (Sum.inl d) ≠ Sum.inl d
    dsimp [gluedRevFun]
    split_ifs with h
    · exact not_false
    · intro heq
      have := Sum.inl.inj heq
      exact P.intRev_ne ⟨d, h⟩ (Subtype.ext this)
  | inr p =>
    change P.gluedRevFun (Sum.inr p) ≠ Sum.inr p
    dsimp [gluedRevFun]
    split_ifs with h
    · exact not_false
    · intro heq
      have := congrArg Subtype.val (Sum.inr.inj heq)
      exact stdLattice.rev_ne p.1 this
lemma gluedTail_fnext (x : P.GluedD) : P.gluedTail (P.gluedFnext x) = P.gluedTail (P.gluedRev x) := by
  cases x with
  | inl d =>
    change P.embedV (P.tail (P.fnext d)) = P.gluedTail (P.gluedRevFun (Sum.inl d))
    dsimp [gluedRevFun]
    split_ifs with h
    · dsimp [gluedTail, embedV]
      have hh := P.seam_head ⟨d, h⟩
      split
      · rename_i hnone; rw [hh] at hnone; cases hnone
      · rename_i z hsome; rw [hh] at hsome
        exact congrArg Sum.inr (Subtype.ext (Option.some.inj hsome).symm)
    · dsimp [gluedTail]
      exact congrArg P.embedV (P.tail_fnext_int ⟨d, h⟩)
  | inr p =>
    change Sum.inr ⟨(stdFnext p.1).1, _⟩ = P.gluedTail (P.gluedRevFun (Sum.inr p))
    dsimp [gluedRevFun]
    split_ifs with h
    · dsimp [gluedTail, embedV]
      set q : { p // p ∈ P.patchDarts ∧ stdRev p ∉ P.patchDarts } :=
        ⟨stdRev p.1, h, by simpa [stdRev_rev] using p.2⟩
      have ht := P.seam_tail (P.seamEquiv.symm q)
      rw [Equiv.apply_symm_apply] at ht
      split
      · rename_i hnone; rw [ht] at hnone; cases hnone
      · rename_i z hsome
        rw [ht] at hsome
        have hz : z = (stdRev p.1).1 := (Option.some.inj hsome).symm
        apply congrArg Sum.inr; apply Subtype.ext
        exact hz.symm
    · apply congrArg Sum.inr; apply Subtype.ext; rfl
lemma gluedFiber_finite (v : P.GluedV) : { x : P.GluedD | P.gluedTail x = v }.Finite := by
  have h1 : (Set.range (Sum.inl : D_phys → P.GluedD)).Finite := Set.finite_range _
  cases v with
  | inl vi =>
    refine h1.subset ?_
    intro x hx
    cases x with
    | inl d => exact ⟨d, rfl⟩
    | inr p => simp [gluedTail] at hx
  | inr z =>
    have hstd_sub : { p : { p : Eisenstein × ZMod 6 // p ∉ P.patchDarts } | p.1.1 = z.1 }.Finite :=
      (stdLattice.fiber_finite z.1).preimage (fun _ _ _ _ h => Subtype.ext h)
    have h2 : (Sum.inr '' { p : { p : Eisenstein × ZMod 6 // p ∉ P.patchDarts } | p.1.1 = z.1 } :
        Set P.GluedD).Finite := hstd_sub.image Sum.inr
    refine (h1.union h2).subset ?_
    intro x hx
    cases x with
    | inl d => exact Or.inl ⟨d, rfl⟩
    | inr p => exact Or.inr ⟨p, congrArg Subtype.val (Sum.inr.inj hx), rfl⟩
def gluedTriangulation
    (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
      ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂) :
    DartTriangulation P.GluedV P.GluedD where
  tail := P.gluedTail
  rev := P.gluedRev
  fnext := P.gluedFnext
  rev_rev := P.gluedRevFun_invol
  rev_ne := P.gluedRev_ne
  fnext_cube x := by
    cases x with
    | inl d => exact congrArg Sum.inl (P.fnext_cube d)
    | inr p => apply congrArg Sum.inr; apply Subtype.ext; exact stdLattice.fnext_cube p.1
  fnext_ne x := by
    cases x with
    | inl d => intro h; exact P.fnext_ne d (Sum.inl.inj h)
    | inr p => intro h; exact stdLattice.fnext_ne p.1 (congrArg Subtype.val (Sum.inr.inj h))
  tail_fnext := P.gluedTail_fnext
  fiber_finite := P.gluedFiber_finite
  vrot_transitive := hvrot
  nonempty_fiber v := by
    cases v with
    | inl vi =>
      rcases P.nonempty_int_fiber vi.1 vi.2 with ⟨d, hd⟩
      refine ⟨Sum.inl d, ?_⟩
      change P.embedV (P.tail d) = Sum.inl vi
      rw [hd]; dsimp [embedV]
      split
      · rename_i h; apply congrArg Sum.inl; exact Subtype.ext rfl
      · rename_i z h; rw [vi.2] at h; cases h
    | inr z =>
      rcases z.2 with ⟨dir, hdir⟩
      exact ⟨Sum.inr ⟨(z.1, dir), hdir⟩, rfl⟩
end PhysicalDisk
end ErdosOler.M2
end
section
namespace ErdosOler.M1
open Real Set Finset
noncomputable def degToRad (t : ℝ) : ℝ := t * Real.pi / 180
noncomputable def radToDeg (x : ℝ) : ℝ := x * 180 / Real.pi
end ErdosOler.M1
end
section
namespace ErdosOler.Close1B
open ErdosOler.M1 ErdosOler.M2
noncomputable def angleDeg (A B C : P2) : ℝ :=
  radToDeg (Real.arccos (cosAngle A B C))
end ErdosOler.Close1B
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
lemma dartFnext_cube (F : Finset (Tri n)) (d : FaceDart F) :
    dartFnext F (dartFnext F (dartFnext F d)) = d := by
  rcases d with ⟨t, i⟩
  dsimp [dartFnext]
  fin_cases i <;> rfl
lemma dartFnext_ne (F : Finset (Tri n)) (d : FaceDart F) :
    dartFnext F d ≠ d := by
  rcases d with ⟨t, i⟩
  intro h
  have hi : i + 1 = i := congrArg Prod.snd h
  fin_cases i <;> cases hi
lemma dartTail_fnext {F : Finset (Tri n)} (d : FaceDart F) :
    dartTail (dartFnext F d) = dartHead d := by
  rcases d with ⟨⟨⟨a, b, c⟩, ht⟩, i⟩
  fin_cases i <;> rfl
lemma dartEdge_mem_triEdges {F : Finset (Tri n)} (d : FaceDart F) :
    dartEdge d ∈ triEdges d.1.1 := by
  rcases d with ⟨⟨⟨a, b, c⟩, ht⟩, i⟩
  fin_cases i <;> simp [dartEdge, dartTail, dartHead, triEdges]
lemma dartTail_ne_head {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F) (d : FaceDart F) :
    dartTail d ≠ dartHead d := by
  have hpos := hV.orient d.1.1 d.1.2
  rcases tri_distinct_of_det2_pos hpos with ⟨hab, hbc, hac⟩
  rcases d with ⟨⟨⟨a, b, c⟩, ht⟩, i⟩
  fin_cases i
  · exact hab
  · exact hbc
  · exact hac.symm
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
lemma exists_unique_bdy_dart {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F) {e : Fin n × Fin n} (he : e ∈ B) :
    ∃! d : FaceDart F, dartEdge d = e := by
  have hc := (hV.edge_bdry e he).1
  rcases Finset.card_eq_one.mp hc with ⟨t, ht_eq⟩
  have ht_mem : t ∈ F.filter (fun t => e ∈ triEdges t) := ht_eq ▸ Finset.mem_singleton_self t
  rcases Finset.mem_filter.mp ht_mem with ⟨htF, he_t⟩
  rcases exists_dart_of_mem_triEdges htF he_t with ⟨d, _, hd⟩
  exact ⟨d, hd, fun d' hd' => dartEdge_injective hV (hd'.trans hd.symm)⟩
lemma exists_unique_int_twin {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F) (d : FaceDart F) (hnotB : dartEdge d ∉ B) :
    ∃! d' : FaceDart F, dartEdge d' = (dartHead d, dartTail d) ∧ dartEdge d' ∉ B := by
  have hrev_notB : (dartHead d, dartTail d) ∉ B := by
    intro hrevB
    have h0 := (hV.edge_bdry (dartHead d, dartTail d) hrevB).2
    have hmem : d.1.1 ∈ F.filter (fun t => (dartTail d, dartHead d) ∈ triEdges t) :=
      Finset.mem_filter.mpr ⟨d.1.2, dartEdge_mem_triEdges d⟩
    have hpos : 0 < (F.filter (fun t => (dartTail d, dartHead d) ∈ triEdges t)).card :=
      Finset.card_pos.mpr ⟨d.1.1, hmem⟩
    dsimp [Prod.swap] at h0
    omega
  have hc1 : (F.filter (fun t => dartEdge d ∈ triEdges t)).card = 1 :=
    le_antisymm (hV.edge_le_one _)
      (Finset.card_pos.mpr ⟨d.1.1, Finset.mem_filter.mpr ⟨d.1.2, dartEdge_mem_triEdges d⟩⟩)
  have hc2 : (F.filter (fun t => (dartHead d, dartTail d) ∈ triEdges t)).card = 1 := by
    have hint := hV.edge_int (dartEdge d) hnotB hrev_notB
    dsimp [Prod.swap, dartEdge] at hint hc1
    exact hint.symm.trans hc1
  rcases Finset.card_eq_one.mp hc2 with ⟨t', ht'_eq⟩
  have ht'_mem : t' ∈ F.filter (fun t => (dartHead d, dartTail d) ∈ triEdges t) :=
    ht'_eq ▸ Finset.mem_singleton_self t'
  rcases Finset.mem_filter.mp ht'_mem with ⟨ht'F, he'_t'⟩
  rcases exists_dart_of_mem_triEdges ht'F he'_t' with ⟨d', _, hd'⟩
  refine ⟨d', ⟨hd', hd'.symm ▸ hrev_notB⟩, ?_⟩
  intro d'' ⟨hd'', _⟩
  exact dartEdge_injective hV (hd''.trans hd'.symm)
noncomputable def triIntRevFun {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F) (d : { d : FaceDart F // dartEdge d ∉ B }) :
    { d : FaceDart F // dartEdge d ∉ B } :=
  ⟨Classical.choose (exists_unique_int_twin hV d.1 d.2),
    (Classical.choose_spec (exists_unique_int_twin hV d.1 d.2)).1.2⟩
lemma triIntRevFun_edge {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F) (d : { d : FaceDart F // dartEdge d ∉ B }) :
    dartEdge (triIntRevFun hV d).1 = (dartHead d.1, dartTail d.1) :=
  (Classical.choose_spec (exists_unique_int_twin hV d.1 d.2)).1.1
lemma triIntRevFun_invol {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F) (d : { d : FaceDart F // dartEdge d ∉ B }) :
    triIntRevFun hV (triIntRevFun hV d) = d := by
  apply Subtype.ext
  apply dartEdge_injective hV
  have h1 := triIntRevFun_edge hV (triIntRevFun hV d)
  have h2 := triIntRevFun_edge hV d
  have ht : dartTail (triIntRevFun hV d).1 = dartHead d.1 := congrArg Prod.fst h2
  have hh : dartHead (triIntRevFun hV d).1 = dartTail d.1 := congrArg Prod.snd h2
  rw [h1, ht, hh]; rfl
lemma triIntRevFun_ne {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F) (d : { d : FaceDart F // dartEdge d ∉ B }) :
    triIntRevFun hV d ≠ d := by
  intro h
  have h1 := triIntRevFun_edge hV d
  rw [congrArg Subtype.val h] at h1
  exact dartTail_ne_head hV d.1 (congrArg Prod.fst h1)
noncomputable def bdyDartEquivB {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F) :
    { d : FaceDart F // dartEdge d ∈ B } ≃ { e : Fin n × Fin n // e ∈ B } where
  toFun d := ⟨dartEdge d.1, d.2⟩
  invFun e := ⟨Classical.choose (exists_unique_bdy_dart hV e.2),
    (Classical.choose_spec (exists_unique_bdy_dart hV e.2)).1.symm ▸ e.2⟩
  left_inv d := by
    apply Subtype.ext
    exact dartEdge_injective hV (Classical.choose_spec (exists_unique_bdy_dart hV d.2)).1
  right_inv e := by
    apply Subtype.ext
    exact (Classical.choose_spec (exists_unique_bdy_dart hV e.2)).1
noncomputable def triPhysicalDisk {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F)
    (patchDarts : Finset (Eisenstein × ZMod 6))
    (patch_fnext : ∀ p ∈ patchDarts, stdFnext p ∈ patchDarts)
    (threshold : ℕ)
    (patch_sub : ∀ R ≥ threshold, patchDarts ⊆ stdTriangleDarts R)
    (patch_disj : ∀ R ≥ threshold, ∀ p ∈ stdTriangleBoundary R,
      p ∉ patchDarts ∧ stdRev p ∉ patchDarts)
    (hdeficit : 3 * F.card + 6 = patchDarts.card)
    (bdySeam : { e : Fin n × Fin n // e ∈ B } ≃
      { p : Eisenstein × ZMod 6 // p ∈ patchDarts ∧ stdRev p ∉ patchDarts })
    (vMap : Fin n → Option Eisenstein)
    (hseam_tail : ∀ e : { e : Fin n × Fin n // e ∈ B }, vMap e.1.1 = some (bdySeam e).1.1)
    (hseam_head : ∀ e : { e : Fin n × Fin n // e ∈ B },
      vMap e.1.2 = some (stdRev (bdySeam e).1).1)
    (hvMap_ext : ∀ v : Fin n, ∀ z : Eisenstein, vMap v = some z →
      ∃ dir : ZMod 6, (z, dir) ∉ patchDarts)
    (hnonempty_int : ∀ v : Fin n, vMap v = none → ∃ d : FaceDart F, dartTail d = v) :
    PhysicalDisk (Fin n) (FaceDart F) where
  patchDarts := patchDarts
  patch_fnext := patch_fnext
  threshold := threshold
  patch_sub_stdTriangle := patch_sub
  patch_disj_bdy := patch_disj
  dart_deficit := by
    have hcard : Fintype.card (FaceDart F) = 3 * F.card := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
    omega
  tail := dartTail
  fnext := dartFnext F
  fnext_cube := dartFnext_cube F
  fnext_ne := dartFnext_ne F
  isBdy d := dartEdge d ∈ B
  decIsBdy := fun d => inferInstanceAs (Decidable (dartEdge d ∈ B))
  intRev :=
    { toFun := triIntRevFun hV
      invFun := triIntRevFun hV
      left_inv := triIntRevFun_invol hV
      right_inv := triIntRevFun_invol hV }
  intRev_invol := triIntRevFun_invol hV
  intRev_ne := triIntRevFun_ne hV
  tail_fnext_int d := by
    rw [dartTail_fnext]
    exact (congrArg Prod.fst (triIntRevFun_edge hV d)).symm
  seamEquiv := (bdyDartEquivB hV).trans bdySeam
  vMap := vMap
  seam_tail d := hseam_tail (bdyDartEquivB hV d)
  seam_head d := by
    rw [dartTail_fnext]
    exact hseam_head (bdyDartEquivB hV d)
  vMap_ext := hvMap_ext
  nonempty_int_fiber := hnonempty_int
end ErdosOler.Close1
end
section
namespace ErdosOler.Close1
open scoped BigOperators
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M3 ErdosOler.M3.PlaneMap ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1B
instance (m : ℕ) : DecidableEq (Tri m) :=
  inferInstanceAs (DecidableEq (Fin m × Fin m × Fin m))
structure DelaunaySeamData (k : ℕ) (ℓ : ℝ) where
  n : ℕ
  q : Fin n → P2
  B : Finset (Fin n × Fin n)
  F : Finset (Tri n)
  hV : IsValidTri q B F
  hq_sep : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)
  hR : ∀ t ∈ F, circumradiusSq (q t.1) (q t.2.1) (q t.2.2) < 1
  hDel : ∀ {t1 t2 : Tri n}, t1 ∈ F → t2 ∈ F → ∀ {a b : Fin n},
    (a, b) ∈ triEdges t1 → (b, a) ∈ triEdges t2 →
    0 ≤ cosAngle (q a) (q b) (q (oppIdx t1 (a, b))) +
        cosAngle (q b) (q a) (q (oppIdx t2 (b, a)))
  patchDarts : Finset (Eisenstein × ZMod 6)
  patch_fnext : ∀ p ∈ patchDarts, stdFnext p ∈ patchDarts
  threshold : ℕ
  patch_sub : ∀ R ≥ threshold, patchDarts ⊆ stdTriangleDarts R
  patch_disj : ∀ R ≥ threshold, ∀ p ∈ stdTriangleBoundary R,
    p ∉ patchDarts ∧ stdRev p ∉ patchDarts
  hdeficit : 3 * F.card + 6 = patchDarts.card
  bdySeam : { e : Fin n × Fin n // e ∈ B } ≃
    { p : Eisenstein × ZMod 6 // p ∈ patchDarts ∧ stdRev p ∉ patchDarts }
  vMap : Fin n → Option Eisenstein
  hseam_tail : ∀ e : { e : Fin n × Fin n // e ∈ B }, vMap e.1.1 = some (bdySeam e).1.1
  hseam_head : ∀ e : { e : Fin n × Fin n // e ∈ B },
    vMap e.1.2 = some (stdRev (bdySeam e).1).1
  hvMap_ext : ∀ v : Fin n, ∀ z : Eisenstein, vMap v = some z →
    ∃ dir : ZMod 6, (z, dir) ∉ patchDarts
  hnonempty_int : ∀ v : Fin n, vMap v = none → ∃ d : FaceDart F, dartTail d = v
noncomputable def DelaunaySeamData.phys {k : ℕ} {ℓ : ℝ} (S : DelaunaySeamData k ℓ) :
    PhysicalDisk (Fin S.n) (FaceDart S.F) :=
  triPhysicalDisk S.hV S.patchDarts S.patch_fnext S.threshold S.patch_sub S.patch_disj
    S.hdeficit S.bdySeam S.vMap S.hseam_tail S.hseam_head S.hvMap_ext S.hnonempty_int
end ErdosOler.Close1
end
section
namespace ErdosOler.Foundations.F1
open scoped BigOperators
open ErdosOler.M2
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
namespace ErdosOler.Foundations.F1
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4 ErdosOler.Close1
theorem glued_deg_six_outside_patch {V_phys D_phys : Type*}
    [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
    (P : PhysicalDisk V_phys D_phys)
    (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
      ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
    (z : P.ExtLatV)
    (hno_phys : ∀ u : V_phys, P.vMap u ≠ some z.1)
    (hall_ext : ∀ dir : ZMod 6, (z.1, dir) ∉ P.patchDarts) :
    (P.gluedTriangulation hvrot).deg (Sum.inr z) = 6 ∧
    (P.gluedTriangulation hvrot).defect (Sum.inr z) = 0 := by
  set T := P.gluedTriangulation hvrot
  have hfiber : T.dartFiber (Sum.inr z) =
      Finset.univ.image (fun dir : ZMod 6 =>
        (Sum.inr ⟨(z.1, dir), hall_ext dir⟩ : P.GluedD)) := by
    ext d
    simp only [DartTriangulation.mem_dartFiber, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hd
      cases d with
      | inl a =>
        exfalso
        change P.embedV (P.tail a) = Sum.inr z at hd
        dsimp only [PhysicalDisk.embedV] at hd
        split at hd
        · exact Sum.inl_ne_inr hd
        · rename_i w hw
          have hwz : w = z.1 := congrArg Subtype.val (Sum.inr.inj hd)
          exact hno_phys (P.tail a) (hwz ▸ hw)
      | inr p =>
        have hp1 : p.1.1 = z.1 := congrArg Subtype.val (Sum.inr.inj hd)
        refine ⟨p.1.2, ?_⟩
        apply congrArg Sum.inr
        apply Subtype.ext
        exact Prod.ext hp1.symm rfl
    · rintro ⟨dir, rfl⟩
      apply congrArg Sum.inr
      exact Subtype.ext rfl
  have hdeg : T.deg (Sum.inr z) = 6 := by
    unfold DartTriangulation.deg
    rw [hfiber, Finset.card_image_of_injective]
    · simp [ZMod.card]
    · intro d1 d2 h
      have h1 := congrArg (fun x : { p : Eisenstein × ZMod 6 // p ∉ P.patchDarts } => x.1.2)
        (Sum.inr.inj h)
      exact h1
  exact ⟨hdeg, by unfold DartTriangulation.defect; omega⟩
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
namespace ErdosOler.Foundations.F1
open scoped BigOperators
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M3 ErdosOler.M3.PlaneMap ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Close1B
structure SaturatedDelaunaySeam (k : ℕ) (ℓ : ℝ) where
  n : ℕ
  q : Fin n → P2
  hq_sep : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)
  B : Finset (Fin n × Fin n)
  F : Finset (Tri n)
  hV : IsValidTri q B F
  hB_short : ∀ e ∈ B, dist (q e.1) (q e.2) ^ 2 < 3
  hempty : ∀ t ∈ F, ∀ x : Fin n,
    circumradiusSq (q t.1) (q t.2.1) (q t.2.2) ≤
      normSq2 (q x - circumcenter (q t.1) (q t.2.1) (q t.2.2))
  hDel : ∀ {t1 t2 : Tri n}, t1 ∈ F → t2 ∈ F → ∀ {a b : Fin n},
    (a, b) ∈ triEdges t1 → (b, a) ∈ triEdges t2 →
    0 ≤ cosAngle (q a) (q b) (q (oppIdx t1 (a, b))) +
        cosAngle (q b) (q a) (q (oppIdx t2 (b, a)))
  hR : ∀ t ∈ F, circumradiusSq (q t.1) (q t.2.1) (q t.2.2) < 1
  patchDarts : Finset (Eisenstein × ZMod 6)
  patch_fnext : ∀ p ∈ patchDarts, stdFnext p ∈ patchDarts
  threshold : ℕ
  patch_sub : ∀ R ≥ threshold, patchDarts ⊆ stdTriangleDarts R
  patch_disj : ∀ R ≥ threshold, ∀ p ∈ stdTriangleBoundary R,
    p ∉ patchDarts ∧ stdRev p ∉ patchDarts
  hdeficit : 3 * F.card + 6 = patchDarts.card
  bdySeam : { e : Fin n × Fin n // e ∈ B } ≃
    { p : Eisenstein × ZMod 6 // p ∈ patchDarts ∧ stdRev p ∉ patchDarts }
  vMap : Fin n → Option Eisenstein
  hseam_tail : ∀ e : { e : Fin n × Fin n // e ∈ B }, vMap e.1.1 = some (bdySeam e).1.1
  hseam_head : ∀ e : { e : Fin n × Fin n // e ∈ B },
    vMap e.1.2 = some (stdRev (bdySeam e).1).1
  hvMap_ext : ∀ v : Fin n, ∀ z : Eisenstein, vMap v = some z →
    ∃ dir : ZMod 6, (z, dir) ∉ patchDarts
  hvMap_inj : ∀ u v : Fin n, ∀ z : Eisenstein, vMap u = some z → vMap v = some z → u = v
  hnonempty_int : ∀ v : Fin n, vMap v = none → ∃ d : FaceDart F, dartTail d = v
noncomputable def SaturatedDelaunaySeam.toDelaunaySeamData {k : ℕ} {ℓ : ℝ}
    (S : SaturatedDelaunaySeam k ℓ) : DelaunaySeamData k ℓ where
  n := S.n
  q := S.q
  B := S.B
  F := S.F
  hV := S.hV
  hq_sep := S.hq_sep
  hR := S.hR
  hDel := S.hDel
  patchDarts := S.patchDarts
  patch_fnext := S.patch_fnext
  threshold := S.threshold
  patch_sub := S.patch_sub
  patch_disj := S.patch_disj
  hdeficit := S.hdeficit
  bdySeam := S.bdySeam
  vMap := S.vMap
  hseam_tail := S.hseam_tail
  hseam_head := S.hseam_head
  hvMap_ext := S.hvMap_ext
  hnonempty_int := S.hnonempty_int
end ErdosOler.Foundations.F1
end
section
namespace ErdosOler.Structure
open scoped BigOperators
def Eig {X : Type*} (σ : Equiv.Perm X) (μ : ℂ) (S : Finset X) : Submodule ℂ (X → ℂ) where
  carrier := {u | (∀ x ∉ S, u x = 0) ∧ ∀ x, u (σ x) = μ * u x}
  add_mem' {u v} hu hv :=
    ⟨fun x hx => by simp [hu.1 x hx, hv.1 x hx], fun x => by simp [hu.2 x, hv.2 x, mul_add]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => by simp⟩
  smul_mem' c u hu :=
    ⟨fun x hx => by simp [hu.1 x hx], fun x => by simp [hu.2 x]; ring⟩
noncomputable def eigProj {Y : Type*} (σ : Equiv.Perm Y) (μ : ℂ) (m : ℕ) :
    (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun u x := (m : ℂ)⁻¹ * ∑ i ∈ Finset.range m, (μ⁻¹) ^ i * u ((σ ^ i) x)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
theorem finrank_eig_univ {Y : Type*} [Fintype Y] [DecidableEq Y] (σ : Equiv.Perm Y) (μ : ℂ)
    (m : ℕ) (hm : 0 < m) (hper : σ ^ m = 1) (hfree : ∀ x, ∀ i, 0 < i → i < m → (σ ^ i) x ≠ x)
    (hμ : μ ^ m = 1) :
    m * Module.finrank ℂ (Eig σ μ (Finset.univ : Finset Y)) = Fintype.card Y := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hμ0 : μ ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hμ; exact zero_ne_one hμ
  have hproj : LinearMap.IsProj (Eig σ μ (Finset.univ : Finset Y)) (eigProj σ μ m) := by
    constructor
    · intro u
      refine ⟨fun x hx => absurd (Finset.mem_univ x) hx, fun x => ?_⟩
      change (m : ℂ)⁻¹ * ∑ i ∈ Finset.range m, (μ⁻¹) ^ i * u ((σ ^ i) (σ x)) =
        μ * ((m : ℂ)⁻¹ * ∑ i ∈ Finset.range m, (μ⁻¹) ^ i * u ((σ ^ i) x))
      have h1 : ∑ i ∈ Finset.range m, (μ⁻¹) ^ i * u ((σ ^ i) (σ x)) =
          μ * ∑ i ∈ Finset.range m, (μ⁻¹) ^ (i + 1) * u ((σ ^ (i + 1)) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ (σ), Equiv.Perm.mul_apply, pow_succ]
        field_simp
      have h2 : ∑ i ∈ Finset.range m, (μ⁻¹) ^ (i + 1) * u ((σ ^ (i + 1)) x) =
          ∑ i ∈ Finset.range m, (μ⁻¹) ^ i * u ((σ ^ i) x) := by
        have e := Finset.sum_range_succ (fun i => (μ⁻¹) ^ i * u ((σ ^ i) x)) m
        rw [Finset.sum_range_succ'] at e
        simp only [hper, inv_pow, hμ, pow_zero, inv_one] at e
        simp only [inv_pow]
        exact add_right_cancel e
      rw [h1, h2]; ring
    · intro u hu
      have hi : ∀ i x, u ((σ ^ i) x) = μ ^ i * u x := by
        intro i
        induction i with
        | zero => intro x; simp
        | succ i ih => intro x; rw [pow_succ, Equiv.Perm.mul_apply, ih, hu.2, pow_succ]; ring
      funext x
      change (m : ℂ)⁻¹ * ∑ i ∈ Finset.range m, (μ⁻¹) ^ i * u ((σ ^ i) x) = u x
      have : ∀ i ∈ Finset.range m, (μ⁻¹) ^ i * u ((σ ^ i) x) = u x := fun i _ => by
        rw [hi, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow, one_mul]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
  have htr := hproj.trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Y), Matrix.trace] at htr
  have hdiag : ∀ x, (LinearMap.toMatrix (Pi.basisFun ℂ Y) (Pi.basisFun ℂ Y)
      (eigProj σ μ m)).diag x = (m : ℂ)⁻¹ := by
    intro x
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change (m : ℂ)⁻¹ * ∑ i ∈ Finset.range m, (μ⁻¹) ^ i * (Pi.single x (1 : ℂ) : Y → ℂ) ((σ ^ i) x) = _
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm)]
    · change (m : ℂ)⁻¹ * ((μ⁻¹) ^ 0 * (Pi.single x (1 : ℂ) : Y → ℂ) x) = _
      rw [Pi.single_eq_same]; simp
    · intro i hi hi0
      rw [Pi.single_eq_of_ne (hfree x i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi)), mul_zero]
  rw [Finset.sum_congr rfl fun x _ => hdiag x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at htr
  have : ((m * Module.finrank ℂ (Eig σ μ (Finset.univ : Finset Y)) : ℕ) : ℂ) =
      (Fintype.card Y : ℂ) := by
    push_cast
    rw [← htr]; field_simp
  exact_mod_cast this
lemma notMem_of_invariant {X : Type*} [DecidableEq X] {σ : Equiv.Perm X} {S : Finset X}
    (hS : ∀ x ∈ S, σ x ∈ S) {x : X} (hx : x ∉ S) : σ x ∉ S := by
  intro h
  have himg : S.image σ = S :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hS)
      (Finset.card_image_of_injective _ σ.injective).ge
  rw [← himg] at h
  obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h
  exact hx (σ.injective e ▸ hy)
noncomputable def eigEquiv {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) (μ : ℂ) (S : Finset X)
    (hS : ∀ x, x ∈ S ↔ σ x ∈ S) :
    Eig σ μ S ≃ₗ[ℂ] Eig (σ.subtypePerm fun x => (hS x).symm) μ (Finset.univ : Finset S) where
  toFun u := ⟨fun x => u.1 x.1, fun x hx => absurd (Finset.mem_univ x) hx, fun x => u.2.2 x.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun x => if h : x ∈ S then v.1 ⟨x, h⟩ else 0, fun x hx => dif_neg hx, fun x => by
    dsimp only
    by_cases h : x ∈ S
    · rw [dif_pos h, dif_pos ((hS x).mp h)]; exact v.2.2 ⟨x, h⟩
    · rw [dif_neg h, dif_neg fun h' => h ((hS x).mpr h'), mul_zero]⟩
  left_inv u := by
    apply Subtype.ext; funext x
    change (if h : x ∈ S then u.1 x else 0) = u.1 x
    split_ifs with h
    · rfl
    · exact (u.2.1 x h).symm
  right_inv v := by
    apply Subtype.ext; funext x
    exact dif_pos x.2
theorem finrank_eig {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) (μ : ℂ) (S : Finset X)
    (hS : ∀ x ∈ S, σ x ∈ S) (m : ℕ) (hm : 0 < m) (hper : ∀ x ∈ S, (σ ^[m]) x = x)
    (hfree : ∀ x ∈ S, ∀ i, 0 < i → i < m → (σ ^[i]) x ≠ x) (hμ : μ ^ m = 1) :
    m * Module.finrank ℂ (Eig σ μ S) = S.card := by
  have hS' : ∀ x, x ∈ S ↔ σ x ∈ S :=
    fun x => ⟨hS x, fun h => by_contra fun hx => notMem_of_invariant hS hx h⟩
  have hpow : ∀ (i : ℕ) (x : S),
      (((σ.subtypePerm fun x => (hS' x).symm) ^ i) x).1 = (σ ^[i]) x.1 := by
    intro i
    induction i with
    | zero => intro x; rfl
    | succ i ih => intro x; rw [pow_succ, Equiv.Perm.mul_apply, ih]; rfl
  rw [(eigEquiv σ μ S hS').finrank_eq, finrank_eig_univ _ μ m hm ?_ ?_ hμ, Fintype.card_coe]
  · ext x
    rw [hpow]; exact hper x.1 x.2
  · intro x i h0 h1 h
    exact hfree x.1 x.2 i h0 h1 (by rw [← hpow, h])
instance {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) (μ : ℂ) (S : Finset X) :
    FiniteDimensional ℂ (Eig σ μ S) := by
  let f : Eig σ μ S →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun u x => u.1 x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective f fun u v h => Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ S
  · exact congrFun h ⟨x, hx⟩
  · rw [u.2.1 x hx, v.2.1 x hx]
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
abbrev LDart := Eisenstein × ZMod 6
lemma deg_eq_minimalPeriod {V D : Type*} (T : DartTriangulation V D) (d : D) :
    T.deg (T.tail d) = Function.minimalPeriod T.vrot d := by
  classical
  obtain ⟨m, hm⟩ := T.vrot_transitive (T.vrot d) d (T.tail_vrot d)
  have hper : (T.vrot ^[m + 1]) d = d := by
    rw [Function.iterate_succ_apply]; exact hm
  set n := Function.minimalPeriod T.vrot d
  have hn : 0 < n := Function.IsPeriodicPt.minimalPeriod_pos (Nat.succ_pos m) hper
  have himg : (Finset.range n).image (fun i => (T.vrot ^[i]) d) = T.dartFiber (T.tail d) := by
    ext e
    rw [Finset.mem_image, DartTriangulation.mem_dartFiber]
    constructor
    · rintro ⟨i, _, rfl⟩; exact T.tail_vrot_iterate i d
    · intro he
      obtain ⟨j, hj⟩ := T.vrot_transitive d e he.symm
      refine ⟨j % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq]; exact hj
  rw [DartTriangulation.deg, ← himg, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact Function.iterate_injOn_Iio_minimalPeriod
    (by simpa using hi) (by simpa using hj) h
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
lemma dir_cases (k : ZMod 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  revert k; decide
def vec6 (a₀ a₁ a₂ a₃ a₄ a₅ : ℤ) (k : ZMod 6) : ℤ := (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → ℤ) k
noncomputable def rect (al ah bl bh : ZMod 6 → ℤ) : Finset LDart :=
  ((Finset.univ : Finset (ZMod 6)).sigma fun k =>
    Finset.Icc (al k) (ah k) ×ˢ Finset.Icc (bl k) (bh k)).image fun s => (⟨s.2.1, s.2.2⟩, s.1)
lemma mem_rect {al ah bl bh : ZMod 6 → ℤ} {a b : ℤ} {k : ZMod 6} :
    ((⟨a, b⟩, k) : LDart) ∈ rect al ah bl bh ↔ (al k ≤ a ∧ a ≤ ah k) ∧ (bl k ≤ b ∧ b ≤ bh k) := by
  unfold rect
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨k', a', b'⟩, h, e⟩
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (a' = a ∧ b' = b) ∧ k' = k := by simpa using e
    simpa using h
  · intro h
    exact ⟨⟨k, a, b⟩, by simpa using h, rfl⟩
lemma card_rect (al ah bl bh : ZMod 6 → ℤ) : (rect al ah bl bh).card =
    ∑ k, (ah k + 1 - al k).toNat * (bh k + 1 - bl k).toNat := by
  unfold rect
  rw [Finset.card_image_of_injective, Finset.card_sigma]
  · simp
  · rintro ⟨k, a, b⟩ ⟨k', a', b'⟩ e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (a = a' ∧ b = b') ∧ k = k' := by simpa using e
    rfl
noncomputable def boxM (R : ℕ) : Finset LDart := rect (vec6 (-(R : ℤ) - 1) (-(R : ℤ)) (-(R : ℤ)) (-(R : ℤ)) (-(R : ℤ) - 1) (-(R : ℤ) - 1)) (vec6 R (R + 1) (R + 1) (R + 1) R R) (vec6 (-(R : ℤ) - 1) (-(R : ℤ) - 1) (-(R : ℤ) - 1) (-(R : ℤ)) (-(R : ℤ)) (-(R : ℤ))) (vec6 R R R (R + 1) (R + 1) (R + 1))
noncomputable def boxI (R : ℕ) : Finset LDart := rect (vec6 (-(R : ℤ) - 1) (-(R : ℤ)) (-(R : ℤ)) (-(R : ℤ)) (-(R : ℤ)) (-(R : ℤ) - 1)) (vec6 R R (R + 1) (R + 1) R R) (vec6 (-(R : ℤ)) (-(R : ℤ) - 1) (-(R : ℤ) - 1) (-(R : ℤ)) (-(R : ℤ)) (-(R : ℤ))) (vec6 R R R R (R + 1) (R + 1))
noncomputable def boxN (R : ℕ) : Finset LDart :=
  rect (fun _ => -(R : ℤ)) (fun _ => R) (fun _ => -(R : ℤ)) (fun _ => R)
lemma boxM_card (R : ℕ) : (boxM R).card = 6 * (2 * R + 2) ^ 2 := by
  unfold boxM
  rw [card_rect]
  change ∑ k : Fin 6, _ = _
  simp only [Fin.sum_univ_six]
  change ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat * ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat +
    ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat * ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat +
    ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat * ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat +
    ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat * ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat +
    ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat * ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat +
    ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat * ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat = _
  rw [show ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat = 2 * R + 2 by omega,
    show ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat = 2 * R + 2 by omega]
  ring
lemma boxI_card (R : ℕ) : (boxI R).card = 4 * (2 * R + 2) * (2 * R + 1) + 2 * (2 * R + 2) ^ 2 := by
  unfold boxI
  rw [card_rect]
  change ∑ k : Fin 6, _ = _
  simp only [Fin.sum_univ_six]
  change ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat * ((R : ℤ) + 1 - -(R : ℤ)).toNat +
    ((R : ℤ) + 1 - -(R : ℤ)).toNat * ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat +
    ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat * ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat +
    ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat * ((R : ℤ) + 1 - -(R : ℤ)).toNat +
    ((R : ℤ) + 1 - -(R : ℤ)).toNat * ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat +
    ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat * ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat = _
  rw [show ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat = 2 * R + 2 by omega,
    show ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat = 2 * R + 2 by omega,
    show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
  ring
lemma boxN_card (R : ℕ) : (boxN R).card = 6 * (2 * R + 1) ^ 2 := by
  unfold boxN
  rw [card_rect]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
  ring
lemma mem_boxN {R : ℕ} {a b : ℤ} {k : ZMod 6} :
    ((⟨a, b⟩, k) : LDart) ∈ boxN R ↔ (-(R : ℤ) ≤ a ∧ a ≤ R) ∧ (-(R : ℤ) ≤ b ∧ b ≤ R) := mem_rect
lemma boxM_dir0 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 0) : LDart) ∈ boxM R ↔
    (-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ)) := mem_rect
lemma boxM_dir1 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 1) : LDart) ∈ boxM R ↔
    (-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ)) := mem_rect
lemma boxM_dir2 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 2) : LDart) ∈ boxM R ↔
    (-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ)) := mem_rect
lemma boxM_dir3 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 3) : LDart) ∈ boxM R ↔
    (-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1) := mem_rect
lemma boxM_dir4 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 4) : LDart) ∈ boxM R ↔
    (-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1) := mem_rect
lemma boxM_dir5 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 5) : LDart) ∈ boxM R ↔
    (-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1) := mem_rect
lemma boxI_dir0 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 0) : LDart) ∈ boxI R ↔
    (-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ)) := mem_rect
lemma boxI_dir1 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 1) : LDart) ∈ boxI R ↔
    (-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ)) := mem_rect
lemma boxI_dir2 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 2) : LDart) ∈ boxI R ↔
    (-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ)) := mem_rect
lemma boxI_dir3 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 3) : LDart) ∈ boxI R ↔
    (-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ)) := mem_rect
lemma boxI_dir4 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 4) : LDart) ∈ boxI R ↔
    (-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1) := mem_rect
lemma boxI_dir5 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 5) : LDart) ∈ boxI R ↔
    (-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1) := mem_rect
lemma mem_boxI_iff {R : ℕ} (p : LDart) : p ∈ boxI R ↔ p ∈ boxM R ∧ stdRev p ∈ boxM R := by
  obtain ⟨⟨a, b⟩, k⟩ := p
  change _ ↔ _ ∧ ((⟨a + (Eisenstein.rot k).re, b + (Eisenstein.rot k).im⟩, k + 3) : LDart) ∈ boxM R
  unfold boxI boxM
  rw [mem_rect, mem_rect, mem_rect]
  rcases dir_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ))) ↔ ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) ∧ ((-(R : ℤ) ≤ (a + 1) ∧ (a + 1) ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ (b + 0) ∧ (b + 0) ≤ (R : ℤ) + 1))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) ↔ ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) ∧ ((-(R : ℤ) - 1 ≤ (a + 0) ∧ (a + 0) ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ (b + 1) ∧ (b + 1) ≤ (R : ℤ) + 1))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) ↔ ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) ∧ ((-(R : ℤ) - 1 ≤ (a + -1) ∧ (a + -1) ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ (b + 1) ∧ (b + 1) ≤ (R : ℤ) + 1))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ))) ↔ ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) ∧ ((-(R : ℤ) - 1 ≤ (a + -1) ∧ (a + -1) ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ (b + 0) ∧ (b + 0) ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) ↔ ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) ∧ ((-(R : ℤ) ≤ (a + 0) ∧ (a + 0) ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ (b + -1) ∧ (b + -1) ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) ↔ ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) ∧ ((-(R : ℤ) ≤ (a + 1) ∧ (a + 1) ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ (b + -1) ∧ (b + -1) ≤ (R : ℤ)))
    omega
lemma boxM_fnext {R : ℕ} (p : LDart) (h : p ∈ boxM R) : stdFnext p ∈ boxM R := by
  obtain ⟨⟨a, b⟩, k⟩ := p
  change ((⟨a + (Eisenstein.rot k).re, b + (Eisenstein.rot k).im⟩, k + 2) : LDart) ∈ boxM R
  unfold boxM at h ⊢
  rw [mem_rect] at h ⊢
  rcases dir_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) at h
    change ((-(R : ℤ) ≤ (a + 1) ∧ (a + 1) ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ (b + 0) ∧ (b + 0) ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) at h
    change ((-(R : ℤ) ≤ (a + 0) ∧ (a + 0) ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ (b + 1) ∧ (b + 1) ≤ (R : ℤ) + 1))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) at h
    change ((-(R : ℤ) - 1 ≤ (a + -1) ∧ (a + -1) ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ (b + 1) ∧ (b + 1) ≤ (R : ℤ) + 1))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) at h
    change ((-(R : ℤ) - 1 ≤ (a + -1) ∧ (a + -1) ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ (b + 0) ∧ (b + 0) ≤ (R : ℤ) + 1))
    omega
  · change ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) at h
    change ((-(R : ℤ) - 1 ≤ (a + 0) ∧ (a + 0) ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ (b + -1) ∧ (b + -1) ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) at h
    change ((-(R : ℤ) ≤ (a + 1) ∧ (a + 1) ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ (b + -1) ∧ (b + -1) ≤ (R : ℤ)))
    omega
lemma boxN_sub_boxI {R : ℕ} (p : LDart) (h : p ∈ boxN R) : p ∈ boxI R := by
  obtain ⟨⟨a, b⟩, k⟩ := p
  rw [mem_boxN] at h
  unfold boxI
  rw [mem_rect]
  rcases dir_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1))
    omega
  · change ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1))
    omega
lemma stdRev_stdRev (p : LDart) : stdRev (stdRev p) = p := stdLattice.rev_rev p
lemma boxI_rev {R : ℕ} {p : LDart} (h : p ∈ boxI R) : stdRev p ∈ boxI R := by
  rw [mem_boxI_iff] at h ⊢
  rw [stdRev_stdRev]; exact h.symm
lemma stdTriangle_sub_boxN {R : ℕ} (p : LDart) (h : p ∈ stdTriangleDarts R) : p ∈ boxN R := by
  obtain ⟨⟨a, b⟩, k⟩ := p
  rw [mem_stdTriangleDarts] at h
  rw [mem_boxN]
  unfold isStdTriangleDart at h
  dsimp only at h
  split_ifs at h <;> omega
section Glued
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  (P : PhysicalDisk V_phys D_phys)
def liftD (S : Finset LDart) : Finset P.GluedD :=
  Finset.univ.image Sum.inl ∪
    ((S \ P.patchDarts).attach.image fun p => Sum.inr ⟨p.1, (Finset.mem_sdiff.mp p.2).2⟩)
variable {P}
lemma inl_mem_liftD {S : Finset LDart} (d : D_phys) : (Sum.inl d : P.GluedD) ∈ liftD P S :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))
lemma inr_mem_liftD {S : Finset LDart} {p : LDart} (h : p ∉ P.patchDarts) :
    (Sum.inr ⟨p, h⟩ : P.GluedD) ∈ liftD P S ↔ p ∈ S := by
  constructor
  · intro hp
    rcases Finset.mem_union.mp hp with h1 | h1
    · obtain ⟨_, _, e⟩ := Finset.mem_image.mp h1; cases e
    · obtain ⟨q, _, e⟩ := Finset.mem_image.mp h1
      have : q.1 = p := congrArg Subtype.val (Sum.inr.inj e)
      exact this ▸ (Finset.mem_sdiff.mp q.2).1
  · intro hp
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨⟨p, Finset.mem_sdiff.mpr ⟨hp, h⟩⟩, Finset.mem_attach _ _, rfl⟩)
lemma liftD_card {S : Finset LDart} (hS : P.patchDarts ⊆ S) : (liftD P S).card + 6 = S.card := by
  have hdisj : Disjoint (Finset.univ.image (Sum.inl : D_phys → P.GluedD))
      ((S \ P.patchDarts).attach.image fun p => Sum.inr ⟨p.1, (Finset.mem_sdiff.mp p.2).2⟩) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    cases h
  rw [liftD, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Finset.card_image_of_injective, Finset.card_attach, Finset.card_sdiff_of_subset hS]
  · have := P.dart_deficit
    have := Finset.card_le_card hS
    omega
  · intro a b h
    have h' := Sum.inr.inj h
    exact Subtype.ext (congrArg (fun x => x.1) h')
lemma patch_boxN : P.patchDarts ⊆ boxN P.threshold := fun p hp =>
  stdTriangle_sub_boxN p (P.patch_sub_stdTriangle _ le_rfl hp)
lemma patch_boxI : P.patchDarts ⊆ boxI P.threshold := fun p hp =>
  boxN_sub_boxI p (patch_boxN hp)
lemma patch_boxM : P.patchDarts ⊆ boxM P.threshold := fun p hp =>
  ((mem_boxI_iff p).mp (patch_boxI hp)).1
lemma gluedRev_inr {p : LDart} (h : p ∉ P.patchDarts) (h' : stdRev p ∉ P.patchDarts) :
    P.gluedRev (Sum.inr ⟨p, h⟩) = Sum.inr ⟨stdRev p, h'⟩ := dif_neg h'
lemma gluedRev_inr_patch {p : LDart} (h : p ∉ P.patchDarts) (h' : stdRev p ∈ P.patchDarts) :
    ∃ d, P.gluedRev (Sum.inr ⟨p, h⟩) = Sum.inl d := ⟨_, dif_pos h'⟩
lemma rev_inl_mem (d : D_phys) : P.gluedRev (Sum.inl d) ∈ liftD P (boxI P.threshold) := by
  rcases e : P.gluedRev (Sum.inl d) with d' | ⟨p, hp⟩
  · exact inl_mem_liftD d'
  · rw [inr_mem_liftD]
    have h1 : P.gluedRev (Sum.inr ⟨p, hp⟩) = Sum.inl d := by
      rw [← e]; exact P.gluedRevFun_invol (Sum.inl d)
    by_cases h : stdRev p ∈ P.patchDarts
    · have := boxI_rev (patch_boxI h)
      rwa [stdRev_stdRev] at this
    · rw [gluedRev_inr hp h] at h1; cases h1
lemma mem_liftI_iff (d : P.GluedD) : d ∈ liftD P (boxI P.threshold) ↔
    d ∈ liftD P (boxM P.threshold) ∧ P.gluedRev d ∈ liftD P (boxM P.threshold) := by
  have hsub : ∀ x : P.GluedD, x ∈ liftD P (boxI P.threshold) → x ∈ liftD P (boxM P.threshold) := by
    rintro (x | ⟨p, hp⟩) hx
    · exact inl_mem_liftD x
    · rw [inr_mem_liftD] at hx ⊢; exact ((mem_boxI_iff p).mp hx).1
  rcases d with d | ⟨p, hp⟩
  · exact ⟨fun _ => ⟨inl_mem_liftD d, hsub _ (rev_inl_mem d)⟩, fun _ => inl_mem_liftD d⟩
  · rw [inr_mem_liftD, inr_mem_liftD, mem_boxI_iff]
    refine and_congr_right fun _ => ?_
    by_cases h : stdRev p ∈ P.patchDarts
    · obtain ⟨e, he⟩ := gluedRev_inr_patch hp h
      rw [he]
      exact ⟨fun _ => inl_mem_liftD e, fun _ => patch_boxM h⟩
    · rw [gluedRev_inr hp h, inr_mem_liftD]
variable (P) (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
    ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
lemma liftM_fnext (d : P.GluedD) (h : d ∈ liftD P (boxM P.threshold)) :
    P.gluedFnext d ∈ liftD P (boxM P.threshold) := by
  rcases d with d | ⟨p, hp⟩
  · exact inl_mem_liftD _
  · rw [inr_mem_liftD] at h
    exact (inr_mem_liftD _).mpr (boxM_fnext p h)
end Glued
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
def IsConnected {V D : Type*} (T : DartTriangulation V D) : Prop :=
  ∀ u v, Relation.ReflTransGen T.Adj u v
lemma IsConnected.all_darts {V D : Type*} {T : DartTriangulation V D} (hc : IsConnected T)
    {Q : D → Prop} (hv : ∀ d, Q d → Q (T.vrot d)) (hr : ∀ d, Q d → Q (T.rev d)) {d₀ : D}
    (h₀ : Q d₀) (d : D) : Q d := by
  have hall : ∀ d, Q d → ∀ e, T.tail e = T.tail d → Q e := by
    intro d hd e he
    obtain ⟨n, hn⟩ := T.vrot_transitive d e he.symm
    have : ∀ n : ℕ, Q ((T.vrot ^[n]) d) := by
      intro n
      induction n with
      | zero => exact hd
      | succ n ih => rw [Function.iterate_succ_apply']; exact hv _ ih
    exact hn ▸ this n
  have : ∀ v, Relation.ReflTransGen T.Adj (T.tail d₀) v → ∀ e, T.tail e = v → Q e := by
    intro v h
    induction h with
    | refl => exact hall d₀ h₀
    | tail _ hadj ih =>
      obtain ⟨x, hx1, hx2⟩ := hadj
      intro e he
      exact hall _ (hr x (ih x hx1)) e (he.trans hx2.symm)
  exact this _ (hc _ _) d rfl
noncomputable def ind {D : Type*} [DecidableEq D] (d x : D) : ℂ := if x = d then 1 else 0
lemma boxN_dir {R : ℕ} {z : Eisenstein} {k k' : ZMod 6} (h : ((z, k) : LDart) ∈ boxN R) :
    ((z, k') : LDart) ∈ boxN R := by
  obtain ⟨a, b⟩ := z
  rw [mem_boxN] at h ⊢; exact h
structure RingRel (R : ℕ) (Q : LDart → Prop) : Prop where
  fnext : ∀ p, Q p ↔ Q (stdFnext p)
  rev : ∀ p, p ∉ boxN R → p ∈ boxI R → (Q (stdRev p) ↔ Q p)
variable {R : ℕ} {Q : LDart → Prop}
lemma rq_head (hQ : RingRel R Q) {z z' : Eisenstein} {k l : ZMod 6}
    (hz : z' = z + Eisenstein.rot k) (hl : l = k + 2)
    (_ : ((z', 0) : LDart) ∉ boxN R) : Q (z, k) ↔ Q (z', l) := by
  subst hz hl
  exact hQ.fnext (z, k)
lemma rq_rot (hQ : RingRel R Q) {z : Eisenstein} {k l : ZMod 6} (hl : l = k + 1)
    (hf : ((z, 0) : LDart) ∉ boxN R) (hI : ((z, l) : LDart) ∈ boxI R) :
    Q (z, l) ↔ Q (z, k) := by
  subst hl
  have hs : stdFnext (stdRev (z, k + 1)) = (z, k) := by
    have h1 : stdRev (stdFnext.symm (z, k)) = (z, k + 1) := stdVrot_eq (z, k)
    rw [← h1, stdRev_stdRev, Equiv.apply_symm_apply]
  have h2 := hQ.fnext (stdRev (z, k + 1))
  rw [hs] at h2
  rw [← h2]
  exact (hQ.rev _ (fun h => hf (boxN_dir h)) hI).symm
lemma rq_side (hQ : RingRel R Q) {z z' : Eisenstein} {k k₁ k₂ : ZMod 6}
    (hz : z' = z + Eisenstein.rot k) (h₁ : k₁ = k + 1) (h₂ : k₂ = k + 2)
    (hf : ((z', 0) : LDart) ∉ boxN R) (hI₁ : ((z', k₁) : LDart) ∈ boxI R)
    (hI₂ : ((z', k₂) : LDart) ∈ boxI R) : Q (z, k) ↔ Q (z', k) :=
  (rq_head hQ hz h₂ hf).trans
    ((rq_rot hQ (by rw [h₁, h₂]; ring) hf hI₂).trans (rq_rot hQ h₁ hf hI₁))
lemma eis {a b a' b' x y : ℤ} {k : ZMod 6} (h : Eisenstein.rot k = ⟨x, y⟩) (h₁ : a' = a + x)
    (h₂ : b' = b + y) : (⟨a', b'⟩ : Eisenstein) = ⟨a, b⟩ + Eisenstein.rot k := by
  rw [h, h₁, h₂]; rfl
lemma ring_link (hQ : RingRel R Q) (p : LDart) (hp : p ∈ boxM R) (hI : p ∉ boxI R) :
    Q p ↔ Q (⟨-(R : ℤ) - 1, -(R : ℤ) - 1⟩, 0) := by
  have far : ∀ a b : ℤ, (a < -(R : ℤ) ∨ (R : ℤ) < a ∨ b < -(R : ℤ) ∨ (R : ℤ) < b) →
      (((⟨a, b⟩ : Eisenstein), 0) : LDart) ∉ boxN R := fun a b h h' => by
    rw [mem_boxN] at h'; omega
  have bot : ∀ (n : ℕ) (a : ℤ), n ≤ 2 * R + 1 → a = -(R : ℤ) - 1 + n →
      (Q (⟨a, -(R : ℤ) - 1⟩, 0) ↔ Q (⟨-(R : ℤ) - 1, -(R : ℤ) - 1⟩, 0)) := by
    intro n
    induction n with
    | zero => rintro a - rfl; simp
    | succ n ih =>
      rintro a hn ha
      rw [← ih (a - 1) (by omega) (by omega)]
      exact Iff.symm (rq_side hQ (k₁ := 1) (k₂ := 2) (eis (x := 1) (y := 0) rfl (by omega) (by omega))
        rfl rfl (far _ _ (by omega)) (boxI_dir1.mpr (by omega)) (boxI_dir2.mpr (by omega)))
  have right : ∀ (n : ℕ) (b : ℤ), n ≤ 2 * R + 1 → b = -(R : ℤ) - 1 + n →
      (Q (⟨R + 1, b⟩, 1) ↔ Q (⟨-(R : ℤ) - 1, -(R : ℤ) - 1⟩, 0)) := by
    intro n
    induction n with
    | zero =>
      rintro b - hb
      rw [← bot (2 * R + 1) R (by omega) (by omega)]
      exact ((rq_head hQ (l := 2) (eis (x := 1) (y := 0) rfl (by omega) (by omega)) rfl
        (far _ _ (by omega))).trans
        (rq_rot hQ rfl (far _ _ (by omega)) (boxI_dir2.mpr (by omega)))).symm
    | succ n ih =>
      rintro b hn hb
      rw [← ih (b - 1) (by omega) (by omega)]
      exact Iff.symm (rq_side hQ (k₁ := 2) (k₂ := 3) (eis (x := 0) (y := 1) rfl (by omega) (by omega))
        rfl rfl (far _ _ (by omega)) (boxI_dir2.mpr (by omega)) (boxI_dir3.mpr (by omega)))
  have top : ∀ (n : ℕ) (a : ℤ), n ≤ 2 * R + 1 → a = R + 1 - n →
      (Q (⟨a, R + 1⟩, 3) ↔ Q (⟨-(R : ℤ) - 1, -(R : ℤ) - 1⟩, 0)) := by
    intro n
    induction n with
    | zero =>
      rintro a - ha
      rw [← right (2 * R + 1) R (by omega) (by omega)]
      exact (rq_head hQ (k := 1) (l := 3) (eis (x := 0) (y := 1) rfl (by omega) (by omega)) rfl
        (far _ _ (by omega))).symm
    | succ n ih =>
      rintro a hn ha
      rw [← ih (a + 1) (by omega) (by omega)]
      exact Iff.symm (rq_side hQ (k₁ := 4) (k₂ := 5) (eis (x := -1) (y := 0) rfl (by omega) (by omega))
        rfl rfl (far _ _ (by omega)) (boxI_dir4.mpr (by omega)) (boxI_dir5.mpr (by omega)))
  have left : ∀ (n : ℕ) (b : ℤ), n ≤ 2 * R + 1 → b = R + 1 - n →
      (Q (⟨-(R : ℤ) - 1, b⟩, 4) ↔ Q (⟨-(R : ℤ) - 1, -(R : ℤ) - 1⟩, 0)) := by
    intro n
    induction n with
    | zero =>
      rintro b - hb
      rw [← top (2 * R + 1) (-(R : ℤ)) (by omega) (by omega)]
      exact ((rq_head hQ (l := 5) (eis (x := -1) (y := 0) rfl (by omega) (by omega)) rfl
        (far _ _ (by omega))).trans
        (rq_rot hQ rfl (far _ _ (by omega)) (boxI_dir5.mpr (by omega)))).symm
    | succ n ih =>
      rintro b hn hb
      rw [← ih (b + 1) (by omega) (by omega)]
      exact Iff.symm (rq_side hQ (k₁ := 5) (k₂ := 0) (eis (x := 0) (y := -1) rfl (by omega) (by omega))
        rfl rfl (far _ _ (by omega)) (boxI_dir5.mpr (by omega)) (boxI_dir0.mpr (by omega)))
  obtain ⟨⟨a, b⟩, k⟩ := p
  rcases dir_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [boxM_dir0] at hp; rw [boxI_dir0] at hI
    obtain rfl : b = -(R : ℤ) - 1 := by omega
    exact bot (a + R + 1).toNat a (by omega) (by omega)
  · rw [boxM_dir1] at hp; rw [boxI_dir1] at hI
    obtain rfl : a = R + 1 := by omega
    exact right (b + R + 1).toNat b (by omega) (by omega)
  · rw [boxM_dir2] at hp; rw [boxI_dir2] at hI; omega
  · rw [boxM_dir3] at hp; rw [boxI_dir3] at hI
    obtain rfl : b = R + 1 := by omega
    exact top (R + 1 - a).toNat a (by omega) (by omega)
  · rw [boxM_dir4] at hp; rw [boxI_dir4] at hI
    obtain rfl : a = -(R : ℤ) - 1 := by omega
    exact left (R + 1 - b).toNat b (by omega) (by omega)
  · rw [boxM_dir5] at hp; rw [boxI_dir5] at hI; omega
section Glued
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  {P : PhysicalDisk V_phys D_phys}
lemma far_patch {z : Eisenstein} {k : ZMod 6} (h : ((z, k) : LDart) ∉ boxN P.threshold)
    (k' : ZMod 6) : ((z, k') : LDart) ∉ P.patchDarts := fun h' => h (boxN_dir (patch_boxN h'))
lemma stdRev_far {p : LDart} (h : p ∉ boxN P.threshold) : stdRev p ∉ P.patchDarts := by
  obtain ⟨z, k⟩ := p
  intro hp
  have h1 : stdFnext (stdRev (z, k)) = (z, k - 1) := by
    have h1 : stdRev (stdFnext.symm (z, k - 1)) = (z, k - 1 + 1) := stdVrot_eq (z, k - 1)
    rw [sub_add_cancel] at h1
    rw [← h1, stdRev_stdRev, Equiv.apply_symm_apply]
  have h2 := P.patch_fnext _ hp
  rw [h1] at h2
  exact far_patch h _ h2
lemma liftN_sub (d : P.GluedD) (h : d ∈ liftD P (boxN P.threshold)) :
    d ∈ liftD P (boxI P.threshold) := by
  rcases d with d | ⟨p, hp⟩
  · exact inl_mem_liftD d
  · rw [inr_mem_liftD] at h ⊢; exact boxN_sub_boxI p h
lemma liftI_rev (d : P.GluedD) (h : d ∈ liftD P (boxI P.threshold)) :
    P.gluedRev d ∈ liftD P (boxI P.threshold) := by
  rw [mem_liftI_iff] at h ⊢
  exact ⟨h.2, by rw [show P.gluedRev (P.gluedRev d) = d from P.gluedRevFun_invol d]; exact h.1⟩
variable (P) (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
    ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
lemma vrot_inr {z : Eisenstein} {k : ZMod 6} (h : ((z, k) : LDart) ∉ P.patchDarts)
    (h' : ((z, k + 1) : LDart) ∉ P.patchDarts) :
    ((PhysicalDisk.gluedTriangulation P hvrot)).vrot (Sum.inr ⟨(z, k), h⟩) = Sum.inr ⟨(z, k + 1), h'⟩ := by
  apply ((PhysicalDisk.gluedTriangulation P hvrot)).rev.injective
  have hs : stdRev (z, k + 1) = stdFnext (stdFnext (z, k)) := by
    have h1 : stdRev (stdFnext.symm (z, k)) = (z, k + 1) := stdVrot_eq (z, k)
    rw [← h1, stdRev_stdRev]
    exact stdLattice.fnext_symm_eq (z, k)
  have hn : stdRev (z, k + 1) ∉ P.patchDarts := fun hp => h (by
    have := P.patch_fnext _ hp
    rwa [hs, show stdFnext (stdFnext (stdFnext (z, k))) = (z, k) from
      stdLattice.fnext_cube (z, k)] at this)
  have h1 : ((PhysicalDisk.gluedTriangulation P hvrot)).rev (((PhysicalDisk.gluedTriangulation P hvrot)).vrot (Sum.inr ⟨(z, k), h⟩)) =
      ((PhysicalDisk.gluedTriangulation P hvrot)).fnext (((PhysicalDisk.gluedTriangulation P hvrot)).fnext (Sum.inr ⟨(z, k), h⟩)) := by
    rw [DartTriangulation.vrot_apply, ((PhysicalDisk.gluedTriangulation P hvrot)).rev_rev, ((PhysicalDisk.gluedTriangulation P hvrot)).fnext_symm_eq]
  rw [h1]
  refine Eq.trans ?_ (gluedRev_inr h' hn).symm
  exact congrArg Sum.inr (Subtype.ext hs.symm)
lemma not_liftN {d : P.GluedD} (h : d ∉ liftD P (boxN P.threshold)) :
    ∃ z k, ∃ hp : ((z, k) : LDart) ∉ P.patchDarts,
      d = Sum.inr ⟨(z, k), hp⟩ ∧ ((z, k) : LDart) ∉ boxN P.threshold := by
  rcases d with d | ⟨⟨z, k⟩, hp⟩
  · exact absurd (inl_mem_liftD d) h
  · rw [inr_mem_liftD] at h; exact ⟨z, k, hp, rfl, h⟩
lemma vrot_far {d : P.GluedD} (h : d ∉ liftD P (boxN P.threshold)) :
    ((PhysicalDisk.gluedTriangulation P hvrot)).vrot d ∉ liftD P (boxN P.threshold) := by
  obtain ⟨z, k, hp, rfl, hf⟩ := not_liftN P h
  rw [vrot_inr P hvrot hp (far_patch hf _), inr_mem_liftD]
  exact fun h => hf (boxN_dir h)
lemma vrot_near {d : P.GluedD} (h : d ∈ liftD P (boxN P.threshold)) :
    ((PhysicalDisk.gluedTriangulation P hvrot)).vrot d ∈ liftD P (boxN P.threshold) := by
  by_contra hn
  obtain ⟨z, k, hp, e, hf⟩ := not_liftN P hn
  have h1 : ((PhysicalDisk.gluedTriangulation P hvrot)).vrot (Sum.inr ⟨(z, k - 1), far_patch hf _⟩) = Sum.inr ⟨(z, k), hp⟩ := by
    have := vrot_inr P hvrot (far_patch hf (k - 1)) (far_patch hf (k - 1 + 1))
    simpa only [sub_add_cancel] using this
  have h2 := ((PhysicalDisk.gluedTriangulation P hvrot)).vrot.injective (e.trans h1.symm)
  rw [h2, inr_mem_liftD] at h
  exact hf (boxN_dir h)
lemma far_deg {d : P.GluedD} (h : d ∉ liftD P (boxN P.threshold)) :
    ((PhysicalDisk.gluedTriangulation P hvrot)).deg (((PhysicalDisk.gluedTriangulation P hvrot)).tail d) = 6 := by
  obtain ⟨z, k, hp, rfl, hf⟩ := not_liftN P h
  have hit : ∀ n : ℕ, (((PhysicalDisk.gluedTriangulation P hvrot)).vrot ^[n]) (Sum.inr ⟨(z, k), hp⟩) =
      Sum.inr ⟨(z, k + n), far_patch hf _⟩ := by
    intro n
    induction n with
    | zero => exact congrArg Sum.inr (Subtype.ext (by simp))
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, vrot_inr P hvrot _ (far_patch hf _)]
      exact congrArg Sum.inr (Subtype.ext (by push_cast; rw [add_assoc]))
  rw [deg_eq_minimalPeriod]
  set m := Function.minimalPeriod ((PhysicalDisk.gluedTriangulation P hvrot)).vrot (Sum.inr ⟨(z, k), hp⟩) with hm
  have hz : ∀ n : ℕ, (((PhysicalDisk.gluedTriangulation P hvrot)).vrot ^[n]) (Sum.inr ⟨(z, k), hp⟩) = Sum.inr ⟨(z, k), hp⟩ ↔
      (n : ZMod 6) = 0 := fun n => by
    rw [hit]
    constructor
    · intro e
      have := congrArg (fun x : LDart => x.2) (congrArg Subtype.val (Sum.inr.inj e))
      simpa using this
    · intro e
      exact congrArg Sum.inr (Subtype.ext (by simp [e]))
  have h6 : m ∣ 6 := Function.IsPeriodicPt.minimalPeriod_dvd ((hz 6).mpr (by decide))
  have h0 : 6 ∣ m := (ZMod.natCast_eq_zero_iff m 6).mp ((hz m).mp Function.iterate_minimalPeriod)
  exact Nat.dvd_antisymm h6 h0
variable {P} in
lemma far_edge {d : P.GluedD} (h : d ∉ liftD P (boxI P.threshold)) :
    ∃ p, ∃ hp : p ∉ P.patchDarts, ∃ hr : stdRev p ∉ P.patchDarts, d = Sum.inr ⟨p, hp⟩ ∧
      P.gluedRev d = Sum.inr ⟨stdRev p, hr⟩ ∧ p ∉ boxN P.threshold ∧
      stdRev p ∉ boxN P.threshold := by
  rcases d with d | ⟨p, hp⟩
  · exact absurd (inl_mem_liftD d) h
  · rw [inr_mem_liftD] at h
    have h2 : stdRev p ∉ boxI P.threshold := fun h' => h (by
      have := boxI_rev h'; rwa [stdRev_stdRev] at this)
    have hr : stdRev p ∉ P.patchDarts := fun h' => h2 (patch_boxI h')
    exact ⟨p, hp, hr, rfl, gluedRev_inr hp hr, fun h' => h (boxN_sub_boxI p h'),
      fun h' => h2 (boxN_sub_boxI _ h')⟩
end Glued
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Flows
variable {V D : Type*} {T : DartTriangulation V D}
def SStep (T : DartTriangulation V D) (S : Finset D) (u v : V) : Prop :=
  ∃ d ∈ S, T.tail d = u ∧ T.head d = v
variable {V D : Type*} {T : DartTriangulation V D} [DecidableEq V] [DecidableEq D]
lemma exists_flow {A : Type*} [AddCommGroup A] {S : Finset D} (hS : ∀ d ∈ S, T.rev d ∈ S)
    {u v : V} (h : Relation.ReflTransGen (SStep T S) u v) (m : A) :
    ∃ β : D → A, (∀ d, β (T.rev d) = -β d) ∧ (∀ d, d ∉ S → β d = 0) ∧
      ∀ w, ∑ d ∈ T.dartFiber w, β d = (if v = w then m else 0) - (if u = w then m else 0) := by
  induction h with
  | refl => exact ⟨fun _ => 0, fun _ => neg_zero.symm, fun _ _ => rfl, fun w => by simp⟩
  | tail _ h ih =>
    obtain ⟨β, h1, h2, h3⟩ := ih
    obtain ⟨e, he, rfl, rfl⟩ := h
    let γ : D → A := fun d => (if d = T.rev e then m else 0) - (if d = e then m else 0)
    refine ⟨fun d => β d + γ d, fun d => ?_, fun d hd => ?_, fun w => ?_⟩
    · have e1 : (T.rev d = T.rev e) ↔ d = e := T.rev.injective.eq_iff
      have e2 : (T.rev d = e) ↔ d = T.rev e :=
        ⟨fun h => by rw [← h, T.rev_rev], fun h => by rw [h, T.rev_rev]⟩
      simp only [γ, h1, e1, e2]; abel
    · have e1 : d ≠ e := fun h => hd (h ▸ he)
      have e2 : d ≠ T.rev e := fun h => hd (h ▸ hS e he)
      simp only [γ, h2 d hd, if_neg e1, if_neg e2]; abel
    · rw [Finset.sum_add_distrib, h3]
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_ite_eq', DartTriangulation.mem_dartFiber]
      change _ + ((if T.head e = w then m else 0) - _) = _
      abel
lemma exists_flow_sum {A : Type*} [AddCommGroup A] {S : Finset D} (hS : ∀ d ∈ S, T.rev d ∈ S)
    {u : V} {U : Finset V} (h : ∀ v ∈ U, Relation.ReflTransGen (SStep T S) u v) (f : V → A)
    (hf : ∀ v, v ∉ U → f v = 0) (h0 : ∑ v ∈ U, f v = 0) :
    ∃ β : D → A, (∀ d, β (T.rev d) = -β d) ∧ (∀ d, d ∉ S → β d = 0) ∧
      ∀ w, ∑ d ∈ T.dartFiber w, β d = f w := by
  have key : ∀ U' ⊆ U, ∃ β : D → A, (∀ d, β (T.rev d) = -β d) ∧ (∀ d, d ∉ S → β d = 0) ∧
      ∀ w, ∑ d ∈ T.dartFiber w, β d =
        (if w ∈ U' then f w else 0) - (if u = w then ∑ v ∈ U', f v else 0) := by
    intro U'
    induction U' using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => 0, fun _ => neg_zero.symm, fun _ _ => rfl, fun w => by simp⟩
    | insert v U' hv ih =>
      intro hU
      obtain ⟨β, h1, h2, h3⟩ := ih fun x hx => hU (Finset.mem_insert_of_mem hx)
      obtain ⟨γ, g1, g2, g3⟩ := exists_flow hS (h v (hU (Finset.mem_insert_self _ _))) (f v)
      refine ⟨fun d => γ d + β d, fun d => by change _ + _ = -(_ + _); rw [h1, g1]; abel,
        fun d hd => by change _ + _ = _; rw [h2 d hd, g2 d hd, add_zero], fun w => ?_⟩
      rw [Finset.sum_add_distrib, h3, g3, Finset.sum_insert hv]
      by_cases e1 : v = w
      · subst e1
        rw [if_pos rfl, if_neg hv, if_pos (Finset.mem_insert_self _ _)]
        by_cases e2 : u = v
        · rw [if_pos e2, if_pos e2, if_pos e2]; abel
        · rw [if_neg e2, if_neg e2, if_neg e2]; abel
      · have : (w ∈ insert v U') ↔ w ∈ U' := by
          rw [Finset.mem_insert]; exact ⟨fun h => h.resolve_left fun h => e1 h.symm, Or.inr⟩
        simp only [this, if_neg e1]
        by_cases e2 : u = w
        · rw [if_pos e2, if_pos e2, if_pos e2]; abel
        · rw [if_neg e2, if_neg e2, if_neg e2]; abel
  obtain ⟨β, h1, h2, h3⟩ := key U subset_rfl
  refine ⟨β, h1, h2, fun w => ?_⟩
  rw [h3, h0]
  split_ifs with h4 <;> simp [hf w, *]
omit [DecidableEq V] in
lemma exists_half (T : DartTriangulation V D) (S : Finset D) :
    ∃ Q ⊆ S, (∀ d ∈ Q, T.rev d ∉ Q) ∧ ∀ d ∈ S, d ∈ Q ∨ T.rev d ∈ Q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simp, by simp⟩
  | insert a S _ ih =>
    obtain ⟨Q, h1, h2, h3⟩ := ih
    by_cases h : a ∈ Q ∨ T.rev a ∈ Q
    · refine ⟨Q, h1.trans (Finset.subset_insert _ _), h2, fun d hd => ?_⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact h
      · exact h3 d hd
    · push Not at h
      refine ⟨insert a Q, Finset.insert_subset_insert _ h1, fun d hd hr => ?_, fun d hd => ?_⟩
      · rcases Finset.mem_insert.mp hd with rfl | hd <;> rcases Finset.mem_insert.mp hr with hr | hr
        · exact T.rev_ne _ hr
        · exact h.2 hr
        · exact h.2 (by rw [← hr, T.rev_rev]; exact hd)
        · exact h2 d hd hr
      · rcases Finset.mem_insert.mp hd with rfl | hd
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact (h3 d hd).imp (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)
omit [DecidableEq D] in
lemma sum_tails {A : Type*} [AddCommGroup A] {S : Finset D} {U : Finset V}
    (hU : ∀ d ∈ S, T.tail d ∈ U) (f : D → A) (hf : ∀ d, d ∉ S → f d = 0) :
    ∑ v ∈ U, ∑ d ∈ T.dartFiber v, f d = ∑ d ∈ S, f d := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hU]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine (Finset.sum_subset_zero_on_sdiff (fun d hd => ?_) (fun d hd => ?_) fun _ _ => rfl).symm
  · exact (DartTriangulation.mem_dartFiber _).mpr (Finset.mem_filter.mp hd).2
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hd
    exact hf d fun h => h2 (Finset.mem_filter.mpr ⟨h, (DartTriangulation.mem_dartFiber _).mp h1⟩)
omit [DecidableEq V] in
lemma exists_connected (hc : IsConnected T) (u : V) (U : Finset V) :
    ∃ E : Finset D, (∀ d ∈ E, T.rev d ∈ E) ∧ ∀ v ∈ U, Relation.ReflTransGen (SStep T E) u v := by
  have mono : ∀ E F : Finset D, E ⊆ F → ∀ a b, Relation.ReflTransGen (SStep T E) a b →
      Relation.ReflTransGen (SStep T F) a b := fun E F h a b hab =>
    Relation.ReflTransGen.mono (fun _ _ ⟨d, hd, e⟩ => ⟨d, h hd, e⟩) a b hab
  have one : ∀ v, ∃ E : Finset D, (∀ d ∈ E, T.rev d ∈ E) ∧
      Relation.ReflTransGen (SStep T E) u v := fun v => by
    induction hc u v with
    | refl => exact ⟨∅, by simp, .refl⟩
    | tail _ h ih =>
      obtain ⟨E, hE, ih⟩ := ih
      obtain ⟨e, rfl, rfl⟩ := h
      refine ⟨{e, T.rev e} ∪ E, fun d hd => ?_,
        (mono _ _ Finset.subset_union_right _ _ ih).tail ⟨e, by simp, rfl, rfl⟩⟩
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      rcases hd with (rfl | rfl) | hd
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl (T.rev_rev _))
      · exact Or.inr (hE d hd)
  choose E hE h using one
  refine ⟨U.biUnion E, fun d hd => ?_, fun v hv =>
    mono _ _ (Finset.subset_biUnion_of_mem E hv) _ _ (h v)⟩
  obtain ⟨v, hv, hd⟩ := Finset.mem_biUnion.mp hd
  exact Finset.mem_biUnion.mpr ⟨v, hv, hE v d hd⟩
end Flows
section Glued
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  (P : PhysicalDisk V_phys D_phys)
  (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
    ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
abbrev enlarge (R : ℕ) (hR : P.threshold ≤ R) : PhysicalDisk V_phys D_phys :=
  { P with
    threshold := R
    patch_sub_stdTriangle := fun r hr => P.patch_sub_stdTriangle r (hR.trans hr)
    patch_disj_bdy := fun r hr => P.patch_disj_bdy r (hR.trans hr) }
lemma boxN_mono {R S : ℕ} (h : R ≤ S) {p : LDart} (hp : p ∈ boxN R) : p ∈ boxN S := by
  obtain ⟨⟨a, b⟩, k⟩ := p
  rw [mem_boxN] at hp ⊢; omega
variable {P} in
lemma liftN_mono {R S : ℕ} (h : R ≤ S) {d : P.GluedD} (hd : d ∈ liftD P (boxN R)) :
    d ∈ liftD P (boxN S) := by
  rcases d with d | ⟨p, hp⟩
  · exact inl_mem_liftD d
  · rw [inr_mem_liftD] at hd ⊢; exact boxN_mono h hd
lemma exists_box (S : Finset P.GluedD) :
    ∃ R, P.threshold ≤ R ∧ ∀ d ∈ S, d ∈ liftD P (boxN R) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_, le_rfl, by simp⟩
  | insert d S _ ih =>
    obtain ⟨R, hR, h⟩ := ih
    obtain ⟨R', hd⟩ : ∃ R', d ∈ liftD P (boxN R') := by
      rcases d with d | ⟨⟨⟨a, b⟩, k⟩, hp⟩
      · exact ⟨0, inl_mem_liftD d⟩
      · refine ⟨a.natAbs + b.natAbs, (inr_mem_liftD hp).mpr (mem_boxN.mpr ?_)⟩
        constructor <;> constructor <;> omega
    refine ⟨max R R', hR.trans (le_max_left _ _), fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact liftN_mono (le_max_right _ _) hd
    · exact liftN_mono (le_max_left _ _) (h x hx)
noncomputable def nearV : Finset P.GluedV := (liftD P (boxN P.threshold)).image P.gluedTail
include hvrot in
lemma mem_nearV {d : P.GluedD} :
    P.gluedTail d ∈ nearV P ↔ d ∈ liftD P (boxN P.threshold) := by
  refine ⟨fun h => ?_, fun h => Finset.mem_image_of_mem _ h⟩
  obtain ⟨e, he, het⟩ := Finset.mem_image.mp h
  obtain ⟨n, hn⟩ := hvrot e d het
  have : ∀ n : ℕ, ((((PhysicalDisk.gluedTriangulation P hvrot)).vrot) ^[n]) e ∈ liftD P (boxN P.threshold) := by
    intro n
    induction n with
    | zero => exact he
    | succ n ih => rw [Function.iterate_succ_apply']; exact vrot_near P hvrot ih
  exact hn ▸ this n
lemma nearV_card (coreV : Finset P.GluedV) (hreg : ∀ v, v ∉ coreV → ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0)
    (hsum : ∑ v ∈ coreV, ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0) :
    6 * (nearV P).card = (liftD P (boxN P.threshold)).card := by
  classical
  have h1 : (liftD P (boxN P.threshold)).card = ∑ v ∈ nearV P, ((PhysicalDisk.gluedTriangulation P hvrot)).deg v := by
    rw [Finset.card_eq_sum_card_image P.gluedTail]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold DartTriangulation.deg
    congr 1
    ext d
    rw [Finset.mem_filter, DartTriangulation.mem_dartFiber]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rename_i hv
      rw [← h] at hv
      exact (mem_nearV P hvrot).mp hv
  have hfar : ∀ v, v ∉ nearV P → ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0 := fun v hv => by
    obtain ⟨d, rfl⟩ := ((PhysicalDisk.gluedTriangulation P hvrot)).nonempty_fiber v
    have := far_deg P hvrot fun h => hv (Finset.mem_image_of_mem _ h)
    unfold DartTriangulation.defect
    omega
  have h2 : ∑ v ∈ nearV P, ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0 := by
    rw [← hsum, Finset.sum_subset Finset.subset_union_left fun v _ hv => hfar v hv,
      Finset.sum_subset (Finset.subset_union_right (s₁ := nearV P)) fun v _ hv => hreg v hv]
  have h3 : ∑ v ∈ nearV P, ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = (∑ v ∈ nearV P, ((PhysicalDisk.gluedTriangulation P hvrot)).deg v : ℕ) - 6 * (nearV P).card := by
    unfold DartTriangulation.defect
    rw [Finset.sum_sub_distrib]; simp [mul_comm]
  omega
include hvrot in
theorem exact_near (hcon : IsConnected ((PhysicalDisk.gluedTriangulation P hvrot))) (coreV : Finset P.GluedV)
    (hreg : ∀ v, v ∉ coreV → ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0) (hsum : ∑ v ∈ coreV, ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0)
    (c : P.GluedD → ℤ) (hbox : ∀ d, c d ≠ 0 → d ∈ liftD P (boxN P.threshold))
    (hanti : ∀ d, c (P.gluedRev d) = -c d) (hdiv : ∀ v, ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, c d = 0) :
    ∃ h : P.GluedD → ℤ, (Function.support h).Finite ∧ (∀ d, h (P.gluedFnext d) = h d) ∧
      ∀ d, h (P.gluedRev d) = h d + c d := by
  classical
  have hrr : ∀ d, P.gluedRev (P.gluedRev d) = d := fun d => P.gluedRevFun_invol d
  set N := liftD P (boxN P.threshold) with hN
  set I := liftD P (boxI P.threshold) with hI
  set M := liftD P (boxM P.threshold) with hM
  have hcN : ∀ d, d ∉ I → c d = 0 := fun d hd => by
    by_contra h; exact hd (liftN_sub d (hbox d h))
  let Fc := Eig P.gluedFnext 1 M
  let Ed := Eig P.gluedRev (-1) I
  have irev : ∀ d, d ∉ I → P.gluedRev d ∉ I := fun d hd h => hd (by
    have := liftI_rev _ h; rwa [hrr] at this)
  let δ : Fc →ₗ[ℂ] Ed :=
    { toFun := fun F => ⟨fun d => if d ∈ I then F.1 (P.gluedRev d) - F.1 d else 0,
        fun d hd => if_neg hd, fun d => by
          dsimp only
          by_cases h : d ∈ I
          · rw [if_pos h, if_pos (liftI_rev d h), hrr]; ring
          · rw [if_neg h, if_neg (irev d h), mul_zero]⟩
      map_add' := fun F G => Subtype.ext (funext fun d => by
        simp only [Submodule.coe_add, Pi.add_apply]; split_ifs <;> ring)
      map_smul' := fun r F => Subtype.ext (funext fun d => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring) }
  let ρ : (nearV P → ℂ) →ₗ[ℂ] Module.Dual ℂ Ed :=
    LinearMap.mk₂ ℂ (fun a e => ∑ d ∈ N.attach,
        a ⟨P.gluedTail d.1, Finset.mem_image_of_mem _ d.2⟩ * e.1 d.1)
      (fun a b e => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun r a e => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
      (fun a e f => by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun r a e => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm])
  let A : (nearV P → ℂ) → P.GluedV → ℂ := fun a v => if h : v ∈ nearV P then a ⟨v, h⟩ else 0
  have ρval : ∀ a (e : Ed), ρ a e = ∑ d ∈ N, A a (P.gluedTail d) * e.1 d := fun a e => by
    change ∑ d ∈ N.attach, _ = _
    rw [← Finset.sum_attach N]
    exact Finset.sum_congr rfl fun d _ => by
      simp only [A, dif_pos (show P.gluedTail d.1 ∈ nearV P from Finset.mem_image_of_mem _ d.2)]
  have htail : ∀ d, P.gluedTail (((PhysicalDisk.gluedTriangulation P hvrot)).vrot d) = P.gluedTail d := ((PhysicalDisk.gluedTriangulation P hvrot)).tail_vrot
  have hfar : ((⟨-(P.threshold : ℤ) - 3, 0⟩, 0) : LDart) ∉ boxM P.threshold := by
    rw [boxM_dir0]; omega
  let d₀ : P.GluedD := Sum.inr ⟨_, fun h => hfar (patch_boxM h)⟩
  have hd₀M : d₀ ∉ M := by rw [hM, inr_mem_liftD]; exact hfar
  have ext : ∀ F : Fc, (∀ d, d ∉ N → (δ F).1 d = 0) → ∃ (C : ℂ) (G : P.GluedD → ℂ),
      (∀ d, d ∉ M → G d = C) ∧ (∀ d ∈ M, G d = F.1 d) ∧ (∀ d, G (P.gluedFnext d) = G d) ∧
      ∀ d, G (P.gluedRev d) = G d + (δ F).1 d := by
    intro F hF
    have Ff : ∀ d, F.1 (P.gluedFnext d) = F.1 d := fun d => by rw [F.2.2, one_mul]
    have hbase : ((⟨-(P.threshold : ℤ) - 1, -(P.threshold : ℤ) - 1⟩, 0) : LDart) ∉
        boxN P.threshold := by rw [mem_boxN]; omega
    set C : ℂ := F.1 (Sum.inr ⟨_, fun h => hbase (patch_boxN h)⟩) with hC
    have hrel : RingRel P.threshold fun p => ∀ h : p ∉ P.patchDarts,
        F.1 (Sum.inr ⟨p, h⟩) = C := by
      have step : ∀ p : LDart, (∀ h : p ∉ P.patchDarts, F.1 (Sum.inr ⟨p, h⟩) = C) →
          ∀ h : stdFnext p ∉ P.patchDarts, F.1 (Sum.inr ⟨stdFnext p, h⟩) = C := by
        intro p hp h
        have hp' : p ∉ P.patchDarts := fun h' => h (P.patch_fnext p h')
        exact (Ff (Sum.inr ⟨p, hp'⟩)).trans (hp hp')
      refine ⟨fun p => ⟨step p, fun h => ?_⟩, fun p hf hpI => ?_⟩
      · have := step _ (step _ h)
        rwa [show stdFnext (stdFnext (stdFnext p)) = p from stdLattice.fnext_cube p] at this
      · have hp : p ∉ P.patchDarts := fun h => hf (patch_boxN h)
        have hr := stdRev_far hf
        have he := hF (Sum.inr ⟨p, hp⟩) (by rw [hN, inr_mem_liftD]; exact hf)
        change (if _ then _ else _) = _ at he
        rw [if_pos (by rw [hI, inr_mem_liftD]; exact hpI), gluedRev_inr hp hr, sub_eq_zero] at he
        exact ⟨fun h _ => he.symm.trans (h hr), fun h _ => he.trans (h hp)⟩
    let G : P.GluedD → ℂ := fun d => if d ∈ M then F.1 d else C
    have hring : ∀ p (h : p ∉ P.patchDarts), p ∉ boxI P.threshold → G (Sum.inr ⟨p, h⟩) = C := by
      intro p h hpI
      by_cases hm : p ∈ boxM P.threshold
      · exact (if_pos (by rw [hM, inr_mem_liftD]; exact hm)).trans
          ((ring_link hrel p hm hpI).mpr (fun _ => rfl) h)
      · exact if_neg (by rw [hM, inr_mem_liftD]; exact hm)
    refine ⟨C, G, fun d hd => if_neg hd, fun d hd => if_pos hd, fun d => ?_, fun d => ?_⟩
    · by_cases h : d ∈ M
      · exact (if_pos (liftM_fnext P d h)).trans ((Ff d).trans (if_pos h).symm)
      · exact (if_neg (notMem_of_invariant (σ := P.gluedFnext) (liftM_fnext P) h)).trans
          (if_neg h).symm
    · by_cases h : d ∈ I
      · obtain ⟨h1, h2⟩ := (mem_liftI_iff d).mp h
        change (if _ then _ else _) = (if _ then _ else _) + (if _ then _ else _)
        rw [if_pos h1, if_pos h2, if_pos h]; ring
      · obtain ⟨p, hp, hr, rfl, e, -, -⟩ := far_edge h
        rw [inr_mem_liftD] at h
        have h' : stdRev p ∉ boxI P.threshold := fun h' => h (by
          have := boxI_rev h'; rwa [stdRev_stdRev] at this)
        have z : (δ F).1 (Sum.inr ⟨p, hp⟩) = 0 := (δ F).2.1 _ (by rw [inr_mem_liftD]; exact h)
        rw [z, add_zero, e, hring p hp h, hring _ hr h']
  have const : ∀ {Q : P.GluedD → Prop}, (∀ d, Q d → Q (P.gluedFnext d)) →
      (∀ d, Q d → Q (P.gluedRev d)) → Q d₀ → ∀ d, Q d := fun hf hr h0 d =>
    hcon.all_darts (fun d h => by
      rw [DartTriangulation.vrot_apply, DartTriangulation.fnext_symm_eq]
      exact hr _ (hf _ (hf _ h))) hr h0 d
  have hker : Module.finrank ℂ (LinearMap.ker δ) ≤ 1 := by
    let one : Fc := ⟨fun d => if d ∈ M then 1 else 0, fun d hd => if_neg hd, fun d => by
      dsimp only
      by_cases h : d ∈ M
      · rw [if_pos h, if_pos (liftM_fnext P d h), one_mul]
      · rw [if_neg h, if_neg (notMem_of_invariant (σ := P.gluedFnext) (liftM_fnext P) h),
          mul_zero]⟩
    refine (Submodule.finrank_mono (show LinearMap.ker δ ≤ Submodule.span ℂ {one} from
      fun F hF => ?_)).trans ((finrank_span_le_card ({one} : Set Fc)).trans (by simp))
    have h0 : ∀ d, (δ F).1 d = 0 := fun d => by rw [LinearMap.mem_ker.mp hF]; rfl
    obtain ⟨C, G, h1, h2, h3, h4⟩ := ext F fun d _ => h0 d
    have hG : ∀ d, G d = C := const (fun d h => (h3 d).trans h)
      (fun d h => by rw [h4, h0, add_zero, h]) (h1 _ hd₀M)
    refine Submodule.mem_span_singleton.mpr ⟨C, Subtype.ext (funext fun d => ?_)⟩
    change C * (if d ∈ M then (1 : ℂ) else 0) = F.1 d
    by_cases h : d ∈ M
    · rw [if_pos h, mul_one, ← h2 d h, hG]
    · rw [if_neg h, mul_zero, F.2.1 d h]
  have hρ : Function.Injective ρ := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    let B : P.GluedD → ℂ := fun d => if d ∈ N then A a (P.gluedTail d) else 0
    have hB : ∀ d, B (P.gluedRev d) = B d := fun d => by
      by_cases h : d ∈ I
      · have he : (fun x => ind (P.gluedRev d) x - ind d x) ∈ Ed := by
          refine ⟨fun x hx => ?_, fun x => ?_⟩
          · have h1 : x ≠ d := fun e => hx (e ▸ h)
            have h2 : x ≠ P.gluedRev d := fun e => hx (e ▸ liftI_rev d h)
            simp only [ind, if_neg h1, if_neg h2, sub_zero]
          · have h1 : P.gluedRev x = d ↔ x = P.gluedRev d :=
              ⟨fun e => by rw [← e, hrr], fun e => by rw [e, hrr]⟩
            simp only [ind, h1, P.gluedRev.injective.eq_iff]; ring
        have h0 : ρ a ⟨_, he⟩ = 0 := by rw [ha]; rfl
        rw [ρval] at h0
        simp only [mul_sub, Finset.sum_sub_distrib, ind, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', sub_eq_zero] at h0
        exact h0
      · have h1 : d ∉ N := fun e => h (liftN_sub d e)
        have h2 : P.gluedRev d ∉ N := fun e => irev d h (liftN_sub _ e)
        exact (if_neg h2).trans (if_neg h1).symm
    have hBv : ∀ d, B (((PhysicalDisk.gluedTriangulation P hvrot)).vrot d) = B d := fun d => by
      by_cases h : d ∈ N
      · exact (if_pos (vrot_near P hvrot h)).trans
          ((congrArg (A a) (htail d)).trans (if_pos h).symm)
      · exact (if_neg (vrot_far P hvrot h)).trans (if_neg h).symm
    have hB0 : ∀ d, B d = 0 := hcon.all_darts (Q := fun d => B d = 0)
      (fun d h => (hBv d).trans h) (fun d h => (hB d).trans h)
      (d₀ := d₀) (if_neg fun h => hd₀M ((mem_liftI_iff _).mp (liftN_sub _ h)).1)
    funext ⟨v, hv⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    have := hB0 d
    change (if _ then _ else _) = _ at this
    rwa [if_pos hd, show A a (P.gluedTail d) = a ⟨_, hv⟩ from dif_pos hv] at this
  have hρδ : LinearMap.range δ ≤ (LinearMap.range ρ).dualCoannihilator := by
    rintro _ ⟨F, rfl⟩
    rw [Submodule.mem_dualCoannihilator]
    rintro _ ⟨a, rfl⟩
    rw [ρval]
    have h1 : ∀ d ∈ N, A a (P.gluedTail d) * (δ F).1 d =
        A a (P.gluedTail d) * F.1 (P.gluedRev d) - A a (P.gluedTail d) * F.1 d := fun d hd => by
      change _ * (if _ then _ else _) = _
      rw [if_pos (liftN_sub d hd), mul_sub]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, sub_eq_zero]
    refine (Finset.sum_bij (fun d _ => ((PhysicalDisk.gluedTriangulation P hvrot)).vrot d) (fun d hd => vrot_near P hvrot hd)
      (fun _ _ _ _ h => ((PhysicalDisk.gluedTriangulation P hvrot)).vrot.injective h) (fun d hd => ?_) (fun d _ => ?_)).symm
    · by_contra h
      push Not at h
      have h' := notMem_of_invariant (σ := ((PhysicalDisk.gluedTriangulation P hvrot)).vrot) (S := N)
        (fun x hx => vrot_near P hvrot hx) (x := ((PhysicalDisk.gluedTriangulation P hvrot)).vrot.symm d) (fun hm => h _ hm (by simp))
      rw [Equiv.apply_symm_apply] at h'
      exact h' hd
    · have e : P.gluedRev (((PhysicalDisk.gluedTriangulation P hvrot)).vrot d) = P.gluedFnext (P.gluedFnext d) := by
        change ((PhysicalDisk.gluedTriangulation P hvrot)).rev (((PhysicalDisk.gluedTriangulation P hvrot)).vrot d) = _
        rw [DartTriangulation.vrot_apply, ((PhysicalDisk.gluedTriangulation P hvrot)).rev_rev, ((PhysicalDisk.gluedTriangulation P hvrot)).fnext_symm_eq]; rfl
      rw [htail, e, F.2.2, F.2.2, one_mul, one_mul]
  have hc : (fun d => (c d : ℂ)) ∈ Ed :=
    ⟨fun d hd => by simp only [hcN d hd, Int.cast_zero], fun d => by
      simp only [hanti, Int.cast_neg, neg_one_mul]⟩
  have hcρ : (⟨_, hc⟩ : Ed) ∈ (LinearMap.range ρ).dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    rintro _ ⟨a, rfl⟩
    rw [ρval]
    change ∑ d ∈ N, A a (P.gluedTail d) * (c d : ℂ) = 0
    rw [← Finset.sum_fiberwise_of_maps_to (g := P.gluedTail) (t := nearV P)
      (fun d hd => Finset.mem_image_of_mem _ hd)]
    refine Finset.sum_eq_zero fun v _ => ?_
    have h1 : ∑ d ∈ N.filter (fun d => P.gluedTail d = v), (c d : ℂ) = 0 := by
      have h2 : ∑ d ∈ N.filter (fun d => P.gluedTail d = v), c d =
          ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, c d := by
        refine Finset.sum_subset (fun d hd => ?_) (fun d h1 h2 => ?_)
        · exact (DartTriangulation.mem_dartFiber _).mpr (Finset.mem_filter.mp hd).2
        · by_contra h
          exact h2 (Finset.mem_filter.mpr ⟨hbox d h, (DartTriangulation.mem_dartFiber _).mp h1⟩)
      rw [← Int.cast_sum, h2, hdiv, Int.cast_zero]
    rw [Finset.sum_congr rfl (g := fun d => A a v * (c d : ℂ)) fun d hd => by
      rw [(Finset.mem_filter.mp hd).2], ← Finset.mul_sum, h1, mul_zero]
  have hrange : LinearMap.range δ = (LinearMap.range ρ).dualCoannihilator := by
    refine Submodule.eq_of_le_of_finrank_le hρδ ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker δ
    have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range ρ)
    rw [LinearMap.finrank_range_of_inj hρ, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at h2
    have h3 := nearV_card P hvrot coreV hreg hsum
    have h4 : 3 * Module.finrank ℂ Fc = M.card :=
      finrank_eig _ _ _ (liftM_fnext P) 3 (by norm_num) (fun d _ => ((PhysicalDisk.gluedTriangulation P hvrot)).fnext_cube d)
        (fun d _ i h0 h1 h => by
          obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
          · exact ((PhysicalDisk.gluedTriangulation P hvrot)).fnext_ne d h
          · exact ((PhysicalDisk.gluedTriangulation P hvrot)).fnext_sq_ne d h)
        (one_pow 3)
    have h5 : 2 * Module.finrank ℂ Ed = I.card :=
      finrank_eig _ _ _ liftI_rev 2 (by norm_num) (fun d _ => hrr d)
        (fun d _ i h0 h1 h => by
          obtain rfl : i = 1 := by omega
          exact P.gluedRev_ne d h) (by norm_num)
    have c1 := liftD_card (P := P) patch_boxN
    have c2 := liftD_card (P := P) patch_boxI
    have c3 := liftD_card (P := P) patch_boxM
    rw [boxN_card] at c1
    rw [boxI_card] at c2
    rw [boxM_card] at c3
    rw [← hN] at c1 h3
    rw [← hI] at c2
    rw [← hM] at c3
    ring_nf at c1 c2 c3
    omega
  obtain ⟨F, hF⟩ := (hrange ▸ hcρ : (⟨_, hc⟩ : Ed) ∈ LinearMap.range δ)
  have hδ : ∀ d, (δ F).1 d = c d := fun d => by rw [hF]
  obtain ⟨C, G, h1, -, h3, h4⟩ := ext F fun d hd => by
    rw [hδ, Int.cast_eq_zero]; by_contra h; exact hd (hbox d h)
  have hint : ∀ d, ∃ n : ℤ, G d = C + n := const
    (fun d ⟨n, h⟩ => ⟨n, (h3 d).trans h⟩)
    (fun d ⟨n, h⟩ => ⟨n + c d, by rw [h4, hδ, h, Int.cast_add, add_assoc]⟩)
    ⟨0, by rw [h1 _ hd₀M, Int.cast_zero, add_zero]⟩
  choose h hh using hint
  have inj : ∀ {a b : ℤ}, C + (a : ℂ) = C + (b : ℂ) → a = b := fun e =>
    Int.cast_injective (add_left_cancel e)
  refine ⟨h, M.finite_toSet.subset fun d hd => ?_,
    fun d => inj (by rw [← hh, ← hh, h3]), fun d => inj ?_⟩
  · by_contra hm
    exact hd (inj (by rw [← hh, h1 d hm, Int.cast_zero, add_zero]))
  · rw [← hh, h4, hh d, hδ, Int.cast_add, add_assoc]
lemma enlarge_tail (R : ℕ) (hR : P.threshold ≤ R) : (enlarge P R hR).gluedTail = P.gluedTail := by
  funext d; rcases d with d | d
  · change (enlarge P R hR).embedV _ = P.embedV _
    unfold PhysicalDisk.embedV; rfl
  · rfl
lemma enlarge_fnext (R : ℕ) (hR : P.threshold ≤ R) : (enlarge P R hR).gluedFnext = P.gluedFnext := by
  refine Equiv.ext fun d => ?_
  rcases d with d | d
  · rfl
  · rfl
lemma enlarge_revFun (R : ℕ) (hR : P.threshold ≤ R) (x : P.GluedD) : (enlarge P R hR).gluedRevFun x = P.gluedRevFun x := by
  rcases x with d | p
  · unfold PhysicalDisk.gluedRevFun
    by_cases h : P.isBdy d
    · have h' : (enlarge P R hR).isBdy d := h
      simp only [dif_pos h]
    · have h' : ¬ (enlarge P R hR).isBdy d := h
      simp only [dif_neg h]
  · unfold PhysicalDisk.gluedRevFun
    by_cases h : stdRev p.1 ∈ P.patchDarts
    · have h' : stdRev p.1 ∈ (enlarge P R hR).patchDarts := h
      simp only [dif_pos h]
    · have h' : ¬ stdRev p.1 ∈ (enlarge P R hR).patchDarts := h
      simp only [dif_neg h]
lemma enlarge_rev (R : ℕ) (hR : P.threshold ≤ R) : (enlarge P R hR).gluedRev = P.gluedRev :=
  Equiv.ext fun d => enlarge_revFun P R hR d
lemma tri_ext {V D : Type*} {T T' : DartTriangulation V D} (h1 : T.tail = T'.tail)
    (h2 : T.rev = T'.rev) (h3 : T.fnext = T'.fnext) : T = T' := by
  cases T; cases T'; cases h1; cases h2; cases h3; rfl
lemma enlarge_tri (R : ℕ) (hR : P.threshold ≤ R) :
    ∃ hv', (enlarge P R hR).gluedTriangulation hv' = ((PhysicalDisk.gluedTriangulation P hvrot)) := by
  have hv' : ∀ d₁ d₂ : (enlarge P R hR).GluedD,
      (enlarge P R hR).gluedTail d₁ = (enlarge P R hR).gluedTail d₂ →
      ∃ n : ℕ, (((enlarge P R hR).gluedFnext.symm.trans (enlarge P R hR).gluedRev) ^[n]) d₁ = d₂ := by
    rw [enlarge_tail, enlarge_fnext, enlarge_rev]; exact hvrot
  exact ⟨hv', tri_ext (enlarge_tail P R hR) (enlarge_rev P R hR) (enlarge_fnext P R hR)⟩
def Exact {V D : Type*} (T : DartTriangulation V D) : Prop :=
  ∀ c : D → ℤ, (Function.support c).Finite → (∀ d, c (T.rev d) = -c d) →
    (∀ v, ∑ d ∈ T.dartFiber v, c d = 0) →
    ∃ h : D → ℤ, (Function.support h).Finite ∧ (∀ d, h (T.fnext d) = h d) ∧
      ∀ d, h (T.rev d) = h d + c d
def ExactAt {V D : Type*} (T : DartTriangulation V D) (c : D → ℤ) : Prop :=
  (∀ d, c (T.rev d) = -c d) → (∀ v, ∑ d ∈ T.dartFiber v, c d = 0) →
    ∃ h : D → ℤ, (Function.support h).Finite ∧ (∀ d, h (T.fnext d) = h d) ∧
      ∀ d, h (T.rev d) = h d + c d
structure Tame {V D : Type*} (T : DartTriangulation V D) (coreV : Finset V) : Prop where
  conn : IsConnected T
  reg : ∀ v, v ∉ coreV → T.defect v = 0
  sum : ∑ v ∈ coreV, T.defect v = 0
theorem exact_glued (coreV : Finset P.GluedV) (hT : Tame ((PhysicalDisk.gluedTriangulation P hvrot)) coreV) : Exact ((PhysicalDisk.gluedTriangulation P hvrot)) := by
  intro c hfin
  change ExactAt ((PhysicalDisk.gluedTriangulation P hvrot)) c
  obtain ⟨R, hR, hbox⟩ := exists_box P hfin.toFinset
  obtain ⟨hv', he⟩ := enlarge_tri P hvrot R hR
  have hT' : Tame ((enlarge P R hR).gluedTriangulation hv') coreV := he ▸ hT
  have h : ExactAt ((enlarge P R hR).gluedTriangulation hv') c := fun h1 h2 =>
    exact_near (enlarge P R hR) hv' hT'.conn coreV hT'.reg hT'.sum c
      (fun d hd => hbox d (hfin.mem_toFinset.mpr hd)) h1 h2
  exact he ▸ h
end Glued
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Glued
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  (P : PhysicalDisk V_phys D_phys)
  (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
    ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
structure IsDir {V D : Type*} (T : DartTriangulation V D) (β : D → ZMod 6) (k : D → ZMod 6) :
    Prop where
  fnext : ∀ d, k (T.fnext d) = k d + 2
  rev : ∀ d, k (T.rev d) = k d + 3 + β d
lemma exists_face_dir : ∃ j : P.GluedD → ZMod 6,
    (∀ d, j (P.gluedFnext d) = j d + 2) ∧ ∀ p, j (Sum.inr p) = p.1.2 := by
  classical
  let e : D_phys → ℕ := fun d => Fintype.equivFin D_phys d
  have he : Function.Injective e := Fin.val_injective.comp (Fintype.equivFin D_phys).injective
  let j : D_phys → ZMod 6 := fun d =>
    if e d < e (P.fnext d) ∧ e d < e (P.fnext (P.fnext d)) then 0
    else if e (P.fnext (P.fnext d)) < e d ∧ e (P.fnext (P.fnext d)) < e (P.fnext d) then 2
    else 4
  refine ⟨Sum.elim j fun p => p.1.2, fun d => ?_, fun _ => rfl⟩
  rcases d with d | p
  · change j (P.fnext d) = j d + 2
    have h3 : P.fnext (P.fnext (P.fnext d)) = d := P.fnext_cube d
    have n1 : e d ≠ e (P.fnext d) := fun h => P.fnext_ne d (he h).symm
    have n2 : e d ≠ e (P.fnext (P.fnext d)) := fun h => by
      have := congrArg P.fnext (he h)
      rw [h3] at this
      exact P.fnext_ne d this
    have n3 : e (P.fnext d) ≠ e (P.fnext (P.fnext d)) := fun h =>
      P.fnext_ne (P.fnext d) (he h).symm
    simp only [j, h3]
    split_ifs <;> first | omega | rfl
  · rfl
include hvrot in
theorem exists_dir (hcon : IsConnected ((PhysicalDisk.gluedTriangulation P hvrot))) (coreV : Finset P.GluedV)
    (hreg : ∀ v, v ∉ coreV → ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0) (hsum : ∑ v ∈ coreV, ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0)
    (α : P.GluedD → ℤ) (hfin : (Function.support α).Finite)
    (hv : ∀ v, (((PhysicalDisk.gluedTriangulation P hvrot)).deg v : ZMod 6) =
      ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, ((α d - α (P.gluedRev d) : ℤ) : ZMod 6)) :
    ∃ k, IsDir ((PhysicalDisk.gluedTriangulation P hvrot)) (fun d => ((α d - α (P.gluedRev d) : ℤ) : ZMod 6)) k ∧
      ∃ F : Finset P.GluedD, ∀ p h, Sum.inr ⟨p, h⟩ ∉ F → k (Sum.inr ⟨p, h⟩) = p.2 := by
  classical
  obtain ⟨j, hj, hjr⟩ := exists_face_dir P
  have six : (6 : ZMod 6) = 0 := rfl
  have hrr : ∀ d, P.gluedRev (P.gluedRev d) = d := fun d => P.gluedRevFun_invol d
  set β : P.GluedD → ZMod 6 := fun d => ((α d - α (P.gluedRev d) : ℤ) : ZMod 6) with hβ
  set c : P.GluedD → ZMod 6 := fun d => 3 + β d + j d - j (P.gluedRev d) with hc
  have canti : ∀ d, c (P.gluedRev d) = -c d := fun d => by
    have : β (P.gluedRev d) = -β d := by simp only [hβ, hrr]; push_cast; ring
    simp only [hc, this, hrr]; linear_combination six
  have cfin : (Function.support c).Finite := by
    let F := Set.range (Sum.inl : D_phys → P.GluedD) ∪ Function.support α
    have hF : F.Finite := (Set.finite_range _).union hfin
    refine (hF.union (hF.preimage P.gluedRev.injective.injOn)).subset fun d hd => ?_
    by_contra h
    simp only [F, Set.mem_union, Set.mem_preimage, not_or, Function.mem_support,
      not_not] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rcases d with d | ⟨p, hp⟩
    · exact h1 ⟨d, rfl⟩
    rcases e : P.gluedRev (Sum.inr ⟨p, hp⟩) with x | ⟨q, hq⟩
    · exact h3 ⟨x, e.symm⟩
    have hr : stdRev p ∉ P.patchDarts := fun h' => by
      obtain ⟨y, hy⟩ := gluedRev_inr_patch hp h'
      exact h3 ⟨y, hy.symm⟩
    rw [gluedRev_inr hp hr] at h4
    refine hd ?_
    simp only [hc, hβ, h2, h4, gluedRev_inr hp hr, hjr]
    change 3 + _ + p.2 - (p.2 + 3) = 0
    push_cast; ring
  have cdiv : ∀ v, ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, c d = 0 := fun v => by
    have h1 : ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, j (P.gluedRev d) =
        ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, (j d - 2) := by
      refine (Finset.sum_equiv ((PhysicalDisk.gluedTriangulation P hvrot)).vrot (fun d => ?_) fun d _ => ?_).symm
      · rw [DartTriangulation.mem_dartFiber, DartTriangulation.mem_dartFiber, ((PhysicalDisk.gluedTriangulation P hvrot)).tail_vrot]
      · have e : P.gluedRev (((PhysicalDisk.gluedTriangulation P hvrot)).vrot d) = P.gluedFnext (P.gluedFnext d) := by
          change ((PhysicalDisk.gluedTriangulation P hvrot)).rev (((PhysicalDisk.gluedTriangulation P hvrot)).vrot d) = _
          rw [DartTriangulation.vrot_apply, ((PhysicalDisk.gluedTriangulation P hvrot)).rev_rev, ((PhysicalDisk.gluedTriangulation P hvrot)).fnext_symm_eq]; rfl
        rw [e, hj, hj]; linear_combination -six
    simp only [hc, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, Finset.sum_const,
      nsmul_eq_mul, hβ]
    rw [← hv]
    change (((PhysicalDisk.gluedTriangulation P hvrot)).deg v : ZMod 6) * 3 + (((PhysicalDisk.gluedTriangulation P hvrot)).deg v : ZMod 6) + _ -
      (_ - (((PhysicalDisk.gluedTriangulation P hvrot)).deg v : ZMod 6) * 2) = 0
    linear_combination (((PhysicalDisk.gluedTriangulation P hvrot)).deg v : ZMod 6) * six
  obtain ⟨S, hS, hcS⟩ : ∃ S : Finset P.GluedD, (∀ d ∈ S, P.gluedRev d ∈ S) ∧
      ∀ d, c d ≠ 0 → d ∈ S := by
    refine ⟨cfin.toFinset, fun d hd => ?_, fun d hd => cfin.mem_toFinset.mpr hd⟩
    rw [cfin.mem_toFinset, Function.mem_support] at hd ⊢
    rw [canti]; exact neg_ne_zero.mpr hd
  obtain ⟨Q, hQS, hQ1, hQ2⟩ := exists_half ((PhysicalDisk.gluedTriangulation P hvrot)) S
  set c' : P.GluedD → ℤ := fun d => if d ∈ Q then ((c d).val : ℤ)
    else if P.gluedRev d ∈ Q then -((c (P.gluedRev d)).val : ℤ) else 0 with hc'
  have c'anti : ∀ d, c' (P.gluedRev d) = -c' d := fun d => by
    simp only [hc', hrr]
    by_cases h : d ∈ Q
    · have h' : P.gluedRev d ∉ Q := hQ1 d h
      rw [if_neg h', if_pos h, if_pos h]
    · by_cases h' : P.gluedRev d ∈ Q
      · rw [if_pos h', if_neg h, if_pos h', neg_neg]
      · rw [if_neg h', if_neg h, if_neg h, if_neg h', neg_zero]
  have c'cast : ∀ d, (c' d : ZMod 6) = c d := fun d => by
    simp only [hc']
    split_ifs with h h'
    · simp
    · simp [canti]
    · rw [Int.cast_zero]
      by_contra h0
      exact (hQ2 d (hcS d (Ne.symm h0))).elim h h'
  have c'box : ∀ d, c' d ≠ 0 → d ∈ S := fun d hd => by
    simp only [hc'] at hd
    split_ifs at hd with h h'
    · exact hQS h
    · exact hrr d ▸ hS _ (hQS h')
    · exact absurd rfl hd
  have hm : ∀ v, (6 : ℤ) ∣ ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, c' d := fun v =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp (by
      rw [Int.cast_sum]; simp only [c'cast, cdiv])
  choose m hm using hm
  obtain ⟨u⟩ : Nonempty P.GluedV :=
    ⟨P.gluedTail (Sum.inr ⟨(⟨-(P.threshold : ℤ) - 1, 0⟩, 0), fun h => by
      have := mem_boxN.mp (patch_boxN h); omega⟩)⟩
  obtain ⟨E, hE, hU⟩ := exists_connected (T := (PhysicalDisk.gluedTriangulation P hvrot)) hcon u (S.image ((PhysicalDisk.gluedTriangulation P hvrot)).tail)
  set U := S.image ((PhysicalDisk.gluedTriangulation P hvrot)).tail with hUdef
  have hUS : ∀ d ∈ S, ((PhysicalDisk.gluedTriangulation P hvrot)).tail d ∈ U := fun d hd => Finset.mem_image_of_mem _ hd
  have m0 : ∀ v, v ∉ U → m v = 0 := fun v h => by
    have h0 : ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, c' d = 0 := Finset.sum_eq_zero fun d hd => by
      by_contra h0
      exact h ((DartTriangulation.mem_dartFiber _).mp hd ▸ hUS d (c'box d h0))
    have := hm v
    omega
  have msum : ∑ v ∈ U, m v = 0 := by
    have h1 : ∑ v ∈ U, ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, c' d = ∑ d ∈ S, c' d :=
      sum_tails (T := (PhysicalDisk.gluedTriangulation P hvrot)) hUS c' fun d h => by_contra fun h0 => h (c'box d h0)
    have h2 : ∑ d ∈ S, c' d = 0 := by
      have h3 : ∑ d ∈ S, c' d = ∑ d ∈ S, c' (P.gluedRev d) :=
        (Finset.sum_bij (fun d _ => P.gluedRev d) (fun d hd => hS d hd)
          (fun _ _ _ _ h => P.gluedRev.injective h)
          (fun d hd => ⟨_, hS d hd, hrr d⟩) fun d _ => by rw [hrr])
      simp only [c'anti, Finset.sum_neg_distrib] at h3
      omega
    rw [Finset.sum_congr rfl fun v _ => hm v, ← Finset.mul_sum, h2] at h1
    omega
  obtain ⟨γ, γanti, γ0, γsum⟩ := exists_flow_sum hE hU m m0 msum
  have γfin : (Function.support γ).Finite :=
    E.finite_toSet.subset fun d hd => by_contra fun h => hd (γ0 d h)
  have c'fin : (Function.support c').Finite :=
    S.finite_toSet.subset fun d hd => c'box d hd
  obtain ⟨h, hhfin, hhf, hhr⟩ := exact_glued P hvrot coreV ⟨hcon, hreg, hsum⟩
    (fun d => c' d - 6 * γ d)
    ((c'fin.union (γfin.subset (Function.support_mul_subset_right (fun _ => (6 : ℤ)) γ))).subset
      (Function.support_sub _ _))
    (fun d => by
      have : γ (P.gluedRev d) = -γ d := γanti d
      change c' (P.gluedRev d) - 6 * γ (P.gluedRev d) = -(c' d - 6 * γ d)
      rw [c'anti, this]; ring)
    (fun v => by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, γsum, hm, sub_self])
  refine ⟨fun d => j d + h d, ⟨fun d => ?_, fun d => ?_⟩, hhfin.toFinset, fun p hp hF => ?_⟩
  · change j (P.gluedFnext d) + (h (P.gluedFnext d) : ZMod 6) = j d + h d + 2
    rw [hj, show h (P.gluedFnext d) = h d from hhf d]; ring
  · change j (P.gluedRev d) + (h (P.gluedRev d) : ZMod 6) = j d + h d + 3 + β d
    rw [show h (P.gluedRev d) = h d + (c' d - 6 * γ d) from hhr d, Int.cast_add,
      Int.cast_sub, Int.cast_mul, c'cast, show ((6 : ℤ) : ZMod 6) = 0 from rfl]
    simp only [hc]
    ring
  · have : h (Sum.inr ⟨p, hp⟩) = 0 := by
      by_contra h0; exact hF (hhfin.mem_toFinset.mpr h0)
    change j _ + (h _ : ZMod 6) = _
    rw [hjr, this, Int.cast_zero, add_zero]
lemma eis_two {z : Eisenstein} (h : z + z = 0) : z = 0 := by
  have h1 : z.re + z.re = 0 := congrArg Eisenstein.re h
  have h2 : z.im + z.im = 0 := congrArg Eisenstein.im h
  exact Eisenstein.ext (by change z.re = 0; omega) (by change z.im = 0; omega)
lemma eis_three {z : Eisenstein} (h : z + z + z = 0) : z = 0 := by
  have h1 : z.re + z.re + z.re = 0 := congrArg Eisenstein.re h
  have h2 : z.im + z.im + z.im = 0 := congrArg Eisenstein.im h
  exact Eisenstein.ext (by change z.re = 0; omega) (by change z.im = 0; omega)
lemma sum_perm_inv {D M : Type*} [DecidableEq D] [AddCommMonoid M] (σ : Equiv.Perm D)
    {S : Finset D} (hS : ∀ d ∈ S, σ d ∈ S) (g : D → M) : ∑ d ∈ S, g (σ d) = ∑ d ∈ S, g d :=
  Finset.sum_bij (fun d _ => σ d) hS (fun _ _ _ _ h => σ.injective h)
    (fun d hd => ⟨σ.symm d, by
      by_contra h
      have := notMem_of_invariant hS h
      rw [Equiv.apply_symm_apply] at this; exact this hd, by simp⟩) fun _ _ => rfl
lemma sum_faces_zero {V D : Type*} [DecidableEq D] (T : DartTriangulation V D) {M : Finset D}
    (hM : ∀ d ∈ M, T.fnext d ∈ M) {k : D → ZMod 6} (hk : ∀ d, k (T.fnext d) = k d + 2) :
    ∑ d ∈ M, Eisenstein.rot (k d) = 0 := by
  have h1 := sum_perm_inv T.fnext hM fun d => Eisenstein.rot (k d)
  have h2 := sum_perm_inv T.fnext hM fun d => Eisenstein.rot (k (T.fnext d))
  apply eis_three
  rw [show ∑ d ∈ M, Eisenstein.rot (k d) + ∑ d ∈ M, Eisenstein.rot (k d) +
      ∑ d ∈ M, Eisenstein.rot (k d) = ∑ d ∈ M, Eisenstein.rot (k d) +
      ∑ d ∈ M, Eisenstein.rot (k (T.fnext d)) + ∑ d ∈ M, Eisenstein.rot (k (T.fnext (T.fnext d)))
      by rw [h2, h1], ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [hk (T.fnext d), hk, show k d + 2 + 2 = k d + 4 by ring]
  exact Eisenstein.rot_triangle_sum _
include hvrot in
theorem dir_closure {β k : P.GluedD → ZMod 6} (hk : IsDir ((PhysicalDisk.gluedTriangulation P hvrot)) β k)
    (hout : ∀ p (h : p ∉ P.patchDarts), p ∉ boxI P.threshold → k (Sum.inr ⟨p, h⟩) = p.2)
    (S : Finset P.GluedD) (hS : ∀ d ∈ S, P.gluedRev d ∉ S)
    (hβ : ∀ d, β d ≠ 0 → d ∈ S ∨ P.gluedRev d ∈ S)
    (hI : ∀ d ∈ S, d ∈ liftD P (boxI P.threshold)) :
    ∑ d ∈ S, (Eisenstein.rot (k d) - Eisenstein.rot (k d + β d)) = 0 := by
  classical
  have hrr : ∀ d, P.gluedRev (P.gluedRev d) = d := fun d => P.gluedRevFun_invol d
  have hsub : liftD P (boxI P.threshold) ⊆ liftD P (boxM P.threshold) := fun d hd =>
    ((mem_liftI_iff d).mp hd).1
  have hsub' : boxI P.threshold ⊆ boxM P.threshold := fun d hd => ((mem_boxI_iff d).mp hd).1
  have h1 : ∑ p ∈ boxM P.threshold \ boxI P.threshold, Eisenstein.rot p.2 = 0 := by
    have e1 : ∑ p ∈ boxM P.threshold, Eisenstein.rot p.2 = 0 :=
      sum_faces_zero stdLattice boxM_fnext (k := fun p => p.2) fun _ => rfl
    have e2 : ∑ p ∈ boxI P.threshold, Eisenstein.rot p.2 = 0 := by
      apply eis_two
      nth_rewrite 2 [← sum_perm_inv stdLattice.rev (fun p hp => boxI_rev hp)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p _ => ?_
      change _ + Eisenstein.rot (p.2 + 3) = 0
      rw [Eisenstein.rot_add_three, add_neg_cancel]
    have := Finset.sum_sdiff (f := fun p : LDart => Eisenstein.rot p.2) hsub'
    rw [e1, e2, add_zero] at this
    exact this
  have h2 : ∑ d ∈ liftD P (boxI P.threshold), Eisenstein.rot (k d) = 0 := by
    have e1 := sum_faces_zero ((PhysicalDisk.gluedTriangulation P hvrot)) (liftM_fnext P) hk.fnext
    have e2 : ∑ d ∈ liftD P (boxM P.threshold) \ liftD P (boxI P.threshold),
        Eisenstein.rot (k d) = 0 := by
      rw [← h1]
      symm
      refine Finset.sum_bij (fun p hp => Sum.inr ⟨p, fun h =>
        (Finset.mem_sdiff.mp hp).2 (patch_boxI h)⟩) (fun p hp => ?_)
        (fun a _ b _ e => congrArg Subtype.val (Sum.inr.inj e)) (fun d hd => ?_) (fun p hp => ?_)
      · obtain ⟨a, b⟩ := Finset.mem_sdiff.mp hp
        exact Finset.mem_sdiff.mpr ⟨(inr_mem_liftD _).mpr a, fun h => b ((inr_mem_liftD _).mp h)⟩
      · obtain ⟨a, b⟩ := Finset.mem_sdiff.mp hd
        rcases d with d | ⟨p, hp⟩
        · exact absurd (inl_mem_liftD d) b
        · exact ⟨p, Finset.mem_sdiff.mpr ⟨(inr_mem_liftD _).mp a, fun h =>
            b ((inr_mem_liftD _).mpr h)⟩, rfl⟩
      · rw [hout _ _ (Finset.mem_sdiff.mp hp).2]
    have := Finset.sum_sdiff (f := fun d => Eisenstein.rot (k d)) hsub
    rw [e1, e2, zero_add] at this
    exact this
  let g : P.GluedD → Eisenstein := fun d => Eisenstein.rot (k d) + Eisenstein.rot (k (P.gluedRev d))
  have hgr : ∀ d, g (P.gluedRev d) = g d := fun d => by
    change _ + Eisenstein.rot (k (P.gluedRev (P.gluedRev d))) = _
    rw [hrr, add_comm]
  have hg : ∀ d, g d = Eisenstein.rot (k d) - Eisenstein.rot (k d + β d) := fun d => by
    change _ + Eisenstein.rot (k (P.gluedRev d)) = _
    rw [show k (P.gluedRev d) = k d + β d + 3 by rw [show k (P.gluedRev d) = _ from hk.rev d]; ring,
      Eisenstein.rot_add_three, sub_eq_add_neg]
  have h3 : ∑ d ∈ liftD P (boxI P.threshold), g d = 0 := by
    change ∑ d ∈ _, (_ + _) = _
    rw [Finset.sum_add_distrib, sum_perm_inv P.gluedRev liftI_rev fun d => Eisenstein.rot (k d), h2,
      add_zero]
  have hdisj : Disjoint S (S.image P.gluedRev) := by
    rw [Finset.disjoint_left]
    intro d hd h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    exact hS e he hd
  have h4 : ∑ d ∈ S ∪ S.image P.gluedRev, g d = 0 := by
    rw [← h3]
    refine Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_
    · rcases Finset.mem_union.mp hd with h | h
      · exact hI d h
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
        exact liftI_rev e (hI e he)
    · have : β d = 0 := by
        by_contra h
        refine hd (Finset.mem_union.mpr ((hβ d h).imp id fun h => ?_))
        exact Finset.mem_image.mpr ⟨_, h, hrr d⟩
      rw [hg, this, add_zero, sub_self]
  rw [Finset.sum_union hdisj, Finset.sum_image fun _ _ _ _ h => P.gluedRev.injective h] at h4
  simp only [hgr] at h4
  rw [← Finset.sum_congr rfl fun d _ => hg d]
  exact eis_two h4
def SlitProp {V D : Type*} [DecidableEq V] (T : DartTriangulation V D) (S : Finset D) : Prop :=
  IsConnected T → ∀ coreV : Finset V, (∀ v, v ∉ coreV → T.defect v = 0) →
    ∑ v ∈ coreV, T.defect v = 0 → (∀ d ∈ S, T.rev d ∉ S) → ∀ τ β : D → ZMod 6,
    (∀ d ∈ S, β d = τ d) → (∀ d, T.rev d ∈ S → β d = -τ (T.rev d)) →
    (∀ d, d ∉ S → T.rev d ∉ S → β d = 0) →
    (∀ v, (T.deg v : ZMod 6) = ∑ d ∈ T.dartFiber v, β d) →
    ∃ k, IsDir T β k ∧ ∑ d ∈ S, (Eisenstein.rot (k d) - Eisenstein.rot (k d + τ d)) = 0
include hvrot in
theorem slit (S : Finset P.GluedD) : SlitProp ((PhysicalDisk.gluedTriangulation P hvrot)) S := by
  classical
  intro hcon coreV hreg hsum hS τ β hβS hβr hβ0 hv
  let α : P.GluedD → ℤ := fun d => if d ∈ S then ((τ d).val : ℤ) else 0
  have hαβ : (fun d => ((α d - α (P.gluedRev d) : ℤ) : ZMod 6)) = β := by
    funext d
    by_cases h1 : d ∈ S
    · have h2 : P.gluedRev d ∉ S := hS d h1
      simp only [α, if_pos h1, if_neg h2, hβS d h1]; simp
    · by_cases h2 : P.gluedRev d ∈ S
      · have h3 : β d = -τ (P.gluedRev d) := hβr d h2
        simp only [α, if_neg h1, if_pos h2, h3]; simp
      · simp only [α, if_neg h1, if_neg h2, hβ0 d h1 h2]; simp
  obtain ⟨k, hk, F, hout⟩ := exists_dir P hvrot hcon coreV hreg hsum α
    (S.finite_toSet.subset fun d hd => by_contra fun h => hd (if_neg h))
    (fun v => (hv v).trans (Finset.sum_congr rfl fun d _ => (congrFun hαβ d).symm))
  have hk' : IsDir ((PhysicalDisk.gluedTriangulation P hvrot)) β k := hαβ ▸ hk
  refine ⟨k, hk', ?_⟩
  obtain ⟨R, hR, hbox⟩ := exists_box P (F ∪ S)
  obtain ⟨hv', he⟩ := enlarge_tri P hvrot R hR
  have hk'' : IsDir ((enlarge P R hR).gluedTriangulation hv') β k := he.symm ▸ hk'
  have := dir_closure (enlarge P R hR) hv' hk'' (fun p h hp => hout p h fun hF => hp
      (boxN_sub_boxI p ((inr_mem_liftD h).mp (hbox _ (Finset.mem_union_left _ hF))))) S
    (fun d hd => by rw [enlarge_rev]; exact hS d hd)
    (fun d hd => by
      rw [enlarge_rev]
      by_contra h
      push Not at h
      exact hd (hβ0 d h.1 h.2))
    (fun d hd => liftN_sub (P := enlarge P R hR) d (hbox d (Finset.mem_union_right _ hd)))
  rw [← this]
  exact Finset.sum_congr rfl fun d hd => by rw [hβS d hd]
end Glued
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Geodesic
variable {V D : Type*} (T : DartTriangulation V D)
variable {T}
def gap (k t : ZMod 6) : Eisenstein := Eisenstein.rot k - Eisenstein.rot (k + t)
namespace Course
variable [DecidableEq V] [DecidableEq D] {f : V → ℕ} {n : ℕ} {e : ℕ → D} {k : D → ZMod 6}
  {a : ℕ → ℕ}
def single (T : DartTriangulation V D) (x : D) (d : D) : ℤ :=
  (if d = x then 1 else 0) - (if d = T.rev x then 1 else 0)
end Course
end Geodesic
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
def Closes {V D : Type*} (T : DartTriangulation V D) : Prop :=
  ∀ (S : Finset D) (β : D → ZMod 6), (∀ d ∈ S, T.rev d ∉ S) → (∀ d, β (T.rev d) = -β d) →
    (∀ d, d ∉ S → T.rev d ∉ S → β d = 0) →
    (∀ v, (T.deg v : ZMod 6) = ∑ d ∈ T.dartFiber v, β d) →
    ∃ k, IsDir T β k ∧ ∑ d ∈ S, gap (k d) (β d) = 0
theorem closes_glued {V_phys D_phys : Type*}
    [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
    (P : PhysicalDisk V_phys D_phys)
    (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
      ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
    (hcon : IsConnected (P.gluedTriangulation hvrot)) (coreV : Finset P.GluedV)
    (hreg : ∀ v, v ∉ coreV → (P.gluedTriangulation hvrot).defect v = 0)
    (hsum : ∑ v ∈ coreV, (P.gluedTriangulation hvrot).defect v = 0) :
    Closes (P.gluedTriangulation hvrot) := fun S β h1 h2 h3 h4 =>
  slit P hvrot S hcon coreV hreg hsum h1 β β (fun _ _ => rfl)
    (fun d _ => by rw [h2, neg_neg]) h3 h4
section Abstract
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {T : DartTriangulation V D}
lemma fiber_single (x : D) (v : V) : ∑ d ∈ T.dartFiber v, Course.single T x d =
    (if T.tail x = v then 1 else 0) - (if T.head x = v then 1 else 0) := by
  unfold Course.single
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [DartTriangulation.mem_dartFiber]
  rfl
omit [DecidableEq V] in
lemma single_rev (x d : D) : Course.single T x (T.rev d) = -Course.single T x d := by
  have h1 : T.rev d = x ↔ d = T.rev x :=
    ⟨fun h => by rw [← h, T.rev_rev], fun h => by rw [h, T.rev_rev]⟩
  have h2 : T.rev d = T.rev x ↔ d = x := T.rev.injective.eq_iff
  unfold Course.single
  simp only [h1, h2]; ring
end Abstract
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
def B : Finset (Fin W.n × Fin W.n) := Finset.univ.image fun i => (W.c i, W.c (i + 1))
noncomputable def vMap (v : Fin W.n) : Option Eisenstein :=
  open Classical in if h : ∃ i, W.c i = v then some (W.p h.choose).1 else none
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
  hR : ∀ t ∈ F, circumradiusSq (W.q t.1) (W.q t.2.1) (W.q t.2.2) < 1
noncomputable def tailAngle {n : ℕ} (q : Fin n → P2) {F : Finset (Tri n)} (d : FaceDart F) : ℝ :=
  angleDeg (q (dartHead d)) (q (dartOpp d)) (q (dartTail d))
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
end ErdosOler.Disk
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
def Data (k n s : ℕ) [NeZero (s * k)] (q : Fin n → ℂ) (c : ZMod (s * k) → Fin n) (r : ℂ)
    (o : ZMod (s * k) → ℂ) (u : ZMod (s * k) → ℝ) (F : Finset (Fin n × Fin n × Fin n)) : Prop :=
  let D := fun x y z : ℂ => (star (y - x) * (z - x)).im
  let T := fun t : Fin n × Fin n × Fin n => {p | 0 < D (q t.1) (q t.2.1) p ∧
    0 < D (q t.2.1) (q t.2.2) p ∧ 0 < D (q t.2.2) (q t.1) p}
  let j := fun i : ZMod (s * k) =>
    if s = 3 then 2 * (i.val / k) else [0, 1, 3, 4].getD (i.val / k) 0
  let e := fun i => r * Complex.exp (Real.pi / 3 * Complex.I) ^ j i
  let N := fun x y => #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]}
  let M := fun x y => #{i | x = c i ∧ y = c (i + 1)}
  let h := fun i x => (star (e i) * (x - q (c i))).re
  let l := fun i => h i (q (c (i + 1)))
  3 ≤ k ∧ (s = 3 ∧ 2 * n = k * (k + 3) ∨ s = 4 ∧ n = k * (k + 2)) ∧ ‖r‖ = 1 ∧ c.Injective ∧
  (∀ x y, x ≠ y → 1 ≤ dist (q x) (q y)) ∧
  (∀ i, let d := fun x => D (o i) (o i + e i) (q x)
    0 ≤ u i ∧ u i < 1 / 2 ∧ (j (i + 1) ≠ j i → u (i + 1) = 0) ∧ d (c i) = u i ∧
    d (c (i + 1)) = u (i + 1) ∧ 0 < l i ∧ dist (q (c i)) (q (c (i + 1))) < √3 ∧
    ∀ x, 0 ≤ d x ∧ (x ≠ c i → x ≠ c (i + 1) →
      h i (q x) ≤ 0 ∨ l i ≤ h i (q x) ∨ 0 < D (q (c i)) (q (c (i + 1))) (q x))) ∧
  ∑ i, l i ≤ s * k ∧
  ∑ i, (2 / √3 * (D 0 (q (c i)) (q (c (i + 1))) + l i * (u i + u (i + 1))) + l i) < 2 * n ∧
  (∀ t ∈ F, t.1 < t.2.1 ∧ t.1 < t.2.2 ∧ 0 < D (q t.1) (q t.2.1) (q t.2.2) ∧ ∃ z R, R < 1 ∧
    dist (q t.1) z = R ∧ dist (q t.2.1) z = R ∧ dist (q t.2.2) z = R ∧ ∀ x, R ≤ dist (q x) z) ∧
  (F : Set _).PairwiseDisjoint T ∧
  (∀ x y, N x y ≤ 1 ∧ N x y + M y x = N y x + M x y) ∧
  (∀ v, ∃ t ∈ F, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) ∧ #F + s * k + 2 = 2 * n
noncomputable def pl (z : ℂ) : P2 := !₂[z.re, z.im]
lemma pl_zero (z : ℂ) : pl z 0 = z.re := rfl
lemma pl_one (z : ℂ) : pl z 1 = z.im := rfl
lemma pl_surj (p : P2) : ∃ z, pl z = p :=
  ⟨⟨p 0, p 1⟩, p2_ext rfl rfl⟩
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
lemma circ_eq {A B C O : P2} {ρ : ℝ} (h : det2 (B - A) (C - A) ≠ 0) (hA : normSq2 (A - O) = ρ)
    (hB : normSq2 (B - O) = ρ) (hC : normSq2 (C - O) = ρ) :
    circumcenter A B C = O ∧ circumradiusSq A B C = ρ := by
  obtain ⟨h1, h2, h3⟩ := circumcenter_dist_sq h
  set O' := circumcenter A B C
  set R := circumradiusSq A B C
  simp only [normSq2, p2_sub_zero, p2_sub_one] at h1 h2 h3 hA hB hC
  have e1 : (B 0 - A 0) * (O' 0 - O 0) + (B 1 - A 1) * (O' 1 - O 1) = 0 := by
    linear_combination (h1 - h2 - hA + hB) / 2
  have e2 : (C 0 - A 0) * (O' 0 - O 0) + (C 1 - A 1) * (O' 1 - O 1) = 0 := by
    linear_combination (h1 - h3 - hA + hC) / 2
  have x0 : det2 (B - A) (C - A) * (O' 0 - O 0) = 0 := by
    simp only [det2, p2_sub_zero, p2_sub_one]
    linear_combination (C 1 - A 1) * e1 - (B 1 - A 1) * e2
  have x1 : det2 (B - A) (C - A) * (O' 1 - O 1) = 0 := by
    simp only [det2, p2_sub_zero, p2_sub_one]
    linear_combination (B 0 - A 0) * e2 - (C 0 - A 0) * e1
  have y0 : O' 0 = O 0 := sub_eq_zero.mp ((mul_eq_zero.mp x0).resolve_left h)
  have y1 : O' 1 = O 1 := sub_eq_zero.mp ((mul_eq_zero.mp x1).resolve_left h)
  refine ⟨p2_ext y0 y1, ?_⟩
  rw [y0, y1] at h1
  exact h1.symm.trans hA
lemma card_darts_at {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F) (x : Fin n) :
    (Finset.univ.filter fun d : FaceDart F => dartTail d = x).card =
      #{t ∈ F | x = t.1 ∨ x = t.2.1 ∨ x = t.2.2} := by
  classical
  refine Finset.card_bij (fun d _ => d.1.1) (fun d hd => ?_) (fun d hd d' hd' h => ?_)
    (fun t ht => ?_)
  · have hx := (Finset.mem_filter.mp hd).2
    refine Finset.mem_filter.mpr ⟨d.1.2, ?_⟩
    rcases d with ⟨t, i⟩
    fin_cases i
    exacts [Or.inl hx.symm, Or.inr (Or.inl hx.symm), Or.inr (Or.inr hx.symm)]
  · have hx := (Finset.mem_filter.mp hd).2
    have hx' := (Finset.mem_filter.mp hd').2
    rcases d with ⟨t, i⟩
    rcases d' with ⟨t', i'⟩
    obtain rfl : t = t' := Subtype.ext h
    obtain ⟨h12, h23, h13⟩ := tri_distinct_of_det2_pos (hV.orient t.1 t.2)
    refine Prod.ext rfl ?_
    have h' := hx.trans hx'.symm
    fin_cases i <;> fin_cases i' <;> first
      | rfl
      | exact absurd h' h12
      | exact absurd h'.symm h12
      | exact absurd h' h23
      | exact absurd h'.symm h23
      | exact absurd h' h13
      | exact absurd h'.symm h13
  · obtain ⟨ht, h⟩ := Finset.mem_filter.mp ht
    rcases h with h | h | h
    · exact ⟨(⟨t, ht⟩, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩, rfl⟩
    · exact ⟨(⟨t, ht⟩, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩, rfl⟩
    · exact ⟨(⟨t, ht⟩, 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩, rfl⟩
lemma cos_sum_nonneg_of_lift {A B C D : P2}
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
lemma opp_corner {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F) {t : Tri n} (ht : t ∈ F) {a b : Fin n} (he : (a, b) ∈ triEdges t)
    {O : P2} {ρ : ℝ} (hA : normSq2 (q t.1 - O) = ρ) (hB : normSq2 (q t.2.1 - O) = ρ)
    (hC : normSq2 (q t.2.2 - O) = ρ) :
    0 < det2 (q b - q a) (q (oppIdx t (a, b)) - q a) ∧ normSq2 (q a - O) = ρ ∧
      normSq2 (q b - O) = ρ ∧ normSq2 (q (oppIdx t (a, b)) - O) = ρ := by
  have hpos := hV.orient t ht
  obtain ⟨h12, h23, h13⟩ := tri_distinct_of_det2_pos hpos
  simp only [triEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h : oppIdx t (t.1, t.2.1) = t.2.2 := by simp [oppIdx]
    rw [h]
    exact ⟨hpos, hA, hB, hC⟩
  · have h : oppIdx t (t.2.1, t.2.2) = t.1 := by
      unfold oppIdx
      rw [if_neg fun h => h12.symm (Prod.ext_iff.mp h).1, if_pos rfl]
    rw [h]
    exact ⟨by rwa [det2_cycle], hB, hC, hA⟩
  · have h : oppIdx t (t.2.2, t.1) = t.2.1 := by
      unfold oppIdx
      rw [if_neg fun h => h13.symm (Prod.ext_iff.mp h).1,
        if_neg fun h => h23.symm (Prod.ext_iff.mp h).1]
    rw [h]
    exact ⟨by rwa [det2_cycle, det2_cycle], hC, hA, hB⟩
lemma delaunay_of_empty {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)}
    {F : Finset (Tri n)} (hV : IsValidTri q B F)
    (hF : ∀ t ∈ F, ∃ (O : P2) (ρ : ℝ), ρ < 1 ∧ normSq2 (q t.1 - O) = ρ ∧
      normSq2 (q t.2.1 - O) = ρ ∧ normSq2 (q t.2.2 - O) = ρ ∧ ∀ x, ρ ≤ normSq2 (q x - O))
    {t1 t2 : Tri n} (h1 : t1 ∈ F) (h2 : t2 ∈ F) {a b : Fin n}
    (e1 : (a, b) ∈ triEdges t1) (e2 : (b, a) ∈ triEdges t2) :
    0 ≤ cosAngle (q a) (q b) (q (oppIdx t1 (a, b))) +
      cosAngle (q b) (q a) (q (oppIdx t2 (b, a))) := by
  obtain ⟨O, ρ, _, hA, hB, hC, hE⟩ := hF t1 h1
  obtain ⟨O', ρ', _, hA', hB', hC', _⟩ := hF t2 h2
  obtain ⟨s1, ka, kb, kc⟩ := opp_corner hV h1 e1 hA hB hC
  obtain ⟨s2, _⟩ := opp_corner hV h2 e2 hA' hB' hC'
  refine cos_sum_nonneg_of_lift s1 s2 ?_
  obtain ⟨c1, c2⟩ := circ_eq s1.ne' ka kb kc
  have h := normSq2_sub_liftPlane (A := q a) (B := q b) (C := q (oppIdx t1 (a, b)))
    (q (oppIdx t2 (b, a)))
  rw [c1, c2] at h
  have := hE (oppIdx t2 (b, a))
  linarith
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
namespace ErdosOler.Disk
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4 ErdosOler.Close1 ErdosOler.Foundations.F1 ErdosOler.Structure
namespace Walls
variable {m : ℕ} [NeZero m] (W : Walls m)
lemma vMap_c (i : ZMod m) : W.vMap (W.c i) = some (W.p i).1 := by
  have h : ∃ j, W.c j = W.c i := ⟨i, rfl⟩
  unfold vMap
  rw [dif_pos h, W.c_inj h.choose_spec]
lemma vMap_eq_none_iff (v : Fin W.n) : W.vMap v = none ↔ ∀ i, W.c i ≠ v := by
  constructor
  · rintro h i rfl
    rw [vMap_c] at h
    cases h
  · intro h
    unfold vMap
    rw [dif_neg (not_exists.mpr h)]
lemma vMap_eq_some {v : Fin W.n} {z : Eisenstein} (h : W.vMap v = some z) :
    ∃ i, W.c i = v ∧ (W.p i).1 = z := by
  by_cases hv : ∃ i, W.c i = v
  · obtain ⟨i, rfl⟩ := hv
    rw [vMap_c] at h
    exact ⟨i, rfl, Option.some.inj h⟩
  · rw [(W.vMap_eq_none_iff v).mpr (not_exists.mp hv)] at h
    cases h
lemma vMap_inj (u v : Fin W.n) (z : Eisenstein) (hu : W.vMap u = some z)
    (hv : W.vMap v = some z) : u = v := by
  obtain ⟨i, rfl, hi⟩ := W.vMap_eq_some hu
  obtain ⟨j, rfl, hj⟩ := W.vMap_eq_some hv
  rw [W.p_tail_inj (hi.trans hj.symm)]
lemma link_mem (i : ZMod m) : (W.c i, W.c (i + 1)) ∈ W.B :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
lemma p_mem_patch (i : ZMod m) : W.p i ∈ W.patchDarts := (W.p_mem i).1
lemma stdRev_p_notMem (i : ZMod m) : stdRev (W.p i) ∉ W.patchDarts := (W.p_mem i).2
def extLink (i : ZMod m) : { x : Eisenstein × ZMod 6 // x ∉ W.patchDarts } :=
  ⟨stdRev (W.p i), W.stdRev_p_notMem i⟩
lemma extLink_tail (i : ZMod m) : (W.extLink i).1.1 = (W.p (i + 1)).1 :=
  (W.p_next i).symm
lemma exists_ext_at (i : ZMod m) : ∃ dir : ZMod 6, ((W.p i).1, dir) ∉ W.patchDarts := by
  refine ⟨(W.extLink (i - 1)).1.2, ?_⟩
  have h : (W.extLink (i - 1)).1.1 = (W.p i).1 := by rw [extLink_tail, sub_add_cancel]
  rw [← h]
  exact (W.extLink (i - 1)).2
lemma patch_fnext : ∀ x ∈ W.patchDarts, stdFnext x ∈ W.patchDarts := by
  obtain ⟨a, a', b, b', c, c', h⟩ := W.patch_hex
  rintro ⟨z, k⟩ hx
  obtain ⟨h1, h2, h3⟩ := (h z k).mp hx
  have hdir : (Eisenstein.rot k + Eisenstein.rot (k + 2) = Eisenstein.rot (k + 1)) ∧
      (Eisenstein.rot k + Eisenstein.rot (k + 2 + 1) = 0) := by
    have hk : ∀ j : ZMod 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
    rcases hk k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  change (z + Eisenstein.rot k, k + 2) ∈ W.patchDarts
  refine (h _ _).mpr ⟨h2, ?_, ?_⟩
  · rwa [add_assoc, hdir.1]
  · rwa [add_assoc, hdir.2, add_zero]
noncomputable def linkEquivB : ZMod m ≃ { e : Fin W.n × Fin W.n // e ∈ W.B } :=
  Equiv.ofBijective (fun i => ⟨(W.c i, W.c (i + 1)), W.link_mem i⟩)
    ⟨fun _ _ h => W.c_inj (congrArg (fun e => e.1.1) h), fun ⟨e, he⟩ => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      exact ⟨i, Subtype.ext hi⟩⟩
noncomputable def linkEquivP : ZMod m ≃
    { x : Eisenstein × ZMod 6 // x ∈ W.patchDarts ∧ stdRev x ∉ W.patchDarts } :=
  Equiv.ofBijective (fun i => ⟨W.p i, W.p_mem i⟩)
    ⟨fun _ _ h => W.p_tail_inj (congrArg (fun x => x.1.1) h), fun ⟨x, hx⟩ => by
      obtain ⟨i, hi⟩ := W.p_surj x hx.1 hx.2
      exact ⟨i, Subtype.ext hi⟩⟩
noncomputable def bdySeam : { e : Fin W.n × Fin W.n // e ∈ W.B } ≃
    { x : Eisenstein × ZMod 6 // x ∈ W.patchDarts ∧ stdRev x ∉ W.patchDarts } :=
  W.linkEquivB.symm.trans W.linkEquivP
lemma bdySeam_link (i : ZMod m) :
    W.bdySeam ⟨(W.c i, W.c (i + 1)), W.link_mem i⟩ = ⟨W.p i, W.p_mem i⟩ := by
  have h : W.linkEquivB.symm ⟨(W.c i, W.c (i + 1)), W.link_mem i⟩ = i :=
    W.linkEquivB.symm_apply_apply i
  unfold bdySeam
  rw [Equiv.trans_apply, h]
  rfl
lemma vMap_link_tail (e : { e : Fin W.n × Fin W.n // e ∈ W.B }) :
    W.vMap e.1.1 = some (W.bdySeam e).1.1 := by
  obtain ⟨i, rfl⟩ := W.linkEquivB.surjective e
  change W.vMap (W.c i) = some (W.bdySeam ⟨(W.c i, W.c (i + 1)), W.link_mem i⟩).1.1
  rw [bdySeam_link, vMap_c]
lemma vMap_link_head (e : { e : Fin W.n × Fin W.n // e ∈ W.B }) :
    W.vMap e.1.2 = some (stdRev (W.bdySeam e).1).1 := by
  obtain ⟨i, rfl⟩ := W.linkEquivB.surjective e
  change W.vMap (W.c (i + 1)) =
    some (stdRev (W.bdySeam ⟨(W.c i, W.c (i + 1)), W.link_mem i⟩).1).1
  rw [bdySeam_link, vMap_c]
  exact congrArg some (W.p_next i)
end Walls
noncomputable def seamOf {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ) :
    SaturatedDelaunaySeam k ℓ where
  n := W.n
  q := W.q
  hq_sep := W.hq_sep
  hR := T.hR
  B := W.B
  F := T.F
  hV := T.hV
  hB_short e he := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    have h := pow_lt_pow_left₀ (W.link_lt i) dist_nonneg two_ne_zero
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h
  hempty := T.hempty
  hDel := T.hDel
  patchDarts := W.patchDarts
  patch_fnext := W.patch_fnext
  threshold := W.threshold
  patch_sub := W.patch_sub
  patch_disj := W.patch_disj
  hdeficit := by
    have h1 := W.patch_card
    have h2 := T.hcard
    omega
  bdySeam := W.bdySeam
  vMap := W.vMap
  hseam_tail := W.vMap_link_tail
  hseam_head := W.vMap_link_head
  hvMap_ext v z h := by
    obtain ⟨i, -, rfl⟩ := W.vMap_eq_some h
    exact W.exists_ext_at i
  hvMap_inj := W.vMap_inj
  hnonempty_int v _ := T.hused v
section LinkDart
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W)
noncomputable def linkDart (i : ZMod m) : FaceDart T.F :=
  Classical.choose (exists_unique_bdy_dart T.hV (W.link_mem i))
lemma dartEdge_linkDart (i : ZMod m) : dartEdge (linkDart W T i) = (W.c i, W.c (i + 1)) :=
  (Classical.choose_spec (exists_unique_bdy_dart T.hV (W.link_mem i))).1
lemma dartTail_linkDart (i : ZMod m) : dartTail (linkDart W T i) = W.c i :=
  congrArg Prod.fst (dartEdge_linkDart W T i)
lemma eq_linkDart {d : FaceDart T.F} {i : ZMod m} (h : dartEdge d = (W.c i, W.c (i + 1))) :
    d = linkDart W T i :=
  dartEdge_injective T.hV (h.trans (dartEdge_linkDart W T i).symm)
lemma dartEdge_mem_B_iff (d : FaceDart T.F) : dartEdge d ∈ W.B ↔ ∃ i, linkDart W T i = d := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact ⟨i, (eq_linkDart W T hi.symm).symm⟩
  · rintro ⟨i, rfl⟩
    rw [dartEdge_linkDart]
    exact W.link_mem i
lemma notMem_B_of_twin {d d' : FaceDart T.F} (h : dartEdge d' = (dartEdge d).swap) :
    dartEdge d ∉ W.B := by
  intro hB
  have h0 := (T.hV.edge_bdry _ hB).2
  rw [Finset.card_eq_zero] at h0
  have hmem : d'.1.1 ∈ T.F.filter (fun t => (dartEdge d).swap ∈ triEdges t) :=
    Finset.mem_filter.mpr ⟨d'.1.2, h ▸ dartEdge_mem_triEdges d'⟩
  rw [h0] at hmem
  exact Finset.notMem_empty _ hmem
end LinkDart
section Glued
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
lemma gluedRev_inl_of_twin {d d' : FaceDart T.F} (h : dartEdge d' = (dartEdge d).swap) :
    (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev (Sum.inl d) = Sum.inl d' := by
  have hd : dartEdge d ∉ W.B := notMem_B_of_twin W T h
  change (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRevFun (Sum.inl d) = _
  unfold PhysicalDisk.gluedRevFun
  dsimp only
  rw [dif_neg (show ¬ (((seamOf W T k ℓ).toDelaunaySeamData.phys)).isBdy d from hd)]
  exact congrArg Sum.inl (dartEdge_injective T.hV
    ((triIntRevFun_edge T.hV ⟨d, hd⟩).trans h.symm))
lemma gluedRev_linkDart (i : ZMod m) :
    (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev (Sum.inl (linkDart W T i)) = Sum.inr (W.extLink i) := by
  have hb : dartEdge (linkDart W T i) ∈ W.B := (dartEdge_mem_B_iff W T _).mpr ⟨i, rfl⟩
  change (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRevFun (Sum.inl (linkDart W T i)) = _
  unfold PhysicalDisk.gluedRevFun
  dsimp only
  rw [dif_pos (show (((seamOf W T k ℓ).toDelaunaySeamData.phys)).isBdy (linkDart W T i) from hb)]
  have he : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).seamEquiv ⟨linkDart W T i, hb⟩ = W.linkEquivP i := by
    change W.bdySeam ⟨dartEdge (linkDart W T i), hb⟩ = _
    have : (⟨dartEdge (linkDart W T i), hb⟩ : { e // e ∈ W.B }) =
        ⟨(W.c i, W.c (i + 1)), W.link_mem i⟩ := Subtype.ext (dartEdge_linkDart W T i)
    rw [this, W.bdySeam_link]
    rfl
  exact congrArg Sum.inr (Subtype.ext (by
    change stdRev ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).seamEquiv ⟨linkDart W T i, hb⟩).1 = stdRev (W.p i)
    rw [he]
    rfl))
lemma gluedRev_extLink (i : ZMod m) :
    (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev (Sum.inr (W.extLink i)) = Sum.inl (linkDart W T i) := by
  exact (congrArg (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev (gluedRev_linkDart W T k ℓ i)).symm.trans
    ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRevFun_invol (Sum.inl (linkDart W T i)))
lemma gluedRev_inr_ext (x : { x : Eisenstein × ZMod 6 // x ∉ W.patchDarts })
    (h : stdRev x.1 ∉ W.patchDarts) :
    (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev (Sum.inr x) = Sum.inr ⟨stdRev x.1, h⟩ := by
  change (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRevFun (Sum.inr x) = _
  unfold PhysicalDisk.gluedRevFun
  dsimp only
  rw [dif_neg (show stdRev x.1 ∉ (((seamOf W T k ℓ).toDelaunaySeamData.phys)).patchDarts from h)]
lemma stdFnext_notMem (x : { x : Eisenstein × ZMod 6 // x ∉ W.patchDarts }) :
    stdFnext x.1 ∉ W.patchDarts := by
  intro h
  have h3 := W.patch_fnext _ (W.patch_fnext _ h)
  rw [show stdFnext (stdFnext (stdFnext x.1)) = x.1 from stdLattice.fnext_cube x.1] at h3
  exact x.2 h3
def bdyVtx (i : ZMod m) : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV := Sum.inr ⟨(W.p i).1, W.exists_ext_at i⟩
lemma bdyVtx_injective : Function.Injective (bdyVtx W T k ℓ) := by
  intro i j h
  exact W.p_tail_inj (congrArg Subtype.val (Sum.inr.inj h))
lemma embedV_int (v : Fin W.n) (h : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).vMap v = none) : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV v = Sum.inl ⟨v, h⟩ := by
  unfold PhysicalDisk.embedV
  split
  · rfl
  · rename_i z hz
    have hz' : W.vMap v = some z := hz
    exact absurd (hz'.symm.trans h) (Option.some_ne_none z)
lemma embedV_c (i : ZMod m) : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV (W.c i) = bdyVtx W T k ℓ i := by
  unfold PhysicalDisk.embedV
  split
  · rename_i hn
    have hn' : W.vMap (W.c i) = none := hn
    rw [W.vMap_c] at hn'
    cases hn'
  · rename_i z hz
    have hz' : W.vMap (W.c i) = some z := hz
    rw [W.vMap_c] at hz'
    exact congrArg Sum.inr (Subtype.ext (Option.some.inj hz').symm)
lemma gluedTail_inl_int (d : FaceDart T.F) (h : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).vMap (dartTail d) = none) :
    (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail (Sum.inl d) = Sum.inl ⟨dartTail d, h⟩ :=
  embedV_int W T k ℓ _ h
lemma gluedTail_inl_c (d : FaceDart T.F) (i : ZMod m) (h : dartTail d = W.c i) :
    (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail (Sum.inl d) = bdyVtx W T k ℓ i := by
  exact (congrArg (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV h).trans (embedV_c W T k ℓ i)
lemma gluedTail_linkDart (i : ZMod m) :
    (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail (Sum.inl (linkDart W T i)) = bdyVtx W T k ℓ i :=
  gluedTail_inl_c W T k ℓ _ i (dartTail_linkDart W T i)
lemma gluedTail_extLink (i : ZMod m) :
    (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail (Sum.inr (W.extLink i)) = bdyVtx W T k ℓ (i + 1) :=
  congrArg Sum.inr (Subtype.ext (W.extLink_tail i))
lemma gluedHead_linkDart (i : ZMod m) :
    (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev (Sum.inl (linkDart W T i))) = bdyVtx W T k ℓ (i + 1) := by
  exact (congrArg (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail (gluedRev_linkDart W T k ℓ i)).trans
    (gluedTail_extLink W T k ℓ i)
open Classical in
noncomputable def coreVOf : Finset (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV :=
  Finset.univ.image (Sum.inl : { v : Fin (seamOf W T k ℓ).toDelaunaySeamData.n //
      (((seamOf W T k ℓ).toDelaunaySeamData.phys)).vMap v = none } → (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV) ∪
    ((W.patchDarts.image Prod.fst).subtype
      (fun z => ∃ dir : ZMod 6, (z, dir) ∉ (((seamOf W T k ℓ).toDelaunaySeamData.phys)).patchDarts)).image
      (Sum.inr : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).ExtLatV → (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV)
lemma inl_mem_coreV (v : { v : Fin (seamOf W T k ℓ).toDelaunaySeamData.n // (((seamOf W T k ℓ).toDelaunaySeamData.phys)).vMap v = none }) :
    (Sum.inl v : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV) ∈ coreVOf W T k ℓ := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
lemma inr_mem_coreV_iff (z : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).ExtLatV) :
    (Sum.inr z : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV) ∈ coreVOf W T k ℓ ↔
      ∃ dir : ZMod 6, (z.1, dir) ∈ W.patchDarts := by
  classical
  unfold coreVOf
  rw [Finset.mem_union]
  constructor
  · rintro (h | h)
    · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h
      exact (Sum.inl_ne_inr hv).elim
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      cases Sum.inr.inj he
      obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp (Finset.mem_subtype.mp hy)
      exact ⟨x.2, hxz ▸ hx⟩
  · rintro ⟨dir, h⟩
    exact Or.inr (Finset.mem_image.mpr
      ⟨z, Finset.mem_subtype.mpr (Finset.mem_image.mpr ⟨_, h, rfl⟩), rfl⟩)
lemma bdyVtx_mem_coreV (i : ZMod m) : bdyVtx W T k ℓ i ∈ coreVOf W T k ℓ :=
  (inr_mem_coreV_iff W T k ℓ _).mpr ⟨(W.p i).2, W.p_mem_patch i⟩
lemma embedV_mem_coreV (v : Fin W.n) : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV v ∈ coreVOf W T k ℓ := by
  by_cases h : ∃ i, W.c i = v
  · obtain ⟨i, rfl⟩ := h
    rw [embedV_c]
    exact bdyVtx_mem_coreV W T k ℓ i
  · rw [embedV_int W T k ℓ v ((W.vMap_eq_none_iff v).mpr (not_exists.mp h))]
    exact inl_mem_coreV W T k ℓ _
end Glued
end ErdosOler.Disk
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4 ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Foundations.F1
open ErdosOler.Structure
section
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
def Rot : Prop := ∀ d₁ d₂ : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedD, (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail d₁ = (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail d₂ →
  ∃ r : ℕ, (((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext.symm.trans (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev)^[r]) d₁ = d₂
noncomputable abbrev gt (h : Rot W T k ℓ) : DartTriangulation (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedD :=
  (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTriangulation h
noncomputable def faceDeg (v : Fin W.n) : ℕ :=
  (Finset.univ.filter fun d : FaceDart T.F => dartTail d = v).card
end
def RotationTransitive : Prop := ∀ (m : ℕ) [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ),
  Rot W T k ℓ
def Degrees : Prop := ∀ (m : ℕ) [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
  (h : Rot W T k ℓ),
  (∀ v hv, (gt W T k ℓ h).deg (Sum.inl ⟨v, hv⟩) = faceDeg W T v) ∧
  (∀ i, (gt W T k ℓ h).deg (bdyVtx W T k ℓ (i + 1)) =
    faceDeg W T (W.c (i + 1)) + 3 + W.turn i) ∧
  (∀ v, v ∉ coreVOf W T k ℓ → (gt W T k ℓ h).deg v = 6) ∧
  ∀ i, W.turn i = 0 → ((gt W T k ℓ h).vrot^[3])
    ((gt W T k ℓ h).rev (Sum.inl (linkDart W T i))) = Sum.inl (linkDart W T (i + 1))
def GluedConnected : Prop := ∀ (m : ℕ) [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
  (h : Rot W T k ℓ), IsConnected (gt W T k ℓ h)
def DefectSum : Prop := ∀ (m : ℕ) [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
  (h : Rot W T k ℓ), ∑ v ∈ coreVOf W T k ℓ, (gt W T k ℓ h).defect v = 0
end ErdosOler.Disk
end
section
namespace ErdosOler.Disk
open ErdosOler.M2 ErdosOler.M4 ErdosOler.Close1 ErdosOler.Foundations.F1 ErdosOler.Structure
section Lattice
variable {m : ℕ} [NeZero m] (W : Walls m)
lemma rot_stdRev_symm (z : Eisenstein) (k : ZMod 6) :
    stdRev (stdFnext.symm (z, k)) = (z, k + 1) :=
  stdVrot_eq (z, k)
lemma patch_fnext_symm {x : Eisenstein × ZMod 6} (h : x ∈ W.patchDarts) :
    stdFnext.symm x ∈ W.patchDarts := by
  have h1 : stdFnext.symm x = stdFnext (stdFnext x) :=
    stdFnext.symm_apply_eq.mpr (stdLattice.fnext_cube x).symm
  rw [h1]
  exact W.patch_fnext _ (W.patch_fnext _ h)
lemma patch_leave {z : Eisenstein} {k : ZMod 6} (h : (z, k) ∈ W.patchDarts)
    (h' : (z, k + 1) ∉ W.patchDarts) :
    ∃ x, (W.p (x + 1)).1 = z ∧ stdRev (W.p x) = (z, k + 1) := by
  have h1 := patch_fnext_symm W h
  have h2 : stdRev (stdFnext.symm (z, k)) ∉ W.patchDarts := by rwa [rot_stdRev_symm]
  obtain ⟨x, hx⟩ := W.p_surj _ h1 h2
  have h3 : stdRev (W.p x) = (z, k + 1) := by rw [hx, rot_stdRev_symm]
  exact ⟨x, (W.extLink_tail x).symm.trans (congrArg Prod.fst h3), h3⟩
lemma patch_enter {z : Eisenstein} {k : ZMod 6} (h : (z, k) ∉ W.patchDarts)
    (h' : (z, k + 1) ∈ W.patchDarts) : ∃ x, W.p x = (z, k + 1) := by
  refine W.p_surj _ h' fun hr => h ?_
  have h1 : stdRev (z, k + 1) = stdFnext.symm (z, k) := by
    rw [← rot_stdRev_symm]
    exact stdLattice.rev_rev _
  have h2 := W.patch_fnext _ (h1 ▸ hr)
  rwa [Equiv.apply_symm_apply] at h2
lemma all_ext {z : Eisenstein} (hz : ∀ x, (W.p x).1 ≠ z)
    (h : ∃ k : ZMod 6, (z, k) ∉ W.patchDarts) (k : ZMod 6) : (z, k) ∉ W.patchDarts := by
  obtain ⟨k0, h0⟩ := h
  have step : ∀ j : ℕ, (z, k0 + j) ∉ W.patchDarts := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      intro hm
      rw [Nat.cast_succ, ← add_assoc] at hm
      obtain ⟨x, hx⟩ := patch_enter W ih hm
      exact hz x (congrArg Prod.fst hx)
  have := step (k - k0).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
def extDir (i : ZMod m) (j : ℕ) : ZMod 6 := (W.p i).2 + 3 + j
lemma stdRev_p_eq (i : ZMod m) : stdRev (W.p i) = ((W.p (i + 1)).1, extDir W i 0) := by
  refine Prod.ext (W.extLink_tail i) ?_
  change (W.p i).2 + 3 = (W.p i).2 + 3 + ((0 : ℕ) : ZMod 6)
  rw [Nat.cast_zero, add_zero]
lemma p_succ_dir (i : ZMod m) : (W.p (i + 1)).2 = extDir W i (3 + W.turn i) := by
  rw [W.p_turn]
  unfold extDir
  have h : (3 : ZMod 6) + 3 = 0 := by decide
  push_cast
  linear_combination -h
lemma extDir_notMem (i : ZMod m) (j : ℕ) (hj : j < 3 + W.turn i) :
    ((W.p (i + 1)).1, extDir W i j) ∉ W.patchDarts := by
  induction j with
  | zero => exact stdRev_p_eq W i ▸ W.stdRev_p_notMem i
  | succ j ih =>
    intro hm
    have hs : extDir W i (j + 1) = extDir W i j + 1 := by
      unfold extDir
      rw [Nat.cast_succ, ← add_assoc]
    rw [hs] at hm
    obtain ⟨x, hx⟩ := patch_enter W (ih (by omega)) hm
    have hx1 := congrArg Prod.fst hx
    obtain rfl : x = i + 1 := W.p_tail_inj hx1
    have h1 := (p_succ_dir W i).symm.trans ((congrArg Prod.snd hx).trans hs.symm)
    have key : ∀ t < 3, ∀ j < 5, j + 1 < 3 + t →
        ((3 + t : ℕ) : ZMod 6) ≠ ((j + 1 : ℕ) : ZMod 6) := by
      decide
    have ht := W.turn_le i
    exact key _ (by omega) j (by omega) hj (add_left_cancel h1)
lemma extDir_mem (i : ZMod m) (j : ℕ) (hj : 3 + W.turn i ≤ j) (hj6 : j < 6) :
    ((W.p (i + 1)).1, extDir W i j) ∈ W.patchDarts := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [← p_succ_dir]
    exact W.p_mem_patch (i + 1)
  | succ j _ ih =>
    by_contra hm
    have hs : extDir W i (j + 1) = extDir W i j + 1 := by
      unfold extDir
      rw [Nat.cast_succ, ← add_assoc]
    rw [hs] at hm
    obtain ⟨x, hx, hr⟩ := patch_leave W (ih (by omega)) hm
    obtain rfl : x = i := add_right_cancel (W.p_tail_inj hx)
    have h1 := (congrArg Prod.snd ((stdRev_p_eq W x).symm.trans hr)).trans hs.symm
    have key : ∀ j : ℕ, j < 6 → 0 < j → ((0 : ℕ) : ZMod 6) ≠ (j : ZMod 6) := by decide
    exact key (j + 1) hj6 (by omega) (add_left_cancel h1)
lemma exists_extDir (i : ZMod m) {d : ZMod 6} (h : ((W.p (i + 1)).1, d) ∉ W.patchDarts) :
    ∃ j < 3 + W.turn i, extDir W i j = d := by
  have hd : extDir W i (d - extDir W i 0).val = d := by
    unfold extDir
    rw [ZMod.natCast_zmod_val, Nat.cast_zero]
    ring
  refine ⟨_, ?_, hd⟩
  by_contra hc
  exact h (hd ▸ extDir_mem W i _ (by omega) (ZMod.val_lt _))
end Lattice
lemma orbit_join {α : Type*} {f : α → α} {b d₁ d₂ : α} {N : ℕ} (hN : 0 < N) (hb : f^[N] b = b)
    (h₁ : ∃ a, f^[a] b = d₁) (h₂ : ∃ c, f^[c] b = d₂) : ∃ r, f^[r] d₁ = d₂ := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨c, rfl⟩ := h₂
  refine ⟨c + (N * a - a), ?_⟩
  have h : a ≤ N * a := Nat.le_mul_of_pos_left a hN
  rw [← Function.iterate_add_apply, Nat.add_assoc, Nat.sub_add_cancel h,
    Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hb]
section Glued
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
lemma vr_step {d e : FaceDart T.F} (h : dartEdge e = (dartEdge ((dartFnext T.F).symm d)).swap) :
    ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext.symm.trans (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev) (Sum.inl d) = Sum.inl e :=
  gluedRev_inl_of_twin W T k ℓ h
lemma vr_walk {g : ℕ → FaceDart T.F} {r : ℕ}
    (hg : ∀ j < r, dartEdge (g (j + 1)) = (dartEdge ((dartFnext T.F).symm (g j))).swap) :
    ∀ j ≤ r, (((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext.symm.trans (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev))^[j] (Sum.inl (g 0)) = Sum.inl (g j) := by
  intro j
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact vr_step W T k ℓ (hg j hj)
lemma vr_ext {z : Eisenstein} {d : ZMod 6} (h : (z, d) ∉ W.patchDarts)
    (h' : (z, d + 1) ∉ W.patchDarts) :
    ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext.symm.trans (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev) (Sum.inr ⟨(z, d), h⟩) = Sum.inr ⟨(z, d + 1), h'⟩ := by
  have h1 : stdFnext.symm (z, d) ∉ W.patchDarts := fun hm => h (by
    have := W.patch_fnext _ hm
    rwa [Equiv.apply_symm_apply] at this)
  have h2 : stdRev (stdFnext.symm (z, d)) ∉ W.patchDarts := by rwa [rot_stdRev_symm]
  refine (gluedRev_inr_ext W T k ℓ ⟨_, h1⟩ h2).trans ?_
  exact congrArg Sum.inr (Subtype.ext (rot_stdRev_symm z d))
def sectorDart (i : ZMod m) (j : ℕ) (hj : j < 3 + W.turn i) : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedD :=
  Sum.inr ⟨((W.p (i + 1)).1, extDir W i j), extDir_notMem W i j hj⟩
lemma gluedRev_linkDart_sector (i : ZMod m) :
    (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev (Sum.inl (linkDart W T i)) = sectorDart W T k ℓ i 0 (by omega) :=
  (gluedRev_linkDart W T k ℓ i).trans (congrArg Sum.inr (Subtype.ext (stdRev_p_eq W i)))
lemma vr_sector (i : ZMod m) (j : ℕ) (hj : j < 3 + W.turn i) :
    (((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext.symm.trans (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev))^[j] (sectorDart W T k ℓ i 0 (by omega)) = sectorDart W T k ℓ i j hj := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hs : extDir W i (j + 1) = extDir W i j + 1 := by
      unfold extDir
      rw [Nat.cast_succ, ← add_assoc]
    refine (vr_ext W T k ℓ (extDir_notMem W i j (by omega))
      (hs ▸ extDir_notMem W i (j + 1) hj)).trans ?_
    exact congrArg Sum.inr (Subtype.ext (Prod.ext rfl hs.symm))
lemma vr_sector_last (i : ZMod m) :
    (((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext.symm.trans (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev))^[3 + W.turn i] (sectorDart W T k ℓ i 0 (by omega)) =
      Sum.inl (linkDart W T (i + 1)) := by
  have hj : 2 + W.turn i < 3 + W.turn i := by omega
  refine (congrArg (fun n => (((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext.symm.trans (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev))^[n] (sectorDart W T k ℓ i 0 (by omega)))
    (show 3 + W.turn i = (2 + W.turn i) + 1 by omega)).trans ?_
  rw [Function.iterate_succ_apply', vr_sector W T k ℓ i _ hj]
  have hs : extDir W i (2 + W.turn i) + 1 = (W.p (i + 1)).2 := by
    rw [p_succ_dir]
    unfold extDir
    rw [add_assoc, ← Nat.cast_succ]
    congr 2
    omega
  have h1 : stdFnext.symm ((W.p (i + 1)).1, extDir W i (2 + W.turn i)) =
      stdRev (W.p (i + 1)) := by
    have h := rot_stdRev_symm (W.p (i + 1)).1 (extDir W i (2 + W.turn i))
    rw [hs] at h
    exact (stdLattice.rev_rev _).symm.trans (congrArg stdRev h)
  refine Eq.trans ?_ (gluedRev_extLink W T k ℓ (i + 1))
  exact congrArg (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev (congrArg Sum.inr (Subtype.ext h1))
lemma gluedTail_inl_eq_bdy (d : FaceDart T.F) (i : ZMod m) :
    (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail (Sum.inl d) = bdyVtx W T k ℓ i ↔ dartTail d = W.c i := by
  refine ⟨fun h => ?_, gluedTail_inl_c W T k ℓ d i⟩
  by_cases hc : ∃ x, W.c x = dartTail d
  · obtain ⟨x, hx⟩ := hc
    rw [bdyVtx_injective W T k ℓ ((gluedTail_inl_c W T k ℓ d x hx.symm).symm.trans h)] at hx
    exact hx.symm
  · have hn := (W.vMap_eq_none_iff _).mpr (not_exists.mp hc)
    exact (Sum.inl_ne_inr ((gluedTail_inl_int W T k ℓ d hn).symm.trans h)).elim
lemma exists_sector (i : ZMod m) (x : { x : Eisenstein × ZMod 6 // x ∉ W.patchDarts })
    (h : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail (Sum.inr x) = bdyVtx W T k ℓ (i + 1)) :
    ∃ j, ∃ hj : j < 3 + W.turn i, sectorDart W T k ℓ i j hj = Sum.inr x := by
  have h1 : x.1.1 = (W.p (i + 1)).1 := congrArg Subtype.val (Sum.inr.inj h)
  have h2 : ((W.p (i + 1)).1, x.1.2) = x.1 := Prod.ext h1.symm rfl
  obtain ⟨j, hj, hd⟩ := exists_extDir W i (h2.symm ▸ x.2)
  refine ⟨j, hj, congrArg Sum.inr (Subtype.ext ?_)⟩
  change ((W.p (i + 1)).1, extDir W i j) = x.1
  rw [hd]
  exact h2
lemma rot_bdy (i : ZMod m) (d₁ d₂ : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedD)
    (h₁ : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail d₁ = bdyVtx W T k ℓ (i + 1))
    (h₂ : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail d₂ = bdyVtx W T k ℓ (i + 1)) : ∃ r, (((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext.symm.trans (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev))^[r] d₁ = d₂ := by
  have hB : ∀ e ∈ W.B, (e.1 = W.c (i + 1) → e.2 = W.c (i + 1 + 1)) ∧
      (e.2 = W.c (i + 1) → e.1 = W.c i) := by
    intro e he
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
    exact ⟨fun h => congrArg (fun y => W.c (y + 1)) (W.c_inj h),
      fun h => congrArg W.c (add_right_cancel (W.c_inj h))⟩
  obtain ⟨r, g, hg0, hgr, hg, hall, -⟩ := boundaryFan W.n W.q W.B T.F T.hV (W.c i) (W.c (i + 1))
    (W.c (i + 1 + 1)) (W.link_mem i) (W.link_mem (i + 1)) hB
  have h0 : g 0 = linkDart W T (i + 1) := eq_linkDart W T hg0
  have hr : (dartFnext T.F).symm (g r) = linkDart W T i := eq_linkDart W T hgr
  have hlast : (((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext.symm.trans (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev))^[r + 1] (Sum.inl (g 0)) = sectorDart W T k ℓ i 0 (by omega) := by
    rw [Function.iterate_succ_apply', vr_walk W T k ℓ hg r le_rfl]
    exact (congrArg (fun x => (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev (Sum.inl x)) hr).trans
      (gluedRev_linkDart_sector W T k ℓ i)
  have hper : (((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext.symm.trans (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev))^[(3 + W.turn i) + (r + 1)] (Sum.inl (g 0)) = Sum.inl (g 0) := by
    rw [Function.iterate_add_apply, hlast, vr_sector_last, h0]
  have key : ∀ d : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedD, (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail d = bdyVtx W T k ℓ (i + 1) →
      ∃ a, (((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext.symm.trans (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev))^[a] (Sum.inl (g 0)) = d := by
    intro d hd
    cases d with
    | inl f =>
      obtain ⟨j, hj, rfl⟩ := hall f ((gluedTail_inl_eq_bdy W T k ℓ f _).mp hd)
      exact ⟨j, vr_walk W T k ℓ hg j hj⟩
    | inr x =>
      obtain ⟨j, hj, h⟩ := exists_sector W T k ℓ i x hd
      refine ⟨j + (r + 1), ?_⟩
      exact (Function.iterate_add_apply _ _ _ _).trans
        ((congrArg _ hlast).trans ((vr_sector W T k ℓ i j hj).trans h))
  exact orbit_join (by omega) hper (key d₁ h₁) (key d₂ h₂)
lemma rot_int (v : Fin W.n) (hv : ∀ i, W.c i ≠ v) (d d' : FaceDart T.F) (hd : dartTail d = v)
    (hd' : dartTail d' = v) : ∃ r, (((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext.symm.trans (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev))^[r] (Sum.inl d) = Sum.inl d' := by
  have hB : ∀ e ∈ W.B, e.1 ≠ v ∧ e.2 ≠ v := by
    intro e he
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
    exact ⟨hv x, hv (x + 1)⟩
  obtain ⟨r, g, hg0, hgr, hg⟩ := (interiorFan W.n W.q W.B T.F T.hV v hB).1 d d' hd hd'
  refine ⟨r, ?_⟩
  rw [← hg0, ← hgr]
  exact vr_walk W T k ℓ hg r le_rfl
lemma dart_ext (z : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).ExtLatV) (hz : ∀ x, (W.p x).1 ≠ z.1) (d : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedD)
    (hd : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail d = Sum.inr z) :
    ∃ dir : ZMod 6, ∃ h : (z.1, dir) ∉ W.patchDarts, d = Sum.inr ⟨(z.1, dir), h⟩ := by
  cases d with
  | inl f =>
    exfalso
    by_cases hc : ∃ x, W.c x = dartTail f
    · obtain ⟨x, hx⟩ := hc
      have h := (gluedTail_inl_c W T k ℓ f x hx.symm).symm.trans hd
      exact hz x (congrArg Subtype.val (Sum.inr.inj h))
    · have hn := (W.vMap_eq_none_iff _).mpr (not_exists.mp hc)
      exact Sum.inl_ne_inr ((gluedTail_inl_int W T k ℓ f hn).symm.trans hd)
  | inr x =>
    have h1 : x.1.1 = z.1 := congrArg Subtype.val (Sum.inr.inj hd)
    have h2 : (z.1, x.1.2) = x.1 := Prod.ext h1.symm rfl
    exact ⟨x.1.2, h2.symm ▸ x.2, congrArg Sum.inr (Subtype.ext h2.symm)⟩
lemma rot_out (z : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).ExtLatV) (hz : ∀ x, (W.p x).1 ≠ z.1) (d₁ d₂ : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedD)
    (h₁ : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail d₁ = Sum.inr z) (h₂ : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail d₂ = Sum.inr z) :
    ∃ r, (((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext.symm.trans (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev))^[r] d₁ = d₂ := by
  obtain ⟨a, ha, rfl⟩ := dart_ext W T k ℓ z hz d₁ h₁
  obtain ⟨b, hb, rfl⟩ := dart_ext W T k ℓ z hz d₂ h₂
  have hall := all_ext W hz z.2
  have step : ∀ j : ℕ, (((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext.symm.trans (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedRev))^[j] (Sum.inr ⟨(z.1, a), ha⟩) =
      Sum.inr ⟨(z.1, a + j), hall _⟩ := by
    intro j
    induction j with
    | zero => exact congrArg Sum.inr (Subtype.ext (by simp))
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      refine (vr_ext W T k ℓ (hall _) (hall _)).trans ?_
      exact congrArg Sum.inr (Subtype.ext (by simp [add_assoc]))
  refine ⟨(b - a).val, (step _).trans (congrArg Sum.inr (Subtype.ext ?_))⟩
  rw [ZMod.natCast_zmod_val, add_sub_cancel]
lemma rot_glued : Rot W T k ℓ := by
  intro d₁ d₂ h
  obtain ⟨v, hv⟩ : ∃ v, (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail d₁ = v := ⟨_, rfl⟩
  have hv₂ : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail d₂ = v := h.symm.trans hv
  rcases v with ⟨v, hn⟩ | z
  · have hc : ∀ i, W.c i ≠ v := (W.vMap_eq_none_iff v).mp hn
    have face : ∀ d : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedD, (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail d = Sum.inl ⟨v, hn⟩ →
        ∃ f : FaceDart T.F, dartTail f = v ∧ d = Sum.inl f := by
      intro d hd
      cases d with
      | inl f =>
        by_cases hx : ∃ x, W.c x = dartTail f
        · obtain ⟨x, hx⟩ := hx
          exact (Sum.inr_ne_inl ((gluedTail_inl_c W T k ℓ f x hx.symm).symm.trans hd)).elim
        · have hn' := (W.vMap_eq_none_iff _).mpr (not_exists.mp hx)
          have h := (gluedTail_inl_int W T k ℓ f hn').symm.trans hd
          exact ⟨f, congrArg Subtype.val (Sum.inl.inj h), rfl⟩
      | inr x => exact (Sum.inr_ne_inl hd).elim
    obtain ⟨f₁, hf₁, rfl⟩ := face d₁ hv
    obtain ⟨f₂, hf₂, rfl⟩ := face d₂ hv₂
    exact rot_int W T k ℓ v hc f₁ f₂ hf₁ hf₂
  · by_cases hz : ∃ x, (W.p x).1 = z.1
    · obtain ⟨x, hx⟩ := hz
      obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 := ⟨x - 1, (sub_add_cancel x 1).symm⟩
      have hzb : (Sum.inr z : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV) = bdyVtx W T k ℓ (i + 1) :=
        congrArg Sum.inr (Subtype.ext hx.symm)
      exact rot_bdy W T k ℓ i d₁ d₂ (hv.trans hzb) (hv₂.trans hzb)
    · exact rot_out W T k ℓ z (not_exists.mp hz) d₁ d₂ hv hv₂
variable (h : Rot W T k ℓ)
lemma deg_int (v : Fin W.n) (hv : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).vMap v = none) :
    (gt W T k ℓ h).deg (Sum.inl ⟨v, hv⟩) = faceDeg W T v := by
  classical
  have hfib : (gt W T k ℓ h).dartFiber (Sum.inl ⟨v, hv⟩) =
      (Finset.univ.filter fun d : FaceDart T.F => dartTail d = v).image
        (Sum.inl : FaceDart T.F → (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedD) := by
    ext d
    refine (DartTriangulation.mem_dartFiber _).trans (Iff.trans ?_ Finset.mem_image.symm)
    constructor
    · intro hd
      change (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail d = Sum.inl ⟨v, hv⟩ at hd
      cases d with
      | inl f =>
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        by_cases hx : ∃ x, W.c x = dartTail f
        · obtain ⟨x, hx⟩ := hx
          exact (Sum.inr_ne_inl ((gluedTail_inl_c W T k ℓ f x hx.symm).symm.trans hd)).elim
        · have hn' := (W.vMap_eq_none_iff _).mpr (not_exists.mp hx)
          have h := (gluedTail_inl_int W T k ℓ f hn').symm.trans hd
          exact congrArg Subtype.val (Sum.inl.inj h)
      | inr x => exact (Sum.inr_ne_inl hd).elim
    · rintro ⟨f, hf, rfl⟩
      have hf := (Finset.mem_filter.mp hf).2
      subst hf
      exact gluedTail_inl_int W T k ℓ f hv
  unfold DartTriangulation.deg faceDeg
  rw [hfib]
  exact Finset.card_image_of_injective _ Sum.inl_injective
lemma deg_bdy (i : ZMod m) : (gt W T k ℓ h).deg (bdyVtx W T k ℓ (i + 1)) =
    faceDeg W T (W.c (i + 1)) + 3 + W.turn i := by
  classical
  let F := Finset.univ.filter fun d : FaceDart T.F => dartTail d = W.c (i + 1)
  let s : Fin (3 + W.turn i) → (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedD := fun j => sectorDart W T k ℓ i j.1 j.2
  have hfib : (gt W T k ℓ h).dartFiber (bdyVtx W T k ℓ (i + 1)) =
      F.image (Sum.inl : FaceDart T.F → (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedD) ∪ Finset.univ.image s := by
    ext d
    refine (DartTriangulation.mem_dartFiber _).trans (Iff.trans ?_
      (Finset.mem_union.trans (or_congr Finset.mem_image Finset.mem_image)).symm)
    constructor
    · intro hd
      change (((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail d = bdyVtx W T k ℓ (i + 1) at hd
      cases d with
      | inl f =>
        exact Or.inl ⟨f, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (gluedTail_inl_eq_bdy W T k ℓ f _).mp hd⟩, rfl⟩
      | inr x =>
        obtain ⟨j, hj, h⟩ := exists_sector W T k ℓ i x hd
        exact Or.inr ⟨⟨j, hj⟩, Finset.mem_univ _, h⟩
    · rintro (⟨f, hf, rfl⟩ | ⟨j, -, rfl⟩)
      · exact gluedTail_inl_c W T k ℓ f _ (Finset.mem_filter.mp hf).2
      · exact congrArg Sum.inr (Subtype.ext rfl)
  have hs : Function.Injective s := by
    intro a b hab
    have h1 : extDir W i a.1 = extDir W i b.1 :=
      congrArg (fun x : { x : Eisenstein × ZMod 6 // x ∉ W.patchDarts } => x.1.2)
        (Sum.inr.inj hab)
    have h2 := congrArg ZMod.val (add_left_cancel h1)
    have ht := W.turn_le i
    have ha := a.2
    have hb := b.2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
    exact Fin.ext h2
  have hdisj : Disjoint (F.image (Sum.inl : FaceDart T.F → (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedD))
      (Finset.univ.image s) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hd'
    exact Sum.inr_ne_inl hj
  have hcard : (F.image (Sum.inl : FaceDart T.F → (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedD) ∪ Finset.univ.image s).card =
      F.card + (3 + W.turn i) :=
    (Finset.card_union_of_disjoint hdisj).trans (congrArg₂ _
      (Finset.card_image_of_injective _ Sum.inl_injective)
      ((Finset.card_image_of_injective _ hs).trans
        (Finset.card_univ.trans (Fintype.card_fin _))))
  exact (congrArg Finset.card hfib).trans (hcard.trans (Nat.add_assoc _ _ _).symm)
lemma deg_out (v : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV) (hv : v ∉ coreVOf W T k ℓ) : (gt W T k ℓ h).deg v = 6 := by
  rcases v with v | z
  · exact (hv (inl_mem_coreV W T k ℓ v)).elim
  · have hz : ∀ x, (W.p x).1 ≠ z.1 := fun x hx => hv
      ((inr_mem_coreV_iff W T k ℓ z).mpr ⟨(W.p x).2, hx ▸ W.p_mem_patch x⟩)
    have hno : ∀ u : Fin W.n, W.vMap u ≠ some z.1 := fun u hu => by
      obtain ⟨x, -, hx⟩ := W.vMap_eq_some hu
      exact hz x hx
    have hall : ∀ dir : ZMod 6, (z.1, dir) ∉ W.patchDarts := fun dir hm =>
      hv ((inr_mem_coreV_iff W T k ℓ z).mpr ⟨dir, hm⟩)
    exact (glued_deg_six_outside_patch (((seamOf W T k ℓ).toDelaunaySeamData.phys)) h z hno hall).1
end Glued
theorem rotationTransitive : RotationTransitive := fun _ _ W T k ℓ => rot_glued W T k ℓ
theorem degrees : Degrees := by
  intro m _ W T k ℓ h
  refine ⟨deg_int W T k ℓ h, deg_bdy W T k ℓ h, deg_out W T k ℓ h, fun i hi => ?_⟩
  have h3 : 3 = 3 + W.turn i := by omega
  exact (congrArg _ (gluedRev_linkDart_sector W T k ℓ i)).trans
    ((congrArg (fun n => _^[n] _) h3).trans (vr_sector_last W T k ℓ i))
end ErdosOler.Disk
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4 ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Foundations.F1
open ErdosOler.Structure
def LatStep (a b : Eisenstein) : Prop := ∃ k : ZMod 6, b = a + Eisenstein.rot k
lemma eisenstein_eq {a b : Eisenstein} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a
  cases b
  cases h1
  cases h2
  rfl
lemma latPath_int (k k' : ZMod 6) (e : Eisenstein) (hk : Eisenstein.rot k = e)
    (hk' : Eisenstein.rot k' = ⟨-e.re, -e.im⟩) (a : Eisenstein) (n : ℤ) :
    Relation.ReflTransGen LatStep a ⟨a.re + n * e.re, a.im + n * e.im⟩ := by
  induction n using Int.induction_on with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ n ih =>
    refine ih.tail ⟨k, ?_⟩
    rw [hk]
    refine eisenstein_eq ?_ ?_ <;> simp only [Eisenstein.add_re, Eisenstein.add_im] <;> ring
  | pred n ih =>
    refine ih.tail ⟨k', ?_⟩
    rw [hk']
    refine eisenstein_eq ?_ ?_ <;> simp only [Eisenstein.add_re, Eisenstein.add_im] <;> ring
lemma latPath (a b : Eisenstein) : Relation.ReflTransGen LatStep a b := by
  have h1 := latPath_int 0 3 ⟨1, 0⟩ rfl rfl a (b.re - a.re)
  have h2 := latPath_int 1 4 ⟨0, 1⟩ rfl rfl
    ⟨a.re + (b.re - a.re) * 1, a.im + (b.re - a.re) * 0⟩ (b.im - a.im)
  have h := h1.trans h2
  have e : (⟨a.re + (b.re - a.re) * 1 + (b.im - a.im) * 0,
      a.im + (b.re - a.re) * 0 + (b.im - a.im) * 1⟩ : Eisenstein) = b := by
    refine eisenstein_eq ?_ ?_ <;> dsimp only <;> ring
  rwa [e] at h
lemma exists_first (P : ZMod 6 → Prop) (h1 : ∃ k, P k) (h2 : ∃ k, ¬ P k) :
    ∃ k, P k ∧ ¬ P (k + 5) := by
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hall : ∀ n : ℕ, P (k + 5 * (n : ZMod 6)) := by
    intro n
    induction n with
    | zero => simpa using hk
    | succ n ih =>
      have := h _ ih
      rwa [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
  have e : ∀ k j : ZMod 6, k + 5 * (((5 * (j - k)).val : ℕ) : ZMod 6) = j := by decide
  exact hj (e k j ▸ hall _)
section
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W)
lemma exists_p_tail {z : Eisenstein} (h1 : ∃ k : ZMod 6, (z, k) ∈ W.patchDarts)
    (h2 : ∃ k : ZMod 6, (z, k) ∉ W.patchDarts) : ∃ i, (W.p i).1 = z := by
  obtain ⟨k, hk, hk'⟩ := exists_first (fun k => (z, k) ∈ W.patchDarts) h1 h2
  have hrev : stdRev (z, k) ∉ W.patchDarts := by
    intro h
    have h3 := W.patch_fnext _ h
    have e : stdFnext (stdRev (z, k)) = (z, k + 5) := by
      change (z + Eisenstein.rot k + Eisenstein.rot (k + 3), k + 3 + 2) = (z, k + 5)
      rw [Eisenstein.rot_add_three, add_assoc k]
      exact Prod.ext (by dsimp only; abel) rfl
    exact hk' (e ▸ h3)
  obtain ⟨i, hi⟩ := W.p_surj _ hk hrev
  exact ⟨i, by rw [hi]⟩
lemma sum_faceDeg : ∑ v : Fin W.n, faceDeg W T v = 3 * T.F.card := by
  unfold faceDeg
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _), Finset.card_univ]
  change Fintype.card ({ t // t ∈ T.F } × Fin 3) = 3 * T.F.card
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
variable (k : ℕ) (ℓ : ℝ)
lemma embedV_injective' : Function.Injective (fun v : Fin W.n => (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV v) := by
  intro u v h
  dsimp only at h
  by_cases hu : ∃ i, W.c i = u
  · obtain ⟨i, rfl⟩ := hu
    by_cases hv : ∃ j, W.c j = v
    · obtain ⟨j, rfl⟩ := hv
      rw [embedV_c, embedV_c] at h
      rw [bdyVtx_injective W T k ℓ h]
    · rw [embedV_c, embedV_int W T k ℓ v ((W.vMap_eq_none_iff v).mpr (not_exists.mp hv))] at h
      exact (Sum.inr_ne_inl h).elim
  · have hu' := (W.vMap_eq_none_iff u).mpr (not_exists.mp hu)
    by_cases hv : ∃ j, W.c j = v
    · obtain ⟨j, rfl⟩ := hv
      rw [embedV_c, embedV_int W T k ℓ u hu'] at h
      exact (Sum.inl_ne_inr h).elim
    · have hv' := (W.vMap_eq_none_iff v).mpr (not_exists.mp hv)
      rw [embedV_int W T k ℓ u hu', embedV_int W T k ℓ v hv'] at h
      exact congrArg Subtype.val (Sum.inl.inj h)
lemma coreV_eq_image [DecidableEq (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV] :
    coreVOf W T k ℓ = Finset.univ.image (fun v : Fin W.n => (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV v) := by
  ext x
  constructor
  · intro hx
    refine Finset.mem_image.mpr ?_
    rcases x with v | z
    · exact ⟨v.1, Finset.mem_univ _, embedV_int W T k ℓ v.1 v.2⟩
    · obtain ⟨i, hi⟩ := exists_p_tail W ((inr_mem_coreV_iff W T k ℓ z).mp hx) z.2
      refine ⟨W.c i, Finset.mem_univ _, (embedV_c W T k ℓ i).trans ?_⟩
      exact congrArg Sum.inr (Subtype.ext hi)
  · intro hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact embedV_mem_coreV W T k ℓ v
lemma deg_embedV (hG : Degrees) (h : Rot W T k ℓ) (v : Fin W.n) :
    (gt W T k ℓ h).deg ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV v) =
      faceDeg W T v + ∑ i : ZMod m with W.c (i + 1) = v, (3 + W.turn i) := by
  by_cases hv : ∃ j, W.c j = v
  · obtain ⟨j, rfl⟩ := hv
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, (sub_add_cancel j 1).symm⟩
    have hf : (Finset.univ.filter fun i' : ZMod m => W.c (i' + 1) = W.c (i + 1)) = {i} := by
      ext i'
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h' => add_right_cancel (W.c_inj h'.2), fun h' => ⟨Finset.mem_univ _, h' ▸ rfl⟩⟩
    rw [hf, Finset.sum_singleton, ← add_assoc]
    exact (congrArg _ (embedV_c W T k ℓ (i + 1))).trans ((hG m W T k ℓ h).2.1 i)
  · have hv' := (W.vMap_eq_none_iff v).mpr (not_exists.mp hv)
    have hf : (Finset.univ.filter fun i : ZMod m => W.c (i + 1) = v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ hi => hv ⟨_, hi⟩
    rw [hf, Finset.sum_empty, add_zero]
    exact (congrArg _ (embedV_int W T k ℓ v hv')).trans ((hG m W T k ℓ h).1 v hv')
lemma sum_deg (hG : Degrees) (h : Rot W T k ℓ) :
    ∑ v : Fin W.n, (gt W T k ℓ h).deg ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV v) = 6 * W.n := by
  rw [Finset.sum_congr rfl fun v _ => deg_embedV W T k ℓ hG h v, Finset.sum_add_distrib,
    sum_faceDeg, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _),
    Finset.sum_add_distrib, W.turn_sum, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]
  have := T.hcard
  omega
end
theorem defectSum (hG : Degrees) : DefectSum := by
  intro m _ W T k ℓ h
  classical
  rw [coreV_eq_image W T k ℓ,
    Finset.sum_image fun u _ v _ huv => embedV_injective' W T k ℓ huv]
  unfold DartTriangulation.defect
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_sum]
  refine sub_eq_zero.mpr ?_
  rw [sum_deg W T k ℓ hG h, nsmul_eq_mul]
  push_cast
  exact mul_comm _ _
lemma not_closed_faces {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)}
    {F G : Finset (Tri n)} (hV : IsValidTri q B F) (hsub : G ⊆ F) (hne : G.Nonempty)
    (hcl : ∀ t ∈ G, ∀ e ∈ triEdges t, ∃ t' ∈ G, e.swap ∈ triEdges t') : False := by
  have hle : ∀ e : Fin n × Fin n, (G.filter (fun t => e ∈ triEdges t)).card ≤ 1 := fun e =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hV.edge_le_one e)
  have hpos : ∀ e : Fin n × Fin n, 0 < (G.filter (fun t => e ∈ triEdges t)).card →
      0 < (G.filter (fun t => e.swap ∈ triEdges t)).card := by
    intro e he
    obtain ⟨t, ht⟩ := Finset.card_pos.mp he
    obtain ⟨ht, hte⟩ := Finset.mem_filter.mp ht
    obtain ⟨t', ht', hte'⟩ := hcl t ht e hte
    exact Finset.card_pos.mpr ⟨t', Finset.mem_filter.mpr ⟨ht', hte'⟩⟩
  have hG : IsValidTri q ∅ G :=
    { canon := fun t ht => hV.canon t (hsub ht)
      orient := fun t ht => hV.orient t (hsub ht)
      disj := fun t1 h1 t2 h2 => hV.disj t1 (hsub h1) t2 (hsub h2)
      edge_le_one := hle
      edge_bdry := fun e he => absurd he (Finset.notMem_empty e)
      edge_int := fun e _ _ => by
        have h1 := hle e
        have h2 := hle e.swap
        have h3 := hpos e
        have h4 := hpos e.swap
        rw [Prod.swap_swap] at h4
        omega }
  have h0 := valid_shoelace_sum hG 0
  rw [Finset.sum_empty] at h0
  exact (Finset.sum_pos (fun t ht => hG.orient t ht) hne).ne' h0
section
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ) (h : Rot W T k ℓ)
lemma reach_symm {u v : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV} (huv : (Relation.ReflTransGen (gt W T k ℓ h).Adj) u v) : (Relation.ReflTransGen (gt W T k ℓ h).Adj) v u := by
  have : Std.Symm (gt W T k ℓ h).Adj := ⟨fun _ _ => (gt W T k ℓ h).adj_symm⟩
  exact Std.Symm.symm _ _ huv
lemma adj_fnext (d : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedD) :
    (gt W T k ℓ h).Adj ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail d) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedTail ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).gluedFnext d)) :=
  ⟨d, rfl, ((gt W T k ℓ h).tail_fnext d).symm⟩
lemma adj_side {t : Tri W.n} (ht : t ∈ T.F) {e : Fin W.n × Fin W.n} (he : e ∈ triEdges t) :
    (gt W T k ℓ h).Adj ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV e.1) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV e.2) := by
  have key : ∀ d : FaceDart T.F, (gt W T k ℓ h).Adj ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV (dartTail d))
      ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV (dartTail (dartFnext T.F d))) := fun d => adj_fnext W T k ℓ h (Sum.inl d)
  simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact key (⟨t, ht⟩, 0)
  · exact key (⟨t, ht⟩, 1)
  · exact key (⟨t, ht⟩, 2)
lemma reach_corners {t : Tri W.n} (ht : t ∈ T.F) {u v : Fin W.n}
    (hu : u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) (hv : v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) :
    (Relation.ReflTransGen (gt W T k ℓ h).Adj) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV u) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV v) := by
  have h1 : (gt W T k ℓ h).Adj ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV t.1) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV t.2.1) :=
    adj_side W T k ℓ h ht (e := (t.1, t.2.1)) (by simp [triEdges])
  have h3 : (gt W T k ℓ h).Adj ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV t.2.2) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV t.1) :=
    adj_side W T k ℓ h ht (e := (t.2.2, t.1)) (by simp [triEdges])
  have base : ∀ w, w = t.1 ∨ w = t.2.1 ∨ w = t.2.2 →
      (Relation.ReflTransGen (gt W T k ℓ h).Adj) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV t.1) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV w) := by
    rintro w (rfl | rfl | rfl)
    · exact .refl
    · exact .single h1
    · exact .single ((gt W T k ℓ h).adj_symm h3)
  exact (reach_symm W T k ℓ h (base u hu)).trans (base v hv)
lemma reach_bdy (i : ZMod m) : (Relation.ReflTransGen (gt W T k ℓ h).Adj) (bdyVtx W T k ℓ 0) (bdyVtx W T k ℓ i) := by
  have hstep : ∀ n : ℕ, (Relation.ReflTransGen (gt W T k ℓ h).Adj) (bdyVtx W T k ℓ 0) (bdyVtx W T k ℓ n) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih =>
      refine ih.tail ⟨Sum.inl (linkDart W T n), gluedTail_linkDart W T k ℓ n, ?_⟩
      rw [Nat.cast_succ]
      exact gluedHead_linkDart W T k ℓ n
  have := hstep i.val
  rwa [ZMod.natCast_zmod_val] at this
lemma reach_point (v : Fin W.n) : (Relation.ReflTransGen (gt W T k ℓ h).Adj) (bdyVtx W T k ℓ 0) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV v) := by
  classical
  by_cases hb : ∃ i, (Relation.ReflTransGen (gt W T k ℓ h).Adj) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV v) (bdyVtx W T k ℓ i)
  · obtain ⟨i, hi⟩ := hb
    exact (reach_bdy W T k ℓ h i).trans (reach_symm W T k ℓ h hi)
  exfalso
  let G := T.F.filter fun t => (Relation.ReflTransGen (gt W T k ℓ h).Adj) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV v) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV t.1)
  have hG : ∀ t ∈ T.F, ∀ u, (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) →
      (t ∈ G ↔ (Relation.ReflTransGen (gt W T k ℓ h).Adj) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV v) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV u)) := by
    intro t ht u hu
    rw [Finset.mem_filter, and_iff_right ht]
    exact ⟨fun h' => h'.trans (reach_corners W T k ℓ h ht (Or.inl rfl) hu),
      fun h' => h'.trans (reach_corners W T k ℓ h ht hu (Or.inl rfl))⟩
  have hends : ∀ (t : Tri W.n), ∀ e ∈ triEdges t,
      (e.1 = t.1 ∨ e.1 = t.2.1 ∨ e.1 = t.2.2) ∧
        (e.2 = t.1 ∨ e.2 = t.2.1 ∨ e.2 = t.2.2) := by
    intro t e he
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp
  refine not_closed_faces (G := G) T.hV (Finset.filter_subset _ _) ?_ ?_
  · obtain ⟨d, hd⟩ := T.hused v
    have hc : v = d.1.1.1 ∨ v = d.1.1.2.1 ∨ v = d.1.1.2.2 := by
      obtain ⟨t, j⟩ := d
      subst hd
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    exact ⟨d.1.1, (hG _ d.1.2 v hc).mpr .refl⟩
  · intro t ht e he
    have htF : t ∈ T.F := (Finset.mem_filter.mp ht).1
    have h1 := (hG t htF _ (hends t e he).1).mp ht
    have hnB : e ∉ W.B := by
      intro hB
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hB
      have hi1 : W.c i = e.1 := congrArg Prod.fst hi
      refine hb ⟨i, ?_⟩
      rw [← embedV_c W T k ℓ, hi1]
      exact h1
    obtain ⟨-, t', ⟨ht', -, he'⟩, -⟩ := validTri_int_edge_pair T.hV htF he hnB
    exact ⟨t', (hG t' ht' _ (hends t' _ he').2).mpr h1, he'⟩
lemma reach_ext (z : Eisenstein) (hz : ∃ dir : ZMod 6, (z, dir) ∉ W.patchDarts) :
    (Relation.ReflTransGen (gt W T k ℓ h).Adj) (bdyVtx W T k ℓ 0) (Sum.inr ⟨z, hz⟩) := by
  have hpath := latPath z (W.p 0).1
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab _ ih =>
    by_cases ha : ∃ j : ZMod 6, (a, j) ∈ W.patchDarts
    · obtain ⟨i, hi⟩ := exists_p_tail W ha hz
      have e : bdyVtx W T k ℓ i = Sum.inr ⟨a, hz⟩ := congrArg Sum.inr (Subtype.ext hi)
      exact e ▸ reach_bdy W T k ℓ h i
    obtain ⟨j, rfl⟩ := hab
    have hx : (a, j) ∉ W.patchDarts := fun hm => ha ⟨j, hm⟩
    have hnext : stdFnext (a, j) ∉ W.patchDarts := stdFnext_notMem W ⟨(a, j), hx⟩
    refine (ih ⟨_, hnext⟩).tail ((gt W T k ℓ h).adj_symm ?_)
    exact adj_fnext W T k ℓ h (Sum.inr ⟨(a, j), hx⟩)
end
theorem gluedConnected : GluedConnected := by
  intro m _ W T k ℓ h u v
  have key : ∀ x, Relation.ReflTransGen (gt W T k ℓ h).Adj (bdyVtx W T k ℓ 0) x := by
    rintro (x | ⟨z, hz⟩)
    · exact embedV_int W T k ℓ x.1 x.2 ▸ reach_point W T k ℓ h x.1
    · exact reach_ext W T k ℓ h z hz
  exact (reach_symm W T k ℓ h (key u)).trans (key v)
end ErdosOler.Disk
end
section
namespace ErdosOler.Split
open scoped BigOperators
open Finset OMA.S_wp_erdos_oler_conjecture
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Close1B ErdosOler.Foundations.F1
open ErdosOler.Structure ErdosOler.Disk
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
/- From drdedge/erdos-oler-lean (Claude Code, claude-opus-5-6).
Specialization to closed connected exact triangulations by Codex (gpt-6). -/
section
namespace ErdosOler.Structure
open ErdosOler.M4
variable {V D : Type*}
lemma exists_iter (T : DartTriangulation V D) {d e : D} (h : T.tail d = T.tail e) :
    ∃ n < T.deg (T.tail d), (T.vrot ^[n]) d = e := by
  obtain ⟨n, hn⟩ := T.vrot_transitive d e h
  have h0 : 0 < T.deg (T.tail d) := T.deg_pos _
  refine ⟨n % T.deg (T.tail d), Nat.mod_lt _ h0, ?_⟩
  rw [deg_eq_minimalPeriod, Function.iterate_mod_minimalPeriod_eq]
  exact hn
lemma iter_deg (T : DartTriangulation V D) (d : D) : (T.vrot ^[T.deg (T.tail d)]) d = d := by
  rw [deg_eq_minimalPeriod]; exact Function.iterate_minimalPeriod
end ErdosOler.Structure
end
section
namespace ErdosOler.M2
open OMA.S_wp_erdos_oler_conjecture
open scoped BigOperators
lemma liftPlane_eq_at_vertices {A B C : P2} (h : det2 (B - A) (C - A) ≠ 0) :
    liftPlane A B C A = normSq2 A ∧
    liftPlane A B C B = normSq2 B ∧
    liftPlane A B C C = normSq2 C := by
  rcases circumcenter_dist_sq h with ⟨hA, hB, hC⟩
  refine ⟨?_, ?_, ?_⟩
  · linarith [normSq2_sub_liftPlane (A := A) (B := B) (C := C) A]
  · linarith [normSq2_sub_liftPlane (A := A) (B := B) (C := C) B]
  · linarith [normSq2_sub_liftPlane (A := A) (B := B) (C := C) C]
lemma circumradiusSq_cycle (A B C : P2) :
    circumradiusSq B C A = circumradiusSq A B C := by
  unfold circumradiusSq
  simp only [det2_cycle, normSq2_sub_eq_dist_sq, dist_comm C A, dist_comm B A]
  ring
end ErdosOler.M2
end
section
end
section
end
section
namespace ErdosOler.M4
namespace DartTriangulation
variable {V D : Type*} (T : DartTriangulation V D)
def NoParallelEdges : Prop := ∀ d₁ d₂ : D, T.tail d₁ = T.tail d₂ → T.head d₁ = T.head d₂ → d₁ = d₂
def IsFacialTriple (u v w : V) : Prop :=
  ∃ d : D, T.tail d = u ∧ T.tail (T.fnext d) = v ∧ T.tail (T.fnext (T.fnext d)) = w
def AllThreeCyclesFacial : Prop :=
  ∀ u v w : V, T.Adj u v → T.Adj v w → T.Adj w u →
    T.IsFacialTriple u v w ∨ T.IsFacialTriple u w v
end DartTriangulation
end ErdosOler.M4
end
section
end
section
end
section
end
section
end
section
end
section
namespace ErdosOler.M1
open Real Set Finset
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
lemma degToRad_30 : degToRad 30 = Real.pi / 6 := by unfold degToRad; ring
lemma degToRad_180 : degToRad 180 = Real.pi := by unfold degToRad; ring
lemma sinDeg_30 : sinDeg 30 = 1 / 2 := by simp [sinDeg, degToRad_30, Real.sin_pi_div_six]
lemma cosDeg_180_sub (t : ℝ) : cosDeg (180 - t) = -cosDeg t := by
  unfold cosDeg; rw [degToRad_sub, degToRad_180, Real.cos_pi_sub]
lemma sinDeg_sq_add_cosDeg_sq (t : ℝ) : sinDeg t ^ 2 + cosDeg t ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq (degToRad t)
lemma sinDeg_strictMonoOn : StrictMonoOn sinDeg (Set.Icc (-90) 90) := by
  intro a ha b hb hab
  unfold sinDeg
  apply Real.strictMonoOn_sin
  · constructor <;> [have := ha.1; have := ha.2] <;> unfold degToRad <;> nlinarith [Real.pi_pos]
  · constructor <;> [have := hb.1; have := hb.2] <;> unfold degToRad <;> nlinarith [Real.pi_pos]
  · unfold degToRad; exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab Real.pi_pos) (by norm_num)
lemma sinDeg_pos_of_mem_Ioo {t : ℝ} (h0 : 0 < t) (h180 : t < 180) : 0 < sinDeg t := by
  unfold sinDeg
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold degToRad; positivity
  · unfold degToRad; nlinarith [Real.pi_pos]
end ErdosOler.M1
end
section
namespace ErdosOler.M1
open Real Set
structure ValidTri where
  x : ℝ
  y : ℝ
  z : ℝ
  α : ℝ
  β : ℝ
  γ : ℝ
  hx : 1 ≤ x
  hy : 1 ≤ y
  hz : 1 ≤ z
  hα_pos : 0 < α
  hβ_pos : 0 < β
  hγ_pos : 0 < γ
  hsum : α + β + γ = 180
  hcos_α : x = y + z - 2 * Real.sqrt (y * z) * cosDeg α
  hcos_β : y = z + x - 2 * Real.sqrt (z * x) * cosDeg β
  hcos_γ : z = x + y - 2 * Real.sqrt (x * y) * cosDeg γ
  hcirc_α : x < 4 * sinDeg α ^ 2
  hcirc_β : y < 4 * sinDeg β ^ 2
  hcirc_γ : z < 4 * sinDeg γ ^ 2
namespace ValidTri
lemma z_lt_four (T : ValidTri) : T.z < 4 := by
  have h1 : sinDeg T.γ ^ 2 ≤ 1 := by
    have := Real.sin_le_one (degToRad T.γ)
    have := Real.neg_one_le_sin (degToRad T.γ)
    unfold sinDeg; nlinarith
  linarith [T.hcirc_γ]
private lemma angle_gt_30 {x θ : ℝ} (hx : 1 ≤ x) (hpos : 0 < θ) (h180 : θ < 180)
    (hcirc : x < 4 * sinDeg θ ^ 2) : 30 < θ := by
  by_contra h
  push Not at h
  have hs : sinDeg θ ≤ 1 / 2 := by
    rw [← sinDeg_30]
    exact sinDeg_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ h
  have hs0 : 0 < sinDeg θ := sinDeg_pos_of_mem_Ioo hpos h180
  nlinarith only [hx, hcirc, hs, hs0]
lemma β_gt_30 (T : ValidTri) : 30 < T.β :=
  angle_gt_30 T.hy T.hβ_pos (by linarith [T.hα_pos, T.hγ_pos, T.hsum]) T.hcirc_β
lemma γ_gt_30 (T : ValidTri) : 30 < T.γ :=
  angle_gt_30 T.hz T.hγ_pos (by linarith [T.hα_pos, T.hβ_pos, T.hsum]) T.hcirc_γ
lemma α_lt_120 (T : ValidTri) : T.α < 120 := by linarith [T.β_gt_30, T.γ_gt_30, T.hsum]
end ValidTri
end ErdosOler.M1
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
namespace ErdosOler.Close1B
open ErdosOler.M1 ErdosOler.M2 ErdosOler.GlueB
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
private lemma coord_law_of_cosines {A B C : P2} (hne : det2 (B - A) (C - A) ≠ 0) :
    normSq2 (A - B) =
      normSq2 (B - C) + normSq2 (C - A) -
        2 * Real.sqrt (normSq2 (B - C) * normSq2 (C - A)) * cosDeg (angleDeg A B C) := by
  rcases dist_pos_of_det2_ne hne with ⟨_, hb_pos, ha_pos⟩
  rw [cosDeg_angleDeg hne, cosAngle_eq_dist_sq]
  rw [normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq, dist_comm C A]
  have hsqrt : Real.sqrt (dist B C ^ 2 * dist A C ^ 2) = dist B C * dist A C := by
    rw [show dist B C ^ 2 * dist A C ^ 2 = (dist B C * dist A C) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg dist_nonneg dist_nonneg)]
  rw [hsqrt]
  have hden : dist A C * dist B C ≠ 0 := (mul_pos hb_pos ha_pos).ne'
  field_simp
  ring
private lemma coord_hcirc {A B C : P2} (hne : det2 (B - A) (C - A) ≠ 0)
    (hR : circumradiusSq A B C < 1) :
    normSq2 (A - B) < 4 * sinDeg (angleDeg A B C) ^ 2 := by
  rcases dist_pos_of_det2_ne hne with ⟨_, hb_pos, ha_pos⟩
  rw [sinDeg_angleDeg_abs hne, div_pow, sq_abs]
  unfold circumradiusSq at hR
  rw [normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq] at hR
  rw [normSq2_sub_eq_dist_sq]
  have hdet_pos : 0 < 4 * det2 (B - A) (C - A) ^ 2 := by positivity
  have hab_pos : 0 < (dist A C * dist B C) ^ 2 := by positivity
  have hR' : dist B C ^ 2 * dist A C ^ 2 * dist A B ^ 2 < 4 * det2 (B - A) (C - A) ^ 2 :=
    (div_lt_one hdet_pos).mp hR
  rw [mul_div_assoc', lt_div_iff₀ hab_pos]
  nlinarith
noncomputable def validTriOfCoords (A B C : P2)
    (hne : det2 (B - A) (C - A) ≠ 0)
    (hBC : 1 ≤ normSq2 (B - C)) (hCA : 1 ≤ normSq2 (C - A)) (hAB : 1 ≤ normSq2 (A - B))
    (hR : circumradiusSq A B C < 1) : ValidTri where
  x := normSq2 (B - C)
  y := normSq2 (C - A)
  z := normSq2 (A - B)
  α := angleDeg B C A
  β := angleDeg C A B
  γ := angleDeg A B C
  hx := hBC
  hy := hCA
  hz := hAB
  hα_pos := angleDeg_pos (by rwa [det2_cycle])
  hβ_pos := angleDeg_pos (by rwa [det2_vertex_shift])
  hγ_pos := angleDeg_pos hne
  hsum := angleDeg_sum_eq_180 hne
  hcos_α := coord_law_of_cosines (A := B) (B := C) (C := A) (by rwa [det2_cycle])
  hcos_β := coord_law_of_cosines (A := C) (B := A) (C := B) (by rwa [det2_vertex_shift])
  hcos_γ := coord_law_of_cosines hne
  hcirc_α := coord_hcirc (A := B) (B := C) (C := A) (by rwa [det2_cycle])
    (by rwa [circumradiusSq_cycle])
  hcirc_β := coord_hcirc (A := C) (B := A) (C := B) (by rwa [det2_vertex_shift])
    (by rwa [circumradiusSq_cycle, circumradiusSq_cycle])
  hcirc_γ := coord_hcirc hne hR
noncomputable def validTriOfCoords_of_dist (A B C : P2)
    (hne : det2 (B - A) (C - A) ≠ 0)
    (hBC : 1 ≤ dist B C) (hAC : 1 ≤ dist A C) (hAB : 1 ≤ dist A B)
    (hR : circumradiusSq A B C < 1) : ValidTri :=
  validTriOfCoords A B C hne
    (by rw [normSq2_sub_eq_dist_sq]; nlinarith)
    (by rw [normSq2_sub_eq_dist_sq, dist_comm]; nlinarith)
    (by rw [normSq2_sub_eq_dist_sq]; nlinarith)
    hR
end ErdosOler.Close1B
end
section
end
section
end
section
namespace ErdosOler.Close1
open scoped BigOperators
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M3 ErdosOler.M3.PlaneMap ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.GlueB ErdosOler.Close1B
lemma dart_circumradiusSq_eq {n : ℕ} {q : Fin n → P2} {F : Finset (Tri n)} (d : FaceDart F) :
    circumradiusSq (q (dartTail d)) (q (dartHead d)) (q (dartOpp d)) =
      circumradiusSq (q d.1.1.1) (q d.1.1.2.1) (q d.1.1.2.2) := by
  rcases d with ⟨⟨⟨a, b, c⟩, ht⟩, i⟩
  fin_cases i
  · rfl
  · exact circumradiusSq_cycle (q a) (q b) (q c)
  · exact (circumradiusSq_cycle (q b) (q c) (q a)).trans (circumradiusSq_cycle (q a) (q b) (q c))
end ErdosOler.Close1
end
section
end
section
end
section
end
section
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
lemma vrot_iterate_deg {V D : Type*} (T : DartTriangulation V D) (d : D) :
    (T.vrot ^[T.deg (T.tail d)]) d = d := by
  rw [deg_eq_minimalPeriod]
  exact Function.iterate_minimalPeriod
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
lemma vrot_fnext {V D : Type*} (T : DartTriangulation V D) (d : D) :
    T.vrot (T.fnext d) = T.rev d := by
  change T.rev (T.fnext.symm (T.fnext d)) = _
  rw [Equiv.symm_apply_apply]
end ErdosOler.Structure
end
section
end
section
end
section
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Geodesic
variable {V D : Type*} (T : DartTriangulation V D)
lemma head_vrot (d : D) : T.head (T.vrot d) = T.head (T.fnext d) := by
  rw [T.vrot_apply, T.head_rev, T.fnext_symm_eq, T.tail_fnext_eq_head]
lemma head_vrot_symm (d : D) : T.head (T.vrot (T.rev d)) = T.head (T.vrot.symm d) := by
  have h : T.vrot.symm d = T.fnext (T.rev d) := by
    rw [Equiv.symm_apply_eq, vrot_fnext, T.rev_rev]
  rw [head_vrot, h]
variable {T}
def Lip (T : DartTriangulation V D) (f : V → ℕ) : Prop := ∀ d, f (T.tail d) ≤ f (T.head d) + 1
lemma Lip.ge {f : V → ℕ} (h : Lip T f) (d : D) : f (T.head d) ≤ f (T.tail d) + 1 := by
  have := h (T.rev d); rwa [T.head_rev] at this
lemma Lip.link {f : V → ℕ} (h : Lip T f) (d : D) :
    f (T.head d) ≤ f (T.head (T.vrot d)) + 1 ∧ f (T.head (T.vrot d)) ≤ f (T.head d) + 1 := by
  have h1 := h (T.fnext d)
  have h2 := h.ge (T.fnext d)
  rw [T.tail_fnext_eq_head, ← head_vrot] at h1 h2
  exact ⟨h1, h2⟩
lemma left_step {f : V → ℕ} (hf : Lip T f) {d d' : D} {m : ℕ} (h1 : f (T.tail d) = m + 2)
    (h2 : f (T.head d) = m + 1) (h3 : f (T.head d') = m)
    {a : ℕ} (ha : (T.vrot ^[a]) d' = T.rev d) :
    2 ≤ a ∧ (a = 2 → f (T.head (T.vrot d)) ≠ m + 2 ∧ f (T.head (T.vrot d')) = m + 1) ∧
      (a = 3 → f (T.head (T.vrot d)) = m + 2 → f (T.head (T.vrot d')) = m + 1) := by
  have key : ∀ b, a = b + 1 → (T.vrot ^[b]) d' = T.fnext d := fun b hb => by
    apply T.vrot.injective
    rw [vrot_fnext, ← ha, hb, Function.iterate_succ_apply']
  rcases a with _ | _ | _ | _ | a
  · have : T.head d' = T.tail d := by rw [show d' = T.rev d from ha, T.head_rev]
    rw [this] at h3; omega
  · have h4 : d' = T.fnext d := key 0 rfl
    have h5 := (hf.link d')
    rw [show T.vrot d' = T.rev d from ha, T.head_rev] at h5
    omega
  · have h4 : T.vrot d' = T.fnext d := key 1 rfl
    have h5 := hf.link d'
    have h6 := hf.link (T.vrot d')
    rw [show T.vrot (T.vrot d') = T.rev d from ha, T.head_rev] at h6
    refine ⟨le_rfl, fun _ => ?_, fun h => by omega⟩
    rw [head_vrot T d, ← h4]
    omega
  · have h4 : T.vrot (T.vrot d') = T.fnext d := key 2 rfl
    have h5 := hf.link d'
    have h6 := hf.link (T.vrot d')
    refine ⟨by omega, fun h => by omega, fun _ h => ?_⟩
    rw [head_vrot T d, ← h4] at h
    omega
  · exact ⟨by omega, fun h => by omega, fun h => by omega⟩
lemma right_step {f : V → ℕ} (hf : Lip T f) {d d' : D} {m : ℕ} (h1 : f (T.tail d) = m + 2)
    (h2 : f (T.head d) = m + 1) (h3 : f (T.head d') = m)
    {b : ℕ} (hb : (T.vrot ^[b]) (T.rev d) = d') :
    2 ≤ b ∧ (b = 2 → f (T.head (T.vrot.symm d)) ≠ m + 2 ∧
        f (T.head (T.vrot.symm d')) = m + 1) ∧
      (b = 3 → f (T.head (T.vrot.symm d)) = m + 2 → f (T.head (T.vrot.symm d')) = m + 1) := by
  have h0 : f (T.head (T.rev d)) = m + 2 := by rw [T.head_rev, h1]
  rw [← head_vrot_symm T d]
  rcases b with _ | _ | _ | _ | b
  · rw [show T.rev d = d' from hb] at h0; omega
  · have h5 := hf.link (T.rev d)
    rw [show T.vrot (T.rev d) = d' from hb] at h5
    omega
  · have h4 : T.vrot.symm d' = T.vrot (T.rev d) := by rw [← hb]; exact T.vrot.symm_apply_apply _
    have h5 := hf.link (T.rev d)
    have h6 := hf.link (T.vrot (T.rev d))
    rw [show T.vrot (T.vrot (T.rev d)) = d' from hb] at h6
    refine ⟨le_rfl, fun _ => ?_, fun h => by omega⟩
    rw [h4]; omega
  · have h4 : T.vrot.symm d' = T.vrot (T.vrot (T.rev d)) := by
      rw [← hb]; exact T.vrot.symm_apply_apply _
    have h5 := hf.link (T.vrot (T.rev d))
    have h6 := hf.link (T.vrot (T.vrot (T.rev d)))
    rw [show T.vrot (T.vrot (T.vrot (T.rev d))) = d' from hb] at h6
    refine ⟨by omega, fun h => by omega, fun _ h => ?_⟩
    rw [h4]; omega
  · exact ⟨by omega, fun h => by omega, fun h => by omega⟩
lemma turn_machine {n : ℕ} {a : ℕ → ℕ} {hi : ℕ → Prop} (h2 : ∀ l, l + 1 < n → 2 ≤ a l)
    (hs : ∀ l, l + 1 < n → a l = 2 → ¬ hi l ∧ hi (l + 1))
    (h3 : ∀ l, l + 1 < n → a l = 3 → hi l → hi (l + 1)) (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
    ∑ l ∈ Finset.Ico i j, (3 - (a l : ℤ)) ≤ 1 ∧
      (∑ l ∈ Finset.Ico i j, (3 - (a l : ℤ)) = 1 → hi j) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    obtain ⟨h4, h5⟩ := ih (by omega)
    rw [Finset.sum_Ico_succ_top hij]
    have h6 := h2 j hj
    rcases Nat.lt_or_ge (a j) 4 with h | h
    · obtain h | h : a j = 2 ∨ a j = 3 := by omega
      · obtain ⟨h7, h8⟩ := hs j hj h
        have : ∑ l ∈ Finset.Ico i j, (3 - (a l : ℤ)) ≠ 1 := fun h => h7 (h5 h)
        exact ⟨by omega, fun _ => h8⟩
      · exact ⟨by omega, fun h9 => h3 j hj h (h5 (by omega))⟩
    · exact ⟨by omega, fun h9 => by omega⟩
structure Geo (T : DartTriangulation V D) (f : V → ℕ) (n : ℕ) (e : ℕ → D) : Prop where
  lip : Lip T f
  next : ∀ i, i + 1 < n → T.tail (e (i + 1)) = T.head (e i)
  tail : ∀ i, i < n → f (T.tail (e i)) + i = n
  head : ∀ i, i < n → f (T.head (e i)) + i + 1 = n
namespace Geo
variable {f : V → ℕ} {n : ℕ} {e : ℕ → D} (G : Geo T f n e)
include G
lemma left_turns {a : ℕ → ℕ} (ha : ∀ l, l + 1 < n → (T.vrot ^[a l]) (e (l + 1)) = T.rev (e l))
    {i j : ℕ} (hij : i ≤ j) (hj : j < n) : ∑ l ∈ Finset.Ico i j, (3 - (a l : ℤ)) ≤ 1 := by
  have key : ∀ l, l + 1 < n → _ := fun l hl => by
    have h1 := G.tail l (by omega)
    have h2 := G.head l (by omega)
    have h3 := G.head (l + 1) hl
    exact left_step G.lip (m := n - l - 2) (by omega) (by omega) (by omega) (ha l hl)
  exact (turn_machine (hi := fun l => f (T.head (T.vrot (e l))) + l = n) (fun l hl => (key l hl).1)
    (fun l hl h => by have := (key l hl).2.1 h; omega)
    (fun l hl h h' => by have := (key l hl).2.2 h; omega) i j hij hj).1
lemma right_turns {b : ℕ → ℕ} (hb : ∀ l, l + 1 < n → (T.vrot ^[b l]) (T.rev (e l)) = e (l + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j < n) : ∑ l ∈ Finset.Ico i j, (3 - (b l : ℤ)) ≤ 1 := by
  have key : ∀ l, l + 1 < n → _ := fun l hl => by
    have h1 := G.tail l (by omega)
    have h2 := G.head l (by omega)
    have h3 := G.head (l + 1) hl
    exact right_step G.lip (m := n - l - 2) (by omega) (by omega) (by omega) (hb l hl)
  exact (turn_machine (hi := fun l => f (T.head (T.vrot.symm (e l))) + l = n)
    (fun l hl => (key l hl).1)
    (fun l hl h => by have := (key l hl).2.1 h; omega)
    (fun l hl h h' => by have := (key l hl).2.2 h; omega) i j hij hj).1
end Geo
lemma exists_angle {d d' : D} (h : T.tail d' = T.tail d) (hne : d' ≠ d) :
    ∃ a, 0 < a ∧ a < T.deg (T.tail d') ∧ (T.vrot ^[a]) d' = d := by
  obtain ⟨m, hm⟩ := T.vrot_transitive d' d h
  have hdeg := deg_eq_minimalPeriod T d'
  have h1 : (T.vrot ^[m % T.deg (T.tail d')]) d' = d := by
    rw [hdeg]; exact (Function.iterate_mod_minimalPeriod_eq).trans hm
  refine ⟨_, Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ (T.deg_pos _), h1⟩
  rw [h0] at h1; exact hne h1
theorem exists_geo (hc : IsConnected T) {P Q : V} (hPQ : P ≠ Q) :
    ∃ f n e, Geo T f n e ∧ 0 < n ∧ T.tail (e 0) = P ∧ T.head (e (n - 1)) = Q ∧
      ∀ v, f v = 0 ↔ v = Q := by
  classical
  let R : ℕ → V → Prop := Nat.rec (fun v => v = Q) fun _ r v => ∃ d, T.tail d = v ∧ r (T.head d)
  have hex : ∀ v, ∃ m, R m v := fun v => by
    induction hc v Q using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head h _ ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨d, h1, h2⟩ := h
      exact ⟨m + 1, d, h1, by change R m _; rwa [h2]⟩
  let f : V → ℕ := fun v => @Nat.find (fun m => R m v) (Classical.decPred _) (hex v)
  have hf : ∀ v, R (f v) v := fun v =>
    @Nat.find_spec (fun m => R m v) (Classical.decPred _) (hex v)
  have hmin : ∀ v m, R m v → f v ≤ m := fun v m h =>
    @Nat.find_min' (fun m => R m v) (Classical.decPred _) (hex v) m h
  have hlip : Lip T f := fun d => hmin _ _ ⟨d, rfl, hf _⟩
  have hstep : ∀ v, ∃ d, f v ≠ 0 → T.tail d = v ∧ f (T.head d) + 1 = f v := fun v => by
    obtain ⟨d₀, -⟩ := T.nonempty_fiber v
    rcases h : f v with _ | m
    · exact ⟨d₀, fun h => absurd rfl h⟩
    · have h1 := hf v
      rw [h] at h1
      obtain ⟨d, h2, h3⟩ := h1
      refine ⟨d, fun _ => ⟨h2, ?_⟩⟩
      have h4 := hmin _ _ h3
      have h5 := hlip d
      rw [h2, h] at h5; omega
  choose g hg using hstep
  let p : ℕ → V := Nat.rec P fun _ v => T.head (g v)
  have hp : ∀ i, i ≤ f P → f (p i) + i = f P := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := (hg (p i) (by omega)).2
      change f (T.head (g (p i))) + (i + 1) = _
      omega
  have hz : ∀ v, f v = 0 ↔ v = Q := fun v =>
    ⟨fun h => by have := hf v; rw [h] at this; exact this, fun h => Nat.le_zero.mp (hmin v 0 h)⟩
  have hP : 0 < f P := Nat.pos_of_ne_zero fun h => hPQ ((hz P).mp h)
  have ht : ∀ i, i < f P → T.tail (g (p i)) = p i ∧ f (T.head (g (p i))) + 1 = f (p i) :=
    fun i hi => hg _ (by have := hp i hi.le; omega)
  refine ⟨f, f P, fun i => g (p i), ⟨hlip, fun i hi => (ht _ hi).1, fun i hi => ?_, fun i hi => ?_⟩,
    hP, (ht 0 hP).1, (hz _).mp ?_, hz⟩
  · rw [(ht i hi).1]; exact hp i hi.le
  · have := (ht i hi).2; have := hp i hi.le; omega
  · have h1 := (ht (f P - 1) (by omega)).2; have h2 := hp (f P - 1) (by omega)
    change f (T.head (g (p (f P - 1)))) = 0
    omega
lemma IsDir.vrot {β k : D → ZMod 6} (hk : IsDir T β k) (d : D) :
    k (T.vrot d) = k d + 1 - β (T.vrot d) := by
  have h1 := hk.rev (T.vrot d)
  have h2 := hk.fnext d
  have h3 := hk.fnext (T.fnext d)
  have h4 : T.rev (T.vrot d) = T.fnext (T.fnext d) := by
    rw [T.vrot_apply, T.rev_rev, T.fnext_symm_eq]
  rw [h4, h3, h2] at h1
  linear_combination -h1
lemma IsDir.iterate {β k : D → ZMod 6} (hk : IsDir T β k) (d : D) (a : ℕ) :
    k ((T.vrot ^[a]) d) = k d + a - ∑ i ∈ Finset.range a, β ((T.vrot ^[i + 1]) d) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', hk.vrot, ih, Finset.sum_range_succ,
      Function.iterate_succ_apply']
    push_cast; ring
def pathCount [DecidableEq D] (T : DartTriangulation V D) (n : ℕ) (e : ℕ → D) (d : D) : ℤ :=
  ∑ i ∈ Finset.range n, ((if d = e i then 1 else 0) - (if d = T.rev (e i) then 1 else 0))
lemma pathCount_rev [DecidableEq D] (n : ℕ) (e : ℕ → D) (d : D) :
    pathCount T n e (T.rev d) = -pathCount T n e d := by
  unfold pathCount
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : T.rev d = e i ↔ d = T.rev (e i) :=
    ⟨fun h => by rw [← h, T.rev_rev], fun h => by rw [h, T.rev_rev]⟩
  have h2 : T.rev d = T.rev (e i) ↔ d = e i := T.rev.injective.eq_iff
  simp only [h1, h2]; ring
namespace Geo
variable {f : V → ℕ} {n : ℕ} {e : ℕ → D} (G : Geo T f n e)
include G
lemma inj {i j : ℕ} (hi : i < n) (hj : j < n) (h : e i = e j) : i = j := by
  have h1 := G.tail i hi
  have h2 := G.tail j hj
  rw [h] at h1; omega
lemma ne_rev {i j : ℕ} (hi : i < n) (hj : j < n) : e i ≠ T.rev (e j) := fun h => by
  have h1 := G.tail i hi
  have h2 := G.head i hi
  have h3 := G.tail j hj
  have h4 := G.head j hj
  rw [h] at h1 h2
  rw [T.head_rev] at h2
  change f (T.head (e j)) + i = n at h1
  omega
variable [DecidableEq D]
lemma count_eq {i : ℕ} (hi : i < n) : pathCount T n e (e i) = 1 := by
  unfold pathCount
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · rw [if_pos rfl, if_neg (G.ne_rev hi hi), sub_zero]
  · intro j hj hji
    have hj := Finset.mem_range.mp hj
    rw [if_neg fun h => hji (G.inj hi hj h).symm, if_neg (G.ne_rev hi hj), sub_zero]
omit G in
lemma count_zero {d : D} (h1 : ∀ i < n, d ≠ e i) (h2 : ∀ i < n, d ≠ T.rev (e i)) :
    pathCount T n e d = 0 :=
  Finset.sum_eq_zero fun i hi => by
    have hi := Finset.mem_range.mp hi
    rw [if_neg (h1 i hi), if_neg (h2 i hi), sub_zero]
omit [DecidableEq D] in
lemma at_corner {l i : ℕ} (hl : l + 1 < n) (hi : i < n) :
    (T.tail (e i) = T.tail (e (l + 1)) → i = l + 1) ∧
      (T.tail (T.rev (e i)) = T.tail (e (l + 1)) → i = l) := by
  have h1 := G.tail i hi
  have h2 := G.head i hi
  have h3 := G.tail (l + 1) hl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h] at h1; omega
  · change T.head (e i) = _ at h
    rw [h] at h2; omega
lemma count_sum {l a : ℕ} (hl : l + 1 < n) (ha0 : 0 < a) (ha : a < T.deg (T.tail (e (l + 1))))
    (h : (T.vrot ^[a]) (e (l + 1)) = T.rev (e l)) :
    ∑ i ∈ Finset.range a, pathCount T n e ((T.vrot ^[i + 1]) (e (l + 1))) = -1 := by
  have hinj : ∀ i j, i < T.deg (T.tail (e (l + 1))) → j < T.deg (T.tail (e (l + 1))) →
      (T.vrot ^[i]) (e (l + 1)) = (T.vrot ^[j]) (e (l + 1)) → i = j := fun i j hi hj h => by
    rw [deg_eq_minimalPeriod] at hi hj
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj h
  rw [Finset.sum_eq_single_of_mem (a - 1) (Finset.mem_range.mpr (by omega)),
    Nat.sub_add_cancel ha0, h, pathCount_rev, G.count_eq (by omega)]
  intro i hi hia
  have hi := Finset.mem_range.mp hi
  refine count_zero (fun j hj h' => ?_) fun j hj h' => ?_
  · have h1 := T.tail_vrot_iterate (i + 1) (e (l + 1))
    rw [h'] at h1
    rw [(G.at_corner hl hj).1 h1] at h'
    exact absurd (hinj (i + 1) 0 (by omega) (by omega) h') (by omega)
  · have h1 := T.tail_vrot_iterate (i + 1) (e (l + 1))
    rw [h'] at h1
    rw [(G.at_corner hl hj).2 h1, ← h] at h'
    exact absurd (hinj (i + 1) a (by omega) ha h') (by omega)
end Geo
structure Course (T : DartTriangulation V D) [DecidableEq D] (f : V → ℕ) (n : ℕ) (e : ℕ → D)
    (ε : D → ℤ) (k : D → ZMod 6) (a : ℕ → ℕ) : Prop where
  geo : Geo T f n e
  dir : IsDir T (fun d => ((pathCount T n e d + ε d : ℤ) : ZMod 6)) k
  anti : ∀ d, ε (T.rev d) = -ε d
  pos : ∀ l, l + 1 < n → 0 < a l
  lt : ∀ l, l + 1 < n → a l < T.deg (T.tail (e (l + 1)))
  angle : ∀ l, l + 1 < n → (T.vrot ^[a l]) (e (l + 1)) = T.rev (e l)
  deg : ∀ l, l + 1 < n → (T.deg (T.tail (e (l + 1))) : ℤ) =
    6 + ∑ d ∈ T.dartFiber (T.tail (e (l + 1))), ε d
namespace Course
variable [DecidableEq D] {f : V → ℕ} {n : ℕ} {e : ℕ → D} {ε : D → ℤ} {k : D → ZMod 6} {a : ℕ → ℕ}
def lam (T : DartTriangulation V D) (e : ℕ → D) (ε : D → ℤ) (a : ℕ → ℕ) (l : ℕ) : ℤ :=
  ∑ i ∈ Finset.Ico 1 (a l), ε ((T.vrot ^[i]) (e (l + 1)))
noncomputable def rho (T : DartTriangulation V D) (e : ℕ → D) (ε : D → ℤ) (a : ℕ → ℕ) (l : ℕ) :
    ℤ :=
  ∑ i ∈ Finset.Ico (a l + 1) (T.deg (T.tail (e (l + 1)))), ε ((T.vrot ^[i]) (e (l + 1)))
def lift (T : DartTriangulation V D) (e : ℕ → D) (ε : D → ℤ) (a : ℕ → ℕ) (j : ℕ) : ℤ :=
  ∑ l ∈ Finset.range j, (3 - (a l : ℤ) + lam T e ε a l)
variable (C : Course T f n e ε k a)
include C
lemma dir_eq {j : ℕ} (hj : j < n) : k (e j) = k (e 0) + (lift T e ε a j : ℤ) := by
  induction j with
  | zero => simp [lift]
  | succ l ih =>
    have h1 := C.dir.iterate (e (l + 1)) (a l)
    have h2 := C.dir.rev (e l)
    have h3 := C.geo.count_sum hj (C.pos l hj) (C.lt l hj) (C.angle l hj)
    have h4 : ∑ i ∈ Finset.range (a l), ε ((T.vrot ^[i + 1]) (e (l + 1))) =
        lam T e ε a l - ε (e l) := by
      unfold lam
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i => ε ((T.vrot ^[i]) (e (l + 1)))) 0 _ 1,
        zero_add, Finset.sum_Ico_succ_top (C.pos l hj), C.angle l hj, C.anti]
      ring
    rw [← Int.cast_sum, Finset.sum_add_distrib, h3, h4, C.angle l hj, h2, ih (by omega),
      C.geo.count_eq (by omega)] at h1
    unfold lift at h1 ⊢
    rw [Finset.sum_range_succ]
    push_cast at h1 ⊢
    linear_combination -h1
lemma deg_split {l : ℕ} (hl : l + 1 < n) : (T.deg (T.tail (e (l + 1))) : ℤ) =
    6 + ε (e (l + 1)) + lam T e ε a l - ε (e l) + rho T e ε a l := by
  have h1 : ∑ d ∈ T.dartFiber (T.tail (e (l + 1))), ε d =
      ∑ i ∈ Finset.range (T.deg (T.tail (e (l + 1)))), ε ((T.vrot ^[i]) (e (l + 1))) := by
    classical
    have hdeg := deg_eq_minimalPeriod T (e (l + 1))
    refine (Finset.sum_bij (fun i _ => (T.vrot ^[i]) (e (l + 1))) (fun i _ => ?_)
      (fun i hi j hj h => ?_) (fun x hx => ?_) (fun _ _ => rfl)).symm
    · rw [DartTriangulation.mem_dartFiber, T.tail_vrot_iterate]
    · rw [hdeg, Finset.mem_range] at hi hj
      exact Function.iterate_injOn_Iio_minimalPeriod hi hj h
    · rw [DartTriangulation.mem_dartFiber] at hx
      by_cases h : e (l + 1) = x
      · exact ⟨0, Finset.mem_range.mpr (T.deg_pos _), h⟩
      · obtain ⟨m, -, h1, h2⟩ := exists_angle hx.symm h
        exact ⟨m, Finset.mem_range.mpr h1, h2⟩
  have h2 := C.lt l hl
  have h3 := C.pos l hl
  rw [C.deg l hl, h1, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (T.deg_pos _),
    zero_add, ← Finset.sum_Ico_consecutive _ (show 1 ≤ a l by omega) h2.le,
    Finset.sum_eq_sum_Ico_succ_bot h2, C.angle l hl, C.anti]
  unfold lam rho
  simp only [Function.iterate_zero, id_eq]
  ring
omit C [DecidableEq D] in
lemma lift_sub {i j : ℕ} (hij : i ≤ j) : lift T e ε a j - lift T e ε a i =
    ∑ l ∈ Finset.Ico i j, (3 - (a l : ℤ)) + ∑ l ∈ Finset.Ico i j, lam T e ε a l := by
  unfold lift
  rw [← Finset.sum_add_distrib, Finset.sum_Ico_eq_sub _ hij]
lemma lift_le {i j : ℕ} (hij : i ≤ j) (hj : j < n) : lift T e ε a j - lift T e ε a i ≤
    1 + ∑ l ∈ Finset.Ico i j, lam T e ε a l := by
  have := C.geo.left_turns C.angle hij hj
  rw [lift_sub hij]; omega
lemma right_angle {l : ℕ} (hl : l + 1 < n) :
    (T.vrot ^[T.deg (T.tail (e (l + 1))) - a l]) (T.rev (e l)) = e (l + 1) := by
  rw [← C.angle l hl, ← Function.iterate_add_apply, Nat.sub_add_cancel (C.lt l hl).le,
    vrot_iterate_deg]
lemma le_lift {i j : ℕ} (hij : i ≤ j) (hj : j < n) : -1 - ∑ l ∈ Finset.Ico i j, rho T e ε a l ≤
    (lift T e ε a j + ε (e j)) - (lift T e ε a i + ε (e i)) := by
  have h1 := C.geo.right_turns (b := fun l => T.deg (T.tail (e (l + 1))) - a l)
    (fun l hl => C.right_angle hl) hij hj
  have h2 : ∑ l ∈ Finset.Ico i j, (3 - (a l : ℤ) + lam T e ε a l) =
      -∑ l ∈ Finset.Ico i j, (3 - ((T.deg (T.tail (e (l + 1))) - a l : ℕ) : ℤ)) -
        ∑ l ∈ Finset.Ico i j, rho T e ε a l - ∑ l ∈ Finset.Ico i j, (ε (e (l + 1)) - ε (e l)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl : l + 1 < n := by have := (Finset.mem_Ico.mp hl).2; omega
    have h3 := C.deg_split hl
    have h4 := C.lt l hl
    push_cast [h4.le]
    linear_combination -h3
  have h3 : ∑ l ∈ Finset.Ico i j, (ε (e (l + 1)) - ε (e l)) = ε (e j) - ε (e i) :=
    Finset.sum_Ico_sub (fun l => ε (e l)) hij
  have h4 := lift_sub (T := T) (e := e) (ε := ε) (a := a) hij
  rw [← Finset.sum_add_distrib, h2, h3] at h4
  omega
end Course
def pr (c : ZMod 6) (x : Eisenstein) : ℤ :=
  2 * (x.re * (Eisenstein.rot c).re + x.im * (Eisenstein.rot c).im) +
    x.re * (Eisenstein.rot c).im + x.im * (Eisenstein.rot c).re
lemma pr_zero (c : ZMod 6) : pr c 0 = 0 := by
  change 2 * (0 * _ + 0 * _) + 0 * _ + 0 * _ = (0 : ℤ); ring
lemma pr_add (c : ZMod 6) (x y : Eisenstein) : pr c (x + y) = pr c x + pr c y := by
  change 2 * ((x.re + y.re) * _ + (x.im + y.im) * _) + (x.re + y.re) * _ + (x.im + y.im) * _ = _
  unfold pr; ring
lemma pr_sum {ι : Type*} (c : ZMod 6) (S : Finset ι) (g : ι → Eisenstein) :
    pr c (∑ i ∈ S, g i) = ∑ i ∈ S, pr c (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact pr_zero c
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pr_add, ih]
lemma pr_gap_one (c : ZMod 6) : pr c (gap c 1) = 1 ∧ pr c (gap (c + 1) 1) = 2 ∧
    pr c (gap (c + 2) 1) = 1 := by revert c; decide
lemma pr_gap_two (c : ZMod 6) : pr c (gap c 2) = 3 ∧ pr c (gap (c + 1) 2) = 3 := by
  revert c; decide
lemma pr_gap_ge (c k : ZMod 6) : -2 ≤ pr c (gap k 1) := by revert c k; decide
lemma gap_zero (k : ZMod 6) : gap k 0 = 0 := by unfold gap; rw [add_zero, sub_self]
lemma gap_opposite (k l : ZMod 6) (h : gap k 1 + gap l 1 = 0) : l = k + 3 := by
  revert k l; decide
lemma gap_two_left (k : ZMod 6) : gap k 1 + gap (k + 2) 1 + gap (k + 2) 1 ≠ 0 := by
  revert k; decide
lemma gap_two_right (k : ZMod 6) : gap k 1 + gap (k - 2) 1 + gap (k + 4) 1 ≠ 0 := by
  revert k; decide
namespace Course
variable [DecidableEq D] {f : V → ℕ} {n : ℕ} {e : ℕ → D} {ε : D → ℤ} {k : D → ZMod 6} {a : ℕ → ℕ}
  (C : Course T f n e ε k a)
include C
theorem not_closed_on (h0 : ∀ l, l + 1 < n → lam T e ε a l = 0 ∧ rho T e ε a l = 0)
    (h1 : ∀ i < n, ε (e i) = -1 ∨ ε (e i) = 0 ∨ ε (e i) = 1) (h2 : ∃ i < n, 0 ≤ ε (e i)) :
    ∑ i ∈ Finset.range n, gap (k (e i)) (1 + (ε (e i) : ZMod 6)) ≠ 0 := by
  intro hcl
  let S := (Finset.range n).filter fun i => 0 ≤ ε (e i)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi, h⟩ := h2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S (lift T e ε a) hSne
  obtain ⟨hi₀, hε₀⟩ := Finset.mem_filter.mp hi₀
  have hi₀ := Finset.mem_range.mp hi₀
  have hlam : ∀ i j, i ≤ j → j < n → ∑ l ∈ Finset.Ico i j, lam T e ε a l = 0 ∧
      ∑ l ∈ Finset.Ico i j, rho T e ε a l = 0 := fun i j _ hj =>
    ⟨Finset.sum_eq_zero fun l hl => (h0 l (by have := (Finset.mem_Ico.mp hl).2; omega)).1,
      Finset.sum_eq_zero fun l hl => (h0 l (by have := (Finset.mem_Ico.mp hl).2; omega)).2⟩
  have hub : ∀ j < n, 0 ≤ ε (e j) →
      lift T e ε a j + ε (e j) ≤ lift T e ε a i₀ + 2 := fun j hj _ => by
    have h3 := h1 j hj
    have h4 := h1 i₀ hi₀
    rcases le_total i₀ j with h | h
    · have := C.lift_le h hj
      rw [(hlam i₀ j h hj).1] at this; omega
    · have := C.le_lift h hi₀
      rw [(hlam j i₀ h hi₀).2] at this; omega
  set c : ZMod 6 := k (e 0) + (lift T e ε a i₀ : ℤ) with hc
  have hpos : ∀ i ∈ Finset.range n, 0 ≤ pr c (gap (k (e i)) (1 + (ε (e i) : ZMod 6))) ∧
      (0 ≤ ε (e i) → 0 < pr c (gap (k (e i)) (1 + (ε (e i) : ZMod 6)))) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hk := C.dir_eq hi'
    rcases h1 i hi' with h | h
    · rw [h, show (1 : ZMod 6) + ((-1 : ℤ) : ZMod 6) = 0 from rfl, gap_zero, pr_zero]
      exact ⟨le_rfl, fun h => by omega⟩
    · have h4 := hmin i (Finset.mem_filter.mpr ⟨hi, by omega⟩)
      have h5 := hub i hi' (by omega)
      have hk' : ∀ t : ℤ, lift T e ε a i = lift T e ε a i₀ + t → k (e i) = c + (t : ℤ) := by
        intro t ht; rw [hk, ht, hc]; push_cast; ring
      suffices 0 < pr c (gap (k (e i)) (1 + (ε (e i) : ZMod 6))) from ⟨this.le, fun _ => this⟩
      rcases h with h | h
      · rw [h, show (1 : ZMod 6) + ((0 : ℤ) : ZMod 6) = 1 from rfl]
        obtain h6 | h6 | h6 : lift T e ε a i = lift T e ε a i₀ + 0 ∨
          lift T e ε a i = lift T e ε a i₀ + 1 ∨ lift T e ε a i = lift T e ε a i₀ + 2 := by omega
        · rw [hk' _ h6, show c + ((0 : ℤ) : ZMod 6) = c by simp, (pr_gap_one c).1]; norm_num
        · rw [hk' _ h6, show ((1 : ℤ) : ZMod 6) = 1 from rfl, (pr_gap_one c).2.1]; norm_num
        · rw [hk' _ h6, show ((2 : ℤ) : ZMod 6) = 2 from rfl, (pr_gap_one c).2.2]; norm_num
      · rw [h, show (1 : ZMod 6) + ((1 : ℤ) : ZMod 6) = 2 from rfl]
        obtain h6 | h6 : lift T e ε a i = lift T e ε a i₀ + 0 ∨
          lift T e ε a i = lift T e ε a i₀ + 1 := by omega
        · rw [hk' _ h6, show c + ((0 : ℤ) : ZMod 6) = c by simp, (pr_gap_two c).1]; norm_num
        · rw [hk' _ h6, show ((1 : ℤ) : ZMod 6) = 1 from rfl, (pr_gap_two c).2]; norm_num
  have h3 := congrArg (pr c) hcl
  rw [pr_sum, pr_zero] at h3
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => (hpos i hi).1).mp h3 i₀
    (Finset.mem_range.mpr hi₀)
  exact absurd h4 ((hpos i₀ (Finset.mem_range.mpr hi₀)).2 hε₀).ne'
end Course
namespace Course
variable [DecidableEq V] [DecidableEq D] {f : V → ℕ} {n : ℕ} {e : ℕ → D} {k : D → ZMod 6}
  {a : ℕ → ℕ}
omit [DecidableEq V] [DecidableEq D] in
lemma angle_inj {d : D} {i j : ℕ} (hi : i < T.deg (T.tail d)) (hj : j < T.deg (T.tail d))
    (h : (T.vrot ^[i]) d = (T.vrot ^[j]) d) : i = j := by
  rw [deg_eq_minimalPeriod] at hi hj
  exact Function.iterate_injOn_Iio_minimalPeriod hi hj h
lemma single_sum_le {x d : D} {I : Finset ℕ} (hI : ∀ i ∈ I, i < T.deg (T.tail d)) :
    ∑ i ∈ I, single T x ((T.vrot ^[i]) d) ≤ (if T.tail d = T.tail x then 1 else 0) ∧
      (∑ i ∈ I, single T x ((T.vrot ^[i]) d) = 1 → ∃ i ∈ I, (T.vrot ^[i]) d = x) := by
  have h1 : ∑ i ∈ I, single T x ((T.vrot ^[i]) d) ≤
      ∑ i ∈ I, (if (T.vrot ^[i]) d = x then 1 else 0 : ℤ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    unfold single
    split_ifs <;> norm_num
  by_cases h : ∃ i ∈ I, (T.vrot ^[i]) d = x
  · obtain ⟨i, hi, hx⟩ := h
    have h2 : T.tail d = T.tail x := by rw [← hx, T.tail_vrot_iterate]
    refine ⟨?_, fun _ => ⟨i, hi, hx⟩⟩
    rw [if_pos h2]
    refine h1.trans (le_of_eq ?_)
    rw [Finset.sum_eq_single_of_mem i hi, if_pos hx]
    intro j hj hji
    exact if_neg fun h => hji (angle_inj (hI j hj) (hI i hi) (h.trans hx.symm))
  · push Not at h
    have h2 : ∑ i ∈ I, (if (T.vrot ^[i]) d = x then 1 else 0 : ℤ) = 0 :=
      Finset.sum_eq_zero fun i hi => if_neg (h i hi)
    rw [h2] at h1
    refine ⟨h1.trans (by split_ifs <;> norm_num), fun h3 => by omega⟩
theorem closed_off {x : D} (C : Course T f n e (single T x) k a) (hn : 0 < n)
    (hx1 : ∀ i < n, e i ≠ x) (hx2 : ∀ i < n, e i ≠ T.rev x)
    (hcl : ∑ i ∈ Finset.range n, gap (k (e i)) 1 + gap (k x) 1 = 0) :
    n = 1 ∧ k x = k (e 0) + 3 := by
  have hε : ∀ i < n, single T x (e i) = 0 := fun i hi => by
    unfold single; rw [if_neg (hx1 i hi), if_neg (hx2 i hi), sub_zero]
  have hβx : ((pathCount T n e x + single T x x : ℤ) : ZMod 6) = 1 := by
    rw [Geo.count_zero (fun i hi h => hx1 i hi h.symm) (fun i hi h => hx2 i hi (by
      rw [h, T.rev_rev]))]
    unfold single
    rw [if_pos rfl, if_neg (T.rev_ne x).symm]; rfl
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  swap
  · obtain rfl : n = 1 := by omega
    refine ⟨rfl, gap_opposite _ _ ?_⟩
    simpa using hcl
  exfalso
  have htail : ∀ i j, i ≤ j → j < n → ∑ l ∈ Finset.Ico i j,
      (if T.tail (e (l + 1)) = T.tail x then 1 else 0 : ℤ) ≤ 1 := by
    intro i j _ hj
    by_cases h : ∃ l ∈ Finset.Ico i j, T.tail (e (l + 1)) = T.tail x
    · obtain ⟨l, hl, h⟩ := h
      rw [Finset.sum_eq_single_of_mem l hl, if_pos h]
      · intro m hm hml
        refine if_neg fun h' => hml ?_
        have hl := (Finset.mem_Ico.mp hl).2
        have hm := (Finset.mem_Ico.mp hm).2
        have := (C.geo.at_corner (l := l) (i := m + 1) (by omega) (by omega)).1 (h'.trans h.symm)
        omega
    · push Not at h
      rw [Finset.sum_eq_zero fun l hl => if_neg (h l hl)]; norm_num
  have hlamle : ∀ l, l + 1 < n → lam T e (single T x) a l ≤
      (if T.tail (e (l + 1)) = T.tail x then 1 else 0) := fun l hl =>
    (single_sum_le fun i hi => by
      have := (Finset.mem_Ico.mp hi).2; have := C.lt l hl; omega).1
  have hrhole : ∀ l, l + 1 < n → rho T e (single T x) a l ≤
      (if T.tail (e (l + 1)) = T.tail x then 1 else 0) := fun l hl =>
    (single_sum_le fun i hi => (Finset.mem_Ico.mp hi).2).1
  set L := lift T e (single T x) a with hL
  have hdiff : ∀ i j, i ≤ j → j < n → L j - L i ≤ 2 ∧ -2 ≤ L j - L i := fun i j hij hj => by
    have h1 := C.lift_le hij hj
    have h2 := C.le_lift hij hj
    rw [← hL] at h1 h2
    rw [hε i (by omega), hε j hj] at h2
    have h3 := (Finset.sum_le_sum fun l hl => hlamle l (by
      have := (Finset.mem_Ico.mp hl).2; omega)).trans (htail i j hij hj)
    have h4 := (Finset.sum_le_sum fun l hl => hrhole l (by
      have := (Finset.mem_Ico.mp hl).2; omega)).trans (htail i j hij hj)
    constructor <;> omega
  have hdiff' : ∀ i j, i < n → j < n → L j - L i ≤ 2 := fun i j hi hj => by
    rcases le_total i j with h | h
    · exact (hdiff i j h hj).1
    · have := (hdiff j i h hi).2; omega
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (Finset.range n) L ⟨0, Finset.mem_range.mpr hn⟩
  have hi₀ := Finset.mem_range.mp hi₀
  have hk : ∀ i < n, ∀ c : ZMod 6, ∀ m t : ℤ, c = k (e 0) + (m : ℤ) → L i = m + t →
      k (e i) = c + (t : ℤ) := fun i hi c m t hc ht => by
    rw [C.dir_eq hi, ← hL, ht, hc]; push_cast; ring
  have hfin : ∀ c : ZMod 6, ¬ 3 ≤ ∑ i ∈ Finset.range n, pr c (gap (k (e i)) 1) := fun c h => by
    have h1 := congrArg (pr c) hcl
    rw [pr_add, pr_sum, pr_zero] at h1
    have := pr_gap_ge c (k x)
    omega
  have hbig : ∀ (c : ZMod 6) (i₁ : ℕ), i₁ < n → (∀ i < n, 1 ≤ pr c (gap (k (e i)) 1)) →
      2 ≤ pr c (gap (k (e i₁)) 1) → False := fun c i₁ hi₁ h1 h2 => by
    refine hfin c ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi₁)]
    have h3 : ((Finset.range n).erase i₁).card • (1 : ℤ) ≤
        ∑ i ∈ (Finset.range n).erase i₁, pr c (gap (k (e i)) 1) :=
      Finset.card_nsmul_le_sum _ _ _ fun i hi =>
        h1 i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hi₁), Finset.card_range] at h3
    simp only [nsmul_eq_mul, mul_one] at h3
    omega
  by_cases hB : ∀ j < n, L j ≤ L i₀ + 1
  ·
    set c : ZMod 6 := k (e 0) + ((L i₀ - 1 : ℤ) : ZMod 6) with hc
    refine hbig c i₀ hi₀ (fun i hi => ?_) ?_
    · have h1 := hB i hi
      have h2 := hmin i (Finset.mem_range.mpr hi)
      obtain h | h : L i = (L i₀ - 1) + 1 ∨ L i = (L i₀ - 1) + 2 := by omega
      · rw [hk i hi c _ 1 hc h, show ((1 : ℤ) : ZMod 6) = 1 from rfl, (pr_gap_one c).2.1]; norm_num
      · rw [hk i hi c _ 2 hc h, show ((2 : ℤ) : ZMod 6) = 2 from rfl, (pr_gap_one c).2.2]
    · rw [hk i₀ hi₀ c _ 1 hc (by omega), show ((1 : ℤ) : ZMod 6) = 1 from rfl, (pr_gap_one c).2.1]
  · push Not at hB
    obtain ⟨j₀, hj₀, hB⟩ := hB
    have hj2 : L j₀ = L i₀ + 2 := by have := hdiff' i₀ j₀ hi₀ hj₀; omega
    set c : ZMod 6 := k (e 0) + ((L i₀ : ℤ) : ZMod 6) with hc
    have hall : ∀ i < n, 1 ≤ pr c (gap (k (e i)) 1) ∧
        (L i = L i₀ + 1 → 2 ≤ pr c (gap (k (e i)) 1)) := fun i hi => by
      have h1 := hdiff' i₀ i hi₀ hi
      have h2 := hmin i (Finset.mem_range.mpr hi)
      obtain h | h | h : L i = L i₀ + 0 ∨ L i = L i₀ + 1 ∨ L i = L i₀ + 2 := by omega
      · rw [hk i hi c _ 0 hc h, show c + ((0 : ℤ) : ZMod 6) = c by simp, (pr_gap_one c).1]
        exact ⟨le_rfl, fun _ => by omega⟩
      · rw [hk i hi c _ 1 hc h, show ((1 : ℤ) : ZMod 6) = 1 from rfl, (pr_gap_one c).2.1]
        exact ⟨by norm_num, fun _ => le_rfl⟩
      · rw [hk i hi c _ 2 hc h, show ((2 : ℤ) : ZMod 6) = 2 from rfl, (pr_gap_one c).2.2]
        exact ⟨le_rfl, fun _ => by omega⟩
    rcases Nat.lt_or_ge 2 n with hn2 | hn2
    · refine hfin c ?_
      have h3 := Finset.card_nsmul_le_sum (Finset.range n) (fun i => pr c (gap (k (e i)) 1)) 1
        fun i hi => (hall i (Finset.mem_range.mp hi)).1
      rw [Finset.card_range] at h3
      simp only [nsmul_eq_mul, mul_one] at h3
      omega
    · obtain rfl : n = 2 := by omega
      have hL0 : L 0 = 0 := by rw [hL]; simp [lift]
      have hL1 : L 1 = 3 - a 0 + lam T e (single T x) a 0 := by rw [hL]; simp [lift]
      have hk1 := C.dir_eq (j := 1) (by norm_num)
      rw [← hL] at hk1
      have h5 := C.geo.left_turns C.angle (i := 0) (j := 1) (by norm_num) (by norm_num)
      have h6 := C.geo.right_turns (b := fun l => T.deg (T.tail (e (l + 1))) - a l)
        (fun l hl => C.right_angle hl) (i := 0) (j := 1) (by norm_num) (by norm_num)
      simp only [Nat.Ico_zero_eq_range, Finset.sum_range_one, zero_add] at h5 h6
      have h7 := C.deg_split (l := 0) (by norm_num)
      rw [hε 0 (by norm_num), hε (0 + 1) (by norm_num)] at h7
      have h8 := C.lt 0 (by norm_num)
      have h9 := hlamle 0 (by norm_num)
      have h10 := hrhole 0 (by norm_num)
      have hle1 : (if T.tail (e (0 + 1)) = T.tail x then 1 else 0 : ℤ) ≤ 1 := by
        split_ifs <;> norm_num
      simp only [zero_add] at h7 h8
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hcl
      have hcase : L 1 = 2 ∨ L 1 = -2 := by
        have hi₀' : i₀ = 0 ∨ i₀ = 1 := by omega
        have hj₀' : j₀ = 0 ∨ j₀ = 1 := by omega
        rcases hi₀' with rfl | rfl <;> rcases hj₀' with rfl | rfl <;> omega
      rcases hcase with h | h
      · have ha : a 0 = 2 := by omega
        have hl : lam T e (single T x) a 0 = 1 := by omega
        obtain ⟨i, hi, hx⟩ := (single_sum_le (T := T) (x := x) (d := e (0 + 1))
          (I := Finset.Ico 1 (a 0)) fun i hi => by
            have := (Finset.mem_Ico.mp hi).2; simp only [zero_add]; omega).2 hl
        rw [ha] at hi
        obtain rfl : i = 1 := by have := Finset.mem_Ico.mp hi; omega
        have hkx := C.dir.vrot (e 1)
        rw [show T.vrot (e 1) = x from hx] at hkx
        simp only [hβx] at hkx
        rw [h] at hk1
        rw [add_sub_cancel_right] at hkx
        rw [hkx, hk1] at hcl
        exact gap_two_left _ hcl
      · have hl : rho T e (single T x) a 0 = 1 := by omega
        have hb : T.deg (T.tail (e 1)) = a 0 + 2 := by omega
        obtain ⟨i, hi, hx⟩ := (single_sum_le (T := T) (x := x) (d := e (0 + 1))
          (I := Finset.Ico (a 0 + 1) (T.deg (T.tail (e (0 + 1))))) fun i hi =>
            (Finset.mem_Ico.mp hi).2).2 hl
        obtain rfl : i = a 0 + 1 := by
          have := Finset.mem_Ico.mp hi; simp only [zero_add] at this; omega
        rw [Function.iterate_succ_apply', C.angle 0 (by norm_num)] at hx
        have hkx := C.dir.vrot (T.rev (e 0))
        have hkr := C.dir.rev (e 0)
        rw [hx] at hkx
        simp only [hβx] at hkx
        rw [add_sub_cancel_right] at hkx
        simp only [C.geo.count_eq (show 0 < 2 by norm_num), hε 0 (by norm_num)] at hkr
        rw [hkx, hkr, hk1, h] at hcl
        refine gap_two_right (k (e 0)) ?_
        rw [← hcl]
        have e1 : k (e 0) + ((-2 : ℤ) : ZMod 6) = k (e 0) - 2 := by push_cast; ring
        have e2 : k (e 0) + 3 + (((1 : ℤ) + 0 : ℤ) : ZMod 6) = k (e 0) + 4 := by
          push_cast; ring
        rw [e1, e2]
end Course
end Geodesic
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Abstract
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {T : DartTriangulation V D}
lemma fiber_path {f : V → ℕ} {n : ℕ} {e : ℕ → D} (G : Geo T f n e) (hn : 0 < n) (v : V) :
    ∑ d ∈ T.dartFiber v, pathCount T n e d =
      (if T.tail (e 0) = v then 1 else 0) - (if T.head (e (n - 1)) = v then 1 else 0) := by
  have h : ∀ m, m < n → ∑ i ∈ Finset.range (m + 1), ((if T.tail (e i) = v then 1 else 0 : ℤ) -
      (if T.head (e i) = v then 1 else 0)) =
      (if T.tail (e 0) = v then 1 else 0) - (if T.head (e m) = v then 1 else 0) := by
    intro m
    induction m with
    | zero => intro _; rw [Finset.sum_range_one]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), G.next m hm]; ring
  rw [← h (n - 1) (by omega), Nat.sub_add_cancel hn]
  unfold pathCount
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => fiber_single (e i) v
omit [DecidableEq V] in
lemma exists_course {f : V → ℕ} {n : ℕ} {e : ℕ → D} (G : Geo T f n e) {ε : D → ℤ}
    {k : D → ZMod 6} (hk : IsDir T (fun d => ((pathCount T n e d + ε d : ℤ) : ZMod 6)) k)
    (hε : ∀ d, ε (T.rev d) = -ε d)
    (hdeg : ∀ l, l + 1 < n → (T.deg (T.tail (e (l + 1))) : ℤ) =
      6 + ∑ d ∈ T.dartFiber (T.tail (e (l + 1))), ε d) : ∃ a, Course T f n e ε k a := by
  have h : ∀ l, ∃ a, l + 1 < n → 0 < a ∧ a < T.deg (T.tail (e (l + 1))) ∧
      (T.vrot ^[a]) (e (l + 1)) = T.rev (e l) := fun l => by
    by_cases hl : l + 1 < n
    · obtain ⟨a, ha⟩ := exists_angle (d := T.rev (e l)) (G.next l hl)
        (G.ne_rev hl (by omega))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose a ha using h
  exact ⟨a, G, hk, hε, fun l hl => (ha l hl).1, fun l hl => (ha l hl).2.1,
    fun l hl => (ha l hl).2.2, hdeg⟩
omit [DecidableEq V] in
lemma lam_rho_zero {f : V → ℕ} {n : ℕ} {e : ℕ → D} {ε : D → ℤ} {k : D → ZMod 6} {a : ℕ → ℕ}
    (C : Course T f n e ε k a)
    (h0 : ∀ d, (∀ i < n, d ≠ e i) → (∀ i < n, d ≠ T.rev (e i)) → ε d = 0) (l : ℕ)
    (hl : l + 1 < n) : Course.lam T e ε a l = 0 ∧ Course.rho T e ε a l = 0 := by
  have key : ∀ i, 0 < i → i < T.deg (T.tail (e (l + 1))) → i ≠ a l →
      ε ((T.vrot ^[i]) (e (l + 1))) = 0 := fun i hi hid hia => by
    have h1 := T.tail_vrot_iterate i (e (l + 1))
    refine h0 _ (fun j hj h => ?_) fun j hj h => ?_
    · rw [h] at h1
      rw [(C.geo.at_corner hl hj).1 h1] at h
      exact hi.ne' (Course.angle_inj hid (T.deg_pos _) h)
    · rw [h] at h1
      rw [(C.geo.at_corner hl hj).2 h1, ← C.angle l hl] at h
      exact hia (Course.angle_inj hid (C.lt l hl) h)
  have h2 := C.lt l hl
  constructor
  · refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.mp hi
    exact key i h3 (by omega) (by omega)
  · refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.mp hi
    exact key i (by omega) h4 (by omega)
omit [DecidableEq V] in
lemma path_closes (hT : Closes T) {n : ℕ} {e : ℕ → D} {ε : D → ℤ}
    (hε : ∀ d, ε (T.rev d) = -ε d) (S : Finset D) (hS : ∀ d ∈ S, T.rev d ∉ S)
    (hpS : ∀ i < n, e i ∈ S) (h0 : ∀ d, d ∉ S → T.rev d ∉ S → ε d = 0)
    (hv : ∀ v, (T.deg v : ℤ) = 6 + ∑ d ∈ T.dartFiber v, (pathCount T n e d + ε d)) :
    ∃ k, IsDir T (fun d => ((pathCount T n e d + ε d : ℤ) : ZMod 6)) k ∧
      ∑ d ∈ S, gap (k d) ((pathCount T n e d + ε d : ℤ) : ZMod 6) = 0 := by
  refine hT S _ hS (fun d => ?_) (fun d h1 h2 => ?_) fun v => ?_
  · rw [pathCount_rev, hε]; push_cast; ring
  · rw [h0 d h1 h2, Geo.count_zero (T := T) (d := d) (fun i hi h => h1 (h ▸ hpS i hi)) fun i hi h => h2 (by
      rw [h, T.rev_rev]; exact hpS i hi)]
    rfl
  · have h := congrArg (Int.cast : ℤ → ZMod 6) (hv v)
    rw [← Int.cast_sum]
    push_cast at h ⊢
    rw [h, show (6 : ZMod 6) = 0 from rfl, zero_add]
omit [DecidableEq V] [DecidableEq D] in
lemma sum_path_image [DecidableEq D] {f : V → ℕ} {n : ℕ} {e : ℕ → D} (G : Geo T f n e)
    (g : D → Eisenstein) :
    ∑ d ∈ (Finset.range n).image e, g d = ∑ i ∈ Finset.range n, g (e i) :=
  Finset.sum_image fun _ hi _ hj h =>
    G.inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
omit [DecidableEq V] in
lemma path_image_rev {f : V → ℕ} {n : ℕ} {e : ℕ → D} (G : Geo T f n e) :
    ∀ d ∈ (Finset.range n).image e, T.rev d ∉ (Finset.range n).image e := by
  intro d hd h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨j, hj, h⟩ := Finset.mem_image.mp h
  exact G.ne_rev (Finset.mem_range.mp hj) (Finset.mem_range.mp hi) h
omit [DecidableEq V] in
lemma path_not_closes (hT : Closes T) {f : V → ℕ} {n : ℕ} {e : ℕ → D} (G : Geo T f n e)
    {ε : D → ℤ} (hε : ∀ d, ε (T.rev d) = -ε d)
    (h0 : ∀ d, (∀ i < n, d ≠ e i) → (∀ i < n, d ≠ T.rev (e i)) → ε d = 0)
    (h1 : ∀ i < n, ε (e i) = -1 ∨ ε (e i) = 0 ∨ ε (e i) = 1) (h2 : ∃ i < n, 0 ≤ ε (e i))
    (hv : ∀ v, (T.deg v : ℤ) = 6 + ∑ d ∈ T.dartFiber v, (pathCount T n e d + ε d))
    (hdeg : ∀ l, l + 1 < n → (T.deg (T.tail (e (l + 1))) : ℤ) =
      6 + ∑ d ∈ T.dartFiber (T.tail (e (l + 1))), ε d) : False := by
  obtain ⟨k, hk, hcl⟩ := path_closes hT hε ((Finset.range n).image e) (path_image_rev G)
    (fun i hi => Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)) (fun d h3 h4 => h0 d
      (fun i hi h => h3 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))
      fun i hi h => h4 (by
        rw [h, T.rev_rev]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))) hv
  obtain ⟨a, C⟩ := exists_course G hk hε hdeg
  refine C.not_closed_on (lam_rho_zero C h0) h1 h2 ?_
  rw [sum_path_image G] at hcl
  rw [← hcl]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [G.count_eq (Finset.mem_range.mp hi)]
  push_cast; rfl
omit [DecidableEq V] [DecidableEq D] in
lemma Geo.interior {f : V → ℕ} {n : ℕ} {e : ℕ → D} (G : Geo T f n e) {l : ℕ} (hl : l + 1 < n) :
    T.tail (e 0) ≠ T.tail (e (l + 1)) ∧ T.head (e (n - 1)) ≠ T.tail (e (l + 1)) := by
  have h1 := G.tail 0 (by omega)
  have h2 := G.tail (l + 1) hl
  have h3 := G.head (n - 1) (by omega)
  constructor <;> intro h
  · rw [h] at h1; omega
  · rw [h] at h3; omega
theorem opposite_edge (hT : Closes T) (hc : IsConnected T) {P Q : V} {x : D} (hPQ : P ≠ Q)
    (hxP : T.head x ≠ P) (hxQ : T.tail x ≠ Q)
    (hdeg : ∀ v, (T.deg v : ℤ) = 6 + (((if P = v then 1 else 0) - (if Q = v then 1 else 0)) +
      ((if T.tail x = v then 1 else 0) - (if T.head x = v then 1 else 0)))) :
    ∃ y k, T.tail y = P ∧ T.head y = Q ∧ y ≠ x ∧ y ≠ T.rev x ∧
      IsDir T (fun d => ((Course.single T y d + Course.single T x d : ℤ) : ZMod 6)) k ∧
      k x = k y + 3 := by
  obtain ⟨f, n, e, G, hn, h0, h1, -⟩ := exists_geo hc hPQ
  have hfib := fiber_path G hn
  rw [h0, h1] at hfib
  have hv : ∀ v, (T.deg v : ℤ) =
      6 + ∑ d ∈ T.dartFiber v, (pathCount T n e d + Course.single T x d) := fun v => by
    rw [Finset.sum_add_distrib, hfib, fiber_single, hdeg]
  have hint : ∀ l, l + 1 < n → (T.deg (T.tail (e (l + 1))) : ℤ) =
      6 + ∑ d ∈ T.dartFiber (T.tail (e (l + 1))), Course.single T x d := fun l hl => by
    obtain ⟨h2, h3⟩ := G.interior hl
    rw [h0] at h2; rw [h1] at h3
    rw [fiber_single, hdeg, if_neg h2, if_neg h3]; ring
  by_cases hon : ∃ c < n, e c = x ∨ e c = T.rev x
  · exfalso
    obtain ⟨c, hcn, hcx⟩ := hon
    refine path_not_closes hT G (single_rev x) (fun d h2 h3 => ?_) (fun i _ => ?_) ⟨0, hn, ?_⟩
      hv hint
    · unfold Course.single
      rcases hcx with rfl | hcx
      · rw [if_neg (h2 c hcn), if_neg (h3 c hcn), sub_zero]
      · rw [if_neg fun h => h3 c hcn (by rw [hcx, T.rev_rev, h]),
          if_neg fun h => h2 c hcn (by rw [hcx, h]), sub_zero]
    · unfold Course.single
      split_ifs <;> norm_num
    · unfold Course.single
      rw [if_neg (show ¬ e 0 = T.rev x from fun h => hxP (by rw [← h0, h]; rfl))]
      split_ifs <;> norm_num
  · push Not at hon
    have hx1 : ∀ i < n, e i ≠ x := fun i hi => (hon i hi).1
    have hx2 : ∀ i < n, e i ≠ T.rev x := fun i hi => (hon i hi).2
    have hxS : x ∉ (Finset.range n).image e := fun h => by
      obtain ⟨i, hi, h⟩ := Finset.mem_image.mp h
      exact hx1 i (Finset.mem_range.mp hi) h
    have hxS' : T.rev x ∉ (Finset.range n).image e := fun h => by
      obtain ⟨i, hi, h⟩ := Finset.mem_image.mp h
      exact hx2 i (Finset.mem_range.mp hi) h
    have hS : ∀ d ∈ insert x ((Finset.range n).image e),
        T.rev d ∉ insert x ((Finset.range n).image e) := by
      intro d hd h
      rcases Finset.mem_insert.mp hd with rfl | hd
      · rcases Finset.mem_insert.mp h with h | h
        · exact T.rev_ne _ h
        · exact hxS' h
      · rcases Finset.mem_insert.mp h with h | h
        · exact hxS' (by rw [← h, T.rev_rev]; exact hd)
        · exact path_image_rev G d hd h
    have hS0 : ∀ d, d ∉ insert x ((Finset.range n).image e) →
        T.rev d ∉ insert x ((Finset.range n).image e) → Course.single T x d = 0 := by
      intro d h2 h3
      unfold Course.single
      rw [if_neg fun h : d = x => h2 (by rw [h]; exact Finset.mem_insert_self _ _),
        if_neg fun h : d = T.rev x => h3 (by rw [h, T.rev_rev]; exact Finset.mem_insert_self _ _), sub_zero]
    obtain ⟨k, hk, hcl⟩ := path_closes hT (single_rev x) (insert x ((Finset.range n).image e))
      hS (fun i hi => Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))) hS0 hv
    obtain ⟨a, C⟩ := exists_course G hk (single_rev x) hint
    have hcx : pathCount T n e x = 0 := Geo.count_zero (fun i hi h => hx1 i hi h.symm)
      fun i hi h => hx2 i hi (by rw [h, T.rev_rev])
    have hsx : Course.single T x x = 1 := by
      unfold Course.single
      rw [if_pos rfl, if_neg (T.rev_ne x).symm, sub_zero]
    rw [Finset.sum_insert hxS, sum_path_image G, hcx, hsx] at hcl
    obtain ⟨h2, h3⟩ := C.closed_off hn hx1 hx2 (by
      rw [add_comm, ← hcl]
      refine congrArg₂ _ (by norm_num) (Finset.sum_congr rfl fun i hi => ?_)
      have hi := Finset.mem_range.mp hi
      rw [G.count_eq hi]
      unfold Course.single
      rw [if_neg (hx1 i hi), if_neg (hx2 i hi)]
      norm_num)
    subst h2
    refine ⟨e 0, k, h0, h1, hx1 0 hn, hx2 0 hn, ?_, h3⟩
    have : pathCount T 1 e = Course.single T (e 0) := by
      funext d; unfold pathCount Course.single; rw [Finset.sum_range_one]
    rw [← this]; exact hk
end Abstract
end ErdosOler.Structure
end
section
end
section
end
section
end
section
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
lemma rot_cases (k : ZMod 6) :
    (Eisenstein.rot k = ⟨1, 0⟩ ∧ Eisenstein.rot (k + 1) = ⟨0, 1⟩ ∧ Eisenstein.rot (k + 2) = ⟨-1, 1⟩) ∨
    (Eisenstein.rot k = ⟨0, 1⟩ ∧ Eisenstein.rot (k + 1) = ⟨-1, 1⟩ ∧ Eisenstein.rot (k + 2) = ⟨-1, 0⟩) ∨
    (Eisenstein.rot k = ⟨-1, 1⟩ ∧ Eisenstein.rot (k + 1) = ⟨-1, 0⟩ ∧ Eisenstein.rot (k + 2) = ⟨0, -1⟩) ∨
    (Eisenstein.rot k = ⟨-1, 0⟩ ∧ Eisenstein.rot (k + 1) = ⟨0, -1⟩ ∧ Eisenstein.rot (k + 2) = ⟨1, -1⟩) ∨
    (Eisenstein.rot k = ⟨0, -1⟩ ∧ Eisenstein.rot (k + 1) = ⟨1, -1⟩ ∧ Eisenstein.rot (k + 2) = ⟨1, 0⟩) ∨
    (Eisenstein.rot k = ⟨1, -1⟩ ∧ Eisenstein.rot (k + 1) = ⟨1, 0⟩ ∧ Eisenstein.rot (k + 2) = ⟨0, 1⟩) := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by revert k; decide
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
section Lattice
variable {a a' b b' c c' : ℤ}
lemma hex_two {z : Eisenstein} {k : ZMod 6} (h1 : InHex a a' b b' c c' (z + Eisenstein.rot k))
    (h2 : InHex a a' b b' c c' (z + Eisenstein.rot (k + 2))) :
    InHex a a' b b' c c' z ∧ InHex a a' b b' c c' (z + Eisenstein.rot (k + 1)) := by
  obtain ⟨x, y⟩ := z
  rcases rot_cases k with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
    ⟨e1, e2, e3⟩ <;> rw [e1] at h1 <;> rw [e3] at h2 <;> rw [e2] <;>
    simp only [InHex, Eisenstein.add_re, Eisenstein.add_im] at h1 h2 ⊢ <;> omega
end Lattice
section Glued
variable {V_phys D_phys : Type*} [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys]
  [Fintype D_phys] {P : PhysicalDisk V_phys D_phys}
  (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
    ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
def Orig (P : PhysicalDisk V_phys D_phys) (v : P.GluedV) : Prop :=
  ∃ d : D_phys, P.gluedTail (Sum.inl d) = v
lemma vrot_out {z : Eisenstein} {k : ZMod 6} (h : ((z, k) : LDart) ∉ P.patchDarts)
    (h' : ((z, k + 1) : LDart) ∈ P.patchDarts) :
    ∃ d, ((P.gluedTriangulation hvrot)).vrot (Sum.inr ⟨(z, k), h⟩) = Sum.inl d := by
  have h1 : stdFnext.symm (z, k) ∉ P.patchDarts := fun h2 => h (by
    have := P.patch_fnext _ h2; rwa [Equiv.apply_symm_apply] at this)
  have h2 : stdRev (stdFnext.symm (z, k)) = (z, k + 1) := stdVrot_eq (z, k)
  exact gluedRev_inr_patch h1 (by rw [h2]; exact h')
lemma vrot_iter {z : Eisenstein} {k : ZMod 6} (h : ((z, k) : LDart) ∉ P.patchDarts) (n : ℕ)
    (hn : ∀ i ≤ n, ((z, k + i) : LDart) ∉ P.patchDarts) :
    (((P.gluedTriangulation hvrot)).vrot ^[n]) (Sum.inr ⟨(z, k), h⟩) = Sum.inr ⟨(z, k + n), hn n le_rfl⟩ := by
  induction n with
  | zero => exact congrArg Sum.inr (Subtype.ext (by simp))
  | succ n ih =>
    have h2 : ((z, k + n + 1) : LDart) ∉ P.patchDarts := by
      have := hn (n + 1) le_rfl
      push_cast at this; rwa [← add_assoc] at this
    rw [Function.iterate_succ_apply', ih fun i hi => hn i (by omega), vrot_inr P hvrot _ h2]
    exact congrArg Sum.inr (Subtype.ext (by push_cast; rw [add_assoc]))
lemma last_out {Q : ZMod 6 → Prop} {k l : ZMod 6} (hk : ¬ Q k) (hl : Q l) :
    ∃ i, ¬ Q i ∧ Q (i + 1) := by
  by_contra h
  push Not at h
  have : ∀ n : ℕ, ¬ Q (k + n) := fun n => by
    induction n with
    | zero => simpa using hk
    | succ n ih => have := h _ ih; push_cast; rwa [← add_assoc]
  refine this (l - k).val ?_
  rwa [ZMod.natCast_val, ZMod.cast_id, add_sub_cancel]
include hvrot in
theorem orig_inr {z : Eisenstein} (hz : ∃ k, ((z, k) : LDart) ∉ P.patchDarts) :
    Orig P (Sum.inr ⟨z, hz⟩) ↔ ∃ k, ((z, k) : LDart) ∈ P.patchDarts := by
  obtain ⟨k, hk⟩ := hz
  constructor
  · rintro ⟨d, hd⟩
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := hvrot (Sum.inr ⟨(z, k), hk⟩) (Sum.inl d) hd.symm
    have := vrot_iter hvrot hk n fun i _ => h _
    exact Sum.inl_ne_inr (hn.symm.trans this)
  · rintro ⟨l, hl⟩
    obtain ⟨i, h1, h2⟩ := last_out (Q := fun k => ((z, k) : LDart) ∈ P.patchDarts) hk hl
    obtain ⟨d, hd⟩ := vrot_out hvrot h1 h2
    refine ⟨d, ?_⟩
    have := ((P.gluedTriangulation hvrot)).tail_vrot (Sum.inr ⟨(z, i), h1⟩)
    rw [hd] at this; exact this
include hvrot in
lemma not_orig {v : P.GluedV} (h : ¬ Orig P v) :
    ∃ z, ∃ hz : ∀ k, ((z, k) : LDart) ∉ P.patchDarts, v = Sum.inr ⟨z, 0, hz 0⟩ := by
  rcases v with ⟨v, hv⟩ | ⟨z, hz⟩
  · obtain ⟨d, hd⟩ := P.nonempty_int_fiber v hv
    refine (h ⟨d, ?_⟩).elim
    change P.embedV (P.tail d) = _
    rw [hd]; unfold PhysicalDisk.embedV
    split
    · rfl
    · rename_i h1; rw [hv] at h1; cases h1
  · have := mt (orig_inr hvrot hz).mpr h
    push Not at this
    exact ⟨z, this, rfl⟩
lemma deg_added {v : P.GluedV} (h : ¬ Orig P v) : ((P.gluedTriangulation hvrot)).deg v = 6 := by
  obtain ⟨z, hz, rfl⟩ := not_orig hvrot h
  change ((P.gluedTriangulation hvrot)).deg (((P.gluedTriangulation hvrot)).tail (Sum.inr ⟨(z, 0), hz 0⟩)) = 6
  rw [deg_eq_minimalPeriod]
  set m := Function.minimalPeriod ((P.gluedTriangulation hvrot)).vrot (Sum.inr ⟨(z, 0), hz 0⟩) with hm
  have h1 : ∀ n : ℕ, (((P.gluedTriangulation hvrot)).vrot ^[n]) (Sum.inr ⟨(z, 0), hz 0⟩) = Sum.inr ⟨(z, 0), hz 0⟩ ↔
      (n : ZMod 6) = 0 := fun n => by
    rw [vrot_iter hvrot (hz 0) n fun i _ => hz _]
    constructor
    · intro e
      have := congrArg (fun x : LDart => x.2) (congrArg Subtype.val (Sum.inr.inj e))
      simpa using this
    · intro e
      exact congrArg Sum.inr (Subtype.ext (by simp [e]))
  have h6 : m ∣ 6 := Function.IsPeriodicPt.minimalPeriod_dvd ((h1 6).mpr (by decide))
  have h0 : 6 ∣ m := (ZMod.natCast_eq_zero_iff m 6).mp ((h1 m).mp Function.iterate_minimalPeriod)
  exact Nat.dvd_antisymm h6 h0
include hvrot in
lemma orig_hex {a a' b b' c c' : ℤ} (hQ : ∀ z k, ((z, k) : LDart) ∈ P.patchDarts ↔
      InHex a a' b b' c c' z ∧ InHex a a' b b' c c' (z + Eisenstein.rot k) ∧
        InHex a a' b b' c c' (z + Eisenstein.rot (k + 1)))
    {z : Eisenstein} (hz : ∃ k, ((z, k) : LDart) ∉ P.patchDarts)
    (h : Orig P (Sum.inr ⟨z, hz⟩)) : InHex a a' b b' c c' z := by
  obtain ⟨k, hk⟩ := (orig_inr hvrot hz).mp h
  exact ((hQ _ _).mp hk).1
end Glued
end ErdosOler.Structure
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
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
lemma triangle_diam_lt_two_at_most_one_interior {A B C P Q : P2}
    (hAB : dist A B < 2) (hBC : dist B C < 2) (hCA : dist C A < 2)
    (hPA : 1 ≤ dist P A) (hPB : 1 ≤ dist P B) (hPC : 1 ≤ dist P C)
    (hQA : 1 ≤ dist Q A) (hQB : 1 ≤ dist Q B) (hQC : 1 ≤ dist Q C)
    (hP : ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ P = α • A + β • B + γ • C)
    (hQ : ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ Q = α • A + β • B + γ • C) :
    dist P Q < 1 := by
  have sum3 : ∀ {s : Set P2}, Convex ℝ s → ∀ {x y z : P2} {a b c : ℝ}, x ∈ s → y ∈ s → z ∈ s →
      0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → a • x + b • y + c • z ∈ s := by
    intro s hs x y z a b c hx hy hz ha hb hc h
    have := hs.sum_mem (t := Finset.univ) (w := ![a, b, c]) (z := ![x, y, z])
      (by simp [Fin.forall_fin_succ, ha, hb, hc]) (by simpa [Fin.sum_univ_three])
      (by simp [Fin.forall_fin_succ, hx, hy, hz])
    simpa [Fin.sum_univ_three] using this
  have corner : ∀ {U V W : P2} {a b c : ℝ}, dist U V < 2 → dist U W < 2 → 0 ≤ b → 0 ≤ c →
      a + b + c = 1 → 1 ≤ dist (a • U + b • V + c • W) U → a < 1 / 2 := by
    intro U V W a b c hUV hUW hb hc h hfar
    by_contra ha
    have hmem : ∀ X : P2, dist U X < 2 → midpoint ℝ U X ∈ Metric.ball U 1 := fun X hX => by
      rw [Metric.mem_ball, dist_midpoint_left, Real.norm_two]; linarith
    have e : a • U + b • V + c • W
        = (2 * a - 1) • U + (2 * b) • midpoint ℝ U V + (2 * c) • midpoint ℝ U W := by
      obtain rfl : a = 1 - b - c := by linarith
      simp only [midpoint_eq_smul_add, invOf_eq_inv]
      module
    refine not_lt.mpr hfar (Metric.mem_ball.mp (e ▸ sum3 (convex_ball U 1)
      (Metric.mem_ball_self one_pos) (hmem V hUV) (hmem W hUW) ?_ ?_ ?_ ?_)) <;> linarith
  set M : Set P2 := {midpoint ℝ B C, midpoint ℝ C A, midpoint ℝ A B} with hM
  have medial : ∀ X : P2, 1 ≤ dist X A → 1 ≤ dist X B → 1 ≤ dist X C →
      (∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ X = α • A + β • B + γ • C) →
      X ∈ convexHull ℝ M := by
    rintro X hA hB hC ⟨α, β, γ, hα, hβ, hγ, h, rfl⟩
    have h1 : α < 1 / 2 := corner (W := C) hAB (by rwa [dist_comm]) hβ hγ h hA
    have h2 : β < 1 / 2 := corner (W := A) hBC (by rwa [dist_comm]) hγ hα (by linarith)
      (by rwa [show β • B + γ • C + α • A = α • A + β • B + γ • C by module])
    have h3 : γ < 1 / 2 := corner (W := B) hCA (by rwa [dist_comm]) hα hβ (by linarith)
      (by rwa [show γ • C + α • A + β • B = α • A + β • B + γ • C by module])
    have e : α • A + β • B + γ • C = (1 - 2 * α) • midpoint ℝ B C
        + (1 - 2 * β) • midpoint ℝ C A + (1 - 2 * γ) • midpoint ℝ A B := by
      obtain rfl : α = 1 - β - γ := by linarith
      simp only [midpoint_eq_smul_add, invOf_eq_inv]
      module
    rw [e]
    refine sum3 (convex_convexHull ℝ M) (subset_convexHull ℝ M (by simp [hM]))
      (subset_convexHull ℝ M (by simp [hM])) (subset_convexHull ℝ M (by simp [hM])) ?_ ?_ ?_ ?_
      <;> linarith
  have side : ∀ U V W : P2, dist V W < 2 → dist (midpoint ℝ U V) (midpoint ℝ U W) < 1 := by
    intro U V W h
    have := dist_midpoint_midpoint_le (V := P2) U V U W
    rw [dist_self] at this
    linarith
  have h1 : dist (midpoint ℝ B C) (midpoint ℝ C A) < 1 :=
    midpoint_comm (R := ℝ) C B ▸ side C B A (by rwa [dist_comm])
  have h2 : dist (midpoint ℝ C A) (midpoint ℝ A B) < 1 :=
    midpoint_comm (R := ℝ) A C ▸ side A C B (by rwa [dist_comm])
  have h3 : dist (midpoint ℝ A B) (midpoint ℝ B C) < 1 :=
    midpoint_comm (R := ℝ) B A ▸ side B A C (by rwa [dist_comm])
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    convexHull_exists_dist_ge2 (medial P hPA hPB hPC hP) (medial Q hQA hQB hQC hQ)
  refine hxy.trans_lt ?_
  simp only [hM, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
      | (rw [dist_self]; exact one_pos)
      | assumption
      | (rw [dist_comm]; assumption)
end ErdosOler.Disk
end
section
end
section
end
section
end
section
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4 ErdosOler.Close1 ErdosOler.Foundations.F1 ErdosOler.Structure
section LinkDart
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W)
lemma dartHead_linkDart (i : ZMod m) : dartHead (linkDart W T i) = W.c (i + 1) :=
  congrArg Prod.snd (dartEdge_linkDart W T i)
lemma exists_twin {d : FaceDart T.F} (h : dartEdge d ∉ W.B) :
    ∃ d' : FaceDart T.F, dartEdge d' = (dartEdge d).swap := by
  obtain ⟨d', hd', -⟩ := exists_unique_int_twin T.hV d h
  exact ⟨d', hd'.1⟩
end LinkDart
end ErdosOler.Disk
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4 ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Foundations.F1
open ErdosOler.Structure
section
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
end
def GluedSimple : Prop := ∀ (m : ℕ) [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
  (h : Rot W T k ℓ), (gt W T k ℓ h).NoParallelEdges ∧ (∀ v, 4 ≤ (gt W T k ℓ h).deg v) ∧
    (gt W T k ℓ h).AllThreeCyclesFacial
end ErdosOler.Disk
end
section
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4 ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Foundations.F1
open ErdosOler.Structure
section
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W)
variable (k : ℕ) (ℓ : ℝ)
end
section
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ) (h : Rot W T k ℓ)
end
end ErdosOler.Disk
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Close1B ErdosOler.Foundations.F1
open ErdosOler.Structure
open Filter Topology
section Hex
variable {a a' b b' c c' : ℤ}
lemma hex_nondeg {z : Eisenstein} {k : ZMod 6} (h0 : InHex a a' b b' c c' z)
    (h1 : InHex a a' b b' c c' (z + Eisenstein.rot k))
    (h2 : InHex a a' b b' c c' (z + Eisenstein.rot (k + 1))) : a < a' ∧ b < b' ∧ c < c' := by
  obtain ⟨x, y⟩ := z
  rcases rot_cases k with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ |
    ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> rw [e1] at h1 <;> rw [e2] at h2 <;>
    simp only [InHex, Eisenstein.add_re, Eisenstein.add_im] at h0 h1 h2 <;> omega
lemma hex_side (hn : a < a' ∧ b < b' ∧ c < c') {z : Eisenstein} {k : ZMod 6}
    (h0 : InHex a a' b b' c c' z) (h1 : InHex a a' b b' c c' (z + Eisenstein.rot k)) :
    InHex a a' b b' c c' (z + Eisenstein.rot (k + 1)) ∨
      InHex a a' b b' c c' (z + Eisenstein.rot (k + 5)) := by
  obtain ⟨x, y⟩ := z
  have h := rot_cases (k + 5)
  rw [show k + 5 + 1 = k by clear * -; revert k; decide,
    show k + 5 + 2 = k + 1 by clear * -; revert k; decide] at h
  rcases h with ⟨e5, e0, e1⟩ | ⟨e5, e0, e1⟩ | ⟨e5, e0, e1⟩ | ⟨e5, e0, e1⟩ |
    ⟨e5, e0, e1⟩ | ⟨e5, e0, e1⟩ <;> rw [e0] at h1 <;> rw [e1, e5] <;>
    simp only [InHex, Eisenstein.add_re, Eisenstein.add_im] at h0 h1 ⊢ <;> omega
lemma hex_outer {z : Eisenstein} {i j : ZMod 6} (h0 : ¬ InHex a a' b b' c c' z)
    (h1 : InHex a a' b b' c c' (z + Eisenstein.rot i))
    (h2 : InHex a a' b b' c c' (z + Eisenstein.rot j)) (hij : i ≠ j) :
    j = i + 1 ∨ i = j + 1 := by
  obtain ⟨x, y⟩ := z
  have six : ∀ k : ZMod 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
  have r0 : Eisenstein.rot 0 = ⟨1, 0⟩ := rfl
  have r1 : Eisenstein.rot 1 = ⟨0, 1⟩ := rfl
  have r2 : Eisenstein.rot 2 = ⟨-1, 1⟩ := rfl
  have r3 : Eisenstein.rot 3 = ⟨-1, 0⟩ := rfl
  have r4 : Eisenstein.rot 4 = ⟨0, -1⟩ := rfl
  have r5 : Eisenstein.rot 5 = ⟨1, -1⟩ := rfl
  rcases six i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases six j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl hij
      | exact Or.inl (by decide)
      | exact Or.inr (by decide)
      | (exfalso
         simp only [InHex, Eisenstein.add_re, Eisenstein.add_im, r0, r1, r2, r3, r4, r5]
           at h0 h1 h2
         omega)
end Hex
lemma rot_inj : ∀ i j : ZMod 6, Eisenstein.rot i = Eisenstein.rot j → i = j := by decide
lemma add_rot_ne (z : Eisenstein) (k : ZMod 6) : z + Eisenstein.rot k ≠ z := by
  have h : ∀ k : ZMod 6, Eisenstein.rot k ≠ 0 := by decide
  intro h'
  exact h k (add_left_cancel (a := z) (by rw [h', add_zero]))
lemma rot_consec {z : Eisenstein} {i j k : ZMod 6}
    (h : z + Eisenstein.rot i + Eisenstein.rot k = z + Eisenstein.rot j) :
    j = i + 1 ∨ i = j + 1 := by
  have key : ∀ i j k : ZMod 6, Eisenstein.rot i + Eisenstein.rot k = Eisenstein.rot j →
      j = i + 1 ∨ i = j + 1 := by decide
  exact key i j k (add_left_cancel (a := z) (by rw [← add_assoc]; exact h))
lemma small_ne_zero {m : ℕ} [NeZero m] (W : Walls m) {n : ℕ} (h0 : 0 < n) (h9 : n < 9) :
    (n : ZMod m) ≠ 0 := by
  intro h
  have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff n m).mp h)
  have := W.hm
  omega
lemma ext_between {m : ℕ} [NeZero m] (W : Walls m) {z : Eisenstein} {k : ZMod 6}
    (hk : (z, k) ∉ W.patchDarts) {i j : ZMod m} (hi : (W.p i).1 = z)
    (hj : (W.p j).1 = z + Eisenstein.rot k) : j + 1 = i := by
  obtain ⟨a, a', b, b', c, c', hQ⟩ := W.patch_hex
  have mem : ∀ l, InHex a a' b b' c c' (W.p l).1 := fun l =>
    ((hQ _ _).mp (W.p_mem_patch l)).1
  have h0 := (hQ _ _).mp (W.p_mem_patch 0)
  have hn := hex_nondeg h0.1 h0.2.1 h0.2.2
  have hz : InHex a a' b b' c c' z := hi ▸ mem i
  have hw : InHex a a' b b' c c' (z + Eisenstein.rot k) := hj ▸ mem j
  have h5 : InHex a a' b b' c c' (z + Eisenstein.rot (k + 5)) := by
    rcases hex_side hn hz hw with h | h
    · exact absurd ((hQ _ _).mpr ⟨hz, hw, h⟩) hk
    · exact h
  have hrev : stdRev (z, k) ∈ W.patchDarts := by
    change (z + Eisenstein.rot k, k + 3) ∈ W.patchDarts
    have s0 : ∀ k : ZMod 6, Eisenstein.rot k + Eisenstein.rot (k + 3) = 0 := by decide
    have s1 : ∀ k : ZMod 6,
        Eisenstein.rot k + Eisenstein.rot (k + 3 + 1) = Eisenstein.rot (k + 5) := by decide
    refine (hQ _ _).mpr ⟨hw, ?_, ?_⟩
    · rwa [add_assoc, s0, add_zero]
    · rwa [add_assoc, s1]
  have hrr : stdRev (stdRev (z, k)) = (z, k) := stdLattice.rev_rev _
  obtain ⟨l, hl⟩ := W.p_surj _ hrev (by rw [hrr]; exact hk)
  have h1 : (W.p l).1 = z + Eisenstein.rot k := by rw [hl]; rfl
  have h2 : (W.p (l + 1)).1 = z := by
    rw [W.p_next, hl]
    exact congrArg Prod.fst hrr
  obtain rfl : l = j := W.p_tail_inj (h1.trans hj.symm)
  exact W.p_tail_inj (h2.trans hi.symm)
lemma bdy_of_mixed {m : ℕ} [NeZero m] (W : Walls m) {z : Eisenstein} {k l : ZMod 6}
    (hk : (z, k) ∉ W.patchDarts) (hl : (z, l) ∈ W.patchDarts) : ∃ i, (W.p i).1 = z := by
  obtain ⟨i, h1, h2⟩ := last_out (Q := fun k => (z, k) ∈ W.patchDarts) hk hl
  have h3 : stdFnext.symm (z, i) ∉ W.patchDarts := fun h => h1 (by
    have := W.patch_fnext _ h; rwa [Equiv.apply_symm_apply] at this)
  have h4 : stdRev (stdFnext.symm (z, i)) = (z, i + 1) := stdVrot_eq (z, i)
  have h5 : stdRev (z, i + 1) = stdFnext.symm (z, i) := by
    rw [← h4]; exact stdLattice.rev_rev _
  obtain ⟨j, hj⟩ := W.p_surj _ h2 (by rw [h5]; exact h3)
  exact ⟨j, by rw [hj]⟩
section Disk
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W)
def Arc (a b : Fin W.n) : Prop := ∃ d : FaceDart T.F, dartTail d = a ∧ dartHead d = b
def Edg (a b : Fin W.n) : Prop := Arc W T a b ∨ Arc W T b a
lemma tail_next (d : FaceDart T.F) : dartTail (dartFnext T.F d) = dartHead d := by
  rcases d with ⟨t, i⟩; fin_cases i <;> rfl
lemma head_next (d : FaceDart T.F) : dartHead (dartFnext T.F d) = dartOpp d := by
  rcases d with ⟨t, i⟩; fin_cases i <;> rfl
lemma opp_next (d : FaceDart T.F) : dartOpp (dartFnext T.F d) = dartTail d := by
  rcases d with ⟨t, i⟩; fin_cases i <;> rfl
lemma arc_around (d : FaceDart T.F) :
    Arc W T (dartHead d) (dartOpp d) ∧ Arc W T (dartOpp d) (dartTail d) :=
  ⟨⟨dartFnext T.F d, tail_next W T d, head_next W T d⟩,
    ⟨dartFnext T.F (dartFnext T.F d),
      (tail_next W T _).trans (head_next W T d),
      (head_next W T _).trans (opp_next W T d)⟩⟩
lemma face_ne (d : FaceDart T.F) :
    dartTail d ≠ dartHead d ∧ dartHead d ≠ dartOpp d ∧ dartTail d ≠ dartOpp d :=
  tri_distinct_of_det2_pos (fan_orient T.hV d)
lemma face_metric (d : FaceDart T.F) :
    tailAngle W.q d < 120 ∧ dist (W.q (dartTail d)) (W.q (dartHead d)) < 2 := by
  obtain ⟨h1, h2, h3⟩ := face_ne W T d
  have hR : circumradiusSq (W.q (dartTail d)) (W.q (dartHead d)) (W.q (dartOpp d)) < 1 := by
    rw [dart_circumradiusSq_eq d]
    exact (seamOf W T 0 0).toDelaunaySeamData.hR d.1.1 d.1.2
  set V := validTriOfCoords_of_dist (W.q (dartTail d)) (W.q (dartHead d)) (W.q (dartOpp d))
    (fan_orient T.hV d).ne' (W.hq_sep _ _ h2) (W.hq_sep _ _ h3) (W.hq_sep _ _ h1) hR with hV
  refine ⟨V.α_lt_120, ?_⟩
  have hz : normSq2 (W.q (dartTail d) - W.q (dartHead d)) < 4 := V.z_lt_four
  rw [normSq2_sub_eq_dist_sq] at hz
  nlinarith [dist_nonneg (x := W.q (dartTail d)) (y := W.q (dartHead d))]
lemma edg_metric {a b : Fin W.n} (h : Edg W T a b) :
    1 ≤ dist (W.q a) (W.q b) ∧ dist (W.q a) (W.q b) < 2 := by
  rcases h with ⟨d, rfl, rfl⟩ | ⟨d, rfl, rfl⟩
  · exact ⟨W.hq_sep _ _ (face_ne W T d).1, (face_metric W T d).2⟩
  · rw [dist_comm]
    exact ⟨W.hq_sep _ _ (face_ne W T d).1, (face_metric W T d).2⟩
private lemma q_injective (W : Walls m) : Function.Injective W.q := by
  intro a b h
  by_contra hne
  have := W.hq_sep a b hne
  rw [h, dist_self] at this
  linarith
lemma closed_corner (d : FaceDart T.F) {v : Fin W.n}
    (h1 : 0 ≤ det2 (W.q (dartHead d) - W.q (dartTail d)) (W.q v - W.q (dartTail d)))
    (h2 : 0 ≤ det2 (W.q (dartOpp d) - W.q (dartHead d)) (W.q v - W.q (dartHead d)))
    (h3 : 0 ≤ det2 (W.q (dartTail d) - W.q (dartOpp d)) (W.q v - W.q (dartOpp d))) :
    v = dartTail d ∨ v = dartHead d ∨ v = dartOpp d := by
  have hmem : W.q v ∈ closedTri W.q d.1.1 := by
    rcases d with ⟨t, i⟩
    fin_cases i
    · exact ⟨h1, h2, h3⟩
    · exact ⟨h3, h1, h2⟩
    · exact ⟨h2, h3, h1⟩
  have hc := mem_closedTri_vertex (q_injective W) (T.hV.orient _ d.1.2)
    (T.hempty _ d.1.2) hmem
  rcases d with ⟨t, i⟩
  fin_cases i
  · exact hc
  · rcases hc with h | h | h
    exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]
  · rcases hc with h | h | h
    exacts [Or.inr (Or.inl h), Or.inr (Or.inr h), Or.inl h]
lemma vertex_on_side {a b v : Fin W.n} (h : Edg W T a b) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hv : W.q v = (1 - s) • W.q a + s • W.q b) : v = a ∨ v = b := by
  have key : ∀ (d : FaceDart T.F) (s : ℝ), 0 ≤ s → s ≤ 1 →
      W.q v = (1 - s) • W.q (dartTail d) + s • W.q (dartHead d) →
      v = dartTail d ∨ v = dartHead d := by
    intro d s hs0 hs1 hv
    have hD := fan_orient T.hV d
    set A := W.q (dartTail d) with hA
    set B := W.q (dartHead d) with hB
    set C := W.q (dartOpp d) with hC
    have e1 : det2 (B - A) (W.q v - A) = 0 := by
      rw [hv]
      simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e2 : det2 (C - B) (W.q v - B) = (1 - s) * det2 (B - A) (C - A) := by
      rw [hv]
      simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e3 : det2 (A - C) (W.q v - C) = s * det2 (B - A) (C - A) := by
      rw [hv]
      simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have p2 : 0 ≤ det2 (C - B) (W.q v - B) := e2 ▸ mul_nonneg (by linarith) hD.le
    have p3 : 0 ≤ det2 (A - C) (W.q v - C) := e3 ▸ mul_nonneg hs0 hD.le
    rcases closed_corner W T d e1.ge p2 p3 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h, ← hC] at e1
      exact absurd e1 hD.ne'
  rcases h with ⟨d, rfl, rfl⟩ | ⟨d, rfl, rfl⟩
  · exact key d s hs0 hs1 hv
  · exact (key d (1 - s) (by linarith) (by linarith)
      (by rw [hv, sub_sub_cancel, add_comm])).symm
lemma edg_no_cross {a b x y : Fin W.n} (hab : Edg W T a b) (hxy : Edg W T x y)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) {s r : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hz : (1 - s) • W.q a + s • W.q b = (1 - r) • W.q x + r • W.q y)
    (hD : det2 (W.q b - W.q a) (W.q y - W.q x) ≠ 0) : False := by
  have hs0' : 0 < s := by
    refine lt_of_le_of_ne hs0 fun h => ?_
    rw [← h] at hz
    rcases vertex_on_side W T hxy hr0.le hr1.le (v := a) (by simpa using hz) with h | h
    exacts [hax h, hay h]
  have hs1' : s < 1 := by
    refine lt_of_le_of_ne hs1 fun h => ?_
    rw [h] at hz
    rcases vertex_on_side W T hxy hr0.le hr1.le (v := b) (by simpa using hz) with h | h
    exacts [hbx h, hby h]
  have key : ∀ (d e : FaceDart T.F) (s r : ℝ), 0 < s → s < 1 → 0 < r → r < 1 →
      (1 - s) • W.q (dartTail d) + s • W.q (dartHead d) =
        (1 - r) • W.q (dartTail e) + r • W.q (dartHead e) →
      det2 (W.q (dartHead d) - W.q (dartTail d)) (W.q (dartHead e) - W.q (dartTail e)) ≠ 0 →
      False := fun d e s r a b c f g h =>
    no_cross T.hV d.1.2 e.1.2 (dartEdge_mem_triEdges d) (dartEdge_mem_triEdges e) a b c f g h
  have flip : ∀ (t : ℝ) (u v : P2), (1 - t) • u + t • v = (1 - (1 - t)) • v + (1 - t) • u := by
    intro t u v
    rw [sub_sub_cancel, add_comm]
  have neg1 : ∀ u v w z : P2, det2 (u - v) (w - z) = -det2 (v - u) (w - z) := by
    intro u v w z; simp only [det2, PiLp.sub_apply]; ring
  have neg2 : ∀ u v w z : P2, det2 (w - z) (u - v) = -det2 (w - z) (v - u) := by
    intro u v w z; simp only [det2, PiLp.sub_apply]; ring
  rcases hab with ⟨d, rfl, rfl⟩ | ⟨d, rfl, rfl⟩ <;>
    rcases hxy with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · exact key d e s r hs0' hs1' hr0 hr1 hz hD
  · refine key d e s (1 - r) hs0' hs1' (by linarith) (by linarith) (hz.trans (flip _ _ _)) ?_
    rw [neg2]; exact neg_ne_zero.mpr hD
  · refine key d e (1 - s) r (by linarith) (by linarith) hr0 hr1
      ((flip _ _ _).symm.trans hz) ?_
    rw [neg1]; exact neg_ne_zero.mpr hD
  · refine key d e (1 - s) (1 - r) (by linarith) (by linarith) (by linarith) (by linarith)
      (((flip _ _ _).symm.trans hz).trans (flip _ _ _)) ?_
    rw [neg1, neg2, neg_neg]; exact hD
structure Frame (a b c : Fin W.n) : Prop where
  pos : 0 < det2 (W.q b - W.q a) (W.q c - W.q a)
  ab : Edg W T a b
  bc : Edg W T b c
  ca : Edg W T c a
def In3 (a b c v : Fin W.n) : Prop :=
  0 ≤ det2 (W.q b - W.q a) (W.q v - W.q a) ∧ 0 ≤ det2 (W.q c - W.q b) (W.q v - W.q b) ∧
    0 ≤ det2 (W.q a - W.q c) (W.q v - W.q c)
variable {W T}
lemma Frame.rot {a b c : Fin W.n} (h : Frame W T a b c) : Frame W T b c a :=
  ⟨by rw [det2_cycle]; exact h.pos, h.bc, h.ca, h.ab⟩
omit T in
lemma In3.rot {a b c v : Fin W.n} (h : In3 W a b c v) : In3 W b c a v := ⟨h.2.1, h.2.2, h.1⟩
lemma Frame.ne {a b c : Fin W.n} (h : Frame W T a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  tri_distinct_of_det2_pos h.pos
lemma bary3 (A B C p : P2) : det2 (C - B) (p - B) • A + det2 (A - C) (p - C) • B +
    det2 (B - A) (p - A) • C = det2 (B - A) (C - A) • p := by
  apply p2_ext <;>
    simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
lemma sum3 (A B C p : P2) : det2 (C - B) (p - B) + det2 (A - C) (p - C) +
    det2 (B - A) (p - A) = det2 (B - A) (C - A) := by
  simp only [det2, PiLp.sub_apply]; ring
lemma Frame.strict {a b c v : Fin W.n} (h : Frame W T a b c) (hv : In3 W a b c v)
    (hva : v ≠ a) (hvb : v ≠ b) : 0 < det2 (W.q b - W.q a) (W.q v - W.q a) := by
  refine lt_of_le_of_ne hv.1 fun h0 => ?_
  have hD := h.pos
  have e := bary3 (W.q a) (W.q b) (W.q c) (W.q v)
  have s := sum3 (W.q a) (W.q b) (W.q c) (W.q v)
  rw [← h0, zero_smul, add_zero] at e
  rw [← h0, add_zero] at s
  set D := det2 (W.q b - W.q a) (W.q c - W.q a)
  set α := det2 (W.q c - W.q b) (W.q v - W.q b)
  set β := det2 (W.q a - W.q c) (W.q v - W.q c)
  have hβ : 0 ≤ β := hv.2.2
  have hα : 0 ≤ α := hv.2.1
  have hq : W.q v = (1 - β / D) • W.q a + (β / D) • W.q b := by
    have h1 : 1 - β / D = α / D := by rw [← s]; field_simp [show α + β ≠ 0 by linarith]; ring
    rw [h1, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, e,
      inv_smul_smul₀ hD.ne']
  rcases vertex_on_side W T h.ab (div_nonneg hβ hD.le)
    ((div_le_one hD).mpr (by linarith)) hq with h | h
  exacts [hva h, hvb h]
lemma Frame.third {a b c : Fin W.n} (h : Frame W T a b c) (d : FaceDart T.F)
    (hda : dartTail d = a) (hdb : dartHead d = b) (hrc : dartOpp d ≠ c) :
    In3 W a b c (dartOpp d) := by
  have hD := h.pos
  obtain ⟨hab, hbc, hac⟩ := h.ne
  have hpos := fan_orient T.hV d
  have hne := face_ne W T d
  have harc := arc_around W T d
  rw [hda, hdb] at hpos hne harc
  have hbr : Edg W T b (dartOpp d) := Or.inl harc.1
  have hra' : Edg W T (dartOpp d) a := Or.inl harc.2
  have hcorner : 0 ≤ det2 (W.q (dartOpp d) - W.q b) (W.q c - W.q b) →
      0 ≤ det2 (W.q a - W.q (dartOpp d)) (W.q c - W.q (dartOpp d)) → False := by
    intro h2 h3
    have h1 : 0 ≤ det2 (W.q b - W.q a) (W.q c - W.q a) := hD.le
    rw [← hda, ← hdb] at h1
    rw [← hdb] at h2
    rw [← hda] at h3
    rcases closed_corner W T d h1 h2 h3 with h | h | h
    exacts [hac (hda.symm.trans h.symm), hbc (hdb.symm.trans h.symm), hrc h.symm]
  have hrb : dartOpp d ≠ b := hne.2.1.symm
  have hra : dartOpp d ≠ a := hne.2.2.symm
  generalize dartOpp d = r at hrc hrb hra hpos hbr hra' hcorner ⊢
  have e := bary3 (W.q a) (W.q b) (W.q c) (W.q r)
  have s := sum3 (W.q a) (W.q b) (W.q c) (W.q r)
  set D := det2 (W.q b - W.q a) (W.q c - W.q a) with hDdef
  set α := det2 (W.q c - W.q b) (W.q r - W.q b) with hα
  set β := det2 (W.q a - W.q c) (W.q r - W.q c) with hβ
  set γ := det2 (W.q b - W.q a) (W.q r - W.q a) with hγ
  have hR : W.q r = (α / D) • W.q a + (β / D) • W.q b + (γ / D) • W.q c := by
    rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul,
      ← smul_add, ← smul_add, e, inv_smul_smul₀ hD.ne']
  refine ⟨hpos.le, ?_⟩
  change 0 ≤ α ∧ 0 ≤ β
  by_contra hcon
  rcases lt_or_ge α 0 with ha | ha <;> rcases lt_or_ge β 0 with hb | hb
  · refine hcorner ?_ ?_
    · have h1 : det2 (W.q r - W.q b) (W.q c - W.q b) = -α := by
        rw [hα]; simp only [det2, PiLp.sub_apply]; ring
      linarith
    · have h1 : det2 (W.q a - W.q r) (W.q c - W.q r) = -β := by
        rw [hβ]; simp only [det2, PiLp.sub_apply]; ring
      linarith
  · rcases eq_or_lt_of_le hb with hb0 | hb0
    · have hγD : D < γ := by linarith
      have hγ0 : 0 < γ := by linarith
      have hc : W.q c = (1 - D / γ) • W.q a + (D / γ) • W.q r := by
        have h1 : 1 - D / γ = -α / γ := by
          have : α = D - γ := by linarith
          rw [this]; field_simp; ring
        rw [h1, hR, ← hb0]
        match_scalars <;> field_simp <;> ring
      have har : Edg W T a r := Or.symm hra'
      rcases vertex_on_side W T har (div_nonneg hD.le hγ0.le)
        ((div_le_one hγ0).mpr hγD.le) hc with h1 | h1
      exacts [hac h1.symm, hrc h1.symm]
    · have hs : 0 < D - α := by linarith
      have hz : (1 - γ / (D - α)) • W.q b + (γ / (D - α)) • W.q c =
          (1 - D / (D - α)) • W.q a + (D / (D - α)) • W.q r := by
        have h1 : D - α = β + γ := by linarith
        have h2 : β + γ ≠ 0 := by linarith
        have h3 : α = D - β - γ := by linarith
        rw [hR, h1, h3]
        match_scalars <;> field_simp <;> ring
      refine edg_no_cross W T h.bc (Or.symm hra') hab.symm hrb.symm hac.symm hrc.symm
        (div_nonneg hpos.le hs.le) ((div_le_one hs).mpr (by linarith)) (div_pos hD hs)
        ((div_lt_one hs).mpr (by linarith)) hz ?_
      have h1 : det2 (W.q c - W.q b) (W.q r - W.q a) = α - D := by
        rw [hα, hDdef]; simp only [det2, PiLp.sub_apply]; ring
      rw [h1]; exact (by linarith : α - D < 0).ne
  · rcases eq_or_lt_of_le ha with ha0 | ha0
    · have hγD : D < γ := by linarith
      have hγ0 : 0 < γ := by linarith
      have hc : W.q c = (1 - D / γ) • W.q b + (D / γ) • W.q r := by
        have h1 : 1 - D / γ = -β / γ := by
          have : β = D - γ := by linarith
          rw [this]; field_simp; ring
        rw [h1, hR, ← ha0]
        match_scalars <;> field_simp <;> ring
      rcases vertex_on_side W T hbr (div_nonneg hD.le hγ0.le)
        ((div_le_one hγ0).mpr hγD.le) hc with h1 | h1
      exacts [hbc h1.symm, hrc h1.symm]
    · have hs : 0 < D - β := by linarith
      have hz : (1 - α / (D - β)) • W.q c + (α / (D - β)) • W.q a =
          (1 - D / (D - β)) • W.q b + (D / (D - β)) • W.q r := by
        have h1 : D - β = α + γ := by linarith
        have h2 : α + γ ≠ 0 := by linarith
        have h3 : β = D - α - γ := by linarith
        rw [hR, h1, h3]
        match_scalars <;> field_simp <;> ring
      refine edg_no_cross W T h.ca hbr hbc.symm hrc.symm hab hra.symm
        (div_nonneg ha hs.le) ((div_le_one hs).mpr (by linarith)) (div_pos hD hs)
        ((div_lt_one hs).mpr (by linarith)) hz ?_
      have h1 : det2 (W.q a - W.q c) (W.q r - W.q b) = β - D := by
        rw [hβ, hDdef]; simp only [det2, PiLp.sub_apply]; ring
      rw [h1]; exact (by linarith : β - D < 0).ne
  · exact hcon ⟨ha, hb⟩
lemma Frame.no_exit {a b c x y : Fin W.n} (h : Frame W T a b c) (hxy : Edg W T x y)
    (hx : 0 < det2 (W.q b - W.q a) (W.q x - W.q a))
    (hy : det2 (W.q b - W.q a) (W.q y - W.q a) < 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {z : P2}
    (hz : z = (1 - t) • W.q x + t • W.q y) (h1 : 0 ≤ det2 (W.q c - W.q b) (z - W.q b))
    (h2 : 0 ≤ det2 (W.q a - W.q c) (z - W.q c)) (h3 : det2 (W.q b - W.q a) (z - W.q a) = 0) :
    False := by
  have hD := h.pos
  have e := bary3 (W.q a) (W.q b) (W.q c) z
  have s := sum3 (W.q a) (W.q b) (W.q c) z
  rw [h3, zero_smul, add_zero] at e
  rw [h3, add_zero] at s
  set D := det2 (W.q b - W.q a) (W.q c - W.q a)
  set α := det2 (W.q c - W.q b) (z - W.q b)
  set β := det2 (W.q a - W.q c) (z - W.q c)
  have hq : (1 - β / D) • W.q a + (β / D) • W.q b = (1 - t) • W.q x + t • W.q y := by
    have h4 : 1 - β / D = α / D := by rw [← s]; field_simp [show α + β ≠ 0 by linarith]; ring
    rw [h4, ← hz, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, e,
      inv_smul_smul₀ hD.ne']
  have hax : a ≠ x := by rintro rfl; simp [det2] at hx
  have hay : a ≠ y := by rintro rfl; simp [det2] at hy
  have hbx : b ≠ x := by
    rintro rfl; simp only [det2, PiLp.sub_apply] at hx; nlinarith
  have hby : b ≠ y := by
    rintro rfl; simp only [det2, PiLp.sub_apply] at hy; nlinarith
  refine edg_no_cross W T h.ab hxy hax hay hbx hby (div_nonneg h2 hD.le)
    ((div_le_one hD).mpr (by linarith)) ht0 ht1 hq ?_
  have h5 : det2 (W.q b - W.q a) (W.q y - W.q x) = det2 (W.q b - W.q a) (W.q y - W.q a) -
      det2 (W.q b - W.q a) (W.q x - W.q a) := by
    simp only [det2, PiLp.sub_apply]; ring
  rw [h5]
  exact (by linarith : _ - _ < (0 : ℝ)).ne
lemma side_comb (u a x y : P2) (t : ℝ) :
    det2 u ((1 - t) • x + t • y - a) = (1 - t) * det2 u (x - a) + t * det2 u (y - a) := by
  simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
lemma Frame.neighbour {a b c x y : Fin W.n} (h : Frame W T a b c) (hxy : Edg W T x y)
    (h1 : 0 < det2 (W.q b - W.q a) (W.q x - W.q a))
    (h2 : 0 < det2 (W.q c - W.q b) (W.q x - W.q b))
    (h3 : 0 < det2 (W.q a - W.q c) (W.q x - W.q c)) : In3 W a b c y := by
  by_contra hcon
  let μ : Fin 3 → ℝ := ![det2 (W.q b - W.q a) (W.q x - W.q a),
    det2 (W.q c - W.q b) (W.q x - W.q b), det2 (W.q a - W.q c) (W.q x - W.q c)]
  let ν : Fin 3 → ℝ := ![det2 (W.q b - W.q a) (W.q y - W.q a),
    det2 (W.q c - W.q b) (W.q y - W.q b), det2 (W.q a - W.q c) (W.q y - W.q c)]
  have hμ : ∀ i, 0 < μ i := by
    intro i; fin_cases i
    exacts [h1, h2, h3]
  have hne : (Finset.univ.filter fun i => ν i < 0).Nonempty := by
    rw [Finset.filter_nonempty_iff]
    by_contra hn
    push Not at hn
    exact hcon ⟨hn 0 (Finset.mem_univ _), hn 1 (Finset.mem_univ _), hn 2 (Finset.mem_univ _)⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ (fun i => μ i / (μ i - ν i)) hne
  have hνi : ν i < 0 := (Finset.mem_filter.mp hi).2
  set t := μ i / (μ i - ν i) with ht
  have hden : 0 < μ i - ν i := by linarith [hμ i]
  have ht0 : 0 < t := div_pos (hμ i) hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
  have hzero : (1 - t) * μ i + t * ν i = 0 := by
    rw [ht]; field_simp [hden.ne']; ring
  have hnn : ∀ j, 0 ≤ (1 - t) * μ j + t * ν j := by
    intro j
    rcases le_or_gt 0 (ν j) with hj | hj
    · exact add_nonneg (mul_nonneg (by linarith) (hμ j).le) (mul_nonneg ht0.le hj)
    · have hd : 0 < μ j - ν j := by linarith [hμ j]
      have := (le_div_iff₀ hd).mp (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
      linarith
  have c0 := side_comb (W.q b - W.q a) (W.q a) (W.q x) (W.q y) t
  have c1 := side_comb (W.q c - W.q b) (W.q b) (W.q x) (W.q y) t
  have c2 := side_comb (W.q a - W.q c) (W.q c) (W.q x) (W.q y) t
  have n0 := c0.symm ▸ hnn 0
  have n1 := c1.symm ▸ hnn 1
  have n2 := c2.symm ▸ hnn 2
  fin_cases i
  · exact h.no_exit hxy h1 hνi ht0 ht1 rfl n1 n2 (c0.trans hzero)
  · exact h.rot.no_exit hxy h2 hνi ht0 ht1 rfl n2 n0 (c1.trans hzero)
  · exact h.rot.rot.no_exit hxy h3 hνi ht0 ht1 rfl n0 n1 (c2.trans hzero)
lemma Frame.unique {a b c x y : Fin W.n} (h : Frame W T a b c) (hx : In3 W a b c x)
    (hy : In3 W a b c y) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hya : y ≠ a) (hyb : y ≠ b)
    (hyc : y ≠ c) : x = y := by
  by_contra hne
  have hlt := triangle_diam_lt_two_at_most_one_interior (A := W.q a) (B := W.q b) (C := W.q c)
    (P := W.q x) (Q := W.q y) (edg_metric W T h.ab).2 (edg_metric W T h.bc).2
    (edg_metric W T h.ca).2 (W.hq_sep _ _ hxa) (W.hq_sep _ _ hxb) (W.hq_sep _ _ hxc)
    (W.hq_sep _ _ hya) (W.hq_sep _ _ hyb) (W.hq_sep _ _ hyc)
    (closedTri_bary h.pos hx.1 hx.2.1 hx.2.2)
    (closedTri_bary h.pos hy.1 hy.2.1 hy.2.2)
  linarith [W.hq_sep _ _ hne]
lemma link_of_not_arc {a b : Fin W.n} (h : Edg W T a b) (hn : ¬ Arc W T a b) :
    ∃ k, W.c k = b ∧ W.c (k + 1) = a := by
  rcases h with h | ⟨d, h1, h2⟩
  · exact absurd h hn
  by_cases hB : dartEdge d ∈ W.B
  · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hB
    exact ⟨k, (congrArg Prod.fst hk).trans h1, (congrArg Prod.snd hk).trans h2⟩
  · obtain ⟨d', hd'⟩ := exists_twin W T hB
    exact absurd ⟨d', (congrArg Prod.fst hd').trans h2, (congrArg Prod.snd hd').trans h1⟩ hn
lemma not_arc_link (k : ZMod m) : ¬ Arc W T (W.c (k + 1)) (W.c k) := by
  rintro ⟨d, h1, h2⟩
  refine notMem_B_of_twin W T (d := linkDart W T k) (d' := d) ?_ ?_
  · rw [dartEdge_linkDart]
    exact Prod.ext h1 h2
  · rw [dartEdge_linkDart]
    exact W.link_mem k
lemma four_le_faceDeg {v : Fin W.n} (hv : ∀ i, W.c i ≠ v) : 4 ≤ faceDeg W T v := by
  have hB : ∀ e ∈ W.B, e.1 ≠ v ∧ e.2 ≠ v := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    exact ⟨hv i, hv (i + 1)⟩
  obtain ⟨d, hd⟩ := T.hused v
  have h360 := (interiorFan W.n W.q W.B T.F T.hV v hB).2 ⟨d, hd⟩
  by_contra hcon
  have hcard : (Finset.univ.filter fun d : FaceDart T.F => dartTail d = v).card ≤ 3 := by
    unfold faceDeg at hcon; omega
  have hlt := Finset.sum_lt_sum_of_nonempty
    (s := Finset.univ.filter fun d : FaceDart T.F => dartTail d = v)
    (f := tailAngle W.q) (g := fun _ => (120 : ℝ))
    ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩ fun e _ => (face_metric W T e).1
  rw [h360, Finset.sum_const, nsmul_eq_mul] at hlt
  have : ((Finset.univ.filter fun d : FaceDart T.F => dartTail d = v).card : ℝ) ≤ 3 := by
    exact_mod_cast hcard
  linarith
lemma Frame.face {a b c : Fin W.n} (h : Frame W T a b c) :
    ∃ d : FaceDart T.F, dartTail d = a ∧ dartHead d = b ∧ dartOpp d = c := by
  by_contra hno
  obtain ⟨hab, hbc, hac⟩ := h.ne
  have inner : ∀ {p q o : Fin W.n}, Frame W T p q o →
      (∀ d : FaceDart T.F, dartTail d = p → dartHead d = q → dartOpp d ≠ o) → Arc W T p q →
      ∃ x, In3 W p q o x ∧ x ≠ p ∧ x ≠ q ∧ x ≠ o ∧ Arc W T q x ∧ Arc W T x p := by
    rintro p q o hf hn ⟨d, h1, h2⟩
    have hne := face_ne W T d
    have harc := arc_around W T d
    rw [h1, h2] at hne harc
    exact ⟨dartOpp d, hf.third d h1 h2 (hn d h1 h2), hne.2.2.symm, hne.2.1.symm, hn d h1 h2,
      harc⟩
  have n1 : ∀ d : FaceDart T.F, dartTail d = a → dartHead d = b → dartOpp d ≠ c :=
    fun d h1 h2 h3 => hno ⟨d, h1, h2, h3⟩
  have n2 : ∀ d : FaceDart T.F, dartTail d = b → dartHead d = c → dartOpp d ≠ a := by
    intro d h1 h2 h3
    refine n1 (dartFnext T.F (dartFnext T.F d)) ?_ ?_ ?_
    · rw [tail_next, head_next, h3]
    · rw [head_next, opp_next, h1]
    · rw [opp_next, tail_next, h2]
  have n3 : ∀ d : FaceDart T.F, dartTail d = c → dartHead d = a → dartOpp d ≠ b := by
    intro d h1 h2 h3
    refine n1 (dartFnext T.F d) ?_ ?_ ?_
    · rw [tail_next, h2]
    · rw [head_next, h3]
    · rw [opp_next, h1]
  have h3m : ((3 : ℕ) : ZMod m) ≠ 0 := small_ne_zero W (by norm_num) (by norm_num)
  have h2m : ((2 : ℕ) : ZMod m) ≠ 0 := small_ne_zero W (by norm_num) (by norm_num)
  have h4m : ((4 : ℕ) : ZMod m) ≠ 0 := small_ne_zero W (by norm_num) (by norm_num)
  have cyc3 : ∀ {p q o : Fin W.n}, (∃ k, W.c k = q ∧ W.c (k + 1) = p) →
      (∃ k, W.c k = o ∧ W.c (k + 1) = q) → (∃ k, W.c k = p ∧ W.c (k + 1) = o) → False := by
    rintro p q o ⟨i, i1, i2⟩ ⟨j, j1, j2⟩ ⟨l, l1, l2⟩
    have e1 : j + 1 = i := W.c_inj (j2.trans i1.symm)
    have e2 : l + 1 = j := W.c_inj (l2.trans j1.symm)
    have e3 : i + 1 = l := W.c_inj (i2.trans l1.symm)
    apply h3m
    push_cast
    linear_combination e1 + e2 + e3
  have hx : ∃ x, In3 W a b c x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    by_cases a1 : Arc W T a b
    · obtain ⟨x, hx, x1, x2, x3, -⟩ := inner h n1 a1
      exact ⟨x, hx, x1, x2, x3⟩
    by_cases a2 : Arc W T b c
    · obtain ⟨x, hx, x1, x2, x3, -⟩ := inner h.rot n2 a2
      exact ⟨x, hx.rot.rot, x3, x1, x2⟩
    by_cases a3 : Arc W T c a
    · obtain ⟨x, hx, x1, x2, x3, -⟩ := inner h.rot.rot n3 a3
      exact ⟨x, hx.rot, x2, x3, x1⟩
    exact (cyc3 (link_of_not_arc h.ab a1) (link_of_not_arc h.bc a2)
      (link_of_not_arc h.ca a3)).elim
  obtain ⟨x, hx, xa, xb, xc⟩ := hx
  have p1 := h.strict hx xa xb
  have p2 := h.rot.strict hx.rot xb xc
  have p3 := h.rot.rot.strict hx.rot.rot xc xa
  have nb : ∀ y, Edg W T x y → y = a ∨ y = b ∨ y = c := by
    intro y hy
    by_contra hcon
    push Not at hcon
    have hxy : x ≠ y := by
      rintro rfl
      have := (edg_metric W T hy).1
      rw [dist_self] at this
      linarith
    exact hxy (h.unique hx (h.neighbour hy p1 p2 p3) xa xb xc hcon.1 hcon.2.1 hcon.2.2)
  by_cases hxB : ∃ j, W.c j = x
  swap
  · have h4 := four_le_faceDeg (W := W) (T := T) (v := x) (fun i hi => hxB ⟨i, hi⟩)
    have h3 : faceDeg W T x ≤ ({a, b, c} : Finset (Fin W.n)).card := by
      unfold faceDeg
      refine Finset.card_le_card_of_injOn dartHead (fun d hd => ?_) (fun d hd e he hde => ?_)
      · have hd' : dartTail d = x := (Finset.mem_filter.mp hd).2
        have := nb (dartHead d) (Or.inl ⟨d, hd', rfl⟩)
        simpa using this
      · have hd' : dartTail d = x := (Finset.mem_filter.mp hd).2
        have he' : dartTail e = x := (Finset.mem_filter.mp he).2
        exact dartEdge_injective T.hV (Prod.ext (hd'.trans he'.symm) hde)
    have := h3.trans Finset.card_le_three
    omega
  obtain ⟨j, rfl⟩ := hxB
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (sub_add_cancel j 1).symm⟩
  have mv := nb (W.c (k + 1 + 1))
    (Or.inl ⟨linkDart W T _, dartTail_linkDart W T _, dartHead_linkDart W T _⟩)
  have mu := nb (W.c k)
    (Or.inr ⟨linkDart W T _, dartTail_linkDart W T _, dartHead_linkDart W T _⟩)
  have huv : W.c k ≠ W.c (k + 1 + 1) := fun e => by
    apply h2m
    push_cast
    linear_combination -(W.c_inj e)
  have key : ∀ {p q o : Fin W.n}, Frame W T p q o →
      (∀ d : FaceDart T.F, dartTail d = p → dartHead d = q → dartOpp d ≠ o) →
      (∀ y, In3 W p q o y → y ≠ p → y ≠ q → y ≠ o → y = W.c (k + 1)) →
      (p = W.c k ∨ q = W.c (k + 1 + 1)) → ∃ i, W.c i = q ∧ W.c (i + 1) = p := by
    intro p q o hf hn huniq hpq
    refine link_of_not_arc hf.ab fun harc => ?_
    obtain ⟨y, hy, y1, y2, y3, a1, a2⟩ := inner hf hn harc
    obtain rfl := huniq y hy y1 y2 y3
    rcases hpq with rfl | rfl
    · exact not_arc_link k a2
    · exact not_arc_link (k + 1) a1
  have uniq : ∀ y, In3 W a b c y → y ≠ a → y ≠ b → y ≠ c → y = W.c (k + 1) :=
    fun y hy ya yb yc => h.unique hy hx ya yb yc xa xb xc
  have u1 : ∀ y, In3 W a b c y → y ≠ a → y ≠ b → y ≠ c → y = W.c (k + 1) := uniq
  have u2 : ∀ y, In3 W b c a y → y ≠ b → y ≠ c → y ≠ a → y = W.c (k + 1) :=
    fun y hy y1 y2 y3 => uniq y hy.rot.rot y3 y1 y2
  have u3 : ∀ y, In3 W c a b y → y ≠ c → y ≠ a → y ≠ b → y = W.c (k + 1) :=
    fun y hy y1 y2 y3 => uniq y hy.rot y2 y3 y1
  have caseA : ∀ {p q o : Fin W.n}, Frame W T p q o →
      (∀ d : FaceDart T.F, dartTail d = p → dartHead d = q → dartOpp d ≠ o) →
      (∀ y, In3 W p q o y → y ≠ p → y ≠ q → y ≠ o → y = W.c (k + 1)) →
      p = W.c k → q = W.c (k + 1 + 1) → False := by
    intro p q o hf hn hu hp hq
    obtain ⟨i, i1, i2⟩ := key hf hn hu (Or.inl hp)
    have e1 : i = k + 1 + 1 := W.c_inj (i1.trans hq)
    have e2 : i + 1 = k := W.c_inj (i2.trans hp)
    apply h3m
    push_cast
    linear_combination e2 - e1
  have caseB : ∀ {p q o : Fin W.n}, Frame W T p q o →
      (∀ d : FaceDart T.F, dartTail d = q → dartHead d = o → dartOpp d ≠ p) →
      (∀ d : FaceDart T.F, dartTail d = o → dartHead d = p → dartOpp d ≠ q) →
      (∀ y, In3 W q o p y → y ≠ q → y ≠ o → y ≠ p → y = W.c (k + 1)) →
      (∀ y, In3 W o p q y → y ≠ o → y ≠ p → y ≠ q → y = W.c (k + 1)) →
      p = W.c (k + 1 + 1) → q = W.c k → False := by
    intro p q o hf hn1 hn2 hu1 hu2 hp hq
    obtain ⟨i, i1, i2⟩ := key hf.rot hn1 hu1 (Or.inl hq)
    obtain ⟨l, l1, l2⟩ := key hf.rot.rot hn2 hu2 (Or.inr hp)
    have e1 : i + 1 = k := W.c_inj (i2.trans hq)
    have e2 : l = k + 1 + 1 := W.c_inj (l1.trans hp)
    have e3 : l + 1 = i := W.c_inj (l2.trans i1.symm)
    apply h4m
    push_cast
    linear_combination e1 - e2 + e3
  rcases mu with mu | mu | mu <;> rcases mv with mv | mv | mv
  · exact huv (mu.trans mv.symm)
  · exact caseA h n1 u1 mu.symm mv.symm
  · exact caseB h.rot.rot n1 n2 u1 u2 mv.symm mu.symm
  · exact caseB h n2 n3 u2 u3 mv.symm mu.symm
  · exact huv (mu.trans mv.symm)
  · exact caseA h.rot n2 u2 mu.symm mv.symm
  · exact caseA h.rot.rot n3 u3 mu.symm mv.symm
  · exact caseB h.rot n3 n1 u3 u1 mv.symm mu.symm
  · exact huv (mu.trans mv.symm)
lemma det_ne {a b c : Fin W.n} (hab : Edg W T a b) (hbc : Edg W T b c) (hca : Edg W T c a) :
    det2 (W.q b - W.q a) (W.q c - W.q a) ≠ 0 := by
  intro h0
  have m1 := edg_metric W T hab
  have m2 := edg_metric W T hbc
  have m3 := edg_metric W T hca
  set A := W.q a
  set B := W.q b
  set C := W.q c
  set x := dist A B with hx
  set y := dist B C with hy
  set z := dist C A with hz
  have ex : x ^ 2 = normSq2 (B - A) := by rw [hx, dist_comm, normSq2_sub_eq_dist_sq]
  have ez : z ^ 2 = normSq2 (C - A) := by rw [hz, normSq2_sub_eq_dist_sq]
  have ey : y ^ 2 = normSq2 (C - B) := by rw [hy, dist_comm, normSq2_sub_eq_dist_sq]
  have lag : det2 (B - A) (C - A) ^ 2 + ((x ^ 2 + z ^ 2 - y ^ 2) / 2) ^ 2 = x ^ 2 * z ^ 2 := by
    rw [ex, ey, ez]
    simp only [det2, normSq2, PiLp.sub_apply]
    ring
  rw [h0] at lag
  have f : 0 < (x + y + z) * (x + y - z) * (x - y + z) * (-x + y + z) := by
    refine mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_ <;> linarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2]
  nlinarith
end Disk
section Glued
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
def latOf : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV → Option Eisenstein
  | Sum.inl _ => none
  | Sum.inr z => some z.1
lemma embedV_inj {a b : Fin W.n} (h : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV a = (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV b) : a = b := by
  have key : ∀ v : Fin W.n, (∃ i, W.c i = v ∧ (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV v = bdyVtx W T k ℓ i) ∨
      ∃ hv : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).vMap v = none, (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV v = Sum.inl ⟨v, hv⟩ := by
    intro v
    by_cases hv : ∃ i, W.c i = v
    · obtain ⟨i, rfl⟩ := hv
      exact Or.inl ⟨i, rfl, embedV_c W T k ℓ i⟩
    · have h0 : W.vMap v = none := (W.vMap_eq_none_iff v).mpr (not_exists.mp hv)
      exact Or.inr ⟨h0, embedV_int W T k ℓ v h0⟩
  rcases key a with ⟨i, hi, ea⟩ | ⟨ha, ea⟩ <;> rcases key b with ⟨j, hj, eb⟩ | ⟨hb, eb⟩ <;>
    rw [ea, eb] at h
  · rw [← hi, ← hj, bdyVtx_injective W T k ℓ h]
  · exact absurd h Sum.inr_ne_inl
  · exact absurd h Sum.inl_ne_inr
  · exact congrArg Subtype.val (Sum.inl.inj h)
lemma embedV_eq_inr {a : Fin W.n} {z : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).ExtLatV} (h : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV a = Sum.inr z) :
    ∃ i, W.c i = a ∧ (W.p i).1 = z.1 := by
  by_cases ha : ∃ i, W.c i = a
  · obtain ⟨i, rfl⟩ := ha
    rw [embedV_c] at h
    exact ⟨i, rfl, congrArg Subtype.val (Sum.inr.inj h)⟩
  · have h0 : W.vMap a = none := (W.vMap_eq_none_iff a).mpr (not_exists.mp ha)
    exact absurd ((embedV_int W T k ℓ a h0).symm.trans h) Sum.inl_ne_inr
lemma vertex_cases (v : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV) : (∃ a, v = (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV a) ∨
    ∃ z : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).ExtLatV, v = Sum.inr z ∧ ∀ i, (W.p i).1 ≠ z.1 := by
  rcases v with ⟨a, ha⟩ | z
  · exact Or.inl ⟨a, (embedV_int W T k ℓ a ha).symm⟩
  · by_cases hz : ∃ i, (W.p i).1 = z.1
    · obtain ⟨i, hi⟩ := hz
      refine Or.inl ⟨W.c i, ?_⟩
      rw [embedV_c]
      exact congrArg Sum.inr (Subtype.ext hi.symm)
    · exact Or.inr ⟨z, rfl, not_exists.mp hz⟩
variable (h : Rot W T k ℓ)
lemma head_inl (d : FaceDart T.F) :
    (gt W T k ℓ h).head (Sum.inl d) = (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV (dartHead d) := by
  rw [← (gt W T k ℓ h).tail_fnext_eq_head]
  exact congrArg (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV (tail_next W T d)
lemma head_inr (x : { x : Eisenstein × ZMod 6 // x ∉ W.patchDarts }) :
    latOf W T k ℓ ((gt W T k ℓ h).head (Sum.inr x)) =
      some (x.1.1 + Eisenstein.rot x.1.2) := by
  rw [← (gt W T k ℓ h).tail_fnext_eq_head]
  rfl
lemma adj_ne {u v : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV} (hadj : (gt W T k ℓ h).Adj u v) : u ≠ v := by
  obtain ⟨d, h1, h2⟩ := hadj
  rintro rfl
  rcases d with d | x
  · exact (face_ne W T d).1
      (embedV_inj W T k ℓ (h1.trans (h2.symm.trans (head_inl W T k ℓ h d))))
  · have h3 := head_inr W T k ℓ h x
    rw [h2, ← h1] at h3
    exact add_rot_ne _ _ (Option.some.inj h3).symm
lemma edg_of_adj {a b : Fin W.n} (hadj : (gt W T k ℓ h).Adj ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV a) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV b)) :
    Edg W T a b := by
  obtain ⟨d, h1, h2⟩ := hadj
  rcases d with d | x
  · exact Or.inl ⟨d, embedV_inj W T k ℓ h1,
      embedV_inj W T k ℓ ((head_inl W T k ℓ h d).symm.trans h2)⟩
  · have h3 := head_inr W T k ℓ h x
    rw [h2] at h3
    obtain ⟨i, hi, hi'⟩ := embedV_eq_inr W T k ℓ h1.symm
    have h4 : ∃ z : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).ExtLatV, (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV b = Sum.inr z ∧
        z.1 = x.1.1 + Eisenstein.rot x.1.2 := by
      rcases hb : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV b with w | z
      · rw [hb] at h3; cases h3
      · rw [hb] at h3; exact ⟨z, rfl, Option.some.inj h3⟩
    obtain ⟨z, hz, hz'⟩ := h4
    obtain ⟨j, hj, hj'⟩ := embedV_eq_inr W T k ℓ hz
    have e := ext_between W x.2 (i := i) (j := j) hi' (hj'.trans hz')
    subst e
    refine Or.inr ⟨linkDart W T j, ?_, ?_⟩
    · rw [dartTail_linkDart]; exact hj
    · rw [dartHead_linkDart]; exact hi
lemma adj_outer {z : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).ExtLatV} (hz : ∀ i, (W.p i).1 ≠ z.1) {v : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV}
    (hadj : (gt W T k ℓ h).Adj (Sum.inr z) v) :
    ∃ j, (z.1, j) ∉ W.patchDarts ∧ latOf W T k ℓ v = some (z.1 + Eisenstein.rot j) := by
  obtain ⟨d, h1, h2⟩ := hadj
  rcases d with d | ⟨⟨w, j⟩, hx⟩
  · obtain ⟨i, -, hi⟩ := embedV_eq_inr W T k ℓ (a := dartTail d) (z := z) h1
    exact absurd hi (hz i)
  · have e : w = z.1 := congrArg Subtype.val (Sum.inr.inj h1)
    subst e
    refine ⟨j, hx, ?_⟩
    rw [← h2]
    exact head_inr W T k ℓ h _
lemma outer_facial {z : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).ExtLatV} (hz : ∀ i, (W.p i).1 ≠ z.1) {v w : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV}
    (huv : (gt W T k ℓ h).Adj (Sum.inr z) v) (hvw : (gt W T k ℓ h).Adj v w)
    (hwu : (gt W T k ℓ h).Adj w (Sum.inr z)) :
    (gt W T k ℓ h).IsFacialTriple (Sum.inr z) v w ∨
      (gt W T k ℓ h).IsFacialTriple (Sum.inr z) w v := by
  obtain ⟨j1, hj1, hv⟩ := adj_outer W T k ℓ h hz huv
  obtain ⟨j2, hj2, hw⟩ := adj_outer W T k ℓ h hz ((gt W T k ℓ h).adj_symm hwu)
  have hvw_ne := adj_ne W T k ℓ h hvw
  have inr_of : ∀ (y : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV) (t : Eisenstein), latOf W T k ℓ y = some t →
      ∃ s : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).ExtLatV, y = Sum.inr s ∧ s.1 = t := by
    intro y t hy
    rcases y with y | s
    · cases hy
    · exact ⟨s, rfl, Option.some.inj hy⟩
  obtain ⟨s1, rfl, e1⟩ := inr_of v _ hv
  obtain ⟨s2, rfl, e2⟩ := inr_of w _ hw
  have hj : j1 ≠ j2 := by
    rintro rfl
    exact hvw_ne (congrArg Sum.inr (Subtype.ext (e1.trans e2.symm)))
  have consec : j2 = j1 + 1 ∨ j1 = j2 + 1 := by
    by_cases h1 : ∀ i, (W.p i).1 ≠ s1.1
    · obtain ⟨j, -, hj'⟩ := adj_outer W T k ℓ h h1 hvw
      refine rot_consec (z := z.1) (k := j) ?_
      rw [← e1]
      exact (Option.some.inj (hj'.symm.trans hw))
    by_cases h2 : ∀ i, (W.p i).1 ≠ s2.1
    · obtain ⟨j, -, hj'⟩ := adj_outer W T k ℓ h h2 ((gt W T k ℓ h).adj_symm hvw)
      refine (rot_consec (z := z.1) (i := j2) (j := j1) (k := j) ?_).symm
      rw [← e2]
      exact (Option.some.inj (hj'.symm.trans hv))
    push Not at h1 h2
    obtain ⟨i1, hi1⟩ := h1
    obtain ⟨i2, hi2⟩ := h2
    obtain ⟨a, a', b, b', c, c', hQ⟩ := W.patch_hex
    have mem : ∀ l, InHex a a' b b' c c' (W.p l).1 := fun l =>
      ((hQ _ _).mp (W.p_mem_patch l)).1
    have r1 : InHex a a' b b' c c' (z.1 + Eisenstein.rot j1) := by
      rw [← e1, ← hi1]; exact mem i1
    have r2 : InHex a a' b b' c c' (z.1 + Eisenstein.rot j2) := by
      rw [← e2, ← hi2]; exact mem i2
    refine hex_outer (fun r0 => ?_) r1 r2 hj
    have h0 := (hQ _ _).mp (W.p_mem_patch 0)
    rcases hex_side (hex_nondeg h0.1 h0.2.1 h0.2.2) r0 r1 with r3 | r3
    · have hrec : (z.1, j1) ∉ W.patchDarts := hj1
      exact hrec ((hQ _ _).mpr ⟨r0, r1, r3⟩)
    · have s0 : ∀ j : ZMod 6, Eisenstein.rot j + Eisenstein.rot (j + 3) = 0 := by decide
      have s1' : ∀ j : ZMod 6,
          Eisenstein.rot j + Eisenstein.rot (j + 3 + 1) = Eisenstein.rot (j + 5) := by decide
      have hrev : stdRev (z.1, j1) ∈ W.patchDarts := by
        change (z.1 + Eisenstein.rot j1, j1 + 3) ∈ W.patchDarts
        refine (hQ _ _).mpr ⟨r1, ?_, ?_⟩
        · rwa [add_assoc, s0, add_zero]
        · rwa [add_assoc, s1']
      have hrr : stdRev (stdRev (z.1, j1)) = (z.1, j1) := stdLattice.rev_rev _
      obtain ⟨l, hl⟩ := W.p_surj _ hrev (by rw [hrr]; exact hj1)
      refine hz (l + 1) ?_
      rw [W.p_next, hl]
      exact congrArg Prod.fst hrr
  have face : ∀ (j : ZMod 6), (z.1, j) ∉ W.patchDarts → ∀ y y' : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).ExtLatV,
      y.1 = z.1 + Eisenstein.rot j → y'.1 = z.1 + Eisenstein.rot (j + 1) →
      (gt W T k ℓ h).IsFacialTriple (Sum.inr z) (Sum.inr y) (Sum.inr y') := by
    intro j hj y y' hy hy'
    refine ⟨Sum.inr ⟨(z.1, j), hj⟩, rfl, ?_, ?_⟩
    · exact congrArg Sum.inr (Subtype.ext hy.symm)
    · refine congrArg Sum.inr (Subtype.ext ?_)
      change z.1 + Eisenstein.rot j + Eisenstein.rot (j + 2) = y'.1
      have s2' : ∀ j : ZMod 6,
          Eisenstein.rot j + Eisenstein.rot (j + 2) = Eisenstein.rot (j + 1) := by decide
      rw [add_assoc, s2', hy']
  rcases consec with c | c
  · exact Or.inl (face j1 hj1 s1 s2 e1 (c ▸ e2))
  · exact Or.inr (face j2 hj2 s2 s1 e2 (c ▸ e1))
lemma facial_rot {u v w : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV} (hf : (gt W T k ℓ h).IsFacialTriple u v w) :
    (gt W T k ℓ h).IsFacialTriple v w u := by
  obtain ⟨d, h1, h2, h3⟩ := hf
  exact ⟨(gt W T k ℓ h).fnext d, h2, h3, by rw [(gt W T k ℓ h).fnext_cube]; exact h1⟩
lemma three_cycles : (gt W T k ℓ h).AllThreeCyclesFacial := by
  intro u v w huv hvw hwu
  have rot3 : ∀ u v w : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV,
      ((gt W T k ℓ h).IsFacialTriple v w u ∨ (gt W T k ℓ h).IsFacialTriple v u w) →
      (gt W T k ℓ h).IsFacialTriple u v w ∨ (gt W T k ℓ h).IsFacialTriple u w v := by
    intro u v w hf
    rcases hf with hf | hf
    · exact Or.inl (facial_rot W T k ℓ h (facial_rot W T k ℓ h hf))
    · exact Or.inr (facial_rot W T k ℓ h hf)
  rcases vertex_cases W T k ℓ u with ⟨a, rfl⟩ | ⟨z, rfl, hz⟩
  swap
  · exact outer_facial W T k ℓ h hz huv hvw hwu
  rcases vertex_cases W T k ℓ v with ⟨b, rfl⟩ | ⟨z, rfl, hz⟩
  swap
  · exact rot3 _ _ _ (outer_facial W T k ℓ h hz hvw hwu huv)
  rcases vertex_cases W T k ℓ w with ⟨c, rfl⟩ | ⟨z, rfl, hz⟩
  swap
  · exact rot3 _ _ _ (rot3 _ _ _ (outer_facial W T k ℓ h hz hwu huv hvw))
  have hab := edg_of_adj W T k ℓ h huv
  have hbc := edg_of_adj W T k ℓ h hvw
  have hca := edg_of_adj W T k ℓ h hwu
  have face : ∀ a b c : Fin W.n, Frame W T a b c →
      (gt W T k ℓ h).IsFacialTriple ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV a) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV b) ((((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV c) := by
    intro a b c hf
    obtain ⟨d, h1, h2, h3⟩ := hf.face
    refine ⟨Sum.inl d, congrArg (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV h1, ?_, ?_⟩
    · exact congrArg (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV ((tail_next W T d).trans h2)
    · exact congrArg (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV
        ((tail_next W T _).trans ((head_next W T d).trans h3))
  rcases lt_or_gt_of_ne (det_ne hab hbc hca) with hneg | hpos
  · refine Or.inr (face a c b ⟨?_, Or.symm hca, Or.symm hbc, Or.symm hab⟩)
    have e : det2 (W.q c - W.q a) (W.q b - W.q a) = -det2 (W.q b - W.q a) (W.q c - W.q a) := by
      simp only [det2, PiLp.sub_apply]; ring
    rw [e]; linarith
  · exact Or.inl (face a b c ⟨hpos, hab, hbc, hca⟩)
lemma no_parallel : (gt W T k ℓ h).NoParallelEdges := by
  intro d₁ d₂ ht hh
  have mixed : ∀ (d : FaceDart T.F) (x : { x : Eisenstein × ZMod 6 // x ∉ W.patchDarts }),
      (gt W T k ℓ h).tail (Sum.inl d) = (gt W T k ℓ h).tail (Sum.inr x) →
      (gt W T k ℓ h).head (Sum.inl d) = (gt W T k ℓ h).head (Sum.inr x) → False := by
    intro d x ht hh
    have h3 := (congrArg (latOf W T k ℓ) ((head_inl W T k ℓ h d).symm.trans hh)).trans
      (head_inr W T k ℓ h x)
    obtain ⟨i, hi, hi'⟩ := embedV_eq_inr W T k ℓ (a := dartTail d) ht
    have h4 : ∃ z : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).ExtLatV, (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV (dartHead d) = Sum.inr z ∧
        z.1 = x.1.1 + Eisenstein.rot x.1.2 := by
      rcases hb : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).embedV (dartHead d) with w | z
      · rw [hb] at h3; cases h3
      · rw [hb] at h3; exact ⟨z, rfl, Option.some.inj h3⟩
    obtain ⟨z, hz, hz'⟩ := h4
    obtain ⟨j, hj, hj'⟩ := embedV_eq_inr W T k ℓ hz
    have e := ext_between W x.2 (i := i) (j := j) hi' (hj'.trans hz')
    subst e
    exact not_arc_link j ⟨d, hi.symm, hj.symm⟩
  rcases d₁ with d | x <;> rcases d₂ with e | y
  · exact congrArg Sum.inl (dartEdge_injective T.hV (Prod.ext (embedV_inj W T k ℓ ht)
      (embedV_inj W T k ℓ ((head_inl W T k ℓ h d).symm.trans
        (hh.trans (head_inl W T k ℓ h e))))))
  · exact (mixed d y ht hh).elim
  · exact (mixed e x ht.symm hh.symm).elim
  · have h1 : x.1.1 = y.1.1 := congrArg Subtype.val (Sum.inr.inj ht)
    have h2 := (head_inr W T k ℓ h x).symm.trans
      ((congrArg (latOf W T k ℓ) hh).trans (head_inr W T k ℓ h y))
    have h3 := Option.some.inj h2
    rw [h1] at h3
    exact congrArg Sum.inr (Subtype.ext (Prod.ext h1 (rot_inj _ _ (add_left_cancel h3))))
lemma four_le_deg (hG : Degrees) (v : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV) : 4 ≤ (gt W T k ℓ h).deg v := by
  obtain ⟨g1, g2, g3, -⟩ := hG m W T k ℓ h
  by_cases hv : v ∈ coreVOf W T k ℓ
  swap
  · have := g3 v hv
    omega
  rcases vertex_cases W T k ℓ v with ⟨a, rfl⟩ | ⟨z, rfl, hz⟩
  · by_cases ha : ∃ i, W.c i = a
    · obtain ⟨i, rfl⟩ := ha
      obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
      rw [embedV_c, g2]
      obtain ⟨d, hd⟩ := T.hused (W.c (i + 1))
      have : 0 < faceDeg W T (W.c (i + 1)) :=
        Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
      omega
    · have h0 : W.vMap a = none := (W.vMap_eq_none_iff a).mpr (not_exists.mp ha)
      rw [embedV_int W T k ℓ a h0, g1 a h0]
      exact four_le_faceDeg fun i hi => ha ⟨i, hi⟩
  · obtain ⟨dir, hdir⟩ := (inr_mem_coreV_iff W T k ℓ z).mp hv
    obtain ⟨l, hl⟩ := z.2
    obtain ⟨i, hi⟩ := bdy_of_mixed W hl hdir
    exact absurd hi (hz i)
end Glued
theorem gluedSimple (hG : Degrees) : GluedSimple := by
  intro m _ W T k ℓ h
  exact ⟨no_parallel W T k ℓ h, four_le_deg W T k ℓ h hG, three_cycles W T k ℓ h⟩
end ErdosOler.Disk
end
section
end
section
end
section
end
section
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
section Pair
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {T : DartTriangulation V D}
lemma vrot_vrot_face (d : D) : T.vrot (T.fnext d) = T.rev d := by
  change T.rev (T.fnext.symm (T.fnext d)) = _
  rw [Equiv.symm_apply_apply]
lemma vrot_opp (d : D) : T.vrot (T.fnext (T.fnext d)) = T.rev (T.fnext d) := vrot_vrot_face _
lemma head_next (d : D) : T.head (T.fnext d) = T.tail (T.fnext (T.fnext d)) :=
  (T.tail_fnext_eq_head _).symm
lemma period_deg {k : ℕ} (hk : 0 < k) {d : D} (h : (T.vrot ^[k]) d = d) : T.deg (T.tail d) ≤ k := by
  rw [deg_eq_minimalPeriod]
  exact Function.IsPeriodicPt.minimalPeriod_le hk h
lemma opp_ne (hP : T.NoParallelEdges) (h5 : ∀ v, 5 ≤ T.deg v) (d : D) :
    T.tail (T.fnext (T.fnext d)) ≠ T.tail (T.fnext (T.fnext (T.rev d))) := by
  intro h
  have e : T.vrot d = T.fnext (T.rev d) := hP _ _
    (by rw [T.tail_vrot, T.tail_fnext_eq_head, T.head_rev])
    (by rw [head_vrot, head_next, head_next, h])
  have p : (T.vrot ^[2]) d = d := by
    change T.vrot (T.vrot d) = d
    rw [e, vrot_vrot_face, T.rev_rev]
  have := period_deg (by norm_num) p
  have := h5 (T.tail d)
  omega
/-- An edge seen from both `A` and `B` is unique when `A` has degree five. -/
theorem opp_unique (hP : T.NoParallelEdges) (h3 : T.AllThreeCyclesFacial)
    (h5 : ∀ v, 5 ≤ T.deg v) {d d' : D} (hA : T.deg (T.tail (T.fnext (T.fnext d))) = 5)
    (h1 : T.tail (T.fnext (T.fnext d')) = T.tail (T.fnext (T.fnext d)))
    (h2 : T.tail (T.fnext (T.fnext (T.rev d'))) = T.tail (T.fnext (T.fnext (T.rev d)))) :
    d' = d := by
  have key : ∀ e e' : D, T.tail (T.fnext (T.fnext e')) = T.tail (T.fnext (T.fnext e)) →
      T.tail (T.fnext (T.fnext (T.rev e'))) = T.tail (T.fnext (T.fnext (T.rev e))) → ∀ n : ℕ,
      n = 1 ∨ n = 2 → (T.vrot ^[n]) (T.fnext (T.fnext e)) = T.fnext (T.fnext e') → False := by
    intro e e' h1 h2 n hn hp
    let g := T.fnext (T.rev (T.fnext e))
    have t1 : T.tail g = T.head e := by
      change T.tail (T.fnext _) = _
      rw [T.tail_fnext_eq_head, T.head_rev, T.tail_fnext_eq_head]
    have hg : T.tail (T.fnext (T.fnext (T.rev g))) = T.tail (T.fnext (T.fnext (T.rev e))) := by
      rcases hn with rfl | rfl
      · have : g = e' := by
          have hp' : T.vrot (T.fnext (T.fnext e)) = T.fnext (T.fnext e') := hp
          rw [vrot_opp] at hp'
          change T.fnext (T.rev (T.fnext e)) = e'
          rw [hp', T.fnext_cube]
        rw [this, h2]
      · have hp' : T.vrot (T.vrot (T.fnext (T.fnext e))) = T.fnext (T.fnext e') := hp
        rw [vrot_opp] at hp'
        have t2 : T.head g = T.tail e' := by
          change T.head (T.fnext _) = _
          rw [← head_vrot, hp', T.head_fnext_sq]
        have a1 : T.Adj (T.tail (T.fnext (T.fnext (T.rev e)))) (T.tail g) := by
          refine ⟨T.fnext (T.fnext (T.rev e)), rfl, ?_⟩
          rw [T.head_fnext_sq, t1]; rfl
        have a2 : T.Adj (T.head g) (T.tail (T.fnext (T.fnext (T.rev e)))) := by
          refine ⟨T.fnext (T.rev e'), ?_, ?_⟩
          · rw [T.tail_fnext_eq_head, T.head_rev, t2]
          · rw [head_next, h2]
        rcases h3 _ _ _ ⟨g, rfl, rfl⟩ a2 a1 with ⟨x, x1, x2, x3⟩ | ⟨x, x1, x2, x3⟩
        · have : x = g := hP _ _ x1 (by rw [← T.tail_fnext_eq_head]; exact x2)
          subst this
          refine absurd ?_ (opp_ne hP h5 e)
          rw [← x3]
          change _ = T.tail (T.fnext (T.fnext (T.fnext _)))
          rw [T.fnext_cube, ← vrot_opp, T.tail_vrot]
        · have : T.fnext (T.fnext x) = T.rev g :=
            hP _ _ x3 (by rw [T.head_fnext_sq, x1, T.head_rev])
          rw [← this, T.fnext_cube]; exact x2
    have e1 : T.vrot g = T.fnext e := by
      change T.vrot (T.fnext _) = _
      rw [vrot_vrot_face, T.rev_rev]
    have hz : T.vrot (T.fnext (T.rev g)) = g := by rw [vrot_vrot_face, T.rev_rev]
    have e3 : T.vrot (T.rev e) = T.fnext (T.rev g) := hP _ _
      (by rw [T.tail_vrot, T.tail_fnext_eq_head, T.head_rev, t1]; rfl)
      (by rw [head_vrot, head_next, head_next, hg])
    have p : (T.vrot ^[4]) g = g := by
      change T.vrot (T.vrot (T.vrot (T.vrot g))) = g
      rw [e1, vrot_vrot_face, e3, hz]
    have := period_deg (by norm_num) p
    have := h5 (T.tail g)
    omega
  obtain ⟨n, hn, hn'⟩ := exists_iter T h1.symm
  rw [hA] at hn
  have per : (T.vrot ^[5]) (T.fnext (T.fnext d)) = T.fnext (T.fnext d) := by
    have := iter_deg T (T.fnext (T.fnext d)); rwa [hA] at this
  have back : ∀ i, i + n = 5 → (T.vrot ^[i]) (T.fnext (T.fnext d')) = T.fnext (T.fnext d) :=
    fun i hi => by rw [← hn', ← Function.iterate_add_apply, hi, per]
  obtain rfl | h | h : n = 0 ∨ (n = 1 ∨ n = 2) ∨ (n = 3 ∨ n = 4) := by omega
  · exact (T.fnext.injective (T.fnext.injective hn')).symm
  · exact (key d d' h1 h2 n h hn').elim
  · exact (key d' d h1.symm h2.symm (5 - n) (by omega) (back _ (by omega))).elim
theorem two_neg (hP : T.NoParallelEdges) (h3 : T.AllThreeCyclesFacial)
    (h5 : ∀ v, 5 ≤ T.deg v) {A B : V} (hA : T.deg A = 5) :
    ∃ d₀ : D, ∀ d, (T.tail (T.fnext (T.fnext d)) = A ∨ T.tail (T.fnext (T.fnext d)) = B) →
      (T.tail (T.fnext (T.fnext (T.rev d))) = A ∨ T.tail (T.fnext (T.fnext (T.rev d))) = B) →
      d = d₀ ∨ d = T.rev d₀ := by
  by_cases h : ∃ d, T.tail (T.fnext (T.fnext d)) = A ∧ T.tail (T.fnext (T.fnext (T.rev d))) = B
  · obtain ⟨d₀, h1, h2⟩ := h
    refine ⟨d₀, fun d h3' h4 => ?_⟩
    have hne := opp_ne hP h5 d
    rcases h3' with h3' | h3' <;> rcases h4 with h4 | h4
    · exact (hne (h3'.trans h4.symm)).elim
    · exact Or.inl (opp_unique hP h3 h5 (by rw [h1, hA]) (h3'.trans h1.symm) (h4.trans h2.symm))
    · refine Or.inr ?_
      have := opp_unique hP h3 h5 (d := d₀) (d' := T.rev d) (by rw [h1, hA]) (h4.trans h1.symm)
        (by rw [T.rev_rev]; exact h3'.trans h2.symm)
      rw [← this]; exact (T.rev_rev d).symm
    · exact (hne (h3'.trans h4.symm)).elim
  · obtain ⟨d₀, -⟩ := T.nonempty_fiber A
    refine ⟨d₀, fun d h3' h4 => (h ?_).elim⟩
    have hne := opp_ne hP h5 d
    rcases h3' with h3' | h3' <;> rcases h4 with h4 | h4
    · exact (hne (h3'.trans h4.symm)).elim
    · exact ⟨d, h3', h4⟩
    · exact ⟨T.rev d, h4, by rw [T.rev_rev]; exact h3'⟩
    · exact (hne (h3'.trans h4.symm)).elim
/-- The two edges from the point of degree eight to those of degree five are four steps apart. -/
theorem four_steps (hC : Closes T) (hc : IsConnected T) (hL : ∀ d, T.tail d ≠ T.head d) {x : D} {B : V}
    (hX : T.deg (T.tail x) = 8) (hA : T.deg (T.head x) = 5) (hB : T.deg B = 5) (hAB : T.head x ≠ B)
    (reg : ∀ v, v ≠ T.tail x → v ≠ T.head x → v ≠ B → T.deg v = 6) :
    T.head ((T.vrot ^[4]) x) = B := by
  have hXB : T.tail x ≠ B := by rintro h; rw [h] at hX; omega
  obtain ⟨y, k, ty, hy, n1, n2, hk, e⟩ := opposite_edge hC hc hXB (hL x).symm hXB (by
    intro v
    by_cases h1 : v = T.tail x
    · subst h1; rw [hX]; simp [hXB.symm, Ne.symm (hL x)]
    by_cases h2 : v = T.head x
    · subst h2; rw [hA]; simp [hAB.symm, hL x]
    by_cases h3 : v = B
    · subst h3; rw [hB]; simp [hXB, hAB]
    · rw [reg v h1 h2 h3]; simp [Ne.symm h1, Ne.symm h2, Ne.symm h3])
  obtain ⟨n, hn, e'⟩ := exists_iter T ty.symm
  have hn0 : n ≠ 0 := by rintro rfl; exact n1 e'.symm
  rw [hX] at hn
  have run : ∀ i, i < n → k ((T.vrot ^[i]) x) = k x + i := fun i => by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', hk.vrot, ih (by omega), ← Function.iterate_succ_apply' T.vrot]
      have t1 : T.tail ((T.vrot ^[i + 1]) x) = T.tail x := T.tail_vrot_iterate _ _
      have e1 : (T.vrot ^[i + 1]) x ≠ x := fun h => by
        have := Course.angle_inj (T := T) (d := x) (i := i + 1) (j := 0) (by omega) (by omega) h
        omega
      have e2 : (T.vrot ^[i + 1]) x ≠ T.rev x := fun h => hL x (by rw [← t1, h]; rfl)
      have e3 : (T.vrot ^[i + 1]) x ≠ y := fun h => by
        have := Course.angle_inj (T := T) (d := x) (by omega) (by omega) (h.trans e'.symm)
        omega
      have e4 : (T.vrot ^[i + 1]) x ≠ T.rev y := fun h => hXB (by rw [← t1, h, ← hy]; rfl)
      unfold Course.single
      rw [if_neg e1, if_neg e2, if_neg e3, if_neg e4]
      push_cast; ring
  have last := hk.vrot ((T.vrot ^[n - 1]) x)
  have hy' : T.vrot ((T.vrot ^[n - 1]) x) = y := by
    rw [← Function.iterate_succ_apply' T.vrot, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), e']
  rw [hy', run _ (by omega)] at last
  have s1 : Course.single T y y = 1 := by
    unfold Course.single; rw [if_pos rfl, if_neg (T.rev_ne y).symm, sub_zero]
  have s2 : Course.single T x y = 0 := by
    unfold Course.single; rw [if_neg n1, if_neg n2, sub_zero]
  rw [s1, s2, e] at last
  have h4 : ((n - 1 : ℕ) : ZMod 6) = 3 := by
    have six : (6 : ZMod 6) = 0 := rfl
    push_cast at last ⊢
    linear_combination -last - six
  have : n = 4 := by
    have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | rfl
      | exact absurd h4 (by decide)
  subst this
  rw [e', hy]
end Pair
section Hex
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  {P : PhysicalDisk V_phys D_phys}
  (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
    ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
lemma around6 (j q : ZMod 6) : q = j ∨ q = j + 1 ∨ q = j + 2 ∨ q = j + 3 ∨ q = j + 4 ∨ q = j + 5 := by
  revert j q; decide
/-- The outer darts at a point of the hexagon start in one place only. -/
lemma one_start (hQ : IsHexPatch P.patchDarts) {z : Eisenstein} {k l : ZMod 6}
    (k0 : ((z, k) : LDart) ∈ P.patchDarts) (k1 : ((z, k + 1) : LDart) ∉ P.patchDarts)
    (l0 : ((z, l) : LDart) ∈ P.patchDarts) (l1 : ((z, l + 1) : LDart) ∉ P.patchDarts) : k = l := by
  obtain ⟨a, a', b, b', c, c', hQ⟩ := hQ
  let p : ZMod 6 → Prop := fun i => InHex a a' b b' c c' (z + Eisenstein.rot i)
  have hc : ∀ i, p i → p (i + 2) → p (i + 1) := fun i h1 h2 => (hex_two h1 h2).2
  rw [hQ] at k0 k1 l0 l1
  obtain ⟨hz, k2, k3⟩ := k0
  obtain ⟨-, l2, l3⟩ := l0
  have k4 : ¬ p (k + 1 + 1) := fun h => k1 ⟨hz, k3, h⟩
  have l4 : ¬ p (l + 1 + 1) := fun h => l1 ⟨hz, l3, h⟩
  change p k at k2; change p (k + 1) at k3; change p l at l2; change p (l + 1) at l3
  have six : (6 : ZMod 6) = 0 := rfl
  rcases around6 k l with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (k4 l3).elim
  · exact (k4 (by rwa [show k + 1 + 1 = k + 2 by ring])).elim
  · exact (k4 (hc _ k3 (by rwa [show k + 1 + 2 = k + 3 by ring]))).elim
  · exact (l4 (hc _ l3 (by
      rwa [show k + 4 + 1 + 2 = k + 1 by linear_combination six]))).elim
  · exact (l4 (by rwa [show k + 5 + 1 + 1 = k + 1 by linear_combination six])).elim
/-- A neighbour between two outer darts is not a point of the disk. -/
lemma between (hQ : IsHexPatch P.patchDarts) {z : Eisenstein} {k q : ZMod 6}
    (hq : ((z, q) : LDart) ∈ P.patchDarts) (k0 : ((z, k) : LDart) ∉ P.patchDarts)
    (k1 : ((z, k + 1) : LDart) ∉ P.patchDarts) :
    (P.gluedTriangulation hvrot).deg ((P.gluedTriangulation hvrot).head (Sum.inr ⟨(z, k + 1), k1⟩)) = 6 := by
  by_contra h6
  have ho : Orig P ((P.gluedTriangulation hvrot).head (Sum.inr ⟨(z, k + 1), k1⟩)) := by
    by_contra h; exact h6 (deg_added hvrot h)
  obtain ⟨a, a', b, b', c, c', hQ⟩ := hQ
  have h1 : (P.gluedTriangulation hvrot).head (Sum.inr ⟨(z, k + 1), k1⟩) =
      P.gluedTail (P.gluedFnext (Sum.inr ⟨(z, k + 1), k1⟩)) :=
    ((P.gluedTriangulation hvrot).tail_fnext_eq_head _).symm
  have h2 : ∃ h, P.gluedTail (P.gluedFnext (Sum.inr ⟨(z, k + 1), k1⟩)) =
      Sum.inr ⟨z + Eisenstein.rot (k + 1), h⟩ := ⟨_, rfl⟩
  obtain ⟨h, h2⟩ := h2
  rw [h1, h2] at ho
  have hj := orig_hex hvrot hQ h ho
  let p : ZMod 6 → Prop := fun i => InHex a a' b b' c c' (z + Eisenstein.rot i)
  have hc : ∀ i, p i → p (i + 2) → p (i + 1) := fun i h1 h2 => (hex_two h1 h2).2
  rw [hQ] at hq k0 k1
  obtain ⟨hz, q0, q1⟩ := hq
  change p (k + 1) at hj; change p q at q0; change p (q + 1) at q1
  have n0 : ¬ p k := fun h => k0 ⟨hz, h, hj⟩
  have n2 : ¬ p (k + 1 + 1) := fun h => k1 ⟨hz, hj, h⟩
  have six : (6 : ZMod 6) = 0 := rfl
  rcases around6 (k + 1) q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n2 q1
  · exact n2 q0
  · exact n2 (hc _ hj q0)
  · refine n0 ?_
    have := hc _ q1 (by rwa [show k + 1 + 3 + 1 + 2 = k + 1 by linear_combination six])
    rwa [show k + 1 + 3 + 1 + 1 = k by linear_combination six] at this
  · refine n0 ?_
    have := hc _ q0 (by rwa [show k + 1 + 4 + 2 = k + 1 by linear_combination six])
    rwa [show k + 1 + 4 + 1 = k by linear_combination six] at this
  · exact n0 (by rwa [show k + 1 + 5 = k by linear_combination six] at q0)
/-- Four consecutive triangles of the disk on one side of two opposite edges. -/
theorem one_side (hQ : IsHexPatch P.patchDarts) {x : P.GluedD}
    (hX : (P.gluedTriangulation hvrot).deg ((P.gluedTriangulation hvrot).tail x) = 8)
    (ho : Orig P ((P.gluedTriangulation hvrot).tail x))
    (hA : (P.gluedTriangulation hvrot).deg ((P.gluedTriangulation hvrot).head x) ≠ 6)
    (hB : (P.gluedTriangulation hvrot).deg
      ((P.gluedTriangulation hvrot).head (((P.gluedTriangulation hvrot).vrot ^[4]) x)) ≠ 6) :
    (∀ i < 4, ∃ d, ((P.gluedTriangulation hvrot).vrot ^[i]) x = Sum.inl d) ∨
      ∀ i < 4, ∃ d, ((P.gluedTriangulation hvrot).vrot ^[i + 4]) x = Sum.inl d := by
  set T := P.gluedTriangulation hvrot with hT
  have tl : ∀ i, T.tail ((T.vrot ^[i]) x) = T.tail x := fun i => T.tail_vrot_iterate i x
  have per : ∀ i, (T.vrot ^[i + 8]) x = (T.vrot ^[i]) x := fun i => by
    have := iter_deg T x
    rw [hX] at this
    rw [Function.iterate_add_apply, this]
  rcases hv : T.tail x with v | ⟨z, hz⟩
  · refine Or.inl fun i _ => ?_
    have h := (tl i).trans hv
    generalize (T.vrot ^[i]) x = y at h ⊢
    rcases y with d | p
    · exact ⟨d, rfl⟩
    · exact (Sum.inr_ne_inl h).elim
  rw [hv] at ho
  obtain ⟨q, hq⟩ := (orig_inr hvrot hz).mp ho
  have cases : ∀ i, (∃ d, (T.vrot ^[i]) x = Sum.inl d) ∨
      ∃ k h, (T.vrot ^[i]) x = Sum.inr ⟨(z, k), h⟩ := fun i => by
    have h := (tl i).trans hv
    generalize (T.vrot ^[i]) x = y at h ⊢
    rcases y with d | ⟨⟨z', k⟩, hk⟩
    · exact Or.inl ⟨d, rfl⟩
    · have : z' = z := congrArg Subtype.val (Sum.inr.inj h)
      subst this; exact Or.inr ⟨k, hk, rfl⟩
  have next : ∀ i k h, (T.vrot ^[i]) x = Sum.inr ⟨(z, k), h⟩ →
      ∀ h' : ((z, k + 1) : LDart) ∉ P.patchDarts, (T.vrot ^[i + 1]) x = Sum.inr ⟨(z, k + 1), h'⟩ := by
    intro i k h e h'
    rw [Function.iterate_succ_apply', e]
    have := vrot_iter hvrot h 1 fun j hj => by
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · simpa using h
      · simpa using h'
    simpa using this
  -- no run of outer darts passes an exceptional point
  have gap : ∀ i, T.deg (T.head ((T.vrot ^[i + 1]) x)) ≠ 6 →
      (∃ d, (T.vrot ^[i]) x = Sum.inl d) ∨ ∃ d, (T.vrot ^[i + 1]) x = Sum.inl d := by
    intro i h6
    rcases cases i with h | ⟨k, h, e⟩
    · exact Or.inl h
    refine Or.inr ?_
    by_cases h' : ((z, k + 1) : LDart) ∈ P.patchDarts
    · obtain ⟨d, hd⟩ := vrot_out hvrot h h'
      exact ⟨d, by rw [Function.iterate_succ_apply', e]; exact hd⟩
    · refine absurd ?_ h6
      rw [next i k h e h']
      exact between hvrot hQ hq h h'
  -- where a run starts
  have start : ∀ i, (∃ d, (T.vrot ^[i]) x = Sum.inl d) → (¬ ∃ d, (T.vrot ^[i + 1]) x = Sum.inl d) →
      ∃ k h, ((z, k) : LDart) ∈ P.patchDarts ∧ (T.vrot ^[i + 1]) x = Sum.inr ⟨(z, k + 1), h⟩ := by
    rintro i ⟨d, hd⟩ h1
    obtain ⟨k, h, e⟩ := (cases (i + 1)).resolve_left h1
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by ring⟩
    refine ⟨l, h, ?_, e⟩
    by_contra hl
    have h2 := vrot_iter hvrot hl 1 fun j hj => by
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · simpa using hl
      · simpa using h
    have h3 : T.vrot (Sum.inr ⟨(z, l), hl⟩) = T.vrot ((T.vrot ^[i]) x) := by
      rw [← Function.iterate_succ_apply' T.vrot, e]; simpa using h2
    have h4 := T.vrot.injective h3
    rw [hd] at h4; cases h4
  have run : ∀ a, ((∃ d, (T.vrot ^[a]) x = Sum.inl d) ∨ ∃ d, (T.vrot ^[a + 1]) x = Sum.inl d) →
      (∀ i < 4, ∃ d, (T.vrot ^[a + 1 + i]) x = Sum.inl d) ∨
      ∃ i < 4, ∃ k h, ((z, k) : LDart) ∈ P.patchDarts ∧
        (T.vrot ^[a + i + 1]) x = Sum.inr ⟨(z, k + 1), h⟩ := by
    intro a h
    by_contra hn
    push Not at hn
    obtain ⟨⟨i, hi, hne⟩, hn⟩ := hn
    have all : ∀ j, j < 4 → ∃ d, (T.vrot ^[a + 1 + j]) x = Sum.inl d := fun j => by
      induction j with
      | zero =>
        intro _
        by_contra h1
        rcases h with h | h
        · obtain ⟨k, h2, h3, h4⟩ := start a h h1
          exact hn 0 (by omega) k h2 h3 h4
        · exact h1 h
      | succ j ih =>
        intro hj
        by_contra h1
        obtain ⟨k, h2, h3, h4⟩ := start (a + 1 + j) (ih (by omega)) h1
        exact hn (j + 1) hj k h2 h3 (by rw [show a + (j + 1) + 1 = a + 1 + j + 1 by ring]; exact h4)
    obtain ⟨d, hd⟩ := all i hi
    exact hne d hd
  rcases run 7 (gap 7 (by rw [show 7 + 1 = 0 + 8 by rfl, per]; exact hA)) with h | ⟨i, hi, k, h, k0, e⟩
  · refine Or.inl fun i hi => ?_
    have := h i hi
    rwa [show 7 + 1 + i = i + 8 by ring, per] at this
  rcases run 3 (gap 3 hB) with h' | ⟨j, hj, l, h', l0, e'⟩
  · refine Or.inr fun i hi => ?_
    have := h' i hi
    rwa [show 3 + 1 + i = i + 4 by ring] at this
  exfalso
  have hkl := one_start hQ k0 h l0 h'
  subst hkl
  rw [show 7 + i + 1 = i + 8 by ring, per] at e
  have := Course.angle_inj (T := T) (d := x) (i := i) (j := 3 + j + 1) (by omega) (by omega)
    (e.trans e'.symm)
  omega
end Hex
end ErdosOler.Structure
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open Finset
open ErdosOler.M2 ErdosOler.M4 ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Foundations.F1
open ErdosOler.Structure
section
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ) (h : Rot W T k ℓ)
lemma no_loops (d) : (gt W T k ℓ h).tail d ≠ (gt W T k ℓ h).head d := by
  rcases d with d | p
  · intro e
    rw [head_inl W T k ℓ h d] at e
    exact (face_ne W T d).1 (embedV_inj W T k ℓ e)
  · intro e
    have e1 := (congrArg (latOf W T k ℓ) e).trans (head_inr W T k ℓ h p)
    have e2 : p.1.1 = p.1.1 + Eisenstein.rot p.1.2 := Option.some.inj e1
    have e3 : Eisenstein.rot p.1.2 = 0 := by linear_combination -e2
    revert e3; generalize p.1.2 = k; revert k; decide
/-- The fan on a tiling, from the degree budget for one test function. -/
theorem fan_tiling {X A B : Fin W.n} (hAB : A ≠ B)
    (dX : (gt W T k ℓ h).deg (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV X) = 8)
    (dA : (gt W T k ℓ h).deg (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV A) = 5)
    (dB : (gt W T k ℓ h).deg (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV B) = 5)
    (reg : ∀ v, v ≠ ((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV X →
      v ≠ ((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV A →
      v ≠ ((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV B → (gt W T k ℓ h).deg v = 6)
    (hC : Closes (gt W T k ℓ h)) (hc : IsConnected (gt W T k ℓ h))
    (adj : (gt W T k ℓ h).Adj (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV X)
        (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV A) ∨
      (gt W T k ℓ h).Adj (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV X)
        (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV B)) :
    ∃ a g : Fin W.n, (a = A ∧ g = B ∨ a = B ∧ g = A) ∧ ∃ d : ℕ → FaceDart T.F,
      (∀ i < 4, dartTail (d i) = X) ∧ dartHead (d 0) = a ∧ dartOpp (d 3) = g ∧
      ∀ i < 3, dartOpp (d i) = dartHead (d (i + 1)) := by
  classical
  let P := (seamOf W T k ℓ).toDelaunaySeamData.phys
  let e : Fin W.n → P.GluedV := fun v => P.embedV v
  have einj : ∀ {a b}, e a = e b → a = b := fun h => embedV_inj W T k ℓ h
  have tl : ∀ d : FaceDart T.F, (gt W T k ℓ h).tail (Sum.inl d) = e (dartTail d) := fun _ => rfl
  have hd : ∀ d : FaceDart T.F, (gt W T k ℓ h).head (Sum.inl d) = e (dartHead d) :=
    head_inl W T k ℓ h
  have op : ∀ d : FaceDart T.F, (gt W T k ℓ h).tail ((gt W T k ℓ h).fnext
      ((gt W T k ℓ h).fnext (Sum.inl d))) = e (dartOpp d) := fun d => by
    refine (tl (dartFnext T.F (dartFnext T.F d))).trans (congrArg e ?_)
    rw [tail_next, head_next]
  have XA : X ≠ A := by rintro rfl; omega
  have XB : X ≠ B := by rintro rfl; omega
  have main : ∀ {A B : Fin W.n}, A ≠ B → (gt W T k ℓ h).deg (e A) = 5 →
      (gt W T k ℓ h).deg (e B) = 5 →
      (∀ v, v ≠ e X → v ≠ e A → v ≠ e B → (gt W T k ℓ h).deg v = 6) →
      (gt W T k ℓ h).Adj (e X) (e A) →
      ∃ a g : Fin W.n, (a = A ∧ g = B ∨ a = B ∧ g = A) ∧ ∃ d : ℕ → FaceDart T.F,
        (∀ i < 4, dartTail (d i) = X) ∧ dartHead (d 0) = a ∧ dartOpp (d 3) = g ∧
        ∀ i < 3, dartOpp (d i) = dartHead (d (i + 1)) := by
    intro A B hAB dA dB reg hadj
    obtain ⟨x, hx, hA⟩ := hadj
    have dX' : (gt W T k ℓ h).deg ((gt W T k ℓ h).tail x) = 8 := by rw [hx]; exact dX
    have h4 := four_steps hC hc (no_loops W T k ℓ h) (x := x) (B := e B) dX' (by rw [hA]; exact dA)
      dB (by rw [hA]; exact fun h => hAB (einj h)) (by rw [hx, hA]; exact reg)
    have ho : Orig P ((gt W T k ℓ h).tail x) := by
      rw [hx]
      obtain ⟨d, hd'⟩ : ∃ d : FaceDart T.F, dartTail d = X := T.hused X
      exact ⟨d, by rw [← hd']; rfl⟩
    have per : ((gt W T k ℓ h).vrot ^[8]) x = x := by
      have := iter_deg (gt W T k ℓ h) x; rwa [dX'] at this
    -- read a run of four disk triangles
    have read : ∀ y : P.GluedD, (gt W T k ℓ h).tail y = e X → ∀ a g : Fin W.n,
        (gt W T k ℓ h).head y = e a → (gt W T k ℓ h).head (((gt W T k ℓ h).vrot ^[4]) y) = e g →
        (∀ i < 4, ∃ d, ((gt W T k ℓ h).vrot ^[i]) y = Sum.inl d) →
        ∃ d : ℕ → FaceDart T.F, (∀ i < 4, dartTail (d i) = X) ∧ dartHead (d 0) = a ∧
          dartOpp (d 3) = g ∧ ∀ i < 3, dartOpp (d i) = dartHead (d (i + 1)) := by
      intro y hy a g h0 h4 hr
      have : ∀ i, ∃ d : FaceDart T.F, i < 4 → ((gt W T k ℓ h).vrot ^[i]) y = Sum.inl d := fun i => by
        by_cases hi : i < 4
        · obtain ⟨d, hd⟩ := hr i hi; exact ⟨d, fun _ => hd⟩
        · obtain ⟨d, -⟩ := hr 0 (by norm_num); exact ⟨d, fun h => absurd h hi⟩
      choose d hd' using this
      have hop : ∀ i < 4, (gt W T k ℓ h).head (((gt W T k ℓ h).vrot ^[i + 1]) y) =
          e (dartOpp (d i)) := fun i hi => by
        have h1 : ((gt W T k ℓ h).vrot ^[i + 1]) y = (gt W T k ℓ h).vrot (Sum.inl (d i)) := by
          rw [Function.iterate_succ_apply']; exact congrArg _ (hd' i hi)
        exact (congrArg (gt W T k ℓ h).head h1).trans ((ErdosOler.Structure.head_vrot _ _).trans
          ((ErdosOler.Structure.head_next _).trans (op (d i))))
      refine ⟨d, fun i hi => einj ?_, einj ?_, einj ?_, fun i hi => einj ?_⟩
      · exact (tl (d i)).symm.trans ((congrArg (gt W T k ℓ h).tail (hd' i hi)).symm.trans
          (((gt W T k ℓ h).tail_vrot_iterate _ _).trans hy))
      · exact (hd (d 0)).symm.trans ((congrArg (gt W T k ℓ h).head (hd' 0 (by norm_num))).symm.trans h0)
      · exact (hop 3 (by norm_num)).symm.trans h4
      · exact (hop i (by omega)).symm.trans
          ((congrArg (gt W T k ℓ h).head (hd' (i + 1) (by omega))).trans (hd _))
    rcases one_side h W.patch_hex (x := x) dX' ho (by rw [hA]; exact ne_of_eq_of_ne dA (by norm_num))
      (by rw [h4]; exact ne_of_eq_of_ne dB (by norm_num)) with hr | hr
    · exact ⟨A, B, Or.inl ⟨rfl, rfl⟩, read x hx A B hA h4 hr⟩
    · refine ⟨B, A, Or.inr ⟨rfl, rfl⟩, read (((gt W T k ℓ h).vrot ^[4]) x)
        (((gt W T k ℓ h).tail_vrot_iterate _ _).trans hx) B A h4 ?_ fun i hi => ?_⟩
      · rw [← Function.iterate_add_apply]; exact (congrArg _ per).trans hA
      · rw [← Function.iterate_add_apply]; exact hr i hi
  rcases adj with hadj | hadj
  · exact main hAB dA dB reg hadj
  · obtain ⟨a, g, h1, h2⟩ := main hAB.symm dB dA (fun v h1 h2 h3 => reg v h1 h3 h2) hadj
    exact ⟨a, g, h1.symm, h2⟩
end
end ErdosOler.Disk
end
section
namespace ErdosOler.Split
open scoped BigOperators
open Finset OMA.S_wp_erdos_oler_conjecture
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Close1B ErdosOler.Foundations.F1
open ErdosOler.Structure ErdosOler.Disk
lemma pick {n : ℕ} (w : Fin n → ℕ) (h8 : #{v | w v = 8} = 1) (h5 : #{v | w v = 5} = 2)
    (h3 : #{v | w v ≠ 6} = 3) : ∃ x y z, w x = 8 ∧ w y = 5 ∧ w z = 5 ∧ y ≠ z ∧
      ∀ v, v ≠ x → v ≠ y → v ≠ z → w v = 6 := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h8
  obtain ⟨y, z, hyz, hy⟩ := Finset.card_eq_two.mp h5
  have mx : ∀ v, w v = 8 ↔ v = x := fun v => by have := Finset.ext_iff.mp hx v; simpa using this
  have my : ∀ v, w v = 5 ↔ v = y ∨ v = z := fun v => by have := Finset.ext_iff.mp hy v; simpa using this
  have x8 := (mx x).mpr rfl
  have y5 := (my y).mpr (Or.inl rfl)
  have z5 := (my z).mpr (Or.inr rfl)
  refine ⟨x, y, z, x8, y5, z5, hyz, fun v h1 h2 h4 => ?_⟩
  by_contra hv
  have hs : ({v, x, y, z} : Finset (Fin n)) ⊆ univ.filter fun v => w v ≠ 6 := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases ha with rfl | rfl | rfl | rfl
    · exact hv
    all_goals omega
  have hxy : x ≠ y := fun h => by rw [h] at x8; omega
  have hxz : x ≠ z := fun h => by rw [h] at x8; omega
  have hc := Finset.card_le_card hs
  rw [h3, Finset.card_insert_of_notMem (by simp [h1, h2, h4]),
    Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz] at hc
  omega
lemma gdart {n : ℕ} {F : Finset (Tri n)} {x y z : Fin n} :
    ((x, y, z) ∈ F ∨ (y, z, x) ∈ F ∨ (z, x, y) ∈ F) ↔
      ∃ d : FaceDart F, dartTail d = x ∧ dartHead d = y ∧ dartOpp d = z := by
  constructor
  · rintro (h | h | h)
    · exact ⟨(⟨_, h⟩, 0), rfl, rfl, rfl⟩
    · exact ⟨(⟨_, h⟩, 2), rfl, rfl, rfl⟩
    · exact ⟨(⟨_, h⟩, 1), rfl, rfl, rfl⟩
  · rintro ⟨⟨⟨⟨a, b, c⟩, h⟩, i⟩, rfl, rfl, rfl⟩
    fin_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
set_option maxHeartbeats 1600000 in
theorem fanBack {k n s : ℕ} [NeZero (s * k)] {q : Fin n → ℂ} {c : ZMod (s * k) → Fin n} {r : ℂ}
    {o : ZMod (s * k) → ℂ} {u : ZMod (s * k) → ℝ} {F : Finset (Fin n × Fin n × Fin n)}
    (hData : Data k n s q c r o u F) :
      let w := fun v => #{t ∈ F | v = t.1 ∨ v = t.2.1 ∨ v = t.2.2} +
        ∑ i with c (i + 1) = v, (3 + (jf k s (i + 1) + 6 - jf k s i) % 6);
      #{v|w v=8}=1 → #{v|w v=5}=2 → #{v|w v≠6}=3 →
      let G x y z := (x, y, z) ∈ F ∨ (y, z, x) ∈ F ∨ (z, x, y) ∈ F
      (∃ x a y, w x = 8 ∧ w a = 5 ∧ (G x a y ∨ G a x y)) →
      ∃ x a b d e g, w x = 8 ∧ w a = 5 ∧ w g = 5 ∧ a ≠ g ∧ #{v|w v≠6}=3 ∧
        G x a b ∧ G x b d ∧ G x d e ∧ G x e g := by
  intro w eight five rare G₀ bud
  classical
  obtain ⟨hk, hs, hr, hcinj, hsep, hlink, hlen, hE, hF, hdisj, hNM, hused, hcard⟩ := hData
  have hs' : s = 3 ∨ s = 4 := hs.imp And.left And.left
  have hk0 : 0 < k := by omega
  have hm : 9 ≤ s * k := Nat.mul_le_mul (show 3 ≤ s by omega) hk
  have : Fact (1 < s * k) := ⟨by omega⟩
  set Q : Fin n → P2 := fun x => pl (q x) with hQ
  have hQsep : ∀ x y, x ≠ y → 1 ≤ dist (Q x) (Q y) := fun x y h => by
    simp only [hQ, dist_pl]; exact hsep x y h
  have hQinj : Function.Injective Q := fun x y h => by
    by_contra hne
    have := hQsep x y hne
    rw [h, dist_self] at this
    linarith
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
  have hcirc : ∀ t ∈ F, ∃ (O : P2) (ρ : ℝ), ρ < 1 ∧ normSq2 (Q t.1 - O) = ρ ∧
      normSq2 (Q t.2.1 - O) = ρ ∧ normSq2 (Q t.2.2 - O) = ρ ∧ ∀ x, ρ ≤ normSq2 (Q x - O) := by
    intro t ht
    obtain ⟨_, _, _, z, R, hR, h1, h2, h3, h4⟩ := hF t ht
    have hR0 : 0 ≤ R := h1 ▸ dist_nonneg
    have key : ∀ x, normSq2 (Q x - pl z) = dist (q x) z ^ 2 := fun x => by
      rw [normSq2_sub_eq_dist_sq]; simp only [hQ, dist_pl]
    refine ⟨pl z, R ^ 2, by nlinarith, by rw [key, h1], by rw [key, h2], by rw [key, h3],
      fun x => ?_⟩
    rw [key]
    exact pow_le_pow_left₀ hR0 (h4 x) 2
  have horient : ∀ t ∈ F, 0 < det2 (Q t.2.1 - Q t.1) (Q t.2.2 - Q t.1) := fun t ht => by
    rw [← im_eq_det]
    exact (hF t ht).2.2.1
  have hempty : ∀ t ∈ F, ∀ x : Fin n, circumradiusSq (Q t.1) (Q t.2.1) (Q t.2.2) ≤
      normSq2 (Q x - circumcenter (Q t.1) (Q t.2.1) (Q t.2.2)) := by
    intro t ht x
    obtain ⟨O, ρ, _, hA, hB, hC, hx⟩ := hcirc t ht
    obtain ⟨e1, e2⟩ := circ_eq (horient t ht).ne' hA hB hC
    rw [e1, e2]
    exact hx x
  set B : Finset (Fin n × Fin n) := Finset.univ.image fun i => (c i, c (i + 1)) with hB
  have hNfilter : ∀ x y : Fin n, (F.filter fun t => (x, y) ∈ triEdges t) =
      F.filter fun t => (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] := fun x y =>
    Finset.filter_congr fun t _ => by simp [triEdges]
  have hMint : ∀ x y : Fin n, (x, y) ∉ B → #{i : ZMod (s * k) | x = c i ∧ y = c (i + 1)} = 0 := by
    intro x y h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro i _ ⟨rfl, rfl⟩
    exact h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have h2ne : (1 : ZMod (s * k)) + 1 ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod (s * k)) = 0 := by rw [← h]; norm_num
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).mp h2)
    omega
  have hV : IsValidTri Q B F := by
    refine
      { canon := fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩
        orient := horient
        disj := ?_
        edge_le_one := fun e => by rw [hNfilter e.1 e.2]; exact (hNM e.1 e.2).1
        edge_bdry := ?_
        edge_int := ?_ }
    · rintro t1 h1 t2 h2 hne pt ⟨a1, a2⟩
      obtain ⟨z, rfl⟩ := pl_surj pt
      have hd := hdisj h1 h2 hne
      refine Set.disjoint_left.mp (show Disjoint _ _ from hd) (?_ : z ∈ _) ?_
      · simp only [openTriPt, hQ, ← im_eq_det] at a1; exact a1
      · simp only [openTriPt, hQ, ← im_eq_det] at a2; exact a2
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      have hM1 : #{j : ZMod (s * k) | c i = c j ∧ c (i + 1) = c (j + 1)} = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨i, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, fun j hj => ?_⟩⟩
        exact (hcinj (Finset.mem_filter.mp hj).2.1).symm
      have hM0 : #{j : ZMod (s * k) | c (i + 1) = c j ∧ c i = c (j + 1)} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro j _ ⟨a1, a2⟩
        have e1 := hcinj a1
        have e2 := hcinj a2
        rw [← e1] at e2
        refine h2ne (add_left_cancel (a := i) ?_)
        rw [add_zero, ← add_assoc]
        exact e2.symm
      have h1 := hNM (c i) (c (i + 1))
      have h2 := (hNM (c (i + 1)) (c i)).1
      dsimp only at h1 h2
      rw [hM1, hM0] at h1
      change (F.filter fun t => (c i, c (i + 1)) ∈ triEdges t).card = 1 ∧
        (F.filter fun t => (c (i + 1), c i) ∈ triEdges t).card = 0
      rw [hNfilter, hNfilter]
      omega
    · intro e he he'
      have h1 := (hNM e.1 e.2).2
      dsimp only at h1
      rw [hMint e.1 e.2 he, hMint e.2 e.1 he'] at h1
      change (F.filter fun t => (e.1, e.2) ∈ triEdges t).card =
        (F.filter fun t => (e.2, e.1) ∈ triEdges t).card
      rw [hNfilter, hNfilter]
      omega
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
          unfold jf
          linarith
        · right; right
          rw [← im_eq_det]
          exact h
      A0 := A0, p0 := p0, hp0 := rfl, hA0 := rfl, p0_le := p0_le, hE0_lt := hE0 }
  have hused' : ∀ v : Fin n, ∃ d : FaceDart F, dartTail d = v := by
    intro v
    obtain ⟨t, ht, h | h | h⟩ := hused v
    · exact ⟨(⟨t, ht⟩, 0), h.symm⟩
    · exact ⟨(⟨t, ht⟩, 1), h.symm⟩
    · exact ⟨(⟨t, ht⟩, 2), h.symm⟩
  let T : Tiling W :=
    { F := F, hV := hV, hempty := hempty
      hDel := fun h1 h2 a b e1 e2 => delaunay_of_empty hV hcirc h1 h2 e1 e2
      hused := hused', hcard := hcard
      hR := fun t ht => by
        obtain ⟨O, ρ, hρ, hA, hB, hC, _⟩ := hcirc t ht
        exact (circ_eq (horient t ht).ne' hA hB hC).2.trans_lt hρ }
  have hfd : ∀ x : Fin n, faceDeg W T x =
      #{t ∈ F | x = t.1 ∨ x = t.2.1 ∨ x = t.2.2} := fun x => card_darts_at hV x
  have hw : ∀ x : Fin n, faceDeg W T x + ∑ i : ZMod (s * k) with c (i + 1) = x, (3 + turn i) =
      #{t ∈ F | x = t.1 ∨ x = t.2.1 ∨ x = t.2.2} +
        ∑ i with c (i + 1) = x, (3 + (jf k s (i + 1) + 6 - jf k s i) % 6) := fun x => by
    rw [hfd x]
  let P := (seamOf W T 0 0).toDelaunaySeamData.phys
  let rot := rotationTransitive (s*k) W T 0 0
  let G := gt W T 0 0 rot
  let N := coreVOf W T 0 0
  let f : Fin n → P.GluedV := fun v => P.embedV v
  have dv (v : Fin n) : G.deg (f v) = w v := (deg_embedV W T 0 0 degrees rot v).trans (hw v)
  have conn : IsConnected G := gluedConnected _ W T 0 0 rot
  have reg (v) (hv : v ∉ N) : G.defect v = 0 := by
    have h : G.deg v = 6 := (degrees _ W T 0 0 rot).2.2.1 v hv
    simp [DartTriangulation.defect,h]
  have tot : ∑ v ∈ N,G.defect v = 0 := defectSum degrees _ W T 0 0 rot
  have src (v) (hv : v ∈ N) : ∃ x, f x = v := by
    change v ∈ coreVOf W T 0 0 at hv
    rw [coreV_eq_image W T 0 0] at hv
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp hv
    exact ⟨x,he⟩
  obtain ⟨X, A, B, wX, wA, wB, hAB, w6⟩ := pick w eight five rare
  have reg6 : ∀ v, v ≠ f X → v ≠ f A → v ≠ f B → G.deg v = 6 := fun v h1 h2 h3 => by
    by_cases hv : v ∈ N
    · obtain ⟨x, rfl⟩ := src v hv
      exact (dv x).trans (w6 x (fun h => h1 (h ▸ rfl)) (fun h => h2 (h ▸ rfl)) fun h => h3 (h ▸ rfl))
    · exact (degrees _ W T 0 0 rot).2.2.1 v hv
  have wne : ∀ {x y}, w x = 8 → w y = 5 → x ≠ y := fun h1 h2 h => by rw [h] at h1; omega
  have face : ∀ d : FaceDart T.F, G.Adj (f (dartTail d)) (f (dartHead d)) := fun d =>
    ⟨Sum.inl d, rfl, head_inl W T 0 0 rot d⟩
  have sy : ∀ {a b}, G.Adj a b → G.Adj b a := fun ⟨d, h1, h2⟩ =>
    ⟨G.rev d, h2, (G.head_rev d).trans h1⟩
  have hedge : G.Adj (f X) (f A) ∨ G.Adj (f X) (f B) := by
    obtain ⟨x, a, y, hx, ha, hg'⟩ := bud
    have hadj : G.Adj (f x) (f a) := by
      rcases hg' with hg' | hg'
      · obtain ⟨d, rfl, rfl, -⟩ := gdart.mp hg'; exact face d
      · obtain ⟨d, rfl, rfl, -⟩ := gdart.mp hg'; exact sy (face d)
    have ex : x = X := by
      by_contra h1
      by_cases h2 : x = A
      · rw [h2] at hx; omega
      by_cases h3 : x = B
      · rw [h3] at hx; omega
      · have := w6 x h1 h2 h3; omega
    subst ex
    by_cases h2 : a = A
    · exact Or.inl (h2 ▸ hadj)
    by_cases h3 : a = B
    · exact Or.inr (h3 ▸ hadj)
    · by_cases h1 : a = x
      · rw [h1] at ha; omega
      · have := w6 a h1 h2 h3; omega
  obtain ⟨a, g', hag, d, d0, d1, d2, d3⟩ := fan_tiling W T 0 0 rot (X := X) (A := A) (B := B) hAB
    ((dv X).trans wX) ((dv A).trans wA) ((dv B).trans wB) reg6
    (closes_glued P rot conn N reg tot) conn hedge
  have hab : w a = 5 ∧ w g' = 5 ∧ a ≠ g' := by
    rcases hag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨wA, wB, hAB⟩
    · exact ⟨wB, wA, hAB.symm⟩
  refine ⟨X, a, dartHead (d 1), dartHead (d 2), dartHead (d 3), g', wX, hab.1, hab.2.1, hab.2.2,
    rare, gdart.mpr ⟨d 0, d0 0 (by norm_num), d1, d3 0 (by norm_num)⟩,
    gdart.mpr ⟨d 1, d0 1 (by norm_num), rfl, d3 1 (by norm_num)⟩,
    gdart.mpr ⟨d 2, d0 2 (by norm_num), rfl, d3 2 (by norm_num)⟩,
    gdart.mpr ⟨d 3, d0 3 (by norm_num), rfl, d2⟩⟩
end ErdosOler.Split
end
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro k n s inst q c r o u F D T j e N M h l w a G ⟨eight,five,rare,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,cover,euler⟩ bud
  have hused : ∀ v, ∃ t ∈ F, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro v
    obtain ⟨x, y, h | h | h⟩ := cover v
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr (Or.inr rfl)⟩
    · exact ⟨_, h, Or.inr (Or.inl rfl)⟩
  exact ErdosOler.Split.fanBack (show ErdosOler.Split.Data k n s q c r o u F from
    ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,hused,euler⟩) eight five rare bud
