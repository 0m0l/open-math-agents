import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib
/-!
# Points of degree 8 and 7 at distance at most two

From drdedge's Claude Code-assisted formalization based on Wang, Yue and
Zeng, arXiv:2612.21789v1 (withdrawn). The underlying plane geometry comes
from open-math-agents PR #269695. Extraction and transfer by Codex (gpt-6);
split into smaller steps by Claude Code (claude-opus-5-6).
-/
/- Extracted from drdedge/erdos-oler-lean (Claude Code, claude-opus-5-6).
Adapted by Codex (gpt-6) for the adjacent 7–7–4 case, and from there by Claude Code
(claude-opus-5-6) for the whole 7–7–4 case and then for one point each of degree 9, 5 and 4. -/
/-!
# Erdős–Oler, one circle fewer: one point each of degree 9, 5 and 4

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

/- The surface glued from unit triangles is flat apart from the three exceptional points. Cut it
along a tree joining them and develop it onto the lattice. Along each leg the two sides differ by
the rotation about its end, so the signed area swept by the legs is a multiple of four. The
vacancy of six darts makes the same sum -2, which is absurd.
The weighted inequality is not used. -/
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
lemma rot_add (j k : ZMod 6) : rot (j + k) = rot j * rot k := by
  fin_cases j <;> fin_cases k <;> decide
lemma rot_add_three (k : ZMod 6) : rot (k + 3) = -rot k := by
  fin_cases k <;> decide
lemma rot_neg_mul (k : ZMod 6) : rot (-k) * rot k = 1 := by
  rw [← rot_add, neg_add_cancel, rot_zero]
lemma rot_mul_neg (k : ZMod 6) : rot k * rot (-k) = 1 := by
  rw [mul_comm, rot_neg_mul]
lemma rot_triangle_sum (k : ZMod 6) : rot k + rot (k + 2) + rot (k + 4) = 0 := by
  fin_cases k <;> decide
def normSq (z : Eisenstein) : ℤ :=
  z.re ^ 2 + z.re * z.im + z.im ^ 2
@[simp] lemma normSq_zero : normSq 0 = 0 := rfl
@[simp] lemma normSq_one : normSq 1 = 1 := rfl
@[simp] lemma normSq_neg (z : Eisenstein) : normSq (-z) = normSq z := by
  simp [normSq]
@[simp] lemma normSq_rot (k : ZMod 6) : (rot k).normSq = 1 := by
  fin_cases k <;> decide
def det (u v : Eisenstein) : ℤ :=
  u.re * v.im - u.im * v.re
@[simp] lemma det_self (u : Eisenstein) : det u u = 0 := by simp [det]; ring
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
open ErdosOler.M2 ErdosOler.M4
section Forms
variable {V D : Type*} {T : DartTriangulation V D}
lemma finsum_perm (σ : Equiv.Perm D) (g : D → ℤ) : ∑ᶠ d, g (σ d) = ∑ᶠ d, g d :=
  finsum_comp_equiv σ
lemma pairing_zero (hE : Exact T) {c η : D → ℤ} (hc : (Function.support c).Finite)
    (hanti : ∀ d, c (T.rev d) = -c d) (hdiv : ∀ v, ∑ d ∈ T.dartFiber v, c d = 0)
    (hη : ∀ d, η (T.rev d) = -η d)
    (hface : ∀ d, η d + η (T.fnext d) + η (T.fnext (T.fnext d)) = 0) :
    ∑ᶠ d, c d * η d = 0 := by
  obtain ⟨h, hfin, hf, hr⟩ := hE c hc hanti hdiv
  have fin1 : ∀ g : D → ℤ, (Function.support fun d => h d * g d).Finite := fun g =>
    hfin.subset fun d hd => left_ne_zero_of_mul hd
  have h1 : ∑ᶠ d, h d * η d = 0 := by
    have e1 : ∑ᶠ d, h d * η (T.fnext d) = ∑ᶠ d, h d * η d := by
      rw [← finsum_perm T.fnext fun d => h d * η d]
      simp only [hf]
    have e2 : ∑ᶠ d, h d * η (T.fnext (T.fnext d)) = ∑ᶠ d, h d * η d := by
      rw [← e1, ← finsum_perm T.fnext fun d => h d * η (T.fnext d)]
      simp only [hf]
    have e3 : ∑ᶠ d, (h d * η d + h d * η (T.fnext d) + h d * η (T.fnext (T.fnext d))) = 0 := by
      rw [← finsum_zero (α := D)]
      refine finsum_congr fun d => ?_
      rw [← mul_add, ← mul_add, hface, mul_zero]
    have f12 : (Function.support fun d => h d * η d + h d * η (T.fnext d)).Finite :=
      hfin.subset fun d hd h0 => hd (by simp only [h0, zero_mul, add_zero])
    rw [finsum_add_distrib f12 (fin1 fun d => η (T.fnext (T.fnext d))),
      finsum_add_distrib (fin1 η) (fin1 fun d => η (T.fnext d)), e1, e2] at e3
    omega
  have h2 : ∑ᶠ d, h (T.rev d) * η d = 0 := by
    have : ∑ᶠ d, h (T.rev d) * η d = ∑ᶠ d, -(h d * η d) := by
      rw [← finsum_perm T.rev fun d => h (T.rev d) * η d]
      refine finsum_congr fun d => ?_
      rw [T.rev_rev, hη, mul_neg]
    rw [this, finsum_neg_distrib, h1, neg_zero]
  have h3 : ∀ d, h (T.rev d) * η d = h d * η d + c d * η d := fun d => by rw [hr, add_mul]
  rw [finsum_congr h3, finsum_add_distrib (fin1 _) (hc.subset fun d hd => left_ne_zero_of_mul hd),
    h1, zero_add] at h2
  exact h2
inductive Reach [DecidableEq D] (T : DartTriangulation V D) (η : D → ℤ) (v₀ : V) :
    V → ℤ → (D → ℤ) → Prop
  | base : Reach T η v₀ v₀ 0 fun _ => 0
  | step {v : V} {h : ℤ} {c : D → ℤ} (d : D) (hd : T.tail d = v) : Reach T η v₀ v h c →
      Reach T η v₀ (T.head d) (h + η d) fun x => c x + Course.single T d x
lemma single_support [DecidableEq D] (x : D) :
    (Function.support (Course.single T x)).Finite :=
  (Set.toFinite {x, T.rev x}).subset fun d hd => by
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    refine hd ?_
    unfold Course.single
    rw [if_neg h.1, if_neg h.2, sub_zero]
lemma single_pair [DecidableEq D] {η : D → ℤ} (hη : ∀ d, η (T.rev d) = -η d) (x : D) :
    ∑ᶠ d, Course.single T x d * η d = 2 * η x := by
  have h : (Function.support fun d => Course.single T x d * η d) ⊆ (({x, T.rev x} : Finset D) : Set D) :=
    fun d hd => by
      by_contra h
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at h
      refine hd ?_
      unfold Course.single
      simp only [if_neg h.1, if_neg h.2, sub_zero, zero_mul]
  rw [finsum_eq_sum_of_support_subset _ h, Finset.sum_pair (T.rev_ne x).symm]
  unfold Course.single
  rw [if_pos rfl, if_neg (T.rev_ne x).symm, if_neg (T.rev_ne x), if_pos rfl, hη]
  ring
lemma Reach.facts [DecidableEq V] [DecidableEq D] {η : D → ℤ} (hη : ∀ d, η (T.rev d) = -η d)
    {v₀ v : V} {h : ℤ} {c : D → ℤ} (hR : Reach T η v₀ v h c) :
    (Function.support c).Finite ∧ (∀ d, c (T.rev d) = -c d) ∧
      (∀ w, ∑ d ∈ T.dartFiber w, c d = (if v₀ = w then 1 else 0) - (if v = w then 1 else 0)) ∧
      ∑ᶠ d, c d * η d = 2 * h := by
  induction hR with
  | base => refine ⟨by simp, by simp, fun w => by simp, by simp⟩
  | @step v h c d hd _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨(h1.union (single_support d)).subset (Function.support_add _ _), fun x => ?_,
      fun w => ?_, ?_⟩
    · dsimp only; rw [h2, single_rev]; ring
    · rw [Finset.sum_add_distrib, h3, fiber_single, hd]; ring
    · simp only [add_mul]
      rw [finsum_add_distrib (h1.subset fun d hd => left_ne_zero_of_mul hd)
        ((single_support d).subset fun d hd => left_ne_zero_of_mul hd), h4, single_pair hη]
      ring
theorem exists_height (hE : Exact T) (hc : IsConnected T) {η : D → ℤ}
    (hη : ∀ d, η (T.rev d) = -η d)
    (hface : ∀ d, η d + η (T.fnext d) + η (T.fnext (T.fnext d)) = 0) :
    ∃ H : V → ℤ, ∀ d, H (T.head d) = H (T.tail d) + η d := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨fun _ => 0, fun d => (hV.false (T.tail d)).elim⟩
  have hex : ∀ v, ∃ h c, Reach T η v₀ v h c := fun v => by
    induction hc v₀ v with
    | refl => exact ⟨_, _, Reach.base⟩
    | tail _ h ih =>
      obtain ⟨a, c, ih⟩ := ih
      obtain ⟨d, hd, rfl⟩ := h
      exact ⟨_, _, Reach.step d hd ih⟩
  have huniq : ∀ v h c h' c', Reach T η v₀ v h c → Reach T η v₀ v h' c' → h = h' := by
    intro v h c h' c' h1 h2
    obtain ⟨a1, a2, a3, a4⟩ := h1.facts hη
    obtain ⟨b1, b2, b3, b4⟩ := h2.facts hη
    have h3 := pairing_zero hE (c := fun d => c d - c' d)
      ((a1.union b1).subset (Function.support_sub _ _)) (fun d => by rw [a2, b2]; ring)
      (fun w => by rw [Finset.sum_sub_distrib, a3, b3, sub_self]) hη hface
    simp only [sub_mul] at h3
    rw [finsum_sub_distrib (a1.subset fun d hd => left_ne_zero_of_mul hd)
      (b1.subset fun d hd => left_ne_zero_of_mul hd), a4, b4] at h3
    omega
  choose H c hH using hex
  exact ⟨H, fun d => huniq _ _ _ _ _ (hH _) (Reach.step d rfl (hH _))⟩
end Forms
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
structure Dev {V D : Type*} (T : DartTriangulation V D) (S : Finset D) (φ : D → LDart) :
    Prop where
  fnext : ∀ d, φ (T.fnext d) = stdFnext (φ d)
  rev : ∀ d, d ∉ S → φ (T.rev d) = stdRev (φ d)
  symm : ∀ d ∈ S, T.rev d ∈ S
def Counts {V D : Type*} (T : DartTriangulation V D) : Prop :=
  ∀ (S : Finset D) (φ : D → LDart), Dev T S φ →
    (∀ l, {d | φ d = l}.Finite) ∧ ∃ F₀ : Finset LDart, (∀ l, l ∉ F₀ → {d | φ d = l}.ncard = 1) ∧
      ∀ F : Finset LDart, F₀ ⊆ F → ∑ l ∈ F, {d | φ d = l}.ncard + 6 = F.card
section Glued
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  (P : PhysicalDisk V_phys D_phys)
  (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
    ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
def isom (c : ZMod 6) (t : Eisenstein) : LDart ≃ LDart where
  toFun p := (Eisenstein.rot c * p.1 + t, p.2 + c)
  invFun p := (Eisenstein.rot (-c) * (p.1 - t), p.2 - c)
  left_inv p := by
    refine Prod.ext ?_ (add_sub_cancel_right _ _)
    change Eisenstein.rot (-c) * (Eisenstein.rot c * p.1 + t - t) = p.1
    rw [add_sub_cancel_right, ← mul_assoc, Eisenstein.rot_neg_mul, one_mul]
  right_inv p := by
    refine Prod.ext ?_ (sub_add_cancel _ _)
    change Eisenstein.rot c * (Eisenstein.rot (-c) * (p.1 - t)) + t = p.1
    rw [← mul_assoc, Eisenstein.rot_mul_neg, one_mul, sub_add_cancel]
lemma isom_fnext (c : ZMod 6) (t : Eisenstein) (p : LDart) :
    isom c t (stdFnext p) = stdFnext (isom c t p) := by
  refine Prod.ext ?_ ?_
  · change Eisenstein.rot c * (p.1 + Eisenstein.rot p.2) + t =
      Eisenstein.rot c * p.1 + t + Eisenstein.rot (p.2 + c)
    rw [Eisenstein.rot_add]; ring
  · change p.2 + 2 + c = p.2 + c + 2; ring
lemma isom_rev (c : ZMod 6) (t : Eisenstein) (p : LDart) :
    isom c t (stdRev p) = stdRev (isom c t p) := by
  refine Prod.ext ?_ ?_
  · change Eisenstein.rot c * (p.1 + Eisenstein.rot p.2) + t =
      Eisenstein.rot c * p.1 + t + Eisenstein.rot (p.2 + c)
    rw [Eisenstein.rot_add]; ring
  · change p.2 + 3 + c = p.2 + c + 3; ring
lemma dev_far (hcon : IsConnected ((PhysicalDisk.gluedTriangulation P hvrot))) {S : Finset P.GluedD} {φ : P.GluedD → LDart}
    (h : Dev ((PhysicalDisk.gluedTriangulation P hvrot)) S φ) (hS : ∀ d ∈ S, d ∈ liftD P (boxN P.threshold)) :
    ∃ c t, ∀ p (hp : p ∉ P.patchDarts), p ∉ boxI P.threshold →
      φ (Sum.inr ⟨p, hp⟩) = isom c t p := by
  classical
  let R := P.threshold
  let q₀ : LDart := (⟨-(R : ℤ) - 1, -(R : ℤ) - 1⟩, 0)
  have hq₀M : q₀ ∈ boxM R := boxM_dir0.mpr (by omega)
  have hq₀I : q₀ ∉ boxI R := fun h => by have := boxI_dir0.mp h; omega
  have hq₀ : q₀ ∉ P.patchDarts := fun h => hq₀I (patch_boxI h)
  set c := (φ (Sum.inr ⟨q₀, hq₀⟩)).2 with hc
  set t := (φ (Sum.inr ⟨q₀, hq₀⟩)).1 - Eisenstein.rot c * q₀.1 with ht
  let Q : LDart → Prop := fun p => ∀ h : p ∉ P.patchDarts, φ (Sum.inr ⟨p, h⟩) = isom c t p
  have hfn : ∀ d, φ (P.gluedFnext d) = stdFnext (φ d) := h.fnext
  have stepf : ∀ p, Q p → Q (stdFnext p) := fun p hQ hp => by
    have hp' : p ∉ P.patchDarts := fun h' => hp (P.patch_fnext p h')
    refine (hfn (Sum.inr ⟨p, hp'⟩)).trans ?_
    rw [hQ hp', isom_fnext]
  have hrev : ∀ p (hp : p ∉ P.patchDarts) (hr : stdRev p ∉ P.patchDarts), p ∉ boxN R →
      φ (Sum.inr ⟨stdRev p, hr⟩) = stdRev (φ (Sum.inr ⟨p, hp⟩)) := fun p hp hr hf => by
    have := h.rev (Sum.inr ⟨p, hp⟩) fun h' => hf ((inr_mem_liftD hp).mp (hS _ h'))
    rwa [show ((PhysicalDisk.gluedTriangulation P hvrot)).rev (Sum.inr ⟨p, hp⟩) = Sum.inr ⟨stdRev p, hr⟩ from gluedRev_inr hp hr] at this
  have hQ : RingRel R Q := by
    refine ⟨fun p => ⟨stepf p, fun h => ?_⟩, fun p hf hI => ?_⟩
    · have := stepf _ (stepf _ h)
      rwa [show stdFnext (stdFnext (stdFnext p)) = p from stdLattice.fnext_cube p] at this
    · have hp : p ∉ P.patchDarts := fun h => hf (patch_boxN h)
      have hr := stdRev_far hf
      have h1 := hrev p hp hr hf
      constructor
      · intro h _
        have h2 := h hr
        rw [h1, isom_rev] at h2
        exact stdRev.injective h2
      · intro h _
        rw [h1, h hp, isom_rev]
  have hring : ∀ p, p ∈ boxM R → p ∉ boxI R → Q p := fun p hM hI =>
    (ring_link hQ p hM hI).mpr fun _ => Prod.ext
      (by change _ = Eisenstein.rot c * q₀.1 + t; rw [ht]; ring)
      (by change c = 0 + c; ring)
  let G : P.GluedD → LDart := fun d => if d ∈ liftD P (boxM R) then φ d else
    Sum.elim (fun _ => φ d) (fun p => isom c t p.1) d
  have hval : ∀ q (hq : q ∉ P.patchDarts), q ∉ boxI R → G (Sum.inr ⟨q, hq⟩) = isom c t q :=
    fun q hq hI => by
      change (if _ then _ else _) = _
      split_ifs with hm
      · exact hring q ((inr_mem_liftD hq).mp hm) hI hq
      · rfl
  have hGf : ∀ d, G (P.gluedFnext d) = stdFnext (G d) := by
    intro d
    by_cases h : d ∈ liftD P (boxM R)
    · change (if _ then _ else _) = stdFnext (if _ then _ else _)
      rw [if_pos (liftM_fnext P d h), if_pos h]; exact hfn d
    · have h' := notMem_of_invariant (σ := P.gluedFnext) (liftM_fnext P) h
      change (if _ then _ else _) = stdFnext (if _ then _ else _)
      rw [if_neg h', if_neg h]
      rcases d with d | ⟨p, hp⟩
      · exact absurd (inl_mem_liftD d) h
      · exact isom_fnext c t p
  have hagree : ∀ d, G d = φ d := by
    have hr : ∀ d, G d = φ d → G (P.gluedRev d) = φ (P.gluedRev d) := fun d hd => by
      by_cases h' : d ∈ liftD P (boxI R)
      · obtain ⟨-, h2⟩ := (mem_liftI_iff d).mp h'
        exact if_pos h2
      · obtain ⟨p, hp, hr, rfl, e, h1, h2⟩ := far_edge h'
        rw [inr_mem_liftD] at h'
        have h3 : stdRev p ∉ boxI R := fun h3 => h' (by
          have := boxI_rev h3; rwa [stdRev_stdRev] at this)
        rw [e, hval _ hr h3, hrev p hp hr h1, ← hd, hval _ hp h', isom_rev]
    refine hcon.all_darts (Q := fun d => G d = φ d) (fun d hd => ?_) hr
      (d₀ := Sum.inr ⟨q₀, hq₀⟩) (if_pos ((inr_mem_liftD hq₀).mpr hq₀M))
    rw [DartTriangulation.vrot_apply, DartTriangulation.fnext_symm_eq]
    refine hr _ ?_
    change G (P.gluedFnext (P.gluedFnext d)) = φ (P.gluedFnext (P.gluedFnext d))
    rw [hGf, hGf, hd, hfn, hfn]
  exact ⟨c, t, fun p hp hI => (hagree _).symm.trans (hval p hp hI)⟩
lemma counts_near (hcon : IsConnected ((PhysicalDisk.gluedTriangulation P hvrot))) {S : Finset P.GluedD} {φ : P.GluedD → LDart}
    (h : Dev ((PhysicalDisk.gluedTriangulation P hvrot)) S φ) (hS : ∀ d ∈ S, d ∈ liftD P (boxN P.threshold)) :
    (∀ l, {d | φ d = l}.Finite) ∧ ∃ F₀ : Finset LDart, (∀ l, l ∉ F₀ → {d | φ d = l}.ncard = 1) ∧
      ∀ F : Finset LDart, F₀ ⊆ F → ∑ l ∈ F, {d | φ d = l}.ncard + 6 = F.card := by
  classical
  obtain ⟨c, t, hφ⟩ := dev_far P hvrot hcon h hS
  let R := P.threshold
  let g := isom c t
  have far : ∀ d, d ∉ liftD P (boxM R) → ∃ p, ∃ hp : p ∉ P.patchDarts, p ∉ boxM R ∧
      d = Sum.inr ⟨p, hp⟩ ∧ φ d = g p := by
    rintro (d | ⟨p, hp⟩) hd
    · exact absurd (inl_mem_liftD d) hd
    · rw [inr_mem_liftD] at hd
      exact ⟨p, hp, hd, rfl, hφ p hp fun h => hd ((mem_boxI_iff p).mp h).1⟩
  have hF₀ : ∀ l, l ∉ (liftD P (boxM R)).image φ ∪ (boxM R).image g →
      {d | φ d = l}.ncard = 1 := by
    intro l hl
    rw [Finset.mem_union, not_or] at hl
    have hp : g.symm l ∉ boxM R := fun h =>
      hl.2 (Finset.mem_image.mpr ⟨_, h, g.apply_symm_apply l⟩)
    have hp' : g.symm l ∉ P.patchDarts := fun h => hp (patch_boxM h)
    refine Set.ncard_eq_one.mpr ⟨Sum.inr ⟨_, hp'⟩, ?_⟩
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hd
      by_cases hM : d ∈ liftD P (boxM R)
      · exact (hl.1 (Finset.mem_image.mpr ⟨d, hM, hd⟩)).elim
      · obtain ⟨p, h1, -, rfl, h2⟩ := far d hM
        have : p = g.symm l := by rw [← hd, h2, g.symm_apply_apply]
        subst this; rfl
    · rintro rfl
      exact (hφ _ hp' fun h => hp ((mem_boxI_iff _).mp h).1).trans (g.apply_symm_apply l)
  refine ⟨fun l => ?_, _, hF₀, fun F hF => ?_⟩
  · refine ((liftD P (boxM R)).finite_toSet.union (Set.Subsingleton.finite
      (s := {d | φ d = l ∧ d ∉ liftD P (boxM R)}) ?_)).subset fun d hd => ?_
    · rintro d ⟨h1, h2⟩ e ⟨h3, h4⟩
      obtain ⟨p, h5, -, rfl, h6⟩ := far d h2
      obtain ⟨q, h7, -, rfl, h8⟩ := far e h4
      have : p = q := g.injective (by rw [← h6, ← h8, h1, h3])
      subst this; rfl
    · by_cases hM : d ∈ liftD P (boxM R)
      · exact Or.inl hM
      · exact Or.inr ⟨hd, hM⟩
  · let E := F.image g.symm
    have hE : ∀ p, p ∈ E ↔ g p ∈ F := fun p => by
      simp only [E, Finset.mem_image]
      exact ⟨fun ⟨l, h1, h2⟩ => by rwa [← h2, g.apply_symm_apply],
        fun h => ⟨_, h, g.symm_apply_apply p⟩⟩
    have hME : boxM R ⊆ E := fun p hp => (hE p).mpr
      (hF (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
    have hmem : ∀ d, d ∈ liftD P E ↔ φ d ∈ F := by
      intro d
      by_cases hM : d ∈ liftD P (boxM R)
      · refine iff_of_true ?_ (hF (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hM)))
        rcases d with d | ⟨p, hp⟩
        · exact inl_mem_liftD d
        · rw [inr_mem_liftD] at hM ⊢; exact hME hM
      · obtain ⟨p, hp, -, rfl, h2⟩ := far d hM
        rw [inr_mem_liftD, hE, h2]
    have h1 := liftD_card (P := P) (S := E) (patch_boxM.trans hME)
    have h2 := Finset.card_eq_sum_card_fiberwise (f := φ) (s := liftD P E) (t := F)
      fun d hd => (hmem d).mp hd
    rw [Finset.card_image_of_injective _ g.symm.injective, h2] at h1
    rw [← h1]
    refine congrArg (· + 6) (Finset.sum_congr rfl fun l hl => ?_)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext d
    simp only [Set.mem_ofPred_eq, Finset.coe_filter]
    exact ⟨fun h => ⟨(hmem d).mpr (h ▸ hl), h⟩, fun h => h.2⟩
include hvrot in
theorem counts_glued (hcon : IsConnected ((PhysicalDisk.gluedTriangulation P hvrot))) : Counts ((PhysicalDisk.gluedTriangulation P hvrot)) := by
  classical
  intro S φ h
  obtain ⟨R, hR, hbox⟩ := exists_box P S
  obtain ⟨hv', he⟩ := enlarge_tri P hvrot R hR
  have hcon' : IsConnected ((enlarge P R hR).gluedTriangulation hv') := he ▸ hcon
  have h' : Dev ((enlarge P R hR).gluedTriangulation hv') S φ := he ▸ h
  exact counts_near (enlarge P R hR) hv' hcon' h' hbox
end Glued
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
variable {V D : Type*} {T : DartTriangulation V D}
variable [DecidableEq V] [DecidableEq D]
omit [DecidableEq V] [DecidableEq D] in
lemma sum_fiber_iterate {A : Type*} [AddCommGroup A] (T : DartTriangulation V D) (m : D → A)
    (d : D) : ∑ x ∈ T.dartFiber (T.tail d), m x =
      ∑ i ∈ Finset.range (T.deg (T.tail d)), m ((T.vrot ^[i]) d) := by
  classical
  have hdeg := deg_eq_minimalPeriod T d
  refine (Finset.sum_bij (fun i _ => (T.vrot ^[i]) d) (fun i _ => ?_) (fun i hi j hj h => ?_)
    (fun x hx => ?_) (fun _ _ => rfl)).symm
  · rw [DartTriangulation.mem_dartFiber, T.tail_vrot_iterate]
  · rw [hdeg, Finset.mem_range] at hi hj
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj h
  · rw [DartTriangulation.mem_dartFiber] at hx
    obtain ⟨n, hn⟩ := T.vrot_transitive d x hx.symm
    refine ⟨n % T.deg (T.tail d), Finset.mem_range.mpr (Nat.mod_lt _ (T.deg_pos _)), ?_⟩
    rw [hdeg]
    exact (Function.iterate_mod_minimalPeriod_eq).trans hn
omit [DecidableEq V] [DecidableEq D] in
lemma exists_corner {A : Type*} [AddCommGroup A] (T : DartTriangulation V D) (m : D → A)
    (h1 : ∀ v, ∑ d ∈ T.dartFiber v, m d = 0) :
    ∃ c : D → A, ∀ d, c (T.vrot d) = c d + m d := by
  classical
  choose b hb using T.nonempty_fiber
  have hex : ∀ d, ∃ n : ℕ, (T.vrot ^[n]) (b (T.tail d)) = d := fun d =>
    T.vrot_transitive _ _ (hb _)
  let n : D → ℕ := fun d => Nat.find (hex d)
  have hn : ∀ d, (T.vrot ^[n d]) (b (T.tail d)) = d := fun d => Nat.find_spec (hex d)
  let W : V → ℕ → A := fun v k => ∑ i ∈ Finset.range k, m ((T.vrot ^[i]) (b v))
  have hdeg : ∀ v, T.deg v = Function.minimalPeriod T.vrot (b v) := fun v => by
    rw [← deg_eq_minimalPeriod, hb]
  have hfull : ∀ v, W v (T.deg v) = 0 := fun v => by
    have := sum_fiber_iterate T m (b v)
    rw [hb] at this
    exact this.symm.trans (h1 v)
  have hlt : ∀ d, n d < T.deg (T.tail d) := fun d => by
    refine lt_of_le_of_lt (Nat.find_min' (hex d) (m := n d % T.deg (T.tail d)) ?_)
      (Nat.mod_lt _ (T.deg_pos _))
    rw [hdeg]
    exact (Function.iterate_mod_minimalPeriod_eq).trans (hn d)
  refine ⟨fun d => W (T.tail d) (n d), fun d => ?_⟩
  have hs : (T.vrot ^[n d + 1]) (b (T.tail d)) = T.vrot d := by
    rw [Function.iterate_succ_apply', hn]
  have hW : W (T.tail d) (n d + 1) = W (T.tail d) (n d) + m d := by
    change ∑ i ∈ Finset.range (n d + 1), _ = _
    rw [Finset.sum_range_succ, hn]
  change W (T.tail (T.vrot d)) (n (T.vrot d)) = _
  have ht := T.tail_vrot d
  rw [← hW, ht]
  have hs' := hn (T.vrot d)
  rw [ht] at hs'
  have hl := hlt (T.vrot d)
  rw [ht] at hl
  rcases Nat.lt_or_ge (n d + 1) (T.deg (T.tail d)) with h | h
  · rw [hdeg] at h hl
    rw [Function.iterate_injOn_Iio_minimalPeriod hl h (hs'.trans hs.symm)]
  · have he : n d + 1 = T.deg (T.tail d) := le_antisymm (hlt d) h
    rw [he, hfull]
    have h0 : (T.vrot ^[0]) (b (T.tail d)) = T.vrot d := by
      rw [← hs, he, hdeg, Function.iterate_minimalPeriod]; rfl
    have hp : 0 < Function.minimalPeriod T.vrot (b (T.tail d)) := by
      rw [← hdeg]; exact T.deg_pos _
    rw [hdeg] at hl
    rw [Function.iterate_injOn_Iio_minimalPeriod hl hp (hs'.trans h0.symm)]
    exact Finset.sum_range_zero _
omit [DecidableEq V] [DecidableEq D] in
lemma fnext_rev (T : DartTriangulation V D) (d : D) : T.vrot (T.fnext (T.rev d)) = d := by
  change T.rev (T.fnext.symm (T.fnext (T.rev d))) = d
  rw [Equiv.symm_apply_apply, T.rev_rev]
theorem exists_dev (hC : Closes T) (hE : Exact T) (hc : IsConnected T) {S : Finset D}
    (hS : ∀ d ∈ S, T.rev d ∈ S) {u : V} {U : Finset V}
    (hU : ∀ v ∈ U, Relation.ReflTransGen (SStep T S) u v) (hSU : ∀ d ∈ S, T.tail d ∈ U)
    (hreg : ∀ v, v ∉ U → T.deg v = 6) (hsum : ∑ v ∈ U, ((T.deg v : ℤ) - 6) = 0) :
    ∃ φ, Dev T S φ := by
  classical
  obtain ⟨Q, hQS, hQ1, hQ2⟩ := exists_half T S
  have six : (6 : ZMod 6) = 0 := rfl
  obtain ⟨β, b1, b2, b3⟩ := exists_flow_sum hS hU (fun v => (T.deg v : ZMod 6))
    (fun v hv => by rw [hreg v hv]; rfl) (by
      have := congrArg (Int.cast : ℤ → ZMod 6) hsum
      push_cast at this
      simpa [six] using this)
  obtain ⟨k, hk, hcl⟩ := hC Q β hQ1 b1 (fun d h1 h2 => b2 d fun h => (hQ2 d h).elim h1 h2)
    fun v => (b3 v).symm
  let g : D → Eisenstein := fun d => Eisenstein.rot (k d) + Eisenstein.rot (k (T.rev d))
  have hg : ∀ d, g d = gap (k d) (β d) := fun d => by
    change _ + _ = _ - _
    rw [hk.rev, show k d + 3 + β d = k d + β d + 3 by ring, Eisenstein.rot_add_three]; ring
  have hgr : ∀ d, g (T.rev d) = g d := fun d => by
    change _ + _ = _ + _
    rw [T.rev_rev, add_comm]
  have hg0 : ∀ d, d ∉ S → g d = 0 := fun d hd => by
    rw [hg, b2 d hd]; unfold gap; rw [add_zero, sub_self]
  let δ₀ : D → Eisenstein := fun d => if d ∈ Q then -g d else 0
  have hδ₀ : ∀ d, d ∉ S → δ₀ d = 0 := fun d hd => if_neg fun h => hd (hQS h)
  have hδsum : ∑ d ∈ S, δ₀ d = 0 := by
    rw [← Finset.sum_subset hQS fun d _ h => if_neg h,
      Finset.sum_congr rfl fun d hd => if_pos hd, Finset.sum_neg_distrib,
      Finset.sum_congr rfl fun d _ => hg d, hcl, neg_zero]
  obtain ⟨γ, g1, g2, g3⟩ := exists_flow_sum hS hU (fun v => -∑ d ∈ T.dartFiber v, δ₀ d)
    (fun v hv => by
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero fun d hd => hδ₀ d fun h => hv ?_
      rw [← (DartTriangulation.mem_dartFiber _).mp hd]; exact hSU d h)
    (by rw [Finset.sum_neg_distrib, sum_tails hSU δ₀ hδ₀, hδsum, neg_zero])
  let δ : D → Eisenstein := fun d => δ₀ d + γ d
  have hδ0 : ∀ d, d ∉ S → δ d = 0 := fun d hd => by
    change _ + _ = _; rw [hδ₀ d hd, g2 d hd, add_zero]
  have hδg : ∀ d, δ d + δ (T.rev d) = -g d := fun d => by
    have h1 : δ₀ d + δ₀ (T.rev d) = -g d := by
      change (if _ then _ else _) + (if _ then _ else _) = _
      by_cases h : d ∈ Q
      · rw [if_pos h, if_neg (hQ1 d h), add_zero]
      · by_cases h' : T.rev d ∈ Q
        · rw [if_neg h, if_pos h', zero_add, hgr]
        · rw [if_neg h, if_neg h', hg0 d fun hd => (hQ2 d hd).elim h h', neg_zero, add_zero]
    change δ₀ d + γ d + (δ₀ (T.rev d) + γ (T.rev d)) = _
    rw [g1, ← h1]; ring
  obtain ⟨p, hp⟩ := exists_corner T (fun d => δ (T.vrot d)) fun v => by
    have : ∑ d ∈ T.dartFiber v, δ (T.vrot d) = ∑ d ∈ T.dartFiber v, δ d := by
      refine Finset.sum_bij (fun d _ => T.vrot d) (fun d hd => ?_) (fun _ _ _ _ h =>
        T.vrot.injective h) (fun d hd => ⟨T.vrot.symm d, ?_, T.vrot.apply_symm_apply d⟩)
        fun _ _ => rfl
      · rw [DartTriangulation.mem_dartFiber] at hd ⊢; rw [T.tail_vrot, hd]
      · rw [DartTriangulation.mem_dartFiber] at hd ⊢
        rw [← T.tail_vrot, T.vrot.apply_symm_apply, hd]
    rw [this]
    change ∑ d ∈ _, (δ₀ d + γ d) = 0
    rw [Finset.sum_add_distrib, g3, add_neg_cancel]
  have hpf : ∀ d, p (T.rev d) = p (T.fnext d) + δ (T.rev d) := fun d => by
    have h := fnext_rev T (T.rev d)
    rw [T.rev_rev] at h
    have := hp (T.fnext d)
    rwa [h] at this
  let η : D → Eisenstein := fun d => Eisenstein.rot (k d) - p (T.fnext d) + p d
  have hη : ∀ d, η (T.rev d) = -η d := fun d => by
    have h1 := hpf d
    have h2 := hpf (T.rev d)
    rw [T.rev_rev] at h2
    have h3 := hδg d
    change Eisenstein.rot (k (T.rev d)) - p (T.fnext (T.rev d)) + p (T.rev d) =
      -(Eisenstein.rot (k d) - p (T.fnext d) + p d)
    change _ = -(Eisenstein.rot (k d) + Eisenstein.rot (k (T.rev d))) at h3
    linear_combination h1 + h2 + h3
  have hface : ∀ d, η d + η (T.fnext d) + η (T.fnext (T.fnext d)) = 0 := fun d => by
    change (_ - _ + _) + (_ - _ + _) + (_ - _ + _) = _
    rw [T.fnext_cube, hk.fnext (T.fnext d), hk.fnext d]
    have := Eisenstein.rot_triangle_sum (k d)
    rw [show k d + 2 + 2 = k d + 4 by ring]
    linear_combination this
  obtain ⟨X, hX⟩ := exists_height hE hc (η := fun d => (η d).re)
    (fun d => by rw [hη]; rfl) fun d => congrArg Eisenstein.re (hface d)
  obtain ⟨Y, hY⟩ := exists_height hE hc (η := fun d => (η d).im)
    (fun d => by rw [hη]; rfl) fun d => congrArg Eisenstein.im (hface d)
  let Z : V → Eisenstein := fun v => ⟨X v, Y v⟩
  have hZ : ∀ d, Z (T.head d) = Z (T.tail d) + η d := fun d => Eisenstein.ext (hX d) (hY d)
  have hf : ∀ d, Z (T.head d) + p (T.fnext d) = Z (T.tail d) + p d + Eisenstein.rot (k d) :=
    fun d => by
      rw [hZ]; change _ + (_ - _ + _) + _ = _; ring
  refine ⟨fun d => (Z (T.tail d) + p d, k d), fun d => ?_, fun d hd => ?_, hS⟩
  · refine Prod.ext ?_ (hk.fnext d)
    change Z (T.tail (T.fnext d)) + _ = _
    rw [T.tail_fnext_eq_head]; exact hf d
  · refine Prod.ext ?_ ?_
    · change Z (T.head d) + p (T.rev d) = _
      rw [hpf, hδ0 _ fun h => hd (by have := hS _ h; rwa [T.rev_rev] at this), add_zero]
      exact hf d
    · change k (T.rev d) = k d + 3
      rw [hk.rev, b2 d hd, add_zero]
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
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M4
section Flat
variable {V D : Type*} {T : DartTriangulation V D} {S : Finset D} {φ : D → LDart}
/-- Twice the signed area swept out from `O` by a unit dart. -/
def sweep (O : Eisenstein) (p : LDart) : ℤ := Eisenstein.det (p.1 - O) (Eisenstein.rot p.2)
lemma sweep_rev (O : Eisenstein) (p : LDart) : sweep O (stdRev p) = -sweep O p := by
  obtain ⟨z, k⟩ := p
  change Eisenstein.det (z + Eisenstein.rot k - O) (Eisenstein.rot (k + 3)) =
    -Eisenstein.det (z - O) (Eisenstein.rot k)
  rw [Eisenstein.rot_add_three]
  simp only [Eisenstein.det, Eisenstein.add_re, Eisenstein.add_im, Eisenstein.sub_re,
    Eisenstein.sub_im, Eisenstein.neg_re, Eisenstein.neg_im]
  ring
lemma sweep_face (O : Eisenstein) (p : LDart) :
    sweep O p + sweep O (stdFnext p) + sweep O (stdFnext (stdFnext p)) = 1 := by
  obtain ⟨z, k⟩ := p
  change Eisenstein.det (z - O) (Eisenstein.rot k) +
    Eisenstein.det (z + Eisenstein.rot k - O) (Eisenstein.rot (k + 2)) +
    Eisenstein.det (z + Eisenstein.rot k + Eisenstein.rot (k + 2) - O)
      (Eisenstein.rot (k + 2 + 2)) = 1
  have h1 : Eisenstein.rot (k + 2 + 2) = -Eisenstein.rot k - Eisenstein.rot (k + 2) := by
    revert k; decide
  have h2 : Eisenstein.det (Eisenstein.rot k) (Eisenstein.rot (k + 2)) = 1 := by
    revert k; decide
  rw [h1]
  simp only [Eisenstein.det, Eisenstein.add_re, Eisenstein.add_im, Eisenstein.sub_re,
    Eisenstein.sub_im, Eisenstein.neg_re, Eisenstein.neg_im] at h2 ⊢
  linear_combination h2
lemma stdRev_rev (p : LDart) : stdRev (stdRev p) = p := stdLattice.rev_rev p
lemma ncard_perm (φ : D → LDart) (σ : Equiv.Perm D) (l l' : LDart)
    (h : ∀ d, φ (σ d) = l' ↔ φ d = l) : {d | φ d = l'}.ncard = {d | φ d = l}.ncard := by
  rw [← Set.ncard_image_of_injective {d | φ d = l} σ.injective]
  congr 1
  ext d
  constructor
  · intro hd
    exact ⟨σ.symm d, (h _).mp (by rw [σ.apply_symm_apply]; exact hd), σ.apply_symm_apply d⟩
  · rintro ⟨e, he, rfl⟩
    exact (h e).mpr he
/-- The vacancy of six darts, read off along the slit. -/
theorem sum_sweep [DecidableEq D] (h : Dev T S φ) (hC : Counts T) (O : Eisenstein) :
    ∑ d ∈ S, sweep O (φ d) = -2 := by
  classical
  obtain ⟨hfin, F, h1, h2⟩ := hC S φ h
  let m : LDart → ℤ := fun l => ({d | φ d = l}.ncard : ℤ) - 1
  let s : LDart → ℤ := fun l => ((S.filter fun d => φ d = l).card : ℤ)
  have hm : ∀ l, l ∉ F → m l = 0 := fun l hl => by
    change (({d | φ d = l}.ncard : ℕ) : ℤ) - 1 = 0
    rw [h1 l hl]; rfl
  have hs : ∀ l, l ∉ S.image φ → s l = 0 := fun l hl => by
    change ((S.filter fun d => φ d = l).card : ℤ) = 0
    have : (S.filter fun d => φ d = l) = ∅ := Finset.filter_eq_empty_iff.mpr fun d hd e =>
      hl (Finset.mem_image.mpr ⟨d, hd, e⟩)
    rw [this]; rfl
  have msum : ∑ l ∈ F, m l = -6 := by
    have := h2 F subset_rfl
    change ∑ l ∈ F, ((({d | φ d = l}.ncard : ℕ) : ℤ) - 1) = -6
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← this]
    push_cast; ring
  have mf : ∀ l, m (stdFnext l) = m l := fun l => by
    change (({d | φ d = stdFnext l}.ncard : ℕ) : ℤ) - 1 = (({d | φ d = l}.ncard : ℕ) : ℤ) - 1
    rw [ncard_perm φ T.fnext l (stdFnext l) fun d => by
      rw [h.fnext]; exact stdFnext.injective.eq_iff]
  have split : ∀ l, (({d | φ d = l}.ncard : ℕ) : ℤ) = ({d | d ∉ S ∧ φ d = l}.ncard : ℤ) + s l :=
    fun l => by
      have e1 : {d | φ d = l} = {d | d ∉ S ∧ φ d = l} ∪ ↑(S.filter fun d => φ d = l) := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.coe_filter]
        tauto
      have e2 : Disjoint {d | d ∉ S ∧ φ d = l} (↑(S.filter fun d => φ d = l) : Set D) := by
        rw [Set.disjoint_left]
        intro d hd hd'
        exact hd.1 (Finset.mem_filter.mp (Finset.mem_coe.mp hd')).1
      rw [e1, Set.ncard_union_eq e2 ((hfin l).subset fun d hd => hd.2) (Finset.finite_toSet _),
        Set.ncard_coe_finset]
      push_cast; rfl
  have hrS : ∀ d, T.rev d ∈ S ↔ d ∈ S := fun d =>
    ⟨fun hd => by have := h.symm _ hd; rwa [T.rev_rev] at this, h.symm d⟩
  have out : ∀ l, ({d | d ∉ S ∧ φ d = stdRev l}.ncard : ℤ) = ({d | d ∉ S ∧ φ d = l}.ncard : ℤ) :=
    fun l => by
      have e : {d | d ∉ S ∧ φ d = stdRev l} = T.rev '' {d | d ∉ S ∧ φ d = l} := by
        ext d
        constructor
        · rintro ⟨hd, e⟩
          exact ⟨T.rev d, ⟨fun h' => hd ((hrS d).mp h'), by rw [h.rev d hd, e, stdRev_rev]⟩,
            T.rev_rev d⟩
        · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
          exact ⟨fun h' => hx ((hrS x).mp h'), h.rev x hx⟩
      rw [e, Set.ncard_image_of_injective _ T.rev.injective]
  have fin1 : ∀ (g : LDart → ℤ) (G : Finset LDart), (∀ l, l ∉ G → g l = 0) →
      ∀ w : LDart → ℤ, (Function.support fun l => g l * w l).Finite := fun g G hg w =>
    G.finite_toSet.subset fun l hl => by_contra fun h' => hl (by
      change g l * w l = 0; rw [hg l h', zero_mul])
  let W := sweep O
  let A := ∑ᶠ l, m l * W l
  have a1 : ∑ᶠ l, m l * W (stdFnext l) = A := by
    refine Eq.trans ?_ (finsum_comp_equiv stdFnext (f := fun l => m l * W l))
    exact finsum_congr fun l => by rw [mf]
  have a2 : ∑ᶠ l, m l * W (stdFnext (stdFnext l)) = A := by
    refine (Eq.trans ?_ (finsum_comp_equiv stdFnext (f := fun l => m l * W (stdFnext l)))).trans a1
    exact finsum_congr fun l => by rw [mf]
  have a3 : A + A + A = -6 := by
    conv_lhs => rw [show A + A + A = A + ∑ᶠ l, m l * W (stdFnext l) +
      ∑ᶠ l, m l * W (stdFnext (stdFnext l)) by rw [a1, a2]]
    rw [← finsum_add_distrib (fin1 m F hm W) (fin1 m F hm fun l => W (stdFnext l)),
      ← finsum_add_distrib (((fin1 m F hm W).union (fin1 m F hm fun l => W (stdFnext l))).subset
        (Function.support_add _ _)) (fin1 m F hm fun l => W (stdFnext (stdFnext l))), ← msum,
      ← finsum_eq_sum_of_support_subset m fun l hl => by_contra fun h' => hl (hm l h')]
    exact finsum_congr fun l => by
      linear_combination m l * sweep_face O l
  let B := ∑ᶠ l, s l * W l
  have b1 : A - B = -(A - B) := by
    have e : A - B = ∑ᶠ l, (m l * W l - s l * W l) :=
      (finsum_sub_distrib (fin1 m F hm W) (fin1 s _ hs W)).symm
    rw [e]
    conv_lhs => rw [← finsum_comp_equiv stdRev]
    rw [← finsum_neg_distrib]
    refine finsum_congr fun l => ?_
    have e1 : m (stdRev l) - s (stdRev l) = m l - s l := by
      change (({d | φ d = stdRev l}.ncard : ℕ) : ℤ) - 1 - _ =
        (({d | φ d = l}.ncard : ℕ) : ℤ) - 1 - _
      rw [split, split, out]; ring
    have e2 : W (stdRev l) = -W l := sweep_rev O l
    rw [e2]
    linear_combination -(W l) * e1
  have b2 : B = ∑ d ∈ S, sweep O (φ d) := by
    rw [Finset.sum_comp (sweep O) φ]
    refine (finsum_eq_sum_of_support_subset _ fun l hl => ?_).trans
      (Finset.sum_congr rfl fun l _ => (nsmul_eq_mul _ _).symm)
    exact by_contra fun h' => hl (by change s l * W l = 0; rw [hs l h', zero_mul])
  rw [← b2]
  omega
/-- The development of `d` from the other side. -/
def back (T : DartTriangulation V D) (φ : D → LDart) (d : D) : LDart := stdRev (φ (T.rev d))
lemma back_vrot (h : Dev T S φ) (d : D) : back T φ (T.vrot d) = ((φ d).1, (φ d).2 + 1) := by
  have h1 := h.fnext (T.fnext.symm d)
  rw [Equiv.apply_symm_apply] at h1
  rw [← stdVrot_eq (φ d), h1]
  change stdRev (φ (T.rev (T.rev (T.fnext.symm d)))) = stdRev (stdFnext.symm (stdFnext _))
  rw [T.rev_rev, Equiv.symm_apply_apply]
lemma back_eq (h : Dev T S φ) {d : D} (hd : d ∉ S) : back T φ d = φ d := by
  rw [back, h.rev d hd, stdRev_rev]
lemma turn (h : Dev T S φ) (d : D) {a : ℕ} (ha : 0 < a)
    (hn : ∀ i, 0 < i → i < a → (T.vrot ^[i]) d ∉ S) :
    back T φ ((T.vrot ^[a]) d) = ((φ d).1, (φ d).2 + (a : ZMod 6)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have key : ∀ i, i ≤ b → φ ((T.vrot ^[i]) d) = ((φ d).1, (φ d).2 + (i : ZMod 6)) := fun i => by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [← back_eq h (hn (i + 1) (by omega) (by omega)), Function.iterate_succ_apply',
        back_vrot h, ih (by omega)]
      push_cast; rw [add_assoc]
  rw [Function.iterate_succ_apply', back_vrot h, key b le_rfl]
  push_cast; rw [add_assoc]
lemma iter_inj (T : DartTriangulation V D) (d : D) {i j : ℕ} (hi : i < T.deg (T.tail d))
    (hj : j < T.deg (T.tail d)) (h : (T.vrot ^[i]) d = (T.vrot ^[j]) d) : i = j := by
  rw [deg_eq_minimalPeriod] at hi hj
  exact Function.iterate_injOn_Iio_minimalPeriod hi hj h
lemma turn_one (h : Dev T S φ) (d : D) (hd : ∀ x ∈ S, T.tail x = T.tail d → x = d) :
    back T φ d = ((φ d).1, (φ d).2 + (T.deg (T.tail d) : ZMod 6)) := by
  have h1 := turn h d (T.deg_pos (T.tail d)) fun i h1 h2 h3 => by
    have := iter_inj T d h2 (T.deg_pos _) (hd _ h3 (T.tail_vrot_iterate i d))
    omega
  rwa [iter_deg] at h1
lemma turn_two (h : Dev T S φ) {d e : D} (ht : T.tail e = T.tail d) (hne : e ≠ d)
    (hd : ∀ x ∈ S, T.tail x = T.tail d → x = d ∨ x = e) :
    ∃ a : ZMod 6, back T φ e = ((φ d).1, (φ d).2 + a) ∧
      back T φ d = ((φ e).1, (φ e).2 + ((T.deg (T.tail d) : ZMod 6) - a)) := by
  obtain ⟨a, ha, rfl⟩ := exists_iter T ht.symm
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun h0 => hne (by rw [h0]; rfl)
  refine ⟨a, turn h d ha0 fun i h1 h2 h3 => ?_, ?_⟩
  · rcases hd _ h3 (T.tail_vrot_iterate i d) with h4 | h4
    · have := iter_inj T d (h2.trans ha) (T.deg_pos _) h4; omega
    · have := iter_inj T d (h2.trans ha) ha h4; omega
  · have h1 := turn h ((T.vrot ^[a]) d) (a := T.deg (T.tail d) - a) (by omega)
      fun i h1 h2 h3 => by
        rw [← Function.iterate_add_apply] at h3
        rcases hd _ h3 (T.tail_vrot_iterate _ d) with h4 | h4
        · have := iter_inj T d (by omega) (T.deg_pos _) h4; omega
        · have := iter_inj T d (by omega) ha h4; omega
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel ha.le, iter_deg, Nat.cast_sub ha.le] at h1
    exact h1
lemma turn_three (h : Dev T S φ) {d e f : D} (he : T.tail e = T.tail d) (hf : T.tail f = T.tail d)
    (hed : e ≠ d) (hfd : f ≠ d) (hfe : f ≠ e)
    (hd : ∀ x ∈ S, T.tail x = T.tail d → x = d ∨ x = e ∨ x = f) :
    ((back T φ e).1 = (φ d).1 ∧ (back T φ f).1 = (φ e).1 ∧ (back T φ d).1 = (φ f).1) ∨
      ((back T φ f).1 = (φ d).1 ∧ (back T φ e).1 = (φ f).1 ∧ (back T φ d).1 = (φ e).1) := by
  have key : ∀ e f : D, T.tail e = T.tail d → T.tail f = T.tail d → e ≠ d → f ≠ d →
      (∀ x ∈ S, T.tail x = T.tail d → x = d ∨ x = e ∨ x = f) →
      ∀ a b : ℕ, a < b → a < T.deg (T.tail d) → b < T.deg (T.tail d) → (T.vrot ^[a]) d = e →
      (T.vrot ^[b]) d = f →
      (back T φ e).1 = (φ d).1 ∧ (back T φ f).1 = (φ e).1 ∧ (back T φ d).1 = (φ f).1 := by
    rintro e f - - hed hfd hd a b hab ha hb rfl rfl
    have ha0 : 0 < a := Nat.pos_of_ne_zero fun h0 => hed (by rw [h0]; rfl)
    have none : ∀ i, 0 < i → i < T.deg (T.tail d) → i ≠ a → i ≠ b → (T.vrot ^[i]) d ∉ S :=
      fun i h1 h2 h3 h4 h5 => by
        rcases hd _ h5 (T.tail_vrot_iterate _ d) with h6 | h6 | h6
        · have := iter_inj T d h2 (T.deg_pos _) h6; omega
        · exact h3 (iter_inj T d h2 ha h6)
        · exact h4 (iter_inj T d h2 hb h6)
    refine ⟨?_, ?_, ?_⟩
    · rw [turn h d ha0 fun i h1 h2 => none i h1 (by omega) (by omega) (by omega)]
    · have h1 := turn h ((T.vrot ^[a]) d) (a := b - a) (by omega) fun i h1 h2 => by
        rw [← Function.iterate_add_apply]
        exact none _ (by omega) (by omega) (by omega) (by omega)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le] at h1
      rw [h1]
    · have h1 := turn h ((T.vrot ^[b]) d) (a := T.deg (T.tail d) - b) (by omega) fun i h1 h2 => by
        rw [← Function.iterate_add_apply]
        exact none _ (by omega) (by omega) (by omega) (by omega)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hb.le, iter_deg] at h1
      rw [h1]
  obtain ⟨a, ha, ea⟩ := exists_iter T he.symm
  obtain ⟨b, hb, eb⟩ := exists_iter T hf.symm
  rcases lt_trichotomy a b with hab | hab | hab
  · exact Or.inl (key e f he hf hed hfd hd a b hab ha hb ea eb)
  · exact absurd (eb.symm.trans (hab ▸ ea)) hfe
  · exact Or.inr (key f e hf he hfd hed (fun x hx ht => by
      rcases hd x hx ht with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)) b a hab hb ha eb ea)
/-- A slit leg ending in a cone point of degree `c` (mod six): the two sides differ by the
rotation about its image `C`, and `s` is the area swept along the leg. -/
def Leg (c : ZMod 6) (p q : LDart) (s : Eisenstein → ℤ) : Prop :=
  ∃ C : Eisenstein, q.2 = p.2 + c ∧ q.1 - C = Eisenstein.rot c * (p.1 - C) ∧
    ∀ O, s O = Eisenstein.det ((C - O) - Eisenstein.rot c * (C - O)) (C - q.1)
lemma Leg.zero (c : ZMod 6) (z : Eisenstein) : Leg c (z, 0) (z, c) fun _ => 0 :=
  ⟨z, (zero_add c).symm, by simp, fun O => by simp [Eisenstein.det]⟩
lemma Leg.step {c : ZMod 6} {p q p' q' : LDart} {s : Eisenstein → ℤ} (L : Leg c p' q' s)
    (hp : p'.1 = p.1 + Eisenstein.rot p.2) (hq : q'.1 = q.1 + Eisenstein.rot q.2)
    (hc : q.2 = p.2 + c) : Leg c p q fun O => s O + (sweep O q - sweep O p) := by
  obtain ⟨C, -, h2, h3⟩ := L
  have hr : Eisenstein.rot q.2 = Eisenstein.rot c * Eisenstein.rot p.2 := by
    rw [hc, add_comm, Eisenstein.rot_add]
  have hd : ∀ (c : ZMod 6) (u v : Eisenstein), Eisenstein.det (Eisenstein.rot c * u)
      (Eisenstein.rot c * v) = Eisenstein.det u v := fun c u v => by
    have : (Eisenstein.rot c).re ^ 2 + (Eisenstein.rot c).re * (Eisenstein.rot c).im +
      (Eisenstein.rot c).im ^ 2 = 1 := Eisenstein.normSq_rot c
    simp only [Eisenstein.det, Eisenstein.mul_re, Eisenstein.mul_im]
    linear_combination (u.re * v.im - u.im * v.re) * this
  have e1 : q.1 - C = Eisenstein.rot c * (p.1 - C) := by
    rw [hp, hq, hr] at h2
    linear_combination h2
  refine ⟨C, hc, e1, fun O => ?_⟩
  have d1 := hd c (p.1 - C) (Eisenstein.rot p.2)
  have d2 := hd c (C - O) (Eisenstein.rot p.2)
  rw [← e1, ← hr] at d1
  rw [← hr] at d2
  change s O + _ = _
  rw [h3, hq]
  unfold sweep
  generalize Eisenstein.rot c * (C - O) = X at d2 ⊢
  simp only [Eisenstein.det, Eisenstein.add_re, Eisenstein.add_im, Eisenstein.sub_re,
    Eisenstein.sub_im] at d1 d2 ⊢
  linear_combination d1 + d2
lemma Leg.of_leaf (h : Dev T S φ) (d : D) (hd : ∀ x ∈ S, T.tail x = T.head d → x = T.rev d) :
    Leg (T.deg (T.head d) : ZMod 6) (back T φ d) (φ d)
      fun O => sweep O (φ d) + sweep O (φ (T.rev d)) := by
  have h1 := turn_one h (T.rev d) hd
  have h2 : back T φ (T.rev d) = stdRev (φ d) := by rw [back, T.rev_rev]
  have h3 : φ (T.rev d) = stdRev (back T φ d) := by rw [back, stdRev_rev]
  rw [h2, h3] at h1
  have e1 : (φ d).1 + Eisenstein.rot (φ d).2 =
    (back T φ d).1 + Eisenstein.rot (back T φ d).2 := congrArg Prod.fst h1
  have e2 : (φ d).2 + 3 = (back T φ d).2 + 3 + (T.deg (T.head d) : ZMod 6) := congrArg Prod.snd h1
  have L := (Leg.zero (T.deg (T.head d) : ZMod 6)
    ((φ d).1 + Eisenstein.rot (φ d).2)).step (p := back T φ d) (q := φ d) e1 rfl
      (by linear_combination e2)
  convert L using 2 with O
  rw [h3, sweep_rev]; ring
lemma Leg.of_joint (h : Dev T S φ) {c : ZMod 6} {s : Eisenstein → ℤ} (d e : D)
    (L : Leg c (back T φ e) (φ e) s) (h6 : T.deg (T.head d) = 6) (ht : T.tail e = T.head d)
    (hne : e ≠ T.rev d) (hd : ∀ x ∈ S, T.tail x = T.head d → x = T.rev d ∨ x = e) :
    Leg c (back T φ d) (φ d) fun O => s O + (sweep O (φ d) + sweep O (φ (T.rev d))) := by
  obtain ⟨a, h1, h1'⟩ := turn_two h (d := T.rev d) ht hne hd
  rw [show T.deg (T.tail (T.rev d)) = 6 from h6] at h1'
  have h2 : back T φ (T.rev d) = stdRev (φ d) := by rw [back, T.rev_rev]
  have h3 : φ (T.rev d) = stdRev (back T φ d) := by rw [back, stdRev_rev]
  rw [h3] at h1
  rw [h2] at h1'
  have e1 : (back T φ e).1 = (back T φ d).1 + Eisenstein.rot (back T φ d).2 :=
    congrArg Prod.fst h1
  have e2 : (back T φ e).2 = (back T φ d).2 + 3 + a := congrArg Prod.snd h1
  have e3 : (φ d).1 + Eisenstein.rot (φ d).2 = (φ e).1 := congrArg Prod.fst h1'
  have e4 : (φ d).2 + 3 = (φ e).2 + (((6 : ℕ) : ZMod 6) - a) := congrArg Prod.snd h1'
  have six : ((6 : ℕ) : ZMod 6) = 0 := rfl
  have e5 : (φ e).2 = (back T φ e).2 + c := L.choose_spec.1
  have L' := L.step (p := back T φ d) (q := φ d) e1 e3.symm (by
    rw [six] at e4
    linear_combination e4 + e5 + e2)
  convert L' using 2 with O
  rw [h3, sweep_rev]; ring
end Flat
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M4
/-- The degree budget for test functions on the points of a surface. -/
def TBud {V D : Type*} (T : DartTriangulation V D) : Prop :=
  ∀ (a : V → ℝ) (F : Finset D) (U : Finset V), (∀ d ∈ F, T.rev d ∈ F) →
    (∀ v, v ∉ U → T.deg v = 6) →
    (∀ d, a (T.tail d) + a (T.head d) - 2 * a (T.tail (T.fnext (T.fnext d))) ≤ 2) →
    (∀ d, d ∉ F → a (T.tail d) + a (T.head d) - a (T.tail (T.fnext (T.fnext d))) -
      a (T.tail (T.fnext (T.fnext (T.rev d)))) ≤ 1) →
    (∀ d, a (T.tail d) - a (T.head d) ≤ 12 / 5) →
    (∀ d, 2 * a (T.tail d) - a (T.head d) - a (T.head ((T.vrot ^[3]) d)) ≤ 12 / 5) →
    60 * ∑ v ∈ U, a v * ((T.deg v : ℝ) - 6) < 200 + 15 * (F.card : ℝ)
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
/-! ## The boundary walk of a slit tree
A corner `(v, o, a)` stands for the angle of `a` triangles at the point `v`, measured from the dart
`o` steps after the base dart of `v`. The corners of a tree, met along its boundary, are developed
one after the other; this fixes the image of every slit dart. -/
section Tour
abbrev Cn := ℕ × ℕ × ℕ
/-- The next slit dart after an angle `a`. -/
def next (p : LDart) (a : ℕ) : LDart := stdRev (p.1, p.2 + (a : ZMod 6))
def pos (C : List Cn) : ℕ → LDart
  | 0 => (0, 0)
  | i + 1 => next (pos C i) (C.getD i (0, 0, 0)).2.2
def go : List Cn → LDart × ℤ → LDart × ℤ
  | [], x => x
  | c :: l, x => go l (next x.1 c.2.2, x.2 + sweep 0 x.1)
/-- The walk comes back to its start and sweeps out a deficit of two. -/
def shut (C : List Cn) : Bool := decide (go C ((0, 0), 0) = ((0, 0), -2))
/-- The dart after the angle of the corner `x`. -/
def fin (dg : List ℕ) (x : Cn) : ℕ × ℕ := (x.1, (x.2.1 + x.2.2) % dg.getD x.1 0)
def okb (dg : List ℕ) (E : List ((ℕ × ℕ) × ℕ × ℕ)) (C : List Cn) : Bool :=
  (0 < C.length) &&
  C.all (fun x => decide (x.1 < dg.length) && decide (x.2.1 < dg.getD x.1 0) && decide (0 < x.2.2)) &&
  (List.range C.length).all (fun i =>
    let x := fin dg (C.getD i (0, 0, 0))
    let y := C.getD ((i + 1) % C.length) (0, 0, 0)
    E.contains (x, (y.1, y.2.1)) || E.contains ((y.1, y.2.1), x)) &&
  C.all (fun x => C.all fun y => x.1 != y.1 || (List.range x.2.2).all fun j =>
    j == 0 || (x.2.1 + j) % dg.getD x.1 0 != y.2.1) &&
  C.all (fun y => C.any fun x => fin dg x == (y.1, y.2.1)) &&
  (List.range dg.length).all (fun v => C.any fun x => x.1 == v) &&
  decide ((C.map fun x => (x.1, x.2.1)).Nodup) && (dg.sum == 6 * dg.length)
variable {V D : Type*} {T : DartTriangulation V D}
def dart (T : DartTriangulation V D) (L : List D) (d₀ : D) (p : ℕ × ℕ) : D :=
  (T.vrot ^[p.2]) (L.getD p.1 d₀)
lemma vrot_mod (T : DartTriangulation V D) (d : D) (n : ℕ) :
    (T.vrot ^[n % T.deg (T.tail d)]) d = (T.vrot ^[n]) d := by
  rw [deg_eq_minimalPeriod, Function.iterate_mod_minimalPeriod_eq]
lemma Dev.isom {S : Finset D} {φ : D → LDart} (h : Dev T S φ) (c : ZMod 6) (t : Eisenstein) :
    Dev T S fun d => ErdosOler.Structure.isom c t (φ d) :=
  ⟨fun d => by rw [h.fnext, isom_fnext], fun d hd => by rw [h.rev d hd, isom_rev], h.symm⟩
/-- The development along a slit tree is the walk of its corners. -/
theorem tour [DecidableEq V] [DecidableEq D] (hC : Closes T) (hE : Exact T) (hc : IsConnected T)
    (hN : Counts T) (L : List D) (d₀ : D) (dg : List ℕ) (E : List ((ℕ × ℕ) × ℕ × ℕ)) (C : List Cn)
    (hdg : L.map (fun d => T.deg (T.tail d)) = dg) (hnd : (L.map T.tail).Nodup)
    (hreg : ∀ u, u ∉ L.map T.tail → T.deg u = 6)
    (hEd : ∀ e ∈ E, T.rev (dart T L d₀ e.1) = dart T L d₀ e.2) (ok : okb dg E C = true) :
    shut C = true ∧ ∃ (S : Finset D) (φ : D → LDart), Dev T S φ ∧
      (∀ d, d ∈ S ↔ ∃ i < C.length, dart T L d₀ ((C.getD i (0,0,0)).1, (C.getD i (0,0,0)).2.1) = d) ∧
      (∀ i < C.length, φ (dart T L d₀ ((C.getD i (0,0,0)).1, (C.getD i (0,0,0)).2.1)) = pos C i) ∧
      (∀ i < C.length, T.rev (dart T L d₀ (fin dg (C.getD i (0,0,0)))) =
        dart T L d₀ ((C.getD ((i+1) % C.length) (0,0,0)).1, (C.getD ((i+1) % C.length) (0,0,0)).2.1)) := by
  classical
  simp only [okb, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true,
    List.mem_range, bne_iff_ne, ne_eq, beq_iff_eq, List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨m0, o1⟩, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩ := ok
  set m := C.length with hm
  let c : ℕ → Cn := fun i => C.getD i (0,0,0)
  let e : ℕ → D := fun i => dart T L d₀ ((c i).1, (c i).2.1)
  have cm : ∀ i < m, c i ∈ C := fun i hi => by
    change C.getD i _ ∈ C
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have cx : ∀ x ∈ C, ∃ i < m, c i = x := fun x hx => by
    obtain ⟨i, hi, h⟩ := List.getElem_of_mem hx
    exact ⟨i, hi, by change C.getD i _ = x; rw [List.getD_eq_getElem _ _ hi]; exact h⟩
  have len : dg.length = L.length := by rw [← hdg, List.length_map]
  have hdeg : ∀ v < dg.length, T.deg (T.tail (L.getD v d₀)) = dg.getD v 0 := fun v hv => by
    have hv' : v < L.length := len ▸ hv
    subst hdg
    rw [List.getD_eq_getElem _ _ hv', List.getD_eq_getElem _ _ hv, List.getElem_map]
  have tinj : ∀ v < dg.length, ∀ w < dg.length, T.tail (L.getD v d₀) = T.tail (L.getD w d₀) → v = w := by
    intro v hv w hw h
    have hv' : v < L.length := len ▸ hv
    have hw' : w < L.length := len ▸ hw
    rw [List.getD_eq_getElem _ _ hv', List.getD_eq_getElem _ _ hw'] at h
    refine (List.Nodup.getElem_inj_iff hnd (i := v) (hi := by simpa using hv') (j := w)
      (hj := by simpa using hw')).mp ?_
    rw [List.getElem_map, List.getElem_map]; exact h
  have dt : ∀ v o, T.tail (dart T L d₀ (v, o)) = T.tail (L.getD v d₀) := fun v o => T.tail_vrot_iterate _ _
  have dinj : ∀ v < dg.length, ∀ o < dg.getD v 0, ∀ w < dg.length, ∀ o' < dg.getD w 0,
      dart T L d₀ (v, o) = dart T L d₀ (w, o') → v = w ∧ o = o' := by
    intro v hv o ho w hw o' ho' h
    have hvw := tinj v hv w hw (by rw [← dt v o, h, dt])
    subst hvw
    exact ⟨rfl, iter_inj T _ (by rw [hdeg v hv]; exact ho) (by rw [hdeg v hv]; exact ho') h⟩
  have mem : ∀ v < dg.length, T.tail (L.getD v d₀) ∈ L.map T.tail := fun v hv => by
    have hv' : v < L.length := len ▸ hv
    rw [List.getD_eq_getElem _ _ hv']; exact List.mem_map_of_mem (List.getElem_mem hv')
  have rotd : ∀ v < dg.length, ∀ o j, dart T L d₀ (v, (o + j) % dg.getD v 0) =
      (T.vrot ^[j]) (dart T L d₀ (v, o)) := fun v hv o j => by
    change (T.vrot ^[(o + j) % _]) (L.getD v d₀) = (T.vrot ^[j]) ((T.vrot ^[o]) (L.getD v d₀))
    rw [← hdeg v hv, vrot_mod, add_comm, Function.iterate_add_apply]
  -- the dart after a corner
  have ef : ∀ i < m, dart T L d₀ (fin dg (c i)) = (T.vrot ^[(c i).2.2]) (e i) := fun i hi =>
    rotd _ (o1 _ (cm i hi)).1.1 _ _
  have nm : ∀ i, (i + 1) % m < m := fun i => Nat.mod_lt _ m0
  have hrev : ∀ i < m, T.rev (dart T L d₀ (fin dg (c i))) = e ((i + 1) % m) := fun i hi => by
    rcases o2 i hi with h | h
    · exact hEd _ h
    · have := hEd _ h
      change T.rev (e ((i + 1) % m)) = _ at this
      rw [← this, T.rev_rev]
  let S : Finset D := (Finset.range m).image e
  have memS : ∀ d, d ∈ S ↔ ∃ i < m, e i = d := fun d => by simp [S]
  have hfin : ∀ i < m, ∃ k < m, dart T L d₀ (fin dg (c k)) = e i := fun i hi => by
    obtain ⟨x, hx, h⟩ := o4 _ (cm i hi)
    obtain ⟨k, hk, rfl⟩ := cx x hx
    exact ⟨k, hk, by rw [h]⟩
  have hS : ∀ d ∈ S, T.rev d ∈ S := fun d hd => by
    obtain ⟨i, hi, rfl⟩ := (memS d).mp hd
    obtain ⟨k, hk, h⟩ := hfin i hi
    rw [← h, hrev k hk]
    exact (memS _).mpr ⟨_, nm k, rfl⟩
  have fS : ∀ i < m, dart T L d₀ (fin dg (c i)) ∈ S := fun i hi => by
    have := hS _ ((memS _).mpr ⟨_, nm i, rfl⟩ : e ((i + 1) % m) ∈ S)
    rwa [← hrev i hi, T.rev_rev] at this
  have et : ∀ i, T.tail (e i) = T.tail (L.getD (c i).1 d₀) := fun i => dt _ _
  have reach : ∀ i < m, Relation.ReflTransGen (SStep T S) (T.tail (e 0)) (T.tail (e i)) := fun i => by
    induction i with
    | zero => intro _; exact .refl
    | succ i ih =>
      intro hi
      refine (ih (by omega)).tail ⟨_, fS i (by omega), ?_, ?_⟩
      · rw [ef i (by omega), T.tail_vrot_iterate]
      · have := hrev i (by omega)
        rw [Nat.mod_eq_of_lt hi] at this
        rw [← this]; rfl
  obtain ⟨φ₀, h0⟩ := exists_dev hC hE hc hS (u := T.tail (e 0)) (U := (L.map T.tail).toFinset)
    (fun v hv => by
      rw [List.mem_toFinset] at hv
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
      obtain ⟨x, hx, h⟩ := o5 j (len ▸ hj)
      obtain ⟨i, hi, rfl⟩ := cx x hx
      have := reach i hi
      rwa [et i, h, List.getD_eq_getElem _ _ hj] at this)
    (fun d hd => by
      obtain ⟨i, hi, rfl⟩ := (memS d).mp hd
      rw [List.mem_toFinset, et]; exact mem _ (o1 _ (cm i hi)).1.1)
    (fun v hv => hreg v fun h => hv (List.mem_toFinset.mpr h))
    (by
      rw [List.sum_toFinset _ hnd, List.map_map]
      have e1 : (L.map ((fun v => (T.deg v : ℤ) - 6) ∘ T.tail)) = dg.map fun x : ℕ => (x : ℤ) - 6 := by
        rw [← hdg, List.map_map]; rfl
      rw [e1]
      have : ∀ l : List ℕ, (l.map fun x : ℕ => (x : ℤ) - 6).sum = (l.sum : ℤ) - 6 * l.length := fun l => by
        induction l with
        | nil => simp
        | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.sum_cons, List.length_cons]; push_cast; ring
      rw [this, o7]; push_cast; ring)
  let a := -(φ₀ (e 0)).2
  let φ : D → LDart := fun d => isom a (-(Eisenstein.rot a * (φ₀ (e 0)).1)) (φ₀ d)
  have h : Dev T S φ := h0.isom _ _
  have start : φ (e 0) = (0, 0) := Prod.ext (add_neg_cancel _) (add_neg_cancel _)
  have clean : ∀ i < m, ∀ j, 0 < j → j < (c i).2.2 → (T.vrot ^[j]) (e i) ∉ S := by
    intro i hi j j0 hj hmem
    obtain ⟨k, hk, hk'⟩ := (memS _).mp hmem
    have a1 := o1 _ (cm i hi)
    have a2 := o1 _ (cm k hk)
    have e1 : (T.vrot ^[j]) (e i) = dart T L d₀ ((c i).1, ((c i).2.1 + j) % dg.getD (c i).1 0) := (rotd _ a1.1.1 _ _).symm
    rw [e1] at hk'
    have := dinj _ a2.1.1 _ a2.1.2 _ a1.1.1 _ (Nat.mod_lt _ (by omega)) hk'
    rcases o3 _ (cm i hi) _ (cm k hk) with h | h
    · exact h this.1.symm
    · rcases h j hj with h | h
      · omega
      · exact h this.2.symm
  have step : ∀ i < m, φ (e ((i + 1) % m)) = next (φ (e i)) (c i).2.2 := fun i hi => by
    have h1 := turn h (e i) (o1 _ (cm i hi)).2 (clean i hi)
    rw [← ef i hi] at h1
    rw [← hrev i hi]
    have h2 : φ (T.rev (dart T L d₀ (fin dg (c i)))) = stdRev (back T φ (dart T L d₀ (fin dg (c i)))) := by
      rw [back, stdRev_rev]
    rw [h2, h1]; rfl
  have hp : ∀ i < m, φ (e i) = pos C i := fun i => by
    induction i with
    | zero => intro _; exact start
    | succ i ih =>
      intro hi
      have := step i (by omega)
      rw [Nat.mod_eq_of_lt hi, ih (by omega)] at this
      exact this
  have einj : Set.InjOn e (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    have hi : i < m := by simpa using hi
    have hj : j < m := by simpa using hj
    have a1 := o1 _ (cm i hi)
    have a2 := o1 _ (cm j hj)
    obtain ⟨h1, h2⟩ := dinj _ a1.1.1 _ a1.1.2 _ a2.1.1 _ a2.1.2 hij
    refine (List.Nodup.getElem_inj_iff o6 (i := i) (hi := by simpa using hi) (j := j)
      (hj := by simpa using hj)).mp ?_
    rw [List.getElem_map, List.getElem_map]
    have g1 : C[i] = c i := (List.getD_eq_getElem _ _ hi).symm
    have g2 : C[j] = c j := (List.getD_eq_getElem _ _ hj).symm
    rw [g1, g2, h1, h2]
  have total : ∑ i ∈ Finset.range m, sweep 0 (φ (e i)) = -2 := by
    rw [← sum_sweep h hN 0]
    exact (Finset.sum_image (f := fun d => sweep 0 (φ d)) einj).symm
  have walk : ∀ n j, j + n = m → go (C.drop j) (φ (e (j % m)), ∑ i ∈ Finset.range j, sweep 0 (φ (e i))) =
      ((0, 0), -2) := fun n => by
    induction n with
    | zero =>
      intro j hj
      obtain rfl : j = m := by omega
      rw [List.drop_of_length_le (by omega), Nat.mod_self, start, total]; rfl
    | succ n ih =>
      intro j hj
      have hj' : j < m := by omega
      rw [List.drop_eq_getElem_cons hj', Nat.mod_eq_of_lt hj']
      have g1 : C[j] = c j := (List.getD_eq_getElem _ _ hj').symm
      rw [g1]
      change go _ (next (φ (e j)) _, _ + sweep 0 (φ (e j))) = _
      rw [← step j hj', ← Finset.sum_range_succ (fun i => sweep 0 (φ (e i)))]
      exact ih (j + 1) (by omega)
  refine ⟨?_, S, φ, h, memS, hp, hrev⟩
  have := walk m 0 (by omega)
  rw [Nat.zero_mod, start, Finset.sum_range_zero, List.drop_zero] at this
  exact decide_eq_true this
end Tour
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
/-! ## A development covering the lattice at most once, and the budget on it -/
section Sheet
variable {V D : Type*} {T : DartTriangulation V D} {S : Finset D} {φ : D → LDart}
/-- Two functions on the darts of the lattice with the same jumps differ by a constant; here the
number of darts over a lattice dart is found this way. -/
theorem layers [DecidableEq D] (h : Dev T S φ) (hC : Counts T) (g : LDart → ℤ) (F₁ : Finset LDart)
    (g0 : ∀ l, l ∉ F₁ → g l = 0) (g1 : ∀ l, g (stdFnext l) = g l)
    (g2 : ∀ l, g (stdRev l) - ((S.filter fun d => φ d = stdRev l).card : ℤ) =
      g l - ((S.filter fun d => φ d = l).card : ℤ)) (l : LDart) :
    ({d | φ d = l}.ncard : ℤ) = 1 + g l := by
  classical
  obtain ⟨hfin, F, h1, -⟩ := hC S φ h
  let s : LDart → ℤ := fun l => ((S.filter fun d => φ d = l).card : ℤ)
  let k : LDart → ℤ := fun l => ({d | φ d = l}.ncard : ℤ) - 1 - g l
  have k1 : ∀ l, k (stdFnext l) = k l := fun l => by
    change (({d | φ d = stdFnext l}.ncard : ℕ) : ℤ) - 1 - _ = (({d | φ d = l}.ncard : ℕ) : ℤ) - 1 - _
    rw [ncard_perm φ T.fnext l (stdFnext l) (fun d => by
      rw [h.fnext]; exact stdFnext.injective.eq_iff), g1]
  have split : ∀ l, (({d | φ d = l}.ncard : ℕ) : ℤ) = ({d | d ∉ S ∧ φ d = l}.ncard : ℤ) + s l :=
    fun l => by
      have e1 : {d | φ d = l} = {d | d ∉ S ∧ φ d = l} ∪ ↑(S.filter fun d => φ d = l) := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.coe_filter]
        tauto
      have e2 : Disjoint {d | d ∉ S ∧ φ d = l} (↑(S.filter fun d => φ d = l) : Set D) := by
        rw [Set.disjoint_left]
        intro d hd hd'
        exact hd.1 (Finset.mem_filter.mp (Finset.mem_coe.mp hd')).1
      rw [e1, Set.ncard_union_eq e2 ((hfin l).subset fun d hd => hd.2) (Finset.finite_toSet _),
        Set.ncard_coe_finset]
      push_cast; rfl
  have hrS : ∀ d, T.rev d ∈ S ↔ d ∈ S := fun d =>
    ⟨fun hd => by have := h.symm _ hd; rwa [T.rev_rev] at this, h.symm d⟩
  have out : ∀ l, ({d | d ∉ S ∧ φ d = stdRev l}.ncard : ℤ) = ({d | d ∉ S ∧ φ d = l}.ncard : ℤ) :=
    fun l => by
      have e : {d | d ∉ S ∧ φ d = stdRev l} = T.rev '' {d | d ∉ S ∧ φ d = l} := by
        ext d
        constructor
        · rintro ⟨hd, e⟩
          exact ⟨T.rev d, ⟨fun h' => hd ((hrS d).mp h'), by rw [h.rev d hd, e, stdRev_rev]⟩,
            T.rev_rev d⟩
        · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
          exact ⟨fun h' => hx ((hrS x).mp h'), h.rev x hx⟩
      rw [e, Set.ncard_image_of_injective _ T.rev.injective]
  have k2 : ∀ l, k (stdRev l) = k l := fun l => by
    have := g2 l
    change (({d | φ d = stdRev l}.ncard : ℕ) : ℤ) - 1 - _ = (({d | φ d = l}.ncard : ℕ) : ℤ) - 1 - _
    rw [split, split, out]
    change _ + ((S.filter fun d => φ d = stdRev l).card : ℤ) - 1 - _ =
      _ + ((S.filter fun d => φ d = l).card : ℤ) - 1 - _
    linarith
  have k3 : ∀ z c, k (z, c + 1) = k (z, c) := fun z c => by
    have e : stdRev (stdFnext.symm (z, c)) = (z, c + 1) := stdVrot_eq (z, c)
    rw [← e, k2, ← k1, Equiv.apply_symm_apply]
  have k4 : ∀ z (n : ℕ) c, k (z, c + (n : ZMod 6)) = k (z, c) := fun z n c => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, k3, ih]
  have k5 : ∀ z c c', k (z, c) = k (z, c') := fun z c c' => by
    have := k4 z (c - c').val c'
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  have k6 : ∀ z, k (z + 1, 0) = k (z, 0) := fun z => by
    have : stdFnext (z, 0) = (z + 1, 2) := Prod.ext rfl (zero_add _)
    rw [← k1 (z, 0), this]; exact k5 _ _ _
  have k7 : ∀ z (n : ℕ), k (z + n, 0) = k (z, 0) := fun z n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, k6, ih]
  have kF : ∀ l, l ∉ F ∪ F₁ → k l = 0 := fun l hl => by
    rw [Finset.mem_union, not_or] at hl
    change (({d | φ d = l}.ncard : ℕ) : ℤ) - 1 - _ = 0
    rw [h1 l hl.1, g0 l hl.2]; rfl
  have re : ∀ n : ℕ, ((n : Eisenstein)).re = n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, Eisenstein.add_re, ih]; push_cast; rfl
  have k0 : k l = 0 := by
    obtain ⟨z, c⟩ := l
    rw [k5 z c 0]
    have inj : Function.Injective fun n : ℕ => ((z + n, 0) : LDart) := fun a b hab => by
      have := congrArg Eisenstein.re (Prod.mk.inj hab).1
      rw [Eisenstein.add_re, Eisenstein.add_re, re, re] at this
      omega
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset ((F ∪ F₁).preimage _ inj.injOn)
    rw [← k7 z n]
    exact kF _ fun h => hn (Finset.mem_preimage.mpr h)
  have : (({d | φ d = l}.ncard : ℕ) : ℤ) - 1 - g l = 0 := k0
  linarith
end Sheet
section Refute
variable {V D : Type*} {T : DartTriangulation V D}
def rv (N : List (LDart × LDart)) (l : LDart) : LDart := (N.lookup l).getD (stdRev l)
def vr (N : List (LDart × LDart)) (l : LDart) : LDart := rv N (stdFnext (stdFnext l))
def val (G : List (LDart × ℤ)) (l : LDart) : ℤ := (G.lookup l).getD 0
def small (l : LDart) : Bool := decide (l.1.re.natAbs ≤ 3) && decide (l.1.im.natAbs ≤ 3)
def box : List LDart := (List.range 13).flatMap fun x : ℕ => (List.range 13).flatMap fun y : ℕ =>
  (List.range 6).map fun k : ℕ => (⟨(x : ℤ) - 6, (y : ℤ) - 6⟩, (k : ZMod 6))
def idx (C : List Cn) (p : ℕ × ℕ) : ℕ := C.findIdx fun x => (x.1, x.2.1) == p
/-- The budget conditions near the slit. -/
def boxok (I : List LDart) (N : List (LDart × LDart)) (G : List (LDart × ℤ)) (B : List LDart) (q : ℤ) : Bool :=
  box.all (fun l => I.contains l || (
    let a := val G l
    let h := val G (stdFnext l)
    let o := val G (stdFnext (stdFnext l))
    decide (val G (vr N l) = a) && decide (a + h - 2 * o ≤ 2 * q) &&
    (B.contains l || decide (a + h - o - val G (stdFnext (stdFnext (rv N l))) ≤ q)) &&
    decide (5 * (a - h) ≤ 12 * q) &&
    decide (5 * (2 * a - h - val G (stdFnext (vr N (vr N (vr N l))))) ≤ 12 * q)))
/-- The test function given by `G / q`, its exceptional edges `B`, on the complement of the lattice
darts `I`; the pairs `N` say how the slit darts are glued. -/
def rest (dg : List ℕ) (C : List Cn) (I : List LDart) (N : List (LDart × LDart))
    (G : List (LDart × ℤ)) (B : List LDart) (q : ℤ) : Bool :=
  let P := (List.range C.length).map (pos C)
  decide (N = (List.range C.length).map fun i =>
    (pos C (idx C (fin dg (C.getD i (0, 0, 0)))), pos C ((i + 1) % C.length))) &&
  decide P.Nodup && I.all (fun l => I.contains (stdFnext l)) &&
  (I ++ P).all (fun l => decide (((if stdRev l ∈ I then -1 else 0 : ℤ)) - (if stdRev l ∈ P then 1 else 0) =
    (if l ∈ I then -1 else 0) - (if l ∈ P then 1 else 0))) &&
  decide (0 < q) && I.all small && P.all small && (G.map Prod.fst).all small && B.all small &&
  B.all (fun l => B.contains (rv N l)) &&
  (List.range dg.length).all (fun v => decide (idx C (v, 0) < C.length)) &&
  C.all (fun x => decide (idx C (fin dg x) < C.length)) &&
  decide ((200 + 15 * (B.length : ℤ)) * q ≤ 60 * ((List.range dg.length).map fun v =>
    val G (pos C (idx C (v, 0))) * ((dg.getD v 0 : ℤ) - 6)).sum)
def good (dg : List ℕ) (C : List Cn) (I : List LDart) (N : List (LDart × LDart))
    (G : List (LDart × ℤ)) (B : List LDart) (q : ℤ) : Bool := rest dg C I N G B q && boxok I N G B q
lemma idx_spec {C : List Cn} {p : ℕ × ℕ} (h : idx C p < C.length) :
    ((C.getD (idx C p) (0,0,0)).1, (C.getD (idx C p) (0,0,0)).2.1) = p := by
  have := List.findIdx_getElem (w := h)
  rw [List.getD_eq_getElem _ _ h]
  exact eq_of_beq this
lemma lookup_mem {α β : Type*} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨c, d⟩ := x
    rw [List.lookup_cons] at h
    cases hc : a == c <;> rw [hc] at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rw [eq_of_beq hc, ← Option.some.inj h]; exact List.mem_cons_self
lemma lookup_none {α β : Type*} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α}
    (h : l.lookup a = none) : ∀ b, (a, b) ∉ l := by
  induction l with
  | nil => intro b hb; cases hb
  | cons x l ih =>
    obtain ⟨c, d⟩ := x
    rw [List.lookup_cons] at h
    cases hc : a == c <;> rw [hc] at h
    · intro b hb
      rcases List.mem_cons.mp hb with e | e
      · rw [beq_iff_eq.mpr (Prod.mk.inj e).1] at hc; cases hc
      · exact ih h b e
    · cases h
def Far (n : ℕ) (l : LDart) : Prop := n < l.1.re.natAbs ∨ n < l.1.im.natAbs
lemma rot_small : ∀ k : ZMod 6, (Eisenstein.rot k).re.natAbs ≤ 1 ∧ (Eisenstein.rot k).im.natAbs ≤ 1 := by
  decide
lemma Far.fnext {n : ℕ} {l : LDart} (h : Far (n + 1) l) : Far n (stdFnext l) := by
  have := rot_small l.2
  have e1 : (stdFnext l).1.re = l.1.re + (Eisenstein.rot l.2).re := rfl
  have e2 : (stdFnext l).1.im = l.1.im + (Eisenstein.rot l.2).im := rfl
  unfold Far at *; rw [e1, e2]; omega
lemma Far.rev {n : ℕ} {l : LDart} (h : Far (n + 1) l) : Far n (stdRev l) := by
  have := rot_small l.2
  have e1 : (stdRev l).1.re = l.1.re + (Eisenstein.rot l.2).re := rfl
  have e2 : (stdRev l).1.im = l.1.im + (Eisenstein.rot l.2).im := rfl
  unfold Far at *; rw [e1, e2]; omega
lemma Far.mono {n k : ℕ} (hk : k ≤ n) {l : LDart} (h : Far n l) : Far k l := by unfold Far at *; omega
lemma far_not_small {l : LDart} (h : Far 3 l) : small l ≠ true := fun h' => by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq] at h'
  unfold Far at h; omega
lemma mem_box {l : LDart} (h : ¬ Far 6 l) : l ∈ box := by
  obtain ⟨⟨x, y⟩, k⟩ := l
  unfold Far at h
  dsimp only at h
  simp only [box, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨(x + 6).toNat, by omega, (y + 6).toNat, by omega, k.val, ZMod.val_lt k, ?_⟩
  refine Prod.ext (Eisenstein.ext ?_ ?_) (ZMod.natCast_zmod_val k)
  · change ((x + 6).toNat : ℤ) - 6 = x; omega
  · change ((y + 6).toNat : ℤ) - 6 = y; omega
/-- A slit tree whose development is a single sheet, with a test function breaking the budget. -/
theorem refute [DecidableEq V] [DecidableEq D] (hC : Closes T) (hE : Exact T) (hc : IsConnected T)
    (hN : Counts T) (bud : TBud T) (L : List D) (d₀ : D) (dg : List ℕ) (E : List ((ℕ × ℕ) × ℕ × ℕ))
    (C : List Cn) (hdg : L.map (fun d => T.deg (T.tail d)) = dg) (hnd : (L.map T.tail).Nodup)
    (hreg : ∀ u, u ∉ L.map T.tail → T.deg u = 6)
    (hEd : ∀ e ∈ E, T.rev (dart T L d₀ e.1) = dart T L d₀ e.2) (ok : okb dg E C = true)
    (I : List LDart) (N : List (LDart × LDart)) (G : List (LDart × ℤ)) (B : List LDart) (q : ℤ)
    (hg : good dg C I N G B q = true) : False := by
  classical
  obtain ⟨-, S, φ, h, memS, hp, hrev⟩ := tour hC hE hc hN L d₀ dg E C hdg hnd hreg hEd ok
  simp only [good, rest, boxok, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nN, nP⟩, gI⟩, gP⟩, q0⟩, sI⟩, sP⟩, sG⟩, sB⟩, rB⟩, gv⟩, gF⟩, ge⟩, gb⟩ := hg
  set m := C.length with hm
  let P := (List.range m).map (pos C)
  let e : ℕ → D := fun i => dart T L d₀ ((C.getD i (0,0,0)).1, (C.getD i (0,0,0)).2.1)
  have memP : ∀ l, l ∈ P ↔ ∃ i < m, pos C i = l := fun l => by simp [P]
  rw [List.all_eq_true] at gI gP sI sP sG sB rB gb gv gF
  have gI' : ∀ l ∈ I, stdFnext l ∈ I := fun l hl => List.contains_iff_mem.mp (gI l hl)
  -- the number of slit darts over a lattice dart
  have cS : ∀ l, ((S.filter fun d => φ d = l).card : ℤ) = if l ∈ P then 1 else 0 := fun l => by
    split_ifs with hl
    · obtain ⟨i, hi, hil⟩ := (memP l).mp hl
      have : S.filter (fun d => φ d = l) = {e i} := by
        ext d
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨j, hj, rfl⟩ := (memS d).mp h1
          rw [hp j hj, ← hil] at h2
          have : j = i := by
            refine (List.Nodup.getElem_inj_iff nP (i := j) (hi := by simpa using hj) (j := i)
              (hj := by simpa using hi)).mp ?_
            simpa using h2
          rw [this]
        · rintro rfl
          exact ⟨(memS _).mpr ⟨i, hi, rfl⟩, (hp i hi).trans hil⟩
      rw [this]; rfl
    · rw [Finset.card_eq_zero.mpr]; · rfl
      refine Finset.filter_eq_empty_iff.mpr fun d hd hl' => hl ?_
      obtain ⟨j, hj, rfl⟩ := (memS d).mp hd
      exact (memP l).mpr ⟨j, hj, (hp j hj).symm.trans hl'⟩
  have cnt := layers h hN (fun l => if l ∈ I then -1 else 0) I.toFinset
    (fun l hl => if_neg fun h => hl (List.mem_toFinset.mpr h))
    (fun l => by
      have : stdFnext l ∈ I ↔ l ∈ I := ⟨fun h => by
        have := gI' _ (gI' _ h)
        rwa [show stdFnext (stdFnext (stdFnext l)) = l from stdLattice.fnext_cube l] at this, gI' l⟩
      simp only [this])
    (fun l => by
      rw [cS, cS]
      by_cases h1 : l ∈ I ++ P
      · exact of_decide_eq_true (gP l h1)
      by_cases h2 : stdRev l ∈ I ++ P
      · have := of_decide_eq_true (gP _ h2)
        rw [stdRev_rev] at this; exact this.symm
      rw [List.mem_append, not_or] at h1 h2
      rw [if_neg h1.1, if_neg h1.2, if_neg h2.1, if_neg h2.2])
  have ffin := (hN S φ h).1
  have inj : Function.Injective φ := fun d d' hd => by
    have h1 : {x | φ x = φ d'}.ncard ≤ 1 := by
      have := cnt (φ d')
      split_ifs at this <;> omega
    exact (Set.ncard_le_one (ffin _)).mp h1 d hd d' rfl
  have offI : ∀ d, φ d ∉ I := fun d hd => by
    have h1 := cnt (φ d)
    rw [if_pos hd] at h1
    have h2 : {x | φ x = φ d}.ncard = 0 := by omega
    rw [Set.ncard_eq_zero (ffin _)] at h2
    exact (h2 ▸ (rfl : φ d = φ d) : d ∈ (∅ : Set D))
  -- the gluing pairs
  have hidx : ∀ x ∈ C, idx C (fin dg x) < m := fun x hx =>
    of_decide_eq_true (gF x hx)
  have nspec : ∀ l l', (l, l') ∈ N → ∃ d ∈ S, φ d = l ∧ φ (T.rev d) = l' := fun l l' hl => by
    rw [nN] at hl
    obtain ⟨i, hi, hl⟩ := List.mem_map.mp hl
    rw [List.mem_range] at hi
    have hk := hidx (C.getD i (0,0,0)) (by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    have hk' := idx_spec hk
    refine ⟨e (idx C (fin dg (C.getD i (0,0,0)))), (memS _).mpr ⟨_, hk, rfl⟩, ?_, ?_⟩
    · rw [hp _ hk]; exact congrArg Prod.fst hl
    · change φ (T.rev (dart T L d₀ _)) = _
      rw [hk', hrev i hi, hp _ (Nat.mod_lt _ (by omega))]; exact congrArg Prod.snd hl
  have ncov : ∀ d ∈ S, ∃ l', (φ d, l') ∈ N := fun d hd => by
    have h1 := h.symm d hd
    obtain ⟨j, hj, hj'⟩ := (memS _).mp h1
    have hi : (j + m - 1) % m < m := Nat.mod_lt _ (by omega)
    have hij : ((j + m - 1) % m + 1) % m = j := by
      rw [Nat.mod_add_mod, show j + m - 1 + 1 = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have h2 := hrev _ hi
    rw [hij, hj'] at h2
    have h3 := T.rev.injective h2
    have hk := hidx (C.getD ((j + m - 1) % m) (0,0,0)) (by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    have h4 := hp _ hk
    rw [idx_spec hk, h3] at h4
    refine ⟨pos C j, ?_⟩
    rw [nN, h4]
    refine List.mem_map.mpr ⟨_, List.mem_range.mpr hi, ?_⟩
    rw [hij]
  have hr : ∀ d, φ (T.rev d) = rv N (φ d) := fun d => by
    unfold rv
    rcases hl : N.lookup (φ d) with _ | l'
    · by_cases hd : d ∈ S
      · obtain ⟨l', h1⟩ := ncov d hd
        exact (lookup_none hl l' h1).elim
      · exact h.rev d hd
    · obtain ⟨d', -, h1, h2⟩ := nspec _ _ (lookup_mem hl)
      rw [← inj h1]; exact h2
  have hv : ∀ d, φ (T.vrot d) = vr N (φ d) := fun d => by
    unfold vr
    rw [← h.fnext, ← h.fnext, ← hr, ← T.fnext_symm_eq]; rfl
  -- away from the slit nothing happens
  have Nsmall : ∀ l, Far 3 l → N.lookup l = none := fun l hl => by
    rcases h1 : N.lookup l with _ | l'
    · rfl
    · obtain ⟨d, hd, h2, -⟩ := nspec _ _ (lookup_mem h1)
      obtain ⟨j, hj, rfl⟩ := (memS d).mp hd
      exact (far_not_small hl (sP l ((memP l).mpr ⟨j, hj, (hp j hj).symm.trans h2⟩))).elim
  have rfar : ∀ l, Far 3 l → rv N l = stdRev l := fun l hl => by unfold rv; rw [Nsmall l hl]; rfl
  have gfar : ∀ l, Far 3 l → val G l = 0 := fun l hl => by
    unfold val
    rcases h1 : G.lookup l with _ | b
    · rfl
    · exact (far_not_small hl (sG l (List.mem_map_of_mem (lookup_mem h1)))).elim
  have vfar : ∀ l, Far 6 l → vr N l = (l.1, l.2 + 1) := fun l hl => by
    unfold vr
    rw [rfar _ (Far.mono (by omega) ((hl.fnext (n := 5)).fnext (n := 4)))]
    rw [← stdVrot_eq l]
    exact congrArg stdRev (stdLattice.fnext_symm_eq l).symm
  have vfar' : ∀ l, Far 6 l → Far 6 (vr N l) := fun l hl => by rw [vfar l hl]; exact hl
  let g : D → ℤ := fun d => val G (φ d)
  have chk : ∀ d, g (T.vrot d) = g d ∧ g d + g (T.fnext d) - 2 * g (T.fnext (T.fnext d)) ≤ 2 * q ∧
      (φ d ∉ B → g d + g (T.fnext d) - g (T.fnext (T.fnext d)) - g (T.fnext (T.fnext (T.rev d))) ≤ q) ∧
      5 * (g d - g (T.fnext d)) ≤ 12 * q ∧
      5 * (2 * g d - g (T.fnext d) - g (T.fnext ((T.vrot ^[3]) d))) ≤ 12 * q := fun d => by
    have e3 : φ ((T.vrot ^[3]) d) = vr N (vr N (vr N (φ d))) := by
      change φ (T.vrot (T.vrot (T.vrot d))) = _
      rw [hv, hv, hv]
    simp only [g, h.fnext, hv, hr, e3]
    by_cases hf : Far 6 (φ d)
    · have f1 := hf.fnext (n := 5)
      have f2 := f1.fnext (n := 4)
      have f3 : Far 3 (stdFnext (stdFnext (rv N (φ d)))) := by
        rw [rfar _ (hf.mono (by omega))]; exact ((hf.rev (n := 5)).fnext (n := 4)).fnext (n := 3)
      have f4 := (vfar' _ (vfar' _ (vfar' _ hf))).fnext (n := 5)
      rw [gfar _ (hf.mono (by omega)), gfar _ (f1.mono (by omega)), gfar _ (f2.mono (by omega)), gfar _ f3,
        gfar _ (f4.mono (by omega)), gfar _ ((vfar' _ hf).mono (by omega))]
      refine ⟨rfl, ?_, fun _ => ?_, ?_, ?_⟩ <;> omega
    · have := gb _ (mem_box hf)
      rw [Bool.or_eq_true, List.contains_iff_mem] at this
      rcases this with h1 | h1
      · exact (offI d h1).elim
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h1
      obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h1
      exact ⟨a1, a2, fun hB => a3.resolve_left hB, a4, a5⟩
  have qr : (0 : ℝ) < q := by exact_mod_cast q0
  let a : V → ℝ := fun v => (g (T.nonempty_fiber v).choose : ℝ) / q
  have ga : ∀ d d', T.tail d = T.tail d' → g d = g d' := fun d d' hd => by
    obtain ⟨n, hn⟩ := T.vrot_transitive d d' hd
    have hn : (T.vrot ^[n]) d = d' := hn
    have : ∀ n : ℕ, g ((T.vrot ^[n]) d) = g d := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', (chk _).1, ih]
    rw [← hn, this]
  have at_ : ∀ d, a (T.tail d) = (g d : ℝ) / q := fun d => by
    change (g _ : ℝ) / q = _
    rw [ga _ d (T.nonempty_fiber (T.tail d)).choose_spec]
  have ah : ∀ d, a (T.head d) = (g (T.fnext d) : ℝ) / q := fun d => by
    rw [← T.tail_fnext_eq_head, at_]
  let F : Finset D := B.toFinset.preimage φ inj.injOn
  have memF : ∀ d, d ∈ F ↔ φ d ∈ B := fun d => by rw [Finset.mem_preimage, List.mem_toFinset]
  have key := bud a F (L.map T.tail).toFinset
    (fun d hd => by
      rw [memF] at hd ⊢
      rw [hr]; exact List.contains_iff_mem.mp (rB _ hd))
    (fun v hv => hreg v fun h => hv (List.mem_toFinset.mpr h))
    (fun d => by
      have : ((g d + g (T.fnext d) - 2 * g (T.fnext (T.fnext d)) : ℤ) : ℝ) ≤ (2 * q : ℤ) := by
        exact_mod_cast (chk d).2.1
      push_cast at this
      rw [at_, ah, at_, mul_div_assoc', ← add_div, ← sub_div, div_le_iff₀ qr]; exact this)
    (fun d hd => by
      have : ((g d + g (T.fnext d) - g (T.fnext (T.fnext d)) - g (T.fnext (T.fnext (T.rev d))) : ℤ) : ℝ)
          ≤ (q : ℤ) := by exact_mod_cast (chk d).2.2.1 fun h => hd ((memF d).mpr h)
      push_cast at this
      rw [at_, ah, at_, at_, ← add_div, ← sub_div, ← sub_div, div_le_iff₀ qr]; linarith)
    (fun d => by
      have : ((5 * (g d - g (T.fnext d)) : ℤ) : ℝ) ≤ (12 * q : ℤ) := by exact_mod_cast (chk d).2.2.2.1
      push_cast at this
      rw [at_, ah, ← sub_div, div_le_iff₀ qr]; linarith)
    (fun d => by
      have : ((5 * (2 * g d - g (T.fnext d) - g (T.fnext ((T.vrot ^[3]) d))) : ℤ) : ℝ) ≤ (12 * q : ℤ) := by
        exact_mod_cast (chk d).2.2.2.2
      push_cast at this
      rw [at_, ah, ah, mul_div_assoc', ← sub_div, ← sub_div, div_le_iff₀ qr]; linarith)
  have cF : F.card ≤ B.length :=
    (Finset.card_le_card_of_injOn φ (fun d hd => List.mem_toFinset.mpr ((memF d).mp hd)) inj.injOn).trans
      (List.toFinset_card_le B)
  have hsum : ∑ v ∈ (L.map T.tail).toFinset, a v * ((T.deg v : ℝ) - 6) =
      ((((List.range dg.length).map fun v => val G (pos C (idx C (v, 0))) * ((dg.getD v 0 : ℤ) - 6)).sum : ℤ) : ℝ)
        / q := by
    have eL : L = (List.range L.length).map fun v => L.getD v d₀ := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h1]
    have len : dg.length = L.length := by rw [← hdg, List.length_map]
    rw [List.sum_toFinset _ hnd, List.map_map, len]
    conv_lhs => rw [eL, List.map_map]
    have at' : ∀ v ∈ List.range L.length, ((fun v => a v * ((T.deg v : ℝ) - 6)) ∘ T.tail) (L.getD v d₀) =
        ((val G (pos C (idx C (v, 0))) * ((dg.getD v 0 : ℤ) - 6) : ℤ) : ℝ) / q := fun v hv => by
      have hv' := List.mem_range.mp hv
      have hk : idx C (v, 0) < m := of_decide_eq_true (gv v (by rw [len]; exact hv))
      have h4 := hp _ hk
      rw [idx_spec hk] at h4
      have h5 : T.deg (T.tail (L.getD v d₀)) = dg.getD v 0 := by
        rw [← hdg, List.getD_eq_getElem _ _ hv', List.getD_eq_getElem _ _ (by simpa using hv'),
          List.getElem_map]
      change a (T.tail (L.getD v d₀)) * ((T.deg (T.tail (L.getD v d₀)) : ℝ) - 6) = _
      rw [at_, h5]
      change (val G (φ (L.getD v d₀)) : ℝ) / q * _ = _
      rw [show φ (L.getD v d₀) = _ from h4]
      push_cast; ring
    refine (congrArg List.sum (List.map_congr_left (g := fun v =>
      ((val G (pos C (idx C (v, 0))) * ((dg.getD v 0 : ℤ) - 6) : ℤ) : ℝ) / q) at')).trans ?_
    clear at'
    generalize List.range L.length = l
    induction l with
    | nil => simp
    | cons x l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]; push_cast; ring
  rw [hsum] at key
  have ge' : (((200 + 15 * (B.length : ℤ)) * q : ℤ) : ℝ) ≤ ((60 * ((List.range dg.length).map fun v =>
    val G (pos C (idx C (v, 0))) * ((dg.getD v 0 : ℤ) - 6)).sum : ℤ) : ℝ) := by exact_mod_cast ge
  push_cast at ge'
  have cF' : (F.card : ℝ) ≤ B.length := by exact_mod_cast cF
  rw [mul_div_assoc', div_lt_iff₀ qr] at key
  push_cast at key
  nlinarith
end Refute
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
/-! ## One point each of degree 8 and 7 -/
section Shapes
/-- The corners at a point of degree `dv` with leaves at the places `O`. -/
def arm (v dv : ℕ) (dg : List ℕ) : List ℕ → ℕ → ℕ → List Cn
  | [], p, _ => [(v, p, dv - p)]
  | o :: O, p, s => (v, p, o - p) :: (s, 0, dg.getD s 0) :: arm v dv dg O o (s + 1)
def cor0 (OX OY D : List ℕ) : List Cn :=
  arm 0 8 (8 :: 7 :: D) OX 0 2 ++ arm 1 7 (8 :: 7 :: D) OY 0 (2 + OX.length)
def corw (OX OY D : List ℕ) (c g : ℕ) : List Cn :=
  arm 0 8 (8 :: 7 :: c :: D) OX 0 3 ++ [(2, 0, g)] ++ arm 1 7 (8 :: 7 :: c :: D) OY 0 (3 + OX.length) ++
    [(2, g, c - g)]
def legs (k : ℕ) (OX OY : List ℕ) : List ((ℕ × ℕ) × ℕ × ℕ) :=
  ((List.range OX.length).map fun i => ((0, OX.getD i 0), (2 + k + i, 0))) ++
    (List.range OY.length).map fun i => ((1, OY.getD i 0), (2 + k + OX.length + i, 0))
/-- The walk again, in integers. -/
def area (k : ℕ) (x y s : ℤ) : ℤ := match k with
  | 0 => s - y | 1 => s + x | 2 => s + (x + y) | 3 => s + y | 4 => s - x | _ => s - (x + y)
def run : List Cn → ℤ → ℤ → ℕ → ℤ → Bool
  | [], x, y, k, s => x == 0 && y == 0 && k == 0 && s == -2
  | c :: l, x, y, k, s =>
    let s' := area k x y s
    match (k + c.2.2) % 6 with
      | 0 => run l (x + 1) y 3 s'
      | 1 => run l x (y + 1) 4 s'
      | 2 => run l (x - 1) (y + 1) 5 s'
      | 3 => run l (x - 1) y 0 s'
      | 4 => run l x (y - 1) 1 s'
      | _ => run l (x + 1) (y - 1) 2 s'
def shut' (C : List Cn) : Bool := run C 0 0 0 0
lemma run_eq : ∀ (C : List Cn) (x y : ℤ) (k : ℕ) (s : ℤ), k < 6 →
    go C ((⟨x, y⟩, (k : ZMod 6)), s) = ((0, 0), -2) → run C x y k s = true := by
  intro C
  induction C with
  | nil =>
    intro x y k s hk h
    have h1 := (Prod.mk.inj h).1
    have h2 : s = -2 := (Prod.mk.inj h).2
    have h3 := congrArg Eisenstein.re (Prod.mk.inj h1).1
    have h4 := congrArg Eisenstein.im (Prod.mk.inj h1).1
    have h5 := congrArg ZMod.val (Prod.mk.inj h1).2
    have h3 : x = 0 := h3
    have h4 : y = 0 := h4
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk] at h5
    have h5 : k = 0 := h5
    subst h2 h3 h4 h5; rfl
  | cons c l ih =>
    intro x y k s hk h
    have e : ((k : ZMod 6) + (c.2.2 : ZMod 6)) = (((k + c.2.2) % 6 : ℕ) : ZMod 6) := by
      rw [ZMod.natCast_mod]; push_cast; rfl
    have hs : s + sweep 0 ((⟨x, y⟩, (k : ZMod 6)) : LDart) = area k x y s := by
      unfold area
      interval_cases k <;> simp [sweep, Eisenstein.det] <;> first | rfl | ring
    unfold run
    change go l (stdRev (⟨x, y⟩, (k : ZMod 6) + (c.2.2 : ZMod 6)), s + sweep 0 _) = _ at h
    rw [hs, e] at h
    have hm : (k + c.2.2) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    generalize (k + c.2.2) % 6 = m at h hm ⊢
    generalize area k x y s = s' at h ⊢
    interval_cases m
    · have q : stdRev (⟨x, y⟩, ((0 : ℕ) : ZMod 6)) = (⟨x + 1, y⟩, ((3 : ℕ) : ZMod 6)) :=
        Prod.ext (Eisenstein.ext rfl (add_zero y)) rfl
      rw [q] at h; exact ih _ _ 3 _ (by norm_num) h
    · have q : stdRev (⟨x, y⟩, ((1 : ℕ) : ZMod 6)) = (⟨x, y + 1⟩, ((4 : ℕ) : ZMod 6)) :=
        Prod.ext (Eisenstein.ext (add_zero x) rfl) rfl
      rw [q] at h; exact ih _ _ 4 _ (by norm_num) h
    · have q : stdRev (⟨x, y⟩, ((2 : ℕ) : ZMod 6)) = (⟨x - 1, y + 1⟩, ((5 : ℕ) : ZMod 6)) :=
        Prod.ext (Eisenstein.ext rfl rfl) rfl
      rw [q] at h; exact ih _ _ 5 _ (by norm_num) h
    · have q : stdRev (⟨x, y⟩, ((3 : ℕ) : ZMod 6)) = (⟨x - 1, y⟩, ((0 : ℕ) : ZMod 6)) :=
        Prod.ext (Eisenstein.ext rfl (add_zero y)) rfl
      rw [q] at h; exact ih _ _ 0 _ (by norm_num) h
    · have q : stdRev (⟨x, y⟩, ((4 : ℕ) : ZMod 6)) = (⟨x, y - 1⟩, ((1 : ℕ) : ZMod 6)) :=
        Prod.ext (Eisenstein.ext (add_zero x) rfl) rfl
      rw [q] at h; exact ih _ _ 1 _ (by norm_num) h
    · have q : stdRev (⟨x, y⟩, ((5 : ℕ) : ZMod 6)) = (⟨x + 1, y - 1⟩, ((2 : ℕ) : ZMod 6)) :=
        Prod.ext (Eisenstein.ext rfl rfl) rfl
      rw [q] at h; exact ih _ _ 2 _ (by norm_num) h
lemma fast {C : List Cn} (h : shut C = true) : shut' C = true :=
  run_eq C 0 0 0 0 (by norm_num) (of_decide_eq_true h)
def SX := (List.range' 1 7).sublists
def SY := (List.range' 1 6).sublists
/-- The lists of places at the first point, in eight parts. -/
def SXp (i : ℕ) : List (List ℕ) := (SX.drop (16 * i)).take 16
lemma SX_part {OX : List ℕ} (h : OX ∈ SX) : ∃ i < 8, OX ∈ SXp i := by
  have e : SX = (List.range 8).flatMap SXp := by decide +kernel
  rw [e, List.mem_flatMap] at h
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, List.mem_range.mp h1, h2⟩
def part0 (D : List ℕ) (i : ℕ) : Bool := (SXp i).all fun OX => SY.all fun OY =>
  OX.length + OY.length != D.length ||
    (okb (8 :: 7 :: D) (((0, 0), (1, 0)) :: legs 0 OX OY) (cor0 OX OY D) && !shut' (cor0 OX OY D))
def all0 (Ds : List (List ℕ)) : Prop := ∀ D ∈ Ds, ∀ i < 8, part0 D i = true
def part (D : List ℕ) (c g : ℕ) (ex : List ℕ → List ℕ → ℕ → Bool) (i : ℕ) : Bool :=
  (SXp i).all fun OX => SY.all fun OY => OX.length + OY.length != D.length ||
    (okb (8 :: 7 :: c :: D) (((0, 0), (2, 0)) :: ((2, g), (1, 0)) :: legs 1 OX OY) (corw OX OY D c g) &&
        (!shut' (corw OX OY D c g) || ex OX OY g))
def allw (Ds : List (List ℕ)) (c : ℕ) (ex : List ℕ → List ℕ → ℕ → Bool) : Prop :=
  ∀ D ∈ Ds, ∀ g ∈ List.range' 2 (c - 3), ∀ i < 8, part D c g ex i = true
lemma none0 : all0 [[5, 5, 5], [4, 5], [5, 4]] := by
  intro D hD i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl <;> interval_cases i <;> decide +kernel
def ex6 (OX OY : List ℕ) (g : ℕ) : Bool :=
    (g == 2 && (OY.contains 1 || OX.contains 7)) || (g == 4 && (OY.contains 6 || OX.contains 1)) ||
    (g == 3 && OX == [4] && OY == [1, 6])
set_option maxHeartbeats 1600000 in
lemma none6 : allw [[5, 5, 5], [4, 5], [5, 4]] 6 ex6 := by
  intro D hD g hg i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rw [List.mem_range'_1] at hg
  have hg : g = 2 ∨ g = 3 ∨ g = 4 := by omega
  rcases hD with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl <;> interval_cases i <;> decide +kernel
def ex5 (OX OY : List ℕ) (g : ℕ) : Bool :=
    (g == 2 && OX == [3] && OY == [2]) || (g == 3 && OX == [5] && OY == [5])
set_option maxHeartbeats 1600000 in
lemma none5 : allw [[5, 5], [4]] 5 ex5 := by
  intro D hD g hg i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rw [List.mem_range'_1] at hg
  have hg : g = 2 ∨ g = 3 := by omega
  rcases hD with rfl | rfl <;> rcases hg with rfl | rfl <;> interval_cases i <;> decide +kernel
lemma none4 : allw [[5]] 4 fun _ _ _ => false := by
  intro D hD g hg i hi
  obtain rfl := List.mem_singleton.mp hD
  rw [List.mem_range'_1] at hg
  obtain rfl : g = 2 := by omega
  interval_cases i <;> decide +kernel
end Shapes
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Codes
/-! Lattice darts written as single numbers, so that the tables are looked up quickly. -/
def iota (c : ℕ) : LDart := (⟨((c / 1000 : ℕ) : ℤ) - 16, ((c / 10 % 100 : ℕ) : ℤ) - 16⟩, ((c % 10 : ℕ) : ZMod 6))
def f1 (c : ℕ) : ℕ := match c % 10 with
  | 0 => c + 1002 | 1 => c + 12 | 2 => c - 988 | 3 => c - 998 | 4 => c - 14 | _ => c + 986
def r1 (c : ℕ) : ℕ := match c % 10 with
  | 0 => c + 1003 | 1 => c + 13 | 2 => c - 987 | 3 => c - 1003 | 4 => c - 13 | _ => c + 987
def In (n c : ℕ) : Prop := n ≤ c / 1000 ∧ n ≤ c / 10 % 100 ∧ c / 10 % 100 + n ≤ 99 ∧ c % 10 < 6
instance (n c : ℕ) : Decidable (In n c) := by unfold In; infer_instance
lemma In.mono {n m c : ℕ} (h : In n c) (hm : m ≤ n) : In m c := by unfold In at *; omega
lemma iota_mk (x y : ℤ) (k c : ℕ) (hx : ((c / 1000 : ℕ) : ℤ) = x + 16) (hy : ((c / 10 % 100 : ℕ) : ℤ) = y + 16)
    (hk : c % 10 = k) : iota c = (⟨x, y⟩, (k : ZMod 6)) := by
  unfold iota; rw [hx, hy, hk]
  exact Prod.ext (Eisenstein.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _)) rfl
lemma f1_in {n c : ℕ} (h : In (n + 1) c) : In n (f1 c) ∧ iota (f1 c) = stdFnext (iota c) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : c = c / 1000 * 1000 + c / 10 % 100 * 10 + c % 10 := by omega
  unfold f1
  rw [show iota c = (⟨((c / 1000 : ℕ) : ℤ) - 16, ((c / 10 % 100 : ℕ) : ℤ) - 16⟩, ((c % 10 : ℕ) : ZMod 6)) from rfl]
  generalize c / 1000 = x at *
  generalize c / 10 % 100 = y at *
  generalize c % 10 = k at *
  subst hc
  interval_cases k
  · have h : In n (x * 1000 + y * 10 + 0 + 1002) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 1) (y - 16 + 0) 2 (x * 1000 + y * 10 + 0 + 1002) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 1 + 12) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 0) (y - 16 + 1) 3 (x * 1000 + y * 10 + 1 + 12) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 2 - 988) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + -1) (y - 16 + 1) 4 (x * 1000 + y * 10 + 2 - 988) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 3 - 998) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + -1) (y - 16 + 0) 5 (x * 1000 + y * 10 + 3 - 998) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 4 - 14) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 0) (y - 16 + -1) 0 (x * 1000 + y * 10 + 4 - 14) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 5 + 986) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 1) (y - 16 + -1) 1 (x * 1000 + y * 10 + 5 + 986) (by omega) (by omega) (by omega)).trans rfl⟩
lemma r1_in {n c : ℕ} (h : In (n + 1) c) : In n (r1 c) ∧ iota (r1 c) = stdRev (iota c) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : c = c / 1000 * 1000 + c / 10 % 100 * 10 + c % 10 := by omega
  unfold r1
  rw [show iota c = (⟨((c / 1000 : ℕ) : ℤ) - 16, ((c / 10 % 100 : ℕ) : ℤ) - 16⟩, ((c % 10 : ℕ) : ZMod 6)) from rfl]
  generalize c / 1000 = x at *
  generalize c / 10 % 100 = y at *
  generalize c % 10 = k at *
  subst hc
  interval_cases k
  · have h : In n (x * 1000 + y * 10 + 0 + 1003) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 1) (y - 16 + 0) 3 (x * 1000 + y * 10 + 0 + 1003) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 1 + 13) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 0) (y - 16 + 1) 4 (x * 1000 + y * 10 + 1 + 13) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 2 - 987) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + -1) (y - 16 + 1) 5 (x * 1000 + y * 10 + 2 - 987) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 3 - 1003) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + -1) (y - 16 + 0) 0 (x * 1000 + y * 10 + 3 - 1003) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 4 - 13) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 0) (y - 16 + -1) 1 (x * 1000 + y * 10 + 4 - 13) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 5 + 987) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 1) (y - 16 + -1) 2 (x * 1000 + y * 10 + 5 + 987) (by omega) (by omega) (by omega)).trans rfl⟩
lemma iota_inj {c d : ℕ} (hc : In 0 c) (hd : In 0 d) (h : iota c = iota d) : c = d := by
  have h1 : ((c / 1000 : ℕ) : ℤ) - 16 = ((d / 1000 : ℕ) : ℤ) - 16 := congrArg (fun l : LDart => l.1.re) h
  have h2 : ((c / 10 % 100 : ℕ) : ℤ) - 16 = ((d / 10 % 100 : ℕ) : ℤ) - 16 := congrArg (fun l : LDart => l.1.im) h
  have h3 : ((c % 10 : ℕ) : ZMod 6).val = ((d % 10 : ℕ) : ZMod 6).val := congrArg (fun l : LDart => l.2.val) h
  unfold In at hc hd
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hc.2.2.2, Nat.mod_eq_of_lt hd.2.2.2] at h3
  omega
lemma lookup_iota {β γ : Type*} (g : β → γ) {c : ℕ} (hc : In 0 c) : ∀ l : List (ℕ × β), (∀ p ∈ l, In 0 p.1) →
    (l.map fun p => (iota p.1, g p.2)).lookup (iota c) = (l.lookup c).map g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p l ih =>
    intro hl
    have h0 := hl p List.mem_cons_self
    rw [List.map_cons, List.lookup_cons, List.lookup_cons, ih fun p hp => hl p (List.mem_cons_of_mem _ hp)]
    by_cases h : c = p.1
    · rw [h, beq_self_eq_true, beq_self_eq_true]; rfl
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr fun e => h (iota_inj hc h0 e)]
lemma contains_iota {l : List ℕ} (hl : ∀ p ∈ l, In 0 p) {c : ℕ} (hc : In 0 c) :
    (l.map iota).contains (iota c) = l.contains c := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨d, hd, e⟩ => iota_inj (hl d hd) hc e ▸ hd, fun h => ⟨c, h, rfl⟩⟩
def rv' (N : List (ℕ × ℕ)) (c : ℕ) : ℕ := (N.lookup c).getD (r1 c)
def vr' (N : List (ℕ × ℕ)) (c : ℕ) : ℕ := rv' N (f1 (f1 c))
def val' (G : List (ℕ × ℤ)) (c : ℕ) : ℤ := (G.lookup c).getD 0
def boxc : List ℕ := (List.range 13).flatMap fun x => (List.range 13).flatMap fun y =>
  (List.range 6).map fun k => (x + 10) * 1000 + (y + 10) * 10 + k
def boxok' (I : List ℕ) (N : List (ℕ × ℕ)) (G : List (ℕ × ℤ)) (B : List ℕ) (q : ℤ) : Bool :=
  I.all (fun c => decide (In 0 c)) && N.all (fun p => decide (In 0 p.1 ∧ In 8 p.2)) &&
  G.all (fun p => decide (In 0 p.1)) && B.all (fun c => decide (In 0 c)) &&
  boxc.all fun c => I.contains c || (
    let a := val' G c
    let h := val' G (f1 c)
    let o := val' G (f1 (f1 c))
    decide (val' G (vr' N c) = a) && decide (a + h - 2 * o ≤ 2 * q) &&
    (B.contains c || decide (a + h - o - val' G (f1 (f1 (rv' N c))) ≤ q)) &&
    decide (5 * (a - h) ≤ 12 * q) &&
    decide (5 * (2 * a - h - val' G (f1 (vr' N (vr' N (vr' N c))))) ≤ 12 * q))
lemma boxok_of {I : List ℕ} {N : List (ℕ × ℕ)} {G : List (ℕ × ℤ)} {B : List ℕ} {q : ℤ}
    (h : boxok' I N G B q = true) :
    boxok (I.map iota) (N.map fun p => (iota p.1, iota p.2)) (G.map fun p => (iota p.1, p.2)) (B.map iota) q
      = true := by
  simp only [boxok', Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hI, hN⟩, hG⟩, hB⟩, h⟩ := h
  rw [List.all_eq_true] at hI hN hG hB h
  replace hI := fun c hc => of_decide_eq_true (hI c hc)
  replace hN := fun c hc => of_decide_eq_true (hN c hc)
  replace hG := fun c hc => of_decide_eq_true (hG c hc)
  replace hB := fun c hc => of_decide_eq_true (hB c hc)
  have v : ∀ c, In 0 c → val (G.map fun p => (iota p.1, p.2)) (iota c) = val' G c := fun c hc => by
    exact (congrArg (Option.getD · 0) (lookup_iota id hc G hG)).trans (by rw [Option.map_id]; rfl)
  have r : ∀ n c, n ≤ 8 → In (n + 1) c → In n (rv' N c) ∧
      iota (rv' N c) = rv (N.map fun p => (iota p.1, iota p.2)) (iota c) := fun n c hn hc => by
    unfold rv rv'; rw [lookup_iota iota (hc.mono (Nat.zero_le _)) N fun p hp => (hN p hp).1]
    rcases h1 : N.lookup c with _ | d
    · exact r1_in hc
    · exact ⟨(hN _ (lookup_mem h1)).2.mono hn, rfl⟩
  have w : ∀ n c, n ≤ 8 → In (n + 3) c → In n (vr' N c) ∧
      iota (vr' N c) = vr (N.map fun p => (iota p.1, iota p.2)) (iota c) := fun n c hn hc => by
    have h1 := f1_in hc
    have h2 := f1_in h1.1
    have h3 := r n _ hn h2.1
    unfold vr vr'; exact ⟨h3.1, by rw [h3.2, h2.2, h1.2]⟩
  unfold boxok
  rw [List.all_eq_true]
  intro l hl
  simp only [box, List.mem_flatMap, List.mem_range, List.mem_map] at hl
  obtain ⟨x, hx, y, hy, k, hk, rfl⟩ := hl
  let c := (x + 10) * 1000 + (y + 10) * 10 + k
  have hc : In 10 c := by change In 10 ((x + 10) * 1000 + (y + 10) * 10 + k); unfold In; omega
  have ec : iota c = ((⟨(x : ℤ) - 6, (y : ℤ) - 6⟩, (k : ZMod 6)) : LDart) :=
    iota_mk _ _ k _ (by change (((_ + _ + _) / 1000 : ℕ) : ℤ) = _; omega)
      (by change (((_ + _ + _) / 10 % 100 : ℕ) : ℤ) = _; omega) (by change (_ + _ + _) % 10 = _; omega)
  rw [← ec]
  have h := h c (by
    simp only [boxc, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨x, hx, y, hy, k, hk, rfl⟩)
  have a1 := f1_in (n := 9) hc
  have a2 := f1_in (n := 8) a1.1
  have a3 := r 8 c (by norm_num) (hc.mono (by norm_num))
  have a4 := f1_in (n := 7) a3.1
  have a5 := f1_in (n := 6) a4.1
  have b1 := w 7 c (by norm_num) hc
  have b2 := w 4 _ (by norm_num) b1.1
  have b3 := w 1 _ (by norm_num) b2.1
  have b4 := f1_in (n := 0) b3.1
  have z : ∀ {n c}, In n c → In 0 c := fun h => h.mono (Nat.zero_le _)
  rw [contains_iota hI (z hc), contains_iota hB (z hc), ← a3.2, ← a4.2, ← a5.2, ← a1.2, ← a2.2, ← b1.2, ← b2.2,
    ← b3.2, ← b4.2, v _ (z hc), v _ (z a1.1), v _ (z a2.1), v _ (z a5.1), v _ (z b1.1), v _ (z b4.1)]
  exact h
def Good (dg : List ℕ) (C : List Cn) (I : List ℕ) (N : List (ℕ × ℕ)) (G : List (ℕ × ℤ)) (B : List ℕ)
    (q : ℤ) : Prop := good dg C (I.map iota) (N.map fun p => (iota p.1, iota p.2))
      (G.map fun p => (iota p.1, p.2)) (B.map iota) q = true
lemma good_of {dg C I N G B q} (h : rest dg C (I.map iota) (N.map fun p => (iota p.1, iota p.2))
      (G.map fun p => (iota p.1, p.2)) (B.map iota) q = true) (h' : boxok' I N G B q = true) :
    Good dg C I N G B q := by
  unfold Good good; rw [h, boxok_of h']; rfl
/-- Evaluate a number before it is used. -/
def force {β : Type*} (c : ℕ) (f : ℕ → β) : β := match c with
  | 0 => f 0 | n + 1 => f (n + 1)
lemma force_eq {β : Type*} (c : ℕ) (f : ℕ → β) : force c f = f c := by cases c <;> rfl
lemma nbeq (c d : ℕ) : Nat.beq c d = (c == d) := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl c⟩
def look {β : Type*} (d : β) (c : ℕ) : List (ℕ × β) → β
  | [] => d | p :: l => bif Nat.beq c p.1 then p.2 else look d c l
lemma look_eq {β : Type*} (d : β) (c : ℕ) (l : List (ℕ × β)) : look d c l = (l.lookup c).getD d := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    unfold look
    rw [List.lookup_cons, ih, nbeq]
    cases c == p.1 <;> rfl
def memb (c : ℕ) : List ℕ → Bool
  | [] => false | p :: l => Nat.beq c p || memb c l
lemma memb_eq (c : ℕ) (l : List ℕ) : memb c l = l.contains c := by
  induction l with
  | nil => rfl
  | cons p l ih => unfold memb; rw [List.contains_cons, ih, nbeq]
def one' (I : List ℕ) (N : List (ℕ × ℕ)) (G : List (ℕ × ℤ)) (B : List ℕ) (q : ℤ) (c : ℕ) : Bool :=
  memb c I || force (f1 c) fun h' => force (f1 h') fun o' => force (look (r1 o') o' N) fun v =>
    force (look (r1 c) c N) fun t => force (f1 t) fun t => force (f1 t) fun t =>
    force (f1 v) fun w => force (f1 w) fun w => force (look (r1 w) w N) fun w =>
    force (f1 w) fun w => force (f1 w) fun w => force (look (r1 w) w N) fun w => force (f1 w) fun w =>
    let a := look 0 c G
    let h := look 0 h' G
    let o := look 0 o' G
    decide (look 0 v G = a) && decide (a + h - 2 * o ≤ 2 * q) &&
    (memb c B || decide (a + h - o - look 0 t G ≤ q)) &&
    decide (5 * (a - h) ≤ 12 * q) && decide (5 * (2 * a - h - look 0 w G) ≤ 12 * q)
def row (I : List ℕ) (N : List (ℕ × ℕ)) (G : List (ℕ × ℤ)) (B : List ℕ) (q : ℤ) (x : ℕ) : Bool :=
  (List.range 13).all fun y => (List.range 6).all fun k => force ((x + 10) * 1000 + (y + 10) * 10 + k) (one' I N G B q)
lemma good_row {dg C I N G B q} (h : rest dg C (I.map iota) (N.map fun p => (iota p.1, iota p.2))
      (G.map fun p => (iota p.1, p.2)) (B.map iota) q = true)
    (h1 : (I.all (fun c => decide (In 0 c)) && N.all (fun p => decide (In 0 p.1 ∧ In 8 p.2)) &&
      G.all (fun p => decide (In 0 p.1)) && B.all (fun c => decide (In 0 c))) = true)
    (h2 : ∀ x < 13, row I N G B q x = true) : Good dg C I N G B q := by
  refine good_of h ?_
  unfold boxok'
  rw [h1, Bool.true_and, List.all_eq_true]
  intro c hc
  simp only [boxc, List.mem_flatMap, List.mem_range, List.mem_map] at hc
  obtain ⟨x, hx, y, hy, k, hk, rfl⟩ := hc
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (h2 x hx) y (List.mem_range.mpr hy)) k (List.mem_range.mpr hk)
  rw [force_eq] at h3
  simp only [one', force_eq, look_eq, memb_eq] at h3
  exact h3
def saI : List ℕ := [15165, 16151, 16163, 17165, 18151, 18163]
def saN : List (ℕ × ℕ) := [(16152, 15160), (15160, 16152), (16160, 16164), (17160, 17163), (18164,
  18152), (18152, 18164), (17163, 17160), (16164, 16160)]
def saG : List (ℕ × ℤ) := [(15160, -2), (15161, -2), (15162, -2), (15163, -2), (15164, -2),
  (16164, -2), (16165, -2), (17140, -2), (17141, -2), (17142, -2), (17143, -2), (17144, -2),
  (17145, -2), (17150, -3), (17151, -3), (17152, -3), (17153, -3), (17154, -3), (17155, -3),
  (17160, -2), (17161, -2), (17162, -2), (18150, -3), (18152, -3), (18153, -3), (18154, -3),
  (18155, -3), (19140, -2), (19141, -2), (19142, -2), (19143, -2), (19144, -2), (19145, -2),
  (19150, -2), (19151, -2), (19152, -2), (19153, -2), (19154, -2), (19155, -2)]
def saB : List ℕ := []
def sbI : List ℕ := [16165, 16185, 17151, 17163, 17171, 17183]
def sbN : List (ℕ × ℕ) := [(17164, 17152), (17152, 17164), (16160, 17174), (17161, 17184), (17172,
  16180), (16180, 17172), (17184, 17161), (17174, 16160)]
def sbG : List (ℕ × ℤ) := [(15170, -2), (15171, -2), (15172, -2), (15173, -2), (15174, -2),
  (15175, -2), (15190, -2), (15191, -2), (15192, -2), (15193, -2), (15194, -2), (15195, -2),
  (16170, -3), (16171, -3), (16172, -3), (16173, -3), (16174, -3), (16175, -3), (16180, -3),
  (16181, -3), (16182, -3), (16183, -3), (16184, -3), (16190, -2), (16191, -2), (16192, -2),
  (16193, -2), (16194, -2), (16195, -2), (17150, -2), (17152, -2), (17153, -2), (17154, -2),
  (17155, -2), (17161, -2), (17162, -2), (17170, -2), (17174, -2), (17175, -2)]
def sbB : List ℕ := []
def scI : List ℕ := [16150, 16164, 16165, 17151, 17152, 17163]
def scN : List (ℕ × ℕ) := [(17153, 16151), (16151, 17153), (16160, 17164), (17175, 18163), (18163,
  17175), (17160, 18173), (18162, 17170), (17170, 18162), (18173, 17160), (17164, 16160)]
def scG : List (ℕ × ℤ) := [(16160, 1), (16161, 1), (16162, 1), (16163, 1), (17150, 1), (17153, 1),
  (17154, 1), (17155, 1), (17170, -1), (17171, -1), (17172, -1), (17173, -1), (17174, -1), (18160,
  -1), (18161, -1), (18163, -1), (18164, -1), (18165, -1)]
def scB : List ℕ := [17160, 18173]
lemma rowSA : ∀ x < 13, row saI saN saG saB 2 x = true := by
  intro x hx; interval_cases x <;> decide +kernel
lemma rowSB : ∀ x < 13, row sbI sbN sbG sbB 2 x = true := by
  intro x hx; interval_cases x <;> decide +kernel
lemma rowSC : ∀ x < 13, row scI scN scG scB 1 x = true := by
  intro x hx; interval_cases x <;> decide +kernel
end Codes
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
def corc : List Cn := [(0, 0, 4), (3, 0, 5), (0, 4, 4), (1, 0, 2), (5, 0, 5), (1, 2, 1), (2, 0, 6), (4, 0, 5),
  (2, 6, 1), (1, 3, 3)]
lemma goodA : Good [8, 7, 5, 5, 5] (corw [3] [2] [5, 5] 5 2) saI saN saG saB 2 :=
  good_row (by decide +kernel) (by decide +kernel) rowSA
lemma goodB : Good [8, 7, 5, 5, 5] (corw [5] [5] [5, 5] 5 3) sbI sbN sbG sbB 2 :=
  good_row (by decide +kernel) (by decide +kernel) rowSB
lemma goodC : Good [8, 6, 7, 5, 5, 5] corc scI scN scG scB 1 :=
  good_row (by decide +kernel) (by decide +kernel) rowSC
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Eight
variable {V D : Type*} {T : DartTriangulation V D}
lemma head_vrot (T : DartTriangulation V D) (d : D) :
    T.head (T.vrot d) = T.tail (T.fnext (T.fnext d)) := by
  rw [← T.fnext_symm_eq]
  change T.tail (T.rev (T.rev (T.fnext.symm d))) = _
  rw [T.rev_rev]
lemma head_iter_adj (T : DartTriangulation V D) (d : D) (n : ℕ) :
    T.Adj (T.head ((T.vrot ^[n]) d)) (T.head ((T.vrot ^[n + 1]) d)) := by
  rw [Function.iterate_succ_apply', head_vrot]
  exact ⟨T.fnext _, T.tail_fnext _, (T.tail_fnext _).symm⟩
/-- A neighbour of a dart, seen from its other end. -/
lemma head_vrot_rev (T : DartTriangulation V D) (d : D) :
    T.head (T.vrot (T.rev d)) = T.head (T.vrot.symm d) := by
  rw [head_vrot, show T.vrot.symm d = T.fnext (T.rev d) by
    rw [Equiv.symm_apply_eq, T.vrot_apply, Equiv.symm_apply_apply, T.rev_rev]]
  exact T.tail_fnext _
/-- The darts from the leaves back to `x`. -/
def lv (T : DartTriangulation V D) (x : D) (O : List ℕ) : List D := O.map fun o => T.rev ((T.vrot ^[o]) x)
lemma leaves [DecidableEq V] (x : D) {n : ℕ} (hn : T.deg (T.tail x) = n + 1) (Q : Finset V)
    (h : ∀ v ∈ Q, T.Adj (T.tail x) v) (hx : T.head x ∉ Q) :
    ∃ O ∈ (List.range' 1 n).sublists, ((lv T x O).map T.tail).Nodup ∧
      ∀ v, v ∈ (lv T x O).map T.tail ↔ v ∈ Q := by
  classical
  have ex : ∀ v ∈ Q, ∃ o, 0 < o ∧ o < n + 1 ∧ T.head ((T.vrot ^[o]) x) = v := fun v hv => by
    obtain ⟨d, h1, h2⟩ := h v hv
    obtain ⟨o, h3, h4⟩ := exists_iter T h1.symm
    refine ⟨o, Nat.pos_of_ne_zero ?_, hn ▸ h3, by rw [h4, h2]⟩
    rintro rfl
    exact hx (by rw [show T.head x = v by rw [← h2, ← h4]; rfl]; exact hv)
  choose! f f0 f1 f2 using ex
  let p : ℕ → Bool := fun o => decide (T.head ((T.vrot ^[o]) x) ∈ Q ∧ f (T.head ((T.vrot ^[o]) x)) = o)
  have mem : ∀ o, o ∈ (List.range' 1 n).filter p ↔ (1 ≤ o ∧ o < 1 + n) ∧
      T.head ((T.vrot ^[o]) x) ∈ Q ∧ f (T.head ((T.vrot ^[o]) x)) = o := fun o => by
    rw [List.mem_filter, List.mem_range'_1]; simp only [p, decide_eq_true_eq]
  refine ⟨(List.range' 1 n).filter p, List.mem_sublists.mpr List.filter_sublist, ?_, fun v => ?_⟩
  · rw [lv, List.map_map]
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) ((List.nodup_range').filter _)
    have h1 := ((mem a).mp ha).2.2
    have h2 := ((mem b).mp hb).2.2
    have hab : T.head ((T.vrot ^[a]) x) = T.head ((T.vrot ^[b]) x) := hab
    rw [← h1, hab, h2]
  · rw [lv, List.map_map, List.mem_map]
    constructor
    · rintro ⟨o, ho, rfl⟩; exact ((mem o).mp ho).2.1
    · intro hv
      have h3 := f2 v hv
      refine ⟨f v, (mem _).mpr ⟨⟨f0 v hv, by have := f1 v hv; omega⟩, by rw [h3]; exact hv, by rw [h3]⟩, h3⟩
lemma degs : ∀ l : List ℕ, (∀ a ∈ l, a = 4 ∨ a = 5) →
    ((l.map fun a => 6 - a).sum = 3 → l ∈ [[5, 5, 5], [4, 5], [5, 4]]) ∧
    ((l.map fun a => 6 - a).sum = 2 → l ∈ [[5, 5], [4]]) ∧
    ((l.map fun a => 6 - a).sum = 1 → l ∈ [[5]]) := by
  intro l hl
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp
  · rcases hl a (by simp) with rfl | rfl <;> simp
  · rcases hl a (by simp) with rfl | rfl <;> rcases hl b (by simp) with rfl | rfl <;> simp
  · rcases hl a (by simp) with rfl | rfl <;> rcases hl b (by simp) with rfl | rfl <;>
      rcases hl c (by simp) with rfl | rfl <;> simp
  · have h1 := hl a (by simp)
    have h2 := hl b (by simp)
    have h3 := hl c (by simp)
    have h4 := hl d (by simp)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega
/-- The data of a slit tree: base darts at its points, their degrees, and its edges. -/
structure Tree (T : DartTriangulation V D) (L : List D) (d₀ : D) (dg : List ℕ)
    (E : List ((ℕ × ℕ) × ℕ × ℕ)) : Prop where
  deg : L.map (fun d => T.deg (T.tail d)) = dg
  nodup : (L.map T.tail).Nodup
  reg : ∀ u, u ∉ L.map T.tail → T.deg u = 6
  edge : ∀ e ∈ E, T.rev (dart T L d₀ e.1) = dart T L d₀ e.2
/-- All leaves hang on one of two points. -/
theorem grow [DecidableEq V] (x y : D) (K : List D) (P : Finset V) (h8 : T.deg (T.tail x) = 8)
    (h7 : T.deg (T.tail y) = 7) (hK : ((x :: y :: K).map T.tail).Nodup)
    (hKP : ∀ v ∈ (x :: y :: K).map T.tail, v ∉ P) (hP : ∀ v ∈ P, T.deg v = 4 ∨ T.deg v = 5)
    (h6 : ∀ v, v ∉ (x :: y :: K).map T.tail → v ∉ P → T.deg v = 6)
    (hj : ∀ v ∈ P, T.Adj (T.tail x) v ∨ T.Adj (T.tail y) v) (hx : T.head x ∉ P) (hy : T.head y ∉ P) :
    ∃ OX ∈ SX, ∃ OY ∈ SY, ∃ Dg : List ℕ, (∀ a ∈ Dg, a = 4 ∨ a = 5) ∧
      (Dg.map fun a => 6 - a).sum = ∑ v ∈ P, (6 - T.deg v) ∧ OX.length + OY.length = Dg.length ∧
      (∀ o ∈ OX, T.head ((T.vrot ^[o]) x) ∈ P) ∧ (∀ o ∈ OY, T.head ((T.vrot ^[o]) y) ∈ P) ∧
      ∀ E, (∀ e ∈ E, T.rev (dart T (x :: y :: K) x e.1) = dart T (x :: y :: K) x e.2 ∧
          e.1.1 < 2 + K.length ∧ e.2.1 < 2 + K.length) →
        Tree T (x :: y :: K ++ (lv T x OX ++ lv T y OY)) x
          (8 :: 7 :: K.map (fun d => T.deg (T.tail d)) ++ Dg) (E ++ legs K.length OX OY) := by
  classical
  obtain ⟨OX, hOX, nX, mX⟩ := leaves x (n := 7) h8 (P.filter fun v => T.Adj (T.tail x) v)
    (fun v hv => (Finset.mem_filter.mp hv).2) (fun h => hx (Finset.mem_filter.mp h).1)
  obtain ⟨OY, hOY, nY, mY⟩ := leaves y (n := 6) h7 (P.filter fun v => ¬ T.Adj (T.tail x) v)
    (fun v hv => (hj v (Finset.mem_filter.mp hv).1).resolve_left (Finset.mem_filter.mp hv).2)
    (fun h => hy (Finset.mem_filter.mp h).1)
  let Q := lv T x OX ++ lv T y OY
  have memQ : ∀ v, v ∈ Q.map T.tail ↔ v ∈ P := fun v => by
    rw [List.map_append, List.mem_append, mX, mY, Finset.mem_filter, Finset.mem_filter]; tauto
  have nQ : (Q.map T.tail).Nodup := by
    rw [List.map_append]
    refine List.Nodup.append nX nY fun v h1 h2 => ?_
    rw [mX, Finset.mem_filter] at h1
    rw [mY, Finset.mem_filter] at h2
    exact h2.2 h1.2
  have lenQ : Q.length = OX.length + OY.length := by simp [Q, lv]
  refine ⟨OX, hOX, OY, hOY, Q.map fun d => T.deg (T.tail d), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    exact hP _ ((memQ _).mp (List.mem_map_of_mem hd))
  · have : P = (Q.map T.tail).toFinset := by ext v; rw [List.mem_toFinset, memQ]
    rw [this, List.sum_toFinset _ nQ, List.map_map, List.map_map]; rfl
  · rw [List.length_map, lenQ]
  · intro o ho
    exact (Finset.mem_filter.mp ((mX _).mp (List.mem_map_of_mem (List.mem_map_of_mem ho)))).1
  · intro o ho
    exact (Finset.mem_filter.mp ((mY _).mp (List.mem_map_of_mem (List.mem_map_of_mem ho)))).1
  intro E hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.map_append]
    change T.deg (T.tail x) :: T.deg (T.tail y) :: _ ++ _ = _
    rw [h8, h7]
  · rw [List.map_append]
    exact List.Nodup.append hK nQ fun v h1 h2 => hKP v h1 ((memQ v).mp h2)
  · intro u hu
    rw [List.map_append, List.mem_append, not_or] at hu
    exact h6 u hu.1 fun h => hu.2 ((memQ u).mpr h)
  · have low : ∀ p : ℕ × ℕ, p.1 < 2 + K.length →
        dart T (x :: y :: K ++ Q) x p = dart T (x :: y :: K) x p := fun p hp => by
      unfold dart
      rw [List.getD_append _ _ _ _ (by simp only [List.length_cons]; omega)]
    have high : ∀ i, dart T (x :: y :: K ++ Q) x (2 + K.length + i, 0) = Q.getD i x := fun i => by
      change (x :: y :: K ++ Q).getD (2 + K.length + i) x = _
      rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons]; omega)]
      congr 1; simp only [List.length_cons]; omega
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨h1, h2, h3⟩ := hE e he
      rw [low _ h2, low _ h3]; exact h1
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      rw [List.mem_range] at hi
      have hi' : i < (lv T x OX).length := by simpa [lv] using hi
      change T.rev ((T.vrot ^[OX.getD i 0]) x) = dart T _ x (2 + K.length + i, 0)
      rw [high, List.getD_append _ _ _ _ hi', List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
      simp [lv]
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      rw [List.mem_range] at hi
      have hi' : i < (lv T y OY).length := by simpa [lv] using hi
      have hl : (lv T x OX).length = OX.length := by simp [lv]
      change T.rev ((T.vrot ^[OY.getD i 0]) y) = dart T _ x (2 + K.length + OX.length + i, 0)
      rw [add_assoc (2 + K.length), high, List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
      simp [lv]
lemma use0 {OX OY Dg : List ℕ} {Ds} (h : all0 Ds) (hX : OX ∈ SX) (hY : OY ∈ SY) (hD : Dg ∈ Ds)
    (hl : OX.length + OY.length = Dg.length) :
    okb (8 :: 7 :: Dg) (((0, 0), (1, 0)) :: legs 0 OX OY) (cor0 OX OY Dg) = true ∧
      shut' (cor0 OX OY Dg) = false := by
  obtain ⟨i, hi, hX⟩ := SX_part hX
  have := List.all_eq_true.mp (List.all_eq_true.mp (h Dg hD i hi) OX hX) OY hY
  simpa [hl] using this
lemma usew {OX OY Dg : List ℕ} {Ds c ex} (h : allw Ds c ex) (hX : OX ∈ SX) (hY : OY ∈ SY)
    (hD : Dg ∈ Ds) (hl : OX.length + OY.length = Dg.length) {g : ℕ} (g2 : 2 ≤ g) (gc : g + 1 < c) :
    okb (8 :: 7 :: c :: Dg) (((0, 0), (2, 0)) :: ((2, g), (1, 0)) :: legs 1 OX OY) (corw OX OY Dg c g) = true ∧
      (shut' (corw OX OY Dg c g) = false ∨ ex OX OY g = true) := by
  obtain ⟨i, hi, hX⟩ := SX_part hX
  have := List.all_eq_true.mp (List.all_eq_true.mp
    (h Dg hD g (List.mem_range'_1.mpr ⟨g2, by omega⟩) i hi) OX hX) OY hY
  simpa [hl] using this
variable [DecidableEq V] [DecidableEq D]
/-- Points of degree 8 and 7 that carry all points of smaller degree, and are neighbours or have a
common neighbour, break the budget. -/
theorem no_87 (hC : Closes T) (hE : Exact T) (hc : IsConnected T) (hN : Counts T) (bud : TBud T)
    (X Y : V) (P : Finset V) (h8 : T.deg X = 8) (h7 : T.deg Y = 7)
    (hP : ∀ v ∈ P, T.deg v = 4 ∨ T.deg v = 5) (hs : ∑ v ∈ P, (6 - T.deg v) = 3)
    (h6 : ∀ v, v ≠ X → v ≠ Y → v ∉ P → T.deg v = 6) (hj : ∀ v ∈ P, T.Adj X v ∨ T.Adj Y v)
    (hw : T.Adj X Y ∨ ∃ w, T.Adj X w ∧ T.Adj w Y) : False := by
  classical
  have XY : X ≠ Y := fun h => by rw [h, h7] at h8; omega
  have XP : X ∉ P := fun h => by rcases hP X h with h | h <;> omega
  have YP : Y ∉ P := fun h => by rcases hP Y h with h | h <;> omega
  have hrr : ∀ d, T.head (T.rev d) = T.tail d := fun d => by rw [DartTriangulation.head, T.rev_rev]
  by_cases ha : T.Adj X Y
  · obtain ⟨x, rfl, h2⟩ := ha
    have h2' : T.tail (T.rev x) = Y := h2
    subst h2'
    obtain ⟨OX, hX, OY, hY, Dg, d1, d2, hl, -, -, tr⟩ := grow x (T.rev x) [] P h8 h7
      (by simpa using XY) (by simpa using ⟨XP, YP⟩) hP (fun v hv => h6 v (fun h => hv (by simp [h]))
        fun h => hv (by simp [h])) hj YP (by rw [hrr]; exact XP)
    have t := tr [((0, 0), (1, 0))] (by intro e he; rw [List.mem_singleton.mp he]; exact ⟨rfl, by simp, by simp⟩)
    obtain ⟨u1, u2⟩ := use0 none0 hX hY ((degs Dg d1).1 (d2.trans hs)) hl
    have := fast (tour hC hE hc hN _ _ _ _ _ t.deg t.nodup t.reg t.edge u1).1
    rw [u2] at this; cases this
  obtain ⟨w₀, w1, w2⟩ := hw.resolve_left ha
  have con : ∀ w, T.Adj X w → T.Adj w Y → ∃ (b : D) (g : ℕ), 2 ≤ g ∧ g + 1 < T.deg w ∧ T.tail b = w ∧
      T.head b = X ∧ T.head ((T.vrot ^[g]) b) = Y := fun w hXw hwY => by
    obtain ⟨b, b1, b2⟩ := T.adj_symm hXw
    obtain ⟨f, f1, f2⟩ := hwY
    obtain ⟨g, g1, g2⟩ := exists_iter T (b1.trans f1.symm)
    rw [b1] at g1
    have g0 : g ≠ 0 := by
      rintro rfl
      exact XY (by rw [← b2, ← f2, ← g2]; rfl)
    have g3 : g ≠ 1 := by
      rintro rfl
      refine ha ?_
      have := head_iter_adj T b 0
      rw [zero_add, g2, f2] at this
      rw [← b2]; exact this
    have g4 : g + 1 ≠ T.deg w := fun h => by
      refine ha (T.adj_symm ?_)
      have := head_iter_adj T b g
      rw [g2, f2, h, ← b1, iter_deg, b2] at this
      exact this
    exact ⟨b, g, by omega, by omega, b1, b2, by rw [g2, f2]⟩
  by_cases hA : ∃ A ∈ P, T.Adj X A ∧ T.Adj A Y
  · obtain ⟨A, hAP, A1, A2⟩ := hA
    obtain ⟨b, g, g2, g3, b1, b2, b3⟩ := con A A1 A2
    subst b1 b2
    have hf : T.tail (T.rev ((T.vrot ^[g]) b)) = Y := b3
    subst hf
    obtain ⟨OX, hX, OY, hY, Dg, d1, d2, hl, -, -, tr⟩ := grow (T.rev b) (T.rev ((T.vrot ^[g]) b)) [b]
      (P.erase (T.tail b)) h8 h7
      (by
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨XY, fun h => XP (by rw [show T.head b = T.tail b from h]; exact hAP)⟩,
          fun h => YP (by rw [h]; exact hAP)⟩)
      (by
        intro v hv hv'
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact XP (Finset.mem_of_mem_erase hv')
        · exact YP (Finset.mem_of_mem_erase hv')
        · exact Finset.notMem_erase _ _ hv')
      (fun v hv => hP v (Finset.mem_of_mem_erase hv))
      (fun v hv hv' => h6 v (fun h => hv (by rw [h]; exact List.mem_cons_self))
        (fun h => hv (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self))
        fun h => hv' (Finset.mem_erase.mpr ⟨fun e => hv (by simp [e]), h⟩))
      (fun v hv => hj v (Finset.mem_of_mem_erase hv))
      (by rw [hrr]; exact Finset.notMem_erase _ _)
      (by rw [hrr, T.tail_vrot_iterate]; exact Finset.notMem_erase _ _)
    have t := tr [((0, 0), (2, 0)), ((2, g), (1, 0))] (by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨T.rev_rev b, by simp, by simp⟩
      · rw [List.mem_singleton.mp he]; exact ⟨rfl, by simp, by simp⟩)
    have hs' : 6 - T.deg (T.tail b) + ∑ v ∈ P.erase (T.tail b), (6 - T.deg v) = 3 :=
      (Finset.add_sum_erase P (fun v => 6 - T.deg v) hAP).trans hs
    rcases hP _ hAP with h4 | h4
    · have hs2 : ∑ v ∈ P.erase (T.tail b), (6 - T.deg v) = 1 := by omega
      rw [List.map_cons, List.map_nil, h4] at t
      rw [h4] at g3
      obtain ⟨u1, u2⟩ := usew none4 hX hY ((degs Dg d1).2.2 (d2.trans hs2)) hl g2 g3
      have := fast (tour hC hE hc hN _ _ _ _ _ t.deg t.nodup t.reg t.edge u1).1
      rcases u2 with u2 | u2
      · rw [u2] at this; cases this
      · cases u2
    · have hs2 : ∑ v ∈ P.erase (T.tail b), (6 - T.deg v) = 2 := by omega
      rw [List.map_cons, List.map_nil, h4] at t
      rw [h4] at g3
      have hD := (degs Dg d1).2.1 (d2.trans hs2)
      obtain ⟨u1, u2⟩ := usew none5 hX hY hD hl g2 g3
      have := fast (tour hC hE hc hN _ _ _ _ _ t.deg t.nodup t.reg t.edge u1).1
      rcases u2 with u2 | u2
      · rw [u2] at this; cases this
      simp only [ex5, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at u2
      have hD' : OX.length + OY.length = 2 → Dg = [5, 5] := fun h => by
        rcases List.mem_cons.mp hD with h' | h'
        · exact h'
        · rw [List.mem_singleton.mp h'] at hl; rw [h] at hl; cases hl
      rcases u2 with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
      · obtain rfl := hD' rfl
        exact refute hC hE hc hN bud _ _ _ _ _ t.deg t.nodup t.reg t.edge u1 _ _ _ _ _ goodA
      · obtain rfl := hD' rfl
        exact refute hC hE hc hN bud _ _ _ _ _ t.deg t.nodup t.reg t.edge u1 _ _ _ _ _ goodB
  -- the connector has degree six
  have wP : w₀ ∉ P := fun h => hA ⟨_, h, w1, w2⟩
  obtain ⟨b, g, g2, g3, b1, b2, b3⟩ := con w₀ w1 w2
  subst b1 b2
  have hf : T.tail (T.rev ((T.vrot ^[g]) b)) = Y := b3
  subst hf
  have wX : T.head b ≠ T.tail b := fun h => ha (by rw [h]; exact w2)
  have wY : T.tail (T.rev ((T.vrot ^[g]) b)) ≠ T.tail b := fun h => ha (by rw [h]; exact w1)
  have w6 : T.deg (T.tail b) = 6 := h6 _ wX.symm wY.symm wP
  rw [w6] at g3
  obtain ⟨OX, hX, OY, hY, Dg, d1, d2, hl, mX, mY, tr⟩ := grow (T.rev b) (T.rev ((T.vrot ^[g]) b)) [b] P h8 h7
    (by
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨XY, wX⟩, wY⟩)
    (by
      intro v hv
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact XP
      · exact YP
      · exact wP) hP
    (fun v hv hv' => h6 v (fun h => hv (by rw [h]; exact List.mem_cons_self))
      (fun h => hv (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)) hv') hj
    (by rw [hrr]; exact wP)
    (by rw [hrr, T.tail_vrot_iterate]; exact wP)
  have t := tr [((0, 0), (2, 0)), ((2, g), (1, 0))] (by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨T.rev_rev b, by simp, by simp⟩
    · rw [List.mem_singleton.mp he]; exact ⟨rfl, by simp, by simp⟩)
  rw [List.map_cons, List.map_nil, w6] at t
  have hD := (degs Dg d1).1 (d2.trans hs)
  obtain ⟨u1, u2⟩ := usew none6 hX hY hD hl g2 g3
  have := fast (tour hC hE hc hN _ _ _ _ _ t.deg t.nodup t.reg t.edge u1).1
  rcases u2 with u2 | u2
  · rw [u2] at this; cases this
  have hv1 := head_vrot_rev T
  have hv2 : ∀ d, T.head (T.vrot.symm (T.rev d)) = T.head (T.vrot d) := fun d => by
    rw [← hv1, T.rev_rev]
  have b6 : (T.vrot ^[6]) b = b := by have := iter_deg T b; rwa [w6] at this
  have b5 : T.vrot.symm b = (T.vrot ^[5]) b := by
    rw [Equiv.symm_apply_eq]; exact b6.symm.trans (Function.iterate_succ_apply' _ 5 b)
  have xm : (T.vrot ^[7]) (T.rev b) = T.vrot.symm (T.rev b) := by
    have h := iter_deg T (T.rev b)
    rw [show T.deg (T.tail (T.rev b)) = 8 from h8] at h
    rw [eq_comm, Equiv.symm_apply_eq]; exact h.symm.trans (Function.iterate_succ_apply' _ 7 _)
  have ym : ∀ f, T.deg (T.head f) = 7 → (T.vrot ^[6]) (T.rev f) = T.vrot.symm (T.rev f) := fun f hf => by
    have h := iter_deg T (T.rev f)
    rw [show T.deg (T.tail (T.rev f)) = 7 from hf] at h
    rw [eq_comm, Equiv.symm_apply_eq]; exact h.symm.trans (Function.iterate_succ_apply' _ 6 _)
  simp only [ex6, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at u2
  have a0 : T.Adj (T.head b) (T.head (T.vrot b)) := head_iter_adj T b 0
  have a5 : T.Adj (T.head ((T.vrot ^[5]) b)) (T.head b) := by
    have := head_iter_adj T b 5; rwa [b6] at this
  rcases u2 with (⟨rfl, h | h⟩ | ⟨rfl, h | h⟩) | ⟨⟨rfl, hO1⟩, hO2⟩
  · have h1 : T.head (T.vrot (T.rev ((T.vrot ^[2]) b))) ∈ P := mY 1 h
    rw [hv1, show T.vrot.symm ((T.vrot ^[2]) b) = T.vrot b from T.vrot.symm_apply_apply _] at h1
    exact hA ⟨_, h1, a0, head_iter_adj T b 1⟩
  · have h1 := mX 7 h
    rw [xm, hv2] at h1
    exact hA ⟨_, h1, a0, head_iter_adj T b 1⟩
  · have h1 := mY 6 h
    rw [ym _ h7, hv2] at h1
    exact hA ⟨_, h1, T.adj_symm a5, T.adj_symm (head_iter_adj T b 4)⟩
  · have h1 : T.head (T.vrot (T.rev b)) ∈ P := mX 1 h
    rw [hv1, b5] at h1
    exact hA ⟨_, h1, T.adj_symm a5, T.adj_symm (head_iter_adj T b 4)⟩
  subst hO1 hO2
  have hD' : Dg = [5, 5, 5] := by
    rcases List.mem_cons.mp hD with h | h
    · exact h
    rcases List.mem_cons.mp h with h | h
    · rw [h] at hl; cases hl
    · rw [List.mem_singleton.mp h] at hl; cases hl
  subst hD'
  have t1 := t.deg
  have t2 := t.nodup
  have t3 := t.reg
  have hc' : T.head (T.vrot (T.rev ((T.vrot ^[3]) b))) = T.head ((T.vrot ^[2]) b) := by
    rw [hv1]; exact congrArg T.head (T.vrot.symm_apply_apply _)
  let y := T.rev ((T.vrot ^[3]) b)
  let L := [T.rev b, b, y, T.rev ((T.vrot ^[4]) (T.rev b)), T.rev ((T.vrot ^[6]) y), T.rev ((T.vrot ^[2]) b)]
  have mp : (L.map T.tail).Perm ((T.rev b :: y :: [b] ++ (lv T (T.rev b) [4] ++ lv T y [1, 6])).map T.tail) := by
    change [T.tail (T.rev b), T.tail b, T.tail y, T.tail (T.rev ((T.vrot ^[4]) (T.rev b))),
      T.tail (T.rev ((T.vrot ^[6]) y)), T.head ((T.vrot ^[2]) b)].Perm
      [T.tail (T.rev b), T.tail y, T.tail b, T.tail (T.rev ((T.vrot ^[4]) (T.rev b))), T.head (T.vrot y),
        T.tail (T.rev ((T.vrot ^[6]) y))]
    rw [show T.head (T.vrot y) = _ from hc']
    exact ((List.Perm.swap _ _ _).trans ((((List.Perm.swap _ _ _).cons _).cons _).cons _)).cons _
  have t1' : [T.deg (T.tail (T.rev b)), T.deg (T.tail y), T.deg (T.tail b),
      T.deg (T.tail (T.rev ((T.vrot ^[4]) (T.rev b)))), T.deg (T.head (T.vrot y)),
      T.deg (T.tail (T.rev ((T.vrot ^[6]) y)))] = [8, 7, 6, 5, 5, 5] := t1
  simp only [List.cons.injEq, and_true] at t1'
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := t1'
  rw [show T.head (T.vrot y) = _ from hc'] at e5
  refine refute hC hE hc hN bud L b [8, 6, 7, 5, 5, 5]
    [((0, 0), (1, 0)), ((0, 4), (3, 0)), ((1, 2), (5, 0)), ((1, 3), (2, 0)), ((2, 6), (4, 0))] corc ?_
    (mp.nodup_iff.mpr t2) (fun u hu => t3 u fun h => hu (mp.mem_iff.mpr h)) ?_ (by decide +kernel) _ _ _ _ _ goodC
  · change [T.deg (T.tail (T.rev b)), T.deg (T.tail b), T.deg (T.tail y),
      T.deg (T.tail (T.rev ((T.vrot ^[4]) (T.rev b)))), T.deg (T.tail (T.rev ((T.vrot ^[6]) y))),
      T.deg (T.head ((T.vrot ^[2]) b))] = _
    rw [e1, e2, e3, e4, e5, e6]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact T.rev_rev b
    all_goals rfl
end Eight
end ErdosOler.Structure
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open Finset
open ErdosOler.M2 ErdosOler.M4 ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Foundations.F1
open ErdosOler.Structure
section
lemma fn_dart {n : ℕ} {F : Finset (Tri n)} (d : FaceDart F) :
    dartTail (dartFnext F d) = dartHead d ∧ dartTail (dartFnext F (dartFnext F d)) = dartOpp d := by
  obtain ⟨t, i⟩ := d
  fin_cases i <;> exact ⟨rfl, rfl⟩
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ) (h : Rot W T k ℓ)
/-- A degree budget on the points of the disk is one on the glued surface. -/
theorem tile_bud (w : Fin W.n → ℕ)
    (dw : ∀ v, (gt W T k ℓ h).deg (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV v) = w v)
    (reg : ∀ u, (∀ v, ((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV v ≠ u) →
      (gt W T k ℓ h).deg u = 6)
    (budget : ∀ (f : Fin W.n → ℝ) (E : Finset (Fin W.n × Fin W.n)),
      (∀ x y, (x, y) ∈ E → (y, x) ∈ E) →
      (∀ d : FaceDart T.F, f (dartTail d) + f (dartHead d) - 2 * f (dartOpp d) ≤ 2) →
      (∀ d e : FaceDart T.F, dartTail e = dartHead d → dartHead e = dartTail d →
        (dartTail d, dartHead d) ∉ E →
        f (dartTail d) + f (dartHead d) - f (dartOpp d) - f (dartOpp e) ≤ 1) →
      (∀ i, |f (W.c i) - f (W.c (i + 1))| ≤ 12 / 5 ∧
        (W.u i ≠ 0 → 2 * f (W.c i) - f (W.c (i - 1)) - f (W.c (i + 1)) ≤ 12 / 5)) →
      60 * ∑ v, f v * (w v - 6 : ℝ) < 200 + 15 * (E.card : ℝ)) :
    TBud (gt W T k ℓ h) := by
  classical
  let P := (seamOf W T k ℓ).toDelaunaySeamData.phys
  let G : DartTriangulation P.GluedV P.GluedD := gt W T k ℓ h
  let e : Fin W.n → P.GluedV := fun v => P.embedV v
  have einj : Function.Injective e := embedV_injective' W T k ℓ
  have tl : ∀ d : FaceDart T.F, G.tail (Sum.inl d) = e (dartTail d) := fun _ => rfl
  have hd : ∀ d : FaceDart T.F, G.head (Sum.inl d) = e (dartHead d) := fun d =>
    (G.tail_fnext (Sum.inl d)).symm.trans ((tl (dartFnext T.F d)).trans (congrArg e (fn_dart d).1))
  have op : ∀ d : FaceDart T.F, G.tail (G.fnext (G.fnext (Sum.inl d))) = e (dartOpp d) := fun d =>
    (tl (dartFnext T.F (dartFnext T.F d))).trans (congrArg e (fn_dart d).2)
  change TBud G
  intro a F U hF hU c1 c2 c3 c4
  let E : Finset (Fin W.n × Fin W.n) := univ.filter fun p => ∃ d ∈ F, G.tail d = e p.1 ∧ G.head d = e p.2
  have memE : ∀ p, p ∈ E ↔ ∃ d ∈ F, G.tail d = e p.1 ∧ G.head d = e p.2 := fun p => by simp [E]
  have hE : E.card ≤ F.card := by
    rw [← Finset.card_image_of_injective E (f := fun p => (e p.1, e p.2)) fun p q h =>
      Prod.ext (einj (Prod.mk.inj h).1) (einj (Prod.mk.inj h).2)]
    refine (Finset.card_le_card (t := F.image fun d => (G.tail d, G.head d)) fun x hx => ?_).trans
      Finset.card_image_le
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d, h1, h2, h3⟩ := (memE p).mp hp
    exact Finset.mem_image.mpr ⟨d, h1, Prod.ext h2 h3⟩
  have hh : ∀ d, G.head (G.rev d) = G.tail d := fun d => by rw [DartTriangulation.head, G.rev_rev]
  have key := budget (fun v => a (e v)) E
    (fun x y hx => by
      obtain ⟨d, h1, h2, h3⟩ := (memE _).mp hx
      exact (memE _).mpr ⟨G.rev d, hF d h1, h3, (hh d).trans h2⟩)
    (fun d => by have := c1 (Sum.inl d); rw [tl, hd, op] at this; exact this)
    (fun d d' h1 h2 hn => by
      have hr : G.rev (Sum.inl d) = Sum.inl d' :=
        gluedRev_inl_of_twin W T k ℓ (show dartEdge d' = (dartEdge d).swap from Prod.ext h1 h2)
      have := c2 (Sum.inl d) fun hm => hn ((memE _).mpr ⟨_, hm, tl d, hd d⟩)
      have e2 : G.tail (G.fnext (G.fnext (G.rev (Sum.inl d)))) = e (dartOpp d') :=
        (congrArg (fun x => G.tail (G.fnext (G.fnext x))) hr).trans (op d')
      rw [e2, tl, hd, op] at this; exact this)
    (fun i => by
      have t1 : G.tail (Sum.inl (linkDart W T i)) = e (W.c i) :=
        (tl _).trans (congrArg e (dartTail_linkDart W T i))
      have h1 : G.head (Sum.inl (linkDart W T i)) = e (W.c (i + 1)) :=
        (hd _).trans (congrArg e (congrArg Prod.snd (dartEdge_linkDart W T i)))
      constructor
      · have a1 := c3 (Sum.inl (linkDart W T i))
        have a2 := c3 (G.rev (Sum.inl (linkDart W T i)))
        rw [hh] at a2
        change a (G.head (Sum.inl (linkDart W T i))) - _ ≤ _ at a2
        rw [t1, h1] at a1 a2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · intro hu
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
        have ht : W.turn j = 0 := by
          by_contra hne
          exact hu (W.u_corner j hne)
        have s0 : G.rev (Sum.inl (linkDart W T j)) = sectorDart W T k ℓ j 0 (by omega) :=
          gluedRev_linkDart_sector W T k ℓ j
        have s3 : (G.vrot ^[3]) (G.rev (Sum.inl (linkDart W T j))) = Sum.inl (linkDart W T (j + 1)) := by
          rw [s0]
          exact (congrArg (fun r => (G.vrot ^[3 + r]) (sectorDart W T k ℓ j 0 (by omega))) ht.symm).trans
            (vr_sector_last W T k ℓ j)
        have a1 := c4 (G.rev (Sum.inl (linkDart W T j)))
        have t2 : G.tail (G.rev (Sum.inl (linkDart W T j))) = e (W.c (j + 1)) :=
          (hd _).trans (congrArg e (congrArg Prod.snd (dartEdge_linkDart W T j)))
        have t3 : G.head (G.rev (Sum.inl (linkDart W T j))) = e (W.c j) :=
          (hh _).trans ((tl _).trans (congrArg e (dartTail_linkDart W T j)))
        rw [(congrArg G.head s3).trans h1, t2, t3] at a1
        rw [add_sub_cancel_right]
        exact a1)
  have hs : ∑ v, a (e v) * (w v - 6 : ℝ) = ∑ v ∈ U, a v * ((G.deg v : ℝ) - 6) := by
    have z : ∀ v, G.deg v = 6 → a v * ((G.deg v : ℝ) - 6) = 0 := fun v hv => by rw [hv]; norm_num
    have h1 : ∑ v, a (e v) * (w v - 6 : ℝ) = ∑ v ∈ univ.image e, a v * ((G.deg v : ℝ) - 6) := by
      rw [Finset.sum_image fun x _ y _ hxy => einj hxy]
      exact Finset.sum_congr rfl fun v _ => by rw [show G.deg (e v) = w v from dw v]
    refine h1.trans ((Finset.sum_subset (s₂ := univ.image e ∪ U) Finset.subset_union_left fun v _ hv =>
      z v (reg v fun x hx => hv (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩))).trans
      (Finset.sum_subset Finset.subset_union_right fun v _ hv => z v (hU v hv)).symm)
  rw [hs] at key
  have : (E.card : ℝ) ≤ F.card := by exact_mod_cast hE
  linarith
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
/-- The degree budget for a test function on the points of the configuration. -/
def Bud {n m : ℕ} [NeZero m] (c : ZMod m → Fin n) (u : ZMod m → ℝ)
    (F : Finset (Fin n × Fin n × Fin n)) (w : Fin n → ℕ) : Prop :=
  let G x y z := (x, y, z) ∈ F ∨ (y, z, x) ∈ F ∨ (z, x, y) ∈ F
  ∀ (f : Fin n → ℝ) (E : Finset (Fin n × Fin n)), (∀ x y, (x, y) ∈ E → (y, x) ∈ E) →
    (∀ x y z, G x y z → f x + f y - 2 * f z ≤ 2) →
    (∀ x y z t, G x y z → G y x t → (x, y) ∉ E → f x + f y - f z - f t ≤ 1) →
    (∀ i, |f (c i) - f (c (i + 1))| ≤ 12 / 5 ∧
      (u i ≠ 0 → 2 * f (c i) - f (c (i - 1)) - f (c (i + 1)) ≤ 12 / 5)) →
    60 * ∑ v, f v * (w v - 6 : ℝ) < 200 + 15 * #E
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
/-- From the points to the glued surface. -/
theorem apart_deg {V D : Type*} [DecidableEq V] [DecidableEq D] {G : DartTriangulation V D}
    (hc : Closes G) (cn : IsConnected G) (he : Exact G) (hN : Counts G) (bud : TBud G)
    {n : ℕ} (w : Fin n → ℕ) (f : Fin n → V) (inj : Function.Injective f) (deg : ∀ v, G.deg (f v) = w v)
    (src : ∀ u, G.deg u ≠ 6 → ∃ v, f v = u) (nine : #{v|w v=9}=0) (eight : #{v|w v=8}=1)
    (seven : #{v|w v=7}=1) (neg : #{v|w v=4}=1∧#{v|w v=5}=1 ∨ #{v|w v=4}=0∧#{v|w v=5}=3)
    (rng : ∀ v, 4 ≤ w v ∧ w v ≤ 9) {x y : Fin n} (hx : w x = 8) (hy : w y = 7)
    (join : ∀ v, w v < 6 → G.Adj (f x) (f v) ∨ G.Adj (f y) (f v))
    (near : G.Adj (f x) (f y) ∨ ∃ z, G.Adj (f x) (f z) ∧ G.Adj (f z) (f y)) : False := by
  have m9 (v) : w v ≠ 9 := by simpa using Finset.ext_iff.mp (card_eq_zero.mp nine) v
  have m8 : ∀ v, w v = 8 → v = x := fun v hv =>
    Finset.card_le_one.mp eight.le v (by simpa using hv) x (by simpa using hx)
  have m7 : ∀ v, w v = 7 → v = y := fun v hv =>
    Finset.card_le_one.mp seven.le v (by simpa using hv) y (by simpa using hy)
  let P := (univ.filter fun v => w v < 6).image f
  have memP : ∀ u, u ∈ P ↔ ∃ v, w v < 6 ∧ f v = u := fun u => by simp [P]
  refine no_87 hc he cn hN bud (f x) (f y) P ((deg x).trans hx) ((deg y).trans hy) ?_ ?_ ?_ ?_
    (near.imp id fun ⟨z, h⟩ => ⟨f z, h⟩)
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := (memP u).mp hu
    rw [deg]; have := rng v; omega
  · change ∑ u ∈ (univ.filter fun v => w v < 6).image f, (6 - G.deg u) = 3
    rw [Finset.sum_image fun a _ b _ h => inj h]
    have : ∑ v with w v < 6, (6 - G.deg (f v)) = 2 * #{v|w v=4} + #{v|w v=5} := by
      simp_rw [card_eq_sum_ones, sum_filter, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [deg]; have := rng v
      split_ifs <;> omega
    rw [this]; omega
  · intro u ux uy uP
    by_contra h
    obtain ⟨v, rfl⟩ := src _ h
    rw [deg] at h
    have h1 : ¬ w v < 6 := fun h => uP ((memP _).mpr ⟨v, h, rfl⟩)
    have h2 : w v ≠ 8 := fun h => ux (congrArg f (m8 v h))
    have h3 : w v ≠ 7 := fun h => uy (congrArg f (m7 v h))
    have := rng v; have := m9 v
    omega
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := (memP u).mp hu
    exact join v hv
set_option maxHeartbeats 1600000 in
theorem apartBack {k n s : ℕ} [NeZero (s * k)] {q : Fin n → ℂ} {c : ZMod (s * k) → Fin n} {r : ℂ}
    {o : ZMod (s * k) → ℂ} {u : ZMod (s * k) → ℝ} {F : Finset (Fin n × Fin n × Fin n)}
    (hData : Data k n s q c r o u F) :
      let w := fun v => #{t ∈ F | v = t.1 ∨ v = t.2.1 ∨ v = t.2.2} +
        ∑ i with c (i + 1) = v, (3 + (jf k s (i + 1) + 6 - jf k s i) % 6);
      let J x y := ∃ z, ((x, y, z) ∈ F ∨ (y, z, x) ∈ F ∨ (z, x, y) ∈ F) ∨
        ((y, x, z) ∈ F ∨ (x, z, y) ∈ F ∨ (z, y, x) ∈ F);
      #{v|w v=9}=0 → #{v|w v=8}=1 → #{v|w v=7}=1 →
        (#{v|w v=4}=1∧#{v|w v=5}=1 ∨ #{v|w v=4}=0∧#{v|w v=5}=3) → (∀ v, 4 ≤ w v ∧ w v ≤ 9) →
        Bud c u F w → (∃ x y, w x=8 ∧ w y=7 ∧ (∀ v, w v<6 → J x v ∨ J y v) ∧
          (J x y ∨ ∃ z, J x z ∧ J z y)) → False := by
  intro w Jn nine eight seven neg rng bud near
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
  obtain ⟨x, y, hx, hy, join, near⟩ := near
  have adj : ∀ x y, Jn x y → G.Adj (f x) (f y) := by
    have side : ∀ d : FaceDart T.F, G.Adj (f (dartTail d)) (f (dartHead d)) := fun d =>
      ⟨Sum.inl d, rfl, (G.tail_fnext (Sum.inl d)).symm.trans (congrArg f (fn_dart d).1)⟩
    rintro x y ⟨z, h | h⟩
    · obtain ⟨d, rfl, rfl, -⟩ := gdart.mp h; exact side d
    · obtain ⟨d, rfl, rfl, -⟩ := gdart.mp h; exact G.adj_symm (side d)
  have reg' : ∀ v, G.deg v ≠ 6 → ∃ x, f x = v := fun v hv => src v <| by
    by_contra h
    exact hv ((degrees _ W T 0 0 rot).2.2.1 v h)
  refine apart_deg (G := G) (closes_glued P rot conn N reg tot) conn
    (exact_glued P rot N ⟨conn,reg,tot⟩) (counts_glued P rot conn)
    (tile_bud W T 0 0 rot w dv (fun u hu => by
      by_contra h
      obtain ⟨x, hx⟩ := reg' u h
      exact hu x hx) fun fn E h1 h2 h3 h4 => bud fn E h1
        (fun x y z hg' => by obtain ⟨d, rfl, rfl, rfl⟩ := gdart.mp hg'; exact h2 d)
        (fun x y z t hg' hg'' hn => by
          obtain ⟨d, rfl, rfl, rfl⟩ := gdart.mp hg'
          obtain ⟨e, e1, e2, rfl⟩ := gdart.mp hg''
          exact h3 d e e1 e2 hn) h4)
    w f (embedV_injective' W T 0 0) dv reg' nine eight seven neg rng hx hy
    (fun v hv => (join v hv).imp (adj _ _) (adj _ _))
    (near.imp (adj _ _) fun ⟨z, h1, h2⟩ => ⟨z, adj _ _ h1, adj _ _ h2⟩)
end ErdosOler.Split
end
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro k n s inst q c r o u F D T j e N M h l w a G J ⟨nine,eight,seven,neg,rng,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,cover,euler⟩ bud near
  have hused : ∀ v, ∃ t ∈ F, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro v
    obtain ⟨x, y, h | h | h⟩ := cover v
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr (Or.inr rfl)⟩
    · exact ⟨_, h, Or.inr (Or.inl rfl)⟩
  exact ErdosOler.Split.apartBack (show ErdosOler.Split.Data k n s q c r o u F from
    ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,hused,euler⟩) nine eight seven neg rng bud near
