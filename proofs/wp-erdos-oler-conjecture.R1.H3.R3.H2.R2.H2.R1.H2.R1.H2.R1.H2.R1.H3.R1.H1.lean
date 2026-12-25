import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib
/-!
# A point of degree eight has a neighbour of degree five

From drdedge's Claude Code-assisted formalization based on Wang, Yue and
Zeng, arXiv:2612.21789v1 (withdrawn). The underlying plane geometry comes
from open-math-agents PR #269695. Extraction and transfer by Codex (gpt-6);
adapted to a general penalty certificate by Claude Code (claude-opus-5-6).
-/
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
namespace ErdosOler.M6Struct
end ErdosOler.M6Struct
namespace ErdosOler.M7
end ErdosOler.M7
namespace ErdosOler.Metric
end ErdosOler.Metric
namespace ErdosOler.Structure
end ErdosOler.Structure
namespace ErdosOler.Structure.Star
end ErdosOler.Structure.Star

/-! ## Planar geometry -/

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
noncomputable def triAreaPt (A B C : P2) : ℝ := (1 / 2 : ℝ) * det2 (B - A) (C - A)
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

/-! ## The triangular lattice -/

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
def normSq (z : Eisenstein) : ℤ :=
  z.re ^ 2 + z.re * z.im + z.im ^ 2
@[simp] lemma normSq_zero : normSq 0 = 0 := rfl
@[simp] lemma normSq_rot (k : ZMod 6) : (rot k).normSq = 1 := by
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
@[simp] lemma head_rev (d : D) : T.head (T.rev d) = T.tail d := by
  simp [head, T.rev_rev]
@[simp] lemma tail_fnext_eq_head (d : D) : T.tail (T.fnext d) = T.head d :=
  T.tail_fnext d
noncomputable def dartFiber (v : V) : Finset D :=
  (T.fiber_finite v).toFinset
@[simp] lemma mem_dartFiber {v : V} {d : D} : d ∈ T.dartFiber v ↔ T.tail d = v := by
  simp [dartFiber]
noncomputable def deg (v : V) : ℕ := (T.dartFiber v).card
noncomputable def defect (v : V) : ℤ := (T.deg v : ℤ) - 6
def Adj (u v : V) : Prop := ∃ d : D, T.tail d = u ∧ T.head d = v
lemma adj_symm {u v : V} (h : T.Adj u v) : T.Adj v u := by
  rcases h with ⟨d, h1, h2⟩
  exact ⟨T.rev d, h2, by simp [h1]⟩
def NoLoops : Prop := ∀ d : D, T.tail d ≠ T.head d
def NoParallelEdges : Prop := ∀ d₁ d₂ : D, T.tail d₁ = T.tail d₂ → T.head d₁ = T.head d₂ → d₁ = d₂
def IsSimple : Prop := T.NoLoops ∧ T.NoParallelEdges
noncomputable def posExcessOn (S : Finset V) : ℤ :=
  ∑ v ∈ S, max (T.defect v) 0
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
structure LatticeExterior {V D : Type*} [DecidableEq V] [DecidableEq D]
    (T : DartTriangulation V D) where
  coreV : Finset V
  regular_outside_core : ∀ v, v ∉ coreV → T.defect v = 0
  sum_defect_zero : ∑ v ∈ coreV, T.defect v = 0
namespace LatticeExterior
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {T : DartTriangulation V D}
noncomputable def posExcess (E : LatticeExterior T) : ℤ :=
  T.posExcessOn E.coreV
end LatticeExterior
structure PlaneTriangulation (V D : Type*) [DecidableEq V] [DecidableEq D] where
  tri : DartTriangulation V D
  ext : LatticeExterior tri
  simple : tri.IsSimple
end ErdosOler.M4
end

/-! ## Weighted angle and area estimates -/

section
namespace ErdosOler.M3
open scoped BigOperators
def H (x : ℝ) : ℝ := 15 * min (x - 1) 1
lemma H_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ H x := by
  unfold H
  have : 0 ≤ min (x - 1) 1 := le_min (by linarith) (by norm_num)
  linarith
lemma H_le_fifteen (x : ℝ) : H x ≤ 15 := by
  unfold H
  have : min (x - 1) 1 ≤ 1 := min_le_right _ _
  linarith
lemma boundary_edge_loss_le {x : ℝ} (hx : 1 ≤ x) :
    H x + 45 * min 1 (max (x - 2) 0) ≤ 100 * (Real.sqrt x - 1) := by
  unfold H
  set s := Real.sqrt x
  have hs0 : 0 ≤ s := Real.sqrt_nonneg x
  have hs_sq : s ^ 2 = x := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by nlinarith
  rcases le_or_gt x 2 with hx2 | hx2
  · have hmin : min (x - 1) 1 = x - 1 := min_eq_left (by linarith)
    have hmax : max (x - 2) 0 = 0 := max_eq_right (by linarith)
    have hmin2 : min (1 : ℝ) 0 = 0 := by norm_num
    rw [hmin, hmax, hmin2]
    have hs2 : s ≤ 2 := by nlinarith
    nlinarith
  · have hmin : min (x - 1) 1 = 1 := min_eq_right (by linarith)
    have hmax : max (x - 2) 0 = x - 2 := max_eq_left (by linarith)
    rw [hmin, hmax]
    rcases le_or_gt x 3 with hx3 | hx3
    · have hmin2 : min (1 : ℝ) (x - 2) = x - 2 := min_eq_right (by linarith)
      rw [hmin2]
      have hquad : 81 * x ^ 2 - 310 * x + 25 ≤ 0 := by
        nlinarith [mul_nonneg (show 0 ≤ x - 2 by linarith) (show 0 ≤ 3 - x by linarith)]
      have hsq : (45 * x + 25) ^ 2 ≤ (100 * s) ^ 2 := by
        nlinarith [hs_sq]
      nlinarith
    · have hmin2 : min (1 : ℝ) (x - 2) = 1 := min_eq_left (by linarith)
      rw [hmin2]
      nlinarith
lemma q_pos_add_le_two {q q' : ℝ} (hq : q ≤ 2) (hq' : q' ≤ 2) (hsum : q + q' ≤ 2) :
    max q 0 + max q' 0 ≤ 2 := by
  rcases le_or_gt q 0 with h1 | h1 <;> rcases le_or_gt q' 0 with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; norm_num
  · rw [max_eq_right h1, max_eq_left (le_of_lt h2)]; linarith
  · rw [max_eq_left (le_of_lt h1), max_eq_right h2]; linarith
  · rw [max_eq_left (le_of_lt h1), max_eq_left (le_of_lt h2)]; linarith
lemma interior_H_pair_nonneg {x a_i a_j a_k a_l : ℝ} (hx : 1 ≤ x)
    (hk : a_i + a_j - 2 * a_k ≤ 2) (hl : a_i + a_j - 2 * a_l ≤ 2)
    (he : a_i + a_j - a_k - a_l ≤ 1) :
    0 ≤ (1 - max (a_i + a_j - 2 * a_k) 0) * H x +
        (1 - max (a_i + a_j - 2 * a_l) 0) * H x := by
  have hsum : (a_i + a_j - 2 * a_k) + (a_i + a_j - 2 * a_l) ≤ 2 := by linarith
  have hq := q_pos_add_le_two hk hl hsum
  have hH := H_nonneg hx
  nlinarith
lemma interior_H_pair_failing_lower {x a_i a_j a_k a_l : ℝ} (hx : 1 ≤ x)
    (hk : a_i + a_j - 2 * a_k ≤ 2) (hl : a_i + a_j - 2 * a_l ≤ 2) :
    -30 ≤ (1 - max (a_i + a_j - 2 * a_k) 0) * H x +
          (1 - max (a_i + a_j - 2 * a_l) 0) * H x := by
  have h1 : max (a_i + a_j - 2 * a_k) 0 ≤ 2 := max_le hk (by norm_num)
  have h2 : max (a_i + a_j - 2 * a_l) 0 ≤ 2 := max_le hl (by norm_num)
  have hH0 := H_nonneg hx
  have hH15 := H_le_fifteen x
  nlinarith
lemma wall_link_bound {a_i a_j u_i u_j ψ : ℝ}
    (hui : 0 ≤ u_i) (huj : 0 ≤ u_j)
    (hsign : 0 ≤ ψ * (u_j - u_i))
    (hψ : |ψ| ≤ 60 * |u_j - u_i|) :
    (a_j - a_i) * ψ ≤ 60 * u_j * max (a_j - a_i) 0 + 60 * u_i * max (a_i - a_j) 0 := by
  have hpos1 : 0 ≤ max (a_j - a_i) 0 := le_max_right _ _
  have hpos2 : 0 ≤ max (a_i - a_j) 0 := le_max_right _ _
  rcases le_or_gt u_i u_j with hu | hu
  ·
    have hψ0 : 0 ≤ ψ := by
      rcases eq_or_lt_of_le hu with rfl | hlt
      · simp at hψ; linarith
      · nlinarith
    have hψ_le : ψ ≤ 60 * u_j := by
      rw [abs_of_nonneg hψ0, abs_of_nonneg (by linarith)] at hψ
      linarith
    have h1 : (a_j - a_i) * ψ ≤ max (a_j - a_i) 0 * (60 * u_j) := by
      have ha : a_j - a_i ≤ max (a_j - a_i) 0 := le_max_left _ _
      nlinarith
    nlinarith
  ·
    have hψ0 : ψ ≤ 0 := by nlinarith
    have hψ_le : -ψ ≤ 60 * u_i := by
      rw [abs_of_nonpos hψ0, abs_of_neg (by linarith)] at hψ
      linarith
    have h1 : (a_i - a_j) * (-ψ) ≤ max (a_i - a_j) 0 * (60 * u_i) := by
      have ha : a_i - a_j ≤ max (a_i - a_j) 0 := le_max_left _ _
      nlinarith
    nlinarith
lemma wall_coeff_le : (144 : ℝ) ≤ 100 * (2 * (Real.sqrt 3 - 1)) := by
  have h3 : (1.72 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith
structure WeightedDisk (V D : Type*) [DecidableEq V] [DecidableEq D] where
  tail : D → V
  rev : Equiv.Perm D
  fnext : Equiv.Perm D
  rev_rev : ∀ d, rev (rev d) = d
  rev_ne : ∀ d, rev d ≠ d
  fnext_cube : ∀ d, fnext (fnext (fnext d)) = d
  tail_fnext : ∀ d, tail (fnext d) = tail (rev d)
  diskD : Finset D
  diskD_fnext : ∀ d ∈ diskD, fnext d ∈ diskD
  lenSq : D → ℝ
  lenSq_rev : ∀ d, lenSq (rev d) = lenSq d
  one_le_lenSq : ∀ d ∈ diskD, 1 ≤ lenSq d
  angle : D → ℝ
  B_dart : D → ℝ
  p_val : D → ℝ
  p_pair_nonneg : ∀ d ∈ diskD, rev d ∈ diskD → 0 ≤ p_val d + p_val (rev d)
  p_bound : ∀ d ∈ diskD, |p_val d| ≤ 45 * min 1 (max (lenSq d - 2) 0)
namespace WeightedDisk
variable {V D : Type*} [DecidableEq V] [DecidableEq D] (W : WeightedDisk V D)
def head (d : D) : V := W.tail (W.rev d)
def opp (d : D) : V := W.tail (W.fnext (W.fnext d))
def intD : Finset D := W.diskD.filter fun d => W.rev d ∈ W.diskD
def bdyD : Finset D := W.diskD.filter fun d => W.rev d ∉ W.diskD
def qDart (a : V → ℝ) (d : D) : ℝ :=
  a (W.tail d) + a (W.head d) - 2 * a (W.opp d)
def edgeTest (a : V → ℝ) (d : D) : ℝ :=
  a (W.tail d) + a (W.head d) - a (W.opp d) - a (W.opp (W.rev d))
def QDart (a : V → ℝ) (d : D) : ℝ :=
  a (W.opp d) * (60 - W.angle d)
lemma head_rev (d : D) : W.head (W.rev d) = W.tail d := by
  simp [head, W.rev_rev]
lemma two_mul_sum_of_rev_inv {S : Finset D} (hS : ∀ d ∈ S, W.rev d ∈ S) (f : D → ℝ) :
    2 * ∑ d ∈ S, f d = ∑ d ∈ S, (f d + f (W.rev d)) := by
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  symm
  refine Finset.sum_bij (fun d _ => W.rev d) (fun d hd => hS d hd) ?_ ?_ (fun _ _ => rfl)
  · intro d₁ _ d₂ _ h
    exact W.rev.injective h
  · intro d hd
    exact ⟨W.rev d, hS d hd, W.rev_rev d⟩
theorem weights_W2_with_failures (a : V → ℝ) (F : Finset D)
    (hF_sub : F ⊆ W.intD)
    (hq : ∀ d ∈ W.diskD, W.qDart a d ≤ 2)
    (hedge : ∀ d ∈ W.intD, d ∉ F → W.edgeTest a d ≤ 1)
    (hfacebound :
      ∑ d ∈ W.diskD, (W.QDart a d + (1 - max (W.qDart a d) 0) * H (W.lenSq d) + W.p_val d) ≤
        100 * ∑ d ∈ W.diskD, (W.B_dart d - 1 / 3)) :
    ∑ d ∈ W.diskD, W.QDart a d ≤
      100 * (∑ d ∈ W.diskD, (W.B_dart d - 1 / 3) +
             ∑ d ∈ W.bdyD, (Real.sqrt (W.lenSq d) - 1)) +
      15 * (F.card : ℝ) := by
  have hpart : ∀ g : D → ℝ, ∑ d ∈ W.diskD, g d = ∑ d ∈ W.intD, g d + ∑ d ∈ W.bdyD, g d := by
    intro g
    unfold intD bdyD
    exact (Finset.sum_filter_add_sum_filter_not W.diskD (fun d => W.rev d ∈ W.diskD) g).symm
  have hsplit :
      ∑ d ∈ W.diskD, (W.QDart a d + (1 - max (W.qDart a d) 0) * H (W.lenSq d) + W.p_val d) =
      ∑ d ∈ W.diskD, W.QDart a d +
      ∑ d ∈ W.intD, ((1 - max (W.qDart a d) 0) * H (W.lenSq d) + W.p_val d) +
      ∑ d ∈ W.bdyD, ((1 - max (W.qDart a d) 0) * H (W.lenSq d) + W.p_val d) := by
    have h1 : ∀ d, W.QDart a d + (1 - max (W.qDart a d) 0) * H (W.lenSq d) + W.p_val d =
        W.QDart a d + ((1 - max (W.qDart a d) 0) * H (W.lenSq d) + W.p_val d) := fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, hpart]
    ring
  have hint_rev : ∀ d ∈ W.intD, W.rev d ∈ W.intD := by
    intro d hd
    simp only [intD, Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, by simpa [W.rev_rev] using hd.1⟩
  have hint_bound :
      -(15 * (F.card : ℝ)) ≤
        ∑ d ∈ W.intD, ((1 - max (W.qDart a d) 0) * H (W.lenSq d) + W.p_val d) := by
    have h2 := W.two_mul_sum_of_rev_inv hint_rev
      (fun d => (1 - max (W.qDart a d) 0) * H (W.lenSq d) + W.p_val d)
    have hpair : ∑ d ∈ W.intD, (if d ∈ F then (-30 : ℝ) else 0) ≤
        ∑ d ∈ W.intD, (((1 - max (W.qDart a d) 0) * H (W.lenSq d) + W.p_val d) +
                       ((1 - max (W.qDart a (W.rev d)) 0) * H (W.lenSq (W.rev d)) +
                        W.p_val (W.rev d))) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd_disk : d ∈ W.diskD := (Finset.mem_filter.mp hd).1
      have hrev_disk : W.rev d ∈ W.diskD := (Finset.mem_filter.mp hd).2
      have hp := W.p_pair_nonneg d hd_disk hrev_disk
      have hx := W.one_le_lenSq d hd_disk
      have hqd := hq d hd_disk
      have hqrd := hq (W.rev d) hrev_disk
      rw [W.lenSq_rev d]
      by_cases hF : d ∈ F
      · rw [if_pos hF]
        have hH := interior_H_pair_failing_lower hx
          (by simpa [qDart] using hqd)
          (by
            have h' : W.tail (W.rev d) = W.head d := rfl
            have h'' : W.head (W.rev d) = W.tail d := W.head_rev d
            have hqrd' := hqrd
            unfold qDart at hqrd'
            rw [h', h''] at hqrd'
            linarith)
        have hqrd_eq : W.qDart a (W.rev d) = a (W.tail d) + a (W.head d) - 2 * a (W.opp (W.rev d)) := by
          unfold qDart
          rw [W.head_rev]
          change a (W.head d) + a (W.tail d) - 2 * a (W.opp (W.rev d)) = _
          ring
        rw [hqrd_eq]
        unfold qDart
        linarith
      · rw [if_neg hF]
        have he := hedge d hd hF
        have hH := interior_H_pair_nonneg hx
          (by simpa [qDart] using hqd)
          (by
            have hqrd_eq : W.qDart a (W.rev d) = a (W.tail d) + a (W.head d) - 2 * a (W.opp (W.rev d)) := by
              unfold qDart
              rw [W.head_rev]
              change a (W.head d) + a (W.tail d) - 2 * a (W.opp (W.rev d)) = _
              ring
            linarith)
          (by simpa [edgeTest] using he)
        have hqrd_eq : W.qDart a (W.rev d) = a (W.tail d) + a (W.head d) - 2 * a (W.opp (W.rev d)) := by
          unfold qDart
          rw [W.head_rev]
          change a (W.head d) + a (W.tail d) - 2 * a (W.opp (W.rev d)) = _
          ring
        rw [hqrd_eq]
        unfold qDart
        linarith
    have hF_sum : ∑ d ∈ W.intD, (if d ∈ F then (-30 : ℝ) else 0) = -30 * (F.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hF_sub]
      simp [mul_comm]
    linarith
  have hbdy_bound :
      -(100 * ∑ d ∈ W.bdyD, (Real.sqrt (W.lenSq d) - 1)) ≤
        ∑ d ∈ W.bdyD, ((1 - max (W.qDart a d) 0) * H (W.lenSq d) + W.p_val d) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro d hd
    have hd_disk : d ∈ W.diskD := (Finset.mem_filter.mp hd).1
    have hx := W.one_le_lenSq d hd_disk
    have hH0 := H_nonneg hx
    have hqd : max (W.qDart a d) 0 ≤ 2 := max_le (hq d hd_disk) (by norm_num)
    have hp := (abs_le.mp (W.p_bound d hd_disk)).1
    have hloss := boundary_edge_loss_le hx
    nlinarith
  linarith
theorem weights_W3_with_failures (a : V → ℝ) (F : Finset D)
    (V_disk : Finset V) (defect : V → ℤ)
    (u_height : V → ℝ) (ψ : D → ℝ) (E_b E_0 : ℝ)
    (hF_sub : F ⊆ W.intD)
    (hq : ∀ d ∈ W.diskD, W.qDart a d ≤ 2)
    (hedge : ∀ d ∈ W.intD, d ∉ F → W.edgeTest a d ≤ 1)
    (hfacebound :
      ∑ d ∈ W.diskD, (W.QDart a d + (1 - max (W.qDart a d) 0) * H (W.lenSq d) + W.p_val d) ≤
        100 * ∑ d ∈ W.diskD, (W.B_dart d - 1 / 3))
    (hangle_sum :
      60 * ∑ v ∈ V_disk, a v * (defect v : ℝ) =
        ∑ d ∈ W.diskD, W.QDart a d +
        ∑ d ∈ W.bdyD, (a (W.head d) - a (W.tail d)) * ψ d)
    (hu_nonneg : ∀ v, 0 ≤ u_height v)
    (hψ_sign : ∀ d ∈ W.bdyD, 0 ≤ ψ d * (u_height (W.head d) - u_height (W.tail d)))
    (hψ_bound : ∀ d ∈ W.bdyD, |ψ d| ≤ 60 * |u_height (W.head d) - u_height (W.tail d)|)
    (hwall_drop :
      ∑ d ∈ W.bdyD,
        (60 * u_height (W.head d) * max (a (W.head d) - a (W.tail d)) 0 +
         60 * u_height (W.tail d) * max (a (W.tail d) - a (W.head d)) 0) ≤
        144 * ∑ v ∈ V_disk, u_height v)
    (hEb : 2 * (Real.sqrt 3 - 1) * ∑ v ∈ V_disk, u_height v ≤ E_b)
    (hE0 : (∑ d ∈ W.diskD, (W.B_dart d - 1 / 3)) +
           (∑ d ∈ W.bdyD, (Real.sqrt (W.lenSq d) - 1)) + E_b = E_0) :
    60 * ∑ v ∈ V_disk, a v * (defect v : ℝ) ≤ 100 * E_0 + 15 * (F.card : ℝ) := by
  have hW2 := W.weights_W2_with_failures a F hF_sub hq hedge hfacebound
  have hwall_links :
      ∑ d ∈ W.bdyD, (a (W.head d) - a (W.tail d)) * ψ d ≤
        ∑ d ∈ W.bdyD,
          (60 * u_height (W.head d) * max (a (W.head d) - a (W.tail d)) 0 +
           60 * u_height (W.tail d) * max (a (W.tail d) - a (W.head d)) 0) :=
    Finset.sum_le_sum fun d hd =>
      wall_link_bound (hu_nonneg _) (hu_nonneg _) (hψ_sign d hd) (hψ_bound d hd)
  have hsum_u : 0 ≤ ∑ v ∈ V_disk, u_height v :=
    Finset.sum_nonneg fun v _ => hu_nonneg v
  have h144 : 144 * ∑ v ∈ V_disk, u_height v ≤ 100 * E_b := by
    have hc := wall_coeff_le
    nlinarith
  linarith
end WeightedDisk
end ErdosOler.M3
end
section
namespace ErdosOler.M2
open scoped BigOperators
open ErdosOler.M4
private lemma stdFnext_cube (p : Eisenstein × ZMod 6) :
    stdFnext (stdFnext (stdFnext p)) = p := stdLattice.fnext_cube p
private lemma stdRev_rev (p : Eisenstein × ZMod 6) :
    stdRev (stdRev p) = p := stdLattice.rev_rev p
def sh : ZMod 6 → ℤ × ℤ := ![(0, 0), (1, 0), (1, 0), (1, 1), (0, 1), (0, 1)]
private def par : ZMod 6 → ℕ := ![0, 1, 0, 1, 0, 1]
def st : ZMod 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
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
lemma isStdTriangleDart_fnext (R : ℕ) (p : Eisenstein × ZMod 6)
    (hp : isStdTriangleDart R p) : isStdTriangleDart R (stdFnext p) := by
  rcases p with ⟨⟨a, b⟩, d⟩
  change isStdTriangleDart R (Eisenstein.mk a b + Eisenstein.rot d, d + 2)
  rw [add_rot]
  rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;>
    simp +decide [isStd_iff, sh, par, st] at hp ⊢ <;> omega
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
structure PhysicalDisk (V_phys D_phys : Type*)
    [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys] where
  patchDarts : Finset (Eisenstein × ZMod 6)
  patch_fnext : ∀ p ∈ patchDarts, stdFnext p ∈ patchDarts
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
def gluedPlaneTriangulation
    (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
      ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
    (coreV : Finset P.GluedV)
    (hreg : ∀ v, v ∉ coreV → (P.gluedTriangulation hvrot).defect v = 0)
    (hsum0 : ∑ v ∈ coreV, (P.gluedTriangulation hvrot).defect v = 0)
    (hsimple : (P.gluedTriangulation hvrot).IsSimple) :
    PlaneTriangulation P.GluedV P.GluedD where
  tri := P.gluedTriangulation hvrot
  ext := ⟨coreV, hreg, hsum0⟩
  simple := hsimple
def toWeightedDisk
    (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
      ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
    (lenSq angle B_dart p_val : P.GluedD → ℝ)
    (hlenSq_rev : ∀ d, lenSq (P.gluedRev d) = lenSq d)
    (hone_le : ∀ d : D_phys, 1 ≤ lenSq (Sum.inl d))
    (hp_pair : ∀ d : D_phys, ¬ P.isBdy d →
      0 ≤ p_val (Sum.inl d) + p_val (P.gluedRev (Sum.inl d)))
    (hp_bound : ∀ d : D_phys, |p_val (Sum.inl d)| ≤ 45 * min 1 (max (lenSq (Sum.inl d) - 2) 0)) :
    ErdosOler.M3.WeightedDisk P.GluedV P.GluedD where
  tail := P.gluedTail
  rev := P.gluedRev
  fnext := P.gluedFnext
  rev_rev := P.gluedRevFun_invol
  rev_ne := P.gluedRev_ne
  fnext_cube := (P.gluedTriangulation hvrot).fnext_cube
  tail_fnext := P.gluedTail_fnext
  diskD := Finset.univ.image Sum.inl
  diskD_fnext d hd := by
    rcases Finset.mem_image.mp hd with ⟨a, _, rfl⟩
    exact Finset.mem_image.mpr ⟨P.fnext a, Finset.mem_univ _, rfl⟩
  lenSq := lenSq
  lenSq_rev := hlenSq_rev
  one_le_lenSq d hd := by
    rcases Finset.mem_image.mp hd with ⟨a, _, rfl⟩
    exact hone_le a
  angle := angle
  B_dart := B_dart
  p_val := p_val
  p_pair_nonneg d hd hrev := by
    rcases Finset.mem_image.mp hd with ⟨a, _, rfl⟩
    have hnb : ¬ P.isBdy a := by
      intro hb
      rcases Finset.mem_image.mp hrev with ⟨b, _, heq⟩
      have heq' : P.gluedRevFun (Sum.inl a) = Sum.inl b := heq.symm
      dsimp [gluedRevFun] at heq'
      rw [dif_pos hb] at heq'
      exact Sum.inr_ne_inl heq'
    exact hp_pair a hnb
  p_bound d hd := by
    rcases Finset.mem_image.mp hd with ⟨a, _, rfl⟩
    exact hp_bound a
end PhysicalDisk
end ErdosOler.M2
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
abbrev LDart := Eisenstein × ZMod 6
end ErdosOler.Structure
end

/-! ## Boundary patches -/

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
def shiftedPatch (shift : Eisenstein) (S : Finset (Eisenstein × ZMod 6)) :
    Finset (Eisenstein × ZMod 6) :=
  S.image (fun p => (p.1 + shift, p.2))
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
namespace ErdosOler.M1
open Real Set Finset
noncomputable def b : ℝ := 2 / Real.sqrt 3
theorem sqrt3_lt : Real.sqrt 3 < (1.732051 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num
theorem b_pos : 0 < b := by
  unfold b
  positivity
theorem b_gt : (1.15470 : ℝ) < b := by
  unfold b
  rw [lt_div_iff₀ (by positivity)]
  have h := sqrt3_lt
  linarith
noncomputable def degToRad (t : ℝ) : ℝ := t * Real.pi / 180
noncomputable def radToDeg (x : ℝ) : ℝ := x * 180 / Real.pi
noncomputable def sinDeg (t : ℝ) : ℝ := Real.sin (degToRad t)
noncomputable def cosDeg (t : ℝ) : ℝ := Real.cos (degToRad t)
noncomputable def arcsinDeg (u : ℝ) : ℝ := radToDeg (Real.arcsin u)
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
lemma degToRad_zero : degToRad 0 = 0 := by unfold degToRad; ring
lemma degToRad_30 : degToRad 30 = Real.pi / 6 := by unfold degToRad; ring
lemma degToRad_90 : degToRad 90 = Real.pi / 2 := by unfold degToRad; ring
lemma degToRad_180 : degToRad 180 = Real.pi := by unfold degToRad; ring
lemma cosDeg_zero : cosDeg 0 = 1 := by simp [cosDeg, degToRad_zero]
lemma sinDeg_30 : sinDeg 30 = 1 / 2 := by simp [sinDeg, degToRad_30, Real.sin_pi_div_six]
lemma cosDeg_30 : cosDeg 30 = Real.sqrt 3 / 2 := by simp [cosDeg, degToRad_30, Real.cos_pi_div_six]
lemma cosDeg_180_sub (t : ℝ) : cosDeg (180 - t) = -cosDeg t := by
  unfold cosDeg; rw [degToRad_sub, degToRad_180, Real.cos_pi_sub]
lemma cosDeg_90_add (t : ℝ) : cosDeg (90 + t) = -sinDeg t := by
  unfold sinDeg cosDeg; rw [degToRad_add, degToRad_90, add_comm, Real.cos_add_pi_div_two]
lemma sinDeg_sq_add_cosDeg_sq (t : ℝ) : sinDeg t ^ 2 + cosDeg t ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq (degToRad t)
lemma hasDerivAt_degToRad (t : ℝ) : HasDerivAt degToRad (Real.pi / 180) t := by
  have h := ((hasDerivAt_id t).mul_const Real.pi).div_const 180
  have heq : (1 : ℝ) * Real.pi / 180 = Real.pi / 180 := by ring
  exact heq ▸ h
lemma hasDerivAt_sinDeg (t : ℝ) : HasDerivAt sinDeg (Real.pi / 180 * cosDeg t) t := by
  have h := (Real.hasDerivAt_sin (degToRad t)).comp t (hasDerivAt_degToRad t)
  have heq : Real.cos (degToRad t) * (Real.pi / 180) = Real.pi / 180 * cosDeg t := by
    unfold cosDeg; ring
  exact heq ▸ h
lemma hasDerivAt_cosDeg (t : ℝ) : HasDerivAt cosDeg (-(Real.pi / 180 * sinDeg t)) t := by
  have h := (Real.hasDerivAt_cos (degToRad t)).comp t (hasDerivAt_degToRad t)
  have heq : -Real.sin (degToRad t) * (Real.pi / 180) = -(Real.pi / 180 * sinDeg t) := by
    unfold sinDeg; ring
  exact heq ▸ h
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
lemma cosDeg_pos_of_mem_Ioo {t : ℝ} (h0 : -90 < t) (h90 : t < 90) : 0 < cosDeg t := by
  unfold cosDeg
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> unfold degToRad <;> nlinarith [Real.pi_pos]
lemma arcsinDeg_sinDeg {t : ℝ} (h1 : -90 ≤ t) (h2 : t ≤ 90) : arcsinDeg (sinDeg t) = t := by
  unfold arcsinDeg sinDeg
  rw [Real.arcsin_sin (by unfold degToRad; nlinarith [Real.pi_pos])
      (by unfold degToRad; nlinarith [Real.pi_pos]), radToDeg_degToRad]
lemma arcsinDeg_zero : arcsinDeg 0 = 0 := by simp [arcsinDeg, radToDeg]
lemma arcsinDeg_half : arcsinDeg (1 / 2) = 30 := by
  rw [← sinDeg_30, arcsinDeg_sinDeg (by norm_num) (by norm_num)]
lemma concaveOn_Icc_of_deriv2_nonpos {f f' f'' : ℝ → ℝ} {a c : ℝ}
    (hcont : ContinuousOn f (Set.Icc a c))
    (hd1 : ∀ x ∈ Set.Ioo a c, HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ Set.Ioo a c, HasDerivAt f' (f'' x) x)
    (h2 : ∀ x ∈ Set.Ioo a c, f'' x ≤ 0) :
    ConcaveOn ℝ (Set.Icc a c) f := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc a c) hcont
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd1 x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have heq : deriv f =ᶠ[nhds x] f' := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hd1 y hy).deriv
    exact ((hd2 x hx).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have heq : deriv f =ᶠ[nhds x] f' := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hd1 y hy).deriv
    change deriv (deriv f) x ≤ 0
    rw [heq.deriv_eq, (hd2 x hx).deriv]
    exact h2 x hx
lemma convexOn_Icc_of_deriv2_nonneg {f f' f'' : ℝ → ℝ} {a c : ℝ}
    (hcont : ContinuousOn f (Set.Icc a c))
    (hd1 : ∀ x ∈ Set.Ioo a c, HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ Set.Ioo a c, HasDerivAt f' (f'' x) x)
    (h2 : ∀ x ∈ Set.Ioo a c, 0 ≤ f'' x) :
    ConvexOn ℝ (Set.Icc a c) f := by
  have h := concaveOn_Icc_of_deriv2_nonpos hcont.neg
    (fun x hx => (hd1 x hx).neg) (fun x hx => (hd2 x hx).neg)
    (fun x hx => neg_nonpos.mpr (h2 x hx))
  simpa using h.neg
end ErdosOler.M1
end
section
namespace ErdosOler.M1
open Real Set
noncomputable def H (x : ℝ) : ℝ := 15 * min (x - 1) 1
noncomputable def g (t : ℝ) : ℝ := 115 + t - 100 * b * cosDeg t
noncomputable def gPos (t : ℝ) : ℝ := max 0 (g t)
noncomputable def p (x θ : ℝ) : ℝ :=
  if θ > 90 then -gPos (θ - 90)
  else gPos (min (90 - θ) (arcsinDeg (min 1 (max (x - 2) 0) / 2)))
noncomputable def B_heron (x y z : ℝ) : ℝ :=
  Real.sqrt (4 * y * z - (y + z - x) ^ 2) / Real.sqrt 3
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
/-- A penalty function with the three properties of the certificate used here. -/
class Cert where
  pen : ℝ → ℝ → ℝ
  bound : ∀ T : ValidTri, |pen T.z T.γ| ≤ 45 * min 1 (max (T.z - 2) 0)
  pair : ∀ T₁ T₂ : ValidTri, T₁.z = T₂.z → T₁.γ + T₂.γ ≤ 180 → 0 ≤ pen T₁.z T₁.γ + pen T₂.z T₂.γ
  face : ∀ (T : ValidTri) (a₁ a₂ a₃ : ℝ), a₂ + a₃ - 2 * a₁ ≤ 2 → a₃ + a₁ - 2 * a₂ ≤ 2 →
    a₁ + a₂ - 2 * a₃ ≤ 2 →
    (a₁ * (60 - T.α) + (1 - max (a₂ + a₃ - 2 * a₁) 0) * H T.x + pen T.x T.α) +
      (a₂ * (60 - T.β) + (1 - max (a₃ + a₁ - 2 * a₂) 0) * H T.y + pen T.y T.β) +
      (a₃ * (60 - T.γ) + (1 - max (a₁ + a₂ - 2 * a₃) 0) * H T.z + pen T.z T.γ) ≤
    100 * (B_heron T.x T.y T.z - 1)
/-- The penalty of the certificate at hand. -/
def pen [C : Cert] : ℝ → ℝ → ℝ := C.pen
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
lemma α_gt_30 (T : ValidTri) : 30 < T.α :=
  angle_gt_30 T.hx T.hα_pos (by linarith [T.hβ_pos, T.hγ_pos, T.hsum]) T.hcirc_α
lemma β_gt_30 (T : ValidTri) : 30 < T.β :=
  angle_gt_30 T.hy T.hβ_pos (by linarith [T.hα_pos, T.hγ_pos, T.hsum]) T.hcirc_β
lemma γ_gt_30 (T : ValidTri) : 30 < T.γ :=
  angle_gt_30 T.hz T.hγ_pos (by linarith [T.hα_pos, T.hβ_pos, T.hsum]) T.hcirc_γ
lemma α_lt_120 (T : ValidTri) : T.α < 120 := by linarith [T.β_gt_30, T.γ_gt_30, T.hsum]
lemma γ_lt_120 (T : ValidTri) : T.γ < 120 := by linarith [T.α_gt_30, T.β_gt_30, T.hsum]
lemma B_heron_eq_xy_sinγ (T : ValidTri) :
    B_heron T.x T.y T.z = b * Real.sqrt (T.x * T.y) * sinDeg T.γ := by
  unfold B_heron b
  have hxy : 0 ≤ T.x * T.y := by nlinarith only [T.hx, T.hy]
  have hsin : 0 < sinDeg T.γ := sinDeg_pos_of_mem_Ioo T.hγ_pos (by linarith [T.γ_lt_120])
  have h1 : 4 * T.y * T.z - (T.y + T.z - T.x) ^ 2 = 4 * T.x * T.y - (T.x + T.y - T.z) ^ 2 := by ring
  rw [h1]
  have h2 : T.x + T.y - T.z = 2 * Real.sqrt (T.x * T.y) * cosDeg T.γ := by linarith [T.hcos_γ]
  rw [h2]
  have h3 : 4 * T.x * T.y - (2 * Real.sqrt (T.x * T.y) * cosDeg T.γ) ^ 2 =
      (2 * Real.sqrt (T.x * T.y) * sinDeg T.γ) ^ 2 := by
    have hsq : Real.sqrt (T.x * T.y) ^ 2 = T.x * T.y := Real.sq_sqrt hxy
    have hsc := sinDeg_sq_add_cosDeg_sq T.γ
    nlinarith only [hsq, hsc]
  rw [h3, Real.sqrt_sq (by positivity)]
  ring
lemma obtuse_opp_ge (T : ValidTri) (hγ : 90 < T.γ) :
    2 + 2 * sinDeg (T.γ - 90) ≤ T.z := by
  have hcos : cosDeg T.γ = -sinDeg (T.γ - 90) := by
    have := cosDeg_90_add (T.γ - 90)
    have heq : 90 + (T.γ - 90) = T.γ := by ring
    rw [heq] at this
    exact this
  have hsin : 0 ≤ sinDeg (T.γ - 90) :=
    le_of_lt (sinDeg_pos_of_mem_Ioo (by linarith) (by linarith [T.γ_lt_120]))
  have h1 : 1 ≤ Real.sqrt (T.x * T.y) := by
    rw [Real.le_sqrt (by norm_num) (by nlinarith only [T.hx, T.hy])]
    nlinarith only [T.hx, T.hy]
  rw [T.hcos_γ, hcos]
  nlinarith only [hsin, h1, T.hx, T.hy]
end ValidTri
lemma g_zero_neg : g 0 < 0 := by
  unfold g; rw [cosDeg_zero]; linarith [b_gt]
lemma gPos_zero : gPos 0 = 0 := by
  unfold gPos; exact max_eq_left (le_of_lt g_zero_neg)
lemma g_thirty : g 30 = 45 := by
  unfold g b; rw [cosDeg_30]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp; ring
lemma gPos_thirty : gPos 30 = 45 := by
  unfold gPos; rw [g_thirty]; norm_num
lemma hasDerivAt_g (t : ℝ) :
    HasDerivAt g (1 + 100 * b * (Real.pi / 180) * sinDeg t) t := by
  unfold g
  have h1 : HasDerivAt (fun u : ℝ => 115 + u) 1 t := by
    simpa using (hasDerivAt_id t).const_add (115 : ℝ)
  have h2 := (hasDerivAt_cosDeg t).const_mul (100 * b)
  have h := h1.sub h2
  have heq : 1 - 100 * b * -(Real.pi / 180 * sinDeg t) =
      1 + 100 * b * (Real.pi / 180) * sinDeg t := by ring
  exact heq ▸ h
lemma g_monoOn : MonotoneOn g (Set.Icc 0 90) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 90)
  · intro t _; exact (hasDerivAt_g t).continuousAt.continuousWithinAt
  · intro t _; exact (hasDerivAt_g t).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht
    rw [(hasDerivAt_g t).deriv]
    have hs := sinDeg_pos_of_mem_Ioo ht.1 (by linarith [ht.2])
    have hb := b_pos
    have hpi := Real.pi_pos
    positivity
lemma gPos_monoOn : MonotoneOn gPos (Set.Icc 0 90) := by
  intro x hx y hy hxy
  unfold gPos
  exact max_le_max le_rfl (g_monoOn hx hy hxy)
lemma g_convexOn : ConvexOn ℝ (Set.Icc 0 90) g := by
  apply convexOn_Icc_of_deriv2_nonneg
    (f' := fun t => 1 + 100 * b * (Real.pi / 180) * sinDeg t)
    (f'' := fun t => 100 * b * (Real.pi / 180) ^ 2 * cosDeg t)
  · intro t _; exact (hasDerivAt_g t).continuousAt.continuousWithinAt
  · intro t _; exact hasDerivAt_g t
  · intro t _
    have h := ((hasDerivAt_sinDeg t).const_mul (100 * b * (Real.pi / 180))).const_add 1
    have heq : 100 * b * (Real.pi / 180) * (Real.pi / 180 * cosDeg t) =
        100 * b * (Real.pi / 180) ^ 2 * cosDeg t := by ring
    exact heq ▸ h
  · intro t ht
    have hc := cosDeg_pos_of_mem_Ioo (by linarith [ht.1]) ht.2
    have hb := b_pos
    have hpi := Real.pi_pos
    positivity
lemma gPos_convexOn : ConvexOn ℝ (Set.Icc 0 90) gPos := by
  unfold gPos
  exact (convexOn_const 0 (convex_Icc 0 90)).sup g_convexOn
lemma gPos_nonneg (t : ℝ) : 0 ≤ gPos t := le_max_left 0 _
lemma gPos_arcsin_convexOn : ConvexOn ℝ (Set.Icc 0 1) (fun v => gPos (arcsinDeg (v / 2))) := by
  have harc_conv : ConvexOn ℝ (Set.Icc 0 1) (fun v => arcsinDeg (v / 2)) := by
    apply convexOn_Icc_of_deriv2_nonneg
      (f' := fun v => (180 / Real.pi) / (2 * Real.sqrt (1 - (v / 2) ^ 2)))
      (f'' := fun v => (180 / Real.pi) * v / (8 * Real.sqrt (1 - (v / 2) ^ 2) ^ 3))
    · intro v _; unfold arcsinDeg radToDeg; fun_prop
    · intro v hv
      unfold arcsinDeg radToDeg
      have h1 : HasDerivAt (fun u : ℝ => Real.arcsin (u / 2))
          (1 / Real.sqrt (1 - (v / 2) ^ 2) * (1 / 2)) v :=
        (Real.hasDerivAt_arcsin (by linarith [hv.1]) (by linarith [hv.2])).comp v ((hasDerivAt_id v).div_const 2)
      have h2 := (h1.mul_const (180 : ℝ)).div_const Real.pi
      have heq : 1 / Real.sqrt (1 - (v / 2) ^ 2) * (1 / 2) * 180 / Real.pi =
          180 / Real.pi / (2 * Real.sqrt (1 - (v / 2) ^ 2)) := by ring
      exact heq ▸ h2
    · intro v hv
      have hpos : 0 < 1 - (v / 2) ^ 2 := by nlinarith only [hv.1, hv.2]
      have hsq : HasDerivAt (fun u : ℝ => 1 - (u / 2) ^ 2) (-(v / 2)) v := by
        have h1 := ((hasDerivAt_id v).div_const 2).pow 2
        have h2 := (hasDerivAt_const v (1 : ℝ)).sub h1
        have heq : 0 - 2 * (v / 2) ^ 1 * (1 / 2) = -(v / 2) := by ring
        exact heq ▸ h2
      have hsr : HasDerivAt (fun u : ℝ => Real.sqrt (1 - (u / 2) ^ 2))
          (-(v / 2) / (2 * Real.sqrt (1 - (v / 2) ^ 2))) v :=
        hsq.sqrt (ne_of_gt hpos)
      have hden := hsr.const_mul 2
      have hdiv := (hasDerivAt_const v (180 / Real.pi)).div hden (by positivity)
      have heq : (0 * (2 * Real.sqrt (1 - (v / 2) ^ 2)) -
          180 / Real.pi * (2 * (-(v / 2) / (2 * Real.sqrt (1 - (v / 2) ^ 2))))) /
          (2 * Real.sqrt (1 - (v / 2) ^ 2)) ^ 2 =
          180 / Real.pi * v / (8 * Real.sqrt (1 - (v / 2) ^ 2) ^ 3) := by
        have hr : Real.sqrt (1 - (v / 2) ^ 2) ≠ 0 := by positivity
        field_simp; ring
      exact heq ▸ hdiv
    · intro v hv
      have hpos : 0 < 1 - (v / 2) ^ 2 := by nlinarith only [hv.1, hv.2]
      have hpi := Real.pi_pos
      have hv0 : 0 ≤ v := le_of_lt hv.1
      positivity
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h1 : arcsinDeg ((a • x + b • y) / 2) ≤ a • arcsinDeg (x / 2) + b • arcsinDeg (y / 2) :=
    harc_conv.2 hx hy ha hb hab
  have hmem : ∀ v ∈ Set.Icc (0 : ℝ) 1, arcsinDeg (v / 2) ∈ Set.Icc (0 : ℝ) 90 := by
    intro v hv
    constructor
    · rw [← arcsinDeg_zero]; unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith [hv.1])) (by norm_num))
        (le_of_lt Real.pi_pos)
    · have h30 : arcsinDeg (v / 2) ≤ 30 := by
        rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith [hv.2])) (by norm_num))
          (le_of_lt Real.pi_pos)
      linarith
  have hcomb_mem : a • arcsinDeg (x / 2) + b • arcsinDeg (y / 2) ∈ Set.Icc (0 : ℝ) 90 :=
    (convex_Icc 0 90) (hmem x hx) (hmem y hy) ha hb hab
  have hxy_mem : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy ha hb hab
  calc gPos (arcsinDeg ((a • x + b • y) / 2))
      ≤ gPos (a • arcsinDeg (x / 2) + b • arcsinDeg (y / 2)) :=
        gPos_monoOn (hmem _ hxy_mem) hcomb_mem h1
    _ ≤ a • gPos (arcsinDeg (x / 2)) + b • gPos (arcsinDeg (y / 2)) :=
        gPos_convexOn.2 (hmem x hx) (hmem y hy) ha hb hab
lemma gPos_arcsin_le_45_mul {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    gPos (arcsinDeg (v / 2)) ≤ 45 * v := by
  have h := gPos_arcsin_convexOn.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    (sub_nonneg.mpr hv1) hv0 (by ring)
  simp only [smul_eq_mul, zero_div, arcsinDeg_zero, gPos_zero, mul_zero, zero_add,
    arcsinDeg_half, gPos_thirty, mul_one] at h
  linarith
lemma abs_p_le {x θ : ℝ} (hθ120 : θ ≤ 120)
    (hobt : 90 < θ → 2 + 2 * sinDeg (θ - 90) ≤ x) :
    |p x θ| ≤ 45 * min 1 (max (x - 2) 0) := by
  set v := min 1 (max (x - 2) 0)
  have hv0 : 0 ≤ v := le_min zero_le_one (le_max_right _ _)
  have hv1 : v ≤ 1 := min_le_left _ _
  by_cases h90 : θ > 90
  · unfold p; rw [if_pos h90, abs_neg, abs_of_nonneg (gPos_nonneg _)]
    have hx := hobt h90
    have hsin : 2 * sinDeg (θ - 90) ≤ x - 2 := by linarith
    have hsin1 : 2 * sinDeg (θ - 90) ≤ 1 := by
      have : sinDeg (θ - 90) ≤ 1 / 2 := by
        rw [← sinDeg_30]
        exact sinDeg_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)
      linarith
    have hle : 2 * sinDeg (θ - 90) ≤ v := le_min hsin1 (le_max_of_le_left hsin)
    have ht_le : θ - 90 ≤ arcsinDeg (v / 2) := by
      rw [← arcsinDeg_sinDeg (t := θ - 90) (by linarith) (by linarith)]
      unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num))
        (le_of_lt Real.pi_pos)
    have harc_le : arcsinDeg (v / 2) ≤ 30 := by
      rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num))
        (le_of_lt Real.pi_pos)
    calc gPos (θ - 90)
        ≤ gPos (arcsinDeg (v / 2)) := gPos_monoOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht_le
      _ ≤ 45 * v := gPos_arcsin_le_45_mul hv0 hv1
  · unfold p; rw [if_neg h90, abs_of_nonneg (gPos_nonneg _)]
    have harc0 : 0 ≤ arcsinDeg (v / 2) := by
      rw [← arcsinDeg_zero]; unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num))
        (le_of_lt Real.pi_pos)
    have harc30 : arcsinDeg (v / 2) ≤ 30 := by
      rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num))
        (le_of_lt Real.pi_pos)
    calc gPos (min (90 - θ) (arcsinDeg (v / 2)))
        ≤ gPos (arcsinDeg (v / 2)) :=
          gPos_monoOn ⟨le_min (by linarith) harc0, (min_le_right _ _).trans (by linarith)⟩
            ⟨harc0, by linarith⟩ (min_le_right _ _)
      _ ≤ 45 * v := gPos_arcsin_le_45_mul hv0 hv1
theorem p_delaunay_nonneg {x θ₁ θ₂ : ℝ} (hdel : θ₁ + θ₂ ≤ 180)
    (hθ₁ : θ₁ ≤ 120) (hθ₂ : θ₂ ≤ 120)
    (hobt₁ : 90 < θ₁ → 2 + 2 * sinDeg (θ₁ - 90) ≤ x)
    (hobt₂ : 90 < θ₂ → 2 + 2 * sinDeg (θ₂ - 90) ≤ x) :
    0 ≤ p x θ₁ + p x θ₂ := by
  have aux : ∀ {a c : ℝ}, a + c ≤ 180 → 90 < a → a ≤ 120 →
      2 + 2 * sinDeg (a - 90) ≤ x → 0 ≤ p x a + p x c := by
    intro a c hac ha90 ha120 hx
    have hc90 : c ≤ 90 := by linarith
    unfold p
    rw [if_pos ha90, if_neg (not_lt.mpr hc90)]
    set t := a - 90
    have ht0 : 0 < t := by linarith
    have ht30 : t ≤ 30 := by linarith
    have hle1 : t ≤ 90 - c := by linarith
    have hsin_le : 2 * sinDeg t ≤ min 1 (max (x - 2) 0) := by
      have hs : sinDeg t ≤ 1 / 2 := by
        rw [← sinDeg_30]
        exact sinDeg_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ht30
      exact le_min (by linarith) (le_max_of_le_left (by linarith))
    have hle2 : t ≤ arcsinDeg (min 1 (max (x - 2) 0) / 2) := by
      rw [← arcsinDeg_sinDeg (t := t) (by linarith) (by linarith)]
      unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num))
        (le_of_lt Real.pi_pos)
    have hle : t ≤ min (90 - c) (arcsinDeg (min 1 (max (x - 2) 0) / 2)) := le_min hle1 hle2
    have hmin_le : min (90 - c) (arcsinDeg (min 1 (max (x - 2) 0) / 2)) ≤ 30 := by
      refine (min_le_right _ _).trans ?_
      rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith [min_le_left (1 : ℝ) (max (x - 2) 0)]))
          (by norm_num))
        (le_of_lt Real.pi_pos)
    have hmono := gPos_monoOn ⟨le_of_lt ht0, by linarith⟩ ⟨(le_of_lt ht0).trans hle, by linarith⟩ hle
    linarith
  by_cases h1 : 90 < θ₁
  · exact aux hdel h1 hθ₁ (hobt₁ h1)
  · by_cases h2 : 90 < θ₂
    · rw [add_comm]; exact aux (by linarith) h2 hθ₂ (hobt₂ h2)
    · unfold p; rw [if_neg h1, if_neg h2]
      linarith [gPos_nonneg (min (90 - θ₁) (arcsinDeg (min 1 (max (x - 2) 0) / 2))),
                gPos_nonneg (min (90 - θ₂) (arcsinDeg (min 1 (max (x - 2) 0) / 2)))]
end ErdosOler.M1
end

/-! ## The positive degree budget -/

section
namespace ErdosOler.M3
open scoped BigOperators
structure PlaneMap (V D : Type*) [DecidableEq V] [DecidableEq D] where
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
  coreV : Finset V
  regular_outside_core : ∀ v, v ∉ coreV → ((fiber_finite v).toFinset.card : ℤ) - 6 = 0
  sum_defect_zero : ∑ v ∈ coreV, (((fiber_finite v).toFinset.card : ℤ) - 6) = 0
  noLoops : ∀ d, tail d ≠ tail (rev d)
  noParallel : ∀ d₁ d₂, tail d₁ = tail d₂ → tail (rev d₁) = tail (rev d₂) → d₁ = d₂
namespace PlaneMap
variable {V D : Type*} [DecidableEq V] [DecidableEq D] (M : PlaneMap V D)
def head (d : D) : V := M.tail (M.rev d)
def opp (d : D) : V := M.tail (M.fnext (M.fnext d))
def vrot : Equiv.Perm D := M.fnext.symm.trans M.rev
noncomputable def dartFiber (v : V) : Finset D := (M.fiber_finite v).toFinset
noncomputable def deg (v : V) : ℕ := (M.dartFiber v).card
noncomputable def defect (v : V) : ℤ := (M.deg v : ℤ) - 6
noncomputable def posExcess : ℤ := ∑ v ∈ M.coreV, max (M.defect v) 0
def Adj (u v : V) : Prop := ∃ d : D, M.tail d = u ∧ M.head d = v
def qDart (a : V → ℝ) (d : D) : ℝ :=
  a (M.tail d) + a (M.head d) - 2 * a (M.opp d)
def edgeTest (a : V → ℝ) (d : D) : ℝ :=
  a (M.tail d) + a (M.head d) - a (M.opp d) - a (M.opp (M.rev d))
@[simp] lemma mem_dartFiber {v : V} {d : D} : d ∈ M.dartFiber v ↔ M.tail d = v := by
  simp [dartFiber]
@[simp] lemma head_rev (d : D) : M.head (M.rev d) = M.tail d := by
  simp [head, M.rev_rev]
@[simp] lemma fnext_symm_eq (d : D) : M.fnext.symm d = M.fnext (M.fnext d) := by
  apply M.fnext.injective
  simp [M.fnext_cube]
@[simp] lemma vrot_apply (d : D) : M.vrot d = M.rev (M.fnext.symm d) := rfl
@[simp] lemma tail_vrot (d : D) : M.tail (M.vrot d) = M.tail d := by
  have h := M.tail_fnext (M.fnext.symm d)
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm
@[simp] lemma head_vrot (d : D) : M.head (M.vrot d) = M.opp d := by
  simp [head, vrot, M.rev_rev, opp]
lemma tail_fnext_eq_head (d : D) : M.tail (M.fnext d) = M.head d :=
  M.tail_fnext d
lemma head_fnext (d : D) : M.head (M.fnext d) = M.opp d := by
  rw [← M.tail_fnext_eq_head]; rfl
lemma head_fnext_sq (d : D) : M.head (M.fnext (M.fnext d)) = M.tail d := by
  rw [← M.tail_fnext_eq_head, M.fnext_cube]
lemma noParallel_head {d₁ d₂ : D} (h1 : M.tail d₁ = M.tail d₂) (h2 : M.head d₁ = M.head d₂) :
    d₁ = d₂ :=
  M.noParallel d₁ d₂ h1 h2
lemma adj_symm {u v : V} (h : M.Adj u v) : M.Adj v u := by
  rcases h with ⟨d, h1, h2⟩
  exact ⟨M.rev d, h2, by simp [h1]⟩
structure WeightBudget (M : PlaneMap V D) where
  sigma_lt_with_failures :
    ∀ (a : V → ℝ) (F : Finset D),
      (∀ d ∈ F, M.rev d ∈ F) →
      (∀ d, M.qDart a d ≤ 2) →
      (∀ d, d ∉ F → M.edgeTest a d ≤ 1) →
      (∀ d, a (M.tail d) - a (M.head d) ≤ 6 / 5) →
      60 * ∑ v ∈ M.coreV, a v * (M.defect v : ℝ) < 200 + 15 * (F.card : ℝ)
lemma rev_inv_card_even {F : Finset D} (hF : ∀ d ∈ F, M.rev d ∈ F) :
    2 ∣ F.card := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases hem : F = ∅
    · subst hem
      simp only [Finset.card_empty] at hn
      rw [← hn]
      exact dvd_zero 2
    · obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      have hrd : M.rev d ∈ F := hF d hd
      have hne : M.rev d ≠ d := M.rev_ne d
      set F' := (F.erase d).erase (M.rev d)
      have hcard : F.card = F'.card + 2 := by
        have h1 : (F.erase d).card + 1 = F.card := Finset.card_erase_add_one hd
        have hrd' : M.rev d ∈ F.erase d := Finset.mem_erase.mpr ⟨hne, hrd⟩
        have h2 : F'.card + 1 = (F.erase d).card := Finset.card_erase_add_one hrd'
        omega
      have hF' : ∀ x ∈ F', M.rev x ∈ F' := by
        intro x hx
        simp only [F', Finset.mem_erase] at hx ⊢
        refine ⟨fun h => hx.2.1 (by simpa [M.rev_rev] using congrArg M.rev h),
                fun h => hx.1 (by simpa [M.rev_rev] using congrArg M.rev h),
                hF x hx.2.2⟩
      have hdiv := ih F'.card (by omega) hF' rfl
      rw [← hn, hcard]
      exact dvd_add hdiv (dvd_refl 2)
def IsUnsupportedDart (X : V → Prop) (d : D) : Prop :=
  X (M.tail d) ∧ X (M.head d) ∧ ¬ X (M.opp d) ∧ ¬ X (M.opp (M.rev d))
theorem lemma_binary (B : WeightBudget M) (X : V → Prop) [DecidablePred X]
    (U : Finset D)
    (hU_rev : ∀ d ∈ U, M.rev d ∈ U)
    (hU_cover : ∀ d, M.IsUnsupportedDart X d → d ∈ U) :
    2 * ∑ v ∈ M.coreV.filter X, M.defect v - (U.card / 2 : ℤ) ≤ 6 := by
  let a : V → ℝ := fun v => if X v then 1 else 0
  have hq : ∀ d, M.qDart a d ≤ 2 := by
    intro d; unfold qDart a; split_ifs <;> norm_num
  have hwall : ∀ d, a (M.tail d) - a (M.head d) ≤ 6 / 5 := by
    intro d; unfold a; split_ifs <;> norm_num
  have hedge : ∀ d, d ∉ U → M.edgeTest a d ≤ 1 := by
    intro d hd
    unfold edgeTest a
    by_cases h1 : X (M.tail d) <;> by_cases h2 : X (M.head d) <;>
    by_cases h3 : X (M.opp d) <;> by_cases h4 : X (M.opp (M.rev d))
    all_goals try (simp only [h1, h2, h3, h4, ↓reduceIte]; norm_num)
    exact absurd (hU_cover d ⟨h1, h2, h3, h4⟩) hd
  have hsig := B.sigma_lt_with_failures a U hU_rev hq hedge hwall
  have hsum_eq : ∑ v ∈ M.coreV, a v * (M.defect v : ℝ) =
      ((∑ v ∈ M.coreV.filter X, M.defect v : ℤ) : ℝ) := by
    push_cast
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    unfold a
    split_ifs <;> ring
  rw [hsum_eq] at hsig
  have heven := M.rev_inv_card_even hU_rev
  set S : ℤ := ∑ v ∈ M.coreV.filter X, M.defect v
  set u : ℕ := U.card / 2
  have hu2 : (U.card : ℝ) = 2 * (u : ℝ) := by
    have : U.card = 2 * u := (Nat.mul_div_cancel' heven).symm
    exact_mod_cast this
  rw [hu2] at hsig
  have hint : 30 * (2 * S - (u : ℤ)) < 200 := by
    have hcast : ((30 * (2 * S - (u : ℤ)) : ℤ) : ℝ) < (200 : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  omega
end PlaneMap
end ErdosOler.M3
end
section
namespace ErdosOler.GlueB
open scoped BigOperators
open ErdosOler.M1 ErdosOler.M3 ErdosOler.M7
lemma M3_H_eq_M1_H (x : ℝ) : ErdosOler.M3.H x = ErdosOler.M1.H x := rfl
theorem p_pair_nonneg_of_validTri [Cert] (T₁ T₂ : ValidTri) (hshared : T₁.z = T₂.z)
    (hdel : T₁.γ + T₂.γ ≤ 180) :
    0 ≤ pen T₁.z T₁.γ + pen T₂.z T₂.γ := Cert.pair T₁ T₂ hshared hdel
theorem p_bound_of_validTri_z [Cert] (T : ValidTri) :
    |pen T.z T.γ| ≤ 45 * min 1 (max (T.z - 2) 0) := Cert.bound T
private lemma three_mul_sum_of_fnext_inv {D : Type*} [DecidableEq D]
    (fnext : Equiv.Perm D) (hfnext_cube : ∀ d, fnext (fnext (fnext d)) = d)
    (S : Finset D) (hS : ∀ d ∈ S, fnext d ∈ S) (f : D → ℝ) :
    3 * ∑ d ∈ S, f d = ∑ d ∈ S, (f d + f (fnext d) + f (fnext (fnext d))) := by
  have h1 : ∑ d ∈ S, f (fnext d) = ∑ d ∈ S, f d := by
    refine Finset.sum_bij (fun d _ => fnext d) (fun d hd => hS d hd) ?_ ?_ (fun _ _ => rfl)
    · intro d₁ _ d₂ _ h; exact fnext.injective h
    · intro d hd
      exact ⟨fnext (fnext d), hS _ (hS d hd), hfnext_cube d⟩
  have h2 : ∑ d ∈ S, f (fnext (fnext d)) = ∑ d ∈ S, f d := by
    refine Finset.sum_bij (fun d _ => fnext (fnext d)) (fun d hd => hS _ (hS d hd)) ?_ ?_ (fun _ _ => rfl)
    · intro d₁ _ d₂ _ h; exact fnext.injective (fnext.injective h)
    · intro d hd
      exact ⟨fnext d, hS d hd, hfnext_cube d⟩
  simp only [Finset.sum_add_distrib, h1, h2]
  ring
theorem weightedDisk_hfacebound_of_validTri [ErdosOler.M1.Cert] {V D : Type*} [DecidableEq V] [DecidableEq D]
    (W : WeightedDisk V D)
    (htri : ∀ d ∈ W.diskD, ∃ T : ValidTri,
      T.x = W.lenSq d ∧ T.y = W.lenSq (W.fnext d) ∧ T.z = W.lenSq (W.fnext (W.fnext d)) ∧
      T.α = W.angle d ∧ T.β = W.angle (W.fnext d) ∧ T.γ = W.angle (W.fnext (W.fnext d)) ∧
      W.B_dart d + W.B_dart (W.fnext d) + W.B_dart (W.fnext (W.fnext d)) = B_heron T.x T.y T.z)
    (hp : ∀ d ∈ W.diskD, W.p_val d = pen (W.lenSq d) (W.angle d))
    (a : V → ℝ) (hq : ∀ d ∈ W.diskD, W.qDart a d ≤ 2) :
    ∑ d ∈ W.diskD, (W.QDart a d + (1 - max (W.qDart a d) 0) * ErdosOler.M3.H (W.lenSq d) + W.p_val d) ≤
      100 * ∑ d ∈ W.diskD, (W.B_dart d - 1 / 3) := by
  let lhs : D → ℝ := fun d =>
    W.QDart a d + (1 - max (W.qDart a d) 0) * ErdosOler.M3.H (W.lenSq d) + W.p_val d
  let rhs : D → ℝ := fun d => 100 * (W.B_dart d - 1 / 3)
  have h3L := three_mul_sum_of_fnext_inv W.fnext W.fnext_cube W.diskD W.diskD_fnext lhs
  have h3R := three_mul_sum_of_fnext_inv W.fnext W.fnext_cube W.diskD W.diskD_fnext rhs
  have hsum_le : ∑ d ∈ W.diskD, (lhs d + lhs (W.fnext d) + lhs (W.fnext (W.fnext d))) ≤
      ∑ d ∈ W.diskD, (rhs d + rhs (W.fnext d) + rhs (W.fnext (W.fnext d))) := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : W.fnext d ∈ W.diskD := W.diskD_fnext d hd
    have hd2 : W.fnext (W.fnext d) ∈ W.diskD := W.diskD_fnext _ hd1
    rcases htri d hd with ⟨T, hx, hy, hz, hα, hβ, hγ, hB⟩
    set a₁ := a (W.opp d)
    set a₂ := a (W.opp (W.fnext d))
    set a₃ := a (W.opp (W.fnext (W.fnext d)))
    have hopp1 : W.opp (W.fnext d) = W.tail d := by
      unfold WeightedDisk.opp; rw [W.fnext_cube]
    have hopp2 : W.opp (W.fnext (W.fnext d)) = W.head d := by
      unfold WeightedDisk.opp WeightedDisk.head
      rw [W.fnext_cube, W.tail_fnext]
    have hhead1 : W.head (W.fnext d) = W.opp d := by
      unfold WeightedDisk.head WeightedDisk.opp
      rw [← W.tail_fnext]
    have htail2 : W.tail (W.fnext (W.fnext d)) = W.opp d := rfl
    have hhead2 : W.head (W.fnext (W.fnext d)) = W.tail d := by
      unfold WeightedDisk.head
      rw [← W.tail_fnext, W.fnext_cube]
    have hq0_eq : W.qDart a d = a₂ + a₃ - 2 * a₁ := by
      unfold WeightedDisk.qDart; simp only [a₁, a₂, a₃, hopp1, hopp2]
    have hq1_eq : W.qDart a (W.fnext d) = a₃ + a₁ - 2 * a₂ := by
      unfold WeightedDisk.qDart
      rw [W.tail_fnext, hhead1]
      simp only [a₁, a₂, a₃, hopp1, hopp2, WeightedDisk.head]
    have hq2_eq : W.qDart a (W.fnext (W.fnext d)) = a₁ + a₂ - 2 * a₃ := by
      unfold WeightedDisk.qDart
      rw [htail2, hhead2]
      simp only [a₁, a₂, a₃, hopp1, hopp2]
    have hq0 : a₂ + a₃ - 2 * a₁ ≤ 2 := hq0_eq ▸ hq d hd
    have hq1 : a₃ + a₁ - 2 * a₂ ≤ 2 := hq1_eq ▸ hq _ hd1
    have hq2 : a₁ + a₂ - 2 * a₃ ≤ 2 := hq2_eq ▸ hq _ hd2
    have hfb : (a₁ * (60 - T.α) + (1 - max (a₂ + a₃ - 2 * a₁) 0) * ErdosOler.M1.H T.x + pen T.x T.α) +
        (a₂ * (60 - T.β) + (1 - max (a₃ + a₁ - 2 * a₂) 0) * ErdosOler.M1.H T.y + pen T.y T.β) +
        (a₃ * (60 - T.γ) + (1 - max (a₁ + a₂ - 2 * a₃) 0) * ErdosOler.M1.H T.z + pen T.z T.γ) ≤
        100 * (B_heron T.x T.y T.z - 1) :=
      Cert.face T a₁ a₂ a₃ hq0 hq1 hq2
    simp only [lhs, rhs, WeightedDisk.QDart, M3_H_eq_M1_H,
      hq0_eq, hq1_eq, hq2_eq, hp d hd, hp _ hd1, hp _ hd2,
      ← hx, ← hy, ← hz, ← hα, ← hβ, ← hγ]
    change (a₁ * (60 - T.α) + (1 - max (a₂ + a₃ - 2 * a₁) 0) * ErdosOler.M1.H T.x + pen T.x T.α) +
        (a₂ * (60 - T.β) + (1 - max (a₃ + a₁ - 2 * a₂) 0) * ErdosOler.M1.H T.y + pen T.y T.β) +
        (a₃ * (60 - T.γ) + (1 - max (a₁ + a₂ - 2 * a₃) 0) * ErdosOler.M1.H T.z + pen T.z T.γ) ≤
      100 * (W.B_dart d - 1 / 3) + 100 * (W.B_dart (W.fnext d) - 1 / 3) +
        100 * (W.B_dart (W.fnext (W.fnext d)) - 1 / 3)
    linarith [hfb, hB]
  have hR_eq : ∑ d ∈ W.diskD, rhs d = 100 * ∑ d ∈ W.diskD, (W.B_dart d - 1 / 3) := by
    simp only [rhs, Finset.mul_sum]
  linarith [h3L, h3R, hsum_le, hR_eq]
end ErdosOler.GlueB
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
@[simp] lemma validTriOfCoords_x (A B C : P2) (hne hBC hCA hAB hR) :
    (validTriOfCoords A B C hne hBC hCA hAB hR).x = normSq2 (B - C) := rfl
@[simp] lemma validTriOfCoords_y (A B C : P2) (hne hBC hCA hAB hR) :
    (validTriOfCoords A B C hne hBC hCA hAB hR).y = normSq2 (C - A) := rfl
@[simp] lemma validTriOfCoords_z (A B C : P2) (hne hBC hCA hAB hR) :
    (validTriOfCoords A B C hne hBC hCA hAB hR).z = normSq2 (A - B) := rfl
@[simp] lemma validTriOfCoords_α (A B C : P2) (hne hBC hCA hAB hR) :
    (validTriOfCoords A B C hne hBC hCA hAB hR).α = angleDeg B C A := rfl
@[simp] lemma validTriOfCoords_β (A B C : P2) (hne hBC hCA hAB hR) :
    (validTriOfCoords A B C hne hBC hCA hAB hR).β = angleDeg C A B := rfl
@[simp] lemma validTriOfCoords_γ (A B C : P2) (hne hBC hCA hAB hR) :
    (validTriOfCoords A B C hne hBC hCA hAB hR).γ = angleDeg A B C := rfl
theorem B_heron_validTriOfCoords_abs {A B C : P2}
    (hne : det2 (B - A) (C - A) ≠ 0)
    (hBC : 1 ≤ normSq2 (B - C)) (hCA : 1 ≤ normSq2 (C - A)) (hAB : 1 ≤ normSq2 (A - B))
    (hR : circumradiusSq A B C < 1) :
    let T := validTriOfCoords A B C hne hBC hCA hAB hR
    B_heron T.x T.y T.z = (4 / Real.sqrt 3) * |triAreaPt A B C| := by
  intro T
  rw [T.B_heron_eq_xy_sinγ]
  simp only [T, validTriOfCoords_x, validTriOfCoords_y, validTriOfCoords_γ]
  rw [sinDeg_angleDeg_abs hne, normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq, dist_comm C A]
  rcases dist_pos_of_det2_ne hne with ⟨_, hb_pos, ha_pos⟩
  have hsqrt : Real.sqrt (dist B C ^ 2 * dist A C ^ 2) = dist B C * dist A C := by
    rw [show dist B C ^ 2 * dist A C ^ 2 = (dist B C * dist A C) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg dist_nonneg dist_nonneg)]
  rw [hsqrt]
  unfold b triAreaPt
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hden : dist A C * dist B C ≠ 0 := (mul_pos hb_pos ha_pos).ne'
  field_simp
  ring
theorem B_heron_validTriOfCoords {A B C : P2}
    (hpos : 0 < det2 (B - A) (C - A))
    (hBC : 1 ≤ normSq2 (B - C)) (hCA : 1 ≤ normSq2 (C - A)) (hAB : 1 ≤ normSq2 (A - B))
    (hR : circumradiusSq A B C < 1) :
    let T := validTriOfCoords A B C hpos.ne' hBC hCA hAB hR
    B_heron T.x T.y T.z = (4 / Real.sqrt 3) * triAreaPt A B C := by
  intro T
  rw [B_heron_validTriOfCoords_abs]
  have harea : 0 < triAreaPt A B C := by unfold triAreaPt; linarith
  rw [abs_of_pos harea]
theorem delaunay_angle_sum_le_180_of_cos {A B C D : P2}
    (hne1 : det2 (B - A) (C - A) ≠ 0)
    (hne2 : det2 (A - B) (D - B) ≠ 0)
    (hcos : 0 ≤ cosAngle A B C + cosAngle B A D) :
    angleDeg A B C + angleDeg B A D ≤ 180 := by
  set γ₁ := angleDeg A B C
  set γ₂ := angleDeg B A D
  have h1_pos : 0 < γ₁ := angleDeg_pos hne1
  have h1_lt : γ₁ < 180 := angleDeg_lt_180 hne1
  have h2_pos : 0 < γ₂ := angleDeg_pos hne2
  have h2_lt : γ₂ < 180 := angleDeg_lt_180 hne2
  have hcos_ineq : Real.cos (degToRad (180 - γ₁)) ≤ Real.cos (degToRad γ₂) := by
    change cosDeg (180 - γ₁) ≤ cosDeg γ₂
    rw [cosDeg_180_sub, cosDeg_angleDeg hne1, cosDeg_angleDeg hne2]
    linarith
  have hmem1 : degToRad (180 - γ₁) ∈ Set.Icc 0 Real.pi := by
    unfold degToRad
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hmem2 : degToRad γ₂ ∈ Set.Icc 0 Real.pi := by
    unfold degToRad
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hrad_le : degToRad γ₂ ≤ degToRad (180 - γ₁) := by
    by_contra hlt
    push Not at hlt
    have := Real.strictAntiOn_cos hmem1 hmem2 hlt
    linarith
  unfold degToRad at hrad_le
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith
theorem p_pair_nonneg_of_coords_cos [Cert] {A B C D : P2}
    (hne1 : det2 (B - A) (C - A) ≠ 0)
    (hne2 : det2 (A - B) (D - B) ≠ 0)
    (hBC : 1 ≤ normSq2 (B - C)) (hCA : 1 ≤ normSq2 (C - A)) (hAB : 1 ≤ normSq2 (A - B))
    (hAD : 1 ≤ normSq2 (A - D)) (hDB : 1 ≤ normSq2 (D - B))
    (hR1 : circumradiusSq A B C < 1)
    (hR2 : circumradiusSq B A D < 1)
    (hcos : 0 ≤ cosAngle A B C + cosAngle B A D) :
    0 ≤ pen (normSq2 (A - B)) (angleDeg A B C) + pen (normSq2 (A - B)) (angleDeg B A D) := by
  have hBA_eq : normSq2 (B - A) = normSq2 (A - B) := by
    rw [normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq, dist_comm]
  let T1 := validTriOfCoords A B C hne1 hBC hCA hAB hR1
  let T2 := validTriOfCoords B A D hne2 hAD hDB (hBA_eq ▸ hAB) hR2
  have hshared : T1.z = T2.z := by
    simp only [T1, T2, validTriOfCoords_z, hBA_eq]
  have hdel : T1.γ + T2.γ ≤ 180 :=
    delaunay_angle_sum_le_180_of_cos hne1 hne2 hcos
  have h := p_pair_nonneg_of_validTri T1 T2 hshared hdel
  simpa only [T1, T2, validTriOfCoords_z, validTriOfCoords_γ, hBA_eq] using h
theorem p_bound_of_coords [Cert] {A B C : P2}
    (hne : det2 (B - A) (C - A) ≠ 0)
    (hBC : 1 ≤ normSq2 (B - C)) (hCA : 1 ≤ normSq2 (C - A)) (hAB : 1 ≤ normSq2 (A - B))
    (hR : circumradiusSq A B C < 1) :
    |pen (normSq2 (A - B)) (angleDeg A B C)| ≤ 45 * min 1 (max (normSq2 (A - B) - 2) 0) :=
  p_bound_of_validTri_z (validTriOfCoords A B C hne hBC hCA hAB hR)
end ErdosOler.Close1B
end
section
namespace ErdosOler.M6Struct
open scoped BigOperators
open ErdosOler.M3 ErdosOler.M3.PlaneMap ErdosOler.M4
def toPlaneMap {V D : Type*} [DecidableEq V] [DecidableEq D]
    (P : PlaneTriangulation V D) : PlaneMap V D where
  tail := P.tri.tail
  rev := P.tri.rev
  fnext := P.tri.fnext
  rev_rev := P.tri.rev_rev
  rev_ne := P.tri.rev_ne
  fnext_cube := P.tri.fnext_cube
  fnext_ne := P.tri.fnext_ne
  tail_fnext := P.tri.tail_fnext
  fiber_finite := P.tri.fiber_finite
  vrot_transitive := P.tri.vrot_transitive
  nonempty_fiber := P.tri.nonempty_fiber
  coreV := P.ext.coreV
  regular_outside_core := P.ext.regular_outside_core
  sum_defect_zero := P.ext.sum_defect_zero
  noLoops := P.simple.1
  noParallel := P.simple.2
end ErdosOler.M6Struct
end
section
namespace ErdosOler.Integration
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M3.PlaneMap ErdosOler.M4 ErdosOler.M6Struct
theorem weightBudget_of_weightedDisk {V D : Type*} [DecidableEq V] [DecidableEq D]
    (P : PlaneTriangulation V D) (W : WeightedDisk V D)
    (htail : W.tail = P.tri.tail) (hrev : W.rev = P.tri.rev) (hfnext : W.fnext = P.tri.fnext)
    (u_height : V → ℝ) (ψ : D → ℝ) (E_b E₀ : ℝ)
    (hE₀_lt : E₀ < 2)
    (hu_nonneg : ∀ v, 0 ≤ u_height v)
    (hψ_sign : ∀ d ∈ W.bdyD, 0 ≤ ψ d * (u_height (W.head d) - u_height (W.tail d)))
    (hψ_bound : ∀ d ∈ W.bdyD, |ψ d| ≤ 60 * |u_height (W.head d) - u_height (W.tail d)|)
    (hEb : 2 * (Real.sqrt 3 - 1) * ∑ v ∈ P.ext.coreV, u_height v ≤ E_b)
    (hE0 : (∑ d ∈ W.diskD, (W.B_dart d - 1 / 3)) +
           (∑ d ∈ W.bdyD, (Real.sqrt (W.lenSq d) - 1)) + E_b = E₀)
    (hangle_sum : ∀ a : V → ℝ,
      60 * ∑ v ∈ P.ext.coreV, a v * (P.tri.defect v : ℝ) =
        ∑ d ∈ W.diskD, W.QDart a d +
        ∑ d ∈ W.bdyD, (a (W.head d) - a (W.tail d)) * ψ d)
    (hwall_drop_of_edge : ∀ a : V → ℝ,
      (∀ d, a (P.tri.tail d) - a (P.tri.head d) ≤ 6 / 5) →
      ∑ d ∈ W.bdyD,
        (60 * u_height (W.head d) * max (a (W.head d) - a (W.tail d)) 0 +
         60 * u_height (W.tail d) * max (a (W.tail d) - a (W.head d)) 0) ≤
        144 * ∑ v ∈ P.ext.coreV, u_height v)
    (hfacebound : ∀ a : V → ℝ, (∀ d ∈ W.diskD, W.qDart a d ≤ 2) →
      ∑ d ∈ W.diskD, (W.QDart a d + (1 - max (W.qDart a d) 0) * H (W.lenSq d) + W.p_val d) ≤
        100 * ∑ d ∈ W.diskD, (W.B_dart d - 1 / 3)) :
    WeightBudget (toPlaneMap P) where
  sigma_lt_with_failures := by
    intro a F _hF_rev hq hedge hwall
    have hqW : ∀ d ∈ W.diskD, W.qDart a d ≤ 2 := by
      intro d _
      have := hq d
      simpa [WeightedDisk.qDart, WeightedDisk.head, WeightedDisk.opp,
        PlaneMap.qDart, PlaneMap.head, PlaneMap.opp, toPlaneMap, htail, hrev, hfnext] using this
    have hedgeW : ∀ d ∈ W.intD, d ∉ F ∩ W.intD → W.edgeTest a d ≤ 1 := by
      intro d hd hnot
      have hnotF : d ∉ F := fun h => hnot (Finset.mem_inter.mpr ⟨h, hd⟩)
      have := hedge d hnotF
      simpa [WeightedDisk.edgeTest, WeightedDisk.head, WeightedDisk.opp,
        PlaneMap.edgeTest, PlaneMap.head, PlaneMap.opp, toPlaneMap, htail, hrev, hfnext] using this
    have hW3 := W.weights_W3_with_failures a (F ∩ W.intD) P.ext.coreV P.tri.defect
      u_height ψ E_b E₀ Finset.inter_subset_right hqW hedgeW (hfacebound a hqW)
      (hangle_sum a) hu_nonneg hψ_sign hψ_bound (hwall_drop_of_edge a hwall) hEb hE0
    have hcard_le : ((F ∩ W.intD).card : ℝ) ≤ (F.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    change 60 * ∑ v ∈ P.ext.coreV, a v * (P.tri.defect v : ℝ) < 200 + 15 * (F.card : ℝ)
    linarith
end ErdosOler.Integration
namespace ErdosOler.GlueA
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M3.PlaneMap ErdosOler.M4 ErdosOler.M6Struct ErdosOler.Integration
noncomputable def wallInclDeg (d u1 u2 : ℝ) : ℝ :=
  (180 / Real.pi) * Real.arcsin ((u2 - u1) / d)
private lemma sin_ge_three_div_pi_mul {x : ℝ} (hx0 : 0 ≤ x) (hx6 : x ≤ Real.pi / 6) :
    3 * x / Real.pi ≤ Real.sin x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  rcases eq_or_lt_of_le hx6 with rfl | hx_lt
  · rw [Real.sin_pi_div_six]; field_simp [hpi.ne']; norm_num
  let f : ℝ → ℝ := fun t => Real.sin t - 3 * t / Real.pi
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.cos t - 3 / Real.pi) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun s : ℝ => 3 * s / Real.pi) (3 / Real.pi) t := by
      have : (fun s : ℝ => 3 * s / Real.pi) = fun s : ℝ => (3 / Real.pi) * s := by ext s; ring
      rw [this]
      simpa using (hasDerivAt_id t).const_mul (3 / Real.pi)
    exact h1.sub h2
  have hf_cont : Continuous f := by
    unfold f; fun_prop
  obtain ⟨c1, ⟨hc1_0, hc1_x⟩, hc1_eq⟩ := exists_hasDerivAt_eq_slope f (fun t => Real.cos t - 3 / Real.pi)
    hx_pos hf_cont.continuousOn (fun t _ => hf_deriv t)
  obtain ⟨c2, ⟨hc2_x, hc2_6⟩, hc2_eq⟩ := exists_hasDerivAt_eq_slope f (fun t => Real.cos t - 3 / Real.pi)
    hx_lt hf_cont.continuousOn (fun t _ => hf_deriv t)
  have hcos_le : Real.cos c2 ≤ Real.cos c1 :=
    (Real.strictAntiOn_cos (⟨by linarith, by linarith⟩ : c1 ∈ Set.Icc 0 Real.pi)
      (⟨by linarith, by linarith⟩ : c2 ∈ Set.Icc 0 Real.pi) (by linarith)).le
  have hf0 : f 0 = 0 := by simp [f]
  have hf6 : f (Real.pi / 6) = 0 := by
    dsimp [f]; rw [Real.sin_pi_div_six]; field_simp [hpi.ne']; ring
  rw [hf0, sub_zero, sub_zero] at hc1_eq
  rw [hf6, zero_sub] at hc2_eq
  have hslope : -f x / (Real.pi / 6 - x) ≤ f x / x := by linarith
  have hden1 : 0 < x := hx_pos
  have hden2 : 0 < Real.pi / 6 - x := by linarith
  rw [div_le_div_iff₀ hden2 hden1] at hslope
  have hfx_nn : 0 ≤ f x := by nlinarith
  dsimp [f] at hfx_nn
  linarith
private lemma arcsin_deg_le_sixty_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (180 / Real.pi) * Real.arcsin t ≤ 60 * t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set x := Real.arcsin t
  have hx0 : 0 ≤ x := Real.arcsin_nonneg.mpr ht0
  have hx6 : x ≤ Real.pi / 6 := by
    calc x = Real.arcsin t := rfl
      _ ≤ Real.arcsin (1 / 2) := Real.arcsin_le_arcsin ht1
      _ = Real.pi / 6 := by rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith) (by linarith)]
  have hsin : 3 * x / Real.pi ≤ Real.sin x := sin_ge_three_div_pi_mul hx0 hx6
  rw [Real.sin_arcsin (by linarith) (by linarith)] at hsin
  have hmul : 60 * (3 * x / Real.pi) ≤ 60 * t := by linarith
  have heq : 60 * (3 * x / Real.pi) = (180 / Real.pi) * x := by ring
  linarith
lemma wallInclDeg_sign {d u1 u2 : ℝ} (hd : 0 < d) :
    0 ≤ wallInclDeg d u1 u2 * (u2 - u1) := by
  unfold wallInclDeg
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : 0 < 180 / Real.pi := div_pos (by norm_num) hpi
  rcases le_or_gt 0 (u2 - u1) with hnn | hneg
  · have harc : 0 ≤ Real.arcsin ((u2 - u1) / d) :=
      Real.arcsin_nonneg.mpr (div_nonneg hnn hd.le)
    exact mul_nonneg (mul_nonneg hc.le harc) hnn
  · have harc : Real.arcsin ((u2 - u1) / d) ≤ 0 :=
      Real.arcsin_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg hneg.le hd.le)
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le harc) hneg.le
lemma wallInclDeg_abs_le {d u1 u2 : ℝ} (hd : 1 ≤ d) (hdiff : |u2 - u1| ≤ 1 / 2) :
    |wallInclDeg d u1 u2| ≤ 60 * |u2 - u1| := by
  unfold wallInclDeg
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd_pos : 0 < d := by linarith
  rw [abs_mul, abs_of_pos (div_pos (by norm_num) hpi)]
  have harg_abs : |(u2 - u1) / d| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hd_pos]
    calc |u2 - u1| / d ≤ |u2 - u1| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hd
      _ = |u2 - u1| := div_one _
      _ ≤ 1 / 2 := hdiff
  have harc_abs : |Real.arcsin ((u2 - u1) / d)| = Real.arcsin |(u2 - u1) / d| := by
    rcases le_or_gt 0 ((u2 - u1) / d) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.arcsin_nonneg.mpr h)]
    · rw [abs_of_neg h, abs_of_nonpos (Real.arcsin_nonpos.mpr h.le), Real.arcsin_neg]
  rw [harc_abs]
  have hle := arcsin_deg_le_sixty_mul (abs_nonneg _) harg_abs
  have hdiv_le : |(u2 - u1) / d| ≤ |u2 - u1| := by
    rw [abs_div, abs_of_pos hd_pos]
    exact div_le_self (abs_nonneg _) hd
  linarith
theorem Eb_ge_wall_height_sum {V D : Type*} [DecidableEq V] [DecidableEq D]
    (W : WeightedDisk V D) (coreV bdyV : Finset V) (hbdy_sub : bdyV ⊆ coreV)
    (u : V → ℝ) (g : D → ℝ)
    (hu_zero : ∀ v ∈ coreV, v ∉ bdyV → u v = 0)
    (hu_bounds : ∀ v ∈ bdyV, 0 ≤ u v ∧ u v < 1 / 2)
    (htail_bij : Set.BijOn W.tail (W.bdyD : Set D) (bdyV : Set V))
    (hhead_bij : Set.BijOn W.head (W.bdyD : Set D) (bdyV : Set V))
    (hg_nonneg : ∀ d ∈ W.bdyD, 0 ≤ g d)
    (hpyth : ∀ d ∈ W.bdyD, g d ^ 2 + (u (W.tail d) - u (W.head d)) ^ 2 = W.lenSq d) :
    2 * (Real.sqrt 3 - 1) * ∑ v ∈ coreV, u v ≤
      ∑ d ∈ W.bdyD,
        (2 * g d * (u (W.tail d) + u (W.head d)) / Real.sqrt 3 -
          (Real.sqrt (W.lenSq d) - g d)) := by
  have hsum_core : ∑ v ∈ coreV, u v = ∑ v ∈ bdyV, u v := by
    symm
    refine Finset.sum_subset hbdy_sub ?_
    intro v hv hnot
    exact hu_zero v hv hnot
  have hsum_tail : ∑ d ∈ W.bdyD, u (W.tail d) = ∑ v ∈ bdyV, u v :=
    Finset.sum_bij (fun d _ => W.tail d)
      (fun d hd => htail_bij.mapsTo hd)
      (fun d1 hd1 d2 hd2 h => htail_bij.injOn hd1 hd2 h)
      (fun v hv => by
        rcases htail_bij.surjOn hv with ⟨d, hd, rfl⟩
        exact ⟨d, hd, rfl⟩)
      (fun _ _ => rfl)
  have hsum_head : ∑ d ∈ W.bdyD, u (W.head d) = ∑ v ∈ bdyV, u v :=
    Finset.sum_bij (fun d _ => W.head d)
      (fun d hd => hhead_bij.mapsTo hd)
      (fun d1 hd1 d2 hd2 h => hhead_bij.injOn hd1 hd2 h)
      (fun v hv => by
        rcases hhead_bij.surjOn hv with ⟨d, hd, rfl⟩
        exact ⟨d, hd, rfl⟩)
      (fun _ _ => rfl)
  have hlink_sum :
      ∑ d ∈ W.bdyD, (Real.sqrt 3 - 1) * (u (W.tail d) + u (W.head d)) ≤
        ∑ d ∈ W.bdyD,
          (2 * g d * (u (W.tail d) + u (W.head d)) / Real.sqrt 3 -
            (Real.sqrt (W.lenSq d) - g d)) := by
    apply Finset.sum_le_sum
    intro d hd
    have hd_disk : d ∈ W.diskD := (Finset.mem_filter.mp hd).1
    have hlen1 : 1 ≤ W.lenSq d := W.one_le_lenSq d hd_disk
    have hd1 : 1 ≤ Real.sqrt (W.lenSq d) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlen1
    have hsq : Real.sqrt (W.lenSq d) ^ 2 = W.lenSq d := Real.sq_sqrt (by linarith)
    have ht_mem : W.tail d ∈ bdyV := htail_bij.mapsTo hd
    have hh_mem : W.head d ∈ bdyV := hhead_bij.mapsTo hd
    have hpyth' : g d ^ 2 + (u (W.tail d) - u (W.head d)) ^ 2 = Real.sqrt (W.lenSq d) ^ 2 := by
      rw [hsq]; exact hpyth d hd
    have hest := (boundary_link_estimates hd1 (hg_nonneg d hd)
      (hu_bounds _ ht_mem).1 (hu_bounds _ ht_mem).2
      (hu_bounds _ hh_mem).1 (hu_bounds _ hh_mem).2 hpyth').2.2.2.2
    have h2 : 2 * (g d * (u (W.tail d) + u (W.head d)) / Real.sqrt 3 -
          (Real.sqrt (W.lenSq d) - g d) / 2) =
        2 * g d * (u (W.tail d) + u (W.head d)) / Real.sqrt 3 -
          (Real.sqrt (W.lenSq d) - g d) := by ring
    linarith
  calc 2 * (Real.sqrt 3 - 1) * ∑ v ∈ coreV, u v
      = (Real.sqrt 3 - 1) * (∑ v ∈ bdyV, u v + ∑ v ∈ bdyV, u v) := by rw [hsum_core]; ring
    _ = (Real.sqrt 3 - 1) * (∑ d ∈ W.bdyD, u (W.tail d) + ∑ d ∈ W.bdyD, u (W.head d)) := by
          rw [hsum_tail, hsum_head]
    _ = ∑ d ∈ W.bdyD, (Real.sqrt 3 - 1) * (u (W.tail d) + u (W.head d)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := hlink_sum
theorem wall_drop_of_edge_bound {V D : Type*} [DecidableEq V] [DecidableEq D]
    (W : WeightedDisk V D) (coreV : Finset V) (u : V → ℝ)
    (hu_nonneg : ∀ v, 0 ≤ u v)
    (htail_maps : Set.MapsTo W.tail (W.bdyD : Set D) (coreV : Set V))
    (htail_inj : Set.InjOn W.tail (W.bdyD : Set D))
    (hhead_maps : Set.MapsTo W.head (W.bdyD : Set D) (coreV : Set V))
    (hhead_inj : Set.InjOn W.head (W.bdyD : Set D))
    (a : V → ℝ) (hwall : ∀ d : D, a (W.tail d) - a (W.head d) ≤ 6 / 5) :
    ∑ d ∈ W.bdyD,
        (60 * u (W.head d) * max (a (W.head d) - a (W.tail d)) 0 +
         60 * u (W.tail d) * max (a (W.tail d) - a (W.head d)) 0) ≤
      144 * ∑ v ∈ coreV, u v := by
  have hterm : ∀ d ∈ W.bdyD,
      60 * u (W.head d) * max (a (W.head d) - a (W.tail d)) 0 +
      60 * u (W.tail d) * max (a (W.tail d) - a (W.head d)) 0 ≤
      72 * u (W.head d) + 72 * u (W.tail d) := by
    intro d _
    have h1 : a (W.tail d) - a (W.head d) ≤ 6 / 5 := hwall d
    have h2 : a (W.head d) - a (W.tail d) ≤ 6 / 5 := by
      have := hwall (W.rev d)
      rwa [W.head_rev] at this
    have hm1 : max (a (W.tail d) - a (W.head d)) 0 ≤ 6 / 5 := max_le h1 (by norm_num)
    have hm2 : max (a (W.head d) - a (W.tail d)) 0 ≤ 6 / 5 := max_le h2 (by norm_num)
    have hu1 : 0 ≤ u (W.tail d) := hu_nonneg _
    have hu2 : 0 ≤ u (W.head d) := hu_nonneg _
    nlinarith
  have hsum_le :
      ∑ d ∈ W.bdyD,
        (60 * u (W.head d) * max (a (W.head d) - a (W.tail d)) 0 +
         60 * u (W.tail d) * max (a (W.tail d) - a (W.head d)) 0) ≤
      72 * ∑ d ∈ W.bdyD, u (W.head d) + 72 * ∑ d ∈ W.bdyD, u (W.tail d) := by
    calc _ ≤ ∑ d ∈ W.bdyD, (72 * u (W.head d) + 72 * u (W.tail d)) := Finset.sum_le_sum hterm
      _ = 72 * ∑ d ∈ W.bdyD, u (W.head d) + 72 * ∑ d ∈ W.bdyD, u (W.tail d) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hhead_le : ∑ d ∈ W.bdyD, u (W.head d) ≤ ∑ v ∈ coreV, u v := by
    rw [← Finset.sum_image hhead_inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hu_nonneg v)
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨d, hd, rfl⟩
    exact hhead_maps hd
  have htail_le : ∑ d ∈ W.bdyD, u (W.tail d) ≤ ∑ v ∈ coreV, u v := by
    rw [← Finset.sum_image htail_inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hu_nonneg v)
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨d, hd, rfl⟩
    exact htail_maps hd
  linarith
theorem angle_sum_defect_identity {V D : Type*} [DecidableEq V] [DecidableEq D]
    (W : WeightedDisk V D) (coreV : Finset V) (defect : V → ℤ) (ψ : D → ℝ)
    (hopp_mem : ∀ d ∈ W.diskD, W.opp d ∈ coreV)
    (hhead_mem : ∀ d ∈ W.bdyD, W.head d ∈ coreV)
    (htail_mem : ∀ d ∈ W.bdyD, W.tail d ∈ coreV)
    (hlocal : ∀ v ∈ coreV,
      60 * (defect v : ℝ) =
        (∑ d ∈ W.diskD.filter (fun d => W.opp d = v), (60 - W.angle d)) +
        (∑ d ∈ W.bdyD.filter (fun d => W.head d = v), ψ d) -
        (∑ d ∈ W.bdyD.filter (fun d => W.tail d = v), ψ d))
    (a : V → ℝ) :
    60 * ∑ v ∈ coreV, a v * (defect v : ℝ) =
      ∑ d ∈ W.diskD, W.QDart a d +
      ∑ d ∈ W.bdyD, (a (W.head d) - a (W.tail d)) * ψ d := by
  have hQ_group :
      ∑ d ∈ W.diskD, W.QDart a d =
        ∑ v ∈ coreV, a v * ∑ d ∈ W.diskD.filter (fun d => W.opp d = v), (60 - W.angle d) := by
    rw [(Finset.sum_fiberwise_of_maps_to hopp_mem (f := fun d => W.QDart a d)).symm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hv : W.opp d = v := (Finset.mem_filter.mp hd).2
    simp [WeightedDisk.QDart, hv]
  have hhead_group :
      ∑ d ∈ W.bdyD, a (W.head d) * ψ d =
        ∑ v ∈ coreV, a v * ∑ d ∈ W.bdyD.filter (fun d => W.head d = v), ψ d := by
    rw [(Finset.sum_fiberwise_of_maps_to hhead_mem (f := fun d => a (W.head d) * ψ d)).symm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hv : W.head d = v := (Finset.mem_filter.mp hd).2
    rw [hv]
  have htail_group :
      ∑ d ∈ W.bdyD, a (W.tail d) * ψ d =
        ∑ v ∈ coreV, a v * ∑ d ∈ W.bdyD.filter (fun d => W.tail d = v), ψ d := by
    rw [(Finset.sum_fiberwise_of_maps_to htail_mem (f := fun d => a (W.tail d) * ψ d)).symm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hv : W.tail d = v := (Finset.mem_filter.mp hd).2
    rw [hv]
  have hbdy_split :
      ∑ d ∈ W.bdyD, (a (W.head d) - a (W.tail d)) * ψ d =
        ∑ d ∈ W.bdyD, a (W.head d) * ψ d - ∑ d ∈ W.bdyD, a (W.tail d) * ψ d := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hbdy_split, hQ_group, hhead_group, htail_group, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hl := hlocal v hv
  linear_combination a v * hl
lemma physical_budget_identity {A0 p0 areaDisk perimDisk : ℝ} {n b F : ℕ}
    (hF : F = 2 * n - b - 2) (hF_ge : b + 2 ≤ 2 * n) :
    let E0 := (4 / Real.sqrt 3) * A0 + p0 + 2 - 2 * (n : ℝ)
    let Eb := (4 / Real.sqrt 3) * (A0 - areaDisk) - (perimDisk - p0)
    let S := (4 / Real.sqrt 3) * areaDisk - (F : ℝ)
    let Jpartial := perimDisk - (b : ℝ)
    S + Jpartial + Eb = E0 := by
  dsimp only
  have hF_real : (F : ℝ) = 2 * (n : ℝ) - (b : ℝ) - 2 := by
    have hnat : F + b + 2 = 2 * n := by omega
    have hcast : (F : ℝ) + (b : ℝ) + 2 = 2 * (n : ℝ) := by exact_mod_cast hnat
    linarith
  rw [hF_real]
  ring
theorem weightedDisk_budget_identity {V D : Type*} [DecidableEq V] [DecidableEq D]
    (W : WeightedDisk V D) {A0 p0 areaDisk E_b : ℝ} {n F : ℕ}
    (hF : F = 2 * n - W.bdyD.card - 2) (hF_ge : W.bdyD.card + 2 ≤ 2 * n)
    (hcard_disk : W.diskD.card = 3 * F)
    (hB_sum : ∑ d ∈ W.diskD, W.B_dart d = (4 / Real.sqrt 3) * areaDisk)
    (hEb_eq : E_b = (4 / Real.sqrt 3) * (A0 - areaDisk) -
        ((∑ d ∈ W.bdyD, Real.sqrt (W.lenSq d)) - p0)) :
    (∑ d ∈ W.diskD, (W.B_dart d - 1 / 3)) +
    (∑ d ∈ W.bdyD, (Real.sqrt (W.lenSq d) - 1)) + E_b =
      (4 / Real.sqrt 3) * A0 + p0 + 2 - 2 * (n : ℝ) := by
  have hS : ∑ d ∈ W.diskD, (W.B_dart d - 1 / 3) = (4 / Real.sqrt 3) * areaDisk - (F : ℝ) := by
    rw [Finset.sum_sub_distrib, hB_sum, Finset.sum_const, nsmul_eq_mul, hcard_disk]
    push_cast; ring
  have hJ : ∑ d ∈ W.bdyD, (Real.sqrt (W.lenSq d) - 1) =
      (∑ d ∈ W.bdyD, Real.sqrt (W.lenSq d)) - (W.bdyD.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hS, hJ, hEb_eq]
  exact physical_budget_identity (A0 := A0) (p0 := p0) (areaDisk := areaDisk)
    (perimDisk := ∑ d ∈ W.bdyD, Real.sqrt (W.lenSq d)) hF hF_ge
structure GeometricDiskData (V_phys D_phys : Type*)
    [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys] where
  phys : PhysicalDisk V_phys D_phys
  hvrot : ∀ d₁ d₂ : phys.GluedD, phys.gluedTail d₁ = phys.gluedTail d₂ →
    ∃ n : ℕ, ((phys.gluedFnext.symm.trans phys.gluedRev) ^[n]) d₁ = d₂
  coreV : Finset phys.GluedV
  bdyV : Finset phys.GluedV
  hbdy_sub : bdyV ⊆ coreV
  hreg : ∀ v, v ∉ coreV → (phys.gluedTriangulation hvrot).defect v = 0
  hsum0 : ∑ v ∈ coreV, (phys.gluedTriangulation hvrot).defect v = 0
  hsimple : (phys.gluedTriangulation hvrot).IsSimple
  lenSq : phys.GluedD → ℝ
  angle : phys.GluedD → ℝ
  B_dart : phys.GluedD → ℝ
  u_height : phys.GluedV → ℝ
  g_proj : phys.GluedD → ℝ
  hlenSq_rev : ∀ d, lenSq (phys.gluedRev d) = lenSq d
  hone_le : ∀ d : D_phys, 1 ≤ lenSq (Sum.inl d)
  hu_zero : ∀ v ∈ coreV, v ∉ bdyV → u_height v = 0
  hu_nonneg : ∀ v, 0 ≤ u_height v
  hu_bounds : ∀ v ∈ bdyV, 0 ≤ u_height v ∧ u_height v < 1 / 2
  A0 : ℝ
  p0 : ℝ
  areaDisk : ℝ
  n_sites : ℕ
  F_faces : ℕ
  hE0_lt : (4 / Real.sqrt 3) * A0 + p0 + 2 - 2 * (n_sites : ℝ) < 2
  hF_euler : F_faces = 2 * n_sites -
      ((Finset.univ.image (Sum.inl : D_phys → phys.GluedD)).filter
        (fun d => phys.gluedRev d ∉ Finset.univ.image (Sum.inl : D_phys → phys.GluedD))).card - 2
  hF_ge : ((Finset.univ.image (Sum.inl : D_phys → phys.GluedD)).filter
        (fun d => phys.gluedRev d ∉ Finset.univ.image (Sum.inl : D_phys → phys.GluedD))).card +
      2 ≤ 2 * n_sites
  hcard_disk : (Finset.univ.image (Sum.inl : D_phys → phys.GluedD)).card = 3 * F_faces
  hB_sum : ∑ d ∈ Finset.univ.image (Sum.inl : D_phys → phys.GluedD), B_dart d =
      (4 / Real.sqrt 3) * areaDisk
  htail_bij : Set.BijOn phys.gluedTail
      (((Finset.univ.image (Sum.inl : D_phys → phys.GluedD)).filter
        (fun d => phys.gluedRev d ∉ Finset.univ.image (Sum.inl : D_phys → phys.GluedD))) :
        Set phys.GluedD) (bdyV : Set phys.GluedV)
  hhead_bij : Set.BijOn (fun d => phys.gluedTail (phys.gluedRev d))
      (((Finset.univ.image (Sum.inl : D_phys → phys.GluedD)).filter
        (fun d => phys.gluedRev d ∉ Finset.univ.image (Sum.inl : D_phys → phys.GluedD))) :
        Set phys.GluedD) (bdyV : Set phys.GluedV)
  hopp_mem : ∀ d ∈ Finset.univ.image (Sum.inl : D_phys → phys.GluedD),
      phys.gluedTail (phys.gluedFnext (phys.gluedFnext d)) ∈ coreV
  hg_nonneg : ∀ d ∈ ((Finset.univ.image (Sum.inl : D_phys → phys.GluedD)).filter
      (fun d => phys.gluedRev d ∉ Finset.univ.image (Sum.inl : D_phys → phys.GluedD))),
      0 ≤ g_proj d
  hpyth : ∀ d ∈ ((Finset.univ.image (Sum.inl : D_phys → phys.GluedD)).filter
      (fun d => phys.gluedRev d ∉ Finset.univ.image (Sum.inl : D_phys → phys.GluedD))),
      g_proj d ^ 2 +
        (u_height (phys.gluedTail d) - u_height (phys.gluedTail (phys.gluedRev d))) ^ 2 = lenSq d
  hEb_eq :
      (∑ d ∈ ((Finset.univ.image (Sum.inl : D_phys → phys.GluedD)).filter
          (fun d => phys.gluedRev d ∉ Finset.univ.image (Sum.inl : D_phys → phys.GluedD))),
        (2 * g_proj d * (u_height (phys.gluedTail d) + u_height (phys.gluedTail (phys.gluedRev d))) /
            Real.sqrt 3 -
          (Real.sqrt (lenSq d) - g_proj d))) =
      (4 / Real.sqrt 3) * (A0 - areaDisk) -
        ((∑ d ∈ ((Finset.univ.image (Sum.inl : D_phys → phys.GluedD)).filter
            (fun d => phys.gluedRev d ∉ Finset.univ.image (Sum.inl : D_phys → phys.GluedD))),
          Real.sqrt (lenSq d)) - p0)
  hlocal_angle : ∀ v ∈ coreV,
      60 * ((phys.gluedTriangulation hvrot).defect v : ℝ) =
        (∑ d ∈ (Finset.univ.image (Sum.inl : D_phys → phys.GluedD)).filter
            (fun d => phys.gluedTail (phys.gluedFnext (phys.gluedFnext d)) = v), (60 - angle d)) +
        (∑ d ∈ ((Finset.univ.image (Sum.inl : D_phys → phys.GluedD)).filter
            (fun d => phys.gluedRev d ∉ Finset.univ.image (Sum.inl : D_phys → phys.GluedD))).filter
            (fun d => phys.gluedTail (phys.gluedRev d) = v),
          wallInclDeg (Real.sqrt (lenSq d)) (u_height (phys.gluedTail d))
            (u_height (phys.gluedTail (phys.gluedRev d)))) -
        (∑ d ∈ ((Finset.univ.image (Sum.inl : D_phys → phys.GluedD)).filter
            (fun d => phys.gluedRev d ∉ Finset.univ.image (Sum.inl : D_phys → phys.GluedD))).filter
            (fun d => phys.gluedTail d = v),
          wallInclDeg (Real.sqrt (lenSq d)) (u_height (phys.gluedTail d))
            (u_height (phys.gluedTail (phys.gluedRev d))))
namespace GeometricDiskData
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  (G : GeometricDiskData V_phys D_phys)
def toPlaneTriangulation : PlaneTriangulation G.phys.GluedV G.phys.GluedD :=
  G.phys.gluedPlaneTriangulation G.hvrot G.coreV G.hreg G.hsum0
    G.hsimple
def toWeightedDisk (p_val : G.phys.GluedD → ℝ)
    (hp_pair : ∀ d : D_phys, ¬ G.phys.isBdy d →
      0 ≤ p_val (Sum.inl d) + p_val (G.phys.gluedRev (Sum.inl d)))
    (hp_bound : ∀ d : D_phys,
      |p_val (Sum.inl d)| ≤ 45 * min 1 (max (G.lenSq (Sum.inl d) - 2) 0)) :
    WeightedDisk G.phys.GluedV G.phys.GluedD :=
  G.phys.toWeightedDisk G.hvrot G.lenSq G.angle G.B_dart p_val
    G.hlenSq_rev G.hone_le hp_pair hp_bound
theorem glueA_weightBudget (p_val : G.phys.GluedD → ℝ)
    (hp_pair : ∀ d : D_phys, ¬ G.phys.isBdy d →
      0 ≤ p_val (Sum.inl d) + p_val (G.phys.gluedRev (Sum.inl d)))
    (hp_bound : ∀ d : D_phys,
      |p_val (Sum.inl d)| ≤ 45 * min 1 (max (G.lenSq (Sum.inl d) - 2) 0))
    (hfacebound : ∀ a : G.phys.GluedV → ℝ,
      (∀ d ∈ (G.toWeightedDisk p_val hp_pair hp_bound).diskD,
        (G.toWeightedDisk p_val hp_pair hp_bound).qDart a d ≤ 2) →
      ∑ d ∈ (G.toWeightedDisk p_val hp_pair hp_bound).diskD,
        ((G.toWeightedDisk p_val hp_pair hp_bound).QDart a d +
          (1 - max ((G.toWeightedDisk p_val hp_pair hp_bound).qDart a d) 0) *
            H ((G.toWeightedDisk p_val hp_pair hp_bound).lenSq d) +
          (G.toWeightedDisk p_val hp_pair hp_bound).p_val d) ≤
        100 * ∑ d ∈ (G.toWeightedDisk p_val hp_pair hp_bound).diskD,
          ((G.toWeightedDisk p_val hp_pair hp_bound).B_dart d - 1 / 3)) :
    WeightBudget (toPlaneMap G.toPlaneTriangulation) := by
  let P := G.toPlaneTriangulation
  let W := G.toWeightedDisk p_val hp_pair hp_bound
  let ψ : G.phys.GluedD → ℝ := fun d =>
    wallInclDeg (Real.sqrt (W.lenSq d)) (G.u_height (W.tail d)) (G.u_height (W.head d))
  let E_b : ℝ := ∑ d ∈ W.bdyD,
    (2 * G.g_proj d * (G.u_height (W.tail d) + G.u_height (W.head d)) / Real.sqrt 3 -
      (Real.sqrt (W.lenSq d) - G.g_proj d))
  let E₀ : ℝ := (4 / Real.sqrt 3) * G.A0 + G.p0 + 2 - 2 * (G.n_sites : ℝ)
  refine weightBudget_of_weightedDisk P W rfl rfl rfl G.u_height ψ E_b E₀ G.hE0_lt G.hu_nonneg
    ?_ ?_ ?_ ?_ ?_ ?_ hfacebound
  ·
    intro d hd
    have hd_disk : d ∈ W.diskD := (Finset.mem_filter.mp hd).1
    have hlen1 : 1 ≤ W.lenSq d := W.one_le_lenSq d hd_disk
    have hd_pos : 0 < Real.sqrt (W.lenSq d) := Real.sqrt_pos.mpr (by linarith)
    exact wallInclDeg_sign hd_pos
  ·
    intro d hd
    have hd_disk : d ∈ W.diskD := (Finset.mem_filter.mp hd).1
    have hlen1 : 1 ≤ W.lenSq d := W.one_le_lenSq d hd_disk
    have hd1 : 1 ≤ Real.sqrt (W.lenSq d) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlen1
    have ht : W.tail d ∈ G.bdyV := G.htail_bij.mapsTo hd
    have hh : W.head d ∈ G.bdyV := G.hhead_bij.mapsTo hd
    have hdiff : |G.u_height (W.head d) - G.u_height (W.tail d)| ≤ 1 / 2 := by
      rw [abs_le]
      have h1 := G.hu_bounds _ ht
      have h2 := G.hu_bounds _ hh
      constructor <;> linarith
    exact wallInclDeg_abs_le hd1 hdiff
  ·
    exact Eb_ge_wall_height_sum W G.coreV G.bdyV G.hbdy_sub G.u_height G.g_proj
      G.hu_zero G.hu_bounds G.htail_bij G.hhead_bij G.hg_nonneg G.hpyth
  ·
    exact weightedDisk_budget_identity W G.hF_euler G.hF_ge G.hcard_disk G.hB_sum G.hEb_eq
  ·
    intro a
    exact angle_sum_defect_identity W G.coreV P.tri.defect ψ G.hopp_mem
      (fun d hd => G.hbdy_sub (G.hhead_bij.mapsTo hd))
      (fun d hd => G.hbdy_sub (G.htail_bij.mapsTo hd))
      G.hlocal_angle a
  ·
    intro a hwall
    exact wall_drop_of_edge_bound W G.coreV G.u_height G.hu_nonneg
      (fun d hd => G.hbdy_sub (G.htail_bij.mapsTo hd)) G.htail_bij.injOn
      (fun d hd => G.hbdy_sub (G.hhead_bij.mapsTo hd)) G.hhead_bij.injOn
      a hwall
end GeometricDiskData
end ErdosOler.GlueA
end
section
namespace ErdosOler.Close1
open scoped BigOperators
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M3 ErdosOler.M3.PlaneMap ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.GlueB ErdosOler.Close1B
instance (m : ℕ) : DecidableEq (Tri m) :=
  inferInstanceAs (DecidableEq (Fin m × Fin m × Fin m))
noncomputable def triLenSq {n : ℕ} (q : Fin n → P2) {F : Finset (Tri n)}
    (P : PhysicalDisk (Fin n) (FaceDart F)) : P.GluedD → ℝ
  | Sum.inl d => normSq2 (q (dartTail d) - q (dartHead d))
  | Sum.inr p =>
    match P.gluedRev (Sum.inr p) with
    | Sum.inl d => normSq2 (q (dartTail d) - q (dartHead d))
    | Sum.inr _ => 1
noncomputable def triAngle {n : ℕ} (q : Fin n → P2) {F : Finset (Tri n)}
    (P : PhysicalDisk (Fin n) (FaceDart F)) : P.GluedD → ℝ
  | Sum.inl d => angleDeg (q (dartTail d)) (q (dartHead d)) (q (dartOpp d))
  | Sum.inr _ => 60
noncomputable def triBDart {n : ℕ} (q : Fin n → P2) {F : Finset (Tri n)}
    (P : PhysicalDisk (Fin n) (FaceDart F)) : P.GluedD → ℝ
  | Sum.inl d => (4 / Real.sqrt 3) * triAreaPt (q d.1.1.1) (q d.1.1.2.1) (q d.1.1.2.2) / 3
  | Sum.inr _ => 1 / 3
lemma dart_det2_pos {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)} {F : Finset (Tri n)}
    (hV : IsValidTri q B F) (d : FaceDart F) :
    0 < det2 (q (dartHead d) - q (dartTail d)) (q (dartOpp d) - q (dartTail d)) := by
  have hpos := hV.orient d.1.1 d.1.2
  rcases d with ⟨⟨⟨a, b, c⟩, ht⟩, i⟩
  fin_cases i
  · exact hpos
  · simpa [dartTail, dartHead, dartOpp] using (det2_cycle (q a) (q b) (q c)).symm ▸ hpos
  · have h1 : det2 (q a - q c) (q b - q c) = det2 (q b - q a) (q c - q a) := by
      rw [det2_vertex_shift]
    simpa [dartTail, dartHead, dartOpp] using h1.symm ▸ hpos
lemma dart_circumradiusSq_eq {n : ℕ} {q : Fin n → P2} {F : Finset (Tri n)} (d : FaceDart F) :
    circumradiusSq (q (dartTail d)) (q (dartHead d)) (q (dartOpp d)) =
      circumradiusSq (q d.1.1.1) (q d.1.1.2.1) (q d.1.1.2.2) := by
  rcases d with ⟨⟨⟨a, b, c⟩, ht⟩, i⟩
  fin_cases i
  · rfl
  · exact circumradiusSq_cycle (q a) (q b) (q c)
  · exact (circumradiusSq_cycle (q b) (q c) (q a)).trans (circumradiusSq_cycle (q a) (q b) (q c))
lemma dart_triAreaPt_eq {n : ℕ} {q : Fin n → P2} {F : Finset (Tri n)} (d : FaceDart F) :
    triAreaPt (q (dartTail d)) (q (dartHead d)) (q (dartOpp d)) =
      triAreaPt (q d.1.1.1) (q d.1.1.2.1) (q d.1.1.2.2) := by
  rcases d with ⟨⟨⟨a, b, c⟩, ht⟩, i⟩
  fin_cases i
  · rfl
  · dsimp [dartTail, dartHead, dartOpp, triAreaPt]; rw [det2_cycle]
  · dsimp [dartTail, dartHead, dartOpp, triAreaPt]; rw [det2_vertex_shift]
theorem dart_validTri_realization {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)}
    {F : Finset (Tri n)} (hV : IsValidTri q B F)
    (hq_sep : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j))
    (hR : ∀ t ∈ F, circumradiusSq (q t.1) (q t.2.1) (q t.2.2) < 1)
    (d : FaceDart F) :
    ∃ T : ValidTri,
      T.x = normSq2 (q (dartTail d) - q (dartHead d)) ∧
      T.y = normSq2 (q (dartTail (dartFnext F d)) - q (dartHead (dartFnext F d))) ∧
      T.z = normSq2 (q (dartTail (dartFnext F (dartFnext F d))) -
        q (dartHead (dartFnext F (dartFnext F d)))) ∧
      T.α = angleDeg (q (dartTail d)) (q (dartHead d)) (q (dartOpp d)) ∧
      T.β = angleDeg (q (dartTail (dartFnext F d))) (q (dartHead (dartFnext F d)))
        (q (dartOpp (dartFnext F d))) ∧
      T.γ = angleDeg (q (dartTail (dartFnext F (dartFnext F d))))
        (q (dartHead (dartFnext F (dartFnext F d))))
        (q (dartOpp (dartFnext F (dartFnext F d)))) ∧
      (4 / Real.sqrt 3) * triAreaPt (q d.1.1.1) (q d.1.1.2.1) (q d.1.1.2.2) =
        B_heron T.x T.y T.z := by
  set A := q (dartOpp d)
  set Bpt := q (dartTail d)
  set C := q (dartHead d)
  have hpos_d : 0 < det2 (C - Bpt) (A - Bpt) := dart_det2_pos hV d
  have hpos_ABC : 0 < det2 (Bpt - A) (C - A) := by
    have : det2 (Bpt - A) (C - A) = det2 (C - Bpt) (A - Bpt) := by
      rw [det2_vertex_shift]
    linarith
  rcases tri_distinct_of_det2_pos hpos_d with ⟨hth, hho, hto⟩
  have hBC : 1 ≤ normSq2 (Bpt - C) := by
    rw [normSq2_sub_eq_dist_sq]; have := hq_sep _ _ hth; nlinarith
  have hCA : 1 ≤ normSq2 (C - A) := by
    rw [normSq2_sub_eq_dist_sq]; have := hq_sep _ _ hho; nlinarith
  have hAB : 1 ≤ normSq2 (A - Bpt) := by
    rw [normSq2_sub_eq_dist_sq]; have := hq_sep _ _ hto.symm; nlinarith
  have hR_ABC : circumradiusSq A Bpt C < 1 := by
    have hc1 : circumradiusSq Bpt C A = circumradiusSq A Bpt C := circumradiusSq_cycle A Bpt C
    rw [← hc1, dart_circumradiusSq_eq d]
    exact hR d.1.1 d.1.2
  let T := validTriOfCoords A Bpt C hpos_ABC.ne' hBC hCA hAB hR_ABC
  have hf1 : dartTail (dartFnext F d) = dartHead d ∧ dartHead (dartFnext F d) = dartOpp d ∧
      dartOpp (dartFnext F d) = dartTail d := by
    rcases d with ⟨⟨⟨a, b, c⟩, ht⟩, i⟩; fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
  have hf2 : dartTail (dartFnext F (dartFnext F d)) = dartOpp d ∧
      dartHead (dartFnext F (dartFnext F d)) = dartTail d ∧
      dartOpp (dartFnext F (dartFnext F d)) = dartHead d := by
    rcases d with ⟨⟨⟨a, b, c⟩, ht⟩, i⟩; fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨T, rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [T, validTriOfCoords_y, hf1.1, hf1.2.1, C, A]
  · simp only [T, validTriOfCoords_z, hf2.1, hf2.2.1, A, Bpt]
  · simp only [T, validTriOfCoords_β, hf1.1, hf1.2.1, hf1.2.2, C, A, Bpt]
  · simp only [T, validTriOfCoords_γ, hf2.1, hf2.2.1, hf2.2.2, A, Bpt, C]
  · have hB := B_heron_validTriOfCoords hpos_ABC hBC hCA hAB hR_ABC
    have harea : triAreaPt A Bpt C = triAreaPt (q d.1.1.1) (q d.1.1.2.1) (q d.1.1.2.2) := by
      rw [← dart_triAreaPt_eq d]
      dsimp [triAreaPt, A, Bpt, C]
      rw [det2_vertex_shift]
    rw [← harea]
    exact hB.symm
theorem dart_p_bound [M1.Cert] {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)}
    {F : Finset (Tri n)} (hV : IsValidTri q B F)
    (hq_sep : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j))
    (hR : ∀ t ∈ F, circumradiusSq (q t.1) (q t.2.1) (q t.2.2) < 1)
    (d : FaceDart F) :
    |M1.pen (normSq2 (q (dartTail d) - q (dartHead d)))
        (angleDeg (q (dartTail d)) (q (dartHead d)) (q (dartOpp d)))| ≤
      45 * min 1 (max (normSq2 (q (dartTail d) - q (dartHead d)) - 2) 0) := by
  have hpos := dart_det2_pos hV d
  rcases tri_distinct_of_det2_pos hpos with ⟨hth, hho, hto⟩
  have hBC : 1 ≤ normSq2 (q (dartHead d) - q (dartOpp d)) := by
    rw [normSq2_sub_eq_dist_sq]; have := hq_sep _ _ hho; nlinarith
  have hCA : 1 ≤ normSq2 (q (dartOpp d) - q (dartTail d)) := by
    rw [normSq2_sub_eq_dist_sq]; have := hq_sep _ _ hto.symm; nlinarith
  have hAB : 1 ≤ normSq2 (q (dartTail d) - q (dartHead d)) := by
    rw [normSq2_sub_eq_dist_sq]; have := hq_sep _ _ hth; nlinarith
  have hRd : circumradiusSq (q (dartTail d)) (q (dartHead d)) (q (dartOpp d)) < 1 := by
    rw [dart_circumradiusSq_eq d]; exact hR d.1.1 d.1.2
  exact p_bound_of_coords hpos.ne' hBC hCA hAB hRd
theorem dart_p_pair_nonneg [M1.Cert] {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)}
    {F : Finset (Tri n)} (hV : IsValidTri q B F)
    (hq_sep : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j))
    (hR : ∀ t ∈ F, circumradiusSq (q t.1) (q t.2.1) (q t.2.2) < 1)
    (hDel : ∀ {t1 t2 : Tri n}, t1 ∈ F → t2 ∈ F → ∀ {a b : Fin n},
      (a, b) ∈ triEdges t1 → (b, a) ∈ triEdges t2 →
      0 ≤ cosAngle (q a) (q b) (q (oppIdx t1 (a, b))) +
          cosAngle (q b) (q a) (q (oppIdx t2 (b, a))))
    (d : FaceDart F) (hnb : dartEdge d ∉ B) :
    let d' := (triIntRevFun hV ⟨d, hnb⟩).1
    0 ≤ M1.pen (normSq2 (q (dartTail d) - q (dartHead d)))
            (angleDeg (q (dartTail d)) (q (dartHead d)) (q (dartOpp d))) +
        M1.pen (normSq2 (q (dartTail d') - q (dartHead d')))
            (angleDeg (q (dartTail d')) (q (dartHead d')) (q (dartOpp d'))) := by
  intro d'
  have hedge' := triIntRevFun_edge hV ⟨d, hnb⟩
  have ht' : dartTail d' = dartHead d := congrArg Prod.fst hedge'
  have hh' : dartHead d' = dartTail d := congrArg Prod.snd hedge'
  have hnorm_eq : normSq2 (q (dartTail d') - q (dartHead d')) =
      normSq2 (q (dartTail d) - q (dartHead d)) := by
    rw [ht', hh', normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq, dist_comm]
  rw [hnorm_eq, ht', hh']
  have hpos1 := dart_det2_pos hV d
  have hpos2 : 0 < det2 (q (dartTail d) - q (dartHead d)) (q (dartOpp d') - q (dartHead d)) := by
    have := dart_det2_pos hV d'; rwa [ht', hh'] at this
  rcases tri_distinct_of_det2_pos hpos1 with ⟨hth, hho, hto⟩
  rcases tri_distinct_of_det2_pos hpos2 with ⟨_, hto', hho'⟩
  have hBC : 1 ≤ normSq2 (q (dartHead d) - q (dartOpp d)) := by
    rw [normSq2_sub_eq_dist_sq]; have := hq_sep _ _ hho; nlinarith
  have hCA : 1 ≤ normSq2 (q (dartOpp d) - q (dartTail d)) := by
    rw [normSq2_sub_eq_dist_sq]; have := hq_sep _ _ hto.symm; nlinarith
  have hAB : 1 ≤ normSq2 (q (dartTail d) - q (dartHead d)) := by
    rw [normSq2_sub_eq_dist_sq]; have := hq_sep _ _ hth; nlinarith
  have hAD : 1 ≤ normSq2 (q (dartTail d) - q (dartOpp d')) := by
    rw [normSq2_sub_eq_dist_sq]; have := hq_sep _ _ hto'; nlinarith
  have hDB : 1 ≤ normSq2 (q (dartOpp d') - q (dartHead d)) := by
    rw [normSq2_sub_eq_dist_sq]; have := hq_sep _ _ hho'.symm; nlinarith
  have hR1 : circumradiusSq (q (dartTail d)) (q (dartHead d)) (q (dartOpp d)) < 1 := by
    rw [dart_circumradiusSq_eq d]; exact hR d.1.1 d.1.2
  have hR2 : circumradiusSq (q (dartHead d)) (q (dartTail d)) (q (dartOpp d')) < 1 := by
    have := dart_circumradiusSq_eq (q := q) d'
    rw [ht', hh'] at this; rw [this]; exact hR d'.1.1 d'.1.2
  have hopp_eq : ∀ x : FaceDart F, oppIdx x.1.1 (dartEdge x) = dartOpp x := by
    intro x
    have hpos_x := hV.orient x.1.1 x.1.2
    rcases tri_distinct_of_det2_pos hpos_x with ⟨h12, h23, h13⟩
    rcases x with ⟨⟨⟨a, b, c⟩, hx⟩, i⟩
    fin_cases i
    · simp [oppIdx, dartEdge, dartTail, dartHead, dartOpp]
    · simp [oppIdx, dartEdge, dartTail, dartHead, dartOpp, h12.symm]
    · simp [oppIdx, dartEdge, dartTail, dartHead, dartOpp, h13.symm, h23.symm]
  have hcos : 0 ≤ cosAngle (q (dartTail d)) (q (dartHead d)) (q (dartOpp d)) +
      cosAngle (q (dartHead d)) (q (dartTail d)) (q (dartOpp d')) := by
    have h1 := hDel d.1.2 d'.1.2 (dartEdge_mem_triEdges d) (hedge' ▸ dartEdge_mem_triEdges d')
    rw [show oppIdx d.1.1 (dartTail d, dartHead d) = dartOpp d from hopp_eq d] at h1
    rw [show oppIdx d'.1.1 (dartHead d, dartTail d) = dartOpp d' from by
      rw [← hedge']; exact hopp_eq d'] at h1
    exact h1
  exact p_pair_nonneg_of_coords_cos hpos1.ne' hpos2.ne' hBC hCA hAB hAD hDB hR1 hR2 hcos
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
  triPhysicalDisk S.hV S.patchDarts S.patch_fnext
    S.bdySeam S.vMap S.hseam_tail S.hseam_head S.hvMap_ext S.hnonempty_int
structure PlanarDiskRealization (k : ℕ) (ℓ : ℝ) where
  seam : DelaunaySeamData k ℓ
  hvrot : ∀ d₁ d₂ : seam.phys.GluedD, seam.phys.gluedTail d₁ = seam.phys.gluedTail d₂ →
    ∃ m : ℕ, ((seam.phys.gluedFnext.symm.trans seam.phys.gluedRev) ^[m]) d₁ = d₂
  coreV : Finset seam.phys.GluedV
  bdyV : Finset seam.phys.GluedV
  hbdy_sub : bdyV ⊆ coreV
  hreg : ∀ v, v ∉ coreV → (seam.phys.gluedTriangulation hvrot).defect v = 0
  hsum0 : ∑ v ∈ coreV, (seam.phys.gluedTriangulation hvrot).defect v = 0
  hsimple : (seam.phys.gluedTriangulation hvrot).IsSimple
  u_height : seam.phys.GluedV → ℝ
  g_proj : seam.phys.GluedD → ℝ
  hu_zero : ∀ v ∈ coreV, v ∉ bdyV → u_height v = 0
  hu_nonneg : ∀ v, 0 ≤ u_height v
  hu_bounds : ∀ v ∈ bdyV, 0 ≤ u_height v ∧ u_height v < 1 / 2
  A0 : ℝ
  p0 : ℝ
  hE0_lt : (4 / Real.sqrt 3) * A0 + p0 + 2 - 2 * (seam.n : ℝ) < 2
  hF_euler : seam.F.card = 2 * seam.n -
      ((Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD)).filter
        (fun d => seam.phys.gluedRev d ∉
          Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD))).card - 2
  hF_ge : ((Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD)).filter
        (fun d => seam.phys.gluedRev d ∉
          Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD))).card +
      2 ≤ 2 * seam.n
  htail_bij : Set.BijOn seam.phys.gluedTail
      (((Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD)).filter
        (fun d => seam.phys.gluedRev d ∉
          Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD))) :
        Set seam.phys.GluedD) (bdyV : Set seam.phys.GluedV)
  hhead_bij : Set.BijOn (fun d => seam.phys.gluedTail (seam.phys.gluedRev d))
      (((Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD)).filter
        (fun d => seam.phys.gluedRev d ∉
          Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD))) :
        Set seam.phys.GluedD) (bdyV : Set seam.phys.GluedV)
  hopp_mem : ∀ d ∈ Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD),
      seam.phys.gluedTail (seam.phys.gluedFnext (seam.phys.gluedFnext d)) ∈ coreV
  hg_nonneg : ∀ d ∈ ((Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD)).filter
      (fun d => seam.phys.gluedRev d ∉
        Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD))),
      0 ≤ g_proj d
  hpyth : ∀ d ∈ ((Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD)).filter
      (fun d => seam.phys.gluedRev d ∉
        Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD))),
      g_proj d ^ 2 +
        (u_height (seam.phys.gluedTail d) - u_height (seam.phys.gluedTail (seam.phys.gluedRev d))) ^ 2 =
        triLenSq seam.q seam.phys d
  hEb_eq :
      (∑ d ∈ ((Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD)).filter
          (fun d => seam.phys.gluedRev d ∉
            Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD))),
        (2 * g_proj d *
            (u_height (seam.phys.gluedTail d) + u_height (seam.phys.gluedTail (seam.phys.gluedRev d))) /
            Real.sqrt 3 -
          (Real.sqrt (triLenSq seam.q seam.phys d) - g_proj d))) =
      (4 / Real.sqrt 3) *
        (A0 - ∑ t ∈ seam.F, triAreaPt (seam.q t.1) (seam.q t.2.1) (seam.q t.2.2)) -
        ((∑ d ∈ ((Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD)).filter
            (fun d => seam.phys.gluedRev d ∉
              Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD))),
          Real.sqrt (triLenSq seam.q seam.phys d)) - p0)
  hlocal_angle : ∀ v ∈ coreV,
      60 * ((seam.phys.gluedTriangulation hvrot).defect v : ℝ) =
        (∑ d ∈ (Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD)).filter
            (fun d => seam.phys.gluedTail (seam.phys.gluedFnext (seam.phys.gluedFnext d)) = v),
          (60 - triAngle seam.q seam.phys d)) +
        (∑ d ∈ ((Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD)).filter
            (fun d => seam.phys.gluedRev d ∉
              Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD))).filter
            (fun d => seam.phys.gluedTail (seam.phys.gluedRev d) = v),
          wallInclDeg (Real.sqrt (triLenSq seam.q seam.phys d)) (u_height (seam.phys.gluedTail d))
            (u_height (seam.phys.gluedTail (seam.phys.gluedRev d)))) -
        (∑ d ∈ ((Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD)).filter
            (fun d => seam.phys.gluedRev d ∉
              Finset.univ.image (Sum.inl : FaceDart seam.F → seam.phys.GluedD))).filter
            (fun d => seam.phys.gluedTail d = v),
          wallInclDeg (Real.sqrt (triLenSq seam.q seam.phys d)) (u_height (seam.phys.gluedTail d))
            (u_height (seam.phys.gluedTail (seam.phys.gluedRev d))))
noncomputable def close1_build_geometricDiskData [ErdosOler.M1.Cert] {k : ℕ} {ℓ : ℝ}
    (R : PlanarDiskRealization k ℓ) :
    Σ' (G : GeometricDiskData (Fin R.seam.n) (FaceDart R.seam.F))
       (hp_pair : ∀ d : FaceDart R.seam.F, ¬ G.phys.isBdy d →
         0 ≤ M1.pen (G.lenSq (Sum.inl d)) (G.angle (Sum.inl d)) +
             M1.pen (G.lenSq (G.phys.gluedRev (Sum.inl d)))
               (G.angle (G.phys.gluedRev (Sum.inl d))))
       (hp_bound : ∀ d : FaceDart R.seam.F,
         |M1.pen (G.lenSq (Sum.inl d)) (G.angle (Sum.inl d))| ≤
           45 * min 1 (max (G.lenSq (Sum.inl d) - 2) 0))
       (_htri : ∀ d ∈ (G.toWeightedDisk (fun d => M1.pen (G.lenSq d) (G.angle d)) hp_pair hp_bound).diskD,
         ∃ T : ValidTri,
           T.x = G.lenSq d ∧ T.y = G.lenSq (G.phys.gluedFnext d) ∧
           T.z = G.lenSq (G.phys.gluedFnext (G.phys.gluedFnext d)) ∧
           T.α = G.angle d ∧ T.β = G.angle (G.phys.gluedFnext d) ∧
           T.γ = G.angle (G.phys.gluedFnext (G.phys.gluedFnext d)) ∧
           G.B_dart d + G.B_dart (G.phys.gluedFnext d) +
             G.B_dart (G.phys.gluedFnext (G.phys.gluedFnext d)) = B_heron T.x T.y T.z),
       WeightBudget (toPlaneMap G.toPlaneTriangulation) := by
  let S := R.seam
  let P := S.phys
  have hlen_rev : ∀ d : P.GluedD, triLenSq S.q P (P.gluedRev d) = triLenSq S.q P d := by
    intro d
    cases d with
    | inl a =>
      have hinvol : P.gluedRev (P.gluedRev (Sum.inl a)) = Sum.inl a :=
        show P.gluedRevFun (P.gluedRevFun (Sum.inl a)) = Sum.inl a from P.gluedRevFun_invol _
      cases hrev : P.gluedRev (Sum.inl a) with
      | inl b =>
        have hnb : ¬ P.isBdy a := by
          intro hb
          have h1 : P.gluedRevFun (Sum.inl a) = Sum.inl b := hrev
          dsimp only [PhysicalDisk.gluedRevFun] at h1
          rw [dif_pos hb] at h1
          exact Sum.inr_ne_inl h1
        have hb_eq : b = (triIntRevFun S.hV ⟨a, hnb⟩).1 := by
          have h1 : P.gluedRevFun (Sum.inl a) = Sum.inl b := hrev
          dsimp only [PhysicalDisk.gluedRevFun] at h1
          rw [dif_neg hnb] at h1
          exact (Sum.inl.inj h1).symm
        rw [hb_eq]
        dsimp only [triLenSq]
        have he := triIntRevFun_edge S.hV ⟨a, hnb⟩
        have ht : dartTail (triIntRevFun S.hV ⟨a, hnb⟩).1 = dartHead a := congrArg Prod.fst he
        have hh : dartHead (triIntRevFun S.hV ⟨a, hnb⟩).1 = dartTail a := congrArg Prod.snd he
        rw [ht, hh, normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq, dist_comm]
      | inr p =>
        rw [hrev] at hinvol
        simp only [triLenSq, hinvol]
    | inr p =>
      have hinvol : P.gluedRev (P.gluedRev (Sum.inr p)) = Sum.inr p :=
        show P.gluedRevFun (P.gluedRevFun (Sum.inr p)) = Sum.inr p from P.gluedRevFun_invol _
      cases hrev : P.gluedRev (Sum.inr p) with
      | inl a =>
        simp only [triLenSq, hrev]
      | inr q =>
        rw [hrev] at hinvol
        simp only [triLenSq, hrev, hinvol]
  have hone_le : ∀ d : FaceDart S.F, 1 ≤ triLenSq S.q P (Sum.inl d) := by
    intro d
    dsimp only [triLenSq]
    rw [normSq2_sub_eq_dist_sq]
    have h1 := S.hq_sep _ _ (dartTail_ne_head S.hV d)
    nlinarith
  have hcard_disk : (Finset.univ.image (Sum.inl : FaceDart S.F → P.GluedD)).card = 3 * S.F.card := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
  have hB_sum : ∑ d ∈ Finset.univ.image (Sum.inl : FaceDart S.F → P.GluedD), triBDart S.q P d =
      (4 / Real.sqrt 3) * ∑ t ∈ S.F, triAreaPt (S.q t.1) (S.q t.2.1) (S.q t.2.2) := by
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
    simp only [triBDart]
    rw [Fintype.sum_prod_type]
    have hfin3 : ∀ x : { t : Tri S.n // t ∈ S.F },
        ∑ _ : Fin 3, (4 / Real.sqrt 3) * triAreaPt (S.q x.1.1) (S.q x.1.2.1) (S.q x.1.2.2) / 3 =
        (4 / Real.sqrt 3) * triAreaPt (S.q x.1.1) (S.q x.1.2.1) (S.q x.1.2.2) := by
      intro x; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    simp_rw [hfin3]
    rw [Finset.sum_coe_sort S.F (fun t => (4 / Real.sqrt 3) * triAreaPt (S.q t.1) (S.q t.2.1) (S.q t.2.2)),
      ← Finset.mul_sum]
  let G : GeometricDiskData (Fin S.n) (FaceDart S.F) :=
    { phys := P
      hvrot := R.hvrot
      coreV := R.coreV
      bdyV := R.bdyV
      hbdy_sub := R.hbdy_sub
      hreg := R.hreg
      hsum0 := R.hsum0
      hsimple := R.hsimple
      lenSq := triLenSq S.q P
      angle := triAngle S.q P
      B_dart := triBDart S.q P
      u_height := R.u_height
      g_proj := R.g_proj
      hlenSq_rev := hlen_rev
      hone_le := hone_le
      hu_zero := R.hu_zero
      hu_nonneg := R.hu_nonneg
      hu_bounds := R.hu_bounds
      A0 := R.A0
      p0 := R.p0
      areaDisk := ∑ t ∈ S.F, triAreaPt (S.q t.1) (S.q t.2.1) (S.q t.2.2)
      n_sites := S.n
      F_faces := S.F.card
      hE0_lt := R.hE0_lt
      hF_euler := R.hF_euler
      hF_ge := R.hF_ge
      hcard_disk := hcard_disk
      hB_sum := hB_sum
      htail_bij := R.htail_bij
      hhead_bij := R.hhead_bij
      hopp_mem := R.hopp_mem
      hg_nonneg := R.hg_nonneg
      hpyth := R.hpyth
      hEb_eq := R.hEb_eq
      hlocal_angle := R.hlocal_angle }
  have hp_pair : ∀ d : FaceDart S.F, ¬ G.phys.isBdy d →
      0 ≤ M1.pen (G.lenSq (Sum.inl d)) (G.angle (Sum.inl d)) +
          M1.pen (G.lenSq (G.phys.gluedRev (Sum.inl d)))
            (G.angle (G.phys.gluedRev (Sum.inl d))) := by
    intro d hnb
    have hrev_eq : G.phys.gluedRev (Sum.inl d) = Sum.inl (triIntRevFun S.hV ⟨d, hnb⟩).1 := by
      change P.gluedRevFun (Sum.inl d) = _
      dsimp only [PhysicalDisk.gluedRevFun]
      rw [dif_neg hnb]; rfl
    rw [hrev_eq]
    exact dart_p_pair_nonneg S.hV S.hq_sep S.hR S.hDel d hnb
  have hp_bound : ∀ d : FaceDart S.F,
      |M1.pen (G.lenSq (Sum.inl d)) (G.angle (Sum.inl d))| ≤
        45 * min 1 (max (G.lenSq (Sum.inl d) - 2) 0) := by
    intro d
    exact dart_p_bound S.hV S.hq_sep S.hR d
  have htri : ∀ d ∈ (G.toWeightedDisk (fun d => M1.pen (G.lenSq d) (G.angle d)) hp_pair hp_bound).diskD,
      ∃ T : ValidTri,
        T.x = G.lenSq d ∧ T.y = G.lenSq (G.phys.gluedFnext d) ∧
        T.z = G.lenSq (G.phys.gluedFnext (G.phys.gluedFnext d)) ∧
        T.α = G.angle d ∧ T.β = G.angle (G.phys.gluedFnext d) ∧
        T.γ = G.angle (G.phys.gluedFnext (G.phys.gluedFnext d)) ∧
        G.B_dart d + G.B_dart (G.phys.gluedFnext d) +
          G.B_dart (G.phys.gluedFnext (G.phys.gluedFnext d)) = B_heron T.x T.y T.z := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨a, _, rfl⟩
    obtain ⟨T, hx, hy, hz, hα, hβ, hγ, hB⟩ := dart_validTri_realization S.hV S.hq_sep S.hR a
    refine ⟨T, hx, hy, hz, hα, hβ, hγ, ?_⟩
    change (4 / Real.sqrt 3) * triAreaPt (S.q a.1.1.1) (S.q a.1.1.2.1) (S.q a.1.1.2.2) / 3 +
        (4 / Real.sqrt 3) * triAreaPt (S.q (dartFnext S.F a).1.1.1)
          (S.q (dartFnext S.F a).1.1.2.1) (S.q (dartFnext S.F a).1.1.2.2) / 3 +
        (4 / Real.sqrt 3) * triAreaPt (S.q (dartFnext S.F (dartFnext S.F a)).1.1.1)
          (S.q (dartFnext S.F (dartFnext S.F a)).1.1.2.1)
          (S.q (dartFnext S.F (dartFnext S.F a)).1.1.2.2) / 3 = B_heron T.x T.y T.z
    have h1 : (dartFnext S.F a).1 = a.1 := rfl
    have h2 : (dartFnext S.F (dartFnext S.F a)).1 = a.1 := rfl
    rw [h1, h2]
    linarith
  exact ⟨G, hp_pair, hp_bound, htri,
    G.glueA_weightBudget (fun d => M1.pen (G.lenSq d) (G.angle d)) hp_pair hp_bound
      (weightedDisk_hfacebound_of_validTri _ htri (fun _ _ => rfl))⟩
end ErdosOler.Close1
end

/-! ## From planar faces to a disk -/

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
theorem validTri_area_eq_shoelace {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F : Finset (Tri m)} (hV : IsValidTri q B F) (O : P2) :
    ∑ t ∈ F, triAreaPt (q t.1) (q t.2.1) (q t.2.2) =
      (1 / 2 : ℝ) * ∑ e ∈ B, crossO O (q e.1) (q e.2) := by
  simp only [triAreaPt, ← Finset.mul_sum]
  rw [valid_shoelace_sum hV O]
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
open ErdosOler.GlueA ErdosOler.GlueB ErdosOler.Close1 ErdosOler.Close1B
theorem glued_noLoops_of_validTri {n : ℕ} {q : Fin n → P2} {B : Finset (Fin n × Fin n)}
    {F : Finset (Tri n)} (hV : IsValidTri q B F)
    (patchDarts : Finset (Eisenstein × ZMod 6))
    (patch_fnext : ∀ p ∈ patchDarts, stdFnext p ∈ patchDarts)
    (bdySeam : { e : Fin n × Fin n // e ∈ B } ≃
      { p : Eisenstein × ZMod 6 // p ∈ patchDarts ∧ stdRev p ∉ patchDarts })
    (vMap : Fin n → Option Eisenstein)
    (hseam_tail : ∀ e : { e : Fin n × Fin n // e ∈ B }, vMap e.1.1 = some (bdySeam e).1.1)
    (hseam_head : ∀ e : { e : Fin n × Fin n // e ∈ B },
      vMap e.1.2 = some (stdRev (bdySeam e).1).1)
    (hvMap_ext : ∀ v : Fin n, ∀ z : Eisenstein, vMap v = some z →
      ∃ dir : ZMod 6, (z, dir) ∉ patchDarts)
    (hnonempty_int : ∀ v : Fin n, vMap v = none → ∃ d : FaceDart F, dartTail d = v)
    (hvMap_inj : ∀ u v : Fin n, ∀ z : Eisenstein, vMap u = some z → vMap v = some z → u = v)
    (hvrot : ∀ d₁ d₂ : (triPhysicalDisk hV patchDarts patch_fnext
        bdySeam vMap hseam_tail hseam_head hvMap_ext hnonempty_int).GluedD,
      (triPhysicalDisk hV patchDarts patch_fnext
        bdySeam vMap hseam_tail hseam_head hvMap_ext hnonempty_int).gluedTail d₁ =
      (triPhysicalDisk hV patchDarts patch_fnext
        bdySeam vMap hseam_tail hseam_head hvMap_ext hnonempty_int).gluedTail d₂ →
        ∃ m : ℕ, (((triPhysicalDisk hV patchDarts patch_fnext
          bdySeam vMap hseam_tail hseam_head hvMap_ext hnonempty_int).gluedFnext.symm.trans
          (triPhysicalDisk hV patchDarts patch_fnext
            bdySeam vMap hseam_tail hseam_head hvMap_ext hnonempty_int).gluedRev) ^[m]) d₁ = d₂) :
    ((triPhysicalDisk hV patchDarts patch_fnext
      bdySeam vMap hseam_tail hseam_head hvMap_ext hnonempty_int).gluedTriangulation hvrot).NoLoops := by
  let P := triPhysicalDisk hV patchDarts patch_fnext
    bdySeam vMap hseam_tail hseam_head hvMap_ext hnonempty_int
  intro d heq
  have hfnext : P.gluedTail (P.gluedFnext d) = P.gluedTail (P.gluedRev d) := P.gluedTail_fnext d
  change P.gluedTail d = P.gluedTail (P.gluedRev d) at heq
  rw [← hfnext] at heq
  cases d with
  | inl a =>
    change P.embedV (dartTail a) = P.embedV (dartTail (dartFnext F a)) at heq
    rw [dartTail_fnext] at heq
    have hne : dartTail a ≠ dartHead a := dartTail_ne_head hV a
    dsimp only [PhysicalDisk.embedV] at heq
    split at heq <;> split at heq
    · exact hne (congrArg Subtype.val (Sum.inl.inj heq))
    · exact Sum.inl_ne_inr heq
    · exact Sum.inr_ne_inl heq
    · rename_i z1 h1 z2 h2
      have hz : z1 = z2 := congrArg Subtype.val (Sum.inr.inj heq)
      exact hne (hvMap_inj _ _ z1 h1 (hz ▸ h2))
  | inr p =>
    have hz : p.1.1 = (stdFnext p.1).1 := congrArg Subtype.val (Sum.inr.inj heq)
    dsimp only [stdFnext] at hz
    have hrot0 : Eisenstein.rot p.1.2 = 0 := by
      have := congrArg (fun x => x - p.1.1) hz
      simpa using this.symm
    have hnsq := Eisenstein.normSq_rot p.1.2
    rw [hrot0, Eisenstein.normSq_zero] at hnsq
    norm_num at hnsq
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
  bdySeam := S.bdySeam
  vMap := S.vMap
  hseam_tail := S.hseam_tail
  hseam_head := S.hseam_head
  hvMap_ext := S.hvMap_ext
  hnonempty_int := S.hnonempty_int
noncomputable abbrev SaturatedDelaunaySeam.physical {k : ℕ} {ℓ : ℝ}
    (sat : SaturatedDelaunaySeam k ℓ) := sat.toDelaunaySeamData.phys

structure EmbeddedDiskTopology (k : ℕ) (ℓ : ℝ) where
  sat : SaturatedDelaunaySeam k ℓ
  hvrot : ∀ d₁ d₂ : sat.physical.GluedD,
    sat.physical.gluedTail d₁ = sat.physical.gluedTail d₂ →
    ∃ m : ℕ, ((sat.physical.gluedFnext.symm.trans
      sat.physical.gluedRev) ^[m]) d₁ = d₂
  coreV : Finset sat.physical.GluedV
  bdyV : Finset sat.physical.GluedV
  hbdy_sub : bdyV ⊆ coreV
  hcore_covers_phys : ∀ u : Fin sat.n, ∀ z : sat.physical.ExtLatV,
    sat.vMap u = some z.1 → Sum.inr z ∈ coreV
  hcore_covers_int : ∀ v : { v : Fin sat.n // sat.vMap v = none }, Sum.inl v ∈ coreV
  hcore_covers_patch : ∀ z : sat.physical.ExtLatV,
    (∃ dir : ZMod 6, (z.1, dir) ∈ sat.patchDarts) → Sum.inr z ∈ coreV
  hsum0 : ∑ v ∈ coreV, (sat.physical.gluedTriangulation hvrot).defect v = 0
  hnoPar : (sat.physical.gluedTriangulation hvrot).NoParallelEdges
  u_height : sat.physical.GluedV → ℝ
  g_proj : sat.physical.GluedD → ℝ
  hu_zero : ∀ v ∈ coreV, v ∉ bdyV → u_height v = 0
  hu_nonneg : ∀ v, 0 ≤ u_height v
  hu_bounds : ∀ v ∈ bdyV, 0 ≤ u_height v ∧ u_height v < 1 / 2
  A0 : ℝ
  p0 : ℝ
  hE0_lt : (4 / Real.sqrt 3) * A0 + p0 + 2 - 2 * (sat.n : ℝ) < 2
  hF_euler : sat.F.card = 2 * sat.n -
      ((Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD)).filter
        (fun d => sat.physical.gluedRev d ∉
          Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD))).card - 2
  hF_ge : ((Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD)).filter
        (fun d => sat.physical.gluedRev d ∉
          Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD))).card +
      2 ≤ 2 * sat.n
  htail_bij : Set.BijOn sat.physical.gluedTail
      (((Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD)).filter
        (fun d => sat.physical.gluedRev d ∉
          Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD))) :
        Set sat.physical.GluedD) (bdyV : Set sat.physical.GluedV)
  hhead_bij : Set.BijOn (fun d => sat.physical.gluedTail (sat.physical.gluedRev d))
      (((Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD)).filter
        (fun d => sat.physical.gluedRev d ∉
          Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD))) :
        Set sat.physical.GluedD) (bdyV : Set sat.physical.GluedV)
  hopp_mem : ∀ d ∈ Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD),
      sat.physical.gluedTail
        (sat.physical.gluedFnext (sat.physical.gluedFnext d)) ∈ coreV
  hg_nonneg : ∀ d ∈ ((Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD)).filter
      (fun d => sat.physical.gluedRev d ∉
        Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD))),
      0 ≤ g_proj d
  hpyth : ∀ d ∈ ((Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD)).filter
      (fun d => sat.physical.gluedRev d ∉
        Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD))),
      g_proj d ^ 2 +
        (u_height (sat.physical.gluedTail d) -
          u_height (sat.physical.gluedTail (sat.physical.gluedRev d))) ^ 2 =
        triLenSq sat.q sat.physical d
  hEb_eq :
      (∑ d ∈ ((Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD)).filter
          (fun d => sat.physical.gluedRev d ∉
            Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD))),
        (2 * g_proj d *
            (u_height (sat.physical.gluedTail d) +
              u_height (sat.physical.gluedTail (sat.physical.gluedRev d))) /
            Real.sqrt 3 -
          (Real.sqrt (triLenSq sat.q sat.physical d) - g_proj d))) =
      (4 / Real.sqrt 3) *
        (A0 - ∑ t ∈ sat.F, triAreaPt (sat.q t.1) (sat.q t.2.1) (sat.q t.2.2)) -
        ((∑ d ∈ ((Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD)).filter
            (fun d => sat.physical.gluedRev d ∉
              Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD))),
          Real.sqrt (triLenSq sat.q sat.physical d)) - p0)
  hlocal_angle : ∀ v ∈ coreV,
      60 * ((sat.physical.gluedTriangulation hvrot).defect v : ℝ) =
        (∑ d ∈ (Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD)).filter
            (fun d => sat.physical.gluedTail
              (sat.physical.gluedFnext (sat.physical.gluedFnext d)) = v),
          (60 - triAngle sat.q sat.physical d)) +
        (∑ d ∈ ((Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD)).filter
            (fun d => sat.physical.gluedRev d ∉
              Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD))).filter
            (fun d => sat.physical.gluedTail (sat.physical.gluedRev d) = v),
          wallInclDeg (Real.sqrt (triLenSq sat.q sat.physical d))
            (u_height (sat.physical.gluedTail d))
            (u_height (sat.physical.gluedTail (sat.physical.gluedRev d)))) -
        (∑ d ∈ ((Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD)).filter
            (fun d => sat.physical.gluedRev d ∉
              Finset.univ.image (Sum.inl : FaceDart sat.toDelaunaySeamData.F → sat.physical.GluedD))).filter
            (fun d => sat.physical.gluedTail d = v),
          wallInclDeg (Real.sqrt (triLenSq sat.q sat.physical d))
            (u_height (sat.physical.gluedTail d))
            (u_height (sat.physical.gluedTail (sat.physical.gluedRev d))))
noncomputable def f1_build_planarDiskRealization {k : ℕ} {ℓ : ℝ}
    (E : EmbeddedDiskTopology k ℓ) : PlanarDiskRealization k ℓ where
  seam := E.sat.toDelaunaySeamData
  hvrot := E.hvrot
  coreV := E.coreV
  bdyV := E.bdyV
  hbdy_sub := E.hbdy_sub
  hreg := by
    intro v hv_not
    cases v with
    | inl vi => exact absurd (E.hcore_covers_int vi) hv_not
    | inr z =>
      exact (glued_deg_six_outside_patch _ E.hvrot z
        (fun u hu => hv_not (E.hcore_covers_phys u z hu))
        (fun dir hdir => hv_not (E.hcore_covers_patch z ⟨dir, hdir⟩))).2
  hsum0 := E.hsum0
  hsimple := ⟨glued_noLoops_of_validTri E.sat.hV E.sat.patchDarts E.sat.patch_fnext
    E.sat.bdySeam E.sat.vMap E.sat.hseam_tail
    E.sat.hseam_head E.sat.hvMap_ext E.sat.hnonempty_int E.sat.hvMap_inj E.hvrot, E.hnoPar⟩
  u_height := E.u_height
  g_proj := E.g_proj
  hu_zero := E.hu_zero
  hu_nonneg := E.hu_nonneg
  hu_bounds := E.hu_bounds
  A0 := E.A0
  p0 := E.p0
  hE0_lt := E.hE0_lt
  hF_euler := E.hF_euler
  hF_ge := E.hF_ge
  htail_bij := E.htail_bij
  hhead_bij := E.hhead_bij
  hopp_mem := E.hopp_mem
  hg_nonneg := E.hg_nonneg
  hpyth := E.hpyth
  hEb_eq := E.hEb_eq
  hlocal_angle := E.hlocal_angle
end ErdosOler.Foundations.F1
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
end Glued
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct ErdosOler.M1
open ErdosOler.Integration ErdosOler.GlueD ErdosOler.Close2 ErdosOler.Close3
open ErdosOler.GlueA ErdosOler.GlueB ErdosOler.Close1 ErdosOler.Foundations.F1
namespace VacancyPatch
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
end VacancyPatch
/-- Only the geometric data and its weight budget are needed for the edge count.
Connectivity and wall-sector witnesses do not enter this argument. -/
structure ReducedDisk (V_phys D_phys : Type) [DecidableEq V_phys] [DecidableEq D_phys]
    [Fintype V_phys] [Fintype D_phys] where
  G : GeometricDiskData V_phys D_phys
  B : PlaneMap.WeightBudget (toPlaneMap G.toPlaneTriangulation)
namespace ReducedDisk
variable {V_phys D_phys : Type} [DecidableEq V_phys] [DecidableEq D_phys]
  [Fintype V_phys] [Fintype D_phys]
noncomputable def excess (S : ReducedDisk V_phys D_phys) : ℤ :=
  S.G.toPlaneTriangulation.ext.posExcess
end ReducedDisk
end ErdosOler.Structure
end
section

/-! ## The finite tiling -/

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
  p_tail_inj : Function.Injective fun i => (p i).1
  p_mem : ∀ i, p i ∈ patchDarts ∧ stdRev (p i) ∉ patchDarts
  p_surj : ∀ x ∈ patchDarts, stdRev x ∉ patchDarts → ∃ i, p i = x
  p_next : ∀ i, (p (i + 1)).1 = (p i).1 + Eisenstein.rot (p i).2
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
namespace ErdosOler.Disk
open scoped BigOperators
open Filter Topology
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Close1B ErdosOler.Foundations.F1
lemma continuous_det2_sub (u a : P2) : Continuous fun p : P2 => det2 u (p - a) := by
  unfold det2
  simp only [p2_sub_zero, p2_sub_one]
  fun_prop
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
namespace Walls
variable {m : ℕ} [NeZero m] (W : Walls m)
end Walls
namespace Walls
variable {m : ℕ} [NeZero m] (W : Walls m)
end Walls
namespace Walls
variable {m : ℕ} [NeZero m] (W : Walls m)
variable {B : Finset (Fin W.n × Fin W.n)} {F : Finset (Tri W.n)}
end Walls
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
lemma radius_eq_of_common_point {A B C A' B' C' O O' p : P2} {ρ ρ' : ℝ}
    (h : openTriPt A B C p) (h' : openTriPt A' B' C' p)
    (hs : 0 < det2 (B - A) (C - A)) (hs' : 0 < det2 (B' - A') (C' - A'))
    (hA : normSq2 (A - O) = ρ) (hB : normSq2 (B - O) = ρ) (hC : normSq2 (C - O) = ρ)
    (hA' : normSq2 (A' - O') = ρ') (hB' : normSq2 (B' - O') = ρ')
    (hC' : normSq2 (C' - O') = ρ')
    (eA : ρ' ≤ normSq2 (A - O')) (eB : ρ' ≤ normSq2 (B - O')) (eC : ρ' ≤ normSq2 (C - O'))
    (eA' : ρ ≤ normSq2 (A' - O)) (eB' : ρ ≤ normSq2 (B' - O)) (eC' : ρ ≤ normSq2 (C' - O)) :
    circumradiusSq A B C = ρ' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  set α := det2 (C - B) (p - B) with hα
  set β := det2 (A - C) (p - C) with hβ
  set γ := det2 (B - A) (p - A) with hγ
  set α' := det2 (C' - B') (p - B') with hα'
  set β' := det2 (A' - C') (p - C') with hβ'
  set γ' := det2 (B' - A') (p - A') with hγ'
  set g : ℝ := normSq2 (p - O') - normSq2 (p - O) + ρ - ρ' with hg
  have k1 : α * (normSq2 (A - O') - ρ') + β * (normSq2 (B - O') - ρ') +
      γ * (normSq2 (C - O') - ρ') = det2 (B - A) (C - A) * g := by
    rw [← hA] at hg
    have zB : normSq2 (B - O) = normSq2 (A - O) := hB.trans hA.symm
    have zC : normSq2 (C - O) = normSq2 (A - O) := hC.trans hA.symm
    rw [hg]
    simp only [hα, hβ, hγ, normSq2, det2, p2_sub_zero, p2_sub_one] at zB zC ⊢
    linear_combination
      ((A 0 - C 0) * (p 1 - C 1) - (A 1 - C 1) * (p 0 - C 0)) * zB +
      ((B 0 - A 0) * (p 1 - A 1) - (B 1 - A 1) * (p 0 - A 0)) * zC
  have k2 : α' * (normSq2 (A' - O) - ρ) + β' * (normSq2 (B' - O) - ρ) +
      γ' * (normSq2 (C' - O) - ρ) = det2 (B' - A') (C' - A') * (-g) := by
    rw [← hA'] at hg
    have zB : normSq2 (B' - O') = normSq2 (A' - O') := hB'.trans hA'.symm
    have zC : normSq2 (C' - O') = normSq2 (A' - O') := hC'.trans hA'.symm
    rw [hg]
    simp only [hα', hβ', hγ', normSq2, det2, p2_sub_zero, p2_sub_one] at zB zC ⊢
    linear_combination
      ((A' 0 - C' 0) * (p 1 - C' 1) - (A' 1 - C' 1) * (p 0 - C' 0)) * zB +
      ((B' 0 - A' 0) * (p 1 - A' 1) - (B' 1 - A' 1) * (p 0 - A' 0)) * zC
  have a1 := mul_nonneg h2.le (sub_nonneg.mpr eA)
  have a2 := mul_nonneg h3.le (sub_nonneg.mpr eB)
  have a3 := mul_nonneg h1.le (sub_nonneg.mpr eC)
  have b1 := mul_nonneg h2'.le (sub_nonneg.mpr eA')
  have b2 := mul_nonneg h3'.le (sub_nonneg.mpr eB')
  have b3 := mul_nonneg h1'.le (sub_nonneg.mpr eC')
  have g1 : 0 ≤ g := nonneg_of_mul_nonneg_right (by linarith) hs
  have g2 : 0 ≤ -g := nonneg_of_mul_nonneg_right (by linarith) hs'
  have g0 : g = 0 := by linarith
  rw [g0, mul_zero] at k1
  have z : ∀ x y : ℝ, 0 < x → x * y = 0 → y = 0 := fun x y hx hxy =>
    (mul_eq_zero.mp hxy).resolve_left hx.ne'
  have c1 := z _ _ h2 (show α * (normSq2 (A - O') - ρ') = 0 by linarith)
  have c2 := z _ _ h3 (show β * (normSq2 (B - O') - ρ') = 0 by linarith)
  have c3 := z _ _ h1 (show γ * (normSq2 (C - O') - ρ') = 0 by linarith)
  exact (circ_eq hs.ne' (sub_eq_zero.mp c1) (sub_eq_zero.mp c2) (sub_eq_zero.mp c3)).2
lemma eventually_det_parabola {u c : P2} (hu : u ≠ 0) :
    ∀ᶠ σ in nhdsWithin (0 : ℝ) {0}ᶜ, det2 u (c + !₂[σ, σ ^ 2]) ≠ 0 := by
  have he : ∀ σ : ℝ, det2 u (c + !₂[σ, σ ^ 2]) = det2 u c + σ * (u 0 * σ - u 1) := by
    intro σ
    simp only [det2, p2_add_zero, p2_add_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  simp only [he]
  have hlim : ∀ f : ℝ → ℝ, Continuous f → f 0 ≠ 0 →
      ∀ᶠ σ in nhdsWithin (0 : ℝ) {0}ᶜ, f σ ≠ 0 :=
    fun f hf h => nhdsWithin_le_nhds (hf.continuousAt.eventually_ne h)
  by_cases h0 : det2 u c = 0
  swap
  · exact hlim (fun σ => det2 u c + σ * (u 0 * σ - u 1)) (by fun_prop) (by simpa using h0)
  have h2 : ∀ᶠ σ in nhdsWithin (0 : ℝ) {0}ᶜ, u 0 * σ - u 1 ≠ 0 := by
    by_cases h1 : u 1 = 0
    · have h3 : u 0 ≠ 0 := fun h3 => hu (p2_ext h3 h1)
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      rw [h1, sub_zero]
      exact mul_ne_zero h3 hσ
    · exact hlim (fun σ => u 0 * σ - u 1) (by fun_prop) (by simpa using h1)
  filter_upwards [h2, self_mem_nhdsWithin] with σ h hσ
  rw [h0, zero_add]
  exact mul_ne_zero hσ h
lemma exists_generic_point {ι : Type*} (S : Finset ι) (a b : ι → P2) (hab : ∀ i ∈ S, a i ≠ b i)
    {A B C : P2} (hs : 0 < det2 (B - A) (C - A)) :
    ∃ p, openTriPt A B C p ∧ ∀ i ∈ S, det2 (b i - a i) (p - a i) ≠ 0 := by
  set G : P2 := (1 / 3 : ℝ) • (A + B + C) with hG
  have hGo : openTriPt A B C G := by
    unfold openTriPt
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [hG, det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
        smul_eq_mul] at hs ⊢
      linarith
  set y : ℝ → P2 := fun σ => G + !₂[σ, σ ^ 2] with hy
  have hc : Continuous y := by
    have : Continuous fun σ : ℝ => (!₂[σ, σ ^ 2] : P2) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    exact continuous_const.add this
  have h0 : y 0 = G := by
    have : (!₂[(0 : ℝ), 0 ^ 2] : P2) = 0 := p2_ext (by simp) (by simp)
    simp only [hy, this, add_zero]
  have hlim : Filter.Tendsto y (nhdsWithin 0 {0}ᶜ) (nhds G) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [h0] using hc.tendsto 0
  have h1 : ∀ᶠ σ in nhdsWithin (0 : ℝ) {0}ᶜ, openTriPt A B C (y σ) := by
    have hpos : ∀ u a : P2, 0 < det2 u (G - a) →
        ∀ᶠ σ in nhdsWithin (0 : ℝ) {0}ᶜ, 0 < det2 u (y σ - a) := fun u a h =>
      hlim.eventually (((continuous_det2_sub u a).tendsto G).eventually_const_lt h)
    exact (hpos _ _ hGo.1).and ((hpos _ _ hGo.2.1).and (hpos _ _ hGo.2.2))
  have h2 : ∀ᶠ σ in nhdsWithin (0 : ℝ) {0}ᶜ, ∀ i ∈ S, det2 (b i - a i) (y σ - a i) ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hu : b i - a i ≠ 0 := sub_ne_zero.mpr (hab i hi).symm
    refine (eventually_det_parabola (c := G - a i) hu).mono fun σ h => ?_
    have : y σ - a i = G - a i + !₂[σ, σ ^ 2] := by simp only [hy]; abel
    rwa [this]
  obtain ⟨σ, s1, s2⟩ := (h1.and h2).exists
  exact ⟨y σ, s1, s2⟩
lemma radius_lt_one {n : ℕ} {q : Fin n → P2} (hq : Function.Injective q)
    {B : Finset (Fin n × Fin n)} {F F' : Finset (Tri n)}
    (hV : IsValidTri q B F) (hV' : IsValidTri q B F')
    (hF : ∀ t ∈ F, ∃ (O : P2) (ρ : ℝ), ρ < 1 ∧ normSq2 (q t.1 - O) = ρ ∧
      normSq2 (q t.2.1 - O) = ρ ∧ normSq2 (q t.2.2 - O) = ρ ∧ ∀ x, ρ ≤ normSq2 (q x - O))
    (he' : ∀ t ∈ F', EmptyDisk q t) :
    ∀ t ∈ F', circumradiusSq (q t.1) (q t.2.1) (q t.2.2) < 1 := by
  classical
  intro t' ht'
  have hs' := hV'.orient t' ht'
  obtain ⟨p, hp', hpF⟩ := exists_generic_point (F.biUnion triEdges) (fun e => q e.1)
    (fun e => q e.2) (fun e he => by
      obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he
      obtain ⟨h12, h23, h13⟩ := tri_distinct_of_det2_pos (hV.orient t ht)
      refine hq.ne ?_
      simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at het
      rcases het with rfl | rfl | rfl
      exacts [h12, h23, h13.symm]) hs'
  have hoffF : ∀ t ∈ F, ∀ e ∈ triEdges t, ¬ onSeg (q e.1) (q e.2) p := by
    rintro t ht e he ⟨s, _, _, hps⟩
    refine hpF e (Finset.mem_biUnion.mpr ⟨t, ht, he⟩) ?_
    rw [hps]
    simp only [det2, p2_sub_zero, p2_sub_one, p2_add_zero, p2_add_one, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hoffF' : ∀ t ∈ F', ∀ e ∈ triEdges t, ¬ onSeg (q e.1) (q e.2) p := fun t _ e he =>
    open_off_edges hq hV' he' ht' ‹t ∈ F'› he hp'
  have c1 := (validTri_tiles_interior hV hoffF).1
  have c2 := (validTri_tiles_interior hV' hoffF').1
  have hpos : 0 < (F'.filter (fun t => openTriPt (q t.1) (q t.2.1) (q t.2.2) p)).card :=
    Finset.card_pos.mpr ⟨t', Finset.mem_filter.mpr ⟨ht', hp'⟩⟩
  have hpos' : 0 < (F.filter (fun t => openTriPt (q t.1) (q t.2.1) (q t.2.2) p)).card := by
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos'
  obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
  obtain ⟨O, ρ, hρ, hA, hB, hC, hE⟩ := hF t ht
  obtain ⟨k1, k2, k3⟩ := circumcenter_dist_sq hs'.ne'
  have e' := he' t' ht'
  have h := radius_eq_of_common_point hp' hp hs' (hV.orient t ht) k1 k2 k3 hA hB hC
    (hE _) (hE _) (hE _) (e' _) (e' _) (e' _)
  rw [h]
  exact hρ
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
  hR := W.hR T.F T.hV T.hempty T.hDel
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
  bdySeam := W.bdySeam
  vMap := W.vMap
  hseam_tail := W.vMap_link_tail
  hseam_head := W.vMap_link_head
  hvMap_ext v z h := by
    obtain ⟨i, -, rfl⟩ := W.vMap_eq_some h
    exact W.exists_ext_at i
  hvMap_inj := W.vMap_inj
  hnonempty_int v _ := T.hused v
noncomputable abbrev sPhys {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ) :=
  (seamOf W T k ℓ).toDelaunaySeamData.phys
section LinkDart
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W)
noncomputable def linkDart (i : ZMod m) : FaceDart T.F :=
  Classical.choose (exists_unique_bdy_dart T.hV (W.link_mem i))
lemma dartEdge_linkDart (i : ZMod m) : dartEdge (linkDart W T i) = (W.c i, W.c (i + 1)) :=
  (Classical.choose_spec (exists_unique_bdy_dart T.hV (W.link_mem i))).1
lemma dartTail_linkDart (i : ZMod m) : dartTail (linkDart W T i) = W.c i :=
  congrArg Prod.fst (dartEdge_linkDart W T i)
lemma dartHead_linkDart (i : ZMod m) : dartHead (linkDart W T i) = W.c (i + 1) :=
  congrArg Prod.snd (dartEdge_linkDart W T i)
lemma eq_linkDart {d : FaceDart T.F} {i : ZMod m} (h : dartEdge d = (W.c i, W.c (i + 1))) :
    d = linkDart W T i :=
  dartEdge_injective T.hV (h.trans (dartEdge_linkDart W T i).symm)
lemma linkDart_injective : Function.Injective (linkDart W T) := by
  intro i j h
  have := congrArg dartTail h
  rw [dartTail_linkDart, dartTail_linkDart] at this
  exact W.c_inj this
lemma dartEdge_mem_B_iff (d : FaceDart T.F) : dartEdge d ∈ W.B ↔ ∃ i, linkDart W T i = d := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact ⟨i, (eq_linkDart W T hi.symm).symm⟩
  · rintro ⟨i, rfl⟩
    rw [dartEdge_linkDart]
    exact W.link_mem i
lemma exists_twin {d : FaceDart T.F} (h : dartEdge d ∉ W.B) :
    ∃ d' : FaceDart T.F, dartEdge d' = (dartEdge d).swap := by
  obtain ⟨d', hd', -⟩ := exists_unique_int_twin T.hV d h
  exact ⟨d', hd'.1⟩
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
    (sPhys W T k ℓ).gluedRev (Sum.inl d) = Sum.inl d' := by
  have hd : dartEdge d ∉ W.B := notMem_B_of_twin W T h
  change (sPhys W T k ℓ).gluedRevFun (Sum.inl d) = _
  unfold PhysicalDisk.gluedRevFun
  dsimp only
  rw [dif_neg (show ¬ (sPhys W T k ℓ).isBdy d from hd)]
  exact congrArg Sum.inl (dartEdge_injective T.hV
    ((triIntRevFun_edge T.hV ⟨d, hd⟩).trans h.symm))
lemma gluedRev_linkDart (i : ZMod m) :
    (sPhys W T k ℓ).gluedRev (Sum.inl (linkDart W T i)) = Sum.inr (W.extLink i) := by
  have hb : dartEdge (linkDart W T i) ∈ W.B := (dartEdge_mem_B_iff W T _).mpr ⟨i, rfl⟩
  change (sPhys W T k ℓ).gluedRevFun (Sum.inl (linkDart W T i)) = _
  unfold PhysicalDisk.gluedRevFun
  dsimp only
  rw [dif_pos (show (sPhys W T k ℓ).isBdy (linkDart W T i) from hb)]
  have he : (sPhys W T k ℓ).seamEquiv ⟨linkDart W T i, hb⟩ = W.linkEquivP i := by
    change W.bdySeam ⟨dartEdge (linkDart W T i), hb⟩ = _
    have : (⟨dartEdge (linkDart W T i), hb⟩ : { e // e ∈ W.B }) =
        ⟨(W.c i, W.c (i + 1)), W.link_mem i⟩ := Subtype.ext (dartEdge_linkDart W T i)
    rw [this, W.bdySeam_link]
    rfl
  exact congrArg Sum.inr (Subtype.ext (by
    change stdRev ((sPhys W T k ℓ).seamEquiv ⟨linkDart W T i, hb⟩).1 = stdRev (W.p i)
    rw [he]
    rfl))
lemma gluedRev_extLink (i : ZMod m) :
    (sPhys W T k ℓ).gluedRev (Sum.inr (W.extLink i)) = Sum.inl (linkDart W T i) := by
  exact (congrArg (sPhys W T k ℓ).gluedRev (gluedRev_linkDart W T k ℓ i)).symm.trans
    ((sPhys W T k ℓ).gluedRevFun_invol (Sum.inl (linkDart W T i)))
lemma gluedRev_inr_ext (x : { x : Eisenstein × ZMod 6 // x ∉ W.patchDarts })
    (h : stdRev x.1 ∉ W.patchDarts) :
    (sPhys W T k ℓ).gluedRev (Sum.inr x) = Sum.inr ⟨stdRev x.1, h⟩ := by
  change (sPhys W T k ℓ).gluedRevFun (Sum.inr x) = _
  unfold PhysicalDisk.gluedRevFun
  dsimp only
  rw [dif_neg (show stdRev x.1 ∉ (sPhys W T k ℓ).patchDarts from h)]
lemma stdFnext_notMem (x : { x : Eisenstein × ZMod 6 // x ∉ W.patchDarts }) :
    stdFnext x.1 ∉ W.patchDarts := by
  intro h
  have h3 := W.patch_fnext _ (W.patch_fnext _ h)
  rw [show stdFnext (stdFnext (stdFnext x.1)) = x.1 from stdLattice.fnext_cube x.1] at h3
  exact x.2 h3
def bdyVtx (i : ZMod m) : (sPhys W T k ℓ).GluedV := Sum.inr ⟨(W.p i).1, W.exists_ext_at i⟩
lemma bdyVtx_injective : Function.Injective (bdyVtx W T k ℓ) := by
  intro i j h
  exact W.p_tail_inj (congrArg Subtype.val (Sum.inr.inj h))
lemma embedV_int (v : Fin W.n) (h : (sPhys W T k ℓ).vMap v = none) : (sPhys W T k ℓ).embedV v = Sum.inl ⟨v, h⟩ := by
  unfold PhysicalDisk.embedV
  split
  · rfl
  · rename_i z hz
    have hz' : W.vMap v = some z := hz
    exact absurd (hz'.symm.trans h) (Option.some_ne_none z)
lemma embedV_c (i : ZMod m) : (sPhys W T k ℓ).embedV (W.c i) = bdyVtx W T k ℓ i := by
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
lemma gluedTail_inl_int (d : FaceDart T.F) (h : (sPhys W T k ℓ).vMap (dartTail d) = none) :
    (sPhys W T k ℓ).gluedTail (Sum.inl d) = Sum.inl ⟨dartTail d, h⟩ :=
  embedV_int W T k ℓ _ h
lemma gluedTail_inl_c (d : FaceDart T.F) (i : ZMod m) (h : dartTail d = W.c i) :
    (sPhys W T k ℓ).gluedTail (Sum.inl d) = bdyVtx W T k ℓ i := by
  exact (congrArg (sPhys W T k ℓ).embedV h).trans (embedV_c W T k ℓ i)
lemma gluedTail_linkDart (i : ZMod m) :
    (sPhys W T k ℓ).gluedTail (Sum.inl (linkDart W T i)) = bdyVtx W T k ℓ i :=
  gluedTail_inl_c W T k ℓ _ i (dartTail_linkDart W T i)
lemma gluedTail_extLink (i : ZMod m) :
    (sPhys W T k ℓ).gluedTail (Sum.inr (W.extLink i)) = bdyVtx W T k ℓ (i + 1) :=
  congrArg Sum.inr (Subtype.ext (W.extLink_tail i))
lemma gluedHead_linkDart (i : ZMod m) :
    (sPhys W T k ℓ).gluedTail ((sPhys W T k ℓ).gluedRev (Sum.inl (linkDart W T i))) = bdyVtx W T k ℓ (i + 1) := by
  exact (congrArg (sPhys W T k ℓ).gluedTail (gluedRev_linkDart W T k ℓ i)).trans
    (gluedTail_extLink W T k ℓ i)
lemma gluedRev_notMem_iff (d : FaceDart T.F) :
    (sPhys W T k ℓ).gluedRev (Sum.inl d) ∉
        Finset.univ.image (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD) ↔
      ∃ i, linkDart W T i = d := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨d', hd'⟩ := exists_twin W T (mt (dartEdge_mem_B_iff W T d).mp hn)
    rw [gluedRev_inl_of_twin W T k ℓ hd'] at h
    exact h (Finset.mem_image.mpr ⟨d', Finset.mem_univ _, rfl⟩)
  · rintro ⟨i, rfl⟩ h
    rw [gluedRev_linkDart] at h
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp h
    exact Sum.inl_ne_inr hd
lemma bdyDarts_eq :
    ((Finset.univ.image
          (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD)).filter
        (fun d => (sPhys W T k ℓ).gluedRev d ∉ Finset.univ.image
          (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD))) =
      Finset.univ.image (fun i : ZMod m => (Sum.inl (linkDart W T i) : (sPhys W T k ℓ).GluedD)) := by
  ext x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hr⟩
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, rfl⟩ := (gluedRev_notMem_iff W T k ℓ d).mp hr
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨Finset.mem_image.mpr ⟨linkDart W T i, Finset.mem_univ _, rfl⟩,
      (gluedRev_notMem_iff W T k ℓ _).mpr ⟨i, rfl⟩⟩
lemma sum_bdyDarts {M : Type*} [AddCommMonoid M] (f : (sPhys W T k ℓ).GluedD → M) :
    ∑ d ∈ (Finset.univ.image
          (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD)).filter
        (fun d => (sPhys W T k ℓ).gluedRev d ∉ Finset.univ.image
          (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD)), f d =
      ∑ i : ZMod m, f (Sum.inl (linkDart W T i)) := by
  rw [bdyDarts_eq]
  exact Finset.sum_image fun i _ j _ h => linkDart_injective W T (Sum.inl.inj h)
lemma card_bdyDarts :
    ((Finset.univ.image
          (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD)).filter
        (fun d => (sPhys W T k ℓ).gluedRev d ∉ Finset.univ.image
          (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD))).card = m := by
  rw [Finset.card_eq_sum_ones, sum_bdyDarts, ← Finset.card_eq_sum_ones, Finset.card_univ,
    ZMod.card]
noncomputable def bdyVOf : Finset (sPhys W T k ℓ).GluedV := Finset.univ.image (bdyVtx W T k ℓ)
open Classical in
noncomputable def coreVOf : Finset (sPhys W T k ℓ).GluedV :=
  Finset.univ.image (Sum.inl : { v : Fin (seamOf W T k ℓ).toDelaunaySeamData.n //
      (sPhys W T k ℓ).vMap v = none } → (sPhys W T k ℓ).GluedV) ∪
    ((W.patchDarts.image Prod.fst).subtype
      (fun z => ∃ dir : ZMod 6, (z, dir) ∉ (sPhys W T k ℓ).patchDarts)).image
      (Sum.inr : (sPhys W T k ℓ).ExtLatV → (sPhys W T k ℓ).GluedV)
lemma inl_mem_coreV (v : { v : Fin (seamOf W T k ℓ).toDelaunaySeamData.n // (sPhys W T k ℓ).vMap v = none }) :
    (Sum.inl v : (sPhys W T k ℓ).GluedV) ∈ coreVOf W T k ℓ := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
lemma inr_mem_coreV_iff (z : (sPhys W T k ℓ).ExtLatV) :
    (Sum.inr z : (sPhys W T k ℓ).GluedV) ∈ coreVOf W T k ℓ ↔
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
lemma embedV_mem_coreV (v : Fin W.n) : (sPhys W T k ℓ).embedV v ∈ coreVOf W T k ℓ := by
  by_cases h : ∃ i, W.c i = v
  · obtain ⟨i, rfl⟩ := h
    rw [embedV_c]
    exact bdyVtx_mem_coreV W T k ℓ i
  · rw [embedV_int W T k ℓ v ((W.vMap_eq_none_iff v).mpr (not_exists.mp h))]
    exact inl_mem_coreV W T k ℓ _
lemma hbdy_sub_of : bdyVOf W T k ℓ ⊆ coreVOf W T k ℓ := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact bdyVtx_mem_coreV W T k ℓ i
lemma hcore_covers_phys_of : ∀ u : Fin (seamOf W T k ℓ).n, ∀ z : (sPhys W T k ℓ).ExtLatV,
    (seamOf W T k ℓ).vMap u = some z.1 → Sum.inr z ∈ coreVOf W T k ℓ := by
  intro u z h
  obtain ⟨i, -, hi⟩ := W.vMap_eq_some h
  exact (inr_mem_coreV_iff W T k ℓ z).mpr ⟨(W.p i).2, hi ▸ W.p_mem_patch i⟩
lemma hcore_covers_int_of : ∀ v : { v : Fin (seamOf W T k ℓ).n //
    (seamOf W T k ℓ).vMap v = none }, Sum.inl v ∈ coreVOf W T k ℓ :=
  fun v => inl_mem_coreV W T k ℓ v
lemma hcore_covers_patch_of : ∀ z : (sPhys W T k ℓ).ExtLatV,
    (∃ dir : ZMod 6, (z.1, dir) ∈ (seamOf W T k ℓ).patchDarts) →
      Sum.inr z ∈ coreVOf W T k ℓ :=
  fun z h => (inr_mem_coreV_iff W T k ℓ z).mpr h
lemma hopp_mem_of : ∀ d ∈ Finset.univ.image
      (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD),
    (sPhys W T k ℓ).gluedTail ((sPhys W T k ℓ).gluedFnext ((sPhys W T k ℓ).gluedFnext d)) ∈ coreVOf W T k ℓ := by
  intro x hx
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
  exact embedV_mem_coreV W T k ℓ (dartTail (F := T.F) (dartFnext T.F (dartFnext T.F d)))
lemma hF_euler_of : (seamOf W T k ℓ).F.card = 2 * (seamOf W T k ℓ).n -
    ((Finset.univ.image
          (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD)).filter
        (fun d => (sPhys W T k ℓ).gluedRev d ∉ Finset.univ.image
          (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD))).card - 2 := by
  rw [card_bdyDarts]
  change T.F.card = 2 * W.n - m - 2
  have := T.hcard
  omega
lemma hF_ge_of : ((Finset.univ.image
          (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD)).filter
        (fun d => (sPhys W T k ℓ).gluedRev d ∉ Finset.univ.image
          (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD))).card +
      2 ≤ 2 * (seamOf W T k ℓ).n := by
  rw [card_bdyDarts]
  change m + 2 ≤ 2 * W.n
  have := T.hcard
  omega
lemma bijOn_bdy (f : (sPhys W T k ℓ).GluedD → (sPhys W T k ℓ).GluedV) (σ : ZMod m ≃ ZMod m)
    (hf : ∀ i, f (Sum.inl (linkDart W T i)) = bdyVtx W T k ℓ (σ i)) :
    Set.BijOn f
      (((Finset.univ.image
            (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD)).filter
          (fun d => (sPhys W T k ℓ).gluedRev d ∉ Finset.univ.image
            (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD))) :
        Set (sPhys W T k ℓ).GluedD) (bdyVOf W T k ℓ : Set (sPhys W T k ℓ).GluedV) := by
  rw [bdyDarts_eq]
  unfold bdyVOf
  rw [Finset.coe_image, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.image_univ]
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨i, rfl⟩
    exact ⟨σ i, (hf i).symm⟩
  · rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ h
    rw [hf, hf] at h
    rw [σ.injective (bdyVtx_injective W T k ℓ h)]
  · rintro v ⟨j, rfl⟩
    refine ⟨_, ⟨σ.symm j, rfl⟩, ?_⟩
    rw [hf, σ.apply_symm_apply]
lemma htail_bij_of : Set.BijOn (sPhys W T k ℓ).gluedTail
    (((Finset.univ.image
          (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD)).filter
        (fun d => (sPhys W T k ℓ).gluedRev d ∉ Finset.univ.image
          (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD))) :
      Set (sPhys W T k ℓ).GluedD) (bdyVOf W T k ℓ : Set (sPhys W T k ℓ).GluedV) :=
  bijOn_bdy W T k ℓ _ (Equiv.refl _) (gluedTail_linkDart W T k ℓ)
lemma hhead_bij_of : Set.BijOn (fun d => (sPhys W T k ℓ).gluedTail ((sPhys W T k ℓ).gluedRev d))
    (((Finset.univ.image
          (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD)).filter
        (fun d => (sPhys W T k ℓ).gluedRev d ∉ Finset.univ.image
          (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F → (sPhys W T k ℓ).GluedD))) :
      Set (sPhys W T k ℓ).GluedD) (bdyVOf W T k ℓ : Set (sPhys W T k ℓ).GluedV) :=
  bijOn_bdy W T k ℓ _ (Equiv.addRight 1) (gluedHead_linkDart W T k ℓ)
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
def Rot : Prop := ∀ d₁ d₂ : (sPhys W T k ℓ).GluedD, (sPhys W T k ℓ).gluedTail d₁ = (sPhys W T k ℓ).gluedTail d₂ →
  ∃ r : ℕ, (((sPhys W T k ℓ).gluedFnext.symm.trans (sPhys W T k ℓ).gluedRev)^[r]) d₁ = d₂
noncomputable abbrev gt (h : Rot W T k ℓ) : DartTriangulation (sPhys W T k ℓ).GluedV (sPhys W T k ℓ).GluedD :=
  (sPhys W T k ℓ).gluedTriangulation h
noncomputable def heightOf (v : (sPhys W T k ℓ).GluedV) : ℝ :=
  open Classical in if h : ∃ i, bdyVtx W T k ℓ i = v then W.u h.choose else 0
noncomputable def projOf (d : (sPhys W T k ℓ).GluedD) : ℝ :=
  open Classical in if h : ∃ i, Sum.inl (linkDart W T i) = d then
    dot2 (W.e h.choose) (W.q (W.c (h.choose + 1)) - W.q (W.c h.choose)) else 0
lemma heightOf_bdy (i : ZMod m) : heightOf W T k ℓ (bdyVtx W T k ℓ i) = W.u i := by
  have h : ∃ j, bdyVtx W T k ℓ j = bdyVtx W T k ℓ i := ⟨i, rfl⟩
  unfold heightOf
  rw [dif_pos h, bdyVtx_injective W T k ℓ h.choose_spec]
lemma projOf_link (i : ZMod m) : projOf W T k ℓ (Sum.inl (linkDart W T i)) =
    dot2 (W.e i) (W.q (W.c (i + 1)) - W.q (W.c i)) := by
  have h : ∃ j, (Sum.inl (linkDart W T j) : (sPhys W T k ℓ).GluedD) = Sum.inl (linkDart W T i) := ⟨i, rfl⟩
  have h1 : h.choose = i := linkDart_injective W T (Sum.inl.inj h.choose_spec)
  exact (dif_pos h).trans
    (congrArg (fun j => dot2 (W.e j) (W.q (W.c (j + 1)) - W.q (W.c j))) h1)
lemma heightOf_nonneg (v : (sPhys W T k ℓ).GluedV) : 0 ≤ heightOf W T k ℓ v := by
  unfold heightOf
  split_ifs with h
  · exact W.u_nonneg _
  · exact le_rfl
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
def GluedSimple : Prop := ∀ (m : ℕ) [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
  (h : Rot W T k ℓ), (gt W T k ℓ h).NoParallelEdges
def DefectSum : Prop := ∀ (m : ℕ) [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
  (h : Rot W T k ℓ), ∑ v ∈ coreVOf W T k ℓ, (gt W T k ℓ h).defect v = 0
def WallAngle : Prop := ∀ (m : ℕ) [NeZero m] (W : Walls m) (T : Tiling W) (i : ZMod m),
  ∑ d : FaceDart T.F with dartTail d = W.c (i + 1), tailAngle W.q d =
    180 - 60 * (W.turn i : ℝ) +
      wallInclDeg (dist (W.q (W.c i)) (W.q (W.c (i + 1)))) (W.u i) (W.u (i + 1)) -
      wallInclDeg (dist (W.q (W.c (i + 1))) (W.q (W.c (i + 1 + 1)))) (W.u (i + 1))
        (W.u (i + 1 + 1))
def LocalAngle : Prop := ∀ (m : ℕ) [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
  (h : Rot W T k ℓ), ∀ v ∈ coreVOf W T k ℓ,
  60 * ((gt W T k ℓ h).defect v : ℝ) =
    (∑ d ∈ (Finset.univ.image (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F →
          (seamOf W T k ℓ).toDelaunaySeamData.phys.GluedD)).filter
        (fun d => (gt W T k ℓ h).tail ((gt W T k ℓ h).fnext ((gt W T k ℓ h).fnext d)) = v),
      (60 - triAngle W.q (seamOf W T k ℓ).toDelaunaySeamData.phys d)) +
    (∑ i : ZMod m with bdyVtx W T k ℓ (i + 1) = v,
      wallInclDeg (dist (W.q (W.c i)) (W.q (W.c (i + 1)))) (W.u i) (W.u (i + 1))) -
    ∑ i : ZMod m with bdyVtx W T k ℓ i = v,
      wallInclDeg (dist (W.q (W.c i)) (W.q (W.c (i + 1)))) (W.u i) (W.u (i + 1))
def LinkLengths : Prop := ∀ (m : ℕ) [NeZero m] (W : Walls m) (T : Tiling W),
  (∀ i, dot2 (W.e i) (W.q (W.c (i + 1)) - W.q (W.c i)) ^ 2 + (W.u i - W.u (i + 1)) ^ 2 =
    dist (W.q (W.c i)) (W.q (W.c (i + 1))) ^ 2) ∧
  ∑ i, (2 * dot2 (W.e i) (W.q (W.c (i + 1)) - W.q (W.c i)) * (W.u i + W.u (i + 1)) /
      Real.sqrt 3 - (dist (W.q (W.c i)) (W.q (W.c (i + 1))) -
        dot2 (W.e i) (W.q (W.c (i + 1)) - W.q (W.c i)))) =
    (4 / Real.sqrt 3) * (W.A0 - ∑ t ∈ T.F, triAreaPt (W.q t.1) (W.q t.2.1) (W.q t.2.2)) -
      ((∑ i, dist (W.q (W.c i)) (W.q (W.c (i + 1)))) - W.p0)
lemma sqrt_lenSq (m : ℕ) [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ) (i : ZMod m) :
    triLenSq (seamOf W T k ℓ).q (seamOf W T k ℓ).toDelaunaySeamData.phys
      (Sum.inl (linkDart W T i)) = dist (W.q (W.c i)) (W.q (W.c (i + 1))) ^ 2 := by
  rw [← normSq2_sub_eq_dist_sq]
  change normSq2 (W.q (dartTail (linkDart W T i)) - W.q (dartHead (linkDart W T i))) = _
  rw [dartTail_linkDart, dartHead_linkDart]
lemma sqrt_link (m : ℕ) [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ) (i : ZMod m) :
    Real.sqrt (triLenSq (seamOf W T k ℓ).q (seamOf W T k ℓ).toDelaunaySeamData.phys
      (Sum.inl (linkDart W T i))) = dist (W.q (W.c i)) (W.q (W.c (i + 1))) :=
  (congrArg Real.sqrt (sqrt_lenSq m W T k ℓ i)).trans (Real.sqrt_sq dist_nonneg)
noncomputable def diskOf (m : ℕ) [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
    (h : Rot W T k ℓ) (hS : GluedSimple) (hD : DefectSum) (hA : LocalAngle) (hL : LinkLengths) :
    EmbeddedDiskTopology k ℓ where
  sat := seamOf W T k ℓ
  hvrot := h
  coreV := coreVOf W T k ℓ
  bdyV := bdyVOf W T k ℓ
  hbdy_sub := hbdy_sub_of W T k ℓ
  hcore_covers_phys := hcore_covers_phys_of W T k ℓ
  hcore_covers_int := hcore_covers_int_of W T k ℓ
  hcore_covers_patch := hcore_covers_patch_of W T k ℓ
  hsum0 := hD m W T k ℓ h
  hnoPar := hS m W T k ℓ h
  u_height := heightOf W T k ℓ
  g_proj := projOf W T k ℓ
  hu_zero := fun v _ hv => dif_neg fun ⟨i, hi⟩ =>
    hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  hu_nonneg := heightOf_nonneg W T k ℓ
  hu_bounds := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rw [heightOf_bdy]
    exact ⟨W.u_nonneg i, W.u_lt i⟩
  A0 := W.A0
  p0 := W.p0
  hE0_lt := W.hE0_lt
  hF_euler := hF_euler_of W T k ℓ
  hF_ge := hF_ge_of W T k ℓ
  htail_bij := htail_bij_of W T k ℓ
  hhead_bij := hhead_bij_of W T k ℓ
  hopp_mem := hopp_mem_of W T k ℓ
  hg_nonneg := by
    intro d hd
    rw [bdyDarts_eq] at hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact (projOf_link W T k ℓ i).symm ▸ (W.link_pos i).le
  hpyth := by
    intro d hd
    rw [bdyDarts_eq] at hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    rw [projOf_link, gluedTail_linkDart, gluedHead_linkDart, heightOf_bdy, heightOf_bdy]
    exact ((hL m W T).1 i).trans (sqrt_lenSq m W T k ℓ i).symm
  hEb_eq := by
    have key := (hL m W T).2
    refine (sum_bdyDarts W T k ℓ _).trans (Eq.trans ?_ (key.trans ?_))
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [projOf_link, gluedTail_linkDart, gluedHead_linkDart, heightOf_bdy, heightOf_bdy]
      exact congrArg (fun x => _ - (x - _)) (sqrt_link m W T k ℓ i)
    · refine congrArg₂ _ rfl (congrArg₂ _ (Eq.symm ((sum_bdyDarts W T k ℓ _).trans ?_)) rfl)
      exact Finset.sum_congr rfl fun i _ => sqrt_link m W T k ℓ i
  hlocal_angle := by
    intro v hv
    refine (hA m W T k ℓ h v hv).trans ?_
    refine congrArg₂ _ (congrArg₂ _ rfl ?_) ?_
    · rw [Finset.sum_filter, Finset.sum_filter]
      refine Eq.symm ((sum_bdyDarts W T k ℓ _).trans (Finset.sum_congr rfl fun i _ => ?_))
      rw [gluedTail_linkDart, gluedHead_linkDart, heightOf_bdy, heightOf_bdy]
      exact if_congr Iff.rfl
        (congrArg (fun x => wallInclDeg x _ _) (sqrt_link m W T k ℓ i)) rfl
    · rw [Finset.sum_filter, Finset.sum_filter]
      refine Eq.symm ((sum_bdyDarts W T k ℓ _).trans (Finset.sum_congr rfl fun i _ => ?_))
      rw [gluedTail_linkDart, gluedHead_linkDart, heightOf_bdy, heightOf_bdy]
      exact if_congr Iff.rfl
        (congrArg (fun x => wallInclDeg x _ _) (sqrt_link m W T k ℓ i)) rfl
end ErdosOler.Disk
end

/-! ## Rotation and degree counts -/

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
    ((sPhys W T k ℓ).gluedFnext.symm.trans (sPhys W T k ℓ).gluedRev) (Sum.inl d) = Sum.inl e :=
  gluedRev_inl_of_twin W T k ℓ h
lemma vr_walk {g : ℕ → FaceDart T.F} {r : ℕ}
    (hg : ∀ j < r, dartEdge (g (j + 1)) = (dartEdge ((dartFnext T.F).symm (g j))).swap) :
    ∀ j ≤ r, (((sPhys W T k ℓ).gluedFnext.symm.trans (sPhys W T k ℓ).gluedRev))^[j] (Sum.inl (g 0)) = Sum.inl (g j) := by
  intro j
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact vr_step W T k ℓ (hg j hj)
lemma vr_ext {z : Eisenstein} {d : ZMod 6} (h : (z, d) ∉ W.patchDarts)
    (h' : (z, d + 1) ∉ W.patchDarts) :
    ((sPhys W T k ℓ).gluedFnext.symm.trans (sPhys W T k ℓ).gluedRev) (Sum.inr ⟨(z, d), h⟩) = Sum.inr ⟨(z, d + 1), h'⟩ := by
  have h1 : stdFnext.symm (z, d) ∉ W.patchDarts := fun hm => h (by
    have := W.patch_fnext _ hm
    rwa [Equiv.apply_symm_apply] at this)
  have h2 : stdRev (stdFnext.symm (z, d)) ∉ W.patchDarts := by rwa [rot_stdRev_symm]
  refine (gluedRev_inr_ext W T k ℓ ⟨_, h1⟩ h2).trans ?_
  exact congrArg Sum.inr (Subtype.ext (rot_stdRev_symm z d))
def sectorDart (i : ZMod m) (j : ℕ) (hj : j < 3 + W.turn i) : (sPhys W T k ℓ).GluedD :=
  Sum.inr ⟨((W.p (i + 1)).1, extDir W i j), extDir_notMem W i j hj⟩
lemma gluedRev_linkDart_sector (i : ZMod m) :
    (sPhys W T k ℓ).gluedRev (Sum.inl (linkDart W T i)) = sectorDart W T k ℓ i 0 (by omega) :=
  (gluedRev_linkDart W T k ℓ i).trans (congrArg Sum.inr (Subtype.ext (stdRev_p_eq W i)))
lemma vr_sector (i : ZMod m) (j : ℕ) (hj : j < 3 + W.turn i) :
    (((sPhys W T k ℓ).gluedFnext.symm.trans (sPhys W T k ℓ).gluedRev))^[j] (sectorDart W T k ℓ i 0 (by omega)) = sectorDart W T k ℓ i j hj := by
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
    (((sPhys W T k ℓ).gluedFnext.symm.trans (sPhys W T k ℓ).gluedRev))^[3 + W.turn i] (sectorDart W T k ℓ i 0 (by omega)) =
      Sum.inl (linkDart W T (i + 1)) := by
  have hj : 2 + W.turn i < 3 + W.turn i := by omega
  refine (congrArg (fun n => (((sPhys W T k ℓ).gluedFnext.symm.trans (sPhys W T k ℓ).gluedRev))^[n] (sectorDart W T k ℓ i 0 (by omega)))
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
  exact congrArg (sPhys W T k ℓ).gluedRev (congrArg Sum.inr (Subtype.ext h1))
lemma gluedTail_inl_eq_bdy (d : FaceDart T.F) (i : ZMod m) :
    (sPhys W T k ℓ).gluedTail (Sum.inl d) = bdyVtx W T k ℓ i ↔ dartTail d = W.c i := by
  refine ⟨fun h => ?_, gluedTail_inl_c W T k ℓ d i⟩
  by_cases hc : ∃ x, W.c x = dartTail d
  · obtain ⟨x, hx⟩ := hc
    rw [bdyVtx_injective W T k ℓ ((gluedTail_inl_c W T k ℓ d x hx.symm).symm.trans h)] at hx
    exact hx.symm
  · have hn := (W.vMap_eq_none_iff _).mpr (not_exists.mp hc)
    exact (Sum.inl_ne_inr ((gluedTail_inl_int W T k ℓ d hn).symm.trans h)).elim
lemma exists_sector (i : ZMod m) (x : { x : Eisenstein × ZMod 6 // x ∉ W.patchDarts })
    (h : (sPhys W T k ℓ).gluedTail (Sum.inr x) = bdyVtx W T k ℓ (i + 1)) :
    ∃ j, ∃ hj : j < 3 + W.turn i, sectorDart W T k ℓ i j hj = Sum.inr x := by
  have h1 : x.1.1 = (W.p (i + 1)).1 := congrArg Subtype.val (Sum.inr.inj h)
  have h2 : ((W.p (i + 1)).1, x.1.2) = x.1 := Prod.ext h1.symm rfl
  obtain ⟨j, hj, hd⟩ := exists_extDir W i (h2.symm ▸ x.2)
  refine ⟨j, hj, congrArg Sum.inr (Subtype.ext ?_)⟩
  change ((W.p (i + 1)).1, extDir W i j) = x.1
  rw [hd]
  exact h2
lemma rot_bdy (i : ZMod m) (d₁ d₂ : (sPhys W T k ℓ).GluedD)
    (h₁ : (sPhys W T k ℓ).gluedTail d₁ = bdyVtx W T k ℓ (i + 1))
    (h₂ : (sPhys W T k ℓ).gluedTail d₂ = bdyVtx W T k ℓ (i + 1)) : ∃ r, (((sPhys W T k ℓ).gluedFnext.symm.trans (sPhys W T k ℓ).gluedRev))^[r] d₁ = d₂ := by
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
  have hlast : (((sPhys W T k ℓ).gluedFnext.symm.trans (sPhys W T k ℓ).gluedRev))^[r + 1] (Sum.inl (g 0)) = sectorDart W T k ℓ i 0 (by omega) := by
    rw [Function.iterate_succ_apply', vr_walk W T k ℓ hg r le_rfl]
    exact (congrArg (fun x => (sPhys W T k ℓ).gluedRev (Sum.inl x)) hr).trans
      (gluedRev_linkDart_sector W T k ℓ i)
  have hper : (((sPhys W T k ℓ).gluedFnext.symm.trans (sPhys W T k ℓ).gluedRev))^[(3 + W.turn i) + (r + 1)] (Sum.inl (g 0)) = Sum.inl (g 0) := by
    rw [Function.iterate_add_apply, hlast, vr_sector_last, h0]
  have key : ∀ d : (sPhys W T k ℓ).GluedD, (sPhys W T k ℓ).gluedTail d = bdyVtx W T k ℓ (i + 1) →
      ∃ a, (((sPhys W T k ℓ).gluedFnext.symm.trans (sPhys W T k ℓ).gluedRev))^[a] (Sum.inl (g 0)) = d := by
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
    (hd' : dartTail d' = v) : ∃ r, (((sPhys W T k ℓ).gluedFnext.symm.trans (sPhys W T k ℓ).gluedRev))^[r] (Sum.inl d) = Sum.inl d' := by
  have hB : ∀ e ∈ W.B, e.1 ≠ v ∧ e.2 ≠ v := by
    intro e he
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
    exact ⟨hv x, hv (x + 1)⟩
  obtain ⟨r, g, hg0, hgr, hg⟩ := (interiorFan W.n W.q W.B T.F T.hV v hB).1 d d' hd hd'
  refine ⟨r, ?_⟩
  rw [← hg0, ← hgr]
  exact vr_walk W T k ℓ hg r le_rfl
lemma dart_ext (z : (sPhys W T k ℓ).ExtLatV) (hz : ∀ x, (W.p x).1 ≠ z.1) (d : (sPhys W T k ℓ).GluedD)
    (hd : (sPhys W T k ℓ).gluedTail d = Sum.inr z) :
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
lemma rot_out (z : (sPhys W T k ℓ).ExtLatV) (hz : ∀ x, (W.p x).1 ≠ z.1) (d₁ d₂ : (sPhys W T k ℓ).GluedD)
    (h₁ : (sPhys W T k ℓ).gluedTail d₁ = Sum.inr z) (h₂ : (sPhys W T k ℓ).gluedTail d₂ = Sum.inr z) :
    ∃ r, (((sPhys W T k ℓ).gluedFnext.symm.trans (sPhys W T k ℓ).gluedRev))^[r] d₁ = d₂ := by
  obtain ⟨a, ha, rfl⟩ := dart_ext W T k ℓ z hz d₁ h₁
  obtain ⟨b, hb, rfl⟩ := dart_ext W T k ℓ z hz d₂ h₂
  have hall := all_ext W hz z.2
  have step : ∀ j : ℕ, (((sPhys W T k ℓ).gluedFnext.symm.trans (sPhys W T k ℓ).gluedRev))^[j] (Sum.inr ⟨(z.1, a), ha⟩) =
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
  obtain ⟨v, hv⟩ : ∃ v, (sPhys W T k ℓ).gluedTail d₁ = v := ⟨_, rfl⟩
  have hv₂ : (sPhys W T k ℓ).gluedTail d₂ = v := h.symm.trans hv
  rcases v with ⟨v, hn⟩ | z
  · have hc : ∀ i, W.c i ≠ v := (W.vMap_eq_none_iff v).mp hn
    have face : ∀ d : (sPhys W T k ℓ).GluedD, (sPhys W T k ℓ).gluedTail d = Sum.inl ⟨v, hn⟩ →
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
      have hzb : (Sum.inr z : (sPhys W T k ℓ).GluedV) = bdyVtx W T k ℓ (i + 1) :=
        congrArg Sum.inr (Subtype.ext hx.symm)
      exact rot_bdy W T k ℓ i d₁ d₂ (hv.trans hzb) (hv₂.trans hzb)
    · exact rot_out W T k ℓ z (not_exists.mp hz) d₁ d₂ hv hv₂
variable (h : Rot W T k ℓ)
lemma deg_int (v : Fin W.n) (hv : (sPhys W T k ℓ).vMap v = none) :
    (gt W T k ℓ h).deg (Sum.inl ⟨v, hv⟩) = faceDeg W T v := by
  classical
  have hfib : (gt W T k ℓ h).dartFiber (Sum.inl ⟨v, hv⟩) =
      (Finset.univ.filter fun d : FaceDart T.F => dartTail d = v).image
        (Sum.inl : FaceDart T.F → (sPhys W T k ℓ).GluedD) := by
    ext d
    refine (DartTriangulation.mem_dartFiber _).trans (Iff.trans ?_ Finset.mem_image.symm)
    constructor
    · intro hd
      change (sPhys W T k ℓ).gluedTail d = Sum.inl ⟨v, hv⟩ at hd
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
  let s : Fin (3 + W.turn i) → (sPhys W T k ℓ).GluedD := fun j => sectorDart W T k ℓ i j.1 j.2
  have hfib : (gt W T k ℓ h).dartFiber (bdyVtx W T k ℓ (i + 1)) =
      F.image (Sum.inl : FaceDart T.F → (sPhys W T k ℓ).GluedD) ∪ Finset.univ.image s := by
    ext d
    refine (DartTriangulation.mem_dartFiber _).trans (Iff.trans ?_
      (Finset.mem_union.trans (or_congr Finset.mem_image Finset.mem_image)).symm)
    constructor
    · intro hd
      change (sPhys W T k ℓ).gluedTail d = bdyVtx W T k ℓ (i + 1) at hd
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
  have hdisj : Disjoint (F.image (Sum.inl : FaceDart T.F → (sPhys W T k ℓ).GluedD))
      (Finset.univ.image s) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hd'
    exact Sum.inr_ne_inl hj
  have hcard : (F.image (Sum.inl : FaceDart T.F → (sPhys W T k ℓ).GluedD) ∪ Finset.univ.image s).card =
      F.card + (3 + W.turn i) :=
    (Finset.card_union_of_disjoint hdisj).trans (congrArg₂ _
      (Finset.card_image_of_injective _ Sum.inl_injective)
      ((Finset.card_image_of_injective _ hs).trans
        (Finset.card_univ.trans (Fintype.card_fin _))))
  exact (congrArg Finset.card hfib).trans (hcard.trans (Nat.add_assoc _ _ _).symm)
lemma deg_out (v : (sPhys W T k ℓ).GluedV) (hv : v ∉ coreVOf W T k ℓ) : (gt W T k ℓ h).deg v = 6 := by
  rcases v with v | z
  · exact (hv (inl_mem_coreV W T k ℓ v)).elim
  · have hz : ∀ x, (W.p x).1 ≠ z.1 := fun x hx => hv
      ((inr_mem_coreV_iff W T k ℓ z).mpr ⟨(W.p x).2, hx ▸ W.p_mem_patch x⟩)
    have hno : ∀ u : Fin W.n, W.vMap u ≠ some z.1 := fun u hu => by
      obtain ⟨x, -, hx⟩ := W.vMap_eq_some hu
      exact hz x hx
    have hall : ∀ dir : ZMod 6, (z.1, dir) ∉ W.patchDarts := fun dir hm =>
      hv ((inr_mem_coreV_iff W T k ℓ z).mpr ⟨dir, hm⟩)
    exact (glued_deg_six_outside_patch (sPhys W T k ℓ) h z hno hall).1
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
lemma embedV_injective' : Function.Injective (fun v : Fin W.n => (sPhys W T k ℓ).embedV v) := by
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
lemma coreV_eq_image [DecidableEq (sPhys W T k ℓ).GluedV] :
    coreVOf W T k ℓ = Finset.univ.image (fun v : Fin W.n => (sPhys W T k ℓ).embedV v) := by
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
    (gt W T k ℓ h).deg ((sPhys W T k ℓ).embedV v) =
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
    ∑ v : Fin W.n, (gt W T k ℓ h).deg ((sPhys W T k ℓ).embedV v) = 6 * W.n := by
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
end ErdosOler.Disk
end

/-! ## Simplicity of the glued triangulation -/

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
section Disk
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W)
def Arc (a b : Fin W.n) : Prop := ∃ d : FaceDart T.F, dartTail d = a ∧ dartHead d = b
def Edg (a b : Fin W.n) : Prop := Arc W T a b ∨ Arc W T b a
lemma tail_next (d : FaceDart T.F) : dartTail (dartFnext T.F d) = dartHead d := by
  rcases d with ⟨t, i⟩; fin_cases i <;> rfl
variable {W T}
lemma not_arc_link (k : ZMod m) : ¬ Arc W T (W.c (k + 1)) (W.c k) := by
  rintro ⟨d, h1, h2⟩
  refine notMem_B_of_twin W T (d := linkDart W T k) (d' := d) ?_ ?_
  · rw [dartEdge_linkDart]
    exact Prod.ext h1 h2
  · rw [dartEdge_linkDart]
    exact W.link_mem k
end Disk
section Glued
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
def latOf : (sPhys W T k ℓ).GluedV → Option Eisenstein
  | Sum.inl _ => none
  | Sum.inr z => some z.1
lemma embedV_inj {a b : Fin W.n} (h : (sPhys W T k ℓ).embedV a = (sPhys W T k ℓ).embedV b) : a = b := by
  have key : ∀ v : Fin W.n, (∃ i, W.c i = v ∧ (sPhys W T k ℓ).embedV v = bdyVtx W T k ℓ i) ∨
      ∃ hv : (sPhys W T k ℓ).vMap v = none, (sPhys W T k ℓ).embedV v = Sum.inl ⟨v, hv⟩ := by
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
lemma embedV_eq_inr {a : Fin W.n} {z : (sPhys W T k ℓ).ExtLatV} (h : (sPhys W T k ℓ).embedV a = Sum.inr z) :
    ∃ i, W.c i = a ∧ (W.p i).1 = z.1 := by
  by_cases ha : ∃ i, W.c i = a
  · obtain ⟨i, rfl⟩ := ha
    rw [embedV_c] at h
    exact ⟨i, rfl, congrArg Subtype.val (Sum.inr.inj h)⟩
  · have h0 : W.vMap a = none := (W.vMap_eq_none_iff a).mpr (not_exists.mp ha)
    exact absurd ((embedV_int W T k ℓ a h0).symm.trans h) Sum.inl_ne_inr
variable (h : Rot W T k ℓ)
lemma head_inl (d : FaceDart T.F) :
    (gt W T k ℓ h).head (Sum.inl d) = (sPhys W T k ℓ).embedV (dartHead d) := by
  rw [← (gt W T k ℓ h).tail_fnext_eq_head]
  exact congrArg (sPhys W T k ℓ).embedV (tail_next W T d)
lemma head_inr (x : { x : Eisenstein × ZMod 6 // x ∉ W.patchDarts }) :
    latOf W T k ℓ ((gt W T k ℓ h).head (Sum.inr x)) =
      some (x.1.1 + Eisenstein.rot x.1.2) := by
  rw [← (gt W T k ℓ h).tail_fnext_eq_head]
  rfl
lemma edg_of_adj {a b : Fin W.n} (hadj : (gt W T k ℓ h).Adj ((sPhys W T k ℓ).embedV a) ((sPhys W T k ℓ).embedV b)) :
    Edg W T a b := by
  obtain ⟨d, h1, h2⟩ := hadj
  rcases d with d | x
  · exact Or.inl ⟨d, embedV_inj W T k ℓ h1,
      embedV_inj W T k ℓ ((head_inl W T k ℓ h d).symm.trans h2)⟩
  · have h3 := head_inr W T k ℓ h x
    rw [h2] at h3
    obtain ⟨i, hi, hi'⟩ := embedV_eq_inr W T k ℓ h1.symm
    have h4 : ∃ z : (sPhys W T k ℓ).ExtLatV, (sPhys W T k ℓ).embedV b = Sum.inr z ∧
        z.1 = x.1.1 + Eisenstein.rot x.1.2 := by
      rcases hb : (sPhys W T k ℓ).embedV b with w | z
      · rw [hb] at h3; cases h3
      · rw [hb] at h3; exact ⟨z, rfl, Option.some.inj h3⟩
    obtain ⟨z, hz, hz'⟩ := h4
    obtain ⟨j, hj, hj'⟩ := embedV_eq_inr W T k ℓ hz
    have e := ext_between W x.2 (i := i) (j := j) hi' (hj'.trans hz')
    subst e
    refine Or.inr ⟨linkDart W T j, ?_, ?_⟩
    · rw [dartTail_linkDart]; exact hj
    · rw [dartHead_linkDart]; exact hi
lemma no_parallel : (gt W T k ℓ h).NoParallelEdges := by
  intro d₁ d₂ ht hh
  have mixed : ∀ (d : FaceDart T.F) (x : { x : Eisenstein × ZMod 6 // x ∉ W.patchDarts }),
      (gt W T k ℓ h).tail (Sum.inl d) = (gt W T k ℓ h).tail (Sum.inr x) →
      (gt W T k ℓ h).head (Sum.inl d) = (gt W T k ℓ h).head (Sum.inr x) → False := by
    intro d x ht hh
    have h3 := (congrArg (latOf W T k ℓ) ((head_inl W T k ℓ h d).symm.trans hh)).trans
      (head_inr W T k ℓ h x)
    obtain ⟨i, hi, hi'⟩ := embedV_eq_inr W T k ℓ (a := dartTail d) ht
    have h4 : ∃ z : (sPhys W T k ℓ).ExtLatV, (sPhys W T k ℓ).embedV (dartHead d) = Sum.inr z ∧
        z.1 = x.1.1 + Eisenstein.rot x.1.2 := by
      rcases hb : (sPhys W T k ℓ).embedV (dartHead d) with w | z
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
end Glued
theorem gluedSimple : GluedSimple := by
  intro m _ W T k ℓ h
  exact no_parallel W T k ℓ h
end ErdosOler.Disk
end
section
namespace ErdosOler.Disk
open scoped BigOperators ComplexConjugate
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Close1B
open ErdosOler.Foundations.F1 ErdosOler.Structure
section Link
variable {m : ℕ} [NeZero m] (W : Walls m)
lemma side_unit (i : ZMod m) : (W.e i) 0 ^ 2 + (W.e i) 1 ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _
lemma det_link (i : ZMod m) :
    det2 (W.e i) (W.q (W.c (i + 1)) - W.q (W.c i)) = W.u (i + 1) - W.u i := by
  have h1 : det2 (W.e i) (W.q (W.c i) - W.o i) = W.u i := W.u_left i
  have h2 : det2 (W.e i) (W.q (W.c (i + 1)) - W.o i) = W.u (i + 1) := W.u_right i
  rw [← h1, ← h2]
  simp only [det2, PiLp.sub_apply]
  ring
lemma link_pyth (i : ZMod m) :
    dot2 (W.e i) (W.q (W.c (i + 1)) - W.q (W.c i)) ^ 2 + (W.u i - W.u (i + 1)) ^ 2 =
      dist (W.q (W.c i)) (W.q (W.c (i + 1))) ^ 2 := by
  have h : (W.u i - W.u (i + 1)) ^ 2 =
      det2 (W.e i) (W.q (W.c (i + 1)) - W.q (W.c i)) ^ 2 := by
    rw [det_link]
    ring
  rw [h, dist_comm, ← normSq2_sub_eq_dist_sq]
  unfold dot2 det2 normSq2
  linear_combination ((W.q (W.c (i + 1)) - W.q (W.c i)) 0 ^ 2 +
    (W.q (W.c (i + 1)) - W.q (W.c i)) 1 ^ 2) * side_unit W i
end Link
theorem linkLengths : LinkLengths := by
  intro m _ W T
  refine ⟨link_pyth W, ?_⟩
  have harea := validTri_area_eq_shoelace T.hV (0 : P2)
  have hB : ∑ e ∈ W.B, crossO 0 (W.q e.1) (W.q e.2) =
      ∑ i, crossO 0 (W.q (W.c i)) (W.q (W.c (i + 1))) :=
    Finset.sum_image fun i _ j _ h => W.c_inj (congrArg Prod.fst h)
  have hA : W.A0 - ∑ t ∈ T.F, triAreaPt (W.q t.1) (W.q t.2.1) (W.q t.2.2) =
      ∑ i, dot2 (W.e i) (W.q (W.c (i + 1)) - W.q (W.c i)) * (W.u i + W.u (i + 1)) / 2 := by
    rw [harea, hB, W.hA0]
    exact add_sub_cancel_left _ _
  have hp : W.p0 = ∑ i, dot2 (W.e i) (W.q (W.c (i + 1)) - W.q (W.c i)) := W.hp0
  rw [hA, hp, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
lemma polar_side (α s d : ℝ) (w : P2) (hd : 0 < d) (hdot : 0 < dot2 (unitVec α) w)
    (hdet : det2 (unitVec α) w = s) (hlen : w 0 ^ 2 + w 1 ^ 2 = d ^ 2) :
    (⟨w 0, w 1⟩ : ℂ) =
      (d : ℂ) * Complex.exp ((degToRad α + Real.arcsin (s / d) : ℝ) * Complex.I) := by
  set a := degToRad α with ha
  have hu : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hg : dot2 (unitVec α) w = Real.cos a * w 0 + Real.sin a * w 1 := rfl
  have hs : s = Real.cos a * w 1 - Real.sin a * w 0 := hdet.symm
  rw [hg] at hdot
  set g := Real.cos a * w 0 + Real.sin a * w 1 with hg'
  have hpy : g ^ 2 + s ^ 2 = d ^ 2 := by
    rw [hg', hs, ← hlen]
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * hu
  have hsd : |s / d| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_one hd]
    exact abs_le_of_sq_le_sq (by nlinarith) hd.le
  have hsin : Real.sin (Real.arcsin (s / d)) = s / d :=
    Real.sin_arcsin (abs_le.1 hsd).1 (abs_le.1 hsd).2
  have hcos : Real.cos (Real.arcsin (s / d)) = g / d := by
    rw [Real.cos_arcsin, show 1 - (s / d) ^ 2 = (g / d) ^ 2 by
      field_simp
      linarith]
    exact Real.sqrt_sq (div_pos hdot hd).le
  have h0 : d * Real.cos (a + Real.arcsin (s / d)) = w 0 := by
    rw [Real.cos_add, hsin, hcos]
    field_simp
    rw [hg', hs]
    linear_combination w 0 * hu
  have h1 : d * Real.sin (a + Real.arcsin (s / d)) = w 1 := by
    rw [Real.sin_add, hsin, hcos]
    field_simp
    rw [hg', hs]
    linear_combination w 1 * hu
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, h0]
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, h1]
section Wall
variable {m : ℕ} [NeZero m] (W : Walls m)
lemma one_le_link (i : ZMod m) : 1 ≤ dist (W.q (W.c i)) (W.q (W.c (i + 1))) := by
  refine W.hq_sep _ _ fun h => ?_
  have : Fact (1 < m) := ⟨by have := W.hm; omega⟩
  exact one_ne_zero (left_eq_add.1 (W.c_inj h))
noncomputable def incl (i : ZMod m) : ℝ :=
  wallInclDeg (dist (W.q (W.c i)) (W.q (W.c (i + 1)))) (W.u i) (W.u (i + 1))
lemma degToRad_incl (i : ZMod m) : degToRad (incl W i) =
    Real.arcsin ((W.u (i + 1) - W.u i) / dist (W.q (W.c i)) (W.q (W.c (i + 1)))) := by
  unfold incl wallInclDeg degToRad
  field_simp
lemma link_polar (i : ZMod m) :
    fanVec W.q (W.c i) (W.c (i + 1)) =
      (dist (W.q (W.c i)) (W.q (W.c (i + 1))) : ℂ) *
        Complex.exp ((degToRad (60 * ((W.p i).2.val : ℝ) + W.θ) + degToRad (incl W i) : ℝ) *
          Complex.I) := by
  rw [degToRad_incl]
  refine polar_side _ _ _ (W.q (W.c (i + 1)) - W.q (W.c i))
    (lt_of_lt_of_le one_pos (one_le_link W i)) (W.link_pos i) (det_link W i) ?_
  rw [dist_comm, ← normSq2_sub_eq_dist_sq]
  rfl
lemma incl_bounds (i : ZMod m) : -30 < incl W i ∧ incl W i < 30 ∧
    (W.u (i + 1) = 0 → incl W i ≤ 0) ∧ (W.u i = 0 → 0 ≤ incl W i) := by
  have hd := one_le_link W i
  have hu0 := W.u_nonneg i
  have hu1 := W.u_nonneg (i + 1)
  have hv0 := W.u_lt i
  have hv1 := W.u_lt (i + 1)
  unfold incl wallInclDeg
  set d := dist (W.q (W.c i)) (W.q (W.c (i + 1)))
  set x := (W.u (i + 1) - W.u i) / d with hx
  have hd0 : 0 < d := by linarith
  have h1 : x < 1 / 2 := by
    rw [hx, div_lt_iff₀ hd0]
    linarith
  have h2 : -(1 / 2) < x := by
    rw [hx, lt_div_iff₀ hd0]
    linarith
  have h6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hlt : Real.arcsin x < Real.pi / 6 := by
    rw [← h6]
    exact Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ h1
  have hgt : -(Real.pi / 6) < Real.arcsin x := by
    rw [← h6, ← Real.arcsin_neg]
    exact Real.strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ h2
  have hπ := Real.pi_pos
  have h30 : 180 / Real.pi * (Real.pi / 6) = 30 := by
    field_simp
    ring
  have hk : 0 < 180 / Real.pi := div_pos (by norm_num) hπ
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · have := mul_lt_mul_of_pos_left hgt hk
    rw [mul_neg, h30] at this
    exact this
  · have := mul_lt_mul_of_pos_left hlt hk
    rwa [h30] at this
  · refine mul_nonpos_of_nonneg_of_nonpos hk.le (Real.arcsin_nonpos.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le
  · refine mul_nonneg hk.le (Real.arcsin_nonneg.2 ?_)
    exact div_nonneg (by linarith) hd0.le
lemma wall_value_mem (i : ZMod m) :
    0 < 180 - 60 * (W.turn i : ℝ) + incl W i - incl W (i + 1) ∧
      180 - 60 * (W.turn i : ℝ) + incl W i - incl W (i + 1) ≤ 240 := by
  obtain ⟨a1, a2, a3, -⟩ := incl_bounds W i
  obtain ⟨b1, b2, -, b4⟩ := incl_bounds W (i + 1)
  have ht := W.turn_le i
  rcases Nat.eq_zero_or_pos (W.turn i) with h | h
  · rw [h, Nat.cast_zero]
    constructor <;> linarith
  · have hu := W.u_corner i h.ne'
    have h3 := a3 hu
    have h4 := b4 hu
    have h5 : (1 : ℝ) ≤ W.turn i := by exact_mod_cast h
    have h6 : (W.turn i : ℝ) ≤ 2 := by exact_mod_cast ht
    constructor <;> linarith
lemma side_turn (i : ZMod m) : ∃ k : ℤ,
    ((W.p (i + 1)).2.val : ℝ) = (W.p i).2.val + W.turn i - 6 * k := by
  have h : (W.p (i + 1)).2.val = ((W.p i).2.val + W.turn i % 6) % 6 := by
    rw [W.p_turn i, ZMod.val_add, ZMod.val_natCast]
  have ht := W.turn_le i
  rw [Nat.mod_eq_of_lt (show W.turn i < 6 by omega)] at h
  have h2 := Nat.mod_add_div ((W.p i).2.val + W.turn i) 6
  rw [← h] at h2
  generalize ((W.p i).2.val + W.turn i) / 6 = n at h2
  refine ⟨(n : ℤ), ?_⟩
  have h3 := congrArg (fun a : ℕ => (a : ℝ)) h2
  push_cast at h3 ⊢
  linarith
lemma wall_arg (i : ZMod m) :
    ((Complex.arg (fanVec W.q (W.c (i + 1)) (W.c i) /
        fanVec W.q (W.c (i + 1)) (W.c (i + 1 + 1))) : ℝ) : Real.Angle) =
      (degToRad (180 - 60 * (W.turn i : ℝ) + incl W i - incl W (i + 1)) : ℝ) := by
  set φ := degToRad (60 * ((W.p i).2.val : ℝ) + W.θ) + degToRad (incl W i) with hφ
  set ψ := degToRad (60 * ((W.p (i + 1)).2.val : ℝ) + W.θ) + degToRad (incl W (i + 1)) with hψ
  set d := dist (W.q (W.c i)) (W.q (W.c (i + 1))) with hd
  set d' := dist (W.q (W.c (i + 1))) (W.q (W.c (i + 1 + 1))) with hd'
  have hd0 : 0 < d := lt_of_lt_of_le one_pos (one_le_link W i)
  have hd1 : 0 < d' := lt_of_lt_of_le one_pos (one_le_link W (i + 1))
  have ha : fanVec W.q (W.c (i + 1)) (W.c i) = -((d : ℂ) * Complex.exp (φ * Complex.I)) := by
    rw [← link_polar W i]
    apply Complex.ext <;> simp [fanVec]
  have hb : fanVec W.q (W.c (i + 1)) (W.c (i + 1 + 1)) =
      (d' : ℂ) * Complex.exp (ψ * Complex.I) := link_polar W (i + 1)
  have hquot : fanVec W.q (W.c (i + 1)) (W.c i) /
      fanVec W.q (W.c (i + 1)) (W.c (i + 1 + 1)) =
      ((d / d' : ℝ) : ℂ) * Complex.exp ((φ + Real.pi - ψ : ℝ) * Complex.I) := by
    rw [ha, hb]
    have e : Complex.exp ((φ + Real.pi - ψ : ℝ) * Complex.I) =
        -(Complex.exp (φ * Complex.I) / Complex.exp (ψ * Complex.I)) := by
      push_cast
      rw [sub_mul, add_mul, Complex.exp_sub, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [e]
    push_cast
    ring
  rw [hquot, Complex.arg_real_mul _ (div_pos hd0 hd1), Complex.arg_exp_mul_I,
    Real.Angle.coe_toIocMod]
  obtain ⟨k, hk⟩ := side_turn W i
  refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨k, ?_⟩
  rw [hφ, hψ, hk]
  unfold degToRad
  ring
end Wall
lemma fan_wall_sum {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (i : ZMod m) :
    0 < ∑ d : FaceDart T.F with dartTail d = W.c (i + 1), tailAngle W.q d ∧
    ∑ d : FaceDart T.F with dartTail d = W.c (i + 1), tailAngle W.q d ≤ 360 ∧
    ((degToRad (∑ d : FaceDart T.F with dartTail d = W.c (i + 1), tailAngle W.q d) : ℝ) :
        Real.Angle) =
      (Complex.arg (fanVec W.q (W.c (i + 1)) (W.c i) /
        fanVec W.q (W.c (i + 1)) (W.c (i + 1 + 1))) : ℝ) := by
  have hB : ∀ e ∈ W.B, (e.1 = W.c (i + 1) → e.2 = W.c (i + 1 + 1)) ∧
      (e.2 = W.c (i + 1) → e.1 = W.c i) := by
    intro e he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
    constructor
    · intro h
      rw [W.c_inj h]
    · intro h
      rw [add_right_cancel (W.c_inj h)]
  obtain ⟨r, g, hg0, hr, -, -, -, hle, s, hs⟩ := boundaryFan W.n W.q W.B T.F T.hV (W.c i)
    (W.c (i + 1)) (W.c (i + 1 + 1)) (W.link_mem i) (W.link_mem (i + 1)) hB
  have hpos : 0 < ∑ d : FaceDart T.F with dartTail d = W.c (i + 1), tailAngle W.q d := by
    obtain ⟨d, hd⟩ := T.hused (W.c (i + 1))
    refine Finset.sum_pos (fun e he => ?_) ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩⟩
    have he' := (Finset.mem_filter.1 he).2
    rw [fan_tailAngle T.hV he']
    exact div_pos (mul_pos (fanAngle_mem T.hV he').1 (by norm_num)) Real.pi_pos
  refine ⟨hpos, hle, ?_⟩
  have h0 : dartTail (g 0) = W.c (i + 1) := congrArg Prod.fst hg0
  have hh0 : dartHead (g 0) = W.c (i + 1 + 1) := congrArg Prod.snd hg0
  have h1 : dartTail ((dartFnext T.F).symm (g r)) = W.c i := congrArg Prod.fst hr
  have h2 : dartHead ((dartFnext T.F).symm (g r)) = W.c (i + 1) := congrArg Prod.snd hr
  have hrr := fan_prev_edge (g r)
  have htr : dartTail (g r) = W.c (i + 1) := (congrArg Prod.snd hrr).symm.trans h2
  have hor : dartOpp (g r) = W.c i := (congrArg Prod.fst hrr).symm.trans h1
  have hzb : fanVec W.q (W.c (i + 1)) (W.c (i + 1 + 1)) ≠ 0 := hh0 ▸ (fanVec_ne T.hV h0).1
  have hza : fanVec W.q (W.c (i + 1)) (W.c i) ≠ 0 := hor ▸ (fanVec_ne T.hV htr).2
  have hdet : det2 (W.q (W.c (i + 1 + 1)) - W.q (W.c (i + 1)))
        (W.q (W.c i) - W.q (W.c (i + 1))) < 0 ↔
      Complex.arg (fanVec W.q (W.c (i + 1)) (W.c i) /
        fanVec W.q (W.c (i + 1)) (W.c (i + 1 + 1))) < 0 := by
    have e : (fanVec W.q (W.c (i + 1)) (W.c i) /
          fanVec W.q (W.c (i + 1)) (W.c (i + 1 + 1))).im =
        det2 (W.q (W.c (i + 1 + 1)) - W.q (W.c (i + 1))) (W.q (W.c i) - W.q (W.c (i + 1))) /
          Complex.normSq (fanVec W.q (W.c (i + 1)) (W.c (i + 1 + 1))) := by
      rw [fan_det]
      simp [Complex.div_im, Complex.mul_im]
      ring
    rw [Complex.arg_neg_iff, e, div_lt_iff₀ (Complex.normSq_pos.2 hzb), zero_mul]
  rw [fan_angleDeg hzb hza] at hs
  set a := Complex.arg (fanVec W.q (W.c (i + 1)) (W.c i) /
    fanVec W.q (W.c (i + 1)) (W.c (i + 1 + 1))) with ha
  obtain ⟨k, hk⟩ : ∃ k : ℤ, degToRad (∑ d : FaceDart T.F with dartTail d = W.c (i + 1),
      tailAngle W.q d) - a = 2 * Real.pi * k := by
    rw [hs]
    by_cases hneg : det2 (W.q (W.c (i + 1 + 1)) - W.q (W.c (i + 1)))
        (W.q (W.c i) - W.q (W.c (i + 1))) < 0
    · refine ⟨s + 1, ?_⟩
      rw [if_pos hneg, abs_of_neg (hdet.1 hneg)]
      unfold degToRad radToDeg
      push_cast
      field_simp
      ring
    · refine ⟨s, ?_⟩
      rw [if_neg hneg, abs_of_nonneg (not_lt.1 (mt hdet.2 hneg))]
      unfold degToRad radToDeg
      push_cast
      field_simp
      ring
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨k, hk⟩
theorem wallAngle : WallAngle := by
  intro m _ W T i
  change _ = 180 - 60 * (W.turn i : ℝ) + incl W i - incl W (i + 1)
  obtain ⟨hpos, hle, harg⟩ := fan_wall_sum W T i
  obtain ⟨hE0, hE1⟩ := wall_value_mem W i
  rw [wall_arg W i] at harg
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 harg
  set S := ∑ d : FaceDart T.F with dartTail d = W.c (i + 1), tailAngle W.q d
  set E := 180 - 60 * (W.turn i : ℝ) + incl W i - incl W (i + 1)
  have h : S - E = 360 * k := by
    unfold degToRad at hk
    have hπ := Real.pi_pos
    have h' : (S - E - 360 * k) * Real.pi = 0 := by linear_combination 180 * hk
    rcases mul_eq_zero.1 h' with h'' | h''
    · linarith
    · exact absurd h'' hπ.ne'
  have hk0 : k = 0 := by
    have h1 : (-1 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 1 := by linarith
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, mul_zero] at h
  linarith
section Local
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
lemma exists_bdy_at (z : Eisenstein) (din dout : ZMod 6) (hin : (z, din) ∈ W.patchDarts)
    (hout : (z, dout) ∉ W.patchDarts) : ∃ i, (W.p i).1 = z := by
  by_contra hno
  have hstep : ∀ j : ZMod 6, (z, j) ∈ W.patchDarts → (z, j - 1) ∈ W.patchDarts := by
    intro j hj
    have hr : stdRev (z, j) ∈ W.patchDarts := by
      by_contra h
      obtain ⟨i, hi⟩ := W.p_surj _ hj h
      exact hno ⟨i, congrArg Prod.fst hi⟩
    have h := W.patch_fnext _ hr
    have e : stdFnext (stdRev (z, j)) = (z, j - 1) := by
      change (z + Eisenstein.rot j + Eisenstein.rot (j + 3), j + 3 + 2) = (z, j - 1)
      have h6 : ∀ x : ZMod 6, x + 3 + 2 = x - 1 := by decide
      rw [Eisenstein.rot_add_three, h6, add_neg_cancel_right]
    rwa [e] at h
  have hall : ∀ n : ℕ, (z, din - (n : ZMod 6)) ∈ W.patchDarts := by
    intro n
    induction n with
    | zero => simpa using hin
    | succ n ih =>
      rw [Nat.cast_succ, ← sub_sub]
      exact hstep _ ih
  have h := hall (din - dout).val
  rw [ZMod.natCast_zmod_val, sub_sub_cancel] at h
  exact hout h
lemma sum_opposite (h : Rot W T k ℓ) (v : (sPhys W T k ℓ).GluedV) :
    ∑ d ∈ (Finset.univ.image (Sum.inl : FaceDart (seamOf W T k ℓ).toDelaunaySeamData.F →
          (sPhys W T k ℓ).GluedD)).filter
        (fun d => (gt W T k ℓ h).tail ((gt W T k ℓ h).fnext ((gt W T k ℓ h).fnext d)) = v),
      (60 - triAngle W.q (sPhys W T k ℓ) d) =
    ∑ d : FaceDart T.F with (sPhys W T k ℓ).gluedTail (Sum.inl d) = v, (60 - tailAngle W.q d) := by
  classical
  refine (Finset.sum_filter _ _).trans (Eq.trans ?_ (Finset.sum_filter _ _).symm)
  refine (Finset.sum_image (fun a _ b _ e => Sum.inl.inj e)).trans ?_
  refine Fintype.sum_equiv ((dartFnext T.F).trans (dartFnext T.F)) _ _ fun d => ?_
  refine if_congr Iff.rfl (congrArg (fun x => (60 : ℝ) - x) ?_) rfl
  change angleDeg (W.q (dartTail d)) (W.q (dartHead d)) (W.q (dartOpp d)) =
    tailAngle W.q (dartFnext T.F (dartFnext T.F d))
  rcases d with ⟨t, j⟩
  fin_cases j <;> rfl
lemma sum_sixty (v : Fin W.n) :
    ∑ d : FaceDart T.F with dartTail d = v, (60 - tailAngle W.q d) =
      60 * (faceDeg W T v : ℝ) - ∑ d : FaceDart T.F with dartTail d = v, tailAngle W.q d := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl
lemma gluedTail_eq_int (d : FaceDart T.F) (v : Fin W.n) (hv : W.vMap v = none) :
    (sPhys W T k ℓ).gluedTail (Sum.inl d) = Sum.inl ⟨v, hv⟩ ↔ dartTail d = v := by
  constructor
  · intro h
    by_cases hd : ∃ i, W.c i = dartTail d
    · obtain ⟨i, hi⟩ := hd
      rw [gluedTail_inl_c W T k ℓ d i hi.symm] at h
      exact (Sum.inr_ne_inl h).elim
    · have hn : W.vMap (dartTail d) = none :=
        (W.vMap_eq_none_iff _).2 (not_exists.1 hd)
      rw [gluedTail_inl_int W T k ℓ d hn] at h
      exact congrArg Subtype.val (Sum.inl.inj h)
  · rintro rfl
    exact gluedTail_inl_int W T k ℓ d hv
lemma gluedTail_eq_bdy (d : FaceDart T.F) (i : ZMod m) :
    (sPhys W T k ℓ).gluedTail (Sum.inl d) = bdyVtx W T k ℓ i ↔ dartTail d = W.c i := by
  refine ⟨fun h => ?_, gluedTail_inl_c W T k ℓ d i⟩
  by_cases hd : ∃ j, W.c j = dartTail d
  · obtain ⟨j, hj⟩ := hd
    rw [gluedTail_inl_c W T k ℓ d j hj.symm] at h
    rw [← hj, bdyVtx_injective W T k ℓ h]
  · have hn : W.vMap (dartTail d) = none := (W.vMap_eq_none_iff _).2 (not_exists.1 hd)
    rw [gluedTail_inl_int W T k ℓ d hn] at h
    exact (Sum.inl_ne_inr h).elim
end Local
theorem localAngle (hG : Degrees) : LocalAngle := by
  intro m _ W T k ℓ h v hv
  refine Eq.trans ?_ (congrArg₂ _ (congrArg₂ _ (sum_opposite W T k ℓ h v).symm rfl) rfl)
  obtain ⟨hint, hbdy, -, -⟩ := hG m W T k ℓ h
  change 60 * (((gt W T k ℓ h).deg v - 6 : ℤ) : ℝ) = _
  rcases v with ⟨u, hu⟩ | z
  · change Fin W.n at u
    have hu' : W.vMap u = none := hu
    have hfan : ∑ d : FaceDart T.F with dartTail d = u, tailAngle W.q d = 360 := by
      refine (interiorFan W.n W.q W.B T.F T.hV u fun e he => ?_).2 (T.hused u)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
      exact ⟨(W.vMap_eq_none_iff u).1 hu' j, (W.vMap_eq_none_iff u).1 hu' (j + 1)⟩
    have hdeg := hint u hu
    have hD : (Finset.univ.filter fun d : FaceDart T.F =>
          (seamOf W T k ℓ).toDelaunaySeamData.phys.gluedTail (Sum.inl d) = Sum.inl ⟨u, hu⟩) =
        Finset.univ.filter fun d : FaceDart T.F => dartTail d = u :=
      Finset.filter_congr fun d _ => gluedTail_eq_int W T k ℓ d u hu
    refine Eq.trans ?_ (congrArg₂ HSub.hSub (congrArg₂ HAdd.hAdd
      (Finset.sum_congr hD.symm fun _ _ => rfl)
      (Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 Sum.inr_ne_inl).symm)
      (Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 Sum.inr_ne_inl).symm)
    rw [add_zero, sub_zero]
    have key : 60 * (((gt W T k ℓ h).deg (Sum.inl ⟨u, hu⟩) - 6 : ℤ) : ℝ) =
        60 * (faceDeg W T u : ℝ) - 360 := by
      refine (congrArg (fun n : ℕ => 60 * (((n : ℤ) - 6 : ℤ) : ℝ)) hdeg).trans ?_
      push_cast
      ring
    exact key.trans ((sum_sixty W T u).trans
      (congrArg (fun x : ℝ => 60 * (faceDeg W T u : ℝ) - x) hfan)).symm
  · obtain ⟨i, hi⟩ : ∃ i : ZMod m, bdyVtx W T k ℓ (i + 1) = Sum.inr z := by
      obtain ⟨din, hin⟩ := (inr_mem_coreV_iff W T k ℓ z).1 hv
      obtain ⟨dout, hout⟩ := z.2
      obtain ⟨j, hj⟩ := exists_bdy_at W z.1 din dout hin hout
      refine ⟨j - 1, ?_⟩
      rw [sub_add_cancel]
      exact congrArg Sum.inr (Subtype.ext hj)
    rw [← hi]
    have h1 : (Finset.univ.filter fun j : ZMod m =>
        bdyVtx W T k ℓ (j + 1) = bdyVtx W T k ℓ (i + 1)) = {i} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton, (bdyVtx_injective W T k ℓ).eq_iff]
      simp
    have h2 : (Finset.univ.filter fun j : ZMod m =>
        bdyVtx W T k ℓ j = bdyVtx W T k ℓ (i + 1)) = {i + 1} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton, (bdyVtx_injective W T k ℓ).eq_iff]
      simp
    have hD : (Finset.univ.filter fun d : FaceDart T.F =>
          (seamOf W T k ℓ).toDelaunaySeamData.phys.gluedTail (Sum.inl d) =
            bdyVtx W T k ℓ (i + 1)) =
        Finset.univ.filter fun d : FaceDart T.F => dartTail d = W.c (i + 1) :=
      Finset.filter_congr fun d _ => gluedTail_eq_bdy W T k ℓ d (i + 1)
    refine Eq.trans ?_ (congrArg₂ HSub.hSub (congrArg₂ HAdd.hAdd
      (Finset.sum_congr hD.symm fun _ _ => rfl)
      ((Finset.sum_congr h1 fun _ _ => rfl).trans (Finset.sum_singleton _ _)).symm)
      ((Finset.sum_congr h2 fun _ _ => rfl).trans (Finset.sum_singleton _ _)).symm)
    refine Eq.trans ?_ (congrArg₂ HSub.hSub
      (congrArg₂ HAdd.hAdd (sum_sixty W T (W.c (i + 1))).symm rfl) rfl)
    rw [wallAngle m W T i]
    refine (congrArg (fun n : ℕ => 60 * (((n : ℤ) - 6 : ℤ) : ℝ)) (hbdy i)).trans ?_
    push_cast
    ring
end ErdosOler.Disk
end

/-! ## Transfer to the original vertex set -/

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
    ∃ (patch : Finset (Eisenstein × ZMod 6))
      (b : Fin (s * k) → Eisenstein × ZMod 6),
      IsHexPatch patch ∧
      (Function.Injective fun i => (b i).1) ∧
      (∀ i, b i ∈ patch ∧ stdRev (b i) ∉ patch) ∧
      (∀ x ∈ patch, stdRev x ∉ patch → ∃ i, b i = x) ∧
      (∀ i j : Fin (s * k), j.val = (i.val + 1) % (s * k) →
        (b j).1 = (b i).1 + Eisenstein.rot (b i).2) ∧
      ∀ i : Fin (s * k), (b i).2 = (jf k s (i.val : ZMod (s * k)) : ZMod 6) := by
  have hk0 : 0 < k := by omega
  have hval : ∀ i : Fin (s * k), ((i.val : ZMod (s * k))).val = i.val := fun i =>
    ZMod.val_natCast_of_lt i.isLt
  rcases hs with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · refine ⟨triPatchDarts k, triPatchBdyFun k, ?_, triPatch_tail_inj k,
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
    refine ⟨rhPatch k, fun i => rhBdyFun k (σ i), rhPatch_hex k,
      (rhBdy_tail_inj k).comp hσinj, fun i => rhBdy_mem k _, ?_, ?_, ?_⟩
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
noncomputable def tilingEmbedded {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) :
    EmbeddedDiskTopology 0 0 :=
  diskOf m W T 0 0 (rotationTransitive m W T 0 0) gluedSimple (defectSum degrees)
    (localAngle degrees) linkLengths
noncomputable def tilingDisk [ErdosOler.M1.Cert] {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) :
    ReducedDisk (Fin W.n) (FaceDart T.F) := by
  classical
  let E := tilingEmbedded W T
  let R := close1_build_geometricDiskData (f1_build_planarDiskRealization E)
  exact ⟨R.1, R.2.2.2.2⟩
lemma disk_of_tiling [ErdosOler.M1.Cert] {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) :
    let S := tilingDisk W T
    ∃ f : Fin W.n → S.G.phys.GluedV,
      S.excess = ∑ x : Fin W.n, max (((faceDeg W T x +
          ∑ i : ZMod m with W.c (i + 1) = x, (3 + W.turn i) : ℕ) : ℤ) - 6) 0 ∧
      (∀ x, S.G.toPlaneTriangulation.tri.deg (f x) =
          faceDeg W T x + ∑ i : ZMod m with W.c (i + 1) = x, (3 + W.turn i)) ∧
      (∀ y, S.G.toPlaneTriangulation.tri.deg y ≠ 6 → ∃ x, y = f x) ∧
      (∀ a b, S.G.toPlaneTriangulation.tri.Adj (f a) (f b) ↔
          (∃ d : FaceDart T.F, dartTail d = a ∧ dartHead d = b) ∨
            ∃ d : FaceDart T.F, dartTail d = b ∧ dartHead d = a) := by
  classical
  intro S
  have h := rotationTransitive m W T 0 0
  have face : ∀ d : FaceDart T.F, S.G.toPlaneTriangulation.tri.Adj
      (((seamOf W T 0 0).toDelaunaySeamData.phys).embedV (dartTail d))
      (((seamOf W T 0 0).toDelaunaySeamData.phys).embedV (dartHead d)) := fun d =>
    ⟨Sum.inl d, rfl, head_inl W T 0 0 h d⟩
  refine ⟨fun x => ((seamOf W T 0 0).toDelaunaySeamData.phys).embedV x, ?_,
    fun x => deg_embedV W T 0 0 degrees h x, fun y hy => ?_,
    fun a b => ⟨fun hab => edg_of_adj W T 0 0 h hab, ?_⟩⟩
  · change ∑ v ∈ coreVOf W T 0 0, max ((gt W T 0 0 h).defect v) 0 = _
    rw [coreV_eq_image W T 0 0,
      Finset.sum_image fun u _ v _ huv => embedV_injective' W T 0 0 huv]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold DartTriangulation.defect
    rw [deg_embedV W T 0 0 degrees h x]
  · have : y ∈ coreVOf W T 0 0 := by
      by_contra hc
      have h0 := S.G.toPlaneTriangulation.ext.regular_outside_core y hc
      unfold DartTriangulation.defect at h0
      omega
    rw [coreV_eq_image W T 0 0] at this
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp this
    exact ⟨x, rfl⟩
  · rintro (⟨d, rfl, rfl⟩ | ⟨d, rfl, rfl⟩)
    · exact face d
    · exact (toPlaneMap S.G.toPlaneTriangulation).adj_symm (face d)
theorem back [ErdosOler.M1.Cert] {k n s : ℕ} [NeZero (s * k)] {q : Fin n → ℂ} {c : ZMod (s * k) → Fin n} {r : ℂ}
    {o : ZMod (s * k) → ℂ} {u : ZMod (s * k) → ℝ} {F : Finset (Fin n × Fin n × Fin n)}
    (hData : Data k n s q c r o u F) :
    ∃ (W : Walls (s * k)) (T : Tiling W) (f : Fin n → (tilingDisk W T).G.phys.GluedV),
      let S := tilingDisk W T
      let N := fun x y => #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]}
      let w := fun v => #{t ∈ F | v = t.1 ∨ v = t.2.1 ∨ v = t.2.2} +
        ∑ i with c (i + 1) = v, (3 + (jf k s (i + 1) + 6 - jf k s i) % 6)
      S.excess = ((∑ v, (w v - 6) : ℕ) : ℤ) ∧
      (∀ v, S.G.toPlaneTriangulation.tri.deg (f v) = w v) ∧
      (∀ y, S.G.toPlaneTriangulation.tri.deg y ≠ 6 → ∃ v, y = f v) ∧
      (∀ v x, S.G.toPlaneTriangulation.tri.Adj (f v) (f x) ↔ 0 < N v x + N x v) := by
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
  obtain ⟨patch, b, hex, binj, bmem, bsurj, bnext, bdir⟩ :=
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
      hR := fun _ hV' he' _ => radius_lt_one hQinj hV hV' hcirc he'
      p := p, patchDarts := patch, patch_hex := hex
      p_tail_inj := fun i j h => ZMod.val_injective _ (congrArg Fin.val (binj h))
      p_mem := fun i => bmem _
      p_surj := fun x hx hx' => by
        obtain ⟨t, ht⟩ := bsurj x hx hx'
        refine ⟨(t.val : ZMod (s * k)), ?_⟩
        have : (t.val : ZMod (s * k)).val = t.val := ZMod.val_natCast_of_lt t.isLt
        simp only [hp, this, Fin.eta]
        exact ht
      p_next := fun i => bnext _ _ (hnext i)
      turn := turn, turn_le := turn_le, p_turn := p_turn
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
      hused := hused', hcard := hcard }
  have arc : ∀ a b : Fin n, (∃ d : FaceDart T.F, dartTail d = a ∧ dartHead d = b) ↔
      0 < #{t ∈ F | (a, b) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} := by
    intro a b
    rw [Finset.card_pos]
    constructor
    · rintro ⟨⟨t, i⟩, rfl, rfl⟩
      refine ⟨t.1, Finset.mem_filter.mpr ⟨t.2, ?_⟩⟩
      fin_cases i <;> simp [dartTail, dartHead]
    · rintro ⟨t, ht⟩
      obtain ⟨hm, h⟩ := Finset.mem_filter.mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨(⟨t, hm⟩, 0), rfl, rfl⟩, ⟨(⟨t, hm⟩, 1), rfl, rfl⟩, ⟨(⟨t, hm⟩, 2), rfl, rfl⟩]
  obtain ⟨f, hex, hdeg, hout, hadj⟩ := disk_of_tiling W T
  have hfd : ∀ x : Fin n, faceDeg W T x =
      #{t ∈ F | x = t.1 ∨ x = t.2.1 ∨ x = t.2.2} := fun x => card_darts_at hV x
  have hw : ∀ x : Fin n, faceDeg W T x + ∑ i : ZMod (s * k) with c (i + 1) = x, (3 + turn i) =
      #{t ∈ F | x = t.1 ∨ x = t.2.1 ∨ x = t.2.2} +
        ∑ i with c (i + 1) = x, (3 + (jf k s (i + 1) + 6 - jf k s i) % 6) := fun x => by
    rw [hfd x]
  refine ⟨W, T, f, ?_, fun v => (hdeg v).trans (hw v), hout, fun v x => ?_⟩
  · refine hex.trans ?_
    change ∑ x : Fin n, max (((faceDeg W T x +
      ∑ i : ZMod (s * k) with c (i + 1) = x, (3 + turn i) : ℕ) : ℤ) - 6) 0 = _
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    simp only [hfd x, hturndef, hdirdef]
    omega
  · rw [hadj, arc, arc]
    dsimp only
    omega
end ErdosOler.Split
end

/-! ## One positive and one negative point -/

section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M3
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {M : PlaneMap V D}
theorem signed_one (B : PlaneMap.WeightBudget M) (I N : V → Prop) [DecidablePred I]
    [DecidablePred N] (hdisj : ∀ v, I v → ¬ N v) (hadj : ∀ d, I (M.tail d) → ¬ N (M.head d)) (d₀ : D)
    (hI : ∀ d, I (M.tail d) → I (M.head d) → ¬ I (M.opp d) → ¬ I (M.opp (M.rev d)) →
      d = d₀ ∨ d = M.rev d₀)
    (hN : ∀ d, N (M.opp d) → N (M.opp (M.rev d)) → ¬ N (M.tail d) → ¬ N (M.head d) →
      d = d₀ ∨ d = M.rev d₀) :
    ∑ v ∈ M.coreV, (if I v then 1 else if N v then -1 else 0) * M.defect v ≤ 3 := by
  let a : V → ℝ := fun v => if I v then 1 else if N v then -1 else 0
  have ha : ∀ v, (I v ∧ ¬ N v ∧ a v = 1) ∨ (¬ I v ∧ N v ∧ a v = -1) ∨ (¬ I v ∧ ¬ N v ∧ a v = 0) :=
    fun v => by
      by_cases h1 : I v
      · exact Or.inl ⟨h1, hdisj v h1, if_pos h1⟩
      · by_cases h2 : N v
        · exact Or.inr (Or.inl ⟨h1, h2, by simp only [a]; rw [if_neg h1, if_pos h2]⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, by simp only [a]; rw [if_neg h1, if_neg h2]⟩)
  have hadj' : ∀ d, N (M.tail d) → ¬ I (M.head d) := fun d h h' =>
    hadj (M.rev d) h' (by rwa [M.head_rev])
  have t1 : ∀ d, I (M.tail d) → ¬ N (M.opp d) := fun d h h' => by
    have := hadj' (M.fnext (M.fnext d)) h'
    rw [M.head_fnext_sq] at this; exact this h
  have t2 : ∀ d, I (M.head d) → ¬ N (M.opp d) := fun d h h' => by
    have := hadj (M.fnext d) (by rwa [M.tail_fnext_eq_head])
    rw [M.head_fnext] at this; exact this h'
  have key := B.sigma_lt_with_failures a {d₀, M.rev d₀}
    (fun d hd => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      rcases hd with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (M.rev_rev _))
    (fun d => by
      unfold PlaneMap.qDart
      have h1 := t1 d
      have h2 := t2 d
      rcases ha (M.tail d) with ⟨x, x', h⟩ | ⟨x, x', h⟩ | ⟨x, x', h⟩ <;>
      rcases ha (M.head d) with ⟨y, y', h'⟩ | ⟨y, y', h'⟩ | ⟨y, y', h'⟩ <;>
      rcases ha (M.opp d) with ⟨z, z', h''⟩ | ⟨z, z', h''⟩ | ⟨z, z', h''⟩ <;>
      rw [h, h', h''] <;> first | (norm_num; done) | exact (h1 x z').elim | exact (h2 y z').elim)
    (fun d hd => by
      unfold PlaneMap.edgeTest
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      have h1 := t1 d
      have h2 := t2 d
      have h3 := t2 (M.rev d)
      have h4 := t1 (M.rev d)
      rw [M.head_rev] at h3
      change I (M.head d) → _ at h4
      have h5 := fun a b c e => hd (hI d a b c e)
      have h6 := fun a b c e => hd (hN d a b c e)
      rcases ha (M.tail d) with ⟨x, x', h⟩ | ⟨x, x', h⟩ | ⟨x, x', h⟩ <;>
      rcases ha (M.head d) with ⟨y, y', h'⟩ | ⟨y, y', h'⟩ | ⟨y, y', h'⟩ <;>
      rcases ha (M.opp d) with ⟨z, z', h''⟩ | ⟨z, z', h''⟩ | ⟨z, z', h''⟩ <;>
      rcases ha (M.opp (M.rev d)) with ⟨w, w', k⟩ | ⟨w, w', k⟩ | ⟨w, w', k⟩ <;>
      rw [h, h', h'', k] <;> first
        | (norm_num; done)
        | exact (h1 x z').elim
        | exact (h2 y z').elim
        | exact (h3 x w').elim
        | exact (h4 y w').elim
        | exact (h5 x y z w).elim
        | exact (h6 z' w' x' y').elim)
    (fun d => by
      rcases ha (M.tail d) with ⟨x, x', h⟩ | ⟨x, x', h⟩ | ⟨x, x', h⟩ <;>
      rcases ha (M.head d) with ⟨y, y', h'⟩ | ⟨y, y', h'⟩ | ⟨y, y', h'⟩ <;>
      rw [h, h'] <;> first | (norm_num; done) | exact (hadj d x y').elim)
  have hc : (({d₀, M.rev d₀} : Finset D).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  have hs : ∑ v ∈ M.coreV, a v * (M.defect v : ℝ) =
      ((∑ v ∈ M.coreV, (if I v then 1 else if N v then -1 else 0) * M.defect v : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hs] at key
  generalize ∑ v ∈ M.coreV, (if I v then 1 else if N v then -1 else 0) * M.defect v = S at key ⊢
  have : (60 * S : ℝ) < 230 := by linarith
  have : 60 * S < 230 := by exact_mod_cast this
  omega
end ErdosOler.Structure
end
section
namespace ErdosOler.M4
namespace Eisenstein
instance : Zero Eisenstein := ⟨⟨0, 0⟩⟩
instance : One Eisenstein := ⟨⟨1, 0⟩⟩
instance : Add Eisenstein := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
instance : Neg Eisenstein := ⟨fun u => ⟨-u.re, -u.im⟩⟩
instance : Sub Eisenstein := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩
instance : Mul Eisenstein :=
  ⟨fun u v => ⟨u.re * v.re - u.im * v.im, u.re * v.im + u.im * v.re + u.im * v.im⟩⟩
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
end Eisenstein
end ErdosOler.M4
end
section
namespace ErdosOler.M4
namespace DartTriangulation
variable {V D : Type*} (T : DartTriangulation V D)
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
@[simp] lemma head_fnext_sq (d : D) : T.head (T.fnext (T.fnext d)) = T.tail d := by
  rw [← T.tail_fnext_eq_head, T.fnext_cube]
lemma deg_pos (v : V) : 0 < T.deg v := by
  rcases T.nonempty_fiber v with ⟨d, hd⟩
  exact Finset.card_pos.mpr ⟨d, (T.mem_dartFiber).mpr hd⟩
end DartTriangulation
instance (R : ℕ) : DecidablePred (isStdTriangleDart R) := by
  intro p; unfold isStdTriangleDart; infer_instance
end ErdosOler.M4
end
section
namespace ErdosOler.M2
open scoped BigOperators
open ErdosOler.M4
instance {V_phys D_phys : Type*}
    [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
    (P : PhysicalDisk V_phys D_phys) : DecidablePred P.isBdy := P.decIsBdy
namespace PhysicalDisk
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  (P : PhysicalDisk V_phys D_phys)
end PhysicalDisk
end ErdosOler.M2
end
section
namespace ErdosOler.Close1
open scoped BigOperators
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M3 ErdosOler.M3.PlaneMap ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1B
instance (m : ℕ) : DecidableEq (Tri m) :=
  inferInstanceAs (DecidableEq (Fin m × Fin m × Fin m))
end ErdosOler.Close1
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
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
section Geodesic
variable {V D : Type*} (T : DartTriangulation V D)
variable {T}
end Geodesic
end ErdosOler.Structure
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Close1B ErdosOler.Foundations.F1
open ErdosOler.Structure
namespace Walls
variable {m : ℕ} [NeZero m] (W : Walls m)
end Walls
end ErdosOler.Disk
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4 ErdosOler.Close1 ErdosOler.Foundations.F1 ErdosOler.Structure
namespace Walls
variable {m : ℕ} [NeZero m] (W : Walls m)
end Walls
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
end ErdosOler.Disk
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
namespace ErdosOler.M4
namespace DartTriangulation
variable {V D : Type*} (T : DartTriangulation V D)
def IsFacialTriple (u v w : V) : Prop :=
  ∃ d : D, T.tail d = u ∧ T.tail (T.fnext d) = v ∧ T.tail (T.fnext (T.fnext d)) = w
def AllThreeCyclesFacial : Prop :=
  ∀ u v w : V, T.Adj u v → T.Adj v w → T.Adj w u →
    T.IsFacialTriple u v w ∨ T.IsFacialTriple u w v
end DartTriangulation
end ErdosOler.M4
end
section
namespace ErdosOler.M1
open Real Set
namespace ValidTri
end ValidTri
end ErdosOler.M1
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Geodesic
variable {V D : Type*} (T : DartTriangulation V D)
lemma head_vrot (d : D) : T.head (T.vrot d) = T.head (T.fnext d) := by
  rw [T.vrot_apply, T.head_rev, T.fnext_symm_eq, T.tail_fnext_eq_head]
variable {T}
end Geodesic
end ErdosOler.Structure
end
section
namespace ErdosOler.Disk
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4 ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Foundations.F1
open ErdosOler.Structure
section
variable {m : ℕ} [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
end
def FullSimple : Prop := ∀ (m : ℕ) [NeZero m] (W : Walls m) (T : Tiling W) (k : ℕ) (ℓ : ℝ)
  (h : Rot W T k ℓ), (gt W T k ℓ h).NoParallelEdges ∧ (∀ v, 4 ≤ (gt W T k ℓ h).deg v) ∧
    (gt W T k ℓ h).AllThreeCyclesFacial
end ErdosOler.Disk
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
lemma adj_ne {u v : (((seamOf W T k ℓ).toDelaunaySeamData.phys)).GluedV} (hadj : (gt W T k ℓ h).Adj u v) : u ≠ v := by
  obtain ⟨d, h1, h2⟩ := hadj
  rintro rfl
  rcases d with d | x
  · exact (face_ne W T d).1
      (embedV_inj W T k ℓ (h1.trans (h2.symm.trans (head_inl W T k ℓ h d))))
  · have h3 := head_inr W T k ℓ h x
    rw [h2, ← h1] at h3
    exact add_rot_ne _ _ (Option.some.inj h3).symm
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
theorem fullSimple (hG : Degrees) : FullSimple := by
  intro m _ W T k ℓ h
  exact ⟨no_parallel W T k ℓ h, four_le_deg W T k ℓ h hG, three_cycles W T k ℓ h⟩
end ErdosOler.Disk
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
end Pair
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
/-- The point of degree eight has a neighbour of degree five. -/
theorem adj_tiling {X A B : Fin W.n} (hAB : A ≠ B)
    (dX : (gt W T k ℓ h).deg (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV X) = 8)
    (dA : (gt W T k ℓ h).deg (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV A) = 5)
    (dB : (gt W T k ℓ h).deg (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV B) = 5)
    (reg : ∀ v, v ≠ ((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV X →
      v ≠ ((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV A →
      v ≠ ((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV B → (gt W T k ℓ h).deg v = 6)
    (hS : (gt W T k ℓ h).NoParallelEdges ∧ (∀ v, 4 ≤ (gt W T k ℓ h).deg v) ∧
      (gt W T k ℓ h).AllThreeCyclesFacial)
    (M : ErdosOler.M3.PlaneMap ((seamOf W T k ℓ).toDelaunaySeamData.phys).GluedV
      ((seamOf W T k ℓ).toDelaunaySeamData.phys).GluedD)
    (Mt : ∀ d, M.tail d = (gt W T k ℓ h).tail d) (Mr : ∀ d, M.rev d = (gt W T k ℓ h).rev d)
    (Mf : ∀ d, M.fnext d = (gt W T k ℓ h).fnext d) (Md : ∀ v, M.deg v = (gt W T k ℓ h).deg v)
    (budget : ErdosOler.M3.PlaneMap.WeightBudget M) :
    (gt W T k ℓ h).Adj (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV X)
        (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV A) ∨
      (gt W T k ℓ h).Adj (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV X)
        (((seamOf W T k ℓ).toDelaunaySeamData.phys).embedV B) := by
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
  have h5 : ∀ v, 5 ≤ (gt W T k ℓ h).deg v := fun v => by
    by_cases h1 : v = e X
    · rw [h1]; exact le_of_le_of_eq (by norm_num) dX.symm
    by_cases h2 : v = e A
    · rw [h2]; exact dA.symm.le
    by_cases h3 : v = e B
    · rw [h3]; exact dB.symm.le
    rw [reg v h1 h2 h3]; norm_num
  change (gt W T k ℓ h).Adj (e X) (e A) ∨ (gt W T k ℓ h).Adj (e X) (e B)
  by_contra hn
  push Not at hn
  have Mh : ∀ d, M.head d = (gt W T k ℓ h).head d := fun d =>
    (Mt _).trans (congrArg (gt W T k ℓ h).tail (Mr d))
  have Mo : ∀ d, M.opp d = (gt W T k ℓ h).tail
      ((gt W T k ℓ h).fnext ((gt W T k ℓ h).fnext d)) := fun d =>
    (Mt _).trans (congrArg (gt W T k ℓ h).tail ((Mf _).trans
      (congrArg (gt W T k ℓ h).fnext (Mf d))))
  obtain ⟨d₀, hd₀⟩ := two_neg (B := e B) hS.1 hS.2.2 h5 dA
  have nXA : e X ≠ e A := fun h => XA (einj h)
  have nXB : e X ≠ e B := fun h => XB (einj h)
  have nAB : e A ≠ e B := fun h => hAB (einj h)
  have key := ErdosOler.Structure.signed_one budget (fun v => v = e X)
    (fun v => v = e A ∨ v = e B)
    (by rintro v rfl (h | h); exacts [nXA h, nXB h])
    (by
      rintro d h1 (h2 | h2)
      · exact hn.1 ⟨d, (Mt d).symm.trans h1, (Mh d).symm.trans h2⟩
      · exact hn.2 ⟨d, (Mt d).symm.trans h1, (Mh d).symm.trans h2⟩) d₀
    (fun d h1 h2 _ _ => (no_loops W T k ℓ h d
      ((Mt d).symm.trans (h1.trans (h2.symm.trans (Mh d))))).elim)
    (fun d h1 h2 _ _ => by
      rw [Mo] at h1 h2
      rw [Mr] at h2 ⊢
      exact hd₀ d h1 h2)
  have dX' : M.defect (e X) = 2 := by
    change (M.deg (e X) : ℤ) - 6 = 2; rw [(Md _).trans dX]; norm_num
  have dA' : M.defect (e A) = -1 := by
    change (M.deg (e A) : ℤ) - 6 = -1; rw [(Md _).trans dA]; norm_num
  have dB' : M.defect (e B) = -1 := by
    change (M.deg (e B) : ℤ) - 6 = -1; rw [(Md _).trans dB]; norm_num
  have core : ∀ v, M.defect v ≠ 0 → v ∈ M.coreV := fun v hv =>
    Classical.byContradiction fun hn => hv (M.regular_outside_core v hn)
  have sub : ({e X, e A, e B} : Finset P.GluedV) ⊆ M.coreV := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact core _ (by rw [dX']; decide)
    · exact core _ (by rw [dA']; decide)
    · exact core _ (by rw [dB']; decide)
  rw [← Finset.sum_subset sub fun v _ hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rw [if_neg hv.1, if_neg (not_or.mpr ⟨hv.2.1, hv.2.2⟩), zero_mul],
    Finset.sum_insert (by simp [nXA, nXB]), Finset.sum_insert (by simp [nAB]),
    Finset.sum_singleton, if_pos rfl, if_neg nXA.symm, if_pos (Or.inl rfl), if_neg nXB.symm,
    if_pos (Or.inr rfl), dX', dA', dB'] at key
  norm_num at key
-- from one edge of the fan to the whole fan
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
end ErdosOler.Split
end
section
namespace ErdosOler.Split
open scoped BigOperators
open Finset OMA.S_wp_erdos_oler_conjecture
open ErdosOler.M1 ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
open ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Close1B ErdosOler.Foundations.F1
open ErdosOler.Structure ErdosOler.Disk
set_option maxHeartbeats 1600000 in
theorem edgeBack [ErdosOler.M1.Cert] {k n s : ℕ} [NeZero (s * k)] {q : Fin n → ℂ} {c : ZMod (s * k) → Fin n} {r : ℂ}
    {o : ZMod (s * k) → ℂ} {u : ZMod (s * k) → ℝ} {F : Finset (Fin n × Fin n × Fin n)}
    (hData : Data k n s q c r o u F) :
      let w := fun v => #{t ∈ F | v = t.1 ∨ v = t.2.1 ∨ v = t.2.2} +
        ∑ i with c (i + 1) = v, (3 + (jf k s (i + 1) + 6 - jf k s i) % 6);
      #{v|w v=8}=1 → #{v|w v=5}=2 → #{v|w v≠6}=3 →
      let G x y z := (x, y, z) ∈ F ∨ (y, z, x) ∈ F ∨ (z, x, y) ∈ F
      ∃ x a y, w x = 8 ∧ w a = 5 ∧ (G x a y ∨ G a x y) := by
  intro w eight five rare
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
  obtain ⟨patch, b, hex, binj, bmem, bsurj, bnext, bdir⟩ :=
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
      hR := fun _ hV' he' _ => radius_lt_one hQinj hV hV' hcirc he'
      p := p, patchDarts := patch, patch_hex := hex
      p_tail_inj := fun i j h => ZMod.val_injective _ (congrArg Fin.val (binj h))
      p_mem := fun i => bmem _
      p_surj := fun x hx hx' => by
        obtain ⟨t, ht⟩ := bsurj x hx hx'
        refine ⟨(t.val : ZMod (s * k)), ?_⟩
        have : (t.val : ZMod (s * k)).val = t.val := ZMod.val_natCast_of_lt t.isLt
        simp only [hp, this, Fin.eta]
        exact ht
      p_next := fun i => bnext _ _ (hnext i)
      turn := turn, turn_le := turn_le, p_turn := p_turn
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
      hused := hused', hcard := hcard }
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
  have reg (v) (hv : v ∉ N) : G.defect v = 0 := by
    have h : G.deg v = 6 := (degrees _ W T 0 0 rot).2.2.1 v hv
    simp [DartTriangulation.defect,h]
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
  have hedge := adj_tiling W T 0 0 rot (X := X) (A := A) (B := B) hAB
    ((dv X).trans wX) ((dv A).trans wA) ((dv B).trans wB) reg6 (fullSimple degrees _ W T 0 0 rot)
    (toPlaneMap (tilingDisk W T).G.toPlaneTriangulation) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (tilingDisk W T).B
  have fin : ∀ a, w a = 5 → G.Adj (f X) (f a) → ∃ x a y, w x = 8 ∧ w a = 5 ∧
      (((x, a, y) ∈ F ∨ (a, y, x) ∈ F ∨ (y, x, a) ∈ F) ∨
        ((a, x, y) ∈ F ∨ (x, y, a) ∈ F ∨ (y, a, x) ∈ F)) := fun a ha h => by
    rcases edg_of_adj W T 0 0 rot h with ⟨d, h1, h2⟩ | ⟨d, h1, h2⟩
    · exact ⟨X, a, dartOpp d, wX, ha, Or.inl (gdart.mpr ⟨d, h1, h2, rfl⟩)⟩
    · exact ⟨X, a, dartOpp d, wX, ha, Or.inr (gdart.mpr ⟨d, h1, h2, rfl⟩)⟩
  exact hedge.elim (fin A wA) (fin B wB)
end ErdosOler.Split
end
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro k n s inst q c r o u F D T j e N M h l w a G ⟨eight,five,rare,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,cover,euler⟩ ⟨p,cert⟩
  classical
  let _ : ErdosOler.M1.Cert :=
    { pen := p
      bound := fun T => (cert T.z T.x T.y T.γ T.α T.β
        ⟨⟨T.hz,T.hγ_pos,T.hcos_γ,T.hcirc_γ⟩,⟨T.hx,T.hα_pos,T.hcos_α,T.hcirc_α⟩,
          ⟨T.hy,T.hβ_pos,T.hcos_β,T.hcirc_β⟩,by linarith [T.hsum]⟩).1
      pair := fun T S hz hs => by
        rw [← hz]
        refine (cert T.z T.x T.y T.γ T.α T.β
          ⟨⟨T.hz,T.hγ_pos,T.hcos_γ,T.hcirc_γ⟩,⟨T.hx,T.hα_pos,T.hcos_α,T.hcirc_α⟩,
            ⟨T.hy,T.hβ_pos,T.hcos_β,T.hcirc_β⟩,by linarith [T.hsum]⟩).2.1
          S.x S.y S.α S.β S.γ ?_ hs
        rw [hz]
        exact ⟨⟨S.hx,S.hα_pos,S.hcos_α,S.hcirc_α⟩,⟨S.hy,S.hβ_pos,S.hcos_β,S.hcirc_β⟩,
          ⟨S.hz,S.hγ_pos,S.hcos_γ,S.hcirc_γ⟩,S.hsum⟩
      face := fun T i j l hi hj hl => (cert T.x T.y T.z T.α T.β T.γ
        ⟨⟨T.hx,T.hα_pos,T.hcos_α,T.hcirc_α⟩,⟨T.hy,T.hβ_pos,T.hcos_β,T.hcirc_β⟩,
          ⟨T.hz,T.hγ_pos,T.hcos_γ,T.hcirc_γ⟩,T.hsum⟩).2.2 i j l hi hj hl }
  have hused : ∀ v, ∃ t ∈ F, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro v
    obtain ⟨x, y, h | h | h⟩ := cover v
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr (Or.inr rfl)⟩
    · exact ⟨_, h, Or.inr (Or.inl rfl)⟩
  exact ErdosOler.Split.edgeBack (show ErdosOler.Split.Data k n s q c r o u F from
    ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,hused,euler⟩) eight five rare
