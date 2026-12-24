import OMAReductions.R_opg_erdos_szekeres_conjecture_R1_H2_R1
import Mathlib

/-!
Proves `opg-erdos-szekeres-conjecture.R1.H2.R1.H2` (Makai; Kalbfleisch, Kalbfleisch, and Stanton,
1970): every set of nine points in the plane in general position with pairwise distinct first
coordinates contains five points in convex position.

Sorting the nine points by first coordinate yields `p : Fin 9 → E2` with strictly increasing first
coordinates. For any four sorted points, the orientation signs obey monotone signotope identities
expressed as polynomial identities in `orient`. Any five sorted points whose signs match a 5-cup,
a 5-cap, a 4-cup together with an interior point above its chord, or a 4-cap together with an
interior point below its chord form a convex pentagon, verified via separating half-planes. A
finite resolution refutation over the 84 ordered triples shows that no nine-point signotope avoids
all eight convex pentagon patterns.
-/

open OMA.S_opg_erdos_szekeres_conjecture

namespace OMA.P_opg_erdos_szekeres_conjecture_R1_H2_R1_H2

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Twice the signed area of triangle `a b c`. -/
def orient (a b c : E2) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma collinear_of_orient_eq_zero {a b c : E2} (hab : a ≠ b) (h : orient a b c = 0) :
    Collinear ℝ ({a, b, c} : Set E2) := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  refine ⟨b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hab
    ext i
    fin_cases i
    · simp; linarith [hcon.1]
    · simp; linarith [hcon.2]
  rcases hp with hp | hp | hp <;> rw [hp]
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · unfold orient at h
    rcases hne with h0 | h1
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i; fin_cases i
      · simp; field_simp; ring
      · simp; field_simp; linear_combination h
    · refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i; fin_cases i
      · simp; field_simp; linear_combination -h
      · simp; field_simp; ring

private lemma orient_affine (a b x y : E2) (s t : ℝ) (hst : s + t = 1) :
    orient a b (s • x + t • y) = s * orient a b x + t * orient a b y := by
  have ht : t = 1 - s := by linarith
  subst ht
  simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma convex_halfplane (a b : E2) : Convex ℝ {q : E2 | 0 ≤ orient a b q} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [orient_affine a b x y s t hst]
  exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)

private lemma orient_self_left (a b : E2) : orient a b a = 0 := by unfold orient; ring
private lemma orient_self_right (a b : E2) : orient a b b = 0 := by unfold orient; ring
private lemma orient_self_mid (a b : E2) : orient a a b = 0 := by unfold orient; ring

private lemma ne_of_orient_pos {a b c : E2} (h : 0 < orient a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; rw [orient_self_mid] at h; exact lt_irrefl 0 h
  · rintro rfl; rw [orient_self_right] at h; exact lt_irrefl 0 h
  · rintro rfl; rw [orient_self_left] at h; exact lt_irrefl 0 h

private lemma sep_vertex {p a b c d : E2}
    (hc : 0 ≤ orient a b c) (hd : 0 ≤ orient a b d) (hp : orient a b p < 0) :
    p ∉ convexHull ℝ ({a, b, c, d} : Set E2) := by
  intro hin
  have hsub : ({a, b, c, d} : Set E2) ⊆ {q | 0 ≤ orient a b q} := by
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    simp only [Set.mem_ofPred_eq]
    rcases hq with rfl | rfl | rfl | rfl
    · simp [orient_self_left]
    · simp [orient_self_right]
    · exact hc
    · exact hd
  have hp' : 0 ≤ orient a b p := convexHull_min hsub (convex_halfplane a b) hin
  linarith

private lemma erase5_set {S : Finset E2} {p a b c d : E2}
    (hS : S = {p, a, b, c, d}) (ha : p ≠ a) (hb : p ≠ b) (hc : p ≠ c) (hd : p ≠ d) :
    (↑(S.erase p) : Set E2) = {a, b, c, d} := by
  subst hS
  rw [Finset.erase_insert (by simp [ha, hb, hc, hd])]
  simp

private lemma convex5_of_ccw {q0 q1 q2 q3 q4 : E2}
    (h012 : 0 < orient q0 q1 q2) (h013 : 0 < orient q0 q1 q3) (h014 : 0 < orient q0 q1 q4)
    (h023 : 0 < orient q0 q2 q3) (h024 : 0 < orient q0 q2 q4) (h034 : 0 < orient q0 q3 q4)
    (h123 : 0 < orient q1 q2 q3) (h124 : 0 < orient q1 q2 q4) (h134 : 0 < orient q1 q3 q4)
    (h234 : 0 < orient q2 q3 q4) :
    ({q0, q1, q2, q3, q4} : Finset E2).card = 5 ∧ InConvexPosition ({q0, q1, q2, q3, q4} : Finset E2) := by
  have ⟨h01, h12, h02⟩ := ne_of_orient_pos h012
  have ⟨_, h13, h03⟩ := ne_of_orient_pos h013
  have ⟨_, h14, h04⟩ := ne_of_orient_pos h014
  have ⟨_, h23, _⟩ := ne_of_orient_pos h023
  have ⟨_, h24, _⟩ := ne_of_orient_pos h024
  have ⟨_, h34, _⟩ := ne_of_orient_pos h034
  refine ⟨?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h04]),
      Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_pair h34]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp | hp | hp | hp <;> rw [hp]
    · rw [erase5_set (by ext x; simp; tauto) h04 h01 h02 h03]
      exact sep_vertex
        (by rw [show orient q4 q1 q2 = orient q1 q2 q4 by unfold orient; ring]; exact h124.le)
        (by rw [show orient q4 q1 q3 = orient q1 q3 q4 by unfold orient; ring]; exact h134.le)
        (by rw [show orient q4 q1 q0 = -orient q0 q1 q4 by unfold orient; ring]; linarith)
    · rw [erase5_set (by ext x; simp; tauto) h01.symm h12 h13 h14]
      exact sep_vertex h023.le h024.le
        (by rw [show orient q0 q2 q1 = -orient q0 q1 q2 by unfold orient; ring]; linarith)
    · rw [erase5_set (by ext x; simp; tauto) h12.symm h23 h24 h02.symm]
      exact sep_vertex h134.le
        (by rw [show orient q1 q3 q0 = orient q0 q1 q3 by unfold orient; ring]; exact h013.le)
        (by rw [show orient q1 q3 q2 = -orient q1 q2 q3 by unfold orient; ring]; linarith)
    · rw [erase5_set (by ext x; simp; tauto) h23.symm h34 h03.symm h13.symm]
      exact sep_vertex
        (by rw [show orient q2 q4 q0 = orient q0 q2 q4 by unfold orient; ring]; exact h024.le)
        (by rw [show orient q2 q4 q1 = orient q1 q2 q4 by unfold orient; ring]; exact h124.le)
        (by rw [show orient q2 q4 q3 = -orient q2 q3 q4 by unfold orient; ring]; linarith)
    · rw [erase5_set (by ext x; simp; tauto) h34.symm h04.symm h14.symm h24.symm]
      exact sep_vertex
        (by rw [show orient q3 q0 q1 = orient q0 q1 q3 by unfold orient; ring]; exact h013.le)
        (by rw [show orient q3 q0 q2 = orient q0 q2 q3 by unfold orient; ring]; exact h023.le)
        (by rw [show orient q3 q0 q4 = -orient q0 q3 q4 by unfold orient; ring]; linarith)

private lemma convex5_of_cw {q0 q1 q2 q3 q4 : E2}
    (h012 : orient q0 q1 q2 < 0) (h013 : orient q0 q1 q3 < 0) (h014 : orient q0 q1 q4 < 0)
    (h023 : orient q0 q2 q3 < 0) (h024 : orient q0 q2 q4 < 0) (h034 : orient q0 q3 q4 < 0)
    (h123 : orient q1 q2 q3 < 0) (h124 : orient q1 q2 q4 < 0) (h134 : orient q1 q3 q4 < 0)
    (h234 : orient q2 q3 q4 < 0) :
    ({q0, q1, q2, q3, q4} : Finset E2).card = 5 ∧ InConvexPosition ({q0, q1, q2, q3, q4} : Finset E2) := by
  have heq : ({q0, q4, q3, q2, q1} : Finset E2) = {q0, q1, q2, q3, q4} := by
    ext x; simp; tauto
  rw [← heq]
  exact convex5_of_ccw
    (by rw [show orient q0 q4 q3 = -orient q0 q3 q4 by unfold orient; ring]; linarith)
    (by rw [show orient q0 q4 q2 = -orient q0 q2 q4 by unfold orient; ring]; linarith)
    (by rw [show orient q0 q4 q1 = -orient q0 q1 q4 by unfold orient; ring]; linarith)
    (by rw [show orient q0 q3 q2 = -orient q0 q2 q3 by unfold orient; ring]; linarith)
    (by rw [show orient q0 q3 q1 = -orient q0 q1 q3 by unfold orient; ring]; linarith)
    (by rw [show orient q0 q2 q1 = -orient q0 q1 q2 by unfold orient; ring]; linarith)
    (by rw [show orient q4 q3 q2 = -orient q2 q3 q4 by unfold orient; ring]; linarith)
    (by rw [show orient q4 q3 q1 = -orient q1 q3 q4 by unfold orient; ring]; linarith)
    (by rw [show orient q4 q2 q1 = -orient q1 q2 q4 by unfold orient; ring]; linarith)
    (by rw [show orient q3 q2 q1 = -orient q1 q2 q3 by unfold orient; ring]; linarith)

-- Exact polynomial identities for four x-ordered points
private lemma id_A (a b c d : E2) :
    (c 0 - a 0) * orient a b d = (d 0 - a 0) * orient a b c + (b 0 - a 0) * orient a c d := by
  unfold orient; ring

private lemma id_B (a b c d : E2) :
    (d 0 - b 0) * orient a c d = (d 0 - c 0) * orient a b d + (d 0 - a 0) * orient b c d := by
  unfold orient; ring

private lemma id_C (a b c d : E2) :
    (c 0 - b 0) * orient a b d = (d 0 - b 0) * orient a b c + (b 0 - a 0) * orient b c d := by
  unfold orient; ring

private lemma id_D (a b c d : E2) :
    (c 0 - b 0) * orient a c d = (d 0 - c 0) * orient a b c + (c 0 - a 0) * orient b c d := by
  unfold orient; ring

-- Exact polynomial identities for a 4-cup/4-cap plus one interior point above/below the chord
private lemma id_q1 (p0 p1 p3 q : E2) :
    (p3 0 - p0 0) * orient p0 p1 q = (q 0 - p0 0) * orient p0 p1 p3 + (p1 0 - p0 0) * orient p0 p3 q := by
  unfold orient; ring

private lemma id_q2 (p0 p2 p3 q : E2) :
    (p3 0 - p0 0) * orient p2 p3 q = (p3 0 - q 0) * orient p0 p2 p3 + (p3 0 - p2 0) * orient p0 p3 q := by
  unfold orient; ring

private lemma id_q3 (p0 p1 p2 p3 q : E2) :
    (p3 0 - p0 0) * orient p1 p2 q =
      (p3 0 - q 0) * orient p0 p1 p2 + (q 0 - p0 0) * orient p1 p2 p3 + (p2 0 - p1 0) * orient p0 p3 q := by
  unfold orient; ring

private lemma convex5_of_cup5 {a b c d e : E2}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0) (hde : d 0 < e 0)
    (h1 : 0 < orient a b c) (h2 : 0 < orient b c d) (h3 : 0 < orient c d e) :
    ({a, b, c, d, e} : Finset E2).card = 5 ∧ InConvexPosition ({a, b, c, d, e} : Finset E2) := by
  have habd : 0 < orient a b d := by nlinarith [id_C a b c d]
  have hacd : 0 < orient a c d := by nlinarith [id_D a b c d]
  have hbce : 0 < orient b c e := by nlinarith [id_C b c d e]
  have hbde : 0 < orient b d e := by nlinarith [id_D b c d e]
  have habe : 0 < orient a b e := by nlinarith [id_C a b d e]
  have hade : 0 < orient a d e := by nlinarith [id_D a b d e]
  have hace : 0 < orient a c e := by nlinarith [id_C a c d e]
  exact convex5_of_ccw h1 habd habe hacd hace hade h2 hbce hbde h3

private lemma convex5_of_cap5 {a b c d e : E2}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0) (hde : d 0 < e 0)
    (h1 : orient a b c < 0) (h2 : orient b c d < 0) (h3 : orient c d e < 0) :
    ({a, b, c, d, e} : Finset E2).card = 5 ∧ InConvexPosition ({a, b, c, d, e} : Finset E2) := by
  have habd : orient a b d < 0 := by nlinarith [id_C a b c d]
  have hacd : orient a c d < 0 := by nlinarith [id_D a b c d]
  have hbce : orient b c e < 0 := by nlinarith [id_C b c d e]
  have hbde : orient b d e < 0 := by nlinarith [id_D b c d e]
  have habe : orient a b e < 0 := by nlinarith [id_C a b d e]
  have hade : orient a d e < 0 := by nlinarith [id_D a b d e]
  have hace : orient a c e < 0 := by nlinarith [id_C a c d e]
  exact convex5_of_cw h1 habd habe hacd hace hade h2 hbce hbde h3

private lemma convex5_of_cup4_above {p0 p1 p2 p3 q : E2}
    (h01 : p0 0 < p1 0) (h12 : p1 0 < p2 0) (h23 : p2 0 < p3 0)
    (hq0 : p0 0 < q 0) (hq3 : q 0 < p3 0)
    (h012 : 0 < orient p0 p1 p2) (h123 : 0 < orient p1 p2 p3) (hq : orient p0 q p3 < 0) :
    ({p0, p1, p2, p3, q} : Finset E2).card = 5 ∧ InConvexPosition ({p0, p1, p2, p3, q} : Finset E2) := by
  have h03q : 0 < orient p0 p3 q := by
    rw [show orient p0 p3 q = -orient p0 q p3 by unfold orient; ring]; linarith
  have h013 : 0 < orient p0 p1 p3 := by nlinarith [id_C p0 p1 p2 p3]
  have h023 : 0 < orient p0 p2 p3 := by nlinarith [id_D p0 p1 p2 p3]
  have h01q : 0 < orient p0 p1 q := by nlinarith [id_q1 p0 p1 p3 q]
  have h02q : 0 < orient p0 p2 q := by nlinarith [id_q1 p0 p2 p3 q]
  have h13q : 0 < orient p1 p3 q := by nlinarith [id_q2 p0 p1 p3 q]
  have h23q : 0 < orient p2 p3 q := by nlinarith [id_q2 p0 p2 p3 q]
  have h12q : 0 < orient p1 p2 q := by nlinarith [id_q3 p0 p1 p2 p3 q]
  exact convex5_of_ccw h012 h013 h01q h023 h02q h03q h123 h12q h13q h23q

private lemma convex5_of_cap4_below {p0 p1 p2 p3 q : E2}
    (h01 : p0 0 < p1 0) (h12 : p1 0 < p2 0) (h23 : p2 0 < p3 0)
    (hq0 : p0 0 < q 0) (hq3 : q 0 < p3 0)
    (h012 : orient p0 p1 p2 < 0) (h123 : orient p1 p2 p3 < 0) (hq : 0 < orient p0 q p3) :
    ({p0, p1, p2, p3, q} : Finset E2).card = 5 ∧ InConvexPosition ({p0, p1, p2, p3, q} : Finset E2) := by
  have h03q : orient p0 p3 q < 0 := by
    rw [show orient p0 p3 q = -orient p0 q p3 by unfold orient; ring]; linarith
  have h013 : orient p0 p1 p3 < 0 := by nlinarith [id_C p0 p1 p2 p3]
  have h023 : orient p0 p2 p3 < 0 := by nlinarith [id_D p0 p1 p2 p3]
  have h01q : orient p0 p1 q < 0 := by nlinarith [id_q1 p0 p1 p3 q]
  have h02q : orient p0 p2 q < 0 := by nlinarith [id_q1 p0 p2 p3 q]
  have h13q : orient p1 p3 q < 0 := by nlinarith [id_q2 p0 p1 p3 q]
  have h23q : orient p2 p3 q < 0 := by nlinarith [id_q2 p0 p2 p3 q]
  have h12q : orient p1 p2 q < 0 := by nlinarith [id_q3 p0 p1 p2 p3 q]
  exact convex5_of_cw h012 h013 h01q h023 h02q h03q h123 h12q h13q h23q

private theorem core9_pos (A : Fin 9 → Fin 9 → Fin 9 → Prop)
    (q1 : ∀ a b c d : Fin 9, a < b → b < c → c < d → ¬ A a b c → A a b d → ¬ A a c d → False)
    (q2 : ∀ a b c d : Fin 9, a < b → b < c → c < d → A a b c → ¬ A a b d → A a c d → False)
    (q3 : ∀ a b c d : Fin 9, a < b → b < c → c < d → ¬ A a b d → A a c d → ¬ A b c d → False)
    (q4 : ∀ a b c d : Fin 9, a < b → b < c → c < d → A a b d → ¬ A a c d → A b c d → False)
    (q5 : ∀ a b c d : Fin 9, a < b → b < c → c < d → ¬ A a b c → A a b d → ¬ A b c d → False)
    (q6 : ∀ a b c d : Fin 9, a < b → b < c → c < d → A a b c → ¬ A a b d → A b c d → False)
    (q7 : ∀ a b c d : Fin 9, a < b → b < c → c < d → ¬ A a b c → A a c d → ¬ A b c d → False)
    (q8 : ∀ a b c d : Fin 9, a < b → b < c → c < d → A a b c → ¬ A a c d → A b c d → False)
    (p1 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → A a b c → A b c d → A c d e → False)
    (p2 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → ¬ A a b c → ¬ A b c d → ¬ A c d e → False)
    (p3 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → ¬ A a b e → A a c d → A c d e → False)
    (p4 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → ¬ A a c e → A a b d → A b d e → False)
    (p5 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → ¬ A a d e → A a b c → A b c e → False)
    (p6 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → A a b e → ¬ A a c d → ¬ A c d e → False)
    (p7 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → A a c e → ¬ A a b d → ¬ A b d e → False)
    (p8 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → A a d e → ¬ A a b c → ¬ A b c e → False)
    (h0 : A 3 4 5) : False := by
  have l01 : (0 : Fin 9) < 1 := by decide
  have l02 : (0 : Fin 9) < 2 := by decide
  have l03 : (0 : Fin 9) < 3 := by decide
  have l04 : (0 : Fin 9) < 4 := by decide
  have l05 : (0 : Fin 9) < 5 := by decide
  have l06 : (0 : Fin 9) < 6 := by decide
  have l07 : (0 : Fin 9) < 7 := by decide
  have l08 : (0 : Fin 9) < 8 := by decide
  have l12 : (1 : Fin 9) < 2 := by decide
  have l13 : (1 : Fin 9) < 3 := by decide
  have l14 : (1 : Fin 9) < 4 := by decide
  have l15 : (1 : Fin 9) < 5 := by decide
  have l16 : (1 : Fin 9) < 6 := by decide
  have l17 : (1 : Fin 9) < 7 := by decide
  have l18 : (1 : Fin 9) < 8 := by decide
  have l23 : (2 : Fin 9) < 3 := by decide
  have l24 : (2 : Fin 9) < 4 := by decide
  have l25 : (2 : Fin 9) < 5 := by decide
  have l26 : (2 : Fin 9) < 6 := by decide
  have l27 : (2 : Fin 9) < 7 := by decide
  have l28 : (2 : Fin 9) < 8 := by decide
  have l34 : (3 : Fin 9) < 4 := by decide
  have l35 : (3 : Fin 9) < 5 := by decide
  have l36 : (3 : Fin 9) < 6 := by decide
  have l37 : (3 : Fin 9) < 7 := by decide
  have l38 : (3 : Fin 9) < 8 := by decide
  have l45 : (4 : Fin 9) < 5 := by decide
  have l46 : (4 : Fin 9) < 6 := by decide
  have l47 : (4 : Fin 9) < 7 := by decide
  have l48 : (4 : Fin 9) < 8 := by decide
  have l56 : (5 : Fin 9) < 6 := by decide
  have l57 : (5 : Fin 9) < 7 := by decide
  have l58 : (5 : Fin 9) < 8 := by decide
  have l67 : (6 : Fin 9) < 7 := by decide
  have l68 : (6 : Fin 9) < 8 := by decide
  have l78 : (7 : Fin 9) < 8 := by decide
  have d0 : A 0 1 2 → ¬ A 1 2 6 → A 4 6 8 → A 1 2 4 → ¬ A 1 3 4 → ¬ A 1 2 5 → False :=
    fun t012 f126 t468 t124 f134 f125 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let f245 := fun x => (q6 1 2 4 5 l12 l24 l45) t124 f125 x
    let t034 := Classical.byContradiction fun x => (p5 0 1 2 3 4 l01 l12 l23 l34) x t012 t124
    let f458 := fun x => (p1 0 3 4 5 8 l03 l34 l45 l58) t034 t345 x
    let f457 := fun x => (p1 0 3 4 5 7 l03 l34 l45 l57) t034 t345 x
    let f346 := fun x => (p1 0 3 4 6 8 l03 l34 l46 l68) t034 x t468
    let f267 := fun x => (p8 2 4 5 6 7 l24 l45 l56 l67) x f245 f457
    let t467 := Classical.byContradiction fun x => (p2 1 3 4 6 7 l13 l34 l46 l67) f134 f346 x
    let t678 := Classical.byContradiction fun x => (p2 1 2 6 7 8 l12 l26 l67 l78) f126 f267 x
    (p3 4 5 6 7 8 l45 l56 l67 l78) f458 t467 t678
  have d1 : ¬ A 1 2 5 → A 4 6 8 → A 0 1 2 → ¬ A 4 5 6 → ¬ A 2 3 7 → ¬ A 2 3 5 → ¬ A 2 3 8 → ¬ A 1 3 4 → False :=
    fun f125 t468 t012 f456 f237 f235 f238 f134 =>
    let f246 := fun x => (p3 2 3 4 6 8 l23 l34 l46 l68) f238 x t468
    let f256 := fun x => (q3 2 4 5 6 l24 l45 l56) f246 x f456
    let f126 := fun x => (q5 1 2 5 6 l12 l25 l56) f125 x f256
    let f124 := fun x => d0 t012 f126 t468 x f134 f125
    let t467 := Classical.byContradiction fun x => (p2 1 2 4 6 7 l12 l24 l46 l67) f124 f246 x
    let t245 := Classical.byContradiction fun x => (p2 1 2 4 5 6 l12 l24 l45 l56) f124 x f456
    let f458 := fun x => (p3 2 3 4 5 8 l23 l34 l45 l58) f238 t245 x
    let f457 := fun x => (p3 2 3 4 5 7 l23 l34 l45 l57) f237 t245 x
    let f678 := fun x => (p3 4 5 6 7 8 l45 l56 l67 l78) f458 t467 x
    let t578 := Classical.byContradiction fun x => (p7 4 5 6 7 8 l45 l56 l67 l78) t468 f457 x
    let t267 := Classical.byContradiction fun x => (p2 1 2 6 7 8 l12 l26 l67 l78) f126 x f678
    let f257 := fun x => (p3 2 3 5 7 8 l23 l35 l57 l78) f238 x t578
    let t357 := Classical.byContradiction fun x => (p8 2 3 5 6 7 l23 l35 l56 l67) t267 f235 x
    let f167 := fun x => (p8 1 2 5 6 7 l12 l25 l56 l67) x f125 f257
    let f035 := fun x => (p1 0 3 5 7 8 l03 l35 l57 l78) x t357 t578
    let t016 := Classical.byContradiction fun x => (p2 0 1 6 7 8 l01 l16 l67 l78) x f167 f678
    let f024 := fun x => (p4 0 2 3 4 5 l02 l23 l34 l45) f035 x t245
    (p6 0 1 2 4 6 l01 l12 l24 l46) t016 f024 f246
  have d2 : ¬ A 1 2 5 → ¬ A 2 3 7 → ¬ A 6 7 8 → ¬ A 4 5 6 → ¬ A 4 6 7 → False :=
    fun f125 f237 f678 f456 f467 =>
    let t567 := Classical.byContradiction fun x => (p2 4 5 6 7 8 l45 l56 l67 l78) f456 x f678
    let t146 := Classical.byContradiction fun x => (p2 1 4 6 7 8 l14 l46 l67 l78) x f467 f678
    let f256 := fun x => (p3 2 3 5 6 7 l23 l35 l56 l67) f237 x t567
    (p7 1 2 4 5 6 l12 l24 l45 l56) t146 f125 f256
  have d3 : ¬ A 1 2 5 → ¬ A 4 6 8 → A 0 1 2 → ¬ A 2 3 6 → ¬ A 2 3 7 → ¬ A 2 3 8 → ¬ A 4 5 6 → ¬ A 2 3 5 → ¬ A 1 2 4 → False :=
    fun f125 f468 t012 f236 f237 f238 f456 f235 f124 =>
    let t246 := Classical.byContradiction fun x => (p2 1 2 4 6 8 l12 l24 l46 l68) f124 x f468
    let f467 := fun x => (p3 2 3 4 6 7 l23 l34 l46 l67) f237 t246 x
    let t356 := Classical.byContradiction fun x => (p7 2 3 4 5 6 l23 l34 l45 l56) t246 f235 x
    let t678 := Classical.byContradiction fun x => d2 f125 f237 x f456 f467
    let f267 := fun x => (p3 2 3 6 7 8 l23 l36 l67 l78) f238 x t678
    let f567 := fun x => (p1 3 5 6 7 8 l35 l56 l67 l78) t356 x t678
    let t256 := Classical.byContradiction fun x => (p2 1 2 5 6 7 l12 l25 l56 l67) f125 x f567
    let t145 := Classical.byContradiction fun x => (p2 1 4 5 6 7 l14 l45 l56 l67) x f456 f567
    let f568 := fun x => (p3 2 3 5 6 8 l23 l35 l56 l68) f238 t256 x
    let f478 := fun x => (p8 4 5 6 7 8 l45 l56 l67 l78) x f456 f568
    let t247 := Classical.byContradiction fun x => (p2 1 2 4 7 8 l12 l24 l47 l78) f124 x f478
    let t367 := Classical.byContradiction fun x => (p7 2 3 4 6 7 l23 l34 l46 l67) t247 f236 x
    let f036 := fun x => (p1 0 3 6 7 8 l03 l36 l67 l78) x t367 t678
    let f035 := fun x => (q6 0 3 5 6 l03 l35 l56) x f036 t356
    let f126 := fun x => (p5 0 1 2 3 6 l01 l12 l23 l36) f036 t012 x
    let f014 := fun x => (p4 0 1 3 4 5 l01 l13 l34 l45) f035 x t145
    let f147 := fun x => (p7 1 2 4 6 7 l12 l24 l46 l67) x f126 f267
    (p2 0 1 4 7 8 l01 l14 l47 l78) f014 f147 f478
  have d4 : ¬ A 1 2 5 → ¬ A 4 5 6 → A 1 2 3 → ¬ A 2 3 5 → ¬ A 2 3 4 → A 0 1 2 → ¬ A 1 3 4 → False :=
    fun f125 f456 t123 f235 f234 t012 f134 =>
    let f238 := fun x => (p1 0 1 2 3 8 l01 l12 l23 l38) t012 t123 x
    let f237 := fun x => (p1 0 1 2 3 7 l01 l12 l23 l37) t012 t123 x
    let f236 := fun x => (p1 0 1 2 3 6 l01 l12 l23 l36) t012 t123 x
    let f468 := fun x => d1 f125 x t012 f456 f237 f235 f238 f134
    let t346 := Classical.byContradiction fun x => (p2 2 3 4 6 8 l23 l34 l46 l68) f234 x f468
    let t124 := Classical.byContradiction fun x => d3 f125 f468 t012 f236 f237 f238 f456 f235 x
    let f145 := fun x => (q2 1 2 4 5 l12 l24 l45) t124 f125 x
    let t034 := Classical.byContradiction fun x => (p5 0 1 2 3 4 l01 l12 l23 l34) x t012 t124
    let f246 := fun x => (p1 0 1 2 4 6 l01 l12 l24 l46) t012 t124 x
    let t567 := Classical.byContradiction fun x => (p2 1 4 5 6 7 l14 l45 l56 l67) f145 f456 x
    let f467 := fun x => (p1 0 3 4 6 7 l03 l34 l46 l67) t034 t346 x
    let t056 := Classical.byContradiction fun x => (p5 0 3 4 5 6 l03 l34 l45 l56) x t034 t346
    let t678 := Classical.byContradiction fun x => (p2 2 4 6 7 8 l24 l46 l67 l78) f246 f467 x
    (p1 0 5 6 7 8 l05 l56 l67 l78) t056 t567 t678
  have d5 : ¬ A 1 2 5 → ¬ A 1 3 4 → ¬ A 2 3 4 → A 1 2 3 → ¬ A 4 5 6 → ¬ A 2 3 5 → False :=
    fun f125 f134 f234 t123 f456 f235 =>
    let f012 := fun x => d4 f125 f456 t123 f235 f234 x f134
    let t256 := Classical.byContradiction fun x => (p2 0 1 2 5 6 l01 l12 l25 l56) f012 f125 x
    let f045 := fun x => (p8 0 1 2 4 5 l01 l12 l24 l45) x f012 f125
    let t356 := Classical.byContradiction fun x => (q7 2 3 5 6 l23 l35 l56) f235 t256 x
    let t568 := Classical.byContradiction fun x => (p2 0 4 5 6 8 l04 l45 l56 l68) f045 f456 x
    let t567 := Classical.byContradiction fun x => (p2 0 4 5 6 7 l04 l45 l56 l67) f045 f456 x
    let t378 := Classical.byContradiction fun x => (p5 3 5 6 7 8 l35 l56 l67 l78) x t356 t568
    let t237 := Classical.byContradiction fun x => (p3 2 3 5 6 7 l23 l35 l56 l67) x t256 t567
    (p1 1 2 3 7 8 l12 l23 l37 l78) t123 t237 t378
  have d6 : ¬ A 0 4 5 → A 2 3 6 → A 1 2 3 → A 3 5 7 → False :=
    fun f045 t236 t123 t357 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let f367 := fun x => (p1 1 2 3 6 7 l12 l23 l36 l67) t123 t236 x
    let f368 := fun x => (p1 1 2 3 6 8 l12 l23 l36 l68) t123 t236 x
    let f457 := fun x => (p5 3 4 5 6 7 l34 l45 l56 l67) f367 t345 x
    let f578 := fun x => (p4 3 5 6 7 8 l35 l56 l67 l78) f368 t357 x
    (p2 0 4 5 7 8 l04 l45 l57 l78) f045 f457 f578
  have d7 : A 4 5 8 → A 3 6 7 → A 1 2 4 → A 2 4 6 → False :=
    fun t458 t367 t124 t246 =>
    let t136 := Classical.byContradiction fun x => (p4 1 2 3 4 6 l12 l23 l34 l46) x t124 t246
    let f467 := fun x => (p1 1 2 4 6 7 l12 l24 l46 l67) t124 t246 x
    let f678 := fun x => (p1 1 3 6 7 8 l13 l36 l67 l78) t136 t367 x
    (p6 4 5 6 7 8 l45 l56 l67 l78) t458 f467 f678
  have d8 : ¬ A 1 2 5 → ¬ A 2 3 5 → A 1 2 3 → ¬ A 0 1 2 → A 4 5 6 → A 3 4 6 → ¬ A 5 6 7 → ¬ A 1 3 4 → False :=
    fun f125 f235 t123 f012 t456 t346 f567 f134 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t258 := Classical.byContradiction fun x => (p2 0 1 2 5 8 l01 l12 l25 l58) f012 f125 x
    let t257 := Classical.byContradiction fun x => (p2 0 1 2 5 7 l01 l12 l25 l57) f012 f125 x
    let f045 := fun x => (p8 0 1 2 4 5 l01 l12 l24 l45) x f012 f125
    let t357 := Classical.byContradiction fun x => (q7 2 3 5 7 l23 l35 l57) f235 t257 x
    let f236 := fun x => d6 f045 x t123 t357
    let f245 := fun x => (p3 2 3 4 5 6 l23 l34 l45 l56) f236 x t456
    let t367 := Classical.byContradiction fun x => (p7 2 3 5 6 7 l23 l35 l56 l67) t257 f236 x
    let t124 := Classical.byContradiction fun x => (p2 0 1 2 4 5 l01 l12 l24 l45) f012 x f245
    let t458 := Classical.byContradiction fun x => (q7 2 4 5 8 l24 l45 l58) f245 t258 x
    let t378 := Classical.byContradiction fun x => (p5 3 4 5 7 8 l34 l45 l57 l78) x t345 t458
    let f246 := fun x => d7 t458 t367 t124 x
    let t467 := Classical.byContradiction fun x => (p7 2 4 5 6 7 l24 l45 l56 l67) t257 f246 x
    let f678 := fun x => (p1 3 4 6 7 8 l34 l46 l67 l78) t346 t467 x
    let t056 := Classical.byContradiction fun x => (p2 0 5 6 7 8 l05 l56 l67 l78) x f567 f678
    let t267 := Classical.byContradiction fun x => (p6 2 5 6 7 8 l25 l56 l67 l78) t258 x f678
    let t024 := Classical.byContradiction fun x => (p8 0 2 4 5 6 l02 l24 l45 l56) t056 x f246
    let t126 := Classical.byContradiction fun x => (p8 0 1 2 5 6 l01 l12 l25 l56) t056 f012 x
    let t137 := Classical.byContradiction fun x => (p4 1 2 3 6 7 l12 l23 l36 l67) x t126 t267
    let t013 := Classical.byContradiction fun x => (p7 0 1 2 3 4 l01 l12 l23 l34) t024 x f134
    (p1 0 1 3 7 8 l01 l13 l37 l78) t013 t137 t378
  have d9 : ¬ A 2 4 6 → A 2 5 7 → ¬ A 5 6 7 → ¬ A 1 2 4 → A 3 4 6 → False :=
    fun f246 t257 f567 f124 t346 =>
    let t467 := Classical.byContradiction fun x => (p7 2 4 5 6 7 l24 l45 l56 l67) t257 f246 x
    let f156 := fun x => (p8 1 2 4 5 6 l12 l24 l45 l56) x f124 f246
    let f678 := fun x => (p1 3 4 6 7 8 l34 l46 l67 l78) t346 t467 x
    (p2 1 5 6 7 8 l15 l56 l67 l78) f156 f567 f678
  have d10 : ¬ A 1 2 5 → A 1 2 3 → ¬ A 1 3 4 → False :=
    fun f125 t123 f134 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let f234 := fun x => (p1 1 2 3 4 5 l12 l23 l34 l45) t123 x t345
    let f235 := fun x => (q6 1 2 3 5 l12 l23 l35) t123 f125 x
    let t456 := Classical.byContradiction fun x => d5 f125 f134 f234 t123 x f235
    let t346 := Classical.byContradiction fun x => (q6 3 4 5 6 l34 l45 l56) t345 x t456
    let f034 := fun x => (p1 0 3 4 5 6 l03 l34 l45 l56) x t345 t456
    let f567 := fun x => (p1 3 4 5 6 7 l34 l45 l56 l67) t345 t456 x
    let t012 := Classical.byContradiction fun x => d8 f125 f235 t123 x t456 t346 f567 f134
    let f124 := fun x => (p5 0 1 2 3 4 l01 l12 l23 l34) f034 t012 x
    let f238 := fun x => (p1 0 1 2 3 8 l01 l12 l23 l38) t012 t123 x
    let f237 := fun x => (p1 0 1 2 3 7 l01 l12 l23 l37) t012 t123 x
    let f236 := fun x => (p1 0 1 2 3 6 l01 l12 l23 l36) t012 t123 x
    let f245 := fun x => (p3 2 3 4 5 6 l23 l34 l45 l56) f236 x t456
    let t457 := Classical.byContradiction fun x => (p2 1 2 4 5 7 l12 l24 l45 l57) f124 f245 x
    let t458 := Classical.byContradiction fun x => (p2 1 2 4 5 8 l12 l24 l45 l58) f124 f245 x
    let f578 := fun x => (p1 3 4 5 7 8 l34 l45 l57 l78) t345 t457 x
    let t367 := Classical.byContradiction fun x => (p5 3 4 5 6 7 l34 l45 l56 l67) x t345 t457
    let t257 := Classical.byContradiction fun x => (p2 1 2 5 7 8 l12 l25 l57 l78) f125 x f578
    let t246 := Classical.byContradiction fun x => d9 x t257 f567 f124 t346
    let f467 := fun x => (p3 2 3 4 6 7 l23 l34 l46 l67) f237 t246 x
    let t678 := Classical.byContradiction fun x => (p6 4 5 6 7 8 l45 l56 l67 l78) t458 f467 x
    let f267 := fun x => (p3 2 3 6 7 8 l23 l36 l67 l78) f238 x t678
    let f036 := fun x => (p1 0 3 6 7 8 l03 l36 l67 l78) x t367 t678
    let f126 := fun x => (p5 0 1 2 3 6 l01 l12 l23 l36) f036 t012 x
    let f024 := fun x => (p4 0 2 3 4 6 l02 l23 l34 l46) f036 x t246
    let f157 := fun x => (p7 1 2 5 6 7 l12 l25 l56 l67) x f126 f267
    let f015 := fun x => (p6 0 1 2 4 5 l01 l12 l24 l45) x f024 f245
    (p2 0 1 5 7 8 l01 l15 l57 l78) f015 f157 f578
  have d11 : ¬ A 1 2 3 → A 2 4 6 → A 6 7 8 → ¬ A 5 6 8 → ¬ A 2 4 5 → ¬ A 1 2 4 → False :=
    fun f123 t246 t678 f568 f245 f124 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t457 := Classical.byContradiction fun x => (p2 1 2 4 5 7 l12 l24 l45 l57) f124 f245 x
    let t367 := Classical.byContradiction fun x => (p5 3 4 5 6 7 l34 l45 l56 l67) x t345 t457
    let f236 := fun x => (p1 2 3 6 7 8 l23 l36 l67 l78) x t367 t678
    let f036 := fun x => (p1 0 3 6 7 8 l03 l36 l67 l78) x t367 t678
    let f156 := fun x => (p8 1 2 3 5 6 l12 l23 l35 l56) x f123 f236
    let f024 := fun x => (p4 0 2 3 4 6 l02 l23 l34 l46) f036 x t246
    let t015 := Classical.byContradiction fun x => (p2 0 1 5 6 8 l01 l15 l56 l68) x f156 f568
    (p6 0 1 2 4 5 l01 l12 l24 l45) t015 f024 f245
  have d12 : ¬ A 1 2 3 → ¬ A 2 3 5 → ¬ A 4 5 7 → ¬ A 3 6 8 → False :=
    fun f123 f235 f457 f368 =>
    let t357 := Classical.byContradiction fun x => (p2 1 2 3 5 7 l12 l23 l35 l57) f123 f235 x
    let f145 := fun x => (p8 1 2 3 4 5 l12 l23 l34 l45) x f123 f235
    let f578 := fun x => (p4 3 5 6 7 8 l35 l56 l67 l78) f368 t357 x
    (p2 1 4 5 7 8 l14 l45 l57 l78) f145 f457 f578
  have d13 : ¬ A 1 2 3 → ¬ A 2 3 8 → A 6 7 8 → A 3 4 8 → ¬ A 4 5 7 → ¬ A 2 3 4 → A 3 4 7 → A 3 5 6 → A 2 3 6 → ¬ A 1 2 5 → False :=
    fun f123 f238 t678 t348 f457 f234 t347 t356 t236 f125 =>
    let f267 := fun x => (p3 2 3 6 7 8 l23 l36 l67 l78) f238 x t678
    let f368 := fun x => (q6 2 3 6 8 l23 l36 l68) t236 f238 x
    let f478 := fun x => (p4 3 4 6 7 8 l34 l46 l67 l78) f368 t347 x
    let t235 := Classical.byContradiction fun x => d12 f123 x f457 f368
    let f023 := fun x => (p1 0 2 3 5 6 l02 l23 l35 l56) x t235 t356
    let f357 := fun x => (p5 2 3 5 6 7 l23 l35 l56 l67) f267 t235 x
    let f014 := fun x => (p6 0 1 2 3 4 l01 l12 l23 l34) x f023 f234
    let t578 := Classical.byContradiction fun x => (p6 3 4 5 7 8 l34 l45 l57 l78) t348 f357 x
    let t147 := Classical.byContradiction fun x => (p2 0 1 4 7 8 l01 l14 l47 l78) f014 x f478
    let f257 := fun x => (p3 2 3 5 7 8 l23 l35 l57 l78) f238 x t578
    (p7 1 2 4 5 7 l12 l24 l45 l57) t147 f125 f257
  have d14 : A 2 3 8 → A 2 3 5 → ¬ A 2 3 4 → A 4 5 6 → ¬ A 4 5 7 → A 3 5 6 → A 3 4 8 → A 3 4 7 → A 0 1 2 → ¬ A 1 2 5 → False :=
    fun t238 t235 f234 t456 f457 t356 t348 t347 t012 f125 =>
    let f023 := fun x => (p1 0 2 3 5 6 l02 l23 l35 l56) x t235 t356
    let f014 := fun x => (p6 0 1 2 3 4 l01 l12 l23 l34) x f023 f234
    let t145 := Classical.byContradiction fun x => (p2 0 1 4 5 7 l01 l14 l45 l57) f014 x f457
    let t126 := Classical.byContradiction fun x => (p3 1 2 4 5 6 l12 l24 l45 l56) x t145 t456
    let f268 := fun x => (p1 0 1 2 6 8 l01 l12 l26 l68) t012 t126 x
    let f267 := fun x => (p1 0 1 2 6 7 l01 l12 l26 l67) t012 t126 x
    let f368 := fun x => (q4 2 3 6 8 l23 l36 l68) t238 f268 x
    let f357 := fun x => (p5 2 3 5 6 7 l23 l35 l56 l67) f267 t235 x
    let f478 := fun x => (p4 3 4 6 7 8 l34 l46 l67 l78) f368 t347 x
    let t578 := Classical.byContradiction fun x => (p6 3 4 5 7 8 l34 l45 l57 l78) t348 f357 x
    let t147 := Classical.byContradiction fun x => (p2 0 1 4 7 8 l01 l14 l47 l78) f014 x f478
    let f257 := fun x => (p4 2 5 6 7 8 l25 l56 l67 l78) f268 x t578
    (p7 1 2 4 5 7 l12 l24 l45 l57) t147 f125 f257
  have d15 : A 0 1 2 → A 3 4 7 → A 6 7 8 → A 4 5 6 → ¬ A 5 6 8 → ¬ A 2 3 4 → A 3 5 6 → A 2 4 6 → A 3 4 8 → ¬ A 1 2 4 → ¬ A 1 2 3 → ¬ A 1 2 5 → False :=
    fun t012 t347 t678 t456 f568 f234 t356 t246 t348 f124 f123 f125 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t245 := Classical.byContradiction fun x => d11 f123 t246 t678 f568 x f124
    let t236 := Classical.byContradiction fun x => (p3 2 3 4 5 6 l23 l34 l45 l56) x t245 t456
    let f367 := fun x => (p1 2 3 6 7 8 l23 l36 l67 l78) t236 x t678
    let f457 := fun x => (p5 3 4 5 6 7 l34 l45 l56 l67) f367 t345 x
    let t238 := Classical.byContradiction fun x => d13 f123 x t678 t348 f457 f234 t347 t356 t236 f125
    let f235 := fun x => d14 t238 x f234 t456 f457 t356 t348 t347 t012 f125
    let f145 := fun x => (p8 1 2 3 4 5 l12 l23 l34 l45) x f123 f235
    let t368 := Classical.byContradiction fun x => d12 f123 f235 f457 x
    let t014 := Classical.byContradiction fun x => (p2 0 1 4 5 7 l01 l14 l45 l57) x f145 f457
    let f023 := fun x => (p1 0 2 3 6 8 l02 l23 l36 l68) x t236 t368
    (p6 0 1 2 3 4 l01 l12 l23 l34) t014 f023 f234
  have d16 : ¬ A 6 7 8 → A 3 4 8 → A 4 5 6 → ¬ A 2 3 4 → A 0 1 2 → ¬ A 5 6 7 → ¬ A 1 2 3 → False :=
    fun f678 t348 t456 f234 t012 f567 f123 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t056 := Classical.byContradiction fun x => (p2 0 5 6 7 8 l05 l56 l67 l78) x f567 f678
    let t367 := Classical.byContradiction fun x => (p6 3 4 6 7 8 l34 l46 l67 l78) t348 x f678
    let t156 := Classical.byContradiction fun x => (p2 1 5 6 7 8 l15 l56 l67 l78) x f567 f678
    let t236 := Classical.byContradiction fun x => (p8 1 2 3 5 6 l12 l23 l35 l56) t156 f123 x
    let t267 := Classical.byContradiction fun x => (q8 2 3 6 7 l23 l36 l67) t236 x t367
    let t237 := Classical.byContradiction fun x => (q6 2 3 6 7 l23 l36 l67) t236 x t367
    let f023 := fun x => (p1 0 2 3 6 7 l02 l23 l36 l67) x t236 t367
    let f126 := fun x => (p1 0 1 2 6 7 l01 l12 l26 l67) t012 x t267
    let f014 := fun x => (p6 0 1 2 3 4 l01 l12 l23 l34) x f023 f234
    let f145 := fun x => (p3 1 2 4 5 6 l12 l24 l45 l56) f126 x t456
    let t146 := Classical.byContradiction fun x => (p8 0 1 4 5 6 l01 l14 l45 l56) t056 f014 x
    let t458 := Classical.byContradiction fun x => (p2 0 1 4 5 8 l01 l14 l45 l58) f014 f145 x
    let t467 := Classical.byContradiction fun x => (p6 4 5 6 7 8 l45 l56 l67 l78) t458 x f678
    let t378 := Classical.byContradiction fun x => (p5 3 4 5 7 8 l34 l45 l57 l78) x t345 t458
    let t127 := Classical.byContradiction fun x => (p3 1 2 4 6 7 l12 l24 l46 l67) x t146 t467
    let t278 := Classical.byContradiction fun x => (q8 2 3 7 8 l23 l37 l78) t237 x t378
    (p1 0 1 2 7 8 l01 l12 l27 l78) t012 t127 t278
  have d17 : A 0 1 2 → ¬ A 1 2 4 → A 4 5 6 → ¬ A 1 2 3 → ¬ A 1 2 5 → False :=
    fun t012 f124 t456 f123 f125 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t346 := Classical.byContradiction fun x => (q6 3 4 5 6 l34 l45 l56) t345 x t456
    let t356 := Classical.byContradiction fun x => (q8 3 4 5 6 l34 l45 l56) t345 x t456
    let f234 := fun x => (p1 2 3 4 5 6 l23 l34 l45 l56) x t345 t456
    let f568 := fun x => (p1 3 4 5 6 8 l34 l45 l56 l68) t345 t456 x
    let f567 := fun x => (p1 3 4 5 6 7 l34 l45 l56 l67) t345 t456 x
    let t348 := Classical.byContradiction fun x => (p2 1 2 3 4 8 l12 l23 l34 l48) f123 f234 x
    let t347 := Classical.byContradiction fun x => (p2 1 2 3 4 7 l12 l23 l34 l47) f123 f234 x
    let t678 := Classical.byContradiction fun x => d16 x t348 t456 f234 t012 f567 f123
    let f246 := fun x => d15 t012 t347 t678 t456 f568 f234 t356 x t348 f124 f123 f125
    let f467 := fun x => (p1 3 4 6 7 8 l34 l46 l67 l78) t346 x t678
    (p2 1 2 4 6 7 l12 l24 l46 l67) f124 f246 f467
  have d18 : ¬ A 1 2 3 → ¬ A 2 3 5 → A 6 7 8 → ¬ A 4 5 6 → False :=
    fun f123 f235 t678 f456 =>
    let t356 := Classical.byContradiction fun x => (p2 1 2 3 5 6 l12 l23 l35 l56) f123 f235 x
    let f145 := fun x => (p8 1 2 3 4 5 l12 l23 l34 l45) x f123 f235
    let f567 := fun x => (p1 3 5 6 7 8 l35 l56 l67 l78) t356 x t678
    (p2 1 4 5 6 7 l14 l45 l56 l67) f145 f456 f567
  have d19 : ¬ A 0 2 3 → A 4 6 7 → A 6 7 8 → False :=
    fun f023 t467 t678 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t458 := Classical.byContradiction fun x => (p3 4 5 6 7 8 l45 l56 l67 l78) x t467 t678
    let f346 := fun x => (p1 3 4 6 7 8 l34 l46 l67 l78) x t467 t678
    let f234 := fun x => (p1 2 3 4 5 8 l23 l34 l45 l58) x t345 t458
    (p2 0 2 3 4 6 l02 l23 l34 l46) f023 f234 f346
  have d20 : ¬ A 1 2 3 → ¬ A 2 3 6 → A 6 7 8 → ¬ A 1 2 4 → A 2 3 5 → False :=
    fun f123 f236 t678 f124 t235 =>
    let t367 := Classical.byContradiction fun x => (p2 1 2 3 6 7 l12 l23 l36 l67) f123 f236 x
    let f146 := fun x => (p8 1 2 3 4 6 l12 l23 l34 l46) x f123 f236
    let t358 := Classical.byContradiction fun x => (p3 3 5 6 7 8 l35 l56 l67 l78) x t367 t678
    let f023 := fun x => (p1 0 2 3 5 8 l02 l23 l35 l58) x t235 t358
    let f467 := fun x => d19 f023 x t678
    let t246 := Classical.byContradiction fun x => (p2 1 2 4 6 7 l12 l24 l46 l67) f124 x f467
    let t014 := Classical.byContradiction fun x => (p2 0 1 4 6 7 l01 l14 l46 l67) x f146 f467
    let f234 := fun x => (q2 2 3 4 6 l23 l34 l46) x f236 t246
    (p6 0 1 2 3 4 l01 l12 l23 l34) t014 f023 f234
  have d21 : ¬ A 1 2 5 → A 5 6 7 → A 6 7 8 → ¬ A 4 6 7 → A 2 3 6 → ¬ A 2 3 4 → False :=
    fun f125 t567 t678 f467 t236 f234 =>
    let f256 := fun x => (p1 2 5 6 7 8 l25 l56 l67 l78) x t567 t678
    let f056 := fun x => (p1 0 5 6 7 8 l05 l56 l67 l78) x t567 t678
    let f146 := fun x => (p7 1 2 4 5 6 l12 l24 l45 l56) x f125 f256
    let f023 := fun x => (p5 0 2 3 5 6 l02 l23 l35 l56) f056 x t236
    let t014 := Classical.byContradiction fun x => (p2 0 1 4 6 7 l01 l14 l46 l67) x f146 f467
    (p6 0 1 2 3 4 l01 l12 l23 l34) t014 f023 f234
  have d22 : ¬ A 1 2 6 → A 1 4 7 → A 3 5 6 → A 1 3 6 → A 0 4 5 → A 6 7 8 → False :=
    fun f126 t147 t356 t136 t045 t678 =>
    let f135 := fun x => (p3 1 2 3 5 6 l12 l23 l35 l56) f126 x t356
    let t267 := Classical.byContradiction fun x => (p7 1 2 4 6 7 l12 l24 l46 l67) t147 f126 x
    let t013 := Classical.byContradiction fun x => (p8 0 1 3 4 5 l01 l13 l34 l45) t045 x f135
    let f026 := fun x => (p1 0 2 6 7 8 l02 l26 l67 l78) x t267 t678
    (p4 0 1 2 3 6 l01 l12 l23 l36) f026 t013 t136
  have d23 : ¬ A 1 2 5 → ¬ A 2 3 4 → ¬ A 3 6 7 → A 2 3 5 → ¬ A 4 6 7 → A 6 7 8 → ¬ A 4 5 6 → A 0 1 2 → ¬ A 1 2 3 → A 2 3 6 → False :=
    fun f125 f234 f367 t235 f467 t678 f456 t012 f123 t236 =>
    let t348 := Classical.byContradiction fun x => (p2 1 2 3 4 8 l12 l23 l34 l48) f123 f234 x
    let t347 := Classical.byContradiction fun x => (p2 1 2 3 4 7 l12 l23 l34 l47) f123 f234 x
    let f567 := fun x => d21 f125 x t678 f467 t236 f234
    let t356 := Classical.byContradiction fun x => (p6 3 4 5 6 7 l34 l45 l56 l67) t347 x f567
    let t045 := Classical.byContradiction fun x => (p2 0 4 5 6 7 l04 l45 l56 l67) x f456 f567
    let f023 := fun x => (p1 0 2 3 5 6 l02 l23 l35 l56) x t235 t356
    let f568 := fun x => (p1 2 3 5 6 8 l23 l35 l56 l68) t235 t356 x
    let f014 := fun x => (p6 0 1 2 3 4 l01 l12 l23 l34) x f023 f234
    let f478 := fun x => (p8 4 5 6 7 8 l45 l56 l67 l78) x f456 f568
    let t147 := Classical.byContradiction fun x => (p2 0 1 4 7 8 l01 l14 l47 l78) f014 x f478
    let t136 := Classical.byContradiction fun x => (p7 1 3 4 6 7 l13 l34 l46 l67) t147 x f367
    let t257 := Classical.byContradiction fun x => (p7 1 2 4 5 7 l12 l24 l45 l57) t147 f125 x
    let t126 := Classical.byContradiction fun x => d22 x t147 t356 t136 t045 t678
    let f268 := fun x => (p1 0 1 2 6 8 l01 l12 l26 l68) t012 t126 x
    let f267 := fun x => (p1 0 1 2 6 7 l01 l12 l26 l67) t012 t126 x
    let f578 := fun x => (p4 2 5 6 7 8 l25 l56 l67 l78) f268 t257 x
    let f357 := fun x => (p5 2 3 5 6 7 l23 l35 l56 l67) f267 t235 x
    (p6 3 4 5 7 8 l34 l45 l57 l78) t348 f357 f578
  have d24 : A 0 1 2 → A 3 5 6 → A 2 3 4 → A 2 5 6 → A 1 4 5 → ¬ A 3 6 7 → A 6 7 8 → A 2 3 5 → ¬ A 4 5 6 → A 0 4 5 → ¬ A 1 3 4 → False :=
    fun t012 t356 t234 t256 t145 f367 t678 t235 f456 t045 f134 =>
    let f568 := fun x => (p1 2 3 5 6 8 l23 l35 l56 l68) t235 t356 x
    let f478 := fun x => (p8 4 5 6 7 8 l45 l56 l67 l78) x f456 f568
    let t347 := Classical.byContradiction fun x => (p2 1 3 4 7 8 l13 l34 l47 l78) f134 x f478
    let t267 := Classical.byContradiction fun x => (p5 2 3 4 6 7 l23 l34 l46 l67) x t234 t347
    let f126 := fun x => (p1 0 1 2 6 7 l01 l12 l26 l67) t012 x t267
    let f026 := fun x => (p1 0 2 6 7 8 l02 l26 l67 l78) x t267 t678
    let f135 := fun x => (p3 1 2 3 5 6 l12 l23 l35 l56) f126 x t356
    let f025 := fun x => (q6 0 2 5 6 l02 l25 l56) x f026 t256
    let t013 := Classical.byContradiction fun x => (p8 0 1 3 4 5 l01 l13 l34 l45) t045 x f135
    let f014 := fun x => (p4 0 1 2 4 5 l01 l12 l24 l45) f025 x t145
    let f136 := fun x => (p4 0 1 2 3 6 l01 l12 l23 l36) f026 t013 x
    let t147 := Classical.byContradiction fun x => (p2 0 1 4 7 8 l01 l14 l47 l78) f014 x f478
    (p7 1 3 4 6 7 l13 l34 l46 l67) t147 f136 f367
  have d25 : ¬ A 1 2 5 → ¬ A 1 3 4 → A 6 7 8 → A 2 3 5 → A 2 3 6 → ¬ A 4 5 6 → A 0 1 2 → ¬ A 3 6 7 → ¬ A 1 2 3 → ¬ A 4 6 7 → False :=
    fun f125 f134 t678 t235 t236 f456 t012 f367 f123 f467 =>
    let t346 := Classical.byContradiction fun x => (p2 1 3 4 6 7 l13 l34 l46 l67) f134 x f467
    let t234 := Classical.byContradiction fun x => d23 f125 x f367 t235 f467 t678 f456 t012 f123 t236
    let t256 := Classical.byContradiction fun x => (p5 2 3 4 5 6 l23 l34 l45 l56) x t234 t346
    let f567 := fun x => (p1 2 5 6 7 8 l25 l56 l67 l78) t256 x t678
    let t045 := Classical.byContradiction fun x => (p2 0 4 5 6 7 l04 l45 l56 l67) x f456 f567
    let t145 := Classical.byContradiction fun x => (p2 1 4 5 6 7 l14 l45 l56 l67) x f456 f567
    let f356 := fun x => d24 t012 x t234 t256 t145 f367 t678 t235 f456 t045 f134
    let f347 := fun x => (p6 3 4 5 6 7 l34 l45 l56 l67) x f356 f567
    let t135 := Classical.byContradiction fun x => (p2 1 3 5 6 7 l13 l35 l56 l67) x f356 f567
    let t478 := Classical.byContradiction fun x => (p2 1 3 4 7 8 l13 l34 l47 l78) f134 f347 x
    let t013 := Classical.byContradiction fun x => (p2 0 1 3 4 7 l01 l13 l34 l47) x f134 f347
    let t025 := Classical.byContradiction fun x => (p4 0 1 2 3 5 l01 l12 l23 l35) x t013 t135
    let t568 := Classical.byContradiction fun x => (p8 4 5 6 7 8 l45 l56 l67 l78) t478 f456 x
    (p1 0 2 5 6 8 l02 l25 l56 l68) t025 t256 t568
  have d26 : ¬ A 1 2 5 → ¬ A 1 2 4 → A 6 7 8 → A 0 1 2 → ¬ A 1 2 3 → ¬ A 4 5 6 → ¬ A 1 3 4 → False :=
    fun f125 f124 t678 t012 f123 f456 f134 =>
    let t235 := Classical.byContradiction fun x => d18 f123 x t678 f456
    let t236 := Classical.byContradiction fun x => d20 f123 x t678 f124 t235
    let f367 := fun x => (p1 2 3 6 7 8 l23 l36 l67 l78) t236 x t678
    let t467 := Classical.byContradiction fun x => d25 f125 f134 t678 t235 t236 f456 t012 f367 f123 x
    let f046 := fun x => (p1 0 4 6 7 8 l04 l46 l67 l78) x t467 t678
    let t023 := Classical.byContradiction fun x => d19 x t467 t678
    (p5 0 2 3 4 6 l02 l23 l34 l46) f046 t023 t236
  have d27 : ¬ A 6 7 8 → ¬ A 3 4 6 → ¬ A 4 5 7 → A 2 3 5 → A 2 3 6 → ¬ A 1 3 4 → False :=
    fun f678 f346 f457 t235 t236 f134 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t013 := Classical.byContradiction fun x => (p2 0 1 3 4 6 l01 l13 l34 l46) x f134 f346
    let t468 := Classical.byContradiction fun x => (p2 1 3 4 6 8 l13 l34 l46 l68) f134 f346 x
    let f136 := fun x => (q5 1 3 4 6 l13 l34 l46) f134 x f346
    let t578 := Classical.byContradiction fun x => (p7 4 5 6 7 8 l45 l56 l67 l78) t468 f457 x
    let t367 := Classical.byContradiction fun x => (p2 1 3 6 7 8 l13 l36 l67 l78) f136 x f678
    let f357 := fun x => (p1 2 3 5 7 8 l23 l35 l57 l78) t235 x t578
    let t257 := Classical.byContradiction fun x => (p4 2 3 5 6 7 l23 l35 l56 l67) x t236 t367
    let f025 := fun x => (p1 0 2 5 7 8 l02 l25 l57 l78) x t257 t578
    let f135 := fun x => (p4 0 1 2 3 5 l01 l12 l23 l35) f025 t013 x
    let f034 := fun x => (p3 0 2 3 4 5 l02 l23 l34 l45) f025 x t345
    let f167 := fun x => (p8 1 3 5 6 7 l13 l35 l56 l67) x f135 f357
    let f016 := fun x => (p6 0 1 3 4 6 l01 l13 l34 l46) x f034 f346
    (p2 0 1 6 7 8 l01 l16 l67 l78) f016 f167 f678
  have d28 : ¬ A 6 7 8 → A 2 3 4 → ¬ A 3 5 6 → A 2 3 5 → A 0 1 2 → A 2 3 6 → A 5 6 7 → ¬ A 1 3 4 → False :=
    fun f678 t234 f356 t235 t012 t236 t567 f134 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let f457 := fun x => (p1 2 3 4 5 7 l23 l34 l45 l57) t234 t345 x
    let t346 := Classical.byContradiction fun x => d27 f678 x f457 t235 t236 f134
    let t256 := Classical.byContradiction fun x => (p5 2 3 4 5 6 l23 l34 l45 l56) x t234 t346
    let f467 := fun x => (p1 2 3 4 6 7 l23 l34 l46 l67) t234 t346 x
    let f025 := fun x => (p1 0 2 5 6 7 l02 l25 l56 l67) x t256 t567
    let t146 := Classical.byContradiction fun x => (p2 1 4 6 7 8 l14 l46 l67 l78) x f467 f678
    let t046 := Classical.byContradiction fun x => (p2 0 4 6 7 8 l04 l46 l67 l78) x f467 f678
    let t135 := Classical.byContradiction fun x => (p7 1 3 4 5 6 l13 l34 l45 l56) t146 x f356
    let f013 := fun x => (p4 0 1 2 3 5 l01 l12 l23 l35) f025 x t135
    let t348 := Classical.byContradiction fun x => (p2 0 1 3 4 8 l01 l13 l34 l48) f013 f134 x
    let t136 := Classical.byContradiction fun x => (p8 0 1 3 4 6 l01 l13 l34 l46) t046 f013 x
    let t278 := Classical.byContradiction fun x => (p5 2 3 4 7 8 l23 l34 l47 l78) x t234 t348
    let t367 := Classical.byContradiction fun x => (p6 3 4 6 7 8 l34 l46 l67 l78) t348 x f678
    let t127 := Classical.byContradiction fun x => (p3 1 2 3 6 7 l12 l23 l36 l67) x t136 t367
    (p1 0 1 2 7 8 l01 l12 l27 l78) t012 t127 t278
  have d29 : ¬ A 1 2 5 → ¬ A 4 6 7 → A 5 6 8 → ¬ A 3 5 6 → A 5 6 7 → ¬ A 6 7 8 → A 0 1 2 → A 3 6 7 → False :=
    fun f125 f467 t568 f356 t567 f678 t012 t367 =>
    let t146 := Classical.byContradiction fun x => (p2 1 4 6 7 8 l14 l46 l67 l78) x f467 f678
    let t046 := Classical.byContradiction fun x => (p2 0 4 6 7 8 l04 l46 l67 l78) x f467 f678
    let t135 := Classical.byContradiction fun x => (p7 1 3 4 5 6 l13 l34 l45 l56) t146 x f356
    let t256 := Classical.byContradiction fun x => (p7 1 2 4 5 6 l12 l24 l45 l56) t146 f125 x
    let f025 := fun x => (p1 0 2 5 6 7 l02 l25 l56 l67) x t256 t567
    let t278 := Classical.byContradiction fun x => (p5 2 5 6 7 8 l25 l56 l67 l78) x t256 t568
    let f013 := fun x => (p4 0 1 2 3 5 l01 l12 l23 l35) f025 x t135
    let f127 := fun x => (p1 0 1 2 7 8 l01 l12 l27 l78) t012 x t278
    let t136 := Classical.byContradiction fun x => (p8 0 1 3 4 6 l01 l13 l34 l46) t046 f013 x
    (p3 1 2 3 6 7 l12 l23 l36 l67) f127 t136 t367
  have d30 : A 4 6 7 → ¬ A 0 1 4 → ¬ A 1 2 7 → ¬ A 5 7 8 → A 1 4 5 → False :=
    fun t467 f014 f127 f578 t145 =>
    let f146 := fun x => (p3 1 2 4 6 7 l12 l24 l46 l67) f127 x t467
    let f457 := fun x => (p3 1 2 4 5 7 l12 l24 l45 l57) f127 t145 x
    let t468 := Classical.byContradiction fun x => (p2 0 1 4 6 8 l01 l14 l46 l68) f014 f146 x
    (p7 4 5 6 7 8 l45 l56 l67 l78) t468 f457 f578
  have d31 : ¬ A 1 2 5 → A 2 3 6 → ¬ A 6 7 8 → A 2 3 5 → ¬ A 4 5 6 → A 5 6 7 → ¬ A 3 5 6 → ¬ A 1 2 3 → A 0 1 2 → ¬ A 1 3 4 → False :=
    fun f125 t236 f678 t235 f456 t567 f356 f123 t012 f134 =>
    let f234 := fun x => d28 f678 x f356 t235 t012 t236 t567 f134
    let t348 := Classical.byContradiction fun x => (p2 1 2 3 4 8 l12 l23 l34 l48) f123 f234 x
    let t346 := Classical.byContradiction fun x => (p2 1 2 3 4 6 l12 l23 l34 l46) f123 f234 x
    let t246 := Classical.byContradiction fun x => (q1 2 3 4 6 l23 l34 l46) f234 t236 x
    let t367 := Classical.byContradiction fun x => (p6 3 4 6 7 8 l34 l46 l67 l78) t348 x f678
    let t568 := Classical.byContradiction fun x => (p6 3 4 5 6 8 l34 l45 l56 l68) t348 f356 x
    let f023 := fun x => (p1 0 2 3 6 7 l02 l23 l36 l67) x t236 t367
    let f014 := fun x => (p6 0 1 2 3 4 l01 l12 l23 l34) x f023 f234
    let t145 := Classical.byContradiction fun x => (p2 0 1 4 5 6 l01 l14 l45 l56) f014 x f456
    let t467 := Classical.byContradiction fun x => d29 f125 x t568 f356 t567 f678 t012 t367
    let t357 := Classical.byContradiction fun x => (p4 3 4 5 6 7 l34 l45 l56 l67) x t346 t467
    let f578 := fun x => (p1 2 3 5 7 8 l23 l35 l57 l78) t235 t357 x
    let t127 := Classical.byContradiction fun x => d30 t467 f014 x f578 t145
    let f278 := fun x => (p1 0 1 2 7 8 l01 l12 l27 l78) t012 t127 x
    let f468 := fun x => (p5 2 4 6 7 8 l24 l46 l67 l78) f278 t246 x
    let f256 := fun x => (p5 2 5 6 7 8 l25 l56 l67 l78) f278 x t568
    let t146 := Classical.byContradiction fun x => (p2 0 1 4 6 8 l01 l14 l46 l68) f014 x f468
    (p7 1 2 4 5 6 l12 l24 l45 l56) t146 f125 f256
  have d32 : A 0 1 2 → ¬ A 1 4 6 → A 4 6 7 → A 2 3 5 → ¬ A 4 5 6 → ¬ A 2 3 4 → ¬ A 1 2 3 → False :=
    fun t012 f146 t467 t235 f456 f234 f123 =>
    let t346 := Classical.byContradiction fun x => (p2 1 2 3 4 6 l12 l23 l34 l46) f123 f234 x
    let t357 := Classical.byContradiction fun x => (p4 3 4 5 6 7 l34 l45 l56 l67) x t346 t467
    let t237 := Classical.byContradiction fun x => (q6 2 3 5 7 l23 l35 l57) t235 x t357
    let f578 := fun x => (p1 2 3 5 7 8 l23 l35 l57 l78) t235 t357 x
    let f023 := fun x => (p1 0 2 3 5 7 l02 l23 l35 l57) x t235 t357
    let f014 := fun x => (p6 0 1 2 3 4 l01 l12 l23 l34) x f023 f234
    let t145 := Classical.byContradiction fun x => (p2 0 1 4 5 6 l01 l14 l45 l56) f014 x f456
    let t127 := Classical.byContradiction fun x => d30 t467 f014 x f578 t145
    let t468 := Classical.byContradiction fun x => (p2 0 1 4 6 8 l01 l14 l46 l68) f014 f146 x
    let f278 := fun x => (p1 0 1 2 7 8 l01 l12 l27 l78) t012 t127 x
    let t378 := Classical.byContradiction fun x => (p5 3 4 6 7 8 l34 l46 l67 l78) x t346 t468
    (q8 2 3 7 8 l23 l37 l78) t237 f278 t378
  have d33 : ¬ A 1 2 5 → ¬ A 1 2 4 → ¬ A 6 7 8 → A 2 3 5 → ¬ A 4 5 6 → ¬ A 1 2 3 → A 5 6 7 → A 0 1 2 → ¬ A 1 3 4 → False :=
    fun f125 f124 f678 t235 f456 f123 t567 t012 f134 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let f356 := fun x => (p1 2 3 5 6 7 l23 l35 l56 l67) t235 x t567
    let f236 := fun x => d31 f125 x f678 t235 f456 t567 f356 f123 t012 f134
    let f146 := fun x => (p8 1 2 3 4 6 l12 l23 l34 l46) x f123 f236
    let t467 := Classical.byContradiction fun x => (p2 1 4 6 7 8 l14 l46 l67 l78) f146 x f678
    let t234 := Classical.byContradiction fun x => d32 t012 f146 t467 t235 f456 x f123
    let f246 := fun x => (q2 2 3 4 6 l23 l34 l46) t234 f236 x
    let f346 := fun x => (q6 2 3 4 6 l23 l34 l46) t234 f236 x
    let f457 := fun x => (p1 2 3 4 5 7 l23 l34 l45 l57) t234 t345 x
    let f023 := fun x => (p1 0 2 3 4 5 l02 l23 l34 l45) x t234 t345
    let t468 := Classical.byContradiction fun x => (p2 1 2 4 6 8 l12 l24 l46 l68) f124 f246 x
    let t013 := Classical.byContradiction fun x => (p2 0 1 3 4 6 l01 l13 l34 l46) x f134 f346
    let f016 := fun x => (p6 0 1 2 3 6 l01 l12 l23 l36) x f023 f236
    let t578 := Classical.byContradiction fun x => (p7 4 5 6 7 8 l45 l56 l67 l78) t468 f457 x
    let t167 := Classical.byContradiction fun x => (p2 0 1 6 7 8 l01 l16 l67 l78) f016 x f678
    let f357 := fun x => (p1 2 3 5 7 8 l23 l35 l57 l78) t235 x t578
    let t257 := Classical.byContradiction fun x => (p8 1 2 5 6 7 l12 l25 l56 l67) t167 f125 x
    let t135 := Classical.byContradiction fun x => (p8 1 3 5 6 7 l13 l35 l56 l67) t167 x f357
    let f025 := fun x => (p1 0 2 5 7 8 l02 l25 l57 l78) x t257 t578
    (p4 0 1 2 3 5 l01 l12 l23 l35) f025 t013 t135
  have d34 : ¬ A 1 2 5 → ¬ A 1 2 4 → ¬ A 1 2 3 → A 0 1 2 → ¬ A 1 3 4 → False :=
    fun f125 f124 f123 t012 f134 =>
    let f456 := fun x => d17 t012 f124 x f123 f125
    let t245 := Classical.byContradiction fun x => (p2 1 2 4 5 6 l12 l24 l45 l56) f124 x f456
    let f678 := fun x => d26 f125 f124 x t012 f123 f456 f134
    let t567 := Classical.byContradiction fun x => (p2 4 5 6 7 8 l45 l56 l67 l78) f456 x f678
    let f235 := fun x => d33 f125 f124 f678 x f456 f123 t567 t012 f134
    let f234 := fun x => (q2 2 3 4 5 l23 l34 l45) x f235 t245
    let t356 := Classical.byContradiction fun x => (p2 1 2 3 5 6 l12 l23 l35 l56) f123 f235 x
    let f145 := fun x => (p8 1 2 3 4 5 l12 l23 l34 l45) x f123 f235
    let f035 := fun x => (p1 0 3 5 6 7 l03 l35 l56 l67) x t356 t567
    let f146 := fun x => (q5 1 4 5 6 l14 l45 l56) f145 x f456
    let t568 := Classical.byContradiction fun x => (p2 1 4 5 6 8 l14 l45 l56 l68) f145 f456 x
    let t014 := Classical.byContradiction fun x => (p2 0 1 4 5 6 l01 l14 l45 l56) x f145 f456
    let f024 := fun x => (p4 0 2 3 4 5 l02 l23 l34 l45) f035 x t245
    let t467 := Classical.byContradiction fun x => (p2 1 4 6 7 8 l14 l46 l67 l78) f146 x f678
    let t378 := Classical.byContradiction fun x => (p5 3 5 6 7 8 l35 l56 l67 l78) x t356 t568
    let t023 := Classical.byContradiction fun x => (p6 0 1 2 3 4 l01 l12 l23 l34) t014 x f234
    let f237 := fun x => (p1 0 2 3 7 8 l02 l23 l37 l78) t023 x t378
    let f167 := fun x => (p8 1 2 3 6 7 l12 l23 l36 l67) x f123 f237
    let f246 := fun x => (p3 2 3 4 6 7 l23 l34 l46 l67) f237 x t467
    let t016 := Classical.byContradiction fun x => (p2 0 1 6 7 8 l01 l16 l67 l78) x f167 f678
    (p6 0 1 2 4 6 l01 l12 l24 l46) t016 f024 f246
  have d35 : ¬ A 1 2 5 → False :=
    fun f125 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let f134 := fun x => (p3 1 2 3 4 5 l12 l23 l34 l45) f125 x t345
    let f123 := fun x => d10 f125 x f134
    let f124 := fun x => (q1 1 2 3 4 l12 l23 l34) f123 x f134
    let f012 := fun x => d34 f125 f124 f123 x f134
    let t256 := Classical.byContradiction fun x => (p2 0 1 2 5 6 l01 l12 l25 l56) f012 f125 x
    let f045 := fun x => (p8 0 1 2 4 5 l01 l12 l24 l45) x f012 f125
    let t234 := Classical.byContradiction fun x => (p2 0 1 2 3 4 l01 l12 l23 l34) f012 f123 x
    let f013 := fun x => (q5 0 1 2 3 l01 l12 l23) f012 x f123
    let f456 := fun x => (p1 2 3 4 5 6 l23 l34 l45 l56) t234 t345 x
    let t346 := Classical.byContradiction fun x => (p2 0 1 3 4 6 l01 l13 l34 l46) f013 f134 x
    let t567 := Classical.byContradiction fun x => (p2 0 4 5 6 7 l04 l45 l56 l67) f045 f456 x
    let f046 := fun x => (q5 0 4 5 6 l04 l45 l56) f045 x f456
    let f467 := fun x => (p1 2 3 4 6 7 l23 l34 l46 l67) t234 t346 x
    let f678 := fun x => (p1 2 5 6 7 8 l25 l56 l67 l78) t256 t567 x
    (p2 0 4 6 7 8 l04 l46 l67 l78) f046 f467 f678
  have d36 : A 4 6 7 → ¬ A 4 5 7 → ¬ A 0 1 2 → ¬ A 1 2 4 → ¬ A 3 4 6 → False :=
    fun t467 f457 f012 f124 f346 =>
    let t125 := Classical.byContradiction fun x => d35 x
    let f034 := fun x => (p8 0 1 2 3 4 l01 l12 l23 l34) x f012 f124
    let t246 := Classical.byContradiction fun x => (p2 0 1 2 4 6 l01 l12 l24 l46) f012 f124 x
    let t468 := Classical.byContradiction fun x => (p2 0 3 4 6 8 l03 l34 l46 l68) f034 f346 x
    let t257 := Classical.byContradiction fun x => (p4 2 4 5 6 7 l24 l45 l56 l67) x t246 t467
    let t578 := Classical.byContradiction fun x => (p7 4 5 6 7 8 l45 l56 l67 l78) t468 f457 x
    (p1 1 2 5 7 8 l12 l25 l57 l78) t125 t257 t578
  have d37 : ¬ A 6 7 8 → ¬ A 2 5 6 → ¬ A 0 1 2 → ¬ A 1 2 3 → False :=
    fun f678 f256 f012 f123 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t125 := Classical.byContradiction fun x => d35 x
    let t238 := Classical.byContradiction fun x => (p2 0 1 2 3 8 l01 l12 l23 l38) f012 f123 x
    let t236 := Classical.byContradiction fun x => (p2 0 1 2 3 6 l01 l12 l23 l36) f012 f123 x
    let t234 := Classical.byContradiction fun x => (p2 0 1 2 3 4 l01 l12 l23 l34) f012 f123 x
    let t267 := Classical.byContradiction fun x => (p6 2 3 6 7 8 l23 l36 l67 l78) t238 x f678
    let f346 := fun x => (p5 2 3 4 5 6 l23 l34 l45 l56) f256 t234 x
    let f457 := fun x => (p1 2 3 4 5 7 l23 l34 l45 l57) t234 t345 x
    let t467 := Classical.byContradiction fun x => (p2 3 4 6 7 8 l34 l46 l67 l78) f346 x f678
    let t124 := Classical.byContradiction fun x => d36 t467 f457 f012 x f346
    let f246 := fun x => (p1 1 2 4 6 7 l12 l24 l46 l67) t124 x t467
    let t468 := Classical.byContradiction fun x => (p6 2 3 4 6 8 l23 l34 l46 l68) t238 f246 x
    let t578 := Classical.byContradiction fun x => (p7 4 5 6 7 8 l45 l56 l67 l78) t468 f457 x
    let f257 := fun x => (p1 1 2 5 7 8 l12 l25 l57 l78) t125 x t578
    let f367 := fun x => (p4 2 3 5 6 7 l23 l35 l56 l67) f257 t236 x
    let t036 := Classical.byContradiction fun x => (p2 0 3 6 7 8 l03 l36 l67 l78) x f367 f678
    let t126 := Classical.byContradiction fun x => (p8 0 1 2 3 6 l01 l12 l23 l36) t036 f012 x
    let t034 := Classical.byContradiction fun x => (q5 0 3 4 6 l03 l34 l46) x t036 f346
    let t157 := Classical.byContradiction fun x => (p4 1 2 5 6 7 l12 l25 l56 l67) x t126 t267
    let t015 := Classical.byContradiction fun x => (p3 0 1 3 4 5 l01 l13 l34 l45) x t034 t345
    (p1 0 1 5 7 8 l01 l15 l57 l78) t015 t157 t578
  have d38 : ¬ A 6 7 8 → A 2 3 4 → ¬ A 2 5 7 → ¬ A 2 5 8 → ¬ A 2 5 6 → ¬ A 1 2 3 → ¬ A 1 2 4 → False :=
    fun f678 t234 f257 f258 f256 f123 f124 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let f347 := fun x => (p5 2 3 4 5 7 l23 l34 l45 l57) f257 t234 x
    let f346 := fun x => (p5 2 3 4 5 6 l23 l34 l45 l56) f256 t234 x
    let f023 := fun x => (p1 0 2 3 4 5 l02 l23 l34 l45) x t234 t345
    let t467 := Classical.byContradiction fun x => (p2 3 4 6 7 8 l34 l46 l67 l78) f346 x f678
    let f246 := fun x => (p4 2 4 5 6 7 l24 l45 l56 l67) f257 x t467
    let f136 := fun x => (p7 1 2 3 4 6 l12 l23 l34 l46) x f124 f246
    let t367 := Classical.byContradiction fun x => (p2 1 3 6 7 8 l13 l36 l67 l78) f136 x f678
    let f236 := fun x => (p4 2 3 5 6 7 l23 l35 l56 l67) f257 x t367
    let t368 := Classical.byContradiction fun x => (p2 1 2 3 6 8 l12 l23 l36 l68) f123 f236 x
    let f016 := fun x => (p6 0 1 2 3 6 l01 l12 l23 l36) x f023 f236
    let t478 := Classical.byContradiction fun x => (p7 3 4 6 7 8 l34 l46 l67 l78) t368 f347 x
    let t167 := Classical.byContradiction fun x => (p2 0 1 6 7 8 l01 l16 l67 l78) f016 x f678
    let f247 := fun x => (p4 2 4 5 7 8 l24 l45 l57 l78) f258 x t478
    (p8 1 2 4 6 7 l12 l24 l46 l67) t167 f124 f247
  have d39 : ¬ A 6 7 8 → A 2 4 5 → ¬ A 2 5 6 → A 2 3 5 → ¬ A 1 2 3 → False :=
    fun f678 t245 f256 t235 f123 =>
    let t125 := Classical.byContradiction fun x => d35 x
    let t012 := Classical.byContradiction fun x => d37 f678 f256 x f123
    let f124 := fun x => (p1 0 1 2 4 5 l01 l12 l24 l45) t012 x t245
    let f258 := fun x => (p1 0 1 2 5 8 l01 l12 l25 l58) t012 t125 x
    let f257 := fun x => (p1 0 1 2 5 7 l01 l12 l25 l57) t012 t125 x
    let f357 := fun x => (q8 2 3 5 7 l23 l35 l57) t235 f257 x
    let f234 := fun x => d38 f678 x f257 f258 f256 f123 f124
    let t348 := Classical.byContradiction fun x => (p2 1 2 3 4 8 l12 l23 l34 l48) f123 f234 x
    let t346 := Classical.byContradiction fun x => (p2 1 2 3 4 6 l12 l23 l34 l46) f123 f234 x
    let t367 := Classical.byContradiction fun x => (p6 3 4 6 7 8 l34 l46 l67 l78) t348 x f678
    let f467 := fun x => (p4 3 4 5 6 7 l34 l45 l56 l67) f357 t346 x
    let f236 := fun x => (p4 2 3 5 6 7 l23 l35 l56 l67) f257 x t367
    let t146 := Classical.byContradiction fun x => (p2 1 4 6 7 8 l14 l46 l67 l78) x f467 f678
    (p8 1 2 3 4 6 l12 l23 l34 l46) t146 f123 f236
  have d40 : ¬ A 6 7 8 → ¬ A 1 2 3 → False :=
    fun f678 f123 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t125 := Classical.byContradiction fun x => d35 x
    let t235 := Classical.byContradiction fun x => (q5 1 2 3 5 l12 l23 l35) f123 t125 x
    let t245 := Classical.byContradiction fun x => (q4 2 3 4 5 l23 l34 l45) t235 x t345
    let t256 := Classical.byContradiction fun x => d39 f678 t245 x t235 f123
    let f567 := fun x => (p1 1 2 5 6 7 l12 l25 l56 l67) t125 t256 x
    let f012 := fun x => (p1 0 1 2 5 6 l01 l12 l25 l56) x t125 t256
    let t456 := Classical.byContradiction fun x => (p2 4 5 6 7 8 l45 l56 l67 l78) x f567 f678
    let t234 := Classical.byContradiction fun x => (p2 0 1 2 3 4 l01 l12 l23 l34) f012 f123 x
    (p1 2 3 4 5 6 l23 l34 l45 l56) t234 t345 t456
  have d41 : ¬ A 6 7 8 → ¬ A 5 7 8 → A 4 5 6 → ¬ A 0 1 2 → ¬ A 2 3 4 → ¬ A 3 6 7 → False :=
    fun f678 f578 t456 f012 f234 f367 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let f348 := fun x => (p6 3 4 6 7 8 l34 l46 l67 l78) x f367 f678
    let f457 := fun x => (p5 3 4 5 6 7 l34 l45 l56 l67) f367 t345 x
    let f248 := fun x => (q7 2 3 4 8 l23 l34 l48) f234 x f348
    let t245 := Classical.byContradiction fun x => (p2 2 4 5 7 8 l24 l45 l57 l78) x f457 f578
    let t124 := Classical.byContradiction fun x => (p2 0 1 2 4 8 l01 l12 l24 l48) f012 x f248
    (p1 1 2 4 5 6 l12 l24 l45 l56) t124 t245 t456
  have d42 : ¬ A 6 7 8 → A 4 5 6 → ¬ A 0 1 2 → ¬ A 2 3 4 → A 1 2 3 → False :=
    fun f678 t456 f012 f234 t123 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t125 := Classical.byContradiction fun x => d35 x
    let f134 := fun x => (p1 1 3 4 5 6 l13 l34 l45 l56) x t345 t456
    let f568 := fun x => (p1 3 4 5 6 8 l34 l45 l56 l68) t345 t456 x
    let f567 := fun x => (p1 3 4 5 6 7 l34 l45 l56 l67) t345 t456 x
    let f578 := fun x => (q3 5 6 7 8 l56 l67 l78) f568 x f678
    let t056 := Classical.byContradiction fun x => (p2 0 5 6 7 8 l05 l56 l67 l78) x f567 f678
    let t256 := Classical.byContradiction fun x => (p2 2 5 6 7 8 l25 l56 l67 l78) x f567 f678
    let t136 := Classical.byContradiction fun x => (p4 1 2 3 5 6 l12 l23 l35 l56) x t125 t256
    let t367 := Classical.byContradiction fun x => d41 f678 f578 t456 f012 f234 x
    let f013 := fun x => (p1 0 1 3 6 7 l01 l13 l36 l67) x t136 t367
    let f236 := fun x => (p1 1 2 3 6 7 l12 l23 l36 l67) t123 x t367
    let f024 := fun x => (p7 0 1 2 3 4 l01 l12 l23 l34) x f013 f134
    let f245 := fun x => (p3 2 3 4 5 6 l23 l34 l45 l56) f236 x t456
    let t246 := Classical.byContradiction fun x => (p8 0 2 4 5 6 l02 l24 l45 l56) t056 f024 x
    let t124 := Classical.byContradiction fun x => (q5 1 2 4 5 l12 l24 l45) x t125 f245
    let t458 := Classical.byContradiction fun x => (p2 0 2 4 5 8 l02 l24 l45 l58) f024 f245 x
    d7 t458 t367 t124 t246
  have d43 : ¬ A 6 7 8 → ¬ A 2 5 6 → ¬ A 0 1 2 → ¬ A 4 6 7 → ¬ A 4 5 6 → ¬ A 2 3 5 → A 5 6 7 → False :=
    fun f678 f256 f012 f467 f456 f235 t567 =>
    let t246 := Classical.byContradiction fun x => (p2 2 4 6 7 8 l24 l46 l67 l78) x f467 f678
    let t046 := Classical.byContradiction fun x => (p2 0 4 6 7 8 l04 l46 l67 l78) x f467 f678
    let t245 := Classical.byContradiction fun x => (q5 2 4 5 6 l24 l45 l56) x t246 f456
    let t356 := Classical.byContradiction fun x => (p7 2 3 4 5 6 l23 l34 l45 l56) t246 f235 x
    let t025 := Classical.byContradiction fun x => (p7 0 2 4 5 6 l02 l24 l45 l56) t046 x f256
    let t126 := Classical.byContradiction fun x => (p8 0 1 2 4 6 l01 l12 l24 l46) t046 f012 x
    let f135 := fun x => (p1 1 3 5 6 7 l13 l35 l56 l67) x t356 t567
    let f124 := fun x => (p4 1 2 3 4 5 l12 l23 l34 l45) f135 x t245
    let t013 := Classical.byContradiction fun x => (p7 0 1 2 3 5 l01 l12 l23 l35) t025 x f135
    let t248 := Classical.byContradiction fun x => (p2 0 1 2 4 8 l01 l12 l24 l48) f012 f124 x
    let t568 := Classical.byContradiction fun x => (p6 2 4 5 6 8 l24 l45 l56 l68) t248 f256 x
    let t267 := Classical.byContradiction fun x => (p6 2 4 6 7 8 l24 l46 l67 l78) t248 x f678
    let t378 := Classical.byContradiction fun x => (p5 3 5 6 7 8 l35 l56 l67 l78) x t356 t568
    let t137 := Classical.byContradiction fun x => (p4 1 2 3 6 7 l12 l23 l36 l67) x t126 t267
    (p1 0 1 3 7 8 l01 l13 l37 l78) t013 t137 t378
  have d44 : A 4 6 7 → ¬ A 1 2 4 → ¬ A 0 1 2 → ¬ A 2 3 5 → ¬ A 2 5 6 → A 1 2 3 → False :=
    fun t467 f124 f012 f235 f256 t123 =>
    let t248 := Classical.byContradiction fun x => (p2 0 1 2 4 8 l01 l12 l24 l48) f012 f124 x
    let t246 := Classical.byContradiction fun x => (p2 0 1 2 4 6 l01 l12 l24 l46) f012 f124 x
    let t568 := Classical.byContradiction fun x => (p6 2 4 5 6 8 l24 l45 l56 l68) t248 f256 x
    let t356 := Classical.byContradiction fun x => (p7 2 3 4 5 6 l23 l34 l45 l56) t246 f235 x
    let t237 := Classical.byContradiction fun x => (p3 2 3 4 6 7 l23 l34 l46 l67) x t246 t467
    let t378 := Classical.byContradiction fun x => (p5 3 5 6 7 8 l35 l56 l67 l78) x t356 t568
    (p1 1 2 3 7 8 l12 l23 l37 l78) t123 t237 t378
  have d45 : ¬ A 0 3 5 → ¬ A 1 4 6 → ¬ A 2 6 7 → ¬ A 4 5 6 → ¬ A 6 7 8 → False :=
    fun f035 f146 f267 f456 f678 =>
    let t026 := Classical.byContradiction fun x => (p2 0 2 6 7 8 l02 l26 l67 l78) x f267 f678
    let t126 := Classical.byContradiction fun x => (p2 1 2 6 7 8 l12 l26 l67 l78) x f267 f678
    let t014 := Classical.byContradiction fun x => (p7 0 1 2 4 6 l01 l12 l24 l46) t026 x f146
    let t145 := Classical.byContradiction fun x => (p6 1 2 4 5 6 l12 l24 l45 l56) t126 x f456
    (p4 0 1 3 4 5 l01 l13 l34 l45) f035 t014 t145
  have d46 : A 4 6 7 → A 1 2 4 → A 3 5 6 → ¬ A 0 1 2 → ¬ A 4 5 6 → A 5 6 7 → ¬ A 6 7 8 → False :=
    fun t467 t124 t356 f012 f456 t567 f678 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t125 := Classical.byContradiction fun x => d35 x
    let t346 := Classical.byContradiction fun x => (q3 3 4 5 6 l34 l45 l56) x t356 f456
    let f135 := fun x => (p1 1 3 5 6 7 l13 l35 l56 l67) x t356 t567
    let f035 := fun x => (p1 0 3 5 6 7 l03 l35 l56 l67) x t356 t567
    let f134 := fun x => (p1 1 3 4 6 7 l13 l34 l46 l67) x t346 t467
    let f245 := fun x => (p4 1 2 3 4 5 l12 l23 l34 l45) f135 t124 x
    let t568 := Classical.byContradiction fun x => (p2 2 4 5 6 8 l24 l45 l56 l68) f245 f456 x
    let t024 := Classical.byContradiction fun x => (p2 0 2 4 5 6 l02 l24 l45 l56) x f245 f456
    let t378 := Classical.byContradiction fun x => (p5 3 5 6 7 8 l35 l56 l67 l78) x t356 t568
    let t013 := Classical.byContradiction fun x => (p7 0 1 2 3 4 l01 l12 l23 l34) t024 x f134
    let f137 := fun x => (p1 0 1 3 7 8 l01 l13 l37 l78) t013 x t378
    let f146 := fun x => (p3 1 3 4 6 7 l13 l34 l46 l67) f137 x t467
    let f257 := fun x => (p4 1 2 3 5 7 l12 l23 l35 l57) f137 t125 x
    let t267 := Classical.byContradiction fun x => d45 f035 f146 x f456 f678
    let t457 := Classical.byContradiction fun x => (p8 2 4 5 6 7 l24 l45 l56 l67) t267 f245 x
    let f126 := fun x => (p4 1 2 3 6 7 l12 l23 l36 l67) f137 x t267
    let f578 := fun x => (p1 3 4 5 7 8 l34 l45 l57 l78) t345 t457 x
    let t268 := Classical.byContradiction fun x => (p2 0 1 2 6 8 l01 l12 l26 l68) f012 f126 x
    (p7 2 5 6 7 8 l25 l56 l67 l78) t268 f257 f578
  have d47 : ¬ A 6 7 8 → A 3 5 7 → ¬ A 0 1 2 → ¬ A 3 5 6 → ¬ A 1 3 4 → ¬ A 4 5 6 → ¬ A 2 4 5 → False :=
    fun f678 t357 f012 f356 f134 f456 f245 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t125 := Classical.byContradiction fun x => d35 x
    let t024 := Classical.byContradiction fun x => (p2 0 2 4 5 6 l02 l24 l45 l56) x f245 f456
    let t013 := Classical.byContradiction fun x => (p7 0 1 2 3 4 l01 l12 l23 l34) t024 x f134
    let f135 := fun x => (p1 0 1 3 5 7 l01 l13 l35 l57) t013 x t357
    let f126 := fun x => (p6 1 2 3 5 6 l12 l23 l35 l56) x f135 f356
    let t267 := Classical.byContradiction fun x => (p2 1 2 6 7 8 l12 l26 l67 l78) f126 x f678
    let t268 := Classical.byContradiction fun x => (p2 0 1 2 6 8 l01 l12 l26 l68) f012 f126 x
    let t457 := Classical.byContradiction fun x => (p8 2 4 5 6 7 l24 l45 l56 l67) t267 f245 x
    let t458 := Classical.byContradiction fun x => (p8 2 4 5 6 8 l24 l45 l56 l68) t268 f245 x
    let f578 := fun x => (p1 3 4 5 7 8 l34 l45 l57 l78) t345 t457 x
    let t378 := Classical.byContradiction fun x => (p5 3 4 5 7 8 l34 l45 l57 l78) x t345 t458
    let t257 := Classical.byContradiction fun x => (p7 2 5 6 7 8 l25 l56 l67 l78) t268 x f578
    let f137 := fun x => (p1 0 1 3 7 8 l01 l13 l37 l78) t013 x t378
    (p4 1 2 3 5 7 l12 l23 l35 l57) f137 t125 t257
  have d48 : ¬ A 6 7 8 → A 3 5 7 → ¬ A 0 1 2 → ¬ A 3 5 6 → ¬ A 2 4 6 → A 1 2 4 → ¬ A 4 5 6 → ¬ A 1 3 4 → False :=
    fun f678 t357 f012 f356 f246 t124 f456 f134 =>
    let t245 := Classical.byContradiction fun x => d47 f678 t357 f012 f356 f134 f456 x
    let f457 := fun x => (p1 1 2 4 5 7 l12 l24 l45 l57) t124 t245 x
    let t135 := Classical.byContradiction fun x => (p4 1 2 3 4 5 l12 l23 l34 l45) x t124 t245
    let f578 := fun x => (p1 1 3 5 7 8 l13 l35 l57 l78) t135 t357 x
    let f013 := fun x => (p1 0 1 3 5 7 l01 l13 l35 l57) x t135 t357
    let f468 := fun x => (p7 4 5 6 7 8 l45 l56 l67 l78) x f457 f578
    let f024 := fun x => (p7 0 1 2 3 4 l01 l12 l23 l34) x f013 f134
    (p2 0 2 4 6 8 l02 l24 l46 l68) f024 f246 f468
  have d49 : ¬ A 6 7 8 → ¬ A 2 3 5 → ¬ A 0 1 2 → A 4 6 7 → ¬ A 1 3 4 → ¬ A 2 4 6 → ¬ A 3 5 6 → ¬ A 4 5 6 → A 1 2 4 → False :=
    fun f678 f235 f012 t467 f134 f246 f356 f456 t124 =>
    let f357 := fun x => d48 f678 x f012 f356 f246 t124 f456 f134
    let f346 := fun x => (p4 3 4 5 6 7 l34 l45 l56 l67) f357 x t467
    let f267 := fun x => (p8 2 3 5 6 7 l23 l35 l56 l67) x f235 f357
    let f126 := fun x => (p6 1 2 3 4 6 l12 l23 l34 l46) x f134 f346
    (p2 1 2 6 7 8 l12 l26 l67 l78) f126 f267 f678
  have d50 : ¬ A 6 7 8 → ¬ A 2 5 6 → ¬ A 0 1 2 → ¬ A 4 5 6 → ¬ A 2 3 5 → A 5 6 7 → A 1 2 3 → ¬ A 2 3 4 → False :=
    fun f678 f256 f012 f456 f235 t567 t123 f234 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let f236 := fun x => (q1 2 3 5 6 l23 l35 l56) f235 x f256
    let t367 := Classical.byContradiction fun x => (p2 2 3 6 7 8 l23 l36 l67 l78) f236 x f678
    let t467 := Classical.byContradiction fun x => d43 f678 f256 f012 x f456 f235 t567
    let t124 := Classical.byContradiction fun x => d44 t467 x f012 f235 f256 t123
    let f246 := fun x => (p1 1 2 4 6 7 l12 l24 l46 l67) t124 x t467
    let f356 := fun x => d46 t467 t124 x f012 f456 t567 f678
    let t134 := Classical.byContradiction fun x => d49 f678 f235 f012 t467 x f246 f356 f456 t124
    let t135 := Classical.byContradiction fun x => (q6 1 3 4 5 l13 l34 l45) t134 x t345
    let f346 := fun x => (p1 1 3 4 6 7 l13 l34 l46 l67) t134 x t467
    let f457 := fun x => (p1 1 3 4 5 7 l13 l34 l45 l57) t134 t345 x
    let f013 := fun x => (p1 0 1 3 4 5 l01 l13 l34 l45) x t134 t345
    let t468 := Classical.byContradiction fun x => (p2 2 3 4 6 8 l23 l34 l46 l68) f234 f346 x
    let t578 := Classical.byContradiction fun x => (p7 4 5 6 7 8 l45 l56 l67 l78) t468 f457 x
    let f357 := fun x => (p1 1 3 5 7 8 l13 l35 l57 l78) t135 x t578
    let f267 := fun x => (p8 2 3 5 6 7 l23 l35 l56 l67) x f235 f357
    let t026 := Classical.byContradiction fun x => (p2 0 2 6 7 8 l02 l26 l67 l78) x f267 f678
    let t034 := Classical.byContradiction fun x => (p6 0 2 3 4 6 l02 l23 l34 l46) t026 x f346
    let t136 := Classical.byContradiction fun x => (p7 0 1 2 3 6 l01 l12 l23 l36) t026 f013 x
    let t015 := Classical.byContradiction fun x => (p3 0 1 3 4 5 l01 l13 l34 l45) x t034 t345
    let t157 := Classical.byContradiction fun x => (p4 1 3 5 6 7 l13 l35 l56 l67) x t136 t367
    (p1 0 1 5 7 8 l01 l15 l57 l78) t015 t157 t578
  have d51 : A 1 3 4 → ¬ A 1 3 6 → ¬ A 1 5 7 → ¬ A 2 3 4 → ¬ A 6 7 8 → False :=
    fun t134 f136 f157 f234 f678 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let f013 := fun x => (p1 0 1 3 4 5 l01 l13 l34 l45) x t134 t345
    let f347 := fun x => (p5 1 3 4 5 7 l13 l34 l45 l57) f157 t134 x
    let f026 := fun x => (p7 0 1 2 3 6 l01 l12 l23 l36) x f013 f136
    let f267 := fun x => (p8 2 3 4 6 7 l23 l34 l46 l67) x f234 f347
    (p2 0 2 6 7 8 l02 l26 l67 l78) f026 f267 f678
  have d52 : ¬ A 3 5 8 → A 4 6 7 → ¬ A 0 1 2 → ¬ A 3 5 7 → ¬ A 4 5 7 → A 2 3 5 → ¬ A 2 3 4 → ¬ A 6 7 8 → False :=
    fun f358 t467 f012 f357 f457 t235 f234 f678 =>
    let f346 := fun x => (p4 3 4 5 6 7 l34 l45 l56 l67) f357 x t467
    let t124 := Classical.byContradiction fun x => d36 t467 f457 f012 x f346
    let t023 := Classical.byContradiction fun x => (p2 0 2 3 4 6 l02 l23 l34 l46) x f234 f346
    let f236 := fun x => (q5 2 3 4 6 l23 l34 l46) f234 x f346
    let t468 := Classical.byContradiction fun x => (p2 2 3 4 6 8 l23 l34 l46 l68) f234 f346 x
    let t015 := Classical.byContradiction fun x => (p3 0 1 2 3 5 l01 l12 l23 l35) x t023 t235
    let t367 := Classical.byContradiction fun x => (p2 2 3 6 7 8 l23 l36 l67 l78) f236 x f678
    let t578 := Classical.byContradiction fun x => (p7 4 5 6 7 8 l45 l56 l67 l78) t468 f457 x
    let f157 := fun x => (p1 0 1 5 7 8 l01 l15 l57 l78) t015 x t578
    let f247 := fun x => (p5 1 2 4 5 7 l12 l24 l45 l57) f157 t124 x
    let f136 := fun x => (p4 1 3 5 6 7 l13 l35 l56 l67) f157 x t367
    let f134 := fun x => d51 x f136 f157 f234 f678
    let f126 := fun x => (p6 1 2 3 4 6 l12 l23 l34 l46) x f134 f346
    let t267 := Classical.byContradiction fun x => (p2 1 2 6 7 8 l12 l26 l67 l78) f126 x f678
    let t268 := Classical.byContradiction fun x => (p2 0 1 2 6 8 l01 l12 l26 l68) f012 f126 x
    let t347 := Classical.byContradiction fun x => (p8 2 3 4 6 7 l23 l34 l46 l67) t267 f234 x
    let t478 := Classical.byContradiction fun x => (p7 2 4 6 7 8 l24 l46 l67 l78) t268 f247 x
    (p4 3 4 5 7 8 l34 l45 l57 l78) f358 t347 t478
  have d53 : A 0 1 5 → A 5 6 7 → ¬ A 0 1 2 → A 2 4 6 → A 1 2 6 → ¬ A 3 5 7 → A 1 2 3 → ¬ A 6 7 8 → False :=
    fun t015 t567 f012 t246 t126 f357 t123 f678 =>
    let f156 := fun x => (p1 0 1 5 6 7 l01 l15 l56 l67) t015 x t567
    let f236 := fun x => (p5 1 2 3 5 6 l12 l23 l35 l56) f156 t123 x
    let f124 := fun x => (p5 1 2 4 5 6 l12 l24 l45 l56) f156 x t246
    let t248 := Classical.byContradiction fun x => (p2 0 1 2 4 8 l01 l12 l24 l48) f012 f124 x
    let t368 := Classical.byContradiction fun x => (p7 2 3 4 6 8 l23 l34 l46 l68) t248 f236 x
    let t267 := Classical.byContradiction fun x => (p6 2 4 6 7 8 l24 l46 l67 l78) t248 x f678
    let t578 := Classical.byContradiction fun x => (p7 3 5 6 7 8 l35 l56 l67 l78) t368 f357 x
    let t157 := Classical.byContradiction fun x => (p4 1 2 5 6 7 l12 l25 l56 l67) x t126 t267
    (p1 0 1 5 7 8 l01 l15 l57 l78) t015 t157 t578
  have d54 : ¬ A 6 7 8 → ¬ A 2 3 4 → ¬ A 0 1 2 → A 1 2 3 → False :=
    fun f678 f234 f012 t123 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t125 := Classical.byContradiction fun x => d35 x
    let f456 := fun x => d42 f678 x f012 f234 t123
    let t567 := Classical.byContradiction fun x => (p2 4 5 6 7 8 l45 l56 l67 l78) f456 x f678
    let f256 := fun x => (p1 1 2 5 6 7 l12 l25 l56 l67) t125 x t567
    let t235 := Classical.byContradiction fun x => d50 f678 f256 f012 f456 x t567 t123 f234
    let f358 := fun x => (p1 1 2 3 5 8 l12 l23 l35 l58) t123 t235 x
    let f357 := fun x => (p1 1 2 3 5 7 l12 l23 l35 l57) t123 t235 x
    let f457 := fun x => (q8 3 4 5 7 l34 l45 l57) t345 f357 x
    let f467 := fun x => d52 f358 x f012 f357 f457 t235 f234 f678
    let t246 := Classical.byContradiction fun x => (p2 2 4 6 7 8 l24 l46 l67 l78) x f467 f678
    let t046 := Classical.byContradiction fun x => (p2 0 4 6 7 8 l04 l46 l67 l78) x f467 f678
    let t126 := Classical.byContradiction fun x => (p8 0 1 2 4 6 l01 l12 l24 l46) t046 f012 x
    let f015 := fun x => d53 x t567 f012 t246 t126 f357 t123 f678
    let f023 := fun x => (p3 0 1 2 3 5 l01 l12 l23 l35) f015 x t235
    let t348 := Classical.byContradiction fun x => (p2 0 2 3 4 8 l02 l23 l34 l48) f023 f234 x
    let t236 := Classical.byContradiction fun x => (p8 0 2 3 4 6 l02 l23 l34 l46) t046 f023 x
    let t367 := Classical.byContradiction fun x => (p6 3 4 6 7 8 l34 l46 l67 l78) t348 x f678
    (p1 1 2 3 6 7 l12 l23 l36 l67) t123 t236 t367
  have d55 : ¬ A 6 7 8 → A 1 2 4 → ¬ A 1 3 4 → A 4 6 7 → A 0 1 2 → False :=
    fun f678 t124 f134 t467 t012 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t034 := Classical.byContradiction fun x => (p5 0 1 2 3 4 l01 l12 l23 l34) x t012 t124
    let f245 := fun x => (p1 0 1 2 4 5 l01 l12 l24 l45) t012 t124 x
    let f457 := fun x => (p1 0 3 4 5 7 l03 l34 l45 l57) t034 t345 x
    let f346 := fun x => (p1 0 3 4 6 7 l03 l34 l46 l67) t034 x t467
    let f267 := fun x => (p8 2 4 5 6 7 l24 l45 l56 l67) x f245 f457
    let f126 := fun x => (p6 1 2 3 4 6 l12 l23 l34 l46) x f134 f346
    (p2 1 2 6 7 8 l12 l26 l67 l78) f126 f267 f678
  have d56 : ¬ A 6 7 8 → False :=
    fun f678 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t125 := Classical.byContradiction fun x => d35 x
    let t123 := Classical.byContradiction fun x => d40 f678 x
    let f234 := fun x => (p1 1 2 3 4 5 l12 l23 l34 l45) t123 x t345
    let t012 := Classical.byContradiction fun x => d54 f678 f234 x t123
    let t013 := Classical.byContradiction fun x => (q6 0 1 2 3 l01 l12 l23) t012 x t123
    let f235 := fun x => (p1 0 1 2 3 5 l01 l12 l23 l35) t012 t123 x
    let f256 := fun x => (p1 0 1 2 5 6 l01 l12 l25 l56) t012 t125 x
    let f257 := fun x => (p1 0 1 2 5 7 l01 l12 l25 l57) t012 t125 x
    let t035 := Classical.byContradiction fun x => (p5 0 1 2 3 5 l01 l12 l23 l35) x t012 t125
    let f134 := fun x => (p1 0 1 3 4 5 l01 l13 l34 l45) t013 x t345
    let t567 := Classical.byContradiction fun x => (p2 2 5 6 7 8 l25 l56 l67 l78) f256 x f678
    let f356 := fun x => (p1 0 3 5 6 7 l03 l35 l56 l67) t035 x t567
    let f246 := fun x => (p7 2 3 4 5 6 l23 l34 l45 l56) x f235 f356
    let t467 := Classical.byContradiction fun x => (p2 2 4 6 7 8 l24 l46 l67 l78) f246 x f678
    let f124 := fun x => d55 f678 x f134 t467 t012
    let t245 := Classical.byContradiction fun x => (q5 1 2 4 5 l12 l24 l45) f124 t125 x
    let t468 := Classical.byContradiction fun x => (p2 1 2 4 6 8 l12 l24 l46 l68) f124 f246 x
    let f126 := fun x => (q5 1 2 4 6 l12 l24 l46) f124 x f246
    let f457 := fun x => (q8 2 4 5 7 l24 l45 l57) t245 f257 x
    let t578 := Classical.byContradiction fun x => (p7 4 5 6 7 8 l45 l56 l67 l78) t468 f457 x
    let t267 := Classical.byContradiction fun x => (p2 1 2 6 7 8 l12 l26 l67 l78) f126 x f678
    let f357 := fun x => (p1 0 3 5 7 8 l03 l35 l57 l78) t035 x t578
    (p8 2 3 5 6 7 l23 l35 l56 l67) t267 f235 f357
  have d57 : A 0 1 2 → ¬ A 2 3 8 → A 4 5 8 → False :=
    fun t012 f238 t458 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t125 := Classical.byContradiction fun x => d35 x
    let f245 := fun x => (p3 2 3 4 5 8 l23 l34 l45 l58) f238 x t458
    let f034 := fun x => (p1 0 3 4 5 8 l03 l34 l45 l58) x t345 t458
    let t124 := Classical.byContradiction fun x => (q5 1 2 4 5 l12 l24 l45) x t125 f245
    (p5 0 1 2 3 4 l01 l12 l23 l34) f034 t012 t124
  have d58 : A 0 1 2 → A 3 4 6 → ¬ A 4 5 6 → A 1 2 4 → False :=
    fun t012 t346 f456 t124 =>
    let t678 := Classical.byContradiction fun x => d56 x
    let t034 := Classical.byContradiction fun x => (p5 0 1 2 3 4 l01 l12 l23 l34) x t012 t124
    let f245 := fun x => (p1 0 1 2 4 5 l01 l12 l24 l45) t012 t124 x
    let t056 := Classical.byContradiction fun x => (p5 0 3 4 5 6 l03 l34 l45 l56) x t034 t346
    let t567 := Classical.byContradiction fun x => (p2 2 4 5 6 7 l24 l45 l56 l67) f245 f456 x
    (p1 0 5 6 7 8 l05 l56 l67 l78) t056 t567 t678
  have d59 : A 0 1 2 → A 0 3 5 → ¬ A 4 5 6 → A 3 4 6 → ¬ A 4 6 7 → ¬ A 2 3 5 → ¬ A 2 5 6 → False :=
    fun t012 t035 f456 t346 f467 f235 f256 =>
    let t678 := Classical.byContradiction fun x => d56 x
    let f124 := fun x => d58 t012 t346 f456 x
    let t246 := Classical.byContradiction fun x => (p2 1 2 4 6 7 l12 l24 l46 l67) f124 x f467
    let t356 := Classical.byContradiction fun x => (p7 2 3 4 5 6 l23 l34 l45 l56) t246 f235 x
    let f567 := fun x => (p1 3 5 6 7 8 l35 l56 l67 l78) t356 x t678
    let f568 := fun x => (p1 0 3 5 6 8 l03 l35 l56 l68) t035 t356 x
    let f247 := fun x => (p6 2 4 5 6 7 l24 l45 l56 l67) x f256 f567
    let f478 := fun x => (p8 4 5 6 7 8 l45 l56 l67 l78) x f456 f568
    (p2 1 2 4 7 8 l12 l24 l47 l78) f124 f247 f478
  have d60 : A 0 1 2 → A 0 3 5 → A 1 2 3 → ¬ A 2 5 6 → False :=
    fun t012 t035 t123 f256 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t678 := Classical.byContradiction fun x => d56 x
    let f234 := fun x => (p1 1 2 3 4 5 l12 l23 l34 l45) t123 x t345
    let f238 := fun x => (p1 0 1 2 3 8 l01 l12 l23 l38) t012 t123 x
    let f235 := fun x => (p1 0 1 2 3 5 l01 l12 l23 l35) t012 t123 x
    let f458 := fun x => d57 t012 f238 x
    let f467 := fun x => (p3 4 5 6 7 8 l45 l56 l67 l78) f458 x t678
    let t346 := Classical.byContradiction fun x => (p2 2 3 4 6 7 l23 l34 l46 l67) f234 x f467
    let t456 := Classical.byContradiction fun x => d59 t012 t035 x t346 f467 f235 f256
    let f034 := fun x => (p1 0 3 4 5 6 l03 l34 l45 l56) x t345 t456
    let f468 := fun x => (q2 4 5 6 8 l45 l56 l68) t456 f458 x
    let f246 := fun x => (q4 2 4 5 6 l24 l45 l56) x f256 t456
    let f124 := fun x => (p5 0 1 2 3 4 l01 l12 l23 l34) f034 t012 x
    (p2 1 2 4 6 8 l12 l24 l46 l68) f124 f246 f468
  have d61 : A 0 1 2 → ¬ A 3 6 8 → ¬ A 2 3 4 → ¬ A 3 5 6 → A 2 3 6 → ¬ A 1 2 3 → ¬ A 2 6 7 → False :=
    fun t012 f368 f234 f356 t236 f123 f267 =>
    let t678 := Classical.byContradiction fun x => d56 x
    let t347 := Classical.byContradiction fun x => (p2 1 2 3 4 7 l12 l23 l34 l47) f123 f234 x
    let f478 := fun x => (p4 3 4 6 7 8 l34 l46 l67 l78) f368 t347 x
    let t567 := Classical.byContradiction fun x => (p6 3 4 5 6 7 l34 l45 l56 l67) t347 f356 x
    let f056 := fun x => (p1 0 5 6 7 8 l05 l56 l67 l78) x t567 t678
    let f023 := fun x => (p5 0 2 3 5 6 l02 l23 l35 l56) f056 x t236
    let f126 := fun x => (p5 0 1 2 5 6 l01 l12 l25 l56) f056 t012 x
    let f014 := fun x => (p6 0 1 2 3 4 l01 l12 l23 l34) x f023 f234
    let f147 := fun x => (p7 1 2 4 6 7 l12 l24 l46 l67) x f126 f267
    (p2 0 1 4 7 8 l01 l14 l47 l78) f014 f147 f478
  have d62 : A 0 1 2 → False :=
    fun t012 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t125 := Classical.byContradiction fun x => d35 x
    let t678 := Classical.byContradiction fun x => d56 x
    let t035 := Classical.byContradiction fun x => (p5 0 1 2 3 5 l01 l12 l23 l35) x t012 t125
    let f256 := fun x => (p1 0 1 2 5 6 l01 l12 l25 l56) t012 t125 x
    let f258 := fun x => (p1 0 1 2 5 8 l01 l12 l25 l58) t012 t125 x
    let f267 := fun x => (p3 2 5 6 7 8 l25 l56 l67 l78) f258 x t678
    let f123 := fun x => d60 t012 t035 x f256
    let t235 := Classical.byContradiction fun x => (q5 1 2 3 5 l12 l23 l35) f123 t125 x
    let t245 := Classical.byContradiction fun x => (q4 2 3 4 5 l23 l34 l45) t235 x t345
    let f356 := fun x => (q8 2 3 5 6 l23 l35 l56) t235 f256 x
    let f124 := fun x => (p1 0 1 2 4 5 l01 l12 l24 l45) t012 x t245
    let f458 := fun x => (q8 2 4 5 8 l24 l45 l58) t245 f258 x
    let t236 := Classical.byContradiction fun x => d20 f123 x t678 f124 t235
    let f467 := fun x => (p3 4 5 6 7 8 l45 l56 l67 l78) f458 x t678
    let f368 := fun x => (p4 2 3 5 6 8 l23 l35 l56 l68) f258 t236 x
    let t246 := Classical.byContradiction fun x => (p2 1 2 4 6 7 l12 l24 l46 l67) f124 x f467
    let f468 := fun x => (p4 2 4 5 6 8 l24 l45 l56 l68) f258 t246 x
    let t234 := Classical.byContradiction fun x => d61 t012 f368 x f356 t236 f123 f267
    let f346 := fun x => (p5 2 3 4 5 6 l23 l34 l45 l56) f256 t234 x
    let t134 := Classical.byContradiction fun x => (p2 1 3 4 6 7 l13 l34 l46 l67) x f346 f467
    let f378 := fun x => (p8 3 4 6 7 8 l34 l46 l67 l78) x f346 f468
    let f013 := fun x => (p1 0 1 3 4 5 l01 l13 l34 l45) x t134 t345
    let t237 := Classical.byContradiction fun x => (p2 1 2 3 7 8 l12 l23 l37 l78) f123 x f378
    let t137 := Classical.byContradiction fun x => (p2 0 1 3 7 8 l01 l13 l37 l78) f013 x f378
    let t567 := Classical.byContradiction fun x => (p6 2 3 5 6 7 l23 l35 l56 l67) t237 f256 x
    let t126 := Classical.byContradiction fun x => (p7 1 2 3 6 7 l12 l23 l36 l67) t137 x f267
    let f056 := fun x => (p1 0 5 6 7 8 l05 l56 l67 l78) x t567 t678
    (p5 0 1 2 5 6 l01 l12 l25 l56) f056 t012 t126
  have d63 : A 2 3 4 → ¬ A 0 3 4 → ¬ A 4 5 6 → ¬ A 4 6 7 → False :=
    fun t234 f034 f456 f467 =>
    let t125 := Classical.byContradiction fun x => d35 x
    let t678 := Classical.byContradiction fun x => d56 x
    let t346 := Classical.byContradiction fun x => (p2 0 3 4 6 7 l03 l34 l46 l67) f034 x f467
    let t256 := Classical.byContradiction fun x => (p5 2 3 4 5 6 l23 l34 l45 l56) x t234 t346
    let t126 := Classical.byContradiction fun x => (q6 1 2 5 6 l12 l25 l56) t125 x t256
    let f568 := fun x => (p1 1 2 5 6 8 l12 l25 l56 l68) t125 t256 x
    let f267 := fun x => (p1 1 2 6 7 8 l12 l26 l67 l78) t126 x t678
    let f478 := fun x => (p8 4 5 6 7 8 l45 l56 l67 l78) x f456 f568
    let f347 := fun x => (p5 2 3 4 6 7 l23 l34 l46 l67) f267 t234 x
    (p2 0 3 4 7 8 l03 l34 l47 l78) f034 f347 f478
  have d64 : ¬ A 1 2 3 → False :=
    fun f123 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t678 := Classical.byContradiction fun x => d56 x
    let f012 := fun x => d62 x
    let t234 := Classical.byContradiction fun x => (p2 0 1 2 3 4 l01 l12 l23 l34) f012 f123 x
    let t238 := Classical.byContradiction fun x => (p2 0 1 2 3 8 l01 l12 l23 l38) f012 f123 x
    let f023 := fun x => (q7 0 1 2 3 l01 l12 l23) f012 x f123
    let t237 := Classical.byContradiction fun x => (p2 0 1 2 3 7 l01 l12 l23 l37) f012 f123 x
    let f456 := fun x => (p1 2 3 4 5 6 l23 l34 l45 l56) t234 t345 x
    let f467 := fun x => d19 f023 x t678
    let t246 := Classical.byContradiction fun x => (p6 2 3 4 6 7 l23 l34 l46 l67) t237 x f467
    let t034 := Classical.byContradiction fun x => d63 t234 x f456 f467
    let t124 := Classical.byContradiction fun x => (p8 0 1 2 3 4 l01 l12 l23 l34) t034 f012 x
    let t015 := Classical.byContradiction fun x => (p3 0 1 3 4 5 l01 l13 l34 l45) x t034 t345
    let t156 := Classical.byContradiction fun x => (p5 1 2 4 5 6 l12 l24 l45 l56) x t124 t246
    let t016 := Classical.byContradiction fun x => (q6 0 1 5 6 l01 l15 l56) t015 x t156
    let f568 := fun x => (p1 0 1 5 6 8 l01 l15 l56 l68) t015 t156 x
    let f167 := fun x => (p1 0 1 6 7 8 l01 l16 l67 l78) t016 x t678
    let f478 := fun x => (p8 4 5 6 7 8 l45 l56 l67 l78) x f456 f568
    let f247 := fun x => (p5 1 2 4 6 7 l12 l24 l46 l67) f167 t124 x
    (p6 2 3 4 7 8 l23 l34 l47 l78) t238 f247 f478
  have d65 : A 2 3 5 → A 1 2 4 → ¬ A 5 6 7 → ¬ A 4 6 8 → ¬ A 3 5 6 → ¬ A 4 5 6 → False :=
    fun t235 t124 f567 f468 f356 f456 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let f012 := fun x => d62 x
    let t123 := Classical.byContradiction fun x => d64 x
    let f234 := fun x => (p1 1 2 3 4 5 l12 l23 l34 l45) t123 x t345
    let f347 := fun x => (p6 3 4 5 6 7 l34 l45 l56 l67) x f356 f567
    let t023 := Classical.byContradiction fun x => (p2 0 2 3 4 7 l02 l23 l34 l47) x f234 f347
    let t478 := Classical.byContradiction fun x => (p2 2 3 4 7 8 l23 l34 l47 l78) f234 f347 x
    let t015 := Classical.byContradiction fun x => (p3 0 1 2 3 5 l01 l12 l23 l35) x t023 t235
    let t568 := Classical.byContradiction fun x => (p8 4 5 6 7 8 l45 l56 l67 l78) t478 f456 x
    let f156 := fun x => (p1 0 1 5 6 8 l01 l15 l56 l68) t015 x t568
    let f246 := fun x => (p5 1 2 4 5 6 l12 l24 l45 l56) f156 t124 x
    let f127 := fun x => (p6 1 2 5 6 7 l12 l25 l56 l67) x f156 f567
    let f278 := fun x => (p8 2 4 6 7 8 l24 l46 l67 l78) x f246 f468
    (p2 0 1 2 7 8 l01 l12 l27 l78) f012 f127 f278
  have d66 : A 2 3 5 → A 1 2 4 → ¬ A 4 6 7 → A 3 4 6 → ¬ A 4 5 6 → False :=
    fun t235 t124 f467 t346 f456 =>
    let t678 := Classical.byContradiction fun x => d56 x
    let f012 := fun x => d62 x
    let t123 := Classical.byContradiction fun x => d64 x
    let f358 := fun x => (p1 1 2 3 5 8 l12 l23 l35 l58) t123 t235 x
    let f356 := fun x => (p1 1 2 3 5 6 l12 l23 l35 l56) t123 t235 x
    let f367 := fun x => (p3 3 5 6 7 8 l35 l56 l67 l78) f358 x t678
    let f468 := fun x => (p4 3 4 5 6 8 l34 l45 l56 l68) f358 t346 x
    let t567 := Classical.byContradiction fun x => d65 t235 t124 x f468 f356 f456
    let f156 := fun x => (p1 1 5 6 7 8 l15 l56 l67 l78) x t567 t678
    let f056 := fun x => (p1 0 5 6 7 8 l05 l56 l67 l78) x t567 t678
    let f134 := fun x => (p5 1 3 4 5 6 l13 l34 l45 l56) f156 x t346
    let f246 := fun x => (p5 1 2 4 5 6 l12 l24 l45 l56) f156 t124 x
    let t024 := Classical.byContradiction fun x => (p2 0 2 4 6 7 l02 l24 l46 l67) x f246 f467
    let f278 := fun x => (p8 2 4 6 7 8 l24 l46 l67 l78) x f246 f468
    let t013 := Classical.byContradiction fun x => (p7 0 1 2 3 4 l01 l12 l23 l34) t024 x f134
    let t127 := Classical.byContradiction fun x => (p2 0 1 2 7 8 l01 l12 l27 l78) f012 x f278
    let f136 := fun x => (p5 0 1 3 5 6 l01 l13 l35 l56) f056 t013 x
    (p6 1 2 3 6 7 l12 l23 l36 l67) t127 f136 f367
  have d67 : A 5 6 7 → ¬ A 2 3 5 → ¬ A 4 6 7 → A 1 2 4 → A 3 4 6 → False :=
    fun t567 f235 f467 t124 t346 =>
    let t678 := Classical.byContradiction fun x => d56 x
    let f012 := fun x => d62 x
    let f156 := fun x => (p1 1 5 6 7 8 l15 l56 l67 l78) x t567 t678
    let f356 := fun x => (p1 3 5 6 7 8 l35 l56 l67 l78) x t567 t678
    let f056 := fun x => (p1 0 5 6 7 8 l05 l56 l67 l78) x t567 t678
    let f134 := fun x => (p5 1 3 4 5 6 l13 l34 l45 l56) f156 x t346
    let f246 := fun x => (p5 1 2 4 5 6 l12 l24 l45 l56) f156 t124 x
    let f267 := fun x => (q7 2 4 6 7 l24 l46 l67) f246 x f467
    let t024 := Classical.byContradiction fun x => (p2 0 2 4 6 7 l02 l24 l46 l67) x f246 f467
    let t126 := Classical.byContradiction fun x => (p2 0 1 2 6 7 l01 l12 l26 l67) f012 x f267
    let t013 := Classical.byContradiction fun x => (p7 0 1 2 3 4 l01 l12 l23 l34) t024 x f134
    let t135 := Classical.byContradiction fun x => (p6 1 2 3 5 6 l12 l23 l35 l56) t126 x f356
    let f136 := fun x => (p5 0 1 3 5 6 l01 l13 l35 l56) f056 t013 x
    let f358 := fun x => (p1 0 1 3 5 8 l01 l13 l35 l58) t013 t135 x
    let f367 := fun x => (p3 3 5 6 7 8 l35 l56 l67 l78) f358 x t678
    let f278 := fun x => (p8 2 3 5 7 8 l23 l35 l57 l78) x f235 f358
    let f127 := fun x => (p6 1 2 3 6 7 l12 l23 l36 l67) x f136 f367
    (p2 0 1 2 7 8 l01 l12 l27 l78) f012 f127 f278
  have d68 : ¬ A 0 1 3 → A 0 2 4 → A 2 4 5 → A 3 4 7 → A 3 5 6 → False :=
    fun f013 t024 t245 t347 t356 =>
    let t678 := Classical.byContradiction fun x => d56 x
    let t134 := Classical.byContradiction fun x => (p7 0 1 2 3 4 l01 l12 l23 l34) t024 f013 x
    let t035 := Classical.byContradiction fun x => (p4 0 2 3 4 5 l02 l23 l34 l45) x t024 t245
    let t167 := Classical.byContradiction fun x => (p5 1 3 4 6 7 l13 l34 l46 l67) x t134 t347
    let t016 := Classical.byContradiction fun x => (p3 0 1 3 5 6 l01 l13 l35 l56) x t035 t356
    (p1 0 1 6 7 8 l01 l16 l67 l78) t016 t167 t678
  have d69 : ¬ A 4 5 6 → A 1 2 4 → A 3 4 6 → ¬ A 4 6 7 → False :=
    fun f456 t124 t346 f467 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t678 := Classical.byContradiction fun x => d56 x
    let t123 := Classical.byContradiction fun x => d64 x
    let f234 := fun x => (p1 1 2 3 4 5 l12 l23 l34 l45) t123 x t345
    let f235 := fun x => d66 x t124 f467 t346 f456
    let f567 := fun x => d67 x f235 f467 t124 t346
    let t245 := Classical.byContradiction fun x => (p2 2 4 5 6 7 l24 l45 l56 l67) x f456 f567
    let t356 := Classical.byContradiction fun x => (p2 2 3 5 6 7 l23 l35 l56 l67) f235 x f567
    let t045 := Classical.byContradiction fun x => (p2 0 4 5 6 7 l04 l45 l56 l67) x f456 f567
    let t135 := Classical.byContradiction fun x => (p4 1 2 3 4 5 l12 l23 l34 l45) x t124 t245
    let f568 := fun x => (p1 1 3 5 6 8 l13 l35 l56 l68) t135 t356 x
    let t136 := Classical.byContradiction fun x => (q6 1 3 5 6 l13 l35 l56) t135 x t356
    let f013 := fun x => (p1 0 1 3 5 6 l01 l13 l35 l56) x t135 t356
    let t023 := Classical.byContradiction fun x => (p8 0 2 3 4 5 l02 l23 l34 l45) t045 x f235
    let f478 := fun x => (p8 4 5 6 7 8 l45 l56 l67 l78) x f456 f568
    let f367 := fun x => (p1 1 3 6 7 8 l13 l36 l67 l78) t136 x t678
    let t347 := Classical.byContradiction fun x => (p2 2 3 4 7 8 l23 l34 l47 l78) f234 x f478
    let f024 := fun x => d68 f013 x t245 t347 t356
    let t247 := Classical.byContradiction fun x => (p2 0 2 4 7 8 l02 l24 l47 l78) f024 x f478
    let t236 := Classical.byContradiction fun x => (p7 2 3 4 6 7 l23 l34 l46 l67) t247 x f367
    let t167 := Classical.byContradiction fun x => (p5 1 2 4 6 7 l12 l24 l46 l67) x t124 t247
    let t016 := Classical.byContradiction fun x => (p3 0 1 2 3 6 l01 l12 l23 l36) x t023 t236
    (p1 0 1 6 7 8 l01 l16 l67 l78) t016 t167 t678
  have d70 : ¬ A 4 5 6 → A 2 4 7 → ¬ A 2 3 5 → A 2 4 6 → A 2 4 8 → False :=
    fun f456 t247 f235 t246 t248 =>
    let t125 := Classical.byContradiction fun x => d35 x
    let t678 := Classical.byContradiction fun x => d56 x
    let t123 := Classical.byContradiction fun x => d64 x
    let t356 := Classical.byContradiction fun x => (p7 2 3 4 5 6 l23 l34 l45 l56) t246 f235 x
    let t357 := Classical.byContradiction fun x => (p7 2 3 4 5 7 l23 l34 l45 l57) t247 f235 x
    let f567 := fun x => (p1 3 5 6 7 8 l35 l56 l67 l78) t356 x t678
    let t045 := Classical.byContradiction fun x => (p2 0 4 5 6 7 l04 l45 l56 l67) x f456 f567
    let t256 := Classical.byContradiction fun x => (p6 2 4 5 6 7 l24 l45 l56 l67) t247 x f567
    let t023 := Classical.byContradiction fun x => (p8 0 2 3 4 5 l02 l23 l34 l45) t045 x f235
    let t136 := Classical.byContradiction fun x => (p4 1 2 3 5 6 l12 l23 l35 l56) x t125 t256
    let f367 := fun x => (p1 1 3 6 7 8 l13 l36 l67 l78) t136 x t678
    let t236 := Classical.byContradiction fun x => (p7 2 3 4 6 7 l23 l34 l46 l67) t247 x f367
    let f368 := fun x => (p1 1 2 3 6 8 l12 l23 l36 l68) t123 t236 x
    let t016 := Classical.byContradiction fun x => (p3 0 1 2 3 6 l01 l12 l23 l36) x t023 t236
    let f578 := fun x => (p4 3 5 6 7 8 l35 l56 l67 l78) f368 t357 x
    let f167 := fun x => (p1 0 1 6 7 8 l01 l16 l67 l78) t016 x t678
    let t257 := Classical.byContradiction fun x => (p6 2 4 5 7 8 l24 l45 l57 l78) t248 x f578
    (p5 1 2 5 6 7 l12 l25 l56 l67) f167 t125 t257
  have d71 : ¬ A 4 5 6 → ¬ A 4 6 7 → False :=
    fun f456 f467 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t678 := Classical.byContradiction fun x => d56 x
    let f012 := fun x => d62 x
    let t123 := Classical.byContradiction fun x => d64 x
    let f234 := fun x => (p1 1 2 3 4 5 l12 l23 l34 l45) t123 x t345
    let t346 := Classical.byContradiction fun x => (p2 2 3 4 6 7 l23 l34 l46 l67) f234 x f467
    let f124 := fun x => d69 f456 x t346 f467
    let t246 := Classical.byContradiction fun x => (p2 1 2 4 6 7 l12 l24 l46 l67) f124 x f467
    let t248 := Classical.byContradiction fun x => (p2 0 1 2 4 8 l01 l12 l24 l48) f012 f124 x
    let t247 := Classical.byContradiction fun x => (p2 0 1 2 4 7 l01 l12 l24 l47) f012 f124 x
    let t347 := Classical.byContradiction fun x => (q7 2 3 4 7 l23 l34 l47) f234 t247 x
    let t235 := Classical.byContradiction fun x => d70 f456 t247 x t246 t248
    let f358 := fun x => (p1 1 2 3 5 8 l12 l23 l35 l58) t123 t235 x
    let f356 := fun x => (p1 1 2 3 5 6 l12 l23 l35 l56) t123 t235 x
    let f367 := fun x => (p3 3 5 6 7 8 l35 l56 l67 l78) f358 x t678
    let t567 := Classical.byContradiction fun x => (p6 3 4 5 6 7 l34 l45 l56 l67) t347 f356 x
    let t236 := Classical.byContradiction fun x => (p7 2 3 4 6 7 l23 l34 l46 l67) t247 x f367
    let f156 := fun x => (p1 1 5 6 7 8 l15 l56 l67 l78) x t567 t678
    (p5 1 2 3 5 6 l12 l23 l35 l56) f156 t123 t236
  have d72 : ¬ A 4 5 6 → False :=
    fun f456 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t678 := Classical.byContradiction fun x => d56 x
    let f012 := fun x => d62 x
    let t467 := Classical.byContradiction fun x => d71 f456 x
    let t567 := Classical.byContradiction fun x => (q7 4 5 6 7 l45 l56 l67) f456 t467 x
    let t458 := Classical.byContradiction fun x => (p3 4 5 6 7 8 l45 l56 l67 l78) x t467 t678
    let f246 := fun x => (p1 2 4 6 7 8 l24 l46 l67 l78) x t467 t678
    let f346 := fun x => (p1 3 4 6 7 8 l34 l46 l67 l78) x t467 t678
    let t578 := Classical.byContradiction fun x => (q8 5 6 7 8 l56 l67 l78) t567 x t678
    let f134 := fun x => (p1 1 3 4 5 8 l13 l34 l45 l58) x t345 t458
    let t124 := Classical.byContradiction fun x => (p2 0 1 2 4 6 l01 l12 l24 l46) f012 x f246
    let f457 := fun x => (p1 3 4 5 7 8 l34 l45 l57 l78) t345 x t578
    let f126 := fun x => (p6 1 2 3 4 6 l12 l23 l34 l46) x f134 f346
    let f245 := fun x => (p1 1 2 4 5 8 l12 l24 l45 l58) t124 x t458
    let t267 := Classical.byContradiction fun x => (p2 0 1 2 6 7 l01 l12 l26 l67) f012 f126 x
    (p8 2 4 5 6 7 l24 l45 l56 l67) t267 f245 f457
  have d73 : A 1 2 7 → A 0 1 3 → ¬ A 3 6 7 → A 3 5 7 → ¬ A 2 4 5 → False :=
    fun t127 t013 f367 t357 f245 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let f457 := fun x => (p5 3 4 5 6 7 l34 l45 l56 l67) f367 t345 x
    let t136 := Classical.byContradiction fun x => (p6 1 2 3 6 7 l12 l23 l36 l67) t127 x f367
    let t578 := Classical.byContradiction fun x => (p2 2 4 5 7 8 l24 l45 l57 l78) f245 f457 x
    let f368 := fun x => (p1 0 1 3 6 8 l01 l13 l36 l68) t013 t136 x
    (p4 3 5 6 7 8 l35 l56 l67 l78) f368 t357 t578
  have d74 : ¬ A 2 5 6 → ¬ A 1 3 5 → A 0 1 3 → ¬ A 2 4 5 → False :=
    fun f256 f135 t013 f245 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t678 := Classical.byContradiction fun x => d56 x
    let f012 := fun x => d62 x
    let t456 := Classical.byContradiction fun x => d72 x
    let t346 := Classical.byContradiction fun x => (q6 3 4 5 6 l34 l45 l56) t345 x t456
    let f568 := fun x => (p1 3 4 5 6 8 l34 l45 l56 l68) t345 t456 x
    let f467 := fun x => (p1 3 4 6 7 8 l34 l46 l67 l78) t346 x t678
    let t025 := Classical.byContradiction fun x => (p2 0 2 5 6 8 l02 l25 l56 l68) x f256 f568
    let f278 := fun x => (p8 2 5 6 7 8 l25 l56 l67 l78) x f256 f568
    let t127 := Classical.byContradiction fun x => (p2 0 1 2 7 8 l01 l12 l27 l78) f012 x f278
    let t146 := Classical.byContradiction fun x => (p6 1 2 4 6 7 l12 l24 l46 l67) t127 x f467
    let t357 := Classical.byContradiction fun x => (p6 1 2 3 5 7 l12 l23 l35 l57) t127 f135 x
    let t367 := Classical.byContradiction fun x => d73 t127 t013 x t357 f245
    let f136 := fun x => (p1 1 3 6 7 8 l13 l36 l67 l78) x t367 t678
    let f036 := fun x => (p1 0 3 6 7 8 l03 l36 l67 l78) x t367 t678
    let f145 := fun x => (p3 1 3 4 5 6 l13 l34 l45 l56) f136 x t456
    let f014 := fun x => (p4 0 1 3 4 6 l01 l13 l34 l46) f036 x t146
    (p7 0 1 2 4 5 l01 l12 l24 l45) t025 f014 f145
  have d75 : ¬ A 2 4 6 → ¬ A 2 4 5 → False :=
    fun f246 f245 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t125 := Classical.byContradiction fun x => d35 x
    let t678 := Classical.byContradiction fun x => d56 x
    let f012 := fun x => d62 x
    let t123 := Classical.byContradiction fun x => d64 x
    let f234 := fun x => (p1 1 2 3 4 5 l12 l23 l34 l45) t123 x t345
    let t456 := Classical.byContradiction fun x => d72 x
    let t346 := Classical.byContradiction fun x => (q6 3 4 5 6 l34 l45 l56) t345 x t456
    let t356 := Classical.byContradiction fun x => (q8 3 4 5 6 l34 l45 l56) t345 x t456
    let f134 := fun x => (p1 1 3 4 5 6 l13 l34 l45 l56) x t345 t456
    let f467 := fun x => (p1 3 4 6 7 8 l34 l46 l67 l78) t346 x t678
    let f236 := fun x => (q1 2 3 4 6 l23 l34 l46) f234 x f246
    let t024 := Classical.byContradiction fun x => (p2 0 2 4 6 7 l02 l24 l46 l67) x f246 f467
    let t013 := Classical.byContradiction fun x => (p7 0 1 2 3 4 l01 l12 l23 l34) t024 x f134
    let f135 := fun x => (p1 0 1 3 5 6 l01 l13 l35 l56) t013 x t356
    let t256 := Classical.byContradiction fun x => d74 x f135 t013 f245
    let t136 := Classical.byContradiction fun x => (p4 1 2 3 5 6 l12 l23 l35 l56) x t125 t256
    let f367 := fun x => (p1 1 3 6 7 8 l13 l36 l67 l78) t136 x t678
    let f368 := fun x => (p1 0 1 3 6 8 l01 l13 l36 l68) t013 t136 x
    let f457 := fun x => (p5 3 4 5 6 7 l34 l45 l56 l67) f367 t345 x
    let f278 := fun x => (p8 2 3 6 7 8 l23 l36 l67 l78) x f236 f368
    let t578 := Classical.byContradiction fun x => (p2 2 4 5 7 8 l24 l45 l57 l78) f245 f457 x
    let t127 := Classical.byContradiction fun x => (p2 0 1 2 7 8 l01 l12 l27 l78) f012 x f278
    let f357 := fun x => (p4 3 5 6 7 8 l35 l56 l67 l78) f368 x t578
    (p6 1 2 3 5 7 l12 l23 l35 l57) t127 f135 f357
  have d76 : A 1 2 4 → False :=
    fun t124 =>
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t678 := Classical.byContradiction fun x => d56 x
    let f012 := fun x => d62 x
    let t456 := Classical.byContradiction fun x => d72 x
    let t356 := Classical.byContradiction fun x => (q8 3 4 5 6 l34 l45 l56) t345 x t456
    let f134 := fun x => (p1 1 3 4 5 6 l13 l34 l45 l56) x t345 t456
    let f245 := fun x => (p1 1 2 4 5 6 l12 l24 l45 l56) t124 x t456
    let t246 := Classical.byContradiction fun x => d75 x f245
    let t136 := Classical.byContradiction fun x => (p4 1 2 3 4 6 l12 l23 l34 l46) x t124 t246
    let f367 := fun x => (p1 1 3 6 7 8 l13 l36 l67 l78) t136 x t678
    let f457 := fun x => (p5 3 4 5 6 7 l34 l45 l56 l67) f367 t345 x
    let t578 := Classical.byContradiction fun x => (p2 2 4 5 7 8 l24 l45 l57 l78) f245 f457 x
    let t024 := Classical.byContradiction fun x => (p2 0 2 4 5 7 l02 l24 l45 l57) x f245 f457
    let t013 := Classical.byContradiction fun x => (p7 0 1 2 3 4 l01 l12 l23 l34) t024 x f134
    let f135 := fun x => (p1 0 1 3 5 6 l01 l13 l35 l56) t013 x t356
    let f368 := fun x => (p1 0 1 3 6 8 l01 l13 l36 l68) t013 t136 x
    let f357 := fun x => (p4 3 5 6 7 8 l35 l56 l67 l78) f368 x t578
    let f458 := fun x => (p5 3 4 5 6 8 l34 l45 l56 l68) f368 t345 x
    let f127 := fun x => (p6 1 2 3 5 7 l12 l23 l35 l57) x f135 f357
    let f278 := fun x => (p8 2 4 5 7 8 l24 l45 l57 l78) x f245 f458
    (p2 0 1 2 7 8 l01 l12 l27 l78) f012 f127 f278
  exact (
    let t345 := Classical.byContradiction fun x => (fun h => h h0) x
    let t125 := Classical.byContradiction fun x => d35 x
    let t678 := Classical.byContradiction fun x => d56 x
    let f012 := fun x => d62 x
    let t123 := Classical.byContradiction fun x => d64 x
    let t456 := Classical.byContradiction fun x => d72 x
    let t356 := Classical.byContradiction fun x => (q8 3 4 5 6 l34 l45 l56) t345 x t456
    let f235 := fun x => (p1 1 2 3 5 6 l12 l23 l35 l56) t123 x t356
    let f124 := fun x => d76 x
    let t245 := Classical.byContradiction fun x => (q5 1 2 4 5 l12 l24 l45) f124 t125 x
    let t248 := Classical.byContradiction fun x => (p2 0 1 2 4 8 l01 l12 l24 l48) f012 f124 x
    let t247 := Classical.byContradiction fun x => (p2 0 1 2 4 7 l01 l12 l24 l47) f012 f124 x
    let t236 := Classical.byContradiction fun x => (p3 2 3 4 5 6 l23 l34 l45 l56) x t245 t456
    let t357 := Classical.byContradiction fun x => (p7 2 3 4 5 7 l23 l34 l45 l57) t247 f235 x
    let f368 := fun x => (p1 1 2 3 6 8 l12 l23 l36 l68) t123 t236 x
    let t045 := Classical.byContradiction fun x => d6 x t236 t123 t357
    let f578 := fun x => (p4 3 5 6 7 8 l35 l56 l67 l78) f368 t357 x
    let t016 := Classical.byContradiction fun x => (p3 0 1 4 5 6 l01 l14 l45 l56) x t045 t456
    let t257 := Classical.byContradiction fun x => (p6 2 4 5 7 8 l24 l45 l57 l78) t248 x f578
    let f167 := fun x => (p1 0 1 6 7 8 l01 l16 l67 l78) t016 x t678
    (p5 1 2 5 6 7 l12 l25 l56 l67) f167 t125 t257)

private theorem core9 (A : Fin 9 → Fin 9 → Fin 9 → Prop)
    (q1 : ∀ a b c d : Fin 9, a < b → b < c → c < d → ¬ A a b c → A a b d → ¬ A a c d → False)
    (q2 : ∀ a b c d : Fin 9, a < b → b < c → c < d → A a b c → ¬ A a b d → A a c d → False)
    (q3 : ∀ a b c d : Fin 9, a < b → b < c → c < d → ¬ A a b d → A a c d → ¬ A b c d → False)
    (q4 : ∀ a b c d : Fin 9, a < b → b < c → c < d → A a b d → ¬ A a c d → A b c d → False)
    (q5 : ∀ a b c d : Fin 9, a < b → b < c → c < d → ¬ A a b c → A a b d → ¬ A b c d → False)
    (q6 : ∀ a b c d : Fin 9, a < b → b < c → c < d → A a b c → ¬ A a b d → A b c d → False)
    (q7 : ∀ a b c d : Fin 9, a < b → b < c → c < d → ¬ A a b c → A a c d → ¬ A b c d → False)
    (q8 : ∀ a b c d : Fin 9, a < b → b < c → c < d → A a b c → ¬ A a c d → A b c d → False)
    (p1 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → A a b c → A b c d → A c d e → False)
    (p2 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → ¬ A a b c → ¬ A b c d → ¬ A c d e → False)
    (p3 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → ¬ A a b e → A a c d → A c d e → False)
    (p4 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → ¬ A a c e → A a b d → A b d e → False)
    (p5 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → ¬ A a d e → A a b c → A b c e → False)
    (p6 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → A a b e → ¬ A a c d → ¬ A c d e → False)
    (p7 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → A a c e → ¬ A a b d → ¬ A b d e → False)
    (p8 : ∀ a b c d e : Fin 9, a < b → b < c → c < d → d < e → A a d e → ¬ A a b c → ¬ A b c e → False) :
    False := by
  rcases Classical.em (A 3 4 5) with h | h
  · exact core9_pos A q1 q2 q3 q4 q5 q6 q7 q8 p1 p2 p3 p4 p5 p6 p7 p8 h
  · exact core9_pos (fun i j k => ¬ A i j k)
      (fun a b c d h1 h2 h3 ha hb hc => q2 a b c d h1 h2 h3 (not_not.mp ha) hb (not_not.mp hc))
      (fun a b c d h1 h2 h3 ha hb hc => q1 a b c d h1 h2 h3 ha (not_not.mp hb) hc)
      (fun a b c d h1 h2 h3 ha hb hc => q4 a b c d h1 h2 h3 (not_not.mp ha) hb (not_not.mp hc))
      (fun a b c d h1 h2 h3 ha hb hc => q3 a b c d h1 h2 h3 ha (not_not.mp hb) hc)
      (fun a b c d h1 h2 h3 ha hb hc => q6 a b c d h1 h2 h3 (not_not.mp ha) hb (not_not.mp hc))
      (fun a b c d h1 h2 h3 ha hb hc => q5 a b c d h1 h2 h3 ha (not_not.mp hb) hc)
      (fun a b c d h1 h2 h3 ha hb hc => q8 a b c d h1 h2 h3 (not_not.mp ha) hb (not_not.mp hc))
      (fun a b c d h1 h2 h3 ha hb hc => q7 a b c d h1 h2 h3 ha (not_not.mp hb) hc)
      (fun a b c d e h1 h2 h3 h4 ha hb hc => p2 a b c d e h1 h2 h3 h4 ha hb hc)
      (fun a b c d e h1 h2 h3 h4 ha hb hc => p1 a b c d e h1 h2 h3 h4 (not_not.mp ha) (not_not.mp hb) (not_not.mp hc))
      (fun a b c d e h1 h2 h3 h4 ha hb hc => p6 a b c d e h1 h2 h3 h4 (not_not.mp ha) hb hc)
      (fun a b c d e h1 h2 h3 h4 ha hb hc => p7 a b c d e h1 h2 h3 h4 (not_not.mp ha) hb hc)
      (fun a b c d e h1 h2 h3 h4 ha hb hc => p8 a b c d e h1 h2 h3 h4 (not_not.mp ha) hb hc)
      (fun a b c d e h1 h2 h3 h4 ha hb hc => p3 a b c d e h1 h2 h3 h4 ha (not_not.mp hb) (not_not.mp hc))
      (fun a b c d e h1 h2 h3 h4 ha hb hc => p4 a b c d e h1 h2 h3 h4 ha (not_not.mp hb) (not_not.mp hc))
      (fun a b c d e h1 h2 h3 h4 ha hb hc => p5 a b c d e h1 h2 h3 h4 ha (not_not.mp hb) (not_not.mp hc))
      h

/-- Nine points in general position with distinct first coordinates contain a convex pentagon. -/
theorem makai_kks (S : Finset E2) (hS : IsGeneralPosition S) (hcard : S.card = 9)
    (hx : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a 0 ≠ b 0) :
    ∃ T : Finset E2, T ⊆ S ∧ T.card = 5 ∧ InConvexPosition T := by
  by_contra hno
  push Not at hno
  let X : Finset ℝ := S.image (fun q => q 0)
  have hXcard : X.card = 9 := by
    rw [Finset.card_image_of_injOn, hcard]
    intro a ha b hb hab
    by_contra hne
    exact hx a ha b hb hne hab
  let emb : Fin 9 ↪o ℝ := X.orderEmbOfFin hXcard
  have hex : ∀ i : Fin 9, ∃ q ∈ S, q 0 = emb i := by
    intro i
    have hi : emb i ∈ X := Finset.orderEmbOfFin_mem X hXcard i
    simpa [X] using hi
  let p : Fin 9 → E2 := fun i => Classical.choose (hex i)
  have hp_mem : ∀ i : Fin 9, p i ∈ S := fun i => (Classical.choose_spec (hex i)).1
  have hp_x : ∀ i : Fin 9, p i 0 = emb i := fun i => (Classical.choose_spec (hex i)).2
  have hlt : ∀ {i j : Fin 9}, i < j → p i 0 < p j 0 := by
    intro i j hij
    rw [hp_x i, hp_x j]
    exact emb.strictMono hij
  have hne : ∀ {i j : Fin 9}, i < j → p i ≠ p j := by
    intro i j hij h
    have := hlt hij
    rw [h] at this
    exact lt_irrefl _ this
  have hgp : ∀ {i j k : Fin 9}, i < j → j < k → orient (p i) (p j) (p k) ≠ 0 := by
    intro i j k hij hjk ho
    exact hS (p i) (hp_mem i) (p j) (hp_mem j) (p k) (hp_mem k)
      (hne hij) (hne hjk) (hne (lt_trans hij hjk)) (collinear_of_orient_eq_zero (hne hij) ho)
  have hneg : ∀ {i j k : Fin 9}, i < j → j < k → ¬ (0 < orient (p i) (p j) (p k)) →
      orient (p i) (p j) (p k) < 0 := by
    intro i j k hij hjk h
    exact lt_of_le_of_ne (not_lt.mp h) (hgp hij hjk)
  have hsub5 : ∀ a b c d e : Fin 9, ({p a, p b, p c, p d, p e} : Finset E2) ⊆ S := by
    intro a b c d e x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact hp_mem _
  refine core9 (fun i j k => 0 < orient (p i) (p j) (p k)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b c d h1 h2 h3 ha hb hc
    have := hneg h1 h2 ha; have := hneg (lt_trans h1 h2) h3 hc
    have := hlt h1; have := hlt h2; have := hlt h3
    nlinarith [id_A (p a) (p b) (p c) (p d)]
  · intro a b c d h1 h2 h3 ha hb hc
    have := hneg h1 (lt_trans h2 h3) hb
    have := hlt h1; have := hlt h2; have := hlt h3
    nlinarith [id_A (p a) (p b) (p c) (p d)]
  · intro a b c d h1 h2 h3 ha hb hc
    have := hneg h1 (lt_trans h2 h3) ha; have := hneg h2 h3 hc
    have := hlt h1; have := hlt h2; have := hlt h3
    nlinarith [id_B (p a) (p b) (p c) (p d)]
  · intro a b c d h1 h2 h3 ha hb hc
    have := hneg (lt_trans h1 h2) h3 hb
    have := hlt h1; have := hlt h2; have := hlt h3
    nlinarith [id_B (p a) (p b) (p c) (p d)]
  · intro a b c d h1 h2 h3 ha hb hc
    have := hneg h1 h2 ha; have := hneg h2 h3 hc
    have := hlt h1; have := hlt h2; have := hlt h3
    nlinarith [id_C (p a) (p b) (p c) (p d)]
  · intro a b c d h1 h2 h3 ha hb hc
    have := hneg h1 (lt_trans h2 h3) hb
    have := hlt h1; have := hlt h2; have := hlt h3
    nlinarith [id_C (p a) (p b) (p c) (p d)]
  · intro a b c d h1 h2 h3 ha hb hc
    have := hneg h1 h2 ha; have := hneg h2 h3 hc
    have := hlt h1; have := hlt h2; have := hlt h3
    nlinarith [id_D (p a) (p b) (p c) (p d)]
  · intro a b c d h1 h2 h3 ha hb hc
    have := hneg (lt_trans h1 h2) h3 hb
    have := hlt h1; have := hlt h2; have := hlt h3
    nlinarith [id_D (p a) (p b) (p c) (p d)]
  · intro a b c d e h1 h2 h3 h4 ha hb hc
    obtain ⟨hc5, hcv⟩ := convex5_of_cup5 (hlt h1) (hlt h2) (hlt h3) (hlt h4) ha hb hc
    exact hno _ (hsub5 a b c d e) hc5 hcv
  · intro a b c d e h1 h2 h3 h4 ha hb hc
    obtain ⟨hc5, hcv⟩ := convex5_of_cap5 (hlt h1) (hlt h2) (hlt h3) (hlt h4)
      (hneg h1 h2 ha) (hneg h2 h3 hb) (hneg h3 h4 hc)
    exact hno _ (hsub5 a b c d e) hc5 hcv
  · intro a b c d e h1 h2 h3 h4 ha hb hc
    obtain ⟨hc5, hcv⟩ := convex5_of_cup4_above (hlt (lt_trans h1 h2)) (hlt h3) (hlt h4)
      (hlt h1) (hlt (lt_trans h2 (lt_trans h3 h4))) hb hc (hneg h1 (lt_trans h2 (lt_trans h3 h4)) ha)
    exact hno _ (hsub5 a c d e b) hc5 hcv
  · intro a b c d e h1 h2 h3 h4 ha hb hc
    obtain ⟨hc5, hcv⟩ := convex5_of_cup4_above (hlt h1) (hlt (lt_trans h2 h3)) (hlt h4)
      (hlt (lt_trans h1 h2)) (hlt (lt_trans h3 h4)) hb hc (hneg (lt_trans h1 h2) (lt_trans h3 h4) ha)
    exact hno _ (hsub5 a b d e c) hc5 hcv
  · intro a b c d e h1 h2 h3 h4 ha hb hc
    obtain ⟨hc5, hcv⟩ := convex5_of_cup4_above (hlt h1) (hlt h2) (hlt (lt_trans h3 h4))
      (hlt (lt_trans h1 (lt_trans h2 h3))) (hlt h4) hb hc (hneg (lt_trans h1 (lt_trans h2 h3)) h4 ha)
    exact hno _ (hsub5 a b c e d) hc5 hcv
  · intro a b c d e h1 h2 h3 h4 ha hb hc
    obtain ⟨hc5, hcv⟩ := convex5_of_cap4_below (hlt (lt_trans h1 h2)) (hlt h3) (hlt h4)
      (hlt h1) (hlt (lt_trans h2 (lt_trans h3 h4))) (hneg (lt_trans h1 h2) h3 hb) (hneg h3 h4 hc) ha
    exact hno _ (hsub5 a c d e b) hc5 hcv
  · intro a b c d e h1 h2 h3 h4 ha hb hc
    obtain ⟨hc5, hcv⟩ := convex5_of_cap4_below (hlt h1) (hlt (lt_trans h2 h3)) (hlt h4)
      (hlt (lt_trans h1 h2)) (hlt (lt_trans h3 h4)) (hneg h1 (lt_trans h2 h3) hb) (hneg (lt_trans h2 h3) h4 hc) ha
    exact hno _ (hsub5 a b d e c) hc5 hcv
  · intro a b c d e h1 h2 h3 h4 ha hb hc
    obtain ⟨hc5, hcv⟩ := convex5_of_cap4_below (hlt h1) (hlt h2) (hlt (lt_trans h3 h4))
      (hlt (lt_trans h1 (lt_trans h2 h3))) (hlt h4) (hneg h1 h2 hb) (hneg h2 (lt_trans h3 h4) hc) ha
    exact hno _ (hsub5 a b c e d) hc5 hcv

end OMA.P_opg_erdos_szekeres_conjecture_R1_H2_R1_H2

theorem OMA.solution : OMA.R_opg_erdos_szekeres_conjecture_R1_H2_R1.H2 :=
  OMA.P_opg_erdos_szekeres_conjecture_R1_H2_R1_H2.makai_kks
