import OMAStatements.S_oeis_a174386
import Mathlib

namespace OMA.Aux174386
open OMA.S_oeis_a174386

def Xz : Fin 15 → ℤ := ![0, 2, 9, 9, 9, 4, 4, 4, 4, 0, 3, 8, 3, 8, 0]
def Yz : Fin 15 → ℤ := ![0, 0, 0, 0, 9, 2, 6, 7, 7, 10, 7, 8, 13, 18, 18]
def Cz : Fin 15 → ℤ := ![(2), (2), (0), (9), (9), (0), (-4), (0), (-1), (3), (6), (1), (5), (0), (0)]
def Dz : Fin 15 → ℤ := ![(0), (2), (7), (0), (-9), (4), (4), (-5), (0), (-3), (0), (-1), (-5), (-10), (-8)]
def X (i : Fin 15) : ℝ := (Xz i : ℝ)
def Y (i : Fin 15) : ℝ := (Yz i : ℝ)
def C (i : Fin 15) : ℝ := (Cz i : ℝ)
def D (i : Fin 15) : ℝ := (Dz i : ℝ)
def SQ : Fin 15 → ℕ := ![4, 8, 49, 81, 162, 16, 32, 25, 1, 18, 36, 2, 50, 100, 64]
def Mv : Fin 15 → ℕ := ![2, 2, 7, 9, 9, 4, 4, 5, 1, 3, 6, 1, 5, 10, 8]
noncomputable def sv : Fin 15 → ℝ := ![2, 2 * Real.sqrt 2, 7, 9, 9 * Real.sqrt 2, 4, 4 * Real.sqrt 2, 5, 1, 3 * Real.sqrt 2, 6, 1 * Real.sqrt 2, 5 * Real.sqrt 2, 10, 8]
noncomputable def tv : Fin 15 → ℝ := ![0, Real.pi / 4, Real.pi / 2, 0, -(Real.pi / 4), Real.pi / 2, Real.pi - Real.pi / 4, -(Real.pi / 2), Real.pi, -(Real.pi / 4), 0, -(Real.pi / 4), -(Real.pi / 4), -(Real.pi / 2), -(Real.pi / 2)]
def vv : Fin 15 → ℝ × ℝ := fun i => (X i, Y i)

def al : Fin 4 → ℤ := ![1, 0, 1, 1]
def be : Fin 4 → ℤ := ![0, 1, 1, -1]
def t0 (k : Fin 4) (i : Fin 15) : ℤ := al k * Xz i + be k * Yz i
def t1 (k : Fin 4) (i : Fin 15) : ℤ := al k * (Xz i + Cz i) + be k * (Yz i + Dz i)
def t2 (k : Fin 4) (i : Fin 15) : ℤ := al k * (Xz i - Dz i) + be k * (Yz i + Cz i)
def lo (k : Fin 4) (i : Fin 15) : ℤ := min (min (t0 k i) (t1 k i)) (t2 k i)
def hi (k : Fin 4) (i : Fin 15) : ℤ := max (max (t0 k i) (t1 k i)) (t2 k i)

theorem fv : ∀ k i, lo k i ≤ t0 k i ∧ lo k i ≤ t1 k i ∧ lo k i ≤ t2 k i ∧
    t0 k i ≤ hi k i ∧ t1 k i ≤ hi k i ∧ t2 k i ≤ hi k i ∧
    (lo k i < t0 k i ∨ lo k i < t1 k i ∨ lo k i < t2 k i) ∧
    (t0 k i < hi k i ∨ t1 k i < hi k i ∨ t2 k i < hi k i) := by decide

theorem fdis : ∀ i j : Fin 15, i ≠ j → ∃ k, hi k i ≤ lo k j ∨ hi k j ≤ lo k i := by decide

theorem fsq : ∀ i : Fin 15, 0 ≤ lo 0 i ∧ hi 0 i ≤ 18 ∧ 0 ≤ lo 1 i ∧ hi 1 i ≤ 18 := by decide

theorem conv_lo (a b u0 u1 u2 l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (h0 : l ≤ u0) (h1 : l ≤ u1) (h2 : l ≤ u2) : l ≤ (1 - a - b) * u0 + a * u1 + b * u2 := by
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
    mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℝ) ≤ 1 - a - b)]

theorem conv_lo' (a b u0 u1 u2 l : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1)
    (h0 : l ≤ u0) (h1 : l ≤ u1) (h2 : l ≤ u2) (hs : l < u0 ∨ l < u1 ∨ l < u2) :
    l < (1 - a - b) * u0 + a * u1 + b * u2 := by
  have e0 := mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℝ) ≤ 1 - a - b)
  have e1 := mul_le_mul_of_nonneg_left h1 ha.le
  have e2 := mul_le_mul_of_nonneg_left h2 hb.le
  rcases hs with h | h | h
  · nlinarith [mul_lt_mul_of_pos_left h (by linarith : (0:ℝ) < 1 - a - b)]
  · nlinarith [mul_lt_mul_of_pos_left h ha]
  · nlinarith [mul_lt_mul_of_pos_left h hb]

def In (i : Fin 15) (p : ℝ × ℝ) : Prop :=
  0 ≤ (p.1 - X i) * C i + (p.2 - Y i) * D i ∧ 0 ≤ -((p.1 - X i) * D i) + (p.2 - Y i) * C i ∧
  (p.1 - X i) * C i + (p.2 - Y i) * D i + (-((p.1 - X i) * D i) + (p.2 - Y i) * C i)
    ≤ C i ^ 2 + D i ^ 2

theorem tri_eq (v : ℝ × ℝ) (s θ c d : ℝ) (hc : s * Real.cos θ = c) (hd : s * Real.sin θ = d)
    (hL : 0 < c ^ 2 + d ^ 2) :
    isoRightTri v s θ = {p | 0 ≤ (p.1 - v.1) * c + (p.2 - v.2) * d ∧
      0 ≤ -((p.1 - v.1) * d) + (p.2 - v.2) * c ∧
      (p.1 - v.1) * c + (p.2 - v.2) * d + (-((p.1 - v.1) * d) + (p.2 - v.2) * c)
        ≤ c ^ 2 + d ^ 2} := by
  ext ⟨x, y⟩
  simp only [isoRightTri, triPoint, Set.mem_setOf_eq, Prod.mk.injEq]
  have key : ∀ a b : ℝ, s * (a * Real.cos θ - b * Real.sin θ) = a * c - b * d ∧
      s * (a * Real.sin θ + b * Real.cos θ) = a * d + b * c := by
    intro a b; constructor
    · rw [← hc, ← hd]; ring
    · rw [← hc, ← hd]; ring
  constructor
  · rintro ⟨a, b, ha, hb, hab, h1, h2⟩
    have e1 : x - v.1 = a * c - b * d := by rw [h1, (key a b).1]; ring
    have e2 : y - v.2 = a * d + b * c := by rw [h2, (key a b).2]; ring
    rw [e1, e2]
    refine ⟨?_, ?_, ?_⟩
    · have : (a * c - b * d) * c + (a * d + b * c) * d = a * (c ^ 2 + d ^ 2) := by ring
      rw [this]; positivity
    · have : -((a * c - b * d) * d) + (a * d + b * c) * c = b * (c ^ 2 + d ^ 2) := by ring
      rw [this]; positivity
    · have : (a * c - b * d) * c + (a * d + b * c) * d + (-((a * c - b * d) * d) + (a * d + b * c) * c)
          = (a + b) * (c ^ 2 + d ^ 2) := by ring
      rw [this]; exact mul_le_of_le_one_left hL.le hab
  · rintro ⟨g1, g2, g3⟩
    refine ⟨((x - v.1) * c + (y - v.2) * d) / (c ^ 2 + d ^ 2),
      (-((x - v.1) * d) + (y - v.2) * c) / (c ^ 2 + d ^ 2), div_nonneg g1 hL.le,
      div_nonneg g2 hL.le, ?_, ?_, ?_⟩
    · rw [← add_div, div_le_one hL]; exact g3
    · rw [(key _ _).1]; field_simp; ring
    · rw [(key _ _).2]; field_simp; ring

theorem cs (i : Fin 15) : sv i * Real.cos (tv i) = C i ∧ sv i * Real.sin (tv i) = D i := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [sv, tv, C, D, Cz, Dz, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_neg, Real.sin_neg] <;> nlinarith [h2]

theorem fform (k : Fin 4) (i : Fin 15) (a b : ℝ) :
    (al k : ℝ) * (X i + (a * C i - b * D i)) + (be k : ℝ) * (Y i + (a * D i + b * C i)) =
      (1 - a - b) * (t0 k i : ℝ) + a * (t1 k i : ℝ) + b * (t2 k i : ℝ) := by
  simp only [t0, t1, t2, X, Y, C, D]; push_cast; ring

theorem bnd_closed (i : Fin 15) (k : Fin 4) (p : ℝ × ℝ) (hp : p ∈ isoRightTri (vv i) (sv i) (tv i)) :
    (lo k i : ℝ) ≤ (al k : ℝ) * p.1 + (be k : ℝ) * p.2 ∧ (al k : ℝ) * p.1 + (be k : ℝ) * p.2 ≤ (hi k i : ℝ) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have e1 : sv i * (a * Real.cos (tv i) - b * Real.sin (tv i)) = a * C i - b * D i := by
    rw [mul_sub, ← (cs i).1, ← (cs i).2]; ring
  have e2 : sv i * (a * Real.sin (tv i) + b * Real.cos (tv i)) = a * D i + b * C i := by
    rw [mul_add, ← (cs i).1, ← (cs i).2]; ring
  simp only [triPoint, vv, e1, e2]
  rw [fform]
  obtain ⟨g0, g1, g2, g3, g4, g5, -, -⟩ := fv k i
  constructor
  · exact conv_lo a b _ _ _ _ ha hb hab (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  · have := conv_lo a b (-(t0 k i : ℝ)) (-(t1 k i : ℝ)) (-(t2 k i : ℝ)) (-(hi k i : ℝ)) ha hb hab
      (by have := (Int.cast_le (R := ℝ)).2 g3; linarith) (by have := (Int.cast_le (R := ℝ)).2 g4; linarith)
      (by have := (Int.cast_le (R := ℝ)).2 g5; linarith)
    linarith

theorem bnd_open (i : Fin 15) (k : Fin 4) (p : ℝ × ℝ) (hp : p ∈ isoRightTriInterior (vv i) (sv i) (tv i)) :
    (lo k i : ℝ) < (al k : ℝ) * p.1 + (be k : ℝ) * p.2 ∧ (al k : ℝ) * p.1 + (be k : ℝ) * p.2 < (hi k i : ℝ) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have e1 : sv i * (a * Real.cos (tv i) - b * Real.sin (tv i)) = a * C i - b * D i := by
    rw [mul_sub, ← (cs i).1, ← (cs i).2]; ring
  have e2 : sv i * (a * Real.sin (tv i) + b * Real.cos (tv i)) = a * D i + b * C i := by
    rw [mul_add, ← (cs i).1, ← (cs i).2]; ring
  simp only [triPoint, vv, e1, e2]
  rw [fform]
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := fv k i
  have c0 := (Int.cast_le (R := ℝ)).2 g0
  have c1 := (Int.cast_le (R := ℝ)).2 g1
  have c2 := (Int.cast_le (R := ℝ)).2 g2
  have c3 := (Int.cast_le (R := ℝ)).2 g3
  have c4 := (Int.cast_le (R := ℝ)).2 g4
  have c5 := (Int.cast_le (R := ℝ)).2 g5
  constructor
  · refine conv_lo' a b _ _ _ _ ha hb hab c0 c1 c2 ?_
    rcases g6 with h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (by exact_mod_cast h))
  · have := conv_lo' a b (-(t0 k i : ℝ)) (-(t1 k i : ℝ)) (-(t2 k i : ℝ)) (-(hi k i : ℝ)) ha hb hab
      (by linarith) (by linarith) (by linarith) (by
        rcases g7 with h | h | h
        · have := (Int.cast_lt (R := ℝ)).2 h; exact Or.inl (by linarith)
        · have := (Int.cast_lt (R := ℝ)).2 h; exact Or.inr (Or.inl (by linarith))
        · have := (Int.cast_lt (R := ℝ)).2 h; exact Or.inr (Or.inr (by linarith)))
    linarith

set_option maxHeartbeats 4000000 in
theorem cover (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 18) (hy0 : 0 ≤ y) (hy1 : y ≤ 18) :
    ∃ i, In i (x, y) := by
  simp only [In]
  rcases le_total 0 (0 * x + 1 * y + -7) with hN | hN
  · have := hN
    rcases le_total 0 (1 * x + 0 * y + -8) with hN | hN
    · have := hN
      rcases le_total 0 (1 * x + 0 * y + -9) with hN | hN
      · have := hN
        rcases le_total 0 (1 * x + -1 * y + 0) with hN | hN
        · have := hN
          rcases le_total 0 (1 * x + 1 * y + -18) with hN | hN
          · have := hN
            exact ⟨4, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
          · have := hN
            exact ⟨3, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
        · have := hN
          exact ⟨13, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
      · have := hN
        rcases le_total 0 (1 * x + -1 * y + 0) with hN | hN
        · have := hN
          rcases le_total 0 (1 * x + 1 * y + -16) with hN | hN
          · have := hN
            exact ⟨11, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
          · have := hN
            exact ⟨10, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
        · have := hN
          exact ⟨13, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
    · have := hN
      rcases le_total 0 (1 * x + 0 * y + -3) with hN | hN
      · have := hN
        rcases le_total 0 (1 * x + -1 * y + 10) with hN | hN
        · have := hN
          rcases le_total 0 (1 * x + 1 * y + -16) with hN | hN
          · have := hN
            exact ⟨12, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
          · have := hN
            exact ⟨10, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
        · have := hN
          exact ⟨14, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
      · have := hN
        rcases le_total 0 (1 * x + -1 * y + 10) with hN | hN
        · have := hN
          rcases le_total 0 (1 * x + 1 * y + -10) with hN | hN
          · have := hN
            exact ⟨9, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
          · have := hN
            exact ⟨6, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
        · have := hN
          exact ⟨14, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
  · have := hN
    rcases le_total 0 (1 * x + -1 * y + -2) with hN | hN
    · have := hN
      rcases le_total 0 (1 * x + 0 * y + -9) with hN | hN
      · have := hN
        rcases le_total 0 (1 * x + 1 * y + -18) with hN | hN
        · have := hN
          exact ⟨4, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
        · have := hN
          exact ⟨3, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
      · have := hN
        exact ⟨2, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
    · have := hN
      rcases le_total 0 (0 * x + 1 * y + -2) with hN | hN
      · have := hN
        rcases le_total 0 (1 * x + 0 * y + -4) with hN | hN
        · have := hN
          exact ⟨7, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
        · have := hN
          rcases le_total 0 (1 * x + -1 * y + 2) with hN | hN
          · have := hN
            exact ⟨5, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
          · have := hN
            rcases le_total 0 (1 * x + 1 * y + -10) with hN | hN
            · have := hN
              exact ⟨8, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
            · have := hN
              exact ⟨6, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
      · have := hN
        rcases le_total 0 (1 * x + 1 * y + -2) with hN | hN
        · have := hN
          exact ⟨1, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩
        · have := hN
          exact ⟨0, by refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, C, D, Xz, Yz, Cz, Dz] <;> linarith⟩

theorem perfect : IsPerfectIRTS 15 324 vv sv tv := by
  have hL : ∀ i, 0 < C i ^ 2 + D i ^ 2 := by intro i; fin_cases i <;> norm_num [C, D, Cz, Dz]
  have triE : ∀ i, isoRightTri (vv i) (sv i) (tv i) = {p | In i p} := fun i => by
    rw [tri_eq (vv i) (sv i) (tv i) (C i) (D i) (cs i).1 (cs i).2 (hL i)]; rfl
  have hsq : Real.sqrt ((324 : ℕ) : ℝ) = 18 := by
    rw [show ((324 : ℕ) : ℝ) = 18 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have key2 : ∀ k, sv k ^ 2 = (SQ k : ℝ) := by
    intro k; fin_cases k <;> norm_num [sv, SQ, mul_pow]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i
    have hs : 0 < sv i := by fin_cases i <;> norm_num [sv]
    refine ⟨hs, Mv i, by fin_cases i <;> decide, ?_⟩
    fin_cases i <;> norm_num [sv, Mv, mul_pow]
  · intro i j hij
    have h2 : sv i ^ 2 = sv j ^ 2 := by rw [hij]
    rw [key2, key2] at h2
    have h3 : SQ i = SQ j := by exact_mod_cast h2
    have inj : ∀ a b : Fin 15, SQ a = SQ b → a = b := by decide
    exact inj i j h3
  · ext ⟨x, y⟩
    simp only [Set.mem_iUnion, areaSquare, Set.mem_setOf_eq, Set.mem_Icc, hsq]
    constructor
    · rintro ⟨i, h⟩
      have b0 := bnd_closed i 0 _ h
      have b1 := bnd_closed i 1 _ h
      obtain ⟨f0, f1, f2, f3⟩ := fsq i
      have := (Int.cast_le (R := ℝ)).2 f0
      have := (Int.cast_le (R := ℝ)).2 f1
      have := (Int.cast_le (R := ℝ)).2 f2
      have := (Int.cast_le (R := ℝ)).2 f3
      simp [al, be] at b0 b1
      push_cast at *
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [b0.1, b0.2, b1.1, b1.2]
    · rintro ⟨⟨hx0, hx1⟩, hy0, hy1⟩
      obtain ⟨i, hi⟩ := cover x y hx0 hx1 hy0 hy1
      exact ⟨i, by rw [triE]; exact hi⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro p h1 h2
    obtain ⟨k, hk⟩ := fdis i j hij
    have u := bnd_open i k p h1
    have w := bnd_open j k p h2
    rcases hk with h | h
    · have := (Int.cast_le (R := ℝ)).2 h; linarith [u.2, w.1]
    · have := (Int.cast_le (R := ℝ)).2 h; linarith [u.1, w.2]

end OMA.Aux174386

open OMA.S_oeis_a174386 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a174386.main) := by
  intro h
  have h15 : minArea 15 = 441 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hle : minArea 15 ≤ 324 := Nat.sInf_le ⟨OMA.Aux174386.vv, OMA.Aux174386.sv, OMA.Aux174386.tv, OMA.Aux174386.perfect⟩
  omega
