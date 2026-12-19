import OMAStatements.S_mo_180147
import Mathlib

open OMA.S_mo_180147

theorem OMA.heading_cases (x0 y0 x1 y1 : ℤ) (h : AxisEdge (x0, y0) (x1, y1)) :
    (x0 < x1 ∧ y0 = y1 ∧ heading (x0, y0) (x1, y1) = (1, 0)) ∨
    (x1 < x0 ∧ y0 = y1 ∧ heading (x0, y0) (x1, y1) = (-1, 0)) ∨
    (x0 = x1 ∧ y0 < y1 ∧ heading (x0, y0) (x1, y1) = (0, 1)) ∨
    (x0 = x1 ∧ y1 < y0 ∧ heading (x0, y0) (x1, y1) = (0, -1)) := by
  unfold AxisEdge at h
  simp only at h
  rcases lt_trichotomy x0 x1 with hx | hx | hx
  · left; refine ⟨hx, by omega, ?_⟩; simp [heading, hx]
  · rcases lt_trichotomy y0 y1 with hy | hy | hy
    · right; right; left; refine ⟨hx, hy, ?_⟩; simp [heading, hx, hy]
    · omega
    · right; right; right; refine ⟨hx, hy, ?_⟩
      simp [heading, hx, not_lt.mpr hy.le]
  · right; left; refine ⟨hx, by omega, ?_⟩; simp [heading, hx, not_lt.mpr hx.le]

theorem OMA.memH (t y u v : ℤ) (h : (u ≤ t ∧ t ≤ v) ∨ (v ≤ t ∧ t ≤ u)) :
    latticePoint (t, y) ∈ segment ℝ (latticePoint (u, y)) (latticePoint (v, y)) := by
  unfold latticePoint
  simp only
  rw [← Prod.image_mk_segment_left]
  refine ⟨(t : ℝ), ?_, rfl⟩
  rw [segment_eq_uIcc, Set.mem_uIcc]
  rcases h with h | h
  · left; exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · right; exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem OMA.memV (x t u v : ℤ) (h : (u ≤ t ∧ t ≤ v) ∨ (v ≤ t ∧ t ≤ u)) :
    latticePoint (x, t) ∈ segment ℝ (latticePoint (x, u)) (latticePoint (x, v)) := by
  unfold latticePoint
  simp only
  rw [← Prod.image_mk_segment_right]
  refine ⟨(t : ℝ), ?_, rfl⟩
  rw [segment_eq_uIcc, Set.mem_uIcc]
  rcases h with h | h
  · left; exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · right; exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem OMA.len_eq (p : ℕ → ℤ × ℤ) (i : ℕ) :
    edgeLength p i = Real.sqrt ((((p (i+1)).1 - (p i).1) ^ 2 + ((p (i+1)).2 - (p i).2) ^ 2 : ℤ) : ℝ) := by
  simp [edgeLength, latticePoint]

theorem OMA.len_le_iff (p : ℕ → ℤ × ℤ) (i j : ℕ) :
    edgeLength p i ≤ edgeLength p j ↔
      ((p (i+1)).1 - (p i).1) ^ 2 + ((p (i+1)).2 - (p i).2) ^ 2 ≤
      ((p (j+1)).1 - (p j).1) ^ 2 + ((p (j+1)).2 - (p j).2) ^ 2 := by
  rw [OMA.len_eq, OMA.len_eq, Real.sqrt_le_sqrt_iff (by positivity), Int.cast_le]

theorem OMA.len_lt_iff (p : ℕ → ℤ × ℤ) (i j : ℕ) :
    edgeLength p i < edgeLength p j ↔
      ((p (i+1)).1 - (p i).1) ^ 2 + ((p (i+1)).2 - (p i).2) ^ 2 <
      ((p (j+1)).1 - (p j).1) ^ 2 + ((p (j+1)).2 - (p j).2) ^ 2 := by
  rw [OMA.len_eq, OMA.len_eq, Real.sqrt_lt_sqrt_iff (by positivity), Int.cast_lt]

theorem OMA.core (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : ℤ)
    (hA0 : AxisEdge (x0, y0) (x1, y1)) (hA1 : AxisEdge (x1, y1) (x2, y2))
    (hA2 : AxisEdge (x2, y2) (x3, y3)) (hA3 : AxisEdge (x3, y3) (x4, y4))
    (hH0 : heading (x1, y1) (x2, y2) = left (heading (x0, y0) (x1, y1)))
    (hH1 : heading (x2, y2) (x3, y3) = left (heading (x1, y1) (x2, y2)))
    (hH2 : heading (x3, y3) (x4, y4) = left (heading (x2, y2) (x3, y3)))
    (hD : Disjoint (segment ℝ (latticePoint (x0, y0)) (latticePoint (x1, y1)))
      (segment ℝ (latticePoint (x3, y3)) (latticePoint (x4, y4))))
    (hle : (x3 - x2) ^ 2 + (y3 - y2) ^ 2 ≤ (x1 - x0) ^ 2 + (y1 - y0) ^ 2) :
    (x4 - x3) ^ 2 + (y4 - y3) ^ 2 < (x2 - x1) ^ 2 + (y2 - y1) ^ 2 := by
  have c0 := OMA.heading_cases _ _ _ _ hA0
  have c1 := OMA.heading_cases _ _ _ _ hA1
  have c2 := OMA.heading_cases _ _ _ _ hA2
  have c3 := OMA.heading_cases _ _ _ _ hA3
  by_contra hcon
  push Not at hcon
  rcases c0 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
  rcases c1 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
  rw [a3, b3] at hH0 <;> norm_num [left, Prod.ext_iff] at hH0 <;>
  rcases c2 with ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩ <;>
  rw [b3, d3] at hH1 <;> norm_num [left, Prod.ext_iff] at hH1 <;>
  rcases c3 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
  rw [d3, e3] at hH2 <;> norm_num [left, Prod.ext_iff] at hH2 <;> subst_vars
  · have h1 : x0 ≤ x4 := by nlinarith
    have h2 : y4 ≤ y1 := by nlinarith
    exact Set.disjoint_left.mp hD (OMA.memH x4 y1 x0 x2 (by omega)) (OMA.memV x4 y1 y3 y4 (by omega))
  · have h1 : x4 ≤ x0 := by nlinarith
    have h2 : y1 ≤ y4 := by nlinarith
    exact Set.disjoint_left.mp hD (OMA.memH x4 y1 x0 x2 (by omega)) (OMA.memV x4 y1 y3 y4 (by omega))
  · have h1 : y0 ≤ y4 := by nlinarith
    have h2 : x1 ≤ x4 := by nlinarith
    exact Set.disjoint_left.mp hD (OMA.memV x1 y4 y0 y2 (by omega)) (OMA.memH x1 y4 x3 x4 (by omega))
  · have h1 : y4 ≤ y0 := by nlinarith
    have h2 : x4 ≤ x1 := by nlinarith
    exact Set.disjoint_left.mp hD (OMA.memV x1 y4 y0 y2 (by omega)) (OMA.memH x1 y4 x3 x4 (by omega))

theorem OMA.solution : type_of% @OMA.S_mo_180147.main := by
  intro n p hA hH hD i j hij hj hle
  have step : ∀ k, k + 3 < n → edgeLength p (k + 2) ≤ edgeLength p k →
      edgeLength p (k + 3) < edgeLength p (k + 1) := by
    intro k hk h
    rw [OMA.len_le_iff] at h
    rw [OMA.len_lt_iff]
    exact OMA.core (p k).1 (p k).2 (p (k+1)).1 (p (k+1)).2 (p (k+2)).1 (p (k+2)).2
      (p (k+3)).1 (p (k+3)).2 (p (k+4)).1 (p (k+4)).2
      (hA k (by omega)) (hA (k+1) (by omega)) (hA (k+2) (by omega)) (hA (k+3) (by omega))
      (hH k (by omega)) (hH (k+1) (by omega)) (hH (k+2) (by omega))
      (hD k (k+3) (by omega) (by omega)) h
  induction j, hij using Nat.le_induction with
  | base => exact step i (by omega) hle
  | succ m hm ih => exact step m (by omega) (ih (by omega)).le
