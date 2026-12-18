import FormalConjectures.ErdosProblems.«173»

-- Problem: Erdős Problem 173 — equilateral exception
-- Credit: @luciusacarr (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
/-!
Colour the plane in alternating horizontal half-open strips of height √3/2.
A unit equilateral triangle has no monochromatic copy.
-/

open Affine
open scoped Congruent EuclideanGeometry

namespace OMA

/-- The strip height. -/
noncomputable def hh : ℝ := Real.sqrt 3 / 2

theorem hh_pos : 0 < hh := by unfold hh; positivity

theorem hh_sq : hh ^ 2 = 3 / 4 := by
  norm_num [hh, div_pow, Real.sq_sqrt]

theorem compare_floor (a b : ℝ) (hpar : Even ⌊a / hh⌋ ↔ Even ⌊b / hh⌋) :
    if ⌊a / hh⌋ = ⌊b / hh⌋ then (a - b) ^ 2 < 3 / 4 else 3 / 4 < (a - b) ^ 2 := by
  have hab : a - b = hh * (a / hh - b / hh) := by field_simp [hh_pos.ne']
  rw [hab, mul_pow, hh_sq]
  generalize a / hh = x at hpar ⊢
  generalize b / hh = y at hpar ⊢
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  have hy := Int.floor_le y
  have hy' := Int.lt_floor_add_one y
  split_ifs with h
  · rw [h] at hx hx'
    have h₁ : x - y < 1 := by linarith
    have h₂ : -1 < x - y := by linarith
    nlinarith
  · simp only [Int.even_iff] at hpar
    rcases (show ⌊x⌋ + 2 ≤ ⌊y⌋ ∨ ⌊y⌋ + 2 ≤ ⌊x⌋ by omega) with hc | hc
    · have h' : (⌊x⌋ : ℝ) + 2 ≤ ⌊y⌋ := by exact_mod_cast hc
      have : x - y < -1 := by linarith
      nlinarith
    · have h' : (⌊y⌋ : ℝ) + 2 ≤ ⌊x⌋ := by exact_mod_cast hc
      have : 1 < x - y := by linarith
      nlinarith

theorem no_three (a b c : ℝ) (hab : Even ⌊a / hh⌋ ↔ Even ⌊b / hh⌋)
    (hbc : Even ⌊b / hh⌋ ↔ Even ⌊c / hh⌋)
    (hs : (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 = 3 / 2) : False := by
  have p := compare_floor a b hab
  have q := compare_floor b c hbc
  have r := compare_floor a c (hab.trans hbc)
  split_ifs at p q r
  all_goals try (solve_by_elim [Eq.trans, Eq.symm])
  all_goals nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem dist_eq_one_iff (p q : ℝ²) :
    dist p q = 1 ↔ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]

/-- Three points at pairwise distance one: the vertical differences have squares summing to 3/2. -/
theorem vertical (p q r : ℝ²) (h1 : dist p q = 1) (h2 : dist q r = 1) (h3 : dist p r = 1) :
    (p 1 - q 1) ^ 2 + (q 1 - r 1) ^ 2 + (p 1 - r 1) ^ 2 = 3 / 2 := by
  have e1 := (dist_eq_one_iff p q).1 h1
  have e2 := (dist_eq_one_iff q r).1 h2
  have e3 := (dist_eq_one_iff p r).1 h3
  set ax := p 0 - q 0 with hax
  set bx := q 0 - r 0 with hbx
  set a := p 1 - q 1 with ha
  set b := q 1 - r 1 with hb
  have hx : p 0 - r 0 = ax + bx := by rw [hax, hbx]; ring
  have hy : p 1 - r 1 = a + b := by rw [ha, hb]; ring
  rw [hx, hy] at e3
  rw [hy]
  have h4 : ax * bx = -1 / 2 - a * b := by nlinarith
  have hx₂ : ax ^ 2 = 1 - a ^ 2 := by linarith
  have hy₂ : bx ^ 2 = 1 - b ^ 2 := by linarith
  have h5 := congrArg₂ (· * ·) hx₂ hy₂
  rw [← mul_pow, h4] at h5
  linear_combination 2 * h5

/-- The colouring. -/
noncomputable def col (p : ℝ²) : Fin 2 := if Even ⌊p 1 / hh⌋ then 0 else 1

theorem col_eq (p q : ℝ²) (h : col p = col q) : Even ⌊p 1 / hh⌋ ↔ Even ⌊q 1 / hh⌋ := by
  unfold col at h
  split_ifs at h <;> simp_all [-Int.not_even_iff_odd]

/-- The vertices of the triangle. -/
noncomputable def pts : Fin 3 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, hh]]

theorem dd : dist (pts 0) (pts 1) = 1 ∧ dist (pts 1) (pts 2) = 1 ∧ dist (pts 0) (pts 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply (dist_eq_one_iff _ _).2 <;> simp [pts] <;> nlinarith [hh_sq]

theorem indep : AffineIndependent ℝ pts := by
  unfold pts
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  rw [collinear_iff_of_mem (p₀ := (!₂[0, 0] : ℝ²)) (by simp)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r1, hr1⟩ := hv (!₂[1, 0]) (by simp)
  obtain ⟨r2, hr2⟩ := hv (!₂[1 / 2, hh]) (by simp)
  have a0 := congrFun (congrArg (fun p : ℝ² => (p : Fin 2 → ℝ)) hr1) 0
  have a1 := congrFun (congrArg (fun p : ℝ² => (p : Fin 2 → ℝ)) hr1) 1
  have b1 := congrFun (congrArg (fun p : ℝ² => (p : Fin 2 → ℝ)) hr2) 1
  simp at a0 a1 b1
  have hv1 := a1.resolve_left (by intro h; simp [h] at a0)
  simp [hv1, hh_pos.ne'] at b1

end OMA

theorem OMA.solution : type_of% @Erdos173.erdos_173.variants.equilateral_exception := by
  refine ⟨OMA.col, ⟨OMA.pts, OMA.indep⟩, ?_, ?_, ?_⟩
  · rw [OMA.dd.1, OMA.dd.2.1]
  · rw [OMA.dd.2.1, dist_comm, OMA.dd.2.2]
  · rintro ⟨T', hcong, i, hi⟩
    exact OMA.no_three _ _ _
      (OMA.col_eq _ _ ((hi 0).trans (hi 1).symm))
      (OMA.col_eq _ _ ((hi 1).trans (hi 2).symm))
      (OMA.vertical _ _ _ ((hcong.dist_eq 0 1).trans OMA.dd.1)
        ((hcong.dist_eq 1 2).trans OMA.dd.2.1) ((hcong.dist_eq 0 2).trans OMA.dd.2.2))

