import OMAReductions.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1
import Mathlib

/-! Translation between the coordinate form and the Euclidean form. For `u v : Fin 4 → ℝ`,
`dist (toLp u) (toLp v) = √(∑ (u i - v i)^2)` and `toLp u` lies on the unit sphere iff
`∑ u i ^ 2 = 1`; with `N ≥ 0`, `√a ≤ N √b ↔ a ≤ N^2 b`. A Euclidean bi-Lipschitz bound with constant
`N` gives the squared coordinate bound with `N + 1 ≥ 1`; the hypothesis then supplies a chain
`C 0, ..., C m = P` with `C 0` mapping the sphere onto the sphere and each straight-line homotopy
bounded, which is the required `ReflTransGen` chain from `Q = C 0` to `P`. -/

namespace SchR1H2R1H1

open Metric

theorem dist_toLp (u v : Fin 4 → ℝ) :
    dist (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 4)) (WithLp.toLp 2 v) =
      √(∑ i, (u i - v i) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, sq_abs]

theorem mem_sphere_toLp (u : Fin 4 → ℝ) :
    (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 4)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
      ∑ i, u i ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem dist_E (a b : EuclideanSpace ℝ (Fin 4)) :
    dist a b = √(∑ i, (a.ofLp i - b.ofLp i) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, sq_abs]

theorem mem_E (a : EuclideanSpace ℝ (Fin 4)) :
    a ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔ ∑ i, (a.ofLp i) ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem sqrt_le_iff (N a b : ℝ) (hN : 0 ≤ N) (hb : 0 ≤ b) :
    √a ≤ N * √b ↔ a ≤ N ^ 2 * b := by
  rw [show N * √b = √(N ^ 2 * b) by rw [Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hN]]
  exact Real.sqrt_le_sqrt_iff (by positivity)

end SchR1H2R1H1

open SchR1H2R1H1 Metric Set in
theorem OMA.solution : OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1.H1 := by
  intro h
  dsimp only at h ⊢
  intro P hP
  obtain ⟨N, hN⟩ := hP
  have hsq : ∀ x y : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 → ∑ i : Fin 4, y i ^ 2 = 1 →
      ∑ i : Fin 4, (x i - y i) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) ^ 2 *
        ∑ i : Fin 4, (MvPolynomial.aeval x (P i) - MvPolynomial.aeval y (P i)) ^ 2 := by
    intro x y hx hy
    have h1 := hN ⟨WithLp.toLp 2 x, (mem_sphere_toLp x).mpr hx⟩
      ⟨WithLp.toLp 2 y, (mem_sphere_toLp y).mpr hy⟩
    simp only [WithLp.ofLp_toLp, dist_toLp] at h1
    have hb : 0 ≤ ∑ i : Fin 4,
        (MvPolynomial.aeval x (P i) - MvPolynomial.aeval y (P i)) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have h2 : √(∑ i : Fin 4, (x i - y i) ^ 2) ≤ ((N + 1 : ℕ) : ℝ) *
        √(∑ i : Fin 4, (MvPolynomial.aeval x (P i) - MvPolynomial.aeval y (P i)) ^ 2) := by
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      push_cast; linarith
    exact (sqrt_le_iff _ _ _ (by positivity) hb).mp h2
  obtain ⟨m, C, hlast, hsph, honto, hseg⟩ := h P ⟨N + 1, by omega, hsq⟩
  refine ⟨C 0, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx := (mem_E _).mp x.prop
      rw [mem_E]
      simp only [WithLp.ofLp_toLp]
      exact hsph _ hx
    · intro hy
      rw [mem_E] at hy
      obtain ⟨x, hx, hxy⟩ := honto _ hy
      refine ⟨⟨WithLp.toLp 2 x, (mem_sphere_toLp x).mpr hx⟩, ?_⟩
      simp only [WithLp.ofLp_toLp]
      exact congrArg (WithLp.toLp 2) (funext hxy)
  · have key : ∀ j (hj : j ≤ m), Relation.ReflTransGen
        (fun A B : Fin 4 → MvPolynomial (Fin 4) ℚ => ∃ N : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
          ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
            dist x.val y.val ≤ (N : ℝ) *
              dist ((WithLp.toLp 2 (fun i => MvPolynomial.aeval x.val.ofLp (A i)) :
                  EuclideanSpace ℝ (Fin 4)) +
                t • (WithLp.toLp 2 (fun i => MvPolynomial.aeval x.val.ofLp (B i)) -
                  WithLp.toLp 2 (fun i => MvPolynomial.aeval x.val.ofLp (A i))))
                ((WithLp.toLp 2 (fun i => MvPolynomial.aeval y.val.ofLp (A i)) :
                  EuclideanSpace ℝ (Fin 4)) +
                t • (WithLp.toLp 2 (fun i => MvPolynomial.aeval y.val.ofLp (B i)) -
                  WithLp.toLp 2 (fun i => MvPolynomial.aeval y.val.ofLp (A i)))))
        (C 0) (C ⟨j, by omega⟩) := by
      intro j
      induction j with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ j ih =>
        intro hj
        refine Relation.ReflTransGen.tail (ih (by omega)) ?_
        obtain ⟨M, hM⟩ := hseg ⟨j, by omega⟩
        refine ⟨M, fun t ht x y => ?_⟩
        have hx := (mem_E _).mp x.prop
        have hy := (mem_E _).mp y.prop
        have h1 := hM t ht _ _ hx hy
        have hb : 0 ≤ ∑ i : Fin 4,
            (((1 - t) * MvPolynomial.aeval x.val.ofLp (C (Fin.castSucc ⟨j, by omega⟩) i) +
              t * MvPolynomial.aeval x.val.ofLp (C (Fin.succ ⟨j, by omega⟩) i)) -
             ((1 - t) * MvPolynomial.aeval y.val.ofLp (C (Fin.castSucc ⟨j, by omega⟩) i) +
              t * MvPolynomial.aeval y.val.ofLp (C (Fin.succ ⟨j, by omega⟩) i))) ^ 2 :=
          Finset.sum_nonneg (fun i _ => sq_nonneg _)
        have h2 := (sqrt_le_iff _ _ _ (by positivity) hb).mpr h1
        have e : ∀ z : Fin 4 → ℝ,
            (WithLp.toLp 2 (fun i => MvPolynomial.aeval z (C ⟨j, by omega⟩ i)) +
              t • (WithLp.toLp 2 (fun i => MvPolynomial.aeval z (C ⟨j + 1, by omega⟩ i)) -
                WithLp.toLp 2 (fun i => MvPolynomial.aeval z (C ⟨j, by omega⟩ i))) :
              EuclideanSpace ℝ (Fin 4)) =
            WithLp.toLp 2 (fun i => (1 - t) * MvPolynomial.aeval z (C (Fin.castSucc ⟨j, by omega⟩) i) +
              t * MvPolynomial.aeval z (C (Fin.succ ⟨j, by omega⟩) i)) := by
          intro z
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.toLp_apply,
            smul_eq_mul, Fin.castSucc_mk, Fin.succ_mk]
          ring
        dsimp only
        rw [e, e, dist_E, dist_toLp]
        exact h2
    have := key m le_rfl
    rw [show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl, hlast] at this
    exact this
