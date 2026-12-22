import OMAStatements.S_mo_449548
import Mathlib

open scoped InnerProductSpace ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_449548.main := by
  intro v hv f hf
  have e1 : ∀ a b, ‖v a + v b‖ ^ 2 = 2 + 2 * ⟪v a, v b⟫_ℝ := by
    intro a b; rw [norm_add_sq_real, hv, hv]; ring
  have e2 : ∀ a b, ‖v a - v b‖ ^ 2 = 2 - 2 * ⟪v a, v b⟫_ℝ := by
    intro a b; rw [norm_sub_sq_real, hv, hv]; ring
  set p := ‖v 0 + v 1‖ * ‖v 2 + v 3‖ with hpdef
  set q := ‖v 0 + v 3‖ * ‖v 1 + v 2‖ with hqdef
  set r := ‖v 0 - v 2‖ * ‖v 1 - v 3‖ with hrdef
  have hf' : 4 * f = 2 * p ^ 2 + 2 * q ^ 2 - r ^ 2 := by
    rw [hf, hpdef, hqdef, hrdef, mul_pow, mul_pow, mul_pow, e1, e1, e1, e1, e2, e2]; ring
  have hp : 0 ≤ p := by positivity
  have hq : 0 ≤ q := by positivity
  have hr : 0 ≤ r := by positivity
  have ptol : r ≤ p + q := by
    have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (v 0) (-v 1) (v 2) (-v 3)
    simp only [dist_eq_norm] at h
    have a1 : ‖-v 1 - -v 3‖ = ‖v 1 - v 3‖ := by rw [← norm_neg]; congr 1; abel
    have a2 : ‖v 0 - -v 1‖ = ‖v 0 + v 1‖ := by rw [sub_neg_eq_add]
    have a3 : ‖v 2 - -v 3‖ = ‖v 2 + v 3‖ := by rw [sub_neg_eq_add]
    have a4 : ‖-v 1 - v 2‖ = ‖v 1 + v 2‖ := by rw [← norm_neg]; congr 1; abel
    have a5 : ‖v 0 - -v 3‖ = ‖v 0 + v 3‖ := by rw [sub_neg_eq_add]
    rw [a1, a2, a3, a4, a5] at h
    rw [hrdef, hpdef, hqdef]; linarith
  have hr2 : r ^ 2 ≤ (p + q) ^ 2 := pow_le_pow_left₀ hr ptol 2
  refine ⟨?_, ?_, ?_⟩
  · intro ψ hψ
    have hM : ∀ a i j, ψ a i * conj (ψ a j) = ((1 / 2 : ℂ) •
        !![(1 + v a 2 : ℂ), v a 0 - v a 1 * Complex.I; v a 0 + v a 1 * Complex.I, 1 - v a 2]) i j :=
      fun a i j => congrFun (congrFun (hψ a) i) j
    set Z := ⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ with hZ
    have formula : Z * conj Z = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        ((ψ 0 c * conj (ψ 0 a)) * (ψ 1 a * conj (ψ 1 c)) * (ψ 2 d * conj (ψ 2 b)) * (ψ 3 b * conj (ψ 3 d))
        + (ψ 0 c * conj (ψ 0 a)) * (ψ 1 a * conj (ψ 1 d)) * (ψ 2 d * conj (ψ 2 b)) * (ψ 3 b * conj (ψ 3 c))
        + (ψ 0 a * conj (ψ 0 c)) * (ψ 1 d * conj (ψ 1 a)) * (ψ 2 b * conj (ψ 2 d)) * (ψ 3 c * conj (ψ 3 b))
        + (ψ 0 c * conj (ψ 0 a)) * (ψ 1 b * conj (ψ 1 d)) * (ψ 2 d * conj (ψ 2 b)) * (ψ 3 a * conj (ψ 3 c))) := by
      simp only [hZ, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, map_add, map_mul,
        Complex.conj_conj]
      ring
    have key : ((4 * ‖Z‖ ^ 2 : ℝ) : ℂ) = 4 * (Z * conj Z) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    apply Complex.ofReal_injective
    rw [key, formula]
    simp only [hM]
    rw [hf]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    push_cast
    ring_nf
    simp only [Complex.I_sq, Complex.I_pow_four]
    ring_nf
  · nlinarith [sq_nonneg (p - q), hr2, hf']
  · constructor
    · intro h0
      have hpq : p = q := by nlinarith [sq_nonneg (p - q)]
      refine ⟨hpq, ?_⟩
      have : r ^ 2 = (2 * p) ^ 2 := by nlinarith
      have := (pow_left_inj₀ hr (by positivity) (by norm_num : (2:ℕ) ≠ 0)).mp this
      linarith
    · rintro ⟨h1, h2⟩
      have h1' : p = q := h1
      have h2' : r = 2 * p := h2
      nlinarith
