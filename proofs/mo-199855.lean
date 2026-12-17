import OMAStatements.S_mo_199855
import Mathlib

open OMA.S_mo_199855 Polynomial
open scoped ComplexConjugate

theorem diffEval (D : ℕ) (q : ℂ[X]) (z w : ℂ) :
    (w - z) * (difference D q).eval₂ (evalRingHom z) w = z ^ D * q.eval w - q.eval z * w ^ D := by
  have hP : ((C ((X : ℂ[X]) ^ D) * q.map C - C q * (X : ℂ[X][X]) ^ D) : ℂ[X][X]) =
      ((X : ℂ[X][X]) - C (X : ℂ[X])) * difference D q := by
    have h := modByMonic_add_div (C ((X : ℂ[X]) ^ D) * q.map C - C q * (X : ℂ[X][X]) ^ D)
      ((X : ℂ[X][X]) - C (X : ℂ[X]))
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    have h0 : (C ((X : ℂ[X]) ^ D) * q.map C - C q * (X : ℂ[X][X]) ^ D).eval (X : ℂ[X]) = 0 := by
      simp [eval_map, eval₂_C_X]
      ring
    rw [h0, C_0, zero_add] at h
    exact h.symm
  have := congrArg (eval₂ (evalRingHom z) w) hP
  have hc : (evalRingHom z).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := by ext; simp
  simp only [eval₂_map, hc, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X_pow, coe_evalRingHom,
    eval_pow, eval_X, eval₂_X, eval₂_C] at this
  rw [← this]
  rfl

theorem conjEval (D : ℕ) (p : Fin (2 * D + 1) → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    (conjugateNumerator D p).eval z = z ^ (2 * D) * conj ((numerator D p).eval z) := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  have hcz : conj z = z⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  simp only [conjugateNumerator, numerator, eval_finsetSum, eval_C_mul, eval_X_pow, map_sum,
    map_mul, map_pow, hcz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val ≤ 2 * D := Nat.lt_succ_iff.mp i.isLt
  rw [pow_sub₀ z hz0 hi, inv_pow]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_199855.main := by
  intro D p
  have part1 : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → z ≠ w →
      (curve D p z = curve D p w ↔
        (difference D (numerator D p)).eval₂ (evalRingHom z) w = 0 ∧
        (difference D (conjugateNumerator D p)).eval₂ (evalRingHom z) w = 0) := by
    intro z w hz hw hzw
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw
    have hwz : w - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzw)
    have hcz : conj z = z⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
    have hcw : conj w = w⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hw]; simp
    set A := (numerator D p).eval z
    set B := (numerator D p).eval w
    have e1 : (difference D (numerator D p)).eval₂ (evalRingHom z) w = 0 ↔
        z ^ D * B - A * w ^ D = 0 := by
      rw [← diffEval]
      constructor
      · intro h; rw [h, mul_zero]
      · intro h; exact (mul_eq_zero.mp h).resolve_left hwz
    have e2 : (difference D (conjugateNumerator D p)).eval₂ (evalRingHom z) w = 0 ↔
        z ^ D * (w ^ (2 * D) * conj B) - z ^ (2 * D) * conj A * w ^ D = 0 := by
      rw [← conjEval D p w hw, ← conjEval D p z hz, ← diffEval]
      constructor
      · intro h; rw [h, mul_zero]
      · intro h; exact (mul_eq_zero.mp h).resolve_left hwz
    have hc : curve D p z = curve D p w ↔ z ^ D * B - A * w ^ D = 0 := by
      simp only [curve]
      rw [div_eq_div_iff (pow_ne_zero _ hz0) (pow_ne_zero _ hw0), sub_eq_zero]
      constructor <;> intro h <;> linear_combination -h
    have hw' : (w⁻¹) ^ D * w ^ D = 1 := by rw [inv_pow]; exact inv_mul_cancel₀ (pow_ne_zero _ hw0)
    have hz' : (z⁻¹) ^ D * z ^ D = 1 := by rw [inv_pow]; exact inv_mul_cancel₀ (pow_ne_zero _ hz0)
    rw [e1, e2, hc]
    constructor
    · intro h
      refine ⟨h, ?_⟩
      have h' : A * w ^ D = B * z ^ D := by linear_combination -h
      have hcj := congrArg conj h'
      simp only [map_mul, map_pow, hcz, hcw] at hcj
      have hBA : conj B * w ^ D = conj A * z ^ D := by
        linear_combination (-(z ^ D * w ^ D)) * hcj + (conj A * z ^ D) * hw' - (conj B * w ^ D) * hz'
      have e3 : w ^ (2 * D) = w ^ D * w ^ D := by rw [two_mul, pow_add]
      have e4 : z ^ (2 * D) = z ^ D * z ^ D := by rw [two_mul, pow_add]
      rw [e3, e4]
      linear_combination (z ^ D * w ^ D) * hBA
    · intro h
      have e3 : w ^ (2 * D) = w ^ D * w ^ D := by rw [two_mul, pow_add]
      have e4 : z ^ (2 * D) = z ^ D * z ^ D := by rw [two_mul, pow_add]
      have h2 : z ^ D * w ^ D * (conj B * w ^ D - conj A * z ^ D) = 0 := by
        rw [e3, e4] at h
        linear_combination h.2
      have h3 : conj B * w ^ D = conj A * z ^ D := by
        have := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ hw0))
        linear_combination this
      have hcj := congrArg conj h3
      simp only [map_mul, map_pow, Complex.conj_conj, hcz, hcw] at hcj
      linear_combination (z ^ D * w ^ D) * hcj - (B * z ^ D) * hw' + (A * w ^ D) * hz'
  refine ⟨part1, ?_⟩
  split_ifs with hres
  · exact le_top
  · set R := crossingResultant D p
    have hsub : crossingValues D p ⊆ curve D p '' (R.roots.toFinset : Set ℂ) := by
      rintro v ⟨z, w, hz, hw, hzw, rfl, hv⟩
      refine ⟨z, ?_, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hres]
      have h := (part1 z w hz hw hzw).mp hv.symm
      set f := difference D (numerator D p)
      set g := difference D (conjugateNumerator D p)
      obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant f g
        (le_max_right 1 f.natDegree) (le_max_right 1 g.natDegree) (Or.inl (by omega))
      have := congrArg (eval₂ (evalRingHom z) w) hab
      simp only [eval₂_add, eval₂_mul, h.1, h.2, zero_mul, add_zero, eval₂_C,
        coe_evalRingHom] at this
      exact this.symm
    calc (crossingValues D p).encard ≤ (curve D p '' (R.roots.toFinset : Set ℂ)).encard :=
          Set.encard_le_encard hsub
      _ ≤ (R.roots.toFinset : Set ℂ).encard := Set.encard_image_le _ _
      _ = (R.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (R.natDegree : ℕ∞) := by
          exact_mod_cast (Multiset.toFinset_card_le _).trans (card_roots' R)
