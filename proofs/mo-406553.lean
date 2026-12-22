import OMAStatements.S_mo_406553
import Mathlib

namespace OMA.P_mo_406553

open Matrix

/-- The diagonal matrix diag(e^a, e^(-a)) as an element of SL(2, C). -/
noncomputable def G (a : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![Complex.exp a, 0; 0, Complex.exp (-a)], by
    simp [Matrix.det_fin_two, ← Complex.exp_add]⟩

lemma G_val (a : ℂ) :
    (G a : Matrix (Fin 2) (Fin 2) ℂ) = !![Complex.exp a, 0; 0, Complex.exp (-a)] := rfl

lemma G_mul_inv (a b : ℂ) : G a * (G b)⁻¹ = G (a - b) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, G_val, G_val, G_val,
    Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [← Complex.exp_add, sub_eq_add_neg, add_comm]

lemma exp_unit (c : ℂ) (hc : c.re = 0) :
    Complex.exp c * (starRingEnd ℂ) (Complex.exp c) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have : c + (starRingEnd ℂ) c = 0 := by
    apply Complex.ext <;> simp [hc]
  rw [this, Complex.exp_zero]

lemma G_mem (c : ℂ) (hc : c.re = 0) :
    (G c : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, (G c).2⟩
  rw [Matrix.mem_unitaryGroup_iff, G_val]
  have h1 := exp_unit c hc
  have h2 := exp_unit (-c) (by simp [hc])
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h1, h2]

lemma col_norm (H : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : ℂ)
    (hH : ((H * (G a)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ‖(H : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 + ‖(H : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2
      = Real.exp (2 * a.re) := by
  set K : Matrix.SpecialLinearGroup (Fin 2) ℂ := H * (G a)⁻¹ with hK
  have hu : star (K : Matrix (Fin 2) (Fin 2) ℂ) * (K : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hH).1
  have hHK : H = K * G a := by simp [hK]
  have e0 : ∀ i : Fin 2, (H : Matrix (Fin 2) (Fin 2) ℂ) i 0
      = (K : Matrix (Fin 2) (Fin 2) ℂ) i 0 * Complex.exp a := by
    intro i
    rw [hHK, Matrix.SpecialLinearGroup.coe_mul, G_val]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h00 := congrFun (congrFun hu 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq] at h00
  have h00' : ‖(K : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2
      + ‖(K : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 = 1 := by
    have h3 : (((‖(K : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2
      + ‖(K : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 : ℝ)) : ℂ) = 1 := by
      push_cast
      rw [← Complex.conj_mul', ← Complex.conj_mul']
      exact h00
    exact_mod_cast h3
  rw [e0 0, e0 1, norm_mul, norm_mul, Complex.norm_exp, mul_pow, mul_pow, ← add_mul, h00',
    one_mul, two_mul, Real.exp_add, sq]

end OMA.P_mo_406553

open OMA.P_mo_406553 in
theorem OMA.solution : type_of% @OMA.S_mo_406553.main := by
  refine ⟨fun p => G (p.1 * (starRingEnd ℂ) p.2 / 2), fun p => G (p.1 * (starRingEnd ℂ) p.2 / 2),
    fun p => G ((starRingEnd ℂ) p.1 * p.2 / 2), ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [G_mul_inv]
    exact G_mem _ (by simp)
  · intro p
    rw [G_mul_inv]
    refine G_mem _ ?_
    simp [Complex.mul_re]
  · intro w i j
    fin_cases i <;> fin_cases j <;> simp [G_val] <;> fun_prop
  · intro z i j
    fin_cases i <;> fin_cases j <;> simp [G_val] <;> fun_prop
  · rintro ⟨h, hd, he⟩
    have key : ∀ t : ℂ, ‖(h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2
        + ‖(h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 = Real.exp (-(‖t‖ ^ 2)) := by
      intro t
      rw [col_norm _ _ (he (t, -t))]
      congr 1
      have h1 : t * (starRingEnd ℂ) (-t) / 2 = ((-(‖t‖ ^ 2) / 2 : ℝ) : ℂ) := by
        rw [map_neg, mul_neg, Complex.mul_conj']
        push_cast
        ring
      show 2 * (t * (starRingEnd ℂ) (-t) / 2).re = -(‖t‖ ^ 2)
      rw [h1, Complex.ofReal_re]
      ring
    let v : ℂ → EuclideanSpace ℂ (Fin 2) := fun t =>
      WithLp.toLp 2 ![(h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 0 0,
        (h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 1 0]
    have hv : Differentiable ℂ v := by
      rw [differentiable_euclidean]
      intro i
      have hl : Differentiable ℂ (fun t : ℂ => ((t, -t) : ℂ × ℂ)) :=
        differentiable_id.prodMk differentiable_neg
      fin_cases i
      · exact (hd 0 0).comp hl
      · exact (hd 1 0).comp hl
    have hn : ∀ t, ‖v t‖ ^ 2 = Real.exp (-(‖t‖ ^ 2)) := by
      intro t
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      exact key t
    have hb := Complex.norm_le_of_forall_mem_frontier_norm_le (f := v) (U := Metric.ball 0 1)
      Metric.isBounded_ball hv.diffContOnCl (C := Real.sqrt (Real.exp (-1))) (by
        intro z hz
        rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hz
        have h2 : ‖v z‖ ^ 2 = Real.exp (-1) := by rw [hn, hz]; norm_num
        rw [← h2, Real.sqrt_sq (norm_nonneg _)])
      (z := 0) (subset_closure (Metric.mem_ball_self one_pos))
    have h0 : ‖v 0‖ ^ 2 = 1 := by rw [hn]; simp
    have h3 : ‖v 0‖ ^ 2 ≤ Real.exp (-1) := by
      calc ‖v 0‖ ^ 2 ≤ (Real.sqrt (Real.exp (-1))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = Real.exp (-1) := Real.sq_sqrt (Real.exp_pos _).le
    have h4 : Real.exp (-1) < 1 := by
      have h5 := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
      rwa [Real.exp_zero] at h5
    linarith
