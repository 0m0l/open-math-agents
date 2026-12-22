import OMAStatements.S_mo_416967

open OMA.S_mo_416967

namespace OMA.P_mo_416967

lemma phase_line {n : ℕ} (ξ x : Space n) (j : Fin n) (t : ℝ) :
    phase ξ (coordinateLine j x t) = phase ξ x + t * ξ j := by
  unfold phase coordinateLine
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

lemma word_real {n : ℕ} (ξ : Space n) (w : List (Fin n)) :
    wordDerivative w (fun y => Real.exp (phase ξ y)) =
      fun y => (w.map ξ).prod * Real.exp (phase ξ y) := by
  induction w with
  | nil => funext y; simp [wordDerivative]
  | cons j w ih =>
    funext y
    simp only [wordDerivative, ih, List.map_cons, List.prod_cons]
    unfold partialDerivative
    have hf : (fun t : ℝ => (w.map ξ).prod * Real.exp (phase ξ (coordinateLine j y t))) =
        (fun t : ℝ => (w.map ξ).prod * Real.exp (phase ξ y + t * ξ j)) := by
      funext t; rw [phase_line]
    have h : HasDerivAt (fun t : ℝ => (w.map ξ).prod * Real.exp (phase ξ y + t * ξ j))
        ((w.map ξ).prod * (Real.exp (phase ξ y + 0 * ξ j) * (1 * ξ j))) 0 :=
      ((((hasDerivAt_id (0:ℝ)).mul_const (ξ j)).const_add (phase ξ y)).exp).const_mul _
    rw [hf, h.deriv]; simp; ring

lemma word_cplx {n : ℕ} (ξ : Space n) (q : ℂ) (w : List (Fin n)) :
    wordDerivative w (fun y => Complex.exp (q * (phase ξ y : ℂ))) =
      fun y => (w.map (fun j => q * (ξ j : ℂ))).prod * Complex.exp (q * (phase ξ y : ℂ)) := by
  induction w with
  | nil => funext y; simp [wordDerivative]
  | cons j w ih =>
    funext y
    simp only [wordDerivative, ih, List.map_cons, List.prod_cons]
    unfold partialDerivative
    set P := (w.map (fun j => q * (ξ j : ℂ))).prod
    have h0 : HasDerivAt (fun z : ℂ => P * Complex.exp (q * ((phase ξ y : ℂ) + z * (ξ j : ℂ))))
        (P * (Complex.exp (q * ((phase ξ y : ℂ) + ((0:ℝ):ℂ) * (ξ j : ℂ))) * (q * (1 * (ξ j : ℂ)))))
        ((0:ℝ):ℂ) :=
      (((((hasDerivAt_id ((0:ℝ):ℂ)).mul_const (ξ j : ℂ)).const_add (phase ξ y : ℂ)).const_mul
        q).cexp).const_mul P
    have h := h0.comp_ofReal
    have hf : (fun t : ℝ => P * Complex.exp (q * (phase ξ (coordinateLine j y t) : ℂ))) =
        (fun t : ℝ => P * Complex.exp (q * ((phase ξ y : ℂ) + (t : ℂ) * (ξ j : ℂ)))) := by
      funext t; simp only [phase_line, Complex.ofReal_add, Complex.ofReal_mul]
    rw [hf, h.deriv]; simp; ring

lemma prod_I {n : ℕ} (ξ : Space n) (w : List (Fin n)) :
    (w.map fun j => Complex.I * (ξ j : ℂ)).prod =
      Complex.I ^ w.length * (w.map fun j => (ξ j : ℂ)).prod := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih]; ring

end OMA.P_mo_416967

theorem OMA.solution : type_of% @OMA.S_mo_416967.main := by
  intro n s x ξ
  refine ⟨?_, ?_, ?_⟩
  · intro a
    unfold differentialOperator symbol
    simp only [OMA.P_mo_416967.word_real]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : Real.exp (-phase ξ x) * Real.exp (phase ξ x) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (a w x * (w.map ξ).prod) * e
  · intro a q
    unfold differentialOperator symbol
    simp only [OMA.P_mo_416967.word_cplx]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : Complex.exp (-(q * (phase ξ x : ℂ))) * Complex.exp (q * (phase ξ x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination (a w x * (w.map (fun j => q * (ξ j : ℂ))).prod) * e
  · intro a m
    unfold symbol
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.mem_filter] at hw
    rw [OMA.P_mo_416967.prod_I, hw.2]; ring
