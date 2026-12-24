import OMAStatements.S_mo_448123
import Mathlib

namespace OMA.S_mo_448123

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

lemma int_lin {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ} {Z : Fin m → Ω → ℝ}
    (hZ : ∀ e, Integrable (Z e) μ) (h0 : ∀ e, ∫ ω, Z e ω ∂μ = 0) (a : Fin m → ℝ) :
    ∫ ω, ∑ e, a e * Z e ω ∂μ = 0 := by
  rw [integral_finsetSum _ (fun e _ => (hZ e).const_mul _)]
  simp [integral_const_mul, h0]

lemma int_quad {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ} {Z : Fin m → Ω → ℝ}
    {dt : ℝ} (hZZ : ∀ e f, Integrable (fun ω => Z e ω * Z f ω) μ)
    (h2 : ∀ e f, ∫ ω, Z e ω * Z f ω ∂μ = if e = f then dt else 0) (a b : Fin m → ℝ) :
    ∫ ω, (∑ e, a e * Z e ω) * (∑ f, b f * Z f ω) ∂μ = dt * ∑ e, a e * b e := by
  have : ∀ ω, (∑ e, a e * Z e ω) * (∑ f, b f * Z f ω) =
      ∑ e, ∑ f, (a e * b f) * (Z e ω * Z f ω) := by
    intro ω; rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  simp_rw [this]
  rw [integral_finsetSum _ (fun e _ => integrable_finsetSum _ fun f _ => (hZZ e f).const_mul _)]
  simp_rw [integral_finsetSum _ (fun f _ => (hZZ _ f).const_mul _), integral_const_mul, h2]
  simp [Finset.mul_sum, mul_comm]

lemma sum_inc {n m : ℕ} (tail head : Fin m → Fin n) (e : Fin m) :
    ∑ i, incidence tail head i e = 0 := by
  simp [incidence, Finset.sum_sub_distrib]

end OMA.S_mo_448123

open Finset MeasureTheory ProbabilityTheory OMA.S_mo_448123 in
open scoped BigOperators NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_448123.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m A x hx
    refine ⟨fun e f i => ⟨?_, by simp only [localMixed]; ring⟩, ?_, ?_, ?_⟩
    · have hs : Real.sqrt (x i) ≠ 0 := (Real.sqrt_pos.mpr (hx i)).ne'
      have h1 : HasDerivAt (fun t : ℝ => x i + t * (A i f * Real.sqrt (x i)))
          (1 * (A i f * Real.sqrt (x i))) 0 :=
        ((hasDerivAt_id (0:ℝ)).mul_const _).const_add _
      have h2 := (h1.sqrt (by simpa using (hx i).ne')).const_mul (A i e)
      have key : A i e * (1 * (A i f * Real.sqrt (x i)) /
          (2 * Real.sqrt (x i + 0 * (A i f * Real.sqrt (x i))))) = localMixed A e f i := by
        simp only [localMixed, zero_mul, add_zero, one_mul]
        field_simp
      exact h2.congr_deriv key
    · intro dt z i
      simp only [localMilstein, localMixed, driverStep, driverCov, sq, Finset.sum_mul_sum]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rw [sub_div, sub_div, Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun f _ => by ring
      · rw [Finset.sum_div]; exact Finset.sum_congr rfl fun e _ => by ring
    · intro i
      simp only [localMixed, driverCov, Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => by ring
    · intro i j
      have : driverCov A j i = driverCov A i j := by
        simp only [driverCov]; exact Finset.sum_congr rfl fun e _ => by ring
      rw [this]; constructor <;> intro h <;> linarith
  · intro x r s hx
    have := Real.sq_sqrt hx
    nlinarith
  · intro Ω _ μ n m A x Z dt hZ hZZ h0 h2
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · have : ∀ ω, Real.sqrt (x i) * driverStep A (fun e => Z e ω) i =
          ∑ e, (Real.sqrt (x i) * A i e) * Z e ω := by
        intro ω; simp only [driverStep, Finset.mul_sum, mul_assoc]
      simp_rw [this]; exact int_lin hZ h0 _
    · have : ∀ ω, (Real.sqrt (x i) * driverStep A (fun e => Z e ω) i) *
          (Real.sqrt (x j) * driverStep A (fun e => Z e ω) j) =
          (∑ e, (Real.sqrt (x i) * A i e) * Z e ω) * (∑ e, (Real.sqrt (x j) * A j e) * Z e ω) := by
        intro ω; simp only [driverStep, Finset.mul_sum, mul_assoc]
      simp_rw [this]; rw [int_quad hZZ h2]
      simp only [driverCov, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => by ring
  · intro n m tail head w x
    refine ⟨fun e f i hV => ?_, fun i => ?_, fun z => ?_, fun J => ?_⟩
    · have hs : Real.sqrt (faceVariance tail head w x e) ≠ 0 := (Real.sqrt_pos.mpr hV).ne'
      set c := faceField tail head w x f (tail e) + faceField tail head w x f (head e)
      have h1 : HasDerivAt (fun t : ℝ => w e * ((x (tail e) + t * faceField tail head w x f (tail e))
          + (x (head e) + t * faceField tail head w x f (head e)))) (w e * c) 0 := by
        have a1 := ((hasDerivAt_id (0:ℝ)).mul_const (faceField tail head w x f (tail e))).const_add
          (x (tail e))
        have a2 := ((hasDerivAt_id (0:ℝ)).mul_const (faceField tail head w x f (head e))).const_add
          (x (head e))
        exact ((a1.add a2).const_mul (w e)).congr_deriv (by simp only [one_mul]; rfl)
      have h2 := (h1.sqrt (by simpa [faceVariance] using hV.ne')).const_mul
        (incidence tail head i e)
      have key : incidence tail head i e *
          (w e * c / (2 * Real.sqrt (w e * (x (tail e) + 0 * faceField tail head w x f (tail e) +
            (x (head e) + 0 * faceField tail head w x f (head e)))))) = faceMixed tail head w x e f i := by
        simp only [faceMixed, faceVariance, zero_mul, add_zero, c]
        ring
      exact h2.congr_deriv key
    · rw [div_eq_zero_iff]; left
      simp only [faceMixed, faceField]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases h : tail e = head e
      · simp [incidence, h]
      · simp [incidence, h, Ne.symm h]
    · simp only [faceStep, faceField]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      simp_rw [mul_assoc]
      rw [← Finset.sum_mul, sum_inc, zero_mul]
    · simp only [faceSecondOrder, faceMixed]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      simp_rw [mul_assoc]
      rw [← Finset.sum_mul, sum_inc, zero_mul]
  · intro Ω _ μ n m tail head w x Z dt hV hZ hZZ h0 h2
    refine ⟨fun i => int_lin hZ h0 _, fun i j => ?_⟩
    simp only [faceStep]
    rw [int_quad hZZ h2]
    congr 1
    simp only [faceCov, faceField]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := Real.mul_self_sqrt (hV e)
    linear_combination (incidence tail head i e * incidence tail head j e) * this
  · simp [faceMixed, faceField, faceVariance, incidence]
  · intro u v drift hu hv dt hdt
    have hset : {z : ℝ | u + drift + faceStep (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1)
        (fun _ => 1) (![u, v] : State 2) (fun _ => z) 0 < 0} =
        Set.Ioi ((u + drift) / Real.sqrt (u + v)) := by
      have hs : 0 < Real.sqrt (u + v) := Real.sqrt_pos.mpr (by linarith)
      ext z
      simp [faceStep, faceField, faceVariance, incidence]
      rw [div_lt_iff₀ hs]
      constructor <;> intro h <;> linarith
    rw [hset, pos_iff_ne_zero]
    intro h0
    have := gaussianReal_absolutelyContinuous' 0 hdt h0
    simp at this
