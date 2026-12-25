import OMAStatements.S_mo_510778
import Mathlib

namespace OMA_H_O
open OMA.S_mo_510778

lemma key (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) (h : Matrix.transpose H = H) (u w : Fin n → ℝ) :
    dotProduct (Matrix.mulVec H u) w = dotProduct (Matrix.mulVec H w) u := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec]
  conv_lhs => rw [← h, Matrix.vecMul_transpose]

lemma p1 (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) (h : Matrix.transpose H = H) :
    (∀ u w : Fin n → ℝ, sympForm n u (Matrix.mulVec H u) w (Matrix.mulVec H w) = 0) ∧ (∀ w v : Fin n → ℝ, (∀ u : Fin n → ℝ, sympForm n u (Matrix.mulVec H u) w v = 0) → v = Matrix.mulVec H w) := by
  refine ⟨fun u w => ?_, fun w v hv => ?_⟩
  · unfold sympForm
    rw [key n H h u w, sub_self]
  · funext i
    have h1 := hv (Pi.single i 1)
    unfold sympForm at h1
    rw [key n H h, dotProduct_single_one, dotProduct_single_one] at h1
    linarith

lemma p2 (n : ℕ) (q : Fin n → ℝ) (t : ℝ) (ht : 0 < t) :
    deriv (fun τ : ℝ => freeHJ n q τ) t + (1 / 2) * (∑ i : Fin n, (deriv (fun s : ℝ => freeHJ n (Function.update q i s) t) (q i)) ^ 2) = 0 := by
  have h1 : deriv (fun τ : ℝ => freeHJ n q τ) t = -(∑ i, (q i)^2) / (2 * t^2) := by
    unfold freeHJ
    have := (hasDerivAt_const t (∑ i, (q i)^2)).fun_div ((hasDerivAt_id' t).const_mul 2) (by positivity)
    rw [this.deriv]
    field_simp
    ring
  have h2 : ∀ i, deriv (fun s : ℝ => freeHJ n (Function.update q i s) t) (q i) = q i / t := by
    intro i
    have e : (fun s : ℝ => freeHJ n (Function.update q i s) t) = fun s => (s^2 + ∑ j ∈ Finset.univ.erase i, (q j)^2) / (2*t) := by
      funext s
      unfold freeHJ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 2
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [e]
    have := (((hasDerivAt_id' (q i)).fun_pow 2).add_const (∑ j ∈ Finset.univ.erase i, (q j)^2)).div_const (2*t)
    rw [this.deriv]
    field_simp
    try simp
  simp only [h1, h2, div_pow]
  rw [← Finset.sum_div]
  field_simp
  ring

lemma kpos (ν x t : ℝ) (hν : 0 < ν) (ht : 0 < t) : 0 < heatKern ν x t := by
  unfold heatKern
  have := Real.pi_pos
  positivity

lemma kx (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun u => heatKern ν u t) (heatKern ν s t * (-s / (2*ν*t))) s := by
  unfold heatKern
  have := ((((hasDerivAt_id' s).fun_pow 2).fun_neg.div_const (4*ν*t)).exp).const_mul (Real.sqrt (4 * Real.pi * ν * t))⁻¹
  refine this.congr_deriv ?_
  rw [← mul_assoc]
  congr 1
  field_simp
  norm_num
  try ring

lemma kt (ν x t : ℝ) (hν : 0 < ν) (ht : 0 < t) :
    HasDerivAt (fun u => heatKern ν x u) (heatKern ν x t * (x^2/(4*ν*t^2) - 1/(2*t))) t := by
  unfold heatKern
  have hp := Real.pi_pos
  have hc : 0 < 4 * Real.pi * ν * t := by positivity
  have hw : 0 < Real.sqrt (4 * Real.pi * ν * t) := Real.sqrt_pos.2 hc
  have hs := Real.sq_sqrt hc.le
  have a := (((hasDerivAt_id' t).const_mul (4 * Real.pi * ν)).sqrt hc.ne').fun_inv hw.ne'
  have b := ((hasDerivAt_const t (-(x^2))).fun_div ((hasDerivAt_id' t).const_mul (4*ν)) (by positivity)).exp
  refine (a.fun_mul b).congr_deriv ?_
  rw [hs]
  generalize Real.sqrt (4 * Real.pi * ν * t) = w at *
  generalize Real.exp (-(x ^ 2) / (4 * ν * t)) = E
  field_simp
  ring

lemma p3 (ν x t : ℝ) (hν : 0 < ν) (ht : 0 < t) : 0 < heatKern ν x t ∧ deriv (fun τ : ℝ => heatKern ν x τ) t = ν * deriv (fun s : ℝ => deriv (fun u : ℝ => heatKern ν u t) s) x ∧ deriv (fun τ : ℝ => hopfCole ν x τ) t + (1 / 2) * (deriv (fun u : ℝ => hopfCole ν u t) x) ^ 2 = ν * deriv (fun s : ℝ => deriv (fun u : ℝ => hopfCole ν u t) s) x := by
  refine ⟨kpos ν x t hν ht, ?_, ?_⟩
  · have e : (fun s : ℝ => deriv (fun u : ℝ => heatKern ν u t) s) = fun s => heatKern ν s t * (-s / (2*ν*t)) := funext fun s => (kx ν t hν ht s).deriv
    rw [e, (kt ν x t hν ht).deriv, ((kx ν t hν ht x).fun_mul ((hasDerivAt_id' x).fun_neg.div_const (2*ν*t))).deriv]
    field_simp
    ring
  · have hx : ∀ s, deriv (fun u : ℝ => hopfCole ν u t) s = s / t := by
      intro s
      have hk := (kpos ν s t hν ht).ne'
      have := ((kx ν t hν ht s).log hk).const_mul (-2*ν)
      unfold hopfCole
      rw [this.deriv]
      field_simp
    have h1 : deriv (fun τ : ℝ => hopfCole ν x τ) t = -2*ν*(x^2/(4*ν*t^2) - 1/(2*t)) := by
      have hk := (kpos ν x t hν ht).ne'
      have := ((kt ν x t hν ht).log hk).const_mul (-2*ν)
      unfold hopfCole
      rw [this.deriv, mul_div_cancel_left₀ _ hk]
    simp only [hx, h1]
    rw [((hasDerivAt_id' x).div_const t).deriv]
    field_simp
    ring

lemma p4 (n : ℕ) (r0 t : ℝ) (hn : 2 ≤ n) (hr : 0 < r0) : let g : ℝ → ℝ := fun τ => r0 ^ 2 - 2 * ((n : ℝ) - 1) * τ; let T : ℝ := r0 ^ 2 / (2 * ((n : ℝ) - 1)); 0 < T ∧ HasDerivAt g (-2 * ((n : ℝ) - 1)) t ∧ (t < T → 0 < g t) ∧ g T = 0 := by
  intro g T
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < 2 * ((n:ℝ) - 1) := by linarith
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · refine (((hasDerivAt_id' t).const_mul (2 * ((n:ℝ) - 1))).const_sub (r0^2)).congr_deriv ?_
    ring
  · intro h
    have := (lt_div_iff₀ hm).1 h
    show 0 < r0 ^ 2 - 2 * ((n : ℝ) - 1) * t
    linarith
  · show r0 ^ 2 - 2 * ((n : ℝ) - 1) * (r0 ^ 2 / (2 * ((n : ℝ) - 1))) = 0
    rw [mul_div_cancel₀ _ hm.ne', sub_self]

lemma p5 (A B ν t : ℝ) (k : ℕ) : (HasDerivAt (fun τ : ℝ => (( -A * Real.sin τ + B * Real.cos τ) ^ 2 + (A * Real.cos τ + B * Real.sin τ) ^ 2) / 2) 0 t) ∧ (0 < ν → 1 ≤ k → deriv (fun τ : ℝ => ∫ x in (0 : ℝ)..Real.pi, (Real.exp (-ν * (k : ℝ) ^ 2 * τ) * Real.sin ((k : ℝ) * x)) ^ 2) t < 0) := by
  constructor
  · have e : (fun τ : ℝ => (( -A * Real.sin τ + B * Real.cos τ) ^ 2 + (A * Real.cos τ + B * Real.sin τ) ^ 2) / 2) = fun _ => (A^2+B^2)/2 := by
      funext τ
      linear_combination (A^2+B^2)/2 * Real.sin_sq_add_cos_sq τ
    rw [e]
    exact hasDerivAt_const _ _
  · intro hν hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk
    have hI : ∫ x in (0 : ℝ)..Real.pi, (Real.sin ((k : ℝ) * x)) ^ 2 = Real.pi / 2 := by
      rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hk0.ne', integral_sin_sq, Real.sin_nat_mul_pi]
      simp
      field_simp
    have e : (fun τ : ℝ => ∫ x in (0 : ℝ)..Real.pi, (Real.exp (-ν * (k : ℝ) ^ 2 * τ) * Real.sin ((k : ℝ) * x)) ^ 2) = fun τ => Real.exp (-ν * (k : ℝ) ^ 2 * τ) ^ 2 * (Real.pi / 2) := by
      funext τ
      simp only [mul_pow]
      rw [intervalIntegral.integral_const_mul, hI]
    rw [e, ((((hasDerivAt_id' t).const_mul (-ν * (k : ℝ) ^ 2)).exp.fun_pow 2).mul_const (Real.pi/2)).deriv]
    have hE := Real.exp_pos (-ν * (k : ℝ) ^ 2 * t)
    generalize Real.exp (-ν * (k : ℝ) ^ 2 * t) = E at *
    have hp := Real.pi_pos
    have : 0 < E^2 * ν * k^2 * Real.pi := by positivity
    norm_num
    nlinarith

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_510778.main :=  by
  exact ⟨OMA_H_O.p1, OMA_H_O.p2, OMA_H_O.p3, OMA_H_O.p4, OMA_H_O.p5⟩
