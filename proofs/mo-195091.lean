import OMAStatements.S_mo_195091
import Mathlib

namespace OMA_H_S
open OMA.S_mo_195091 Filter MeasureTheory

lemma mass (t : ℝ) (ht : 0 < t) : ∫ y : ℝ, heatK1 t y = 1 := by
  unfold heatK1
  rw [integral_const_mul]
  have : (fun y : ℝ => Real.exp (-y ^ 2 / (4 * t))) = fun y => Real.exp (-(1/(4*t)) * y^2) := by
    funext y; congr 1; ring
  rw [this, integral_gaussian, show Real.pi / (1/(4*t)) = 4 * Real.pi * t by field_simp,
    Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
  norm_num

lemma CK (s t x : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ∫ y : ℝ, heatK1 s (x - y) * heatK1 t y = heatK1 (s + t) x := by
  have hst : 0 < s + t := by linarith
  have key : (fun y => heatK1 s (x - y) * heatK1 t y) = fun y =>
      (heatK1 (s+t) x * (((4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))) / (4 * Real.pi * (s+t)) ^ (-(1 / 2 : ℝ))))
      * Real.exp (-((s+t)/(4*s*t)) * (y - t*x/(s+t))^2) := by
    funext y
    unfold heatK1
    have h0 : (4 * Real.pi * (s+t)) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have he : Real.exp (-(x-y) ^ 2 / (4 * s)) * Real.exp (-y ^ 2 / (4 * t))
        = Real.exp (-x^2/(4*(s+t))) * Real.exp (-((s+t)/(4*s*t)) * (y - t*x/(s+t))^2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
    field_simp [h0]
    field_simp at he
    linear_combination he
  rw [key, integral_const_mul,
    integral_sub_right_eq_self (fun y => Real.exp (-((s+t)/(4*s*t)) * y^2)) (t*x/(s+t)),
    integral_gaussian]
  have e1 : ∀ a : ℝ, 0 < a → a ^ (-(1 / 2 : ℝ)) = (Real.sqrt a)⁻¹ := fun a ha => by
    rw [Real.rpow_neg ha.le, Real.sqrt_eq_rpow]
  have e2 : Real.sqrt (Real.pi / ((s+t)/(4*s*t))) =
      Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * t) / Real.sqrt (4 * Real.pi * (s+t)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1; field_simp
  rw [e1 (4 * Real.pi * s) (by positivity), e1 (4 * Real.pi * t) (by positivity),
    e1 (4 * Real.pi * (s+t)) (by positivity), e2]
  have a : Real.sqrt (4 * Real.pi * s) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have b : Real.sqrt (4 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have c : Real.sqrt (4 * Real.pi * (s+t)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

lemma ns_upd (n : ℕ) (x : Fin n → ℝ) (j : Fin n) (s : ℝ) :
    normSq n (Function.update x j s) = normSq n x - x j ^ 2 + s ^ 2 := by
  unfold normSq
  have : (fun i => Function.update x j s i ^ 2) = Function.update (fun i => x i ^ 2) j (s^2) := by
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [this, Finset.sum_update_of_mem (Finset.mem_univ j),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j) (fun i => x i ^ 2)]
  ring

lemma sp (n : ℕ) (t : ℝ) (x : Fin n → ℝ) (j : Fin n) :
    pDeriv n j (pDeriv n j (heatK n t)) x = heatK n t x * ((x j)^2/(4*t^2) - 1/(2*t)) := by
  set C := (4 * Real.pi * t) ^ (-((n : ℝ) / 2))
  set A := normSq n x - x j ^ 2 with hA
  have g : ∀ s : ℝ, HasDerivAt (fun s => C * Real.exp (-(A + s^2) / (4*t)))
      (C * (Real.exp (-(A + s^2) / (4*t)) * (-(2*s) / (4*t)))) s := fun s => by
    have := ((((hasDerivAt_pow 2 s).const_add A).neg.div_const (4*t)).exp).const_mul C
    simpa using this
  have h1 : ∀ y : Fin n → ℝ, y = Function.update x j (y j) →
      pDeriv n j (heatK n t) y = C * (Real.exp (-(A + (y j)^2) / (4*t)) * (-(2*(y j)) / (4*t))) := by
    intro y hy
    unfold pDeriv
    have : (fun s => heatK n t (Function.update y j s)) = fun s => C * Real.exp (-(A + s^2) / (4*t)) := by
      funext s
      rw [hy, Function.update_idem]
      unfold heatK
      rw [ns_upd]
    rw [this]
    exact (g (y j)).deriv
  have h2 : (fun s => pDeriv n j (heatK n t) (Function.update x j s))
      = fun s => C * (Real.exp (-(A + s^2) / (4*t)) * (-(2*s) / (4*t))) := by
    funext s
    have := h1 (Function.update x j s) (by simp)
    simpa using this
  have h3 := (((g (x j)).mul (((hasDerivAt_id (x j)).const_mul 2).neg.div_const (4*t)))).deriv
  unfold pDeriv at h2 ⊢
  rw [h2]
  have h4 : (fun s => C * (Real.exp (-(A + s^2) / (4*t)) * (-(2*s) / (4*t))))
      = (fun s => C * Real.exp (-(A + s^2) / (4*t))) * fun s => -(2 * id s) / (4*t) := by
    funext s; simp [mul_assoc]
  rw [h4]
  simp only [Pi.neg_apply] at h3
  refine h3.trans ?_
  have : heatK n t x = C * Real.exp (-(A + (x j)^2) / (4*t)) := by
    unfold heatK; rw [hA]; congr 3; ring
  rw [this]
  simp only [id]
  ring

lemma heq (n : ℕ) (t : ℝ) (x : Fin n → ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => heatK n s x) (lap n (heatK n t) x) t := by
  have hb : 0 < 4 * Real.pi * t := by positivity
  have a := ((hasDerivAt_id t).const_mul (4 * Real.pi)).rpow_const (p := -((n : ℝ) / 2)) (Or.inl hb.ne')
  have b := ((hasDerivAt_const t (-normSq n x)).div ((hasDerivAt_id t).const_mul 4) (by simp; exact ht.ne')).exp
  have := a.mul b
  refine this.congr_deriv ?_
  unfold lap
  simp only [sp]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, id, Pi.div_apply]
  rw [show (∑ i, x i ^ 2) = normSq n x from rfl, Real.rpow_sub_one hb.ne']
  unfold heatK
  field_simp
  ring

end OMA_H_S

open OMA_H_S OMA.S_mo_195091 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_195091.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n t lam x ht hl
    have hC : 0 < (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) := Real.rpow_pos_of_pos (by positivity) _
    have hns : 0 ≤ normSq n x := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨mul_pos hC (Real.exp_pos _), ?_, ?_, ?_, (heq n t x ht).deriv, ?_⟩
    · unfold heatK
      refine mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.2 ?_)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    · simp [heatK, normSq]
    · have h1 : normSq n (lam • x) = lam^2 * normSq n x := by
        unfold normSq
        rw [Finset.mul_sum]
        simp [mul_pow]
      have h2 : (lam^2) ^ (-((n : ℝ) / 2)) = lam ^ (-(n : ℝ)) := by
        rw [← Real.rpow_natCast lam 2, ← Real.rpow_mul hl.le]
        congr 1; push_cast; ring
      unfold heatK
      rw [h1, show 4 * Real.pi * (lam^2 * t) = lam^2 * (4 * Real.pi * t) by ring,
        Real.mul_rpow (sq_nonneg _) (by positivity), h2,
        show -(lam ^ 2 * normSq n x) / (4 * (lam ^ 2 * t)) = -normSq n x / (4 * t) by field_simp]
      ring
    · intro hn
      have hn' : (0:ℝ) < (n:ℝ)/2 := by
        have : (1:ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have a : Tendsto (fun s : ℝ => (4 * Real.pi * s) ^ (-((n : ℝ) / 2))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hn').comp (tendsto_id.const_mul_atTop (by positivity))
      have b : Tendsto (fun s : ℝ => Real.exp (-normSq n x / (4 * s))) atTop (nhds (Real.exp 0)) :=
        (Real.continuous_exp.tendsto _).comp
          (Tendsto.div_atTop tendsto_const_nhds (tendsto_id.const_mul_atTop (by norm_num)))
      have := a.mul b
      rwa [zero_mul] at this
  · intro s t x hs ht
    exact ⟨mass t ht, CK s t x hs ht⟩
  · intro n c V t x ht u
    have e : deriv (fun s => u s x) t - lap n (u t) x + c * u t x = 0 := by
      have d : HasDerivAt (fun s => u s x)
          (Real.exp (-c * t) * (-c) * heatK n t x + Real.exp (-c * t) * lap n (heatK n t) x) t := by
        have a : HasDerivAt (fun s => Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
          simpa using ((hasDerivAt_id t).const_mul (-c)).exp
        exact a.mul (heq n t x ht)
      have l : lap n (u t) x = Real.exp (-c * t) * lap n (heatK n t) x := by
        unfold lap
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold pDeriv
        simp only [u, deriv_const_mul_field']
      rw [d.deriv, l]
      simp only [u]
      ring
    refine ⟨e, fun h => ?_⟩
    have p : 0 ≤ u t x := by
      have : 0 ≤ heatK n t x := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
      exact mul_nonneg (Real.exp_pos _).le this
    nlinarith [mul_le_mul_of_nonneg_right h p]
