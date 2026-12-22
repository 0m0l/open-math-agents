import OMAStatements.S_mo_131288

namespace OMA.S_mo_131288
open Polynomial
noncomputable section

private theorem cheb {d : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ d) {D : ℝ} (hD : 0 < D)
    (hb : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ D) :
    |P.eval 2| ≤ |(Chebyshev.T ℝ d).eval 2| * D := by
  have upper (Q : ℝ[X]) (hq : Q.natDegree ≤ d)
      (h : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Q.eval t| ≤ D) :
      Q.eval 2 ≤ |(Chebyshev.T ℝ d).eval 2| * D := by
    let R := C D⁻¹ * Q
    have hr : R.degree ≤ d := degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans hq)
    have hR (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : |R.eval t| ≤ 1 := by
      simp only [R,eval_mul,eval_C,abs_mul,abs_of_pos (inv_pos.mpr hD)]
      calc
        D⁻¹ * |Q.eval t| ≤ D⁻¹ * D := mul_le_mul_of_nonneg_left (h t ht) (by positivity)
        _ = 1 := inv_mul_cancel₀ hD.ne'
    have hm := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0)
      (x := (2:ℝ)) (by norm_num) hr hR
    simp only [Function.iterate_zero, id_eq,R,eval_mul,eval_C] at hm
    apply (div_le_iff₀ hD).mp
    simpa [div_eq_inv_mul] using hm.trans (le_abs_self _)
  apply abs_le.mpr
  constructor
  · have h := upper (-P) (by simpa using hdeg) (by simpa using hb)
    simpa only [eval_neg,neg_le] using h
  · exact upper _ hdeg hb

private theorem quad {P : ℝ[X]} (hd : P.natDegree ≤ 2) (hz : P.eval 0 = 0)
    {D : ℝ} (hb : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ D) : |P.eval 2| ≤ 4*D := by
  have h (t : ℝ) := P.eval_eq_sum_range' (n := 3) (by omega) t
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one] at h
  have hid : P.eval 2 = 3*P.eval 1 + P.eval (-1) := by
    rw [h 2,h 1,h (-1)]
    rw [h 0] at hz
    norm_num at hz ⊢
    linarith
  rw [hid]
  calc
    |3*P.eval 1 + P.eval (-1)| ≤ |3*P.eval 1| + |P.eval (-1)| := abs_add_le .. 
    _ ≤ 4*D := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
      linarith [hb 1 (by constructor <;> norm_num),hb (-1) (by constructor <;> norm_num)]

end
end OMA.S_mo_131288

namespace OMA.S_mo_131288
open Polynomial
noncomputable section

private theorem compare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {f : E → ℝ} {d : ℕ} (hf : lineDegree Ω f d)
    {x : E} {r : ℝ} (hr : 0 < r) (hΩ : Metric.ball x (2*r) ⊆ Ω)
    (hD : 0 < osc f x r) {L : ℝ} (hL : 0 ≤ L)
    (test : ∀ P : ℝ[X], P.natDegree ≤ d → P.eval 0 = 0 →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ osc f x r) → |P.eval 2| ≤ L * osc f x r) :
    osc f x (2*r) ≤ L * osc f x r := by
  have hbd : Bornology.IsBounded (f '' Metric.ball x r) := by
    by_contra hu
    exact hD.ne' (Metric.diam_eq_zero_of_unbounded hu)
  have hx : x ∈ Ω := hΩ (Metric.mem_ball_self (by linarith))
  let v (y : E) := (2 : ℝ)⁻¹ • (y-x)
  have hit (y : E) : x + (2 : ℝ) • v y = y := by simp [v,smul_smul]
  have inside (y : E) (hy : y ∈ Metric.ball x (2*r)) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      x+t • v y ∈ Metric.ball x r := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    have hv : ‖v y‖ < r := by
      rw [Metric.mem_ball,dist_eq_norm] at hy
      simp only [v,norm_smul,norm_inv,Real.norm_ofNat]
      linarith
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ht)).trans_lt hv
  apply Metric.diam_le_of_forall_dist_le (mul_nonneg hL hD.le)
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  obtain ⟨P,hP,eP⟩ := hf x hx (v y)
  obtain ⟨Q,hQ,eQ⟩ := hf x hx (v z)
  have sub : Metric.ball x r ⊆ Ω := (Metric.ball_subset_ball (by linarith : r ≤ 2*r)).trans hΩ
  have H := test (P-Q) ((natDegree_sub_le ..).trans (max_le hP hQ))
    (by simp [eP 0 (by simpa using hx),eQ 0 (by simpa using hx)])
    (by
      intro t ht
      have iy := inside y hy t ht
      have iz := inside z hz t ht
      rw [eval_sub,eP t (sub iy),eQ t (sub iz),← Real.dist_eq]
      exact Metric.dist_le_diam_of_mem hbd ⟨_,iy,rfl⟩ ⟨_,iz,rfl⟩)
  rw [eval_sub,eP 2 (by simpa only [hit] using hΩ hy),eQ 2 (by simpa only [hit] using hΩ hz),hit,hit] at H
  exact H

end
end OMA.S_mo_131288

namespace OMA.S_mo_131288
noncomputable section

private theorem squareOsc (r : ℝ) (hr : 0 < r) : osc (fun t : ℝ => t^2) 0 r = r^2 := by
  have h : (fun t : ℝ => t^2) '' Metric.ball 0 r = Set.Ico 0 (r^2) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [Real.ball_eq_Ioo] at hz
      obtain ⟨h₁,h₂⟩ := hz
      refine ⟨sq_nonneg _,?_⟩
      nlinarith [mul_pos (show 0 < r+z by linarith) (show 0 < r-z by linarith)]
    · rintro ⟨hy,hy'⟩
      refine ⟨Real.sqrt y,?_,Real.sq_sqrt hy⟩
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [Real.sqrt_nonneg y],by nlinarith [Real.sqrt_nonneg y,Real.sq_sqrt hy]⟩
  rw [osc,h,Real.diam_Ico (sq_nonneg _),sub_zero]

private theorem rampOsc {x r : ℝ} (hl : x-r < 0) (hu : 0 < x+r) :
    osc (fun t : ℝ => max t 0) x r = x+r := by
  have h : (fun t : ℝ => max t 0) '' Metric.ball x r = Set.Ico 0 (x+r) := by
    rw [Real.ball_eq_Ioo]
    ext y
    constructor
    · rintro ⟨z,⟨_,hz⟩,rfl⟩
      exact ⟨le_max_right ..,max_lt hz hu⟩
    · rintro ⟨hy,hy'⟩
      exact ⟨y,⟨hl.trans_le hy,hy'⟩,max_eq_left hy⟩
  rw [osc,h,Real.diam_Ico hu.le,sub_zero]

private theorem bad :
    ¬ ∃ M : ℝ, ∀ x r : ℝ, 0 < r → Metric.ball x (2*r) ⊆ Set.Ioo (-4) 4 →
      0 < osc (fun t : ℝ => max t 0) x r →
        osc (fun t : ℝ => max t 0) x (2*r) ≤ M * osc (fun t : ℝ => max t 0) x r := by
  rintro ⟨M,hM⟩
  let b := (|M|+2)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have he : (|M|+2)*b = 1 := mul_inv_cancel₀ (by positivity)
  have hsmall : b ≤ 1 := by nlinarith [mul_nonneg (abs_nonneg M) hb.le]
  have h1 : osc (fun t : ℝ => max t 0) (-1+b) 1 = b := by
    rw [rampOsc (by linarith) (by linarith)]; ring
  have h2 : osc (fun t : ℝ => max t 0) (-1+b) (2*1) = 1+b := by
    rw [rampOsc (by linarith) (by linarith)]; ring
  have hc := hM (-1+b) 1 (by norm_num) (by
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_subset_Ioo (by linarith) (by linarith)) (by rwa [h1])
  rw [h1,h2] at hc
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) hb.le]

end
end OMA.S_mo_131288

open OMA.S_mo_131288 in
theorem OMA.solution : type_of% @OMA.S_mo_131288.main := by
  refine ⟨?_,⟨by norm_num [squareOsc] ,by simpa using squareOsc 1 (by norm_num)⟩,bad⟩
  intro n d Ω f hf x r hr hΩ hD
  refine ⟨compare hf hr hΩ hD (abs_nonneg _) (fun _ hd _ hb => cheb hd hD hb),?_⟩
  intro h₂
  exact compare hf hr hΩ hD (by norm_num) (fun _ hd hz hb => quad (hd.trans h₂) hz hb)
