import OMAStatements.S_mo_441649
import Mathlib
open Real
open scoped BigOperators
open OMA.S_mo_441649

private theorem bc_inj {l x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : boxCox l x = boxCox l y) : x = y := by
  by_cases hl : l = 0
  · exact strictMonoOn_log.injOn hx hy (by simpa [boxCox, hl] using h)
  · simp only [boxCox, if_neg hl] at h
    have h' : x ^ l = y ^ l := by
      have hh := (div_left_inj' hl).mp h
      linarith
    rw [rpow_def_of_pos hx, rpow_def_of_pos hy] at h'
    exact strictMonoOn_log.injOn hx hy ((mul_left_inj' hl).mp (exp_injective h'))

private theorem bc_deriv (l x : ℝ) (hx : 0 < x) :
    HasDerivAt (boxCox l) (x ^ (l-1)) x := by
  by_cases hl : l = 0
  · have he : boxCox l = log := funext (fun z => by simp [boxCox, hl])
    simpa [he, hl, rpow_neg_one] using (show HasDerivAt (boxCox l) x⁻¹ x by rw [he]; exact hasDerivAt_log hx.ne')
  · have he : boxCox l = fun z => (z^l - 1) / l := funext (fun z => by simp [boxCox, hl])
    rw [he]
    have h := ((hasDerivAt_rpow_const (x := x) (p := l) (Or.inl hx.ne')).sub_const 1).div_const l
    have hd : l * x ^ (l - 1) / l = x ^ (l - 1) := by field_simp [hl]
    rwa [hd] at h

private theorem lk_log {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, 0 < y i)
    {l m v : ℝ} (hv : 0 < v) : 0 < likelihood y l m v ∧
    log (likelihood y l m v) = logLik y l m v - (n : ℝ)/2 * log (2 * π) := by
  have hp : 0 < 2 * π * v := by positivity
  have hf (i : Fin n) : 0 < (exp (-((boxCox l (y i)-m)^2) / (2*v)) /
       √ (2 * π * v)) * (y i) ^ (l - 1) :=
    mul_pos (div_pos (exp_pos _) (sqrt_pos.2 hp)) (rpow_pos_of_pos (hy i) _)
  unfold likelihood
  refine ⟨Finset.prod_pos (fun i _ => hf i), ?_⟩
  rw [log_prod (fun i _ => (hf i).ne')]
  have he (i : Fin n) : log ((exp (-((boxCox l (y i) - m)^2) / (2*v)) /
      √ (2 * π * v)) * (y i) ^ (l - 1)) =
      (l-1) * log (y i) - (log (2 * π) + log v)/2 -
      (boxCox l (y i)-m)^2 / (2*v) := by
    rw [log_mul (by positivity) (rpow_pos_of_pos (hy i) _).ne',
      log_div (by positivity) (sqrt_pos.2 hp).ne', log_exp,
      log_sqrt hp.le, log_mul (by positivity) hv.ne', log_rpow (hy i)]
    ring
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  simp [logLik]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_441649.main := by
  intro n y hy hnc m s p
  obtain ⟨i,j,hij⟩ := hnc
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hs (l : ℝ) : 0 < s l := by
    have hd : ∃ k, boxCox l (y k) ≠ m l := by
      by_contra! h
      exact hij (bc_inj (hy i) (hy j) ((h i).trans (h j).symm))
    obtain ⟨k,hk⟩ := hd
    apply div_pos _ hn
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))
      (Finset.single_le_sum (f := fun a => (boxCox l (y a)-m l)^2) (fun a _ => sq_nonneg _) (Finset.mem_univ k))
  have hr (l : ℝ) : (∑ i, (boxCox l (y i)-m l)^2) = n * s l := by
    dsimp only [s]
    field_simp [hn.ne']
  have hprof (l : ℝ) : logLik y l (m l) (s l) = p l - n/2 := by
    rw [logLik, hr]
    dsimp only [p]
    field_simp [(hs l).ne']
  have hmax (l u v : ℝ) (hv : 0 < v) : logLik y l u v ≤ logLik y l (m l) (s l) := by
    have hm : (∑ i, boxCox l (y i)) = n * m l := by
      dsimp only [m]
      field_simp [hn.ne']
    have hz : (∑ i, (boxCox l (y i)-m l)) = 0 := by
      simp [Finset.sum_sub_distrib, hm]
    have hdecomp : (∑ i, (boxCox l (y i)-u)^2) = n*s l + n*(m l-u)^2 := by
      calc
        _ = ∑ i, ((boxCox l (y i)-m l)^2 + (2*(m l-u))*(boxCox l (y i)-m l) + (m l-u)^2) := by
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hz, hr]
    have hratio := log_le_sub_one_of_pos (div_pos (hs l) hv)
    rw [log_div (hs l).ne' hv.ne'] at hratio
    have hvar := mul_le_mul_of_nonneg_left hratio (show 0 ≤ (n : ℝ)/2 by positivity)
    have hmean : 0 ≤ (n : ℝ)*(m l-u)^2 / (2*v) := by positivity
    rw [hprof, logLik, hdecomp, add_div]
    dsimp only [p]
    have he : (n : ℝ) * s l / (2*v) = (n : ℝ)/2 * (s l/v) := by ring
    rw [he]
    linarith
  have hlk (l u v : ℝ) (hv : 0 < v) := lk_log hy (l := l) (m := u) hv
  have hcomp (a b u w v q : ℝ) (hv : 0 < v) (hq : 0 < q) :
      likelihood y a u v ≤ likelihood y b w q ↔ logLik y a u v ≤ logLik y b w q := by
    rw [← strictMonoOn_log.le_iff_le (hlk a u v hv).1 (hlk b w q hq).1,
      (hlk a u v hv).2, (hlk b w q hq).2, sub_le_sub_iff_right]
  refine ⟨bc_deriv, hlk, fun l => ⟨hs l, hprof l, hmax l⟩, fun l => ⟨?_, ?_⟩⟩
  · intro h t u v hv
    apply (hcomp t l u (m l) v (s l) hv (hs l)).mpr
    apply (hmax t u v hv).trans
    rw [hprof, hprof]
    exact sub_le_sub_right (h t) _
  · intro h t
    have hh := (hcomp t l (m t) (m l) (s t) (s l) (hs t) (hs l)).mp (h t (m t) (s t) (hs t))
    rw [hprof, hprof] at hh
    linarith
