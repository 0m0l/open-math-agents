import OMAStatements.S_mo_289972
import Mathlib

open OMA.S_mo_289972

theorem OMA.solution : type_of% @OMA.S_mo_289972.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Self-adjointness, block-diagonal L², harmonic kernel
    intro p q d s hs hsd u v
    have hdt_s : d.transpose * s = 0 := by
      have := congr_arg Matrix.transpose hsd
      rwa [Matrix.transpose_mul, hs, Matrix.transpose_zero] at this
    have hsym : prodDot p q u (cylL p q d s v) = prodDot p q (cylL p q d s u) v := by
      unfold prodDot cylL; dsimp only
      have h1 : dotProduct u.1 (d.transpose.mulVec v.2) = dotProduct (d.mulVec u.1) v.2 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      have h2 : dotProduct u.2 (d.mulVec v.1) = dotProduct (d.transpose.mulVec u.2) v.1 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have h3 : dotProduct u.2 (s.mulVec v.2) = dotProduct (s.mulVec u.2) v.2 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs]
      rw [dotProduct_add, add_dotProduct, h1, h2, h3]; ring
    have hsq : cylL p q d s (cylL p q d s u) =
        (d.transpose.mulVec (d.mulVec u.1), d.mulVec (d.transpose.mulVec u.2) + s.mulVec (s.mulVec u.2)) := by
      unfold cylL; dsimp only
      ext i
      · simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hdt_s, Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, add_zero]
      · simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hsd, Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, zero_add]
    have hker : cylL p q d s u = 0 ↔
        d.mulVec u.1 = 0 ∧ d.transpose.mulVec u.2 = 0 ∧ s.mulVec u.2 = 0 := by
      constructor
      · intro h0
        have h1 : d.transpose.mulVec u.2 = 0 := congr_arg Prod.fst h0
        have h2 : d.mulVec u.1 + s.mulVec u.2 = 0 := congr_arg Prod.snd h0
        have horth : dotProduct (d.mulVec u.1) (s.mulVec u.2) = 0 := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, Matrix.mulVec_mulVec,
            hsd, Matrix.zero_mulVec, zero_dotProduct]
        have hsum0 : dotProduct (d.mulVec u.1) (d.mulVec u.1) +
            dotProduct (s.mulVec u.2) (s.mulVec u.2) = 0 := by
          have := congr_arg (fun w => dotProduct w w) h2
          simp only [dotProduct_zero, add_dotProduct, dotProduct_add] at this
          rw [dotProduct_comm (s.mulVec u.2) (d.mulVec u.1), horth] at this
          linarith
        have hnn1 : 0 ≤ dotProduct (d.mulVec u.1) (d.mulVec u.1) :=
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        have hnn2 : 0 ≤ dotProduct (s.mulVec u.2) (s.mulVec u.2) :=
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        have hdot0 : ∀ w : Fin q → ℝ, dotProduct w w = 0 → w = 0 := fun w hw => by
          funext i
          have hle : w i * w i ≤ dotProduct w w := Finset.single_le_sum (f := fun j : Fin q => w j * w j)
            (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
          exact mul_self_eq_zero.mp (le_antisymm (by linarith) (mul_self_nonneg _))
        exact ⟨hdot0 _ (by linarith), h1, hdot0 _ (by linarith)⟩
      · rintro ⟨h1, h2, h3⟩; unfold cylL; simp [h1, h2, h3]
    exact ⟨hsym, hsq, hker⟩
  · -- (2) Exponential weight conjugation
    intro a lam t u hu
    have he : HasDerivAt (fun τ : ℝ => Real.exp (a * τ)) (a * Real.exp (a * t)) t := by
      have hin : HasDerivAt (fun τ : ℝ => a * τ) a t := by
        simpa using (hasDerivAt_id' t).const_mul a
      have h := hin.exp
      have hv : Real.exp (a * t) * a = a * Real.exp (a * t) := by ring
      rwa [hv] at h
    rw [(he.fun_mul hu.hasDerivAt).deriv]; ring
  · -- (3) Weighted L² integral for a < λ
    intro a lam R halt hR
    have hpt : ∀ t : ℝ, (Real.exp (a * t) * Real.exp (-lam * t)) ^ 2 =
        Real.exp (2 * (a - lam) * t) := fun t => by
      rw [← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
    have hint : ∀ S : ℝ, (∫ t in (0 : ℝ)..S, (Real.exp (a * t) * Real.exp (-lam * t)) ^ 2) =
        (1 - Real.exp (2 * (a - lam) * S)) / (2 * (lam - a)) := fun S => by
      simp_rw [hpt]
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) S,
          HasDerivAt (fun τ : ℝ => Real.exp (2 * (a - lam) * τ) / (2 * (a - lam)))
            (Real.exp (2 * (a - lam) * t)) t := fun t _ => by
        have hin : HasDerivAt (fun τ : ℝ => 2 * (a - lam) * τ) (2 * (a - lam)) t := by
          simpa using (hasDerivAt_id' t).const_mul (2 * (a - lam))
        have h := hin.exp.div_const (2 * (a - lam))
        have hne : 2 * (a - lam) ≠ 0 := by linarith
        have hv : Real.exp (2 * (a - lam) * t) * (2 * (a - lam)) / (2 * (a - lam)) =
            Real.exp (2 * (a - lam) * t) := mul_div_cancel_right₀ _ hne
        rwa [hv] at h
      have hc : ContinuousOn (fun t : ℝ => Real.exp (2 * (a - lam) * t)) (Set.uIcc (0 : ℝ) S) :=
        by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
      simp only [mul_zero, Real.exp_zero]
      field_simp [show a - lam ≠ 0 by linarith, show lam - a ≠ 0 by linarith]; ring
    refine ⟨hint R, ?_⟩
    simp_rw [hint]
    have hlin : Filter.Tendsto (fun S : ℝ => 2 * (a - lam) * S) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    have hexp0 : Filter.Tendsto (fun S : ℝ => Real.exp (2 * (a - lam) * S)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa using (hexp0.const_sub 1).div_const (2 * (lam - a))
  · -- (4) Divergence for λ ≤ a
    intro a lam hle
    have hge1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ (Real.exp (a * t) * Real.exp (-lam * t)) ^ 2 := fun t ht => by
      rw [← Real.exp_add, sq, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hmono : ∀ S : ℝ, 0 ≤ S → S ≤ ∫ t in (0 : ℝ)..S, (Real.exp (a * t) * Real.exp (-lam * t)) ^ 2 :=
      fun S hS => by
        have hc : ContinuousOn (fun t : ℝ => (Real.exp (a * t) * Real.exp (-lam * t)) ^ 2)
            (Set.uIcc (0 : ℝ) S) := by fun_prop
        calc S = ∫ _ in (0 : ℝ)..S, (1 : ℝ) := by simp
          _ ≤ ∫ t in (0 : ℝ)..S, (Real.exp (a * t) * Real.exp (-lam * t)) ^ 2 :=
              intervalIntegral.integral_mono_on hS continuousOn_const.intervalIntegrable
                hc.intervalIntegrable fun t ht => hge1 t ht.1
    exact Filter.tendsto_atTop_mono' Filter.atTop
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono hmono) Filter.tendsto_id
