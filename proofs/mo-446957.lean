import OMAStatements.S_mo_446957
import Mathlib

open OMA.S_mo_446957

private lemma sympR_skew (n : ℕ) (u v : Fin (2 * n) → ℝ) :
    sympR n u v = -sympR n v u := by
  unfold sympR; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem OMA.solution : type_of% @OMA.S_mo_446957.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Pointwise first variations
    intro n v v' δv δv' η dF dH
    unfold liouv
    have hsk := sympR_skew n δv v'
    exact ⟨by linarith, by linarith⟩
  · -- (2) Multiplier derivative ∂_η A_F = -∫ F(v)
    intro n F v η
    have h1 : HasDerivAt (fun s : ℝ => rabAct n F v (η + s)) (-(∫ t in (0 : ℝ)..1, F (v t))) 0 := by
      unfold rabAct
      have h := (((hasDerivAt_id' (0 : ℝ)).const_add η).mul_const (∫ t in (0 : ℝ)..1, F (v t))).fun_neg.const_add
        (-(∫ t in (0 : ℝ)..1, liouv n (v t) (fun k => deriv (fun s => v s k) t)))
      have hfn : (fun s : ℝ => -(∫ t in (0 : ℝ)..1, liouv n (v t) (fun k => deriv (fun s => v s k) t)) +
          -((η + s) * ∫ t in (0 : ℝ)..1, F (v t))) =
          fun s : ℝ => -(∫ t in (0 : ℝ)..1, liouv n (v t) (fun k => deriv (fun s => v s k) t)) -
            (η + s) * ∫ t in (0 : ℝ)..1, F (v t) := funext fun s => by ring
      rw [hfn] at h
      simpa using h
    refine ⟨h1, fun H => ?_⟩
    unfold rabActH
    simpa using h1.sub_const (∫ t in (0 : ℝ)..1, H t (v t))
  · -- (3) Periodic loop IBP for Liouville variation
    intro n v δv hdiff hcΦ hcω hperv hperδ
    let Φ : ℝ → ℝ := fun t => liouv n (v t) (δv t)
    have hΦ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt Φ (liouv n (fun k => deriv (fun s => v s k) t) (δv t) +
          liouv n (v t) (fun k => deriv (fun s => δv s k) t)) t := fun t ht => by
      unfold Φ liouv
      have hs : HasDerivAt (fun s => ∑ i : Fin n,
          (v s ⟨2 * i.val, by omega⟩ * δv s ⟨2 * i.val + 1, by omega⟩ -
           v s ⟨2 * i.val + 1, by omega⟩ * δv s ⟨2 * i.val, by omega⟩))
          (∑ i : Fin n,
            ((deriv (fun s => v s ⟨2 * i.val, by omega⟩) t * δv t ⟨2 * i.val + 1, by omega⟩ +
              v t ⟨2 * i.val, by omega⟩ * deriv (fun s => δv s ⟨2 * i.val + 1, by omega⟩) t) -
             (deriv (fun s => v s ⟨2 * i.val + 1, by omega⟩) t * δv t ⟨2 * i.val, by omega⟩ +
              v t ⟨2 * i.val + 1, by omega⟩ * deriv (fun s => δv s ⟨2 * i.val, by omega⟩) t))) t :=
        HasDerivAt.fun_sum fun i _ =>
          ((hdiff t ht ⟨2 * i.val, by omega⟩).1.hasDerivAt.fun_mul
            (hdiff t ht ⟨2 * i.val + 1, by omega⟩).2.hasDerivAt).fun_sub
          ((hdiff t ht ⟨2 * i.val + 1, by omega⟩).1.hasDerivAt.fun_mul
            (hdiff t ht ⟨2 * i.val, by omega⟩).2.hasDerivAt)
      have hmul := hs.const_mul (1 / 2 : ℝ)
      have hval : (1 / 2 : ℝ) * (∑ i : Fin n,
          ((deriv (fun s => v s ⟨2 * i.val, by omega⟩) t * δv t ⟨2 * i.val + 1, by omega⟩ +
            v t ⟨2 * i.val, by omega⟩ * deriv (fun s => δv s ⟨2 * i.val + 1, by omega⟩) t) -
           (deriv (fun s => v s ⟨2 * i.val + 1, by omega⟩) t * δv t ⟨2 * i.val, by omega⟩ +
            v t ⟨2 * i.val + 1, by omega⟩ * deriv (fun s => δv s ⟨2 * i.val, by omega⟩) t))) =
          (1 / 2 : ℝ) * sympR n (fun k => deriv (fun s => v s k) t) (δv t) +
          (1 / 2 : ℝ) * sympR n (v t) (fun k => deriv (fun s => δv s k) t) := by
        unfold sympR; rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      rwa [hval] at hmul
    have hftc : (∫ t in (0 : ℝ)..1,
        (liouv n (fun k => deriv (fun s => v s k) t) (δv t) +
         liouv n (v t) (fun k => deriv (fun s => δv s k) t))) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv hcΦ.intervalIntegrable]
      dsimp only [Φ]; rw [hperv, hperδ, sub_self]
    have hpt : (fun t : ℝ => -(liouv n (δv t) (fun k => deriv (fun s => v s k) t)) -
          liouv n (v t) (fun k => deriv (fun s => δv s k) t)) =
        fun t : ℝ => sympR n (fun k => deriv (fun s => v s k) t) (δv t) -
          (liouv n (fun k => deriv (fun s => v s k) t) (δv t) +
           liouv n (v t) (fun k => deriv (fun s => δv s k) t)) := funext fun t => by
      unfold liouv
      have hsk := sympR_skew n (δv t) (fun k => deriv (fun s => v s k) t)
      linarith
    rw [hpt, intervalIntegral.integral_sub hcω.intervalIntegrable hcΦ.intervalIntegrable,
      hftc, sub_zero]
  · -- (4) Concrete Reeb orbit on S¹ ⊂ ℝ²
    intro k
    dsimp only
    set η : ℝ := 2 * Real.pi * (k : ℝ)
    have hper : reebLoop k 1 = reebLoop k 0 := by
      funext j; fin_cases j
      · simp only [reebLoop, mul_one, mul_zero, Real.cos_zero]
        rw [show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring]
        exact Real.cos_int_mul_two_pi k
      · simp only [reebLoop, mul_one, mul_zero, Real.sin_zero, neg_zero]
        have hs : Real.sin (2 * Real.pi * (k : ℝ)) = 0 :=
          Real.sin_eq_zero_iff.mpr ⟨2 * k, by push_cast; ring⟩
        rw [hs, neg_zero]; rfl
    have hcirc : ∀ t : ℝ, circleDef (reebLoop k t) = 0 := fun t => by
      unfold circleDef reebLoop
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
      linarith [Real.sin_sq_add_cos_sq (η * t)]
    have hdv0 : ∀ t : ℝ, deriv (fun s => reebLoop k s 0) t = -η * Real.sin (η * t) := fun t => by
      have hin : HasDerivAt (fun s : ℝ => η * s) η t := by
        simpa using (hasDerivAt_id' t).const_mul η
      have h := hin.cos
      have hfn : (fun s => reebLoop k s 0) = fun s => Real.cos (η * s) := rfl
      rw [hfn, h.deriv]; ring
    have hdv1 : ∀ t : ℝ, deriv (fun s => reebLoop k s 1) t = -η * Real.cos (η * t) := fun t => by
      have hin : HasDerivAt (fun s : ℝ => η * s) η t := by
        simpa using (hasDerivAt_id' t).const_mul η
      have h := hin.sin.fun_neg
      have hfn : (fun s => reebLoop k s 1) = fun s => -Real.sin (η * s) := rfl
      rw [hfn, h.deriv]; ring
    have hreeb : ∀ (t : ℝ) (w : Fin 2 → ℝ),
        sympR 1 (fun j => deriv (fun s => reebLoop k s j) t) w =
          η * (reebLoop k t 0 * w 0 + reebLoop k t 1 * w 1) := fun t w => by
      unfold sympR
      rw [Fin.sum_univ_one]
      have h0 : (⟨2 * (0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := rfl
      have h1 : (⟨2 * (0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
      rw [h0, h1]; dsimp only; rw [hdv0 t, hdv1 t]
      unfold reebLoop; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hact : rabAct 1 circleDef (reebLoop k) η = Real.pi * (k : ℝ) := by
      unfold rabAct
      have hF0 : (∫ t in (0 : ℝ)..1, circleDef (reebLoop k t)) = 0 := by
        simp_rw [hcirc]; simp
      have hL : ∀ t : ℝ, liouv 1 (reebLoop k t) (fun j => deriv (fun s => reebLoop k s j) t) = -η / 2 :=
        fun t => by
          unfold liouv sympR; rw [Fin.sum_univ_one]
          have h0 : (⟨2 * (0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := rfl
          have h1 : (⟨2 * (0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
          rw [h0, h1]; dsimp only; rw [hdv0 t, hdv1 t]
          unfold reebLoop; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -(η / 2) * Real.sin_sq_add_cos_sq (η * t)
      simp_rw [hL, hF0]; simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, sub_zero]
      dsimp only [η]; ring
    exact ⟨hper, hcirc, hreeb, hact⟩
