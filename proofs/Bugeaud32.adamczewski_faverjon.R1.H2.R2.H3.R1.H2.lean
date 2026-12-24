import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Topology

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H2

/-- Evaluation at a pair through the successor equivalence. -/
lemma aeval_pair (Q : MvPolynomial (Fin 2) ℚ) (z w : ℝ) :
    MvPolynomial.aeval ![z, w] Q =
      (MvPolynomial.finSuccEquiv ℚ 1 Q).eval₂
        (MvPolynomial.aeval (fun _ : Fin 1 => w)).toRingHom z := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    have h1 : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.C r) =
        Polynomial.C (MvPolynomial.C r) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
        MvPolynomial.algebraMap_eq]
    rw [h1, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval₂_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, Polynomial.eval₂_mul]
    congr 1
    fin_cases i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · have h1 : (⟨1, by decide⟩ : Fin 2) = Fin.succ (0 : Fin 1) := rfl
      rw [h1, MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval₂_C]
      simp

lemma continuousAt_series (a : ℕ → ℕ) (B : ℕ) (hB : ∀ n, a n ≤ B) (x : ℝ)
    (hx : |x| < 1) :
    ContinuousAt (fun z : ℝ => ∑' n : ℕ, (a n : ℝ) * z ^ n) x := by
  set ρ : ℝ := (|x| + 1) / 2 with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hxρ : |x| < ρ := by rw [hρ]; linarith
  have hcon : ContinuousOn (fun z : ℝ => ∑' n : ℕ, (a n : ℝ) * z ^ n) (Set.Icc (-ρ) ρ) := by
    refine continuousOn_tsum (u := fun n => (B : ℝ) * ρ ^ n) (fun n => ?_) ?_ ?_
    · exact (continuous_const.mul (continuous_pow n)).continuousOn
    · exact (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
    · intro n z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      have hz' : |z| ≤ ρ := abs_le.2 ⟨hz.1, hz.2⟩
      exact mul_le_mul (by exact_mod_cast hB n) (pow_le_pow_left₀ (abs_nonneg z) hz' n)
        (pow_nonneg (abs_nonneg z) n) (Nat.cast_nonneg _)
  have hmem : Set.Icc (-ρ) ρ ∈ 𝓝 x := by
    have h := abs_lt.1 hxρ
    exact Icc_mem_nhds (by linarith) (by linarith)
  exact hcon.continuousAt hmem

end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H2

open OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H2 in
theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1.H2 := by
  intro m B c w α hB hα0 hα1 htr R hR
  set F : ℝ → ℝ := fun z => ∑ t : Fin m, (w t : ℝ) * ∑' l : ℕ, (c t l : ℝ) * z ^ l with hFdef
  have hαR0 : (0 : ℝ) < α := by exact_mod_cast hα0
  have hαR1 : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hαabs : |(α : ℝ)| < 1 := by rw [abs_of_pos hαR0]; exact hαR1
  have htr' : ∀ s : MvPolynomial (Fin 1) ℚ,
      MvPolynomial.aeval (fun _ : Fin 1 => F α) s = 0 → s = 0 := by
    have hind := (algebraicIndependent_unique_type_iff (R := ℚ)
      (x := fun _ : Fin 1 => F α)).2 htr
    exact algebraicIndependent_iff.1 hind
  have desc : ∀ N : ℕ, ∀ Q : MvPolynomial (Fin 2) ℚ,
      (MvPolynomial.finSuccEquiv ℚ 1 Q).natDegree = N →
      (∀ z : ℝ, |z| < 1 → MvPolynomial.aeval ![z, F z] Q = 0) → Q = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro Q hN hQ
      by_contra hQ0
      have hp0 : MvPolynomial.finSuccEquiv ℚ 1 Q ≠ 0 := by
        intro h
        apply hQ0
        exact (MvPolynomial.finSuccEquiv ℚ 1).injective (h.trans (map_zero _).symm)
      by_cases hroot : (MvPolynomial.finSuccEquiv ℚ 1 Q).IsRoot (MvPolynomial.C α)
      · set p := MvPolynomial.finSuccEquiv ℚ 1 Q with hpdef
        set p' := p /ₘ (Polynomial.X - Polynomial.C (MvPolynomial.C α)) with hp'def
        have hfac : (Polynomial.X - Polynomial.C (MvPolynomial.C α)) * p' = p :=
          Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot
        have hp'0 : p' ≠ 0 := by
          intro h
          apply hp0
          rw [← hfac, h, mul_zero]
        have hdeg : p'.natDegree < N := by
          have h := congrArg Polynomial.natDegree hfac
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hp'0,
            Polynomial.natDegree_X_sub_C] at h
          omega
        set Q' := (MvPolynomial.finSuccEquiv ℚ 1).symm p' with hQ'def
        have hQ'p : MvPolynomial.finSuccEquiv ℚ 1 Q' = p' := by
          rw [hQ'def, AlgEquiv.apply_symm_apply]
        have hmul : ∀ z : ℝ, MvPolynomial.aeval ![z, F z] Q =
            (z - α) * MvPolynomial.aeval ![z, F z] Q' := by
          intro z
          rw [aeval_pair, aeval_pair, hQ'p, ← hpdef, ← hfac, Polynomial.eval₂_mul]
          congr 1
          simp
        have hG : ContinuousAt (fun z : ℝ => MvPolynomial.aeval ![z, F z] Q') α := by
          have hv : ContinuousAt (fun z : ℝ => ![z, F z]) α := by
            refine continuousAt_pi.2 fun i => ?_
            fin_cases i
            · simpa using continuousAt_id' (α : ℝ)
            · have hFc : ContinuousAt F (α : ℝ) :=
                tendsto_finset_sum (Finset.univ : Finset (Fin m)) fun t _ =>
                  (continuousAt_const.mul
                    (continuousAt_series (c t) B (hB t) α hαabs)).tendsto
              simpa using hFc
          have he : (fun z : ℝ => MvPolynomial.aeval ![z, F z] Q') =
              (fun v : Fin 2 → ℝ => MvPolynomial.eval v
                (MvPolynomial.map (algebraMap ℚ ℝ) Q')) ∘ (fun z : ℝ => ![z, F z]) := by
            funext z
            simp only [Function.comp_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
          rw [he]
          exact (MvPolynomial.continuous_eval _).continuousAt.comp hv
        have hrel' : ∀ z : ℝ, |z| < 1 → MvPolynomial.aeval ![z, F z] Q' = 0 := by
          have hoff : ∀ z : ℝ, |z| < 1 → z ≠ α → MvPolynomial.aeval ![z, F z] Q' = 0 := by
            intro z hz hzα
            have h := hmul z
            rw [hQ z hz] at h
            exact (mul_eq_zero.1 h.symm).resolve_left (sub_ne_zero.2 hzα)
          intro z hz
          by_cases hzα : z = α
          · subst hzα
            have hev : ∀ᶠ y in 𝓝[≠] (α : ℝ),
                (fun z : ℝ => MvPolynomial.aeval ![z, F z] Q') y = 0 := by
              have h1 : ∀ᶠ y : ℝ in 𝓝[≠] (α : ℝ), |y| < 1 :=
                nhdsWithin_le_nhds ((isOpen_lt continuous_abs continuous_const).mem_nhds hz)
              have h2 : ∀ᶠ y : ℝ in 𝓝[≠] (α : ℝ), y ≠ (α : ℝ) := self_mem_nhdsWithin
              filter_upwards [h1, h2] with y hy1 hy2
              exact hoff y hy1 hy2
            have hlim1 : Tendsto (fun z : ℝ => MvPolynomial.aeval ![z, F z] Q')
                (𝓝[≠] (α : ℝ)) (𝓝 (MvPolynomial.aeval ![(α : ℝ), F α] Q')) :=
              hG.tendsto.mono_left nhdsWithin_le_nhds
            have hlim2 : Tendsto (fun z : ℝ => MvPolynomial.aeval ![z, F z] Q')
                (𝓝[≠] (α : ℝ)) (𝓝 0) :=
              tendsto_const_nhds.congr' (hev.mono fun y hy => hy.symm)
            exact tendsto_nhds_unique hlim1 hlim2
          · exact hoff z hz hzα
        have hQ'0 := ih p'.natDegree hdeg Q' (by rw [hQ'p]) hrel'
        apply hp'0
        rw [← hQ'p, hQ'0, map_zero]
      · apply hroot
        apply htr'
        have h := hQ α hαabs
        rw [aeval_pair] at h
        show (MvPolynomial.aeval (fun _ : Fin 1 => F α)).toRingHom
          (Polynomial.eval₂ (RingHom.id _) (MvPolynomial.C α)
            (MvPolynomial.finSuccEquiv ℚ 1 Q)) = 0
        rw [Polynomial.hom_eval₂, RingHom.comp_id]
        convert h using 2
        simp
  exact desc _ R rfl hR
