import OMAStatements.S_mo_463856
import Mathlib

open OMA.S_mo_463856

private lemma tendsto_pow_mul_exp_neg (k : ℕ) (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun r : ℝ => r ^ k * Real.exp (-c * r)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ k * Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 := h1.comp (Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id)
  have hm := h2.const_mul (c ^ k)⁻¹
  rw [mul_zero] at hm
  refine hm.congr fun r => ?_
  simp only [Function.comp_def, mul_pow, id_eq]
  rw [show -(c * r) = -c * r by ring]
  field_simp [pow_ne_zero k hc.ne']

theorem OMA.solution : type_of% @OMA.S_mo_463856.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Ground state u₁(r) = r e^{-r}
    have hd1 : deriv hydU1 = fun r : ℝ => (1 - r) * Real.exp (-r) := funext fun r => by
      unfold hydU1
      have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-r)) r := by
        simpa using (hasDerivAt_id' r).fun_neg.exp
      have h := (hasDerivAt_id' r).fun_mul he
      have hv : 1 * Real.exp (-r) + r * (-Real.exp (-r)) = (1 - r) * Real.exp (-r) := by ring
      exact (hv ▸ h).deriv
    have hd2 : ∀ r : ℝ, deriv (deriv hydU1) r = (r - 2) * Real.exp (-r) := fun r => by
      rw [hd1]
      have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-r)) r := by
        simpa using (hasDerivAt_id' r).fun_neg.exp
      have h := ((hasDerivAt_id' r).const_sub 1).fun_mul he
      have hv : (-1) * Real.exp (-r) + (1 - r) * (-Real.exp (-r)) = (r - 2) * Real.exp (-r) := by ring
      exact (hv ▸ h).deriv
    have hnorm : Filter.Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, (hydU1 r) ^ 2)
        Filter.atTop (nhds (1 / 4 : ℝ)) := by
      have hint : ∀ R : ℝ, (∫ r in (0 : ℝ)..R, (hydU1 r) ^ 2) =
          1 / 4 - ((R ^ 2 / 2 + R / 2 + 1 / 4) * Real.exp (-2 * R)) := fun R => by
        let F : ℝ → ℝ := fun r => -(r ^ 2 / 2 + r / 2 + 1 / 4) * Real.exp (-2 * r)
        have hF : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt F ((hydU1 r) ^ 2) r := fun r _ => by
          have hp : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2 + s / 2 + 1 / 4)) (-(r + 1 / 2)) r := by
            have h := (((hasDerivAt_pow 2 r).div_const 2).fun_add
              ((hasDerivAt_id' r).div_const 2)).add_const (1 / 4) |>.fun_neg
            have hv : -((2 : ℕ) * r ^ (2 - 1) / 2 + 1 / 2) = -(r + 1 / 2) := by norm_num
            rwa [hv] at h
          have he : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * r)) r := by
            have hin : HasDerivAt (fun s : ℝ => -2 * s) (-2) r := by
              simpa using (hasDerivAt_id' r).const_mul (-2 : ℝ)
            have h := hin.exp
            have hv : Real.exp (-2 * r) * -2 = -2 * Real.exp (-2 * r) := by ring
            rwa [hv] at h
          have hm := hp.fun_mul he
          have hv : -(r + 1 / 2) * Real.exp (-2 * r) +
              -(r ^ 2 / 2 + r / 2 + 1 / 4) * (-2 * Real.exp (-2 * r)) = (hydU1 r) ^ 2 := by
            unfold hydU1
            have hexp : Real.exp (-r) * Real.exp (-r) = Real.exp (-2 * r) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [mul_pow, sq (Real.exp (-r)), hexp]; ring
          exact hv ▸ hm
        have hc : ContinuousOn (fun r : ℝ => (hydU1 r) ^ 2) (Set.uIcc (0 : ℝ) R) := by
          unfold hydU1; fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
        dsimp only [F]; simp; ring
      simp_rw [hint]
      have ht2 := tendsto_pow_mul_exp_neg 2 2 (by norm_num)
      have ht1 := tendsto_pow_mul_exp_neg 1 2 (by norm_num)
      have ht0 := tendsto_pow_mul_exp_neg 0 2 (by norm_num)
      have htot := ((ht2.const_mul (1 / 2 : ℝ)).add (ht1.const_mul (1 / 2 : ℝ))).add
        (ht0.const_mul (1 / 4 : ℝ))
      have htot' : Filter.Tendsto (fun R : ℝ => (R ^ 2 / 2 + R / 2 + 1 / 4) * Real.exp (-2 * R))
          Filter.atTop (nhds 0) := by
        simpa using htot.congr fun R => by simp [pow_one, pow_zero]; ring
      simpa using htot'.const_sub (1 / 4 : ℝ)
    refine ⟨by unfold hydU1; simp, fun r hr => ?_, ?_, hnorm⟩
    · refine ⟨by unfold hydU1; positivity, ?_⟩
      rw [hd2 r]; unfold hydU1; field_simp [hr.ne']; ring
    · unfold hydU1; simpa [pow_one] using tendsto_pow_mul_exp_neg 1 1 one_pos
  · -- (2) First excited state u₂(r) = r (2 - r) e^{-r/2}
    have hd1 : deriv hydU2 = fun r : ℝ => (2 - 3 * r + r ^ 2 / 2) * Real.exp (-r / 2) :=
      funext fun r => by
        unfold hydU2
        have hp : HasDerivAt (fun s : ℝ => s * (2 - s)) (2 - 2 * r) r := by
          have h := (hasDerivAt_id' r).fun_mul ((hasDerivAt_id' r).const_sub 2)
          have hv : 1 * (2 - r) + r * (-1) = 2 - 2 * r := by ring
          rwa [hv] at h
        have he : HasDerivAt (fun s : ℝ => Real.exp (-s / 2)) (-(1 / 2 : ℝ) * Real.exp (-r / 2)) r := by
          have hin : HasDerivAt (fun s : ℝ => -s / 2) (-(1 / 2 : ℝ)) r := by
            have h := (hasDerivAt_id' r).fun_neg.div_const 2
            have hv : (-1 : ℝ) / 2 = -(1 / 2 : ℝ) := by norm_num
            rwa [hv] at h
          have h := hin.exp
          have hv : Real.exp (-r / 2) * -(1 / 2 : ℝ) = -(1 / 2 : ℝ) * Real.exp (-r / 2) := by ring
          rwa [hv] at h
        have hm := hp.fun_mul he
        have hv : (2 - 2 * r) * Real.exp (-r / 2) +
            r * (2 - r) * (-(1 / 2 : ℝ) * Real.exp (-r / 2)) =
            (2 - 3 * r + r ^ 2 / 2) * Real.exp (-r / 2) := by ring
        exact (hv ▸ hm).deriv
    have hd2 : ∀ r : ℝ, deriv (deriv hydU2) r = (-4 + 5 * r / 2 - r ^ 2 / 4) * Real.exp (-r / 2) :=
      fun r => by
        rw [hd1]
        have hp : HasDerivAt (fun s : ℝ => 2 - 3 * s + s ^ 2 / 2) (-3 + r) r := by
          have h := (((hasDerivAt_id' r).const_mul (3 : ℝ)).const_sub 2).fun_add
            ((hasDerivAt_pow 2 r).div_const 2)
          have hv : -(3 * 1) + (2 : ℕ) * r ^ (2 - 1) / 2 = -3 + r := by norm_num
          rwa [hv] at h
        have he : HasDerivAt (fun s : ℝ => Real.exp (-s / 2)) (-(1 / 2 : ℝ) * Real.exp (-r / 2)) r := by
          have hin : HasDerivAt (fun s : ℝ => -s / 2) (-(1 / 2 : ℝ)) r := by
            have h := (hasDerivAt_id' r).fun_neg.div_const 2
            have hv : (-1 : ℝ) / 2 = -(1 / 2 : ℝ) := by norm_num
            rwa [hv] at h
          have h := hin.exp
          have hv : Real.exp (-r / 2) * -(1 / 2 : ℝ) = -(1 / 2 : ℝ) * Real.exp (-r / 2) := by ring
          rwa [hv] at h
        have hm := hp.fun_mul he
        have hv : (-3 + r) * Real.exp (-r / 2) +
            (2 - 3 * r + r ^ 2 / 2) * (-(1 / 2 : ℝ) * Real.exp (-r / 2)) =
            (-4 + 5 * r / 2 - r ^ 2 / 4) * Real.exp (-r / 2) := by ring
        exact (hv ▸ hm).deriv
    have hlim : Filter.Tendsto hydU2 Filter.atTop (nhds 0) := by
      have ht1 := tendsto_pow_mul_exp_neg 1 (1 / 2) (by norm_num)
      have ht2 := tendsto_pow_mul_exp_neg 2 (1 / 2) (by norm_num)
      have htot := (ht1.const_mul 2).sub ht2
      have htot' : Filter.Tendsto (fun r : ℝ => (2 * r - r ^ 2) * Real.exp (-(1 / 2 : ℝ) * r))
          Filter.atTop (nhds 0) := by
        simpa using htot.congr fun r => by simp [pow_one]; ring
      exact htot'.congr fun r => by
        unfold hydU2; rw [show -(1 / 2 : ℝ) * r = -r / 2 by ring]; ring
    refine ⟨by unfold hydU2; simp, fun r hr => ⟨?_, ?_⟩, hlim⟩
    · unfold hydU2
      rw [mul_eq_zero, mul_eq_zero]
      constructor
      · rintro ((h | h) | h)
        · linarith
        · linarith
        · exact absurd h (Real.exp_ne_zero _)
      · intro h; subst h; left; right; ring
    · rw [hd2 r]; unfold hydU2; field_simp [hr.ne']; ring
  · -- (3) Exact L² orthogonality ⟨u₁, u₂⟩ = 0 on [0, ∞)
    have hint : ∀ R : ℝ, (∫ r in (0 : ℝ)..R, hydU1 r * hydU2 r) =
        (2 / 3 : ℝ) * R ^ 3 * Real.exp (-3 / 2 * R) := fun R => by
      let F : ℝ → ℝ := fun r => (2 / 3 : ℝ) * r ^ 3 * Real.exp (-3 / 2 * r)
      have hF : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt F (hydU1 r * hydU2 r) r := fun r _ => by
        have hp : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ 3) (2 * r ^ 2) r := by
          have h := (hasDerivAt_pow 3 r).const_mul (2 / 3 : ℝ)
          have hv : (2 / 3 : ℝ) * ((3 : ℕ) * r ^ (3 - 1)) = 2 * r ^ 2 := by norm_num; ring
          rwa [hv] at h
        have he : HasDerivAt (fun s : ℝ => Real.exp (-3 / 2 * s)) (-3 / 2 * Real.exp (-3 / 2 * r)) r := by
          have hin : HasDerivAt (fun s : ℝ => -3 / 2 * s) (-3 / 2 : ℝ) r := by
            simpa using (hasDerivAt_id' r).const_mul (-3 / 2 : ℝ)
          have h := hin.exp
          have hv : Real.exp (-3 / 2 * r) * (-3 / 2 : ℝ) = -3 / 2 * Real.exp (-3 / 2 * r) := by ring
          rwa [hv] at h
        have hm := hp.fun_mul he
        have hv : 2 * r ^ 2 * Real.exp (-3 / 2 * r) +
            (2 / 3 : ℝ) * r ^ 3 * (-3 / 2 * Real.exp (-3 / 2 * r)) =
            hydU1 r * hydU2 r := by
          unfold hydU1 hydU2
          have hexp : Real.exp (-r) * Real.exp (-r / 2) = Real.exp (-3 / 2 * r) := by
            rw [← Real.exp_add]; congr 1; ring
          calc 2 * r ^ 2 * Real.exp (-3 / 2 * r) +
                (2 / 3 : ℝ) * r ^ 3 * (-3 / 2 * Real.exp (-3 / 2 * r))
              = (2 * r ^ 2 - r ^ 3) * Real.exp (-3 / 2 * r) := by ring
            _ = r * Real.exp (-r) * (r * (2 - r) * Real.exp (-r / 2)) := by rw [← hexp]; ring
        exact hv ▸ hm
      have hc : ContinuousOn (fun r : ℝ => hydU1 r * hydU2 r) (Set.uIcc (0 : ℝ) R) := by
        unfold hydU1 hydU2; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
      dsimp only [F]; simp
    simp_rw [hint]
    have ht3 := (tendsto_pow_mul_exp_neg 3 (3 / 2) (by norm_num)).const_mul (2 / 3 : ℝ)
    simpa [show ∀ R : ℝ, -(3 / 2 : ℝ) * R = -3 / 2 * R from fun R => by ring, mul_assoc] using ht3
  · -- (4) Bohr-Sommerfeld quantization equivalence
    intro E L n hE hL hn hsum
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    have hsq : 0 < Real.sqrt (-E) := Real.sqrt_pos.mpr (by linarith)
    constructor
    · intro h
      have h1 : 1 / Real.sqrt (-E) - L = n := mul_left_cancel₀ h2pi (by linarith)
      have h2 : 1 / Real.sqrt (-E) = n + L := by linarith
      have h3 : Real.sqrt (-E) = 1 / (n + L) := by field_simp [hsq.ne', hsum.ne'] at h2 ⊢; linarith
      have h4 := congr_arg (fun x => x ^ 2) h3
      rw [Real.sq_sqrt (by linarith)] at h4
      rw [div_pow, one_pow] at h4; rw [neg_div]; linarith
    · intro h
      rw [h, show -(-1 / (n + L) ^ 2) = (1 / (n + L)) ^ 2 by rw [neg_div, neg_neg, div_pow, one_pow],
        Real.sqrt_sq (by positivity)]
      field_simp [hsum.ne']; ring
  · -- (5) Rydberg energy monotonicity & limit 0
    refine ⟨fun m n hm hmn => ?_, ?_⟩
    · have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hlt : (m : ℝ) ^ 2 < (n : ℝ) ^ 2 := by
        have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
        nlinarith
      rw [show -(1 : ℝ) / (m : ℝ) ^ 2 = -(1 / (m : ℝ) ^ 2) by ring,
        show -(1 : ℝ) / (n : ℝ) ^ 2 = -(1 / (n : ℝ) ^ 2) by ring, neg_lt_neg_iff]
      exact one_div_lt_one_div_of_lt (sq_pos_of_pos hm') hlt
    · have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using hinv.neg
