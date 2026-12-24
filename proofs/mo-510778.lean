import OMAStatements.S_mo_510778
import Mathlib

open OMA.S_mo_510778

private lemma heatKern_dx (ν x t : ℝ) (hν : 0 < ν) (ht : 0 < t) :
    deriv (fun u : ℝ => heatKern ν u t) x = -(x / (2 * ν * t)) * heatKern ν x t := by
  unfold heatKern
  have harg : HasDerivAt (fun u : ℝ => -(u ^ 2) / (4 * ν * t)) (-(x / (2 * ν * t))) x := by
    have h1 := ((hasDerivAt_pow 2 x).fun_neg).div_const (4 * ν * t)
    have hval : -((2 : ℕ) * x ^ (2 - 1)) / (4 * ν * t) = -(x / (2 * ν * t)) := by
      norm_num; field_simp; ring
    rwa [hval] at h1
  have h := harg.exp.const_mul (Real.sqrt (4 * Real.pi * ν * t))⁻¹
  rw [h.deriv]; ring

private lemma heatKern_dxx (ν x t : ℝ) (hν : 0 < ν) (ht : 0 < t) :
    deriv (fun s : ℝ => deriv (fun u : ℝ => heatKern ν u t) s) x =
      (x ^ 2 / (4 * ν ^ 2 * t ^ 2) - 1 / (2 * ν * t)) * heatKern ν x t := by
  have hfun : (fun s : ℝ => deriv (fun u : ℝ => heatKern ν u t) s) =
      (fun s : ℝ => -(s / (2 * ν * t)) * heatKern ν s t) := by
    ext s; exact heatKern_dx ν s t hν ht
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => -(s / (2 * ν * t))) (-(1 / (2 * ν * t))) x := by
    simpa using ((hasDerivAt_id' x).div_const (2 * ν * t)).fun_neg
  have h2 : HasDerivAt (fun s : ℝ => heatKern ν s t) (-(x / (2 * ν * t)) * heatKern ν x t) x := by
    unfold heatKern
    have harg : HasDerivAt (fun s : ℝ => -(s ^ 2) / (4 * ν * t)) (-(x / (2 * ν * t))) x := by
      have ha := ((hasDerivAt_pow 2 x).fun_neg).div_const (4 * ν * t)
      have hval : -((2 : ℕ) * x ^ (2 - 1)) / (4 * ν * t) = -(x / (2 * ν * t)) := by
        norm_num; field_simp; ring
      rwa [hval] at ha
    have hh := harg.exp.const_mul (Real.sqrt (4 * Real.pi * ν * t))⁻¹
    have hval : (Real.sqrt (4 * Real.pi * ν * t))⁻¹ *
        (Real.exp (-(x ^ 2) / (4 * ν * t)) * -(x / (2 * ν * t))) =
        -(x / (2 * ν * t)) * ((Real.sqrt (4 * Real.pi * ν * t))⁻¹ * Real.exp (-(x ^ 2) / (4 * ν * t))) := by ring
    rwa [hval] at hh
  rw [(h1.fun_mul h2).deriv]; field_simp; ring

private lemma heatKern_dt (ν x t : ℝ) (hν : 0 < ν) (ht : 0 < t) :
    deriv (fun τ : ℝ => heatKern ν x τ) t =
      (x ^ 2 / (4 * ν * t ^ 2) - 1 / (2 * t)) * heatKern ν x t := by
  unfold heatKern
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq_pos : 0 < Real.sqrt (4 * Real.pi * ν * t) := Real.sqrt_pos.mpr (by positivity)
  have hpref : HasDerivAt (fun τ : ℝ => (Real.sqrt (4 * Real.pi * ν * τ))⁻¹)
      (-(1 / (2 * t)) * (Real.sqrt (4 * Real.pi * ν * t))⁻¹) t := by
    have hlin : HasDerivAt (fun τ : ℝ => 4 * Real.pi * ν * τ) (4 * Real.pi * ν) t := by
      simpa using (hasDerivAt_id' t).const_mul (4 * Real.pi * ν)
    have hs := hlin.sqrt (by positivity)
    have hi := hs.inv hsq_pos.ne'
    have hval : -((4 * Real.pi * ν) / (2 * Real.sqrt (4 * Real.pi * ν * t))) /
        Real.sqrt (4 * Real.pi * ν * t) ^ 2 =
        -(1 / (2 * t)) * (Real.sqrt (4 * Real.pi * ν * t))⁻¹ := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    rwa [hval] at hi
  have hexp : HasDerivAt (fun τ : ℝ => Real.exp (-(x ^ 2) / (4 * ν * τ)))
      ((x ^ 2 / (4 * ν * t ^ 2)) * Real.exp (-(x ^ 2) / (4 * ν * t))) t := by
    have hlin : HasDerivAt (fun τ : ℝ => 4 * ν * τ) (4 * ν) t := by
      simpa using (hasDerivAt_id' t).const_mul (4 * ν)
    have hq := (hasDerivAt_const t (-(x ^ 2))).div hlin (by positivity)
    have hval : (0 * (4 * ν * t) - -(x ^ 2) * (4 * ν)) / (4 * ν * t) ^ 2 = x ^ 2 / (4 * ν * t ^ 2) := by
      field_simp; ring
    rw [hval] at hq
    have he := hq.exp
    simpa [mul_comm] using he
  rw [(hpref.fun_mul hexp).deriv]; ring

theorem OMA.solution : type_of% @OMA.S_mo_510778.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Lagrangian gradient graph for symmetric Hessian
    intro n H hH
    have hsym : ∀ u w : Fin n → ℝ, dotProduct (Matrix.mulVec H u) w = dotProduct (Matrix.mulVec H w) u := fun u w => by
      calc dotProduct (Matrix.mulVec H u) w
          = dotProduct (Matrix.vecMul u (Matrix.transpose H)) w := by rw [Matrix.vecMul_transpose]
        _ = dotProduct u (Matrix.mulVec (Matrix.transpose H) w) :=
            (Matrix.dotProduct_mulVec u (Matrix.transpose H) w).symm
        _ = dotProduct u (Matrix.mulVec H w) := by rw [hH]
        _ = dotProduct (Matrix.mulVec H w) u := dotProduct_comm _ _
    refine ⟨fun u w => by unfold sympForm; rw [hsym u w]; ring, fun w v hv => ?_⟩
    ext i
    have h := hv (Pi.single i 1)
    unfold sympForm at h
    rw [hsym (Pi.single i 1) w] at h
    have : dotProduct (Matrix.mulVec H w - v) (Pi.single i 1) = 0 := by
      rw [sub_dotProduct]; linarith
    simp [dotProduct, Pi.single_apply] at this
    linarith
  · -- (2) Free-particle Hopf-Lax fundamental solution
    intro n q t ht
    have hdt : deriv (fun τ : ℝ => freeHJ n q τ) t = -(∑ i : Fin n, (q i) ^ 2) / (2 * t ^ 2) := by
      unfold freeHJ
      have hden : HasDerivAt (fun τ : ℝ => 2 * τ) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul 2
      have hq := (hasDerivAt_const t (∑ i : Fin n, (q i) ^ 2)).fun_div hden (by positivity)
      rw [hq.deriv]; field_simp; ring
    have hdq : ∀ i : Fin n, deriv (fun s : ℝ => freeHJ n (Function.update q i s) t) (q i) = q i / t := by
      intro i
      unfold freeHJ
      set c : ℝ := ∑ j ∈ Finset.univ.erase i, (q j) ^ 2
      have hfun : (fun s : ℝ => (∑ j : Fin n, (Function.update q i s j) ^ 2) / (2 * t)) =
          (fun s : ℝ => (s ^ 2 + c) / (2 * t)) := by
        ext s; congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hfun]
      have hd := ((hasDerivAt_pow 2 (q i)).add_const c).div_const (2 * t)
      rw [hd.deriv]; field_simp; ring
    rw [hdt]
    simp_rw [hdq, div_pow, ← Finset.sum_div]
    field_simp; ring
  · -- (3) Exact Hopf-Cole duality linking heat kernel to viscous Hamilton-Jacobi
    intro ν x t hν ht
    have hpi : 0 < Real.pi := Real.pi_pos
    have hu_pos : 0 < heatKern ν x t := by unfold heatKern; positivity
    have hheat : deriv (fun τ : ℝ => heatKern ν x τ) t =
        ν * deriv (fun s : ℝ => deriv (fun u : ℝ => heatKern ν u t) s) x := by
      rw [heatKern_dt ν x t hν ht, heatKern_dxx ν x t hν ht]
      field_simp
    have hS_eq : ∀ y τ : ℝ, 0 < τ → hopfCole ν y τ = ν * Real.log (4 * Real.pi * ν * τ) + y ^ 2 / (2 * τ) := by
      intro y τ hτ
      unfold hopfCole heatKern
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt (by positivity),
        Real.log_exp]
      field_simp; ring
    have hS_dt : deriv (fun τ : ℝ => hopfCole ν x τ) t = ν / t - x ^ 2 / (2 * t ^ 2) := by
      have hev : (fun τ : ℝ => hopfCole ν x τ) =ᶠ[nhds t]
          (fun τ : ℝ => ν * Real.log (4 * Real.pi * ν * τ) + x ^ 2 / (2 * τ)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun τ hτ => hS_eq x τ hτ
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (fun τ : ℝ => ν * Real.log (4 * Real.pi * ν * τ)) (ν / t) t := by
        have hl : HasDerivAt (fun τ : ℝ => 4 * Real.pi * ν * τ) (4 * Real.pi * ν) t := by
          simpa using (hasDerivAt_id' t).const_mul (4 * Real.pi * ν)
        have hlog := (hl.log (by positivity)).const_mul ν
        have hval : ν * ((4 * Real.pi * ν) / (4 * Real.pi * ν * t)) = ν / t := by field_simp
        rwa [hval] at hlog
      have h2 : HasDerivAt (fun τ : ℝ => x ^ 2 / (2 * τ)) (-(x ^ 2 / (2 * t ^ 2))) t := by
        have hd : HasDerivAt (fun τ : ℝ => 2 * τ) 2 t := by simpa using (hasDerivAt_id' t).const_mul 2
        have hq := (hasDerivAt_const t (x ^ 2)).div hd (by positivity)
        have hval : (0 * (2 * t) - x ^ 2 * 2) / (2 * t) ^ 2 = -(x ^ 2 / (2 * t ^ 2)) := by field_simp; ring
        rwa [hval] at hq
      rw [(h1.fun_add h2).deriv]; ring
    have hS_dx : ∀ y : ℝ, deriv (fun u : ℝ => hopfCole ν u t) y = y / t := by
      intro y
      have hfun : (fun u : ℝ => hopfCole ν u t) =
          (fun u : ℝ => ν * Real.log (4 * Real.pi * ν * t) + u ^ 2 / (2 * t)) := by
        ext u; exact hS_eq u t ht
      rw [hfun]
      have hd := ((hasDerivAt_pow 2 y).div_const (2 * t)).const_add (ν * Real.log (4 * Real.pi * ν * t))
      rw [hd.deriv]; field_simp; ring
    have hS_dxx : deriv (fun s : ℝ => deriv (fun u : ℝ => hopfCole ν u t) s) x = 1 / t := by
      simp_rw [hS_dx]
      have hd := (hasDerivAt_id' x).div_const t
      rw [hd.deriv]
    refine ⟨hu_pos, hheat, ?_⟩
    rw [hS_dt, hS_dx x, hS_dxx]
    field_simp; ring
  · -- (4) Finite-time extinction of shrinking round sphere under Ricci flow
    intro n r0 t hn hr0
    have hn1 : 0 < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · have hl : HasDerivAt (fun τ : ℝ => 2 * ((n : ℝ) - 1) * τ) (2 * ((n : ℝ) - 1)) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * ((n : ℝ) - 1))
      have h := hl.const_sub (r0 ^ 2)
      have hval : -(2 * ((n : ℝ) - 1)) = -2 * ((n : ℝ) - 1) := by ring
      rwa [hval] at h
    · intro hlt
      have : 2 * ((n : ℝ) - 1) * t < r0 ^ 2 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) - 1))).mp hlt
        linarith
      linarith
    · field_simp; ring
  · -- (5) Conservative harmonic oscillator vs dissipative heat mode
    intro A B ν t k
    refine ⟨?_, ?_⟩
    · have hconst : (fun τ : ℝ => ((-A * Real.sin τ + B * Real.cos τ) ^ 2 +
          (A * Real.cos τ + B * Real.sin τ) ^ 2) / 2) = fun _ => (A ^ 2 + B ^ 2) / 2 := by
        ext τ
        have hsc := Real.sin_sq_add_cos_sq τ
        nlinarith
      rw [hconst]
      exact hasDerivAt_const t _
    · intro hν hk
      let c : ℝ := ∫ x in (0 : ℝ)..Real.pi, (Real.sin ((k : ℝ) * x)) ^ 2
      have hfun : (fun τ : ℝ => ∫ x in (0 : ℝ)..Real.pi,
          (Real.exp (-ν * (k : ℝ) ^ 2 * τ) * Real.sin ((k : ℝ) * x)) ^ 2) =
          (fun τ : ℝ => Real.exp (-2 * ν * (k : ℝ) ^ 2 * τ) * c) := by
        ext τ
        have hpull : ∀ x : ℝ, (Real.exp (-ν * (k : ℝ) ^ 2 * τ) * Real.sin ((k : ℝ) * x)) ^ 2 =
            Real.exp (-2 * ν * (k : ℝ) ^ 2 * τ) * (Real.sin ((k : ℝ) * x)) ^ 2 := fun x => by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        simp_rw [hpull]
        exact intervalIntegral.integral_const_mul _ _
      rw [hfun]
      have hd : HasDerivAt (fun τ : ℝ => Real.exp (-2 * ν * (k : ℝ) ^ 2 * τ) * c)
          (-2 * ν * (k : ℝ) ^ 2 * Real.exp (-2 * ν * (k : ℝ) ^ 2 * t) * c) t := by
        have hl : HasDerivAt (fun τ : ℝ => -2 * ν * (k : ℝ) ^ 2 * τ) (-2 * ν * (k : ℝ) ^ 2) t := by
          have h := (hasDerivAt_id' t).const_mul (-2 * ν * (k : ℝ) ^ 2)
          have hval : -2 * ν * (k : ℝ) ^ 2 * 1 = -2 * ν * (k : ℝ) ^ 2 := by ring
          rwa [hval] at h
        have he := hl.exp.mul_const c
        have hval : Real.exp (-2 * ν * (k : ℝ) ^ 2 * t) * (-2 * ν * (k : ℝ) ^ 2) * c =
            -2 * ν * (k : ℝ) ^ 2 * Real.exp (-2 * ν * (k : ℝ) ^ 2 * t) * c := by ring
        rwa [hval] at he
      rw [hd.deriv]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
      have hc_pos : 0 < c := by
        have hcont : Continuous (fun x : ℝ => (Real.sin ((k : ℝ) * x)) ^ 2) :=
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
        refine intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn
          (fun x _ => sq_nonneg _) ⟨Real.pi / (2 * (k : ℝ)), ?_, ?_⟩
        · constructor
          · positivity
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have : Real.pi / (2 * (k : ℝ)) ≤ Real.pi / 2 :=
              div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
            linarith [Real.pi_pos]
        · have : (k : ℝ) * (Real.pi / (2 * (k : ℝ))) = Real.pi / 2 := by field_simp
          rw [this, Real.sin_pi_div_two]; norm_num
      have hpos : 0 < 2 * ν * (k : ℝ) ^ 2 * Real.exp (-2 * ν * (k : ℝ) ^ 2 * t) * c := by positivity
      linarith
