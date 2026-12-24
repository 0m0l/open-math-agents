import OMAStatements.S_mo_379337
import Mathlib

open MeasureTheory OMA.S_mo_379337

private lemma pDeriv_update_add_const {n : ℕ} (i : Fin n) (u : (Fin n → ℝ) → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    pDeriv n i (fun y => u y + c) x = pDeriv n i u x :=
  deriv_add_const c

private lemma pDeriv_neg {n : ℕ} (i : Fin n) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    pDeriv n i (fun y => -u y) x = -pDeriv n i u x := by
  simp only [pDeriv]
  let φ : ℝ → ℝ := fun t => u (Function.update x i t)
  change deriv (-φ) (x i) = -deriv φ (x i)
  exact deriv.neg

private lemma pDeriv_scale {n : ℕ} (i : Fin n) (u : (Fin n → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : Fin n → ℝ) :
    pDeriv n i (fun y => lam⁻¹ * u (lam • y)) x = pDeriv n i u (lam • x) := by
  simp only [pDeriv]
  have hfun : (fun t : ℝ => lam⁻¹ * u (lam • Function.update x i t)) =
      fun t : ℝ => lam⁻¹ * u (Function.update (lam • x) i (lam * t)) := by
    ext t; congr 1; congr 1; ext k; by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  rw [hfun, deriv_const_mul_field lam⁻¹]
  have hcomp : deriv (fun t : ℝ => u (Function.update (lam • x) i (lam * t))) (x i) =
      lam * deriv (fun s : ℝ => u (Function.update (lam • x) i s)) (lam * x i) := by
    by_cases hd : DifferentiableAt ℝ (fun s : ℝ => u (Function.update (lam • x) i s)) (lam * x i)
    · exact ((hd.hasDerivAt.comp (x i) ((hasDerivAt_id' (x i)).const_mul lam)).deriv).trans (by ring)
    · have hnd : ¬ DifferentiableAt ℝ (fun t : ℝ => u (Function.update (lam • x) i (lam * t))) (x i) := by
        intro hc; apply hd
        have hc_at : DifferentiableAt ℝ (fun t : ℝ => u (Function.update (lam • x) i (lam * t))) (lam⁻¹ * (lam * x i)) := by
          rwa [show lam⁻¹ * (lam * x i) = x i by field_simp [hlam.ne']]
        have h2 : DifferentiableAt ℝ (fun s : ℝ => u (Function.update (lam • x) i (lam * (lam⁻¹ * s)))) (lam * x i) :=
          hc_at.comp (lam * x i) (differentiableAt_id.const_mul lam⁻¹)
        have heq : (fun s : ℝ => u (Function.update (lam • x) i (lam * (lam⁻¹ * s)))) =
            fun s : ℝ => u (Function.update (lam • x) i s) := by ext s; simp [hlam.ne']
        rwa [heq] at h2
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, mul_zero]
  rw [hcomp, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]; rfl

private lemma pDeriv_scale_noinv {n : ℕ} (i : Fin n) (u : (Fin n → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : Fin n → ℝ) :
    pDeriv n i (fun y => u (lam • y)) x = lam * pDeriv n i u (lam • x) := by
  simp only [pDeriv]
  have hfun : (fun t : ℝ => u (lam • Function.update x i t)) =
      fun t : ℝ => u (Function.update (lam • x) i (lam * t)) := by
    ext t; congr 1; congr 1; ext k; by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  rw [hfun]
  by_cases hd : DifferentiableAt ℝ (fun s : ℝ => u (Function.update (lam • x) i s)) (lam * x i)
  · exact ((hd.hasDerivAt.comp (x i) ((hasDerivAt_id' (x i)).const_mul lam)).deriv).trans
      (by change _ = lam * deriv (fun t : ℝ => u (Function.update (lam • x) i t)) (lam * x i); ring)
  · have hnd : ¬ DifferentiableAt ℝ (fun t : ℝ => u (Function.update (lam • x) i (lam * t))) (x i) := by
      intro hc; apply hd
      have hc_at : DifferentiableAt ℝ (fun t : ℝ => u (Function.update (lam • x) i (lam * t))) (lam⁻¹ * (lam * x i)) := by
        rwa [show lam⁻¹ * (lam * x i) = x i by field_simp [hlam.ne']]
      have h2 : DifferentiableAt ℝ (fun s : ℝ => u (Function.update (lam • x) i (lam * (lam⁻¹ * s)))) (lam * x i) :=
        hc_at.comp (lam * x i) (differentiableAt_id.const_mul lam⁻¹)
      have heq : (fun s : ℝ => u (Function.update (lam • x) i (lam * (lam⁻¹ * s)))) =
          fun s : ℝ => u (Function.update (lam • x) i s) := by ext s; simp [hlam.ne']
      rwa [heq] at h2
    have hlamx : (lam • x) i = lam * x i := rfl
    rw [hlamx, deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, mul_zero]

private lemma pDeriv_contDiff1 {n : ℕ} (i : Fin n) {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (pDeriv n i u) := by
  have heq : pDeriv n i u = fun x => fderiv ℝ u x (Pi.single i 1) := by
    ext x
    have hupd : HasDerivAt (fun t : ℝ => Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
      rw [hasDerivAt_pi]; intro k; by_cases hk : k = i
      · subst hk; simpa [Pi.single_eq_same] using hasDerivAt_id' (x k)
      · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using hasDerivAt_const (x i) (x k)
    have hf := ((hu.differentiable (by norm_num)).differentiableAt (x := x)).hasFDerivAt
    have hf' : HasFDerivAt u (fderiv ℝ u x) (Function.update x i (x i)) := by
      rwa [Function.update_eq_self]
    have hc := hf'.comp_hasDerivAt (x i) hupd
    exact hc.deriv
  rw [heq]
  have hdf : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp hdf

private lemma hasDerivAt_pDeriv_coord {n : ℕ} (i j : Fin n) {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (x : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => pDeriv n j u (Function.update x i t))
      (pDeriv n i (pDeriv n j u) x) (x i) := by
  have hc1 := pDeriv_contDiff1 j hu
  have hupd : DifferentiableAt ℝ (fun t : ℝ => Function.update x i t) (x i) := by
    rw [differentiableAt_pi]; intro k; by_cases hk : k = i
    · subst hk; simpa using differentiableAt_id
    · simpa [Function.update_of_ne hk] using differentiableAt_const (x k)
  exact ((hc1.differentiable (by norm_num)).differentiableAt.comp (x i) hupd).hasDerivAt

theorem OMA.solution : type_of% @OMA.S_mo_379337.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Minimal surface graph operator
    intro n u x a c lam b
    have hpd_aff : ∀ i : Fin n, pDeriv n i (fun y => a + ∑ j : Fin n, b j * y j) = fun _ => b i := by
      intro i; ext y; simp only [pDeriv]
      have hfun : (fun t : ℝ => a + ∑ j : Fin n, b j * Function.update y i t j) =
          fun t : ℝ => (a + ∑ j ∈ Finset.univ.erase i, b j * y j) + b i * t := by
        ext t; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        have hs : ∑ j ∈ Finset.univ.erase i, b j * Function.update y i t j =
            ∑ j ∈ Finset.univ.erase i, b j * y j :=
          Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hs]; ring
      rw [hfun]; exact (((hasDerivAt_id' (y i)).const_mul (b i)).const_add _).deriv.trans (by ring)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [minSurfOp]; refine Finset.sum_eq_zero fun i _ => ?_
      simp only [gradSq, hpd_aff]
      simp [pDeriv, deriv_const]
    · simp only [minSurfOp, gradSq, pDeriv_update_add_const]
    · simp only [minSurfOp, gradSq, pDeriv_neg, neg_sq]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (fun y => -pDeriv n i u y / Real.sqrt (1 + ∑ j : Fin n, pDeriv n j u y ^ 2)) =
          fun y => -(pDeriv n i u y / Real.sqrt (1 + ∑ j : Fin n, pDeriv n j u y ^ 2)) by ext y; ring]
      exact pDeriv_neg i _ x
    · intro hlam
      simp only [minSurfOp]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfun : (fun y => pDeriv n i (fun z => lam⁻¹ * u (lam • z)) y /
            Real.sqrt (1 + gradSq n (fun z => lam⁻¹ * u (lam • z)) y)) =
          fun y => (fun z => pDeriv n i u z / Real.sqrt (1 + gradSq n u z)) (lam • y) := by
        ext y; simp only [gradSq, pDeriv_scale _ u hlam]
      rw [hfun]
      exact pDeriv_scale_noinv i (fun z => pDeriv n i u z / Real.sqrt (1 + gradSq n u z)) hlam x
    · intro hu
      set D := 1 + gradSq n u x
      have hD_pos : 0 < D := by
        have : 0 ≤ gradSq n u x := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have hs_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
      have h32 : D ^ ((3 : ℝ) / 2) = D * Real.sqrt D := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hD_pos, Real.rpow_one,
          Real.sqrt_eq_rpow]
      have hterm : ∀ i : Fin n,
          pDeriv n i (fun y => pDeriv n i u y / Real.sqrt (1 + gradSq n u y)) x =
          (D * pDeriv n i (pDeriv n i u) x -
            pDeriv n i u x * ∑ j : Fin n, pDeriv n j u x * pDeriv n i (pDeriv n j u) x) /
          (D * Real.sqrt D) := by
        intro i
        have hgs : HasDerivAt (fun t : ℝ => 1 + gradSq n u (Function.update x i t))
            (2 * ∑ j : Fin n, pDeriv n j u x * pDeriv n i (pDeriv n j u) x) (x i) := by
          have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
            (hasDerivAt_pDeriv_coord i j hu x).pow 2
          have h1 := hsum.const_add (1 : ℝ)
          exact h1.congr_deriv (by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Function.update_eq_self]; ring)
        have hsq := hgs.sqrt (by rw [Function.update_eq_self]; exact hD_pos.ne')
        have hdiv : HasDerivAt (fun t : ℝ => pDeriv n i u (Function.update x i t) /
            Real.sqrt (1 + gradSq n u (Function.update x i t))) _ (x i) :=
          (hasDerivAt_pDeriv_coord i i hu x).div hsq (by rw [Function.update_eq_self]; exact hs_pos.ne')
        rw [pDeriv, hdiv.deriv, Function.update_eq_self]
        have hss : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
        have hss3 : Real.sqrt D ^ 3 = D * Real.sqrt D := by rw [pow_succ, hss]
        have hne : Real.sqrt D ≠ 0 := hs_pos.ne'
        have hDne : D ≠ 0 := hD_pos.ne'
        rw [show 1 + gradSq n u x = D from rfl]
        field_simp [hne, hDne]; rw [hss]; ring
      simp_rw [minSurfOp, hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, h32]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  · -- (2) Exact 2D catenoid
    intro a s t r ha
    have hds : ∀ u j, HasDerivAt (fun w => catenoid a w t j)
        (![a * Real.sinh u * Real.cos t, a * Real.sinh u * Real.sin t, a] j) u := by
      intro u j; fin_cases j
      · simpa [catenoid] using ((Real.hasDerivAt_cosh u).const_mul a).mul_const (Real.cos t)
      · simpa [catenoid] using ((Real.hasDerivAt_cosh u).const_mul a).mul_const (Real.sin t)
      · simpa [catenoid] using (hasDerivAt_id' u).const_mul a
    have hdt : ∀ v j, HasDerivAt (fun w => catenoid a s w j)
        (![-a * Real.cosh s * Real.sin v, a * Real.cosh s * Real.cos v, 0] j) v := by
      intro v j; fin_cases j
      · have h := (Real.hasDerivAt_cos v).const_mul (a * Real.cosh s)
        exact h.congr_deriv (by simp)
      · simpa [catenoid] using (Real.hasDerivAt_sin v).const_mul (a * Real.cosh s)
      · simpa [catenoid] using hasDerivAt_const v (a * s)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      simp only [(hds s _).deriv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination a ^ 2 * Real.sinh s ^ 2 * Real.sin_sq_add_cos_sq t - a ^ 2 * Real.cosh_sq_sub_sinh_sq s
    · rw [Fin.sum_univ_three]
      simp only [(hdt t _).deriv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith [Real.sin_sq_add_cos_sq t]
    · rw [Fin.sum_univ_three]
      simp only [(hds s _).deriv, (hdt t _).deriv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · intro j
      have hd1s : deriv (fun u => catenoid a u t j) = fun u =>
          ![a * Real.sinh u * Real.cos t, a * Real.sinh u * Real.sin t, a] j := funext fun u => (hds u j).deriv
      have hd1t : deriv (fun v => catenoid a s v j) = fun v =>
          ![-a * Real.cosh s * Real.sin v, a * Real.cosh s * Real.cos v, 0] j := funext fun v => (hdt v j).deriv
      rw [hd1s, hd1t]; fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [(((Real.hasDerivAt_sinh s).const_mul a).mul_const (Real.cos t)).deriv,
          ((Real.hasDerivAt_sin t).const_mul (-a * Real.cosh s)).deriv]; ring
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [(((Real.hasDerivAt_sinh s).const_mul a).mul_const (Real.sin t)).deriv,
          ((Real.hasDerivAt_cos t).const_mul (a * Real.cosh s)).deriv]; ring
      · simp [deriv_const]
    · intro hr
      have hderiv_cat : ∀ ρ : ℝ, a < ρ → deriv (catProfile a) ρ = a / Real.sqrt (ρ ^ 2 - a ^ 2) := by
        intro ρ hρ
        have hq : 0 < (ρ / a) ^ 2 - 1 := by
          have : 1 < ρ / a := (one_lt_div ha).mpr hρ
          nlinarith
        have harg : 0 < ρ / a + Real.sqrt ((ρ / a) ^ 2 - 1) := by
          linarith [div_pos (lt_trans ha hρ) ha, Real.sqrt_pos.mpr hq]
        have hsq : HasDerivAt (fun x : ℝ => (x / a) ^ 2 - 1) (2 * ρ / a ^ 2) ρ := by
          have h := (((hasDerivAt_id' ρ).div_const a).pow 2).sub_const 1
          exact h.congr_deriv (by ring)
        have hin : HasDerivAt (fun x : ℝ => x / a + Real.sqrt ((x / a) ^ 2 - 1))
            (1 / a + (2 * ρ / a ^ 2) / (2 * Real.sqrt ((ρ / a) ^ 2 - 1))) ρ :=
          ((hasDerivAt_id' ρ).div_const a).add (hsq.sqrt hq.ne')
        have hlog := (hin.log harg.ne').const_mul a
        change deriv (fun x => a * Real.log (x / a + Real.sqrt ((x / a) ^ 2 - 1))) ρ = _
        rw [hlog.deriv]
        have hsr : Real.sqrt ((ρ / a) ^ 2 - 1) = Real.sqrt (ρ ^ 2 - a ^ 2) / a := by
          rw [show (ρ / a) ^ 2 - 1 = (ρ ^ 2 - a ^ 2) / a ^ 2 by field_simp [ha.ne'],
            Real.sqrt_div (by nlinarith : 0 ≤ ρ ^ 2 - a ^ 2), Real.sqrt_sq ha.le]
        have hspos : 0 < Real.sqrt (ρ ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
        rw [hsr]; field_simp [ha.ne', hspos.ne', (show ρ + Real.sqrt (ρ ^ 2 - a ^ 2) ≠ 0 by linarith)]; ring
      have hev : (fun ρ => ρ * deriv (catProfile a) ρ / Real.sqrt (1 + deriv (catProfile a) ρ ^ 2)) =ᶠ[nhds r]
          fun _ => a := by
        refine Filter.eventually_of_mem (Ioi_mem_nhds hr) fun ρ hρ => ?_
        have hρgt : a < ρ := Set.mem_Ioi.mp hρ
        have hρpos : 0 < ρ := lt_trans ha hρgt
        have hdiff : 0 < ρ ^ 2 - a ^ 2 := by nlinarith
        have hsq_pos : 0 < Real.sqrt (ρ ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hdiff
        dsimp only
        rw [hderiv_cat ρ hρgt]
        have h1 : 1 + (a / Real.sqrt (ρ ^ 2 - a ^ 2)) ^ 2 = ρ ^ 2 / (ρ ^ 2 - a ^ 2) := by
          rw [div_pow, Real.sq_sqrt hdiff.le]; field_simp [hdiff.ne']; ring
        rw [h1, Real.sqrt_div (sq_nonneg ρ), Real.sqrt_sq hρpos.le]
        field_simp [hρpos.ne', hsq_pos.ne']
      exact ((hasDerivAt_const r a).congr_of_eventuallyEq hev).deriv
  · -- (3) Exact 2D helicoid
    intro c s t hc
    have hpos : 0 < s ^ 2 + c ^ 2 := by positivity
    have hs_pos : 0 < Real.sqrt (s ^ 2 + c ^ 2) := Real.sqrt_pos.mpr hpos
    have hds : ∀ u j, HasDerivAt (fun w => helicoid c w t j) (![Real.cos t, Real.sin t, 0] j) u := by
      intro u j; fin_cases j
      · simpa [helicoid] using (hasDerivAt_id' u).mul_const (Real.cos t)
      · simpa [helicoid] using (hasDerivAt_id' u).mul_const (Real.sin t)
      · simpa [helicoid] using hasDerivAt_const u (c * t)
    have hdt : ∀ v j, HasDerivAt (fun w => helicoid c s w j) (![-s * Real.sin v, s * Real.cos v, c] j) v := by
      intro v j; fin_cases j
      · exact ((Real.hasDerivAt_cos v).const_mul s).congr_deriv (by simp)
      · simpa [helicoid] using (Real.hasDerivAt_sin v).const_mul s
      · simpa [helicoid] using (hasDerivAt_id' v).const_mul c
    have hdss : ∀ j, deriv (deriv (fun u => helicoid c u t j)) s = 0 := fun j => by
      rw [show deriv (fun u => helicoid c u t j) = fun _ => ![Real.cos t, Real.sin t, 0] j from
        funext fun u => (hds u j).deriv, deriv_const]
    have hdtt : ∀ j, deriv (deriv (fun v => helicoid c s v j)) t = ![-s * Real.cos t, -s * Real.sin t, 0] j := by
      intro j
      rw [show deriv (fun v => helicoid c s v j) = fun v => ![-s * Real.sin v, s * Real.cos v, c] j from
        funext fun v => (hdt v j).deriv]
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        exact ((Real.hasDerivAt_sin t).const_mul (-s)).deriv.trans (by ring)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact ((Real.hasDerivAt_cos t).const_mul s).deriv.trans (by ring)
      · simp [deriv_const]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]; simp only [(hds s _).deriv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith [Real.sin_sq_add_cos_sq t]
    · rw [Fin.sum_univ_three]; simp only [(hdt t _).deriv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith [Real.sin_sq_add_cos_sq t]
    · rw [Fin.sum_univ_three]; simp only [(hds s _).deriv, (hdt t _).deriv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · rw [Fin.sum_univ_three]; simp only [helicoidN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hs_pos.ne']; rw [Real.sq_sqrt hpos.le]; nlinarith [Real.sin_sq_add_cos_sq t]
    · rw [Fin.sum_univ_three]; simp only [helicoidN, (hds s _).deriv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · rw [Fin.sum_univ_three]; simp only [helicoidN, (hdt t _).deriv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
      field_simp [hs_pos.ne']
      rw [show -Real.sin t ^ 2 + -Real.cos t ^ 2 + 1 = 1 - (Real.sin t ^ 2 + Real.cos t ^ 2) by ring, hsc]; ring
    · simp_rw [hdss]; simp
    · rw [Fin.sum_univ_three]; simp only [helicoidN, hdtt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · have hdts : ∀ j : Fin 3, deriv (fun u : ℝ => deriv (fun v : ℝ => helicoid c u v j) t) s =
          ![-Real.sin t, Real.cos t, 0] j := by
        intro j
        have h1 : ∀ u : ℝ, deriv (fun v : ℝ => helicoid c u v j) t = ![-u * Real.sin t, u * Real.cos t, c] j := by
          intro u; fin_cases j
          · simp only [Fin.zero_eta, Matrix.cons_val_zero]
            exact ((Real.hasDerivAt_cos t).const_mul u).deriv.trans (by ring)
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
            exact ((Real.hasDerivAt_sin t).const_mul u).deriv
          · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            exact ((hasDerivAt_id' t).const_mul c).deriv.trans (by ring)
        rw [show (fun u : ℝ => deriv (fun v : ℝ => helicoid c u v j) t) =
            fun u => ![-u * Real.sin t, u * Real.cos t, c] j from funext h1]
        fin_cases j
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          exact ((hasDerivAt_id' s).neg.mul_const (Real.sin t)).deriv.trans (by ring)
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact ((hasDerivAt_id' s).mul_const (Real.cos t)).deriv.trans (by ring)
        · simp [deriv_const]
      have hM : (∑ j : Fin 3, helicoidN c s t j * deriv (fun u : ℝ => deriv (fun v : ℝ => helicoid c u v j) t) s) =
          -c / Real.sqrt (s ^ 2 + c ^ 2) := by
        rw [Fin.sum_univ_three]
        simp only [helicoidN, hdts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp [hs_pos.ne']; linear_combination -c * Real.sin_sq_add_cos_sq t
      rw [hM, div_pow, neg_sq, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']
    · exact neg_neg_of_pos (div_pos (sq_pos_of_ne_zero hc) (sq_pos_of_pos hpos))
  · -- (4) Simons cone C_{k, k}
    intro k x t
    refine ⟨?_, ?_, ?_, by ring, ?_, ?_⟩
    · simp only [simonsF, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
    · constructor
      · intro h; ext a; cases a with
        | inl i => have := congrFun h (Sum.inl i); simp [simonsGrad] at this; exact this
        | inr j => have := congrFun h (Sum.inr j); simp [simonsGrad] at this; exact this
      · intro h; subst h; ext a; cases a <;> simp [simonsGrad]
    · simp only [Fintype.sum_sum_type, simonsGrad]
      have h1 : ∀ i : Fin k, (2 * x (Sum.inl i)) ^ 2 = 4 * x (Sum.inl i) ^ 2 := fun _ => by ring
      have h2 : ∀ j : Fin k, (-2 * x (Sum.inr j)) ^ 2 = 4 * x (Sum.inr j) ^ 2 := fun _ => by ring
      simp_rw [h1, h2, ← Finset.mul_sum]; ring
    · intro h0
      simp only [simonsHessQuad, simonsGrad, simonsF] at h0 ⊢
      have h1 : ∀ i : Fin k, 2 * (2 * x (Sum.inl i)) ^ 2 = 8 * x (Sum.inl i) ^ 2 := fun _ => by ring
      have h2 : ∀ j : Fin k, 2 * (-2 * x (Sum.inr j)) ^ 2 = 8 * x (Sum.inr j) ^ 2 := fun _ => by ring
      simp_rw [h1, h2, ← Finset.mul_sum]; linarith
    · intro hk
      have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      constructor
      · intro hineq
        by_contra hlt; push Not at hlt
        have hk3 : k = 2 ∨ k = 3 := by omega
        rcases hk3 with rfl | rfl <;> norm_num at hineq
      · intro hk4
        have hkr4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        nlinarith
  · -- (5) Monotonicity formula & cone volume
    intro n V α r1 r2 R
    refine ⟨?_, ?_⟩
    · intro hr1 hr12 _ hC1 hineq
      have hmono : MonotoneOn (fun r => V r / r ^ n) (Set.Icc r1 r2) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc r1 r2) ?_ ?_ ?_
        · exact hC1.continuousOn.div (continuousOn_pow n) fun r hr => pow_ne_zero n (by linarith [hr.1])
        · intro r hr
          have hr' : r ∈ Set.Ioo r1 r2 := by rwa [interior_Icc] at hr
          have hmem : r ∈ Set.Icc r1 r2 := ⟨hr'.1.le, hr'.2.le⟩
          have hdiff : DifferentiableAt ℝ V r := (hC1.differentiableOn (by norm_num) r hmem).differentiableAt (Icc_mem_nhds hr'.1 hr'.2)
          exact (hdiff.div (differentiableAt_pow n) (pow_ne_zero n (by linarith [hmem.1]))).differentiableWithinAt
        · intro r hr
          have hr' : r ∈ Set.Ioo r1 r2 := by rwa [interior_Icc] at hr
          have hmem : r ∈ Set.Icc r1 r2 := ⟨hr'.1.le, hr'.2.le⟩
          have hrpos : 0 < r := lt_trans hr1 hr'.1
          have hVhd : HasDerivAt V (deriv V r) r :=
            ((hC1.differentiableOn (by norm_num) r hmem).differentiableAt (Icc_mem_nhds hr'.1 hr'.2)).hasDerivAt
          have hq : HasDerivAt (fun x => V x / x ^ n)
              ((deriv V r * r ^ n - V r * ((n : ℝ) * r ^ (n - 1))) / (r ^ n) ^ 2) r :=
            hVhd.div (hasDerivAt_pow n r) (pow_ne_zero n hrpos.ne')
          rw [hq.deriv]
          have hnum : 0 ≤ deriv V r * r ^ n - V r * ((n : ℝ) * r ^ (n - 1)) := by
            cases n with
            | zero =>
              have h0 := hineq r hmem; simp only [Nat.cast_zero, zero_mul] at h0
              simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
              exact nonneg_of_mul_nonneg_right h0 hrpos
            | succ m =>
              have hpow : r ^ (m + 1) = r * r ^ m := pow_succ' r m
              simp only [Nat.add_sub_cancel, hpow]
              have := hineq r hmem
              nlinarith [pow_nonneg hrpos.le m]
          exact div_nonneg hnum (sq_nonneg _)
      exact hmono ⟨le_rfl, hr12⟩ ⟨hr12, le_rfl⟩ hr12
    · intro hn hR
      split_ifs with h0
      · subst h0; simp
      · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm h0)
        rw [intervalIntegral.integral_const_mul, integral_pow]
        have hn1 : (n - 1) + 1 = n := by omega
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [hn1, zero_pow (by omega : n ≠ 0), sub_zero]
        rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by exact_mod_cast hn1.symm]
        field_simp [hRpos.ne', hn_ne]
  · -- (6) Strict convexity of the area integrand
    intro n p q
    have hp_pos : 0 < areaInt n p := Real.sqrt_pos.mpr (by
      have : 0 ≤ ∑ i : Fin n, p i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _; linarith)
    have hq_pos : 0 < areaInt n q := Real.sqrt_pos.mpr (by
      have : 0 ≤ ∑ i : Fin n, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _; linarith)
    have hnum_eq : areaInt n p + (∑ i : Fin n, p i * (q i - p i)) / areaInt n p =
        (1 + ∑ i : Fin n, p i * q i) / areaInt n p := by
      have hsq : areaInt n p ^ 2 = 1 + ∑ i : Fin n, p i ^ 2 :=
        Real.sq_sqrt (by have : 0 ≤ ∑ i : Fin n, p i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _; linarith)
      field_simp [hp_pos.ne']
      rw [hsq, show (∑ i : Fin n, p i * (q i - p i)) = (∑ i : Fin n, p i * q i) - ∑ i : Fin n, p i ^ 2 by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring]
      ring
    have hlagrange : (1 + ∑ i : Fin n, p i * q i) ^ 2 + (∑ i : Fin n, (p i - q i) ^ 2) ≤
        (1 + ∑ i : Fin n, p i ^ 2) * (1 + ∑ i : Fin n, q i ^ 2) := by
      have hcs : (∑ i : Fin n, p i * q i) ^ 2 ≤ (∑ i : Fin n, p i ^ 2) * (∑ i : Fin n, q i ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q
      have hdiff : ∑ i : Fin n, (p i - q i) ^ 2 =
          (∑ i : Fin n, p i ^ 2) - 2 * (∑ i : Fin n, p i * q i) + ∑ i : Fin n, q i ^ 2 := by
        rw [Finset.sum_congr rfl fun i _ => sub_sq (p i) (q i)]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hsq_eq : (areaInt n p * areaInt n q) ^ 2 =
        (1 + ∑ i : Fin n, p i ^ 2) * (1 + ∑ i : Fin n, q i ^ 2) := by
      simp only [areaInt]
      rw [mul_pow, Real.sq_sqrt (by have : 0 ≤ ∑ i : Fin n, p i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _; linarith),
        Real.sq_sqrt (by have : 0 ≤ ∑ i : Fin n, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _; linarith)]
    refine ⟨?_, ?_⟩
    · rw [hnum_eq, div_le_iff₀ hp_pos]
      have hd_nn : 0 ≤ ∑ i : Fin n, (p i - q i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [mul_pos hp_pos hq_pos]
    · intro hne
      rw [hnum_eq, div_lt_iff₀ hp_pos]
      have hex : ∃ i : Fin n, p i ≠ q i := by
        by_contra h; push Not at h; exact hne (funext h)
      rcases hex with ⟨i, hi⟩
      have hd_pos : 0 < ∑ j : Fin n, (p j - q j) ^ 2 :=
        Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
      nlinarith [mul_pos hp_pos hq_pos]
