import OMAStatements.S_mo_478524
import Mathlib

open Complex Filter MeasureTheory OMA.S_mo_478524

private lemma hasDerivAt_ofReal_comp {g : ℝ → ℝ} {g' : ℝ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ => (g t : ℂ)) (g' : ℂ) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  refine ((Complex.continuous_ofReal.tendsto g').comp hg).congr fun h => ?_
  simp [Function.comp_apply, Complex.real_smul]

private lemma hasDerivAt_ofRealC (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x :=
  by simpa using hasDerivAt_ofReal_comp (hasDerivAt_id x)

private lemma hasDerivAt_cexp_lin (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x :=
    ((hasDerivAt_ofRealC x).const_mul c).congr_deriv (by ring)
  have h2 := ((Complex.hasDerivAt_exp (c * (x : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h1
  exact h2.congr_deriv (by simp)

private lemma hasDerivAt_cosh (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x :=
  Real.hasDerivAt_cosh x

private lemma hasDerivAt_sinh (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x :=
  Real.hasDerivAt_sinh x

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h : HasDerivAt (fun t => Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have hfun : (fun t => Real.sinh t / Real.cosh t) = Real.tanh := by
    ext t; exact (Real.tanh_eq_sinh_div_cosh t).symm
  rw [hfun] at h
  exact h.congr_deriv (by
    have hid := Real.cosh_sq_sub_sinh_sq x
    field_simp [hc]; linarith)

private lemma hasDerivAt_conj_comp {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ => starRingEnd ℂ (g t)) (starRingEnd ℂ g') x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  refine ((Complex.continuous_conj.tendsto g').comp hg).congr fun h => ?_
  simp [Function.comp_apply, Complex.real_smul, map_sub, map_mul]

private lemma deriv_conj_comp (g : ℝ → ℂ) (x : ℝ) :
    deriv (fun t : ℝ => starRingEnd ℂ (g t)) x = starRingEnd ℂ (deriv g x) := by
  by_cases hd : DifferentiableAt ℝ g x
  · exact (hasDerivAt_conj_comp hd.hasDerivAt).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun t : ℝ => starRingEnd ℂ (g t)) x := by
      intro hc; apply hd
      have h2 := (hasDerivAt_conj_comp hc.hasDerivAt).differentiableAt
      have heq : (fun t : ℝ => starRingEnd ℂ (starRingEnd ℂ (g t))) = g := by ext t; simp
      rwa [heq] at h2
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, map_zero]

private lemma deriv_mul_scale (g : ℝ → ℂ) (a x : ℝ) :
    deriv (fun t : ℝ => g (a * t)) x = (a : ℂ) * deriv g (a * x) := by
  by_cases ha : a = 0
  · subst ha; simp [deriv_const]
  · by_cases hd : DifferentiableAt ℝ g (a * x)
    · have h := hd.hasDerivAt.scomp x ((hasDerivAt_id x).const_mul a)
      exact h.deriv.trans (by simp [Complex.real_smul])
    · have hnd : ¬ DifferentiableAt ℝ (fun t : ℝ => g (a * t)) x := by
        intro hc; apply hd
        have hc_at : DifferentiableAt ℝ (fun t : ℝ => g (a * t)) (a⁻¹ * (a * x)) := by
          rwa [show a⁻¹ * (a * x) = x by field_simp [ha]]
        have hcomp : DifferentiableAt ℝ (fun s : ℝ => g (a * (a⁻¹ * s))) (a * x) :=
          hc_at.comp (a * x) (differentiableAt_id.const_mul a⁻¹)
        have heq : (fun s : ℝ => g (a * (a⁻¹ * s))) = g := by ext s; simp [ha]
        rwa [heq] at hcomp
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, mul_zero]

private lemma hasDerivAt_ptPsi (k x : ℝ) :
    HasDerivAt (ptPsi k)
      (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        (Complex.I * (k : ℂ) * ((Real.tanh x : ℂ) - Complex.I * (k : ℂ)) +
          ((1 / Real.cosh x ^ 2 : ℝ) : ℂ))) x := by
  have he := hasDerivAt_cexp_lin (Complex.I * (k : ℂ)) x
  have hu : HasDerivAt (fun t : ℝ => (Real.tanh t : ℂ) - Complex.I * (k : ℂ))
      ((1 / Real.cosh x ^ 2 : ℝ) : ℂ) x :=
    (hasDerivAt_ofReal_comp (hasDerivAt_tanh x)).sub_const (Complex.I * (k : ℂ))
  exact (he.mul hu).congr_deriv (by ring)

private lemma hasDerivAt_ptPsi_deriv (k x : ℝ) :
    HasDerivAt (deriv (ptPsi k))
      (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        ((ptPot x : ℂ) - (k : ℂ) ^ 2) * ((Real.tanh x : ℂ) - Complex.I * (k : ℂ))) x := by
  have hdeq : deriv (ptPsi k) = fun t : ℝ =>
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
        (Complex.I * (k : ℂ) * ((Real.tanh t : ℂ) - Complex.I * (k : ℂ)) +
          ((1 / Real.cosh t ^ 2 : ℝ) : ℂ)) :=
    funext fun t => (hasDerivAt_ptPsi k t).deriv
  rw [hdeq]
  have he := hasDerivAt_cexp_lin (Complex.I * (k : ℂ)) x
  have hsech : HasDerivAt (fun t : ℝ => 1 / Real.cosh t ^ 2)
      (-2 * Real.tanh x / Real.cosh x ^ 2) x := by
    have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hpow : HasDerivAt (fun t : ℝ => Real.cosh t ^ 2) (2 * Real.cosh x * Real.sinh x) x :=
      ((Real.hasDerivAt_cosh x).pow 2).congr_deriv (by ring)
    have h := (hasDerivAt_const x (1 : ℝ)).div hpow (pow_ne_zero 2 hc)
    exact h.congr_deriv (by rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc]; ring)
  have hinner : HasDerivAt (fun t : ℝ =>
      Complex.I * (k : ℂ) * ((Real.tanh t : ℂ) - Complex.I * (k : ℂ)) +
        ((1 / Real.cosh t ^ 2 : ℝ) : ℂ))
      (Complex.I * (k : ℂ) * ((1 / Real.cosh x ^ 2 : ℝ) : ℂ) +
        ((-2 * Real.tanh x / Real.cosh x ^ 2 : ℝ) : ℂ)) x := by
    have h1 := ((hasDerivAt_ofReal_comp (hasDerivAt_tanh x)).sub_const
      (Complex.I * (k : ℂ))).const_mul (Complex.I * (k : ℂ))
    have h2 := hasDerivAt_ofReal_comp hsech
    exact h1.add h2
  exact (he.mul hinner).congr_deriv (by
    simp only [ptPot, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_pow]
    ring_nf; rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]; ring)

private lemma hasDerivAt_ptBound (x : ℝ) :
    HasDerivAt ptBound (-Real.tanh x / Real.cosh x) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  exact ((Real.hasDerivAt_cosh x).inv hc).congr_deriv (by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc])

private lemma hasDerivAt_ptBound_deriv (x : ℝ) :
    HasDerivAt (deriv ptBound) ((1 + ptPot x) * ptBound x) x := by
  have hdeq : deriv ptBound = fun t => -Real.tanh t / Real.cosh t :=
    funext fun t => (hasDerivAt_ptBound t).deriv
  rw [hdeq]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  exact ((hasDerivAt_tanh x).neg.div (Real.hasDerivAt_cosh x) hc).congr_deriv (by
    simp only [ptPot, ptBound, Pi.neg_apply, Real.tanh_eq_sinh_div_cosh]
    have hid := Real.cosh_sq_sub_sinh_sq x
    field_simp [hc]; linarith)

private lemma abs_tanh_sub_one_le (x : ℝ) : |Real.tanh x - 1| ≤ 2 * Real.exp (-2 * x) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp x + Real.exp (-x) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have heq : (Real.exp x - Real.exp (-x)) / 2 / ((Real.exp x + Real.exp (-x)) / 2) - 1 =
      -(2 * Real.exp (-x)) / (Real.exp x + Real.exp (-x)) := by
    field_simp [hpos.ne']; ring
  rw [heq, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.exp (-x)), abs_of_pos hpos]
  rw [div_le_iff₀ hpos]
  calc 2 * Real.exp (-x)
      = 2 * Real.exp (-2 * x) * Real.exp x := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 2 * Real.exp (-2 * x) * (Real.exp x + Real.exp (-x)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)

private lemma abs_tanh_add_one_le (x : ℝ) : |Real.tanh x + 1| ≤ 2 * Real.exp (2 * x) := by
  have h := abs_tanh_sub_one_le (-x)
  rw [Real.tanh_neg, show -2 * -x = 2 * x by ring] at h
  rwa [show |-Real.tanh x - 1| = |Real.tanh x + 1| by rw [show -Real.tanh x - 1 = -(Real.tanh x + 1) by ring, abs_neg]] at h

theorem OMA.solution : type_of% @OMA.S_mo_478524.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Free plane wave
    intro n lam ω x hω
    have hnorm : ∀ y : Fin n → ℝ, ‖planeWave n lam ω y‖ = 1 := by
      intro y
      rw [planeWave, Complex.norm_exp]
      have hre : (Complex.I * (lam : ℂ) * ∑ j : Fin n, (ω j : ℂ) * (y j : ℂ)).re = 0 := by
        rw [show (∑ j : Fin n, (ω j : ℂ) * (y j : ℂ)) = ((∑ j : Fin n, ω j * y j : ℝ) : ℂ) by push_cast; rfl]
        simp
      rw [hre, Real.exp_zero]
    have hd1 : ∀ j : Fin n, pDerivC n j (planeWave n lam ω) =
        fun y => Complex.I * (lam : ℂ) * (ω j : ℂ) * planeWave n lam ω y := by
      intro j; ext y; rw [pDerivC]
      have hfun : (fun t : ℝ => planeWave n lam ω (Function.update y j t)) =
          fun t : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (∑ k ∈ Finset.univ.erase j, (ω k : ℂ) * (y k : ℂ))) *
            Complex.exp ((Complex.I * (lam : ℂ) * (ω j : ℂ)) * (t : ℂ)) := by
        ext t; rw [planeWave, ← Complex.exp_add]; congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
        have hsum : ∑ k ∈ Finset.univ.erase j, (ω k : ℂ) * ((Function.update y j t k : ℝ) : ℂ) =
            ∑ k ∈ Finset.univ.erase j, (ω k : ℂ) * (y k : ℂ) :=
          Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hsum]; ring
      rw [hfun, ((hasDerivAt_cexp_lin (Complex.I * (lam : ℂ) * (ω j : ℂ)) (y j)).const_mul _).deriv]
      have hback := congrFun hfun (y j)
      rw [Function.update_eq_self] at hback
      rw [hback]; ring
    refine ⟨?_, hnorm x⟩
    simp only [schrodOp, Complex.ofReal_zero, zero_mul, add_zero]
    have hd2 : ∀ j : Fin n, pDerivC n j (pDerivC n j (planeWave n lam ω)) x =
        (Complex.I * (lam : ℂ) * (ω j : ℂ)) ^ 2 * planeWave n lam ω x := by
      intro j; rw [hd1 j, pDerivC]
      have hc : deriv (fun t : ℝ => Complex.I * (lam : ℂ) * (ω j : ℂ) * planeWave n lam ω (Function.update x j t)) (x j) =
          Complex.I * (lam : ℂ) * (ω j : ℂ) * pDerivC n j (planeWave n lam ω) x := by
        exact deriv_const_mul_field (Complex.I * (lam : ℂ) * (ω j : ℂ))
      rw [hc, hd1 j]; ring
    simp_rw [hd2, ← Finset.sum_mul]
    have hsum : ∑ j : Fin n, (Complex.I * (lam : ℂ) * (ω j : ℂ)) ^ 2 = -((lam ^ 2 : ℝ) : ℂ) := by
      have : ∀ j : Fin n, (Complex.I * (lam : ℂ) * (ω j : ℂ)) ^ 2 = -((lam ^ 2 : ℝ) : ℂ) * ((ω j ^ 2 : ℝ) : ℂ) := by
        intro j; push_cast; ring_nf; rw [Complex.I_sq]; ring
      simp_rw [this, ← Finset.mul_sum]
      rw [show (∑ j : Fin n, ((ω j ^ 2 : ℝ) : ℂ)) = ((∑ j : Fin n, ω j ^ 2 : ℝ) : ℂ) by push_cast; rfl, hω]
      simp
    rw [hsum]; ring
  · -- (2) Translation invariance
    intro n q f x a
    have hp1 : ∀ j : Fin n, pDerivC n j (fun y => f (y + a)) = fun y => pDerivC n j f (y + a) := by
      intro j; ext y; simp only [pDerivC]
      have hfun : (fun t : ℝ => f (Function.update y j t + a)) =
          fun t : ℝ => f (Function.update (y + a) j (t + a j)) := by
        ext t; congr 1; ext k; by_cases hk : k = j
        · subst hk; simp
        · simp [Function.update_of_ne hk]
      rw [hfun]
      change deriv (fun t : ℝ => (fun s => f (Function.update (y + a) j s)) (t + a j)) (y j) =
        deriv (fun s => f (Function.update (y + a) j s)) (y j + a j)
      exact deriv_comp_add_const (fun s => f (Function.update (y + a) j s)) (a j) (y j)
    simp only [schrodOp]
    congr 1; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp1 j]
    have hfun : (fun t : ℝ => pDerivC n j f (Function.update x j t + a)) =
        fun t : ℝ => pDerivC n j f (Function.update (x + a) j (t + a j)) := by
      ext t; congr 1; ext k; by_cases hk : k = j
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    change deriv (fun t : ℝ => pDerivC n j f (Function.update x j t + a)) (x j) =
      deriv (fun s : ℝ => pDerivC n j f (Function.update (x + a) j s)) ((x + a) j)
    rw [hfun]
    exact deriv_comp_add_const (fun s => pDerivC n j f (Function.update (x + a) j s)) (a j) (x j)
  · -- (3) Complex conjugation symmetry
    intro n q f x
    have hp1 : ∀ j : Fin n, pDerivC n j (fun y => starRingEnd ℂ (f y)) =
        fun y => starRingEnd ℂ (pDerivC n j f y) := by
      intro j; ext y; exact deriv_conj_comp (fun t => f (Function.update y j t)) (y j)
    simp only [schrodOp, map_add, map_neg, map_sum, map_mul, Complex.conj_ofReal]
    congr 1; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp1 j]; exact deriv_conj_comp (fun t => pDerivC n j f (Function.update x j t)) (x j)
  · -- (4) Rescaling symmetry
    intro n q f x a
    have hp1 : ∀ j : Fin n, pDerivC n j (fun y => f (a • y)) =
        fun y => (a : ℂ) * pDerivC n j f (a • y) := by
      intro j; ext y; simp only [pDerivC]
      have hfun : (fun t : ℝ => f (a • Function.update y j t)) =
          fun t : ℝ => f (Function.update (a • y) j (a * t)) := by
        ext t; congr 1; ext k; by_cases hk : k = j
        · subst hk; simp
        · simp [Function.update_of_ne hk]
      rw [hfun]; exact deriv_mul_scale (fun s => f (Function.update (a • y) j s)) a (y j)
    simp only [schrodOp, Complex.ofReal_mul, Complex.ofReal_pow]
    have hd2 : ∀ j : Fin n, pDerivC n j (pDerivC n j (fun y => f (a • y))) x =
        (a : ℂ) ^ 2 * pDerivC n j (pDerivC n j f) (a • x) := by
      intro j; rw [hp1 j, pDerivC]
      rw [deriv_const_mul_field (a : ℂ)]
      have hfun : (fun t : ℝ => pDerivC n j f (a • Function.update x j t)) =
          fun t : ℝ => pDerivC n j f (Function.update (a • x) j (a * t)) := by
        ext t; congr 1; ext k; by_cases hk : k = j
        · subst hk; simp
        · simp [Function.update_of_ne hk]
      rw [hfun, deriv_mul_scale (fun s => pDerivC n j f (Function.update (a • x) j s)) a (x j)]
      simp only [pDerivC, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hd2, ← Finset.mul_sum]; ring
  · -- (5) 1D Wronskian constancy
    intro q E f g hf hg hfe hge x y
    have hfd : ∀ t, DifferentiableAt ℝ f t := fun t => (hf.differentiable (by norm_num)).differentiableAt
    have hgd : ∀ t, DifferentiableAt ℝ g t := fun t => (hg.differentiable (by norm_num)).differentiableAt
    have hf2 : ∀ t, DifferentiableAt ℝ (deriv f) t := fun t =>
      hf.differentiable_deriv_two.differentiableAt
    have hg2 : ∀ t, DifferentiableAt ℝ (deriv g) t := fun t =>
      hg.differentiable_deriv_two.differentiableAt
    have hwd : ∀ t, HasDerivAt (wronskian1D f g) 0 t := by
      intro t
      have h := ((hfd t).hasDerivAt.mul (hg2 t).hasDerivAt).sub ((hf2 t).hasDerivAt.mul (hgd t).hasDerivAt)
      exact h.congr_deriv (by
        have h1 : deriv (deriv f) t = (q t - E) * f t := by linear_combination -(hfe t)
        have h2 : deriv (deriv g) t = (q t - E) * g t := by linear_combination -(hge t)
        rw [h1, h2]; ring)
    exact is_const_of_deriv_eq_zero (fun t => (hwd t).differentiableAt) (fun t => (hwd t).deriv) x y
  · -- (6) Scattering probability conservation |R|^2 + |T|^2 = 1
    intro q k L R T f hk hL hf hfe hleft hright
    have hw_const : ∀ x y, wronskian1D f (fun t => starRingEnd ℂ (f t)) x =
        wronskian1D f (fun t => starRingEnd ℂ (f t)) y := by
      have hg : ContDiff ℝ 2 (fun t => starRingEnd ℂ (f t)) :=
        (Complex.conjCLE.contDiff (n := (2 : WithTop ℕ∞))).comp hf
      have hge : ∀ x, -deriv (deriv (fun t => starRingEnd ℂ (f t))) x +
          (q x : ℂ) * starRingEnd ℂ (f x) = ((k ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (f x) := by
        intro x
        have h1 : deriv (fun t => starRingEnd ℂ (f t)) = fun t => starRingEnd ℂ (deriv f t) :=
          funext fun t => deriv_conj_comp f t
        rw [h1, deriv_conj_comp (deriv f) x]
        have := congrArg (starRingEnd ℂ) (hfe x)
        simpa [map_add, map_neg, map_mul, Complex.conj_ofReal] using this
      intro x y
      have hfd : ∀ t, DifferentiableAt ℝ f t := fun t => (hf.differentiable (by norm_num)).differentiableAt
      have hgd : ∀ t, DifferentiableAt ℝ (fun s => starRingEnd ℂ (f s)) t :=
        fun t => (hg.differentiable (by norm_num)).differentiableAt
      have hf2 : ∀ t, DifferentiableAt ℝ (deriv f) t := fun t =>
        hf.differentiable_deriv_two.differentiableAt
      have hg2 : ∀ t, DifferentiableAt ℝ (deriv (fun s => starRingEnd ℂ (f s))) t := fun t =>
        hg.differentiable_deriv_two.differentiableAt
      have hwd : ∀ t, HasDerivAt (wronskian1D f (fun s => starRingEnd ℂ (f s))) 0 t := by
        intro t
        have h := ((hfd t).hasDerivAt.mul (hg2 t).hasDerivAt).sub ((hf2 t).hasDerivAt.mul (hgd t).hasDerivAt)
        exact h.congr_deriv (by
          have h1 : deriv (deriv f) t = ((q t : ℂ) - ((k ^ 2 : ℝ) : ℂ)) * f t := by linear_combination -(hfe t)
          have h2 : deriv (deriv (fun s => starRingEnd ℂ (f s))) t =
              ((q t : ℂ) - ((k ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ (f t) := by linear_combination -(hge t)
          rw [h1, h2]; ring)
      exact is_const_of_deriv_eq_zero (fun t => (hwd t).differentiableAt) (fun t => (hwd t).deriv) x y
    have hwl : wronskian1D f (fun t => starRingEnd ℂ (f t)) (-(L + 1)) =
        -2 * Complex.I * (k : ℂ) * (1 - ((‖R‖ ^ 2 : ℝ) : ℂ)) := by
      set x := -(L + 1)
      have hx : x < -L := by linarith
      have hev : f =ᶠ[nhds x] fun t =>
          Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) + R * Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ))) :=
        Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht => hleft t ht
      have hfx := hev.self_of_nhds
      have hdx : deriv f x = Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) -
          Complex.I * (k : ℂ) * R * Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) := by
        have h1 := (hasDerivAt_cexp_lin (Complex.I * (k : ℂ)) x).add
          ((hasDerivAt_cexp_lin (-(Complex.I * (k : ℂ))) x).const_mul R)
        have h1' : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) +
            R * Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ))))
            (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
              R * (-(Complex.I * (k : ℂ)) * Complex.exp (-(Complex.I * (k : ℂ)) * (x : ℂ)))) x :=
          h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp only [Pi.add_apply]; rw [neg_mul])
        rw [(h1'.congr_of_eventuallyEq hev).deriv, neg_mul]; ring
      rw [wronskian1D, deriv_conj_comp f x, hfx, hdx]
      have hconj_e : starRingEnd ℂ (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
          Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) := by
        rw [← Complex.exp_conj]; congr 1; simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
      have hconj_em : starRingEnd ℂ (Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))) =
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_conj]; congr 1; simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
      have hprod : Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) = 1 := by
        rw [← Complex.exp_add]; simp
      have hR : R * starRingEnd ℂ R = ((‖R‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
      simp only [map_add, map_sub, map_mul, hconj_e, hconj_em, Complex.conj_I, Complex.conj_ofReal]
      linear_combination (2 * Complex.I * (k : ℂ) * R * starRingEnd ℂ R - 2 * Complex.I * (k : ℂ)) * hprod +
        2 * Complex.I * (k : ℂ) * hR
    have hwr : wronskian1D f (fun t => starRingEnd ℂ (f t)) (L + 1) =
        -2 * Complex.I * (k : ℂ) * ((‖T‖ ^ 2 : ℝ) : ℂ) := by
      set x := L + 1
      have hx : L < x := by linarith
      have hev : f =ᶠ[nhds x] fun t => T * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => hright t ht
      have hfx := hev.self_of_nhds
      have hdx : deriv f x = T * (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) :=
        (((hasDerivAt_cexp_lin (Complex.I * (k : ℂ)) x).const_mul T).congr_of_eventuallyEq hev).deriv
      rw [wronskian1D, deriv_conj_comp f x, hfx, hdx]
      have hconj_e : starRingEnd ℂ (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
          Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) := by
        rw [← Complex.exp_conj]; congr 1; simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
      have hprod : Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) = 1 := by
        rw [← Complex.exp_add]; simp
      have hT : T * starRingEnd ℂ T = ((‖T‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
      simp only [map_mul, hconj_e, Complex.conj_I, Complex.conj_ofReal]
      linear_combination -2 * Complex.I * (k : ℂ) * T * starRingEnd ℂ T * hprod -
        2 * Complex.I * (k : ℂ) * hT
    have heq := hw_const (-(L + 1)) (L + 1)
    rw [hwl, hwr] at heq
    have hc_ne : (-2 * Complex.I * (k : ℂ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hk)
    have h1 : (1 - ((‖R‖ ^ 2 : ℝ) : ℂ)) = ((‖T‖ ^ 2 : ℝ) : ℂ) := mul_left_cancel₀ hc_ne heq
    have h2 : (1 : ℝ) - ‖R‖ ^ 2 = ‖T‖ ^ 2 := by exact_mod_cast h1
    linarith
  · -- (7) 1D outgoing Green kernel
    intro k hk
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have hpos_d : ∀ r : ℝ, 0 < r →
        deriv (green1D k) r = -(1 / 2 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) := by
      intro r hr
      have hev : green1D k =ᶠ[nhds r] fun t =>
          (Complex.I / (2 * (k : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht => by
          simp [green1D, abs_of_pos (Set.mem_Ioi.mp ht)]
      rw [(((hasDerivAt_cexp_lin (Complex.I * (k : ℂ)) r).const_mul
        (Complex.I / (2 * (k : ℂ)))).congr_of_eventuallyEq hev).deriv]
      field_simp [hkC]; rw [Complex.I_sq]
    have hneg_d : ∀ r : ℝ, r < 0 →
        deriv (green1D k) r = (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) := by
      intro r hr
      have hev : green1D k =ᶠ[nhds r] fun t =>
          (Complex.I / (2 * (k : ℂ))) * Complex.exp ((-(Complex.I * (k : ℂ))) * (t : ℂ)) :=
        Filter.eventually_of_mem (Iio_mem_nhds hr) fun t ht => by
          simp [green1D, abs_of_neg (Set.mem_Iio.mp ht)]
      rw [(((hasDerivAt_cexp_lin (-(Complex.I * (k : ℂ))) r).const_mul
        (Complex.I / (2 * (k : ℂ)))).congr_of_eventuallyEq hev).deriv]
      field_simp [hkC]; rw [Complex.I_sq]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r
      refine ⟨by simp [green1D, abs_neg], ?_⟩
      rw [green1D, norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (Complex.I * (k : ℂ) * ((|r| : ℝ) : ℂ)).re = 0 := by
        rw [show Complex.I * (k : ℂ) * ((|r| : ℝ) : ℂ) = Complex.I * ((k * |r| : ℝ) : ℂ) by push_cast; ring]
        simp
      rw [hre, Real.exp_zero, mul_one]
    · intro r hr
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · have hev : deriv (green1D k) =ᶠ[nhds r] fun t =>
            (1 / 2 : ℂ) * Complex.exp ((-(Complex.I * (k : ℂ))) * (t : ℂ)) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht => by rw [hneg_d t ht]; ring_nf
        rw [(((hasDerivAt_cexp_lin (-(Complex.I * (k : ℂ))) r).const_mul (1 / 2 : ℂ)).congr_of_eventuallyEq hev).deriv]
        rw [green1D, abs_of_neg hlt]
        field_simp [hkC]; push_cast
        rw [show Complex.I * (k : ℂ) * -(r : ℂ) = -(Complex.I * (k : ℂ) * (r : ℂ)) by ring]; ring
      · have hev : deriv (green1D k) =ᶠ[nhds r] fun t =>
            -(1 / 2 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht => hpos_d t ht
        rw [(((hasDerivAt_cexp_lin (Complex.I * (k : ℂ)) r).const_mul (-(1 / 2 : ℂ))).congr_of_eventuallyEq hev).deriv]
        rw [green1D, abs_of_pos hgt]
        field_simp [hkC]; push_cast; ring
    · have hcont : Tendsto (fun r : ℝ => -(1 / 2 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 2 : ℂ))) := by
        have hc : Continuous (fun r : ℝ => -(1 / 2 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact hcont.congr' (eventually_nhdsWithin_of_forall fun r hr => (hpos_d r hr).symm)
    · have hcont : Tendsto (fun r : ℝ => (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))))
          (nhdsWithin 0 (Set.Iio 0)) (nhds (1 / 2 : ℂ)) := by
        have hc : Continuous (fun r : ℝ => (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ)))) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact hcont.congr' (eventually_nhdsWithin_of_forall fun r hr => (hneg_d r hr).symm)
  · -- (8) Poschl-Teller reflectionless potential
    intro k
    have hode : ∀ x : ℝ, -deriv (deriv (ptPsi k)) x + (ptPot x : ℂ) * ptPsi k x =
        ((k ^ 2 : ℝ) : ℂ) * ptPsi k x := by
      intro x; rw [(hasDerivAt_ptPsi_deriv k x).deriv, ptPsi]; push_cast; ring
    have hd_ne : (1 - Complex.I * (k : ℂ)) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
    have hd_norm : ‖1 - Complex.I * (k : ℂ)‖ = Real.sqrt (1 + k ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      congr 1; simp
    have he_norm : ∀ x : ℝ, ‖Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
      intro x; rw [Complex.norm_exp]
      have hre : (Complex.I * (k : ℂ) * (x : ℂ)).re = 0 := by
        rw [show Complex.I * (k : ℂ) * (x : ℂ) = Complex.I * ((k * x : ℝ) : ℂ) by push_cast; ring]
        simp
      rw [hre, Real.exp_zero]
    have hbd_pos : ∀ x : ℝ, ‖ptPhi k x - Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ ≤
        2 / Real.sqrt (1 + k ^ 2) * Real.exp (-2 * x) := by
      intro x
      have heq : ptPhi k x - Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (((Real.tanh x - 1 : ℝ) : ℂ) / (1 - Complex.I * (k : ℂ))) := by
        rw [ptPhi, ptPsi]; field_simp [hd_ne]; push_cast; ring
      rw [heq, norm_mul, he_norm x, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, hd_norm]
      calc |Real.tanh x - 1| / Real.sqrt (1 + k ^ 2)
          ≤ (2 * Real.exp (-2 * x)) / Real.sqrt (1 + k ^ 2) :=
            div_le_div_of_nonneg_right (abs_tanh_sub_one_le x) (Real.sqrt_nonneg _)
        _ = 2 / Real.sqrt (1 + k ^ 2) * Real.exp (-2 * x) := by ring
    have hbd_neg : ∀ x : ℝ, ‖ptPhi k x - ptTrans k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ ≤
        2 / Real.sqrt (1 + k ^ 2) * Real.exp (2 * x) := by
      intro x
      have heq : ptPhi k x - ptTrans k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (((Real.tanh x + 1 : ℝ) : ℂ) / (1 - Complex.I * (k : ℂ))) := by
        rw [ptPhi, ptPsi, ptTrans]; field_simp [hd_ne]; push_cast; ring
      rw [heq, norm_mul, he_norm x, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, hd_norm]
      calc |Real.tanh x + 1| / Real.sqrt (1 + k ^ 2)
          ≤ (2 * Real.exp (2 * x)) / Real.sqrt (1 + k ^ 2) :=
            div_le_div_of_nonneg_right (abs_tanh_add_one_le x) (Real.sqrt_nonneg _)
        _ = 2 / Real.sqrt (1 + k ^ 2) * Real.exp (2 * x) := by ring
    refine ⟨hode, ?_, hbd_pos, ?_, ?_, hbd_neg, ?_⟩
    · intro x
      have h1 : deriv (ptPhi k) = fun t => deriv (ptPsi k) t / (1 - Complex.I * (k : ℂ)) := by
        ext t; exact deriv_div_const (1 - Complex.I * (k : ℂ))
      rw [h1, deriv_div_const (1 - Complex.I * (k : ℂ)), ptPhi]
      linear_combination hode x / (1 - Complex.I * (k : ℂ))
    · refine squeeze_zero (fun x => norm_nonneg _) hbd_pos ?_
      have ht : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
      simpa using ht.const_mul (2 / Real.sqrt (1 + k ^ 2))
    · rw [ptTrans, norm_div, norm_neg, hd_norm, Complex.norm_eq_sqrt_sq_add_sq]
      have hspos : 0 < Real.sqrt (1 + k ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [show ((1 + Complex.I * (k : ℂ)).re ^ 2 + (1 + Complex.I * (k : ℂ)).im ^ 2) = 1 + k ^ 2 by simp]
      exact div_self hspos.ne'
    · refine squeeze_zero (fun x => norm_nonneg _) hbd_neg ?_
      have ht : Tendsto (fun x : ℝ => Real.exp (2 * x)) atBot (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num))
      simpa using ht.const_mul (2 / Real.sqrt (1 + k ^ 2))
  · -- (9) Poschl-Teller bound state at E = -1
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine ⟨?_, inv_pos.mpr (Real.cosh_pos x), ?_⟩
      · rw [(hasDerivAt_ptBound_deriv x).deriv]; ring
      · rw [ptBound, Real.cosh_eq]
        have hpos : 0 < Real.exp x + Real.exp (-x) := add_pos (Real.exp_pos _) (Real.exp_pos _)
        rw [inv_div, div_le_iff₀ hpos]
        rcases le_or_gt 0 x with hx | hx
        · rw [abs_of_nonneg hx]
          calc (2 : ℝ) = 2 * Real.exp (-x) * Real.exp x := by
                rw [mul_assoc, ← Real.exp_add]; simp
            _ ≤ 2 * Real.exp (-x) * (Real.exp x + Real.exp (-x)) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)
        · rw [abs_of_neg hx, neg_neg]
          calc (2 : ℝ) = 2 * Real.exp x * Real.exp (-x) := by
                rw [mul_assoc, ← Real.exp_add]; simp
            _ ≤ 2 * Real.exp x * (Real.exp x + Real.exp (-x)) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) (by positivity)
    · have hint : ∀ R : ℝ, ∫ x in (-R)..R, ptBound x ^ 2 = 2 * Real.tanh R := by
        intro R
        have hd : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt Real.tanh (ptBound x ^ 2) x := fun x _ => by
          simpa [ptBound, inv_pow, one_div] using hasDerivAt_tanh x
        have hc : Continuous (fun x => ptBound x ^ 2) := by
          unfold ptBound; exact (Real.continuous_cosh.inv₀ fun x => (Real.cosh_pos x).ne').pow 2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable (-R) R), Real.tanh_neg]; ring
      simp_rw [hint]
      have ht : Tendsto Real.tanh atTop (nhds 1) := by
        have hfun : Real.tanh = fun x => (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
          ext x; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
          have hc : Real.exp x + Real.exp (-x) ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
          have h1 : Real.exp (-(x * 2)) * Real.exp x = Real.exp (-x) := by
            rw [← Real.exp_add]; congr 1; ring
          have h2 : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
          field_simp [hc, h2]
          rw [show -(x * 2) = -2 * x by ring]
          nlinarith [show Real.exp (-2 * x) * Real.exp x = Real.exp (-x) by rw [← Real.exp_add]; congr 1; ring]
        rw [hfun]
        have he : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
        have hlim : Tendsto (fun x : ℝ => (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x))) atTop (nhds ((1 - 0) / (1 + 0))) :=
          (tendsto_const_nhds (x := (1 : ℝ)).sub he).div
            (tendsto_const_nhds (x := (1 : ℝ)).add he) (by norm_num : (1 : ℝ) + 0 ≠ 0)
        simpa using hlim
      simpa using ht.const_mul 2
    · intro k
      have hF : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * (ptBound t : ℂ))
          (ptPsi k x * (ptBound x : ℂ)) x := by
        intro x
        have he := (hasDerivAt_cexp_lin (Complex.I * (k : ℂ)) x).neg
        have hb := hasDerivAt_ofReal_comp (hasDerivAt_ptBound x)
        exact (he.mul hb).congr_deriv (by
          simp only [ptPsi, ptBound, Pi.neg_apply, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_inv]
          ring)
      have hc : Continuous (fun x : ℝ => ptPsi k x * (ptBound x : ℂ)) := by
        have htanh_c : Continuous Real.tanh := by
          have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
          rw [this]; exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
        unfold ptPsi ptBound
        refine Continuous.mul ?_ ?_
        · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).mul
            ((Complex.continuous_ofReal.comp htanh_c).sub continuous_const)
        · exact Complex.continuous_ofReal.comp (Real.continuous_cosh.inv₀ fun x => (Real.cosh_pos x).ne')
      have hint : ∀ R : ℝ, ∫ x in (-R)..R, ptPsi k x * (ptBound x : ℂ) =
          Complex.exp (Complex.I * (k : ℂ) * ((-R : ℝ) : ℂ)) * (ptBound (-R) : ℂ) -
            Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) * (ptBound R : ℂ) := by
        intro R
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hc.intervalIntegrable (-R) R)]
        ring
      simp_rw [hint]
      have h0 : Tendsto (fun R : ℝ => Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) * (ptBound R : ℂ)) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun R => norm_nonneg _) (fun R => ?_)
          (by simpa [neg_one_mul] using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0))).const_mul 2)
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, ptBound, abs_of_pos (inv_pos.mpr (Real.cosh_pos R))]
        have hre : (Complex.I * (k : ℂ) * (R : ℂ)).re = 0 := by
          rw [show Complex.I * (k : ℂ) * (R : ℂ) = Complex.I * ((k * R : ℝ) : ℂ) by push_cast; ring]
          simp
        rw [hre, Real.exp_zero, one_mul, Real.cosh_eq]
        have hpos : 0 < Real.exp R + Real.exp (-R) := add_pos (Real.exp_pos _) (Real.exp_pos _)
        rw [inv_div, div_le_iff₀ hpos]
        have h1 : (2 : ℝ) = 2 * Real.exp (-R) * Real.exp R := by rw [mul_assoc, ← Real.exp_add]; simp
        have h2 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := Real.exp R) (Real.exp_pos (-R)).le) (by positivity : 0 ≤ 2 * Real.exp (-R))
        linarith
      have h0m : Tendsto (fun R : ℝ => Complex.exp (Complex.I * (k : ℂ) * ((-R : ℝ) : ℂ)) * (ptBound (-R) : ℂ)) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun R => norm_nonneg _) (fun R => ?_)
          (by simpa [neg_one_mul] using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0))).const_mul 2)
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, ptBound, abs_of_pos (inv_pos.mpr (Real.cosh_pos (-R)))]
        have hre : (Complex.I * (k : ℂ) * ((-R : ℝ) : ℂ)).re = 0 := by
          rw [show Complex.I * (k : ℂ) * ((-R : ℝ) : ℂ) = Complex.I * ((k * (-R) : ℝ) : ℂ) by push_cast; ring]
          simp
        rw [hre, Real.exp_zero, one_mul, Real.cosh_neg, Real.cosh_eq]
        have hpos : 0 < Real.exp R + Real.exp (-R) := add_pos (Real.exp_pos _) (Real.exp_pos _)
        rw [inv_div, div_le_iff₀ hpos]
        have h1 : (2 : ℝ) = 2 * Real.exp (-R) * Real.exp R := by rw [mul_assoc, ← Real.exp_add]; simp
        have h2 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := Real.exp R) (Real.exp_pos (-R)).le) (by positivity : 0 ≤ 2 * Real.exp (-R))
        linarith
      simpa using h0m.sub h0
