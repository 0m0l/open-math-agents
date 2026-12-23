import OMAStatements.S_mo_334791

/-!
Disproof of MathOverflow #334791:
The proposed expansion `‖D_N‖_{L^p(0,2π)} = c₀ N^(1 - 1/p) + c₁ N^(-1/p) + O(N^(-1 - 1/p))`
fails for `1 < p < 2`, in particular at `p = 201 / 200`.

Let `M = N + 1/2`. By symmetry and the identity `D_N(t) = sin(M t) / sin(t / 2)` on `(0, π]`,
  `‖D_N‖_p^p = (2^p / π) M^(p - 1) (I_p - ∫_{Mπ}^∞ |sin u|^p / u^p du)`
             `+ (1 / π) ∫_0^π |sin(M t)|^p (sin(t/2)^(-p) - (t/2)^(-p)) dt`,
where `I_p = ∫_0^∞ |sin u|^p / u^p du > 0`.
For `p = 201 / 200`:
- Pointwise on `(0, π/2]`, `0 ≤ sin(x)^(-p) - x^(-p) ≤ x^(2 - p) ≤ 2`, so the second term is in `[0, 2]`.
- On intervals `[(j - 1)π + π/6, (j - 1)π + 5π/6]` (`N + 2 ≤ j < 2^200 (N + 2)`), `|sin u| ≥ 1/2`,
  giving a tail lower bound exceeding `25 / 8 > 3` for all `N ≥ 4`.
- Thus `C_p M^(p - 1) - K₀ ≤ ‖D_N‖_p^p ≤ C_p M^(p - 1) - 1` for all `N ≥ 4`.
Any expansion `c₀ N^(1 - 1/p) + c₁ N^(-1/p) + O(N^(-1 - 1/p))` forces `c₀ = C_p^(1/p)` and
`‖D_N‖_p^p ≥ C_p N^(p - 1) - O(N^(p - 2))`, contradicting the `-1` constant deficit since `p - 2 < 0`.
-/

namespace OMA.Aux_mo_334791

open MeasureTheory Filter
open scoped Topology BigOperators

noncomputable abbrev p : ℝ := 201 / 200

lemma hp1 : (1 : ℝ) < p := by norm_num
lemma hp0 : (0 : ℝ) < p := by norm_num
lemma hp2 : p < 2 := by norm_num

noncomputable def M (N : ℕ) : ℝ := (N : ℝ) + 1 / 2

lemma hM_pos (N : ℕ) : 0 < M N := by unfold M; positivity

/-! ### 1. Elementary calculus inequalities -/

lemma cos_ge_one_sub_sq_div_two {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t => Real.cos t - 1 + t ^ 2 / 2
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact fun t _ => (by fun_prop : DifferentiableAt ℝ f t).differentiableWithinAt
    · intro t ht
      have hdt : HasDerivAt f (-Real.sin t + t) t := by
        have h1 : HasDerivAt (fun s => Real.cos s - 1) (-Real.sin t) t :=
          (Real.hasDerivAt_cos t).sub_const 1
        have h2 : HasDerivAt (fun s => s ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        exact h1.add h2
      rw [hdt.deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
      linarith [Real.sin_le ht0]
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, Real.cos_zero] at h0
  linarith

lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - t + t ^ 3 / 6
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact fun t _ => (by fun_prop : DifferentiableAt ℝ f t).differentiableWithinAt
    · intro t ht
      have hdt : HasDerivAt f (Real.cos t - 1 + t ^ 2 / 2) t := by
        have h1 : HasDerivAt (fun s => Real.sin s - s) (Real.cos t - 1) t :=
          (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
        have h2 : HasDerivAt (fun s => s ^ 3 / 6) (t ^ 2 / 2) t := by
          have hpow := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
          have heq : ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 = t ^ 2 / 2 := by push_cast; ring
          rwa [heq] at hpow
        exact h1.add h2
      rw [hdt.deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
      linarith [cos_ge_one_sub_sq_div_two ht0]
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, Real.sin_zero] at h0
  linarith

lemma sin_rpow_sub_rpow_bounds {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ Real.pi / 2) :
    0 ≤ Real.sin x ^ (-p) - x ^ (-p) ∧ Real.sin x ^ (-p) - x ^ (-p) ≤ 2 := by
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx0.le
  constructor
  · have h : x ^ (-p) ≤ Real.sin x ^ (-p) := by
      rw [Real.rpow_neg hx0.le, Real.rpow_neg hsin_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hsin_pos p)
        (Real.rpow_le_rpow hsin_pos.le hsin_le hp0.le)
    linarith
  · have hx_lt : x < 16 / 10 := by linarith [Real.pi_lt_d2]
    let u : ℝ := x ^ 2 / 6
    have hu0 : 0 ≤ u := by positivity
    have hu_le : u ≤ 1 / 2 := by
      dsimp [u]
      nlinarith
    have h1mu_pos : 0 < 1 - u := by linarith
    have h1mu_le : 1 - u ≤ 1 := by linarith
    have hsin_ge : x * (1 - u) ≤ Real.sin x := by
      have := sin_ge_sub_cube hx0.le
      dsimp [u]; linarith
    have hstep1 : Real.sin x ^ (-p) ≤ (x * (1 - u)) ^ (-p) := by
      rw [Real.rpow_neg hsin_pos.le, Real.rpow_neg (mul_pos hx0 h1mu_pos).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hx0 h1mu_pos) p)
        (Real.rpow_le_rpow (mul_pos hx0 h1mu_pos).le hsin_ge hp0.le)
    have hstep2 : (1 - u) ^ (-p) ≤ (1 - u) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge h1mu_pos h1mu_le (by linarith [hp2])
    have hstep3 : (1 - u) ^ (-2 : ℝ) ≤ 1 + 6 * u := by
      have hsq : (1 - u) ^ (-2 : ℝ) = ((1 - u) ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1mu_pos.le,
          Real.rpow_natCast]
      rw [hsq, inv_le_iff_one_le_mul₀ (by positivity)]
      have hpoly : (1 + 6 * u) * (1 - u) ^ 2 - 1 = u * (1 - 2 * u) * (4 - 3 * u) := by ring
      have hnn : 0 ≤ u * (1 - 2 * u) * (4 - 3 * u) :=
        mul_nonneg (mul_nonneg hu0 (by linarith)) (by linarith)
      linarith
    have hstep4 : Real.sin x ^ (-p) - x ^ (-p) ≤ x ^ (2 - p) := by
      rw [Real.mul_rpow hx0.le h1mu_pos.le] at hstep1
      have hxp_pos : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx0 (-p)
      have h6u : x ^ (-p) * (6 * u) = x ^ (2 - p) := by
        have h6 : 6 * u = x ^ (2 : ℝ) := by dsimp [u]; rw [Real.rpow_two]; ring
        rw [h6, ← Real.rpow_add hx0]
        congr 1; ring
      nlinarith
    have hstep5 : x ^ (2 - p) ≤ 2 := by
      calc x ^ (2 - p) ≤ (2 : ℝ) ^ (2 - p) :=
            Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by norm_num
    linarith

lemma one_sub_mul_le_rpow {x q : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hq : 1 ≤ q) :
    1 - q * x ≤ (1 - x) ^ q := by
  let f : ℝ → ℝ := fun t => (1 - t) ^ q - (1 - q * t)
  have hderiv : ∀ t ∈ Set.Ioo 0 x,
      HasDerivAt f (q * (1 - (1 - t) ^ (q - 1))) t := by
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hd1 := hsub.rpow_const (p := q) (Or.inl h1mt.ne')
    have hd2 : HasDerivAt (fun s : ℝ => 1 - q * s) (-q) t := by
      simpa using ((hasDerivAt_id t).const_mul q).const_sub (1 : ℝ)
    have hsub' := hd1.sub hd2
    have heq : (-1 : ℝ) * q * (1 - t) ^ (q - 1) - -q = q * (1 - (1 - t) ^ (q - 1)) := by ring
    rwa [heq] at hsub'
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl ?_
      linarith [ht.2]
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t ht).deriv]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hle1 : (1 - t) ^ (q - 1) ≤ 1 :=
        Real.rpow_le_one h1mt.le (by linarith [ht.1]) (by linarith)
      nlinarith
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  simp only [f, sub_zero, Real.one_rpow, mul_zero, sub_self] at h0
  linarith

lemma rpow_one_add_le {t α : ℝ} (ht : 0 ≤ t) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 + t) ^ α ≤ 1 + α * t := by
  let f : ℝ → ℝ := fun s => 1 + α * s - (1 + s) ^ α
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f (α * (1 - (1 + s) ^ (α - 1))) s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.out]
    have hd1 : HasDerivAt (fun u : ℝ => 1 + α * u) α s := by
      simpa using ((hasDerivAt_id s).const_mul α).const_add (1 : ℝ)
    have hadd : HasDerivAt (fun u : ℝ => 1 + u) 1 s := by
      simpa using (hasDerivAt_id s).const_add (1 : ℝ)
    have hd2 := hadd.rpow_const (p := α) (Or.inl h1s.ne')
    have hsub' := hd1.sub hd2
    have heq : α - 1 * α * (1 + s) ^ (α - 1) = α * (1 - (1 + s) ^ (α - 1)) := by ring
    rwa [heq] at hsub'
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · refine ContinuousOn.sub (by fun_prop) ?_
      refine ContinuousOn.rpow_const (by fun_prop) fun s hs => Or.inl ?_
      have : 0 ≤ s := hs
      linarith
    · intro s hs
      rw [interior_Ici] at hs
      exact (hderiv s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hderiv s hs).deriv]
      have h1s : 1 ≤ 1 + s := by linarith [hs.out]
      have hle1 : (1 + s) ^ (α - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1s (by linarith)
      nlinarith
  have h0 : f 0 ≤ f t := hmono (by simp) ht ht
  simp only [f, add_zero, mul_zero, Real.one_rpow, sub_self] at h0
  linarith

/-! ### 2. Dirichlet kernel trig identity and symmetry -/

lemma dirichletKernel_mul_sin (N : ℕ) (t : ℝ) :
    OMA.S_mo_334791.dirichletKernel N t * Real.sin (t / 2) = Real.sin (M N * t) := by
  unfold OMA.S_mo_334791.dirichletKernel M
  induction N with
  | zero => simp [div_eq_inv_mul]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hstep : 2 * Real.cos (((n + 1 : ℕ) : ℝ) * t) * Real.sin (t / 2) =
        Real.sin ((((n + 1 : ℕ) : ℝ) + 1 / 2) * t) - Real.sin (((n : ℝ) + 1 / 2) * t) := by
      have h := Real.sin_sub_sin ((((n + 1 : ℕ) : ℝ) + 1 / 2) * t) (((n : ℝ) + 1 / 2) * t)
      have ha : (((((n + 1 : ℕ) : ℝ) + 1 / 2) * t) - (((n : ℝ) + 1 / 2) * t)) / 2 = t / 2 := by
        push_cast; ring
      have hb : (((((n + 1 : ℕ) : ℝ) + 1 / 2) * t) + (((n : ℝ) + 1 / 2) * t)) / 2 =
          ((n + 1 : ℕ) : ℝ) * t := by
        push_cast; ring
      rw [ha, hb] at h
      linarith
    linarith

lemma dirichletKernel_two_pi_sub (N : ℕ) (t : ℝ) :
    OMA.S_mo_334791.dirichletKernel N (2 * Real.pi - t) =
      OMA.S_mo_334791.dirichletKernel N t := by
  unfold OMA.S_mo_334791.dirichletKernel
  congr 1; congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (k : ℝ) * (2 * Real.pi - t) = -(k : ℝ) * t + (k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.cos_add_int_mul_two_pi, neg_mul, Real.cos_neg]

lemma dirichletLpNorm_rpow_eq (N : ℕ) :
    OMA.S_mo_334791.dirichletLpNorm p N ^ p =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, |OMA.S_mo_334791.dirichletKernel N t| ^ p := by
  unfold OMA.S_mo_334791.dirichletLpNorm
  have hcont : Continuous (fun t => |OMA.S_mo_334791.dirichletKernel N t| ^ p) := by
    unfold OMA.S_mo_334791.dirichletKernel
    fun_prop (disch := positivity)
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), |OMA.S_mo_334791.dirichletKernel N t| ^ p :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => by positivity)
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hsym : ∫ t in Real.pi..(2 * Real.pi), |OMA.S_mo_334791.dirichletKernel N t| ^ p =
      ∫ t in (0 : ℝ)..Real.pi, |OMA.S_mo_334791.dirichletKernel N t| ^ p := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t => |OMA.S_mo_334791.dirichletKernel N t| ^ p) (2 * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
    have hsub1 : 2 * Real.pi - Real.pi = Real.pi := by ring
    have hsub2 : 2 * Real.pi - 0 = 2 * Real.pi := by ring
    rw [hsub1, hsub2] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [dirichletKernel_two_pi_sub]
  rw [← hsplit, hsym]
  ring

/-! ### 3. The reference integral `I_p` and decomposition -/

noncomputable def g (u : ℝ) : ℝ := |Real.sin u| ^ p / u ^ p

lemma g_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ g u := by
  unfold g; positivity

lemma g_le_one {u : ℝ} (hu : 0 < u) : g u ≤ 1 := by
  unfold g
  rw [div_le_one (Real.rpow_pos_of_pos hu p)]
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
  simpa [abs_of_pos hu] using (Real.abs_sin_le_abs (x := u))

lemma g_le_rpow_neg {u : ℝ} (hu : 0 < u) : g u ≤ u ^ (-p) := by
  unfold g
  rw [Real.rpow_neg hu.le, div_eq_mul_inv]
  have h1 : |Real.sin u| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg _) (Real.abs_sin_le_one u) hp0.le
  nlinarith [inv_nonneg.mpr (Real.rpow_nonneg hu.le p)]

lemma integrableOn_g_Ioi : IntegrableOn g (Set.Ioi 0) volume := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
    · intro hx; by_cases h : x ≤ 1; exact Or.inl ⟨hx, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hx, _⟩ | hx); exact hx; linarith
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.div ?_ ?_ (fun u hu => (Real.rpow_pos_of_pos hu.1 p).ne')
      · exact (Real.continuous_sin.abs.rpow_const fun _ => Or.inr hp0.le).continuousOn
      · exact ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl hu.1.ne'
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (g_nonneg hu.1.le)]
    exact g_le_one hu.1
  · have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.div ?_ ?_ (fun u hu => (Real.rpow_pos_of_pos (by linarith [hu.out]) p).ne')
      · exact (Real.continuous_sin.abs.rpow_const fun _ => Or.inr hp0.le).continuousOn
      · exact ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (by linarith [hu.out])
    have hint_rpow : IntegrableOn (fun u : ℝ => u ^ (-p)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    refine hint_rpow.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (g_nonneg (by linarith [hu.out]))]
    exact g_le_rpow_neg (by linarith [hu.out])

noncomputable def Ip : ℝ := ∫ u in Set.Ioi (0 : ℝ), g u
noncomputable def Cp : ℝ := (2 ^ p / Real.pi) * Ip

lemma Ip_pos : 0 < Ip := by
  let S := Set.Ioc (Real.pi / 6) (5 * Real.pi / 6)
  have hS_sub : S ⊆ Set.Ioi (0 : ℝ) := fun u hu => by
    show 0 < u; dsimp [S] at hu; linarith [hu.1, Real.pi_pos]
  have hpos_on : ∀ u ∈ S, (1 / (2 * Real.pi)) ^ p ≤ g u := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1, Real.pi_pos]
    have hsin : 1 / 2 ≤ Real.sin u := by
      by_cases hmid : u ≤ Real.pi / 2
      · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid hu.1.le
        simpa [Real.sin_pi_div_six] using this
      · have hpiu : Real.pi / 6 ≤ Real.pi - u := by linarith [hu.2]
        have hpiu2 : Real.pi - u ≤ Real.pi / 2 := by linarith
        have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hpiu2 hpiu
        simpa [Real.sin_pi_div_six, Real.sin_pi_sub] using this
    have hdiv : 1 / (2 * Real.pi) ≤ |Real.sin u| / u := by
      rw [abs_of_nonneg (by linarith), div_le_div_iff₀ (by positivity) hu0]
      nlinarith [hu.2, Real.pi_pos]
    calc (1 / (2 * Real.pi)) ^ p ≤ (|Real.sin u| / u) ^ p :=
          Real.rpow_le_rpow (by positivity) hdiv hp0.le
      _ = g u := by rw [Real.div_rpow (abs_nonneg _) hu0.le]; rfl
  have h1 : (∫ _ in S, ((1 / (2 * Real.pi)) ^ p : ℝ)) ≤ ∫ u in S, g u := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (integrableOn_g_Ioi.mono_set hS_sub) measurableSet_Ioc hpos_on
  have h2 : ∫ u in S, g u ≤ Ip := by
    refine setIntegral_mono_set integrableOn_g_Ioi ?_ (Eventually.of_forall hS_sub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact g_nonneg hu.out.le
  have hval : (∫ _ in S, ((1 / (2 * Real.pi)) ^ p : ℝ)) =
      (2 * Real.pi / 3) * (1 / (2 * Real.pi)) ^ p := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc]
    have hlen : 5 * Real.pi / 6 - Real.pi / 6 = 2 * Real.pi / 3 := by ring
    rw [hlen, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hpos_val : 0 < (2 * Real.pi / 3) * (1 / (2 * Real.pi)) ^ p := by positivity
  linarith

lemma Cp_pos : 0 < Cp := by unfold Cp; exact mul_pos (by positivity) Ip_pos

lemma decomposition_bounds (N : ℕ) :
    Cp * M N ^ (p - 1) - (2 ^ p / Real.pi) * M N ^ (p - 1) * (∫ u in Set.Ioi (M N * Real.pi), g u)
      ≤ OMA.S_mo_334791.dirichletLpNorm p N ^ p ∧
    OMA.S_mo_334791.dirichletLpNorm p N ^ p
      ≤ Cp * M N ^ (p - 1) - (2 ^ p / Real.pi) * M N ^ (p - 1) * (∫ u in Set.Ioi (M N * Real.pi), g u) + 2 := by
  rw [dirichletLpNorm_rpow_eq]
  let f1 : ℝ → ℝ := fun t => |Real.sin (M N * t)| ^ p / (t / 2) ^ p
  let f2 : ℝ → ℝ := fun t => |Real.sin (M N * t)| ^ p * (Real.sin (t / 2) ^ (-p) - (t / 2) ^ (-p))
  have hf1_int : IntervalIntegrable f1 volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    have hmeas : AEStronglyMeasurable f1 (volume.restrict (Set.Ioc 0 Real.pi)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.div ?_ ?_ (fun t ht => (Real.rpow_pos_of_pos (by linarith [ht.1]) p).ne')
      · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs.rpow_const
          fun _ => Or.inr hp0.le).continuousOn
      · exact ContinuousOn.rpow_const (continuousOn_id.div_const 2) fun t ht => Or.inl (by linarith [ht.1])
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (2 * M N) ^ p)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hnn : 0 ≤ f1 t := by dsimp [f1]; positivity
    rw [Real.norm_of_nonneg hnn]
    dsimp [f1]
    rw [← Real.div_rpow (abs_nonneg _) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
    rw [div_le_iff₀ (by positivity)]
    have hsin : |Real.sin (M N * t)| ≤ M N * t := by
      have hMt : 0 ≤ M N * t := mul_nonneg (hM_pos N).le ht0.le
      simpa [abs_of_nonneg hMt] using (Real.abs_sin_le_abs (x := M N * t))
    linarith
  have hf2_bounds : ∀ t ∈ Set.Ioc (0 : ℝ) Real.pi, 0 ≤ f2 t ∧ f2 t ≤ 2 := by
    intro t ht
    have hb := sin_rpow_sub_rpow_bounds (by linarith [ht.1] : 0 < t / 2) (by linarith [ht.2])
    have hs_le : |Real.sin (M N * t)| ^ p ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (Real.abs_sin_le_one _) hp0.le
    constructor
    · exact mul_nonneg (by positivity) hb.1
    · calc f2 t ≤ 1 * 2 := mul_le_mul hs_le hb.2 hb.1 zero_le_one
        _ = 2 := one_mul 2
  have hf2_int : IntervalIntegrable f2 volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    have hmeas : AEStronglyMeasurable f2 (volume.restrict (Set.Ioc 0 Real.pi)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.mul ?_ (ContinuousOn.sub ?_ ?_)
      · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs.rpow_const
          fun _ => Or.inr hp0.le).continuousOn
      · refine ContinuousOn.rpow_const (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn
          fun t ht => Or.inl ?_
        exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])).ne'
      · exact ContinuousOn.rpow_const (continuousOn_id.div_const 2) fun t ht => Or.inl (by linarith [ht.1])
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (2 : ℝ))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (hf2_bounds t ht).1]
    exact (hf2_bounds t ht).2
  have hsplit_eq : ∫ t in (0 : ℝ)..Real.pi, |OMA.S_mo_334791.dirichletKernel N t| ^ p =
      (∫ t in (0 : ℝ)..Real.pi, f1 t) + (∫ t in (0 : ℝ)..Real.pi, f2 t) := by
    rw [← intervalIntegral.integral_add hf1_int hf2_int]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hsin_pos : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    have hD : OMA.S_mo_334791.dirichletKernel N t = Real.sin (M N * t) / Real.sin (t / 2) := by
      rw [eq_div_iff hsin_pos.ne']
      exact dirichletKernel_mul_sin N t
    rw [hD, abs_div, abs_of_pos hsin_pos, Real.div_rpow (abs_nonneg _) hsin_pos.le]
    dsimp [f1, f2]
    rw [Real.rpow_neg hsin_pos.le, Real.rpow_neg (by linarith [ht.1] : (0 : ℝ) ≤ t / 2)]
    ring
  have hf2_int_bounds : 0 ≤ (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, f2 t ∧
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, f2 t ≤ 2 := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    have hlow : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) Real.pi, f2 t :=
      setIntegral_nonneg measurableSet_Ioc fun t ht => (hf2_bounds t ht).1
    have hhi : ∫ t in Set.Ioc (0 : ℝ) Real.pi, f2 t ≤ 2 * Real.pi := by
      have h := setIntegral_mono_on
        (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le |>.mp hf2_int)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (2 : ℝ)))
        measurableSet_Ioc fun t ht => (hf2_bounds t ht).2
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul] at h
      linarith
    constructor
    · positivity
    · rw [one_div, inv_mul_le_iff₀ Real.pi_pos]; linarith
  have hf1_eq : (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, f1 t =
      Cp * M N ^ (p - 1) - (2 ^ p / Real.pi) * M N ^ (p - 1) * ∫ u in Set.Ioi (M N * Real.pi), g u := by
    have hM0 : 0 < M N := hM_pos N
    have hcomp := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := Real.pi)
      (c := M N) hM0.ne'
    simp only [mul_zero] at hcomp
    have hscale : ∫ t in (0 : ℝ)..Real.pi, f1 t =
        (2 ^ p * M N ^ p) * ∫ t in (0 : ℝ)..Real.pi, g (M N * t) := by
      rw [← intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      dsimp [f1, g]
      rw [Real.div_rpow ht.1.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.mul_rpow hM0.le ht.1.le]
      have hMp : M N ^ p ≠ 0 := (Real.rpow_pos_of_pos hM0 p).ne'
      have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
      field_simp
    have hsub_int : ∫ u in (0 : ℝ)..(M N * Real.pi), g u =
        Ip - ∫ u in Set.Ioi (M N * Real.pi), g u := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (M N * Real.pi) ∪ Set.Ioi (M N * Real.pi) := by
        ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
        · intro hx; by_cases h : x ≤ M N * Real.pi; exact Or.inl ⟨hx, h⟩
          exact Or.inr (lt_of_not_ge h)
        · rintro (⟨hx, _⟩ | hx); exact hx; linarith [mul_pos hM0 Real.pi_pos]
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (M N * Real.pi)) (Set.Ioi (M N * Real.pi)) :=
        Set.Ioc_disjoint_Ioi_same
      have hIp : Ip = (∫ u in Set.Ioc (0 : ℝ) (M N * Real.pi), g u) +
          (∫ u in Set.Ioi (M N * Real.pi), g u) := by
        unfold Ip
        rw [hunion, setIntegral_union hdisj measurableSet_Ioi
          (integrableOn_g_Ioi.mono_set (by rw [hunion]; exact Set.subset_union_left))
          (integrableOn_g_Ioi.mono_set (by rw [hunion]; exact Set.subset_union_right))]
      linarith
    have hMpow : M N ^ p * (M N)⁻¹ = M N ^ (p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hM0, sub_eq_add_neg]
    rw [hscale, hcomp, smul_eq_mul, hsub_int]
    unfold Cp
    calc (1 / Real.pi) * (2 ^ p * M N ^ p * ((M N)⁻¹ * (Ip - ∫ u in Set.Ioi (M N * Real.pi), g u)))
        = (2 ^ p / Real.pi) * (M N ^ p * (M N)⁻¹) * (Ip - ∫ u in Set.Ioi (M N * Real.pi), g u) := by ring
      _ = (2 ^ p / Real.pi) * M N ^ (p - 1) * (Ip - ∫ u in Set.Ioi (M N * Real.pi), g u) := by rw [hMpow]
      _ = (2 ^ p / Real.pi) * Ip * M N ^ (p - 1) -
          (2 ^ p / Real.pi) * M N ^ (p - 1) * ∫ u in Set.Ioi (M N * Real.pi), g u := by ring
  rw [hsplit_eq, mul_add, hf1_eq]
  obtain ⟨hf2_lo, hf2_hi⟩ := hf2_int_bounds
  exact ⟨by linarith, by linarith⟩

/-! ### 4. Tail integral upper and lower bounds -/

lemma tail_upper_bound (N : ℕ) :
    (2 ^ p / Real.pi) * M N ^ (p - 1) * ∫ u in Set.Ioi (M N * Real.pi), g u ≤
      (2 ^ p / Real.pi) * Real.pi ^ (1 - p) / (p - 1) := by
  have hM0 : 0 < M N := hM_pos N
  have hMpi : 0 < M N * Real.pi := mul_pos hM0 Real.pi_pos
  have hint_g : IntegrableOn g (Set.Ioi (M N * Real.pi)) volume :=
    integrableOn_g_Ioi.mono_set (Set.Ioi_subset_Ioi hMpi.le)
  have hint_rpow : IntegrableOn (fun u : ℝ => u ^ (-p)) (Set.Ioi (M N * Real.pi)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hMpi
  have hle : ∫ u in Set.Ioi (M N * Real.pi), g u ≤ ∫ u in Set.Ioi (M N * Real.pi), u ^ (-p) :=
    setIntegral_mono_on hint_g hint_rpow measurableSet_Ioi fun u hu => g_le_rpow_neg (lt_trans hMpi hu)
  have heval : ∫ u in Set.Ioi (M N * Real.pi), u ^ (-p) = (M N * Real.pi) ^ (1 - p) / (p - 1) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hMpi]
    have h1 : -p + 1 = 1 - p := by ring
    rw [h1]; ring
  rw [heval, Real.mul_rpow hM0.le Real.pi_pos.le] at hle
  have hcancel : M N ^ (p - 1) * M N ^ (1 - p) = 1 := by
    rw [← Real.rpow_add hM0]
    norm_num
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2 ^ p / Real.pi) * M N ^ (p - 1))
  calc (2 ^ p / Real.pi) * M N ^ (p - 1) * ∫ u in Set.Ioi (M N * Real.pi), g u
      ≤ (2 ^ p / Real.pi) * M N ^ (p - 1) * (M N ^ (1 - p) * Real.pi ^ (1 - p) / (p - 1)) := hmul
    _ = (2 ^ p / Real.pi) * (M N ^ (p - 1) * M N ^ (1 - p)) * Real.pi ^ (1 - p) / (p - 1) := by ring
    _ = (2 ^ p / Real.pi) * Real.pi ^ (1 - p) / (p - 1) := by rw [hcancel, mul_one]

lemma tail_lower_bound {N : ℕ} (hN : 4 ≤ N) :
    3 ≤ (2 ^ p / Real.pi) * M N ^ (p - 1) * ∫ u in Set.Ioi (M N * Real.pi), g u := by
  have hM0 : 0 < M N := hM_pos N
  have hMpi : 0 < M N * Real.pi := mul_pos hM0 Real.pi_pos
  let L : ℕ := 2 ^ 200 * (N + 2)
  let I : ℕ → Set ℝ := fun j =>
    Set.Ioc (((j : ℝ) - 1) * Real.pi + Real.pi / 6) (((j : ℝ) - 1) * Real.pi + 5 * Real.pi / 6)
  let J : Finset ℕ := Finset.Ico (N + 2) L
  have hI_sub : ∀ j ∈ J, I j ⊆ Set.Ioi (M N * Real.pi) := by
    intro j hj u hu
    show M N * Real.pi < u
    have hjN : (N : ℝ) + 2 ≤ (j : ℝ) := by
      exact_mod_cast (Finset.mem_Ico.mp hj).1
    dsimp [M, I] at *
    nlinarith [hu.1, Real.pi_pos]
  have hI_disj : Set.PairwiseDisjoint (J : Set ℕ) I := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu₁ hu₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      nlinarith [hu₁.2, hu₂.1, Real.pi_pos]
    · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hlt
      nlinarith [hu₁.1, hu₂.2, Real.pi_pos]
  have hI_bound : ∀ j ∈ J, (2 / 3) * (2 : ℝ) ^ (-p) * Real.pi ^ (1 - p) * (j : ℝ) ^ (-p) ≤
      ∫ u in I j, g u := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      have : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      exact_mod_cast this
    have hpt : ∀ u ∈ I j, (1 / 2 : ℝ) ^ p * ((j : ℝ) * Real.pi) ^ (-p) ≤ g u := by
      intro u hu
      have hu0 : 0 < u := lt_trans hMpi (hI_sub j hj hu)
      let y : ℝ := u - ((j - 1 : ℕ) : ℝ) * Real.pi
      have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        have : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
        rw [Nat.cast_sub this, Nat.cast_one]
      have hy_lo : Real.pi / 6 ≤ y := by dsimp [y]; rw [hj1]; linarith [hu.1]
      have hy_hi : y ≤ 5 * Real.pi / 6 := by dsimp [y]; rw [hj1]; linarith [hu.2]
      have hsin_eq : |Real.sin u| = |Real.sin y| := by
        have hu_eq : u = y + ((j - 1 : ℕ) : ℤ) * Real.pi := by dsimp [y]; push_cast; ring
        rw [hu_eq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      have hsin_ge : 1 / 2 ≤ |Real.sin u| := by
        rw [hsin_eq]
        have hsy : 1 / 2 ≤ Real.sin y := by
          by_cases hmid : y ≤ Real.pi / 2
          · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid hy_lo
            simpa [Real.sin_pi_div_six] using this
          · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
              (by linarith) (by linarith : Real.pi / 6 ≤ Real.pi - y)
            simpa [Real.sin_pi_div_six, Real.sin_pi_sub] using this
        rw [abs_of_nonneg (by linarith)]
        exact hsy
      have hu_le : u ≤ (j : ℝ) * Real.pi := by nlinarith [hu.2, Real.pi_pos]
      have hurpow : ((j : ℝ) * Real.pi) ^ (-p) ≤ u ^ (-p) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hu0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hu0 p) (Real.rpow_le_rpow hu0.le hu_le hp0.le)
      have hsin_rpow : (1 / 2 : ℝ) ^ p ≤ |Real.sin u| ^ p :=
        Real.rpow_le_rpow (by norm_num) hsin_ge hp0.le
      have hg_eq : g u = |Real.sin u| ^ p * u ^ (-p) := by
        unfold g; rw [Real.rpow_neg hu0.le, div_eq_mul_inv]
      rw [hg_eq]
      exact mul_le_mul hsin_rpow hurpow (by positivity) (by positivity)
    have h1 : ∫ _ in I j, ((1 / 2 : ℝ) ^ p * ((j : ℝ) * Real.pi) ^ (-p)) ≤ ∫ u in I j, g u :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (integrableOn_g_Ioi.mono_set (fun u hu => lt_trans hMpi (hI_sub j hj hu)))
        measurableSet_Ioc hpt
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc] at h1
    have hlen : (((j : ℝ) - 1) * Real.pi + 5 * Real.pi / 6) -
        (((j : ℝ) - 1) * Real.pi + Real.pi / 6) = 2 * Real.pi / 3 := by ring
    rw [hlen, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h1
    have hrew : (2 * Real.pi / 3) * ((1 / 2 : ℝ) ^ p * ((j : ℝ) * Real.pi) ^ (-p)) =
        (2 / 3) * (2 : ℝ) ^ (-p) * Real.pi ^ (1 - p) * (j : ℝ) ^ (-p) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        Real.mul_rpow hj_pos.le Real.pi_pos.le]
      have hpi : Real.pi * Real.pi ^ (-p) = Real.pi ^ (1 - p) := by
        calc Real.pi * Real.pi ^ (-p) = Real.pi ^ (1 : ℝ) * Real.pi ^ (-p) := by rw [Real.rpow_one]
          _ = Real.pi ^ (1 - p) := by rw [← Real.rpow_add Real.pi_pos, sub_eq_add_neg]
      calc (2 * Real.pi / 3) * ((2 : ℝ) ^ (-p) * ((j : ℝ) ^ (-p) * Real.pi ^ (-p)))
          = (2 / 3) * (2 : ℝ) ^ (-p) * (Real.pi * Real.pi ^ (-p)) * (j : ℝ) ^ (-p) := by ring
        _ = (2 / 3) * (2 : ℝ) ^ (-p) * Real.pi ^ (1 - p) * (j : ℝ) ^ (-p) := by rw [hpi]
    linarith
  have hsum_tail : ∑ j ∈ J, ∫ u in I j, g u ≤ ∫ u in Set.Ioi (M N * Real.pi), g u := by
    have hunion_sub : (⋃ j ∈ J, I j) ⊆ Set.Ioi (M N * Real.pi) :=
      Set.iUnion₂_subset hI_sub
    have heq := integral_biUnion_finset J (fun _ _ => measurableSet_Ioc) hI_disj
      (fun j hj => integrableOn_g_Ioi.mono_set (fun u hu => lt_trans hMpi (hI_sub j hj hu)))
    rw [← heq]
    refine setIntegral_mono_set (integrableOn_g_Ioi.mono_set (Set.Ioi_subset_Ioi hMpi.le)) ?_
      (Eventually.of_forall hunion_sub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact g_nonneg (lt_trans hMpi hu).le
  have hsum_j : 100 * ((N + 2 : ℕ) : ℝ) ^ (1 - p) ≤ ∑ j ∈ J, (j : ℝ) ^ (-p) := by
    have hstep : ∀ j ∈ J, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), x ^ (-p) ≤ (j : ℝ) ^ (-p) := by
      intro j hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by
        have : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
        exact_mod_cast this
      have hle1 : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hint : IntervalIntegrable (fun x : ℝ => x ^ (-p)) volume (j : ℝ) ((j + 1 : ℕ) : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hle1]
        exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1])
      have hmono := intervalIntegral.integral_mono_on hle1 hint
        (intervalIntegrable_const (c := (j : ℝ) ^ (-p))) fun x hx => by
          rw [Real.rpow_neg (by linarith [hx.1]), Real.rpow_neg hj_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hj_pos p)
            (Real.rpow_le_rpow hj_pos.le hx.1 hp0.le)
      simpa [Nat.cast_add, Nat.cast_one] using hmono
    have htel : ∑ j ∈ J, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), x ^ (-p) =
        ∫ x in ((N + 2 : ℕ) : ℝ)..(L : ℝ), x ^ (-p) := by
      have hNL : N + 2 ≤ L := by
        dsimp [L]
        exact Nat.le_mul_of_pos_left (N + 2) (by positivity)
      have := intervalIntegral.sum_integral_adjacent_intervals_Ico hNL (μ := volume)
        (f := fun x : ℝ => x ^ (-p)) (a := fun k : ℕ => (k : ℝ)) fun k hk => by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            have : 1 ≤ k := by have := hk.1; omega
            exact_mod_cast this
          have hle1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hle1]
          exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1])
      exact this
    have heval : ∫ x in ((N + 2 : ℕ) : ℝ)..(L : ℝ), x ^ (-p) =
        100 * ((N + 2 : ℕ) : ℝ) ^ (1 - p) := by
      have hNL : ((N + 2 : ℕ) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (N + 2) (by positivity : 0 < 2 ^ 200)
      have h0not : (0 : ℝ) ∉ Set.uIcc ((N + 2 : ℕ) : ℝ) (L : ℝ) := by
        rw [Set.uIcc_of_le hNL]
        intro h; linarith [h.1, (by positivity : (0 : ℝ) < ((N + 2 : ℕ) : ℝ))]
      rw [integral_rpow (Or.inr ⟨by norm_num, h0not⟩)]
      have hL : (L : ℝ) ^ (-p + 1) = (1 / 2) * ((N + 2 : ℕ) : ℝ) ^ (1 - p) := by
        have hLcast : (L : ℝ) = ((2 : ℝ) ^ (200 : ℝ)) * ((N + 2 : ℕ) : ℝ) := by
          rw [show L = 2 ^ 200 * (N + 2) from rfl, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [show ((2 : ℝ) ^ (200 : ℕ)) = (2 : ℝ) ^ (200 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
        rw [hLcast, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
        have hexp : (200 : ℝ) * (-p + 1) = -1 := by norm_num
        rw [hexp, Real.rpow_neg_one, show -p + 1 = 1 - p by ring, one_div]
      rw [hL, show -p + 1 = 1 - p by ring]
      norm_num; ring
    calc 100 * ((N + 2 : ℕ) : ℝ) ^ (1 - p)
        = ∫ x in ((N + 2 : ℕ) : ℝ)..(L : ℝ), x ^ (-p) := heval.symm
      _ = ∑ j ∈ J, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), x ^ (-p) := htel.symm
      _ ≤ ∑ j ∈ J, (j : ℝ) ^ (-p) := Finset.sum_le_sum hstep
  have hcomb : (200 / 3) * (2 : ℝ) ^ (-p) * Real.pi ^ (1 - p) * ((N + 2 : ℕ) : ℝ) ^ (1 - p) ≤
      ∫ u in Set.Ioi (M N * Real.pi), g u := by
    have h1 : ∑ j ∈ J, (2 / 3) * (2 : ℝ) ^ (-p) * Real.pi ^ (1 - p) * (j : ℝ) ^ (-p) ≤
        ∑ j ∈ J, ∫ u in I j, g u := Finset.sum_le_sum hI_bound
    rw [← Finset.mul_sum] at h1
    have h2 : (2 / 3) * (2 : ℝ) ^ (-p) * Real.pi ^ (1 - p) * (100 * ((N + 2 : ℕ) : ℝ) ^ (1 - p)) ≤
        (2 / 3) * (2 : ℝ) ^ (-p) * Real.pi ^ (1 - p) * ∑ j ∈ J, (j : ℝ) ^ (-p) :=
      mul_le_mul_of_nonneg_left hsum_j (by positivity)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (2 ^ p / Real.pi) * M N ^ (p - 1))
  have h2cancel : (2 : ℝ) ^ p * (2 : ℝ) ^ (-p) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hpicancel : (Real.pi)⁻¹ * Real.pi ^ (1 - p) = Real.pi ^ (-p) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add Real.pi_pos]
    congr 1; ring
  have hMratio : M N ^ (p - 1) * ((N + 2 : ℕ) : ℝ) ^ (1 - p) =
      (M N / ((N + 2 : ℕ) : ℝ)) ^ (p - 1) := by
    rw [Real.div_rpow hM0.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), show -(p - 1) = 1 - p by ring]
  have hpi_lb : (1 / 16 : ℝ) ≤ Real.pi ^ (-p) := by
    rw [Real.rpow_neg Real.pi_pos.le, one_div]
    refine inv_anti₀ (Real.rpow_pos_of_pos Real.pi_pos p) ?_
    calc Real.pi ^ p ≤ (4 : ℝ) ^ p := Real.rpow_le_rpow Real.pi_pos.le Real.pi_lt_four.le hp0.le
      _ ≤ (4 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2.le
      _ = 16 := by norm_num
  have hratio_lb : (3 / 4 : ℝ) ≤ (M N / ((N + 2 : ℕ) : ℝ)) ^ (p - 1) := by
    have hge : (3 / 4 : ℝ) ≤ M N / ((N + 2 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hN' : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp [M]; push_cast; linarith
    have hle : M N / ((N + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      dsimp [M]; push_cast; linarith
    calc (3 / 4 : ℝ) = (3 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (3 / 4 : ℝ) ^ (p - 1) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ (M N / ((N + 2 : ℕ) : ℝ)) ^ (p - 1) :=
          Real.rpow_le_rpow (by norm_num) hge (by norm_num)
  have hprod_lb : (3 : ℝ) ≤ (200 / 3) * Real.pi ^ (-p) * (M N / ((N + 2 : ℕ) : ℝ)) ^ (p - 1) := by
    have h1 : (1 / 16 : ℝ) * (3 / 4) ≤ Real.pi ^ (-p) * (M N / ((N + 2 : ℕ) : ℝ)) ^ (p - 1) :=
      mul_le_mul hpi_lb hratio_lb (by norm_num) (by positivity)
    nlinarith
  calc (3 : ℝ)
      ≤ (200 / 3) * Real.pi ^ (-p) * (M N / ((N + 2 : ℕ) : ℝ)) ^ (p - 1) := hprod_lb
    _ = (2 ^ p / Real.pi) * M N ^ (p - 1) *
          ((200 / 3) * (2 : ℝ) ^ (-p) * Real.pi ^ (1 - p) * ((N + 2 : ℕ) : ℝ) ^ (1 - p)) := by
        rw [← hMratio, ← hpicancel]
        calc (200 / 3) * (Real.pi⁻¹ * Real.pi ^ (1 - p)) *
              (M N ^ (p - 1) * ((N + 2 : ℕ) : ℝ) ^ (1 - p))
            = (200 / 3) * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-p)) * (Real.pi⁻¹ * Real.pi ^ (1 - p)) *
              (M N ^ (p - 1) * ((N + 2 : ℕ) : ℝ) ^ (1 - p)) := by rw [h2cancel, mul_one]
          _ = _ := by ring
    _ ≤ (2 ^ p / Real.pi) * M N ^ (p - 1) * ∫ u in Set.Ioi (M N * Real.pi), g u := hmul

/-! ### 5. Final asymptotic contradiction -/

lemma disproof_aux : ¬ (type_of% @OMA.S_mo_334791.main) := by
  intro hmain
  obtain ⟨c0, c1, C, hev⟩ := hmain p hp1
  let K0 : ℝ := (2 ^ p / Real.pi) * Real.pi ^ (1 - p) / (p - 1)
  have hlower_p : ∀ N : ℕ, Cp * M N ^ (p - 1) - K0 ≤ OMA.S_mo_334791.dirichletLpNorm p N ^ p := by
    intro N
    have h1 := (decomposition_bounds N).1
    have h2 := tail_upper_bound N
    dsimp [K0]; linarith
  have hupper_p : ∀ N : ℕ, 4 ≤ N →
      OMA.S_mo_334791.dirichletLpNorm p N ^ p ≤ Cp * M N ^ (p - 1) - 1 := by
    intro N hN
    calc OMA.S_mo_334791.dirichletLpNorm p N ^ p
        ≤ Cp * M N ^ (p - 1) - (2 ^ p / Real.pi) * M N ^ (p - 1) *
            (∫ u in Set.Ioi (M N * Real.pi), g u) + 2 := (decomposition_bounds N).2
      _ ≤ Cp * M N ^ (p - 1) - 3 + 2 := by
            have h2 := tail_lower_bound hN
            exact add_le_add (sub_le_sub_left h2 _) le_rfl
      _ = Cp * M N ^ (p - 1) - 1 := by ring
  have hN_rpow_neg : ∀ {α : ℝ}, α < 0 →
      Tendsto (fun N : ℕ => (N : ℝ) ^ α) atTop (𝓝 0) := fun {α} hα =>
    ((tendsto_rpow_neg_atTop (by linarith : 0 < -α)).comp tendsto_natCast_atTop_atTop).congr
      (fun _ => by dsimp [Function.comp]; rw [neg_neg])
  -- Step 1: Identify c0 = Cp ^ (1 / p)
  have hc0 : c0 = Cp ^ (1 / p) := by
    have htend1 : Tendsto (fun N : ℕ => OMA.S_mo_334791.dirichletLpNorm p N / (N : ℝ) ^ (1 - 1 / p))
        atTop (𝓝 c0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using (hN_rpow_neg (by norm_num : (-1 : ℝ) < 0)).const_mul (|c1| + |C|))
      filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hNpow_pos : 0 < (N : ℝ) ^ (1 - 1 / p) := Real.rpow_pos_of_pos hNpos _
      rw [Real.norm_eq_abs, div_sub' hNpow_pos.ne', abs_div, abs_of_pos hNpow_pos,
        div_le_iff₀ hNpow_pos]
      have htri : |OMA.S_mo_334791.dirichletLpNorm p N - c0 * (N : ℝ) ^ (1 - 1 / p)| ≤
          |c1| * (N : ℝ) ^ (-1 / p) + |C| * (N : ℝ) ^ (-1 - 1 / p) := by
        have hsub : OMA.S_mo_334791.dirichletLpNorm p N - c0 * (N : ℝ) ^ (1 - 1 / p) =
            (OMA.S_mo_334791.dirichletLpNorm p N -
              (c0 * (N : ℝ) ^ (1 - 1 / p) + c1 * (N : ℝ) ^ (-1 / p))) +
            c1 * (N : ℝ) ^ (-1 / p) := by ring
        rw [hsub]
        have h1 := abs_add_le
          (OMA.S_mo_334791.dirichletLpNorm p N -
            (c0 * (N : ℝ) ^ (1 - 1 / p) + c1 * (N : ℝ) ^ (-1 / p)))
          (c1 * (N : ℝ) ^ (-1 / p))
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at h1
        have hC : C * (N : ℝ) ^ (-1 - 1 / p) ≤ |C| * (N : ℝ) ^ (-1 - 1 / p) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        linarith
      have hle_exp : (N : ℝ) ^ (-1 - 1 / p) ≤ (N : ℝ) ^ (-1 / p) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
      have hprod : (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (1 - 1 / p) = (N : ℝ) ^ (-1 / p) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      have hcomm : OMA.S_mo_334791.dirichletLpNorm p N - (N : ℝ) ^ (1 - 1 / p) * c0 =
          OMA.S_mo_334791.dirichletLpNorm p N - c0 * (N : ℝ) ^ (1 - 1 / p) := by ring
      rw [hcomm]
      calc |OMA.S_mo_334791.dirichletLpNorm p N - c0 * (N : ℝ) ^ (1 - 1 / p)|
          ≤ |c1| * (N : ℝ) ^ (-1 / p) + |C| * (N : ℝ) ^ (-1 / p) := by
            nlinarith [abs_nonneg C]
        _ = (|c1| + |C|) * ((N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (1 - 1 / p)) := by rw [hprod]; ring
        _ = (|c1| + |C|) * (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (1 - 1 / p) := by ring
    have htend2 : Tendsto (fun N : ℕ => OMA.S_mo_334791.dirichletLpNorm p N ^ p / (N : ℝ) ^ (p - 1))
        atTop (𝓝 Cp) := by
      have hMN : Tendsto (fun N : ℕ => (M N / (N : ℝ)) ^ (p - 1)) atTop (𝓝 1) := by
        have hratio : Tendsto (fun N : ℕ => M N / (N : ℝ)) atTop (𝓝 1) := by
          have heq : (fun N : ℕ => M N / (N : ℝ)) =ᶠ[atTop] fun N : ℕ => 1 + (1 / 2 : ℝ) * (N : ℝ) ^ (-1 : ℝ) := by
            filter_upwards [eventually_ge_atTop 1] with N hN1
            have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
            dsimp [M]; rw [Real.rpow_neg_one]; field_simp
          rw [tendsto_congr' heq]
          have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add
            ((hN_rpow_neg (by norm_num : (-1 : ℝ) < 0)).const_mul (1 / 2 : ℝ))
          simpa using hadd
        have hcomp := (Real.continuousAt_rpow_const 1 (p - 1) (Or.inl one_ne_zero)).tendsto.comp hratio
        simpa [Function.comp_def] using hcomp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun N : ℕ => Cp * (M N / (N : ℝ)) ^ (p - 1) - K0 * (N : ℝ) ^ (1 - p))
        (h := fun N : ℕ => Cp * (M N / (N : ℝ)) ^ (p - 1)) ?_ ?_ ?_ ?_
      · simpa using (hMN.const_mul Cp).sub ((hN_rpow_neg (by norm_num : 1 - p < 0)).const_mul K0)
      · simpa using hMN.const_mul Cp
      · filter_upwards [eventually_ge_atTop 1] with N hN1
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
        have hNpow_pos : 0 < (N : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hNpos _
        rw [le_div_iff₀ hNpow_pos]
        have h1 : (M N / (N : ℝ)) ^ (p - 1) * (N : ℝ) ^ (p - 1) = M N ^ (p - 1) := by
          rw [Real.div_rpow (hM_pos N).le hNpos.le, div_mul_cancel₀ _ hNpow_pos.ne']
        have h2 : (N : ℝ) ^ (1 - p) * (N : ℝ) ^ (p - 1) = 1 := by
          rw [← Real.rpow_add hNpos]; norm_num
        have heq : (Cp * (M N / (N : ℝ)) ^ (p - 1) - K0 * (N : ℝ) ^ (1 - p)) * (N : ℝ) ^ (p - 1) =
            Cp * M N ^ (p - 1) - K0 := by
          calc _ = Cp * ((M N / (N : ℝ)) ^ (p - 1) * (N : ℝ) ^ (p - 1)) -
              K0 * ((N : ℝ) ^ (1 - p) * (N : ℝ) ^ (p - 1)) := by ring
            _ = Cp * M N ^ (p - 1) - K0 := by rw [h1, h2, mul_one]
        rw [heq]
        exact hlower_p N
      · filter_upwards [eventually_ge_atTop 4] with N hN4
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have hNpow_pos : 0 < (N : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hNpos _
        rw [div_le_iff₀ hNpow_pos]
        have h1 : (M N / (N : ℝ)) ^ (p - 1) * (N : ℝ) ^ (p - 1) = M N ^ (p - 1) := by
          rw [Real.div_rpow (hM_pos N).le hNpos.le, div_mul_cancel₀ _ hNpow_pos.ne']
        rw [mul_assoc, h1]
        linarith [hupper_p N hN4]
    have htend3 : Tendsto (fun N : ℕ => OMA.S_mo_334791.dirichletLpNorm p N / (N : ℝ) ^ (1 - 1 / p))
        atTop (𝓝 (Cp ^ (1 / p))) := by
      have hcomp := (Real.continuousAt_rpow_const Cp (1 / p) (Or.inl Cp_pos.ne')).tendsto.comp htend2
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hDnn : 0 ≤ OMA.S_mo_334791.dirichletLpNorm p N := by
        unfold OMA.S_mo_334791.dirichletLpNorm
        exact Real.rpow_nonneg (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity)) _
      dsimp [Function.comp]
      rw [Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hDnn, mul_one_div_cancel hp0.ne', Real.rpow_one,
        ← Real.rpow_mul hNpos.le]
      congr 2; field_simp
    exact tendsto_nhds_unique htend1 htend3
  -- Step 2: Derive 1 ≤ D * N^(p - 2) for all large N
  have hc0_pos : 0 < c0 := hc0 ▸ Real.rpow_pos_of_pos Cp_pos _
  have hc0_rpow : c0 ^ p = Cp := by
    rw [hc0, ← Real.rpow_mul Cp_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  let B : ℝ := (|c1| + |C|) / c0
  have hB0 : 0 ≤ B := by positivity
  let D : ℝ := p * B * Cp + Cp * (p - 1) / 2
  have hev_contra : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ D * (N : ℝ) ^ (p - 2) := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * B)
    filter_upwards [hev, eventually_ge_atTop (max 4 N0)] with N hN hNge
    have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hNge
    have hN0' : N0 ≤ N := le_trans (le_max_right _ _) hNge
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hBN_lt : B / (N : ℝ) < 1 := by
      rw [div_lt_one hNpos]
      have : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0'
      linarith
    have hlb_norm : c0 * (N : ℝ) ^ (1 - 1 / p) * (1 - B / (N : ℝ)) ≤
        OMA.S_mo_334791.dirichletLpNorm p N := by
      have h1 := (abs_le.mp hN).1
      have hle_exp : (N : ℝ) ^ (-1 - 1 / p) ≤ (N : ℝ) ^ (-1 / p) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
      have hC_le : C * (N : ℝ) ^ (-1 - 1 / p) ≤ |C| * (N : ℝ) ^ (-1 / p) :=
        le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          (mul_le_mul_of_nonneg_left hle_exp (abs_nonneg C))
      have hc1_le : -c1 * (N : ℝ) ^ (-1 / p) ≤ |c1| * (N : ℝ) ^ (-1 / p) :=
        mul_le_mul_of_nonneg_right (neg_le_abs c1) (by positivity)
      have hpow : (N : ℝ) ^ (1 - 1 / p) / (N : ℝ) = (N : ℝ) ^ (-1 / p) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hNpos]
        congr 1; ring
      have hrew : c0 * (N : ℝ) ^ (1 - 1 / p) * (1 - B / (N : ℝ)) =
          c0 * (N : ℝ) ^ (1 - 1 / p) - (|c1| + |C|) * (N : ℝ) ^ (-1 / p) := by
        dsimp [B]
        calc c0 * (N : ℝ) ^ (1 - 1 / p) * (1 - (|c1| + |C|) / c0 / (N : ℝ))
            = c0 * (N : ℝ) ^ (1 - 1 / p) - (|c1| + |C|) * ((N : ℝ) ^ (1 - 1 / p) / (N : ℝ)) := by
              field_simp
          _ = c0 * (N : ℝ) ^ (1 - 1 / p) - (|c1| + |C|) * (N : ℝ) ^ (-1 / p) := by rw [hpow]
      linarith
    have hlb_p : Cp * (N : ℝ) ^ (p - 1) - p * B * Cp * (N : ℝ) ^ (p - 2) ≤
        OMA.S_mo_334791.dirichletLpNorm p N ^ p := by
      have hbase_nn : 0 ≤ c0 * (N : ℝ) ^ (1 - 1 / p) * (1 - B / (N : ℝ)) := by
        exact mul_nonneg (by positivity) (by linarith)
      have hpow_le := Real.rpow_le_rpow hbase_nn hlb_norm hp0.le
      rw [Real.mul_rpow (by positivity) (by linarith),
        Real.mul_rpow hc0_pos.le (by positivity), hc0_rpow,
        ← Real.rpow_mul hNpos.le] at hpow_le
      have hexp1 : (1 - 1 / p) * p = p - 1 := by field_simp
      rw [hexp1] at hpow_le
      have hbern := one_sub_mul_le_rpow (by positivity : 0 ≤ B / (N : ℝ)) hBN_lt hp1.le
      have hpow2 : (N : ℝ) ^ (p - 1) * (N : ℝ)⁻¹ = (N : ℝ) ^ (p - 2) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hNpos]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hbern
        (mul_nonneg Cp_pos.le (Real.rpow_nonneg hNpos.le (p - 1)))
      calc Cp * (N : ℝ) ^ (p - 1) - p * B * Cp * (N : ℝ) ^ (p - 2)
          = Cp * (N : ℝ) ^ (p - 1) * (1 - p * (B / (N : ℝ))) := by
            rw [← hpow2]; ring
        _ ≤ Cp * (N : ℝ) ^ (p - 1) * (1 - B / (N : ℝ)) ^ p := hmul
        _ ≤ OMA.S_mo_334791.dirichletLpNorm p N ^ p := hpow_le
    have hub_M : M N ^ (p - 1) ≤ (N : ℝ) ^ (p - 1) + ((p - 1) / 2) * (N : ℝ) ^ (p - 2) := by
      have hMeq : M N = (N : ℝ) * (1 + 1 / (2 * (N : ℝ))) := by dsimp [M]; field_simp
      rw [hMeq, Real.mul_rpow hNpos.le (by positivity)]
      have hconc := rpow_one_add_le (by positivity : 0 ≤ 1 / (2 * (N : ℝ))) (by norm_num : 0 ≤ p - 1)
        (by norm_num : p - 1 ≤ 1)
      have hmul := mul_le_mul_of_nonneg_left hconc (by positivity : 0 ≤ (N : ℝ) ^ (p - 1))
      have hpow2 : (N : ℝ) ^ (p - 1) * (N : ℝ)⁻¹ = (N : ℝ) ^ (p - 2) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hNpos]; congr 1; ring
      calc (N : ℝ) ^ (p - 1) * (1 + 1 / (2 * (N : ℝ))) ^ (p - 1)
          ≤ (N : ℝ) ^ (p - 1) * (1 + (p - 1) * (1 / (2 * (N : ℝ)))) := hmul
        _ = (N : ℝ) ^ (p - 1) + ((p - 1) / 2) * ((N : ℝ) ^ (p - 1) * (N : ℝ)⁻¹) := by ring
        _ = (N : ℝ) ^ (p - 1) + ((p - 1) / 2) * (N : ℝ) ^ (p - 2) := by rw [hpow2]
    have hub_p := hupper_p N hN4
    have hCpM : Cp * M N ^ (p - 1) ≤ Cp * (N : ℝ) ^ (p - 1) + Cp * (p - 1) / 2 * (N : ℝ) ^ (p - 2) := by
      have h := mul_le_mul_of_nonneg_left hub_M Cp_pos.le
      linarith
    have hD : D * (N : ℝ) ^ (p - 2) =
        p * B * Cp * (N : ℝ) ^ (p - 2) + Cp * (p - 1) / 2 * (N : ℝ) ^ (p - 2) := by
      dsimp [D]; ring
    have hcomb : Cp * (N : ℝ) ^ (p - 1) - p * B * Cp * (N : ℝ) ^ (p - 2) ≤
        Cp * (N : ℝ) ^ (p - 1) + Cp * (p - 1) / 2 * (N : ℝ) ^ (p - 2) - 1 :=
      le_trans (le_trans hlb_p hub_p) (sub_le_sub_right hCpM 1)
    rw [hD]
    linarith
  have htend0 : Tendsto (fun N : ℕ => D * (N : ℝ) ^ (p - 2)) atTop (𝓝 0) := by
    simpa using (hN_rpow_neg (by norm_num : p - 2 < 0)).const_mul D
  exact absurd (ge_of_tendsto htend0 hev_contra) (by norm_num)

end OMA.Aux_mo_334791

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334791.main) :=
  OMA.Aux_mo_334791.disproof_aux
