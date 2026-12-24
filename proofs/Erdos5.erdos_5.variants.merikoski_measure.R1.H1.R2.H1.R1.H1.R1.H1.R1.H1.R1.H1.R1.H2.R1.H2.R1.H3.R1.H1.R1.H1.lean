import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Landau's lemma without zero terms (discs 4, 2, 1), proved in three steps.
1. Factorization: the zeros of f in the closed disc of radius 2 are finite (compactness and the
   identity theorem). Strong induction on the total analytic order divides them out one at a
   time with dslope; the maximum modulus principle keeps |g z| <= e^M |g s0| on radius 4.
2. Zero-free case: a primitive F of g'/g on the disc of radius 2 is a logarithm of g/g(s0),
   so Re F <= M. Borel-Caratheodory bounds |F| <= 6M on radius 3/2, and the Cauchy estimate
   on a circle of radius 1/2 gives |g'/g (s)| <= 12M.
3. f'/f = sum 1/(s - rho) + g'/g, and Re 1/(s - rho) >= 0 because rho.re < s.re.
-/

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1

open Complex Metric

theorem landau_zero_free : ∃ C : ℝ, 0 < C ∧ ∀ (g : ℂ → ℂ) (s₀ : ℂ) (M : ℝ), 1 ≤ M →
    Differentiable ℂ g →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 2 → g z ≠ 0) →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 4 → ‖g z‖ ≤ Real.exp M * ‖g s₀‖) →
    ∀ s : ℂ, ‖s - s₀‖ ≤ 1 → (-(deriv g s / g s)).re ≤ C * M := by
  refine ⟨12, by norm_num, ?_⟩
  intro g s₀ M hM hg hne hbd s hs
  have hM0 : 0 < M := by linarith
  have hmemU : ∀ z ∈ ball s₀ 2, ‖z - s₀‖ < 2 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    exact hz
  have hgU : ∀ z ∈ ball s₀ 2, g z ≠ 0 := fun z hz => hne z (hmemU z hz).le
  have hdg : Differentiable ℂ (deriv g) := fun z => ((hg.analyticAt z).deriv).differentiableAt
  have hqd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s₀ 2) := fun z hz =>
    ((hdg z).div (hg z) (hgU z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := (hqd.isExactOn_ball).with_val_at s₀ 0
  have hu : ∀ z ∈ ball s₀ 2, HasDerivAt (fun w => g w * Complex.exp (-F w)) 0 z := by
    intro z hz
    have hgz := hgU z hz
    have h1 := (hg z).hasDerivAt
    have h2 := ((hF z hz).neg).cexp
    have h3 := h1.mul h2
    have h4 : HasDerivAt (fun w => g w * Complex.exp (-F w))
        (deriv g z * Complex.exp (-F z) +
          g z * (Complex.exp (-F z) * -(deriv g z / g z))) z :=
      h3.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun w => rfl))
    have hv : deriv g z * Complex.exp (-F z) +
        g z * (Complex.exp (-F z) * -(deriv g z / g z)) = 0 := by
      field_simp
      ring
    rw [hv] at h4
    exact h4
  have hs0U : s₀ ∈ ball s₀ 2 := mem_ball_self (by norm_num)
  have hconst : ∀ z ∈ ball s₀ 2, g z * Complex.exp (-F z) = g s₀ := by
    intro z hz
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ 2).isPreconnected
      (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by simpa using (hu w hw).deriv) hz hs0U
    simpa [hF0] using this
  have hg0 : 0 < ‖g s₀‖ := norm_pos_iff.mpr (hne s₀ (by simp))
  have hre : ∀ z ∈ ball s₀ 2, (F z).re ≤ M := by
    intro z hz
    have hgz : g z = g s₀ * Complex.exp (F z) := by
      rw [← hconst z hz, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hb := hbd z (by linarith [hmemU z hz])
    rw [hgz, norm_mul, Complex.norm_exp] at hb
    have hexp : Real.exp (F z).re ≤ Real.exp M := by nlinarith
    exact Real.exp_le_exp.mp hexp
  have hBC : ∀ z, ‖z - s₀‖ ≤ 3 / 2 → ‖F z‖ ≤ 6 * M := by
    intro z hz
    have hin : ∀ w ∈ ball (0 : ℂ) 2, s₀ + w ∈ ball s₀ 2 := by
      intro w hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [mem_ball, dist_zero_right] at hw
      exact hw
    have hhd : DifferentiableOn ℂ (fun w => F (s₀ + w)) (ball 0 2) := by
      intro w hw
      exact ((hF _ (hin w hw)).differentiableAt.comp w
        (differentiableAt_id.const_add s₀)).differentiableWithinAt
    have hmaps : Set.MapsTo (fun w => F (s₀ + w)) (ball 0 2) {z | z.re ≤ M} := by
      intro w hw
      exact hre _ (hin w hw)
    have hw : z - s₀ ∈ ball (0 : ℂ) 2 := by
      rw [mem_ball, dist_zero_right]
      linarith
    have h0 : (fun w => F (s₀ + w)) 0 = 0 := by simp [hF0]
    have key := Complex.borelCaratheodory_zero hM0 hhd hmaps (by norm_num) hw h0
    have e : s₀ + (z - s₀) = z := by ring
    simp only [e] at key
    have ht := norm_nonneg (z - s₀)
    calc ‖F z‖ ≤ 2 * M * ‖z - s₀‖ / (2 - ‖z - s₀‖) := key
      _ ≤ 6 * M := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hz hM0.le]
  have hsU : closedBall s (1 / 2) ⊆ ball s₀ 2 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm, ← sub_add_sub_cancel z s s₀]
    calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
      _ < 2 := by linarith
  have hFd : DifferentiableOn ℂ F (ball s₀ 2) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1 / 2)
    (hFd.diffContOnCl_ball hsU) (C := 6 * M) (fun z hz => hBC z (by
      rw [mem_sphere, dist_eq_norm] at hz
      rw [← sub_add_sub_cancel z s s₀]
      calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
        _ ≤ 3 / 2 := by linarith))
  have hsU' : s ∈ ball s₀ 2 := hsU (mem_closedBall_self (by norm_num))
  rw [(hF s hsU').deriv] at hcauchy
  have e6 : 6 * M / (1 / 2) = 12 * M := by ring
  rw [e6] at hcauchy
  rw [Complex.neg_re]
  linarith [neg_abs_le ((deriv g s / g s).re), Complex.abs_re_le_norm (deriv g s / g s)]


lemma factor' (f : ℂ → ℂ) (ρ : ℂ) (h : f ρ = 0) (z : ℂ) : f z = (z - ρ) * dslope f ρ z := by
  have := sub_smul_dslope f ρ z
  rw [h, sub_zero, smul_eq_mul] at this
  exact this.symm

lemma diff_dslope' (f : ℂ → ℂ) (ρ : ℂ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (dslope f ρ) := by
  intro z
  exact ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr
    hf.differentiableOn).differentiableAt Filter.univ_mem

lemma maxmod (f : ℂ → ℂ) (s₀ ρ : ℂ) (M : ℝ) (hf : Differentiable ℂ f)
    (hbd : ∀ z : ℂ, ‖z - s₀‖ ≤ 4 → ‖f z‖ ≤ Real.exp M * ‖f s₀‖)
    (hρ0 : f ρ = 0) (hρ2 : ‖ρ - s₀‖ ≤ 2) :
    ∀ z : ℂ, ‖z - s₀‖ ≤ 4 → ‖dslope f ρ z‖ ≤ Real.exp M * ‖dslope f ρ s₀‖ := by
  intro z hz
  have hfg := factor' f ρ hρ0
  have hgd := diff_dslope' f ρ hf
  have hs₀f := hfg s₀
  have hn0 : ‖f s₀‖ = ‖s₀ - ρ‖ * ‖dslope f ρ s₀‖ := by rw [hs₀f, norm_mul]
  have hsr : ‖s₀ - ρ‖ ≤ 2 := by rw [norm_sub_rev]; exact hρ2
  have h3 : ‖f s₀‖ ≤ 2 * ‖dslope f ρ s₀‖ := by
    rw [hn0]; exact mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
  have hE := (Real.exp_pos M).le
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball s₀ 4)
    Metric.isBounded_ball hgd.diffContOnCl ?_ ?_
  · rw [frontier_ball s₀ (by norm_num)]
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    have htri := norm_sub_le_norm_sub_add_norm_sub w ρ s₀
    have h2 : 2 ≤ ‖w - ρ‖ := by linarith
    have h1 : ‖w - ρ‖ * ‖dslope f ρ w‖ ≤ Real.exp M * ‖f s₀‖ := by
      rw [← norm_mul, ← hfg w]; exact hbd w hw.le
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (dslope f ρ w)),
      mul_le_mul_of_nonneg_left h3 hE]
  · rw [closure_ball s₀ (by norm_num), Metric.mem_closedBall, dist_eq_norm]
    exact hz

lemma ord_ne_top (f : ℂ → ℂ) (hf : Differentiable ℂ f) (s₀ : ℂ) (hf0 : f s₀ ≠ 0) (x : ℂ) :
    analyticOrderAt f x ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have h0 : analyticOrderAt f s₀ ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hf0)]
    exact ENat.zero_ne_top
  exact han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ s₀)
    (Set.mem_univ x) h0

lemma zeros_finite (f : ℂ → ℂ) (hf : Differentiable ℂ f) (s₀ : ℂ) (hf0 : f s₀ ≠ 0) :
    {z : ℂ | ‖z - s₀‖ ≤ 2 ∧ f z = 0}.Finite := by
  by_contra hinf
  have hK : IsCompact (Metric.closedBall s₀ 2) := isCompact_closedBall s₀ 2
  have hsub : {z : ℂ | ‖z - s₀‖ ≤ 2 ∧ f z = 0} ⊆ Metric.closedBall s₀ 2 := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hz.1
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
  have hfr : ∃ᶠ z in nhdsWithin x {x}ᶜ, f z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hx
    exact hx.mono fun z hz => hz.2
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ x) hfr
  exact hf0 (this (Set.mem_univ s₀))

lemma main_ind (s₀ : ℂ) (M : ℝ) (Z : Finset ℂ) : ∀ n : ℕ, ∀ f : ℂ → ℂ,
    Differentiable ℂ f → f s₀ ≠ 0 →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 4 → ‖f z‖ ≤ Real.exp M * ‖f s₀‖) →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 2 → f z = 0 → z ∈ Z) →
    ∑ x ∈ Z, analyticOrderNatAt f x = n →
    ∃ (L : List ℂ) (g : ℂ → ℂ), Differentiable ℂ g ∧
      (∀ z : ℂ, f z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
      (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 2) ∧
      (∀ z : ℂ, ‖z - s₀‖ ≤ 2 → g z ≠ 0) ∧
      (∀ z : ℂ, ‖z - s₀‖ ≤ 4 → ‖g z‖ ≤ Real.exp M * ‖g s₀‖) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf hf0 hbd hZ hn
  by_cases hex : ∃ ρ, ‖ρ - s₀‖ ≤ 2 ∧ f ρ = 0
  · obtain ⟨ρ, hρ2, hρ0⟩ := hex
    have hfg := factor' f ρ hρ0
    have hgd := diff_dslope' f ρ hf
    have hg0 : dslope f ρ s₀ ≠ 0 := by
      intro h; apply hf0; rw [hfg, h, mul_zero]
    have hgb := maxmod f s₀ ρ M hf hbd hρ0 hρ2
    have hgZ : ∀ z, ‖z - s₀‖ ≤ 2 → dslope f ρ z = 0 → z ∈ Z := fun z hz h0 =>
      hZ z hz (by rw [hfg, h0, mul_zero])
    have hρZ : ρ ∈ Z := hZ ρ hρ2 hρ0
    have hfun : f = (fun z => z - ρ) * dslope f ρ := funext fun z => hfg z
    have hlin_top : ∀ x, analyticOrderAt (fun z => z - ρ) x ≠ ⊤ := by
      intro x
      by_cases h : x = ρ
      · subst h; simp
      · simp [h]
    have hord : ∀ x, analyticOrderNatAt f x =
        analyticOrderNatAt (fun z => z - ρ) x + analyticOrderNatAt (dslope f ρ) x := by
      intro x
      have h := analyticOrderNatAt_mul (by fun_prop) (hgd.analyticAt x) (hlin_top x)
        (ord_ne_top _ hgd s₀ hg0 x)
      rw [← hfun] at h
      exact h
    have hlin : ∀ x, analyticOrderNatAt (fun z => z - ρ) x = if x = ρ then 1 else 0 := by
      intro x
      split_ifs with h
      · subst h; simp [analyticOrderNatAt]
      · simp [analyticOrderNatAt, h]
    have hsum : ∑ x ∈ Z, analyticOrderNatAt f x =
        1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by
      rw [Finset.sum_congr rfl (fun x _ => hord x), Finset.sum_add_distrib,
        Finset.sum_congr rfl (fun x _ => hlin x), Finset.sum_ite_eq' Z ρ (fun _ => 1)]
      simp [hρZ]
    obtain ⟨L, g', hg'd, hfg', hL, hne', hb'⟩ :=
      ih _ (by omega) (dslope f ρ) hgd hg0 hgb hgZ rfl
    refine ⟨ρ :: L, g', hg'd, ?_, ?_, hne', hb'⟩
    · intro z
      rw [hfg z, hfg' z]
      simp only [List.map_cons, List.prod_cons, mul_assoc]
    · intro r hr
      rcases List.mem_cons.mp hr with h | h
      · rw [h]; exact hρ2
      · exact hL r h
  · simp only [not_exists, not_and] at hex
    refine ⟨[], f, hf, fun z => by simp, fun r hr => by simp at hr,
      fun z hz => hex z hz, hbd⟩

theorem factorization : ∀ (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ), Differentiable ℂ f → f s₀ ≠ 0 →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 4 → ‖f z‖ ≤ Real.exp M * ‖f s₀‖) →
    ∃ (L : List ℂ) (g : ℂ → ℂ), Differentiable ℂ g ∧
      (∀ z : ℂ, f z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
      (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 2) ∧
      (∀ z : ℂ, ‖z - s₀‖ ≤ 2 → g z ≠ 0) ∧
      (∀ z : ℂ, ‖z - s₀‖ ≤ 4 → ‖g z‖ ≤ Real.exp M * ‖g s₀‖) := by
  intro f s₀ M hf hf0 hbd
  have hfin := zeros_finite f hf s₀ hf0
  exact main_ind s₀ M hfin.toFinset _ f hf hf0 hbd
    (fun z hz h0 => hfin.mem_toFinset.mpr ⟨hz, h0⟩) rfl

lemma one_div_re_pos {s ρ : ℂ} (h : ρ.re < s.re) : 0 ≤ (1 / (s - ρ)).re := by
  rw [one_div, Complex.inv_re]
  apply div_nonneg
  · rw [Complex.sub_re]; linarith
  · exact Complex.normSq_nonneg _

lemma key (g : ℂ → ℂ) (hg : Differentiable ℂ g) (s : ℂ) (hgs : g s ≠ 0) :
    ∀ L : List ℂ, (∀ ρ ∈ L, ρ.re < s.re) →
      Differentiable ℂ (fun z => (L.map (fun ρ => z - ρ)).prod * g z) ∧
      (L.map (fun ρ => s - ρ)).prod * g s ≠ 0 ∧
      (-(deriv (fun z => (L.map (fun ρ => z - ρ)).prod * g z) s /
          ((L.map (fun ρ => s - ρ)).prod * g s))).re ≤ (-(deriv g s / g s)).re := by
  intro L
  induction L with
  | nil =>
    intro _
    simp only [List.map_nil, List.prod_nil, one_mul]
    exact ⟨hg, hgs, le_rfl⟩
  | cons ρ L ih =>
    intro h
    have hρ : ρ.re < s.re := h ρ List.mem_cons_self
    obtain ⟨hd, hne, hle⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    set F : ℂ → ℂ := fun z => (L.map (fun ρ => z - ρ)).prod * g z with hF
    have hfun : (fun z => ((ρ :: L).map (fun ρ => z - ρ)).prod * g z) =
        fun z => (z - ρ) * F z := by
      funext z
      simp only [List.map_cons, List.prod_cons, hF, mul_assoc]
    have hval : ((ρ :: L).map (fun ρ => s - ρ)).prod * g s = (s - ρ) * F s := by
      simp only [List.map_cons, List.prod_cons, hF, mul_assoc]
    rw [hfun, hval]
    have hsρ : s - ρ ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      rw [Complex.sub_re, Complex.zero_re] at this
      linarith
    have hFs : F s ≠ 0 := hne
    have hD : HasDerivAt (fun z => (z - ρ) * F z) (1 * F s + (s - ρ) * deriv F s) s := by
      have := ((hasDerivAt_id s).sub_const ρ).mul (hd s).hasDerivAt
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => by
        simp only [Pi.mul_apply, id]))
    refine ⟨fun z => (((hasDerivAt_id z).sub_const ρ).mul (hd z).hasDerivAt).differentiableAt,
      mul_ne_zero hsρ hFs, ?_⟩
    rw [hD.deriv]
    have hsplit : (1 * F s + (s - ρ) * deriv F s) / ((s - ρ) * F s) =
        1 / (s - ρ) + deriv F s / F s := by
      field_simp
    rw [hsplit]
    have h1 := one_div_re_pos hρ
    have hle' : (-(deriv F s / F s)).re ≤ (-(deriv g s / g s)).re := hle
    simp only [neg_add, Complex.add_re, Complex.neg_re] at hle' ⊢
    linarith

theorem landau : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  obtain ⟨C, hC, hL⟩ := landau_zero_free
  refine ⟨C, hC, ?_⟩
  intro f s₀ M hM hf hf0 hbd s hs hfs hleft
  obtain ⟨L, g, hg, hfg, hL2, hgne, hgb⟩ := factorization f s₀ M hf hf0 hbd
  have hfeq : f = fun z => (L.map (fun ρ => z - ρ)).prod * g z := funext hfg
  have hzero : ∀ ρ ∈ L, f ρ = 0 := by
    intro ρ hρ
    rw [hfg]
    apply mul_eq_zero_of_left
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨ρ, hρ, sub_self ρ⟩
  have hre : ∀ ρ ∈ L, ρ.re < s.re := fun ρ hρ => hleft ρ (hzero ρ hρ) (hL2 ρ hρ)
  have hgs : g s ≠ 0 := by
    intro h
    apply hfs
    rw [hfg, h, mul_zero]
  obtain ⟨-, -, hle⟩ := key g hg s hgs L hre
  have hg' := hL g s₀ M hM hg hgne hgb s hs
  rw [hfeq]
  exact le_trans hle hg'

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.landau
