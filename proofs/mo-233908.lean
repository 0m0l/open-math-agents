import OMAStatements.S_mo_233908
import Mathlib

open OMA.S_mo_233908

private lemma lap2_log_normSq (x y : ℝ) (hpos : 0 < x ^ 2 + y ^ 2) :
    lap2 (fun a b => Real.log (a ^ 2 + b ^ 2)) x y = 0 := by
  have hd_x : ∀ a b : ℝ, 0 < a ^ 2 + b ^ 2 →
      HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + b ^ 2)) (2 * a / (a ^ 2 + b ^ 2)) a :=
    fun a b hab => (by simpa using (hasDerivAt_pow 2 a).add_const (b ^ 2) :
      HasDerivAt (fun t : ℝ => t ^ 2 + b ^ 2) (2 * a) a).log hab.ne'
  have hxx : deriv (fun s => deriv (fun t => Real.log (t ^ 2 + y ^ 2)) s) x =
      (2 * (x ^ 2 + y ^ 2) - 4 * x ^ 2) / (x ^ 2 + y ^ 2) ^ 2 := by
    have hopen : IsOpen {s : ℝ | 0 < s ^ 2 + y ^ 2} :=
      isOpen_lt continuous_const ((continuous_pow 2).add continuous_const)
    have hev : (fun s => deriv (fun t => Real.log (t ^ 2 + y ^ 2)) s) =ᶠ[nhds x]
        fun s => 2 * s / (s ^ 2 + y ^ 2) := by
      filter_upwards [hopen.mem_nhds hpos] with s hs; exact (hd_x s y hs).deriv
    have hnum : HasDerivAt (fun s : ℝ => (2 : ℝ) * s) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    have hden : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    rw [hev.deriv_eq, (hnum.fun_div hden hpos.ne').deriv]; ring
  have hyy : deriv (fun s => deriv (fun t => Real.log (x ^ 2 + t ^ 2)) s) y =
      (2 * (x ^ 2 + y ^ 2) - 4 * y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 := by
    have hopen : IsOpen {s : ℝ | 0 < s ^ 2 + x ^ 2} :=
      isOpen_lt continuous_const ((continuous_pow 2).add continuous_const)
    have hev : (fun s => deriv (fun t => Real.log (x ^ 2 + t ^ 2)) s) =ᶠ[nhds y]
        fun s => 2 * s / (s ^ 2 + x ^ 2) := by
      filter_upwards [hopen.mem_nhds (by linarith : 0 < y ^ 2 + x ^ 2)] with s hs
      have hfn : (fun t => Real.log (x ^ 2 + t ^ 2)) = fun t => Real.log (t ^ 2 + x ^ 2) :=
        funext fun t => by congr 1; ring
      rw [hfn]; exact (hd_x s x hs).deriv
    have hnum : HasDerivAt (fun s : ℝ => (2 : ℝ) * s) 2 y := by
      simpa using (hasDerivAt_id' y).const_mul (2 : ℝ)
    have hden : HasDerivAt (fun s : ℝ => s ^ 2 + x ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).add_const (x ^ 2)
    rw [hev.deriv_eq, (hnum.fun_div hden (by linarith)).deriv]; ring
  unfold lap2; rw [hxx, hyy]; field_simp [hpos.ne']; ring

private lemma deriv2_add_at {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (fun s => deriv (fun t => f t + g t) s) x =
      deriv (fun s => deriv f s) x + deriv (fun s => deriv g s) x := by
  have hfev : ∀ᶠ s in nhds x, DifferentiableAt ℝ f s :=
    (hf.eventually (by norm_num)).mono fun s hs => hs.differentiableAt (by norm_num)
  have hgev : ∀ᶠ s in nhds x, DifferentiableAt ℝ g s :=
    (hg.eventually (by norm_num)).mono fun s hs => hs.differentiableAt (by norm_num)
  have hev : (fun s => deriv (fun t => f t + g t) s) =ᶠ[nhds x] fun s => deriv f s + deriv g s := by
    filter_upwards [hfev, hgev] with s hs1 hs2
    exact deriv_add hs1 hs2
  have hd_diff : ∀ {u : ℝ → ℝ}, ContDiffAt ℝ 2 u x → DifferentiableAt ℝ (deriv u) x := fun {u} hu => by
    have h1 : ContDiffAt ℝ ((1 : ℕ) + 1) u x := hu
    obtain ⟨f', ⟨U, hU, hf'⟩, hcd1⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp h1
    have heq : deriv u =ᶠ[nhds x] fun s => f' s 1 := by
      filter_upwards [hU] with s hs
      exact (hf' s hs).hasDerivAt.deriv
    have hdiff_ev : DifferentiableAt ℝ (fun s => f' s 1) x :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
        (hcd1.differentiableAt (by norm_num))
    exact hdiff_ev.congr_of_eventuallyEq heq
  have hdf : DifferentiableAt ℝ (deriv f) x := hd_diff hf
  have hdg : DifferentiableAt ℝ (deriv g) x := hd_diff hg
  rw [hev.deriv_eq, (hdf.hasDerivAt.fun_add hdg.hasDerivAt).deriv]

theorem OMA.solution : type_of% @OMA.S_mo_233908.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Chern curvature of h = exp(-φ)
    intro φ x y _ _
    simp_rw [Real.log_exp]
    unfold lap2
    have hneg : ∀ (f : ℝ → ℝ) (z : ℝ),
        deriv (fun s => deriv (fun t => -f t) s) z = -deriv (fun s => deriv f s) z := fun f z => by
      have h1 : (fun s => deriv (fun t => -f t) s) = fun s => -deriv f s :=
        funext fun s => deriv.neg (f := f) (x := s)
      rw [h1]
      exact deriv.neg (f := deriv f) (x := z)
    rw [hneg (fun t => φ t y) x, hneg (fun t => φ x t) y]; ring
  · -- (2) Holomorphic gauge invariance under h ↦ |z|² h
    intro h x y hne hh hx hy
    have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    have hsplit_x : (fun t => Real.log ((t ^ 2 + y ^ 2) * h t y)) =ᶠ[nhds x]
        fun t => Real.log (t ^ 2 + y ^ 2) + Real.log (h t y) := by
      have h1 : ∀ᶠ t in nhds x, 0 < t ^ 2 + y ^ 2 :=
        (isOpen_lt continuous_const ((continuous_pow 2).add continuous_const)).mem_nhds hpos
      have h2 : ∀ᶠ t in nhds x, 0 < h t y := hx.continuousAt.eventually (lt_mem_nhds hh)
      filter_upwards [h1, h2] with t ht1 ht2
      exact Real.log_mul ht1.ne' ht2.ne'
    have hsplit_y : (fun t => Real.log ((x ^ 2 + t ^ 2) * h x t)) =ᶠ[nhds y]
        fun t => Real.log (x ^ 2 + t ^ 2) + Real.log (h x t) := by
      have h1 : ∀ᶠ t in nhds y, 0 < x ^ 2 + t ^ 2 :=
        (isOpen_lt continuous_const (continuous_const.add (continuous_pow 2))).mem_nhds hpos
      have h2 : ∀ᶠ t in nhds y, 0 < h x t := hy.continuousAt.eventually (lt_mem_nhds hh)
      filter_upwards [h1, h2] with t ht1 ht2
      exact Real.log_mul ht1.ne' ht2.ne'
    have hdx_eq : deriv (fun s => deriv (fun t => Real.log ((t ^ 2 + y ^ 2) * h t y)) s) x =
        deriv (fun s => deriv (fun t => Real.log (t ^ 2 + y ^ 2)) s) x +
        deriv (fun s => deriv (fun t => Real.log (h t y)) s) x := by
      have h1 : (fun s => deriv (fun t => Real.log ((t ^ 2 + y ^ 2) * h t y)) s) =ᶠ[nhds x]
          fun s => deriv (fun t => Real.log (t ^ 2 + y ^ 2) + Real.log (h t y)) s :=
        hsplit_x.eventuallyEq_nhds.mono fun s hs => hs.deriv_eq
      rw [h1.deriv_eq]
      exact deriv2_add_at
        ((contDiffAt_id.pow 2 |>.add contDiffAt_const).log hpos.ne')
        (hx.log hh.ne')
    have hdy_eq : deriv (fun s => deriv (fun t => Real.log ((x ^ 2 + t ^ 2) * h x t)) s) y =
        deriv (fun s => deriv (fun t => Real.log (x ^ 2 + t ^ 2)) s) y +
        deriv (fun s => deriv (fun t => Real.log (h x t)) s) y := by
      have h1 : (fun s => deriv (fun t => Real.log ((x ^ 2 + t ^ 2) * h x t)) s) =ᶠ[nhds y]
          fun s => deriv (fun t => Real.log (x ^ 2 + t ^ 2) + Real.log (h x t)) s :=
        hsplit_y.eventuallyEq_nhds.mono fun s hs => hs.deriv_eq
      rw [h1.deriv_eq]
      exact deriv2_add_at
        ((contDiffAt_const.add (contDiffAt_id.pow 2)).log hpos.ne')
        (hy.log hh.ne')
    have hlap0 := lap2_log_normSq x y hpos
    unfold lap2 at hlap0 ⊢
    rw [hdx_eq, hdy_eq]; linarith
  · -- (3) Bergman/pushforward curvature positivity and strictness criterion
    intro m w a t hm hw
    dsimp only
    have hpos : ∀ s : ℝ, 0 < bergMetric m w a s := fun s =>
      Finset.sum_pos (fun j _ => mul_pos (hw j) (Real.exp_pos _)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hd1_fn : ∀ s : ℝ, HasDerivAt (bergMetric m w a)
        (∑ j : Fin m, w j * a j * Real.exp (a j * s)) s := fun s => by
      unfold bergMetric
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hin : HasDerivAt (fun x : ℝ => a j * x) (a j) s := by
        simpa using (hasDerivAt_id' s).const_mul (a j)
      have h := hin.exp.const_mul (w j)
      have hv : w j * (Real.exp (a j * s) * a j) = w j * a j * Real.exp (a j * s) := by ring
      rwa [hv] at h
    have hd2 : HasDerivAt (fun s => ∑ j : Fin m, w j * a j * Real.exp (a j * s))
        (∑ j : Fin m, w j * (a j) ^ 2 * Real.exp (a j * t)) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hin : HasDerivAt (fun x : ℝ => a j * x) (a j) t := by
        simpa using (hasDerivAt_id' t).const_mul (a j)
      have h := hin.exp.const_mul (w j * a j)
      have hv : w j * a j * (Real.exp (a j * t) * a j) = w j * (a j) ^ 2 * Real.exp (a j * t) := by ring
      rwa [hv] at h
    have hlog_d1 : deriv (fun s => Real.log (bergMetric m w a s)) =
        fun s => (∑ j : Fin m, w j * a j * Real.exp (a j * s)) / bergMetric m w a s :=
      funext fun s => ((hd1_fn s).log (hpos s).ne').deriv
    have hlog_d2 : deriv (deriv (fun s => Real.log (bergMetric m w a s))) t =
        ((∑ j : Fin m, w j * (a j) ^ 2 * Real.exp (a j * t)) * bergMetric m w a t -
          (∑ j : Fin m, w j * a j * Real.exp (a j * t)) ^ 2) / (bergMetric m w a t) ^ 2 := by
      rw [hlog_d1]
      have hq := hd2.fun_div (hd1_fn t) (hpos t).ne'
      have hv : ((∑ j : Fin m, w j * (a j) ^ 2 * Real.exp (a j * t)) * bergMetric m w a t -
          (∑ j : Fin m, w j * a j * Real.exp (a j * t)) * (∑ j : Fin m, w j * a j * Real.exp (a j * t))) /
          (bergMetric m w a t) ^ 2 =
          ((∑ j : Fin m, w j * (a j) ^ 2 * Real.exp (a j * t)) * bergMetric m w a t -
          (∑ j : Fin m, w j * a j * Real.exp (a j * t)) ^ 2) / (bergMetric m w a t) ^ 2 := by ring
      exact (hv ▸ hq).deriv
    set p : Fin m → ℝ := fun j => w j * Real.exp (a j * t)
    have hp_pos : ∀ j, 0 < p j := fun j => mul_pos (hw j) (Real.exp_pos _)
    have hlag : 2 * ((∑ j : Fin m, p j * (a j) ^ 2) * (∑ j : Fin m, p j) -
        (∑ j : Fin m, p j * a j) ^ 2) =
        ∑ i : Fin m, ∑ j : Fin m, p i * p j * (a i - a j) ^ 2 := by
      have hsub : ∀ i j : Fin m, p i * p j * (a i - a j) ^ 2 =
          (p i * (a i) ^ 2) * p j - 2 * ((p i * a i) * (p j * a j)) + p i * (p j * (a j) ^ 2) :=
        fun i j => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hnum_eq : (∑ j : Fin m, w j * (a j) ^ 2 * Real.exp (a j * t)) * bergMetric m w a t -
        (∑ j : Fin m, w j * a j * Real.exp (a j * t)) ^ 2 =
        (∑ j : Fin m, p j * (a j) ^ 2) * (∑ j : Fin m, p j) - (∑ j : Fin m, p j * a j) ^ 2 := by
      unfold bergMetric; congr 1
      · congr 1; exact Finset.sum_congr rfl fun j _ => by dsimp only [p]; ring
      · congr 1; exact Finset.sum_congr rfl fun j _ => by dsimp only [p]; ring
    have hnn_sum : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, p i * p j * (a i - a j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hp_pos i).le (hp_pos j).le) (sq_nonneg _)
    refine ⟨hpos t, ?_, ?_⟩
    · rw [hlog_d2, hnum_eq]
      exact div_nonneg (by linarith) (sq_nonneg _)
    · rw [hlog_d2, hnum_eq, div_pos_iff_of_pos_right (pow_pos (hpos t) 2)]
      constructor
      · intro hgt
        by_contra hall; push Not at hall
        have hz : ∑ i : Fin m, ∑ j : Fin m, p i * p j * (a i - a j) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hall i j]; simp
        linarith
      · rintro ⟨i₀, j₀, hij⟩
        have hpos_ij : 0 < p i₀ * p j₀ * (a i₀ - a j₀) ^ 2 :=
          mul_pos (mul_pos (hp_pos i₀) (hp_pos j₀)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hij))
        have hle_j : p i₀ * p j₀ * (a i₀ - a j₀) ^ 2 ≤ ∑ j : Fin m, p i₀ * p j * (a i₀ - a j) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin m => p i₀ * p j * (a i₀ - a j) ^ 2)
            (fun j _ => mul_nonneg (mul_nonneg (hp_pos i₀).le (hp_pos j).le) (sq_nonneg _))
            (Finset.mem_univ j₀)
        have hle_i : (∑ j : Fin m, p i₀ * p j * (a i₀ - a j) ^ 2) ≤
            ∑ i : Fin m, ∑ j : Fin m, p i * p j * (a i - a j) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin m => ∑ j : Fin m, p i * p j * (a i - a j) ^ 2)
            (fun i _ => Finset.sum_nonneg fun j _ =>
              mul_nonneg (mul_nonneg (hp_pos i).le (hp_pos j).le) (sq_nonneg _)) (Finset.mem_univ i₀)
        linarith
  · -- (4) Explicit Fubini-Study / Weil-Petersson example 1 + exp(2t)
    intro t
    have h1 : deriv (fun s => Real.log (1 + Real.exp (2 * s))) =
        fun s => 2 * Real.exp (2 * s) / (1 + Real.exp (2 * s)) := funext fun s => by
      have hin : HasDerivAt (fun x : ℝ => 1 + Real.exp (2 * x)) (2 * Real.exp (2 * s)) s := by
        have h := (((hasDerivAt_id' s).const_mul (2 : ℝ)).exp).const_add 1
        have hv : Real.exp (2 * s) * (2 * 1) = 2 * Real.exp (2 * s) := by ring
        rwa [hv] at h
      exact (hin.log (by positivity)).deriv
    have h2 : deriv (deriv (fun s => Real.log (1 + Real.exp (2 * s)))) t =
        4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ^ 2 := by
      rw [h1]
      have hnum : HasDerivAt (fun s : ℝ => 2 * Real.exp (2 * s)) (4 * Real.exp (2 * t)) t := by
        have h := (((hasDerivAt_id' t).const_mul (2 : ℝ)).exp).const_mul 2
        have hv : 2 * (Real.exp (2 * t) * (2 * 1)) = 4 * Real.exp (2 * t) := by ring
        rwa [hv] at h
      have hden : HasDerivAt (fun s : ℝ => 1 + Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
        have h := (((hasDerivAt_id' t).const_mul (2 : ℝ)).exp).const_add 1
        have hv : Real.exp (2 * t) * (2 * 1) = 2 * Real.exp (2 * t) := by ring
        rwa [hv] at h
      rw [(hnum.fun_div hden (by positivity)).deriv]; ring
    exact ⟨h2, by rw [h2]; positivity⟩
