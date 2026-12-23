import OMAStatements.S_mo_462249
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.P_mo_462249

open Filter

private lemma periodic_shift_mem {P : ℝ} (hP : 0 < P) (x : ℝ) :
    ∃ k : ℤ, x - k * P ∈ Set.Icc (0 : ℝ) P := by
  refine ⟨⌊x / P⌋, ?_, ?_⟩
  · have h1 : (⌊x / P⌋ : ℝ) ≤ x / P := Int.floor_le (x / P)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hP)
    rw [div_mul_cancel₀ _ (ne_of_gt hP)] at h2
    linarith
  · have h1 : x / P < (⌊x / P⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / P)
    have h2 := mul_lt_mul_of_pos_right h1 hP
    rw [div_mul_cancel₀ _ (ne_of_gt hP)] at h2
    linarith

private lemma periodic_add_zsmul {P : ℝ} {f : ℝ → ℝ} (hper : ∀ x, f (x + P) = f x) :
    ∀ (k : ℤ) (x : ℝ), f (x + k * P) = f x := by
  intro k
  induction k using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    have : x + ((n : ℤ) + 1 : ℤ) * P = (x + (n : ℤ) * P) + P := by push_cast; ring
    rw [this, hper, ih]
  | pred n ih =>
    intro x
    have : x + (-(n : ℤ) - 1 : ℤ) * P + P = x + (-(n : ℤ) : ℤ) * P := by push_cast; ring
    have h := hper (x + (-(n : ℤ) - 1 : ℤ) * P)
    rw [this, ih] at h
    exact h.symm

private lemma deriv_nonneg_of_max_on_Icc {T t₀ : ℝ} {g : ℝ → ℝ} {d : ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ T)
    (hmax : ∀ t ∈ Set.Icc (0 : ℝ) T, g t ≤ g t₀)
    (hd : HasDerivAt g d t₀) : 0 ≤ d := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have hmem : Set.Ico (0 : ℝ) t₀ ∈ nhdsWithin t₀ (Set.Iio t₀) :=
    Ico_mem_nhdsLT ht₀_pos
  have hmono : nhdsWithin t₀ (Set.Iio t₀) ≤ nhdsWithin t₀ {t₀}ᶜ :=
    nhdsWithin_mono t₀ (fun t ht => ne_of_lt (Set.mem_Iio.mp ht))
  have hlim : Tendsto (slope g t₀) (nhdsWithin t₀ (Set.Iio t₀)) (nhds d) :=
    hslope.mono_left hmono
  have hnonneg : ∀ᶠ t in nhdsWithin t₀ (Set.Iio t₀), 0 ≤ slope g t₀ t := by
    filter_upwards [hmem] with t ht
    have ht_mem : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1, le_trans (le_of_lt ht.2) ht₀_le⟩
    have hgt : g t ≤ g t₀ := hmax t ht_mem
    have hsub : t - t₀ < 0 := sub_neg.mpr ht.2
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hgt) (le_of_lt hsub)
  exact ge_of_tendsto hlim hnonneg

private lemma second_deriv_nonpos_of_global_max {f f' : ℝ → ℝ} {x₀ d₂ : ℝ}
    (hmax : ∀ x, f x ≤ f x₀)
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : HasDerivAt f' d₂ x₀) : d₂ ≤ 0 := by
  have hf'0 : f' x₀ = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax) (hf x₀)
  by_contra hpos
  have hd₂ : 0 < d₂ := lt_of_not_ge hpos
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf'
  have hmem : Set.Ioi (0 : ℝ) ∈ nhds d₂ := Ioi_mem_nhds hd₂
  have hev := hslope.eventually hmem
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ_pos, hδ⟩
  have hpos_f' : ∀ x ∈ Set.Ioo x₀ (x₀ + δ), 0 < f' x := by
    intro x hx
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hx.1])]
      linarith [hx.2]
    have hne : x ≠ x₀ := ne_of_gt hx.1
    have hgt := hδ hdist hne
    rw [slope_def_field, hf'0, sub_zero] at hgt
    have hsub : 0 < x - x₀ := sub_pos.mpr hx.1
    exact (div_pos_iff_of_pos_right hsub).mp hgt
  set x₁ : ℝ := x₀ + δ / 2
  have hx₀₁ : x₀ < x₁ := by simp only [x₁]; linarith
  have hcont : ContinuousOn f (Set.Icc x₀ x₁) := fun x _ => (hf x).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo x₀ x₁, HasDerivAt f (f' x) x := fun x _ => hf x
  rcases exists_hasDerivAt_eq_slope f f' hx₀₁ hcont hdiff with ⟨c, hc_mem, hc_eq⟩
  have hc_pos : 0 < f' c := hpos_f' c ⟨hc_mem.1, by simp only [x₁] at hc_mem; linarith [hc_mem.2]⟩
  have hle : f x₁ ≤ f x₀ := hmax x₁
  have hnonpos : (f x₁ - f x₀) / (x₁ - x₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
  linarith

private lemma parabolic_upper_bound
    (P T M K : ℝ) (v v_t v_x v_xx a b c : ℝ → ℝ → ℝ)
    (hP : 0 < P) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hv_per : ∀ x t, v (x + P) t = v x t)
    (hd_t : ∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s => v x s) (v_t x t) t)
    (hd_x : ∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y => v y t) (v_x x t) x)
    (hd_xx : ∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y => v_x y t) (v_xx x t) x)
    (ha : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ a x t)
    (hc : ∀ x, ∀ t ∈ Set.Icc 0 T, c x t ≤ M)
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T, v_t x t = a x t * v_xx x t + b x t * v_x x t + c x t * v x t)
    (hinit : ∀ x, v x 0 ≤ K) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, v x t ≤ K * Real.exp (M * t) := by
  intro x t ht
  suffices h : Real.exp (-M * t) * v x t ≤ K by
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (Real.exp_pos (M * t)))
    have hcancel : Real.exp (M * t) * (Real.exp (-M * t) * v x t) = v x t := by
      rw [← mul_assoc, ← Real.exp_add]
      have h0 : M * t + -M * t = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    linarith
  apply le_of_forall_pos_le_add
  intro δ hδ
  set ε : ℝ := δ / (T + 1)
  have hε : 0 < ε := by positivity
  let w : ℝ → ℝ → ℝ := fun y s => Real.exp (-M * s) * v y s - ε * s
  have hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 P ×ˢ Set.Icc 0 T) := by
    have hsub : Set.Icc (0 : ℝ) P ×ˢ Set.Icc (0 : ℝ) T ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) T :=
      Set.prod_mono (Set.subset_univ _) Set.Subset.rfl
    have h1 : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-M * p.2)) (Set.Icc 0 P ×ˢ Set.Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ => ε * p.2) (Set.Icc 0 P ×ˢ Set.Icc 0 T) :=
      (continuous_const.mul continuous_snd).continuousOn
    exact (h1.mul (hv_cont.mono hsub)).sub h2
  have hcomp : IsCompact (Set.Icc (0 : ℝ) P ×ˢ Set.Icc (0 : ℝ) T) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) P ×ˢ Set.Icc (0 : ℝ) T).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, le_of_lt hP⟩, ⟨le_rfl, hT⟩⟩
  rcases hcomp.exists_isMaxOn hne hw_cont with ⟨⟨x₀, t₀⟩, ⟨hx₀_mem, ht₀_mem⟩, hmax_rect⟩
  have hw_per : ∀ y s, w (y + P) s = w y s := by
    intro y s; simp only [w, hv_per]
  have hw_max_all : ∀ y, ∀ s ∈ Set.Icc 0 T, w y s ≤ w x₀ t₀ := by
    intro y s hs
    rcases periodic_shift_mem hP y with ⟨k, hk⟩
    have heq : w y s = w (y - k * P) s := by
      have h1 := periodic_add_zsmul (f := fun z => w z s) (fun z => hw_per z s) k (y - k * P)
      simpa [sub_add_cancel] using h1
    rw [heq]
    exact hmax_rect (Set.mk_mem_prod hk hs)
  have hw_max_le : w x₀ t₀ ≤ K := by
    by_contra hgt
    have hw_gt : K < w x₀ t₀ := lt_of_not_ge hgt
    have ht₀_pos : 0 < t₀ := by
      rcases eq_or_lt_of_le ht₀_mem.1 with h0 | hpos
      · subst h0
        simp only [w, mul_zero, Real.exp_zero, one_mul, sub_zero] at hw_gt
        linarith [hinit x₀]
      · exact hpos
    have hv_pos : 0 < v x₀ t₀ := by
      have h1 : 0 < Real.exp (-M * t₀) * v x₀ t₀ := by
        simp only [w] at hw_gt
        nlinarith
      exact pos_of_mul_pos_right h1 (le_of_lt (Real.exp_pos _))
    -- Spatial derivatives of w at (x₀, t₀)
    have hwx_deriv : ∀ y, HasDerivAt (fun z => w z t₀) (Real.exp (-M * t₀) * v_x y t₀) y := by
      intro y
      have h1 := (hd_x y t₀ ht₀_mem).const_mul (Real.exp (-M * t₀))
      simpa [w] using h1.sub_const (ε * t₀)
    have hwxx_deriv : HasDerivAt (fun y => Real.exp (-M * t₀) * v_x y t₀)
        (Real.exp (-M * t₀) * v_xx x₀ t₀) x₀ :=
      (hd_xx x₀ t₀ ht₀_mem).const_mul (Real.exp (-M * t₀))
    have hvx0 : v_x x₀ t₀ = 0 := by
      have h0 : Real.exp (-M * t₀) * v_x x₀ t₀ = 0 :=
        IsLocalMax.hasDerivAt_eq_zero
          (Filter.Eventually.of_forall (fun y => hw_max_all y t₀ ht₀_mem)) (hwx_deriv x₀)
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt (Real.exp_pos _))
    have hvxx_nonpos : v_xx x₀ t₀ ≤ 0 := by
      have hle : Real.exp (-M * t₀) * v_xx x₀ t₀ ≤ 0 :=
        second_deriv_nonpos_of_global_max (fun y => hw_max_all y t₀ ht₀_mem) hwx_deriv hwxx_deriv
      exact nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
    -- Time derivative of w at (x₀, t₀)
    have hwt_deriv : HasDerivAt (fun s => w x₀ s)
        (Real.exp (-M * t₀) * (v_t x₀ t₀ - M * v x₀ t₀) - ε) t₀ := by
      have hexp : HasDerivAt (fun s => Real.exp (-M * s)) (Real.exp (-M * t₀) * (-M)) t₀ := by
        have hlin : HasDerivAt (fun s => -M * s) (-M) t₀ := by
          simpa using (hasDerivAt_id t₀).const_mul (-M)
        simpa [Function.comp_def] using hlin.exp
      have hprod := hexp.mul (hd_t x₀ t₀ ht₀_mem)
      have hsub := hprod.sub ((hasDerivAt_id t₀).const_mul ε)
      have hval : Real.exp (-M * t₀) * (-M) * v x₀ t₀ + Real.exp (-M * t₀) * v_t x₀ t₀ - ε * 1 =
          Real.exp (-M * t₀) * (v_t x₀ t₀ - M * v x₀ t₀) - ε := by ring
      rwa [hval] at hsub
    have hwt_nonneg : 0 ≤ Real.exp (-M * t₀) * (v_t x₀ t₀ - M * v x₀ t₀) - ε :=
      deriv_nonneg_of_max_on_Icc ht₀_pos ht₀_mem.2 (fun s hs => hw_max_all x₀ s hs) hwt_deriv
    have hpde0 := hpde x₀ t₀ ht₀_mem
    have ha0 := ha x₀ t₀ ht₀_mem
    have hc0 := hc x₀ t₀ ht₀_mem
    have hterm1 : a x₀ t₀ * v_xx x₀ t₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0 hvxx_nonpos
    have hterm2 : (c x₀ t₀ - M) * v x₀ t₀ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc0) (le_of_lt hv_pos)
    have hdiff_nonpos : v_t x₀ t₀ - M * v x₀ t₀ ≤ 0 := by
      rw [hpde0, hvx0, mul_zero, add_zero]
      linarith
    have hmul_nonpos : Real.exp (-M * t₀) * (v_t x₀ t₀ - M * v x₀ t₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hdiff_nonpos
    linarith
  have hw_xt : w x t ≤ K := le_trans (hw_max_all x t ht) hw_max_le
  have hεt : ε * t ≤ δ := by
    have ht_le : t ≤ T + 1 := by linarith [ht.2]
    have h1 : ε * t ≤ ε * (T + 1) := mul_le_mul_of_nonneg_left ht_le (le_of_lt hε)
    have h2 : ε * (T + 1) = δ := div_mul_cancel₀ δ (by linarith)
    linarith
  simp only [w] at hw_xt
  linarith

end OMA.P_mo_462249

theorem OMA.solution : type_of% @OMA.S_mo_462249.main := by
  constructor
  · intro F u u_x u_xx u_xxx v_t x Fu Fq Fp hF hu hux huxx hvt
    have hvec : HasDerivAt (fun y => (u y, u_x y, u_xx y)) (u_x x, u_xx x, u_xxx x) x :=
      hu.prodMk (hux.prodMk huxx)
    have hcomp := hF.comp_hasDerivAt x hvec
    have heq := hvt.unique hcomp
    simp at heq
    linarith
  · intro P T M K v v_t v_x v_xx a b c hP hT hK hv_cont hv_per hd_t hd_x hd_xx ha hc hpde hinit
    intro x t ht
    rw [abs_le]
    constructor
    · have hneg := OMA.P_mo_462249.parabolic_upper_bound P T M K
        (fun y s => -v y s) (fun y s => -v_t y s) (fun y s => -v_x y s) (fun y s => -v_xx y s)
        a b c hP hT hK hv_cont.neg
        (fun y s => by simp [hv_per y s])
        (fun y s hs => (hd_t y s hs).neg)
        (fun y s hs => (hd_x y s hs).neg)
        (fun y s hs => (hd_xx y s hs).neg)
        ha hc
        (fun y s hs => by linarith [hpde y s hs])
        (fun y => by linarith [(abs_le.mp (hinit y)).1])
        x t ht
      linarith
    · exact OMA.P_mo_462249.parabolic_upper_bound P T M K
        v v_t v_x v_xx a b c hP hT hK hv_cont hv_per hd_t hd_x hd_xx ha hc hpde
        (fun y => (abs_le.mp (hinit y)).2)
        x t ht
