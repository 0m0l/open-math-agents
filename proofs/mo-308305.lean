import OMAStatements.S_mo_308305
import Mathlib

namespace OMA.MO308305

open OMA.S_mo_308305

open OMA.S_mo_308305

theorem sob_succ (k : ℕ) (f : ℝ → ℝ) : IsSobolev (k + 1) f ↔ ∃ f' : ℝ → ℝ, IsSobolev k f' ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t := Iff.rfl

theorem sob_zero (f : ℝ → ℝ) : IsSobolev 0 f ↔
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1)) := Iff.rfl

theorem int0 {f : ℝ → ℝ} (h : IsSobolev 0 f) :
    MeasureTheory.IntegrableOn f (Set.Icc (0:ℝ) 1) MeasureTheory.volume :=
  MeasureTheory.MemLp.integrable one_le_two ((sob_zero f).mp h)

theorem ii_of {w : ℝ → ℝ}
    (h : MeasureTheory.IntegrableOn w (Set.Icc (0:ℝ) 1) MeasureTheory.volume)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : IntervalIntegrable w MeasureTheory.volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1]
  exact h.mono_set (Set.Icc_subset_Icc_right hx.2)

theorem cont_of {f f' : ℝ → ℝ}
    (h : MeasureTheory.IntegrableOn f' (Set.Icc (0:ℝ) 1) MeasureTheory.volume)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t) :
    ContinuousOn f (Set.Icc (0:ℝ) 1) := by
  have h1 : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, f' t) (Set.uIcc (0:ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval
      (by rw [Set.uIcc_of_le zero_le_one]; exact h)
  rw [Set.uIcc_of_le zero_le_one] at h1
  have h2 : ContinuousOn (fun x => f 0 + ∫ t in (0:ℝ)..x, f' t) (Set.Icc (0:ℝ) 1) :=
    continuousOn_const.add h1
  exact h2.congr hf

theorem memLp_of_cont {f : ℝ → ℝ} (h : ContinuousOn f (Set.Icc (0:ℝ) 1)) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact MeasureTheory.MemLp.of_bound (h.aestronglyMeasurable measurableSet_Icc) C
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hC)

theorem sob_mono : ∀ (k : ℕ) (f : ℝ → ℝ), IsSobolev (k + 1) f → IsSobolev k f := by
  intro k
  induction k with
  | zero =>
    intro f hf
    obtain ⟨f', hf', hform⟩ := (sob_succ 0 f).mp hf
    exact (sob_zero f).mpr (memLp_of_cont (cont_of (int0 hf') hform))
  | succ j ih =>
    intro f hf
    obtain ⟨f', hf', hform⟩ := (sob_succ (j + 1) f).mp hf
    exact (sob_succ j f).mpr ⟨f', ih f' hf', hform⟩

theorem sob_to_zero : ∀ (k : ℕ) (f : ℝ → ℝ), IsSobolev k f → IsSobolev 0 f := by
  intro k
  induction k with
  | zero => exact fun f hf => hf
  | succ j ih => exact fun f hf => ih f (sob_mono j f hf)

theorem sob_int {k : ℕ} {f : ℝ → ℝ} (h : IsSobolev k f) :
    MeasureTheory.IntegrableOn f (Set.Icc (0:ℝ) 1) MeasureTheory.volume :=
  int0 (sob_to_zero k f h)

theorem sob_cont {k : ℕ} {f : ℝ → ℝ} (h : IsSobolev (k + 1) f) :
    ContinuousOn f (Set.Icc (0:ℝ) 1) := by
  obtain ⟨f', hf', hform⟩ := (sob_succ k f).mp h
  exact cont_of (sob_int hf') hform

theorem ac_congr {f g : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ x ∈ Set.uIcc a b, g x = f x) : AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hs => ?_⟩
  have e : ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) =
      ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h _ (hE.1 i hi).1, h _ (hE.1 i hi).2]
  rw [e]
  exact H E hE hs

theorem inv_dist_le {c u v : ℝ} (hc : 0 < c) (hu : c ≤ u) (hv : c ≤ v) :
    dist u⁻¹ v⁻¹ ≤ dist u v / c ^ 2 := by
  have hu0 : 0 < u := lt_of_lt_of_le hc hu
  have hv0 : 0 < v := lt_of_lt_of_le hc hv
  have hu1 : u ≠ 0 := ne_of_gt hu0
  have hv1 : v ≠ 0 := ne_of_gt hv0
  have e : u⁻¹ - v⁻¹ = (v - u) / (u * v) := by
    field_simp
  rw [Real.dist_eq, Real.dist_eq, e, abs_div, abs_of_pos (mul_pos hu0 hv0), abs_sub_comm v u]
  have h2 : c ^ 2 ≤ u * v := by nlinarith
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h2

theorem ac_inv {f : ℝ → ℝ} {a b c : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) (hc : 0 < c)
    (h : ∀ x ∈ Set.uIcc a b, c ≤ f x) :
    AbsolutelyContinuousOnInterval (fun x => (f x)⁻¹) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hf (ε * c ^ 2) (by positivity)
  refine ⟨δ, hδ, fun E hE hs => ?_⟩
  have h1 := H E hE hs
  have h2 : ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1)⁻¹ (f (E.2 i).2)⁻¹ ≤
      ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) / c ^ 2 :=
    Finset.sum_le_sum fun i hi => inv_dist_le hc (h _ (hE.1 i hi).1) (h _ (hE.1 i hi).2)
  rw [← Finset.sum_div] at h2
  exact lt_of_le_of_lt h2 ((div_lt_iff₀ (by positivity)).mpr h1)

theorem ac_of {f f' : ℝ → ℝ}
    (h : MeasureTheory.IntegrableOn f' (Set.Icc (0:ℝ) 1) MeasureTheory.volume)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t) :
    AbsolutelyContinuousOnInterval f 0 1 := by
  have hI : IntervalIntegrable f' MeasureTheory.volume 0 1 :=
    ii_of h (Set.right_mem_Icc.mpr zero_le_one)
  have h1 : AbsolutelyContinuousOnInterval (fun x => ∫ t in (0:ℝ)..x, f' t) 0 1 :=
    hI.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ => f 0) 0 1 :=
    ((LipschitzWith.const (f 0)).lipschitzOnWith).absolutelyContinuousOnInterval
  refine ac_congr (h0.fun_add h1) ?_
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  exact hf x hx

theorem deriv_of {f f' : ℝ → ℝ}
    (h : MeasureTheory.IntegrableOn f' (Set.Icc (0:ℝ) 1) MeasureTheory.volume)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t) :
    ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0:ℝ) 1 → HasDerivAt f (f' t) t := by
  have hI : IntervalIntegrable f' MeasureTheory.volume 0 1 :=
    ii_of h (Set.right_mem_Icc.mpr zero_le_one)
  filter_upwards [hI.ae_hasDerivAt_integral] with t ht htI
  have hmem : t ∈ Set.uIcc (0:ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Set.Ioo_subset_Icc_self htI
  have h1 : HasDerivAt (fun x => ∫ s in (0:ℝ)..x, f' s) (f' t) t := ht hmem 0 Set.left_mem_uIcc
  have h2 : HasDerivAt (fun x => f 0 + ∫ s in (0:ℝ)..x, f' s) (f' t) t := h1.const_add (f 0)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds htI.1 htI.2] with x hx
  exact hf x hx

theorem ftc {u w : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u 0 1)
    (hd : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0:ℝ) 1 → HasDerivAt u (w t) t) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, u x = u 0 + ∫ t in (0:ℝ)..x, w t := by
  intro x hx
  have hsub : Set.uIcc (0:ℝ) x ⊆ Set.uIcc (0:ℝ) 1 := by
    rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right hx.2
  have h1 := (hu.mono hsub).integral_deriv_eq_sub
  have h2 : ∫ t in (0:ℝ)..x, w t = ∫ t in (0:ℝ)..x, deriv u t := by
    apply intervalIntegral.integral_congr_ae
    have hne : ({1} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.compl_mem_ae_iff.mpr Real.volume_singleton
    filter_upwards [hd, hne] with t ht ht1 htx
    rw [Set.uIoc_of_le hx.1] at htx
    have ht1' : t ≠ 1 := ht1
    exact (ht ⟨htx.1, lt_of_le_of_ne (htx.2.trans hx.2) ht1'⟩).deriv.symm
  rw [h2, h1]
  ring

theorem prod_formula {u u' v v' : ℝ → ℝ}
    (hu' : MeasureTheory.IntegrableOn u' (Set.Icc (0:ℝ) 1) MeasureTheory.volume)
    (hu : ∀ x ∈ Set.Icc (0:ℝ) 1, u x = u 0 + ∫ t in (0:ℝ)..x, u' t)
    (hv' : MeasureTheory.IntegrableOn v' (Set.Icc (0:ℝ) 1) MeasureTheory.volume)
    (hv : ∀ x ∈ Set.Icc (0:ℝ) 1, v x = v 0 + ∫ t in (0:ℝ)..x, v' t) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,
      u x * v x = u 0 * v 0 + ∫ t in (0:ℝ)..x, (u' t * v t + u t * v' t) := by
  have hac : AbsolutelyContinuousOnInterval (fun x => u x * v x) 0 1 :=
    (ac_of hu' hu).fun_mul (ac_of hv' hv)
  have hd : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0:ℝ) 1 →
      HasDerivAt (fun x => u x * v x) (u' t * v t + u t * v' t) t := by
    filter_upwards [deriv_of hu' hu, deriv_of hv' hv] with t h1 h2 ht
    exact (h1 ht).fun_mul (h2 ht)
  exact ftc hac hd

theorem inv_formula {u u' : ℝ → ℝ}
    (hu' : MeasureTheory.IntegrableOn u' (Set.Icc (0:ℝ) 1) MeasureTheory.volume)
    (hu : ∀ x ∈ Set.Icc (0:ℝ) 1, u x = u 0 + ∫ t in (0:ℝ)..x, u' t)
    (hpos : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 < u x) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,
      (u x)⁻¹ = (u 0)⁻¹ + ∫ t in (0:ℝ)..x, (-(u' t)) * ((u t)⁻¹ * (u t)⁻¹) := by
  have hcont : ContinuousOn u (Set.Icc (0:ℝ) 1) := cont_of hu' hu
  obtain ⟨x0, hx0, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hcont
  have hac : AbsolutelyContinuousOnInterval (fun x => (u x)⁻¹) 0 1 := by
    refine ac_inv (ac_of hu' hu) (hpos x0 hx0) ?_
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact isMinOn_iff.mp hmin x hx
  have hd : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0:ℝ) 1 →
      HasDerivAt (fun x => (u x)⁻¹) ((-(u' t)) * ((u t)⁻¹ * (u t)⁻¹)) t := by
    filter_upwards [deriv_of hu' hu] with t h1 ht
    have hne : u t ≠ 0 := ne_of_gt (hpos t (Set.Ioo_subset_Icc_self ht))
    have h2 := (h1 ht).fun_inv hne
    have e : -(u' t) / u t ^ 2 = (-(u' t)) * ((u t)⁻¹ * (u t)⁻¹) := by
      rw [div_eq_mul_inv, pow_two, mul_inv]
    rw [← e]
    exact h2
  exact ftc hac hd

theorem sob_add : ∀ (k : ℕ) (f g : ℝ → ℝ), IsSobolev k f → IsSobolev k g →
    IsSobolev k (fun x => f x + g x) := by
  intro k
  induction k with
  | zero =>
    intro f g hf hg
    exact (sob_zero _).mpr (((sob_zero f).mp hf).add ((sob_zero g).mp hg))
  | succ j ih =>
    intro f g hf hg
    obtain ⟨f', hf', hff⟩ := (sob_succ j f).mp hf
    obtain ⟨g', hg', hgf⟩ := (sob_succ j g).mp hg
    refine (sob_succ j _).mpr ⟨fun x => f' x + g' x, ih f' g' hf' hg', ?_⟩
    intro x hx
    show f x + g x = f 0 + g 0 + ∫ t in (0:ℝ)..x, (f' t + g' t)
    rw [intervalIntegral.integral_add (ii_of (sob_int hf') hx) (ii_of (sob_int hg') hx),
      hff x hx, hgf x hx]
    ring

theorem sob_neg : ∀ (k : ℕ) (f : ℝ → ℝ), IsSobolev k f → IsSobolev k (fun x => -(f x)) := by
  intro k
  induction k with
  | zero =>
    intro f hf
    exact (sob_zero _).mpr ((sob_zero f).mp hf).neg
  | succ j ih =>
    intro f hf
    obtain ⟨f', hf', hff⟩ := (sob_succ j f).mp hf
    refine (sob_succ j _).mpr ⟨fun x => -(f' x), ih f' hf', ?_⟩
    intro x hx
    show -(f x) = -(f 0) + ∫ t in (0:ℝ)..x, -(f' t)
    rw [intervalIntegral.integral_neg, hff x hx]
    ring

theorem l2_mul_cont {a b : ℝ → ℝ} (ha : IsSobolev 0 a)
    (hb : ContinuousOn b (Set.Icc (0:ℝ) 1)) : IsSobolev 0 (fun x => a x * b x) := by
  have ha' := (sob_zero a).mp ha
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  refine (sob_zero _).mpr (MeasureTheory.MemLp.of_le_mul (c := C) ha' ?_ ?_)
  · exact ha'.aestronglyMeasurable.mul (hb.aestronglyMeasurable measurableSet_Icc)
  · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc ?_
    intro x hx
    show ‖a x * b x‖ ≤ C * ‖a x‖
    rw [norm_mul, mul_comm ‖a x‖ ‖b x‖]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

theorem sob_M0 (a b : ℝ → ℝ) (ha : IsSobolev 0 a) (hb : IsSobolev 1 b) :
    IsSobolev 0 (fun x => a x * b x) :=
  l2_mul_cont ha (sob_cont hb)

theorem prod_step (k : ℕ)
    (hM : ∀ a b : ℝ → ℝ, IsSobolev k a → IsSobolev (k + 1) b →
      IsSobolev k (fun x => a x * b x))
    (f g : ℝ → ℝ) (hf : IsSobolev (k + 1) f) (hg : IsSobolev (k + 1) g) :
    IsSobolev (k + 1) (fun x => f x * g x) := by
  obtain ⟨f', hf', hff⟩ := (sob_succ k f).mp hf
  obtain ⟨g', hg', hgf⟩ := (sob_succ k g).mp hg
  have h1 : IsSobolev k (fun x => f' x * g x) := hM f' g hf' hg
  have h2 : IsSobolev k (fun x => g' x * f x) := hM g' f hg' hf
  have h3 : (fun x => f x * g' x) = fun x => g' x * f x := funext fun x => mul_comm _ _
  have h2' : IsSobolev k (fun x => f x * g' x) := by
    rw [h3]
    exact h2
  refine (sob_succ k _).mpr ⟨fun x => f' x * g x + f x * g' x, ?_, ?_⟩
  · exact sob_add k _ _ h1 h2'
  · exact prod_formula (sob_int hf') hff (sob_int hg') hgf

theorem prod_all : ∀ (k : ℕ) (f g : ℝ → ℝ), IsSobolev (k + 1) f → IsSobolev (k + 1) g →
    IsSobolev (k + 1) (fun x => f x * g x) := by
  intro k
  induction k with
  | zero => exact prod_step 0 sob_M0
  | succ j ih => exact prod_step (j + 1) (fun a b ha hb => ih a b ha (sob_mono (j + 1) b hb))

theorem inv_all : ∀ (k : ℕ) (g : ℝ → ℝ), IsSobolev (k + 1) g →
    (∀ x ∈ Set.Icc (0:ℝ) 1, 0 < g x) → IsSobolev (k + 1) (fun x => (g x)⁻¹) := by
  intro k
  induction k with
  | zero =>
    intro g hg hpos
    obtain ⟨g', hg', hgf⟩ := (sob_succ 0 g).mp hg
    have hc : ContinuousOn g (Set.Icc (0:ℝ) 1) := sob_cont hg
    have hci : ContinuousOn (fun x => (g x)⁻¹) (Set.Icc (0:ℝ) 1) :=
      hc.inv₀ (fun x hx => ne_of_gt (hpos x hx))
    refine (sob_succ 0 _).mpr ⟨fun t => (-(g' t)) * ((g t)⁻¹ * (g t)⁻¹), ?_, ?_⟩
    · exact l2_mul_cont (sob_neg 0 g' hg') (hci.mul hci)
    · exact inv_formula (sob_int hg') hgf hpos
  | succ j ih =>
    intro g hg hpos
    obtain ⟨g', hg', hgf⟩ := (sob_succ (j + 1) g).mp hg
    have hi : IsSobolev (j + 1) (fun x => (g x)⁻¹) := ih g (sob_mono (j + 1) g hg) hpos
    refine (sob_succ (j + 1) _).mpr ⟨fun t => (-(g' t)) * ((g t)⁻¹ * (g t)⁻¹), ?_, ?_⟩
    · exact prod_all j _ _ (sob_neg (j + 1) g' hg') (prod_all j _ _ hi hi)
    · exact inv_formula (sob_int hg') hgf hpos

theorem main' : 
    ∀ (k : ℕ) (g : ℝ → ℝ), IsSobolev (k + 1) g →
    (∀ x ∈ Set.Icc (0:ℝ) 1, 0 < g x) → IsSobolev (k + 1) (fun x => (g x)⁻¹)
    := by
  intro k g hg hpos
  exact inv_all k g hg hpos

end OMA.MO308305

theorem OMA.solution : type_of% @OMA.S_mo_308305.main := by
  exact OMA.MO308305.main'
