import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R2
import Mathlib

/-!
Proof of `PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R4.H1.R1.H2.R2.H2`: homeomorphism of polygon spaces is an equivalence relation closed under the
elementary cut-and-paste polygon surgery moves.
-/

open Set Filter Topology Finset
open scoped BigOperators Classical

namespace PolygonSurgeryMoves

section DiskSurgery

abbrev Disk : Type := Metric.closedBall (0 : ℂ) 1

noncomputable def bdyPt (t : ℝ) : Disk :=
  ⟨Real.fourierChar t, by rw [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe]⟩

private lemma bdyPt_val (t : ℝ) : (bdyPt t : ℂ) = Real.fourierChar t := rfl

private lemma bdyPt_add_int (t : ℝ) (k : ℤ) : bdyPt (t + k) = bdyPt t := by
  apply Subtype.ext
  change (Real.fourierChar (t + k) : ℂ) = Real.fourierChar t
  rw [Real.fourierChar_apply, Real.fourierChar_apply]
  have h : ((2 * Real.pi * (t + k) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma bdyPt_add_one (t : ℝ) : bdyPt (t + 1) = bdyPt t := by
  simpa using bdyPt_add_int t 1

private lemma bdyPt_sub_one (t : ℝ) : bdyPt (t - 1) = bdyPt t := by
  simpa [sub_eq_add_neg] using bdyPt_add_int t (-1)

private lemma bdyPt_eq_iff (s t : ℝ) : bdyPt s = bdyPt t ↔ ∃ k : ℤ, s - t = k := by
  constructor
  · intro h
    have hv : (bdyPt s : ℂ) = bdyPt t := congrArg Subtype.val h
    change (Real.fourierChar s : ℂ) = Real.fourierChar t at hv
    rw [Real.fourierChar_apply, Real.fourierChar_apply, Complex.exp_eq_exp_iff_exists_int] at hv
    obtain ⟨k, hk⟩ := hv
    refine ⟨k, ?_⟩
    have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (((s - t : ℝ) : ℂ) - (k : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by
      push_cast at hk ⊢; linear_combination hk
    have h2 : ((s - t : ℝ) : ℂ) = (k : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hpiI)
    exact_mod_cast h2
  · rintro ⟨k, hk⟩
    have hs : s = t + k := by linarith
    rw [hs, bdyPt_add_int]

private lemma bdyPt_continuous : Continuous bdyPt :=
  (continuous_subtype_val.comp Real.continuous_fourierChar).subtype_mk _

private lemma bdyPt_norm (t : ℝ) : ‖(bdyPt t : ℂ)‖ = 1 := Circle.norm_coe _

private lemma bdyPt_re_im (t : ℝ) :
    (bdyPt t : ℂ).re = Real.cos (2 * Real.pi * t) ∧
    (bdyPt t : ℂ).im = Real.sin (2 * Real.pi * t) := by
  change (Complex.exp (↑(2 * Real.pi * t) * Complex.I)).re = _ ∧
    (Complex.exp (↑(2 * Real.pi * t) * Complex.I)).im = _
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

private lemma exists_bdyPt_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, (bdyPt t : ℂ) = w := by
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; norm_num at hw
  set θ : ℝ := Complex.arg w
  have hθ_lo : -Real.pi < θ := Complex.neg_pi_lt_arg w
  have hθ_hi : θ ≤ Real.pi := Complex.arg_le_pi w
  have hexp : Complex.exp (↑θ * Complex.I) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at this
    exact this
  by_cases hnonneg : 0 ≤ θ
  · refine ⟨θ / (2 * Real.pi), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith [Real.pi_pos]
    · change Complex.exp (↑(2 * Real.pi * (θ / (2 * Real.pi))) * Complex.I) = w
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      exact hexp
  · push Not at hnonneg
    refine ⟨(θ + 2 * Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith [Real.pi_pos]) (by positivity)
    · rw [div_lt_one (by positivity)]; linarith
    · change Complex.exp (↑(2 * Real.pi * ((θ + 2 * Real.pi) / (2 * Real.pi))) * Complex.I) = w
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      have hadd : (↑(θ + 2 * Real.pi) : ℂ) * Complex.I = ↑θ * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      exact hexp

/- Compact-to-T2 quotient homeomorphism helper -/

private lemma eqvGen_quot_eq {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.EqvGen r a b) : Quot.mk r a = Quot.mk r b := by
  induction h with
  | rel _ _ hr => exact Quot.sound hr
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma periodic_add_int {φ : ℝ → ℝ} (hper : ∀ t, φ (t + 1) = φ t + 1)
    (t : ℝ) (k : ℤ) : φ (t + k) = φ t + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]
    ring
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one]
    have h2 := hper (t + (((-(n : ℤ)) : ℤ) : ℝ) - 1)
    rw [sub_add_cancel] at h2
    rw [ih] at h2
    have h3 : t + ((((-(n : ℤ)) : ℤ) : ℝ) - 1) = t + (((-(n : ℤ)) : ℤ) : ℝ) - 1 := by ring
    rw [h3]
    linarith

private noncomputable def quotHomeoOfSurj {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CompactSpace α] [T2Space β] {r : α → α → Prop} (f : α → β)
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hf_ker : ∀ a b, f a = f b ↔ Relation.EqvGen r a b) :
    Quot r ≃ₜ β := by
  have hresp : ∀ a b, r a b → f a = f b := fun a b h => (hf_ker a b).mpr (Relation.EqvGen.rel a b h)
  let g : Quot r → β := Quot.lift f hresp
  have hg_cont : Continuous g := continuous_quot_lift hresp hf_cont
  have hg_bij : Function.Bijective g := by
    refine ⟨fun x y hxy => ?_, fun b => ?_⟩
    · induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact eqvGen_quot_eq ((hf_ker a b).mp hxy)
    · obtain ⟨a, rfl⟩ := hf_surj b
      exact ⟨Quot.mk r a, rfl⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij) hg_cont

private noncomputable def quotHomeoOfEqvGen {α : Type*} [TopologicalSpace α]
    {r₁ r₂ : α → α → Prop}
    (h12 : ∀ a b, r₁ a b → Relation.EqvGen r₂ a b)
    (h21 : ∀ a b, r₂ a b → Relation.EqvGen r₁ a b) :
    Quot r₁ ≃ₜ Quot r₂ :=
  { toFun := Quot.lift (Quot.mk r₂) (fun a b h => eqvGen_quot_eq (h12 a b h))
    invFun := Quot.lift (Quot.mk r₁) (fun a b h => eqvGen_quot_eq (h21 a b h))
    left_inv := fun x => by induction x using Quot.ind with | _ a => rfl
    right_inv := fun x => by induction x using Quot.ind with | _ a => rfl
    continuous_toFun := continuous_quot_lift _ continuous_quot_mk
    continuous_invFun := continuous_quot_lift _ continuous_quot_mk }

private noncomputable def quotHomeoOfHomeo {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {r₁ : α → α → Prop} {r₂ : β → β → Prop} (e : α ≃ₜ β)
    (h12 : ∀ a b, r₁ a b → Relation.EqvGen r₂ (e a) (e b))
    (h21 : ∀ a b, r₂ a b → Relation.EqvGen r₁ (e.symm a) (e.symm b)) :
    Quot r₁ ≃ₜ Quot r₂ :=
  { toFun := Quot.lift (fun a => Quot.mk r₂ (e a)) (fun a b h => eqvGen_quot_eq (h12 a b h))
    invFun := Quot.lift (fun b => Quot.mk r₁ (e.symm b)) (fun a b h => eqvGen_quot_eq (h21 a b h))
    left_inv := fun x => by induction x using Quot.ind with | _ a => simp
    right_inv := fun x => by induction x using Quot.ind with | _ b => simp
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp e.continuous)
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp e.symm.continuous) }

/- Radial homeomorphism of Disk from a periodic increasing real homeomorphism -/

private noncomputable def circleFunOfPeriodic (φ : ℝ → ℝ) (c : Circle) : Circle :=
  Real.fourierChar (φ (Classical.choose (exists_bdyPt_of_norm_eq_one (Circle.norm_coe c))))

private lemma circleFunOfPeriodic_apply {φ : ℝ → ℝ} (hper : ∀ t, φ (t + 1) = φ t + 1) (t : ℝ) :
    circleFunOfPeriodic φ (Real.fourierChar t) = Real.fourierChar (φ t) := by
  dsimp [circleFunOfPeriodic]
  set s := Classical.choose (exists_bdyPt_of_norm_eq_one (Circle.norm_coe (Real.fourierChar t)))
  have hs : (bdyPt s : ℂ) = Real.fourierChar t :=
    (Classical.choose_spec (exists_bdyPt_of_norm_eq_one (Circle.norm_coe (Real.fourierChar t)))).2
  have hbt : bdyPt s = bdyPt t := Subtype.ext hs
  obtain ⟨k, hk⟩ := (bdyPt_eq_iff s t).mp hbt
  have hs_eq : s = t + k := by linarith
  rw [hs_eq, periodic_add_int hper t k]
  exact Subtype.ext (show (Real.fourierChar (φ t + k) : ℂ) = Real.fourierChar (φ t) from
    congrArg (Subtype.val : Disk → ℂ) (bdyPt_add_int (φ t) k))

private noncomputable def circleHomeoOfPeriodic (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hmono : StrictMono φ) (hper : ∀ t, φ (t + 1) = φ t + 1) :
    Circle ≃ₜ Circle := by
  have hsurj_real : Function.Surjective φ := by
    intro y
    obtain ⟨n, hn⟩ := exists_int_gt (y - φ 0)
    obtain ⟨m, hm⟩ := exists_int_lt (y - φ 0)
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by linarith
    have hlo : φ m ≤ y := by
      have := periodic_add_int hper 0 m; rw [zero_add] at this; linarith
    have hhi : y ≤ φ n := by
      have := periodic_add_int hper 0 n; rw [zero_add] at this; linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hm_le hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  have hf_cont : Continuous (circleFunOfPeriodic φ) := by
    have hquot : Function.Surjective (fun t : Set.Icc (0 : ℝ) 1 => Real.fourierChar t.1) := by
      intro c
      obtain ⟨t, ht, htc⟩ := exists_bdyPt_of_norm_eq_one (Circle.norm_coe c)
      exact ⟨⟨t, ⟨ht.1, ht.2.le⟩⟩, Subtype.ext htc⟩
    have hmap_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => Real.fourierChar t.1) :=
      Real.continuous_fourierChar.comp continuous_subtype_val
    have hqmap : Topology.IsQuotientMap (fun t : Set.Icc (0 : ℝ) 1 => Real.fourierChar t.1) :=
      (hmap_cont.isClosedMap).isQuotientMap hmap_cont hquot
    rw [hqmap.continuous_iff]
    have hcomp : circleFunOfPeriodic φ ∘ (fun t : Set.Icc (0 : ℝ) 1 => Real.fourierChar t.1) =
        fun t : Set.Icc (0 : ℝ) 1 => Real.fourierChar (φ t.1) := by
      funext t; exact circleFunOfPeriodic_apply hper t.1
    rw [hcomp]
    exact Real.continuous_fourierChar.comp (hcont.comp continuous_subtype_val)
  have hf_bij : Function.Bijective (circleFunOfPeriodic φ) := by
    refine ⟨fun c₁ c₂ heq => ?_, fun c => ?_⟩
    · obtain ⟨t₁, _, ht₁⟩ := exists_bdyPt_of_norm_eq_one (Circle.norm_coe c₁)
      obtain ⟨t₂, _, ht₂⟩ := exists_bdyPt_of_norm_eq_one (Circle.norm_coe c₂)
      have hc₁ : c₁ = Real.fourierChar t₁ := Subtype.ext ht₁.symm
      have hc₂ : c₂ = Real.fourierChar t₂ := Subtype.ext ht₂.symm
      rw [hc₁, hc₂, circleFunOfPeriodic_apply hper, circleFunOfPeriodic_apply hper] at heq
      have hbt : bdyPt (φ t₁) = bdyPt (φ t₂) :=
        Subtype.ext (show (Real.fourierChar (φ t₁) : ℂ) = Real.fourierChar (φ t₂) from congrArg Subtype.val heq)
      obtain ⟨k, hk⟩ := (bdyPt_eq_iff (φ t₁) (φ t₂)).mp hbt
      have hφ_eq : φ t₁ = φ (t₂ + k) := by rw [periodic_add_int hper]; linarith
      have ht_eq : t₁ = t₂ + k := hmono.injective hφ_eq
      rw [hc₁, hc₂, ht_eq]
      exact Subtype.ext (show (Real.fourierChar (t₂ + k) : ℂ) = Real.fourierChar t₂ from
        congrArg (Subtype.val : Disk → ℂ) (bdyPt_add_int t₂ k))
    · obtain ⟨t, _, htc⟩ := exists_bdyPt_of_norm_eq_one (Circle.norm_coe c)
      obtain ⟨s, hs⟩ := hsurj_real t
      refine ⟨Real.fourierChar s, ?_⟩
      rw [circleFunOfPeriodic_apply hper, hs]
      exact Subtype.ext htc
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (circleFunOfPeriodic φ) hf_bij) hf_cont

private lemma circleHomeoOfPeriodic_apply (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hmono : StrictMono φ) (hper : ∀ t, φ (t + 1) = φ t + 1) (t : ℝ) :
    circleHomeoOfPeriodic φ hcont hmono hper (Real.fourierChar t) = Real.fourierChar (φ t) :=
  circleFunOfPeriodic_apply hper t

private noncomputable def unitCircleOfNeZero (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.mpr hz), div_self (norm_ne_zero_iff.mpr hz)])⟩

private noncomputable def radialFun (g : Circle → Circle) (w : Disk) : Disk :=
  if h : w.1 = 0 then ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  else ⟨(‖w.1‖ : ℂ) * (g (unitCircleOfNeZero w.1 h) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.2⟩

private lemma radialFun_continuous (g : Circle → Circle) (hg : Continuous g) :
    Continuous (radialFun g) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw0 : w.1 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun u hu => ?_⟩
    have hnorm_u : ‖u.1‖ < ε := by
      rw [Subtype.dist_eq, hw0, dist_zero_right] at hu
      exact hu
    rw [Subtype.dist_eq]
    have hfw : (radialFun g w).1 = 0 := by simp [radialFun, hw0]
    rw [hfw, dist_zero_right]
    by_cases hu0 : u.1 = 0
    · simp [radialFun, hu0, hε]
    · simp only [radialFun, dif_neg hu0, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hnorm_u
  · have hopen : IsOpen {u : Disk | u.1 ≠ 0} := isOpen_ne.preimage continuous_subtype_val
    let uCircle (u : Disk) : Circle :=
      if h : u.1 = 0 then 1 else unitCircleOfNeZero u.1 h
    have huCircle_cont : ContinuousOn uCircle {u : Disk | u.1 ≠ 0} := by
      have hunit : ContinuousOn (fun u : Disk => u.1 / (‖u.1‖ : ℂ)) {u : Disk | u.1 ≠ 0} :=
        continuous_subtype_val.continuousOn.div
          (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).continuousOn
          (fun u hu => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))
      have hval : ContinuousOn (fun u : Disk => (uCircle u : ℂ)) {u : Disk | u.1 ≠ 0} :=
        hunit.congr fun u hu => by dsimp [uCircle]; rw [dif_neg hu]; rfl
      rw [continuousOn_iff_continuous_domRestrict] at hval ⊢
      exact continuous_induced_rng.mpr hval
    have hcont_on : ContinuousOn (fun u : Disk => (‖u.1‖ : ℂ) * (g (uCircle u) : ℂ))
        {u : Disk | u.1 ≠ 0} :=
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).continuousOn.mul
        ((continuous_subtype_val.comp hg).comp_continuousOn huCircle_cont)
    have hca : ContinuousAt (fun u : Disk => (radialFun g u).1) w := by
      refine (hcont_on.continuousAt (hopen.mem_nhds hw0)).congr ?_
      filter_upwards [hopen.mem_nhds hw0] with u hu
      dsimp [radialFun, uCircle]
      rw [dif_neg hu, dif_neg hu]
    rw [ContinuousAt, nhds_induced Subtype.val (radialFun g w), Filter.tendsto_comap_iff]
    exact hca

private lemma radialFun_comp (g₁ g₂ : Circle → Circle) (hinv : ∀ c, g₁ (g₂ c) = c) (w : Disk) :
    radialFun g₁ (radialFun g₂ w) = w := by
  by_cases hw0 : w.1 = 0
  · apply Subtype.ext; simp [radialFun, hw0]
  · have hfw2_ne : (radialFun g₂ w).1 ≠ 0 := by
      simp only [radialFun, dif_neg hw0]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)) (Circle.coe_ne_zero _)
    have hfw2_norm : ‖(radialFun g₂ w).1‖ = ‖w.1‖ := by
      simp only [radialFun, dif_neg hw0, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hdiv_eq : unitCircleOfNeZero (radialFun g₂ w).1 hfw2_ne = g₂ (unitCircleOfNeZero w.1 hw0) := by
      apply Subtype.ext
      change (radialFun g₂ w).1 / (‖(radialFun g₂ w).1‖ : ℂ) = (g₂ (unitCircleOfNeZero w.1 hw0) : ℂ)
      rw [hfw2_norm]
      simp only [radialFun, dif_neg hw0]
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))]
    apply Subtype.ext
    rw [radialFun, dif_neg hfw2_ne]
    dsimp only
    rw [hfw2_norm, hdiv_eq, hinv]
    change (‖w.1‖ : ℂ) * (w.1 / (‖w.1‖ : ℂ)) = w.1
    exact mul_div_cancel₀ w.1 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))

private noncomputable def radialHomeo (ψ : Circle ≃ₜ Circle) : Disk ≃ₜ Disk :=
  { toFun := radialFun ψ
    invFun := radialFun ψ.symm
    left_inv := radialFun_comp ψ.symm ψ ψ.left_inv
    right_inv := radialFun_comp ψ ψ.symm ψ.right_inv
    continuous_toFun := radialFun_continuous ψ ψ.continuous
    continuous_invFun := radialFun_continuous ψ.symm ψ.symm.continuous }

private lemma radialHomeo_bdyPt (ψ : Circle ≃ₜ Circle) (t : ℝ) :
    radialHomeo ψ (bdyPt t) = ⟨(ψ (Real.fourierChar t) : ℂ), by
      rw [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe]⟩ := by
  have hne : (bdyPt t : ℂ) ≠ 0 := Circle.coe_ne_zero _
  apply Subtype.ext
  change (radialFun ψ (bdyPt t)).1 = (ψ (Real.fourierChar t) : ℂ)
  rw [radialFun, dif_neg hne]
  dsimp only
  rw [bdyPt_norm, Complex.ofReal_one, one_mul]
  congr 2
  apply Subtype.ext
  change (bdyPt t : ℂ) / (‖(bdyPt t : ℂ)‖ : ℂ) = (Real.fourierChar t : ℂ)
  rw [bdyPt_norm, Complex.ofReal_one, div_one]
  rfl

/- 2-piece piecewise-linear periodic homeomorphism mapping [0,a] -> [0,b] and [a,1] -> [b,1] -/

private noncomputable def pwLinearFun (a b : ℝ) (t : ℝ) : ℝ :=
  let k : ℤ := Int.floor t
  let u : ℝ := t - k
  (k : ℝ) + if u ≤ a then (b / a) * u else b + ((1 - b) / (1 - a)) * (u - a)

private lemma pwLinearFun_unit {a b : ℝ} (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    pwLinearFun a b u = if u ≤ a then (b / a) * u else b + ((1 - b) / (1 - a)) * (u - a) := by
  have hfl : Int.floor u = 0 := Int.floor_eq_zero_iff.mpr ⟨hu0, hu1⟩
  simp [pwLinearFun, hfl]

private lemma pwLinearFun_per (a b t : ℝ) : pwLinearFun a b (t + 1) = pwLinearFun a b t + 1 := by
  have hfl : Int.floor (t + 1) = Int.floor t + 1 := Int.floor_add_one t
  simp only [pwLinearFun, hfl]
  have hsub : t + 1 - ((Int.floor t + 1 : ℤ) : ℝ) = t - (Int.floor t : ℝ) := by push_cast; ring
  rw [hsub]
  push_cast
  ring

private lemma pwLinearFun_at_one {a b : ℝ} (ha0 : 0 ≤ a) : pwLinearFun a b 1 = 1 := by
  have h := pwLinearFun_per a b 0
  have h0 : pwLinearFun a b 0 = 0 := by
    rw [pwLinearFun_unit 0 le_rfl zero_lt_one, if_pos ha0, mul_zero]
  have h01 : (0 : ℝ) + 1 = 1 := zero_add 1
  rw [h01, h0, zero_add] at h
  exact h

private lemma pwLinearFun_strictMono {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : StrictMono (pwLinearFun a b) := by
  have hseg : ∀ u v : ℝ, 0 ≤ u → u < v → v < 1 → pwLinearFun a b u < pwLinearFun a b v := by
    intro u v hu0 huv hv1
    rw [pwLinearFun_unit u hu0 (huv.trans hv1), pwLinearFun_unit v (hu0.trans huv.le) hv1]
    have hba : 0 < b / a := div_pos hb0 ha0
    have h1ba : 0 < (1 - b) / (1 - a) := div_pos (by linarith) (by linarith)
    split_ifs with hu hv hv
    · exact mul_lt_mul_of_pos_left huv hba
    · push Not at hv
      have h1 : (b / a) * u ≤ b := by
        calc (b / a) * u ≤ (b / a) * a := mul_le_mul_of_nonneg_left hu hba.le
          _ = b := div_mul_cancel₀ b ha0.ne'
      have h2 : 0 < ((1 - b) / (1 - a)) * (v - a) := mul_pos h1ba (by linarith)
      linarith
    · linarith
    · linarith [mul_lt_mul_of_pos_left (show u - a < v - a by linarith) h1ba]
  have hlt1 : ∀ u : ℝ, 0 ≤ u → u < 1 → pwLinearFun a b u < 1 := by
    intro u hu0 hu1
    rw [pwLinearFun_unit u hu0 hu1]
    have hba : 0 < b / a := div_pos hb0 ha0
    have h1ba : 0 < (1 - b) / (1 - a) := div_pos (by linarith) (by linarith)
    split_ifs with hu
    · have : (b / a) * u ≤ b := by
        calc (b / a) * u ≤ (b / a) * a := mul_le_mul_of_nonneg_left hu hba.le
          _ = b := div_mul_cancel₀ b ha0.ne'
      linarith
    · have : ((1 - b) / (1 - a)) * (u - a) < (1 - b) := by
        calc ((1 - b) / (1 - a)) * (u - a) < ((1 - b) / (1 - a)) * (1 - a) :=
              mul_lt_mul_of_pos_left (by linarith) h1ba
          _ = 1 - b := div_mul_cancel₀ (1 - b) (by linarith)
      linarith
  have hge0 : ∀ u : ℝ, 0 ≤ u → u < 1 → 0 ≤ pwLinearFun a b u := by
    intro u hu0 hu1
    rw [pwLinearFun_unit u hu0 hu1]
    split_ifs with hu
    · exact mul_nonneg (div_nonneg hb0.le ha0.le) hu0
    · push Not at hu
      have : 0 ≤ ((1 - b) / (1 - a)) * (u - a) :=
        mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
  intro s t hst
  set ks := Int.floor s
  set kt := Int.floor t
  have hks_le : ks ≤ kt := Int.floor_mono hst.le
  have hs_eq : pwLinearFun a b s = (ks : ℝ) + pwLinearFun a b (s - ks) := by
    have := periodic_add_int (pwLinearFun_per a b) (s - ks) ks
    rw [sub_add_cancel] at this; linarith
  have ht_eq : pwLinearFun a b t = (kt : ℝ) + pwLinearFun a b (t - kt) := by
    have := periodic_add_int (pwLinearFun_per a b) (t - kt) kt
    rw [sub_add_cancel] at this; linarith
  rw [hs_eq, ht_eq]
  have hs0 : 0 ≤ s - ks := sub_nonneg.mpr (Int.floor_le s)
  have hs1 : s - ks < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s)
  have ht0 : 0 ≤ t - kt := sub_nonneg.mpr (Int.floor_le t)
  have ht1 : t - kt < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  rcases eq_or_lt_of_le hks_le with heq | hlt
  · rw [heq]
    have hsub : s - kt < t - kt := by linarith
    linarith [hseg (s - kt) (t - kt) (heq ▸ hs0) hsub ht1]
  · have h1 : (ks : ℝ) + 1 ≤ (kt : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith [hlt1 (s - ks) hs0 hs1, hge0 (t - kt) ht0 ht1]

private lemma pwLinearFun_continuous {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Continuous (pwLinearFun a b) := by
  have hIcc : ContinuousOn (pwLinearFun a b) (Set.Icc 0 1) := by
    let g1 : ℝ → ℝ := fun u => (b / a) * u
    let g2 : ℝ → ℝ := fun u => b + ((1 - b) / (1 - a)) * (u - a)
    have hg1 : EqOn (pwLinearFun a b) g1 (Set.Icc 0 a) := fun u hu => by
      rw [pwLinearFun_unit u hu.1 (hu.2.trans_lt ha1), if_pos hu.2]
    have hg2 : EqOn (pwLinearFun a b) g2 (Set.Icc a 1) := fun u hu => by
      by_cases hu1 : u = 1
      · subst hu1
        rw [pwLinearFun_at_one ha0.le]
        dsimp [g2]
        rw [div_mul_cancel₀ (1 - b) (by linarith)]
        ring
      · have hlt : u < 1 := lt_of_le_of_ne hu.2 hu1
        rw [pwLinearFun_unit u (ha0.le.trans hu.1) hlt]
        by_cases hua : u = a
        · subst hua
          simp [g2, div_mul_cancel₀ b ha0.ne']
        · rw [if_neg (not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm hua)))]
    have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 a ∪ Set.Icc a 1 :=
      (Set.Icc_union_Icc_eq_Icc ha0.le ha1.le).symm
    rw [hunion]
    exact ((continuous_const.mul continuous_id).continuousOn.congr hg1).union_of_isClosed
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.congr hg2)
      isClosed_Icc isClosed_Icc
  have hshift : ∀ k : ℤ, ContinuousOn (pwLinearFun a b) (Set.Icc (k : ℝ) (k + 1)) := by
    intro k
    have h1 : ContinuousOn (fun t : ℝ => pwLinearFun a b (t - k) + k) (Set.Icc (k : ℝ) (k + 1)) :=
      (hIcc.comp (continuousOn_id.sub continuousOn_const)
        (fun t ht => ⟨by dsimp only [id_eq, Pi.sub_apply]; linarith [ht.1],
          by dsimp only [id_eq, Pi.sub_apply]; linarith [ht.2]⟩)).add continuousOn_const
    refine h1.congr fun t _ => ?_
    have := periodic_add_int (pwLinearFun_per a b) (t - k) k
    rw [sub_add_cancel] at this
    exact this
  rw [continuous_iff_continuousAt]
  intro x
  set k : ℤ := Int.floor x
  have h1 : ContinuousOn (pwLinearFun a b) (Set.Icc ((k - 1 : ℤ) : ℝ) (k + 1)) := by
    have hunion : Set.Icc ((k - 1 : ℤ) : ℝ) (k + 1) = Set.Icc ((k - 1 : ℤ) : ℝ) k ∪ Set.Icc (k : ℝ) (k + 1) := by
      have hle1 : ((k - 1 : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
      have hle2 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      exact (Set.Icc_union_Icc_eq_Icc hle1 hle2).symm
    rw [hunion]
    have hleft := hshift (k - 1)
    have hkeq : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
    rw [hkeq] at hleft
    exact hleft.union_of_isClosed (hshift k) isClosed_Icc isClosed_Icc
  refine h1.continuousAt (Icc_mem_nhds ?_ ?_)
  · have : (k : ℝ) ≤ x := Int.floor_le x
    push_cast; linarith
  · exact Int.lt_floor_add_one x

private noncomputable def pwLinearDiskHomeo {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : Disk ≃ₜ Disk :=
  radialHomeo (circleHomeoOfPeriodic (pwLinearFun a b) (pwLinearFun_continuous ha0 ha1)
    (pwLinearFun_strictMono ha0 ha1 hb0 hb1) (pwLinearFun_per a b))

private lemma pwLinearDiskHomeo_bdyPt {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (t : ℝ) :
    pwLinearDiskHomeo ha0 ha1 hb0 hb1 (bdyPt t) = bdyPt (pwLinearFun a b t) := by
  dsimp [pwLinearDiskHomeo]
  rw [radialHomeo_bdyPt, circleHomeoOfPeriodic_apply]
  rfl

/- Rotation and conjugation homeomorphisms on Disk -/

private noncomputable def rotDisk (θ : ℝ) : Disk ≃ₜ Disk :=
  { toFun := fun w => ⟨(Real.fourierChar θ : ℂ) * w.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, one_mul]
      rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.2⟩
    invFun := fun w => ⟨(Real.fourierChar (-θ) : ℂ) * w.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, one_mul]
      rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.2⟩
    left_inv := fun w => by
      apply Subtype.ext
      dsimp only
      rw [← mul_assoc]
      have h : (Real.fourierChar (-θ) : ℂ) * Real.fourierChar θ = 1 := by
        rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
        have : ↑(2 * Real.pi * -θ) * Complex.I + ↑(2 * Real.pi * θ) * Complex.I = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]
      rw [h, one_mul]
    right_inv := fun w => by
      apply Subtype.ext
      dsimp only
      rw [← mul_assoc]
      have h : (Real.fourierChar θ : ℂ) * Real.fourierChar (-θ) = 1 := by
        rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
        have : ↑(2 * Real.pi * θ) * Complex.I + ↑(2 * Real.pi * -θ) * Complex.I = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]
      rw [h, one_mul]
    continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _ }

private lemma rotDisk_bdyPt (θ t : ℝ) : rotDisk θ (bdyPt t) = bdyPt (t + θ) := by
  apply Subtype.ext
  change (Real.fourierChar θ : ℂ) * Real.fourierChar t = Real.fourierChar (t + θ)
  rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

private noncomputable def conjDisk : Disk ≃ₜ Disk :=
  { toFun := fun w => ⟨starRingEnd ℂ w.1, by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj]
      rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.2⟩
    invFun := fun w => ⟨starRingEnd ℂ w.1, by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj]
      rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.2⟩
    left_inv := fun w => Subtype.ext (Complex.conj_conj w.1)
    right_inv := fun w => Subtype.ext (Complex.conj_conj w.1)
    continuous_toFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk (fun w => by
      change starRingEnd ℂ w.1 ∈ Metric.closedBall (0 : ℂ) 1
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj, ← dist_zero_right]
      exact Metric.mem_closedBall.mp w.2)
    continuous_invFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk (fun w => by
      change starRingEnd ℂ w.1 ∈ Metric.closedBall (0 : ℂ) 1
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj, ← dist_zero_right]
      exact Metric.mem_closedBall.mp w.2) }

private lemma conjDisk_bdyPt (t : ℝ) : conjDisk (bdyPt t) = bdyPt (-t) := by
  apply Subtype.ext
  change starRingEnd ℂ (bdyPt t : ℂ) = bdyPt (-t)
  change starRingEnd ℂ (Real.fourierChar t : ℂ) = Real.fourierChar (-t)
  rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/- Half-disk homeomorphisms h_+ : Disk ~= D_+ and h_- : Disk ~= D_- -/

abbrev UpperHalfDisk : Type := {w : Disk // 0 ≤ w.1.im}
abbrev LowerHalfDisk : Type := {w : Disk // w.1.im ≤ 0}

private lemma disk_re_sq_le_one (w : Disk) : w.1.re ^ 2 ≤ 1 := by
  have h : ‖w.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.2
  have h1 : |w.1.re| ≤ 1 := (Complex.abs_re_le_norm w.1).trans h
  nlinarith [sq_abs w.1.re, abs_nonneg w.1.re]

private lemma disk_im_le_sqrt (w : Disk) : |w.1.im| ≤ Real.sqrt (1 - w.1.re ^ 2) := by
  have h : ‖w.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.2
  have hsq : w.1.re ^ 2 + w.1.im ^ 2 ≤ 1 := by
    have hns : Complex.normSq w.1 = ‖w.1‖ ^ 2 := Complex.normSq_eq_norm_sq w.1
    rw [Complex.normSq_apply] at hns
    nlinarith [norm_nonneg w.1]
  rw [← Real.sqrt_sq (abs_nonneg w.1.im)]
  exact Real.sqrt_le_sqrt (by rw [sq_abs]; linarith)

private lemma mem_disk_of_re_im {x y : ℝ} (hx : x ^ 2 ≤ 1)
    (hy : |y| ≤ Real.sqrt (1 - x ^ 2)) : (⟨x, y⟩ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : x ^ 2 + y ^ 2 ≤ 1 := by
    have h1 : y ^ 2 ≤ 1 - x ^ 2 := by
      have h2 := mul_self_le_mul_self (abs_nonneg y) hy
      rw [Real.mul_self_sqrt (by linarith), ← sq, sq_abs] at h2
      exact h2
    linarith
  have hns : Complex.normSq (⟨x, y⟩ : ℂ) ≤ 1 := by
    rw [Complex.normSq_apply]; simpa [sq] using hsq
  rw [Complex.normSq_eq_norm_sq] at hns
  nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]

private noncomputable def upperHalfHomeo : Disk ≃ₜ UpperHalfDisk :=
  { toFun := fun w =>
      let s := Real.sqrt (1 - w.1.re ^ 2)
      let y' := (w.1.im + s) / 2
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have him : -s ≤ w.1.im ∧ w.1.im ≤ s := abs_le.mp (disk_im_le_sqrt w)
      have hy0 : 0 ≤ y' := by dsimp [y']; linarith
      have hys : y' ≤ s := by dsimp [y']; linarith
      ⟨⟨⟨w.1.re, y'⟩, mem_disk_of_re_im (disk_re_sq_le_one w) (by rw [abs_of_nonneg hy0]; exact hys)⟩, hy0⟩
    invFun := fun u =>
      let s := Real.sqrt (1 - u.1.1.re ^ 2)
      let y := 2 * u.1.1.im - s
      have him : u.1.1.im ≤ s := (abs_le.mp (disk_im_le_sqrt u.1)).2
      ⟨⟨u.1.1.re, y⟩, mem_disk_of_re_im (disk_re_sq_le_one u.1) (abs_le.mpr ⟨by linarith [u.2], by linarith⟩)⟩
    left_inv := fun w => by
      apply Subtype.ext; apply Complex.ext
      · rfl
      · dsimp only; ring
    right_inv := fun u => by
      apply Subtype.ext; apply Subtype.ext; apply Complex.ext
      · rfl
      · dsimp only; ring
    continuous_toFun := by
      have hre : Continuous (fun w : Disk => w.1.re) := Complex.continuous_re.comp continuous_subtype_val
      have him : Continuous (fun w : Disk => w.1.im) := Complex.continuous_im.comp continuous_subtype_val
      have hs : Continuous (fun w : Disk => Real.sqrt (1 - w.1.re ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))
      have hc : Continuous (fun w : Disk => (w.1.re : ℂ) + ((w.1.im + Real.sqrt (1 - w.1.re ^ 2)) / 2 : ℝ) * Complex.I) :=
        (Complex.continuous_ofReal.comp hre).add
          ((Complex.continuous_ofReal.comp ((him.add hs).div_const 2)).mul continuous_const)
      have hcmk : Continuous (fun w : Disk => (⟨w.1.re, (w.1.im + Real.sqrt (1 - w.1.re ^ 2)) / 2⟩ : ℂ)) :=
        hc.congr fun w => by apply Complex.ext <;> simp
      exact (hcmk.subtype_mk _).subtype_mk _
    continuous_invFun := by
      have hre : Continuous (fun u : UpperHalfDisk => u.1.1.re) :=
        Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)
      have him : Continuous (fun u : UpperHalfDisk => u.1.1.im) :=
        Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
      have hs : Continuous (fun u : UpperHalfDisk => Real.sqrt (1 - u.1.1.re ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))
      have hc : Continuous (fun u : UpperHalfDisk =>
          (u.1.1.re : ℂ) + ((2 * u.1.1.im - Real.sqrt (1 - u.1.1.re ^ 2) : ℝ) : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp hre).add
          ((Complex.continuous_ofReal.comp ((continuous_const.mul him).sub hs)).mul continuous_const)
      have hcmk : Continuous (fun u : UpperHalfDisk => (⟨u.1.1.re, 2 * u.1.1.im - Real.sqrt (1 - u.1.1.re ^ 2)⟩ : ℂ)) :=
        hc.congr fun u => by apply Complex.ext <;> simp
      exact hcmk.subtype_mk _ }

private noncomputable def lowerHalfHomeo : Disk ≃ₜ LowerHalfDisk :=
  { toFun := fun w =>
      let s := Real.sqrt (1 - w.1.re ^ 2)
      let y' := (w.1.im - s) / 2
      have him : -s ≤ w.1.im ∧ w.1.im ≤ s := abs_le.mp (disk_im_le_sqrt w)
      have hy0 : y' ≤ 0 := by dsimp [y']; linarith
      have hys : -s ≤ y' := by dsimp [y']; linarith
      ⟨⟨⟨w.1.re, y'⟩, mem_disk_of_re_im (disk_re_sq_le_one w) (abs_le.mpr ⟨hys, by linarith [Real.sqrt_nonneg (1 - w.1.re ^ 2)]⟩)⟩, hy0⟩
    invFun := fun u =>
      let s := Real.sqrt (1 - u.1.1.re ^ 2)
      let y := 2 * u.1.1.im + s
      have him : -s ≤ u.1.1.im := (abs_le.mp (disk_im_le_sqrt u.1)).1
      ⟨⟨u.1.1.re, y⟩, mem_disk_of_re_im (disk_re_sq_le_one u.1) (abs_le.mpr ⟨by linarith, by linarith [u.2]⟩)⟩
    left_inv := fun w => by
      apply Subtype.ext; apply Complex.ext
      · rfl
      · dsimp only; ring
    right_inv := fun u => by
      apply Subtype.ext; apply Subtype.ext; apply Complex.ext
      · rfl
      · dsimp only; ring
    continuous_toFun := by
      have hre : Continuous (fun w : Disk => w.1.re) := Complex.continuous_re.comp continuous_subtype_val
      have him : Continuous (fun w : Disk => w.1.im) := Complex.continuous_im.comp continuous_subtype_val
      have hs : Continuous (fun w : Disk => Real.sqrt (1 - w.1.re ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))
      have hc : Continuous (fun w : Disk => (w.1.re : ℂ) + ((w.1.im - Real.sqrt (1 - w.1.re ^ 2)) / 2 : ℝ) * Complex.I) :=
        (Complex.continuous_ofReal.comp hre).add
          ((Complex.continuous_ofReal.comp ((him.sub hs).div_const 2)).mul continuous_const)
      have hcmk : Continuous (fun w : Disk => (⟨w.1.re, (w.1.im - Real.sqrt (1 - w.1.re ^ 2)) / 2⟩ : ℂ)) :=
        hc.congr fun w => by apply Complex.ext <;> simp
      exact (hcmk.subtype_mk _).subtype_mk _
    continuous_invFun := by
      have hre : Continuous (fun u : LowerHalfDisk => u.1.1.re) :=
        Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)
      have him : Continuous (fun u : LowerHalfDisk => u.1.1.im) :=
        Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
      have hs : Continuous (fun u : LowerHalfDisk => Real.sqrt (1 - u.1.1.re ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))
      have hc : Continuous (fun u : LowerHalfDisk =>
          (u.1.1.re : ℂ) + ((2 * u.1.1.im + Real.sqrt (1 - u.1.1.re ^ 2) : ℝ) : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp hre).add
          ((Complex.continuous_ofReal.comp ((continuous_const.mul him).add hs)).mul continuous_const)
      have hcmk : Continuous (fun u : LowerHalfDisk => (⟨u.1.1.re, 2 * u.1.1.im + Real.sqrt (1 - u.1.1.re ^ 2)⟩ : ℂ)) :=
        hc.congr fun u => by apply Complex.ext <;> simp
      exact hcmk.subtype_mk _ }

private lemma upperHalfHomeo_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (upperHalfHomeo (bdyPt t)).1 = bdyPt t := by
  obtain ⟨hre, him⟩ := bdyPt_re_im t
  have hsin : 0 ≤ Real.sin (2 * Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsqrt : Real.sqrt (1 - Real.cos (2 * Real.pi * t) ^ 2) = Real.sin (2 * Real.pi * t) := by
    rw [show 1 - Real.cos (2 * Real.pi * t) ^ 2 = Real.sin (2 * Real.pi * t) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]]
    exact Real.sqrt_sq hsin
  apply Subtype.ext; apply Complex.ext
  · exact hre.symm ▸ rfl
  · change ((bdyPt t : ℂ).im + Real.sqrt (1 - (bdyPt t : ℂ).re ^ 2)) / 2 = (bdyPt t : ℂ).im
    rw [hre, him, hsqrt]; ring

private lemma upperHalfHomeo_lower {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    ((upperHalfHomeo (bdyPt t)).1 : ℂ) = ⟨Real.cos (2 * Real.pi * t), 0⟩ := by
  obtain ⟨hre, him⟩ := bdyPt_re_im t
  have hsin : Real.sin (2 * Real.pi * t) ≤ 0 := by
    have h1 : 0 ≤ Real.sin (2 * Real.pi * (1 - t)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have h2 : Real.sin (2 * Real.pi * (1 - t)) = -Real.sin (2 * Real.pi * t) := by
      rw [show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring, Real.sin_two_pi_sub]
    linarith
  have hsqrt : Real.sqrt (1 - Real.cos (2 * Real.pi * t) ^ 2) = -Real.sin (2 * Real.pi * t) := by
    rw [show 1 - Real.cos (2 * Real.pi * t) ^ 2 = (-Real.sin (2 * Real.pi * t)) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]]
    exact Real.sqrt_sq (by linarith)
  apply Complex.ext
  · exact hre
  · change ((bdyPt t : ℂ).im + Real.sqrt (1 - (bdyPt t : ℂ).re ^ 2)) / 2 = 0
    rw [hre, him, hsqrt]; ring

private lemma lowerHalfHomeo_lower {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    (lowerHalfHomeo (bdyPt t)).1 = bdyPt t := by
  obtain ⟨hre, him⟩ := bdyPt_re_im t
  have hsin : Real.sin (2 * Real.pi * t) ≤ 0 := by
    have h1 : 0 ≤ Real.sin (2 * Real.pi * (1 - t)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have h2 : Real.sin (2 * Real.pi * (1 - t)) = -Real.sin (2 * Real.pi * t) := by
      rw [show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring, Real.sin_two_pi_sub]
    linarith
  have hsqrt : Real.sqrt (1 - Real.cos (2 * Real.pi * t) ^ 2) = -Real.sin (2 * Real.pi * t) := by
    rw [show 1 - Real.cos (2 * Real.pi * t) ^ 2 = (-Real.sin (2 * Real.pi * t)) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]]
    exact Real.sqrt_sq (by linarith)
  apply Subtype.ext; apply Complex.ext
  · exact hre.symm ▸ rfl
  · change ((bdyPt t : ℂ).im - Real.sqrt (1 - (bdyPt t : ℂ).re ^ 2)) / 2 = (bdyPt t : ℂ).im
    rw [hre, him, hsqrt]; ring

private lemma lowerHalfHomeo_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ((lowerHalfHomeo (bdyPt t)).1 : ℂ) = ⟨Real.cos (2 * Real.pi * t), 0⟩ := by
  obtain ⟨hre, him⟩ := bdyPt_re_im t
  have hsin : 0 ≤ Real.sin (2 * Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsqrt : Real.sqrt (1 - Real.cos (2 * Real.pi * t) ^ 2) = Real.sin (2 * Real.pi * t) := by
    rw [show 1 - Real.cos (2 * Real.pi * t) ^ 2 = Real.sin (2 * Real.pi * t) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]]
    exact Real.sqrt_sq hsin
  apply Complex.ext
  · exact hre
  · change ((bdyPt t : ℂ).im - Real.sqrt (1 - (bdyPt t : ℂ).re ^ 2)) / 2 = 0
    rw [hre, him, hsqrt]; ring

/- Gluing two disks along a semicircle via h_+ and h_- -/

private def GlueTwoRel (p q : Disk ⊕ Disk) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), p = Sum.inl (bdyPt (1 - t)) ∧ q = Sum.inr (bdyPt t)

private noncomputable def glueTwoDisksHomeo : Quot GlueTwoRel ≃ₜ Disk := by
  let f : Disk ⊕ Disk → Disk := Sum.elim (fun w => (upperHalfHomeo w).1) (fun w => (lowerHalfHomeo w).1)
  have hf_cont : Continuous f :=
    (continuous_subtype_val.comp upperHalfHomeo.continuous).sumElim
      (continuous_subtype_val.comp lowerHalfHomeo.continuous)
  have hf_surj : Function.Surjective f := by
    intro w
    rcases le_total 0 w.1.im with him | him
    · exact ⟨Sum.inl (upperHalfHomeo.symm ⟨w, him⟩), by simp [f]⟩
    · exact ⟨Sum.inr (lowerHalfHomeo.symm ⟨w, him⟩), by simp [f]⟩
  have hdiam_eq : ∀ w₁ w₂ : Disk, (upperHalfHomeo w₁).1 = (lowerHalfHomeo w₂).1 →
      ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), w₁ = bdyPt (1 - t) ∧ w₂ = bdyPt t := by
    intro w₁ w₂ heq
    have him1 : 0 ≤ (upperHalfHomeo w₁).1.1.im := (upperHalfHomeo w₁).2
    have him2 : (lowerHalfHomeo w₂).1.1.im ≤ 0 := (lowerHalfHomeo w₂).2
    have him0 : (upperHalfHomeo w₁).1.1.im = 0 := le_antisymm (heq ▸ him2) him1
    have hre_eq : w₁.1.re = w₂.1.re := by
      have := congrArg (fun z : Disk => z.1.re) heq
      exact this
    have h1_im : w₁.1.im = -Real.sqrt (1 - w₁.1.re ^ 2) := by
      change (w₁.1.im + Real.sqrt (1 - w₁.1.re ^ 2)) / 2 = 0 at him0
      linarith
    have h2_im : w₂.1.im = Real.sqrt (1 - w₂.1.re ^ 2) := by
      have him0' : (lowerHalfHomeo w₂).1.1.im = 0 := heq ▸ him0
      change (w₂.1.im - Real.sqrt (1 - w₂.1.re ^ 2)) / 2 = 0 at him0'
      linarith
    have hx_le : |w₂.1.re| ≤ 1 := by
      have := disk_re_sq_le_one w₂
      nlinarith [sq_abs w₂.1.re, abs_nonneg w₂.1.re]
    set t : ℝ := Real.arccos w₂.1.re / (2 * Real.pi)
    have ht0 : 0 ≤ t := div_nonneg (Real.arccos_nonneg _) (by positivity)
    have ht1 : t ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith [Real.arccos_le_pi w₂.1.re]
    have hcos : Real.cos (2 * Real.pi * t) = w₂.1.re := by
      dsimp [t]
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
        Real.cos_arccos (abs_le.mp hx_le).1 (abs_le.mp hx_le).2]
    have hsin : Real.sin (2 * Real.pi * t) = Real.sqrt (1 - w₂.1.re ^ 2) := by
      dsimp [t]
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Real.sin_arccos]
    refine ⟨t, ⟨ht0, ht1⟩, ?_, ?_⟩
    · apply Subtype.ext; apply Complex.ext
      · rw [(bdyPt_re_im (1 - t)).1, show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring,
          Real.cos_two_pi_sub, hcos, hre_eq]
      · rw [(bdyPt_re_im (1 - t)).2, show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring,
          Real.sin_two_pi_sub, hsin, h1_im, hre_eq]
    · apply Subtype.ext; apply Complex.ext
      · rw [(bdyPt_re_im t).1, hcos]
      · rw [(bdyPt_re_im t).2, hsin, h2_im]
  have hf_ker : ∀ p q, f p = f q ↔ Relation.EqvGen GlueTwoRel p q := by
    intro p q
    constructor
    · intro heq
      cases p with
      | inl w₁ =>
        cases q with
        | inl w₂ =>
          have : upperHalfHomeo w₁ = upperHalfHomeo w₂ := Subtype.ext heq
          rw [upperHalfHomeo.injective this]
          exact Relation.EqvGen.refl _
        | inr w₂ =>
          obtain ⟨t, ht, rfl, rfl⟩ := hdiam_eq w₁ w₂ heq
          exact Relation.EqvGen.rel _ _ ⟨t, ht, rfl, rfl⟩
      | inr w₁ =>
        cases q with
        | inl w₂ =>
          obtain ⟨t, ht, rfl, rfl⟩ := hdiam_eq w₂ w₁ heq.symm
          exact (Relation.EqvGen.rel _ _ ⟨t, ht, rfl, rfl⟩).symm
        | inr w₂ =>
          have : lowerHalfHomeo w₁ = lowerHalfHomeo w₂ := Subtype.ext heq
          rw [lowerHalfHomeo.injective this]
          exact Relation.EqvGen.refl _
    · intro hrel
      induction hrel with
      | rel _ _ h =>
        rcases h with ⟨t, ht, rfl, rfl⟩
        apply Subtype.ext
        dsimp [f]
        rw [upperHalfHomeo_lower (by linarith [ht.2]) (by linarith [ht.1]),
          lowerHalfHomeo_upper ht.1 ht.2]
        congr 1
        rw [show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring, Real.cos_two_pi_sub]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact quotHomeoOfSurj f hf_cont hf_surj hf_ker

/- Zipping homeomorphism w |-> (h_+ w)^2 collapsing bottom semicircle (1/2 + s ~ 1 - s) -/

private def ZipRel (u v : Disk) : Prop :=
  ∃ s ∈ Set.Icc (0 : ℝ) (1 / 4), u = bdyPt (1 / 2 + s) ∧ v = bdyPt (1 - s)

private noncomputable def zipDiskHomeo : Quot ZipRel ≃ₜ Disk := by
  let f : Disk → Disk := fun w => ⟨(upperHalfHomeo w).1.1 ^ 2, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow]
    have h1 : ‖(upperHalfHomeo w).1.1‖ ≤ 1 := by
      rw [← dist_zero_right]; exact Metric.mem_closedBall.mp (upperHalfHomeo w).1.2
    nlinarith [norm_nonneg (upperHalfHomeo w).1.1]⟩
  have hf_cont : Continuous f :=
    ((continuous_subtype_val.comp (continuous_subtype_val.comp upperHalfHomeo.continuous)).pow 2).subtype_mk _
  have hf_surj : Function.Surjective f := by
    intro z
    by_cases hz0 : z.1 = 0
    · refine ⟨upperHalfHomeo.symm ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, le_rfl⟩, ?_⟩
      apply Subtype.ext; simp [f, hz0]
    · have hz_norm : ‖z.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp z.2
      have hu_norm : ‖z.1 / (‖z.1‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hz0),
          div_self (norm_ne_zero_iff.mpr hz0)]
      obtain ⟨t, ht, htc⟩ := exists_bdyPt_of_norm_eq_one hu_norm
      let r : ℝ := Real.sqrt ‖z.1‖
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hr1 : r ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hz_norm
      let uC : ℂ := (r : ℂ) * (bdyPt (t / 2) : ℂ)
      have huC_mem : uC ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, bdyPt_norm, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
        exact hr1
      have huC_im : 0 ≤ uC.im := by
        dsimp [uC]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          (bdyPt_re_im (t / 2)).2]
        exact mul_nonneg hr0 (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, Real.pi_pos])
          (by nlinarith [ht.2, Real.pi_pos]))
      refine ⟨upperHalfHomeo.symm ⟨⟨uC, huC_mem⟩, huC_im⟩, ?_⟩
      apply Subtype.ext
      dsimp [f]
      rw [upperHalfHomeo.apply_symm_apply]
      dsimp [uC]
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg z.1)]
      have hsq : (bdyPt (t / 2) : ℂ) ^ 2 = bdyPt t := by
        change (Real.fourierChar (t / 2) : ℂ) ^ 2 = Real.fourierChar t
        rw [sq, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hsq, htc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))]
  have hf_ker : ∀ w₁ w₂, f w₁ = f w₂ ↔ Relation.EqvGen ZipRel w₁ w₂ := by
    intro w₁ w₂
    constructor
    · intro heq
      have hsq : (upperHalfHomeo w₁).1.1 ^ 2 = (upperHalfHomeo w₂).1.1 ^ 2 := congrArg Subtype.val heq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · have : upperHalfHomeo w₁ = upperHalfHomeo w₂ := Subtype.ext (Subtype.ext hpos)
        rw [upperHalfHomeo.injective this]
        exact Relation.EqvGen.refl _
      · have him1 : 0 ≤ (upperHalfHomeo w₁).1.1.im := (upperHalfHomeo w₁).2
        have him2 : 0 ≤ (upperHalfHomeo w₂).1.1.im := (upperHalfHomeo w₂).2
        have him_neg : (upperHalfHomeo w₁).1.1.im = -(upperHalfHomeo w₂).1.1.im := by
          simpa using congrArg Complex.im hneg
        have him1_0 : (upperHalfHomeo w₁).1.1.im = 0 := by linarith
        have him2_0 : (upperHalfHomeo w₂).1.1.im = 0 := by linarith
        have hre_neg : w₁.1.re = -w₂.1.re := by
          have := congrArg Complex.re hneg
          simpa [upperHalfHomeo] using this
        have hw1_im : w₁.1.im = -Real.sqrt (1 - w₁.1.re ^ 2) := by
          change (w₁.1.im + Real.sqrt (1 - w₁.1.re ^ 2)) / 2 = 0 at him1_0; linarith
        have hw2_im : w₂.1.im = -Real.sqrt (1 - w₂.1.re ^ 2) := by
          change (w₂.1.im + Real.sqrt (1 - w₂.1.re ^ 2)) / 2 = 0 at him2_0; linarith
        have hre_abs : |w₂.1.re| ≤ 1 := by
          have := disk_re_sq_le_one w₂; nlinarith [sq_abs w₂.1.re, abs_nonneg w₂.1.re]
        have hpair : ∀ u v : Disk, u.1.re = -v.1.re → 0 ≤ v.1.re →
            u.1.im = -Real.sqrt (1 - u.1.re ^ 2) → v.1.im = -Real.sqrt (1 - v.1.re ^ 2) →
            ZipRel u v := by
          intro u v huv hv0 huim hvim
          have hv1 : v.1.re ≤ 1 := by
            have := disk_re_sq_le_one v; nlinarith
          set s : ℝ := Real.arccos v.1.re / (2 * Real.pi)
          have hs0 : 0 ≤ s := div_nonneg (Real.arccos_nonneg _) (by positivity)
          have hs1 : s ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
            have : Real.arccos v.1.re ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hv0
            linarith
          have hcos : Real.cos (2 * Real.pi * s) = v.1.re := by
            dsimp [s]
            rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
              Real.cos_arccos (by linarith) hv1]
          have hsin : Real.sin (2 * Real.pi * s) = Real.sqrt (1 - v.1.re ^ 2) := by
            dsimp [s]
            rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Real.sin_arccos]
          refine ⟨s, ⟨hs0, hs1⟩, ?_, ?_⟩
          · apply Subtype.ext; apply Complex.ext
            · rw [(bdyPt_re_im (1 / 2 + s)).1,
                show 2 * Real.pi * (1 / 2 + s) = 2 * Real.pi * s + Real.pi by ring,
                Real.cos_add_pi, hcos, huv]
            · rw [(bdyPt_re_im (1 / 2 + s)).2,
                show 2 * Real.pi * (1 / 2 + s) = 2 * Real.pi * s + Real.pi by ring,
                Real.sin_add_pi, hsin, huim, huv, neg_sq]
          · apply Subtype.ext; apply Complex.ext
            · rw [(bdyPt_re_im (1 - s)).1,
                show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring,
                Real.cos_two_pi_sub, hcos]
            · rw [(bdyPt_re_im (1 - s)).2,
                show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring,
                Real.sin_two_pi_sub, hsin, hvim]
        rcases le_total 0 w₂.1.re with h2 | h2
        · exact Relation.EqvGen.rel _ _ (hpair w₁ w₂ hre_neg h2 hw1_im hw2_im)
        · exact (Relation.EqvGen.rel _ _ (hpair w₂ w₁ (by linarith) (by linarith) hw2_im hw1_im)).symm
    · intro hrel
      induction hrel with
      | rel _ _ h =>
        rcases h with ⟨s, hs, rfl, rfl⟩
        apply Subtype.ext
        change ((upperHalfHomeo (bdyPt (1 / 2 + s))).1 : ℂ) ^ 2 = ((upperHalfHomeo (bdyPt (1 - s))).1 : ℂ) ^ 2
        rw [upperHalfHomeo_lower (by linarith [hs.1]) (by linarith [hs.2]),
          upperHalfHomeo_lower (by linarith [hs.2]) (by linarith [hs.1])]
        have hcos1 : Real.cos (2 * Real.pi * (1 / 2 + s)) = -Real.cos (2 * Real.pi * s) := by
          rw [show 2 * Real.pi * (1 / 2 + s) = 2 * Real.pi * s + Real.pi by ring, Real.cos_add_pi]
        have hcos2 : Real.cos (2 * Real.pi * (1 - s)) = Real.cos (2 * Real.pi * s) := by
          rw [show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring, Real.cos_two_pi_sub]
        rw [hcos1, hcos2]
        apply Complex.ext <;> simp [sq]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact quotHomeoOfSurj f hf_cont hf_surj hf_ker

private lemma zipDiskHomeo_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    zipDiskHomeo (Quot.mk ZipRel (bdyPt t)) = bdyPt (2 * t) := by
  apply Subtype.ext
  change ((upperHalfHomeo (bdyPt t)).1 : ℂ) ^ 2 = bdyPt (2 * t)
  rw [upperHalfHomeo_upper ht0 ht1]
  change (Real.fourierChar t : ℂ) ^ 2 = Real.fourierChar (2 * t)
  rw [sq, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

/- Explicit homeomorphism from the 2-gon Disk / (z ~ conj z on boundary) onto S^2 -/


end DiskSurgery

section PolygonMoves

private lemma pwLinearFun_le {a b u : ℝ} (ha1 : a < 1) (hu0 : 0 ≤ u) (hua : u ≤ a) :
    pwLinearFun a b u = (b / a) * u := by
  rw [pwLinearFun_unit u hu0 (hua.trans_lt ha1), if_pos hua]

private lemma pwLinearFun_ge {a b u : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hau : a ≤ u) (hu1 : u ≤ 1) :
    pwLinearFun a b u = b + ((1 - b) / (1 - a)) * (u - a) := by
  by_cases h1 : u = 1
  · subst h1
    rw [pwLinearFun_at_one ha0.le, div_mul_cancel₀ (1 - b) (by linarith)]
    ring
  · have hlt : u < 1 := lt_of_le_of_ne hu1 h1
    rw [pwLinearFun_unit u (ha0.le.trans hau) hlt]
    by_cases hua : u = a
    · subst hua; rw [if_pos le_rfl, div_mul_cancel₀ b ha0.ne']; ring
    · rw [if_neg (not_le.mpr (lt_of_le_of_ne hau (Ne.symm hua)))]

private lemma pwLinearFun_symm_apply {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (t : ℝ) :
    pwLinearFun b a (pwLinearFun a b t) = t := by
  set k : ℤ := Int.floor t
  set u : ℝ := t - k
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le t)
  have hu1 : u < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  have ht_eq : t = u + k := by dsimp [u]; ring
  rw [ht_eq, periodic_add_int (pwLinearFun_per a b), periodic_add_int (pwLinearFun_per b a)]
  congr 1
  rcases le_total u a with hua | hau
  · rw [pwLinearFun_le ha1 hu0 hua]
    have hlo : 0 ≤ (b / a) * u := mul_nonneg (div_nonneg hb0.le ha0.le) hu0
    have hhi : (b / a) * u ≤ b := by
      calc (b / a) * u ≤ (b / a) * a := mul_le_mul_of_nonneg_left hua (div_nonneg hb0.le ha0.le)
        _ = b := div_mul_cancel₀ b ha0.ne'
    rw [pwLinearFun_le hb1 hlo hhi]
    field_simp [ha0.ne', hb0.ne']
  · rw [pwLinearFun_ge ha0 ha1 hau hu1.le]
    have hlo : b ≤ b + ((1 - b) / (1 - a)) * (u - a) := by
      have : 0 ≤ ((1 - b) / (1 - a)) * (u - a) :=
        mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    have hhi : b + ((1 - b) / (1 - a)) * (u - a) ≤ 1 := by
      have : ((1 - b) / (1 - a)) * (u - a) ≤ ((1 - b) / (1 - a)) * (1 - a) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
      rw [div_mul_cancel₀ (1 - b) (by linarith)] at this
      linarith
    rw [pwLinearFun_ge hb0 hb1 hlo hhi]
    have h1a : 1 - a ≠ 0 := by linarith
    have h1b : 1 - b ≠ 0 := by linarith
    field_simp [h1a, h1b]
    ring

private lemma pwLinearDiskHomeo_symm_bdyPt {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (t : ℝ) :
    (pwLinearDiskHomeo ha0 ha1 hb0 hb1).symm (bdyPt t) = bdyPt (pwLinearFun b a t) := by
  apply (pwLinearDiskHomeo ha0 ha1 hb0 hb1).injective
  rw [Homeomorph.apply_symm_apply, pwLinearDiskHomeo_bdyPt, pwLinearFun_symm_apply hb0 hb1 ha0 ha1]

private noncomputable def quotHomeoOfSurjQuot {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CompactSpace α] [T2Space β] {rα : α → α → Prop} {rβ : β → β → Prop}
    (g : α → β) (hg_cont : Continuous g) (hg_surj : Function.Surjective g)
    (hker : ∀ a₁ a₂, g a₁ = g a₂ → Relation.EqvGen rα a₁ a₂)
    (hfwd : ∀ a₁ a₂, rα a₁ a₂ → Relation.EqvGen rβ (g a₁) (g a₂))
    (hbwd : ∀ b₁ b₂, rβ b₁ b₂ → ∃ a₁ a₂, g a₁ = b₁ ∧ g a₂ = b₂ ∧ Relation.EqvGen rα a₁ a₂) :
    Quot rα ≃ₜ Quot rβ := by
  let e : Quot (fun a₁ a₂ => g a₁ = g a₂) ≃ₜ β :=
    quotHomeoOfSurj g hg_cont hg_surj (fun a₁ a₂ =>
      ⟨fun h => Relation.EqvGen.rel _ _ h, fun h => by
        induction h with
        | rel _ _ h => exact h
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2⟩)
  let q_of_β : β → Quot rα :=
    fun b => Quot.lift (Quot.mk rα) (fun a₁ a₂ h => eqvGen_quot_eq (hker a₁ a₂ h)) (e.symm b)
  have hq_cont : Continuous q_of_β :=
    (continuous_quot_lift _ continuous_quot_mk).comp e.symm.continuous
  have hq_g : ∀ a, q_of_β (g a) = Quot.mk rα a := by
    intro a
    have h1 : e (Quot.mk (fun a₁ a₂ => g a₁ = g a₂) a) = g a := rfl
    dsimp [q_of_β]
    rw [← h1, e.symm_apply_apply]
  have hq_resp : ∀ b₁ b₂, rβ b₁ b₂ → q_of_β b₁ = q_of_β b₂ := by
    intro b₁ b₂ hr
    obtain ⟨a₁, a₂, rfl, rfl, hα⟩ := hbwd b₁ b₂ hr
    rw [hq_g, hq_g]
    exact eqvGen_quot_eq hα
  exact
    { toFun := Quot.lift (fun a => Quot.mk rβ (g a)) (fun a₁ a₂ h => eqvGen_quot_eq (hfwd a₁ a₂ h))
      invFun := Quot.lift q_of_β hq_resp
      left_inv := fun x => by
        induction x using Quot.ind with | _ a =>
        change q_of_β (g a) = Quot.mk rα a
        exact hq_g a
      right_inv := fun y => by
        induction y using Quot.ind with | _ b =>
        obtain ⟨a, rfl⟩ := hg_surj b
        change Quot.lift (fun a => Quot.mk rβ (g a)) _ (q_of_β (g a)) = Quot.mk rβ (g a)
        rw [hq_g]
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp hg_cont)
      continuous_invFun := continuous_quot_lift _ hq_cont }

inductive PolyEdge : Type
  | pair (lbl : ℕ) (dir : Bool)
  | free (id : ℕ)
  deriving DecidableEq

private def flipEdge : PolyEdge → PolyEdge
  | .pair l d => .pair l (!d)
  | .free id => .free id

private def revWord (W : List PolyEdge) : List PolyEdge := W.reverse.map flipEdge

private def flipLabelEdge (l₀ : ℕ) : PolyEdge → PolyEdge
  | .pair l d => if l = l₀ then .pair l (!d) else .pair l d
  | .free id => .free id

private def flipLabel (l₀ : ℕ) (W : List PolyEdge) : List PolyEdge := W.map (flipLabelEdge l₀)

private def hasLabel (l : ℕ) : PolyEdge → Bool
  | .pair l' _ => l' == l
  | .free _ => false

private def labelCount (l : ℕ) (W : List PolyEdge) : ℕ := W.countP (hasLabel l)

private def ValidWord (W : List PolyEdge) : Prop :=
  2 ≤ W.length ∧ ∀ l : ℕ, labelCount l W = 0 ∨ labelCount l W = 2

private lemma revWord_length (W : List PolyEdge) : (revWord W).length = W.length := by
  simp [revWord]

private lemma flipEdge_invol (e : PolyEdge) : flipEdge (flipEdge e) = e := by
  cases e <;> simp [flipEdge]

private lemma revWord_invol (W : List PolyEdge) : revWord (revWord W) = W := by
  simp [revWord, List.map_reverse, List.map_map, Function.comp_def, flipEdge_invol]

private lemma revWord_append (U V : List PolyEdge) :
    revWord (U ++ V) = revWord V ++ revWord U := by
  simp [revWord]

private lemma labelCount_eq_zero_iff (l : ℕ) (W : List PolyEdge) :
    labelCount l W = 0 ↔ ∀ (i : Fin W.length) (d : Bool), W[i] ≠ .pair l d := by
  simp only [labelCount, List.countP_eq_zero]
  constructor
  · intro h i d heq
    have hm : W[i] ∈ W := List.getElem_mem i.2
    have := h _ hm
    rw [heq] at this
    simp [hasLabel] at this
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    cases he' : W[i] with
    | pair l' d =>
      simp only [hasLabel, beq_iff_eq]
      intro hl; subst hl
      exact h ⟨i, hi⟩ d he'
    | free _ => simp [hasLabel]

private lemma labelCount_revWord (l : ℕ) (W : List PolyEdge) :
    labelCount l (revWord W) = labelCount l W := by
  simp only [labelCount, revWord, List.countP_map, List.countP_reverse]
  congr 1; funext e; cases e <;> simp [flipEdge, hasLabel]

private lemma labelCount_flipLabel (l l₀ : ℕ) (W : List PolyEdge) :
    labelCount l (flipLabel l₀ W) = labelCount l W := by
  simp only [labelCount, flipLabel, List.countP_map]
  congr 1; funext e; cases e with
  | pair l' d => dsimp [flipLabelEdge, hasLabel]; split_ifs <;> rfl
  | free _ => rfl

private lemma labelCount_append (l : ℕ) (U V : List PolyEdge) :
    labelCount l (U ++ V) = labelCount l U + labelCount l V :=
  List.countP_append

private noncomputable def edgeParam (L k : ℕ) (d : Bool) (x : ℝ) : ℝ :=
  ((k : ℝ) + if d then x else 1 - x) / (L : ℝ)

private lemma edgeParam_mem_Icc {L k : ℕ} (hk : k < L) (d : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    edgeParam L k d x ∈ Set.Icc (0 : ℝ) 1 := by
  have hL : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hk1 : (k : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hk
  dsimp [edgeParam]
  constructor
  · apply div_nonneg _ hL.le
    cases d <;> simp <;> linarith [hx.1, hx.2, Nat.cast_nonneg (α := ℝ) k]
  · rw [div_le_one hL]
    cases d <;> simp <;> linarith [hx.1, hx.2]

private lemma edgeParam_sub_one_dir (L k : ℕ) (d : Bool) (x : ℝ) :
    edgeParam L k (!d) (1 - x) = edgeParam L k d x := by
  cases d <;> simp [edgeParam]

private def WordRel (W : List PolyEdge) (u v : Disk) : Prop :=
  ∃ (i j : Fin W.length) (l : ℕ) (d₁ d₂ : Bool) (x : ℝ),
    i ≠ j ∧ W[i] = .pair l d₁ ∧ W[j] = .pair l d₂ ∧
    x ∈ Set.Icc (0 : ℝ) 1 ∧
    u = bdyPt (edgeParam W.length i.1 d₁ x) ∧
    v = bdyPt (edgeParam W.length j.1 d₂ x)

abbrev PolySpace (W : List PolyEdge) : Type := Quot (WordRel W)

private def MultiWordRel (Ps : List (List PolyEdge)) (p q : Fin Ps.length × Disk) : Prop :=
  ∃ (a b : Fin Ps.length) (i : Fin Ps[a].length) (j : Fin Ps[b].length)
    (l : ℕ) (d₁ d₂ : Bool) (x : ℝ),
    (a.1 ≠ b.1 ∨ i.1 ≠ j.1) ∧
    Ps[a][i] = .pair l d₁ ∧ Ps[b][j] = .pair l d₂ ∧
    x ∈ Set.Icc (0 : ℝ) 1 ∧
    p = (a, bdyPt (edgeParam Ps[a].length i.1 d₁ x)) ∧
    q = (b, bdyPt (edgeParam Ps[b].length j.1 d₂ x))

abbrev MultiPolySpace (Ps : List (List PolyEdge)) : Type := Quot (MultiWordRel Ps)

private noncomputable def multiPoly_singleton (W : List PolyEdge) :
    MultiPolySpace [W] ≃ₜ PolySpace W := by
  let e : Fin 1 × Disk ≃ₜ Disk :=
    { toFun := fun p => p.2
      invFun := fun w => (0, w)
      left_inv := fun ⟨a, w⟩ => by fin_cases a; rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd
      continuous_invFun := continuous_const.prodMk continuous_id }
  refine quotHomeoOfHomeo e ?_ ?_
  · rintro ⟨a, u⟩ ⟨b, v⟩ ⟨a', b', i, j, l, d₁, d₂, x, hne, hi, hj, hx, hp, hq⟩
    have ha : a = a' := (Prod.mk.inj hp).1
    have hb : b = b' := (Prod.mk.inj hq).1
    have hu : u = bdyPt (edgeParam ([W][a']).length i.1 d₁ x) := (Prod.mk.inj hp).2
    have hv : v = bdyPt (edgeParam ([W][b']).length j.1 d₂ x) := (Prod.mk.inj hq).2
    fin_cases a'; fin_cases b'
    have hij : i ≠ j := by
      intro h; rcases hne with h1 | h2
      · exact h1 rfl
      · exact h2 (congrArg Fin.val h)
    exact Relation.EqvGen.rel _ _ ⟨i, j, l, d₁, d₂, x, hij, hi, hj, hx, hu, hv⟩
  · rintro u v ⟨i, j, l, d₁, d₂, x, hij, hi, hj, hx, hu, hv⟩
    exact Relation.EqvGen.rel _ _ ⟨0, 0, i, j, l, d₁, d₂, x, Or.inr (Fin.val_ne_of_ne hij), hi, hj, hx,
      Prod.ext rfl hu, Prod.ext rfl hv⟩

private lemma list_getElem_congr {α : Type*} (L : List α) {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (h₁ : k₁ < L.length) (h₂ : k₂ < L.length) : L[k₁]'h₁ = L[k₂]'h₂ := by
  subst h; rfl

private lemma bdyPt_edgeParam_congr {L₁ L₂ k₁ k₂ : ℕ} {d₁ d₂ : Bool} {x₁ x₂ : ℝ}
    (hL : L₁ = L₂) (hk : k₁ = k₂) (hd : d₁ = d₂) (hx : x₁ = x₂) :
    bdyPt (edgeParam L₁ k₁ d₁ x₁) = bdyPt (edgeParam L₂ k₂ d₂ x₂) := by
  subst hL hk hd hx; rfl

private lemma getElem_of_list_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂)
    (k : ℕ) (hk₁ : k < L₁.length) (hk₂ : k < L₂.length) : L₁[k]'hk₁ = L₂[k]'hk₂ := by
  subst h; rfl

private noncomputable def multiPoly_perm {Ps Qs : List (List PolyEdge)}
    (σ : Fin Ps.length ≃ Fin Qs.length) (hσ : ∀ a, Qs[σ a] = Ps[a]) :
    MultiPolySpace Ps ≃ₜ MultiPolySpace Qs := by
  let e : Fin Ps.length × Disk ≃ₜ Fin Qs.length × Disk :=
    Homeomorph.prodCongr (Equiv.toHomeomorphOfDiscrete σ) (Homeomorph.refl Disk)
  refine quotHomeoOfHomeo e ?_ ?_
  · rintro p q ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
    let i' : Fin Qs[σ a].length := ⟨i.1, (hσ a).symm ▸ i.2⟩
    let j' : Fin Qs[σ b].length := ⟨j.1, (hσ b).symm ▸ j.2⟩
    have hi' : Qs[σ a][i'] = .pair l d₁ :=
      (getElem_of_list_eq (hσ a) i.1 i'.2 i.2).trans hi
    have hj' : Qs[σ b][j'] = .pair l d₂ :=
      (getElem_of_list_eq (hσ b) j.1 j'.2 j.2).trans hj
    have hne' : (σ a).1 ≠ (σ b).1 ∨ i'.1 ≠ j'.1 := by
      rcases hne with h1 | h2
      · left; intro h; exact h1 (congrArg Fin.val (σ.injective (Fin.ext h)))
      · exact Or.inr h2
    have hlenA : Qs[(σ a).1].length = Ps[a.1].length := congrArg List.length (hσ a)
    have hlenB : Qs[(σ b).1].length = Ps[b.1].length := congrArg List.length (hσ b)
    exact Relation.EqvGen.rel _ _ ⟨σ a, σ b, i', j', l, d₁, d₂, x, hne', hi', hj', hx,
      Prod.ext rfl (by change bdyPt (edgeParam Ps[a.1].length i.1 d₁ x) = bdyPt (edgeParam Qs[(σ a).1].length i.1 d₁ x); rw [hlenA]),
      Prod.ext rfl (by change bdyPt (edgeParam Ps[b.1].length j.1 d₂ x) = bdyPt (edgeParam Qs[(σ b).1].length j.1 d₂ x); rw [hlenB])⟩
  · rintro p q ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
    have hinv : ∀ c, Ps[σ.symm c] = Qs[c] := fun c => by simpa using (hσ (σ.symm c)).symm
    let i' : Fin Ps[σ.symm a].length := ⟨i.1, (hinv a).symm ▸ i.2⟩
    let j' : Fin Ps[σ.symm b].length := ⟨j.1, (hinv b).symm ▸ j.2⟩
    have hi' : Ps[σ.symm a][i'] = .pair l d₁ :=
      (getElem_of_list_eq (hinv a) i.1 i'.2 i.2).trans hi
    have hj' : Ps[σ.symm b][j'] = .pair l d₂ :=
      (getElem_of_list_eq (hinv b) j.1 j'.2 j.2).trans hj
    have hne' : (σ.symm a).1 ≠ (σ.symm b).1 ∨ i'.1 ≠ j'.1 := by
      rcases hne with h1 | h2
      · left; intro h; exact h1 (congrArg Fin.val (σ.symm.injective (Fin.ext h)))
      · exact Or.inr h2
    have hlenA : Ps[(σ.symm a).1].length = Qs[a.1].length := congrArg List.length (hinv a)
    have hlenB : Ps[(σ.symm b).1].length = Qs[b.1].length := congrArg List.length (hinv b)
    exact Relation.EqvGen.rel _ _ ⟨σ.symm a, σ.symm b, i', j', l, d₁, d₂, x, hne', hi', hj', hx,
      Prod.ext rfl (by change bdyPt (edgeParam Qs[a.1].length i.1 d₁ x) = bdyPt (edgeParam Ps[(σ.symm a).1].length i.1 d₁ x); rw [hlenA]),
      Prod.ext rfl (by change bdyPt (edgeParam Qs[b.1].length j.1 d₂ x) = bdyPt (edgeParam Ps[(σ.symm b).1].length j.1 d₂ x); rw [hlenB])⟩

private noncomputable def multiPoly_mapHead {W₁ W₂ : List PolyEdge} (rest : List (List PolyEdge))
    (hDisk : Disk ≃ₜ Disk)
    (h12 : ∀ (i : Fin W₁.length) (l : ℕ) (d : Bool) (x : ℝ),
      W₁[i] = .pair l d → x ∈ Set.Icc (0 : ℝ) 1 →
      ∃ (i' : Fin W₂.length) (d' : Bool), W₂[i'] = .pair l d' ∧
        hDisk (bdyPt (edgeParam W₁.length i.1 d x)) = bdyPt (edgeParam W₂.length i'.1 d' x) ∧
        (∀ (j : Fin W₁.length) (d₂ : Bool), W₁[j] = .pair l d₂ → i ≠ j →
          ∃ (j' : Fin W₂.length) (d₂' : Bool), i' ≠ j' ∧ W₂[j'] = .pair l d₂' ∧
            hDisk (bdyPt (edgeParam W₁.length j.1 d₂ x)) = bdyPt (edgeParam W₂.length j'.1 d₂' x)))
    (h21 : ∀ (i : Fin W₂.length) (l : ℕ) (d : Bool) (x : ℝ),
      W₂[i] = .pair l d → x ∈ Set.Icc (0 : ℝ) 1 →
      ∃ (i' : Fin W₁.length) (d' : Bool), W₁[i'] = .pair l d' ∧
        hDisk.symm (bdyPt (edgeParam W₂.length i.1 d x)) = bdyPt (edgeParam W₁.length i'.1 d' x) ∧
        (∀ (j : Fin W₂.length) (d₂ : Bool), W₂[j] = .pair l d₂ → i ≠ j →
          ∃ (j' : Fin W₁.length) (d₂' : Bool), i' ≠ j' ∧ W₁[j'] = .pair l d₂' ∧
            hDisk.symm (bdyPt (edgeParam W₂.length j.1 d₂ x)) = bdyPt (edgeParam W₁.length j'.1 d₂' x))) :
    MultiPolySpace (W₁ :: rest) ≃ₜ MultiPolySpace (W₂ :: rest) := by
  let eFun : Fin (W₁ :: rest).length × Disk → Fin (W₂ :: rest).length × Disk := fun p =>
    (⟨p.1.1, by simpa using p.1.2⟩, if p.1.1 = 0 then hDisk p.2 else p.2)
  let eInv : Fin (W₂ :: rest).length × Disk → Fin (W₁ :: rest).length × Disk := fun p =>
    (⟨p.1.1, by simpa using p.1.2⟩, if p.1.1 = 0 then hDisk.symm p.2 else p.2)
  have he_cont : Continuous eFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_of_discreteTopology (f := fun a : Fin (W₁ :: rest).length =>
        (⟨a.1, by simpa using a.2⟩ : Fin (W₂ :: rest).length))).comp continuous_fst
    · rw [continuous_iff_continuousAt]
      intro ⟨a, w⟩
      have hopen : IsOpen ({p : Fin (W₁ :: rest).length × Disk | p.1 = a}) :=
        (isOpen_discrete {a}).preimage continuous_fst
      by_cases ha0 : a.1 = 0
      · refine ((hDisk.continuous.comp continuous_snd).continuousAt).congr ?_
        filter_upwards [hopen.mem_nhds rfl] with p hp
        have hp0 : p.1.1 = 0 := by rw [hp]; exact ha0
        simp [hp0]
      · refine continuous_snd.continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds rfl] with p hp
        have hp0 : p.1.1 ≠ 0 := by rw [hp]; exact ha0
        simp [hp0]
  have hi_cont : Continuous eInv := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_of_discreteTopology (f := fun a : Fin (W₂ :: rest).length =>
        (⟨a.1, by simpa using a.2⟩ : Fin (W₁ :: rest).length))).comp continuous_fst
    · rw [continuous_iff_continuousAt]
      intro ⟨a, w⟩
      have hopen : IsOpen ({p : Fin (W₂ :: rest).length × Disk | p.1 = a}) :=
        (isOpen_discrete {a}).preimage continuous_fst
      by_cases ha0 : a.1 = 0
      · refine ((hDisk.symm.continuous.comp continuous_snd).continuousAt).congr ?_
        filter_upwards [hopen.mem_nhds rfl] with p hp
        have hp0 : p.1.1 = 0 := by rw [hp]; exact ha0
        simp [hp0]
      · refine continuous_snd.continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds rfl] with p hp
        have hp0 : p.1.1 ≠ 0 := by rw [hp]; exact ha0
        simp [hp0]
  let e : Fin (W₁ :: rest).length × Disk ≃ₜ Fin (W₂ :: rest).length × Disk :=
    { toFun := eFun
      invFun := eInv
      left_inv := fun ⟨a, w⟩ => by
        dsimp [eFun, eInv]; split_ifs <;> simp
      right_inv := fun ⟨a, w⟩ => by
        dsimp [eFun, eInv]; split_ifs <;> simp
      continuous_toFun := he_cont
      continuous_invFun := hi_cont }
  refine quotHomeoOfHomeo e ?_ ?_
  · rintro p q ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero =>
        have hij : i ≠ j := by
          intro h; rcases hne with h1 | h2
          · exact h1 rfl
          · exact h2 (congrArg Fin.val h)
        obtain ⟨i', d₁', hi', heq1, hother⟩ := h12 i l d₁ x hi hx
        obtain ⟨j', d₂', hij', hj', heq2⟩ := hother j d₂ hj hij
        exact Relation.EqvGen.rel _ _ ⟨0, 0, i', j', l, d₁', d₂', x,
          Or.inr (Fin.val_ne_of_ne hij'), hi', hj', hx,
          Prod.ext rfl (by simpa [e, eFun] using heq1),
          Prod.ext rfl (by simpa [e, eFun] using heq2)⟩
      | succ b' =>
        obtain ⟨i', d₁', hi', heq1, _⟩ := h12 i l d₁ x hi hx
        exact Relation.EqvGen.rel _ _ ⟨0, b'.succ, i', j, l, d₁', d₂, x,
          Or.inl (Nat.zero_ne_add_one b'.1), hi', hj, hx,
          Prod.ext rfl (by simpa [e, eFun] using heq1),
          Prod.ext rfl (by simp [e, eFun])⟩
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        obtain ⟨j', d₂', hj', heq2, _⟩ := h12 j l d₂ x hj hx
        exact Relation.EqvGen.rel _ _ ⟨a'.succ, 0, i, j', l, d₁, d₂', x,
          Or.inl (Nat.succ_ne_zero a'.1), hi, hj', hx,
          Prod.ext rfl (by simp [e, eFun]),
          Prod.ext rfl (by simpa [e, eFun] using heq2)⟩
      | succ b' =>
        exact Relation.EqvGen.rel _ _ ⟨a'.succ, b'.succ, i, j, l, d₁, d₂, x, hne, hi, hj, hx,
          Prod.ext rfl (by simp [e, eFun]), Prod.ext rfl (by simp [e, eFun])⟩
  · rintro p q ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero =>
        have hij : i ≠ j := by
          intro h; rcases hne with h1 | h2
          · exact h1 rfl
          · exact h2 (congrArg Fin.val h)
        obtain ⟨i', d₁', hi', heq1, hother⟩ := h21 i l d₁ x hi hx
        obtain ⟨j', d₂', hij', hj', heq2⟩ := hother j d₂ hj hij
        exact Relation.EqvGen.rel _ _ ⟨0, 0, i', j', l, d₁', d₂', x,
          Or.inr (Fin.val_ne_of_ne hij'), hi', hj', hx,
          Prod.ext rfl (by simpa [e, eInv] using heq1),
          Prod.ext rfl (by simpa [e, eInv] using heq2)⟩
      | succ b' =>
        obtain ⟨i', d₁', hi', heq1, _⟩ := h21 i l d₁ x hi hx
        exact Relation.EqvGen.rel _ _ ⟨0, b'.succ, i', j, l, d₁', d₂, x,
          Or.inl (Nat.zero_ne_add_one b'.1), hi', hj, hx,
          Prod.ext rfl (by simpa [e, eInv] using heq1),
          Prod.ext rfl (by simp [e, eInv])⟩
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        obtain ⟨j', d₂', hj', heq2, _⟩ := h21 j l d₂ x hj hx
        exact Relation.EqvGen.rel _ _ ⟨a'.succ, 0, i, j', l, d₁, d₂', x,
          Or.inl (Nat.succ_ne_zero a'.1), hi, hj', hx,
          Prod.ext rfl (by simp [e, eInv]),
          Prod.ext rfl (by simpa [e, eInv] using heq2)⟩
      | succ b' =>
        exact Relation.EqvGen.rel _ _ ⟨a'.succ, b'.succ, i, j, l, d₁, d₂, x, hne, hi, hj, hx,
          Prod.ext rfl (by simp [e, eInv]), Prod.ext rfl (by simp [e, eInv])⟩

private noncomputable def multiPoly_rotHead (e : PolyEdge) (U : List PolyEdge)
    (rest : List (List PolyEdge)) :
    MultiPolySpace ((e :: U) :: rest) ≃ₜ MultiPolySpace ((U ++ [e]) :: rest) := by
  let L : ℕ := U.length + 1
  have hL : (0 : ℝ) < (L : ℝ) := by positivity
  let idxFwd : Fin (e :: U).length → Fin (U ++ [e]).length
    | ⟨0, _⟩ => ⟨U.length, by simp⟩
    | ⟨k + 1, hk⟩ => ⟨k, by simp only [List.length_cons] at hk; simp only [List.length_append, List.length_singleton]; omega⟩
  let idxBwd : Fin (U ++ [e]).length → Fin (e :: U).length := fun ⟨k, hk⟩ =>
    if h : k = U.length then ⟨0, by simp⟩
    else ⟨k + 1, by simp only [List.length_append, List.length_singleton] at hk; simp only [List.length_cons]; omega⟩
  have hfwd_val : ∀ i : Fin (e :: U).length, (idxFwd i).1 = if i.1 = 0 then U.length else i.1 - 1 := by
    rintro ⟨_ | _, _⟩ <;> rfl
  have hbwd_val : ∀ i : Fin (U ++ [e]).length, (idxBwd i).1 = if i.1 = U.length then 0 else i.1 + 1 := by
    rintro ⟨k, hk⟩; dsimp [idxBwd]; split_ifs <;> rfl
  have hfwd_get : ∀ i : Fin (e :: U).length, (U ++ [e])[idxFwd i] = (e :: U)[i] := by
    rintro ⟨k, hk⟩
    cases k with
    | zero =>
      change (U ++ [e])[U.length]'(by simp) = e
      simp
    | succ k' =>
      change (U ++ [e])[k']'(by simp only [List.length_cons] at hk; simp; omega) = (e :: U)[k' + 1]'hk
      rw [List.getElem_cons_succ, List.getElem_append_left (by simp at hk; omega)]
  have hbwd_get : ∀ i : Fin (U ++ [e]).length, (e :: U)[idxBwd i] = (U ++ [e])[i] := by
    rintro ⟨k, hk⟩
    by_cases hL' : k = U.length
    · subst hL'
      have hb : idxBwd ⟨U.length, hk⟩ = ⟨0, by simp⟩ := by dsimp [idxBwd]; rw [dif_pos rfl]
      exact (congrArg (fun idx : Fin (e :: U).length => (e :: U)[idx]) hb).trans (by simp)
    · have hkU : k < U.length := by simp only [List.length_append, List.length_singleton] at hk; omega
      have hb : idxBwd ⟨k, hk⟩ = ⟨k + 1, by simp only [List.length_cons]; omega⟩ := by
        dsimp [idxBwd]; rw [dif_neg hL']
      refine (congrArg (fun idx : Fin (e :: U).length => (e :: U)[idx]) hb).trans ?_
      change (e :: U)[k + 1]'(by simp only [List.length_cons]; omega) = (U ++ [e])[k]'hk
      rw [List.getElem_cons_succ, List.getElem_append_left hkU]
  have hfwd_inj : Function.Injective idxFwd := by
    intro i₁ i₂ heq
    have h1 : i₁.1 < U.length + 1 := i₁.2
    have h2 : i₂.1 < U.length + 1 := i₂.2
    have hv := congrArg Fin.val heq
    rw [hfwd_val, hfwd_val] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  have hbwd_inj : Function.Injective idxBwd := by
    intro i₁ i₂ heq
    have h1 : i₁.1 < U.length + 1 := by simpa using i₁.2
    have h2 : i₂.1 < U.length + 1 := by simpa using i₂.2
    have hv := congrArg Fin.val heq
    rw [hbwd_val, hbwd_val] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  have hrot_fwd : ∀ (i : Fin (e :: U).length) (d : Bool) (x : ℝ),
      rotDisk (-1 / (L : ℝ)) (bdyPt (edgeParam (e :: U).length i.1 d x)) =
        bdyPt (edgeParam (U ++ [e]).length (idxFwd i).1 d x) := by
    rintro ⟨k, hk⟩ d x
    rw [rotDisk_bdyPt]
    have hlen1 : (e :: U).length = L := rfl
    have hlen2 : (U ++ [e]).length = L := by simp [L]
    cases k with
    | zero =>
      change bdyPt (edgeParam (e :: U).length 0 d x + -1 / (L : ℝ)) =
        bdyPt (edgeParam (U ++ [e]).length U.length d x)
      rw [hlen1, hlen2]
      dsimp [edgeParam]
      have harg : ((0 : ℕ) + if d then x else 1 - x) / (L : ℝ) + -1 / (L : ℝ) =
          (((U.length : ℕ) + if d then x else 1 - x) / (L : ℝ)) + (-1 : ℤ) := by
        have hLu : (L : ℝ) = (U.length : ℝ) + 1 := by simp [L]
        push_cast; field_simp [hL.ne']; linarith
      rw [harg, bdyPt_add_int]
    | succ k' =>
      change bdyPt (edgeParam (e :: U).length (k' + 1) d x + -1 / (L : ℝ)) =
        bdyPt (edgeParam (U ++ [e]).length k' d x)
      rw [hlen1, hlen2]
      dsimp [edgeParam]
      congr 1; push_cast; field_simp [hL.ne']; ring
  have hrot_bwd : ∀ (i : Fin (U ++ [e]).length) (d : Bool) (x : ℝ),
      (rotDisk (-1 / (L : ℝ))).symm (bdyPt (edgeParam (U ++ [e]).length i.1 d x)) =
        bdyPt (edgeParam (e :: U).length (idxBwd i).1 d x) := by
    intro i d x
    apply (rotDisk (-1 / (L : ℝ))).injective
    rw [Homeomorph.apply_symm_apply, hrot_fwd]
    have hinv : idxFwd (idxBwd i) = i := by
      have hi : i.1 < U.length + 1 := by simpa using i.2
      apply Fin.ext
      rw [hfwd_val, hbwd_val]
      by_cases hiU : i.1 = U.length
      · simp [hiU]
      · simp [hiU]
    rw [hinv]
  refine multiPoly_mapHead rest (rotDisk (-1 / (L : ℝ))) ?_ ?_
  · intro i l d x hi _
    exact ⟨idxFwd i, d, by rw [hfwd_get]; exact hi, hrot_fwd i d x, fun j d₂ hj hij =>
      ⟨idxFwd j, d₂, fun h => hij (hfwd_inj h), by rw [hfwd_get]; exact hj, hrot_fwd j d₂ x⟩⟩
  · intro i l d x hi _
    exact ⟨idxBwd i, d, by rw [hbwd_get]; exact hi, hrot_bwd i d x, fun j d₂ hj hij =>
      ⟨idxBwd j, d₂, fun h => hij (hbwd_inj h), by rw [hbwd_get]; exact hj, hrot_bwd j d₂ x⟩⟩

private noncomputable def multiPoly_rotHead_append (U V : List PolyEdge)
    (rest : List (List PolyEdge)) :
    MultiPolySpace ((U ++ V) :: rest) ≃ₜ MultiPolySpace ((V ++ U) :: rest) := by
  induction U generalizing V with
  | nil => rw [List.nil_append, List.append_nil]; exact Homeomorph.refl _
  | cons e U ih =>
    have h1 : (e :: U) ++ V = e :: (U ++ V) := rfl
    have h2 : (U ++ V) ++ [e] = U ++ (V ++ [e]) := List.append_assoc U V [e]
    have h3 : (V ++ [e]) ++ U = V ++ (e :: U) := by simp [List.append_assoc]
    rw [h1]
    have step1 : MultiPolySpace ((e :: (U ++ V)) :: rest) ≃ₜ MultiPolySpace (((U ++ V) ++ [e]) :: rest) :=
      multiPoly_rotHead e (U ++ V) rest
    have step2 : MultiPolySpace (((U ++ V) ++ [e]) :: rest) ≃ₜ MultiPolySpace (((V ++ [e]) ++ U) :: rest) :=
      h2 ▸ ih (V ++ [e])
    have step3 : MultiPolySpace (((V ++ [e]) ++ U) :: rest) ≃ₜ MultiPolySpace ((V ++ (e :: U)) :: rest) :=
      h3 ▸ Homeomorph.refl _
    exact step1.trans (step2.trans step3)

private noncomputable def multiPoly_revHead (W : List PolyEdge) (rest : List (List PolyEdge)) :
    MultiPolySpace (W :: rest) ≃ₜ MultiPolySpace (revWord W :: rest) := by
  let idx (i : Fin W.length) : Fin (revWord W).length :=
    ⟨W.length - 1 - i.1, by have hi : i.1 < W.length := i.2; rw [revWord_length]; omega⟩
  let idx' (i : Fin (revWord W).length) : Fin W.length :=
    ⟨W.length - 1 - i.1, by have hi : i.1 < W.length := (revWord_length W) ▸ i.2; omega⟩
  have hget : ∀ i : Fin W.length, (revWord W)[idx i] = flipEdge W[i] := by
    intro ⟨k, hk⟩
    change (List.map flipEdge W.reverse)[W.length - 1 - k]'(by simp; omega) = flipEdge (W[k]'hk)
    rw [List.getElem_map, List.getElem_reverse]
    congr 2; omega
  have hget' : ∀ i : Fin (revWord W).length, W[idx' i] = flipEdge (revWord W)[i] := by
    intro ⟨k, hk⟩
    have hk' : k < W.length := (revWord_length W) ▸ hk
    have h1 := hget ⟨W.length - 1 - k, by omega⟩
    have hidx : idx ⟨W.length - 1 - k, by omega⟩ = ⟨k, hk⟩ := by ext; dsimp [idx]; omega
    rw [hidx] at h1
    rw [h1, flipEdge_invol]
  have hidx_val : ∀ i : Fin W.length, (idx i).1 = W.length - 1 - i.1 := fun _ => rfl
  have hidx'_val : ∀ i : Fin (revWord W).length, (idx' i).1 = W.length - 1 - i.1 := fun _ => rfl
  have hinj : Function.Injective idx := by
    intro i₁ i₂ heq
    have h1 : i₁.1 < W.length := i₁.2
    have h2 : i₂.1 < W.length := i₂.2
    have hv := congrArg Fin.val heq
    rw [hidx_val, hidx_val] at hv
    exact Fin.ext (by omega)
  have hinj' : Function.Injective idx' := by
    intro i₁ i₂ heq
    have h1 : i₁.1 < W.length := (revWord_length W) ▸ i₁.2
    have h2 : i₂.1 < W.length := (revWord_length W) ▸ i₂.2
    have hv := congrArg Fin.val heq
    rw [hidx'_val, hidx'_val] at hv
    exact Fin.ext (by omega)
  have hconj : ∀ (i : Fin W.length) (d : Bool) (x : ℝ),
      conjDisk (bdyPt (edgeParam W.length i.1 d x)) =
        bdyPt (edgeParam (revWord W).length (idx i).1 (!d) x) := by
    intro ⟨k, hk⟩ d x
    have hL : (0 : ℝ) < (W.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    rw [conjDisk_bdyPt]
    dsimp [idx, edgeParam]
    rw [revWord_length]
    have hsub : ((W.length - 1 - k : ℕ) : ℝ) = (W.length : ℝ) - 1 - (k : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]
    have harg : -(((k : ℝ) + if d then x else 1 - x) / (W.length : ℝ)) =
        ((((W.length : ℝ) - 1 - (k : ℝ)) + if !d then x else 1 - x) / (W.length : ℝ)) + (-1 : ℤ) := by
      cases d <;> (simp; field_simp [hL.ne']; ring)
    rw [harg, bdyPt_add_int]
  refine multiPoly_mapHead rest conjDisk ?_ ?_
  · intro i l d x hi _
    refine ⟨idx i, !d, by rw [hget, hi]; rfl, hconj i d x, fun j d₂ hj hij =>
      ⟨idx j, !d₂, fun h => hij (hinj h), by rw [hget, hj]; rfl, hconj j d₂ x⟩⟩
  · intro i l d x hi _
    have hsymm : ∀ (k : Fin (revWord W).length) (dk : Bool),
        conjDisk.symm (bdyPt (edgeParam (revWord W).length k.1 dk x)) =
          bdyPt (edgeParam W.length (idx' k).1 (!dk) x) := by
      intro k dk
      apply conjDisk.injective
      rw [Homeomorph.apply_symm_apply, hconj]
      have hidx : idx (idx' k) = k := by
        rcases k with ⟨m, hm⟩; rw [revWord_length] at hm; ext; dsimp [idx, idx']; omega
      rw [hidx, Bool.not_not]
    refine ⟨idx' i, !d, by rw [hget', hi]; rfl, hsymm i d, fun j d₂ hj hij =>
      ⟨idx' j, !d₂, fun h => hij (hinj' h), by rw [hget', hj]; rfl, hsymm j d₂⟩⟩

private noncomputable def multiPoly_flipLabel (l₀ : ℕ) (Ps : List (List PolyEdge)) :
    MultiPolySpace Ps ≃ₜ MultiPolySpace (Ps.map (flipLabel l₀)) := by
  let e : Fin Ps.length × Disk ≃ₜ Fin (Ps.map (flipLabel l₀)).length × Disk :=
    { toFun := fun p => (⟨p.1.1, by simp⟩, p.2)
      invFun := fun p => (⟨p.1.1, by simpa using p.1.2⟩, p.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      continuous_toFun := ((continuous_of_discreteTopology (f := fun a : Fin Ps.length =>
        (⟨a.1, by simp⟩ : Fin (Ps.map (flipLabel l₀)).length))).comp continuous_fst).prodMk continuous_snd
      continuous_invFun := ((continuous_of_discreteTopology (f := fun a : Fin (Ps.map (flipLabel l₀)).length =>
        (⟨a.1, by simpa using a.2⟩ : Fin Ps.length))).comp continuous_fst).prodMk continuous_snd }
  have he_to : ∀ (a : Fin Ps.length) (w : Disk), e (a, w) = (⟨a.1, by simp⟩, w) := fun _ _ => rfl
  have he_inv : ∀ (a : Fin (Ps.map (flipLabel l₀)).length) (w : Disk),
      e.symm (a, w) = (⟨a.1, by simpa using a.2⟩, w) := fun _ _ => rfl
  refine quotHomeoOfHomeo e ?_ ?_
  · rintro p q ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
    let a' : Fin (Ps.map (flipLabel l₀)).length := ⟨a.1, by simp⟩
    let b' : Fin (Ps.map (flipLabel l₀)).length := ⟨b.1, by simp⟩
    let i' : Fin (Ps.map (flipLabel l₀))[a'].length := ⟨i.1, by simp [a', flipLabel]⟩
    let j' : Fin (Ps.map (flipLabel l₀))[b'].length := ⟨j.1, by simp [b', flipLabel]⟩
    have hlenA : (Ps.map (flipLabel l₀))[a'].length = Ps[a].length := by simp [a', flipLabel]
    have hlenB : (Ps.map (flipLabel l₀))[b'].length = Ps[b].length := by simp [b', flipLabel]
    rw [he_to, he_to]
    by_cases hl : l = l₀
    · subst hl
      have hi' : (Ps.map (flipLabel l))[a'][i'] = .pair l (!d₁) := by
        change ((Ps.map (flipLabel l))[a.1]'(by simp))[i.1]'(by simp [flipLabel]) = .pair l (!d₁)
        simp only [List.getElem_map, flipLabel]
        have hi0 : Ps[a.1][i.1] = .pair l d₁ := hi
        rw [hi0]; simp [flipLabelEdge]
      have hj' : (Ps.map (flipLabel l))[b'][j'] = .pair l (!d₂) := by
        change ((Ps.map (flipLabel l))[b.1]'(by simp))[j.1]'(by simp [flipLabel]) = .pair l (!d₂)
        simp only [List.getElem_map, flipLabel]
        have hj0 : Ps[b.1][j.1] = .pair l d₂ := hj
        rw [hj0]; simp [flipLabelEdge]
      have hp1 : bdyPt (edgeParam Ps[a].length i.1 d₁ x) =
          bdyPt (edgeParam (Ps.map (flipLabel l))[a'].length i'.1 (!d₁) (1 - x)) := by
        rw [edgeParam_sub_one_dir]; exact bdyPt_edgeParam_congr hlenA.symm rfl rfl rfl
      have hp2 : bdyPt (edgeParam Ps[b].length j.1 d₂ x) =
          bdyPt (edgeParam (Ps.map (flipLabel l))[b'].length j'.1 (!d₂) (1 - x)) := by
        rw [edgeParam_sub_one_dir]; exact bdyPt_edgeParam_congr hlenB.symm rfl rfl rfl
      exact Relation.EqvGen.rel _ _ ⟨a', b', i', j', l, !d₁, !d₂, 1 - x, hne, hi', hj',
        ⟨by linarith [hx.2], by linarith [hx.1]⟩,
        congrArg (Prod.mk a') hp1, congrArg (Prod.mk b') hp2⟩
    · have hi' : (Ps.map (flipLabel l₀))[a'][i'] = .pair l d₁ := by
        change ((Ps.map (flipLabel l₀))[a.1]'(by simp))[i.1]'(by simp [flipLabel]) = .pair l d₁
        simp only [List.getElem_map, flipLabel]
        have hi0 : Ps[a.1][i.1] = .pair l d₁ := hi
        rw [hi0]; simp [flipLabelEdge, hl]
      have hj' : (Ps.map (flipLabel l₀))[b'][j'] = .pair l d₂ := by
        change ((Ps.map (flipLabel l₀))[b.1]'(by simp))[j.1]'(by simp [flipLabel]) = .pair l d₂
        simp only [List.getElem_map, flipLabel]
        have hj0 : Ps[b.1][j.1] = .pair l d₂ := hj
        rw [hj0]; simp [flipLabelEdge, hl]
      have hp1 : bdyPt (edgeParam Ps[a].length i.1 d₁ x) =
          bdyPt (edgeParam (Ps.map (flipLabel l₀))[a'].length i'.1 d₁ x) :=
        bdyPt_edgeParam_congr hlenA.symm rfl rfl rfl
      have hp2 : bdyPt (edgeParam Ps[b].length j.1 d₂ x) =
          bdyPt (edgeParam (Ps.map (flipLabel l₀))[b'].length j'.1 d₂ x) :=
        bdyPt_edgeParam_congr hlenB.symm rfl rfl rfl
      exact Relation.EqvGen.rel _ _ ⟨a', b', i', j', l, d₁, d₂, x, hne, hi', hj', hx,
        congrArg (Prod.mk a') hp1, congrArg (Prod.mk b') hp2⟩
  · rintro p q ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
    let a' : Fin Ps.length := ⟨a.1, by simpa using a.2⟩
    let b' : Fin Ps.length := ⟨b.1, by simpa using b.2⟩
    let i' : Fin Ps[a'].length := ⟨i.1, by have := i.2; simp [flipLabel] at this; exact this⟩
    let j' : Fin Ps[b'].length := ⟨j.1, by have := j.2; simp [flipLabel] at this; exact this⟩
    have hlenA : (Ps.map (flipLabel l₀))[a].length = Ps[a'].length := by simp [a', flipLabel]
    have hlenB : (Ps.map (flipLabel l₀))[b].length = Ps[b'].length := by simp [b', flipLabel]
    rw [he_inv, he_inv]
    have hrec : ∀ (c : Fin (Ps.map (flipLabel l₀)).length) (k : Fin (Ps.map (flipLabel l₀))[c].length)
        (d : Bool), (Ps.map (flipLabel l₀))[c][k] = .pair l d →
        (Ps[c.1]'(by simpa using c.2))[k.1]'(by have := k.2; simp [flipLabel] at this; exact this) =
          .pair l (if l = l₀ then !d else d) := by
      intro c k d hk
      change ((Ps.map (flipLabel l₀))[c.1]'c.2)[k.1]'k.2 = .pair l d at hk
      simp only [List.getElem_map, flipLabel] at hk
      cases hval : (Ps[c.1]'(by simpa using c.2))[k.1]'(by have := k.2; simp [flipLabel] at this; exact this) with
      | free _ => simp [hval, flipLabelEdge] at hk
      | pair l' d' =>
        simp only [hval, flipLabelEdge] at hk
        split_ifs at hk with hll
        · obtain ⟨rfl, rfl⟩ := PolyEdge.pair.inj hk
          simp [hll]
        · obtain ⟨rfl, rfl⟩ := PolyEdge.pair.inj hk
          simp [hll]
    have hi0 := hrec a i d₁ hi
    have hj0 := hrec b j d₂ hj
    by_cases hl : l = l₀
    · subst hl
      simp only [↓reduceIte] at hi0 hj0
      have hp1 : bdyPt (edgeParam (Ps.map (flipLabel l))[a].length i.1 d₁ x) =
          bdyPt (edgeParam Ps[a'].length i'.1 (!d₁) (1 - x)) := by
        rw [edgeParam_sub_one_dir]; exact bdyPt_edgeParam_congr hlenA rfl rfl rfl
      have hp2 : bdyPt (edgeParam (Ps.map (flipLabel l))[b].length j.1 d₂ x) =
          bdyPt (edgeParam Ps[b'].length j'.1 (!d₂) (1 - x)) := by
        rw [edgeParam_sub_one_dir]; exact bdyPt_edgeParam_congr hlenB rfl rfl rfl
      exact Relation.EqvGen.rel _ _ ⟨a', b', i', j', l, !d₁, !d₂, 1 - x, hne, hi0, hj0,
        ⟨by linarith [hx.2], by linarith [hx.1]⟩,
        congrArg (Prod.mk a') hp1, congrArg (Prod.mk b') hp2⟩
    · simp only [if_neg hl] at hi0 hj0
      have hp1 : bdyPt (edgeParam (Ps.map (flipLabel l₀))[a].length i.1 d₁ x) =
          bdyPt (edgeParam Ps[a'].length i'.1 d₁ x) :=
        bdyPt_edgeParam_congr hlenA rfl rfl rfl
      have hp2 : bdyPt (edgeParam (Ps.map (flipLabel l₀))[b].length j.1 d₂ x) =
          bdyPt (edgeParam Ps[b'].length j'.1 d₂ x) :=
        bdyPt_edgeParam_congr hlenB rfl rfl rfl
      exact Relation.EqvGen.rel _ _ ⟨a', b', i', j', l, d₁, d₂, x, hne, hi0, hj0, hx,
        congrArg (Prod.mk a') hp1, congrArg (Prod.mk b') hp2⟩

/- Unified multi-polygon merge along a shared fresh edge c -/

private noncomputable def mergePhi0 (m : ℕ) (hm : 1 ≤ m) : Disk ≃ₜ Disk :=
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  pwLinearDiskHomeo (div_pos hm_pos hm1_pos) ((div_lt_one hm1_pos).mpr (by linarith))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)

private noncomputable def mergePhi1 (n : ℕ) (hn : 1 ≤ n) : Disk ≃ₜ Disk :=
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  pwLinearDiskHomeo (div_pos zero_lt_one hn1_pos) ((div_lt_one hn1_pos).mpr (by linarith))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)

private noncomputable def mergePsi (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : Disk ≃ₜ Disk :=
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by linarith
  pwLinearDiskHomeo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (div_pos hm_pos hmn_pos) ((div_lt_one hmn_pos).mpr (by linarith))

private noncomputable def mergeMap {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length) :
    Fin ((U ++ [.pair c false]) :: (.pair c true :: V) :: rest).length × Disk →
      Fin ((U ++ V) :: rest).length × Disk := fun p =>
  match h : p.1.1 with
  | 0 => (0, mergePsi U.length V.length hU hV (upperHalfHomeo (mergePhi0 U.length hU p.2)).1)
  | 1 => (0, mergePsi U.length V.length hU hV (lowerHalfHomeo (mergePhi1 V.length hV p.2)).1)
  | k + 2 => (⟨k + 1, by have := p.1.2; rw [h] at this; simp at this ⊢; omega⟩, p.2)

private lemma mergeMap_cont {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length) :
    Continuous (mergeMap rest c hU hV) := by
  let Ps := (U ++ [PolyEdge.pair c false]) :: (PolyEdge.pair c true :: V) :: rest
  let Qs := (U ++ V) :: rest
  rw [continuous_iff_continuousAt]
  intro ⟨a, w⟩
  have hopen : IsOpen ({p : Fin Ps.length × Disk | p.1 = a}) :=
    (isOpen_discrete {a}).preimage continuous_fst
  rcases a with ⟨ka, hka⟩
  match ka with
  | 0 =>
    refine ((continuous_const : Continuous (fun _ : Fin Ps.length × Disk => (0 : Fin Qs.length))).prodMk
      ((mergePsi U.length V.length hU hV).continuous.comp (continuous_subtype_val.comp
        (upperHalfHomeo.continuous.comp ((mergePhi0 U.length hU).continuous.comp continuous_snd))))).continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds rfl] with p hp
    have hp0 : p.1.1 = 0 := congrArg Fin.val hp
    dsimp [mergeMap]; split
    · rfl
    · omega
    · omega
  | 1 =>
    refine ((continuous_const : Continuous (fun _ : Fin Ps.length × Disk => (0 : Fin Qs.length))).prodMk
      ((mergePsi U.length V.length hU hV).continuous.comp (continuous_subtype_val.comp
        (lowerHalfHomeo.continuous.comp ((mergePhi1 V.length hV).continuous.comp continuous_snd))))).continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds rfl] with p hp
    have hp1 : p.1.1 = 1 := congrArg Fin.val hp
    dsimp [mergeMap]; split
    · omega
    · rfl
    · omega
  | k + 2 =>
    let idx : Fin Qs.length := ⟨k + 1, by simp [Qs] at hka ⊢; omega⟩
    refine ((continuous_const : Continuous (fun _ : Fin Ps.length × Disk => idx)).prodMk
      continuous_snd).continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds rfl] with p hp
    have hpk : p.1.1 = k + 2 := congrArg Fin.val hp
    dsimp [mergeMap]; split
    · omega
    · omega
    · next k' hk' =>
      have : k' = k := by omega
      subst this; rfl

private lemma mergeMap_surj {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length) :
    Function.Surjective (mergeMap rest c hU hV) := by
  let φ₀ := mergePhi0 U.length hU
  let φ₁ := mergePhi1 V.length hV
  let ψ := mergePsi U.length V.length hU hV
  rintro ⟨⟨kb, hkb⟩, w⟩
  match kb with
  | 0 =>
    let z : Disk := ψ.symm w
    rcases le_total 0 z.1.im with him | him
    · refine ⟨(⟨0, by simp⟩, φ₀.symm (upperHalfHomeo.symm ⟨z, him⟩)), ?_⟩
      refine Prod.ext rfl ?_
      change ψ (upperHalfHomeo (φ₀ (φ₀.symm (upperHalfHomeo.symm ⟨z, him⟩)))).1 = w
      rw [φ₀.apply_symm_apply, upperHalfHomeo.apply_symm_apply]
      exact ψ.apply_symm_apply w
    · refine ⟨(⟨1, by simp⟩, φ₁.symm (lowerHalfHomeo.symm ⟨z, him⟩)), ?_⟩
      refine Prod.ext rfl ?_
      change ψ (lowerHalfHomeo (φ₁ (φ₁.symm (lowerHalfHomeo.symm ⟨z, him⟩)))).1 = w
      rw [φ₁.apply_symm_apply, lowerHalfHomeo.apply_symm_apply]
      exact ψ.apply_symm_apply w
  | k + 1 =>
    refine ⟨(⟨k + 2, by simp at hkb ⊢; omega⟩, w), rfl⟩

private lemma mergeMap_U {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length)
    (k : ℕ) (hk : k < U.length) (d : Bool) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    mergeMap rest c hU hV (⟨0, by simp⟩, bdyPt (edgeParam (U.length + 1) k d x)) =
      (0, bdyPt (edgeParam (U.length + V.length) k d x)) := by
  let m := U.length
  let n := V.length
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hU
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hV
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by linarith
  have ha1_0 : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one hm1_pos).mpr (by linarith)
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  dsimp [mergeMap, mergePhi0, mergePsi]
  congr 1
  rw [pwLinearDiskHomeo_bdyPt]
  set y : ℝ := if d then x else 1 - x
  have hy0 : 0 ≤ y := by dsimp [y]; cases d <;> simp <;> linarith [hx.1, hx.2]
  have hy1 : y ≤ 1 := by dsimp [y]; cases d <;> simp <;> linarith [hx.1, hx.2]
  have hky_le : (k : ℝ) + y ≤ (m : ℝ) := by
    have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
    linarith
  have ht_lo : 0 ≤ ((k : ℝ) + y) / ((m : ℝ) + 1) := div_nonneg (add_nonneg (Nat.cast_nonneg k) hy0) hm1_pos.le
  have ht_hi : ((k : ℝ) + y) / ((m : ℝ) + 1) ≤ (m : ℝ) / ((m : ℝ) + 1) :=
    div_le_div_of_nonneg_right hky_le hm1_pos.le
  have hpw0 : pwLinearFun ((m : ℝ) / ((m : ℝ) + 1)) (1 / 2) (((k : ℝ) + y) / ((m : ℝ) + 1)) =
      ((k : ℝ) + y) / (2 * (m : ℝ)) := by
    rw [pwLinearFun_le ha1_0 ht_lo ht_hi]
    field_simp [hm_pos.ne', hm1_pos.ne']
  have harg_eq : edgeParam (m + 1) k d x = ((k : ℝ) + y) / ((m : ℝ) + 1) := by
    dsimp [edgeParam, y]; push_cast; rfl
  rw [harg_eq, hpw0]
  have hs0 : 0 ≤ ((k : ℝ) + y) / (2 * (m : ℝ)) :=
    div_nonneg (add_nonneg (Nat.cast_nonneg k) hy0) (mul_pos two_pos hm_pos).le
  have hs1 : ((k : ℝ) + y) / (2 * (m : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (mul_pos two_pos hm_pos) (by positivity : (0 : ℝ) < 2)]; linarith
  rw [upperHalfHomeo_upper hs0 hs1, pwLinearDiskHomeo_bdyPt, pwLinearFun_le hh1 hs0 hs1]
  congr 1; dsimp [edgeParam]; push_cast; field_simp [hm_pos.ne', hmn_pos.ne']; ring

private lemma mergeMap_V {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length)
    (j : ℕ) (hj : j < V.length) (d : Bool) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    mergeMap rest c hU hV (⟨1, by simp⟩, bdyPt (edgeParam (V.length + 1) (j + 1) d x)) =
      (0, bdyPt (edgeParam (U.length + V.length) (U.length + j) d x)) := by
  let m := U.length
  let n := V.length
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hU
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hV
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by linarith
  have ha0_1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hn1_pos
  have ha1_1 : 1 / ((n : ℝ) + 1) < 1 := (div_lt_one hn1_pos).mpr (by linarith)
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  change (0, mergePsi m n hU hV (lowerHalfHomeo (mergePhi1 n hV (bdyPt (edgeParam (n + 1) (j + 1) d x)))).1) =
    (0, bdyPt (edgeParam (m + n) (m + j) d x))
  congr 1
  dsimp only [mergePhi1, mergePsi]
  rw [pwLinearDiskHomeo_bdyPt]
  set y : ℝ := if d then x else 1 - x
  have hy0 : 0 ≤ y := by dsimp [y]; cases d <;> simp <;> linarith [hx.1, hx.2]
  have hy1 : y ≤ 1 := by dsimp [y]; cases d <;> simp <;> linarith [hx.1, hx.2]
  have hjy_le : (j : ℝ) + y ≤ (n : ℝ) := by
    have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
    linarith
  have harg_eq : edgeParam (n + 1) (j + 1) d x = ((j : ℝ) + 1 + y) / ((n : ℝ) + 1) := by
    dsimp [edgeParam, y]; push_cast; ring
  have ht_lo : 1 / ((n : ℝ) + 1) ≤ ((j : ℝ) + 1 + y) / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) hn1_pos.le
  have ht_hi : ((j : ℝ) + 1 + y) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
  have hpw1 : pwLinearFun (1 / ((n : ℝ) + 1)) (1 / 2) (((j : ℝ) + 1 + y) / ((n : ℝ) + 1)) =
      1 / 2 + ((j : ℝ) + y) / (2 * (n : ℝ)) := by
    rw [pwLinearFun_ge ha0_1 ha1_1 ht_lo ht_hi]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
  rw [harg_eq, hpw1]
  have hs0 : 1 / 2 ≤ 1 / 2 + ((j : ℝ) + y) / (2 * (n : ℝ)) := by
    have : 0 ≤ ((j : ℝ) + y) / (2 * (n : ℝ)) := div_nonneg (add_nonneg (Nat.cast_nonneg j) hy0) (mul_pos two_pos hn_pos).le
    linarith
  have hs1 : 1 / 2 + ((j : ℝ) + y) / (2 * (n : ℝ)) ≤ 1 := by
    have : ((j : ℝ) + y) / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos two_pos hn_pos) (by positivity : (0 : ℝ) < 2)]; linarith
    linarith
  rw [lowerHalfHomeo_lower hs0 hs1, pwLinearDiskHomeo_bdyPt, pwLinearFun_ge hh0 hh1 hs0 hs1]
  congr 1; dsimp [edgeParam]; push_cast; field_simp [hn_pos.ne', hmn_pos.ne']; ring

private lemma mergeMap_seam {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (mergePhi0 m hm).symm (bdyPt (1 - t)) = bdyPt (edgeParam (m + 1) m false (2 * t)) ∧
    (mergePhi1 n hn).symm (bdyPt t) = bdyPt (edgeParam (n + 1) 0 true (2 * t)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  constructor
  · dsimp [mergePhi0]
    rw [pwLinearDiskHomeo_symm_bdyPt, pwLinearFun_ge hh0 hh1 (by linarith [ht.2]) (by linarith [ht.1])]
    congr 1; dsimp [edgeParam]; push_cast; field_simp [hm1_pos.ne']; ring
  · dsimp [mergePhi1]
    rw [pwLinearDiskHomeo_symm_bdyPt, pwLinearFun_le hh1 ht.1 ht.2]
    congr 1; dsimp [edgeParam]; simp only [Nat.cast_zero, zero_add]; push_cast; field_simp [hn1_pos.ne']

private lemma mergeMap_ker {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length)
    (p q : Fin ((U ++ [.pair c false]) :: (.pair c true :: V) :: rest).length × Disk)
    (heq : mergeMap rest c hU hV p = mergeMap rest c hU hV q) :
    Relation.EqvGen (MultiWordRel ((U ++ [.pair c false]) :: (.pair c true :: V) :: rest)) p q := by
  let m := U.length
  let n := V.length
  let Ps := (U ++ [PolyEdge.pair c false]) :: (PolyEdge.pair c true :: V) :: rest
  let φ₀ := mergePhi0 m hU
  let φ₁ := mergePhi1 n hV
  let ψ := mergePsi m n hU hV
  have hker_pair : ∀ (w₁ w₂ : Disk),
      (upperHalfHomeo (φ₀ w₁)).1 = (lowerHalfHomeo (φ₁ w₂)).1 →
      Relation.EqvGen (MultiWordRel Ps) (⟨0, by simp [Ps]⟩, w₁) (⟨1, by simp [Ps]⟩, w₂) := by
    intro w₁ w₂ heq0
    have hmk : Quot.mk GlueTwoRel (Sum.inl (φ₀ w₁)) = Quot.mk GlueTwoRel (Sum.inr (φ₁ w₂)) :=
      glueTwoDisksHomeo.injective heq0
    have hrel : Relation.EqvGen GlueTwoRel (Sum.inl (φ₀ w₁)) (Sum.inr (φ₁ w₂)) := Quot.eq.mp hmk
    let a0 : Fin Ps.length := ⟨0, by simp [Ps]⟩
    let a1 : Fin Ps.length := ⟨1, by simp [Ps]⟩
    have hstep : ∀ u v : Disk ⊕ Disk, Relation.EqvGen GlueTwoRel u v →
        Relation.EqvGen (MultiWordRel Ps)
          (Sum.elim (fun z => (a0, φ₀.symm z)) (fun z => (a1, φ₁.symm z)) u)
          (Sum.elim (fun z => (a0, φ₀.symm z)) (fun z => (a1, φ₁.symm z)) v) := by
      intro u v h
      induction h with
      | rel _ _ hr =>
        rcases hr with ⟨t, ht, rfl, rfl⟩
        obtain ⟨hs0, hs1⟩ := mergeMap_seam hU hV ht
        dsimp only [Sum.elim_inl, Sum.elim_inr]
        rw [show φ₀.symm (bdyPt (1 - t)) = bdyPt (edgeParam (m + 1) m false (2 * t)) from hs0,
          show φ₁.symm (bdyPt t) = bdyPt (edgeParam (n + 1) 0 true (2 * t)) from hs1]
        have hlen0 : Ps[a0].length = m + 1 := by simp [Ps, a0, m]
        have hlen1 : Ps[a1].length = n + 1 := by simp [Ps, a1, n]
        let im : Fin Ps[a0].length := ⟨m, by rw [hlen0]; omega⟩
        let i0 : Fin Ps[a1].length := ⟨0, by rw [hlen1]; omega⟩
        have him : Ps[a0][im] = .pair c false := by change (U ++ [PolyEdge.pair c false])[m]'(by simp [m]) = _; simp [m]
        have hi0 : Ps[a1][i0] = .pair c true := rfl
        have hp0 : bdyPt (edgeParam (m + 1) m false (2 * t)) =
            bdyPt (edgeParam Ps[a0].length im.1 false (2 * t)) :=
          bdyPt_edgeParam_congr hlen0.symm rfl rfl rfl
        have hp1 : bdyPt (edgeParam (n + 1) 0 true (2 * t)) =
            bdyPt (edgeParam Ps[a1].length i0.1 true (2 * t)) :=
          bdyPt_edgeParam_congr hlen1.symm rfl rfl rfl
        exact Relation.EqvGen.rel _ _ ⟨a0, a1, im, i0, c, false, true, 2 * t,
          Or.inl Nat.zero_ne_one, him, hi0,
          ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          congrArg (Prod.mk a0) hp0, congrArg (Prod.mk a1) hp1⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hres := hstep _ _ hrel
    simpa [a0, a1] using hres
  rcases p with ⟨⟨ka, hka⟩, w₁⟩
  rcases q with ⟨⟨kb, hkb⟩, w₂⟩
  rcases ka with _ | _ | k₁ <;> rcases kb with _ | _ | k₂
  · dsimp [mergeMap] at heq
    have hw : φ₀ w₁ = φ₀ w₂ := upperHalfHomeo.injective (Subtype.ext (ψ.injective (Prod.mk.inj heq).2))
    rw [φ₀.injective hw]; exact Relation.EqvGen.refl _
  · dsimp [mergeMap] at heq
    exact hker_pair w₁ w₂ (ψ.injective (Prod.mk.inj heq).2)
  · dsimp [mergeMap] at heq; have h0 := congrArg Fin.val (Prod.mk.inj heq).1; simp only [Fin.val_zero] at h0; omega
  · dsimp [mergeMap] at heq
    exact (hker_pair w₂ w₁ (ψ.injective (Prod.mk.inj heq).2).symm).symm
  · dsimp [mergeMap] at heq
    have hw : φ₁ w₁ = φ₁ w₂ := lowerHalfHomeo.injective (Subtype.ext (ψ.injective (Prod.mk.inj heq).2))
    rw [φ₁.injective hw]; exact Relation.EqvGen.refl _
  · dsimp [mergeMap] at heq; have h0 := congrArg Fin.val (Prod.mk.inj heq).1; simp only [Fin.val_zero] at h0; omega
  · dsimp [mergeMap] at heq; have h0 := congrArg Fin.val (Prod.mk.inj heq).1; simp only [Fin.val_zero] at h0; omega
  · dsimp [mergeMap] at heq; have h0 := congrArg Fin.val (Prod.mk.inj heq).1; simp only [Fin.val_zero] at h0; omega
  · dsimp [mergeMap] at heq
    have hk : k₁ = k₂ := by have := congrArg Fin.val (Prod.mk.inj heq).1; dsimp at this; omega
    have hw : w₁ = w₂ := (Prod.mk.inj heq).2
    subst hk hw; exact Relation.EqvGen.refl _

private lemma mergeMap_fwd {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length)
    (hcU : labelCount c U = 0) (hcV : labelCount c V = 0)
    (hcR : ∀ W ∈ rest, labelCount c W = 0)
    (p q : Fin ((U ++ [.pair c false]) :: (.pair c true :: V) :: rest).length × Disk)
    (hr : MultiWordRel ((U ++ [.pair c false]) :: (.pair c true :: V) :: rest) p q) :
    Relation.EqvGen (MultiWordRel ((U ++ V) :: rest))
      (mergeMap rest c hU hV p) (mergeMap rest c hU hV q) := by
  let m := U.length
  let n := V.length
  let Ps := (U ++ [PolyEdge.pair c false]) :: (PolyEdge.pair c true :: V) :: rest
  let Qs := (U ++ V) :: rest
  let g := mergeMap rest c hU hV
  change Relation.EqvGen (MultiWordRel Qs) (g p) (g q)
  rcases hr with ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
  by_cases hlc : l = c
  · rw [hlc] at hi hj
    have hi_c : a.1 = 0 ∧ i.1 = m ∨ a.1 = 1 ∧ i.1 = 0 := by
      rcases a with ⟨ka, hka⟩
      match ka with
      | 0 =>
        left; refine ⟨rfl, ?_⟩
        have hi2 : i.1 < (U ++ [PolyEdge.pair c false]).length := i.2
        have hi' : (U ++ [PolyEdge.pair c false])[i.1]'hi2 = .pair c d₁ := hi
        by_contra him
        have hlt : i.1 < m := by rw [List.length_append, List.length_singleton] at hi2; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi2) him
        rw [List.getElem_append_left hlt] at hi'
        exact (labelCount_eq_zero_iff c U).mp hcU ⟨i.1, hlt⟩ d₁ hi'
      | 1 =>
        right; refine ⟨rfl, ?_⟩
        have hi2 : i.1 < (PolyEdge.pair c true :: V).length := i.2
        have hi' : (PolyEdge.pair c true :: V)[i.1]'hi2 = .pair c d₁ := hi
        cases hk' : i.1 with
        | zero => rfl
        | succ r =>
          have hr' : r < V.length := by rw [hk', List.length_cons] at hi2; omega
          simp only [hk', List.getElem_cons_succ] at hi'
          exact ((labelCount_eq_zero_iff c V).mp hcV ⟨r, hr'⟩ d₁ hi').elim
      | k + 2 =>
        have hkR : k < rest.length := by simp only [List.length_cons] at hka; omega
        have hmem : rest[k]'hkR ∈ rest := List.getElem_mem hkR
        have hi2 : i.1 < (rest[k]'hkR).length := i.2
        have hi' : (rest[k]'hkR)[i.1]'hi2 = .pair c d₁ := hi
        exact ((labelCount_eq_zero_iff c (rest[k]'hkR)).mp (hcR _ hmem) ⟨i.1, hi2⟩ d₁ hi').elim
    have hj_c : b.1 = 0 ∧ j.1 = m ∨ b.1 = 1 ∧ j.1 = 0 := by
      rcases b with ⟨kb, hkb⟩
      match kb with
      | 0 =>
        left; refine ⟨rfl, ?_⟩
        have hj2 : j.1 < (U ++ [PolyEdge.pair c false]).length := j.2
        have hj' : (U ++ [PolyEdge.pair c false])[j.1]'hj2 = .pair c d₂ := hj
        by_contra hjm
        have hlt : j.1 < m := by rw [List.length_append, List.length_singleton] at hj2; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj2) hjm
        rw [List.getElem_append_left hlt] at hj'
        exact (labelCount_eq_zero_iff c U).mp hcU ⟨j.1, hlt⟩ d₂ hj'
      | 1 =>
        right; refine ⟨rfl, ?_⟩
        have hj2 : j.1 < (PolyEdge.pair c true :: V).length := j.2
        have hj' : (PolyEdge.pair c true :: V)[j.1]'hj2 = .pair c d₂ := hj
        cases hk' : j.1 with
        | zero => rfl
        | succ r =>
          have hr' : r < V.length := by rw [hk', List.length_cons] at hj2; omega
          simp only [hk', List.getElem_cons_succ] at hj'
          exact ((labelCount_eq_zero_iff c V).mp hcV ⟨r, hr'⟩ d₂ hj').elim
      | k + 2 =>
        have hkR : k < rest.length := by simp only [List.length_cons] at hkb; omega
        have hmem : rest[k]'hkR ∈ rest := List.getElem_mem hkR
        have hj2 : j.1 < (rest[k]'hkR).length := j.2
        have hj' : (rest[k]'hkR)[j.1]'hj2 = .pair c d₂ := hj
        exact ((labelCount_eq_zero_iff c (rest[k]'hkR)).mp (hcR _ hmem) ⟨j.1, hj2⟩ d₂ hj').elim
    let a0 : Fin Ps.length := ⟨0, by simp [Ps]⟩
    let a1 : Fin Ps.length := ⟨1, by simp [Ps]⟩
    have hg_seam : g (a0, bdyPt (edgeParam (m + 1) m false x)) =
        g (a1, bdyPt (edgeParam (n + 1) 0 true x)) := by
      have ht : x / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      obtain ⟨hs0, hs1⟩ := mergeMap_seam hU hV ht
      have hx2 : 2 * (x / 2) = x := by ring
      rw [hx2] at hs0 hs1
      dsimp only [g, mergeMap, a0, a1]
      congr 1; congr 1
      rw [← hs0, ← hs1, (mergePhi0 m hU).apply_symm_apply, (mergePhi1 n hV).apply_symm_apply]
      apply Subtype.ext
      rw [upperHalfHomeo_lower (by linarith [ht.2]) (by linarith [ht.1]),
        lowerHalfHomeo_upper ht.1 ht.2]
      congr 1
      rw [show 2 * Real.pi * (1 - x / 2) = 2 * Real.pi - 2 * Real.pi * (x / 2) by ring, Real.cos_two_pi_sub]
    rcases hi_c with ⟨ha0, him⟩ | ⟨ha1, hi0⟩ <;> rcases hj_c with ⟨hb0, hjm⟩ | ⟨hb1, hj0⟩
    · exfalso; rcases hne with h | h <;> omega
    · have ha' : a = a0 := Fin.ext ha0
      have hb' : b = a1 := Fin.ext hb1
      have hPsA : Ps[a.1]'a.2 = U ++ [PolyEdge.pair c false] :=
        list_getElem_congr Ps ha0 a.2 (by simp [Ps])
      have hPsB : Ps[b.1]'b.2 = PolyEdge.pair c true :: V :=
        list_getElem_congr Ps hb1 b.2 (by simp [Ps])
      have hlenA : Ps[a.1].length = m + 1 := (congrArg List.length hPsA).trans (by simp [m])
      have hlenB : Ps[b.1].length = n + 1 := (congrArg List.length hPsB).trans (by simp [n])
      have hd1 : d₁ = false := by
        have hi2 : i.1 < (U ++ [PolyEdge.pair c false]).length := by
          have hi_lt : i.1 < Ps[a.1].length := i.2; rw [hlenA] at hi_lt; simp; omega
        have hi_eq : (U ++ [PolyEdge.pair c false])[i.1]'hi2 = .pair c d₁ :=
          (getElem_of_list_eq hPsA.symm i.1 hi2 i.2).trans hi
        have h1 : (U ++ [PolyEdge.pair c false])[m]'(by simp [m]) = .pair c d₁ :=
          (list_getElem_congr (U ++ [PolyEdge.pair c false]) him hi2 (by simp [m])).symm.trans hi_eq
        rw [List.getElem_append_right le_rfl] at h1
        simp only [Nat.sub_self, List.getElem_singleton, PolyEdge.pair.injEq] at h1
        exact h1.2.symm
      have hd2 : d₂ = true := by
        have hj2 : j.1 < (PolyEdge.pair c true :: V).length := by
          have hj_lt : j.1 < Ps[b.1].length := j.2; rw [hlenB] at hj_lt; simp; omega
        have hj_eq : (PolyEdge.pair c true :: V)[j.1]'hj2 = .pair c d₂ :=
          (getElem_of_list_eq hPsB.symm j.1 hj2 j.2).trans hj
        have h2 : (PolyEdge.pair c true :: V)[0]'(by simp) = .pair c d₂ :=
          (list_getElem_congr (PolyEdge.pair c true :: V) hj0 hj2 (by simp)).symm.trans hj_eq
        simp only [List.getElem_cons_zero, PolyEdge.pair.injEq] at h2
        exact h2.2.symm
      have hpA : (a, bdyPt (edgeParam Ps[a.1].length i.1 d₁ x)) =
          (a0, bdyPt (edgeParam (m + 1) m false x)) :=
        Prod.ext ha' (bdyPt_edgeParam_congr hlenA him hd1 rfl)
      have hpB : (b, bdyPt (edgeParam Ps[b.1].length j.1 d₂ x)) =
          (a1, bdyPt (edgeParam (n + 1) 0 true x)) :=
        Prod.ext hb' (bdyPt_edgeParam_congr hlenB hj0 hd2 rfl)
      change Relation.EqvGen (MultiWordRel Qs)
        (g (a, bdyPt (edgeParam Ps[a.1].length i.1 d₁ x)))
        (g (b, bdyPt (edgeParam Ps[b.1].length j.1 d₂ x)))
      rw [hpA, hpB, hg_seam]
      exact Relation.EqvGen.refl _
    · have ha' : a = a1 := Fin.ext ha1
      have hb' : b = a0 := Fin.ext hb0
      have hPsA : Ps[a.1]'a.2 = PolyEdge.pair c true :: V :=
        list_getElem_congr Ps ha1 a.2 (by simp [Ps])
      have hPsB : Ps[b.1]'b.2 = U ++ [PolyEdge.pair c false] :=
        list_getElem_congr Ps hb0 b.2 (by simp [Ps])
      have hlenA : Ps[a.1].length = n + 1 := (congrArg List.length hPsA).trans (by simp [n])
      have hlenB : Ps[b.1].length = m + 1 := (congrArg List.length hPsB).trans (by simp [m])
      have hd1 : d₁ = true := by
        have hi2 : i.1 < (PolyEdge.pair c true :: V).length := by
          have hi_lt : i.1 < Ps[a.1].length := i.2; rw [hlenA] at hi_lt; simp; omega
        have hi_eq : (PolyEdge.pair c true :: V)[i.1]'hi2 = .pair c d₁ :=
          (getElem_of_list_eq hPsA.symm i.1 hi2 i.2).trans hi
        have h1 : (PolyEdge.pair c true :: V)[0]'(by simp) = .pair c d₁ :=
          (list_getElem_congr (PolyEdge.pair c true :: V) hi0 hi2 (by simp)).symm.trans hi_eq
        simp only [List.getElem_cons_zero, PolyEdge.pair.injEq] at h1
        exact h1.2.symm
      have hd2 : d₂ = false := by
        have hj2 : j.1 < (U ++ [PolyEdge.pair c false]).length := by
          have hj_lt : j.1 < Ps[b.1].length := j.2; rw [hlenB] at hj_lt; simp; omega
        have hj_eq : (U ++ [PolyEdge.pair c false])[j.1]'hj2 = .pair c d₂ :=
          (getElem_of_list_eq hPsB.symm j.1 hj2 j.2).trans hj
        have h2 : (U ++ [PolyEdge.pair c false])[m]'(by simp [m]) = .pair c d₂ :=
          (list_getElem_congr (U ++ [PolyEdge.pair c false]) hjm hj2 (by simp [m])).symm.trans hj_eq
        rw [List.getElem_append_right le_rfl] at h2
        simp only [Nat.sub_self, List.getElem_singleton, PolyEdge.pair.injEq] at h2
        exact h2.2.symm
      have hpA : (a, bdyPt (edgeParam Ps[a.1].length i.1 d₁ x)) =
          (a1, bdyPt (edgeParam (n + 1) 0 true x)) :=
        Prod.ext ha' (bdyPt_edgeParam_congr hlenA hi0 hd1 rfl)
      have hpB : (b, bdyPt (edgeParam Ps[b.1].length j.1 d₂ x)) =
          (a0, bdyPt (edgeParam (m + 1) m false x)) :=
        Prod.ext hb' (bdyPt_edgeParam_congr hlenB hjm hd2 rfl)
      change Relation.EqvGen (MultiWordRel Qs)
        (g (a, bdyPt (edgeParam Ps[a.1].length i.1 d₁ x)))
        (g (b, bdyPt (edgeParam Ps[b.1].length j.1 d₂ x)))
      rw [hpA, hpB, ← hg_seam]
      exact Relation.EqvGen.refl _
    · exfalso; rcases hne with h | h <;> omega
  · have hmap : ∀ (a₀ : Fin Ps.length) (k₀ : Fin Ps[a₀].length) (d₀ : Bool),
        Ps[a₀][k₀] = .pair l d₀ →
        ∃ (a' : Fin Qs.length) (k' : Fin Qs[a'].length),
          Qs[a'][k'] = .pair l d₀ ∧
          g (a₀, bdyPt (edgeParam Ps[a₀].length k₀.1 d₀ x)) =
            (a', bdyPt (edgeParam Qs[a'].length k'.1 d₀ x)) ∧
          ((a₀.1 = 0 → a'.1 = 0 ∧ k'.1 = k₀.1 ∧ k₀.1 < m) ∧
           (a₀.1 = 1 → a'.1 = 0 ∧ k'.1 = m + (k₀.1 - 1) ∧ 1 ≤ k₀.1) ∧
           (2 ≤ a₀.1 → a'.1 = a₀.1 - 1 ∧ k'.1 = k₀.1)) := by
      intro a₀ k₀ d₀ hk₀
      rcases a₀ with ⟨ka, hka⟩
      match ka with
      | 0 =>
        have hlt : k₀.1 < m := by
          have hklen : k₀.1 < m + 1 := by simpa [Ps, m] using k₀.2
          by_contra hge
          have hkm : k₀.1 = m := by omega
          have h1 : (U ++ [PolyEdge.pair c false])[m]'(by simp [m]) = .pair l d₀ :=
            (list_getElem_congr (U ++ [PolyEdge.pair c false]) hkm k₀.2 (by simp [m])).symm.trans hk₀
          rw [List.getElem_append_right le_rfl] at h1
          simp only [Nat.sub_self, List.getElem_singleton, PolyEdge.pair.injEq] at h1
          exact hlc h1.1.symm
        have hget : (U ++ V)[k₀.1]'(by simp; omega) = .pair l d₀ := by
          have h0 : (U ++ [PolyEdge.pair c false])[k₀.1]'k₀.2 = .pair l d₀ := hk₀
          rw [List.getElem_append_left hlt] at h0
          rw [List.getElem_append_left hlt]; exact h0
        refine ⟨⟨0, by simp [Qs]⟩, ⟨k₀.1, by simp [Qs]; omega⟩, hget, ?_,
          ⟨fun _ => ⟨rfl, rfl, hlt⟩, fun h => by simp at h, fun h => by simp at h⟩⟩
        have hlen1 : (Ps[(⟨0, hka⟩ : Fin Ps.length)]).length = m + 1 := by
          change (U ++ [PolyEdge.pair c false]).length = m + 1; simp [m]
        have hlen2 : (Qs[(⟨0, by simp [Qs]⟩ : Fin Qs.length)]).length = m + n := by
          change (U ++ V).length = m + n; simp [m, n]
        rw [bdyPt_edgeParam_congr hlen1 rfl rfl rfl, bdyPt_edgeParam_congr hlen2 rfl rfl rfl]
        exact mergeMap_U rest c hU hV k₀.1 hlt d₀ x hx
      | 1 =>
        have hpos : 1 ≤ k₀.1 := by
          by_contra h0
          have hk0 : k₀.1 = 0 := by omega
          have h1 : (PolyEdge.pair c true :: V)[0]'(by simp) = .pair l d₀ :=
            (list_getElem_congr (PolyEdge.pair c true :: V) hk0 k₀.2 (by simp)).symm.trans hk₀
          simp only [List.getElem_cons_zero, PolyEdge.pair.injEq] at h1
          exact hlc h1.1.symm
        have hlt : k₀.1 - 1 < n := by have := k₀.2; simp [Ps] at this; omega
        have hget : (U ++ V)[m + (k₀.1 - 1)]'(by simp [m]; omega) = .pair l d₀ := by
          have h0 : (PolyEdge.pair c true :: V)[k₀.1]'k₀.2 = .pair l d₀ := hk₀
          have hkeq : k₀.1 = (k₀.1 - 1) + 1 := by omega
          have h1 : (PolyEdge.pair c true :: V)[(k₀.1 - 1) + 1]'(by simp; omega) = .pair l d₀ :=
            (list_getElem_congr (PolyEdge.pair c true :: V) hkeq k₀.2 (by simp; omega)).symm.trans h0
          rw [List.getElem_cons_succ] at h1
          rw [List.getElem_append_right (by omega)]
          simpa [m] using h1
        refine ⟨⟨0, by simp [Qs]⟩, ⟨m + (k₀.1 - 1), by simp [Qs, m]; omega⟩, hget, ?_,
          ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl, hpos⟩, fun h => by simp at h⟩⟩
        have hlen1 : (Ps[(⟨1, hka⟩ : Fin Ps.length)]).length = n + 1 := by
          change (PolyEdge.pair c true :: V).length = n + 1; simp [n]
        have hlen2 : (Qs[(⟨0, by simp [Qs]⟩ : Fin Qs.length)]).length = m + n := by
          change (U ++ V).length = m + n; simp [m, n]
        have hkeq : k₀.1 = (k₀.1 - 1) + 1 := by omega
        rw [bdyPt_edgeParam_congr hlen1 hkeq rfl rfl, bdyPt_edgeParam_congr hlen2 rfl rfl rfl]
        exact mergeMap_V rest c hU hV (k₀.1 - 1) hlt d₀ x hx
      | k + 2 =>
        refine ⟨⟨k + 1, by simp [Ps, Qs] at hka ⊢; omega⟩, ⟨k₀.1, k₀.2⟩,
          hk₀, rfl, ⟨fun h => by simp at h, fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩⟩
    obtain ⟨a', i', hi', hga, ha_info⟩ := hmap a i d₁ hi
    obtain ⟨b', j', hj', hgb, hb_info⟩ := hmap b j d₂ hj
    have hne' : a'.1 ≠ b'.1 ∨ i'.1 ≠ j'.1 := by
      rcases Nat.lt_or_ge a.1 2 with ha2 | ha2 <;> rcases Nat.lt_or_ge b.1 2 with hb2 | hb2
      · have ha_cases : a.1 = 0 ∨ a.1 = 1 := by omega
        have hb_cases : b.1 = 0 ∨ b.1 = 1 := by omega
        rcases ha_cases with ha0 | ha1 <;> rcases hb_cases with hb0 | hb1
        · obtain ⟨_, hi1, _⟩ := ha_info.1 ha0
          obtain ⟨_, hj1, _⟩ := hb_info.1 hb0
          right; rcases hne with h | h <;> omega
        · obtain ⟨_, hi1, him⟩ := ha_info.1 ha0
          obtain ⟨_, hj1, _⟩ := hb_info.2.1 hb1
          right; omega
        · obtain ⟨_, hi1, _⟩ := ha_info.2.1 ha1
          obtain ⟨_, hj1, hjm⟩ := hb_info.1 hb0
          right; omega
        · obtain ⟨_, hi1, hi_ge⟩ := ha_info.2.1 ha1
          obtain ⟨_, hj1, hj_ge⟩ := hb_info.2.1 hb1
          right; rcases hne with h | h <;> omega
      · have ha_0 : a'.1 = 0 := by
          rcases (show a.1 = 0 ∨ a.1 = 1 by omega) with h | h
          · exact (ha_info.1 h).1
          · exact (ha_info.2.1 h).1
        have hb_pos : b'.1 = b.1 - 1 := (hb_info.2.2 hb2).1
        left; omega
      · have hb_0 : b'.1 = 0 := by
          rcases (show b.1 = 0 ∨ b.1 = 1 by omega) with h | h
          · exact (hb_info.1 h).1
          · exact (hb_info.2.1 h).1
        have ha_pos : a'.1 = a.1 - 1 := (ha_info.2.2 ha2).1
        left; omega
      · obtain ⟨ha1, hi1⟩ := ha_info.2.2 ha2
        obtain ⟨hb1, hj1⟩ := hb_info.2.2 hb2
        rcases hne with h | h
        · left; omega
        · right; omega
    exact Relation.EqvGen.rel _ _ ⟨a', b', i', j', l, d₁, d₂, x, hne', hi', hj', hx, hga, hgb⟩

private lemma mergeMap_bwd {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length)
    (p q : Fin ((U ++ V) :: rest).length × Disk)
    (hr : MultiWordRel ((U ++ V) :: rest) p q) :
    ∃ a b, mergeMap rest c hU hV a = p ∧ mergeMap rest c hU hV b = q ∧
      Relation.EqvGen (MultiWordRel ((U ++ [.pair c false]) :: (.pair c true :: V) :: rest)) a b := by
  let m := U.length
  let n := V.length
  let Ps := (U ++ [PolyEdge.pair c false]) :: (PolyEdge.pair c true :: V) :: rest
  let Qs := (U ++ V) :: rest
  let g := mergeMap rest c hU hV
  rcases hr with ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
  have hpre : ∀ (a₀ : Fin Qs.length) (k₀ : Fin Qs[a₀].length) (d₀ : Bool),
      Qs[a₀][k₀] = .pair l d₀ →
      ∃ (a' : Fin Ps.length) (k' : Fin Ps[a'].length),
        Ps[a'][k'] = .pair l d₀ ∧
        g (a', bdyPt (edgeParam Ps[a'].length k'.1 d₀ x)) =
          (a₀, bdyPt (edgeParam Qs[a₀].length k₀.1 d₀ x)) ∧
        ((a₀.1 = 0 ∧ k₀.1 < m → a'.1 = 0 ∧ k'.1 = k₀.1) ∧
         (a₀.1 = 0 ∧ m ≤ k₀.1 → a'.1 = 1 ∧ k'.1 = k₀.1 - m + 1) ∧
         (1 ≤ a₀.1 → a'.1 = a₀.1 + 1 ∧ k'.1 = k₀.1)) := by
    intro a₀ k₀ d₀ hk₀
    rcases a₀ with ⟨ka, hka⟩
    match ka with
    | 0 =>
      by_cases hlt : k₀.1 < m
      · have hget : (U ++ [PolyEdge.pair c false])[k₀.1]'(by simp; omega) = .pair l d₀ := by
          have h0 : (U ++ V)[k₀.1]'k₀.2 = .pair l d₀ := hk₀
          rw [List.getElem_append_left hlt] at h0
          rw [List.getElem_append_left hlt]; exact h0
        refine ⟨⟨0, by simp [Ps]⟩, ⟨k₀.1, by simp [Ps]; omega⟩, hget, ?_,
          ⟨fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by simp at h⟩⟩
        have hlen1 : (Ps[(⟨0, by simp [Ps]⟩ : Fin Ps.length)]).length = m + 1 := by
          change (U ++ [PolyEdge.pair c false]).length = m + 1; simp [m]
        have hlen2 : (Qs[(⟨0, hka⟩ : Fin Qs.length)]).length = m + n := by
          change (U ++ V).length = m + n; simp [m, n]
        rw [bdyPt_edgeParam_congr hlen1 rfl rfl rfl, bdyPt_edgeParam_congr hlen2 rfl rfl rfl]
        exact mergeMap_U rest c hU hV k₀.1 hlt d₀ x hx
      · have hge : m ≤ k₀.1 := by omega
        have hjn : k₀.1 - m < n := by have := k₀.2; simp [Qs] at this; omega
        have hget : (PolyEdge.pair c true :: V)[k₀.1 - m + 1]'(by simp; omega) = .pair l d₀ := by
          have h0 : (U ++ V)[k₀.1]'k₀.2 = .pair l d₀ := hk₀
          rw [List.getElem_append_right hge] at h0
          simpa [m] using h0
        refine ⟨⟨1, by simp [Ps]⟩, ⟨k₀.1 - m + 1, by simp [Ps]; omega⟩, hget, ?_,
          ⟨fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h⟩⟩
        have hlen1 : (Ps[(⟨1, by simp [Ps]⟩ : Fin Ps.length)]).length = n + 1 := by
          change (PolyEdge.pair c true :: V).length = n + 1; simp [n]
        have hlen2 : (Qs[(⟨0, hka⟩ : Fin Qs.length)]).length = m + n := by
          change (U ++ V).length = m + n; simp [m, n]
        have hmk : m + (k₀.1 - m) = k₀.1 := by omega
        rw [bdyPt_edgeParam_congr hlen1 rfl rfl rfl, bdyPt_edgeParam_congr hlen2 hmk.symm rfl rfl]
        exact mergeMap_V rest c hU hV (k₀.1 - m) hjn d₀ x hx
    | k + 1 =>
      refine ⟨⟨k + 2, by simp [Ps, Qs] at hka ⊢; omega⟩, ⟨k₀.1, k₀.2⟩,
        hk₀, rfl, ⟨fun h => by simp at h, fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩⟩
  obtain ⟨a', i', hi', hga, ha_info⟩ := hpre a i d₁ hi
  obtain ⟨b', j', hj', hgb, hb_info⟩ := hpre b j d₂ hj
  have hne' : a'.1 ≠ b'.1 ∨ i'.1 ≠ j'.1 := by
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · by_cases him : i.1 < m <;> by_cases hjm : j.1 < m
      · obtain ⟨_, hi1⟩ := ha_info.1 ⟨ha0, him⟩
        obtain ⟨_, hj1⟩ := hb_info.1 ⟨hb0, hjm⟩
        right; rcases hne with h | h <;> omega
      · obtain ⟨ha1, _⟩ := ha_info.1 ⟨ha0, him⟩
        obtain ⟨hb1, _⟩ := hb_info.2.1 ⟨hb0, by omega⟩
        left; omega
      · obtain ⟨ha1, _⟩ := ha_info.2.1 ⟨ha0, by omega⟩
        obtain ⟨hb1, _⟩ := hb_info.1 ⟨hb0, hjm⟩
        left; omega
      · obtain ⟨_, hi1⟩ := ha_info.2.1 ⟨ha0, by omega⟩
        obtain ⟨_, hj1⟩ := hb_info.2.1 ⟨hb0, by omega⟩
        right; rcases hne with h | h <;> omega
    · have hb_ge : 2 ≤ b'.1 := by obtain ⟨hb1, _⟩ := hb_info.2.2 (by omega); omega
      have ha_lt : a'.1 < 2 := by
        by_cases him : i.1 < m
        · obtain ⟨ha1, _⟩ := ha_info.1 ⟨ha0, him⟩; omega
        · obtain ⟨ha1, _⟩ := ha_info.2.1 ⟨ha0, by omega⟩; omega
      left; omega
    · have ha_ge : 2 ≤ a'.1 := by obtain ⟨ha1, _⟩ := ha_info.2.2 (by omega); omega
      have hb_lt : b'.1 < 2 := by
        by_cases hjm : j.1 < m
        · obtain ⟨hb1, _⟩ := hb_info.1 ⟨hb0, hjm⟩; omega
        · obtain ⟨hb1, _⟩ := hb_info.2.1 ⟨hb0, by omega⟩; omega
      left; omega
    · obtain ⟨ha1, hi1⟩ := ha_info.2.2 (by omega)
      obtain ⟨hb1, hj1⟩ := hb_info.2.2 (by omega)
      rcases hne with h | h
      · left; omega
      · right; omega
  exact ⟨(a', bdyPt (edgeParam Ps[a'].length i'.1 d₁ x)),
    (b', bdyPt (edgeParam Ps[b'].length j'.1 d₂ x)),
    hga, hgb, Relation.EqvGen.rel _ _ ⟨a', b', i', j', l, d₁, d₂, x, hne', hi', hj', hx, rfl, rfl⟩⟩

private noncomputable def multiPoly_merge {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length)
    (hcU : labelCount c U = 0) (hcV : labelCount c V = 0)
    (hcR : ∀ W ∈ rest, labelCount c W = 0) :
    MultiPolySpace ((U ++ [.pair c false]) :: (.pair c true :: V) :: rest) ≃ₜ
      MultiPolySpace ((U ++ V) :: rest) :=
  quotHomeoOfSurjQuot (mergeMap rest c hU hV)
    (mergeMap_cont rest c hU hV) (mergeMap_surj rest c hU hV)
    (mergeMap_ker rest c hU hV) (mergeMap_fwd rest c hU hV hcU hcV hcR)
    (mergeMap_bwd rest c hU hV)

/- Single-polygon surgery moves derived from MultiPolySpace and DiskSurgery -/

private noncomputable def polyRotate (U V : List PolyEdge) :
    PolySpace (U ++ V) ≃ₜ PolySpace (V ++ U) :=
  (multiPoly_singleton _).symm.trans
    ((multiPoly_rotHead_append U V []).trans (multiPoly_singleton _))

private noncomputable def polyRev (W : List PolyEdge) :
    PolySpace W ≃ₜ PolySpace (revWord W) :=
  (multiPoly_singleton _).symm.trans
    ((multiPoly_revHead W []).trans (multiPoly_singleton _))

private noncomputable def polyFlipLabel (l₀ : ℕ) (W : List PolyEdge) :
    PolySpace W ≃ₜ PolySpace (flipLabel l₀ W) :=
  (multiPoly_singleton _).symm.trans
    ((multiPoly_flipLabel l₀ [W]).trans (multiPoly_singleton _))

private noncomputable def polyMergeFree (a b : ℕ) (U : List PolyEdge) (hU : 1 ≤ U.length) :
    PolySpace (.free a :: .free b :: U) ≃ₜ PolySpace (.free a :: U) := by
  let L : ℕ := U.length + 2
  let L' : ℕ := U.length + 1
  have hL : (0 : ℝ) < (L : ℝ) := by positivity
  have hL' : (0 : ℝ) < (L' : ℝ) := by positivity
  have ha0 : (0 : ℝ) < 2 / (L : ℝ) := div_pos (by norm_num) hL
  have ha1 : 2 / (L : ℝ) < 1 := (div_lt_one hL).mpr (by
    have h3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 3 ≤ L by omega)
    linarith)
  have hb0 : (0 : ℝ) < 1 / (L' : ℝ) := div_pos zero_lt_one hL'
  have hb1 : 1 / (L' : ℝ) < 1 := (div_lt_one hL').mpr (by
    have h2 : (2 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast (show 2 ≤ L' by omega)
    linarith)
  let e : Disk ≃ₜ Disk := pwLinearDiskHomeo ha0 ha1 hb0 hb1
  have he_U : ∀ (k : ℕ) (hk : k < U.length) (d : Bool) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      e (bdyPt (edgeParam L (k + 2) d x)) = bdyPt (edgeParam L' (k + 1) d x) := by
    intro k hk d x hx
    dsimp [e]; rw [pwLinearDiskHomeo_bdyPt]
    set y : ℝ := if d then x else 1 - x
    have hy0 : 0 ≤ y := by dsimp [y]; cases d <;> simp <;> linarith [hx.1, hx.2]
    have hy1 : y ≤ 1 := by dsimp [y]; cases d <;> simp <;> linarith [hx.1, hx.2]
    have hky : (k : ℝ) + y ≤ (U.length : ℝ) := by
      have : (k : ℝ) + 1 ≤ (U.length : ℝ) := by exact_mod_cast hk
      linarith
    have harg : edgeParam L (k + 2) d x = ((k : ℝ) + 2 + y) / (L : ℝ) := by simp [edgeParam, y]
    have hlo : 2 / (L : ℝ) ≤ ((k : ℝ) + 2 + y) / (L : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) hL.le
    have hhi : ((k : ℝ) + 2 + y) / (L : ℝ) ≤ 1 := (div_le_one hL).mpr (by
      have hLu : (L : ℝ) = (U.length : ℝ) + 2 := by simp [L]
      linarith)
    rw [harg, pwLinearFun_ge ha0 ha1 hlo hhi]
    congr 1; dsimp [edgeParam]
    have hLu : (L : ℝ) = (U.length : ℝ) + 2 := by simp [L]
    have hL'u : (L' : ℝ) = (U.length : ℝ) + 1 := by simp [L']
    have hUpos : (0 : ℝ) < (U.length : ℝ) := by exact_mod_cast hU
    push_cast
    rw [hLu, hL'u]
    field_simp [hUpos.ne', (show (U.length : ℝ) + 2 ≠ 0 by linarith), (show (U.length : ℝ) + 1 ≠ 0 by linarith)]
    ring
  refine quotHomeoOfHomeo e ?_ ?_
  · rintro u v ⟨⟨_ | _ | ki, hki⟩, ⟨_ | _ | kj, hkj⟩, l, d₁, d₂, x, hij, hi, hj, hx, rfl, rfl⟩
    · simp at hi
    · simp at hi
    · simp at hi
    · simp at hi
    · simp at hi
    · simp at hi
    · simp at hj
    · simp at hj
    · have hkiU : ki < U.length := by simp at hki; omega
      have hkjU : kj < U.length := by simp at hkj; omega
      let i' : Fin (.free a :: U).length := ⟨ki + 1, by simp; omega⟩
      let j' : Fin (.free a :: U).length := ⟨kj + 1, by simp; omega⟩
      have hi' : (.free a :: U)[i'] = .pair l d₁ := hi
      have hj' : (.free a :: U)[j'] = .pair l d₂ := hj
      have hij' : i' ≠ j' := by
        intro h; apply hij; apply Fin.ext
        have hv : ki + 1 = kj + 1 := congrArg Fin.val h
        dsimp only; omega
      exact Relation.EqvGen.rel _ _ ⟨i', j', l, d₁, d₂, x, hij', hi', hj', hx,
        he_U ki hkiU d₁ x hx, he_U kj hkjU d₂ x hx⟩
  · rintro u v ⟨⟨_ | ki, hki⟩, ⟨_ | kj, hkj⟩, l, d₁, d₂, x, hij, hi, hj, hx, rfl, rfl⟩
    · simp at hi
    · simp at hi
    · simp at hj
    · have hkiU : ki < U.length := by simp at hki; omega
      have hkjU : kj < U.length := by simp at hkj; omega
      let i' : Fin (.free a :: .free b :: U).length := ⟨ki + 2, by simp; omega⟩
      let j' : Fin (.free a :: .free b :: U).length := ⟨kj + 2, by simp; omega⟩
      have hi' : (.free a :: .free b :: U)[i'] = .pair l d₁ := hi
      have hj' : (.free a :: .free b :: U)[j'] = .pair l d₂ := hj
      have hij' : i' ≠ j' := by
        intro h; apply hij; apply Fin.ext
        have hv : ki + 2 = kj + 2 := congrArg Fin.val h
        dsimp only; omega
      have he_inv : ∀ (k : ℕ) (hk : k < U.length) (d : Bool),
          e.symm (bdyPt (edgeParam L' (k + 1) d x)) = bdyPt (edgeParam L (k + 2) d x) := by
        intro k hk d; apply e.injective; rw [e.apply_symm_apply, he_U k hk d x hx]
      exact Relation.EqvGen.rel _ _ ⟨i', j', l, d₁, d₂, x, hij', hi', hj', hx,
        he_inv ki hkiU d₁, he_inv kj hkjU d₂⟩

private noncomputable def polyCancel (U : List PolyEdge) (c : ℕ) (d : Bool)
    (hU : 1 ≤ U.length) (hcU : labelCount c U = 0) :
    PolySpace (U ++ [.pair c d, .pair c (!d)]) ≃ₜ PolySpace U := by
  let m : ℕ := U.length
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hU
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith
  have ha0 : (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 2) := div_pos hm_pos hm2_pos
  have ha1 : (m : ℝ) / ((m : ℝ) + 2) < 1 := (div_lt_one hm2_pos).mpr (by linarith)
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  let φ : Disk ≃ₜ Disk := pwLinearDiskHomeo ha0 ha1 hh0 hh1
  let g : Disk → Disk := fun w => zipDiskHomeo (Quot.mk ZipRel (φ w))
  have hg_cont : Continuous g :=
    zipDiskHomeo.continuous.comp (continuous_quot_mk.comp φ.continuous)
  have hg_surj : Function.Surjective g := fun z => by
    obtain ⟨q, rfl⟩ := zipDiskHomeo.surjective z
    induction q using Quot.ind with | _ u =>
    exact ⟨φ.symm u, by simp [g]⟩
  have hg_U : ∀ (k : ℕ) (hk : k < m) (d₀ : Bool) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      g (bdyPt (edgeParam (m + 2) k d₀ x)) = bdyPt (edgeParam m k d₀ x) := by
    intro k hk d₀ x hx
    dsimp [g, φ]
    rw [pwLinearDiskHomeo_bdyPt]
    set y : ℝ := if d₀ then x else 1 - x
    have hy0 : 0 ≤ y := by dsimp [y]; cases d₀ <;> simp <;> linarith [hx.1, hx.2]
    have hy1 : y ≤ 1 := by dsimp [y]; cases d₀ <;> simp <;> linarith [hx.1, hx.2]
    have hky : (k : ℝ) + y ≤ (m : ℝ) := by
      have h1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
      linarith
    have harg : edgeParam (m + 2) k d₀ x = ((k : ℝ) + y) / ((m : ℝ) + 2) := by
      dsimp [edgeParam, y]; push_cast; rfl
    have hlo : 0 ≤ ((k : ℝ) + y) / ((m : ℝ) + 2) :=
      div_nonneg (add_nonneg (Nat.cast_nonneg k) hy0) hm2_pos.le
    have hhi : ((k : ℝ) + y) / ((m : ℝ) + 2) ≤ (m : ℝ) / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_right hky hm2_pos.le
    rw [harg, pwLinearFun_le ha1 hlo hhi]
    have hval : (1 / 2 / ((m : ℝ) / ((m : ℝ) + 2))) * (((k : ℝ) + y) / ((m : ℝ) + 2)) =
        ((k : ℝ) + y) / (2 * (m : ℝ)) := by field_simp [hm_pos.ne', hm2_pos.ne']
    rw [hval]
    have hs0 : 0 ≤ ((k : ℝ) + y) / (2 * (m : ℝ)) :=
      div_nonneg (add_nonneg (Nat.cast_nonneg k) hy0) (mul_pos two_pos hm_pos).le
    have hs1 : ((k : ℝ) + y) / (2 * (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos two_pos hm_pos) (by positivity : (0 : ℝ) < 2)]; linarith
    rw [zipDiskHomeo_upper hs0 hs1]
    congr 1; dsimp [edgeParam, y]; field_simp [hm_pos.ne']
  have hzip_pair : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 4),
      let x : ℝ := if d then 4 * s else 1 - 4 * s
      φ.symm (bdyPt (1 / 2 + s)) = bdyPt (edgeParam (m + 2) m d x) ∧
      φ.symm (bdyPt (1 - s)) = bdyPt (edgeParam (m + 2) (m + 1) (!d) x) := by
    intro s hs
    dsimp only
    constructor
    · dsimp [φ]
      rw [pwLinearDiskHomeo_symm_bdyPt, pwLinearFun_ge hh0 hh1 (by linarith [hs.1]) (by linarith [hs.2])]
      congr 1; dsimp [edgeParam]; cases d <;> (simp; field_simp [hm2_pos.ne']; ring)
    · dsimp [φ]
      rw [pwLinearDiskHomeo_symm_bdyPt, pwLinearFun_ge hh0 hh1 (by linarith [hs.2]) (by linarith [hs.1])]
      congr 1; dsimp [edgeParam]; cases d <;> (simp; field_simp [hm2_pos.ne']; ring)
  let W := U ++ [.pair c d, .pair c (!d)]
  have hWlen : W.length = m + 2 := by simp [W, m]
  refine quotHomeoOfSurjQuot g hg_cont hg_surj ?_ ?_ ?_
  · intro u v heq
    have hq : Quot.mk ZipRel (φ u) = Quot.mk ZipRel (φ v) := zipDiskHomeo.injective heq
    have hrel : Relation.EqvGen ZipRel (φ u) (φ v) := Quot.eq.mp hq
    have hstep : ∀ a b : Disk, Relation.EqvGen ZipRel a b →
        Relation.EqvGen (WordRel W) (φ.symm a) (φ.symm b) := by
      intro a b h
      induction h with
      | rel _ _ hr =>
        rcases hr with ⟨s, hs, rfl, rfl⟩
        obtain ⟨h1, h2⟩ := hzip_pair s hs
        rw [h1, h2]
        let x : ℝ := if d then 4 * s else 1 - 4 * s
        have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
          dsimp [x]; cases d <;> simp <;> constructor <;> linarith [hs.1, hs.2]
        let im : Fin W.length := ⟨m, by rw [hWlen]; omega⟩
        let im1 : Fin W.length := ⟨m + 1, by rw [hWlen]; omega⟩
        have him : W[im] = .pair c d := by change (U ++ [.pair c d, .pair c (!d)])[m]'_ = _; simp [m]
        have him1 : W[im1] = .pair c (!d) := by change (U ++ [.pair c d, .pair c (!d)])[m + 1]'_ = _; simp [m]
        exact Relation.EqvGen.rel _ _ ⟨im, im1, c, d, !d, x,
          by intro h; have := congrArg Fin.val h; dsimp [im, im1] at this; omega,
          him, him1, hx,
          bdyPt_edgeParam_congr hWlen.symm rfl rfl rfl,
          bdyPt_edgeParam_congr hWlen.symm rfl rfl rfl⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hres := hstep _ _ hrel
    simpa using hres
  · rintro u v ⟨i, j, l, d₁, d₂, x, hij, hi, hj, hx, rfl, rfl⟩
    by_cases hlc : l = c
    · subst hlc
      have hi_ge : i.1 = m ∨ i.1 = m + 1 := by
        have hlt : i.1 < m + 2 := hWlen ▸ i.2
        by_contra hnot
        have him : i.1 < m := by omega
        have : U[i.1]'him = .pair l d₁ := by
          have hi' : (U ++ [.pair l d, .pair l (!d)])[i.1]'i.2 = .pair l d₁ := hi
          rwa [List.getElem_append_left him] at hi'
        exact (labelCount_eq_zero_iff l U).mp hcU ⟨i.1, him⟩ d₁ this
      have hj_ge : j.1 = m ∨ j.1 = m + 1 := by
        have hlt : j.1 < m + 2 := hWlen ▸ j.2
        by_contra hnot
        have hjm : j.1 < m := by omega
        have : U[j.1]'hjm = .pair l d₂ := by
          have hj' : (U ++ [.pair l d, .pair l (!d)])[j.1]'j.2 = .pair l d₂ := hj
          rwa [List.getElem_append_left hjm] at hj'
        exact (labelCount_eq_zero_iff l U).mp hcU ⟨j.1, hjm⟩ d₂ this
      have hzip_eq : g (bdyPt (edgeParam (m + 2) m d x)) = g (bdyPt (edgeParam (m + 2) (m + 1) (!d) x)) := by
        let s : ℝ := if d then x / 4 else (1 - x) / 4
        have hs : s ∈ Set.Icc (0 : ℝ) (1 / 4) := by
          dsimp [s]; cases d <;> simp <;> constructor <;> linarith [hx.1, hx.2]
        obtain ⟨h1, h2⟩ := hzip_pair s hs
        have hxs : (if d then 4 * s else 1 - 4 * s) = x := by dsimp [s]; cases d <;> simp <;> ring
        rw [hxs] at h1 h2
        dsimp [g]; rw [← h1, ← h2, φ.apply_symm_apply, φ.apply_symm_apply]
        exact congrArg zipDiskHomeo (Quot.sound ⟨s, hs, rfl, rfl⟩)
      rcases hi_ge with him | him1 <;> rcases hj_ge with hjm | hjm1
      · exact absurd (Fin.ext (him.trans hjm.symm)) hij
      · have hd1 : d₁ = d := by
          have h1 : (U ++ [.pair l d, .pair l (!d)])[m]'(by rw [hWlen]; omega) = .pair l d₁ :=
            (list_getElem_congr W him i.2 (by rw [hWlen]; omega)).symm.trans hi
          rw [List.getElem_append_right le_rfl] at h1
          simp only [Nat.sub_self, List.getElem_cons_zero, PolyEdge.pair.injEq] at h1
          exact h1.2.symm
        have hd2 : d₂ = !d := by
          have h2 : (U ++ [.pair l d, .pair l (!d)])[m + 1]'(by rw [hWlen]; omega) = .pair l d₂ :=
            (list_getElem_congr W hjm1 j.2 (by rw [hWlen]; omega)).symm.trans hj
          rw [List.getElem_append_right (by omega)] at h2
          simp only [m, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
            PolyEdge.pair.injEq] at h2
          exact h2.2.symm
        subst hd1 hd2
        rw [bdyPt_edgeParam_congr hWlen him rfl rfl, bdyPt_edgeParam_congr hWlen hjm1 rfl rfl, hzip_eq]
        exact Relation.EqvGen.refl _
      · have hd1 : d₁ = !d := by
          have h1 : (U ++ [.pair l d, .pair l (!d)])[m + 1]'(by rw [hWlen]; omega) = .pair l d₁ :=
            (list_getElem_congr W him1 i.2 (by rw [hWlen]; omega)).symm.trans hi
          rw [List.getElem_append_right (by omega)] at h1
          simp only [m, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
            PolyEdge.pair.injEq] at h1
          exact h1.2.symm
        have hd2 : d₂ = d := by
          have h2 : (U ++ [.pair l d, .pair l (!d)])[m]'(by rw [hWlen]; omega) = .pair l d₂ :=
            (list_getElem_congr W hjm j.2 (by rw [hWlen]; omega)).symm.trans hj
          rw [List.getElem_append_right le_rfl] at h2
          simp only [Nat.sub_self, List.getElem_cons_zero, PolyEdge.pair.injEq] at h2
          exact h2.2.symm
        subst hd1 hd2
        rw [bdyPt_edgeParam_congr hWlen him1 rfl rfl, bdyPt_edgeParam_congr hWlen hjm rfl rfl, ← hzip_eq]
        exact Relation.EqvGen.refl _
      · exact absurd (Fin.ext (him1.trans hjm1.symm)) hij
    · have him : i.1 < m := by
        have hlt : i.1 < m + 2 := hWlen ▸ i.2
        by_contra hge
        rcases (show i.1 = m ∨ i.1 = m + 1 by omega) with h | h
        · have h1 : (U ++ [.pair c d, .pair c (!d)])[m]'(by rw [hWlen]; omega) = .pair l d₁ :=
            (list_getElem_congr W h i.2 (by rw [hWlen]; omega)).symm.trans hi
          rw [List.getElem_append_right le_rfl] at h1
          simp only [Nat.sub_self, List.getElem_cons_zero, PolyEdge.pair.injEq] at h1
          exact hlc h1.1.symm
        · have h1 : (U ++ [.pair c d, .pair c (!d)])[m + 1]'(by rw [hWlen]; omega) = .pair l d₁ :=
            (list_getElem_congr W h i.2 (by rw [hWlen]; omega)).symm.trans hi
          rw [List.getElem_append_right (by omega)] at h1
          simp only [m, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
            PolyEdge.pair.injEq] at h1
          exact hlc h1.1.symm
      have hjm : j.1 < m := by
        have hlt : j.1 < m + 2 := hWlen ▸ j.2
        by_contra hge
        rcases (show j.1 = m ∨ j.1 = m + 1 by omega) with h | h
        · have h2 : (U ++ [.pair c d, .pair c (!d)])[m]'(by rw [hWlen]; omega) = .pair l d₂ :=
            (list_getElem_congr W h j.2 (by rw [hWlen]; omega)).symm.trans hj
          rw [List.getElem_append_right le_rfl] at h2
          simp only [Nat.sub_self, List.getElem_cons_zero, PolyEdge.pair.injEq] at h2
          exact hlc h2.1.symm
        · have h2 : (U ++ [.pair c d, .pair c (!d)])[m + 1]'(by rw [hWlen]; omega) = .pair l d₂ :=
            (list_getElem_congr W h j.2 (by rw [hWlen]; omega)).symm.trans hj
          rw [List.getElem_append_right (by omega)] at h2
          simp only [m, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
            PolyEdge.pair.injEq] at h2
          exact hlc h2.1.symm
      have hi' : U[i.1]'him = .pair l d₁ := by
        have hi0 : (U ++ [.pair c d, .pair c (!d)])[i.1]'i.2 = .pair l d₁ := hi
        rwa [List.getElem_append_left him] at hi0
      have hj' : U[j.1]'hjm = .pair l d₂ := by
        have hj0 : (U ++ [.pair c d, .pair c (!d)])[j.1]'j.2 = .pair l d₂ := hj
        rwa [List.getElem_append_left hjm] at hj0
      rw [bdyPt_edgeParam_congr hWlen rfl rfl rfl, bdyPt_edgeParam_congr hWlen rfl rfl rfl,
        hg_U i.1 him d₁ x hx, hg_U j.1 hjm d₂ x hx]
      exact Relation.EqvGen.rel _ _ ⟨⟨i.1, him⟩, ⟨j.1, hjm⟩, l, d₁, d₂, x,
        fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; exact hv)), hi', hj', hx, rfl, rfl⟩
  · rintro u v ⟨i, j, l, d₁, d₂, x, hij, hi, hj, hx, rfl, rfl⟩
    refine ⟨bdyPt (edgeParam (m + 2) i.1 d₁ x), bdyPt (edgeParam (m + 2) j.1 d₂ x),
      hg_U i.1 i.2 d₁ x hx, hg_U j.1 j.2 d₂ x hx, ?_⟩
    have hiW : i.1 < W.length := by rw [hWlen]; have := i.2; omega
    have hjW : j.1 < W.length := by rw [hWlen]; have := j.2; omega
    refine Relation.EqvGen.rel _ _ ⟨⟨i.1, hiW⟩, ⟨j.1, hjW⟩,
      l, d₁, d₂, x, fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; exact hv)), ?_, ?_, hx,
      bdyPt_edgeParam_congr hWlen.symm rfl rfl rfl,
      bdyPt_edgeParam_congr hWlen.symm rfl rfl rfl⟩
    · change (U ++ [.pair c d, .pair c (!d)])[i.1]'hiW = .pair l d₁
      rw [List.getElem_append_left i.2]; exact hi
    · change (U ++ [.pair c d, .pair c (!d)])[j.1]'hjW = .pair l d₂
      rw [List.getElem_append_left j.2]; exact hj

private lemma flipLabel_eq_self {l : ℕ} {W : List PolyEdge} (h : labelCount l W = 0) :
    flipLabel l W = W := by
  apply List.ext_getElem (by simp [flipLabel])
  intro k hk _
  have hkW : k < W.length := by simpa [flipLabel] using hk
  simp only [flipLabel, List.getElem_map]
  cases he : W[k]'hkW with
  | free _ => rfl
  | pair l' d' =>
    dsimp [flipLabelEdge]
    have hne : l' ≠ l := fun hEq => by
      subst hEq; exact (labelCount_eq_zero_iff l' W).mp h ⟨k, hkW⟩ d' he
    rw [if_neg hne]

private noncomputable def polyCutPaste_opp (U₁ U₂ V₁ V₂ : List PolyEdge) (l c : ℕ) (d : Bool)
    (hl_U₁ : labelCount l U₁ = 0) (hl_U₂ : labelCount l U₂ = 0)
    (hl_V₁ : labelCount l V₁ = 0) (hl_V₂ : labelCount l V₂ = 0)
    (hc_U₁ : labelCount c U₁ = 0) (hc_U₂ : labelCount c U₂ = 0)
    (hc_V₁ : labelCount c V₁ = 0) (hc_V₂ : labelCount c V₂ = 0)
    (hcl : c ≠ l) :
    PolySpace ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l (!d)] ++ V₂)) ≃ₜ
      PolySpace (U₂ ++ [.pair c false] ++ U₁ ++ V₂ ++ [.pair c true] ++ V₁) := by
  let U := U₁ ++ [.pair l d] ++ U₂
  let V := V₁ ++ [.pair l (!d)] ++ V₂
  have hU_len : 1 ≤ U.length := by simp [U]; omega
  have hV_len : 1 ≤ V.length := by simp [V]; omega
  have hcU : labelCount c U = 0 := by
    change labelCount c (U₁ ++ [.pair l d] ++ U₂) = 0
    rw [labelCount_append, labelCount_append, hc_U₁, hc_U₂]
    simp [labelCount, hasLabel, hcl.symm]
  have hcV : labelCount c V = 0 := by
    change labelCount c (V₁ ++ [.pair l (!d)] ++ V₂) = 0
    rw [labelCount_append, labelCount_append, hc_V₁, hc_V₂]
    simp [labelCount, hasLabel, hcl.symm]
  have h1 : PolySpace (U ++ V) ≃ₜ MultiPolySpace [U ++ [.pair c false], .pair c true :: V] :=
    ((multiPoly_singleton (U ++ V)).symm).trans
      (multiPoly_merge [] c hU_len hV_len hcU hcV (by simp)).symm
  have hU_rot : U ++ [.pair c false] = (U₁ ++ [.pair l d]) ++ (U₂ ++ [.pair c false]) := by
    simp [U, List.append_assoc]
  have hU_rot2 : (U₂ ++ [.pair c false]) ++ (U₁ ++ [.pair l d]) =
      (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d] := by simp [List.append_assoc]
  have h2 : MultiPolySpace [U ++ [.pair c false], .pair c true :: V] ≃ₜ
      MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d], .pair c true :: V] := by
    rw [hU_rot]
    exact (multiPoly_rotHead_append _ _ _).trans (hU_rot2 ▸ Homeomorph.refl _)
  let swap01 : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hswap1 : MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d], .pair c true :: V] ≃ₜ
      MultiPolySpace [.pair c true :: V, (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] :=
    multiPoly_perm swap01 (fun a => by fin_cases a <;> rfl)
  have hV_rot : .pair c true :: V = (.pair c true :: V₁) ++ (.pair l (!d) :: V₂) := by
    simp [V, List.append_assoc]
  have hV_rot2 : (.pair l (!d) :: V₂) ++ (.pair c true :: V₁) =
      .pair l (!d) :: (V₂ ++ [.pair c true] ++ V₁) := by simp [List.append_assoc]
  have h3 : MultiPolySpace [.pair c true :: V, (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] ≃ₜ
      MultiPolySpace [.pair l (!d) :: (V₂ ++ [.pair c true] ++ V₁),
        (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] := by
    rw [hV_rot]
    exact (multiPoly_rotHead_append _ _ _).trans (hV_rot2 ▸ Homeomorph.refl _)
  have hswap2 : MultiPolySpace [.pair l (!d) :: (V₂ ++ [.pair c true] ++ V₁),
        (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] ≃ₜ
      MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d],
        .pair l (!d) :: (V₂ ++ [.pair c true] ++ V₁)] :=
    multiPoly_perm swap01 (fun a => by fin_cases a <;> rfl)
  have hmerge : MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d],
        .pair l (!d) :: (V₂ ++ [.pair c true] ++ V₁)] ≃ₜ
      PolySpace (U₂ ++ [.pair c false] ++ U₁ ++ V₂ ++ [.pair c true] ++ V₁) := by
    let A := U₂ ++ [.pair c false] ++ U₁
    let B := V₂ ++ [.pair c true] ++ V₁
    have hA_len : 1 ≤ A.length := by simp [A]; omega
    have hB_len : 1 ≤ B.length := by simp [B]; omega
    have hlA : labelCount l A = 0 := by
      change labelCount l (U₂ ++ [.pair c false] ++ U₁) = 0
      rw [labelCount_append, labelCount_append, hl_U₂, hl_U₁]
      simp [labelCount, hasLabel, hcl]
    have hlB : labelCount l B = 0 := by
      change labelCount l (V₂ ++ [.pair c true] ++ V₁) = 0
      rw [labelCount_append, labelCount_append, hl_V₂, hl_V₁]
      simp [labelCount, hasLabel, hcl]
    have hAB : A ++ B = U₂ ++ [.pair c false] ++ U₁ ++ V₂ ++ [.pair c true] ++ V₁ := by
      simp [A, B, List.append_assoc]
    cases d with
    | false =>
      have hm := (multiPoly_merge [] l hA_len hB_len hlA hlB (by simp)).trans (multiPoly_singleton _)
      exact hAB ▸ hm
    | true =>
      have hflip_A : flipLabel l (A ++ [.pair l true]) = A ++ [.pair l false] := by
        rw [flipLabel, List.map_append, show A.map (flipLabelEdge l) = flipLabel l A from rfl,
          flipLabel_eq_self hlA]
        simp [flipLabelEdge]
      have hflip_B : flipLabel l (.pair l false :: B) = .pair l true :: B := by
        rw [flipLabel, List.map_cons, show B.map (flipLabelEdge l) = flipLabel l B from rfl,
          flipLabel_eq_self hlB]
        simp [flipLabelEdge]
      have hmap_eq : [A ++ [.pair l true], .pair l false :: B].map (flipLabel l) =
          [A ++ [.pair l false], .pair l true :: B] := by
        simp [hflip_A, hflip_B]
      have hfl : MultiPolySpace [A ++ [.pair l true], .pair l false :: B] ≃ₜ
          MultiPolySpace [A ++ [.pair l false], .pair l true :: B] :=
        hmap_eq ▸ multiPoly_flipLabel l [A ++ [.pair l true], .pair l false :: B]
      have hm := hfl.trans ((multiPoly_merge [] l hA_len hB_len hlA hlB (by simp)).trans (multiPoly_singleton _))
      exact hAB ▸ hm
  exact h1.trans (h2.trans (hswap1.trans (h3.trans (hswap2.trans hmerge))))

private noncomputable def polyCutPaste_same (U₁ U₂ V₁ V₂ : List PolyEdge) (l c : ℕ) (d : Bool)
    (hl_U₁ : labelCount l U₁ = 0) (hl_U₂ : labelCount l U₂ = 0)
    (hl_V₁ : labelCount l V₁ = 0) (hl_V₂ : labelCount l V₂ = 0)
    (hc_U₁ : labelCount c U₁ = 0) (hc_U₂ : labelCount c U₂ = 0)
    (hc_V₁ : labelCount c V₁ = 0) (hc_V₂ : labelCount c V₂ = 0)
    (hcl : c ≠ l) :
    PolySpace ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l d] ++ V₂)) ≃ₜ
      PolySpace (U₂ ++ [.pair c false] ++ U₁ ++ revWord V₁ ++ [.pair c false] ++ revWord V₂) := by
  let U := U₁ ++ [.pair l d] ++ U₂
  let V := V₁ ++ [.pair l d] ++ V₂
  have hU_len : 1 ≤ U.length := by simp [U]; omega
  have hV_len : 1 ≤ V.length := by simp [V]; omega
  have hcU : labelCount c U = 0 := by
    change labelCount c (U₁ ++ [.pair l d] ++ U₂) = 0
    rw [labelCount_append, labelCount_append, hc_U₁, hc_U₂]
    simp [labelCount, hasLabel, hcl.symm]
  have hcV : labelCount c V = 0 := by
    change labelCount c (V₁ ++ [.pair l d] ++ V₂) = 0
    rw [labelCount_append, labelCount_append, hc_V₁, hc_V₂]
    simp [labelCount, hasLabel, hcl.symm]
  have h1 : PolySpace (U ++ V) ≃ₜ MultiPolySpace [U ++ [.pair c false], .pair c true :: V] :=
    ((multiPoly_singleton (U ++ V)).symm).trans
      (multiPoly_merge [] c hU_len hV_len hcU hcV (by simp)).symm
  have hU_rot : U ++ [.pair c false] = (U₁ ++ [.pair l d]) ++ (U₂ ++ [.pair c false]) := by
    simp [U, List.append_assoc]
  have hU_rot2 : (U₂ ++ [.pair c false]) ++ (U₁ ++ [.pair l d]) =
      (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d] := by simp [List.append_assoc]
  have h2 : MultiPolySpace [U ++ [.pair c false], .pair c true :: V] ≃ₜ
      MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d], .pair c true :: V] := by
    rw [hU_rot]
    exact (multiPoly_rotHead_append _ _ _).trans (hU_rot2 ▸ Homeomorph.refl _)
  let swap01 : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hswap1 : MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d], .pair c true :: V] ≃ₜ
      MultiPolySpace [.pair c true :: V, (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] :=
    multiPoly_perm swap01 (fun a => by fin_cases a <;> rfl)
  have hrevV : revWord (.pair c true :: V) = revWord V₂ ++ [.pair l (!d)] ++ revWord V₁ ++ [.pair c false] := by
    have hcons : .pair c true :: V = [.pair c true] ++ (V₁ ++ ([.pair l d] ++ V₂)) := by
      simp [V, List.append_assoc]
    rw [hcons, revWord_append, revWord_append, revWord_append]
    simp [revWord, flipEdge, List.append_assoc]
  have h3a : MultiPolySpace [.pair c true :: V, (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] ≃ₜ
      MultiPolySpace [revWord V₂ ++ [.pair l (!d)] ++ revWord V₁ ++ [.pair c false],
        (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] :=
    hrevV ▸ multiPoly_revHead (.pair c true :: V) _
  have hV_rot : revWord V₂ ++ [.pair l (!d)] ++ revWord V₁ ++ [.pair c false] =
      revWord V₂ ++ (.pair l (!d) :: (revWord V₁ ++ [.pair c false])) := by simp [List.append_assoc]
  have hV_rot2 : (.pair l (!d) :: (revWord V₁ ++ [.pair c false])) ++ revWord V₂ =
      .pair l (!d) :: (revWord V₁ ++ [.pair c false] ++ revWord V₂) := by simp [List.append_assoc]
  have h3b : MultiPolySpace [revWord V₂ ++ [.pair l (!d)] ++ revWord V₁ ++ [.pair c false],
        (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] ≃ₜ
      MultiPolySpace [.pair l (!d) :: (revWord V₁ ++ [.pair c false] ++ revWord V₂),
        (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] := by
    rw [hV_rot]
    exact (multiPoly_rotHead_append _ _ _).trans (hV_rot2 ▸ Homeomorph.refl _)
  have hswap2 : MultiPolySpace [.pair l (!d) :: (revWord V₁ ++ [.pair c false] ++ revWord V₂),
        (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] ≃ₜ
      MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d],
        .pair l (!d) :: (revWord V₁ ++ [.pair c false] ++ revWord V₂)] :=
    multiPoly_perm swap01 (fun a => by fin_cases a <;> rfl)
  have hmerge : MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d],
        .pair l (!d) :: (revWord V₁ ++ [.pair c false] ++ revWord V₂)] ≃ₜ
      PolySpace (U₂ ++ [.pair c false] ++ U₁ ++ revWord V₁ ++ [.pair c false] ++ revWord V₂) := by
    let A := U₂ ++ [.pair c false] ++ U₁
    let B := revWord V₁ ++ [.pair c false] ++ revWord V₂
    have hA_len : 1 ≤ A.length := by simp [A]; omega
    have hB_len : 1 ≤ B.length := by simp [B]; omega
    have hlA : labelCount l A = 0 := by
      change labelCount l (U₂ ++ [.pair c false] ++ U₁) = 0
      rw [labelCount_append, labelCount_append, hl_U₂, hl_U₁]
      simp [labelCount, hasLabel, hcl]
    have hlB : labelCount l B = 0 := by
      change labelCount l (revWord V₁ ++ [.pair c false] ++ revWord V₂) = 0
      rw [labelCount_append, labelCount_append, labelCount_revWord, labelCount_revWord, hl_V₁, hl_V₂]
      simp [labelCount, hasLabel, hcl]
    have hAB : A ++ B = U₂ ++ [.pair c false] ++ U₁ ++ revWord V₁ ++ [.pair c false] ++ revWord V₂ := by
      simp [A, B, List.append_assoc]
    cases d with
    | false =>
      have hm := (multiPoly_merge [] l hA_len hB_len hlA hlB (by simp)).trans (multiPoly_singleton _)
      exact hAB ▸ hm
    | true =>
      have hflip_A : flipLabel l (A ++ [.pair l true]) = A ++ [.pair l false] := by
        rw [flipLabel, List.map_append, show A.map (flipLabelEdge l) = flipLabel l A from rfl,
          flipLabel_eq_self hlA]
        simp [flipLabelEdge]
      have hflip_B : flipLabel l (.pair l false :: B) = .pair l true :: B := by
        rw [flipLabel, List.map_cons, show B.map (flipLabelEdge l) = flipLabel l B from rfl,
          flipLabel_eq_self hlB]
        simp [flipLabelEdge]
      have hmap_eq : [A ++ [.pair l true], .pair l false :: B].map (flipLabel l) =
          [A ++ [.pair l false], .pair l true :: B] := by
        simp [hflip_A, hflip_B]
      have hfl : MultiPolySpace [A ++ [.pair l true], .pair l false :: B] ≃ₜ
          MultiPolySpace [A ++ [.pair l false], .pair l true :: B] :=
        hmap_eq ▸ multiPoly_flipLabel l [A ++ [.pair l true], .pair l false :: B]
      have hm := hfl.trans ((multiPoly_merge [] l hA_len hB_len hlA hlB (by simp)).trans (multiPoly_singleton _))
      exact hAB ▸ hm
  exact h1.trans (h2.trans (hswap1.trans (h3a.trans (h3b.trans (hswap2.trans hmerge)))))

/- Special base polygon homeomorphisms: 2-gon -> S^2, all-free -> 1-cuff disk -/


private noncomputable def freeOnly_homeo_oneCuff (W : List PolyEdge)
    (hfree : ∀ e ∈ W, ∃ id, e = .free id) :
    PolySpace W ≃ₜ PolySpace [.pair 0 true, .free 0, .pair 0 false] := by
  have h1 : PolySpace W ≃ₜ PolySpace [.free 0] := by
    refine quotHomeoOfEqvGen ?_ ?_
    · rintro u v ⟨i, _, l, d₁, _, _, _, hi, _, _, _, _⟩
      obtain ⟨id, hid⟩ := hfree W[i] (List.getElem_mem i.2)
      rw [hid] at hi; cases hi
    · rintro u v ⟨i, j, _, _, _, _, hij, _, _, _, _, _⟩
      fin_cases i; fin_cases j; exact (hij rfl).elim
  have h2 : PolySpace [.free 0, .pair 0 false, .pair 0 true] ≃ₜ PolySpace [.free 0] :=
    polyCancel [.free 0] 0 false (by simp) (by simp [labelCount, hasLabel])
  have h3 : PolySpace [.free 0, .pair 0 false, .pair 0 true] ≃ₜ
      PolySpace [.pair 0 true, .free 0, .pair 0 false] := by
    have ha : [PolyEdge.free 0, .pair 0 false, .pair 0 true] =
        [PolyEdge.free 0, .pair 0 false] ++ [PolyEdge.pair 0 true] := rfl
    have hb : [PolyEdge.pair 0 true] ++ [PolyEdge.free 0, .pair 0 false] =
        [PolyEdge.pair 0 true, .free 0, .pair 0 false] := rfl
    rw [ha]; exact (polyRotate _ _).trans (hb ▸ Homeomorph.refl _)
  exact h1.trans (h2.symm.trans h3)

private noncomputable def polyRelabel (W : List PolyEdge) (f : ℕ → ℕ)
    (hinj : ∀ l₁ l₂, 1 ≤ labelCount l₁ W → 1 ≤ labelCount l₂ W → f l₁ = f l₂ → l₁ = l₂) :
    PolySpace W ≃ₜ PolySpace (W.map fun | .pair l d => .pair (f l) d | .free _ => .free 0) := by
  let g : PolyEdge → PolyEdge
    | .pair l d => .pair (f l) d
    | .free _ => .free 0
  let W' := W.map g
  have hlen : W'.length = W.length := List.length_map g
  refine quotHomeoOfEqvGen ?_ ?_
  · rintro u v ⟨i, j, l, d₁, d₂, x, hij, hi, hj, hx, rfl, rfl⟩
    let i' : Fin W'.length := finCongr hlen.symm i
    let j' : Fin W'.length := finCongr hlen.symm j
    have hi' : W'[i'] = .pair (f l) d₁ := by
      have h0 : (W.map g)[i.1]'(by rw [List.length_map]; exact i.2) = g W[i.1] := List.getElem_map g
      exact h0.trans (by change g W[i] = _; rw [hi])
    have hj' : W'[j'] = .pair (f l) d₂ := by
      have h0 : (W.map g)[j.1]'(by rw [List.length_map]; exact j.2) = g W[j.1] := List.getElem_map g
      exact h0.trans (by change g W[j] = _; rw [hj])
    refine Relation.EqvGen.rel _ _ ⟨i', j', f l, d₁, d₂, x,
      fun h => hij ((finCongr hlen.symm).injective h), hi', hj', hx,
      bdyPt_edgeParam_congr hlen.symm rfl rfl rfl,
      bdyPt_edgeParam_congr hlen.symm rfl rfl rfl⟩
  · rintro u v ⟨i', j', l', d₁, d₂, x, hij, hi', hj', hx, rfl, rfl⟩
    let i : Fin W.length := finCongr hlen i'
    let j : Fin W.length := finCongr hlen j'
    have hi_map : g W[i] = .pair l' d₁ := by simpa [W', i, List.getElem_map] using hi'
    have hj_map : g W[j] = .pair l' d₂ := by simpa [W', j, List.getElem_map] using hj'
    cases hwi : W[i] with
    | free _ => simp [g, hwi] at hi_map
    | pair l₁ d₁' =>
      cases hwj : W[j] with
      | free _ => simp [g, hwj] at hj_map
      | pair l₂ d₂' =>
        simp [g, hwi] at hi_map; rcases hi_map with ⟨hl1, rfl⟩
        simp [g, hwj] at hj_map; rcases hj_map with ⟨hl2, rfl⟩
        have hc1 : 1 ≤ labelCount l₁ W :=
          List.countP_pos_iff.mpr ⟨W[i], List.getElem_mem i.2, by simp [hwi, hasLabel]⟩
        have hc2 : 1 ≤ labelCount l₂ W :=
          List.countP_pos_iff.mpr ⟨W[j], List.getElem_mem j.2, by simp [hwj, hasLabel]⟩
        have hl12 : l₁ = l₂ := hinj l₁ l₂ hc1 hc2 (hl1.trans hl2.symm)
        subst hl12
        refine Relation.EqvGen.rel _ _ ⟨i, j, l₁, d₁', d₂', x,
          fun h => hij ((finCongr hlen).injective h), hwi, hwj, hx,
          bdyPt_edgeParam_congr hlen rfl rfl rfl,
          bdyPt_edgeParam_congr hlen rfl rfl rfl⟩

end PolygonMoves

private def peToSum : PolyEdge → ℕ × Bool ⊕ ℕ
  | .pair l d => .inl (l, d)
  | .free k => .inr k

private def sumToPe : ℕ × Bool ⊕ ℕ → PolyEdge
  | .inl (l, d) => .pair l d
  | .inr k => .free k

private lemma peToSum_sumToPe (e : ℕ × Bool ⊕ ℕ) : peToSum (sumToPe e) = e := by rcases e with ⟨l, d⟩ | k <;> rfl

private lemma map_peToSum_sumToPe (S : List (ℕ × Bool ⊕ ℕ)) : (S.map sumToPe).map peToSum = S := by
  rw [List.map_map]; simp [Function.comp_def, peToSum_sumToPe]

private def sumLC (l : ℕ) (S : List (ℕ × Bool ⊕ ℕ)) : ℕ :=
  S.countP fun | .inl (k, _) => k == l | .inr _ => false

private lemma sumLC_map_peToSum (l : ℕ) (W : List PolyEdge) :
    sumLC l (W.map peToSum) = labelCount l W := by
  dsimp [sumLC, labelCount]; rw [List.countP_map]; congr 1; funext e; cases e <;> rfl

private lemma labelCount_map_sumToPe (l : ℕ) (S : List (ℕ × Bool ⊕ ℕ)) :
    labelCount l (S.map sumToPe) = sumLC l S := by
  dsimp [sumLC, labelCount]; rw [List.countP_map]; congr 1; funext e; rcases e with ⟨k, d⟩ | k <;> rfl

private def sumWR (S : List (ℕ × Bool ⊕ ℕ)) (u v : Disk) : Prop :=
  ∃ (i j : Fin S.length) (l : ℕ) (a b : Bool) (x : ℝ), i ≠ j ∧
    S[i] = .inl (l, a) ∧ S[j] = .inl (l, b) ∧ x ∈ Icc (0 : ℝ) 1 ∧
    u = bdyPt (((i.1 : ℝ) + if a then x else 1 - x) / S.length) ∧
    v = bdyPt (((j.1 : ℝ) + if b then x else 1 - x) / S.length)

private noncomputable def polySpace_homeo_sum (W : List PolyEdge) :
    PolySpace W ≃ₜ Quot (sumWR (W.map peToSum)) := by
  have hlen : (W.map peToSum).length = W.length := List.length_map peToSum
  refine quotHomeoOfEqvGen ?_ ?_
  · rintro u v ⟨i, j, l, a, b, x, hij, hi, hj, hx, rfl, rfl⟩
    let i' : Fin (W.map peToSum).length := finCongr hlen.symm i
    let j' : Fin (W.map peToSum).length := finCongr hlen.symm j
    have hi' : (W.map peToSum)[i'] = .inl (l, a) := by
      have h0 : (W.map peToSum)[i.1]'(by rw [hlen]; exact i.2) = peToSum W[i.1] := List.getElem_map peToSum
      exact h0.trans (by change peToSum W[i] = _; rw [hi]; rfl)
    have hj' : (W.map peToSum)[j'] = .inl (l, b) := by
      have h0 : (W.map peToSum)[j.1]'(by rw [hlen]; exact j.2) = peToSum W[j.1] := List.getElem_map peToSum
      exact h0.trans (by change peToSum W[j] = _; rw [hj]; rfl)
    refine Relation.EqvGen.rel _ _ ⟨i', j', l, a, b, x,
      fun h => hij ((finCongr hlen.symm).injective h), hi', hj', hx,
      bdyPt_edgeParam_congr hlen.symm rfl rfl rfl,
      bdyPt_edgeParam_congr hlen.symm rfl rfl rfl⟩
  · rintro u v ⟨i', j', l, a, b, x, hij, hi', hj', hx, rfl, rfl⟩
    let i : Fin W.length := finCongr hlen i'
    let j : Fin W.length := finCongr hlen j'
    have hi : W[i] = .pair l a := by
      have h0 : peToSum W[i] = .inl (l, a) := by simpa [i, List.getElem_map] using hi'
      cases h : W[i] with
      | pair l' a' => rw [h] at h0; simp [peToSum] at h0; exact congrArg₂ PolyEdge.pair h0.1 h0.2
      | free _ => rw [h] at h0; simp [peToSum] at h0
    have hj : W[j] = .pair l b := by
      have h0 : peToSum W[j] = .inl (l, b) := by simpa [j, List.getElem_map] using hj'
      cases h : W[j] with
      | pair l' b' => rw [h] at h0; simp [peToSum] at h0; exact congrArg₂ PolyEdge.pair h0.1 h0.2
      | free _ => rw [h] at h0; simp [peToSum] at h0
    refine Relation.EqvGen.rel _ _ ⟨i, j, l, a, b, x,
      fun h => hij ((finCongr hlen).injective h), hi, hj, hx,
      bdyPt_edgeParam_congr hlen rfl rfl rfl,
      bdyPt_edgeParam_congr hlen rfl rfl rfl⟩

private noncomputable def sumSpace_homeo_poly (S : List (ℕ × Bool ⊕ ℕ)) :
    Quot (sumWR S) ≃ₜ PolySpace (S.map sumToPe) := by
  have h := (polySpace_homeo_sum (S.map sumToPe)).symm
  rw [map_peToSum_sumToPe] at h
  exact h

private lemma map_sumToPe_rev (W : List (ℕ × Bool ⊕ ℕ)) :
    (W.reverse.map fun | .inl (l, d) => .inl (l, !d) | .inr k => .inr k).map sumToPe =
      revWord (W.map sumToPe) := by
  dsimp [revWord]
  rw [List.map_reverse, List.map_reverse, List.map_reverse, List.map_map, List.map_map]
  congr 1; congr 1; funext e; rcases e with ⟨l, d⟩ | k <;> rfl

private lemma map_sumToPe_flip (l : ℕ) (W : List (ℕ × Bool ⊕ ℕ)) :
    (W.map fun | .inl (k, d) => .inl (k, if k = l then !d else d) | .inr k => .inr k).map sumToPe =
      flipLabel l (W.map sumToPe) := by
  dsimp [flipLabel]; rw [List.map_map, List.map_map]
  congr 1; funext e; rcases e with ⟨k, d⟩ | k
  · dsimp [Function.comp_def, sumToPe, flipLabelEdge]; split_ifs <;> rfl
  · rfl

private lemma sumLC_split4 {l : ℕ} {U₁ U₂ V₁ V₂ : List (ℕ × Bool ⊕ ℕ)}
    (h : sumLC l (U₁ ++ U₂ ++ V₁ ++ V₂) = 0) :
    labelCount l (U₁.map sumToPe) = 0 ∧ labelCount l (U₂.map sumToPe) = 0 ∧
    labelCount l (V₁.map sumToPe) = 0 ∧ labelCount l (V₂.map sumToPe) = 0 := by
  dsimp [sumLC] at h
  simp only [List.countP_append] at h
  rw [labelCount_map_sumToPe, labelCount_map_sumToPe, labelCount_map_sumToPe, labelCount_map_sumToPe]
  dsimp [sumLC]; omega

private lemma h2_main : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R2.H2 := by
  refine ⟨fun _ => ⟨Homeomorph.refl _⟩, fun _ _ ⟨e⟩ => ⟨e.symm⟩, fun _ _ _ ⟨e1⟩ ⟨e2⟩ => ⟨e1.trans e2⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U V
    have h1 : (U ++ V).map sumToPe = U.map sumToPe ++ V.map sumToPe := List.map_append
    have h2 : (V ++ U).map sumToPe = V.map sumToPe ++ U.map sumToPe := List.map_append
    exact ⟨(sumSpace_homeo_poly (U ++ V)).trans ((h1 ▸ polyRotate (U.map sumToPe) (V.map sumToPe)).trans
      (h2.symm ▸ (sumSpace_homeo_poly (V ++ U)).symm))⟩
  · intro W
    exact ⟨(sumSpace_homeo_poly W).trans ((polyRev (W.map sumToPe)).trans
      ((map_sumToPe_rev W).symm ▸ (sumSpace_homeo_poly _).symm))⟩
  · intro l W
    exact ⟨(sumSpace_homeo_poly W).trans ((polyFlipLabel l (W.map sumToPe)).trans
      ((map_sumToPe_flip l W).symm ▸ (sumSpace_homeo_poly _).symm))⟩
  · intro a b U hU
    have h1 : (Sum.inr a :: Sum.inr b :: U).map sumToPe = .free a :: .free b :: U.map sumToPe := rfl
    have h2 : (Sum.inr a :: U).map sumToPe = .free a :: U.map sumToPe := rfl
    exact ⟨(sumSpace_homeo_poly _).trans ((h1 ▸ polyMergeFree a b (U.map sumToPe) (by simpa using hU)).trans
      (h2.symm ▸ (sumSpace_homeo_poly _).symm))⟩
  · intro U c d hU hcU
    have h1 : (U ++ [Sum.inl (c, d), Sum.inl (c, !d)]).map sumToPe = U.map sumToPe ++ [.pair c d, .pair c (!d)] := by
      simp [sumToPe]
    have hcU' : labelCount c (U.map sumToPe) = 0 := by rw [labelCount_map_sumToPe]; exact hcU
    exact ⟨(sumSpace_homeo_poly _).trans ((h1 ▸ polyCancel (U.map sumToPe) c d (by simpa using hU) hcU').trans
      (sumSpace_homeo_poly U).symm)⟩
  · intro U₁ U₂ V₁ V₂ l c d hl hc hcl
    obtain ⟨hl1, hl2, hl3, hl4⟩ := sumLC_split4 hl
    obtain ⟨hc1, hc2, hc3, hc4⟩ := sumLC_split4 hc
    have h1 : ((U₁ ++ [Sum.inl (l, d)] ++ U₂) ++ (V₁ ++ [Sum.inl (l, !d)] ++ V₂)).map sumToPe =
        (U₁.map sumToPe ++ [.pair l d] ++ U₂.map sumToPe) ++
        (V₁.map sumToPe ++ [.pair l (!d)] ++ V₂.map sumToPe) := by simp [sumToPe]
    have h2 : (U₂ ++ [Sum.inl (c, false)] ++ U₁ ++ V₂ ++ [Sum.inl (c, true)] ++ V₁).map sumToPe =
        U₂.map sumToPe ++ [.pair c false] ++ U₁.map sumToPe ++ V₂.map sumToPe ++ [.pair c true] ++ V₁.map sumToPe := by
      simp [sumToPe]
    exact ⟨(sumSpace_homeo_poly _).trans ((h1 ▸ polyCutPaste_opp _ _ _ _ l c d
      hl1 hl2 hl3 hl4 hc1 hc2 hc3 hc4 hcl).trans (h2.symm ▸ (sumSpace_homeo_poly _).symm))⟩
  · intro U₁ U₂ V₁ V₂ l c d hl hc hcl
    obtain ⟨hl1, hl2, hl3, hl4⟩ := sumLC_split4 hl
    obtain ⟨hc1, hc2, hc3, hc4⟩ := sumLC_split4 hc
    have h1 : ((U₁ ++ [Sum.inl (l, d)] ++ U₂) ++ (V₁ ++ [Sum.inl (l, d)] ++ V₂)).map sumToPe =
        (U₁.map sumToPe ++ [.pair l d] ++ U₂.map sumToPe) ++
        (V₁.map sumToPe ++ [.pair l d] ++ V₂.map sumToPe) := by simp [sumToPe]
    have h2 : (U₂ ++ [Sum.inl (c, false)] ++ U₁ ++
          (V₁.reverse.map (fun | .inl (l, d) => Sum.inl (l, !d) | .inr k => Sum.inr k : ℕ × Bool ⊕ ℕ → ℕ × Bool ⊕ ℕ)) ++
          [Sum.inl (c, false)] ++
          (V₂.reverse.map (fun | .inl (l, d) => Sum.inl (l, !d) | .inr k => Sum.inr k : ℕ × Bool ⊕ ℕ → ℕ × Bool ⊕ ℕ))).map sumToPe =
        U₂.map sumToPe ++ [.pair c false] ++ U₁.map sumToPe ++
        revWord (V₁.map sumToPe) ++ [.pair c false] ++ revWord (V₂.map sumToPe) := by
      simp only [List.map_append, List.map_cons, List.map_nil, sumToPe, map_sumToPe_rev]
    exact ⟨(sumSpace_homeo_poly _).trans ((h1 ▸ polyCutPaste_same _ _ _ _ l c d
      hl1 hl2 hl3 hl4 hc1 hc2 hc3 hc4 hcl).trans (h2.symm ▸ (sumSpace_homeo_poly _).symm))⟩
  · intro W hfree
    have hfree' : ∀ e ∈ W.map sumToPe, ∃ id, e = .free id := by
      intro e he; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      obtain ⟨k, rfl⟩ := hfree s hs; exact ⟨k, rfl⟩
    have h2 : ([Sum.inl (0, true), Sum.inr 0, Sum.inl (0, false)] : List (ℕ × Bool ⊕ ℕ)).map sumToPe =
        [.pair 0 true, .free 0, .pair 0 false] := rfl
    exact ⟨(sumSpace_homeo_poly W).trans ((freeOnly_homeo_oneCuff _ hfree').trans
      (h2.symm ▸ (sumSpace_homeo_poly _).symm))⟩
  · intro W f hinj
    have hinj' : ∀ l₁ l₂, 1 ≤ labelCount l₁ (W.map sumToPe) → 1 ≤ labelCount l₂ (W.map sumToPe) →
        f l₁ = f l₂ → l₁ = l₂ := by
      intro l₁ l₂ h1 h2; rw [labelCount_map_sumToPe] at h1 h2; exact hinj l₁ l₂ h1 h2
    have h2 : (W.map fun | .inl (l, d) => .inl (f l, d) | .inr _ => .inr 0).map sumToPe =
        (W.map sumToPe).map (fun | .pair l d => .pair (f l) d | .free _ => .free 0) := by
      rw [List.map_map, List.map_map]; congr 1; funext e; rcases e with ⟨l, d⟩ | k <;> rfl
    exact ⟨(sumSpace_homeo_poly W).trans ((polyRelabel (W.map sumToPe) f hinj').trans
      (h2.symm ▸ (sumSpace_homeo_poly _).symm))⟩

end PolygonSurgeryMoves

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R2.H2 := PolygonSurgeryMoves.h2_main
