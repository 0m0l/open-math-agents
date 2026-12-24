import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R2
import Mathlib

/-!
Proof of `PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R4.H1.R1.H2.R2.H4`: the 2-gon polygon quotient is homeomorphic to `Metric.sphere` and each
canonical handle/crosscap/cuff polygon quotient is homeomorphic to `Quot (R o p n)`.
-/

open Set Filter Topology Finset
open scoped BigOperators Classical

namespace CanonicalModels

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

private def SphereTwoRel (u v : Disk) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), u = bdyPt t ∧ v = bdyPt (1 - t)

private noncomputable def twoGonHomeoSphere :
    Quot SphereTwoRel ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  let f_vec (w : Disk) : EuclideanSpace ℝ (Fin 3) :=
    let x := w.1.re
    let y := w.1.im
    let s := Real.sqrt (1 - x ^ 2)
    WithLp.toLp 2 ![x, if s = 0 then 0 else s * Real.sin (Real.pi * y / s),
      if s = 0 then 0 else s * Real.cos (Real.pi * y / s)]
  have hf_mem : ∀ w : Disk, f_vec w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro w
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hx : w.1.re ^ 2 ≤ 1 := disk_re_sq_le_one w
    set s := Real.sqrt (1 - w.1.re ^ 2)
    have hs_sq : s ^ 2 = 1 - w.1.re ^ 2 := Real.sq_sqrt (by linarith)
    have hsum : ∑ i : Fin 3, ‖f_vec w i‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_three]
      dsimp [f_vec]
      simp only [sq_abs]
      by_cases hs0 : s = 0
      · have hs0' : Real.sqrt (1 - w.1.re ^ 2) = 0 := hs0
        simp only [hs0', ite_true]
        have hx1 : w.1.re ^ 2 = 1 := by
          have : s ^ 2 = 0 := by rw [hs0]; ring
          linarith
        linarith
      · have hs0' : Real.sqrt (1 - w.1.re ^ 2) ≠ 0 := hs0
        simp only [hs0', ite_false]
        have hsc := Real.sin_sq_add_cos_sq (Real.pi * w.1.im / s)
        nlinarith [hs_sq]
    rw [hsum, Real.sqrt_one]
  let f : Disk → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun w => ⟨f_vec w, hf_mem w⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have hre : Continuous (fun w : Disk => w.1.re) := Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous (fun w : Disk => w.1.im) := Complex.continuous_im.comp continuous_subtype_val
    have hs : Continuous (fun w : Disk => Real.sqrt (1 - w.1.re ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))
    have hcoord : ∀ (trig : ℝ → ℝ), Continuous trig → (∀ a, |trig a| ≤ 1) →
        Continuous (fun w : Disk =>
          let s := Real.sqrt (1 - w.1.re ^ 2)
          if s = 0 then (0 : ℝ) else s * trig (Real.pi * w.1.im / s)) := by
      intro trig htrig hbdd
      rw [continuous_iff_continuousAt]
      intro w
      by_cases hs0 : Real.sqrt (1 - w.1.re ^ 2) = 0
      · rw [Metric.continuousAt_iff]
        intro ε hε
        have hs_at : ContinuousAt (fun u : Disk => Real.sqrt (1 - u.1.re ^ 2)) w := hs.continuousAt
        rw [Metric.continuousAt_iff] at hs_at
        obtain ⟨δ, hδ, hδ_bound⟩ := hs_at ε hε
        refine ⟨δ, hδ, fun u hu => ?_⟩
        have hsu : Real.sqrt (1 - u.1.re ^ 2) < ε := by
          have := hδ_bound hu
          rw [hs0, Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at this
          exact this
        rw [Real.dist_eq, if_pos hs0, sub_zero]
        by_cases hsu0 : Real.sqrt (1 - u.1.re ^ 2) = 0
        · simp [hsu0, hε]
        · rw [if_neg hsu0, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          calc Real.sqrt (1 - u.1.re ^ 2) * |trig (Real.pi * u.1.im / Real.sqrt (1 - u.1.re ^ 2))|
              ≤ Real.sqrt (1 - u.1.re ^ 2) * 1 := mul_le_mul_of_nonneg_left (hbdd _) (Real.sqrt_nonneg _)
            _ < ε := by linarith
      · have hopen : IsOpen {u : Disk | Real.sqrt (1 - u.1.re ^ 2) ≠ 0} := isOpen_ne.preimage hs
        have hcont_on : ContinuousOn (fun u : Disk =>
            Real.sqrt (1 - u.1.re ^ 2) * trig (Real.pi * u.1.im / Real.sqrt (1 - u.1.re ^ 2)))
            {u : Disk | Real.sqrt (1 - u.1.re ^ 2) ≠ 0} :=
          hs.continuousOn.mul (htrig.comp_continuousOn
            ((continuous_const.mul him).continuousOn.div hs.continuousOn (fun _ hu => hu)))
        refine (hcont_on.continuousAt (hopen.mem_nhds hs0)).congr ?_
        filter_upwards [hopen.mem_nhds hs0] with u hu
        simp [hu]
    have hc1 := hcoord Real.sin Real.continuous_sin Real.abs_sin_le_one
    have hc2 := hcoord Real.cos Real.continuous_cos Real.abs_cos_le_one
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa [f_vec] using hre
    · simpa [f_vec] using hc1
    · simpa [f_vec] using hc2
  have hf_surj : Function.Surjective f := by
    intro p
    have hp_norm : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp_sq : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
      have h1 : ‖p.1‖ ^ 2 = 1 := by rw [hp_norm, one_pow]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    set x := p.1 0
    set s := Real.sqrt (1 - x ^ 2)
    have hx : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)]
    by_cases hs0 : s = 0
    · have hs_sq : 1 - x ^ 2 = 0 := by
        have := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by linarith)
        rw [show Real.sqrt (1 - x ^ 2) = s from rfl, hs0] at this; linarith
      have hp1 : p.1 1 = 0 := by nlinarith [sq_nonneg (p.1 2)]
      have hp2 : p.1 2 = 0 := by nlinarith [sq_nonneg (p.1 1)]
      refine ⟨⟨⟨x, 0⟩, mem_disk_of_re_im hx (by simp)⟩, ?_⟩
      apply Subtype.ext; ext i; fin_cases i
      · simp [f, f_vec, x]
      · simp [f, f_vec, show Real.sqrt (1 - x ^ 2) = 0 from hs0, hp1]
      · simp [f, f_vec, show Real.sqrt (1 - x ^ 2) = 0 from hs0, hp2]
    · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      have hs_sq : s ^ 2 = p.1 1 ^ 2 + p.1 2 ^ 2 := by
        have := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by linarith); linarith
      let c : ℂ := ⟨p.1 2 / s, p.1 1 / s⟩
      have hc_norm : ‖c‖ = 1 := by
        have hns : Complex.normSq c = 1 := by
          rw [Complex.normSq_apply]; dsimp [c]
          have : (p.1 2 / s) * (p.1 2 / s) + (p.1 1 / s) * (p.1 1 / s) = (p.1 1 ^ 2 + p.1 2 ^ 2) / s ^ 2 := by ring
          rw [this, ← hs_sq, div_self (pow_ne_zero 2 hs0)]
        rw [Complex.normSq_eq_norm_sq] at hns
        nlinarith [norm_nonneg c]
      set α := Complex.arg c
      have hα_lo : -Real.pi ≤ α := (Complex.neg_pi_lt_arg c).le
      have hα_hi : α ≤ Real.pi := Complex.arg_le_pi c
      have hcos_α : Real.cos α = p.1 2 / s := by
        have := Complex.cos_arg (show c ≠ 0 by intro h; rw [h, norm_zero] at hc_norm; norm_num at hc_norm)
        simpa [c, hc_norm] using this
      have hsin_α : Real.sin α = p.1 1 / s := by
        have := Complex.sin_arg c
        simpa [c, hc_norm] using this
      set y := s * α / Real.pi
      have hy_le : |y| ≤ s := by
        dsimp [y]
        rw [abs_div, abs_mul, abs_of_pos hs_pos, abs_of_pos Real.pi_pos,
          div_le_iff₀ Real.pi_pos]
        have : |α| ≤ Real.pi := abs_le.mpr ⟨hα_lo, hα_hi⟩
        nlinarith
      refine ⟨⟨⟨x, y⟩, mem_disk_of_re_im hx hy_le⟩, ?_⟩
      apply Subtype.ext; ext i; fin_cases i
      · simp [f, f_vec, x]
      · dsimp [f, f_vec]
        have hs0' : Real.sqrt (1 - x ^ 2) ≠ 0 := hs0
        simp only [hs0', ite_false]
        have harg : Real.pi * y / s = α := by dsimp [y]; field_simp [Real.pi_ne_zero, hs0]
        rw [show Real.sqrt (1 - x ^ 2) = s from rfl, harg, hsin_α, mul_div_cancel₀ _ hs0]
      · dsimp [f, f_vec]
        have hs0' : Real.sqrt (1 - x ^ 2) ≠ 0 := hs0
        simp only [hs0', ite_false]
        have harg : Real.pi * y / s = α := by dsimp [y]; field_simp [Real.pi_ne_zero, hs0]
        rw [show Real.sqrt (1 - x ^ 2) = s from rfl, harg, hcos_α, mul_div_cancel₀ _ hs0]
  have hf_ker : ∀ w₁ w₂, f w₁ = f w₂ ↔ Relation.EqvGen SphereTwoRel w₁ w₂ := by
    intro w₁ w₂
    constructor
    · intro heq
      have hvec : f_vec w₁ = f_vec w₂ := congrArg Subtype.val heq
      have hx : w₁.1.re = w₂.1.re := by
        simpa [f_vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hvec
      set s := Real.sqrt (1 - w₁.1.re ^ 2)
      by_cases hs0 : s = 0
      · have hy1 : w₁.1.im = 0 := by
          have := disk_im_le_sqrt w₁; rw [show Real.sqrt (1 - w₁.1.re ^ 2) = 0 from hs0] at this
          exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
        have hy2 : w₂.1.im = 0 := by
          have := disk_im_le_sqrt w₂; rw [← hx, show Real.sqrt (1 - w₁.1.re ^ 2) = 0 from hs0] at this
          exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
        have : w₁ = w₂ := Subtype.ext (Complex.ext hx (hy1.trans hy2.symm))
        rw [this]; exact Relation.EqvGen.refl _
      · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
        have h1 : s * Real.sin (Real.pi * w₁.1.im / s) = s * Real.sin (Real.pi * w₂.1.im / s) := by
          have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hvec
          dsimp [f_vec] at h
          have hs0' : Real.sqrt (1 - w₁.1.re ^ 2) ≠ 0 := hs0
          rw [← hx, if_neg hs0', if_neg hs0'] at h
          exact h
        have h2 : s * Real.cos (Real.pi * w₁.1.im / s) = s * Real.cos (Real.pi * w₂.1.im / s) := by
          have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hvec
          dsimp [f_vec] at h
          have hs0' : Real.sqrt (1 - w₁.1.re ^ 2) ≠ 0 := hs0
          rw [← hx, if_neg hs0', if_neg hs0'] at h
          exact h
        have hsin := mul_left_cancel₀ hs0 h1
        have hcos := mul_left_cancel₀ hs0 h2
        have hexp : Complex.exp (↑(Real.pi * w₁.1.im / s) * Complex.I) =
            Complex.exp (↑(Real.pi * w₂.1.im / s) * Complex.I) := by
          apply Complex.ext
          · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]; exact hcos
          · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]; exact hsin
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
        have hdiff_c : ((w₁.1.im - w₂.1.im : ℝ) : ℂ) = ((2 * s * (k : ℝ) : ℝ) : ℂ) := by
          have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
          push_cast at hk ⊢
          field_simp [hs_c] at hk
          linear_combination hk
        have hdiff : w₁.1.im - w₂.1.im = 2 * s * (k : ℝ) := Complex.ofReal_injective hdiff_c
        have hb1 : -s ≤ w₁.1.im ∧ w₁.1.im ≤ s := abs_le.mp (disk_im_le_sqrt w₁)
        have hb2 : -s ≤ w₂.1.im ∧ w₂.1.im ≤ s := by
          have := disk_im_le_sqrt w₂
          rw [← hx] at this
          exact abs_le.mp this
        have hk_lo : -1 ≤ k := by
          have : (-2 : ℝ) * s ≤ 2 * s * (k : ℝ) := by linarith
          have : (-1 : ℝ) ≤ (k : ℝ) := by nlinarith
          exact_mod_cast this
        have hk_hi : k ≤ 1 := by
          have : 2 * s * (k : ℝ) ≤ 2 * s := by linarith
          have : (k : ℝ) ≤ 1 := by nlinarith
          exact_mod_cast this
        have hpair : ∀ u v : Disk, u.1.re = v.1.re → u.1.im = Real.sqrt (1 - u.1.re ^ 2) →
            v.1.im = -Real.sqrt (1 - v.1.re ^ 2) → SphereTwoRel u v := by
          intro u v huv huim hvim
          have hu_le : |u.1.re| ≤ 1 := by
            have := disk_re_sq_le_one u; nlinarith [sq_abs u.1.re, abs_nonneg u.1.re]
          set t : ℝ := Real.arccos u.1.re / (2 * Real.pi)
          have ht0 : 0 ≤ t := div_nonneg (Real.arccos_nonneg _) (by positivity)
          have ht1 : t ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
            linarith [Real.arccos_le_pi u.1.re]
          have hcos_t : Real.cos (2 * Real.pi * t) = u.1.re := by
            dsimp [t]; rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
              Real.cos_arccos (abs_le.mp hu_le).1 (abs_le.mp hu_le).2]
          have hsin_t : Real.sin (2 * Real.pi * t) = Real.sqrt (1 - u.1.re ^ 2) := by
            dsimp [t]; rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Real.sin_arccos]
          refine ⟨t, ⟨ht0, ht1⟩, ?_, ?_⟩
          · apply Subtype.ext; apply Complex.ext
            · rw [(bdyPt_re_im t).1, hcos_t]
            · rw [(bdyPt_re_im t).2, hsin_t, huim]
          · apply Subtype.ext; apply Complex.ext
            · rw [(bdyPt_re_im (1 - t)).1, show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring,
                Real.cos_two_pi_sub, hcos_t, huv]
            · rw [(bdyPt_re_im (1 - t)).2, show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring,
                Real.sin_two_pi_sub, hsin_t, hvim, huv]
        have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · have hy1 : w₁.1.im = -s := by push_cast at hdiff; linarith
          have hy2 : w₂.1.im = s := by push_cast at hdiff; linarith
          exact (Relation.EqvGen.rel _ _ (hpair w₂ w₁ hx.symm (hx ▸ hy2) hy1)).symm
        · have hy : w₁.1.im = w₂.1.im := by simp at hdiff; linarith
          rw [Subtype.ext (Complex.ext hx hy)]
          exact Relation.EqvGen.refl _
        · have hy1 : w₁.1.im = s := by push_cast at hdiff; linarith
          have hy2 : w₂.1.im = -s := by push_cast at hdiff; linarith
          exact Relation.EqvGen.rel _ _ (hpair w₁ w₂ hx hy1 (hx ▸ hy2))
    · intro hrel
      induction hrel with
      | rel _ _ h =>
        rcases h with ⟨t, ht, rfl, rfl⟩
        apply Subtype.ext; ext i
        obtain ⟨hre1, him1⟩ := bdyPt_re_im t
        obtain ⟨hre2, him2⟩ := bdyPt_re_im (1 - t)
        have hre_eq : (bdyPt (1 - t) : ℂ).re = (bdyPt t : ℂ).re := by
          rw [hre1, hre2, show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring, Real.cos_two_pi_sub]
        have him_eq : (bdyPt (1 - t) : ℂ).im = -(bdyPt t : ℂ).im := by
          rw [him1, him2, show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring, Real.sin_two_pi_sub]
        have hsin_nn : 0 ≤ Real.sin (2 * Real.pi * t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos])
        have hsqrt : Real.sqrt (1 - (bdyPt t : ℂ).re ^ 2) = (bdyPt t : ℂ).im := by
          rw [hre1, him1, show 1 - Real.cos (2 * Real.pi * t) ^ 2 = Real.sin (2 * Real.pi * t) ^ 2 by
            linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)], Real.sqrt_sq hsin_nn]
        fin_cases i
        · simp [f, f_vec, hre_eq]
        · dsimp [f, f_vec]
          simp only [hre_eq, him_eq, hsqrt]
          by_cases hs0 : (bdyPt t : ℂ).im = 0
          · simp [hs0]
          · simp only [if_neg hs0]
            rw [mul_div_cancel_right₀ _ hs0, mul_neg, neg_div, mul_div_cancel_right₀ _ hs0,
              Real.sin_neg, Real.sin_pi, neg_zero]
        · dsimp [f, f_vec]
          simp only [hre_eq, him_eq, hsqrt]
          by_cases hs0 : (bdyPt t : ℂ).im = 0
          · simp [hs0]
          · simp only [if_neg hs0]
            rw [mul_div_cancel_right₀ _ hs0, mul_neg, neg_div, mul_div_cancel_right₀ _ hs0, Real.cos_neg]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact quotHomeoOfSurj f hf_cont hf_surj hf_ker


end DiskSurgery

inductive PolyEdge : Type
  | pair (lbl : ℕ) (dir : Bool)
  | free (id : ℕ)
  deriving DecidableEq

private noncomputable def edgeParam (L k : ℕ) (d : Bool) (x : ℝ) : ℝ :=
  ((k : ℝ) + if d then x else 1 - x) / (L : ℝ)

private def WordRel (W : List PolyEdge) (u v : Disk) : Prop :=
  ∃ (i j : Fin W.length) (l : ℕ) (d₁ d₂ : Bool) (x : ℝ),
    i ≠ j ∧ W[i] = .pair l d₁ ∧ W[j] = .pair l d₂ ∧
    x ∈ Set.Icc (0 : ℝ) 1 ∧
    u = bdyPt (edgeParam W.length i.1 d₁ x) ∧
    v = bdyPt (edgeParam W.length j.1 d₂ x)

abbrev PolySpace (W : List PolyEdge) : Type := Quot (WordRel W)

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

private noncomputable def twoGon_sphere_homeo (l : ℕ) (d : Bool) :
    PolySpace [.pair l d, .pair l (!d)] ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hrel : PolySpace [.pair l d, .pair l (!d)] ≃ₜ Quot SphereTwoRel := by
    refine quotHomeoOfEqvGen ?_ ?_
    · rintro u v ⟨⟨ki, hi2⟩, ⟨kj, hj2⟩, l', d₁, d₂, x, hij, hi, hj, hx, rfl, rfl⟩
      rcases ki with _ | _ | ki <;> rcases kj with _ | _ | kj
      · exact (hij rfl).elim
      · have hi' : PolyEdge.pair l d = PolyEdge.pair l' d₁ := hi
        have hj' : PolyEdge.pair l (!d) = PolyEdge.pair l' d₂ := hj
        injection hi' with _ hd1
        injection hj' with _ hd2
        let t : ℝ := if d then x / 2 else (1 - x) / 2
        have ht : t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
          dsimp [t]; cases d <;> simp <;> constructor <;> linarith [hx.1, hx.2]
        refine Relation.EqvGen.rel _ _ ⟨t, ht, ?_, ?_⟩
        · congr 1; rw [← hd1]; dsimp [edgeParam, t]; cases d <;> simp
        · congr 1; rw [← hd2]; dsimp [edgeParam, t]; cases d <;> simp <;> ring
      · simp at hj2
      · have hi' : PolyEdge.pair l (!d) = PolyEdge.pair l' d₁ := hi
        have hj' : PolyEdge.pair l d = PolyEdge.pair l' d₂ := hj
        injection hi' with _ hd1
        injection hj' with _ hd2
        let t : ℝ := if d then x / 2 else (1 - x) / 2
        have ht : t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
          dsimp [t]; cases d <;> simp <;> constructor <;> linarith [hx.1, hx.2]
        refine (Relation.EqvGen.rel _ _ ⟨t, ht, ?_, ?_⟩).symm
        · congr 1; rw [← hd2]; dsimp [edgeParam, t]; cases d <;> simp
        · congr 1; rw [← hd1]; dsimp [edgeParam, t]; cases d <;> simp <;> ring
      · exact (hij rfl).elim
      · simp at hj2
      · simp at hi2
      · simp at hi2
      · simp at hi2
    · rintro u v ⟨t, ht, rfl, rfl⟩
      let x : ℝ := if d then 2 * t else 1 - 2 * t
      have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [x]; cases d <;> simp <;> constructor <;> linarith [ht.1, ht.2]
      refine Relation.EqvGen.rel _ _ ⟨0, 1, l, d, !d, x, Fin.zero_ne_one, rfl, rfl, hx, ?_, ?_⟩
      · congr 1; dsimp [edgeParam, x]; cases d <;> simp
      · congr 1; dsimp [edgeParam, x]; cases d <;> simp <;> ring
  exact hrel.trans twoGonHomeoSphere
private def handleBlock (i : ℕ) : List PolyEdge :=
  [.pair (2 * i) true, .pair (2 * i + 1) true, .pair (2 * i) false, .pair (2 * i + 1) false]

private def crosscapBlock (i : ℕ) : List PolyEdge :=
  [.pair i true, .pair i true]

private def cuffBlock (c f : ℕ) : List PolyEdge :=
  [.pair c true, .free f, .pair c false]

private def canonWord (o : Bool) (p n : ℕ) : List PolyEdge :=
  (if o then (List.range p).flatMap handleBlock else (List.range p).flatMap crosscapBlock) ++
  (List.range n).flatMap fun j => cuffBlock (2 * p + j) 0

section CanonicalMatch

private def CanonR (o : Bool) (p n : ℕ) (u v : Disk) : Prop :=
  let d : ℝ := (if o then 4 else 2) * p + 3 * n
  let edge (s t : ℝ) := u = bdyPt (s / d) ∧ v = bdyPt (t / d)
  (∃ (i : Fin p) (x : Icc (0 : ℝ) 1), if o then
      edge (4 * i + x) (4 * i + 3 - x) ∨ edge (4 * i + 1 + x) (4 * i + 4 - x)
    else edge (2 * i + x) (2 * i + 1 + x)) ∨
    ∃ (i : Fin n) (x : Icc (0 : ℝ) 1), edge (-(3 * i + x)) (-(3 * i + 3 - x))

private lemma flatMap_range_length {α : Type*} (m : ℕ) (f : ℕ → List α)
    (hf : ∀ k, (f k).length = m) : ∀ n : ℕ, ((List.range n).flatMap f).length = m * n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hf, flatMap_range_length m f hf n]; ring

private lemma flatMap_range_getElem {α : Type*} (m : ℕ) (f : ℕ → List α)
    (hf : ∀ k, (f k).length = m) (hm : 0 < m) : ∀ (n k : ℕ)
    (hk : k < ((List.range n).flatMap f).length),
    ((List.range n).flatMap f)[k]'hk = (f (k / m))[k % m]'(by rw [hf]; exact Nat.mod_lt _ hm)
  | 0, k, hk => by simp at hk
  | n + 1, k, hk => by
    have hlen : ((List.range n).flatMap f).length = m * n := flatMap_range_length m f hf n
    have hlen1 : ((List.range (n + 1)).flatMap f).length = m * (n + 1) := flatMap_range_length m f hf (n + 1)
    have hsplit : (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [getElem_of_list_eq hsplit k hk (hsplit ▸ hk)]
    by_cases hlt : k < m * n
    · rw [List.getElem_append_left (by omega)]
      exact flatMap_range_getElem m f hf hm n k (by omega)
    · rw [List.getElem_append_right (by omega)]
      have hk1 : k < m * (n + 1) := hlen1 ▸ hk
      have hq := Nat.div_add_mod k m
      have hrm := Nat.mod_lt k hm
      have hdiv : k / m = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · have hm1 : m * (k / m + 1) ≤ m * n := Nat.mul_le_mul_left m h1
          rw [Nat.mul_add, Nat.mul_one] at hm1; omega
        · have hm2 : m * (n + 1) ≤ m * (k / m) := Nat.mul_le_mul_left m h2
          omega
      have hidx : k - ((List.range n).flatMap f).length = k % m := by rw [hdiv] at hq; omega
      have hfn : ∀ {a b : ℕ} (_ : a = b) (r : ℕ) (hr1 : r < (f a).length) (hr2 : r < (f b).length),
          (f a)[r]'hr1 = (f b)[r]'hr2 := by rintro a _ rfl _ _ _; rfl
      have hmod_lt : k % m < (f n).length := by rw [hf]; exact hrm
      exact (list_getElem_congr (f n) hidx _ hmod_lt).trans (hfn hdiv.symm (k % m) hmod_lt _)

private lemma canonWord_length (o : Bool) (p n : ℕ) :
    (canonWord o p n).length = (if o then 4 else 2) * p + 3 * n := by
  cases o
  · simp only [canonWord, Bool.false_eq_true, ↓reduceIte, List.length_append]
    rw [flatMap_range_length 2 crosscapBlock (fun _ => rfl),
      flatMap_range_length 3 (fun j => cuffBlock (2 * p + j) 0) (fun _ => rfl)]
  · simp only [canonWord, ↓reduceIte, List.length_append]
    rw [flatMap_range_length 4 handleBlock (fun _ => rfl),
      flatMap_range_length 3 (fun j => cuffBlock (2 * p + j) 0) (fun _ => rfl)]

private noncomputable def canonWord_homeo_quotR (o : Bool) (p n : ℕ)
    (hcond : 1 ≤ p ∨ (o = true ∧ 1 ≤ n)) :
    PolySpace (canonWord o p n) ≃ₜ Quot (CanonR o p n) := by
  let W := canonWord o p n
  let L := W.length
  let base : ℕ := (if o then 4 else 2) * p
  let d : ℝ := (if o then 4 else 2) * p + 3 * n
  have hL : (canonWord o p n).length = base + 3 * n := canonWord_length o p n
  have hL' : L = base + 3 * n := hL
  have hLW : W.length = base + 3 * n := hL
  have hd_eq : ((canonWord o p n).length : ℝ) = d := by rw [hL]; dsimp [base, d]; cases o <;> push_cast <;> ring
  have hL_pos : 1 ≤ L := by
    change 1 ≤ (canonWord o p n).length; rw [hL]; dsimp [base]
    cases o <;> rcases hcond with hp | ⟨ho, hn⟩ <;> simp at * <;> omega
  have hd_pos : (0 : ℝ) < d := by
    have : (0 : ℝ) < ((canonWord o p n).length : ℝ) := by exact_mod_cast hL_pos
    linarith
  have hpref_len : (if o then (List.range p).flatMap handleBlock
      else (List.range p).flatMap crosscapBlock).length = base := by
    cases o
    · simpa [base] using flatMap_range_length 2 crosscapBlock (fun _ => rfl) p
    · simpa [base] using flatMap_range_length 4 handleBlock (fun _ => rfl) p
  have hcuff_len : ((List.range n).flatMap fun j => cuffBlock (2 * p + j) 0).length = 3 * n :=
    flatMap_range_length 3 (fun j => cuffBlock (2 * p + j) 0) (fun _ => rfl) n
  have hW_get : ∀ (k : ℕ) (hk : k < L), W[k]'hk =
      ((if o then (List.range p).flatMap handleBlock else (List.range p).flatMap crosscapBlock) ++
        (List.range n).flatMap fun j => cuffBlock (2 * p + j) 0)[k]'(by
          rw [List.length_append, hpref_len, hcuff_len]; omega) := fun _ _ => rfl
  have hget_cuff : ∀ (c : ℕ) (hc : c < n),
      W[base + 3 * c]'(by omega) = .pair (2 * p + c) true ∧
      W[base + 3 * c + 2]'(by omega) = .pair (2 * p + c) false := by
    intro c hc; constructor
    · rw [hW_get, List.getElem_append_right (by omega)]
      have hsub : base + 3 * c - (if o then (List.range p).flatMap handleBlock
          else (List.range p).flatMap crosscapBlock).length = 3 * c := by omega
      rw [list_getElem_congr _ hsub _ (by rw [hcuff_len]; omega),
        flatMap_range_getElem 3 (fun j => cuffBlock (2 * p + j) 0) (fun _ => rfl) (by omega)]
      have hdiv : 3 * c / 3 = c := by omega
      have hmod : 3 * c % 3 = 0 := by omega
      simp [cuffBlock, hdiv, hmod]
    · rw [hW_get, List.getElem_append_right (by omega)]
      have hsub : base + 3 * c + 2 - (if o then (List.range p).flatMap handleBlock
          else (List.range p).flatMap crosscapBlock).length = 3 * c + 2 := by omega
      rw [list_getElem_congr _ hsub _ (by rw [hcuff_len]; omega),
        flatMap_range_getElem 3 (fun j => cuffBlock (2 * p + j) 0) (fun _ => rfl) (by omega)]
      have hdiv : (3 * c + 2) / 3 = c := by omega
      have hmod : (3 * c + 2) % 3 = 2 := by omega
      simp [cuffBlock, hdiv, hmod]
  have hcuff_bdy : ∀ (c : ℕ) (hc : c < n) (x : ℝ),
      bdyPt (edgeParam L (base + 3 * c) true x) = bdyPt (-(3 * ((n - 1 - c : ℕ) : ℝ) + 3 - x) / d) ∧
      bdyPt (edgeParam L (base + 3 * c + 2) false x) = bdyPt (-(3 * ((n - 1 - c : ℕ) : ℝ) + x) / d) := by
    intro c hc x
    have hsub : ((n - 1 - c : ℕ) : ℝ) = (n : ℝ) - 1 - (c : ℝ) := by
      have : (n - 1 - c) + 1 + c = n := by omega
      have hR : ((n - 1 - c : ℕ) : ℝ) + 1 + (c : ℝ) = (n : ℝ) := by exact_mod_cast this
      linarith
    have hbase : (base : ℝ) = d - 3 * (n : ℝ) := by dsimp [base, d]; cases o <;> push_cast <;> ring
    constructor
    · rw [← bdyPt_add_one (-(3 * ((n - 1 - c : ℕ) : ℝ) + 3 - x) / d)]
      congr 1; dsimp [edgeParam, L, W]; rw [hd_eq]; push_cast
      field_simp [hd_pos.ne']; rw [hsub, hbase]; ring
    · rw [← bdyPt_add_one (-(3 * ((n - 1 - c : ℕ) : ℝ) + x) / d)]
      congr 1; dsimp [edgeParam, L, W]; rw [hd_eq]; push_cast
      field_simp [hd_pos.ne']; rw [hsub, hbase]; ring
  have hcuff_slot : ∀ (k : Fin L) (l : ℕ) (dir : Bool), base ≤ k.1 → W[k] = .pair l dir →
      2 * p ≤ l ∧ l - 2 * p < n ∧
      ((k.1 = base + 3 * (l - 2 * p) ∧ dir = true) ∨ (k.1 = base + 3 * (l - 2 * p) + 2 ∧ dir = false)) := by
    intro k l dir hge hk
    have hk' : ((List.range n).flatMap fun j => cuffBlock (2 * p + j) 0)[k.1 - base]'(by omega) = .pair l dir := by
      have h0 : W[k.1]'k.2 = .pair l dir := hk
      rw [hW_get, List.getElem_append_right (by omega)] at h0
      exact (list_getElem_congr _ (by omega) _ _).trans h0
    rw [flatMap_range_getElem 3 (fun j => cuffBlock (2 * p + j) 0) (fun _ => rfl) (by omega)] at hk'
    set r := k.1 - base
    have hr3 : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    have hq_lt : r / 3 < n := by omega
    rcases hr3 with h0 | h1 | h2
    · simp only [h0, cuffBlock, List.getElem_cons_zero] at hk'
      injection hk' with hl hd; subst hl hd
      exact ⟨by omega, by omega, Or.inl ⟨by omega, rfl⟩⟩
    · simp only [h1, cuffBlock, List.getElem_cons_succ, List.getElem_cons_zero] at hk'
      cases hk'
    · simp only [h2, cuffBlock, List.getElem_cons_succ, List.getElem_cons_zero] at hk'
      injection hk' with hl hd; subst hl hd
      exact ⟨by omega, by omega, Or.inr ⟨by omega, rfl⟩⟩
  refine quotHomeoOfEqvGen ?_ ?_
  · -- Forward: WordRel W u v → EqvGen (CanonR o p n) u v
    rintro u v ⟨i, j, l, d₁, d₂, x, hij, hi, hj, hx, rfl, rfl⟩
    by_cases hci : base ≤ i.1
    · obtain ⟨hl_ge, hl_lt, hi_cases⟩ := hcuff_slot i l d₁ hci hi
      have hcj : base ≤ j.1 := by
        by_contra hlt
        have hj0 : W[j.1]'j.2 = .pair l d₂ := hj
        rw [hW_get, List.getElem_append_left (by omega)] at hj0
        cases o with
        | true =>
          simp only [↓reduceIte] at hj0
          rw [flatMap_range_getElem 4 handleBlock (fun _ => rfl) (by omega)] at hj0
          have h4 : j.1 % 4 = 0 ∨ j.1 % 4 = 1 ∨ j.1 % 4 = 2 ∨ j.1 % 4 = 3 := by omega
          rcases h4 with h | h | h | h <;> simp only [h, handleBlock, List.getElem_cons_zero, List.getElem_cons_succ] at hj0 <;>
            (injection hj0 with hl _; dsimp [base] at hlt; omega)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hj0
          rw [flatMap_range_getElem 2 crosscapBlock (fun _ => rfl) (by omega)] at hj0
          have h2 : j.1 % 2 = 0 ∨ j.1 % 2 = 1 := by omega
          rcases h2 with h | h <;> simp only [h, crosscapBlock, List.getElem_cons_zero, List.getElem_cons_succ] at hj0 <;>
            (injection hj0 with hl _; dsimp [base] at hlt; omega)
      obtain ⟨_, _, hj_cases⟩ := hcuff_slot j l d₂ hcj hj
      let c := l - 2 * p
      have hc_lt : c < n := hl_lt
      let idx : Fin n := ⟨n - 1 - c, by omega⟩
      obtain ⟨hba, hbb⟩ := hcuff_bdy c hc_lt x
      rcases hi_cases with ⟨hi1, rfl⟩ | ⟨hi2, rfl⟩ <;> rcases hj_cases with ⟨hj1, rfl⟩ | ⟨hj2, rfl⟩
      · exact (hij (Fin.ext (hi1.trans hj1.symm))).elim
      · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨idx, ⟨x, hx⟩, ?_, ?_⟩))
        · rw [hj2]; exact hbb
        · rw [hi1]; exact hba
      · refine Relation.EqvGen.rel _ _ (Or.inr ⟨idx, ⟨x, hx⟩, ?_, ?_⟩)
        · rw [hi2]; exact hbb
        · rw [hj1]; exact hba
      · exact (hij (Fin.ext (hi2.trans hj2.symm))).elim
    · have hi_lt : i.1 < base := by omega
      cases o with
      | true =>
        have hhd_slot : ∀ (k : Fin L) (dir : Bool), k.1 < base → W[k] = .pair l dir →
            l < 2 * p ∧
            ((l % 2 = 0 ∧ ((k.1 = 4 * (l / 2) ∧ dir = true) ∨ (k.1 = 4 * (l / 2) + 2 ∧ dir = false))) ∨
             (l % 2 = 1 ∧ ((k.1 = 4 * (l / 2) + 1 ∧ dir = true) ∨ (k.1 = 4 * (l / 2) + 3 ∧ dir = false)))) := by
          intro k dir hk_lt hk
          have hk' : W[k.1]'k.2 = .pair l dir := hk
          rw [hW_get, List.getElem_append_left (by omega)] at hk'
          simp only [↓reduceIte] at hk'
          rw [flatMap_range_getElem 4 handleBlock (fun _ => rfl) (by omega)] at hk'
          have h4 : k.1 % 4 = 0 ∨ k.1 % 4 = 1 ∨ k.1 % 4 = 2 ∨ k.1 % 4 = 3 := by omega
          dsimp [base] at hk_lt
          rcases h4 with h | h | h | h <;>
            simp only [h, handleBlock, List.getElem_cons_zero, List.getElem_cons_succ] at hk' <;>
            (injection hk' with hl hd; subst hl hd)
          · exact ⟨by omega, Or.inl ⟨by omega, Or.inl ⟨by omega, rfl⟩⟩⟩
          · exact ⟨by omega, Or.inr ⟨by omega, Or.inl ⟨by omega, rfl⟩⟩⟩
          · exact ⟨by omega, Or.inl ⟨by omega, Or.inr ⟨by omega, rfl⟩⟩⟩
          · exact ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, rfl⟩⟩⟩
        obtain ⟨hl_lt, hi_hd⟩ := hhd_slot i d₁ hi_lt hi
        have hj_lt : j.1 < base := by
          by_contra hge; obtain ⟨hl_ge, _, _⟩ := hcuff_slot j l d₂ (by omega) hj; omega
        obtain ⟨_, hj_hd⟩ := hhd_slot j d₂ hj_lt hj
        let q : Fin p := ⟨l / 2, by omega⟩
        rcases hi_hd with ⟨heven, hi_c⟩ | ⟨hodd, hi_c⟩ <;> rcases hj_hd with ⟨heven', hj_c⟩ | ⟨hodd', hj_c⟩
        · rcases hi_c with ⟨hi1, rfl⟩ | ⟨hi2, rfl⟩ <;> rcases hj_c with ⟨hj1, rfl⟩ | ⟨hj2, rfl⟩
          · exact (hij (Fin.ext (hi1.trans hj1.symm))).elim
          · refine Relation.EqvGen.rel _ _ (Or.inl ⟨q, ⟨x, hx⟩, Or.inl ⟨?_, ?_⟩⟩)
            · congr 1; rw [hi1]; simp [edgeParam, q, hd_eq, d]
            · congr 1; rw [hj2]; simp [edgeParam, q, hd_eq, d]; ring
          · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl ⟨q, ⟨x, hx⟩, Or.inl ⟨?_, ?_⟩⟩))
            · congr 1; rw [hj1]; simp [edgeParam, q, hd_eq, d]
            · congr 1; rw [hi2]; simp [edgeParam, q, hd_eq, d]; ring
          · exact (hij (Fin.ext (hi2.trans hj2.symm))).elim
        · omega
        · omega
        · rcases hi_c with ⟨hi1, rfl⟩ | ⟨hi2, rfl⟩ <;> rcases hj_c with ⟨hj1, rfl⟩ | ⟨hj2, rfl⟩
          · exact (hij (Fin.ext (hi1.trans hj1.symm))).elim
          · refine Relation.EqvGen.rel _ _ (Or.inl ⟨q, ⟨x, hx⟩, Or.inr ⟨?_, ?_⟩⟩)
            · congr 1; rw [hi1]; simp [edgeParam, q, hd_eq, d]
            · congr 1; rw [hj2]; simp [edgeParam, q, hd_eq, d]; ring
          · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl ⟨q, ⟨x, hx⟩, Or.inr ⟨?_, ?_⟩⟩))
            · congr 1; rw [hj1]; simp [edgeParam, q, hd_eq, d]
            · congr 1; rw [hi2]; simp [edgeParam, q, hd_eq, d]; ring
          · exact (hij (Fin.ext (hi2.trans hj2.symm))).elim
      | false =>
        have hcc_slot : ∀ (k : Fin L) (dir : Bool), k.1 < base → W[k] = .pair l dir →
            l < p ∧ (k.1 = 2 * l ∨ k.1 = 2 * l + 1) ∧ dir = true := by
          intro k dir hk_lt hk
          have hk' : W[k.1]'k.2 = .pair l dir := hk
          rw [hW_get, List.getElem_append_left (by omega)] at hk'
          simp only [Bool.false_eq_true, ↓reduceIte] at hk'
          rw [flatMap_range_getElem 2 crosscapBlock (fun _ => rfl) (by omega)] at hk'
          have h2 : k.1 % 2 = 0 ∨ k.1 % 2 = 1 := by omega
          dsimp [base] at hk_lt
          rcases h2 with h | h <;>
            simp only [h, crosscapBlock, List.getElem_cons_zero, List.getElem_cons_succ] at hk' <;>
            (injection hk' with hl hd; subst hl hd)
          · exact ⟨by omega, Or.inl (by omega), rfl⟩
          · exact ⟨by omega, Or.inr (by omega), rfl⟩
        obtain ⟨hl_lt, hi_c, rfl⟩ := hcc_slot i d₁ hi_lt hi
        have hj_lt : j.1 < base := by
          by_contra hge; obtain ⟨hl_ge, _, _⟩ := hcuff_slot j l d₂ (by omega) hj; omega
        obtain ⟨_, hj_c, rfl⟩ := hcc_slot j d₂ hj_lt hj
        let q : Fin p := ⟨l, hl_lt⟩
        rcases hi_c with hi1 | hi2 <;> rcases hj_c with hj1 | hj2
        · exact (hij (Fin.ext (hi1.trans hj1.symm))).elim
        · refine Relation.EqvGen.rel _ _ (Or.inl ⟨q, ⟨x, hx⟩, ?_, ?_⟩)
          · congr 1; rw [hi1]; simp [edgeParam, q, hd_eq, d]
          · congr 1; rw [hj2]; simp [edgeParam, q, hd_eq, d]
        · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl ⟨q, ⟨x, hx⟩, ?_, ?_⟩))
          · congr 1; rw [hj1]; simp [edgeParam, q, hd_eq, d]
          · congr 1; rw [hi2]; simp [edgeParam, q, hd_eq, d]
        · exact (hij (Fin.ext (hi2.trans hj2.symm))).elim
  · -- Backward: CanonR o p n u v → EqvGen (WordRel W) u v
    rintro u v (⟨i, ⟨x, hx⟩, hbody⟩ | ⟨i, ⟨x, hx⟩, hu, hv⟩)
    · cases o with
      | true =>
        simp only [↓reduceIte] at hbody
        simp only [base, ↓reduceIte] at hL hL' hLW hpref_len
        have hget_hd : ∀ (r : ℕ) (hr : r < 4),
            W[4 * i.1 + r]'(by omega) = (handleBlock i.1)[r]'(by simp [handleBlock]; omega) := by
          intro r hr
          rw [hW_get, List.getElem_append_left (by omega)]
          simp only [↓reduceIte]
          rw [flatMap_range_getElem 4 handleBlock (fun _ => rfl) (by omega)]
          have hdiv : (4 * i.1 + r) / 4 = i.1 := by omega
          have hmod : (4 * i.1 + r) % 4 = r := by omega
          have hfn : ∀ {a b : ℕ} (_ : a = b) (s : ℕ) (h1 : s < (handleBlock a).length) (h2 : s < (handleBlock b).length),
              (handleBlock a)[s]'h1 = (handleBlock b)[s]'h2 := by rintro a _ rfl _ _ _; rfl
          have hr' : r < (handleBlock ((4 * i.1 + r) / 4)).length := by simp [handleBlock]; omega
          exact (list_getElem_congr _ hmod _ hr').trans (hfn hdiv r hr' _)
        rcases hbody with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · refine Relation.EqvGen.rel _ _ ⟨⟨4 * i.1, by change 4 * i.1 < L; omega⟩,
            ⟨4 * i.1 + 2, by change 4 * i.1 + 2 < L; omega⟩, 2 * i.1, true, false, x,
            by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega,
            by simpa [handleBlock] using hget_hd 0 (by omega),
            by simpa [handleBlock] using hget_hd 2 (by omega), hx, ?_, ?_⟩
          · rw [hu]; congr 1; simp [edgeParam, hd_eq, d]
          · rw [hv]; congr 1; simp [edgeParam, hd_eq, d]; ring
        · refine Relation.EqvGen.rel _ _ ⟨⟨4 * i.1 + 1, by change 4 * i.1 + 1 < L; omega⟩,
            ⟨4 * i.1 + 3, by change 4 * i.1 + 3 < L; omega⟩, 2 * i.1 + 1, true, false, x,
            by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega,
            by simpa [handleBlock] using hget_hd 1 (by omega),
            by simpa [handleBlock] using hget_hd 3 (by omega), hx, ?_, ?_⟩
          · rw [hu]; congr 1; simp [edgeParam, hd_eq, d]
          · rw [hv]; congr 1; simp [edgeParam, hd_eq, d]; ring
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbody
        simp only [base, Bool.false_eq_true, ↓reduceIte] at hL hL' hLW hpref_len
        obtain ⟨hu, hv⟩ := hbody
        have hget_cc : ∀ (r : ℕ) (hr : r < 2),
            W[2 * i.1 + r]'(by omega) = (crosscapBlock i.1)[r]'(by simp [crosscapBlock]; omega) := by
          intro r hr
          rw [hW_get, List.getElem_append_left (by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [flatMap_range_getElem 2 crosscapBlock (fun _ => rfl) (by omega)]
          have hdiv : (2 * i.1 + r) / 2 = i.1 := by omega
          have hmod : (2 * i.1 + r) % 2 = r := by omega
          have hfn : ∀ {a b : ℕ} (_ : a = b) (s : ℕ) (h1 : s < (crosscapBlock a).length) (h2 : s < (crosscapBlock b).length),
              (crosscapBlock a)[s]'h1 = (crosscapBlock b)[s]'h2 := by rintro a _ rfl _ _ _; rfl
          have hr' : r < (crosscapBlock ((2 * i.1 + r) / 2)).length := by simp [crosscapBlock]; omega
          exact (list_getElem_congr _ hmod _ hr').trans (hfn hdiv r hr' _)
        refine Relation.EqvGen.rel _ _ ⟨⟨2 * i.1, by change 2 * i.1 < L; omega⟩,
          ⟨2 * i.1 + 1, by change 2 * i.1 + 1 < L; omega⟩, i.1, true, true, x,
          by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega,
          by simpa [crosscapBlock] using hget_cc 0 (by omega),
          by simpa [crosscapBlock] using hget_cc 1 (by omega), hx, ?_, ?_⟩
        · rw [hu]; congr 1; simp [edgeParam, hd_eq, d]
        · rw [hv]; congr 1; simp [edgeParam, hd_eq, d]
    · let c := n - 1 - i.1
      have hc : c < n := by omega
      have hic : n - 1 - c = i.1 := by omega
      obtain ⟨hg1, hg2⟩ := hget_cuff c hc
      obtain ⟨hba, hbb⟩ := hcuff_bdy c hc x
      rw [hic] at hba hbb
      refine Relation.EqvGen.rel _ _ ⟨⟨base + 3 * c + 2, by omega⟩, ⟨base + 3 * c, by omega⟩,
        2 * p + c, false, true, x, by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega,
        hg2, hg1, hx, hu.trans hbb.symm, hv.trans hba.symm⟩

end CanonicalMatch

private def peToSum : PolyEdge → ℕ × Bool ⊕ ℕ
  | .pair l d => .inl (l, d)
  | .free k => .inr k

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

private lemma map_peToSum_canonWord (o : Bool) (p n : ℕ) :
    (canonWord o p n).map peToSum =
      (if o then (List.range p).flatMap fun k =>
          [.inl (2 * k, true), .inl (2 * k + 1, true), .inl (2 * k, false), .inl (2 * k + 1, false)]
        else (List.range p).flatMap fun k => [.inl (k, true), .inl (k, true)]) ++
      (List.range n).flatMap fun j => [.inl (2 * p + j, true), .inr 0, .inl (2 * p + j, false)] := by
  cases o <;> simp [canonWord, handleBlock, crosscapBlock, cuffBlock, List.map_flatMap, peToSum]

private lemma h4_main : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R2.H4 := by
  refine ⟨?_, ?_⟩
  · exact ⟨(polySpace_homeo_sum [.pair 0 true, .pair 0 false]).symm.trans (twoGon_sphere_homeo 0 true)⟩
  · intro o p n hcond
    have he := (polySpace_homeo_sum (canonWord o p n)).symm.trans (canonWord_homeo_quotR o p n hcond)
    rw [map_peToSum_canonWord] at he
    exact ⟨he⟩

end CanonicalModels

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R2.H4 := CanonicalModels.h4_main
