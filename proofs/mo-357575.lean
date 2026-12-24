import OMAStatements.S_mo_357575
import Mathlib

/-!
# Proof of MO 357575: Canonical commutation relations and projective unitary representations

We prove all three parts of `OMA.S_mo_357575.main`:
1. A discontinuous projective unitary representation of `ℝ × ℝ` on `ℓ²(ℝ × ℝ)` built from a
   discontinuous `ℚ`-linear functional `η : ℝ →ₗ[ℚ] ℝ` sending `1 ↦ 0` and `√2 ↦ 1`.
2. For any real vector space `V`, nontrivial complex Hilbert space `H`, and ray-wise
   SOT-continuous `φ : Multiplicative V →* PU(H)`, extraction of the unique alternating
   `ℝ`-bilinear form `ω` from the continuous 1-parameter commutator characters, Bargmann's
   1-parameter SOT-continuous unitary lifting theorem along each ray, and assembly of a regular
   Weyl CCR lift `W` via ordered products over a Hamel basis.
3. For finite-dimensional `V`, global SOT continuity of the Weyl CCR lift over a finite basis.
-/

namespace OMA.Proof_mo_357575

noncomputable section

open OMA.S_mo_357575
open scoped ComplexInnerProductSpace

section Helpers

lemma circle_conj_mul (z : Circle) : starRingEnd ℂ (z : ℂ) * (z : ℂ) = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  simp

lemma circle_coe_ne_zero (z : Circle) : (z : ℂ) ≠ 0 := by
  intro hz
  have := Circle.norm_coe z
  rw [hz, norm_zero] at this
  norm_num at this

/-- Circle exponential `r ↦ exp(i r)`. -/
def circleExp (r : ℝ) : Circle := Circle.exp r

lemma circleExp_coe (r : ℝ) :
    ((circleExp r : Circle) : ℂ) = Complex.exp (Complex.I * (r : ℂ)) := by
  simp [circleExp, Circle.coe_exp, mul_comm]

lemma circleExp_add (r s : ℝ) : circleExp (r + s) = circleExp r * circleExp s := by
  ext; simp [circleExp_coe, mul_add, Complex.exp_add]

lemma circleExp_zero : circleExp 0 = 1 := by
  ext; simp [circleExp_coe]

lemma norm_exp_I_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

lemma exp_I_mul_eq_one_iff_int (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) = 1 ↔ ∃ n : ℤ, r = (n : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at h1
    linarith
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast; ring

lemma eq_zero_of_exp_I_mul_eq_one {c : ℝ}
    (h : ∀ t : ℝ, Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) = 1) : c = 0 := by
  by_contra hc
  set t : ℝ := 1 / (|c| + 1)
  obtain ⟨n, hreal⟩ := (exp_I_mul_eq_one_iff_int (c * t)).mp (h t)
  have hpos : 0 < |c| + 1 := by positivity
  have habs_lt : |c * t| < 1 := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hpos), mul_one_div, div_lt_one hpos]
    linarith
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Int.cast_zero, zero_mul] at hreal
    exact hc ((mul_eq_zero.mp hreal).resolve_right (ne_of_gt (one_div_pos.mpr hpos)))
  · have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    have hge : 2 * Real.pi ≤ |c * t| := by
      rw [hreal, abs_mul, abs_of_pos h2pi]; nlinarith
    linarith [Real.pi_gt_three]

lemma eq_of_hasDerivAt_zero_Icc {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f 0 x) : f b = f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => hf x ⟨hx.1.le, hx.2.le⟩)
    have h0 : (f b - f a) / (b - a) = 0 := hslope.symm
    rw [div_eq_zero_iff] at h0
    linarith [h0.resolve_right (sub_ne_zero.mpr hlt.ne')]

/-- Classification of continuous 1-parameter unitary characters of `ℝ`. -/
lemma continuous_char_real {γ : ℝ → ℂ} (hcont : Continuous γ)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t) (hnorm : ∀ t, ‖γ t‖ = 1) :
    ∃! c : ℝ, ∀ t, γ t = Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) := by
  have h0 : γ 0 = 1 := by
    have h := hadd 0 0; rw [add_zero] at h
    exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hnorm 0]; norm_num)) (by simpa using h.symm)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (by
    have h := Metric.continuousAt_iff'.mp (hcont.continuousAt (x := (0 : ℝ))) (1 / 2) (by norm_num)
    simpa only [h0] using h)
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  set I₀ : ℂ := ∫ s in (0 : ℝ)..δ, γ s
  have hI₀_ne : I₀ ≠ 0 := by
    have hre : ∀ s ∈ Set.Icc (0 : ℝ) δ, (1 / 2 : ℝ) ≤ (γ s).re := by
      intro s hs
      have hds : dist s 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        have : s ≤ ε / 2 := hs.2; linarith
      have hd : ‖γ s - 1‖ < 1 / 2 := by simpa [dist_eq_norm] using hball hds
      have hle := Complex.abs_re_le_norm (γ s - 1)
      simp only [Complex.sub_re, Complex.one_re, abs_le] at hle; linarith
    have hint_re : δ / 2 ≤ ∫ s in (0 : ℝ)..δ, (γ s).re := by
      have hmono := intervalIntegral.integral_mono_on hδ.le
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        ((Complex.continuous_re.comp hcont).intervalIntegrable 0 δ) hre
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        Function.comp_apply] at hmono
      linarith
    have hI₀_re : I₀.re = ∫ s in (0 : ℝ)..δ, (γ s).re :=
      (Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 δ)).symm
    intro hzero; rw [hzero, Complex.zero_re] at hI₀_re; linarith
  have hshift : ∀ t : ℝ, γ t * I₀ = ∫ u in t..(t + δ), γ u := fun t => by
    calc γ t * I₀ = ∫ s in (0 : ℝ)..δ, γ t * γ s :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ = ∫ s in (0 : ℝ)..δ, γ (s + t) := by congr 1; ext s; rw [add_comm, hadd]
      _ = ∫ u in (0 + t)..(δ + t), γ u := intervalIntegral.integral_comp_add_right γ t
      _ = ∫ u in t..(t + δ), γ u := by ring_nf
  set a : ℂ := (γ δ - 1) / I₀
  have hderiv_γ : ∀ t : ℝ, HasDerivAt γ (a * γ t) t := by
    intro t
    have hadd_d : HasDerivAt (fun x : ℝ => x + δ) 1 t := (hasDerivAt_id t).add_const δ
    have hF1 : HasDerivAt (fun x => ∫ u in (0 : ℝ)..(x + δ), γ u) (γ (t + δ)) t := by
      have hi : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, γ s) (γ (t + δ)) (t + δ) :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont.intervalIntegrable 0 (t + δ))
          (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
      change HasDerivAt ((fun u => ∫ s in (0 : ℝ)..u, γ s) ∘ fun x => x + δ) (γ (t + δ)) t
      exact (hi.scomp t hadd_d).congr_deriv (by simp)
    have hF2 : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, γ u) (γ t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have hsub : HasDerivAt (fun x => ∫ u in x..(x + δ), γ u) (γ (t + δ) - γ t) t := by
      have heq : (fun x => ∫ u in x..(x + δ), γ u) =
          fun x => (∫ u in (0 : ℝ)..(x + δ), γ u) - (∫ u in (0 : ℝ)..x, γ u) := by
        ext x
        exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x (x + δ)))
      rw [heq]; exact hF1.sub hF2
    have hmul : HasDerivAt (fun x => γ x * I₀) (γ (t + δ) - γ t) t := by
      have heq : (fun x => γ x * I₀) = fun x => ∫ u in x..(x + δ), γ u := funext hshift
      rw [heq]; exact hsub
    have hdiv := hmul.div_const I₀
    have hfun : (fun x => γ x * I₀ / I₀) = γ := funext fun x => mul_div_cancel_right₀ _ hI₀_ne
    have hval : (γ (t + δ) - γ t) / I₀ = a * γ t := by
      rw [hadd t δ]; simp only [a]; field_simp [hI₀_ne]
    rw [hfun] at hdiv; exact hdiv.congr_deriv hval
  let g : ℝ → ℂ := fun t => Complex.exp ((-a) * (t : ℂ)) * γ t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t => by
    have hlin : HasDerivAt (fun x : ℝ => (-a) * (x : ℂ)) (-a) t :=
      (Complex.ofRealCLM.hasDerivAt.const_mul (-a)).congr_deriv (mul_one _)
    exact (hlin.cexp.mul (hderiv_γ t)).congr_deriv (by ring)
  have hγ_exp : ∀ t : ℝ, γ t = Complex.exp (a * (t : ℂ)) := fun t => by
    have h := is_const_of_deriv_eq_zero (fun x => (hg_deriv x).differentiableAt)
      (fun x => (hg_deriv x).deriv) t 0
    simp only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h0, mul_one] at h
    calc γ t = Complex.exp (a * (t : ℂ)) * (Complex.exp ((-a) * (t : ℂ)) * γ t) := by
          rw [← mul_assoc, ← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul,
            Complex.exp_zero, one_mul]
      _ = Complex.exp (a * (t : ℂ)) := by rw [h, mul_one]
  have hare : a.re = 0 := by
    have h1 := hnorm 1
    rw [hγ_exp 1, Complex.ofReal_one, mul_one, Complex.norm_exp] at h1
    exact Real.exp_injective (h1.trans Real.exp_zero.symm)
  have hγ_im : ∀ t : ℝ, γ t = Complex.exp (Complex.I * ((a.im * t : ℝ) : ℂ)) := fun t => by
    rw [hγ_exp t]; congr 1; apply Complex.ext <;> simp [hare]
  refine ⟨a.im, hγ_im, fun c' hc' => sub_eq_zero.mp (eq_zero_of_exp_I_mul_eq_one fun t => ?_)⟩
  have heq : Complex.exp (Complex.I * ((c' * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((a.im * t : ℝ) : ℂ)) := (hc' t).symm.trans (hγ_im t)
  rw [show Complex.I * (((c' - a.im) * t : ℝ) : ℂ) =
      Complex.I * ((c' * t : ℝ) : ℂ) - Complex.I * ((a.im * t : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma unitary_norm_map (u : unitary (H →L[ℂ] H)) (ξ : H) :
    ‖(u : H →L[ℂ] H) ξ‖ = ‖ξ‖ := by
  have hinner : inner ℂ ((u : H →L[ℂ] H) ξ) ((u : H →L[ℂ] H) ξ) = inner ℂ ξ ξ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change inner ℂ ξ ((star (u : H →L[ℂ] H) * (u : H →L[ℂ] H)) ξ) = inner ℂ ξ ξ
    rw [u.2.1]; rfl
  have h1 := congrArg RCLike.re hinner
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h1
  nlinarith [norm_nonneg ((u : H →L[ℂ] H) ξ), norm_nonneg ξ]

lemma centralCircleHom_mul_coe (z : Circle) (u : unitary (H →L[ℂ] H)) :
    ((centralCircleHom H z * u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
      (z : ℂ) • (u : H →L[ℂ] H) := by ext ξ; rfl

lemma puProj_centralCircle (z : Circle) : puProj H (centralCircleHom H z) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩

lemma centralCircleHom_comm (z : Circle) (u : unitary (H →L[ℂ] H)) :
    centralCircleHom H z * u = u * centralCircleHom H z := by
  ext ξ
  change (z : ℂ) • (u : H →L[ℂ] H) ξ = (u : H →L[ℂ] H) ((z : ℂ) • ξ)
  rw [map_smul]

lemma centralCircle_mul_assoc_l (z w : Circle) (u : unitary (H →L[ℂ] H)) :
    centralCircleHom H z * (centralCircleHom H w * u) = centralCircleHom H (z * w) * u := by
  rw [← mul_assoc, ← map_mul]

lemma unitary_mul_centralCircle_l (u : unitary (H →L[ℂ] H)) (z : Circle) (v : unitary (H →L[ℂ] H)) :
    u * (centralCircleHom H z * v) = centralCircleHom H z * (u * v) := by
  rw [← mul_assoc, ← centralCircleHom_comm, mul_assoc]

lemma centralCircle_mul_swap (z w : Circle) (u v : unitary (H →L[ℂ] H)) :
    (centralCircleHom H z * u) * (centralCircleHom H w * v) =
      centralCircleHom H (z * w) * (u * v) := by
  rw [mul_assoc, unitary_mul_centralCircle_l, centralCircle_mul_assoc_l]

lemma puProj_surjective : Function.Surjective (puProj H) :=
  QuotientGroup.mk'_surjective (centralCircle H)

lemma puProj_eq_iff (u v : unitary (H →L[ℂ] H)) :
    puProj H u = puProj H v ↔ ∃ z : Circle, u = centralCircleHom H z * v := by
  constructor
  · intro h
    have hmem : u * v⁻¹ ∈ centralCircle H := by
      rw [← QuotientGroup.eq_one_iff]
      change puProj H (u * v⁻¹) = 1
      rw [map_mul, map_inv, h, mul_inv_cancel]
    rcases hmem with ⟨z, hz⟩
    exact ⟨z, by rw [hz, mul_assoc, inv_mul_cancel, mul_one]⟩
  · rintro ⟨z, rfl⟩
    rw [map_mul, puProj_centralCircle, one_mul]

lemma smul_unitary_inj [Nontrivial H] (u : unitary (H →L[ℂ] H)) {a b : ℂ}
    (h : a • (u : H →L[ℂ] H) = b • (u : H →L[ℂ] H)) : a = b := by
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  have huξ : (u : H →L[ℂ] H) ξ ≠ 0 := by
    intro h0; have := unitary_norm_map u ξ; rw [h0, norm_zero] at this
    exact hξ (norm_eq_zero.mp this.symm)
  exact smul_left_injective ℂ huξ (congrArg (fun T : H →L[ℂ] H => T ξ) h)

omit [CompleteSpace H] in
lemma exists_unit_vec [Nontrivial H] : ∃ ξ₀ : H, ‖ξ₀‖ = 1 := by
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  refine ⟨((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg ξ)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]

/-- Type synonym for `unitary (H →L[ℂ] H)` carrying the strong operator topology. -/
def USOT (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  unitary (H →L[ℂ] H)

instance instTopUSOT (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    TopologicalSpace (USOT H) := unitarySOT H

lemma continuous_usot_eval (ξ : H) :
    Continuous (fun u : USOT H => ((u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ) := by
  rw [continuous_def]
  intro s hs
  exact ⟨(fun f : H → H => f ξ) ⁻¹' s, hs.preimage (continuous_apply ξ), rfl⟩

/-- A phase-invariant SOT-continuous function on `U(H)` descends continuously to `(PU H, puSOT H)`. -/
lemma continuous_pu_desc {X : Type*} [TopologicalSpace X]
    (F : unitary (H →L[ℂ] H) → X)
    (hinv : ∀ (z : Circle) (u : unitary (H →L[ℂ] H)), F (centralCircleHom H z * u) = F u)
    (hcont : Continuous (fun u : USOT H => F u)) :
    letI := puSOT H
    ∃ G : PU H → X, Continuous G ∧ ∀ u, G (puProj H u) = F u := by
  let _ : TopologicalSpace (PU H) := puSOT H
  refine ⟨Quotient.lift F ?_, continuous_def.mpr fun s hs => hcont.isOpen_preimage s hs,
    fun _ => rfl⟩
  intro u v huv
  rcases (puProj_eq_iff u v).mp (Quotient.sound huv) with ⟨z, rfl⟩
  exact hinv z v

lemma continuousOn_unitary_apply {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {A : α → unitary (H →L[ℂ] H)} {v : α → H}
    (hA : ∀ ξ : H, ContinuousOn (fun a => (A a : H →L[ℂ] H) ξ) s)
    (hv : ContinuousOn v s) :
    ContinuousOn (fun a => (A a : H →L[ℂ] H) (v a)) s := by
  intro a₀ ha₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases Metric.continuousWithinAt_iff.mp (hv a₀ ha₀) (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, H1⟩
  rcases Metric.continuousWithinAt_iff.mp (hA (v a₀) a₀ ha₀) (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, H2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha hda => ?_⟩
  rw [dist_eq_norm]
  calc ‖(A a : H →L[ℂ] H) (v a) - (A a₀ : H →L[ℂ] H) (v a₀)‖
      = ‖(A a : H →L[ℂ] H) (v a - v a₀) +
          ((A a : H →L[ℂ] H) (v a₀) - (A a₀ : H →L[ℂ] H) (v a₀))‖ := by rw [map_sub]; abel_nf
    _ ≤ ‖(A a : H →L[ℂ] H) (v a - v a₀)‖ +
          ‖(A a : H →L[ℂ] H) (v a₀) - (A a₀ : H →L[ℂ] H) (v a₀)‖ := norm_add_le _ _
    _ = ‖v a - v a₀‖ + ‖(A a : H →L[ℂ] H) (v a₀) - (A a₀ : H →L[ℂ] H) (v a₀)‖ := by
        rw [unitary_norm_map]
    _ < ε / 2 + ε / 2 := add_lt_add
        (by simpa [dist_eq_norm] using H1 ha (lt_of_lt_of_le hda (min_le_left _ _)))
        (by simpa [dist_eq_norm] using H2 ha (lt_of_lt_of_le hda (min_le_right _ _)))
    _ = ε := add_halves ε

lemma continuous_unitary_apply_gen {α : Type*} [TopologicalSpace α]
    {A : α → unitary (H →L[ℂ] H)} {v : α → H}
    (hA : ∀ ξ : H, Continuous (fun a => (A a : H →L[ℂ] H) ξ))
    (hv : Continuous v) :
    Continuous (fun a => (A a : H →L[ℂ] H) (v a)) := by
  rw [continuous_iff_continuousAt]; intro a₀; rw [Metric.continuousAt_iff']; intro ε hε
  filter_upwards
    [Metric.continuousAt_iff'.mp (hv.continuousAt (x := a₀)) (ε / 2) (half_pos hε),
     Metric.continuousAt_iff'.mp ((hA (v a₀)).continuousAt (x := a₀)) (ε / 2) (half_pos hε)]
    with a ha1 ha2
  rw [dist_eq_norm] at ha1 ha2 ⊢
  calc ‖(A a : H →L[ℂ] H) (v a) - (A a₀ : H →L[ℂ] H) (v a₀)‖
      = ‖(A a : H →L[ℂ] H) (v a - v a₀) +
          ((A a : H →L[ℂ] H) (v a₀) - (A a₀ : H →L[ℂ] H) (v a₀))‖ := by rw [map_sub]; abel_nf
    _ ≤ ‖(A a : H →L[ℂ] H) (v a - v a₀)‖ +
          ‖(A a : H →L[ℂ] H) (v a₀) - (A a₀ : H →L[ℂ] H) (v a₀)‖ := norm_add_le _ _
    _ = ‖v a - v a₀‖ + ‖(A a : H →L[ℂ] H) (v a₀) - (A a₀ : H →L[ℂ] H) (v a₀)‖ := by
        rw [unitary_norm_map]
    _ < ε / 2 + ε / 2 := add_lt_add ha1 ha2
    _ = ε := add_halves ε

lemma continuousOn_unitary_pow {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {A : α → unitary (H →L[ℂ] H)}
    (hA : ∀ ξ : H, ContinuousOn (fun a => (A a : H →L[ℂ] H) ξ) s) :
    ∀ (m : ℕ) (ξ : H),
      ContinuousOn (fun a => ((A a ^ m : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ) s
  | 0, ξ => by simpa using continuousOn_const (c := ξ) (s := s)
  | m + 1, ξ => by
    have heq : (fun a => ((A a ^ (m + 1) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ) =
        fun a => ((A a ^ m : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((A a : H →L[ℂ] H) ξ) := by
      ext a; rw [pow_succ]; rfl
    rw [heq]
    exact continuousOn_unitary_apply (A := fun a => A a ^ m)
      (v := fun a => (A a : H →L[ℂ] H) ξ) (continuousOn_unitary_pow hA m) (hA ξ)

/-- Extend a local SOT-continuous homomorphism `v : [-r₀, r₀] → U(H)` lifting `ψ` to all of `ℝ`. -/
lemma extend_local_unitary_hom {r₀ : ℝ} (hr₀ : 0 < r₀)
    (ψ : Multiplicative ℝ →* PU H) (v : ℝ → unitary (H →L[ℂ] H))
    (hv0 : v 0 = 1)
    (hv_proj : ∀ x, puProj H (v x) = ψ (Multiplicative.ofAdd x))
    (hv_mul : ∀ s t, |s| ≤ r₀ → |t| ≤ r₀ → v s * v t = v (s + t))
    (hv_cont : ∀ ξ : H, ContinuousOn (fun x => (v x : H →L[ℂ] H) ξ) (Set.Icc (-r₀) r₀)) :
    ∃ U : Multiplicative ℝ →* unitary (H →L[ℂ] H),
      (∀ t, puProj H (U t) = ψ t) ∧
      ∀ ξ : H, Continuous (fun t : ℝ => (U (Multiplicative.ofAdd t) : H →L[ℂ] H) ξ) := by
  have hv_nsmul : ∀ (k : ℕ) (x : ℝ), (k : ℝ) * |x| ≤ r₀ → v ((k : ℝ) * x) = v x ^ k := by
    intro k; induction k with
    | zero => intro x _; simp [hv0]
    | succ k ih =>
      intro x hk; push_cast at hk ⊢
      have hkx : (k : ℝ) * |x| ≤ r₀ := by nlinarith [abs_nonneg x]
      have hx : |x| ≤ r₀ := by nlinarith [abs_nonneg x, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      rw [add_mul, one_mul, ← hv_mul ((k : ℝ) * x) x
        (by rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]) hx, ih x hkx, pow_succ]
  have hv_indep : ∀ (t : ℝ) (m₁ m₂ : ℕ), 0 < m₁ → 0 < m₂ →
      |t| / m₁ ≤ r₀ → |t| / m₂ ≤ r₀ → v (t / m₁) ^ m₁ = v (t / m₂) ^ m₂ := by
    intro t m₁ m₂ hm₁ hm₂ h1 h2
    have hm1r : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁
    have hm2r : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂
    have heq1 : v (t / m₁) = v (t / ((m₁ : ℝ) * m₂)) ^ m₂ := by
      have hb : (m₂ : ℝ) * |t / ((m₁ : ℝ) * m₂)| ≤ r₀ := by
        rw [abs_div, abs_of_pos (mul_pos hm1r hm2r)]
        have : (m₂ : ℝ) * (|t| / ((m₁ : ℝ) * m₂)) = |t| / m₁ := by field_simp [hm1r.ne', hm2r.ne']
        linarith
      rw [show t / m₁ = (m₂ : ℝ) * (t / ((m₁ : ℝ) * m₂)) by field_simp [hm1r.ne', hm2r.ne'],
        hv_nsmul m₂ _ hb]
    have heq2 : v (t / m₂) = v (t / ((m₁ : ℝ) * m₂)) ^ m₁ := by
      have hb : (m₁ : ℝ) * |t / ((m₁ : ℝ) * m₂)| ≤ r₀ := by
        rw [abs_div, abs_of_pos (mul_pos hm1r hm2r)]
        have : (m₁ : ℝ) * (|t| / ((m₁ : ℝ) * m₂)) = |t| / m₂ := by field_simp [hm1r.ne', hm2r.ne']
        linarith
      rw [show t / m₂ = (m₁ : ℝ) * (t / ((m₁ : ℝ) * m₂)) by field_simp [hm1r.ne', hm2r.ne'],
        hv_nsmul m₁ _ hb]
    rw [heq1, heq2, ← pow_mul, ← pow_mul, show m₂ * m₁ = m₁ * m₂ from mul_comm m₂ m₁]
  let chooseM (t : ℝ) : ℕ := Nat.floor (|t| / r₀) + 1
  have hM_pos : ∀ t, 0 < chooseM t := fun _ => Nat.succ_pos _
  have hM_le : ∀ t, |t| / chooseM t ≤ r₀ := fun t => by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (hM_pos t)), mul_comm r₀]
    exact ((div_lt_iff₀ hr₀).mp (by
      show |t| / r₀ < ((Nat.floor (|t| / r₀) + 1 : ℕ) : ℝ)
      push_cast; exact Nat.lt_floor_add_one _)).le
  let Ufun (t : ℝ) := v (t / chooseM t) ^ chooseM t
  have hUfun_eq : ∀ (t : ℝ) (m : ℕ), 0 < m → |t| / m ≤ r₀ → Ufun t = v (t / m) ^ m :=
    fun t m hm hle => hv_indep t (chooseM t) m (hM_pos t) hm (hM_le t) hle
  let U : Multiplicative ℝ →* unitary (H →L[ℂ] H) :=
    { toFun := fun x => Ufun (Multiplicative.toAdd x)
      map_one' := by
        change Ufun 0 = 1
        rw [hUfun_eq 0 1 one_pos (by simp [hr₀.le]), Nat.cast_one, div_one, pow_one, hv0]
      map_mul' := fun x y => by
        set s := Multiplicative.toAdd x; set t := Multiplicative.toAdd y
        set m := max (chooseM s) (max (chooseM t) (chooseM (s + t)))
        have hm_pos : 0 < m := lt_of_lt_of_le (hM_pos s) (le_max_left _ _)
        have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        have hms : |s| / m ≤ r₀ := (div_le_div_of_nonneg_left (abs_nonneg s)
          (Nat.cast_pos.mpr (hM_pos s)) (Nat.cast_le.mpr (le_max_left _ _))).trans (hM_le s)
        have hmt : |t| / m ≤ r₀ := (div_le_div_of_nonneg_left (abs_nonneg t)
          (Nat.cast_pos.mpr (hM_pos t))
          (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))).trans (hM_le t)
        have hmst : |s + t| / m ≤ r₀ := (div_le_div_of_nonneg_left (abs_nonneg (s + t))
          (Nat.cast_pos.mpr (hM_pos (s + t)))
          (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))).trans (hM_le (s + t))
        have hs_a : |s / m| ≤ r₀ := by rwa [abs_div, abs_of_pos hmr]
        have ht_a : |t / m| ≤ r₀ := by rwa [abs_div, abs_of_pos hmr]
        change Ufun (s + t) = Ufun s * Ufun t
        rw [hUfun_eq (s + t) m hm_pos hmst, hUfun_eq s m hm_pos hms, hUfun_eq t m hm_pos hmt,
          add_div, ← hv_mul (s / m) (t / m) hs_a ht_a]
        exact (show Commute (v (s / m)) (v (t / m)) by
          rw [Commute, SemiconjBy, hv_mul _ _ hs_a ht_a, hv_mul _ _ ht_a hs_a, add_comm]).mul_pow m }
  refine ⟨U, ?_, ?_⟩
  · intro x; set t := Multiplicative.toAdd x
    change puProj H (v (t / chooseM t) ^ chooseM t) = ψ x
    rw [map_pow, hv_proj, ← map_pow]; congr 1
    change Multiplicative.ofAdd ((chooseM t : ℕ) • (t / chooseM t)) = x
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hM_pos t).ne')]; rfl
  · intro ξ; rw [continuous_iff_continuousAt]; intro t₀
    set B : ℝ := |t₀| + 1
    have hB_pos : 0 < B := by positivity
    set m : ℕ := chooseM B
    have hm_pos : 0 < m := hM_pos B
    have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hdiv_bound : ∀ t ∈ Set.Ioo (t₀ - 1) (t₀ + 1), |t| / m ≤ r₀ := fun t ht => by
      have htb : |t| ≤ B := abs_le.mpr
        ⟨by linarith [ht.1, neg_le_abs t₀], by linarith [ht.2, le_abs_self t₀]⟩
      calc |t| / m ≤ |B| / m := div_le_div_of_nonneg_right (by rwa [abs_of_pos hB_pos]) hmr.le
        _ ≤ r₀ := hM_le B
    have hcont_pow : ContinuousOn
        (fun t : ℝ => ((v (t / m) ^ m : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)
        (Set.Ioo (t₀ - 1) (t₀ + 1)) :=
      continuousOn_unitary_pow (A := fun t => v (t / m))
        (fun ζ => (hv_cont ζ).comp (continuous_id.div_const (m : ℝ)).continuousOn fun t ht =>
          abs_le.mp (by rw [abs_div, abs_of_pos hmr]; exact hdiv_bound t ht)) m ξ
    refine (hcont_pow.congr fun t ht => ?_).continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
    change (Ufun t : H →L[ℂ] H) ξ = _
    rw [hUfun_eq t m hm_pos (hdiv_bound t ht)]

end Helpers

section Part1

lemma exists_ratLinear_discontinuous :
    ∃ η : ℝ →ₗ[ℚ] ℝ, η 1 = 0 ∧ η (Real.sqrt 2) = 1 := by
  let v : Fin 2 → ℝ := ![1, Real.sqrt 2]
  have hv : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 = 0 := by
      simpa [Fin.sum_univ_two, v, Rat.smul_def] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have h1r : (c 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
      have hsqrt : Real.sqrt 2 = ((-c 0 / c 1 : ℚ) : ℝ) := by
        push_cast; field_simp [h1r]; linarith
      exact irrational_sqrt_two.ne_rat (-c 0 / c 1) hsqrt
    have hc0 : c 0 = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact Rat.cast_eq_zero.mp hsum
    intro i; fin_cases i <;> assumption
  let S : Submodule ℚ ℝ := Submodule.span ℚ (Set.range v)
  let b : Module.Basis (Fin 2) ℚ S := Module.Basis.span hv
  let f₀ : S →ₗ[ℚ] ℝ := b.constr ℚ ![0, 1]
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let p : ℝ →ₗ[ℚ] S := S.linearProjOfIsCompl T hST
  refine ⟨f₀.comp p, ?_, ?_⟩
  · have h1 : (1 : ℝ) ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have hp : p 1 = b 0 := by
      have hl := Submodule.linearProjOfIsCompl_apply_left hST ⟨1, h1⟩
      apply Subtype.ext
      change (p 1 : ℝ) = (b 0 : ℝ)
      rw [show (p 1 : ℝ) = 1 from congrArg Subtype.val hl, Module.Basis.span_apply]; rfl
    change f₀ (p 1) = 0; rw [hp, Module.Basis.constr_basis]; rfl
  · have h2 : Real.sqrt 2 ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have hp : p (Real.sqrt 2) = b 1 := by
      have hl := Submodule.linearProjOfIsCompl_apply_left hST ⟨Real.sqrt 2, h2⟩
      apply Subtype.ext
      change (p (Real.sqrt 2) : ℝ) = (b 1 : ℝ)
      rw [show (p (Real.sqrt 2) : ℝ) = Real.sqrt 2 from congrArg Subtype.val hl,
        Module.Basis.span_apply]; rfl
    change f₀ (p (Real.sqrt 2)) = 1; rw [hp, Module.Basis.constr_basis]; rfl

abbrev H1 := lp (fun _ : ℝ × ℝ => ℂ) 2

def shiftLI (β : ℝ × ℝ → ℝ × ℝ → ℝ) (x : ℝ × ℝ) : H1 →ₗᵢ[ℂ] H1 where
  toFun ξ :=
    ⟨fun h => Complex.exp (Complex.I * ((β x h / 2 : ℝ) : ℂ)) * ξ (h - x), by
      change Memℓp _ 2
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      have hξ : Summable (fun h : ℝ × ℝ => ‖ξ h‖ ^ (2 : ENNReal).toReal) :=
        (memℓp_gen_iff (by norm_num)).mp ξ.2
      refine ((Equiv.subRight x).summable_iff.mpr hξ).congr fun h => ?_
      simp only [Function.comp_apply, Equiv.subRight_apply, norm_mul, norm_exp_I_real, one_mul]⟩
  map_add' ξ ζ := by
    ext h; change Complex.exp _ * (ξ + ζ) (h - x) = _ + _
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c ξ := by
    ext h; change Complex.exp _ * (c • ξ) (h - x) = c * (Complex.exp _ * ξ (h - x))
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
  norm_map' ξ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    congr 1
    have h1 : (fun h : ℝ × ℝ =>
        ‖Complex.exp (Complex.I * ((β x h / 2 : ℝ) : ℂ)) * ξ (h - x)‖ ^ (2 : ENNReal).toReal) =
        fun h => ‖ξ ((Equiv.subRight x) h)‖ ^ (2 : ENNReal).toReal := by
      ext h; simp only [Equiv.subRight_apply, norm_mul, norm_exp_I_real, one_mul]
    change ∑' h, ‖Complex.exp _ * ξ (h - x)‖ ^ (2 : ENNReal).toReal = _
    rw [h1]
    exact (Equiv.subRight x).tsum_eq (fun h => ‖ξ h‖ ^ (2 : ENNReal).toReal)

lemma exists_shift_unitaries (β : ℝ × ℝ → ℝ × ℝ → ℝ)
    (hβ_add_l : ∀ f₁ f₂ g, β (f₁ + f₂) g = β f₁ g + β f₂ g)
    (hβ_add_r : ∀ f g₁ g₂, β f (g₁ + g₂) = β f g₁ + β f g₂)
    (hβ_alt : ∀ f, β f f = 0) :
    ∃ U : ℝ × ℝ → unitary (H1 →L[ℂ] H1),
      U 0 = 1 ∧
      ∀ f g, U f * U g = centralCircleHom H1 (circleExp (β f g / 2)) * U (f + g) := by
  have hβ_zero_l : ∀ g, β 0 g = 0 := fun g => by
    have := hβ_add_l 0 0 g; rw [add_zero] at this; linarith
  have hβ_neg_l : ∀ x g, β (-x) g = -β x g := fun x g => by
    have := hβ_add_l x (-x) g; rw [add_neg_cancel, hβ_zero_l] at this; linarith
  have hβ_sub_r : ∀ x g₁ g₂, β x (g₁ - g₂) = β x g₁ - β x g₂ := fun x g₁ g₂ => by
    have h0 : β x 0 = 0 := by have := hβ_add_r x 0 0; rw [add_zero] at this; linarith
    have hn : β x (-g₂) = -β x g₂ := by
      have := hβ_add_r x g₂ (-g₂); rw [add_neg_cancel, h0] at this; linarith
    rw [sub_eq_add_neg, hβ_add_r, hn, sub_eq_add_neg]
  have hβ_anti : ∀ x y, β y x = -β x y := fun x y => by
    have := hβ_alt (x + y); rw [hβ_add_l, hβ_add_r, hβ_add_r, hβ_alt, hβ_alt] at this; linarith
  have hmul : ∀ f g,
      (shiftLI β f).toContinuousLinearMap * (shiftLI β g).toContinuousLinearMap =
        Complex.exp (Complex.I * ((β f g / 2 : ℝ) : ℂ)) •
          (shiftLI β (f + g)).toContinuousLinearMap := by
    intro f g; ext ξ h
    change Complex.exp (Complex.I * ((β f h / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((β g (h - f) / 2 : ℝ) : ℂ)) * ξ (h - f - g)) =
      Complex.exp (Complex.I * ((β f g / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((β (f + g) h / 2 : ℝ) : ℂ)) * ξ (h - (f + g)))
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, sub_sub]
    congr 2; rw [← mul_add, ← mul_add]; congr 1; norm_cast
    rw [hβ_sub_r, hβ_add_l, hβ_anti g f]; ring
  have h0 : (shiftLI β 0).toContinuousLinearMap = 1 := by
    ext ξ h
    change Complex.exp (Complex.I * ((β 0 h / 2 : ℝ) : ℂ)) * ξ (h - 0) = ξ h
    rw [hβ_zero_l]; simp
  have hmul_inv : ∀ x,
      (shiftLI β x).toContinuousLinearMap * (shiftLI β (-x)).toContinuousLinearMap = 1 := fun x => by
    rw [hmul, add_neg_cancel, h0]
    have : β x (-x) = 0 := by rw [hβ_anti, hβ_neg_l, hβ_alt]; ring
    simp [this]
  let U (f : ℝ × ℝ) : unitary (H1 →L[ℂ] H1) :=
    ⟨(shiftLI β f).toContinuousLinearMap, by
      have hadj : star (shiftLI β f).toContinuousLinearMap =
          (shiftLI β (-f)).toContinuousLinearMap := by
        rw [ContinuousLinearMap.star_eq_adjoint]
        symm
        rw [ContinuousLinearMap.eq_adjoint_iff]
        intro ξ ζ
        have h := (shiftLI β f).inner_map_map (shiftLI β (-f) ξ) ζ
        have hc : shiftLI β f (shiftLI β (-f) ξ) = ξ :=
          congrArg (fun T : H1 →L[ℂ] H1 => T ξ) (hmul_inv f)
        rw [hc] at h
        exact h.symm
      constructor <;> rw [hadj]
      · simpa [neg_neg] using hmul_inv (-f)
      · exact hmul_inv f⟩
  refine ⟨U, Subtype.ext h0, fun f g => Subtype.ext ?_⟩
  rw [centralCircleHom_mul_coe, circleExp_coe]
  exact hmul f g

lemma eq_zero_of_exp_I_rat_eq_one {c : ℝ}
    (hq : ∀ q : ℚ, Complex.exp (Complex.I * (((q : ℝ) * c : ℝ) : ℂ)) = 1) : c = 0 := by
  obtain ⟨k, hcr⟩ := (exp_I_mul_eq_one_iff_int c).mp (by simpa using hq 1)
  by_contra hc
  have hk0 : k ≠ 0 := by rintro rfl; simp at hcr; exact hc hcr
  let m : ℕ := 2 * k.natAbs
  have hm_pos : 0 < m := by simp only [m]; omega
  obtain ⟨n, hnr⟩ := (exp_I_mul_eq_one_iff_int ((1 / (m : ℝ)) * c)).mp (by simpa using hq (1 / m))
  rw [hcr] at hnr
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by linarith [Real.pi_pos]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hkm : (k : ℝ) = (n : ℝ) * (m : ℝ) := by
    have h1 := mul_right_cancel₀ hpi
      (show (1 / (m : ℝ) * (k : ℝ)) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) by linarith)
    field_simp [hm_ne] at h1 ⊢; linarith
  have hk_int : k = n * (m : ℤ) := by exact_mod_cast hkm
  have hdvd : m ∣ k.natAbs := ⟨n.natAbs, by
    have := congrArg Int.natAbs hk_int; rw [Int.natAbs_mul, Int.natAbs_natCast] at this; linarith⟩
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) hdvd
  simp only [m] at hle; omega

lemma exp_I_one_ne_one : Complex.exp (Complex.I * ((1 : ℝ) : ℂ)) ≠ 1 := by
  intro hs1
  obtain ⟨n, hn⟩ := (exp_I_mul_eq_one_iff_int 1).mp hs1
  rcases eq_or_ne n 0 with rfl | hn0
  · norm_num at hn
  · have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have h := congrArg abs hn
    rw [abs_one, abs_mul, abs_of_pos (show 0 < 2 * Real.pi by linarith [Real.pi_pos])] at h
    nlinarith [Real.pi_gt_three]

lemma part1_counterexample :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (φ : Multiplicative V →* PU H),
      ∀ (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (W : V → unitary (H →L[ℂ] H)),
        IsAlternating ω →
        (∀ f, puProj H (W f) = φ (Multiplicative.ofAdd f)) →
        ¬ ∀ f g, ((W f * W g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
            Complex.exp (Complex.I * (ω f g : ℂ)) •
              ((W g * W f : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  obtain ⟨η, hη1, hηs⟩ := exists_ratLinear_discontinuous
  let β : ℝ × ℝ → ℝ × ℝ → ℝ := fun f g => η f.1 * g.2 - η g.1 * f.2
  have hβ_add_l : ∀ f₁ f₂ g, β (f₁ + f₂) g = β f₁ g + β f₂ g := fun f₁ f₂ g => by
    simp only [β, Prod.fst_add, Prod.snd_add, map_add]; ring
  have hβ_add_r : ∀ f g₁ g₂, β f (g₁ + g₂) = β f g₁ + β f g₂ := fun f g₁ g₂ => by
    simp only [β, Prod.fst_add, Prod.snd_add, map_add]; ring
  have hβ_alt : ∀ f, β f f = 0 := fun f => by simp only [β]; ring
  have hβ_anti : ∀ f g, β g f = -β f g := fun f g => by simp only [β]; ring
  obtain ⟨U, hU0, hU_mul⟩ := exists_shift_unitaries β hβ_add_l hβ_add_r hβ_alt
  have hU_comm : ∀ f g,
      ((U f * U g : unitary (H1 →L[ℂ] H1)) : H1 →L[ℂ] H1) =
        Complex.exp (Complex.I * (β f g : ℂ)) •
          ((U g * U f : unitary (H1 →L[ℂ] H1)) : H1 →L[ℂ] H1) := fun f g => by
    rw [hU_mul f g, hU_mul g f, add_comm g f, centralCircleHom_mul_coe, centralCircleHom_mul_coe,
      smul_smul, circleExp_coe, circleExp_coe, ← Complex.exp_add]
    congr 2; rw [hβ_anti g f]; push_cast; ring
  let φ : Multiplicative (ℝ × ℝ) →* PU H1 :=
    { toFun := fun x => puProj H1 (U (Multiplicative.toAdd x))
      map_one' := by simp [hU0]
      map_mul' := fun x y => by
        change puProj H1 (U (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
          puProj H1 (U (Multiplicative.toAdd x)) * puProj H1 (U (Multiplicative.toAdd y))
        rw [← map_mul, hU_mul, map_mul, puProj_centralCircle, one_mul] }
  haveI : Nontrivial H1 := ⟨⟨lp.single 2 (0, 0) (1 : ℂ), 0, fun h => by
    have := congrArg (fun ξ : H1 => ξ (0, 0)) h; simp [lp.single_apply] at this⟩⟩
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, H1, inferInstance, inferInstance,
    inferInstance, inferInstance, φ, ?_⟩
  intro ω W _ hlift hcomm
  have hexp_eq : ∀ f g,
      Complex.exp (Complex.I * (ω f g : ℂ)) = Complex.exp (Complex.I * (β f g : ℂ)) := by
    intro f g
    obtain ⟨zf, hzf⟩ := (puProj_eq_iff (W f) (U f)).mp (hlift f)
    obtain ⟨zg, hzg⟩ := (puProj_eq_iff (W g) (U g)).mp (hlift g)
    have h1 := hcomm f g
    rw [hzf, hzg, centralCircle_mul_swap, centralCircle_mul_swap, mul_comm zg zf,
      centralCircleHom_mul_coe, centralCircleHom_mul_coe, hU_comm f g, smul_smul, smul_smul] at h1
    have hsc := smul_unitary_inj (U g * U f) h1
    exact mul_left_cancel₀ (circle_coe_ne_zero (zf * zg))
      (by rw [mul_comm _ (Complex.exp _)]; exact hsc.symm)
  set c : ℝ := ω (1, 0) (0, 1)
  have hω_eval : ∀ t : ℝ, ω (t, 0) (0, 1) = t * c := fun t => by
    rw [show (t, (0 : ℝ)) = t • ((1 : ℝ), (0 : ℝ)) by ext <;> simp,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hq : ∀ q : ℚ, Complex.exp (Complex.I * (((q : ℝ) * c : ℝ) : ℂ)) = 1 := fun q => by
    have h := hexp_eq (q, 0) (0, 1)
    rw [hω_eval] at h
    have hηq : η (q : ℝ) = 0 := by
      rw [show (q : ℝ) = q • (1 : ℝ) by simp [Rat.smul_def], map_smul, hη1, smul_zero]
    simpa [β, hηq] using h
  have hc0 : c = 0 := eq_zero_of_exp_I_rat_eq_one hq
  have hs := hexp_eq (Real.sqrt 2, 0) (0, 1)
  rw [hω_eval, hc0, mul_zero] at hs
  have hs1 : Complex.exp (Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
    simpa [β, hηs] using hs.symm
  exact exp_I_one_ne_one hs1

end Part1

section BargmannLift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def clampR (M x : ℝ) : ℝ := max (-M) (min M x)

lemma continuous_clampR (M : ℝ) : Continuous (clampR M) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clampR_mem_Icc {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : clampR M x ∈ Set.Icc (-M) M :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clampR_eq_self {M x : ℝ} (hx : |x| ≤ M) : clampR M x = x := by
  rcases abs_le.mp hx with ⟨h1, h2⟩
  simp [clampR, min_eq_right h2, max_eq_right h1]

lemma continuousOn_intervalIntegral_param {a b : ℝ} (hb : 0 ≤ b)
    {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    ContinuousOn (fun x => ∫ r in (0 : ℝ)..b, F (x, r)) (Set.Icc (-a) a) := by
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hF.continuousOn (s := Set.Icc (-a) a ×ˢ Set.Icc 0 b))
  rw [Metric.uniformContinuousOn_iff] at huc
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · exact ⟨1, one_pos, fun _ _ _ => by simp [hε]⟩
  obtain ⟨δ, hδ, H⟩ := huc (ε / (b + 1)) (div_pos hε (by linarith))
  refine ⟨δ, hδ, fun x hx hdx => ?_⟩
  have hint : ∀ y, IntervalIntegrable (fun r => F (y, r)) MeasureTheory.volume 0 b :=
    fun y => (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 b
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint x) (hint x₀)]
  have hle : ‖∫ r in (0 : ℝ)..b, (F (x, r) - F (x₀, r))‖ ≤ (ε / (b + 1)) * |b - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr; rw [Set.uIoc_of_le hb] at hr
    have hdist : dist (x, r) (x₀, r) < δ := by rw [Prod.dist_eq]; simp [hdx, hδ]
    have hH := H (x, r) ⟨hx, hr.1.le, hr.2⟩ (x₀, r) ⟨hx₀, hr.1.le, hr.2⟩ hdist
    rw [Real.dist_eq] at hH
    simpa only [Real.norm_eq_abs] using hH.le
  rw [sub_zero, abs_of_pos hb_pos, Real.norm_eq_abs] at hle
  calc |∫ r in (0 : ℝ)..b, (F (x, r) - F (x₀, r))|
      ≤ ε / (b + 1) * b := hle
    _ < ε / (b + 1) * (b + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))
    _ = ε := div_mul_cancel₀ ε (by linarith)

/-- Solve a continuous local real-valued 2-cocycle on `[-η, η]` as a continuous coboundary on
`[-η/2, η/2]`. -/
lemma local_cocycle_coboundary {η : ℝ} (hη : 0 < η) {θ : ℝ → ℝ → ℝ}
    (hθ_cont : Continuous (fun p : ℝ × ℝ => θ p.1 p.2))
    (hθ_zero : ∀ r, |r| ≤ η → θ 0 r = 0)
    (hcocycle : ∀ s t r, |s| ≤ η → |t| ≤ η → |r| ≤ η →
      θ s t + θ (s + t) r = θ s (t + r) + θ t r) :
    ∃ β : ℝ → ℝ, β 0 = 0 ∧ ContinuousOn β (Set.Icc (-(η / 2)) (η / 2)) ∧
      ∀ s t, |s| ≤ η / 2 → |t| ≤ η / 2 → θ s t = β s + β t - β (s + t) := by
  have hθ_r : ∀ s, Continuous (fun r => θ s r) := fun s =>
    hθ_cont.comp (continuous_const.prodMk continuous_id)
  have hθ_l : ∀ r, Continuous (fun s => θ s r) := fun r =>
    hθ_cont.comp (continuous_id.prodMk continuous_const)
  let β : ℝ → ℝ := fun x =>
    (1 / η) * (∫ r in (0 : ℝ)..η, θ x r) - (1 / η) * (∫ r in (0 : ℝ)..x, θ r η)
  refine ⟨β, ?_, ?_, ?_⟩
  · have h0 : ∀ r ∈ Set.uIcc (0 : ℝ) η, θ 0 r = 0 := fun r hr => by
      rw [Set.uIcc_of_le hη.le] at hr
      exact hθ_zero r (by rw [abs_of_nonneg hr.1]; exact hr.2)
    simp [β, intervalIntegral.integral_congr h0]
  · refine (continuousOn_const.mul (continuousOn_intervalIntegral_param hη.le hθ_cont)).sub
      (continuousOn_const.mul ?_)
    have hd : ∀ x : ℝ, HasDerivAt (fun z => ∫ r in (0 : ℝ)..z, θ r η) (θ x η) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right ((hθ_l η).intervalIntegrable 0 x)
        ((hθ_l η).stronglyMeasurableAtFilter _ _) (hθ_l η).continuousAt
    exact (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
  · intro s t hs ht
    have hI : ∀ x a b, IntervalIntegrable (fun w => θ x w) MeasureTheory.volume a b :=
      fun x a b => (hθ_r x).intervalIntegrable a b
    have hstep1 : (∫ r in (0 : ℝ)..η, θ s r) + (∫ r in (0 : ℝ)..η, θ t r) -
        (∫ r in (0 : ℝ)..η, θ (s + t) r) =
        η * θ s t - ((∫ w in η..(t + η), θ s w) - (∫ w in (0 : ℝ)..t, θ s w)) := by
      rw [← intervalIntegral.integral_add (hI s 0 η) (hI t 0 η),
          ← intervalIntegral.integral_sub ((hI s 0 η).add (hI t 0 η)) (hI (s + t) 0 η)]
      have hcongr : ∫ r in (0 : ℝ)..η, (θ s r + θ t r - θ (s + t) r) =
          ∫ r in (0 : ℝ)..η, (θ s t + θ s r - θ s (r + t)) :=
        intervalIntegral.integral_congr fun r hr => by
          rw [Set.uIcc_of_le hη.le] at hr
          have hc := hcocycle s t r (by linarith) (by linarith)
            (by rw [abs_of_nonneg hr.1]; exact hr.2)
          rw [add_comm r t]; linarith
      have hIs : IntervalIntegrable (fun r => θ s (r + t)) MeasureTheory.volume 0 η :=
        ((hθ_r s).comp (continuous_id.add continuous_const)).intervalIntegrable 0 η
      rw [hcongr,
          intervalIntegral.integral_sub
            ((intervalIntegrable_const (μ := MeasureTheory.volume)).add (hI s 0 η)) hIs,
          intervalIntegral.integral_add (intervalIntegrable_const (μ := MeasureTheory.volume))
            (hI s 0 η)]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [intervalIntegral.integral_comp_add_right (fun w => θ s w) t, zero_add, add_comm η t]
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hI s 0 t) (hI s t (t + η))
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hI s 0 η) (hI s η (t + η))
      linarith
    let F : ℝ → ℝ := fun x => (∫ w in η..(x + η), θ s w) - (∫ w in (0 : ℝ)..x, θ s w)
    let G : ℝ → ℝ := fun x => (∫ r in (0 : ℝ)..(s + x), θ r η) -
      (∫ r in (0 : ℝ)..x, θ r η) - (∫ r in (0 : ℝ)..s, θ r η)
    have hFG_deriv : ∀ x ∈ Set.Icc (-(η / 2)) (η / 2), HasDerivAt (fun z => F z - G z) 0 x := by
      intro x hx
      have hF1 : HasDerivAt (fun z => ∫ w in η..(z + η), θ s w) (θ s (x + η)) x := by
        change HasDerivAt ((fun u => ∫ w in η..u, θ s w) ∘ fun z => z + η) (θ s (x + η)) x
        exact ((intervalIntegral.integral_hasDerivAt_right (hI s η (x + η))
          ((hθ_r s).stronglyMeasurableAtFilter _ _) (hθ_r s).continuousAt).comp x
          (show HasDerivAt (fun z : ℝ => z + η) 1 x from (hasDerivAt_id x).add_const η)).congr_deriv
          (by simp)
      have hF2 : HasDerivAt (fun z => ∫ w in (0 : ℝ)..z, θ s w) (θ s x) x :=
        intervalIntegral.integral_hasDerivAt_right (hI s 0 x)
          ((hθ_r s).stronglyMeasurableAtFilter _ _) (hθ_r s).continuousAt
      have hG1 : HasDerivAt (fun z => ∫ r in (0 : ℝ)..(s + z), θ r η) (θ (s + x) η) x := by
        change HasDerivAt ((fun u => ∫ r in (0 : ℝ)..u, θ r η) ∘ fun z => s + z) (θ (s + x) η) x
        exact ((intervalIntegral.integral_hasDerivAt_right ((hθ_l η).intervalIntegrable 0 (s + x))
          ((hθ_l η).stronglyMeasurableAtFilter _ _) (hθ_l η).continuousAt).comp x
          (show HasDerivAt (fun z : ℝ => s + z) 1 x from (hasDerivAt_id x).const_add s)).congr_deriv
          (by simp)
      have hG2 : HasDerivAt (fun z => ∫ r in (0 : ℝ)..z, θ r η) (θ x η) x :=
        intervalIntegral.integral_hasDerivAt_right ((hθ_l η).intervalIntegrable 0 x)
          ((hθ_l η).stronglyMeasurableAtFilter _ _) (hθ_l η).continuousAt
      have hx_a : |x| ≤ η / 2 := abs_le.mpr hx
      have hzero : (θ s (x + η) - θ s x) - (θ (s + x) η - θ x η - 0) = 0 := by
        have := hcocycle s x η (by linarith) (by linarith) (by rw [abs_of_pos hη])
        linarith
      exact ((hF1.sub hF2).sub ((hG1.sub hG2).sub (hasDerivAt_const x _))).congr_deriv hzero
    have hFG_eq : F t - G t = 0 := by
      have h0 : F 0 - G 0 = 0 := by simp [F, G]
      rcases le_total 0 t with hle | hle
      · exact (eq_of_hasDerivAt_zero_Icc hle fun x hx =>
          hFG_deriv x ⟨by linarith [hx.1], by linarith [hx.2, (abs_le.mp ht).2]⟩).trans h0
      · exact (eq_of_hasDerivAt_zero_Icc hle fun x hx =>
          hFG_deriv x ⟨by linarith [hx.1, (abs_le.mp ht).1], by linarith [hx.2]⟩).symm.trans h0
    have hFt : F t = G t := sub_eq_zero.mp hFG_eq
    simp only [F, G] at hFt
    apply mul_left_cancel₀ hη.ne'
    simp only [β]; field_simp [hη.ne']; linarith

/-- Bargmann's 1-parameter lifting theorem: every SOT-continuous projective unitary representation
of `ℝ` on a nontrivial Hilbert space lifts to a globally SOT-continuous unitary representation. -/
lemma exists_sotContinuous_lift_real [Nontrivial H]
    (ψ : Multiplicative ℝ →* PU H)
    (hψ : letI := puSOT H; Continuous (fun t : ℝ => ψ (Multiplicative.ofAdd t))) :
    ∃ U : Multiplicative ℝ →* unitary (H →L[ℂ] H),
      (∀ t, puProj H (U t) = ψ t) ∧
      ∀ ξ : H, Continuous (fun t : ℝ => (U (Multiplicative.ofAdd t) : H →L[ℂ] H) ξ) := by
  let _ : TopologicalSpace (PU H) := puSOT H
  obtain ⟨ξ₀, hξ₀⟩ := exists_unit_vec (H := H)
  choose u₀ hu₀ using fun t : ℝ => puProj_surjective (H := H) (ψ (Multiplicative.ofAdd t))
  obtain ⟨G_norm, hG_norm_cont, hG_norm_eq⟩ := continuous_pu_desc (H := H)
    (F := fun u => ‖inner ℂ ξ₀ ((u : H →L[ℂ] H) ξ₀)‖)
    (fun z u => by
      rw [centralCircleHom_mul_coe, ContinuousLinearMap.smul_apply, inner_smul_right,
        norm_mul, Circle.norm_coe, one_mul])
    ((continuous_const.inner (continuous_usot_eval ξ₀)).norm)
  have hα_cont : Continuous (fun t : ℝ => ‖inner ℂ ξ₀ ((u₀ t : H →L[ℂ] H) ξ₀)‖) := by
    have : (fun t : ℝ => ‖inner ℂ ξ₀ ((u₀ t : H →L[ℂ] H) ξ₀)‖) =
        fun t => G_norm (ψ (Multiplicative.ofAdd t)) := funext fun t => by rw [← hu₀ t, hG_norm_eq]
    rw [this]; exact hG_norm_cont.comp hψ
  have hα0 : ‖inner ℂ ξ₀ ((u₀ 0 : H →L[ℂ] H) ξ₀)‖ = 1 := by
    obtain ⟨z, hz⟩ := (puProj_eq_iff (u₀ 0) 1).mp (by rw [hu₀ 0]; simp)
    rw [hz, mul_one]
    change ‖inner ℂ ξ₀ ((z : ℂ) • ξ₀)‖ = 1
    rw [inner_smul_right, norm_mul, Circle.norm_coe, one_mul, inner_self_eq_norm_sq_to_K]
    simp [hξ₀]
  obtain ⟨δ, hδ, hδ_pos⟩ := Metric.eventually_nhds_iff.mp
    ((hα_cont.continuousAt (x := 0)).eventually
      (Ioi_mem_nhds (show (0 : ℝ) < ‖inner ℂ ξ₀ ((u₀ 0 : H →L[ℂ] H) ξ₀)‖ by rw [hα0]; norm_num)))
  let phase (t : ℝ) : Circle :=
    circleExp (-Complex.arg (inner ℂ ξ₀ ((u₀ t : H →L[ℂ] H) ξ₀)))
  let u (t : ℝ) : unitary (H →L[ℂ] H) :=
    if t = 0 then 1 else centralCircleHom H (phase t) * u₀ t
  have hu0 : u 0 = 1 := by simp [u]
  have hu_proj : ∀ t, puProj H (u t) = ψ (Multiplicative.ofAdd t) := fun t => by
    by_cases ht : t = 0
    · subst ht; simp [u]
    · simp only [u, ht, ↓reduceIte, map_mul, puProj_centralCircle, one_mul, hu₀]
  have hu_inner : ∀ t, |t| < δ →
      inner ℂ ξ₀ ((u t : H →L[ℂ] H) ξ₀) = (‖inner ℂ ξ₀ ((u₀ t : H →L[ℂ] H) ξ₀)‖ : ℂ) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [u, ↓reduceIte, hα0, Complex.ofReal_one]
      change inner ℂ ξ₀ ξ₀ = 1
      rw [inner_self_eq_norm_sq_to_K, hξ₀]; simp
    · dsimp only [u]; rw [if_neg ht0, centralCircleHom_mul_coe, ContinuousLinearMap.smul_apply,
        inner_smul_right]
      set z : ℂ := inner ℂ ξ₀ ((u₀ t : H →L[ℂ] H) ξ₀)
      change ((circleExp (-Complex.arg z) : Circle) : ℂ) * z = (‖z‖ : ℂ)
      rw [circleExp_coe]
      calc Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) * z
          = Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) *
              ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I z]
        _ = (‖z‖ : ℂ) * (Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) *
              Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
        _ = (‖z‖ : ℂ) * Complex.exp (0 : ℂ) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
        _ = (‖z‖ : ℂ) := by simp
  have hu_cont : ∀ ξ : H, ContinuousOn (fun t => (u t : H →L[ℂ] H) ξ) (Set.Ioo (-δ) δ) := by
    intro ξ
    obtain ⟨G_vec, hG_vec_cont, hG_vec_eq⟩ := continuous_pu_desc (H := H)
      (F := fun w => inner ℂ ((w : H →L[ℂ] H) ξ₀) ξ₀ • (w : H →L[ℂ] H) ξ)
      (fun z w => by
        rw [centralCircleHom_mul_coe, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.smul_apply, inner_smul_left, smul_smul]
        congr 1
        calc starRingEnd ℂ (z : ℂ) * inner ℂ ((w : H →L[ℂ] H) ξ₀) ξ₀ * (z : ℂ)
            = (starRingEnd ℂ (z : ℂ) * (z : ℂ)) * inner ℂ ((w : H →L[ℂ] H) ξ₀) ξ₀ := by ring
          _ = inner ℂ ((w : H →L[ℂ] H) ξ₀) ξ₀ := by rw [circle_conj_mul, one_mul])
      (((continuous_usot_eval ξ₀).inner continuous_const).smul (continuous_usot_eval ξ))
    have hnum : Continuous
        (fun t : ℝ => inner ℂ ((u t : H →L[ℂ] H) ξ₀) ξ₀ • (u t : H →L[ℂ] H) ξ) := by
      have : (fun t : ℝ => inner ℂ ((u t : H →L[ℂ] H) ξ₀) ξ₀ • (u t : H →L[ℂ] H) ξ) =
          fun t => G_vec (ψ (Multiplicative.ofAdd t)) := funext fun t => by rw [← hu_proj t, hG_vec_eq]
      rw [this]; exact hG_vec_cont.comp hψ
    have hdiv : ContinuousOn
        (fun t : ℝ => ((‖inner ℂ ξ₀ ((u₀ t : H →L[ℂ] H) ξ₀)‖ : ℂ)⁻¹) •
          (inner ℂ ((u t : H →L[ℂ] H) ξ₀) ξ₀ • (u t : H →L[ℂ] H) ξ))
        (Set.Ioo (-δ) δ) :=
      (ContinuousOn.inv₀ (Complex.continuous_ofReal.comp hα_cont).continuousOn fun t ht =>
        Complex.ofReal_ne_zero.mpr (ne_of_gt (hδ_pos (by
          rw [Real.dist_eq, sub_zero, abs_lt]; exact ht)))).smul hnum.continuousOn
    refine hdiv.congr fun t ht => ?_
    dsimp only
    have hconj : inner ℂ ((u t : H →L[ℂ] H) ξ₀) ξ₀ =
        (‖inner ℂ ξ₀ ((u₀ t : H →L[ℂ] H) ξ₀)‖ : ℂ) := by
      rw [← inner_conj_symm, hu_inner t (abs_lt.mpr ht), Complex.conj_ofReal]
    have hne : (‖inner ℂ ξ₀ ((u₀ t : H →L[ℂ] H) ξ₀)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (hδ_pos (by
        rw [Real.dist_eq, sub_zero, abs_lt]; exact ht)))
    rw [hconj, smul_smul, inv_mul_cancel₀ hne, one_smul]
  let c : ℝ × ℝ → ℂ := fun p =>
    inner ℂ ((u (p.1 + p.2) : H →L[ℂ] H) ξ₀) ((u p.1 : H →L[ℂ] H) ((u p.2 : H →L[ℂ] H) ξ₀))
  have hc_mul : ∀ s t : ℝ,
      ((u s * u t : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
        c (s, t) • (u (s + t) : H →L[ℂ] H) := by
    intro s t
    obtain ⟨z, hz⟩ := (puProj_eq_iff (u s * u t) (u (s + t))).mp
      (by rw [map_mul, hu_proj, hu_proj, hu_proj, ← map_mul ψ]; rfl)
    have hcz : c (s, t) = (z : ℂ) := by
      have hv := congrArg (fun (T : unitary (H →L[ℂ] H)) => (T : H →L[ℂ] H) ξ₀) hz
      change (u s : H →L[ℂ] H) ((u t : H →L[ℂ] H) ξ₀) =
        (z : ℂ) • (u (s + t) : H →L[ℂ] H) ξ₀ at hv
      simp only [c, hv, inner_smul_right, inner_self_eq_norm_sq_to_K, unitary_norm_map, hξ₀]; simp
    rw [hcz, hz, centralCircleHom_mul_coe]
  have hc_norm : ∀ s t, ‖c (s, t)‖ = 1 := fun s t => by
    have h := congrArg (fun T : H →L[ℂ] H => ‖T ξ₀‖) (hc_mul s t)
    simp only [ContinuousLinearMap.smul_apply, norm_smul, unitary_norm_map, hξ₀, mul_one] at h
    exact h.symm
  have hc_zero_l : ∀ t, c (0, t) = 1 := fun t => by
    have h := hc_mul 0 t; rw [hu0, one_mul, zero_add] at h
    exact (smul_unitary_inj (u t) (by simpa using h)).symm
  have hc_cont : ContinuousOn c (Set.Ioo (-(δ / 2)) (δ / 2) ×ˢ Set.Ioo (-(δ / 2)) (δ / 2)) :=
    ContinuousOn.inner
      ((hu_cont ξ₀).comp (continuous_fst.add continuous_snd).continuousOn fun p hp =>
        ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩)
      (continuousOn_unitary_apply (A := fun p : ℝ × ℝ => u p.1)
        (v := fun p : ℝ × ℝ => (u p.2 : H →L[ℂ] H) ξ₀)
        (fun ξ => (hu_cont ξ).comp continuous_fst.continuousOn fun p hp =>
          ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
        ((hu_cont ξ₀).comp continuous_snd.continuousOn fun p hp =>
          ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩))
  have hnhds_sq : Set.Ioo (-(δ / 2)) (δ / 2) ×ˢ Set.Ioo (-(δ / 2)) (δ / 2) ∈
      nhds ((0 : ℝ), (0 : ℝ)) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨ρ, hρ, hρ_pos⟩ := Metric.eventually_nhds_iff.mp
    (((Complex.continuous_re.comp_continuousOn hc_cont).continuousAt hnhds_sq).eventually
      (Ioi_mem_nhds (show (0 : ℝ) < (Complex.re ∘ c) (0, 0) by
        dsimp only [Function.comp_apply]; rw [hc_zero_l 0, Complex.one_re]; norm_num)))
  set η : ℝ := min (δ / 8) (ρ / 4)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have h2η_lt_half : 2 * η < δ / 2 := by linarith [min_le_left (δ / 8) (ρ / 4)]
  have h2η_lt_ρ : 2 * η < ρ := by linarith [min_le_right (δ / 8) (ρ / 4)]
  have hcre_pos : ∀ s t, |s| ≤ 2 * η → |t| ≤ 2 * η → 0 < (c (s, t)).re := fun s t hs ht =>
    hρ_pos (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt (lt_of_le_of_lt hs h2η_lt_ρ) (lt_of_le_of_lt ht h2η_lt_ρ))
  let θ0 : ℝ → ℝ → ℝ := fun s t => Complex.arg (c (s, t))
  let θ : ℝ → ℝ → ℝ := fun s t => θ0 (clampR (2 * η) s) (clampR (2 * η) t)
  have hθ_eq : ∀ s t, |s| ≤ 2 * η → |t| ≤ 2 * η → θ s t = θ0 s t := fun s t hs ht => by
    simp only [θ, clampR_eq_self hs, clampR_eq_self ht]
  have hθ_exp : ∀ s t, |s| ≤ 2 * η → |t| ≤ 2 * η →
      Complex.exp (Complex.I * (θ s t : ℂ)) = c (s, t) := fun s t hs ht => by
    rw [hθ_eq s t hs ht]
    have h := Complex.norm_mul_exp_arg_mul_I (c (s, t))
    rw [hc_norm s t, Complex.ofReal_one, one_mul, mul_comm] at h; exact h
  have hθ_cont : Continuous (fun p : ℝ × ℝ => θ p.1 p.2) := by
    have h0 : ContinuousOn (fun p : ℝ × ℝ => θ0 p.1 p.2)
        (Set.Icc (-(2 * η)) (2 * η) ×ˢ Set.Icc (-(2 * η)) (2 * η)) := by
      intro p hp
      refine (Complex.continuousAt_arg (Or.inl (hcre_pos p.1 p.2 (abs_le.mpr hp.1)
        (abs_le.mpr hp.2)))).comp_continuousWithinAt ((hc_cont.mono ?_) p hp)
      rintro q ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact h0.comp_continuous
      (((continuous_clampR (2 * η)).comp continuous_fst).prodMk
        ((continuous_clampR (2 * η)).comp continuous_snd))
      (fun p => ⟨clampR_mem_Icc (by linarith) p.1, clampR_mem_Icc (by linarith) p.2⟩)
  have hθ_bd : ∀ s t, |s| ≤ 2 * η → |t| ≤ 2 * η → |θ s t| < Real.pi / 2 := fun s t hs ht => by
    rw [hθ_eq s t hs ht]
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hcre_pos s t hs ht))
  have hcocycle : ∀ s t r, |s| ≤ η → |t| ≤ η → |r| ≤ η →
      θ s t + θ (s + t) r = θ s (t + r) + θ t r := by
    intro s t r hs ht hr
    have hst : |s + t| ≤ 2 * η := (abs_add_le s t).trans (by linarith)
    have htr : |t + r| ≤ 2 * η := (abs_add_le t r).trans (by linarith)
    have hassoc : (((u s * u t) * u r : unitary _) : H →L[ℂ] H) =
        ((u s * (u t * u r) : unitary _) : H →L[ℂ] H) := by rw [mul_assoc]
    have hL : (((u s * u t) * u r : unitary _) : H →L[ℂ] H) =
        (c (s, t) * c (s + t, r)) • (u (s + t + r) : H →L[ℂ] H) := by
      change ((u s * u t : unitary _) : H →L[ℂ] H) * (u r : H →L[ℂ] H) = _
      rw [hc_mul s t, smul_mul_assoc]
      change c (s, t) • ((u (s + t) * u r : unitary _) : H →L[ℂ] H) = _
      rw [hc_mul (s + t) r, smul_smul]
    have hR : ((u s * (u t * u r) : unitary _) : H →L[ℂ] H) =
        (c (s, t + r) * c (t, r)) • (u (s + t + r) : H →L[ℂ] H) := by
      change (u s : H →L[ℂ] H) * ((u t * u r : unitary _) : H →L[ℂ] H) = _
      rw [hc_mul t r, mul_smul_comm]
      change c (t, r) • ((u s * u (t + r) : unitary _) : H →L[ℂ] H) = _
      rw [hc_mul s (t + r), smul_smul, mul_comm, add_assoc]
    rw [hL, hR] at hassoc
    have hceq := smul_unitary_inj (u (s + t + r)) hassoc
    have hexp : Complex.exp (Complex.I * (((θ s t + θ (s + t) r) -
        (θ s (t + r) + θ t r) : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (((θ s t + θ (s + t) r) - (θ s (t + r) + θ t r) : ℝ) : ℂ) =
        (Complex.I * (θ s t : ℂ) + Complex.I * (θ (s + t) r : ℂ)) -
        (Complex.I * (θ s (t + r) : ℂ) + Complex.I * (θ t r : ℂ)) by push_cast; ring,
        Complex.exp_sub, Complex.exp_add, Complex.exp_add,
        hθ_exp s t (by linarith) (by linarith), hθ_exp (s + t) r hst (by linarith),
        hθ_exp s (t + r) (by linarith) htr, hθ_exp t r (by linarith) (by linarith),
        hceq, div_self (by
          intro h0; have := congrArg norm h0
          rw [norm_mul, hc_norm, hc_norm, norm_zero] at this; norm_num at this)]
    obtain ⟨n, hreal⟩ := (exp_I_mul_eq_one_iff_int _).mp hexp
    have b1 := abs_lt.mp (hθ_bd s t (by linarith) (by linarith))
    have b2 := abs_lt.mp (hθ_bd (s + t) r hst (by linarith))
    have b3 := abs_lt.mp (hθ_bd s (t + r) (by linarith) htr)
    have b4 := abs_lt.mp (hθ_bd t r (by linarith) (by linarith))
    have hlt : |(θ s t + θ (s + t) r) - (θ s (t + r) + θ t r)| < 2 * Real.pi :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hreal; linarith
    · have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      rw [hreal, abs_mul, abs_of_pos (show 0 < 2 * Real.pi by linarith [Real.pi_pos])] at hlt
      nlinarith [Real.pi_pos]
  obtain ⟨β, hβ0, hβ_cont, hθ_cob⟩ := local_cocycle_coboundary hη hθ_cont
    (fun r hr => by rw [hθ_eq 0 r (by simp [hη.le]) (by linarith)]; simp [θ0, hc_zero_l]) hcocycle
  let v (x : ℝ) : unitary (H →L[ℂ] H) := centralCircleHom H (circleExp (-β x)) * u x
  refine extend_local_unitary_hom (half_pos hη) ψ v
    (by simp [v, hβ0, circleExp_zero, hu0])
    (fun x => by simp only [v, map_mul, puProj_centralCircle, one_mul, hu_proj])
    (fun s t hs ht => by
      apply Subtype.ext
      simp only [v, centralCircle_mul_swap, ← circleExp_add, centralCircleHom_mul_coe,
        hc_mul s t, smul_smul, ← hθ_exp s t (by linarith) (by linarith), circleExp_coe,
        ← Complex.exp_add]
      congr 2; have hc := hθ_cob s t hs ht
      rw [show -β s + -β t = -(β s + β t) by ring]; push_cast; rw [hc]; push_cast; ring)
    (fun ξ => by
      have heq : (fun x => (v x : H →L[ℂ] H) ξ) =
          fun x => Complex.exp (Complex.I * ((-β x : ℝ) : ℂ)) • (u x : H →L[ℂ] H) ξ := funext fun x => by
        change ((centralCircleHom H (circleExp (-β x)) * u x : unitary _) : H →L[ℂ] H) ξ = _
        rw [centralCircleHom_mul_coe, ContinuousLinearMap.smul_apply, circleExp_coe]
      rw [heq]
      refine ContinuousOn.smul
        (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hβ_cont.neg)))
        ((hu_cont ξ).mono fun x ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩))

end BargmannLift

section CommutatorForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- Extract the unique alternating `ℝ`-bilinear commutator form `ω` from a ray-wise SOT-continuous
projective unitary representation `φ`. -/
lemma existsUnique_commutator_form (φ : Multiplicative V →* PU H)
    (hφ : IsRaySOTContinuous φ) :
    ∃! ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      IsAlternating ω ∧
      ∀ (f g : V) (u v : unitary (H →L[ℂ] H)),
        puProj H u = φ (Multiplicative.ofAdd f) →
        puProj H v = φ (Multiplicative.ofAdd g) →
        ((u * v : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
          Complex.exp (Complex.I * (ω f g : ℂ)) •
            ((v * u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  let _ : TopologicalSpace (PU H) := puSOT H
  obtain ⟨ξ₀, hξ₀⟩ := exists_unit_vec (H := H)
  choose rep hrep using fun f : V => puProj_surjective (H := H) (φ (Multiplicative.ofAdd f))
  let χ (f g : V) : ℂ :=
    inner ℂ ((rep g : H →L[ℂ] H) ((rep f : H →L[ℂ] H) ξ₀))
      ((rep f : H →L[ℂ] H) ((rep g : H →L[ℂ] H) ξ₀))
  have hχ_spec : ∀ (f g : V) (u v : unitary (H →L[ℂ] H)),
      puProj H u = φ (Multiplicative.ofAdd f) →
      puProj H v = φ (Multiplicative.ofAdd g) →
      ((u * v : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
        χ f g • ((v * u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
    intro f g u v hu hv
    have hp : puProj H (u * v) = puProj H (v * u) := by
      rw [map_mul, map_mul, hu, hv, ← map_mul φ, ← map_mul φ,
        mul_comm (Multiplicative.ofAdd f) (Multiplicative.ofAdd g)]
    rcases (puProj_eq_iff (u * v) (v * u)).mp hp with ⟨z, hz⟩
    have hz_eq : (z : ℂ) = inner ℂ ((v : H →L[ℂ] H) ((u : H →L[ℂ] H) ξ₀))
        ((u : H →L[ℂ] H) ((v : H →L[ℂ] H) ξ₀)) := by
      have hvec := congrArg (fun (T : unitary (H →L[ℂ] H)) => (T : H →L[ℂ] H) ξ₀) hz
      change (u : H →L[ℂ] H) ((v : H →L[ℂ] H) ξ₀) =
        (z : ℂ) • (v : H →L[ℂ] H) ((u : H →L[ℂ] H) ξ₀) at hvec
      rw [hvec, inner_smul_right, inner_self_eq_norm_sq_to_K, unitary_norm_map,
        unitary_norm_map, hξ₀]; simp
    have hinv : inner ℂ ((v : H →L[ℂ] H) ((u : H →L[ℂ] H) ξ₀))
        ((u : H →L[ℂ] H) ((v : H →L[ℂ] H) ξ₀)) = χ f g := by
      rcases (puProj_eq_iff u (rep f)).mp (hu.trans (hrep f).symm) with ⟨a, rfl⟩
      rcases (puProj_eq_iff v (rep g)).mp (hv.trans (hrep g).symm) with ⟨b, rfl⟩
      simp only [χ, centralCircleHom_mul_coe, ContinuousLinearMap.smul_apply, map_smul,
        inner_smul_left, inner_smul_right]
      linear_combination
        (inner ℂ ((rep g : H →L[ℂ] H) ((rep f : H →L[ℂ] H) ξ₀))
          ((rep f : H →L[ℂ] H) ((rep g : H →L[ℂ] H) ξ₀))) *
          ((circle_conj_mul b) + (starRingEnd ℂ (b : ℂ) * (b : ℂ)) * (circle_conj_mul a))
    rw [hz, centralCircleHom_mul_coe, hz_eq, hinv]
  have hχ_norm : ∀ f g, ‖χ f g‖ = 1 := fun f g => by
    have h := congrArg (fun T : H →L[ℂ] H => ‖T ξ₀‖)
      (hχ_spec f g (rep f) (rep g) (hrep f) (hrep g))
    simp only [ContinuousLinearMap.smul_apply, norm_smul, unitary_norm_map, hξ₀, mul_one] at h
    exact h.symm
  have hχ_add_l : ∀ f₁ f₂ g, χ (f₁ + f₂) g = χ f₁ g * χ f₂ g := by
    intro f₁ f₂ g
    have hL := hχ_spec (f₁ + f₂) g (rep f₁ * rep f₂) (rep g)
      (by rw [map_mul, hrep, hrep, ← map_mul φ]; rfl) (hrep g)
    have h1 := hχ_spec f₁ g (rep f₁) (rep g) (hrep f₁) (hrep g)
    have h2 := hχ_spec f₂ g (rep f₂) (rep g) (hrep f₂) (hrep g)
    have hR : (((rep f₁ * rep f₂) * rep g : unitary _) : H →L[ℂ] H) =
        (χ f₁ g * χ f₂ g) • ((rep g * (rep f₁ * rep f₂) : unitary _) : H →L[ℂ] H) := by
      calc (((rep f₁ * rep f₂) * rep g : unitary _) : H →L[ℂ] H)
          = (rep f₁ : H →L[ℂ] H) * ((rep f₂ * rep g : unitary _) : H →L[ℂ] H) := by simp [mul_assoc]
        _ = χ f₂ g • (((rep f₁ * rep g : unitary _) : H →L[ℂ] H) * (rep f₂ : H →L[ℂ] H)) := by
            rw [h2, mul_smul_comm]; simp [mul_assoc]
        _ = (χ f₁ g * χ f₂ g) • ((rep g * (rep f₁ * rep f₂) : unitary _) : H →L[ℂ] H) := by
            rw [h1, smul_mul_assoc, smul_smul, mul_comm]; simp [mul_assoc]
    exact smul_unitary_inj (rep g * (rep f₁ * rep f₂)) (hL.symm.trans hR)
  have hχ_swap : ∀ f g, χ g f = (χ f g)⁻¹ := fun f g => by
    have h1 := hχ_spec f g (rep f) (rep g) (hrep f) (hrep g)
    rw [hχ_spec g f (rep g) (rep f) (hrep g) (hrep f), smul_smul] at h1
    exact eq_inv_of_mul_eq_one_right ((smul_unitary_inj (rep f * rep g) (by simpa using h1)).symm)
  have hχ_cont_l : ∀ f g : V, Continuous (fun t : ℝ => χ (t • f) g) := by
    intro f g; let v := rep g
    obtain ⟨G, hG_cont, hG_eq⟩ := continuous_pu_desc (H := H)
      (F := fun u => inner ℂ ((v : H →L[ℂ] H) ((u : H →L[ℂ] H) ξ₀))
        ((u : H →L[ℂ] H) ((v : H →L[ℂ] H) ξ₀)))
      (fun z u => by
        simp only [centralCircleHom_mul_coe, ContinuousLinearMap.smul_apply, map_smul,
          inner_smul_left, inner_smul_right]
        linear_combination
          (inner ℂ ((v : H →L[ℂ] H) ((u : H →L[ℂ] H) ξ₀))
            ((u : H →L[ℂ] H) ((v : H →L[ℂ] H) ξ₀))) * circle_conj_mul z)
      (((v : H →L[ℂ] H).continuous.comp (continuous_usot_eval ξ₀)).inner
        (continuous_usot_eval ((v : H →L[ℂ] H) ξ₀)))
    have heq : (fun t : ℝ => χ (t • f) g) = fun t => G (φ (Multiplicative.ofAdd (t • f))) :=
      funext fun t => by rw [← hrep (t • f), hG_eq]
    rw [heq]; exact hG_cont.comp (hφ f)
  have hex : ∀ f g : V, ∃! c : ℝ,
      ∀ t : ℝ, χ (t • f) g = Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) :=
    fun f g => continuous_char_real (hχ_cont_l f g)
      (fun s t => by rw [add_smul, hχ_add_l]) (fun t => hχ_norm _ _)
  let ω0 (f g : V) : ℝ := (hex f g).choose
  have hω0_spec : ∀ f g t, χ (t • f) g = Complex.exp (Complex.I * ((ω0 f g * t : ℝ) : ℂ)) :=
    fun f g => (hex f g).choose_spec.1
  have hω0_uniq : ∀ f g c,
      (∀ t : ℝ, χ (t • f) g = Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))) → c = ω0 f g :=
    fun f g c hc => (hex f g).choose_spec.2 c hc
  have hω0_add_l : ∀ f₁ f₂ g, ω0 (f₁ + f₂) g = ω0 f₁ g + ω0 f₂ g := fun f₁ f₂ g =>
    (hω0_uniq _ _ _ fun t => by
      rw [smul_add, hχ_add_l, hω0_spec, hω0_spec, ← Complex.exp_add]; congr 1; push_cast; ring).symm
  have hω0_smul_l : ∀ (a : ℝ) (f g : V), ω0 (a • f) g = a * ω0 f g := fun a f g =>
    (hω0_uniq _ _ _ fun t => by rw [smul_smul, hω0_spec]; congr 1; push_cast; ring).symm
  have hχ_zsmul_l : ∀ (n : ℤ) (f g : V), χ (n • f) g = χ f g ^ n := by
    intro n f g
    have h0 : χ 0 g = 1 := by
      have h := hχ_add_l 0 0 g; rw [add_zero] at h
      exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hχ_norm 0 g]; norm_num))
        (by simpa using h.symm)
    have hneg : ∀ x, χ (-x) g = (χ x g)⁻¹ := fun x =>
      eq_inv_of_mul_eq_one_right (by rw [← hχ_add_l, add_neg_cancel, h0])
    have hnat : ∀ (k : ℕ), χ (k • f) g = χ f g ^ k := fun k => by
      induction k with
      | zero => simp [h0]
      | succ k ih => rw [add_smul, one_smul, hχ_add_l, ih, pow_succ]
    rcases n with k | k
    · simpa using hnat k
    · rw [negSucc_zsmul, hneg, hnat, zpow_negSucc]
  have hχ_zsmul_r : ∀ (n : ℤ) (f g : V), χ f (n • g) = χ f g ^ n := fun n f g => by
    rw [← inv_inv (χ f (n • g)), ← hχ_swap, hχ_zsmul_l, hχ_swap, inv_zpow, inv_inv]
  have hχ_rat_move : ∀ (q : ℚ) (f g : V), χ ((q : ℝ) • f) g = χ f ((q : ℝ) • g) := by
    intro q f g
    have hb_ne : ((q.den : ℤ) : ℝ) ≠ 0 := by simp [q.den_nz]
    have hq_eq : (q : ℝ) = ((q.num : ℤ) : ℝ) * (((q.den : ℤ) : ℝ)⁻¹) := by
      rw [q.cast_def, div_eq_mul_inv]; push_cast; rfl
    have hf : (q : ℝ) • f = q.num • ((((q.den : ℤ) : ℝ)⁻¹) • f) := by
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← hq_eq]
    have hg : (q : ℝ) • g = q.num • ((((q.den : ℤ) : ℝ)⁻¹) • g) := by
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← hq_eq]
    have hbase : χ ((((q.den : ℤ) : ℝ)⁻¹) • f) g = χ f ((((q.den : ℤ) : ℝ)⁻¹) • g) := by
      have h1 : χ ((((q.den : ℤ) : ℝ)⁻¹) • f) ((q.den : ℤ) • ((((q.den : ℤ) : ℝ)⁻¹) • g)) =
          χ ((q.den : ℤ) • ((((q.den : ℤ) : ℝ)⁻¹) • f)) ((((q.den : ℤ) : ℝ)⁻¹) • g) := by
        rw [hχ_zsmul_r, hχ_zsmul_l]
      rwa [← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_inv_cancel₀ hb_ne, one_smul,
        ← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_inv_cancel₀ hb_ne, one_smul] at h1
    rw [hf, hg, hχ_zsmul_l, hχ_zsmul_r, hbase]
  have hω0_anti : ∀ f g : V, ω0 g f = -ω0 f g := fun f g =>
    (hω0_uniq _ _ _ fun t => congrFun (Rat.denseRange_cast.equalizer (hχ_cont_l g f)
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
      (funext fun q => by
        simp only [Function.comp_apply, Pi.mul_apply, id_eq]
        rw [hχ_rat_move, hχ_swap, hω0_spec, ← Complex.exp_neg]; congr 1; push_cast; ring)) t).symm
  have hω0_alt : ∀ f : V, ω0 f f = 0 := fun f => by linarith [hω0_anti f f]
  have hω0_add_r : ∀ f g₁ g₂, ω0 f (g₁ + g₂) = ω0 f g₁ + ω0 f g₂ := fun f g₁ g₂ => by
    rw [hω0_anti (g₁ + g₂) f, hω0_add_l, hω0_anti g₁ f, hω0_anti g₂ f]; ring
  have hω0_smul_r : ∀ (a : ℝ) (f g : V), ω0 f (a • g) = a * ω0 f g := fun a f g => by
    rw [hω0_anti (a • g) f, hω0_smul_l, hω0_anti g f]; ring
  let ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ ω0 hω0_add_l hω0_smul_l hω0_add_r hω0_smul_r
  refine ⟨ω, ⟨hω0_alt, fun f g u v hu hv => ?_⟩, ?_⟩
  · have h1 := hω0_spec f g 1; simp only [one_smul, mul_one] at h1
    simpa [ω, h1] using hχ_spec f g u v hu hv
  · rintro ω' ⟨_, hω'⟩; ext f g; apply hω0_uniq; intro t
    have h1 := hω' (t • f) g (rep (t • f)) (rep g) (hrep _) (hrep _)
    have h2 := hχ_spec (t • f) g (rep (t • f)) (rep g) (hrep _) (hrep _)
    have heq := smul_unitary_inj (rep g * rep (t • f)) (h2.symm.trans h1)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm t] at heq
    exact heq

end CommutatorForm

section OrderedProduct

variable {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def ordProd (U : ι → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (L : List ι) (c : ι → ℝ) : unitary (H →L[ℂ] H) :=
  L.foldr (fun i acc => U i (Multiplicative.ofAdd (c i)) * acc) 1

def halfPhase (b : ι → V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : List ι → (ι → ℝ) → ℝ
  | [], _ => 0
  | i :: rest, c =>
      (1 / 2 : ℝ) * (rest.map (fun j => c i * c j * ω (b i) (b j))).sum + halfPhase b ω rest c

def swapPhase (b : ι → V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : List ι → (ι → ℝ) → (ι → ℝ) → ℝ
  | [], _, _ => 0
  | i :: rest, c, d =>
      -(rest.map (fun j => c j * d i * ω (b i) (b j))).sum + swapPhase b ω rest c d

def linComb (b : ι → V) : List ι → (ι → ℝ) → V
  | [], _ => 0
  | i :: rest, c => c i • b i + linComb b rest c

def wList (b : ι → V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (U : ι → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (L : List ι) (c : ι → ℝ) : unitary (H →L[ℂ] H) :=
  centralCircleHom H (circleExp (-halfPhase b ω L c)) * ordProd U L c

lemma list_map_sum_filter {α : Type*} (L : List α) (f : α → ℝ) (p : α → Bool)
    (h : ∀ x ∈ L, p x = false → f x = 0) :
    ((L.filter p).map f).sum = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons x rest ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons, h x List.mem_cons_self hp, zero_add]; exact ih'
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.sum_cons, ih']

lemma wList_filter (b : ι → V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (U : ι → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (L : List ι) (c : ι → ℝ) (p : ι → Bool)
    (h : ∀ i ∈ L, p i = false → c i = 0) :
    wList b ω U (L.filter p) c = wList b ω U L c := by
  have ho : ordProd U (L.filter p) c = ordProd U L c := by
    induction L with
    | nil => rfl
    | cons i rest ih =>
      have ih' := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
      cases hp : p i
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
        change ordProd U (rest.filter p) c = U i (Multiplicative.ofAdd (c i)) * ordProd U rest c
        rw [h i List.mem_cons_self hp, show Multiplicative.ofAdd (0 : ℝ) = 1 from rfl,
          map_one, one_mul, ih']
      · simp only [List.filter_cons, hp, ↓reduceIte]
        change U i _ * ordProd U (rest.filter p) c = U i _ * ordProd U rest c; rw [ih']
  have hh : halfPhase b ω (L.filter p) c = halfPhase b ω L c := by
    clear ho
    induction L with
    | nil => rfl
    | cons i rest ih =>
      have ih' := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
      cases hp : p i
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, halfPhase,
          h i List.mem_cons_self hp, zero_mul, List.map_const', List.sum_replicate,
          nsmul_zero, mul_zero, zero_add]; exact ih'
      · simp only [List.filter_cons, hp, ↓reduceIte, halfPhase]
        rw [ih', list_map_sum_filter rest _ p fun j hj hpj => by
          rw [h j (List.mem_cons_of_mem i hj) hpj]; ring]
  simp only [wList, ho, hh]

lemma ordProd_mul_single (b : ι → V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hanti : ∀ x y, ω y x = -ω x y)
    (U : ι → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (hcomm : ∀ i j x y,
      U i (Multiplicative.ofAdd x) * U j (Multiplicative.ofAdd y) =
        centralCircleHom H (circleExp (x * y * ω (b i) (b j))) *
          (U j (Multiplicative.ofAdd y) * U i (Multiplicative.ofAdd x)))
    (L : List ι) (c : ι → ℝ) (i : ι) (y : ℝ) :
    ordProd U L c * U i (Multiplicative.ofAdd y) =
      centralCircleHom H (circleExp (-(L.map (fun j => c j * y * ω (b i) (b j))).sum)) *
        (U i (Multiplicative.ofAdd y) * ordProd U L c) := by
  induction L with
  | nil => simp [ordProd, circleExp_zero]
  | cons j rest ih =>
    change (U j (Multiplicative.ofAdd (c j)) * ordProd U rest c) * U i (Multiplicative.ofAdd y) = _
    calc (U j (Multiplicative.ofAdd (c j)) * ordProd U rest c) * U i (Multiplicative.ofAdd y)
        = U j (Multiplicative.ofAdd (c j)) * (ordProd U rest c * U i (Multiplicative.ofAdd y)) :=
          mul_assoc _ _ _
      _ = centralCircleHom H (circleExp (-(rest.map (fun k => c k * y * ω (b i) (b k))).sum)) *
            ((U j (Multiplicative.ofAdd (c j)) * U i (Multiplicative.ofAdd y)) * ordProd U rest c) := by
          rw [ih, unitary_mul_centralCircle_l, ← mul_assoc (U j _)]
      _ = centralCircleHom H (circleExp (-(rest.map (fun k => c k * y * ω (b i) (b k))).sum +
            c j * y * ω (b j) (b i))) *
            (U i (Multiplicative.ofAdd y) * (U j (Multiplicative.ofAdd (c j)) * ordProd U rest c)) := by
          rw [hcomm j i (c j) y, mul_assoc (centralCircleHom H _), centralCircle_mul_assoc_l,
            ← circleExp_add, mul_assoc (U i _)]
      _ = centralCircleHom H (circleExp (-((j :: rest).map (fun k => c k * y * ω (b i) (b k))).sum)) *
            (U i (Multiplicative.ofAdd y) * ordProd U (j :: rest) c) := by
          congr 2; congr 1
          simp only [List.map_cons, List.sum_cons, hanti (b i) (b j)]; ring

lemma ordProd_mul (b : ι → V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hanti : ∀ x y, ω y x = -ω x y)
    (U : ι → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (hcomm : ∀ i j x y,
      U i (Multiplicative.ofAdd x) * U j (Multiplicative.ofAdd y) =
        centralCircleHom H (circleExp (x * y * ω (b i) (b j))) *
          (U j (Multiplicative.ofAdd y) * U i (Multiplicative.ofAdd x)))
    (L : List ι) (c d : ι → ℝ) :
    ordProd U L c * ordProd U L d =
      centralCircleHom H (circleExp (swapPhase b ω L c d)) * ordProd U L (c + d) := by
  induction L with
  | nil => simp [ordProd, swapPhase, circleExp_zero]
  | cons i rest ih =>
    change (U i (Multiplicative.ofAdd (c i)) * ordProd U rest c) *
      (U i (Multiplicative.ofAdd (d i)) * ordProd U rest d) = _
    calc (U i (Multiplicative.ofAdd (c i)) * ordProd U rest c) *
            (U i (Multiplicative.ofAdd (d i)) * ordProd U rest d)
        = U i (Multiplicative.ofAdd (c i)) *
            ((ordProd U rest c * U i (Multiplicative.ofAdd (d i))) * ordProd U rest d) := by
          simp only [mul_assoc]
      _ = centralCircleHom H (circleExp (-(rest.map (fun j => c j * d i * ω (b i) (b j))).sum)) *
            (U i (Multiplicative.ofAdd ((c + d) i)) * (ordProd U rest c * ordProd U rest d)) := by
          rw [ordProd_mul_single b ω hanti U hcomm, mul_assoc (centralCircleHom H _),
            unitary_mul_centralCircle_l, mul_assoc (U i (Multiplicative.ofAdd (d i))),
            ← mul_assoc (U i (Multiplicative.ofAdd (c i))), ← map_mul]; rfl
      _ = centralCircleHom H (circleExp (swapPhase b ω (i :: rest) c d)) *
            ordProd U (i :: rest) (c + d) := by
          rw [ih, unitary_mul_centralCircle_l, centralCircle_mul_assoc_l, ← circleExp_add]; rfl

lemma ω_linComb_right (b : ι → V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) (L : List ι) (d : ι → ℝ) :
    ω x (linComb b L d) = (L.map (fun j => d j * ω x (b j))).sum := by
  induction L with
  | nil => simp [linComb]
  | cons j rest ih => simp [linComb, map_add, map_smul, ih]

lemma ω_linComb_left (b : ι → V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : List ι) (c : ι → ℝ) (y : V) :
    ω (linComb b L c) y = (L.map (fun j => c j * ω (b j) y)).sum := by
  induction L with
  | nil => simp [linComb]
  | cons j rest ih => simp [linComb, map_add, map_smul, ih]

lemma phase_identity (b : ι → V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (halt : IsAlternating ω) (hanti : ∀ x y, ω y x = -ω x y)
    (L : List ι) (c d : ι → ℝ) :
    -halfPhase b ω L c - halfPhase b ω L d + swapPhase b ω L c d =
      ω (linComb b L c) (linComb b L d) / 2 - halfPhase b ω L (c + d) := by
  induction L with
  | nil => simp [halfPhase, swapPhase, linComb]
  | cons i rest ih =>
    have hω_exp : ω (linComb b (i :: rest) c) (linComb b (i :: rest) d) =
        c i * (rest.map (fun j => d j * ω (b i) (b j))).sum +
        d i * (rest.map (fun j => c j * ω (b j) (b i))).sum +
        ω (linComb b rest c) (linComb b rest d) := by
      simp only [linComb, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, halt (b i), mul_zero, zero_add]
      rw [ω_linComb_right, ω_linComb_left]; ring
    have hsum :
        -(1 / 2 : ℝ) * (rest.map (fun j => c i * c j * ω (b i) (b j))).sum -
        (1 / 2 : ℝ) * (rest.map (fun j => d i * d j * ω (b i) (b j))).sum -
        (rest.map (fun j => c j * d i * ω (b i) (b j))).sum =
        (c i * (rest.map (fun j => d j * ω (b i) (b j))).sum +
          d i * (rest.map (fun j => c j * ω (b j) (b i))).sum) / 2 -
        (1 / 2 : ℝ) * (rest.map (fun j => (c i + d i) * (c j + d j) * ω (b i) (b j))).sum := by
      clear ih hω_exp
      induction rest with
      | nil => simp
      | cons j r ih2 =>
        simp only [List.map_cons, List.sum_cons, hanti (b i) (b j)] at ih2 ⊢; linarith
    simp only [halfPhase, swapPhase, Pi.add_apply]
    linarith [ih, hω_exp, hsum]

lemma wList_mul (b : ι → V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (halt : IsAlternating ω) (hanti : ∀ x y, ω y x = -ω x y)
    (U : ι → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (hcomm : ∀ i j x y,
      U i (Multiplicative.ofAdd x) * U j (Multiplicative.ofAdd y) =
        centralCircleHom H (circleExp (x * y * ω (b i) (b j))) *
          (U j (Multiplicative.ofAdd y) * U i (Multiplicative.ofAdd x)))
    (L : List ι) (c d : ι → ℝ) :
    ((wList b ω U L c * wList b ω U L d : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
      Complex.exp (Complex.I * ((ω (linComb b L c) (linComb b L d) / 2 : ℝ) : ℂ)) •
        (wList b ω U L (c + d) : H →L[ℂ] H) := by
  have h1 : wList b ω U L c * wList b ω U L d =
      centralCircleHom H (circleExp (-halfPhase b ω L c - halfPhase b ω L d +
        swapPhase b ω L c d)) * ordProd U L (c + d) := by
    simp only [wList]
    rw [centralCircle_mul_swap, ordProd_mul b ω hanti U hcomm, centralCircle_mul_assoc_l,
      ← circleExp_add, ← circleExp_add]
    exact congrArg (fun r => centralCircleHom H (circleExp r) * ordProd U L (c + d)) (by ring)
  rw [h1, phase_identity b ω halt hanti L c d]
  simp only [wList, centralCircleHom_mul_coe, smul_smul, circleExp_coe, ← Complex.exp_add]
  have hex : Complex.I * ((ω (linComb b L c) (linComb b L d) / 2 -
      halfPhase b ω L (c + d) : ℝ) : ℂ) =
      Complex.I * ((ω (linComb b L c) (linComb b L d) / 2 : ℝ) : ℂ) +
      Complex.I * ((-halfPhase b ω L (c + d) : ℝ) : ℂ) := by push_cast; ring
  rw [hex]

lemma puProj_wList (b : ι → V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (U : ι → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (φ : Multiplicative V →* PU H)
    (hU_proj : ∀ i t, puProj H (U i (Multiplicative.ofAdd t)) =
      φ (Multiplicative.ofAdd (t • b i)))
    (L : List ι) (c : ι → ℝ) :
    puProj H (wList b ω U L c) = φ (Multiplicative.ofAdd (linComb b L c)) := by
  simp only [wList, map_mul, puProj_centralCircle, one_mul]
  induction L with
  | nil => simp [ordProd, linComb]
  | cons i rest ih =>
    change puProj H (U i (Multiplicative.ofAdd (c i)) * ordProd U rest c) =
      φ (Multiplicative.ofAdd (c i • b i + linComb b rest c))
    rw [map_mul, hU_proj, ih, ← map_mul φ]; rfl

lemma continuous_wList {α : Type*} [TopologicalSpace α]
    (b : ι → V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (U : ι → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (hU_cont : ∀ i ξ, Continuous (fun t : ℝ => (U i (Multiplicative.ofAdd t) : H →L[ℂ] H) ξ))
    (L : List ι) (c : α → ι → ℝ) (hc : ∀ i, Continuous (fun a => c a i)) (ξ : H) :
    Continuous (fun a => (wList b ω U L (c a) : H →L[ℂ] H) ξ) := by
  have hphase : Continuous (fun a => halfPhase b ω L (c a)) := by
    induction L with
    | nil => exact continuous_const
    | cons i rest ih =>
      refine (continuous_const.mul ?_).add ih
      clear ih
      induction rest with
      | nil => exact continuous_const
      | cons j r ihr =>
        exact (((hc i).mul (hc j)).mul continuous_const).add ihr
  have hord : ∀ ζ, Continuous (fun a => (ordProd U L (c a) : H →L[ℂ] H) ζ) := by
    clear hphase
    induction L with
    | nil => intro ζ; exact continuous_const
    | cons i rest ih =>
      intro ζ
      exact continuous_unitary_apply_gen
        (A := fun a => U i (Multiplicative.ofAdd (c a i)))
        (v := fun a => (ordProd U rest (c a) : H →L[ℂ] H) ζ)
        (fun η => (hU_cont i η).comp (hc i)) (ih ζ)
  have heq : (fun a => (wList b ω U L (c a) : H →L[ℂ] H) ξ) =
      fun a => Complex.exp (Complex.I * ((-halfPhase b ω L (c a) : ℝ) : ℂ)) •
        (ordProd U L (c a) : H →L[ℂ] H) ξ := funext fun a => by
    change ((centralCircleHom H (circleExp (-halfPhase b ω L (c a))) *
      ordProd U L (c a) : unitary _) : H →L[ℂ] H) ξ = _
    rw [centralCircleHom_mul_coe, ContinuousLinearMap.smul_apply, circleExp_coe]
  rw [heq]
  exact (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp hphase.neg))).smul (hord ξ)

lemma isWeylLift_of_mul_and_zero {φ : Multiplicative V →* PU H} {ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {W : V → unitary (H →L[ℂ] H)}
    (halt : IsAlternating ω)
    (hlift : ∀ f, puProj H (W f) = φ (Multiplicative.ofAdd f))
    (h0 : W 0 = 1)
    (hmul : ∀ f g, ((W f * W g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
      Complex.exp (Complex.I * ((ω f g / 2 : ℝ) : ℂ)) • (W (f + g) : H →L[ℂ] H)) :
    IsWeylLift φ ω W := by
  have hanti : ∀ x y, ω y x = -ω x y := fun x y => by
    have := halt (x + y); simp only [map_add, LinearMap.add_apply, halt x, halt y] at this; linarith
  refine ⟨hlift, fun f => ?_, hmul, fun f g => ?_⟩
  · have h := hmul f (-f)
    rw [map_neg, halt f, neg_zero, add_neg_cancel, h0] at h
    simp only [zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at h
    have hu : W f * W (-f) = 1 := Subtype.ext h
    have hstar : star (W f) * W f = 1 := Subtype.ext (W f).2.1
    calc W (-f) = (star (W f) * W f) * W (-f) := by rw [hstar, one_mul]
      _ = star (W f) * (W f * W (-f)) := mul_assoc _ _ _
      _ = star (W f) := by rw [hu, mul_one]
  · rw [hmul f g, hmul g f, add_comm g f, smul_smul, ← Complex.exp_add]
    congr 2; rw [hanti f g]; push_cast; ring

lemma linComb_eq_sum_of_nodup [DecidableEq ι] (b : ι → V) (L : List ι) (hL : L.Nodup) (c : ι → ℝ) :
    linComb b L c = ∑ i ∈ L.toFinset, c i • b i := by
  induction L with
  | nil => simp [linComb]
  | cons i rest ih =>
    rw [List.nodup_cons] at hL
    have hni : i ∉ rest.toFinset := by simpa only [List.mem_toFinset] using hL.1
    rw [linComb, List.toFinset_cons, Finset.sum_insert hni, ih hL.2]

end OrderedProduct

section MainParts

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

lemma lift_basis_rays {ι : Type*} (b : ι → V) (φ : Multiplicative V →* PU H)
    (hφ : IsRaySOTContinuous φ) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hω_comm : ∀ (f g : V) (u v : unitary (H →L[ℂ] H)),
      puProj H u = φ (Multiplicative.ofAdd f) → puProj H v = φ (Multiplicative.ofAdd g) →
      ((u * v : unitary _) : H →L[ℂ] H) =
        Complex.exp (Complex.I * (ω f g : ℂ)) • ((v * u : unitary _) : H →L[ℂ] H)) :
    ∃ U : ι → Multiplicative ℝ →* unitary (H →L[ℂ] H),
      (∀ i t, puProj H (U i (Multiplicative.ofAdd t)) = φ (Multiplicative.ofAdd (t • b i))) ∧
      (∀ i ξ, Continuous (fun t : ℝ => (U i (Multiplicative.ofAdd t) : H →L[ℂ] H) ξ)) ∧
      (∀ i j x y, U i (Multiplicative.ofAdd x) * U j (Multiplicative.ofAdd y) =
        centralCircleHom H (circleExp (x * y * ω (b i) (b j))) *
          (U j (Multiplicative.ofAdd y) * U i (Multiplicative.ofAdd x))) := by
  have hray : ∀ i : ι, ∃ U : Multiplicative ℝ →* unitary (H →L[ℂ] H),
      (∀ t : ℝ, puProj H (U (Multiplicative.ofAdd t)) = φ (Multiplicative.ofAdd (t • b i))) ∧
      ∀ ξ : H, Continuous (fun t : ℝ => (U (Multiplicative.ofAdd t) : H →L[ℂ] H) ξ) := by
    intro i
    let rayHom : Multiplicative ℝ →* PU H :=
      { toFun := fun x => φ (Multiplicative.ofAdd (Multiplicative.toAdd x • b i))
        map_one' := by change φ (Multiplicative.ofAdd ((0 : ℝ) • b i)) = 1; simp
        map_mul' := fun x y => by
          change φ (Multiplicative.ofAdd ((Multiplicative.toAdd x + Multiplicative.toAdd y) • b i)) =
            φ (Multiplicative.ofAdd (Multiplicative.toAdd x • b i)) *
            φ (Multiplicative.ofAdd (Multiplicative.toAdd y • b i))
          rw [add_smul, ← map_mul φ]; rfl }
    obtain ⟨U, hUp, hUc⟩ := exists_sotContinuous_lift_real rayHom (hφ (b i))
    exact ⟨U, fun t => hUp (Multiplicative.ofAdd t), hUc⟩
  choose U hUp hUc using hray
  refine ⟨U, hUp, hUc, fun i j x y => ?_⟩
  apply Subtype.ext
  rw [centralCircleHom_mul_coe, circleExp_coe]
  have h := hω_comm (x • b i) (y • b j)
    (U i (Multiplicative.ofAdd x)) (U j (Multiplicative.ofAdd y)) (hUp i x) (hUp j y)
  have hω_xy : ω (x • b i) (y • b j) = x * y * ω (b i) (b j) := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  rw [hω_xy] at h; exact h

omit [Nontrivial H] in
lemma weyl_lift_comm_of_proj {φ : Multiplicative V →* PU H} {ω' : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {W' : V → unitary (H →L[ℂ] H)} (hW' : IsWeylLift φ ω' W')
    (f g : V) (u v : unitary (H →L[ℂ] H))
    (hu : puProj H u = φ (Multiplicative.ofAdd f))
    (hv : puProj H v = φ (Multiplicative.ofAdd g)) :
    ((u * v : unitary _) : H →L[ℂ] H) =
      Complex.exp (Complex.I * (ω' f g : ℂ)) • ((v * u : unitary _) : H →L[ℂ] H) := by
  rcases (puProj_eq_iff u (W' f)).mp (hu.trans (hW'.1 f).symm) with ⟨zf, rfl⟩
  rcases (puProj_eq_iff v (W' g)).mp (hv.trans (hW'.1 g).symm) with ⟨zg, rfl⟩
  rw [centralCircle_mul_swap, centralCircle_mul_swap, mul_comm zg zf,
    centralCircleHom_mul_coe, centralCircleHom_mul_coe, hW'.2.2.2 f g,
    smul_smul, smul_smul, mul_comm ((zf * zg : Circle) : ℂ)]

lemma part2_general (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) :
    ∃! ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      IsAlternating ω ∧
      ∃ W : V → unitary (H →L[ℂ] H),
        IsWeylLift φ ω W ∧
        ∀ (f : V) (ξ : H), Continuous (fun t : ℝ => (W (t • f) : H →L[ℂ] H) ξ) := by
  obtain ⟨ω, ⟨halt, hω_comm⟩, hω_uniq⟩ := existsUnique_commutator_form φ hφ
  have hanti : ∀ x y, ω y x = -ω x y := fun x y => by
    have := halt (x + y); simp only [map_add, LinearMap.add_apply, halt x, halt y] at this; linarith
  let b := Module.Basis.ofVectorSpace ℝ V
  let ι := Module.Basis.ofVectorSpaceIndex ℝ V
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨U, hUp, hUc, hUcomm⟩ := lift_basis_rays b φ hφ ω hω_comm
  let W : V → unitary (H →L[ℂ] H) :=
    fun f => wList b ω U ((b.repr f).support.sort (· ≤ ·)) (b.repr f)
  have hW_sup : ∀ (f : V) (s : Finset ι), (b.repr f).support ⊆ s →
      W f = wList b ω U (s.sort (· ≤ ·)) (b.repr f) := by
    intro f s hs
    have hfilt : (s.sort (· ≤ ·)).filter (fun i => decide (i ∈ (b.repr f).support)) =
        (b.repr f).support.sort (· ≤ ·) :=
      ((List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _)
        (Finset.sort_nodup _ _)).mpr fun i => by
          simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq,
            and_iff_right_iff_imp]; exact fun hi => hs hi).eq_of_pairwise
        (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        ((Finset.pairwise_sort s (· ≤ ·)).filter _)
        (Finset.pairwise_sort (b.repr f).support (· ≤ ·))
    symm
    rw [← wList_filter b ω U (s.sort (· ≤ ·)) (b.repr f)
        (fun i => decide (i ∈ (b.repr f).support))
        (fun i _ hi => by simpa [Finsupp.mem_support_iff] using hi), hfilt]
  have hlin_sup : ∀ (f : V) (s : Finset ι), (b.repr f).support ⊆ s →
      linComb b (s.sort (· ≤ ·)) (b.repr f) = f := fun f s hs => by
    rw [linComb_eq_sum_of_nodup b _ (Finset.sort_nodup _ _)]
    have hto : (s.sort (· ≤ ·)).toFinset = s := by ext i; simp
    rw [hto, ← Finset.sum_subset hs fun i _ hi => by
      simp only [Finsupp.mem_support_iff, not_not] at hi; rw [hi, zero_smul]]
    exact b.linearCombination_repr f
  refine ⟨ω, ⟨halt, W, isWeylLift_of_mul_and_zero halt
    (fun f => by rw [puProj_wList b ω U φ hUp, hlin_sup f _ (Finset.Subset.refl _)])
    (by simp [W, wList, halfPhase, ordProd, circleExp_zero])
    (fun f g => by
      let s := (b.repr f).support ∪ (b.repr g).support
      rw [hW_sup f s Finset.subset_union_left, hW_sup g s Finset.subset_union_right,
        hW_sup (f + g) s (by rw [map_add]; exact Finsupp.support_add),
        wList_mul b ω halt hanti U hUcomm, hlin_sup f s Finset.subset_union_left,
        hlin_sup g s Finset.subset_union_right]
      congr 2; ext i; simp [map_add]),
    fun f ξ => by
      have heq : (fun t : ℝ => (W (t • f) : H →L[ℂ] H) ξ) =
          fun t => (wList b ω U ((b.repr f).support.sort (· ≤ ·))
            (fun i => t * b.repr f i) : H →L[ℂ] H) ξ := funext fun t => by
        rw [hW_sup (t • f) (b.repr f).support (by rw [map_smul]; exact Finsupp.support_smul)]
        have hc : (⇑(b.repr (t • f)) : ι → ℝ) = fun i => t * b.repr f i := by
          ext i; simp [map_smul]
        rw [hc]
      rw [heq]
      exact continuous_wList b ω U hUc _ _ (fun _ => continuous_id.mul continuous_const) ξ⟩,
    fun ω' ⟨halt', _, hW', _⟩ => hω_uniq ω' ⟨halt', weyl_lift_comm_of_proj hW'⟩⟩

lemma part3_finDim {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    (φ : Multiplicative V' →* PU H) (hφ : IsRaySOTContinuous φ) :
    ∃! ω : V' →ₗ[ℝ] V' →ₗ[ℝ] ℝ,
      IsAlternating ω ∧
      ∃ W : V' → unitary (H →L[ℂ] H),
        IsWeylLift φ ω W ∧
        ∀ ξ : H, Continuous (fun f : V' => (W f : H →L[ℂ] H) ξ) := by
  obtain ⟨ω, ⟨halt, hω_comm⟩, hω_uniq⟩ := existsUnique_commutator_form φ hφ
  have hanti : ∀ x y, ω y x = -ω x y := fun x y => by
    have := halt (x + y); simp only [map_add, LinearMap.add_apply, halt x, halt y] at this; linarith
  let n := Module.finrank ℝ V'
  let b : Module.Basis (Fin n) ℝ V' := Module.finBasis ℝ V'
  obtain ⟨U, hUp, hUc, hUcomm⟩ := lift_basis_rays b φ hφ ω hω_comm
  let L_all : List (Fin n) := List.finRange n
  let W : V' → unitary (H →L[ℂ] H) := fun f => wList b ω U L_all (b.repr f)
  have hlin_all : ∀ f : V', linComb b L_all (b.repr f) = f := fun f => by
    rw [linComb_eq_sum_of_nodup b L_all (List.nodup_finRange n),
      show L_all.toFinset = Finset.univ by ext i; simp [L_all]]
    exact b.sum_repr f
  refine ⟨ω, ⟨halt, W, isWeylLift_of_mul_and_zero halt
    (fun f => by rw [puProj_wList b ω U φ hUp, hlin_all])
    (by
      change wList b ω U L_all (b.repr 0) = 1
      rw [← wList_filter b ω U L_all (b.repr 0) (fun _ => false) (fun _ _ _ => by simp)]
      simp [wList, halfPhase, ordProd, circleExp_zero])
    (fun f g => by
      change ((wList b ω U L_all (b.repr f) * wList b ω U L_all (b.repr g) : unitary _) :
        H →L[ℂ] H) = _
      rw [wList_mul b ω halt hanti U hUcomm, hlin_all f, hlin_all g]
      have hadd : (⇑(b.repr f) + ⇑(b.repr g) : Fin n → ℝ) = ⇑(b.repr (f + g)) := by
        ext i; simp [map_add]
      rw [hadd]),
    fun ξ => continuous_wList b ω U hUc L_all (fun f i => b.repr f i)
      (fun i => (b.coord i).continuous_of_finiteDimensional) ξ⟩,
    fun ω' ⟨halt', _, hW', _⟩ => hω_uniq ω' ⟨halt', weyl_lift_comm_of_proj hW'⟩⟩

end MainParts

end

end OMA.Proof_mo_357575

theorem OMA.solution : type_of% @OMA.S_mo_357575.main := by
  refine ⟨OMA.Proof_mo_357575.part1_counterexample, ?_, ?_⟩
  · intro V _ _ H _ _ _ _ φ hφ
    exact OMA.Proof_mo_357575.part2_general φ hφ
  · intro V _ _ _ H _ _ _ _ φ hφ
    exact OMA.Proof_mo_357575.part3_finDim φ hφ
