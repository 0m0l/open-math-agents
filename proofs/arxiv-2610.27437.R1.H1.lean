import OMAReductions.R_arxiv_2610_27437_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `arxiv-2610.27437.R1.H1` (The `n = 2` CAT(0) Completed Braid Space)

We prove that for `n = 2`, the completion of any simply connected, locally isometric,
length-metric covering space `X` of `Configuration 2` satisfies `HasNonpositiveCurvature`.

Method:
1. Unitary coordinates `(z₀, z₁) ↦ ((z₀ + z₁)/√2, (z₀ - z₁)/√2)` identify
   `Configuration 2` isometrically with the ℓ² product `ℂ ×₂ (ℂ \ {0})`.
2. We construct the explicit infinite flat cone `ClosedCone` (`Cone_∞`) with metric
   `d((r₁, θ₁), (r₂, θ₂)) = √(r₁² + r₂² - 2 r₁ r₂ cos(min(|θ₁ - θ₂|, π)))`,
   prove it is a complete CAT(0) metric space, and let `OpenCone := {p : ClosedCone // p ≠ apex}`.
3. We prove `M2 := ℂ ×₂ OpenCone` is a simply connected, locally isometric, length-metric
   universal cover of `Configuration 2`, hence `X ≃ᵢ M2`, so
   `UniformSpace.Completion X ≃ᵢ ℂ ×₂ ClosedCone`, which satisfies `HasNonpositiveCurvature`.
-/

namespace Braid2

open Filter Topology
open scoped Topology ENNReal

open OMA.S_arxiv_2610_27437
open OMA.R_arxiv_2610_27437_R1

/-! ### Section 1: ℓ² product of metric spaces -/

structure L2Prod (A B : Type) where
  fst : A
  snd : B

lemma L2Prod.ext {A B : Type} {p q : L2Prod A B} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) :
    p = q := by
  cases p; cases q; congr

lemma l2_triangle_aux {a b c d : ℝ} :
    Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤
      Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  have h1 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have h2 : 0 ≤ c ^ 2 + d ^ 2 := by positivity
  have hcs : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_mul h1]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (a * d - b * c)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hs1 : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt h1
  have hs2 : Real.sqrt (c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt h2
  nlinarith

noncomputable instance instMetricSpaceL2Prod (A B : Type) [MetricSpace A] [MetricSpace B] :
    MetricSpace (L2Prod A B) where
  dist p q := Real.sqrt (dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2)
  dist_self p := by simp
  dist_comm p q := by simp [dist_comm]
  dist_triangle p r q := by
    have h1 : dist p.fst q.fst ≤ dist p.fst r.fst + dist r.fst q.fst := dist_triangle _ _ _
    have h2 : dist p.snd q.snd ≤ dist p.snd r.snd + dist r.snd q.snd := dist_triangle _ _ _
    have hle : dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 ≤
        (dist p.fst r.fst + dist r.fst q.fst) ^ 2 +
          (dist p.snd r.snd + dist r.snd q.snd) ^ 2 := by
      nlinarith [dist_nonneg (x := p.fst) (y := q.fst), dist_nonneg (x := p.snd) (y := q.snd)]
    exact (Real.sqrt_le_sqrt hle).trans l2_triangle_aux
  eq_of_dist_eq_zero := by
    intro p q h
    have hnn : 0 ≤ dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 := by positivity
    have h0 : dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 = 0 :=
      (Real.sqrt_eq_zero hnn).mp h
    have h1 : dist p.fst q.fst = 0 := by nlinarith [sq_nonneg (dist p.fst q.fst), sq_nonneg (dist p.snd q.snd)]
    have h2 : dist p.snd q.snd = 0 := by nlinarith [sq_nonneg (dist p.fst q.fst), sq_nonneg (dist p.snd q.snd)]
    exact L2Prod.ext (dist_eq_zero.mp h1) (dist_eq_zero.mp h2)

lemma L2Prod.dist_eq {A B : Type} [MetricSpace A] [MetricSpace B] (p q : L2Prod A B) :
    dist p q = Real.sqrt (dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) := rfl

lemma L2Prod.dist_sq {A B : Type} [MetricSpace A] [MetricSpace B] (p q : L2Prod A B) :
    dist p q ^ 2 = dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma L2Prod.dist_fst_le {A B : Type} [MetricSpace A] [MetricSpace B] (p q : L2Prod A B) :
    dist p.fst q.fst ≤ dist p q := by
  rw [L2Prod.dist_eq]
  exact (Real.sqrt_sq dist_nonneg).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg (dist p.snd q.snd)]))

lemma L2Prod.dist_snd_le {A B : Type} [MetricSpace A] [MetricSpace B] (p q : L2Prod A B) :
    dist p.snd q.snd ≤ dist p q := by
  rw [L2Prod.dist_eq]
  exact (Real.sqrt_sq dist_nonneg).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg (dist p.fst q.fst)]))

lemma L2Prod.dist_le_add {A B : Type} [MetricSpace A] [MetricSpace B] (p q : L2Prod A B) :
    dist p q ≤ dist p.fst q.fst + dist p.snd q.snd := by
  rw [L2Prod.dist_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (dist_nonneg (x := p.fst) (y := q.fst))
    (dist_nonneg (x := p.snd) (y := q.snd))]

noncomputable def L2Prod.homeomorphProd (A B : Type) [MetricSpace A] [MetricSpace B] :
    L2Prod A B ≃ₜ A × B where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun p q => ?_).continuous
    simp only [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact max_le (L2Prod.dist_fst_le p q) (L2Prod.dist_snd_le p q)
  continuous_invFun := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
    have h := L2Prod.dist_le_add (⟨p.1, p.2⟩ : L2Prod A B) ⟨q.1, q.2⟩
    have h1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have h2 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    norm_num
    linarith

instance instCompleteSpaceL2Prod (A B : Type) [MetricSpace A] [MetricSpace B]
    [CompleteSpace A] [CompleteSpace B] : CompleteSpace (L2Prod A B) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hf : CauchySeq (fun n => (u n).fst) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun p q => by
      simpa using L2Prod.dist_fst_le p q).uniformContinuous.comp_cauchySeq hu
  have hs : CauchySeq (fun n => (u n).snd) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun p q => by
      simpa using L2Prod.dist_snd_le p q).uniformContinuous.comp_cauchySeq hu
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hf
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hs
  refine ⟨⟨a, b⟩, ?_⟩
  have hprod : Tendsto (fun n => ((u n).fst, (u n).snd)) atTop (𝓝 (a, b)) :=
    ha.prodMk_nhds hb
  exact ((L2Prod.homeomorphProd A B).symm.continuous.tendsto (a, b)).comp hprod

/-! ### Section 2: The infinite flat cone `ClosedCone` (`Cone_∞`) -/

inductive ClosedCone : Type
  | apex : ClosedCone
  | ray (r : ℝ) (hr : 0 < r) (θ : ℝ) : ClosedCone

def ClosedCone.rad : ClosedCone → ℝ
  | .apex => 0
  | .ray r _ _ => r

def ClosedCone.ang : ClosedCone → ℝ
  | .apex => 0
  | .ray _ _ θ => θ

lemma ClosedCone.rad_nonneg (p : ClosedCone) : 0 ≤ p.rad := by
  cases p with
  | apex => exact le_rfl
  | ray r hr _ => exact hr.le

lemma ClosedCone.eq_apex_iff (p : ClosedCone) : p = .apex ↔ p.rad = 0 := by
  cases p with
  | apex => simp [ClosedCone.rad]
  | ray r hr _ => simp [ClosedCone.rad, hr.ne']

lemma ClosedCone.rad_pos_of_ne_apex {p : ClosedCone} (hp : p ≠ .apex) : 0 < p.rad := by
  cases p with
  | apex => exact absurd rfl hp
  | ray r hr _ => exact hr

lemma ClosedCone.ext_ray {p q : ClosedCone} (hr : p.rad = q.rad) (ha : p.ang = q.ang) :
    p = q := by
  cases p with
  | apex =>
    cases q with
    | apex => rfl
    | ray r hq _ => simp [ClosedCone.rad] at hr; linarith
  | ray r₁ hr₁ θ₁ =>
    cases q with
    | apex => simp [ClosedCone.rad] at hr; linarith
    | ray r₂ hr₂ θ₂ =>
      simp only [ClosedCone.rad, ClosedCone.ang] at hr ha
      subst hr; subst ha; rfl

noncomputable def angleDist (θ₁ θ₂ : ℝ) : ℝ := min |θ₁ - θ₂| Real.pi

lemma angleDist_nonneg (θ₁ θ₂ : ℝ) : 0 ≤ angleDist θ₁ θ₂ :=
  le_min (abs_nonneg _) Real.pi_pos.le

lemma angleDist_le_pi (θ₁ θ₂ : ℝ) : angleDist θ₁ θ₂ ≤ Real.pi :=
  min_le_right _ _

lemma angleDist_comm (θ₁ θ₂ : ℝ) : angleDist θ₁ θ₂ = angleDist θ₂ θ₁ := by
  simp [angleDist, abs_sub_comm]

lemma angleDist_self (θ : ℝ) : angleDist θ θ = 0 := by
  simp [angleDist, Real.pi_pos.le]

lemma angleDist_triangle_min (θ₁ θ₂ θ₃ : ℝ) :
    angleDist θ₁ θ₂ ≤ min (angleDist θ₁ θ₃ + angleDist θ₃ θ₂) Real.pi := by
  refine le_min ?_ (angleDist_le_pi θ₁ θ₂)
  by_cases h1 : Real.pi ≤ |θ₁ - θ₃|
  · have ha : angleDist θ₁ θ₃ = Real.pi := min_eq_right h1
    linarith [angleDist_le_pi θ₁ θ₂, angleDist_nonneg θ₃ θ₂]
  by_cases h2 : Real.pi ≤ |θ₃ - θ₂|
  · have hb : angleDist θ₃ θ₂ = Real.pi := min_eq_right h2
    linarith [angleDist_le_pi θ₁ θ₂, angleDist_nonneg θ₁ θ₃]
  · have ha : angleDist θ₁ θ₃ = |θ₁ - θ₃| := min_eq_left (le_of_not_ge h1)
    have hb : angleDist θ₃ θ₂ = |θ₃ - θ₂| := min_eq_left (le_of_not_ge h2)
    rw [ha, hb]
    exact (min_le_left _ _).trans (abs_sub_le θ₁ θ₃ θ₂)

lemma norm_polar_sub_sq (r₁ r₂ α β : ℝ) :
    ‖(r₁ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) -
        (r₂ : ℂ) * Complex.exp ((β : ℂ) * Complex.I)‖ ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (α - β) := by
  set z : ℂ := (r₁ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) -
    (r₂ : ℂ) * Complex.exp ((β : ℂ) * Complex.I)
  have hre : z.re = r₁ * Real.cos α - r₂ * Real.cos β := by
    simp [z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : z.im = r₁ * Real.sin α - r₂ * Real.sin β := by
    simp [z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Real.cos_sub]
  have h1 := Real.cos_sq_add_sin_sq α
  have h2 := Real.cos_sq_add_sin_sq β
  nlinarith

noncomputable def coneDistSq (p q : ClosedCone) : ℝ :=
  p.rad ^ 2 + q.rad ^ 2 - 2 * p.rad * q.rad * Real.cos (angleDist p.ang q.ang)

lemma coneDistSq_nonneg (p q : ClosedCone) : 0 ≤ coneDistSq p q := by
  unfold coneDistSq
  have hcos : Real.cos (angleDist p.ang q.ang) ≤ 1 := Real.cos_le_one _
  have hpr : 0 ≤ p.rad := p.rad_nonneg
  have hqr : 0 ≤ q.rad := q.rad_nonneg
  nlinarith [sq_nonneg (p.rad - q.rad), mul_nonneg hpr hqr]

noncomputable def coneDist (p q : ClosedCone) : ℝ := Real.sqrt (coneDistSq p q)

lemma coneDist_sq (p q : ClosedCone) : coneDist p q ^ 2 = coneDistSq p q :=
  Real.sq_sqrt (coneDistSq_nonneg p q)

lemma coneDist_nonneg (p q : ClosedCone) : 0 ≤ coneDist p q :=
  Real.sqrt_nonneg _

lemma coneDist_self (p : ClosedCone) : coneDist p p = 0 := by
  unfold coneDist coneDistSq
  rw [angleDist_self, Real.cos_zero]
  have h : p.rad ^ 2 + p.rad ^ 2 - 2 * p.rad * p.rad * 1 = 0 := by ring
  rw [h, Real.sqrt_zero]

lemma coneDist_comm (p q : ClosedCone) : coneDist p q = coneDist q p := by
  unfold coneDist coneDistSq
  rw [angleDist_comm]
  ring_nf

lemma eq_of_coneDist_eq_zero {p q : ClosedCone} (h : coneDist p q = 0) : p = q := by
  have hsq : coneDistSq p q = 0 := (Real.sqrt_eq_zero (coneDistSq_nonneg p q)).mp h
  unfold coneDistSq at hsq
  have hpr : 0 ≤ p.rad := p.rad_nonneg
  have hqr : 0 ≤ q.rad := q.rad_nonneg
  have hcos : Real.cos (angleDist p.ang q.ang) ≤ 1 := Real.cos_le_one _
  have hrad : p.rad = q.rad := by
    have hdiff : (p.rad - q.rad) ^ 2 +
        2 * p.rad * q.rad * (1 - Real.cos (angleDist p.ang q.ang)) = 0 := by linarith
    have hterm2 : 0 ≤ 2 * p.rad * q.rad * (1 - Real.cos (angleDist p.ang q.ang)) := by
      have : 0 ≤ 1 - Real.cos (angleDist p.ang q.ang) := by linarith
      positivity
    nlinarith [sq_nonneg (p.rad - q.rad)]
  rcases hpr.eq_or_lt with h0 | hpos
  · have hp : p = .apex := p.eq_apex_iff.mpr h0.symm
    have hq : q = .apex := q.eq_apex_iff.mpr (hrad.symm.trans h0.symm)
    exact hp.trans hq.symm
  · have hqpos : 0 < q.rad := hrad ▸ hpos
    have hcos1 : Real.cos (angleDist p.ang q.ang) = 1 := by
      nlinarith [mul_pos hpos hqpos]
    have hang0 : angleDist p.ang q.ang = 0 := by
      have hmem1 : angleDist p.ang q.ang ∈ Set.Icc 0 Real.pi :=
        ⟨angleDist_nonneg _ _, angleDist_le_pi _ _⟩
      have hmem0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
      exact Real.strictAntiOn_cos.injOn hmem1 hmem0 (by rw [hcos1, Real.cos_zero])
    have habs0 : |p.ang - q.ang| = 0 := by
      unfold angleDist at hang0
      rcases min_cases |p.ang - q.ang| Real.pi with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · linarith
      · linarith [Real.pi_pos]
    exact ClosedCone.ext_ray hrad (sub_eq_zero.mp (abs_eq_zero.mp habs0))

lemma coneDist_triangle (p s q : ClosedCone) : coneDist p q ≤ coneDist p s + coneDist s q := by
  set r₁ := p.rad
  set r₂ := q.rad
  set r₃ := s.rad
  set α := angleDist p.ang s.ang
  set β := angleDist s.ang q.ang
  set γ := angleDist p.ang q.ang
  have hr₁ : 0 ≤ r₁ := p.rad_nonneg
  have hr₂ : 0 ≤ r₂ := q.rad_nonneg
  have hr₃ : 0 ≤ r₃ := s.rad_nonneg
  have hα0 : 0 ≤ α := angleDist_nonneg _ _
  have hαpi : α ≤ Real.pi := angleDist_le_pi _ _
  have hβ0 : 0 ≤ β := angleDist_nonneg _ _
  have hβpi : β ≤ Real.pi := angleDist_le_pi _ _
  have hγ0 : 0 ≤ γ := angleDist_nonneg _ _
  have hγpi : γ ≤ Real.pi := angleDist_le_pi _ _
  have hγle : γ ≤ min (α + β) Real.pi := angleDist_triangle_min p.ang q.ang s.ang
  let P : ℂ := (r₁ : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I)
  let S : ℂ := (r₃ : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)
  let Q : ℂ := (r₂ : ℂ) * Complex.exp ((β : ℂ) * Complex.I)
  have hPS : ‖P - S‖ = coneDist p s := by
    have hsq : ‖P - S‖ ^ 2 = coneDist p s ^ 2 := by
      dsimp only [P, S]
      rw [norm_polar_sub_sq, coneDist_sq, coneDistSq]
      simp [r₁, r₃, α, sub_zero, Real.cos_neg]
    exact (sq_eq_sq₀ (norm_nonneg _) (coneDist_nonneg _ _)).mp hsq
  have hSQ : ‖S - Q‖ = coneDist s q := by
    have hsq : ‖S - Q‖ ^ 2 = coneDist s q ^ 2 := by
      dsimp only [S, Q]
      rw [norm_polar_sub_sq, coneDist_sq, coneDistSq]
      simp [r₃, r₂, β, zero_sub, Real.cos_neg]
    exact (sq_eq_sq₀ (norm_nonneg _) (coneDist_nonneg _ _)).mp hsq
  by_cases hsum : α + β ≤ Real.pi
  · have hγ_ab : γ ≤ α + β := hγle.trans (min_le_left _ _)
    have hcos : Real.cos (α + β) ≤ Real.cos γ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hγ0 hsum hγ_ab
    have hPQ_ge : coneDist p q ≤ ‖P - Q‖ := by
      apply (sq_le_sq₀ (coneDist_nonneg _ _) (norm_nonneg _)).mp
      dsimp only [P, Q]
      rw [coneDist_sq, coneDistSq, norm_polar_sub_sq]
      have hneg : Real.cos (-α - β) = Real.cos (α + β) := by
        rw [show -α - β = -(α + β) by ring, Real.cos_neg]
      rw [hneg]
      nlinarith [mul_nonneg hr₁ hr₂]
    calc coneDist p q ≤ ‖P - Q‖ := hPQ_ge
      _ ≤ ‖P - S‖ + ‖S - Q‖ := norm_sub_le_norm_sub_add_norm_sub P S Q
      _ = coneDist p s + coneDist s q := by rw [hPS, hSQ]
  · push Not at hsum
    let Q₀ : ℂ := (r₂ : ℂ) * Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I)
    have hSQ₀ : ‖S - Q₀‖ ≤ ‖S - Q‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      dsimp only [S, Q₀, Q]
      rw [norm_polar_sub_sq, norm_polar_sub_sq]
      simp only [zero_sub, Real.cos_neg]
      have hcos : Real.cos β ≤ Real.cos (Real.pi - α) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hβpi (by linarith)
      nlinarith [mul_nonneg hr₃ hr₂]
    have hPQ₀ : ‖P - Q₀‖ = r₁ + r₂ := by
      have hsq : ‖P - Q₀‖ ^ 2 = (r₁ + r₂) ^ 2 := by
        dsimp only [P, Q₀]
        rw [norm_polar_sub_sq]
        have harg : -α - (Real.pi - α) = -Real.pi := by ring
        rw [harg, Real.cos_neg, Real.cos_pi]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hle_sum : coneDist p q ≤ r₁ + r₂ := by
      apply (sq_le_sq₀ (coneDist_nonneg _ _) (by positivity)).mp
      rw [coneDist_sq, coneDistSq]
      nlinarith [Real.neg_one_le_cos γ, mul_nonneg hr₁ hr₂]
    calc coneDist p q ≤ r₁ + r₂ := hle_sum
      _ = ‖P - Q₀‖ := hPQ₀.symm
      _ ≤ ‖P - S‖ + ‖S - Q₀‖ := norm_sub_le_norm_sub_add_norm_sub P S Q₀
      _ ≤ ‖P - S‖ + ‖S - Q‖ := by linarith
      _ = coneDist p s + coneDist s q := by rw [hPS, hSQ]

noncomputable instance instMetricSpaceClosedCone : MetricSpace ClosedCone where
  dist := coneDist
  dist_self := coneDist_self
  dist_comm := coneDist_comm
  dist_triangle := coneDist_triangle
  eq_of_dist_eq_zero h := eq_of_coneDist_eq_zero h

lemma ClosedCone.rad_apex : ClosedCone.apex.rad = 0 := rfl
lemma ClosedCone.rad_ray (r : ℝ) (hr : 0 < r) (θ : ℝ) : (ClosedCone.ray r hr θ).rad = r := rfl
lemma ClosedCone.ang_ray (r : ℝ) (hr : 0 < r) (θ : ℝ) : (ClosedCone.ray r hr θ).ang = θ := rfl

lemma ClosedCone.dist_eq (p q : ClosedCone) : dist p q = coneDist p q := rfl

lemma ClosedCone.dist_sq (p q : ClosedCone) :
    dist p q ^ 2 =
      p.rad ^ 2 + q.rad ^ 2 - 2 * p.rad * q.rad * Real.cos (angleDist p.ang q.ang) :=
  coneDist_sq p q

lemma ClosedCone.dist_apex_right (p : ClosedCone) : dist p .apex = p.rad := by
  rw [ClosedCone.dist_eq, coneDist, coneDistSq, ClosedCone.rad_apex]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
    zero_mul, sub_zero]
  exact Real.sqrt_sq p.rad_nonneg

lemma ClosedCone.abs_rad_sub_le_dist (p q : ClosedCone) : |p.rad - q.rad| ≤ dist p q := by
  apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [sq_abs, ClosedCone.dist_sq]
  have hcos : Real.cos (angleDist p.ang q.ang) ≤ 1 := Real.cos_le_one _
  nlinarith [mul_nonneg p.rad_nonneg q.rad_nonneg]

lemma ClosedCone.abs_ang_sub_lt_pi_div_two {p q : ClosedCone} {R : ℝ} (hR : 0 < R)
    (hp : R ≤ p.rad) (hq : R ≤ q.rad) (hd : dist p q < R) :
    |p.ang - q.ang| < Real.pi / 2 := by
  by_contra hge
  push Not at hge
  have hmin_ge : Real.pi / 2 ≤ angleDist p.ang q.ang :=
    le_min hge (by linarith [Real.pi_pos])
  have hcos : Real.cos (angleDist p.ang q.ang) ≤ 0 := by
    calc Real.cos (angleDist p.ang q.ang)
        ≤ Real.cos (Real.pi / 2) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (angleDist_le_pi _ _) hmin_ge
      _ = 0 := Real.cos_pi_div_two
  have hsq : dist p q ^ 2 < R ^ 2 := by nlinarith [dist_nonneg (x := p) (y := q)]
  have hge_sq : 2 * R ^ 2 ≤ dist p q ^ 2 := by
    rw [ClosedCone.dist_sq]
    have hpr : R ^ 2 ≤ p.rad ^ 2 := by nlinarith
    have hqr : R ^ 2 ≤ q.rad ^ 2 := by nlinarith
    have hprod : 0 ≤ p.rad * q.rad := mul_nonneg p.rad_nonneg q.rad_nonneg
    nlinarith
  nlinarith

lemma ClosedCone.abs_ang_sub_le_of_dist_lt {p q : ClosedCone} {R : ℝ} (hR : 0 < R)
    (hp : R ≤ p.rad) (hq : R ≤ q.rad) (hd : dist p q < R) :
    |p.ang - q.ang| ≤ (Real.pi / (2 * R)) * dist p q := by
  have hlt := ClosedCone.abs_ang_sub_lt_pi_div_two hR hp hq hd
  set α := |p.ang - q.ang|
  have hα0 : 0 ≤ α := abs_nonneg _
  have hα_eq : angleDist p.ang q.ang = α := min_eq_left (by linarith [Real.pi_pos])
  have hsin : α / Real.pi ≤ Real.sin (α / 2) := by
    have h := Real.mul_le_sin (x := α / 2) (by linarith) (by linarith)
    have heq : 2 / Real.pi * (α / 2) = α / Real.pi := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rwa [heq] at h
  have hcos : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (α / 2)
    have hsq := Real.cos_sq_add_sin_sq (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h2
    linarith
  have hbound : (2 * R * α / Real.pi) ^ 2 ≤ dist p q ^ 2 := by
    rw [ClosedCone.dist_sq, hα_eq]
    have hpr : R ^ 2 ≤ p.rad * q.rad := by nlinarith
    have hsin_sq : (α / Real.pi) ^ 2 ≤ Real.sin (α / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin 2
    have h1 : 2 * p.rad * q.rad * (1 - Real.cos α) = 4 * (p.rad * q.rad) * Real.sin (α / 2) ^ 2 := by
      rw [hcos]; ring
    have h2 : 4 * R ^ 2 * (α / Real.pi) ^ 2 ≤ 4 * (p.rad * q.rad) * Real.sin (α / 2) ^ 2 := by
      have hnonneg : 0 ≤ (α / Real.pi) ^ 2 := by positivity
      have hsin_nonneg : 0 ≤ Real.sin (α / 2) ^ 2 := by positivity
      nlinarith
    have h3 : (2 * R * α / Real.pi) ^ 2 = 4 * R ^ 2 * (α / Real.pi) ^ 2 := by ring
    nlinarith [sq_nonneg (p.rad - q.rad)]
  have hlin : 2 * R * α / Real.pi ≤ dist p q :=
    (sq_le_sq₀ (by positivity) dist_nonneg).mp hbound
  have h2R : 0 < 2 * R := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ h2R]
  rw [div_le_iff₀ hpi] at hlin
  linarith

lemma ClosedCone.dist_le_rad_add_ang (p q : ClosedCone) :
    dist p q ≤ |p.rad - q.rad| + Real.sqrt (p.rad * q.rad) * |p.ang - q.ang| := by
  have hα0 : 0 ≤ angleDist p.ang q.ang := angleDist_nonneg _ _
  have hsin_le : Real.sin (angleDist p.ang q.ang / 2) ≤ angleDist p.ang q.ang / 2 :=
    Real.sin_le (by linarith)
  have hsin_nonneg : 0 ≤ Real.sin (angleDist p.ang q.ang / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [angleDist_le_pi p.ang q.ang])
  have hcos : 1 - Real.cos (angleDist p.ang q.ang) = 2 * Real.sin (angleDist p.ang q.ang / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (angleDist p.ang q.ang / 2)
    have hsq := Real.cos_sq_add_sin_sq (angleDist p.ang q.ang / 2)
    rw [show 2 * (angleDist p.ang q.ang / 2) = angleDist p.ang q.ang by ring] at h2
    linarith
  have hsq_le : dist p q ^ 2 ≤
      (|p.rad - q.rad| + Real.sqrt (p.rad * q.rad) * |p.ang - q.ang|) ^ 2 := by
    rw [ClosedCone.dist_sq]
    have hsin_sq : Real.sin (angleDist p.ang q.ang / 2) ^ 2 ≤ (|p.ang - q.ang| / 2) ^ 2 := by
      have hmin : angleDist p.ang q.ang ≤ |p.ang - q.ang| := min_le_left _ _
      have h1 : Real.sin (angleDist p.ang q.ang / 2) ≤ |p.ang - q.ang| / 2 :=
        hsin_le.trans (by linarith)
      exact pow_le_pow_left₀ hsin_nonneg h1 2
    have hpr : 0 ≤ p.rad * q.rad := mul_nonneg p.rad_nonneg q.rad_nonneg
    have hsqrt_sq : Real.sqrt (p.rad * q.rad) ^ 2 = p.rad * q.rad := Real.sq_sqrt hpr
    have hcross : 0 ≤ |p.rad - q.rad| * (Real.sqrt (p.rad * q.rad) * |p.ang - q.ang|) := by
      positivity
    have hident : p.rad ^ 2 + q.rad ^ 2 - 2 * p.rad * q.rad * Real.cos (angleDist p.ang q.ang) =
        |p.rad - q.rad| ^ 2 + 4 * (p.rad * q.rad) * Real.sin (angleDist p.ang q.ang / 2) ^ 2 := by
      rw [sq_abs]
      linear_combination 2 * p.rad * q.rad * hcos
    rw [hident]
    nlinarith
  exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hsq_le

instance instCompleteSpaceClosedCone : CompleteSpace ClosedCone := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hrad_cauchy : CauchySeq (fun n => (u n).rad) :=
    (LipschitzWith.of_dist_le_mul (f := ClosedCone.rad) (K := 1) fun p q => by
      simpa [Real.dist_eq] using ClosedCone.abs_rad_sub_le_dist p q).uniformContinuous.comp_cauchySeq hu
  obtain ⟨R, hR_lim⟩ := cauchySeq_tendsto_of_complete hrad_cauchy
  have hR_nonneg : 0 ≤ R :=
    ge_of_tendsto hR_lim (Eventually.of_forall fun n => (u n).rad_nonneg)
  rcases hR_nonneg.eq_or_lt with hR0 | hRpos
  · refine ⟨.apex, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hR_lim
    obtain ⟨N, hN⟩ := hR_lim ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [ClosedCone.dist_apex_right]
    have h := hN n hn
    rw [Real.dist_eq, ← hR0, sub_zero, abs_of_nonneg (u n).rad_nonneg] at h
    exact h
  · have hrad_ge : ∀ᶠ n in atTop, R / 2 ≤ (u n).rad := by
      have h := (Metric.tendsto_atTop.mp hR_lim) (R / 2) (by linarith)
      rw [Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := h
      exact ⟨N, fun n hn => by
        have h1 := hN n hn
        rw [Real.dist_eq, abs_lt] at h1
        linarith⟩
    have hdist_lt : ∃ N₁, ∀ m ≥ N₁, ∀ n ≥ N₁, dist (u m) (u n) < R / 2 :=
      Metric.cauchySeq_iff.mp hu (R / 2) (by linarith)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hrad_ge
    obtain ⟨N₁, hN₁⟩ := hdist_lt
    have hang_cauchy : CauchySeq (fun n => (u n).ang) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hδ : 0 < min (R / 2) ((R / Real.pi) * ε) :=
        lt_min (by linarith) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hu _ hδ
      refine ⟨max (max N₀ N₁) N₂, fun m hm n hn => ?_⟩
      have hm0 : N₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
      have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hm1 : N₁ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
      have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hm2 : N₂ ≤ m := le_trans (le_max_right _ _) hm
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
      have hd_lt : dist (u m) (u n) < R / 2 := hN₁ m hm1 n hn1
      have hbound := ClosedCone.abs_ang_sub_le_of_dist_lt (by linarith : 0 < R / 2)
        (hN₀ m hm0) (hN₀ n hn0) hd_lt
      have hd_eps : dist (u m) (u n) < (R / Real.pi) * ε :=
        lt_of_lt_of_le (hN₂ m hm2 n hn2) (min_le_right _ _)
      rw [Real.dist_eq]
      have hcoef : Real.pi / (2 * (R / 2)) = Real.pi / R := by ring
      rw [hcoef] at hbound
      have hpiR : 0 < Real.pi / R := div_pos Real.pi_pos hRpos
      calc |(u m).ang - (u n).ang| ≤ (Real.pi / R) * dist (u m) (u n) := hbound
        _ < (Real.pi / R) * ((R / Real.pi) * ε) := mul_lt_mul_of_pos_left hd_eps hpiR
        _ = ε := by
            have hRne : R ≠ 0 := hRpos.ne'
            have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp
    obtain ⟨Θ, hΘ_lim⟩ := cauchySeq_tendsto_of_complete hang_cauchy
    refine ⟨.ray R hRpos Θ, ?_⟩
    have hbound_lim : Tendsto
        (fun n => |(u n).rad - R| + Real.sqrt ((u n).rad * R) * |(u n).ang - Θ|)
        atTop (𝓝 (|R - R| + Real.sqrt (R * R) * |Θ - Θ|)) := by
      have h1 : Tendsto (fun n => |(u n).rad - R|) atTop (𝓝 |R - R|) :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hR_lim
      have h2 : Tendsto (fun n => Real.sqrt ((u n).rad * R)) atTop (𝓝 (Real.sqrt (R * R))) :=
        (Real.continuous_sqrt.comp (continuous_id.mul continuous_const)).continuousAt.tendsto.comp hR_lim
      have h3 : Tendsto (fun n => |(u n).ang - Θ|) atTop (𝓝 |Θ - Θ|) :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hΘ_lim
      exact h1.add (h2.mul h3)
    simp only [sub_self, abs_zero, mul_zero, add_zero] at hbound_lim
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => ClosedCone.dist_le_rad_add_ang (u n) (.ray R hRpos Θ)) hbound_lim

/-! ### Section 3: CAT(0) midpoint inequality for `ClosedCone` -/

lemma cos_add_cos_nonpos_of_pi_le {α β : ℝ} (hαpi : α ≤ Real.pi)
    (hβpi : β ≤ Real.pi) (hsum : Real.pi ≤ α + β) :
    Real.cos α + Real.cos β ≤ 0 := by
  have h1 : Real.cos β ≤ Real.cos (Real.pi - α) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hβpi (by linarith)
  rw [Real.cos_pi_sub] at h1
  linarith

lemma cone_cat0_of_ge_pi (p q : ClosedCone) (hge : Real.pi ≤ |p.ang - q.ang|) :
    ∃ m : ClosedCone, dist p m = dist p q / 2 ∧ dist q m = dist p q / 2 ∧
      ∀ z : ClosedCone, dist z m ^ 2 ≤ (dist z p ^ 2 + dist z q ^ 2) / 2 - dist p q ^ 2 / 4 := by
  set r₁ := p.rad
  set r₂ := q.rad
  have hr₁ : 0 ≤ r₁ := p.rad_nonneg
  have hr₂ : 0 ≤ r₂ := q.rad_nonneg
  have hang_pq : angleDist p.ang q.ang = Real.pi := min_eq_right hge
  have hpq : dist p q = r₁ + r₂ := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [ClosedCone.dist_sq, hang_pq, Real.cos_pi]
    ring
  have hcos_sum : ∀ z : ClosedCone,
      Real.cos (angleDist p.ang z.ang) + Real.cos (angleDist q.ang z.ang) ≤ 0 := by
    intro z
    have htri : Real.pi ≤ angleDist p.ang z.ang + angleDist z.ang q.ang := by
      have h := angleDist_triangle_min p.ang q.ang z.ang
      rw [hang_pq] at h
      exact h.trans (min_le_left _ _)
    rw [angleDist_comm q.ang z.ang]
    exact cos_add_cos_nonpos_of_pi_le (angleDist_le_pi _ _) (angleDist_le_pi _ _) htri
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · have hrm : 0 < (r₂ - r₁) / 2 := by linarith
    refine ⟨.ray ((r₂ - r₁) / 2) hrm q.ang, ?_, ?_, ?_⟩
    · apply (sq_eq_sq₀ dist_nonneg (by rw [hpq]; positivity)).mp
      rw [ClosedCone.dist_sq, ClosedCone.rad_ray, ClosedCone.ang_ray, hang_pq, Real.cos_pi, hpq]
      ring
    · apply (sq_eq_sq₀ dist_nonneg (by rw [hpq]; positivity)).mp
      rw [ClosedCone.dist_sq, ClosedCone.rad_ray, ClosedCone.ang_ray, angleDist_self, Real.cos_zero, hpq]
      ring
    · intro z
      rw [ClosedCone.dist_sq, ClosedCone.dist_sq, ClosedCone.dist_sq,
        ClosedCone.rad_ray, ClosedCone.ang_ray, hpq]
      have hcs := hcos_sum z
      rw [angleDist_comm p.ang z.ang, angleDist_comm q.ang z.ang] at hcs
      have hprod : 0 ≤ z.rad * r₁ := mul_nonneg z.rad_nonneg hr₁
      nlinarith
  · refine ⟨.apex, ?_, ?_, ?_⟩
    · rw [ClosedCone.dist_apex_right, hpq]; linarith
    · rw [ClosedCone.dist_apex_right, hpq]; linarith
    · intro z
      rw [ClosedCone.dist_apex_right, ClosedCone.dist_sq, ClosedCone.dist_sq, hpq]
      have hcs := hcos_sum z
      rw [angleDist_comm p.ang z.ang, angleDist_comm q.ang z.ang] at hcs
      have hprod : 0 ≤ z.rad * r₁ := mul_nonneg z.rad_nonneg hr₁
      have h1 : p.rad = r₁ := rfl
      have h2 : q.rad = r₁ := heq.symm
      rw [h1, h2, ← heq]
      nlinarith
  · have hrm : 0 < (r₁ - r₂) / 2 := by linarith
    refine ⟨.ray ((r₁ - r₂) / 2) hrm p.ang, ?_, ?_, ?_⟩
    · apply (sq_eq_sq₀ dist_nonneg (by rw [hpq]; positivity)).mp
      rw [ClosedCone.dist_sq, ClosedCone.rad_ray, ClosedCone.ang_ray, angleDist_self, Real.cos_zero, hpq]
      ring
    · apply (sq_eq_sq₀ dist_nonneg (by rw [hpq]; positivity)).mp
      rw [ClosedCone.dist_sq, ClosedCone.rad_ray, ClosedCone.ang_ray, angleDist_comm, hang_pq, Real.cos_pi, hpq]
      ring
    · intro z
      rw [ClosedCone.dist_sq, ClosedCone.dist_sq, ClosedCone.dist_sq,
        ClosedCone.rad_ray, ClosedCone.ang_ray, hpq]
      have hcs := hcos_sum z
      rw [angleDist_comm p.ang z.ang, angleDist_comm q.ang z.ang] at hcs
      have hprod : 0 ≤ z.rad * r₂ := mul_nonneg z.rad_nonneg hr₂
      nlinarith

lemma cone_cat0_apex_left (q : ClosedCone) :
    ∃ m : ClosedCone, dist .apex m = dist .apex q / 2 ∧ dist q m = dist .apex q / 2 ∧
      ∀ z : ClosedCone,
        dist z m ^ 2 ≤ (dist z .apex ^ 2 + dist z q ^ 2) / 2 - dist .apex q ^ 2 / 4 := by
  cases q with
  | apex =>
    refine ⟨.apex, by simp, by simp, fun z => by simp⟩
  | ray r hr θ =>
    have hhalf : 0 < r / 2 := by linarith
    refine ⟨.ray (r / 2) hhalf θ, ?_, ?_, ?_⟩
    · rw [dist_comm ClosedCone.apex, ClosedCone.dist_apex_right,
        dist_comm ClosedCone.apex, ClosedCone.dist_apex_right,
        ClosedCone.rad_ray, ClosedCone.rad_ray]
    · apply (sq_eq_sq₀ dist_nonneg
        (by rw [dist_comm ClosedCone.apex, ClosedCone.dist_apex_right]; positivity)).mp
      rw [ClosedCone.dist_sq, dist_comm ClosedCone.apex, ClosedCone.dist_apex_right,
        ClosedCone.rad_ray, ClosedCone.rad_ray, ClosedCone.ang_ray, ClosedCone.ang_ray,
        angleDist_self, Real.cos_zero]
      ring
    · intro z
      rw [ClosedCone.dist_sq, ClosedCone.dist_apex_right, ClosedCone.dist_sq,
        dist_comm ClosedCone.apex, ClosedCone.dist_apex_right,
        ClosedCone.rad_ray, ClosedCone.rad_ray, ClosedCone.ang_ray, ClosedCone.ang_ray]
      ring_nf
      exact le_rfl

lemma cone_cos_ineq {r₁ r₂ r_m θ₁ θ₂ γ φ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hγ : γ = θ₂ - θ₁) (hγpi : γ < Real.pi)
    (hφ0 : 0 ≤ φ) (hφγ : φ ≤ γ) (hrm_le : 2 * r_m ≤ r₁ + r₂)
    (htrig_id : ∀ ψ : ℝ, 2 * r_m * Real.cos (ψ - φ) = r₁ * Real.cos ψ + r₂ * Real.cos (ψ - γ))
    (θ₃ : ℝ) :
    r₁ * Real.cos (angleDist θ₃ θ₁) + r₂ * Real.cos (angleDist θ₃ θ₂) ≤
      2 * r_m * Real.cos (angleDist θ₃ (θ₁ + φ)) := by
  by_cases hz1 : θ₃ ≤ θ₁
  · set u := θ₁ - θ₃
    have hu0 : 0 ≤ u := sub_nonneg.mpr hz1
    have hα : angleDist θ₃ θ₁ = min u Real.pi := by
      unfold angleDist; rw [abs_sub_comm, abs_of_nonneg hu0]
    have hδ : angleDist θ₃ (θ₁ + φ) = min (u + φ) Real.pi := by
      unfold angleDist
      rw [abs_sub_comm, show θ₁ + φ - θ₃ = u + φ by dsimp [u]; ring,
        abs_of_nonneg (by linarith)]
    have hβ : angleDist θ₃ θ₂ = min (u + γ) Real.pi := by
      unfold angleDist
      rw [abs_sub_comm, show θ₂ - θ₃ = u + γ by dsimp [u]; linarith,
        abs_of_nonneg (by linarith)]
    rw [hα, hδ, hβ]
    by_cases huphi : u + φ ≤ Real.pi
    · have hu_le : u ≤ Real.pi := by linarith
      rw [min_eq_left hu_le, min_eq_left huphi]
      have h_id := htrig_id (-u)
      have h1 : Real.cos (-u - φ) = Real.cos (u + φ) := by
        rw [show -u - φ = -(u + φ) by ring, Real.cos_neg]
      have h2 : Real.cos (-u) = Real.cos u := Real.cos_neg u
      have h3 : Real.cos (-u - γ) = Real.cos (u + γ) := by
        rw [show -u - γ = -(u + γ) by ring, Real.cos_neg]
      rw [h1, h2, h3] at h_id
      by_cases hug : u + γ ≤ Real.pi
      · rw [min_eq_left hug]; linarith
      · rw [min_eq_right (le_of_not_ge hug), Real.cos_pi]
        have hc := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (u + γ)) hr₂.le
        linarith
    · push Not at huphi
      have hug : Real.pi ≤ u + γ := by linarith
      rw [min_eq_right huphi.le, min_eq_right hug, Real.cos_pi]
      by_cases hupi : u ≤ Real.pi
      · rw [min_eq_left hupi]
        set u₀ := Real.pi - φ
        have hu₀_pos : 0 ≤ u₀ := by linarith
        have hu₀_le : u₀ ≤ u := by linarith
        have hcos_u : Real.cos u ≤ Real.cos u₀ :=
          Real.cos_le_cos_of_nonneg_of_le_pi hu₀_pos hupi hu₀_le
        have h_id := htrig_id (-u₀)
        have h1 : Real.cos (-u₀ - φ) = -1 := by
          rw [show -u₀ - φ = -Real.pi by dsimp [u₀]; ring, Real.cos_neg, Real.cos_pi]
        have h2 : Real.cos (-u₀) = Real.cos u₀ := Real.cos_neg u₀
        rw [h1, h2] at h_id
        have hc1 := mul_le_mul_of_nonneg_left hcos_u hr₁.le
        have hc2 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (-u₀ - γ)) hr₂.le
        linarith
      · rw [min_eq_right (le_of_not_ge hupi), Real.cos_pi]
        linarith
  · push Not at hz1
    by_cases hz2 : θ₃ ≤ θ₂
    · set ψ := θ₃ - θ₁
      have hψ0 : 0 ≤ ψ := sub_nonneg.mpr hz1.le
      have hψγ : ψ ≤ γ := by dsimp [ψ]; linarith
      have hα : angleDist θ₃ θ₁ = ψ := by
        unfold angleDist; rw [abs_of_nonneg hψ0, min_eq_left (by linarith)]
      have hβ : angleDist θ₃ θ₂ = γ - ψ := by
        unfold angleDist
        rw [abs_sub_comm, show θ₂ - θ₃ = γ - ψ by dsimp [ψ]; linarith,
          abs_of_nonneg (by linarith), min_eq_left (by linarith)]
      have hδ : angleDist θ₃ (θ₁ + φ) = |ψ - φ| := by
        unfold angleDist
        have hsub : θ₃ - (θ₁ + φ) = ψ - φ := by dsimp [ψ]; ring
        rw [hsub, min_eq_left]
        rw [abs_le]; constructor <;> linarith
      rw [hα, hβ, hδ, Real.cos_abs]
      have h_id := htrig_id ψ
      have hcos_eq : Real.cos (γ - ψ) = Real.cos (ψ - γ) := by
        rw [show γ - ψ = -(ψ - γ) by ring, Real.cos_neg]
      rw [hcos_eq]
      linarith
    · push Not at hz2
      set v := θ₃ - θ₂
      have hv0 : 0 ≤ v := sub_nonneg.mpr hz2.le
      have hβ : angleDist θ₃ θ₂ = min v Real.pi := by
        unfold angleDist; rw [abs_of_nonneg hv0]
      have hδ : angleDist θ₃ (θ₁ + φ) = min (v + (γ - φ)) Real.pi := by
        unfold angleDist
        rw [show θ₃ - (θ₁ + φ) = v + (γ - φ) by dsimp [v]; linarith,
          abs_of_nonneg (by linarith)]
      have hα : angleDist θ₃ θ₁ = min (v + γ) Real.pi := by
        unfold angleDist
        rw [show θ₃ - θ₁ = v + γ by dsimp [v]; linarith,
          abs_of_nonneg (by linarith)]
      rw [hα, hβ, hδ]
      by_cases hvphi : v + (γ - φ) ≤ Real.pi
      · have hv_le : v ≤ Real.pi := by linarith
        rw [min_eq_left hv_le, min_eq_left hvphi]
        have h_id := htrig_id (v + γ)
        have h1 : v + γ - φ = v + (γ - φ) := by ring
        have h2 : v + γ - γ = v := by ring
        rw [h1, h2] at h_id
        by_cases hvg : v + γ ≤ Real.pi
        · rw [min_eq_left hvg]; linarith
        · rw [min_eq_right (le_of_not_ge hvg), Real.cos_pi]
          have hc := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (v + γ)) hr₁.le
          linarith
      · push Not at hvphi
        have hvg : Real.pi ≤ v + γ := by linarith
        rw [min_eq_right hvphi.le, min_eq_right hvg, Real.cos_pi]
        by_cases hvpi : v ≤ Real.pi
        · rw [min_eq_left hvpi]
          set v₀ := Real.pi - (γ - φ)
          have hv₀_pos : 0 ≤ v₀ := by linarith
          have hv₀_le : v₀ ≤ v := by linarith
          have hcos_v : Real.cos v ≤ Real.cos v₀ :=
            Real.cos_le_cos_of_nonneg_of_le_pi hv₀_pos hvpi hv₀_le
          have h_id := htrig_id (v₀ + γ)
          have h1 : Real.cos (v₀ + γ - φ) = -1 := by
            rw [show v₀ + γ - φ = Real.pi by dsimp [v₀]; ring, Real.cos_pi]
          have h2 : v₀ + γ - γ = v₀ := by ring
          rw [h1, h2] at h_id
          have hc1 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (v₀ + γ)) hr₁.le
          have hc2 := mul_le_mul_of_nonneg_left hcos_v hr₂.le
          linarith
        · rw [min_eq_right (le_of_not_ge hvpi), Real.cos_pi]
          linarith

lemma cone_cat0_ordered_lt_pi {p q : ClosedCone} (hp : 0 < p.rad) (hq : 0 < q.rad)
    (hord : p.ang ≤ q.ang) (hlt : q.ang - p.ang < Real.pi) :
    ∃ m : ClosedCone, dist p m = dist p q / 2 ∧ dist q m = dist p q / 2 ∧
      ∀ z : ClosedCone, dist z m ^ 2 ≤ (dist z p ^ 2 + dist z q ^ 2) / 2 - dist p q ^ 2 / 4 := by
  set r₁ := p.rad
  set r₂ := q.rad
  set θ₁ := p.ang
  set θ₂ := q.ang
  set γ := θ₂ - θ₁
  have hγ0 : 0 ≤ γ := sub_nonneg.mpr hord
  have hγpi : γ < Real.pi := hlt
  have hang_pq : angleDist θ₁ θ₂ = γ := by
    unfold angleDist
    rw [abs_sub_comm, abs_of_nonneg hγ0, min_eq_left hγpi.le]
  let w : ℂ := ⟨(r₁ + r₂ * Real.cos γ) / 2, r₂ * Real.sin γ / 2⟩
  have hw_ne : w ≠ 0 := by
    rcases hγ0.eq_or_lt with hγeq | hγpos
    · intro h0
      have hre := congr_arg Complex.re h0
      simp only [w, Complex.zero_re, ← hγeq, Real.cos_zero, mul_one] at hre
      linarith
    · intro h0
      have him := congr_arg Complex.im h0
      simp only [w, Complex.zero_im] at him
      have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγpos hγpi
      nlinarith [mul_pos hq hsin]
  set r_m := ‖w‖
  have hrm_pos : 0 < r_m := norm_pos_iff.mpr hw_ne
  set φ := Complex.arg w
  have hrm_cos : r_m * Real.cos φ = (r₁ + r₂ * Real.cos γ) / 2 := by
    rw [Complex.cos_arg hw_ne, mul_div_cancel₀ _ hrm_pos.ne']
  have hrm_sin : r_m * Real.sin φ = r₂ * Real.sin γ / 2 := by
    rw [Complex.sin_arg, mul_div_cancel₀ _ hrm_pos.ne']
  have hφ_bounds : 0 ≤ φ ∧ φ ≤ γ := by
    rcases hγ0.eq_or_lt with hγeq | hγpos
    · have hw_re : 0 < w.re := by
        simp [w, ← hγeq]; linarith
      have hw_im : w.im = 0 := by simp [w, ← hγeq]
      have hφ0 : φ = 0 := by
        have hw_eq : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hw_im])
        rw [show φ = Complex.arg w from rfl, hw_eq, Complex.arg_ofReal_of_nonneg hw_re.le]
      rw [hφ0, ← hγeq]
      exact ⟨le_rfl, le_rfl⟩
    · have hsin_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγpos hγpi
      have hw_im_pos : 0 < w.im := by dsimp [w]; positivity
      have hφ_pos : 0 < φ := by
        have hsinφ : 0 < Real.sin φ := by
          rw [Complex.sin_arg]; exact div_pos hw_im_pos hrm_pos
        have hlt_pi : -Real.pi < φ := Complex.neg_pi_lt_arg w
        by_contra hle0
        push Not at hle0
        have hnonpos : Real.sin φ ≤ 0 := by
          rcases hle0.eq_or_lt with h0 | hneg
          · rw [h0, Real.sin_zero]
          · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hlt_pi).le
        linarith
      have hφ_lt_pi : φ < Real.pi := by
        have hle : φ ≤ Real.pi := Complex.arg_le_pi w
        rcases hle.eq_or_lt with heq | hlt'
        · exfalso
          have hsinφ : 0 < Real.sin φ := by
            rw [Complex.sin_arg]; exact div_pos hw_im_pos hrm_pos
          rw [heq, Real.sin_pi] at hsinφ
          linarith
        · exact hlt'
      have hsin_diff : 0 < Real.sin (γ - φ) := by
        have hcalc : r_m * Real.sin (γ - φ) = r₁ * Real.sin γ / 2 := by
          rw [Real.sin_sub]
          linear_combination Real.sin γ * hrm_cos - Real.cos γ * hrm_sin
        have hpos' : 0 < r₁ * Real.sin γ / 2 := by positivity
        nlinarith
      have hφ_lt_γ : φ < γ := by
        by_contra hge
        push Not at hge
        have hnonpos : Real.sin (γ - φ) ≤ 0 := by
          rcases (sub_nonpos.mpr hge).eq_or_lt with h0 | hneg
          · rw [h0, Real.sin_zero]
          · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith)).le
        linarith
      exact ⟨hφ_pos.le, hφ_lt_γ.le⟩
  have hrm_sq : r_m ^ 2 = (r₁ ^ 2 + r₂ ^ 2) / 2 - dist p q ^ 2 / 4 := by
    have hnorm : r_m ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [show r_m = ‖w‖ from rfl, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hnorm, ClosedCone.dist_sq, hang_pq]
    dsimp [w]
    nlinarith [Real.cos_sq_add_sin_sq γ]
  have hrm_le : 2 * r_m ≤ r₁ + r₂ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, hrm_sq, ClosedCone.dist_sq, hang_pq]
    nlinarith [Real.cos_le_one γ, mul_nonneg hp.le hq.le]
  have htrig_id : ∀ ψ : ℝ,
      2 * r_m * Real.cos (ψ - φ) = r₁ * Real.cos ψ + r₂ * Real.cos (ψ - γ) := by
    intro ψ
    rw [Real.cos_sub, Real.cos_sub]
    linear_combination 2 * Real.cos ψ * hrm_cos + 2 * Real.sin ψ * hrm_sin
  let m : ClosedCone := .ray r_m hrm_pos (θ₁ + φ)
  have hpm : dist p m = dist p q / 2 := by
    apply (sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg (by norm_num))).mp
    rw [ClosedCone.dist_sq]
    have hang_pm : angleDist θ₁ (θ₁ + φ) = φ := by
      unfold angleDist
      have hsub : θ₁ - (θ₁ + φ) = -φ := by ring
      rw [hsub, abs_neg, abs_of_nonneg hφ_bounds.1, min_eq_left (by linarith)]
    dsimp only [m]
    rw [ClosedCone.rad_ray, ClosedCone.ang_ray, hang_pm, hrm_sq, mul_assoc (2 * p.rad), hrm_cos,
      div_pow, ClosedCone.dist_sq, hang_pq]
    ring
  have hqm : dist q m = dist p q / 2 := by
    apply (sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg (by norm_num))).mp
    rw [ClosedCone.dist_sq]
    have hang_qm : angleDist θ₂ (θ₁ + φ) = γ - φ := by
      unfold angleDist
      have hsub : θ₂ - (θ₁ + φ) = γ - φ := by dsimp [γ]; ring
      rw [hsub, abs_of_nonneg (sub_nonneg.mpr hφ_bounds.2), min_eq_left (by linarith)]
    dsimp only [m]
    rw [ClosedCone.rad_ray, ClosedCone.ang_ray, hang_qm, hrm_sq]
    have h2 : 2 * r_m * Real.cos (γ - φ) = r₁ * Real.cos γ + r₂ := by
      have h := htrig_id γ
      rw [sub_self, Real.cos_zero, mul_one] at h
      exact h
    rw [div_pow, ClosedCone.dist_sq, hang_pq]
    linear_combination -q.rad * h2
  refine ⟨m, hpm, hqm, ?_⟩
  intro z
  rw [ClosedCone.dist_sq, ClosedCone.dist_sq, ClosedCone.dist_sq]
  dsimp only [m]
  rw [ClosedCone.rad_ray, ClosedCone.ang_ray]
  have hcos_ineq := cone_cos_ineq hp hq rfl hγpi hφ_bounds.1 hφ_bounds.2 hrm_le htrig_id z.ang
  have hz := mul_le_mul_of_nonneg_left hcos_ineq z.rad_nonneg
  linarith [hrm_sq]

lemma hasNonpositiveCurvature_closedCone : HasNonpositiveCurvature ClosedCone := by
  intro p q
  rcases p.rad_nonneg.eq_or_lt with hp0 | hp_pos
  · have hp : p = .apex := p.eq_apex_iff.mpr hp0.symm
    subst hp
    exact cone_cat0_apex_left q
  rcases q.rad_nonneg.eq_or_lt with hq0 | hq_pos
  · have hq : q = .apex := q.eq_apex_iff.mpr hq0.symm
    subst hq
    obtain ⟨m, h1, h2, hcat⟩ := cone_cat0_apex_left p
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [dist_comm p ClosedCone.apex]; exact h2
    · rw [dist_comm p ClosedCone.apex]; exact h1
    · intro z
      have hz := hcat z
      rw [dist_comm ClosedCone.apex p] at hz
      linarith
  by_cases hge : Real.pi ≤ |p.ang - q.ang|
  · exact cone_cat0_of_ge_pi p q hge
  · push Not at hge
    rcases le_total p.ang q.ang with hord | hord
    · have hlt : q.ang - p.ang < Real.pi := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hord)] at hge
        exact hge
      exact cone_cat0_ordered_lt_pi hp_pos hq_pos hord hlt
    · have hlt : p.ang - q.ang < Real.pi := by
        rw [abs_of_nonneg (sub_nonneg.mpr hord)] at hge
        exact hge
      obtain ⟨m, h1, h2, hcat⟩ := cone_cat0_ordered_lt_pi hq_pos hp_pos hord hlt
      refine ⟨m, ?_, ?_, ?_⟩
      · rw [dist_comm p q]; exact h2
      · rw [dist_comm p q]; exact h1
      · intro z
        have hz := hcat z
        rw [dist_comm q p] at hz
        linarith

/-! ### Section 4: `OpenCone`, `M2`, `CompM2`, and dense embedding -/

abbrev OpenCone : Type := { p : ClosedCone // p ≠ .apex }
abbrev M2 : Type := L2Prod ℂ OpenCone
abbrev CompM2 : Type := L2Prod ℂ ClosedCone

def embedM2 (x : M2) : CompM2 := ⟨x.fst, x.snd.1⟩

lemma isometry_embedM2 : Isometry embedM2 :=
  Isometry.of_dist_eq fun _ _ => rfl

lemma denseRange_embedM2 : DenseRange embedM2 := by
  intro ⟨u, p⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  cases p with
  | apex =>
    let r : ℝ := ε / 2
    have hr : 0 < r := half_pos hε
    refine ⟨embedM2 ⟨u, ⟨.ray r hr 0, by simp⟩⟩, Set.mem_range_self _, ?_⟩
    rw [L2Prod.dist_eq, embedM2]
    simp only [dist_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq dist_nonneg]
    rw [dist_comm ClosedCone.apex, ClosedCone.dist_apex_right, ClosedCone.rad_ray]
    dsimp [r]
    linarith
  | ray r hr θ =>
    refine ⟨embedM2 ⟨u, ⟨.ray r hr θ, by simp⟩⟩, Set.mem_range_self _, ?_⟩
    simpa [embedM2] using hε

noncomputable def openConeHomeomorph : OpenCone ≃ₜ { r : ℝ // 0 < r } × ℝ where
  toFun p := (⟨p.1.rad, ClosedCone.rad_pos_of_ne_apex p.2⟩, p.1.ang)
  invFun q := ⟨.ray q.1.1 q.1.2 q.2, by simp⟩
  left_inv p := by
    apply Subtype.ext
    cases h : p.1 with
    | apex => exact absurd h p.2
    | ray r hr θ =>
      apply ClosedCone.ext_ray
      · dsimp only; rw [ClosedCone.rad_ray, h, ClosedCone.rad_ray]
      · dsimp only; rw [ClosedCone.ang_ray, h, ClosedCone.ang_ray]
  right_inv q := by
    cases q with
    | mk r θ =>
      cases r with
      | mk r hr => simp [ClosedCone.rad_ray, ClosedCone.ang_ray]
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro p
    refine ContinuousAt.prodMk ?_ ?_
    · exact ((LipschitzWith.of_dist_le_mul (f := fun x : OpenCone => x.1.rad) (K := 1)
        fun x y : OpenCone => by
          simpa [Real.dist_eq, Subtype.dist_eq] using ClosedCone.abs_rad_sub_le_dist x.1 y.1).continuous.subtype_mk
        _).continuousAt
    · rw [Metric.continuousAt_iff]
      intro ε hε
      set R := p.1.rad / 2
      have hR : 0 < R := half_pos (ClosedCone.rad_pos_of_ne_apex p.2)
      refine ⟨min R ((2 * R / Real.pi) * ε), lt_min hR (by positivity), fun q hq => ?_⟩
      have hq_R : dist q.1 p.1 < R := lt_of_lt_of_le hq (min_le_left _ _)
      have hq_rad : R ≤ q.1.rad := by
        have h := ClosedCone.abs_rad_sub_le_dist q.1 p.1
        rw [abs_le] at h
        dsimp only [R] at hq_R ⊢
        linarith
      have hp_rad : R ≤ p.1.rad := by dsimp only [R]; linarith [ClosedCone.rad_pos_of_ne_apex p.2]
      have hang := ClosedCone.abs_ang_sub_le_of_dist_lt hR hq_rad hp_rad hq_R
      have hq_eps : dist q.1 p.1 < (2 * R / Real.pi) * ε :=
        lt_of_lt_of_le hq (min_le_right _ _)
      rw [Real.dist_eq]
      calc |q.1.ang - p.1.ang| ≤ (Real.pi / (2 * R)) * dist q.1 p.1 := hang
        _ < (Real.pi / (2 * R)) * ((2 * R / Real.pi) * ε) :=
            mul_lt_mul_of_pos_left hq_eps (by positivity)
        _ = ε := by
            have hne1 : 2 * R ≠ 0 := by positivity
            have hne2 : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro ⟨⟨r₀, hr₀⟩, θ₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    let K : ℝ := Real.sqrt ((r₀ + 1) * r₀) + 1
    have hK : 0 < K := by positivity
    refine ⟨min (min 1 (ε / 2)) (ε / (2 * K)),
      lt_min (lt_min one_pos (by linarith)) (by positivity), fun ⟨⟨r, hr⟩, θ⟩ hq => ?_⟩
    have hr_dist : |r - r₀| < min (min 1 (ε / 2)) (ε / (2 * K)) := by
      have h := lt_of_le_of_lt (le_max_left _ _) hq
      simpa [Subtype.dist_eq, Real.dist_eq] using h
    have hθ_dist : |θ - θ₀| < min (min 1 (ε / 2)) (ε / (2 * K)) := by
      have h := lt_of_le_of_lt (le_max_right _ _) hq
      simpa [Real.dist_eq] using h
    have hr1 : |r - r₀| < 1 := lt_of_lt_of_le hr_dist ((min_le_left _ _).trans (min_le_left _ _))
    have hr2 : |r - r₀| < ε / 2 := lt_of_lt_of_le hr_dist ((min_le_left _ _).trans (min_le_right _ _))
    have hθ2 : |θ - θ₀| < ε / (2 * K) := lt_of_lt_of_le hθ_dist (min_le_right _ _)
    have hr_le : r ≤ r₀ + 1 := by linarith [(abs_lt.mp hr1).2]
    have hsqrt_le : Real.sqrt (r * r₀) ≤ K := by
      have h1 : r * r₀ ≤ (r₀ + 1) * r₀ := by nlinarith
      linarith [Real.sqrt_le_sqrt h1]
    have hbd := ClosedCone.dist_le_rad_add_ang (.ray r hr θ) (.ray r₀ hr₀ θ₀)
    change dist (ClosedCone.ray r hr θ) (ClosedCone.ray r₀ hr₀ θ₀) < ε
    rw [ClosedCone.rad_ray, ClosedCone.rad_ray, ClosedCone.ang_ray, ClosedCone.ang_ray] at hbd
    have hprod : Real.sqrt (r * r₀) * |θ - θ₀| < ε / 2 := by
      calc Real.sqrt (r * r₀) * |θ - θ₀| ≤ K * |θ - θ₀| :=
            mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _)
        _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hθ2 hK
        _ = ε / 2 := by field_simp [hK.ne']
    linarith

lemma openConeHomeomorph_symm_rad (r : { r : ℝ // 0 < r }) (θ : ℝ) :
    (openConeHomeomorph.symm (r, θ)).1.rad = r.1 := rfl

lemma openConeHomeomorph_symm_ang (r : { r : ℝ // 0 < r }) (θ : ℝ) :
    (openConeHomeomorph.symm (r, θ)).1.ang = θ := rfl

noncomputable def posRealHomeomorphReal : { r : ℝ // 0 < r } ≃ₜ ℝ where
  toFun r := Real.log r.1
  invFun s := ⟨Real.exp s, Real.exp_pos s⟩
  left_inv r := Subtype.ext (Real.exp_log r.2)
  right_inv s := Real.log_exp s
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro r
    exact (Real.continuousAt_log r.2.ne').comp continuousAt_subtype_val
  continuous_invFun := Real.continuous_exp.subtype_mk _

lemma simplyConnectedSpace_M2 : SimplyConnectedSpace M2 := by
  let e : M2 ≃ₜ ℂ × (ℝ × ℝ) :=
    (L2Prod.homeomorphProd ℂ OpenCone).trans
      ((Homeomorph.refl ℂ).prodCongr
        (openConeHomeomorph.trans (posRealHomeomorphReal.prodCongr (Homeomorph.refl ℝ))))
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-! ### Section 5: Unitary coordinates on `Configuration 2` and covering map `q2` -/

lemma euclideanSpace_fin2_dist_sq (x y : EuclideanSpace ℂ (Fin 2)) :
    dist x y ^ 2 = ‖x 0 - y 0‖ ^ 2 + ‖x 1 - y 1‖ ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.sq_sqrt (by positivity)]
  rfl

noncomputable def unitaryConfig2 : Configuration 2 ≃ᵢ L2Prod ℂ { w : ℂ // w ≠ 0 } where
  toFun z :=
    ⟨(z.1 0 + z.1 1) / (Real.sqrt 2 : ℂ),
     ⟨(z.1 0 - z.1 1) / (Real.sqrt 2 : ℂ), by
       have hne : z.1 0 ≠ z.1 1 := fun h => by
         have h01 := z.2 h
         exact absurd h01 (by decide)
       have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
         exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
       exact div_ne_zero (sub_ne_zero.mpr hne) hs⟩⟩
  invFun p :=
    ⟨WithLp.toLp 2 ![((p.fst + p.snd.1) / (Real.sqrt 2 : ℂ)),
                     ((p.fst - p.snd.1) / (Real.sqrt 2 : ℂ))], by
       intro i j hij
       fin_cases i <;> fin_cases j
       · rfl
       · exfalso
         change (p.fst + p.snd.1) / (Real.sqrt 2 : ℂ) =
           (p.fst - p.snd.1) / (Real.sqrt 2 : ℂ) at hij
         have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
           exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
         have h2 : p.fst + p.snd.1 = p.fst - p.snd.1 := (div_left_inj' hs).mp hij
         have hw : p.snd.1 = 0 := by
           have : (2 : ℂ) * p.snd.1 = 0 := by linear_combination h2
           exact (mul_eq_zero.mp this).resolve_left (by norm_num)
         exact p.snd.2 hw
       · exfalso
         change (p.fst - p.snd.1) / (Real.sqrt 2 : ℂ) =
           (p.fst + p.snd.1) / (Real.sqrt 2 : ℂ) at hij
         have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
           exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
         have h2 : p.fst - p.snd.1 = p.fst + p.snd.1 := (div_left_inj' hs).mp hij
         have hw : p.snd.1 = 0 := by
           have : (2 : ℂ) * p.snd.1 = 0 := by linear_combination -h2
           exact (mul_eq_zero.mp this).resolve_left (by norm_num)
         exact p.snd.2 hw
       · rfl⟩
  left_inv z := by
    apply Subtype.ext
    ext i
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    fin_cases i
    · change ((z.1 0 + z.1 1) / (Real.sqrt 2 : ℂ) +
        (z.1 0 - z.1 1) / (Real.sqrt 2 : ℂ)) / (Real.sqrt 2 : ℂ) = z.1 0
      field_simp [hne]; rw [hs]; ring
    · change ((z.1 0 + z.1 1) / (Real.sqrt 2 : ℂ) -
        (z.1 0 - z.1 1) / (Real.sqrt 2 : ℂ)) / (Real.sqrt 2 : ℂ) = z.1 1
      field_simp [hne]; rw [hs]; ring
  right_inv p := by
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    apply L2Prod.ext
    · change ((p.fst + p.snd.1) / (Real.sqrt 2 : ℂ) +
        (p.fst - p.snd.1) / (Real.sqrt 2 : ℂ)) / (Real.sqrt 2 : ℂ) = p.fst
      field_simp [hne]; rw [hs]; ring
    · apply Subtype.ext
      change ((p.fst + p.snd.1) / (Real.sqrt 2 : ℂ) -
        (p.fst - p.snd.1) / (Real.sqrt 2 : ℂ)) / (Real.sqrt 2 : ℂ) = p.snd.1
      field_simp [hne]; rw [hs]; ring
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y => ?_
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [L2Prod.dist_sq, Subtype.dist_eq, Subtype.dist_eq, euclideanSpace_fin2_dist_sq]
    change dist ((x.1 0 + x.1 1) / (Real.sqrt 2 : ℂ)) ((y.1 0 + y.1 1) / (Real.sqrt 2 : ℂ)) ^ 2 +
        dist ((x.1 0 - x.1 1) / (Real.sqrt 2 : ℂ)) ((y.1 0 - y.1 1) / (Real.sqrt 2 : ℂ)) ^ 2 =
      ‖x.1 0 - y.1 0‖ ^ 2 + ‖x.1 1 - y.1 1‖ ^ 2
    set a : ℂ := x.1 0 - y.1 0
    set b : ℂ := x.1 1 - y.1 1
    have h1 : (x.1 0 + x.1 1) / (Real.sqrt 2 : ℂ) - (y.1 0 + y.1 1) / (Real.sqrt 2 : ℂ) =
        (a + b) / (Real.sqrt 2 : ℂ) := by dsimp [a, b]; ring
    have h2 : (x.1 0 - x.1 1) / (Real.sqrt 2 : ℂ) - (y.1 0 - y.1 1) / (Real.sqrt 2 : ℂ) =
        (a - b) / (Real.sqrt 2 : ℂ) := by dsimp [a, b]; ring
    have hns : ‖((Real.sqrt 2 : ℝ) : ℂ)‖ = Real.sqrt 2 := by
      rw [Complex.norm_of_nonneg (Real.sqrt_nonneg 2)]
    rw [dist_eq_norm, dist_eq_norm, h1, h2, norm_div, norm_div, hns, div_pow, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpar := parallelogram_law_with_norm ℂ a b
    linarith

noncomputable def polarHomeomorph : { r : ℝ // 0 < r } × Circle ≃ₜ { w : ℂ // w ≠ 0 } where
  toFun p := ⟨(p.1.1 : ℂ) * (p.2 : ℂ), mul_ne_zero (by exact_mod_cast p.1.2.ne') p.2.coe_ne_zero⟩
  invFun w :=
    (⟨‖w.1‖, norm_pos_iff.mpr w.2⟩,
     ⟨w.1 / (‖w.1‖ : ℂ), by
       show w.1 / (‖w.1‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
       rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_of_nonneg (norm_nonneg _),
         div_self (norm_pos_iff.mpr w.2).ne']⟩)
  left_inv p := by
    cases p with
    | mk r u =>
      have hnorm : ‖(r.1 : ℂ) * (u : ℂ)‖ = r.1 := by
        rw [norm_mul, Complex.norm_of_nonneg r.2.le, Circle.norm_coe, mul_one]
      apply Prod.ext
      · apply Subtype.ext; exact hnorm
      · apply Subtype.ext
        change ((r.1 : ℂ) * (u : ℂ)) / (‖(r.1 : ℂ) * (u : ℂ)‖ : ℂ) = (u : ℂ)
        rw [hnorm, mul_div_cancel_left₀ _ (by exact_mod_cast r.2.ne')]
  right_inv w := by
    apply Subtype.ext
    change (‖w.1‖ : ℂ) * (w.1 / (‖w.1‖ : ℂ)) = w.1
    exact mul_div_cancel₀ w.1 (by exact_mod_cast (norm_pos_iff.mpr w.2).ne')
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_norm.comp continuous_subtype_val).subtype_mk _
    · refine Continuous.subtype_mk ?_ _
      exact continuous_subtype_val.div
        (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
        (fun w => by exact_mod_cast (norm_pos_iff.mpr w.2).ne')

lemma isCoveringMap_prod_circleExp (A : Type) [TopologicalSpace A] :
    IsCoveringMap (Prod.map (id : A → A) Circle.exp) := by
  intro ⟨a, z⟩
  obtain ⟨hdisc, U, hzU, hU_open, hpre_open, H, hH⟩ := Circle.isCoveringMap_exp z
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Circle.exp ⁻¹' {z}) ?_
  have hpre_eq : Prod.map (id : A → A) Circle.exp ⁻¹' (Set.univ ×ˢ U) =
      Set.univ ×ˢ (Circle.exp ⁻¹' U) := rfl
  refine ⟨hdisc, Set.univ ×ˢ U, ⟨Set.mem_univ a, hzU⟩, isOpen_univ.prod hU_open,
    by rw [hpre_eq]; exact isOpen_univ.prod hpre_open, ?_⟩
  let e : (Prod.map (id : A → A) Circle.exp ⁻¹' (Set.univ ×ˢ U)) ≃ₜ
      (Set.univ ×ˢ U : Set (A × Circle)) × (Circle.exp ⁻¹' {z}) :=
    { toFun := fun p =>
        let q := H ⟨p.1.2, p.2.2⟩
        (⟨(p.1.1, q.1.1), ⟨Set.mem_univ _, q.1.2⟩⟩, q.2)
      invFun := fun r =>
        let s := H.symm (⟨r.1.1.2, r.1.2.2⟩, r.2)
        ⟨(r.1.1.1, s.1), ⟨Set.mem_univ _, s.2⟩⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact congr_arg Subtype.val (H.symm_apply_apply ⟨p.1.2, p.2.2⟩)
      right_inv := fun r => by
        rcases r with ⟨⟨⟨a', u'⟩, ⟨_, hu'⟩⟩, f'⟩
        dsimp only
        have happ : H (H.symm (⟨u', hu'⟩, f')) = (⟨u', hu'⟩, f') :=
          H.apply_symm_apply (⟨u', hu'⟩, f')
        have h1 : (H (H.symm (⟨u', hu'⟩, f'))).1.1 = u' := congr_arg (fun t => t.1.1) happ
        have h2 : (H (H.symm (⟨u', hu'⟩, f'))).2 = f' := congr_arg Prod.snd happ
        apply Prod.ext
        · apply Subtype.ext
          apply Prod.ext
          · rfl
          · exact h1
        · exact h2
      continuous_toFun := by
        have h1 : Continuous (fun p : Prod.map (id : A → A) Circle.exp ⁻¹' (Set.univ ×ˢ U) =>
            H ⟨p.1.2, p.2.2⟩) :=
          H.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        refine Continuous.prodMk ?_ (continuous_snd.comp h1)
        refine Continuous.subtype_mk ?_ _
        exact (continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_subtype_val.comp (continuous_fst.comp h1))
      continuous_invFun := by
        have h1 : Continuous (fun r : (Set.univ ×ˢ U : Set (A × Circle)) × (Circle.exp ⁻¹' {z}) =>
            H.symm (⟨r.1.1.2, r.1.2.2⟩, r.2)) :=
          H.symm.continuous.comp
            (((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
              continuous_snd)
        refine Continuous.subtype_mk ?_ _
        exact (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp h1) }
  refine ⟨e, fun p => ?_⟩
  apply Prod.ext
  · rfl
  · exact hH ⟨p.1.2, p.2.2⟩

noncomputable def qBase (x : M2) : L2Prod ℂ { w : ℂ // w ≠ 0 } :=
  ⟨x.fst, ⟨(x.snd.1.rad : ℂ) * Complex.exp ((x.snd.1.ang : ℂ) * Complex.I),
    mul_ne_zero (by exact_mod_cast (ClosedCone.rad_pos_of_ne_apex x.snd.2).ne')
      (Complex.exp_ne_zero _)⟩⟩

noncomputable def q2 (x : M2) : Configuration 2 :=
  unitaryConfig2.symm (qBase x)

lemma surjective_q2 : Function.Surjective q2 := by
  intro z
  let p := unitaryConfig2 z
  have hr : 0 < ‖p.snd.1‖ := norm_pos_iff.mpr p.snd.2
  let x : M2 := ⟨p.fst, ⟨.ray ‖p.snd.1‖ hr (Complex.arg p.snd.1), by simp⟩⟩
  refine ⟨x, ?_⟩
  unfold q2
  have hqb : qBase x = p := by
    apply L2Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp only [qBase, x]
      rw [ClosedCone.rad_ray, ClosedCone.ang_ray]
      exact Complex.norm_mul_exp_arg_mul_I p.snd.1
  rw [hqb]
  exact unitaryConfig2.symm_apply_apply z

lemma isCoveringMap_q2 : IsCoveringMap q2 := by
  let eDom : M2 ≃ₜ (ℂ × { r : ℝ // 0 < r }) × ℝ :=
    ((L2Prod.homeomorphProd ℂ OpenCone).trans
      ((Homeomorph.refl ℂ).prodCongr openConeHomeomorph)).trans (Homeomorph.prodAssoc _ _ _).symm
  let eCod : (ℂ × { r : ℝ // 0 < r }) × Circle ≃ₜ Configuration 2 :=
    ((Homeomorph.prodAssoc _ _ _).trans
      (((Homeomorph.refl ℂ).prodCongr polarHomeomorph).trans
        (L2Prod.homeomorphProd ℂ { w : ℂ // w ≠ 0 }).symm)).trans
      unitaryConfig2.symm.toHomeomorph
  have hcomp : q2 = eCod ∘ (Prod.map (id : ℂ × { r : ℝ // 0 < r } → _) Circle.exp) ∘ eDom := by
    funext x
    unfold q2 qBase
    apply congr_arg unitaryConfig2.symm
    apply L2Prod.ext
    · rfl
    · apply Subtype.ext
      change (x.snd.1.rad : ℂ) * Complex.exp ((x.snd.1.ang : ℂ) * Complex.I) =
        (x.snd.1.rad : ℂ) * (Circle.exp x.snd.1.ang : ℂ)
      rw [Circle.coe_exp]
  rw [hcomp]
  exact ((isCoveringMap_prod_circleExp (ℂ × { r : ℝ // 0 < r })).comp_homeomorph eDom).homeomorph_comp
    eCod

lemma localIsometry_q2 :
    ∀ x : M2, ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, dist (q2 y) (q2 z) = dist y z := by
  intro x
  set r₀ := x.snd.1.rad
  have hr₀ : 0 < r₀ := ClosedCone.rad_pos_of_ne_apex x.snd.2
  refine ⟨r₀ / 2, half_pos hr₀, fun y hy z hz => ?_⟩
  rw [q2, q2, unitaryConfig2.symm.dist_eq]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [L2Prod.dist_sq, L2Prod.dist_sq, Subtype.dist_eq, Subtype.dist_eq]
  congr 1
  have hy_cone : dist y.snd.1 x.snd.1 < r₀ / 2 :=
    lt_of_le_of_lt (L2Prod.dist_snd_le y x) (Metric.mem_ball.mp hy)
  have hz_cone : dist z.snd.1 x.snd.1 < r₀ / 2 :=
    lt_of_le_of_lt (L2Prod.dist_snd_le z x) (Metric.mem_ball.mp hz)
  have hy_rad : r₀ / 2 ≤ y.snd.1.rad := by
    have h := ClosedCone.abs_rad_sub_le_dist y.snd.1 x.snd.1
    rw [abs_le] at h; linarith
  have hz_rad : r₀ / 2 ≤ z.snd.1.rad := by
    have h := ClosedCone.abs_rad_sub_le_dist z.snd.1 x.snd.1
    rw [abs_le] at h; linarith
  have hy_ang := ClosedCone.abs_ang_sub_lt_pi_div_two (half_pos hr₀) hy_rad (by linarith) hy_cone
  have hz_ang := ClosedCone.abs_ang_sub_lt_pi_div_two (half_pos hr₀) hz_rad (by linarith) hz_cone
  have hyz_ang : |y.snd.1.ang - z.snd.1.ang| < Real.pi := by
    have htri := abs_sub_le y.snd.1.ang x.snd.1.ang z.snd.1.ang
    rw [abs_sub_comm x.snd.1.ang z.snd.1.ang] at htri
    linarith
  have hang_eq : angleDist y.snd.1.ang z.snd.1.ang = |y.snd.1.ang - z.snd.1.ang| :=
    min_eq_left hyz_ang.le
  dsimp only [qBase]
  rw [dist_eq_norm, norm_polar_sub_sq, ClosedCone.dist_sq, hang_eq, Real.cos_abs]

/-! ### Section 6: `HasLengthMetric M2` -/

lemma hasLengthMetric_M2_of_ang_lt_pi {x y : M2}
    (hlt : |x.snd.1.ang - y.snd.1.ang| < Real.pi) :
    (⨅ γ : Path x y, eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ) ≤ edist x y := by
  set r₁ := x.snd.1.rad
  set r₂ := y.snd.1.rad
  set θ₁ := x.snd.1.ang
  set θ₂ := y.snd.1.ang
  set δθ := θ₂ - θ₁
  have hr₁ : 0 < r₁ := ClosedCone.rad_pos_of_ne_apex x.snd.2
  have hr₂ : 0 < r₂ := ClosedCone.rad_pos_of_ne_apex y.snd.2
  have hδθ_abs : |δθ| < Real.pi := by rwa [abs_sub_comm] at hlt
  have hδθ_gt : -Real.pi < δθ := (abs_lt.mp hδθ_abs).1
  have hδθ_lt : δθ < Real.pi := (abs_lt.mp hδθ_abs).2
  let z₀ : ℂ := (r₁ : ℂ)
  let z₁ : ℂ := (r₂ : ℂ) * Complex.exp ((δθ : ℂ) * Complex.I)
  let z : Set.Icc (0 : ℝ) 1 → ℂ := fun t => ((1 - t.1 : ℝ) : ℂ) * z₀ + (t.1 : ℂ) * z₁
  have hz_re : ∀ t : Set.Icc (0 : ℝ) 1, (z t).re = (1 - t.1) * r₁ + t.1 * (r₂ * Real.cos δθ) := by
    intro t; simp [z, z₀, z₁, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hz_im : ∀ t : Set.Icc (0 : ℝ) 1, (z t).im = t.1 * (r₂ * Real.sin δθ) := by
    intro t; simp [z, z₀, z₁, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hz_slit : ∀ t : Set.Icc (0 : ℝ) 1, z t ∈ Complex.slitPlane := by
    intro t
    rw [Complex.mem_slitPlane_iff]
    by_cases ht0 : t.1 = 0
    · left; rw [hz_re, ht0]; linarith
    have ht_pos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    rcases lt_trichotomy δθ 0 with hneg | hzero | hpos
    · right
      rw [hz_im]
      have hsin : Real.sin δθ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hneg hδθ_gt
      exact (mul_neg_of_pos_of_neg ht_pos (mul_neg_of_pos_of_neg hr₂ hsin)).ne
    · left
      rw [hz_re, hzero, Real.cos_zero, mul_one]
      have h1mt : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
      nlinarith
    · right
      rw [hz_im]
      have hsin : 0 < Real.sin δθ := Real.sin_pos_of_pos_of_lt_pi hpos hδθ_lt
      exact (mul_pos ht_pos (mul_pos hr₂ hsin)).ne'
  have hz_ne : ∀ t : Set.Icc (0 : ℝ) 1, z t ≠ 0 :=
    fun t => Complex.slitPlane_ne_zero (hz_slit t)
  have hz_arg_bounds : ∀ t : Set.Icc (0 : ℝ) 1,
      min 0 δθ ≤ Complex.arg (z t) ∧ Complex.arg (z t) ≤ max 0 δθ := by
    intro t
    have hnorm : 0 < ‖z t‖ := norm_pos_iff.mpr (hz_ne t)
    have hcos : ‖z t‖ * Real.cos (Complex.arg (z t)) = (z t).re := by
      rw [Complex.cos_arg (hz_ne t), mul_div_cancel₀ _ hnorm.ne']
    have hsin : ‖z t‖ * Real.sin (Complex.arg (z t)) = (z t).im := by
      rw [Complex.sin_arg, mul_div_cancel₀ _ hnorm.ne']
    have hlt_pi : Complex.arg (z t) < Real.pi := by
      rcases (Complex.arg_le_pi (z t)).eq_or_lt with heq | hlt'
      · exfalso
        have hsl := hz_slit t
        rw [Complex.mem_slitPlane_iff] at hsl
        have him0 : (z t).im = 0 := by
          have := hsin; rw [heq, Real.sin_pi, mul_zero] at this; exact this.symm
        have hre_neg : (z t).re < 0 := by
          have := hcos; rw [heq, Real.cos_pi] at this; linarith
        rcases hsl with hpos | hne
        · linarith
        · exact hne him0
      · exact hlt'
    have hgt_neg_pi : -Real.pi < Complex.arg (z t) := Complex.neg_pi_lt_arg (z t)
    rcases lt_trichotomy δθ 0 with hneg | hzero | hpos
    · rw [min_eq_right hneg.le, max_eq_left hneg.le]
      have hsinδ : Real.sin δθ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hneg hδθ_gt
      have him_nonpos : (z t).im ≤ 0 := by
        rw [hz_im]; exact mul_nonpos_of_nonneg_of_nonpos t.2.1 (mul_nonpos_of_nonneg_of_nonpos hr₂.le hsinδ.le)
      have harg_nonpos : Complex.arg (z t) ≤ 0 := by
        by_contra hgt0
        push Not at hgt0
        have hsin_pos : 0 < Real.sin (Complex.arg (z t)) :=
          Real.sin_pos_of_pos_of_lt_pi hgt0 hlt_pi
        nlinarith
      have hsin_diff : ‖z t‖ * Real.sin (Complex.arg (z t) - δθ) = -(1 - t.1) * r₁ * Real.sin δθ := by
        rw [Real.sin_sub]
        have hre' := hz_re t; have him' := hz_im t
        linear_combination Real.cos δθ * hsin - Real.sin δθ * hcos +
          Real.cos δθ * him' - Real.sin δθ * hre'
      have hdiff_nonneg : 0 ≤ Real.sin (Complex.arg (z t) - δθ) := by
        have h1 : 0 ≤ -(1 - t.1) * r₁ * Real.sin δθ := by
          have : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
          nlinarith [mul_nonneg this hr₁.le]
        nlinarith
      have harg_ge : δθ ≤ Complex.arg (z t) := by
        by_contra hltδ
        push Not at hltδ
        have hneg_sin : Real.sin (Complex.arg (z t) - δθ) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
        linarith
      exact ⟨harg_ge, harg_nonpos⟩
    · rw [hzero, min_self, max_self]
      have hre_pos : 0 < (z t).re := by
        rw [hz_re, hzero, Real.cos_zero, mul_one]
        have h1mt : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
        rcases t.2.1.eq_or_lt with ht0 | htpos
        · rw [← ht0]; linarith
        · nlinarith
      have him0 : (z t).im = 0 := by rw [hz_im, hzero, Real.sin_zero, mul_zero, mul_zero]
      have hz_real : z t = (((z t).re : ℝ) : ℂ) := Complex.ext rfl (by simp [him0])
      rw [hz_real, Complex.arg_ofReal_of_nonneg hre_pos.le]
      exact ⟨le_rfl, le_rfl⟩
    · rw [min_eq_left hpos.le, max_eq_right hpos.le]
      have hsinδ : 0 < Real.sin δθ := Real.sin_pos_of_pos_of_lt_pi hpos hδθ_lt
      have him_nonneg : 0 ≤ (z t).im := by
        rw [hz_im]; exact mul_nonneg t.2.1 (mul_nonneg hr₂.le hsinδ.le)
      have harg_nonneg : 0 ≤ Complex.arg (z t) := by
        by_contra hlt0
        push Not at hlt0
        have hsin_neg : Real.sin (Complex.arg (z t)) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt hlt0 hgt_neg_pi
        nlinarith
      have hsin_diff : ‖z t‖ * Real.sin (δθ - Complex.arg (z t)) = (1 - t.1) * r₁ * Real.sin δθ := by
        rw [Real.sin_sub]
        have hre' := hz_re t; have him' := hz_im t
        linear_combination Real.sin δθ * hcos - Real.cos δθ * hsin +
          Real.sin δθ * hre' - Real.cos δθ * him'
      have hdiff_nonneg : 0 ≤ Real.sin (δθ - Complex.arg (z t)) := by
        have h1 : 0 ≤ (1 - t.1) * r₁ * Real.sin δθ :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) hr₁.le) hsinδ.le
        nlinarith
      have harg_le : Complex.arg (z t) ≤ δθ := by
        by_contra hgtδ
        push Not at hgtδ
        have hneg_sin : Real.sin (δθ - Complex.arg (z t)) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
        linarith
      exact ⟨harg_nonneg, harg_le⟩
  have hz_cont : Continuous z := by
    dsimp [z]
    fun_prop
  have harg_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => Complex.arg (z t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (Complex.continuousAt_arg (hz_slit t)).comp hz_cont.continuousAt
  let pPath : Set.Icc (0 : ℝ) 1 → OpenCone := fun t =>
    openConeHomeomorph.symm (⟨‖z t‖, norm_pos_iff.mpr (hz_ne t)⟩, θ₁ + Complex.arg (z t))
  have hpPath_cont : Continuous pPath := by
    refine openConeHomeomorph.symm.continuous.comp ?_
    exact ((continuous_norm.comp hz_cont).subtype_mk _).prodMk (continuous_const.add harg_cont)
  have hpPath_0 : pPath 0 = x.snd := by
    apply Subtype.ext
    have hz0 : z 0 = (r₁ : ℂ) := by simp [z, z₀]
    have hnorm0 : ‖z 0‖ = r₁ := by rw [hz0, Complex.norm_of_nonneg hr₁.le]
    have harg0 : Complex.arg (z 0) = 0 := by rw [hz0, Complex.arg_ofReal_of_nonneg hr₁.le]
    apply ClosedCone.ext_ray
    · rw [openConeHomeomorph_symm_rad]; exact hnorm0
    · rw [openConeHomeomorph_symm_ang, harg0, add_zero]
  have hpPath_1 : pPath 1 = y.snd := by
    apply Subtype.ext
    have hz1 : z 1 = z₁ := by simp [z]
    have hnorm1 : ‖z 1‖ = r₂ := by
      rw [hz1]; dsimp only [z₁]
      rw [norm_mul, Complex.norm_of_nonneg hr₂.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have harg1 : Complex.arg (z 1) = δθ := by
      rw [hz1]
      have hz1_eq : z₁ = (r₂ : ℂ) * (Complex.cos δθ + Complex.sin δθ * Complex.I) := by
        simp [z₁, Complex.exp_mul_I]
      rw [hz1_eq]
      exact Complex.arg_mul_cos_add_sin_mul_I hr₂ ⟨hδθ_gt, hδθ_lt.le⟩
    apply ClosedCone.ext_ray
    · rw [openConeHomeomorph_symm_rad]; exact hnorm1
    · rw [openConeHomeomorph_symm_ang, harg1]; dsimp only [δθ]; ring
  let γ : Path x y :=
    { toFun := fun t => ⟨(1 - t.1) • x.fst + t.1 • y.fst, pPath t⟩
      continuous_toFun :=
        (L2Prod.homeomorphProd ℂ OpenCone).symm.continuous.comp
          ((by fun_prop : Continuous fun t : Set.Icc (0 : ℝ) 1 =>
            (1 - t.1) • x.fst + t.1 • y.fst).prodMk hpPath_cont)
      source' := L2Prod.ext (by simp) hpPath_0
      target' := L2Prod.ext (by simp) hpPath_1 }
  have hp_dist : ∀ s t : Set.Icc (0 : ℝ) 1,
      dist (pPath s) (pPath t) = |s.1 - t.1| * dist x.snd y.snd := by
    intro s t
    have hdiff_ang : |Complex.arg (z s) - Complex.arg (z t)| < Real.pi := by
      have hs := hz_arg_bounds s
      have ht := hz_arg_bounds t
      have hmax_sub : max 0 δθ - min 0 δθ = |δθ| := by
        rcases le_total 0 δθ with h | h
        · rw [max_eq_right h, min_eq_left h, sub_zero, abs_of_nonneg h]
        · rw [max_eq_left h, min_eq_right h, zero_sub, abs_of_nonpos h]
      rw [abs_lt]
      constructor <;> linarith
    have hsq : dist (pPath s) (pPath t) ^ 2 = (|s.1 - t.1| * dist x.snd y.snd) ^ 2 := by
      rw [Subtype.dist_eq, ClosedCone.dist_sq]
      dsimp only [pPath]
      rw [openConeHomeomorph_symm_rad, openConeHomeomorph_symm_rad,
        openConeHomeomorph_symm_ang, openConeHomeomorph_symm_ang]
      have hang_st : angleDist (θ₁ + Complex.arg (z s)) (θ₁ + Complex.arg (z t)) =
          |Complex.arg (z s) - Complex.arg (z t)| := by
        unfold angleDist
        have : θ₁ + Complex.arg (z s) - (θ₁ + Complex.arg (z t)) =
            Complex.arg (z s) - Complex.arg (z t) := by ring
        rw [this, min_eq_left hdiff_ang.le]
      rw [hang_st, Real.cos_abs, ← norm_polar_sub_sq,
        Complex.norm_mul_exp_arg_mul_I (z s), Complex.norm_mul_exp_arg_mul_I (z t)]
      have hz_sub : z s - z t = ((s.1 - t.1 : ℝ) : ℂ) * (z₁ - z₀) := by
        dsimp [z]; push_cast; ring
      rw [hz_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow]
      congr 1
      have hxy : ‖z₁ - z₀‖ ^ 2 = dist x.snd y.snd ^ 2 := by
        have h0 : z₀ = (r₁ : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by simp [z₀]
        dsimp only [z₁]
        rw [h0, norm_polar_sub_sq, Subtype.dist_eq, ClosedCone.dist_sq]
        have hang_xy : angleDist θ₁ θ₂ = |δθ| := by
          unfold angleDist
          rw [abs_sub_comm, min_eq_left hδθ_abs.le]
        rw [hang_xy, sub_zero, Real.cos_abs]
        ring
      exact hxy
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hγ_lip : ∀ s ∈ Set.Icc (0 : Set.Icc (0 : ℝ) 1) 1,
      ∀ t ∈ Set.Icc (0 : Set.Icc (0 : ℝ) 1) 1,
      dist (γ s) (γ t) ≤ dist x y * |s.1 - t.1| := by
    intro s _ t _
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    rw [L2Prod.dist_sq, mul_pow, L2Prod.dist_sq]
    have hfst : dist ((1 - s.1) • x.fst + s.1 • y.fst) ((1 - t.1) • x.fst + t.1 • y.fst) =
        |s.1 - t.1| * dist x.fst y.fst := by
      have hsub : ((1 - s.1) • x.fst + s.1 • y.fst) - ((1 - t.1) • x.fst + t.1 • y.fst) =
          (s.1 - t.1) • (y.fst - x.fst) := by
        simp only [sub_smul, one_smul, smul_sub]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, norm_sub_rev, dist_eq_norm]
    change dist ((1 - s.1) • x.fst + s.1 • y.fst) ((1 - t.1) • x.fst + t.1 • y.fst) ^ 2 +
        dist (pPath s) (pPath t) ^ 2 ≤ _
    rw [hfst, hp_dist s t]
    ring_nf
    exact le_rfl
  have huniv : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) =
      Set.Icc (0 : Set.Icc (0 : ℝ) 1) 1 := by
    ext t; exact ⟨fun _ => ⟨t.2.1, t.2.2⟩, fun _ => Set.mem_univ t⟩
  have hvar : eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ ≤ edist x y := by
    rw [huniv, edist_dist]
    have h := eVariationOn_Icc_le_of_dist_le (fun t : Set.Icc (0 : ℝ) 1 => γ t)
      (a := (0 : Set.Icc (0 : ℝ) 1)) (b := (1 : Set.Icc (0 : ℝ) 1))
      dist_nonneg hγ_lip
    simpa using h
  exact (iInf_le _ γ).trans hvar

lemma hasLengthMetric_M2_of_ang_ge_pi {x y : M2}
    (hge : Real.pi ≤ |x.snd.1.ang - y.snd.1.ang|) :
    (⨅ γ : Path x y, eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ) ≤ edist x y := by
  set r₁ := x.snd.1.rad
  set r₂ := y.snd.1.rad
  set θ₁ := x.snd.1.ang
  set θ₂ := y.snd.1.ang
  have hr₁ : 0 < r₁ := ClosedCone.rad_pos_of_ne_apex x.snd.2
  have hr₂ : 0 < r₂ := ClosedCone.rad_pos_of_ne_apex y.snd.2
  have hd_cone : dist x.snd y.snd = r₁ + r₂ := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [Subtype.dist_eq, ClosedCone.dist_sq, show angleDist θ₁ θ₂ = Real.pi from min_eq_right hge,
      Real.cos_pi]
    ring
  have hstep : ∀ δ : ℝ, 0 < δ → δ < min r₁ r₂ →
      (⨅ γ : Path x y, eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ) ≤
        ENNReal.ofReal (Real.sqrt (dist x.fst y.fst ^ 2 +
          ((r₁ - δ) + δ * |θ₂ - θ₁| + (r₂ - δ)) ^ 2)) := by
    intro δ hδ hδ_lt
    have hδ1 : δ < r₁ := lt_of_lt_of_le hδ_lt (min_le_left _ _)
    have hδ2 : δ < r₂ := lt_of_lt_of_le hδ_lt (min_le_right _ _)
    set L₁ := r₁ - δ
    set L₂ := δ * |θ₂ - θ₁|
    set L₃ := r₂ - δ
    set L := L₁ + L₂ + L₃
    have hL₁ : 0 < L₁ := sub_pos.mpr hδ1
    have hL₂ : 0 < L₂ := mul_pos hδ (by rw [abs_sub_comm]; linarith [Real.pi_pos])
    have hL₃ : 0 < L₃ := sub_pos.mpr hδ2
    have hL : 0 < L := by linarith
    set s₁ : ℝ := L₁ / L
    set s₂ : ℝ := (L₁ + L₂) / L
    have hs₁0 : 0 ≤ s₁ := by positivity
    have hs₁₂ : s₁ ≤ s₂ := div_le_div_of_nonneg_right (by linarith) hL.le
    have hs₂1 : s₂ ≤ 1 := (div_le_one hL).mpr (by linarith)
    let rFun : ℝ → ℝ := fun t =>
      if t ≤ s₁ then r₁ - t * L
      else if t ≤ s₂ then δ
      else δ + (t - s₂) * L
    let θFun : ℝ → ℝ := fun t =>
      if t ≤ s₁ then θ₁
      else if t ≤ s₂ then θ₁ + ((t - s₁) / (s₂ - s₁)) * (θ₂ - θ₁)
      else θ₂
    have hs₂_sub_s₁ : s₂ - s₁ = L₂ / L := by dsimp [s₁, s₂]; ring
    have hs₂_sub_s₁_pos : 0 < s₂ - s₁ := by rw [hs₂_sub_s₁]; positivity
    have hrFun_pos : ∀ t : Set.Icc (0 : ℝ) 1, 0 < rFun t.1 := by
      intro t
      dsimp [rFun]
      split_ifs with h1 h2
      · have : t.1 * L ≤ L₁ := by
          have := mul_le_mul_of_nonneg_right h1 hL.le
          rwa [div_mul_cancel₀ _ hL.ne'] at this
        linarith
      · exact hδ
      · push Not at h2
        have : 0 < (t.1 - s₂) * L := mul_pos (sub_pos.mpr h2) hL
        linarith
    have hrFun_cont : Continuous rFun := by
      have h1 : Continuous (fun t : ℝ => if t ≤ s₂ then δ else δ + (t - s₂) * L) :=
        Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const
          (fun t ht => by simp [ht])
      refine Continuous.if_le (by fun_prop) h1 continuous_id continuous_const (fun t ht => ?_)
      rw [ht, if_pos hs₁₂]
      dsimp [s₁]
      rw [div_mul_cancel₀ _ hL.ne']
      dsimp [L₁]; ring
    have hθFun_cont : Continuous θFun := by
      have h1 : Continuous (fun t : ℝ =>
          if t ≤ s₂ then θ₁ + ((t - s₁) / (s₂ - s₁)) * (θ₂ - θ₁) else θ₂) :=
        Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
          (fun t ht => by
            rw [ht, div_self hs₂_sub_s₁_pos.ne', one_mul]; ring)
      refine Continuous.if_le continuous_const h1 continuous_id continuous_const (fun t ht => ?_)
      rw [ht, if_pos hs₁₂]
      simp
    let pPath : Set.Icc (0 : ℝ) 1 → OpenCone := fun t =>
      openConeHomeomorph.symm (⟨rFun t.1, hrFun_pos t⟩, θFun t.1)
    have hpPath_cont : Continuous pPath :=
      openConeHomeomorph.symm.continuous.comp
        (((hrFun_cont.comp continuous_subtype_val).subtype_mk _).prodMk
          (hθFun_cont.comp continuous_subtype_val))
    let γ : Path x y :=
      { toFun := fun t => ⟨(1 - t.1) • x.fst + t.1 • y.fst, pPath t⟩
        continuous_toFun :=
          (L2Prod.homeomorphProd ℂ OpenCone).symm.continuous.comp
            ((by fun_prop : Continuous fun t : Set.Icc (0 : ℝ) 1 =>
              (1 - t.1) • x.fst + t.1 • y.fst).prodMk hpPath_cont)
        source' := L2Prod.ext (by simp) (by
          apply Subtype.ext
          apply ClosedCone.ext_ray
          · dsimp only [pPath]
            rw [openConeHomeomorph_symm_rad]
            simp only [rFun, Set.Icc.coe_zero, if_pos hs₁0, zero_mul, sub_zero]
            rfl
          · dsimp only [pPath]
            rw [openConeHomeomorph_symm_ang]
            simp only [θFun, Set.Icc.coe_zero, if_pos hs₁0]
            rfl)
        target' := L2Prod.ext (by simp) (by
          apply Subtype.ext
          have hs₂_lt1 : s₂ < 1 := (div_lt_one hL).mpr (by linarith)
          have hs₁_lt1 : s₁ < 1 := lt_of_le_of_lt hs₁₂ hs₂_lt1
          apply ClosedCone.ext_ray
          · dsimp only [pPath]
            rw [openConeHomeomorph_symm_rad]
            simp only [rFun, Set.Icc.coe_one, if_neg (not_le.mpr hs₁_lt1),
              if_neg (not_le.mpr hs₂_lt1)]
            have : (1 - s₂) * L = L₃ := by
              dsimp [s₂, L]; field_simp [hL.ne']; ring
            rw [this]; dsimp [L₃]; ring
          · dsimp only [pPath]
            rw [openConeHomeomorph_symm_ang]
            simp only [θFun, Set.Icc.coe_one, if_neg (not_le.mpr hs₁_lt1),
              if_neg (not_le.mpr hs₂_lt1)]
            rfl) }
    set K := Real.sqrt (dist x.fst y.fst ^ 2 + L ^ 2)
    have hK_nonneg : 0 ≤ K := Real.sqrt_nonneg _
    have hfst_dist : ∀ s t : Set.Icc (0 : ℝ) 1,
        dist ((1 - s.1) • x.fst + s.1 • y.fst) ((1 - t.1) • x.fst + t.1 • y.fst) =
          dist x.fst y.fst * |s.1 - t.1| := by
      intro s t
      have hsub : ((1 - s.1) • x.fst + s.1 • y.fst) - ((1 - t.1) • x.fst + t.1 • y.fst) =
          (s.1 - t.1) • (y.fst - x.fst) := by
        simp only [sub_smul, one_smul, smul_sub]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, norm_sub_rev, dist_eq_norm, mul_comm]
    have hpiece_bound : ∀ {a b : Set.Icc (0 : ℝ) 1},
        (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, dist (pPath s) (pPath t) ≤ L * |s.1 - t.1|) →
        eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) (Set.Icc a b) ≤
          ENNReal.ofReal (K * (b.1 - a.1)) := by
      intro a b hplip
      refine eVariationOn_Icc_le_of_dist_le (fun t : Set.Icc (0 : ℝ) 1 => γ t) hK_nonneg
        (fun s hs t ht => ?_)
      apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
      rw [L2Prod.dist_sq, mul_pow, Real.sq_sqrt (by positivity)]
      change dist ((1 - s.1) • x.fst + s.1 • y.fst) ((1 - t.1) • x.fst + t.1 • y.fst) ^ 2 +
          dist (pPath s) (pPath t) ^ 2 ≤ _
      rw [hfst_dist s t]
      have hp := hplip s hs t ht
      have hpsq : dist (pPath s) (pPath t) ^ 2 ≤ (L * |s.1 - t.1|) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hp 2
      nlinarith
    let a₀ : Set.Icc (0 : ℝ) 1 := 0
    let a₁ : Set.Icc (0 : ℝ) 1 := ⟨s₁, ⟨hs₁0, hs₁₂.trans hs₂1⟩⟩
    let a₂ : Set.Icc (0 : ℝ) 1 := ⟨s₂, ⟨hs₁0.trans hs₁₂, hs₂1⟩⟩
    let a₃ : Set.Icc (0 : ℝ) 1 := 1
    have hp1 : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc a₀ a₁,
        dist (pPath s) (pPath t) ≤ L * |s.1 - t.1| := by
      intro s hs t ht
      refine (ClosedCone.dist_le_rad_add_ang (pPath s).1 (pPath t).1).trans ?_
      have hs' : s.1 ≤ s₁ := hs.2
      have ht' : t.1 ≤ s₁ := ht.2
      dsimp only [pPath]
      rw [openConeHomeomorph_symm_rad, openConeHomeomorph_symm_rad,
        openConeHomeomorph_symm_ang, openConeHomeomorph_symm_ang]
      simp only [rFun, θFun, if_pos hs', if_pos ht', sub_self, abs_zero, mul_zero, add_zero]
      have hdiff : r₁ - s.1 * L - (r₁ - t.1 * L) = -(s.1 - t.1) * L := by ring
      rw [hdiff, abs_mul, abs_neg, abs_of_pos hL, mul_comm]
    have hp2 : ∀ s ∈ Set.Icc a₁ a₂, ∀ t ∈ Set.Icc a₁ a₂,
        dist (pPath s) (pPath t) ≤ L * |s.1 - t.1| := by
      intro s hs t ht
      have hr_eq : ∀ u ∈ Set.Icc a₁ a₂, rFun u.1 = δ := by
        intro u hu
        dsimp [rFun]
        split_ifs with h1 h2
        · have hu1 : u.1 = s₁ := le_antisymm h1 hu.1
          rw [hu1]; dsimp [s₁]; rw [div_mul_cancel₀ _ hL.ne']; dsimp [L₁]; ring
        · rfl
        · exact absurd hu.2 h2
      have hθ_eq : ∀ u ∈ Set.Icc a₁ a₂,
          θFun u.1 = θ₁ + ((u.1 - s₁) / (s₂ - s₁)) * (θ₂ - θ₁) := by
        intro u hu
        dsimp [θFun]
        split_ifs with h1 h2
        · have hu1 : u.1 = s₁ := le_antisymm h1 hu.1
          rw [hu1]; simp
        · rfl
        · exact absurd hu.2 h2
      refine (ClosedCone.dist_le_rad_add_ang (pPath s).1 (pPath t).1).trans ?_
      dsimp only [pPath]
      rw [openConeHomeomorph_symm_rad, openConeHomeomorph_symm_rad,
        openConeHomeomorph_symm_ang, openConeHomeomorph_symm_ang]
      dsimp only
      rw [hr_eq s hs, hr_eq t ht, hθ_eq s hs, hθ_eq t ht, sub_self, abs_zero, zero_add,
        Real.sqrt_mul_self hδ.le]
      have hdiff : θ₁ + (s.1 - s₁) / (s₂ - s₁) * (θ₂ - θ₁) -
          (θ₁ + (t.1 - s₁) / (s₂ - s₁) * (θ₂ - θ₁)) =
          ((s.1 - t.1) / (s₂ - s₁)) * (θ₂ - θ₁) := by ring
      rw [hdiff, abs_mul, abs_div, abs_of_pos hs₂_sub_s₁_pos]
      have hcoef : δ * (|s.1 - t.1| / (s₂ - s₁) * |θ₂ - θ₁|) = L * |s.1 - t.1| := by
        rw [hs₂_sub_s₁]
        have hL₂_eq : δ * |θ₂ - θ₁| = L₂ := rfl
        field_simp [hL.ne', hL₂.ne']
        nlinarith [hL₂_eq]
      rw [hcoef]
    have hp3 : ∀ s ∈ Set.Icc a₂ a₃, ∀ t ∈ Set.Icc a₂ a₃,
        dist (pPath s) (pPath t) ≤ L * |s.1 - t.1| := by
      intro s hs t ht
      have hr_eq : ∀ u ∈ Set.Icc a₂ a₃, rFun u.1 = δ + (u.1 - s₂) * L := by
        intro u hu
        dsimp [rFun]
        split_ifs with h1 h2
        · have hu2 : u.1 = s₂ := le_antisymm (h1.trans hs₁₂) hu.1
          have h12 : s₁ = s₂ := le_antisymm hs₁₂ (hu2 ▸ h1)
          linarith [hs₂_sub_s₁_pos]
        · have hu2 : u.1 = s₂ := le_antisymm h2 hu.1
          rw [hu2]; ring
        · rfl
      have hθ_eq : ∀ u ∈ Set.Icc a₂ a₃, θFun u.1 = θ₂ := by
        intro u hu
        dsimp [θFun]
        split_ifs with h1 h2
        · have hu2 : u.1 = s₂ := le_antisymm (h1.trans hs₁₂) hu.1
          have h12 : s₁ = s₂ := le_antisymm hs₁₂ (hu2 ▸ h1)
          linarith [hs₂_sub_s₁_pos]
        · have hu2 : u.1 = s₂ := le_antisymm h2 hu.1
          rw [hu2, div_self hs₂_sub_s₁_pos.ne', one_mul]; ring
        · rfl
      refine (ClosedCone.dist_le_rad_add_ang (pPath s).1 (pPath t).1).trans ?_
      dsimp only [pPath]
      rw [openConeHomeomorph_symm_rad, openConeHomeomorph_symm_rad,
        openConeHomeomorph_symm_ang, openConeHomeomorph_symm_ang]
      dsimp only
      rw [hr_eq s hs, hr_eq t ht, hθ_eq s hs, hθ_eq t ht, sub_self, abs_zero, mul_zero,
        add_zero]
      have hdiff : δ + (s.1 - s₂) * L - (δ + (t.1 - s₂) * L) = (s.1 - t.1) * L := by ring
      rw [hdiff, abs_mul, abs_of_pos hL, mul_comm]
    have hv1 := hpiece_bound hp1
    have hv2 := hpiece_bound hp2
    have hv3 := hpiece_bound hp3
    have hsplit1 : eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) (Set.Icc a₀ a₂) =
        eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) (Set.Icc a₀ a₁) +
        eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) (Set.Icc a₁ a₂) := by
      have h := eVariationOn.Icc_add_Icc (fun t : Set.Icc (0 : ℝ) 1 => γ t)
        (s := Set.univ) (a := a₀) (b := a₁) (c := a₂) hs₁0 hs₁₂ (Set.mem_univ _)
      simpa using h.symm
    have hsplit2 : eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) (Set.Icc a₀ a₃) =
        eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) (Set.Icc a₀ a₂) +
        eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) (Set.Icc a₂ a₃) := by
      have h := eVariationOn.Icc_add_Icc (fun t : Set.Icc (0 : ℝ) 1 => γ t)
        (s := Set.univ) (a := a₀) (b := a₂) (c := a₃) (hs₁0.trans hs₁₂) hs₂1 (Set.mem_univ _)
      simpa using h.symm
    have huniv : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = Set.Icc a₀ a₃ := by
      ext t; exact ⟨fun _ => ⟨t.2.1, t.2.2⟩, fun _ => Set.mem_univ t⟩
    have htot : eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ ≤ ENNReal.ofReal K := by
      rw [huniv, hsplit2, hsplit1]
      calc eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) (Set.Icc a₀ a₁) +
            eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) (Set.Icc a₁ a₂) +
            eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) (Set.Icc a₂ a₃)
          ≤ ENNReal.ofReal (K * (a₁.1 - a₀.1)) + ENNReal.ofReal (K * (a₂.1 - a₁.1)) +
              ENNReal.ofReal (K * (a₃.1 - a₂.1)) := add_le_add (add_le_add hv1 hv2) hv3
        _ = ENNReal.ofReal (K * (a₁.1 - a₀.1) + K * (a₂.1 - a₁.1) + K * (a₃.1 - a₂.1)) := by
            have h01 : 0 ≤ K * (a₁.1 - a₀.1) := mul_nonneg hK_nonneg (sub_nonneg.mpr hs₁0)
            have h12 : 0 ≤ K * (a₂.1 - a₁.1) := mul_nonneg hK_nonneg (sub_nonneg.mpr hs₁₂)
            have h23 : 0 ≤ K * (a₃.1 - a₂.1) := mul_nonneg hK_nonneg (sub_nonneg.mpr hs₂1)
            rw [← ENNReal.ofReal_add h01 h12, ← ENNReal.ofReal_add (add_nonneg h01 h12) h23]
        _ = ENNReal.ofReal K := by
            congr 1
            have ha0 : a₀.1 = 0 := rfl
            have ha3 : a₃.1 = 1 := rfl
            rw [ha0, ha3]
            ring
    exact (iInf_le _ γ).trans htot
  rw [edist_dist]
  have hval : dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + (r₁ + r₂) ^ 2) := by
    rw [L2Prod.dist_eq, hd_cone]
  rw [hval]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hcont : Continuous fun δ : ℝ =>
      Real.sqrt (dist x.fst y.fst ^ 2 + ((r₁ - δ) + δ * |θ₂ - θ₁| + (r₂ - δ)) ^ 2) := by
    fun_prop
  have h0 : Real.sqrt (dist x.fst y.fst ^ 2 + ((r₁ - 0) + 0 * |θ₂ - θ₁| + (r₂ - 0)) ^ 2) =
      Real.sqrt (dist x.fst y.fst ^ 2 + (r₁ + r₂) ^ 2) := by
    congr 1; ring
  have hε_real : 0 < (min ε 1).toReal := by
    have hmin_ne0 : min ε 1 ≠ 0 := (lt_min hε zero_lt_one).ne'
    have hmin_netop : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    exact ENNReal.toReal_pos hmin_ne0 hmin_netop
  obtain ⟨η, hη, hη_close⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (min ε 1).toReal hε_real
  let δ := min (η / 2) (min r₁ r₂ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hη) (half_pos (lt_min hr₁ hr₂))
  have hδ_lt : δ < min r₁ r₂ :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (lt_min hr₁ hr₂))
  have hδ_eta : dist δ 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  have hclose := hη_close hδ_eta
  rw [h0, Real.dist_eq, abs_lt] at hclose
  have hbound : Real.sqrt (dist x.fst y.fst ^ 2 + ((r₁ - δ) + δ * |θ₂ - θ₁| + (r₂ - δ)) ^ 2) ≤
      Real.sqrt (dist x.fst y.fst ^ 2 + (r₁ + r₂) ^ 2) + (min ε 1).toReal := by linarith
  calc (⨅ γ : Path x y, eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ)
      ≤ ENNReal.ofReal (Real.sqrt (dist x.fst y.fst ^ 2 +
          ((r₁ - δ) + δ * |θ₂ - θ₁| + (r₂ - δ)) ^ 2)) := hstep δ hδ_pos hδ_lt
    _ ≤ ENNReal.ofReal (Real.sqrt (dist x.fst y.fst ^ 2 + (r₁ + r₂) ^ 2) + (min ε 1).toReal) :=
        ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal (Real.sqrt (dist x.fst y.fst ^ 2 + (r₁ + r₂) ^ 2)) +
          ENNReal.ofReal (min ε 1).toReal :=
        ENNReal.ofReal_add (Real.sqrt_nonneg _) hε_real.le
    _ ≤ ENNReal.ofReal (Real.sqrt (dist x.fst y.fst ^ 2 + (r₁ + r₂) ^ 2)) + ε := by
        gcongr
        rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
        exact min_le_left _ _

lemma hasLengthMetric_M2 : HasLengthMetric M2 := by
  intro x y
  apply le_antisymm
  · apply le_iInf
    intro γ
    have h := eVariationOn.edist_le (fun t : Set.Icc (0 : ℝ) 1 => γ t)
      (Set.mem_univ (0 : Set.Icc (0 : ℝ) 1)) (Set.mem_univ (1 : Set.Icc (0 : ℝ) 1))
    simpa [γ.source, γ.target] using h
  · by_cases hlt : |x.snd.1.ang - y.snd.1.ang| < Real.pi
    · exact hasLengthMetric_M2_of_ang_lt_pi hlt
    · exact hasLengthMetric_M2_of_ang_ge_pi (le_of_not_gt hlt)

lemma hasNonpositiveCurvature_compM2 : HasNonpositiveCurvature CompM2 :=
  hasNonpositiveCurvature_l2_prod
    { toFun := fun p => (p.fst, p.snd)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun p q => L2Prod.dist_sq p q)
    (hasNonpositiveCurvature_of_innerProductSpace (𝕜 := ℂ) ℂ)
    hasNonpositiveCurvature_closedCone

end Braid2

theorem OMA.solution : OMA.R_arxiv_2610_27437_R1.H1 := by
  intro X _ _ p _ hp_cov hp_loc hp_len
  have : SimplyConnectedSpace Braid2.M2 := Braid2.simplyConnectedSpace_M2
  have : LocallyPathConnectedSpace (OMA.S_arxiv_2610_27437.Configuration 2) :=
    OMA.R_arxiv_2610_27437_R1.locallyPathConnectedSpace_configuration 2
  obtain ⟨eX, _⟩ := OMA.R_arxiv_2610_27437_R1.exists_isometryEquiv_of_universal_cover
    p Braid2.q2 hp_cov hp_loc hp_len
    Braid2.surjective_q2 Braid2.isCoveringMap_q2 Braid2.localIsometry_q2 Braid2.hasLengthMetric_M2
  have hcomp_iso : Isometry (Braid2.embedM2 ∘ eX) := Braid2.isometry_embedM2.comp eX.isometry
  have hcomp_dense : DenseRange (Braid2.embedM2 ∘ eX) :=
    Braid2.denseRange_embedM2.comp eX.surjective.denseRange
      Braid2.isometry_embedM2.continuous
  exact OMA.R_arxiv_2610_27437_R1.hasNonpositiveCurvature_completion_of_dense_isometry
    (Braid2.embedM2 ∘ eX) hcomp_iso hcomp_dense Braid2.hasNonpositiveCurvature_compM2
