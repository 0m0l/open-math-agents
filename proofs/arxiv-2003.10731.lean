import OMAStatements.S_arxiv_2003_10731
import Mathlib

/-
Free boundary limit of tumor growth model with nutrient (N. David, B. Perthame, arXiv 2003.10731),
complementarity relation of Theorem 1.1 / Theorem 4.1.

Route of the proof (weak Hele-Shaw route; no Aronson-Benilan estimate is needed because the
statement gives strong L1 convergence of the pressure and of the nutrient):
  1. a priori bounds from the weak formulation: 0 <= c <= cB, p <= pH, mass and energy bounds;
  2. weak L2 compactness of n_k and of the fluxes n_k grad p_k;
  3. saturation n p = p and n <= 1 in the limit, identification of the limit flux as grad p;
  4. passage to the limit in the density equation;
  5. complementarity from the limit equation tested with p times a test function
     (time Steklov averages and mollification justify the chain rule);
  6. gluing over the time horizon by uniqueness of weak gradients.
-/

section M_LimitPassage

/-!
TG-1. Passage to the limit in the complementarity relation (abstract measure-theoretic part).

Data on a finite measure space (think: a compact piece of space-time):
pressures `p k -> pInf` and nutrients `c k -> cInf` in L1, uniformly bounded,
gradients `g k -> gInf` in L2, bounded multipliers `zeta`, `ell` (the space derivative of the
test function as a field of linear forms), `tau` (its time derivative).
Then the integrals of
  `-(|g|^2 zeta) - p * ell(g) + F(p,c) * zeta`
converge, and if the k-th integral equals `eps k` times a bounded quantity with `eps k -> 0`,
the limit integral vanishes.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-!  Small tools in the extended nonnegative reals -/

theorem tendsto_zero_const_mul {b : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto (fun k => C * b k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => C * b k) atTop (𝓝 (C * 0)) :=
    ENNReal.Tendsto.const_mul hb (Or.inr hC)
  rwa [mul_zero] at h1

theorem tendsto_zero_mul_of_tendsto {d e : ℕ → ℝ≥0∞} {m : ℝ≥0∞} (hm : m ≠ ⊤)
    (hd : Tendsto d atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 m)) :
    Tendsto (fun k => d k * e k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => d k * e k) atTop (𝓝 (0 * m)) :=
    ENNReal.Tendsto.mul hd (Or.inr hm) he (Or.inr ENNReal.zero_ne_top)
  rwa [zero_mul] at h1

theorem tendsto_zero_of_le {a b : ℕ → ℝ≥0∞} (hle : ∀ k, a k ≤ b k)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le) hle

/-!  Hoelder bound in the form used below -/

theorem eLpNorm_one_le_of_bilin_bound {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {w : X → ℝ} {a : X → E₁} {b : X → E₂} {C : ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (h : ∀ᵐ x ∂μ, |w x| ≤ C * (‖a x‖ * ‖b x‖)) :
    eLpNorm w 1 μ ≤ ENNReal.ofReal C * (eLpNorm a 2 μ * eLpNorm b 2 μ) := by
  have h1 : eLpNorm w 1 μ ≤ ENNReal.ofReal C * eLpNorm (fun x => ‖a x‖ * ‖b x‖) 1 μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (h.mono fun x hx => ?_) 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg (a x)) (norm_nonneg (b x)))]
    exact hx
  have h2 : eLpNorm (fun x => ‖a x‖ * ‖b x‖) 1 μ
      ≤ ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm (fun x => ‖a x‖) 2 μ * eLpNorm (fun x => ‖b x‖) 2 μ :=
    eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm ha.norm hb.norm (fun s t : ℝ => s * t) 1
      (Filter.Eventually.of_forall fun x => by simp)
  rw [eLpNorm_norm, eLpNorm_norm, ENNReal.coe_one, one_mul] at h2
  exact h1.trans (mul_le_mul' le_rfl h2)

theorem integrable_of_bilin_bound {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {w : X → ℝ} {a : X → E₁} {b : X → E₂} {C : ℝ}
    (hw : AEStronglyMeasurable w μ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (h : ∀ᵐ x ∂μ, |w x| ≤ C * (‖a x‖ * ‖b x‖)) : Integrable w μ := by
  refine memLp_one_iff_integrable.1 ⟨hw, ?_⟩
  refine (eLpNorm_one_le_of_bilin_bound ha.1 hb.1 h).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ha.2 hb.2)

/-- A function bounded by `M` has `L2` norm at most `(M * L1 norm)^(1/2)`. -/
theorem eLpNorm_two_le_of_bound {w : X → ℝ} {M : ℝ} (h : ∀ᵐ x ∂μ, |w x| ≤ M) :
    eLpNorm w 2 μ ≤ (ENNReal.ofReal M * eLpNorm w 1 μ) ^ (1 / 2 : ℝ) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_one_eq_lintegral_enorm, h2]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (h.mono fun x hx => ?_)
  have h3 : ‖w x‖ₑ ≤ ENNReal.ofReal M := by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hx
  calc ‖w x‖ₑ ^ (2 : ℝ) = ‖w x‖ₑ * ‖w x‖ₑ := by rw [ENNReal.rpow_two, sq]
    _ ≤ ENNReal.ofReal M * ‖w x‖ₑ := mul_le_mul' h3 le_rfl

/-- Bounds pass to an `L1` limit. -/
theorem ae_mem_Icc_of_tendsto_eLpNorm {u : ℕ → X → ℝ} {v : X → ℝ} {a b : ℝ}
    (hu : ∀ k, AEStronglyMeasurable (u k) μ) (hv : AEStronglyMeasurable v μ)
    (hbd : ∀ k, ∀ᵐ x ∂μ, a ≤ u k x ∧ u k x ≤ b)
    (hconv : Tendsto (fun k => eLpNorm (fun x => u k x - v x) 1 μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, a ≤ v x ∧ v x ≤ b := by
  have h1 : TendstoInMeasure μ u atTop v :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hu hv hconv
  obtain ⟨ns, -, hns⟩ := h1.exists_seq_tendsto_ae
  have h2 : ∀ᵐ x ∂μ, ∀ k, a ≤ u k x ∧ u k x ≤ b := ae_all_iff.2 hbd
  filter_upwards [hns, h2] with x hx h2x
  exact ⟨ge_of_tendsto' hx fun i => (h2x (ns i)).1, le_of_tendsto' hx fun i => (h2x (ns i)).2⟩

theorem aestronglyMeasurable_clm_apply {ℓ : X → E →L[ℝ] ℝ} {g : X → E}
    (hℓ : AEStronglyMeasurable ℓ μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => ℓ x (g x)) μ :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.comp_aestronglyMeasurable
    (hℓ.prodMk hg)

/-!  The three terms -/

/-- Quadratic gradient term. -/
theorem term1_bound {g g' : X → E} {ζ : X → ℝ} {B : ℝ}
    (hg : AEStronglyMeasurable g μ) (hg' : AEStronglyMeasurable g' μ)
    (hζ : ∀ᵐ x ∂μ, |ζ x| ≤ B) :
    eLpNorm (fun x => ‖g x‖ ^ 2 * ζ x - ‖g' x‖ ^ 2 * ζ x) 1 μ
      ≤ ENNReal.ofReal B * (eLpNorm (fun x => g x - g' x) 2 μ
          * (eLpNorm (fun x => g x - g' x) 2 μ + eLpNorm g' 2 μ + eLpNorm g' 2 μ)) := by
  have hd : AEStronglyMeasurable (fun x => g x - g' x) μ := hg.sub hg'
  have hs : AEStronglyMeasurable (fun x => ‖g x‖ + ‖g' x‖) μ := hg.norm.add hg'.norm
  have h1 : eLpNorm (fun x => ‖g x‖ ^ 2 * ζ x - ‖g' x‖ ^ 2 * ζ x) 1 μ
      ≤ ENNReal.ofReal B * (eLpNorm (fun x => g x - g' x) 2 μ
          * eLpNorm (fun x => ‖g x‖ + ‖g' x‖) 2 μ) := by
    refine eLpNorm_one_le_of_bilin_bound hd hs (hζ.mono fun x hx => ?_)
    have h1 : |‖g x‖ - ‖g' x‖| ≤ ‖g x - g' x‖ := abs_norm_sub_norm_le _ _
    have h0 : 0 ≤ ‖g x‖ + ‖g' x‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have e : ‖g x‖ ^ 2 * ζ x - ‖g' x‖ ^ 2 * ζ x
        = (‖g x‖ - ‖g' x‖) * (‖g x‖ + ‖g' x‖) * ζ x := by ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg h0, Real.norm_eq_abs, abs_of_nonneg h0]
    calc |‖g x‖ - ‖g' x‖| * (‖g x‖ + ‖g' x‖) * |ζ x|
        ≤ ‖g x - g' x‖ * (‖g x‖ + ‖g' x‖) * B := by
          apply mul_le_mul _ hx (abs_nonneg _) (mul_nonneg (norm_nonneg _) h0)
          exact mul_le_mul_of_nonneg_right h1 h0
      _ = B * (‖g x - g' x‖ * (‖g x‖ + ‖g' x‖)) := by ring
  have h2 : eLpNorm (fun x => ‖g x‖ + ‖g' x‖) 2 μ ≤ eLpNorm g 2 μ + eLpNorm g' 2 μ := by
    have := eLpNorm_add_le (μ := μ) (p := 2) hg.norm hg'.norm (by norm_num)
    rw [eLpNorm_norm, eLpNorm_norm] at this
    exact this
  have h3 : eLpNorm g 2 μ ≤ eLpNorm (fun x => g x - g' x) 2 μ + eLpNorm g' 2 μ := by
    have e : g = (fun x => g x - g' x) + g' := by
      ext x; simp
    have := eLpNorm_add_le (μ := μ) (p := 2) hd hg' (by norm_num)
    rw [← e] at this
    exact this
  refine h1.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
  exact h2.trans (add_le_add h3 le_rfl)

/-- Transport term `p * ell(g)`. -/
theorem term2_bound {p p' : X → ℝ} {g g' : X → E} {ℓ : X → E →L[ℝ] ℝ} {P B : ℝ}
    (hp : AEStronglyMeasurable p μ) (hp' : AEStronglyMeasurable p' μ)
    (hg : AEStronglyMeasurable g μ) (hg' : AEStronglyMeasurable g' μ)
    (hℓ : AEStronglyMeasurable ℓ μ) (hℓB : ∀ᵐ x ∂μ, ‖ℓ x‖ ≤ B)
    (hpB : ∀ᵐ x ∂μ, |p x| ≤ P) :
    eLpNorm (fun x => p x * ℓ x (g x) - p' x * ℓ x (g' x)) 1 μ
      ≤ ENNReal.ofReal (P * B) * (eLpNorm (fun x => g x - g' x) 2 μ
            * eLpNorm (fun _ : X => (1 : ℝ)) 2 μ)
        + ENNReal.ofReal B * (eLpNorm (fun x => p x - p' x) 2 μ * eLpNorm g' 2 μ) := by
  have hd : AEStronglyMeasurable (fun x => g x - g' x) μ := hg.sub hg'
  have hw1 : AEStronglyMeasurable (fun x => p x * ℓ x (g x - g' x)) μ :=
    hp.mul (aestronglyMeasurable_clm_apply hℓ hd)
  have hw2 : AEStronglyMeasurable (fun x => (p x - p' x) * ℓ x (g' x)) μ :=
    (hp.sub hp').mul (aestronglyMeasurable_clm_apply hℓ hg')
  have e : (fun x => p x * ℓ x (g x) - p' x * ℓ x (g' x))
      = (fun x => p x * ℓ x (g x - g' x)) + (fun x => (p x - p' x) * ℓ x (g' x)) := by
    ext x
    simp only [Pi.add_apply, map_sub]
    ring
  rw [e]
  refine (eLpNorm_add_le hw1 hw2 le_rfl).trans (add_le_add ?_ ?_)
  · refine eLpNorm_one_le_of_bilin_bound hd aestronglyMeasurable_const ?_
    filter_upwards [hℓB, hpB] with x h1 h2
    have h3 : |ℓ x (g x - g' x)| ≤ B * ‖g x - g' x‖ :=
      ((ℓ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have hP : 0 ≤ P := (abs_nonneg _).trans h2
    rw [abs_mul, norm_one, mul_one]
    calc |p x| * |ℓ x (g x - g' x)| ≤ P * (B * ‖g x - g' x‖) :=
          mul_le_mul h2 h3 (abs_nonneg _) hP
      _ = P * B * ‖g x - g' x‖ := by ring
  · refine eLpNorm_one_le_of_bilin_bound (hp.sub hp') hg' ?_
    filter_upwards [hℓB] with x h1
    have h3 : |ℓ x (g' x)| ≤ B * ‖g' x‖ :=
      ((ℓ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    rw [abs_mul, Real.norm_eq_abs]
    calc |p x - p' x| * |ℓ x (g' x)| ≤ |p x - p' x| * (B * ‖g' x‖) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = B * (|p x - p' x| * ‖g' x‖) := by ring

/-- Reaction term `F(p,c) * zeta` with `F` Lipschitz on the box of admissible values. -/
theorem term3_bound {p p' c c' : X → ℝ} {ζ : X → ℝ} {F : ℝ × ℝ → ℝ} {K : ℝ≥0}
    {P cB B : ℝ} (hF : LipschitzOnWith K F (Icc 0 P ×ˢ Icc 0 cB))
    (hp : AEStronglyMeasurable p μ) (hp' : AEStronglyMeasurable p' μ)
    (hc : AEStronglyMeasurable c μ) (hc' : AEStronglyMeasurable c' μ)
    (hζ : ∀ᵐ x ∂μ, |ζ x| ≤ B)
    (hpB : ∀ᵐ x ∂μ, 0 ≤ p x ∧ p x ≤ P) (hpB' : ∀ᵐ x ∂μ, 0 ≤ p' x ∧ p' x ≤ P)
    (hcB : ∀ᵐ x ∂μ, 0 ≤ c x ∧ c x ≤ cB) (hcB' : ∀ᵐ x ∂μ, 0 ≤ c' x ∧ c' x ≤ cB) :
    eLpNorm (fun x => F (p x, c x) * ζ x - F (p' x, c' x) * ζ x) 1 μ
      ≤ ENNReal.ofReal (B * K) * (eLpNorm (fun x => p x - p' x) 1 μ
          + eLpNorm (fun x => c x - c' x) 1 μ) := by
  have hdp : AEStronglyMeasurable (fun x => p x - p' x) μ := hp.sub hp'
  have hdc : AEStronglyMeasurable (fun x => c x - c' x) μ := hc.sub hc'
  have h1 : eLpNorm (fun x => F (p x, c x) * ζ x - F (p' x, c' x) * ζ x) 1 μ
      ≤ ENNReal.ofReal (B * K)
        * eLpNorm (fun x => ‖p x - p' x‖ + ‖c x - c' x‖) 1 μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 1
    filter_upwards [hζ, hpB, hpB', hcB, hcB'] with x h1 h2 h3 h4 h5
    have hy : (p x, c x) ∈ Icc (0 : ℝ) P ×ˢ Icc (0 : ℝ) cB := ⟨⟨h2.1, h2.2⟩, ⟨h4.1, h4.2⟩⟩
    have hy' : (p' x, c' x) ∈ Icc (0 : ℝ) P ×ˢ Icc (0 : ℝ) cB :=
      ⟨⟨h3.1, h3.2⟩, ⟨h5.1, h5.2⟩⟩
    have h6 := hF.dist_le_mul _ hy _ hy'
    rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h6
    have h7 : max |p x - p' x| |c x - c' x| ≤ |p x - p' x| + |c x - c' x| :=
      max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    have h8 : |F (p x, c x) - F (p' x, c' x)| ≤ K * (|p x - p' x| + |c x - c' x|) :=
      h6.trans (mul_le_mul_of_nonneg_left h7 K.coe_nonneg)
    have h0 : 0 ≤ |p x - p' x| + |c x - c' x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have e : F (p x, c x) * ζ x - F (p' x, c' x) * ζ x
        = (F (p x, c x) - F (p' x, c' x)) * ζ x := by ring
    rw [Real.norm_eq_abs, e, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h0]
    calc |F (p x, c x) - F (p' x, c' x)| * |ζ x|
        ≤ (K * (|p x - p' x| + |c x - c' x|)) * B :=
          mul_le_mul h8 h1 (abs_nonneg _) (mul_nonneg K.coe_nonneg h0)
      _ = B * K * (|p x - p' x| + |c x - c' x|) := by ring
  have h2 := eLpNorm_add_le (μ := μ) (p := 1) hdp.norm hdc.norm le_rfl
  rw [eLpNorm_norm, eLpNorm_norm] at h2
  exact h1.trans (mul_le_mul' le_rfl h2)

theorem eLpNorm_one_three {A B C : X → ℝ} (hA : AEStronglyMeasurable A μ)
    (hB : AEStronglyMeasurable B μ) (hC : AEStronglyMeasurable C μ) :
    eLpNorm (fun x => -(A x) - B x + C x) 1 μ
      ≤ eLpNorm A 1 μ + eLpNorm B 1 μ + eLpNorm C 1 μ := by
  have e : (fun x => -(A x) - B x + C x) = (-A - B) + C := by
    ext x; simp
  rw [e]
  refine (eLpNorm_add_le (hA.neg.sub hB) hC le_rfl).trans (add_le_add ?_ le_rfl)
  refine (eLpNorm_sub_le hA.neg hB le_rfl).trans ?_
  rw [eLpNorm_neg]

/-!  Integrability of the integrand -/

theorem integrable_integrand [IsFiniteMeasure μ] {p c : X → ℝ} {g : X → E} {ζ : X → ℝ}
    {ℓ : X → E →L[ℝ] ℝ} {F : ℝ × ℝ → ℝ} {P cB Bζ Bℓ : ℝ}
    (hFc : Continuous F)
    (hp : AEStronglyMeasurable p μ) (hc : AEStronglyMeasurable c μ) (hg : MemLp g 2 μ)
    (hζ : AEStronglyMeasurable ζ μ) (hζB : ∀ᵐ x ∂μ, |ζ x| ≤ Bζ)
    (hℓ : AEStronglyMeasurable ℓ μ) (hℓB : ∀ᵐ x ∂μ, ‖ℓ x‖ ≤ Bℓ)
    (hpB : ∀ᵐ x ∂μ, 0 ≤ p x ∧ p x ≤ P) (hcB : ∀ᵐ x ∂μ, 0 ≤ c x ∧ c x ≤ cB) :
    Integrable (fun x => ‖g x‖ ^ 2 * ζ x) μ ∧ Integrable (fun x => p x * ℓ x (g x)) μ
      ∧ Integrable (fun x => F (p x, c x) * ζ x) μ := by
  have hone : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  refine ⟨?_, ?_, ?_⟩
  · refine integrable_of_bilin_bound (C := Bζ) ((hg.1.norm.pow 2).mul hζ) hg hg ?_
    filter_upwards [hζB] with x h1
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc ‖g x‖ ^ 2 * |ζ x| ≤ ‖g x‖ ^ 2 * Bζ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = Bζ * (‖g x‖ * ‖g x‖) := by ring
  · refine integrable_of_bilin_bound (C := P * Bℓ)
      (hp.mul (aestronglyMeasurable_clm_apply hℓ hg.1)) hg hone ?_
    filter_upwards [hℓB, hpB] with x h1 h2
    have h3 : |ℓ x (g x)| ≤ Bℓ * ‖g x‖ :=
      ((ℓ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have h4 : |p x| ≤ P := by rw [abs_of_nonneg h2.1]; exact h2.2
    have hP : 0 ≤ P := h2.1.trans h2.2
    rw [abs_mul, norm_one, mul_one]
    calc |p x| * |ℓ x (g x)| ≤ P * (Bℓ * ‖g x‖) := mul_le_mul h4 h3 (abs_nonneg _) hP
      _ = P * Bℓ * ‖g x‖ := by ring
  · obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hFc.continuousOn (s := Icc (0 : ℝ) P ×ˢ Icc (0 : ℝ) cB))
    refine integrable_of_bilin_bound (C := M * Bζ)
      ((hFc.comp_aestronglyMeasurable (hp.prodMk hc)).mul hζ) hone hone ?_
    filter_upwards [hζB, hpB, hcB] with x h1 h2 h3
    have h4 := hM (p x, c x) ⟨⟨h2.1, h2.2⟩, ⟨h3.1, h3.2⟩⟩
    rw [Real.norm_eq_abs] at h4
    have hM0 : 0 ≤ M := (abs_nonneg _).trans h4
    rw [abs_mul, norm_one, mul_one, mul_one]
    exact mul_le_mul h4 h1 (abs_nonneg _) hM0

/-!  Convergence of the integrals -/

/-- TG-1, main statement: the integrals of the complementarity integrand converge. -/
theorem tendsto_integral_complementarity [IsFiniteMeasure μ]
    {p : ℕ → X → ℝ} {pInf : X → ℝ} {c : ℕ → X → ℝ} {cInf : X → ℝ}
    {g : ℕ → X → E} {gInf : X → E} {ζ : X → ℝ} {ℓ : X → E →L[ℝ] ℝ}
    {F : ℝ × ℝ → ℝ} {K : ℝ≥0} {P cB Bζ Bℓ : ℝ}
    (hFc : Continuous F) (hF : LipschitzOnWith K F (Icc 0 P ×ˢ Icc 0 cB))
    (hp : ∀ k, AEStronglyMeasurable (p k) μ) (hpInf : AEStronglyMeasurable pInf μ)
    (hc : ∀ k, AEStronglyMeasurable (c k) μ) (hcInf : AEStronglyMeasurable cInf μ)
    (hg : ∀ k, MemLp (g k) 2 μ) (hgInf : MemLp gInf 2 μ)
    (hζ : AEStronglyMeasurable ζ μ) (hζB : ∀ᵐ x ∂μ, |ζ x| ≤ Bζ)
    (hℓ : AEStronglyMeasurable ℓ μ) (hℓB : ∀ᵐ x ∂μ, ‖ℓ x‖ ≤ Bℓ)
    (hpB : ∀ k, ∀ᵐ x ∂μ, 0 ≤ p k x ∧ p k x ≤ P)
    (hcB : ∀ k, ∀ᵐ x ∂μ, 0 ≤ c k x ∧ c k x ≤ cB)
    (hpc : Tendsto (fun k => eLpNorm (fun x => p k x - pInf x) 1 μ) atTop (𝓝 0))
    (hcc : Tendsto (fun k => eLpNorm (fun x => c k x - cInf x) 1 μ) atTop (𝓝 0))
    (hgc : Tendsto (fun k => eLpNorm (fun x => g k x - gInf x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, (-(‖g k x‖ ^ 2 * ζ x) - p k x * ℓ x (g k x)
        + F (p k x, c k x) * ζ x) ∂μ) atTop
      (𝓝 (∫ x, (-(‖gInf x‖ ^ 2 * ζ x) - pInf x * ℓ x (gInf x)
        + F (pInf x, cInf x) * ζ x) ∂μ)) := by
  have hpInfB : ∀ᵐ x ∂μ, 0 ≤ pInf x ∧ pInf x ≤ P :=
    ae_mem_Icc_of_tendsto_eLpNorm hp hpInf hpB hpc
  have hcInfB : ∀ᵐ x ∂μ, 0 ≤ cInf x ∧ cInf x ≤ cB :=
    ae_mem_Icc_of_tendsto_eLpNorm hc hcInf hcB hcc
  obtain ⟨i1, i2, i3⟩ := integrable_integrand hFc hpInf hcInf hgInf hζ hζB hℓ hℓB hpInfB hcInfB
  have hint : ∀ k, Integrable (fun x => -(‖g k x‖ ^ 2 * ζ x) - p k x * ℓ x (g k x)
      + F (p k x, c k x) * ζ x) μ := by
    intro k
    obtain ⟨j1, j2, j3⟩ :=
      integrable_integrand hFc (hp k) (hc k) (hg k) hζ hζB hℓ hℓB (hpB k) (hcB k)
    exact (j1.neg.sub j2).add j3
  have hlim : Integrable (fun x => -(‖gInf x‖ ^ 2 * ζ x) - pInf x * ℓ x (gInf x)
      + F (pInf x, cInf x) * ζ x) μ := (i1.neg.sub i2).add i3
  refine tendsto_integral_of_L1' (fun x => -(‖gInf x‖ ^ 2 * ζ x) - pInf x * ℓ x (gInf x)
      + F (pInf x, cInf x) * ζ x) hlim.aestronglyMeasurable
    (Filter.Eventually.of_forall hint) ?_
  -- the three error terms
  have hone : eLpNorm (fun _ : X => (1 : ℝ)) 2 μ ≠ ⊤ := (memLp_const (1 : ℝ)).2.ne
  have hM : eLpNorm gInf 2 μ ≠ ⊤ := hgInf.2.ne
  have hpabs : ∀ k, ∀ᵐ x ∂μ, |p k x| ≤ P := fun k =>
    (hpB k).mono fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2
  have hpdiff : ∀ k, ∀ᵐ x ∂μ, |p k x - pInf x| ≤ P := fun k => by
    filter_upwards [hpB k, hpInfB] with x h1 h2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hp2 : Tendsto (fun k => eLpNorm (fun x => p k x - pInf x) 2 μ) atTop (𝓝 0) := by
    refine tendsto_zero_of_le (fun k => eLpNorm_two_le_of_bound (hpdiff k)) ?_
    have h1 := tendsto_zero_const_mul (C := ENNReal.ofReal P) ENNReal.ofReal_ne_top hpc
    have h2 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    exact h2.comp h1
  have e1 : Tendsto (fun k => ENNReal.ofReal Bζ * (eLpNorm (fun x => g k x - gInf x) 2 μ
      * (eLpNorm (fun x => g k x - gInf x) 2 μ + eLpNorm gInf 2 μ + eLpNorm gInf 2 μ)))
      atTop (𝓝 0) := by
    refine tendsto_zero_const_mul ENNReal.ofReal_ne_top ?_
    refine tendsto_zero_mul_of_tendsto (m := 0 + eLpNorm gInf 2 μ + eLpNorm gInf 2 μ)
      ?_ hgc ((hgc.add tendsto_const_nhds).add tendsto_const_nhds)
    simp [hM]
  have e2a : Tendsto (fun k => ENNReal.ofReal (P * Bℓ)
      * (eLpNorm (fun x => g k x - gInf x) 2 μ * eLpNorm (fun _ : X => (1 : ℝ)) 2 μ))
      atTop (𝓝 0) :=
    tendsto_zero_const_mul ENNReal.ofReal_ne_top
      (tendsto_zero_mul_of_tendsto hone hgc tendsto_const_nhds)
  have e2b : Tendsto (fun k => ENNReal.ofReal Bℓ
      * (eLpNorm (fun x => p k x - pInf x) 2 μ * eLpNorm gInf 2 μ)) atTop (𝓝 0) :=
    tendsto_zero_const_mul ENNReal.ofReal_ne_top
      (tendsto_zero_mul_of_tendsto hM hp2 tendsto_const_nhds)
  have e3 : Tendsto (fun k => ENNReal.ofReal (Bζ * K)
      * (eLpNorm (fun x => p k x - pInf x) 1 μ + eLpNorm (fun x => c k x - cInf x) 1 μ))
      atTop (𝓝 0) := by
    refine tendsto_zero_const_mul ENNReal.ofReal_ne_top ?_
    have := hpc.add hcc
    rwa [add_zero] at this
  have etot := (e1.add (e2a.add e2b)).add e3
  simp only [add_zero] at etot
  refine tendsto_zero_of_le (fun k => ?_) etot
  have hA : AEStronglyMeasurable (fun x => ‖g k x‖ ^ 2 * ζ x - ‖gInf x‖ ^ 2 * ζ x) μ :=
    (((hg k).1.norm.pow 2).mul hζ).sub ((hgInf.1.norm.pow 2).mul hζ)
  have hB : AEStronglyMeasurable (fun x => p k x * ℓ x (g k x) - pInf x * ℓ x (gInf x)) μ :=
    ((hp k).mul (aestronglyMeasurable_clm_apply hℓ (hg k).1)).sub
      (hpInf.mul (aestronglyMeasurable_clm_apply hℓ hgInf.1))
  have hC : AEStronglyMeasurable
      (fun x => F (p k x, c k x) * ζ x - F (pInf x, cInf x) * ζ x) μ :=
    ((hFc.comp_aestronglyMeasurable ((hp k).prodMk (hc k))).mul hζ).sub
      ((hFc.comp_aestronglyMeasurable (hpInf.prodMk hcInf)).mul hζ)
  have e : ((fun x => -(‖g k x‖ ^ 2 * ζ x) - p k x * ℓ x (g k x) + F (p k x, c k x) * ζ x)
      - fun x => -(‖gInf x‖ ^ 2 * ζ x) - pInf x * ℓ x (gInf x) + F (pInf x, cInf x) * ζ x)
      = fun x => -(‖g k x‖ ^ 2 * ζ x - ‖gInf x‖ ^ 2 * ζ x)
          - (p k x * ℓ x (g k x) - pInf x * ℓ x (gInf x))
          + (F (p k x, c k x) * ζ x - F (pInf x, cInf x) * ζ x) := by
    ext x
    simp only [Pi.sub_apply]
    ring
  rw [e]
  refine (eLpNorm_one_three hA hB hC).trans ?_
  exact add_le_add (add_le_add (term1_bound (hg k).1 hgInf.1 hζB)
    (term2_bound (hp k) hpInf (hg k).1 hgInf.1 hℓ hℓB (hpabs k)))
    (term3_bound hF (hp k) hpInf (hc k) hcInf hζB (hpB k) hpInfB (hcB k) hcInfB)

/-- TG-1, consequence: if the k-th integral is `eps k` times the integral of
`-(p * tau) - |g|^2 * zeta` (the right side of the pressure equation tested against `zeta`,
`tau` being the time derivative of `zeta`) and `eps k -> 0`, the limit integral vanishes. -/
theorem limit_relation [IsFiniteMeasure μ]
    {p : ℕ → X → ℝ} {pInf : X → ℝ} {c : ℕ → X → ℝ} {cInf : X → ℝ}
    {g : ℕ → X → E} {gInf : X → E} {ζ τ : X → ℝ} {ℓ : X → E →L[ℝ] ℝ}
    {F : ℝ × ℝ → ℝ} {K : ℝ≥0} {P cB Bζ Bℓ Bτ : ℝ} {ε : ℕ → ℝ}
    (hFc : Continuous F) (hF : LipschitzOnWith K F (Icc 0 P ×ˢ Icc 0 cB))
    (hp : ∀ k, AEStronglyMeasurable (p k) μ) (hpInf : AEStronglyMeasurable pInf μ)
    (hc : ∀ k, AEStronglyMeasurable (c k) μ) (hcInf : AEStronglyMeasurable cInf μ)
    (hg : ∀ k, MemLp (g k) 2 μ) (hgInf : MemLp gInf 2 μ)
    (hζ : AEStronglyMeasurable ζ μ) (hζB : ∀ᵐ x ∂μ, |ζ x| ≤ Bζ)
    (hτ : AEStronglyMeasurable τ μ) (hτB : ∀ᵐ x ∂μ, |τ x| ≤ Bτ)
    (hℓ : AEStronglyMeasurable ℓ μ) (hℓB : ∀ᵐ x ∂μ, ‖ℓ x‖ ≤ Bℓ)
    (hpB : ∀ k, ∀ᵐ x ∂μ, 0 ≤ p k x ∧ p k x ≤ P)
    (hcB : ∀ k, ∀ᵐ x ∂μ, 0 ≤ c k x ∧ c k x ≤ cB)
    (hpc : Tendsto (fun k => eLpNorm (fun x => p k x - pInf x) 1 μ) atTop (𝓝 0))
    (hcc : Tendsto (fun k => eLpNorm (fun x => c k x - cInf x) 1 μ) atTop (𝓝 0))
    (hgc : Tendsto (fun k => eLpNorm (fun x => g k x - gInf x) 2 μ) atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0))
    (hrel : ∀ k, ∫ x, (-(‖g k x‖ ^ 2 * ζ x) - p k x * ℓ x (g k x)
        + F (p k x, c k x) * ζ x) ∂μ
      = ε k * ∫ x, (-(p k x * τ x) - ‖g k x‖ ^ 2 * ζ x) ∂μ) :
    ∫ x, (-(‖gInf x‖ ^ 2 * ζ x) - pInf x * ℓ x (gInf x) + F (pInf x, cInf x) * ζ x) ∂μ
      = 0 := by
  have hmain := tendsto_integral_complementarity hFc hF hp hpInf hc hcInf hg hgInf hζ hζB hℓ
    hℓB hpB hcB hpc hcc hgc
  -- the right side: a convergent sequence times `eps k`
  have hF1c : Continuous (fun y : ℝ × ℝ => y.1) := continuous_fst
  have hF1 : LipschitzOnWith 1 (fun y : ℝ × ℝ => y.1) (Icc 0 P ×ˢ Icc 0 cB) :=
    LipschitzWith.prod_fst.lipschitzOnWith
  have h0c : Continuous (fun _ : ℝ × ℝ => (0 : ℝ)) := continuous_const
  have h0 : LipschitzOnWith 0 (fun _ : ℝ × ℝ => (0 : ℝ)) (Icc 0 P ×ˢ Icc 0 cB) :=
    (LipschitzWith.const (0 : ℝ)).lipschitzOnWith
  have hℓ0 : AEStronglyMeasurable (fun _ : X => (0 : E →L[ℝ] ℝ)) μ := aestronglyMeasurable_const
  have hℓ0B : ∀ᵐ x ∂μ, ‖(0 : E →L[ℝ] ℝ)‖ ≤ 0 := Filter.Eventually.of_forall fun _ => by simp
  have hz : ∀ _ : ℕ, MemLp (fun _ : X => (0 : E)) 2 μ := fun _ => MemLp.zero'
  have hzc : Tendsto (fun _ : ℕ => eLpNorm (fun _ : X => (0 : E) - 0) 2 μ) atTop (𝓝 0) := by
    simp
  -- A k := - ∫ |g k|^2 zeta
  have hA := tendsto_integral_complementarity (ℓ := fun _ => (0 : E →L[ℝ] ℝ)) h0c h0 hp hpInf
    hc hcInf hg hgInf hζ hζB hℓ0 hℓ0B hpB hcB hpc hcc hgc
  -- B k := ∫ p k * tau
  have hB := tendsto_integral_complementarity (g := fun _ _ => (0 : E))
    (gInf := fun _ => (0 : E)) (ℓ := fun _ => (0 : E →L[ℝ] ℝ)) hF1c hF1 hp hpInf
    hc hcInf hz (hz 0) hτ hτB hℓ0 hℓ0B hpB hcB hpc hcc hzc
  have hsplit : ∀ k, ∫ x, (-(p k x * τ x) - ‖g k x‖ ^ 2 * ζ x) ∂μ
      = (∫ x, (-(‖g k x‖ ^ 2 * ζ x) - p k x * (0 : E →L[ℝ] ℝ) (g k x)
          + (0 : ℝ) * ζ x) ∂μ)
        - ∫ x, (-(‖(0 : E)‖ ^ 2 * τ x) - p k x * (0 : E →L[ℝ] ℝ) (0 : E)
          + p k x * τ x) ∂μ := by
    intro k
    obtain ⟨j1, -, -⟩ := integrable_integrand (ℓ := fun _ => (0 : E →L[ℝ] ℝ)) h0c (hp k)
      (hc k) (hg k) hζ hζB hℓ0 hℓ0B (hpB k) (hcB k)
    obtain ⟨-, -, j3⟩ := integrable_integrand (g := fun _ => (0 : E))
      (ℓ := fun _ => (0 : E →L[ℝ] ℝ)) hF1c (hp k) (hc k) (hz 0) hτ hτB hℓ0 hℓ0B (hpB k)
      (hcB k)
    have ea : (fun x => -(‖g k x‖ ^ 2 * ζ x) - p k x * (0 : E →L[ℝ] ℝ) (g k x)
        + (0 : ℝ) * ζ x) = fun x => -(‖g k x‖ ^ 2 * ζ x) := by
      ext x; simp
    have eb : (fun x => -(‖(0 : E)‖ ^ 2 * τ x) - p k x * (0 : E →L[ℝ] ℝ) (0 : E)
        + p k x * τ x) = fun x => p k x * τ x := by
      ext x; simp
    have j1' : Integrable (fun x => -(‖g k x‖ ^ 2 * ζ x)) μ := j1.neg
    have j3' : Integrable (fun x => p k x * τ x) μ := j3
    rw [ea, eb, ← integral_sub j1' j3']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show -(p k x * τ x) - ‖g k x‖ ^ 2 * ζ x = -(‖g k x‖ ^ 2 * ζ x) - p k x * τ x
    ring
  have hR := hε.mul (hA.sub hB)
  rw [zero_mul] at hR
  have hL : Tendsto (fun k => ∫ x, (-(‖g k x‖ ^ 2 * ζ x) - p k x * ℓ x (g k x)
      + F (p k x, c k x) * ζ x) ∂μ) atTop (𝓝 0) := by
    refine hR.congr fun k => ?_
    rw [hrel k, hsplit k]
  exact tendsto_nhds_unique hmain hL

/-- The reaction term `p * G(p,c)` is Lipschitz on every box when `G` is smooth. -/
theorem exists_lipschitzOnWith_mul_reaction {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ ∞ (fun y : ℝ × ℝ => G y.1 y.2)) (P cB : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun y : ℝ × ℝ => y.1 * G y.1 y.2)
      (Icc 0 P ×ˢ Icc 0 cB) := by
  have h : ContDiff ℝ ∞ (fun y : ℝ × ℝ => y.1 * G y.1 y.2) := contDiff_fst.mul hG
  exact h.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_Icc 0 P).prod (convex_Icc 0 cB)) (isCompact_Icc.prod isCompact_Icc)

end OMA.TG

end M_LimitPassage

section M_Mollify

/-!
TG-2. Averaging operators in L2: mollification and time (Steklov) averages.

* `eLpNorm_weighted_integral_sub_le`: Minkowski-type inequality with a probability weight,
  `‖ ∫ k(s) Ψ(·, s) ds - b ‖₂ ≤ sup_s ‖ Ψ(·, s) - b ‖₂`.
* `exists_translate_small`: continuity of translations in `L^p`, `1 ≤ p < ∞`, on a finite
  dimensional space with a Haar measure.
* `tendsto_eLpNorm_normed_convolution_sub`: `φ_i ⋆ f → f` in `L²` for normalized bump functions
  with radius tending to zero.
* `tendsto_eLpNorm_steklov_sub`: `h⁻¹ ∫_0^h f(· + s e) ds → f` in `L²` as `h → 0+`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Convolution


section L2tools

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {F : Type*} [NormedAddCommGroup F]

theorem eLpNorm_two_le_of_lintegral_sq_le {u : X → F} {η : ℝ≥0∞}
    (h : ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ ≤ η ^ (2 : ℝ)) : eLpNorm u 2 μ ≤ η := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [h2]
  calc (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ (η ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = η := by
        rw [← ENNReal.rpow_mul]
        norm_num

theorem lintegral_sq_le_of_eLpNorm_le {u : X → F} {η : ℝ≥0∞} (h : eLpNorm u 2 μ ≤ η) :
    ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ ≤ η ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)] at h
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [h2] at h
  have e : ((∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)
      = ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [← ENNReal.rpow_mul]
    norm_num
  calc ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ
      = ((∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) := e.symm
    _ ≤ η ^ (2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)

/-- Cauchy-Schwarz with a probability weight. -/
theorem lintegral_mul_sq_le {S : Type*} [MeasurableSpace S] {ν : Measure S} {κ a : S → ℝ≥0∞}
    (hκ : AEMeasurable κ ν) (ha : AEMeasurable a ν) (h1 : ∫⁻ s, κ s ∂ν = 1) :
    (∫⁻ s, κ s * a s ∂ν) ^ (2 : ℝ) ≤ ∫⁻ s, κ s * a s ^ (2 : ℝ) ∂ν := by
  have e1 : ∀ s, κ s ^ (1 / 2 : ℝ) * (κ s ^ (1 / 2 : ℝ) * a s) = κ s * a s := by
    intro s
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num)
      (by norm_num)]
    norm_num
  have e2 : ∀ s, (κ s ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = κ s := by
    intro s
    rw [← ENNReal.rpow_mul]
    norm_num
  have e3 : ∀ s, (κ s ^ (1 / 2 : ℝ) * a s) ^ (2 : ℝ) = κ s * a s ^ (2 : ℝ) := by
    intro s
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), e2]
  have h0 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := fun s => κ s ^ (1 / 2 : ℝ)) (g := fun s => κ s ^ (1 / 2 : ℝ) * a s)
    (hκ.pow_const _) ((hκ.pow_const _).mul ha)
  have hH : ∫⁻ s, κ s * a s ∂ν ≤ (∫⁻ s, κ s * a s ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) := by
    calc ∫⁻ s, κ s * a s ∂ν
        = ∫⁻ s, ((fun s => κ s ^ (1 / 2 : ℝ)) * (fun s => κ s ^ (1 / 2 : ℝ) * a s)) s ∂ν :=
          lintegral_congr fun s => (e1 s).symm
      _ ≤ (∫⁻ s, (κ s ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))
            * (∫⁻ s, (κ s ^ (1 / 2 : ℝ) * a s) ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) := h0
      _ = (∫⁻ s, κ s * a s ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) := by
          rw [lintegral_congr e2, lintegral_congr e3, h1, ENNReal.one_rpow, one_mul]
  have e : ((∫⁻ s, κ s * a s ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)
      = ∫⁻ s, κ s * a s ^ (2 : ℝ) ∂ν := by
    rw [← ENNReal.rpow_mul]
    norm_num
  calc (∫⁻ s, κ s * a s ∂ν) ^ (2 : ℝ)
      ≤ ((∫⁻ s, κ s * a s ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hH (by norm_num)
    _ = ∫⁻ s, κ s * a s ^ (2 : ℝ) ∂ν := e

/-- Minkowski-type inequality with a probability weight `k`:
if `‖Ψ(·, s) - b‖₂ ≤ η` for the relevant `s`, then `‖∫ k(s) Ψ(·, s) ds - b‖₂ ≤ η`. -/
theorem eLpNorm_weighted_integral_sub_le [NormedSpace ℝ F] [CompleteSpace F] [SFinite μ]
    {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν]
    {k : S → ℝ} {Ψ : X → S → F} {b : X → F} {η : ℝ≥0∞}
    (hk : Measurable k) (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫⁻ s, ENNReal.ofReal (k s) ∂ν = 1)
    (hΨ : AEStronglyMeasurable (fun z : X × S => Ψ z.1 z.2) (μ.prod ν))
    (hb : AEStronglyMeasurable b μ)
    (h : ∀ᵐ s ∂ν, k s ≠ 0 → eLpNorm (fun x => Ψ x s - b x) 2 μ ≤ η) :
    eLpNorm (fun x => (∫ s, k s • Ψ x s ∂ν) - b x) 2 μ ≤ η := by
  have hκm : Measurable fun s => ENNReal.ofReal (k s) := ENNReal.measurable_ofReal.comp hk
  have hb' : AEStronglyMeasurable (fun z : X × S => b z.1) (μ.prod ν) :=
    hb.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hD : AEStronglyMeasurable (fun z : X × S => Ψ z.1 z.2 - b z.1) (μ.prod ν) := hΨ.sub hb'
  have hslice : ∀ᵐ x ∂μ, AEStronglyMeasurable (fun s => Ψ x s - b x) ν := hD.prodMk_left
  have hkint : Integrable k ν := by
    refine ⟨hk.aestronglyMeasurable, ?_⟩
    show (∫⁻ s, ‖k s‖ₑ ∂ν) < ∞
    have e0 : ∀ s, ‖k s‖ₑ = ENNReal.ofReal (k s) := fun s => Real.enorm_eq_ofReal (hk0 s)
    rw [lintegral_congr e0, hk1]
    exact ENNReal.one_lt_top
  have hkone : ∫ s, k s ∂ν = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hk0) hk.aestronglyMeasurable, hk1]
    simp
  have hpt : ∀ᵐ x ∂μ, ‖(∫ s, k s • Ψ x s ∂ν) - b x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ s, ENNReal.ofReal (k s) * ‖Ψ x s - b x‖ₑ ^ (2 : ℝ) ∂ν := by
    filter_upwards [hslice] with x hx
    by_cases hI : ∫⁻ s, ENNReal.ofReal (k s) * ‖Ψ x s - b x‖ₑ ^ (2 : ℝ) ∂ν = ∞
    · rw [hI]
      exact le_top
    have hCS : (∫⁻ s, ENNReal.ofReal (k s) * ‖Ψ x s - b x‖ₑ ∂ν) ^ (2 : ℝ)
        ≤ ∫⁻ s, ENNReal.ofReal (k s) * ‖Ψ x s - b x‖ₑ ^ (2 : ℝ) ∂ν :=
      lintegral_mul_sq_le (ν := ν) (κ := fun s => ENNReal.ofReal (k s))
        (a := fun s => ‖Ψ x s - b x‖ₑ) hκm.aemeasurable hx.enorm hk1
    have hfin : ∫⁻ s, ENNReal.ofReal (k s) * ‖Ψ x s - b x‖ₑ ∂ν ≠ ∞ := by
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hCS
      exact hI (top_le_iff.mp hCS)
    have e : ∀ s, ‖k s • (Ψ x s - b x)‖ₑ = ENNReal.ofReal (k s) * ‖Ψ x s - b x‖ₑ := fun s => by
      rw [enorm_smul, Real.enorm_eq_ofReal (hk0 s)]
    have hDint : Integrable (fun s => k s • (Ψ x s - b x)) ν := by
      refine ⟨hk.aestronglyMeasurable.smul hx, ?_⟩
      show (∫⁻ s, ‖k s • (Ψ x s - b x)‖ₑ ∂ν) < ∞
      rw [lintegral_congr e]
      exact lt_top_iff_ne_top.mpr hfin
    have hcint : Integrable (fun s => k s • b x) ν := hkint.smul_const (b x)
    have hsum : (∫ s, k s • Ψ x s ∂ν) - b x = ∫ s, k s • (Ψ x s - b x) ∂ν := by
      have h1 : ∫ s, k s • b x ∂ν = b x := by
        rw [integral_smul_const, hkone, one_smul]
      have h2 : (fun s => k s • Ψ x s) = fun s => k s • (Ψ x s - b x) + k s • b x := by
        funext s
        rw [smul_sub, sub_add_cancel]
      rw [h2, integral_add hDint hcint, h1, add_sub_cancel_right]
    rw [hsum]
    calc ‖∫ s, k s • (Ψ x s - b x) ∂ν‖ₑ ^ (2 : ℝ)
        ≤ (∫⁻ s, ‖k s • (Ψ x s - b x)‖ₑ ∂ν) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) (by norm_num)
      _ = (∫⁻ s, ENNReal.ofReal (k s) * ‖Ψ x s - b x‖ₑ ∂ν) ^ (2 : ℝ) := by
          rw [lintegral_congr e]
      _ ≤ ∫⁻ s, ENNReal.ofReal (k s) * ‖Ψ x s - b x‖ₑ ^ (2 : ℝ) ∂ν := hCS
  have hmeas : AEMeasurable (Function.uncurry fun (x : X) (s : S) =>
      ENNReal.ofReal (k s) * ‖Ψ x s - b x‖ₑ ^ (2 : ℝ)) (μ.prod ν) := by
    have h0 : AEMeasurable (fun z : X × S =>
        ENNReal.ofReal (k z.2) * ‖Ψ z.1 z.2 - b z.1‖ₑ ^ (2 : ℝ)) (μ.prod ν) :=
      ((hκm.comp measurable_snd).aemeasurable).mul (hD.enorm.pow_const _)
    exact h0
  apply eLpNorm_two_le_of_lintegral_sq_le
  calc ∫⁻ x, ‖(∫ s, k s • Ψ x s ∂ν) - b x‖ₑ ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ x, ∫⁻ s, ENNReal.ofReal (k s) * ‖Ψ x s - b x‖ₑ ^ (2 : ℝ) ∂ν ∂μ :=
        lintegral_mono_ae hpt
    _ = ∫⁻ s, ∫⁻ x, ENNReal.ofReal (k s) * ‖Ψ x s - b x‖ₑ ^ (2 : ℝ) ∂μ ∂ν :=
        lintegral_lintegral_swap hmeas
    _ = ∫⁻ s, ENNReal.ofReal (k s) * ∫⁻ x, ‖Ψ x s - b x‖ₑ ^ (2 : ℝ) ∂μ ∂ν := by
        refine lintegral_congr fun s => ?_
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∫⁻ s, ENNReal.ofReal (k s) * η ^ (2 : ℝ) ∂ν := by
        refine lintegral_mono_ae (h.mono fun s hs => ?_)
        by_cases hs0 : k s = 0
        · simp [hs0]
        · exact mul_le_mul' le_rfl (lintegral_sq_le_of_eLpNorm_le (hs hs0))
    _ = η ^ (2 : ℝ) := by
        rw [lintegral_mul_const _ hκm, hk1, one_mul]

end L2tools

section Translation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eLpNorm_translate {p : ℝ≥0∞} {f : V → F} (hf : AEStronglyMeasurable f μ) (y : V) :
    eLpNorm (fun x => f (x - y)) p μ = eLpNorm f p μ := by
  have h := eLpNorm_comp_measurePreserving (p := p) hf (measurePreserving_sub_right μ y)
  exact h

theorem aestronglyMeasurable_translate {f : V → F} (hf : AEStronglyMeasurable f μ) (y : V) :
    AEStronglyMeasurable (fun x => f (x - y)) μ := by
  have h := hf.comp_quasiMeasurePreserving (measurePreserving_sub_right μ y).quasiMeasurePreserving
  exact h

/-- Translations of a continuous compactly supported function are continuous in `L^p`. -/
theorem exists_translate_small_of_continuous {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {g : V → F}
    (hgc : Continuous g) (hgs : HasCompactSupport g) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : V, ‖y‖ < δ → eLpNorm (fun x => g (x - y) - g x) p μ ≤ η := by
  have hKc : IsCompact (cthickening 1 (tsupport g)) :=
    IsCompact.cthickening (hgs : IsCompact (tsupport g))
  have hKm : MeasurableSet (cthickening 1 (tsupport g)) := isClosed_cthickening.measurableSet
  have hKfin : μ (cthickening 1 (tsupport g)) ≠ ∞ := hKc.measure_lt_top.ne
  have hMfin : μ (cthickening 1 (tsupport g)) ^ (1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg) hKfin
  obtain ⟨c, hc0, hc⟩ := ENNReal.exists_nnreal_pos_mul_lt hMfin hη
  have huc : UniformContinuous g := hgs.uniformContinuous_of_continuous hgc
  obtain ⟨δ0, hδ0, hδ⟩ := Metric.uniformContinuous_iff.mp huc (c : ℝ) (NNReal.coe_pos.mpr hc0)
  have hg0 : ∀ z, z ∉ tsupport g → g z = 0 := fun z hz => by
    by_contra hne
    exact hz (subset_tsupport g (Function.mem_support.mpr hne))
  refine ⟨min δ0 1, lt_min hδ0 one_pos, fun y hy => ?_⟩
  have hy0 : ‖y‖ < δ0 := lt_of_lt_of_le hy (min_le_left _ _)
  have hy1 : ‖y‖ < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hbound : ∀ x, ‖g (x - y) - g x‖
      ≤ ‖(cthickening 1 (tsupport g)).indicator (fun _ => (c : ℝ)) x‖ := by
    intro x
    by_cases hx : x ∈ cthickening 1 (tsupport g)
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg c.coe_nonneg, ← dist_eq_norm]
      have hd : dist (x - y) x < δ0 := by
        rw [dist_eq_norm]
        simpa using hy0
      exact (hδ hd).le
    · have hx1 : x ∉ tsupport g := fun hmem => hx (self_subset_cthickening _ hmem)
      have hd : dist x (x - y) ≤ 1 := by
        rw [dist_eq_norm]
        simpa using hy1.le
      have hx2 : x - y ∉ tsupport g := fun hmem =>
        hx (mem_cthickening_of_dist_le x (x - y) 1 _ hmem hd)
      rw [hg0 x hx1, hg0 _ hx2]
      simp
  calc eLpNorm (fun x => g (x - y) - g x) p μ
      ≤ eLpNorm ((cthickening 1 (tsupport g)).indicator (fun _ => (c : ℝ))) p μ :=
        eLpNorm_mono hbound
    _ = ‖(c : ℝ)‖ₑ * μ (cthickening 1 (tsupport g)) ^ (1 / p.toReal) :=
        eLpNorm_indicator_const hKm hp0 hp
    _ = (c : ℝ≥0∞) * μ (cthickening 1 (tsupport g)) ^ (1 / p.toReal) := by
        rw [Real.enorm_eq_ofReal c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ ≤ η := hc.le

/-- Continuity of translations in `L^p`, `1 ≤ p < ∞`. -/
theorem exists_translate_small {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {f : V → F}
    (hf : MemLp f p μ) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : V, ‖y‖ < δ → eLpNorm (fun x => f (x - y) - f x) p μ ≤ η := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have h3 : η / 3 ≠ 0 := (ENNReal.div_pos hη (by simp)).ne'
  obtain ⟨g, hgs, hfg, hgc, hgm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp h3
  obtain ⟨δ, hδ, hg⟩ := exists_translate_small_of_continuous (μ := μ) hp0 hp hgc hgs h3
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hfgm : AEStronglyMeasurable (f - g) μ :=
    hf.aestronglyMeasurable.sub hgm.aestronglyMeasurable
  have hT : eLpNorm (fun x => (f - g) (x - y)) p μ = eLpNorm (f - g) p μ :=
    eLpNorm_translate hfgm y
  have m1 : AEStronglyMeasurable (fun x => (f - g) (x - y)) μ :=
    aestronglyMeasurable_translate hfgm y
  have m2 : AEStronglyMeasurable (fun x => g (x - y) - g x) μ :=
    (aestronglyMeasurable_translate hgm.aestronglyMeasurable y).sub hgm.aestronglyMeasurable
  have hdecomp : (fun x => f (x - y) - f x)
      = (fun x => (f - g) (x - y)) + (fun x => g (x - y) - g x) - (f - g) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  rw [hdecomp]
  calc eLpNorm ((fun x => (f - g) (x - y)) + (fun x => g (x - y) - g x) - (f - g)) p μ
      ≤ eLpNorm ((fun x => (f - g) (x - y)) + (fun x => g (x - y) - g x)) p μ
          + eLpNorm (f - g) p μ := eLpNorm_sub_le (m1.add m2) hfgm hp1
    _ ≤ eLpNorm (fun x => (f - g) (x - y)) p μ + eLpNorm (fun x => g (x - y) - g x) p μ
          + eLpNorm (f - g) p μ := add_le_add (eLpNorm_add_le m1 m2 hp1) le_rfl
    _ ≤ η / 3 + η / 3 + η / 3 := add_le_add (add_le_add (hT.le.trans hfg) (hg y hy)) hfg
    _ = η := ENNReal.add_thirds η

/-- Joint measurability of `(x, s) ↦ f (x - τ s)`. -/
theorem aestronglyMeasurable_translate_prod {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [SFinite ν] {τ : S → V} (hτ : Measurable τ) {f : V → F} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun z : V × S => f (z.1 - τ z.2)) (μ.prod ν) := by
  have hψ : Measure.QuasiMeasurePreserving (fun z : V × S => z.1 - τ z.2) (μ.prod ν) μ := by
    refine QuasiMeasurePreserving.prod_of_left
      (measurable_fst.sub (hτ.comp measurable_snd)) (Eventually.of_forall fun s => ?_)
    exact (measurePreserving_sub_right μ (τ s)).quasiMeasurePreserving
  exact hf.comp_quasiMeasurePreserving hψ

variable [CompleteSpace F]

/-- An average of translates of `f`, with a probability weight concentrated where translations
move `f` by at most `η` in `L²`, is within `η` of `f` in `L²`. -/
theorem eLpNorm_average_sub_le {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν]
    {k : S → ℝ} {τ : S → V} {f : V → F} {η : ℝ≥0∞}
    (hk : Measurable k) (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫⁻ s, ENNReal.ofReal (k s) ∂ν = 1)
    (hτ : Measurable τ) (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ s ∂ν, k s ≠ 0 → eLpNorm (fun x => f (x - τ s) - f x) 2 μ ≤ η) :
    eLpNorm (fun x => (∫ s, k s • f (x - τ s) ∂ν) - f x) 2 μ ≤ η :=
  eLpNorm_weighted_integral_sub_le (Ψ := fun x s => f (x - τ s)) (b := f) hk hk0 hk1
    (aestronglyMeasurable_translate_prod hτ hf) hf h

/-- An average of translates of `f` with a probability weight is an `L²` contraction. -/
theorem eLpNorm_average_le {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν]
    {k : S → ℝ} {τ : S → V} {f : V → F}
    (hk : Measurable k) (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫⁻ s, ENNReal.ofReal (k s) ∂ν = 1)
    (hτ : Measurable τ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => ∫ s, k s • f (x - τ s) ∂ν) 2 μ ≤ eLpNorm f 2 μ := by
  have key := eLpNorm_weighted_integral_sub_le (μ := μ) (ν := ν) (Ψ := fun x s => f (x - τ s))
    (b := fun _ => (0 : F)) (η := eLpNorm f 2 μ) hk hk0 hk1
    (aestronglyMeasurable_translate_prod hτ hf) aestronglyMeasurable_const
    (Eventually.of_forall fun s _ => by
      simp only [sub_zero]
      exact (eLpNorm_translate hf (τ s)).le)
  simpa only [sub_zero] using key

/-!  Mollification by normalized bump functions -/

theorem lintegral_ofReal_normed (φ : ContDiffBump (0 : V)) :
    ∫⁻ s, ENNReal.ofReal (φ.normed μ s) ∂μ = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
    (Eventually.of_forall fun s => φ.nonneg_normed s), φ.integral_normed, ENNReal.ofReal_one]

theorem eLpNorm_normed_convolution_sub_le (φ : ContDiffBump (0 : V)) {f : V → F}
    (hf : AEStronglyMeasurable f μ) {η : ℝ≥0∞}
    (h : ∀ y : V, ‖y‖ < φ.rOut → eLpNorm (fun x => f (x - y) - f x) 2 μ ≤ η) :
    eLpNorm (fun x => (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - f x) 2 μ ≤ η := by
  have key := eLpNorm_average_sub_le (μ := μ) (ν := μ) (k := φ.normed μ) (τ := fun s => s)
    (f := f) (η := η) φ.continuous_normed.measurable (fun s => φ.nonneg_normed s)
    (lintegral_ofReal_normed φ) measurable_id hf
    (Eventually.of_forall fun s hs => h s (by
      have hmem : s ∈ Function.support (φ.normed μ) := hs
      rw [φ.support_normed_eq, mem_ball_zero_iff] at hmem
      exact hmem))
  exact key

theorem eLpNorm_normed_convolution_le (φ : ContDiffBump (0 : V)) {f : V → F}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) 2 μ ≤ eLpNorm f 2 μ := by
  have key := eLpNorm_average_le (μ := μ) (ν := μ) (k := φ.normed μ) (τ := fun s => s)
    (f := f) φ.continuous_normed.measurable (fun s => φ.nonneg_normed s)
    (lintegral_ofReal_normed φ) measurable_id hf
  exact key

/-- Mollifications converge in `L²`. -/
theorem tendsto_eLpNorm_normed_convolution_sub {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : V)} (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) {f : V → F}
    (hf : MemLp f 2 μ) :
    Tendsto (fun i => eLpNorm
      (fun x => ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - f x) 2 μ) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ :=
    exists_translate_small (μ := μ) (p := 2) one_le_two (by simp) hf hε.ne'
  filter_upwards [hφ.eventually (gt_mem_nhds hδ)] with i hi
  exact eLpNorm_normed_convolution_sub_le (φ i) hf.aestronglyMeasurable
    (fun y hy => hsmall y (hy.trans hi))

/-!  Steklov averages in a fixed direction -/

theorem setLIntegral_ofReal_inv {h : ℝ} (hh : 0 < h) :
    ∫⁻ _s in Ioc (0 : ℝ) h, ENNReal.ofReal h⁻¹ = 1 := by
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le),
    inv_mul_cancel₀ hh.ne', ENNReal.ofReal_one]

theorem eLpNorm_steklov_sub_le (e : V) {h : ℝ} (hh : 0 < h) {f : V → F}
    (hf : AEStronglyMeasurable f μ) {η : ℝ≥0∞}
    (H : ∀ s ∈ Ioc (0 : ℝ) h, eLpNorm (fun x => f (x + s • e) - f x) 2 μ ≤ η) :
    eLpNorm (fun x => (h⁻¹ • ∫ s in Ioc (0 : ℝ) h, f (x + s • e)) - f x) 2 μ ≤ η := by
  have key := eLpNorm_average_sub_le (μ := μ) (ν := volume.restrict (Ioc (0 : ℝ) h))
    (k := fun _ => h⁻¹) (τ := fun s => -(s • e)) (f := f) (η := η) measurable_const
    (fun _ => inv_nonneg.mpr hh.le) (setLIntegral_ofReal_inv hh)
    ((measurable_id.smul_const e).neg) hf
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs _ => by
      simpa only [sub_neg_eq_add] using H s hs)
  simpa only [sub_neg_eq_add, integral_smul] using key

theorem eLpNorm_steklov_le (e : V) {h : ℝ} (hh : 0 < h) {f : V → F}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => h⁻¹ • ∫ s in Ioc (0 : ℝ) h, f (x + s • e)) 2 μ ≤ eLpNorm f 2 μ := by
  have key := eLpNorm_average_le (μ := μ) (ν := volume.restrict (Ioc (0 : ℝ) h))
    (k := fun _ => h⁻¹) (τ := fun s => -(s • e)) (f := f) measurable_const
    (fun _ => inv_nonneg.mpr hh.le) (setLIntegral_ofReal_inv hh)
    ((measurable_id.smul_const e).neg) hf
  simpa only [sub_neg_eq_add, integral_smul] using key

/-- Steklov averages converge in `L²`. -/
theorem tendsto_eLpNorm_steklov_sub (e : V) {f : V → F} (hf : MemLp f 2 μ) :
    Tendsto (fun h : ℝ => eLpNorm
      (fun x => (h⁻¹ • ∫ s in Ioc (0 : ℝ) h, f (x + s • e)) - f x) 2 μ) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ :=
    exists_translate_small (μ := μ) (p := 2) one_le_two (by simp) hf hε.ne'
  have hne : 0 < ‖e‖ + 1 := by positivity
  have hpos : 0 < δ / (‖e‖ + 1) := div_pos hδ hne
  have hmem : Ioo (0 : ℝ) (δ / (‖e‖ + 1)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hpos
  filter_upwards [hmem] with h hh
  refine eLpNorm_steklov_sub_le e hh.1 hf.aestronglyMeasurable fun s hs => ?_
  have hnorm : ‖-(s • e)‖ < δ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hs.1.le]
    calc s * ‖e‖ ≤ h * ‖e‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg e)
      _ ≤ h * (‖e‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hh.1.le
      _ < δ / (‖e‖ + 1) * (‖e‖ + 1) := mul_lt_mul_of_pos_right hh.2 hne
      _ = δ := div_mul_cancel₀ _ hne.ne'
  have hs' := hsmall (-(s • e)) hnorm
  simpa only [sub_neg_eq_add] using hs'

end Translation

end OMA.TG

end M_Mollify

section M_WeakDeriv

/-!
TG-3 (part 1). Weak directional derivatives on a finite dimensional space.

* `IsWeakDerivOn μ U v f g`: `g` is the weak derivative of `f` in the direction `v` on `U`,
  tested against smooth compactly supported functions with support in `U`.
* `fderiv_normed_convolution_eq_of_weakDeriv`: the derivative of a mollification `ρ ⋆ f` is the
  mollification `ρ ⋆ g` of the weak derivative, at points whose `ρ`-ball lies in `U`.
* `tendsto_eLpNorm_fderiv_normed_convolution_sub`: hence derivatives of mollifications converge
  to the weak derivative in `L²`.
* `IsWeakDerivOn.mul_smooth`: product rule with a smooth factor (which may localize to `U`).
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution


section WeakDeriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

/-- `g` is the weak derivative of `f` in the direction `v` on the set `U`. -/
def IsWeakDerivOn (μ : Measure V) (U : Set V) (v : V) (f g : V → ℝ) : Prop :=
  ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ z, f z * fderiv ℝ φ z v ∂μ = -∫ z, g z * φ z ∂μ

theorem IsWeakDerivOn.mono {U U' : Set V} {v : V} {f g : V → ℝ} (h : IsWeakDerivOn μ U v f g)
    (hU : U' ⊆ U) : IsWeakDerivOn μ U' v f g :=
  fun φ hφ hφc hφU => h φ hφ hφc (hφU.trans hU)

theorem contDiff_one_of_top {f : V → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ 1 f := by
  exact h.of_le (by simp)

/-!  The reflected bump `t ↦ ρ (x - t)` as a test function -/

theorem contDiff_reflect_normed (φ : ContDiffBump (0 : V)) (x : V) :
    ContDiff ℝ ∞ (fun t => φ.normed μ (x - t)) :=
  (φ.contDiff_normed (n := ⊤)).comp (contDiff_const.sub contDiff_id)

theorem support_reflect_normed_subset (φ : ContDiffBump (0 : V)) (x : V) :
    Function.support (fun t => φ.normed μ (x - t)) ⊆ closedBall x φ.rOut := by
  intro t ht
  have h1 : x - t ∈ Function.support (φ.normed μ) := ht
  rw [φ.support_normed_eq, mem_ball_zero_iff] at h1
  rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact h1.le

theorem tsupport_reflect_normed_subset (φ : ContDiffBump (0 : V)) (x : V) :
    tsupport (fun t => φ.normed μ (x - t)) ⊆ closedBall x φ.rOut :=
  closure_minimal (support_reflect_normed_subset φ x) isClosed_closedBall

theorem hasCompactSupport_reflect_normed (φ : ContDiffBump (0 : V)) (x : V) :
    HasCompactSupport (fun t => φ.normed μ (x - t)) :=
  (isCompact_closedBall x φ.rOut).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_reflect_normed_subset φ x)

theorem fderiv_reflect_normed (φ : ContDiffBump (0 : V)) (x z v : V) :
    fderiv ℝ (fun t => φ.normed μ (x - t)) z v = -(fderiv ℝ (φ.normed μ) (x - z) v) := by
  have hρ : HasFDerivAt (φ.normed μ) (fderiv ℝ (φ.normed μ) (x - z)) (x - z) :=
    ((contDiff_one_of_top (φ.contDiff_normed (n := ⊤))).differentiable_one (x - z)).hasFDerivAt
  have hs : HasFDerivAt (fun t : V => x - t) (-(ContinuousLinearMap.id ℝ V)) z :=
    (hasFDerivAt_id z).const_sub x
  have hc := hρ.comp z hs
  have he : fderiv ℝ (fun t => φ.normed μ (x - t)) z
      = (fderiv ℝ (φ.normed μ) (x - z)).comp (-(ContinuousLinearMap.id ℝ V)) := hc.fderiv
  rw [he]
  simp

/-!  Derivative of a mollification -/

theorem fderiv_normed_convolution_apply (φ : ContDiffBump (0 : V)) {f : V → ℝ}
    (hf : LocallyIntegrable f μ) (x v : V) :
    fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x v
      = ∫ t, fderiv ℝ (φ.normed μ) (x - t) v * f t ∂μ := by
  have hc1 : ContDiff ℝ 1 (φ.normed μ) := contDiff_one_of_top (φ.contDiff_normed (n := ⊤))
  have h := φ.hasCompactSupport_normed.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hf hc1 x
  have e : (f ⋆[(lsmul ℝ ℝ).flip, μ] φ.normed μ) = (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) := by
    rw [convolution_flip]
  rw [e] at h
  rw [h.fderiv, convolution_precompR_apply _ hf (φ.hasCompactSupport_normed.fderiv ℝ)
    (hc1.continuous_fderiv one_ne_zero)]
  rfl

/-- The derivative of the mollification of `f` is the mollification of the weak derivative. -/
theorem fderiv_normed_convolution_eq_of_weakDeriv (φ : ContDiffBump (0 : V)) {U : Set V} {v : V}
    {f g : V → ℝ} (hf : LocallyIntegrable f μ) (hw : IsWeakDerivOn μ U v f g) {x : V}
    (hx : closedBall x φ.rOut ⊆ U) :
    fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x v = (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x := by
  have hψ : ∫ z, f z * fderiv ℝ (fun t => φ.normed μ (x - t)) z v ∂μ
      = -∫ z, g z * φ.normed μ (x - z) ∂μ :=
    hw (fun t => φ.normed μ (x - t)) (contDiff_reflect_normed φ x)
      (hasCompactSupport_reflect_normed φ x) ((tsupport_reflect_normed_subset φ x).trans hx)
  have q1 : ∀ z, f z * fderiv ℝ (fun t => φ.normed μ (x - t)) z v
      = -(fderiv ℝ (φ.normed μ) (x - z) v * f z) := fun z => by
    rw [fderiv_reflect_normed φ x z v]
    ring
  have e1 : ∫ z, f z * fderiv ℝ (fun t => φ.normed μ (x - t)) z v ∂μ
      = -∫ z, fderiv ℝ (φ.normed μ) (x - z) v * f z ∂μ :=
    (integral_congr_ae (Eventually.of_forall q1)).trans (integral_neg _)
  have e2 : ∫ z, fderiv ℝ (φ.normed μ) (x - z) v * f z ∂μ
      = ∫ z, g z * φ.normed μ (x - z) ∂μ := neg_inj.mp (e1.symm.trans hψ)
  have q2 : ∀ z, g z * φ.normed μ (x - z) = φ.normed μ (x - z) • g z := fun z => mul_comm _ _
  rw [fderiv_normed_convolution_apply φ hf x v, convolution_lsmul_swap, e2]
  exact integral_congr_ae (Eventually.of_forall q2)

/-- Derivatives of mollifications converge in `L²` to the weak derivative. -/
theorem tendsto_eLpNorm_fderiv_normed_convolution_sub {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : V)} (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) {v : V}
    {f g : V → ℝ} (hf : LocallyIntegrable f μ) (hg : MemLp g 2 μ)
    (hw : IsWeakDerivOn μ univ v f g) :
    Tendsto (fun i => eLpNorm
      (fun x => fderiv ℝ ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] f) x v - g x) 2 μ) l (𝓝 0) := by
  have h := tendsto_eLpNorm_normed_convolution_sub (μ := μ) hφ hg
  refine h.congr fun i => ?_
  have q : ∀ x, ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) x - g x
      = fderiv ℝ ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] f) x v - g x := fun x => by
    rw [fderiv_normed_convolution_eq_of_weakDeriv (φ i) hf hw (subset_univ _)]
  exact eLpNorm_congr_ae (Eventually.of_forall q)

/-!  Product rule with a smooth factor -/

theorem IsWeakDerivOn.mul_smooth {U W : Set V} {v : V} {f g ζ : V → ℝ}
    (hw : IsWeakDerivOn μ U v f g) (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ)
    (hζ : ContDiff ℝ ∞ ζ) (hζU : tsupport ζ ∩ W ⊆ U) :
    IsWeakDerivOn μ W v (fun z => ζ z * f z) (fun z => ζ z * g z + fderiv ℝ ζ z v * f z) := by
  intro φ hφ hφc hφW
  have hζ1 := contDiff_one_of_top hζ
  have hφ1 := contDiff_one_of_top hφ
  have hpc : HasCompactSupport (fun z => ζ z * φ z) := hφc.mul_left
  have hpU : tsupport (fun z => ζ z * φ z) ⊆ U := fun z hz =>
    hζU ⟨tsupport_mul_subset_left hz, hφW (tsupport_mul_subset_right hz)⟩
  have h : ∫ z, f z * fderiv ℝ (fun z => ζ z * φ z) z v ∂μ = -∫ z, g z * (ζ z * φ z) ∂μ :=
    hw (fun z => ζ z * φ z) (hζ.mul hφ) hpc hpU
  have hd : ∀ z, fderiv ℝ (fun z => ζ z * φ z) z v
      = ζ z * fderiv ℝ φ z v + φ z * fderiv ℝ ζ z v := by
    intro z
    rw [fderiv_fun_mul (hζ1.differentiable_one z) (hφ1.differentiable_one z)]
    simp [smul_eq_mul]
  have cA : Continuous (fun z => ζ z * fderiv ℝ φ z v) :=
    hζ.continuous.mul ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have sA : HasCompactSupport (fun z => ζ z * fderiv ℝ φ z v) :=
    (hφc.fderiv_apply (𝕜 := ℝ) v).mul_left
  have cB : Continuous (fun z => φ z * fderiv ℝ ζ z v) :=
    hφ.continuous.mul ((hζ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have sB : HasCompactSupport (fun z => φ z * fderiv ℝ ζ z v) := hφc.mul_right
  have iA : Integrable (fun z => f z * (ζ z * fderiv ℝ φ z v)) μ :=
    hf.integrable_smul_right_of_hasCompactSupport cA sA
  have iB : Integrable (fun z => f z * (φ z * fderiv ℝ ζ z v)) μ :=
    hf.integrable_smul_right_of_hasCompactSupport cB sB
  have iC : Integrable (fun z => g z * (ζ z * φ z)) μ :=
    hg.integrable_smul_right_of_hasCompactSupport (hζ.continuous.mul hφ.continuous) hpc
  have p1 : ∀ z, f z * fderiv ℝ (fun z => ζ z * φ z) z v
      = f z * (ζ z * fderiv ℝ φ z v) + f z * (φ z * fderiv ℝ ζ z v) := fun z => by
    rw [hd z]
    ring
  have p2 : ∀ z, ζ z * f z * fderiv ℝ φ z v = f z * (ζ z * fderiv ℝ φ z v) := fun z => by ring
  have p3 : ∀ z, (ζ z * g z + fderiv ℝ ζ z v * f z) * φ z
      = g z * (ζ z * φ z) + f z * (φ z * fderiv ℝ ζ z v) := fun z => by ring
  have h1 : ∫ z, f z * fderiv ℝ (fun z => ζ z * φ z) z v ∂μ
      = ∫ z, f z * (ζ z * fderiv ℝ φ z v) ∂μ + ∫ z, f z * (φ z * fderiv ℝ ζ z v) ∂μ :=
    (integral_congr_ae (Eventually.of_forall p1)).trans (integral_add iA iB)
  have h2 : ∫ z, ζ z * f z * fderiv ℝ φ z v ∂μ = ∫ z, f z * (ζ z * fderiv ℝ φ z v) ∂μ :=
    integral_congr_ae (Eventually.of_forall p2)
  have h3 : ∫ z, (ζ z * g z + fderiv ℝ ζ z v * f z) * φ z ∂μ
      = ∫ z, g z * (ζ z * φ z) ∂μ + ∫ z, f z * (φ z * fderiv ℝ ζ z v) ∂μ :=
    (integral_congr_ae (Eventually.of_forall p3)).trans (integral_add iC iB)
  show ∫ z, ζ z * f z * fderiv ℝ φ z v ∂μ
    = -∫ z, (ζ z * g z + fderiv ℝ ζ z v * f z) * φ z ∂μ
  rw [h2, h3]
  rw [h1] at h
  linarith

end WeakDeriv

end OMA.TG

end M_WeakDeriv

section M_WeakExt

/-!
TG-3 (part 2). Extension of a distributional identity to `W^{1,2}` test functions.

If `∫ (Dφ(A) - r φ) = 0` for all smooth test functions `φ` supported in the closed
`δ`-neighbourhood `K` of a set `T` containing the support of `ψ`, where `A, r ∈ L²(K)`, and
`ψ ∈ L²` has compact support and a weak total derivative `G ∈ L²`, then `∫_K (G(A) - r ψ) = 0`
(`integral_weak_test_eq_zero`). The proof mollifies `ψ`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution


section Bilin

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Integrals of functions dominated by `‖D i‖ ‖a‖` tend to zero if `D i → 0` in `L²` and
`a ∈ L²`. -/
theorem tendsto_integral_bilin_zero {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {w : ℕ → X → ℝ} {D : ℕ → X → E₁} {a : X → E₂} {C : ℝ}
    (hw : ∀ i, AEStronglyMeasurable (w i) μ) (hD : ∀ i, MemLp (D i) 2 μ) (ha : MemLp a 2 μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, |w i x| ≤ C * (‖D i x‖ * ‖a x‖))
    (hlim : Tendsto (fun i => eLpNorm (D i) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, w i x ∂μ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun i => ∫ x, w i x ∂μ) atTop (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_L1' (fun _ => (0 : ℝ)) aestronglyMeasurable_const
      (Eventually.of_forall fun i => integrable_of_bilin_bound (hw i) (hD i) ha (hb i)) ?_
    have hle : ∀ i, eLpNorm (w i - fun _ => (0 : ℝ)) 1 μ
        ≤ ENNReal.ofReal C * (eLpNorm (D i) 2 μ * eLpNorm a 2 μ) := fun i => by
      have e : (w i - fun _ => (0 : ℝ)) = w i := by
        funext x
        simp
      rw [e]
      exact eLpNorm_one_le_of_bilin_bound (hD i).1 ha.1 (hb i)
    refine tendsto_zero_of_le hle ?_
    refine tendsto_zero_const_mul ENNReal.ofReal_ne_top ?_
    exact tendsto_zero_mul_of_tendsto (m := eLpNorm a 2 μ) ha.2.ne hlim tendsto_const_nhds
  simpa using h0

end Bilin

section WeakExt

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

/-- `G` is the weak total derivative of `ψ` on `U`. -/
def IsWeakFDerivOn (μ : Measure V) (U : Set V) (ψ : V → ℝ) (G : V → V →L[ℝ] ℝ) : Prop :=
  ∀ v : V, IsWeakDerivOn μ U v ψ (fun z => G z v)

/-- Mollification of a scalar function. -/
noncomputable abbrev mol (μ : Measure V) (φ : ContDiffBump (0 : V)) (ψ : V → ℝ) : V → ℝ :=
  φ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ

theorem tsupport_normed_convolution_subset (φ : ContDiffBump (0 : V)) (ψ : V → ℝ) {δ : ℝ}
    (h : φ.rOut ≤ δ) :
    tsupport (φ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) ⊆ cthickening δ (tsupport ψ) := by
  refine closure_minimal (fun x hx => ?_) isClosed_cthickening
  have h1 := support_convolution_subset_swap (lsmul ℝ ℝ) hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp h1
  rw [φ.support_normed_eq, mem_ball_zero_iff] at hb
  refine mem_cthickening_of_dist_le (a + b) a δ _ (subset_tsupport _ ha) ?_
  rw [dist_eq_norm, add_sub_cancel_left]
  exact hb.le.trans h

/-- The total derivative of a mollification is the mollification of the weak total
derivative. -/
theorem fderiv_normed_convolution_eq_of_weakFDeriv (φ : ContDiffBump (0 : V)) {ψ : V → ℝ}
    {G : V → V →L[ℝ] ℝ} (hψ : LocallyIntegrable ψ μ) (hG : LocallyIntegrable G μ)
    (hw : IsWeakFDerivOn μ univ ψ G) (x : V) :
    fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x = (φ.normed μ ⋆[lsmul ℝ ℝ, μ] G) x := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [fderiv_normed_convolution_eq_of_weakDeriv φ hψ (hw v) (subset_univ _)]
  have hex : Integrable (fun t => lsmul ℝ ℝ (φ.normed μ t) (G (x - t))) μ :=
    (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hG) x
  have h1 := ContinuousLinearMap.integral_apply hex v
  exact h1.symm

/-- Extension of the identity `∫ (Dφ(A) - r φ) = 0` from smooth test functions to a compactly
supported `ψ ∈ L²` with weak total derivative `G ∈ L²`; `T` is any set containing the support
of `ψ`. -/
theorem integral_weak_test_eq_zero {A : V → V} {r ψ : V → ℝ} {G : V → V →L[ℝ] ℝ} {δ : ℝ}
    {T : Set V} (hδ : 0 < δ) (hT : tsupport ψ ⊆ T)
    (hA : MemLp A 2 (μ.restrict (cthickening δ T)))
    (hr : MemLp r 2 (μ.restrict (cthickening δ T)))
    (heq : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ cthickening δ T →
      ∫ z, (fderiv ℝ φ z (A z) - r z * φ z) ∂μ = 0)
    (hψ : MemLp ψ 2 μ) (hG : MemLp G 2 μ) (hψc : HasCompactSupport ψ)
    (hw : IsWeakFDerivOn μ univ ψ G) :
    ∫ z in cthickening δ T, (G z (A z) - r z * ψ z) ∂μ = 0 := by
  obtain ⟨K, hKdef⟩ : ∃ K : Set V, K = cthickening δ T := ⟨_, rfl⟩
  rw [← hKdef] at hA hr heq ⊢
  have hψloc : LocallyIntegrable ψ μ := hψ.locallyIntegrable one_le_two
  have hGloc : LocallyIntegrable G μ := hG.locallyIntegrable one_le_two
  -- a sequence of bumps with radius `δ / (i + 2)`
  let φ : ℕ → ContDiffBump (0 : V) := fun i =>
    { rIn := δ / ((i : ℝ) + 2) / 2
      rOut := δ / ((i : ℝ) + 2)
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hφle : ∀ i, (φ i).rOut ≤ δ := fun i => by
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    exact div_le_self hδ.le (by linarith)
  have hφlim : Tendsto (fun i => (φ i).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  -- the mollified test functions
  have hsm : ∀ i, ContDiff ℝ ∞ (mol μ (φ i) ψ) := fun i =>
    (φ i).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      ((φ i).contDiff_normed (n := ⊤)) hψloc
  have hcs : ∀ i, HasCompactSupport (mol μ (φ i) ψ) := fun i =>
    (φ i).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hψc
  have hts : ∀ i, tsupport (mol μ (φ i) ψ) ⊆ K := fun i => by
    rw [hKdef]
    exact (tsupport_normed_convolution_subset (φ i) ψ (hφle i)).trans
      (cthickening_subset_of_subset δ hT)
  have hfd : ∀ i z, fderiv ℝ (mol μ (φ i) ψ) z = ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] G) z :=
    fun i z => fderiv_normed_convolution_eq_of_weakFDeriv (φ i) hψloc hGloc hw z
  have hcf : ∀ i, Continuous (fderiv ℝ (mol μ (φ i) ψ)) := fun i =>
    (contDiff_one_of_top (hsm i)).continuous_fderiv one_ne_zero
  have hzero : ∀ i z, z ∉ K → mol μ (φ i) ψ z = 0 ∧ fderiv ℝ (mol μ (φ i) ψ) z = 0 := by
    intro i z hz
    have hz' : z ∉ tsupport (mol μ (φ i) ψ) := fun hmem => hz (hts i hmem)
    refine ⟨?_, fderiv_of_notMem_tsupport (𝕜 := ℝ) hz'⟩
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  have hint0 : ∀ i, ∫ z in K, (fderiv ℝ (mol μ (φ i) ψ) z (A z) - r z * mol μ (φ i) ψ z) ∂μ
      = 0 := fun i => by
    have e : ∫ z in K, (fderiv ℝ (mol μ (φ i) ψ) z (A z) - r z * mol μ (φ i) ψ z) ∂μ
        = ∫ z, (fderiv ℝ (mol μ (φ i) ψ) z (A z) - r z * mol μ (φ i) ψ z) ∂μ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      rw [(hzero i z hz).1, (hzero i z hz).2]
      simp
    rw [e]
    exact heq _ (hsm i) (hcs i) (hts i)
  -- convergence in `L²`
  have hDmem : ∀ i, MemLp (fun z => fderiv ℝ (mol μ (φ i) ψ) z - G z) 2 μ := fun i =>
    ((hcf i).memLp_of_hasCompactSupport ((hcs i).fderiv ℝ)).sub hG
  have hψmem : ∀ i, MemLp (fun z => mol μ (φ i) ψ z - ψ z) 2 μ := fun i =>
    ((hsm i).continuous.memLp_of_hasCompactSupport (hcs i)).sub hψ
  have hDlim : Tendsto (fun i => eLpNorm (fun z => fderiv ℝ (mol μ (φ i) ψ) z - G z) 2
      (μ.restrict K)) atTop (𝓝 0) := by
    have h := tendsto_eLpNorm_normed_convolution_sub (μ := μ) hφlim hG
    refine tendsto_zero_of_le (fun i => ?_) h
    have e : (fun z => fderiv ℝ (mol μ (φ i) ψ) z - G z)
        = fun x => ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] G) x - G x := by
      funext z
      rw [hfd i z]
    rw [e]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hψlim : Tendsto (fun i => eLpNorm (fun z => mol μ (φ i) ψ z - ψ z) 2 (μ.restrict K))
      atTop (𝓝 0) :=
    tendsto_zero_of_le (fun i => eLpNorm_mono_measure _ Measure.restrict_le_self)
      (tendsto_eLpNorm_normed_convolution_sub (μ := μ) hφlim hψ)
  -- measurability and pointwise bounds on `K`
  have mA : AEStronglyMeasurable A (μ.restrict K) := hA.1
  have mr : AEStronglyMeasurable r (μ.restrict K) := hr.1
  have mG : AEStronglyMeasurable G (μ.restrict K) := hG.1.restrict
  have mψ : AEStronglyMeasurable ψ (μ.restrict K) := hψ.1.restrict
  have mW1 : ∀ i, AEStronglyMeasurable
      (fun z => (fderiv ℝ (mol μ (φ i) ψ) z - G z) (A z)) (μ.restrict K) := fun i =>
    aestronglyMeasurable_clm_apply ((hDmem i).1.restrict) mA
  have mW2 : ∀ i, AEStronglyMeasurable
      (fun z => r z * (mol μ (φ i) ψ z - ψ z)) (μ.restrict K) := fun i =>
    mr.mul ((hψmem i).1.restrict)
  have b1 : ∀ i z, |(fderiv ℝ (mol μ (φ i) ψ) z - G z) (A z)|
      ≤ 1 * (‖fderiv ℝ (mol μ (φ i) ψ) z - G z‖ * ‖A z‖) := fun i z => by
    rw [one_mul, ← Real.norm_eq_abs]
    exact ContinuousLinearMap.le_opNorm _ _
  have b2 : ∀ i z, |r z * (mol μ (φ i) ψ z - ψ z)|
      ≤ 1 * (‖mol μ (φ i) ψ z - ψ z‖ * ‖r z‖) := fun i z => by
    rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_comm _ _).le
  have b3 : ∀ z, |G z (A z)| ≤ 1 * (‖G z‖ * ‖A z‖) := fun z => by
    rw [one_mul, ← Real.norm_eq_abs]
    exact ContinuousLinearMap.le_opNorm _ _
  have b4 : ∀ z, |r z * ψ z| ≤ 1 * (‖ψ z‖ * ‖r z‖) := fun z => by
    rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_comm _ _).le
  have hw1 : Tendsto (fun i => ∫ z in K, (fderiv ℝ (mol μ (φ i) ψ) z - G z) (A z) ∂μ)
      atTop (𝓝 0) :=
    tendsto_integral_bilin_zero (μ := μ.restrict K)
      (w := fun i z => (fderiv ℝ (mol μ (φ i) ψ) z - G z) (A z))
      (D := fun i z => fderiv ℝ (mol μ (φ i) ψ) z - G z) (a := A) (C := 1)
      mW1 (fun i => (hDmem i).restrict K) hA
      (fun i => Eventually.of_forall (b1 i)) hDlim
  have hw2 : Tendsto (fun i => ∫ z in K, r z * (mol μ (φ i) ψ z - ψ z) ∂μ) atTop (𝓝 0) :=
    tendsto_integral_bilin_zero (μ := μ.restrict K)
      (w := fun i z => r z * (mol μ (φ i) ψ z - ψ z))
      (D := fun i z => mol μ (φ i) ψ z - ψ z) (a := r) (C := 1)
      mW2 (fun i => (hψmem i).restrict K) hr
      (fun i => Eventually.of_forall (b2 i)) hψlim
  -- integrability on `K`
  have iW1 : ∀ i, Integrable (fun z => (fderiv ℝ (mol μ (φ i) ψ) z - G z) (A z))
      (μ.restrict K) := fun i =>
    integrable_of_bilin_bound (C := 1) (mW1 i) ((hDmem i).restrict K) hA
      (Eventually.of_forall (b1 i))
  have iW2 : ∀ i, Integrable (fun z => r z * (mol μ (φ i) ψ z - ψ z)) (μ.restrict K) := fun i =>
    integrable_of_bilin_bound (C := 1) (mW2 i) ((hψmem i).restrict K) hr
      (Eventually.of_forall (b2 i))
  have iGA : Integrable (fun z => G z (A z)) (μ.restrict K) :=
    integrable_of_bilin_bound (C := 1) (aestronglyMeasurable_clm_apply mG mA) (hG.restrict K) hA
      (Eventually.of_forall b3)
  have irψ : Integrable (fun z => r z * ψ z) (μ.restrict K) :=
    integrable_of_bilin_bound (C := 1) (mr.mul mψ) (hψ.restrict K) hr (Eventually.of_forall b4)
  have idiff : Integrable (fun z => G z (A z) - r z * ψ z) (μ.restrict K) := iGA.sub irψ
  have hconst : ∀ i, ∫ z in K, (G z (A z) - r z * ψ z) ∂μ
      = (∫ z in K, r z * (mol μ (φ i) ψ z - ψ z) ∂μ)
        - ∫ z in K, (fderiv ℝ (mol μ (φ i) ψ) z - G z) (A z) ∂μ := fun i => by
    have e : ∀ z, fderiv ℝ (mol μ (φ i) ψ) z (A z) - r z * mol μ (φ i) ψ z
        = ((fderiv ℝ (mol μ (φ i) ψ) z - G z) (A z) + (G z (A z) - r z * ψ z))
          - r z * (mol μ (φ i) ψ z - ψ z) := fun z => by
      rw [ContinuousLinearMap.sub_apply]
      ring
    have isum : Integrable (fun z => (fderiv ℝ (mol μ (φ i) ψ) z - G z) (A z)
        + (G z (A z) - r z * ψ z)) (μ.restrict K) := (iW1 i).add idiff
    have h2 : ∫ z in K, (fderiv ℝ (mol μ (φ i) ψ) z (A z) - r z * mol μ (φ i) ψ z) ∂μ
        = (∫ z in K, (fderiv ℝ (mol μ (φ i) ψ) z - G z) (A z) ∂μ
            + ∫ z in K, (G z (A z) - r z * ψ z) ∂μ)
          - ∫ z in K, r z * (mol μ (φ i) ψ z - ψ z) ∂μ :=
      (integral_congr_ae (Eventually.of_forall e)).trans
        ((integral_sub isum (iW2 i)).trans
          (congrArg (fun t => t - ∫ z in K, r z * (mol μ (φ i) ψ z - ψ z) ∂μ)
            (integral_add (iW1 i) idiff)))
    have h3 := h2.symm.trans (hint0 i)
    linarith
  have hlim : Tendsto (fun i => (∫ z in K, r z * (mol μ (φ i) ψ z - ψ z) ∂μ)
      - ∫ z in K, (fderiv ℝ (mol μ (φ i) ψ) z - G z) (A z) ∂μ) atTop (𝓝 (0 - 0)) :=
    hw2.sub hw1
  rw [sub_zero] at hlim
  have hc : Tendsto (fun _ : ℕ => ∫ z in K, (G z (A z) - r z * ψ z) ∂μ) atTop (𝓝 0) :=
    hlim.congr fun i => (hconst i).symm
  exact tendsto_nhds_unique tendsto_const_nhds hc

end WeakExt

end OMA.TG

end M_WeakExt

section M_WeakAvg

/-!
TG-3 (part 3). Averages of translates commute with weak derivatives.

For a probability weight `k` on `(S, ν)` and translations `τ : S → V`, write
`(S f) x = ∫ k(s) f (x - τ s) dν(s)` (mollification and Steklov averages are of this form).

* `integral_average_mul`: Fubini, `∫ (S f) θ = ∫ k(s) ∫ f(· - τ s) θ`.
* `IsWeakDerivOn.average`: if `g` is the weak derivative of `f` on the whole space (both in
  `L²`), then `S g` is the weak derivative of `S f`.
* `memLp_average`: `S f ∈ L²`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution


section WeakAvg

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν]

theorem memLp_average {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : S → ℝ} {τ : S → V} {f : V → F}
    (hk : Measurable k) (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫⁻ s, ENNReal.ofReal (k s) ∂ν = 1)
    (hτ : Measurable τ) (hf : MemLp f 2 μ) :
    MemLp (fun x => ∫ s, k s • f (x - τ s) ∂ν) 2 μ := by
  have hm : AEStronglyMeasurable (fun z : V × S => k z.2 • f (z.1 - τ z.2)) (μ.prod ν) :=
    ((hk.comp measurable_snd).aestronglyMeasurable).smul
      (aestronglyMeasurable_translate_prod hτ hf.1)
  have hm' : AEStronglyMeasurable (fun x => ∫ s, k s • f (x - τ s) ∂ν) μ :=
    hm.integral_prod_right'
  exact ⟨hm', (eLpNorm_average_le hk hk0 hk1 hτ hf.1).trans_lt hf.2⟩

/-- Fubini for an average of translates against an `L²` function. -/
theorem integral_average_mul {k : S → ℝ} {τ : S → V} {f θ : V → ℝ}
    (hk : Measurable k) (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫⁻ s, ENNReal.ofReal (k s) ∂ν = 1)
    (hτ : Measurable τ) (hf : MemLp f 2 μ) (hθ : MemLp θ 2 μ) :
    ∫ x, (∫ s, k s • f (x - τ s) ∂ν) * θ x ∂μ
      = ∫ s, k s * ∫ x, f (x - τ s) * θ x ∂μ ∂ν := by
  have hHm : AEStronglyMeasurable (fun z : V × S => k z.2 • f (z.1 - τ z.2) * θ z.1)
      (μ.prod ν) :=
    (((hk.comp measurable_snd).aestronglyMeasurable).smul
      (aestronglyMeasurable_translate_prod hτ hf.1)).mul
      (hθ.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hin : ∀ s, ∫⁻ x, ‖k s • f (x - τ s) * θ x‖ₑ ∂μ
      ≤ ENNReal.ofReal (k s) * (eLpNorm f 2 μ * eLpNorm θ 2 μ) := fun s => by
    have hbd : ∀ x, |k s • f (x - τ s) * θ x| ≤ k s * (‖f (x - τ s)‖ * ‖θ x‖) := fun x => by
      rw [smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg (hk0 s), Real.norm_eq_abs,
        Real.norm_eq_abs]
      exact (mul_assoc _ _ _).le
    have h1 : eLpNorm (fun x => k s • f (x - τ s) * θ x) 1 μ
        ≤ ENNReal.ofReal (k s) * (eLpNorm (fun x => f (x - τ s)) 2 μ * eLpNorm θ 2 μ) :=
      eLpNorm_one_le_of_bilin_bound (aestronglyMeasurable_translate hf.1 (τ s)) hθ.1
        (Eventually.of_forall hbd)
    have e1 : eLpNorm (fun x => k s • f (x - τ s) * θ x) 1 μ
        = ∫⁻ x, ‖k s • f (x - τ s) * θ x‖ₑ ∂μ := eLpNorm_one_eq_lintegral_enorm
    rw [e1, eLpNorm_translate hf.1 (τ s)] at h1
    exact h1
  have hκm : Measurable fun s => ENNReal.ofReal (k s) := ENNReal.measurable_ofReal.comp hk
  have hHi : Integrable (fun z : V × S => k z.2 • f (z.1 - τ z.2) * θ z.1) (μ.prod ν) := by
    refine ⟨hHm, ?_⟩
    show (∫⁻ z, ‖k z.2 • f (z.1 - τ z.2) * θ z.1‖ₑ ∂(μ.prod ν)) < ⊤
    rw [lintegral_prod_symm _ hHm.enorm]
    calc ∫⁻ s, ∫⁻ x, ‖k s • f (x - τ s) * θ x‖ₑ ∂μ ∂ν
        ≤ ∫⁻ s, ENNReal.ofReal (k s) * (eLpNorm f 2 μ * eLpNorm θ 2 μ) ∂ν := lintegral_mono hin
      _ = eLpNorm f 2 μ * eLpNorm θ 2 μ := by
          rw [lintegral_mul_const _ hκm, hk1, one_mul]
      _ < ⊤ := ENNReal.mul_lt_top hf.2 hθ.2
  have hswap := integral_integral_swap (f := fun x s => k s • f (x - τ s) * θ x) hHi
  have q1 : ∀ x, (∫ s, k s • f (x - τ s) ∂ν) * θ x = ∫ s, k s • f (x - τ s) * θ x ∂ν :=
    fun x => (integral_mul_const (θ x) fun s => k s • f (x - τ s)).symm
  have q2 : ∀ s, ∫ x, k s • f (x - τ s) * θ x ∂μ = k s * ∫ x, f (x - τ s) * θ x ∂μ := fun s => by
    have e : ∀ x, k s • f (x - τ s) * θ x = k s * (f (x - τ s) * θ x) := fun x => by
      rw [smul_eq_mul, mul_assoc]
    exact (integral_congr_ae (Eventually.of_forall e)).trans
      (integral_const_mul (k s) fun x => f (x - τ s) * θ x)
  calc ∫ x, (∫ s, k s • f (x - τ s) ∂ν) * θ x ∂μ
      = ∫ x, ∫ s, k s • f (x - τ s) * θ x ∂ν ∂μ := integral_congr_ae (Eventually.of_forall q1)
    _ = ∫ s, ∫ x, k s • f (x - τ s) * θ x ∂μ ∂ν := hswap
    _ = ∫ s, k s * ∫ x, f (x - τ s) * θ x ∂μ ∂ν := integral_congr_ae (Eventually.of_forall q2)

/-- An average of translates of a weakly differentiable function is weakly differentiable,
with derivative the average of the translates of the weak derivative. -/
theorem IsWeakDerivOn.average {k : S → ℝ} {τ : S → V} {v : V} {f g : V → ℝ}
    (hw : IsWeakDerivOn μ univ v f g)
    (hk : Measurable k) (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫⁻ s, ENNReal.ofReal (k s) ∂ν = 1)
    (hτ : Measurable τ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    IsWeakDerivOn μ univ v (fun x => ∫ s, k s • f (x - τ s) ∂ν)
      (fun x => ∫ s, k s • g (x - τ s) ∂ν) := by
  intro φ hφ hφc _
  have hφ1 := contDiff_one_of_top hφ
  have hθ1 : MemLp (fun x => fderiv ℝ φ x v) 2 μ :=
    ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) v)
  have hθ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφc
  have key : ∀ s, ∫ x, f (x - τ s) * fderiv ℝ φ x v ∂μ = -∫ x, g (x - τ s) * φ x ∂μ := by
    intro s
    have hs : ∫ z, f z * fderiv ℝ (fun y => φ (y + τ s)) z v ∂μ = -∫ z, g z * φ (z + τ s) ∂μ :=
      hw (fun y => φ (y + τ s)) (hφ.comp (contDiff_id.add contDiff_const))
        (hφc.comp_homeomorph (Homeomorph.addRight (τ s))) (subset_univ _)
    have t1 := integral_add_right_eq_self (μ := μ)
      (fun x => f (x - τ s) * fderiv ℝ φ x v) (τ s)
    have t2 := integral_add_right_eq_self (μ := μ) (fun x => g (x - τ s) * φ x) (τ s)
    have q1 : ∀ z, f (z + τ s - τ s) * fderiv ℝ φ (z + τ s) v
        = f z * fderiv ℝ (fun y => φ (y + τ s)) z v := fun z => by
      rw [add_sub_cancel_right, fderiv_comp_add_right]
    have q2 : ∀ z, g (z + τ s - τ s) * φ (z + τ s) = g z * φ (z + τ s) := fun z => by
      rw [add_sub_cancel_right]
    have e1 : ∫ x, f (x - τ s) * fderiv ℝ φ x v ∂μ
        = ∫ z, f z * fderiv ℝ (fun y => φ (y + τ s)) z v ∂μ :=
      t1.symm.trans (integral_congr_ae (Eventually.of_forall q1))
    have e2 : ∫ x, g (x - τ s) * φ x ∂μ = ∫ z, g z * φ (z + τ s) ∂μ :=
      t2.symm.trans (integral_congr_ae (Eventually.of_forall q2))
    rw [e1, e2]
    exact hs
  have L := integral_average_mul hk hk0 hk1 hτ hf hθ1
  have R := integral_average_mul hk hk0 hk1 hτ hg hθ2
  have p : ∀ s, k s * ∫ x, f (x - τ s) * fderiv ℝ φ x v ∂μ
      = -(k s * ∫ x, g (x - τ s) * φ x ∂μ) := fun s => by
    rw [key s, mul_neg]
  calc ∫ x, (∫ s, k s • f (x - τ s) ∂ν) * fderiv ℝ φ x v ∂μ
      = ∫ s, k s * ∫ x, f (x - τ s) * fderiv ℝ φ x v ∂μ ∂ν := L
    _ = ∫ s, -(k s * ∫ x, g (x - τ s) * φ x ∂μ) ∂ν := integral_congr_ae (Eventually.of_forall p)
    _ = -∫ s, k s * ∫ x, g (x - τ s) * φ x ∂μ ∂ν := integral_neg _
    _ = -∫ x, (∫ s, k s • g (x - τ s) ∂ν) * φ x ∂μ := congrArg Neg.neg R.symm

end WeakAvg

end OMA.TG

end M_WeakAvg

section M_Steklov

/-!
TG-4 (part 1). Steklov averages in a fixed direction `e` and their weak derivatives.

For `u ∈ L²` and `h > 0` let `(S_h u) x = h⁻¹ ∫_0^h u (x + s e) ds`
(written below as the average `∫ s in Ioc 0 h, h⁻¹ • u (x - -(s • e))`).

* `isWeakDerivOn_steklov_dir`: the weak derivative of `S_h u` in the direction `e` is the
  difference quotient `h⁻¹ (u (x + h e) - u x)`; no regularity of `u` is needed.
* `IsWeakDerivOn.steklov`: in any direction `v`, a weak derivative `g` of `u` gives the weak
  derivative `S_h g` of `S_h u`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution


section Steklov

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

theorem integrable_mul_of_memLp_two {a b : V → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x => a x * b x) μ :=
  integrable_of_bilin_bound (C := 1) (ha.1.mul hb.1) ha hb
    (Eventually.of_forall fun x => le_of_eq (by
      rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))

/-- The weak derivative of a Steklov average in its own direction is a difference quotient. -/
theorem isWeakDerivOn_steklov_dir (e : V) {h : ℝ} (hh : 0 < h) {u : V → ℝ}
    (hu : MemLp u 2 μ) :
    IsWeakDerivOn μ univ e (fun x => ∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (x - -(s • e)))
      (fun x => h⁻¹ * (u (x + h • e) - u x)) := by
  intro φ hφ hφc _
  have hφ1 := contDiff_one_of_top hφ
  have hθ : MemLp (fun x => fderiv ℝ φ x e) 2 μ :=
    ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) e)
  have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφc
  -- Fubini, twice
  have A1 := integral_average_mul (μ := μ) (ν := volume.restrict (Ioc (0 : ℝ) h))
    (k := fun _ => h⁻¹) (τ := fun s => -(s • e)) (f := u) (θ := fun x => fderiv ℝ φ x e)
    measurable_const (fun _ => inv_nonneg.mpr hh.le) (setLIntegral_ofReal_inv hh)
    ((measurable_id.smul_const e).neg) hu hθ
  have C1 := integral_average_mul (μ := μ) (ν := volume.restrict (Ioc (0 : ℝ) h))
    (k := fun _ => h⁻¹) (τ := fun s => s • e) (f := fun x => fderiv ℝ φ x e) (θ := u)
    measurable_const (fun _ => inv_nonneg.mpr hh.le) (setLIntegral_ofReal_inv hh)
    (measurable_id.smul_const e) hθ hu
  -- translation in the inner integral
  have B : ∀ s : ℝ, ∫ x, u (x - -(s • e)) * fderiv ℝ φ x e ∂μ
      = ∫ x, fderiv ℝ φ (x - s • e) e * u x ∂μ := fun s => by
    have t := integral_add_right_eq_self (μ := μ)
      (fun x => fderiv ℝ φ (x - s • e) e * u x) (s • e)
    have q : ∀ x, fderiv ℝ φ (x + s • e - s • e) e * u (x + s • e)
        = u (x - -(s • e)) * fderiv ℝ φ x e := fun x => by
      rw [add_sub_cancel_right, sub_neg_eq_add, mul_comm]
    exact (integral_congr_ae (Eventually.of_forall q)).symm.trans t
  -- fundamental theorem of calculus along the direction `e`
  have D : ∀ x, ∫ s in Ioc (0 : ℝ) h, h⁻¹ • fderiv ℝ φ (x - s • e) e
      = h⁻¹ * (φ x - φ (x - h • e)) := fun x => by
    have hder : ∀ s ∈ uIcc (0 : ℝ) h,
        HasDerivAt (fun s : ℝ => -φ (x - s • e)) (fderiv ℝ φ (x - s • e) e) s := fun s _ => by
      have h1 : HasDerivAt (fun s : ℝ => x - s • e) (-e) s := by
        have h0 := ((hasDerivAt_id s).smul_const e).const_sub x
        simpa using h0
      have h2 : HasFDerivAt φ (fderiv ℝ φ (x - s • e)) (x - s • e) :=
        (hφ1.differentiable_one _).hasFDerivAt
      have h3 := (h2.comp_hasDerivAt s h1).neg
      have h4 : HasDerivAt (fun s : ℝ => -φ (x - s • e))
          (-(fderiv ℝ φ (x - s • e) (-e))) s := h3
      have hv : -(fderiv ℝ φ (x - s • e) (-e)) = fderiv ℝ φ (x - s • e) e := by
        rw [map_neg, neg_neg]
      rw [hv] at h4
      exact h4
    have hcont : Continuous (fun s : ℝ => fderiv ℝ φ (x - s • e) e) :=
      ((hφ1.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le hh.le] at hF
    rw [integral_smul, hF]
    simp only [zero_smul, sub_zero, smul_eq_mul]
    ring
  have pB : ∀ s : ℝ, h⁻¹ * ∫ x, u (x - -(s • e)) * fderiv ℝ φ x e ∂μ
      = h⁻¹ * ∫ x, fderiv ℝ φ (x - s • e) e * u x ∂μ := fun s => by rw [B s]
  have pD : ∀ x, (∫ s in Ioc (0 : ℝ) h, h⁻¹ • fderiv ℝ φ (x - s • e) e) * u x
      = h⁻¹ * (φ x - φ (x - h • e)) * u x := fun x => by rw [D x]
  have E1 : ∫ x, (∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (x - -(s • e))) * fderiv ℝ φ x e ∂μ
      = ∫ x, h⁻¹ * (φ x - φ (x - h • e)) * u x ∂μ :=
    calc ∫ x, (∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (x - -(s • e))) * fderiv ℝ φ x e ∂μ
        = ∫ s in Ioc (0 : ℝ) h, h⁻¹ * ∫ x, u (x - -(s • e)) * fderiv ℝ φ x e ∂μ := A1
      _ = ∫ s in Ioc (0 : ℝ) h, h⁻¹ * ∫ x, fderiv ℝ φ (x - s • e) e * u x ∂μ :=
          integral_congr_ae (Eventually.of_forall pB)
      _ = ∫ x, (∫ s in Ioc (0 : ℝ) h, h⁻¹ • fderiv ℝ φ (x - s • e) e) * u x ∂μ := C1.symm
      _ = ∫ x, h⁻¹ * (φ x - φ (x - h • e)) * u x ∂μ :=
          integral_congr_ae (Eventually.of_forall pD)
  -- the remaining integrals
  have mφt : MemLp (fun x => φ (x - h • e)) 2 μ :=
    hφ2.comp_measurePreserving (measurePreserving_sub_right μ (h • e))
  have mshift : MemLp (fun x => u (x + h • e)) 2 μ :=
    hu.comp_measurePreserving (measurePreserving_add_right μ (h • e))
  have iφu : Integrable (fun x => φ x * u x) μ := integrable_mul_of_memLp_two hφ2 hu
  have iφtu : Integrable (fun x => φ (x - h • e) * u x) μ := integrable_mul_of_memLp_two mφt hu
  have iuφ : Integrable (fun x => u (x + h • e) * φ x) μ := integrable_mul_of_memLp_two mshift hφ2
  have s1 : ∫ x, h⁻¹ * (φ x - φ (x - h • e)) * u x ∂μ
      = h⁻¹ * (∫ x, φ x * u x ∂μ - ∫ x, φ (x - h • e) * u x ∂μ) := by
    have q : ∀ x, h⁻¹ * (φ x - φ (x - h • e)) * u x
        = h⁻¹ * (φ x * u x - φ (x - h • e) * u x) := fun x => by ring
    exact (integral_congr_ae (Eventually.of_forall q)).trans
      ((integral_const_mul h⁻¹ _).trans (congrArg (fun t => h⁻¹ * t) (integral_sub iφu iφtu)))
  have s2 : ∫ x, φ (x - h • e) * u x ∂μ = ∫ x, u (x + h • e) * φ x ∂μ := by
    have t := integral_add_right_eq_self (μ := μ) (fun x => φ (x - h • e) * u x) (h • e)
    have q : ∀ x, φ (x + h • e - h • e) * u (x + h • e) = u (x + h • e) * φ x := fun x => by
      rw [add_sub_cancel_right, mul_comm]
    exact t.symm.trans (integral_congr_ae (Eventually.of_forall q))
  have s3 : ∫ x, h⁻¹ * (u (x + h • e) - u x) * φ x ∂μ
      = h⁻¹ * (∫ x, u (x + h • e) * φ x ∂μ - ∫ x, φ x * u x ∂μ) := by
    have q : ∀ x, h⁻¹ * (u (x + h • e) - u x) * φ x
        = h⁻¹ * (u (x + h • e) * φ x - φ x * u x) := fun x => by ring
    exact (integral_congr_ae (Eventually.of_forall q)).trans
      ((integral_const_mul h⁻¹ _).trans (congrArg (fun t => h⁻¹ * t) (integral_sub iuφ iφu)))
  show ∫ x, (∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (x - -(s • e))) * fderiv ℝ φ x e ∂μ
    = -∫ x, h⁻¹ * (u (x + h • e) - u x) * φ x ∂μ
  rw [E1, s1, s2, s3]
  ring

/-- Steklov averages commute with weak derivatives in any direction. -/
theorem IsWeakDerivOn.steklov {v : V} {u g : V → ℝ} (hw : IsWeakDerivOn μ univ v u g) (e : V)
    {h : ℝ} (hh : 0 < h) (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) :
    IsWeakDerivOn μ univ v (fun x => ∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (x - -(s • e)))
      (fun x => ∫ s in Ioc (0 : ℝ) h, h⁻¹ • g (x - -(s • e))) :=
  hw.average (ν := volume.restrict (Ioc (0 : ℝ) h)) (k := fun _ => h⁻¹) (τ := fun s => -(s • e))
    measurable_const (fun _ => inv_nonneg.mpr hh.le) (setLIntegral_ofReal_inv hh)
    ((measurable_id.smul_const e).neg) hu hg

end Steklov

end OMA.TG

end M_Steklov

section M_WeakDir

/-!
TG-4 (part 2). Linearity of weak derivatives in the direction, and pointwise evaluation of
operator-valued averages.

* `IsWeakDerivOn.congr_ae`, `IsWeakDerivOn.smul_dir`, `IsWeakDerivOn.add_dir`.
* `ae_integrable_average`: for `f ∈ L²` the integrand of the average `∫ k(s) f (x - τ s) dν(s)`
  is integrable for almost every `x`.
* `ae_average_clm_apply`: hence an operator-valued average can be evaluated under the integral
  sign, for almost every `x`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution


section WeakDir

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

theorem IsWeakDerivOn.congr_ae {U : Set V} {v : V} {f f' g g' : V → ℝ}
    (h : IsWeakDerivOn μ U v f g) (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    IsWeakDerivOn μ U v f' g' := by
  intro φ hφ hφc hφU
  have h0 := h φ hφ hφc hφU
  have e1 : ∫ z, f' z * fderiv ℝ φ z v ∂μ = ∫ z, f z * fderiv ℝ φ z v ∂μ :=
    integral_congr_ae (hf.mono fun z hz => by
      show f' z * fderiv ℝ φ z v = f z * fderiv ℝ φ z v
      rw [hz])
  have e2 : ∫ z, g' z * φ z ∂μ = ∫ z, g z * φ z ∂μ :=
    integral_congr_ae (hg.mono fun z hz => by
      show g' z * φ z = g z * φ z
      rw [hz])
  rw [e1, e2]
  exact h0

theorem IsWeakDerivOn.smul_dir {U : Set V} {v : V} {f g : V → ℝ}
    (h : IsWeakDerivOn μ U v f g) (c : ℝ) :
    IsWeakDerivOn μ U (c • v) f (fun z => c * g z) := by
  intro φ hφ hφc hφU
  have h0 := h φ hφ hφc hφU
  have q1 : ∀ z, f z * fderiv ℝ φ z (c • v) = c * (f z * fderiv ℝ φ z v) := fun z => by
    rw [map_smul, smul_eq_mul]
    ring
  have q2 : ∀ z, c * g z * φ z = c * (g z * φ z) := fun z => by ring
  have e1 : ∫ z, f z * fderiv ℝ φ z (c • v) ∂μ = c * ∫ z, f z * fderiv ℝ φ z v ∂μ :=
    (integral_congr_ae (Eventually.of_forall q1)).trans (integral_const_mul c _)
  have e2 : ∫ z, c * g z * φ z ∂μ = c * ∫ z, g z * φ z ∂μ :=
    (integral_congr_ae (Eventually.of_forall q2)).trans (integral_const_mul c _)
  show ∫ z, f z * fderiv ℝ φ z (c • v) ∂μ = -∫ z, c * g z * φ z ∂μ
  rw [e1, e2, h0]
  ring

theorem IsWeakDerivOn.add_dir {U : Set V} {v₁ v₂ : V} {f g₁ g₂ : V → ℝ}
    (h₁ : IsWeakDerivOn μ U v₁ f g₁) (h₂ : IsWeakDerivOn μ U v₂ f g₂)
    (hf : LocallyIntegrable f μ) (hg₁ : LocallyIntegrable g₁ μ)
    (hg₂ : LocallyIntegrable g₂ μ) :
    IsWeakDerivOn μ U (v₁ + v₂) f (fun z => g₁ z + g₂ z) := by
  intro φ hφ hφc hφU
  have hφ1 := contDiff_one_of_top hφ
  have a1 := h₁ φ hφ hφc hφU
  have a2 := h₂ φ hφ hφc hφU
  have cd : ∀ w : V, Continuous (fun z => fderiv ℝ φ z w) := fun w =>
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable (fun z => f z * fderiv ℝ φ z v₁) μ :=
    hf.integrable_smul_right_of_hasCompactSupport (cd v₁) (hφc.fderiv_apply (𝕜 := ℝ) v₁)
  have i2 : Integrable (fun z => f z * fderiv ℝ φ z v₂) μ :=
    hf.integrable_smul_right_of_hasCompactSupport (cd v₂) (hφc.fderiv_apply (𝕜 := ℝ) v₂)
  have j1 : Integrable (fun z => g₁ z * φ z) μ :=
    hg₁.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have j2 : Integrable (fun z => g₂ z * φ z) μ :=
    hg₂.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have q1 : ∀ z, f z * fderiv ℝ φ z (v₁ + v₂)
      = f z * fderiv ℝ φ z v₁ + f z * fderiv ℝ φ z v₂ := fun z => by
    rw [map_add]
    ring
  have q2 : ∀ z, (g₁ z + g₂ z) * φ z = g₁ z * φ z + g₂ z * φ z := fun z => by ring
  have e1 : ∫ z, f z * fderiv ℝ φ z (v₁ + v₂) ∂μ
      = ∫ z, f z * fderiv ℝ φ z v₁ ∂μ + ∫ z, f z * fderiv ℝ φ z v₂ ∂μ :=
    (integral_congr_ae (Eventually.of_forall q1)).trans (integral_add i1 i2)
  have e2 : ∫ z, (g₁ z + g₂ z) * φ z ∂μ = ∫ z, g₁ z * φ z ∂μ + ∫ z, g₂ z * φ z ∂μ :=
    (integral_congr_ae (Eventually.of_forall q2)).trans (integral_add j1 j2)
  show ∫ z, f z * fderiv ℝ φ z (v₁ + v₂) ∂μ = -∫ z, (g₁ z + g₂ z) * φ z ∂μ
  rw [e1, e2, a1, a2]
  ring

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν]

/-- For `f ∈ L²`, the integrand of an average of translates is integrable for a.e. base
point. -/
theorem ae_integrable_average {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : S → ℝ} {τ : S → V} {f : V → F}
    (hk : Measurable k) (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫⁻ s, ENNReal.ofReal (k s) ∂ν = 1)
    (hτ : Measurable τ) (hf : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun s => k s • f (x - τ s)) ν := by
  have hκm : Measurable fun s => ENNReal.ofReal (k s) := ENNReal.measurable_ofReal.comp hk
  have hJ : AEStronglyMeasurable (fun z : V × S => f (z.1 - τ z.2)) (μ.prod ν) :=
    aestronglyMeasurable_translate_prod hτ hf.1
  have hslice : ∀ᵐ x ∂μ, AEStronglyMeasurable (fun s => f (x - τ s)) ν := hJ.prodMk_left
  have hmeas : AEMeasurable (fun z : V × S =>
      ENNReal.ofReal (k z.2) * ‖f (z.1 - τ z.2)‖ₑ ^ (2 : ℝ)) (μ.prod ν) :=
    ((hκm.comp measurable_snd).aemeasurable).mul (hJ.enorm.pow_const _)
  have hmeas' : AEMeasurable (Function.uncurry fun (x : V) (s : S) =>
      ENNReal.ofReal (k s) * ‖f (x - τ s)‖ₑ ^ (2 : ℝ)) (μ.prod ν) := hmeas
  have hin : ∀ s, ∫⁻ x, ENNReal.ofReal (k s) * ‖f (x - τ s)‖ₑ ^ (2 : ℝ) ∂μ
      ≤ ENNReal.ofReal (k s) * eLpNorm f 2 μ ^ (2 : ℝ) := fun s => by
    have e : ∫⁻ x, ENNReal.ofReal (k s) * ‖f (x - τ s)‖ₑ ^ (2 : ℝ) ∂μ
        = ENNReal.ofReal (k s) * ∫⁻ x, ‖f (x - τ s)‖ₑ ^ (2 : ℝ) ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have b : ∫⁻ x, ‖f (x - τ s)‖ₑ ^ (2 : ℝ) ∂μ ≤ eLpNorm f 2 μ ^ (2 : ℝ) :=
      lintegral_sq_le_of_eLpNorm_le (eLpNorm_translate hf.1 (τ s)).le
    exact e.le.trans (mul_le_mul' le_rfl b)
  have htot : ∫⁻ x, ∫⁻ s, ENNReal.ofReal (k s) * ‖f (x - τ s)‖ₑ ^ (2 : ℝ) ∂ν ∂μ
      ≤ eLpNorm f 2 μ ^ (2 : ℝ) :=
    calc ∫⁻ x, ∫⁻ s, ENNReal.ofReal (k s) * ‖f (x - τ s)‖ₑ ^ (2 : ℝ) ∂ν ∂μ
        = ∫⁻ s, ∫⁻ x, ENNReal.ofReal (k s) * ‖f (x - τ s)‖ₑ ^ (2 : ℝ) ∂μ ∂ν :=
          lintegral_lintegral_swap hmeas'
      _ ≤ ∫⁻ s, ENNReal.ofReal (k s) * eLpNorm f 2 μ ^ (2 : ℝ) ∂ν := lintegral_mono hin
      _ = eLpNorm f 2 μ ^ (2 : ℝ) := by
          rw [lintegral_mul_const _ hκm, hk1, one_mul]
  have hne : ∫⁻ x, ∫⁻ s, ENNReal.ofReal (k s) * ‖f (x - τ s)‖ₑ ^ (2 : ℝ) ∂ν ∂μ ≠ ⊤ :=
    (htot.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.2.ne)).ne
  have hfin : ∀ᵐ x ∂μ, ∫⁻ s, ENNReal.ofReal (k s) * ‖f (x - τ s)‖ₑ ^ (2 : ℝ) ∂ν < ⊤ :=
    ae_lt_top' hmeas.lintegral_prod_right' hne
  filter_upwards [hslice, hfin] with x hx hxfin
  have hCS : (∫⁻ s, ENNReal.ofReal (k s) * ‖f (x - τ s)‖ₑ ∂ν) ^ (2 : ℝ)
      ≤ ∫⁻ s, ENNReal.ofReal (k s) * ‖f (x - τ s)‖ₑ ^ (2 : ℝ) ∂ν :=
    lintegral_mul_sq_le (ν := ν) (κ := fun s => ENNReal.ofReal (k s))
      (a := fun s => ‖f (x - τ s)‖ₑ) hκm.aemeasurable hx.enorm hk1
  have hfin1 : ∫⁻ s, ENNReal.ofReal (k s) * ‖f (x - τ s)‖ₑ ∂ν ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hCS
    exact lt_irrefl _ (lt_of_le_of_lt hCS hxfin)
  have e : ∀ s, ‖k s • f (x - τ s)‖ₑ = ENNReal.ofReal (k s) * ‖f (x - τ s)‖ₑ := fun s => by
    rw [enorm_smul, Real.enorm_eq_ofReal (hk0 s)]
  refine ⟨hk.aestronglyMeasurable.smul hx, ?_⟩
  show (∫⁻ s, ‖k s • f (x - τ s)‖ₑ ∂ν) < ⊤
  rw [lintegral_congr e]
  exact lt_top_iff_ne_top.mpr hfin1

/-- An operator-valued average can be evaluated under the integral sign, for a.e. base
point. -/
theorem ae_average_clm_apply {k : S → ℝ} {τ : S → V} {G : V → V →L[ℝ] ℝ}
    (hk : Measurable k) (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫⁻ s, ENNReal.ofReal (k s) ∂ν = 1)
    (hτ : Measurable τ) (hG : MemLp G 2 μ) :
    ∀ᵐ x ∂μ, ∀ w : V,
      (∫ s, k s • G (x - τ s) ∂ν) w = ∫ s, k s • (G (x - τ s) w) ∂ν := by
  filter_upwards [ae_integrable_average hk hk0 hk1 hτ hG] with x hx
  intro w
  have h1 := ContinuousLinearMap.integral_apply hx w
  exact h1

end WeakDir

end OMA.TG

end M_WeakDir

section M_SteklovTotal

/-!
TG-4 (part 3). The total weak derivative of a Steklov average in the time direction.

Let `e` be a direction ('time') and `ℓ` a continuous linear functional with `ℓ e = 1` (the time
coordinate), so that `v - ℓ v • e` is the 'spatial part' of `v`.  Assume `u ∈ L²` has weak
derivatives only in the spatial directions, given by `Gu` (in `L²`).  Then the Steklov average
`S_h u` has a weak derivative in every direction:

  `D (S_h u) = (h⁻¹ (u(· + h e) - u)) ℓ + (S_h Gu) ∘ (id - ℓ ⊗ e)`.

* `steklovFDeriv`: the right-hand side.
* `isWeakFDerivOn_steklov`: it is the total weak derivative of `S_h u`.
* `memLp_steklovFDeriv`: it is in `L²`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution


section SteklovTotal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

/-- The total weak derivative of the Steklov average `S_h u` in the direction `e`, when `u` has
the spatial weak derivative `Gu`. -/
noncomputable def steklovFDeriv (e : V) (ℓ : V →L[ℝ] ℝ) (h : ℝ) (u : V → ℝ)
    (Gu : V → V →L[ℝ] ℝ) : V → V →L[ℝ] ℝ := fun z =>
  (h⁻¹ * (u (z + h • e) - u z)) • ℓ
    + (∫ s in Ioc (0 : ℝ) h, h⁻¹ • Gu (z - -(s • e))).comp
        (ContinuousLinearMap.id ℝ V - ℓ.smulRight e)

theorem steklovFDeriv_apply (e : V) (ℓ : V →L[ℝ] ℝ) (h : ℝ) (u : V → ℝ)
    (Gu : V → V →L[ℝ] ℝ) (z v : V) :
    steklovFDeriv e ℓ h u Gu z v
      = (h⁻¹ * (u (z + h • e) - u z)) * ℓ v
        + (∫ s in Ioc (0 : ℝ) h, h⁻¹ • Gu (z - -(s • e))) (v - ℓ v • e) := rfl

theorem memLp_clm_apply {G : V → V →L[ℝ] ℝ} (hG : MemLp G 2 μ) (w : V) :
    MemLp (fun z => G z w) 2 μ :=
  (ContinuousLinearMap.apply ℝ ℝ w).comp_memLp' hG

theorem memLp_diffQuot (e : V) (h : ℝ) {u : V → ℝ} (hu : MemLp u 2 μ) :
    MemLp (fun z => h⁻¹ * (u (z + h • e) - u z)) 2 μ := by
  have mshift : MemLp (fun x => u (x + h • e)) 2 μ :=
    hu.comp_measurePreserving (measurePreserving_add_right μ (h • e))
  exact (mshift.sub hu).const_mul h⁻¹

/-- The Steklov average of a function with spatial weak derivatives is weakly differentiable
in every direction. -/
theorem isWeakFDerivOn_steklov (e : V) (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ e = 1) {h : ℝ} (hh : 0 < h)
    {u : V → ℝ} {Gu : V → V →L[ℝ] ℝ} (hu : MemLp u 2 μ) (hG : MemLp Gu 2 μ)
    (hw : ∀ v : V, ℓ v = 0 → IsWeakDerivOn μ univ v u (fun z => Gu z v)) :
    IsWeakFDerivOn μ univ (fun x => ∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (x - -(s • e)))
      (steklovFDeriv e ℓ h u Gu) := by
  intro v
  have hw0 : ℓ (v - ℓ v • e) = 0 := by
    rw [map_sub, map_smul, hℓ, smul_eq_mul, mul_one, sub_self]
  have hGw : MemLp (fun z => Gu z (v - ℓ v • e)) 2 μ := memLp_clm_apply hG _
  have hk0 : ∀ _ : ℝ, 0 ≤ h⁻¹ := fun _ => inv_nonneg.mpr hh.le
  have hτ : Measurable fun s : ℝ => -(s • e) := (measurable_id.smul_const e).neg
  have d1 : IsWeakDerivOn μ univ (ℓ v • e)
      (fun x => ∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (x - -(s • e)))
      (fun z => ℓ v * (h⁻¹ * (u (z + h • e) - u z))) :=
    (isWeakDerivOn_steklov_dir (μ := μ) e hh hu).smul_dir (ℓ v)
  have d2 : IsWeakDerivOn μ univ (v - ℓ v • e)
      (fun x => ∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (x - -(s • e)))
      (fun x => ∫ s in Ioc (0 : ℝ) h, h⁻¹ • Gu (x - -(s • e)) (v - ℓ v • e)) :=
    (hw _ hw0).steklov e hh hu hGw
  have m0 : MemLp (fun x => ∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (x - -(s • e))) 2 μ :=
    memLp_average (ν := volume.restrict (Ioc (0 : ℝ) h)) (k := fun _ => h⁻¹)
      (τ := fun s => -(s • e)) measurable_const hk0 (setLIntegral_ofReal_inv hh) hτ hu
  have m1 : MemLp (fun z => ℓ v * (h⁻¹ * (u (z + h • e) - u z))) 2 μ :=
    (memLp_diffQuot e h hu).const_mul (ℓ v)
  have m2 : MemLp (fun x => ∫ s in Ioc (0 : ℝ) h, h⁻¹ • Gu (x - -(s • e)) (v - ℓ v • e)) 2 μ :=
    memLp_average (ν := volume.restrict (Ioc (0 : ℝ) h)) (k := fun _ => h⁻¹)
      (τ := fun s => -(s • e)) measurable_const hk0 (setLIntegral_ofReal_inv hh) hτ hGw
  have d3 := d1.add_dir d2 (m0.locallyIntegrable one_le_two) (m1.locallyIntegrable one_le_two)
    (m2.locallyIntegrable one_le_two)
  have hv : ℓ v • e + (v - ℓ v • e) = v := add_sub_cancel _ _
  rw [hv] at d3
  have hap := ae_average_clm_apply (μ := μ) (ν := volume.restrict (Ioc (0 : ℝ) h))
    (k := fun _ => h⁻¹) (τ := fun s => -(s • e)) measurable_const hk0
    (setLIntegral_ofReal_inv hh) hτ hG
  have hae : (fun z => ℓ v * (h⁻¹ * (u (z + h • e) - u z))
        + ∫ s in Ioc (0 : ℝ) h, h⁻¹ • Gu (z - -(s • e)) (v - ℓ v • e))
      =ᵐ[μ] fun z => steklovFDeriv e ℓ h u Gu z v := by
    filter_upwards [hap] with z hz
    rw [steklovFDeriv_apply, hz (v - ℓ v • e), mul_comm]
  exact d3.congr_ae (ae_eq_refl _) hae

theorem memLp_steklovFDeriv (e : V) (ℓ : V →L[ℝ] ℝ) {h : ℝ} (hh : 0 < h)
    {u : V → ℝ} {Gu : V → V →L[ℝ] ℝ} (hu : MemLp u 2 μ) (hG : MemLp Gu 2 μ) :
    MemLp (steklovFDeriv e ℓ h u Gu) 2 μ := by
  have hk0 : ∀ _ : ℝ, 0 ≤ h⁻¹ := fun _ => inv_nonneg.mpr hh.le
  have hτ : Measurable fun s : ℝ => -(s • e) := (measurable_id.smul_const e).neg
  have hI : MemLp (fun x => ∫ s in Ioc (0 : ℝ) h, h⁻¹ • Gu (x - -(s • e))) 2 μ :=
    memLp_average (ν := volume.restrict (Ioc (0 : ℝ) h)) (k := fun _ => h⁻¹)
      (τ := fun s => -(s • e)) measurable_const hk0 (setLIntegral_ofReal_inv hh) hτ hG
  have h1 := ((ContinuousLinearMap.id ℝ ℝ).smulRight ℓ).comp_memLp' (memLp_diffQuot (μ := μ) e h hu)
  have h2 := ((ContinuousLinearMap.compL ℝ V V ℝ).flip
      (ContinuousLinearMap.id ℝ V - ℓ.smulRight e)).comp_memLp' hI
  have key : steklovFDeriv e ℓ h u Gu = fun z =>
      ((ContinuousLinearMap.id ℝ ℝ).smulRight ℓ) (h⁻¹ * (u (z + h • e) - u z))
        + ((ContinuousLinearMap.compL ℝ V V ℝ).flip
            (ContinuousLinearMap.id ℝ V - ℓ.smulRight e))
          (∫ s in Ioc (0 : ℝ) h, h⁻¹ • Gu (z - -(s • e))) := by
    funext z
    simp only [steklovFDeriv, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.id_apply]
  rw [key]
  exact h1.add h2

end SteklovTotal

end OMA.TG

end M_SteklovTotal

section M_SteklovTest

/-!
TG-4 (part 4). Steklov averages as test functions.

* `steklovHull e h K`: the compact set `K - [0,h] e` that contains the support of the Steklov
  average of a function supported in `K`.
* `tsupport_steklov_subset`, `hasCompactSupport_steklov`.
* `integral_steklov_test_eq_zero`: a distributional identity `∫ (Dφ(A) - r φ) = 0` (smooth `φ`)
  may be tested with the Steklov average `S_h u` of a compactly supported `u ∈ L²` that has
  only spatial weak derivatives in `L²`.  This is the starting identity of the time-shift
  lemma.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution Pointwise


section SteklovTest

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

/-- The set `K - [0,h] e`. -/
def steklovHull (e : V) (h : ℝ) (K : Set V) : Set V :=
  K + (fun s : ℝ => -(s • e)) '' Icc (0 : ℝ) h

theorem isCompact_steklovHull (e : V) (h : ℝ) {K : Set V} (hK : IsCompact K) :
    IsCompact (steklovHull e h K) :=
  hK.add (isCompact_Icc.image ((continuous_id.smul continuous_const).neg))

theorem tsupport_steklov_subset (e : V) {h : ℝ} {u : V → ℝ} {K : Set V} (hK : IsCompact K)
    (hu : tsupport u ⊆ K) :
    tsupport (fun x => ∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (x - -(s • e))) ⊆ steklovHull e h K := by
  refine closure_minimal ?_ (isCompact_steklovHull e h hK).isClosed
  intro x hx
  by_contra hxT
  apply hx
  show ∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (x - -(s • e)) = 0
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  have h0 : u (x - -(s • e)) = 0 := by
    by_contra hne
    apply hxT
    exact ⟨x - -(s • e), hu (subset_tsupport _ hne), -(s • e), ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩,
      sub_add_cancel _ _⟩
  rw [h0, smul_zero]

theorem hasCompactSupport_steklov (e : V) {h : ℝ} {u : V → ℝ} {K : Set V} (hK : IsCompact K)
    (hu : tsupport u ⊆ K) :
    HasCompactSupport (fun x => ∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (x - -(s • e))) :=
  (isCompact_steklovHull e h hK).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_steklov_subset e hK hu)

/-- A distributional identity can be tested with a Steklov average of a compactly supported
`L²` function having spatial weak derivatives in `L²`. -/
theorem integral_steklov_test_eq_zero (e : V) (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ e = 1) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) {A : V → V} {r u : V → ℝ} {Gu : V → V →L[ℝ] ℝ} {K : Set V}
    (hK : IsCompact K) (huK : tsupport u ⊆ K) (hu : MemLp u 2 μ) (hG : MemLp Gu 2 μ)
    (hw : ∀ v : V, ℓ v = 0 → IsWeakDerivOn μ univ v u (fun z => Gu z v))
    (hA : MemLp A 2 (μ.restrict (cthickening δ (steklovHull e h K))))
    (hr : MemLp r 2 (μ.restrict (cthickening δ (steklovHull e h K))))
    (heq : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ cthickening δ (steklovHull e h K) →
        ∫ z, (fderiv ℝ φ z (A z) - r z * φ z) ∂μ = 0) :
    ∫ z in cthickening δ (steklovHull e h K),
      (steklovFDeriv e ℓ h u Gu z (A z)
        - r z * ∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (z - -(s • e))) ∂μ = 0 := by
  have hk0 : ∀ _ : ℝ, 0 ≤ h⁻¹ := fun _ => inv_nonneg.mpr hh.le
  have hτ : Measurable fun s : ℝ => -(s • e) := (measurable_id.smul_const e).neg
  have m0 : MemLp (fun x => ∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (x - -(s • e))) 2 μ :=
    memLp_average (ν := volume.restrict (Ioc (0 : ℝ) h)) (k := fun _ => h⁻¹)
      (τ := fun s => -(s • e)) measurable_const hk0 (setLIntegral_ofReal_inv hh) hτ hu
  exact integral_weak_test_eq_zero hδ (tsupport_steklov_subset e hK huK) hA hr heq m0
    (memLp_steklovFDeriv e ℓ hh hu hG) (hasCompactSupport_steklov e hK huK)
    (isWeakFDerivOn_steklov e ℓ hℓ hh hu hG hw)

end SteklovTest

end OMA.TG

end M_SteklovTest

section M_ShiftIneq

/-!
TG-4 (part 5). Sign of the time-difference term.

* `integral_mul_shift_sub_le`: if `n(z) (u(z+a) - u(z)) ≤ Φ(z+a) - Φ(z)` almost everywhere for an
  integrable `Φ`, then `∫ n(z) (u(z+a) - u(z)) ≤ 0`.
* `integral_mul_shift_sub_le_of_saturated`: the Hele-Shaw case `Φ = u`: if `n u(· + a) ≤ u(· + a)`
  and `n u = u` (the density is saturated where `u` lives), the same conclusion holds.

Applied with `a = h e` and `a = -h e` this gives the two one-sided inequalities of the
time-shift lemma.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution


section ShiftIneq

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

theorem integral_mul_shift_sub_le (a : V) {u n Φ : V → ℝ} (hΦ : Integrable Φ μ)
    (hint : Integrable (fun z => n z * (u (z + a) - u z)) μ)
    (hle : ∀ᵐ z ∂μ, n z * (u (z + a) - u z) ≤ Φ (z + a) - Φ z) :
    ∫ z, n z * (u (z + a) - u z) ∂μ ≤ 0 := by
  have hΦa : Integrable (fun z => Φ (z + a)) μ := hΦ.comp_add_right a
  have h1 : ∫ z, n z * (u (z + a) - u z) ∂μ ≤ ∫ z, (Φ (z + a) - Φ z) ∂μ :=
    integral_mono_ae hint (hΦa.sub hΦ) hle
  have h2 : ∫ z, (Φ (z + a) - Φ z) ∂μ = 0 := by
    rw [integral_sub hΦa hΦ, integral_add_right_eq_self (μ := μ) Φ a, sub_self]
  exact h1.trans h2.le

theorem integral_mul_shift_sub_le_of_saturated (a : V) {u n : V → ℝ} (hu : Integrable u μ)
    (hint : Integrable (fun z => n z * u (z + a)) μ)
    (hn1 : ∀ᵐ z ∂μ, n z * u (z + a) ≤ u (z + a)) (hnu : ∀ᵐ z ∂μ, n z * u z = u z) :
    ∫ z, n z * (u (z + a) - u z) ∂μ ≤ 0 := by
  have i2 : Integrable (fun z => n z * u z) μ := hu.congr (hnu.mono fun z hz => hz.symm)
  have q : ∀ z, n z * u (z + a) - n z * u z = n z * (u (z + a) - u z) := fun z => by ring
  have hint' : Integrable (fun z => n z * (u (z + a) - u z)) μ :=
    (hint.sub i2).congr (Eventually.of_forall q)
  refine integral_mul_shift_sub_le a hu hint' ?_
  filter_upwards [hn1, hnu] with z h1 h2
  rw [← q z, h2]
  linarith

end ShiftIneq

end OMA.TG

end M_ShiftIneq

section M_SteklovLimit

/-!
TG-4 (part 6). Limits of Steklov averages along a sequence `h i → 0+`.

* `tendsto_eLpNorm_steklov_sub_seq`: `S_{h i} f → f` in `L²` (form used in the weak-derivative
  modules).
* `tendsto_setIntegral_mul_steklov`: `∫_C r S_{h i} u → ∫_C r u` for `r ∈ L²(C)`, `u ∈ L²`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution


section SteklovLimit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

theorem tendsto_eLpNorm_steklov_sub_seq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (e : V) {f : V → F} (hf : MemLp f 2 μ) {h : ℕ → ℝ}
    (hpos : ∀ i, 0 < h i) (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm
      (fun x => (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • f (x - -(s • e))) - f x) 2 μ)
      atTop (𝓝 0) := by
  have hw : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hpos⟩
  have t := (tendsto_eLpNorm_steklov_sub (μ := μ) e hf).comp hw
  refine t.congr fun i => ?_
  have q : ∀ x, (h i)⁻¹ • ∫ s in Ioc (0 : ℝ) (h i), f (x + s • e)
      = ∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • f (x - -(s • e)) := fun x => by
    simp only [sub_neg_eq_add]
    exact (integral_smul _ _).symm
  exact congrArg (fun g => eLpNorm g 2 μ) (funext fun x => congrArg (fun t => t - f x) (q x))

theorem tendsto_setIntegral_mul_steklov (e : V) {u r : V → ℝ} {C : Set V} (hu : MemLp u 2 μ)
    (hr : MemLp r 2 (μ.restrict C)) {h : ℕ → ℝ} (hpos : ∀ i, 0 < h i)
    (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun i => ∫ z in C, r z * (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (z - -(s • e))) ∂μ)
      atTop (𝓝 (∫ z in C, r z * u z ∂μ)) := by
  have mS : ∀ i, MemLp (fun x => ∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (x - -(s • e))) 2 μ :=
    fun i => memLp_average (ν := volume.restrict (Ioc (0 : ℝ) (h i))) (k := fun _ => (h i)⁻¹)
      (τ := fun s => -(s • e)) measurable_const (fun _ => inv_nonneg.mpr (hpos i).le)
      (setLIntegral_ofReal_inv (hpos i)) ((measurable_id.smul_const e).neg) hu
  have mD : ∀ i, MemLp
      (fun x => (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (x - -(s • e))) - u x) 2 μ :=
    fun i => (mS i).sub hu
  have mDr : ∀ i, MemLp
      (fun x => (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (x - -(s • e))) - u x) 2 (μ.restrict C) :=
    fun i => (mD i).restrict C
  have t0 := tendsto_eLpNorm_steklov_sub_seq (μ := μ) e hu hpos hlim
  have t1 : Tendsto (fun i => eLpNorm
      (fun x => (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (x - -(s • e))) - u x) 2 (μ.restrict C))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t0 (fun _ => bot_le)
      (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have bd : ∀ i, ∀ᵐ x ∂(μ.restrict C),
      |r x * ((∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (x - -(s • e))) - u x)|
        ≤ 1 * (‖(∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (x - -(s • e))) - u x‖ * ‖r x‖) :=
    fun i => Eventually.of_forall fun x => le_of_eq (by
      rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm])
  have t2 := tendsto_integral_bilin_zero (μ := μ.restrict C)
    (w := fun i x => r x * ((∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (x - -(s • e))) - u x))
    (D := fun i x => (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (x - -(s • e))) - u x)
    (a := r) (C := 1) (fun i => hr.1.mul (mDr i).1) mDr hr bd t1
  have iru : Integrable (fun x => r x * u x) (μ.restrict C) :=
    integrable_of_bilin_bound (C := 1) (hr.1.mul (hu.restrict C).1) hr (hu.restrict C)
      (Eventually.of_forall fun x => le_of_eq (by
        rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))
  have iw : ∀ i, Integrable
      (fun x => r x * ((∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (x - -(s • e))) - u x))
      (μ.restrict C) := fun i =>
    integrable_of_bilin_bound (C := 1) (hr.1.mul (mDr i).1) hr (mDr i)
      (Eventually.of_forall fun x => le_of_eq (by
        rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))
  have split : ∀ i, ∫ z in C, r z * (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (z - -(s • e))) ∂μ
      = (∫ z in C, r z * ((∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (z - -(s • e))) - u z) ∂μ)
        + ∫ z in C, r z * u z ∂μ := fun i => by
    have q : ∀ z, r z * ∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (z - -(s • e))
        = r z * ((∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (z - -(s • e))) - u z) + r z * u z :=
      fun z => by ring
    exact (integral_congr_ae (Eventually.of_forall q)).trans (integral_add (iw i) iru)
  have t3 := t2.add_const (∫ z in C, r z * u z ∂μ)
  rw [zero_add] at t3
  exact t3.congr fun i => (split i).symm

end SteklovLimit

end OMA.TG

end M_SteklovLimit

section M_SteklovPass

/-!
TG-4 (part 7). Passing to the limit `h → 0+` in the Steklov-tested identity.

Setting: a distributional identity `∫ (Dφ(A) - r φ) = 0`, a direction `e` ('time') with a
functional `ℓ`, `ℓ e = 1`, and a compactly supported `u ∈ L²` having only spatial weak
derivatives `Gu ∈ L²`.

* `tendsto_setIntegral_clm_steklov`: `∫_C (S_h G)(F) → ∫_C G(F)` for `G ∈ L²`, `F ∈ L²(C)`.
* `integral_steklov_test_eq_zero'`: the tested identity on a fixed domain `cthickening δ T`.
* `tendsto_setIntegral_diffQuot`: the time-difference term
  `∫_C h⁻¹ (u(· + h e) - u) ℓ(A)` converges to `-∫_C (Gu(A - ℓ(A) e) - r u)`.
* `setIntegral_mul_shift_sub_le_of_saturated`: sign of the time-difference term when the density
  `n` is saturated on the support of `u` (`n u = u`, `n u(· + a) ≤ u(· + a)`).
* `setIntegral_weak_eq_zero_of_saturated`: the complementarity identity
  `∫_C (Gu(A - ℓ(A) e) - r u) = 0` for a saturated density `n = -ℓ(A)`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution Pointwise


section SteklovPass

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

/-!  Operator-valued Steklov averages -/

theorem tendsto_setIntegral_clm_steklov (e : V) {G : V → V →L[ℝ] ℝ} {F : V → V} {C : Set V}
    (hG : MemLp G 2 μ) (hF : MemLp F 2 (μ.restrict C)) {h : ℕ → ℝ} (hpos : ∀ i, 0 < h i)
    (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun i => ∫ z in C, (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (z - -(s • e))) (F z) ∂μ)
      atTop (𝓝 (∫ z in C, G z (F z) ∂μ)) := by
  have mS : ∀ i, MemLp (fun x => ∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (x - -(s • e))) 2 μ :=
    fun i => memLp_average (ν := volume.restrict (Ioc (0 : ℝ) (h i))) (k := fun _ => (h i)⁻¹)
      (τ := fun s => -(s • e)) measurable_const (fun _ => inv_nonneg.mpr (hpos i).le)
      (setLIntegral_ofReal_inv (hpos i)) ((measurable_id.smul_const e).neg) hG
  have mD : ∀ i, MemLp
      (fun x => (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (x - -(s • e))) - G x) 2 μ :=
    fun i => (mS i).sub hG
  have mDr : ∀ i, MemLp
      (fun x => (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (x - -(s • e))) - G x) 2 (μ.restrict C) :=
    fun i => (mD i).restrict C
  have t0 := tendsto_eLpNorm_steklov_sub_seq (μ := μ) e hG hpos hlim
  have t1 : Tendsto (fun i => eLpNorm
      (fun x => (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (x - -(s • e))) - G x) 2 (μ.restrict C))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t0 (fun _ => bot_le)
      (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have bd : ∀ i x, |((∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (x - -(s • e))) - G x) (F x)|
      ≤ 1 * (‖(∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (x - -(s • e))) - G x‖ * ‖F x‖) :=
    fun i x => by
      rw [one_mul, ← Real.norm_eq_abs]
      exact ContinuousLinearMap.le_opNorm _ _
  have mW : ∀ i, AEStronglyMeasurable
      (fun x => ((∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (x - -(s • e))) - G x) (F x))
      (μ.restrict C) := fun i => aestronglyMeasurable_clm_apply (mDr i).1 hF.1
  have t2 := tendsto_integral_bilin_zero (μ := μ.restrict C)
    (w := fun i x => ((∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (x - -(s • e))) - G x) (F x))
    (D := fun i x => (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (x - -(s • e))) - G x)
    (a := F) (C := 1) mW mDr hF (fun i => Eventually.of_forall (bd i)) t1
  have iGF : Integrable (fun x => G x (F x)) (μ.restrict C) :=
    integrable_of_bilin_bound (C := 1) (aestronglyMeasurable_clm_apply hG.1.restrict hF.1)
      (hG.restrict C) hF (Eventually.of_forall fun x => by
        rw [one_mul, ← Real.norm_eq_abs]
        exact ContinuousLinearMap.le_opNorm _ _)
  have iw : ∀ i, Integrable
      (fun x => ((∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (x - -(s • e))) - G x) (F x))
      (μ.restrict C) := fun i =>
    integrable_of_bilin_bound (C := 1) (mW i) (mDr i) hF (Eventually.of_forall (bd i))
  have split : ∀ i,
      ∫ z in C, (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (z - -(s • e))) (F z) ∂μ
      = (∫ z in C, ((∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (z - -(s • e))) - G z) (F z) ∂μ)
        + ∫ z in C, G z (F z) ∂μ := fun i => by
    have q : ∀ z, (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (z - -(s • e))) (F z)
        = ((∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • G (z - -(s • e))) - G z) (F z) + G z (F z) :=
      fun z => by
        rw [ContinuousLinearMap.sub_apply]
        ring
    exact (integral_congr_ae (Eventually.of_forall q)).trans (integral_add (iw i) iGF)
  have t3 := t2.add_const (∫ z in C, G z (F z) ∂μ)
  rw [zero_add] at t3
  exact t3.congr fun i => (split i).symm

/-!  The Steklov hull -/

theorem steklovHull_mono (e : V) {h h' : ℝ} (hle : h ≤ h') (K : Set V) :
    steklovHull e h K ⊆ steklovHull e h' K :=
  Set.add_subset_add_left (Set.image_mono (Icc_subset_Icc_right hle))

theorem subset_steklovHull (e : V) {h : ℝ} (hh : 0 ≤ h) (K : Set V) :
    K ⊆ steklovHull e h K := fun z hz =>
  ⟨z, hz, -((0 : ℝ) • e), ⟨0, ⟨le_rfl, hh⟩, rfl⟩, by
    show z + -((0 : ℝ) • e) = z
    rw [zero_smul, neg_zero, add_zero]⟩

theorem mem_steklovHull_of_shift (e : V) {h : ℝ} (hh : 0 ≤ h) {K : Set V} {z : V}
    (hz : z + h • e ∈ K) : z ∈ steklovHull e h K :=
  ⟨z + h • e, hz, -(h • e), ⟨h, ⟨hh, le_rfl⟩, rfl⟩, add_neg_cancel_right _ _⟩

/-- The Steklov-tested identity on a fixed domain `cthickening δ T`, `T ⊇ K - [0,h] e`. -/
theorem integral_steklov_test_eq_zero' (e : V) (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ e = 1) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) {A : V → V} {r u : V → ℝ} {Gu : V → V →L[ℝ] ℝ} {K T : Set V}
    (hK : IsCompact K) (huK : tsupport u ⊆ K) (hT : steklovHull e h K ⊆ T)
    (hu : MemLp u 2 μ) (hG : MemLp Gu 2 μ)
    (hw : ∀ v : V, ℓ v = 0 → IsWeakDerivOn μ univ v u (fun z => Gu z v))
    (hA : MemLp A 2 (μ.restrict (cthickening δ T)))
    (hr : MemLp r 2 (μ.restrict (cthickening δ T)))
    (heq : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ cthickening δ T →
        ∫ z, (fderiv ℝ φ z (A z) - r z * φ z) ∂μ = 0) :
    ∫ z in cthickening δ T,
      (steklovFDeriv e ℓ h u Gu z (A z)
        - r z * ∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (z - -(s • e))) ∂μ = 0 := by
  have hk0 : ∀ _ : ℝ, 0 ≤ h⁻¹ := fun _ => inv_nonneg.mpr hh.le
  have hτ : Measurable fun s : ℝ => -(s • e) := (measurable_id.smul_const e).neg
  have m0 : MemLp (fun x => ∫ s in Ioc (0 : ℝ) h, h⁻¹ • u (x - -(s • e))) 2 μ :=
    memLp_average (ν := volume.restrict (Ioc (0 : ℝ) h)) (k := fun _ => h⁻¹)
      (τ := fun s => -(s • e)) measurable_const hk0 (setLIntegral_ofReal_inv hh) hτ hu
  exact integral_weak_test_eq_zero hδ ((tsupport_steklov_subset e hK huK).trans hT) hA hr heq m0
    (memLp_steklovFDeriv e ℓ hh hu hG) (hasCompactSupport_steklov e hK huK)
    (isWeakFDerivOn_steklov e ℓ hℓ hh hu hG hw)

/-!  The limit of the time-difference term -/

/-- The time-difference term of the Steklov-tested identity converges, as `h → 0+`, to minus the
weak form tested with `u` itself. -/
theorem tendsto_setIntegral_diffQuot (e : V) (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ e = 1) {h₀ δ : ℝ}
    (hδ : 0 < δ) {A : V → V} {r u : V → ℝ} {Gu : V → V →L[ℝ] ℝ} {K T : Set V}
    (hK : IsCompact K) (huK : tsupport u ⊆ K) (hT : steklovHull e h₀ K ⊆ T)
    (hu : MemLp u 2 μ) (hG : MemLp Gu 2 μ)
    (hw : ∀ v : V, ℓ v = 0 → IsWeakDerivOn μ univ v u (fun z => Gu z v))
    (hA : MemLp A 2 (μ.restrict (cthickening δ T)))
    (hr : MemLp r 2 (μ.restrict (cthickening δ T)))
    (heq : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ cthickening δ T →
        ∫ z, (fderiv ℝ φ z (A z) - r z * φ z) ∂μ = 0)
    {h : ℕ → ℝ} (hpos : ∀ i, 0 < h i) (hle : ∀ i, h i ≤ h₀) (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun i => ∫ z in cthickening δ T,
        (h i)⁻¹ * (u (z + h i • e) - u z) * ℓ (A z) ∂μ) atTop
      (𝓝 (-∫ z in cthickening δ T, (Gu z (A z - ℓ (A z) • e) - r z * u z) ∂μ)) := by
  have I0 : ∀ i, ∫ z in cthickening δ T, (steklovFDeriv e ℓ (h i) u Gu z (A z)
      - r z * ∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (z - -(s • e))) ∂μ = 0 := fun i =>
    integral_steklov_test_eq_zero' e ℓ hℓ (hpos i) hδ hK huK
      ((steklovHull_mono e (hle i) K).trans hT) hu hG hw hA hr heq
  obtain ⟨Cs, hCs⟩ : ∃ Cs : Set V, Cs = cthickening δ T := ⟨_, rfl⟩
  rw [← hCs] at hA hr I0 ⊢
  have mℓ : MemLp (fun z => ℓ (A z)) 2 (μ.restrict Cs) := ℓ.comp_memLp' hA
  have hP := (ContinuousLinearMap.id ℝ V - ℓ.smulRight e).comp_memLp' hA
  have eP : (fun z => A z - ℓ (A z) • e)
      = fun z => (ContinuousLinearMap.id ℝ V - ℓ.smulRight e) (A z) := by
    funext z
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply]
  have mF : MemLp (fun z => A z - ℓ (A z) • e) 2 (μ.restrict Cs) := by
    rw [eP]
    exact hP
  have hτ : Measurable fun s : ℝ => -(s • e) := (measurable_id.smul_const e).neg
  have mSu : ∀ i, MemLp (fun x => ∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (x - -(s • e))) 2 μ :=
    fun i => memLp_average (ν := volume.restrict (Ioc (0 : ℝ) (h i))) (k := fun _ => (h i)⁻¹)
      (τ := fun s => -(s • e)) measurable_const (fun _ => inv_nonneg.mpr (hpos i).le)
      (setLIntegral_ofReal_inv (hpos i)) hτ hu
  have mSG : ∀ i, MemLp (fun x => ∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • Gu (x - -(s • e))) 2 μ :=
    fun i => memLp_average (ν := volume.restrict (Ioc (0 : ℝ) (h i))) (k := fun _ => (h i)⁻¹)
      (τ := fun s => -(s • e)) measurable_const (fun _ => inv_nonneg.mpr (hpos i).le)
      (setLIntegral_ofReal_inv (hpos i)) hτ hG
  have mq : ∀ i, MemLp (fun z => (h i)⁻¹ * (u (z + h i • e) - u z)) 2 μ :=
    fun i => memLp_diffQuot e (h i) hu
  have iT : ∀ i, Integrable (fun z => (h i)⁻¹ * (u (z + h i • e) - u z) * ℓ (A z))
      (μ.restrict Cs) := fun i =>
    integrable_of_bilin_bound (C := 1) ((mq i).1.restrict.mul mℓ.1) ((mq i).restrict Cs) mℓ
      (Eventually.of_forall fun z => le_of_eq (by
        rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))
  have iS : ∀ i, Integrable (fun z =>
      (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • Gu (z - -(s • e))) (A z - ℓ (A z) • e))
      (μ.restrict Cs) := fun i =>
    integrable_of_bilin_bound (C := 1)
      (aestronglyMeasurable_clm_apply (mSG i).1.restrict mF.1) ((mSG i).restrict Cs) mF
      (Eventually.of_forall fun z => by
        rw [one_mul, ← Real.norm_eq_abs]
        exact ContinuousLinearMap.le_opNorm _ _)
  have iR : ∀ i, Integrable (fun z =>
      r z * (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (z - -(s • e)))) (μ.restrict Cs) := fun i =>
    integrable_of_bilin_bound (C := 1) (hr.1.mul (mSu i).1.restrict) hr ((mSu i).restrict Cs)
      (Eventually.of_forall fun z => le_of_eq (by
        rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))
  have iGF : Integrable (fun z => Gu z (A z - ℓ (A z) • e)) (μ.restrict Cs) :=
    integrable_of_bilin_bound (C := 1) (aestronglyMeasurable_clm_apply hG.1.restrict mF.1)
      (hG.restrict Cs) mF (Eventually.of_forall fun z => by
        rw [one_mul, ← Real.norm_eq_abs]
        exact ContinuousLinearMap.le_opNorm _ _)
  have iru : Integrable (fun z => r z * u z) (μ.restrict Cs) :=
    integrable_of_bilin_bound (C := 1) (hr.1.mul hu.1.restrict) hr (hu.restrict Cs)
      (Eventually.of_forall fun z => le_of_eq (by
        rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))
  have id1 : ∀ i, ∫ z in Cs, (h i)⁻¹ * (u (z + h i • e) - u z) * ℓ (A z) ∂μ
      = (∫ z in Cs, r z * (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (z - -(s • e))) ∂μ)
        - ∫ z in Cs,
            (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • Gu (z - -(s • e))) (A z - ℓ (A z) • e) ∂μ :=
    fun i => by
      have e3 : ∀ z, steklovFDeriv e ℓ (h i) u Gu z (A z)
            - r z * (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (z - -(s • e)))
          = ((h i)⁻¹ * (u (z + h i • e) - u z) * ℓ (A z)
              + (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • Gu (z - -(s • e))) (A z - ℓ (A z) • e))
            - r z * (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • u (z - -(s • e))) := fun z => by
        rw [steklovFDeriv_apply]
      have isum : Integrable (fun z => (h i)⁻¹ * (u (z + h i • e) - u z) * ℓ (A z)
          + (∫ s in Ioc (0 : ℝ) (h i), (h i)⁻¹ • Gu (z - -(s • e))) (A z - ℓ (A z) • e))
          (μ.restrict Cs) := (iT i).add (iS i)
      have a1 := integral_sub isum (iR i)
      have a2 := integral_add (iT i) (iS i)
      have a3 := integral_congr_ae (μ := μ.restrict Cs) (Eventually.of_forall e3)
      have a4 := I0 i
      linarith
  have tR := tendsto_setIntegral_mul_steklov (μ := μ) e (C := Cs) hu hr hpos hlim
  have tS := tendsto_setIntegral_clm_steklov (μ := μ) e (C := Cs) hG mF hpos hlim
  have efin : (∫ z in Cs, r z * u z ∂μ) - ∫ z in Cs, Gu z (A z - ℓ (A z) • e) ∂μ
      = -∫ z in Cs, (Gu z (A z - ℓ (A z) • e) - r z * u z) ∂μ := by
    rw [integral_sub iGF iru]
    ring
  rw [← efin]
  exact (tR.sub tS).congr fun i => (id1 i).symm

/-!  Sign of the time-difference term for a saturated density -/

theorem integrable_of_memLp_two_of_tsupport_subset {u : V → ℝ} {K : Set V} (hK : IsCompact K)
    (huK : tsupport u ⊆ K) (hu : MemLp u 2 μ) : Integrable u μ := by
  have : IsFiniteMeasure (μ.restrict K) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact hK.measure_lt_top⟩
  have h1 : Integrable u (μ.restrict K) := (hu.restrict K).integrable one_le_two
  exact (integrableOn_iff_integrable_of_support_subset ((subset_tsupport u).trans huK)).mp h1

/-- If `n u = u` and `n u(· + a) ≤ u(· + a)` on a set `C` outside of which `u` and `u(· + a)`
vanish, then `∫_C n (u(· + a) - u) ≤ 0`. -/
theorem setIntegral_mul_shift_sub_le_of_saturated (a : V) {u n : V → ℝ} {C : Set V}
    (hu : MemLp u 2 μ) (hui : Integrable u μ) (hn : MemLp n 2 (μ.restrict C))
    (h0 : ∀ z, z ∉ C → u z = 0) (ha : ∀ z, z ∉ C → u (z + a) = 0)
    (hn1 : ∀ᵐ z ∂(μ.restrict C), n z * u (z + a) ≤ u (z + a))
    (hnu : ∀ᵐ z ∂(μ.restrict C), n z * u z = u z) :
    ∫ z in C, n z * (u (z + a) - u z) ∂μ ≤ 0 := by
  have mshift : MemLp (fun z => u (z + a)) 2 μ :=
    hu.comp_measurePreserving (measurePreserving_add_right μ a)
  have md : MemLp (fun z => u (z + a) - u z) 2 μ := mshift.sub hu
  have hint : Integrable (fun z => n z * (u (z + a) - u z)) (μ.restrict C) :=
    integrable_of_bilin_bound (C := 1) (hn.1.mul md.1.restrict) hn (md.restrict C)
      (Eventually.of_forall fun z => le_of_eq (by
        rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))
  have hua : Integrable (fun z => u (z + a)) μ := hui.comp_add_right a
  have isub : Integrable (fun z => u (z + a) - u z) μ := hua.sub hui
  have hle : ∫ z in C, n z * (u (z + a) - u z) ∂μ ≤ ∫ z in C, (u (z + a) - u z) ∂μ := by
    refine integral_mono_ae hint isub.restrict ?_
    filter_upwards [hn1, hnu] with z h1 h2
    have q : n z * (u (z + a) - u z) = n z * u (z + a) - n z * u z := by ring
    rw [q, h2]
    linarith
  have hz : ∀ z, z ∉ C → u (z + a) - u z = 0 := fun z hzC => by
    rw [h0 z hzC, ha z hzC, sub_zero]
  have e1 : ∫ z in C, (u (z + a) - u z) ∂μ = ∫ z, (u (z + a) - u z) ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hz
  have e2 : ∫ z, (u (z + a) - u z) ∂μ = 0 := by
    rw [integral_sub hua hui, integral_add_right_eq_self (μ := μ) u a, sub_self]
  rw [e1, e2] at hle
  exact hle

theorem exists_seq_pos_le_tendsto_zero {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ h : ℕ → ℝ, (∀ i, 0 < h i) ∧ (∀ i, h i ≤ h₀) ∧ Tendsto h atTop (𝓝 0) := by
  refine ⟨fun i : ℕ => h₀ * (1 / ((i : ℝ) + 1)), fun i => ?_, fun i => ?_, ?_⟩
  · have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    exact mul_pos hh₀ (one_div_pos.mpr hi)
  · have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    exact mul_le_of_le_one_right hh₀.le h1
  · have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul h₀
    rw [mul_zero] at t
    exact t

/-- **Complementarity from saturation.**  Let `n = -ℓ(A)` be the density in the identity
`∫ (Dφ(A) - r φ) = 0`.  If `n u = u` and `n u(· + a) ≤ u(· + a)` for all shifts, then the weak
form tested with `u` vanishes: `∫_C (Gu(A - ℓ(A) e) - r u) = 0`. -/
theorem setIntegral_weak_eq_zero_of_saturated (e : V) (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ e = 1)
    {h₀ δ : ℝ} (hh₀ : 0 < h₀) (hδ : 0 < δ) {A : V → V} {r u : V → ℝ} {Gu : V → V →L[ℝ] ℝ}
    {K T : Set V} (hK : IsCompact K) (huK : tsupport u ⊆ K) (hT : steklovHull e h₀ K ⊆ T)
    (hT' : steklovHull (-e) h₀ K ⊆ T) (hu : MemLp u 2 μ) (hG : MemLp Gu 2 μ)
    (hw : ∀ v : V, ℓ v = 0 → IsWeakDerivOn μ univ v u (fun z => Gu z v))
    (hA : MemLp A 2 (μ.restrict (cthickening δ T)))
    (hr : MemLp r 2 (μ.restrict (cthickening δ T)))
    (heq : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ cthickening δ T →
        ∫ z, (fderiv ℝ φ z (A z) - r z * φ z) ∂μ = 0)
    (hsat : ∀ᵐ z ∂(μ.restrict (cthickening δ T)), -ℓ (A z) * u z = u z)
    (hone : ∀ a : V, ∀ᵐ z ∂(μ.restrict (cthickening δ T)), -ℓ (A z) * u (z + a) ≤ u (z + a)) :
    ∫ z in cthickening δ T, (Gu z (A z - ℓ (A z) • e) - r z * u z) ∂μ = 0 := by
  obtain ⟨h, hpos, hle, hlim⟩ := exists_seq_pos_le_tendsto_zero hh₀
  have hui : Integrable u μ := integrable_of_memLp_two_of_tsupport_subset hK huK hu
  have mn : MemLp (fun z => -ℓ (A z)) 2 (μ.restrict (cthickening δ T)) :=
    (ℓ.comp_memLp' hA).neg
  have hTC : T ⊆ cthickening δ T := self_subset_cthickening T
  have h0 : ∀ z, z ∉ cthickening δ T → u z = 0 := fun z hz => by
    by_contra hne
    exact hz (hTC (hT (subset_steklovHull e hh₀.le K (huK (subset_tsupport u hne)))))
  have hsh : ∀ i z, z ∉ cthickening δ T → u (z + h i • e) = 0 := fun i z hz => by
    by_contra hne
    exact hz (hTC (hT (steklovHull_mono e (hle i) K
      (mem_steklovHull_of_shift e (hpos i).le (huK (subset_tsupport u hne))))))
  have hsh' : ∀ i z, z ∉ cthickening δ T → u (z + h i • -e) = 0 := fun i z hz => by
    by_contra hne
    exact hz (hTC (hT' (steklovHull_mono (-e) (hle i) K
      (mem_steklovHull_of_shift (-e) (hpos i).le (huK (subset_tsupport u hne))))))
  have sF : ∀ i, ∫ z in cthickening δ T, -ℓ (A z) * (u (z + h i • e) - u z) ∂μ ≤ 0 := fun i =>
    setIntegral_mul_shift_sub_le_of_saturated (h i • e) hu hui mn h0 (hsh i) (hone _) hsat
  have sB : ∀ i, ∫ z in cthickening δ T, -ℓ (A z) * (u (z + h i • -e) - u z) ∂μ ≤ 0 := fun i =>
    setIntegral_mul_shift_sub_le_of_saturated (h i • -e) hu hui mn h0 (hsh' i) (hone _) hsat
  have tF := tendsto_setIntegral_diffQuot e ℓ hℓ hδ hK huK hT hu hG hw hA hr heq hpos hle hlim
  have hℓ' : (-ℓ) (-e) = 1 := by
    rw [ContinuousLinearMap.neg_apply, map_neg, neg_neg, hℓ]
  have hw' : ∀ v : V, (-ℓ) v = 0 → IsWeakDerivOn μ univ v u (fun z => Gu z v) := fun v hv =>
    hw v (by
      rw [ContinuousLinearMap.neg_apply, neg_eq_zero] at hv
      exact hv)
  have tB := tendsto_setIntegral_diffQuot (-e) (-ℓ) hℓ' hδ hK huK hT' hu hG hw' hA hr heq
    hpos hle hlim
  have eB : ∫ z in cthickening δ T, (Gu z (A z - (-ℓ) (A z) • -e) - r z * u z) ∂μ
      = ∫ z in cthickening δ T, (Gu z (A z - ℓ (A z) • e) - r z * u z) ∂μ := by
    have q : ∀ z, Gu z (A z - (-ℓ) (A z) • -e) - r z * u z
        = Gu z (A z - ℓ (A z) • e) - r z * u z := fun z => by
      rw [ContinuousLinearMap.neg_apply, neg_smul_neg]
    exact integral_congr_ae (Eventually.of_forall q)
  rw [eB] at tB
  have fF : ∀ i, 0 ≤ ∫ z in cthickening δ T,
      (h i)⁻¹ * (u (z + h i • e) - u z) * ℓ (A z) ∂μ := fun i => by
    have q : ∀ z, (h i)⁻¹ * (u (z + h i • e) - u z) * ℓ (A z)
        = -((h i)⁻¹ * (-ℓ (A z) * (u (z + h i • e) - u z))) := fun z => by ring
    have e1 := integral_congr_ae (μ := μ.restrict (cthickening δ T)) (Eventually.of_forall q)
    rw [e1, integral_neg, integral_const_mul]
    have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hpos i).le) (sF i)
    linarith
  have fB : ∀ i, ∫ z in cthickening δ T,
      (h i)⁻¹ * (u (z + h i • -e) - u z) * (-ℓ) (A z) ∂μ ≤ 0 := fun i => by
    have q : ∀ z, (h i)⁻¹ * (u (z + h i • -e) - u z) * (-ℓ) (A z)
        = (h i)⁻¹ * (-ℓ (A z) * (u (z + h i • -e) - u z)) := fun z => by
      rw [ContinuousLinearMap.neg_apply]
      ring
    have e1 := integral_congr_ae (μ := μ.restrict (cthickening δ T)) (Eventually.of_forall q)
    rw [e1, integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hpos i).le) (sB i)
  have g1 := ge_of_tendsto' tF fF
  have g2 := le_of_tendsto' tB fB
  linarith

end SteklovPass

end OMA.TG

end M_SteklovPass

section M_Localize

/-!
TG-4 (part 8). The complementarity identity on an open set, tested with `ζ w`.

Setting: an open set `U`, a direction `e` ('time') with a functional `ℓ`, `ℓ e = 1`, and a
distributional identity `∫ (Dφ(A) - r φ) = 0` for test functions supported in `U`; the density
is `n = -ℓ(A)`.  The function `w ≥ 0` (the limit pressure) is in `L²`, has spatial weak
derivatives `Gw ∈ L²` on `U`, and the density is saturated on it: `n w = w`, `n ≤ 1` a.e. on `U`.

* `steklovHull_subset_cthickening`.
* `complementarity_of_saturated`: for every smooth `ζ ≥ 0` with compact support in `U`,
  `∫ (ζ Gw(F) + w Dζ(F) - r ζ w) = 0`, where `F = A - ℓ(A) e` is the spatial part of `A`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution Pointwise


section Localize

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

theorem steklovHull_subset_cthickening (e : V) {h ρ : ℝ} (hρ : h * ‖e‖ ≤ ρ) (K : Set V) :
    steklovHull e h K ⊆ cthickening ρ K := by
  intro z hz
  obtain ⟨x, hx, y, ⟨s, hs, hy⟩, hxy⟩ := hz
  have hzeq : z = x + -(s • e) := by
    subst hy
    exact hxy.symm
  refine mem_cthickening_of_dist_le z x ρ K hx ?_
  have e1 : dist z x = s * ‖e‖ := by
    rw [hzeq, dist_eq_norm, add_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
  rw [e1]
  exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg e)).trans hρ

/-- **Complementarity on an open set.** -/
theorem complementarity_of_saturated (e : V) (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ e = 1) {U : Set V}
    (hU : IsOpen U) {A : V → V} {r w ζ : V → ℝ} {Gw : V → V →L[ℝ] ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U)
    (hζ0 : ∀ z, 0 ≤ ζ z) (hw2 : MemLp w 2 μ) (hGw : MemLp Gw 2 μ)
    (hwd : ∀ v : V, ℓ v = 0 → IsWeakDerivOn μ U v w (fun z => Gw z v))
    (hw0 : ∀ z, 0 ≤ w z)
    (hA : ∀ S : Set V, IsCompact S → S ⊆ U → MemLp A 2 (μ.restrict S))
    (hr : ∀ S : Set V, IsCompact S → S ⊆ U → MemLp r 2 (μ.restrict S))
    (heq : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, (fderiv ℝ φ z (A z) - r z * φ z) ∂μ = 0)
    (hsat : ∀ᵐ z ∂(μ.restrict U), -ℓ (A z) * w z = w z)
    (hn1 : ∀ᵐ z ∂(μ.restrict U), -ℓ (A z) ≤ 1) :
    ∫ z, (ζ z * Gw z (A z - ℓ (A z) • e) + w z * fderiv ℝ ζ z (A z - ℓ (A z) • e)
      - r z * (ζ z * w z)) ∂μ = 0 := by
  have hζ1 := contDiff_one_of_top hζ
  obtain ⟨ε, hε, hεU⟩ := hζc.isCompact.exists_cthickening_subset_open hU hζU
  obtain ⟨K, hKdef⟩ : ∃ K : Set V, K = tsupport ζ := ⟨_, rfl⟩
  have hK : IsCompact K := by
    rw [hKdef]
    exact hζc.isCompact
  have hne : 0 < ‖e‖ + 1 := by positivity
  have hh₀ : 0 < ε / (2 * (‖e‖ + 1)) := by positivity
  have hδ : 0 < ε / 2 := by positivity
  have hb : ε / (2 * (‖e‖ + 1)) * ‖e‖ ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg e, hε]
  have hT1 : steklovHull e (ε / (2 * (‖e‖ + 1))) K ⊆ cthickening (ε / 2) K :=
    steklovHull_subset_cthickening e hb K
  have hT2 : steklovHull (-e) (ε / (2 * (‖e‖ + 1))) K ⊆ cthickening (ε / 2) K :=
    steklovHull_subset_cthickening (-e) (by
      rw [norm_neg]
      exact hb) K
  have hCU : cthickening (ε / 2) (cthickening (ε / 2) K) ⊆ U := by
    have h1 := cthickening_cthickening_subset hδ.le hδ.le K
    rw [add_halves] at h1
    rw [hKdef] at h1 ⊢
    exact h1.trans hεU
  have hCc : IsCompact (cthickening (ε / 2) (cthickening (ε / 2) K)) :=
    hK.cthickening.cthickening
  -- the test function `u = ζ w` and its spatial derivative
  obtain ⟨M, hM⟩ := hζc.exists_bound_of_continuous hζ.continuous
  obtain ⟨M', hM'⟩ := (hζc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hζ1.continuous_fderiv one_ne_zero)
  have huK : tsupport (fun z => ζ z * w z) ⊆ K := by
    rw [hKdef]
    exact tsupport_mul_subset_left
  have hu : MemLp (fun z => ζ z * w z) 2 μ :=
    MemLp.of_le_mul (c := M) hw2 (hζ.continuous.aestronglyMeasurable.mul hw2.1)
      (Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))
  have hG1 : MemLp (fun z => ζ z • Gw z) 2 μ :=
    MemLp.of_le_mul (c := M) hGw (hζ.continuous.aestronglyMeasurable.smul hGw.1)
      (Eventually.of_forall fun z => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))
  have hG2 : MemLp (fun z => w z • fderiv ℝ ζ z) 2 μ :=
    MemLp.of_le_mul (c := M') hw2
      (hw2.1.smul (hζ1.continuous_fderiv one_ne_zero).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [norm_smul, mul_comm ‖w z‖ _]
        exact mul_le_mul_of_nonneg_right (hM' z) (norm_nonneg _))
  have eG : (fun z => ζ z • Gw z + w z • fderiv ℝ ζ z)
      = fun z => ζ z • Gw z - -(w z • fderiv ℝ ζ z) := by
    funext z
    rw [sub_neg_eq_add]
  have hGu : MemLp (fun z => ζ z • Gw z + w z • fderiv ℝ ζ z) 2 μ := by
    rw [eG]
    exact hG1.sub hG2.neg
  have hwu : ∀ v : V, ℓ v = 0 → IsWeakDerivOn μ univ v (fun z => ζ z * w z)
      (fun z => (ζ z • Gw z + w z • fderiv ℝ ζ z) v) := fun v hv => by
    have h1 := (hwd v hv).mul_smooth (W := univ) (hw2.locallyIntegrable one_le_two)
      ((memLp_clm_apply hGw v).locallyIntegrable one_le_two) hζ (fun z hz => hζU hz.1)
    refine h1.congr_ae (ae_eq_refl _) (Eventually.of_forall fun z => ?_)
    show ζ z * Gw z v + fderiv ℝ ζ z v * w z = (ζ z • Gw z + w z • fderiv ℝ ζ z) v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hsatC : ∀ᵐ z ∂(μ.restrict (cthickening (ε / 2) (cthickening (ε / 2) K))),
      -ℓ (A z) * (ζ z * w z) = ζ z * w z := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hCU hsat] with z hz
    rw [mul_left_comm, hz]
  have honeC : ∀ a : V, ∀ᵐ z ∂(μ.restrict (cthickening (ε / 2) (cthickening (ε / 2) K))),
      -ℓ (A z) * (ζ (z + a) * w (z + a)) ≤ ζ (z + a) * w (z + a) := fun a => by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hCU hn1] with z hz
    exact mul_le_of_le_one_left (mul_nonneg (hζ0 _) (hw0 _)) hz
  have key := setIntegral_weak_eq_zero_of_saturated (μ := μ) e ℓ hℓ hh₀ hδ
    (A := A) (r := r) (u := fun z => ζ z * w z)
    (Gu := fun z => ζ z • Gw z + w z • fderiv ℝ ζ z)
    (K := K) (T := cthickening (ε / 2) K) hK huK hT1 hT2 hu hGu hwu
    (hA _ hCc hCU) (hr _ hCc hCU) (fun φ hφ hφc hφs => heq φ hφ hφc (hφs.trans hCU))
    hsatC honeC
  have hz0 : ∀ z, z ∉ cthickening (ε / 2) (cthickening (ε / 2) K) →
      ζ z * Gw z (A z - ℓ (A z) • e) + w z * fderiv ℝ ζ z (A z - ℓ (A z) • e)
        - r z * (ζ z * w z) = 0 := fun z hz => by
    have hzK : z ∉ tsupport ζ := fun h =>
      hz (self_subset_cthickening _ (self_subset_cthickening _ (by
        rw [hKdef]
        exact h)))
    have h1 : ζ z = 0 := by
      by_contra hne0
      exact hzK (subset_tsupport ζ hne0)
    have h2 : fderiv ℝ ζ z = 0 := fderiv_of_notMem_tsupport ℝ hzK
    rw [h1, h2]
    simp
  have e1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) hz0
  have e2 : ∀ z, (ζ z • Gw z + w z • fderiv ℝ ζ z) (A z - ℓ (A z) • e) - r z * (ζ z * w z)
      = ζ z * Gw z (A z - ℓ (A z) • e) + w z * fderiv ℝ ζ z (A z - ℓ (A z) • e)
        - r z * (ζ z * w z) := fun z => by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [← e1]
  exact (integral_congr_ae (Eventually.of_forall e2)).symm.trans key

end Localize

end OMA.TG

end M_Localize

section M_WeakChain

/-!
TG-5 (part 1). The one-sided weak chain rule (time-shift lemma, general form).

Setting as in `Localize.lean`: an open set `U`, a direction `e` with `ℓ e = 1`, the identity
`∫ (Dφ(A) - r φ) = 0` for test functions supported in `U`, density `n = -ℓ(A)`, and `w ∈ L²` with
spatial weak derivatives `Gw ∈ L²` on `U`.

* `tendsto_integral_mul_diffQuot`: `∫ b h⁻¹ (ζ(· + h e) - ζ) → ∫ b ∂_e ζ`.
* `weak_chain_rule_le`: if, for small `h > 0`, almost everywhere on the support of `ζ ≥ 0`,
  `b(z) - b(z - h e) ≤ w(z) (n(z) - n(z - h e))` (a convexity inequality `b = B(n)`, `w = B'(n)`),
  then `∫ (ζ Gw(F) + w Dζ(F) - r ζ w) ≤ ∫ b ∂_e ζ`, `F = A - ℓ(A) e`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution Pointwise


section WeakChain

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

theorem sub_mem_steklovHull (e : V) {h : ℝ} (hh : 0 ≤ h) {K : Set V} {z : V} (hz : z ∈ K) :
    z - h • e ∈ steklovHull e h K :=
  ⟨z, hz, -(h • e), ⟨h, ⟨hh, le_rfl⟩, rfl⟩, (sub_eq_add_neg _ _).symm⟩

/-- Difference quotients of a test function converge to the directional derivative, when
integrated against a locally integrable function. -/
theorem tendsto_integral_mul_diffQuot (e : V) {ζ b : V → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hb : LocallyIntegrable b μ) {S : Set V} (hS : IsCompact S)
    {h : ℕ → ℝ} (hpos : ∀ i, 0 < h i) (hlim : Tendsto h atTop (𝓝 0))
    (hsupp : ∀ i z, z ∉ S → ζ (z + h i • e) - ζ z = 0) :
    Tendsto (fun i => ∫ z, b z * ((h i)⁻¹ * (ζ (z + h i • e) - ζ z)) ∂μ) atTop
      (𝓝 (∫ z, b z * fderiv ℝ ζ z e ∂μ)) := by
  have hζ1 := contDiff_one_of_top hζ
  obtain ⟨M, hM⟩ := (hζc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hζ1.continuous_fderiv one_ne_zero)
  have hdiff : ∀ x, DifferentiableAt ℝ ζ x := fun x => hζ1.differentiable_one x
  have hq : ∀ i z, |(h i)⁻¹ * (ζ (z + h i • e) - ζ z)| ≤ M * ‖e‖ := fun i z => by
    have h1 : ‖ζ (z + h i • e) - ζ z‖ ≤ M * ‖z + h i • e - z‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x _ => hdiff x)
        (fun x _ => hM x) convex_univ (mem_univ _) (mem_univ _)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hpos i).le, Real.norm_eq_abs] at h1
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hpos i))]
    have hne : h i ≠ 0 := (hpos i).ne'
    calc (h i)⁻¹ * |ζ (z + h i • e) - ζ z|
        ≤ (h i)⁻¹ * (M * (h i * ‖e‖)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hpos i).le)
      _ = M * ‖e‖ := by
          field_simp
  have hpt : ∀ z, Tendsto (fun i => b z * ((h i)⁻¹ * (ζ (z + h i • e) - ζ z))) atTop
      (𝓝 (b z * fderiv ℝ ζ z e)) := fun z => by
    have hd : HasDerivAt (fun t : ℝ => ζ (z + t • e)) (fderiv ℝ ζ z e) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
        simpa using h0
      have h2 : HasFDerivAt ζ (fderiv ℝ ζ z) (z + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero]
        exact (hdiff z).hasFDerivAt
      exact h2.comp_hasDerivAt (0 : ℝ) h1
    have hs := hd.tendsto_slope_zero
    have hw : Tendsto h atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun i => (hpos i).ne'⟩
    have h3 := (hs.comp hw).const_mul (b z)
    refine h3.congr fun i => ?_
    simp [smul_eq_mul]
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hbS : Integrable (S.indicator b) μ :=
    (hb.integrableOn_isCompact hS).integrable_indicator hSm
  refine tendsto_integral_of_dominated_convergence (fun z => M * ‖e‖ * ‖S.indicator b z‖)
    (fun i => ?_) (hbS.norm.const_mul _) (fun i => Eventually.of_forall fun z => ?_)
    (Eventually.of_forall hpt)
  · exact hb.aestronglyMeasurable.mul (continuous_const.mul
      ((hζ.continuous.comp (continuous_id.add continuous_const)).sub
        hζ.continuous)).aestronglyMeasurable
  · by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_comm |b z| _]
      exact mul_le_mul_of_nonneg_right (hq i z) (abs_nonneg _)
    · rw [hsupp i z hz, mul_zero, mul_zero, norm_zero]
      exact mul_nonneg ((abs_nonneg _).trans (hq i z)) (norm_nonneg _)

/-- **One-sided weak chain rule.** -/
theorem weak_chain_rule_le (e : V) (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ e = 1) {U : Set V}
    (hU : IsOpen U) {A : V → V} {r w ζ b : V → ℝ} {Gw : V → V →L[ℝ] ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U)
    (hζ0 : ∀ z, 0 ≤ ζ z) (hw2 : MemLp w 2 μ) (hGw : MemLp Gw 2 μ)
    (hwd : ∀ v : V, ℓ v = 0 → IsWeakDerivOn μ U v w (fun z => Gw z v))
    (hA : ∀ S : Set V, IsCompact S → S ⊆ U → MemLp A 2 (μ.restrict S))
    (hr : ∀ S : Set V, IsCompact S → S ⊆ U → MemLp r 2 (μ.restrict S))
    (heq : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, (fderiv ℝ φ z (A z) - r z * φ z) ∂μ = 0)
    (hb : LocallyIntegrable b μ)
    (hconv : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ᵐ z ∂μ, z ∈ tsupport ζ →
      b z - b (z - h • e) ≤ w z * (ℓ (A (z - h • e)) - ℓ (A z))) :
    ∫ z, (ζ z * Gw z (A z - ℓ (A z) • e) + w z * fderiv ℝ ζ z (A z - ℓ (A z) • e)
      - r z * (ζ z * w z)) ∂μ ≤ ∫ z, b z * fderiv ℝ ζ z e ∂μ := by
  have hζ1 := contDiff_one_of_top hζ
  obtain ⟨h₁, hh₁, hcv⟩ := hconv
  obtain ⟨ε, hε, hεU⟩ := hζc.isCompact.exists_cthickening_subset_open hU hζU
  obtain ⟨K, hKdef⟩ : ∃ K : Set V, K = tsupport ζ := ⟨_, rfl⟩
  have hK : IsCompact K := by
    rw [hKdef]
    exact hζc.isCompact
  have hne : 0 < ‖e‖ + 1 := by positivity
  have hh₀' : 0 < ε / (2 * (‖e‖ + 1)) := by positivity
  have hδ : 0 < ε / 2 := by positivity
  have hb0 : ε / (2 * (‖e‖ + 1)) * ‖e‖ ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg e, hε]
  obtain ⟨h₀, hh₀def⟩ : ∃ h₀ : ℝ, h₀ = min (ε / (2 * (‖e‖ + 1))) h₁ := ⟨_, rfl⟩
  have hh₀ : 0 < h₀ := by
    rw [hh₀def]
    exact lt_min hh₀' hh₁
  have hh₀le1 : h₀ ≤ ε / (2 * (‖e‖ + 1)) := by
    rw [hh₀def]
    exact min_le_left _ _
  have hh₀le2 : h₀ ≤ h₁ := by
    rw [hh₀def]
    exact min_le_right _ _
  have hT1 : steklovHull e h₀ K ⊆ cthickening (ε / 2) K :=
    steklovHull_subset_cthickening e
      ((mul_le_mul_of_nonneg_right hh₀le1 (norm_nonneg e)).trans hb0) K
  have hCU : cthickening (ε / 2) (cthickening (ε / 2) K) ⊆ U := by
    have h1 := cthickening_cthickening_subset hδ.le hδ.le K
    rw [add_halves] at h1
    rw [hKdef] at h1 ⊢
    exact h1.trans hεU
  have hCc : IsCompact (cthickening (ε / 2) (cthickening (ε / 2) K)) :=
    hK.cthickening.cthickening
  obtain ⟨M, hM⟩ := hζc.exists_bound_of_continuous hζ.continuous
  obtain ⟨M', hM'⟩ := (hζc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hζ1.continuous_fderiv one_ne_zero)
  have huK : tsupport (fun z => ζ z * w z) ⊆ K := by
    rw [hKdef]
    exact tsupport_mul_subset_left
  have hu : MemLp (fun z => ζ z * w z) 2 μ :=
    MemLp.of_le_mul (c := M) hw2 (hζ.continuous.aestronglyMeasurable.mul hw2.1)
      (Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))
  have hG1 : MemLp (fun z => ζ z • Gw z) 2 μ :=
    MemLp.of_le_mul (c := M) hGw (hζ.continuous.aestronglyMeasurable.smul hGw.1)
      (Eventually.of_forall fun z => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))
  have hG2 : MemLp (fun z => w z • fderiv ℝ ζ z) 2 μ :=
    MemLp.of_le_mul (c := M') hw2
      (hw2.1.smul (hζ1.continuous_fderiv one_ne_zero).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [norm_smul, mul_comm ‖w z‖ _]
        exact mul_le_mul_of_nonneg_right (hM' z) (norm_nonneg _))
  have eG : (fun z => ζ z • Gw z + w z • fderiv ℝ ζ z)
      = fun z => ζ z • Gw z - -(w z • fderiv ℝ ζ z) := by
    funext z
    rw [sub_neg_eq_add]
  have hGu : MemLp (fun z => ζ z • Gw z + w z • fderiv ℝ ζ z) 2 μ := by
    rw [eG]
    exact hG1.sub hG2.neg
  have hwu : ∀ v : V, ℓ v = 0 → IsWeakDerivOn μ univ v (fun z => ζ z * w z)
      (fun z => (ζ z • Gw z + w z • fderiv ℝ ζ z) v) := fun v hv => by
    have h1 := (hwd v hv).mul_smooth (W := univ) (hw2.locallyIntegrable one_le_two)
      ((memLp_clm_apply hGw v).locallyIntegrable one_le_two) hζ (fun z hz => hζU hz.1)
    refine h1.congr_ae (ae_eq_refl _) (Eventually.of_forall fun z => ?_)
    show ζ z * Gw z v + fderiv ℝ ζ z v * w z = (ζ z • Gw z + w z • fderiv ℝ ζ z) v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  obtain ⟨h, hpos, hle, hlim⟩ := exists_seq_pos_le_tendsto_zero hh₀
  have tF := tendsto_setIntegral_diffQuot (μ := μ) e ℓ hℓ hδ
    (A := A) (r := r) (u := fun z => ζ z * w z)
    (Gu := fun z => ζ z • Gw z + w z • fderiv ℝ ζ z)
    (K := K) (T := cthickening (ε / 2) K) hK huK hT1 hu hGu hwu
    (hA _ hCc hCU) (hr _ hCc hCU) (fun φ hφ hφc hφs => heq φ hφ hφc (hφs.trans hCU))
    hpos hle hlim
  -- rename the domain
  obtain ⟨C, hCdef⟩ : ∃ C : Set V, C = cthickening (ε / 2) (cthickening (ε / 2) K) := ⟨_, rfl⟩
  rw [← hCdef] at tF hCU hCc
  have hKC : K ⊆ C := by
    rw [hCdef]
    exact (self_subset_cthickening K).trans (self_subset_cthickening _)
  have hTC : cthickening (ε / 2) K ⊆ C := by
    rw [hCdef]
    exact self_subset_cthickening _
  have hCm : MeasurableSet C := hCc.isClosed.measurableSet
  have hζK : ∀ z, z ∉ K → ζ z = 0 := fun z hz => by
    by_contra hne0
    exact hz (by
      rw [hKdef]
      exact subset_tsupport ζ hne0)
  have hsupp : ∀ i z, z ∉ C → ζ (z + h i • e) - ζ z = 0 := fun i z hz => by
    have h1 : ζ z = 0 := hζK z fun hzK => hz (hKC hzK)
    have h2 : ζ (z + h i • e) = 0 := hζK _ fun hzK =>
      hz (hTC (hT1 (steklovHull_mono e (hle i) K (mem_steklovHull_of_shift e (hpos i).le hzK))))
    rw [h1, h2, sub_zero]
  have tB := tendsto_integral_mul_diffQuot (μ := μ) e hζ hζc hb hCc hpos hlim hsupp
  -- the density, extended by zero outside `C`
  have mℓ : MemLp (fun z => ℓ (A z)) 2 (μ.restrict C) := ℓ.comp_memLp' (hA _ hCc hCU)
  obtain ⟨N, hNdef⟩ : ∃ N : V → ℝ, N = C.indicator (fun z => ℓ (A z)) := ⟨_, rfl⟩
  have hNin : ∀ z, z ∈ C → N z = ℓ (A z) := fun z hz => by
    rw [hNdef]
    exact Set.indicator_of_mem hz _
  have hNout : ∀ z, z ∉ C → N z = 0 := fun z hz => by
    rw [hNdef]
    exact Set.indicator_of_notMem hz _
  have mN : MemLp N 2 μ := by
    rw [hNdef]
    exact (memLp_indicator_iff_restrict hCm).mpr mℓ
  have key : ∀ i, -∫ z, b z * ((h i)⁻¹ * (ζ (z + h i • e) - ζ z)) ∂μ
      ≤ ∫ z in C, (h i)⁻¹ * (ζ (z + h i • e) * w (z + h i • e) - ζ z * w z) * ℓ (A z) ∂μ :=
    fun i => by
      obtain ⟨a, ha⟩ : ∃ a : V, a = h i • e := ⟨_, rfl⟩
      rw [← ha]
      have hci : 0 ≤ (h i)⁻¹ := inv_nonneg.mpr (hpos i).le
      -- integrability
      have mua : MemLp (fun z => ζ (z + a) * w (z + a)) 2 μ :=
        hu.comp_measurePreserving (measurePreserving_add_right μ a)
      have mNa : MemLp (fun z => N (z - a)) 2 μ :=
        mN.comp_measurePreserving (measurePreserving_sub_right μ a)
      have i1 : Integrable (fun z => ζ (z + a) * w (z + a) * N z) μ :=
        integrable_mul_of_memLp_two mua mN
      have i2 : Integrable (fun z => ζ z * w z * N z) μ := integrable_mul_of_memLp_two hu mN
      have i3 : Integrable (fun z => ζ z * w z * N (z - a)) μ :=
        integrable_mul_of_memLp_two hu mNa
      have J1 : Integrable (fun z => b z * ζ z) μ :=
        hb.integrable_smul_right_of_hasCompactSupport hζ.continuous hζc
      have J2 : Integrable (fun z => b z * ζ (z + a)) μ :=
        hb.integrable_smul_right_of_hasCompactSupport
          (hζ.continuous.comp (continuous_id.add continuous_const))
          (hζc.comp_homeomorph (Homeomorph.addRight a))
      have J3 : Integrable (fun z => b (z - a) * ζ z) μ := by
        have t := J2.comp_sub_right a
        refine t.congr (Eventually.of_forall fun z => ?_)
        show b (z - a) * ζ (z - a + a) = b (z - a) * ζ z
        rw [sub_add_cancel]
      -- Claim A
      have cA : ∫ z in C, (h i)⁻¹ * (ζ (z + a) * w (z + a) - ζ z * w z) * ℓ (A z) ∂μ
          = (h i)⁻¹ * (∫ z, ζ z * w z * N (z - a) ∂μ - ∫ z, ζ z * w z * N z ∂μ) := by
        have q1 : ∀ z, C.indicator
            (fun z => (h i)⁻¹ * (ζ (z + a) * w (z + a) - ζ z * w z) * ℓ (A z)) z
            = (h i)⁻¹ * (ζ (z + a) * w (z + a) * N z - ζ z * w z * N z) := fun z => by
          by_cases hz : z ∈ C
          · rw [Set.indicator_of_mem hz, hNin z hz]
            ring
          · rw [Set.indicator_of_notMem hz, hNout z hz]
            ring
        have s1 : ∫ z in C, (h i)⁻¹ * (ζ (z + a) * w (z + a) - ζ z * w z) * ℓ (A z) ∂μ
            = ∫ z, (h i)⁻¹ * (ζ (z + a) * w (z + a) * N z - ζ z * w z * N z) ∂μ :=
          (integral_indicator hCm).symm.trans (integral_congr_ae (Eventually.of_forall q1))
        have s2 : ∫ z, ζ (z + a) * w (z + a) * N z ∂μ = ∫ z, ζ z * w z * N (z - a) ∂μ := by
          have t := integral_sub_right_eq_self (μ := μ)
            (fun z => ζ (z + a) * w (z + a) * N z) a
          have q : ∀ z, ζ (z - a + a) * w (z - a + a) * N (z - a) = ζ z * w z * N (z - a) :=
            fun z => by rw [sub_add_cancel]
          exact t.symm.trans (integral_congr_ae (Eventually.of_forall q))
        rw [s1, integral_const_mul, integral_sub i1 i2, s2]
      -- Claim B
      have cB : ∫ z, b z * ((h i)⁻¹ * (ζ (z + a) - ζ z)) ∂μ
          = (h i)⁻¹ * (∫ z, b (z - a) * ζ z ∂μ - ∫ z, b z * ζ z ∂μ) := by
        have q1 : ∀ z, b z * ((h i)⁻¹ * (ζ (z + a) - ζ z))
            = (h i)⁻¹ * (b z * ζ (z + a) - b z * ζ z) := fun z => by ring
        have s2 : ∫ z, b z * ζ (z + a) ∂μ = ∫ z, b (z - a) * ζ z ∂μ := by
          have t := integral_sub_right_eq_self (μ := μ) (fun z => b z * ζ (z + a)) a
          have q : ∀ z, b (z - a) * ζ (z - a + a) = b (z - a) * ζ z :=
            fun z => by rw [sub_add_cancel]
          exact t.symm.trans (integral_congr_ae (Eventually.of_forall q))
        rw [integral_congr_ae (Eventually.of_forall q1), integral_const_mul,
          integral_sub J2 J1, s2]
      -- Claim C
      have cC : ∫ z, b z * ζ z ∂μ - ∫ z, b (z - a) * ζ z ∂μ
          ≤ ∫ z, ζ z * w z * N (z - a) ∂μ - ∫ z, ζ z * w z * N z ∂μ := by
        rw [← integral_sub J1 J3, ← integral_sub i3 i2]
        refine integral_mono_ae (J1.sub J3) (i3.sub i2) ?_
        have hc := hcv (h i) (hpos i) ((hle i).trans hh₀le2)
        rw [← ha] at hc
        filter_upwards [hc] with z hz
        by_cases hzK : z ∈ K
        · have hz' := hz (by
            rw [← hKdef]
            exact hzK)
          have hzC : z ∈ C := hKC hzK
          have hzaC : z - a ∈ C := by
            rw [ha]
            exact hTC (hT1 (steklovHull_mono e (hle i) K
              (sub_mem_steklovHull e (hpos i).le hzK)))
          have h5 := mul_le_mul_of_nonneg_left hz' (hζ0 z)
          show b z * ζ z - b (z - a) * ζ z ≤ ζ z * w z * N (z - a) - ζ z * w z * N z
          rw [hNin z hzC, hNin (z - a) hzaC]
          linarith
        · show b z * ζ z - b (z - a) * ζ z ≤ ζ z * w z * N (z - a) - ζ z * w z * N z
          rw [hζK z hzK]
          simp
      rw [cA, cB]
      have := mul_le_mul_of_nonneg_left cC hci
      linarith
  have hfin := le_of_tendsto_of_tendsto' tB.neg tF key
  -- back to the whole space
  have hz0 : ∀ z, z ∉ C →
      ζ z * Gw z (A z - ℓ (A z) • e) + w z * fderiv ℝ ζ z (A z - ℓ (A z) • e)
        - r z * (ζ z * w z) = 0 := fun z hz => by
    have hzK : z ∉ tsupport ζ := fun hmem => hz (hKC (by
      rw [hKdef]
      exact hmem))
    have h1 : ζ z = 0 := by
      by_contra hne0
      exact hzK (subset_tsupport ζ hne0)
    have h2 : fderiv ℝ ζ z = 0 := fderiv_of_notMem_tsupport ℝ hzK
    rw [h1, h2]
    simp
  have e1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) hz0
  have e2 : ∀ z, (ζ z • Gw z + w z • fderiv ℝ ζ z) (A z - ℓ (A z) • e) - r z * (ζ z * w z)
      = ζ z * Gw z (A z - ℓ (A z) • e) + w z * fderiv ℝ ζ z (A z - ℓ (A z) • e)
        - r z * (ζ z * w z) := fun z => by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have e3 := integral_congr_ae (μ := μ.restrict C) (Eventually.of_forall e2)
  rw [← e1]
  linarith

end WeakChain

end OMA.TG

end M_WeakChain

section M_ChainRule

/-!
TG-5 (part 2). The chain rule for weak derivatives of bounded `L²` functions.

* `normed_convolution_mem_Icc`: mollification keeps the values in a closed interval.
* `IsWeakDerivOn.comp_C1`: if `f ∈ L²` takes values in `[a, b]` a.e. and has the weak derivative
  `g ∈ L²` in the direction `v` on the whole space, then for `F ∈ C¹` the function `F ∘ f` has
  the weak derivative `F'(f) g`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution Pointwise


section ChainRule

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

/-- Mollification keeps the values in a closed interval. -/
theorem normed_convolution_mem_Icc (φ : ContDiffBump (0 : V)) {f : V → ℝ} {a b : ℝ}
    (hf : LocallyIntegrable f μ) (hr : ∀ᵐ z ∂μ, f z ∈ Icc a b) (x : V) :
    mol μ φ f x ∈ Icc a b := by
  have hex : Integrable (fun t => lsmul ℝ ℝ (φ.normed μ t) (f (x - t))) μ :=
    (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hf) x
  have hex' : Integrable (fun t => φ.normed μ t * f (x - t)) μ := hex
  have hae : ∀ᵐ t ∂μ, f (x - t) ∈ Icc a b :=
    (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae hr
  have hval : mol μ φ f x = ∫ t, φ.normed μ t * f (x - t) ∂μ := rfl
  have ha : ∫ t, φ.normed μ t * a ∂μ = a := by
    rw [integral_mul_const, φ.integral_normed, one_mul]
  have hb : ∫ t, φ.normed μ t * b ∂μ = b := by
    rw [integral_mul_const, φ.integral_normed, one_mul]
  have h1 : ∫ t, φ.normed μ t * a ∂μ ≤ ∫ t, φ.normed μ t * f (x - t) ∂μ := by
    refine integral_mono_ae (φ.integrable_normed.mul_const a) hex' ?_
    filter_upwards [hae] with t ht
    exact mul_le_mul_of_nonneg_left ht.1 (φ.nonneg_normed t)
  have h2 : ∫ t, φ.normed μ t * f (x - t) ∂μ ≤ ∫ t, φ.normed μ t * b ∂μ := by
    refine integral_mono_ae hex' (φ.integrable_normed.mul_const b) ?_
    filter_upwards [hae] with t ht
    exact mul_le_mul_of_nonneg_left ht.2 (φ.nonneg_normed t)
  rw [hval]
  exact ⟨ha ▸ h1, hb ▸ h2⟩

/-- **Chain rule** for a `C¹` function of a bounded `L²` function with an `L²` weak
derivative. -/
theorem IsWeakDerivOn.comp_C1 {v : V} {f g : V → ℝ} {F F' : ℝ → ℝ} {a b : ℝ}
    (hw : IsWeakDerivOn μ univ v f g) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hF : ∀ s, HasDerivAt F (F' s) s) (hF' : Continuous F')
    (hrange : ∀ᵐ z ∂μ, f z ∈ Icc a b) :
    IsWeakDerivOn μ univ v (fun z => F (f z)) (fun z => F' (f z) * g z) := by
  intro φ hφ hφc _
  have hφ1 := contDiff_one_of_top hφ
  have hfloc : LocallyIntegrable f μ := hf.locallyIntegrable one_le_two
  have hgloc : LocallyIntegrable g μ := hg.locallyIntegrable one_le_two
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
  obtain ⟨L0, hL0⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hF'.continuousOn (s := Icc a b))
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = max L0 0 := ⟨_, rfl⟩
  have hLnn : 0 ≤ L := by
    rw [hLdef]
    exact le_max_right _ _
  have hL : ∀ s ∈ Icc a b, |F' s| ≤ L := fun s hs => by
    rw [hLdef, ← Real.norm_eq_abs]
    exact (hL0 s hs).trans (le_max_left _ _)
  have hLip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |F s - F t| ≤ L * |s - t| := fun s hs t ht => by
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F) (f' := F') (C := L) (fun x _ => (hF x).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hL x hx) ht hs
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h
  -- mollifiers
  let ρ : ℕ → ContDiffBump (0 : V) := fun i =>
    { rIn := 1 / ((i : ℝ) + 2) / 2
      rOut := 1 / ((i : ℝ) + 2)
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hρlim : Tendsto (fun i => (ρ i).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨fi, hfi⟩ : ∃ fi : ℕ → V → ℝ, fi = fun i => mol μ (ρ i) f := ⟨_, rfl⟩
  obtain ⟨gi, hgi⟩ : ∃ gi : ℕ → V → ℝ, gi = fun i => mol μ (ρ i) g := ⟨_, rfl⟩
  have hsm : ∀ i, ContDiff ℝ ∞ (fi i) := fun i => by
    rw [hfi]
    exact (ρ i).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      ((ρ i).contDiff_normed (n := ⊤)) hfloc
  have hsm1 : ∀ i, ContDiff ℝ 1 (fi i) := fun i => contDiff_one_of_top (hsm i)
  have hgc : ∀ i, Continuous (gi i) := fun i => by
    rw [hgi]
    exact ((ρ i).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      ((ρ i).contDiff_normed (n := ⊤)) hgloc).continuous
  have hfiI : ∀ i x, fi i x ∈ Icc a b := fun i x => by
    rw [hfi]
    exact normed_convolution_mem_Icc (ρ i) hfloc hrange x
  have hfd : ∀ i x, fderiv ℝ (fi i) x v = gi i x := fun i x => by
    rw [hfi, hgi]
    exact fderiv_normed_convolution_eq_of_weakDeriv (ρ i) hfloc hw (subset_univ _)
  have hflim : Tendsto (fun i => eLpNorm (fun x => fi i x - f x) 2 μ) atTop (𝓝 0) := by
    rw [hfi]
    exact tendsto_eLpNorm_normed_convolution_sub (μ := μ) hρlim hf
  have hglim : Tendsto (fun i => eLpNorm (fun x => gi i x - g x) 2 μ) atTop (𝓝 0) := by
    rw [hgi]
    exact tendsto_eLpNorm_normed_convolution_sub (μ := μ) hρlim hg
  have hfi2 : ∀ i, MemLp (fi i) 2 μ := fun i =>
    ⟨(hsm i).continuous.aestronglyMeasurable, by
      rw [hfi]
      exact (eLpNorm_normed_convolution_le (ρ i) hf.1).trans_lt hf.2⟩
  have hgi2 : ∀ i, MemLp (gi i) 2 μ := fun i =>
    ⟨(hgc i).aestronglyMeasurable, by
      rw [hgi]
      exact (eLpNorm_normed_convolution_le (ρ i) hg.1).trans_lt hg.2⟩
  -- test function data
  have cφ : Continuous φ := hφ.continuous
  have cdφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sdφ : HasCompactSupport (fun x => fderiv ℝ φ x v) := hφc.fderiv_apply (𝕜 := ℝ) v
  have mφ2 : MemLp φ 2 μ := cφ.memLp_of_hasCompactSupport hφc
  have mdφ2 : MemLp (fun x => fderiv ℝ φ x v) 2 μ := cdφ.memLp_of_hasCompactSupport sdφ
  -- classical identity for the mollified functions
  have hder : ∀ i x, fderiv ℝ (fun y => F (fi i y)) x v = F' (fi i x) * gi i x := fun i x => by
    have h1 : HasFDerivAt (fi i) (fderiv ℝ (fi i) x) x :=
      ((hsm1 i).differentiable_one x).hasFDerivAt
    have h2 := (hF (fi i x)).comp_hasFDerivAt x h1
    have h3 : fderiv ℝ (fun y => F (fi i y)) x = F' (fi i x) • fderiv ℝ (fi i) x := h2.fderiv
    rw [h3, ContinuousLinearMap.smul_apply, hfd i x, smul_eq_mul]
  have hdiff : ∀ i x, DifferentiableAt ℝ (fun y => F (fi i y)) x := fun i x =>
    ((hF (fi i x)).comp_hasFDerivAt x
      ((hsm1 i).differentiable_one x).hasFDerivAt).differentiableAt
  have cFi : ∀ i, Continuous (fun x => F (fi i x)) := fun i => hFc.comp (hsm i).continuous
  have cF'i : ∀ i, Continuous (fun x => F' (fi i x)) := fun i => hF'.comp (hsm i).continuous
  have I1 : ∀ i, Integrable (fun x => F (fi i x) * fderiv ℝ φ x v) μ := fun i =>
    ((cFi i).mul cdφ).integrable_of_hasCompactSupport sdφ.mul_left
  have I2 : ∀ i, Integrable (fun x => F' (fi i x) * gi i x * φ x) μ := fun i =>
    (((cF'i i).mul (hgc i)).mul cφ).integrable_of_hasCompactSupport hφc.mul_left
  have I3 : ∀ i, Integrable (fun x => F (fi i x) * φ x) μ := fun i =>
    ((cFi i).mul cφ).integrable_of_hasCompactSupport hφc.mul_left
  have hid : ∀ i, ∫ x, F (fi i x) * fderiv ℝ φ x v ∂μ = -∫ x, F' (fi i x) * gi i x * φ x ∂μ :=
    fun i => by
      have e : (fun x => fderiv ℝ (fun y => F (fi i y)) x v * φ x)
          = fun x => F' (fi i x) * gi i x * φ x := by
        funext x
        rw [hder i x]
      have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
        (f := fun y => F (fi i y)) (g := φ) (v := v) (by
          rw [e]
          exact I2 i) (I1 i) (I3 i) (fun x _ => hdiff i x)
        (fun x _ => hφ1.differentiable_one x)
      rw [h, e]
  -- the left side converges
  have mFf : AEStronglyMeasurable (fun x => F (f x)) μ := hFc.comp_aestronglyMeasurable hf.1
  have mW : ∀ i, AEStronglyMeasurable
      (fun x => (F (fi i x) - F (f x)) * fderiv ℝ φ x v) μ := fun i =>
    ((cFi i).aestronglyMeasurable.sub mFf).mul cdφ.aestronglyMeasurable
  have bW : ∀ i, ∀ᵐ x ∂μ, |(F (fi i x) - F (f x)) * fderiv ℝ φ x v|
      ≤ L * (‖fi i x - f x‖ * ‖fderiv ℝ φ x v‖) := fun i => by
    filter_upwards [hrange] with x hx
    rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hLip _ (hfiI i x) _ hx) (abs_nonneg _)
  have hD1 : ∀ i, MemLp (fun x => fi i x - f x) 2 μ := fun i => (hfi2 i).sub hf
  have lW : Tendsto (fun i => ∫ x, (F (fi i x) - F (f x)) * fderiv ℝ φ x v ∂μ) atTop (𝓝 0) :=
    tendsto_integral_bilin_zero (μ := μ)
      (w := fun i x => (F (fi i x) - F (f x)) * fderiv ℝ φ x v)
      (D := fun i x => fi i x - f x) (a := fun x => fderiv ℝ φ x v) (C := L)
      mW hD1 mdφ2 bW hflim
  have iW : ∀ i, Integrable (fun x => (F (fi i x) - F (f x)) * fderiv ℝ φ x v) μ := fun i =>
    integrable_of_bilin_bound (C := L) (mW i) (hD1 i) mdφ2 (bW i)
  have I0 : Integrable (fun x => F (f x) * fderiv ℝ φ x v) μ := by
    have e : (fun x => F (f x) * fderiv ℝ φ x v)
        = fun x => F (fi 0 x) * fderiv ℝ φ x v
          - (F (fi 0 x) - F (f x)) * fderiv ℝ φ x v := by
      funext x
      ring
    rw [e]
    exact (I1 0).sub (iW 0)
  have lL : Tendsto (fun i => ∫ x, F (fi i x) * fderiv ℝ φ x v ∂μ) atTop
      (𝓝 (∫ x, F (f x) * fderiv ℝ φ x v ∂μ)) := by
    have e : ∀ i, ∫ x, F (fi i x) * fderiv ℝ φ x v ∂μ
        = (∫ x, (F (fi i x) - F (f x)) * fderiv ℝ φ x v ∂μ)
          + ∫ x, F (f x) * fderiv ℝ φ x v ∂μ := fun i => by
      rw [← integral_add (iW i) I0]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show F (fi i x) * fderiv ℝ φ x v
        = (F (fi i x) - F (f x)) * fderiv ℝ φ x v + F (f x) * fderiv ℝ φ x v
      ring
    have h := lW.add_const (∫ x, F (f x) * fderiv ℝ φ x v ∂μ)
    rw [zero_add] at h
    exact h.congr fun i => (e i).symm
  -- the right side: first term
  have mT : ∀ i, AEStronglyMeasurable (fun x => F' (fi i x) * (gi i x - g x) * φ x) μ :=
    fun i => (((cF'i i).aestronglyMeasurable.mul
      ((hgc i).aestronglyMeasurable.sub hg.1)).mul cφ.aestronglyMeasurable)
  have bT : ∀ i, ∀ᵐ x ∂μ, |F' (fi i x) * (gi i x - g x) * φ x|
      ≤ L * (‖gi i x - g x‖ * ‖φ x‖) := fun i => Eventually.of_forall fun x => by
    rw [abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hL _ (hfiI i x))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hD2 : ∀ i, MemLp (fun x => gi i x - g x) 2 μ := fun i => (hgi2 i).sub hg
  have lT : Tendsto (fun i => ∫ x, F' (fi i x) * (gi i x - g x) * φ x ∂μ) atTop (𝓝 0) :=
    tendsto_integral_bilin_zero (μ := μ)
      (w := fun i x => F' (fi i x) * (gi i x - g x) * φ x)
      (D := fun i x => gi i x - g x) (a := φ) (C := L) mT hD2 mφ2 bT hglim
  have iT : ∀ i, Integrable (fun x => F' (fi i x) * (gi i x - g x) * φ x) μ := fun i =>
    integrable_of_bilin_bound (C := L) (mT i) (hD2 i) mφ2 (bT i)
  -- the right side: second term, along an a.e. convergent subsequence
  have igφ : Integrable (fun x => g x * φ x) μ :=
    hgloc.integrable_smul_right_of_hasCompactSupport cφ hφc
  have iS : ∀ i, Integrable (fun x => F' (fi i x) * (g x * φ x)) μ := fun i => by
    refine Integrable.mono' (igφ.norm.const_mul L)
      ((cF'i i).aestronglyMeasurable.mul igφ.1) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hL _ (hfiI i x)) (norm_nonneg _)
  have hmeas : TendstoInMeasure μ fi atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun i => (hfi2 i).1) hf.1 hflim
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have lS : Tendsto (fun j => ∫ x, F' (fi (ns j) x) * (g x * φ x) ∂μ) atTop
      (𝓝 (∫ x, F' (f x) * (g x * φ x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => L * ‖g x * φ x‖)
      (fun j => (iS (ns j)).1) (igφ.norm.const_mul L) (fun j => Eventually.of_forall fun x => ?_)
      ?_
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hL _ (hfiI (ns j) x)) (norm_nonneg _)
    · filter_upwards [hae] with x hx
      exact ((hF'.tendsto (f x)).comp hx).mul_const _
  have eR : ∀ i, ∫ x, F' (fi i x) * gi i x * φ x ∂μ
      = (∫ x, F' (fi i x) * (gi i x - g x) * φ x ∂μ)
        + ∫ x, F' (fi i x) * (g x * φ x) ∂μ := fun i => by
    rw [← integral_add (iT i) (iS i)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show F' (fi i x) * gi i x * φ x
      = F' (fi i x) * (gi i x - g x) * φ x + F' (fi i x) * (g x * φ x)
    ring
  have lR : Tendsto (fun j => ∫ x, F' (fi (ns j) x) * gi (ns j) x * φ x ∂μ) atTop
      (𝓝 (∫ x, F' (f x) * (g x * φ x) ∂μ)) := by
    have h := (lT.comp hns.tendsto_atTop).add lS
    rw [zero_add] at h
    exact h.congr fun j => (eR (ns j)).symm
  have lL' : Tendsto (fun j => ∫ x, F' (fi (ns j) x) * gi (ns j) x * φ x ∂μ) atTop
      (𝓝 (-∫ x, F (f x) * fderiv ℝ φ x v ∂μ)) := by
    have h := (lL.comp hns.tendsto_atTop).neg
    refine h.congr fun j => ?_
    show -∫ x, F (fi (ns j) x) * fderiv ℝ φ x v ∂μ = _
    rw [hid (ns j), neg_neg]
  have hfin := tendsto_nhds_unique lL' lR
  have e3 : ∫ x, F' (f x) * g x * φ x ∂μ = ∫ x, F' (f x) * (g x * φ x) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => mul_assoc _ _ _)
  show ∫ x, F (f x) * fderiv ℝ φ x v ∂μ = -∫ x, F' (f x) * g x * φ x ∂μ
  rw [e3, ← hfin, neg_neg]

end ChainRule

end OMA.TG

end M_ChainRule

section M_Bridge

/-!
TG-6 (part 1). Bridge between the definitions of the statement (space-time `ℝ × ℝ^d`, the slab
`Q_T`, weak spatial gradients on `Q_T`) and the abstract weak derivatives.

* `instHaarST`: the volume on space-time is a Haar measure.
* `IsSpaceGrad.isWeakDerivOn_indicator`: the zero extension of a function of `L²(Q_T)` with a
  weak spatial gradient in `L²(Q_T)` has weak spatial derivatives on the whole space.
* `IsSpaceGrad.comp_C1`: chain rule for weak spatial gradients on `Q_T`.
* `IsSpaceGrad.mono`: restriction to a smaller slab.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2003_10731
open scoped ENNReal NNReal ContDiff


instance instHaarST (d : ℕ) : (volume : Measure (ST d)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

section Bridge

variable {d : ℕ}

theorem measurableSet_Q (T : ℝ) : MeasurableSet (Q d T) :=
  measurableSet_Ioo.prod MeasurableSet.univ

theorem isOpen_Q (T : ℝ) : IsOpen (Q d T) := isOpen_Ioo.prod isOpen_univ

theorem mem_Q {T : ℝ} {z : ST d} : z ∈ Q d T ↔ 0 < z.1 ∧ z.1 < T := by
  show z ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set (E d)) ↔ _
  rw [mem_prod]
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

theorem Q_subset {T T' : ℝ} (h : T ≤ T') : Q d T ⊆ Q d T' := fun _ hz =>
  mem_Q.2 ⟨(mem_Q.1 hz).1, (mem_Q.1 hz).2.trans_le h⟩

theorem integral_indicator_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) (f ψ : X → ℝ) :
    ∫ z, s.indicator f z * ψ z ∂μ = ∫ z in s, f z * ψ z ∂μ := by
  rw [← integral_indicator hs]
  exact integral_congr_ae (Eventually.of_forall fun z => (indicator_mul_left _ _ _).symm)

/-!  Cut-off in time -/

/-- A smooth cut-off in time: `1` on `[2/k, T - 2/k]`, `0` outside `(1/k, T - 1/k)`. -/
noncomputable def tcut (T k t : ℝ) : ℝ :=
  Real.smoothTransition (k * t - 1) * Real.smoothTransition (k * (T - t) - 1)

theorem tcut_contDiff (T k : ℝ) : ContDiff ℝ ∞ (tcut T k) := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => k * t - 1) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => k * (T - t) - 1) :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

theorem tcut_nonneg (T k t : ℝ) : 0 ≤ tcut T k t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem tcut_le_one (T k t : ℝ) : tcut T k t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem inv_lt_of_one_lt_mul {k s : ℝ} (hk : 0 < k) (h : 1 < k * s) : k⁻¹ < s := by
  have hki : 0 < k⁻¹ := inv_pos.mpr hk
  have e : k⁻¹ * (k * s) = s := by rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  calc k⁻¹ = k⁻¹ * 1 := (mul_one _).symm
    _ < k⁻¹ * (k * s) := mul_lt_mul_of_pos_left h hki
    _ = s := e

theorem tcut_ne_zero {T k t : ℝ} (hk : 0 < k) (h : tcut T k t ≠ 0) :
    k⁻¹ < t ∧ t < T - k⁻¹ := by
  have h1 : Real.smoothTransition (k * t - 1) ≠ 0 := left_ne_zero_of_mul h
  have h2 : Real.smoothTransition (k * (T - t) - 1) ≠ 0 := right_ne_zero_of_mul h
  have h1' : 0 < k * t - 1 := by
    by_contra hle
    exact h1 (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
  have h2' : 0 < k * (T - t) - 1 := by
    by_contra hle
    exact h2 (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
  have a1 : k⁻¹ < t := inv_lt_of_one_lt_mul hk (by linarith)
  have a2 : k⁻¹ < T - t := inv_lt_of_one_lt_mul hk (by linarith)
  exact ⟨a1, by linarith⟩

theorem tcut_eq_one {T k t : ℝ} (h1 : 2 ≤ k * t) (h2 : 2 ≤ k * (T - t)) : tcut T k t = 1 := by
  unfold tcut
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem tendsto_tcut {T t : ℝ} (h0 : 0 < t) (hT : t < T) :
    Tendsto (fun k : ℕ => tcut T ((k : ℝ) + 1) t) atTop (𝓝 1) := by
  have hs : 0 < T - t := sub_pos.mpr hT
  refine tendsto_atTop_of_eventually_const (i₀ := ⌈2 / t⌉₊ + ⌈2 / (T - t)⌉₊) fun k hk => ?_
  have hk' : ((⌈2 / t⌉₊ + ⌈2 / (T - t)⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  rw [Nat.cast_add] at hk'
  have c1 : 2 / t ≤ (⌈2 / t⌉₊ : ℝ) := Nat.le_ceil _
  have c2 : 2 / (T - t) ≤ (⌈2 / (T - t)⌉₊ : ℝ) := Nat.le_ceil _
  have n1 : (0 : ℝ) ≤ (⌈2 / t⌉₊ : ℝ) := Nat.cast_nonneg _
  have n2 : (0 : ℝ) ≤ (⌈2 / (T - t)⌉₊ : ℝ) := Nat.cast_nonneg _
  refine tcut_eq_one ?_ ?_
  · have e : 2 / t * t = 2 := div_mul_cancel₀ 2 h0.ne'
    have := mul_le_mul_of_nonneg_right (show 2 / t ≤ (k : ℝ) + 1 by linarith) h0.le
    linarith
  · have e : 2 / (T - t) * (T - t) = 2 := div_mul_cancel₀ 2 hs.ne'
    have := mul_le_mul_of_nonneg_right (show 2 / (T - t) ≤ (k : ℝ) + 1 by linarith) hs.le
    linarith

/-- Spatial derivatives ignore a factor depending on time only. -/
theorem fderiv_time_mul {η : ℝ → ℝ} {φ : ST d → ℝ} (hη : ContDiff ℝ 1 η) (hφ : ContDiff ℝ 1 φ)
    (z : ST d) (v : E d) :
    fderiv ℝ (fun y : ST d => η y.1 * φ y) z ((0, v) : ST d)
      = η z.1 * fderiv ℝ φ z ((0, v) : ST d) := by
  have h1 : HasFDerivAt (fun y : ST d => η y.1)
      (deriv η z.1 • ContinuousLinearMap.fst ℝ ℝ (E d)) z :=
    ((hη.differentiable_one z.1).hasDerivAt).comp_hasFDerivAt z hasFDerivAt_fst
  have h2 : HasFDerivAt φ (fderiv ℝ φ z) z := (hφ.differentiable_one z).hasFDerivAt
  have h3 := (h1.mul h2).fderiv
  have e : (fun y : ST d => η y.1 * φ y) = (fun y : ST d => η y.1) * φ := rfl
  rw [e, h3]
  simp

theorem tendsto_setIntegral_tcut {T : ℝ} {a ψ : ST d → ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (Q d T))) (hψ : Continuous ψ)
    (hi : Integrable (fun z => a z * ψ z) (volume.restrict (Q d T))) :
    Tendsto (fun k : ℕ => ∫ z in Q d T, a z * (tcut T ((k : ℝ) + 1) z.1 * ψ z)) atTop
      (𝓝 (∫ z in Q d T, a z * ψ z)) := by
  have ck : ∀ k : ℕ, Continuous (fun z : ST d => tcut T ((k : ℝ) + 1) z.1) := fun k =>
    (tcut_contDiff T _).continuous.comp continuous_fst
  refine tendsto_integral_of_dominated_convergence (fun z => ‖a z * ψ z‖)
    (fun k => ha.mul ((ck k).mul hψ).aestronglyMeasurable) hi.norm
    (fun k => Eventually.of_forall fun z => ?_) ?_
  · rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (tcut_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (tcut_le_one _ _ _)) (norm_nonneg _)
  · refine (ae_restrict_iff' (measurableSet_Q T)).mpr (Eventually.of_forall fun z hz => ?_)
    have ht := tendsto_tcut (mem_Q.1 hz).1 (mem_Q.1 hz).2
    have h := (ht.mul_const (ψ z)).const_mul (a z)
    rwa [one_mul] at h

/-!  Zero extension of weak spatial gradients -/

/-- The zero extension of `f ∈ L²(Q_T)` with weak spatial gradient `g ∈ L²(Q_T)` has the weak
derivative `1_Q ⟨g, v⟩` in the spatial direction `v` on the whole space-time. -/
theorem IsSpaceGrad.isWeakDerivOn_indicator {T : ℝ} {f : ST d → ℝ} {g : ST d → E d}
    (hf : MemLp f 2 (volume.restrict (Q d T))) (hg : MemLp g 2 (volume.restrict (Q d T)))
    (h : IsSpaceGrad T f g) (v : E d) :
    IsWeakDerivOn volume univ ((0, v) : ST d) ((Q d T).indicator f)
      ((Q d T).indicator fun z => inner ℝ (g z) v) := by
  intro φ hφ hφc _
  have hφ1 := contDiff_one_of_top hφ
  have hQ := measurableSet_Q (d := d) T
  have cdφ : Continuous (fun z => fderiv ℝ φ z ((0, v) : ST d)) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sdφ : HasCompactSupport (fun z => fderiv ℝ φ z ((0, v) : ST d)) :=
    hφc.fderiv_apply (𝕜 := ℝ) _
  have mdφ : MemLp (fun z => fderiv ℝ φ z ((0, v) : ST d)) 2 (volume.restrict (Q d T)) :=
    (cdφ.memLp_of_hasCompactSupport sdφ).restrict _
  have mφ : MemLp φ 2 (volume.restrict (Q d T)) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
  have hgv : MemLp (fun z => inner ℝ (g z) v) 2 (volume.restrict (Q d T)) := hg.inner_const v
  have hk : ∀ k : ℕ,
      ∫ z in Q d T, f z * (tcut T ((k : ℝ) + 1) z.1 * fderiv ℝ φ z ((0, v) : ST d))
        = -∫ z in Q d T, inner ℝ (g z) v * (tcut T ((k : ℝ) + 1) z.1 * φ z) := fun k => by
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsm : ContDiff ℝ ∞ (fun z : ST d => tcut T ((k : ℝ) + 1) z.1 * φ z) :=
      ((tcut_contDiff T _).comp contDiff_fst).mul hφ
    have hcs : HasCompactSupport (fun z : ST d => tcut T ((k : ℝ) + 1) z.1 * φ z) :=
      hφc.mul_left
    have hts : tsupport (fun z : ST d => tcut T ((k : ℝ) + 1) z.1 * φ z) ⊆ Q d T := by
      have hcl : IsClosed
          (Prod.fst ⁻¹' Icc ((k : ℝ) + 1)⁻¹ (T - ((k : ℝ) + 1)⁻¹) : Set (ST d)) :=
        isClosed_Icc.preimage continuous_fst
      have hsub : Function.support (fun z : ST d => tcut T ((k : ℝ) + 1) z.1 * φ z)
          ⊆ Prod.fst ⁻¹' Icc ((k : ℝ) + 1)⁻¹ (T - ((k : ℝ) + 1)⁻¹) := fun z hz => by
        have h1 := tcut_ne_zero hkpos (left_ne_zero_of_mul (Function.mem_support.mp hz))
        exact ⟨h1.1.le, h1.2.le⟩
      intro z hz
      have h2 : z.1 ∈ Icc ((k : ℝ) + 1)⁻¹ (T - ((k : ℝ) + 1)⁻¹) := closure_minimal hsub hcl hz
      have hki : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr hkpos
      exact mem_Q.2 ⟨lt_of_lt_of_le hki h2.1, lt_of_le_of_lt h2.2 (by linarith)⟩
    have h3 := h _ hsm hcs hts v
    have e1 : ∀ z : ST d, dx (fun z : ST d => tcut T ((k : ℝ) + 1) z.1 * φ z) z v
        = tcut T ((k : ℝ) + 1) z.1 * fderiv ℝ φ z ((0, v) : ST d) := fun z =>
      fderiv_time_mul (contDiff_one_of_top (tcut_contDiff T _)) hφ1 z v
    simp only [e1] at h3
    exact h3
  have iL : Integrable (fun z => f z * fderiv ℝ φ z ((0, v) : ST d))
      (volume.restrict (Q d T)) :=
    integrable_of_bilin_bound (C := 1) (hf.1.mul mdφ.1) hf mdφ (Eventually.of_forall fun z =>
      le_of_eq (by rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))
  have iR : Integrable (fun z => inner ℝ (g z) v * φ z) (volume.restrict (Q d T)) :=
    integrable_of_bilin_bound (C := 1) (hgv.1.mul mφ.1) hgv mφ (Eventually.of_forall fun z =>
      le_of_eq (by rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))
  have lL := tendsto_setIntegral_tcut hf.1 cdφ iL
  have lR := (tendsto_setIntegral_tcut hgv.1 hφ.continuous iR).neg
  have lL' : Tendsto (fun k : ℕ =>
      ∫ z in Q d T, f z * (tcut T ((k : ℝ) + 1) z.1 * fderiv ℝ φ z ((0, v) : ST d))) atTop
      (𝓝 (-∫ z in Q d T, inner ℝ (g z) v * φ z)) := lR.congr fun k => (hk k).symm
  have hfin := tendsto_nhds_unique lL lL'
  show ∫ z, (Q d T).indicator f z * fderiv ℝ φ z ((0, v) : ST d)
    = -∫ z, (Q d T).indicator (fun z => inner ℝ (g z) v) z * φ z
  rw [integral_indicator_mul hQ, integral_indicator_mul hQ]
  exact hfin

/-- Integrals of functions vanishing outside `Q_T`. -/
theorem setIntegral_Q_eq_integral {T : ℝ} {F : ST d → ℝ} (h : ∀ z, z ∉ Q d T → F z = 0) :
    ∫ z in Q d T, F z = ∫ z, F z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero h

/-- Restriction of a weak spatial gradient to a smaller slab. -/
theorem IsSpaceGrad.mono {T T' : ℝ} {f : ST d → ℝ} {g : ST d → E d} (h : IsSpaceGrad T' f g)
    (hT : T ≤ T') : IsSpaceGrad T f g := by
  intro φ hφ hφc hφQ v
  have h1 := h φ hφ hφc (hφQ.trans (Q_subset hT)) v
  have z1 : ∀ z, z ∉ Q d T → f z * dx φ z v = 0 := fun z hz => by
    have h0 : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ fun hmem => hz (hφQ hmem)
    show f z * fderiv ℝ φ z ((0, v) : ST d) = 0
    rw [h0]
    simp
  have z2 : ∀ z, z ∉ Q d T → inner ℝ (g z) v * φ z = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport fun hmem => hz (hφQ hmem), mul_zero]
  have z1' : ∀ z, z ∉ Q d T' → f z * dx φ z v = 0 := fun z hz =>
    z1 z fun hmem => hz (Q_subset hT hmem)
  have z2' : ∀ z, z ∉ Q d T' → inner ℝ (g z) v * φ z = 0 := fun z hz =>
    z2 z fun hmem => hz (Q_subset hT hmem)
  rw [setIntegral_Q_eq_integral z1, setIntegral_Q_eq_integral z2]
  rw [setIntegral_Q_eq_integral z1', setIntegral_Q_eq_integral z2'] at h1
  exact h1

/-- **Chain rule** for weak spatial gradients on `Q_T`. -/
theorem IsSpaceGrad.comp_C1 {T : ℝ} {f : ST d → ℝ} {g : ST d → E d} {F F' : ℝ → ℝ} {a b : ℝ}
    (hf : MemLp f 2 (volume.restrict (Q d T))) (hg : MemLp g 2 (volume.restrict (Q d T)))
    (h : IsSpaceGrad T f g) (hF : ∀ s, HasDerivAt F (F' s) s) (hF' : Continuous F')
    (ha : a ≤ 0) (hb : 0 ≤ b) (hrange : ∀ᵐ z ∂(volume.restrict (Q d T)), f z ∈ Icc a b) :
    IsSpaceGrad T (fun z => F (f z)) (fun z => F' (f z) • g z) := by
  intro φ hφ hφc hφQ v
  have hQ := measurableSet_Q (d := d) T
  have hgv : MemLp (fun z => inner ℝ (g z) v) 2 (volume.restrict (Q d T)) := hg.inner_const v
  have hr : ∀ᵐ z, (Q d T).indicator f z ∈ Icc a b := by
    filter_upwards [(ae_restrict_iff' hQ).mp hrange] with z hz
    by_cases hmem : z ∈ Q d T
    · rw [indicator_of_mem hmem]
      exact hz hmem
    · rw [indicator_of_notMem hmem]
      exact ⟨ha, hb⟩
  have h1 := (IsSpaceGrad.isWeakDerivOn_indicator hf hg h v).comp_C1
    ((memLp_indicator_iff_restrict hQ).2 hf) ((memLp_indicator_iff_restrict hQ).2 hgv)
    hF hF' hr
  have h2 := h1 φ hφ hφc (subset_univ _)
  have z1 : ∀ z, z ∉ Q d T →
      F ((Q d T).indicator f z) * fderiv ℝ φ z ((0, v) : ST d) = 0 := fun z hz => by
    have h0 : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ fun hmem => hz (hφQ hmem)
    rw [h0]
    simp
  have z2 : ∀ z, z ∉ Q d T →
      F' ((Q d T).indicator f z) * (Q d T).indicator (fun z => inner ℝ (g z) v) z * φ z = 0 :=
    fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun hmem => hz (hφQ hmem), mul_zero]
  rw [← setIntegral_Q_eq_integral z1, ← setIntegral_Q_eq_integral z2] at h2
  have e1 : ∫ z in Q d T, F (f z) * dx φ z v
      = ∫ z in Q d T, F ((Q d T).indicator f z) * fderiv ℝ φ z ((0, v) : ST d) :=
    setIntegral_congr_fun hQ fun z hz => by
      show F (f z) * fderiv ℝ φ z ((0, v) : ST d) = _
      rw [indicator_of_mem hz]
  have e2 : ∫ z in Q d T, inner ℝ (F' (f z) • g z) v * φ z
      = ∫ z in Q d T,
          F' ((Q d T).indicator f z) * (Q d T).indicator (fun z => inner ℝ (g z) v) z * φ z :=
    setIntegral_congr_fun hQ fun z hz => by
      show inner ℝ (F' (f z) • g z) v * φ z = _
      rw [indicator_of_mem hz, indicator_of_mem hz, real_inner_smul_left]
  rw [e1, e2]
  exact h2

end Bridge

end OMA.TG

end M_Bridge

section M_Fubini

/-!
TG-6 (part 2). Integration in time on space-time, and norms of time slices.

* `integral_Iic_mul_dt`, `integral_Ioi_mul_dt`: `∫_{t ≤ 0} f(x) ∂_t φ = ∫ f φ(0, ·)` and
  `∫_{t > 0} f(x) ∂_t φ = -∫ f φ(0, ·)`.
* `setIntegral_Q_const_mul_dt`: `∫_{Q_T} C ∂_t φ = -∫ C φ(0, ·)` for `φ` supported in `t < T`.
* `memLp_two_Q_of_slices`, `integrable_Q_of_slices`, `ae_bound_Q_of_slices`: bounds of the norms
  of the time slices, uniform in time, give bounds on `Q_T`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2003_10731
open scoped ENNReal NNReal ContDiff


section Fubini

variable {d : ℕ}

theorem restrict_Q_eq_prod (T : ℝ) :
    (volume.restrict (Q d T) : Measure (ST d))
      = ((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume : Measure (E d)) :=
  (Measure.restrict_prod_eq_prod_univ _).symm

/-!  Time slices of a test function -/

theorem contDiff_slice {φ : ST d → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E d) :
    ContDiff ℝ 1 (fun s : ℝ => φ (s, x)) :=
  hφ.comp (contDiff_id.prodMk contDiff_const)

theorem hasCompactSupport_slice {φ : ST d → ℝ} (hφc : HasCompactSupport φ) (x : E d) :
    HasCompactSupport (fun s : ℝ => φ (s, x)) :=
  HasCompactSupport.intro (hφc.isCompact.image continuous_fst) fun t ht =>
    image_eq_zero_of_notMem_tsupport fun hmem => ht ⟨(t, x), hmem, rfl⟩

theorem deriv_slice {φ : ST d → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E d) (t : ℝ) :
    deriv (fun s : ℝ => φ (s, x)) t = dt φ (t, x) := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ (t, x)) (t, x) :=
    (hφ.differentiable_one (t, x)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => ((s, x) : ST d)) ((1, 0) : ST d) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (h1.comp_hasDerivAt t h2).deriv

theorem continuous_dt {φ : ST d → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (fun z : ST d => dt φ z) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasCompactSupport_dt {φ : ST d → ℝ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (fun z : ST d => dt φ z) :=
  hφc.fderiv_apply (𝕜 := ℝ) _

/-!  Integration in time -/

theorem integrable_snd_mul_dt {φ : ST d → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {f : E d → ℝ} (hf : AEStronglyMeasurable f volume) {M : ℝ} (hb : ∀ᵐ x, |f x| ≤ M) :
    Integrable (fun z : ST d => f z.2 * dt φ z) volume := by
  have cdt := continuous_dt hφ
  have idt : Integrable (fun z : ST d => dt φ z) volume :=
    cdt.integrable_of_hasCompactSupport (hasCompactSupport_dt hφc)
  have mf : AEStronglyMeasurable (fun z : ST d => f z.2) volume := hf.comp_snd
  have bf : ∀ᵐ z : ST d, |f z.2| ≤ M :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (E d)))).ae hb
  refine Integrable.mono' (idt.norm.const_mul M) (mf.mul cdt.aestronglyMeasurable) ?_
  filter_upwards [bf] with z hz
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

theorem setIntegral_prod_snd_mul_dt {φ : ST d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) {f : E d → ℝ} (hf : AEStronglyMeasurable f volume) {M : ℝ}
    (hb : ∀ᵐ x, |f x| ≤ M) (S : Set ℝ) :
    ∫ z in S ×ˢ (univ : Set (E d)), f z.2 * dt φ z
      = ∫ x, f x * ∫ t in S, deriv (fun s : ℝ => φ (s, x)) t := by
  have hI := integrable_snd_mul_dt hφ hφc hf hb
  have eM : (volume.restrict (S ×ˢ (univ : Set (E d))) : Measure (ST d))
      = ((volume : Measure ℝ).restrict S).prod (volume : Measure (E d)) :=
    (Measure.restrict_prod_eq_prod_univ _).symm
  have hI' : Integrable (fun z : ST d => f z.2 * dt φ z)
      (((volume : Measure ℝ).restrict S).prod (volume : Measure (E d))) := by
    rw [← eM]
    exact hI.restrict
  rw [eM, integral_prod_symm _ hI']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ∫ t in S, f x * dt φ (t, x) = f x * ∫ t in S, deriv (fun s : ℝ => φ (s, x)) t
  rw [integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun t => (deriv_slice hφ x t).symm)

theorem integral_Iic_mul_dt {φ : ST d → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {f : E d → ℝ} (hf : AEStronglyMeasurable f volume) {M : ℝ} (hb : ∀ᵐ x, |f x| ≤ M) :
    ∫ z in Iic (0 : ℝ) ×ˢ (univ : Set (E d)), f z.2 * dt φ z = ∫ x, f x * φ (0, x) := by
  rw [setIntegral_prod_snd_mul_dt hφ hφc hf hb]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show f x * (∫ t in Iic (0 : ℝ), deriv (fun s : ℝ => φ (s, x)) t) = f x * φ (0, x)
  rw [HasCompactSupport.integral_Iic_deriv_eq (contDiff_slice hφ x)
    (hasCompactSupport_slice hφc x) 0]

theorem integral_Ioi_mul_dt {φ : ST d → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {f : E d → ℝ} (hf : AEStronglyMeasurable f volume) {M : ℝ} (hb : ∀ᵐ x, |f x| ≤ M) :
    ∫ z in Ioi (0 : ℝ) ×ˢ (univ : Set (E d)), f z.2 * dt φ z = -∫ x, f x * φ (0, x) := by
  rw [setIntegral_prod_snd_mul_dt hφ hφc hf hb, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show f x * (∫ t in Ioi (0 : ℝ), deriv (fun s : ℝ => φ (s, x)) t) = -(f x * φ (0, x))
  rw [HasCompactSupport.integral_Ioi_deriv_eq (contDiff_slice hφ x)
    (hasCompactSupport_slice hφc x) 0, mul_neg]

theorem setIntegral_Q_const_mul_dt {T : ℝ} {φ : ST d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφT : tsupport φ ⊆ Iio T ×ˢ (univ : Set (E d))) (C : ℝ) :
    ∫ z in Q d T, C * dt φ z = -∫ x, C * φ (0, x) := by
  have h1 := integral_Ioi_mul_dt hφ hφc (f := fun _ : E d => C) aestronglyMeasurable_const
    (M := |C|) (Eventually.of_forall fun _ => le_rfl)
  rw [← h1]
  symm
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero
    (measurableSet_Ioi.prod MeasurableSet.univ) ?_ ?_
  · intro z hz
    exact ⟨(mem_Q.1 hz).1, mem_univ _⟩
  · intro z hz
    have hnot : z ∉ tsupport φ := fun hmem => hz.2 (mem_Q.2 ⟨hz.1.1, (hφT hmem).1⟩)
    have h0 : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hnot
    show C * fderiv ℝ φ z ((1, 0) : ST d) = 0
    rw [h0]
    simp

/-!  Norms of time slices -/

theorem memLp_two_Q_of_slices {T : ℝ} {u : ST d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Q d T))) {M : ℝ≥0}
    (h : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      eLpNorm (fun x : E d => u (t, x)) 2 volume ≤ M) :
    MemLp u 2 (volume.restrict (Q d T)) := by
  refine ⟨hu, ?_⟩
  have hu' := hu
  rw [restrict_Q_eq_prod] at hu' ⊢
  have h1 : ∫⁻ z, ‖u z‖ₑ ^ (2 : ℝ)
      ∂(((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume : Measure (E d)))
      ≤ ((M : ℝ≥0∞) * (1 + ENNReal.ofReal T)) ^ (2 : ℝ) := by
    rw [lintegral_prod _ (hu'.enorm.pow_const (2 : ℝ))]
    calc ∫⁻ t in Ioo (0 : ℝ) T, ∫⁻ x, ‖u (t, x)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ _t in Ioo (0 : ℝ) T, (M : ℝ≥0∞) ^ (2 : ℝ) := lintegral_mono_ae (by
          filter_upwards [h] with t ht
          exact lintegral_sq_le_of_eLpNorm_le ht)
      _ = (M : ℝ≥0∞) ^ (2 : ℝ) * ENNReal.ofReal T := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
      _ ≤ ((M : ℝ≥0∞) * (1 + ENNReal.ofReal T)) ^ (2 : ℝ) := by
          rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow]
          refine mul_le_mul' le_rfl ?_
          rw [sq]
          calc ENNReal.ofReal T = 1 * ENNReal.ofReal T := (one_mul _).symm
            _ ≤ (1 + ENNReal.ofReal T) * (1 + ENNReal.ofReal T) :=
              mul_le_mul' le_self_add le_add_self
  exact (eLpNorm_two_le_of_lintegral_sq_le h1).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩))

theorem integrable_Q_of_slices {T : ℝ} {u : ST d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Q d T))) {M : ℝ≥0}
    (h : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      eLpNorm (fun x : E d => u (t, x)) 1 volume ≤ M) :
    Integrable u (volume.restrict (Q d T)) := by
  refine ⟨hu, ?_⟩
  have hu' := hu
  rw [restrict_Q_eq_prod] at hu' ⊢
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hu'.enorm]
  calc ∫⁻ t in Ioo (0 : ℝ) T, ∫⁻ x, ‖u (t, x)‖ₑ
      ≤ ∫⁻ _t in Ioo (0 : ℝ) T, (M : ℝ≥0∞) := lintegral_mono_ae (by
        filter_upwards [h] with t ht
        rwa [eLpNorm_one_eq_lintegral_enorm] at ht)
    _ = (M : ℝ≥0∞) * ENNReal.ofReal T := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

theorem ae_bound_Q_of_slices {T : ℝ} {u : ST d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Q d T))) {M : ℝ≥0}
    (h : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      eLpNorm (fun x : E d => u (t, x)) ⊤ volume ≤ M) :
    ∀ᵐ z ∂(volume.restrict (Q d T)), |u z| ≤ M := by
  rw [restrict_Q_eq_prod] at hu ⊢
  have hmk := hu.ae_eq_mk
  have hsm := hu.stronglyMeasurable_mk
  have hmeas : MeasurableSet {z : ST d | ‖hu.mk u z‖ₑ ≤ (M : ℝ≥0∞)} :=
    measurableSet_le hsm.measurable.enorm measurable_const
  have h1 : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume : Measure (E d))),
      ‖hu.mk u z‖ₑ ≤ (M : ℝ≥0∞) := by
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    filter_upwards [h, Measure.ae_ae_of_ae_prod hmk] with t ht hte
    have h2 : ∀ᵐ x : E d, ‖u (t, x)‖ₑ ≤ eLpNormEssSup (fun x : E d => u (t, x)) volume :=
      ae_le_eLpNormEssSup
    rw [eLpNorm_exponent_top] at ht
    filter_upwards [h2, hte] with x hx hxe
    have hxe' : u (t, x) = hu.mk u (t, x) := hxe
    rw [← hxe']
    exact hx.trans ht
  filter_upwards [h1, hmk] with z hz hze
  have hze' : u z = hu.mk u z := hze
  have h3 : ‖u z‖₊ ≤ M := by
    rw [hze']
    exact enorm_le_coe.1 hz
  rw [← Real.norm_eq_abs, ← coe_nnnorm]
  exact NNReal.coe_le_coe.2 h3

end Fubini

end OMA.TG

end M_Fubini

section M_Cutoffs

/-!
TG-6 (part 3). Test functions for the a priori estimates.

* `tgTau lam T T'`: a smooth function of time, `≥ 0`, with compact support in `[-2, (T + T')/2]`,
  such that `τ' + λ τ ≤ 0` on `[0, T]` and `τ' + λ τ = -e^{-λ t}` on `[0, T')`.
* `xcut d R`: a smooth cut-off in space, `1` on the ball of radius `R`, `0` outside the ball of
  radius `2 R`, with gradient of size `C / R`.
* `prodTest τ χ`: the product test function `τ(t) χ(x)` and its derivatives.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2003_10731
open scoped ENNReal NNReal ContDiff


section TimeCut

/-- `θ(t) = (T - t) (1 - S((t - T') / δ))`, `δ = (T - T') / 2`. -/
noncomputable def tgTheta (T T' t : ℝ) : ℝ :=
  (T - t) * (1 - Real.smoothTransition ((t - T') / ((T - T') / 2)))

theorem tgTheta_contDiff (T T' : ℝ) : ContDiff ℝ ∞ (tgTheta T T') := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (t - T') / ((T - T') / 2)) :=
    (contDiff_id.sub contDiff_const).div_const _
  exact (contDiff_const.sub contDiff_id).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp h1))

theorem tgTheta_eq_zero {T T' t : ℝ} (h : T' < T) (ht : (T + T') / 2 ≤ t) :
    tgTheta T T' t = 0 := by
  have hδ : 0 < (T - T') / 2 := by linarith
  have h1 : (1 : ℝ) ≤ (t - T') / ((T - T') / 2) := by
    rw [one_le_div hδ]
    linarith
  unfold tgTheta
  rw [Real.smoothTransition.one_of_one_le h1, sub_self, mul_zero]

theorem tgTheta_eq {T T' t : ℝ} (h : T' < T) (ht : t ≤ T') : tgTheta T T' t = T - t := by
  have hδ : 0 < (T - T') / 2 := by linarith
  have h1 : (t - T') / ((T - T') / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  unfold tgTheta
  rw [Real.smoothTransition.zero_of_nonpos h1, sub_zero, mul_one]

theorem tgTheta_nonneg {T T' : ℝ} (h : T' < T) (t : ℝ) : 0 ≤ tgTheta T T' t := by
  by_cases ht : t ≤ T
  · unfold tgTheta
    exact mul_nonneg (by linarith)
      (by linarith [Real.smoothTransition.le_one ((t - T') / ((T - T') / 2))])
  · exact (tgTheta_eq_zero h (by linarith)).ge

theorem tgTheta_le {T T' : ℝ} (h : T' < T) (h0 : 0 ≤ T') {t : ℝ} (ht : 0 ≤ t) :
    tgTheta T T' t ≤ T := by
  by_cases htT : t ≤ T
  · unfold tgTheta
    have a1 := Real.smoothTransition.nonneg ((t - T') / ((T - T') / 2))
    have a2 : (T - t) * (1 - Real.smoothTransition ((t - T') / ((T - T') / 2)))
        ≤ (T - t) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · rw [tgTheta_eq_zero h (by linarith)]
    linarith

theorem hasDerivAt_tgTheta (T T' t : ℝ) :
    HasDerivAt (tgTheta T T')
      (-(1 - Real.smoothTransition ((t - T') / ((T - T') / 2)))
        + (T - t) * -(deriv Real.smoothTransition ((t - T') / ((T - T') / 2))
          * (1 / ((T - T') / 2)))) t := by
  have hs : HasDerivAt (fun t : ℝ => (t - T') / ((T - T') / 2)) (1 / ((T - T') / 2)) t :=
    ((hasDerivAt_id t).sub_const T').div_const _
  have hS : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((t - T') / ((T - T') / 2))) ((t - T') / ((T - T') / 2)) :=
    ((contDiff_one_of_top Real.smoothTransition.contDiff).differentiable_one _).hasDerivAt
  have hc0 := HasDerivAt.comp t hS hs
  have hc : HasDerivAt (fun t : ℝ => Real.smoothTransition ((t - T') / ((T - T') / 2)))
      (deriv Real.smoothTransition ((t - T') / ((T - T') / 2)) * (1 / ((T - T') / 2))) t :=
    hc0
  have h1 : HasDerivAt (fun t : ℝ => T - t) (-1) t := (hasDerivAt_id t).const_sub T
  have h2 : HasDerivAt (fun t : ℝ => 1 - Real.smoothTransition ((t - T') / ((T - T') / 2)))
      (-(deriv Real.smoothTransition ((t - T') / ((T - T') / 2)) * (1 / ((T - T') / 2)))) t :=
    hc.const_sub 1
  have h3 : HasDerivAt (tgTheta T T')
      (-1 * (1 - Real.smoothTransition ((t - T') / ((T - T') / 2)))
        + (T - t) * -(deriv Real.smoothTransition ((t - T') / ((T - T') / 2))
          * (1 / ((T - T') / 2)))) t := h1.mul h2
  rw [neg_one_mul] at h3
  exact h3

theorem deriv_tgTheta_nonpos {T T' t : ℝ} (h : T' < T) (ht : t ≤ T) :
    deriv (tgTheta T T') t ≤ 0 := by
  rw [(hasDerivAt_tgTheta T T' t).deriv]
  have hδ : 0 < (T - T') / 2 := by linarith
  have a1 : Real.smoothTransition ((t - T') / ((T - T') / 2)) ≤ 1 :=
    Real.smoothTransition.le_one _
  have a2 : 0 ≤ deriv Real.smoothTransition ((t - T') / ((T - T') / 2)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have a3 : 0 ≤ (T - t) * (deriv Real.smoothTransition ((t - T') / ((T - T') / 2))
      * (1 / ((T - T') / 2))) :=
    mul_nonneg (by linarith) (mul_nonneg a2 (one_div_pos.mpr hδ).le)
  rw [mul_neg]
  linarith

theorem deriv_tgTheta_eq {T T' t : ℝ} (h : T' < T) (ht : t < T') :
    deriv (tgTheta T T') t = -1 := by
  have he : tgTheta T T' =ᶠ[𝓝 t] fun s => T - s := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact tgTheta_eq h (le_of_lt hs)
  rw [he.deriv_eq]
  exact ((hasDerivAt_id t).const_sub T).deriv

/-- The time factor of the test functions. -/
noncomputable def tgTau (lam T T' t : ℝ) : ℝ :=
  Real.smoothTransition (t + 2) * (Real.exp (-(lam * t)) * tgTheta T T' t)

theorem tgTau_contDiff (lam T T' : ℝ) : ContDiff ℝ ∞ (tgTau lam T T') := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => t + 2) := contDiff_id.add contDiff_const
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-(lam * t))) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg
  exact (Real.smoothTransition.contDiff.comp h1).mul (h2.mul (tgTheta_contDiff T T'))

theorem tgTau_nonneg {T T' : ℝ} (h : T' < T) (lam t : ℝ) : 0 ≤ tgTau lam T T' t :=
  mul_nonneg (Real.smoothTransition.nonneg _)
    (mul_nonneg (Real.exp_pos _).le (tgTheta_nonneg h t))

theorem tgTau_eq_zero_of_le {lam T T' t : ℝ} (ht : t ≤ -2) : tgTau lam T T' t = 0 := by
  unfold tgTau
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem tgTau_eq_zero_of_ge {lam T T' t : ℝ} (h : T' < T) (ht : (T + T') / 2 ≤ t) :
    tgTau lam T T' t = 0 := by
  unfold tgTau
  rw [tgTheta_eq_zero h ht, mul_zero, mul_zero]

theorem tgTau_eq {lam T T' t : ℝ} (ht : -1 ≤ t) :
    tgTau lam T T' t = Real.exp (-(lam * t)) * tgTheta T T' t := by
  unfold tgTau
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem deriv_tgTau {lam T T' t : ℝ} (ht : -1 < t) :
    deriv (tgTau lam T T') t
      = -lam * Real.exp (-(lam * t)) * tgTheta T T' t
        + Real.exp (-(lam * t)) * deriv (tgTheta T T') t := by
  have he : tgTau lam T T' =ᶠ[𝓝 t] fun s => Real.exp (-(lam * s)) * tgTheta T T' s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact tgTau_eq (le_of_lt hs)
  rw [he.deriv_eq]
  have h0 : HasDerivAt (fun s : ℝ => -(lam * s)) (-(lam * 1)) t :=
    ((hasDerivAt_id t).const_mul lam).neg
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(lam * s)))
      (Real.exp (-(lam * t)) * -(lam * 1)) t := h0.exp
  have h2 : HasDerivAt (tgTheta T T') (deriv (tgTheta T T') t) t :=
    ((contDiff_one_of_top (tgTheta_contDiff T T')).differentiable_one t).hasDerivAt
  have h3 : deriv (fun s => Real.exp (-(lam * s)) * tgTheta T T' s) t
      = Real.exp (-(lam * t)) * -(lam * 1) * tgTheta T T' t
        + Real.exp (-(lam * t)) * deriv (tgTheta T T') t := (h1.mul h2).deriv
  rw [h3]
  ring

theorem deriv_tgTau_add {lam T T' t : ℝ} (ht : -1 < t) :
    deriv (tgTau lam T T') t + lam * tgTau lam T T' t
      = Real.exp (-(lam * t)) * deriv (tgTheta T T') t := by
  rw [deriv_tgTau ht, tgTau_eq ht.le]
  ring

theorem deriv_tgTau_add_nonpos {lam T T' t : ℝ} (h : T' < T) (h0 : 0 ≤ t) (ht : t ≤ T) :
    deriv (tgTau lam T T') t + lam * tgTau lam T T' t ≤ 0 := by
  rw [deriv_tgTau_add (by linarith)]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (deriv_tgTheta_nonpos h ht)

theorem deriv_tgTau_add_eq {lam T T' t : ℝ} (h : T' < T) (h0 : 0 ≤ t) (ht : t < T') :
    deriv (tgTau lam T T') t + lam * tgTau lam T T' t = -Real.exp (-(lam * t)) := by
  rw [deriv_tgTau_add (by linarith), deriv_tgTheta_eq h ht, mul_neg_one]

theorem tgTau_zero {lam T T' : ℝ} (h : T' < T) (h0 : 0 ≤ T') : tgTau lam T T' 0 = T := by
  rw [tgTau_eq (by norm_num), tgTheta_eq h h0, mul_zero, neg_zero, Real.exp_zero, one_mul,
    sub_zero]

theorem tgTau_le {lam T T' t : ℝ} (h : T' < T) (h0 : 0 ≤ T') (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    tgTau lam T T' t ≤ T := by
  rw [tgTau_eq (by linarith)]
  have e1 : Real.exp (-(lam * t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam ht))
  have e2 := tgTheta_nonneg h t
  have e3 := tgTheta_le h h0 ht
  have e4 : Real.exp (-(lam * t)) * tgTheta T T' t ≤ 1 * tgTheta T T' t :=
    mul_le_mul_of_nonneg_right e1 e2
  linarith

theorem tgTau_ge {lam T T' t : ℝ} (h : T' < T) (h0 : 0 ≤ t) (ht : t ≤ T') :
    Real.exp (-(lam * t)) * (T - T') ≤ tgTau lam T T' t := by
  rw [tgTau_eq (by linarith), tgTheta_eq h ht]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

end TimeCut

section SpaceCut

variable {d : ℕ}

/-- A fixed bump function on `ℝ^d`: `1` on the unit ball, `0` outside the ball of radius 2. -/
noncomputable def xbump (d : ℕ) : ContDiffBump (0 : E d) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cut-off `χ_R(x) = χ(x / R)`. -/
noncomputable def xcut (d : ℕ) (R : ℝ) (x : E d) : ℝ := xbump d (R⁻¹ • x)

theorem xcut_contDiff (R : ℝ) : ContDiff ℝ ∞ (xcut d R) :=
  (xbump d).contDiff.comp (contDiff_const_smul R⁻¹)

theorem xcut_nonneg (R : ℝ) (x : E d) : 0 ≤ xcut d R x := (xbump d).nonneg

theorem xcut_le_one (R : ℝ) (x : E d) : xcut d R x ≤ 1 := (xbump d).le_one

theorem xcut_eq_one {R : ℝ} (hR : 0 < R) {x : E d} (hx : ‖x‖ ≤ R) : xcut d R x = 1 := by
  refine (xbump d).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
  show R⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ hR, mul_one]
  exact hx

theorem xcut_eq_zero {R : ℝ} (hR : 0 < R) {x : E d} (hx : 2 * R ≤ ‖x‖) : xcut d R x = 0 := by
  refine (xbump d).zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
  show 2 ≤ R⁻¹ * ‖x‖
  rw [le_inv_mul_iff₀ hR]
  linarith

theorem fderiv_xcut (R : ℝ) (x v : E d) :
    fderiv ℝ (xcut d R) x v = R⁻¹ * fderiv ℝ (xbump d) (R⁻¹ • x) v := by
  have h1 : HasFDerivAt (fun y : E d => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ (E d)) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 : HasFDerivAt (xbump d) (fderiv ℝ (xbump d) (R⁻¹ • x)) (R⁻¹ • x) :=
    ((contDiff_one_of_top ((xbump d).contDiff (n := ⊤))).differentiable_one _).hasFDerivAt
  have h3 : fderiv ℝ (xcut d R) x
      = (fderiv ℝ (xbump d) (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ (E d)) :=
    (h2.comp x h1).fderiv
  rw [h3]
  simp

theorem exists_fderiv_xbump_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E d, ‖fderiv ℝ (xbump d) y‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((xbump d).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((contDiff_one_of_top ((xbump d).contDiff (n := ⊤))).continuous_fderiv one_ne_zero)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

theorem abs_fderiv_xcut_le {C R : ℝ} (hR : 0 < R)
    (hC : ∀ y : E d, ‖fderiv ℝ (xbump d) y‖ ≤ C) (x v : E d) :
    |fderiv ℝ (xcut d R) x v| ≤ C / R * ‖v‖ := by
  rw [fderiv_xcut, abs_mul, abs_inv, abs_of_pos hR, div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hR).le
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

theorem tendsto_xcut (x : E d) :
    Tendsto (fun k : ℕ => xcut d ((k : ℝ) + 1) x) atTop (𝓝 1) := by
  refine tendsto_atTop_of_eventually_const (i₀ := ⌈‖x‖⌉₊) fun k hk => ?_
  have h1 : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ((⌈‖x‖⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  exact xcut_eq_one (by positivity) (by linarith)

/-!  Product test functions -/

/-- The test function `τ(t) χ(x)`. -/
noncomputable def prodTest (τ : ℝ → ℝ) (χ : E d → ℝ) (z : ST d) : ℝ := τ z.1 * χ z.2

theorem prodTest_contDiff {τ : ℝ → ℝ} {χ : E d → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (prodTest τ χ) :=
  (hτ.comp contDiff_fst).mul (hχ.comp contDiff_snd)

theorem prodTest_hasCompactSupport {τ : ℝ → ℝ} {χ : E d → ℝ} {a b r : ℝ}
    (hτ : ∀ t, t ∉ Icc a b → τ t = 0) (hχ : ∀ x : E d, r < ‖x‖ → χ x = 0) :
    HasCompactSupport (prodTest τ χ) := by
  refine HasCompactSupport.intro (K := Icc a b ×ˢ closedBall (0 : E d) r)
    (isCompact_Icc.prod (isCompact_closedBall 0 r)) fun z hz => ?_
  by_cases h1 : z.1 ∈ Icc a b
  · have h2 : r < ‖z.2‖ := by
      by_contra hle
      exact hz ⟨h1, mem_closedBall_zero_iff.2 (not_lt.mp hle)⟩
    show τ z.1 * χ z.2 = 0
    rw [hχ _ h2, mul_zero]
  · show τ z.1 * χ z.2 = 0
    rw [hτ _ h1, zero_mul]

theorem prodTest_tsupport_subset {τ : ℝ → ℝ} {χ : E d → ℝ} {b T : ℝ} (hb : b < T)
    (hτ : ∀ t, b < t → τ t = 0) :
    tsupport (prodTest τ χ) ⊆ Iio T ×ˢ (univ : Set (E d)) := by
  have hcl : IsClosed (Prod.fst ⁻¹' Iic b : Set (ST d)) := isClosed_Iic.preimage continuous_fst
  have hsub : Function.support (prodTest τ χ) ⊆ Prod.fst ⁻¹' Iic b := fun z hz => by
    by_contra hnot
    have hlt : b < z.1 := not_le.mp hnot
    refine hz ?_
    show τ z.1 * χ z.2 = 0
    rw [hτ _ hlt, zero_mul]
  intro z hz
  have h2 : z.1 ∈ Iic b := closure_minimal hsub hcl hz
  exact ⟨lt_of_le_of_lt h2 hb, mem_univ _⟩

theorem hasFDerivAt_prodTest {τ : ℝ → ℝ} {χ : E d → ℝ} (hτ : ContDiff ℝ 1 τ)
    (hχ : ContDiff ℝ 1 χ) (z : ST d) :
    HasFDerivAt (prodTest τ χ)
      (τ z.1 • (fderiv ℝ χ z.2).comp (ContinuousLinearMap.snd ℝ ℝ (E d))
        + χ z.2 • (deriv τ z.1 • ContinuousLinearMap.fst ℝ ℝ (E d))) z := by
  have h1 : HasFDerivAt (fun y : ST d => τ y.1)
      (deriv τ z.1 • ContinuousLinearMap.fst ℝ ℝ (E d)) z :=
    ((hτ.differentiable_one z.1).hasDerivAt).comp_hasFDerivAt z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ST d => χ y.2)
      ((fderiv ℝ χ z.2).comp (ContinuousLinearMap.snd ℝ ℝ (E d))) z :=
    ((hχ.differentiable_one z.2).hasFDerivAt).comp z hasFDerivAt_snd
  exact h1.mul h2

theorem dt_prodTest {τ : ℝ → ℝ} {χ : E d → ℝ} (hτ : ContDiff ℝ 1 τ) (hχ : ContDiff ℝ 1 χ)
    (z : ST d) : dt (prodTest τ χ) z = deriv τ z.1 * χ z.2 := by
  show fderiv ℝ (prodTest τ χ) z ((1, 0) : ST d) = _
  rw [(hasFDerivAt_prodTest hτ hχ z).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', map_zero, smul_eq_mul]
  ring

theorem dx_prodTest {τ : ℝ → ℝ} {χ : E d → ℝ} (hτ : ContDiff ℝ 1 τ) (hχ : ContDiff ℝ 1 χ)
    (z : ST d) (v : E d) : dx (prodTest τ χ) z v = τ z.1 * fderiv ℝ χ z.2 v := by
  show fderiv ℝ (prodTest τ χ) z ((0, v) : ST d) = _
  rw [(hasFDerivAt_prodTest hτ hχ z).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', smul_eq_mul]
  ring

end SpaceCut

end OMA.TG

end M_Cutoffs

section M_Entropy

/-!
TG-7 (part 1). The entropy inequality for weak solutions of `∂_t u + div Φ = r` on `Q_T` with
initial datum `u₀`.

`entropy_ineq`: let `w ∈ L²(Q_T)` have a weak spatial gradient `gw ∈ L²(Q_T)`, and let `B` be a
continuous function with `B(u) - B(y) ≤ w (u - y)` for all `y` (so `B` is convex and `w = B'(u)`).
Then for every test function `ζ ≥ 0` with support in `t < T`,
`∫_Q (ζ ⟨gw, Φ⟩ + w ∇ζ·Φ - r ζ w) ≤ ∫_Q B(u) ∂_t ζ + ∫ B(u₀) ζ(0, ·)`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2003_10731
open scoped ENNReal NNReal ContDiff


section Entropy

variable {d : ℕ}

theorem fderiv_apply_pair (φ : ST d → ℝ) (z : ST d) (a : ℝ) (y : E d) :
    fderiv ℝ φ z ((a, y) : ST d) = a * dt φ z + dx φ z y := by
  have e : ((a, y) : ST d) = a • ((1 : ℝ), (0 : E d)) + ((0 : ℝ), y) :=
    Prod.ext (by simp) (by simp)
  rw [e, map_add, map_smul]
  rfl

theorem dx_zero (φ : ST d → ℝ) (z : ST d) : dx φ z 0 = 0 := by
  show fderiv ℝ φ z ((0, 0) : ST d) = 0
  rw [Prod.mk_zero_zero, map_zero]

theorem norm_zero_pair (y : E d) : ‖(((0 : ℝ), y) : ST d)‖ = ‖y‖ := by
  rw [Prod.norm_def]
  show max ‖(0 : ℝ)‖ ‖y‖ = ‖y‖
  rw [norm_zero]
  exact max_eq_right (norm_nonneg y)

theorem abs_dx_le (φ : ST d → ℝ) (z : ST d) (y : E d) : |dx φ z y| ≤ ‖fderiv ℝ φ z‖ * ‖y‖ := by
  have h := (fderiv ℝ φ z).le_opNorm (((0 : ℝ), y) : ST d)
  rw [Real.norm_eq_abs, norm_zero_pair] at h
  exact h

theorem aestronglyMeasurable_dx_apply {μ : Measure (ST d)} {φ : ST d → ℝ}
    (hφ : ContDiff ℝ 1 φ) {Φ : ST d → E d} (hΦ : AEStronglyMeasurable Φ μ) :
    AEStronglyMeasurable (fun z => dx φ z (Φ z)) μ :=
  aestronglyMeasurable_clm_apply (hφ.continuous_fderiv one_ne_zero).aestronglyMeasurable
    ((ContinuousLinearMap.inr ℝ ℝ (E d)).continuous.comp_aestronglyMeasurable hΦ)

theorem integrable_dx_apply {T : ℝ} {φ : ST d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) {Φ : ST d → E d} (hΦ : MemLp Φ 2 (volume.restrict (Q d T))) :
    Integrable (fun z => dx φ z (Φ z)) (volume.restrict (Q d T)) :=
  integrable_of_bilin_bound (C := 1) (aestronglyMeasurable_dx_apply hφ hΦ.1)
    (((hφ.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hφc.fderiv ℝ)).restrict _)
    hΦ (Eventually.of_forall fun z => by
      rw [one_mul]
      exact abs_dx_le φ z (Φ z))

theorem integrable_mul_cont {T : ℝ} {a ψ : ST d → ℝ}
    (ha : MemLp a 2 (volume.restrict (Q d T))) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) :
    Integrable (fun z => a z * ψ z) (volume.restrict (Q d T)) :=
  integrable_of_bilin_bound (C := 1) (ha.1.mul hψ.aestronglyMeasurable) ha
    ((hψ.memLp_of_hasCompactSupport hψc).restrict _)
    (Eventually.of_forall fun z =>
      le_of_eq (by rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))

/-- **Entropy inequality.** -/
theorem entropy_ineq {T : ℝ} {u w r : ST d → ℝ} {Φ gw : ST d → E d} {u₀ : E d → ℝ}
    {B : ℝ → ℝ} {M : ℝ}
    (hu : MemLp u 2 (volume.restrict (Q d T))) (hΦ : MemLp Φ 2 (volume.restrict (Q d T)))
    (hr : MemLp r 2 (volume.restrict (Q d T))) (hw : MemLp w 2 (volume.restrict (Q d T)))
    (hgw : MemLp gw 2 (volume.restrict (Q d T))) (hwg : IsSpaceGrad T w gw)
    (hu₀ : AEStronglyMeasurable u₀ volume) (hu₀b : ∀ᵐ x, |u₀ x| ≤ M)
    (hub : ∀ᵐ z ∂(volume.restrict (Q d T)), |u z| ≤ M) (hB : Continuous B)
    (hconv : ∀ᵐ z ∂(volume.restrict (Q d T)), ∀ y : ℝ, B (u z) - B y ≤ w z * (u z - y))
    (heq : ∀ φ : ST d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Iio T ×ˢ (univ : Set (E d)) →
      ∫ z in Q d T, (-(u z * dt φ z) + dx φ z (Φ z) - r z * φ z) = ∫ x, u₀ x * φ (0, x))
    {ζ : ST d → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζT : tsupport ζ ⊆ Iio T ×ˢ (univ : Set (E d))) (hζ0 : ∀ z, 0 ≤ ζ z) :
    ∫ z in Q d T, (ζ z * inner ℝ (gw z) (Φ z) + w z * dx ζ z (Φ z) - r z * (ζ z * w z))
      ≤ (∫ z in Q d T, B (u z) * dt ζ z) + ∫ x, B (u₀ x) * ζ (0, x) := by
  have hQ := measurableSet_Q (d := d) T
  have hN : MeasurableSet (Iic (0 : ℝ) ×ˢ (univ : Set (E d))) :=
    measurableSet_Iic.prod MeasurableSet.univ
  have hU : IsOpen (Iio T ×ˢ (univ : Set (E d))) := isOpen_Iio.prod isOpen_univ
  have hζ1 := contDiff_one_of_top hζ
  have hNQ : ∀ z : ST d, z ∈ Iic (0 : ℝ) ×ˢ (univ : Set (E d)) → z ∉ Q d T := fun z hz hq =>
    absurd (mem_Q.1 hq).1 (not_lt.mpr hz.1)
  -- the extended density
  obtain ⟨ũ, hũdef⟩ : ∃ ũ : ST d → ℝ, ũ = fun z =>
      (Iic (0 : ℝ) ×ˢ (univ : Set (E d))).indicator (fun z => u₀ z.2) z
        + (Q d T).indicator u z := ⟨_, rfl⟩
  have hũN : ∀ z : ST d, z.1 ≤ 0 → ũ z = u₀ z.2 := fun z hz => by
    have h1 : z ∈ Iic (0 : ℝ) ×ˢ (univ : Set (E d)) := ⟨hz, mem_univ _⟩
    rw [hũdef]
    show (Iic (0 : ℝ) ×ˢ (univ : Set (E d))).indicator (fun z => u₀ z.2) z
      + (Q d T).indicator u z = _
    rw [indicator_of_mem h1, indicator_of_notMem (hNQ z h1), add_zero]
  have hũQ : ∀ z : ST d, z ∈ Q d T → ũ z = u z := fun z hz => by
    have h1 : z ∉ Iic (0 : ℝ) ×ˢ (univ : Set (E d)) := fun h => hNQ z h hz
    rw [hũdef]
    show (Iic (0 : ℝ) ×ˢ (univ : Set (E d))).indicator (fun z => u₀ z.2) z
      + (Q d T).indicator u z = _
    rw [indicator_of_notMem h1, indicator_of_mem hz, zero_add]
  have hũO : ∀ z : ST d, z ∉ Iic (0 : ℝ) ×ˢ (univ : Set (E d)) → z ∉ Q d T → ũ z = 0 :=
    fun z h1 h2 => by
      rw [hũdef]
      show (Iic (0 : ℝ) ×ˢ (univ : Set (E d))).indicator (fun z => u₀ z.2) z
        + (Q d T).indicator u z = _
      rw [indicator_of_notMem h1, indicator_of_notMem h2, add_zero]
  have mu0 : AEStronglyMeasurable (fun z : ST d => u₀ z.2) volume := hu₀.comp_snd
  have bu0 : ∀ᵐ z : ST d, |u₀ z.2| ≤ M :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (E d)))).ae hu₀b
  have mũ : AEStronglyMeasurable ũ volume := by
    rw [hũdef]
    exact (mu0.indicator hN).add ((memLp_indicator_iff_restrict hQ).2 hu).1
  have bũ : ∀ᵐ z : ST d, |ũ z| ≤ M := by
    filter_upwards [bu0, (ae_restrict_iff' hQ).mp hub] with z h1 h2
    by_cases hz1 : z ∈ Iic (0 : ℝ) ×ˢ (univ : Set (E d))
    · rw [hũN z hz1.1]
      exact h1
    · by_cases hz2 : z ∈ Q d T
      · rw [hũQ z hz2]
        exact h2 hz2
      · rw [hũO z hz1 hz2, abs_zero]
        exact (abs_nonneg _).trans h1
  -- the vector field, the gradient and the entropy
  obtain ⟨A, hAdef⟩ : ∃ A : ST d → ST d,
      A = fun z => ((-ũ z, (Q d T).indicator Φ z) : ST d) := ⟨_, rfl⟩
  have hAℓ : ∀ z, (ContinuousLinearMap.fst ℝ ℝ (E d)) (A z) = -ũ z := fun z => by
    rw [hAdef]
    rfl
  have hAs : ∀ z, A z - (ContinuousLinearMap.fst ℝ ℝ (E d)) (A z) • (((1 : ℝ), (0 : E d)) : ST d)
      = (((0 : ℝ), (Q d T).indicator Φ z) : ST d) := fun z => by
    rw [hAdef]
    exact Prod.ext (by simp) (by simp)
  obtain ⟨Gw, hGwdef⟩ : ∃ Gw : ST d → ST d →L[ℝ] ℝ, Gw = fun z =>
      (innerSL ℝ ((Q d T).indicator gw z)).comp (ContinuousLinearMap.snd ℝ ℝ (E d)) :=
    ⟨_, rfl⟩
  have hGwv : ∀ (z v : ST d), Gw z v = inner ℝ ((Q d T).indicator gw z) v.2 := fun z v => by
    rw [hGwdef]
    rfl
  obtain ⟨b, hbdef⟩ : ∃ b : ST d → ℝ, b = fun z => B (ũ z) := ⟨_, rfl⟩
  -- hypotheses of the engine
  have hw2 : MemLp ((Q d T).indicator w) 2 volume := (memLp_indicator_iff_restrict hQ).2 hw
  have hgw2 : MemLp ((Q d T).indicator gw) 2 volume := (memLp_indicator_iff_restrict hQ).2 hgw
  have hcontL : Continuous (fun g : E d =>
      (innerSL ℝ g).comp (ContinuousLinearMap.snd ℝ ℝ (E d))) :=
    ((ContinuousLinearMap.compL ℝ (ST d) (E d) ℝ).flip
      (ContinuousLinearMap.snd ℝ ℝ (E d))).continuous.comp (innerSL ℝ).continuous
  have hGw : MemLp Gw 2 volume := by
    refine MemLp.of_le hgw2 ?_ (Eventually.of_forall fun z => ?_)
    · rw [hGwdef]
      exact hcontL.comp_aestronglyMeasurable hgw2.1
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      rw [hGwv, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _))
  have hwd : ∀ v : ST d, (ContinuousLinearMap.fst ℝ ℝ (E d)) v = 0 →
      IsWeakDerivOn volume (Iio T ×ˢ (univ : Set (E d))) v ((Q d T).indicator w)
        (fun z => Gw z v) := by
    rintro ⟨a, y⟩ hv
    have ha : a = 0 := hv
    subst ha
    have h1 := (IsSpaceGrad.isWeakDerivOn_indicator hw hgw hwg y).mono
      (subset_univ (Iio T ×ˢ (univ : Set (E d))))
    refine h1.congr_ae (ae_eq_refl _) (Eventually.of_forall fun z => ?_)
    show (Q d T).indicator (fun z => inner ℝ (gw z) y) z = Gw z ((0, y) : ST d)
    rw [hGwv]
    by_cases h2 : z ∈ Q d T
    · rw [indicator_of_mem h2, indicator_of_mem h2]
    · rw [indicator_of_notMem h2, indicator_of_notMem h2, inner_zero_left]
  have hAmem : ∀ S : Set (ST d), IsCompact S → S ⊆ Iio T ×ˢ (univ : Set (E d)) →
      MemLp A 2 (volume.restrict S) := fun S hS _ => by
    have hfin : IsFiniteMeasure (volume.restrict S) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact hS.measure_lt_top⟩
    have m1 : MemLp (fun z => -ũ z) 2 (volume.restrict S) :=
      (MemLp.of_bound mũ.restrict M (ae_restrict_of_ae (bũ.mono fun z hz => by
        rw [Real.norm_eq_abs]
        exact hz))).neg
    have m2 : MemLp ((Q d T).indicator Φ) 2 (volume.restrict S) :=
      ((memLp_indicator_iff_restrict hQ).2 hΦ).restrict S
    have h1 := (ContinuousLinearMap.inl ℝ ℝ (E d)).comp_memLp' m1
    have h2 := (ContinuousLinearMap.inr ℝ ℝ (E d)).comp_memLp' m2
    have e : A = ⇑(ContinuousLinearMap.inl ℝ ℝ (E d)) ∘ (fun z => -ũ z)
        + ⇑(ContinuousLinearMap.inr ℝ ℝ (E d)) ∘ (Q d T).indicator Φ := by
      rw [hAdef]
      funext z
      simp
    rw [e]
    exact h1.add h2
  have hrmem : ∀ S : Set (ST d), IsCompact S → S ⊆ Iio T ×ˢ (univ : Set (E d)) →
      MemLp ((Q d T).indicator r) 2 (volume.restrict S) := fun S _ _ =>
    ((memLp_indicator_iff_restrict hQ).2 hr).restrict S
  have heq' : ∀ φ : ST d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Iio T ×ˢ (univ : Set (E d)) →
      ∫ z, (fderiv ℝ φ z (A z) - (Q d T).indicator r z * φ z) = 0 := by
    intro φ hφ hφc hφU
    have hφ1 := contDiff_one_of_top hφ
    have pe : ∀ z, fderiv ℝ φ z (A z) - (Q d T).indicator r z * φ z
        = (Q d T).indicator (fun z => -(u z * dt φ z) + dx φ z (Φ z) - r z * φ z) z
          - (Iic (0 : ℝ) ×ˢ (univ : Set (E d))).indicator (fun z => u₀ z.2 * dt φ z) z :=
      fun z => by
        have hAz : A z = ((-ũ z, (Q d T).indicator Φ z) : ST d) := by rw [hAdef]
        rw [hAz, fderiv_apply_pair]
        by_cases h1 : z ∈ Iic (0 : ℝ) ×ˢ (univ : Set (E d))
        · rw [hũN z h1.1, indicator_of_mem h1, indicator_of_notMem (hNQ z h1),
            indicator_of_notMem (hNQ z h1), indicator_of_notMem (hNQ z h1), dx_zero]
          ring
        · by_cases h2 : z ∈ Q d T
          · rw [hũQ z h2, indicator_of_notMem h1, indicator_of_mem h2, indicator_of_mem h2,
              indicator_of_mem h2]
            ring
          · rw [hũO z h1 h2, indicator_of_notMem h1, indicator_of_notMem h2,
              indicator_of_notMem h2, indicator_of_notMem h2, dx_zero]
            ring
    have i1 : Integrable ((Iic (0 : ℝ) ×ˢ (univ : Set (E d))).indicator
        (fun z : ST d => u₀ z.2 * dt φ z)) volume :=
      (integrable_snd_mul_dt hφ1 hφc hu₀ hu₀b).indicator hN
    have i2' : Integrable (fun z => -(u z * dt φ z) + dx φ z (Φ z) - r z * φ z)
        (volume.restrict (Q d T)) :=
      (((integrable_mul_cont hu (continuous_dt hφ1) (hasCompactSupport_dt hφc)).neg).add
        (integrable_dx_apply hφ1 hφc hΦ)).sub (integrable_mul_cont hr hφ.continuous hφc)
    have i2 : Integrable ((Q d T).indicator
        (fun z => -(u z * dt φ z) + dx φ z (Φ z) - r z * φ z)) volume :=
      (integrable_indicator_iff hQ).2 i2'
    rw [integral_congr_ae (Eventually.of_forall pe), integral_sub i2 i1, integral_indicator hQ,
      integral_indicator hN, integral_Iic_mul_dt hφ1 hφc hu₀ hu₀b, heq φ hφ hφc hφU, sub_self]
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hB.continuousOn (s := Icc (-M) M))
  have bb : ∀ᵐ z : ST d, ‖b z‖ ≤ C := by
    filter_upwards [bũ] with z hz
    rw [hbdef]
    exact hC _ (abs_le.mp hz)
  have mb : AEStronglyMeasurable b volume := by
    rw [hbdef]
    exact hB.comp_aestronglyMeasurable mũ
  have hbloc : LocallyIntegrable b volume := (memLp_top_of_bound mb C bb).locallyIntegrable le_top
  have hcv : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ᵐ z : ST d, z ∈ tsupport ζ →
      b z - b (z - h • (((1 : ℝ), (0 : E d)) : ST d)) ≤ (Q d T).indicator w z *
        ((ContinuousLinearMap.fst ℝ ℝ (E d)) (A (z - h • (((1 : ℝ), (0 : E d)) : ST d)))
          - (ContinuousLinearMap.fst ℝ ℝ (E d)) (A z)) := by
    refine ⟨1, one_pos, fun h hh _ => ?_⟩
    filter_upwards [(ae_restrict_iff' hQ).mp hconv] with z hz hzs
    have e : ∀ a c : ℝ, -a - -c = c - a := fun a c => by ring
    rw [hAℓ, hAℓ, e, hbdef]
    show B (ũ z) - B (ũ (z - h • (((1 : ℝ), (0 : E d)) : ST d))) ≤ _
    by_cases h2 : z ∈ Q d T
    · rw [indicator_of_mem h2, hũQ z h2]
      exact hz h2 _
    · have hz1 : z.1 ≤ 0 := by
        by_contra hpos
        exact h2 (mem_Q.2 ⟨not_le.mp hpos, (hζT hzs).1⟩)
      have hz2 : (z - h • (((1 : ℝ), (0 : E d)) : ST d)).1 ≤ 0 := by
        show z.1 - h * 1 ≤ 0
        linarith
      have hz3 : (z - h • (((1 : ℝ), (0 : E d)) : ST d)).2 = z.2 := by
        show z.2 - h • (0 : E d) = z.2
        rw [smul_zero, sub_zero]
      rw [indicator_of_notMem h2, zero_mul, hũN z hz1, hũN _ hz2, hz3, sub_self]
  have key := weak_chain_rule_le (μ := (volume : Measure (ST d)))
    (((1 : ℝ), (0 : E d)) : ST d) (ContinuousLinearMap.fst ℝ ℝ (E d)) rfl hU hζ hζc hζT hζ0
    hw2 hGw hwd hAmem hrmem heq' hbloc hcv
  -- rewriting the two sides
  have pl : ∀ z, ζ z * Gw z (A z
        - (ContinuousLinearMap.fst ℝ ℝ (E d)) (A z) • (((1 : ℝ), (0 : E d)) : ST d))
      + (Q d T).indicator w z * fderiv ℝ ζ z (A z
        - (ContinuousLinearMap.fst ℝ ℝ (E d)) (A z) • (((1 : ℝ), (0 : E d)) : ST d))
      - (Q d T).indicator r z * (ζ z * (Q d T).indicator w z)
      = (Q d T).indicator (fun z => ζ z * inner ℝ (gw z) (Φ z) + w z * dx ζ z (Φ z)
          - r z * (ζ z * w z)) z := fun z => by
    rw [hAs z, hGwv]
    by_cases h2 : z ∈ Q d T
    · rw [indicator_of_mem h2, indicator_of_mem h2, indicator_of_mem h2, indicator_of_mem h2,
        indicator_of_mem h2]
      rfl
    · rw [indicator_of_notMem h2, indicator_of_notMem h2, indicator_of_notMem h2,
        indicator_of_notMem h2, indicator_of_notMem h2]
      simp
  have pr : ∀ z, b z * fderiv ℝ ζ z (((1 : ℝ), (0 : E d)) : ST d)
      = (Iic (0 : ℝ) ×ˢ (univ : Set (E d))).indicator (fun z => B (u₀ z.2) * dt ζ z) z
        + (Q d T).indicator (fun z => B (u z) * dt ζ z) z := fun z => by
    rw [hbdef]
    show B (ũ z) * dt ζ z = _
    by_cases h1 : z ∈ Iic (0 : ℝ) ×ˢ (univ : Set (E d))
    · rw [indicator_of_mem h1, indicator_of_notMem (hNQ z h1), hũN z h1.1, add_zero]
    · by_cases h2 : z ∈ Q d T
      · rw [indicator_of_notMem h1, indicator_of_mem h2, hũQ z h2, zero_add]
      · have hnot : z ∉ tsupport ζ := fun hmem =>
          h2 (mem_Q.2 ⟨not_le.mp fun hle => h1 ⟨hle, mem_univ _⟩, (hζT hmem).1⟩)
        have h0 : dt ζ z = 0 := by
          show fderiv ℝ ζ z (((1 : ℝ), (0 : E d)) : ST d) = 0
          rw [fderiv_of_notMem_tsupport ℝ hnot]
          rfl
        rw [indicator_of_notMem h1, indicator_of_notMem h2, h0, mul_zero, add_zero]
  have bB0 : ∀ᵐ x, |B (u₀ x)| ≤ C := by
    filter_upwards [hu₀b] with x hx
    rw [← Real.norm_eq_abs]
    exact hC _ (abs_le.mp hx)
  have mB0 : AEStronglyMeasurable (fun x => B (u₀ x)) volume := hB.comp_aestronglyMeasurable hu₀
  have iN : Integrable ((Iic (0 : ℝ) ×ˢ (univ : Set (E d))).indicator
      (fun z : ST d => B (u₀ z.2) * dt ζ z)) volume :=
    (integrable_snd_mul_dt (f := fun x => B (u₀ x)) hζ1 hζc mB0 bB0).indicator hN
  have iQ' : Integrable (fun z => B (u z) * dt ζ z) (volume.restrict (Q d T)) :=
    Integrable.bdd_mul (c := C)
      (((continuous_dt hζ1).integrable_of_hasCompactSupport (hasCompactSupport_dt hζc)).restrict)
      (hB.comp_aestronglyMeasurable hu.1) (hub.mono fun z hz => hC _ (abs_le.mp hz))
  have iQ : Integrable ((Q d T).indicator (fun z => B (u z) * dt ζ z)) volume :=
    (integrable_indicator_iff hQ).2 iQ'
  have eN : ∫ z in Iic (0 : ℝ) ×ˢ (univ : Set (E d)), B (u₀ z.2) * dt ζ z
      = ∫ x, B (u₀ x) * ζ (0, x) :=
    integral_Iic_mul_dt (f := fun x => B (u₀ x)) hζ1 hζc mB0 bB0
  have eL := (integral_congr_ae (μ := (volume : Measure (ST d)))
    (Eventually.of_forall pl)).trans (integral_indicator hQ)
  have eR : ∫ z, b z * fderiv ℝ ζ z (((1 : ℝ), (0 : E d)) : ST d)
      = (∫ z in Q d T, B (u z) * dt ζ z) + ∫ x, B (u₀ x) * ζ (0, x) := by
    rw [integral_congr_ae (Eventually.of_forall pr), integral_add iN iQ, integral_indicator hN,
      integral_indicator hQ, eN, add_comm]
  rw [← eL, ← eR]
  exact key

end Entropy

end OMA.TG

end M_Entropy

section M_Helpers

/-!
TG-7 (part 2). Helpers for the a priori estimates.

* `memLp_bdd_mul`, `memLp_bdd_smul`: bounded times `L²`.
* `integral_le_of_xcut`, `integral_le_of_xcut_cross`: removing the spatial cut-off.
* `hasDerivAt_sq_max_zero`, `cube_max_convex`, `primitive_sub_le`: convex functions.
* `posPart_sq_grad`: the function `(f - κ)₊²` of a function with a weak spatial gradient.
* `IsSpaceGrad.affine`: affine changes of the unknown.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2003_10731
open scoped ENNReal NNReal ContDiff


section Generic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem memLp_bdd_mul {f g : X → ℝ} (hg : MemLp g 2 μ) (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (h : ∀ᵐ x ∂μ, |f x| ≤ C) : MemLp (fun x => f x * g x) 2 μ :=
  MemLp.of_le_mul (c := C) hg (hf.mul hg.1) (h.mono fun x hx => by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

theorem memLp_bdd_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → ℝ}
    {g : X → F} (hg : MemLp g 2 μ) (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (h : ∀ᵐ x ∂μ, |f x| ≤ C) : MemLp (fun x => f x • g x) 2 μ :=
  MemLp.of_le_mul (c := C) hg (hf.smul hg.1) (h.mono fun x hx => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

end Generic

section Convex

theorem sq_max_zero_le (h : ℝ) : (max h 0) ^ 2 ≤ h ^ 2 := by
  rcases le_total h 0 with hh | hh
  · rw [max_eq_right hh]
    nlinarith [sq_nonneg h]
  · rw [max_eq_left hh]

theorem hasDerivAt_sq_max_zero (s : ℝ) :
    HasDerivAt (fun s : ℝ => (max s 0) ^ 2) (2 * max s 0) s := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have he : (fun s : ℝ => (max s 0) ^ 2) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with y hy
      rw [max_eq_right (le_of_lt hy)]
      norm_num
    rw [max_eq_right hs.le, mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq he
  · subst hs
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun h : ℝ => (max (0 + h) 0) ^ 2 - (max (0 : ℝ) 0) ^ 2 - h • (0 : ℝ))
        =O[𝓝 0] fun h : ℝ => h ^ 2 :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => by
        have e : (max (0 + h) 0) ^ 2 - (max (0 : ℝ) 0) ^ 2 - h • (0 : ℝ) = (max h 0) ^ 2 := by
          simp
        rw [e, one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_max_zero_le h)
    exact h1.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  · have he : (fun s : ℝ => (max s 0) ^ 2) =ᶠ[𝓝 s] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [max_eq_left (le_of_lt hy)]
    rw [max_eq_left hs.le]
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    exact h2.congr_of_eventuallyEq he

theorem cube_max_convex (a y : ℝ) :
    (max a 0) ^ 3 / 3 - (max y 0) ^ 3 / 3 ≤ (max a 0) ^ 2 * (a - y) := by
  have hY : 0 ≤ max y 0 := le_max_right _ _
  have hyY : y ≤ max y 0 := le_max_left _ _
  have hY3 : 0 ≤ (max y 0) ^ 3 := pow_nonneg hY 3
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha]
    nlinarith
  · rw [max_eq_left ha]
    nlinarith [mul_nonneg (sq_nonneg (a - max y 0)) (by linarith : 0 ≤ 2 * a + max y 0),
      mul_nonneg (sq_nonneg a) (sub_nonneg.2 hyY)]

/-- The convexity inequality for the primitive of a monotone function. -/
theorem primitive_sub_le {β : ℝ → ℝ} (hm : Monotone β) (hc : Continuous β) (a y : ℝ) :
    (∫ s in (0 : ℝ)..a, β s) - (∫ s in (0 : ℝ)..y, β s) ≤ β a * (a - y) := by
  have hi : ∀ p q : ℝ, IntervalIntegrable β volume p q := fun p q => hc.intervalIntegrable p q
  have e : (∫ s in (0 : ℝ)..a, β s) - (∫ s in (0 : ℝ)..y, β s) = ∫ s in y..a, β s :=
    intervalIntegral.integral_interval_sub_left (hi 0 a) (hi 0 y)
  rw [e]
  rcases le_total y a with h | h
  · have h1 : ∫ s in y..a, β s ≤ ∫ _s in y..a, β a :=
      intervalIntegral.integral_mono_on h (hi y a) intervalIntegrable_const fun s hs => hm hs.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  · have h1 : ∫ _s in a..y, β a ≤ ∫ s in a..y, β s :=
      intervalIntegral.integral_mono_on h intervalIntegrable_const (hi a y) fun s hs => hm hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [intervalIntegral.integral_symm]
    linarith

theorem continuous_primitive_zero {β : ℝ → ℝ} (hc : Continuous β) :
    Continuous (fun a : ℝ => ∫ s in (0 : ℝ)..a, β s) :=
  intervalIntegral.continuous_primitive (fun p q => hc.intervalIntegrable p q) 0

end Convex

section Space

variable {d : ℕ}

/-- Removing the spatial cut-off. -/
theorem integral_le_of_xcut {T : ℝ} {P : ST d → ℝ}
    (hP : Integrable P (volume.restrict (Q d T))) {a D : ℝ}
    (h : ∀ k : ℕ, ∫ z in Q d T, xcut d ((k : ℝ) + 1) z.2 * P z ≤ a + D / ((k : ℝ) + 1)) :
    ∫ z in Q d T, P z ≤ a := by
  have ck : ∀ k : ℕ, Continuous (fun z : ST d => xcut d ((k : ℝ) + 1) z.2) := fun k =>
    (xcut_contDiff _).continuous.comp continuous_snd
  have l1 : Tendsto (fun k : ℕ => ∫ z in Q d T, xcut d ((k : ℝ) + 1) z.2 * P z) atTop
      (𝓝 (∫ z in Q d T, P z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖P z‖)
      (fun k => (ck k).aestronglyMeasurable.mul hP.1) hP.norm
      (fun k => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (xcut_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (xcut_le_one _ _)
    · have h1 := (tendsto_xcut z.2).mul_const (P z)
      rwa [one_mul] at h1
  have l2 : Tendsto (fun k : ℕ => a + D / ((k : ℝ) + 1)) atTop (𝓝 a) := by
    have h1 := (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := D)).div_atTop
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
    rwa [add_zero] at h1
  exact le_of_tendsto_of_tendsto' l1 l2 h

/-- Removing the spatial cut-off, with a cross term containing the gradient of the cut-off. -/
theorem integral_le_of_xcut_cross {T : ℝ} {P a : ST d → ℝ} {Φ : ST d → E d} {R : ℝ}
    (hP : Integrable P (volume.restrict (Q d T))) (ha : MemLp a 2 (volume.restrict (Q d T)))
    (hΦ : MemLp Φ 2 (volume.restrict (Q d T)))
    (h : ∀ k : ℕ, ∫ z in Q d T, (xcut d ((k : ℝ) + 1) z.2 * P z
      + a z * fderiv ℝ (xcut d ((k : ℝ) + 1)) z.2 (Φ z)) ≤ R) :
    ∫ z in Q d T, P z ≤ R := by
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_xbump_bound d
  have iW : Integrable (fun z => ‖a z‖ * ‖Φ z‖) (volume.restrict (Q d T)) :=
    integrable_of_bilin_bound (C := 1) (ha.1.norm.mul hΦ.1.norm) ha hΦ
      (Eventually.of_forall fun z => by
        rw [one_mul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
  refine integral_le_of_xcut hP (D := C * ∫ z in Q d T, ‖a z‖ * ‖Φ z‖) fun k => ?_
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have ck : Continuous (fun z : ST d => xcut d ((k : ℝ) + 1) z.2) :=
    (xcut_contDiff _).continuous.comp continuous_snd
  have cf : Continuous (fun z : ST d => fderiv ℝ (xcut d ((k : ℝ) + 1)) z.2) :=
    ((contDiff_one_of_top (xcut_contDiff ((k : ℝ) + 1))).continuous_fderiv one_ne_zero).comp
      continuous_snd
  have mX : AEStronglyMeasurable
      (fun z => a z * fderiv ℝ (xcut d ((k : ℝ) + 1)) z.2 (Φ z)) (volume.restrict (Q d T)) :=
    ha.1.mul (aestronglyMeasurable_clm_apply cf.aestronglyMeasurable hΦ.1)
  have bX : ∀ z, |a z * fderiv ℝ (xcut d ((k : ℝ) + 1)) z.2 (Φ z)|
      ≤ C / ((k : ℝ) + 1) * (‖a z‖ * ‖Φ z‖) := fun z => by
    rw [abs_mul, ← Real.norm_eq_abs (a z)]
    have h1 := abs_fderiv_xcut_le hk hC z.2 (Φ z)
    have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (a z))
    calc ‖a z‖ * |fderiv ℝ (xcut d ((k : ℝ) + 1)) z.2 (Φ z)|
        ≤ ‖a z‖ * (C / ((k : ℝ) + 1) * ‖Φ z‖) := h2
      _ = C / ((k : ℝ) + 1) * (‖a z‖ * ‖Φ z‖) := by ring
  have iX : Integrable (fun z => a z * fderiv ℝ (xcut d ((k : ℝ) + 1)) z.2 (Φ z))
      (volume.restrict (Q d T)) :=
    Integrable.mono' (iW.const_mul (C / ((k : ℝ) + 1))) mX (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact bX z)
  have iχ : Integrable (fun z => xcut d ((k : ℝ) + 1) z.2 * P z) (volume.restrict (Q d T)) :=
    Integrable.bdd_mul (c := 1) hP ck.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (xcut_nonneg _ _)]
      exact xcut_le_one _ _)
  have e2 : -(∫ z in Q d T, a z * fderiv ℝ (xcut d ((k : ℝ) + 1)) z.2 (Φ z))
      ≤ C / ((k : ℝ) + 1) * ∫ z in Q d T, ‖a z‖ * ‖Φ z‖ := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono iX.neg (iW.const_mul _) fun z => ?_
    exact (neg_le_abs _).trans (bX z)
  have e3 : (∫ z in Q d T, xcut d ((k : ℝ) + 1) z.2 * P z)
      + (∫ z in Q d T, a z * fderiv ℝ (xcut d ((k : ℝ) + 1)) z.2 (Φ z)) ≤ R :=
    (integral_add iχ iX).symm.trans_le (h k)
  have e4 : C / ((k : ℝ) + 1) * ∫ z in Q d T, ‖a z‖ * ‖Φ z‖
      = C * (∫ z in Q d T, ‖a z‖ * ‖Φ z‖) / ((k : ℝ) + 1) := by ring
  linarith

/-- `(f - κ)₊²` of a bounded `L²` function with a weak spatial gradient. -/
theorem posPart_sq_grad {T κ N : ℝ} (hκ : 0 ≤ κ) {f : ST d → ℝ} {g : ST d → E d}
    (hf : MemLp f 2 (volume.restrict (Q d T))) (hg : MemLp g 2 (volume.restrict (Q d T)))
    (hfg : IsSpaceGrad T f g) (hb : ∀ᵐ z ∂(volume.restrict (Q d T)), |f z| ≤ N) :
    MemLp (fun z => (max (f z - κ) 0) ^ 2) 2 (volume.restrict (Q d T))
      ∧ MemLp (fun z => (2 * max (f z - κ) 0) • g z) 2 (volume.restrict (Q d T))
      ∧ IsSpaceGrad T (fun z => (max (f z - κ) 0) ^ 2) (fun z => (2 * max (f z - κ) 0) • g z) := by
  have cm : Continuous (fun s : ℝ => max (s - κ) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  have mm : AEStronglyMeasurable (fun z => max (f z - κ) 0) (volume.restrict (Q d T)) :=
    cm.comp_aestronglyMeasurable hf.1
  have m0 : ∀ z, 0 ≤ max (f z - κ) 0 := fun z => le_max_right _ _
  have m1 : ∀ z, max (f z - κ) 0 ≤ |f z| := fun z =>
    max_le (by linarith [le_abs_self (f z)]) (abs_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · refine MemLp.of_le_mul (c := N) hf (mm.pow 2) (hb.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq]
    exact mul_le_mul ((m1 z).trans hz) (m1 z) (m0 z) ((abs_nonneg _).trans hz)
  · refine memLp_bdd_smul hg (mm.const_mul 2) (C := 2 * N) (hb.mono fun z hz => ?_)
    rw [abs_of_nonneg (mul_nonneg zero_le_two (m0 z))]
    exact mul_le_mul_of_nonneg_left ((m1 z).trans hz) zero_le_two
  · have hF : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (max (s - κ) 0) ^ 2) (2 * max (s - κ) 0) s :=
      fun s => by
        have h1 := HasDerivAt.comp s (hasDerivAt_sq_max_zero (s - κ))
          ((hasDerivAt_id s).sub_const κ)
        rw [mul_one] at h1
        exact h1
    have hF' : Continuous (fun s : ℝ => 2 * max (s - κ) 0) := continuous_const.mul cm
    exact IsSpaceGrad.comp_C1 hf hg hfg hF hF' (a := -|N|) (b := |N|)
      (neg_nonpos.2 (abs_nonneg N)) (abs_nonneg N)
      (hb.mono fun z hz => abs_le.mp (hz.trans (le_abs_self N)))

theorem integral_dx_eq_zero {φ : ST d → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (v : E d) : ∫ z, dx φ z v = 0 := by
  have i1 : Integrable (fun x : ST d =>
      fderiv ℝ (fun _ : ST d => (1 : ℝ)) x ((0, v) : ST d) * φ x) volume := by
    have e : (fun x : ST d => fderiv ℝ (fun _ : ST d => (1 : ℝ)) x ((0, v) : ST d) * φ x)
        = fun _ => 0 := by
      funext x
      simp
    rw [e]
    exact integrable_zero _ _ _
  have cd : Continuous (fun x : ST d => fderiv ℝ φ x ((0, v) : ST d)) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sd : HasCompactSupport (fun x : ST d => fderiv ℝ φ x ((0, v) : ST d)) :=
    hφc.fderiv_apply (𝕜 := ℝ) _
  have i2 : Integrable (fun x : ST d => (1 : ℝ) * fderiv ℝ φ x ((0, v) : ST d)) volume :=
    (continuous_const.mul cd).integrable_of_hasCompactSupport sd.mul_left
  have i3 : Integrable (fun x : ST d => (1 : ℝ) * φ x) volume :=
    (continuous_const.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (ST d)))
    (f := fun _ : ST d => (1 : ℝ)) (g := φ) (v := ((0, v) : ST d)) i1 i2 i3
    (fun x _ => differentiableAt_const _) (fun x _ => hφ.differentiable_one x)
  have e2 : ∫ x : ST d, fderiv ℝ (fun _ : ST d => (1 : ℝ)) x ((0, v) : ST d) * φ x = 0 := by
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_zero _ _)
    show fderiv ℝ (fun _ : ST d => (1 : ℝ)) x ((0, v) : ST d) * φ x = 0
    simp
  rw [e2, neg_zero] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun x => (one_mul _).symm)

/-- Affine changes of the unknown. -/
theorem IsSpaceGrad.affine {T : ℝ} {f f' : ST d → ℝ} {g : ST d → E d} (h : IsSpaceGrad T f g)
    (a b : ℝ) (hf' : ∀ z, f' z = a * f z + b) (hL : MemLp f' 2 (volume.restrict (Q d T))) :
    IsSpaceGrad T f' (fun z => a • g z) := by
  intro φ hφ hφc hφQ v
  have hφ1 := contDiff_one_of_top hφ
  have cd : Continuous (fun z : ST d => dx φ z v) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sd : HasCompactSupport (fun z : ST d => dx φ z v) := hφc.fderiv_apply (𝕜 := ℝ) _
  have iY : Integrable (fun z => f' z * dx φ z v) (volume.restrict (Q d T)) :=
    integrable_mul_cont hL cd sd
  have iZ : Integrable (fun z => b * dx φ z v) (volume.restrict (Q d T)) :=
    ((cd.integrable_of_hasCompactSupport sd).const_mul b).restrict
  have z0 : ∀ z, z ∉ Q d T → dx φ z v = 0 := fun z hz => by
    show fderiv ℝ φ z ((0, v) : ST d) = 0
    rw [fderiv_of_notMem_tsupport ℝ fun hmem => hz (hφQ hmem)]
    rfl
  have eZ : ∫ z in Q d T, b * dx φ z v = 0 := by
    rw [integral_const_mul, setIntegral_Q_eq_integral z0, integral_dx_eq_zero hφ1 hφc v,
      mul_zero]
  have e1 : ∫ z in Q d T, (f' z * dx φ z v - b * dx φ z v)
      = a * ∫ z in Q d T, f z * dx φ z v := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show f' z * dx φ z v - b * dx φ z v = a * (f z * dx φ z v)
    rw [hf' z]
    ring
  have e2 : ∫ z in Q d T, (f' z * dx φ z v - b * dx φ z v)
      = (∫ z in Q d T, f' z * dx φ z v) - ∫ z in Q d T, b * dx φ z v := integral_sub iY iZ
  have e3 : ∫ z in Q d T, inner ℝ (a • g z) v * φ z
      = a * ∫ z in Q d T, inner ℝ (g z) v * φ z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show inner ℝ (a • g z) v * φ z = a * (inner ℝ (g z) v * φ z)
    rw [real_inner_smul_left]
    ring
  have e4 := h φ hφ hφc hφQ v
  rw [e3]
  rw [e1, eZ, e4] at e2
  linarith

end Space

end OMA.TG

end M_Helpers

section M_EntropyCut

/-!
TG-7 (part 3). The entropy inequality tested with `τ(t) χ_R(x)`, after `R → ∞`.

`entropy_cutoff`: in the setting of `entropy_ineq`, with `τ = tgTau lam T T'`, if `B(u)` is
integrable on `Q_T` and `B(u₀) ≥ 0` is integrable, then
`∫_Q (-τ' B(u) + τ (⟨gw, Φ⟩ - r w)) ≤ T ∫ B(u₀)`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2003_10731
open scoped ENNReal NNReal ContDiff


section EntropyCut

variable {d : ℕ}

theorem integrable_mul_fderiv_xcut {T R : ℝ} (hR : 0 < R) {a : ST d → ℝ} {Φ : ST d → E d}
    (ha : MemLp a 2 (volume.restrict (Q d T))) (hΦ : MemLp Φ 2 (volume.restrict (Q d T))) :
    Integrable (fun z => a z * fderiv ℝ (xcut d R) z.2 (Φ z)) (volume.restrict (Q d T)) := by
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_xbump_bound d
  have cf : Continuous (fun z : ST d => fderiv ℝ (xcut d R) z.2) :=
    ((contDiff_one_of_top (xcut_contDiff R)).continuous_fderiv one_ne_zero).comp continuous_snd
  refine integrable_of_bilin_bound (C := C / R)
    (ha.1.mul (aestronglyMeasurable_clm_apply cf.aestronglyMeasurable hΦ.1)) ha hΦ
    (Eventually.of_forall fun z => ?_)
  rw [abs_mul, ← Real.norm_eq_abs (a z)]
  have h1 := abs_fderiv_xcut_le hR hC z.2 (Φ z)
  have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (a z))
  calc ‖a z‖ * |fderiv ℝ (xcut d R) z.2 (Φ z)| ≤ ‖a z‖ * (C / R * ‖Φ z‖) := h2
    _ = C / R * (‖a z‖ * ‖Φ z‖) := by ring

/-- Basic properties of the time factor, collected. -/
theorem tgTau_props {T T' lam : ℝ} (hT' : 0 ≤ T') (hTT : T' < T) (hlam : 0 ≤ lam) :
    ContDiff ℝ ∞ (tgTau lam T T') ∧ (∀ t, 0 ≤ tgTau lam T T' t)
      ∧ (∀ t, t ∉ Icc (-2 : ℝ) ((T + T') / 2) → tgTau lam T T' t = 0)
      ∧ (∀ t, 0 ≤ t → tgTau lam T T' t ≤ T) ∧ tgTau lam T T' 0 = T := by
  refine ⟨tgTau_contDiff lam T T', fun t => tgTau_nonneg hTT lam t, fun t ht => ?_,
    fun t ht => tgTau_le hTT hT' hlam ht, tgTau_zero hTT hT'⟩
  by_cases h1 : t ≤ -2
  · exact tgTau_eq_zero_of_le h1
  · refine tgTau_eq_zero_of_ge hTT ?_
    by_contra h2
    exact ht ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩

/-- **Entropy inequality after removing the spatial cut-off.** -/
theorem entropy_cutoff {T T' lam : ℝ} (hT' : 0 ≤ T') (hTT : T' < T) (hlam : 0 ≤ lam)
    {u w r : ST d → ℝ} {Φ gw : ST d → E d} {u₀ : E d → ℝ} {B : ℝ → ℝ} {M : ℝ}
    (hu : MemLp u 2 (volume.restrict (Q d T))) (hΦ : MemLp Φ 2 (volume.restrict (Q d T)))
    (hr : MemLp r 2 (volume.restrict (Q d T))) (hw : MemLp w 2 (volume.restrict (Q d T)))
    (hgw : MemLp gw 2 (volume.restrict (Q d T))) (hwg : IsSpaceGrad T w gw)
    (hu₀ : AEStronglyMeasurable u₀ volume) (hu₀b : ∀ᵐ x, |u₀ x| ≤ M)
    (hub : ∀ᵐ z ∂(volume.restrict (Q d T)), |u z| ≤ M) (hB : Continuous B)
    (hconv : ∀ᵐ z ∂(volume.restrict (Q d T)), ∀ y : ℝ, B (u z) - B y ≤ w z * (u z - y))
    (heq : ∀ φ : ST d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Iio T ×ˢ (univ : Set (E d)) →
      ∫ z in Q d T, (-(u z * dt φ z) + dx φ z (Φ z) - r z * φ z) = ∫ x, u₀ x * φ (0, x))
    (hBi : Integrable (fun z => B (u z)) (volume.restrict (Q d T)))
    (hB0 : ∀ᵐ x, 0 ≤ B (u₀ x)) (hB0i : Integrable (fun x => B (u₀ x)) volume) :
    Integrable (fun z => -deriv (tgTau lam T T') z.1 * B (u z)
        + tgTau lam T T' z.1 * (inner ℝ (gw z) (Φ z) - r z * w z)) (volume.restrict (Q d T))
      ∧ ∫ z in Q d T, (-deriv (tgTau lam T T') z.1 * B (u z)
        + tgTau lam T T' z.1 * (inner ℝ (gw z) (Φ z) - r z * w z)) ≤ T * ∫ x, B (u₀ x) := by
  have hQ := measurableSet_Q (d := d) T
  have hT : 0 < T := lt_of_le_of_lt hT' hTT
  obtain ⟨hτs, hτ0, hτz, hτT, hτ00⟩ := tgTau_props hT' hTT hlam
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ → ℝ, τ = tgTau lam T T' := ⟨_, rfl⟩
  rw [← hτdef] at hτs hτ0 hτz hτT hτ00 ⊢
  have hτ1 := contDiff_one_of_top hτs
  have cτ : Continuous (fun z : ST d => τ z.1) := hτs.continuous.comp continuous_fst
  have cdτ : Continuous (fun z : ST d => deriv τ z.1) :=
    (hτ1.continuous_deriv le_rfl).comp continuous_fst
  obtain ⟨D1, hD1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hτ1.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) T))
  have bτ : ∀ᵐ z ∂(volume.restrict (Q d T)), ‖τ z.1‖ ≤ T :=
    (ae_restrict_iff' hQ).mpr (Eventually.of_forall fun z hz => by
      rw [Real.norm_of_nonneg (hτ0 _)]
      exact hτT _ (mem_Q.1 hz).1.le)
  have bdτ : ∀ᵐ z ∂(volume.restrict (Q d T)), ‖-deriv τ z.1‖ ≤ D1 :=
    (ae_restrict_iff' hQ).mpr (Eventually.of_forall fun z hz => by
      rw [norm_neg]
      exact hD1 _ ⟨(mem_Q.1 hz).1.le, (mem_Q.1 hz).2.le⟩)
  have iIn : Integrable (fun z => inner ℝ (gw z) (Φ z)) (volume.restrict (Q d T)) :=
    integrable_of_bilin_bound (C := 1) (hgw.1.inner hΦ.1) hgw hΦ
      (Eventually.of_forall fun z => by
        rw [one_mul]
        exact abs_real_inner_le_norm _ _)
  have irw : Integrable (fun z => r z * w z) (volume.restrict (Q d T)) :=
    integrable_of_bilin_bound (C := 1) (hr.1.mul hw.1) hr hw (Eventually.of_forall fun z =>
      le_of_eq (by rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))
  have iP : Integrable (fun z => -deriv τ z.1 * B (u z)
      + τ z.1 * (inner ℝ (gw z) (Φ z) - r z * w z)) (volume.restrict (Q d T)) :=
    (Integrable.bdd_mul (c := D1) hBi cdτ.neg.aestronglyMeasurable bdτ).add
      (Integrable.bdd_mul (c := T) (iIn.sub irw) cτ.aestronglyMeasurable bτ)
  have ha : MemLp (fun z => τ z.1 * w z) 2 (volume.restrict (Q d T)) :=
    memLp_bdd_mul hw cτ.aestronglyMeasurable (C := T) (bτ.mono fun z hz => by
      rwa [Real.norm_eq_abs] at hz)
  refine ⟨iP, integral_le_of_xcut_cross iP ha hΦ fun k => ?_⟩
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have iX := integrable_mul_fderiv_xcut hk ha hΦ
  obtain ⟨χ, hχdef⟩ : ∃ χ : E d → ℝ, χ = xcut d ((k : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hχdef] at iX ⊢
  have hχs : ContDiff ℝ ∞ χ := by
    rw [hχdef]
    exact xcut_contDiff _
  have hχ1 := contDiff_one_of_top hχs
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => by
    rw [hχdef]
    exact xcut_nonneg _ _
  have hχle : ∀ x, χ x ≤ 1 := fun x => by
    rw [hχdef]
    exact xcut_le_one _ _
  have hχz : ∀ x : E d, 2 * ((k : ℝ) + 1) < ‖x‖ → χ x = 0 := fun x hx => by
    rw [hχdef]
    exact xcut_eq_zero hk hx.le
  have hζs := prodTest_contDiff hτs hχs
  have hζ1 := contDiff_one_of_top hζs
  have hζc : HasCompactSupport (prodTest τ χ) := prodTest_hasCompactSupport hτz hχz
  have hζT : tsupport (prodTest τ χ) ⊆ Iio T ×ˢ (univ : Set (E d)) :=
    prodTest_tsupport_subset (b := (T + T') / 2) (by linarith)
      (fun t ht => hτz t fun hmem => absurd hmem.2 (not_le.mpr ht))
  have hζ0 : ∀ z, 0 ≤ prodTest τ χ z := fun z => mul_nonneg (hτ0 _) (hχ0 _)
  have key := entropy_ineq hu hΦ hr hw hgw hwg hu₀ hu₀b hub hB hconv heq hζs hζc hζT hζ0
  have pk : ∀ z : ST d,
      (prodTest τ χ z * inner ℝ (gw z) (Φ z) + w z * dx (prodTest τ χ) z (Φ z)
          - r z * (prodTest τ χ z * w z)) - B (u z) * dt (prodTest τ χ) z
        = χ z.2 * (-deriv τ z.1 * B (u z) + τ z.1 * (inner ℝ (gw z) (Φ z) - r z * w z))
          + τ z.1 * w z * fderiv ℝ χ z.2 (Φ z) := fun z => by
    rw [dx_prodTest hτ1 hχ1, dt_prodTest hτ1 hχ1]
    show (τ z.1 * χ z.2 * inner ℝ (gw z) (Φ z) + w z * (τ z.1 * fderiv ℝ χ z.2 (Φ z))
      - r z * (τ z.1 * χ z.2 * w z)) - B (u z) * (deriv τ z.1 * χ z.2) = _
    ring
  have cχ : Continuous (fun z : ST d => χ z.2) := hχs.continuous.comp continuous_snd
  have iχP : Integrable (fun z => χ z.2 * (-deriv τ z.1 * B (u z)
      + τ z.1 * (inner ℝ (gw z) (Φ z) - r z * w z))) (volume.restrict (Q d T)) :=
    Integrable.bdd_mul (c := 1) iP cχ.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hχ0 _)]
      exact hχle _)
  obtain ⟨Dζ, hDζ⟩ := (hasCompactSupport_dt hζc).exists_bound_of_continuous (continuous_dt hζ1)
  have iJ : Integrable (fun z => B (u z) * dt (prodTest τ χ) z) (volume.restrict (Q d T)) :=
    (Integrable.bdd_mul (c := Dζ) hBi (continuous_dt hζ1).aestronglyMeasurable
      (Eventually.of_forall hDζ)).congr (Eventually.of_forall fun z => mul_comm _ _)
  have iI : Integrable (fun z => prodTest τ χ z * inner ℝ (gw z) (Φ z)
      + w z * dx (prodTest τ χ) z (Φ z) - r z * (prodTest τ χ z * w z))
      (volume.restrict (Q d T)) :=
    ((iχP.add iX).add iJ).congr (Eventually.of_forall fun z => by
      show χ z.2 * (-deriv τ z.1 * B (u z) + τ z.1 * (inner ℝ (gw z) (Φ z) - r z * w z))
        + τ z.1 * w z * fderiv ℝ χ z.2 (Φ z) + B (u z) * dt (prodTest τ χ) z = _
      have h1 := pk z
      linarith)
  have e1 : ∫ z in Q d T, (χ z.2 * (-deriv τ z.1 * B (u z)
        + τ z.1 * (inner ℝ (gw z) (Φ z) - r z * w z)) + τ z.1 * w z * fderiv ℝ χ z.2 (Φ z))
      = (∫ z in Q d T, (prodTest τ χ z * inner ℝ (gw z) (Φ z)
          + w z * dx (prodTest τ χ) z (Φ z) - r z * (prodTest τ χ z * w z)))
        - ∫ z in Q d T, B (u z) * dt (prodTest τ χ) z := by
    rw [← integral_sub iI iJ]
    exact integral_congr_ae (Eventually.of_forall fun z => (pk z).symm)
  have e2 : ∫ x, B (u₀ x) * prodTest τ χ (0, x) ≤ T * ∫ x, B (u₀ x) := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (hB0.mono fun x hx => mul_nonneg hx (hζ0 _))
      (hB0i.const_mul T) (hB0.mono fun x hx => ?_)
    show B (u₀ x) * (τ 0 * χ x) ≤ T * B (u₀ x)
    rw [hτ00]
    nlinarith [hχ0 x, hχle x, mul_nonneg hx hT.le,
      mul_nonneg (mul_nonneg hx hT.le) (sub_nonneg.2 (hχle x))]
  show ∫ z in Q d T, (χ z.2 * (-deriv τ z.1 * B (u z)
      + τ z.1 * (inner ℝ (gw z) (Φ z) - r z * w z)) + τ z.1 * w z * fderiv ℝ χ z.2 (Φ z))
    ≤ T * ∫ x, B (u₀ x)
  rw [e1]
  linarith

end EntropyCut

end OMA.TG

end M_EntropyCut

section M_SolBasics

/-!
TG-8 (part 1). Basic facts on the reaction terms and on weak solutions.

* `reaction_G_mono_c`, `reaction_G_anti_p`, `reaction_G_neg`, `reaction_G_le`: monotonicity of `G`.
* `reaction_G_bound`, `reaction_H_lip`: bounds on bounded sets.
* `sol_basic`: `n`, `p = n^γ`, `c_B - c` are bounded and in `L²(Q_T)`; `n ∈ L¹(Q_T)`.
* `sol_c_shift_eq`: the equation for `c - c_B`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2003_10731
open scoped ENNReal NNReal ContDiff


section Reaction

variable {G : ℝ → ℝ → ℝ} {H K : ℝ → ℝ} {β pH pB cB : ℝ}

theorem exists_bound_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (N : ℝ) :
    ∃ C : ℝ, ∀ s, |s| ≤ N → |f s| ≤ C := by
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc (-N) N))
  exact ⟨C, fun s hs => by
    rw [← Real.norm_eq_abs]
    exact hC s (abs_le.mp hs)⟩

theorem reaction_G_bound (R : Reaction G H K β pH pB cB) (Np Nc : ℝ) :
    ∃ C : ℝ, ∀ p c, |p| ≤ Np → |c| ≤ Nc → |G p c| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (R.G_smooth.continuous.continuousOn (s := Icc (-Np) Np ×ˢ Icc (-Nc) Nc))
  exact ⟨C, fun p c hp hc => by
    rw [← Real.norm_eq_abs]
    exact hC (p, c) ⟨abs_le.mp hp, abs_le.mp hc⟩⟩

theorem reaction_G_smooth_c (R : Reaction G H K β pH pB cB) (p : ℝ) :
    ContDiff ℝ ∞ (fun b : ℝ => G p b) :=
  R.G_smooth.comp (contDiff_const.prodMk contDiff_id)

theorem reaction_G_smooth_p (R : Reaction G H K β pH pB cB) (c : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ => G q c) :=
  R.G_smooth.comp (contDiff_id.prodMk contDiff_const)

theorem reaction_G_mono_c (R : Reaction G H K β pH pB cB) {p c c' : ℝ} (hp : 0 ≤ p)
    (hc : 0 ≤ c) (hcc : c ≤ c') : G p c ≤ G p c' := by
  have hs := reaction_G_smooth_c R p
  have hm : MonotoneOn (fun b : ℝ => G p b) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hs.continuous.continuousOn
      ((contDiff_one_of_top hs).differentiable_one.differentiableOn) (fun x hx => by
        rw [interior_Ici] at hx
        exact R.G_incr p x hp (le_of_lt hx))
  exact hm hc (hc.trans hcc) hcc

theorem reaction_G_anti_p (R : Reaction G H K β pH pB cB) {p p' c : ℝ} (hp : 0 ≤ p)
    (hpp : p ≤ p') (hc : 0 ≤ c) : G p' c ≤ G p c := by
  have hs := reaction_G_smooth_p R c
  have hm : AntitoneOn (fun q : ℝ => G q c) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hs.continuous.continuousOn
      ((contDiff_one_of_top hs).differentiable_one.differentiableOn) (fun x hx => by
        rw [interior_Ici] at hx
        have h1 := R.G_decr x c (le_of_lt hx) hc
        linarith [R.beta_pos])
  exact hm hp (hp.trans hpp) hpp

theorem reaction_G_neg (R : Reaction G H K β pH pB cB) {p c : ℝ} (hp : pH < p) (hc0 : 0 ≤ c)
    (hc : c ≤ cB) : G p c < 0 := by
  have hs := reaction_G_smooth_p R cB
  have hm : StrictAntiOn (fun q : ℝ => G q cB) (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) hs.continuous.continuousOn (fun x hx => by
      rw [interior_Ici] at hx
      have h1 := R.G_decr x cB (le_of_lt hx) R.cB_pos.le
      linarith [R.beta_pos])
  have h1 : G p cB < G pH cB := hm R.pH_pos.le (R.pH_pos.le.trans hp.le) hp
  have h2 := R.G_homeostatic pH le_rfl
  have h3 := reaction_G_mono_c R (R.pH_pos.le.trans hp.le) hc0 hc
  linarith

theorem reaction_G_le (R : Reaction G H K β pH pB cB) {p c : ℝ} (hp : 0 ≤ p) (hc0 : 0 ≤ c)
    (hc : c ≤ cB) : G p c ≤ G 0 cB :=
  (reaction_G_mono_c R hp hc0 hc).trans (reaction_G_anti_p R le_rfl hp R.cB_pos.le)

theorem reaction_H_lip (R : Reaction G H K β pH pB cB) (N : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s, |s| ≤ N → |H s| ≤ L * |s| := by
  have h1 := contDiff_one_of_top R.H_smooth
  obtain ⟨L0, hL0⟩ := exists_bound_of_continuous (h1.continuous_deriv le_rfl) N
  refine ⟨max L0 0, le_max_right _ _, fun s hs => ?_⟩
  have hN : 0 ≤ N := (abs_nonneg s).trans hs
  have h0 : (0 : ℝ) ∈ Icc (-N) N := ⟨neg_nonpos.2 hN, hN⟩
  have h := (convex_Icc (-N) N).norm_image_sub_le_of_norm_hasDerivWithin_le (f := H)
    (f' := deriv H) (C := max L0 0)
    (fun x _ => (h1.differentiable_one x).hasDerivAt.hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      exact (hL0 x (abs_le.mpr hx)).trans (le_max_left _ _)) h0 (abs_le.mp hs)
  rw [R.H_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

end Reaction

section Sol

variable {d : ℕ}

theorem continuous_slice0 {φ : ST d → ℝ} (hφ : Continuous φ) :
    Continuous (fun x : E d => φ (0, x)) :=
  hφ.comp (continuous_const.prodMk continuous_id)

theorem hasCompactSupport_slice0 {φ : ST d → ℝ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (fun x : E d => φ (0, x)) :=
  HasCompactSupport.intro (hφc.isCompact.image continuous_snd) fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hmem => hx ⟨(0, x), hmem, rfl⟩

theorem integrable_mul_slice0 {φ : ST d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {f : E d → ℝ} (hf : AEStronglyMeasurable f volume) {M : ℝ} (hb : ∀ᵐ x, |f x| ≤ M) :
    Integrable (fun x => f x * φ (0, x)) volume :=
  Integrable.bdd_mul (c := M)
    ((continuous_slice0 hφ).integrable_of_hasCompactSupport (hasCompactSupport_slice0 hφc)) hf
    (hb.mono fun x hx => by rwa [Real.norm_eq_abs])

theorem dx_smul (φ : ST d → ℝ) (z : ST d) (a : ℝ) (y : E d) :
    dx φ z (a • y) = a * dx φ z y := by
  have e : (((0 : ℝ), a • y) : ST d) = a • (((0 : ℝ), y) : ST d) := Prod.ext (by simp) rfl
  show fderiv ℝ φ z (((0 : ℝ), a • y) : ST d) = a * fderiv ℝ φ z (((0 : ℝ), y) : ST d)
  rw [e, map_smul]
  rfl

theorem dx_neg (φ : ST d → ℝ) (z : ST d) (y : E d) : dx φ z (-y) = -dx φ z y := by
  have e : (((0 : ℝ), -y) : ST d) = -(((0 : ℝ), y) : ST d) := Prod.ext (by simp) rfl
  show fderiv ℝ φ z (((0 : ℝ), -y) : ST d) = -fderiv ℝ φ z (((0 : ℝ), y) : ST d)
  rw [e, map_neg]

/-- Bounds and integrability contained in the definition of a weak solution. -/
theorem sol_basic {γ cB T : ℝ} (hγ : 0 ≤ γ) {G : ℝ → ℝ → ℝ} {H K : ℝ → ℝ} {n₀ c₀ : E d → ℝ}
    {n c : ST d → ℝ} {gp gc : ST d → E d}
    (S : IsWeakSolution γ G H K cB T n₀ c₀ n c gp gc) :
    ∃ N : ℝ, 0 ≤ N
      ∧ (∀ᵐ z ∂(volume.restrict (Q d T)), |n z| ≤ N)
      ∧ (∀ᵐ z ∂(volume.restrict (Q d T)), |n z ^ γ| ≤ N)
      ∧ (∀ᵐ z ∂(volume.restrict (Q d T)), |cB - c z| ≤ N)
      ∧ MemLp n 2 (volume.restrict (Q d T))
      ∧ MemLp (fun z => n z ^ γ) 2 (volume.restrict (Q d T))
      ∧ MemLp (fun z => cB - c z) 2 (volume.restrict (Q d T))
      ∧ Integrable n (volume.restrict (Q d T)) := by
  have mp : AEStronglyMeasurable (fun z => n z ^ γ) (volume.restrict (Q d T)) :=
    (Real.continuous_rpow_const hγ).comp_aestronglyMeasurable S.n_meas
  have mc : AEStronglyMeasurable (fun z => cB - c z) (volume.restrict (Q d T)) :=
    aestronglyMeasurable_const.sub S.c_meas
  obtain ⟨M1, h1⟩ := S.n_bound ⊤ le_top
  obtain ⟨M2, h2⟩ := S.p_bound ⊤ le_top
  obtain ⟨M3, h3⟩ := S.c_bound ⊤ le_top
  obtain ⟨M4, h4⟩ := S.n_bound 2 one_le_two
  obtain ⟨M5, h5⟩ := S.p_bound 2 one_le_two
  obtain ⟨M6, h6⟩ := S.c_bound 2 one_le_two
  obtain ⟨M7, h7⟩ := S.n_bound 1 le_rfl
  have b1 := ae_bound_Q_of_slices S.n_meas h1
  have b2 := ae_bound_Q_of_slices mp h2
  have b3 := ae_bound_Q_of_slices mc h3
  refine ⟨(M1 : ℝ) + M2 + M3, by positivity, b1.mono fun z hz => ?_, b2.mono fun z hz => ?_,
    b3.mono fun z hz => ?_, memLp_two_Q_of_slices S.n_meas h4, memLp_two_Q_of_slices mp h5,
    memLp_two_Q_of_slices mc h6, integrable_Q_of_slices S.n_meas h7⟩
  · have a2 : (0 : ℝ) ≤ M2 := M2.2
    have a3 : (0 : ℝ) ≤ M3 := M3.2
    linarith
  · have a1 : (0 : ℝ) ≤ M1 := M1.2
    have a3 : (0 : ℝ) ≤ M3 := M3.2
    linarith
  · have a1 : (0 : ℝ) ≤ M1 := M1.2
    have a2 : (0 : ℝ) ≤ M2 := M2.2
    linarith

/-- The equation for `c - c_B`. -/
theorem sol_c_shift_eq {γ cB T : ℝ} {G : ℝ → ℝ → ℝ} {H K : ℝ → ℝ} {n₀ c₀ : E d → ℝ}
    {n c : ST d → ℝ} {gp gc : ST d → E d}
    (S : IsWeakSolution γ G H K cB T n₀ c₀ n c gp gc)
    (hu : MemLp (fun z => c z - cB) 2 (volume.restrict (Q d T)))
    (hr : MemLp (fun z => -(H (c z) * n z) + K (n z ^ γ) * (cB - c z)) 2
      (volume.restrict (Q d T)))
    (hc₀m : AEStronglyMeasurable c₀ volume) {M : ℝ} (hc₀ : ∀ᵐ x, |c₀ x| ≤ M)
    {φ : ST d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφT : tsupport φ ⊆ Iio T ×ˢ (univ : Set (E d))) :
    ∫ z in Q d T, (-((c z - cB) * dt φ z) + dx φ z (gc z)
        - (-(H (c z) * n z) + K (n z ^ γ) * (cB - c z)) * φ z)
      = ∫ x, (c₀ x - cB) * φ (0, x) := by
  have hφ1 := contDiff_one_of_top hφ
  have iY : Integrable (fun z => -((c z - cB) * dt φ z) + dx φ z (gc z)
      - (-(H (c z) * n z) + K (n z ^ γ) * (cB - c z)) * φ z) (volume.restrict (Q d T)) :=
    (((integrable_mul_cont hu (continuous_dt hφ1) (hasCompactSupport_dt hφc)).neg).add
      (integrable_dx_apply hφ1 hφc S.gc_L2)).sub (integrable_mul_cont hr hφ.continuous hφc)
  have iZ : Integrable (fun z : ST d => cB * dt φ z) (volume.restrict (Q d T)) :=
    (((continuous_dt hφ1).integrable_of_hasCompactSupport
      (hasCompactSupport_dt hφc)).const_mul cB).restrict
  have eX := S.eq_c φ hφ1 hφc hφT
  have eZ := setIntegral_Q_const_mul_dt hφ1 hφc hφT cB
  have e1 : ∫ z in Q d T, (-(c z * dt φ z) + dx φ z (gc z) + n z * H (c z) * φ z
        - (cB - c z) * K (n z ^ γ) * φ z)
      = (∫ z in Q d T, (-((c z - cB) * dt φ z) + dx φ z (gc z)
          - (-(H (c z) * n z) + K (n z ^ γ) * (cB - c z)) * φ z))
        - ∫ z in Q d T, cB * dt φ z := by
    rw [← integral_sub iY iZ]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    ring
  have i1 := integrable_mul_slice0 hφ.continuous hφc hc₀m hc₀
  have i2 : Integrable (fun x : E d => cB * φ (0, x)) volume :=
    ((continuous_slice0 hφ.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_slice0 hφc)).const_mul cB
  have e2 : ∫ x, (c₀ x - cB) * φ (0, x)
      = (∫ x, c₀ x * φ (0, x)) - ∫ x, cB * φ (0, x) := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    ring
  rw [e2]
  rw [e1] at eX
  linarith

end Sol

end OMA.TG

end M_SolBasics

section M_MaxC

/-!
TG-8 (part 2). Maximum principles for the nutrient.

* `max_principle`: if `u₀ ≤ κ` and the entropy production of `(u - κ)₊³/3` is bounded below by
  `-λ (u - κ)₊³/3`, then `u ≤ κ` on `Q_{T'}`, `T' < T`.
* `sol_c_le`: `c ≤ c_B` a.e. on `Q_{T'}`.
* `sol_c_nonneg`: `0 ≤ c` a.e. on `Q_{T'}`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2003_10731
open scoped ENNReal NNReal ContDiff


section MaxC

variable {d : ℕ}

/-- **Maximum principle** (weak form, by the entropy `(u - κ)₊³/3`). -/
theorem max_principle {T T' lam κ M : ℝ} (hT' : 0 ≤ T') (hTT : T' < T) (hlam : 0 ≤ lam)
    (hκ : 0 ≤ κ) {u r : ST d → ℝ} {Φ g : ST d → E d} {u₀ : E d → ℝ}
    (hu : MemLp u 2 (volume.restrict (Q d T))) (hΦ : MemLp Φ 2 (volume.restrict (Q d T)))
    (hr : MemLp r 2 (volume.restrict (Q d T))) (hg : MemLp g 2 (volume.restrict (Q d T)))
    (hug : IsSpaceGrad T u g)
    (hu₀ : AEStronglyMeasurable u₀ volume) (hu₀b : ∀ᵐ x, |u₀ x| ≤ M) (hu₀κ : ∀ᵐ x, u₀ x ≤ κ)
    (hub : ∀ᵐ z ∂(volume.restrict (Q d T)), |u z| ≤ M)
    (heq : ∀ φ : ST d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Iio T ×ˢ (univ : Set (E d)) →
      ∫ z in Q d T, (-(u z * dt φ z) + dx φ z (Φ z) - r z * φ z) = ∫ x, u₀ x * φ (0, x))
    (hsign : ∀ᵐ z ∂(volume.restrict (Q d T)), -(lam * ((max (u z - κ) 0) ^ 3 / 3))
      ≤ inner ℝ ((2 * max (u z - κ) 0) • g z) (Φ z) - r z * (max (u z - κ) 0) ^ 2) :
    ∀ᵐ z ∂(volume.restrict (Q d T')), u z ≤ κ := by
  obtain ⟨hw, hgw, hwg⟩ := posPart_sq_grad hκ hu hg hug hub
  have cm : Continuous (fun s : ℝ => max (s - κ) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  have hB : Continuous (fun s : ℝ => (max (s - κ) 0) ^ 3 / 3) := (cm.pow 3).div_const 3
  have hconv : ∀ᵐ z ∂(volume.restrict (Q d T)), ∀ y : ℝ,
      (max (u z - κ) 0) ^ 3 / 3 - (max (y - κ) 0) ^ 3 / 3
        ≤ (max (u z - κ) 0) ^ 2 * (u z - y) :=
    Eventually.of_forall fun z y => by
      have h := cube_max_convex (u z - κ) (y - κ)
      rwa [sub_sub_sub_cancel_right] at h
  have m0 : ∀ s : ℝ, 0 ≤ max (s - κ) 0 := fun s => le_max_right _ _
  have m1 : ∀ s : ℝ, max (s - κ) 0 ≤ |s| := fun s =>
    max_le (by linarith [le_abs_self s]) (abs_nonneg _)
  have b0 : ∀ s : ℝ, 0 ≤ (max (s - κ) 0) ^ 3 / 3 := fun s =>
    div_nonneg (pow_nonneg (m0 s) 3) (by norm_num)
  have hBi : Integrable (fun z => (max (u z - κ) 0) ^ 3 / 3) (volume.restrict (Q d T)) :=
    integrable_of_bilin_bound (C := 1) (hB.comp_aestronglyMeasurable hu.1) hu hw
      (Eventually.of_forall fun z => by
        rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), abs_of_nonneg (b0 _)]
        have a := m0 (u z)
        have b := m1 (u z)
        nlinarith [mul_nonneg a (sq_nonneg (max (u z - κ) 0)),
          mul_le_mul_of_nonneg_right b (sq_nonneg (max (u z - κ) 0))])
  have hB0 : ∀ᵐ x, 0 ≤ (max (u₀ x - κ) 0) ^ 3 / 3 := Eventually.of_forall fun x => b0 _
  have hB0z : ∀ᵐ x, (max (u₀ x - κ) 0) ^ 3 / 3 = 0 := hu₀κ.mono fun x hx => by
    rw [max_eq_right (sub_nonpos.2 hx)]
    norm_num
  have hB0i : Integrable (fun x => (max (u₀ x - κ) 0) ^ 3 / 3) volume :=
    (integrable_zero _ _ _).congr (hB0z.mono fun x hx => hx.symm)
  have e0 : ∫ x, (max (u₀ x - κ) 0) ^ 3 / 3 = 0 := integral_eq_zero_of_ae hB0z
  obtain ⟨iP, hP⟩ := entropy_cutoff hT' hTT hlam hu hΦ hr hw hgw hwg hu₀ hu₀b hub hB hconv heq
    hBi hB0 hB0i
  rw [e0, mul_zero] at hP
  have hQ := measurableSet_Q (d := d) T
  have hQ' := measurableSet_Q (d := d) T'
  have hsub : Q d T' ⊆ Q d T := Q_subset hTT.le
  have hPnn : ∀ᵐ z ∂(volume.restrict (Q d T)),
      0 ≤ -deriv (tgTau lam T T') z.1 * ((max (u z - κ) 0) ^ 3 / 3)
        + tgTau lam T T' z.1 * (inner ℝ ((2 * max (u z - κ) 0) • g z) (Φ z)
          - r z * (max (u z - κ) 0) ^ 2) := by
    filter_upwards [hsign, ae_restrict_mem hQ] with z hz hzQ
    have d1 := deriv_tgTau_add_nonpos (lam := lam) hTT (mem_Q.1 hzQ).1.le (mem_Q.1 hzQ).2.le
    have τ0 := tgTau_nonneg hTT lam z.1
    have h1 := mul_nonneg τ0 (sub_nonneg.2 hz)
    have h2 := mul_nonneg (neg_nonneg.2 d1) (b0 (u z))
    nlinarith [h1, h2]
  have hP0 := (integral_eq_zero_iff_of_nonneg_ae hPnn iP).1
    (le_antisymm hP (integral_nonneg_of_ae hPnn))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hP0,
    ae_restrict_of_ae_restrict_of_subset hsub hsign, ae_restrict_mem hQ'] with z h1 h2 hz
  have d2 := deriv_tgTau_add_eq (lam := lam) hTT (mem_Q.1 hz).1.le (mem_Q.1 hz).2
  have τ0 := tgTau_nonneg hTT lam z.1
  have ex := Real.exp_pos (-(lam * z.1))
  by_contra hcon
  have hpos : 0 < max (u z - κ) 0 := lt_max_of_lt_left (by linarith [not_le.mp hcon])
  have b3 : 0 < (max (u z - κ) 0) ^ 3 / 3 := div_pos (pow_pos hpos 3) (by norm_num)
  have h1' : -deriv (tgTau lam T T') z.1 * ((max (u z - κ) 0) ^ 3 / 3)
      + tgTau lam T T' z.1 * (inner ℝ ((2 * max (u z - κ) 0) • g z) (Φ z)
        - r z * (max (u z - κ) 0) ^ 2) = 0 := h1
  have e : -deriv (tgTau lam T T') z.1 * ((max (u z - κ) 0) ^ 3 / 3)
      = Real.exp (-(lam * z.1)) * ((max (u z - κ) 0) ^ 3 / 3)
        + lam * tgTau lam T T' z.1 * ((max (u z - κ) 0) ^ 3 / 3) := by
    have e' : deriv (tgTau lam T T') z.1 = -Real.exp (-(lam * z.1)) - lam * tgTau lam T T' z.1 := by
      linarith
    rw [e']
    ring
  have h3 := mul_nonneg τ0 (sub_nonneg.2 h2)
  have h4 := mul_pos ex b3
  nlinarith [h3, h4]

variable {G : ℝ → ℝ → ℝ} {H K : ℝ → ℝ} {β pH pB cB γ T T' : ℝ} {n₀ c₀ : E d → ℝ}
  {n c : ST d → ℝ} {gp gc : ST d → E d}

/-- Common setup for the nutrient equation. -/
theorem sol_c_setup (hγ : 1 < γ) (R : Reaction G H K β pH pB cB)
    (S : IsWeakSolution γ G H K cB T n₀ c₀ n c gp gc) :
    ∃ N : ℝ, 0 ≤ N
      ∧ (∀ᵐ z ∂(volume.restrict (Q d T)), |n z| ≤ N)
      ∧ (∀ᵐ z ∂(volume.restrict (Q d T)), |cB - c z| ≤ N)
      ∧ MemLp (fun z => cB - c z) 2 (volume.restrict (Q d T))
      ∧ MemLp (fun z => c z - cB) 2 (volume.restrict (Q d T))
      ∧ MemLp (fun z => -(H (c z) * n z) + K (n z ^ γ) * (cB - c z)) 2
        (volume.restrict (Q d T)) := by
  have hγ0 : 0 ≤ γ := by linarith
  obtain ⟨N, hN, bn, bp, bc, hnL, hpL, hcL, hnI⟩ := sol_basic hγ0 S
  have mH : AEStronglyMeasurable (fun z => H (c z)) (volume.restrict (Q d T)) :=
    R.H_smooth.continuous.comp_aestronglyMeasurable S.c_meas
  have mK : AEStronglyMeasurable (fun z => K (n z ^ γ)) (volume.restrict (Q d T)) :=
    R.K_smooth.continuous.comp_aestronglyMeasurable hpL.1
  obtain ⟨CH, hCH⟩ := exists_bound_of_continuous R.H_smooth.continuous (cB + N)
  obtain ⟨CK, hCK⟩ := exists_bound_of_continuous R.K_smooth.continuous N
  have hcB := R.cB_pos
  have bH : ∀ᵐ z ∂(volume.restrict (Q d T)), |H (c z)| ≤ CH := bc.mono fun z hz => by
    have h1 := abs_le.mp hz
    exact hCH _ (abs_le.mpr ⟨by linarith, by linarith⟩)
  have bK : ∀ᵐ z ∂(volume.restrict (Q d T)), |K (n z ^ γ)| ≤ CK := bp.mono fun z hz => hCK _ hz
  have hu : MemLp (fun z => c z - cB) 2 (volume.restrict (Q d T)) := by
    have e : (fun z => c z - cB) = fun z => -(cB - c z) := by
      funext z
      ring
    rw [e]
    exact hcL.neg
  exact ⟨N, hN, bn, bc, hcL, hu, (memLp_bdd_mul hnL mH bH).neg.add (memLp_bdd_mul hcL mK bK)⟩

/-- `c ≤ c_B`. -/
theorem sol_c_le (hγ : 1 < γ) (R : Reaction G H K β pH pB cB)
    (S : IsWeakSolution γ G H K cB T n₀ c₀ n c gp gc)
    (hc₀m : AEStronglyMeasurable c₀ volume) (hc₀ : ∀ᵐ x, 0 ≤ c₀ x ∧ c₀ x ≤ cB)
    (hT' : 0 ≤ T') (hTT : T' < T) :
    ∀ᵐ z ∂(volume.restrict (Q d T')), c z ≤ cB := by
  obtain ⟨N, hN, bn, bc, hcL, hu, hr⟩ := sol_c_setup hγ R S
  have hcB := R.cB_pos
  have hg : MemLp (fun z => (1 : ℝ) • gc z) 2 (volume.restrict (Q d T)) :=
    S.gc_L2.const_smul (1 : ℝ)
  have hug : IsSpaceGrad T (fun z => c z - cB) (fun z => (1 : ℝ) • gc z) :=
    IsSpaceGrad.affine S.gc_grad 1 (-cB) (fun z => by ring) hu
  have hc₀abs : ∀ᵐ x, |c₀ x| ≤ cB := hc₀.mono fun x hx => abs_le.mpr ⟨by linarith, hx.2⟩
  have hu₀b : ∀ᵐ x, |c₀ x - cB| ≤ N + cB := hc₀.mono fun x hx =>
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hub : ∀ᵐ z ∂(volume.restrict (Q d T)), |c z - cB| ≤ N + cB := bc.mono fun z hz => by
    rw [abs_sub_comm]
    linarith
  have hsign : ∀ᵐ z ∂(volume.restrict (Q d T)), -(0 * ((max (c z - cB - 0) 0) ^ 3 / 3))
      ≤ inner ℝ ((2 * max (c z - cB - 0) 0) • ((1 : ℝ) • gc z)) (gc z)
        - (-(H (c z) * n z) + K (n z ^ γ) * (cB - c z)) * (max (c z - cB - 0) 0) ^ 2 := by
    filter_upwards [S.n_nonneg] with z hn
    by_cases hc : c z ≤ cB
    · have hm : max (c z - cB - 0) 0 = 0 := max_eq_right (by linarith)
      rw [hm]
      simp
    · have hc' : cB < c z := not_le.mp hc
      have hm : max (c z - cB - 0) 0 = c z - cB := by
        rw [sub_zero]
        exact max_eq_left (by linarith)
      rw [hm, zero_mul, neg_zero, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      have hH := R.H_nonneg (c z) (by linarith)
      have hK := (R.K_range _ (Real.rpow_nonneg hn γ)).1
      have h1 : 0 ≤ 2 * (c z - cB) * (1 * ‖gc z‖ ^ 2) :=
        mul_nonneg (mul_nonneg zero_le_two (by linarith)) (by positivity)
      have h2 : 0 ≤ H (c z) * n z * (c z - cB) ^ 2 :=
        mul_nonneg (mul_nonneg hH hn) (sq_nonneg _)
      have h3 : 0 ≤ K (n z ^ γ) * (c z - cB) * (c z - cB) ^ 2 :=
        mul_nonneg (mul_nonneg hK (by linarith)) (sq_nonneg _)
      nlinarith [h1, h2, h3]
  have key := max_principle (lam := 0) (κ := 0) (M := N + cB) hT' hTT le_rfl le_rfl hu S.gc_L2
    hr hg hug (hc₀m.sub aestronglyMeasurable_const) hu₀b
    (hc₀.mono fun x hx => by
      show c₀ x - cB ≤ 0
      linarith) hub
    (fun φ hφ hφc hφT => sol_c_shift_eq S hu hr hc₀m hc₀abs hφ hφc hφT) hsign
  exact key.mono fun z hz => by linarith

/-- `0 ≤ c`. -/
theorem sol_c_nonneg (hγ : 1 < γ) (R : Reaction G H K β pH pB cB)
    (S : IsWeakSolution γ G H K cB T n₀ c₀ n c gp gc)
    (hc₀m : AEStronglyMeasurable c₀ volume) (hc₀ : ∀ᵐ x, 0 ≤ c₀ x ∧ c₀ x ≤ cB)
    (hT' : 0 ≤ T') (hTT : T' < T) :
    ∀ᵐ z ∂(volume.restrict (Q d T')), 0 ≤ c z := by
  obtain ⟨N, hN, bn, bc, hcL, hu, hr⟩ := sol_c_setup hγ R S
  have hcB := R.cB_pos
  obtain ⟨L, hL0, hL⟩ := reaction_H_lip R (cB + N)
  have hg : MemLp (fun z => (-1 : ℝ) • gc z) 2 (volume.restrict (Q d T)) :=
    S.gc_L2.const_smul (-1 : ℝ)
  have hΦ : MemLp (fun z => -gc z) 2 (volume.restrict (Q d T)) := S.gc_L2.neg
  have hr' : MemLp (fun z => -(-(H (c z) * n z) + K (n z ^ γ) * (cB - c z))) 2
      (volume.restrict (Q d T)) := hr.neg
  have hug : IsSpaceGrad T (fun z => cB - c z) (fun z => (-1 : ℝ) • gc z) :=
    IsSpaceGrad.affine S.gc_grad (-1) cB (fun z => by ring) hcL
  have hc₀abs : ∀ᵐ x, |c₀ x| ≤ cB := hc₀.mono fun x hx => abs_le.mpr ⟨by linarith, hx.2⟩
  have hu₀b : ∀ᵐ x, |cB - c₀ x| ≤ N + cB := hc₀.mono fun x hx =>
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hub : ∀ᵐ z ∂(volume.restrict (Q d T)), |cB - c z| ≤ N + cB := bc.mono fun z hz => by
    linarith
  have bcabs : ∀ᵐ z ∂(volume.restrict (Q d T)), |c z| ≤ cB + N := bc.mono fun z hz => by
    have h1 := abs_le.mp hz
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have heq : ∀ φ : ST d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Iio T ×ˢ (univ : Set (E d)) →
      ∫ z in Q d T, (-((cB - c z) * dt φ z) + dx φ z (-gc z)
          - -(-(H (c z) * n z) + K (n z ^ γ) * (cB - c z)) * φ z)
        = ∫ x, (cB - c₀ x) * φ (0, x) := by
    intro φ hφ hφc hφT
    have h := sol_c_shift_eq S hu hr hc₀m hc₀abs hφ hφc hφT
    have e1 : ∫ z in Q d T, (-((cB - c z) * dt φ z) + dx φ z (-gc z)
          - -(-(H (c z) * n z) + K (n z ^ γ) * (cB - c z)) * φ z)
        = -∫ z in Q d T, (-((c z - cB) * dt φ z) + dx φ z (gc z)
          - (-(H (c z) * n z) + K (n z ^ γ) * (cB - c z)) * φ z) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      beta_reduce
      rw [dx_neg]
      ring
    have e2 : ∫ x, (cB - c₀ x) * φ (0, x) = -∫ x, (c₀ x - cB) * φ (0, x) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      ring
    rw [e1, e2, h]
  have hsign : ∀ᵐ z ∂(volume.restrict (Q d T)),
      -(3 * (N * L) * ((max (cB - c z - cB) 0) ^ 3 / 3))
      ≤ inner ℝ ((2 * max (cB - c z - cB) 0) • ((-1 : ℝ) • gc z)) (-gc z)
        - -(-(H (c z) * n z) + K (n z ^ γ) * (cB - c z)) * (max (cB - c z - cB) 0) ^ 2 := by
    filter_upwards [S.n_nonneg, bn, bcabs] with z hn hnN hcN
    have hm : max (cB - c z - cB) 0 = max (-c z) 0 := by
      congr 1
      ring
    by_cases hc : 0 ≤ c z
    · rw [hm, max_eq_right (neg_nonpos.2 hc)]
      simp
    · have hc' : c z < 0 := not_le.mp hc
      rw [hm, max_eq_left (by linarith)]
      have hK := (R.K_range _ (Real.rpow_nonneg hn γ)).1
      have hHl := hL (c z) hcN
      rw [abs_of_neg hc'] at hHl
      have hH : H (c z) ≤ L * -c z := (le_abs_self _).trans hHl
      have hin : 0 ≤ inner ℝ ((2 * -c z) • ((-1 : ℝ) • gc z)) (-gc z) := by
        rw [real_inner_smul_left, real_inner_smul_left, inner_neg_right,
          real_inner_self_eq_norm_sq]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -c z) (sq_nonneg ‖gc z‖)]
      have h2 : 0 ≤ K (n z ^ γ) * (cB - c z) * (-c z) ^ 2 :=
        mul_nonneg (mul_nonneg hK (by linarith)) (sq_nonneg _)
      have h3 : H (c z) * n z * (-c z) ^ 2 ≤ L * -c z * N * (-c z) ^ 2 := by
        have a1 : H (c z) * n z ≤ L * -c z * n z := mul_le_mul_of_nonneg_right hH hn
        have a2 : L * -c z * n z ≤ L * -c z * N :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hnN)
            (mul_nonneg hL0 (by linarith))
        exact mul_le_mul_of_nonneg_right (a1.trans a2) (sq_nonneg _)
      nlinarith [hin, h2, h3]
  have key := max_principle (lam := 3 * (N * L)) (κ := cB) (M := N + cB) hT' hTT
    (by positivity) hcB.le hcL hΦ hr' hg hug (aestronglyMeasurable_const.sub hc₀m) hu₀b
    (hc₀.mono fun x hx => by
      show cB - c₀ x ≤ cB
      linarith) hub heq hsign
  exact key.mono fun z hz => by linarith

end MaxC

end OMA.TG

end M_MaxC

section M_Apriori

/-!
TG-8 (part 3). A priori estimates for the cell density.

* `sol_p_le`: `p = n^γ ≤ p_H` a.e. on `Q_{T'}`.
* `sol_mass`: `∫_{Q_{T'}} n ≤ e^{λ T'} T ∫ n₀`.
* `sol_energy`: `(T - T') ∫_{Q_{T'}} n |∇p|² ≤ T p_H ∫ n₀ + T λ p_H ∫_{Q_T} n`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2003_10731
open scoped ENNReal NNReal ContDiff


section Prim

/-- Primitive vanishing at `0`. -/
noncomputable def prim (β : ℝ → ℝ) (a : ℝ) : ℝ := ∫ s in (0 : ℝ)..a, β s

theorem prim_continuous {β : ℝ → ℝ} (hc : Continuous β) : Continuous (prim β) :=
  continuous_primitive_zero hc

theorem prim_sub_le {β : ℝ → ℝ} (hm : Monotone β) (hc : Continuous β) (a y : ℝ) :
    prim β a - prim β y ≤ β a * (a - y) := primitive_sub_le hm hc a y

theorem prim_zero (β : ℝ → ℝ) : prim β 0 = 0 := intervalIntegral.integral_same

theorem prim_nonneg {β : ℝ → ℝ} (hm : Monotone β) (hc : Continuous β) (h0 : β 0 = 0) (a : ℝ) :
    0 ≤ prim β a := by
  have h := prim_sub_le hm hc 0 a
  rw [prim_zero, h0, zero_mul] at h
  linarith

theorem prim_le {β : ℝ → ℝ} (hm : Monotone β) (hc : Continuous β) (a : ℝ) :
    prim β a ≤ β a * a := by
  have h := prim_sub_le hm hc a 0
  rw [prim_zero, sub_zero, sub_zero] at h
  exact h

/-- `β(s) = ((s₊^γ - p_H)₊)²`. -/
noncomputable def pBeta (γ pH s : ℝ) : ℝ := (max ((max s 0) ^ γ - pH) 0) ^ 2

theorem pBeta_continuous {γ : ℝ} (hγ : 0 < γ) (pH : ℝ) : Continuous (pBeta γ pH) := by
  show Continuous fun s : ℝ => (max ((max s 0) ^ γ - pH) 0) ^ 2
  exact ((((Real.continuous_rpow_const hγ.le).comp (continuous_id.max continuous_const)).sub
    continuous_const).max continuous_const).pow 2

theorem pBeta_monotone {γ : ℝ} (hγ : 0 < γ) (pH : ℝ) : Monotone (pBeta γ pH) := fun s s' h => by
  have h1 : (max s 0) ^ γ ≤ (max s' 0) ^ γ :=
    Real.rpow_le_rpow (le_max_right _ _) (max_le_max h le_rfl) hγ.le
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right h1 pH) le_rfl) 2

theorem pBeta_of_nonneg {γ pH s : ℝ} (hs : 0 ≤ s) :
    pBeta γ pH s = (max (s ^ γ - pH) 0) ^ 2 := by
  show (max ((max s 0) ^ γ - pH) 0) ^ 2 = _
  rw [max_eq_left hs]

theorem pBeta_eq_zero {γ pH s : ℝ} (hs : 0 ≤ s) (h : s ^ γ ≤ pH) : pBeta γ pH s = 0 := by
  rw [pBeta_of_nonneg hs, max_eq_right (sub_nonpos.2 h)]
  norm_num

/-- `β(s) = s₊^γ`. -/
noncomputable def qBeta (γ s : ℝ) : ℝ := (max s 0) ^ γ

theorem qBeta_continuous {γ : ℝ} (hγ : 0 < γ) : Continuous (qBeta γ) := by
  show Continuous fun s : ℝ => (max s 0) ^ γ
  exact (Real.continuous_rpow_const hγ.le).comp (continuous_id.max continuous_const)

theorem qBeta_monotone {γ : ℝ} (hγ : 0 < γ) : Monotone (qBeta γ) := fun _ _ h =>
  Real.rpow_le_rpow (le_max_right _ _) (max_le_max h le_rfl) hγ.le

theorem qBeta_of_nonneg {γ s : ℝ} (hs : 0 ≤ s) : qBeta γ s = s ^ γ := by
  show (max s 0) ^ γ = _
  rw [max_eq_left hs]

theorem qBeta_zero {γ : ℝ} (hγ : 0 < γ) : qBeta γ 0 = 0 := by
  rw [qBeta_of_nonneg le_rfl, Real.zero_rpow hγ.ne']

theorem rpow_le_of_le_rpow_inv {γ pH a : ℝ} (hγ : 0 < γ) (hpH : 0 ≤ pH) (ha : 0 ≤ a)
    (h : a ≤ pH ^ (1 / γ)) : a ^ γ ≤ pH := by
  have h1 := Real.rpow_le_rpow ha h hγ.le
  rwa [← Real.rpow_mul hpH, one_div_mul_cancel hγ.ne', Real.rpow_one] at h1

end Prim

section Apriori

variable {d : ℕ}

variable {G : ℝ → ℝ → ℝ} {H K : ℝ → ℝ} {β pH pB cB γ T T' : ℝ} {n₀ c₀ : E d → ℝ}
  {n c : ST d → ℝ} {gp gc : ST d → E d}

/-- Common setup for the density equation. -/
theorem sol_n_setup (hγ : 1 < γ) (R : Reaction G H K β pH pB cB)
    (S : IsWeakSolution γ G H K cB T n₀ c₀ n c gp gc)
    (hc : ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ c z ∧ c z ≤ cB) :
    ∃ N : ℝ, 0 ≤ N
      ∧ (∀ᵐ z ∂(volume.restrict (Q d T)), |n z| ≤ N)
      ∧ (∀ᵐ z ∂(volume.restrict (Q d T)), |n z ^ γ| ≤ N)
      ∧ MemLp n 2 (volume.restrict (Q d T))
      ∧ MemLp (fun z => n z ^ γ) 2 (volume.restrict (Q d T))
      ∧ Integrable n (volume.restrict (Q d T))
      ∧ MemLp (fun z => n z • gp z) 2 (volume.restrict (Q d T))
      ∧ MemLp (fun z => G (n z ^ γ) (c z) * n z) 2 (volume.restrict (Q d T))
      ∧ Integrable (fun z => G (n z ^ γ) (c z) * n z) (volume.restrict (Q d T))
      ∧ (∀ φ : ST d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Iio T ×ˢ (univ : Set (E d)) →
        ∫ z in Q d T, (-(n z * dt φ z) + dx φ z (n z • gp z)
          - G (n z ^ γ) (c z) * n z * φ z) = ∫ x, n₀ x * φ (0, x)) := by
  obtain ⟨N, hN, bn, bp, bc, hnL, hpL, hcL, hnI⟩ := sol_basic (by linarith : (0 : ℝ) ≤ γ) S
  obtain ⟨CG, hCG⟩ := reaction_G_bound R N cB
  have mG : AEStronglyMeasurable (fun z => G (n z ^ γ) (c z)) (volume.restrict (Q d T)) :=
    R.G_smooth.continuous.comp_aestronglyMeasurable (hpL.1.prodMk S.c_meas)
  have bG : ∀ᵐ z ∂(volume.restrict (Q d T)), |G (n z ^ γ) (c z)| ≤ CG := by
    filter_upwards [bp, hc] with z hz hcz
    exact hCG _ _ hz (abs_le.mpr ⟨by linarith [R.cB_pos, hcz.1], hcz.2⟩)
  refine ⟨N, hN, bn, bp, hnL, hpL, hnI, memLp_bdd_smul S.gp_L2 hnL.1 bn,
    memLp_bdd_mul hnL mG bG,
    Integrable.bdd_mul (c := CG) hnI mG (bG.mono fun z hz => by rwa [Real.norm_eq_abs]),
    fun φ hφ hφc hφT => ?_⟩
  rw [← S.eq_n φ (contDiff_one_of_top hφ) hφc hφT]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  beta_reduce
  rw [dx_smul]
  ring

/-- `p ≤ p_H`. -/
theorem sol_p_le (hγ : 1 < γ) (R : Reaction G H K β pH pB cB)
    (S : IsWeakSolution γ G H K cB T n₀ c₀ n c gp gc)
    (hn₀m : AEStronglyMeasurable n₀ volume) (hn₀ : ∀ᵐ x, 0 ≤ n₀ x ∧ n₀ x ≤ pH ^ (1 / γ))
    (hc : ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ c z ∧ c z ≤ cB)
    (hT' : 0 ≤ T') (hTT : T' < T) :
    ∀ᵐ z ∂(volume.restrict (Q d T')), n z ^ γ ≤ pH := by
  obtain ⟨N, hN, bn, bp, hnL, hpL, hnI, hΦ, hr, hrI, heq⟩ := sol_n_setup hγ R S hc
  have hγ0 : 0 < γ := by linarith
  have hpH := R.pH_pos
  obtain ⟨hw, hgw, hwg⟩ := posPart_sq_grad hpH.le hpL S.gp_L2 S.gp_grad bp
  have hβc := pBeta_continuous hγ0 pH
  have hβm := pBeta_monotone hγ0 pH
  have hβ0 : pBeta γ pH 0 = 0 := pBeta_eq_zero le_rfl (by
    rw [Real.zero_rpow hγ0.ne']
    exact hpH.le)
  have hM0 : 0 ≤ pH ^ (1 / γ) := Real.rpow_nonneg hpH.le _
  have hn₀p : ∀ᵐ x, n₀ x ^ γ ≤ pH := hn₀.mono fun x hx =>
    rpow_le_of_le_rpow_inv hγ0 hpH.le hx.1 hx.2
  have hconv : ∀ᵐ z ∂(volume.restrict (Q d T)), ∀ y : ℝ,
      prim (pBeta γ pH) (n z) - prim (pBeta γ pH) y
        ≤ (max (n z ^ γ - pH) 0) ^ 2 * (n z - y) := by
    filter_upwards [S.n_nonneg] with z hn y
    have h := prim_sub_le hβm hβc (n z) y
    rwa [pBeta_of_nonneg hn] at h
  have hBi : Integrable (fun z => prim (pBeta γ pH) (n z)) (volume.restrict (Q d T)) :=
    integrable_of_bilin_bound (C := 1) ((prim_continuous hβc).comp_aestronglyMeasurable hnL.1)
      hw hnL (by
        filter_upwards [S.n_nonneg] with z hn
        have h1 := prim_le hβm hβc (n z)
        rw [pBeta_of_nonneg hn] at h1
        rw [one_mul, abs_of_nonneg (prim_nonneg hβm hβc hβ0 _),
          Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hn]
        exact h1)
  have hB0z : ∀ᵐ x, prim (pBeta γ pH) (n₀ x) = 0 := by
    filter_upwards [hn₀, hn₀p] with x hx hxp
    have h1 := prim_le hβm hβc (n₀ x)
    rw [pBeta_eq_zero hx.1 hxp, zero_mul] at h1
    exact le_antisymm h1 (prim_nonneg hβm hβc hβ0 _)
  have hB0i : Integrable (fun x => prim (pBeta γ pH) (n₀ x)) volume :=
    (integrable_zero _ _ _).congr (hB0z.mono fun x hx => hx.symm)
  have e0 : ∫ x, prim (pBeta γ pH) (n₀ x) = 0 := integral_eq_zero_of_ae hB0z
  obtain ⟨iP, hP⟩ := entropy_cutoff (lam := 0) hT' hTT le_rfl hnL hΦ hr hw hgw hwg hn₀m
    (M := N + pH ^ (1 / γ))
    (hn₀.mono fun x hx => abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (bn.mono fun z hz => by linarith) (prim_continuous hβc) hconv heq hBi
    (Eventually.of_forall fun x => prim_nonneg hβm hβc hβ0 _) hB0i
  rw [e0, mul_zero] at hP
  have hQ := measurableSet_Q (d := d) T
  have hQ' := measurableSet_Q (d := d) T'
  have hsub : Q d T' ⊆ Q d T := Q_subset hTT.le
  have key : ∀ᵐ z ∂(volume.restrict (Q d T)),
      0 ≤ -deriv (tgTau 0 T T') z.1 * prim (pBeta γ pH) (n z) ∧
      0 ≤ inner ℝ ((2 * max (n z ^ γ - pH) 0) • gp z) (n z • gp z) ∧
      0 ≤ -(G (n z ^ γ) (c z) * n z * (max (n z ^ γ - pH) 0) ^ 2) := by
    filter_upwards [S.n_nonneg, hc, ae_restrict_mem hQ] with z hn hcz hzQ
    have d1 := deriv_tgTau_add_nonpos (lam := 0) hTT (mem_Q.1 hzQ).1.le (mem_Q.1 hzQ).2.le
    rw [zero_mul, add_zero] at d1
    refine ⟨mul_nonneg (neg_nonneg.2 d1) (prim_nonneg hβm hβc hβ0 _), ?_, ?_⟩
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_nonneg (mul_nonneg zero_le_two (le_max_right _ _))
        (mul_nonneg hn (sq_nonneg _))
    · by_cases hp : n z ^ γ ≤ pH
      · rw [max_eq_right (sub_nonpos.2 hp)]
        simp
      · have hG := reaction_G_neg R (not_le.mp hp) hcz.1 hcz.2
        have h1 : G (n z ^ γ) (c z) * n z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hG.le hn
        have h2 := mul_nonneg (neg_nonneg.2 h1) (sq_nonneg (max (n z ^ γ - pH) 0))
        linarith
  have hPnn : ∀ᵐ z ∂(volume.restrict (Q d T)),
      0 ≤ -deriv (tgTau 0 T T') z.1 * prim (pBeta γ pH) (n z)
        + tgTau 0 T T' z.1 * (inner ℝ ((2 * max (n z ^ γ - pH) 0) • gp z) (n z • gp z)
          - G (n z ^ γ) (c z) * n z * (max (n z ^ γ - pH) 0) ^ 2) := by
    filter_upwards [key] with z hz
    have τ0 := tgTau_nonneg hTT 0 z.1
    have h3 := mul_nonneg τ0 (add_nonneg hz.2.1 hz.2.2)
    linarith [hz.1]
  have hP0 := (integral_eq_zero_iff_of_nonneg_ae hPnn iP).1
    (le_antisymm hP (integral_nonneg_of_ae hPnn))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hP0,
    ae_restrict_of_ae_restrict_of_subset hsub key,
    ae_restrict_of_ae_restrict_of_subset hsub S.n_nonneg,
    ae_restrict_of_ae_restrict_of_subset hsub hc, ae_restrict_mem hQ'] with z h1 h2 hn hcz hz
  by_contra hcon
  have hp : pH < n z ^ γ := not_le.mp hcon
  have hG := reaction_G_neg R hp hcz.1 hcz.2
  have hnpos : 0 < n z := by
    rcases hn.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow hγ0.ne'] at hp
      linarith
    · exact h
  have hm : 0 < max (n z ^ γ - pH) 0 := lt_max_of_lt_left (by linarith)
  have τpos : 0 < tgTau 0 T T' z.1 := by
    have h := tgTau_ge (lam := 0) hTT (mem_Q.1 hz).1.le (mem_Q.1 hz).2.le
    rw [zero_mul, neg_zero, Real.exp_zero, one_mul] at h
    linarith
  have t3 : 0 < -(G (n z ^ γ) (c z) * n z) * (max (n z ^ γ - pH) 0) ^ 2 :=
    mul_pos (neg_pos.2 (mul_neg_of_neg_of_pos hG hnpos)) (pow_pos hm 2)
  have h1' : -deriv (tgTau 0 T T') z.1 * prim (pBeta γ pH) (n z)
      + tgTau 0 T T' z.1 * (inner ℝ ((2 * max (n z ^ γ - pH) 0) • gp z) (n z • gp z)
        - G (n z ^ γ) (c z) * n z * (max (n z ^ γ - pH) 0) ^ 2) = 0 := h1
  have a1 := mul_nonneg τpos.le h2.2.1
  have a2 := mul_pos τpos t3
  linarith [h2.1]

/-- Mass bound. -/
theorem sol_mass (hγ : 1 < γ) (R : Reaction G H K β pH pB cB)
    (S : IsWeakSolution γ G H K cB T n₀ c₀ n c gp gc)
    (hn₀m : AEStronglyMeasurable n₀ volume) (hn₀ : ∀ᵐ x, 0 ≤ n₀ x ∧ n₀ x ≤ pH ^ (1 / γ))
    (hn₀i : Integrable n₀ volume)
    (hc : ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ c z ∧ c z ≤ cB)
    (hT' : 0 ≤ T') (hTT : T' < T) :
    ∫ z in Q d T', n z ≤ Real.exp (max (G 0 cB) 0 * T') * (T * ∫ x, n₀ x) := by
  obtain ⟨N, hN, bn, bp, hnL, hpL, hnI, hΦ, hr, hrI, heq⟩ := sol_n_setup hγ R S hc
  have hQ := measurableSet_Q (d := d) T
  have hQ' := measurableSet_Q (d := d) T'
  have hsub : Q d T' ⊆ Q d T := Q_subset hTT.le
  have hT : 0 < T := lt_of_le_of_lt hT' hTT
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = max (G 0 cB) 0 := ⟨_, rfl⟩
  rw [← hlamdef]
  have hlam : 0 ≤ lam := by
    rw [hlamdef]
    exact le_max_right _ _
  have hGlam : G 0 cB ≤ lam := by
    rw [hlamdef]
    exact le_max_left _ _
  obtain ⟨hτs, hτ0, hτz, hτT, hτ00⟩ := tgTau_props hT' hTT hlam
  have hdnp : ∀ t, 0 ≤ t → t ≤ T → deriv (tgTau lam T T') t + lam * tgTau lam T T' t ≤ 0 :=
    fun t h0 ht => deriv_tgTau_add_nonpos hTT h0 ht
  have hdeq : ∀ t, 0 ≤ t → t < T' →
      deriv (tgTau lam T T') t + lam * tgTau lam T T' t = -Real.exp (-(lam * t)) :=
    fun t h0 ht => deriv_tgTau_add_eq hTT h0 ht
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ → ℝ, τ = tgTau lam T T' := ⟨_, rfl⟩
  rw [← hτdef] at hτs hτ0 hτz hτT hτ00 hdnp hdeq
  have hτ1 := contDiff_one_of_top hτs
  have cτ : Continuous (fun z : ST d => τ z.1) := hτs.continuous.comp continuous_fst
  have cdτ : Continuous (fun z : ST d => deriv τ z.1) :=
    (hτ1.continuous_deriv le_rfl).comp continuous_fst
  obtain ⟨D1, hD1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hτ1.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) T))
  have bτ : ∀ᵐ z ∂(volume.restrict (Q d T)), ‖τ z.1‖ ≤ T :=
    (ae_restrict_iff' hQ).mpr (Eventually.of_forall fun z hz => by
      rw [Real.norm_of_nonneg (hτ0 _)]
      exact hτT _ (mem_Q.1 hz).1.le)
  have bdτ : ∀ᵐ z ∂(volume.restrict (Q d T)), ‖-deriv τ z.1‖ ≤ D1 :=
    (ae_restrict_iff' hQ).mpr (Eventually.of_forall fun z hz => by
      rw [norm_neg]
      exact hD1 _ ⟨(mem_Q.1 hz).1.le, (mem_Q.1 hz).2.le⟩)
  have iP : Integrable (fun z => -deriv τ z.1 * n z - τ z.1 * (G (n z ^ γ) (c z) * n z))
      (volume.restrict (Q d T)) :=
    (Integrable.bdd_mul (c := D1) hnI cdτ.neg.aestronglyMeasurable bdτ).sub
      (Integrable.bdd_mul (c := T) hrI cτ.aestronglyMeasurable bτ)
  have ha : MemLp (fun z => τ z.1 * n z) 2 (volume.restrict (Q d T)) :=
    memLp_bdd_mul hnL cτ.aestronglyMeasurable (C := T) (bτ.mono fun z hz => by
      rwa [Real.norm_eq_abs] at hz)
  have main : ∫ z in Q d T, (-deriv τ z.1 * n z - τ z.1 * (G (n z ^ γ) (c z) * n z))
      ≤ T * ∫ x, n₀ x := by
    refine integral_le_of_xcut_cross iP ha S.gp_L2 fun k => ?_
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨χ, hχdef⟩ : ∃ χ : E d → ℝ, χ = xcut d ((k : ℝ) + 1) := ⟨_, rfl⟩
    rw [← hχdef]
    have hχs : ContDiff ℝ ∞ χ := by
      rw [hχdef]
      exact xcut_contDiff _
    have hχ1 := contDiff_one_of_top hχs
    have hχ0 : ∀ x, 0 ≤ χ x := fun x => by
      rw [hχdef]
      exact xcut_nonneg _ _
    have hχle : ∀ x, χ x ≤ 1 := fun x => by
      rw [hχdef]
      exact xcut_le_one _ _
    have hχz : ∀ x : E d, 2 * ((k : ℝ) + 1) < ‖x‖ → χ x = 0 := fun x hx => by
      rw [hχdef]
      exact xcut_eq_zero hk hx.le
    have hφs := prodTest_contDiff hτs hχs
    have hφc := prodTest_hasCompactSupport hτz hχz
    have hφT : tsupport (prodTest τ χ) ⊆ Iio T ×ˢ (univ : Set (E d)) :=
      prodTest_tsupport_subset (b := (T + T') / 2) (by linarith) fun t ht =>
        hτz t fun hmem => by linarith [hmem.2]
    have h := heq _ hφs hφc hφT
    have e1 : ∫ z in Q d T, (χ z.2 * (-deriv τ z.1 * n z - τ z.1 * (G (n z ^ γ) (c z) * n z))
        + τ z.1 * n z * fderiv ℝ χ z.2 (gp z))
        = ∫ z in Q d T, (-(n z * dt (prodTest τ χ) z) + dx (prodTest τ χ) z (n z • gp z)
          - G (n z ^ γ) (c z) * n z * prodTest τ χ z) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      beta_reduce
      rw [dt_prodTest hτ1 hχ1, dx_prodTest hτ1 hχ1, map_smul, smul_eq_mul]
      show _ = -(n z * (deriv τ z.1 * χ z.2)) + τ z.1 * (n z * fderiv ℝ χ z.2 (gp z))
        - G (n z ^ γ) (c z) * n z * (τ z.1 * χ z.2)
      ring
    have e2 : ∫ x, n₀ x * prodTest τ χ (0, x) = T * ∫ x, n₀ x * χ x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show n₀ x * (τ 0 * χ x) = T * (n₀ x * χ x)
      rw [hτ00]
      ring
    refine (e1.trans (h.trans e2)).le.trans (mul_le_mul_of_nonneg_left ?_ hT.le)
    refine integral_mono_ae ?_ hn₀i (hn₀.mono fun x hx => ?_)
    · exact hn₀i.mono' (hn₀m.mul hχs.continuous.aestronglyMeasurable) (hn₀.mono fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg hx.1 (hχ0 x))]
        exact mul_le_of_le_one_right hx.1 (hχle x))
    · exact mul_le_of_le_one_right hx.1 (hχle x)
  have Pnn : ∀ᵐ z ∂(volume.restrict (Q d T)),
      0 ≤ -deriv τ z.1 * n z - τ z.1 * (G (n z ^ γ) (c z) * n z) := by
    filter_upwards [S.n_nonneg, hc, ae_restrict_mem hQ] with z hn hcz hzQ
    have d1 := hdnp z.1 (mem_Q.1 hzQ).1.le (mem_Q.1 hzQ).2.le
    have hG := (reaction_G_le R (Real.rpow_nonneg hn γ) hcz.1 hcz.2).trans hGlam
    have a1 : 0 ≤ (-(deriv τ z.1 + lam * τ z.1)) * n z := mul_nonneg (neg_nonneg.2 d1) hn
    have a2 : 0 ≤ τ z.1 * ((lam - G (n z ^ γ) (c z)) * n z) :=
      mul_nonneg (hτ0 _) (mul_nonneg (sub_nonneg.2 hG) hn)
    linarith
  have Pge : ∀ᵐ z ∂(volume.restrict (Q d T')), Real.exp (-(lam * T')) * n z
      ≤ -deriv τ z.1 * n z - τ z.1 * (G (n z ^ γ) (c z) * n z) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub S.n_nonneg,
      ae_restrict_of_ae_restrict_of_subset hsub hc, ae_restrict_mem hQ'] with z hn hcz hz
    have d2 := hdeq z.1 (mem_Q.1 hz).1.le (mem_Q.1 hz).2
    have hG := (reaction_G_le R (Real.rpow_nonneg hn γ) hcz.1 hcz.2).trans hGlam
    have ex : Real.exp (-(lam * T')) ≤ Real.exp (-(lam * z.1)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (mem_Q.1 hz).2.le hlam))
    have a0 := mul_le_mul_of_nonneg_right ex hn
    have a2 : 0 ≤ τ z.1 * ((lam - G (n z ^ γ) (c z)) * n z) :=
      mul_nonneg (hτ0 _) (mul_nonneg (sub_nonneg.2 hG) hn)
    have e : -deriv τ z.1 = Real.exp (-(lam * z.1)) + lam * τ z.1 := by linarith
    rw [e]
    linarith
  have iP' := iP.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hnI' : Integrable n (volume.restrict (Q d T')) :=
    hnI.mono_measure (Measure.restrict_mono hsub le_rfl)
  have s1 : ∫ z in Q d T', Real.exp (-(lam * T')) * n z
      ≤ ∫ z in Q d T', (-deriv τ z.1 * n z - τ z.1 * (G (n z ^ γ) (c z) * n z)) :=
    integral_mono_ae (hnI'.const_mul _) iP' Pge
  have s2 : ∫ z in Q d T', (-deriv τ z.1 * n z - τ z.1 * (G (n z ^ γ) (c z) * n z))
      ≤ ∫ z in Q d T, (-deriv τ z.1 * n z - τ z.1 * (G (n z ^ γ) (c z) * n z)) :=
    setIntegral_mono_set iP Pnn hsub.eventuallyLE
  rw [integral_const_mul] at s1
  have hexp : Real.exp (lam * T') * Real.exp (-(lam * T')) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc ∫ z in Q d T', n z
      = Real.exp (lam * T') * (Real.exp (-(lam * T')) * ∫ z in Q d T', n z) := by
        rw [← mul_assoc, hexp, one_mul]
    _ ≤ Real.exp (lam * T') * (T * ∫ x, n₀ x) :=
        mul_le_mul_of_nonneg_left (s1.trans (s2.trans main)) (Real.exp_pos _).le

/-- Energy bound. -/
theorem sol_energy (hγ : 1 < γ) (R : Reaction G H K β pH pB cB)
    (S : IsWeakSolution γ G H K cB T n₀ c₀ n c gp gc)
    (hn₀m : AEStronglyMeasurable n₀ volume) (hn₀ : ∀ᵐ x, 0 ≤ n₀ x ∧ n₀ x ≤ pH ^ (1 / γ))
    (hn₀i : Integrable n₀ volume)
    (hc : ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ c z ∧ c z ≤ cB)
    (hp : ∀ᵐ z ∂(volume.restrict (Q d T)), n z ^ γ ≤ pH)
    (hT' : 0 ≤ T') (hTT : T' < T) :
    (T - T') * ∫ z in Q d T', n z * ‖gp z‖ ^ 2
      ≤ T * (pH * ∫ x, n₀ x) + T * (max (G 0 cB) 0 * pH) * ∫ z in Q d T, n z := by
  obtain ⟨N, hN, bn, bp, hnL, hpL, hnI, hΦ, hr, hrI, heq⟩ := sol_n_setup hγ R S hc
  have hγ0 : 0 < γ := by linarith
  have hpH := R.pH_pos
  have hQ := measurableSet_Q (d := d) T
  have hQ' := measurableSet_Q (d := d) T'
  have hsub : Q d T' ⊆ Q d T := Q_subset hTT.le
  have hT : 0 < T := lt_of_le_of_lt hT' hTT
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = max (G 0 cB) 0 := ⟨_, rfl⟩
  rw [← hlamdef]
  have hlam : 0 ≤ lam := by
    rw [hlamdef]
    exact le_max_right _ _
  have hGlam : G 0 cB ≤ lam := by
    rw [hlamdef]
    exact le_max_left _ _
  have hβc := qBeta_continuous hγ0
  have hβm := qBeta_monotone hγ0
  have hβ0 := qBeta_zero hγ0
  have hM0 : 0 ≤ pH ^ (1 / γ) := Real.rpow_nonneg hpH.le _
  have hn₀p : ∀ᵐ x, n₀ x ^ γ ≤ pH := hn₀.mono fun x hx =>
    rpow_le_of_le_rpow_inv hγ0 hpH.le hx.1 hx.2
  have hconv : ∀ᵐ z ∂(volume.restrict (Q d T)), ∀ y : ℝ,
      prim (qBeta γ) (n z) - prim (qBeta γ) y ≤ n z ^ γ * (n z - y) := by
    filter_upwards [S.n_nonneg] with z hn y
    have h := prim_sub_le hβm hβc (n z) y
    rwa [qBeta_of_nonneg hn] at h
  have hBi : Integrable (fun z => prim (qBeta γ) (n z)) (volume.restrict (Q d T)) :=
    integrable_of_bilin_bound (C := 1) ((prim_continuous hβc).comp_aestronglyMeasurable hnL.1)
      hpL hnL (by
        filter_upwards [S.n_nonneg] with z hn
        have h1 := prim_le hβm hβc (n z)
        rw [qBeta_of_nonneg hn] at h1
        rw [one_mul, abs_of_nonneg (prim_nonneg hβm hβc hβ0 _),
          Real.norm_of_nonneg (Real.rpow_nonneg hn γ), Real.norm_of_nonneg hn]
        exact h1)
  have hB0b : ∀ᵐ x, prim (qBeta γ) (n₀ x) ≤ pH * n₀ x := by
    filter_upwards [hn₀, hn₀p] with x hx hxp
    have h1 := prim_le hβm hβc (n₀ x)
    rw [qBeta_of_nonneg hx.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hxp hx.1)
  have hB0i : Integrable (fun x => prim (qBeta γ) (n₀ x)) volume :=
    (hn₀i.const_mul pH).mono' ((prim_continuous hβc).comp_aestronglyMeasurable hn₀m)
      (hB0b.mono fun x hx => by
        rw [Real.norm_of_nonneg (prim_nonneg hβm hβc hβ0 _)]
        exact hx)
  have e0 : ∫ x, prim (qBeta γ) (n₀ x) ≤ pH * ∫ x, n₀ x := by
    rw [← integral_const_mul]
    exact integral_mono_ae hB0i (hn₀i.const_mul pH) hB0b
  obtain ⟨iP, hP⟩ := entropy_cutoff (lam := 0) hT' hTT le_rfl hnL hΦ hr hpL S.gp_L2 S.gp_grad
    hn₀m (M := N + pH ^ (1 / γ))
    (hn₀.mono fun x hx => abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (bn.mono fun z hz => by linarith) (prim_continuous hβc) hconv heq hBi
    (Eventually.of_forall fun x => prim_nonneg hβm hβc hβ0 _) hB0i
  obtain ⟨hτs, hτ0, hτz, hτT, hτ00⟩ := tgTau_props hT' hTT (le_refl (0 : ℝ))
  have cτ : Continuous (fun z : ST d => tgTau 0 T T' z.1) := hτs.continuous.comp continuous_fst
  have bτ : ∀ᵐ z ∂(volume.restrict (Q d T)), ‖tgTau 0 T T' z.1‖ ≤ T :=
    (ae_restrict_iff' hQ).mpr (Eventually.of_forall fun z hz => by
      rw [Real.norm_of_nonneg (hτ0 _)]
      exact hτT _ (mem_Q.1 hz).1.le)
  have iJ : Integrable (fun z => n z * ‖gp z‖ ^ 2) (volume.restrict (Q d T)) :=
    Integrable.bdd_mul (c := N) ((memLp_two_iff_integrable_sq_norm S.gp_L2.1).1 S.gp_L2)
      hnL.1 (bn.mono fun z hz => by rwa [Real.norm_eq_abs])
  have iτJ : Integrable (fun z => tgTau 0 T T' z.1 * (n z * ‖gp z‖ ^ 2))
      (volume.restrict (Q d T)) :=
    Integrable.bdd_mul (c := T) iJ cτ.aestronglyMeasurable bτ
  have low : ∀ᵐ z ∂(volume.restrict (Q d T)),
      tgTau 0 T T' z.1 * (n z * ‖gp z‖ ^ 2) - T * (lam * pH) * n z
        ≤ -deriv (tgTau 0 T T') z.1 * prim (qBeta γ) (n z)
          + tgTau 0 T T' z.1 * (inner ℝ (gp z) (n z • gp z)
            - G (n z ^ γ) (c z) * n z * n z ^ γ) := by
    filter_upwards [S.n_nonneg, hc, hp, ae_restrict_mem hQ] with z hn hcz hpz hzQ
    have d1 := deriv_tgTau_add_nonpos (lam := 0) hTT (mem_Q.1 hzQ).1.le (mem_Q.1 hzQ).2.le
    rw [zero_mul, add_zero] at d1
    have t1 := mul_nonneg (neg_nonneg.2 d1) (prim_nonneg hβm hβc hβ0 (n z))
    have τ0 := hτ0 z.1
    have τT := hτT z.1 (mem_Q.1 hzQ).1.le
    have hG := (reaction_G_le R (Real.rpow_nonneg hn γ) hcz.1 hcz.2).trans hGlam
    have p0 := Real.rpow_nonneg hn γ
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have b1 : G (n z ^ γ) (c z) * n z * n z ^ γ ≤ lam * pH * n z := by
      have c1 : G (n z ^ γ) (c z) * (n z * n z ^ γ) ≤ lam * (n z * n z ^ γ) :=
        mul_le_mul_of_nonneg_right hG (mul_nonneg hn p0)
      have c2 : lam * (n z * n z ^ γ) ≤ lam * (n z * pH) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpz hn) hlam
      linarith
    have b2 : tgTau 0 T T' z.1 * (G (n z ^ γ) (c z) * n z * n z ^ γ)
        ≤ T * (lam * pH * n z) :=
      (mul_le_mul_of_nonneg_left b1 τ0).trans
        (mul_le_mul_of_nonneg_right τT (mul_nonneg (mul_nonneg hlam hpH.le) hn))
    linarith
  have s1 : ∫ z in Q d T, (tgTau 0 T T' z.1 * (n z * ‖gp z‖ ^ 2) - T * (lam * pH) * n z)
      ≤ T * (pH * ∫ x, n₀ x) :=
    (integral_mono_ae (iτJ.sub (hnI.const_mul _)) iP low).trans
      (hP.trans (mul_le_mul_of_nonneg_left e0 hT.le))
  rw [integral_sub iτJ (hnI.const_mul _), integral_const_mul] at s1
  have s2 : ∫ z in Q d T', (T - T') * (n z * ‖gp z‖ ^ 2)
      ≤ ∫ z in Q d T', tgTau 0 T T' z.1 * (n z * ‖gp z‖ ^ 2) :=
    integral_mono_ae ((iJ.mono_measure (Measure.restrict_mono hsub le_rfl)).const_mul _)
      (iτJ.mono_measure (Measure.restrict_mono hsub le_rfl)) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub S.n_nonneg,
          ae_restrict_mem hQ'] with z hn hz
        have h := tgTau_ge (lam := 0) hTT (mem_Q.1 hz).1.le (mem_Q.1 hz).2.le
        rw [zero_mul, neg_zero, Real.exp_zero, one_mul] at h
        exact mul_le_mul_of_nonneg_right h (mul_nonneg hn (sq_nonneg _)))
  have s3 : ∫ z in Q d T', tgTau 0 T T' z.1 * (n z * ‖gp z‖ ^ 2)
      ≤ ∫ z in Q d T, tgTau 0 T T' z.1 * (n z * ‖gp z‖ ^ 2) :=
    setIntegral_mono_set iτJ (by
      filter_upwards [S.n_nonneg] with z hn
      exact mul_nonneg (hτ0 _) (mul_nonneg hn (sq_nonneg _))) hsub.eventuallyLE
  rw [integral_const_mul] at s2
  linarith

end Apriori

end OMA.TG

end M_Apriori

section M_WeakCompact

/-!
TG-9. Weak sequential compactness in `L²` and the weak/strong limit tools.

* `exists_weak_subseq`: an `L²`-bounded sequence has a weakly convergent subsequence.
* `tendsto_integral_mul_of_L1`: `L¹` convergence tested against a bounded function.
* `tendsto_integral_mul_weak_L1`: (bounded, weakly convergent) × (`L¹`-convergent).
* `ae_eq_of_weak_of_L1`: a weak `L²` limit and an `L¹` limit coincide.
* `ae_le_one_of_weak`: upper bounds tending to `1` pass to the weak limit.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal


section WeakCompact

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Weak convergence in `L²` of real functions, tested against `L²` functions. -/
def WeakConv (μ : Measure X) (u : ℕ → X → ℝ) (uL : X → ℝ) : Prop :=
  ∀ ψ : X → ℝ, MemLp ψ 2 μ →
    Tendsto (fun k => ∫ x, u k x * ψ x ∂μ) atTop (𝓝 (∫ x, uL x * ψ x ∂μ))

theorem WeakConv.comp {u : ℕ → X → ℝ} {uL : X → ℝ} (h : WeakConv μ u uL) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : WeakConv μ (fun k => u (φ k)) uL :=
  fun ψ hψ => (h ψ hψ).comp hφ.tendsto_atTop

theorem real_inner_mul (a b : ℝ) : inner ℝ a b = a * b := by
  simp [mul_comm]

/-- **Weak sequential compactness of bounded sets of `L²`.** -/
theorem exists_weak_subseq [IsSeparable μ] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
    {f : ℕ → X → F} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ k, MemLp (f k) 2 μ)
    (hb : ∀ k, eLpNorm (f k) 2 μ ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (g : X → F), StrictMono φ ∧ MemLp g 2 μ ∧
      ∀ ψ : X → F, MemLp ψ 2 μ →
        Tendsto (fun k => ∫ x, inner ℝ (f (φ k) x) (ψ x) ∂μ) atTop
          (𝓝 (∫ x, inner ℝ (g x) (ψ x) ∂μ)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨u, hudef⟩ : ∃ u : ℕ → Lp F 2 μ, u = fun k => (hf k).toLp (f k) := ⟨_, rfl⟩
  have hu : ∀ k, ‖u k‖ ≤ C := fun k => by
    rw [hudef]
    show ‖(hf k).toLp (f k)‖ ≤ C
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hC (hb k)
  obtain ⟨y, hydef⟩ : ∃ y : ℕ → WeakDual ℝ (Lp F 2 μ), y = fun k =>
      StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (Lp F 2 μ) (u k)) := ⟨_, rfl⟩
  have hy : ∀ k, y k ∈ WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual ℝ (Lp F 2 μ)) C := fun k => by
    rw [hydef]
    have h1 : ‖InnerProductSpace.toDual ℝ (Lp F 2 μ) (u k)‖ ≤ C := by
      rw [LinearIsometryEquiv.norm_map]
      exact hu k
    exact (mem_closedBall_zero_iff (E := StrongDual ℝ (Lp F 2 μ))).2 h1
  obtain ⟨a, -, φ, hφ, ha⟩ := WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := Lp F 2 μ) 0 C hy
  obtain ⟨gL, hgLdef⟩ : ∃ gL : Lp F 2 μ,
      gL = (InnerProductSpace.toDual ℝ (Lp F 2 μ)).symm (WeakDual.toStrongDual a) := ⟨_, rfl⟩
  refine ⟨φ, gL, hφ, Lp.memLp gL, fun ψ hψ => ?_⟩
  have h1 := ((WeakDual.eval_continuous (hψ.toLp ψ)).tendsto a).comp ha
  have e1 : ∀ k, (y (φ k)) (hψ.toLp ψ) = ∫ x, inner ℝ (f (φ k) x) (ψ x) ∂μ := fun k => by
    rw [hydef, hudef]
    show inner ℝ ((hf (φ k)).toLp (f (φ k))) (hψ.toLp ψ) = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hf (φ k)).coeFn_toLp, hψ.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have e2 : a (hψ.toLp ψ) = ∫ x, inner ℝ (gL x) (ψ x) ∂μ := by
    have e3 : a (hψ.toLp ψ) = inner ℝ gL (hψ.toLp ψ) := by
      rw [hgLdef, InnerProductSpace.toDual_symm_apply]
      rfl
    rw [e3, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ.coeFn_toLp] with x h2
    rw [h2]
  rw [← e2]
  exact h1.congr fun k => e1 k

/-- Scalar version. -/
theorem exists_weak_subseq_real [IsSeparable μ] {f : ℕ → X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ k, MemLp (f k) 2 μ) (hb : ∀ k, eLpNorm (f k) 2 μ ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (g : X → ℝ), StrictMono φ ∧ MemLp g 2 μ ∧
      WeakConv μ (fun k => f (φ k)) g := by
  obtain ⟨φ, g, hφ, hg, h⟩ := exists_weak_subseq hC hf hb
  refine ⟨φ, g, hφ, hg, fun ψ hψ => ?_⟩
  have h1 := h ψ hψ
  simp only [real_inner_mul] at h1
  exact h1

theorem integrable_mul_bdd {f ψ : X → ℝ} {C : ℝ} (hf : Integrable f μ)
    (hψ : AEStronglyMeasurable ψ μ) (hb : ∀ᵐ x ∂μ, |ψ x| ≤ C) :
    Integrable (fun x => f x * ψ x) μ :=
  (Integrable.bdd_mul (c := C) hf hψ (hb.mono fun x hx => by rwa [Real.norm_eq_abs])).congr
    (Eventually.of_forall fun x => mul_comm _ _)

theorem abs_integral_mul_le {g ψ : X → ℝ} {C : ℝ} (hg : Integrable g μ)
    (hψ : AEStronglyMeasurable ψ μ) (hb : ∀ᵐ x ∂μ, |ψ x| ≤ C) :
    |∫ x, g x * ψ x ∂μ| ≤ C * (eLpNorm g 1 μ).toReal := by
  have e : (eLpNorm g 1 μ).toReal = ∫ x, ‖g x‖ ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hg.1]
  rw [e, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae (integrable_mul_bdd hg hψ hb).abs
    (hg.norm.const_mul C) (hb.mono fun x hx => ?_))
  show |g x * ψ x| ≤ C * ‖g x‖
  rw [abs_mul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem tendsto_toReal_mul_zero {b : ℕ → ℝ≥0∞} (C : ℝ) (h : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun k => C * (b k).toReal) atTop (𝓝 0) := by
  have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul C
  simpa using h1

/-- `L¹` convergence tested against a bounded function. -/
theorem tendsto_integral_mul_of_L1 {f : ℕ → X → ℝ} {fL ψ : X → ℝ} {C : ℝ}
    (hf : ∀ k, Integrable (f k) μ) (hfL : Integrable fL μ)
    (hψ : AEStronglyMeasurable ψ μ) (hb : ∀ᵐ x ∂μ, |ψ x| ≤ C)
    (h : Tendsto (fun k => eLpNorm (fun x => f k x - fL x) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, f k x * ψ x ∂μ) atTop (𝓝 (∫ x, fL x * ψ x ∂μ)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
    (tendsto_toReal_mul_zero C h))
  rw [Real.dist_eq, ← integral_sub (integrable_mul_bdd (hf k) hψ hb)
    (integrable_mul_bdd hfL hψ hb)]
  have e : ∫ x, (f k x * ψ x - fL x * ψ x) ∂μ = ∫ x, (f k x - fL x) * ψ x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [e]
  exact abs_integral_mul_le ((hf k).sub hfL) hψ hb

/-- (bounded, weakly convergent) × (`L¹`-convergent). -/
theorem tendsto_integral_mul_weak_L1 {u : ℕ → X → ℝ} {uL : X → ℝ} {f : ℕ → X → ℝ}
    {fL : X → ℝ} {M : ℝ} (hu : ∀ k, MemLp (u k) 2 μ) (hub : ∀ k, ∀ᵐ x ∂μ, |u k x| ≤ M)
    (hw : WeakConv μ u uL) (hf : ∀ k, MemLp (f k) 2 μ) (hfL : MemLp fL 2 μ)
    (hfi : ∀ k, Integrable (fun x => f k x - fL x) μ)
    (h : Tendsto (fun k => eLpNorm (fun x => f k x - fL x) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, u k x * f k x ∂μ) atTop (𝓝 (∫ x, uL x * fL x ∂μ)) := by
  have i2 : ∀ {a b : X → ℝ}, MemLp a 2 μ → MemLp b 2 μ → Integrable (fun x => a x * b x) μ :=
    fun ha hb => integrable_of_bilin_bound (C := 1) (ha.1.mul hb.1) ha hb
      (Eventually.of_forall fun x => by
        rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs])
  have h0 : Tendsto (fun k => ∫ x, u k x * f k x ∂μ - ∫ x, u k x * fL x ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) (tendsto_toReal_mul_zero M h)
    rw [Real.norm_eq_abs, ← integral_sub (i2 (hu k) (hf k)) (i2 (hu k) hfL)]
    have e : ∫ x, (u k x * f k x - u k x * fL x) ∂μ = ∫ x, (f k x - fL x) * u k x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e]
    exact abs_integral_mul_le (hfi k) (hu k).1 (hub k)
  have h1 := h0.add (hw fL hfL)
  rw [zero_add] at h1
  exact h1.congr fun k => by ring

theorem clamp_props (h : ℝ) :
    |max (-1) (min 1 h)| ≤ 1 ∧ |max (-1) (min 1 h)| ≤ |h| ∧ 0 ≤ h * max (-1) (min 1 h)
      ∧ (h * max (-1) (min 1 h) = 0 → h = 0) := by
  rcases le_total h (-1) with h1 | h1
  · have e : max (-1) (min 1 h) = -1 := by
      rw [min_eq_right (by linarith), max_eq_left h1]
    rw [e, abs_neg, abs_one, abs_of_nonpos (by linarith)]
    exact ⟨le_rfl, by linarith, by linarith, fun h0 => by linarith⟩
  · rcases le_total h 1 with h2 | h2
    · have e : max (-1) (min 1 h) = h := by
        rw [min_eq_right h2, max_eq_right h1]
      rw [e]
      exact ⟨abs_le.mpr ⟨h1, h2⟩, le_rfl, mul_self_nonneg h, fun h0 => mul_self_eq_zero.mp h0⟩
    · have e : max (-1) (min 1 h) = 1 := by
        rw [min_eq_left h2, max_eq_right (by norm_num)]
      rw [e, abs_one, abs_of_nonneg (by linarith)]
      exact ⟨le_rfl, h2, by linarith, fun h0 => by linarith⟩

/-- A weak `L²` limit and an `L¹` limit coincide. -/
theorem ae_eq_of_weak_of_L1 {u : ℕ → X → ℝ} {uL v : X → ℝ} (hu : ∀ k, MemLp (u k) 2 μ)
    (huL : MemLp uL 2 μ) (hv : MemLp v 2 μ) (hw : WeakConv μ u uL)
    (hi : ∀ k, Integrable (fun x => u k x - v x) μ)
    (h : Tendsto (fun k => eLpNorm (fun x => u k x - v x) 1 μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, uL x = v x := by
  have i2 : ∀ {a b : X → ℝ}, MemLp a 2 μ → MemLp b 2 μ → Integrable (fun x => a x * b x) μ :=
    fun ha hb => integrable_of_bilin_bound (C := 1) (ha.1.mul hb.1) ha hb
      (Eventually.of_forall fun x => by
        rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs])
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : X → ℝ, ψ = fun x => max (-1) (min 1 (uL x - v x)) := ⟨_, rfl⟩
  have hd : MemLp (fun x => uL x - v x) 2 μ := huL.sub hv
  have mψ : AEStronglyMeasurable ψ μ := by
    rw [hψdef]
    exact aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf hd.1)
  have hψ : MemLp ψ 2 μ := MemLp.of_le hd mψ (Eventually.of_forall fun x => by
    rw [hψdef, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (clamp_props (uL x - v x)).2.1)
  have bψ : ∀ᵐ x ∂μ, |ψ x| ≤ 1 := Eventually.of_forall fun x => by
    rw [hψdef]
    exact (clamp_props (uL x - v x)).1
  have t1 := hw ψ hψ
  have t2 : Tendsto (fun k => ∫ x, u k x * ψ x ∂μ) atTop (𝓝 (∫ x, v x * ψ x ∂μ)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
      (tendsto_toReal_mul_zero 1 h))
    rw [Real.dist_eq, ← integral_sub (i2 (hu k) hψ) (i2 hv hψ)]
    have e : ∫ x, (u k x * ψ x - v x * ψ x) ∂μ = ∫ x, (u k x - v x) * ψ x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e]
    exact abs_integral_mul_le (hi k) mψ bψ
  have e0 := tendsto_nhds_unique t1 t2
  have e1 : ∫ x, (uL x - v x) * ψ x ∂μ = 0 := by
    have e : ∫ x, (uL x - v x) * ψ x ∂μ = ∫ x, (uL x * ψ x - v x * ψ x) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e, integral_sub (i2 huL hψ) (i2 hv hψ), e0, sub_self]
  have nn : ∀ᵐ x ∂μ, 0 ≤ (uL x - v x) * ψ x := Eventually.of_forall fun x => by
    rw [hψdef]
    exact (clamp_props (uL x - v x)).2.2.1
  have z := (integral_eq_zero_iff_of_nonneg_ae nn (i2 hd hψ)).1 e1
  filter_upwards [z] with x hx
  have hx' : (uL x - v x) * ψ x = 0 := hx
  rw [hψdef] at hx'
  have := (clamp_props (uL x - v x)).2.2.2 hx'
  linarith

/-- Upper bounds tending to `1` pass to the weak limit. -/
theorem ae_le_one_of_weak {u : ℕ → X → ℝ} {uL : X → ℝ} {m : ℕ → ℝ}
    (hu : ∀ k, MemLp (u k) 2 μ) (huL : MemLp uL 2 μ) (hw : WeakConv μ u uL)
    (hub : ∀ k, ∀ᵐ x ∂μ, u k x ≤ m k) (hm : Tendsto m atTop (𝓝 1)) :
    ∀ᵐ x ∂μ, uL x ≤ 1 := by
  have i2 : ∀ {a b : X → ℝ}, MemLp a 2 μ → MemLp b 2 μ → Integrable (fun x => a x * b x) μ :=
    fun ha hb => integrable_of_bilin_bound (C := 1) (ha.1.mul hb.1) ha hb
      (Eventually.of_forall fun x => by
        rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs])
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : X → ℝ, ψ = fun x => max (uL x - 1) 0 := ⟨_, rfl⟩
  have mψ : AEStronglyMeasurable ψ μ := by
    rw [hψdef]
    exact (huL.1.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
  have ψ0 : ∀ x, 0 ≤ ψ x := fun x => by
    rw [hψdef]
    exact le_max_right _ _
  have ψle : ∀ x, ψ x ≤ |uL x| := fun x => by
    rw [hψdef]
    exact max_le (by linarith [le_abs_self (uL x)]) (abs_nonneg _)
  have hψ : MemLp ψ 2 μ := MemLp.of_le huL mψ (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ψ0 x)]
    exact ψle x)
  have iψ : Integrable ψ μ := (i2 huL huL).mono' mψ (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (ψ0 x), hψdef]
    show max (uL x - 1) 0 ≤ uL x * uL x
    refine max_le ?_ (mul_self_nonneg _)
    nlinarith [sq_nonneg (uL x - 1)])
  have le1 : ∫ x, uL x * ψ x ∂μ ≤ 1 * ∫ x, ψ x ∂μ :=
    le_of_tendsto_of_tendsto' (hw ψ hψ) (hm.mul_const _) fun k => by
      rw [← integral_const_mul]
      exact integral_mono_ae (i2 (hu k) hψ) (iψ.const_mul _) ((hub k).mono fun x hx =>
        mul_le_mul_of_nonneg_right hx (ψ0 x))
  rw [one_mul] at le1
  have e1 : ∫ x, ψ x * ψ x ∂μ ≤ 0 := by
    have e : ∫ x, ψ x * ψ x ∂μ = ∫ x, (uL x * ψ x - ψ x) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show ψ x * ψ x = uL x * ψ x - ψ x
      rw [hψdef]
      show max (uL x - 1) 0 * max (uL x - 1) 0 = uL x * max (uL x - 1) 0 - max (uL x - 1) 0
      rcases le_total (uL x - 1) 0 with h1 | h1
      · rw [max_eq_right h1]
        ring
      · rw [max_eq_left h1]
        ring
    rw [e, integral_sub (i2 huL hψ) iψ]
    linarith
  have z := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => mul_self_nonneg (ψ x)) (i2 hψ hψ)).1
    (le_antisymm e1 (integral_nonneg fun x => mul_self_nonneg (ψ x)))
  filter_upwards [z] with x hx
  have hx' : ψ x * ψ x = 0 := hx
  have h0 : ψ x = 0 := mul_self_eq_zero.mp hx'
  rw [hψdef] at h0
  have h1 : uL x - 1 ≤ max (uL x - 1) 0 := le_max_left _ _
  have h0' : max (uL x - 1) 0 = 0 := h0
  linarith

end WeakCompact

end OMA.TG

end M_WeakCompact

section M_SolMono

/-!
TG-10. Restriction of weak solutions to shorter time intervals and the a priori bounds that are
uniform in `γ`.

* `weakSol_mono`: a weak solution on `(0, T)` is a weak solution on `(0, T')` for `T' ≤ T`.
* `eLpNorm_two_le_of_integral_sq_le`: an `L²` bound from a bound on the integral of the square.
* `rpow_gap`: `|n · n^γ - n^γ| ≤ max(1, p_H)² / γ` when `0 ≤ n` and `n^γ ≤ p_H`.
* `sol_uniform`: the bounds on `Q_T` for a solution on `(0, T + 3)`.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2003_10731
open scoped ENNReal NNReal ContDiff


section SolMono

variable {d : ℕ}

theorem setIntegral_Q_shrink {T T' : ℝ} (hTT : T' ≤ T) {F : ST d → ℝ}
    (h : ∀ z : ST d, T' ≤ z.1 → F z = 0) : ∫ z in Q d T, F z = ∫ z in Q d T', F z :=
  setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_Q T) (Q_subset hTT)
    fun z hz => h z (by
      by_contra hlt
      exact hz.2 (mem_Q.2 ⟨(mem_Q.1 hz.1).1, not_le.mp hlt⟩))

/-- A weak solution on `(0, T)` is a weak solution on every shorter interval. -/
theorem weakSol_mono {γ cB T T' : ℝ} {G : ℝ → ℝ → ℝ} {H K : ℝ → ℝ} {n₀ c₀ : E d → ℝ}
    {n c : ST d → ℝ} {gp gc : ST d → E d}
    (S : IsWeakSolution γ G H K cB T n₀ c₀ n c gp gc) (hTT : T' ≤ T) :
    IsWeakSolution γ G H K cB T' n₀ c₀ n c gp gc := by
  have hsub : (Q d T' : Set (ST d)) ⊆ Q d T := Q_subset hTT
  have hI : Ioo (0 : ℝ) T' ⊆ Ioo 0 T := Ioo_subset_Ioo_right hTT
  have hU : Iio T' ×ˢ (univ : Set (E d)) ⊆ Iio T ×ˢ (univ : Set (E d)) :=
    prod_mono (Iio_subset_Iio hTT) Subset.rfl
  have vanish : ∀ {φ : ST d → ℝ}, tsupport φ ⊆ Iio T' ×ˢ (univ : Set (E d)) → ∀ z : ST d,
      T' ≤ z.1 → φ z = 0 ∧ fderiv ℝ φ z = 0 := fun {φ} hφT z hz => by
    have hn : z ∉ tsupport φ := fun hm => absurd (hφT hm).1 (not_lt.mpr hz)
    exact ⟨image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn⟩
  refine
    { n_meas := S.n_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
      c_meas := S.c_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
      n_nonneg := ae_restrict_of_ae_restrict_of_subset hsub S.n_nonneg
      n_bound := fun q hq => ?_
      p_bound := fun q hq => ?_
      c_bound := fun q hq => ?_
      gp_L2 := S.gp_L2.mono_measure (Measure.restrict_mono hsub le_rfl)
      gc_L2 := S.gc_L2.mono_measure (Measure.restrict_mono hsub le_rfl)
      gp_grad := IsSpaceGrad.mono S.gp_grad hTT
      gc_grad := IsSpaceGrad.mono S.gc_grad hTT
      eq_n := fun φ hφ hφc hφT => ?_
      eq_c := fun φ hφ hφc hφT => ?_ }
  · obtain ⟨M, hM⟩ := S.n_bound q hq
    exact ⟨M, ae_restrict_of_ae_restrict_of_subset hI hM⟩
  · obtain ⟨M, hM⟩ := S.p_bound q hq
    exact ⟨M, ae_restrict_of_ae_restrict_of_subset hI hM⟩
  · obtain ⟨M, hM⟩ := S.c_bound q hq
    exact ⟨M, ae_restrict_of_ae_restrict_of_subset hI hM⟩
  · rw [← S.eq_n φ hφ hφc (hφT.trans hU)]
    refine (setIntegral_Q_shrink hTT fun z hz => ?_).symm
    obtain ⟨h1, h2⟩ := vanish hφT z hz
    simp [dt, dx, h1, h2]
  · rw [← S.eq_c φ hφ hφc (hφT.trans hU)]
    refine (setIntegral_Q_shrink hTT fun z hz => ?_).symm
    obtain ⟨h1, h2⟩ := vanish hφT z hz
    simp [dt, dx, h1, h2]

/-- An `L²` bound from a bound on the integral of the squared norm. -/
theorem eLpNorm_two_le_of_integral_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : Type*} [NormedAddCommGroup F] {f : X → F} {C : ℝ} (hC : 0 ≤ C) (hf : MemLp f 2 μ)
    (h : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ C ^ 2) : eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [e]
  have e2 : ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ = ∫ x, ‖f x‖ ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => Real.rpow_two _)
  rw [e2]
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  calc (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ ≤ (C ^ 2) ^ (2 : ℝ)⁻¹ :=
        Real.rpow_le_rpow h0 h (by norm_num)
    _ = C := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC]
        norm_num

/-- The gap between `n · n^γ` and `n^γ` is of order `1/γ` on the range of the pressure. -/
theorem rpow_gap {γ pH n : ℝ} (hγ : 1 < γ) (hn : 0 ≤ n) (hp : n ^ γ ≤ pH) :
    |n * n ^ γ - n ^ γ| ≤ (max 1 pH) ^ 2 / γ := by
  have hγ0 : 0 < γ := by linarith
  have hP0 : 0 ≤ n ^ γ := Real.rpow_nonneg hn γ
  have hC1 : (1 : ℝ) ≤ max 1 pH := le_max_left _ _
  have hC0 : (0 : ℝ) < max 1 pH := lt_of_lt_of_le one_pos hC1
  have hPC : n ^ γ ≤ max 1 pH := hp.trans (le_max_right _ _)
  have hC2 : 1 ≤ (max 1 pH) ^ 2 := by nlinarith
  have e : n * n ^ γ - n ^ γ = n ^ γ * (n - 1) := by ring
  have up : n ^ γ * (n - 1) ≤ (max 1 pH) ^ 2 / γ := by
    rw [le_div_iff₀ hγ0]
    rcases le_total n 1 with h1 | h1
    · have h2 : n ^ γ * (n - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP0 (by linarith)
      have h3 := mul_nonpos_of_nonpos_of_nonneg h2 hγ0.le
      linarith
    · have hb := one_add_mul_self_le_rpow_one_add (s := n - 1) (by linarith) hγ.le
      have e1 : 1 + (n - 1) = n := by ring
      rw [e1] at hb
      have h2 : γ * (n - 1) ≤ max 1 pH := by linarith
      have h3 : 0 ≤ n - 1 := by linarith
      calc n ^ γ * (n - 1) * γ = n ^ γ * (γ * (n - 1)) := by ring
        _ ≤ max 1 pH * max 1 pH := mul_le_mul hPC h2 (mul_nonneg hγ0.le h3) hC0.le
        _ = (max 1 pH) ^ 2 := by ring
  have key : n ^ γ * (1 - n) * γ ≤ 1 := by
    rcases le_total 1 n with h1 | h1
    · have h2 : n ^ γ * (1 - n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP0 (by linarith)
      have h3 := mul_nonpos_of_nonpos_of_nonneg h2 hγ0.le
      linarith
    · rcases hn.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow hγ0.ne']
        norm_num
      · have hm : 0 < n⁻¹ := inv_pos.mpr h0
        have hb := one_add_mul_self_le_rpow_one_add (s := n⁻¹ - 1) (by linarith) hγ.le
        have e1 : 1 + (n⁻¹ - 1) = n⁻¹ := by ring
        rw [e1, Real.inv_rpow hn] at hb
        have hPpos : 0 < n ^ γ := Real.rpow_pos_of_pos h0 γ
        have h4 : 1 - n ≤ n⁻¹ - 1 := by
          have e2 : n⁻¹ - 1 - (1 - n) = (1 - n) ^ 2 / n := by
            field_simp
          have h5 : 0 ≤ (1 - n) ^ 2 / n := div_nonneg (sq_nonneg _) h0.le
          linarith
        have h5 : n ^ γ * (1 + γ * (n⁻¹ - 1)) ≤ 1 := by
          calc n ^ γ * (1 + γ * (n⁻¹ - 1)) ≤ n ^ γ * (n ^ γ)⁻¹ :=
                mul_le_mul_of_nonneg_left hb hP0
            _ = 1 := mul_inv_cancel₀ hPpos.ne'
        have h6 : n ^ γ * (1 - n) * γ ≤ n ^ γ * (γ * (n⁻¹ - 1)) := by
          calc n ^ γ * (1 - n) * γ = n ^ γ * γ * (1 - n) := by ring
            _ ≤ n ^ γ * γ * (n⁻¹ - 1) :=
                mul_le_mul_of_nonneg_left h4 (mul_nonneg hP0 hγ0.le)
            _ = n ^ γ * (γ * (n⁻¹ - 1)) := by ring
        have e3 : n ^ γ * (1 + γ * (n⁻¹ - 1)) = n ^ γ + n ^ γ * (γ * (n⁻¹ - 1)) := by ring
        linarith
  have low : -((max 1 pH) ^ 2 / γ) ≤ n ^ γ * (n - 1) := by
    have h7 : n ^ γ * (1 - n) ≤ 1 / γ := by
      rw [le_div_iff₀ hγ0]
      exact key
    have h8 : 1 / γ ≤ (max 1 pH) ^ 2 / γ := by
      rw [div_le_div_iff₀ hγ0 hγ0]
      nlinarith
    have e4 : n ^ γ * (n - 1) = -(n ^ γ * (1 - n)) := by ring
    linarith
  rw [e]
  exact abs_le.mpr ⟨low, up⟩

/-- The bounds on `Q_T`, uniform in `γ`, for a weak solution on `(0, T + 3)`. -/
theorem sol_uniform {G : ℝ → ℝ → ℝ} {H K : ℝ → ℝ} {β pH pB cB γ T M0 : ℝ} {n₀ c₀ : E d → ℝ}
    {n c : ST d → ℝ} {gp gc : ST d → E d} (hγ : 1 < γ) (R : Reaction G H K β pH pB cB)
    (S : IsWeakSolution γ G H K cB (T + 3) n₀ c₀ n c gp gc)
    (hn₀m : AEStronglyMeasurable n₀ volume) (hn₀ : ∀ᵐ x, 0 ≤ n₀ x ∧ n₀ x ≤ pH ^ (1 / γ))
    (hn₀i : Integrable n₀ volume) (hM0 : ∫ x, n₀ x ≤ M0)
    (hc₀m : AEStronglyMeasurable c₀ volume) (hc₀ : ∀ᵐ x, 0 ≤ c₀ x ∧ c₀ x ≤ cB)
    (hT : 0 < T) :
    (∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ c z ∧ c z ≤ cB)
      ∧ (∀ᵐ z ∂(volume.restrict (Q d T)), n z ^ γ ≤ pH)
      ∧ ∫ z in Q d T, n z ≤ Real.exp (max (G 0 cB) 0 * T) * ((T + 1) * M0)
      ∧ ∫ z in Q d T, n z * ‖gp z‖ ^ 2 ≤ (T + 1) * (pH * M0)
          + (T + 1) * (max (G 0 cB) 0 * pH)
            * (Real.exp (max (G 0 cB) 0 * (T + 1)) * ((T + 2) * M0)) := by
  have hc2 : ∀ᵐ z ∂(volume.restrict (Q d (T + 2))), 0 ≤ c z ∧ c z ≤ cB := by
    filter_upwards [sol_c_nonneg hγ R S hc₀m hc₀ (T' := T + 2) (by linarith) (by linarith),
      sol_c_le hγ R S hc₀m hc₀ (T' := T + 2) (by linarith) (by linarith)] with z h1 h2
    exact ⟨h1, h2⟩
  have S2 := weakSol_mono S (T' := T + 2) (by linarith)
  have hp1 := sol_p_le hγ R S2 hn₀m hn₀ hc2 (T' := T + 1) (by linarith) (by linarith)
  have m1 := sol_mass hγ R S2 hn₀m hn₀ hn₀i hc2 (T' := T + 1) (by linarith) (by linarith)
  have hc1 : ∀ᵐ z ∂(volume.restrict (Q d (T + 1))), 0 ≤ c z ∧ c z ≤ cB :=
    ae_restrict_of_ae_restrict_of_subset (Q_subset (by linarith)) hc2
  have S1 := weakSol_mono S (T' := T + 1) (by linarith)
  have m0 := sol_mass hγ R S1 hn₀m hn₀ hn₀i hc1 (T' := T) hT.le (by linarith)
  have en := sol_energy hγ R S1 hn₀m hn₀ hn₀i hc1 hp1 (T' := T) hT.le (by linarith)
  have e1 : T + 1 - T = 1 := by ring
  rw [e1, one_mul] at en
  have hG0 : 0 ≤ max (G 0 cB) 0 := le_max_right _ _
  refine ⟨ae_restrict_of_ae_restrict_of_subset (Q_subset (by linarith)) hc2,
    ae_restrict_of_ae_restrict_of_subset (Q_subset (by linarith)) hp1,
    m0.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM0 (by linarith))
      (Real.exp_pos _).le), en.trans (add_le_add ?_ ?_)⟩
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM0 R.pH_pos.le) (by linarith)
  · refine mul_le_mul_of_nonneg_left (m1.trans ?_)
      (mul_nonneg (by linarith) (mul_nonneg hG0 R.pH_pos.le))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM0 (by linarith))
      (Real.exp_pos _).le

end SolMono

end OMA.TG

end M_SolMono

section M_Compl

/-!
TG-11. The complementarity relation on the slab `Q_T`.

Let `∂_t n + div Φ = r` in `Q_T` (weak form with test functions supported in `Q_T`), and let
`w ≥ 0` have a weak spatial gradient `gw`, everything in `L²(Q_T)`. If `n w = w` and `n ≤ 1`
a.e., then `∫_Q (ζ ⟨gw, Φ⟩ + w ∇ζ·Φ - r ζ w) = 0` for every test function `ζ` supported in `Q_T`.

* `complementarity_Q`: the case `ζ ≥ 0`.
* `exists_cutoff_Q`: a cut-off equal to `1` on a compact subset of `Q_T`.
* `complementarity_Q_gen`: the general case.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2003_10731
open scoped ENNReal NNReal ContDiff


section Compl

variable {d : ℕ}

/-- **Complementarity on `Q_T`**, nonnegative test functions. -/
theorem complementarity_Q {T : ℝ} {nI w r : ST d → ℝ} {Φ gw : ST d → E d}
    (hn : MemLp nI 2 (volume.restrict (Q d T))) (hΦ : MemLp Φ 2 (volume.restrict (Q d T)))
    (hr : MemLp r 2 (volume.restrict (Q d T))) (hw : MemLp w 2 (volume.restrict (Q d T)))
    (hgw : MemLp gw 2 (volume.restrict (Q d T))) (hwg : IsSpaceGrad T w gw)
    (hw0 : ∀ z, 0 ≤ w z)
    (heq : ∀ φ : ST d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q d T →
      ∫ z in Q d T, (-(nI z * dt φ z) + dx φ z (Φ z) - r z * φ z) = 0)
    (hsat : ∀ᵐ z ∂(volume.restrict (Q d T)), nI z * w z = w z)
    (hn1 : ∀ᵐ z ∂(volume.restrict (Q d T)), nI z ≤ 1)
    {ζ : ST d → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζT : tsupport ζ ⊆ Q d T) (hζ0 : ∀ z, 0 ≤ ζ z) :
    ∫ z in Q d T, (ζ z * inner ℝ (gw z) (Φ z) + w z * dx ζ z (Φ z) - r z * (ζ z * w z))
      = 0 := by
  have hQ := measurableSet_Q (d := d) T
  obtain ⟨A, hAdef⟩ : ∃ A : ST d → ST d,
      A = fun z => ((-(Q d T).indicator nI z, (Q d T).indicator Φ z) : ST d) := ⟨_, rfl⟩
  have hAℓ : ∀ z, (ContinuousLinearMap.fst ℝ ℝ (E d)) (A z) = -(Q d T).indicator nI z :=
    fun z => by
      rw [hAdef]
      rfl
  have hAs : ∀ z, A z - (ContinuousLinearMap.fst ℝ ℝ (E d)) (A z) • (((1 : ℝ), (0 : E d)) : ST d)
      = (((0 : ℝ), (Q d T).indicator Φ z) : ST d) := fun z => by
    rw [hAdef]
    exact Prod.ext (by simp) (by simp)
  obtain ⟨Gw, hGwdef⟩ : ∃ Gw : ST d → ST d →L[ℝ] ℝ, Gw = fun z =>
      (innerSL ℝ ((Q d T).indicator gw z)).comp (ContinuousLinearMap.snd ℝ ℝ (E d)) :=
    ⟨_, rfl⟩
  have hGwv : ∀ (z v : ST d), Gw z v = inner ℝ ((Q d T).indicator gw z) v.2 := fun z v => by
    rw [hGwdef]
    rfl
  have hw2 : MemLp ((Q d T).indicator w) 2 volume := (memLp_indicator_iff_restrict hQ).2 hw
  have hgw2 : MemLp ((Q d T).indicator gw) 2 volume := (memLp_indicator_iff_restrict hQ).2 hgw
  have hcontL : Continuous (fun g : E d =>
      (innerSL ℝ g).comp (ContinuousLinearMap.snd ℝ ℝ (E d))) :=
    ((ContinuousLinearMap.compL ℝ (ST d) (E d) ℝ).flip
      (ContinuousLinearMap.snd ℝ ℝ (E d))).continuous.comp (innerSL ℝ).continuous
  have hGw : MemLp Gw 2 volume := by
    refine MemLp.of_le hgw2 ?_ (Eventually.of_forall fun z => ?_)
    · rw [hGwdef]
      exact hcontL.comp_aestronglyMeasurable hgw2.1
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      rw [hGwv, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _))
  have hwd : ∀ v : ST d, (ContinuousLinearMap.fst ℝ ℝ (E d)) v = 0 →
      IsWeakDerivOn volume (Q d T) v ((Q d T).indicator w) (fun z => Gw z v) := by
    rintro ⟨a, y⟩ hv
    have ha : a = 0 := hv
    subst ha
    have h1 := (IsSpaceGrad.isWeakDerivOn_indicator hw hgw hwg y).mono (subset_univ (Q d T))
    refine h1.congr_ae (ae_eq_refl _) (Eventually.of_forall fun z => ?_)
    show (Q d T).indicator (fun z => inner ℝ (gw z) y) z = Gw z ((0, y) : ST d)
    rw [hGwv]
    by_cases h2 : z ∈ Q d T
    · rw [indicator_of_mem h2, indicator_of_mem h2]
    · rw [indicator_of_notMem h2, indicator_of_notMem h2, inner_zero_left]
  have hW0 : ∀ z, 0 ≤ (Q d T).indicator w z := fun z => indicator_nonneg (fun y _ => hw0 y) z
  have hAmem : ∀ S : Set (ST d), IsCompact S → S ⊆ Q d T → MemLp A 2 (volume.restrict S) :=
    fun S _ _ => by
      have m1 : MemLp (fun z => -(Q d T).indicator nI z) 2 (volume.restrict S) :=
        (((memLp_indicator_iff_restrict hQ).2 hn).restrict S).neg
      have m2 : MemLp ((Q d T).indicator Φ) 2 (volume.restrict S) :=
        ((memLp_indicator_iff_restrict hQ).2 hΦ).restrict S
      have h1 := (ContinuousLinearMap.inl ℝ ℝ (E d)).comp_memLp' m1
      have h2 := (ContinuousLinearMap.inr ℝ ℝ (E d)).comp_memLp' m2
      have e : A = ⇑(ContinuousLinearMap.inl ℝ ℝ (E d)) ∘ (fun z => -(Q d T).indicator nI z)
          + ⇑(ContinuousLinearMap.inr ℝ ℝ (E d)) ∘ (Q d T).indicator Φ := by
        rw [hAdef]
        funext z
        simp
      rw [e]
      exact h1.add h2
  have hrmem : ∀ S : Set (ST d), IsCompact S → S ⊆ Q d T →
      MemLp ((Q d T).indicator r) 2 (volume.restrict S) := fun S _ _ =>
    ((memLp_indicator_iff_restrict hQ).2 hr).restrict S
  have heq' : ∀ φ : ST d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q d T →
      ∫ z, (fderiv ℝ φ z (A z) - (Q d T).indicator r z * φ z) = 0 := by
    intro φ hφ hφc hφU
    have pe : ∀ z, fderiv ℝ φ z (A z) - (Q d T).indicator r z * φ z
        = (Q d T).indicator (fun z => -(nI z * dt φ z) + dx φ z (Φ z) - r z * φ z) z :=
      fun z => by
        have hAz : A z = ((-(Q d T).indicator nI z, (Q d T).indicator Φ z) : ST d) := by
          rw [hAdef]
        rw [hAz, fderiv_apply_pair]
        by_cases h2 : z ∈ Q d T
        · rw [indicator_of_mem h2, indicator_of_mem h2, indicator_of_mem h2, indicator_of_mem h2]
          ring
        · rw [indicator_of_notMem h2, indicator_of_notMem h2, indicator_of_notMem h2,
            indicator_of_notMem h2, dx_zero]
          ring
    rw [integral_congr_ae (Eventually.of_forall pe), integral_indicator hQ]
    exact heq φ hφ hφc hφU
  have hsat' : ∀ᵐ z ∂((volume : Measure (ST d)).restrict (Q d T)),
      -(ContinuousLinearMap.fst ℝ ℝ (E d)) (A z) * (Q d T).indicator w z
        = (Q d T).indicator w z := by
    filter_upwards [hsat, ae_restrict_mem hQ] with z h hz
    rw [hAℓ, neg_neg, indicator_of_mem hz, indicator_of_mem hz]
    exact h
  have hn1' : ∀ᵐ z ∂((volume : Measure (ST d)).restrict (Q d T)),
      -(ContinuousLinearMap.fst ℝ ℝ (E d)) (A z) ≤ 1 := by
    filter_upwards [hn1, ae_restrict_mem hQ] with z h hz
    rw [hAℓ, neg_neg, indicator_of_mem hz]
    exact h
  have key := complementarity_of_saturated (μ := (volume : Measure (ST d)))
    (((1 : ℝ), (0 : E d)) : ST d) (ContinuousLinearMap.fst ℝ ℝ (E d)) rfl (isOpen_Q T) hζ hζc
    hζT hζ0 hw2 hGw hwd hW0 hAmem hrmem heq' hsat' hn1'
  have pl : ∀ z, ζ z * Gw z (A z
        - (ContinuousLinearMap.fst ℝ ℝ (E d)) (A z) • (((1 : ℝ), (0 : E d)) : ST d))
      + (Q d T).indicator w z * fderiv ℝ ζ z (A z
        - (ContinuousLinearMap.fst ℝ ℝ (E d)) (A z) • (((1 : ℝ), (0 : E d)) : ST d))
      - (Q d T).indicator r z * (ζ z * (Q d T).indicator w z)
      = (Q d T).indicator (fun z => ζ z * inner ℝ (gw z) (Φ z) + w z * dx ζ z (Φ z)
          - r z * (ζ z * w z)) z := fun z => by
    rw [hAs z, hGwv]
    by_cases h2 : z ∈ Q d T
    · rw [indicator_of_mem h2, indicator_of_mem h2, indicator_of_mem h2, indicator_of_mem h2,
        indicator_of_mem h2]
      rfl
    · rw [indicator_of_notMem h2, indicator_of_notMem h2, indicator_of_notMem h2,
        indicator_of_notMem h2, indicator_of_notMem h2]
      simp
  have eL := (integral_congr_ae (μ := (volume : Measure (ST d)))
    (Eventually.of_forall pl)).trans (integral_indicator hQ)
  rw [← eL]
  exact key

/-- Integrability of the three terms of the complementarity integrand. -/
theorem integrable_compl_terms {T : ℝ} {w r : ST d → ℝ} {Φ gw : ST d → E d}
    (hΦ : MemLp Φ 2 (volume.restrict (Q d T))) (hr : MemLp r 2 (volume.restrict (Q d T)))
    (hw : MemLp w 2 (volume.restrict (Q d T))) (hgw : MemLp gw 2 (volume.restrict (Q d T)))
    {ζ : ST d → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) :
    Integrable (fun z => ζ z * inner ℝ (gw z) (Φ z)) (volume.restrict (Q d T))
      ∧ Integrable (fun z => w z * dx ζ z (Φ z)) (volume.restrict (Q d T))
      ∧ Integrable (fun z => r z * (ζ z * w z)) (volume.restrict (Q d T)) := by
  obtain ⟨C1, hC1⟩ := hζc.exists_bound_of_continuous hζ.continuous
  obtain ⟨C2, hC2⟩ := (hζc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hζ.continuous_fderiv one_ne_zero)
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have mζ : AEStronglyMeasurable ζ (volume.restrict (Q d T)) :=
    hζ.continuous.aestronglyMeasurable
  refine ⟨?_, ?_, ?_⟩
  · refine integrable_of_bilin_bound (C := C1) (mζ.mul (hgw.1.inner hΦ.1)) hgw hΦ
      (Eventually.of_forall fun z => ?_)
    rw [abs_mul]
    exact mul_le_mul ((Real.norm_eq_abs _).symm.le.trans (hC1 z)) (abs_real_inner_le_norm _ _)
      (abs_nonneg _) hC10
  · refine integrable_of_bilin_bound (C := C2) (hw.1.mul (aestronglyMeasurable_dx_apply hζ hΦ.1))
      hw hΦ (Eventually.of_forall fun z => ?_)
    rw [abs_mul, Real.norm_eq_abs]
    have h1 : |dx ζ z (Φ z)| ≤ C2 * ‖Φ z‖ :=
      (abs_dx_le ζ z (Φ z)).trans (mul_le_mul_of_nonneg_right (hC2 z) (norm_nonneg _))
    calc |w z| * |dx ζ z (Φ z)| ≤ |w z| * (C2 * ‖Φ z‖) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = C2 * (|w z| * ‖Φ z‖) := by ring
  · refine integrable_of_bilin_bound (C := C1) (hr.1.mul (mζ.mul hw.1)) hr hw
      (Eventually.of_forall fun z => ?_)
    rw [abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |ζ z| ≤ C1 := (Real.norm_eq_abs _).symm.le.trans (hC1 z)
    calc |r z| * (|ζ z| * |w z|) ≤ |r z| * (C1 * |w z|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (abs_nonneg _)
      _ = C1 * (|r z| * |w z|) := by ring

/-- A smooth nonnegative cut-off with compact support in `Q_T`, equal to `1` on a given compact
subset of `Q_T`. -/
theorem exists_cutoff_Q {T : ℝ} {K : Set (ST d)} (hK : IsCompact K) (hKQ : K ⊆ Q d T) :
    ∃ χ : ST d → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Q d T
      ∧ (∀ z, 0 ≤ χ z) ∧ ∀ z ∈ K, χ z = 1 := by
  obtain ⟨ε, hε, hεK⟩ := hK.exists_forall_le' (f := fun z : ST d => min z.1 (T - z.1))
    (a := 0) ((continuous_fst.min (continuous_const.sub continuous_fst)).continuousOn)
    (fun z hz => lt_min (mem_Q.1 (hKQ hz)).1 (by linarith [(mem_Q.1 (hKQ hz)).2]))
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = 2 / ε := ⟨_, rfl⟩
  have hk : 0 < k := by
    rw [hkdef]
    exact div_pos two_pos hε
  have hkε : k * ε = 2 := by
    rw [hkdef]
    field_simp
  obtain ⟨Rr, hRdef⟩ : ∃ Rr : ℝ, Rr = max C 1 := ⟨_, rfl⟩
  have hR : 0 < Rr := by
    rw [hRdef]
    exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hkinv : 0 < k⁻¹ := inv_pos.mpr hk
  have hτ0 : ∀ t, t ∉ Icc (0 : ℝ) T → tcut T k t = 0 := fun t ht => by
    by_contra hne
    obtain ⟨h1, h2⟩ := tcut_ne_zero hk hne
    exact ht ⟨by linarith, by linarith⟩
  have hχ0 : ∀ x : E d, 2 * Rr < ‖x‖ → xcut d Rr x = 0 := fun x hx => xcut_eq_zero hR hx.le
  refine ⟨prodTest (tcut T k) (xcut d Rr), prodTest_contDiff (tcut_contDiff T k) (xcut_contDiff Rr),
    prodTest_hasCompactSupport hτ0 hχ0, ?_, fun z => mul_nonneg (tcut_nonneg T k z.1)
      (xcut_nonneg Rr z.2), fun z hz => ?_⟩
  · have hcl : IsClosed (Icc k⁻¹ (T - k⁻¹) ×ˢ (univ : Set (E d))) :=
      isClosed_Icc.prod isClosed_univ
    have hsub : Function.support (prodTest (tcut T k) (xcut d Rr))
        ⊆ Icc k⁻¹ (T - k⁻¹) ×ˢ (univ : Set (E d)) := fun z hz => by
      have hne : tcut T k z.1 ≠ 0 := fun h0 => hz (by
        show tcut T k z.1 * xcut d Rr z.2 = 0
        rw [h0, zero_mul])
      obtain ⟨h1, h2⟩ := tcut_ne_zero hk hne
      exact ⟨⟨h1.le, h2.le⟩, mem_univ _⟩
    intro z hz
    have h2 := closure_minimal hsub hcl hz
    exact mem_Q.2 ⟨lt_of_lt_of_le hkinv h2.1.1, lt_of_le_of_lt h2.1.2 (by linarith)⟩
  · have h1 := hεK z hz
    have h2 : ε ≤ z.1 := h1.trans (min_le_left _ _)
    have h3 : ε ≤ T - z.1 := h1.trans (min_le_right _ _)
    have h4 : ‖z.2‖ ≤ Rr := by
      rw [hRdef]
      exact (norm_snd_le z).trans ((hC z hz).trans (le_max_left _ _))
    show tcut T k z.1 * xcut d Rr z.2 = 1
    rw [tcut_eq_one (by nlinarith) (by nlinarith), xcut_eq_one hR h4, mul_one]

/-- **Complementarity on `Q_T`**, general test functions. -/
theorem complementarity_Q_gen {T : ℝ} {nI w r : ST d → ℝ} {Φ gw : ST d → E d}
    (hn : MemLp nI 2 (volume.restrict (Q d T))) (hΦ : MemLp Φ 2 (volume.restrict (Q d T)))
    (hr : MemLp r 2 (volume.restrict (Q d T))) (hw : MemLp w 2 (volume.restrict (Q d T)))
    (hgw : MemLp gw 2 (volume.restrict (Q d T))) (hwg : IsSpaceGrad T w gw)
    (hw0 : ∀ z, 0 ≤ w z)
    (heq : ∀ φ : ST d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q d T →
      ∫ z in Q d T, (-(nI z * dt φ z) + dx φ z (Φ z) - r z * φ z) = 0)
    (hsat : ∀ᵐ z ∂(volume.restrict (Q d T)), nI z * w z = w z)
    (hn1 : ∀ᵐ z ∂(volume.restrict (Q d T)), nI z ≤ 1)
    {ζ : ST d → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζT : tsupport ζ ⊆ Q d T) :
    ∫ z in Q d T, (ζ z * inner ℝ (gw z) (Φ z) + w z * dx ζ z (Φ z) - r z * (ζ z * w z))
      = 0 := by
  obtain ⟨χ, hχ, hχc, hχT, hχ0, hχ1⟩ := exists_cutoff_Q hζc hζT
  obtain ⟨M, hM⟩ := hζc.exists_bound_of_continuous hζ.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hζ1 := contDiff_one_of_top hζ
  have hχ1' := contDiff_one_of_top hχ
  obtain ⟨ζ₂, hζ₂def⟩ : ∃ ζ₂ : ST d → ℝ, ζ₂ = fun z => M * χ z := ⟨_, rfl⟩
  obtain ⟨ζ₁, hζ₁def⟩ : ∃ ζ₁ : ST d → ℝ, ζ₁ = fun z => ζ z + ζ₂ z := ⟨_, rfl⟩
  have s2 : ContDiff ℝ ∞ ζ₂ := by
    rw [hζ₂def]
    exact contDiff_const.mul hχ
  have c2 : HasCompactSupport ζ₂ := by
    rw [hζ₂def]
    exact hχc.mul_left
  have t2 : tsupport ζ₂ ⊆ Q d T := by
    rw [hζ₂def]
    exact (tsupport_mul_subset_right (f := fun _ : ST d => M) (g := χ)).trans hχT
  have n2 : ∀ z, 0 ≤ ζ₂ z := fun z => by
    rw [hζ₂def]
    exact mul_nonneg hM0 (hχ0 z)
  have s1 : ContDiff ℝ ∞ ζ₁ := by
    rw [hζ₁def]
    exact hζ.add s2
  have c1 : HasCompactSupport ζ₁ := by
    rw [hζ₁def]
    exact hζc.add c2
  have t1 : tsupport ζ₁ ⊆ Q d T := by
    rw [hζ₁def]
    exact (tsupport_add (f := ζ) (g := ζ₂)).trans (union_subset hζT t2)
  have n1 : ∀ z, 0 ≤ ζ₁ z := fun z => by
    rw [hζ₁def]
    show 0 ≤ ζ z + ζ₂ z
    by_cases hz : z ∈ tsupport ζ
    · have h1 : ζ₂ z = M := by
        rw [hζ₂def]
        show M * χ z = M
        rw [hχ1 z hz, mul_one]
      have h2 : -M ≤ ζ z := (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (hM z))).1
      linarith
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_add]
      exact n2 z
  have k1 := complementarity_Q hn hΦ hr hw hgw hwg hw0 heq hsat hn1 s1 c1 t1 n1
  have k2 := complementarity_Q hn hΦ hr hw hgw hwg hw0 heq hsat hn1 s2 c2 t2 n2
  have hdx : ∀ z (y : E d), dx ζ₁ z y = dx ζ z y + dx ζ₂ z y := fun z y => by
    have hd1 : DifferentiableAt ℝ ζ z := (hζ1.differentiable one_ne_zero).differentiableAt
    have hd2 : DifferentiableAt ℝ ζ₂ z :=
      ((contDiff_one_of_top s2).differentiable one_ne_zero).differentiableAt
    show fderiv ℝ ζ₁ z ((0, y) : ST d) = fderiv ℝ ζ z ((0, y) : ST d) + fderiv ℝ ζ₂ z ((0, y) : ST d)
    rw [hζ₁def]
    show fderiv ℝ (fun z => ζ z + ζ₂ z) z ((0, y) : ST d) = _
    rw [fderiv_fun_add hd1 hd2]
    rfl
  obtain ⟨a1, a2, a3⟩ := integrable_compl_terms hΦ hr hw hgw hζ1 hζc
  obtain ⟨b1, b2, b3⟩ := integrable_compl_terms hΦ hr hw hgw (contDiff_one_of_top s2) c2
  have pe : ∀ z, ζ₁ z * inner ℝ (gw z) (Φ z) + w z * dx ζ₁ z (Φ z) - r z * (ζ₁ z * w z)
      = (ζ z * inner ℝ (gw z) (Φ z) + w z * dx ζ z (Φ z) - r z * (ζ z * w z))
        + (ζ₂ z * inner ℝ (gw z) (Φ z) + w z * dx ζ₂ z (Φ z) - r z * (ζ₂ z * w z)) := fun z => by
    rw [hdx z (Φ z)]
    have e : ζ₁ z = ζ z + ζ₂ z := by rw [hζ₁def]
    rw [e]
    ring
  have ia : Integrable (fun z => ζ z * inner ℝ (gw z) (Φ z) + w z * dx ζ z (Φ z)
      - r z * (ζ z * w z)) (volume.restrict (Q d T)) := (a1.add a2).sub a3
  have ib : Integrable (fun z => ζ₂ z * inner ℝ (gw z) (Φ z) + w z * dx ζ₂ z (Φ z)
      - r z * (ζ₂ z * w z)) (volume.restrict (Q d T)) := (b1.add b2).sub b3
  rw [integral_congr_ae (Eventually.of_forall pe), integral_add ia ib, k2, add_zero] at k1
  exact k1

end Compl

end OMA.TG

end M_Compl

section M_LimitTools

/-!
TG-12. Tools for the passage to the limit `γ → ∞`.

* `integrable_of_tendsto_eLpNorm`: an `L¹` limit of integrable functions is integrable.
* `tendsto_eLpNorm_mul_bdd`: `L¹` convergence survives multiplication by a bounded function.
* `ae_mul_eq_of_saturation`: the saturation relation `n_∞ p_∞ = p_∞`.
* `gradx`: the spatial gradient of a test function as a vector field.
* `flux_grad`: `n ∇p` is the weak spatial gradient of `γ/(γ+1) n p`.
* `integral_three_split`: splitting the weak form of the equation into its three terms.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2003_10731
open scoped ENNReal NNReal ContDiff


section LimitGeneral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- An `L¹` limit of integrable functions is integrable. -/
theorem integrable_of_tendsto_eLpNorm {u : ℕ → X → ℝ} {v : X → ℝ} (hu : ∀ k, Integrable (u k) μ)
    (hv : AEStronglyMeasurable v μ)
    (h : Tendsto (fun k => eLpNorm (fun x => u k x - v x) 1 μ) atTop (𝓝 0)) :
    Integrable v μ := by
  obtain ⟨k, hk⟩ := ((tendsto_order.1 h).2 1 one_pos).exists
  have h1 : MemLp (fun x => u k x - v x) 1 μ := ⟨(hu k).1.sub hv, hk.trans ENNReal.one_lt_top⟩
  have h2 : Integrable (fun x => u k x - (u k x - v x)) μ :=
    (hu k).sub (memLp_one_iff_integrable.1 h1)
  exact h2.congr (Eventually.of_forall fun x => by
    show u k x - (u k x - v x) = v x
    ring)

/-- `L¹` convergence survives multiplication by a bounded function. -/
theorem tendsto_eLpNorm_mul_bdd {f : ℕ → X → ℝ} {fL ψ : X → ℝ} {C : ℝ}
    (hb : ∀ᵐ x ∂μ, |ψ x| ≤ C)
    (h : Tendsto (fun k => eLpNorm (fun x => f k x - fL x) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => f k x * ψ x - fL x * ψ x) 1 μ) atTop (𝓝 0) := by
  refine tendsto_zero_of_le (fun k => ?_)
    (tendsto_zero_const_mul (C := ENNReal.ofReal C) ENNReal.ofReal_ne_top h)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hb.mono fun x hx => ?_) 1
  show ‖f k x * ψ x - fL x * ψ x‖ ≤ C * ‖f k x - fL x‖
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- A bounded integrable function is square integrable. -/
theorem memLp_two_of_integrable_bdd {f : X → ℝ} {C : ℝ} (hf : Integrable f μ)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ C) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf.1).2 ((integrable_mul_bdd hf hf.1 hb).congr
    (Eventually.of_forall fun x => (sq (f x)).symm))

/-- **Saturation.** If `u_k ⇀ u` weakly in `L²`, `p_k → p` in `L¹`, the `u_k` and `p_k` are
bounded and `u_k p_k - p_k → 0` uniformly, then `u p = p` a.e. -/
theorem ae_mul_eq_of_saturation {u p : ℕ → X → ℝ} {uL pL : X → ℝ} {M P : ℝ} {ε : ℕ → ℝ}
    (hu : ∀ k, MemLp (u k) 2 μ) (hub : ∀ k, ∀ᵐ x ∂μ, |u k x| ≤ M) (huL : MemLp uL 2 μ)
    (hw : WeakConv μ u uL) (hp : ∀ k, Integrable (p k) μ)
    (hpb : ∀ k, ∀ᵐ x ∂μ, 0 ≤ p k x ∧ p k x ≤ P) (hpL : AEStronglyMeasurable pL μ)
    (hconv : Tendsto (fun k => eLpNorm (fun x => p k x - pL x) 1 μ) atTop (𝓝 0))
    (hgap : ∀ k, ∀ᵐ x ∂μ, |u k x * p k x - p k x| ≤ ε k) (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, uL x * pL x = pL x := by
  have bL : ∀ᵐ x ∂μ, 0 ≤ pL x ∧ pL x ≤ P :=
    ae_mem_Icc_of_tendsto_eLpNorm (fun k => (hp k).1) hpL hpb hconv
  have iL : Integrable pL μ := integrable_of_tendsto_eLpNorm hp hpL hconv
  have absL : ∀ᵐ x ∂μ, |pL x| ≤ P := bL.mono fun x hx => abs_le.mpr ⟨by linarith, hx.2⟩
  have absk : ∀ k, ∀ᵐ x ∂μ, |p k x| ≤ P := fun k =>
    (hpb k).mono fun x hx => abs_le.mpr ⟨by linarith, hx.2⟩
  obtain ⟨h, hhdef⟩ : ∃ h : X → ℝ, h = fun x => uL x * pL x - pL x := ⟨_, rfl⟩
  have hh : ∀ x, h x = uL x * pL x - pL x := fun x => by rw [hhdef]
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : X → ℝ, ψ = fun x => max (-1) (min 1 (h x)) * pL x := ⟨_, rfl⟩
  have hψ' : ∀ x, ψ x = max (-1) (min 1 (h x)) * pL x := fun x => by rw [hψdef]
  have mh : AEStronglyMeasurable h μ := by
    rw [hhdef]
    exact (huL.1.mul hpL).sub hpL
  have mcl : AEStronglyMeasurable (fun x => max (-1) (min 1 (h x))) μ :=
    aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf mh)
  have bcl : ∀ᵐ x ∂μ, |max (-1) (min 1 (h x))| ≤ 1 :=
    Eventually.of_forall fun x => (clamp_props (h x)).1
  have mψ : AEStronglyMeasurable ψ μ := by
    rw [hψdef]
    exact mcl.mul hpL
  have bψ : ∀ᵐ x ∂μ, |ψ x| ≤ P := by
    filter_upwards [absL] with x hx
    rw [hψ' x, abs_mul]
    calc |max (-1) (min 1 (h x))| * |pL x| ≤ 1 * |pL x| :=
          mul_le_mul_of_nonneg_right (clamp_props (h x)).1 (abs_nonneg _)
      _ ≤ P := by
          rw [one_mul]
          exact hx
  have iψ : Integrable ψ μ := by
    rw [hψdef]
    exact (integrable_mul_bdd iL mcl bcl).congr (Eventually.of_forall fun x => mul_comm _ _)
  have pL2 : MemLp pL 2 μ := memLp_two_of_integrable_bdd iL absL
  have ψ2 : MemLp ψ 2 μ := by
    rw [hψdef]
    exact memLp_bdd_mul pL2 mcl bcl
  have pk2 : ∀ k, MemLp (fun x => p k x * ψ x) 2 μ := fun k =>
    memLp_bdd_mul ψ2 (hp k).1 (absk k)
  have pLψ2 : MemLp (fun x => pL x * ψ x) 2 μ := memLp_bdd_mul ψ2 hpL absL
  have ik : ∀ k, Integrable (fun x => p k x * ψ x) μ := fun k =>
    integrable_mul_bdd (hp k) mψ bψ
  have iLψ : Integrable (fun x => pL x * ψ x) μ := integrable_mul_bdd iL mψ bψ
  have c1 := tendsto_eLpNorm_mul_bdd bψ hconv
  have T1 := tendsto_integral_mul_weak_L1 hu hub hw pk2 pLψ2 (fun k => (ik k).sub iLψ) c1
  have T2 := tendsto_integral_mul_of_L1 hp iL mψ bψ hconv
  have T3 : Tendsto (fun k => ∫ x, u k x * (p k x * ψ x) ∂μ - ∫ x, p k x * ψ x ∂μ) atTop
      (𝓝 0) := by
    have hε' : Tendsto (fun k => ε k * ∫ x, |ψ x| ∂μ) atTop (𝓝 0) := by
      have h1 := hε.mul_const (∫ x, |ψ x| ∂μ)
      rw [zero_mul] at h1
      exact h1
    refine squeeze_zero_norm (fun k => ?_) hε'
    have iu : Integrable (fun x => u k x * (p k x * ψ x)) μ :=
      (integrable_mul_bdd (ik k) (hu k).1 (hub k)).congr
        (Eventually.of_forall fun x => mul_comm _ _)
    have id : Integrable (fun x => u k x * (p k x * ψ x) - p k x * ψ x) μ := iu.sub (ik k)
    rw [Real.norm_eq_abs, ← integral_sub iu (ik k), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae id.abs (iψ.abs.const_mul _)
      ((hgap k).mono fun x hx => ?_))
    show |u k x * (p k x * ψ x) - p k x * ψ x| ≤ ε k * |ψ x|
    have e : u k x * (p k x * ψ x) - p k x * ψ x = (u k x * p k x - p k x) * ψ x := by ring
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have e0 : ∫ x, uL x * (pL x * ψ x) ∂μ - ∫ x, pL x * ψ x ∂μ = 0 :=
    tendsto_nhds_unique (T1.sub T2) T3
  have iuL : Integrable (fun x => uL x * (pL x * ψ x)) μ :=
    integrable_of_bilin_bound (C := 1) (huL.1.mul pLψ2.1) huL pLψ2
      (Eventually.of_forall fun x => by
        rw [one_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs])
  have ih : Integrable (fun x => h x * ψ x) μ :=
    (iuL.sub iLψ).congr (Eventually.of_forall fun x => by
      show uL x * (pL x * ψ x) - pL x * ψ x = h x * ψ x
      rw [hh x]
      ring)
  have e1 : ∫ x, h x * ψ x ∂μ = 0 := by
    rw [← e0, ← integral_sub iuL iLψ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show h x * ψ x = uL x * (pL x * ψ x) - pL x * ψ x
    rw [hh x]
    ring
  have nn : ∀ᵐ x ∂μ, 0 ≤ h x * ψ x := bL.mono fun x hx => by
    rw [hψ' x, ← mul_assoc]
    exact mul_nonneg (clamp_props (h x)).2.2.1 hx.1
  have z := (integral_eq_zero_iff_of_nonneg_ae nn ih).1 e1
  filter_upwards [z] with x hx
  have hx' : h x * ψ x = 0 := hx
  rw [hψ' x, ← mul_assoc] at hx'
  rcases mul_eq_zero.mp hx' with h1 | h1
  · have h2 := (clamp_props (h x)).2.2.2 h1
    rw [hh x] at h2
    linarith
  · rw [h1, mul_zero]

end LimitGeneral

section LimitST

variable {d : ℕ}

/-- The spatial gradient of a function of space-time, as a vector field. -/
noncomputable def gradx (φ : ST d → ℝ) (z : ST d) : E d :=
  (InnerProductSpace.toDual ℝ (E d)).symm
    ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ ℝ (E d)))

theorem inner_gradx (φ : ST d → ℝ) (z : ST d) (y : E d) : inner ℝ y (gradx φ z) = dx φ z y := by
  rw [real_inner_comm]
  unfold gradx
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

theorem continuous_gradx {φ : ST d → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (gradx φ) :=
  (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ (E d) (ST d) ℝ).flip
      (ContinuousLinearMap.inr ℝ ℝ (E d))).continuous.comp (hφ.continuous_fderiv one_ne_zero))

theorem hasCompactSupport_gradx {φ : ST d → ℝ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (gradx φ) :=
  (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ST d →L[ℝ] ℝ =>
    (InnerProductSpace.toDual ℝ (E d)).symm (L.comp (ContinuousLinearMap.inr ℝ ℝ (E d))))
    (by simp)

theorem memLp_gradx {φ : ST d → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (S : Set (ST d)) : MemLp (gradx φ) 2 (volume.restrict S) :=
  ((continuous_gradx hφ).memLp_of_hasCompactSupport (hasCompactSupport_gradx hφc)).restrict S

theorem memLp_cc {ψ : ST d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (S : Set (ST d)) : MemLp ψ 2 (volume.restrict S) :=
  (hψ.memLp_of_hasCompactSupport hψc).restrict S

theorem integrable_cc {ψ : ST d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (S : Set (ST d)) : Integrable ψ (volume.restrict S) :=
  (hψ.integrable_of_hasCompactSupport hψc).restrict

theorem continuous_dx {φ : ST d → ℝ} (hφ : ContDiff ℝ 1 φ) (v : E d) :
    Continuous (fun z : ST d => dx φ z v) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasCompactSupport_dx {φ : ST d → ℝ} (hφc : HasCompactSupport φ) (v : E d) :
    HasCompactSupport (fun z : ST d => dx φ z v) :=
  (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ST d →L[ℝ] ℝ => L ((0, v) : ST d)) (by simp)

/-- The Lipschitz constant of the reaction term on the box of admissible values. -/
theorem exists_lipschitzOnWith_reaction {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ ∞ (fun y : ℝ × ℝ => G y.1 y.2)) (P cB : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun y : ℝ × ℝ => G y.1 y.2) (Icc 0 P ×ˢ Icc 0 cB) :=
  hG.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_Icc 0 P).prod (convex_Icc 0 cB)) (isCompact_Icc.prod isCompact_Icc)

/-- `n ∇p` is the weak spatial gradient of `γ/(γ+1) n p`, where `p = n^γ`. -/
theorem flux_grad {γ pH T : ℝ} (hγ : 1 < γ) (hpH : 0 ≤ pH) {n : ST d → ℝ} {gp : ST d → E d}
    (hp2 : MemLp (fun z => n z ^ γ) 2 (volume.restrict (Q d T)))
    (hgp : MemLp gp 2 (volume.restrict (Q d T))) (hgrad : IsSpaceGrad T (fun z => n z ^ γ) gp)
    (hn0 : ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ n z)
    (hp : ∀ᵐ z ∂(volume.restrict (Q d T)), n z ^ γ ≤ pH)
    {φ : ST d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφT : tsupport φ ⊆ Q d T)
    (v : E d) :
    γ / (γ + 1) * ∫ z in Q d T, n z * (n z ^ γ * dx φ z v)
      = -∫ z in Q d T, inner ℝ (n z • gp z) v * φ z := by
  have hγ0 : 0 < γ := by linarith
  have h1γ : 0 < 1 / γ := one_div_pos.mpr hγ0
  have hγne : γ ≠ 0 := hγ0.ne'
  have hγ1 : γ + 1 ≠ 0 := by linarith
  have e2 : γ / (γ + 1) * (1 + 1 / γ) = 1 := by
    field_simp
  have hF : ∀ s : ℝ, HasDerivAt (fun s : ℝ => γ / (γ + 1) * s ^ (1 + 1 / γ)) (s ^ (1 / γ)) s :=
    fun s => by
      have h1 := (Real.hasDerivAt_rpow_const (x := s) (p := 1 + 1 / γ)
        (Or.inr (by linarith))).const_mul (γ / (γ + 1))
      have e1 : 1 + 1 / γ - 1 = 1 / γ := by ring
      have e : γ / (γ + 1) * ((1 + 1 / γ) * s ^ (1 + 1 / γ - 1)) = s ^ (1 / γ) := by
        rw [e1, ← mul_assoc, e2, one_mul]
      rw [e] at h1
      exact h1
  have hF' : Continuous (fun s : ℝ => s ^ (1 / γ)) := Real.continuous_rpow_const h1γ.le
  have hrange : ∀ᵐ z ∂(volume.restrict (Q d T)), (fun z => n z ^ γ) z ∈ Icc (0 : ℝ) pH := by
    filter_upwards [hn0, hp] with z h1 h2
    exact ⟨Real.rpow_nonneg h1 γ, h2⟩
  have key := IsSpaceGrad.comp_C1 hp2 hgp hgrad hF hF' le_rfl hpH hrange φ hφ hφc hφT v
  have eL : ∫ z in Q d T, (γ / (γ + 1) * (n z ^ γ) ^ (1 + 1 / γ)) * dx φ z v
      = γ / (γ + 1) * ∫ z in Q d T, n z * (n z ^ γ * dx φ z v) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hn0.mono fun z hz => ?_)
    have hpz : 0 ≤ n z ^ γ := Real.rpow_nonneg hz γ
    have e1 : (n z ^ γ) ^ (1 + 1 / γ) = n z ^ γ * n z := by
      rw [Real.rpow_add' hpz (ne_of_gt (by linarith)), Real.rpow_one, ← Real.rpow_mul hz,
        mul_one_div_cancel hγne, Real.rpow_one]
    show γ / (γ + 1) * (n z ^ γ) ^ (1 + 1 / γ) * dx φ z v
      = γ / (γ + 1) * (n z * (n z ^ γ * dx φ z v))
    rw [e1]
    ring
  have eR : ∫ z in Q d T, inner ℝ ((n z ^ γ) ^ (1 / γ) • gp z) v * φ z
      = ∫ z in Q d T, inner ℝ (n z • gp z) v * φ z := by
    refine integral_congr_ae (hn0.mono fun z hz => ?_)
    have e1 : (n z ^ γ) ^ (1 / γ) = n z := by
      rw [← Real.rpow_mul hz, mul_one_div_cancel hγne, Real.rpow_one]
    show inner ℝ ((n z ^ γ) ^ (1 / γ) • gp z) v * φ z = inner ℝ (n z • gp z) v * φ z
    rw [e1]
  rw [← eL, ← eR]
  exact key

/-- Splitting the weak form of the equation into its three terms. -/
theorem integral_three_split {T : ℝ} {u r : ST d → ℝ} {Φ : ST d → E d}
    (hu : MemLp u 2 (volume.restrict (Q d T))) (hΦ : MemLp Φ 2 (volume.restrict (Q d T)))
    (hr : MemLp r 2 (volume.restrict (Q d T))) {φ : ST d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    ∫ z in Q d T, (-(u z * dt φ z) + dx φ z (Φ z) - r z * φ z)
      = -(∫ z in Q d T, u z * dt φ z) + (∫ z in Q d T, dx φ z (Φ z))
        - ∫ z in Q d T, r z * φ z := by
  have i1 := integrable_mul_cont hu (continuous_dt hφ) (hasCompactSupport_dt hφc)
  have i2 := integrable_dx_apply hφ hφc hΦ
  have i3 := integrable_mul_cont hr hφ.continuous hφc
  have j1 : Integrable (fun z => -(u z * dt φ z)) (volume.restrict (Q d T)) := i1.neg
  have j12 : Integrable (fun z => -(u z * dt φ z) + dx φ z (Φ z)) (volume.restrict (Q d T)) :=
    j1.add i2
  rw [integral_sub j12 i3, integral_add j1 i2, integral_neg]

end LimitST

end OMA.TG

end M_LimitTools

section M_Limit

/-!
TG-13. The incompressible limit on a slab `Q_T`.

* `sol_n_range`: `n ≤ p_H^{1/γ} ≤ max(1, p_H)`.
* `hele_shaw_core`: the limit along a sequence for which `n_k` and `n_k ∇p_k` converge weakly.
* `hele_shaw_limit`: extraction of the weakly convergent subsequence.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2003_10731
open scoped ENNReal NNReal ContDiff


section Limit

variable {d : ℕ}

theorem rpow_inv_le_max {γ pH : ℝ} (hγ : 1 < γ) (hpH : 0 < pH) : pH ^ (1 / γ) ≤ max 1 pH := by
  have hγ0 : 0 < γ := by linarith
  have h1 : 1 / γ ≤ 1 := by
    rw [div_le_one hγ0]
    exact hγ.le
  calc pH ^ (1 / γ) ≤ (max 1 pH) ^ (1 / γ) :=
        Real.rpow_le_rpow hpH.le (le_max_right _ _) (one_div_pos.mpr hγ0).le
    _ ≤ (max 1 pH) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) h1
    _ = max 1 pH := Real.rpow_one _

/-- The range of the density. -/
theorem sol_n_range {X : Type*} [MeasurableSpace X] {μ : Measure X} {γ pH : ℝ} (hγ : 1 < γ)
    (hpH : 0 < pH) {n : X → ℝ} (hn0 : ∀ᵐ z ∂μ, 0 ≤ n z) (hp : ∀ᵐ z ∂μ, n z ^ γ ≤ pH) :
    (∀ᵐ z ∂μ, n z ≤ pH ^ (1 / γ)) ∧ ∀ᵐ z ∂μ, |n z| ≤ max 1 pH := by
  have hγ0 : 0 < γ := by linarith
  have h : ∀ᵐ z ∂μ, n z ≤ pH ^ (1 / γ) := by
    filter_upwards [hn0, hp] with z h1 h2
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg h1 γ) h2 (one_div_pos.mpr hγ0).le
    rwa [← Real.rpow_mul h1, mul_one_div_cancel hγ0.ne', Real.rpow_one] at h3
  refine ⟨h, ?_⟩
  filter_upwards [hn0, h] with z h1 h2
  rw [abs_of_nonneg h1]
  exact h2.trans (rpow_inv_le_max hγ hpH)

/-- The weak limit of the fluxes `n_k ∇p_k` is the weak spatial gradient of the limit
pressure. -/
theorem limit_grad {pH T : ℝ} (hpH : 0 < pH)
    {γs : ℕ → ℝ} (hγ1 : ∀ k, 1 < γs k) (hγ : Tendsto γs atTop atTop)
    {n : ℕ → ST d → ℝ} {gp : ℕ → ST d → E d} {pInf nI : ST d → ℝ} {g : ST d → E d}
    (hn2 : ∀ k, MemLp (n k) 2 (volume.restrict (Q d T)))
    (hnabs : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), |n k z| ≤ max 1 pH)
    (hnw : WeakConv (volume.restrict (Q d T)) n nI)
    (hp2 : ∀ k, MemLp (fun z => n k z ^ γs k) 2 (volume.restrict (Q d T)))
    (hgp2 : ∀ k, MemLp (gp k) 2 (volume.restrict (Q d T)))
    (hgpg : ∀ k, IsSpaceGrad T (fun z => n k z ^ γs k) (gp k))
    (hn0 : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ n k z)
    (hp : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), n k z ^ γs k ≤ pH)
    (hpi : ∀ k, Integrable (fun z => n k z ^ γs k) (volume.restrict (Q d T)))
    (absk : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), |n k z ^ γs k| ≤ pH)
    (hpm : AEStronglyMeasurable pInf (volume.restrict (Q d T)))
    (ipI : Integrable pInf (volume.restrict (Q d T)))
    (absI : ∀ᵐ z ∂(volume.restrict (Q d T)), |pInf z| ≤ pH)
    (hpc : Tendsto (fun k => eLpNorm (fun z => n k z ^ γs k - pInf z) 1
      (volume.restrict (Q d T))) atTop (𝓝 0))
    (hgw : ∀ ψ : ST d → E d, MemLp ψ 2 (volume.restrict (Q d T)) →
      Tendsto (fun k => ∫ z in Q d T, inner ℝ (n k z • gp k z) (ψ z)) atTop
        (𝓝 (∫ z in Q d T, inner ℝ (g z) (ψ z))))
    (hsat : ∀ᵐ z ∂(volume.restrict (Q d T)), nI z * pInf z = pInf z) :
    IsSpaceGrad T pInf g := by
  have pm : ∀ k, AEStronglyMeasurable (fun z => n k z ^ γs k) (volume.restrict (Q d T)) :=
    fun k => (hp2 k).1
  have ha : Tendsto (fun k => γs k / (γs k + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k => (1 : ℝ) - 1 / (γs k + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ((tendsto_atTop_add_const_right atTop 1 hγ).const_div_atTop 1)
    rw [sub_zero] at h1
    refine h1.congr fun k => ?_
    have h2 : γs k + 1 ≠ 0 := by linarith [hγ1 k]
    rw [eq_div_iff h2, sub_mul, one_mul, div_mul_cancel₀ _ h2]
    ring
  intro φ hφ hφc hφT v
  have hφ1 := contDiff_one_of_top hφ
  have cψ : Continuous (fun z : ST d => dx φ z v) := continuous_dx hφ1 v
  have sψ : HasCompactSupport (fun z : ST d => dx φ z v) := hasCompactSupport_dx hφc v
  obtain ⟨Cψ, hCψ⟩ := sψ.exists_bound_of_continuous cψ
  have bψ : ∀ᵐ z ∂(volume.restrict (Q d T)), |dx φ z v| ≤ Cψ :=
    Eventually.of_forall fun z => (Real.norm_eq_abs _).symm.le.trans (hCψ z)
  have ψ2 : MemLp (fun z : ST d => dx φ z v) 2 (volume.restrict (Q d T)) := memLp_cc cψ sψ _
  have fk2 : ∀ k, MemLp (fun z => n k z ^ γs k * dx φ z v) 2 (volume.restrict (Q d T)) :=
    fun k => memLp_bdd_mul ψ2 (pm k) (absk k)
  have fL2 : MemLp (fun z => pInf z * dx φ z v) 2 (volume.restrict (Q d T)) :=
    memLp_bdd_mul ψ2 hpm absI
  have fi : ∀ k, Integrable (fun z => n k z ^ γs k * dx φ z v - pInf z * dx φ z v)
      (volume.restrict (Q d T)) := fun k =>
    (integrable_mul_bdd (hpi k) cψ.aestronglyMeasurable bψ).sub
      (integrable_mul_bdd ipI cψ.aestronglyMeasurable bψ)
  have cv : Tendsto (fun k => eLpNorm (fun z => n k z ^ γs k * dx φ z v - pInf z * dx φ z v) 1
      (volume.restrict (Q d T))) atTop (𝓝 0) := tendsto_eLpNorm_mul_bdd bψ hpc
  have t1 : Tendsto (fun k => ∫ z in Q d T, n k z * (n k z ^ γs k * dx φ z v)) atTop
      (𝓝 (∫ z in Q d T, nI z * (pInf z * dx φ z v))) :=
    tendsto_integral_mul_weak_L1 hn2 hnabs hnw fk2 fL2 fi cv
  have t2 := ha.mul t1
  have ψv2 : MemLp (fun z => φ z • v) 2 (volume.restrict (Q d T)) :=
    ((hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport
      (hφc.smul_right (f' := fun _ => v))).restrict _
  have t3 := (hgw (fun z => φ z • v) ψv2).neg
  have es : ∀ k, γs k / (γs k + 1) * ∫ z in Q d T, n k z * (n k z ^ γs k * dx φ z v)
      = -∫ z in Q d T, inner ℝ (n k z • gp k z) (φ z • v) := fun k => by
    rw [flux_grad (hγ1 k) hpH.le (hp2 k) (hgp2 k) (hgpg k) (hn0 k) (hp k) hφ hφc hφT v]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show inner ℝ (n k z • gp k z) v * φ z = inner ℝ (n k z • gp k z) (φ z • v)
    rw [inner_smul_right, mul_comm]
  have e := tendsto_nhds_unique (t2.congr es) t3
  rw [one_mul] at e
  have eL : ∫ z in Q d T, pInf z * dx φ z v = ∫ z in Q d T, nI z * (pInf z * dx φ z v) := by
    refine integral_congr_ae (hsat.mono fun z hz => ?_)
    show pInf z * dx φ z v = nI z * (pInf z * dx φ z v)
    rw [← mul_assoc, hz]
  have eR : ∫ z in Q d T, inner ℝ (g z) (φ z • v) = ∫ z in Q d T, inner ℝ (g z) v * φ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show inner ℝ (g z) (φ z • v) = inner ℝ (g z) v * φ z
    rw [inner_smul_right, mul_comm]
  rw [eL, e, eR]

/-- The limit of the weak form of the density equation. -/
theorem limit_eq {G : ℝ → ℝ → ℝ} {H K : ℝ → ℝ} {β pH pB cB T : ℝ}
    (R : Reaction G H K β pH pB cB) {γs : ℕ → ℝ}
    {n c : ℕ → ST d → ℝ} {gp : ℕ → ST d → E d} {pInf cInf nI : ST d → ℝ} {g : ST d → E d}
    (hn2 : ∀ k, MemLp (n k) 2 (volume.restrict (Q d T)))
    (hΦ2 : ∀ k, MemLp (fun z => n k z • gp k z) 2 (volume.restrict (Q d T)))
    (hr2 : ∀ k, MemLp (fun z => G (n k z ^ γs k) (c k z) * n k z) 2 (volume.restrict (Q d T)))
    (heqk : ∀ k, ∀ φ : ST d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q d T →
      ∫ z in Q d T, (-(n k z * dt φ z) + dx φ z (n k z • gp k z)
        - G (n k z ^ γs k) (c k z) * n k z * φ z) = 0)
    (hnabs : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), |n k z| ≤ max 1 pH)
    (hnw : WeakConv (volume.restrict (Q d T)) n nI)
    (hgw : ∀ ψ : ST d → E d, MemLp ψ 2 (volume.restrict (Q d T)) →
      Tendsto (fun k => ∫ z in Q d T, inner ℝ (n k z • gp k z) (ψ z)) atTop
        (𝓝 (∫ z in Q d T, inner ℝ (g z) (ψ z))))
    (pm : ∀ k, AEStronglyMeasurable (fun z => n k z ^ γs k) (volume.restrict (Q d T)))
    (cm : ∀ k, AEStronglyMeasurable (c k) (volume.restrict (Q d T)))
    (hpm : AEStronglyMeasurable pInf (volume.restrict (Q d T)))
    (hcm : AEStronglyMeasurable cInf (volume.restrict (Q d T)))
    (hpk0 : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ n k z ^ γs k ∧ n k z ^ γs k ≤ pH)
    (hc : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ c k z ∧ c k z ≤ cB)
    (bpI : ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ pInf z ∧ pInf z ≤ pH)
    (bcI : ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ cInf z ∧ cInf z ≤ cB)
    (hpc : Tendsto (fun k => eLpNorm (fun z => n k z ^ γs k - pInf z) 1
      (volume.restrict (Q d T))) atTop (𝓝 0))
    (hcc : Tendsto (fun k => eLpNorm (fun z => c k z - cInf z) 1
      (volume.restrict (Q d T))) atTop (𝓝 0))
    (hnI2 : MemLp nI 2 (volume.restrict (Q d T))) (hg2 : MemLp g 2 (volume.restrict (Q d T))) :
    MemLp (fun z => G (pInf z) (cInf z) * nI z) 2 (volume.restrict (Q d T))
      ∧ ∀ φ : ST d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q d T →
        ∫ z in Q d T, (-(nI z * dt φ z) + dx φ z (g z)
          - G (pInf z) (cInf z) * nI z * φ z) = 0 := by
  have hpH := R.pH_pos
  have hcB := R.cB_pos
  obtain ⟨CG, hCG⟩ := reaction_G_bound R pH cB
  obtain ⟨KG, hKG⟩ := exists_lipschitzOnWith_reaction R.G_smooth pH cB
  have mG : ∀ k, AEStronglyMeasurable (fun z => G (n k z ^ γs k) (c k z))
      (volume.restrict (Q d T)) := fun k =>
    R.G_smooth.continuous.comp_aestronglyMeasurable ((pm k).prodMk (cm k))
  have mGI : AEStronglyMeasurable (fun z => G (pInf z) (cInf z)) (volume.restrict (Q d T)) :=
    R.G_smooth.continuous.comp_aestronglyMeasurable (hpm.prodMk hcm)
  have bG : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), |G (n k z ^ γs k) (c k z)| ≤ CG := fun k => by
    filter_upwards [hpk0 k, hc k] with z h1 h2
    exact hCG _ _ (abs_le.mpr ⟨by linarith [h1.1], h1.2⟩) (abs_le.mpr ⟨by linarith [h2.1], h2.2⟩)
  have bGI : ∀ᵐ z ∂(volume.restrict (Q d T)), |G (pInf z) (cInf z)| ≤ CG := by
    filter_upwards [bpI, bcI] with z h1 h2
    exact hCG _ _ (abs_le.mpr ⟨by linarith [h1.1], h1.2⟩) (abs_le.mpr ⟨by linarith [h2.1], h2.2⟩)
  have rI2 : MemLp (fun z => G (pInf z) (cInf z) * nI z) 2 (volume.restrict (Q d T)) :=
    memLp_bdd_mul hnI2 mGI bGI
  refine ⟨rI2, ?_⟩
  intro φ hφ hφc hφT
  have hφ1 := contDiff_one_of_top hφ
  have ek : ∀ k, -(∫ z in Q d T, n k z * dt φ z)
      + (∫ z in Q d T, inner ℝ (n k z • gp k z) (gradx φ z))
      - ∫ z in Q d T, n k z * (G (n k z ^ γs k) (c k z) * φ z) = 0 := fun k => by
    have h1 := heqk k φ hφ hφc hφT
    rw [integral_three_split (hn2 k) (hΦ2 k) (hr2 k) hφ1 hφc] at h1
    refine Eq.trans ?_ h1
    congr 1
    · congr 1
      exact integral_congr_ae (Eventually.of_forall fun z => inner_gradx φ z _)
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show n k z * (G (n k z ^ γs k) (c k z) * φ z) = G (n k z ^ γs k) (c k z) * n k z * φ z
      ring
  have l1 := hnw (fun z => dt φ z) (memLp_cc (continuous_dt hφ1) (hasCompactSupport_dt hφc) _)
  have l2 := hgw (gradx φ) (memLp_gradx hφ1 hφc _)
  have φ2 : MemLp φ 2 (volume.restrict (Q d T)) := memLp_cc hφ.continuous hφc _
  have fk2 : ∀ k, MemLp (fun z => G (n k z ^ γs k) (c k z) * φ z) 2
      (volume.restrict (Q d T)) := fun k => memLp_bdd_mul φ2 (mG k) (bG k)
  have fL2 : MemLp (fun z => G (pInf z) (cInf z) * φ z) 2 (volume.restrict (Q d T)) :=
    memLp_bdd_mul φ2 mGI bGI
  have iφ : Integrable φ (volume.restrict (Q d T)) := integrable_cc hφ.continuous hφc _
  have fi : ∀ k, Integrable (fun z => G (n k z ^ γs k) (c k z) * φ z
      - G (pInf z) (cInf z) * φ z) (volume.restrict (Q d T)) := fun k =>
    (Integrable.bdd_mul (c := CG) iφ (mG k) ((bG k).mono fun z hz => by
      rwa [Real.norm_eq_abs])).sub
    (Integrable.bdd_mul (c := CG) iφ mGI (bGI.mono fun z hz => by rwa [Real.norm_eq_abs]))
  obtain ⟨Cφ, hCφ⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have bφ : ∀ᵐ z ∂(volume.restrict (Q d T)), |φ z| ≤ Cφ :=
    Eventually.of_forall fun z => (Real.norm_eq_abs _).symm.le.trans (hCφ z)
  have cv : Tendsto (fun k => eLpNorm (fun z => G (n k z ^ γs k) (c k z) * φ z
      - G (pInf z) (cInf z) * φ z) 1 (volume.restrict (Q d T))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => eLpNorm (fun z => n k z ^ γs k - pInf z) 1
        (volume.restrict (Q d T)) + eLpNorm (fun z => c k z - cInf z) 1
        (volume.restrict (Q d T))) atTop (𝓝 0) := by
      have h1 := hpc.add hcc
      rwa [add_zero] at h1
    refine tendsto_zero_of_le (fun k => ?_)
      (tendsto_zero_const_mul (C := ENNReal.ofReal (Cφ * (KG : ℝ))) ENNReal.ofReal_ne_top h0)
    have h3 := term3_bound (μ := volume.restrict (Q d T)) (F := fun y : ℝ × ℝ => G y.1 y.2)
      (p := fun z => n k z ^ γs k) (p' := pInf) (c := c k) (c' := cInf) (ζ := φ) hKG (pm k) hpm
      (cm k) hcm bφ (hpk0 k) bpI (hc k) bcI
    exact h3
  have l3 : Tendsto (fun k => ∫ z in Q d T, n k z * (G (n k z ^ γs k) (c k z) * φ z)) atTop
      (𝓝 (∫ z in Q d T, nI z * (G (pInf z) (cInf z) * φ z))) :=
    tendsto_integral_mul_weak_L1 hn2 hnabs hnw fk2 fL2 fi cv
  have lim := (l1.neg.add l2).sub l3
  have e := tendsto_nhds_unique (lim.congr ek) tendsto_const_nhds
  rw [integral_three_split hnI2 hg2 rI2 hφ1 hφc]
  refine Eq.trans ?_ e
  congr 1
  · congr 1
    exact integral_congr_ae (Eventually.of_forall fun z => (inner_gradx φ z _).symm)
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show G (pInf z) (cInf z) * nI z * φ z = nI z * (G (pInf z) (cInf z) * φ z)
    ring

/-- **The incompressible limit on `Q_T`**, along a sequence for which the densities and the
fluxes converge weakly in `L²(Q_T)`. -/
theorem hele_shaw_core {G : ℝ → ℝ → ℝ} {H K : ℝ → ℝ} {β pH pB cB T : ℝ}
    (R : Reaction G H K β pH pB cB)
    {γs : ℕ → ℝ} (hγ1 : ∀ k, 1 < γs k) (hγ : Tendsto γs atTop atTop)
    {n₀ c₀ : ℕ → E d → ℝ} {n c : ℕ → ST d → ℝ} {gp gc : ℕ → ST d → E d}
    (S : ∀ k, IsWeakSolution (γs k) G H K cB T (n₀ k) (c₀ k) (n k) (c k) (gp k) (gc k))
    (hc : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ c k z ∧ c k z ≤ cB)
    (hp : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), n k z ^ γs k ≤ pH)
    {pInf cInf nI : ST d → ℝ} {g : ST d → E d}
    (hpm : AEStronglyMeasurable pInf (volume.restrict (Q d T)))
    (hcm : AEStronglyMeasurable cInf (volume.restrict (Q d T)))
    (hpc : Tendsto (fun k => eLpNorm (fun z => n k z ^ γs k - pInf z) 1
      (volume.restrict (Q d T))) atTop (𝓝 0))
    (hcc : Tendsto (fun k => eLpNorm (fun z => c k z - cInf z) 1
      (volume.restrict (Q d T))) atTop (𝓝 0))
    (hnI2 : MemLp nI 2 (volume.restrict (Q d T))) (hg2 : MemLp g 2 (volume.restrict (Q d T)))
    (hnw : WeakConv (volume.restrict (Q d T)) n nI)
    (hgw : ∀ ψ : ST d → E d, MemLp ψ 2 (volume.restrict (Q d T)) →
      Tendsto (fun k => ∫ z in Q d T, inner ℝ (n k z • gp k z) (ψ z)) atTop
        (𝓝 (∫ z in Q d T, inner ℝ (g z) (ψ z)))) :
    IsSpaceGrad T pInf g ∧ ∀ ζ : ST d → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Q d T →
      ∫ z in Q d T, (-(‖g z‖ ^ 2 * ζ z) - pInf z * dx ζ z (g z)
        + pInf z * G (pInf z) (cInf z) * ζ z) = 0 := by
  have hpH := R.pH_pos
  have hcB := R.cB_pos
  have setup := fun k => sol_n_setup (hγ1 k) R (S k) (hc k)
  choose N hN0 hnb hpb hn2 hp2 hni hΦ2 hr2 hri heqn using setup
  have hn0 : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ n k z := fun k => (S k).n_nonneg
  have hnle : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), n k z ≤ pH ^ (1 / γs k) := fun k =>
    (sol_n_range (hγ1 k) hpH (hn0 k) (hp k)).1
  have hnabs : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), |n k z| ≤ max 1 pH := fun k =>
    (sol_n_range (hγ1 k) hpH (hn0 k) (hp k)).2
  have hpk0 : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ n k z ^ γs k ∧ n k z ^ γs k ≤ pH :=
    fun k => by
      filter_upwards [hn0 k, hp k] with z h1 h2
      exact ⟨Real.rpow_nonneg h1 _, h2⟩
  have pm : ∀ k, AEStronglyMeasurable (fun z => n k z ^ γs k) (volume.restrict (Q d T)) :=
    fun k => (hp2 k).1
  have bpI : ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ pInf z ∧ pInf z ≤ pH :=
    ae_mem_Icc_of_tendsto_eLpNorm pm hpm hpk0 hpc
  have bcI : ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ cInf z ∧ cInf z ≤ cB :=
    ae_mem_Icc_of_tendsto_eLpNorm (fun k => (S k).c_meas) hcm hc hcc
  have hpi : ∀ k, Integrable (fun z => n k z ^ γs k) (volume.restrict (Q d T)) := fun k => by
    obtain ⟨M, hM⟩ := (S k).p_bound 1 le_rfl
    exact integrable_Q_of_slices (pm k) hM
  have ipI : Integrable pInf (volume.restrict (Q d T)) :=
    integrable_of_tendsto_eLpNorm hpi hpm hpc
  have absI : ∀ᵐ z ∂(volume.restrict (Q d T)), |pInf z| ≤ pH :=
    bpI.mono fun z hz => abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
  have absk : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), |n k z ^ γs k| ≤ pH := fun k =>
    (hpk0 k).mono fun z hz => abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
  have pI2 : MemLp pInf 2 (volume.restrict (Q d T)) := memLp_two_of_integrable_bdd ipI absI
  -- saturation and the bound `n_∞ ≤ 1`
  have hgap : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)),
      |n k z * n k z ^ γs k - n k z ^ γs k| ≤ (max 1 pH) ^ 2 / γs k := fun k => by
    filter_upwards [hn0 k, hp k] with z h1 h2
    exact rpow_gap (hγ1 k) h1 h2
  have hε : Tendsto (fun k => (max 1 pH) ^ 2 / γs k) atTop (𝓝 0) := hγ.const_div_atTop _
  have hsat : ∀ᵐ z ∂(volume.restrict (Q d T)), nI z * pInf z = pInf z :=
    ae_mul_eq_of_saturation hn2 hnabs hnI2 hnw hpi hpk0 hpm hpc hgap hε
  have hm : Tendsto (fun k => pH ^ (1 / γs k)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k => 1 / γs k) atTop (𝓝 0) := hγ.const_div_atTop 1
    have h1 : Tendsto (fun k => pH ^ (1 / γs k)) atTop (𝓝 (pH ^ (0 : ℝ))) :=
      ((Real.continuousAt_const_rpow (b := 0) hpH.ne').tendsto).comp h0
    rwa [Real.rpow_zero] at h1
  have hn1 : ∀ᵐ z ∂(volume.restrict (Q d T)), nI z ≤ 1 :=
    ae_le_one_of_weak hn2 hnI2 hnw hnle hm
  have hgrad : IsSpaceGrad T pInf g :=
    limit_grad hpH hγ1 hγ hn2 hnabs hnw hp2 (fun k => (S k).gp_L2) (fun k => (S k).gp_grad) hn0 hp
      hpi absk hpm ipI absI hpc hgw hsat
  have heqk : ∀ k, ∀ φ : ST d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q d T →
      ∫ z in Q d T, (-(n k z * dt φ z) + dx φ z (n k z • gp k z)
        - G (n k z ^ γs k) (c k z) * n k z * φ z) = 0 := fun k φ hφ hφc hφT => by
    have hφU : tsupport φ ⊆ Iio T ×ˢ (univ : Set (E d)) := fun z hz =>
      ⟨(mem_Q.1 (hφT hz)).2, mem_univ _⟩
    have hφ0 : ∀ x : E d, φ (0, x) = 0 := fun x =>
      image_eq_zero_of_notMem_tsupport fun hm => lt_irrefl (0 : ℝ) (mem_Q.1 (hφT hm)).1
    have h1 := heqn k φ hφ hφc hφU
    have h2 : ∫ x, n₀ k x * φ (0, x) = 0 := by simp [hφ0]
    rw [h2] at h1
    exact h1
  obtain ⟨rI2, heqI⟩ := limit_eq R hn2 hΦ2 hr2 heqk hnabs hnw hgw pm (fun k => (S k).c_meas) hpm
    hcm hpk0 hc bpI bcI hpc hcc hnI2 hg2
  -- complementarity
  refine ⟨hgrad, fun ζ hζ hζc hζT => ?_⟩
  obtain ⟨w, hwdef⟩ : ∃ w : ST d → ℝ, w = fun z => max (pInf z) 0 := ⟨_, rfl⟩
  have hw' : ∀ z, w z = max (pInf z) 0 := fun z => by rw [hwdef]
  have hwp : ∀ᵐ z ∂(volume.restrict (Q d T)), w z = pInf z := bpI.mono fun z hz => by
    rw [hw' z, max_eq_left hz.1]
  have w2 : MemLp w 2 (volume.restrict (Q d T)) :=
    MemLp.ae_eq (hwp.mono fun z hz => hz.symm) pI2
  have hwg : IsSpaceGrad T w g := by
    intro φ hφ hφc hφT v
    rw [← hgrad φ hφ hφc hφT v]
    refine integral_congr_ae (hwp.mono fun z hz => ?_)
    show w z * dx φ z v = pInf z * dx φ z v
    rw [hz]
  have hw0 : ∀ z, 0 ≤ w z := fun z => by
    rw [hw' z]
    exact le_max_right _ _
  have hsatw : ∀ᵐ z ∂(volume.restrict (Q d T)), nI z * w z = w z := by
    filter_upwards [hsat, hwp] with z h1 h2
    rw [h2]
    exact h1
  have key := complementarity_Q_gen hnI2 hg2 rI2 w2 hg2 hwg hw0 heqI hsatw hn1 hζ hζc hζT
  have pe : ∀ᵐ z ∂(volume.restrict (Q d T)),
      -(‖g z‖ ^ 2 * ζ z) - pInf z * dx ζ z (g z) + pInf z * G (pInf z) (cInf z) * ζ z
      = -(ζ z * inner ℝ (g z) (g z) + w z * dx ζ z (g z) - G (pInf z) (cInf z) * nI z * (ζ z * w z)) := by
    filter_upwards [hsat, hwp] with z h1 h2
    rw [h2, real_inner_self_eq_norm_sq]
    have e : G (pInf z) (cInf z) * nI z * (ζ z * pInf z)
        = G (pInf z) (cInf z) * ζ z * (nI z * pInf z) := by ring
    rw [e, h1]
    ring
  rw [integral_congr_ae pe, integral_neg, key, neg_zero]

/-- **The incompressible limit on `Q_T`.** -/
theorem hele_shaw_limit {G : ℝ → ℝ → ℝ} {H K : ℝ → ℝ} {β pH pB cB T C1 C2 : ℝ}
    (R : Reaction G H K β pH pB cB)
    {γs : ℕ → ℝ} (hγ1 : ∀ k, 1 < γs k) (hγ : Tendsto γs atTop atTop)
    {n₀ c₀ : ℕ → E d → ℝ} {n c : ℕ → ST d → ℝ} {gp gc : ℕ → ST d → E d}
    (S : ∀ k, IsWeakSolution (γs k) G H K cB T (n₀ k) (c₀ k) (n k) (c k) (gp k) (gc k))
    (hc : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ c k z ∧ c k z ≤ cB)
    (hp : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), n k z ^ γs k ≤ pH)
    (hmass : ∀ k, ∫ z in Q d T, n k z ≤ C1)
    (hen : ∀ k, ∫ z in Q d T, n k z * ‖gp k z‖ ^ 2 ≤ C2)
    {pInf cInf : ST d → ℝ}
    (hpm : AEStronglyMeasurable pInf (volume.restrict (Q d T)))
    (hcm : AEStronglyMeasurable cInf (volume.restrict (Q d T)))
    (hpc : Tendsto (fun k => eLpNorm (fun z => n k z ^ γs k - pInf z) 1
      (volume.restrict (Q d T))) atTop (𝓝 0))
    (hcc : Tendsto (fun k => eLpNorm (fun z => c k z - cInf z) 1
      (volume.restrict (Q d T))) atTop (𝓝 0)) :
    ∃ g : ST d → E d, MemLp g 2 (volume.restrict (Q d T)) ∧ IsSpaceGrad T pInf g ∧
      ∀ ζ : ST d → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Q d T →
        ∫ z in Q d T, (-(‖g z‖ ^ 2 * ζ z) - pInf z * dx ζ z (g z)
          + pInf z * G (pInf z) (cInf z) * ζ z) = 0 := by
  have hpH := R.pH_pos
  have hmx : (0 : ℝ) ≤ max 1 pH := le_trans zero_le_one (le_max_left _ _)
  have setup := fun k => sol_n_setup (hγ1 k) R (S k) (hc k)
  choose N hN0 hnb hpb hn2 hp2 hni hΦ2 hr2 hri heqn using setup
  have hn0 : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ n k z := fun k => (S k).n_nonneg
  have hnabs : ∀ k, ∀ᵐ z ∂(volume.restrict (Q d T)), |n k z| ≤ max 1 pH := fun k =>
    (sol_n_range (hγ1 k) hpH (hn0 k) (hp k)).2
  have hC1 : 0 ≤ C1 := (integral_nonneg_of_ae (hn0 0)).trans (hmass 0)
  have hC2 : 0 ≤ C2 := (integral_nonneg_of_ae ((hn0 0).mono fun z hz =>
    mul_nonneg hz (sq_nonneg ‖gp 0 z‖))).trans (hen 0)
  have bn : ∀ k, eLpNorm (n k) 2 (volume.restrict (Q d T))
      ≤ ENNReal.ofReal (Real.sqrt (max 1 pH * C1)) := fun k => by
    refine eLpNorm_two_le_of_integral_sq_le (Real.sqrt_nonneg _) (hn2 k) ?_
    rw [Real.sq_sqrt (mul_nonneg hmx hC1)]
    have i1 : Integrable (fun z => ‖n k z‖ ^ 2) (volume.restrict (Q d T)) :=
      (memLp_two_iff_integrable_sq_norm (hn2 k).1).1 (hn2 k)
    calc ∫ z in Q d T, ‖n k z‖ ^ 2 ≤ ∫ z in Q d T, max 1 pH * n k z := by
          refine integral_mono_ae i1 ((hni k).const_mul _) ?_
          filter_upwards [hn0 k, hnabs k] with z h1 h2
          show ‖n k z‖ ^ 2 ≤ max 1 pH * n k z
          rw [abs_of_nonneg h1] at h2
          rw [Real.norm_eq_abs, abs_of_nonneg h1, sq]
          exact mul_le_mul_of_nonneg_right h2 h1
      _ = max 1 pH * ∫ z in Q d T, n k z := integral_const_mul _ _
      _ ≤ max 1 pH * C1 := mul_le_mul_of_nonneg_left (hmass k) hmx
  have bΦ : ∀ k, eLpNorm (fun z => n k z • gp k z) 2 (volume.restrict (Q d T))
      ≤ ENNReal.ofReal (Real.sqrt (max 1 pH * C2)) := fun k => by
    refine eLpNorm_two_le_of_integral_sq_le (Real.sqrt_nonneg _) (hΦ2 k) ?_
    rw [Real.sq_sqrt (mul_nonneg hmx hC2)]
    have i1 : Integrable (fun z => ‖n k z • gp k z‖ ^ 2) (volume.restrict (Q d T)) :=
      (memLp_two_iff_integrable_sq_norm (hΦ2 k).1).1 (hΦ2 k)
    have i2 : Integrable (fun z => n k z * ‖gp k z‖ ^ 2) (volume.restrict (Q d T)) :=
      Integrable.bdd_mul (c := max 1 pH)
        ((memLp_two_iff_integrable_sq_norm (S k).gp_L2.1).1 (S k).gp_L2) (hn2 k).1
        ((hnabs k).mono fun z hz => by rwa [Real.norm_eq_abs])
    calc ∫ z in Q d T, ‖n k z • gp k z‖ ^ 2
        ≤ ∫ z in Q d T, max 1 pH * (n k z * ‖gp k z‖ ^ 2) := by
          refine integral_mono_ae i1 (i2.const_mul _) ?_
          filter_upwards [hn0 k, hnabs k] with z h1 h2
          show ‖n k z • gp k z‖ ^ 2 ≤ max 1 pH * (n k z * ‖gp k z‖ ^ 2)
          rw [abs_of_nonneg h1] at h2
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1]
          calc (n k z * ‖gp k z‖) ^ 2 = n k z * (n k z * ‖gp k z‖ ^ 2) := by ring
            _ ≤ max 1 pH * (n k z * ‖gp k z‖ ^ 2) :=
                mul_le_mul_of_nonneg_right h2 (mul_nonneg h1 (sq_nonneg _))
      _ = max 1 pH * ∫ z in Q d T, n k z * ‖gp k z‖ ^ 2 := integral_const_mul _ _
      _ ≤ max 1 pH * C2 := mul_le_mul_of_nonneg_left (hen k) hmx
  obtain ⟨φ1, g, hφ1, hg2, hgw⟩ := exists_weak_subseq (μ := volume.restrict (Q d T))
    (Real.sqrt_nonneg (max 1 pH * C2)) hΦ2 bΦ
  obtain ⟨φ2, nI, hφ2, hnI2, hnw⟩ := exists_weak_subseq_real (μ := volume.restrict (Q d T))
    (Real.sqrt_nonneg (max 1 pH * C1)) (fun k => hn2 (φ1 k)) (fun k => bn (φ1 k))
  have hσ : Tendsto (fun k => φ1 (φ2 k)) atTop atTop :=
    hφ1.tendsto_atTop.comp hφ2.tendsto_atTop
  have core := hele_shaw_core R (γs := fun k => γs (φ1 (φ2 k))) (fun k => hγ1 _) (hγ.comp hσ)
    (n₀ := fun k => n₀ (φ1 (φ2 k))) (c₀ := fun k => c₀ (φ1 (φ2 k)))
    (n := fun k => n (φ1 (φ2 k))) (c := fun k => c (φ1 (φ2 k)))
    (gp := fun k => gp (φ1 (φ2 k))) (gc := fun k => gc (φ1 (φ2 k)))
    (fun k => S _) (fun k => hc _) (fun k => hp _) hpm hcm (hpc.comp hσ) (hcc.comp hσ) hnI2 hg2
    hnw (fun ψ hψ => (hgw ψ hψ).comp hφ2.tendsto_atTop)
  exact ⟨g, hg2, core.1, core.2⟩

end Limit

end OMA.TG

end M_Limit

section M_Main

/-!
TG-14. The main theorem: the complementarity relation for the incompressible limit.

* `spaceGrad_unique`: weak spatial gradients in `L²(Q_T)` are unique.
* `init_mass`: the initial densities are integrable, with a uniform bound on their mass.
* `limit_on_slab`: the limit on a slab `Q_T`.
* `main_thm`: the statement of the problem.
-/

namespace OMA.TG

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2003_10731
open scoped ENNReal NNReal ContDiff


section Main

variable {d : ℕ}

/-- Weak spatial gradients in `L²(Q_T)` are unique. -/
theorem spaceGrad_unique {T : ℝ} {f : ST d → ℝ} {g₁ g₂ : ST d → E d}
    (m1 : MemLp g₁ 2 (volume.restrict (Q d T))) (m2 : MemLp g₂ 2 (volume.restrict (Q d T)))
    (h1 : IsSpaceGrad T f g₁) (h2 : IsSpaceGrad T f g₂) :
    ∀ᵐ z ∂(volume.restrict (Q d T)), g₁ z = g₂ z := by
  have hQ := measurableSet_Q (d := d) T
  have key : ∀ v : E d, ∀ᵐ z : ST d, z ∈ Q d T → inner ℝ (g₁ z - g₂ z) v = 0 := fun v => by
    have mF : MemLp (fun z => inner ℝ (g₁ z - g₂ z) v) 2 (volume.restrict (Q d T)) :=
      (m1.sub m2).inner_const v
    have mF' : MemLp ((Q d T).indicator fun z => inner ℝ (g₁ z - g₂ z) v) 2 volume :=
      (memLp_indicator_iff_restrict hQ).2 mF
    have hloc : LocallyIntegrableOn ((Q d T).indicator fun z => inner ℝ (g₁ z - g₂ z) v)
        (Q d T) volume := (mF'.locallyIntegrable (by norm_num)).locallyIntegrableOn _
    have hz : ∀ φ : ST d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q d T →
        ∫ z, φ z • (Q d T).indicator (fun z => inner ℝ (g₁ z - g₂ z) v) z = 0 := by
      intro φ hφ hφc hφT
      have e1 := h1 φ hφ hφc hφT v
      have e2 := h2 φ hφ hφc hφT v
      have i1 : Integrable (fun z => inner ℝ (g₁ z) v * φ z) (volume.restrict (Q d T)) :=
        integrable_mul_cont (m1.inner_const v) hφ.continuous hφc
      have i2 : Integrable (fun z => inner ℝ (g₂ z) v * φ z) (volume.restrict (Q d T)) :=
        integrable_mul_cont (m2.inner_const v) hφ.continuous hφc
      have pe : ∀ z, φ z • (Q d T).indicator (fun z => inner ℝ (g₁ z - g₂ z) v) z
          = (Q d T).indicator (fun z => inner ℝ (g₁ z) v * φ z - inner ℝ (g₂ z) v * φ z) z :=
        fun z => by
          by_cases hzQ : z ∈ Q d T
          · rw [indicator_of_mem hzQ, indicator_of_mem hzQ, inner_sub_left, smul_eq_mul]
            ring
          · rw [indicator_of_notMem hzQ, indicator_of_notMem hzQ, smul_zero]
      rw [integral_congr_ae (Eventually.of_forall pe), integral_indicator hQ, integral_sub i1 i2]
      linarith
    have h0 := (isOpen_Q (d := d) T).ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hz
    filter_upwards [h0] with z hz1 hzQ
    have h3 := hz1 hzQ
    rwa [indicator_of_mem hzQ] at h3
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (E d)
  have hall : ∀ᵐ z : ST d, ∀ v ∈ D, z ∈ Q d T → inner ℝ (g₁ z - g₂ z) v = 0 :=
    (ae_ball_iff hDc).2 fun v _ => key v
  refine (ae_restrict_iff' hQ).2 (hall.mono fun z hz hzQ => ?_)
  have hcont : Continuous fun v : E d => inner ℝ (g₁ z - g₂ z) v :=
    continuous_const.inner continuous_id
  have hfun := Continuous.ext_on hDd hcont (continuous_const (y := (0 : ℝ)))
    (fun v hv => hz v hv hzQ)
  have h3 : inner ℝ (g₁ z - g₂ z) (g₁ z - g₂ z) = 0 := congr_fun hfun (g₁ z - g₂ z)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h3)

/-- The initial densities are integrable, with a uniform bound on their mass. -/
theorem init_mass {G : ℝ → ℝ → ℝ} {H K : ℝ → ℝ} {pH cB : ℝ} (hpH : 0 < pH)
    {n₀ c₀ : ℝ → E d → ℝ} {nLim cLim : E d → ℝ}
    (I : InitialFamily G H K pH cB n₀ c₀ nLim cLim) :
    ∃ M0 : ℝ, ∀ γ : ℝ, 1 < γ → Integrable (n₀ γ) volume ∧ ∫ x, n₀ γ x ≤ M0 := by
  obtain ⟨Rad, hRad⟩ := I.support
  obtain ⟨b, hbdef⟩ : ∃ b : E d → ℝ,
      b = (closedBall (0 : E d) Rad).indicator (fun _ => max 1 pH) := ⟨_, rfl⟩
  have ib : Integrable b volume := by
    rw [hbdef]
    exact ((continuous_const (y := max 1 pH)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E d) Rad)).integrable_indicator measurableSet_closedBall
  have hle : ∀ γ : ℝ, 1 < γ → ∀ᵐ x : E d, n₀ γ x ≤ b x ∧ ‖n₀ γ x‖ ≤ b x := fun γ hγ => by
    filter_upwards [I.n_range γ hγ] with x hx
    by_cases hxR : x ∈ closedBall (0 : E d) Rad
    · have h1 : b x = max 1 pH := by
        rw [hbdef, indicator_of_mem hxR]
      have h2 : n₀ γ x ≤ max 1 pH := hx.2.trans (rpow_inv_le_max hγ hpH)
      rw [h1, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact ⟨h2, h2⟩
    · have h1 : b x = 0 := by
        rw [hbdef, indicator_of_notMem hxR]
      have h2 : n₀ γ x = 0 := hRad γ hγ x (by
        by_contra hle
        exact hxR (mem_closedBall_zero_iff.2 (not_lt.mp hle)))
      rw [h1, h2, norm_zero]
      exact ⟨le_rfl, le_rfl⟩
  refine ⟨∫ x, b x, fun γ hγ => ?_⟩
  have hi : Integrable (n₀ γ) volume :=
    ib.mono' (I.n_meas γ hγ) ((hle γ hγ).mono fun x hx => hx.2)
  exact ⟨hi, integral_mono_ae hi ib ((hle γ hγ).mono fun x hx => hx.1)⟩

/-- **The incompressible limit on a slab `Q_T`.** -/
theorem limit_on_slab {G : ℝ → ℝ → ℝ} {H K : ℝ → ℝ} {β pH pB cB : ℝ}
    (R : Reaction G H K β pH pB cB) {n₀ c₀ : ℝ → E d → ℝ} {nLim cLim : E d → ℝ}
    (I : InitialFamily G H K pH cB n₀ c₀ nLim cLim) {n c : ℝ → ST d → ℝ}
    (hsol : ∀ γ : ℝ, 1 < γ → ∀ T : ℝ, 0 < T → ∃ gp gc : ST d → E d,
      IsWeakSolution γ G H K cB T (n₀ γ) (c₀ γ) (n γ) (c γ) gp gc)
    {γs : ℕ → ℝ} (hγ1 : ∀ k, 1 < γs k) (hγ : Tendsto γs atTop atTop)
    {pInf cInf : ST d → ℝ} {T : ℝ} (hT : 0 < T)
    (hpm : AEStronglyMeasurable pInf (volume.restrict (Q d T)))
    (hcm : AEStronglyMeasurable cInf (volume.restrict (Q d T)))
    (hpc : Tendsto (fun k => eLpNorm (fun z => n (γs k) z ^ γs k - pInf z) 1
      (volume.restrict (Q d T))) atTop (𝓝 0))
    (hcc : Tendsto (fun k => eLpNorm (fun z => c (γs k) z - cInf z) 1
      (volume.restrict (Q d T))) atTop (𝓝 0)) :
    ∃ g : ST d → E d, MemLp g 2 (volume.restrict (Q d T)) ∧ IsSpaceGrad T pInf g ∧
      ∀ ζ : ST d → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Q d T →
        ∫ z in Q d T, (-(‖g z‖ ^ 2 * ζ z) - pInf z * dx ζ z (g z)
          + pInf z * G (pInf z) (cInf z) * ζ z) = 0 := by
  have hs := fun k => hsol (γs k) (hγ1 k) (T + 3) (by linarith)
  choose gp gc S using hs
  obtain ⟨M0, hM0⟩ := init_mass R.pH_pos I
  have U := fun k => sol_uniform (hγ1 k) R (S k) (I.n_meas _ (hγ1 k)) (I.n_range _ (hγ1 k))
    (hM0 _ (hγ1 k)).1 (hM0 _ (hγ1 k)).2 (I.c_meas _ (hγ1 k)) (I.c_range _ (hγ1 k)) hT
  exact hele_shaw_limit R hγ1 hγ (n₀ := fun k => n₀ (γs k)) (c₀ := fun k => c₀ (γs k))
    (n := fun k => n (γs k)) (c := fun k => c (γs k)) (gp := gp) (gc := gc)
    (fun k => weakSol_mono (S k) (by linarith)) (fun k => (U k).1) (fun k => (U k).2.1)
    (fun k => (U k).2.2.1) (fun k => (U k).2.2.2) hpm hcm hpc hcc

/-- **Main theorem** (David–Perthame, Theorem 1.1): the complementarity relation. -/
theorem main_thm :
    ∀ (d : ℕ) (G : ℝ → ℝ → ℝ) (H K : ℝ → ℝ) (β pH pB cB : ℝ)
      (n₀ c₀ : ℝ → E d → ℝ) (nLim cLim : E d → ℝ) (n c : ℝ → ST d → ℝ),
      0 < d →
      Reaction G H K β pH pB cB →
      InitialFamily G H K pH cB n₀ c₀ nLim cLim →
      (∀ γ : ℝ, 1 < γ → ∀ T : ℝ, 0 < T → ∃ gp gc : ST d → E d,
        IsWeakSolution γ G H K cB T (n₀ γ) (c₀ γ) (n γ) (c γ) gp gc) →
      ∀ (γs : ℕ → ℝ) (pInf cInf : ST d → ℝ),
        (∀ k, 1 < γs k) → Tendsto γs atTop atTop →
        AEStronglyMeasurable pInf (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set (E d)))) →
        AEStronglyMeasurable cInf (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set (E d)))) →
        (∀ T : ℝ, 0 < T → Tendsto
          (fun k => eLpNorm (fun z => n (γs k) z ^ γs k - pInf z) 1 (volume.restrict (Q d T)))
          atTop (𝓝 0)) →
        (∀ T : ℝ, 0 < T → Tendsto
          (fun k => eLpNorm (fun z => c (γs k) z - cInf z) 1 (volume.restrict (Q d T)))
          atTop (𝓝 0)) →
        ∃ g : ST d → E d,
          (∀ T : ℝ, 0 < T → MemLp g 2 (volume.restrict (Q d T)) ∧ IsSpaceGrad T pInf g) ∧
          ∀ ζ : ST d → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
            tsupport ζ ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set (E d)) →
            ∫ z in Ioi (0 : ℝ) ×ˢ (univ : Set (E d)),
              (-(‖g z‖ ^ 2 * ζ z) - pInf z * dx ζ z (g z) + pInf z * G (pInf z) (cInf z) * ζ z)
              = 0 := by
  intro d G H K β pH pB cB n₀ c₀ nLim cLim n c _ R I hsol γs pInf cInf hγ1 hγ hpm hcm hpc hcc
  have hQsub : ∀ T : ℝ, Q d T ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set (E d)) := fun T z hz =>
    ⟨(mem_Q.1 hz).1, mem_univ _⟩
  have slabN : ∀ m : ℕ, ∃ g : ST d → E d, MemLp g 2 (volume.restrict (Q d ((m : ℝ) + 1)))
      ∧ IsSpaceGrad ((m : ℝ) + 1) pInf g ∧
      ∀ ζ : ST d → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Q d ((m : ℝ) + 1) →
        ∫ z in Q d ((m : ℝ) + 1), (-(‖g z‖ ^ 2 * ζ z) - pInf z * dx ζ z (g z)
          + pInf z * G (pInf z) (cInf z) * ζ z) = 0 := fun m => by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact limit_on_slab R I hsol hγ1 hγ hm
      (hpm.mono_measure (Measure.restrict_mono (hQsub _) le_rfl))
      (hcm.mono_measure (Measure.restrict_mono (hQsub _) le_rfl)) (hpc _ hm) (hcc _ hm)
  choose gs hgs2 hgsg hgsc using slabN
  obtain ⟨g, hgdef⟩ : ∃ g : ST d → E d, g = fun z => gs ⌊z.1⌋₊ z := ⟨_, rfl⟩
  have hg' : ∀ z, g z = gs ⌊z.1⌋₊ z := fun z => by rw [hgdef]
  have agree : ∀ m : ℕ, ∀ᵐ z ∂(volume.restrict (Q d ((m : ℝ) + 1))), g z = gs m z := by
    intro m
    have h1 : ∀ j : ℕ, j ≤ m → ∀ᵐ z ∂(volume.restrict (Q d ((j : ℝ) + 1))),
        gs j z = gs m z := fun j hj => by
      have hle : (j : ℝ) + 1 ≤ (m : ℝ) + 1 := by
        have : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj
        linarith
      exact spaceGrad_unique (hgs2 j)
        ((hgs2 m).mono_measure (Measure.restrict_mono (Q_subset hle) le_rfl)) (hgsg j)
        (IsSpaceGrad.mono (hgsg m) hle)
    have h2 : ∀ᵐ z : ST d, ∀ j : ℕ, j ≤ m → z ∈ Q d ((j : ℝ) + 1) → gs j z = gs m z := by
      rw [ae_all_iff]
      intro j
      by_cases hj : j ≤ m
      · exact ((ae_restrict_iff' (measurableSet_Q _)).1 (h1 j hj)).mono fun z hz _ => hz
      · exact Eventually.of_forall fun z h => absurd h hj
    refine (ae_restrict_iff' (measurableSet_Q _)).2 (h2.mono fun z hz hzQ => ?_)
    have hz1 := mem_Q.1 hzQ
    have hfl : ⌊z.1⌋₊ ≤ m := by
      have h3 : ⌊z.1⌋₊ < m + 1 := (Nat.floor_lt hz1.1.le).2 (by
        push_cast
        exact hz1.2)
      omega
    have hzj : z ∈ Q d ((⌊z.1⌋₊ : ℝ) + 1) := mem_Q.2 ⟨hz1.1, Nat.lt_floor_add_one z.1⟩
    rw [hg' z]
    exact hz _ hfl hzj
  refine ⟨g, fun T hT => ?_, fun ζ hζ hζc hζT => ?_⟩
  · have hlt : T < (⌊T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one T
    have hQT : Q d T ⊆ Q d ((⌊T⌋₊ : ℝ) + 1) := Q_subset hlt.le
    have ag := ae_restrict_of_ae_restrict_of_subset hQT (agree ⌊T⌋₊)
    refine ⟨((hgs2 ⌊T⌋₊).mono_measure (Measure.restrict_mono hQT le_rfl)).ae_eq
      (ag.mono fun z hz => hz.symm), ?_⟩
    intro φ hφ hφc hφT v
    rw [IsSpaceGrad.mono (hgsg ⌊T⌋₊) hlt.le φ hφ hφc hφT v]
    congr 1
    refine integral_congr_ae (ag.mono fun z hz => ?_)
    show inner ℝ (gs ⌊T⌋₊ z) v * φ z = inner ℝ (g z) v * φ z
    rw [hz]
  · obtain ⟨C, hC⟩ := hζc.isCompact.isBounded.exists_norm_le
    have hsub : tsupport ζ ⊆ Q d ((⌊C⌋₊ : ℝ) + 1) := fun z hz => by
      have h1 : z.1 ≤ C := (le_abs_self z.1).trans
        ((Real.norm_eq_abs z.1).symm.le.trans ((norm_fst_le z).trans (hC z hz)))
      exact mem_Q.2 ⟨(hζT hz).1, lt_of_le_of_lt h1 (Nat.lt_floor_add_one C)⟩
    have hmeas : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set (E d))) :=
      measurableSet_Ioi.prod MeasurableSet.univ
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero hmeas (hQsub ((⌊C⌋₊ : ℝ) + 1))
      (fun z hz => by
        have hn : z ∉ tsupport ζ := fun hm => hz.2 (hsub hm)
        have h1 : ζ z = 0 := image_eq_zero_of_notMem_tsupport hn
        have h2 : fderiv ℝ ζ z = 0 := fderiv_of_notMem_tsupport ℝ hn
        simp [dx, h1, h2])]
    refine Eq.trans ?_ (hgsc ⌊C⌋₊ ζ hζ hζc hsub)
    refine integral_congr_ae ((agree ⌊C⌋₊).mono fun z hz => ?_)
    show -(‖g z‖ ^ 2 * ζ z) - pInf z * dx ζ z (g z) + pInf z * G (pInf z) (cInf z) * ζ z
      = -(‖gs ⌊C⌋₊ z‖ ^ 2 * ζ z) - pInf z * dx ζ z (gs ⌊C⌋₊ z)
        + pInf z * G (pInf z) (cInf z) * ζ z
    rw [hz]

end Main

end OMA.TG

end M_Main

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10731.main := OMA.TG.main_thm
