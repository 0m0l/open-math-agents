import OMAReductions.R_wp_furstenberg_R1_H2_R1_H1_R1

/-!
# Proof of `OMA.R_wp_furstenberg_R1_H2_R1_H1_R1.H1` (Lyons 1988 Fourier-Decay Rigidity)

Proves unconditionally that no singular `(×2, ×3)`-invariant probability measure `μ` on
`Circle1 = AddCircle (1 : ℝ)` can have Fourier-Stieltjes coefficients decaying to `0` along
either `2 ^ k * n` or `3 ^ k * n` for every nonzero integer frequency `n ≠ 0` (in particular,
no singular `(×2, ×3)`-invariant probability measure is Rajchman).

Proof outline:
1. Character multiplicativity `fourier n (mulBy m x) = fourier (m * n) x`.
2. Measure-preserving invariance implies `∫ fourier (m ^ k * n) dμ = ∫ fourier n dμ` for
   `m ∈ {2, 3}` and all `k : ℕ`.
3. Uniqueness of limits in `ℂ` forces `∫ fourier n dμ = 0` for all `n ≠ 0`, matching the
   Fourier coefficients of normalized Haar measure `volume` on `Circle1` (whose nonzero
   coefficients vanish by half-period translation invariance `fourier_add_half_inv_index`).
4. Stone-Weierstrass density (`span_fourier_closure_eq_top`) extends integral equality from
   trigonometric polynomials to all `f : C(Circle1, ℂ)` and hence all real bounded continuous
   functions `Circle1 →ᵇ ℝ`.
5. Borel measure uniqueness (`ext_of_forall_integral_eq_of_IsFiniteMeasure`) yields `μ = volume`,
   contradicting `μ ⟂ₘ volume` and `IsProbabilityMeasure μ`.
-/

namespace OMA.P_wp_furstenberg_R1_H2_R1_H1_R1_H1

open MeasureTheory OMA.S_wp_furstenberg

private lemma fourier_mulBy (m : ℕ) (n : ℤ) (x : Circle1) :
    @fourier (1 : ℝ) n (mulBy m x) = @fourier (1 : ℝ) ((m : ℤ) * n) x := by
  simp only [mulBy, fourier_apply]
  congr 1
  rw [← natCast_zsmul, ← mul_zsmul, mul_comm]

private lemma integral_fourier_mul (m : ℕ) {μ : Measure Circle1}
    (hm : MeasurePreserving (mulBy m) μ μ) (n : ℤ) :
    ∫ x : Circle1, @fourier (1 : ℝ) ((m : ℤ) * n) x ∂μ =
      ∫ x : Circle1, @fourier (1 : ℝ) n x ∂μ := by
  have hcomp :
      (fun x : Circle1 => @fourier (1 : ℝ) ((m : ℤ) * n) x) =
      (fun x : Circle1 => @fourier (1 : ℝ) n (mulBy m x)) := by
    funext x
    exact (fourier_mulBy m n x).symm
  rw [hcomp]
  have hmap :=
    integral_map hm.measurable.aemeasurable
      ((@fourier (1 : ℝ) n).continuous.aestronglyMeasurable (μ := Measure.map (mulBy m) μ))
  rw [hm.map_eq] at hmap
  exact hmap.symm

private lemma integral_fourier_pow_mul (m : ℕ) {μ : Measure Circle1}
    (hm : MeasurePreserving (mulBy m) μ μ) (n : ℤ) :
    ∀ k : ℕ,
      ∫ x : Circle1, @fourier (1 : ℝ) ((m : ℤ) ^ k * n) x ∂μ =
        ∫ x : Circle1, @fourier (1 : ℝ) n x ∂μ
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', mul_assoc, integral_fourier_mul m hm ((m : ℤ) ^ k * n)]
      exact integral_fourier_pow_mul m hm n k

private lemma integral_fourier_eq_zero_of_decay {μ : Measure Circle1}
    (h₂ : MeasurePreserving (mulBy 2) μ μ) (h₃ : MeasurePreserving (mulBy 3) μ μ)
    {n : ℤ}
    (hdec :
      Filter.Tendsto (fun k : ℕ => ∫ x : Circle1, @fourier (1 : ℝ) ((2 : ℤ) ^ k * n) x ∂μ)
          Filter.atTop (nhds 0) ∨
      Filter.Tendsto (fun k : ℕ => ∫ x : Circle1, @fourier (1 : ℝ) ((3 : ℤ) ^ k * n) x ∂μ)
          Filter.atTop (nhds 0)) :
    ∫ x : Circle1, @fourier (1 : ℝ) n x ∂μ = 0 := by
  rcases hdec with h2 | h3
  · have hconst :
        (fun k : ℕ => ∫ x : Circle1, @fourier (1 : ℝ) ((2 : ℤ) ^ k * n) x ∂μ) =
        fun _ => ∫ x : Circle1, @fourier (1 : ℝ) n x ∂μ := by
      funext k
      exact integral_fourier_pow_mul 2 h₂ n k
    rw [hconst] at h2
    exact tendsto_nhds_unique tendsto_const_nhds h2
  · have hconst :
        (fun k : ℕ => ∫ x : Circle1, @fourier (1 : ℝ) ((3 : ℤ) ^ k * n) x ∂μ) =
        fun _ => ∫ x : Circle1, @fourier (1 : ℝ) n x ∂μ := by
      funext k
      exact integral_fourier_pow_mul 3 h₃ n k
    rw [hconst] at h3
    exact tendsto_nhds_unique tendsto_const_nhds h3

private lemma integral_fourier_volume_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ x : Circle1, @fourier (1 : ℝ) n x ∂(volume : Measure Circle1) = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let c : Circle1 := ↑((1 : ℝ) / 2 / n)
  have hshift :
      ∫ x : Circle1, @fourier (1 : ℝ) n (x + c) ∂(volume : Measure Circle1) =
        ∫ x : Circle1, @fourier (1 : ℝ) n x ∂(volume : Measure Circle1) :=
    integral_add_right_eq_self (fun x : Circle1 => @fourier (1 : ℝ) n x) c
  have hneg :
      (fun x : Circle1 => @fourier (1 : ℝ) n (x + c)) =
        fun x : Circle1 => -(@fourier (1 : ℝ) n x) := by
    funext x
    exact fourier_add_half_inv_index hn zero_lt_one x
  rw [hneg, integral_neg] at hshift
  have h2 : (2 : ℂ) * (∫ x : Circle1, @fourier (1 : ℝ) n x ∂(volume : Measure Circle1)) = 0 := by
    linear_combination -hshift
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma integral_fourier_zero_eq_one (ν : Measure Circle1) [IsProbabilityMeasure ν] :
    ∫ x : Circle1, @fourier (1 : ℝ) 0 x ∂ν = 1 := by
  have h1 : (fun x : Circle1 => @fourier (1 : ℝ) 0 x) = fun _ => (1 : ℂ) := by
    funext x
    exact fourier_zero
  rw [h1, integral_const]
  simp

private lemma norm_integral_continuous_le (ρ : Measure Circle1) [IsProbabilityMeasure ρ]
    (h : C(Circle1, ℂ)) :
    ‖∫ x : Circle1, h x ∂ρ‖ ≤ ‖h‖ := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  calc
    ‖∫ x : Circle1, h x ∂ρ‖ ≤ ∫ x : Circle1, ‖h x‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x : Circle1, ‖h‖ ∂ρ := by
        apply integral_mono
        · exact h.continuous.norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact integrable_const _
        · intro x
          exact ContinuousMap.norm_coe_le_norm h x
    _ = ‖h‖ := by simp

private lemma integral_continuous_eq_of_fourier_eq {μ ν : Measure Circle1}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h_eq : ∀ n : ℤ,
      ∫ x : Circle1, @fourier (1 : ℝ) n x ∂μ = ∫ x : Circle1, @fourier (1 : ℝ) n x ∂ν)
    (f : C(Circle1, ℂ)) :
    ∫ x : Circle1, f x ∂μ = ∫ x : Circle1, f x ∂ν := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hspan :
      ∀ g ∈ Submodule.span ℂ (Set.range (@fourier (1 : ℝ))),
        ∫ x : Circle1, g x ∂μ = ∫ x : Circle1, g x ∂ν := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨n, rfl⟩
      exact h_eq n
    · simp
    · intro f₁ f₂ _ _ hf₁ hf₂
      have i1μ : Integrable (fun x : Circle1 => f₁ x) μ :=
        f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have i2μ : Integrable (fun x : Circle1 => f₂ x) μ :=
        f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have i1ν : Integrable (fun x : Circle1 => f₁ x) ν :=
        f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have i2ν : Integrable (fun x : Circle1 => f₂ x) ν :=
        f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∫ x : Circle1, (f₁ x + f₂ x) ∂μ = ∫ x : Circle1, (f₁ x + f₂ x) ∂ν
      rw [integral_add i1μ i2μ, integral_add i1ν i2ν, hf₁, hf₂]
    · intro c f₁ _ hf₁
      change ∫ x : Circle1, (c • f₁ x) ∂μ = ∫ x : Circle1, (c • f₁ x) ∂ν
      rw [integral_smul, integral_smul, hf₁]
  have hmem :
      f ∈ closure (Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) : Set C(Circle1, ℂ)) := by
    have htop : (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure = ⊤ :=
      span_fourier_closure_eq_top
    have hf : f ∈ (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure := by
      rw [htop]
      trivial
    exact hf
  by_contra hne
  have hpos : 0 < ‖(∫ x : Circle1, f x ∂μ) - (∫ x : Circle1, f x ∂ν)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set ε := ‖(∫ x : Circle1, f x ∂μ) - (∫ x : Circle1, f x ∂ν)‖
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / 2) (half_pos hpos)
  rw [dist_eq_norm] at hdist
  have hfμ : Integrable (fun x : Circle1 => f x) μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgμ : Integrable (fun x : Circle1 => g x) μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfν : Integrable (fun x : Circle1 => f x) ν :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgν : Integrable (fun x : Circle1 => g x) ν :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff :
      (∫ x : Circle1, f x ∂μ) - (∫ x : Circle1, f x ∂ν) =
      (∫ x : Circle1, (f - g) x ∂μ) - (∫ x : Circle1, (f - g) x ∂ν) := by
    have hsubμ :
        ∫ x : Circle1, (f - g) x ∂μ = (∫ x : Circle1, f x ∂μ) - ∫ x : Circle1, g x ∂μ :=
      integral_sub hfμ hgμ
    have hsubν :
        ∫ x : Circle1, (f - g) x ∂ν = (∫ x : Circle1, f x ∂ν) - ∫ x : Circle1, g x ∂ν :=
      integral_sub hfν hgν
    rw [hsubμ, hsubν, hspan g hg]
    ring
  have hlt : ε < ε :=
    calc
      ε = ‖(∫ x : Circle1, (f - g) x ∂μ) - (∫ x : Circle1, (f - g) x ∂ν)‖ := by rw [← hdiff]
      _ ≤ ‖∫ x : Circle1, (f - g) x ∂μ‖ + ‖∫ x : Circle1, (f - g) x ∂ν‖ := norm_sub_le _ _
      _ ≤ ‖f - g‖ + ‖f - g‖ :=
          add_le_add (norm_integral_continuous_le μ (f - g))
            (norm_integral_continuous_le ν (f - g))
      _ < ε / 2 + ε / 2 := add_lt_add hdist hdist
      _ = ε := add_halves ε
  exact lt_irrefl ε hlt

private lemma measure_eq_volume_of_fourier_decay {μ : Measure Circle1} [IsProbabilityMeasure μ]
    (h₂ : MeasurePreserving (mulBy 2) μ μ) (h₃ : MeasurePreserving (mulBy 3) μ μ)
    (hdec : ∀ n : ℤ, n ≠ 0 →
      Filter.Tendsto (fun k : ℕ => ∫ x : Circle1, @fourier (1 : ℝ) ((2 : ℤ) ^ k * n) x ∂μ)
          Filter.atTop (nhds 0) ∨
      Filter.Tendsto (fun k : ℕ => ∫ x : Circle1, @fourier (1 : ℝ) ((3 : ℤ) ^ k * n) x ∂μ)
          Filter.atTop (nhds 0)) :
    μ = volume := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have : IsProbabilityMeasure (volume : Measure Circle1) :=
    ⟨by simpa only [ENNReal.ofReal_one] using AddCircle.measure_univ (1 : ℝ)⟩
  have h_eq : ∀ n : ℤ,
      ∫ x : Circle1, @fourier (1 : ℝ) n x ∂μ =
        ∫ x : Circle1, @fourier (1 : ℝ) n x ∂(volume : Measure Circle1) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [integral_fourier_zero_eq_one μ, integral_fourier_zero_eq_one volume]
    · rw [integral_fourier_eq_zero_of_decay h₂ h₃ (hdec n hn),
        integral_fourier_volume_eq_zero hn]
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  let fC : C(Circle1, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hC :
      ∫ x : Circle1, (f x : ℂ) ∂μ =
        ∫ x : Circle1, (f x : ℂ) ∂(volume : Measure Circle1) :=
    integral_continuous_eq_of_fourier_eq h_eq fC
  rw [integral_complex_ofReal, integral_complex_ofReal] at hC
  exact Complex.ofReal_injective hC

end OMA.P_wp_furstenberg_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_wp_furstenberg_R1_H2_R1_H1_R1.H1 := by
  intro μ hμ h₂ h₃ _herg _hatom hsing hdec
  have : MeasureTheory.IsProbabilityMeasure μ := hμ
  have hEq : μ = MeasureTheory.volume :=
    OMA.P_wp_furstenberg_R1_H2_R1_H1_R1_H1.measure_eq_volume_of_fourier_decay h₂ h₃ hdec
  rw [← hEq] at hsing
  have hzero : μ = 0 := (MeasureTheory.Measure.MutuallySingular.self_iff μ).mp hsing
  have huniv : μ Set.univ = 1 := MeasureTheory.IsProbabilityMeasure.measure_univ
  rw [hzero] at huniv
  simp at huniv
