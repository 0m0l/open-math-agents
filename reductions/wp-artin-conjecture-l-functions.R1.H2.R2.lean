import OMAReductions.R_wp_artin_conjecture_l_functions_R1

-- Reduction wp-artin-conjecture-l-functions.R1.H2.R2 of the two-dimensional Artin step.
-- Credit: @William7743
namespace OMA.R_wp_artin_conjecture_l_functions_R1_H2_R2

open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions

open scoped Classical

/-- Entire numerator and denominator for the Euler product of the explicit
quadratic factors. The denominator has no zeros in the convergence half-plane. -/
def H1 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ)),
    Function.Injective ρ → IsIrreducibleRep ρ → (∃ g, ρ g ≠ 1) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, 
          let Iq := q.inertia (M ≃ₐ[K] M)
          let a := (Nat.card Iq : ℂ)⁻¹ * ∑ τ : Iq, LinearMap.trace ℂ _ (ρ (σ * τ))
          let b := if Iq = ⊥ then LinearMap.det (ρ σ) else 0
          let t := (Ideal.absNorm p.asIdeal : ℂ)^(-s)
          f p s = (1 - a * t + b * t^2)⁻¹) →
        ∃ N D : ℂ → ℂ, Differentiable ℂ N ∧ Differentiable ℂ D ∧
          ∀ z : ℂ, 1 < z.re → D z ≠ 0 ∧ N z = (∏' p, f p z) * D z

/-- At a zero of a denominator of multiplicity k in the closed left region,
the first k Taylor coefficients of its numerator vanish. -/
def H2 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ)),
    Function.Injective ρ → IsIrreducibleRep ρ → (∃ g, ρ g ≠ 1) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) →
        ∀ N D : ℂ → ℂ, Differentiable ℂ N → Differentiable ℂ D →
          (∀ z : ℂ, 1 < z.re → D z ≠ 0 ∧ N z = (∏' p, f p z) * D z) →
          ∀ z : ℂ, z.re ≤ 1 → D z = 0 → ∀ k : ℕ,
            analyticOrderAt D z = k → ∀ i < k, iteratedDeriv i N z = 0

open scoped Classical

section
variable {K M : Type} [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M]
variable (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ)) (q : Ideal (𝓞 M))

theorem inertia_fixed (g : q.inertia (M ≃ₐ[K] M)) :
    ρ g * inertiaProjection ρ q = inertiaProjection ρ q := by
  classical
  rw [OMA.R_wp_artin_conjecture_l_functions_R1.projection_subgroup]
  rw [Algebra.mul_smul_comm, Finset.mul_sum]
  simp only [← map_mul]
  congr 1
  exact (Group.mulLeft_bijective g).sum_comp (fun a : q.inertia (M ≃ₐ[K] M) => ρ a)

theorem trace_on_inertia (σ : M ≃ₐ[K] M) :
    LinearMap.trace ℂ _ (ρ σ ∘ₗ inertiaProjection ρ q) =
      (Nat.card (q.inertia (M ≃ₐ[K] M)) : ℂ)⁻¹ *
        ∑ τ : q.inertia (M ≃ₐ[K] M), LinearMap.trace ℂ _ (ρ (σ * τ)) := by
  classical
  change LinearMap.trace ℂ _ (ρ σ * inertiaProjection ρ q) = _
  rw [OMA.R_wp_artin_conjecture_l_functions_R1.projection_subgroup,
    Algebra.mul_smul_comm, Finset.mul_sum, map_smul, map_sum]
  simp only [map_mul,smul_eq_mul]

theorem det_on_inertia (hinj : Function.Injective ρ) (σ : M ≃ₐ[K] M) :
    LinearMap.det (ρ σ ∘ₗ inertiaProjection ρ q) =
      if q.inertia (M ≃ₐ[K] M) = ⊥ then LinearMap.det (ρ σ) else 0 := by
  classical
  split_ifs with h
  · have hp : inertiaProjection ρ q = 1 := by
      rw [OMA.R_wp_artin_conjecture_l_functions_R1.projection_subgroup, h]
      simp
      have hone : ((default : (⊥ : Subgroup (M ≃ₐ[K] M))) : M ≃ₐ[K] M) = 1 := (default : (⊥ : Subgroup (M ≃ₐ[K] M))).property
      rw [hone, map_one]
    simp [hp]
  · suffices he : LinearMap.det (inertiaProjection ρ q) = 0 by simp [LinearMap.det_comp,he]
    by_contra hdet
    have hker : LinearMap.ker (inertiaProjection ρ q) = ⊥ := by
      by_contra hk
      exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)
    have hsur := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
    apply h
    apply le_antisymm _ bot_le
    intro g hg
    change g = 1
    apply hinj
    rw [map_one]
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := hsur v
    exact LinearMap.congr_fun (inertia_fixed ρ q ⟨g,hg⟩) x

end

open Filter Topology Set

theorem det_quadratic (A : Module.End ℂ (Fin 2 → ℂ)) (t : ℂ) :
    LinearMap.det (1 - t • A) =
      1 - LinearMap.trace ℂ _ A * t + LinearMap.det A * t^2 := by
  let b := Pi.basisFun ℂ (Fin 2)
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b A,
    LinearMap.trace_eq_matrix_trace ℂ b]
  rw [map_sub, map_smul, LinearMap.toMatrix_one]
  generalize LinearMap.toMatrix b b A = B
  simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two, Matrix.diag]
  ring

/-- A denominator nonzero at 2 has finite order at every point by analytic continuation. -/
theorem denom_order_finite {D : ℂ → ℂ} (hd : Differentiable ℂ D) (h2 : D 2 ≠ 0) (z : ℂ) :
    analyticOrderAt D z ≠ ⊤ := by
  have h : AnalyticOnNhd ℂ D Set.univ := fun w _ => hd.analyticAt w
  apply h.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ (2 : ℂ))
    (Set.mem_univ z)
  rw [(hd.analyticAt 2).analyticOrderAt_eq_zero.mpr h2]
  simp

theorem quotient_entire {N D : ℂ → ℂ} (hn : Differentiable ℂ N) (hd : Differentiable ℂ D)
    (hfree : ∀ z : ℂ, 1 < z.re → D z ≠ 0)
    (hjets : ∀ z : ℂ, z.re ≤ 1 → D z = 0 → ∀ k : ℕ,
      analyticOrderAt D z = k → ∀ i < k, iteratedDeriv i N z = 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z, D z ≠ 0 → F z = N z / D z := by
  have hm : MeromorphicOn (N / D) Set.univ :=
    fun z _ => (hn.analyticAt z).meromorphicAt.div (hd.analyticAt z).meromorphicAt
  refine ⟨toMeromorphicNFOn (N / D) Set.univ, ?_, ?_⟩
  · intro z
    apply AnalyticAt.differentiableAt
    apply ((meromorphicNFOn_toMeromorphicNFOn (N / D) Set.univ) (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_toMeromorphicNFOn hm (Set.mem_univ z),
      meromorphicOrderAt_div (hn.analyticAt z).meromorphicAt (hd.analyticAt z).meromorphicAt,
      (hn.analyticAt z).meromorphicOrderAt_eq, (hd.analyticAt z).meromorphicOrderAt_eq]
    have hd' := denom_order_finite hd (hfree 2 (by norm_num)) z
    obtain ⟨k,hk₀⟩ := WithTop.ne_top_iff_exists.mp hd'
    have hk : (k : ℕ∞) = analyticOrderAt D z := hk₀
    have hle : (k : ℕ∞) ≤ analyticOrderAt N z := by
      by_cases hz : D z = 0
      · apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hn.analyticAt z)).mpr
        exact hjets z (le_of_not_gt (fun h => hfree z h hz)) hz k hk.symm
      · have hz' := (hd.analyticAt z).analyticOrderAt_eq_zero.mpr hz
        rw [← hk] at hz'
        rw [hz']
        exact (show 0 ≤ analyticOrderAt N z from bot_le)
    rw [← hk, ENat.map_natCast]
    cases he : analyticOrderAt N z with
    | top => simp
    | coe j =>
      rw [he] at hle
      have hkj : k ≤ j := by exact_mod_cast hle
      rw [ENat.map_natCast]
      exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr (show (k : ℤ) ≤ j by exact_mod_cast hkj))
  · intro z hz
    have h := ((hn.analyticAt z).div (hd.analyticAt z) hz).meromorphicNFAt
    simp [toMeromorphicNFOn, hm, toMeromorphicNFAt_eq_self.mpr h]

theorem jets_necessary {N D F : ℂ → ℂ} (hn : Differentiable ℂ N) (hd : Differentiable ℂ D)
    (hf : Differentiable ℂ F) (h : ∀ z : ℂ, 1 < z.re → N z = F z * D z)
    (z : ℂ) (k : ℕ) (hk : analyticOrderAt D z = k) :
    ∀ i < k, iteratedDeriv i N z = 0 := by
  have eq : N = F * D := by
    have hN : AnalyticOnNhd ℂ N Set.univ := fun w _ => hn.analyticAt w
    have hFD : AnalyticOnNhd ℂ (F * D) Set.univ := fun w _ => (hf.mul hd).analyticAt w
    apply hN.eq_of_eventuallyEq hFD (z₀ := (2 : ℂ))
    have he : ∀ᶠ w : ℂ in 𝓝 2, 1 < w.re := Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))
    filter_upwards [he] with w hw using h w hw
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hn.analyticAt z)).mp
  rw [eq, analyticOrderAt_mul (hf.analyticAt z) (hd.analyticAt z), hk]
  exact le_add_self

theorem main : H1 → H2 → OMA.R_wp_artin_conjecture_l_functions_R1.H2 := by
  intro hquot hcancel K M _ _ _ _ _ _ _ ρ hinj hirr hnon f hf
  obtain ⟨N,D,hn,hd,hreq⟩ := hquot K M ρ hinj hirr hnon f (by
    intro p q σ hq hqp hσ s
    rw [hf p q σ hq hqp hσ s, localFactor, det_quadratic,
      trace_on_inertia ρ q σ, det_on_inertia ρ q hinj σ])
  obtain ⟨F,hF,hmatch⟩ := quotient_entire hn hd (fun z hz => (hreq z hz).1)
    (hcancel K M ρ hinj hirr hnon f hf N D hn hd hreq)
  refine ⟨F,hF,fun z hz => ?_⟩
  rw [hmatch z (hreq z hz).1, (hreq z hz).2]
  exact mul_div_cancel_right₀ _ (hreq z hz).1

/-- An entire continuation forces cancellation for every entire quotient
presentation of the Euler product, not just for one chosen denominator. -/
theorem cancellation_necessary (h : OMA.R_wp_artin_conjecture_l_functions_R1.H2) : H2 := by
  intro K M _ _ _ _ _ _ _ ρ hinj hirr hnon f hf N D hn hd hreq z _ _ k hk
  obtain ⟨F,hF,hmatch⟩ := h K M ρ hinj hirr hnon f hf
  exact jets_necessary hn hd hF (fun w hw => by rw [hmatch w hw]; exact (hreq w hw).2) z k hk

theorem quotient_necessary (h : OMA.R_wp_artin_conjecture_l_functions_R1.H2) : H1 := by
  intro K M _ _ _ _ _ _ _ ρ hinj hirr hnon f hf
  obtain ⟨F,hF,hmatch⟩ := h K M ρ hinj hirr hnon f (by
    intro p q σ hq hqp hσ s
    rw [localFactor, det_quadratic, trace_on_inertia ρ q σ, det_on_inertia ρ q hinj σ]
    exact hf p q σ hq hqp hσ s)
  exact ⟨F,fun _ => 1,hF,differentiable_const _,fun z hz => ⟨one_ne_zero,by simpa using hmatch z hz⟩⟩

end OMA.R_wp_artin_conjecture_l_functions_R1_H2_R2
