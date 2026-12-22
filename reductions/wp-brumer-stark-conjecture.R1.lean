import OMAStatements.S_wp_brumer_stark_conjecture

/-!
Reduction wp-brumer-stark-conjecture.R1 of Brumer–Stark conjecture

Source: https://en.wikipedia.org/wiki/Brumer–Stark_conjecture
Credit: @iancbaer

Brumer–Stark conjecture (Tate form) on Stickelberger annihilation of fractional ideals by
anti-units generating abelian Kummer extensions, step R1: Artin symbol normalization, analytic-
continuation uniqueness of partial zeta values on `ℂ \ {1}` and Stickelberger integers at `s = 0`,
primitive `W`-th roots of unity in `K` (`W = Units.torsionOrder K`), unconditional Kummer triviality
`AbelianRootExtension k K (α ^ W) W`, complete unconditional proof when `I = 1` or when the
Stickelberger valuation vanishes at all finite primes, and the Galois-degree parity split (`Odd |G|`
vs `Even |G|`, matching Dasgupta–Kakde vs the `2`-primary part).

What this file proves unconditionally:
1. Artin Symbol & Partial Zeta Uniqueness Foundations:
   - `artin_one`: `artin k K (1 : Ideal (𝓞 k)) = 1`.
   - `partialZeta_unique_on_compl_one` & `partialZeta_zero_unique`: since `{s : ℂ | s ≠ 1}` is open
     and connected in `ℂ` (`dim_ℝ ℂ = 2 > 1`) and any two continuations `Z₁, Z₂` satisfying
     `IsPartialZeta k K S Zᵢ` are complex-analytic on `ℂ \ {1}` and agree on the open half-plane
     `{s : ℂ | 1 < s.re}` around `s = 2`, the identity theorem forces `Z₁ σ s = Z₂ σ s` for every
     `s ≠ 1` and in particular `Z₁ σ 0 = Z₂ σ 0`.
   - `torsionOrder_cast_ne_zero` & `stickelberger_int_unique`: since `0 < Units.torsionOrder K`,
     the Stickelberger integer family `n : (K ≃ₐ[k] K) → ℤ` satisfying `(W : ℂ) * Z σ 0 = n σ` is
     uniquely determined by `(k, K, S)`.
2. Roots of Unity & Kummer Triviality for `W`-th Powers in `K`:
   - `torsion_norm_eq_one`: every torsion unit `u ∈ Units.torsion K` has archimedean norm `1` under
     every complex embedding `φ : K →+* ℂ`.
   - `exists_isPrimitiveRoot_torsionOrder` & `pow_torsionOrder_eq_one_mem_range`: the finite cyclic
     group `Units.torsion K` of order `W = Units.torsionOrder K` furnishes a primitive `W`-th root
     of unity `ζ ∈ K`, so in every field extension `L / K`, every root of `r ^ W = 1` already lies
     in `Set.range (algebraMap K L)`.
   - `abelian_of_adjoin_mem_range`, `abelianRootExtension_pow_torsionOrder`, and
     `abelianRootExtension_one`: whenever `r ∈ Set.range (algebraMap K L)` and
     `Algebra.adjoin K {r} = ⊤`, `IsScalarTower.toAlgHom k K L` is an isomorphism `K ≃ₐ[k] L`,
     transferring both `IsGalois k K` and commutativity of `Gal(K/k)` to `L / k`; hence
     `AbelianRootExtension k K (α ^ W) W` holds for all `α : K`, and in particular for `ε = 1`.
3. Complete Unconditional Proof for `I = 1` and Trivial Stickelberger Divisors:
   - `brumer_stark_of_stickelberger_count_zero` & `brumer_stark_one`: whenever the Stickelberger
     valuation vanishes at all primes `v` of `𝓞 K` (including `I = 1` and `n = 0`), `ε = 1`
     unconditionally satisfies all three Brumer–Stark conditions.
4. Decomposition into Two Independent Sub-goals for Non-Unit Ideals (`I ≠ 0 ∧ I ≠ 1`):
   - `H1`: Odd-degree abelian extensions `Odd (Nat.card (K ≃ₐ[k] K))` (proved away from `2` by
     Dasgupta–Kakde, Annals of Mathematics 197, 2023).
   - `H2`: Even-degree abelian extensions `Even (Nat.card (K ≃ₐ[k] K))` (the `2`-primary part).
-/

namespace OMA.R_wp_brumer_stark_conjecture_R1

open NumberField IsDedekindDomain Classical OMA.S_wp_brumer_stark_conjecture
open scoped nonZeroDivisors

/-- The Artin symbol of the unit ideal `(1 : Ideal (𝓞 k))` is the identity automorphism `1`. -/
private lemma artin_one (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] :
    artin k K (1 : Ideal (𝓞 k)) = 1 := by
  rw [artin, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

/-- Analytic-continuation uniqueness on `ℂ \ {1}`: any two families satisfying `IsPartialZeta`
agree at every `s ≠ 1`. -/
private lemma partialZeta_unique_on_compl_one (k K : Type) [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] (S : Finset (Ideal (𝓞 k)))
    {Z₁ Z₂ : (K ≃ₐ[k] K) → ℂ → ℂ}
    (hZ₁ : IsPartialZeta k K S Z₁) (hZ₂ : IsPartialZeta k K S Z₂)
    (σ : K ≃ₐ[k] K) {s : ℂ} (hs : s ≠ 1) :
    Z₁ σ s = Z₂ σ s := by
  have hU : ({z : ℂ | z ≠ 1} : Set ℂ) = ({1}ᶜ : Set ℂ) := by
    ext z
    simp
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hd₁ : DifferentiableOn ℂ (Z₁ σ) ({1}ᶜ : Set ℂ) := by
    simpa only [← hU] using (hZ₁ σ).1
  have hd₂ : DifferentiableOn ℂ (Z₂ σ) ({1}ᶜ : Set ℂ) := by
    simpa only [← hU] using (hZ₂ σ).1
  have han₁ : AnalyticOnNhd ℂ (Z₁ σ) ({1}ᶜ : Set ℂ) :=
    hd₁.analyticOnNhd isOpen_compl_singleton
  have han₂ : AnalyticOnNhd ℂ (Z₂ σ) ({1}ᶜ : Set ℂ) :=
    hd₂.analyticOnNhd isOpen_compl_singleton
  have hev : Z₁ σ =ᶠ[nhds (2 : ℂ)] Z₂ σ := by
    refine Filter.eventually_of_mem ?_ (fun t (ht : 1 < t.re) => ?_)
    · exact (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re)
    · rw [(hZ₁ σ).2 t ht, (hZ₂ σ).2 t ht]
  have hs' : s ∈ ({1}ᶜ : Set ℂ) := hs
  exact han₁.eqOn_of_preconnected_of_eventuallyEq han₂ hpc h2 hev hs'

/-- Uniqueness of partial zeta values at `s = 0`. -/
private lemma partialZeta_zero_unique (k K : Type) [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] (S : Finset (Ideal (𝓞 k)))
    {Z₁ Z₂ : (K ≃ₐ[k] K) → ℂ → ℂ}
    (hZ₁ : IsPartialZeta k K S Z₁) (hZ₂ : IsPartialZeta k K S Z₂)
    (σ : K ≃ₐ[k] K) :
    Z₁ σ 0 = Z₂ σ 0 :=
  partialZeta_unique_on_compl_one k K S hZ₁ hZ₂ σ zero_ne_one

/-- The torsion order `W = Units.torsionOrder K` is nonzero in `ℂ`. -/
private lemma torsionOrder_cast_ne_zero (K : Type) [Field K] [NumberField K] :
    (Units.torsionOrder K : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Units.torsionOrder_ne_zero K)

/-- Uniqueness of the Stickelberger integer coefficients `n σ = W * ζ_S(0, σ)` across all
analytic continuations `Z`. -/
private lemma stickelberger_int_unique (k K : Type) [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] (S : Finset (Ideal (𝓞 k)))
    {Z₁ Z₂ : (K ≃ₐ[k] K) → ℂ → ℂ} {n₁ n₂ : (K ≃ₐ[k] K) → ℤ}
    (hZ₁ : IsPartialZeta k K S Z₁) (hZ₂ : IsPartialZeta k K S Z₂)
    (hn₁ : ∀ σ, (Units.torsionOrder K : ℂ) * Z₁ σ 0 = n₁ σ)
    (hn₂ : ∀ σ, (Units.torsionOrder K : ℂ) * Z₂ σ 0 = n₂ σ) :
    n₁ = n₂ := by
  funext σ
  apply Int.cast_injective (α := ℂ)
  rw [← hn₁ σ, ← hn₂ σ, partialZeta_zero_unique k K S hZ₁ hZ₂ σ]

/-- Every torsion unit of `𝓞 K` is an anti-unit (archimedean absolute value `1` at every complex
embedding `φ : K →+* ℂ`). -/
private lemma torsion_norm_eq_one (K : Type) [Field K] [NumberField K]
    {u : (𝓞 K)ˣ} (hu : u ∈ Units.torsion K) (φ : K →+* ℂ) :
    ‖φ (u : K)‖ = 1 := by
  have hfin : IsOfFinOrder u := by
    rwa [Units.torsion, CommGroup.mem_torsion] at hu
  exact (((φ.comp (algebraMap (𝓞 K) K)).toMonoidHom.comp (Units.coeHom (𝓞 K))).isOfFinOrder
    hfin).norm_eq_one

/-- Every number field `K` contains a primitive `(Units.torsionOrder K)`-th root of unity. -/
private lemma exists_isPrimitiveRoot_torsionOrder (K : Type) [Field K] [NumberField K] :
    ∃ ζ : K, IsPrimitiveRoot ζ (Units.torsionOrder K) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Units.torsion K, orderOf μ = Units.torsionOrder K :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  exact ⟨algebraMap (𝓞 K) K ((μ : (𝓞 K)ˣ) : 𝓞 K),
    hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)⟩

/-- Because `K` already contains all `(Units.torsionOrder K)`-th roots of unity, every solution
`r ^ Units.torsionOrder K = 1` in any field extension `L / K` lies in `Set.range (algebraMap K L)`. -/
private lemma pow_torsionOrder_eq_one_mem_range (K L : Type) [Field K] [NumberField K]
    [Field L] [Algebra K L] {r : L} (hr : r ^ Units.torsionOrder K = 1) :
    r ∈ Set.range (algebraMap K L) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_torsionOrder K
  have hζL : IsPrimitiveRoot (algebraMap K L ζ) (Units.torsionOrder K) :=
    hζ.map_of_injective (algebraMap K L).injective
  obtain ⟨i, _, hi⟩ := hζL.eq_pow_of_pow_eq_one hr
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

/-- If `L / K` is generated over `K` by an element `r ∈ Set.range (algebraMap K L)`, then `L ≃ₐ[k] K`,
so `L / k` inherits `IsGalois` and abelian Galois group from `K / k`. -/
private lemma abelian_of_adjoin_mem_range (k K L : Type) [Field k] [Field K] [Algebra k K]
    [IsGalois k K] (hcomm : ∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ)
    [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L] {r : L}
    (hr : r ∈ Set.range (algebraMap K L)) (hadj : Algebra.adjoin K ({r} : Set L) = ⊤) :
    IsGalois k L ∧ ∀ f g : L ≃ₐ[k] L, f * g = g * f := by
  have hr_bot : r ∈ (⊥ : Subalgebra K L) := Algebra.mem_bot.mpr hr
  have hle_bot : Algebra.adjoin K ({r} : Set L) ≤ ⊥ :=
    Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hr_bot)
  have htop_bot : (⊤ : Subalgebra K L) = ⊥ :=
    eq_bot_iff.mpr (hadj ▸ hle_bot)
  have hbij : Function.Bijective (algebraMap K L) :=
    (Algebra.bijective_algebraMap_iff (R := K) (A := L)).mpr htop_bot
  have hbij_alg : Function.Bijective (IsScalarTower.toAlgHom k K L) := by
    rwa [IsScalarTower.coe_toAlgHom']
  let e : K ≃ₐ[k] L := AlgEquiv.ofBijective (IsScalarTower.toAlgHom k K L) hbij_alg
  refine ⟨IsGalois.of_algEquiv e, ?_⟩
  intro f g
  apply e.autCongr.symm.injective
  rw [map_mul, map_mul, hcomm]

/-- For every `α : K`, adjoining any `W`-th root of `α ^ W` (`W = Units.torsionOrder K`) yields the
trivial extension `L ≃ₐ[k] K`, which is abelian Galois over `k`. -/
private lemma abelianRootExtension_pow_torsionOrder (k K : Type) [Field k] [Field K]
    [NumberField K] [Algebra k K] [IsGalois k K]
    (hcomm : ∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ) (α : K) :
    AbelianRootExtension k K (α ^ Units.torsionOrder K) (Units.torsionOrder K) := by
  intro L _ _ _ _ r hr hadj
  apply abelian_of_adjoin_mem_range k K L hcomm _ hadj
  by_cases hα : α = 0
  · rw [hα, zero_pow (Units.torsionOrder_ne_zero K), map_zero] at hr
    have hr0 : r = 0 := (pow_eq_zero_iff (Units.torsionOrder_ne_zero K)).mp hr
    exact ⟨0, by rw [map_zero, hr0]⟩
  · have hαL : algebraMap K L α ≠ 0 :=
      (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hα
    have hdiv : (r / algebraMap K L α) ^ Units.torsionOrder K = 1 := by
      rw [div_pow, hr, map_pow, div_self (pow_ne_zero _ hαL)]
    obtain ⟨β, hβ⟩ := pow_torsionOrder_eq_one_mem_range K L hdiv
    exact ⟨β * α, by rw [map_mul, hβ, div_mul_cancel₀ _ hαL]⟩

/-- Unconditional proof of `AbelianRootExtension k K (1 : K) (Units.torsionOrder K)`. -/
private lemma abelianRootExtension_one (k K : Type) [Field k] [Field K] [NumberField K]
    [Algebra k K] [IsGalois k K] (hcomm : ∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ) :
    AbelianRootExtension k K (1 : K) (Units.torsionOrder K) := by
  simpa only [one_pow] using abelianRootExtension_pow_torsionOrder k K hcomm (1 : K)

/-- Complete unconditional proof of the Brumer–Stark conclusion whenever the Stickelberger valuation
vanishes at every finite prime `v` of `𝓞 K` (including `n = 0`). -/
private lemma brumer_stark_of_stickelberger_count_zero (k K : Type) [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] [IsGalois k K]
    (hcomm : ∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ)
    (n : (K ≃ₐ[k] K) → ℤ) (I : FractionalIdeal (𝓞 K)⁰ K)
    (hzero : ∀ v : HeightOneSpectrum (𝓞 K),
      (∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
        (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) = 0) :
    ∃ ε : K, (∀ φ : K →+* ℂ, ‖φ ε‖ = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 K),
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ ε) =
          ∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
            (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ∧
      AbelianRootExtension k K ε (Units.torsionOrder K) := by
  refine ⟨(1 : K), ?_, ?_, abelianRootExtension_one k K hcomm⟩
  · intro φ
    rw [map_one, norm_one]
  · intro v
    rw [FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one, hzero v]

/-- Complete unconditional proof of the Brumer–Stark conjecture for the unit fractional ideal
`I = 1`. -/
private lemma brumer_stark_one (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] [IsGalois k K] (hcomm : ∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ)
    (n : (K ≃ₐ[k] K) → ℤ) :
    ∃ ε : K, (∀ φ : K →+* ℂ, ‖φ ε‖ = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 K),
        FractionalIdeal.count K v
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ ε) =
          ∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
            (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v)
            (1 : FractionalIdeal (𝓞 K)⁰ K)) ∧
      AbelianRootExtension k K ε (Units.torsionOrder K) := by
  apply brumer_stark_of_stickelberger_count_zero k K hcomm n 1
  intro v
  simp [FractionalIdeal.count_one]

/-- Odd-degree abelian extensions `Odd (Nat.card (K ≃ₐ[k] K))` for non-unit fractional ideals `I`
with non-trivial Stickelberger divisor (the away-from-`2` regime of Dasgupta–Kakde). -/
def H1 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K], (∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ) →
    Odd (Nat.card (K ≃ₐ[k] K)) →
    ∀ S : Finset (Ideal (𝓞 k)),
      (∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥) →
      (∀ p : Ideal (𝓞 k), p.IsPrime → p ≠ ⊥ → IsRamified k K p → p ∈ S) →
      2 ≤ Fintype.card (InfinitePlace k) + S.card →
    ∀ Z : (K ≃ₐ[k] K) → ℂ → ℂ, IsPartialZeta k K S Z →
    ∀ n : (K ≃ₐ[k] K) → ℤ, (∀ σ, (Units.torsionOrder K : ℂ) * Z σ 0 = n σ) →
    ∀ I : FractionalIdeal (𝓞 K)⁰ K, I ≠ 0 → I ≠ 1 →
      (∃ v : HeightOneSpectrum (𝓞 K),
        (∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
          (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ≠ 0) →
      ∃ ε : K, (∀ φ : K →+* ℂ, ‖φ ε‖ = 1) ∧
        (∀ v : HeightOneSpectrum (𝓞 K),
          FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ ε) =
            ∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
              (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ∧
        AbelianRootExtension k K ε (Units.torsionOrder K)

/-- Even-degree abelian extensions `Even (Nat.card (K ≃ₐ[k] K))` for non-unit fractional ideals `I`
with non-trivial Stickelberger divisor (the `2`-primary Brumer–Stark regime). -/
def H2 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K], (∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ) →
    Even (Nat.card (K ≃ₐ[k] K)) →
    ∀ S : Finset (Ideal (𝓞 k)),
      (∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥) →
      (∀ p : Ideal (𝓞 k), p.IsPrime → p ≠ ⊥ → IsRamified k K p → p ∈ S) →
      2 ≤ Fintype.card (InfinitePlace k) + S.card →
    ∀ Z : (K ≃ₐ[k] K) → ℂ → ℂ, IsPartialZeta k K S Z →
    ∀ n : (K ≃ₐ[k] K) → ℤ, (∀ σ, (Units.torsionOrder K : ℂ) * Z σ 0 = n σ) →
    ∀ I : FractionalIdeal (𝓞 K)⁰ K, I ≠ 0 → I ≠ 1 →
      (∃ v : HeightOneSpectrum (𝓞 K),
        (∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
          (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ≠ 0) →
      ∃ ε : K, (∀ φ : K →+* ℂ, ‖φ ε‖ = 1) ∧
        (∀ v : HeightOneSpectrum (𝓞 K),
          FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ ε) =
            ∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
              (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ∧
        AbelianRootExtension k K ε (Units.torsionOrder K)

theorem main : H1 → H2 → type_of% @OMA.S_wp_brumer_stark_conjecture.main := by
  intro h1 h2 k K _ _ _ _ _ _ hcomm S hS_prime hS_ram hS_card Z hZ n hn I hI0
  by_cases hI1 : I = 1
  · rw [hI1]
    exact brumer_stark_one k K hcomm n
  · by_cases hzero : ∀ v : HeightOneSpectrum (𝓞 K),
        (∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
          (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) = 0
    · exact brumer_stark_of_stickelberger_count_zero k K hcomm n I hzero
    · have hnonzero : ∃ v : HeightOneSpectrum (𝓞 K),
          (∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
            (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ≠ 0 :=
        not_forall.mp hzero
      rcases Nat.even_or_odd (Nat.card (K ≃ₐ[k] K)) with heven | hodd
      · exact h2 k K hcomm heven S hS_prime hS_ram hS_card Z hZ n hn I hI0 hI1 hnonzero
      · exact h1 k K hcomm hodd S hS_prime hS_ram hS_card Z hZ n hn I hI0 hI1 hnonzero

end OMA.R_wp_brumer_stark_conjecture_R1
