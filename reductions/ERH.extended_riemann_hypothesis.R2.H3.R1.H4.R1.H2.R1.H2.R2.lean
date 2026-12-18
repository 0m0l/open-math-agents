import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
# Descent to Galois number fields via the normal closure (non-real-closed, non-abelian case)

`ERH.extended_riemann_hypothesis.R2.H3.R1.H4.R1.H2.R1.H2` asks that, for every number field `K`
of degree `> 2` which embeds in no cyclotomic field and is not stable under complex conjugation
(in the sense `¬ ∀ x, ∃ y, ∀ φ, φ y = conj (φ x)`), every Dedekind zeta continuation `Z` is
zero-free on the upper half-strip `1 / 2 < Re s < 1`, `0 ≤ Im s`.

This file proves that it suffices to treat number fields `L` that are Galois over `ℚ` and satisfy
the same three side conditions, granted the Aramata–Brauer divisibility for Galois pairs.

* The normal closure `L` of `K / ℚ` (inside an algebraic closure of `K`) is a Galois number field
  and Galois over `K`.
* `[L : ℚ] ≥ [K : ℚ] > 2`, since `K → L` is an injective `ℚ`-linear map.
* `L` embeds in no cyclotomic field: composing with `K → L` would embed `K`.
* `L` is not stable under complex conjugation: if it were, the conjugate `y ∈ L` of an element
  `x ∈ K` is fixed by `Gal(L / K)` (because `φ ∘ σ` is again an embedding), hence lies in `K`,
  and every embedding of `K` extends to `L`, so `K` would be stable under conjugation too.
* If `ζ_L = ζ_K · F` on `Re s > 1` with `F` entire, then `Z · F` is a Dedekind zeta continuation
  for `L`, so a zero of `Z` in the half-strip is a zero of a continuation of `ζ_L` there.

Hypotheses:
* `H1`: the half-strip statement for Galois number fields with the three side conditions;
* `H2`: the Aramata–Brauer divisibility for Galois pairs `K ⊆ L` with `L / ℚ` Galois.
-/

open NumberField

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1_H2_R2

private theorem galoisClosure_exists (K : Type) [Field K] [NumberField K] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : IsGalois K L) (_ : FiniteDimensional K L), IsGalois ℚ L := by
  let Ω := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have : Normal ℚ Ω :=
    normal_iff.mpr fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  let N : IntermediateField ℚ Ω := IntermediateField.normalClosure ℚ K Ω
  have : Normal ℚ N := normalClosure.normal ℚ K Ω
  have : FiniteDimensional ℚ N := normalClosure.is_finiteDimensional ℚ K Ω
  have : NumberField N := ⟨⟩
  have hG : IsGalois ℚ N := IsGalois.mk
  have : IsGalois K N := IsGalois.tower_top_of_isGalois ℚ K N
  have : FiniteDimensional K N := Module.Finite.of_restrictScalars_finite ℚ K N
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hG⟩

/-- Complex-conjugation stability descends from a Galois extension `L / K` to `K`. -/
private theorem conjStable_descend (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (hL : ∀ x : L, ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x)) :
    ∀ x : K, ∃ y : K, ∀ ψ : K →+* ℂ, ψ y = star (ψ x) := by
  intro x
  obtain ⟨y, hy⟩ := hL (algebraMap K L x)
  let φ₀ : L →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom
  have hfix : ∀ σ : Gal(L/K), σ y = y := by
    intro σ
    apply φ₀.injective
    have h1 : φ₀ (σ y) = star (φ₀ (σ (algebraMap K L x))) := hy (φ₀.comp (σ : L →+* L))
    rw [AlgEquiv.commutes] at h1
    rw [h1, hy φ₀]
  have hbot : y ∈ (⊥ : IntermediateField K L) := (IsGalois.mem_bot_iff_fixed y).2 hfix
  obtain ⟨y₀, rfl⟩ := IntermediateField.mem_bot.1 hbot
  refine ⟨y₀, fun ψ => ?_⟩
  let _ : Algebra K ℂ := ψ.toAlgebra
  let φ : L →ₐ[K] ℂ := IsAlgClosed.lift (R := K) (S := L) (M := ℂ)
  have hφ : ∀ a : K, φ (algebraMap K L a) = ψ a := fun a => φ.commutes a
  rw [← hφ, ← hφ]
  exact hy φ.toRingHom

/-- Zero-freeness on the upper half-strip `1 / 2 < Re s < 1` for Galois number fields of degree
`> 2` that embed in no cyclotomic field and are not stable under complex conjugation. -/
def H1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], 2 < Module.finrank ℚ L →
    (¬ ∃ n : ℕ, 0 < n ∧ Nonempty (L →ₐ[ℚ] CyclotomicField n ℚ)) →
    (¬ ∀ x : L, ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x)) →
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta L Z →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → Z s ≠ 0

/-- Aramata–Brauer: for a Galois pair `K ⊆ L` with `L / ℚ` Galois, `ζ_L / ζ_K` is entire. -/
def H2 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [IsGalois ℚ L],
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z : ℂ, 1 < z.re → dedekindZeta L z = dedekindZeta K z * F z

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ hdeg hcyc hconj Z hZ s hre hlt him hzero
  obtain ⟨L, iF, iN, iA, iGK, iFD, iGQ⟩ := galoisClosure_exists K
  let ι : K →ₐ[ℚ] L := (algebraMap K L).toRatAlgHom
  have hdegL : 2 < Module.finrank ℚ L :=
    lt_of_lt_of_le hdeg
      (LinearMap.finrank_le_finrank_of_injective (f := ι.toLinearMap) ι.injective)
  have hcycL : ¬ ∃ n : ℕ, 0 < n ∧ Nonempty (L →ₐ[ℚ] CyclotomicField n ℚ) := by
    rintro ⟨n, hn, ⟨g⟩⟩
    exact hcyc ⟨n, hn, ⟨g.comp ι⟩⟩
  have hconjL : ¬ ∀ x : L, ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x) :=
    fun hL => hconj (conjStable_descend K L hL)
  obtain ⟨F, hF, hEq⟩ := h2 K L
  have hZL : ERH.IsDedekindZeta L (fun z => Z z * F z) := by
    refine ⟨hZ.1.mul hF.differentiableOn, fun z hz => ?_⟩
    simp only
    rw [hZ.2 z hz, hEq z hz]
  exact h1 L hdegL hcycL hconjL (fun z => Z z * F z) hZL s hre hlt him (by simp [hzero])

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1_H2_R2
