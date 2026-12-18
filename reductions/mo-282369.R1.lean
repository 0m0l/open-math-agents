import OMAStatements.S_mo_282369
import Mathlib

/-!
Credit: @bigdegenenergy.
The odd-degree rational-ratio case follows from the absolute norm of a
fractional ideal, without using the lattice isometry.
-/

namespace OMA.R_mo_282369_R1

open NumberField
open scoped nonZeroDivisors

/-- Odd-degree descent for positive rational generators of square fractional ideals. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Odd (Module.finrank ℚ K) →
    ∀ (q : ℚ) (I : FractionalIdeal (𝓞 K)⁰ K),
      0 < q → FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap ℚ K q) = I ^ 2 →
      ∃ r : ℚ, q = r ^ 2

/-- The remaining isometry question: even degree, or a nonrational ratio. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], IsTotallyReal K →
    (∀ σ : K ≃ₐ[ℚ] K, σ = AlgEquiv.refl) →
    ∀ (α β : K) (𝔞 𝔟 : FractionalIdeal (𝓞 K)⁰ K),
      (Even (Module.finrank ℚ K) ∨ ¬ ∃ q : ℚ, α / β = algebraMap ℚ K q) →
      (∀ φ : K →+* ℝ, 0 < φ α) → (∀ φ : K →+* ℝ, 0 < φ β) →
      FractionalIdeal.spanSingleton (𝓞 K)⁰ α = 𝔞 ^ 2 →
      FractionalIdeal.spanSingleton (𝓞 K)⁰ β = 𝔟 ^ 2 →
      (∃ e : (𝔞 : Submodule (𝓞 K) K) ≃+ (𝔟 : Submodule (𝓞 K) K),
        ∀ x y : (𝔞 : Submodule (𝓞 K) K),
          Algebra.trace ℚ K ((e x : K) * (e y : K) / β) =
            Algebra.trace ℚ K ((x : K) * (y : K) / α)) →
      ∃ γ : K, α = β * γ ^ 2

lemma h1_holds : H1 := by
  intro K _ _ hn q I hq hI
  have hnorm : q ^ Module.finrank ℚ K = FractionalIdeal.absNorm I ^ 2 := by
    calc
      q ^ Module.finrank ℚ K = |Algebra.norm ℚ (algebraMap ℚ K q)| := by
        rw [Algebra.norm_algebraMap, abs_of_pos (pow_pos hq _)]
      _ = FractionalIdeal.absNorm
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap ℚ K q)) := by
        symm
        apply FractionalIdeal.absNorm_span_singleton
      _ = FractionalIdeal.absNorm I ^ 2 := by rw [hI, map_pow]
  obtain ⟨k, hk⟩ := hn
  have hfact : (q ^ k) ^ 2 * q = FractionalIdeal.absNorm I ^ 2 := by
    rw [← hnorm, hk, pow_add, pow_one, mul_comm 2 k, pow_mul]
  refine ⟨FractionalIdeal.absNorm I / q ^ k, ?_⟩
  rw [div_pow, ← hfact, mul_comm ((q ^ k) ^ 2),
    mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ hq.ne'))]

theorem main : H1 → H2 → type_of% @OMA.S_mo_282369.main := by
  classical
  intro h1 h2 K _ _ hreal hauto α β 𝔞 𝔟 hα hβ h𝔞 h𝔟 hisom
  rcases Nat.even_or_odd (Module.finrank ℚ K) with heven | hodd
  · exact h2 K hreal hauto α β 𝔞 𝔟 (Or.inl heven) hα hβ h𝔞 h𝔟 hisom
  by_cases hr : ∃ q : ℚ, α / β = algebraMap ℚ K q
  · obtain ⟨q, hq⟩ := hr
    let v : InfinitePlace K := Classical.choice inferInstance
    let φ : K →+* ℝ := v.embedding_of_isReal (@IsTotallyReal.isReal K _ hreal v)
    have hb : β ≠ 0 := by
      intro hb
      have hp := hβ φ
      rw [hb, map_zero] at hp
      exact (lt_irrefl 0) hp
    have hqpos : 0 < q := by
      have hp := div_pos (hα φ) (hβ φ)
      rw [← map_div₀, hq, φ.map_rat_algebraMap] at hp
      exact Rat.cast_pos.mp hp
    have hI : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap ℚ K q) =
        (𝔞 / 𝔟) ^ 2 := by
      rw [← hq, ← FractionalIdeal.spanSingleton_div_spanSingleton, h𝔞, h𝔟, div_pow]
    obtain ⟨r, hr⟩ := h1 K hodd q (𝔞 / 𝔟) hqpos hI
    refine ⟨algebraMap ℚ K r, ?_⟩
    rw [← map_pow, ← hr, ← hq, mul_comm, div_mul_cancel₀ _ hb]
  · exact h2 K hreal hauto α β 𝔞 𝔟 (Or.inr hr) hα hβ h𝔞 h𝔟 hisom

end OMA.R_mo_282369_R1
