import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Descent to a finite Galois closure by the entire relative zeta quotient.

Credit: @vubui.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R2

open Complex Filter NumberField Set
open scoped Topology

/-- Aramata–Brauer in the half-plane of absolute convergence. -/
def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L],
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧
      ∀ s : ℂ, 1 < s.re → dedekindZeta L s = dedekindZeta K s * Q s

/-- A zero-free Dedekind continuation for the remaining Galois fields. -/
def H2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], 2 < Module.finrank ℚ L →
    (¬ ∃ n : ℕ, 0 < n ∧ Nonempty (L →ₐ[ℚ] CyclotomicField n ℚ)) →
    ∃ Z : ℂ → ℂ, ERH.IsDedekindZeta L Z ∧ ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → Z s ≠ 0

/-- The identity on the half-plane extends across the punctured plane. -/
theorem eq_mul_of_half_plane {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {Z W Q : ℂ → ℂ} (hZ : ERH.IsDedekindZeta K Z) (hW : ERH.IsDedekindZeta L W)
    (hQ : Differentiable ℂ Q)
    (hprod : ∀ s : ℂ, 1 < s.re → dedekindZeta L s = dedekindZeta K s * Q s) :
    EqOn W (fun s ↦ Z s * Q s) ({1}ᶜ : Set ℂ) := by
  have hD : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hrank : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  have hconn := (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected
  have germ : W =ᶠ[𝓝 (2 : ℂ)] fun s ↦ Z s * Q s := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with s hs
    rw [hW.2 s hs,hZ.2 s hs]
    exact hprod s hs
  exact (hW.1.analyticOnNhd hD).eqOn_of_preconnected_of_eventuallyEq
    ((hZ.1.analyticOnNhd hD).mul (hQ.differentiableOn.analyticOnNhd hD))
    hconn (by norm_num) germ

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1.H4 := by
  intro hquot hgal K _ _ hdeg hcyc Z hZ s hs ht
  let : IsAlgClosure ℚ (AlgebraicClosure K) :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ K _⟩
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : IsGalois ℚ L := IsGalois.normalClosure ℚ K (AlgebraicClosure K)
  let : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let i : K →ₐ[ℚ] L := IsScalarTower.toAlgHom ℚ K L
  have hdegL : 2 < Module.finrank ℚ L :=
    hdeg.trans_le (i.toLinearMap.finrank_le_finrank_of_injective i.injective)
  have hcycL : ¬ ∃ n : ℕ, 0 < n ∧ Nonempty (L →ₐ[ℚ] CyclotomicField n ℚ) := by
    rintro ⟨n,hn,⟨j⟩⟩
    exact hcyc ⟨n,hn,⟨j.comp i⟩⟩
  obtain ⟨W,hW,hnz⟩ := hgal L hdegL hcycL
  obtain ⟨Q,hQ,hprod⟩ := hquot K L
  have hs1 : s ∈ ({1}ᶜ : Set ℂ) := by
    rintro rfl
    simp at ht
  have eq := eq_mul_of_half_plane hZ hW hQ hprod hs1
  intro hz
  exact hnz s hs ht (eq.trans (by simp [hz]))

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R2
