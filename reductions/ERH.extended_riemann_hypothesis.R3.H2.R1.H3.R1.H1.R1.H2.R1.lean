import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.NumberTheory.NumberField.CMField

/-!
# Reduce the upper Dedekind zeta half-strip to Galois fields

Pass to the normal closure in an algebraic closure of the input field.
The identity theorem extends the Aramata–Brauer factorization from the
right half-plane to all points away from the pole. Thus a zero of a
smaller-field continuation propagates to the normal field.

The Galois classification separates totally real or CM fields from the
remaining totally complex, non-CM and nonabelian fields. A companion
bridge handles nonvanishing theorems stated for a pole-removed zeta model.

Credit to @Oceanswave for the parent step.
-/

namespace ErhNormalDescent
open Filter Set
open scoped Topology

theorem eqOffOne {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F ({(1:ℂ)} : Set ℂ)ᶜ)
    (hG : DifferentiableOn ℂ G ({(1:ℂ)} : Set ℂ)ᶜ)
    (heq : ∀ s, 1 < s.re → F s = G s) {s : ℂ} (hs : s ≠ 1) : F s = G s := by
  let D : Set ℂ := ({(1:ℂ)} : Set ℂ)ᶜ
  have hD : IsOpen D := isClosed_singleton.isOpen_compl
  have hDc : IsPreconnected D :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ) (1:ℂ)).isPreconnected
  have hmem : (2:ℂ) ∈ D := by norm_num [D]
  have hsD : s ∈ D := hs
  have hRight : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hnear : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) := hRight.mem_nhds (by norm_num)
  have hlocal : F =ᶠ[𝓝 (2:ℂ)] G := by
    filter_upwards [hnear] with z hz using heq z hz
  exact (hF.analyticOnNhd hD).eqOn_of_preconnected_of_eventuallyEq
    (hG.analyticOnNhd hD) hDc hmem hlocal hsD

/-- The modeled analytic continuation is unique at every point away from one. -/
theorem zetaUniqueness {K : Type*} [Field K] [NumberField K] {Z W : ℂ → ℂ}
    (hZ : ERH.IsDedekindZeta K Z) (hW : ERH.IsDedekindZeta K W) {s : ℂ} (hs : s ≠ 1) : Z s = W s :=
  eqOffOne hZ.1 hW.1 (fun t ht => (hZ.2 t ht).trans (hW.2 t ht).symm) hs

/-- Given a regular quotient, nonzero values of the upper zeta function descend. -/
theorem factorNonzero {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    {Z W Q : ℂ → ℂ} (hZ : ERH.IsDedekindZeta K Z) (hW : ERH.IsDedekindZeta L W)
    (hQ : DifferentiableOn ℂ Q ({(1:ℂ)} : Set ℂ)ᶜ)
    (hfactor : ∀ t, 1 < t.re → W t = Z t * Q t) {s : ℂ} (hs : s ≠ 1) (hn : W s ≠ 0) :
    Z s ≠ 0 := by
  have hmul := eqOffOne hW.1 (hZ.1.mul hQ) hfactor hs
  change W s = Z s * Q s at hmul
  intro hzero
  exact hn (by rw [hmul, hzero, zero_mul])

/-- Nonvanishing of a pole-removed model implies nonvanishing of the continuation. -/
theorem poleRemovedNonzero {K : Type*} [Field K] [NumberField K]
    {Z P : ℂ → ℂ} (hZ : ERH.IsDedekindZeta K Z)
    (hP : DifferentiableOn ℂ P ({(1:ℂ)} : Set ℂ)ᶜ)
    (hmodel : ∀ t, 1 < t.re → P t = (t-1)*NumberField.dedekindZeta K t)
    {s : ℂ} (hs : s ≠ 1) (hn : P s ≠ 0) : Z s ≠ 0 := by
  have hlin : DifferentiableOn ℂ (fun t : ℂ => t-1) ({(1:ℂ)} : Set ℂ)ᶜ :=
    differentiableOn_id.sub (differentiableOn_const (1:ℂ))
  have hprod : DifferentiableOn ℂ (fun t : ℂ => (t-1)*Z t) ({(1:ℂ)} : Set ℂ)ᶜ := hlin.mul hZ.1
  have hsame := eqOffOne hP hprod (fun t ht => by rw [hmodel t ht, hZ.2 t ht]) hs
  change P s = (s-1)*Z s at hsame
  intro hzero
  exact hn (by rw [hsame,hzero,mul_zero])

end ErhNormalDescent

namespace ErhNormalDescent
open IntermediateField NumberField

theorem numberFieldClosure (K : Type) [Field K] [NumberField K] :
    NumberField (normalClosure ℚ K (AlgebraicClosure K)) := ⟨⟩

theorem normalClosureGalois (K : Type) [Field K] [NumberField K] :
    IsGalois ℚ (normalClosure ℚ K (AlgebraicClosure K)) := by
  haveI : IsAlgClosure ℚ (AlgebraicClosure K) :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)⟩
  exact IsGalois.normalClosure ℚ K (AlgebraicClosure K)

theorem normalClosureGaloisOver (K : Type) [Field K] [NumberField K] :
    IsGalois K (normalClosure ℚ K (AlgebraicClosure K)) := by
  let _hg := normalClosureGalois K
  exact IsGalois.tower_top_of_isGalois ℚ K _

/-- In a normal field, one real infinite place implies every infinite place is real. -/
theorem totallyComplexOfNotTotallyReal (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hn : ¬ IsTotallyReal K) : IsTotallyComplex K := by
  refine ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.mp ?_⟩
  intro hv
  apply hn
  refine ⟨fun w => ?_⟩
  obtain ⟨σ,hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (k:=ℚ) (w:=v) (w':=w) (Subsingleton.elim _ _)
  rw [← hσ, InfinitePlace.isReal_smul_iff]
  exact hv

/-- A Galois field outside the totally real and CM classes cannot be abelian. -/
theorem notAbelianOfNotCM (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hreal : ¬ IsTotallyReal K) (hcm : ¬ IsCMField K) : ¬ IsAbelianGalois ℚ K := by
  intro h
  let _hcomplex := totallyComplexOfNotTotallyReal K hreal
  exact hcm (IsCMField.of_isAbelianGalois K)

end ErhNormalDescent

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1_H2_R1
open IntermediateField NumberField ErhNormalDescent

/-- The modeled analytic continuation and the holomorphic Aramata–Brauer factor. -/
def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (Z : ℂ → ℂ), ERH.IsDedekindZeta K Z →
    ∃ W Q : ℂ → ℂ, ERH.IsDedekindZeta L W ∧ DifferentiableOn ℂ Q ({(1:ℂ)} : Set ℂ)ᶜ ∧
      ∀ s : ℂ, 1 < s.re → W s = Z s * Q s

/-- Galois fields that are totally real or CM. -/
def H2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    (IsTotallyReal L ∨ IsCMField L) → ∀ W : ℂ → ℂ, ERH.IsDedekindZeta L W →
    ∀ s : ℂ, 1/2 < s.re → s.re ≤ 3/4 → 0 ≤ s.im → W s ≠ 0

/-- The complementary Galois fields are totally complex, non-CM and nonabelian. -/
def H3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    IsTotallyComplex L → (¬ IsCMField L) → (¬ IsAbelianGalois ℚ L) →
    ∀ W : ℂ → ℂ, ERH.IsDedekindZeta L W →
    ∀ s : ℂ, 1/2 < s.re → s.re ≤ 3/4 → 0 ≤ s.im → W s ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1.H2 := by
  intro hquot hreal hrest K _ _ Z hZ s h₁ h₂ h₃
  let L : Type := normalClosure ℚ K (AlgebraicClosure K)
  let _numberField : NumberField L := numberFieldClosure K
  let _galois : IsGalois ℚ L := normalClosureGalois K
  let _overK : IsGalois K L := normalClosureGaloisOver K
  obtain ⟨W,Q,hW,hQ,hprod⟩ := hquot K L Z hZ
  have hn : W s ≠ 0 := by
    by_cases h : IsTotallyReal L ∨ IsCMField L
    · exact hreal L h W hW s h₁ h₂ h₃
    · have hnotReal : ¬ IsTotallyReal L := fun ht => h (Or.inl ht)
      have hnotCM : ¬ IsCMField L := fun ht => h (Or.inr ht)
      exact hrest L (totallyComplexOfNotTotallyReal L hnotReal) hnotCM
        (notAbelianOfNotCM L hnotReal hnotCM) W hW s h₁ h₂ h₃
  have hs : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at h₂
    norm_num at h₂
  exact factorNonzero hZ hW hQ hprod hs hn

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1_H2_R1
