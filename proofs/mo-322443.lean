import OMAStatements.S_mo_322443
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual

namespace OMA_mo_322443

open OMA.S_mo_322443
open scoped InnerProductSpace
open MeasureTheory

noncomputable section

-- Section 1: Basic helpers for SectionSpace and IsHermitianProj

private def smulRealSection {X : Type*} [TopologicalSpace X] {N : ℕ}
    {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (f : C(X, ℝ)) (s : SectionSpace P) : SectionSpace P :=
  ⟨⟨fun x => (f x : ℂ) • s.toFun x, (Complex.continuous_ofReal.comp f.continuous).smul s.toFun.continuous⟩,
   fun x => by
     change P x ((f x : ℂ) • s.toFun x) = (f x : ℂ) • s.toFun x
     rw [map_smul, s.proj_eq x]⟩

private lemma norm_section_eq {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (s : SectionSpace P) : ‖s‖ = ‖s.toFun‖ := rfl

private lemma norm_eval_le_section {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (s : SectionSpace P) (x : X) : ‖s.toFun x‖ ≤ ‖s‖ :=
  ContinuousMap.norm_coe_le_norm s.toFun x

private lemma norm_section_le {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    {s : SectionSpace P} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖s.toFun x‖ ≤ C) : ‖s‖ ≤ C :=
  (ContinuousMap.norm_le s.toFun hC).mpr h

private lemma isHermitianProj_norm_le {X : Type*} [TopologicalSpace X] {N : ℕ}
    {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (hP : IsHermitianProj P) (x : X) (u : EuclideanSpace ℂ (Fin N)) :
    ‖P x u‖ ≤ ‖u‖ := by
  by_cases h0 : ‖P x u‖ = 0
  · rw [h0]; exact norm_nonneg u
  · have hpos : 0 < ‖P x u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hsq : ‖P x u‖ ^ 2 ≤ ‖P x u‖ * ‖u‖ := by
      have hidem : P x (P x u) = P x u := congrArg (fun T => T u) (hP.2.1 x)
      have hinner : ⟪P x u, P x u⟫_ℂ = ⟪P x u, u⟫_ℂ := by
        rw [← hP.2.2 x (P x u) u, hidem]
      have hre : (⟪P x u, P x u⟫_ℂ).re = ‖P x u‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      calc ‖P x u‖ ^ 2 = (⟪P x u, P x u⟫_ℂ).re := hre.symm
        _ = (⟪P x u, u⟫_ℂ).re := by rw [hinner]
        _ ≤ ‖⟪P x u, u⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖P x u‖ * ‖u‖ := norm_inner_le_norm (P x u) u
    nlinarith

-- Section 2: Part 1 — Canonical variation functional (partition-of-unity-free)

private lemma varSet_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (Λ : SectionSpace P →L[ℂ] ℂ) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    {r : ℝ | ∃ s : SectionSpace P, (∀ x, ‖s.toFun x‖ ≤ f x) ∧ r = (Λ s).re}.Nonempty :=
  ⟨0, 0, fun x => by change ‖(0 : EuclideanSpace ℂ (Fin N))‖ ≤ f x; rw [norm_zero]; exact hf x, by simp⟩

private lemma varSet_bddAbove {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (Λ : SectionSpace P →L[ℂ] ℂ) {f : C(X, ℝ)} :
    BddAbove {r : ℝ | ∃ s : SectionSpace P, (∀ x, ‖s.toFun x‖ ≤ f x) ∧ r = (Λ s).re} := by
  refine ⟨‖Λ‖ * ‖f‖, ?_⟩
  rintro r ⟨s, hs, rfl⟩
  have hs_le : ‖s‖ ≤ ‖f‖ :=
    norm_section_le (norm_nonneg f) fun x =>
      le_trans (hs x) (le_trans (le_abs_self (f x)) (ContinuousMap.norm_coe_le_norm f x))
  calc (Λ s).re ≤ ‖Λ s‖ := Complex.re_le_norm _
    _ ≤ ‖Λ‖ * ‖s‖ := Λ.le_opNorm s
    _ ≤ ‖Λ‖ * ‖f‖ := mul_le_mul_of_nonneg_left hs_le (norm_nonneg Λ)

private lemma canonicalVariation_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (Λ : SectionSpace P →L[ℂ] ℂ) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ canonicalVariation P Λ f :=
  le_csSup (varSet_bddAbove P Λ)
    ⟨0, fun x => by change ‖(0 : EuclideanSpace ℂ (Fin N))‖ ≤ f x; rw [norm_zero]; exact hf x, by simp⟩

private lemma canonicalVariation_smul {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (Λ : SectionSpace P →L[ℂ] ℂ) (c : ℝ) (hc : 0 ≤ c) (f : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    canonicalVariation P Λ (c • f) = c * canonicalVariation P Λ f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_mul]
    unfold canonicalVariation
    apply le_antisymm
    · refine csSup_le (varSet_nonempty P Λ fun x => by simp) ?_
      rintro r ⟨s, hs, rfl⟩
      have hs0 : s = 0 := by
        cases s with | mk sf sp =>
        have hsf : sf = 0 := by
          refine ContinuousMap.ext fun x => ?_
          have hx := hs x
          simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, zero_mul] at hx
          exact norm_le_zero_iff.mp hx
        subst hsf; rfl
      rw [hs0, map_zero, Complex.zero_re]
    · exact le_csSup (varSet_bddAbove P Λ)
        ⟨0, fun x => by change ‖(0 : EuclideanSpace ℂ (Fin N))‖ ≤ (0 • f) x; simp, by simp⟩
  · apply le_antisymm
    · refine csSup_le (varSet_nonempty P Λ fun x => mul_nonneg hc (hf x)) ?_
      rintro r ⟨s, hs, rfl⟩
      let t : SectionSpace P := ((c⁻¹ : ℝ) : ℂ) • s
      have ht : ∀ x, ‖t.toFun x‖ ≤ f x := by
        intro x
        change ‖((c⁻¹ : ℝ) : ℂ) • s.toFun x‖ ≤ f x
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc)]
        have hx := hs x
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul] at hx
        calc c⁻¹ * ‖s.toFun x‖ ≤ c⁻¹ * (c * f x) :=
              mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hc)
          _ = f x := by field_simp [ne_of_gt hc_pos]
      have hre : (Λ s).re = c * (Λ t).re := by
        have h1 : Λ t = ((c⁻¹ : ℝ) : ℂ) * Λ s := map_smul Λ ((c⁻¹ : ℝ) : ℂ) s
        have h2 : (Λ t).re = c⁻¹ * (Λ s).re := by
          rw [h1]; simp [Complex.mul_re]
        rw [h2]; field_simp [ne_of_gt hc_pos]
      rw [hre]
      exact mul_le_mul_of_nonneg_left (le_csSup (varSet_bddAbove P Λ) ⟨t, ht, rfl⟩) hc
    · rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hc_pos)]
      have hinv : c⁻¹ * (c * canonicalVariation P Λ f) = canonicalVariation P Λ f := by
        field_simp [ne_of_gt hc_pos]
      rw [hinv]
      refine csSup_le (varSet_nonempty P Λ hf) ?_
      rintro r ⟨s, hs, rfl⟩
      let t : SectionSpace P := ((c : ℝ) : ℂ) • s
      have ht : ∀ x, ‖t.toFun x‖ ≤ (c • f) x := by
        intro x
        change ‖((c : ℝ) : ℂ) • s.toFun x‖ ≤ c * f x
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left (hs x) hc
      have hre : (Λ t).re = c * (Λ s).re := by
        have h1 : Λ t = ((c : ℝ) : ℂ) * Λ s := map_smul Λ ((c : ℝ) : ℂ) s
        rw [h1]; simp [Complex.mul_re]
      have hle : (Λ t).re ≤ canonicalVariation P Λ (c • f) :=
        le_csSup (varSet_bddAbove P Λ) ⟨t, ht, rfl⟩
      rw [hre] at hle
      calc (Λ s).re = c⁻¹ * (c * (Λ s).re) := by field_simp [ne_of_gt hc_pos]
        _ ≤ c⁻¹ * canonicalVariation P Λ (c • f) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc)

private lemma canonicalVariation_mono {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (Λ : SectionSpace P →L[ℂ] ℂ) (f g : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) :
    canonicalVariation P Λ f ≤ canonicalVariation P Λ g :=
  csSup_le_csSup (varSet_bddAbove P Λ) (varSet_nonempty P Λ hf) fun _ ⟨s, hs, hr⟩ =>
    ⟨s, fun x => le_trans (hs x) (hfg x), hr⟩

private lemma canonicalVariation_add {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (Λ : SectionSpace P →L[ℂ] ℂ) (f g : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    canonicalVariation P Λ (f + g) = canonicalVariation P Λ f + canonicalVariation P Λ g := by
  apply le_antisymm
  · refine csSup_le (varSet_nonempty P Λ fun x => add_nonneg (hf x) (hg x)) ?_
    rintro r ⟨s, hs, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := ε / (‖Λ‖ + 1)
    have hδ : 0 < δ := div_pos hε (by linarith [norm_nonneg Λ])
    have hden_pos : ∀ x, 0 < f x + g x + δ := fun x => by linarith [hf x, hg x]
    let w₁ : C(X, ℝ) := ⟨fun x => f x / (f x + g x + δ),
      f.continuous.div ((f.continuous.add g.continuous).add continuous_const)
        (fun x => ne_of_gt (hden_pos x))⟩
    let w₂ : C(X, ℝ) := ⟨fun x => g x / (f x + g x + δ),
      g.continuous.div ((f.continuous.add g.continuous).add continuous_const)
        (fun x => ne_of_gt (hden_pos x))⟩
    let w₃ : C(X, ℝ) := ⟨fun x => δ / (f x + g x + δ),
      continuous_const.div ((f.continuous.add g.continuous).add continuous_const)
        (fun x => ne_of_gt (hden_pos x))⟩
    let s₁ := smulRealSection w₁ s
    let s₂ := smulRealSection w₂ s
    let s₃ := smulRealSection w₃ s
    have hsum : s₁ + s₂ + s₃ = s := by
      cases s with | mk sf sp =>
      change SectionSpace.mk _ _ = SectionSpace.mk sf sp
      congr 1
      refine ContinuousMap.ext fun x => ?_
      change ((w₁ x : ℂ) • sf x + (w₂ x : ℂ) • sf x) + (w₃ x : ℂ) • sf x = sf x
      rw [← add_smul, ← add_smul]
      have h1 : w₁ x + w₂ x + w₃ x = 1 := by
        dsimp only [w₁, w₂, w₃, ContinuousMap.coe_mk]
        field_simp [ne_of_gt (hden_pos x)]
      have h1C : (w₁ x : ℂ) + (w₂ x : ℂ) + (w₃ x : ℂ) = 1 := by exact_mod_cast h1
      rw [h1C, one_smul]
    have hs₁ : ∀ x, ‖s₁.toFun x‖ ≤ f x := by
      intro x
      change ‖(w₁ x : ℂ) • s.toFun x‖ ≤ f x
      rw [norm_smul, Complex.norm_real]
      dsimp only [w₁, ContinuousMap.coe_mk]
      rw [Real.norm_of_nonneg (div_nonneg (hf x) (le_of_lt (hden_pos x)))]
      have hle : f x / (f x + g x + δ) * ‖s.toFun x‖ ≤ f x / (f x + g x + δ) * (f x + g x) :=
        mul_le_mul_of_nonneg_left (hs x) (div_nonneg (hf x) (le_of_lt (hden_pos x)))
      have hle2 : f x / (f x + g x + δ) * (f x + g x) ≤ f x := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (hden_pos x)]
        nlinarith [hf x]
      exact le_trans hle hle2
    have hs₂ : ∀ x, ‖s₂.toFun x‖ ≤ g x := by
      intro x
      change ‖(w₂ x : ℂ) • s.toFun x‖ ≤ g x
      rw [norm_smul, Complex.norm_real]
      dsimp only [w₂, ContinuousMap.coe_mk]
      rw [Real.norm_of_nonneg (div_nonneg (hg x) (le_of_lt (hden_pos x)))]
      have hle : g x / (f x + g x + δ) * ‖s.toFun x‖ ≤ g x / (f x + g x + δ) * (f x + g x) :=
        mul_le_mul_of_nonneg_left (hs x) (div_nonneg (hg x) (le_of_lt (hden_pos x)))
      have hle2 : g x / (f x + g x + δ) * (f x + g x) ≤ g x := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (hden_pos x)]
        nlinarith [hg x]
      exact le_trans hle hle2
    have hs₃ : ‖s₃‖ ≤ δ := by
      refine norm_section_le (le_of_lt hδ) fun x => ?_
      change ‖(w₃ x : ℂ) • s.toFun x‖ ≤ δ
      rw [norm_smul, Complex.norm_real]
      dsimp only [w₃, ContinuousMap.coe_mk]
      rw [Real.norm_of_nonneg (div_nonneg (le_of_lt hδ) (le_of_lt (hden_pos x)))]
      have hle : δ / (f x + g x + δ) * ‖s.toFun x‖ ≤ δ / (f x + g x + δ) * (f x + g x) :=
        mul_le_mul_of_nonneg_left (hs x) (div_nonneg (le_of_lt hδ) (le_of_lt (hden_pos x)))
      have hle2 : δ / (f x + g x + δ) * (f x + g x) ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (hden_pos x)]
        nlinarith
      exact le_trans hle hle2
    have hΛ1 : (Λ s₁).re ≤ canonicalVariation P Λ f :=
      le_csSup (varSet_bddAbove P Λ) ⟨s₁, hs₁, rfl⟩
    have hΛ2 : (Λ s₂).re ≤ canonicalVariation P Λ g :=
      le_csSup (varSet_bddAbove P Λ) ⟨s₂, hs₂, rfl⟩
    have hΛ3 : (Λ s₃).re ≤ ε := by
      calc (Λ s₃).re ≤ ‖Λ s₃‖ := Complex.re_le_norm _
        _ ≤ ‖Λ‖ * ‖s₃‖ := Λ.le_opNorm s₃
        _ ≤ ‖Λ‖ * δ := mul_le_mul_of_nonneg_left hs₃ (norm_nonneg Λ)
        _ ≤ (‖Λ‖ + 1) * δ := by nlinarith
        _ = ε := by dsimp only [δ]; field_simp [show (‖Λ‖ + 1 : ℝ) ≠ 0 by linarith [norm_nonneg Λ]]
    have hre : (Λ s).re = (Λ s₁).re + (Λ s₂).re + (Λ s₃).re := by
      rw [← hsum, map_add, map_add, Complex.add_re, Complex.add_re]
    linarith
  · -- |Λ|(f) + |Λ|(g) ≤ |Λ|(f + g)
    have h1 : ∀ r₁ ∈ {r : ℝ | ∃ s : SectionSpace P, (∀ x, ‖s.toFun x‖ ≤ f x) ∧ r = (Λ s).re},
        r₁ ≤ canonicalVariation P Λ (f + g) - canonicalVariation P Λ g := by
      rintro r₁ ⟨s₁, hs₁, rfl⟩
      rw [le_sub_iff_add_le]
      have h2 : ∀ r₂ ∈ {r : ℝ | ∃ s : SectionSpace P, (∀ x, ‖s.toFun x‖ ≤ g x) ∧ r = (Λ s).re},
          r₂ ≤ canonicalVariation P Λ (f + g) - (Λ s₁).re := by
        rintro r₂ ⟨s₂, hs₂, rfl⟩
        rw [le_sub_iff_add_le, add_comm]
        have hsum : ∀ x, ‖(s₁ + s₂).toFun x‖ ≤ (f + g) x := fun x =>
          le_trans (norm_add_le (s₁.toFun x) (s₂.toFun x)) (add_le_add (hs₁ x) (hs₂ x))
        have hre : (Λ s₁).re + (Λ s₂).re = (Λ (s₁ + s₂)).re := by
          rw [map_add, Complex.add_re]
        rw [hre]
        exact le_csSup (varSet_bddAbove P Λ) ⟨s₁ + s₂, hsum, rfl⟩
      have hcs : canonicalVariation P Λ g ≤ canonicalVariation P Λ (f + g) - (Λ s₁).re :=
        csSup_le (varSet_nonempty P Λ hg) h2
      linarith
    have hcs1 : canonicalVariation P Λ f ≤ canonicalVariation P Λ (f + g) - canonicalVariation P Λ g :=
      csSup_le (varSet_nonempty P Λ hf) h1
    linarith

private lemma norm_le_canonicalVariation {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (Λ : SectionSpace P →L[ℂ] ℂ) (s : SectionSpace P) :
    ‖Λ s‖ ≤ canonicalVariation P Λ ⟨fun x => ‖s.toFun x‖, s.toFun.continuous.norm⟩ := by
  by_cases h0 : Λ s = 0
  · rw [h0, norm_zero]
    exact canonicalVariation_nonneg P Λ fun x => norm_nonneg (s.toFun x)
  · let c : ℂ := star (Λ s) / ((‖Λ s‖ : ℝ) : ℂ)
    have hc_norm : ‖c‖ = 1 := by
      dsimp only [c]
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
    let t : SectionSpace P := c • s
    have ht : ∀ x, ‖t.toFun x‖ ≤ ‖s.toFun x‖ := fun x => by
      change ‖c • s.toFun x‖ ≤ ‖s.toFun x‖
      rw [norm_smul, hc_norm, one_mul]
    have hre : (Λ t).re = ‖Λ s‖ := by
      have h1 : Λ t = c * Λ s := map_smul Λ c s
      rw [h1]
      dsimp only [c]
      rw [div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj]
      have hns : (Complex.normSq (Λ s) : ℝ) = ‖Λ s‖ ^ 2 := (Complex.normSq_eq_norm_sq (Λ s))
      rw [hns]
      have hpos : (0 : ℝ) < ‖Λ s‖ := norm_pos_iff.mpr h0
      have hC : (((‖Λ s‖ ^ 2 : ℝ) : ℂ) / ((‖Λ s‖ : ℝ) : ℂ)) = ((‖Λ s‖ : ℝ) : ℂ) := by
        have hne : ((‖Λ s‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
        rw [div_eq_iff hne]; push_cast; ring
      rw [hC, Complex.ofReal_re]
    rw [← hre]
    exact le_csSup (varSet_bddAbove P Λ) ⟨t, ht, rfl⟩

private lemma canonicalVariation_one {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (Λ : SectionSpace P →L[ℂ] ℂ) :
    canonicalVariation P Λ (ContinuousMap.const X (1 : ℝ)) = ‖Λ‖ := by
  apply le_antisymm
  · refine csSup_le (varSet_nonempty P Λ fun _ => zero_le_one) ?_
    rintro r ⟨s, hs, rfl⟩
    have hs1 : ‖s‖ ≤ 1 := norm_section_le zero_le_one hs
    calc (Λ s).re ≤ ‖Λ s‖ := Complex.re_le_norm _
      _ ≤ ‖Λ‖ * ‖s‖ := Λ.le_opNorm s
      _ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left hs1 (norm_nonneg Λ)
      _ = ‖Λ‖ := mul_one _
  · refine ContinuousLinearMap.opNorm_le_bound Λ
      (canonicalVariation_nonneg P Λ fun _ => zero_le_one) fun s => ?_
    have h1 := norm_le_canonicalVariation P Λ s
    have h2 : canonicalVariation P Λ ⟨fun x => ‖s.toFun x‖, s.toFun.continuous.norm⟩ ≤
        canonicalVariation P Λ (‖s‖ • ContinuousMap.const X (1 : ℝ)) :=
      canonicalVariation_mono P Λ _ _ (fun x => norm_nonneg (s.toFun x)) (fun x => by
        simp [norm_eval_le_section s x])
    rw [canonicalVariation_smul P Λ ‖s‖ (norm_nonneg s) (ContinuousMap.const X 1) (fun _ => zero_le_one)] at h2
    linarith

-- Section 3: Part 2 — Riesz–Markov–Kakutani + Hilbert L² Riesz polar representation

private lemma part2 {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (hP : IsHermitianProj P) (Λ : SectionSpace P →L[ℂ] ℂ) :
    ∃ (ν : Measure X) (σ : X → EuclideanSpace ℂ (Fin N)),
      ν.Regular ∧
      IsFiniteMeasure ν ∧
      AEStronglyMeasurable σ ν ∧
      (∀ x, P x (σ x) = σ x) ∧
      (∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂ν = canonicalVariation P Λ f) ∧
      ν.real Set.univ = ‖Λ‖ ∧
      (∀ s : SectionSpace P, ‖Λ s‖ ≤ ∫ x, ‖s.toFun x‖ ∂ν) ∧
      (∀ s : SectionSpace P, Λ s = ∫ x, ⟪σ x, s.toFun x⟫_ℂ ∂ν) ∧
      (∀ ν' : Measure X, ν'.Regular →
        (∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂ν' = canonicalVariation P Λ f) →
        ν' = ν) := by
  let posPart : C(X, ℝ) → C(X, ℝ) := fun f => ⟨fun x => max (f x) 0, f.continuous.max continuous_const⟩
  let negPart : C(X, ℝ) → C(X, ℝ) := fun f => ⟨fun x => max (-f x) 0, f.continuous.neg.max continuous_const⟩
  have hpos_nn : ∀ f x, 0 ≤ posPart f x := fun _ _ => le_max_right _ _
  have hneg_nn : ∀ f x, 0 ≤ negPart f x := fun _ _ => le_max_right _ _
  have hdecomp : ∀ f : C(X, ℝ), f + negPart f = posPart f := by
    intro f; ext x
    change f x + max (-f x) 0 = max (f x) 0
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_right (by linarith), add_zero, max_eq_left h]
    · rw [max_eq_left (by linarith), add_neg_cancel, max_eq_right h]
  let I : PositiveLinearMap ℝ (CompactlySupportedContinuousMap X ℝ) ℝ :=
    { toFun := fun f => canonicalVariation P Λ (posPart f.toContinuousMap) -
          canonicalVariation P Λ (negPart f.toContinuousMap)
      map_add' := fun f g => by
        have hEq : posPart (f + g).toContinuousMap + negPart f.toContinuousMap + negPart g.toContinuousMap =
            posPart f.toContinuousMap + posPart g.toContinuousMap + negPart (f + g).toContinuousMap := by
          ext x
          have h1 := congrArg (fun h : C(X, ℝ) => h x) (hdecomp (f + g).toContinuousMap)
          have h2 := congrArg (fun h : C(X, ℝ) => h x) (hdecomp f.toContinuousMap)
          have h3 := congrArg (fun h : C(X, ℝ) => h x) (hdecomp g.toContinuousMap)
          have hadd : (f + g).toContinuousMap x = f.toContinuousMap x + g.toContinuousMap x := rfl
          simp only [ContinuousMap.add_apply] at h1 h2 h3 ⊢
          rw [hadd] at h1
          linarith
        have hvar := congrArg (canonicalVariation P Λ) hEq
        rw [canonicalVariation_add P Λ _ _ (fun x => add_nonneg (hpos_nn _ x) (hneg_nn _ x)) (hneg_nn _),
            canonicalVariation_add P Λ _ _ (hpos_nn _) (hneg_nn _),
            canonicalVariation_add P Λ _ _ (fun x => add_nonneg (hpos_nn _ x) (hpos_nn _ x)) (hneg_nn _),
            canonicalVariation_add P Λ _ _ (hpos_nn _) (hpos_nn _)] at hvar
        linarith
      map_smul' := fun c f => by
        dsimp only [RingHom.id_apply]
        rcases le_total 0 c with hc | hc
        · have hp : posPart (c • f).toContinuousMap = c • posPart f.toContinuousMap := by
            ext x; simp [posPart, mul_max_of_nonneg _ _ hc]
          have hn : negPart (c • f).toContinuousMap = c • negPart f.toContinuousMap := by
            ext x; simp [negPart, ← mul_neg, mul_max_of_nonneg _ _ hc]
          rw [hp, hn, canonicalVariation_smul P Λ c hc _ (hpos_nn _),
              canonicalVariation_smul P Λ c hc _ (hneg_nn _), smul_eq_mul, mul_sub]
        · have hc' : 0 ≤ -c := by linarith
          have hp : posPart (c • f).toContinuousMap = (-c) • negPart f.toContinuousMap := by
            ext x
            change max (c * f x) 0 = (-c) * max (-f x) 0
            have : c * f x = (-c) * (-f x) := by ring
            rw [this, mul_max_of_nonneg _ _ hc', mul_zero]
          have hn : negPart (c • f).toContinuousMap = (-c) • posPart f.toContinuousMap := by
            ext x
            change max (-(c * f x)) 0 = (-c) * max (f x) 0
            have : -(c * f x) = (-c) * f x := by ring
            rw [this, mul_max_of_nonneg _ _ hc', mul_zero]
          rw [hp, hn, canonicalVariation_smul P Λ (-c) hc' _ (hneg_nn _),
              canonicalVariation_smul P Λ (-c) hc' _ (hpos_nn _)]
          ring
      monotone' := fun f g hfg => by
        have hdiff : ∀ x, 0 ≤ (g - f).toContinuousMap x := fun x => sub_nonneg.mpr (hfg x)
        have hEq : posPart g.toContinuousMap + negPart f.toContinuousMap =
            posPart f.toContinuousMap + negPart g.toContinuousMap + (g - f).toContinuousMap := by
          ext x
          have h1 := congrArg (fun h : C(X, ℝ) => h x) (hdecomp f.toContinuousMap)
          have h2 := congrArg (fun h : C(X, ℝ) => h x) (hdecomp g.toContinuousMap)
          have hsub : (g - f).toContinuousMap x = g.toContinuousMap x - f.toContinuousMap x := rfl
          simp only [ContinuousMap.add_apply] at h1 h2 ⊢
          rw [hsub]
          linarith
        have hvar := congrArg (canonicalVariation P Λ) hEq
        rw [canonicalVariation_add P Λ _ _ (hpos_nn _) (hneg_nn _),
            canonicalVariation_add P Λ _ _ (fun x => add_nonneg (hpos_nn _ x) (hneg_nn _ x)) hdiff,
            canonicalVariation_add P Λ _ _ (hpos_nn _) (hneg_nn _)] at hvar
        have hnn := canonicalVariation_nonneg P Λ hdiff
        linarith }
  let ν : Measure X := RealRMK.rieszMeasure I
  have hν_reg : ν.Regular := inferInstance
  have hν_fin : IsFiniteMeasure ν := inferInstance
  have hI_nonneg : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) →
      I ⟨f, HasCompactSupport.of_compactSpace f⟩ = canonicalVariation P Λ f := by
    intro f hf
    have hp : posPart f = f := by ext x; exact max_eq_left (hf x)
    have hn : negPart f = 0 := by ext x; exact max_eq_right (by linarith [hf x])
    have h0 : canonicalVariation P Λ (0 : C(X, ℝ)) = 0 := by
      have := canonicalVariation_smul P Λ 0 le_rfl (0 : C(X, ℝ)) (fun _ => le_rfl)
      simpa using this
    change canonicalVariation P Λ (posPart f) - canonicalVariation P Λ (negPart f) = _
    rw [hp, hn, h0, sub_zero]
  have hν_int : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂ν = canonicalVariation P Λ f := by
    intro f hf
    have hrmk := RealRMK.integral_rieszMeasure I ⟨f, HasCompactSupport.of_compactSpace f⟩
    simpa [ν, hI_nonneg f hf] using hrmk
  have hν_univ : ν.real Set.univ = ‖Λ‖ := by
    have h1 := hν_int (ContinuousMap.const X 1) (fun _ => zero_le_one)
    rw [canonicalVariation_one] at h1
    simpa [integral_const] using h1
  have hν_dom : ∀ s : SectionSpace P, ‖Λ s‖ ≤ ∫ x, ‖s.toFun x‖ ∂ν := fun s => by
    have h := hν_int ⟨fun x => ‖s.toFun x‖, s.toFun.continuous.norm⟩ (fun x => norm_nonneg (s.toFun x))
    dsimp only [ContinuousMap.coe_mk] at h
    rw [h]
    exact norm_le_canonicalVariation P Λ s
  have hν_uniq : ∀ ν' : Measure X, ν'.Regular →
      (∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂ν' = canonicalVariation P Λ f) → ν' = ν := by
    intro ν' hreg' hint'
    have : ν'.Regular := hreg'
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
    have hf_eq : (f : X → ℝ) = fun x => posPart f.toContinuousMap x - negPart f.toContinuousMap x := by
      ext x
      have h1 := congrArg (fun h : C(X, ℝ) => h x) (hdecomp f.toContinuousMap)
      simp only [ContinuousMap.add_apply] at h1
      change f.toContinuousMap x = _
      linarith
    have : IsFiniteMeasure ν' := by
      have hfin : Integrable (fun _ : X => (1 : ℝ)) ν' :=
        Continuous.integrable_of_hasCompactSupport continuous_const (HasCompactSupport.of_compactSpace _)
      exact (integrable_const_iff.mp hfin).resolve_left one_ne_zero
    have hint_pos' : Integrable (posPart f.toContinuousMap) ν' :=
      (posPart f.toContinuousMap).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_neg' : Integrable (negPart f.toContinuousMap) ν' :=
      (negPart f.toContinuousMap).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_pos : Integrable (posPart f.toContinuousMap) ν :=
      (posPart f.toContinuousMap).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_neg : Integrable (negPart f.toContinuousMap) ν :=
      (negPart f.toContinuousMap).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hf_eq, integral_sub hint_pos' hint_neg', integral_sub hint_pos hint_neg,
        hint' _ (hpos_nn _), hint' _ (hneg_nn _), hν_int _ (hpos_nn _), hν_int _ (hneg_nn _)]
  -- Polar representation via L²(ν, ℂ^N) + Hahn–Banach + Hilbert Riesz
  let E := EuclideanSpace ℂ (Fin N)
  let toL2 : SectionSpace P →ₗ[ℂ] Lp E 2 ν :=
    { toFun := fun s => (s.toFun.continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) : MemLp s.toFun 2 ν).toLp s.toFun
      map_add' := fun s t => by
        apply Lp.ext
        have hst : MemLp (s + t).toFun 2 ν :=
          (s + t).toFun.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hs : MemLp s.toFun 2 ν :=
          s.toFun.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have ht : MemLp t.toFun 2 ν :=
          t.toFun.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        filter_upwards [MemLp.coeFn_toLp hst, MemLp.coeFn_toLp hs, MemLp.coeFn_toLp ht,
          Lp.coeFn_add (hs.toLp s.toFun) (ht.toLp t.toFun)] with x hx1 hx2 hx3 hx4
        rw [hx4, Pi.add_apply, hx1, hx2, hx3]; rfl
      map_smul' := fun c s => by
        apply Lp.ext
        have h1 : MemLp (c • s).toFun 2 ν :=
          (c • s).toFun.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have h2 : MemLp s.toFun 2 ν :=
          s.toFun.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        filter_upwards [MemLp.coeFn_toLp h1, MemLp.coeFn_toLp h2, Lp.coeFn_smul c (h2.toLp s.toFun)]
          with x hx1 hx2 hx3
        dsimp only [RingHom.id_apply]
        rw [hx3, Pi.smul_apply, hx1, hx2]; rfl }
  have hL2_bound : ∀ s : SectionSpace P, ‖Λ s‖ ≤ Real.sqrt (ν.real Set.univ) * ‖toL2 s‖ := by
    intro s
    have h1 := hν_dom s
    have hmem : MemLp s.toFun 2 ν :=
      s.toFun.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcs : ∫ x, ‖s.toFun x‖ ∂ν ≤ Real.sqrt (ν.real Set.univ) * ‖toL2 s‖ := by
      have hnorm : ‖toL2 s‖ = Real.sqrt (∫ x, ‖s.toFun x‖ ^ 2 ∂ν) := by
        have hsq : ‖toL2 s‖ ^ 2 = ∫ x, ‖s.toFun x‖ ^ 2 ∂ν := by
          have hre : ‖toL2 s‖ ^ 2 = (⟪toL2 s, toL2 s⟫_ℂ).re := by
            rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
              Complex.ofReal_re]
          rw [hre, L2.inner_def]
          have hcongr : ∫ x, ⟪(toL2 s : X → E) x, (toL2 s : X → E) x⟫_ℂ ∂ν =
              ∫ x, ((‖s.toFun x‖ ^ 2 : ℝ) : ℂ) ∂ν := by
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp hmem] with x hx
            change ⟪(hmem.toLp s.toFun : X → E) x, (hmem.toLp s.toFun : X → E) x⟫_ℂ = _
            rw [hx, inner_self_eq_norm_sq_to_K]; simp
          rw [hcongr]
          have hint2 : Integrable (fun x => ‖s.toFun x‖ ^ 2) ν :=
            (s.toFun.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hre_int := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint2)
          exact hre_int.symm
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      rw [hnorm]
      have hsq_le : (∫ x, ‖s.toFun x‖ ∂ν) ^ 2 ≤ ν.real Set.univ * ∫ x, ‖s.toFun x‖ ^ 2 ∂ν := by
        have hint1 : Integrable (fun x => ‖s.toFun x‖) ν :=
          s.toFun.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hint2 : Integrable (fun x => ‖s.toFun x‖ ^ 2) ν :=
          (s.toFun.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hint_quad : ∀ t : ℝ, 0 ≤ ∫ x, (t - ‖s.toFun x‖) ^ 2 ∂ν :=
          fun t => integral_nonneg fun x => sq_nonneg _
        have hexpand : ∀ t : ℝ, ∫ x, (t - ‖s.toFun x‖) ^ 2 ∂ν =
            t ^ 2 * ν.real Set.univ - 2 * t * (∫ x, ‖s.toFun x‖ ∂ν) + ∫ x, ‖s.toFun x‖ ^ 2 ∂ν := by
          intro t
          have hfn : (fun x => (t - ‖s.toFun x‖) ^ 2) =
              fun x => (t ^ 2 - 2 * t * ‖s.toFun x‖) + ‖s.toFun x‖ ^ 2 := by
            ext x; ring
          have hsub : Integrable (fun x => t ^ 2 - 2 * t * ‖s.toFun x‖) ν :=
            (integrable_const (t ^ 2)).sub (hint1.const_mul (2 * t))
          rw [hfn, integral_add hsub hint2,
              integral_sub (integrable_const (t ^ 2)) (hint1.const_mul (2 * t)),
              integral_const, integral_const_mul, smul_eq_mul, mul_comm (ν.real Set.univ)]
        by_cases hν0 : ν.real Set.univ = 0
        · rw [hν0, zero_mul]
          have h0 : ∫ x, ‖s.toFun x‖ ∂ν = 0 := by
            have := hint_quad (-(∫ x, ‖s.toFun x‖ ∂ν))
            rw [hexpand, hν0, mul_zero, zero_sub] at this
            have hle : 0 ≤ ∫ x, ‖s.toFun x‖ ∂ν := integral_nonneg fun x => norm_nonneg _
            have hμ0 : ν Set.univ = 0 := by
              rw [measureReal_def] at hν0
              exact (ENNReal.toReal_eq_zero_iff _).mp hν0 |>.resolve_right (measure_ne_top ν Set.univ)
            have : ν = 0 := Measure.measure_univ_eq_zero.mp hμ0
            rw [this, integral_zero_measure]
          rw [h0]; norm_num
        · have hνpos : 0 < ν.real Set.univ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hν0)
          have hq := hint_quad ((∫ x, ‖s.toFun x‖ ∂ν) / ν.real Set.univ)
          rw [hexpand] at hq
          have hmul := mul_nonneg hq (le_of_lt hνpos)
          have hsimp : ((∫ x, ‖s.toFun x‖ ∂ν) / ν.real Set.univ) ^ 2 * ν.real Set.univ * ν.real Set.univ -
              2 * ((∫ x, ‖s.toFun x‖ ∂ν) / ν.real Set.univ) * (∫ x, ‖s.toFun x‖ ∂ν) * ν.real Set.univ +
              (∫ x, ‖s.toFun x‖ ^ 2 ∂ν) * ν.real Set.univ =
              ν.real Set.univ * (∫ x, ‖s.toFun x‖ ^ 2 ∂ν) - (∫ x, ‖s.toFun x‖ ∂ν) ^ 2 := by
            field_simp [ne_of_gt hνpos]; ring
          nlinarith
      have hnn : 0 ≤ ∫ x, ‖s.toFun x‖ ∂ν := integral_nonneg fun x => norm_nonneg _
      rw [← Real.sqrt_mul measureReal_nonneg]
      exact Real.le_sqrt_of_sq_le hsq_le
    exact le_trans h1 hcs
  -- Define continuous linear functional on LinearMap.range toL2 and extend via Hahn–Banach
  let M : Submodule ℂ (Lp E 2 ν) := LinearMap.range toL2
  have hwell : ∀ s₁ s₂ : SectionSpace P, toL2 s₁ = toL2 s₂ → Λ s₁ = Λ s₂ := by
    intro s₁ s₂ hEq
    have hdiff : toL2 (s₁ - s₂) = 0 := by rw [map_sub, hEq, sub_self]
    have h0 := hL2_bound (s₁ - s₂)
    rw [hdiff, norm_zero, mul_zero, map_sub] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  let φM_lin : M →ₗ[ℂ] ℂ :=
    { toFun := fun y => Λ (Classical.choose y.2)
      map_add' := fun y₁ y₂ => by
        have h1 := Classical.choose_spec y₁.2
        have h2 := Classical.choose_spec y₂.2
        have h12 := Classical.choose_spec (y₁ + y₂).2
        have hEq : toL2 (Classical.choose (y₁ + y₂).2) = toL2 (Classical.choose y₁.2 + Classical.choose y₂.2) := by
          rw [map_add, h1, h2, h12]; rfl
        rw [hwell _ _ hEq, map_add]
      map_smul' := fun c y => by
        have h1 := Classical.choose_spec y.2
        have hc := Classical.choose_spec (c • y).2
        have hEq : toL2 (Classical.choose (c • y).2) = toL2 (c • Classical.choose y.2) := by
          rw [map_smul, h1, hc]; rfl
        rw [hwell _ _ hEq, map_smul]; rfl }
  let φM : M →L[ℂ] ℂ :=
    φM_lin.mkContinuous (Real.sqrt (ν.real Set.univ)) fun y => by
      have hy := Classical.choose_spec y.2
      have hb := hL2_bound (Classical.choose y.2)
      rw [hy] at hb
      exact hb
  obtain ⟨Φ, hΦ_ext, _⟩ := exists_extension_norm_eq M φM
  let g : Lp E 2 ν := (InnerProductSpace.toDual ℂ (Lp E 2 ν)).symm Φ
  let σ : X → E := fun x => P x (g x)
  have hσ_meas : AEStronglyMeasurable σ ν :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hP.1.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable g))
  have hσ_proj : ∀ x, P x (σ x) = σ x := fun x =>
    congrArg (fun T => T (g x)) (hP.2.1 x)
  have hσ_rep : ∀ s : SectionSpace P, Λ s = ∫ x, ⟪σ x, s.toFun x⟫_ℂ ∂ν := by
    intro s
    have h1 : Λ s = φM ⟨toL2 s, s, rfl⟩ := by
      change Λ s = Λ (Classical.choose (⟨s, rfl⟩ : ∃ t, toL2 t = toL2 s))
      exact hwell _ _ (Classical.choose_spec (⟨s, rfl⟩ : ∃ t, toL2 t = toL2 s)).symm
    have h2 : φM ⟨toL2 s, s, rfl⟩ = Φ (toL2 s) := (hΦ_ext ⟨toL2 s, s, rfl⟩).symm
    have h3 : Φ (toL2 s) = ⟪g, toL2 s⟫_ℂ := by
      have hdual := congrArg (fun T => T (toL2 s))
        ((InnerProductSpace.toDual ℂ (Lp E 2 ν)).apply_symm_apply Φ)
      exact hdual.symm
    have h4 : ⟪g, toL2 s⟫_ℂ = ∫ x, ⟪g x, (toL2 s : X → E) x⟫_ℂ ∂ν :=
      L2.inner_def g (toL2 s)
    rw [h1, h2, h3, h4]
    refine integral_congr_ae ?_
    have hmem : MemLp s.toFun 2 ν :=
      s.toFun.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    filter_upwards [MemLp.coeFn_toLp hmem] with x hx
    change ⟪(g : X → E) x, (hmem.toLp s.toFun : X → E) x⟫_ℂ = ⟪σ x, s.toFun x⟫_ℂ
    rw [hx]
    dsimp only [σ]
    rw [hP.2.2 x (g x) (s.toFun x), s.proj_eq x]
  exact ⟨ν, σ, hν_reg, hν_fin, hσ_meas, hσ_proj, hν_int, hν_univ, hν_dom, hσ_rep, hν_uniq⟩

-- Section 4: Part 3 — Converse pairing and unit-section isometry

private lemma part3 {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (_hP : IsHermitianProj P) (ν : Measure X) [IsFiniteMeasure ν]
    (σ : SectionSpace P) :
    ∃ Λ : SectionSpace P →L[ℂ] ℂ,
      (∀ s : SectionSpace P, Λ s = ∫ x, ⟪σ.toFun x, s.toFun x⟫_ℂ ∂ν) ∧
      ‖Λ‖ ≤ ∫ x, ‖σ.toFun x‖ ∂ν ∧
      ((∀ x, ‖σ.toFun x‖ = 1) →
        ‖Λ‖ = ν.real Set.univ ∧
        ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → canonicalVariation P Λ f = ∫ x, f x ∂ν) := by
  have hint : ∀ s : SectionSpace P, Integrable (fun x => ⟪σ.toFun x, s.toFun x⟫_ℂ) ν := fun s =>
    (σ.toFun.continuous.inner s.toFun.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_σ : Integrable (fun x => ‖σ.toFun x‖) ν :=
    σ.toFun.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Λ_lin : SectionSpace P →ₗ[ℂ] ℂ :=
    { toFun := fun s => ∫ x, ⟪σ.toFun x, s.toFun x⟫_ℂ ∂ν
      map_add' := fun s t => by
        have h : (fun x => ⟪σ.toFun x, (s + t).toFun x⟫_ℂ) =
            fun x => ⟪σ.toFun x, s.toFun x⟫_ℂ + ⟪σ.toFun x, t.toFun x⟫_ℂ := by
          ext x; exact inner_add_right _ _ _
        rw [h, integral_add (hint s) (hint t)]
      map_smul' := fun c s => by
        have h : (fun x => ⟪σ.toFun x, (c • s).toFun x⟫_ℂ) =
            fun x => c • ⟪σ.toFun x, s.toFun x⟫_ℂ := by
          ext x; exact inner_smul_right _ _ _
        rw [h, integral_smul]; rfl }
  have hbound : ∀ s : SectionSpace P, ‖Λ_lin s‖ ≤ (∫ x, ‖σ.toFun x‖ ∂ν) * ‖s‖ := by
    intro s
    calc ‖∫ x, ⟪σ.toFun x, s.toFun x⟫_ℂ ∂ν‖
      _ ≤ ∫ x, ‖⟪σ.toFun x, s.toFun x⟫_ℂ‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖σ.toFun x‖ * ‖s‖ ∂ν := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (hint_σ.mul_const ‖s‖) (ae_of_all _ fun x => ?_)
          exact le_trans (norm_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_left (norm_eval_le_section s x) (norm_nonneg _))
      _ = (∫ x, ‖σ.toFun x‖ ∂ν) * ‖s‖ := integral_mul_const _ _
  let Λ : SectionSpace P →L[ℂ] ℂ := Λ_lin.mkContinuous (∫ x, ‖σ.toFun x‖ ∂ν) hbound
  have hΛ_op : ‖Λ‖ ≤ ∫ x, ‖σ.toFun x‖ ∂ν :=
    LinearMap.mkContinuous_norm_le Λ_lin (integral_nonneg fun _ => norm_nonneg _) hbound
  refine ⟨Λ, fun _ => rfl, hΛ_op, fun hunit => ?_⟩
  have hσ_int : ∫ x, ‖σ.toFun x‖ ∂ν = ν.real Set.univ := by
    simp [hunit, integral_const]
  have hvar : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → canonicalVariation P Λ f = ∫ x, f x ∂ν := by
    intro f hf
    have hint_f : Integrable f ν :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    apply le_antisymm
    · refine csSup_le (varSet_nonempty P Λ hf) ?_
      rintro r ⟨s, hs, rfl⟩
      calc (Λ s).re ≤ ‖Λ s‖ := Complex.re_le_norm _
        _ ≤ ∫ x, ‖⟪σ.toFun x, s.toFun x⟫_ℂ‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ x, f x ∂ν := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              hint_f (ae_of_all _ fun x => ?_)
            calc ‖⟪σ.toFun x, s.toFun x⟫_ℂ‖ ≤ ‖σ.toFun x‖ * ‖s.toFun x‖ := norm_inner_le_norm _ _
              _ = ‖s.toFun x‖ := by rw [hunit x, one_mul]
              _ ≤ f x := hs x
    · let s := smulRealSection f σ
      have hs : ∀ x, ‖s.toFun x‖ ≤ f x := fun x => by
        change ‖(f x : ℂ) • σ.toFun x‖ ≤ f x
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hf x), hunit x, mul_one]
      have hre : (Λ s).re = ∫ x, f x ∂ν := by
        have hfn : (fun x => ⟪σ.toFun x, s.toFun x⟫_ℂ) = fun x => ((f x : ℝ) : ℂ) := by
          ext x
          change ⟪σ.toFun x, (f x : ℂ) • σ.toFun x⟫_ℂ = (f x : ℂ)
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hunit x]
          simp
        change (∫ x, ⟪σ.toFun x, s.toFun x⟫_ℂ ∂ν).re = ∫ x, f x ∂ν
        rw [hfn]
        have hre_int := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint_f)
        simpa using hre_int.symm
      rw [← hre]
      exact le_csSup (varSet_bddAbove P Λ) ⟨s, hs, rfl⟩
  refine ⟨?_, hvar⟩
  rw [← canonicalVariation_one P Λ, hvar (ContinuousMap.const X 1) (fun _ => zero_le_one)]
  simp [integral_const]

-- Section 5: Part 4 — Canonical isometric identification inside C(X, ℂ^N)*

private lemma part4 {X : Type} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (hP : IsHermitianProj P) :
    ∃ E : (SectionSpace P →L[ℂ] ℂ) →ₗ[ℂ]
        (C(X, EuclideanSpace ℂ (Fin N)) →L[ℂ] ℂ),
      (∀ Λ f, E Λ f = Λ (projSection P hP f)) ∧
      (∀ Λ, ‖E Λ‖ = ‖Λ‖) ∧
      (∀ Λ f, E Λ (projSection P hP f).toFun = E Λ f) ∧
      (∀ Ψ : C(X, EuclideanSpace ℂ (Fin N)) →L[ℂ] ℂ,
        (∀ f, Ψ (projSection P hP f).toFun = Ψ f) →
        ∃! Λ, E Λ = Ψ) := by
  let projCLM : C(X, EuclideanSpace ℂ (Fin N)) →L[ℂ] SectionSpace P :=
    LinearMap.mkContinuous
      { toFun := projSection P hP
        map_add' := fun f g => by
          change SectionSpace.mk _ _ = SectionSpace.mk _ _
          congr 1; exact ContinuousMap.ext fun x => map_add (P x) (f x) (g x)
        map_smul' := fun c f => by
          change SectionSpace.mk _ _ = SectionSpace.mk _ _
          congr 1; exact ContinuousMap.ext fun x => map_smul (P x) c (f x) }
      1 fun f => by
        rw [one_mul]
        exact norm_section_le (norm_nonneg f) fun x =>
          le_trans (isHermitianProj_norm_le hP x (f x)) (ContinuousMap.norm_coe_le_norm f x)
  have hproj_norm : ‖projCLM‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hproj_idem : ∀ s : SectionSpace P, projSection P hP s.toFun = s := fun s => by
    cases s with | mk sf sp =>
    change SectionSpace.mk _ _ = SectionSpace.mk sf sp
    congr 1; exact ContinuousMap.ext fun x => sp x
  let E : (SectionSpace P →L[ℂ] ℂ) →ₗ[ℂ] (C(X, EuclideanSpace ℂ (Fin N)) →L[ℂ] ℂ) :=
    { toFun := fun Λ => Λ.comp projCLM
      map_add' := fun Λ₁ Λ₂ => by ext f; rfl
      map_smul' := fun c Λ => by ext f; rfl }
  refine ⟨E, fun _ _ => rfl, fun Λ => ?_, fun Λ f => ?_, fun Ψ hΨ => ?_⟩
  · apply le_antisymm
    · calc ‖E Λ‖ ≤ ‖Λ‖ * ‖projCLM‖ := ContinuousLinearMap.opNorm_comp_le Λ projCLM
        _ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left hproj_norm (norm_nonneg Λ)
        _ = ‖Λ‖ := mul_one _
    · refine ContinuousLinearMap.opNorm_le_bound Λ (norm_nonneg (E Λ)) fun s => ?_
      have h1 : Λ s = E Λ s.toFun := by
        change Λ s = Λ (projSection P hP s.toFun)
        rw [hproj_idem s]
      rw [h1]
      exact (E Λ).le_opNorm s.toFun
  · change Λ (projSection P hP (projSection P hP f).toFun) = Λ (projSection P hP f)
    rw [hproj_idem (projSection P hP f)]
  · let incCLM : SectionSpace P →L[ℂ] C(X, EuclideanSpace ℂ (Fin N)) :=
      LinearMap.mkContinuous
        { toFun := SectionSpace.toFun
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1 fun s => by rw [one_mul]; rfl
    refine ⟨Ψ.comp incCLM, ?_, ?_⟩
    · ext f
      exact hΨ f
    · intro Λ' hΛ'
      ext s
      have h1 := congrArg (fun T => T s.toFun) hΛ'
      change Λ' (projSection P hP s.toFun) = Ψ s.toFun at h1
      rw [hproj_idem s] at h1
      exact h1

end
end OMA_mo_322443

theorem OMA.solution : type_of% @OMA.S_mo_322443.main :=
  ⟨fun P _hP Λ =>
    ⟨OMA_mo_322443.canonicalVariation_smul P Λ,
     OMA_mo_322443.canonicalVariation_mono P Λ,
     OMA_mo_322443.canonicalVariation_add P Λ,
     OMA_mo_322443.canonicalVariation_one P Λ,
     OMA_mo_322443.norm_le_canonicalVariation P Λ⟩,
   fun P hP Λ => OMA_mo_322443.part2 P hP Λ,
   fun P hP ν _ σ => OMA_mo_322443.part3 P hP ν σ,
   fun P hP => OMA_mo_322443.part4 P hP⟩
