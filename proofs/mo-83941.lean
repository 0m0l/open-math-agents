import OMAStatements.S_mo_83941
import Mathlib

open MeasureTheory ProbabilityTheory
open Set
open scoped BigOperators
open OMA.S_mo_83941

theorem OMA.solution : type_of% @OMA.S_mo_83941.main := by
  intro α _ P _ π _ f g A hf hg ⟨Cf, hCf0, hCf⟩ ⟨Cg, hCg0, hCg⟩ hA
  set K := π ⊗ₘ P with hK
  have hint : ∀ h : α × α → ℝ, Measurable h → (∀ z, |h z| ≤ 4 * Cf * Cg) → Integrable h K := by
    intro h hm hC
    exact Integrable.mono' (integrable_const (4 * Cf * Cg)) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC z)
  have mf1 : Measurable fun z : α × α => f z.1 := hf.comp measurable_fst
  have mf2 : Measurable fun z : α × α => f z.2 := hf.comp measurable_snd
  have mg1 : Measurable fun z : α × α => g z.1 := hg.comp measurable_fst
  have mg2 : Measurable fun z : α × α => g z.2 := hg.comp measurable_snd
  have bnd : ∀ a b c : α, |(f a - f b) * g c| ≤ 4 * Cf * Cg := by
    intro a b c
    rw [abs_mul]
    have h1 : |f a - f b| ≤ 2 * Cf := by
      have := abs_sub (f a) (f b); linarith [hCf a, hCf b]
    have h2 := hCg c
    have : |f a - f b| * |g c| ≤ 2 * Cf * Cg :=
      mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
    nlinarith [mul_nonneg hCf0 hCg0]
  have bnd2 : ∀ a b : α, |(f a - f b) * (g a - g b)| ≤ 4 * Cf * Cg := by
    intro a b
    rw [abs_mul]
    have h1 : |f a - f b| ≤ 2 * Cf := by
      have := abs_sub (f a) (f b); linarith [hCf a, hCf b]
    have h2 : |g a - g b| ≤ 2 * Cg := by
      have := abs_sub (g a) (g b); linarith [hCg a, hCg b]
    have := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
    linarith
  set F1 : α × α → ℝ := fun z => (f z.2 - f z.1) * g z.1 with hF1
  set G1 : α × α → ℝ := fun z => (f z.2 - f z.1) * (g z.2 - g z.1) with hG1
  set G2 : α × α → ℝ := fun z => (f z.2 - f z.1) * g z.2 with hG2
  set G3 : α × α → ℝ := fun z => (f z.1 - f z.2) * g z.1 with hG3
  have iF1 : Integrable F1 K := hint F1 ((mf2.sub mf1).mul mg1) (fun z => bnd _ _ _)
  have iG1 : Integrable G1 K := hint G1 ((mf2.sub mf1).mul (mg2.sub mg1)) (fun z => bnd2 _ _)
  have iG2 : Integrable G2 K := hint G2 ((mf2.sub mf1).mul mg2) (fun z => bnd _ _ _)
  have iG3 : Integrable G3 K := hint G3 ((mf1.sub mf2).mul mg1) (fun z => bnd _ _ _)
  -- left side as an integral over A × univ
  have hL : ∫ x in A, Delta P f x * g x ∂π = ∫ z in A ×ˢ Set.univ, F1 z ∂K := by
    rw [hK, MeasureTheory.Measure.setIntegral_compProd hA MeasurableSet.univ iF1.integrableOn]
    simp only [Measure.restrict_univ]
    refine setIntegral_congr_fun hA (fun x _ => ?_)
    simp only [hF1, Delta]
    rw [integral_mul_const]
  have hsplit : A ×ˢ (Set.univ : Set α) = A ×ˢ A ∪ A ×ˢ Aᶜ := by
    rw [← Set.prod_union, Set.union_compl_self]
  have hdisj : Disjoint (A ×ˢ A) (A ×ˢ Aᶜ) :=
    Set.disjoint_prod.2 (Or.inr disjoint_compl_right)
  have hAA : MeasurableSet (A ×ˢ A) := hA.prod hA
  have hAAc : MeasurableSet (A ×ˢ Aᶜ) := hA.prod hA.compl
  rw [hL, hsplit, setIntegral_union hdisj hAAc iF1.integrableOn iF1.integrableOn]
  have hswap : ∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.2 ∂(K.map Prod.swap) =
      ∫ z in A ×ˢ A, G3 z ∂K := by
    have mG2 : Measurable G2 := (mf2.sub mf1).mul mg2
    rw [setIntegral_map (f := G2) hAA mG2.aestronglyMeasurable
      measurable_swap.aemeasurable, Set.preimage_swap_prod]
    rfl
  rw [hswap]
  have hcomb : ∫ z in A ×ˢ A, F1 z ∂K =
      ∫ z in A ×ˢ A, (-(1 / 2 : ℝ) * G1 z + (1 / 2 : ℝ) * (G2 z - G3 z)) ∂K := by
    refine setIntegral_congr_fun hAA (fun z _ => ?_)
    simp only [hF1, hG1, hG2, hG3]
    ring
  have h1 : Integrable (fun z => -(1 / 2 : ℝ) * G1 z) (K.restrict (A ×ˢ A)) :=
    iG1.integrableOn.const_mul _
  have h2 : Integrable (fun z => (1 / 2 : ℝ) * (G2 z - G3 z)) (K.restrict (A ×ˢ A)) :=
    (iG2.integrableOn.sub iG3.integrableOn).const_mul _
  rw [hcomb, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_sub (f := G2) (g := G3) iG2.integrableOn iG3.integrableOn]
