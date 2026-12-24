import OMAStatements.S_mo_448682
import Mathlib

namespace OMA.MO448682

open OMA.S_mo_448682

open OMA.S_mo_448682

theorem single_eq {n : ℕ} (i : Fin n) (y : ℕ) :
    (Multiplicative.ofAdd (Finsupp.single i y) : NodeLengths n) = nodeGen i ^ y := by
  unfold nodeGen
  rw [← ofAdd_nsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem hom_ext' {N : Type} [CommMonoid N] {n : ℕ} (g h : NodeLengths n →* N)
    (H : ∀ i, g (nodeGen i) = h (nodeGen i)) : g = h := by
  apply Finsupp.mulHom_ext
  intro x y
  rw [single_eq, map_pow, map_pow, H]

theorem chart_iff {k M : Type} [Field k] [CommMonoid M] {n : ℕ} (α : M →* k)
    (f : MvPolynomial (Fin n) k →ₐ[k] k) (ℓ : NodeLengths n →* M) :
    IsChartMorphism α f ℓ ↔ ∀ i, α (ℓ (nodeGen i)) = f (MvPolynomial.X i) := by
  constructor
  · intro h i
    exact DFunLike.congr_fun h (nodeGen i)
  · intro h
    apply hom_ext'
    intro i
    exact h i

theorem origin_X (k : Type) [Field k] (n : ℕ) (i : Fin n) :
    chartOrigin k n (MvPolynomial.X i) = 0 := by
  unfold chartOrigin
  rw [MvPolynomial.aeval_X]

theorem stratum_eq (k : Type) [Field k] (n : ℕ) :
    stratumStructure k n =
      (chartOrigin k n : MvPolynomial (Fin n) k →* k).comp (freeChart k n) := by
  apply hom_ext'
  intro i
  have h1 : nodeGen i ≠ (1 : NodeLengths n) := by
    intro h
    have h2 : Finsupp.single i 1 = (0 : Fin n →₀ ℕ) := congrArg Multiplicative.toAdd h
    have h3 := DFunLike.congr_fun h2 i
    simp at h3
  have h4 : stratumStructure k n (nodeGen i) = 0 := if_neg h1
  rw [h4]
  exact (origin_X k n i).symm

def liftHom {M : Type} [CommMonoid M] {n : ℕ} (m : Fin n → M) : NodeLengths n →* M where
  toFun p := ∏ i, m i ^ (Multiplicative.toAdd p i)
  map_one' := by simp
  map_mul' p q := by
    simp only [toAdd_mul, Finsupp.add_apply, pow_add]
    exact Finset.prod_mul_distrib

theorem liftHom_gen {M : Type} [CommMonoid M] {n : ℕ} (m : Fin n → M) (i : Fin n) :
    liftHom m (nodeGen i) = m i := by
  show ∏ j, m j ^ (Finsupp.single i 1 j) = m i
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem reach {k M : Type} [Field k] [CommMonoid M] (α : M →* k) (hα : IsLogStructure α)
    {n : ℕ} (c : Fin n → k) (hc : ∀ i, c i = 0 → ∃ m : M, α m = 0) :
    ∃ ℓ : NodeLengths n →* M, IsChartMorphism α (MvPolynomial.aeval c) ℓ := by
  have hm : ∀ i, ∃ m : M, α m = c i := by
    intro i
    by_cases h : c i = 0
    · obtain ⟨m, hm⟩ := hc i h
      exact ⟨m, hm.trans h.symm⟩
    · obtain ⟨⟨m, hm1⟩, hm2⟩ := hα.2 ⟨c i, isUnit_iff_ne_zero.mpr h⟩
      exact ⟨m, congrArg Subtype.val hm2⟩
  choose m hm using hm
  refine ⟨liftHom m, ?_⟩
  rw [chart_iff]
  intro i
  rw [liftHom_gen, hm i, MvPolynomial.aeval_X]

theorem main' : 
    ∀ (k M : Type) [Field k] [CommMonoid M] (α : M →* k), IsLogStructure α → ∀ n : ℕ,
    (∀ ℓ : NodeLengths n →* M, ∃! f, IsChartMorphism α f ℓ) ∧
    (∀ (ℓ : NodeLengths n →* M) (f : MvPolynomial (Fin n) k →ₐ[k] k),
      IsChartMorphism α f ℓ → (f = chartOrigin k n ↔ ∀ i, α (ℓ (nodeGen i)) = 0)) ∧
    (∀ ℓ : NodeLengths n →* M,
      α.comp ℓ = stratumStructure k n ↔ IsChartMorphism α (chartOrigin k n) ℓ) ∧
    (∀ c : Fin n → k, (∀ i, c i = 0 → ∃ m : M, α m = 0) →
      ∃ ℓ : NodeLengths n →* M, IsChartMorphism α (MvPolynomial.aeval c) ℓ) ∧
    (0 < n → ∃ (ℓ : NodeLengths n →* M) (f : MvPolynomial (Fin n) k →ₐ[k] k),
      IsChartMorphism α f ℓ ∧ f ≠ chartOrigin k n)
    := by
  intro k M _ _ α hα n
  refine ⟨fun ℓ => ExistsUnique.intro
    (MvPolynomial.aeval (fun i => α (ℓ (nodeGen i)))) ?_ ?_, ?_, ?_, ?_, ?_⟩
  · rw [chart_iff]
    intro i
    rw [MvPolynomial.aeval_X]
  · intro g hg
    rw [chart_iff] at hg
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    exact (hg i).symm
  · intro ℓ f hf
    rw [chart_iff] at hf
    constructor
    · intro h i
      rw [hf i, h]
      exact origin_X k n i
    · intro h
      apply MvPolynomial.algHom_ext
      intro i
      rw [← hf i, h i]
      exact (origin_X k n i).symm
  · intro ℓ
    unfold IsChartMorphism
    rw [stratum_eq]
  · intro c hc
    exact reach α hα c hc
  · intro hn
    obtain ⟨ℓ, hℓ⟩ := reach α hα (fun _ : Fin n => (1 : k)) (fun i h => absurd h one_ne_zero)
    refine ⟨ℓ, MvPolynomial.aeval (fun _ : Fin n => (1 : k)), hℓ, ?_⟩
    intro h
    have h2 := DFunLike.congr_fun h (MvPolynomial.X ⟨0, hn⟩)
    rw [MvPolynomial.aeval_X, origin_X] at h2
    exact one_ne_zero h2

end OMA.MO448682

theorem OMA.solution : type_of% @OMA.S_mo_448682.main := by
  exact OMA.MO448682.main'
