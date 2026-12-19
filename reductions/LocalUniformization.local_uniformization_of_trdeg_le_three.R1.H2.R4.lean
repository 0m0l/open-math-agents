import OMAReductions.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1
import Mathlib

/-!
Reduction of positive-characteristic local uniformization in transcendence degree
at most three. The rational curve case is proved here: if F = k(t) with t or t⁻¹
in the valuation ring, the polynomial chart is a PID, hence regular at the centre.
-/

open IsLocalRing Polynomial

namespace OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R4

/-- Transcendence degree one, but F is not a purely transcendental extension of k. -/
def H1 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (𝒪 : ValuationSubring F) (_ : ∀ x : k, algebraMap k F x ∈ 𝒪),
    𝒪 ≠ ⊤ → Algebra.trdeg k F = 1 →
    (∀ t : F, ¬ IsAlgebraic k t → IntermediateField.adjoin k ({t} : Set F) ≠ ⊤) →
    𝒪.HasLocalUniformization k

/-- Transcendence degree two or three. -/
def H2 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (𝒪 : ValuationSubring F) (_ : ∀ x : k, algebraMap k F x ∈ 𝒪),
    𝒪 ≠ ⊤ → 2 ≤ Algebra.trdeg k F → Algebra.trdeg k F ≤ 3 →
    𝒪.HasLocalUniformization k

section

private lemma hasLocalUniformization_of_rational_curve
    (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (𝒪 : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ 𝒪)
    (hrat : ∃ t : F, ¬ IsAlgebraic k t ∧ IntermediateField.adjoin k ({t} : Set F) = ⊤) :
    𝒪.HasLocalUniformization k := by
  classical
  obtain ⟨t₀, ht₀_indep, hK₀⟩ := hrat
  let t : F := if t₀ ∈ 𝒪 then t₀ else t₀⁻¹
  have ht_in : t ∈ 𝒪 := by
    dsimp only [t]
    split_ifs with h
    · exact h
    · exact (𝒪.mem_or_inv_mem t₀).resolve_left h
  have hK_eq : IntermediateField.adjoin k ({t} : Set F) =
      IntermediateField.adjoin k ({t₀} : Set F) := by
    dsimp only [t]
    split_ifs
    · rfl
    · apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact (IntermediateField.adjoin k ({t₀} : Set F)).inv_mem
          (IntermediateField.subset_adjoin k _ (Set.mem_singleton t₀))
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        simpa using (IntermediateField.adjoin k ({t₀⁻¹} : Set F)).inv_mem
          (IntermediateField.subset_adjoin k _ (Set.mem_singleton t₀⁻¹))
  have ht_trans : ¬ IsAlgebraic k t := by
    intro halg
    have : Algebra.IsAlgebraic k (IntermediateField.adjoin k ({t} : Set F)) :=
      IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    have ht₀_mem : t₀ ∈ IntermediateField.adjoin k ({t} : Set F) := by
      rw [hK_eq]
      exact IntermediateField.subset_adjoin k _ (Set.mem_singleton t₀)
    have ht₀_alg : IsAlgebraic k (⟨t₀, ht₀_mem⟩ : IntermediateField.adjoin k ({t} : Set F)) :=
      Algebra.IsAlgebraic.isAlgebraic _
    exact ht₀_indep (ht₀_alg.algHom (IntermediateField.val _))
  have hKtop : IntermediateField.adjoin k ({t} : Set F) = ⊤ := by
    rw [hK_eq, hK₀]
  let A₁ : Subalgebra k F := Algebra.adjoin k ({t} : Set F)
  have haeval_inj : Function.Injective (Polynomial.aeval (R := k) t) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact ht_trans ⟨p, hp0, hp⟩
  have haeval_range : (Polynomial.aeval (R := k) t).range = A₁ := by
    ext x
    rw [AlgHom.mem_range]
    change (∃ p : k[X], Polynomial.aeval t p = x) ↔ x ∈ Algebra.adjoin k ({t} : Set F)
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    rfl
  let ePoly : k[X] ≃ₐ[k] A₁ :=
    (AlgEquiv.ofInjective (Polynomial.aeval (R := k) t) haeval_inj).trans
      (Subalgebra.equivOfEq _ _ haeval_range)
  have hPIR : IsPrincipalIdealRing A₁ :=
    IsPrincipalIdealRing.of_surjective ePoly.toRingHom ePoly.surjective
  have hDed₁ : IsDedekindDomain A₁ := inferInstance
  have hFin : Algebra.FiniteType k A₁ :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  have hReg : IsRegularRing A₁ := inferInstance
  have hA₁_in_O : ∀ a : A₁, (a : F) ∈ 𝒪 := by
    rintro ⟨a, ha⟩
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      have hxt : x = t := Set.mem_singleton_iff.mp hx
      subst hxt
      exact ht_in
    · intro c; exact hk c
    · intro x y _ _ hx hy; exact add_mem hx hy
    · intro x y _ _ hx hy; exact mul_mem hx hy
  have hfrac : IsFractionRing A₁ F := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      have hy : (y : A₁) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
      exact isUnit_iff_ne_zero.mpr fun h0 => hy (Subtype.ext h0)
    · intro x
      have hx : x ∈ IntermediateField.adjoin k ({t} : Set F) := by
        rw [hKtop]
        trivial
      rw [IntermediateField.mem_adjoin_simple_iff] at hx
      obtain ⟨p, q, hpq⟩ := hx
      by_cases hq0 : Polynomial.aeval t q = 0
      · rw [hq0, div_zero] at hpq
        refine ⟨(0, 1), ?_⟩
        change x * (1 : F) = (0 : F)
        rw [mul_one, ← hpq]
      · have hqA : Polynomial.aeval t q ∈ A₁ := by
          rw [← haeval_range]; exact ⟨q, rfl⟩
        have hpA : Polynomial.aeval t p ∈ A₁ := by
          rw [← haeval_range]; exact ⟨p, rfl⟩
        have hqne : (⟨Polynomial.aeval t q, hqA⟩ : A₁) ≠ 0 := fun h => hq0 (congrArg Subtype.val h)
        refine ⟨(⟨Polynomial.aeval t p, hpA⟩, ⟨⟨Polynomial.aeval t q, hqA⟩,
          mem_nonZeroDivisors_iff_ne_zero.mpr hqne⟩), ?_⟩
        change x * Polynomial.aeval t q = Polynomial.aeval t p
        rw [hpq, div_mul_cancel₀ _ hq0]
    · intro x y hxy
      exact ⟨1, by simp [Subtype.ext (show (x : F) = (y : F) from hxy)]⟩
  exact ValuationSubring.hasLocalUniformization_of_isRegularRing 𝒪 A₁ hA₁_in_O

theorem main : H1 → H2 →
    OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1.H2 := by
  intro hRest hHigh
  intro k F _ _ _ _ p _ _ 𝒪 hk hne hlo hhi
  classical
  by_cases hge : (2 : Cardinal) ≤ Algebra.trdeg k F
  · exact hHigh k F p 𝒪 hk hne hge hhi
  · have hfin : Algebra.trdeg k F < Cardinal.aleph0 := trdeg_lt_aleph0 k F
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
    have hm_le : m ≤ 3 := by
      rw [hm] at hhi
      exact Nat.cast_le.mp hhi
    have hm_ge : 1 ≤ m := by
      rw [hm] at hlo
      exact Nat.cast_le.mp hlo
    have hm_lt : m < 2 := by
      rw [hm] at hge
      exact lt_of_not_ge (Nat.cast_le.not.mp hge)
    have hm1 : m = 1 := by omega
    have htr : Algebra.trdeg k F = 1 := by simpa [hm1] using hm
    by_cases hrat : ∃ t : F, ¬ IsAlgebraic k t ∧ IntermediateField.adjoin k ({t} : Set F) = ⊤
    · exact hasLocalUniformization_of_rational_curve k F 𝒪 hk hrat
    · have hall : ∀ t : F, ¬ IsAlgebraic k t →
          IntermediateField.adjoin k ({t} : Set F) ≠ ⊤ := by
        intro t ht hadj
        exact hrat ⟨t, ht, hadj⟩
      exact hRest k F p 𝒪 hk hne htr hall

end

end OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R4
