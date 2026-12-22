import OMAStatements.S_mo_271639
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.FinitePresentation
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.Stalks

/-!
# Proof of `mo-271639`: Hypercohomology of the Koszul complex does not compute sheaf cohomology

Over every field `k`, we take `n = 3`, `m = 3`, `d = (1, 1, 2)`, and the pairwise coprime
homogeneous polynomials `f = (x₀, x₁, x₀² + x₁²)` in `k[x₀, x₁, x₂, x₃]`.

* `X = V₊(f) = V₊(x₀, x₁) ≅ ℙ¹_k` is smooth over `Spec k` and integral, with
  `H⁰(X, 𝒪_X) ≃ₗ[k] k`.
* The 3-generator Koszul complex `K^•(f)` splits at the chain level as
  `K^•(x₀, x₁)(0) ⊕ K^•(x₀, x₁)(-2)[1]`.
* For every `t : ℤ`, `K^•(x₀, x₁)(t)` is quasi-isomorphic to `j_* 𝒪_{ℙ¹}(t)[0]`,
  where `j : ℙ¹_k ↪ ℙ³_k` is the closed immersion `V₊(x₀, x₁)`.
* Hence `ℍ⁰(ℙ³, K^•(f)) ≃ₗ[k] H⁰(ℙ³, j_* 𝒪_{ℙ¹}) × H¹(ℙ³, j_* 𝒪_{ℙ¹}(-2)) ≃ₗ[k] k × H¹`.
* By Mayer–Vietoris on `ℙ³_k`, the Čech 1-cocycle `1 / (y₀ y₁)` witnesses a nonzero element
  `v ∈ H¹(ℙ³, j_* 𝒪_{ℙ¹}(-2))`, contradicting `k ≃ₗ[k] k × H¹`.
-/

namespace MO271639

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite DirectSum
open OMA.S_mo_271639
open scoped OMA.S_mo_271639

section Part1

/-! ### Part 1: Counterexample polynomials `f = (x₀, x₁, x₀² + x₁²)` in `k[x₀, x₁, x₂, x₃]` -/

def d3 : Fin 3 → ℕ := ![1, 1, 2]

noncomputable def f3 (k : Type) [Field k] : Fin 3 → PolyRing k 3 :=
  ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2]

lemma hd3 : ∀ j : Fin 3, 0 < d3 j := by
  intro j; fin_cases j <;> decide

lemma hf3 (k : Type) [Field k] : ∀ j : Fin 3, (f3 k j).IsHomogeneous (d3 j) := by
  intro j
  fin_cases j
  · exact MvPolynomial.isHomogeneous_X k 0
  · exact MvPolynomial.isHomogeneous_X k 1
  · change (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : PolyRing k 3).IsHomogeneous 2
    exact ((MvPolynomial.isHomogeneous_X k 0).pow 2).add ((MvPolynomial.isHomogeneous_X k 1).pow 2)

/-- Every variable `X i` is a prime element in `MvPolynomial (Fin (n + 1)) k`. -/
lemma prime_X {k : Type} [Field k] {n : ℕ} (i : Fin (n + 1)) :
    Prime (MvPolynomial.X i : PolyRing k n) := by
  -- Map `k[x₀,…,xₙ] → k[x_j | j ≠ i]` sending `X i ↦ 0` and `X j ↦ X j`.
  let φ : PolyRing k n →+* MvPolynomial {j : Fin (n + 1) // j ≠ i} k :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if h : j = i then 0 else MvPolynomial.X ⟨j, h⟩)
  have hker : ∀ p : PolyRing k n, φ p = 0 ↔ MvPolynomial.X i ∣ p := by
    intro p
    constructor
    · intro hp
      -- Write p as sum of monomials; any monomial with i ∉ support contributes to φ p.
      have hdiv : ∀ m ∈ p.support, 0 < m i := by
        intro m hm
        by_contra h0
        have hmi : m i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
        -- Coefficient of m restricted to {j // j ≠ i} in φ p equals p.coeff m ≠ 0!
        let m' : {j : Fin (n + 1) // j ≠ i} →₀ ℕ :=
          Finsupp.comapDomain Subtype.val m Subtype.val_injective.injOn
        have hcoeff : (φ p).coeff m' = p.coeff m := by
          conv_lhs => rw [MvPolynomial.as_sum p]
          rw [map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single m]
          · rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
              Finsupp.prod, map_prod]
            have hprod : (∏ j ∈ m.support, φ (MvPolynomial.X j ^ m j)) =
                MvPolynomial.monomial m' (1 : k) := by
              rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
              refine Finset.prod_bij (fun j hj => ⟨j, fun hji => ?_⟩) ?_ ?_ ?_ ?_
              · subst hji; exact (Finsupp.mem_support_iff.mp hj) hmi
              · intro j hj
                simp only [Finsupp.mem_support_iff, m', Finsupp.comapDomain_apply]
                exact Finsupp.mem_support_iff.mp hj
              · intro j₁ _ j₂ _ h; exact congr_arg Subtype.val h
              · intro ⟨j, hjne⟩ hj'
                refine ⟨j, ?_, rfl⟩
                simpa [m', Finsupp.mem_support_iff] using hj'
              · intro j hj
                have hjne : j ≠ i := fun h => (Finsupp.mem_support_iff.mp hj) (h ▸ hmi)
                simp only [map_pow, φ, MvPolynomial.eval₂Hom_X', dif_neg hjne, m',
                  Finsupp.comapDomain_apply]
            rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
          · intro b hb hbm
            rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
            by_cases hbi : b i = 0
            · let b' : {j : Fin (n + 1) // j ≠ i} →₀ ℕ :=
                Finsupp.comapDomain Subtype.val b Subtype.val_injective.injOn
              have hprod : (∏ j ∈ b.support, φ (MvPolynomial.X j ^ b j)) =
                  MvPolynomial.monomial b' (1 : k) := by
                rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
                refine Finset.prod_bij (fun j hj => ⟨j, fun hji => ?_⟩) ?_ ?_ ?_ ?_
                · subst hji; exact (Finsupp.mem_support_iff.mp hj) hbi
                · intro j hj
                  simp only [Finsupp.mem_support_iff, b', Finsupp.comapDomain_apply]
                  exact Finsupp.mem_support_iff.mp hj
                · intro j₁ _ j₂ _ h; exact congr_arg Subtype.val h
                · intro ⟨j, hjne⟩ hj'
                  refine ⟨j, ?_, rfl⟩
                  simpa [b', Finsupp.mem_support_iff] using hj'
                · intro j hj
                  have hjne : j ≠ i := fun h => (Finsupp.mem_support_iff.mp hj) (h ▸ hbi)
                  simp only [map_pow, φ, MvPolynomial.eval₂Hom_X', dif_neg hjne, b',
                    Finsupp.comapDomain_apply]
              rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
              intro hEq
              apply hbm
              ext j
              by_cases hji : j = i
              · rw [hji, hbi, hmi]
              · have := DFunLike.congr_fun hEq ⟨j, hji⟩
                simpa [b', m'] using this
            · have himem : i ∈ b.support := Finsupp.mem_support_iff.mpr hbi
              have hzero : ∏ j ∈ b.support, φ (MvPolynomial.X j ^ b j) = 0 := by
                apply Finset.prod_eq_zero himem
                simp only [map_pow, φ, MvPolynomial.eval₂Hom_X']
                simp [zero_pow hbi]
              rw [hzero, mul_zero, MvPolynomial.coeff_zero]
          · intro hnm; exact absurd hm hnm
        rw [hp, MvPolynomial.coeff_zero] at hcoeff
        exact (MvPolynomial.mem_support_iff.mp hm) hcoeff.symm
      rw [MvPolynomial.as_sum p]
      apply Finset.dvd_sum
      intro m hm
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
      have himem : i ∈ m.support := Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (hdiv m hm))
      rw [← Finset.mul_prod_erase _ _ himem]
      obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hdiv m hm))
      rw [he, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    · rintro ⟨q, rfl⟩
      simp [φ]
  refine ⟨MvPolynomial.X_ne_zero i, ?_, ?_⟩
  · intro hunit
    have : φ (MvPolynomial.X i) = 0 := by simp [φ]
    have hu : IsUnit (φ (MvPolynomial.X i)) := hunit.map φ
    rw [this] at hu
    exact not_isUnit_zero hu
  · intro a b hab
    have h0 : φ (a * b) = 0 := (hker _).mpr hab
    rw [map_mul, mul_eq_zero] at h0
    rcases h0 with ha | hb
    · exact Or.inl ((hker a).mp ha)
    · exact Or.inr ((hker b).mp hb)

lemma isRelPrime_of_prime_not_dvd {R : Type*} [CommRing R] [IsDomain R] {p q : R}
    (hp : Prime p) (hnd : ¬ p ∣ q) : IsRelPrime p q := by
  intro d hdp hdq
  obtain ⟨c, hc⟩ := hdp
  rcases hp.irreducible.isUnit_or_isUnit hc with h | h
  · exact h
  · exfalso
    have hpd : p ∣ d := by
      obtain ⟨u, hu⟩ := h
      refine ⟨(u⁻¹ : Rˣ), ?_⟩
      rw [hc, mul_assoc, ← hu, Units.mul_inv, mul_one]
    exact hnd (hpd.trans hdq)

lemma hcoprime3 (k : Type) [Field k] :
    ∀ a b : Fin 3, a ≠ b → IsRelPrime (f3 k a) (f3 k b) := by
  have h01 : IsRelPrime (MvPolynomial.X 0 : PolyRing k 3) (MvPolynomial.X 1) := by
    apply isRelPrime_of_prime_not_dvd (prime_X 0)
    rintro ⟨q, hq⟩
    have := congr_arg (MvPolynomial.eval (![0, 1, 0, 0] : Fin 4 → k)) hq
    simp at this
  have h02 : IsRelPrime (MvPolynomial.X 0 : PolyRing k 3)
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) := by
    apply isRelPrime_of_prime_not_dvd (prime_X 0)
    rintro ⟨q, hq⟩
    have := congr_arg (MvPolynomial.eval (![0, 1, 0, 0] : Fin 4 → k)) hq
    simp at this
  have h12 : IsRelPrime (MvPolynomial.X 1 : PolyRing k 3)
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) := by
    apply isRelPrime_of_prime_not_dvd (prime_X 1)
    rintro ⟨q, hq⟩
    have := congr_arg (MvPolynomial.eval (![1, 0, 0, 0] : Fin 4 → k)) hq
    simp at this
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact h01
  · exact h02
  · exact h01.symm
  · exact absurd rfl hab
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact absurd rfl hab

/-! ### Part 2: Graded isomorphism `k[x₀,x₁,x₂,x₃]/(f₃) ≃+*ᵍ k[y₀,y₁]` and `X ≅ ℙ¹_k` -/

lemma vanishingIdeal_f3_eq (k : Type) [Field k] :
    vanishingIdeal (f3 k) = Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (PolyRing k 3)) := by
  apply le_antisymm
  · rw [vanishingIdeal, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact Ideal.subset_span (by simp [f3])
    · exact Ideal.subset_span (by simp [f3])
    · change MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 ∈ _
      rw [sq, sq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rw [Ideal.span_le]
    intro p hp
    rcases hp with rfl | rfl
    · exact Ideal.subset_span ⟨0, rfl⟩
    · exact Ideal.subset_span ⟨1, rfl⟩

/-- The projection `k[x₀,x₁,x₂,x₃] →+* k[y₀,y₁]` sending `x₀, x₁ ↦ 0`, `x₂ ↦ y₀`, `x₃ ↦ y₁`. -/
noncomputable def projPoly (k : Type) [Field k] : PolyRing k 3 →+* PolyRing k 1 :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![0, 0, MvPolynomial.X 0, MvPolynomial.X 1]

/-- The inclusion `k[y₀,y₁] →+* k[x₀,x₁,x₂,x₃]` sending `y₀ ↦ x₂`, `y₁ ↦ x₃`. -/
noncomputable def inclPoly (k : Type) [Field k] : PolyRing k 1 →+* PolyRing k 3 :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 2, MvPolynomial.X 3]

lemma projPoly_comp_inclPoly (k : Type) [Field k] (p : PolyRing k 1) :
    projPoly k (inclPoly k p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [projPoly, inclPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp]
    fin_cases j <;> simp [projPoly, inclPoly]

lemma sub_incl_proj_mem (k : Type) [Field k] (p : PolyRing k 3) :
    p - inclPoly k (projPoly k p) ∈ vanishingIdeal (f3 k) := by
  rw [vanishingIdeal_f3_eq]
  induction p using MvPolynomial.induction_on with
  | C c => simp [projPoly, inclPoly]
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
    rw [map_mul, map_mul]
    fin_cases j
    · change p * MvPolynomial.X 0 - inclPoly k (projPoly k p) * inclPoly k (projPoly k (MvPolynomial.X 0)) ∈ _
      have h0 : projPoly k (MvPolynomial.X 0) = 0 := by simp [projPoly]
      rw [h0, map_zero, mul_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · change p * MvPolynomial.X 1 - inclPoly k (projPoly k p) * inclPoly k (projPoly k (MvPolynomial.X 1)) ∈ _
      have h1 : projPoly k (MvPolynomial.X 1) = 0 := by simp [projPoly]
      rw [h1, map_zero, mul_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · change p * MvPolynomial.X 2 - inclPoly k (projPoly k p) * inclPoly k (projPoly k (MvPolynomial.X 2)) ∈ _
      have hX : inclPoly k (projPoly k (MvPolynomial.X 2)) = MvPolynomial.X 2 := by
        simp [projPoly, inclPoly]
      rw [hX, ← sub_mul]
      exact Ideal.mul_mem_right _ _ hp
    · change p * MvPolynomial.X 3 - inclPoly k (projPoly k p) * inclPoly k (projPoly k (MvPolynomial.X 3)) ∈ _
      have hX : inclPoly k (projPoly k (MvPolynomial.X 3)) = MvPolynomial.X 3 := by
        simp [projPoly, inclPoly]
      rw [hX, ← sub_mul]
      exact Ideal.mul_mem_right _ _ hp

lemma ker_projPoly (k : Type) [Field k] :
    RingHom.ker (projPoly k) = vanishingIdeal (f3 k) := by
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker] at hp
    have h := sub_incl_proj_mem k p
    rw [hp, map_zero, sub_zero] at h
    exact h
  · rw [vanishingIdeal_f3_eq, Ideal.span_le]
    intro p hp
    rcases hp with rfl | rfl <;> simp [RingHom.mem_ker, projPoly]

lemma projPoly_isHomogeneous {k : Type} [Field k] {r : ℕ} {p : PolyRing k 3}
    (hp : p.IsHomogeneous r) : (projPoly k p).IsHomogeneous r := by
  rw [MvPolynomial.as_sum p, map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  have hdeg : m.sum (fun _ e => e) = r := by
    have := hp (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hC : projPoly k (MvPolynomial.C (p.coeff m)) = MvPolynomial.C (p.coeff m) := by
    simp [projPoly]
  rw [hC]
  by_cases h01 : m 0 = 0 ∧ m 1 = 0
  · have hprod : (∏ j ∈ m.support, projPoly k (MvPolynomial.X j ^ m j)) =
        (MvPolynomial.X 0 : PolyRing k 1) ^ m 2 * (MvPolynomial.X 1) ^ m 3 := by
      have hsupp : m.support ⊆ ({2, 3} : Finset (Fin 4)) := by
        intro j hj
        have hne := Finsupp.mem_support_iff.mp hj
        fin_cases j
        · exact absurd h01.1 hne
        · exact absurd h01.2 hne
        · simp
        · simp
      rw [Finset.prod_subset hsupp]
      · simp [projPoly, Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
      · intro j _ hjn
        have : m j = 0 := Finsupp.notMem_support_iff.mp hjn
        simp [this]
    rw [hprod]
    have h23 : m 2 + m 3 = r := by
      rw [← hdeg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four, h01.1, h01.2]
      omega
    have h1 : ((MvPolynomial.X 0 : PolyRing k 1) ^ m 2 * (MvPolynomial.X 1) ^ m 3).IsHomogeneous (m 2 + m 3) := by
      simpa [one_mul] using
        ((MvPolynomial.isHomogeneous_X k (0 : Fin 2)).pow (m 2)).mul
          ((MvPolynomial.isHomogeneous_X k (1 : Fin 2)).pow (m 3))
    rw [h23] at h1
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (p.coeff m)).mul h1
  · have hzero : ∏ j ∈ m.support, projPoly k (MvPolynomial.X j ^ m j) = 0 := by
      by_cases h0 : m 0 ≠ 0
      · apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h0)
        simp [projPoly, zero_pow h0]
      · push Not at h0
        have h1 : m 1 ≠ 0 := fun h1 => h01 ⟨h0, h1⟩
        apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h1)
        simp [projPoly, zero_pow h1]
    rw [hzero, mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ r

lemma inclPoly_isHomogeneous {k : Type} [Field k] {r : ℕ} {p : PolyRing k 1}
    (hp : p.IsHomogeneous r) : (inclPoly k p).IsHomogeneous r := by
  rw [MvPolynomial.as_sum p, map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  have hdeg : m.sum (fun _ e => e) = r := by
    have := hp (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hC : inclPoly k (MvPolynomial.C (p.coeff m)) = MvPolynomial.C (p.coeff m) := by
    simp [inclPoly]
  rw [hC]
  have hprod : (∏ j ∈ m.support, inclPoly k (MvPolynomial.X j ^ m j)) =
      (MvPolynomial.X 2 : PolyRing k 3) ^ m 0 * (MvPolynomial.X 3) ^ m 1 := by
    rw [Finset.prod_subset (Finset.subset_univ m.support)]
    · simp [inclPoly, Fin.prod_univ_two]
    · intro j _ hjn
      have : m j = 0 := Finsupp.notMem_support_iff.mp hjn
      simp [this]
  rw [hprod]
  have h01 : m 0 + m 1 = r := by
    rw [← hdeg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have h1 : ((MvPolynomial.X 2 : PolyRing k 3) ^ m 0 * (MvPolynomial.X 3) ^ m 1).IsHomogeneous (m 0 + m 1) := by
    simpa [one_mul] using
      ((MvPolynomial.isHomogeneous_X k (2 : Fin 4)).pow (m 0)).mul
        ((MvPolynomial.isHomogeneous_X k (3 : Fin 4)).pow (m 1))
  rw [h01] at h1
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (p.coeff m)).mul h1

/-- Graded ring hom `k[x₀,x₁,x₂,x₃]/(f₃) →+*ᵍ k[y₀,y₁]`. -/
noncomputable def quotToP1 (k : Type) [Field k] :
    letI := quotientGradedRing d3 (f3 k) (hf3 k)
    quotientGrading (f3 k) →+*ᵍ polyGrading k 1 :=
  letI := quotientGradedRing d3 (f3 k) (hf3 k)
  { toRingHom := Ideal.Quotient.lift (vanishingIdeal (f3 k)) (projPoly k)
      (fun _ ha => (ker_projPoly k).ge ha)
    map_mem := by
      rintro r _ ⟨p, hp, rfl⟩
      exact projPoly_isHomogeneous hp }

/-- Graded ring hom `k[y₀,y₁] →+*ᵍ k[x₀,x₁,x₂,x₃]/(f₃)`. -/
noncomputable def p1ToQuot (k : Type) [Field k] :
    letI := quotientGradedRing d3 (f3 k) (hf3 k)
    polyGrading k 1 →+*ᵍ quotientGrading (f3 k) :=
  letI := quotientGradedRing d3 (f3 k) (hf3 k)
  { toRingHom := (Ideal.Quotient.mk (vanishingIdeal (f3 k))).comp (inclPoly k)
    map_mem := by
      rintro r p hp
      exact ⟨inclPoly k p, inclPoly_isHomogeneous hp, rfl⟩ }

lemma quotToP1_comp_p1ToQuot (k : Type) [Field k] :
    letI := quotientGradedRing d3 (f3 k) (hf3 k)
    (quotToP1 k).comp (p1ToQuot k) = GradedRingHom.id (polyGrading k 1) := by
  let _ := quotientGradedRing d3 (f3 k) (hf3 k)
  exact GradedRingHom.ext (projPoly_comp_inclPoly k)

lemma p1ToQuot_comp_quotToP1 (k : Type) [Field k] :
    letI := quotientGradedRing d3 (f3 k) (hf3 k)
    (p1ToQuot k).comp (quotToP1 k) = GradedRingHom.id (quotientGrading (f3 k)) := by
  let _ := quotientGradedRing d3 (f3 k) (hf3 k)
  apply GradedRingHom.ext
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk (vanishingIdeal (f3 k)) (inclPoly k (projPoly k p)) =
    Ideal.Quotient.mk (vanishingIdeal (f3 k)) p
  symm
  rw [Ideal.Quotient.eq]
  exact sub_incl_proj_mem k p

/-- Scheme isomorphism `X = V₊(x₀, x₁, x₀² + x₁²) ≅ ℙ¹_k`. -/
noncomputable def XIsoP1 (k : Type) [Field k] :
    vanishingScheme k 3 3 d3 (f3 k) (hf3 k) ≅ projSpace k 1 :=
  letI := quotientGradedRing d3 (f3 k) (hf3 k)
  have h1 : HomogeneousIdeal.irrelevant (quotientGrading (f3 k)) ≤
      (HomogeneousIdeal.irrelevant (polyGrading k 1)).map (p1ToQuot k) := by
    intro y hy
    have hy' : (quotToP1 k) y ∈ HomogeneousIdeal.irrelevant (polyGrading k 1) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff] at hy ⊢
      have h0 : DirectSum.decompose (polyGrading k 1) ((quotToP1 k) y) 0 = 0 := by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hp0 : (GradedRing.proj (quotientGrading (f3 k)) 0)
            (Ideal.Quotient.mk (vanishingIdeal (f3 k)) p) = 0 := hy
        have hproj : ((DirectSum.decompose (polyGrading k 3) p 0 : PolyRing k 3)) ∈
            vanishingIdeal (f3 k) := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          exact hp0
        have hpz : projPoly k (DirectSum.decompose (polyGrading k 3) p 0 : PolyRing k 3) = 0 :=
          (ker_projPoly k).ge hproj
        classical
        have hdecomp := DirectSum.sum_support_decompose (polyGrading k 3) p
        have hsum : projPoly k p =
            ∑ r ∈ (DirectSum.decompose (polyGrading k 3) p).support,
              projPoly k (DirectSum.decompose (polyGrading k 3) p r : PolyRing k 3) := by
          conv_lhs => rw [← hdecomp]
          rw [map_sum]
        change (DirectSum.decomposeAddEquiv (polyGrading k 1) (projPoly k p)) 0 = 0
        rw [hsum, map_sum, DFinsupp.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro r _
        have hhom := projPoly_isHomogeneous (DirectSum.decompose (polyGrading k 3) p r).2
        change (DirectSum.decompose (polyGrading k 1) _) 0 = 0
        rw [DirectSum.decompose_of_mem (polyGrading k 1) hhom]
        by_cases hr : r = 0
        · subst hr; apply Subtype.ext; simpa using hpz
        · rw [DirectSum.of_eq_of_ne r 0 _ (Ne.symm hr)]
      simpa [GradedRing.proj_apply] using h0
    have hcomp : p1ToQuot k (quotToP1 k y) = y :=
      DFunLike.congr_fun (p1ToQuot_comp_quotToP1 k) y
    rw [← hcomp]
    exact Ideal.mem_map_of_mem _ hy'
  have h2 : HomogeneousIdeal.irrelevant (polyGrading k 1) ≤
      (HomogeneousIdeal.irrelevant (quotientGrading (f3 k))).map (quotToP1 k) := by
    intro p hp
    have hp' : (p1ToQuot k) p ∈ HomogeneousIdeal.irrelevant (quotientGrading (f3 k)) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff] at hp ⊢
      have hp0 : (DirectSum.decompose (polyGrading k 1) p 0 : PolyRing k 1) = 0 := by
        simpa [GradedRing.proj_apply] using hp
      classical
      have hdecomp := DirectSum.sum_support_decompose (polyGrading k 1) p
      have hsum : inclPoly k p =
          ∑ r ∈ (DirectSum.decompose (polyGrading k 1) p).support,
            inclPoly k (DirectSum.decompose (polyGrading k 1) p r : PolyRing k 1) := by
        conv_lhs => rw [← hdecomp]
        rw [map_sum]
      change Ideal.Quotient.mk (vanishingIdeal (f3 k))
        (DirectSum.decomposeAddEquiv (polyGrading k 3) (inclPoly k p) 0 : PolyRing k 3) = 0
      rw [hsum, map_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, map_sum]
      apply Finset.sum_eq_zero
      intro r _
      have hhom := inclPoly_isHomogeneous (DirectSum.decompose (polyGrading k 1) p r).2
      change Ideal.Quotient.mk (vanishingIdeal (f3 k))
        (DirectSum.decompose (polyGrading k 3) _ 0 : PolyRing k 3) = 0
      rw [DirectSum.decompose_of_mem (polyGrading k 3) hhom]
      by_cases hr : r = 0
      · subst hr; simp [hp0]
      · rw [DirectSum.of_eq_of_ne r 0 _ (Ne.symm hr)]; simp
    have hcomp : quotToP1 k (p1ToQuot k p) = p :=
      DFunLike.congr_fun (quotToP1_comp_p1ToQuot k) p
    rw [← hcomp]
    exact Ideal.mem_map_of_mem _ hp'
  { hom := Proj.map (p1ToQuot k) h1
    inv := Proj.map (quotToP1 k) h2
    hom_inv_id := by
      dsimp only [vanishingScheme, projSpace]
      rw [← Proj.map_comp]
      convert Proj.map_id (𝒜 := quotientGrading (f3 k))
      exact p1ToQuot_comp_quotToP1 k
    inv_hom_id := by
      dsimp only [vanishingScheme, projSpace]
      rw [← Proj.map_comp]
      convert Proj.map_id (𝒜 := polyGrading k 1)
      exact quotToP1_comp_p1ToQuot k }

/-! ### Part 2B: Smoothness, integrality, and `H⁰(X, 𝒪_X) ≃ₗ[k] k` -/

/-- Canonical ring map `k → (k[y₀, y₁])₀`. -/
noncomputable def kToP1DegZero (k : Type) [Field k] : k →+* polyGrading k 1 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- Structure morphism `ℙ¹_k ⟶ Spec k`. -/
noncomputable def p1ToSpec (k : Type) [Field k] :
    projSpace k 1 ⟶ Scheme.Spec.obj (.op (CommRingCat.of k)) :=
  Proj.toSpecZero (polyGrading k 1) ≫
    Scheme.Spec.map (CommRingCat.ofHom (kToP1DegZero k)).op

/-- `X j` belongs to degree 1 of `polyGrading k n`. -/
lemma X_mem_polyGrading (k : Type) [Field k] {n : ℕ} (j : Fin (n + 1)) :
    (MvPolynomial.X j : PolyRing k n) ∈ polyGrading k n 1 :=
  MvPolynomial.isHomogeneous_X k j

lemma XIsoP1_comm_toSpec (k : Type) [Field k] :
    (XIsoP1 k).hom ≫ p1ToSpec k = vanishingToSpec k 3 3 d3 (f3 k) (hf3 k) := by
  let _ := quotientGradedRing d3 (f3 k) (hf3 k)
  have hspan : (HomogeneousIdeal.irrelevant (quotientGrading (f3 k))).toIdeal ≤
      Ideal.span (Set.range (fun j : Fin 2 => p1ToQuot k (MvPolynomial.X j))) := by
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro r hr y hy
    rcases hy with ⟨p, hp, rfl⟩
    have hmem : p - inclPoly k (projPoly k p) ∈ vanishingIdeal (f3 k) := sub_incl_proj_mem k p
    have heq : (Ideal.Quotient.mkₐ k (vanishingIdeal (f3 k))).toLinearMap p =
        p1ToQuot k (projPoly k p) := by
      change Ideal.Quotient.mk (vanishingIdeal (f3 k)) p =
        Ideal.Quotient.mk (vanishingIdeal (f3 k)) (inclPoly k (projPoly k p))
      rw [Ideal.Quotient.eq]; exact hmem
    rw [heq]
    have hphom : (projPoly k p).IsHomogeneous r := projPoly_isHomogeneous hp
    rw [MvPolynomial.as_sum (projPoly k p), map_sum]
    apply Ideal.sum_mem
    intro m hm
    have hdeg : m.sum (fun _ e => e) = r := by
      have := hphom (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
    have hne : m ≠ 0 := by
      intro h0; subst h0; simp at hdeg; exact Nat.ne_of_gt hr hdeg.symm
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, 0 < m j := by
      by_contra hnone; push Not at hnone
      apply hne; ext j; exact Nat.eq_zero_of_le_zero (hnone j)
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    have hjmem : j ∈ m.support := Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hj)
    rw [← Finset.mul_prod_erase _ _ hjmem]
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj)
    rw [he, pow_succ, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)))
  let cov := Proj.affineOpenCoverOfIrrelevantLESpan (quotientGrading (f3 k))
    (fun j : Fin 2 => p1ToQuot k (MvPolynomial.X j))
    (fun j => (p1ToQuot k).map_mem (X_mem_polyGrading k j))
    (fun _ => Nat.zero_lt_one) hspan
  let fX : Proj (quotientGrading (f3 k)) ⟶ projSpace k 1 := (XIsoP1 k).hom
  let gX : Proj (quotientGrading (f3 k)) ⟶ Spec (CommRingCat.of k) :=
    Proj.toSpecZero (quotientGrading (f3 k)) ≫
      Spec.map (CommRingCat.ofHom (kToQuotDegZero d3 (f3 k) (hf3 k)))
  change fX ≫ p1ToSpec k = gX
  apply cov.openCover.hom_ext
  intro j
  let j' : Fin 2 := j
  have hxj : (MvPolynomial.X j' : PolyRing k 1) ∈ polyGrading k 1 1 := X_mem_polyGrading k j'
  have hqxj : p1ToQuot k (MvPolynomial.X j') ∈ quotientGrading (f3 k) 1 := (p1ToQuot k).map_mem hxj
  change Proj.awayι (quotientGrading (f3 k)) (p1ToQuot k (MvPolynomial.X j')) hqxj Nat.zero_lt_one ≫
      fX ≫ p1ToSpec k =
    Proj.awayι (quotientGrading (f3 k)) (p1ToQuot k (MvPolynomial.X j')) hqxj Nat.zero_lt_one ≫ gX
  rw [← Category.assoc]
  have hmap : Proj.awayι (quotientGrading (f3 k)) (p1ToQuot k (MvPolynomial.X j')) hqxj Nat.zero_lt_one ≫
      fX =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map (p1ToQuot k) (MvPolynomial.X j'))) ≫
        Proj.awayι (polyGrading k 1) (MvPolynomial.X j') hxj Nat.zero_lt_one :=
    Proj.awayι_comp_map (p1ToQuot k) _ Nat.zero_lt_one (MvPolynomial.X j') hxj
  rw [hmap, p1ToSpec, Category.assoc, Proj.awayι_toSpecZero_assoc]
  change Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map (p1ToQuot k) (MvPolynomial.X j'))) ≫
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.fromZeroRingHom (polyGrading k 1) _)) ≫
      Spec.map (CommRingCat.ofHom (kToP1DegZero k)) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  dsimp only [gX]
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change HomogeneousLocalization.Away.map (p1ToQuot k) (MvPolynomial.X j')
      (HomogeneousLocalization.fromZeroRingHom (polyGrading k 1) _ (kToP1DegZero k c)) =
    HomogeneousLocalization.fromZeroRingHom (quotientGrading (f3 k)) _
      (kToQuotDegZero d3 (f3 k) (hf3 k) c)
  apply HomogeneousLocalization.val_injective
  have hL : (HomogeneousLocalization.Away.map (p1ToQuot k) (MvPolynomial.X j')
      (HomogeneousLocalization.fromZeroRingHom (polyGrading k 1) _ (kToP1DegZero k c))).val =
      Localization.mk ((p1ToQuot k) (MvPolynomial.C c)) 1 := by
    change (HomogeneousLocalization.map (p1ToQuot k)
      (Submonoid.powers_le.mpr (Submonoid.mem_powers ((p1ToQuot k) (MvPolynomial.X j'))))
      (HomogeneousLocalization.mk ⟨0, kToP1DegZero k c, 1, Submonoid.one_mem _⟩)).val = _
    rw [HomogeneousLocalization.map_mk]
    simp [HomogeneousLocalization.val_mk, kToP1DegZero]
    rfl
  have hR : (HomogeneousLocalization.fromZeroRingHom (quotientGrading (f3 k))
      (Submonoid.powers ((p1ToQuot k) (MvPolynomial.X j')))
      (kToQuotDegZero d3 (f3 k) (hf3 k) c)).val =
      Localization.mk (Ideal.Quotient.mk (vanishingIdeal (f3 k)) (MvPolynomial.C c)) 1 := rfl
  rw [hL, hR]
  simp [p1ToQuot, inclPoly]

/-- `k`-algebra ring isomorphism `(k[y₀, y₁]_{y_j})₀ ≃+* k[T]` for `j : Fin 2`. -/
noncomputable def awayP1IsoPoly (k : Type) [Field k] (j : Fin 2) :
    HomogeneousLocalization.Away (polyGrading k 1) (MvPolynomial.X j) ≃+* Polynomial k := by
  let other : Fin 2 := if j = 0 then 1 else 0
  have hne : other ≠ j := by fin_cases j <;> decide
  have hxj : (MvPolynomial.X j : PolyRing k 1) ∈ polyGrading k 1 1 := X_mem_polyGrading k j
  let ev : PolyRing k 1 →+* Polynomial k :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = j then 1 else Polynomial.X)
  have hev_xj : ev (MvPolynomial.X j) = 1 := by simp [ev]
  have hev_other : ev (MvPolynomial.X other) = Polynomial.X := by simp [ev, hne]
  have hunit : ∀ y : Submonoid.powers (MvPolynomial.X j : PolyRing k 1), IsUnit (ev y.1) := by
    rintro ⟨_, ⟨a, rfl⟩⟩
    rw [map_pow, hev_xj, one_pow]
    exact isUnit_one
  let toPolyFull : Localization.Away (MvPolynomial.X j : PolyRing k 1) →+* Polynomial k :=
    IsLocalization.lift (M := Submonoid.powers (MvPolynomial.X j : PolyRing k 1)) hunit
  let valHom : HomogeneousLocalization.Away (polyGrading k 1) (MvPolynomial.X j) →+*
      Localization.Away (MvPolynomial.X j : PolyRing k 1) :=
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := fun x y => HomogeneousLocalization.val_mul x y
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := fun x y => HomogeneousLocalization.val_add x y }
  let toFun : HomogeneousLocalization.Away (polyGrading k 1) (MvPolynomial.X j) →+* Polynomial k :=
    toPolyFull.comp valHom
  let tElem : HomogeneousLocalization.Away (polyGrading k 1) (MvPolynomial.X j) :=
    HomogeneousLocalization.mk
      ⟨1, ⟨MvPolynomial.X other, X_mem_polyGrading k other⟩,
        ⟨MvPolynomial.X j, hxj⟩, ⟨1, pow_one _⟩⟩
  let invFun : Polynomial k →+* HomogeneousLocalization.Away (polyGrading k 1) (MvPolynomial.X j) :=
    Polynomial.eval₂RingHom
      ((HomogeneousLocalization.fromZeroRingHom (polyGrading k 1) _).comp (kToP1DegZero k)) tElem
  have htoPolyFull_mk : ∀ (r : PolyRing k 1) (s : Submonoid.powers (MvPolynomial.X j : PolyRing k 1)),
      toPolyFull (Localization.mk r s) = ev r := by
    intro r s
    rw [Localization.mk_eq_mk'_apply]
    apply (IsLocalization.lift_mk'_spec (S := Localization.Away (MvPolynomial.X j : PolyRing k 1))
      hunit r (ev r) s).mpr
    rcases s with ⟨_, ⟨a, rfl⟩⟩
    rw [map_pow, hev_xj, one_pow, one_mul]
  have hleft : ∀ x, invFun (toFun x) = x := by
    intro x
    obtain ⟨n, r, hr, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (polyGrading k 1) hxj x
    have htf : toFun (HomogeneousLocalization.Away.mk (polyGrading k 1) hxj n r hr) = ev r := by
      change toPolyFull (HomogeneousLocalization.Away.mk (polyGrading k 1) hxj n r hr).val = ev r
      rw [HomogeneousLocalization.Away.val_mk]
      exact htoPolyFull_mk r ⟨MvPolynomial.X j ^ n, ⟨n, rfl⟩⟩
    rw [htf]
    apply HomogeneousLocalization.val_injective
    have hevr : ev r = ∑ m ∈ r.support, Polynomial.monomial (m other) (r.coeff m) := by
      conv_lhs => rw [MvPolynomial.as_sum r]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
      have hC : ev (MvPolynomial.C (r.coeff m)) = Polynomial.C (r.coeff m) := by simp [ev]
      rw [hC, ← Polynomial.C_mul_X_pow_eq_monomial]
      congr 1
      rw [Finset.prod_subset (Finset.subset_univ m.support)]
      · fin_cases j
        · simp [other, Fin.prod_univ_two, ev]
        · simp [other, Fin.prod_univ_two, ev]
      · intro i _ hin
        have : m i = 0 := Finsupp.notMem_support_iff.mp hin
        simp [this]
    rw [hevr, map_sum, HomogeneousLocalization.Away.val_mk]
    change valHom (∑ m ∈ r.support, invFun (Polynomial.monomial (m other) (r.coeff m))) =
      Localization.mk r (⟨MvPolynomial.X j ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X j : PolyRing k 1))
    rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum r]
    rw [Localization.mk_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hdeg : m j + m other = n := by
      have hr' : r.IsHomogeneous n := by simpa using hr
      have := hr' (MvPolynomial.mem_support_iff.mp hm)
      have hsum : m.sum (fun _ e => e) = n := by
        simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
      rw [← hsum, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      fin_cases j <;> simp [other, add_comm]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    have hcval : valHom (invFun (Polynomial.C (r.coeff m))) =
        Localization.mk (MvPolynomial.C (r.coeff m))
          (1 : Submonoid.powers (MvPolynomial.X j : PolyRing k 1)) := by
      simp only [invFun, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
      rfl
    have hxval : valHom (invFun Polynomial.X) =
        Localization.mk (MvPolynomial.X other)
          (⟨MvPolynomial.X j, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X j : PolyRing k 1)) := by
      simp only [invFun, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rfl
    rw [hcval, hxval, Localization.mk_pow, Localization.mk_mul, one_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    rw [MvPolynomial.monomial_eq, Finsupp.prod, Finset.prod_subset (Finset.subset_univ m.support)]
    · rw [← hdeg, pow_add]
      fin_cases j
      · simp [other, Fin.prod_univ_two]; ring
      · simp [other, Fin.prod_univ_two]; ring
    · intro i _ hin
      have : m i = 0 := Finsupp.notMem_support_iff.mp hin
      simp [this]
  have hright : ∀ P, toFun (invFun P) = P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      have h1 : toFun (invFun (Polynomial.C c)) = Polynomial.C c := by
        have hv : valHom (invFun (Polynomial.C c)) =
            Localization.mk (MvPolynomial.C c)
              (1 : Submonoid.powers (MvPolynomial.X j : PolyRing k 1)) := by
          simp only [invFun, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
          rfl
        change toPolyFull (valHom (invFun (Polynomial.C c))) = Polynomial.C c
        rw [hv, htoPolyFull_mk]
        simp [ev]
      have h2 : toFun (invFun Polynomial.X) = Polynomial.X := by
        have hv : valHom (invFun Polynomial.X) =
            Localization.mk (MvPolynomial.X other)
              (⟨MvPolynomial.X j, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X j : PolyRing k 1)) := by
          simp only [invFun, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          rfl
        change toPolyFull (valHom (invFun Polynomial.X)) = Polynomial.X
        rw [hv, htoPolyFull_mk, hev_other]
      rw [h1, h2]
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_mul' := map_mul toFun
      map_add' := map_add toFun }

lemma smooth_p1ToSpec (k : Type) [Field k] :
    AlgebraicGeometry.Smooth (p1ToSpec k) := by
  have hspan : (HomogeneousIdeal.irrelevant (polyGrading k 1)).toIdeal ≤
      Ideal.span (Set.range (fun j : Fin 2 => (MvPolynomial.X j : PolyRing k 1))) := by
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro r hr p hp
    rw [MvPolynomial.as_sum p]
    apply Ideal.sum_mem
    intro m hm
    have hdeg : m.sum (fun _ e => e) = r := by
      have := hp (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
    have hne : m ≠ 0 := by
      intro h0; subst h0; simp at hdeg; exact Nat.ne_of_gt hr hdeg.symm
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, 0 < m j := by
      by_contra hnone; push Not at hnone
      apply hne; ext j; exact Nat.eq_zero_of_le_zero (hnone j)
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    have hjmem : j ∈ m.support := Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hj)
    rw [← Finset.mul_prod_erase _ _ hjmem]
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj)
    rw [he, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)))
  let cov := Proj.affineOpenCoverOfIrrelevantLESpan (polyGrading k 1)
    (fun j : Fin 2 => (MvPolynomial.X j : PolyRing k 1))
    (fun j => X_mem_polyGrading k j) (fun _ => Nat.zero_lt_one) hspan
  have : ∀ i : cov.openCover.I₀, IsAffine (cov.openCover.X i) := fun _ =>
    inferInstanceAs (IsAffine (Spec _))
  rw [HasRingHomProperty.iff_of_source_openCover (P := @AlgebraicGeometry.Smooth.{0}) cov.openCover]
  intro j
  rw [← HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.Smooth.{0})]
  let j' : Fin 2 := j
  have hxj : (MvPolynomial.X j' : PolyRing k 1) ∈ polyGrading k 1 1 := X_mem_polyGrading k j'
  change AlgebraicGeometry.Smooth
    (Proj.awayι (polyGrading k 1) (MvPolynomial.X j') hxj Nat.zero_lt_one ≫ p1ToSpec k)
  rw [p1ToSpec, Proj.awayι_toSpecZero_assoc]
  change AlgebraicGeometry.Smooth
    (Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.fromZeroRingHom (polyGrading k 1) _)) ≫
      Spec.map (CommRingCat.ofHom (kToP1DegZero k)))
  rw [← Spec.map_comp,
    HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth.{0})]
  have hpoly : (Polynomial.C : k →+* Polynomial k).Smooth := by
    rw [RingHom.smooth_def]
    refine ⟨?_, ?_⟩
    · change RingHom.FormallySmooth (algebraMap k (Polynomial k))
      rw [RingHom.formallySmooth_algebraMap]
      infer_instance
    · change RingHom.FinitePresentation (algebraMap k (Polynomial k))
      rw [RingHom.finitePresentation_algebraMap]
      infer_instance
  have hinv : ((awayP1IsoPoly k j').symm.toRingHom.comp Polynomial.C).Smooth :=
    RingHom.Smooth.comp hpoly (RingHom.Smooth.of_bijective (awayP1IsoPoly k j').symm.bijective)
  have heq : (CommRingCat.ofHom (kToP1DegZero k) ≫
      CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (polyGrading k 1)
        (Submonoid.powers (MvPolynomial.X j' : PolyRing k 1)))).hom =
      (awayP1IsoPoly k j').symm.toRingHom.comp Polynomial.C := by
    apply RingHom.ext
    intro c
    symm
    change Polynomial.eval₂RingHom
      ((HomogeneousLocalization.fromZeroRingHom (polyGrading k 1)
        (Submonoid.powers (MvPolynomial.X j' : PolyRing k 1))).comp (kToP1DegZero k)) _
      (Polynomial.C c) = _
    simp [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rw [heq]
  exact hinv

lemma smooth_vanishing (k : Type) [Field k] :
    AlgebraicGeometry.Smooth (vanishingToSpec k 3 3 d3 (f3 k) (hf3 k)) := by
  rw [← XIsoP1_comm_toSpec k]
  have : AlgebraicGeometry.Smooth (p1ToSpec k) := smooth_p1ToSpec k
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

/-- The generic point `⊥` of `ℙ¹_k`. -/
noncomputable def genericPointP1 (k : Type) [Field k] : ProjectiveSpectrum (polyGrading k 1) where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.isPrime_bot
  not_irrelevant_le h := by
    have hX : (MvPolynomial.X 0 : PolyRing k 1) ∈ HomogeneousIdeal.irrelevant (polyGrading k 1) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply]
      rw [DirectSum.decompose_of_mem (polyGrading k 1) (X_mem_polyGrading k (0 : Fin 2))]
      rw [DirectSum.of_eq_of_ne 1 0 _ (by decide)]
      rfl
    have h0 : (MvPolynomial.X 0 : PolyRing k 1) = 0 := h hX
    exact MvPolynomial.X_ne_zero 0 h0

lemma isIntegral_p1 (k : Type) [Field k] :
    AlgebraicGeometry.IsIntegral (projSpace k 1) := by
  have hirr : IrreducibleSpace (projSpace k 1) :=
    { toPreirreducibleSpace := ⟨fun U V hU hV hUne hVne => by
        have hmem : ∀ (W : Set (ProjectiveSpectrum (polyGrading k 1))),
            IsOpen W → W.Nonempty → genericPointP1 k ∈ W := by
          intro W hW ⟨x, hxW⟩
          rw [ProjectiveSpectrum.isOpen_iff] at hW
          rcases hW with ⟨s, hs⟩
          by_contra hnot
          have hmem' : genericPointP1 k ∈ Wᶜ := hnot
          rw [hs] at hmem'
          have hxnot : x ∉ ProjectiveSpectrum.zeroLocus (polyGrading k 1) s := by
            rw [← hs]; exact fun hc => hc hxW
          rw [ProjectiveSpectrum.mem_zeroLocus] at hmem' hxnot
          rcases Set.not_subset.mp hxnot with ⟨g, hgs, hgx⟩
          have hg0 : g = 0 := hmem' hgs
          exact hgx (hg0 ▸ Ideal.zero_mem _)
        exact ⟨genericPointP1 k, Set.mem_univ _,
          hmem U hU (hUne.mono Set.inter_subset_right),
          hmem V hV (hVne.mono Set.inter_subset_right)⟩⟩
      toNonempty := ⟨genericPointP1 k⟩ }
  have hred : AlgebraicGeometry.IsReduced (projSpace k 1) := by
    refine ⟨fun U => ⟨fun f ⟨n, hn⟩ => ?_⟩⟩
    apply Subtype.ext
    funext x
    apply HomogeneousLocalization.val_injective
    let xp : ProjectiveSpectrum (polyGrading k 1) := x.1
    let _ : xp.asHomogeneousIdeal.toIdeal.IsPrime := xp.isPrime
    have hpow : (f.val x).val ^ n = 0 := by
      have h1 : ((f ^ n).val x).val = 0 := by
        rw [hn]
        exact HomogeneousLocalization.val_zero
      have h2 : ∀ m : ℕ, ((f ^ m).val x).val = (f.val x).val ^ m := by
        intro m
        induction m with
        | zero =>
          rw [pow_zero, pow_zero]
          exact HomogeneousLocalization.val_one
        | succ m ih =>
          rw [pow_succ, pow_succ]
          change ((f ^ m).val x * f.val x).val = _
          rw [HomogeneousLocalization.val_mul, ih]
      rw [← h2 n]; exact h1
    exact (eq_zero_of_pow_eq_zero hpow).trans HomogeneousLocalization.val_zero.symm
  exact isIntegral_of_irreducibleSpace_of_isReduced (projSpace k 1)

lemma isIntegral_vanishing (k : Type) [Field k] :
    AlgebraicGeometry.IsIntegral (vanishingScheme k 3 3 d3 (f3 k) (hf3 k)) := by
  have : AlgebraicGeometry.IsIntegral (projSpace k 1) := isIntegral_p1 k
  exact IsIntegral.of_isIso (XIsoP1 k).inv

/-- On `ℙ¹_k`, the constant section `α c ∈ Γ(ℙ¹_k, ⊤)` evaluates at every point `x` to `C c / 1`. -/
lemma p1ToSpec_appTop_val (k : Type) [Field k] (c : k)
    (x : (⊤ : (projSpace k 1).Opens)) :
    ((((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (p1ToSpec k).appTop) c).val x).val =
      Localization.mk (MvPolynomial.C c) 1 := by
  let _ : (x.1 : ProjectiveSpectrum (polyGrading k 1)).asHomogeneousIdeal.toIdeal.IsPrime :=
    (x.1 : ProjectiveSpectrum (polyGrading k 1)).isPrime
  have hmap : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (p1ToSpec k).appTop =
      CommRingCat.ofHom (kToP1DegZero k) ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (polyGrading k 1)
          (Submonoid.powers (1 : PolyRing k 1))) ≫
        Proj.awayToSection (polyGrading k 1) 1 ≫
        (Proj.basicOpen (polyGrading k 1) 1).topIso.inv ≫
        ((Proj (polyGrading k 1)).isoOfEq (Proj.basicOpen_one (polyGrading k 1))).inv.appTop ≫
        (Proj (polyGrading k 1)).topIso.inv.appTop := by
    rw [p1ToSpec, Proj.toSpecZero]
    simp only [Scheme.Hom.comp_appTop, Category.assoc]
    have hnat1 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec.map (CommRingCat.ofHom (kToP1DegZero k))).appTop =
        CommRingCat.ofHom (kToP1DegZero k) ≫ (Scheme.ΓSpecIso _).inv :=
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (kToP1DegZero k))).symm
    have hnat2 : (Scheme.ΓSpecIso (CommRingCat.of (polyGrading k 1 0))).inv ≫
        (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (polyGrading k 1)
          (Submonoid.powers (1 : PolyRing k 1))))).appTop =
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (polyGrading k 1)
          (Submonoid.powers (1 : PolyRing k 1))) ≫ (Scheme.ΓSpecIso _).inv :=
      (Scheme.ΓSpecIso_inv_naturality _).symm
    have hbt : (Proj.basicOpenToSpec (polyGrading k 1) 1).appTop =
        (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (polyGrading k 1) 1 ≫
          (Proj.basicOpen (polyGrading k 1) 1).topIso.inv :=
      Proj.basicOpenToSpec_app_top (polyGrading k 1) 1
    calc (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          (Scheme.Spec.map (CommRingCat.ofHom (kToP1DegZero k)).op).appTop ≫
          (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (polyGrading k 1)
            (Submonoid.powers (1 : PolyRing k 1))))).appTop ≫
          (Proj.basicOpenToSpec (polyGrading k 1) 1).appTop ≫
          ((Proj (polyGrading k 1)).isoOfEq (Proj.basicOpen_one (polyGrading k 1))).inv.appTop ≫
          (Proj (polyGrading k 1)).topIso.inv.appTop
        = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
            (Spec.map (CommRingCat.ofHom (kToP1DegZero k))).appTop) ≫
            (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (polyGrading k 1)
              (Submonoid.powers (1 : PolyRing k 1))))).appTop ≫
            (Proj.basicOpenToSpec (polyGrading k 1) 1).appTop ≫
            ((Proj (polyGrading k 1)).isoOfEq (Proj.basicOpen_one (polyGrading k 1))).inv.appTop ≫
            (Proj (polyGrading k 1)).topIso.inv.appTop := by simp only [Category.assoc]; rfl
      _ = CommRingCat.ofHom (kToP1DegZero k) ≫
            ((Scheme.ΓSpecIso _).inv ≫
              (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (polyGrading k 1)
                (Submonoid.powers (1 : PolyRing k 1))))).appTop) ≫
            (Proj.basicOpenToSpec (polyGrading k 1) 1).appTop ≫
            ((Proj (polyGrading k 1)).isoOfEq (Proj.basicOpen_one (polyGrading k 1))).inv.appTop ≫
            (Proj (polyGrading k 1)).topIso.inv.appTop := by rw [hnat1]; simp only [Category.assoc]
      _ = CommRingCat.ofHom (kToP1DegZero k) ≫
            CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (polyGrading k 1)
              (Submonoid.powers (1 : PolyRing k 1))) ≫
            ((Scheme.ΓSpecIso _).inv ≫ (Proj.basicOpenToSpec (polyGrading k 1) 1).appTop) ≫
            ((Proj (polyGrading k 1)).isoOfEq (Proj.basicOpen_one (polyGrading k 1))).inv.appTop ≫
            (Proj (polyGrading k 1)).topIso.inv.appTop := by rw [hnat2]; simp only [Category.assoc]
      _ = _ := by rw [hbt]; simp only [Iso.inv_hom_id_assoc, Category.assoc]
  have hx1 : x.1 ∈ Proj.basicOpen (polyGrading k 1) 1 := by
    change (1 : PolyRing k 1) ∉ x.1.asHomogeneousIdeal.toIdeal
    exact x.1.isPrime.one_notMem
  let U1 : (Proj (polyGrading k 1)).Opens := Proj.basicOpen (polyGrading k 1) 1
  have hcomp_id : U1.ι ≫ (Proj (polyGrading k 1)).topIso.inv ≫
      ((Proj (polyGrading k 1)).isoOfEq (Proj.basicOpen_one (polyGrading k 1))).inv = 𝟙 _ := by
    apply (cancel_mono U1.ι).mp
    rw [Category.id_comp, Category.assoc, Category.assoc]
    have h1 : ((Proj (polyGrading k 1)).isoOfEq (Proj.basicOpen_one (polyGrading k 1))).inv ≫ U1.ι =
        (⊤ : (Proj (polyGrading k 1)).Opens).ι := by
      rw [Iso.inv_comp_eq]
      exact ((Proj (polyGrading k 1)).isoOfEq_hom_ι (Proj.basicOpen_one (polyGrading k 1))).symm
    rw [h1]
    change U1.ι ≫ (Proj (polyGrading k 1)).topIso.inv ≫ (Proj (polyGrading k 1)).topIso.hom = U1.ι
    rw [Iso.inv_hom_id, Category.comp_id]
  have hres_id : (U1.topIso.inv ≫
      ((Proj (polyGrading k 1)).isoOfEq (Proj.basicOpen_one (polyGrading k 1))).inv.appTop ≫
      (Proj (polyGrading k 1)).topIso.inv.appTop) ≫
      (Proj (polyGrading k 1)).presheaf.map (homOfLE le_top : U1 ⟶ ⊤).op = 𝟙 _ := by
    have happ := congr_arg Scheme.Hom.appTop hcomp_id
    simp only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, Category.assoc] at happ
    have h2 := congr_arg (fun φ => U1.topIso.inv ≫ φ ≫ U1.topIso.hom) happ
    simp only [Category.id_comp, Iso.inv_hom_id, Category.assoc] at h2
    have hmid : (Proj (polyGrading k 1)).presheaf.map (homOfLE le_top : U1 ⟶ ⊤).op =
        U1.ι.appTop ≫ U1.topIso.hom := by
      rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
      apply CommRingCat.hom_ext
      ext s
      rfl
    rw [hmid]
    simpa only [Category.assoc] using h2
  have hmap_res : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (p1ToSpec k).appTop) ≫
      (Proj (polyGrading k 1)).presheaf.map (homOfLE le_top : U1 ⟶ ⊤).op =
      CommRingCat.ofHom (kToP1DegZero k) ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (polyGrading k 1)
          (Submonoid.powers (1 : PolyRing k 1))) ≫
        Proj.awayToSection (polyGrading k 1) 1 := by
    rw [hmap]
    simp only [Category.assoc]
    have hres_id' : U1.topIso.inv ≫
        ((Proj (polyGrading k 1)).isoOfEq (Proj.basicOpen_one (polyGrading k 1))).inv.appTop ≫
        (Proj (polyGrading k 1)).topIso.inv.appTop ≫
        (Proj (polyGrading k 1)).presheaf.map (homOfLE le_top : U1 ⟶ ⊤).op = 𝟙 _ := by
      simpa only [Category.assoc] using hres_id
    rw [hres_id', Category.comp_id]
  have hev := congr_arg (fun φ => ((φ c).val ⟨x.1, hx1⟩).val) hmap_res
  exact hev

/-- Global sections of `ℙ¹_k` are 1-dimensional: `k ≃ₗ[k] Γ(ℙ¹_k, ⊤)`. -/
noncomputable def globalSectionsP1Equiv (k : Type) [Field k] :
    let α : k →+* Γ(projSpace k 1, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (p1ToSpec k).appTop).hom
    letI : Module k Γ(projSpace k 1, ⊤) := RingHom.toModule α
    k ≃ₗ[k] Γ(projSpace k 1, ⊤) := by
  let α : k →+* Γ(projSpace k 1, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (p1ToSpec k).appTop).hom
  letI : Module k Γ(projSpace k 1, ⊤) := RingHom.toModule α
  haveI : AlgebraicGeometry.IsIntegral (projSpace k 1) := isIntegral_p1 k
  haveI : Nonempty (⊤ : (projSpace k 1).Opens) := ⟨⟨genericPointP1 k, trivial⟩⟩
  haveI : Nontrivial Γ(projSpace k 1, ⊤) := Scheme.component_nontrivial (projSpace k 1) ⊤
  have hbij : Function.Bijective α := by
    refine ⟨RingHom.injective α, ?_⟩
    intro s
    have hx0 : (MvPolynomial.X 0 : PolyRing k 1) ∈ polyGrading k 1 1 := X_mem_polyGrading k 0
    have hx1 : (MvPolynomial.X 1 : PolyRing k 1) ∈ polyGrading k 1 1 := X_mem_polyGrading k 1
    let s0 := (Proj.basicOpenIsoAway (polyGrading k 1) (MvPolynomial.X 0) hx0 Nat.zero_lt_one).inv
      ((projSpace k 1).presheaf.map (homOfLE le_top).op s)
    let s1 := (Proj.basicOpenIsoAway (polyGrading k 1) (MvPolynomial.X 1) hx1 Nat.zero_lt_one).inv
      ((projSpace k 1).presheaf.map (homOfLE le_top).op s)
    obtain ⟨a, r0, hr0, hs0⟩ := HomogeneousLocalization.Away.mk_surjective (polyGrading k 1) hx0 s0
    obtain ⟨b, r1, hr1, hs1⟩ := HomogeneousLocalization.Away.mk_surjective (polyGrading k 1) hx1 s1
    have hη0 : genericPointP1 k ∈ Proj.basicOpen (polyGrading k 1) (MvPolynomial.X 0) :=
      MvPolynomial.X_ne_zero 0
    have hη1 : genericPointP1 k ∈ Proj.basicOpen (polyGrading k 1) (MvPolynomial.X 1) :=
      MvPolynomial.X_ne_zero 1
    have h0_eq : ∀ y : Proj.basicOpen (polyGrading k 1) (MvPolynomial.X 0),
        (s.val ⟨y.1, trivial⟩).val =
          Localization.mk r0 (⟨MvPolynomial.X 0 ^ a,
            fun hm => y.2 (y.1.isPrime.mem_of_pow_mem a hm)⟩ :
            @Ideal.primeCompl _ _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) := by
      intro y
      have := y.1.isPrime
      have h := congr_arg (fun t => ((t : Γ(projSpace k 1, Proj.basicOpen (polyGrading k 1)
          (MvPolynomial.X 0))).val y).val)
        (Iso.inv_hom_id_apply (Proj.basicOpenIsoAway (polyGrading k 1) (MvPolynomial.X 0) hx0 Nat.zero_lt_one)
          ((projSpace k 1).presheaf.map (homOfLE le_top).op s))
      change ((Proj.awayToSection (polyGrading k 1) (MvPolynomial.X 0) s0).val y).val =
        (s.val ⟨y.1, trivial⟩).val at h
      rw [← h, ← hs0]
      rfl
    have h1_eq : ∀ y : Proj.basicOpen (polyGrading k 1) (MvPolynomial.X 1),
        (s.val ⟨y.1, trivial⟩).val =
          Localization.mk r1 (⟨MvPolynomial.X 1 ^ b,
            fun hm => y.2 (y.1.isPrime.mem_of_pow_mem b hm)⟩ :
            @Ideal.primeCompl _ _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) := by
      intro y
      have := y.1.isPrime
      have h := congr_arg (fun t => ((t : Γ(projSpace k 1, Proj.basicOpen (polyGrading k 1)
          (MvPolynomial.X 1))).val y).val)
        (Iso.inv_hom_id_apply (Proj.basicOpenIsoAway (polyGrading k 1) (MvPolynomial.X 1) hx1 Nat.zero_lt_one)
          ((projSpace k 1).presheaf.map (homOfLE le_top).op s))
      change ((Proj.awayToSection (polyGrading k 1) (MvPolynomial.X 1) s1).val y).val =
        (s.val ⟨y.1, trivial⟩).val at h
      rw [← h, ← hs1]
      rfl
    have hfrac : Localization.mk r0 (⟨MvPolynomial.X 0 ^ a,
        fun hm => hη0 ((genericPointP1 k).isPrime.mem_of_pow_mem a hm)⟩ :
        @Ideal.primeCompl _ _ (genericPointP1 k).asHomogeneousIdeal.toIdeal (genericPointP1 k).isPrime) =
        Localization.mk r1 (⟨MvPolynomial.X 1 ^ b,
        fun hm => hη1 ((genericPointP1 k).isPrime.mem_of_pow_mem b hm)⟩ :
        @Ideal.primeCompl _ _ (genericPointP1 k).asHomogeneousIdeal.toIdeal (genericPointP1 k).isPrime) :=
      (h0_eq ⟨genericPointP1 k, hη0⟩).symm.trans (h1_eq ⟨genericPointP1 k, hη1⟩)
    have hpoly : r0 * MvPolynomial.X 1 ^ b = r1 * MvPolynomial.X 0 ^ a := by
      let _ : (genericPointP1 k).asHomogeneousIdeal.toIdeal.IsPrime := (genericPointP1 k).isPrime
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hfrac
      rcases hfrac with ⟨⟨t, ht⟩, heq⟩
      have ht0 : t ≠ 0 := ht
      exact mul_left_cancel₀ ht0 (by simpa [mul_assoc, mul_left_comm, mul_comm] using heq)
    let c : k := r0.coeff (Finsupp.single 0 a)
    have hr0_eq : r0 = MvPolynomial.C c * MvPolynomial.X 0 ^ a := by
      ext m
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with hm
      · subst hm; simp [c]
      · rw [mul_zero]
        by_contra hne
        have hmem : m ∈ r0.support := MvPolynomial.mem_support_iff.mpr hne
        have hr0' : r0.IsHomogeneous a := by simpa using hr0
        have hdeg : m 0 + m 1 = a := by
          have := hr0' (MvPolynomial.mem_support_iff.mp hmem)
          have hs : m.sum (fun _ e => e) = a := by
            simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
          rw [← hs, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        have hcoeff_lhs : (r0 * MvPolynomial.X 1 ^ b).coeff (m + Finsupp.single 1 b) = r0.coeff m := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial, mul_one]
        have hcoeff_rhs : (r1 * MvPolynomial.X 0 ^ a).coeff (m + Finsupp.single 1 b) = 0 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
          apply Finset.sum_eq_zero
          rintro ⟨u, v⟩ huv
          rw [Finset.mem_antidiagonal] at huv
          by_cases hv : v = Finsupp.single 0 a
          · subst hv
            have hge : a ≤ (m + (Finsupp.single 1 b : Fin 2 →₀ ℕ)) 0 := by
              rw [← huv]; simp
            have hm0 : a ≤ m 0 := by simpa using hge
            have hm0eq : m 0 = a := by omega
            have hm1eq : m 1 = 0 := by omega
            exfalso; apply hm
            ext i; fin_cases i <;> simp [hm0eq, hm1eq]
          · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hv), mul_zero]
        rw [hpoly, hcoeff_rhs] at hcoeff_lhs
        exact hne hcoeff_lhs.symm
    have hr1_eq : r1 = MvPolynomial.C c * MvPolynomial.X 1 ^ b := by
      apply mul_right_cancel₀ (pow_ne_zero a (MvPolynomial.X_ne_zero (0 : Fin 2) : (MvPolynomial.X 0 : PolyRing k 1) ≠ 0))
      rw [← hpoly, hr0_eq]
      ring
    refine ⟨c, ?_⟩
    apply Subtype.ext
    funext ⟨x, hx⟩
    apply HomogeneousLocalization.val_injective
    have hαc : ((α c).val ⟨x, hx⟩).val = Localization.mk (MvPolynomial.C c) 1 :=
      p1ToSpec_appTop_val k c ⟨x, hx⟩
    rw [hαc]
    have hx01 : MvPolynomial.X 0 ∉ x.asHomogeneousIdeal ∨ MvPolynomial.X 1 ∉ x.asHomogeneousIdeal := by
      by_contra hboth
      push Not at hboth
      apply x.not_irrelevant_le
      intro g hg
      rw [HomogeneousIdeal.mem_irrelevant_iff] at hg
      classical
      have hdecomp := DirectSum.sum_support_decompose (polyGrading k 1) g
      rw [← hdecomp]
      apply Ideal.sum_mem
      intro r _
      by_cases hr : r = 0
      · subst hr
        have h0 : (DirectSum.decompose (polyGrading k 1) g 0 : PolyRing k 1) = 0 := by
          simpa [GradedRing.proj_apply] using hg
        rw [h0]; exact Ideal.zero_mem _
      · have hhom := (DirectSum.decompose (polyGrading k 1) g r).2
        rw [MvPolynomial.as_sum (DirectSum.decompose (polyGrading k 1) g r : PolyRing k 1)]
        apply Ideal.sum_mem
        intro m hm
        have hdeg : m.sum (fun _ e => e) = r := by
          have := hhom (MvPolynomial.mem_support_iff.mp hm)
          simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
        have hne : m ≠ 0 := by intro h0; subst h0; simp at hdeg; exact hr hdeg.symm
        obtain ⟨j, hj⟩ : ∃ j : Fin 2, 0 < m j := by
          by_contra hnone; push Not at hnone
          apply hne; ext j; exact Nat.eq_zero_of_le_zero (hnone j)
        rw [MvPolynomial.monomial_eq, Finsupp.prod]
        have hjmem : j ∈ m.support := Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hj)
        rw [← Finset.mul_prod_erase _ _ hjmem]
        obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj)
        rw [he, pow_succ]
        have hxj : MvPolynomial.X j ∈ x.asHomogeneousIdeal.toIdeal := by
          fin_cases j; exact hboth.1; exact hboth.2
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hxj))
    rcases hx01 with hx0' | hx1'
    · rw [h0_eq ⟨x, hx0'⟩, hr0_eq, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm]⟩
    · rw [h1_eq ⟨x, hx1'⟩, hr1_eq, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm]⟩
  exact LinearEquiv.ofBijective
    { toFun := α
      map_add' := map_add α
      map_smul' := fun c x => by change α (c * x) = α c * α x; exact map_mul α c x }
    hbij

/-- For any sheaf `F : SheafMod k Y`, degree-0 sheaf cohomology is `k`-linearly isomorphic to
global sections `F(⊤)`. -/
noncomputable def sheafCohomologyZeroEquiv (k : Type) [Field k] (Y : TopCat.{0})
    (F : SheafMod k Y) :
    sheafCohomology k Y F 0 ≃ₗ[k] F.obj.obj (op ⊤) := by
  letI := HasDerivedCategory.standard (SheafMod k Y)
  -- Step 1: `Hom_D(single 0 (constOne), (Q (single 0 F))⟦0⟧) ≃ₗ[k] Hom_D(single 0 (constOne), single 0 F)`
  let eShift : (DerivedCategory.Q.obj
      ((HomologicalComplex.single (SheafMod k Y) (ComplexShape.up ℤ) 0).obj F))⟦(0 : ℤ)⟧ ≅
      (DerivedCategory.singleFunctor (SheafMod k Y) 0).obj F :=
    (shiftFunctorZero (DerivedCategory (SheafMod k Y)) ℤ).app _ ≪≫
      ((SingleFunctors.evaluation _ _ 0).mapIso
        (DerivedCategory.singleFunctorsPostcompQIso (SheafMod k Y))).symm.app F
  let e1 : sheafCohomology k Y F 0 ≃ₗ[k]
      ((DerivedCategory.singleFunctor (SheafMod k Y) 0).obj (constSheafOne k Y) ⟶
        (DerivedCategory.singleFunctor (SheafMod k Y) 0).obj F) :=
    { toFun := fun φ => φ ≫ eShift.hom
      invFun := fun ψ => ψ ≫ eShift.inv
      left_inv := fun φ => by
        let φ' : (DerivedCategory.singleFunctor (SheafMod k Y) 0).obj (constSheafOne k Y) ⟶
            (DerivedCategory.Q.obj
              ((HomologicalComplex.single (SheafMod k Y) (ComplexShape.up ℤ) 0).obj F))⟦(0 : ℤ)⟧ := φ
        change (φ' ≫ eShift.hom) ≫ eShift.inv = φ'
        rw [Category.assoc, eShift.hom_inv_id, Category.comp_id]
      right_inv := fun ψ => by
        change (ψ ≫ eShift.inv) ≫ eShift.hom = ψ
        rw [Category.assoc, eShift.inv_hom_id, Category.comp_id]
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun _ _ => Linear.smul_comp _ _ _ _ _ _ }
  -- Step 2: `singleFunctor 0` is fully faithful and `k`-linear
  let ff := Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.singleFunctor (SheafMod k Y) 0)
  let e2 : ((DerivedCategory.singleFunctor (SheafMod k Y) 0).obj (constSheafOne k Y) ⟶
        (DerivedCategory.singleFunctor (SheafMod k Y) 0).obj F) ≃ₗ[k]
      (constSheafOne k Y ⟶ F) :=
    { toFun := ff.preimage
      invFun := (DerivedCategory.singleFunctor (SheafMod k Y) 0).map
      left_inv := ff.map_preimage
      right_inv := ff.preimage_map
      map_add' := fun φ ψ => ff.map_injective (by simp)
      map_smul' := fun c φ => ff.map_injective (by simp) }
  -- Step 3: `constantSheafAdj` gives `(constSheafOne k Y ⟶ F) ≃ₗ[k] (ModuleCat.of k k ⟶ F(⊤))`
  let adj := constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} k) Limits.isTerminalTop
  let F' : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} k) := F
  let e3 : (constSheafOne k Y ⟶ F) ≃ₗ[k] (ModuleCat.of k k ⟶ F.obj.obj (op ⊤)) :=
    { toFun := fun φ => adj.homEquiv (ModuleCat.of k k) F' φ
      invFun := fun ψ => (adj.homEquiv (ModuleCat.of k k) F').symm ψ
      left_inv := (adj.homEquiv (ModuleCat.of k k) F').left_inv
      right_inv := (adj.homEquiv (ModuleCat.of k k) F').right_inv
      map_add' := fun φ ψ => by
        change adj.unit.app (ModuleCat.of k k) ≫ (φ.hom.app (op ⊤) + ψ.hom.app (op ⊤)) =
          adj.unit.app (ModuleCat.of k k) ≫ φ.hom.app (op ⊤) +
          adj.unit.app (ModuleCat.of k k) ≫ ψ.hom.app (op ⊤)
        exact Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun c φ => by
        change adj.unit.app (ModuleCat.of k k) ≫ (c • φ.hom.app (op ⊤)) =
          c • (adj.unit.app (ModuleCat.of k k) ≫ φ.hom.app (op ⊤))
        exact Linear.comp_smul (R := k) (C := ModuleCat.{0} k) _ _ _ _ _ _ }
  -- Step 4: `(ModuleCat.of k k ⟶ M) ≃ₗ[k] M` via evaluation at `1`
  let e4 : (ModuleCat.of k k ⟶ F.obj.obj (op ⊤)) ≃ₗ[k] F.obj.obj (op ⊤) :=
    { toFun := fun φ => φ (1 : k)
      invFun := fun v => ModuleCat.ofHom
        { toFun := fun c => c • v
          map_add' := fun _ _ => add_smul _ _ _
          map_smul' := fun _ _ => mul_smul _ _ _ }
      left_inv := fun φ => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
        change c • φ (1 : k) = φ c
        rw [← map_smul, smul_eq_mul, mul_one]
      right_inv := fun v => one_smul k v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e1.trans (e2.trans (e3.trans e4))

/-- `H⁰(X, 𝒪_X) ≃ₗ[k] k` for `X = V₊(x₀, x₁, x₀² + x₁²)`. -/
noncomputable def sheafCohomologyZeroXEquiv (k : Type) [Field k] :
    sheafCohomology k (vanishingScheme k 3 3 d3 (f3 k) (hf3 k)).carrier
      (structureSheafMod (vanishingToSpec k 3 3 d3 (f3 k) (hf3 k))) 0 ≃ₗ[k] k := by
  let e0 := sheafCohomologyZeroEquiv k (vanishingScheme k 3 3 d3 (f3 k) (hf3 k)).carrier
    (structureSheafMod (vanishingToSpec k 3 3 d3 (f3 k) (hf3 k)))
  -- Transport `Γ(X, ⊤) ≃ₗ[k] Γ(ℙ¹_k, ⊤)` via `XIsoP1`
  let αX : k →+* Γ(vanishingScheme k 3 3 d3 (f3 k) (hf3 k), ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (vanishingToSpec k 3 3 d3 (f3 k) (hf3 k)).appTop ≫
      (vanishingScheme k 3 3 d3 (f3 k) (hf3 k)).presheaf.map (homOfLE le_top).op).hom
  let αP1 : k →+* Γ(projSpace k 1, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (p1ToSpec k).appTop).hom
  letI : Module k Γ(vanishingScheme k 3 3 d3 (f3 k) (hf3 k), ⊤) := RingHom.toModule αX
  letI : Module k Γ(projSpace k 1, ⊤) := RingHom.toModule αP1
  have hcomm : (XIsoP1 k).inv.appTop ≫ (XIsoP1 k).hom.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
  have hcomm' : (XIsoP1 k).hom.appTop ≫ (XIsoP1 k).inv.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  have hsmul : ∀ c : k, (XIsoP1 k).inv.appTop (αX c) = αP1 c := by
    intro c
    have h := congr_arg (fun φ => (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ φ.appTop)
      (XIsoP1_comm_toSpec k)
    have h' : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (p1ToSpec k).appTop ≫
        (XIsoP1 k).hom.appTop =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          (vanishingToSpec k 3 3 d3 (f3 k) (hf3 k)).appTop := by
      simpa [Scheme.Hom.comp_appTop, Category.assoc] using h
    have h'' := congr_arg (fun ψ => ψ ≫ (XIsoP1 k).inv.appTop) h'
    simp only [Category.assoc, hcomm', Category.comp_id] at h''
    have hα : αX c = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (vanishingToSpec k 3 3 d3 (f3 k) (hf3 k)).appTop) c := by
      change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (vanishingToSpec k 3 3 d3 (f3 k) (hf3 k)).appTop ≫
        (vanishingScheme k 3 3 d3 (f3 k) (hf3 k)).presheaf.map (𝟙 (op ⊤))) c = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [hα]
    exact (congr_fun (congr_arg DFunLike.coe (congr_arg CommRingCat.Hom.hom h'')) c).symm
  let eΓ : (structureSheafMod (vanishingToSpec k 3 3 d3 (f3 k) (hf3 k))).obj.obj (op ⊤) ≃ₗ[k]
      Γ(projSpace k 1, ⊤) :=
    { toFun := (XIsoP1 k).inv.appTop
      invFun := (XIsoP1 k).hom.appTop
      left_inv := fun s => congr_fun (congr_arg DFunLike.coe (congr_arg CommRingCat.Hom.hom hcomm)) s
      right_inv := fun s => congr_fun (congr_arg DFunLike.coe (congr_arg CommRingCat.Hom.hom hcomm')) s
      map_add' := map_add (XIsoP1 k).inv.appTop.hom
      map_smul' := fun c s => by
        let s' : Γ(vanishingScheme k 3 3 d3 (f3 k) (hf3 k), ⊤) := s
        change (XIsoP1 k).inv.appTop (αX c * s') = αP1 c * (XIsoP1 k).inv.appTop s'
        rw [map_mul, hsmul c] }
  exact e0.trans (eΓ.trans (globalSectionsP1Equiv k).symm)


end Part1

section Part23

open Limits ZeroObject

lemma f3_0 (k : Type) [Field k] : f3 k 0 = MvPolynomial.X 0 := rfl
lemma f3_1 (k : Type) [Field k] : f3 k 1 = MvPolynomial.X 1 := rfl
lemma f3_2 (k : Type) [Field k] : f3 k 2 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := rfl

/-! ### Part 3: Concrete 2-generator Koszul complex `K2` and splitting of `K3` -/

/-- Value of a section of `𝒪_{ℙⁿ}(t)` at a point `x : ProjectiveSpectrum (polyGrading k n)`. -/
noncomputable def locVal {k : Type} [Field k] {n : ℕ} {t : ℤ} {U : Opens (projSpace k n).carrier}
    (s : twistedSections k n t U) (x : ProjectiveSpectrum (polyGrading k n)) (hx : x ∈ U) :
    @Localization.AtPrime (PolyRing k n) _ x.asHomogeneousIdeal.toIdeal x.isPrime :=
  (s.1 ⟨x, hx⟩).1

@[simp] lemma locVal_zero {k : Type} [Field k] {n : ℕ} {t : ℤ} {U : Opens (projSpace k n).carrier}
    (x : ProjectiveSpectrum (polyGrading k n)) (hx : x ∈ U) :
    locVal (0 : twistedSections k n t U) x hx = 0 := rfl

@[simp] lemma locVal_add {k : Type} [Field k] {n : ℕ} {t : ℤ} {U : Opens (projSpace k n).carrier}
    (a b : twistedSections k n t U) (x : ProjectiveSpectrum (polyGrading k n)) (hx : x ∈ U) :
    locVal (a + b) x hx = locVal a x hx + locVal b x hx := rfl

@[simp] lemma locVal_sub {k : Type} [Field k] {n : ℕ} {t : ℤ} {U : Opens (projSpace k n).carrier}
    (a b : twistedSections k n t U) (x : ProjectiveSpectrum (polyGrading k n)) (hx : x ∈ U) :
    locVal (a - b) x hx = locVal a x hx - locVal b x hx := rfl

@[simp] lemma locVal_neg {k : Type} [Field k] {n : ℕ} {t : ℤ} {U : Opens (projSpace k n).carrier}
    (a : twistedSections k n t U) (x : ProjectiveSpectrum (polyGrading k n)) (hx : x ∈ U) :
    locVal (-a) x hx = -locVal a x hx := rfl

@[simp] lemma locVal_smul {k : Type} [Field k] {n : ℕ} {t : ℤ} {U : Opens (projSpace k n).carrier}
    (c : k) (a : twistedSections k n t U) (x : ProjectiveSpectrum (polyGrading k n)) (hx : x ∈ U) :
    locVal (c • a) x hx = c • locVal a x hx := rfl

@[simp] lemma locVal_resTwisted {k : Type} [Field k] {n : ℕ} {t : ℤ}
    {U V : Opens (projSpace k n).carrier} (i : V ⟶ U)
    (s : twistedSections k n t U) (x : ProjectiveSpectrum (polyGrading k n)) (hx : x ∈ V) :
    locVal (resTwisted t i s) x hx = locVal s x (i.le hx) := rfl

@[simp] lemma locVal_twistingSheaf_map {k : Type} [Field k] {n : ℕ} {t : ℤ}
    {U V : (Opens (projSpace k n).carrier)ᵒᵖ} (i : U ⟶ V)
    (s : twistedSections k n t U.unop) (x : ProjectiveSpectrum (polyGrading k n)) (hx : x ∈ V.unop) :
    locVal ((twistingSheaf k n t).obj.map i s) x hx = locVal s x (i.unop.le hx) := rfl

@[simp] lemma locVal_mulHomPolyApp {k : Type} [Field k] {n : ℕ} {t t' : ℤ} {dg : ℕ}
    (g : PolyRing k n) (hg : g.IsHomogeneous dg) (ht : t + (dg : ℤ) = t')
    (U : Opens (projSpace k n).carrier) (s : twistedSections k n t U)
    (x : ProjectiveSpectrum (polyGrading k n)) (hx : x ∈ U) :
    have := x.isPrime
    locVal (mulHomPolyApp g dg hg ht U s) x hx = Localization.mk g 1 * locVal s x hx := rfl

lemma twistedSections_ext {k : Type} [Field k] {n : ℕ} {t : ℤ} {U : Opens (projSpace k n).carrier}
    {a b : twistedSections k n t U}
    (h : ∀ (x : ProjectiveSpectrum (polyGrading k n)) (hx : x ∈ U), locVal a x hx = locVal b x hx) :
    a = b := by
  apply Subtype.ext
  funext ⟨x, hx⟩
  apply Subtype.ext
  exact h x hx

/-- Linear map `twistedSections k n t₁ U →ₗ[k] twistedSections k n t₂ U` with explicit target twist `t₂`. -/
noncomputable def castSec {k : Type} [Field k] {n : ℕ} {t₁ : ℤ} (t₂ : ℤ) (h : t₁ = t₂)
    (U : Opens (projSpace k n).carrier) :
    twistedSections k n t₁ U →ₗ[k] twistedSections k n t₂ U :=
  h ▸ LinearMap.id

@[simp] lemma locVal_castSec {k : Type} [Field k] {n : ℕ} {t₁ t₂ : ℤ} (h : t₁ = t₂)
    (U : Opens (projSpace k n).carrier) (s : twistedSections k n t₁ U)
    (x : ProjectiveSpectrum (polyGrading k n)) (hx : x ∈ U) :
    locVal (castSec t₂ h U s) x hx = locVal s x hx := by
  subst h; rfl

noncomputable abbrev mulX0App {k : Type} [Field k] {t : ℤ} (t' : ℤ) (ht : t + 1 = t')
    (U : Opens (projSpace k 3).carrier) :
    twistedSections k 3 t U →ₗ[k] twistedSections k 3 t' U :=
  mulHomPolyApp (MvPolynomial.X 0 : PolyRing k 3) 1 (MvPolynomial.isHomogeneous_X k 0) ht U

noncomputable abbrev mulX1App {k : Type} [Field k] {t : ℤ} (t' : ℤ) (ht : t + 1 = t')
    (U : Opens (projSpace k 3).carrier) :
    twistedSections k 3 t U →ₗ[k] twistedSections k 3 t' U :=
  mulHomPolyApp (MvPolynomial.X 1 : PolyRing k 3) 1 (MvPolynomial.isHomogeneous_X k 1) ht U

@[simp] lemma locVal_mulX0App {k : Type} [Field k] {t t' : ℤ} (ht : t + 1 = t')
    (U : Opens (projSpace k 3).carrier) (s : twistedSections k 3 t U)
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    have := x.isPrime
    locVal (mulX0App t' ht U s) x hx =
      Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 * locVal s x hx := rfl

@[simp] lemma locVal_mulX1App {k : Type} [Field k] {t t' : ℤ} (ht : t + 1 = t')
    (U : Opens (projSpace k 3).carrier) (s : twistedSections k 3 t U)
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    have := x.isPrime
    locVal (mulX1App t' ht U s) x hx =
      Localization.mk (MvPolynomial.X 1 : PolyRing k 3) 1 * locVal s x hx := rfl

/-- Concrete zero sheaf `U ↦ PUnit` of `k`-vector spaces. -/
noncomputable def zeroSheaf (k : Type) [Field k] (Y : TopCat.{0}) : SheafMod k Y :=
  ⟨{ obj := fun _ => ModuleCat.of k PUnit
     map := fun _ => ModuleCat.ofHom 0
     map_id := fun _ => by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl
     map_comp := fun _ _ => by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl },
   by
     change TopCat.Presheaf.IsSheaf _
     rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{0} k))]
     apply TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types
     intro _ _ _ _
     exact ⟨PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩⟩

lemma isZero_zeroSheaf (k : Type) [Field k] (Y : TopCat.{0}) : IsZero (zeroSheaf k Y) := by
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl

/-- Concrete pair sheaf `𝒪_{ℙ³}(t - 1) × 𝒪_{ℙ³}(t - 1)`. -/
noncomputable def pairTwistingSheaf (k : Type) [Field k] (t : ℤ) :
    SheafMod k (projSpace k 3).carrier :=
  ⟨{ obj := fun U =>
      ModuleCat.of k (twistedSections k 3 (t - 1) U.unop × twistedSections k 3 (t - 1) U.unop)
     map := fun i => ModuleCat.ofHom
      { toFun := fun p => (resTwisted (t - 1) i.unop p.1, resTwisted (t - 1) i.unop p.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
     map_id := fun _ => rfl
     map_comp := fun _ _ => rfl },
   by
     change TopCat.Presheaf.IsSheaf _
     rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{0} k))]
     apply TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types
     intro J U sf hcomp
     have hsh : TopCat.Presheaf.IsSheafUniqueGluing
         ((twistingSheaf k 3 (t - 1)).obj ⋙ forget (ModuleCat.{0} k)) :=
       (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mp
         ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{0} k)) _).mp
           (twistingSheaf k 3 (t - 1)).property)
     have h1 : ∃! g, ∀ j : J,
         ((twistingSheaf k 3 (t - 1)).obj.map (Opens.leSupr U j).op) g = (sf j).1 :=
       hsh U (fun j => (sf j).1) (fun j₁ j₂ => congr_arg Prod.fst (hcomp j₁ j₂))
     have h2 : ∃! g, ∀ j : J,
         ((twistingSheaf k 3 (t - 1)).obj.map (Opens.leSupr U j).op) g = (sf j).2 :=
       hsh U (fun j => (sf j).2) (fun j₁ j₂ => congr_arg Prod.snd (hcomp j₁ j₂))
     refine ⟨(h1.choose, h2.choose), fun j => Prod.ext (h1.choose_spec.1 j) (h2.choose_spec.1 j), ?_⟩
     intro g hg
     exact Prod.ext
       (h1.choose_spec.2 g.1 (fun j => congr_arg Prod.fst (hg j)))
       (h2.choose_spec.2 g.2 (fun j => congr_arg Prod.snd (hg j)))⟩

/-- Terms of the 2-generator Koszul complex `K^•(x₀, x₁)(t)` on `ℙ³_k`. -/
noncomputable def K2Term (k : Type) [Field k] (t : ℤ) :
    ℤ → SheafMod k (projSpace k 3).carrier
  | Int.ofNat 0 => twistingSheaf k 3 t
  | Int.negSucc 0 => pairTwistingSheaf k t
  | Int.negSucc 1 => twistingSheaf k 3 (t - 2)
  | _ => zeroSheaf k (projSpace k 3).carrier

lemma K2Term_isZero_of_out (k : Type) [Field k] (t p : ℤ)
    (hp : p ≠ 0 ∧ p ≠ -1 ∧ p ≠ -2) : IsZero (K2Term k t p) := by
  cases p with
  | ofNat m =>
    cases m with
    | zero => exact absurd rfl hp.1
    | succ m => exact isZero_zeroSheaf k _
  | negSucc m =>
    cases m with
    | zero => exact absurd rfl hp.2.1
    | succ m =>
      cases m with
      | zero => exact absurd rfl hp.2.2
      | succ m => exact isZero_zeroSheaf k _

/-- Concrete differential `d^{-2,-1} : 𝒪(t-2) ⟶ 𝒪(t-1) × 𝒪(t-1)`, `c ↦ (-x₁ c, x₀ c)`. -/
noncomputable def K2d_m2_m1 (k : Type) [Field k] (t : ℤ) :
    twistingSheaf k 3 (t - 2) ⟶ pairTwistingSheaf k t :=
  ⟨{ app := fun U => ModuleCat.ofHom
      { toFun := fun c =>
          (- mulX1App (t - 1) (by omega) U.unop c,
             mulX0App (t - 1) (by omega) U.unop c)
        map_add' := fun a b => by
          apply Prod.ext
          · simp only [map_add, neg_add]; rfl
          · simp only [map_add]; rfl
        map_smul' := fun r a => by
          apply Prod.ext
          · simp only [Prod.smul_fst, map_smul, smul_neg, RingHom.id_apply]
          · simp only [Prod.smul_snd, map_smul, RingHom.id_apply] }
     naturality := fun _ _ _ => rfl }⟩

/-- Concrete differential `d^{-1,0} : 𝒪(t-1) × 𝒪(t-1) ⟶ 𝒪(t)`, `(a, b) ↦ x₀ a + x₁ b`. -/
noncomputable def K2d_m1_0 (k : Type) [Field k] (t : ℤ) :
    pairTwistingSheaf k t ⟶ twistingSheaf k 3 t :=
  ⟨{ app := fun U => ModuleCat.ofHom
      { toFun := fun p =>
          mulX0App t (by omega) U.unop p.1 + mulX1App t (by omega) U.unop p.2
        map_add' := fun a b => by
          simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
        map_smul' := fun r a => by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply] }
     naturality := fun _ _ _ => rfl }⟩

lemma K2d_comp (k : Type) [Field k] (t : ℤ) :
    K2d_m2_m1 k t ≫ K2d_m1_0 k t = 0 := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
  let c' : twistedSections k 3 (t - 2) U := c
  apply twistedSections_ext; intro x hx
  have := x.isPrime
  change locVal (mulX0App t (by omega) U (- mulX1App (t - 1) (by omega) U c') +
    mulX1App t (by omega) U (mulX0App (t - 1) (by omega) U c')) x hx = 0
  simp only [locVal_add, locVal_mulX0App, locVal_mulX1App, locVal_neg]
  ring

/-- Differential of `K^•(x₀, x₁)(t)`. -/
noncomputable def K2Diff (k : Type) [Field k] (t : ℤ) :
    ∀ p q : ℤ, K2Term k t p ⟶ K2Term k t q
  | Int.negSucc 1, Int.negSucc 0 => K2d_m2_m1 k t
  | Int.negSucc 0, Int.ofNat 0 => K2d_m1_0 k t
  | _, _ => 0

/-- The 2-generator Koszul complex `K^•(x₀, x₁)(t)` on `ℙ³_k`. -/
noncomputable def K2 (k : Type) [Field k] (t : ℤ) :
    CochainComplex (SheafMod k (projSpace k 3).carrier) ℤ where
  X := K2Term k t
  d := K2Diff k t
  shape := fun p q hpq => by
    cases p with
    | ofNat m => rfl
    | negSucc m =>
      cases m with
      | zero =>
        cases q with
        | ofNat n =>
          cases n with
          | zero => exfalso; exact hpq rfl
          | succ n => rfl
        | negSucc n => rfl
      | succ m =>
        cases m with
        | zero =>
          cases q with
          | ofNat n => rfl
          | negSucc n =>
            cases n with
            | zero => exfalso; exact hpq rfl
            | succ n => rfl
        | succ m => rfl
  d_comp_d' := fun p q r hpq hqr => by
    have hpq' : p + 1 = q := hpq
    have hqr' : q + 1 = r := hqr
    cases p with
    | ofNat m => exact zero_comp
    | negSucc m =>
      cases m with
      | zero =>
        have hq : q = 0 := by omega
        subst hq; exact comp_zero
      | succ m =>
        cases m with
        | zero =>
          have hq : q = -1 := by omega
          have hr : r = 0 := by omega
          subst hq; subst hr
          exact K2d_comp k t
        | succ m => exact zero_comp

/-! #### Canonical subsets of `Fin 3` and explicit chain maps between `K3`, `K2 0`, `(K2 (-2))⟦1⟧` -/

noncomputable abbrev K3 (k : Type) [Field k] :
    CochainComplex (SheafMod k (projSpace k 3).carrier) ℤ :=
  koszulComplex k 3 3 d3 (f3 k) (hf3 k)

def uEmpty : { s : Finset (Fin 3) // (s.card : ℤ) = -(0 : ℤ) } := ⟨∅, by decide⟩
def u0 : { s : Finset (Fin 3) // (s.card : ℤ) = -(-1 : ℤ) } := ⟨{0}, by decide⟩
def u1 : { s : Finset (Fin 3) // (s.card : ℤ) = -(-1 : ℤ) } := ⟨{1}, by decide⟩
def u2 : { s : Finset (Fin 3) // (s.card : ℤ) = -(-1 : ℤ) } := ⟨{2}, by decide⟩
def u01 : { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) } := ⟨{0, 1}, by decide⟩
def u02 : { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) } := ⟨{0, 2}, by decide⟩
def u12 : { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) } := ⟨{1, 2}, by decide⟩
def u012 : { s : Finset (Fin 3) // (s.card : ℤ) = -(-3 : ℤ) } := ⟨{0, 1, 2}, by decide⟩

lemma fin3_card0 (u : { s : Finset (Fin 3) // (s.card : ℤ) = -(0 : ℤ) }) : u = uEmpty := by
  apply Subtype.ext
  have : u.1.card = 0 := by omega
  exact Finset.card_eq_zero.mp this

lemma fin3_card1 (u : { s : Finset (Fin 3) // (s.card : ℤ) = -(-1 : ℤ) }) :
    u = u0 ∨ u = u1 ∨ u = u2 := by
  have hc : u.1.card = 1 := by omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  fin_cases a
  · left; exact Subtype.ext ha
  · right; left; exact Subtype.ext ha
  · right; right; exact Subtype.ext ha

lemma fin3_card2 (u : { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) :
    u = u01 ∨ u = u02 ∨ u = u12 := by
  have hc : u.1.card = 2 := by omega
  have hcomp : (Finset.univ \ u.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcomp
  have hu : u.1 = Finset.univ \ {a} := by
    ext x
    have hx : x ∈ Finset.univ \ u.1 ↔ x = a := by rw [ha]; simp
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
    tauto
  fin_cases a
  · right; right; exact Subtype.ext (by rw [hu]; decide)
  · right; left; exact Subtype.ext (by rw [hu]; decide)
  · left; exact Subtype.ext (by rw [hu]; decide)

lemma fin3_card3 (u : { s : Finset (Fin 3) // (s.card : ℤ) = -(-3 : ℤ) }) : u = u012 := by
  apply Subtype.ext
  have hc : u.1.card = 3 := by omega
  have : u.1 = Finset.univ := Finset.eq_univ_of_card u.1 (by simpa using hc)
  rw [this]; decide

lemma K3_isZero_of_out (k : Type) [Field k] (p : ℤ)
    (hp : p ≠ 0 ∧ p ≠ -1 ∧ p ≠ -2 ∧ p ≠ -3) :
    IsZero ((K3 k).X p) := by
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
  funext u
  have hle : u.1.card ≤ 3 := by simpa using Finset.card_le_univ u.1
  have hu := u.2
  omega

/-- General pointwise formula for the differential of `K3`. -/
lemma K3_d_val (k : Type) [Field k] {p q : ℤ} (hpq : p + 1 = q)
    (U : Opens (projSpace k 3).carrier)
    (α : ((K3 k).X p).obj.obj (op U))
    (u : { s : Finset (Fin 3) // (s.card : ℤ) = -q })
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    have := x.isPrime
    locVal ((((K3 k).d p q).hom.app (op U)) α u) x hx =
      ∑ j : Fin 3,
        if hj : j ∉ u.1 then
          ((-1 : k) ^ (u.1.filter (· < j)).card) •
            (Localization.mk (f3 k j) 1 *
              locVal (α ⟨insert j u.1, by rw [Finset.card_insert_of_notMem hj]; have := u.2; omega⟩) x hx)
        else 0 := by
  have := x.isPrime
  have hd : (K3 k).d p q = koszulDiffPos d3 (f3 k) (hf3 k) hpq := by
    change koszulDiff k 3 3 d3 (f3 k) (hf3 k) p q = _
    unfold koszulDiff; exact dif_pos hpq
  rw [hd]
  dsimp only [K3, koszulComplex, koszulTerm] at α
  change locVal (koszulDiffApp d3 (f3 k) (hf3 k) hpq U α u) x hx = _
  unfold locVal koszulDiffApp
  simp only [LinearMap.pi_apply, LinearMap.sum_apply, Finset.sum_apply,
    AddSubmonoidClass.coe_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∉ u.1
  · simp only [dif_pos hj, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Pi.smul_apply, SetLike.val_smul]
    rfl
  · simp only [dif_neg hj, LinearMap.zero_apply]
    rfl

lemma K3_d_m1_0_val (k : Type) [Field k] (U : Opens (projSpace k 3).carrier)
    (α : ((K3 k).X (-1)).obj.obj (op U))
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    have := x.isPrime
    locVal ((((K3 k).d (-1) 0).hom.app (op U)) α uEmpty) x hx =
      Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 * locVal (α u0) x hx +
      Localization.mk (MvPolynomial.X 1 : PolyRing k 3) 1 * locVal (α u1) x hx +
      Localization.mk (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : PolyRing k 3) 1 * locVal (α u2) x hx := by
  have := x.isPrime
  rw [K3_d_val k (by omega : (-1 : ℤ) + 1 = 0), Fin.sum_univ_three]
  dsimp only [K3, koszulComplex, koszulTerm] at α
  have h0 : (0 : Fin 3) ∉ uEmpty.1 := by decide
  have h1 : (1 : Fin 3) ∉ uEmpty.1 := by decide
  have h2 : (2 : Fin 3) ∉ uEmpty.1 := by decide
  rw [dif_pos h0, dif_pos h1, dif_pos h2]
  have hc0 : (uEmpty.1.filter (· < (0 : Fin 3))).card = 0 := by decide
  have hc1 : (uEmpty.1.filter (· < (1 : Fin 3))).card = 0 := by decide
  have hc2 : (uEmpty.1.filter (· < (2 : Fin 3))).card = 0 := by decide
  rw [hc0, hc1, hc2, pow_zero, one_smul, one_smul, one_smul]
  have hu0 : (⟨insert 0 uEmpty.1, by rw [Finset.card_insert_of_notMem h0]; have := uEmpty.2; omega⟩ :
      { s : Finset (Fin 3) // (s.card : ℤ) = -(-1 : ℤ) }) = u0 := Subtype.ext (by rfl)
  have hu1 : (⟨insert 1 uEmpty.1, by rw [Finset.card_insert_of_notMem h1]; have := uEmpty.2; omega⟩ :
      { s : Finset (Fin 3) // (s.card : ℤ) = -(-1 : ℤ) }) = u1 := Subtype.ext (by rfl)
  have hu2 : (⟨insert 2 uEmpty.1, by rw [Finset.card_insert_of_notMem h2]; have := uEmpty.2; omega⟩ :
      { s : Finset (Fin 3) // (s.card : ℤ) = -(-1 : ℤ) }) = u2 := Subtype.ext (by rfl)
  rw [hu0, hu1, hu2, f3_0, f3_1, f3_2]

lemma K3_d_m2_m1_u0_val (k : Type) [Field k] (U : Opens (projSpace k 3).carrier)
    (α : ((K3 k).X (-2)).obj.obj (op U))
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    have := x.isPrime
    locVal ((((K3 k).d (-2) (-1)).hom.app (op U)) α u0) x hx =
      -(Localization.mk (MvPolynomial.X 1 : PolyRing k 3) 1 * locVal (α u01) x hx) -
      Localization.mk (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : PolyRing k 3) 1 * locVal (α u02) x hx := by
  have := x.isPrime
  dsimp only
  rw [K3_d_val k (by omega : (-2 : ℤ) + 1 = -1), Fin.sum_univ_three]
  dsimp only [K3, koszulComplex, koszulTerm] at α
  have h0 : ¬ ((0 : Fin 3) ∉ u0.1) := by decide
  have h1 : (1 : Fin 3) ∉ u0.1 := by decide
  have h2 : (2 : Fin 3) ∉ u0.1 := by decide
  rw [dif_neg h0, dif_pos h1, dif_pos h2]
  have hc1 : (u0.1.filter (· < (1 : Fin 3))).card = 1 := by decide
  have hc2 : (u0.1.filter (· < (2 : Fin 3))).card = 1 := by decide
  rw [hc1, hc2, pow_one, Algebra.smul_def, Algebra.smul_def, map_neg, map_one]
  have hu01 : (⟨insert 1 u0.1, by rw [Finset.card_insert_of_notMem h1]; have := u0.2; omega⟩ :
      { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) = u01 := by
    apply Subtype.ext; change insert (1 : Fin 3) {0} = {0, 1}; decide
  have hu02 : (⟨insert 2 u0.1, by rw [Finset.card_insert_of_notMem h2]; have := u0.2; omega⟩ :
      { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) = u02 := by
    apply Subtype.ext; change insert (2 : Fin 3) {0} = {0, 2}; decide
  rw [hu01, hu02, f3_1, f3_2]; ring

lemma K3_d_m2_m1_u1_val (k : Type) [Field k] (U : Opens (projSpace k 3).carrier)
    (α : ((K3 k).X (-2)).obj.obj (op U))
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    have := x.isPrime
    locVal ((((K3 k).d (-2) (-1)).hom.app (op U)) α u1) x hx =
      Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 * locVal (α u01) x hx -
      Localization.mk (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : PolyRing k 3) 1 * locVal (α u12) x hx := by
  have := x.isPrime
  dsimp only
  rw [K3_d_val k (by omega : (-2 : ℤ) + 1 = -1), Fin.sum_univ_three]
  dsimp only [K3, koszulComplex, koszulTerm] at α
  have h0 : (0 : Fin 3) ∉ u1.1 := by decide
  have h1 : ¬ ((1 : Fin 3) ∉ u1.1) := by decide
  have h2 : (2 : Fin 3) ∉ u1.1 := by decide
  rw [dif_pos h0, dif_neg h1, dif_pos h2]
  have hc0 : (u1.1.filter (· < (0 : Fin 3))).card = 0 := by decide
  have hc2 : (u1.1.filter (· < (2 : Fin 3))).card = 1 := by decide
  rw [hc0, hc2, pow_zero, one_smul, pow_one, Algebra.smul_def, map_neg, map_one]
  have hu01 : (⟨insert 0 u1.1, by rw [Finset.card_insert_of_notMem h0]; have := u1.2; omega⟩ :
      { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) = u01 := by
    apply Subtype.ext; change insert (0 : Fin 3) {1} = {0, 1}; decide
  have hu12 : (⟨insert 2 u1.1, by rw [Finset.card_insert_of_notMem h2]; have := u1.2; omega⟩ :
      { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) = u12 := by
    apply Subtype.ext; change insert (2 : Fin 3) {1} = {1, 2}; decide
  rw [hu01, hu12, f3_0, f3_2]; ring

lemma K3_d_m2_m1_u2_val (k : Type) [Field k] (U : Opens (projSpace k 3).carrier)
    (α : ((K3 k).X (-2)).obj.obj (op U))
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    have := x.isPrime
    locVal ((((K3 k).d (-2) (-1)).hom.app (op U)) α u2) x hx =
      Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 * locVal (α u02) x hx +
      Localization.mk (MvPolynomial.X 1 : PolyRing k 3) 1 * locVal (α u12) x hx := by
  have := x.isPrime
  rw [K3_d_val k (by omega : (-2 : ℤ) + 1 = -1), Fin.sum_univ_three]
  dsimp only [K3, koszulComplex, koszulTerm] at α
  have h0 : (0 : Fin 3) ∉ u2.1 := by decide
  have h1 : (1 : Fin 3) ∉ u2.1 := by decide
  have h2 : ¬ ((2 : Fin 3) ∉ u2.1) := by decide
  rw [dif_pos h0, dif_pos h1, dif_neg h2]
  have hc0 : (u2.1.filter (· < (0 : Fin 3))).card = 0 := by decide
  have hc1 : (u2.1.filter (· < (1 : Fin 3))).card = 0 := by decide
  rw [hc0, hc1, pow_zero, one_smul, one_smul]
  have hu02 : (⟨insert 0 u2.1, by rw [Finset.card_insert_of_notMem h0]; have := u2.2; omega⟩ :
      { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) = u02 := by
    apply Subtype.ext; change insert (0 : Fin 3) {2} = {0, 2}; decide
  have hu12 : (⟨insert 1 u2.1, by rw [Finset.card_insert_of_notMem h1]; have := u2.2; omega⟩ :
      { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) = u12 := by
    apply Subtype.ext; change insert (1 : Fin 3) {2} = {1, 2}; decide
  rw [hu02, hu12, f3_0, f3_1]; ring

lemma K3_d_m3_m2_u01_val (k : Type) [Field k] (U : Opens (projSpace k 3).carrier)
    (α : ((K3 k).X (-3)).obj.obj (op U))
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    have := x.isPrime
    locVal ((((K3 k).d (-3) (-2)).hom.app (op U)) α u01) x hx =
      Localization.mk (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : PolyRing k 3) 1 * locVal (α u012) x hx := by
  have := x.isPrime
  rw [K3_d_val k (by omega : (-3 : ℤ) + 1 = -2), Fin.sum_univ_three]
  dsimp only [K3, koszulComplex, koszulTerm] at α
  have h0 : ¬ ((0 : Fin 3) ∉ u01.1) := by decide
  have h1 : ¬ ((1 : Fin 3) ∉ u01.1) := by decide
  have h2 : (2 : Fin 3) ∉ u01.1 := by decide
  rw [dif_neg h0, dif_neg h1, dif_pos h2]
  have hc2 : (u01.1.filter (· < (2 : Fin 3))).card = 2 := by decide
  rw [hc2]
  have hsq : (-1 : k) ^ 2 = 1 := by ring
  rw [hsq, one_smul]
  have hu012 : (⟨insert 2 u01.1, by rw [Finset.card_insert_of_notMem h2]; have := u01.2; omega⟩ :
      { s : Finset (Fin 3) // (s.card : ℤ) = -(-3 : ℤ) }) = u012 := by
    apply Subtype.ext; change insert (2 : Fin 3) {0, 1} = {0, 1, 2}; decide
  rw [hu012, f3_2]; ring

lemma K3_d_m3_m2_u02_val (k : Type) [Field k] (U : Opens (projSpace k 3).carrier)
    (α : ((K3 k).X (-3)).obj.obj (op U))
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    have := x.isPrime
    locVal ((((K3 k).d (-3) (-2)).hom.app (op U)) α u02) x hx =
      -(Localization.mk (MvPolynomial.X 1 : PolyRing k 3) 1 * locVal (α u012) x hx) := by
  have := x.isPrime
  dsimp only
  rw [K3_d_val k (by omega : (-3 : ℤ) + 1 = -2), Fin.sum_univ_three]
  dsimp only [K3, koszulComplex, koszulTerm] at α
  have h0 : ¬ ((0 : Fin 3) ∉ u02.1) := by decide
  have h1 : (1 : Fin 3) ∉ u02.1 := by decide
  have h2 : ¬ ((2 : Fin 3) ∉ u02.1) := by decide
  rw [dif_neg h0, dif_pos h1, dif_neg h2]
  have hc1 : (u02.1.filter (· < (1 : Fin 3))).card = 1 := by decide
  rw [hc1, pow_one, Algebra.smul_def, map_neg, map_one]
  have hu012 : (⟨insert 1 u02.1, by rw [Finset.card_insert_of_notMem h1]; have := u02.2; omega⟩ :
      { s : Finset (Fin 3) // (s.card : ℤ) = -(-3 : ℤ) }) = u012 := by
    apply Subtype.ext; change insert (1 : Fin 3) {0, 2} = {0, 1, 2}; decide
  rw [hu012, f3_1]; ring

lemma K3_d_m3_m2_u12_val (k : Type) [Field k] (U : Opens (projSpace k 3).carrier)
    (α : ((K3 k).X (-3)).obj.obj (op U))
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    have := x.isPrime
    locVal ((((K3 k).d (-3) (-2)).hom.app (op U)) α u12) x hx =
      Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 * locVal (α u012) x hx := by
  have := x.isPrime
  rw [K3_d_val k (by omega : (-3 : ℤ) + 1 = -2), Fin.sum_univ_three]
  dsimp only [K3, koszulComplex, koszulTerm] at α
  have h0 : (0 : Fin 3) ∉ u12.1 := by decide
  have h1 : ¬ ((1 : Fin 3) ∉ u12.1) := by decide
  have h2 : ¬ ((2 : Fin 3) ∉ u12.1) := by decide
  rw [dif_pos h0, dif_neg h1, dif_neg h2]
  have hc0 : (u12.1.filter (· < (0 : Fin 3))).card = 0 := by decide
  rw [hc0, pow_zero, one_smul]
  have hu012 : (⟨insert 0 u12.1, by rw [Finset.card_insert_of_notMem h0]; have := u12.2; omega⟩ :
      { s : Finset (Fin 3) // (s.card : ℤ) = -(-3 : ℤ) }) = u012 := by
    apply Subtype.ext; change insert (0 : Fin 3) {1, 2} = {0, 1, 2}; decide
  rw [hu012, f3_0]; ring

/-! #### Explicit splitting morphisms `fstK3, sndK3, inlK3, inrK3` -/

noncomputable def fstK3_f (k : Type) [Field k] :
    ∀ p : ℤ, (K3 k).X p ⟶ (K2 k 0).X p
  | Int.ofNat 0 =>
      ⟨{ app := fun U => ModuleCat.ofHom
          { toFun := fun α => castSec 0 (by decide) U.unop (α uEmpty)
            map_add' := fun _ _ => map_add (castSec 0 _ U.unop) _ _
            map_smul' := fun _ _ => map_smul (castSec 0 _ U.unop) _ _ }
         naturality := fun {U V} i => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
          apply twistedSections_ext; intro x hx
          change locVal (castSec 0 (by decide) V.unop (resTwisted _ i.unop (α uEmpty))) x hx =
            locVal (resTwisted 0 i.unop (castSec 0 (by decide) U.unop (α uEmpty))) x hx
          simp only [locVal_castSec, locVal_resTwisted] }⟩
  | Int.negSucc 0 =>
      ⟨{ app := fun U => ModuleCat.ofHom
          { toFun := fun α =>
              (castSec (0 - 1) (by decide) U.unop (α u0) + mulX0App (0 - 1) (by decide) U.unop (α u2),
               castSec (0 - 1) (by decide) U.unop (α u1) + mulX1App (0 - 1) (by decide) U.unop (α u2))
            map_add' := fun a b => by
              apply Prod.ext
              · change castSec (0 - 1) _ U.unop (a u0 + b u0) + mulX0App (0 - 1) _ U.unop (a u2 + b u2) =
                  (castSec (0 - 1) _ U.unop (a u0) + mulX0App (0 - 1) _ U.unop (a u2)) +
                  (castSec (0 - 1) _ U.unop (b u0) + mulX0App (0 - 1) _ U.unop (b u2))
                simp only [map_add]; abel
              · change castSec (0 - 1) _ U.unop (a u1 + b u1) + mulX1App (0 - 1) _ U.unop (a u2 + b u2) =
                  (castSec (0 - 1) _ U.unop (a u1) + mulX1App (0 - 1) _ U.unop (a u2)) +
                  (castSec (0 - 1) _ U.unop (b u1) + mulX1App (0 - 1) _ U.unop (b u2))
                simp only [map_add]; abel
            map_smul' := fun r a => by
              apply Prod.ext
              · change castSec (0 - 1) _ U.unop (r • a u0) + mulX0App (0 - 1) _ U.unop (r • a u2) =
                  r • (castSec (0 - 1) _ U.unop (a u0) + mulX0App (0 - 1) _ U.unop (a u2))
                simp only [map_smul, smul_add]
              · change castSec (0 - 1) _ U.unop (r • a u1) + mulX1App (0 - 1) _ U.unop (r • a u2) =
                  r • (castSec (0 - 1) _ U.unop (a u1) + mulX1App (0 - 1) _ U.unop (a u2))
                simp only [map_smul, smul_add] }
         naturality := fun {U V} i => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
          apply Prod.ext
          · apply twistedSections_ext; intro x hx
            have := x.isPrime
            change locVal (castSec (0 - 1) _ V.unop (resTwisted _ i.unop (α u0)) +
              mulX0App (0 - 1) _ V.unop (resTwisted _ i.unop (α u2))) x hx =
              locVal (resTwisted (0 - 1) i.unop (castSec (0 - 1) _ U.unop (α u0) +
                mulX0App (0 - 1) _ U.unop (α u2))) x hx
            simp only [locVal_add, locVal_castSec, locVal_mulX0App, locVal_resTwisted]
          · apply twistedSections_ext; intro x hx
            have := x.isPrime
            change locVal (castSec (0 - 1) _ V.unop (resTwisted _ i.unop (α u1)) +
              mulX1App (0 - 1) _ V.unop (resTwisted _ i.unop (α u2))) x hx =
              locVal (resTwisted (0 - 1) i.unop (castSec (0 - 1) _ U.unop (α u1) +
                mulX1App (0 - 1) _ U.unop (α u2))) x hx
            simp only [locVal_add, locVal_castSec, locVal_mulX1App, locVal_resTwisted] }⟩
  | Int.negSucc 1 =>
      ⟨{ app := fun U => ModuleCat.ofHom
          { toFun := fun α =>
              castSec (0 - 2) (by decide) U.unop (α u01) -
              mulX0App (0 - 2) (by decide) U.unop (α u12) +
              mulX1App (0 - 2) (by decide) U.unop (α u02)
            map_add' := fun a b => by
              simp only [Pi.add_apply, map_add]; abel
            map_smul' := fun r a => by
              simp only [Pi.smul_apply, map_smul, smul_add, smul_sub, RingHom.id_apply] }
         naturality := fun {U V} i => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
          apply twistedSections_ext; intro x hx
          have := x.isPrime
          change locVal (castSec (0 - 2) _ V.unop (resTwisted _ i.unop (α u01)) -
            mulX0App (0 - 2) _ V.unop (resTwisted _ i.unop (α u12)) +
            mulX1App (0 - 2) _ V.unop (resTwisted _ i.unop (α u02))) x hx =
            locVal (resTwisted (0 - 2) i.unop (castSec (0 - 2) _ U.unop (α u01) -
              mulX0App (0 - 2) _ U.unop (α u12) + mulX1App (0 - 2) _ U.unop (α u02))) x hx
          simp only [locVal_add, locVal_sub, locVal_castSec, locVal_mulX0App, locVal_mulX1App, locVal_resTwisted] }⟩
  | _ => 0

noncomputable def sndK3_f (k : Type) [Field k] :
    ∀ p : ℤ, (K3 k).X p ⟶ ((K2 k (-2))⟦(1 : ℤ)⟧).X p
  | Int.negSucc 0 =>
      ⟨{ app := fun U => ModuleCat.ofHom
          { toFun := fun α => - castSec (-2) (by decide) U.unop (α u2)
            map_add' := fun a b => by simp only [Pi.add_apply, map_add, neg_add]
            map_smul' := fun r a => by simp only [Pi.smul_apply, map_smul, smul_neg, RingHom.id_apply] }
         naturality := fun {U V} i => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
          apply twistedSections_ext; intro x hx
          change locVal (- castSec (-2) _ V.unop (resTwisted _ i.unop (α u2))) x hx =
            locVal (resTwisted (-2) i.unop (- castSec (-2) _ U.unop (α u2))) x hx
          simp only [locVal_neg, locVal_castSec, locVal_resTwisted] }⟩
  | Int.negSucc 1 =>
      ⟨{ app := fun U => ModuleCat.ofHom
          { toFun := fun α =>
              (castSec (-2 - 1) (by decide) U.unop (α u02),
               castSec (-2 - 1) (by decide) U.unop (α u12))
            map_add' := fun a b => by
              apply Prod.ext
              · exact map_add (castSec (-2 - 1) _ U.unop) (a u02) (b u02)
              · exact map_add (castSec (-2 - 1) _ U.unop) (a u12) (b u12)
            map_smul' := fun r a => by
              apply Prod.ext
              · exact map_smul (castSec (-2 - 1) _ U.unop) r (a u02)
              · exact map_smul (castSec (-2 - 1) _ U.unop) r (a u12) }
         naturality := fun {U V} i => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
          apply Prod.ext
          · apply twistedSections_ext; intro x hx
            change locVal (castSec (-2 - 1) _ V.unop (resTwisted _ i.unop (α u02))) x hx =
              locVal (resTwisted (-2 - 1) i.unop (castSec (-2 - 1) _ U.unop (α u02))) x hx
            simp only [locVal_castSec, locVal_resTwisted]
          · apply twistedSections_ext; intro x hx
            change locVal (castSec (-2 - 1) _ V.unop (resTwisted _ i.unop (α u12))) x hx =
              locVal (resTwisted (-2 - 1) i.unop (castSec (-2 - 1) _ U.unop (α u12))) x hx
            simp only [locVal_castSec, locVal_resTwisted] }⟩
  | Int.negSucc 2 =>
      ⟨{ app := fun U => ModuleCat.ofHom
          { toFun := fun α => - castSec (-2 - 2) (by decide) U.unop (α u012)
            map_add' := fun a b => by simp only [Pi.add_apply, map_add, neg_add]
            map_smul' := fun r a => by simp only [Pi.smul_apply, map_smul, smul_neg, RingHom.id_apply] }
         naturality := fun {U V} i => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
          apply twistedSections_ext; intro x hx
          change locVal (- castSec (-2 - 2) _ V.unop (resTwisted _ i.unop (α u012))) x hx =
            locVal (resTwisted (-2 - 2) i.unop (- castSec (-2 - 2) _ U.unop (α u012))) x hx
          simp only [locVal_neg, locVal_castSec, locVal_resTwisted] }⟩
  | _ => 0

/-! #### Helper linear maps for `inlK3_f` and `inrK3_f` -/

noncomputable def inl1App (k : Type) [Field k] (U : Opens (projSpace k 3).carrier) :
    (twistedSections k 3 (0 - 1) U × twistedSections k 3 (0 - 1) U) →ₗ[k]
    ((u : { s : Finset (Fin 3) // (s.card : ℤ) = -(-1 : ℤ) }) →
      twistedSections k 3 (- ∑ j ∈ u.1, (d3 j : ℤ)) U) :=
  LinearMap.pi fun u =>
    if h0 : u = u0 then
      (castSec (- ∑ j ∈ u.1, (d3 j : ℤ)) (by rw [h0]; decide) U).comp (LinearMap.fst k _ _)
    else if h1 : u = u1 then
      (castSec (- ∑ j ∈ u.1, (d3 j : ℤ)) (by rw [h1]; decide) U).comp (LinearMap.snd k _ _)
    else 0

@[simp] lemma locVal_inl1App_u0 {k : Type} [Field k] (U : Opens (projSpace k 3).carrier)
    (p : twistedSections k 3 (0 - 1) U × twistedSections k 3 (0 - 1) U)
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    locVal (inl1App k U p u0) x hx = locVal p.1 x hx := by
  simp [inl1App]

@[simp] lemma locVal_inl1App_u1 {k : Type} [Field k] (U : Opens (projSpace k 3).carrier)
    (p : twistedSections k 3 (0 - 1) U × twistedSections k 3 (0 - 1) U)
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    locVal (inl1App k U p u1) x hx = locVal p.2 x hx := by
  have h : u1 ≠ u0 := by decide
  simp [inl1App, h]

@[simp] lemma locVal_inl1App_u2 {k : Type} [Field k] (U : Opens (projSpace k 3).carrier)
    (p : twistedSections k 3 (0 - 1) U × twistedSections k 3 (0 - 1) U)
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    locVal (inl1App k U p u2) x hx = 0 := by
  have h0 : u2 ≠ u0 := by decide
  have h1 : u2 ≠ u1 := by decide
  simp [inl1App, h0, h1]

noncomputable def inl2App (k : Type) [Field k] (U : Opens (projSpace k 3).carrier) :
    twistedSections k 3 (0 - 2) U →ₗ[k]
    ((u : { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) →
      twistedSections k 3 (- ∑ j ∈ u.1, (d3 j : ℤ)) U) :=
  LinearMap.pi fun u =>
    if h01 : u = u01 then castSec (- ∑ j ∈ u.1, (d3 j : ℤ)) (by rw [h01]; decide) U else 0

@[simp] lemma locVal_inl2App_u01 {k : Type} [Field k] (U : Opens (projSpace k 3).carrier)
    (v : twistedSections k 3 (0 - 2) U)
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    locVal (inl2App k U v u01) x hx = locVal v x hx := by
  simp [inl2App]

@[simp] lemma locVal_inl2App_u02 {k : Type} [Field k] (U : Opens (projSpace k 3).carrier)
    (v : twistedSections k 3 (0 - 2) U)
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    locVal (inl2App k U v u02) x hx = 0 := by
  have h : u02 ≠ u01 := by decide
  simp [inl2App, h]

@[simp] lemma locVal_inl2App_u12 {k : Type} [Field k] (U : Opens (projSpace k 3).carrier)
    (v : twistedSections k 3 (0 - 2) U)
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    locVal (inl2App k U v u12) x hx = 0 := by
  have h : u12 ≠ u01 := by decide
  simp [inl2App, h]

noncomputable def inr1App (k : Type) [Field k] (U : Opens (projSpace k 3).carrier) :
    twistedSections k 3 (-2) U →ₗ[k]
    ((u : { s : Finset (Fin 3) // (s.card : ℤ) = -(-1 : ℤ) }) →
      twistedSections k 3 (- ∑ j ∈ u.1, (d3 j : ℤ)) U) :=
  LinearMap.pi fun u =>
    if h0 : u = u0 then
      mulX0App (- ∑ j ∈ u.1, (d3 j : ℤ)) (by rw [h0]; decide) U
    else if h1 : u = u1 then
      mulX1App (- ∑ j ∈ u.1, (d3 j : ℤ)) (by rw [h1]; decide) U
    else - castSec (- ∑ j ∈ u.1, (d3 j : ℤ)) (by
      rcases fin3_card1 u with rfl | rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl h1
      · decide) U

@[simp] lemma locVal_inr1App_u0 {k : Type} [Field k] (U : Opens (projSpace k 3).carrier)
    (r : twistedSections k 3 (-2) U)
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    have := x.isPrime
    locVal (inr1App k U r u0) x hx =
      Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 * locVal r x hx := by
  have := x.isPrime; simp [inr1App]

@[simp] lemma locVal_inr1App_u1 {k : Type} [Field k] (U : Opens (projSpace k 3).carrier)
    (r : twistedSections k 3 (-2) U)
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    have := x.isPrime
    locVal (inr1App k U r u1) x hx =
      Localization.mk (MvPolynomial.X 1 : PolyRing k 3) 1 * locVal r x hx := by
  have := x.isPrime
  have h : u1 ≠ u0 := by decide
  dsimp only
  simp [inr1App, h]

@[simp] lemma locVal_inr1App_u2 {k : Type} [Field k] (U : Opens (projSpace k 3).carrier)
    (r : twistedSections k 3 (-2) U)
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    locVal (inr1App k U r u2) x hx = - locVal r x hx := by
  have h0 : u2 ≠ u0 := by decide
  have h1 : u2 ≠ u1 := by decide
  simp [inr1App, h0, h1]

noncomputable def inr2App (k : Type) [Field k] (U : Opens (projSpace k 3).carrier) :
    (twistedSections k 3 (-2 - 1) U × twistedSections k 3 (-2 - 1) U) →ₗ[k]
    ((u : { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) →
      twistedSections k 3 (- ∑ j ∈ u.1, (d3 j : ℤ)) U) :=
  LinearMap.pi fun u =>
    if h01 : u = u01 then
      (mulX0App (- ∑ j ∈ u.1, (d3 j : ℤ)) (by rw [h01]; decide) U).comp (LinearMap.snd k _ _) -
      (mulX1App (- ∑ j ∈ u.1, (d3 j : ℤ)) (by rw [h01]; decide) U).comp (LinearMap.fst k _ _)
    else if h02 : u = u02 then
      (castSec (- ∑ j ∈ u.1, (d3 j : ℤ)) (by rw [h02]; decide) U).comp (LinearMap.fst k _ _)
    else
      (castSec (- ∑ j ∈ u.1, (d3 j : ℤ)) (by
        rcases fin3_card2 u with rfl | rfl | rfl
        · exact absurd rfl h01
        · exact absurd rfl h02
        · decide) U).comp (LinearMap.snd k _ _)

@[simp] lemma locVal_inr2App_u01 {k : Type} [Field k] (U : Opens (projSpace k 3).carrier)
    (p : twistedSections k 3 (-2 - 1) U × twistedSections k 3 (-2 - 1) U)
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    have := x.isPrime
    locVal (inr2App k U p u01) x hx =
      Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 * locVal p.2 x hx -
      Localization.mk (MvPolynomial.X 1 : PolyRing k 3) 1 * locVal p.1 x hx := by
  have := x.isPrime; simp [inr2App]

@[simp] lemma locVal_inr2App_u02 {k : Type} [Field k] (U : Opens (projSpace k 3).carrier)
    (p : twistedSections k 3 (-2 - 1) U × twistedSections k 3 (-2 - 1) U)
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    locVal (inr2App k U p u02) x hx = locVal p.1 x hx := by
  have h : u02 ≠ u01 := by decide
  simp [inr2App, h]

@[simp] lemma locVal_inr2App_u12 {k : Type} [Field k] (U : Opens (projSpace k 3).carrier)
    (p : twistedSections k 3 (-2 - 1) U × twistedSections k 3 (-2 - 1) U)
    (x : ProjectiveSpectrum (polyGrading k 3)) (hx : x ∈ U) :
    locVal (inr2App k U p u12) x hx = locVal p.2 x hx := by
  have h1 : u12 ≠ u01 := by decide
  have h2 : u12 ≠ u02 := by decide
  simp [inr2App, h1, h2]

lemma inl1App_res_u0 (k : Type) [Field k] {U V : Opens (projSpace k 3).carrier} (i : V ⟶ U)
    (p : twistedSections k 3 (0 - 1) U × twistedSections k 3 (0 - 1) U) :
    inl1App k V (resTwisted (0 - 1) i p.1, resTwisted (0 - 1) i p.2) u0 =
    resTwisted (- ∑ j ∈ u0.1, (d3 j : ℤ)) i (inl1App k U p u0) := by
  apply twistedSections_ext; intro x hx; simp [inl1App]

lemma inl1App_res_u1 (k : Type) [Field k] {U V : Opens (projSpace k 3).carrier} (i : V ⟶ U)
    (p : twistedSections k 3 (0 - 1) U × twistedSections k 3 (0 - 1) U) :
    inl1App k V (resTwisted (0 - 1) i p.1, resTwisted (0 - 1) i p.2) u1 =
    resTwisted (- ∑ j ∈ u1.1, (d3 j : ℤ)) i (inl1App k U p u1) := by
  have h : u1 ≠ u0 := by decide
  apply twistedSections_ext; intro x hx; simp [inl1App, h]

lemma inl1App_res_u2 (k : Type) [Field k] {U V : Opens (projSpace k 3).carrier} (i : V ⟶ U)
    (p : twistedSections k 3 (0 - 1) U × twistedSections k 3 (0 - 1) U) :
    inl1App k V (resTwisted (0 - 1) i p.1, resTwisted (0 - 1) i p.2) u2 =
    resTwisted (- ∑ j ∈ u2.1, (d3 j : ℤ)) i (inl1App k U p u2) := by
  have h0 : u2 ≠ u0 := by decide
  have h1 : u2 ≠ u1 := by decide
  apply twistedSections_ext; intro x hx; simp [inl1App, h0, h1]

lemma inl1App_res_u12 (k : Type) [Field k] {U V : Opens (projSpace k 3).carrier} (i : V ⟶ U)
    (p : twistedSections k 3 (0 - 1) U × twistedSections k 3 (0 - 1) U)
    (u : { s : Finset (Fin 3) // (s.card : ℤ) = -(-1 : ℤ) }) (h : u = u1 ∨ u = u2) :
    inl1App k V (resTwisted (0 - 1) i p.1, resTwisted (0 - 1) i p.2) u =
    resTwisted (- ∑ j ∈ u.1, (d3 j : ℤ)) i (inl1App k U p u) := by
  rcases h with rfl | rfl
  · exact inl1App_res_u1 k i p
  · exact inl1App_res_u2 k i p

lemma inl1App_res (k : Type) [Field k] {U V : Opens (projSpace k 3).carrier} (i : V ⟶ U)
    (p : twistedSections k 3 (0 - 1) U × twistedSections k 3 (0 - 1) U)
    (u : { s : Finset (Fin 3) // (s.card : ℤ) = -(-1 : ℤ) }) :
    inl1App k V (resTwisted (0 - 1) i p.1, resTwisted (0 - 1) i p.2) u =
    resTwisted (- ∑ j ∈ u.1, (d3 j : ℤ)) i (inl1App k U p u) :=
  (fin3_card1 u).elim
    (fun h => h.symm ▸ inl1App_res_u0 k i p)
    (fun h => inl1App_res_u12 k i p u h)

lemma inl2App_res (k : Type) [Field k] {U V : Opens (projSpace k 3).carrier} (i : V ⟶ U)
    (v : twistedSections k 3 (0 - 2) U)
    (u : { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) :
    inl2App k V (resTwisted (0 - 2) i v) u =
    resTwisted (- ∑ j ∈ u.1, (d3 j : ℤ)) i (inl2App k U v u) := by
  apply twistedSections_ext; intro x hx
  rcases fin3_card2 u with rfl | rfl | rfl <;>
    simp only [locVal_resTwisted, locVal_inl2App_u01, locVal_inl2App_u02, locVal_inl2App_u12]

lemma inr1App_res (k : Type) [Field k] {U V : Opens (projSpace k 3).carrier} (i : V ⟶ U)
    (r : twistedSections k 3 (-2) U)
    (u : { s : Finset (Fin 3) // (s.card : ℤ) = -(-1 : ℤ) }) :
    inr1App k V (resTwisted (-2) i r) u =
    resTwisted (- ∑ j ∈ u.1, (d3 j : ℤ)) i (inr1App k U r u) := by
  apply twistedSections_ext; intro x hx
  have := x.isPrime
  rcases fin3_card1 u with rfl | rfl | rfl <;>
    simp only [locVal_resTwisted, locVal_inr1App_u0, locVal_inr1App_u1, locVal_inr1App_u2]

lemma inr2App_res_u01 (k : Type) [Field k] {U V : Opens (projSpace k 3).carrier} (i : V ⟶ U)
    (p : twistedSections k 3 (-2 - 1) U × twistedSections k 3 (-2 - 1) U) :
    inr2App k V (resTwisted (-2 - 1) i p.1, resTwisted (-2 - 1) i p.2) u01 =
    resTwisted (- ∑ j ∈ u01.1, (d3 j : ℤ)) i (inr2App k U p u01) := by
  apply twistedSections_ext; intro x hx; have := x.isPrime; simp [inr2App]

lemma inr2App_res_u02 (k : Type) [Field k] {U V : Opens (projSpace k 3).carrier} (i : V ⟶ U)
    (p : twistedSections k 3 (-2 - 1) U × twistedSections k 3 (-2 - 1) U) :
    inr2App k V (resTwisted (-2 - 1) i p.1, resTwisted (-2 - 1) i p.2) u02 =
    resTwisted (- ∑ j ∈ u02.1, (d3 j : ℤ)) i (inr2App k U p u02) := by
  have h : u02 ≠ u01 := by decide
  apply twistedSections_ext; intro x hx; simp [inr2App, h]

lemma inr2App_res_u12 (k : Type) [Field k] {U V : Opens (projSpace k 3).carrier} (i : V ⟶ U)
    (p : twistedSections k 3 (-2 - 1) U × twistedSections k 3 (-2 - 1) U) :
    inr2App k V (resTwisted (-2 - 1) i p.1, resTwisted (-2 - 1) i p.2) u12 =
    resTwisted (- ∑ j ∈ u12.1, (d3 j : ℤ)) i (inr2App k U p u12) := by
  have h1 : u12 ≠ u01 := by decide
  have h2 : u12 ≠ u02 := by decide
  apply twistedSections_ext; intro x hx; simp [inr2App, h1, h2]

lemma inr2App_res_u0212 (k : Type) [Field k] {U V : Opens (projSpace k 3).carrier} (i : V ⟶ U)
    (p : twistedSections k 3 (-2 - 1) U × twistedSections k 3 (-2 - 1) U)
    (u : { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) (h : u = u02 ∨ u = u12) :
    inr2App k V (resTwisted (-2 - 1) i p.1, resTwisted (-2 - 1) i p.2) u =
    resTwisted (- ∑ j ∈ u.1, (d3 j : ℤ)) i (inr2App k U p u) := by
  rcases h with rfl | rfl
  · exact inr2App_res_u02 k i p
  · exact inr2App_res_u12 k i p

lemma inr2App_res (k : Type) [Field k] {U V : Opens (projSpace k 3).carrier} (i : V ⟶ U)
    (p : twistedSections k 3 (-2 - 1) U × twistedSections k 3 (-2 - 1) U)
    (u : { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) :
    inr2App k V (resTwisted (-2 - 1) i p.1, resTwisted (-2 - 1) i p.2) u =
    resTwisted (- ∑ j ∈ u.1, (d3 j : ℤ)) i (inr2App k U p u) :=
  (fin3_card2 u).elim
    (fun h => h.symm ▸ inr2App_res_u01 k i p)
    (fun h => inr2App_res_u0212 k i p u h)

noncomputable def inlK3_f (k : Type) [Field k] :
    ∀ p : ℤ, (K2 k 0).X p ⟶ (K3 k).X p
  | Int.ofNat 0 =>
      ⟨{ app := fun U => ModuleCat.ofHom
          (LinearMap.pi fun u => castSec (- ∑ j ∈ u.1, (d3 j : ℤ)) (by rw [fin3_card0 u]; decide) U.unop)
         naturality := fun {U V} i => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro w; funext u
          let w' : twistedSections k 3 0 U.unop := w
          apply twistedSections_ext; intro x hx
          change locVal (castSec (- ∑ j ∈ u.1, (d3 j : ℤ)) (by rw [fin3_card0 u]; decide) V.unop
              (resTwisted 0 i.unop w')) x hx =
            locVal (resTwisted (- ∑ j ∈ u.1, (d3 j : ℤ)) i.unop
              (castSec (- ∑ j ∈ u.1, (d3 j : ℤ)) (by rw [fin3_card0 u]; decide) U.unop w')) x hx
          simp only [locVal_castSec, locVal_resTwisted] }⟩
  | Int.negSucc 0 =>
      ⟨{ app := fun U => ModuleCat.ofHom (inl1App k U.unop)
         naturality := fun {U V} i =>
          ModuleCat.hom_ext (LinearMap.ext fun p => funext fun u => inl1App_res k i.unop p u) }⟩
  | Int.negSucc 1 =>
      ⟨{ app := fun U => ModuleCat.ofHom (inl2App k U.unop)
         naturality := fun {U V} i =>
          ModuleCat.hom_ext (LinearMap.ext fun v => funext fun u => inl2App_res k i.unop v u) }⟩
  | _ => 0

noncomputable def inrK3_f (k : Type) [Field k] :
    ∀ p : ℤ, ((K2 k (-2))⟦(1 : ℤ)⟧).X p ⟶ (K3 k).X p
  | Int.negSucc 0 =>
      ⟨{ app := fun U => ModuleCat.ofHom (inr1App k U.unop)
         naturality := fun {U V} i =>
          ModuleCat.hom_ext (LinearMap.ext fun r => funext fun u => inr1App_res k i.unop r u) }⟩
  | Int.negSucc 1 =>
      ⟨{ app := fun U => ModuleCat.ofHom (inr2App k U.unop)
         naturality := fun {U V} i =>
          ModuleCat.hom_ext (LinearMap.ext fun p => funext fun u => inr2App_res k i.unop p u) }⟩
  | Int.negSucc 2 =>
      ⟨{ app := fun U => ModuleCat.ofHom
          (LinearMap.pi fun u => - castSec (- ∑ j ∈ u.1, (d3 j : ℤ)) (by rw [fin3_card3 u]; decide) U.unop)
         naturality := fun {U V} i => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro r; funext u
          let r' : twistedSections k 3 (-2 - 2) U.unop := r
          apply twistedSections_ext; intro x hx
          change locVal (- castSec (- ∑ j ∈ u.1, (d3 j : ℤ)) (by rw [fin3_card3 u]; decide) V.unop
              (resTwisted (-2 - 2) i.unop r')) x hx =
            locVal (resTwisted (- ∑ j ∈ u.1, (d3 j : ℤ)) i.unop
              (- castSec (- ∑ j ∈ u.1, (d3 j : ℤ)) (by rw [fin3_card3 u]; decide) U.unop r')) x hx
          simp only [locVal_neg, locVal_castSec, locVal_resTwisted] }⟩
  | _ => 0

/-! #### Chain map proofs for `fstK3` and `sndK3` -/

lemma mk_sq_add_sq {k : Type} [Field k] (x : ProjectiveSpectrum (polyGrading k 3)) :
    have := x.isPrime
    (Localization.mk (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : PolyRing k 3) 1 :
      Localization.AtPrime x.asHomogeneousIdeal.toIdeal) =
    Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 *
      Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 +
    Localization.mk (MvPolynomial.X 1 : PolyRing k 3) 1 *
      Localization.mk (MvPolynomial.X 1 : PolyRing k 3) 1 := by
  have := x.isPrime
  dsimp only
  rw [Localization.mk_mul, Localization.mk_mul, one_mul, ← Localization.add_mk_self, sq, sq]

noncomputable def fstK3 (k : Type) [Field k] : K3 k ⟶ K2 k 0 where
  f := fstK3_f k
  comm' := fun p q hpq => by
    have hpq' : p + 1 = q := hpq
    by_cases h1 : p = -1
    · subst h1
      have hq : q = 0 := by omega
      subst hq
      apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
      let α' : (s : { s : Finset (Fin 3) // (s.card : ℤ) = -(-1 : ℤ) }) →
          twistedSections k 3 (- ∑ j ∈ s.1, (d3 j : ℤ)) U := α
      apply twistedSections_ext; intro x hx
      have := x.isPrime
      change locVal (mulX0App 0 (by omega) U (castSec (0 - 1) (by decide) U (α' u0) + mulX0App (0 - 1) (by decide) U (α' u2)) +
          mulX1App 0 (by omega) U (castSec (0 - 1) (by decide) U (α' u1) + mulX1App (0 - 1) (by decide) U (α' u2))) x hx =
        locVal (castSec 0 (by decide) U ((((K3 k).d (-1) 0).hom.app (op U) α) uEmpty)) x hx
      simp only [locVal_add, locVal_castSec, locVal_mulX0App, locVal_mulX1App]
      have hd := K3_d_m1_0_val k U α x hx
      have hsq := mk_sq_add_sq x
      erw [hd, hsq]
      dsimp only [α']
      ring
    · by_cases h2 : p = -2
      · subst h2
        have hq : q = -1 := by omega
        subst hq
        apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
        let α' : (s : { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) →
            twistedSections k 3 (- ∑ j ∈ s.1, (d3 j : ℤ)) U := α
        apply Prod.ext
        · apply twistedSections_ext; intro x hx
          have := x.isPrime
          change locVal (- mulX1App (0 - 1) (by omega) U
              (castSec (0 - 2) (by decide) U (α' u01) - mulX0App (0 - 2) (by decide) U (α' u12) + mulX1App (0 - 2) (by decide) U (α' u02))) x hx =
            locVal (castSec (0 - 1) (by decide) U ((((K3 k).d (-2) (-1)).hom.app (op U) α) u0) +
              mulX0App (0 - 1) (by decide) U ((((K3 k).d (-2) (-1)).hom.app (op U) α) u2)) x hx
          simp only [locVal_add, locVal_sub, locVal_neg, locVal_castSec, locVal_mulX0App, locVal_mulX1App]
          have hd0 := K3_d_m2_m1_u0_val k U α x hx
          have hd2 := K3_d_m2_m1_u2_val k U α x hx
          have hsq := mk_sq_add_sq x
          erw [hd0, hd2, hsq]
          dsimp only [α']
          ring
        · apply twistedSections_ext; intro x hx
          have := x.isPrime
          change locVal (mulX0App (0 - 1) (by omega) U
              (castSec (0 - 2) (by decide) U (α' u01) - mulX0App (0 - 2) (by decide) U (α' u12) + mulX1App (0 - 2) (by decide) U (α' u02))) x hx =
            locVal (castSec (0 - 1) (by decide) U ((((K3 k).d (-2) (-1)).hom.app (op U) α) u1) +
              mulX1App (0 - 1) (by decide) U ((((K3 k).d (-2) (-1)).hom.app (op U) α) u2)) x hx
          simp only [locVal_add, locVal_sub, locVal_castSec, locVal_mulX0App, locVal_mulX1App]
          have hd1 := K3_d_m2_m1_u1_val k U α x hx
          have hd2 := K3_d_m2_m1_u2_val k U α x hx
          have hsq := mk_sq_add_sq x
          erw [hd1, hd2, hsq]
          dsimp only [α']
          ring
      · by_cases h3 : p = -3
        · subst h3
          have hq : q = -2 := by omega
          subst hq
          apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
          apply twistedSections_ext; intro x hx
          have := x.isPrime
          change 0 = locVal (castSec (0 - 2) (by decide) U ((((K3 k).d (-3) (-2)).hom.app (op U) α) u01) -
              mulX0App (0 - 2) (by decide) U ((((K3 k).d (-3) (-2)).hom.app (op U) α) u12) +
              mulX1App (0 - 2) (by decide) U ((((K3 k).d (-3) (-2)).hom.app (op U) α) u02)) x hx
          simp only [locVal_add, locVal_sub, locVal_castSec, locVal_mulX0App, locVal_mulX1App]
          have hd01 := K3_d_m3_m2_u01_val k U α x hx
          have hd12 := K3_d_m3_m2_u12_val k U α x hx
          have hd02 := K3_d_m3_m2_u02_val k U α x hx
          have hsq := mk_sq_add_sq x
          erw [hd01, hd12, hd02, hsq]
          ring
        · exact (K2Term_isZero_of_out k 0 q (by omega)).eq_of_tgt _ _

noncomputable def sndK3 (k : Type) [Field k] : K3 k ⟶ (K2 k (-2))⟦(1 : ℤ)⟧ where
  f := sndK3_f k
  comm' := fun p q hpq => by
    have hpq' : p + 1 = q := hpq
    by_cases h2 : p = -2
    · subst h2
      have hq : q = -1 := by omega
      subst hq
      have hd : ((K2 k (-2))⟦(1 : ℤ)⟧).d (-2) (-1) = - K2d_m1_0 k (-2) := by
        rw [CochainComplex.shiftFunctor_obj_d']
        change (-1 : ℤˣ) • K2d_m1_0 k (-2) = _
        rw [Units.neg_smul, one_smul]
      rw [hd]
      apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
      let α' : (s : { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) →
          twistedSections k 3 (- ∑ j ∈ s.1, (d3 j : ℤ)) U := α
      apply twistedSections_ext; intro x hx
      have := x.isPrime
      change locVal (- (mulX0App (-2) (by omega) U (castSec (-2 - 1) (by decide) U (α' u02)) +
          mulX1App (-2) (by omega) U (castSec (-2 - 1) (by decide) U (α' u12)))) x hx =
        locVal (- castSec (-2) (by decide) U ((((K3 k).d (-2) (-1)).hom.app (op U) α) u2)) x hx
      simp only [locVal_neg, locVal_add, locVal_castSec, locVal_mulX0App, locVal_mulX1App]
      have hd2 := K3_d_m2_m1_u2_val k U α x hx
      erw [hd2]
    · by_cases h3 : p = -3
      · subst h3
        have hq : q = -2 := by omega
        subst hq
        have hd : ((K2 k (-2))⟦(1 : ℤ)⟧).d (-3) (-2) = - K2d_m2_m1 k (-2) := by
          rw [CochainComplex.shiftFunctor_obj_d']
          change (-1 : ℤˣ) • K2d_m2_m1 k (-2) = _
          rw [Units.neg_smul, one_smul]
        rw [hd]
        apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
        let α' : (s : { s : Finset (Fin 3) // (s.card : ℤ) = -(-3 : ℤ) }) →
            twistedSections k 3 (- ∑ j ∈ s.1, (d3 j : ℤ)) U := α
        apply Prod.ext
        · apply twistedSections_ext; intro x hx
          have := x.isPrime
          change locVal (- (- mulX1App (-2 - 1) (by omega) U (- castSec (-2 - 2) (by decide) U (α' u012)))) x hx =
            locVal (castSec (-2 - 1) (by decide) U ((((K3 k).d (-3) (-2)).hom.app (op U) α) u02)) x hx
          simp only [locVal_neg, locVal_castSec, locVal_mulX1App]
          have hd02 := K3_d_m3_m2_u02_val k U α x hx
          erw [hd02]; dsimp only [α']; ring
        · apply twistedSections_ext; intro x hx
          have := x.isPrime
          change locVal (- (mulX0App (-2 - 1) (by omega) U (- castSec (-2 - 2) (by decide) U (α' u012)))) x hx =
            locVal (castSec (-2 - 1) (by decide) U ((((K3 k).d (-3) (-2)).hom.app (op U) α) u12)) x hx
          simp only [locVal_neg, locVal_castSec, locVal_mulX0App]
          have hd12 := K3_d_m3_m2_u12_val k U α x hx
          erw [hd12]; dsimp only [α']; ring
      · by_cases h4 : p = -4
        · subst h4
          exact (K3_isZero_of_out k (-4) (by omega)).eq_of_src _ _
        · exact (K2Term_isZero_of_out k (-2) (q + 1) (by omega)).eq_of_tgt _ _

/-! #### The 5 degreewise biproduct identities (completely elementary!) -/

lemma K3_split_inl_fst (k : Type) [Field k] (p : ℤ) :
    inlK3_f k p ≫ fstK3_f k p = 𝟙 ((K2 k 0).X p) := by
  cases p with
  | ofNat m =>
    cases m with
    | zero =>
      apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro w
      let w' : twistedSections k 3 0 U := w
      apply twistedSections_ext; intro x hx
      change locVal (castSec 0 (by decide) U (castSec (- ∑ j ∈ uEmpty.1, (d3 j : ℤ)) (by decide) U w')) x hx =
        locVal w' x hx
      simp only [locVal_castSec]
    | succ m => exact (isZero_zeroSheaf k _).eq_of_src _ _
  | negSucc m =>
    cases m with
    | zero =>
      apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
      let p' : twistedSections k 3 (0 - 1) U × twistedSections k 3 (0 - 1) U := p
      apply Prod.ext
      · apply twistedSections_ext; intro x hx
        have := x.isPrime
        change locVal (castSec (0 - 1) (by decide) U (inl1App k U p' u0) +
            mulX0App (0 - 1) (by decide) U (inl1App k U p' u2)) x hx = locVal p'.1 x hx
        simp only [locVal_add, locVal_castSec, locVal_mulX0App, locVal_inl1App_u0, locVal_inl1App_u2,
          mul_zero, add_zero]
      · apply twistedSections_ext; intro x hx
        have := x.isPrime
        change locVal (castSec (0 - 1) (by decide) U (inl1App k U p' u1) +
            mulX1App (0 - 1) (by decide) U (inl1App k U p' u2)) x hx = locVal p'.2 x hx
        simp only [locVal_add, locVal_castSec, locVal_mulX1App, locVal_inl1App_u1, locVal_inl1App_u2,
          mul_zero, add_zero]
    | succ m =>
      cases m with
      | zero =>
        apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
        let v' : twistedSections k 3 (0 - 2) U := v
        apply twistedSections_ext; intro x hx
        have := x.isPrime
        change locVal (castSec (0 - 2) (by decide) U (inl2App k U v' u01) -
            mulX0App (0 - 2) (by decide) U (inl2App k U v' u12) +
            mulX1App (0 - 2) (by decide) U (inl2App k U v' u02)) x hx = locVal v' x hx
        simp only [locVal_add, locVal_sub, locVal_castSec, locVal_mulX0App, locVal_mulX1App,
          locVal_inl2App_u01, locVal_inl2App_u02, locVal_inl2App_u12, mul_zero, sub_zero, add_zero]
      | succ m => exact (isZero_zeroSheaf k _).eq_of_src _ _

lemma K3_split_inl_snd (k : Type) [Field k] (p : ℤ) :
    inlK3_f k p ≫ sndK3_f k p = 0 := by
  cases p with
  | ofNat m => exact (isZero_zeroSheaf k _).eq_of_tgt _ _
  | negSucc m =>
    cases m with
    | zero =>
      apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
      let p' : twistedSections k 3 (0 - 1) U × twistedSections k 3 (0 - 1) U := p
      apply twistedSections_ext; intro x hx
      change locVal (- castSec (-2) (by decide) U (inl1App k U p' u2)) x hx = 0
      simp only [locVal_neg, locVal_castSec, locVal_inl1App_u2, neg_zero]
    | succ m =>
      cases m with
      | zero =>
        apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
        let v' : twistedSections k 3 (0 - 2) U := v
        apply Prod.ext
        · apply twistedSections_ext; intro x hx
          change locVal (castSec (-2 - 1) (by decide) U (inl2App k U v' u02)) x hx = 0
          simp only [locVal_castSec, locVal_inl2App_u02]
        · apply twistedSections_ext; intro x hx
          change locVal (castSec (-2 - 1) (by decide) U (inl2App k U v' u12)) x hx = 0
          simp only [locVal_castSec, locVal_inl2App_u12]
      | succ m => exact (isZero_zeroSheaf k _).eq_of_src _ _

lemma K3_split_inr_fst (k : Type) [Field k] (p : ℤ) :
    inrK3_f k p ≫ fstK3_f k p = 0 := by
  cases p with
  | ofNat m => exact (isZero_zeroSheaf k _).eq_of_src _ _
  | negSucc m =>
    cases m with
    | zero =>
      apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
      let r' : twistedSections k 3 (-2) U := r
      apply Prod.ext
      · apply twistedSections_ext; intro x hx
        have := x.isPrime
        change locVal (castSec (0 - 1) (by decide) U (inr1App k U r' u0) +
            mulX0App (0 - 1) (by decide) U (inr1App k U r' u2)) x hx = 0
        simp only [locVal_add, locVal_castSec, locVal_mulX0App, locVal_inr1App_u0, locVal_inr1App_u2]
        ring
      · apply twistedSections_ext; intro x hx
        have := x.isPrime
        change locVal (castSec (0 - 1) (by decide) U (inr1App k U r' u1) +
            mulX1App (0 - 1) (by decide) U (inr1App k U r' u2)) x hx = 0
        simp only [locVal_add, locVal_castSec, locVal_mulX1App, locVal_inr1App_u1, locVal_inr1App_u2]
        ring
    | succ m =>
      cases m with
      | zero =>
        apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
        let p' : twistedSections k 3 (-2 - 1) U × twistedSections k 3 (-2 - 1) U := p
        apply twistedSections_ext; intro x hx
        have := x.isPrime
        change locVal (castSec (0 - 2) (by decide) U (inr2App k U p' u01) -
            mulX0App (0 - 2) (by decide) U (inr2App k U p' u12) +
            mulX1App (0 - 2) (by decide) U (inr2App k U p' u02)) x hx = 0
        simp only [locVal_add, locVal_sub, locVal_castSec, locVal_mulX0App, locVal_mulX1App,
          locVal_inr2App_u01, locVal_inr2App_u02, locVal_inr2App_u12]
        ring
      | succ m => exact (isZero_zeroSheaf k _).eq_of_tgt _ _

lemma K3_split_inr_snd (k : Type) [Field k] (p : ℤ) :
    inrK3_f k p ≫ sndK3_f k p = 𝟙 (((K2 k (-2))⟦(1 : ℤ)⟧).X p) := by
  cases p with
  | ofNat m => exact (isZero_zeroSheaf k _).eq_of_src _ _
  | negSucc m =>
    cases m with
    | zero =>
      apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
      let r' : twistedSections k 3 (-2) U := r
      apply twistedSections_ext; intro x hx
      change locVal (- castSec (-2) (by decide) U (inr1App k U r' u2)) x hx = locVal r' x hx
      simp only [locVal_neg, locVal_castSec, locVal_inr1App_u2, neg_neg]
    | succ m =>
      cases m with
      | zero =>
        apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
        let p' : twistedSections k 3 (-2 - 1) U × twistedSections k 3 (-2 - 1) U := p
        apply Prod.ext
        · apply twistedSections_ext; intro x hx
          change locVal (castSec (-2 - 1) (by decide) U (inr2App k U p' u02)) x hx = locVal p'.1 x hx
          simp only [locVal_castSec, locVal_inr2App_u02]
        · apply twistedSections_ext; intro x hx
          change locVal (castSec (-2 - 1) (by decide) U (inr2App k U p' u12)) x hx = locVal p'.2 x hx
          simp only [locVal_castSec, locVal_inr2App_u12]
      | succ m =>
        cases m with
        | zero =>
          apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
          let r' : twistedSections k 3 (-2 - 2) U := r
          apply twistedSections_ext; intro x hx
          change locVal (- castSec (-2 - 2) (by decide) U
              (- castSec (- ∑ j ∈ u012.1, (d3 j : ℤ)) (by decide) U r')) x hx = locVal r' x hx
          simp only [locVal_neg, locVal_castSec, neg_neg]
        | succ m => exact (isZero_zeroSheaf k _).eq_of_src _ _

lemma K3_split_total (k : Type) [Field k] (p : ℤ) :
    fstK3_f k p ≫ inlK3_f k p + sndK3_f k p ≫ inrK3_f k p = 𝟙 ((K3 k).X p) := by
  cases p with
  | ofNat m =>
    cases m with
    | zero =>
      apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro α; funext u
      let α' : (s : { s : Finset (Fin 3) // (s.card : ℤ) = -(0 : ℤ) }) →
          twistedSections k 3 (- ∑ j ∈ s.1, (d3 j : ℤ)) U := α
      rw [fin3_card0 u]
      apply twistedSections_ext; intro x hx
      change locVal (castSec (- ∑ j ∈ uEmpty.1, (d3 j : ℤ)) (by decide) U
          (castSec 0 (by decide) U (α' uEmpty)) + 0) x hx = locVal (α' uEmpty) x hx
      simp only [locVal_castSec, add_zero]
    | succ m =>
      exact (K3_isZero_of_out k (Int.ofNat (m + 1)) (by simp only [Int.ofNat_eq_natCast]; omega)).eq_of_src _ _
  | negSucc m =>
    cases m with
    | zero =>
      apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro α; funext u
      let α' : (s : { s : Finset (Fin 3) // (s.card : ℤ) = -(-1 : ℤ) }) →
          twistedSections k 3 (- ∑ j ∈ s.1, (d3 j : ℤ)) U := α
      rcases fin3_card1 u with rfl | rfl | rfl
      · apply twistedSections_ext; intro x hx
        have := x.isPrime
        change locVal (inl1App k U
              (castSec (0 - 1) (by decide) U (α' u0) + mulX0App (0 - 1) (by decide) U (α' u2),
               castSec (0 - 1) (by decide) U (α' u1) + mulX1App (0 - 1) (by decide) U (α' u2)) u0 +
            inr1App k U (- castSec (-2) (by decide) U (α' u2)) u0) x hx = locVal (α' u0) x hx
        simp only [locVal_add, locVal_inl1App_u0, locVal_inr1App_u0, locVal_neg, locVal_castSec,
          locVal_mulX0App]; ring
      · apply twistedSections_ext; intro x hx
        have := x.isPrime
        change locVal (inl1App k U
              (castSec (0 - 1) (by decide) U (α' u0) + mulX0App (0 - 1) (by decide) U (α' u2),
               castSec (0 - 1) (by decide) U (α' u1) + mulX1App (0 - 1) (by decide) U (α' u2)) u1 +
            inr1App k U (- castSec (-2) (by decide) U (α' u2)) u1) x hx = locVal (α' u1) x hx
        simp only [locVal_add, locVal_inl1App_u1, locVal_inr1App_u1, locVal_neg, locVal_castSec,
          locVal_mulX1App]; ring
      · apply twistedSections_ext; intro x hx
        change locVal (inl1App k U
              (castSec (0 - 1) (by decide) U (α' u0) + mulX0App (0 - 1) (by decide) U (α' u2),
               castSec (0 - 1) (by decide) U (α' u1) + mulX1App (0 - 1) (by decide) U (α' u2)) u2 +
            inr1App k U (- castSec (-2) (by decide) U (α' u2)) u2) x hx = locVal (α' u2) x hx
        simp only [locVal_add, locVal_inl1App_u2, locVal_inr1App_u2, locVal_neg, locVal_castSec,
          zero_add, neg_neg]
    | succ m =>
      cases m with
      | zero =>
        apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro α; funext u
        let α' : (s : { s : Finset (Fin 3) // (s.card : ℤ) = -(-2 : ℤ) }) →
            twistedSections k 3 (- ∑ j ∈ s.1, (d3 j : ℤ)) U := α
        rcases fin3_card2 u with rfl | rfl | rfl
        · apply twistedSections_ext; intro x hx
          have := x.isPrime
          change locVal (inl2App k U
                (castSec (0 - 2) (by decide) U (α' u01) - mulX0App (0 - 2) (by decide) U (α' u12) +
                  mulX1App (0 - 2) (by decide) U (α' u02)) u01 +
              inr2App k U (castSec (-2 - 1) (by decide) U (α' u02),
                castSec (-2 - 1) (by decide) U (α' u12)) u01) x hx = locVal (α' u01) x hx
          simp only [locVal_add, locVal_sub, locVal_inl2App_u01, locVal_inr2App_u01,
            locVal_castSec, locVal_mulX0App, locVal_mulX1App]; ring
        · apply twistedSections_ext; intro x hx
          change locVal (inl2App k U
                (castSec (0 - 2) (by decide) U (α' u01) - mulX0App (0 - 2) (by decide) U (α' u12) +
                  mulX1App (0 - 2) (by decide) U (α' u02)) u02 +
              inr2App k U (castSec (-2 - 1) (by decide) U (α' u02),
                castSec (-2 - 1) (by decide) U (α' u12)) u02) x hx = locVal (α' u02) x hx
          simp only [locVal_add, locVal_inl2App_u02, locVal_inr2App_u02, locVal_castSec, zero_add]
        · apply twistedSections_ext; intro x hx
          change locVal (inl2App k U
                (castSec (0 - 2) (by decide) U (α' u01) - mulX0App (0 - 2) (by decide) U (α' u12) +
                  mulX1App (0 - 2) (by decide) U (α' u02)) u12 +
              inr2App k U (castSec (-2 - 1) (by decide) U (α' u02),
                castSec (-2 - 1) (by decide) U (α' u12)) u12) x hx = locVal (α' u12) x hx
          simp only [locVal_add, locVal_inl2App_u12, locVal_inr2App_u12, locVal_castSec, zero_add]
      | succ m =>
        cases m with
        | zero =>
          apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro α; funext u
          let α' : (s : { s : Finset (Fin 3) // (s.card : ℤ) = -(-3 : ℤ) }) →
              twistedSections k 3 (- ∑ j ∈ s.1, (d3 j : ℤ)) U := α
          rw [fin3_card3 u]
          apply twistedSections_ext; intro x hx
          change locVal (0 + - castSec (- ∑ j ∈ u012.1, (d3 j : ℤ)) (by decide) U
              (- castSec (-2 - 2) (by decide) U (α' u012))) x hx = locVal (α' u012) x hx
          simp only [locVal_neg, locVal_castSec, zero_add, neg_neg]
        | succ m =>
          exact (K3_isZero_of_out k (Int.negSucc (m + 3)) (by simp only [Int.negSucc_eq]; omega)).eq_of_src _ _

/-- `inlK3 : K2 k 0 ⟶ K3 k` is a chain map. -/
noncomputable def inlK3 (k : Type) [Field k] : K2 k 0 ⟶ K3 k where
  f := inlK3_f k
  comm' := fun p q _ => by
    have hpost : ∀ {A : SheafMod k (projSpace k 3).carrier} (φ ψ : A ⟶ (K3 k).X q),
        φ ≫ fstK3_f k q = ψ ≫ fstK3_f k q →
        φ ≫ sndK3_f k q = ψ ≫ sndK3_f k q → φ = ψ := by
      intro A φ ψ hf hs
      calc φ = φ ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = φ ≫ (fstK3_f k q ≫ inlK3_f k q + sndK3_f k q ≫ inrK3_f k q) := by rw [K3_split_total]
        _ = (φ ≫ fstK3_f k q) ≫ inlK3_f k q + (φ ≫ sndK3_f k q) ≫ inrK3_f k q := by
            rw [Preadditive.comp_add, Category.assoc, Category.assoc]
        _ = (ψ ≫ fstK3_f k q) ≫ inlK3_f k q + (ψ ≫ sndK3_f k q) ≫ inrK3_f k q := by rw [hf, hs]
        _ = ψ ≫ (fstK3_f k q ≫ inlK3_f k q + sndK3_f k q ≫ inrK3_f k q) := by
            rw [Preadditive.comp_add, Category.assoc, Category.assoc]
        _ = ψ := by rw [K3_split_total, Category.comp_id]
    apply hpost
    · change (inlK3_f k p ≫ (K3 k).d p q) ≫ (fstK3 k).f q =
        ((K2 k 0).d p q ≫ inlK3_f k q) ≫ (fstK3 k).f q
      rw [Category.assoc, Category.assoc, ← (fstK3 k).comm p q]
      change inlK3_f k p ≫ fstK3_f k p ≫ (K2 k 0).d p q =
        (K2 k 0).d p q ≫ inlK3_f k q ≫ fstK3_f k q
      rw [← Category.assoc, K3_split_inl_fst, Category.id_comp, K3_split_inl_fst, Category.comp_id]
    · change (inlK3_f k p ≫ (K3 k).d p q) ≫ (sndK3 k).f q =
        ((K2 k 0).d p q ≫ inlK3_f k q) ≫ (sndK3 k).f q
      rw [Category.assoc, Category.assoc, ← (sndK3 k).comm p q]
      change inlK3_f k p ≫ sndK3_f k p ≫ ((K2 k (-2))⟦(1 : ℤ)⟧).d p q =
        (K2 k 0).d p q ≫ inlK3_f k q ≫ sndK3_f k q
      rw [← Category.assoc, K3_split_inl_snd, zero_comp, K3_split_inl_snd, comp_zero]

/-- `inrK3 : (K2 k (-2))⟦1⟧ ⟶ K3 k` is a chain map. -/
noncomputable def inrK3 (k : Type) [Field k] : (K2 k (-2))⟦(1 : ℤ)⟧ ⟶ K3 k where
  f := inrK3_f k
  comm' := fun p q _ => by
    have hpost : ∀ {A : SheafMod k (projSpace k 3).carrier} (φ ψ : A ⟶ (K3 k).X q),
        φ ≫ fstK3_f k q = ψ ≫ fstK3_f k q →
        φ ≫ sndK3_f k q = ψ ≫ sndK3_f k q → φ = ψ := by
      intro A φ ψ hf hs
      calc φ = φ ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = φ ≫ (fstK3_f k q ≫ inlK3_f k q + sndK3_f k q ≫ inrK3_f k q) := by rw [K3_split_total]
        _ = (φ ≫ fstK3_f k q) ≫ inlK3_f k q + (φ ≫ sndK3_f k q) ≫ inrK3_f k q := by
            rw [Preadditive.comp_add, Category.assoc, Category.assoc]
        _ = (ψ ≫ fstK3_f k q) ≫ inlK3_f k q + (ψ ≫ sndK3_f k q) ≫ inrK3_f k q := by rw [hf, hs]
        _ = ψ ≫ (fstK3_f k q ≫ inlK3_f k q + sndK3_f k q ≫ inrK3_f k q) := by
            rw [Preadditive.comp_add, Category.assoc, Category.assoc]
        _ = ψ := by rw [K3_split_total, Category.comp_id]
    apply hpost
    · change (inrK3_f k p ≫ (K3 k).d p q) ≫ (fstK3 k).f q =
        (((K2 k (-2))⟦(1 : ℤ)⟧).d p q ≫ inrK3_f k q) ≫ (fstK3 k).f q
      rw [Category.assoc, Category.assoc, ← (fstK3 k).comm p q]
      change inrK3_f k p ≫ fstK3_f k p ≫ (K2 k 0).d p q =
        ((K2 k (-2))⟦(1 : ℤ)⟧).d p q ≫ inrK3_f k q ≫ fstK3_f k q
      rw [← Category.assoc, K3_split_inr_fst, zero_comp, K3_split_inr_fst, comp_zero]
    · change (inrK3_f k p ≫ (K3 k).d p q) ≫ (sndK3 k).f q =
        (((K2 k (-2))⟦(1 : ℤ)⟧).d p q ≫ inrK3_f k q) ≫ (sndK3 k).f q
      rw [Category.assoc, Category.assoc, ← (sndK3 k).comm p q]
      change inrK3_f k p ≫ sndK3_f k p ≫ ((K2 k (-2))⟦(1 : ℤ)⟧).d p q =
        ((K2 k (-2))⟦(1 : ℤ)⟧).d p q ≫ inrK3_f k q ≫ sndK3_f k q
      rw [← Category.assoc, K3_split_inr_snd, Category.id_comp, K3_split_inr_snd, Category.comp_id]

lemma inlK3_comp_fstK3 (k : Type) [Field k] : inlK3 k ≫ fstK3 k = 𝟙 (K2 k 0) := by
  ext p; exact K3_split_inl_fst k p

lemma inlK3_comp_sndK3 (k : Type) [Field k] : inlK3 k ≫ sndK3 k = 0 := by
  ext p; exact K3_split_inl_snd k p

lemma inrK3_comp_fstK3 (k : Type) [Field k] : inrK3 k ≫ fstK3 k = 0 := by
  ext p; exact K3_split_inr_fst k p

lemma inrK3_comp_sndK3 (k : Type) [Field k] : inrK3 k ≫ sndK3 k = 𝟙 ((K2 k (-2))⟦(1 : ℤ)⟧) := by
  ext p; exact K3_split_inr_snd k p

lemma fstK3_inlK3_add_sndK3_inrK3 (k : Type) [Field k] :
    fstK3 k ≫ inlK3 k + sndK3 k ≫ inrK3 k = 𝟙 (K3 k) := by
  ext p; exact K3_split_total k p


lemma projPoly_X0 (k : Type) [Field k] : projPoly k (MvPolynomial.X 0) = 0 := by simp [projPoly]
lemma projPoly_X1 (k : Type) [Field k] : projPoly k (MvPolynomial.X 1) = 0 := by simp [projPoly]
lemma projPoly_X2 (k : Type) [Field k] : projPoly k (MvPolynomial.X 2) = MvPolynomial.X 0 := by simp [projPoly]
lemma projPoly_X3 (k : Type) [Field k] : projPoly k (MvPolynomial.X 3) = MvPolynomial.X 1 := by simp [projPoly]
lemma inclPoly_X0 (k : Type) [Field k] : inclPoly k (MvPolynomial.X 0) = MvPolynomial.X 2 := by simp [inclPoly]
lemma inclPoly_X1 (k : Type) [Field k] : inclPoly k (MvPolynomial.X 1) = MvPolynomial.X 3 := by simp [inclPoly]

lemma sub_incl_proj_mem_span (k : Type) [Field k] (p : PolyRing k 3) :
    p - inclPoly k (projPoly k p) ∈
      Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (PolyRing k 3)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [projPoly, inclPoly]
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
    rw [map_mul, map_mul]
    fin_cases j
    · change p * MvPolynomial.X 0 - inclPoly k (projPoly k p) * inclPoly k (projPoly k (MvPolynomial.X 0)) ∈ _
      rw [projPoly_X0, map_zero, mul_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · change p * MvPolynomial.X 1 - inclPoly k (projPoly k p) * inclPoly k (projPoly k (MvPolynomial.X 1)) ∈ _
      rw [projPoly_X1, map_zero, mul_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · change p * MvPolynomial.X 2 - inclPoly k (projPoly k p) * inclPoly k (projPoly k (MvPolynomial.X 2)) ∈ _
      rw [projPoly_X2, inclPoly_X0, ← sub_mul]
      exact Ideal.mul_mem_right _ _ hp
    · change p * MvPolynomial.X 3 - inclPoly k (projPoly k p) * inclPoly k (projPoly k (MvPolynomial.X 3)) ∈ _
      rw [projPoly_X3, inclPoly_X1, ← sub_mul]
      exact Ideal.mul_mem_right _ _ hp


/-! ### Part 4: Closed immersion `j : ℙ¹ ⟶ ℙ³`, pushforward `Q`, and `QuasiIso (π k t)` -/

lemma projPoly_decompose (k : Type) [Field k] (p : PolyRing k 3) (r : ℕ) :
    (DirectSum.decompose (polyGrading k 1) (projPoly k p) r : PolyRing k 1) =
      projPoly k (DirectSum.decompose (polyGrading k 3) p r : PolyRing k 3) := by
  classical
  change (DirectSum.decomposeAddEquiv (polyGrading k 1) (projPoly k p) r : PolyRing k 1) = _
  conv_lhs => rw [← DirectSum.sum_support_decompose (polyGrading k 3) p]
  rw [map_sum, map_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  by_cases hr : r ∈ (DirectSum.decompose (polyGrading k 3) p).support
  · rw [Finset.sum_eq_single r]
    · exact DirectSum.decompose_of_mem_same (polyGrading k 1)
        (projPoly_isHomogeneous (DirectSum.decompose (polyGrading k 3) p r).2)
    · intro i _ hir
      change (DirectSum.decompose (polyGrading k 1)
        (projPoly k (DirectSum.decompose (polyGrading k 3) p i : PolyRing k 3)) r : PolyRing k 1) = 0
      rw [DirectSum.decompose_of_mem_ne (polyGrading k 1)
          (projPoly_isHomogeneous (DirectSum.decompose (polyGrading k 3) p i).2) hir]
    · intro hnr; exact absurd hr hnr
  · have h0 : DirectSum.decompose (polyGrading k 3) p r = 0 := by
      by_contra hne; exact hr (DFinsupp.mem_support_iff.mpr hne)
    rw [h0, ZeroMemClass.coe_zero, map_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hir : i ≠ r := fun h => hr (h ▸ hi)
    change (DirectSum.decompose (polyGrading k 1)
      (projPoly k (DirectSum.decompose (polyGrading k 3) p i : PolyRing k 3)) r : PolyRing k 1) = 0
    rw [DirectSum.decompose_of_mem_ne (polyGrading k 1)
        (projPoly_isHomogeneous (DirectSum.decompose (polyGrading k 3) p i).2) hir]

lemma inclPoly_decompose (k : Type) [Field k] (p : PolyRing k 1) (r : ℕ) :
    (DirectSum.decompose (polyGrading k 3) (inclPoly k p) r : PolyRing k 3) =
      inclPoly k (DirectSum.decompose (polyGrading k 1) p r : PolyRing k 1) := by
  classical
  change (DirectSum.decomposeAddEquiv (polyGrading k 3) (inclPoly k p) r : PolyRing k 3) = _
  conv_lhs => rw [← DirectSum.sum_support_decompose (polyGrading k 1) p]
  rw [map_sum, map_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  by_cases hr : r ∈ (DirectSum.decompose (polyGrading k 1) p).support
  · rw [Finset.sum_eq_single r]
    · exact DirectSum.decompose_of_mem_same (polyGrading k 3)
        (inclPoly_isHomogeneous (DirectSum.decompose (polyGrading k 1) p r).2)
    · intro i _ hir
      change (DirectSum.decompose (polyGrading k 3)
        (inclPoly k (DirectSum.decompose (polyGrading k 1) p i : PolyRing k 1)) r : PolyRing k 3) = 0
      rw [DirectSum.decompose_of_mem_ne (polyGrading k 3)
          (inclPoly_isHomogeneous (DirectSum.decompose (polyGrading k 1) p i).2) hir]
    · intro hnr; exact absurd hr hnr
  · have h0 : DirectSum.decompose (polyGrading k 1) p r = 0 := by
      by_contra hne; exact hr (DFinsupp.mem_support_iff.mpr hne)
    rw [h0, ZeroMemClass.coe_zero, map_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hir : i ≠ r := fun h => hr (h ▸ hi)
    change (DirectSum.decompose (polyGrading k 3)
      (inclPoly k (DirectSum.decompose (polyGrading k 1) p i : PolyRing k 1)) r : PolyRing k 3) = 0
    rw [DirectSum.decompose_of_mem_ne (polyGrading k 3)
        (inclPoly_isHomogeneous (DirectSum.decompose (polyGrading k 1) p i).2) hir]

/-- The underlying map `j : ℙ¹_k → ℙ³_k` induced by `projPoly : k[x₀,x₁,x₂,x₃] → k[y₀,y₁]`. -/
noncomputable def jFun (k : Type) [Field k] (y : ProjectiveSpectrum (polyGrading k 1)) :
    ProjectiveSpectrum (polyGrading k 3) where
  asHomogeneousIdeal :=
    ⟨Ideal.comap (projPoly k) y.asHomogeneousIdeal.toIdeal, fun r p hp => by
      change projPoly k (DirectSum.decompose (polyGrading k 3) p r : PolyRing k 3) ∈
        y.asHomogeneousIdeal.toIdeal
      rw [← projPoly_decompose]
      exact y.asHomogeneousIdeal.is_homogeneous' r hp⟩
  isPrime := y.isPrime.comap (projPoly k)
  not_irrelevant_le := by
    intro hle
    apply y.not_irrelevant_le
    intro q hq
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hq
    have hq3 : inclPoly k q ∈ HomogeneousIdeal.irrelevant (polyGrading k 3) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      change (DirectSum.decompose (polyGrading k 3) (inclPoly k q) 0 : PolyRing k 3) = 0
      rw [inclPoly_decompose]
      have hq0 : (DirectSum.decompose (polyGrading k 1) q 0 : PolyRing k 1) = 0 := by
        simpa [GradedRing.proj_apply] using hq
      rw [hq0, map_zero]
    have hmem : projPoly k (inclPoly k q) ∈ y.asHomogeneousIdeal.toIdeal := hle hq3
    rwa [projPoly_comp_inclPoly] at hmem

lemma jFun_mem_iff (k : Type) [Field k] (y : ProjectiveSpectrum (polyGrading k 1)) (p : PolyRing k 3) :
    p ∈ (jFun k y).asHomogeneousIdeal ↔ projPoly k p ∈ y.asHomogeneousIdeal :=
  Iff.rfl

lemma jFun_preimage_basicOpen (k : Type) [Field k] (g : PolyRing k 3) :
    jFun k ⁻¹' (ProjectiveSpectrum.basicOpen (polyGrading k 3) g : Set _) =
      (ProjectiveSpectrum.basicOpen (polyGrading k 1) (projPoly k g) : Set _) :=
  rfl

lemma continuous_jFun (k : Type) [Field k] : Continuous (jFun k) := by
  rw [continuous_def]
  intro s hs
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  have hbasis := ProjectiveSpectrum.isTopologicalBasis_basic_opens (polyGrading k 3)
  obtain ⟨U, ⟨g, rfl⟩, hyU, hUs⟩ := hbasis.isOpen_iff.mp hs (jFun k y) hy
  refine ⟨(ProjectiveSpectrum.basicOpen (polyGrading k 1) (projPoly k g) : Set _), ?_,
    (ProjectiveSpectrum.basicOpen (polyGrading k 1) (projPoly k g)).isOpen, hyU⟩
  rw [← jFun_preimage_basicOpen]
  exact Set.preimage_mono hUs

/-- The closed immersion `j : ℙ¹_k ⟶ ℙ³_k` on underlying topological spaces. -/
noncomputable def j (k : Type) [Field k] :
    (projSpace k 1).carrier ⟶ (projSpace k 3).carrier :=
  TopCat.ofHom ⟨jFun k, continuous_jFun k⟩

lemma isInducing_jFun (k : Type) [Field k] : Topology.IsInducing (jFun k) := by
  rw [Topology.isInducing_iff]
  apply TopologicalSpace.ext_iff.mpr
  intro s
  constructor
  · intro hs
    have hbasis := ProjectiveSpectrum.isTopologicalBasis_basic_opens (polyGrading k 1)
    have hex : ∀ y : s, ∃ g : PolyRing k 1,
        y.1 ∈ (ProjectiveSpectrum.basicOpen (polyGrading k 1) g : Set _) ∧
        (ProjectiveSpectrum.basicOpen (polyGrading k 1) g : Set _) ⊆ s := by
      intro y
      obtain ⟨U, ⟨g, rfl⟩, hyU, hUs⟩ := hbasis.isOpen_iff.mp hs y.1 y.2
      exact ⟨g, hyU, hUs⟩
    choose g hgmem hgsub using hex
    have hopen : IsOpen (⋃ y : s, (ProjectiveSpectrum.basicOpen (polyGrading k 3) (inclPoly k (g y)) : Set (ProjectiveSpectrum (polyGrading k 3)))) :=
      isOpen_iUnion (fun y => (ProjectiveSpectrum.basicOpen (polyGrading k 3) (inclPoly k (g y))).isOpen)
    refine ⟨_, hopen, ?_⟩
    rw [Set.preimage_iUnion]
    ext z
    simp only [Set.mem_iUnion, jFun_preimage_basicOpen, projPoly_comp_inclPoly]
    exact ⟨fun ⟨y, hy⟩ => hgsub y hy, fun hz => ⟨⟨z, hz⟩, hgmem ⟨z, hz⟩⟩⟩
  · rintro ⟨t, ht, rfl⟩
    exact (continuous_jFun k).isOpen_preimage t ht

lemma mem_range_jFun_iff (k : Type) [Field k] (x : ProjectiveSpectrum (polyGrading k 3)) :
    x ∈ Set.range (jFun k) ↔
      (MvPolynomial.X 0 : PolyRing k 3) ∈ x.asHomogeneousIdeal ∧
      (MvPolynomial.X 1 : PolyRing k 3) ∈ x.asHomogeneousIdeal := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨by rw [jFun_mem_iff, projPoly_X0]; exact Ideal.zero_mem _,
           by rw [jFun_mem_iff, projPoly_X1]; exact Ideal.zero_mem _⟩
  · rintro ⟨hx0, hx1⟩
    have hspan : Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (PolyRing k 3)) ≤
        x.asHomogeneousIdeal.toIdeal := by
      rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact hx0
      · exact hx1
    let y : ProjectiveSpectrum (polyGrading k 1) :=
      { asHomogeneousIdeal :=
          ⟨Ideal.comap (inclPoly k) x.asHomogeneousIdeal.toIdeal, fun r q hq => by
            change inclPoly k (DirectSum.decompose (polyGrading k 1) q r : PolyRing k 1) ∈
              x.asHomogeneousIdeal.toIdeal
            rw [← inclPoly_decompose]
            exact x.asHomogeneousIdeal.is_homogeneous' r hq⟩
        isPrime := x.isPrime.comap (inclPoly k)
        not_irrelevant_le := by
          intro hle
          apply x.not_irrelevant_le
          intro p hp
          rw [HomogeneousIdeal.mem_irrelevant_iff] at hp
          have hp1 : projPoly k p ∈ HomogeneousIdeal.irrelevant (polyGrading k 1) := by
            rw [HomogeneousIdeal.mem_irrelevant_iff]
            change (DirectSum.decompose (polyGrading k 1) (projPoly k p) 0 : PolyRing k 1) = 0
            rw [projPoly_decompose]
            have hp0 : (DirectSum.decompose (polyGrading k 3) p 0 : PolyRing k 3) = 0 := by
              simpa [GradedRing.proj_apply] using hp
            rw [hp0, map_zero]
          have hincl : inclPoly k (projPoly k p) ∈ x.asHomogeneousIdeal.toIdeal := hle hp1
          have hsub : p - inclPoly k (projPoly k p) ∈ x.asHomogeneousIdeal.toIdeal :=
            hspan (sub_incl_proj_mem_span k p)
          have := Ideal.add_mem _ hsub hincl
          simpa using this }
    refine ⟨y, ?_⟩
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.ext
    ext p
    change inclPoly k (projPoly k p) ∈ x.asHomogeneousIdeal.toIdeal ↔ p ∈ x.asHomogeneousIdeal.toIdeal
    have hsub : p - inclPoly k (projPoly k p) ∈ x.asHomogeneousIdeal.toIdeal :=
      hspan (sub_incl_proj_mem_span k p)
    constructor
    · intro h; simpa using Ideal.add_mem _ hsub h
    · intro h; simpa using Ideal.sub_mem _ h hsub

/-! #### Localization map `projLocMap`, pushforward `Q k t`, and augmentation `π k t` -/

noncomputable def projLocMap (k : Type) [Field k] (y : ProjectiveSpectrum (polyGrading k 1)) :
    @Localization.AtPrime (PolyRing k 3) _ (jFun k y).asHomogeneousIdeal.toIdeal (jFun k y).isPrime →+*
    @Localization.AtPrime (PolyRing k 1) _ y.asHomogeneousIdeal.toIdeal y.isPrime :=
  letI := (jFun k y).isPrime
  letI := y.isPrime
  IsLocalization.map (Localization.AtPrime y.asHomogeneousIdeal.toIdeal) (projPoly k)
    (show (jFun k y).asHomogeneousIdeal.toIdeal.primeCompl ≤
      y.asHomogeneousIdeal.toIdeal.primeCompl.comap (projPoly k) from fun _ hs => hs)

lemma projLocMap_mk (k : Type) [Field k] (y : ProjectiveSpectrum (polyGrading k 1))
    (r : PolyRing k 3) (s : (jFun k y).asHomogeneousIdeal.toIdeal.primeCompl) :
    have := (jFun k y).isPrime
    have := y.isPrime
    projLocMap k y (Localization.mk r s) =
      Localization.mk (projPoly k r) ⟨projPoly k s.1, s.2⟩ := by
  have := (jFun k y).isPrime
  have := y.isPrime
  dsimp only [projLocMap]
  rw [Localization.mk_eq_mk', IsLocalization.map_mk', ← Localization.mk_eq_mk']

lemma projLocMap_smul (k : Type) [Field k] (y : ProjectiveSpectrum (polyGrading k 1))
    (c : k) (z : @Localization.AtPrime (PolyRing k 3) _ (jFun k y).asHomogeneousIdeal.toIdeal (jFun k y).isPrime) :
    have := (jFun k y).isPrime
    have := y.isPrime
    projLocMap k y (c • z) = c • projLocMap k y z := by
  have := (jFun k y).isPrime
  have := y.isPrime
  induction z using Localization.induction_on with
  | H p =>
    rcases p with ⟨r, s⟩
    rw [Localization.smul_mk, projLocMap_mk, projLocMap_mk, Localization.smul_mk]
    congr 1
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    simp [projPoly, MvPolynomial.algebraMap_eq]

lemma projLocMap_mem_twistedStalk (k : Type) [Field k] (t : ℤ)
    (y : ProjectiveSpectrum (polyGrading k 1))
    (z : twistedStalk k 3 t (jFun k y)) :
    have := y.isPrime
    projLocMap k y z.1 ∈ twistedStalk k 1 t y := by
  have := (jFun k y).isPrime
  have := y.isPrime
  rcases z.2 with ⟨a, b, r, s, hs, hab, hq⟩
  refine ⟨a, b, ⟨projPoly k r.1, projPoly_isHomogeneous r.2⟩,
    ⟨projPoly k s.1, projPoly_isHomogeneous s.2⟩, hs, hab, ?_⟩
  rw [hq, projLocMap_mk]

/-- The pushforward sheaf `Q k t = j_* 𝒪_{ℙ¹}(t)` on `ℙ³_k`. -/
noncomputable abbrev Q (k : Type) [Field k] (t : ℤ) : SheafMod k (projSpace k 3).carrier :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} k) (j k)).obj (twistingSheaf k 1 t)

/-- Augmentation `π₀ : 𝒪_{ℙ³}(t) ⟶ j_* 𝒪_{ℙ¹}(t)`. -/
noncomputable def π0 (k : Type) [Field k] (t : ℤ) :
    twistingSheaf k 3 t ⟶ Q k t :=
  ⟨{ app := fun U => ModuleCat.ofHom
      { toFun := fun s =>
          ⟨fun y => ⟨projLocMap k y.1 (s.1 ⟨jFun k y.1, y.2⟩).1,
              projLocMap_mem_twistedStalk k t y.1 (s.1 ⟨jFun k y.1, y.2⟩)⟩,
           by
            intro ⟨y, hyU⟩
            rcases s.2 ⟨jFun k y, hyU⟩ with ⟨V, hjV, hVU, a, b, r, q, hq, hab, eqV⟩
            refine ⟨(Opens.map (j k)).obj V, hjV, (Opens.map (j k)).map hVU,
              a, b, ⟨projPoly k r.1, projPoly_isHomogeneous r.2⟩,
              ⟨projPoly k q.1, projPoly_isHomogeneous q.2⟩,
              fun z => hq ⟨jFun k z.1, z.2⟩, hab, ?_⟩
            intro ⟨z, hzV⟩
            let z' : ProjectiveSpectrum (polyGrading k 1) := z
            have ez : (s.1 ⟨jFun k z', hVU.le hzV⟩).1 =
                Localization.mk r.1 ⟨q.1, hq ⟨jFun k z', hzV⟩⟩ := eqV ⟨jFun k z', hzV⟩
            change projLocMap k z' (s.1 ⟨jFun k z', hVU.le hzV⟩).1 = _
            rw [ez, projLocMap_mk]⟩
        map_add' := fun a b => by
          apply Subtype.ext; funext y; apply Subtype.ext; exact map_add (projLocMap k y.1) _ _
        map_smul' := fun c a => by
          apply Subtype.ext; funext y; apply Subtype.ext; exact projLocMap_smul k y.1 c _ }
     naturality := fun _ _ _ => rfl }⟩

lemma K2d_m1_0_comp_π0 (k : Type) [Field k] (t : ℤ) :
    K2d_m1_0 k t ≫ π0 k t = 0 := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U; obtain ⟨U⟩ := U
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
  apply twistedSections_ext; intro y hy
  have := (jFun k y).isPrime
  have := y.isPrime
  change projLocMap k y (Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 * locVal p.1 (jFun k y) hy +
      Localization.mk (MvPolynomial.X 1 : PolyRing k 3) 1 * locVal p.2 (jFun k y) hy) = 0
  rw [map_add, map_mul, map_mul, projLocMap_mk, projLocMap_mk, projPoly_X0, projPoly_X1,
    Localization.mk_zero, zero_mul, zero_mul, add_zero]

/-- The augmentation chain map `π : K^•(x₀, x₁)(t) ⟶ (j_* 𝒪_{ℙ¹}(t))[0]`. -/
noncomputable def π (k : Type) [Field k] (t : ℤ) :
    K2 k t ⟶ (HomologicalComplex.single (SheafMod k (projSpace k 3).carrier) (ComplexShape.up ℤ) 0).obj (Q k t) :=
  HomologicalComplex.mkHomToSingle (π0 k t) (fun p hp => by
    have hp' : p = -1 := by
      have : p + 1 = 0 := hp
      omega
    subst hp'
    exact K2d_m1_0_comp_π0 k t)

/-! #### Explicit stalk identifications for `𝒪_{ℙⁿ}(t)`, `pairTwistingSheaf`, and `Q` -/

lemma eq_zero_of_mk_eq_zero {k : Type} [Field k] {n : ℕ}
    (x : ProjectiveSpectrum (polyGrading k n)) (r : PolyRing k n)
    (s : x.asHomogeneousIdeal.toIdeal.primeCompl)
    (h : @Localization.mk (PolyRing k n) _ x.asHomogeneousIdeal.toIdeal.primeCompl r s = 0) :
    r = 0 := by
  have := x.isPrime
  rw [← Localization.mk_zero s, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h
  obtain ⟨c, hc⟩ := h
  simp only [mul_zero] at hc
  have hc0 : c.1 ≠ 0 := fun h0 => c.2 (h0 ▸ Ideal.zero_mem _)
  have hs0 : s.1 ≠ 0 := fun h0 => s.2 (h0 ▸ Ideal.zero_mem _)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hc0)).resolve_left hs0

lemma weight_one_eq_sum {m : ℕ} (d : Fin m →₀ ℕ) :
    Finsupp.weight (1 : Fin m → ℕ) d = ∑ v : Fin m, d v := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype]

lemma moduleCat_isIso_of_bijective {k : Type} [Field k] {A B : ModuleCat.{0} k}
    (φ : A ⟶ B) (h : Function.Bijective φ) : IsIso φ := by
  have : Mono φ := (ModuleCat.mono_iff_injective φ).mpr h.1
  have : Epi φ := (ModuleCat.epi_iff_surjective φ).mpr h.2
  exact isIso_of_mono_of_epi φ

lemma moduleCat_bijective_of_isIso {k : Type} [Field k] {A B : ModuleCat.{0} k}
    (φ : A ⟶ B) [IsIso φ] : Function.Bijective φ :=
  ⟨(ModuleCat.mono_iff_injective φ).mp inferInstance,
   (ModuleCat.epi_iff_surjective φ).mp inferInstance⟩

/-- Explicit coercion to `ProjectiveSpectrum` for `implicit`-transparency-safe stalk rewrites. -/
def toSpec {k : Type} [Field k] {n : ℕ} (x : (projSpace k n).carrier) :
    ProjectiveSpectrum (polyGrading k n) := x

/-- Evaluate a section of `𝒪(t)` at a point `x ∈ U`, typed in `twistedStalk k n t (toSpec x)`. -/
def evalTwisted {k : Type} [Field k] {n : ℕ} {t : ℤ} {U : Opens (projSpace k n).carrier}
    (s : twistedSections k n t U) (x : (projSpace k n).carrier) (hx : x ∈ U) :
    twistedStalk k n t (toSpec x) :=
  s.1 ⟨x, hx⟩

/-- Canonical evaluation map from the categorical stalk of `𝒪_{ℙⁿ}(t)` at `x` to `twistedStalk k n t (toSpec x)`. -/
noncomputable def stalkToTwisted (k : Type) [Field k] (n : ℕ) (t : ℤ)
    (x : (projSpace k n).carrier) :
    (twistingSheaf k n t).presheaf.stalk x ⟶ ModuleCat.of k (twistedStalk k n t (toSpec x)) :=
  colimit.desc _
    { pt := ModuleCat.of k (twistedStalk k n t (toSpec x))
      ι :=
        { app := fun U => ModuleCat.ofHom
            { toFun := fun (s : twistedSections k n t U.unop.1) => evalTwisted s x U.unop.2
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          naturality := fun _ _ _ => rfl } }

@[simp] lemma germ_stalkToTwisted (k : Type) [Field k] (n : ℕ) (t : ℤ)
    (x : (projSpace k n).carrier) (U : Opens (projSpace k n).carrier) (hx : x ∈ U)
    (s : twistedSections k n t U) :
    stalkToTwisted k n t x ((twistingSheaf k n t).presheaf.germ U x hx s) = evalTwisted s x hx := by
  have h := colimit.ι_desc
    ({ pt := ModuleCat.of k (twistedStalk k n t (toSpec x))
       ι :=
         { app := fun W => ModuleCat.ofHom
             { toFun := fun (s : twistedSections k n t W.unop.1) => evalTwisted s x W.unop.2
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }
           naturality := fun _ _ _ => rfl } } :
      Cocone ((OpenNhds.inclusion x).op ⋙ (twistingSheaf k n t).presheaf))
    (op ⟨U, hx⟩)
  exact ConcreteCategory.congr_hom h s

lemma isIso_stalkToTwisted (k : Type) [Field k] (n : ℕ) (t : ℤ)
    (x : (projSpace k n).carrier) :
    IsIso (stalkToTwisted k n t x) := by
  apply moduleCat_isIso_of_bijective
  constructor
  · intro a b hab
    have hsub : stalkToTwisted k n t x (a - b) = 0 := by rw [map_sub, hab, sub_self]
    suffices h0 : a - b = 0 from sub_eq_zero.mp h0
    obtain ⟨U, hxU, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (twistingSheaf k n t).presheaf (a - b)
    rw [← hs] at hsub ⊢
    let s' : twistedSections k n t U := s
    have hsub' : evalTwisted s' x hxU = 0 := by
      have hg := germ_stalkToTwisted k n t x U hxU s'
      rw [← hg]; exact hsub
    rcases s'.2 ⟨x, hxU⟩ with ⟨V, hxV, hVU, a₁, b₁, r, q, hq, hab₁, eqV⟩
    have hzero : r.1 = 0 := by
      have ex : (evalTwisted s' x hxU).1 = Localization.mk r.1 ⟨q.1, hq ⟨x, hxV⟩⟩ := eqV ⟨x, hxV⟩
      have h0' : (evalTwisted s' x hxU).1 = 0 := congr_arg Subtype.val hsub'
      rw [h0'] at ex
      exact eq_zero_of_mk_eq_zero (toSpec x) r.1 ⟨q.1, hq ⟨x, hxV⟩⟩ ex.symm
    have hres0 : (twistingSheaf k n t).presheaf.map hVU.op s = 0 := by
      apply twistedSections_ext; intro z hz
      have := z.isPrime
      let z' : (projSpace k n).carrier := z
      have h1 := eqV ⟨z', hz⟩
      dsimp only at h1
      rw [hzero, Localization.mk_zero] at h1
      exact h1
    rw [← TopCat.Presheaf.germ_res_apply (twistingSheaf k n t).presheaf hVU x hxV s, hres0, map_zero]
  · intro q
    rcases q.2 with ⟨a, b, r, s, hs, hab, hq⟩
    let U : Opens (projSpace k n).carrier := ProjectiveSpectrum.basicOpen (polyGrading k n) s.1
    have hxU : x ∈ U := hs
    let sec : twistedSections k n t U :=
      ⟨fun z => ⟨Localization.mk r.1 ⟨s.1, z.2⟩, ⟨a, b, r, s, z.2, hab, rfl⟩⟩,
       fun z => ⟨U, z.2, 𝟙 U, a, b, r, s, fun w => w.2, hab, fun _ => rfl⟩⟩
    refine ⟨(twistingSheaf k n t).presheaf.germ U x hxU sec, ?_⟩
    rw [germ_stalkToTwisted]
    exact Subtype.ext hq.symm

/-- Canonical evaluation map from the stalk of `pairTwistingSheaf k t` at `x` to the product of stalks. -/
noncomputable def stalkPairToProd (k : Type) [Field k] (t : ℤ)
    (x : (projSpace k 3).carrier) :
    (pairTwistingSheaf k t).presheaf.stalk x ⟶
      ModuleCat.of k (twistedStalk k 3 (t - 1) (toSpec x) × twistedStalk k 3 (t - 1) (toSpec x)) :=
  colimit.desc _
    { pt := ModuleCat.of k (twistedStalk k 3 (t - 1) (toSpec x) × twistedStalk k 3 (t - 1) (toSpec x))
      ι :=
        { app := fun U => ModuleCat.ofHom
            { toFun := fun (p : twistedSections k 3 (t - 1) U.unop.1 × twistedSections k 3 (t - 1) U.unop.1) =>
                (evalTwisted p.1 x U.unop.2, evalTwisted p.2 x U.unop.2)
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          naturality := fun _ _ _ => rfl } }

@[simp] lemma germ_stalkPairToProd (k : Type) [Field k] (t : ℤ)
    (x : (projSpace k 3).carrier) (U : Opens (projSpace k 3).carrier) (hx : x ∈ U)
    (p : twistedSections k 3 (t - 1) U × twistedSections k 3 (t - 1) U) :
    stalkPairToProd k t x ((pairTwistingSheaf k t).presheaf.germ U x hx p) =
      (evalTwisted p.1 x hx, evalTwisted p.2 x hx) := by
  have h := colimit.ι_desc
    ({ pt := ModuleCat.of k (twistedStalk k 3 (t - 1) (toSpec x) × twistedStalk k 3 (t - 1) (toSpec x))
       ι :=
         { app := fun W => ModuleCat.ofHom
             { toFun := fun (p : twistedSections k 3 (t - 1) W.unop.1 × twistedSections k 3 (t - 1) W.unop.1) =>
                 (evalTwisted p.1 x W.unop.2, evalTwisted p.2 x W.unop.2)
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }
           naturality := fun _ _ _ => rfl } } :
      Cocone ((OpenNhds.inclusion x).op ⋙ (pairTwistingSheaf k t).presheaf))
    (op ⟨U, hx⟩)
  exact ConcreteCategory.congr_hom h p

lemma isIso_stalkPairToProd (k : Type) [Field k] (t : ℤ)
    (x : (projSpace k 3).carrier) :
    IsIso (stalkPairToProd k t x) := by
  apply moduleCat_isIso_of_bijective
  constructor
  · intro a b hab
    have hsub : stalkPairToProd k t x (a - b) = 0 := by
      rw [map_sub, hab]; exact sub_self (stalkPairToProd k t x b)
    suffices h0 : a - b = 0 from sub_eq_zero.mp h0
    obtain ⟨U, hxU, p, hp⟩ := TopCat.Presheaf.exists_germ_eq (pairTwistingSheaf k t).presheaf (a - b)
    rw [← hp] at hsub ⊢
    let p' : twistedSections k 3 (t - 1) U × twistedSections k 3 (t - 1) U := p
    have hsub' : (evalTwisted p'.1 x hxU, evalTwisted p'.2 x hxU) = 0 := by
      have hg := germ_stalkPairToProd k t x U hxU p'
      rw [← hg]; exact hsub
    have hsub1 : (evalTwisted p'.1 x hxU).1 = 0 := congr_arg (fun z => z.1.1) hsub'
    have hsub2 : (evalTwisted p'.2 x hxU).1 = 0 := congr_arg (fun z => z.2.1) hsub'
    rcases p'.1.2 ⟨x, hxU⟩ with ⟨V₁, hxV₁, hV₁U, a₁, b₁, r₁, q₁, hq₁, hab₁, eqV₁⟩
    rcases p'.2.2 ⟨x, hxU⟩ with ⟨V₂, hxV₂, hV₂U, a₂, b₂, r₂, q₂, hq₂, hab₂, eqV₂⟩
    have hr1 : r₁.1 = 0 := by
      have ex : (evalTwisted p'.1 x hxU).1 = Localization.mk r₁.1 ⟨q₁.1, hq₁ ⟨x, hxV₁⟩⟩ := eqV₁ ⟨x, hxV₁⟩
      rw [hsub1] at ex
      exact eq_zero_of_mk_eq_zero (toSpec x) r₁.1 ⟨q₁.1, hq₁ ⟨x, hxV₁⟩⟩ ex.symm
    have hr2 : r₂.1 = 0 := by
      have ex : (evalTwisted p'.2 x hxU).1 = Localization.mk r₂.1 ⟨q₂.1, hq₂ ⟨x, hxV₂⟩⟩ := eqV₂ ⟨x, hxV₂⟩
      rw [hsub2] at ex
      exact eq_zero_of_mk_eq_zero (toSpec x) r₂.1 ⟨q₂.1, hq₂ ⟨x, hxV₂⟩⟩ ex.symm
    let V := V₁ ⊓ V₂
    have hxV : x ∈ V := ⟨hxV₁, hxV₂⟩
    have hVU : V ⟶ U := Opens.infLELeft V₁ V₂ ≫ hV₁U
    have hres0 : (pairTwistingSheaf k t).presheaf.map hVU.op p = 0 := by
      apply Prod.ext
      · apply twistedSections_ext; intro z hz
        have := z.isPrime
        let z' : (projSpace k 3).carrier := z
        have h1 := eqV₁ ⟨z', hz.1⟩
        dsimp only at h1
        rw [hr1, Localization.mk_zero] at h1
        exact h1
      · apply twistedSections_ext; intro z hz
        have := z.isPrime
        let z' : (projSpace k 3).carrier := z
        have h2 := eqV₂ ⟨z', hz.2⟩
        dsimp only at h2
        rw [hr2, Localization.mk_zero] at h2
        exact h2
    rw [← TopCat.Presheaf.germ_res_apply (pairTwistingSheaf k t).presheaf hVU x hxV p, hres0, map_zero]
  · rintro ⟨q₁, q₂⟩
    rcases q₁.2 with ⟨a₁, b₁, r₁, s₁, hs₁, hab₁, hq₁⟩
    rcases q₂.2 with ⟨a₂, b₂, r₂, s₂, hs₂, hab₂, hq₂⟩
    let U : Opens (projSpace k 3).carrier :=
      ProjectiveSpectrum.basicOpen (polyGrading k 3) s₁.1 ⊓
      ProjectiveSpectrum.basicOpen (polyGrading k 3) s₂.1
    have hxU : x ∈ U := ⟨hs₁, hs₂⟩
    let sec₁ : twistedSections k 3 (t - 1) U :=
      ⟨fun z => ⟨Localization.mk r₁.1 ⟨s₁.1, z.2.1⟩, ⟨a₁, b₁, r₁, s₁, z.2.1, hab₁, rfl⟩⟩,
       fun z => ⟨U, z.2, 𝟙 U, a₁, b₁, r₁, s₁, fun w => w.2.1, hab₁, fun _ => rfl⟩⟩
    let sec₂ : twistedSections k 3 (t - 1) U :=
      ⟨fun z => ⟨Localization.mk r₂.1 ⟨s₂.1, z.2.2⟩, ⟨a₂, b₂, r₂, s₂, z.2.2, hab₂, rfl⟩⟩,
       fun z => ⟨U, z.2, 𝟙 U, a₂, b₂, r₂, s₂, fun w => w.2.2, hab₂, fun _ => rfl⟩⟩
    refine ⟨(pairTwistingSheaf k t).presheaf.germ U x hxU (sec₁, sec₂), ?_⟩
    rw [germ_stalkPairToProd]
    exact Prod.ext (Subtype.ext hq₁.symm) (Subtype.ext hq₂.symm)

/-! #### Explicit stalk maps of `K2d_m2_m1`, `K2d_m1_0`, and `π0` -/

noncomputable def stalkD1 (k : Type) [Field k] (t : ℤ)
    (x : ProjectiveSpectrum (polyGrading k 3)) :
    ModuleCat.of k (twistedStalk k 3 (t - 2) x) ⟶
      ModuleCat.of k (twistedStalk k 3 (t - 1) x × twistedStalk k 3 (t - 1) x) :=
  letI := x.isPrime
  ModuleCat.ofHom
    { toFun := fun c =>
        (⟨-(Localization.mk (MvPolynomial.X 1 : PolyRing k 3) 1 * c.1), by
            rcases c.2 with ⟨a, b, r, s, hs, hab, hq⟩
            have hs' : s.1 ∈ x.asHomogeneousIdeal.toIdeal.primeCompl := hs
            have hq' : c.1 = Localization.mk r.1 ⟨s.1, hs'⟩ := hq
            refine ⟨a + 1, b, ⟨-(MvPolynomial.X 1 * r.1), neg_mem ?_⟩, s, hs, by omega, ?_⟩
            · simpa [add_comm] using SetLike.GradedMul.mul_mem (MvPolynomial.isHomogeneous_X k (1 : Fin 4)) r.2
            · change -(Localization.mk (MvPolynomial.X 1) 1 * c.1) = Localization.mk (-(MvPolynomial.X 1 * r.1)) ⟨s.1, hs'⟩
              rw [hq', Localization.mk_mul, one_mul, Localization.mk_eq_mk', IsLocalization.mk'_neg]⟩,
         ⟨Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 * c.1, by
            rcases c.2 with ⟨a, b, r, s, hs, hab, hq⟩
            refine ⟨a + 1, b, ⟨MvPolynomial.X 0 * r.1, ?_⟩, s, hs, by omega, ?_⟩
            · simpa [add_comm] using SetLike.GradedMul.mul_mem (MvPolynomial.isHomogeneous_X k (0 : Fin 4)) r.2
            · rw [hq, Localization.mk_mul, one_mul]⟩)
      map_add' := fun _ _ => Prod.ext (Subtype.ext (by simp [mul_add]; abel)) (Subtype.ext (mul_add _ _ _))
      map_smul' := fun r _ => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }

noncomputable def stalkD0 (k : Type) [Field k] (t : ℤ)
    (x : ProjectiveSpectrum (polyGrading k 3)) :
    ModuleCat.of k (twistedStalk k 3 (t - 1) x × twistedStalk k 3 (t - 1) x) ⟶
      ModuleCat.of k (twistedStalk k 3 t x) :=
  letI := x.isPrime
  ModuleCat.ofHom
    { toFun := fun p =>
        ⟨Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 * p.1.1 +
          Localization.mk (MvPolynomial.X 1 : PolyRing k 3) 1 * p.2.1,
         add_mem
           (by
             rcases p.1.2 with ⟨a, b, r, s, hs, hab, hq⟩
             refine ⟨a + 1, b, ⟨MvPolynomial.X 0 * r.1, ?_⟩, s, hs, by omega, ?_⟩
             · simpa [add_comm] using SetLike.GradedMul.mul_mem (MvPolynomial.isHomogeneous_X k (0 : Fin 4)) r.2
             · rw [hq, Localization.mk_mul, one_mul])
           (by
             rcases p.2.2 with ⟨a, b, r, s, hs, hab, hq⟩
             refine ⟨a + 1, b, ⟨MvPolynomial.X 1 * r.1, ?_⟩, s, hs, by omega, ?_⟩
             · simpa [add_comm] using SetLike.GradedMul.mul_mem (MvPolynomial.isHomogeneous_X k (1 : Fin 4)) r.2
             · rw [hq, Localization.mk_mul, one_mul])⟩
      map_add' := fun _ _ => Subtype.ext (by simp [mul_add]; abel)
      map_smul' := fun r _ => Subtype.ext (by simp [smul_add]) }

lemma stalkD1_comm (k : Type) [Field k] (t : ℤ) (x : (projSpace k 3).carrier) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x).map (K2d_m2_m1 k t).hom ≫
      stalkPairToProd k t x =
    stalkToTwisted k 3 (t - 2) x ≫ stalkD1 k t (toSpec x) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hxU
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
  let c' : twistedSections k 3 (t - 2) U := c
  change stalkPairToProd k t x (((TopCat.Presheaf.stalkFunctor _ x).map (K2d_m2_m1 k t).hom)
      ((twistingSheaf k 3 (t - 2)).presheaf.germ U x hxU c')) =
    stalkD1 k t (toSpec x) (stalkToTwisted k 3 (t - 2) x ((twistingSheaf k 3 (t - 2)).presheaf.germ U x hxU c'))
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact (germ_stalkPairToProd k t x U hxU ((K2d_m2_m1 k t).hom.app (op U) c')).trans
    (by rw [germ_stalkToTwisted]; rfl)

lemma stalkD0_comm (k : Type) [Field k] (t : ℤ) (x : (projSpace k 3).carrier) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x).map (K2d_m1_0 k t).hom ≫
      stalkToTwisted k 3 t x =
    stalkPairToProd k t x ≫ stalkD0 k t (toSpec x) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hxU
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
  let p' : twistedSections k 3 (t - 1) U × twistedSections k 3 (t - 1) U := p
  change stalkToTwisted k 3 t x (((TopCat.Presheaf.stalkFunctor _ x).map (K2d_m1_0 k t).hom)
      ((pairTwistingSheaf k t).presheaf.germ U x hxU p')) =
    stalkD0 k t (toSpec x) (stalkPairToProd k t x ((pairTwistingSheaf k t).presheaf.germ U x hxU p'))
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact (germ_stalkToTwisted k 3 t x U hxU ((K2d_m1_0 k t).hom.app (op U) p')).trans
    (by rw [germ_stalkPairToProd]; rfl)

/-! #### Pure commutative algebra exactness lemmas on `twistedStalk` -/

/-- If `X_i * q` is homogeneous of degree `d`, then `q` is homogeneous of degree `d - 1`. -/
lemma isHomogeneous_of_X_mul {k : Type} [Field k] {n : ℕ} {i : Fin (n + 1)} {d : ℕ}
    {q : PolyRing k n} (hq : (MvPolynomial.X i * q).IsHomogeneous d) :
    q.IsHomogeneous (d - 1) := by
  intro m hm
  have hm' : MvPolynomial.coeff (m + Finsupp.single i 1) (MvPolynomial.X i * q) ≠ 0 := by
    change MvPolynomial.coeff (m + Finsupp.single i 1) (MvPolynomial.monomial (Finsupp.single i 1) 1 * q) ≠ 0
    rw [MvPolynomial.coeff_monomial_mul']
    have hle : Finsupp.single i 1 ≤ m + Finsupp.single i 1 := le_add_self
    rw [if_pos hle, add_tsub_cancel_right, one_mul]
    exact hm
  have hdeg := hq hm'
  rw [weight_one_eq_sum] at hdeg ⊢
  simp only [Finsupp.add_apply, Finset.sum_add_distrib] at hdeg
  have hsing : ∑ v : Fin (n + 1), Finsupp.single i 1 v = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; exact Finsupp.single_eq_of_ne hbi
    · intro hni; exact absurd (Finset.mem_univ i) hni
  rw [hsing] at hdeg
  omega

/-- Exactness of `0 → twistedStalk (t-2) x → (twistedStalk (t-1) x)²` at every `x ∈ ℙ³`. -/
lemma stalkD1_injective (k : Type) [Field k] (t : ℤ) (x : ProjectiveSpectrum (polyGrading k 3)) :
    Function.Injective (stalkD1 k t x) := by
  have := x.isPrime
  intro c₁ c₂ h
  have h2 : Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 * c₁.1 =
      Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 * c₂.1 :=
    congr_arg (fun z => z.2.1) h
  have hdiff : Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 * (c₁.1 - c₂.1) = 0 := by
    rw [mul_sub, h2, sub_self]
  apply Subtype.ext
  suffices c₁.1 - c₂.1 = 0 from sub_eq_zero.mp this
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj x.asHomogeneousIdeal.toIdeal.primeCompl (c₁.1 - c₂.1)
  have hmk : c₁.1 - c₂.1 = Localization.mk r s := by
    rw [Localization.mk_eq_mk', IsLocalization.eq_mk'_iff_mul_eq]
    exact hrs
  rw [hmk] at hdiff ⊢
  rw [Localization.mk_mul, one_mul] at hdiff
  have hxr0 : MvPolynomial.X 0 * r = 0 := eq_zero_of_mk_eq_zero x (MvPolynomial.X 0 * r) s hdiff
  have hr0 : r = 0 := (mul_eq_zero.mp hxr0).resolve_left (MvPolynomial.X_ne_zero 0)
  rw [hr0, Localization.mk_zero]

/-- Exactness of `twistedStalk (t-2) x → (twistedStalk (t-1) x)² → twistedStalk t x` at every `x ∈ ℙ³`. -/
lemma stalk_exact_m1 (k : Type) [Field k] (t : ℤ) (x : ProjectiveSpectrum (polyGrading k 3)) :
    ∀ p : twistedStalk k 3 (t - 1) x × twistedStalk k 3 (t - 1) x,
      stalkD0 k t x p = 0 → ∃ c : twistedStalk k 3 (t - 2) x, stalkD1 k t x c = p := by
  have := x.isPrime
  rintro ⟨a, b⟩ hab
  rcases a.2 with ⟨i₁, j₁, r₁, s₁, hs₁, h₁, ha⟩
  rcases b.2 with ⟨i₂, j₂, r₂, s₂, hs₂, h₂, hb⟩
  have hdeg : i₁ + j₂ = i₂ + j₁ := by omega
  let p₁ : PolyRing k 3 := r₁.1 * s₂.1
  let p₂ : PolyRing k 3 := r₂.1 * s₁.1
  let s : PolyRing k 3 := s₁.1 * s₂.1
  have hs : s ∉ x.asHomogeneousIdeal := x.isPrime.mul_notMem hs₁ hs₂
  have hs' : s ∈ x.asHomogeneousIdeal.toIdeal.primeCompl := hs
  have hs_hom : s ∈ polyGrading k 3 (j₁ + j₂) := SetLike.GradedMul.mul_mem s₁.2 s₂.2
  have hp₁_hom : p₁.IsHomogeneous (i₁ + j₂) := SetLike.GradedMul.mul_mem r₁.2 s₂.2
  have hp₂_hom : p₂.IsHomogeneous (i₁ + j₂) := by
    rw [hdeg]; exact SetLike.GradedMul.mul_mem r₂.2 s₁.2
  have ha' : a.1 = Localization.mk p₁ ⟨s, hs'⟩ := by
    rw [ha, Localization.mk_eq_mk_iff]
    refine Localization.r_iff_exists.mpr ⟨1, ?_⟩
    simp [p₁, s]; ring
  have hb' : b.1 = Localization.mk p₂ ⟨s, hs'⟩ := by
    rw [hb, Localization.mk_eq_mk_iff]
    refine Localization.r_iff_exists.mpr ⟨1, ?_⟩
    simp [p₂, s]; ring
  have h0 : Localization.mk (MvPolynomial.X 0 : PolyRing k 3) 1 * a.1 +
      Localization.mk (MvPolynomial.X 1 : PolyRing k 3) 1 * b.1 = 0 := congr_arg Subtype.val hab
  rw [ha', hb', Localization.mk_mul, Localization.mk_mul, one_mul,
    Localization.add_mk_self] at h0
  have hrel : MvPolynomial.X 0 * p₁ + MvPolynomial.X 1 * p₂ = 0 :=
    eq_zero_of_mk_eq_zero x _ ⟨s, hs'⟩ h0
  have hdvd : (MvPolynomial.X 0 : PolyRing k 3) ∣ MvPolynomial.X 1 * p₂ :=
    ⟨-p₁, by linear_combination hrel⟩
  have hndvd : ¬ (MvPolynomial.X 0 : PolyRing k 3) ∣ MvPolynomial.X 1 := by
    rintro ⟨q, hq⟩
    have := congr_arg (MvPolynomial.eval (![0, 1, 0, 0] : Fin 4 → k)) hq
    simp at this
  have hdvd_p2 : (MvPolynomial.X 0 : PolyRing k 3) ∣ p₂ :=
    ((prime_X 0).dvd_or_dvd hdvd).resolve_left hndvd
  obtain ⟨q, hq⟩ := hdvd_p2
  have hp1_eq : p₁ = -(MvPolynomial.X 1 * q) := by
    have : MvPolynomial.X 0 * (p₁ + MvPolynomial.X 1 * q) = 0 := by
      calc MvPolynomial.X 0 * (p₁ + MvPolynomial.X 1 * q)
          = MvPolynomial.X 0 * p₁ + MvPolynomial.X 1 * (MvPolynomial.X 0 * q) := by ring
        _ = MvPolynomial.X 0 * p₁ + MvPolynomial.X 1 * p₂ := by rw [hq]
        _ = 0 := hrel
    have hsum := (mul_eq_zero.mp this).resolve_left (MvPolynomial.X_ne_zero 0)
    exact eq_neg_of_add_eq_zero_left hsum
  have hq_hom : q.IsHomogeneous (i₁ + j₂ - 1) := isHomogeneous_of_X_mul (hq ▸ hp₂_hom)
  by_cases hq0 : q = 0
  · refine ⟨0, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change -(Localization.mk (MvPolynomial.X 1) 1 * 0) = a.1
      rw [mul_zero, neg_zero, ha', hp1_eq, hq0, mul_zero, neg_zero, Localization.mk_zero]
    · change Localization.mk (MvPolynomial.X 0) 1 * 0 = b.1
      rw [mul_zero, hb', hq, hq0, mul_zero, Localization.mk_zero]
  · have hpos : 1 ≤ i₁ + j₂ := by
      by_contra hlt
      have h0deg : i₁ + j₂ = 0 := by omega
      have hmul0 : MvPolynomial.X 0 * q ≠ 0 :=
        mul_ne_zero (MvPolynomial.X_ne_zero 0) hq0
      obtain ⟨m, hm⟩ := (MvPolynomial.support_nonempty.mpr hmul0)
      have hmdeg := (hq ▸ hp₂_hom) (MvPolynomial.mem_support_iff.mp hm)
      rw [h0deg, weight_one_eq_sum] at hmdeg
      have hm0 : m = 0 := by
        ext v
        exact (Finset.sum_eq_zero_iff.mp hmdeg) v (Finset.mem_univ v)
      have hc0 : MvPolynomial.coeff 0 (MvPolynomial.X 0 * q) = 0 := by
        change MvPolynomial.coeff 0 (MvPolynomial.monomial (Finsupp.single 0 1) 1 * q) = 0
        rw [MvPolynomial.coeff_monomial_mul', if_neg]
        intro hle
        have := hle 0
        simp at this
      rw [hm0] at hm
      exact (MvPolynomial.mem_support_iff.mp hm) hc0
    let c : twistedStalk k 3 (t - 2) x :=
      ⟨Localization.mk q ⟨s, hs'⟩,
       ⟨i₁ + j₂ - 1, j₁ + j₂, ⟨q, hq_hom⟩, ⟨s, hs_hom⟩, hs, by omega, rfl⟩⟩
    refine ⟨c, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change -(Localization.mk (MvPolynomial.X 1) 1 * Localization.mk q ⟨s, hs'⟩) = a.1
      rw [ha', hp1_eq, Localization.mk_mul, one_mul, Localization.mk_eq_mk', IsLocalization.mk'_neg]
    · change Localization.mk (MvPolynomial.X 0) 1 * Localization.mk q ⟨s, hs'⟩ = b.1
      rw [hb', hq, Localization.mk_mul, one_mul]

/-- If `projPoly k p = 0` and `p` is homogeneous of degree `d`, then `p = X 0 * p₀ + X 1 * p₁`
with `p₀, p₁` homogeneous of degree `d - 1`. -/
lemma decompose_ker_projPoly_hom {k : Type} [Field k] {d : ℕ} {p : PolyRing k 3}
    (hp : p.IsHomogeneous d) (hker : projPoly k p = 0) :
    ∃ p₀ p₁ : PolyRing k 3,
      p₀.IsHomogeneous (d - 1) ∧ p₁.IsHomogeneous (d - 1) ∧
      p = MvPolynomial.X 0 * p₀ + MvPolynomial.X 1 * p₁ := by
  classical
  have hmem01 : ∀ m ∈ p.support, 0 < m 0 ∨ 0 < m 1 := by
    intro m hm
    by_contra hneither
    push Not at hneither
    have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero hneither.1
    have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero hneither.2
    let m' : Fin 2 →₀ ℕ := Finsupp.single 0 (m 2) + Finsupp.single 1 (m 3)
    have hcoeff : MvPolynomial.coeff m' (projPoly k p) = MvPolynomial.coeff m p := by
      conv_lhs => rw [MvPolynomial.as_sum p, map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m]
      · rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
        have hC : projPoly k (MvPolynomial.C (p.coeff m)) = MvPolynomial.C (p.coeff m) := by simp [projPoly]
        rw [hC]
        have hsupp : m.support ⊆ ({2, 3} : Finset (Fin 4)) := by
          intro j hj
          have hne := Finsupp.mem_support_iff.mp hj
          fin_cases j
          · exact absurd hm0 hne
          · exact absurd hm1 hne
          · simp
          · simp
        rw [Finset.prod_subset hsupp]
        · simp only [Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3), map_pow, projPoly_X2, projPoly_X3]
          have hmon : MvPolynomial.C (p.coeff m) * ((MvPolynomial.X 0 : PolyRing k 1) ^ m 2 *
              MvPolynomial.X 1 ^ m 3) = MvPolynomial.monomial m' (p.coeff m) := by
            rw [MvPolynomial.monomial_eq]
            congr 1
            rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
            simp [Finsupp.prod_single_index]
          rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro j _ hjn
          have : m j = 0 := Finsupp.notMem_support_iff.mp hjn
          simp [this]
      · intro b hb hbm
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
        have hC : projPoly k (MvPolynomial.C (p.coeff b)) = MvPolynomial.C (p.coeff b) := by simp [projPoly]
        rw [hC]
        by_cases hb01 : b 0 = 0 ∧ b 1 = 0
        · have hsupp : b.support ⊆ ({2, 3} : Finset (Fin 4)) := by
            intro j hj
            have hne := Finsupp.mem_support_iff.mp hj
            fin_cases j
            · exact absurd hb01.1 hne
            · exact absurd hb01.2 hne
            · simp
            · simp
          let b' : Fin 2 →₀ ℕ := Finsupp.single 0 (b 2) + Finsupp.single 1 (b 3)
          rw [Finset.prod_subset hsupp]
          · simp only [Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3), map_pow, projPoly_X2, projPoly_X3]
            have hmon : MvPolynomial.C (p.coeff b) * ((MvPolynomial.X 0 : PolyRing k 1) ^ b 2 *
                MvPolynomial.X 1 ^ b 3) = MvPolynomial.monomial b' (p.coeff b) := by
              rw [MvPolynomial.monomial_eq]
              congr 1
              rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
              simp [Finsupp.prod_single_index]
            rw [hmon, MvPolynomial.coeff_monomial, if_neg]
            intro hEq; apply hbm; ext j
            fin_cases j
            · exact hb01.1.trans hm0.symm
            · exact hb01.2.trans hm1.symm
            · have := DFunLike.congr_fun hEq 0; simpa [b', m'] using this
            · have := DFunLike.congr_fun hEq 1; simpa [b', m'] using this
          · intro j _ hjn
            have : b j = 0 := Finsupp.notMem_support_iff.mp hjn
            simp [this]
        · have hzero : ∏ j ∈ b.support, projPoly k (MvPolynomial.X j ^ b j) = 0 := by
            by_cases hb0 : b 0 ≠ 0
            · apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hb0)
              simp [projPoly, zero_pow hb0]
            · push Not at hb0
              have hb1 : b 1 ≠ 0 := fun h1 => hb01 ⟨hb0, h1⟩
              apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hb1)
              simp [projPoly, zero_pow hb1]
          rw [hzero, mul_zero, MvPolynomial.coeff_zero]
      · intro hnm; exact absurd hm hnm
    rw [hker, MvPolynomial.coeff_zero] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hm) hcoeff.symm
  let S₀ := p.support.filter (fun m => 0 < m 0)
  let S₁ := p.support.filter (fun m => ¬ (0 < m 0))
  let p₀ : PolyRing k 3 := ∑ m ∈ S₀, MvPolynomial.monomial (m - Finsupp.single 0 1) (p.coeff m)
  let p₁ : PolyRing k 3 := ∑ m ∈ S₁, MvPolynomial.monomial (m - Finsupp.single 1 1) (p.coeff m)
  have hdeg_eq_sum : ∀ d : Fin 4 →₀ ℕ, d.degree = ∑ v : Fin 4, d v := fun d => by
    change ∑ i ∈ d.support, d i = ∑ v : Fin 4, d v
    exact Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => Finsupp.notMem_support_iff.mp hv)
  refine ⟨p₀, p₁, ?_, ?_, ?_⟩
  · apply MvPolynomial.IsHomogeneous.sum
    intro m hm
    have hmS := (Finset.mem_filter.mp hm)
    have hdeg := hp (MvPolynomial.mem_support_iff.mp hmS.1)
    rw [weight_one_eq_sum, Fin.sum_univ_four] at hdeg
    apply MvPolynomial.isHomogeneous_monomial
    rw [hdeg_eq_sum, Fin.sum_univ_four]
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0), Nat.sub_zero]
    have := hmS.2
    omega
  · apply MvPolynomial.IsHomogeneous.sum
    intro m hm
    have hmS := (Finset.mem_filter.mp hm)
    have hm1 : 0 < m 1 := (hmem01 m hmS.1).resolve_left hmS.2
    have hdeg := hp (MvPolynomial.mem_support_iff.mp hmS.1)
    rw [weight_one_eq_sum, Fin.sum_univ_four] at hdeg
    apply MvPolynomial.isHomogeneous_monomial
    rw [hdeg_eq_sum, Fin.sum_univ_four]
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), Nat.sub_zero]
    omega
  · rw [MvPolynomial.as_sum p, ← Finset.sum_filter_add_sum_filter_not p.support (fun m => 0 < m 0)]
    congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hm0 : 0 < m 0 := (Finset.mem_filter.mp hm).2
      change MvPolynomial.monomial m (p.coeff m) =
        MvPolynomial.monomial (Finsupp.single 0 1) 1 * MvPolynomial.monomial (m - Finsupp.single 0 1) (p.coeff m)
      rw [MvPolynomial.monomial_mul, one_mul]
      have hm_eq : m = Finsupp.single 0 1 + (m - Finsupp.single 0 1) := by
        ext j; fin_cases j <;> (simp; try omega)
      rw [← hm_eq]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hmS := Finset.mem_filter.mp hm
      have hm1 : 0 < m 1 := (hmem01 m hmS.1).resolve_left hmS.2
      change MvPolynomial.monomial m (p.coeff m) =
        MvPolynomial.monomial (Finsupp.single 1 1) 1 * MvPolynomial.monomial (m - Finsupp.single 1 1) (p.coeff m)
      rw [MvPolynomial.monomial_mul, one_mul]
      have hm_eq : m = Finsupp.single 1 1 + (m - Finsupp.single 1 1) := by
        ext j; fin_cases j <;> (simp; try omega)
      rw [← hm_eq]

/-- Stalk map `twistedStalk k 3 t (jFun k y) ⟶ twistedStalk k 1 t y`. -/
noncomputable def stalkPi0 (k : Type) [Field k] (t : ℤ)
    (y : ProjectiveSpectrum (polyGrading k 1)) :
    ModuleCat.of k (twistedStalk k 3 t (jFun k y)) ⟶
      ModuleCat.of k (twistedStalk k 1 t y) :=
  ModuleCat.ofHom
    { toFun := fun z => ⟨projLocMap k y z.1, projLocMap_mem_twistedStalk k t y z⟩
      map_add' := fun _ _ => Subtype.ext (map_add (projLocMap k y) _ _)
      map_smul' := fun c _ => Subtype.ext (projLocMap_smul k y c _) }

lemma stalkPi0_comm (k : Type) [Field k] (t : ℤ)
    (y : (projSpace k 1).carrier) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) (j k y)).map (π0 k t).hom ≫
      (twistingSheaf k 1 t).presheaf.stalkPushforward (ModuleCat.{0} k) (j k) y ≫
      stalkToTwisted k 1 t y =
    stalkToTwisted k 3 t (j k y) ≫ stalkPi0 k t (toSpec y) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hxU
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
  let s' : twistedSections k 3 t U := s
  have hyU : y ∈ (Opens.map (j k)).obj U := hxU
  have h1 : (twistingSheaf k 1 t).presheaf.stalkPushforward (ModuleCat.{0} k) (j k) y
      (((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) (j k y)).map (π0 k t).hom)
        ((twistingSheaf k 3 t).presheaf.germ U (j k y) hxU s')) =
      (twistingSheaf k 1 t).presheaf.germ ((Opens.map (j k)).obj U) y hyU ((π0 k t).hom.app (op U) s') := by
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    exact ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkPushforward_germ (ModuleCat.{0} k) (j k) (twistingSheaf k 1 t).presheaf U y hyU) _
  change stalkToTwisted k 1 t y
      ((twistingSheaf k 1 t).presheaf.stalkPushforward (ModuleCat.{0} k) (j k) y
        (((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) (j k y)).map (π0 k t).hom)
          ((twistingSheaf k 3 t).presheaf.germ U (j k y) hxU s'))) =
    stalkPi0 k t (toSpec y)
      (stalkToTwisted k 3 t (j k y) ((twistingSheaf k 3 t).presheaf.germ U (j k y) hxU s'))
  rw [h1]
  exact (germ_stalkToTwisted k 1 t y ((Opens.map (j k)).obj U) hyU ((π0 k t).hom.app (op U) s')).trans
    (by rw [germ_stalkToTwisted]; rfl)

lemma stalkPi0_surjective (k : Type) [Field k] (t : ℤ)
    (y : ProjectiveSpectrum (polyGrading k 1)) :
    Function.Surjective (stalkPi0 k t y) := by
  have := (jFun k y).isPrime
  have := y.isPrime
  intro q
  rcases q.2 with ⟨a, b, r, s, hs, hab, hq⟩
  have hs3 : inclPoly k s.1 ∉ (jFun k y).asHomogeneousIdeal := by
    rw [jFun_mem_iff, projPoly_comp_inclPoly]; exact hs
  let z : twistedStalk k 3 t (jFun k y) :=
    ⟨Localization.mk (inclPoly k r.1) ⟨inclPoly k s.1, hs3⟩,
     ⟨a, b, ⟨inclPoly k r.1, inclPoly_isHomogeneous r.2⟩,
      ⟨inclPoly k s.1, inclPoly_isHomogeneous s.2⟩, hs3, hab, rfl⟩⟩
  refine ⟨z, Subtype.ext ?_⟩
  change projLocMap k y (Localization.mk (inclPoly k r.1) ⟨inclPoly k s.1, hs3⟩) = q.1
  rw [projLocMap_mk, hq]
  congr 1
  · exact projPoly_comp_inclPoly k r.1
  · exact Subtype.ext (projPoly_comp_inclPoly k s.1)

lemma stalk_exact_0_on_P1 (k : Type) [Field k] (t : ℤ)
    (y : ProjectiveSpectrum (polyGrading k 1)) :
    ∀ w : twistedStalk k 3 t (jFun k y),
      stalkPi0 k t y w = 0 →
      ∃ p : twistedStalk k 3 (t - 1) (jFun k y) × twistedStalk k 3 (t - 1) (jFun k y),
        stalkD0 k t (jFun k y) p = w := by
  have := (jFun k y).isPrime
  have := y.isPrime
  intro w hw
  rcases w.2 with ⟨a, b, r, s, hs, hab, hq⟩
  have hs' : s.1 ∈ (jFun k y).asHomogeneousIdeal.toIdeal.primeCompl := hs
  have h0 : projLocMap k y (Localization.mk r.1 ⟨s.1, hs'⟩) = 0 := by
    rw [← hq]; exact congr_arg Subtype.val hw
  rw [projLocMap_mk] at h0
  have hker : projPoly k r.1 = 0 := eq_zero_of_mk_eq_zero y (projPoly k r.1) ⟨projPoly k s.1, hs'⟩ h0
  by_cases hr0 : r.1 = 0
  · refine ⟨(0, 0), Subtype.ext ?_⟩
    change Localization.mk (MvPolynomial.X 0) 1 * 0 + Localization.mk (MvPolynomial.X 1) 1 * 0 = w.1
    rw [mul_zero, mul_zero, add_zero, hq, hr0, Localization.mk_zero]
  · obtain ⟨p₀, p₁, hp₀, hp₁, hdec⟩ := decompose_ker_projPoly_hom r.2 hker
    have ha_pos : 1 ≤ a := by
      by_contra hlt
      have ha0 : a = 0 := by omega
      have hr_hom0 : r.1.IsHomogeneous 0 := ha0 ▸ r.2
      have hrc : r.1 = MvPolynomial.C (MvPolynomial.coeff 0 r.1) := by
        rw [MvPolynomial.as_sum r.1, Finset.sum_eq_single (0 : Fin 4 →₀ ℕ)]
        · simp [MvPolynomial.monomial_zero']
        · intro m hm hm0
          have hmdeg := hr_hom0 (MvPolynomial.mem_support_iff.mp hm)
          rw [weight_one_eq_sum] at hmdeg
          exfalso; apply hm0; ext v
          exact (Finset.sum_eq_zero_iff.mp hmdeg) v (Finset.mem_univ v)
        · intro h0nm
          rw [MvPolynomial.notMem_support_iff.mp h0nm, map_zero]
      have : projPoly k r.1 = MvPolynomial.C (MvPolynomial.coeff 0 r.1) := by
        rw [hrc]; simp [projPoly]
      rw [hker] at this
      have hc0 : MvPolynomial.coeff 0 r.1 = 0 := by
        have := congr_arg (MvPolynomial.coeff 0) this
        simpa using this.symm
      rw [hc0, map_zero] at hrc
      exact hr0 hrc
    let a₀ : twistedStalk k 3 (t - 1) (jFun k y) :=
      ⟨Localization.mk p₀ ⟨s.1, hs'⟩, ⟨a - 1, b, ⟨p₀, hp₀⟩, s, hs, by omega, rfl⟩⟩
    let a₁ : twistedStalk k 3 (t - 1) (jFun k y) :=
      ⟨Localization.mk p₁ ⟨s.1, hs'⟩, ⟨a - 1, b, ⟨p₁, hp₁⟩, s, hs, by omega, rfl⟩⟩
    refine ⟨(a₀, a₁), Subtype.ext ?_⟩
    change Localization.mk (MvPolynomial.X 0) 1 * Localization.mk p₀ ⟨s.1, hs'⟩ +
      Localization.mk (MvPolynomial.X 1) 1 * Localization.mk p₁ ⟨s.1, hs'⟩ = w.1
    rw [hq, hdec, Localization.mk_mul, Localization.mk_mul, one_mul,
      ← Localization.add_mk_self]

lemma stalkD0_surjective_of_not_mem (k : Type) [Field k] (t : ℤ)
    (x : ProjectiveSpectrum (polyGrading k 3))
    (hx : (MvPolynomial.X 0 : PolyRing k 3) ∉ x.asHomogeneousIdeal ∨
          (MvPolynomial.X 1 : PolyRing k 3) ∉ x.asHomogeneousIdeal) :
    Function.Surjective (stalkD0 k t x) := by
  have := x.isPrime
  intro w
  rcases w.2 with ⟨a, b, r, s, hs, hab, hq⟩
  rcases hx with hx0 | hx1
  · have hs' : MvPolynomial.X 0 * s.1 ∉ x.asHomogeneousIdeal := x.isPrime.mul_notMem hx0 hs
    have hs'_hom : MvPolynomial.X 0 * s.1 ∈ polyGrading k 3 (b + 1) := by
      simpa [add_comm] using SetLike.GradedMul.mul_mem (MvPolynomial.isHomogeneous_X k (0 : Fin 4)) s.2
    let p₀ : twistedStalk k 3 (t - 1) x :=
      ⟨Localization.mk r.1 ⟨MvPolynomial.X 0 * s.1, hs'⟩, ⟨a, b + 1, r, ⟨_, hs'_hom⟩, hs', by omega, rfl⟩⟩
    refine ⟨(p₀, 0), Subtype.ext ?_⟩
    change Localization.mk (MvPolynomial.X 0) 1 * Localization.mk r.1 ⟨MvPolynomial.X 0 * s.1, hs'⟩ +
      Localization.mk (MvPolynomial.X 1) 1 * 0 = w.1
    rw [mul_zero, add_zero, hq, Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
    refine Localization.r_iff_exists.mpr ⟨1, ?_⟩
    simp; ring
  · have hs' : MvPolynomial.X 1 * s.1 ∉ x.asHomogeneousIdeal := x.isPrime.mul_notMem hx1 hs
    have hs'_hom : MvPolynomial.X 1 * s.1 ∈ polyGrading k 3 (b + 1) := by
      simpa [add_comm] using SetLike.GradedMul.mul_mem (MvPolynomial.isHomogeneous_X k (1 : Fin 4)) s.2
    let p₁ : twistedStalk k 3 (t - 1) x :=
      ⟨Localization.mk r.1 ⟨MvPolynomial.X 1 * s.1, hs'⟩, ⟨a, b + 1, r, ⟨_, hs'_hom⟩, hs', by omega, rfl⟩⟩
    refine ⟨(0, p₁), Subtype.ext ?_⟩
    change Localization.mk (MvPolynomial.X 0) 1 * 0 +
      Localization.mk (MvPolynomial.X 1) 1 * Localization.mk r.1 ⟨MvPolynomial.X 1 * s.1, hs'⟩ = w.1
    rw [mul_zero, zero_add, hq, Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
    refine Localization.r_iff_exists.mpr ⟨1, ?_⟩
    simp; ring

lemma stalkQ_isZero_of_not_mem (k : Type) [Field k] (t : ℤ)
    (x : (projSpace k 3).carrier)
    (hx : (MvPolynomial.X 0 : PolyRing k 3) ∉ (x : ProjectiveSpectrum (polyGrading k 3)).asHomogeneousIdeal ∨
          (MvPolynomial.X 1 : PolyRing k 3) ∉ (x : ProjectiveSpectrum (polyGrading k 3)).asHomogeneousIdeal) :
    IsZero ((Q k t).presheaf.stalk x) := by
  rw [IsZero.iff_id_eq_zero]
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hxU
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
  change (Q k t).presheaf.germ U x hxU s = 0
  rcases hx with hx0 | hx1
  · let B0 : Opens (projSpace k 3).carrier := ProjectiveSpectrum.basicOpen (polyGrading k 3) (MvPolynomial.X 0)
    have hxV : x ∈ U ⊓ B0 := ⟨hxU, hx0⟩
    have hres : (Q k t).presheaf.map (Opens.infLELeft U B0).op s = 0 := by
      apply twistedSections_ext; intro y hy
      exfalso
      have hy0 : (MvPolynomial.X 0 : PolyRing k 3) ∉ (jFun k y).asHomogeneousIdeal := hy.2
      exact hy0 (by rw [jFun_mem_iff, projPoly_X0]; exact Ideal.zero_mem _)
    rw [← TopCat.Presheaf.germ_res_apply (Q k t).presheaf (Opens.infLELeft U B0) x hxV s, hres, map_zero]
  · let B1 : Opens (projSpace k 3).carrier := ProjectiveSpectrum.basicOpen (polyGrading k 3) (MvPolynomial.X 1)
    have hxV : x ∈ U ⊓ B1 := ⟨hxU, hx1⟩
    have hres : (Q k t).presheaf.map (Opens.infLELeft U B1).op s = 0 := by
      apply twistedSections_ext; intro y hy
      exfalso
      have hy1 : (MvPolynomial.X 1 : PolyRing k 3) ∉ (jFun k y).asHomogeneousIdeal := hy.2
      exact hy1 (by rw [jFun_mem_iff, projPoly_X1]; exact Ideal.zero_mem _)
    rw [← TopCat.Presheaf.germ_res_apply (Q k t).presheaf (Opens.infLELeft U B1) x hxV s, hres, map_zero]

/-! #### Main Part 4 theorem: `π k t : K2 k t ⟶ (single 0).obj (Q k t)` is a quasi-isomorphism -/

lemma K2_exactAt_m2 (k : Type) [Field k] (t : ℤ) : (K2 k t).ExactAt (-2) := by
  rw [HomologicalComplex.exactAt_iff' _ (-3) (-2) (-1) (by simp) (by simp)]
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  let S := (((K2 k t).sc' (-3) (-2) (-1)).map
    (TopCat.Sheaf.forget (ModuleCat.{0} k) (projSpace k 3).carrier ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x))
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  refine ⟨0, ?_⟩
  rw [map_zero]
  have h1 : stalkD1 k t (toSpec x) (stalkToTwisted k 3 (t - 2) x z) = 0 := by
    have hc := ConcreteCategory.congr_hom (stalkD1_comm k t x) z
    change stalkPairToProd k t x (S.g z) = stalkD1 k t (toSpec x) (stalkToTwisted k 3 (t - 2) x z) at hc
    rw [← hc, hz]; exact map_zero (stalkPairToProd k t x).hom
  have h2 : stalkToTwisted k 3 (t - 2) x z = 0 :=
    stalkD1_injective k t (toSpec x) (h1.trans (map_zero (stalkD1 k t (toSpec x)).hom).symm)
  have := isIso_stalkToTwisted k 3 (t - 2) x
  exact ((moduleCat_bijective_of_isIso (stalkToTwisted k 3 (t - 2) x)).1
    (h2.trans (map_zero (stalkToTwisted k 3 (t - 2) x).hom).symm)).symm

lemma K2_exactAt_m1 (k : Type) [Field k] (t : ℤ) : (K2 k t).ExactAt (-1) := by
  rw [HomologicalComplex.exactAt_iff' _ (-2) (-1) 0 (by simp) (by simp)]
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  let S := (((K2 k t).sc' (-2) (-1) 0).map
    (TopCat.Sheaf.forget (ModuleCat.{0} k) (projSpace k 3).carrier ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x))
  rw [ShortComplex.moduleCat_exact_iff]
  intro p hp
  have := isIso_stalkToTwisted k 3 (t - 2) x
  have := isIso_stalkPairToProd k t x
  have := isIso_stalkToTwisted k 3 t x
  have hp' : stalkD0 k t (toSpec x) (stalkPairToProd k t x p) = 0 := by
    have hc := ConcreteCategory.congr_hom (stalkD0_comm k t x) p
    change stalkToTwisted k 3 t x (S.g p) = stalkD0 k t (toSpec x) (stalkPairToProd k t x p) at hc
    rw [← hc, hp]; exact map_zero (stalkToTwisted k 3 t x).hom
  obtain ⟨c, hc⟩ := stalk_exact_m1 k t (toSpec x) (stalkPairToProd k t x p) hp'
  obtain ⟨c₀, hc₀⟩ := (moduleCat_bijective_of_isIso (stalkToTwisted k 3 (t - 2) x)).2 c
  refine ⟨c₀, ?_⟩
  apply (moduleCat_bijective_of_isIso (stalkPairToProd k t x)).1
  have hcomm := ConcreteCategory.congr_hom (stalkD1_comm k t x) c₀
  change stalkPairToProd k t x (S.f c₀) = stalkD1 k t (toSpec x) (stalkToTwisted k 3 (t - 2) x c₀) at hcomm
  rw [hcomm, hc₀, hc]

/-- Helper in `ModuleCat`: if `A --f--> B --g--> C` is exact and `g` is surjective, then the
morphism of short complexes `(A --f--> B --0--> 0) ⟶ (0 --0--> C --0--> 0)` is a quasi-iso. -/
lemma shortComplex_quasiIso_to_single_moduleCat {k : Type} [Field k]
    {A B C : ModuleCat.{0} k} (f : A ⟶ B) (g : B ⟶ C) (hfg : f ≫ g = 0)
    (hex : ∀ b : B, g b = 0 → ∃ a : A, f a = b) (hsurj : Function.Surjective g) :
    ShortComplex.QuasiIso
      ({ τ₁ := 0, τ₂ := g, τ₃ := 0,
         comm₁₂ := by simp [hfg],
         comm₂₃ := by simp } :
        ShortComplex.mk f (0 : B ⟶ 0) (comp_zero) ⟶
        ShortComplex.mk (0 : 0 ⟶ C) (0 : C ⟶ 0) (comp_zero)) := by
  let S₁ := ShortComplex.mk f (0 : B ⟶ 0) (comp_zero)
  let S₂ := ShortComplex.mk (0 : 0 ⟶ C) (0 : C ⟶ 0) (comp_zero)
  let φ : S₁ ⟶ S₂ :=
    { τ₁ := 0, τ₂ := g, τ₃ := 0,
      comm₁₂ := by simp [S₁, S₂, hfg],
      comm₂₃ := by simp [S₁, S₂] }
  have hker₁ : IsLimit (KernelFork.ofι (𝟙 B) (by simp : 𝟙 B ≫ (0 : B ⟶ 0) = 0)) :=
    KernelFork.IsLimit.ofι _ _ (fun u _ => u) (fun _ _ => Category.comp_id _)
      (fun _ _ _ h => by simpa using h)
  have hlift : hker₁.lift (KernelFork.ofι S₁.f S₁.zero) = f := by
    have := hker₁.fac (KernelFork.ofι S₁.f S₁.zero) WalkingParallelPair.zero
    simpa [S₁] using this
  have hwπ : hker₁.lift (KernelFork.ofι S₁.f S₁.zero) ≫ g = 0 := by
    rw [hlift, hfg]
  have hcok₁ : IsColimit (CokernelCofork.ofπ g hwπ) := by
    refine CokernelCofork.IsColimit.ofπ g hwπ (fun {W} u hu => ModuleCat.ofHom
      { toFun := fun c => u (hsurj c).choose
        map_add' := fun c₁ c₂ => by
          have hsub : g ((hsurj (c₁ + c₂)).choose - ((hsurj c₁).choose + (hsurj c₂).choose)) = 0 := by
            rw [map_sub, map_add, (hsurj _).choose_spec, (hsurj _).choose_spec, (hsurj _).choose_spec, sub_self]
          obtain ⟨a, ha⟩ := hex _ hsub
          have hua : u (f a) = 0 := by
            rw [hlift] at hu
            have := ConcreteCategory.congr_hom hu a
            simpa using this
          have : u ((hsurj (c₁ + c₂)).choose - ((hsurj c₁).choose + (hsurj c₂).choose)) = 0 := by
            rw [← ha]; exact hua
          rw [map_sub, map_add, sub_eq_zero] at this
          exact this
        map_smul' := fun r c => by
          have hsub : g ((hsurj (r • c)).choose - r • (hsurj c).choose) = 0 := by
            rw [map_sub, map_smul, (hsurj _).choose_spec, (hsurj _).choose_spec, sub_self]
          obtain ⟨a, ha⟩ := hex _ hsub
          have hua : u (f a) = 0 := by
            rw [hlift] at hu
            have := ConcreteCategory.congr_hom hu a
            simpa using this
          have : u ((hsurj (r • c)).choose - r • (hsurj c).choose) = 0 := by
            rw [← ha]; exact hua
          rw [map_sub, map_smul, sub_eq_zero] at this
          simpa using this }) ?_ ?_
    · intro W u hu
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro b
      change u (hsurj (g b)).choose = u b
      have hsub : g ((hsurj (g b)).choose - b) = 0 := by
        rw [map_sub, (hsurj _).choose_spec, sub_self]
      obtain ⟨a, ha⟩ := hex _ hsub
      have hua : u (f a) = 0 := by
        rw [hlift] at hu
        have := ConcreteCategory.congr_hom hu a
        simpa using this
      have : u ((hsurj (g b)).choose - b) = 0 := by rw [← ha]; exact hua
      rw [map_sub, sub_eq_zero] at this
      exact this
    · intro W u hu m hm
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
      have := ConcreteCategory.congr_hom hm (hsurj c).choose
      change m (g (hsurj c).choose) = u (hsurj c).choose at this
      rw [(hsurj c).choose_spec] at this
      exact this
  let h₁ : S₁.LeftHomologyData :=
    { K := B, H := C, i := 𝟙 B, π := g, wi := by simp [S₁], hi := hker₁, wπ := hwπ, hπ := hcok₁ }
  let h₂ : S₂.LeftHomologyData := ShortComplex.LeftHomologyData.ofZeros S₂ rfl rfl
  let γ : ShortComplex.LeftHomologyMapData φ h₁ h₂ :=
    { φK := g, φH := 𝟙 C,
      commf' := hwπ.trans (by change (0 : A ⟶ C) = (0 : A ⟶ 0) ≫ h₂.f'; exact (zero_comp).symm),
      commi := by change g ≫ 𝟙 C = 𝟙 B ≫ g; rw [Category.comp_id, Category.id_comp],
      commπ := by change g ≫ 𝟙 C = g ≫ 𝟙 C; rfl }
  rw [γ.quasiIso_iff]
  change IsIso (𝟙 C)
  infer_instance

lemma π_quasiIsoAt_zero (k : Type) [Field k] (t : ℤ) : QuasiIsoAt (π k t) 0 := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
  intro x
  let F : SheafMod k (projSpace k 3).carrier ⥤ ModuleCat.{0} k :=
    TopCat.Sheaf.forget (ModuleCat.{0} k) (projSpace k 3).carrier ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x
  change IsIso (F.map (HomologicalComplex.homologyMap (π k t) 0))
  suffices hq : ShortComplex.QuasiIso
      (F.mapShortComplex.map ((HomologicalComplex.shortComplexFunctor'
        (SheafMod k (projSpace k 3).carrier) (ComplexShape.up ℤ) (-1) 0 1).map (π k t))) by
    have hq' : QuasiIsoAt ((F.mapHomologicalComplex _).map (π k t)) 0 := by
      rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp)]
      exact hq
    have hq0 : ShortComplex.QuasiIso
        (F.mapShortComplex.map ((HomologicalComplex.shortComplexFunctor
          (SheafMod k (projSpace k 3).carrier) (ComplexShape.up ℤ) 0).map (π k t))) :=
      (quasiIsoAt_iff _ 0).mp hq'
    have hIso1 : IsIso (ShortComplex.homologyMap
        (F.mapShortComplex.map ((HomologicalComplex.shortComplexFunctor
          (SheafMod k (projSpace k 3).carrier) (ComplexShape.up ℤ) 0).map (π k t)))) :=
      hq0.isIso'
    have hnat := ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (SheafMod k (projSpace k 3).carrier)
        (ComplexShape.up ℤ) 0).map (π k t)) F
    have hcompIso : IsIso ((((HomologicalComplex.shortComplexFunctor (SheafMod k (projSpace k 3).carrier)
        (ComplexShape.up ℤ) 0).obj (K2 k t)).mapHomologyIso F).hom ≫
        F.map (ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor (SheafMod k (projSpace k 3).carrier)
            (ComplexShape.up ℤ) 0).map (π k t)))) := by
      rw [← hnat]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hIso1 inferInstance
    have : IsIso ((((HomologicalComplex.shortComplexFunctor (SheafMod k (projSpace k 3).carrier)
        (ComplexShape.up ℤ) 0).obj (K2 k t)).mapHomologyIso F).hom ≫
        F.map (HomologicalComplex.homologyMap (π k t) 0)) := hcompIso
    exact IsIso.of_isIso_comp_left
      ((((HomologicalComplex.shortComplexFunctor (SheafMod k (projSpace k 3).carrier)
        (ComplexShape.up ℤ) 0).obj (K2 k t)).mapHomologyIso F).hom)
      (F.map (HomologicalComplex.homologyMap (π k t) 0))
  let π0' : (K2 k t).X 0 ⟶ Q k t := π0 k t
  let f : F.obj ((K2 k t).X (-1)) ⟶ F.obj ((K2 k t).X 0) := F.map ((K2 k t).d (-1) 0)
  let g : F.obj ((K2 k t).X 0) ⟶ F.obj (Q k t) := F.map π0'
  have hfg : f ≫ g = 0 := by
    have hcomp : (K2 k t).d (-1) 0 ≫ π0' = 0 := K2d_m1_0_comp_π0 k t
    exact (F.map_comp ((K2 k t).d (-1) 0) π0').symm.trans (by rw [hcomp, F.map_zero])
  have := isIso_stalkPairToProd k t x
  have := isIso_stalkToTwisted k 3 t x
  have hex_surj : (∀ b : F.obj ((K2 k t).X 0), g b = 0 → ∃ a, f a = b) ∧ Function.Surjective g := by
    by_cases hmem : (MvPolynomial.X 0 : PolyRing k 3) ∈ (toSpec x).asHomogeneousIdeal ∧
        (MvPolynomial.X 1 : PolyRing k 3) ∈ (toSpec x).asHomogeneousIdeal
    · obtain ⟨y, hy⟩ := (mem_range_jFun_iff k (toSpec x)).mpr hmem
      let y' : (projSpace k 1).carrier := y
      have hy' : j k y' = x := hy
      subst hy'
      have : IsIso ((twistingSheaf k 1 t).presheaf.stalkPushforward (ModuleCat.{0} k) (j k) y') :=
        TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing (ModuleCat.{0} k)
          (isInducing_jFun k) (twistingSheaf k 1 t).presheaf y'
      have := isIso_stalkToTwisted k 1 t y'
      let eQ := asIso ((twistingSheaf k 1 t).presheaf.stalkPushforward (ModuleCat.{0} k) (j k) y' ≫
        stalkToTwisted k 1 t y')
      constructor
      · intro b hb
        have hb' : stalkPi0 k t (toSpec y') (stalkToTwisted k 3 t (j k y') b) = 0 := by
          have hc := ConcreteCategory.congr_hom (stalkPi0_comm k t y') b
          change eQ.hom (g b) = stalkPi0 k t (toSpec y') (stalkToTwisted k 3 t (j k y') b) at hc
          rw [← hc, hb]; exact map_zero eQ.hom.hom
        obtain ⟨p, hp⟩ := stalk_exact_0_on_P1 k t (toSpec y') (stalkToTwisted k 3 t (j k y') b) hb'
        obtain ⟨p₀, hp₀⟩ := (moduleCat_bijective_of_isIso (stalkPairToProd k t (j k y'))).2 p
        refine ⟨p₀, (moduleCat_bijective_of_isIso (stalkToTwisted k 3 t (j k y'))).1 ?_⟩
        have hc := ConcreteCategory.congr_hom (stalkD0_comm k t (j k y')) p₀
        change stalkToTwisted k 3 t (j k y') (f p₀) = stalkD0 k t (jFun k (toSpec y')) (stalkPairToProd k t (j k y') p₀) at hc
        rw [hc, hp₀, hp]
      · intro q
        obtain ⟨w, hw⟩ := stalkPi0_surjective k t (toSpec y') (eQ.hom q)
        obtain ⟨b, hb⟩ := (moduleCat_bijective_of_isIso (stalkToTwisted k 3 t (j k y'))).2 w
        refine ⟨b, (moduleCat_bijective_of_isIso eQ.hom).1 ?_⟩
        have hc := ConcreteCategory.congr_hom (stalkPi0_comm k t y') b
        change eQ.hom (g b) = stalkPi0 k t (toSpec y') (stalkToTwisted k 3 t (j k y') b) at hc
        rw [hc, hb, hw]
    · have hnot : (MvPolynomial.X 0 : PolyRing k 3) ∉ (toSpec x).asHomogeneousIdeal ∨
          (MvPolynomial.X 1 : PolyRing k 3) ∉ (toSpec x).asHomogeneousIdeal := by tauto
      have hQ0 : IsZero (F.obj (Q k t)) := stalkQ_isZero_of_not_mem k t x hnot
      constructor
      · intro b _
        obtain ⟨p, hp⟩ := stalkD0_surjective_of_not_mem k t (toSpec x) hnot (stalkToTwisted k 3 t x b)
        obtain ⟨p₀, hp₀⟩ := (moduleCat_bijective_of_isIso (stalkPairToProd k t x)).2 p
        refine ⟨p₀, (moduleCat_bijective_of_isIso (stalkToTwisted k 3 t x)).1 ?_⟩
        have hc := ConcreteCategory.congr_hom (stalkD0_comm k t x) p₀
        change stalkToTwisted k 3 t x (f p₀) = stalkD0 k t (toSpec x) (stalkPairToProd k t x p₀) at hc
        rw [hc, hp₀, hp]
      · intro q
        refine ⟨0, ?_⟩
        have hsub : Subsingleton (F.obj (Q k t)) := by
          refine ⟨fun a b => ?_⟩
          have hid : 𝟙 (F.obj (Q k t)) = 0 := hQ0.eq_of_src _ _
          have ha : a = 0 := by simpa using ConcreteCategory.congr_hom hid a
          have hb : b = 0 := by simpa using ConcreteCategory.congr_hom hid b
          exact ha.trans hb.symm
        exact Subsingleton.elim _ _
  have hbase := shortComplex_quasiIso_to_single_moduleCat f g hfg hex_surj.1 hex_surj.2
  let e1 : ShortComplex.mk f (0 : F.obj ((K2 k t).X 0) ⟶ 0) comp_zero ≅
      ((K2 k t).sc' (-1) 0 1).map F :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      ((F.map_isZero (isZero_zeroSheaf k _)).isoZero.symm)
      (by change 𝟙 _ ≫ f = f ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id])
      (by apply (F.map_isZero (isZero_zeroSheaf k _)).eq_of_tgt)
  let L := (HomologicalComplex.single (SheafMod k (projSpace k 3).carrier) (ComplexShape.up ℤ) 0).obj (Q k t)
  let e2 : ShortComplex.mk (0 : 0 ⟶ F.obj (Q k t)) (0 : F.obj (Q k t) ⟶ 0) comp_zero ≅
      (L.sc' (-1) 0 1).map F :=
    ShortComplex.isoMk
      ((F.map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (Q k t) (-1) (by decide))).isoZero.symm)
      (F.mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (Q k t)).symm)
      ((F.map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (Q k t) 1 (by decide))).isoZero.symm)
      (by apply (isZero_zero _).eq_of_src)
      (by apply (F.map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (Q k t) 1 (by decide))).eq_of_tgt)
  have hsq : e1.hom ≫ (F.mapShortComplex.map ((HomologicalComplex.shortComplexFunctor'
        (SheafMod k (projSpace k 3).carrier) (ComplexShape.up ℤ) (-1) 0 1).map (π k t))) =
      ({ τ₁ := 0, τ₂ := g, τ₃ := 0,
         comm₁₂ := by simp [hfg],
         comm₂₃ := by simp } :
        ShortComplex.mk f (0 : F.obj ((K2 k t).X 0) ⟶ 0) comp_zero ⟶
        ShortComplex.mk (0 : 0 ⟶ F.obj (Q k t)) (0 : F.obj (Q k t) ⟶ 0) comp_zero) ≫ e2.hom := by
    apply ShortComplex.hom_ext
    · apply (F.map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (Q k t) (-1) (by decide))).eq_of_tgt
    · change 𝟙 _ ≫ F.map ((π k t).f 0) =
        g ≫ F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (Q k t)).inv
      rw [Category.id_comp]
      have hf0 : (π k t).f 0 =
          π0' ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (Q k t)).inv :=
        HomologicalComplex.mkHomToSingle_f π0' _
      rw [hf0, F.map_comp]
    · apply (F.map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (Q k t) 1 (by decide))).eq_of_tgt
  have : ShortComplex.QuasiIso e1.hom := ShortComplex.quasiIso_of_isIso e1.hom
  have : ShortComplex.QuasiIso e2.hom := ShortComplex.quasiIso_of_isIso e2.hom
  have : ShortComplex.QuasiIso
      ({ τ₁ := 0, τ₂ := g, τ₃ := 0,
         comm₁₂ := by simp [hfg],
         comm₂₃ := by simp } :
        ShortComplex.mk f (0 : F.obj ((K2 k t).X 0) ⟶ 0) comp_zero ⟶
        ShortComplex.mk (0 : 0 ⟶ F.obj (Q k t)) (0 : F.obj (Q k t) ⟶ 0) comp_zero) := hbase
  have : ShortComplex.QuasiIso
      (e1.hom ≫ (F.mapShortComplex.map ((HomologicalComplex.shortComplexFunctor'
        (SheafMod k (projSpace k 3).carrier) (ComplexShape.up ℤ) (-1) 0 1).map (π k t)))) := by
    rw [hsq]
    exact ShortComplex.quasiIso_comp (hφ := hbase) (hφ' := ShortComplex.quasiIso_of_isIso e2.hom) _ _
  exact ShortComplex.quasiIso_of_comp_left e1.hom _

theorem quasiIso_π (k : Type) [Field k] (t : ℤ) : QuasiIso (π k t) := by
  refine ⟨fun p => ?_⟩
  by_cases h0 : p = 0
  · subst h0; exact π_quasiIsoAt_zero k t
  · let L := (HomologicalComplex.single (SheafMod k (projSpace k 3).carrier) (ComplexShape.up ℤ) 0).obj (Q k t)
    rw [quasiIsoAt_iff_exactAt' _ p
      (ShortComplex.exact_of_isZero_X₂ (L.sc p)
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (Q k t) p h0))]
    by_cases h1 : p = -1
    · subst h1; exact K2_exactAt_m1 k t
    · by_cases h2 : p = -2
      · subst h2; exact K2_exactAt_m2 k t
      · exact ShortComplex.exact_of_isZero_X₂ ((K2 k t).sc p) (K2Term_isZero_of_out k t p ⟨h0, h1, h2⟩)

end Part23

section Part4

open Limits ZeroObject
open scoped Classical

/-! ### 1. General derived-category splitting lemma -/

/-- Abstract `k`-linear biproduct splitting of `Hom(Z, X)` in any `k`-linear category `D`. -/
noncomputable def hom_split_equiv
    {k : Type} [Field k] {D : Type*} [Category D] [Preadditive D] [Linear k D]
    {Z X A B : D} (pA : X ⟶ A) (pB : X ⟶ B) (iA : A ⟶ X) (iB : B ⟶ X)
    (hiApA : iA ≫ pA = 𝟙 A) (hiApB : iA ≫ pB = 0)
    (hiBpA : iB ≫ pA = 0) (hiBpB : iB ≫ pB = 𝟙 B)
    (hsum : pA ≫ iA + pB ≫ iB = 𝟙 X) :
    (Z ⟶ X) ≃ₗ[k] (Z ⟶ A) × (Z ⟶ B) where
  toFun φ := (φ ≫ pA, φ ≫ pB)
  map_add' φ ψ := Prod.ext (Preadditive.add_comp _ _ _ _ _ _) (Preadditive.add_comp _ _ _ _ _ _)
  map_smul' c φ := Prod.ext (Linear.smul_comp _ _ _ c φ pA) (Linear.smul_comp _ _ _ c φ pB)
  invFun uv := uv.1 ≫ iA + uv.2 ≫ iB
  left_inv φ := by
    change (φ ≫ pA) ≫ iA + (φ ≫ pB) ≫ iB = φ
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, hsum, Category.comp_id]
  right_inv uv := by
    apply Prod.ext
    · change (uv.1 ≫ iA + uv.2 ≫ iB) ≫ pA = uv.1
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, hiApA, hiBpA,
        Category.comp_id, comp_zero, add_zero]
    · change (uv.1 ≫ iA + uv.2 ≫ iB) ≫ pB = uv.2
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, hiApB, hiBpB,
        comp_zero, Category.comp_id, zero_add]

/-- Transporting a biproduct splitting along isomorphisms `eA : A ≅ A'` and `eB : B ≅ B'`. -/
noncomputable def hom_split_equiv_iso
    {k : Type} [Field k] {D : Type*} [Category D] [Preadditive D] [Linear k D]
    {Z X A B A' B' : D}
    (qFst : X ⟶ A) (qSnd : X ⟶ B) (qInl : A ⟶ X) (qInr : B ⟶ X)
    (hqInlFst : qInl ≫ qFst = 𝟙 A) (hqInlSnd : qInl ≫ qSnd = 0)
    (hqInrFst : qInr ≫ qFst = 0) (hqInrSnd : qInr ≫ qSnd = 𝟙 B)
    (hqSum : qFst ≫ qInl + qSnd ≫ qInr = 𝟙 X)
    (eA : A ≅ A') (eB : B ≅ B') :
    (Z ⟶ X) ≃ₗ[k] (Z ⟶ A') × (Z ⟶ B') :=
  hom_split_equiv (qFst ≫ eA.hom) (qSnd ≫ eB.hom) (eA.inv ≫ qInl) (eB.inv ≫ qInr)
    (by rw [Category.assoc, ← Category.assoc qInl, hqInlFst, Category.id_comp, eA.inv_hom_id])
    (by rw [Category.assoc, ← Category.assoc qInl, hqInlSnd, zero_comp, comp_zero])
    (by rw [Category.assoc, ← Category.assoc qInr, hqInrFst, zero_comp, comp_zero])
    (by rw [Category.assoc, ← Category.assoc qInr, hqInrSnd, Category.id_comp, eB.inv_hom_id])
    (by rw [Category.assoc, eA.hom_inv_id_assoc, Category.assoc, eB.hom_inv_id_assoc, hqSum])

/-- If a cochain complex `K` splits as `A ⊕ B[1]` at the chain level and `πA : A → Q₀[0]`,
`πB : B → Q₁[0]` are quasi-isomorphisms, then `ℍ⁰(Y, K) ≃ₗ[k] H⁰(Y, Q₀) × H¹(Y, Q₁)`. -/
noncomputable def hypercohomology_split_equiv
    {k : Type} [Field k] {Y : TopCat.{0}}
    {K A B : CochainComplex (SheafMod k Y) ℤ}
    {Q₀ Q₁ : SheafMod k Y}
    (inl : A ⟶ K) (inr : B⟦(1 : ℤ)⟧ ⟶ K)
    (fst : K ⟶ A) (snd : K ⟶ B⟦(1 : ℤ)⟧)
    (hinl_fst : inl ≫ fst = 𝟙 A)
    (hinl_snd : inl ≫ snd = 0)
    (hinr_fst : inr ≫ fst = 0)
    (hinr_snd : inr ≫ snd = 𝟙 (B⟦(1 : ℤ)⟧))
    (htotal : fst ≫ inl + snd ≫ inr = 𝟙 K)
    (πA : A ⟶ (HomologicalComplex.single (SheafMod k Y) (ComplexShape.up ℤ) 0).obj Q₀)
    (πB : B ⟶ (HomologicalComplex.single (SheafMod k Y) (ComplexShape.up ℤ) 0).obj Q₁)
    (hπA : QuasiIso πA) (hπB : QuasiIso πB) :
    hypercohomology k Y K 0 ≃ₗ[k]
      sheafCohomology k Y Q₀ 0 × sheafCohomology k Y Q₁ 1 := by
  letI := HasDerivedCategory.standard (SheafMod k Y)
  have hIsoA : IsIso (DerivedCategory.Q.map πA) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := SheafMod k Y) πA).mpr hπA
  have hIsoB : IsIso (DerivedCategory.Q.map πB) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := SheafMod k Y) πB).mpr hπB
  let S0 := shiftFunctor (DerivedCategory (SheafMod k Y)) (0 : ℤ)
  let S1 := shiftFunctor (DerivedCategory (SheafMod k Y)) (1 : ℤ)
  let eA := S0.mapIso (@asIso _ _ _ _ (DerivedCategory.Q.map πA) hIsoA)
  let eB0 := (DerivedCategory.Q.commShiftIso (1 : ℤ)).app B ≪≫
    S1.mapIso (@asIso _ _ _ _ (DerivedCategory.Q.map πB) hIsoB)
  let eB := (shiftFunctorZero (DerivedCategory (SheafMod k Y)) ℤ).app
    (DerivedCategory.Q.obj (B⟦(1 : ℤ)⟧)) ≪≫ eB0
  exact hom_split_equiv_iso
    (S0.map (DerivedCategory.Q.map fst))
    (S0.map (DerivedCategory.Q.map snd))
    (S0.map (DerivedCategory.Q.map inl))
    (S0.map (DerivedCategory.Q.map inr))
    (by rw [← S0.map_comp, ← DerivedCategory.Q.map_comp, hinl_fst, DerivedCategory.Q.map_id, S0.map_id])
    (by rw [← S0.map_comp, ← DerivedCategory.Q.map_comp, hinl_snd, DerivedCategory.Q.map_zero, S0.map_zero])
    (by rw [← S0.map_comp, ← DerivedCategory.Q.map_comp, hinr_fst, DerivedCategory.Q.map_zero, S0.map_zero])
    (by rw [← S0.map_comp, ← DerivedCategory.Q.map_comp, hinr_snd, DerivedCategory.Q.map_id, S0.map_id])
    (by rw [← S0.map_comp, ← S0.map_comp, ← S0.map_add, ← DerivedCategory.Q.map_comp,
      ← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_add, htotal,
      DerivedCategory.Q.map_id, S0.map_id])
    eA eB

/-! ### 2. Mayer–Vietoris short exact sequence on `Y` via extension-by-zero sheaves -/

section MayerVietoris

variable (k : Type) [Field k]

/-- Vector space `k` if `P` holds, and `0` if `¬ P`. -/
abbrev PropK (P : Prop) : Type := PLift P → k

/-- Canonical `k`-linear map `PropK k P →ₗ[k] PropK k Q` (extension by zero when `P → Q`). -/
noncomputable def propKMap {P Q : Prop} : PropK k P →ₗ[k] PropK k Q where
  toFun f := fun _ => if h : P then f ⟨h⟩ else 0
  map_add' a b := by funext _; by_cases h : P <;> simp [h]
  map_smul' c a := by funext _; by_cases h : P <;> simp [h]

@[simp] lemma propKMap_apply {P Q : Prop} (f : PropK k P) (hq : PLift Q) :
    propKMap k f hq = if h : P then f ⟨h⟩ else 0 := rfl

lemma propKMap_self {P : Prop} (f : PropK k P) : propKMap k f = f := by
  funext ⟨h⟩; simp [propKMap, h]

lemma propKMap_comp {P Q R : Prop} (hPQ : P → Q) (f : PropK k P) :
    propKMap k (Q := R) (propKMap k (Q := Q) f) = propKMap k f := by
  funext ⟨hR⟩
  by_cases hP : P
  · simp [propKMap, hP, hPQ hP]
  · by_cases hQ : Q <;> simp [propKMap, hP, hQ]

/-- For an open set `W ⊆ Y`, the presheaf sending `V` to `k` if `V ≤ W` and `0` otherwise. -/
noncomputable def extZeroPresheaf (Y : TopCat.{0}) (W : Opens Y) :
    TopCat.Presheaf (ModuleCat.{0} k) Y where
  obj V := ModuleCat.of k (PropK k (V.unop ≤ W))
  map _i := ModuleCat.ofHom (propKMap k)
  map_id _U := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
    exact propKMap_self k f
  map_comp {U V _T} i _j := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
    exact (propKMap_comp k (fun hU => le_trans i.unop.le hU) f).symm

/-- Inclusion morphism `extZeroPresheaf k Y W₁ ⟶ extZeroPresheaf k Y W₂` for `W₁ ≤ W₂`. -/
noncomputable def extZeroIncl (Y : TopCat.{0}) {W₁ W₂ : Opens Y} (h : W₁ ≤ W₂) :
    extZeroPresheaf k Y W₁ ⟶ extZeroPresheaf k Y W₂ where
  app _V := ModuleCat.ofHom (propKMap k)
  naturality U V i := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
    let f' : PropK k (U.unop ≤ W₁) := f
    have h1 := propKMap_comp k (P := U.unop ≤ W₁) (Q := V.unop ≤ W₁) (R := V.unop ≤ W₂)
      (fun hU => le_trans i.unop.le hU) f'
    have h2 := propKMap_comp k (P := U.unop ≤ W₁) (Q := U.unop ≤ W₂) (R := V.unop ≤ W₂)
      (fun hU => le_trans hU h) f'
    exact h1.trans h2.symm

/-- Isomorphism `extZeroPresheaf k Y ⊤ ≅ const k`. -/
noncomputable def extZeroTopIso (Y : TopCat.{0}) :
    extZeroPresheaf k Y ⊤ ≅ (Functor.const (Opens Y)ᵒᵖ).obj (ModuleCat.of k k) where
  hom :=
    { app := fun _ => ModuleCat.ofHom
        { toFun := fun f => f ⟨le_top⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun U V _i => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
        let f' : PropK k (U.unop ≤ ⊤) := f
        change propKMap k (Q := V.unop ≤ ⊤) f' ⟨le_top⟩ = f' ⟨le_top⟩
        simp [propKMap] }
  inv :=
    { app := fun _ => ModuleCat.ofHom
        { toFun := fun c _ => c
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun U V _i => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro c; funext ⟨_⟩
        change c = propKMap k (P := U.unop ≤ ⊤) (Q := V.unop ≤ ⊤) (fun _ => c) ⟨le_top⟩
        simp [propKMap] }
  hom_inv_id := by
    ext U : 2
    apply LinearMap.ext; intro f; funext ⟨_⟩; rfl
  inv_hom_id := by
    ext U : 2
    apply LinearMap.ext; intro c; rfl

/-- Universal property of `extZeroPresheaf k Y W`: presheaf morphisms into `P` correspond
bijectively to sections `P(W)`. -/
noncomputable def extZeroHomEquiv (Y : TopCat.{0}) (W : Opens Y)
    (P : TopCat.Presheaf (ModuleCat.{0} k) Y) :
    (extZeroPresheaf k Y W ⟶ P) ≃ P.obj (op W) where
  toFun α := α.app (op W) (fun _ => (1 : k))
  invFun s :=
    { app := fun V => ModuleCat.ofHom
        { toFun := fun f => if hV : V.unop ≤ W then f ⟨hV⟩ • P.map (homOfLE hV).op s else 0
          map_add' := fun f g => by by_cases hV : V.unop ≤ W <;> simp [hV, add_smul]
          map_smul' := fun c f => by by_cases hV : V.unop ≤ W <;> simp [hV, mul_smul] }
      naturality := fun U V i => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
        let f' : PropK k (U.unop ≤ W) := f
        change (if hV : V.unop ≤ W then propKMap k f' ⟨hV⟩ • P.map (homOfLE hV).op s else 0) =
          P.map i (if hU : U.unop ≤ W then f' ⟨hU⟩ • P.map (homOfLE hU).op s else 0)
        by_cases hU : U.unop ≤ W
        · have hV : V.unop ≤ W := le_trans i.unop.le hU
          rw [dif_pos hV, dif_pos hU, propKMap_apply, dif_pos hU, map_smul]
          congr 1
          have hcomp : (homOfLE hV : V.unop ⟶ W).op = (homOfLE hU : U.unop ⟶ W).op ≫ i := rfl
          rw [hcomp, P.map_comp]
          rfl
        · rw [dif_neg hU, map_zero]
          by_cases hV : V.unop ≤ W
          · rw [dif_pos hV, propKMap_apply, dif_neg hU, zero_smul]
          · rw [dif_neg hV] }
  left_inv α := by
    ext V : 2
    apply LinearMap.ext; intro f
    let f' : PropK k (V ≤ W) := f
    change (if hV : V ≤ W then f' ⟨hV⟩ • P.map (homOfLE hV).op (α.app (op W) (fun _ => 1)) else 0) =
      α.app (op V) f'
    by_cases hV : V ≤ W
    · rw [dif_pos hV]
      have hnat := ConcreteCategory.congr_hom (α.naturality (homOfLE hV).op) (fun _ => (1 : k))
      change α.app (op V) ((extZeroPresheaf k Y W).map (homOfLE hV).op (fun _ => 1)) =
        P.map (homOfLE hV).op (α.app (op W) (fun _ => 1)) at hnat
      rw [← hnat, ← map_smul]
      congr 1
      funext ⟨hV'⟩
      change f' ⟨hV⟩ * propKMap k (fun _ : PLift (W ≤ W) => (1 : k)) ⟨hV'⟩ = f' ⟨hV'⟩
      simp [propKMap]
    · rw [dif_neg hV]
      have hf : f' = (0 : PropK k (V ≤ W)) := funext fun ⟨h⟩ => absurd h hV
      exact (map_zero (α.app (op V)).hom).symm.trans (congr_arg (α.app (op V)) hf.symm)
  right_inv s := by
    change (if hW : W ≤ W then (1 : k) • P.map (homOfLE hW).op s else 0) = s
    rw [dif_pos le_rfl]
    change (1 : k) • P.map (𝟙 (op W)) s = s
    rw [P.map_id, one_smul]
    rfl

lemma extZeroHomEquiv_incl (Y : TopCat.{0}) {W₁ W₂ : Opens Y} (h : W₁ ≤ W₂)
    (P : TopCat.Presheaf (ModuleCat.{0} k) Y) (α : extZeroPresheaf k Y W₂ ⟶ P) :
    extZeroHomEquiv k Y W₁ P (extZeroIncl k Y h ≫ α) =
      P.map (homOfLE h).op (extZeroHomEquiv k Y W₂ P α) := by
  have hnat := ConcreteCategory.congr_hom (α.naturality (homOfLE h).op) (fun _ => (1 : k))
  change α.app (op W₁) ((extZeroPresheaf k Y W₂).map (homOfLE h).op (fun _ => 1)) =
    P.map (homOfLE h).op (α.app (op W₂) (fun _ => 1)) at hnat
  change α.app (op W₁) (propKMap k (fun _ : PLift (W₁ ≤ W₁) => (1 : k))) =
    P.map (homOfLE h).op (α.app (op W₂) (fun _ => 1))
  rw [← hnat]
  congr 1
  funext ⟨h1⟩
  change propKMap k (fun _ : PLift (W₁ ≤ W₁) => (1 : k)) ⟨h1⟩ =
    propKMap k (fun _ : PLift (W₂ ≤ W₂) => (1 : k)) ⟨h1⟩
  simp [propKMap]

/-- Stalk evaluation `((extZeroPresheaf k Y W).stalk x) ⟶ PropK k (x ∈ W)`. -/
noncomputable def stalkExtZeroMap (Y : TopCat.{0}) (W : Opens Y) (x : Y) :
    (extZeroPresheaf k Y W).stalk x ⟶ ModuleCat.of k (PropK k (x ∈ W)) :=
  colimit.desc _
    { pt := ModuleCat.of k (PropK k (x ∈ W))
      ι :=
        { app := fun _U => ModuleCat.ofHom (propKMap k)
          naturality := fun U V i => by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
            let f' : PropK k (U.unop.1 ≤ W) := f
            have hle : V.unop.1 ≤ U.unop.1 := i.unop.le
            exact propKMap_comp k (P := U.unop.1 ≤ W) (Q := V.unop.1 ≤ W) (R := x ∈ W)
              (fun hU => le_trans hle hU) f' } }

lemma germ_stalkExtZeroMap (Y : TopCat.{0}) (W : Opens Y) (x : Y)
    (U : Opens Y) (hx : x ∈ U) (f : PropK k (U ≤ W)) :
    stalkExtZeroMap k Y W x ((extZeroPresheaf k Y W).germ U x hx f) = propKMap k f := by
  have h := colimit.ι_desc
    ({ pt := ModuleCat.of k (PropK k (x ∈ W))
       ι :=
         { app := fun _V => ModuleCat.ofHom (propKMap k)
           naturality := fun U V i => by
             apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
             let f' : PropK k (U.unop.1 ≤ W) := f
             have hle : V.unop.1 ≤ U.unop.1 := i.unop.le
             exact propKMap_comp k (P := U.unop.1 ≤ W) (Q := V.unop.1 ≤ W) (R := x ∈ W)
               (fun hU => le_trans hle hU) f' } } :
      Cocone ((OpenNhds.inclusion x).op ⋙ extZeroPresheaf k Y W))
    (op ⟨U, hx⟩)
  exact ConcreteCategory.congr_hom h f

lemma isIso_stalkExtZeroMap (Y : TopCat.{0}) (W : Opens Y) (x : Y) :
    IsIso (stalkExtZeroMap k Y W x) := by
  have hinj : Function.Injective (stalkExtZeroMap k Y W x) := by
    intro a b hab
    have hsub : stalkExtZeroMap k Y W x (a - b) = 0 := by
      rw [map_sub, hab]; exact sub_self (stalkExtZeroMap k Y W x b)
    suffices h0 : a - b = 0 from sub_eq_zero.mp h0
    obtain ⟨U, hxU, f, hf⟩ := TopCat.Presheaf.exists_germ_eq (extZeroPresheaf k Y W) (a - b)
    rw [← hf] at hsub ⊢
    let f' : PropK k (U ≤ W) := f
    have h1 : propKMap k (Q := x ∈ W) f' = 0 :=
      (germ_stalkExtZeroMap k Y W x U hxU f').symm.trans hsub
    have hf0 : f' = 0 := by
      funext ⟨hU⟩
      have := congr_fun h1 ⟨hU hxU⟩
      simpa [propKMap, hU] using this
    exact (congr_arg ((extZeroPresheaf k Y W).germ U x hxU) hf0).trans (map_zero _)
  have hsurj : Function.Surjective (stalkExtZeroMap k Y W x) := by
    intro g
    by_cases hxW : x ∈ W
    · refine ⟨(extZeroPresheaf k Y W).germ W x hxW (fun _ => g ⟨hxW⟩), ?_⟩
      rw [germ_stalkExtZeroMap]
      funext ⟨_⟩; simp [propKMap]
    · refine ⟨0, ?_⟩
      funext ⟨h⟩; exact absurd h hxW
  have : Mono (stalkExtZeroMap k Y W x) := (ModuleCat.mono_iff_injective _).mpr hinj
  have : Epi (stalkExtZeroMap k Y W x) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-- Concrete pair presheaf `extZeroPresheaf U₀ × extZeroPresheaf U₁`. -/
noncomputable def pairExtZeroPresheaf (Y : TopCat.{0}) (U₀ U₁ : Opens Y) :
    TopCat.Presheaf (ModuleCat.{0} k) Y where
  obj V := ModuleCat.of k (PropK k (V.unop ≤ U₀) × PropK k (V.unop ≤ U₁))
  map _i := ModuleCat.ofHom
    { toFun := fun p => (propKMap k p.1, propKMap k p.2)
      map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
  map_id _U := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
    exact Prod.ext (propKMap_self k p.1) (propKMap_self k p.2)
  map_comp {U V _T} i _j := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
    exact Prod.ext
      (propKMap_comp k (fun hU => le_trans i.unop.le hU) p.1).symm
      (propKMap_comp k (fun hU => le_trans i.unop.le hU) p.2).symm

/-- Mayer–Vietoris presheaf map `extZero (U₀ ⊓ U₁) ⟶ extZero U₀ × extZero U₁`. -/
noncomputable def mvFPre (Y : TopCat.{0}) (U₀ U₁ : Opens Y) :
    extZeroPresheaf k Y (U₀ ⊓ U₁) ⟶ pairExtZeroPresheaf k Y U₀ U₁ where
  app _V := ModuleCat.ofHom
    { toFun := fun a => (propKMap k a, -(propKMap k a))
      map_add' := fun a b => by
        apply Prod.ext
        · exact map_add _ _ _
        · change -(propKMap k (a + b)) = -(propKMap k a) + -(propKMap k b)
          rw [map_add, neg_add]
      map_smul' := fun c a => by
        apply Prod.ext
        · exact map_smul _ _ _
        · change -(propKMap k (c • a)) = c • -(propKMap k a)
          rw [map_smul, smul_neg] }
  naturality U V i := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
    let a' : PropK k (U.unop ≤ U₀ ⊓ U₁) := a
    apply Prod.ext
    · exact (propKMap_comp k (P := U.unop ≤ U₀ ⊓ U₁) (Q := V.unop ≤ U₀ ⊓ U₁) (R := V.unop ≤ U₀)
        (fun hU => le_trans i.unop.le hU) a').trans
        (propKMap_comp k (P := U.unop ≤ U₀ ⊓ U₁) (Q := U.unop ≤ U₀) (R := V.unop ≤ U₀)
        (fun hU => le_trans hU inf_le_left) a').symm
    · have h := (propKMap_comp k (P := U.unop ≤ U₀ ⊓ U₁) (Q := V.unop ≤ U₀ ⊓ U₁) (R := V.unop ≤ U₁)
        (fun hU => le_trans i.unop.le hU) a').trans
        (propKMap_comp k (P := U.unop ≤ U₀ ⊓ U₁) (Q := U.unop ≤ U₁) (R := V.unop ≤ U₁)
        (fun hU => le_trans hU inf_le_right) a').symm
      change -(propKMap k (propKMap k a')) = propKMap k (-(propKMap k a'))
      rw [map_neg]
      exact congr_arg Neg.neg h

/-- Mayer–Vietoris presheaf map `extZero U₀ × extZero U₁ ⟶ extZero ⊤`. -/
noncomputable def mvGPre (Y : TopCat.{0}) (U₀ U₁ : Opens Y) :
    pairExtZeroPresheaf k Y U₀ U₁ ⟶ extZeroPresheaf k Y ⊤ where
  app _V := ModuleCat.ofHom
    { toFun := fun p => propKMap k p.1 + propKMap k p.2
      map_add' := fun a b => by
        change propKMap k (a.1 + b.1) + propKMap k (a.2 + b.2) =
          (propKMap k a.1 + propKMap k a.2) + (propKMap k b.1 + propKMap k b.2)
        rw [map_add, map_add]; abel
      map_smul' := fun c a => by
        change propKMap k (c • a.1) + propKMap k (c • a.2) =
          c • (propKMap k a.1 + propKMap k a.2)
        rw [map_smul, map_smul, smul_add] }
  naturality U V i := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
    let p' : PropK k (U.unop ≤ U₀) × PropK k (U.unop ≤ U₁) := p
    have h0 := (propKMap_comp k (P := U.unop ≤ U₀) (Q := V.unop ≤ U₀) (R := V.unop ≤ ⊤)
      (fun hU => le_trans i.unop.le hU) p'.1).trans
      (propKMap_comp k (P := U.unop ≤ U₀) (Q := U.unop ≤ ⊤) (R := V.unop ≤ ⊤)
      (fun (_ : U.unop ≤ U₀) => (le_top : U.unop ≤ ⊤)) p'.1).symm
    have h1 := (propKMap_comp k (P := U.unop ≤ U₁) (Q := V.unop ≤ U₁) (R := V.unop ≤ ⊤)
      (fun hU => le_trans i.unop.le hU) p'.2).trans
      (propKMap_comp k (P := U.unop ≤ U₁) (Q := U.unop ≤ ⊤) (R := V.unop ≤ ⊤)
      (fun (_ : U.unop ≤ U₁) => (le_top : U.unop ≤ ⊤)) p'.2).symm
    change propKMap k (propKMap k p'.1) + propKMap k (propKMap k p'.2) =
      propKMap k (propKMap k p'.1 + propKMap k p'.2)
    rw [map_add]
    exact congr_arg₂ (· + ·) h0 h1

lemma mvFPre_comp_mvGPre (Y : TopCat.{0}) (U₀ U₁ : Opens Y) :
    mvFPre k Y U₀ U₁ ≫ mvGPre k Y U₀ U₁ = 0 := by
  ext V : 2
  apply LinearMap.ext; intro a
  change propKMap k (propKMap k a) + propKMap k (-(propKMap k a)) = 0
  rw [map_neg, add_neg_eq_zero,
    propKMap_comp k (fun h => le_trans h inf_le_left) a,
    propKMap_comp k (fun h => le_trans h inf_le_right) a]

/-- Universal property of `pairExtZeroPresheaf`: morphisms into `P` correspond to `P(U₀) × P(U₁)`. -/
noncomputable def pairExtZeroHomEquiv (Y : TopCat.{0}) (U₀ U₁ : Opens Y)
    (P : TopCat.Presheaf (ModuleCat.{0} k) Y) :
    (pairExtZeroPresheaf k Y U₀ U₁ ⟶ P) ≃ P.obj (op U₀) × P.obj (op U₁) where
  toFun β := (β.app (op U₀) (fun _ => 1, 0), β.app (op U₁) (0, fun _ => 1))
  invFun s :=
    { app := fun V => ModuleCat.ofHom
        { toFun := fun p =>
            ((extZeroHomEquiv k Y U₀ P).symm s.1).app V p.1 +
            ((extZeroHomEquiv k Y U₁ P).symm s.2).app V p.2
          map_add' := fun a b => by
            let f0 := ((extZeroHomEquiv k Y U₀ P).symm s.1).app V
            let f1 := ((extZeroHomEquiv k Y U₁ P).symm s.2).app V
            let a0 : (extZeroPresheaf k Y U₀).obj V := a.1
            let b0 : (extZeroPresheaf k Y U₀).obj V := b.1
            let a1 : (extZeroPresheaf k Y U₁).obj V := a.2
            let b1 : (extZeroPresheaf k Y U₁).obj V := b.2
            change f0 (a0 + b0) + f1 (a1 + b1) = (f0 a0 + f1 a1) + (f0 b0 + f1 b1)
            rw [map_add, map_add]; abel
          map_smul' := fun c a => by
            let f0 := ((extZeroHomEquiv k Y U₀ P).symm s.1).app V
            let f1 := ((extZeroHomEquiv k Y U₁ P).symm s.2).app V
            let a0 : (extZeroPresheaf k Y U₀).obj V := a.1
            let a1 : (extZeroPresheaf k Y U₁).obj V := a.2
            change f0 (c • a0) + f1 (c • a1) = c • (f0 a0 + f1 a1)
            rw [map_smul, map_smul, smul_add] }
      naturality := fun U V i => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
        have h0 := ConcreteCategory.congr_hom (((extZeroHomEquiv k Y U₀ P).symm s.1).naturality i) p.1
        have h1 := ConcreteCategory.congr_hom (((extZeroHomEquiv k Y U₁ P).symm s.2).naturality i) p.2
        change ((extZeroHomEquiv k Y U₀ P).symm s.1).app V (propKMap k p.1) +
            ((extZeroHomEquiv k Y U₁ P).symm s.2).app V (propKMap k p.2) =
          P.map i (((extZeroHomEquiv k Y U₀ P).symm s.1).app U p.1 +
            ((extZeroHomEquiv k Y U₁ P).symm s.2).app U p.2)
        rw [map_add]
        exact congr_arg₂ (· + ·) h0 h1 }
  left_inv β := by
    let β₀ : extZeroPresheaf k Y U₀ ⟶ P :=
      { app := fun V => ModuleCat.ofHom
          { toFun := fun a => β.app V (a, 0)
            map_add' := fun a b => by
              have h := map_add (β.app V).hom ((a, 0) : (pairExtZeroPresheaf k Y U₀ U₁).obj V) (b, 0)
              have heq : (((a, 0) : PropK k (V.unop ≤ U₀) × PropK k (V.unop ≤ U₁)) + (b, 0)) =
                  (a + b, 0) := by ext <;> simp
              exact (congr_arg (β.app V).hom heq.symm).trans h
            map_smul' := fun c a => by
              have h := map_smul (β.app V).hom c ((a, 0) : (pairExtZeroPresheaf k Y U₀ U₁).obj V)
              have heq : (c • ((a, 0) : PropK k (V.unop ≤ U₀) × PropK k (V.unop ≤ U₁))) =
                  (c • a, 0) := by ext <;> simp
              exact (congr_arg (β.app V).hom heq.symm).trans h }
        naturality := fun U V i => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
          have h := ConcreteCategory.congr_hom (β.naturality i) (a, 0)
          change β.app V (propKMap k a, propKMap k (0 : PropK k (U.unop ≤ U₁))) =
            P.map i (β.app U (a, 0)) at h
          rwa [map_zero] at h }
    let β₁ : extZeroPresheaf k Y U₁ ⟶ P :=
      { app := fun V => ModuleCat.ofHom
          { toFun := fun b => β.app V (0, b)
            map_add' := fun a b => by
              have h := map_add (β.app V).hom ((0, a) : (pairExtZeroPresheaf k Y U₀ U₁).obj V) (0, b)
              have heq : (((0, a) : PropK k (V.unop ≤ U₀) × PropK k (V.unop ≤ U₁)) + (0, b)) =
                  (0, a + b) := by ext <;> simp
              exact (congr_arg (β.app V).hom heq.symm).trans h
            map_smul' := fun c a => by
              have h := map_smul (β.app V).hom c ((0, a) : (pairExtZeroPresheaf k Y U₀ U₁).obj V)
              have heq : (c • ((0, a) : PropK k (V.unop ≤ U₀) × PropK k (V.unop ≤ U₁))) =
                  (0, c • a) := by ext <;> simp
              exact (congr_arg (β.app V).hom heq.symm).trans h }
        naturality := fun U V i => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro b
          have h := ConcreteCategory.congr_hom (β.naturality i) (0, b)
          change β.app V (propKMap k (0 : PropK k (U.unop ≤ U₀)), propKMap k b) =
            P.map i (β.app U (0, b)) at h
          rwa [map_zero] at h }
    have h0 : (extZeroHomEquiv k Y U₀ P).symm (β.app (op U₀) (fun _ => 1, 0)) = β₀ :=
      (extZeroHomEquiv k Y U₀ P).left_inv β₀
    have h1 : (extZeroHomEquiv k Y U₁ P).symm (β.app (op U₁) (0, fun _ => 1)) = β₁ :=
      (extZeroHomEquiv k Y U₁ P).left_inv β₁
    ext V : 2
    apply LinearMap.ext; intro p
    change ((extZeroHomEquiv k Y U₀ P).symm (β.app (op U₀) (fun _ => 1, 0))).app (op V) p.1 +
      ((extZeroHomEquiv k Y U₁ P).symm (β.app (op U₁) (0, fun _ => 1))).app (op V) p.2 = β.app (op V) p
    rw [h0, h1]
    have h := map_add (β.app (op V)).hom ((p.1, 0) : (pairExtZeroPresheaf k Y U₀ U₁).obj (op V)) (0, p.2)
    have hp : ((p.1, 0) : PropK k (V ≤ U₀) × PropK k (V ≤ U₁)) + (0, p.2) = p := by
      apply Prod.ext
      · exact add_zero p.1
      · exact zero_add p.2
    exact h.symm.trans (congr_arg (β.app (op V)).hom hp)
  right_inv s := by
    apply Prod.ext
    · change ((extZeroHomEquiv k Y U₀ P).symm s.1).app (op U₀) (fun _ => 1) +
        ((extZeroHomEquiv k Y U₁ P).symm s.2).app (op U₀) 0 = s.1
      rw [map_zero (((extZeroHomEquiv k Y U₁ P).symm s.2).app (op U₀)).hom, add_zero]
      exact (extZeroHomEquiv k Y U₀ P).right_inv s.1
    · change ((extZeroHomEquiv k Y U₀ P).symm s.1).app (op U₁) 0 +
        ((extZeroHomEquiv k Y U₁ P).symm s.2).app (op U₁) (fun _ => 1) = s.2
      rw [map_zero (((extZeroHomEquiv k Y U₀ P).symm s.1).app (op U₁)).hom, zero_add]
      exact (extZeroHomEquiv k Y U₁ P).right_inv s.2

lemma extZeroHomEquiv_mvFPre (Y : TopCat.{0}) (U₀ U₁ : Opens Y)
    (P : TopCat.Presheaf (ModuleCat.{0} k) Y) (β : pairExtZeroPresheaf k Y U₀ U₁ ⟶ P) :
    extZeroHomEquiv k Y (U₀ ⊓ U₁) P (mvFPre k Y U₀ U₁ ≫ β) =
      P.map (homOfLE inf_le_left).op (pairExtZeroHomEquiv k Y U₀ U₁ P β).1 -
      P.map (homOfLE inf_le_right).op (pairExtZeroHomEquiv k Y U₀ U₁ P β).2 := by
  let s := pairExtZeroHomEquiv k Y U₀ U₁ P β
  have hβ : β = (pairExtZeroHomEquiv k Y U₀ U₁ P).symm s :=
    ((pairExtZeroHomEquiv k Y U₀ U₁ P).left_inv β).symm
  rw [hβ]
  let f0 := ((extZeroHomEquiv k Y U₀ P).symm s.1).app (op (U₀ ⊓ U₁))
  let f1 := ((extZeroHomEquiv k Y U₁ P).symm s.2).app (op (U₀ ⊓ U₁))
  let g0 : (extZeroPresheaf k Y U₀).obj (op (U₀ ⊓ U₁)) :=
    propKMap k (fun _ : PLift (U₀ ⊓ U₁ ≤ U₀ ⊓ U₁) => (1 : k))
  let g1 : (extZeroPresheaf k Y U₁).obj (op (U₀ ⊓ U₁)) :=
    propKMap k (fun _ : PLift (U₀ ⊓ U₁ ≤ U₀ ⊓ U₁) => (1 : k))
  change f0 g0 + f1 (-g1) = _
  rw [map_neg, ← sub_eq_add_neg]
  have h0 := extZeroHomEquiv_incl k Y (inf_le_left : U₀ ⊓ U₁ ≤ U₀) P ((extZeroHomEquiv k Y U₀ P).symm s.1)
  have h1 := extZeroHomEquiv_incl k Y (inf_le_right : U₀ ⊓ U₁ ≤ U₁) P ((extZeroHomEquiv k Y U₁ P).symm s.2)
  rw [(extZeroHomEquiv k Y U₀ P).apply_symm_apply s.1] at h0
  rw [(extZeroHomEquiv k Y U₁ P).apply_symm_apply s.2] at h1
  rw [(pairExtZeroHomEquiv k Y U₀ U₁ P).apply_symm_apply s]
  exact congr_arg₂ (· - ·) h0 h1

/-- Stalk evaluation for `pairExtZeroPresheaf`. -/
noncomputable def stalkPairExtZeroMap (Y : TopCat.{0}) (U₀ U₁ : Opens Y) (x : Y) :
    (pairExtZeroPresheaf k Y U₀ U₁).stalk x ⟶
      ModuleCat.of k (PropK k (x ∈ U₀) × PropK k (x ∈ U₁)) :=
  colimit.desc _
    { pt := ModuleCat.of k (PropK k (x ∈ U₀) × PropK k (x ∈ U₁))
      ι :=
        { app := fun U => ModuleCat.ofHom
            { toFun := fun (p : PropK k (U.unop.1 ≤ U₀) × PropK k (U.unop.1 ≤ U₁)) =>
                (propKMap k p.1, propKMap k p.2)
              map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)
              map_smul' := fun _ _ => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
          naturality := fun U V i => by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
            let p' : PropK k (U.unop.1 ≤ U₀) × PropK k (U.unop.1 ≤ U₁) := p
            have hle : V.unop.1 ≤ U.unop.1 := i.unop.le
            exact Prod.ext
              (propKMap_comp k (P := U.unop.1 ≤ U₀) (Q := V.unop.1 ≤ U₀) (R := x ∈ U₀)
                (fun hU => le_trans hle hU) p'.1)
              (propKMap_comp k (P := U.unop.1 ≤ U₁) (Q := V.unop.1 ≤ U₁) (R := x ∈ U₁)
                (fun hU => le_trans hle hU) p'.2) } }

lemma germ_stalkPairExtZeroMap (Y : TopCat.{0}) (U₀ U₁ : Opens Y) (x : Y)
    (U : Opens Y) (hx : x ∈ U) (p : PropK k (U ≤ U₀) × PropK k (U ≤ U₁)) :
    stalkPairExtZeroMap k Y U₀ U₁ x ((pairExtZeroPresheaf k Y U₀ U₁).germ U x hx p) =
      (propKMap k p.1, propKMap k p.2) := by
  have h := colimit.ι_desc
    ({ pt := ModuleCat.of k (PropK k (x ∈ U₀) × PropK k (x ∈ U₁))
       ι :=
         { app := fun V => ModuleCat.ofHom
             { toFun := fun (p : PropK k (V.unop.1 ≤ U₀) × PropK k (V.unop.1 ≤ U₁)) =>
                 (propKMap k p.1, propKMap k p.2)
               map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)
               map_smul' := fun _ _ => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
           naturality := fun U V i => by
             apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
             let p' : PropK k (U.unop.1 ≤ U₀) × PropK k (U.unop.1 ≤ U₁) := p
             have hle : V.unop.1 ≤ U.unop.1 := i.unop.le
             exact Prod.ext
               (propKMap_comp k (P := U.unop.1 ≤ U₀) (Q := V.unop.1 ≤ U₀) (R := x ∈ U₀)
                 (fun hU => le_trans hle hU) p'.1)
               (propKMap_comp k (P := U.unop.1 ≤ U₁) (Q := V.unop.1 ≤ U₁) (R := x ∈ U₁)
                 (fun hU => le_trans hle hU) p'.2) } } :
      Cocone ((OpenNhds.inclusion x).op ⋙ pairExtZeroPresheaf k Y U₀ U₁))
    (op ⟨U, hx⟩)
  exact ConcreteCategory.congr_hom h p

lemma isIso_stalkPairExtZeroMap (Y : TopCat.{0}) (U₀ U₁ : Opens Y) (x : Y) :
    IsIso (stalkPairExtZeroMap k Y U₀ U₁ x) := by
  have hinj : Function.Injective (stalkPairExtZeroMap k Y U₀ U₁ x) := by
    intro a b hab
    have hsub : stalkPairExtZeroMap k Y U₀ U₁ x (a - b) = 0 := by
      rw [map_sub, hab]; exact sub_self (stalkPairExtZeroMap k Y U₀ U₁ x b)
    suffices h0 : a - b = 0 from sub_eq_zero.mp h0
    obtain ⟨U, hxU, p, hp⟩ := TopCat.Presheaf.exists_germ_eq (pairExtZeroPresheaf k Y U₀ U₁) (a - b)
    rw [← hp] at hsub ⊢
    let p' : PropK k (U ≤ U₀) × PropK k (U ≤ U₁) := p
    have h1 : (propKMap k (Q := x ∈ U₀) p'.1, propKMap k (Q := x ∈ U₁) p'.2) = 0 :=
      (germ_stalkPairExtZeroMap k Y U₀ U₁ x U hxU p').symm.trans hsub
    have hp1 : p'.1 = 0 := by
      funext ⟨hU⟩
      have := congr_fun (congr_arg Prod.fst h1) ⟨hU hxU⟩
      simpa [propKMap, hU] using this
    have hp2 : p'.2 = 0 := by
      funext ⟨hU⟩
      have := congr_fun (congr_arg Prod.snd h1) ⟨hU hxU⟩
      simpa [propKMap, hU] using this
    have hp0 : p' = 0 := Prod.ext hp1 hp2
    exact (congr_arg ((pairExtZeroPresheaf k Y U₀ U₁).germ U x hxU) hp0).trans (map_zero _)
  have hsurj : Function.Surjective (stalkPairExtZeroMap k Y U₀ U₁ x) := by
    rintro ⟨g₀, g₁⟩
    by_cases h0 : x ∈ U₀
    · by_cases h1 : x ∈ U₁
      · have h01 : x ∈ U₀ ⊓ U₁ := ⟨h0, h1⟩
        refine ⟨(pairExtZeroPresheaf k Y U₀ U₁).germ (U₀ ⊓ U₁) x h01
          (fun _ => g₀ ⟨h0⟩, fun _ => g₁ ⟨h1⟩), ?_⟩
        rw [germ_stalkPairExtZeroMap]
        exact Prod.ext
          (by funext ⟨_⟩; simp [propKMap, inf_le_left])
          (by funext ⟨_⟩; simp [propKMap, inf_le_right])
      · refine ⟨(pairExtZeroPresheaf k Y U₀ U₁).germ U₀ x h0 (fun _ => g₀ ⟨h0⟩, 0), ?_⟩
        rw [germ_stalkPairExtZeroMap]
        exact Prod.ext
          (by funext ⟨_⟩; simp [propKMap])
          (by funext ⟨h⟩; exact absurd h h1)
    · by_cases h1 : x ∈ U₁
      · refine ⟨(pairExtZeroPresheaf k Y U₀ U₁).germ U₁ x h1 (0, fun _ => g₁ ⟨h1⟩), ?_⟩
        rw [germ_stalkPairExtZeroMap]
        exact Prod.ext
          (by funext ⟨h⟩; exact absurd h h0)
          (by funext ⟨_⟩; simp [propKMap])
      · refine ⟨0, ?_⟩
        rw [map_zero]
        exact Prod.ext
          (by funext ⟨h⟩; exact absurd h h0)
          (by funext ⟨h⟩; exact absurd h h1)
  have : Mono (stalkPairExtZeroMap k Y U₀ U₁ x) := (ModuleCat.mono_iff_injective _).mpr hinj
  have : Epi (stalkPairExtZeroMap k Y U₀ U₁ x) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

lemma stalkFunctor_preservesZero (Y : TopCat.{0}) (x : Y) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x).PreservesZeroMorphisms :=
  ⟨fun A B => by
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hxU
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
    change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x).map 0 (A.germ U x hxU s) = 0
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    exact map_zero _⟩

/-- The Mayer–Vietoris short complex of sheaves on `Y` for an open cover `U₀ ⊔ U₁ = ⊤`. -/
noncomputable def mvShortComplex (Y : TopCat.{0}) (U₀ U₁ : Opens Y) :
    ShortComplex (SheafMod k Y) :=
  let L := presheafToSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} k)
  ShortComplex.mk (L.map (mvFPre k Y U₀ U₁)) (L.map (mvGPre k Y U₀ U₁)) (by
    exact (L.map_comp (mvFPre k Y U₀ U₁) (mvGPre k Y U₀ U₁)).symm.trans (by
      rw [mvFPre_comp_mvGPre]
      apply ((sheafificationAdjunction (Opens.grothendieckTopology Y) (ModuleCat.{0} k)).homEquiv _ _).injective
      simp; rfl))

/-- If `U₀ ⊔ U₁ = ⊤`, then `mvShortComplex k Y U₀ U₁` is short exact! -/
lemma mvShortComplex_shortExact (Y : TopCat.{0}) (U₀ U₁ : Opens Y) (hcov : U₀ ⊔ U₁ = ⊤) :
    (mvShortComplex k Y U₀ U₁).ShortExact := by
  let S := mvShortComplex k Y U₀ U₁
  let Spre := ShortComplex.mk (mvFPre k Y U₀ U₁) (mvGPre k Y U₀ U₁) (mvFPre_comp_mvGPre k Y U₀ U₁)
  have hstalk : ∀ x : Y,
      (S.map (TopCat.Sheaf.forget (ModuleCat.{0} k) Y ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x)).ShortExact := by
    intro x
    let Fx := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x
    have : Fx.PreservesZeroMorphisms := stalkFunctor_preservesZero k Y x
    have hIso1 : IsIso (Fx.map (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) Spre.X₁)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} k) Spre.X₁
    have hIso2 : IsIso (Fx.map (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) Spre.X₂)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} k) Spre.X₂
    have hIso3 : IsIso (Fx.map (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) Spre.X₃)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} k) Spre.X₃
    let adj := sheafificationAdjunction (Opens.grothendieckTopology Y) (ModuleCat.{0} k)
    let eSh : Spre.map Fx ≅ S.map (TopCat.Sheaf.forget (ModuleCat.{0} k) Y ⋙ Fx) :=
      ShortComplex.isoMk
        (@asIso _ _ _ _ (Fx.map (adj.unit.app Spre.X₁)) hIso1)
        (@asIso _ _ _ _ (Fx.map (adj.unit.app Spre.X₂)) hIso2)
        (@asIso _ _ _ _ (Fx.map (adj.unit.app Spre.X₃)) hIso3)
        (by
          change Fx.map (adj.unit.app Spre.X₁) ≫
              Fx.map ((sheafToPresheaf _ _).map ((presheafToSheaf _ _).map Spre.f)) =
            Fx.map Spre.f ≫ Fx.map (adj.unit.app Spre.X₂)
          rw [← Fx.map_comp, ← Fx.map_comp]
          exact congr_arg Fx.map (adj.unit.naturality Spre.f).symm)
        (by
          change Fx.map (adj.unit.app Spre.X₂) ≫
              Fx.map ((sheafToPresheaf _ _).map ((presheafToSheaf _ _).map Spre.g)) =
            Fx.map Spre.g ≫ Fx.map (adj.unit.app Spre.X₃)
          rw [← Fx.map_comp, ← Fx.map_comp]
          exact congr_arg Fx.map (adj.unit.naturality Spre.g).symm)
    let fM : ModuleCat.of k (PropK k (x ∈ U₀ ⊓ U₁)) ⟶
        ModuleCat.of k (PropK k (x ∈ U₀) × PropK k (x ∈ U₁)) :=
      ModuleCat.ofHom
        { toFun := fun a => (propKMap k a, -(propKMap k a))
          map_add' := fun a b => by
            apply Prod.ext
            · exact map_add _ _ _
            · change -(propKMap k (a + b)) = -(propKMap k a) + -(propKMap k b)
              rw [map_add, neg_add]
          map_smul' := fun c a => by
            apply Prod.ext
            · exact map_smul _ _ _
            · change -(propKMap k (c • a)) = c • -(propKMap k a)
              rw [map_smul, smul_neg] }
    let gM : ModuleCat.of k (PropK k (x ∈ U₀) × PropK k (x ∈ U₁)) ⟶
        ModuleCat.of k (PropK k (x ∈ (⊤ : Opens Y))) :=
      ModuleCat.ofHom
        { toFun := fun p => propKMap k p.1 + propKMap k p.2
          map_add' := fun a b => by
            change propKMap k (a.1 + b.1) + propKMap k (a.2 + b.2) =
              (propKMap k a.1 + propKMap k a.2) + (propKMap k b.1 + propKMap k b.2)
            rw [map_add, map_add]; abel
          map_smul' := fun c a => by
            change propKMap k (c • a.1) + propKMap k (c • a.2) =
              c • (propKMap k a.1 + propKMap k a.2)
            rw [map_smul, map_smul, smul_add] }
    have hfgM : fM ≫ gM = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      change propKMap k (propKMap k a) + propKMap k (-(propKMap k a)) = 0
      rw [map_neg, add_neg_eq_zero,
        propKMap_comp k (fun h => h.1) a,
        propKMap_comp k (fun h => h.2) a]
    let SM := ShortComplex.mk fM gM hfgM
    have hIsoM1 := isIso_stalkExtZeroMap k Y (U₀ ⊓ U₁) x
    have hIsoM2 := isIso_stalkPairExtZeroMap k Y U₀ U₁ x
    have hIsoM3 := isIso_stalkExtZeroMap k Y ⊤ x
    let eM : Spre.map Fx ≅ SM :=
      ShortComplex.isoMk
        (@asIso _ _ _ _ (stalkExtZeroMap k Y (U₀ ⊓ U₁) x) hIsoM1)
        (@asIso _ _ _ _ (stalkPairExtZeroMap k Y U₀ U₁ x) hIsoM2)
        (@asIso _ _ _ _ (stalkExtZeroMap k Y ⊤ x) hIsoM3)
        (by
          apply TopCat.Presheaf.stalk_hom_ext
          intro U hxU
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
          let a' : PropK k (U ≤ U₀ ⊓ U₁) := a
          change fM (stalkExtZeroMap k Y (U₀ ⊓ U₁) x ((extZeroPresheaf k Y (U₀ ⊓ U₁)).germ U x hxU a')) =
            stalkPairExtZeroMap k Y U₀ U₁ x ((Fx.map (mvFPre k Y U₀ U₁))
              ((extZeroPresheaf k Y (U₀ ⊓ U₁)).germ U x hxU a'))
          rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
            germ_stalkExtZeroMap k Y (U₀ ⊓ U₁) x U hxU a',
            germ_stalkPairExtZeroMap k Y U₀ U₁ x U hxU ((mvFPre k Y U₀ U₁).app (op U) a')]
          apply Prod.ext
          · exact (propKMap_comp k (P := U ≤ U₀ ⊓ U₁) (Q := x ∈ U₀ ⊓ U₁) (R := x ∈ U₀)
              (fun h => h hxU) a').trans
              (propKMap_comp k (P := U ≤ U₀ ⊓ U₁) (Q := U ≤ U₀) (R := x ∈ U₀)
                (fun h => le_trans h inf_le_left) a').symm
          · change -(propKMap k (propKMap k a')) = propKMap k (-(propKMap k a'))
            rw [map_neg]
            exact congr_arg Neg.neg
              ((propKMap_comp k (P := U ≤ U₀ ⊓ U₁) (Q := x ∈ U₀ ⊓ U₁) (R := x ∈ U₁)
                (fun h => h hxU) a').trans
                (propKMap_comp k (P := U ≤ U₀ ⊓ U₁) (Q := U ≤ U₁) (R := x ∈ U₁)
                  (fun h => le_trans h inf_le_right) a').symm))
        (by
          apply TopCat.Presheaf.stalk_hom_ext
          intro U hxU
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
          let p' : PropK k (U ≤ U₀) × PropK k (U ≤ U₁) := p
          change gM (stalkPairExtZeroMap k Y U₀ U₁ x ((pairExtZeroPresheaf k Y U₀ U₁).germ U x hxU p')) =
            stalkExtZeroMap k Y ⊤ x ((Fx.map (mvGPre k Y U₀ U₁))
              ((pairExtZeroPresheaf k Y U₀ U₁).germ U x hxU p'))
          rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
            germ_stalkPairExtZeroMap k Y U₀ U₁ x U hxU p',
            germ_stalkExtZeroMap k Y ⊤ x U hxU ((mvGPre k Y U₀ U₁).app (op U) p')]
          change propKMap k (propKMap k p'.1) + propKMap k (propKMap k p'.2) =
            propKMap k (propKMap k p'.1 + propKMap k p'.2)
          rw [map_add]
          exact congr_arg₂ (· + ·)
            ((propKMap_comp k (P := U ≤ U₀) (Q := x ∈ U₀) (R := x ∈ ⊤) (fun h => h hxU) p'.1).trans
              (propKMap_comp k (P := U ≤ U₀) (Q := U ≤ ⊤) (R := x ∈ ⊤) (fun (_ : U ≤ U₀) => (le_top : U ≤ ⊤)) p'.1).symm)
            ((propKMap_comp k (P := U ≤ U₁) (Q := x ∈ U₁) (R := x ∈ ⊤) (fun h => h hxU) p'.2).trans
              (propKMap_comp k (P := U ≤ U₁) (Q := U ≤ ⊤) (R := x ∈ ⊤) (fun (_ : U ≤ U₁) => (le_top : U ≤ ⊤)) p'.2).symm))
    have hcovx : x ∈ U₀ ∨ x ∈ U₁ := by
      have : x ∈ U₀ ⊔ U₁ := by rw [hcov]; trivial
      exact this
    have hSM_mono : Mono SM.f := by
      rw [ModuleCat.mono_iff_injective]
      intro a b hab
      funext ⟨hx⟩
      have h1 := congr_fun (congr_arg Prod.fst hab) ⟨hx.1⟩
      change propKMap k a ⟨hx.1⟩ = propKMap k b ⟨hx.1⟩ at h1
      simpa [propKMap, hx] using h1
    have hSM_epi : Epi SM.g := by
      rw [ModuleCat.epi_iff_surjective]
      intro c
      rcases hcovx with h0 | h1
      · refine ⟨(fun _ => c ⟨trivial⟩, 0), ?_⟩
        funext ⟨_⟩
        change propKMap k (fun _ : PLift (x ∈ U₀) => c ⟨trivial⟩) ⟨trivial⟩ +
          propKMap k (0 : PropK k (x ∈ U₁)) ⟨trivial⟩ = c ⟨trivial⟩
        simp [propKMap, h0]
      · refine ⟨(0, fun _ => c ⟨trivial⟩), ?_⟩
        funext ⟨_⟩
        change propKMap k (0 : PropK k (x ∈ U₀)) ⟨trivial⟩ +
          propKMap k (fun _ : PLift (x ∈ U₁) => c ⟨trivial⟩) ⟨trivial⟩ = c ⟨trivial⟩
        simp [propKMap, h1]
    have hSM_exact : SM.Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      rintro ⟨p₀, p₁⟩ hp
      have hp' := congr_fun hp ⟨trivial⟩
      change propKMap k p₀ ⟨trivial⟩ + propKMap k p₁ ⟨trivial⟩ = 0 at hp'
      by_cases h0 : x ∈ U₀
      · by_cases h1 : x ∈ U₁
        · have h01 : x ∈ U₀ ⊓ U₁ := ⟨h0, h1⟩
          simp only [propKMap_apply, dif_pos h0, dif_pos h1] at hp'
          refine ⟨fun _ => p₀ ⟨h0⟩, Prod.ext ?_ ?_⟩
          · funext ⟨_⟩
            change propKMap k (fun _ : PLift (x ∈ U₀ ⊓ U₁) => p₀ ⟨h0⟩) ⟨h0⟩ = p₀ ⟨h0⟩
            simp [propKMap, h01]
          · funext ⟨_⟩
            change -(propKMap k (fun _ : PLift (x ∈ U₀ ⊓ U₁) => p₀ ⟨h0⟩) ⟨h1⟩) = p₁ ⟨h1⟩
            simp only [propKMap_apply, dif_pos h01]
            exact neg_eq_of_add_eq_zero_right hp'
        · simp only [propKMap_apply, dif_pos h0, dif_neg h1, add_zero] at hp'
          refine ⟨0, Prod.ext ?_ ?_⟩
          · funext ⟨_⟩; simp [hp']
          · funext ⟨h⟩; exact absurd h h1
      · have h1 : x ∈ U₁ := hcovx.resolve_left h0
        simp only [propKMap_apply, dif_neg h0, dif_pos h1, zero_add] at hp'
        refine ⟨0, Prod.ext ?_ ?_⟩
        · funext ⟨h⟩; exact absurd h h0
        · funext ⟨_⟩; simp [hp']
    have hSM : SM.ShortExact := ShortComplex.ShortExact.mk' hSM_exact hSM_mono hSM_epi
    exact ShortComplex.shortExact_of_iso (eM.symm ≪≫ eSh) hSM
  have hS_exact : S.Exact :=
    (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mpr (fun x => (hstalk x).exact)
  have hS_mono : Mono S.f := by
    let Zf : ShortComplex (SheafMod k Y) := ShortComplex.mk (0 : 0 ⟶ S.X₁) S.f zero_comp
    rw [← Zf.exact_iff_mono rfl, TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    have := stalkFunctor_preservesZero k Y x
    rw [(Zf.map _).exact_iff_mono (by change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x).map 0 = 0; exact Functor.map_zero _ _ _)]
    exact (hstalk x).mono_f
  have hS_epi : Epi S.g := by
    let Zg : ShortComplex (SheafMod k Y) := ShortComplex.mk S.g (0 : S.X₃ ⟶ 0) comp_zero
    rw [← Zg.exact_iff_epi rfl, TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    have := stalkFunctor_preservesZero k Y x
    rw [(Zg.map _).exact_iff_epi (by change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x).map 0 = 0; exact Functor.map_zero _ _ _)]
    exact (hstalk x).epi_g
  exact ShortComplex.ShortExact.mk' hS_exact hS_mono hS_epi

/-- Mayer–Vietoris nonvanishing criterion: if `U₀ ⊔ U₁ = ⊤` and `s₀₁ ∈ F(U₀ ⊓ U₁)` is not of the
form `res s₀ - res s₁`, then `H¹(Y, F)` has a nonzero element! -/
lemma exists_ne_zero_sheafCohomology_one_of_not_coboundary
    (Y : TopCat.{0}) (U₀ U₁ : Opens Y) (hcov : U₀ ⊔ U₁ = ⊤)
    (F : SheafMod k Y)
    (s₀₁ : F.obj.obj (op (U₀ ⊓ U₁)))
    (hnot : ∀ (s₀ : F.obj.obj (op U₀)) (s₁ : F.obj.obj (op U₁)),
      F.obj.map (homOfLE inf_le_left).op s₀ - F.obj.map (homOfLE inf_le_right).op s₁ ≠ s₀₁) :
    ∃ v : sheafCohomology k Y F 1, v ≠ 0 := by
  let _ := HasDerivedCategory.standard (SheafMod k Y)
  let S := mvShortComplex k Y U₀ U₁
  have hS : S.ShortExact := mvShortComplex_shortExact k Y U₀ U₁ hcov
  let adj := sheafificationAdjunction (Opens.grothendieckTopology Y) (ModuleCat.{0} k)
  let α : S.X₁ ⟶ F := (adj.homEquiv (extZeroPresheaf k Y (U₀ ⊓ U₁)) F).symm
    ((extZeroHomEquiv k Y (U₀ ⊓ U₁) F.obj).symm s₀₁)
  let v0 : (DerivedCategory.singleFunctor (SheafMod k Y) 0).obj S.X₃ ⟶
      ((DerivedCategory.singleFunctor (SheafMod k Y) 0).obj F)⟦(1 : ℤ)⟧ :=
    hS.singleδ ≫ ((DerivedCategory.singleFunctor (SheafMod k Y) 0).map α)⟦(1 : ℤ)⟧'
  have hv0_ne : v0 ≠ 0 := by
    intro hv0
    have hrot2 := Pretriangulated.rot_of_distTriang _
      (Pretriangulated.rot_of_distTriang _ hS.singleTriangle_distinguished)
    obtain ⟨w, hw⟩ := Pretriangulated.Triangle.yoneda_exact₂ _ hrot2
      (((DerivedCategory.singleFunctor (SheafMod k Y) 0).map α)⟦(1 : ℤ)⟧') hv0
    let w0 : ((DerivedCategory.singleFunctor (SheafMod k Y) 0).obj S.X₂)⟦(1 : ℤ)⟧ ⟶
        ((DerivedCategory.singleFunctor (SheafMod k Y) 0).obj F)⟦(1 : ℤ)⟧ := w
    let w1 : ((DerivedCategory.singleFunctor (SheafMod k Y) 0).obj S.X₂)⟦(1 : ℤ)⟧ ⟶
        ((DerivedCategory.singleFunctor (SheafMod k Y) 0).obj F)⟦(1 : ℤ)⟧ := -w0
    let w' : (DerivedCategory.singleFunctor (SheafMod k Y) 0).obj S.X₂ ⟶
        (DerivedCategory.singleFunctor (SheafMod k Y) 0).obj F :=
      (shiftFunctor (DerivedCategory (SheafMod k Y)) (1 : ℤ)).preimage w1
    have hw' : (DerivedCategory.singleFunctor (SheafMod k Y) 0).map α =
        (DerivedCategory.singleFunctor (SheafMod k Y) 0).map S.f ≫ w' := by
      apply (shiftFunctor (DerivedCategory (SheafMod k Y)) (1 : ℤ)).map_injective
      rw [Functor.map_comp]
      dsimp only [w']
      rw [Functor.map_preimage]
      change ((DerivedCategory.singleFunctor (SheafMod k Y) 0).map α)⟦(1 : ℤ)⟧' =
        ((DerivedCategory.singleFunctor (SheafMod k Y) 0).map S.f)⟦(1 : ℤ)⟧' ≫ (-w0)
      rw [Preadditive.comp_neg, ← Preadditive.neg_comp]
      exact hw
    let β : S.X₂ ⟶ F := (DerivedCategory.singleFunctor (SheafMod k Y) 0).preimage w'
    have hcomp : S.f ≫ β = α := by
      apply (DerivedCategory.singleFunctor (SheafMod k Y) 0).map_injective
      rw [Functor.map_comp]
      dsimp only [β]
      rw [Functor.map_preimage]
      exact hw'.symm
    have hpre : mvFPre k Y U₀ U₁ ≫ adj.homEquiv (pairExtZeroPresheaf k Y U₀ U₁) F β =
        (extZeroHomEquiv k Y (U₀ ⊓ U₁) F.obj).symm s₀₁ := by
      have hnat := adj.homEquiv_naturality_left (mvFPre k Y U₀ U₁) β
      exact hnat.symm.trans
        ((congr_arg (adj.homEquiv (extZeroPresheaf k Y (U₀ ⊓ U₁)) F) hcomp).trans
          ((adj.homEquiv _ F).apply_symm_apply _))
    let s := pairExtZeroHomEquiv k Y U₀ U₁ F.obj (adj.homEquiv (pairExtZeroPresheaf k Y U₀ U₁) F β)
    have heq := extZeroHomEquiv_mvFPre k Y U₀ U₁ F.obj
      (adj.homEquiv (pairExtZeroPresheaf k Y U₀ U₁) F β)
    rw [hpre, (extZeroHomEquiv k Y (U₀ ⊓ U₁) F.obj).apply_symm_apply] at heq
    exact hnot s.1 s.2 heq.symm
  let eTop : S.X₃ ≅ constSheafOne k Y :=
    (presheafToSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} k)).mapIso (extZeroTopIso k Y)
  let eQ : ((DerivedCategory.singleFunctor (SheafMod k Y) 0).obj F)⟦(1 : ℤ)⟧ ≅
      (DerivedCategory.Q.obj
        ((HomologicalComplex.single (SheafMod k Y) (ComplexShape.up ℤ) 0).obj F))⟦(1 : ℤ)⟧ :=
    (shiftFunctor (DerivedCategory (SheafMod k Y)) (1 : ℤ)).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ (C := SheafMod k Y) 0).app F)
  let v : sheafCohomology k Y F 1 :=
    (DerivedCategory.singleFunctor (SheafMod k Y) 0).map eTop.inv ≫ v0 ≫ eQ.hom
  refine ⟨v, fun hv => hv0_ne ?_⟩
  have h1 := congr_arg (fun φ =>
    (DerivedCategory.singleFunctor (SheafMod k Y) 0).map eTop.hom ≫ φ ≫ eQ.inv) hv
  have h2 : (DerivedCategory.singleFunctor (SheafMod k Y) 0).map eTop.hom ≫ v ≫ eQ.inv = v0 := by
    dsimp only [v]
    rw [Category.assoc, Category.assoc, eQ.hom_inv_id, Category.comp_id, ← Category.assoc,
      ← (DerivedCategory.singleFunctor (SheafMod k Y) 0).map_comp, eTop.hom_inv_id,
      (DerivedCategory.singleFunctor (SheafMod k Y) 0).map_id, Category.id_comp]
  rw [h2] at h1
  exact h1.trans (by
    change (DerivedCategory.singleFunctor (SheafMod k Y) 0).map eTop.hom ≫
      (0 : (DerivedCategory.singleFunctor (SheafMod k Y) 0).obj (constSheafOne k Y) ⟶ _) ≫ eQ.inv = 0
    rw [zero_comp, comp_zero])

end MayerVietoris

/-! ### 3. Linear-algebra contradiction -/

/-- Over any field `k`, `k` is not linearly equivalent to `k × V` when `V` has a nonzero vector. -/
lemma not_equiv_prod_of_ne_zero {k : Type} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (v : V) (hv : v ≠ 0) :
    ¬ Nonempty (k ≃ₗ[k] k × V) := by
  rintro ⟨e⟩
  let φ := e.symm
  let a : k := φ (1, 0)
  let b : k := φ (0, v)
  have hzero : φ (b, -(a • v)) = 0 := by
    have hsplit : ((b, -(a • v)) : k × V) = b • (1, 0) + (-a) • (0, v) := by
      apply Prod.ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul]
    change b * a + (-a) * b = 0
    ring
  have hpair : ((b, -(a • v)) : k × V) = 0 := φ.injective (hzero.trans (map_zero φ).symm)
  have hb0 : b = 0 := congr_arg Prod.fst hpair
  have hav0 : -(a • v) = 0 := congr_arg Prod.snd hpair
  have ha0 : a = 0 := (smul_eq_zero.mp (neg_eq_zero.mp hav0)).resolve_right hv
  have h10 : ((1, 0) : k × V) = 0 := φ.injective (ha0.trans (map_zero φ).symm)
  exact one_ne_zero (congr_arg Prod.fst h10)


/-- Convert an element of `twistedStalk k 1 0 x` to `HomogeneousLocalization.AtPrime`. -/
noncomputable def twistedStalkZeroToHomLoc (k : Type) [Field k]
    (x : ProjectiveSpectrum (polyGrading k 1)) (z : twistedStalk k 1 0 x) :
    HomogeneousLocalization.AtPrime (polyGrading k 1) x.asHomogeneousIdeal.toIdeal :=
  letI := x.isPrime
  let h := z.2
  let a := h.choose
  let b := h.choose_spec.choose
  let r := h.choose_spec.choose_spec.choose
  let q := h.choose_spec.choose_spec.choose_spec.choose
  let hq := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hab := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hab' : a = b := by omega
  HomogeneousLocalization.mk ⟨b, ⟨r.1, hab' ▸ r.2⟩, q, hq⟩

lemma twistedStalkZeroToHomLoc_val (k : Type) [Field k]
    (x : ProjectiveSpectrum (polyGrading k 1)) (z : twistedStalk k 1 0 x) :
    (twistedStalkZeroToHomLoc k x z).val = z.1 := by
  let _ := x.isPrime
  exact z.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.symm

/-- Every section in `twistedSections k 1 0 U` defines a section of `Proj.structureSheaf` on `U`. -/
noncomputable def twistedZeroToStructure (k : Type) [Field k]
    (U : Opens (projSpace k 1).carrier) (s : twistedSections k 1 0 U) :
    Γ(projSpace k 1, U) :=
  ⟨fun x => twistedStalkZeroToHomLoc k x.1 (s.1 x),
   fun x => by
     rcases s.2 x with ⟨V, hxV, hVU, a, b, r, q, hq, hab, eqV⟩
     have hab' : a = b := by omega
     refine ⟨V, hxV, hVU, b, ⟨r.1, hab' ▸ r.2⟩, q, hq, fun y => ?_⟩
     apply HomogeneousLocalization.val_injective
     let _ := y.1.isPrime
     exact (twistedStalkZeroToHomLoc_val k y.1 (s.1 (hVU y))).trans (eqV y)⟩

lemma twistedZeroToStructure_val (k : Type) [Field k]
    (U : Opens (projSpace k 1).carrier) (s : twistedSections k 1 0 U) (x : U) :
    ((twistedZeroToStructure k U s).val x).val = (s.1 x).1 :=
  twistedStalkZeroToHomLoc_val k x.1 (s.1 x)

/-- Multiply a section of `𝒪_{ℙ¹}(-2)` on `U` by `X i ^ 2` to get a section of `𝒪_{ℙ¹}(0)`. -/
noncomputable def mulXiSqSection (k : Type) [Field k] (i : Fin 2)
    (U : Opens (projSpace k 1).carrier) (s : twistedSections k 1 (-2) U) :
    twistedSections k 1 0 U :=
  have hXi2 : (MvPolynomial.X i ^ 2 : PolyRing k 1) ∈ polyGrading k 1 2 := by
    simpa using (MvPolynomial.isHomogeneous_X k i).pow 2
  ⟨fun x =>
    letI := x.1.isPrime
    ⟨Localization.mk (MvPolynomial.X i ^ 2 : PolyRing k 1) 1 * (s.1 x).1, by
      rcases (s.1 x).2 with ⟨a, b, r, q, hq, hab, hval⟩
      have hmul_mem : MvPolynomial.X i ^ 2 * r.1 ∈ polyGrading k 1 (a + 2) := by
        simpa [add_comm] using SetLike.GradedMul.mul_mem hXi2 r.2
      refine ⟨a + 2, b, ⟨MvPolynomial.X i ^ 2 * r.1, hmul_mem⟩, q, hq, by omega, ?_⟩
      rw [hval, Localization.mk_mul, one_mul]⟩,
   fun x => by
     rcases s.2 x with ⟨V, hxV, hVU, a, b, r, q, hq, hab, eqV⟩
     have hmul_mem : MvPolynomial.X i ^ 2 * r.1 ∈ polyGrading k 1 (a + 2) := by
       simpa [add_comm] using SetLike.GradedMul.mul_mem hXi2 r.2
     refine ⟨V, hxV, hVU, a + 2, b, ⟨MvPolynomial.X i ^ 2 * r.1, hmul_mem⟩, q, hq, by omega, fun y => ?_⟩
     let _ := y.1.isPrime
     change Localization.mk (MvPolynomial.X i ^ 2) 1 * (s.1 (hVU y)).1 = _
     rw [eqV y, Localization.mk_mul, one_mul]⟩

/-- On `basicOpen (X i) ⊆ ℙ¹_k`, any section `s` of `𝒪_{ℙ¹}(-2)` evaluates at the generic point
`η` to `r / X i ^ (a + 2)` with `r` homogeneous of degree `a`. -/
lemma twistedSections_m2_basicOpen (k : Type) [Field k] (i : Fin 2)
    (s : twistedSections k 1 (-2) (ProjectiveSpectrum.basicOpen (polyGrading k 1) (MvPolynomial.X i))) :
    ∃ (a : ℕ) (r : PolyRing k 1), r ∈ polyGrading k 1 a ∧
      let _ := (genericPointP1 k).isPrime
      (s.1 ⟨genericPointP1 k, MvPolynomial.X_ne_zero i⟩).1 =
        Localization.mk r
          (⟨MvPolynomial.X i ^ (a + 2),
            fun hm => MvPolynomial.X_ne_zero i ((genericPointP1 k).isPrime.mem_of_pow_mem (a + 2) hm)⟩ :
            (genericPointP1 k).asHomogeneousIdeal.toIdeal.primeCompl) := by
  let Ui : Opens (projSpace k 1).carrier :=
    ProjectiveSpectrum.basicOpen (polyGrading k 1) (MvPolynomial.X i)
  have hXi : (MvPolynomial.X i : PolyRing k 1) ∈ polyGrading k 1 1 := MvPolynomial.isHomogeneous_X k i
  let s' : twistedSections k 1 0 Ui := mulXiSqSection k i Ui s
  let sec := twistedZeroToStructure k Ui s'
  let aw := (Proj.basicOpenIsoAway (polyGrading k 1) (MvPolynomial.X i) hXi Nat.zero_lt_one).inv sec
  obtain ⟨a, r, hr, haw⟩ := HomogeneousLocalization.Away.mk_surjective (polyGrading k 1) hXi aw
  refine ⟨a, r, by simpa using hr, ?_⟩
  let _ := (genericPointP1 k).isPrime
  have hη : genericPointP1 k ∈ Ui := MvPolynomial.X_ne_zero i
  have hsec_eq : (sec.val ⟨genericPointP1 k, hη⟩).val =
      Localization.mk r
        (⟨MvPolynomial.X i ^ a,
          fun hm => MvPolynomial.X_ne_zero i ((genericPointP1 k).isPrime.mem_of_pow_mem a hm)⟩ :
          (genericPointP1 k).asHomogeneousIdeal.toIdeal.primeCompl) := by
    have h := congr_arg (fun t =>
        ((t : Γ(projSpace k 1, Proj.basicOpen (polyGrading k 1) (MvPolynomial.X i))).val
          ⟨genericPointP1 k, hη⟩).val)
      (Iso.inv_hom_id_apply
        (Proj.basicOpenIsoAway (polyGrading k 1) (MvPolynomial.X i) hXi Nat.zero_lt_one) sec)
    change ((Proj.awayToSection (polyGrading k 1) (MvPolynomial.X i) aw).val
      ⟨genericPointP1 k, hη⟩).val = (sec.val ⟨genericPointP1 k, hη⟩).val at h
    rw [← h, ← haw]
    rfl
  have hmul : Localization.mk (MvPolynomial.X i ^ 2 : PolyRing k 1) 1 *
      (s.1 ⟨genericPointP1 k, hη⟩).1 =
      Localization.mk r
        (⟨MvPolynomial.X i ^ a,
          fun hm => MvPolynomial.X_ne_zero i ((genericPointP1 k).isPrime.mem_of_pow_mem a hm)⟩ :
          (genericPointP1 k).asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← hsec_eq]
    exact (twistedZeroToStructure_val k Ui s' ⟨genericPointP1 k, hη⟩).symm
  have hinv_mem : (MvPolynomial.X i ^ 2 : PolyRing k 1) ∈ (genericPointP1 k).asHomogeneousIdeal.toIdeal.primeCompl :=
    fun hm => MvPolynomial.X_ne_zero i ((genericPointP1 k).isPrime.mem_of_pow_mem 2 hm)
  let d2 : (genericPointP1 k).asHomogeneousIdeal.toIdeal.primeCompl := ⟨MvPolynomial.X i ^ 2, hinv_mem⟩
  have h1 := congr_arg (fun z => Localization.mk (1 : PolyRing k 1) d2 * z) hmul
  dsimp only at h1
  rw [← mul_assoc, Localization.mk_mul, one_mul, mul_one,
    show Localization.mk (MvPolynomial.X i ^ 2 : PolyRing k 1) d2 = 1 from Localization.mk_self d2,
    one_mul, Localization.mk_mul, one_mul] at h1
  refine h1.trans ?_
  congr 1
  apply Subtype.ext
  change (MvPolynomial.X i : PolyRing k 1) ^ 2 * (MvPolynomial.X i : PolyRing k 1) ^ a =
    (MvPolynomial.X i : PolyRing k 1) ^ (a + 2)
  ring

/-- Open cover `U₀ = D₊(x₀) ∪ D₊(x₁) ∪ D₊(x₂)` and `U₁ = D₊(x₃)` of `ℙ³_k`. -/
noncomputable def U₀P3 (k : Type) [Field k] : Opens (projSpace k 3).carrier :=
  ProjectiveSpectrum.basicOpen (polyGrading k 3) (MvPolynomial.X 0) ⊔
  ProjectiveSpectrum.basicOpen (polyGrading k 3) (MvPolynomial.X 1) ⊔
  ProjectiveSpectrum.basicOpen (polyGrading k 3) (MvPolynomial.X 2)

noncomputable def U₁P3 (k : Type) [Field k] : Opens (projSpace k 3).carrier :=
  ProjectiveSpectrum.basicOpen (polyGrading k 3) (MvPolynomial.X 3)

lemma U₀P3_sup_U₁P3 (k : Type) [Field k] : U₀P3 k ⊔ U₁P3 k = ⊤ := by
  apply le_antisymm le_top
  intro x _
  by_contra hnot
  have hx0 : (MvPolynomial.X 0 : PolyRing k 3) ∈ x.asHomogeneousIdeal := by
    by_contra h; exact hnot (Or.inl (Or.inl (Or.inl h)))
  have hx1 : (MvPolynomial.X 1 : PolyRing k 3) ∈ x.asHomogeneousIdeal := by
    by_contra h; exact hnot (Or.inl (Or.inl (Or.inr h)))
  have hx2 : (MvPolynomial.X 2 : PolyRing k 3) ∈ x.asHomogeneousIdeal := by
    by_contra h; exact hnot (Or.inl (Or.inr h))
  have hx3 : (MvPolynomial.X 3 : PolyRing k 3) ∈ x.asHomogeneousIdeal := by
    by_contra h; exact hnot (Or.inr h)
  apply x.not_irrelevant_le
  intro g hg
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hg
  classical
  rw [← DirectSum.sum_support_decompose (polyGrading k 3) g]
  apply Ideal.sum_mem
  intro r _
  by_cases hr : r = 0
  · subst hr
    have h0 : (DirectSum.decompose (polyGrading k 3) g 0 : PolyRing k 3) = 0 := by
      simpa [GradedRing.proj_apply] using hg
    rw [h0]; exact Ideal.zero_mem _
  · have hhom := (DirectSum.decompose (polyGrading k 3) g r).2
    rw [MvPolynomial.as_sum (DirectSum.decompose (polyGrading k 3) g r : PolyRing k 3)]
    apply Ideal.sum_mem
    intro m hm
    have hdeg : Finsupp.weight (1 : Fin 4 → ℕ) m = r := hhom (MvPolynomial.mem_support_iff.mp hm)
    have hne : m ≠ 0 := by intro h0; subst h0; simp at hdeg; exact hr hdeg.symm
    obtain ⟨v, hv⟩ : ∃ v : Fin 4, 0 < m v := by
      by_contra hnone; push Not at hnone
      apply hne; ext v; exact Nat.eq_zero_of_le_zero (hnone v)
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    apply Ideal.mul_mem_left
    have hmem : v ∈ m.support := Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hv)
    rw [← Finset.mul_prod_erase _ _ hmem]
    apply Ideal.mul_mem_right
    have hv_mem : MvPolynomial.X v ∈ x.asHomogeneousIdeal.toIdeal := by
      fin_cases v <;> assumption
    exact Ideal.pow_mem_of_mem _ hv_mem (m v) hv

lemma preimage_U₀P3 (k : Type) [Field k] :
    (Opens.map (j k)).obj (U₀P3 k) =
      ProjectiveSpectrum.basicOpen (polyGrading k 1) (MvPolynomial.X 0) := by
  ext y
  change (MvPolynomial.X 0 ∉ (jFun k y).asHomogeneousIdeal ∨
      MvPolynomial.X 1 ∉ (jFun k y).asHomogeneousIdeal) ∨
    MvPolynomial.X 2 ∉ (jFun k y).asHomogeneousIdeal ↔
    MvPolynomial.X 0 ∉ y.asHomogeneousIdeal
  have h0 : MvPolynomial.X 0 ∈ (jFun k y).asHomogeneousIdeal := by
    change projPoly k (MvPolynomial.X 0) ∈ y.asHomogeneousIdeal.toIdeal
    rw [projPoly_X0]; exact Ideal.zero_mem _
  have h1 : MvPolynomial.X 1 ∈ (jFun k y).asHomogeneousIdeal := by
    change projPoly k (MvPolynomial.X 1) ∈ y.asHomogeneousIdeal.toIdeal
    rw [projPoly_X1]; exact Ideal.zero_mem _
  have h2 : MvPolynomial.X 2 ∈ (jFun k y).asHomogeneousIdeal ↔ MvPolynomial.X 0 ∈ y.asHomogeneousIdeal := by
    change projPoly k (MvPolynomial.X 2) ∈ y.asHomogeneousIdeal.toIdeal ↔ _
    rw [projPoly_X2]; rfl
  tauto

lemma preimage_U₁P3 (k : Type) [Field k] :
    (Opens.map (j k)).obj (U₁P3 k) =
      ProjectiveSpectrum.basicOpen (polyGrading k 1) (MvPolynomial.X 1) := by
  ext y
  change MvPolynomial.X 3 ∉ (jFun k y).asHomogeneousIdeal ↔ MvPolynomial.X 1 ∉ y.asHomogeneousIdeal
  have h3 : MvPolynomial.X 3 ∈ (jFun k y).asHomogeneousIdeal ↔ MvPolynomial.X 1 ∈ y.asHomogeneousIdeal := by
    change projPoly k (MvPolynomial.X 3) ∈ y.asHomogeneousIdeal.toIdeal ↔ _
    rw [projPoly_X3]; rfl
  tauto

/-- `H¹(ℙ³, j_* 𝒪_{ℙ¹}(-2)) ≠ 0`: witnessed by the Čech 1-cocycle `1 / (y₀ y₁)`. -/
lemma exists_ne_zero_H1_Q_m2 (k : Type) [Field k] :
    ∃ v : sheafCohomology k (projSpace k 3).carrier (Q k (-2)) 1, v ≠ 0 := by
  let W01 : Opens (projSpace k 1).carrier := (Opens.map (j k)).obj (U₀P3 k ⊓ U₁P3 k)
  have hW01_mem : ∀ y : W01, (MvPolynomial.X 0 * MvPolynomial.X 1 : PolyRing k 1) ∉ y.1.asHomogeneousIdeal := by
    intro y hm
    have hy0 : y.1 ∈ (Opens.map (j k)).obj (U₀P3 k) := y.2.1
    have hy1 : y.1 ∈ (Opens.map (j k)).obj (U₁P3 k) := y.2.2
    rw [preimage_U₀P3] at hy0
    rw [preimage_U₁P3] at hy1
    rcases y.1.isPrime.mem_or_mem hm with h | h
    · exact hy0 h
    · exact hy1 h
  have hX01_hom : (MvPolynomial.X 0 * MvPolynomial.X 1 : PolyRing k 1) ∈ polyGrading k 1 2 := by
    change _ ∈ polyGrading k 1 (1 + 1)
    exact SetLike.GradedMul.mul_mem (MvPolynomial.isHomogeneous_X k (0 : Fin 2))
      (MvPolynomial.isHomogeneous_X k (1 : Fin 2))
  let s01 : (Q k (-2)).obj.obj (op (U₀P3 k ⊓ U₁P3 k)) :=
    (⟨fun y =>
        letI := y.1.isPrime
        ⟨Localization.mk (1 : PolyRing k 1) ⟨MvPolynomial.X 0 * MvPolynomial.X 1, hW01_mem y⟩,
         ⟨0, 2, ⟨1, MvPolynomial.isHomogeneous_one _ _⟩, ⟨MvPolynomial.X 0 * MvPolynomial.X 1, hX01_hom⟩,
          hW01_mem y, by omega, rfl⟩⟩,
      fun y => ⟨W01, y.2, 𝟙 W01, 0, 2, ⟨1, MvPolynomial.isHomogeneous_one _ _⟩,
        ⟨MvPolynomial.X 0 * MvPolynomial.X 1, hX01_hom⟩, hW01_mem, by omega, fun _ => rfl⟩⟩ :
      twistedSections k 1 (-2) W01)
  apply exists_ne_zero_sheafCohomology_one_of_not_coboundary k (projSpace k 3).carrier
    (U₀P3 k) (U₁P3 k) (U₀P3_sup_U₁P3 k) (Q k (-2)) s01
  intro s0 s1 heq
  let s0' : twistedSections k 1 (-2) (ProjectiveSpectrum.basicOpen (polyGrading k 1) (MvPolynomial.X 0)) :=
    (twistingSheaf k 1 (-2)).presheaf.map (eqToHom (preimage_U₀P3 k).symm).op s0
  let s1' : twistedSections k 1 (-2) (ProjectiveSpectrum.basicOpen (polyGrading k 1) (MvPolynomial.X 1)) :=
    (twistingSheaf k 1 (-2)).presheaf.map (eqToHom (preimage_U₁P3 k).symm).op s1
  obtain ⟨a, r0, _, hr0⟩ := twistedSections_m2_basicOpen k 0 s0'
  obtain ⟨b, r1, _, hr1⟩ := twistedSections_m2_basicOpen k 1 s1'
  have hη0 : genericPointP1 k ∈ (Opens.map (j k)).obj (U₀P3 k) := by
    rw [preimage_U₀P3]; exact MvPolynomial.X_ne_zero 0
  have hη1 : genericPointP1 k ∈ (Opens.map (j k)).obj (U₁P3 k) := by
    rw [preimage_U₁P3]; exact MvPolynomial.X_ne_zero 1
  have hη01 : genericPointP1 k ∈ W01 := ⟨hη0, hη1⟩
  let _ := (genericPointP1 k).isPrime
  have hev : (s0'.1 ⟨genericPointP1 k, MvPolynomial.X_ne_zero 0⟩).1 -
      (s1'.1 ⟨genericPointP1 k, MvPolynomial.X_ne_zero 1⟩).1 =
      Localization.mk (1 : PolyRing k 1) ⟨MvPolynomial.X 0 * MvPolynomial.X 1, hW01_mem ⟨genericPointP1 k, hη01⟩⟩ := by
    have hval := congr_arg (fun (t : twistedSections k 1 (-2) W01) => (t.1 ⟨genericPointP1 k, hη01⟩).1) heq
    exact hval
  rw [hr0, hr1] at hev
  have hX0a : (MvPolynomial.X 0 ^ (a + 2) : PolyRing k 1) ∈ (genericPointP1 k).asHomogeneousIdeal.toIdeal.primeCompl :=
    fun hm => MvPolynomial.X_ne_zero 0 ((genericPointP1 k).isPrime.mem_of_pow_mem (a + 2) hm)
  have hX1b : (MvPolynomial.X 1 ^ (b + 2) : PolyRing k 1) ∈ (genericPointP1 k).asHomogeneousIdeal.toIdeal.primeCompl :=
    fun hm => MvPolynomial.X_ne_zero 1 ((genericPointP1 k).isPrime.mem_of_pow_mem (b + 2) hm)
  have hX01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : PolyRing k 1) ∈ (genericPointP1 k).asHomogeneousIdeal.toIdeal.primeCompl :=
    hW01_mem ⟨genericPointP1 k, hη01⟩
  let d0 : (genericPointP1 k).asHomogeneousIdeal.toIdeal.primeCompl := ⟨MvPolynomial.X 0 ^ (a + 2), hX0a⟩
  let d1 : (genericPointP1 k).asHomogeneousIdeal.toIdeal.primeCompl := ⟨MvPolynomial.X 1 ^ (b + 2), hX1b⟩
  have hcomb : Localization.mk (r0 * MvPolynomial.X 1 ^ (b + 2) - r1 * MvPolynomial.X 0 ^ (a + 2))
      (d0 * d1) =
      Localization.mk (1 : PolyRing k 1) ⟨MvPolynomial.X 0 * MvPolynomial.X 1, hX01⟩ := by
    rw [← hev]
    have hneg : -Localization.mk r1 d1 = Localization.mk (-r1) d1 := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_neg]
    change Localization.mk (r0 * d1.1 - r1 * d0.1) (d0 * d1) = Localization.mk r0 d0 - Localization.mk r1 d1
    conv_rhs => rw [sub_eq_add_neg, hneg, Localization.add_mk]
    congr 1; ring
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hcomb
  rcases hcomb with ⟨⟨t, ht⟩, hpoly⟩
  have ht0 : t ≠ 0 := ht
  have hpoly' : (r0 * MvPolynomial.X 1 ^ (b + 2) - r1 * MvPolynomial.X 0 ^ (a + 2)) *
      (MvPolynomial.X 0 * MvPolynomial.X 1) =
      MvPolynomial.X 0 ^ (a + 2) * MvPolynomial.X 1 ^ (b + 2) := by
    have h1 : t * ((r0 * MvPolynomial.X 1 ^ (b + 2) - r1 * MvPolynomial.X 0 ^ (a + 2)) *
        (MvPolynomial.X 0 * MvPolynomial.X 1)) =
        t * (MvPolynomial.X 0 ^ (a + 2) * MvPolynomial.X 1 ^ (b + 2)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hpoly
    exact mul_left_cancel₀ ht0 h1
  have hpoly2 : r0 * MvPolynomial.X 1 ^ (b + 2) - r1 * MvPolynomial.X 0 ^ (a + 2) =
      MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ (b + 1) := by
    have hX01_ne : (MvPolynomial.X 0 * MvPolynomial.X 1 : PolyRing k 1) ≠ 0 :=
      mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
    apply mul_right_cancel₀ hX01_ne
    rw [hpoly']
    ring
  let target : Fin 2 →₀ ℕ := Finsupp.single 0 (a + 1) + Finsupp.single 1 (b + 1)
  have hcoeff_rhs : MvPolynomial.coeff target (MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ (b + 1) : PolyRing k 1) = 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
      one_mul, MvPolynomial.coeff_monomial, if_pos rfl]
  have hcoeff_r0 : MvPolynomial.coeff target (r0 * MvPolynomial.X 1 ^ (b + 2)) = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ huv
    rw [Finset.mem_antidiagonal] at huv
    by_cases hv : v = Finsupp.single 1 (b + 2)
    · subst hv
      have hge : b + 2 ≤ target 1 := by rw [← huv]; simp
      have ht1 : target 1 = b + 1 := by simp [target]
      omega
    · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hv), mul_zero]
  have hcoeff_r1 : MvPolynomial.coeff target (r1 * MvPolynomial.X 0 ^ (a + 2)) = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ huv
    rw [Finset.mem_antidiagonal] at huv
    by_cases hv : v = Finsupp.single 0 (a + 2)
    · subst hv
      have hge : a + 2 ≤ target 0 := by rw [← huv]; simp
      have ht0' : target 0 = a + 1 := by simp [target]
      omega
    · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hv), mul_zero]
  have hcoeff := congr_arg (MvPolynomial.coeff target) hpoly2
  rw [MvPolynomial.coeff_sub, hcoeff_r0, hcoeff_r1, sub_zero, hcoeff_rhs] at hcoeff
  exact zero_ne_one hcoeff


/-! ### 5. Computation of `H⁰(ℙ³, Q k 0) ≃ₗ[k] k` and final assembly -/

/-- The constant-section isomorphism `k ≃ₗ[k] (Q k 0)(⊤)`. -/
noncomputable def constToQ0Top (k : Type) [Field k] :
    k ≃ₗ[k] (Q k 0).obj.obj (op ⊤) := by
  let αP1 : k →+* Γ(projSpace k 1, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (p1ToSpec k).appTop).hom
  letI : Module k Γ(projSpace k 1, ⊤) := RingHom.toModule αP1
  have htop : (Opens.map (j k)).obj ⊤ = ⊤ := rfl
  let mkConst : k → (Q k 0).obj.obj (op ⊤) := fun c =>
    (⟨fun x =>
        letI := x.1.isPrime
        ⟨Localization.mk (MvPolynomial.C c : PolyRing k 1) 1,
          ⟨0, 0, ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩,
           ⟨1, MvPolynomial.isHomogeneous_one _ _⟩,
           x.1.isPrime.one_notMem, by omega, rfl⟩⟩,
      fun x => ⟨⊤, trivial, 𝟙 ⊤, 0, 0,
        ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩,
        ⟨1, MvPolynomial.isHomogeneous_one _ _⟩,
        fun y => y.1.isPrime.one_notMem, by omega, fun _ => rfl⟩⟩ :
      twistedSections k 1 0 ⊤)
  exact
    { toFun := mkConst
      map_add' := fun a b => by
        apply twistedSections_ext
        intro x _
        let _ := x.isPrime
        change Localization.mk (MvPolynomial.C (a + b) : PolyRing k 1) 1 =
          Localization.mk (MvPolynomial.C a : PolyRing k 1) 1 +
          Localization.mk (MvPolynomial.C b : PolyRing k 1) 1
        rw [map_add, Localization.add_mk_self]
      map_smul' := fun r a => by
        apply twistedSections_ext
        intro x _
        let _ := x.isPrime
        change Localization.mk (MvPolynomial.C (r * a) : PolyRing k 1) 1 =
          r • Localization.mk (MvPolynomial.C a : PolyRing k 1) 1
        rw [map_mul, Algebra.smul_def]
        change Localization.mk (MvPolynomial.C r * MvPolynomial.C a) 1 =
          Localization.mk (MvPolynomial.C r) 1 * Localization.mk (MvPolynomial.C a) 1
        rw [Localization.mk_mul, mul_one]
      invFun := fun s => (globalSectionsP1Equiv k).symm (twistedZeroToStructure k ⊤ s)
      left_inv := fun c => by
        apply (globalSectionsP1Equiv k).injective
        rw [(globalSectionsP1Equiv k).apply_symm_apply]
        apply Subtype.ext
        funext x
        apply HomogeneousLocalization.val_injective
        exact (twistedZeroToStructure_val k ⊤ (mkConst c) ⟨x.1, trivial⟩).trans
          (p1ToSpec_appTop_val k c x).symm
      right_inv := fun s => by
        apply twistedSections_ext
        intro x _
        let _ := x.isPrime
        let c := (globalSectionsP1Equiv k).symm (twistedZeroToStructure k ⊤ s)
        have h := congr_arg
          (fun (t : Γ(projSpace k 1, ⊤)) => (t.val ⟨x, trivial⟩).val)
          ((globalSectionsP1Equiv k).apply_symm_apply (twistedZeroToStructure k ⊤ s))
        exact (p1ToSpec_appTop_val k c ⟨x, trivial⟩).symm.trans
          (h.trans (twistedZeroToStructure_val k ⊤ s ⟨x, trivial⟩)) }

/-- `H⁰(ℙ³, j_* 𝒪_{ℙ¹}) ≃ₗ[k] k`. -/
noncomputable def sheafCohomologyZeroQ0Equiv (k : Type) [Field k] :
    sheafCohomology k (projSpace k 3).carrier (Q k 0) 0 ≃ₗ[k] k :=
  (sheafCohomologyZeroEquiv k (projSpace k 3).carrier (Q k 0)).trans (constToQ0Top k).symm

end Part4

end MO271639

/-- Main theorem (MathOverflow 271639): Over every field `k`, hypercohomology of the Koszul
complex `K_•(f₁, …, fₘ)` on `ℙⁿ_k` does not in general compute sheaf cohomology `Hⁱ(X, 𝒪_X)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_271639.main := by
  intro k _ h
  specialize h 3 3 MO271639.d3 (MO271639.f3 k) MO271639.hd3 (MO271639.hf3 k)
    (MO271639.hcoprime3 k) (MO271639.smooth_vanishing k) (MO271639.isIntegral_vanishing k) 0
  rcases h with ⟨eH⟩
  let eX := MO271639.sheafCohomologyZeroXEquiv k
  let eSplit := MO271639.hypercohomology_split_equiv
    (MO271639.inlK3 k) (MO271639.inrK3 k) (MO271639.fstK3 k) (MO271639.sndK3 k)
    (MO271639.inlK3_comp_fstK3 k) (MO271639.inlK3_comp_sndK3 k)
    (MO271639.inrK3_comp_fstK3 k) (MO271639.inrK3_comp_sndK3 k)
    (MO271639.fstK3_inlK3_add_sndK3_inrK3 k)
    (MO271639.π k 0) (MO271639.π k (-2))
    (MO271639.quasiIso_π k 0) (MO271639.quasiIso_π k (-2))
  let eQ0 := MO271639.sheafCohomologyZeroQ0Equiv k
  let eFinal : k ≃ₗ[k] k ×
      OMA.S_mo_271639.sheafCohomology k (OMA.S_mo_271639.projSpace k 3).carrier (MO271639.Q k (-2)) 1 :=
    eX.symm.trans (eH.trans (eSplit.trans (LinearEquiv.prodCongr eQ0 (LinearEquiv.refl k _))))
  obtain ⟨v, hv⟩ := MO271639.exists_ne_zero_H1_Q_m2 k
  exact MO271639.not_equiv_prod_of_ne_zero v hv ⟨eFinal⟩
