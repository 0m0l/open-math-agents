import OMAReductions.R_mo_176296_R2
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.EssentialFiniteness

-- Reduction mo-176296.R2.H2.R1 of step mo-176296.R2.H2
-- Credit: @qixingyiguan

/-!
# Characteristic-zero covers and essentially finite type algebras

A perfect field of positive characteristic is covered by its Witt ring.
A cover passes to finite type algebras by polynomial extension and to
localizations by pulling back the denominators. In particular, the field
case suffices for all domains essentially of finite type over a field.
-/

namespace OMA.R_mo_176296_R2_H2_R1

/-- The remaining coefficient fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p], ¬ PerfectRing K p →
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D)
      (_ : CharZero D) (f : D →+* K), Function.Surjective f

/-- Domains outside the essentially finite type case over every field. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A], ringChar A ≠ 0 →
    (¬ ∃ (K : Type) (_ : Field K) (_ : Algebra K A), Algebra.EssFiniteType K A) →
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D)
      (_ : CharZero D) (f : D →+* A), Function.Surjective f

private def Covered (A : Type) [CommRing A] : Prop :=
  ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D)
    (_ : CharZero D) (f : D →+* A), Function.Surjective f

/-- Positive characteristic of the Witt domain would have to be p, since
the constant coefficient homomorphism maps to K. The Witt vector p is nonzero. -/
theorem witt_char_zero (K : Type) [Field K] (p : ℕ) [hp : Fact p.Prime]
    [CharP K p] [PerfectRing K p] : CharZero (WittVector p K) := by
  let W := WittVector p K
  let f : W →+* K := WittVector.constantCoeff
  have hz : ringChar W = 0 := by
    by_contra hn
    have : NeZero (ringChar W) := ⟨hn⟩
    have hq := (CharP.char_is_prime_of_pos W (ringChar W)).out
    have hc : ((ringChar W : ℕ) : W) = 0 := CharP.cast_eq_zero W (ringChar W)
    have hdiv : p ∣ ringChar W := (CharP.cast_eq_zero_iff K p _).mp (by
      simpa only [map_natCast, map_zero] using congrArg f hc)
    have he := (Nat.prime_dvd_prime_iff_eq hp.out hq).mp hdiv
    rw [← he] at hc
    exact WittVector.p_nonzero p K hc
  have : CharP W 0 := hz ▸ ringChar.charP W
  exact CharP.charP_to_charZero W

private theorem field_cover (h : H1) (K : Type) [Field K] : Covered K := by
  classical
  by_cases hz : ringChar K = 0
  · have : CharP K 0 := hz ▸ ringChar.charP K
    exact ⟨K, inferInstance, inferInstance, inferInstance, CharP.charP_to_charZero K,
      RingHom.id K, Function.surjective_id⟩
  have : NeZero (ringChar K) := ⟨hz⟩
  have : Fact (ringChar K).Prime := CharP.char_is_prime_of_pos K _
  by_cases hp : PerfectRing K (ringChar K)
  · exact ⟨WittVector (ringChar K) K, inferInstance, inferInstance, inferInstance,
      witt_char_zero K _, WittVector.constantCoeff, WittVector.constantCoeff_surjective _⟩
  exact h K (ringChar K) hp

private theorem finite_type_cover {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.FiniteType R A] (h : Covered R) : Covered A := by
  obtain ⟨D, _, _, _, _, f, hf⟩ := h
  obtain ⟨s, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType R A)
  exact ⟨MvPolynomial s D, inferInstance, inferInstance, inferInstance, inferInstance,
    g.toRingHom.comp (MvPolynomial.map f), hg.comp (MvPolynomial.map_surjective f hf)⟩

private theorem localization_cover {R A : Type} [CommRing R] [CommRing A] [Nontrivial A]
    [Algebra R A] (M : Submonoid R) [IsLocalization M A] (h : Covered R) : Covered A := by
  obtain ⟨D, _, _, _, _, f, hf⟩ := h
  let N := M.comap f
  have hN : N ≤ nonZeroDivisors D := by
    intro d hd
    apply mem_nonZeroDivisors_of_ne_zero
    intro he
    have hu := IsLocalization.map_units A (⟨f d, hd⟩ : M)
    exact hu.ne_zero (by change algebraMap R A (f d) = 0; rw [he, map_zero, map_zero])
  have : IsLocalization (N.map f) A := by
    rw [show N.map f = M from Submonoid.map_comap_eq_of_surjective hf M]
    infer_instance
  exact ⟨Localization N, inferInstance,
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hN,
    IsLocalization.isNoetherianRing N _ inferInstance,
    charZero_of_injective_algebraMap (IsLocalization.injective _ hN), _,
    IsLocalization.map_surjective_of_surjective N (Localization N) A hf⟩

theorem main : H1 → H2 → OMA.R_mo_176296_R2.H2 := by
  classical
  intro h1 h2 A _ _ _ ha
  by_cases h : ∃ (K : Type) (_ : Field K) (_ : Algebra K A), Algebra.EssFiniteType K A
  · obtain ⟨K, _, _, _⟩ := h
    exact localization_cover (Algebra.EssFiniteType.submonoid K A)
      (finite_type_cover (field_cover h1 K))
  exact h2 A ha h

end OMA.R_mo_176296_R2_H2_R1
