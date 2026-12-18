import OMAStatements.S_mo_306718
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
Reduction credited to @bigdegenenergy.

For a quotient by a nonzero polynomial in one variable, take the polynomial
ring itself as the ambient algebra. A finite polynomial presentation gives a
model in `Type` for any finite type algebra, and `ULift` brings the ambient
algebra back to the original universe.
-/

namespace OMA.R_mo_306718_R1

open OMA.S_mo_306718 (DepthAtLeast IsS2 IsCohenMacaulay)
open scoped ENat

/-- Principal opens of the complex affine line are Cohen–Macaulay. -/
def H1 : Prop :=
  ∀ f : Polynomial ℂ, f ≠ 0 → IsCohenMacaulay (Localization.Away f)

/-- The remaining `S₂` algebras have no one-variable presentation with a
nonzero equation. It suffices to treat representatives in `Type`. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A],
    IsS2 A →
    (¬ ∃ f : Polynomial ℂ, f ≠ 0 ∧
      Nonempty ((Polynomial ℂ ⧸ Ideal.span ({f} : Set (Polynomial ℂ))) ≃ₐ[ℂ] A)) →
    ∃ (B : Type) (ringStructure : CommRing B),
      letI := ringStructure
      ∃ algebraStructure : Algebra ℂ B,
        letI := algebraStructure
        Algebra.FiniteType ℂ B ∧
          ∃ b : B, b ≠ 0 ∧ b ∈ nonZeroDivisors B ∧
            Nonempty ((B ⧸ Ideal.span ({b} : Set B)) ≃ₐ[ℂ] A) ∧
            IsCohenMacaulay (Localization.Away b)

lemma depth_transport {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) {n : ℕ}
    (h : DepthAtLeast R n) : DepthAtLeast S n := by
  letI : Algebra R S := e.toRingHom.toAlgebra
  letI : Module.FaithfullyFlat R S :=
    RingHom.faithfullyFlat_algebraMap_iff.mp (RingHom.FaithfullyFlat.of_bijective e.bijective)
  obtain ⟨xs, hl, hm, hr⟩ := h
  refine ⟨xs.map e, by simpa using hl, ?_, hr.of_faithfullyFlat⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  rw [← IsLocalRing.map_ringEquiv_maximalIdeal e]
  exact Ideal.mem_map_of_mem e.toRingHom (hm x hx)

private theorem prime_depth_transport {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (P : Ideal S) [P.IsPrime] (n : ℕ)
    (h : ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime P))
    (hd : ∀ (Q : Ideal R) [Q.IsPrime],
      ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q) →
        DepthAtLeast (Localization.AtPrime Q) n) : DepthAtLeast (Localization.AtPrime P) n := by
  let Q : Ideal R := P.comap e.toRingHom
  letI : Q.IsPrime := Ideal.comap_isPrime _ _
  let g : Localization.AtPrime Q ≃+* Localization.AtPrime P :=
    Localization.localRingEquiv Q P e rfl
  exact depth_transport g (hd Q (g.ringKrullDim.symm ▸ h))

private theorem lift_ambient {A : Type*} [CommRing A] [Algebra ℂ A]
    {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    {b : B} (hb : b ≠ 0) (hbreg : b ∈ nonZeroDivisors B)
    (q : (B ⧸ Ideal.span ({b} : Set B)) ≃ₐ[ℂ] A)
    (hcm : IsCohenMacaulay (Localization.Away b)) :
    ∃ (C : Type _) (ringStructure : CommRing C),
      letI := ringStructure
      ∃ algebraStructure : Algebra ℂ C,
        letI := algebraStructure
        Algebra.FiniteType ℂ C ∧
          ∃ c : C, c ≠ 0 ∧ c ∈ nonZeroDivisors C ∧
            Nonempty ((C ⧸ Ideal.span ({c} : Set C)) ≃ₐ[ℂ] A) ∧
            IsCohenMacaulay (Localization.Away c) := by
  let e : B ≃ₐ[ℂ] ULift B := ULift.algEquiv.symm
  have hft : Algebra.FiniteType ℂ (ULift B) :=
    Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
  refine ⟨ULift B, inferInstance, inferInstance, hft, e b, ?_, ?_, ⟨?_⟩, ?_⟩
  · simpa using hb
  · rw [← MulEquivClass.map_nonZeroDivisors e]
    exact ⟨b, hbreg, rfl⟩
  · have hmap : Ideal.span ({e b} : Set (ULift B)) =
        (Ideal.span ({b} : Set B)).map e.toRingHom := by
      rw [Ideal.map_span]
      simp
    exact (Ideal.quotientEquivAlg _ _ e hmap).symm.trans q
  · let g : Localization.Away b ≃+* Localization.Away (e b) :=
      IsLocalization.ringEquivOfRingEquiv (T := Submonoid.powers (e b)) _ _ e.toRingEquiv
        (Submonoid.map_powers e.toRingEquiv.toMonoidHom b)
    intro P _ n hn
    exact prime_depth_transport g P n hn (fun Q _ hQ => hcm Q n hQ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_306718.main := by
  intro h1 h2 A _ _ hA hS2
  classical
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hA
  let A₀ := MvPolynomial (Fin m) ℂ ⧸ RingHom.ker f.toRingHom
  let e : A₀ ≃ₐ[ℂ] A := Ideal.quotientKerAlgEquivOfSurjective hf
  by_cases hp : ∃ p : Polynomial ℂ, p ≠ 0 ∧
      Nonempty ((Polynomial ℂ ⧸ Ideal.span ({p} : Set (Polynomial ℂ))) ≃ₐ[ℂ] A₀)
  · obtain ⟨p, hp0, ⟨q⟩⟩ := hp
    exact lift_ambient hp0 (mem_nonZeroDivisors_iff_ne_zero.mpr hp0) (q.trans e) (h1 p hp0)
  · have hS2₀ : IsS2 A₀ := by
      intro P _ n hn hd
      exact prime_depth_transport e.symm.toRingEquiv P n hd (fun Q _ hQ => hS2 Q n hn hQ)
    haveI : Algebra.FiniteType ℂ A₀ := Algebra.FiniteType.quotient ℂ (RingHom.ker f.toRingHom)
    obtain ⟨B, rB, aB, ftB, b, hb, hbreg, ⟨q⟩, hcm⟩ := h2 A₀ hS2₀ hp
    letI := rB
    letI := aB
    letI := ftB
    exact lift_ambient hb hbreg (q.trans e) hcm

end OMA.R_mo_306718_R1
