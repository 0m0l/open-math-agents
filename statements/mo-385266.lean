import Mathlib

/-!
# A question regarding base change of a smooth algebra via completion

Neil Epstein, https://mathoverflow.net/questions/385266

Let R be an excellent Noetherian local ring with maximal ideal m, and let S be a
Noetherian R-algebra. If R → S is flat with geometrically regular fibers, must the
canonical map from the tensor product of the m-adic completion of R with S over R
to the mS-adic completion of S be flat?

The opening sentence supplies m as the maximal ideal and uses excellence in its
usual sense. For a Noetherian local ring the G-ring condition is expressed by
regularity of the map to its maximal-ideal completion. The other two conditions
are openness of the regular locus and catenarity for every finite-type algebra.
See https://stacks.math.columbia.edu/tag/07QS,
https://stacks.math.columbia.edu/tag/07PT, and
https://stacks.math.columbia.edu/tag/00NH.

The second sentence defines smoothness by flatness and geometrically regular
fibers. Geometric regularity is tested by finite purely inseparable extensions
of each residue field, using https://stacks.math.columbia.edu/tag/0382.
Finite type is absent from the hypotheses on S, as the author confirms at
https://mathoverflow.net/questions/385266#comment981590_385266.
Finite extensions and finite-type algebras can be taken in the universe of the
base field or ring since they admit models there.

The third sentence specifies completion at the extended ideal mS. The fourth
sentence specifies the tensor-product map given by the map on completions induced
by R → S and the canonical map from S to its completion.

For a numerical control, take R = ℤ localized at (3) and S = R[X]/(X² − 2).
At levels n = 1, 2, 3, a Python check enumerated all residue triples (a, b, c)
modulo 3^n. It compared the product of the images of a and b + cX in the
truncated target with coefficientwise scalar multiplication, and compared
reducing that product to level n − 1 with computing it at level n − 1.
A separate Lean check confirmed that the image of a pure tensor at every
quotient level is the product of the induced residue of its first factor and
the residue of its second factor.

The counterexample uses the local ring of the affine line at zero with S its
completion. This is the negative resolution accepted by the asker.
https://mathoverflow.net/questions/385266#comment981604_385266
-/

namespace OMA.S_mo_385266

open scoped TensorProduct
open IsLocalRing

universe u v

def GeometricallyRegular (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A] :
    Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K] [IsPurelyInseparable k K],
    IsRegularRing (K ⊗[k] A)

def RegularAlgebra (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] :
    Prop :=
  Module.Flat R S ∧
    ∀ (p : Ideal R) [p.IsPrime], GeometricallyRegular p.ResidueField (p.Fiber S)

def Catenary (A : Type u) [CommRing A] : Prop :=
  let Saturated := RelSeries {pq : PrimeSpectrum A × PrimeSpectrum A | pq.1 ⋖ pq.2}
  ∀ p q : PrimeSpectrum A, p ≤ q →
    (∃ n : ℕ, ∀ c : LTSeries (PrimeSpectrum A),
      c.head = p → c.last = q → c.length ≤ n) ∧
    (∀ c d : Saturated, c.head = p → c.last = q →
      d.head = p → d.last = q → c.length = d.length)

abbrev Completion (R : Type u) [CommRing R] [IsLocalRing R] :=
  AdicCompletion (maximalIdeal R) R

def IsExcellentLocalRing (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    Prop :=
  RegularAlgebra R (Completion R) ∧
    ∀ (A : Type u) [CommRing A] [Algebra R A] [Algebra.FiniteType R A],
      IsOpen {p : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime p.asIdeal)} ∧
        Catenary A

abbrev ExtendedIdeal (R : Type u) (S : Type v)
    [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S] : Ideal S :=
  (maximalIdeal R).map (algebraMap R S)

abbrev CompletedAlgebra (R : Type u) (S : Type v)
    [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S] :=
  AdicCompletion (ExtendedIdeal R S) S

def quotientBaseChange (R : Type u) (S : Type v)
    [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S] (n : ℕ) :
    R ⧸ (maximalIdeal R) ^ n →ₐ[R] S ⧸ (ExtendedIdeal R S) ^ n :=
  Ideal.quotientMapₐ _ (Algebra.ofId R S) <| Ideal.map_le_iff_le_comap.mp
    (by rw [Ideal.map_pow]; exact le_rfl)

noncomputable def completionMap (R : Type u) (S : Type v)
    [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S] :
    Completion R →ₐ[R] CompletedAlgebra R S :=
  AdicCompletion.liftAlgHom (ExtendedIdeal R S)
    (fun n ↦ (quotientBaseChange R S n).comp (AdicCompletion.evalₐ (maximalIdeal R) n))
    (by
      intro i j hij
      ext1 x
      let I := maximalIdeal R
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.eval I R j x)
      have hri : AdicCompletion.eval I R i x = Ideal.Quotient.mk _ r := by
        change _ = x.val j at hr
        change x.val i = _
        rw [← AdicCompletion.transitionMap_comp_eval_apply I R hij, ← hr]
        exact AdicCompletion.transitionMap_ideal_mk I hij r
      have hi : AdicCompletion.evalₐ I i x = Ideal.Quotient.mk _ r := by
        rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _)), hri]
        rfl
      have hj : AdicCompletion.evalₐ I j x = Ideal.Quotient.mk _ r := by
        rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _)), ← hr]
        rfl
      change Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hij)
        (quotientBaseChange R S j (AdicCompletion.evalₐ I j x)) =
        quotientBaseChange R S i (AdicCompletion.evalₐ I i x)
      rw [hi, hj]
      rfl)

noncomputable def comparisonMap (R : Type u) (S : Type v)
    [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S] :
    Completion R ⊗[R] S →ₐ[R] CompletedAlgebra R S :=
  Algebra.TensorProduct.lift (completionMap R S)
    ((Algebra.ofId S (CompletedAlgebra R S)).restrictScalars R)
    (fun _ _ ↦ Commute.all _ _)

theorem main :
    ∀ (R : Type u) (S : Type v) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      [CommRing S] [Algebra R S] [IsNoetherianRing S],
      IsExcellentLocalRing R → RegularAlgebra R S → (comparisonMap R S).toRingHom.Flat := by
  sorry

end OMA.S_mo_385266
