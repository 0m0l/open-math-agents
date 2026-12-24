import Mathlib

/-!
# Berkovich stalk versus rigid analytic stalk

MathOverflow question by Helene Sigloch.
https://mathoverflow.net/questions/209855
Credit @evnsnclr.

For every maximal ideal `m` of a strictly affinoid algebra `A`, let `x` be
its Berkovich point. Is the quotient of the Berkovich stalk by the extension
of `m ^ n` isomorphic as a ring to `A ⧸ m ^ n` for every natural number `n`?

The question puts `A` in the setting of an affinoid variety in the sense of
rigid analytic geometry. We use the usual complete, nontrivially valued
non-Archimedean ground field of Tate rigid geometry (Berkovich, Étale
cohomology for non-Archimedean analytic spaces, §1.6).
https://www.numdam.org/item/PMIHES_1993__78__5_0/
Strict affinoidness means an admissible surjection from a finite-variable
unit-radius Tate algebra. The two bounds in `IsStrictlyAffinoid` express
equivalence with the quotient Gauss norm.
https://arxiv.org/abs/1010.2235

The corresponding point in the question has seminorm kernel `m`. To model its
stalk we use the colimit over neighborhoods, as in Poineau's comment.
https://mathoverflow.net/questions/209855#comment-520149
For a finite subset `s ⊆ m` and `r > 0`, take the Weierstrass neighborhood
given by `|f(y)| ≤ r` for all `f ∈ s`. Each inequality is strict at `x`.
The intersection of these neighborhoods is the single point `x` because the
absolute value on the finite residue extension `A ⧸ m` is unique. Compactness
of the Berkovich spectrum then gives cofinality. Over the nontrivially valued
base, positive radii from the value group already give a cofinal family.
The section rings are restricted series rings over `A` with the relations
`X_f = f`. The restriction maps before imposing the relations add variables
and decrease the radius. Thus the colimit can be formed by taking the union
of the restricted series rings inside formal series indexed by `m`, then
imposing all the relations `X_f = f`.
The subalgebra supremum below is this union because the subalgebras are
directed by taking the union of the finite sets and the smaller radius.
See Temkin, Introduction to Berkovich analytic spaces, §3.2.2.
https://arxiv.org/abs/1010.2235

The source quantifies over all natural numbers, so `n = 0` is included.
The localization and rigid stalk quotients are identified in the question
with `A ⧸ m ^ n`. The statement uses that first ring in the displayed chain.

Numerical controls used exact rational coefficients in the finite quotients
over `ℚ₃`, for `n = 0, 1, 2, 3, 4`. At the origin of the disc and of the
nonreduced bidisc `ℚ₃⟨t,u⟩/(t²)`, sums and products agreed after restriction
in the quotients by `m ^ n`. The coordinate changes `t = 3T` and `u = 9U`
and their inverses agreed on round trips. They correspond to restricting to
radii `1/3` in `t` and `1/9` in `u`.
-/

namespace OMA.S_mo_209855

/-- Restricted power series over the coefficient ring, with the given radii. -/
def restrictedSeries (R : Type*) [NormedCommRing R] [IsUltrametricDist R]
    {σ : Type*} (r : σ → ℝ) : Subalgebra R (MvPowerSeries σ R) where
  toSubsemiring := (MvPowerSeries.IsRestricted.subring r).toSubsemiring
  algebraMap_mem' := MvPowerSeries.isRestricted_C r

/-- A Banach algebra quotient of a finite-variable unit-radius Tate algebra. -/
def IsStrictlyAffinoid (K A : Type*) [NormedField K] [IsUltrametricDist K]
    [NormedCommRing A] [NormedAlgebra K A] : Prop :=
  ∃ (d : ℕ) (q : restrictedSeries K (fun _ : Fin d => (1 : ℝ)) →ₐ[K] A)
    (C : ℝ), 0 < C ∧
      (∀ f, ‖q f‖ ≤ C * MvPowerSeries.gaussNorm (fun a : K => ‖a‖)
        (fun _ : Fin d => 1) f.val) ∧
      (∀ a : A, ∃ f, q f = a ∧ MvPowerSeries.gaussNorm (fun b : K => ‖b‖)
        (fun _ : Fin d => 1) f.val ≤ C * ‖a‖)

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A]

/-- The section rings before imposing the Weierstrass equations, as a directed union. -/
noncomputable def neighborhoodSeries (m : Ideal A) : Subalgebra A (MvPowerSeries m A) :=
  sSup {S | ∃ (s : Finset m) (r : ℝ), 0 < r ∧
    S = (restrictedSeries A (fun _ : s => r)).map
      (MvPowerSeries.rename (fun i : s => (i : m)))}

/-- The equations of the Weierstrass neighborhoods in the directed union. -/
noncomputable def neighborhoodRelations (m : Ideal A) : Ideal (neighborhoodSeries m) :=
  Ideal.span {g | ∃ f : m, (g : MvPowerSeries m A) =
    MvPowerSeries.X f - MvPowerSeries.C (f : A)}

/-- The Berkovich stalk at the point of the maximal ideal `m`. -/
def BerkovichStalk (m : Ideal A) : Type _ :=
  neighborhoodSeries m ⧸ neighborhoodRelations m

noncomputable instance (m : Ideal A) : CommRing (BerkovichStalk m) :=
  Ideal.Quotient.commRing (neighborhoodRelations m)

/-- The ring map sending a global function to its germ at that point. -/
noncomputable def germ (m : Ideal A) : A →+* BerkovichStalk m :=
  (Ideal.Quotient.mk (neighborhoodRelations m)).comp
    (algebraMap A (neighborhoodSeries m))

theorem main :
    ∀ (K A : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
      [NormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A] [CompleteSpace A],
      IsStrictlyAffinoid K A → ∀ (m : Ideal A), m.IsMaximal → ∀ (n : ℕ),
        Nonempty ((BerkovichStalk m ⧸ Ideal.map (germ m) (m ^ n)) ≃+* (A ⧸ (m ^ n))) := by
  sorry

end OMA.S_mo_209855
