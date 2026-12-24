import Mathlib

/-!
# A graded module from the two projections of a projective graph

Source: https://mathoverflow.net/questions/491826 (Yellow Pig)
Credit: @Cameron-Lyons (Codex)

Write S = k[Y] for the second polynomial ring. Take the *saturated*
bihomogeneous ideal of the graph (i₁,i₂). Use exactly its equations
∑ Xᵢ pᵢ(Y) of first degree one as relations among degree-zero generators.
The resulting S-module is the slice of bidegrees (1,*).

Here is the affine-coordinate formulation, valid over every field.
On the standard chart Yⱼ = 1 the inverse image is affine, say Spec Aⱼ,
and fⱼ : S → Aⱼ is onto because i₂ is a closed immersion. Vⱼ is the
module of sections of L₁ there. The restricted first coordinates xⱼᵢ
generate it since they generate the line bundle and the chart is affine.
No choice of a trivialization of L₁ on this whole chart is needed.

On the double chart (j,l), B and W are the ring and section module,
a,b and u,v the two restriction maps. The coordinate change is by
ρ = Yₗ/Yⱼ. The two zero tests are the usual criterion for a section to
vanish on a principal open. Only these properties of the affine data
are needed, so the result also applies to a globally generated sheaf
with specified generators in place of the first embedding.

The conclusion gives finite homogeneous relations and identifies the
associated sheaf in standard coordinates. For twist r-s use fractions
pⱼ/Yⱼ^(s+t) of numerator degree r+t. Every tuple of local sections has
such representatives with a common t. Local equality is precisely
equality in the homogeneous localization. The last equivalence gives
the gluing test on all overlaps, hence also the full section module in
every integer degree, including degrees where the slice is incomplete.
-/

namespace OMA.S_mo_491826

open MvPolynomial

variable {k I J : Type} [Field k] [Fintype I]

/-- A column of coefficients of a single bidegree (1,d). -/
def Homogeneous (p : I → MvPolynomial J k) (d : ℕ) : Prop :=
  ∀ i, (p i).IsHomogeneous d

/-- Evaluate the linear form in the first coordinates on one chart. -/
noncomputable def value {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (f : MvPolynomial J k →+* A) (x : I → V) (p : I → MvPolynomial J k) : V :=
  ∑ i, f (p i) • x i

/-- A bihomogeneous form vanishes on the graph precisely when its
restriction as a section vanishes on every chart of the second factor. -/
def relations {A V : J → Type} [∀ j, CommRing (A j)] [∀ j, AddCommGroup (V j)]
    [∀ j, Module (A j) (V j)] (f : ∀ j, MvPolynomial J k →+* A j)
    (x : ∀ j, I → V j) : Set (I → MvPolynomial J k) :=
  {p | (∃ d, Homogeneous p d) ∧ ∀ j, value (f j) (x j) p = 0}

/-- Restrictions to the intersection of the j-th and l-th charts. -/
def Overlap {A D B V T W : Type} [CommRing A] [CommRing D] [CommRing B]
    [AddCommGroup V] [AddCommGroup T] [AddCommGroup W]
    [Module A V] [Module D T] [Module B W]
    (j l : J) (f : MvPolynomial J k →+* A) (g : MvPolynomial J k →+* D)
    (x : I → V) (z : I → T) (a : A →+* B) (b : D →+* B)
    (u : V →ₛₗ[a] W) (v : T →ₛₗ[b] W) : Prop :=
  (∀ c, a (f (C c)) = b (g (C c))) ∧
  (∀ i, a (f (X i)) = a (f (X l)) * b (g (X i))) ∧
  IsUnit (a (f (X l))) ∧
  (∀ i, u (x i) = v (z i)) ∧
  (∀ w, u w = 0 ↔ ∃ n : ℕ, f (X l) ^ n • w = 0) ∧
  (∀ w, v w = 0 ↔ ∃ n : ℕ, g (X j) ^ n • w = 0)

theorem main :
    ∀ (k I J : Type) [Field k] [Fintype I] [Fintype J]
      (A V : J → Type) [∀ j, CommRing (A j)] [∀ j, AddCommGroup (V j)]
      [∀ j, Module (A j) (V j)]
      (f : ∀ j, MvPolynomial J k →+* A j) (x : ∀ j, I → V j),
      (∀ j, Function.Surjective (f j)) →
      (∀ j, f j (X j) = 1) →
      (∀ j, Submodule.span (A j) (Set.range (x j)) = ⊤) →
      ∀ (B W : J → J → Type) [∀ j l, CommRing (B j l)] [∀ j l, AddCommGroup (W j l)]
        [∀ j l, Module (B j l) (W j l)]
        (a : ∀ j l, A j →+* B j l) (b : ∀ j l, A l →+* B j l)
        (u : ∀ j l, V j →ₛₗ[a j l] W j l) (v : ∀ j l, V l →ₛₗ[b j l] W j l),
        (∀ j l, Overlap j l (f j) (f l) (x j) (x l) (a j l) (b j l) (u j l) (v j l)) →
        ∃ G : Finset (I → MvPolynomial J k),
          (G : Set _) ⊆ relations f x ∧
          Submodule.span (MvPolynomial J k) (relations f x) =
            Submodule.span (MvPolynomial J k) (G : Set _) ∧
          let K := Submodule.span (MvPolynomial J k) (G : Set _)
          (∀ (r : ℕ) (w : ∀ j, V j), ∃ (t : ℕ) (p : J → I → MvPolynomial J k),
            ∀ j, Homogeneous (p j) (r + t) ∧ value (f j) (x j) (p j) = w j) ∧
          (∀ (j : J) (d e : ℕ) (p q : I → MvPolynomial J k),
            Homogeneous p d → Homogeneous q e →
            (value (f j) (x j) p = value (f j) (x j) q ↔
              ∃ N : ℕ, X (R := k) j ^ N • (X (R := k) j ^ e • p - X (R := k) j ^ d • q) ∈ K)) ∧
          (∀ (r s t : ℕ) (p : J → I → MvPolynomial J k),
            (∀ j, Homogeneous (p j) (r + t)) →
            ((∀ j l, a j l (f j (X l)) ^ s • u j l (value (f j) (x j) (p j)) =
              a j l (f j (X l)) ^ r • v j l (value (f l) (x l) (p l))) ↔
            ∀ j l, ∃ N : ℕ, (X (R := k) j * X l) ^ N •
              (X (R := k) l ^ (s + t) • p j - X (R := k) j ^ (s + t) • p l) ∈ K)) := by
  sorry

end OMA.S_mo_491826
