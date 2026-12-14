import Mathlib

/-!
# De Rham cohomology and extension of scalars

MathOverflow question by dR07.
https://mathoverflow.net/questions/325608

For a smooth variety over a field of characteristic zero, the canonical pullback
identifies scalar extension of its algebraic de Rham cohomology with the
algebraic de Rham cohomology of the base-changed variety, in every degree.

The opening sentence uses smooth variety over K in the sense of a smooth
separated finite-type K-scheme. Smoothness supplies local finite type, and
compactness of the underlying space supplies quasi-compactness over the field.
This convention allows the base change in the same sentence to have several
components. The fiber product and its second projection supply the variety
and its structure map over the extension field.

The cohomology in the displayed formula is relative to the indicated ground
field. It is computed by the Čech total complex for a finite affine open
cover and its inverse-image cover after base change. Separatedness makes the
finite intersections affine, on which each sheaf of differential forms is
acyclic. The implementation uses free presentations of forms and computes
cycles and boundaries with representatives in those presentations. The
isomorphism in the formula is read as the degreewise linear isomorphism
induced by pullback, as in Jason Starr's comment. The extension field is in
the first tensor factor to use Mathlib's scalar extension convention.

Controls used exact matrix ranks for the point and the standard two-affine
cover of the projective line over ℚ and ℚ(i). For the projective line the
calculation retained Laurent weights −2 through 2. In degrees 0 through 3
the respective dimensions over both fields were (1, 0, 0, 0) for the point
and (1, 0, 1, 0) for the projective line.

Credit: @evnsnclr
-/

namespace OMA.S_mo_325608

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators TensorProduct

universe u

section Forms

variable (k : Type u) [Field k]

/-- Free representatives of symbols a₀ da₁ ∧ ⋯ ∧ daₚ. -/
abbrev FormSymbols (A : Type u) (p : ℕ) := (A × (Fin p → A)) →₀ k

noncomputable def symbol {A : Type u} {p : ℕ} (a : A) (t : Fin p → A) :
    FormSymbols k A p :=
  Finsupp.single (a, t) 1

/-- Relations for the exterior powers of relative Kähler differentials,
including degree zero, where the presentation gives the coefficient ring. -/
noncomputable def formRelations (A : Type u) [CommRing A] [Algebra k A] (p : ℕ) :
    Submodule k (FormSymbols k A p) := by
  classical
  exact Submodule.span k {x |
    (∃ a b : A, ∃ t : Fin p → A,
      x = symbol k (a + b) t - symbol k a t - symbol k b t) ∨
    (∃ c : k, ∃ a : A, ∃ t : Fin p → A,
      x = symbol k (c • a) t - c • symbol k a t) ∨
    (∃ a b c : A, ∃ t : Fin p → A, ∃ i : Fin p,
      x = symbol k a (Function.update t i (b + c)) -
        symbol k a (Function.update t i b) - symbol k a (Function.update t i c)) ∨
    (∃ c : k, ∃ a b : A, ∃ t : Fin p → A, ∃ i : Fin p,
      x = symbol k a (Function.update t i (c • b)) -
        c • symbol k a (Function.update t i b)) ∨
    (∃ a b c : A, ∃ t : Fin p → A, ∃ i : Fin p,
      x = symbol k a (Function.update t i (b * c)) -
        symbol k (a * b) (Function.update t i c) -
        symbol k (a * c) (Function.update t i b)) ∨
    (∃ a : A, ∃ t : Fin p → A, ∃ i j : Fin p,
      i ≠ j ∧ t i = t j ∧ x = symbol k a t)}

noncomputable def exteriorD (A : Type u) [CommRing A] (p : ℕ) :
    FormSymbols k A p →ₗ[k] FormSymbols k A (p + 1) :=
  Finsupp.linearCombination k fun s => symbol k 1 (Fin.cons s.1 s.2)

end Forms

section Cech

variable {X : Scheme.{u}} {ι : Type u}

/-- The intersection corresponding to a tuple of cover indices. -/
noncomputable def intersection (U : ι → X.Opens) {q : ℕ} (t : Fin q → ι) :
    X.Opens :=
  ⨅ j, U (t j)

variable (k : Type u) [Field k]

/-- Scalar multiplication on sections is induced by the structure map to Spec k. -/
noncomputable abbrev sectionAlgebra (f : X ⟶ Spec (CommRingCat.of k)) (V : X.Opens) :
    Algebra k Γ(X, V) :=
  (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ V (by simp)).hom).toAlgebra

abbrev CechTerm (U : ι → X.Opens) (p q : ℕ) :=
  (t : Fin (q + 1) → ι) → FormSymbols k Γ(X, intersection U t) p

noncomputable def cechD (U : ι → X.Opens) (p q : ℕ) :
    CechTerm k U p q →ₗ[k] CechTerm k U p (q + 1) :=
  LinearMap.pi fun t => ∑ i : Fin (q + 2),
    let s := t ∘ i.succAbove
    let r : Γ(X, intersection U s) ⟶ Γ(X, intersection U t) :=
      X.presheaf.map (homOfLE (show intersection U t ≤ intersection U s from
        le_iInf fun j => iInf_le (fun h => U (t h)) (i.succAbove j))).op
    (-1 : k) ^ i.val •
      (Finsupp.lmapDomain k k (fun a => (r.hom a.1, r.hom ∘ a.2)) ∘ₗ LinearMap.proj s)

/-- Bidegrees in a given total degree. The first coordinate is form degree. -/
abbrev Bidegree (n : ℕ) := {pq : ℕ × ℕ // pq.1 + pq.2 = n}

abbrev Total (U : ι → X.Opens) (n : ℕ) :=
  (b : Bidegree n) → CechTerm k U b.val.1 b.val.2

/-- The total differential is the Čech differential plus the exterior
differential with sign determined by the Čech degree. -/
noncomputable def totalD (U : ι → X.Opens) (n : ℕ) :
    Total k U n →ₗ[k] Total k U (n + 1) :=
  LinearMap.pi fun ⟨⟨p, q⟩, h⟩ =>
    (match q with
    | 0 => 0
    | q + 1 => cechD k U p q ∘ₗ LinearMap.proj (⟨(p, q), by omega⟩ : Bidegree n)) +
    (match p with
    | 0 => 0
    | p + 1 => (-1 : k) ^ q • (LinearMap.pi fun t =>
        exteriorD k Γ(X, intersection U t) p ∘ₗ
          LinearMap.proj t ∘ₗ LinearMap.proj (⟨(p, q), by omega⟩ : Bidegree n)))

noncomputable def totalRelations (f : X ⟶ Spec (CommRingCat.of k))
    (U : ι → X.Opens) (n : ℕ) : Submodule k (Total k U n) :=
  Submodule.pi Set.univ fun b => Submodule.pi Set.univ fun t =>
    letI := sectionAlgebra k f (intersection U t)
    formRelations k Γ(X, intersection U t) b.val.1

noncomputable def cycles (f : X ⟶ Spec (CommRingCat.of k)) (U : ι → X.Opens) (n : ℕ) :
    Submodule k (Total k U n) :=
  (totalRelations k f U (n + 1)).comap (totalD k U n)

noncomputable def boundaries (U : ι → X.Opens) (n : ℕ) : Submodule k (Total k U n) :=
  match n with
  | 0 => ⊥
  | n + 1 => LinearMap.range (totalD k U n)

/-- Representatives of cycles modulo the boundaries and form relations. -/
noncomputable def cohomologyRelations (f : X ⟶ Spec (CommRingCat.of k))
    (U : ι → X.Opens) (n : ℕ) : Submodule k (cycles k f U n) :=
  (totalRelations k f U n ⊔ boundaries k U n).comap (cycles k f U n).subtype

/-- The quotient module paired with its projection. -/
def quotientModule (R : Type u) [Ring R] (M : Type u)
    [AddCommGroup M] [Module R M] (P : Submodule R M) :
    Σ Q : ModuleCat R, M →ₗ[R] Q :=
  ⟨ModuleCat.of R (M ⧸ P), P.mkQ⟩

noncomputable def deRhamQuotient (f : X ⟶ Spec (CommRingCat.of k))
    (U : ι → X.Opens) (n : ℕ) : Σ Q : ModuleCat k, (↥(cycles k f U n)) →ₗ[k] Q :=
  quotientModule k (cycles k f U n) (cohomologyRelations k f U n)

abbrev DeRhamH (f : X ⟶ Spec (CommRingCat.of k)) (U : ι → X.Opens) (n : ℕ) : Type u :=
  (deRhamQuotient k f U n).1

noncomputable def classOf (f : X ⟶ Spec (CommRingCat.of k)) (U : ι → X.Opens) (n : ℕ)
    (x : cycles k f U n) : DeRhamH k f U n :=
  (deRhamQuotient k f U n).2 x

/-- Pull back representatives along a morphism and extend their coefficients. -/
noncomputable def pullSymbols (L : Type u) [Field L] [Algebra k L] {Y : Scheme.{u}}
    (π : Y ⟶ X) (U : ι → X.Opens) (n : ℕ) (x : Total k U n) :
    Total L (fun i => π ⁻¹ᵁ U i) n :=
  fun b t =>
    let r := (π.appLE (intersection U t)
      (intersection (fun i => π ⁻¹ᵁ U i) t) (by
        intro y hy
        change π.base y ∈ (↑(⨅ j, U (t j)) : Set X)
        rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
        intro j
        exact (iInf_le (fun h => π ⁻¹ᵁ U (t h)) j) hy)).hom
    (x b t).sum fun a c => algebraMap k L c • symbol L (r a.1) (r ∘ a.2)

end Cech

/-- The extension of scalars map is an isomorphism in every cohomological degree. -/
theorem main : ∀ (K L : Type u) [Field K] [CharZero K] [Field L] [Algebra K L]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
    [Smooth f] [IsSeparated f] [CompactSpace X] (n : ℕ),
    let g := Spec.map (CommRingCat.ofHom (algebraMap K L))
    let π : pullback f g ⟶ X := pullback.fst f g
    let fL : pullback f g ⟶ Spec (CommRingCat.of L) := pullback.snd f g
    let cover := X.affineCover.finiteSubcover
    let U : cover.I₀ → X.Opens := fun i => (cover.f i).opensRange
    let UL := fun i => π ⁻¹ᵁ U i
    ∃ e : (L ⊗[K] DeRhamH K f U n) ≃ₗ[L] DeRhamH L fL UL n,
      ∀ x : cycles K f U n,
        ∃ hx : pullSymbols K L π U n x.val ∈ cycles L fL UL n,
          e (TensorProduct.tmul K 1 (classOf K f U n x)) =
            classOf L fL UL n ⟨pullSymbols K L π U n x.val, hx⟩ := by
  sorry

end OMA.S_mo_325608
