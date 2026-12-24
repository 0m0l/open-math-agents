import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace OMA.S_mo_379491

/-- Projective `n`-space `ℙ^n_k = Proj k[X_0, ..., X_n]` over a field `k`. -/
noncomputable def projSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

/-- The closed subset `V_+(ℓ) ⊆ ℙ^n_k` defined by a homogeneous polynomial `ℓ`. -/
noncomputable def hyperplaneClosed (k : Type u) [Field k] (n : ℕ)
    (ℓ : MvPolynomial (Fin (n + 1)) k) : TopologicalSpace.Closeds (projSpace k n) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  ⟨ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) {ℓ},
    ProjectiveSpectrum.isClosed_zeroLocus
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) {ℓ}⟩

/-- The closed immersion `H_ℓ ↪ ℙ^n_k` of the hyperplane section `V_+(ℓ)` cut out by a
nonzero homogeneous linear form `ℓ` in `k[X_0, ..., X_n]`. -/
noncomputable def hyperplaneInclusion (k : Type u) [Field k] (n : ℕ)
    (ℓ : MvPolynomial (Fin (n + 1)) k) :
    (Scheme.IdealSheafData.vanishingIdeal (hyperplaneClosed k n ℓ)).subscheme ⟶
      projSpace k n :=
  (Scheme.IdealSheafData.vanishingIdeal (hyperplaneClosed k n ℓ)).subschemeι

/-- Sections over an open `U ⊆ X` of the dual sheaf `E^∨ = ℋom_{𝒪_X}(E, 𝒪_X)` of an
`𝒪_X`-module `E`: natural families of `𝒪_X(V)`-linear maps `E(V) → 𝒪_X(V)` for `V ≤ U`. -/
structure DualSection {X : Scheme.{u}} (E : X.Modules) (U : X.Opens) where
  app : ∀ (V : X.Opens), V ≤ U → (Γ(E, V) →ₗ[Γ(X, V)] Γ(X, V))
  naturality : ∀ ⦃W V : X.Opens⦄ (hWV : W ≤ V) (hVU : V ≤ U) (m : Γ(E, V)),
    app W (hWV.trans hVU) (E.presheaf.map (homOfLE hWV).op m) =
      X.presheaf.map (homOfLE hWV).op (app V hVU m)

/-- Pointwise sum of two sections of `E^∨` over `U`. -/
noncomputable def DualSection.add {X : Scheme.{u}} {E : X.Modules} {U : X.Opens}
    (φ ψ : DualSection E U) : DualSection E U where
  app V hVU := φ.app V hVU + ψ.app V hVU
  naturality _ _ hWV hVU m :=
    (congr_arg₂ (· + ·) (φ.naturality hWV hVU m) (ψ.naturality hWV hVU m)).trans
      (map_add (X.presheaf.map (homOfLE hWV).op).hom _ _).symm

/-- Scalar multiplication of `r ∈ 𝒪_X(U)` on a section of `E^∨` over `U`. -/
noncomputable def DualSection.smul {X : Scheme.{u}} {E : X.Modules} {U : X.Opens}
    (r : Γ(X, U)) (φ : DualSection E U) : DualSection E U where
  app V hVU := X.presheaf.map (homOfLE hVU).op r • φ.app V hVU
  naturality _ _ hWV hVU m :=
    (congr_arg₂ (· * ·)
      (ConcreteCategory.congr_hom
        (X.presheaf.map_comp (homOfLE hVU).op (homOfLE hWV).op) r)
      (φ.naturality hWV hVU m)).trans
      (map_mul (X.presheaf.map (homOfLE hWV).op).hom _ _).symm

/-- Restriction of a section of `E^∨` along an inclusion `V ≤ U`. -/
def DualSection.res {X : Scheme.{u}} {E : X.Modules} {U V : X.Opens}
    (hVU : V ≤ U) (φ : DualSection E U) : DualSection E V where
  app W hWV := φ.app W (hWV.trans hVU)
  naturality _ _ h₁ h₂ m := φ.naturality h₁ (h₂.trans hVU) m

/-- Sections over an open `U ⊆ X` of the double-dual sheaf `E^{∨∨} = ℋom_{𝒪_X}(E^∨, 𝒪_X)`:
natural families of `𝒪_X(V)`-linear maps `E^∨(V) → 𝒪_X(V)` for `V ≤ U`. -/
structure BidualSection {X : Scheme.{u}} (E : X.Modules) (U : X.Opens) where
  app : ∀ (V : X.Opens), V ≤ U → (DualSection E V → Γ(X, V))
  map_add : ∀ (V : X.Opens) (hVU : V ≤ U) (φ ψ : DualSection E V),
    app V hVU (DualSection.add φ ψ) = app V hVU φ + app V hVU ψ
  map_smul : ∀ (V : X.Opens) (hVU : V ≤ U) (r : Γ(X, V)) (φ : DualSection E V),
    app V hVU (DualSection.smul r φ) = r * app V hVU φ
  naturality : ∀ ⦃W V : X.Opens⦄ (hWV : W ≤ V) (hVU : V ≤ U) (φ : DualSection E V),
    app W (hWV.trans hVU) (DualSection.res hWV φ) =
      X.presheaf.map (homOfLE hWV).op (app V hVU φ)

/-- The canonical evaluation map `E(U) → E^{∨∨}(U)` into the double dual of `E`. -/
noncomputable def toBidualApp {X : Scheme.{u}} (E : X.Modules) (U : X.Opens)
    (s : Γ(E, U)) : BidualSection E U where
  app V hVU φ := φ.app V le_rfl (E.presheaf.map (homOfLE hVU).op s)
  map_add _ _ _ _ := rfl
  map_smul V hVU r φ :=
    congr_arg (· * φ.app V le_rfl (E.presheaf.map (homOfLE hVU).op s))
      (ConcreteCategory.congr_hom (X.presheaf.map_id (op V)) r)
  naturality _ _ hWV hVU φ :=
    (congr_arg (φ.app _ (le_rfl.trans hWV))
      (ConcreteCategory.congr_hom
        (E.presheaf.map_comp (homOfLE hVU).op (homOfLE hWV).op) s)).trans
      (φ.naturality hWV le_rfl (E.presheaf.map (homOfLE hVU).op s))

/-- A coherent sheaf `E` on a Noetherian scheme `X` is reflexive if `E` is quasi-coherent of
finite presentation and the canonical map `E → E^{∨∨}` is an isomorphism on every open. -/
def IsReflexive {X : Scheme.{u}} (E : X.Modules) : Prop :=
  SheafOfModules.IsFinitePresentation E ∧
    ∀ U : X.Opens, Function.Bijective (toBidualApp E U)

/-- The open complement `X \ {p}` of a closed point `p ∈ X`. -/
def pointCompl {X : Scheme.{u}} (p : X) (hp : IsClosed ({p} : Set X)) : X.Opens :=
  ⟨({p} : Set X)ᶜ, hp.isOpen_compl⟩

/-- A sheaf `E` on `X` is a vector bundle outside a closed point `p ∈ X` if its restriction
to `X \ {p}` is locally free of finite type. -/
def IsVectorBundleOutside {X : Scheme.{u}} (E : X.Modules) (p : X)
    (hp : IsClosed ({p} : Set X)) : Prop :=
  SheafOfModules.IsLocallyFree (E.restrict (pointCompl p hp).ι) ∧
    SheafOfModules.IsFiniteType (E.restrict (pointCompl p hp).ι)

/-- For every algebraically closed field `k` and all sufficiently large `n`, if `E` is a
coherent reflexive sheaf on `ℙ^n_k` that is a vector bundle outside a closed point `p`, and
`H_ℓ = V_+(ℓ) ⊆ ℙ^n_k` is a hyperplane section containing `p`, must the restriction of `E`
to `H_ℓ` be reflexive? -/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k],
      ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
        ∀ (E : (projSpace k n).Modules),
          IsReflexive E →
          ∀ (p : projSpace k n) (hp : IsClosed ({p} : Set (projSpace k n))),
            IsVectorBundleOutside E p hp →
            ∀ (ℓ : MvPolynomial (Fin (n + 1)) k),
              ℓ.IsHomogeneous 1 →
              ℓ ≠ 0 →
              p ∈ (hyperplaneClosed k n ℓ : Set (projSpace k n)) →
              IsReflexive
                ((Scheme.Modules.pullback (hyperplaneInclusion k n ℓ)).obj E) := by
  sorry

end OMA.S_mo_379491
