import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.WittVector.Basic

/-!
# Isocrystals on simply connected varieties

Source: https://mathoverflow.net/questions/384696

de Jong's conjecture (together with its convergent and stratified variants studied by
Esnault--Shiho and Esnault--Srinivas--Bost) predicts that on a connected smooth projective
variety `X` over an algebraically closed field `k` of characteristic `p > 0` with trivial
etale fundamental group, every coherent isocrystal is trivial (constant). This problem asks
whether the same triviality holds when coherent sheaves are replaced by quasi-coherent
sheaves: for every such variety `X`, is every quasi-coherent crystal on the crystalline site
`(X / W(k))_crys` isomorphic in the isocrystal category `QCrys(X / W(k))_Q` to a constant
quasi-coherent crystal pulled back from `Spec W(k)`?
-/

namespace OMA.S_mo_384696

open AlgebraicGeometry CategoryTheory

/-- Projective `n`-space over a field `k`. -/
noncomputable def projSpace (k : Type) [Field k] (n : ℕ) : Scheme.{0} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

/-- The canonical structure morphism `P^n_k -> Spec k`. -/
noncomputable def projSpaceToSpec (k : Type) [Field k] (n : ℕ) :
    projSpace k n ⟶ Spec (.of k) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)))

/-- A morphism `π : X -> Spec k` is projective over `k` if `X` admits a closed immersion into
some projective space `P^n_k` over `Spec k`. -/
def IsProjectiveOver {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Spec (.of k)) : Prop :=
  ∃ (n : ℕ) (ι : X ⟶ projSpace k n), IsClosedImmersion ι ∧ ι ≫ projSpaceToSpec k n = π

/-- A connected scheme `X` is etale simply connected (has trivial etale fundamental group) if
every nonempty connected finite etale cover of `X` is an isomorphism. -/
def IsEtaleSimplyConnected (X : Scheme.{0}) : Prop :=
  ∀ (Y : Scheme.{0}) (g : Y ⟶ X),
    IsFinite g → Etale g → Nonempty Y → ConnectedSpace Y → IsIso g

/-- An object `(U, T, δ)` of the crystalline site `(X / W(k))_crys`: a Zariski open `U` of `X`,
a `W(k)`-scheme `T` on which `p` is Zariski-locally nilpotent, a closed immersion `U -> T`
over `W(k)`, and a sheaf of divided powers on the ideal sheaf of `U` in `T` compatible with
open restrictions and with the canonical divided powers on `p W(k)`. -/
structure CrysObj (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {X : Scheme.{0}} (π : X ⟶ Spec (.of k)) where
  U : X.Opens
  T : Scheme.{0}
  toBase : T ⟶ Spec (.of (WittVector p k))
  isLocallyNilpotent_p :
    ∀ t : T, ∃ V : T.Opens, t ∈ V ∧ IsNilpotent (p : Γ(T, V))
  emb : U.toScheme ⟶ T
  isClosedImmersion_emb : IsClosedImmersion emb
  w : emb ≫ toBase = U.ι ≫ π ≫
    Spec.map (CommRingCat.ofHom (WittVector.constantCoeff (p := p) (R := k)))
  dpow : ∀ V : T.Opens, DividedPowers (RingHom.ker (emb.app V).hom)
  dpow_res : ∀ {V₁ V₂ : T.Opens} (h : V₁ ≤ V₂),
    DividedPowers.IsDPMorphism (dpow V₂) (dpow V₁) (T.presheaf.map (homOfLE h).op).hom
  dpow_base : ∀ (V : T.Opens) (m : ℕ),
    ((m.factorial / p ^ padicValNat p m.factorial : ℕ) : Γ(T, V)) *
      (dpow V).dpow m (p : Γ(T, V)) =
      (p : Γ(T, V)) ^ (m - padicValNat p m.factorial)

/-- A morphism `(U₁, T₁, δ₁) -> (U₂, T₂, δ₂)` in the crystalline site `(X / W(k))_crys`. -/
structure CrysHom {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {X : Scheme.{0}} {π : X ⟶ Spec (.of k)} (S₁ S₂ : CrysObj p π) where
  le_U : S₁.U ≤ S₂.U
  mor : S₁.T ⟶ S₂.T
  mor_toBase : mor ≫ S₂.toBase = S₁.toBase
  emb_mor : S₁.emb ≫ mor = X.homOfLE le_U ≫ S₂.emb
  mor_dpow : ∀ V : S₂.T.Opens,
    DividedPowers.IsDPMorphism (S₂.dpow V) (S₁.dpow (mor ⁻¹ᵁ V)) (mor.app V).hom

/-- A crystal of quasi-coherent `O_{X/W(k)}`-modules on `(X / W(k))_crys`. -/
structure QuasicoherentCrystal (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {X : Scheme.{0}} (π : X ⟶ Spec (.of k)) where
  val : ∀ S : CrysObj p π, S.T.Modules
  isQuasicoherent : ∀ S : CrysObj p π, SheafOfModules.IsQuasicoherent (val S)
  transition : ∀ {S₁ S₂ : CrysObj p π} (φ : CrysHom S₁ S₂),
    (Scheme.Modules.pullback φ.mor).obj (val S₂) ≅ val S₁
  transition_id : ∀ (S : CrysObj p π) (φ : CrysHom S S) (h : φ.mor = 𝟙 S.T),
    (transition φ).hom =
      (Scheme.Modules.pullbackCongr h).hom.app (val S) ≫
        (Scheme.Modules.pullbackId S.T).hom.app (val S)
  transition_comp : ∀ {S₁ S₂ S₃ : CrysObj p π}
      (φ : CrysHom S₁ S₂) (ψ : CrysHom S₂ S₃) (θ : CrysHom S₁ S₃)
      (h : θ.mor = φ.mor ≫ ψ.mor),
    (transition θ).hom =
      (Scheme.Modules.pullbackCongr h).hom.app (val S₃) ≫
        (Scheme.Modules.pullbackComp φ.mor ψ.mor).inv.app (val S₃) ≫
        (Scheme.Modules.pullback φ.mor).map (transition ψ).hom ≫
        (transition φ).hom

/-- A morphism of quasi-coherent crystals on `(X / W(k))_crys`. -/
structure CrystalHom {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {X : Scheme.{0}} {π : X ⟶ Spec (.of k)} (E₁ E₂ : QuasicoherentCrystal p π) where
  app : ∀ S : CrysObj p π, E₁.val S ⟶ E₂.val S
  naturality : ∀ {S₁ S₂ : CrysObj p π} (φ : CrysHom S₁ S₂),
    (Scheme.Modules.pullback φ.mor).map (app S₂) ≫ (E₂.transition φ).hom =
      (E₁.transition φ).hom ≫ app S₁

/-- Isomorphism in the isocrystal category `QCrys(X / W(k))_Q`, obtained from
`QCrys(X / W(k))` by tensoring `Hom`-groups with `Q`. -/
def IsIsocrystalIso {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {X : Scheme.{0}} {π : X ⟶ Spec (.of k)} (E₁ E₂ : QuasicoherentCrystal p π) : Prop :=
  ∃ (Φ : CrystalHom E₁ E₂) (Ψ : CrystalHom E₂ E₁) (N : ℕ),
    0 < N ∧
    (∀ S : CrysObj p π, Φ.app S ≫ Ψ.app S = N • 𝟙 (E₁.val S)) ∧
    (∀ S : CrysObj p π, Ψ.app S ≫ Φ.app S = N • 𝟙 (E₂.val S))

/-- A quasi-coherent crystal is constant if it is isomorphic to the pullback crystal of
`tilde M` along the base morphisms `T -> Spec W(k)` for some `W(k)`-module `M`. -/
def IsConstantCrystal {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {X : Scheme.{0}} {π : X ⟶ Spec (.of k)} (E : QuasicoherentCrystal p π) : Prop :=
  ∃ (M : ModuleCat.{0} (WittVector p k))
    (e : ∀ S : CrysObj p π,
      (Scheme.Modules.pullback S.toBase).obj (tilde M) ≅ E.val S),
    ∀ {S₁ S₂ : CrysObj p π} (φ : CrysHom S₁ S₂),
      (Scheme.Modules.pullback φ.mor).map (e S₂).hom ≫ (E.transition φ).hom =
        (Scheme.Modules.pullbackComp φ.mor S₂.toBase).hom.app (tilde M) ≫
          (Scheme.Modules.pullbackCongr φ.mor_toBase).hom.app (tilde M) ≫
          (e S₁).hom

/-- A quasi-coherent crystal is trivial (constant) as an isocrystal if it is isomorphic in
`QCrys(X / W(k))_Q` to a constant quasi-coherent crystal. -/
def IsConstantIsocrystal {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {X : Scheme.{0}} {π : X ⟶ Spec (.of k)} (E : QuasicoherentCrystal p π) : Prop :=
  ∃ C : QuasicoherentCrystal p π, IsConstantCrystal C ∧ IsIsocrystalIso E C

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
      (X : Scheme.{0}) (π : X ⟶ Spec (.of k)),
      IsProjectiveOver π → Smooth π → IsIntegral X → IsEtaleSimplyConnected X →
        ∀ E : QuasicoherentCrystal p π, IsConstantIsocrystal E := by
  sorry

end OMA.S_mo_384696
