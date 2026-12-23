import Mathlib

/-!
# Deformation rings and change of group

Source: https://mathoverflow.net/questions/123254
Credit: @kent234535

Let `f : G' →* G` be a continuous injective homomorphism between profinite groups with normal
image, let `O` be the ring of integers of a finite extension `K` of `ℚ_[p]` with finite residue
field `k`, and let `C` be the category of complete Noetherian local `O`-algebras with residue
field `k` (and local `O`-algebra homomorphisms inducing the identity on `k`). For a continuous
representation `ρ_bar : G →* GL_n(k)` and its restriction `ρ_bar.comp f : G' →* GL_n(k)`, the
question asks whether, when the framed deformation functors `D^□` and `D'^□` are representable
by `R` and `R'` in `C`, the ring `R` must be a finite `R'`-algebra under the induced morphism
`R' → R` (without assuming irreducibility of `ρ_bar` or `ρ_bar.comp f`).
-/

namespace OMA.S_mo_123254

/-- Objects of the category `C`: complete Noetherian local `O`-algebras with residue field `k`. -/
structure CNLObj (O k : Type) [CommRing O] [IsLocalRing O] [Field k] (resO : O →+* k) where
  /-- Underlying ring of the object. -/
  carrier : Type
  [commRing : CommRing carrier]
  [isLocalRing : IsLocalRing carrier]
  [isNoetherian : IsNoetherianRing carrier]
  [algebra : Algebra O carrier]
  [isLocalHom : IsLocalHom (algebraMap O carrier)]
  [isComplete : IsAdicComplete (IsLocalRing.maximalIdeal carrier) carrier]
  /-- Identification of the residue field with `k`. -/
  resIso : IsLocalRing.ResidueField carrier ≃+* k
  /-- Compatibility of the residue field identification with the `O`-algebra structure. -/
  res_comp : (resIso.toRingHom.comp (IsLocalRing.residue carrier)).comp (algebraMap O carrier) = resO

instance {O k : Type} [CommRing O] [IsLocalRing O] [Field k] {resO : O →+* k}
    (A : CNLObj O k resO) : CommRing A.carrier := A.commRing

instance {O k : Type} [CommRing O] [IsLocalRing O] [Field k] {resO : O →+* k}
    (A : CNLObj O k resO) : IsLocalRing A.carrier := A.isLocalRing

instance {O k : Type} [CommRing O] [IsLocalRing O] [Field k] {resO : O →+* k}
    (A : CNLObj O k resO) : IsNoetherianRing A.carrier := A.isNoetherian

instance {O k : Type} [CommRing O] [IsLocalRing O] [Field k] {resO : O →+* k}
    (A : CNLObj O k resO) : Algebra O A.carrier := A.algebra

instance {O k : Type} [CommRing O] [IsLocalRing O] [Field k] {resO : O →+* k}
    (A : CNLObj O k resO) : IsLocalHom (algebraMap O A.carrier) := A.isLocalHom

instance {O k : Type} [CommRing O] [IsLocalRing O] [Field k] {resO : O →+* k}
    (A : CNLObj O k resO) : IsAdicComplete (IsLocalRing.maximalIdeal A.carrier) A.carrier := A.isComplete

/-- The residue map `A.carrier →+* k` induced by `A.resIso`. -/
noncomputable def CNLObj.res {O k : Type} [CommRing O] [IsLocalRing O] [Field k] {resO : O →+* k}
    (A : CNLObj O k resO) : A.carrier →+* k :=
  A.resIso.toRingHom.comp (IsLocalRing.residue A.carrier)

/-- Morphisms in `C`: local `O`-algebra homomorphisms inducing the identity on residue fields. -/
structure CNLHom {O k : Type} [CommRing O] [IsLocalRing O] [Field k] {resO : O →+* k}
    (A B : CNLObj O k resO) where
  /-- Underlying `O`-algebra homomorphism. -/
  toAlgHom : A.carrier →ₐ[O] B.carrier
  [isLocalHom : IsLocalHom toAlgHom.toRingHom]
  /-- Compatibility with the residue field identifications (identity on `k`). -/
  res_comp : B.res.comp toAlgHom.toRingHom = A.res

instance {O k : Type} [CommRing O] [IsLocalRing O] [Field k] {resO : O →+* k}
    {A B : CNLObj O k resO} (φ : CNLHom A B) : IsLocalHom φ.toAlgHom.toRingHom := φ.isLocalHom

/-- A continuous lift of `ρ_bar : G →* GL_n(k)` to `A ∈ C` (with the `m_A`-adic topology). -/
structure Lift {O k : Type} [CommRing O] [IsLocalRing O] [Field k] {resO : O →+* k}
    (G : Type) [Group G] [TopologicalSpace G]
    (n : ℕ) (ρ_bar : G →* Matrix.GeneralLinearGroup (Fin n) k)
    (A : CNLObj O k resO) where
  /-- Underlying group homomorphism into `GL_n(A)`. -/
  toMonoidHom : G →* Matrix.GeneralLinearGroup (Fin n) A.carrier
  /-- Entrywise continuity with respect to the `m_A`-adic topology on `A`. -/
  continuous_entries :
    letI : TopologicalSpace A.carrier := (IsLocalRing.maximalIdeal A.carrier).adicTopology
    ∀ i j : Fin n, Continuous (fun g => (toMonoidHom g).val i j)
  /-- Reduction modulo `m_A` equals `ρ_bar`. -/
  lifts : ∀ g : G, ∀ i j : Fin n, A.res ((toMonoidHom g).val i j) = (ρ_bar g).val i j

/-- `ρB` is the pushforward of `ρA` along `φ : A → B`. -/
def IsPushforward {O k : Type} [CommRing O] [IsLocalRing O] [Field k] {resO : O →+* k}
    {G : Type} [Group G] [TopologicalSpace G] {n : ℕ}
    {ρ_bar : G →* Matrix.GeneralLinearGroup (Fin n) k}
    {A B : CNLObj O k resO} (φ : CNLHom A B)
    (ρA : Lift G n ρ_bar A) (ρB : Lift G n ρ_bar B) : Prop :=
  ∀ g : G, ∀ i j : Fin n, φ.toAlgHom ((ρA.toMonoidHom g).val i j) = (ρB.toMonoidHom g).val i j

/-- `(R, ρ_univ)` represents the framed deformation functor `D^□` on `C`. -/
def Represents {O k : Type} [CommRing O] [IsLocalRing O] [Field k] {resO : O →+* k}
    (G : Type) [Group G] [TopologicalSpace G] (n : ℕ)
    (ρ_bar : G →* Matrix.GeneralLinearGroup (Fin n) k)
    (R : CNLObj O k resO) (ρ_univ : Lift G n ρ_bar R) : Prop :=
  ∀ (A : CNLObj O k resO) (ρ : Lift G n ρ_bar A), ∃! φ : CNLHom R A, IsPushforward φ ρ_univ ρ

/-- Question of MathOverflow 123254: must the universal framed deformation ring `R` for `G`
be a finite `R'`-algebra under the change-of-group homomorphism `R' → R`? -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
      [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
      [IsLocalRing (integralClosure ℤ_[p] K)]
      (k : Type) [Field k] [Finite k]
      (e_res : IsLocalRing.ResidueField (integralClosure ℤ_[p] K) ≃+* k)
      (G' G : Type) [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
      [CompactSpace G'] [T2Space G'] [TotallyDisconnectedSpace G']
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      (f : G' →* G), Continuous f → Function.Injective f → f.range.Normal →
      ∀ (n : ℕ), 0 < n →
      ∀ (ρ_bar : G →* Matrix.GeneralLinearGroup (Fin n) k),
        (letI : TopologicalSpace k := ⊥
          ∀ i j : Fin n, Continuous (fun g => (ρ_bar g).val i j)) →
      ∀ (R : CNLObj (integralClosure ℤ_[p] K) k
          (e_res.toRingHom.comp (IsLocalRing.residue (integralClosure ℤ_[p] K))))
        (ρ_univ : Lift G n ρ_bar R), Represents G n ρ_bar R ρ_univ →
      ∀ (R' : CNLObj (integralClosure ℤ_[p] K) k
          (e_res.toRingHom.comp (IsLocalRing.residue (integralClosure ℤ_[p] K))))
        (ρ'_univ : Lift G' n (ρ_bar.comp f) R'), Represents G' n (ρ_bar.comp f) R' ρ'_univ →
      ∀ (ψ : CNLHom R' R),
        (∀ g' : G', ∀ i j : Fin n,
          ψ.toAlgHom ((ρ'_univ.toMonoidHom g').val i j) = (ρ_univ.toMonoidHom (f g')).val i j) →
        letI : Algebra R'.carrier R.carrier := ψ.toAlgHom.toRingHom.toAlgebra
        Module.Finite R'.carrier R.carrier := by
  sorry

end OMA.S_mo_123254
