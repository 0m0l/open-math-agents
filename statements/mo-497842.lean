import Mathlib

/-!
# Representations of Frobenius kernels vs F_p -points of smooth unipotent groups

Source: https://mathoverflow.net/questions/497842

Let `G` be a smooth unipotent algebraic group over the integers of dimension `n`, and let `p` be a
prime with `k = 𝔽_p` the finite field of order `p`. Let `G₁` denote the first Frobenius kernel of
the base change of `G` to `k`. Question 1 asks whether the representation type over `k` (taking
values in `{'finite', 'tame', 'wild'}` with `'finite' < 'tame' < 'wild'`) of `G(k)` (regarded as a
constant group scheme over `k`) is always equal to that of `G₁`.
-/

namespace OMA.S_mo_497842

open scoped TensorProduct

/-- The ordered set of representation types `{'finite', 'tame', 'wild'}` ordered by
`'finite' < 'tame' < 'wild'`. -/
inductive RepType : Type
  | finite
  | tame
  | wild
  deriving DecidableEq

/-- Rank map `RepType → Fin 3` encoding `'finite' < 'tame' < 'wild'`. -/
def RepType.rank : RepType → Fin 3
  | .finite => 0
  | .tame => 1
  | .wild => 2

instance : LinearOrder RepType :=
  LinearOrder.lift' RepType.rank fun a b h =>
    match a, b, h with
    | .finite, .finite, _ => rfl
    | .tame, .tame, _ => rfl
    | .wild, .wild, _ => rfl

/-- An `S`-action `ρ : S → Module.End K V` on a `K`-vector space `V` is indecomposable if `V` is
nontrivial and has no direct-sum decomposition into two nonzero `ρ`-invariant `K`-subspaces. -/
def IsIndecompAction {K V S : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ρ : S → Module.End K V) : Prop :=
  Nontrivial V ∧
    ∀ P Q : Submodule K V,
      (∀ s : S, P.map (ρ s) ≤ P) →
      (∀ s : S, Q.map (ρ s) ≤ Q) →
      IsCompl P Q → P = ⊥ ∨ Q = ⊥

/-- Two `S`-actions `ρ₁` and `ρ₂` are isomorphic if some `K`-linear equivalence intertwines them. -/
def ActionIso {K V₁ V₂ S : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] (ρ₁ : S → Module.End K V₁) (ρ₂ : S → Module.End K V₂) : Prop :=
  ∃ e : V₁ ≃ₗ[K] V₂, ∀ (s : S) (v : V₁), e (ρ₁ s v) = ρ₂ s (e v)

/-- Evaluation of a one-parameter polynomial matrix family `Φ : S → M_d(K[X])` at `c : K`,
corresponding to the specialization `M ⊗_{K[X]} (K[X] / (X - c))`. -/
noncomputable def evalMatrixFamily {K S : Type*} [Field K] {d : ℕ}
    (Φ : S → Matrix (Fin d) (Fin d) (Polynomial K)) (c : K) :
    S → Module.End K (Fin d → K) :=
  fun s => Matrix.toLin' ((Φ s).map (Polynomial.eval c))

/-- Multiplication map `A ⊗[ℤ] A →ₐ[ℤ] A` of a commutative ring `A`. -/
noncomputable def mulAlgHomZ (A : Type*) [CommRing A] : A ⊗[ℤ] A →ₐ[ℤ] A :=
  Algebra.TensorProduct.lift (AlgHom.id ℤ A) (AlgHom.id ℤ A) fun _ _ => Commute.all _ _

/-- An affine group scheme `G = Spec A` over `ℤ`, presented by a commutative `ℤ`-Hopf algebra
structure on `A`. -/
structure AffineGroupSchemeOverZ (A : Type) [CommRing A] where
  comul : A →ₐ[ℤ] A ⊗[ℤ] A
  counit : A →ₐ[ℤ] ℤ
  antipode : A →ₐ[ℤ] A
  coassoc :
    ((Algebra.TensorProduct.assoc ℤ ℤ ℤ A A A).toAlgHom.comp
        (Algebra.TensorProduct.map comul (AlgHom.id ℤ A))).comp comul =
      (Algebra.TensorProduct.map (AlgHom.id ℤ A) comul).comp comul
  left_counit :
    ((Algebra.TensorProduct.lid ℤ A).toAlgHom.comp
        (Algebra.TensorProduct.map counit (AlgHom.id ℤ A))).comp comul = AlgHom.id ℤ A
  right_counit :
    ((Algebra.TensorProduct.rid ℤ ℤ A).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id ℤ A) counit)).comp comul = AlgHom.id ℤ A
  left_antipode :
    ((mulAlgHomZ A).comp
        (Algebra.TensorProduct.map antipode (AlgHom.id ℤ A))).comp comul =
      (Algebra.ofId ℤ A).comp counit
  right_antipode :
    ((mulAlgHomZ A).comp
        (Algebra.TensorProduct.map (AlgHom.id ℤ A) antipode)).comp comul =
      (Algebra.ofId ℤ A).comp counit

/-- Comultiplication on the base-changed coordinate algebra `R ⊗[ℤ] A` of `G_R`. -/
noncomputable def AffineGroupSchemeOverZ.baseComul {A : Type} [CommRing A]
    (G : AffineGroupSchemeOverZ A) (R : Type*) [CommRing R] :
    (R ⊗[ℤ] A) →ₐ[R] (R ⊗[ℤ] A) ⊗[R] (R ⊗[ℤ] A) :=
  let inc : A →ₐ[ℤ] R ⊗[ℤ] A := Algebra.TensorProduct.includeRight
  let toL : A →ₐ[ℤ] (R ⊗[ℤ] A) ⊗[R] (R ⊗[ℤ] A) :=
    ((Algebra.TensorProduct.includeLeft :
      R ⊗[ℤ] A →ₐ[R] (R ⊗[ℤ] A) ⊗[R] (R ⊗[ℤ] A)).restrictScalars ℤ).comp inc
  let toR : A →ₐ[ℤ] (R ⊗[ℤ] A) ⊗[R] (R ⊗[ℤ] A) :=
    ((Algebra.TensorProduct.includeRight :
      R ⊗[ℤ] A →ₐ[R] (R ⊗[ℤ] A) ⊗[R] (R ⊗[ℤ] A)).restrictScalars ℤ).comp inc
  Algebra.TensorProduct.lift
    (Algebra.ofId R ((R ⊗[ℤ] A) ⊗[R] (R ⊗[ℤ] A)))
    ((Algebra.TensorProduct.lift toL toR fun a b => Commute.all (toL a) (toR b)).comp G.comul)
    fun r _ => Algebra.commutes r _

/-- Counit on the base-changed coordinate algebra `R ⊗[ℤ] A` of `G_R`. -/
noncomputable def AffineGroupSchemeOverZ.baseCounit {A : Type} [CommRing A]
    (G : AffineGroupSchemeOverZ A) (R : Type*) [CommRing R] : (R ⊗[ℤ] A) →ₐ[R] R :=
  Algebra.TensorProduct.lift (AlgHom.id R R) ((Algebra.ofId ℤ R).comp G.counit)
    fun _ _ => Commute.all _ _

/-- Right `G_K`-comodule predicate on a `K`-vector space `V`. -/
def AffineGroupSchemeOverZ.IsComodule {A : Type} [CommRing A] (G : AffineGroupSchemeOverZ A)
    (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (ρ : V →ₗ[K] V ⊗[K] (K ⊗[ℤ] A)) : Prop :=
  (∀ v : V,
      TensorProduct.rid K V
        (TensorProduct.map LinearMap.id (G.baseCounit K).toLinearMap (ρ v)) = v) ∧
    (∀ v : V,
      TensorProduct.assoc K V (K ⊗[ℤ] A) (K ⊗[ℤ] A)
          (TensorProduct.map ρ LinearMap.id (ρ v)) =
        TensorProduct.map LinearMap.id (G.baseComul K).toLinearMap (ρ v))

/-- `G = Spec A` is a smooth unipotent algebraic group over `ℤ` of dimension `n`: `A` is smooth
over `ℤ`, and over every field `K` the fiber `G_K = Spec (K ⊗[ℤ] A)` is connected (hence an
integral domain) of Krull dimension `n` and unipotent (every nonzero right `G_K`-comodule admits a
nonzero fixed vector; SGA3 Exp. XVII Déf. 1.1, Waterhouse §8.3). -/
def AffineGroupSchemeOverZ.IsSmoothUnipotent {A : Type} [CommRing A]
    (G : AffineGroupSchemeOverZ A) (n : ℕ) : Prop :=
  Algebra.Smooth ℤ A ∧
    ∀ (K : Type) [Field K],
      IsDomain (K ⊗[ℤ] A) ∧
        ringKrullDim (K ⊗[ℤ] A) = (n : WithBot ℕ∞) ∧
        ∀ (V : Type) [AddCommGroup V] [Module K V] [Nontrivial V]
          (ρ : V →ₗ[K] V ⊗[K] (K ⊗[ℤ] A)),
          G.IsComodule K V ρ → ∃ v : V, v ≠ 0 ∧ ρ v = v ⊗ₜ[K] (1 : K ⊗[ℤ] A)

/-- Group multiplication on `G(R) = (A →+* R)` induced by `G.comul`. -/
noncomputable def AffineGroupSchemeOverZ.pointMul {A : Type} [CommRing A]
    (G : AffineGroupSchemeOverZ A) {R : Type*} [CommRing R] (g h : A →+* R) : A →+* R :=
  ((Algebra.TensorProduct.lift (AlgHom.ofLinearMap g.toIntLinearMap g.map_one g.map_mul)
      (AlgHom.ofLinearMap h.toIntLinearMap h.map_one h.map_mul)
      (fun _ _ => Commute.all _ _)).comp G.comul).toRingHom

/-- Identity element of `G(R) = (A →+* R)` induced by `G.counit`. -/
def AffineGroupSchemeOverZ.pointOne {A : Type} [CommRing A]
    (G : AffineGroupSchemeOverZ A) (R : Type*) [CommRing R] : A →+* R :=
  (Int.castRingHom R).comp G.counit.toRingHom

/-- Unital multiplicative representation of the group of `k`-points `G(k)` in a ring `E`
(equivalently, a `K`-algebra homomorphism `K[G(k)] → E`). -/
def IsPointRep {A : Type} [CommRing A] (G : AffineGroupSchemeOverZ A) (k : Type*) [CommRing k]
    {E : Type*} [Semiring E] (σ : (A →+* k) → E) : Prop :=
  σ (G.pointOne k) = 1 ∧ ∀ g h : A →+* k, σ (G.pointMul g h) = σ g * σ h

/-- `G(k)` (over `K = AlgebraicClosure k`) has finite representation type. -/
def IsFinitePointRepType {A : Type} [CommRing A] (G : AffineGroupSchemeOverZ A)
    (k : Type*) [Field k] : Prop :=
  ∃ (m : ℕ) (d : Fin m → ℕ)
    (ρ : ∀ i : Fin m,
      (A →+* k) → Module.End (AlgebraicClosure k) (Fin (d i) → AlgebraicClosure k)),
    (∀ i : Fin m, IsPointRep G k (ρ i)) ∧
      ∀ (n : ℕ)
        (σ : (A →+* k) → Module.End (AlgebraicClosure k) (Fin n → AlgebraicClosure k)),
        IsPointRep G k σ → IsIndecompAction σ → ∃ i : Fin m, ActionIso σ (ρ i)

/-- `G(k)` (over `K = AlgebraicClosure k`) has tame representation type. -/
def IsTamePointRepType {A : Type} [CommRing A] (G : AffineGroupSchemeOverZ A)
    (k : Type*) [Field k] : Prop :=
  ¬ IsFinitePointRepType G k ∧
    ∀ d : ℕ,
      ∃ (m : ℕ)
        (Φ : Fin m → (A →+* k) →
          Matrix (Fin d) (Fin d) (Polynomial (AlgebraicClosure k)))
        (s : ℕ)
        (η : Fin s → (A →+* k) →
          Module.End (AlgebraicClosure k) (Fin d → AlgebraicClosure k)),
        (∀ i : Fin m, IsPointRep G k (Φ i)) ∧
        (∀ j : Fin s, IsPointRep G k (η j)) ∧
        ∀ σ : (A →+* k) → Module.End (AlgebraicClosure k) (Fin d → AlgebraicClosure k),
          IsPointRep G k σ → IsIndecompAction σ →
            (∃ j : Fin s, ActionIso σ (η j)) ∨
              (∃ (i : Fin m) (c : AlgebraicClosure k),
                ActionIso σ (evalMatrixFamily (Φ i) c))

/-- Representation type over `k` of the constant group scheme `G(k)` (via base change to
`AlgebraicClosure k` and Drozd's tame-and-wild dichotomy). -/
noncomputable def pointsRepType {A : Type} [CommRing A] (G : AffineGroupSchemeOverZ A)
    (k : Type*) [Field k] : RepType :=
  open scoped Classical in
  if IsFinitePointRepType G k then .finite
  else if IsTamePointRepType G k then .tame
  else .wild

/-- The defining Hopf ideal `I^{[p]} = (a^p : a ∈ ker ε)` of the first Frobenius kernel `(G₁)_K`
inside `𝒪(G_K) = K ⊗[ℤ] A` (Jantzen, *Representations of Algebraic Groups*, Part I, §9.2, §9.4). -/
noncomputable def AffineGroupSchemeOverZ.frobIdeal {A : Type} [CommRing A]
    (G : AffineGroupSchemeOverZ A) (p : ℕ) (K : Type*) [Field K] : Ideal (K ⊗[ℤ] A) :=
  Ideal.span ((fun a : K ⊗[ℤ] A => a ^ p) ''
    (RingHom.ker (G.baseCounit K).toRingHom : Set (K ⊗[ℤ] A)))

/-- Coordinate algebra `𝒪((G₁)_K) = (K ⊗[ℤ] A) / I^{[p]}` of the first Frobenius kernel `G₁`
base-changed to `K`. -/
abbrev AffineGroupSchemeOverZ.FrobCoord {A : Type} [CommRing A]
    (G : AffineGroupSchemeOverZ A) (p : ℕ) (K : Type*) [Field K] : Type _ :=
  (K ⊗[ℤ] A) ⧸ G.frobIdeal p K

/-- Convolution product on `Module.Dual K (K ⊗[ℤ] A)` induced by `G.baseComul K`. -/
noncomputable def AffineGroupSchemeOverZ.convMul {A : Type} [CommRing A]
    (G : AffineGroupSchemeOverZ A) {K : Type*} [Field K]
    (φ ψ : Module.Dual K (K ⊗[ℤ] A)) : Module.Dual K (K ⊗[ℤ] A) :=
  (TensorProduct.lid K K).toLinearMap.comp
    ((TensorProduct.map φ ψ).comp (G.baseComul K).toLinearMap)

/-- Pullback of a functional in `Dist((G₁)_K) = 𝒪((G₁)_K)*` to `𝒪(G_K) = K ⊗[ℤ] A`. -/
noncomputable def AffineGroupSchemeOverZ.pullDual {A : Type} [CommRing A]
    (G : AffineGroupSchemeOverZ A) (p : ℕ) {K : Type*} [Field K]
    (φ : Module.Dual K (G.FrobCoord p K)) : Module.Dual K (K ⊗[ℤ] A) :=
  φ.comp (Ideal.Quotient.mkₐ K (G.frobIdeal p K)).toLinearMap

/-- A `K`-algebra homomorphism `Dist((G₁)_K) = 𝒪((G₁)_K)* → E` defining a representation of the
first Frobenius kernel `G₁` over `K` in a `K`-algebra `E` (Jantzen, Part I, §7.7, §8.6, §9.2). -/
def IsFrobKernelRep {A : Type} [CommRing A] (G : AffineGroupSchemeOverZ A) (p : ℕ)
    (K : Type*) [Field K] {E : Type*} [Semiring E] [Algebra K E]
    (σ : Module.Dual K (G.FrobCoord p K) →ₗ[K] E) : Prop :=
  (∀ u : Module.Dual K (G.FrobCoord p K),
      G.pullDual p u = (G.baseCounit K).toLinearMap → σ u = 1) ∧
    (∀ φ ψ ω : Module.Dual K (G.FrobCoord p K),
      G.pullDual p ω = G.convMul (G.pullDual p φ) (G.pullDual p ψ) → σ ω = σ φ * σ ψ)

/-- The first Frobenius kernel `G₁` of `G_k` (`k = 𝔽_p`, base-changed to `K = AlgebraicClosure k`)
has finite representation type. -/
def IsFiniteFrobRepType {A : Type} [CommRing A] (G : AffineGroupSchemeOverZ A)
    (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (m : ℕ) (d : Fin m → ℕ)
    (ρ : ∀ i : Fin m,
      Module.Dual (AlgebraicClosure (ZMod p)) (G.FrobCoord p (AlgebraicClosure (ZMod p))) →ₗ[
        AlgebraicClosure (ZMod p)]
        Module.End (AlgebraicClosure (ZMod p)) (Fin (d i) → AlgebraicClosure (ZMod p))),
    (∀ i : Fin m, IsFrobKernelRep G p (AlgebraicClosure (ZMod p)) (ρ i)) ∧
      ∀ (n : ℕ)
        (σ : Module.Dual (AlgebraicClosure (ZMod p))
            (G.FrobCoord p (AlgebraicClosure (ZMod p))) →ₗ[AlgebraicClosure (ZMod p)]
          Module.End (AlgebraicClosure (ZMod p)) (Fin n → AlgebraicClosure (ZMod p))),
        IsFrobKernelRep G p (AlgebraicClosure (ZMod p)) σ →
          IsIndecompAction (⇑σ) → ∃ i : Fin m, ActionIso (⇑σ) (⇑(ρ i))

/-- The first Frobenius kernel `G₁` of `G_k` (`k = 𝔽_p`, base-changed to `K = AlgebraicClosure k`)
has tame representation type. -/
def IsTameFrobRepType {A : Type} [CommRing A] (G : AffineGroupSchemeOverZ A)
    (p : ℕ) [Fact p.Prime] : Prop :=
  ¬ IsFiniteFrobRepType G p ∧
    ∀ d : ℕ,
      ∃ (m : ℕ)
        (Φ : Fin m →
          Module.Dual (AlgebraicClosure (ZMod p)) (G.FrobCoord p (AlgebraicClosure (ZMod p))) →ₗ[
            AlgebraicClosure (ZMod p)]
            Matrix (Fin d) (Fin d) (Polynomial (AlgebraicClosure (ZMod p))))
        (s : ℕ)
        (η : Fin s →
          Module.Dual (AlgebraicClosure (ZMod p)) (G.FrobCoord p (AlgebraicClosure (ZMod p))) →ₗ[
            AlgebraicClosure (ZMod p)]
            Module.End (AlgebraicClosure (ZMod p)) (Fin d → AlgebraicClosure (ZMod p))),
        (∀ i : Fin m, IsFrobKernelRep G p (AlgebraicClosure (ZMod p)) (Φ i)) ∧
        (∀ j : Fin s, IsFrobKernelRep G p (AlgebraicClosure (ZMod p)) (η j)) ∧
        ∀ σ : Module.Dual (AlgebraicClosure (ZMod p))
              (G.FrobCoord p (AlgebraicClosure (ZMod p))) →ₗ[AlgebraicClosure (ZMod p)]
            Module.End (AlgebraicClosure (ZMod p)) (Fin d → AlgebraicClosure (ZMod p)),
          IsFrobKernelRep G p (AlgebraicClosure (ZMod p)) σ → IsIndecompAction (⇑σ) →
            (∃ j : Fin s, ActionIso (⇑σ) (⇑(η j))) ∨
              (∃ (i : Fin m) (c : AlgebraicClosure (ZMod p)),
                ActionIso (⇑σ) (evalMatrixFamily (⇑(Φ i)) c))

/-- Representation type over `k = 𝔽_p` of the first Frobenius kernel `G₁` of `G_k`. -/
noncomputable def frobKernelRepType {A : Type} [CommRing A] (G : AffineGroupSchemeOverZ A)
    (p : ℕ) [Fact p.Prime] : RepType :=
  open scoped Classical in
  if IsFiniteFrobRepType G p then .finite
  else if IsTameFrobRepType G p then .tame
  else .wild

/-- **Question 1 (MathOverflow 497842)**: For every smooth unipotent algebraic group `G` over `ℤ`
of dimension `n` and every prime `p` with `k = 𝔽_p`, is the representation type over `k` of `G(k)`
always equal to that of the first Frobenius kernel `G₁` of `G_k`? -/
theorem main :
    ∀ (n : ℕ) (A : Type) [CommRing A] (G : AffineGroupSchemeOverZ A),
      G.IsSmoothUnipotent n →
      ∀ (p : ℕ) [Fact p.Prime],
        pointsRepType G (ZMod p) = frobKernelRepType G p := by
  sorry

end OMA.S_mo_497842
