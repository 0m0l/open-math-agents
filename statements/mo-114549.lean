import Mathlib

/-!
# Invariants of reductive group actions and completion

Source: https://mathoverflow.net/questions/114549

Let `R` be a discrete valuation ring, `X = Spec A` a reduced affine scheme of finite type over
`Spec R`, and `G = Spec H` a reductive affine algebraic group scheme with connected fibers over
`Spec R` acting on `X`. Let `G'` be the formal completion of `G` at the identity in the special
fiber, and let `x` be a point in the special fiber of `X` defined over the residue field of `R`,
corresponding to a maximal ideal `m` of `A`. Set `m' = m ∩ A^G`.

The action of `G` on `X` induces an action of `G'` on the formal completion `X_x = Spf Â_m`,
giving a natural map `(A^G)_{m'}^ -> O_{X,x}^{G'}` from the `m'`-adic completion of the ring of
`G`-invariants to the ring of `G'`-invariant functions on `X_x`.

MathOverflow 114549 asks two explicit yes/no questions:
1. Must the natural map always be injective when `x` lies on every irreducible component of `X`
   that meets the closure of the orbit of `x`?
2. Must the natural map always be surjective in general?

We formalize `main` as the disjunction of the two positive statements so that a disproof (`¬ main`)
refutes both questions simultaneously (not merely one of them). For any discrete valuation ring `R`,
both the completed local ring `O_{X,x}` and `(A^G)_{m'}^` coincide with the `m`-adic and `m'`-adic
completions of `A` and `A^G` because `m` and `m'` are maximal ideals.
-/

namespace OMA.S_mo_114549

open scoped TensorProduct

/-- A commutative Hopf algebra over `R`, representing an affine group scheme `Spec H` over
`Spec R`. -/
structure CommHopfAlg (R : Type) [CommRing R] (H : Type) [CommRing H] [Algebra R H] where
  comul : H →ₐ[R] H ⊗[R] H
  counit : H →ₐ[R] R
  antipode : H →ₐ[R] H
  coassoc :
    ((Algebra.TensorProduct.assoc R R R H H H).toAlgHom.comp
      (Algebra.TensorProduct.map comul (AlgHom.id R H))).comp comul =
    (Algebra.TensorProduct.map (AlgHom.id R H) comul).comp comul
  counit_left :
    (Algebra.TensorProduct.lid R H).toAlgHom.comp
      ((Algebra.TensorProduct.map counit (AlgHom.id R H)).comp comul) = AlgHom.id R H
  counit_right :
    (Algebra.TensorProduct.rid R R H).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id R H) counit).comp comul) = AlgHom.id R H
  antipode_left :
    (Algebra.TensorProduct.lmul' R (S := H)).comp
      ((Algebra.TensorProduct.map antipode (AlgHom.id R H)).comp comul) =
    (Algebra.ofId R H).comp counit
  antipode_right :
    (Algebra.TensorProduct.lmul' R (S := H)).comp
      ((Algebra.TensorProduct.map (AlgHom.id R H) antipode).comp comul) =
    (Algebra.ofId R H).comp counit

/-- Canonical `R`-algebra map `H ⊗[R] H → (L ⊗[R] H) ⊗[L] (L ⊗[R] H)` sending
`h₁ ⊗ h₂ ↦ (1 ⊗ h₁) ⊗ (1 ⊗ h₂)`. -/
noncomputable def baseChangeComulMap {R H L : Type} [CommRing R] [CommRing H] [Algebra R H]
    [CommRing L] [Algebra R L] :
    H ⊗[R] H →ₐ[R] (L ⊗[R] H) ⊗[L] (L ⊗[R] H) :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft (R := L) (S := L)
        (A := L ⊗[R] H) (B := L ⊗[R] H)).restrictScalars R).comp
      (Algebra.TensorProduct.includeRight (R := R) (A := L) (B := H)))
    (((Algebra.TensorProduct.includeRight (R := L)
        (A := L ⊗[R] H) (B := L ⊗[R] H)).restrictScalars R).comp
      (Algebra.TensorProduct.includeRight (R := R) (A := L) (B := H)))
    (fun _ _ => Commute.all _ _)

/-- Predicate stating that `G_L` is the base change of the Hopf `R`-algebra `G` to `L`. -/
def IsBaseChangeHopf {R H L : Type} [CommRing R] [CommRing H] [Algebra R H]
    [CommRing L] [Algebra R L]
    (G : CommHopfAlg R H) (G_L : CommHopfAlg L (L ⊗[R] H)) : Prop :=
  (∀ h : H, G_L.comul (1 ⊗ₜ[R] h) = baseChangeComulMap (R := R) (H := H) (L := L) (G.comul h)) ∧
  (∀ h : H, G_L.counit (1 ⊗ₜ[R] h) = algebraMap R L (G.counit h)) ∧
  (∀ h : H, G_L.antipode (1 ⊗ₜ[R] h) = 1 ⊗ₜ[R] G.antipode h)

/-- A Hopf ideal `I` of a commutative Hopf algebra `G` over a field `K`, corresponding to a
closed subgroup scheme `Spec (B ⧸ I) ⊆ Spec B`. -/
def IsHopfIdeal {K B : Type} [Field K] [CommRing B] [Algebra K B]
    (G : CommHopfAlg K B) (I : Ideal B) : Prop :=
  I ≠ ⊤ ∧
  I ≤ RingHom.ker G.counit.toRingHom ∧
  (∀ h ∈ I,
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ K I) (G.comul h) = 0) ∧
  (∀ h ∈ I, G.antipode h ∈ I)

/-- A closed subgroup scheme `Spec (B ⧸ I)` is normal in `Spec B` if it is stable under
conjugation on all `K`-algebra points. -/
def IsNormalHopfIdeal {K B : Type} [Field K] [CommRing B] [Algebra K B]
    (G : CommHopfAlg K B) (I : Ideal B) : Prop :=
  ∀ (C : Type) [CommRing C] [Algebra K C] (g u : B →ₐ[K] C),
    I ≤ RingHom.ker u.toRingHom →
    I ≤ RingHom.ker
      ((Algebra.TensorProduct.lmul' K (S := C)).comp
        ((Algebra.TensorProduct.map
          ((Algebra.TensorProduct.lmul' K (S := C)).comp
            ((Algebra.TensorProduct.map g u).comp G.comul))
          (g.comp G.antipode)).comp G.comul)).toRingHom

/-- A closed subgroup scheme `Spec (B ⧸ I)` is unipotent if every nonzero right `(B ⧸ I)`-comodule
admits a nonzero invariant vector (Waterhouse/Milne characterization). -/
def IsUnipotentQuotient {K B : Type} [Field K] [CommRing B] [Algebra K B]
    (G : CommHopfAlg K B) (I : Ideal B) : Prop :=
  ∀ (qΔ : (B ⧸ I) →ₐ[K] (B ⧸ I) ⊗[K] (B ⧸ I)) (qε : (B ⧸ I) →ₐ[K] K),
    qΔ.comp (Ideal.Quotient.mkₐ K I) =
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ K I)).comp
        G.comul →
    qε.comp (Ideal.Quotient.mkₐ K I) = G.counit →
    ∀ (V : Type) [AddCommGroup V] [Module K V] [Nontrivial V]
      (coact : V →ₗ[K] V ⊗[K] (B ⧸ I)),
      ((TensorProduct.assoc K V (B ⧸ I) (B ⧸ I)).toLinearMap.comp
        ((LinearMap.rTensor (B ⧸ I) coact).comp coact) =
       (LinearMap.lTensor V qΔ.toLinearMap).comp coact) →
      ((TensorProduct.rid K V).toLinearMap.comp
        ((LinearMap.lTensor V qε.toLinearMap).comp coact) = LinearMap.id) →
      ∃ v : V, v ≠ 0 ∧ coact v = v ⊗ₜ[K] (1 : B ⧸ I)

/-- `Spec H` is a reductive affine algebraic group scheme with connected fibers over `Spec R`:
smooth and of finite type over `R`, with every geometric fiber `Spec (L ⊗[R] H)` (`L` algebraically
closed) connected and having trivial smooth connected normal unipotent subgroup scheme. -/
def IsReductiveConnected {R H : Type} [CommRing R] [CommRing H] [Algebra R H]
    (G : CommHopfAlg R H) : Prop :=
  Algebra.FiniteType R H ∧
  Algebra.Smooth R H ∧
  ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra R L],
    ConnectedSpace (PrimeSpectrum (L ⊗[R] H)) ∧
    ∀ (G_L : CommHopfAlg L (L ⊗[R] H)), IsBaseChangeHopf G G_L →
      ∀ (I : Ideal (L ⊗[R] H)),
        IsHopfIdeal G_L I →
        Algebra.Smooth L ((L ⊗[R] H) ⧸ I) →
        ConnectedSpace (PrimeSpectrum ((L ⊗[R] H) ⧸ I)) →
        IsNormalHopfIdeal G_L I →
        IsUnipotentQuotient G_L I →
        I = RingHom.ker G_L.counit.toRingHom

/-- A right coaction of a Hopf `R`-algebra `G` on an `R`-algebra `A`, corresponding to an action
of the affine group scheme `Spec H` on `Spec A`. -/
structure RightCoaction {R H : Type} [CommRing R] [CommRing H] [Algebra R H]
    (G : CommHopfAlg R H) (A : Type) [CommRing A] [Algebra R A] where
  coact : A →ₐ[R] A ⊗[R] H
  coassoc :
    ((Algebra.TensorProduct.assoc R R R A H H).toAlgHom.comp
      (Algebra.TensorProduct.map coact (AlgHom.id R H))).comp coact =
    (Algebra.TensorProduct.map (AlgHom.id R A) G.comul).comp coact
  counit :
    (Algebra.TensorProduct.rid R R A).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id R A) G.counit).comp coact) = AlgHom.id R A

/-- The ring of `G`-invariant global sections `O_X^G = { a ∈ A | ρ(a) = a ⊗ 1 }`. -/
def invariantSubalgebra {R H A : Type} [CommRing R] [CommRing H] [Algebra R H]
    [CommRing A] [Algebra R A] {G : CommHopfAlg R H}
    (act : RightCoaction G A) : Subalgebra R A :=
  AlgHom.equalizer act.coact Algebra.TensorProduct.includeLeft

/-- The maximal ideal of `H` corresponding to the identity element in the special fiber of `G`. -/
def idSpecialIdeal {R H : Type} [CommRing R] [IsLocalRing R]
    [CommRing H] [Algebra R H] (G : CommHopfAlg R H) : Ideal H :=
  Ideal.comap G.counit.toRingHom (IsLocalRing.maximalIdeal R)

/-- `m` corresponds to a point in the special fiber of `Spec A` defined over the residue field
of `R`. -/
def IsSpecialFiberRationalPoint (R : Type) {A : Type} [CommRing R] [IsLocalRing R]
    [CommRing A] [Algebra R A] (m : Ideal A) : Prop :=
  m.IsMaximal ∧
  Ideal.comap (algebraMap R A) m = IsLocalRing.maximalIdeal R ∧
  ∀ a : A, ∃ r : R, a - algebraMap R A r ∈ m

/-- The ring homomorphism `A → (A ⧸ m) ⊗[R] H` defining the orbit morphism `G_x → X`. -/
noncomputable def orbitRingHom {R H A : Type} [CommRing R] [CommRing H] [Algebra R H]
    [CommRing A] [Algebra R A] {G : CommHopfAlg R H}
    (act : RightCoaction G A) (m : Ideal A) : A →+* (A ⧸ m) ⊗[R] H :=
  ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R m) (AlgHom.id R H)).comp
    act.coact).toRingHom

/-- Every irreducible component of `Spec A` meeting the closure of the orbit of `x = m`
contains `x`. -/
def MeetsOrbitClosureImpliesMem {R H A : Type} [CommRing R] [CommRing H] [Algebra R H]
    [CommRing A] [Algebra R A] {G : CommHopfAlg R H}
    (act : RightCoaction G A) (m : Ideal A) (hm : m.IsMaximal) : Prop :=
  ∀ C : Set (PrimeSpectrum A),
    C ∈ irreducibleComponents (PrimeSpectrum A) →
    (C ∩ closure (Set.range (PrimeSpectrum.comap (orbitRingHom act m)))).Nonempty →
    (⟨m, hm.isPrime⟩ : PrimeSpectrum A) ∈ C

/-- An element `f ∈ Â_m` is invariant under the formal group `G' = Spf Ĥ_i` if its image under
the induced formal coaction equals `f ⊗̂ 1` in `Â_m ⊗̂ Ĥ_i = lim_{n,m} (A/m^n) ⊗_R (H/i^m)`. -/
def IsFormalInvariant {R H A : Type} [CommRing R] [IsLocalRing R]
    [CommRing H] [Algebra R H] [CommRing A] [Algebra R A]
    {G : CommHopfAlg R H} (act : RightCoaction G A) (m : Ideal A)
    (f : AdicCompletion m A) : Prop :=
  ∀ (n k : ℕ) (a : A),
    AdicCompletion.eval m A (n + k) f = Submodule.Quotient.mk a →
    Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ R (m ^ n))
      (Ideal.Quotient.mkₐ R (idSpecialIdeal G ^ k))
      (act.coact a) =
    Ideal.Quotient.mk (m ^ n) a ⊗ₜ[R] Ideal.Quotient.mk (idSpecialIdeal G ^ k) 1

/-- Graph relation for the natural map `(A^G)_{m'}^ → Â_m` where `m' = m ∩ A^G`. -/
def MapsToFormal {R H A : Type} [CommRing R] [CommRing H] [Algebra R H]
    [CommRing A] [Algebra R A] {G : CommHopfAlg R H}
    (act : RightCoaction G A) (m : Ideal A)
    (g : AdicCompletion (m.comap (invariantSubalgebra act).val.toRingHom)
      (invariantSubalgebra act))
    (f : AdicCompletion m A) : Prop :=
  ∀ (n : ℕ) (b : invariantSubalgebra act),
    AdicCompletion.eval (m.comap (invariantSubalgebra act).val.toRingHom)
      (invariantSubalgebra act) n g = Submodule.Quotient.mk b →
    AdicCompletion.eval m A n f = Submodule.Quotient.mk b.val

/-- Question 1: Does the natural map `(O_X^G)_{m'}^ → O_{X,x}^{G'}` always have trivial kernel
(i.e. is injective) whenever `x` lies on every irreducible component meeting the orbit closure
of `x`? -/
def AlwaysInjective : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (H : Type) [CommRing H] [Algebra R H] (G : CommHopfAlg R H),
    IsReductiveConnected G →
    ∀ (A : Type) [CommRing A] [Algebra R A],
      IsReduced A → Algebra.FiniteType R A →
      ∀ (act : RightCoaction G A) (m : Ideal A) (hx : IsSpecialFiberRationalPoint R m),
        MeetsOrbitClosureImpliesMem act m hx.1 →
        ∀ g₁ g₂ f, MapsToFormal act m g₁ f → MapsToFormal act m g₂ f → g₁ = g₂

/-- Question 2: Is the natural map `(O_X^G)_{m'}^ → O_{X,x}^{G'}` always surjective in general? -/
def AlwaysSurjective : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (H : Type) [CommRing H] [Algebra R H] (G : CommHopfAlg R H),
    IsReductiveConnected G →
    ∀ (A : Type) [CommRing A] [Algebra R A],
      IsReduced A → Algebra.FiniteType R A →
      ∀ (act : RightCoaction G A) (m : Ideal A),
        IsSpecialFiberRationalPoint R m →
        ∀ f : AdicCompletion m A, IsFormalInvariant act m f →
          ∃ g, MapsToFormal act m g f

/-- Both yes/no questions of MathOverflow 114549 stated as a disjunction so that `¬ main` refutes
both injectivity (under the orbit-closure condition) and surjectivity in general. -/
theorem main : AlwaysInjective ∨ AlwaysSurjective := by
  sorry

end OMA.S_mo_114549
