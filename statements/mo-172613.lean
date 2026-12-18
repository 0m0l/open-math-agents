import Mathlib

/-!
# A doubt from the paper The diagonal subring and the Cohen-Macaulay property of a multigraded ring

Source: https://mathoverflow.net/questions/172613
Credit: @bufoproover

Let `T` be a standard finitely generated `ℕ × ℕ`-graded algebra over a
Noetherian local ring `(A, 𝔪)`, with `T₍₀,₀₎ = A`. View its grading as
indexed by `ℤ × ℤ`, with zero components whenever either index is negative.
Write `T_{.,q} = ⨁ p ≥ 0, T₍p,q₎` and `T_{p,.} = ⨁ q ≥ 0, T₍p,q₎`.

Let `𝔐_{.,0}` be the ideal `𝔪 ⊕ ⨁ p > 0, T₍p,₀₎` in `T_{.,0}` and let
`𝔐_{0,.}` be the ideal `𝔪 ⊕ ⨁ q > 0, T₍₀,q₎` in `T_{0,.}`. Their extensions
to `T` are `𝔐₁⁺` and `𝔐₂⁺`, respectively. In the source, `𝔐⁺` is their
intersection and `𝔐` is their sum.

The question about the proof of Theorem 2.5 asks for the two identifications
`[Hⁱ_{𝔐₁⁺}(T)]₍p,q₎ ≅ [Hⁱ_{𝔐_{.,0}}(T_{.,q})]ₚ` and
`[Hⁱ_{𝔐₂⁺}(T)]₍p,q₎ ≅ [Hⁱ_{𝔐_{0,.}}(T_{p,.})]ᵩ` for every `p,q : ℤ` and
`i : ℕ`, and for the vanishing of the first left-hand side when `q < 0`
and of the second when `p < 0`. The unexplained coefficient `M` in the
post is read as `T`.

Local cohomology is represented by the augmented Čech cochain complex on
any finite ordered family of homogeneous generators of the corresponding
axis ideal, using the same family for its extension to `T`. Degree zero
contains the term for the empty subset and has no incoming boundaries.
A homogeneous fraction has degree equal to the degree of its numerator
minus that of its denominator. A localized slice is represented inside
the localization of `T` by fractions in the fixed transverse degree.
The required isomorphisms are the `A`-linear ones induced by including
the slice cochains, so they must send a cocycle class to the class of
the same cocycle. Vanishing means that the indicated component is zero.
-/

namespace OMA.S_mo_172613

open scoped BigOperators

def cechDenoms {T : Type*} [CommRing T] {n : ℕ}
    (x : Fin n → T) (s : Finset (Fin n)) : Submonoid T :=
  Submonoid.closure (x '' (s : Set (Fin n)))

noncomputable def cechRestriction {T : Type*} [CommRing T] {n : ℕ}
    (x : Fin n → T) (s t : Finset (Fin n)) (h : s ⊆ t) :
    Localization (cechDenoms x s) →ₐ[T] Localization (cechDenoms x t) where
  toRingHom := IsLocalization.map (Localization (cechDenoms x t)) (RingHom.id T)
    (show cechDenoms x s ≤ Submonoid.comap (RingHom.id T) (cechDenoms x t) from by
      change cechDenoms x s ≤ cechDenoms x t
      unfold cechDenoms
      apply Submonoid.closure_mono
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j, h hj, rfl⟩)
  commutes' := by
    intro r
    first
    | simpa
    | simpa only [IsLocalization.map_eq, RingHom.id_apply]
    | exact?

abbrev CechSpace {T : Type*} [CommRing T] {n : ℕ} (x : Fin n → T) :=
  (s : Finset (Fin n)) → Localization (cechDenoms x s)

noncomputable def cechDifferential {T : Type*} [CommRing T] {n : ℕ}
    (x : Fin n → T) : CechSpace x →ₗ[T] CechSpace x :=
  LinearMap.pi fun s =>
    ∑ j ∈ s, (-1 : T) ^ (s.filter fun k => k < j).card •
      ((cechRestriction x (s.erase j) s (Finset.erase_subset j s)).toLinearMap.comp
        (LinearMap.proj (s.erase j)))

def transverse (vertical : Bool) (k : ℤ × ℤ) : ℤ :=
  if vertical then k.1 else k.2

noncomputable def axisSupport {A T : Type*} [CommRing A] [IsLocalRing A]
    [CommRing T] [Algebra A T] (G : ℤ × ℤ → Submodule A T) (vertical : Bool) :
    Ideal T :=
  Ideal.span
    ((algebraMap A T '' (IsLocalRing.maximalIdeal A : Set A)) ∪
      {z | ∃ r : ℤ, 0 < r ∧ z ∈ G (if vertical then (0, r) else (r, 0))})

def axisGenerators {A T : Type*} [CommRing A] [IsLocalRing A]
    [CommRing T] [Algebra A T] (G : ℤ × ℤ → Submodule A T) (vertical : Bool)
    {n : ℕ} (x : Fin n → T) : Prop :=
  (∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k) ∧
    Ideal.span (Set.range x) = axisSupport G vertical

noncomputable def axisComparison {A T : Type*} [CommRing A] [CommRing T]
    [Algebra A T] (G : ℤ × ℤ → Submodule A T) (vertical : Bool)
    {n : ℕ} (x : Fin n → T) (i : ℕ) (k : ℤ × ℤ) : Prop := by
  classical
  letI : Module A (CechSpace x) := Module.compHom (CechSpace x) (algebraMap A T)
  let d : CechSpace x →ₗ[A] CechSpace x :=
    { toFun := cechDifferential x
      map_add' := fun a b => (cechDifferential x).map_add a b
      map_smul' := fun a b => (cechDifferential x).map_smul (algebraMap A T a) b }
  let full (j : ℕ) : Submodule A (CechSpace x) :=
    Submodule.span A {c | ∃ (s : Finset (Fin n)) (v : Localization (cechDenoms x s)),
      s.card = j ∧ c = Pi.single s v}
  let piece (j : ℕ) (P : ℤ × ℤ → Prop) : Submodule A (CechSpace x) :=
    Submodule.span A {c | ∃ (s : Finset (Fin n)) (u : T) (v : cechDenoms x s)
        (a b : ℤ × ℤ),
      s.card = j ∧ u ∈ G (a + b) ∧ (v : T) ∈ G b ∧ P a ∧
        c = Pi.single s (Localization.mk u v)}
  let slice (j : ℕ) := piece j (fun a => transverse vertical a = transverse vertical k)
  let along (j : ℕ) := piece j (fun a => transverse (!vertical) a = transverse (!vertical) k)
  let Z := piece i (fun a => a = k) ⊓ d.ker
  let Zslice := (slice i ⊓ along i) ⊓ d.ker
  let B := if i = 0 then ⊥ else (full (i - 1)).map d
  let Bslice := if i = 0 then ⊥ else (slice (i - 1)).map d
  let L := B.comap Z.subtype
  let R := Bslice.comap Zslice.subtype
  exact
    (∃ e : (↥Zslice ⧸ R) ≃ₗ[A] (↥Z ⧸ L),
      ∀ z : Zslice, ∃ w : Z,
        (w : CechSpace x) = (z : CechSpace x) ∧ e (R.mkQ z) = L.mkQ w) ∧
    (transverse vertical k < 0 → Subsingleton (↥Z ⧸ L))

theorem main :
    ∀ (A T : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      [CommRing T] [Algebra A T] [Algebra.FiniteType A T]
      (G : ℤ × ℤ → Submodule A T) [GradedAlgebra G],
      Function.Injective (algebraMap A T) →
      (G (0, 0) : Set T) = Set.range (algebraMap A T) →
      (∀ p q : ℤ, p < 0 ∨ q < 0 → G (p, q) = ⊥) →
      Algebra.adjoin A ((G (1, 0) : Set T) ∪ (G (0, 1) : Set T)) = ⊤ →
      ∀ (n₁ n₂ : ℕ) (x₁ : Fin n₁ → T) (x₂ : Fin n₂ → T),
        axisGenerators G false x₁ →
        axisGenerators G true x₂ →
        ∀ (p q : ℤ) (i : ℕ),
          axisComparison G false x₁ i (p, q) ∧ axisComparison G true x₂ i (p, q) := by
  sorry

end OMA.S_mo_172613
