import Mathlib

/-!
# Does this modified Hasse principle hold for curves?

Source: https://mathoverflow.net/questions/133771/does-this-modified-hasse-principle-hold-for-curves
Credit: @TeranUpchurch

Let `C` be a smooth, proper (equivalently projective), geometrically integral curve over `ℚ`
with a rational class `P` in `Pic¹(C)(ℚ)` (i.e. a `Gal(ℚ̄/ℚ)`-invariant divisor class of
degree `1` on `C_ℚ̄`). For each `ℚ`-rational point `Q ∈ C(ℚ)`, the class `[Q] - P` lies in the
Jacobian `J(ℚ) = Pic⁰(C_ℚ̄)^Gal(ℚ̄/ℚ)`. Via the Kummer connecting homomorphism
`δ_n : H⁰(ℚ, J) → H¹(ℚ, J[n])` from `0 → J[n] → J →[n] J → 0`, every `ℚ`-rational point gives
a class in continuous Galois cohomology `H¹(ℚ, J[n])`.

The question asks: if `C(ℚ)` is empty, must there exist a positive integer `n` such that every
class `ξ ∈ H¹(ℚ, J[n])` has a local obstruction at some prime `p` or at `∞` (i.e., its image
under restriction `H¹(ℚ, J[n]) → H¹(K, J[n])` for `K = ℚ_[p]` or `K = ℝ` does not equal
`δ_n([Q] - P)` for any `Q ∈ C(K)`)?

Conventions and formalization details:
* We model `C` as a `Scheme.{0}` with structure morphism `sC : C ⟶ Spec (.of ℚ)` satisfying
  `IsProper sC`, `SmoothOfRelativeDimension 1 sC`, and `GeometricallyIntegral sC`.
* For a field extension `K / ℚ` (with `CharZero K`) and algebraic closure `K̄ = AlgebraicClosure K`,
  the `K̄`-points `BarPts sC K` are morphisms `Spec (.of K̄) ⟶ C` over `Spec (.of ℚ)` (canonically
  in bijection with closed points of `C_K̄ := C ×_{Spec ℚ} Spec K̄` since `C` is locally of finite
  type over `ℚ` and `K̄` is algebraically closed).
* The absolute Galois group `GalK K := (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)` carries the
  Krull topology and acts on the left on `BarPts sC K` by precomposition with `Spec.map g`:
  on a point corresponding to a `ℚ`-algebra map `φ : R → K̄`, this sends `φ` to `g ∘ φ`.
* Divisors `Div sC K := BarPts sC K →₀ ℤ` are modulo principal divisors `principalSubgroup sC K`,
  defined via `Scheme.ord` on `C_K̄`. The degree homomorphism `divDeg` sums coefficients and
  vanishes on principal divisors (on a proper curve), giving `Jac sC K` and its `n`-torsion.
* Continuous 1-cocycles `ContinuousJacCocycle sC n` (with the Krull topology on `GalK ℚ` and the
  discrete topology on `J(ℚ̄)[n]`) modulo 1-coboundaries define continuous cohomology `H¹(ℚ, J[n])`.
* The Kummer relation holds iff there exists `E ∈ J(K̄)` with `n • E = D` such that `g ↦ g • E - E`
  represents `ξ` (independent of the choice of `E`, since two choices differ by an element of
  `J(K̄)[n]`, changing the cocycle by a 1-coboundary).
* For a local completion `K ∈ {ℚ_[p], ℝ}` and an embedding `ι : ℚ̄ →+* K̄`, restriction of Galois
  automorphisms gives `restrictGalois ι : GalK K → GalK ℚ`, and base change gives `mapDiv sC ι`.
  A global class `ξ ∈ H¹(ℚ, J[n])` arises from a local point `Q ∈ C(K)` when its restriction to
  `H¹(K, J[n])` is the Kummer class of `[Q_K̄] - [mapDiv sC ι D_P]`.
-/

namespace OMA.S_mo_133771

open AlgebraicGeometry CategoryTheory Limits
open scoped Classical

/-- The absolute Galois group of a field `K`, equipped with its Krull topology. -/
abbrev GalK (K : Type) [Field K] : Type :=
  AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

/-- Base change of a `ℚ`-scheme `C` to a characteristic-zero field `K`. -/
noncomputable abbrev baseChange {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K] : Scheme.{0} :=
  pullback sC (Spec.map (CommRingCat.ofHom (Rat.castHom K)))

/-- `K`-rational points of a `ℚ`-scheme `C`. -/
abbrev RatPts {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K] : Type :=
  { q : Spec (.of K) ⟶ C // q ≫ sC = Spec.map (CommRingCat.ofHom (Rat.castHom K)) }

/-- `K̄`-rational points of a `ℚ`-scheme `C`, where `K̄ = AlgebraicClosure K`. -/
abbrev BarPts {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K] : Type :=
  RatPts sC (AlgebraicClosure K)

/-- The underlying point of `baseChange sC K̄` corresponding to a `K̄`-point `q`. -/
noncomputable def ptOf {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K] (q : BarPts sC K) :
    baseChange sC (AlgebraicClosure K) :=
  let lift : Spec (.of (AlgebraicClosure K)) ⟶ baseChange sC (AlgebraicClosure K) :=
    pullback.lift q.1 (𝟙 _) (by simpa using q.2)
  lift.base (IsLocalRing.closedPoint (AlgebraicClosure K))

/-- Canonical left action of `GalK K` on `BarPts sC K`: `g • q = Spec(g) ≫ q`. -/
noncomputable def galPtAction {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K] (g : GalK K) (q : BarPts sC K) :
    BarPts sC K :=
  ⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ q.1, by
    rw [Category.assoc, q.2, ← Spec.map_comp]
    congr 1
    ext x
    change g (Rat.castHom (AlgebraicClosure K) x) = Rat.castHom (AlgebraicClosure K) x
    exact map_ratCast g x⟩

/-- The group of divisors on `C_K̄`, modeled as finitely supported `ℤ`-linear combinations
of `K̄`-points. -/
abbrev Div {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K] : Type :=
  BarPts sC K →₀ ℤ

/-- Left action of `GalK K` on divisors. -/
noncomputable def galDivAction {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K] (g : GalK K) : Div sC K →+ Div sC K :=
  Finsupp.mapDomain.addMonoidHom (galPtAction sC K g)

/-- Degree homomorphism on divisors (since `K̄` is algebraically closed, every closed point has
residue degree `1`). -/
noncomputable def divDeg {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K] : Div sC K →+ ℤ where
  toFun D := D.sum fun _ m => m
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- A divisor `D` on `C_K̄` is principal if it equals `div(f)` for some nonzero rational function
`f ∈ K(C_K̄)ˣ`, where the multiplicity at each `K̄`-point `q` is `Scheme.ord f (ptOf q)`. -/
def IsPrincipal {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K]
    [IsIntegral (baseChange sC (AlgebraicClosure K))]
    [IsLocallyNoetherian (baseChange sC (AlgebraicClosure K))]
    (D : Div sC K) : Prop :=
  ∃ f : (baseChange sC (AlgebraicClosure K)).functionFieldˣ,
    ∀ q : BarPts sC K,
      D q = (baseChange sC (AlgebraicClosure K)).ord (f : _) (ptOf sC K q)

/-- The additive subgroup of principal divisors on `C_K̄`. -/
def principalSubgroup {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K]
    [IsIntegral (baseChange sC (AlgebraicClosure K))]
    [IsLocallyNoetherian (baseChange sC (AlgebraicClosure K))] :
    AddSubgroup (Div sC K) where
  carrier := { D | IsPrincipal sC K D }
  zero_mem' := by
    refine ⟨1, fun q => ?_⟩
    set X := baseChange sC (AlgebraicClosure K)
    have h1 : X.ord (1 : X.functionField) (ptOf sC K q) =
        X.ord (1 : X.functionField) (ptOf sC K q) +
        X.ord (1 : X.functionField) (ptOf sC K q) := by
      simpa using Scheme.ord_mul (X := X) (x := ptOf sC K q) one_ne_zero one_ne_zero
    change (0 : ℤ) = X.ord 1 (ptOf sC K q)
    omega
  add_mem' := by
    rintro D₁ D₂ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
    refine ⟨f₁ * f₂, fun q => ?_⟩
    change D₁ q + D₂ q = _
    rw [hf₁ q, hf₂ q, Units.val_mul, Scheme.ord_mul f₁.ne_zero f₂.ne_zero]
  neg_mem' := by
    rintro D ⟨f, hf⟩
    refine ⟨f⁻¹, fun q => ?_⟩
    set X := baseChange sC (AlgebraicClosure K)
    have h1 : X.ord (1 : X.functionField) (ptOf sC K q) = 0 := by
      have hm : X.ord (1 : X.functionField) (ptOf sC K q) =
          X.ord (1 : X.functionField) (ptOf sC K q) +
          X.ord (1 : X.functionField) (ptOf sC K q) := by
        simpa using Scheme.ord_mul (X := X) (x := ptOf sC K q) one_ne_zero one_ne_zero
      omega
    have hm : X.ord ((f : X.functionField) * (f⁻¹ : X.functionFieldˣ)) (ptOf sC K q) =
        X.ord (f : X.functionField) (ptOf sC K q) +
        X.ord (f⁻¹ : X.functionFieldˣ) (ptOf sC K q) :=
      Scheme.ord_mul f.ne_zero f⁻¹.ne_zero
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, h1] at hm
    change -D q = X.ord (f⁻¹ : X.functionFieldˣ) (ptOf sC K q)
    rw [hf q]
    omega

/-- The Picard group `Pic(C_K̄) = Div(C_K̄) / Prin(C_K̄)`. -/
abbrev Pic {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K]
    [IsIntegral (baseChange sC (AlgebraicClosure K))]
    [IsLocallyNoetherian (baseChange sC (AlgebraicClosure K))] : Type :=
  Div sC K ⧸ principalSubgroup sC K

/-- The Jacobian `J(K̄) = Pic⁰(C_K̄)`, represented as the subgroup of `Pic(C_K̄)` consisting of
classes admitting a degree-`0` divisor representative. (On a proper curve every principal divisor
has degree `0`, so this coincides with the kernel of the descended degree map.) -/
def Jac {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K]
    [IsIntegral (baseChange sC (AlgebraicClosure K))]
    [IsLocallyNoetherian (baseChange sC (AlgebraicClosure K))] :
    AddSubgroup (Pic sC K) where
  carrier := { P | ∃ D : Div sC K, divDeg sC K D = 0 ∧ QuotientAddGroup.mk D = P }
  zero_mem' := ⟨0, map_zero _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨D₁, h1, rfl⟩ ⟨D₂, h2, rfl⟩
    exact ⟨D₁ + D₂, by rw [map_add, h1, h2, add_zero], rfl⟩
  neg_mem' := by
    rintro _ ⟨D, h, rfl⟩
    exact ⟨-D, by rw [map_neg, h, neg_zero], rfl⟩

/-- The `n`-torsion subgroup `J(K̄)[n]` of the Jacobian. -/
def JacTorsion {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K]
    [IsIntegral (baseChange sC (AlgebraicClosure K))]
    [IsLocallyNoetherian (baseChange sC (AlgebraicClosure K))]
    (n : ℕ) : AddSubgroup (Jac sC K) where
  carrier := { E | n • E = 0 }
  zero_mem' := nsmul_zero n
  add_mem' := by
    intro a b ha hb
    change n • (a + b) = 0
    rw [nsmul_add, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    have h : n • (a + -a) = 0 := by rw [add_neg_cancel, nsmul_zero]
    rw [nsmul_add, ha, zero_add] at h
    exact h

/-- A divisor `D` defines a `GalK K`-invariant class in `Pic(C_K̄)` iff `g • D - D` is principal
for every `g ∈ GalK K`. -/
def GalFixesPic {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K]
    [IsIntegral (baseChange sC (AlgebraicClosure K))]
    [IsLocallyNoetherian (baseChange sC (AlgebraicClosure K))]
    (D : Div sC K) : Prop :=
  ∀ g : GalK K, galDivAction sC K g D - D ∈ principalSubgroup sC K

/-- A continuous 1-cocycle `c : Gal(ℚ̄/ℚ) → J(ℚ̄)[n]` (with the Krull topology on `Gal(ℚ̄/ℚ)`
and the discrete topology on `J(ℚ̄)[n]`). -/
structure ContinuousJacCocycle {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    [IsIntegral (baseChange sC (AlgebraicClosure ℚ))]
    [IsLocallyNoetherian (baseChange sC (AlgebraicClosure ℚ))]
    (n : ℕ) where
  /-- Underlying function sending each Galois element to a divisor class representative in
  `J(ℚ̄)[n]`. -/
  toFun : GalK ℚ → Div sC ℚ
  /-- Each value has degree `0`. -/
  deg_zero : ∀ g, divDeg sC ℚ (toFun g) = 0
  /-- Each value is `n`-torsion in `Pic(C_ℚ̄)`. -/
  torsion : ∀ g, n • toFun g ∈ principalSubgroup sC ℚ
  /-- Continuity (local constancy) in the Krull topology: `toFun` is locally constant modulo
  principal divisors. -/
  locally_constant : ∀ g, ∃ U ∈ nhds g, ∀ h ∈ U,
    toFun h - toFun g ∈ principalSubgroup sC ℚ
  /-- 1-cocycle identity modulo principal divisors: `c(gh) = g • c(h) + c(g)`. -/
  cocycle : ∀ g h,
    toFun (g * h) - (galDivAction sC ℚ g (toFun h) + toFun g) ∈ principalSubgroup sC ℚ

/-- Two 1-cocycles are cohomologous if they differ by a 1-coboundary `g ↦ g • a - a` for some
`a ∈ J(ℚ̄)[n]`. -/
def IsCohomologous {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    [IsIntegral (baseChange sC (AlgebraicClosure ℚ))]
    [IsLocallyNoetherian (baseChange sC (AlgebraicClosure ℚ))]
    {n : ℕ} (c₁ c₂ : ContinuousJacCocycle sC n) : Prop :=
  ∃ a : Div sC ℚ,
    divDeg sC ℚ a = 0 ∧
    n • a ∈ principalSubgroup sC ℚ ∧
    ∀ g : GalK ℚ,
      (c₁.toFun g - c₂.toFun g) - (galDivAction sC ℚ g a - a) ∈ principalSubgroup sC ℚ

/-- Embedding of a `ℚ̄`-point into `K̄`-points along a field embedding `ι : ℚ̄ →+* K̄`. -/
noncomputable def mapBarPt {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    {K : Type} [Field K] [CharZero K] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (q : BarPts sC ℚ) : BarPts sC K :=
  ⟨Spec.map (CommRingCat.ofHom ι) ≫ q.1, by
    rw [Category.assoc, q.2, ← Spec.map_comp]
    congr 1
    ext x
    exact map_ratCast ι x⟩

/-- Base change of divisors along `ι : ℚ̄ →+* K̄`. -/
noncomputable def mapDiv {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    {K : Type} [Field K] [CharZero K] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure K) :
    Div sC ℚ →+ Div sC K :=
  Finsupp.mapDomain.addMonoidHom (mapBarPt sC ι)

/-- Base change of a `K`-rational point `Q ∈ C(K)` to a `K̄`-point `Q_K̄ ∈ C(K̄)`. -/
noncomputable def ratToBar {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K] (Q : RatPts sC K) : BarPts sC K :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ Q.1, by
    rw [Category.assoc, Q.2, ← Spec.map_comp]
    congr 1⟩

/-- Restriction of a Galois automorphism `g ∈ GalK K` to `GalK ℚ` along `ι : ℚ̄ →+* K̄`.
Well-defined because `ℚ̄` is normal over `ℚ`, so every element of `GalK K` preserves the image
of `ι`. -/
noncomputable def restrictGalois {K : Type} [Field K] [CharZero K]
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (g : GalK K) : GalK ℚ :=
  have hmem : ∀ (σ : GalK K) (x : AlgebraicClosure ℚ), σ (ι x) ∈ Set.range ι := fun σ x => by
    have hx : IsIntegral ℚ x := (AlgebraicClosure.isAlgebraic ℚ |>.isAlgebraic x).isIntegral
    have hsplit : ((minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits :=
      IsAlgClosed.splits _
    have h0 : Polynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) x (minpoly ℚ x) = 0 :=
      minpoly.aeval ℚ x
    have h1 : Polynomial.eval₂ ι (ι x)
        ((minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ))) = 0 := by
      rw [Polynomial.eval₂_map]
      have hev := congrArg ι h0
      rw [map_zero, Polynomial.hom_eval₂] at hev
      simpa [Polynomial.eval₂_map] using hev
    have h2 := congrArg σ.toRingHom h1
    rw [map_zero, Polynomial.hom_eval₂] at h2
    have hcoeff : σ.toRingHom.comp (ι.comp (algebraMap ℚ (AlgebraicClosure ℚ))) =
        ι.comp (algebraMap ℚ (AlgebraicClosure ℚ)) := by
      ext q
      change σ (ι (algebraMap ℚ (AlgebraicClosure ℚ) q)) =
        ι (algebraMap ℚ (AlgebraicClosure ℚ) q)
      simp [map_ratCast]
    have hroot : Polynomial.eval₂ ι (σ (ι x))
        ((minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ))) = 0 := by
      have hcomp : (σ.toRingHom.comp ι).comp (algebraMap ℚ (AlgebraicClosure ℚ)) =
          ι.comp (algebraMap ℚ (AlgebraicClosure ℚ)) := by
        rw [RingHom.comp_assoc, hcoeff]
      rw [Polynomial.eval₂_map] at h2 ⊢
      rw [← hcomp]
      exact h2
    rw [hsplit.eq_prod_roots] at hroot
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_multiset_prod] at hroot
    have hlc : ((minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ))).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero (minpoly.ne_zero hx))
    rcases mul_eq_zero.mp hroot with h | h
    · exact ((map_ne_zero_iff ι ι.injective).mpr hlc h).elim
    · rw [Multiset.prod_eq_zero_iff] at h
      obtain ⟨_, hr, hr0⟩ := Multiset.mem_map.mp h
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hr
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at hr0
      exact ⟨r, (sub_eq_zero.mp hr0).symm⟩
  let toFun : AlgebraicClosure ℚ → AlgebraicClosure ℚ :=
    fun x => (hmem g x).choose
  let invFun : AlgebraicClosure ℚ → AlgebraicClosure ℚ :=
    fun x => (hmem g⁻¹ x).choose
  have hspec : ∀ x, ι (toFun x) = g (ι x) :=
    fun x => (hmem g x).choose_spec
  have hinv : ∀ x, ι (invFun x) = g⁻¹ (ι x) :=
    fun x => (hmem g⁻¹ x).choose_spec
  { toFun := toFun
    invFun := invFun
    left_inv := fun x => ι.injective (by rw [hinv, hspec]; simp)
    right_inv := fun x => ι.injective (by rw [hspec, hinv]; simp)
    map_mul' := fun x y => ι.injective (by
      rw [hspec, map_mul, map_mul, ← hspec, ← hspec, ← map_mul])
    map_add' := fun x y => ι.injective (by
      rw [hspec, map_add, map_add, ← hspec, ← hspec, ← map_add])
    commutes' := fun q => ι.injective (by
      rw [hspec]
      change g (ι (algebraMap ℚ (AlgebraicClosure ℚ) q)) =
        ι (algebraMap ℚ (AlgebraicClosure ℚ) q)
      simp [map_ratCast]) }

/-- The restriction of a global continuous cocycle `c ∈ H¹(ℚ, J[n])` along `ι : ℚ̄ →+* K̄` arises
from a `K`-rational point `Q ∈ C(K)` when there exists `E ∈ J(K̄)` with `n • E = [Q_K̄] - [ι_* D_P]`
such that `g ↦ g • E - E` agrees with the restricted cocycle modulo principal divisors. -/
def ArisesFromLocalPoint {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
    [IsIntegral (baseChange sC (AlgebraicClosure ℚ))]
    [IsLocallyNoetherian (baseChange sC (AlgebraicClosure ℚ))]
    (K : Type) [Field K] [CharZero K]
    [IsIntegral (baseChange sC (AlgebraicClosure K))]
    [IsLocallyNoetherian (baseChange sC (AlgebraicClosure K))]
    (D_P : Div sC ℚ) (n : ℕ)
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (c : ContinuousJacCocycle sC n) : Prop :=
  ∃ (Q : RatPts sC K) (E : Div sC K),
    divDeg sC K E = 0 ∧
    (n • E - (Finsupp.single (ratToBar sC K Q) 1 - mapDiv sC ι D_P)) ∈
      principalSubgroup sC K ∧
    ∀ g : GalK K,
      mapDiv sC ι (c.toFun (restrictGalois ι g)) - (galDivAction sC K g E - E) ∈
        principalSubgroup sC K

/-- Will Sawin's modified Hasse principle for curves over `ℚ`:
if `C` is a smooth proper geometrically integral curve over `ℚ` admitting a rational class in
`Pic¹(C)` and having no `ℚ`-rational points, then there exists a positive integer `n` such that
every class in continuous Galois cohomology `H¹(ℚ, J[n])` fails to arise from a local point at
some prime `p` or at `∞` (`ℝ`). -/
theorem main :
    ∀ (C : Scheme.{0}) (sC : C ⟶ Spec (.of ℚ))
      [IsProper sC] [SmoothOfRelativeDimension 1 sC] [GeometricallyIntegral sC],
      (D_P : Div sC ℚ) →
      divDeg sC ℚ D_P = 1 →
      GalFixesPic sC ℚ D_P →
      IsEmpty (RatPts sC ℚ) →
      ∃ n : ℕ, 0 < n ∧
        ∀ c : ContinuousJacCocycle sC n,
          (∃ (p : ℕ) (_ : Fact p.Prime),
            ∀ ι : AlgebraicClosure ℚ →+* AlgebraicClosure (Padic p),
              ¬ ArisesFromLocalPoint sC (Padic p) D_P n ι c) ∨
          (∀ ι : AlgebraicClosure ℚ →+* AlgebraicClosure ℝ,
            ¬ ArisesFromLocalPoint sC ℝ D_P n ι c) := by
  sorry

end OMA.S_mo_133771
