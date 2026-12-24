import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Strict transform becomes unmovable after enough blow ups

Let `k` be an algebraically closed field of characteristic `0`, `M` a smooth projective variety
over `k`, and `V ⊆ M` an irreducible hypersurface. Call `V` unmovable if there is no other
effective divisor on `M` numerically equivalent to `V`. Given an infinite sequence of blow-ups
`... → M_i → ... → M_0 = M` along smooth subvarieties `Z_i ⊆ M_i` (of codimension at least `2`),
let `V_i ⊆ M_i` be the proper transform of `V` and assume that for infinitely many `i` one has
`Z_i ⊆ V_i` of codimension `1` in `V_i` (and hence of codimension `2` in `M_i`). Question 1:
is it true that `V_i` becomes unmovable for all sufficiently large `i`?

Source: https://mathoverflow.net/questions/306537
-/

namespace OMA.S_mo_306537

open MvPolynomial Set

universe u

/-- Nonzero coordinate vectors in `k^n`. -/
abbrev NonzeroVec (k : Type*) [Field k] (n : ℕ) : Type _ :=
  {v : Fin n → k // v ≠ 0}

/-- Projective equivalence relation on nonzero vectors in `k^n`. -/
def projSetoid (k : Type*) [Field k] (n : ℕ) : Setoid (NonzeroVec k n) where
  r v w := ∃ c : k, c ≠ 0 ∧ w.1 = c • v.1
  iseqv :=
    ⟨fun v => ⟨1, one_ne_zero, (one_smul k v.1).symm⟩,
     fun ⟨c, hc, h⟩ =>
       ⟨c⁻¹, inv_ne_zero hc,
         ((congrArg (c⁻¹ • ·) h).trans (inv_smul_smul₀ hc _)).symm⟩,
     fun ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ =>
       ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁,
         h₂.trans ((congrArg (c₂ • ·) h₁).trans (mul_smul c₂ c₁ _).symm)⟩⟩

/-- Projective space `ℙ^{n-1}(k)` over a field `k`, as nonzero vectors in `k^n` modulo `kˣ`. -/
def ProjSpace (k : Type*) [Field k] (n : ℕ) : Type _ :=
  Quotient (projSetoid k n)

/-- Vanishing of a homogeneous polynomial `P ∈ k[X_0, ..., X_{n-1}]` at a projective point `x`. -/
def ProjVanishes {k : Type*} [Field k] {n : ℕ}
    (P : MvPolynomial (Fin n) k) (x : ProjSpace k n) : Prop :=
  ∀ v : NonzeroVec k n, Quotient.mk (projSetoid k n) v = x → MvPolynomial.eval v.1 P = 0

/-- Projective zero locus `V_+(S) ⊆ ℙ^{n-1}(k)` of a set of homogeneous polynomials. -/
def projZeroLocus {k : Type*} [Field k] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) k)) : Set (ProjSpace k n) :=
  {x | ∀ P ∈ S, ProjVanishes P x}

/-- Zariski-closed subsets of `ℙ^{n-1}(k)`. -/
def IsProjClosed {k : Type*} [Field k] {n : ℕ} (X : Set (ProjSpace k n)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) k),
    (∀ P ∈ S, ∃ e : ℕ, P.IsHomogeneous e) ∧ X = projZeroLocus S

/-- Projective Zariski closure of a subset `A ⊆ ℙ^{n-1}(k)`. -/
def projClosure {k : Type*} [Field k] {n : ℕ} (A : Set (ProjSpace k n)) : Set (ProjSpace k n) :=
  ⋂₀ {F : Set (ProjSpace k n) | IsProjClosed F ∧ A ⊆ F}

/-- Irreducible subsets of `ℙ^{n-1}(k)` for the Zariski topology. -/
def IsProjIrreducible {k : Type*} [Field k] {n : ℕ} (X : Set (ProjSpace k n)) : Prop :=
  X.Nonempty ∧ ∀ F₁ F₂ : Set (ProjSpace k n),
    IsProjClosed F₁ → IsProjClosed F₂ → X ⊆ F₁ ∪ F₂ → X ⊆ F₁ ∨ X ⊆ F₂

/-- Irreducible quasi-projective (locally closed) subsets of `ℙ^{n-1}(k)`. -/
def IsQuasiProjVariety {k : Type*} [Field k] {n : ℕ} (T : Set (ProjSpace k n)) : Prop :=
  (∃ F₁ F₂ : Set (ProjSpace k n), IsProjClosed F₁ ∧ IsProjClosed F₂ ∧ T = F₁ \ F₂) ∧
  IsProjIrreducible T

/-- Relatively Zariski-open subsets `U ⊆ X`. -/
def IsRelOpen {k : Type*} [Field k] {n : ℕ} (X U : Set (ProjSpace k n)) : Prop :=
  U ⊆ X ∧ ∃ F : Set (ProjSpace k n), IsProjClosed F ∧ U = X \ F

/-- Evaluation of a degree-`0` homogeneous ratio `P / Q` at `x ∈ ℙ^{n-1}(k)`. -/
def EvalHomogRatio {k : Type*} [Field k] {n : ℕ}
    (P Q : MvPolynomial (Fin n) k) (x : ProjSpace k n) (val : k) : Prop :=
  ∀ v : NonzeroVec k n, Quotient.mk (projSetoid k n) v = x →
    MvPolynomial.eval v.1 Q ≠ 0 ∧ MvPolynomial.eval v.1 P / MvPolynomial.eval v.1 Q = val

/-- A function `f : ℙ^{n-1}(k) → k` is regular on a relatively open `U ⊆ X` if locally near every
`x ∈ U` it is given by a ratio `P / Q` of homogeneous polynomials of the same degree with `Q`
nonvanishing (Hartshorne Definition I.3.1). -/
def IsRegularOn {k : Type*} [Field k] {n : ℕ}
    (X U : Set (ProjSpace k n)) (f : ProjSpace k n → k) : Prop :=
  ∀ x ∈ U, ∃ (W : Set (ProjSpace k n)) (e : ℕ) (P Q : MvPolynomial (Fin n) k),
    IsRelOpen X W ∧ x ∈ W ∧ W ⊆ U ∧ P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧
    ∀ z ∈ W, EvalHomogRatio P Q z (f z)

/-- A morphism (regular map) `φ : X → Y` between subsets of projective spaces: maps `X` into `Y`,
is Zariski-continuous, and pulls back regular functions to regular functions. -/
def IsRegularMap {k : Type*} [Field k] {m n : ℕ}
    (X : Set (ProjSpace k m)) (Y : Set (ProjSpace k n))
    (φ : ProjSpace k m → ProjSpace k n) : Prop :=
  MapsTo φ X Y ∧
  (∀ V : Set (ProjSpace k n), IsRelOpen Y V → IsRelOpen X (X ∩ φ ⁻¹' V)) ∧
  (∀ (V : Set (ProjSpace k n)) (g : ProjSpace k n → k),
    IsRelOpen Y V → IsRegularOn Y V g → IsRegularOn X (X ∩ φ ⁻¹' V) (g ∘ φ))

/-- Zariski-open subsets of affine space `k^r`. -/
def IsAffineOpen {k : Type*} [Field k] {r : ℕ} (W : Set (Fin r → k)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin r) k), W = {u | ∃ P ∈ S, MvPolynomial.eval u P ≠ 0}

/-- Embedding of the `i₀`-th standard affine chart `k^{n-1} ↪ ℙ^{n-1}(k)` sending `u` to the point
with homogeneous coordinate `1` at `i₀` and `u` on the remaining `n - 1` coordinates. -/
def chartVec {k : Type*} [Field k] {n : ℕ} (i₀ : Fin (n + 1)) (u : Fin n → k) :
    NonzeroVec k (n + 1) :=
  ⟨i₀.insertNth 1 u, fun h =>
    one_ne_zero ((@Fin.insertNth_apply_same (n) (fun _ => k) i₀ 1 u).symm.trans (congrFun h i₀))⟩

/-- Point in `ℙ^n(k)` corresponding to `u ∈ k^n` in the `i₀`-th standard affine chart. -/
def chartPt {k : Type*} [Field k] {n : ℕ} (i₀ : Fin (n + 1)) (u : Fin n → k) :
    ProjSpace k (n + 1) :=
  Quotient.mk (projSetoid k (n + 1)) (chartVec i₀ u)

/-- A subset `X ⊆ ℙ^n(k)` is a smooth irreducible projective variety of dimension `d` if `X` is
Zariski-closed, irreducible, and satisfies the Jacobian criterion of codimension `n - d` in a
standard affine chart around every point `x ∈ X` (Hartshorne Theorem I.5.1). -/
def IsSmoothProjVariety {k : Type*} [Field k] {n : ℕ}
    (X : Set (ProjSpace k (n + 1))) (d : ℕ) : Prop :=
  IsProjClosed X ∧ IsProjIrreducible X ∧ d ≤ n ∧
  ∀ x ∈ X, ∃ (i₀ : Fin (n + 1)) (u₀ : Fin n → k) (W : Set (Fin n → k))
      (m : ℕ) (g : Fin m → MvPolynomial (Fin n) k),
    chartPt i₀ u₀ = x ∧ IsAffineOpen W ∧ u₀ ∈ W ∧ m + d = n ∧
    {u ∈ W | chartPt i₀ u ∈ X} = {u ∈ W | ∀ a : Fin m, MvPolynomial.eval u (g a) = 0} ∧
    LinearIndependent k
      (fun (a : Fin m) (b : Fin n) => MvPolynomial.eval u₀ (MvPolynomial.pderiv b (g a)))

/-- Sections of the ideal sheaf `ℐ_Z(U) ⊆ 𝒪_X(U)` of a reduced closed subvariety `Z ⊆ X`. -/
def MemIdealSheaf {k : Type*} [Field k] {n : ℕ}
    (X Z U : Set (ProjSpace k n)) (f : ProjSpace k n → k) : Prop :=
  IsRegularOn X U f ∧ ∀ x ∈ U ∩ Z, f x = 0

/-- The inverse image ideal sheaf `g⁻¹ ℐ_Z · 𝒪_T` is an invertible ideal sheaf on an irreducible
quasi-projective variety `T`: locally near every `y ∈ T` it is generated by a single regular
nonzerodivisor `t`. -/
def PullbackIdealInvertible {k : Type*} [Field k] {m n : ℕ}
    (T : Set (ProjSpace k m)) (X Z : Set (ProjSpace k n))
    (g : ProjSpace k m → ProjSpace k n) : Prop :=
  ∀ y ∈ T, ∃ (W : Set (ProjSpace k m)) (U : Set (ProjSpace k n)) (t : ProjSpace k m → k),
    IsRelOpen T W ∧ y ∈ W ∧ IsRelOpen X U ∧ MapsTo g W U ∧
    IsRegularOn T W t ∧ (∃ z ∈ W, t z ≠ 0) ∧
    (∀ (U' : Set (ProjSpace k n)) (f : ProjSpace k n → k),
      IsRelOpen X U' → U' ⊆ U → MemIdealSheaf X Z U' f →
      ∃ u : ProjSpace k m → k,
        IsRegularOn T (W ∩ g ⁻¹' U') u ∧ ∀ z ∈ W ∩ g ⁻¹' U', f (g z) = t z * u z) ∧
    (∀ w ∈ W, ∃ (U' : Set (ProjSpace k n)) (f : ProjSpace k n → k)
        (u : ProjSpace k m → k),
      IsRelOpen X U' ∧ U' ⊆ U ∧ g w ∈ U' ∧ MemIdealSheaf X Z U' f ∧
      IsRegularOn T (W ∩ g ⁻¹' U') u ∧
      (∀ z ∈ W ∩ g ⁻¹' U', f (g z) = t z * u z) ∧ u w ≠ 0)

/-- `π : X' → X` is the blow-up of `X` along the closed subvariety `Z ⊆ X`, characterized by the
universal property of blowing up (Hartshorne Proposition II.7.14 / Stacks Project Tag 0806). -/
def IsBlowup {k : Type*} [Field k] {n n' : ℕ}
    (X Z : Set (ProjSpace k (n + 1))) (X' : Set (ProjSpace k (n' + 1)))
    (π : ProjSpace k (n' + 1) → ProjSpace k (n + 1)) : Prop :=
  IsRegularMap X' X π ∧
  PullbackIdealInvertible X' X Z π ∧
  ∀ (m : ℕ) (T : Set (ProjSpace k (m + 1))) (g : ProjSpace k (m + 1) → ProjSpace k (n + 1)),
    IsQuasiProjVariety T → IsRegularMap T X g → PullbackIdealInvertible T X Z g →
    ∃ g' : ProjSpace k (m + 1) → ProjSpace k (n' + 1),
      IsRegularMap T X' g' ∧ (∀ z ∈ T, π (g' z) = g z) ∧
      ∀ g'' : ProjSpace k (m + 1) → ProjSpace k (n' + 1),
        IsRegularMap T X' g'' → (∀ z ∈ T, π (g'' z) = g z) → ∀ z ∈ T, g'' z = g' z

/-- An irreducible hypersurface (prime Weil divisor) `P ⊆ X`: a maximal proper irreducible
Zariski-closed subset of `X` (codimension `1` in `X`). -/
def IsPrimeDivisor {k : Type*} [Field k] {n : ℕ} (X P : Set (ProjSpace k n)) : Prop :=
  IsProjClosed P ∧ IsProjIrreducible P ∧ P ⊂ X ∧
  ∀ W : Set (ProjSpace k n), IsProjClosed W → IsProjIrreducible W →
    P ⊆ W → W ⊆ X → W = P ∨ W = X

/-- The proper (strict) transform `V' = cl_{X'}(π⁻¹(V \ Z))` of a subvariety `V ⊆ X` under a
blow-up `π : X' → X` along `Z ⊆ X`. -/
def IsProperTransform {k : Type*} [Field k] {n n' : ℕ}
    (Z : Set (ProjSpace k n)) (X' : Set (ProjSpace k n'))
    (π : ProjSpace k n' → ProjSpace k n)
    (V : Set (ProjSpace k n)) (V' : Set (ProjSpace k n')) : Prop :=
  V' = X' ∩ projClosure (X' ∩ π ⁻¹' (V \ Z))

/-- Effective Weil divisors on `X`: formal nonnegative integer combinations of prime divisors. -/
abbrev EffectiveDivisor {k : Type*} [Field k] {n : ℕ} (X : Set (ProjSpace k n)) : Type _ :=
  {P : Set (ProjSpace k n) // IsPrimeDivisor X P} →₀ ℕ

/-- The effective Weil divisor `[V]` of a single irreducible hypersurface `V ⊆ X`. -/
noncomputable def primeDivisor {k : Type*} [Field k] {n : ℕ}
    {X V : Set (ProjSpace k n)} (hV : IsPrimeDivisor X V) : EffectiveDivisor X :=
  Finsupp.single ⟨V, hV⟩ 1

/-- Membership of the germ of a regular function `f ∈ 𝒪_X(U)` in the `r`-th power `𝔪_{X, P}^r` of
the maximal ideal of the local ring `𝒪_{X, P}` along a prime divisor `P ⊆ X`. -/
def MemMaxIdealPow {k : Type*} [Field k] {n : ℕ}
    (X P : Set (ProjSpace k n)) :
    ℕ → Set (ProjSpace k n) → (ProjSpace k n → k) → Prop
  | 0, U, f => IsRelOpen X U ∧ (P ∩ U).Nonempty ∧ IsRegularOn X U f
  | r + 1, U, f =>
      IsRelOpen X U ∧ (P ∩ U).Nonempty ∧ IsRegularOn X U f ∧
      ∃ (W : Set (ProjSpace k n)) (s : ℕ) (a b : Fin s → ProjSpace k n → k),
        IsRelOpen X W ∧ W ⊆ U ∧ (P ∩ W).Nonempty ∧
        (∀ j : Fin s, IsRegularOn X W (a j) ∧ (∀ z ∈ P ∩ W, a j z = 0) ∧
          MemMaxIdealPow X P r W (b j)) ∧
        ∀ z ∈ W, f z = ∑ j : Fin s, a j z * b j z

/-- `f ∈ 𝒪_X(U)` vanishes to exact order `r` along the prime divisor `P ⊆ X`. -/
def HasVanishingOrder {k : Type*} [Field k] {n : ℕ}
    (X P U : Set (ProjSpace k n)) (f : ProjSpace k n → k) (r : ℕ) : Prop :=
  MemMaxIdealPow X P r U f ∧ ¬ MemMaxIdealPow X P (r + 1) U f

/-- Effective Cartier divisor representation of an effective Weil divisor `D` on a smooth
projective variety `X`, recording local defining equations `(U x, f x)` and invertible transition
functions `trans x y = f x / f y` defining the line bundle `𝒪_X(D)`. -/
structure CartierRep {k : Type*} [Field k] {n : ℕ}
    (X : Set (ProjSpace k n)) (D : EffectiveDivisor X) where
  U : ProjSpace k n → Set (ProjSpace k n)
  f : ProjSpace k n → ProjSpace k n → k
  trans : ProjSpace k n → ProjSpace k n → ProjSpace k n → k
  open_U : ∀ x ∈ X, IsRelOpen X (U x) ∧ x ∈ U x
  reg_f : ∀ x ∈ X, IsRegularOn X (U x) (f x) ∧ ∃ z ∈ U x, f x z ≠ 0
  reg_trans : ∀ x ∈ X, ∀ y ∈ X,
    IsRegularOn X (U x ∩ U y) (trans x y) ∧
    (∀ z ∈ U x ∩ U y, trans x y z ≠ 0) ∧
    (∀ z ∈ U x ∩ U y, f x z = trans x y z * f y z)
  order_eq : ∀ (P : {P : Set (ProjSpace k n) // IsPrimeDivisor X P}),
    ∀ x ∈ X, (P.1 ∩ U x).Nonempty → HasVanishingOrder X P.1 (U x) (f x) (D P)

/-- A nonzero rational section of the pullback invertible sheaf `γ^* 𝒪_X(D)` on a smooth projective
curve `C` along a morphism `γ : C → X`. -/
structure PullbackRationalSection {k : Type*} [Field k] {m n : ℕ}
    (X : Set (ProjSpace k n)) {D : EffectiveDivisor X} (c : CartierRep X D)
    (C : Set (ProjSpace k m)) (γ : ProjSpace k m → ProjSpace k n) where
  V : ProjSpace k n → Set (ProjSpace k m)
  num : ProjSpace k n → ProjSpace k m → k
  den : ProjSpace k n → ProjSpace k m → k
  local_spec : ∀ x ∈ X, (C ∩ γ ⁻¹' c.U x).Nonempty →
    IsRelOpen C (V x) ∧ (V x).Nonempty ∧ V x ⊆ C ∩ γ ⁻¹' c.U x ∧
    IsRegularOn C (V x) (num x) ∧ IsRegularOn C (V x) (den x) ∧
    (∃ q ∈ V x, num x q ≠ 0) ∧ (∃ q ∈ V x, den x q ≠ 0)
  compat : ∀ x ∈ X, ∀ y ∈ X,
    (C ∩ γ ⁻¹' c.U x).Nonempty → (C ∩ γ ⁻¹' c.U y).Nonempty →
    ∀ q ∈ V x ∩ V y, num x q * den y q = c.trans x y (γ q) * num y q * den x q

/-- Order of vanishing (or minus pole order) `ord ∈ ℤ` of a rational section `s` of `γ^* 𝒪_X(D)`
at a point `p` of a smooth projective curve `C`. -/
def HasSectionOrder {k : Type*} [Field k] {m n : ℕ}
    {X : Set (ProjSpace k n)} {D : EffectiveDivisor X} (c : CartierRep X D)
    (C : Set (ProjSpace k m)) (γ : ProjSpace k m → ProjSpace k n)
    (s : PullbackRationalSection X c C γ) (p : ProjSpace k m) (ord : ℤ) : Prop :=
  ∃ (x : ProjSpace k n) (W : Set (ProjSpace k m)) (a b : ProjSpace k m → k) (e₁ e₂ : ℕ),
    x ∈ X ∧ IsRelOpen C W ∧ p ∈ W ∧ W ⊆ C ∩ γ ⁻¹' c.U x ∧
    IsRegularOn C W a ∧ IsRegularOn C W b ∧
    (∃ q ∈ W, a q ≠ 0) ∧ (∃ q ∈ W, b q ≠ 0) ∧
    (∀ q ∈ W ∩ s.V x, a q * s.den x q = s.num x q * b q) ∧
    HasVanishingOrder C {p} W a e₁ ∧ HasVanishingOrder C {p} W b e₂ ∧
    ord = (e₁ : ℤ) - (e₂ : ℤ)

/-- Intersection number `deg = (D ·_γ C) = deg_C(γ^* 𝒪_X(D)) ∈ ℤ` of an effective divisor `D` on
`X` with a smooth projective curve `γ : C → X`. -/
def HasIntersectionNumber {k : Type*} [Field k] {m n : ℕ}
    (X : Set (ProjSpace k n)) {D : EffectiveDivisor X} (c : CartierRep X D)
    (C : Set (ProjSpace k m)) (γ : ProjSpace k m → ProjSpace k n) (deg : ℤ) : Prop :=
  ∃ (s : PullbackRationalSection X c C γ) (ord : ProjSpace k m → ℤ),
    (∀ p ∈ C, HasSectionOrder c C γ s p (ord p)) ∧
    (∀ p : ProjSpace k m, p ∉ C → ord p = 0) ∧
    (Function.support ord).Finite ∧
    (∑ᶠ p : ProjSpace k m, ord p) = deg

/-- Numerical equivalence `D₁ ≡_num D₂` of effective divisors on a smooth projective variety `X`:
equal intersection numbers with every smooth projective curve mapping to `X`. -/
def IsNumericallyEquivalent {k : Type*} [Field k] {n : ℕ}
    (X : Set (ProjSpace k n)) (D₁ D₂ : EffectiveDivisor X) : Prop :=
  ∃ (c₁ : CartierRep X D₁) (c₂ : CartierRep X D₂),
    ∀ (m : ℕ) (C : Set (ProjSpace k (m + 1))) (γ : ProjSpace k (m + 1) → ProjSpace k n),
      IsSmoothProjVariety C 1 → IsRegularMap C X γ →
      ∀ deg : ℤ, HasIntersectionNumber X c₁ C γ deg ↔ HasIntersectionNumber X c₂ C γ deg

/-- An irreducible hypersurface `V ⊆ X` is unmovable if no other effective divisor on `X` is
numerically equivalent to `[V]`. -/
def IsUnmovable {k : Type*} [Field k] {n : ℕ}
    (X V : Set (ProjSpace k n)) (hV : IsPrimeDivisor X V) : Prop :=
  ∀ D : EffectiveDivisor X,
    IsNumericallyEquivalent X D (primeDivisor hV) → D = primeDivisor hV

/-- Given an infinite sequence `... → M_{i+1} → M_i → ... → M_0 = M` of blow-ups of a smooth
projective variety `M` over an algebraically closed field `k` of characteristic `0` along smooth
closed subvarieties `Z_i ⊆ M_i`, and the proper transforms `V_i ⊆ M_i` of an irreducible
hypersurface `V = V_0 ⊆ M` such that for infinitely many `i` one has `Z_i ⊆ V_i` of codimension `1`
in `V_i` (codimension `2` in `M_i`), must `V_i` be unmovable for all sufficiently large `i`? -/
theorem main :
    ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
      (n : ℕ → ℕ) (d : ℕ)
      (M : ∀ i : ℕ, Set (ProjSpace k (n i + 1)))
      (Z : ∀ i : ℕ, Set (ProjSpace k (n i + 1)))
      (dZ : ℕ → ℕ)
      (π : ∀ i : ℕ, ProjSpace k (n (i + 1) + 1) → ProjSpace k (n i + 1))
      (V : ∀ i : ℕ, Set (ProjSpace k (n i + 1)))
      (hV : ∀ i : ℕ, IsPrimeDivisor (M i) (V i)),
      (∀ i : ℕ, IsSmoothProjVariety (M i) d) →
      (∀ i : ℕ, IsSmoothProjVariety (Z i) (dZ i) ∧ Z i ⊆ M i ∧ dZ i + 2 ≤ d) →
      (∀ i : ℕ, IsBlowup (M i) (Z i) (M (i + 1)) (π i)) →
      (∀ i : ℕ, IsProperTransform (Z i) (M (i + 1)) (π i) (V i) (V (i + 1))) →
      {i : ℕ | Z i ⊆ V i ∧ dZ i + 2 = d}.Infinite →
      ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i → IsUnmovable (M i) (V i) (hV i) := by
  sorry

end OMA.S_mo_306537
