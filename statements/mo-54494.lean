import Mathlib

/-!
# Blow-ups and characteristic varieties of holonomic D-modules

Source: https://mathoverflow.net/questions/54494

Let `f : Y → X` be a morphism of smooth complex algebraic varieties, with cotangent correspondence
`T^* Y ←[f_d] Y ×_X T^* X →[f_π] T^* X`. MathOverflow 54494 asks whether, for a blow-up
`f : Y → X` of `X` along a smooth subvariety `A` and any holonomic left `D_X`-module `M`, one has
the equality `Ch(Lf^* M) = f_d (f_π⁻¹ (Ch M))`.

We formalize this question on the blow-up `f : Bl_0(𝔸^n) → 𝔸^n` of complex affine `n`-space
(`n ≥ 2`) at the origin `A = {0}`, covered by the `n` standard affine charts `U_r ≅ 𝔸^n`
(`r : Fin n`) with `f_r(u)_r = u_r` and `f_r(u)_i = u_r u_i` (`i ≠ r`), for holonomic left
`D(𝔸^n)`-modules `M` whose derived pullback `Lf^* M` is concentrated in cohomological degree `0`
on every chart `U_r`.
-/

namespace OMA.S_mo_54494

/-- Generating relations for the `n`-th complex Weyl algebra `D(𝔸^n)` as a quotient of the free
associative `ℂ`-algebra on `x_0, ..., x_{n-1}` (`Sum.inl i`) and `∂_0, ..., ∂_{n-1}`
(`Sum.inr i`). -/
inductive WeylRel (n : ℕ) :
    FreeAlgebra ℂ (Fin n ⊕ Fin n) → FreeAlgebra ℂ (Fin n ⊕ Fin n) → Prop
  | comm_x (i j : Fin n) :
      WeylRel n
        (FreeAlgebra.ι ℂ (Sum.inl i) * FreeAlgebra.ι ℂ (Sum.inl j))
        (FreeAlgebra.ι ℂ (Sum.inl j) * FreeAlgebra.ι ℂ (Sum.inl i))
  | comm_d (i j : Fin n) :
      WeylRel n
        (FreeAlgebra.ι ℂ (Sum.inr i) * FreeAlgebra.ι ℂ (Sum.inr j))
        (FreeAlgebra.ι ℂ (Sum.inr j) * FreeAlgebra.ι ℂ (Sum.inr i))
  | comm_dx (i j : Fin n) :
      WeylRel n
        (FreeAlgebra.ι ℂ (Sum.inr i) * FreeAlgebra.ι ℂ (Sum.inl j) -
          FreeAlgebra.ι ℂ (Sum.inl j) * FreeAlgebra.ι ℂ (Sum.inr i))
        (if i = j then 1 else 0)

/-- The `n`-th complex Weyl algebra `D(𝔸^n) = ℂ[x_0,...,x_{n-1}]⟨∂_0,...,∂_{n-1}⟩`. -/
abbrev WeylAlg (n : ℕ) : Type := RingQuot (WeylRel n)

/-- Coordinate generator `x_i` in `WeylAlg n`. -/
noncomputable def xGen (n : ℕ) (i : Fin n) : WeylAlg n :=
  RingQuot.mkAlgHom ℂ (WeylRel n) (FreeAlgebra.ι ℂ (Sum.inl i))

/-- Derivation generator `∂_i` in `WeylAlg n`. -/
noncomputable def dGen (n : ℕ) (i : Fin n) : WeylAlg n :=
  RingQuot.mkAlgHom ℂ (WeylRel n) (FreeAlgebra.ι ℂ (Sum.inr i))

/-- Ordered product of `n` elements in a (not necessarily commutative) monoid. -/
def prodFin {R : Type*} [Monoid R] (n : ℕ) (f : Fin n → R) : R :=
  ((List.finRange n).map f).prod

/-- Canonical evaluation of a polynomial `p ∈ ℂ[x_0,...,x_{n-1}]` inside `WeylAlg n`. -/
noncomputable def polyVal (n : ℕ) (p : MvPolynomial (Fin n) ℂ) : WeylAlg n :=
  ∑ m ∈ p.support, p.coeff m • prodFin n (fun i => xGen n i ^ m i)

/-- Normal-ordered monomial `x^a ∂^b` in `WeylAlg n`. -/
noncomputable def weylMon (n : ℕ) (a b : Fin n →₀ ℕ) : WeylAlg n :=
  prodFin n (fun i => xGen n i ^ a i) * prodFin n (fun i => dGen n i ^ b i)

/-- The order filtration `F_k D(𝔸^n)`: `ℂ`-span of `x^a ∂^b` with `|b| ≤ k`. -/
noncomputable def weylFilt (n k : ℕ) : Submodule ℂ (WeylAlg n) :=
  Submodule.span ℂ
    {w | ∃ (a b : Fin n →₀ ℕ), b.sum (fun _ e => e) ≤ k ∧ w = weylMon n a b}

/-- The Bernstein filtration `B_k D(𝔸^n)`: `ℂ`-span of `x^a ∂^b` with `|a| + |b| ≤ k`. -/
noncomputable def bernFilt (n k : ℕ) : Submodule ℂ (WeylAlg n) :=
  Submodule.span ℂ
    {w | ∃ (a b : Fin n →₀ ℕ),
      a.sum (fun _ e => e) + b.sum (fun _ e => e) ≤ k ∧ w = weylMon n a b}

/-- Normal-ordered quantization of a symbol polynomial in `ℂ[x_0,...,x_{n-1}, ξ_0,...,ξ_{n-1}]`. -/
noncomputable def quantize (n : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) : WeylAlg n :=
  ∑ m ∈ p.support,
    p.coeff m •
      (prodFin n (fun i => xGen n i ^ m (Sum.inl i)) *
       prodFin n (fun i => dGen n i ^ m (Sum.inr i)))

/-- `p ∈ ℂ[x, ξ]` is homogeneous of degree `k` in the cotangent variables `ξ`. -/
def IsHomogXi (n k : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) : Prop :=
  ∀ m ∈ p.support, (∑ i : Fin n, m (Sum.inr i)) = k

/-- `p` is the degree-`k` principal symbol of `P ∈ F_k D(𝔸^n)`. -/
def HasSymbol (n k : ℕ) (P : WeylAlg n) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) : Prop :=
  IsHomogXi n k p ∧
    ((k = 0 ∧ P = quantize n p) ∨ (0 < k ∧ P - quantize n p ∈ weylFilt n (k - 1)))

/-- A good order filtration on a left `WeylAlg n`-module `M`. -/
def IsGoodFilt (n : ℕ) {M : Type} [AddCommGroup M] [Module ℂ M] [Module (WeylAlg n) M]
    (F : ℕ → Submodule ℂ M) : Prop :=
  (∀ k, F k ≤ F (k + 1)) ∧
  (∀ m : M, ∃ k, m ∈ F k) ∧
  (∀ k j (P : WeylAlg n) (m : M), P ∈ weylFilt n k → m ∈ F j → P • m ∈ F (k + j)) ∧
  ∃ (r : ℕ) (g : Fin r → M) (d : Fin r → ℕ),
    (∀ i, g i ∈ F (d i)) ∧
    ∀ k : ℕ, ∀ m ∈ F k, m ∈ Submodule.span ℂ
      {w : M | ∃ (i : Fin r) (P : WeylAlg n),
        d i ≤ k ∧ P ∈ weylFilt n (k - d i) ∧ w = P • g i}

/-- A `ξ`-homogeneous polynomial `p` of degree `d` annihilates `gr^F M`. -/
def AnnGrHomog (n : ℕ) {M : Type} [AddCommGroup M] [Module ℂ M] [Module (WeylAlg n) M]
    (F : ℕ → Submodule ℂ M) (d : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) : Prop :=
  IsHomogXi n d p ∧
    ∃ P : WeylAlg n, HasSymbol n d P p ∧
      ∀ (k : ℕ) (m : M), m ∈ F k →
        (k + d = 0 ∧ P • m = 0) ∨ (0 < k + d ∧ P • m ∈ F (k + d - 1))

/-- Characteristic variety of a filtered `WeylAlg n`-module `(M, F)` in
`T^* 𝔸^n = (Fin n → ℂ) × (Fin n → ℂ)`. -/
def CharVarOf (n : ℕ) {M : Type} [AddCommGroup M] [Module ℂ M] [Module (WeylAlg n) M]
    (F : ℕ → Submodule ℂ M) : Set ((Fin n → ℂ) × (Fin n → ℂ)) :=
  {pt | ∀ (d : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ),
    AnnGrHomog n F d p → MvPolynomial.eval (Sum.elim pt.1 pt.2) p = 0}

/-- Characteristic variety `Ch(M) ⊆ T^* 𝔸^n` of a left `WeylAlg n`-module `M`. -/
def CharVar (n : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] [Module (WeylAlg n) M] :
    Set ((Fin n → ℂ) × (Fin n → ℂ)) :=
  {pt | ∃ F : ℕ → Submodule ℂ M, IsGoodFilt n F ∧ pt ∈ CharVarOf n F}

/-- A left `WeylAlg n`-module `M` is holonomic if it admits an order-good filtration and a
compatible exhaustive Bernstein filtration of dimension growth `O((k + 1)^n)`. -/
def IsHolonomic (n : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] [Module (WeylAlg n) M] : Prop :=
  (∃ F : ℕ → Submodule ℂ M, IsGoodFilt n F) ∧
  ∃ (B : ℕ → Submodule ℂ M) (C : ℕ),
    (∀ k, B k ≤ B (k + 1)) ∧
    (∀ m : M, ∃ k, m ∈ B k) ∧
    (∀ k j (P : WeylAlg n) (m : M), P ∈ bernFilt n k → m ∈ B j → P • m ∈ B (k + j)) ∧
    ∀ k : ℕ, Module.Finite ℂ (B k) ∧ Module.finrank ℂ (B k) ≤ C * (k + 1) ^ n

/-- The `r`-th standard affine chart map `f_r : U_r ≅ 𝔸^n → 𝔸^n` of `Bl_0(𝔸^n)`. -/
def blowupMap (n : ℕ) (r : Fin n) (u : Fin n → ℂ) : Fin n → ℂ :=
  fun i => if i = r then u r else u r * u i

/-- The cotangent pullback `f_{r, d} : U_r ×_{𝔸^n} T^* 𝔸^n → T^* U_r` on the `r`-th chart. -/
def blowupCodiff (n : ℕ) (r : Fin n) (u ξ : Fin n → ℂ) : Fin n → ℂ :=
  fun j => if j = r then ξ r + ∑ i ∈ Finset.univ.erase r, u i * ξ i else u r * ξ j

/-- The coordinate ring pullback `f_r^# : ℂ[x_0,...,x_{n-1}] →ₐ[ℂ] ℂ[u_0,...,u_{n-1}]`. -/
noncomputable def blowupRingHom (n : ℕ) (r : Fin n) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval fun i =>
    if i = r then MvPolynomial.X r else MvPolynomial.X r * MvPolynomial.X i

/-- The image `f_d (f_π⁻¹ S)` on the `r`-th standard affine chart `T^* U_r` of `Bl_0(𝔸^n)`. -/
def blowupPullbackSet (n : ℕ) (r : Fin n)
    (S : Set ((Fin n → ℂ) × (Fin n → ℂ))) : Set ((Fin n → ℂ) × (Fin n → ℂ)) :=
  {pt | ∃ ξ : Fin n → ℂ, (blowupMap n r pt.1, ξ) ∈ S ∧ pt.2 = blowupCodiff n r pt.1 ξ}

/-- `M` has derived pullback along `f_r : U_r → 𝔸^n` concentrated in degree `0`: there exists a
short exact sequence `0 → K → L → M → 0` of `ℂ[x]`-modules (where `ℂ[x]` acts on `M` via
`polyVal n`) with `K, L` flat over `ℂ[x]` whose base change along `f_r^#` remains injective. -/
def PullbackConcentratedDeg0 (n : ℕ) (r : Fin n) (M : Type)
    [AddCommGroup M] [Module ℂ M] [Module (WeylAlg n) M]
    [Module (MvPolynomial (Fin n) ℂ) M] : Prop :=
  (∀ (p : MvPolynomial (Fin n) ℂ) (m : M), p • m = polyVal n p • m) ∧
  let _ : Algebra (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) :=
    (blowupRingHom n r).toRingHom.toAlgebra
  ∃ (K L : Type) (_ : AddCommGroup K) (_ : Module (MvPolynomial (Fin n) ℂ) K)
    (_ : AddCommGroup L) (_ : Module (MvPolynomial (Fin n) ℂ) L)
    (_ : Module.Flat (MvPolynomial (Fin n) ℂ) K)
    (_ : Module.Flat (MvPolynomial (Fin n) ℂ) L)
    (i : K →ₗ[MvPolynomial (Fin n) ℂ] L) (p : L →ₗ[MvPolynomial (Fin n) ℂ] M),
    Function.Injective i ∧ Function.Surjective p ∧ LinearMap.range i = LinearMap.ker p ∧
    Function.Injective (LinearMap.baseChange (MvPolynomial (Fin n) ℂ) i)

/-- `N` is the left `D(U_r)`-module inverse image `f_r^* M = O_{U_r} ⊗_{O_X} M` on the `r`-th
standard blow-up chart `U_r`: `N` satisfies the universal property of `O_{U_r} ⊗_{O_X} M` via
`ι : M →ₗ[ℂ] N`, and the derivations `∂_{u_j}` act on `ι(M)` by the chain rule. -/
def IsBlowupPullback (n : ℕ) (r : Fin n) (M N : Type)
    [AddCommGroup M] [Module ℂ M] [Module (WeylAlg n) M]
    [AddCommGroup N] [Module ℂ N] [Module (WeylAlg n) N] : Prop :=
  ∃ ι : M →ₗ[ℂ] N,
    (∀ (p : MvPolynomial (Fin n) ℂ) (m : M),
      ι (polyVal n p • m) = polyVal n (blowupRingHom n r p) • ι m) ∧
    (∀ (j : Fin n) (m : M),
      dGen n j • ι m =
        ∑ i : Fin n,
          polyVal n (MvPolynomial.pderiv j (blowupRingHom n r (MvPolynomial.X i))) •
            ι (dGen n i • m)) ∧
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [Module (MvPolynomial (Fin n) ℂ) W]
      [IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) W]
      (φ : M →ₗ[ℂ] W),
      (∀ (p : MvPolynomial (Fin n) ℂ) (m : M), φ (polyVal n p • m) = blowupRingHom n r p • φ m) →
      ∃! ψ : N →ₗ[ℂ] W,
        (∀ (q : MvPolynomial (Fin n) ℂ) (v : N), ψ (polyVal n q • v) = q • ψ v) ∧
        ∀ m : M, ψ (ι m) = φ m

/-- MathOverflow 54494: does `Ch(Lf^* M) = f_d (f_π⁻¹ (Ch M))` hold for every blow-up along a
smooth subvariety and every holonomic left `D`-module? Here stated on the blow-up `Bl_0(𝔸^n) → 𝔸^n`
(`n ≥ 2`) for holonomic modules whose derived pullback is concentrated in degree `0`. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [Module (WeylAlg n) M]
      [IsScalarTower ℂ (WeylAlg n) M] [Module (MvPolynomial (Fin n) ℂ) M],
      IsHolonomic n M →
      (∀ r : Fin n, PullbackConcentratedDeg0 n r M) →
      ∀ (r : Fin n) (N : Type) [AddCommGroup N] [Module ℂ N] [Module (WeylAlg n) N]
        [IsScalarTower ℂ (WeylAlg n) N],
        IsBlowupPullback n r M N →
        CharVar n N = blowupPullbackSet n r (CharVar n M) := by
  sorry

end OMA.S_mo_54494
