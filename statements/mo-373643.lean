import Mathlib

/-!
# G-invariant of D-module direct image of the structure sheaf under quotient map

Source: https://mathoverflow.net/questions/373643

Let `G` be a finite group acting linearly and faithfully on complex affine space `V = 𝔸^n`,
let `π : V → V/G` be the quotient map, and let `i : V/G ↪ Y = 𝔸^m` be a closed embedding into
smooth affine space `Y = 𝔸^m`, so `π' = i ∘ π` corresponds to an algebra homomorphism
`φ : O(Y) → O(V)` with `Set.range φ = O(V)^G`. The problem asks to prove that the `G`-invariant
part of the `D`-module direct image `π'_*(Ω_V)^G = (Ω_V ⊗_{D_V} (O_V ⊗_{O_Y} D_Y))^G` is
isomorphic to `Ω_Y` as a right `D_Y`-module (noting in particular the nilcone `𝔸^2 / (ℤ/2) ↪ 𝔸^3`
as an example).
-/

namespace OMA.S_mo_373643

open MvPolynomial MulOpposite

/-- Coordinate ring of complex affine `n`-space `𝔸^n`. -/
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

/-- Defining relations of the `n`-th complex Weyl algebra `D(𝔸^n)` on generators
`x_i` (`Sum.inl i`) and `∂_i` (`Sum.inr i`). -/
inductive WeylRel (n : ℕ) :
    FreeAlgebra ℂ (Fin n ⊕ Fin n) → FreeAlgebra ℂ (Fin n ⊕ Fin n) → Prop
  | xx (i j : Fin n) :
      WeylRel n
        (FreeAlgebra.ι ℂ (Sum.inl i) * FreeAlgebra.ι ℂ (Sum.inl j))
        (FreeAlgebra.ι ℂ (Sum.inl j) * FreeAlgebra.ι ℂ (Sum.inl i))
  | dd (i j : Fin n) :
      WeylRel n
        (FreeAlgebra.ι ℂ (Sum.inr i) * FreeAlgebra.ι ℂ (Sum.inr j))
        (FreeAlgebra.ι ℂ (Sum.inr j) * FreeAlgebra.ι ℂ (Sum.inr i))
  | dx (i j : Fin n) :
      WeylRel n
        (FreeAlgebra.ι ℂ (Sum.inr i) * FreeAlgebra.ι ℂ (Sum.inl j))
        (FreeAlgebra.ι ℂ (Sum.inl j) * FreeAlgebra.ι ℂ (Sum.inr i) +
          if i = j then 1 else 0)

/-- The `n`-th complex Weyl algebra `D(𝔸^n) = ℂ[x_1, …, x_n]⟨∂_1, …, ∂_n⟩`. -/
def WeylAlg (n : ℕ) : Type := RingQuot (WeylRel n)

noncomputable instance (n : ℕ) : Ring (WeylAlg n) :=
  inferInstanceAs (Ring (RingQuot (WeylRel n)))

noncomputable instance (n : ℕ) : Algebra ℂ (WeylAlg n) :=
  inferInstanceAs (Algebra ℂ (RingQuot (WeylRel n)))

/-- Canonical quotient algebra homomorphism from the free algebra onto `WeylAlg n`. -/
noncomputable def mkWeyl (n : ℕ) : FreeAlgebra ℂ (Fin n ⊕ Fin n) →ₐ[ℂ] WeylAlg n :=
  RingQuot.mkAlgHom ℂ (WeylRel n)

/-- Coordinate generator `x_i` in `WeylAlg n`. -/
noncomputable def xGen (n : ℕ) (i : Fin n) : WeylAlg n :=
  mkWeyl n (FreeAlgebra.ι ℂ (Sum.inl i))

/-- Partial-derivative generator `∂_i` in `WeylAlg n`. -/
noncomputable def dGen (n : ℕ) (i : Fin n) : WeylAlg n :=
  mkWeyl n (FreeAlgebra.ι ℂ (Sum.inr i))

/-- Monomial `x_0^{m_0} ⋯ x_{n-1}^{m_{n-1}}` in `WeylAlg n`. -/
noncomputable def monomWeyl (n : ℕ) (m : Fin n →₀ ℕ) : WeylAlg n :=
  (List.finRange n).foldl (fun acc i => acc * (xGen n i) ^ (m i)) 1

/-- Embedding of the coordinate ring `ℂ[x_1, …, x_n]` into `WeylAlg n`. -/
noncomputable def embedPoly (n : ℕ) (f : Poly n) : WeylAlg n :=
  ∑ m ∈ f.support, MvPolynomial.coeff m f • monomWeyl n m

/-- Canonical right `D_Y`-module `Ω_Y = D_Y / ∑_j ∂_j D_Y` on `Y = 𝔸^m`
(corresponding to `O_Y` under the standard left-right equivalence on smooth affine `Y`). -/
abbrev rightOY (m : ℕ) : Type :=
  WeylAlg m ⧸ Submodule.span (WeylAlg m)ᵐᵒᵖ (Set.range (dGen m))

/-- Left `G`-action on `O(𝔸^n) = ℂ[x_1, …, x_n]` induced by a linear representation
`ρ : G → GL_n(ℂ)` via `(g · f)(v) = f(ρ(g)⁻¹ v)`. -/
noncomputable def actPoly {n : ℕ} {G : Type} [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) (g : G) : Poly n →ₐ[ℂ] Poly n :=
  MvPolynomial.aeval (fun i => ∑ j : Fin n, (ρ g⁻¹).1 i j • X j)

/-- Invariant subring `O(V/G) = O(V)^G` of a linear action `ρ` on `V = 𝔸^n`. -/
def fixedSubalgebra {n : ℕ} {G : Type} [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) : Set (Poly n) :=
  {f : Poly n | ∀ g : G, actPoly ρ g f = f}

/-- Raw free right `D_Y`-module on pairs `(f, g) ∈ Ω_V × O_V` representing formal sums of
`f ⊗ g ⊗ P` in `Ω_V ⊗_ℂ O_V ⊗_ℂ D_Y`. -/
abbrev RawPush (n m : ℕ) : Type :=
  (Poly n × Poly n) →₀ WeylAlg m

/-- Generators of the bilinearity and balancing relations defining the affine `D`-module
pushforward `π'_*(Ω_V) = Ω_V ⊗_{D_V} (O_V ⊗_{O_Y} D_Y)` for `π' : 𝔸^n → 𝔸^m` with pullback `φ`. -/
inductive PushRelGen {n m : ℕ} (φ : Poly m →ₐ[ℂ] Poly n) : RawPush n m → Prop
  | addL (f₁ f₂ g : Poly n) (P : WeylAlg m) :
      PushRelGen φ
        (Finsupp.single (f₁ + f₂, g) P - Finsupp.single (f₁, g) P - Finsupp.single (f₂, g) P)
  | smulL (c : ℂ) (f g : Poly n) (P : WeylAlg m) :
      PushRelGen φ (Finsupp.single (c • f, g) P - Finsupp.single (f, g) (c • P))
  | addR (f g₁ g₂ : Poly n) (P : WeylAlg m) :
      PushRelGen φ
        (Finsupp.single (f, g₁ + g₂) P - Finsupp.single (f, g₁) P - Finsupp.single (f, g₂) P)
  | smulR (c : ℂ) (f g : Poly n) (P : WeylAlg m) :
      PushRelGen φ (Finsupp.single (f, c • g) P - Finsupp.single (f, g) (c • P))
  | oy (f g : Poly n) (a : Poly m) (P : WeylAlg m) :
      PushRelGen φ (Finsupp.single (f, φ a * g) P - Finsupp.single (f, g) (embedPoly m a * P))
  | xBal (i : Fin n) (f g : Poly n) (P : WeylAlg m) :
      PushRelGen φ (Finsupp.single (X i * f, g) P - Finsupp.single (f, X i * g) P)
  | dBal (i : Fin n) (f g : Poly n) (P : WeylAlg m) :
      PushRelGen φ
        (Finsupp.single (-pderiv i f, g) P -
          (Finsupp.single (f, pderiv i g) P +
            ∑ j : Fin m, Finsupp.single (f, g * pderiv i (φ (X j))) (dGen m j * P)))

/-- Balancing submodule of `RawPush n m` defining `Ω_V ⊗_{D_V} (O_V ⊗_{O_Y} D_Y)`. -/
noncomputable def pushRel {n m : ℕ} (φ : Poly m →ₐ[ℂ] Poly n) :
    Submodule (WeylAlg m)ᵐᵒᵖ (RawPush n m) :=
  Submodule.span (WeylAlg m)ᵐᵒᵖ {x | PushRelGen φ x}

/-- The affine `D`-module direct image `π'_*(Ω_V) = Ω_V ⊗_{D_V} (O_V ⊗_{O_Y} D_Y)`. -/
abbrev Pushforward {n m : ℕ} (φ : Poly m →ₐ[ℂ] Poly n) : Type :=
  RawPush n m ⧸ pushRel φ

/-- Quotient map onto `Pushforward φ`. -/
noncomputable def toPushforward {n m : ℕ} (φ : Poly m →ₐ[ℂ] Poly n) :
    RawPush n m →ₗ[(WeylAlg m)ᵐᵒᵖ] Pushforward φ :=
  Submodule.mkQ (pushRel φ)

/-- Induced `G`-action on `RawPush n m` (with Jacobian determinant on `Ω_V`, pullback on `O_V`,
and trivial action on `D_Y`), commuting with the right `D_Y`-module structure. -/
noncomputable def rawAct {n m : ℕ} {G : Type} [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) (g : G) :
    RawPush n m →ₗ[(WeylAlg m)ᵐᵒᵖ] RawPush n m :=
  Finsupp.lmapDomain (WeylAlg m) (WeylAlg m)ᵐᵒᵖ
    (fun fg : Poly n × Poly n => (Matrix.det (ρ g⁻¹).1 • actPoly ρ g fg.1, actPoly ρ g fg.2))

/-- The `G`-invariant right `D_Y`-submodule `(π'_*(Ω_V))^G` of `Pushforward φ`. -/
noncomputable def PushforwardInv {n m : ℕ} {G : Type} [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (φ : Poly m →ₐ[ℂ] Poly n) :
    Submodule (WeylAlg m)ᵐᵒᵖ (Pushforward φ) where
  carrier := {z | ∀ g : G, ∃ x : RawPush n m,
    toPushforward φ x = z ∧ toPushforward φ (rawAct ρ g x) = z}
  zero_mem' _ := ⟨0, map_zero _, (congrArg (toPushforward φ) (map_zero _)).trans (map_zero _)⟩
  add_mem' ha hb g :=
    let ⟨x, hx1, hx2⟩ := ha g
    let ⟨y, hy1, hy2⟩ := hb g
    ⟨x + y,
      (map_add _ x y).trans (congrArg₂ (· + ·) hx1 hy1),
      ((congrArg (toPushforward φ) (map_add _ x y)).trans
        (map_add _ _ _)).trans (congrArg₂ (· + ·) hx2 hy2)⟩
  smul_mem' r _ ha g :=
    let ⟨x, hx1, hx2⟩ := ha g
    ⟨r • x,
      (map_smul _ r x).trans (congrArg (r • ·) hx1),
      ((congrArg (toPushforward φ) (map_smul _ r x)).trans
        (map_smul _ r _)).trans (congrArg (r • ·) hx2)⟩

/-- Claim of MathOverflow 373643 specialized to linear actions on affine space `V = 𝔸^n`
and closed embeddings `i : V/G ↪ Y = 𝔸^m`: `(π'_*(Ω_V))^G ≅ Ω_Y` as right `D_Y`-modules. -/
theorem main :
    ∀ (n m : ℕ) (G : Type) [Group G] [Fintype G]
      (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ)
      (φ : Poly m →ₐ[ℂ] Poly n),
      0 < n → 0 < m → Function.Injective ρ → Set.range φ = fixedSubalgebra ρ →
      Nonempty (PushforwardInv ρ φ ≃ₗ[(WeylAlg m)ᵐᵒᵖ] rightOY m) := by
  sorry

end OMA.S_mo_373643
