import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.Combinatorics.Quiver.ConnectedComponent
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.TwoSidedIdeal.Basic

/-!
# Endomorphism ring of a generator-cogenerator over acyclic algebras

Source: https://mathoverflow.net/questions/334852
-/

namespace OMA.S_mo_334852

/-- A quiver on `V` is acyclic if it has no directed cycle of positive length. -/
def IsAcyclicQuiver (V : Type) [Quiver.{0} V] : Prop :=
  ∀ (v : V) (p : Quiver.Path v v), p.length = 0

/-- A quiver on `V` is connected if `V` is nonempty and its underlying undirected graph is
connected. -/
def IsConnectedQuiver (V : Type) [Quiver.{0} V] : Prop :=
  Nonempty V ∧ ∀ v w : V, Nonempty (@Quiver.Path (Quiver.Symmetrify V) _ v w)

/-- Evaluation of a directed path in an associative ring from vertex idempotents and arrow
generators, composing arrows from right to left. -/
def evalPath {V A : Type} [Quiver.{0} V] [Ring A] (e : V → A)
    (arr : ∀ {v w : V}, (v ⟶ w) → A) : ∀ {v w : V}, Quiver.Path v w → A
  | v, _, .nil => e v
  | _, _, .cons p f => arr f * evalPath e arr p

/-- A `K`-algebra `P` with vertex elements `e` and arrow elements `arr` is the path algebra
`KQ` of a finite quiver `V`. -/
def IsPathAlgebra (K V P : Type) [Field K] [Fintype V] [Quiver.{0} V]
    [Ring P] [Algebra K P] (e : V → P) (arr : ∀ {v w : V}, (v ⟶ w) → P) : Prop :=
  (∑ v : V, e v = 1) ∧
    (∀ v : V, e v * e v = e v) ∧
    (∀ v w : V, v ≠ w → e v * e w = 0) ∧
    (∀ {v w : V} (f : v ⟶ w), e w * arr f = arr f ∧ arr f * e v = arr f) ∧
    LinearIndependent K
      (fun p : (v : V) × (w : V) × Quiver.Path v w => evalPath e arr p.2.2) ∧
    Submodule.span K
      (Set.range (fun p : (v : V) × (w : V) × Quiver.Path v w => evalPath e arr p.2.2)) = ⊤

/-- The `m`-th power of the arrow ideal in `KQ`, spanned over `K` by paths of length at
least `m`. -/
def arrowIdealPow (K V P : Type) [Field K] [Quiver.{0} V] [Ring P] [Algebra K P]
    (e : V → P) (arr : ∀ {v w : V}, (v ⟶ w) → P) (m : ℕ) : Submodule K P :=
  Submodule.span K
    {x : P | ∃ (v w : V) (p : Quiver.Path v w), m ≤ p.length ∧ evalPath e arr p = x}

/-- A two-sided ideal `I` of `KQ` is admissible if `R_Q^m ⊆ I ⊆ R_Q^2` for some `m ≥ 2`. -/
def IsAdmissibleIdeal (K V P : Type) [Field K] [Quiver.{0} V] [Ring P] [Algebra K P]
    (e : V → P) (arr : ∀ {v w : V}, (v ⟶ w) → P) (I : TwoSidedIdeal P) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧
    (arrowIdealPow K V P e arr m : Set P) ⊆ (I : Set P) ∧
    (I : Set P) ⊆ (arrowIdealPow K V P e arr 2 : Set P)

/-- A `K`-algebra `A` is an acyclic quiver algebra if `A ≅ KQ / I` for a finite connected
acyclic quiver `Q` and an admissible two-sided ideal `I` of the path algebra `KQ`. -/
def IsAcyclicQuiverAlgebra (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Quiver.{0} V) (_ : ∀ v w : V, Fintype (v ⟶ w))
    (P : Type) (_ : Ring P) (_ : Algebra K P)
    (e : V → P) (arr : ∀ {v w : V}, (v ⟶ w) → P)
    (I : TwoSidedIdeal P) (π : P →ₐ[K] A),
    IsConnectedQuiver V ∧
      IsAcyclicQuiver V ∧
      IsPathAlgebra K V P e arr ∧
      IsAdmissibleIdeal K V P e arr I ∧
      Function.Surjective π ∧
      ∀ x : P, π x = 0 ↔ x ∈ I

/-- `D` realizes the standard `K`-linear dual `Hom_K(N, K)` of a right `A`-module `N` as a
left `A`-module via `(a • φ)(n) = φ(n • a)`. -/
def IsKLinearDualLeft (K A N D : Type) [Field K] [Ring A]
    [AddCommGroup N] [Module K N] [Module Aᵐᵒᵖ N]
    [AddCommGroup D] [Module K D] [Module A D] : Prop :=
  ∃ e : D ≃ₗ[K] Module.Dual K N,
    ∀ (a : A) (x : D) (n : N), e (a • x) n = e x (MulOpposite.op a • n)

/-- `D` realizes the standard `K`-linear dual `Hom_K(M, K)` of a left `A`-module `M` as a
right `A`-module via `(φ • a)(m) = φ(a • m)`. -/
def IsKLinearDualRight (K A M D : Type) [Field K] [Ring A]
    [AddCommGroup M] [Module K M] [Module A M]
    [AddCommGroup D] [Module K D] [Module Aᵐᵒᵖ D] : Prop :=
  ∃ e : D ≃ₗ[K] Module.Dual K M,
    ∀ (a : A) (x : D) (m : M), e (MulOpposite.op a • x) m = e x (a • m)

/-- A module `X` lies in the additive closure `add(M)` if it is a direct summand of a
finite direct sum `M^k`. -/
def InAdd (R M X : Type) [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module R X] : Prop :=
  ∃ (k : ℕ) (i : X →ₗ[R] (Fin k → M)) (p : (Fin k → M) →ₗ[R] X),
    p.comp i = LinearMap.id

/-- A finitely generated `A`-module `M` is a generator-cogenerator if every finitely
generated projective `A`-module and every finitely generated injective `A`-module lies in
`add(M)`. -/
def IsGeneratorCogenerator (A M : Type) [Ring A]
    [AddCommGroup M] [Module A M] : Prop :=
  Module.Finite A M ∧
    (∀ (P : Type) [AddCommGroup P] [Module A P],
      Module.Finite A P → Module.Projective A P → InAdd A M P) ∧
    (∀ (E : Type) [AddCommGroup E] [Module A E],
      Module.Finite A E → Module.Injective A E → InAdd A M E)

/-- The additive closure `add(M)` is functorially finite in `A-mod` if every finitely
generated `A`-module admits both a right and a left `add(M)`-approximation. -/
def IsFunctoriallyFiniteAdd (A M : Type) [Ring A]
    [AddCommGroup M] [Module A M] : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module A X], Module.Finite A X →
    (∃ (C : Type) (_ : AddCommGroup C) (_ : Module A C),
      Module.Finite A C ∧ InAdd A M C ∧ ∃ g : C →ₗ[A] X,
        ∀ (C' : Type) [AddCommGroup C'] [Module A C'],
          InAdd A M C' → ∀ g' : C' →ₗ[A] X, ∃ u : C' →ₗ[A] C, g.comp u = g') ∧
    (∃ (C : Type) (_ : AddCommGroup C) (_ : Module A C),
      Module.Finite A C ∧ InAdd A M C ∧ ∃ f : X →ₗ[A] C,
        ∀ (C' : Type) [AddCommGroup C'] [Module A C'],
          InAdd A M C' → ∀ f' : X →ₗ[A] C', ∃ u : C →ₗ[A] C', u.comp f = f')

/-- A submodule `S ≤ P` is superfluous if `S ⊔ T = ⊤` forces `T = ⊤`. -/
def IsSuperfluousSubmodule {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    (S : Submodule R P) : Prop :=
  ∀ T : Submodule R P, S ⊔ T = ⊤ → T = ⊤

/-- A finitely generated projective cover `p : P →ₗ[R] X`. -/
def IsProjectiveCover {R P X : Type} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup X] [Module R X]
    (p : P →ₗ[R] X) : Prop :=
  Module.Finite R P ∧ Module.Projective R P ∧
    Function.Surjective p ∧ IsSuperfluousSubmodule (LinearMap.ker p)

/-- `Z` is a `k`-th minimal syzygy `Ω^k_R(X)` of `X`. -/
def IsMinimalSyzygy (R : Type) [Ring R] :
    ℕ → ∀ (X : Type) [AddCommGroup X] [Module R X]
      (Z : Type) [AddCommGroup Z] [Module R Z], Prop
  | 0, X, _, _, Z, _, _ => Nonempty (Z ≃ₗ[R] X)
  | k + 1, X, _, _, Z, _, _ =>
      ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P) (p : P →ₗ[R] X),
        IsProjectiveCover p ∧ IsMinimalSyzygy R k (LinearMap.ker p) Z

/-- A minimal projective presentation `P₁ →[f] P₀ →[p] Z → 0`. -/
def IsMinimalProjPresentation {R P₁ P₀ Z : Type} [Ring R]
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
    [AddCommGroup Z] [Module R Z] (f : P₁ →ₗ[R] P₀) (p : P₀ →ₗ[R] Z) : Prop :=
  IsProjectiveCover p ∧ Module.Finite R P₁ ∧ Module.Projective R P₁ ∧
    LinearMap.range f = LinearMap.ker p ∧ IsSuperfluousSubmodule (LinearMap.ker f)

/-- Precomposition `Hom_R(f, R) : Hom_R(P₀, R) →ₗ[Rᵐᵒᵖ] Hom_R(P₁, R)`. -/
def dualHomMap {R P₁ P₀ : Type} [Ring R]
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
    (f : P₁ →ₗ[R] P₀) : (P₀ →ₗ[R] R) →ₗ[Rᵐᵒᵖ] (P₁ →ₗ[R] R) where
  toFun φ := φ.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Auslander-Bridger transpose `Tr_R(Z) = coker(Hom_R(f, R))` as a right `R`-module. -/
def IsTranspose (R Z : Type) [Ring R] [AddCommGroup Z] [Module R Z]
    (T : Type) [AddCommGroup T] [Module Rᵐᵒᵖ T] : Prop :=
  ∃ (P₁ P₀ : Type) (_ : AddCommGroup P₁) (_ : Module R P₁)
    (_ : AddCommGroup P₀) (_ : Module R P₀)
    (f : P₁ →ₗ[R] P₀) (p : P₀ →ₗ[R] Z),
    IsMinimalProjPresentation f p ∧
      Nonempty (T ≃ₗ[Rᵐᵒᵖ] ((P₁ →ₗ[R] R) ⧸ LinearMap.range (dualHomMap f)))

/-- Auslander-Bridger transpose `Tr_{Rᵒᵖ}(Z)` of a right `R`-module as a left `R`-module. -/
def IsOpTranspose (R Z : Type) [Ring R] [AddCommGroup Z] [Module Rᵐᵒᵖ Z]
    (Y : Type) [AddCommGroup Y] [Module R Y] : Prop :=
  ∃ (Q₁ Q₀ : Type) (_ : AddCommGroup Q₁) (_ : Module Rᵐᵒᵖ Q₁)
    (_ : AddCommGroup Q₀) (_ : Module Rᵐᵒᵖ Q₀)
    (g : Q₁ →ₗ[Rᵐᵒᵖ] Q₀) (q : Q₀ →ₗ[Rᵐᵒᵖ] Z),
    IsMinimalProjPresentation g q ∧
      ∃ e : Y ≃+ ((Q₁ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) ⧸ LinearMap.range (dualHomMap g)),
        ∀ (r : R) (y : Y), e (r • y) = MulOpposite.op (MulOpposite.op r) • e y

/-- Higher Auslander-Reiten translate `τ_n(C) = D(Tr_A(Ω^{n-1}_A(C)))`. -/
def IsTauN (K A : Type) [Field K] [Ring A] [Algebra K A] (n : ℕ)
    (C : Type) [AddCommGroup C] [Module A C]
    (Y : Type) [AddCommGroup Y] [Module K Y] [Module A Y] : Prop :=
  ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module A Z)
    (T : Type) (_ : AddCommGroup T) (_ : Module K T) (_ : Module Aᵐᵒᵖ T),
    IsMinimalSyzygy A (n - 1) C Z ∧
      IsTranspose A Z T ∧
      (∀ (r : K) (t : T), r • t = MulOpposite.op (algebraMap K A r) • t) ∧
      IsKLinearDualLeft K A T Y

/-- Inverse higher Auslander-Reiten translate `τ_n⁻(C) = Tr_{Aᵒᵖ}(Ω^{n-1}_{Aᵒᵖ}(D(C)))`. -/
def IsTauNInv (K A : Type) [Field K] [Ring A] [Algebra K A] (n : ℕ)
    (C : Type) [AddCommGroup C] [Module K C] [Module A C]
    (Y : Type) [AddCommGroup Y] [Module A Y] : Prop :=
  ∃ (DC : Type) (_ : AddCommGroup DC) (_ : Module K DC) (_ : Module Aᵐᵒᵖ DC)
    (Z : Type) (_ : AddCommGroup Z) (_ : Module Aᵐᵒᵖ Z),
    (∀ (r : K) (x : DC), r • x = MulOpposite.op (algebraMap K A r) • x) ∧
      IsKLinearDualRight K A C DC ∧
      IsMinimalSyzygy Aᵐᵒᵖ (n - 1) DC Z ∧
      IsOpTranspose A Z Y

/-- Vanishing of `Ext^i_R(X, Y)` via projective presentations and dimension shifting. -/
def ExtVanishes (R : Type) [Ring R] :
    ℕ → ∀ (X : Type) [AddCommGroup X] [Module R X]
      (Y : Type) [AddCommGroup Y] [Module R Y], Prop
  | 0, X, _, _, Y, _, _ => Subsingleton (X →ₗ[R] Y)
  | 1, X, _, _, Y, _, _ =>
      ∀ (P : Type) [AddCommGroup P] [Module R P], Module.Projective R P →
        ∀ (p : P →ₗ[R] X), Function.Surjective p →
          ∀ g : LinearMap.ker p →ₗ[R] Y,
            ∃ h : P →ₗ[R] Y, h.comp (LinearMap.ker p).subtype = g
  | i + 2, X, _, _, Y, _, _ =>
      ∀ (P : Type) [AddCommGroup P] [Module R P], Module.Projective R P →
        ∀ (p : P →ₗ[R] X), Function.Surjective p →
          ExtVanishes R (i + 1) (LinearMap.ker p) Y

/-- An `n`-precluster tilting module `M` (for `n ≥ 1`) in the sense of Iyama-Solberg
(Adv. Math. 326 (2018), 200-240, Definition 3.2). -/
def IsPreclusterTilting (K A : Type) [Field K] [Ring A] [Algebra K A] (n : ℕ)
    (M : Type) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] : Prop :=
  1 ≤ n ∧
    IsGeneratorCogenerator A M ∧
    (∀ (C : Type) [AddCommGroup C] [Module A C],
      InAdd A M C →
        (∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module K Y) (_ : Module A Y),
          IsTauN K A n C Y ∧ InAdd A M Y) ∧
        (∀ (Y : Type) [AddCommGroup Y] [Module K Y] [Module A Y],
          IsTauN K A n C Y → InAdd A M Y)) ∧
    (∀ (C : Type) [AddCommGroup C] [Module K C] [Module A C] [IsScalarTower K A C],
      InAdd A M C →
        (∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module A Y),
          IsTauNInv K A n C Y ∧ InAdd A M Y) ∧
        (∀ (Y : Type) [AddCommGroup Y] [Module A Y],
          IsTauNInv K A n C Y → InAdd A M Y)) ∧
    (∀ i : ℕ, 0 < i → i < n →
      ∀ (C₁ C₂ : Type) [AddCommGroup C₁] [Module A C₁]
        [AddCommGroup C₂] [Module A C₂],
        InAdd A M C₁ → InAdd A M C₂ → ExtVanishes A i C₁ C₂) ∧
    IsFunctoriallyFiniteAdd A M

/-- A left `R`-module `N` has projective dimension at most `d`. -/
def HasProjDimLE (R : Type) [Ring R] :
    ℕ → ∀ (N : Type) [AddCommGroup N] [Module R N], Prop
  | 0, N, _, _ => Module.Projective R N
  | d + 1, N, _, _ =>
      ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P) (p : P →ₗ[R] N),
        Module.Projective R P ∧ Function.Surjective p ∧
          HasProjDimLE R d (LinearMap.ker p)

/-- A ring `R` has finite left global dimension if all left `R`-modules have projective
dimension bounded by a common natural number `d`. -/
def HasFiniteGlobalDim (R : Type) [Ring R] : Prop :=
  ∃ d : ℕ, ∀ (N : Type) [AddCommGroup N] [Module R N], HasProjDimLE R d N

/-- Question 1: Does `End_A(M)` have finite global dimension for every acyclic quiver
algebra `A` and every generator-cogenerator `M`? -/
def Question1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Type) [Ring A] [Algebra K A],
    IsAcyclicQuiverAlgebra K A →
    ∀ (M : Type) [AddCommGroup M] [Module A M],
      IsGeneratorCogenerator A M →
      HasFiniteGlobalDim (Module.End A M)

/-- Question 2: Does `End_A(A ⊕ D(A))` have finite global dimension for every acyclic
quiver algebra `A`? -/
def Question2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Type) [Ring A] [Algebra K A],
    IsAcyclicQuiverAlgebra K A →
    ∀ (DA : Type) [AddCommGroup DA] [Module K DA] [Module A DA],
      IsKLinearDualLeft K A A DA →
      HasFiniteGlobalDim (Module.End A (A × DA))

/-- Question 3: Does `End_A(M)` have finite global dimension for every acyclic quiver
algebra `A` and every `n`-precluster tilting module `M`? -/
def Question3 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Type) [Ring A] [Algebra K A],
    IsAcyclicQuiverAlgebra K A →
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module K M] [Module A M]
      [IsScalarTower K A M],
      IsPreclusterTilting K A n M →
      HasFiniteGlobalDim (Module.End A M)

/-- Do any of the three global-dimension finiteness assertions hold in general for the
endomorphism ring `End_A(M)` of a generator-cogenerator over an acyclic quiver algebra? -/
theorem main : Question1 ∨ Question2 ∨ Question3 := by
  sorry

end OMA.S_mo_334852
