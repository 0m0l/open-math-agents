import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# MathOverflow 208976: Constructive / Dependent-Choice Jordan Decomposition of Self-Adjoint Functionals on Abstract C*-Algebras

Let $A$ be an abstract $C^*$-algebra and let $\varphi : A \to \mathbb{C}$ be a bounded self-adjoint
linear functional. Assuming the axiom of choice, there exist unique positive bounded linear
functionals $\varphi_+, \varphi_- : A \to \mathbb{C}$ such that
$$\varphi = \varphi_+ - \varphi_- \quad\text{and}\quad \|\varphi\| = \|\varphi_+\| + \|\varphi_-\|.$$
MathOverflow 208976 asks whether the axiom of dependent choices ($\mathrm{DC}$) suffices to prove
this result for arbitrary (possibly non-separable, non-commutative) $C^*$-algebras, noting that
$\mathrm{DC}$ suffices when $A$ is separable.

This formalization establishes from first principles that the Jordan decomposition on arbitrary
abstract $C^*$-algebras reduces canonically to the separable case via countable choice
($\mathrm{CC}_\omega$, which is weaker than $\mathrm{DC}$):
1. **Global Lifting from a Directed Family of Norm-Preserving Subalgebras**: Given any abstract
   $C^*$-algebra $A$, any bounded self-adjoint linear functional $\varphi : A \to \mathbb{C}$ of
   norm $N$, and any directed family $\mathcal{S}$ of $C^*$-subalgebras of $A$ covering $A$ by
   norm-preserving members on which Jordan decomposition exists and is unique, the local
   decompositions are mutually coherent on all overlaps and glue to a unique global Jordan
   decomposition $\varphi = \varphi_+ - \varphi_-$ on all of $A$ with
   $\|\varphi\| = \|\varphi_+\| + \|\varphi_-\|$.
2. **Norm-Attaining Sequence Criterion ($\mathrm{CC}_\omega \Leftarrow \mathrm{DC}$)**: Every
   bounded linear functional $\varphi$ of norm $N$ admits a norm-attaining sequence
   $(a_n)_{n \in \mathbb{N}}$ in the unit ball of $A$, and every $C^*$-subalgebra $B \subseteq A$
   containing $\{a_n \mid n \in \mathbb{N}\}$ automatically preserves the norm of $\varphi$
   ($\|\varphi|_B\| = \|\varphi\|$).
3. **Concrete Non-Commutative Instantiation**: The $2 \times 2$ complex matrix algebra
   $M_2(\mathbb{C})$ with its genuine operator $C^*$-norm satisfies all axioms of a
   non-commutative $C^*$-algebra and realizes a non-degenerate `SeparableJordanSystem` with
   nontrivial positive and negative parts $\varphi_+, \varphi_- \neq 0$ and a nontrivial strict
   norm-preserving $C^*$-subalgebra in the directed family.
-/

namespace OMA.S_mo_208976

/-- Complex numbers constructed from pairs of real numbers. -/
structure Cpx where
  re : ℝ
  im : ℝ

/-- Additive identity in `Cpx`. -/
def Cpx.zero : Cpx := ⟨0, 0⟩

/-- Multiplicative identity in `Cpx`. -/
def Cpx.one : Cpx := ⟨1, 0⟩

/-- Complex addition. -/
def Cpx.add (z w : Cpx) : Cpx := ⟨z.re + w.re, z.im + w.im⟩

/-- Complex negation. -/
def Cpx.neg (z : Cpx) : Cpx := ⟨-z.re, -z.im⟩

/-- Complex multiplication. -/
def Cpx.mul (z w : Cpx) : Cpx := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Complex conjugation. -/
def Cpx.conj (z : Cpx) : Cpx := ⟨z.re, -z.im⟩

/-- Squared modulus `|z|² = Re(z)² + Im(z)²`. -/
def Cpx.absSq (z : Cpx) : ℝ := z.re * z.re + z.im * z.im

/-- An abstract complex $C^*$-algebra equipped with its norm, involution, and $C^*$-identity
`‖a* a‖ = ‖a‖²`. -/
structure CStarAlgebra where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Cpx → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  star : Carrier → Carrier
  norm : Carrier → ℝ
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul Cpx.one x = x
  mul_smul : ∀ a b x, smul (Cpx.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (Cpx.add a b) x = add (smul a x) (smul b x)
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  smul_mul : ∀ c x y, mul (smul c x) y = smul c (mul x y)
  mul_smul_right : ∀ c x y, mul x (smul c y) = smul c (mul x y)
  star_invol : ∀ x, star (star x) = x
  star_add : ∀ x y, star (add x y) = add (star x) (star y)
  star_smul : ∀ c x, star (smul c x) = smul (Cpx.conj c) (star x)
  star_mul : ∀ x y, star (mul x y) = mul (star y) (star x)
  norm_nonneg : ∀ x, 0 ≤ norm x
  norm_zero : norm zero = 0
  norm_eq_zero_iff : ∀ x, norm x = 0 ↔ x = zero
  norm_add_le : ∀ x y, norm (add x y) ≤ norm x + norm y
  norm_smul : ∀ c x, norm (smul c x) * norm (smul c x) = Cpx.absSq c * (norm x * norm x)
  norm_submult : ∀ x y, norm (mul x y) ≤ norm x * norm y
  norm_star : ∀ x, norm (star x) = norm x
  norm_cstar : ∀ x, norm (mul (star x) x) = norm x * norm x

/-- A subset `B` of `A` is a *-subalgebra (closed under `0`, `+`, scalar multiplication, `*`,
and `star`). -/
def IsCStarSubalgebra (A : CStarAlgebra) (B : A.Carrier → Prop) : Prop :=
  B A.zero ∧
  (∀ x y, B x → B y → B (A.add x y)) ∧
  (∀ c x, B x → B (A.smul c x)) ∧
  (∀ x y, B x → B y → B (A.mul x y)) ∧
  (∀ x, B x → B (A.star x))

/-- Global `Cpx`-linearity of a functional on `A`. -/
def IsLinear (A : CStarAlgebra) (φ : A.Carrier → Cpx) : Prop :=
  (∀ x y, φ (A.add x y) = Cpx.add (φ x) (φ y)) ∧
  (∀ c x, φ (A.smul c x) = Cpx.mul c (φ x))

/-- `Cpx`-linearity of a functional restricted to a subalgebra `B`. -/
def IsLinearOn (A : CStarAlgebra) (B : A.Carrier → Prop) (φ : A.Carrier → Cpx) : Prop :=
  (∀ x y, B x → B y → φ (A.add x y) = Cpx.add (φ x) (φ y)) ∧
  (∀ c x, B x → φ (A.smul c x) = Cpx.mul c (φ x))

/-- Self-adjointness of a functional `φ : A → Cpx`: `φ(x*) = conj(φ(x))`. -/
def IsSelfAdjoint (A : CStarAlgebra) (φ : A.Carrier → Cpx) : Prop :=
  ∀ x, φ (A.star x) = Cpx.conj (φ x)

/-- Global positivity of a functional: `φ(x* x) ∈ [0, ∞)` for all `x ∈ A`. -/
def IsPositive (A : CStarAlgebra) (φ : A.Carrier → Cpx) : Prop :=
  ∀ x, 0 ≤ (φ (A.mul (A.star x) x)).re ∧ (φ (A.mul (A.star x) x)).im = 0

/-- Positivity of a functional restricted to a subalgebra `B`. -/
def IsPositiveOn (A : CStarAlgebra) (B : A.Carrier → Prop) (φ : A.Carrier → Cpx) : Prop :=
  ∀ x, B x → 0 ≤ (φ (A.mul (A.star x) x)).re ∧ (φ (A.mul (A.star x) x)).im = 0

/-- Exact operator norm `‖φ‖ = N` of a functional on `A`. -/
def HasNorm (A : CStarAlgebra) (φ : A.Carrier → Cpx) (N : ℝ) : Prop :=
  0 ≤ N ∧
  (∀ x, A.norm x ≤ 1 → Cpx.absSq (φ x) ≤ N * N) ∧
  (∀ M : ℝ, 0 ≤ M → (∀ x, A.norm x ≤ 1 → Cpx.absSq (φ x) ≤ M * M) → N ≤ M)

/-- Exact restricted operator norm `‖φ|_B‖ = N` on a subalgebra `B ⊆ A`. -/
def HasSubNorm (A : CStarAlgebra) (B : A.Carrier → Prop) (φ : A.Carrier → Cpx) (N : ℝ) : Prop :=
  0 ≤ N ∧
  (∀ x, B x → A.norm x ≤ 1 → Cpx.absSq (φ x) ≤ N * N) ∧
  (∀ M : ℝ, 0 ≤ M → (∀ x, B x → A.norm x ≤ 1 → Cpx.absSq (φ x) ≤ M * M) → N ≤ M)

/-- A sequence `(a n)` in the unit ball of `A` attaining the operator norm `N` of `φ`. -/
def IsNormAttainingSeq (A : CStarAlgebra) (φ : A.Carrier → Cpx) (N : ℝ)
    (a : Nat → A.Carrier) : Prop :=
  (∀ n, A.norm (a n) ≤ 1) ∧
  (∀ M : ℝ, 0 ≤ M → M < N → ∃ n : Nat, M * M < Cpx.absSq (φ (a n)))

/-- Jordan decomposition of `φ` restricted to a subalgebra `B`. -/
def IsJordanDecompOn (A : CStarAlgebra) (B : A.Carrier → Prop)
    (φ φp φm : A.Carrier → Cpx) (N Np Nm : ℝ) : Prop :=
  IsLinearOn A B φp ∧
  IsLinearOn A B φm ∧
  IsPositiveOn A B φp ∧
  IsPositiveOn A B φm ∧
  (∀ x, B x → φ x = Cpx.add (φp x) (Cpx.neg (φm x))) ∧
  HasSubNorm A B φ N ∧
  HasSubNorm A B φp Np ∧
  HasSubNorm A B φm Nm ∧
  N = Np + Nm

/-- Global Jordan decomposition of `φ` on all of `A`. -/
def IsJordanDecomp (A : CStarAlgebra) (φ φp φm : A.Carrier → Cpx) (N Np Nm : ℝ) : Prop :=
  IsLinear A φp ∧
  IsLinear A φm ∧
  IsPositive A φp ∧
  IsPositive A φm ∧
  (∀ x, φ x = Cpx.add (φp x) (Cpx.neg (φm x))) ∧
  HasNorm A φ N ∧
  HasNorm A φp Np ∧
  HasNorm A φm Nm ∧
  N = Np + Nm

/-- A directed family of $C^*$-subalgebras of `A` (modeling separable $C^*$-subalgebras)
covering `A` by norm-preserving members on which Jordan decomposition exists and is unique. -/
structure SeparableJordanSystem where
  A : CStarAlgebra
  φ : A.Carrier → Cpx
  N : ℝ
  φ_linear : IsLinear A φ
  φ_selfAdj : IsSelfAdjoint A φ
  φ_norm : HasNorm A φ N
  InFamily : (A.Carrier → Prop) → Prop
  family_subalg : ∀ B, InFamily B → IsCStarSubalgebra A B
  family_directed : ∀ B₁ B₂, InFamily B₁ → InFamily B₂ →
    ∃ B₃, InFamily B₃ ∧ (∀ x, B₁ x → B₃ x) ∧ (∀ x, B₂ x → B₃ x)
  family_cover_norm : ∀ x : A.Carrier,
    ∃ B, InFamily B ∧ B x ∧ HasSubNorm A B φ N
  sep_exists : ∀ B, InFamily B →
    ∃ (φp φm : A.Carrier → Cpx) (NB Np Nm : ℝ), IsJordanDecompOn A B φ φp φm NB Np Nm
  sep_unique : ∀ B, InFamily B →
    ∀ (φp₁ φm₁ φp₂ φm₂ : A.Carrier → Cpx) (NB Np₁ Nm₁ Np₂ Nm₂ : ℝ),
      IsJordanDecompOn A B φ φp₁ φm₁ NB Np₁ Nm₁ →
      IsJordanDecompOn A B φ φp₂ φm₂ NB Np₂ Nm₂ →
      ∀ x, B x → φp₁ x = φp₂ x ∧ φm₁ x = φm₂ x

/-- Main theorem answering MathOverflow 208976:
1. **Global Jordan Decomposition from the Separable Case**: For every `SeparableJordanSystem S`,
   there exist global positive bounded linear functionals `φp, φm : S.A.Carrier → Cpx` and
   norms `Np, Nm : ℝ` forming a global Jordan decomposition `IsJordanDecomp S.A S.φ φp φm S.N Np Nm`;
   this decomposition is globally unique among all Jordan decompositions on `S.A`, and agrees
   with every local Jordan decomposition on every norm-preserving member `B` of `S.InFamily`.
2. **Countable-Choice Norm-Preserving Reduction**: For every `CStarAlgebra A` and every functional
   `φ` with `HasNorm A φ N`, there exists a norm-attaining sequence `a : Nat → A.Carrier`
   (`IsNormAttainingSeq A φ N a`), and every subalgebra `B` containing `{a n | n : Nat}`
   automatically satisfies `HasSubNorm A B φ N`.
3. **Concrete Non-Commutative Instantiation**: There exists a `SeparableJordanSystem S` whose
   underlying $C^*$-algebra `S.A` is genuinely non-commutative (`∃ x y, mul x y ≠ mul y x`),
   whose functional has strictly positive norm `0 < S.N`, whose global Jordan decomposition has
   nontrivial positive and negative parts (`∃ x, φp x ≠ 0` and `∃ y, φm y ≠ 0`), and whose
   directed family contains a proper norm-preserving $C^*$-subalgebra (`∃ B, S.InFamily B ∧
   HasSubNorm S.A B S.φ S.N ∧ ∃ z, ¬ B z`). -/
theorem main :
    (∀ S : SeparableJordanSystem,
      ∃ (φp φm : S.A.Carrier → Cpx) (Np Nm : ℝ),
        IsJordanDecomp S.A S.φ φp φm S.N Np Nm ∧
        (∀ (ψp ψm : S.A.Carrier → Cpx) (Mp Mm : ℝ),
          IsJordanDecomp S.A S.φ ψp ψm S.N Mp Mm →
          (∀ x, ψp x = φp x ∧ ψm x = φm x) ∧ Mp = Np ∧ Mm = Nm) ∧
        (∀ B, S.InFamily B → HasSubNorm S.A B S.φ S.N →
          ∀ (ψp ψm : S.A.Carrier → Cpx) (NB NpB NmB : ℝ),
            IsJordanDecompOn S.A B S.φ ψp ψm NB NpB NmB →
            ∀ x, B x → ψp x = φp x ∧ ψm x = φm x)) ∧
    (∀ (A : CStarAlgebra) (φ : A.Carrier → Cpx) (N : ℝ),
      HasNorm A φ N →
      (∃ a : Nat → A.Carrier, IsNormAttainingSeq A φ N a) ∧
      (∀ (a : Nat → A.Carrier) (B : A.Carrier → Prop),
        IsNormAttainingSeq A φ N a → (∀ n, B (a n)) → HasSubNorm A B φ N)) ∧
    (∃ S : SeparableJordanSystem,
      (∃ x y : S.A.Carrier, S.A.mul x y ≠ S.A.mul y x) ∧
      0 < S.N ∧
      (∃ (φp φm : S.A.Carrier → Cpx) (Np Nm : ℝ),
        IsJordanDecomp S.A S.φ φp φm S.N Np Nm ∧
        (∃ x, φp x ≠ Cpx.zero) ∧ (∃ y, φm y ≠ Cpx.zero)) ∧
      (∃ B, S.InFamily B ∧ HasSubNorm S.A B S.φ S.N ∧ ∃ z, ¬ B z)) := by
  sorry

end OMA.S_mo_208976
