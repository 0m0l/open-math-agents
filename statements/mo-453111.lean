import Mathlib

/-!
# Does the pentagon axiom force the associativity constraint to be a natural isomorphism?

Source: https://mathoverflow.net/questions/453111
Credit: @myonlinecode1988

The question (Sebastien Palcoux, 2023): take a fusion ring and the system of polynomial
equations induced by the pentagon axiom of a fusion category. A solution encodes a family
`a_{X,Y,Z} : (X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)` satisfying, for all `X, Y, Z, T`,
`a_{X,Y,Z⊗T} ∘ a_{X⊗Y,Z,T} = (id_X ⊗ a_{Y,Z,T}) ∘ a_{X,Y⊗Z,T} ∘ (a_{X,Y,Z} ⊗ id_T)`.
Quoted from the source: Question: Does the pentagon equations force every `a_{X,Y,Z}` to be
an isomorphism? Assumption: [...] let us consider a simplified unit axiom by assuming that if
`1 ∈ {X,Y,Z}` then `a_{X,Y,Z} = id`.
The asker proves the pointed case. There are no answers. In the comments the asker
reformulates the question as whether a strictly-skew-fusion category exists.

This is an open yes/no question; `main` states the affirmative answer. A proof or a
disproof of `main` settles the question.

## Encoding (standard skeletal F-symbols with multiplicities, over `ℂ`)

* `FusionRing ι`: a fusion ring (EGNO, Def. 3.1.3 and 3.1.7) with basis `ι`, structure
  constants `N i j k` (the coefficient of `b_k` in `b_i b_j`), unit basis element `one`
  and duality involution `dual` (an anti-involution, with `N i j one = δ_{j, dual i}`).
* The space `Hom(k, i ⊗ j)` has a fixed basis indexed by `Fin (N i j k)`.
  The space `Hom(l, (i ⊗ j) ⊗ k)` has the basis of left fusion trees `LeftTree R i j k l`:
  pairs of an intermediate simple `m` and labels in `Fin (N i j m) × Fin (N m k l)`.
  The space `Hom(l, i ⊗ (j ⊗ k))` has the basis of right fusion trees `RightTree R i j k l`:
  an intermediate `n` and labels in `Fin (N j k n) × Fin (N i n l)`.
* By semisimplicity and naturality, the constraint `a` is the same as the family of matrices
  `F i j k l` of the maps `Hom(l, (i ⊗ j) ⊗ k) → Hom(l, i ⊗ (j ⊗ k))`, `f ↦ a_{i,j,k} ∘ f`,
  for simple `i, j, k, l`. The entry `F i j k l y x` is the coefficient of the tree `y`
  in the image of the tree `x`.
* `IsUnitNormalized`: the simplified unit axiom (`a_{X,Y,Z} = id` if one of them is `1`),
  where `1 ⊗ X = X = X ⊗ 1` (strict unit). For example, if `i = one` then a left tree is
  `(j, _, μ)` with `μ : Fin (N j k l)` and a right tree is `(l, ν, _)` with
  `ν : Fin (N j k l)`, and the identity sends `μ` to `ν = μ`.
* `Pentagon`: the pentagon identity above, evaluated on `Hom(l, ((i ⊗ j) ⊗ k) ⊗ h)` in tree
  coordinates. It is the standard pentagon equation with multiplicities. The left tree
  `((i j)_m k)_p h → l` has labels `μ1 μ2 μ3` and the right tree `i (j (k h)_q)_s → l` has
  labels `ν1 ν2 ν3`. The left-hand side is `a_{i,j,k⊗h} ∘ a_{i⊗j,k,h}`, which passes through
  `(i j)_m (k h)_q → l`. The right-hand side is
  `(id ⊗ a_{j,k,h}) ∘ a_{i,j⊗k,h} ∘ (a_{i,j,k} ⊗ id)`, which passes through
  `((i (j k)_n)_p h) → l` and `(i ((j k)_n h)_s) → l`.
* Conclusion: every `a_{X,Y,Z}` is an isomorphism. By semisimplicity this is the same as
  every matrix `F i j k l` being invertible, for all simple `i j k l`. (`LeftTree` and
  `RightTree` have the same cardinality by associativity of the fusion ring.)

No other condition (invertibility, hexagon, unitarity) is imposed on the solution.
-/

namespace OMA.S_mo_453111

/-- A fusion ring with basis indexed by the finite type `ι` (EGNO, Definitions 3.1.3 and 3.1.7):
a unital based ring of finite rank. `N i j k` is the coefficient of `b k` in `b i * b j`. -/
structure FusionRing (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- structure constants: `b i * b j = ∑ k, N i j k • b k` -/
  N : ι → ι → ι → ℕ
  /-- the basis element equal to the unit `1` -/
  one : ι
  /-- the duality involution `i ↦ i*` -/
  dual : ι → ι
  one_mul : ∀ i k, N one i k = if i = k then 1 else 0
  mul_one : ∀ i k, N i one k = if i = k then 1 else 0
  assoc : ∀ i j k l, ∑ m, N i j m * N m k l = ∑ n, N j k n * N i n l
  dual_dual : ∀ i, dual (dual i) = i
  /-- `τ(b i * b j) = δ_{j, i*}`, where `τ` is the coefficient of `1` -/
  N_one : ∀ i j, N i j one = if j = dual i then 1 else 0
  /-- `*` is an anti-automorphism: `(b i * b j)* = b j* * b i*` -/
  N_dual : ∀ i j k, N i j k = N (dual j) (dual i) (dual k)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Basis of `Hom(l, (i ⊗ j) ⊗ k)`: an intermediate simple `m`, a basis vector of
`Hom(m, i ⊗ j)` and a basis vector of `Hom(l, m ⊗ k)`. -/
abbrev LeftTree (R : FusionRing ι) (i j k l : ι) : Type :=
  Σ m : ι, Fin (R.N i j m) × Fin (R.N m k l)

/-- Basis of `Hom(l, i ⊗ (j ⊗ k))`: an intermediate simple `n`, a basis vector of
`Hom(n, j ⊗ k)` and a basis vector of `Hom(l, i ⊗ n)`. -/
abbrev RightTree (R : FusionRing ι) (i j k l : ι) : Type :=
  Σ n : ι, Fin (R.N j k n) × Fin (R.N i n l)

/-- A candidate associativity constraint in skeletal form: for simple `i j k l`, the matrix of
`Hom(l, (i ⊗ j) ⊗ k) → Hom(l, i ⊗ (j ⊗ k))`, `f ↦ a_{i,j,k} ∘ f`. The entry `F i j k l y x`
is the coefficient of the right tree `y` in the image of the left tree `x`. -/
abbrev FSymbols (R : FusionRing ι) (K : Type) : Type :=
  ∀ i j k l : ι, Matrix (RightTree R i j k l) (LeftTree R i j k l) K

/-- The simplified unit axiom of the question: `a_{X,Y,Z} = id` whenever `1 ∈ {X, Y, Z}`
(strict unit, so `1 ⊗ X = X = X ⊗ 1`), written in tree coordinates. -/
def IsUnitNormalized {R : FusionRing ι} {K : Type} [Zero K] [One K] (F : FSymbols R K) :
    Prop :=
  (∀ (j k l : ι) (x : LeftTree R R.one j k l) (y : RightTree R R.one j k l),
      F R.one j k l y x =
        if x.1 = j ∧ y.1 = l ∧ (y.2.1 : ℕ) = (x.2.2 : ℕ) then 1 else 0) ∧
  (∀ (i k l : ι) (x : LeftTree R i R.one k l) (y : RightTree R i R.one k l),
      F i R.one k l y x =
        if x.1 = i ∧ y.1 = k ∧ (y.2.2 : ℕ) = (x.2.2 : ℕ) then 1 else 0) ∧
  (∀ (i j l : ι) (x : LeftTree R i j R.one l) (y : RightTree R i j R.one l),
      F i j R.one l y x =
        if x.1 = l ∧ y.1 = j ∧ (y.2.2 : ℕ) = (x.2.1 : ℕ) then 1 else 0)

/-- The pentagon equations with multiplicities:
`a_{i,j,k⊗h} ∘ a_{i⊗j,k,h} = (id_i ⊗ a_{j,k,h}) ∘ a_{i,j⊗k,h} ∘ (a_{i,j,k} ⊗ id_h)`,
evaluated on `Hom(l, ((i ⊗ j) ⊗ k) ⊗ h)`. It sends the tree `((i j)_m k)_p h → l` with labels
`μ1 : Hom(m, i ⊗ j)`, `μ2 : Hom(p, m ⊗ k)`, `μ3 : Hom(l, p ⊗ h)`, and compares coefficients on
the tree `i (j (k h)_q)_s → l` with labels `ν1 : Hom(q, k ⊗ h)`, `ν2 : Hom(s, j ⊗ q)`,
`ν3 : Hom(l, i ⊗ s)`. -/
def Pentagon {R : FusionRing ι} {K : Type} [CommRing K] (F : FSymbols R K) : Prop :=
  ∀ (i j k h l m p q s : ι)
    (μ1 : Fin (R.N i j m)) (μ2 : Fin (R.N m k p)) (μ3 : Fin (R.N p h l))
    (ν1 : Fin (R.N k h q)) (ν2 : Fin (R.N j q s)) (ν3 : Fin (R.N i s l)),
    ∑ γ : Fin (R.N m q l),
        F i j q l ⟨s, ν2, ν3⟩ ⟨m, μ1, γ⟩ * F m k h l ⟨q, ν1, γ⟩ ⟨p, μ2, μ3⟩ =
      ∑ n : ι, ∑ ρ1 : Fin (R.N j k n), ∑ ρ2 : Fin (R.N i n p), ∑ σ : Fin (R.N n h s),
        F j k h s ⟨q, ν1, ν2⟩ ⟨n, ρ1, σ⟩ * F i n h l ⟨s, σ, ν3⟩ ⟨p, ρ2, μ3⟩ *
          F i j k p ⟨n, ρ1, ρ2⟩ ⟨m, μ1, μ2⟩

/-- Open question (MathOverflow 453111), stated in its affirmative form: for every fusion ring,
every solution over `ℂ` of the pentagon equations that satisfies the simplified unit axiom
has every `a_{X,Y,Z}` an isomorphism, i.e. every matrix `F i j k l` is invertible. -/
theorem main :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : FusionRing ι) (F : FSymbols R ℂ),
      IsUnitNormalized F → Pentagon F →
        ∀ i j k l : ι, ∃ G : Matrix (LeftTree R i j k l) (RightTree R i j k l) ℂ,
          F i j k l * G = 1 ∧ G * F i j k l = 1 := by
  sorry

end OMA.S_mo_453111
