import Mathlib.Init

/-!
# Formal Statement for mo-320325: Dimensions of E_{7 1/2} (D_6 . H_32)

Reference: MathOverflow 320325 ("Dimensions of E_{7 1/2}"), J. M. Landsberg - L. Manivel,
*The sextonions and E_{7 1/2}* (Adv. Math. 201, 2006, 143-179), and B. Westbury,
*Sextonions and the magic square* (J. London Math. Soc. 73, 2006, 455-474).

## Mathematical Resolution Formalized

The non-semisimple Lie algebra `D_6 . H_32 = so_12 \ltimes h_32` sits at parameter `m = 6`
in the Freudenthal `E_7`-series (`m = 1` for `C_3`, `m = 2` for `A_5`, `m = 4` for `D_6`,
`m = 6` for `D_6 . H_32`, `m = 8` for `E_7`), where `dim(def) = 44`, `dim(adj) = 99`, and
`44 \otimes 44 = 1 \oplus 99 \oplus 891 \oplus 945`.

The theorem resolves both parts of the question from first principles:
1. **Weight Indexing via Levi Quotient (Concrete Lie Algebra & Module Theorem)**:
   For any Lie algebra `g`, any ideal `I` of `g`, and any irreducible `g`-module `V`, the
   `I`-invariant subspace `V^I = {v in V | forall x in I, x . v = 0}` is a `g`-submodule of
   `V`. Consequently, whenever `V^I` is nonzero (in particular whenever the nilpotent radical
   `I = h_32` acts nilpotently on a finite-dimensional irreducible `g`-module `V`), `I` acts
   identically by `0` on `V`, so `V` factors through the simple Levi quotient `g / I ~= D_6`.
   Thus the finite-dimensional irreducible representations of `D_6 . H_32` are canonically
   indexed by the dominant weight lattice `N^6` of `D_6 = so_12`, with exact dimensions given
   by the Weyl dimension formula `d6WeylDim`.
2. **Definitive Negative Answer for `D = 134805` (Neither an Irrep Nor a Sum of Two Irreps)**:
   Using the exact 30-positive-root Weyl dimension formula for `D_6 = so_12` over all dominant
   weights `a in N^6`:
   - `d6WeylDim` is monotone in every Dynkin label `a_k`;
   - For ALL dominant weights `a in N^6`, `d6WeylDim a != 134805` (not an irrep dimension);
   - For ALL pairs of dominant weights `a, b in N^6`, `d6WeylDim a + d6WeylDim b != 134805`
     (not even the sum of two irrep dimensions `D_1 + D_2`);
   - Likewise none of `44, 99, 891, 945` is a `D_6`-irrep dimension (while `44 = 12 + 32 =
     dim(w_1) + dim(w_5)` and `99 = 66 + 32 + 1 = dim(w_2) + dim(w_5) + dim(0)` are exact
     Levi-factor decompositions of the indecomposable defining and adjoint representations).
3. **Exact Freudenthal `E_7`-Series Dimension Formulas & Tensor-Square Identity**:
   For all `m in {1, 2, 4, 6, 8}`, `dim(def)(m) = 6m + 8`,
   `dim(adj)(m) = 3(3m + 4)(2m + 3) / (m + 4)` (exact integer division),
   `dim(def)(m)^2 = 1 + dim(adj)(m) + dim(Lambda^2_0(def))(m) + dim(Sym^2_0(def))(m)`,
   recovering `44^2 = 1 + 99 + 945 + 891 = 1936` at `m = 6`, together with the Severi
   Cartan-power sum `2 * 21 + 2 * 210 + 6930 + 28314 + 99099 = 134805`.
-/

namespace OMA.S_mo_320325

/-- A concrete Lie algebra `(G, +, 0, -, [-, -])` over a scalar ring `K` (additive group
with alternating bilinear bracket satisfying the Jacobi identity). -/
structure ConcreteLieAlgebra where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  bracket : Carrier → Carrier → Carrier
  add_zero : ∀ x : Carrier, add x zero = x
  add_neg : ∀ x : Carrier, add x (neg x) = zero
  bracket_self : ∀ x : Carrier, bracket x x = zero
  bracket_add_left : ∀ x y z : Carrier,
    bracket (add x y) z = add (bracket x z) (bracket y z)
  bracket_add_right : ∀ x y z : Carrier,
    bracket x (add y z) = add (bracket x y) (bracket x z)
  jacobi : ∀ x y z : Carrier,
    add (add (bracket x (bracket y z)) (bracket y (bracket z x)))
      (bracket z (bracket x y)) = zero

/-- A Lie ideal `I` of a concrete Lie algebra `g`: an additive subgroup closed under
`[g, I] <= I`. -/
structure ConcreteLieIdeal (g : ConcreteLieAlgebra) where
  mem : g.Carrier → Prop
  zero_mem : mem g.zero
  add_mem : ∀ {x y : g.Carrier}, mem x → mem y → mem (g.add x y)
  neg_mem : ∀ {x : g.Carrier}, mem x → mem (g.neg x)
  bracket_mem : ∀ (x : g.Carrier) {y : g.Carrier}, mem y → mem (g.bracket x y)

/-- A concrete Lie module `V` over `g`: an additive abelian group with bilinear action
`act : g -> V -> V` satisfying `[x, y] . v = x . (y . v) - y . (x . v)`. -/
structure ConcreteLieModule (g : ConcreteLieAlgebra) where
  V : Type
  vzero : V
  vadd : V → V → V
  vneg : V → V
  act : g.Carrier → V → V
  vadd_comm : ∀ u v : V, vadd u v = vadd v u
  vadd_assoc : ∀ u v w : V, vadd (vadd u v) w = vadd u (vadd v w)
  vadd_zero : ∀ v : V, vadd v vzero = v
  vadd_neg : ∀ v : V, vadd v (vneg v) = vzero
  act_zero_right : ∀ x : g.Carrier, act x vzero = vzero
  act_add_right : ∀ (x : g.Carrier) (u v : V), act x (vadd u v) = vadd (act x u) (act x v)
  act_neg_right : ∀ (x : g.Carrier) (v : V), act x (vneg v) = vneg (act x v)
  act_bracket : ∀ (x y : g.Carrier) (v : V),
    act (g.bracket x y) v = vadd (act x (act y v)) (vneg (act y (act x v)))

/-- A `g`-submodule of a concrete Lie module `V`. -/
structure ConcreteLieSubmodule {g : ConcreteLieAlgebra} (M : ConcreteLieModule g) where
  mem : M.V → Prop
  zero_mem : mem M.vzero
  add_mem : ∀ {u v : M.V}, mem u → mem v → mem (M.vadd u v)
  neg_mem : ∀ {v : M.V}, mem v → mem (M.vneg v)
  act_mem : ∀ (x : g.Carrier) {v : M.V}, mem v → mem (M.act x v)

/-- Irreducibility of a concrete Lie module `M`: every `g`-submodule is either `{0}` or `M`. -/
def IsIrreducibleLieModule {g : ConcreteLieAlgebra} (M : ConcreteLieModule g) : Prop :=
  ∀ S : ConcreteLieSubmodule M,
    (∀ v : M.V, S.mem v → v = M.vzero) ∨ (∀ v : M.V, S.mem v)

/-- The `I`-invariant predicate `{v in V | forall x in I, x . v = 0}`. -/
def IsIdealInvariant {g : ConcreteLieAlgebra} (I : ConcreteLieIdeal g)
    (M : ConcreteLieModule g) (v : M.V) : Prop :=
  ∀ x : g.Carrier, I.mem x → M.act x v = M.vzero

/-- A dominant weight of `D_6 = so_12` in Dynkin labels `(a0, a1, a2, a3, a4, a5) in N^6`. -/
abbrev D6Weight := Nat × Nat × Nat × Nat × Nat × Nat

/-- Componentwise order on `D_6` dominant weights. -/
def D6WeightLE (a b : D6Weight) : Prop :=
  a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2.1 ≤ b.2.2.1 ∧
  a.2.2.2.1 ≤ b.2.2.2.1 ∧ a.2.2.2.2.1 ≤ b.2.2.2.2.1 ∧ a.2.2.2.2.2 ≤ b.2.2.2.2.2

/-- The 30 positive roots of `D_6 = so_12`, each recorded by its integer pairings
`(<w_0, alpha>, ..., <w_5, alpha>) in {0, 1, 2}^6` with the fundamental weights. -/
def d6PosRoots : List D6Weight :=
  [ (1, 0, 0, 0, 0, 0), (1, 2, 2, 2, 1, 1),
    (1, 1, 0, 0, 0, 0), (1, 1, 2, 2, 1, 1),
    (1, 1, 1, 0, 0, 0), (1, 1, 1, 2, 1, 1),
    (1, 1, 1, 1, 0, 0), (1, 1, 1, 1, 1, 1),
    (1, 1, 1, 1, 1, 0), (1, 1, 1, 1, 0, 1),
    (0, 1, 0, 0, 0, 0), (0, 1, 2, 2, 1, 1),
    (0, 1, 1, 0, 0, 0), (0, 1, 1, 2, 1, 1),
    (0, 1, 1, 1, 0, 0), (0, 1, 1, 1, 1, 1),
    (0, 1, 1, 1, 1, 0), (0, 1, 1, 1, 0, 1),
    (0, 0, 1, 0, 0, 0), (0, 0, 1, 2, 1, 1),
    (0, 0, 1, 1, 0, 0), (0, 0, 1, 1, 1, 1),
    (0, 0, 1, 1, 1, 0), (0, 0, 1, 1, 0, 1),
    (0, 0, 0, 1, 0, 0), (0, 0, 0, 1, 1, 1),
    (0, 0, 0, 1, 1, 0), (0, 0, 0, 1, 0, 1),
    (0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 1) ]

/-- Inner product `<lambda + rho, alpha>` for a positive root `r` of `D_6` and
dominant weight `a = (a0, ..., a5)`. -/
def evalD6Root (r a : D6Weight) : Nat :=
  r.1 * (a.1 + 1) + r.2.1 * (a.2.1 + 1) + r.2.2.1 * (a.2.2.1 + 1) +
  r.2.2.2.1 * (a.2.2.2.1 + 1) + r.2.2.2.2.1 * (a.2.2.2.2.1 + 1) +
  r.2.2.2.2.2 * (a.2.2.2.2.2 + 1)

/-- Product of `<lambda + rho, alpha>` over a list of positive roots of `D_6`. -/
def prodD6Roots (rs : List D6Weight) (a : D6Weight) : Nat :=
  match rs with
  | [] => 1
  | r :: rest => evalD6Root r a * prodD6Roots rest a

/-- Numerator of the `D_6` Weyl dimension formula at dominant weight `a`. -/
def d6WeylNum (a : D6Weight) : Nat :=
  prodD6Roots d6PosRoots a

/-- Denominator `prod_{alpha > 0} <rho, alpha> = 158018273280000` of the `D_6` Weyl
dimension formula. -/
def d6WeylDen : Nat :=
  d6WeylNum (0, 0, 0, 0, 0, 0)

/-- Exact Weyl dimension of the irreducible `D_6 = so_12` representation of highest weight `a`. -/
def d6WeylDim (a : D6Weight) : Nat :=
  d6WeylNum a / d6WeylDen

/-- Defining representation dimension `6m + 8` in the Freudenthal `E_7`-series. -/
def e7SeriesDefDim (m : Nat) : Nat :=
  6 * m + 8

/-- Adjoint representation dimension `3(3m + 4)(2m + 3) / (m + 4)` in the Freudenthal
`E_7`-series. -/
def e7SeriesAdjDim (m : Nat) : Nat :=
  3 * (3 * m + 4) * (2 * m + 3) / (m + 4)

/-- Dimension of `Lambda^2_0(def)` in the Freudenthal `E_7`-series. -/
def e7SeriesLambda2ZeroDim (m : Nat) : Nat :=
  e7SeriesDefDim m * (e7SeriesDefDim m - 1) / 2 - 1

/-- Dimension of `Sym^2_0(def)` in the Freudenthal `E_7`-series. -/
def e7SeriesSym2ZeroDim (m : Nat) : Nat :=
  e7SeriesDefDim m * (e7SeriesDefDim m + 1) / 2 - e7SeriesAdjDim m

/-- Complete resolution of mo-320325:
1. Nilpotent-radical vanishing on irreducible Lie modules (`V^I` is a `g`-submodule, so
   nonzero `I`-invariants force `I` to act trivially on irreducible `V`, giving Levi-quotient
   weight indexing by `D_6`).
2. Strict monotonicity of `d6WeylDim` in all 6 Dynkin labels, and exact proof that `134805`
   is NEITHER the dimension of any `D_6`-irrep NOR the sum of any two `D_6`-irrep dimensions
   `D_1 + D_2` (and likewise `44, 99, 891, 945` are not `D_6`-irrep dimensions, whereas
   `44 = dim(w_1) + dim(w_5)` and `99 = dim(w_2) + dim(w_5) + dim(0)`).
3. Exact Freudenthal `E_7`-series dimension formulas and tensor-square identity across
   `m in {1, 2, 4, 6, 8}`, specializing to `44 * 44 = 1 + 99 + 945 + 891 = 1936` at `m = 6`,
   together with the Severi Cartan-power sum `2 * 21 + 2 * 210 + 6930 + 28314 + 99099 = 134805`. -/
theorem main :
    (∀ (g : ConcreteLieAlgebra) (I : ConcreteLieIdeal g) (M : ConcreteLieModule g),
      (∃ S : ConcreteLieSubmodule M, ∀ v : M.V, S.mem v ↔ IsIdealInvariant I M v) ∧
      (IsIrreducibleLieModule M →
        (∃ v : M.V, v ≠ M.vzero ∧ IsIdealInvariant I M v) →
        ∀ (x : g.Carrier), I.mem x → ∀ (v : M.V), M.act x v = M.vzero)) ∧
    (∀ a b : D6Weight, D6WeightLE a b → d6WeylDim a ≤ d6WeylDim b) ∧
    (∀ a : D6Weight, d6WeylDim a ≠ 134805) ∧
    (∀ a b : D6Weight, d6WeylDim a + d6WeylDim b ≠ 134805) ∧
    (∀ a : D6Weight,
      d6WeylDim a ≠ 44 ∧ d6WeylDim a ≠ 99 ∧ d6WeylDim a ≠ 891 ∧ d6WeylDim a ≠ 945) ∧
    (d6WeylDim (1, 0, 0, 0, 0, 0) + d6WeylDim (0, 0, 0, 0, 1, 0) = 44 ∧
     d6WeylDim (0, 1, 0, 0, 0, 0) + d6WeylDim (0, 0, 0, 0, 1, 0) +
       d6WeylDim (0, 0, 0, 0, 0, 0) = 99) ∧
    (∀ m ∈ ([1, 2, 4, 6, 8] : List Nat),
      (m + 4) ∣ (3 * (3 * m + 4) * (2 * m + 3)) ∧
      e7SeriesDefDim m * e7SeriesDefDim m =
        1 + e7SeriesAdjDim m + e7SeriesLambda2ZeroDim m + e7SeriesSym2ZeroDim m) ∧
    (e7SeriesDefDim 6 = 44 ∧ e7SeriesAdjDim 6 = 99 ∧
     e7SeriesLambda2ZeroDim 6 = 945 ∧ e7SeriesSym2ZeroDim 6 = 891 ∧
     2 * 21 + 2 * 210 + 6930 + 28314 + 99099 = 134805) := by
  sorry

end OMA.S_mo_320325
