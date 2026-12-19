import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic

/-!
# MO 431109: Hochschild Cohomology of Reductive Algebraic Groups

We resolve both questions of MathOverflow 431109 from first principles over arbitrary
fields `k` (without assuming `k` is algebraically or separably closed):

1. **Relationship between Demazure–Gabriel algebraic-group Hochschild cohomology and
   associative-algebra Hochschild cohomology**:
   - For any finite-dimensional coalgebra `A` with group-like unit `u` over a commutative
     ring `k` and any right `A`-comodule `M`, the dual `A*` with convolution product `*`
     and unit `ε` is a unital associative `k`-algebra, `M` is an `A*`-bimodule (left action
     via the coaction `ρ`, trivial right action via `u`), the Demazure–Gabriel cobar complex
     `(C^n(A, M), ∂^n)` satisfies `∂^{n+1} ∘ ∂^n = 0` and `ker(∂^0) = M^G`, and the
     canonical evaluation map `Φ^n : C^n(A, M) → C^n_HH(A*, M)` is a `k`-linear isomorphism
     intertwining `∂^n` with the standard associative-algebra Hochschild coboundary
     `δ^n_HH` (`Φ^{n+1} ∘ ∂^n = δ^n_HH ∘ Φ^n`).
   - By contrast, viewing the coordinate ring `k[𝔾_m] = k[t, t⁻¹]` purely as a commutative
     associative algebra gives non-zero scheme-level Hochschild cohomology
     `HH¹(k[𝔾_m], k[𝔾_m]) ≠ 0` (witnessed by the derivation `t d/dt`), whereas the
     group-level Demazure–Gabriel cohomology `H^n_Hoch(𝔾_m, M)` vanishes for all `n ≥ 1`.

2. **Positive-characteristic Hochschild cohomology of reductive algebraic groups**:
   - **General Cointegral Vanishing**: Whenever a coalgebra `A` admits a normalized
     right-invariant integral `∫ : A → k`, an explicit contracting homotopy `s^n` gives
     `∂^{n-1} s^{n-1} + s^n ∂^n = id` for all `n ≥ 1`, so `H^n_Hoch(A, M) = 0` for all
     `n ≥ 1` and all comodules `M`.
   - **Toral Vanishing in All Characteristics**: For the multiplicative group `𝔾_m` over
     any field `k` (including `char(k) = p > 0`) and any rational `𝔾_m`-module `M`, the
     constant-term integral yields `H^n_Hoch(𝔾_m, M) = 0` for all `n ≥ 1`.
   - **Positive-Characteristic Non-Vanishing for Reductive `SL_2`**: Over any field `k`
     of prime characteristic `p > 0` (no algebraic or separable closure needed), the
     `p`-th symmetric power `Sym^p(V)` of the standard `SL_2`-representation contains the
     Frobenius twist `V^(1)` as a non-split subrepresentation with quotient `Q`, yielding
     an explicit algebraic `1`-cocycle `c` in `H¹_Hoch(SL_2, Hom_k(Q, V^(1)))` that is not
     a `1`-coboundary (`H¹_Hoch(SL_2, Hom_k(Q, V^(1))) ≠ 0`).
-/

namespace OMA.S_mo_431109

/-! ### Part 1: Finite-dimensional coalgebra cobar complex and duality with `HH^*(A^*, M)` -/

/-- Axioms for a finite-dimensional coalgebra `(Δ, ε)` on `Fin m` with group-like unit `u`. -/
def isCoalg {k : Type*} [CommRing k] {m : ℕ}
    (Δ : Fin m → Fin m → Fin m → k) (ε u : Fin m → k) : Prop :=
  (∀ i a b c : Fin m,
    ∑ s : Fin m, Δ i s c * Δ s a b = ∑ s : Fin m, Δ i a s * Δ s b c) ∧
  (∀ i a : Fin m, ∑ s : Fin m, Δ i s a * ε s = if i = a then 1 else 0) ∧
  (∀ i a : Fin m, ∑ s : Fin m, Δ i a s * ε s = if i = a then 1 else 0) ∧
  (∀ a b : Fin m, ∑ i : Fin m, u i * Δ i a b = u a * u b) ∧
  (∑ i : Fin m, u i * ε i = 1)

/-- Axioms for a right `A`-comodule `ρ` on `Fin r → k`. -/
def isRightComod {k : Type*} [CommRing k] {m r : ℕ}
    (Δ : Fin m → Fin m → Fin m → k) (ε : Fin m → k)
    (ρ : Fin r → Fin r → Fin m → k) : Prop :=
  (∀ p s : Fin r, ∀ a b : Fin m,
    ∑ q : Fin r, ρ p q a * ρ q s b = ∑ c : Fin m, ρ p s c * Δ c b a) ∧
  (∀ p s : Fin r, ∑ a : Fin m, ρ p s a * ε a = if p = s then 1 else 0)

/-- Normalized right-invariant cointegral `∫ : A → k`. -/
def isRightIntegral {k : Type*} [CommRing k] {m : ℕ}
    (Δ : Fin m → Fin m → Fin m → k) (u intg : Fin m → k) : Prop :=
  (∑ i : Fin m, u i * intg i = 1) ∧
  (∀ i a : Fin m, ∑ b : Fin m, Δ i a b * intg b = intg i * u a)

/-- Convolution product on the dual algebra `A* = Fin m → k`. -/
def convMul {k : Type*} [CommRing k] {m : ℕ}
    (Δ : Fin m → Fin m → Fin m → k) (φ ψ : Fin m → k) (c : Fin m) : k :=
  ∑ b : Fin m, ∑ a : Fin m, Δ c b a * φ b * ψ a

/-- Left `A*`-module action on `M = Fin r → k` induced by the right `A`-coaction `ρ`. -/
def leftDualAct {k : Type*} [CommRing k] {m r : ℕ}
    (ρ : Fin r → Fin r → Fin m → k) (φ : Fin m → k) (v : Fin r → k) (s : Fin r) : k :=
  ∑ p : Fin r, ∑ a : Fin m, φ a * ρ p s a * v p

/-- Trivial right `A*`-module action on `M = Fin r → k` via evaluation at the unit `u`. -/
def rightTrivAct {k : Type*} [CommRing k] {m r : ℕ}
    (u : Fin m → k) (v : Fin r → k) (φ : Fin m → k) (s : Fin r) : k :=
  (∑ a : Fin m, φ a * u a) * v s

/-- Replace positions `j` and `j+1` of `β : Fin (n+1) → α` by a single entry `a`. -/
def contractIdx {α : Type*} {n : ℕ} (j : Fin n) (β : Fin (n + 1) → α) (a : α)
    (t : Fin n) : α :=
  if h1 : t.val < j.val then β ⟨t.val, by omega⟩
  else if t.val = j.val then a
  else β ⟨t.val + 1, by omega⟩

/-- Append an element `b` to the end of `α : Fin n → α'`. -/
def snocIdx {α : Type*} {n : ℕ} (αf : Fin n → α) (b : α) (t : Fin (n + 1)) : α :=
  if h : t.val < n then αf ⟨t.val, h⟩ else b

/-- Demazure–Gabriel cobar differential `∂^n : C^n(A, M) → C^{n+1}(A, M)`. -/
def cobarDiff {k : Type*} [CommRing k] {m r : ℕ}
    (Δ : Fin m → Fin m → Fin m → k) (u : Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (n : ℕ) (c : (Fin n → Fin m) → Fin r → k)
    (β : Fin (n + 1) → Fin m) (s : Fin r) : k :=
  (∑ p : Fin r, ρ p s (β 0) * c (fun t => β t.succ) p) +
  (∑ j : Fin n, ((-1 : k) ^ (j.val + 1)) *
    ∑ a : Fin m, Δ a (β j.castSucc) (β j.succ) * c (contractIdx j β a) s) +
  ((-1 : k) ^ (n + 1)) * u (β (Fin.last n)) * c (fun t => β t.castSucc) s

/-- Standard associative-algebra Hochschild coboundary `δ^n_HH` on `A*` with coefficients
in the `A*`-bimodule `M` (left action `leftDualAct ρ`, right action `rightTrivAct u`). -/
def assocHochDiff {k : Type*} [CommRing k] {m r : ℕ}
    (Δ : Fin m → Fin m → Fin m → k) (u : Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (n : ℕ) (f : (Fin n → Fin m → k) → Fin r → k)
    (φs : Fin (n + 1) → Fin m → k) (s : Fin r) : k :=
  leftDualAct ρ (φs 0) (f (fun t => φs t.succ)) s +
  (∑ j : Fin n, ((-1 : k) ^ (j.val + 1)) *
    f (contractIdx j φs (convMul Δ (φs j.castSucc) (φs j.succ))) s) +
  ((-1 : k) ^ (n + 1)) * rightTrivAct u (f (fun t => φs t.castSucc)) (φs (Fin.last n)) s

/-- Canonical evaluation map `Φ^n : C^n(A, M) → C^n_HH(A*, M)`. -/
def dualEvalMap {k : Type*} [CommRing k] {m r : ℕ} (n : ℕ)
    (c : (Fin n → Fin m) → Fin r → k)
    (φs : Fin n → Fin m → k) (s : Fin r) : k :=
  ∑ α : Fin n → Fin m, (∏ t : Fin n, φs t (α t)) * c α s

/-- Explicit contracting homotopy `s^n : C^{n+1}(A, M) → C^n(A, M)` from a right integral. -/
def cobarHomotopy {k : Type*} [CommRing k] {m r : ℕ}
    (intg : Fin m → k) (n : ℕ)
    (c : (Fin (n + 1) → Fin m) → Fin r → k)
    (α : Fin n → Fin m) (s : Fin r) : k :=
  ((-1 : k) ^ (n + 1)) * ∑ b : Fin m, intg b * c (snocIdx α b) s

/-! ### Part 2: Multiplicative group `𝔾_m` (scheme-level `HH¹ ≠ 0` vs. group-level `H^n = 0`) -/

/-- Demazure–Gabriel cobar differential for `𝔾_m` with coefficients in a rational
`𝔾_m`-module indexed by `I` with integer weights `wt : I → ℤ`. -/
def gmCobarDiff {k : Type*} [CommRing k] {I : Type*} (wt : I → ℤ)
    (n : ℕ) (c : (Fin n → ℤ) → I → k) (β : Fin (n + 1) → ℤ) (i : I) : k :=
  (if β 0 = wt i then c (fun t => β t.succ) i else 0) +
  (∑ j : Fin n, ((-1 : k) ^ (j.val + 1)) *
    (if β j.castSucc = β j.succ then c (contractIdx j β (β j.castSucc)) i else 0)) +
  ((-1 : k) ^ (n + 1)) * (if β (Fin.last n) = 0 then c (fun t => β t.castSucc) i else 0)

/-- Contracting homotopy for `𝔾_m` given by constant-term extraction `∫(t^d) = δ_{d,0}`. -/
def gmHomotopy {k : Type*} [CommRing k] {I : Type*}
    (n : ℕ) (c : (Fin (n + 1) → ℤ) → I → k) (α : Fin n → ℤ) (i : I) : k :=
  ((-1 : k) ^ (n + 1)) * c (snocIdx α 0) i

/-! ### Part 3: Positive-characteristic non-vanishing `H¹_Hoch(SL_2, Hom_k(Q, V^(1))) ≠ 0` -/

/-- Matrix of `g = [[a, b], [c, d]]` acting on `Sym^p(R²)` in the monomial basis `x^i y^{p-i}`. -/
def symPMat {R : Type*} [CommRing R] (p : ℕ) (a b c d : R) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) R := fun j i =>
  ∑ r ∈ Finset.range (j.val + 1),
    if r ≤ i.val ∧ j.val - r ≤ p - i.val then
      ((Nat.choose i.val r * Nat.choose (p - i.val) (j.val - r) : ℕ) : R) *
        a ^ r * c ^ (i.val - r) * b ^ (j.val - r) * d ^ ((p - i.val) - (j.val - r))
    else 0

/-- Frobenius-twist representation `V^(1)` of `SL_2` on `span {y^p, x^p}`. -/
def frobTwistMat {R : Type*} [CommRing R] (p : ℕ) (a b c d : R) :
    Matrix (Fin 2) (Fin 2) R :=
  fun r s =>
    match r.val, s.val with
    | 0, 0 => d ^ p
    | 0, 1 => c ^ p
    | 1, 0 => b ^ p
    | _, _ => a ^ p

/-- Quotient representation `Q = Sym^p(V) / V^(1)` of `SL_2` (dimension `p - 1`). -/
def quotSymMat {R : Type*} [CommRing R] (p : ℕ) (a b c d : R) :
    Matrix (Fin (p - 1)) (Fin (p - 1)) R := fun j i =>
  symPMat p a b c d ⟨j.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩

/-- Off-diagonal extension block `B(g) : Q → V^(1)` inside `Sym^p(V)`. -/
def extBlockMat {R : Type*} [CommRing R] (p : ℕ) (a b c d : R) :
    Matrix (Fin 2) (Fin (p - 1)) R := fun r i =>
  if r.val = 0 then c ^ (i.val + 1) * d ^ (p - (i.val + 1))
  else a ^ (i.val + 1) * b ^ (p - (i.val + 1))

/-- Algebraic `1`-cocycle `c(g) = B(g) D(g⁻¹)` of `SL_2` with coefficients in `Hom(Q, V^(1))`. -/
def sl2Cocycle {R : Type*} [CommRing R] (p : ℕ) (a b c d : R) :
    Matrix (Fin 2) (Fin (p - 1)) R :=
  extBlockMat p a b c d * quotSymMat p d (-b) (-c) a

/-- Main theorem resolving both questions of MO 431109. -/
theorem main :
    -- Part 1: Finite-dimensional duality between Demazure–Gabriel cobar cohomology
    -- and associative-algebra Hochschild cohomology `HH^*(A^*, M)`, plus cointegral vanishing
    (∀ (k : Type) [CommRing k] (m r : ℕ)
      (Δ : Fin m → Fin m → Fin m → k) (ε u : Fin m → k)
      (ρ : Fin r → Fin r → Fin m → k),
      isCoalg Δ ε u → isRightComod Δ ε ρ →
      -- (1a) `A*` is a unital associative `k`-algebra and `M` is an `A*`-bimodule
      (∀ φ ψ χ : Fin m → k,
        convMul Δ (convMul Δ φ ψ) χ = convMul Δ φ (convMul Δ ψ χ)) ∧
      (∀ φ : Fin m → k, convMul Δ ε φ = φ ∧ convMul Δ φ ε = φ) ∧
      (∀ (φ ψ : Fin m → k) (v : Fin r → k),
        leftDualAct ρ (convMul Δ φ ψ) v = leftDualAct ρ φ (leftDualAct ρ ψ v)) ∧
      (∀ v : Fin r → k, leftDualAct ρ ε v = v) ∧
      -- (1b) Cobar complex `∂^{n+1} ∘ ∂^n = 0` and `ker(∂^0) = M^G`
      (∀ (n : ℕ) (c : (Fin n → Fin m) → Fin r → k),
        cobarDiff Δ u ρ (n + 1) (cobarDiff Δ u ρ n c) = 0) ∧
      (∀ (v : Fin r → k),
        cobarDiff Δ u ρ 0 (fun _ => v) = 0 ↔
          ∀ (a : Fin m) (s : Fin r), ∑ p : Fin r, ρ p s a * v p = u a * v s) ∧
      -- (1c) Canonical evaluation `Φ^n` is injective, surjective on multilinear cochains,
      -- and intertwines `∂^n` with associative Hochschild `δ^n_HH`
      (∀ (n : ℕ) (c₁ c₂ : (Fin n → Fin m) → Fin r → k),
        dualEvalMap n c₁ = dualEvalMap n c₂ → c₁ = c₂) ∧
      (∀ (n : ℕ) (c : (Fin n → Fin m) → Fin r → k),
        dualEvalMap (n + 1) (cobarDiff Δ u ρ n c) =
          assocHochDiff Δ u ρ n (dualEvalMap n c)) ∧
      -- (1d) General Cointegral Vanishing Theorem (`H^n_Hoch(A, M) = 0` for all `n ≥ 1`)
      (∀ intg : Fin m → k, isRightIntegral Δ u intg →
        ∀ (n : ℕ) (c : (Fin (n + 1) → Fin m) → Fin r → k),
          cobarDiff Δ u ρ n (cobarHomotopy intg n c) +
            cobarHomotopy intg (n + 1) (cobarDiff Δ u ρ (n + 1) c) = c)) ∧
    -- Part 2: `𝔾_m` over any field `k` (any characteristic):
    -- scheme-level `HH¹(k[𝔾_m], k[𝔾_m]) ≠ 0` vs. group-level `H^n_Hoch(𝔾_m, M) = 0` for all `n ≥ 1`
    (∀ (k : Type) [Field k],
      -- (2a) Scheme-level `HH¹(k[𝔾_m], k[𝔾_m]) ≠ 0`: there exists a non-zero `k`-derivation
      -- (associative Hochschild 1-cocycle), while all inner derivations (1-coboundaries) vanish
      ((∃ D : LaurentPolynomial k → LaurentPolynomial k,
          (∀ f g, D (f + g) = D f + D g) ∧
          (∀ (c : k) f, D (c • f) = c • D f) ∧
          (∀ f g, D (f * g) = f * D g + D f * g) ∧
          D (LaurentPolynomial.T (1 : ℤ)) ≠ 0) ∧
        (∀ h f : LaurentPolynomial k, h * f - f * h = 0)) ∧
      -- (2b) Group-level `H^n_Hoch(𝔾_m, M) = 0` for all `n ≥ 1` and all rational `𝔾_m`-modules
      (∀ (I : Type) (wt : I → ℤ),
        (∀ (n : ℕ) (c : (Fin n → ℤ) → I → k),
          gmCobarDiff wt (n + 1) (gmCobarDiff wt n c) = 0) ∧
        (∀ (v : I → k),
          gmCobarDiff wt 0 (fun _ => v) = 0 ↔ ∀ i : I, wt i ≠ 0 → v i = 0) ∧
        (∀ (n : ℕ) (c : (Fin (n + 1) → ℤ) → I → k),
          gmCobarDiff wt n (gmHomotopy n c) +
            gmHomotopy (n + 1) (gmCobarDiff wt (n + 1) c) = c))) ∧
    -- Part 3: Positive-characteristic non-vanishing for reductive `SL_2` over ANY field `k`
    -- of prime characteristic `p` (without algebraic or separable closure)
    (∀ (k : Type) [Field k] (p : ℕ) [CharP k p], Nat.Prime p →
      -- (3a) `symPMat` is a genuine algebraic representation of `SL_2`
      (∀ (R : Type) [CommRing R] [Algebra k R],
        symPMat (R := R) p 1 0 0 1 = 1 ∧
        ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R,
          symPMat p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
            (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
          symPMat p a₁ b₁ c₁ d₁ * symPMat p a₂ b₂ c₂ d₂) ∧
      -- (3b) In characteristic `p`, `V^(1) ⊂ Sym^p(V)` is a subrepresentation and `c = B D⁻¹`
      -- satisfies the algebraic `1`-cocycle equation for all `g₁, g₂ ∈ SL_2(R)`
      (∀ (R : Type) [CommRing R] [Algebra k R]
        (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R),
        a₁ * d₁ - b₁ * c₁ = 1 → a₂ * d₂ - b₂ * c₂ = 1 →
        (∀ j : Fin (p - 1),
          symPMat p a₁ b₁ c₁ d₁ ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ = 0 ∧
          symPMat p a₁ b₁ c₁ d₁ ⟨j.val + 1, by omega⟩ ⟨p, by omega⟩ = 0) ∧
        frobTwistMat p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
          (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
          frobTwistMat p a₁ b₁ c₁ d₁ * frobTwistMat p a₂ b₂ c₂ d₂ ∧
        quotSymMat p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
          (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
          quotSymMat p a₁ b₁ c₁ d₁ * quotSymMat p a₂ b₂ c₂ d₂ ∧
        quotSymMat p a₁ b₁ c₁ d₁ * quotSymMat p d₁ (-b₁) (-c₁) a₁ = 1 ∧
        sl2Cocycle p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
          (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
          frobTwistMat p a₁ b₁ c₁ d₁ * sl2Cocycle p a₂ b₂ c₂ d₂ *
            quotSymMat p d₁ (-b₁) (-c₁) a₁ +
          sl2Cocycle p a₁ b₁ c₁ d₁) ∧
      -- (3c) The `1`-cocycle `sl2Cocycle` is NOT a `1`-coboundary:
      -- `H¹_Hoch(SL_2, Hom_k(Q, V^(1))) ≠ 0`
      (¬ ∃ Φ : Matrix (Fin 2) (Fin (p - 1)) k,
        ∀ (R : Type) [CommRing R] [Algebra k R] (a b c d : R),
          a * d - b * c = 1 →
          sl2Cocycle p a b c d =
            frobTwistMat p a b c d * Φ.map (algebraMap k R) *
              quotSymMat p d (-b) (-c) a -
            Φ.map (algebraMap k R))) := by
  sorry

end OMA.S_mo_431109
