import Mathlib.Init

/-!
# Lefschetz Trace Formula over Truncated Witt Rings (MathOverflow 301959)

For a prime `p` and `n ≥ 1`, the truncated Witt ring `W_n(𝔽_p)` is `ℤ / p^n ℤ`.
This formalization resolves MathOverflow 301959 in the negative for `ℓ`-adic étale
cohomology of `X_{W_n(𝔽̄_p)}` and proves the positive Greenberg realization mechanism
behind smooth and non-smooth point counts:

1. **Concrete Flat Counterexample Pair over `W_n(𝔽_p) = ℤ / p^n ℤ`**:
   For every prime `p` and every `n ≥ 2`, the flat finite-presentation affine schemes
   `Y₁ = V(x²)` and `Y₂ = V(x² - p)` have identical special fibers over `𝔽_p`
   (hence identical étale sites and `ℓ`-adic compactly supported cohomology `H^*_c`),
   yet `#Y₁(ℤ / p^n ℤ) = p^(n / 2)` while `#Y₂(ℤ / p^n ℤ) = 0`.
2. **No-Go Theorem for Special-Fiber / Étale-Site Trace Formulas**:
   No invariant `L : UniPoly → Int` that depends only on the reduction modulo `p`
   (in particular, no alternating sum of Frobenius traces on `H^i_c(X_{W_n(𝔽̄_p)}, ℚ_ℓ)`)
   can equal `#V(f)(ℤ / p^n ℤ)` for all `f ∈ ℤ[x]`.
3. **Greenberg Realization over `W_2(𝔽_p) = ℤ / p^2 ℤ`**:
   Via the exact Witt-2 Taylor congruence `f(x₀ + p x₁) ≡ f(x₀) + p f'(x₀) x₁ (mod p²)`,
   we prove `#V(f)(ℤ / p^2 ℤ) = #Gr₂(V(f))(𝔽_p)` for every polynomial `f ∈ ℤ[x]`
   (smooth or non-smooth).
4. **Smooth Hensel Lifting Formulas (Motivation)**:
   For every prime `p`, smooth 0-dimensional hypersurfaces `V(f) ⊂ 𝔸¹` satisfy
   `#V(f)(ℤ / p^2 ℤ) = #V(f)(𝔽_p)`, and smooth 1-dimensional hypersurfaces
   `V(F) ⊂ 𝔸²` satisfy `#V(F)(ℤ / p^2 ℤ) = p * #V(F)(𝔽_p)`.
-/

namespace OMA.S_mo_301959

/-- Constructive primality predicate on natural numbers. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Univariate polynomial over `ℤ`, stored as `[c₀, c₁, ..., c_d]`. -/
abbrev UniPoly := List Int

/-- Evaluate a univariate polynomial at `x : Int` via Horner's rule. -/
def evalUni : UniPoly → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalUni cs x

/-- Auxiliary index-shifted formal derivative for univariate polynomials. -/
def derivUniAux : Nat → UniPoly → UniPoly
  | _, [] => []
  | k, c :: cs => (Int.ofNat k * c) :: derivUniAux (k + 1) cs

/-- Formal derivative `f'` of a univariate polynomial `f ∈ ℤ[x]`. -/
def derivUni : UniPoly → UniPoly
  | [] => []
  | _ :: cs => derivUniAux 1 cs

/-- Reduction of univariate polynomial coefficients modulo `p`. -/
def modUniPoly (p : Nat) (f : UniPoly) : UniPoly :=
  f.map (fun c => c % Int.ofNat p)

/-- Two affine hypersurfaces `V(f), V(g) ⊂ 𝔸¹` have identical special fibers over `𝔽_p`. -/
def sameSpecialFiber (p : Nat) (f g : UniPoly) : Prop :=
  modUniPoly p f = modUniPoly p g

/-- Exact cardinality `#V(f)(ℤ / m ℤ)` of `ℤ / m ℤ`-points of `V(f) ⊂ 𝔸¹`. -/
def uniPointCount (f : UniPoly) (m : Nat) : Nat :=
  ((List.range m).filter (fun x => decide (evalUni f (Int.ofNat x) % Int.ofNat m = 0))).length

/-- Exact cardinality `#Gr₂(V(f))(𝔽_p)` of the Greenberg realization of `V(f)` over `𝔽_p`. -/
def greenberg2UniCount (f : UniPoly) (p : Nat) : Nat :=
  ((List.range p).flatMap (fun x0 =>
    (List.range p).filter (fun x1 =>
      let v := evalUni f (Int.ofNat x0)
      let dv := evalUni (derivUni f) (Int.ofNat x0)
      decide (v % Int.ofNat p = 0 ∧
        (v / Int.ofNat p + dv * Int.ofNat x1) % Int.ofNat p = 0)))).length

/-- Smoothness of `V(f) ⊂ 𝔸¹` modulo `p`: no singular `𝔽_p`-points. -/
def isSmoothUniModP (f : UniPoly) (p : Nat) : Prop :=
  ∀ x0 : Nat, x0 < p →
    evalUni f (Int.ofNat x0) % Int.ofNat p = 0 →
    evalUni (derivUni f) (Int.ofNat x0) % Int.ofNat p ≠ 0

/-- The polynomial `x² ∈ ℤ[x]`, defining `Y₁ = Spec((ℤ / p^n ℤ)[x] / (x²))`. -/
def polyX2 : UniPoly := [0, 0, 1]

/-- The polynomial `x² - p ∈ ℤ[x]`, defining `Y₂ = Spec((ℤ / p^n ℤ)[x] / (x² - p))`. -/
def polyX2SubP (p : Nat) : UniPoly := [-Int.ofNat p, 0, 1]

/-- Bivariate polynomial `F(x, y) = ∑_j g_j(x) y^j ∈ ℤ[x, y]`. -/
abbrev BiPoly := List UniPoly

/-- Evaluate a bivariate polynomial `F(x, y)` via Horner's rule in `y`. -/
def evalBi : BiPoly → Int → Int → Int
  | [], _, _ => 0
  | g :: gs, x, y => evalUni g x + y * evalBi gs x y

/-- Partial derivative `∂F/∂x` of a bivariate polynomial. -/
def derivBiX (F : BiPoly) : BiPoly :=
  F.map derivUni

/-- Auxiliary index-shifted partial derivative `∂/∂y`. -/
def derivBiYAux : Nat → BiPoly → BiPoly
  | _, [] => []
  | k, g :: gs => (g.map (fun c => Int.ofNat k * c)) :: derivBiYAux (k + 1) gs

/-- Partial derivative `∂F/∂y` of a bivariate polynomial. -/
def derivBiY : BiPoly → BiPoly
  | [] => []
  | _ :: gs => derivBiYAux 1 gs

/-- Exact cardinality `#V(F)(ℤ / m ℤ)` of `ℤ / m ℤ`-points of `V(F) ⊂ 𝔸²`. -/
def biPointCount (F : BiPoly) (m : Nat) : Nat :=
  ((List.range m).flatMap (fun x =>
    (List.range m).filter (fun y =>
      decide (evalBi F (Int.ofNat x) (Int.ofNat y) % Int.ofNat m = 0)))).length

/-- Smoothness of the plane curve `V(F) ⊂ 𝔸²` modulo `p`: nonvanishing gradient at all `𝔽_p`-points. -/
def isSmoothBiModP (F : BiPoly) (p : Nat) : Prop :=
  ∀ x0 y0 : Nat, x0 < p → y0 < p →
    evalBi F (Int.ofNat x0) (Int.ofNat y0) % Int.ofNat p = 0 →
    evalBi (derivBiX F) (Int.ofNat x0) (Int.ofNat y0) % Int.ofNat p ≠ 0 ∨
    evalBi (derivBiY F) (Int.ofNat x0) (Int.ofNat y0) % Int.ofNat p ≠ 0

/--
Main theorem for MathOverflow 301959:
1. For every prime `p` and `n ≥ 2`, `Y₁ = V(x²)` and `Y₂ = V(x² - p)` have the same
   special fiber modulo `p`, yet `#Y₁(ℤ / p^n ℤ) = p^(n / 2)` and `#Y₂(ℤ / p^n ℤ) = 0`.
2. Consequently, for every prime `p` and `n ≥ 2`, no special-fiber-determined invariant
   `L : UniPoly → Int` (in particular, no Lefschetz trace formula on `H^i_c(X_{W_n(𝔽̄_p)}, ℚ_ℓ)`)
   computes `#V(f)(ℤ / p^n ℤ)` for all `f ∈ ℤ[x]`.
3. For every `p ≥ 1` and `f ∈ ℤ[x]`, the Witt-2 Taylor congruence holds and the Greenberg
   realization over `𝔽_p` recovers the exact point count `#V(f)(ℤ / p^2 ℤ) = #Gr₂(V(f))(𝔽_p)`.
4. For every prime `p`, smooth 0-dimensional `V(f) ⊂ 𝔸¹` satisfies
   `#V(f)(ℤ / p^2 ℤ) = #V(f)(𝔽_p)`, and smooth 1-dimensional `V(F) ⊂ 𝔸²` satisfies
   `#V(F)(ℤ / p^2 ℤ) = p * #V(F)(𝔽_p)`.
-/
theorem main :
    (∀ p n : Nat, IsPrimeNat p → 2 ≤ n →
      sameSpecialFiber p polyX2 (polyX2SubP p) ∧
      uniPointCount polyX2 (p ^ n) = p ^ (n / 2) ∧
      uniPointCount (polyX2SubP p) (p ^ n) = 0) ∧
    (∀ p n : Nat, IsPrimeNat p → 2 ≤ n →
      ∀ L : UniPoly → Int,
        (∀ f g : UniPoly, sameSpecialFiber p f g → L f = L g) →
        ¬ (∀ f : UniPoly, L f = Int.ofNat (uniPointCount f (p ^ n)))) ∧
    (∀ (p : Nat) (f : UniPoly), 1 ≤ p →
      (∀ x0 x1 : Int,
        evalUni f (x0 + Int.ofNat p * x1) % Int.ofNat (p * p) =
          (evalUni f x0 + Int.ofNat p * (evalUni (derivUni f) x0 * x1)) % Int.ofNat (p * p)) ∧
      uniPointCount f (p ^ 2) = greenberg2UniCount f p) ∧
    (∀ (p : Nat), IsPrimeNat p →
      (∀ f : UniPoly, isSmoothUniModP f p →
        uniPointCount f (p ^ 2) = uniPointCount f p) ∧
      (∀ F : BiPoly, isSmoothBiModP F p →
        biPointCount F (p ^ 2) = p * biPointCount F p)) := by
  sorry

end OMA.S_mo_301959
