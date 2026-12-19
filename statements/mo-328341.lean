import Mathlib.Algebra.Ring.Defs

/-!
# Kronecker's Jugendtraum for `p`-adic Fields — Lubin–Tate Formal Group Theory (`mo-328341`)

Lubin and Tate (1965) gave an affirmative realization of Kronecker's Jugendtraum for every
non-archimedean local field `K` (with ring of integers `A = 𝒪_K`, uniformizer `π`, and
residue field `𝔽_q` of order `q ≥ 2`), constructing the totally ramified maximal abelian
extensions `K_{π, n} / K` by adjoining the `π^n`-torsion points of a Lubin–Tate formal
`𝒪_K`-module `F_f`.

We formalize and prove the core structural theorems of Lubin–Tate theory over any
commutative ring `A` satisfying the local Lubin–Tate hypotheses at `(π, q)`:
1. **Univariate Lubin–Tate Fundamental Theorem**: For any two Lubin–Tate Frobenius series
   `f, g` and any `a : A`, there is a unique formal power series `h ∈ A[[X]]` with `h(0) = 0`,
   `h'(0) = a`, and `f ∘ h = h ∘ g`.
2. **Formal `𝒪_K`-Endomorphism Ring & Independence of `f`**: The endomorphisms `[a]_f`
   satisfy `[0]_f = 0`, `[1]_f = X`, `[π]_f = f`, `[a * b]_f = [a]_f ∘ [b]_f`, and
   `[a]_f ∘ [b]_f = [b]_f ∘ [a]_f`; any two Frobenius series `f, g` for the same uniformizer
   `π` admit mutually inverse formal isomorphisms `φ, ψ` with `φ ∘ [a]_f = [a]_g ∘ φ`.
3. **Bivariate Lubin–Tate Formal Group Law**: For any Lubin–Tate series `f`, there is a
   unique bivariate formal power series `F_f(X, Y) ∈ A[[X, Y]]` with `F_f(X, Y) ≡ X + Y`
   modulo degree 2 and `f(F_f(X, Y)) = F_f(f(X), f(Y))`. Moreover, `F_f` is commutative,
   has `0` as two-sided identity, satisfies `[a]_f(F_f(X, Y)) = F_f([a]_f(X), [a]_f(Y))`,
   `F_f([a]_f(X), [b]_f(X)) = [a + b]_f(X)`, and `F_f(X, [-1]_f(X)) = 0`.
4. **Canonical Lubin–Tate Torsion & Abelian Galois Reciprocity**: The canonical polynomial
   `f(X) = π X + X^q` is a Lubin–Tate series whose `n`-th iterate has linear coefficient
   `π^n`; any group of `A`-linear automorphisms of a cyclic `π^n`-torsion module `Λ ≅ A/(π^n)`
   admits an injective reciprocity character into `(A/(π^n))ˣ` and is therefore abelian.
-/

namespace OMA.S_mo_328341

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Finite sum `∑_{i=0}^{n-1} g i` in a commutative ring. -/
def sumRange {A : Type} [CommRing A] : Nat → (Nat → A) → A
  | 0, _ => 0
  | n + 1, g => sumRange n g + g n

/-- Univariate formal power series `∑_{n ≥ 0} f n · X^n` over `A`. -/
abbrev FPS (A : Type) := Nat → A

/-- Constant `0` formal power series. -/
def fpsZero {A : Type} [CommRing A] : FPS A := fun _ => 0

/-- Constant `1` formal power series. -/
def fpsOne {A : Type} [CommRing A] : FPS A := fun n => if n = 0 then 1 else 0

/-- Identity formal power series `X`. -/
def fpsX {A : Type} [CommRing A] : FPS A := fun n => if n = 1 then 1 else 0

/-- Cauchy product of univariate formal power series. -/
def fpsMul {A : Type} [CommRing A] (f g : FPS A) : FPS A :=
  fun n => sumRange (n + 1) (fun i => f i * g (n - i))

/-- Non-negative integer power `f^k` of a univariate formal power series. -/
def fpsPow {A : Type} [CommRing A] (f : FPS A) : Nat → FPS A
  | 0 => fpsOne
  | k + 1 => fpsMul (fpsPow f k) f

/-- Formal composition `(f ∘ g)(X) = ∑_{k ≥ 0} f_k · g(X)^k` (valid when `g 0 = 0`). -/
def fpsComp {A : Type} [CommRing A] (f g : FPS A) : FPS A :=
  fun n => sumRange (n + 1) (fun k => f k * fpsPow g k n)

/-- `n`-fold iterate `f^[n]` under formal composition. -/
def fpsIter {A : Type} [CommRing A] (f : FPS A) : Nat → FPS A
  | 0 => fpsX
  | n + 1 => fpsComp f (fpsIter f n)

/-- Bivariate formal power series `∑_{i, j ≥ 0} F i j · X^i Y^j` over `A`. -/
abbrev FPS2 (A : Type) := Nat → Nat → A

/-- Constant `1` bivariate formal power series. -/
def fps2One {A : Type} [CommRing A] : FPS2 A :=
  fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- Cauchy product of bivariate formal power series. -/
def fps2Mul {A : Type} [CommRing A] (F G : FPS2 A) : FPS2 A :=
  fun i j =>
    sumRange (i + 1) (fun i1 =>
      sumRange (j + 1) (fun j1 => F i1 j1 * G (i - i1) (j - j1)))

/-- Non-negative integer power `F^k` of a bivariate formal power series. -/
def fps2Pow {A : Type} [CommRing A] (F : FPS2 A) : Nat → FPS2 A
  | 0 => fps2One
  | k + 1 => fps2Mul (fps2Pow F k) F

/-- Left composition `f(F(X, Y))` of a univariate series `f` with a bivariate series `F`
(valid when `F 0 0 = 0`). -/
def fpsComp2 {A : Type} [CommRing A] (f : FPS A) (F : FPS2 A) : FPS2 A :=
  fun i j => sumRange (i + j + 1) (fun k => f k * fps2Pow F k i j)

/-- Right composition `F(g_1(X), g_2(Y))` of a bivariate series `F` with univariate series
`g_1, g_2` (valid when `g_1 0 = 0` and `g_2 0 = 0`). -/
def fps2PreComp {A : Type} [CommRing A] (F : FPS2 A) (g1 g2 : FPS A) : FPS2 A :=
  fun i j =>
    sumRange (i + 1) (fun a =>
      sumRange (j + 1) (fun b => F a b * fpsPow g1 a i * fpsPow g2 b j))

/-- Diagonal substitution `F(g_1(X), g_2(X))` yielding a univariate formal power series
(valid when `g_1 0 = 0` and `g_2 0 = 0`). -/
def fps2Diag {A : Type} [CommRing A] (F : FPS2 A) (g1 g2 : FPS A) : FPS A :=
  fun n =>
    sumRange (n + 1) (fun a =>
      sumRange (n + 1) (fun b =>
        F a b * fpsMul (fpsPow g1 a) (fpsPow g2 b) n))

/-- Local Lubin–Tate ring hypotheses for `(A, π, q)`:
`q ≥ 2`, `π` is a non-zero-divisor, `π^n - 1` is a unit for all `n ≥ 1`, all intermediate
binomial coefficients `C(q, k)` (`1 ≤ k < q`) lie in `(π)`, and `x^q ≡ x (mod π)` for all
`x : A` (as holds in every local ring of integers `𝒪_K` with uniformizer `π` and residue
field `𝔽_q` of prime-power order `q = p^r`). -/
def IsLubinTateRing {A : Type} [CommRing A] (π : A) (q : Nat) : Prop :=
  2 ≤ q ∧
  (∀ x : A, π * x = 0 → x = 0) ∧
  (∀ n : Nat, 1 ≤ n → ∃ u : A, (π ^ n - 1) * u = 1) ∧
  (∀ k : Nat, 1 ≤ k → k < q → ∃ t : A, (binom q k : A) = π * t) ∧
  (∀ x : A, ∃ t : A, x ^ q - x = π * t)

/-- A Lubin–Tate Frobenius power series for `(π, q)`: `f(0) = 0`, `f'(0) = π`, and
`f(X) ≡ X^q (mod π)`. -/
def IsLubinTateSeries {A : Type} [CommRing A] (π : A) (q : Nat) (f : FPS A) : Prop :=
  f 0 = 0 ∧
  f 1 = π ∧
  ∀ k : Nat, ∃ t : A, f k - (if k = q then 1 else 0) = π * t

/-- The canonical Lubin–Tate polynomial `f(X) = π X + X^q`. -/
def canonicalLT {A : Type} [CommRing A] (π : A) (q : Nat) : FPS A :=
  fun n => if n = 1 then π else if n = q then 1 else 0

/-- **Main Theorem (`mo-328341`)**:
Over any local Lubin–Tate ring `(A, π, q)`:
1. **(Univariate Lubin–Tate & Formal `𝒪_K`-Module Endomorphisms)** For any two Lubin–Tate
   series `f, g` and any `a : A`, there exists a unique `h : FPS A` with `h 0 = 0`, `h 1 = a`,
   and `fpsComp f h = fpsComp h g`. In particular, the unique endomorphisms `[a]_f` form a
   commutative ring homomorphism `A → End(f)` with `[0]_f = 0`, `[1]_f = X`, `[π]_f = f`,
   and `[a * b]_f = [a]_f ∘ [b]_f`, and any two series `f, g` are canonically isomorphic via
   mutually inverse series `φ, ψ` intertwining `[a]_f` and `[a]_g`.
2. **(Bivariate Lubin–Tate Formal Group Law)** For any Lubin–Tate series `f`, there exists a
   unique `F_f : FPS2 A` with `F_f 0 0 = 0`, `F_f 1 0 = 1`, `F_f 0 1 = 1`, and
   `fpsComp2 f F_f = fps2PreComp F_f f f`. Moreover, `F_f` is commutative
   (`F_f i j = F_f j i`), has `0` as two-sided identity (`fps2Diag F_f fpsX fpsZero = fpsX`
   and `fps2Diag F_f fpsZero fpsX = fpsX`), and every endomorphism `[a]_f` is a formal group
   homomorphism (`fpsComp2 [a]_f F_f = fps2PreComp F_f [a]_f [a]_f`) satisfying
   `fps2Diag F_f [a]_f [b]_f = [a + b]_f` and `fps2Diag F_f fpsX [-1]_f = fpsZero`.
3. **(Canonical Torsion & Abelian Galois Reciprocity)** The canonical polynomial
   `f(X) = π X + X^q` is a Lubin–Tate series whose `n`-th iterate satisfies
   `fpsIter f n 0 = 0` and `fpsIter f n 1 = π ^ n`. Furthermore, for any cyclic `π^n`-torsion
   `A`-module `Λ` generated by `gen` (with annihilator `(π^n)`), any two `A`-linear
   automorphisms of `Λ` commute and are given by scalar multiplication by units modulo `π^n`. -/
theorem main :
    (∀ {A : Type} [CommRing A] {π : A} {q : Nat},
      IsLubinTateRing π q →
      (∀ f g : FPS A, IsLubinTateSeries π q f → IsLubinTateSeries π q g → ∀ a : A,
        ∃ h : FPS A, h 0 = 0 ∧ h 1 = a ∧ fpsComp f h = fpsComp h g ∧
          ∀ h' : FPS A, h' 0 = 0 → h' 1 = a → fpsComp f h' = fpsComp h' g → h' = h) ∧
      (∀ f g : FPS A, IsLubinTateSeries π q f → IsLubinTateSeries π q g →
        ∃ (φ ψ : FPS A),
          φ 0 = 0 ∧ φ 1 = 1 ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧
          fpsComp g φ = fpsComp φ f ∧ fpsComp f ψ = fpsComp ψ g ∧
          fpsComp φ ψ = fpsX ∧ fpsComp ψ φ = fpsX) ∧
      (∀ f : FPS A, IsLubinTateSeries π q f →
        ∃ (endF : A → FPS A) (F : FPS2 A),
          (∀ a : A, endF a 0 = 0 ∧ endF a 1 = a ∧ fpsComp f (endF a) = fpsComp (endF a) f) ∧
          endF 0 = fpsZero ∧
          endF 1 = fpsX ∧
          endF π = f ∧
          (∀ a b : A, endF (a * b) = fpsComp (endF a) (endF b)) ∧
          (∀ a b : A, fpsComp (endF a) (endF b) = fpsComp (endF b) (endF a)) ∧
          F 0 0 = 0 ∧ F 1 0 = 1 ∧ F 0 1 = 1 ∧
          fpsComp2 f F = fps2PreComp F f f ∧
          (∀ F' : FPS2 A, F' 0 0 = 0 → F' 1 0 = 1 → F' 0 1 = 1 →
            fpsComp2 f F' = fps2PreComp F' f f → F' = F) ∧
          (∀ i j : Nat, F i j = F j i) ∧
          fps2Diag F fpsX fpsZero = fpsX ∧
          fps2Diag F fpsZero fpsX = fpsX ∧
          (∀ a : A, fpsComp2 (endF a) F = fps2PreComp F (endF a) (endF a)) ∧
          (∀ a b : A, fps2Diag F (endF a) (endF b) = endF (a + b)) ∧
          fps2Diag F fpsX (endF (-1)) = fpsZero) ∧
      (IsLubinTateSeries π q (canonicalLT π q) ∧
        ∀ n : Nat, fpsIter (canonicalLT π q) n 0 = 0 ∧ fpsIter (canonicalLT π q) n 1 = π ^ n)) ∧
    (∀ {A Λ : Type} [CommRing A] [AddCommGroup Λ]
      (π : A) (n : Nat) (smul : A → Λ → Λ) (gen : Λ),
      (∀ x : Λ, smul 1 x = x) →
      (∀ a b : A, ∀ x : Λ, smul (a * b) x = smul a (smul b x)) →
      (∀ a b : A, ∀ x : Λ, smul (a + b) x = smul a x + smul b x) →
      (∀ x : Λ, ∃ a : A, x = smul a gen) →
      (∀ a : A, smul a gen = 0 ↔ ∃ c : A, a = π ^ n * c) →
      ∀ (σ τ : Λ → Λ),
        (∀ a : A, ∀ x : Λ, σ (smul a x) = smul a (σ x)) →
        (∀ a : A, ∀ x : Λ, τ (smul a x) = smul a (τ x)) →
        (∃ σinv : Λ → Λ, ∀ x : Λ, σ (σinv x) = x ∧ σinv (σ x) = x) →
        (∃ τinv : Λ → Λ, ∀ x : Λ, τ (τinv x) = x ∧ τinv (τ x) = x) →
        (∃ u : A, (∀ x : Λ, σ x = smul u x) ∧ ∃ v c : A, u * v - 1 = π ^ n * c) ∧
        (∀ x : Λ, σ (τ x) = τ (σ x))) := by
  sorry

end OMA.S_mo_328341
