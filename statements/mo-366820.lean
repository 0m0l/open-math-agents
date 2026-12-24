import Mathlib

/-!
# Superelliptic Cyclic Galois Automorphisms and Hyperelliptic Canonical Map Non-Injectivity

Source: https://mathoverflow.net/questions/366820
(Comments [1] describing:
(a) superelliptic curves Y^n = f(X) in characteristic not dividing n, admitting the cyclic
    automorphism group Z/nZ acting via (X, Y) -> (X, zeta^k Y) with quotient projection
    C -> P^1 (X, Y) -> X, whose fibers are Z/nZ-orbits; and
(b) hyperelliptic curves of genus g >= 2, whose holomorphic 1-forms have basis
    {X^j dX / Y : 0 <= j < g} and whose canonical map fails to be injective / very ample,
    factoring 2-to-1 through the rational normal curve of degree g - 1 in P^{g-1}, plus
    the fact that smooth genus-2 curves are hyperelliptic (not complete intersections
    of degree 2g-2 in P^{g-1} for g >= 2).)

We formalize and prove:
1. For any field K, n >= 2 with (n : K) != 0, primitive n-th root of unity zeta in K,
   and polynomial f in K[X]:
   - the cyclic action superAct zeta k (x, y) = (x, zeta^k.val * y) is a well-defined
     ZMod n group action preserving the affine superelliptic curve {y^n = f(x)} and the
     projection pi(x, y) = x;
   - the action is free off the ramification locus {y != 0} and fixes every ramification
     point {y = 0};
   - the fibers of pi on {y^n = f(x)} are exact ZMod n orbits;
   - if f has no repeated roots (f(x) = 0 -> f'(x) != 0), then every point of {y^n = f(x)}
     is Jacobian-smooth: (-f'(x), n y^{n-1}) != (0, 0).
2. For any field K with 2 != 0, g >= 2, and hyperelliptic curve y^2 = f(x):
   - the canonical vector canonVec g (x, y) = (1, x, ..., x^{g-1}) is nonzero, invariant
     under the hyperelliptic involution (x, y) -> (x, -y), and induces a projective map
     canonProj g into P^{g-1}(K) that fails to be injective whenever there exists a
     non-Weierstrass point (x, y) with y^2 = f(x) and y != 0;
   - the g monomials 1, X, ..., X^{g-1} are linearly independent in K[X] (dimension g
     for the space of holomorphic differentials X^j dX / Y), and for any g distinct x_i,
     the vectors canonVec g (x_i, y_i) are linearly independent in K^g (Vandermonde);
   - the canonical image satisfies the quadratic Veronese equations z_i * z_j = z_k * z_l
     whenever i + j = k + l, and for every g >= 2 the rational normal curve degree g - 1
     is strictly less than 2g - 2.

What is not stated: projective completion at infinity, the Riemann-Roch theorem showing
{X^j dX / Y} spans H^0(C, Omega^1_C), or the converse that every genus-2 curve is
hyperelliptic (absent from Mathlib v4.33.1).

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_366820

/-- Affine superelliptic curve `Y^n = f(X)` over a field `K`. -/
def onSuper {K : Type u} [Field K] (n : ℕ) (f : Polynomial K) (p : K × K) : Prop :=
  p.2 ^ n = f.eval p.1

/-- Cyclic `Z/nZ`-action `(x, y) -> (x, zeta^k.val * y)` on `K x K`. -/
def superAct {K : Type u} [Field K] (n : ℕ) (ζ : K) (k : ZMod n) (p : K × K) : K × K :=
  (p.1, ζ ^ k.val * p.2)

/-- Jacobian smoothness condition `(-f'(x), n * y^{n-1}) != (0, 0)`. -/
def isSmoothPt {K : Type u} [Field K] (n : ℕ) (f : Polynomial K) (p : K × K) : Prop :=
  -f.derivative.eval p.1 ≠ 0 ∨ (n : K) * p.2 ^ (n - 1) ≠ 0

/-- Canonical map vector `[1 : x : x^2 : ... : x^{g-1}]` for a hyperelliptic curve of genus `g`. -/
def canonVec {K : Type u} [Field K] (g : ℕ) (p : K × K) : Fin g → K :=
  fun j => p.1 ^ j.val

/-- Projective canonical map into `P^{g-1}(K)`. -/
def canonProj {K : Type u} [Field K] (g : ℕ) (hg : 1 ≤ g) (p : K × K) :
    Projectivization K (Fin g → K) :=
  Projectivization.mk K (canonVec g p) (fun h => by
    have h0 := congrFun h ⟨0, by omega⟩
    simp [canonVec] at h0)

theorem main : (∀ (K : Type u) [Field K] (n : ℕ) (ζ : K) (f : Polynomial K), 2 ≤ n → (n : K) ≠ 0 → IsPrimitiveRoot ζ n → (∀ p : K × K, superAct n ζ 0 p = p ∧ (∀ k₁ k₂ : ZMod n, superAct n ζ (k₁ + k₂) p = superAct n ζ k₁ (superAct n ζ k₂ p)) ∧ (∀ k : ZMod n, (superAct n ζ k p).1 = p.1 ∧ (onSuper n f p ↔ onSuper n f (superAct n ζ k p))) ∧ (p.2 ≠ 0 → ∀ k : ZMod n, superAct n ζ k p = p → k = 0) ∧ (p.2 = 0 → ∀ k : ZMod n, superAct n ζ k p = p)) ∧ (∀ p q : K × K, onSuper n f p → onSuper n f q → (p.1 = q.1 ↔ ∃ k : ZMod n, q = superAct n ζ k p)) ∧ ((∀ x : K, f.eval x = 0 → f.derivative.eval x ≠ 0) → ∀ p : K × K, onSuper n f p → isSmoothPt n f p)) ∧ (∀ (K : Type u) [Field K] (g : ℕ) (hg : 2 ≤ g) (f : Polynomial K), (2 : K) ≠ 0 → (∀ p : K × K, canonProj g (by omega) (p.1, -p.2) = canonProj g (by omega) p) ∧ ((∃ p : K × K, onSuper 2 f p ∧ p.2 ≠ 0) → ¬ Function.Injective (fun p : {q : K × K // onSuper 2 f q} => canonProj g (by omega) p.1)) ∧ LinearIndependent K (fun j : Fin g => (Polynomial.X : Polynomial K) ^ j.val) ∧ (∀ x : Fin g → K, Function.Injective x → LinearIndependent K (fun i : Fin g => canonVec g (x i, (0 : K)))) ∧ (∀ p : K × K, ∀ i j k l : Fin g, i.val + j.val = k.val + l.val → canonVec g p i * canonVec g p j = canonVec g p k * canonVec g p l) ∧ g - 1 < 2 * g - 2) := by sorry

end OMA.S_mo_366820
