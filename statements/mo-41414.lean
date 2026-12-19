import Mathlib.Algebra.Ring.Defs

/-!
# MathOverflow 41414: Boundedness of Hilbert polynomials of hypersurfaces

Let (X, H) be a smooth polarized projective variety of dimension n, and let Y ⊂ X be a
reduced irreducible hypersurface of degree d = H^{n-1} · Y with Hilbert polynomial
p_Y(t) = chi(O_Y(t H)). Given a degree bound N, is the set of Hilbert polynomials of
reduced irreducible hypersurfaces of degree at most N finite?

We formalize:
1. Hypersurfaces in projective space (P^n, H): the exact Hilbert polynomial
   p_Y(t) = binom(t + n, n) - binom(t - d + n, n) (for t ≥ d) has (n-1)-th forward
   difference identically equal to d = deg(Y), so degree uniquely determines p_Y,
   yielding finiteness (no infinite injective sequence) for degree ≤ N and infinitude
   without a degree bound.
2. Polarized smooth projective surfaces (S, H): from the Hodge index inequality
   H^2 · D^2 ≤ (H · D)^2, the adjunction formula 2 p_a(Y) - 2 = Y^2 + K_S · Y,
   and an ample domination bound K_S · Y ≤ m (H · Y), any reduced irreducible curve
   (p_a(Y) ≥ 0) of degree 1 ≤ H · Y ≤ N satisfies an explicit Castelnuovo-Hodge upper
   bound on p_a(Y), so there are only finitely many possible Hilbert polynomials
   p_Y(t) = (H · Y) t + (1 - p_a(Y)).
3. Concrete verification of the Hodge index and ample-domination hypotheses on the
   smooth quadric surface Q = P^1 × P^1 with arbitrary ample polarization H = (p, q)
   (p, q > 0), together with an explicit constant-degree non-effective sequence
   demonstrating that the lower bound p_a(Y) ≥ 0 (irreducibility/effectiveness) is
   indispensable for finiteness.
-/

namespace OMA.S_mo_41414

/-- Binomial coefficient binom(n, k) defined by Pascal's recurrence. -/
def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

/-- Hilbert polynomial chi(O_{P^n}(t)) = binom(t + n, n) of P^n for t ∈ Nat. -/
def hilbPn (n t : Nat) : Int :=
  (binomNat (t + n) n : Int)

/-- Hilbert polynomial p_Y(t) = chi(O_{P^n}(t)) - chi(O_{P^n}(t - d)) of a degree-d
hypersurface Y ⊂ P^n for t ≥ d. -/
def hilbHyp (n d t : Nat) : Int :=
  hilbPn n t - hilbPn n (t - d)

/-- k-th forward finite difference Δ^k f(t). -/
def fwdDiff : Nat → (Nat → Int) → Nat → Int
  | 0, f, t => f t
  | k + 1, f, t => fwdDiff k f (t + 1) - fwdDiff k f t

/-- Hilbert polynomial p_Y(t) = d * t + (1 - p_a) of a curve of degree d and arithmetic
genus p_a on a polarized projective surface. -/
def surfHilb (deg pa : Int) (t : Int) : Int :=
  deg * t + (1 - pa)

/-- Intersection pairing on Pic(P^1 × P^1) ≅ Z^2 given by (a, b) · (c, d) = a d + b c. -/
def quadInter (D E : Int × Int) : Int :=
  D.1 * E.2 + D.2 * E.1

/-- Canonical divisor class K_Q = (-2, -2) on Q = P^1 × P^1. -/
def quadCanonical : Int × Int := (-2, -2)

/-- Main theorem for MO 41414:
1. Projective space P^n (n = k + 1 ≥ 1):
   - The k-th forward difference of hilbHyp (k + 1) d at any t ≥ d equals d.
   - Hence two degree-d1, d2 hypersurfaces have the same Hilbert polynomial iff d1 = d2.
   - For any bound N, no infinite sequence of hypersurfaces of degree ≤ N has pairwise
     distinct Hilbert polynomials, whereas unbounded degrees give infinitely many.
2. General polarized smooth projective surface (S, H):
   - Under H^2 > 0, the Hodge index inequality H^2 · D^2 ≤ (H · D)^2, and ample
     domination K_S · Y ≤ m (H · Y), every reduced irreducible curve (p_a ≥ 0) of
     degree 1 ≤ H · Y ≤ N satisfies 2 H^2 p_a ≤ 2 H^2 + N^2 + m N H^2.
   - Consequently, there is no infinite sequence of such curves with pairwise distinct
     Hilbert polynomials surfHilb (H · Y_i) (p_a(Y_i)).
3. Smooth quadric surface Q = P^1 × P^1:
   - Every ample polarization H = (p, q) (p > 0, q > 0) satisfies H^2 = 2 p q > 0,
     the Hodge index inequality for all D ∈ Z^2, and K_Q · D ≤ 0 for all effective D.
   - Dropping effectiveness / p_a ≥ 0 breaks finiteness: the family D_k = (k + 1, -k)
     has constant degree 1 with respect to H = (1, 1) and satisfies the adjunction
     relation with p_a(D_k) = -k(k + 1), yielding infinitely many distinct Hilbert
     polynomials. -/
theorem main :
    (∀ k : Nat,
        (∀ d t : Nat, d ≤ t → fwdDiff k (hilbHyp (k + 1) d) t = (d : Int)) ∧
        (∀ d1 d2 : Nat, hilbHyp (k + 1) d1 = hilbHyp (k + 1) d2 ↔ d1 = d2) ∧
        (∀ N : Nat, ¬ ∃ f : Nat → Nat,
          (∀ i : Nat, f i ≤ N) ∧
          (∀ i j : Nat, hilbHyp (k + 1) (f i) = hilbHyp (k + 1) (f j) → i = j))) ∧
    (∀ (NS : Type) (inter : NS → NS → Int) (H K : NS) (IsCurve : NS → Prop) (m N : Nat),
        0 < inter H H →
        (∀ D : NS, inter H H * inter D D ≤ inter H D * inter H D) →
        (∀ Y : NS, IsCurve Y → inter K Y ≤ (m : Int) * inter H Y) →
        (∀ (Y : NS) (pa : Int),
          IsCurve Y → 1 ≤ inter H Y → inter H Y ≤ (N : Int) → 0 ≤ pa →
          2 * pa - 2 = inter Y Y + inter K Y →
          2 * inter H H * pa ≤
            2 * inter H H + (N : Int) * (N : Int) + (m : Int) * (N : Int) * inter H H) ∧
        (¬ ∃ (Y : Nat → NS) (pa : Nat → Int),
          (∀ i : Nat, IsCurve (Y i)) ∧
          (∀ i : Nat, 1 ≤ inter H (Y i) ∧ inter H (Y i) ≤ (N : Int)) ∧
          (∀ i : Nat, 0 ≤ pa i) ∧
          (∀ i : Nat, 2 * pa i - 2 = inter (Y i) (Y i) + inter K (Y i)) ∧
          (∀ i j : Nat,
            surfHilb (inter H (Y i)) (pa i) = surfHilb (inter H (Y j)) (pa j) → i = j))) ∧
    ((∀ p q : Int, 0 < p → 0 < q →
        0 < quadInter (p, q) (p, q) ∧
        (∀ D : Int × Int,
          quadInter (p, q) (p, q) * quadInter D D ≤
            quadInter (p, q) D * quadInter (p, q) D) ∧
        (∀ D : Int × Int, 0 ≤ D.1 → 0 ≤ D.2 →
          quadInter quadCanonical D ≤ 0 * quadInter (p, q) D)) ∧
     (∃ (D : Nat → Int × Int) (pa : Nat → Int),
        (∀ k : Nat, quadInter (1, 1) (D k) = 1) ∧
        (∀ k : Nat, 2 * pa k - 2 = quadInter (D k) (D k) + quadInter quadCanonical (D k)) ∧
        (∀ i j : Nat,
          surfHilb (quadInter (1, 1) (D i)) (pa i) =
            surfHilb (quadInter (1, 1) (D j)) (pa j) → i = j))) := by
  sorry

end OMA.S_mo_41414
