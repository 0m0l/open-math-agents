import Mathlib

/-!
# Equal zeta at a prime, unbounded gap in geometric genus

Source: https://mathoverflow.net/questions/102996 (user25309)
Credit: @Cameron-Lyons (Codex)

Fix ANY prime p. Let q = p^n ≥ 3 and work over Z[1/(q²-1)]. Take
  X : a^q x + a x^q = b^q y + b y^q  in projective three-space.
Take Y to be the blowup of the projective plane in the disjoint centers
  [0:0:1],  [1:r:v] for r^(q²)=r and v^(q-1)=-1,  [0:1:v] for v^(q-1)=-1.
These are equations for closed subschemes over the base, not instructions
to blow up only rational points. Both surfaces are projective. goodReduction
checks the hypersurface gradient has no projective zero and the monic
equations of the centers have simple roots over every field of the base.
Thus X is smooth and the centers are finite étale. Étale locally the
blowup along such centers is the ordinary blowup along disjoint sections,
smooth by its two affine charts.

We use the following coordinate models for the two invariants.
* Rational points in every finite extension determine the zeta function.
  Option K denotes P¹(K) with none at infinity. In Xpoints, first take the
  line a=b=0. The other points have (a,b)=(1,r) or (0,1), uniquely after
  scaling. In the last chart swap x and y. In Ypoints, replace [0:0:1] by
  the exceptional P¹. The others are charted by [1:r:v] or [0:1:v].
  Each rational center replaces one point by P¹, indexed as the original
  point plus K. Nonrational centers have no rational points above them.
* h^(0,2) is computed in ordinary projective Čech coordinates. The
  hypersurface sequence identifies H²(X,O) with H³(P³,O(-q-1)), since
  H² and H³ of O on P³ vanish. For Y, H²(Y,O) = H²(P²,O) by the
  invariance for blowing up smooth points (direct image O, no positive
  higher direct images). Thus the two spaces are TopCech 4 (-q-1) and
  TopCech 3 0. We take the actual quotient by the sum of the images from
  the preceding intersections. The surviving monomials give dimensions
  q choose 3 and zero. They differ by arbitrarily much even with p fixed.
-/

namespace OMA.S_mo_102996
noncomputable section

variable {K : Type} [Field K]

def phi (q : ℕ) (a x : K) := a^q*x + a*x^q

/-- Projective charts off the line a=b=0. At infinity interchange the two pairs. -/
def lineEquation (q : ℕ) (d : Option K) (z : K × K) : Prop :=
  match d with
  | some r => phi q 1 z.1 = phi q r z.2
  | none => phi q 1 z.1 = phi q 0 z.2

def special (q : ℕ) (d : Option K) : Prop :=
  match d with
  | some r => r^(q^2) = r
  | none => True

abbrev Centers (q : ℕ) (d : Option K) :=
  {v : K // special q d ∧ v^(q-1) = -1}

/-- Normalized projective points of the hypersurface. -/
abbrev Xpoints (q : ℕ) (K : Type) [Field K] :=
  Option K ⊕ (Σ d : Option K, {z : K × K // lineEquation q d z})

/-- Points on the blowup. The distinguished point contributes a projective line.
Over every other center, retain one point and add an affine line. -/
abbrev Ypoints (q : ℕ) (K : Type) [Field K] :=
  Option K ⊕ (Σ d : Option K, K ⊕ (Centers q d × K))

def dx (q : ℕ) (a x : K) := a^q + (q:K)*a*x^(q-1)

def goodReduction (q : ℕ) (K : Type) [Field K] : Prop :=
  (∀ a b x y : K, dx q a x = 0 → dx q x a = 0 →
    dx q b y = 0 → dx q y b = 0 → a = 0 ∧ b = 0 ∧ x = 0 ∧ y = 0) ∧
  (∀ r : K, r^(q^2) = r → ((q:K)^2 * r^(q^2-1) - 1) ≠ 0) ∧
  (∀ v : K, v^(q-1) = -1 → ((q:K)-1) * v^(q-2) ≠ 0)

/-- Exponents of homogeneous Laurent monomials on the top intersection of the
standard projective cover. There are m coordinates, with total degree d. -/
abbrev Laurent (m : ℕ) (d : ℤ) := {a : Fin m → ℤ // ∑ i, a i = d}

/-- The image in top degree is the sum of the coordinate omissions.
Omitting index i permits no negative power of that coordinate. -/
def coboundaries (m : ℕ) (d : ℤ) : Submodule ℂ (Laurent m d →₀ ℂ) :=
  ⨆ i : Fin m, Finsupp.supported ℂ ℂ {a | 0 ≤ a.val i}

abbrev TopCech (m : ℕ) (d : ℤ) := (Laurent m d →₀ ℂ) ⧸ coboundaries m d

def exampleAt (p q : ℕ) : Prop :=
  3 ≤ q ∧ ¬ p ∣ q^2-1 ∧
  (∀ (K : Type) [Field K], (q:K)^2 ≠ 1 → goodReduction q K) ∧
  (∀ (K : Type) [Field K] [Finite K] [CharP K p],
    goodReduction q K ∧ Nonempty (Xpoints q K ≃ Ypoints q K) ∧
    Nat.card (Xpoints q K) = Nat.card (Ypoints q K)) ∧
  Module.finrank ℂ (TopCech 4 (-((q:ℤ)+1))) = q.choose 3 ∧
  Module.finrank ℂ (TopCech 3 0) = 0 ∧
  Module.finrank ℂ (TopCech 3 0) < Module.finrank ℂ (TopCech 4 (-((q:ℤ)+1)))

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∀ n : ℕ, 3 ≤ p^n → exampleAt p (p^n)) ∧
    ∀ B : ℕ, ∃ n : ℕ, exampleAt p (p^n) ∧
      B + Module.finrank ℂ (TopCech 3 0) <
        Module.finrank ℂ (TopCech 4 (-(((p^n:ℕ):ℤ)+1))) := by
  sorry

end
end OMA.S_mo_102996
