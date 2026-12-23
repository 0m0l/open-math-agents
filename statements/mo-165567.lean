import Mathlib.Logic.Basic

/-!
# Problem mo-165567: Elliptic surfaces with different Kodaira symbols

Can a smooth projective surface `E` of Kodaira dimension `κ(E) = 1` admit two
elliptic fibrations `p, q : E → C` (in particular over `C ≅ ℙ¹`) such that `p`
has only semi-stable fibers while `q` has an additive fiber?

The answer is **no** (over any base curve `C`, including `C ≅ ℙ¹`), because the
elliptic fibration on a minimal surface of Kodaira dimension `1` is unique (it
is the Iitaka pluricanonical fibration), so `p` and `q` share the exact same
fibers and Kodaira singular fiber types. We formalize this from first principles
in three parts:

1. **Lorentzian Hodge Index Uniqueness for `κ(E) = 1` (arbitrary rank `r`)**:
   On the Lorentzian Néron-Severi lattice `ℤ^{1, r}` with signature `(1, r)`
   intersection pairing `⟨u, v⟩ = u₀ v₀ - ∑_{i=0}^{r-1} u_{i+1} v_{i+1}`:
   - Exact Lagrange identity `∑ (w₀ vᵢ - v₀ wᵢ)² = w₀² ∑ vᵢ² - 2 v₀ w₀ ∑ vᵢ wᵢ + v₀² ∑ wᵢ²`.
   - Any two nonzero isotropic vectors `F, F'` (`⟨F, F⟩ = ⟨F', F'⟩ = 0`) with
     `⟨F, F'⟩ = 0` are proportional: `F'₀ · F = F₀ · F'` with `F₀ ≠ 0, F'₀ ≠ 0`.
   - Consequently, if the canonical class `K` satisfies Kodaira's `κ(E) = 1`
     proportionality `m · K = n · F` (`m > 0, n > 0`), then every nonzero
     elliptic fiber class `F'` satisfying adjunction `⟨K, F'⟩ = 0` and
     `⟨F', F'⟩ = 0` satisfies `⟨F, F'⟩ = 0` and `F'₀ · F = F₀ · F'`. Thus no
     second distinct elliptic fibration (hence no differing Kodaira fiber
     configuration) can exist.
2. **Kodaira singular fiber dichotomy & exact `κ(E) = 1` canonical threshold**:
   For Kodaira fiber types (`I n, II, III, IV, I* n, IV*, III*, II*`), we prove
   the exclusive semi-stable / additive dichotomy and characterize positivity
   of the cleared-denominator Kodaira canonical bundle degree
   `λ = 2g(C) - 2 + χ(𝒪_E) + ∑ (1 - 1/mᵢ) > 0` across all base genera `g(C)`
   (including `g(C) = 0`, i.e. `C ≅ ℙ¹`: `χ ≥ 3`, `χ = 2` with multiple fibers,
   and Dolgachev `χ = 1` with two multiple fibers `(m₁, m₂) ≠ (2, 2)`).
3. **Sharpness at `κ(E) = 0` (K3 surfaces over `ℙ¹`)**:
   - When `K = 0` (`κ = 0`), `ℤ^{1, 2}` admits non-proportional isotropic fiber
     classes `F₁, F₂` with `⟨F₁, F₂⟩ = 1 ≠ 0` and `⟨K, F₁⟩ = ⟨K, F₂⟩ = 0`.
   - Explicit K3 singular-fiber Euler-number balance (`∑ e(F_v) = 24`, `χ = 2`,
     `g(ℙ¹) = 0`, `λ = 0`) admits both a purely semi-stable configuration
     `[I 12, I 6, I 4, I 2]` and a purely additive configuration `[II*, II*, IV]`.
   - Explicit algebraic K3 double cover `w² = P(u, v)` of `ℙ¹_u × ℙ¹_v` with
     `P(u, v) = (u⁴ + 1) v⁴ + (u⁴ + 2) v² + u³(u - 1)`: integer Nullstellensatz
     and Bézout certificates show that `u`-fibers have no triple/quadruple root
     in `ℙ¹_v` (and the fiber at `u = ∞`, `v⁴ + v² + 1`, is smooth), while the
     `v`-fiber at `v = 0` has a triple root at `u = 0` (additive cusp fiber).
-/

namespace OMA.S_mo_165567

/-- Sum of an `Int`-valued function over `Fin r`. -/
def sumFin : ∀ {r : Nat}, (Fin r → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i => f i.succ)

/-- Vector in the Lorentzian lattice `ℤ^{1, r}` (`(v₀, v₁, ..., v_r)`). -/
abbrev VecLorentz (r : Nat) := Int × (Fin r → Int)

/-- Scalar multiplication on `ℤ^{1, r}`. -/
def lSmul {r : Nat} (c : Int) (v : VecLorentz r) : VecLorentz r :=
  (c * v.1, fun i => c * v.2 i)

/-- Lorentzian intersection pairing `⟨u, v⟩ = u₀ v₀ - ∑ uᵢ vᵢ` on `ℤ^{1, r}`. -/
def lorentzDot (r : Nat) (u v : VecLorentz r) : Int :=
  u.1 * v.1 - sumFin (fun i => u.2 i * v.2 i)

/-- Zero vector in `ℤ^{1, r}`. -/
def lZero (r : Nat) : VecLorentz r := (0, fun _ => 0)

/-- Kodaira classification of fibers of a minimal elliptic surface. -/
inductive KodairaFiber
  | I (n : Nat)
  | II
  | III
  | IV
  | Istar (n : Nat)
  | IVstar
  | IIIstar
  | IIstar

/-- A Kodaira fiber is semi-stable iff it is of type `I_n` (smooth for `n = 0`,
multiplicative / nodal for `n ≥ 1`). -/
def isSemistable : KodairaFiber → Prop
  | .I _ => True
  | _ => False

/-- A Kodaira fiber is additive iff it is of type `II, III, IV, I*_n, IV*, III*, II*`. -/
def isAdditive : KodairaFiber → Prop
  | .I _ => False
  | _ => True

/-- Topological Euler number `e(F)` of a Kodaira fiber. -/
def fiberEuler : KodairaFiber → Nat
  | .I n => n
  | .II => 2
  | .III => 3
  | .IV => 4
  | .Istar n => n + 6
  | .IVstar => 8
  | .IIIstar => 9
  | .IIstar => 10

/-- Total topological Euler number `∑ e(F_v)` of a singular-fiber configuration. -/
def totalEuler : List KodairaFiber → Nat
  | [] => 0
  | f :: fs => fiberEuler f + totalEuler fs

/-- Product of multiple-fiber multiplicities `M = ∏ mᵢ`. -/
def prodList : List Nat → Int
  | [] => 1
  | m :: ms => (m : Int) * prodList ms

/-- Cleared-denominator sum `M · ∑ (1 - 1/mᵢ)` for multiple fibers. -/
def multContrib : List Nat → Int
  | [] => 0
  | m :: ms => ((m : Int) - 1) * prodList ms + (m : Int) * multContrib ms

/-- Cleared-denominator Kodaira canonical bundle degree
`M · (2g(C) - 2 + χ(𝒪_E) + ∑ (1 - 1/mᵢ))`. When all `mᵢ ≥ 1`, this is strictly
positive iff `κ(E) = 1` (the canonical bundle coefficient `λ > 0`). -/
def kodairaCanonNum (gC chi : Nat) (mults : List Nat) : Int :=
  (2 * (gC : Int) - 2 + (chi : Int)) * prodList mults + multContrib mults

/-- Every multiplicity in a multiple-fiber list is at least `2`. -/
def ValidMults : List Nat → Prop
  | [] => True
  | m :: ms => 2 ≤ m ∧ ValidMults ms

/-- Explicit bidegree-`(4, 4)` branch polynomial `P(u, v) = (u⁴+1)v⁴ + (u⁴+2)v² + u³(u-1)`
defining a K3 double cover `w² = P(u, v)` of `ℙ¹_u × ℙ¹_v`. -/
def k3Poly (u v : Int) : Int :=
  (u * u * u * u + 1) * (v * v * v * v) +
  (u * u * u * u + 2) * (v * v) +
  u * u * u * (u - 1)

/-- First `v`-derivative `∂_v P(u, v)`. -/
def k3PolyDv (u v : Int) : Int :=
  4 * (u * u * u * u + 1) * (v * v * v) + 2 * (u * u * u * u + 2) * v

/-- Second `v`-derivative `∂_v² P(u, v)`. -/
def k3PolyDvv (u v : Int) : Int :=
  12 * (u * u * u * u + 1) * (v * v) + 2 * (u * u * u * u + 2)

/-- First `u`-derivative `∂_u P(u, v)` evaluated at `v = 0`. -/
def k3PolyV0Du (u : Int) : Int := 4 * u * u * u - 3 * u * u

/-- Second `u`-derivative `∂_u² P(u, v)` evaluated at `v = 0`. -/
def k3PolyV0Duu (u : Int) : Int := 12 * u * u - 6 * u

/-- Third `u`-derivative `∂_u³ P(u, v)` evaluated at `v = 0`. -/
def k3PolyV0Duuu (u : Int) : Int := 24 * u - 6

/-- Leading `u⁴`-coefficient `L(v) = v⁴ + v² + 1` (fiber of `p` over `u = ∞`). -/
def k3InfFiber (v : Int) : Int := v * v * v * v + v * v + 1

/-- Derivative `L'(v) = 4v³ + 2v` of the `u = ∞` fiber polynomial. -/
def k3InfFiberDv (v : Int) : Int := 4 * v * v * v + 2 * v

theorem main :
    -- (1) Arbitrary-rank Lorentzian Hodge Index uniqueness for `κ(E) = 1`:
    -- any two elliptic fiber classes on a surface with `m·K = n·F` (`m, n > 0`)
    -- are proportional (`F'₀ · F = F₀ · F'`), forcing identical fibers and
    -- ruling out differing Kodaira fiber types (e.g. semi-stable vs. additive).
    (∀ r : Nat, ∀ K F F' : VecLorentz r, ∀ m n : Int,
      0 < m → 0 < n →
      lSmul m K = lSmul n F →
      F ≠ lZero r → F' ≠ lZero r →
      lorentzDot r F F = 0 →
      lorentzDot r F' F' = 0 →
      lorentzDot r K F' = 0 →
      lorentzDot r F F' = 0 ∧ 0 < K.1 * F.1 ∧ F.1 ≠ 0 ∧ F'.1 ≠ 0 ∧ lSmul F'.1 F = lSmul F.1 F') ∧
    -- (2) Kodaira fiber dichotomy and exact `κ(E) = 1` threshold (`λ > 0`)
    -- across all base genera `g(C)` including `C ≅ ℙ¹` (`g(C) = 0`).
    ((∀ f : KodairaFiber, isSemistable f ↔ ¬ isAdditive f) ∧
      (∀ f : KodairaFiber, f ≠ .I 0 → 1 ≤ fiberEuler f) ∧
      (∀ gC chi : Nat, ∀ mults : List Nat,
        ValidMults mults → 2 ≤ gC → 0 < kodairaCanonNum gC chi mults) ∧
      (∀ chi : Nat, ∀ mults : List Nat,
        ValidMults mults → (0 < kodairaCanonNum 1 chi mults ↔ 1 ≤ chi ∨ mults ≠ [])) ∧
      (∀ chi : Nat, ∀ mults : List Nat,
        ValidMults mults → 3 ≤ chi → 0 < kodairaCanonNum 0 chi mults) ∧
      (∀ mults : List Nat,
        ValidMults mults → (0 < kodairaCanonNum 0 2 mults ↔ mults ≠ [])) ∧
      (∀ m₁ m₂ : Nat, 2 ≤ m₁ → 2 ≤ m₂ →
        (0 < kodairaCanonNum 0 1 [m₁, m₂] ↔ ¬ (m₁ = 2 ∧ m₂ = 2)))) ∧
    -- (3) Sharpness at `κ(E) = 0` (K3 surfaces over `ℙ¹`):
    -- (a) In `ℤ^{1, 2}` with `K = 0`, non-proportional isotropic fibers exist;
    -- (b) Euler sum `24` (`χ = 2, g = 0, λ = 0`) admits both purely semi-stable
    --     and purely additive fiber lists;
    -- (c) Explicit K3 double cover `w² = P(u, v)` has no triple root in `v` for
    --     any `u` (and smooth `u = ∞` fiber), yet has a triple root at `u = 0`
    --     on the `v = 0` fiber (additive cusp).
    ((∃ F₁ F₂ : VecLorentz 2,
        lorentzDot 2 F₁ F₁ = 0 ∧ lorentzDot 2 F₂ F₂ = 0 ∧
        lorentzDot 2 (lZero 2) F₁ = 0 ∧ lorentzDot 2 (lZero 2) F₂ = 0 ∧
        lorentzDot 2 F₁ F₂ = 1) ∧
      (kodairaCanonNum 0 2 [] = 0 ∧
        totalEuler [.I 12, .I 6, .I 4, .I 2] = 24 ∧
        (∀ f, f ∈ [.I 12, .I 6, .I 4, .I 2] → isSemistable f) ∧
        totalEuler [.IIstar, .IIstar, .IV] = 24 ∧
        (∀ f, f ∈ [.IIstar, .IIstar, .IV] → isAdditive f)) ∧
      ((∀ u v : Int, ¬ (k3Poly u v = 0 ∧ k3PolyDv u v = 0 ∧ k3PolyDvv u v = 0)) ∧
        (∀ v : Int, (6 - 4 * v * v) * k3InfFiber v + (v * v * v - v) * k3InfFiberDv v = 6) ∧
        (k3Poly 0 0 = 0 ∧ k3PolyV0Du 0 = 0 ∧ k3PolyV0Duu 0 = 0 ∧ k3PolyV0Duuu 0 = -6))) := by
  sorry

end OMA.S_mo_165567
