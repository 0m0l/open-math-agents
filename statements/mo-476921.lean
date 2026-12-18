import Mathlib.Data.Rat.Cast.Order

/-!
# Formalization of MO-476921: What makes the surreals special among other surreal-like fields?

A surreal-like field (following Alling-Ehrlich and the question statement) is a totally ordered
field F endowed with a Hahn-series monomial map omega : F -> F_{>0} (representing e |-> w^e
under an ordered field isomorphism F ~= R((w^{-F}))_kappa), satisfying:
  - omega(x) > 0 for all x in F,
  - omega(x + y) = omega(x) * omega(y) for all x, y in F,
  - Archimedean dominance: x < y -> forall n : Nat, n * omega(x) < omega(y).

In Conway's surreal field No(kappa), the equation x = omega(-x) has a unique solution, while
y = omega(-2y) has none; rescaling the exponent isomorphism by a positive rational r (replacing
omega(z) with omega_r(z) = omega(r * z)) produces another surreal-like field on the same
ordered field F with a different fixed-point behavior.

This statement formalizes from first principles:
1. Fundamental Hahn-series monomial laws: omega(0) = 1, omega(-x) = omega(x)^{-1}, strict
   monotonicity, and injectivity of omega.
2. Uniqueness and infinitesimality of solutions to x = omega(-c * x) for any c > 0.
3. Exact mutual exclusivity of the negative rational fixed-point spectrum: in every surreal-like
   field (F, omega), at most one positive rational q satisfies exists x, x = omega(-q * x).
4. Isomorphism invariance of the fixed-point spectrum and rigidity of fixed points and finite
   omega-tower elements iterOmega n 0 under surreal-like automorphisms.
5. Rescaling bifurcation: if (F, omega) satisfies the Conway fixed-point property (q = 1 in the
   spectrum), then for every rational r > 0 the rescaled surreal-like field (F, omega_r) has
   exact fixed-point spectrum {r^{-1}}, and for distinct positive rationals r1 != r2 the
   surreal-like fields (F, omega_{r1}) and (F, omega_{r2}) are non-isomorphic.
-/

namespace OMA.S_mo_476921

/-- A surreal-like field: a totally ordered field F equipped with a Hahn-series monomial map
    omega : F -> F_{>0} (e |-> w^e) satisfying positivity, additivity-to-multiplicativity,
    and Archimedean dominance. -/
structure SurrealLikeField (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] where
  omega : F → F
  omega_pos : ∀ x, 0 < omega x
  omega_add : ∀ x y, omega (x + y) = omega x * omega y
  omega_dom : ∀ x y, x < y → ∀ n : ℕ, (n : F) * omega x < omega y

/-- Rescaling the exponent map of a surreal-like field by a positive rational r:
    omega_r(x) = omega(r * x). -/
def SurrealLikeField.rescale {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : SurrealLikeField F) (r : ℚ) (hr : 0 < r) : SurrealLikeField F where
  omega := fun x => S.omega ((r : F) * x)
  omega_pos := fun x => S.omega_pos ((r : F) * x)
  omega_add := fun x y => by rw [mul_add, S.omega_add]
  omega_dom := fun x y hxy n => S.omega_dom ((r : F) * x) ((r : F) * y)
    (mul_lt_mul_of_pos_left hxy (Rat.cast_pos.mpr hr)) n

/-- An isomorphism of surreal-like fields: an ordered field isomorphism commuting with omega. -/
structure SurrealLikeIso {F₁ F₂ : Type}
    [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
    [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
    (S₁ : SurrealLikeField F₁) (S₂ : SurrealLikeField F₂) where
  toEquiv : F₁ ≃ F₂
  map_add : ∀ x y, toEquiv (x + y) = toEquiv x + toEquiv y
  map_mul : ∀ x y, toEquiv (x * y) = toEquiv x * toEquiv y
  map_lt : ∀ x y, x < y → toEquiv x < toEquiv y
  map_omega : ∀ x, toEquiv (S₁.omega x) = S₂.omega (toEquiv x)

/-- The negative rational fixed-point spectrum of a surreal-like field:
    positive rationals q such that x = omega(-q * x) has a solution in F. -/
def InFixedPointSpec {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : SurrealLikeField F) (q : ℚ) : Prop :=
  0 < q ∧ ∃ x : F, x = S.omega (-(q : F) * x)

/-- Finite iterates of omega starting at a base point: iterOmega S n x = omega^n(x). -/
def iterOmega {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : SurrealLikeField F) : ℕ → F → F
  | 0, x => x
  | n + 1, x => S.omega (iterOmega S n x)

/-- Main theorem for MO-476921:
    1. Hahn-series monomial laws: omega(0) = 1, omega(-x) = omega(x)^{-1}, strict monotonicity,
       and injectivity of omega.
    2. Uniqueness and infinitesimality of solutions to x = omega(-c * x) for any c > 0.
    3. Subsingleton fixed-point spectrum: at most one positive rational q lies in InFixedPointSpec S.
    4. Isomorphism invariance of InFixedPointSpec and rigidity of fixed points and iterOmega n 0
       under surreal-like automorphisms.
    5. Rescaling bifurcation: if 1 is in InFixedPointSpec S (Conway's property), then
       InFixedPointSpec (S.rescale r hr) q <-> q = r^{-1}, and for r1 != r2 the rescaled
       surreal-like fields S.rescale r1 hr1 and S.rescale r2 hr2 are non-isomorphic. -/
theorem main :
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (S : SurrealLikeField F),
      S.omega 0 = 1 ∧
      (∀ x, S.omega (-x) = (S.omega x)⁻¹) ∧
      StrictMono S.omega ∧
      Function.Injective S.omega)
    ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (S : SurrealLikeField F)
      (c : F), 0 < c →
      (∀ x₁ x₂, x₁ = S.omega (-c * x₁) → x₂ = S.omega (-c * x₂) → x₁ = x₂) ∧
      (∀ x, x = S.omega (-c * x) → 0 < x ∧ ∀ n : ℕ, (n : F) * x < 1))
    ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (S : SurrealLikeField F)
      (q₁ q₂ : ℚ), InFixedPointSpec S q₁ → InFixedPointSpec S q₂ → q₁ = q₂)
    ∧
    (∀ (F₁ F₂ : Type) [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
      [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
      (S₁ : SurrealLikeField F₁) (S₂ : SurrealLikeField F₂)
      (e : SurrealLikeIso S₁ S₂),
      ∀ q : ℚ, InFixedPointSpec S₁ q ↔ InFixedPointSpec S₂ q)
    ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (S : SurrealLikeField F)
      (e : SurrealLikeIso S S),
      (∀ (q : ℚ) (x : F), 0 < q → x = S.omega (-(q : F) * x) → e.toEquiv x = x) ∧
      (∀ n : ℕ, e.toEquiv (iterOmega S n 0) = iterOmega S n 0))
    ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (S : SurrealLikeField F),
      InFixedPointSpec S 1 →
      (∀ (r : ℚ) (hr : 0 < r) (q : ℚ), InFixedPointSpec (S.rescale r hr) q ↔ q = r⁻¹) ∧
      (∀ (r₁ r₂ : ℚ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂), r₁ ≠ r₂ →
        IsEmpty (SurrealLikeIso (S.rescale r₁ hr₁) (S.rescale r₂ hr₂)))) := by
  sorry

end OMA.S_mo_476921
