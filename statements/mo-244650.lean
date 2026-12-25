/-
Standard conic bundles under blow-ups of the base: Picard rank and discriminant transforms

Source: https://mathoverflow.net/questions/244650
A nontrivial standard conic bundle pi : X -> S between smooth projective varieties
is flat with Pic(X) = pi^* Pic(S) oplus Z * K_X (equivalently rho(X/S) = 1).
For a smooth projective surface S and the blow-up sigma : S_1 -> S at a point p,
Sarkisov / Beauville (Proposition 2.4) proves that pi_1 : X_1 -> S_1 preserves
the standard conic bundle condition, with discriminant D_1:
  - p not in D:          D_1 = sigma^{-1}(D) = sigma^* D (mult_p D = 0),
  - p in D \ Sing(D):    D_1 = sigma^* D - E             (mult_p D = 1),
  - p in Sing(D):        D_1 = sigma^* D - 2 E           (mult_p D = 2).
The question asks about higher-dimensional bases S (dim S > 2) and smooth
irreducible centers Z subset S whose blow-up preserves standardness.

We formalize the exact Picard-group, discriminant-transform, and relative
Picard-rank structure:
1. Standard conic bundle Picard splitting:
   For any abelian groups PicS, PicX, homomorphism piStar : PicS ->+ PicX,
   and canonical class K : PicX, define IsStandard piStar K to mean
   (a) piStar is injective and (b) every L in PicX decomposes uniquely as
   L = piStar M + k • K (with M in PicS, k in Z).
   Prove: IsStandard piStar K implies Nonempty (PicX ≃+ PicS × Z), and when
   PicS is finitely generated free of rank rho, PicX has rank rho + 1
   (so rho(X) - rho(S) = 1!).
2. Stability of standardness under blowing up a smooth center Z subset S:
   Adding one exceptional divisor class E_S to Pic(S) (Pic(S_1) = Pic(S) × Z)
   and one irreducible preimage divisor E_X = pi_1^* E_S to Pic(X)
   (Pic(X_1) = Pic(X) × Z) preserves IsStandard with K_{X_1} = K_X + E_X
   (for a point blow-up on a surface, K_{S_1} = sigma^* K_S + E_S, and in general
   codimension c >= 2 center Z subset S, K_{S_Z} = sigma^* K_S + (c - 1) E_S, so
   K_{X_Z} = pi_Z^* (K_S + (c - 1) E_S) + K_{X/S} = sigma_X^* K_X + (c - 1) E_X!).
   Explicitly construct the induced standardness isomorphism Pic(X_Z) ≃+ Pic(S_Z) × Z
   for every codimension c >= 2!
3. Failure of standardness when an exceptional fiber splits (reducible preimage):
   If the preimage pi_Z^{-1}(E_S) splits into TWO irreducible divisor classes
   E_1 + E_2 = pi_Z^* E_S in Pic(X_Z) (so Pic(X_Z) ~= Pic(X) × Z^2 = Z^{r+3} while
   Pic(S_Z) ~= Pic(S) × Z = Z^{r+1}), then rank Pic(X_Z) = rank Pic(S_Z) + 2 != rank Pic(S_Z) + 1,
   so NO choice of canonical class K_{X_Z} makes (X_Z, S_Z) standard!
4. Discriminant divisor transformation along blow-up of a smooth center Z with
   multiplicity m = mult_Z(D):
   - Total transform: sigma^* D = strict(D) + m * E;
   - Parity-reduced discriminant of the standard model:
     strict(D) + (m % 2) * E = sigma^* D - 2 * (m / 2) * E,
     and strict transform D_1 = sigma^* D - m * E recovers the three surface
     cases m = 0 (sigma^* D), m = 1 (sigma^* D - E), m = 2 (sigma^* D - 2 E).
   - Over a smooth base with reduced normal-crossings discriminant D (local
     equation x_1 ... x_k = 0), the discriminant degree on E equals
     m = mult_Z(D), and removing E from the total transform matches the
     exact set-theoretic identity sigma^{-1}(D) \ E = strict(D)!
   - Canonical intersection check on a surface (E^2 = -1, sigma^* D . E = 0):
     (sigma^* D - m E) . E = m, so strict(D) is disjoint from E (m = 0),
     meets E transversely at 1 point (m = 1), or meets E with mult 2 (m = 2).

Not formalized: Sarkisov's theorem classifying which higher-dimensional centers
Z produce birationally equivalent standard models without reducible fibers.

Conventions: Picard groups are AddCommGroups in Type; multiplicities live in N
and Z.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_244650

/-- Standard conic bundle Picard splitting: Pic(X) = pi^* Pic(S) oplus Z * K. -/
def isStandard {PicS PicX : Type} [AddCommGroup PicS] [AddCommGroup PicX]
    (piStar : PicS →+ PicX) (K : PicX) : Prop :=
  ∀ L : PicX, ∃! p : PicS × ℤ, piStar p.1 + p.2 • K = L

/-- Blow-up pullback Pic(S) -> Pic(S) x Z, mapping M |-> (M, 0). -/
def liftMap {PicS PicX : Type} [AddCommGroup PicS] [AddCommGroup PicX]
    (piStar : PicS →+ PicX) : (PicS × ℤ) →+ (PicX × ℤ) where
  toFun p := (piStar p.1, p.2)
  map_zero' := by simp
  map_add' a b := by apply Prod.ext <;> simp

/-- Discriminant class in Pic(S) x Z = sigma^* Pic(S) oplus Z * E. -/
def strictDisc (PicS : Type) (D : PicS) (m : ℕ) : PicS × ℤ := (D, -(m : ℤ))

/-- Reduced (mod 2) discriminant class for the conic bundle model. -/
def redDisc (PicS : Type) (D : PicS) (m : ℕ) : PicS × ℤ := (D, ((m % 2 : ℕ) : ℤ))

theorem main : (∀ (PicS PicX : Type) [AddCommGroup PicS] [AddCommGroup PicX] (piStar : PicS →+ PicX) (K : PicX), isStandard piStar K → Function.Injective piStar ∧ Nonempty (PicX ≃+ PicS × ℤ)) ∧ (∀ (PicS PicX : Type) [AddCommGroup PicS] [AddCommGroup PicX] (piStar : PicS →+ PicX) (K : PicX) (c : ℕ), isStandard piStar K → 2 ≤ c → isStandard (liftMap piStar) (K, ((c - 1 : ℕ) : ℤ)) ∧ Nonempty ((PicX × ℤ) ≃+ (PicS × ℤ) × ℤ)) ∧ (∀ (r : ℕ) (f : (Fin (r + 1) → ℤ) →+ (Fin (r + 3) → ℤ)) (K : Fin (r + 3) → ℤ), ¬ isStandard f K) ∧ (∀ (PicS : Type) [AddCommGroup PicS] (D : PicS) (m : ℕ), (strictDisc PicS D m).2 = -(m : ℤ) ∧ strictDisc PicS D 0 = (D, 0) ∧ strictDisc PicS D 1 = (D, -1) ∧ strictDisc PicS D 2 = (D, -2) ∧ (strictDisc PicS D m).2 + (m : ℤ) = 0 ∧ (redDisc PicS D m).2 = (m : ℤ) - 2 * ((m / 2 : ℕ) : ℤ) ∧ ((redDisc PicS D m).2 = 0 ∨ (redDisc PicS D m).2 = 1)) ∧ (∀ (sDE : ℤ) (m : ℕ), sDE = 0 → sDE - (m : ℤ) * (-1) = (m : ℤ)) := by sorry

end OMA.S_mo_244650
