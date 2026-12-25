/-
When is the virtual structure sheaf O^vir_X a perfect complex? (Koszul vs non-CI dual numbers)

Source: https://mathoverflow.net/questions/509185
For a Deligne-Mumford stack X equipped with a perfect obstruction theory, the
question asks when the virtual structure sheaf O^{vir}_X is a perfect complex
on X.

We formalize the exact Koszul-complex perfection identity for regular/CI loci,
the virtual-dimension arithmetic of a 2-term perfect obstruction theory
[E^{-1} -> E^0], and the finite-Tor-amplitude obstruction on thick/singular points:
1. Koszul complex Euler characteristic and exactness for codimension c:
   For a regular sequence (f_1, ..., f_c) cutting out a complete intersection Z
   in a smooth ambient variety M, O^{vir}_Z = O_Z is resolved by the finite-length
   Koszul complex with rank C(c, k) in degree -k (0 <= k <= c):
   - Total virtual rank / Euler characteristic:
     sum_{k=0}^c (-1)^k * C(c, k) = 0 for every c >= 1 (and = 1 for c = 0)!
   - Explicit c = 2 Koszul complex 0 -> R -> R^2 -> R -> 0 for any commuting
     pair (f, g) in ANY CommRing R:
       d2(r) = (g * r, -f * r),  d1(a, b) = f * a + g * b,
     satisfies d1.comp d2 = 0 identically, AND when (f, g) is a regular sequence
     (f nonzerodivisor, g nonzerodivisor mod f), the complex is EXACT at both
     degree -2 (d2 injective) and degree -1 (range d2 = ker d1)!
2. Two-term perfect obstruction theory [E^{-1} -> E^0]:
   - Virtual dimension vdim = rank E^0 - rank E^{-1}.
   - Unobstructed / smooth locus (E^{-1} = 0): vdim = rank E^0 = dim X and
     O^{vir}_X = O_X is trivially perfect!
   - Expected-dimension complete intersection (dim X = vdim): O^{vir}_X = O_X
     is concentrated in degree 0; excess obstruction bundle E_exc of rank r >= 1
     produces H^{-k}(O^{vir}_X) = Lambda^k E_exc^* (nonzero up to k = r!).
3. Sharpness of finite projective amplitude (singular/thick point D = K[eps]/(eps^2)):
   The quotient K = D / (eps) satisfies Tor_n^D(K, K) ~= K != 0 for all n >= 0,
   modeled concretely by the exact sequence ... ->[x eps] D ->[x eps] D -> K -> 0
   with nilpotent kernel eps^2 = 0 (showing that if X is locally a non-CI thick
   point like Spec K[eps]/(eps^2), a non-locally-free sheaf fails to have finite
   projective resolution!).

Not formalized: global derived-scheme criterion (quasi-smoothness / lci
characterization of perfection of O^{vir}_X for general DM stacks).

Conventions: commutative rings and fields live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_509185

/-- Koszul differential d_2 : R -> R x R sending r |-> (g * r, -f * r). -/
def koszulD2 {R : Type} [CommRing R] (f g : R) : R →ₗ[R] (R × R) where
  toFun r := (g * r, -(f * r))
  map_add' a b := by apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c a := by apply Prod.ext <;> simp only [smul_eq_mul, RingHom.id_apply, Prod.smul_mk] <;> ring

/-- Koszul differential d_1 : R x R -> R sending (a, b) |-> f * a + g * b. -/
def koszulD1 {R : Type} [CommRing R] (f g : R) : (R × R) →ₗ[R] R where
  toFun p := f * p.1 + g * p.2
  map_add' a b := by change f * (a.1 + b.1) + g * (a.2 + b.2) = _; ring
  map_smul' c a := by simp only [smul_eq_mul, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]; ring

/-- Dual-numbers ring D = K[eps] / (eps^2) for non-lci sharpness. -/
abbrev ThickPt (K : Type) [Field K] := TrivSqZeroExt K K

theorem main : (∀ c : ℕ, (∑ k ∈ Finset.range (c + 1), (-1 : ℤ) ^ k * (Nat.choose c k : ℤ)) = if c = 0 then 1 else 0) ∧ (∀ (R : Type) [CommRing R] (f g : R), (koszulD1 f g).comp (koszulD2 f g) = 0) ∧ (∀ (R : Type) [CommRing R] [IsDomain R] (f g : R), f ≠ 0 → (∀ a b : R, f * a = g * b → ∃ r : R, b = f * r) → Function.Injective (koszulD2 f g) ∧ LinearMap.range (koszulD2 f g) = LinearMap.ker (koszulD1 f g)) ∧ (∀ (r0 r1 : ℕ), (r1 = 0 → (r0 : ℤ) - (r1 : ℤ) = (r0 : ℤ)) ∧ (1 ≤ r1 → ∀ k : ℕ, k ≤ r1 → 0 < Nat.choose r1 k)) ∧ (∀ (K : Type) [Field K], let e : ThickPt K := TrivSqZeroExt.inr (R := K) (1 : K); e ≠ 0 ∧ e * e = 0 ∧ ∀ x : ThickPt K, e * x = 0 ↔ ∃ y : ThickPt K, x = e * y) := by sorry

end OMA.S_mo_509185
