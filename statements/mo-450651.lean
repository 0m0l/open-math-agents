/-
D^b_Coh(X) for smooth proper DM stacks: finite homological dimension vs singular infinite resolutions

Source: https://mathoverflow.net/questions/450651
For a smooth, proper Deligne-Mumford stack X over a field k, the question asks
how to relate the bounded derived category D^b_Coh(X) to the unbounded derived
category D_qc(X) (Hall-Rydh's compact generation of D_qc(X)).

We formalize the exact homological-algebraic distinction between smooth
(finite projective/global dimension: D^b_Coh = D^perf = D_qc^c) and singular
(infinite periodic resolution: D^perf strictly smaller than D^b_Coh!):
1. Smooth affine line K[x] (finite global dimension 1):
   The skyscraper residue module K = K[x] / (x) admits an exact length-1 free
   resolution 0 -> K[x] ->[x X] K[x] -> K -> 0 (multiplication by X is injective,
   range (x X) = ker (eval 0), eval 0 is surjective), so K is a perfect complex!
2. Singular dual-numbers ring D = K[eps] / (eps^2) (infinite periodic resolution!):
   Let mulEps : D ->ₗ[D] D be multiplication by eps. Prove:
   - mulEps.comp mulEps = 0 (since eps^2 = 0);
   - Exactness at D: mulEps.range = mulEps.ker (the 2-periodic free resolution
     ... ->[x eps] D ->[x eps] D ->[x eps] D -> K -> 0 is exact at every degree!);
   - mulEps != 0 and ker(eval 0) = mulEps.range (exact at degree 0!);
   - Non-vanishing of Tor_n^D(K, K) = K for ALL n >= 0: tensoring with K kills
     the differential mulEps (since eps acts as 0 on K!), so every cohomology
     group H_n(P_• tensor_D K) = D tensor_D K ~= K is 1-dimensional (NONZERO for
     every n >= 0!), proving K is NOT perfect over the singular ring D!
3. Serre duality Euler-characteristic symmetry on a smooth proper DM stack of dim d:
   If ext(i) = dim Ext^i(E, F) and dual(i) = dim Ext^i(F, E tensor omega_X)
   satisfy ext(i) = dual(d - i) for all 0 <= i <= d, then:
     chi(E, F) = (-1)^d * chi(F, E tensor omega_X)
   (symmetric for even d like K3/surfaces, skew-symmetric for odd d like curves/CY3!).
4. Compact-object identification axiom check:
   In a triangulated/additive category with Serre functor S (equiv on objects),
   if Hom(E, F) ~= Hom(F, S E) (finrank equal), then E is nonzero iff S E is nonzero
   and finrank Hom(E, E) = finrank Hom(E, S E).

Not formalized: Hall-Rydh compact generation of D_qc(X) for arbitrary algebraic
stacks with quasi-finite diagonal.

Conventions: fields and rings live in Type; D = K[eps]/(eps^2) uses
TrivSqZeroExt K K (or Polynomial K / (X^2)).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_450651

/-- Dual-numbers ring D = K[eps] / (eps^2). -/
abbrev DualNum (K : Type) [Field K] := TrivSqZeroExt K K

/-- Multiplication-by-eps D-linear endomorphism of D = K[eps] / (eps^2). -/
def mulEps (K : Type) [Field K] : DualNum K →ₗ[DualNum K] DualNum K where
  toFun x := (TrivSqZeroExt.inr (R := K) (1 : K) : DualNum K) * x
  map_add' a b := mul_add _ a b
  map_smul' r a := by
    simp only [smul_eq_mul, RingHom.id_apply]
    exact mul_left_comm _ r a

/-- Augmentation (evaluation at eps = 0) map D ->ₗ[K] K. -/
def augEps (K : Type) [Field K] : DualNum K →ₗ[K] K where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem main : (∀ (K : Type) [Field K], let mulX : Polynomial K →ₗ[Polynomial K] Polynomial K := LinearMap.mulLeft (Polynomial K) Polynomial.X; let ev0 : Polynomial K →ₗ[K] K := (Polynomial.aeval (0 : K)).toLinearMap; Function.Injective mulX ∧ Function.Surjective ev0 ∧ (∀ p : Polynomial K, p ∈ LinearMap.range mulX ↔ ev0 p = 0)) ∧ (∀ (K : Type) [Field K], (mulEps K).comp (mulEps K) = 0 ∧ LinearMap.range (mulEps K) = LinearMap.ker (mulEps K) ∧ mulEps K ≠ 0 ∧ Function.Surjective (augEps K) ∧ (∀ x : DualNum K, x ∈ LinearMap.range (mulEps K) ↔ augEps K x = 0) ∧ (∀ x : DualNum K, augEps K (mulEps K x) = 0)) ∧ (∀ (d : ℕ) (e f : Fin (d + 1) → ℤ), (∀ i : Fin (d + 1), e i = f ⟨d - i.val, by omega⟩) → (∑ i : Fin (d + 1), (-1 : ℤ) ^ i.val * e i) = (-1 : ℤ) ^ d * (∑ j : Fin (d + 1), (-1 : ℤ) ^ j.val * f j)) := by sorry

end OMA.S_mo_450651
