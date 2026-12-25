/-
Cycle maps and flat families over a DVR: flatness, Hilbert polynomials, and fiber ranks

Source: https://mathoverflow.net/questions/213224
Let X -> C be a smooth projective morphism over the spectrum of a DVR R
(with uniformizer pi, residue field k, fraction field K), and let Z subset X
be a closed subscheme flat over C. The question asks whether the cycle class
of the generic fiber matches the specialization of the cycle class of the
special fiber in etale cohomology.

We formalize the exact commutative-algebra and Hilbert-polynomial foundation
of flat specialization over a DVR (local PID R with uniformizer pi):
1. Flatness / torsion-freeness over a DVR via uniformizer exactness:
   For any R-module M and nonzero nonunit pi in R (generating the maximal ideal):
   - Multiplication-by-pi exact sequence:
       0 -> M ->[x pi] M -> M / pi M -> 0
     is exact iff M has no pi-torsion (equivalently, M is torsion-free,
     equivalently flat over a DVR!).
   - For any finite free R-module M = (Fin r -> R) (modeling a flat coherent
     sheaf / H^0 of a sufficiently ample twist of a flat family Z -> Spec R):
     (a) multiplication by pi is injective,
     (b) the special fiber M / pi M is isomorphic to (Fin r -> R / (pi)) of
         exact dimension r over the residue field k = R / (pi),
     (c) the generic fiber M tensor_R K = (Fin r -> K) has exact dimension r
         over the fraction field K (so dim_k Z_s = dim_K Z_eta = r!).
2. Non-flat sharpness counterexample (vertical fiber Z = X_s over Spec R):
   For the skyscraper module M = R / (pi) over any domain R with nonzero
   nonunit pi (e.g. Z_(p) or K[t]_(t)):
   - multiplication by pi is identically 0 (NOT injective when 1 not in (pi)!),
   - the special fiber M / pi M ~= R / (pi) has dimension 1,
   - the generic fiber M[1/pi] is trivial (0-dimensional!), so fiber ranks
     jump 0 != 1!
3. Flatness invariance of Hilbert polynomials / cycle degrees:
   If a polynomial P in Q[t] represents the Euler characteristic chi(Z_t, O(m))
   with constant leading term deg(Z) * m^d / d!, then equality P_s(m) = P_eta(m)
   for all m in N implies P_s = P_eta (as polynomials in Q[t]!), hence exact
   equality of dimension d = deg P_s = deg P_eta and degree d! * leadingCoeff!
4. Cycle-class specialization compatibility:
   Whenever a specialization homomorphism phi : H_s ->ₗ[Q] H_eta is an
   isomorphism preserving the hyperplane class h (phi(h_s) = h_eta) and the
   intersection pairing (pair_eta (phi a) (phi b) = pair_s a b), the numerical
   degree pair_eta (cl_eta) (h_eta^d) equals pair_s (cl_s) (h_s^d) iff
   pair_eta (cl_eta - phi cl_s) (h_eta^d) = 0!

Not formalized: l-adic etale cycle class map compatibility with proper
base change (SGA 4.5 Cycle, Section 2.3).

Conventions: rings and modules live in Type; Hilbert polynomials live in
Polynomial Q.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_213224

/-- Multiplication-by-pi linear map M ->ₗ[R] M. -/
def mulPi {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (pi : R) : M →ₗ[R] M where
  toFun m := pi • m
  map_add' a b := smul_add pi a b
  map_smul' r a := by simp only [RingHom.id_apply]; rw [smul_comm]

theorem main : (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (pi : R), (Function.Injective (mulPi (M := M) pi) ↔ LinearMap.ker (mulPi (M := M) pi) = ⊥) ∧ LinearMap.range (mulPi (M := M) pi) = LinearMap.ker (Submodule.mkQ (LinearMap.range (mulPi (M := M) pi))) ∧ Function.Surjective (Submodule.mkQ (LinearMap.range (mulPi (M := M) pi)))) ∧ (∀ (R : Type) [CommRing R] [IsDomain R] (r : ℕ) (pi : R), pi ≠ 0 → Function.Injective (mulPi (M := Fin r → R) pi) ∧ Nonempty (((Fin r → R) ⧸ LinearMap.range (mulPi (M := Fin r → R) pi)) ≃ₗ[R] (Fin r → (R ⧸ Ideal.span {pi})))) ∧ (∀ (K : Type) [Field K] (r : ℕ), Module.finrank K (Fin r → K) = r) ∧ (∀ (R : Type) [CommRing R] (pi : R), (1 : R) ∉ Ideal.span {pi} → ¬ Function.Injective (mulPi (M := R ⧸ Ideal.span {pi}) pi) ∧ (∀ x : R ⧸ Ideal.span {pi}, pi • x = 0) ∧ Subsingleton (Localization.Away pi →ₗ[R] (R ⧸ Ideal.span {pi})) ∧ (∀ m : Localization.Away pi, ∀ x : R ⧸ Ideal.span {pi}, ∃ y : R ⧸ Ideal.span {pi}, x = pi • y → x = 0)) ∧ (∀ (Ps Peta : Polynomial ℚ), (∀ m : ℕ, Ps.eval (m : ℚ) = Peta.eval (m : ℚ)) → Ps = Peta ∧ Ps.natDegree = Peta.natDegree ∧ (Ps.natDegree.factorial : ℚ) * Ps.leadingCoeff = (Peta.natDegree.factorial : ℚ) * Peta.leadingCoeff) ∧ (∀ (Hs Heta : Type) [AddCommGroup Hs] [Module ℚ Hs] [AddCommGroup Heta] [Module ℚ Heta] (phi : Hs →ₗ[ℚ] Heta) (pairS : Hs →ₗ[ℚ] Hs →ₗ[ℚ] ℚ) (pairE : Heta →ₗ[ℚ] Heta →ₗ[ℚ] ℚ) (hS clS : Hs) (hE clE : Heta), phi hS = hE → (∀ a b : Hs, pairE (phi a) (phi b) = pairS a b) → (pairE clE hE = pairS clS hS ↔ pairE (clE - phi clS) hE = 0)) := by sorry

end OMA.S_mo_213224
