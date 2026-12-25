/-
Numerical Neron-Severi groups under birational morphisms of smooth projective varieties

Source: https://mathoverflow.net/questions/86150
Let f : X -> Y be a birational morphism of smooth projective varieties.
The question asks whether
  N^1(X) = f^* N^1(Y) oplus bigoplus_i R * [E_i],
where E_i ranges over the f-exceptional prime divisors.

The answer is YES:
1. Direct-sum decomposition from the projection formula (f_* o f^* = id):
   For any real vector spaces NY, NX and linear maps fStar : NY ->ₗ[R] NX,
   fPush : NX ->ₗ[R] NY satisfying fPush.comp fStar = LinearMap.id:
   - fStar is injective and fPush is surjective;
   - IsCompl (LinearMap.range fStar) (LinearMap.ker fPush), i.e.,
     range fStar inf ker fPush = bot and range fStar sup ker fPush = top;
   - every D in NX decomposes uniquely as D = fStar y + e with y in NY and
     e in ker fPush (specifically y = fPush D and e = D - fStar (fPush D));
   - when finite-dimensional, finrank NX = finrank NY + finrank (ker fPush).
2. Linear independence of exceptional divisors from the Negativity Lemma:
   - For any finite basis of exceptional divisors E : Fin r -> NX whose
     numerical intersection form B : (Fin r -> R) -> R is negative definite
     (for all c != 0, B c < 0) and vanishes on numerically trivial classes
     (sum c_i • E_i = 0 => B c = 0), the family E is linearly independent
     over R, and if span E = ker fPush then
       finrank NX = finrank NY + r and Nonempty (NX ≃ₗ[R] NY × (Fin r -> R)).
   - For r distinct point blow-ups (diagonal pairing B c = -sum c_i^2),
     B is strictly negative definite for all r.
   - For an infinitely-near double point blow-up (proper transform E_1 with
     E_1^2 = -2, new exceptional curve E_2 with E_2^2 = -1, E_1.E_2 = 1),
     the intersection form -2 c_1^2 + 2 c_1 c_2 - c_2^2 is strictly negative
     definite, proving linear independence of E_1 and E_2.
   - For any chain of r exceptional curves from successive blow-ups of a point
     on the newest curve (E_0^2 = ... = E_{r-2}^2 = -2, E_{r-1}^2 = -1,
     adjacent intersection 1), the quadratic form
       -c_0^2 - sum_{i=0}^{r-2} (c_i - c_{i+1})^2 - c_{r-1}^2
     is strictly negative definite for every r >= 1:
       -2 c_0^2 - ... - 2 c_{r-2}^2 - c_{r-1}^2 + 2 sum_{i=0}^{r-2} c_i c_{i+1}
       = -c_0^2 - sum_{i=0}^{r-2} (c_i - c_{i+1})^2 < 0!
3. Integral Picard splitting (split exact sequence of abelian groups):
   For any additive homomorphisms fStar : GY ->+ GX, fPush : GX ->+ GY with
   fPush.comp fStar = AddMonoidHom.id and any basis E : Fin r -> GX mapping
   isomorphically onto ker fPush, we have Nonempty (GX ≃+ GY × (Fin r -> Z)).
4. Smoothness/Cartier sharpness (when f^* is NOT onto N^1(X) \ span(E_i)):
   For a small birational morphism with r = 0 exceptional divisors (ker fPush = bot),
   fStar is an isomorphism; conversely, a strict Picard-rank jump rho(X) > rho(Y)
   forces ker fPush != bot (r >= 1), so if a morphism between varieties has
   no exceptional divisors yet rho(X) > rho(Y) (e.g. a small resolution of a
   singular threefold), f^* cannot be surjective and the projection-formula
   splitting fails because Y fails to be Q-factorial/smooth.

Not formalized: Zariski's main theorem / negativity lemma derived from
higher direct images of O_X on projective schemes over a field.

Conventions: N^1(X), N^1(Y) are R-vector spaces in Type; Pic groups are
AddCommGroups in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_86150

/-- Quadratic form of the exceptional curves of an r-fold iterated point blow-up
on a smooth surface (E_0^2 = ... = E_{r-2}^2 = -2, E_{r-1}^2 = -1, E_i.E_{i+1} = 1). -/
def chainForm (r : ℕ) (c : Fin r → ℝ) : ℝ :=
  -2 * (∑ i : Fin r, if i.val + 1 < r then (c i) ^ 2 else 0)
  - (∑ i : Fin r, if i.val + 1 = r then (c i) ^ 2 else 0)
  + 2 * (∑ i : Fin r, if h : i.val + 1 < r then c i * c ⟨i.val + 1, h⟩ else 0)

theorem main : (∀ (NY NX : Type) [AddCommGroup NY] [Module ℝ NY] [AddCommGroup NX] [Module ℝ NX] (fStar : NY →ₗ[ℝ] NX) (fPush : NX →ₗ[ℝ] NY), fPush.comp fStar = LinearMap.id → Function.Injective fStar ∧ Function.Surjective fPush ∧ IsCompl (LinearMap.range fStar) (LinearMap.ker fPush) ∧ (∀ D : NX, ∃! p : NY × LinearMap.ker fPush, fStar p.1 + p.2.1 = D)) ∧ (∀ (NY NX : Type) [AddCommGroup NY] [Module ℝ NY] [AddCommGroup NX] [Module ℝ NX] [FiniteDimensional ℝ NY] [FiniteDimensional ℝ NX] (fStar : NY →ₗ[ℝ] NX) (fPush : NX →ₗ[ℝ] NY), fPush.comp fStar = LinearMap.id → Module.finrank ℝ NX = Module.finrank ℝ NY + Module.finrank ℝ (LinearMap.ker fPush)) ∧ (∀ (NX : Type) [AddCommGroup NX] [Module ℝ NX] (r : ℕ) (E : Fin r → NX) (B : (Fin r → ℝ) → ℝ), (∀ c : Fin r → ℝ, c ≠ 0 → B c < 0) → (∀ c : Fin r → ℝ, (∑ i : Fin r, c i • E i) = 0 → B c = 0) → LinearIndependent ℝ E) ∧ (∀ (r : ℕ) (c : Fin r → ℝ), c ≠ 0 → -(∑ i : Fin r, (c i) ^ 2) < 0) ∧ (∀ c1 c2 : ℝ, (c1 ≠ 0 ∨ c2 ≠ 0) → -2 * c1 ^ 2 + 2 * c1 * c2 - c2 ^ 2 < 0) ∧ (∀ (r : ℕ) (hr : 1 ≤ r) (c : Fin r → ℝ), c ≠ 0 → chainForm r c < 0) ∧ (∀ (GY GX : Type) [AddCommGroup GY] [AddCommGroup GX] (fStar : GY →+ GX) (fPush : GX →+ GY) (r : ℕ) (e : (Fin r → ℤ) ≃+ fPush.ker), fPush.comp fStar = AddMonoidHom.id GY → Nonempty (GX ≃+ GY × (Fin r → ℤ))) ∧ (∀ (NY NX : Type) [AddCommGroup NY] [Module ℝ NY] [AddCommGroup NX] [Module ℝ NX] [FiniteDimensional ℝ NY] [FiniteDimensional ℝ NX] (fStar : NY →ₗ[ℝ] NX) (fPush : NX →ₗ[ℝ] NY), fPush.comp fStar = LinearMap.id → (LinearMap.ker fPush = ⊥ ↔ Function.Bijective fStar) ∧ (Module.finrank ℝ NY < Module.finrank ℝ NX → LinearMap.ker fPush ≠ ⊥)) := by sorry

end OMA.S_mo_86150
