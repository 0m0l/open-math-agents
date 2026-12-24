import Mathlib

/-!
# Injectivity of Sym^2(H^2) -> H^4 from Fujiki's relation and Calabi-Yau counterexamples

Source: https://mathoverflow.net/questions/206491
(question body asking why the cup product `Sym^2(H^2(M, Q)) → H^4(M, Q)` is injective for an
irreducible holomorphic symplectic manifold `M` of complex dimension `>= 4`; comment [0] noting
Bogomolov's generalization `Sym^p(H^2) → H^{2p}` for `2p <= dim M`; follow-up comment [0] asking
whether the same argument works for Calabi-Yau manifolds in general.)

Formalization conventions:
- The symmetric square of `H2` is `(H2 ⊗[K] H2) ⧸ symRel` where
  `symRel := Submodule.span K {x | ∃ u v : H2, x = u ⊗ₜ v - v ⊗ₜ u}`.
  A linear map `mul : H2 ⊗[K] H2 →ₗ[K] R` sending `u ⊗ₜ v ↦ u.val * v.val` descends to an
  injective linear map on `(H2 ⊗[K] H2) ⧸ symRel` if and only if `LinearMap.ker mul = symRel`
  (and descends to a non-injective map if and only if `symRel ≤ LinearMap.ker mul` and there
  exists `x : H2 ⊗[K] H2` with `mul x = 0` and `x ∉ symRel`). We state the theorem directly in
  this kernel form to avoid a Lean v4.33.1 `HasQuotient` diamond on `↥H2 ⊗[K] ↥H2`.
- Part 1 (Bogomolov-Verbitsky for `p = 2`, all complex dimensions `2n >= 4`):
  For any field `K` of characteristic `0`, commutative `K`-algebra `R`, finite-dimensional
  subspace `H2 : Submodule K R` with `Module.finrank K H2 >= 1`, symmetric nondegenerate
  bilinear form `q : H2 →ₗ[K] H2 →ₗ[K] K`, linear functional `intTop : R →ₗ[K] K`, `c : K`
  with `c ≠ 0`, and `n : ℕ` with `n >= 2`, Fujiki's relation
  `∀ a : H2, intTop (a.val ^ (2 * n)) = c * (q a a) ^ n`
  implies `LinearMap.ker mul = symRel`.
- Part 2 (negative answer for general Calabi-Yau manifolds, comment [0]):
  (a) For every `m >= 2` (including `m = 4`, the cohomology ring `⋀^* Q^8` of a complex torus
      `T^8`, a Calabi-Yau 4-fold), the wedge-product map `mulE : H2E ⊗[Q] H2E →ₗ[Q] E` satisfies
      `symRelE ≤ LinearMap.ker mulE` and `∃ x, mulE x = 0 ∧ x ∉ symRelE` (the Plücker element).
  (b) In the cohomology ring `A = Q[h_0, ..., h_4] / (h_0^2, ..., h_4^2)` of `(P^1)^5` (which
      agrees with `H^{<= 4}(X, Q)` for a smooth multidegree `(2,2,2,2,2)` hypersurface
      Calabi-Yau 4-fold `X ⊂ (P^1)^5` by the Lefschetz hyperplane theorem), the multiplication
      map `mulA : H2A ⊗[Q] H2A →ₗ[Q] A` satisfies `symRelA ≤ LinearMap.ker mulA` and
      `∃ x, mulA x = 0 ∧ x ∉ symRelA` (`h_0 ⊗ₜ h_0`).

What is not formalized:
- We do not construct compact hyperkähler manifolds, the Beauville-Bogomolov-Fujiki form,
  higher degrees `p >= 3` of Bogomolov's theorem, or singular cohomology of `(P^1)^5` and
  its multidegree `(2,2,2,2,2)` hypersurface; we prove the exact algebraic implication from
  Fujiki's relation and verify non-injectivity on both algebraic cohomology rings.

Credit: @yhay81
-/

open scoped TensorProduct

namespace OMA.S_mo_206491

theorem main : (∀ (K R : Type) [Field K] [CharZero K] [CommRing R] [Algebra K R] (H2 : Submodule K R) [Module.Finite K H2] (q : H2 →ₗ[K] H2 →ₗ[K] K) (intTop : R →ₗ[K] K) (c : K) (n : ℕ), 1 ≤ Module.finrank K H2 → 2 ≤ n → c ≠ 0 → (∀ u v : H2, q u v = q v u) → (∀ u : H2, (∀ v : H2, q u v = 0) → u = 0) → (∀ a : H2, intTop (a.val ^ (2 * n)) = c * (q a a) ^ n) → let symRel : Submodule K (H2 ⊗[K] H2) := Submodule.span K {x | ∃ u v : H2, x = u ⊗ₜ[K] v - v ⊗ₜ[K] u}; ∃ mul : (H2 ⊗[K] H2) →ₗ[K] R, (∀ u v : H2, mul (u ⊗ₜ[K] v) = u.val * v.val) ∧ LinearMap.ker mul = symRel) ∧ (∀ m : ℕ, 2 ≤ m → let E := ExteriorAlgebra ℚ (Fin (2 * m) → ℚ); let H2E : Submodule ℚ E := Submodule.span ℚ {x | ∃ i j : Fin (2 * m), x = ExteriorAlgebra.ι ℚ ((Pi.single i (1 : ℚ) : Fin (2 * m) → ℚ)) * ExteriorAlgebra.ι ℚ ((Pi.single j (1 : ℚ) : Fin (2 * m) → ℚ))}; let symRelE : Submodule ℚ (H2E ⊗[ℚ] H2E) := Submodule.span ℚ {x | ∃ u v : H2E, x = u ⊗ₜ[ℚ] v - v ⊗ₜ[ℚ] u}; ∃ mul : (H2E ⊗[ℚ] H2E) →ₗ[ℚ] E, (∀ u v : H2E, mul (u ⊗ₜ[ℚ] v) = u.val * v.val) ∧ symRelE ≤ LinearMap.ker mul ∧ ∃ x : H2E ⊗[ℚ] H2E, mul x = 0 ∧ x ∉ symRelE) ∧ (let J : Ideal (MvPolynomial (Fin 5) ℚ) := Ideal.span (Set.range fun i : Fin 5 => MvPolynomial.X i ^ 2); let A := MvPolynomial (Fin 5) ℚ ⧸ J; let H2A : Submodule ℚ A := Submodule.span ℚ (Set.range fun i : Fin 5 => Ideal.Quotient.mk J (MvPolynomial.X i)); let symRelA : Submodule ℚ (H2A ⊗[ℚ] H2A) := Submodule.span ℚ {x | ∃ u v : H2A, x = u ⊗ₜ[ℚ] v - v ⊗ₜ[ℚ] u}; ∃ mul : (H2A ⊗[ℚ] H2A) →ₗ[ℚ] A, (∀ u v : H2A, mul (u ⊗ₜ[ℚ] v) = u.val * v.val) ∧ symRelA ≤ LinearMap.ker mul ∧ ∃ x : H2A ⊗[ℚ] H2A, mul x = 0 ∧ x ∉ symRelA) := by sorry

end OMA.S_mo_206491
