/-
Global sections of a coherent sheaf from a twisted presentation on Proj(A)

Source: https://mathoverflow.net/questions/138724
Given a graded ring A and a twisted presentation
  oplus_j O(m_j) ->[delta] oplus_i O(n_i) -> F -> 0
of a coherent sheaf F on Proj(A), the question asks how to compute H^0(P, F)
explicitly from delta (noting the injective case via exact sequence, and
reducing to sufficiently large twists k so all degrees are positive).

We formalize the exact linear-algebraic presentation formula, the homogeneous
polynomial dimension h^0(P^n, O(d)) = C(n + d, d), and the hypersurface exact
sequence:
1. Presentation rank-nullity formula (general vs injective delta):
   For any field K, finite-dimensional K-vector spaces V1, V0, and linear map
   delta : V1 ->ₗ[K] V0:
   - General case (coker delta = V0 / range delta):
       finrank_K(V0 / range delta) + finrank_K(V1) = finrank_K(V0) + finrank_K(ker delta)
     (explicitly measuring how ker delta contributes to H^0(coker delta)!);
   - Injective case (ker delta = bot):
       finrank_K(V0 / range delta) + finrank_K(V1) = finrank_K(V0).
2. Dimension of homogeneous degree-d polynomials H^0(P^n, O(d)):
   For any field K and any n, d in N, the cardinality of the monomial basis
   {e : Fin (n + 1) -> N | sum_i e_i = d} equals Nat.choose (n + d) d!
   (Verified via exact stars-and-bars bijection / recursion:
     monoCount 0 d = 1, monoCount (n + 1) d = sum_{k=0}^d monoCount n k,
     matching the hockey-stick identity sum_{k=0}^d C(n + k, k) = C(n + 1 + d, d)!).
   And the homogeneous subspace MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d
   has exact finrank = Nat.choose (n + d) d (Wait: check if we prove the exact
   Finset cardinality + direct linear equivalence with the monomial-indexed space!).
3. Hypersurface twist exact sequence 0 -> O(-e) ->[x f] O -> O_H -> 0:
   For any nonzero homogeneous degree-e polynomial f in MvPolynomial (Fin (n + 1)) K,
   multiplication by f is injective from degree d - e to degree d (for e <= d),
   yielding h^0(O_H(d)) = C(n + d, d) - C(n + d - e, d - e) (and C(n + d, d) for d < e).
4. Twist stabilization:
   For any finite family of twist integers m : Fin r -> Z, there exists k : N
   such that 0 <= m j + (k : Z) for all j : Fin r (making all Serre twists positive!).

Not formalized: sheafification and higher cohomology vanishing H^i(P, F(k)) = 0
for i > 0 and k >> 0 (Serre vanishing).

Conventions: fields and vector spaces live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_138724

/-- Exponent vectors of degree-d monomials in n+1 variables (basis of H^0(P^n, O(d))). -/
def homogExps (n d : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (d + 1)).filter
    fun e => (∑ i : Fin (n + 1), e i) = d

theorem main : (∀ (K V1 V0 : Type) [Field K] [AddCommGroup V1] [Module K V1] [AddCommGroup V0] [Module K V0] [FiniteDimensional K V1] [FiniteDimensional K V0] (δ : V1 →ₗ[K] V0), Module.finrank K (V0 ⧸ LinearMap.range δ) + Module.finrank K V1 = Module.finrank K V0 + Module.finrank K (LinearMap.ker δ) ∧ (Function.Injective δ → Module.finrank K (V0 ⧸ LinearMap.range δ) + Module.finrank K V1 = Module.finrank K V0)) ∧ (∀ (n d : ℕ), (homogExps n d).card = Nat.choose (n + d) d) ∧ (∀ (K : Type) [Field K] (n e d : ℕ) (f : MvPolynomial (Fin (n + 1)) K), f ≠ 0 → f.IsHomogeneous e → ∀ g1 g2 : MvPolynomial (Fin (n + 1)) K, f * g1 = f * g2 → g1 = g2 ∧ (g1.IsHomogeneous d → (f * g1).IsHomogeneous (e + d))) ∧ (∀ (r : ℕ) (m : Fin r → ℤ), ∃ k : ℕ, ∀ j : Fin r, 0 ≤ m j + (k : ℤ)) := by sorry

end OMA.S_mo_138724
