import Mathlib

/-!
# K(a, b) = Σ_{p | gcd(a,b)} v_p(a) v_p(b) is a positive definite kernel on ℕ

Source: https://mathoverflow.net/questions/465877, question body. With ψ(n) = Σ_{p | n} v_p(n) e_p
(e_p the standard basis vectors of a sequence Hilbert space), the asker states that
"the function K(a,b) = ⟨ψ(a), ψ(b)⟩ = Σ_{p | gcd(a,b)} v_p(a) v_p(b) is a positive definite
kernel on the natural numbers". That claim is stated here.

Conventions: the natural numbers are the positive integers; v_p(n) is n.factorization p; the
sum runs over the prime divisors of gcd(a, b). "Positive definite kernel" is taken in the sense
of kernel methods: every Gram matrix (K(a_i, a_j))_{i,j} is positive semidefinite, i.e.
Σ_{i,j} c_i c_j K(a_i, a_j) ≥ 0 for all a_1, ..., a_n ≥ 1 and real c_1, ..., c_n. (Strict
positivity fails: ψ(1) = 0 and ψ(6) = ψ(2) + ψ(3).)

Credit: @yhay81

Not stated: the lattice Γ, the function built from it, and the relation to the Riemann
hypothesis that the question asks about.
-/

namespace OMA.S_mo_465877

/-- K(a, b) = Σ_{p | gcd(a,b)} v_p(a) v_p(b). -/
noncomputable def K (a b : ℕ) : ℤ :=
  ∑ p ∈ (Nat.gcd a b).primeFactors, (a.factorization p : ℤ) * (b.factorization p : ℤ)

theorem main : ∀ (n : ℕ) (a : Fin n → ℕ), (∀ i, 1 ≤ a i) → ∀ c : Fin n → ℝ,
    0 ≤ ∑ i, ∑ j, c i * c j * (K (a i) (a j) : ℝ) := by
  sorry

end OMA.S_mo_465877
