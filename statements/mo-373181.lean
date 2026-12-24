import Mathlib

/-!
# Artin symbols of two primes in a cyclotomic field
Source: https://mathoverflow.net/questions/373181
The asker wants a congruence condition p = q (mod N), with N depending on the conductor of an
abelian field K, forcing the Artin symbols of p and q to agree. For the cyclotomic field
K = Q(zeta_m) (conductor m) we prove the sharp answer: for primes p, q not dividing m, with
primes Q, Q' of the ring of integers lying over p, q and Frobenius elements sigma at Q and
tau at Q' (sigma x = x^p mod Q for all integers x), the Artin symbols agree exactly when
p = q mod m.
-/

namespace OMA.S_mo_373181

open NumberField

theorem main : ∀ (m : ℕ), 0 < m → ∀ (p q : ℕ), p.Prime → q.Prime → ¬ p ∣ m → ¬ q ∣ m →
    ∀ (Q Q' : Ideal (𝓞 (CyclotomicField m ℚ))), Q.IsPrime → Q'.IsPrime →
    Q.under ℤ = Ideal.span {(p : ℤ)} → Q'.under ℤ = Ideal.span {(q : ℤ)} →
    ∀ (σ τ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ),
    IsArithFrobAt ℤ σ Q → IsArithFrobAt ℤ τ Q' →
    (σ = τ ↔ p ≡ q [MOD m]) := by
  sorry

end OMA.S_mo_373181
