import Mathlib

/-!
# A test along the exceptional divisor for smooth blowups
Source: https://mathoverflow.net/questions/87010
Credit: @asieke

Apply the test on each affine open of a smooth surface over a field K,
with any finite tuple a generating the ideal of the center. The theorem
works in all dimensions. No reducedness or integrality is needed.
The standard chart at f = aᵢ is obtained by adjoining ratios aⱼ/f.
In polynomial coordinates its ideal J consists of the relations fXⱼ - aⱼ
saturated by f. This is the affine blowup algebra, including for f a
zero divisor, as in Stacks Project, Tag 052P.

The test uses only the first thickening E = P/J². Seek an endomorphism
of E over K that induces the identity modulo J and sends the conormal
ideal J/J² into f times that ideal. It need only kill the conormal
after reduction along the exceptional divisor. These are linear
conditions on the infinitesimal changes to a generating set of E.
-/

namespace OMA.S_mo_87010
open MvPolynomial
noncomputable section

variable {P : Type*} [CommRing P]

def saturate (I : Ideal P) (f : P) : Ideal P where
  carrier := {z | ∃ n : ℕ, f ^ n * z ∈ I}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m+n, ?_⟩
    rw [mul_add, pow_add, mul_assoc _ _ y, mul_comm (f^m), mul_assoc]
    exact I.add_mem (I.mul_mem_left _ hm) (I.mul_mem_left _ hn)
  smul_mem' := by
    rintro r x ⟨m, hm⟩
    exact ⟨m, by rw [smul_eq_mul, mul_left_comm]; exact I.mul_mem_left r hm⟩

def Test (K : Type*) [Field K] [Algebra K P] (J : Ideal P) (f : P) : Prop :=
  let E := P ⧸ J ^ 2
  let q : E →ₐ[K] P ⧸ J := Ideal.Quotient.factorₐ K (Ideal.pow_le_self (by decide))
  ∃ s : E →ₐ[K] E, (∀ x, q (s x) = q x) ∧
    ∀ x, q x = 0 → ∃ y, q y = 0 ∧ s x = Ideal.Quotient.mk (J^2) f * y

variable {A : Type*} [CommRing A] {n : ℕ}

def ratios (a : Fin n → A) (i : Fin n) : Ideal (MvPolynomial (Fin n) A) :=
  Ideal.span (Set.range fun j => C (a i) * X j - C (a j))

def relations (a : Fin n → A) (i : Fin n) :=
  saturate (ratios a i) (C (a i))

theorem main :
    ∀ (K : Type*) [Field K] (A : Type*) [CommRing A] [Algebra K A] [Algebra.Smooth K A]
      (n : ℕ) (a : Fin n → A),
    (∀ i, Algebra.Smooth K (MvPolynomial (Fin n) A ⧸ relations a i)) ↔
    (∀ i, Test K (relations a i) (C (a i))) := by
  sorry

end
end OMA.S_mo_87010
