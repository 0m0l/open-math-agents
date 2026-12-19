import Mathlib

/-!
https://mathoverflow.net/questions/52539

Do two minimal complex matrix realizations with the same right pole data
have similar state and input matrices under a single change of state basis?
Matrices act on coordinate spaces. Minimality is reachability and observability.
For the transfer matrix D+C(zI−A)⁻¹B and a polynomial input p, tail k is the
coefficient of z^(−k−1) in its product with p at infinity. The constant D
contributes only a polynomial. A rational vector has pole order at most r at
a when multiplication by (z−a)^r and some polynomial nonzero at a makes it
polynomial. We test this by vanishing of all strictly negative coefficients.
Polynomial directions suffice since only finitely many Taylor coefficients of
a holomorphic direction affect its polar part. A common zero of a direction
can be factored out, shifting both orders equally.
Already answered at the source, without proof: there is no posted answer, but
the asker later commented that the answer is yes, found after asking, and gave
no argument. This pair supplies the proof.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_52539
open Polynomial
noncomputable section

abbrev V (n : ℕ) := Fin n → ℂ

structure System (n m : ℕ) where
  A : Module.End ℂ (V n)
  B : V m →ₗ[ℂ] V n
  C : V n →ₗ[ℂ] V m
  D : Module.End ℂ (V m)

variable {n m : ℕ}

def reach (s : System n m) : (ℕ →₀ V m) →ₗ[ℂ] V n :=
  Finsupp.lsum ℂ fun i => (s.A ^ i).comp s.B

def Minimal (s : System n m) : Prop :=
  Function.Surjective (reach s) ∧ ∀ x, (∀ k : ℕ, s.C ((s.A ^ k) x) = 0) → x = 0

def tailCoeff (s : System n m) (p : ℕ →₀ V m) (k : ℕ) : V m :=
  p.sum fun i v => s.C ((s.A ^ (k+i)) (s.B v))

def poleAtMost (s : System n m) (p : ℕ →₀ V m) (a : ℂ) (r : ℕ) : Prop :=
  ∃ q : ℂ[X], q.eval a ≠ 0 ∧ ∀ k : ℕ,
    (q * (X - Polynomial.C a)^r).sum (fun j c => c • tailCoeff s p (k+j)) = 0

theorem main : ∀ {n m : ℕ} (s t : System n m), Minimal s → Minimal t →
    (∀ (p : ℕ →₀ V m) (a : ℂ) (r : ℕ), poleAtMost s p a r ↔ poleAtMost t p a r) →
    ∃ N : V n ≃ₗ[ℂ] V n, (∀ x, N (t.A x) = s.A (N x)) ∧
      ∀ u, N (t.B u) = s.B u := by sorry

end
end OMA.S_mo_52539
