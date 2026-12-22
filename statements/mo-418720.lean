import Mathlib
/-! # Gröbner deformations
https://mathoverflow.net/questions/418720

The two generic fibers are given in their quotient presentations over k(t).
The image of the weighted homogenization of f is t^D f(t^{-w_i} x_i),
where D is the maximum weight in the support of f.
-/
namespace OMA.S_mo_418720
open MvPolynomial
noncomputable section
abbrev F (k : Type*) [Field k] := RatFunc k
abbrev P (k : Type*) [Field k] (d : ℕ) := MvPolynomial (Fin d) (F k)
def subst {k : Type*} [Field k] {d : ℕ} (w : Fin d → ℕ) (a : F k) : P k d →ₐ[F k] P k d := aeval fun i => C (a ^ w i) * X i
def deg {k : Type*} [Field k] {d : ℕ} (w : Fin d → ℕ) (f : MvPolynomial (Fin d) k) := f.support.sup fun m => m.sum fun i n => n * w i
def liftF {k : Type*} [Field k] {d : ℕ} (f : MvPolynomial (Fin d) k) : P k d := map (algebraMap k (F k)) f
def homF {k : Type*} [Field k] {d : ℕ} (w : Fin d → ℕ) (f : MvPolynomial (Fin d) k) : P k d := C ((RatFunc.X : F k) ^ deg w f) * subst w RatFunc.X⁻¹ (liftF f)
theorem main : ∀ (k : Type*) [Field k] (d : ℕ) (w : Fin d → ℕ) (I : Ideal (MvPolynomial (Fin d) k)),
 let A := P k d ⧸ Ideal.span (liftF '' (I.carrier))
 let B := P k d ⧸ Ideal.span (homF w '' (I.carrier))
 ∃ e : A ≃ₐ[F k] B, (∃ g : A ≃ₐ[k] B, ∀ x, g x = e x) ∧ (∃ l : A ≃ₗ[Polynomial k] B, ∀ x, l x = e x) := by sorry
end
end OMA.S_mo_418720
