import Mathlib

/-!
# Effective mu-operators Phi_g
Source: https://mathoverflow.net/questions/258788
The asker wants a description of all total recursive g such that the operator
Phi_g(f)(x) = g(mu y (f(x,y) = 0)) from partial recursive functions of two variables
to partial recursive functions of one variable is effective (in the sense of Rogers/Kleene:
there is a computable map on indices e with Phi_g(phi_e) = phi_(h e)).
Two-variable functions are coded as unary partial functions via Nat.pair.
Claim: the description is "all of them": for every computable g the operator is effective.
-/

namespace OMA.S_mo_258788

/-- The operator Phi_g applied to a (coded two-variable) partial function f. -/
def Phi (g : ℕ → ℕ) (f : ℕ →. ℕ) : ℕ →. ℕ :=
  fun x => (Nat.rfind fun y => (fun m => decide (m = 0)) <$> f (Nat.pair x y)).map g

theorem main : ∀ g : ℕ → ℕ, Computable g → ∃ h : ℕ → ℕ, Computable h ∧
    ∀ e : ℕ, Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code (h e)) =
      Phi g (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e)) := by
  sorry

end OMA.S_mo_258788
