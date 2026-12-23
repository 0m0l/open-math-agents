import OMAStatements.S_oeis_a382319

-- Problem: A382319: G.f. A(x) satisfies A(x) = x/(1-x) + Sum_{n>=1} A(x^n)^3.
-- Upstream: formal-conjectures statements/oeis-a382319.lean:0 (declaration OMA.S_oeis_a382319.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Proof idea: over ZMod 3, the cube of the mapped polynomial is its Frobenius expansion
-- (ZMod.expand_card), so [x^(3n)] P^3 = a(n) mod 3 by coeff_expand_mul'; simp does the rest.

open Polynomial OMA.S_oeis_a382319

theorem OMA.solution : type_of% @OMA.S_oeis_a382319.main := fun n =>
  (ZMod.natCast_eq_natCast_iff' ..).1 <| by
    simp [A382318, show ∀ (p : ℕ[X]) k, ((p^3).coeff k : ZMod 3) =
      (expand _ 3 (p.map (algebraMap ℕ _))).coeff k by simp [ZMod.expand_card, ← Polynomial.map_pow]]
    omega
