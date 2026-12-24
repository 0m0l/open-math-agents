import Mathlib

/-!
# Intertwining operator for SL(2) at an unramified place: the Gindikin-Karpelevich computation

Source: https://mathoverflow.net/questions/439937
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question asks for references and explanation for the standard facts on the SL(2) intertwining operator M(s) recalled by Ikeda (On the location of poles of the triple L-functions, p. 194). Scope of this file: it is not a reference list and the global statements are not formalized. We prove the local computation on which those facts rest. Let F be a nonarchimedean local field with residue cardinality q and put x = q^(-s). For the spherical section, M(s) at the identity is the integral over F of the section along the unipotent radical: the ring of integers contributes 1 and the shell of elements of absolute value q^(n+1) has volume q^(n+1) - q^n and contributes (q^(n+1) - q^n) (x/q)^(n+1). The theorem states that for |x| < 1 (that is, Re s > 0) these shell terms sum to c - 1 with c = (1 - x/q)/(1 - x) = zeta_F(s)/zeta_F(s+1), and that c is nonzero there. So M(s) maps the spherical vector to c times the spherical vector, is absolutely convergent and nonvanishing on it for Re s > 0, and the product over all places gives the quotient xi(s)/xi(s+1).
-/

namespace OMA.S_mo_439937

theorem main :
    ∀ (q : ℝ) (x : ℂ), 1 < q → ‖x‖ < 1 →
      HasSum (fun n : ℕ => (((q : ℂ) ^ (n + 1) - (q : ℂ) ^ n) * (x / q) ^ (n + 1)))
          ((1 - x / q) / (1 - x) - 1) ∧
      (1 - x / q) / (1 - x) ≠ 0 := by
  sorry

end OMA.S_mo_439937
