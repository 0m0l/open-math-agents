import Mathlib

/-!
# Mazur's 15 Rational Elliptic-Curve Torsion Groups and Cyclic/CRT Structure

Source: https://mathoverflow.net/questions/177494 (question body listing the
`15` torsion subgroups of elliptic curves over `ℚ` by Mazur's theorem and the
`4` cases `ℤ/9, ℤ/10, ℤ/12, ℤ/2 × ℤ/8` without positive-rank `ℚ(t)` families).

This statement formalizes four exact finite-group/arithmetic pillars:

1. **Exact Mazur torsion list cardinality (`15`, `4` hard, `11` remaining, `11` skipped).**
2. **CRT equivalence `ZMod 2 × ZMod k ≃+ ZMod (2 * k)` for odd `k`.**
3. **Order `4m`, exponent `2m`, and non-cyclicity of `ZMod 2 × ZMod (2m)` (`m ≥ 1`).**
4. **Why `(ZMod 2)^3` cannot embed in `E[2]` (`card = 8 > 4`, all `2`-torsion).**

What is not formalized: Mazur's torsion theorem itself, modular curves `X_1(N)`,
or Kubert's universal elliptic-curve families over `ℚ(t)`.

Credit: @yhay81
-/

namespace OMA.S_mo_177494

theorem main :
    (let mazur : Finset (ℕ × ℕ) :=
       {(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,12),
        (2,2),(2,4),(2,6),(2,8)}
     let hard : Finset (ℕ × ℕ) := {(1,9),(1,10),(1,12),(2,8)}
     mazur.card = 15 ∧ hard ⊆ mazur ∧ hard.card = 4 ∧ (mazur \ hard).card = 11 ∧
     (∀ p ∈ mazur, p.1 ∣ p.2 ∧ p.1 * p.2 ≤ 16 ∧ (p.1 = 1 ∨ p.1 = 2)) ∧
     ((1, 11) ∉ mazur)) ∧
    (∀ k : ℕ, Odd k → Nonempty ((ZMod 2 × ZMod k) ≃+ ZMod (2 * k))) ∧
    (∀ m : ℕ, 1 ≤ m →
      Nat.card (ZMod 2 × ZMod (2 * m)) = 4 * m ∧
      (∀ x : ZMod 2 × ZMod (2 * m), (2 * m) • x = 0) ∧
      ¬ ∃ g : ZMod 2 × ZMod (2 * m), ∀ x : ZMod 2 × ZMod (2 * m), ∃ r : ℕ, r • g = x) ∧
    (Nat.card (Fin 3 → ZMod 2) = 8 ∧ (4 : ℕ) < 8 ∧
      ∀ x : Fin 3 → ZMod 2, 2 • x = 0) := by
  sorry

end OMA.S_mo_177494
