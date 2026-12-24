import Mathlib

/-!
# Coxeter element of the nil-Hecke algebra of S_n acting by divided differences
Source: https://mathoverflow.net/questions/114015
The asker studies the nil-Hecke basis element T_c attached to a Coxeter element c of the symmetric group and
its action on polynomials by BGG-Demazure divided difference operators.
Here the operator d_i F (x) = (F(x) - F(s_i x)) / (x_i - x_{i+1}) acts on arbitrary functions F of a point
x : N -> Q (in particular on polynomial functions), and T_c = d_0 d_1 ... d_{m-1} is the Coxeter element
s_0 s_1 ... s_{m-1} of S_{m+1}.  The claim gives the explicit action of T_c on every function of the last
variable x_m, in particular on every polynomial in x_m: it is (-1)^m times the divided difference
f[x_0, ..., x_m] in its Lagrange form.
-/

namespace OMA.S_mo_114015

/-- The divided difference (BGG-Demazure) operator for the simple reflection `s_i = (i, i+1)`. -/
noncomputable def divDiff (i : ℕ) (F : (ℕ → ℚ) → ℚ) : (ℕ → ℚ) → ℚ :=
  fun x => (F x - F (x ∘ Equiv.swap i (i + 1))) / (x i - x (i + 1))

/-- The nil-Hecke element of the Coxeter element `s_0 s_1 ... s_{m-1}`: `d_0 (d_1 (... (d_{m-1} F)))`. -/
noncomputable def coxeterOp (m : ℕ) (F : (ℕ → ℚ) → ℚ) : (ℕ → ℚ) → ℚ :=
  (List.range m).foldr (fun i G => divDiff i G) F

theorem main : ∀ (m : ℕ) (f : ℚ → ℚ) (x : ℕ → ℚ), Set.InjOn x (Finset.range (m + 1) : Set ℕ) →
    coxeterOp m (fun y => f (y m)) x =
      (-1) ^ m * ∑ k ∈ Finset.range (m + 1),
        f (x k) / ∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j) := by
  sorry

end OMA.S_mo_114015
