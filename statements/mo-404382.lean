/-
Integral lattice in noncommutative Hodge theory: 2-periodization and odd-degree obstruction

Source: https://mathoverflow.net/questions/404382
For a smooth projective variety X, the periodic cyclic homology HP(Perf(X))
recovers the 2-periodized de Rham cohomology H_{dR}(X)((u)) (deg u = 2). A
comment asks why topological K-theory could serve as the integral lattice
H_B(X, Z), noting that K-theory / Chern character lands in H^{p, p} (hence
even degrees) and thus misses odd degrees and off-diagonal Hodge classes.

We formalize the exact 2-periodization rank/Euler-characteristic identities and
the odd-degree / off-diagonal Hodge rank obstructions:
1. 2-periodization of graded Betti numbers b : Fin (d + 1) -> N:
   Define bEven b = sum_{2 | k} b k and bOdd b = sum_{2 nmid k} b k. Prove:
   - Total rank: bEven b + bOdd b = sum_k b k;
   - Euler characteristic = superdimension:
       sum_k (-1)^k * (b k : Z) = (bEven b : Z) - (bOdd b : Z)!
2. Odd-degree obstruction on a smooth projective curve of genus g >= 1:
   With Betti numbers b_0 = 1, b_1 = 2g, b_2 = 1:
   - bEven = 2 and bOdd = 2 * g;
   - bEven < bEven + bOdd for every g >= 1 (so any lattice supported only in
     even degrees has strictly smaller rank than H_B(C, Z)!);
   - chi = bEven - bOdd = 2 - 2 * g.
3. Off-diagonal (p, p) Hodge rank deficit:
   For ANY Hodge diamond h : Fin (d + 1) -> Fin (d + 1) -> N,
     sum_p h p p <= sum_p sum_q h p q,
   with STRICT inequality whenever there exist p != q with 0 < h p q
   (for instance h^{1,0} = g > 0 on a curve of genus g >= 1, or h^{2,0} = 1 on
    a surface with p_g >= 1!).

Not formalized: Blanc's semi-topological K-theory construction K^{top}(C) for
dg-categories over C and comparison with topological K-theory K_0^{top}(X).

Conventions: Betti and Hodge numbers live in N (and Z for Euler characteristics).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_404382

/-- Sum of even-degree Betti numbers. -/
def bEven {d : ℕ} (b : Fin (d + 1) → ℕ) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => Even k.val), b k

/-- Sum of odd-degree Betti numbers. -/
def bOdd {d : ℕ} (b : Fin (d + 1) → ℕ) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => ¬ Even k.val), b k

theorem main : (∀ (d : ℕ) (b : Fin (d + 1) → ℕ), bEven b + bOdd b = (∑ k : Fin (d + 1), b k) ∧ (∑ k : Fin (d + 1), (-1 : ℤ) ^ k.val * (b k : ℤ)) = (bEven b : ℤ) - (bOdd b : ℤ)) ∧ (∀ g : ℕ, 1 ≤ g → let b : Fin 3 → ℕ := ![1, 2 * g, 1]; bEven b = 2 ∧ bOdd b = 2 * g ∧ bEven b < bEven b + bOdd b ∧ (bEven b : ℤ) - (bOdd b : ℤ) = 2 - 2 * (g : ℤ)) ∧ (∀ (d : ℕ) (h : Fin (d + 1) → Fin (d + 1) → ℕ), (∑ p : Fin (d + 1), h p p) ≤ (∑ p : Fin (d + 1), ∑ q : Fin (d + 1), h p q) ∧ ((∃ p q : Fin (d + 1), p ≠ q ∧ 0 < h p q) → (∑ p : Fin (d + 1), h p p) < (∑ p : Fin (d + 1), ∑ q : Fin (d + 1), h p q))) := by sorry

end OMA.S_mo_404382
