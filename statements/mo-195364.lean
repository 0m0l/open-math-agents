import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Nat.Factorial.Basic

/-!
# mo-195364: Consequences of the Failure of the $\tau$-Conjecture

Shub and Smale's $\tau$-conjecture concerns the straight-line program (SLP) complexity
of integers and integer polynomials using only ring operations $+, -, \times$ starting from $1$
(or $1$ and $X$).

We formalize core algebraic and number-theoretic consequences of small-SLP representations
and the failure of the $\tau$-conjecture:
1. Functoriality of SLP complexity under ring homomorphisms, and the exact factoring
   consequence: if a multiple $M$ of $m!$ has a $k$-step SLP in $\mathbb{Z}$ and
   $N > 0$ has a divisor $1 < p \le m$ with $N \nmid M$, then $M \bmod N$ is computable
   in $k$ ring operations in $\mathbb{Z}/N\mathbb{Z}$ and $\gcd(|M|, N)$ is a nontrivial
   divisor of $N$.
2. The polynomial-to-factorial $\tau$-conjecture bridge: any polynomial $f \in \mathbb{Z}[X]$
   with a $k$-step SLP, $f(0) \neq 0$, and roots $1, 2, \dots, m$ yields a nonzero integer
   multiple $m! \cdot a = f(0)$ computable by a $(k + 1)$-step integer SLP.
3. Sharp double-exponential growth bound $|n| \le 2^{2^k}$ for $k$-step integer SLPs
   (attained at $2^{2^k}$ in $k + 1$ steps).
4. Sharp exponential degree bound $\deg(f) \le 2^k$ for $k$-step polynomial SLPs
   (attained at $X^{2^k}$ in $k$ steps).
-/

namespace OMA.S_mo_195364

/-- An element `x` of a ring `R` is computable by a straight-line program of length `k`
using only `+`, `-`, `*` starting from `1`. -/
def HasRingSLP {R : Type*} [Ring R] (k : ℕ) (x : R) : Prop :=
  ∃ v : Fin (k + 1) → R,
    v 0 = 1 ∧ v ⟨k, Nat.lt_succ_self k⟩ = x ∧
    ∀ i : Fin k, ∃ a b : Fin (k + 1), a.val ≤ i.val ∧ b.val ≤ i.val ∧
      (v ⟨i.val + 1, by omega⟩ = v a + v b ∨
       v ⟨i.val + 1, by omega⟩ = v a - v b ∨
       v ⟨i.val + 1, by omega⟩ = v a * v b)

/-- A polynomial `f : Polynomial ℤ` is computable by a straight-line program of length `k`
using only `+`, `-`, `*` starting from `1` and `X`. -/
def HasPolySLP (k : ℕ) (f : Polynomial ℤ) : Prop :=
  ∃ v : Fin (k + 2) → Polynomial ℤ,
    v 0 = 1 ∧ v 1 = Polynomial.X ∧ v ⟨k + 1, by omega⟩ = f ∧
    ∀ i : Fin k, ∃ a b : Fin (k + 2), a.val ≤ i.val + 1 ∧ b.val ≤ i.val + 1 ∧
      (v ⟨i.val + 2, by omega⟩ = v a + v b ∨
       v ⟨i.val + 2, by omega⟩ = v a - v b ∨
       v ⟨i.val + 2, by omega⟩ = v a * v b)

/-- Algebraic and number-theoretic consequences of small-SLP representations in the
Shub–Smale $\tau$-conjecture: modular factoring from factorial multiples, polynomial-to-factorial
reduction, and sharp integer growth and polynomial degree bounds. -/
theorem main :
    (∀ {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (k : ℕ) (x : R),
      HasRingSLP k x → HasRingSLP k (φ x)) ∧
    (∀ (k m N p : ℕ) (M : ℤ),
      HasRingSLP k M → (m.factorial : ℤ) ∣ M →
      0 < N → 1 < p → p ≤ m → p ∣ N → ¬ ((N : ℤ) ∣ M) →
      HasRingSLP k (M : ZMod N) ∧
        1 < Nat.gcd M.natAbs N ∧ Nat.gcd M.natAbs N < N ∧ Nat.gcd M.natAbs N ∣ N) ∧
    (∀ (k m : ℕ) (f : Polynomial ℤ),
      HasPolySLP k f → f.eval 0 ≠ 0 →
      (∀ j : ℕ, 1 ≤ j → j ≤ m → f.IsRoot (j : ℤ)) →
      ∃ a : ℤ, a ≠ 0 ∧ f.eval 0 = (m.factorial : ℤ) * a ∧
        HasRingSLP (k + 1) ((m.factorial : ℤ) * a)) ∧
    ((∀ (k : ℕ) (n : ℤ), HasRingSLP k n → |n| ≤ (2 : ℤ) ^ (2 ^ k)) ∧
     (∀ k : ℕ, HasRingSLP (k + 1) ((2 : ℤ) ^ (2 ^ k)))) ∧
    ((∀ (k : ℕ) (f : Polynomial ℤ), HasPolySLP k f → f.natDegree ≤ 2 ^ k) ∧
     (∀ k : ℕ, HasPolySLP k (Polynomial.X ^ (2 ^ k)))) := by
  sorry

end OMA.S_mo_195364
