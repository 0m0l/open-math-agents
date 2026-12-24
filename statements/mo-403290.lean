import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.ZMod.Basic

namespace OMA.S_mo_403290

/-!
# Counting Cuspidal Representations via Polynomials and Coxeter Tori (MO 403290)

By Deligne--Lusztig theory, regular semisimple cuspidal classes in a finite reductive group
correspond to regular Frobenius orbits in an elliptic Coxeter torus $T \cong \mathbb{Z}/M\mathbb{Z}$
with Frobenius action $F(x) = \alpha x \pmod M$ of period $h$.

1. **Uniform Coxeter Torus Möbius Inversion**: For any $M \ge 1$, $\alpha \in \mathbb{Z}$, and
   $h \ge 1$ with $\alpha^h \equiv 1 \pmod M$, the fixed-point count of $F^k$ is
   $\gcd(|\alpha^k - 1|, M)$, the regular element count is
   $\sum_{d \mid h} \mu(d) \gcd(|\alpha^{h/d} - 1|, M)$, and $h$ divides this count.
2. **Type $A_{n-1}$ ($\mathrm{GL}_n(\mathbb{F}_q)$, Zelevinsky)**: For $q, n \ge 2$,
   $|\mathrm{Reg}(q^n - 1, q, n)| = \sum_{d \mid n} \mu(d) q^{n/d} = n \cdot I_q(n)$,
   matching monic irreducible degree-$n$ polynomials over $\mathbb{F}_q$.
3. **Adjoint Type $A_{n-1}$ ($\mathrm{PGL}_n(\mathbb{F}_q)$ / dual $\mathrm{SL}_n(\mathbb{F}_q)$)**:
   Norm-$1$ regular orbits in $M = (q^n - 1)/(q - 1)$ are counted by
   $\sum_{d \mid n} \mu(d) \frac{q^{n/d} - 1}{q - 1} \gcd(q - 1, d)$, specializing at $n = 2$
   to $q/2$ ($q$ even) and $(q - 1)/2$ ($q$ odd).
4. **Twisted Type ${}^2 A_{n-1}$ ($\mathrm{U}_n(\mathbb{F}_q)$, odd $n \ge 3$, Ennola duality)**:
   Regular orbits in $M = q^n + 1$ under $F(x) = -qx$ have exact count $n \cdot I_q(n)$,
   coinciding with $\mathrm{GL}_n(\mathbb{F}_q)$.
5. **Type $C_n / B_n$ ($\mathrm{Sp}_{2n}(\mathbb{F}_q)$ / $\mathrm{SO}_{2n+1}(\mathbb{F}_q)$,
   Carlitz--Meyn self-reciprocal degree-$2n$ irreducible polynomials)**:
   Regular orbits in $M = q^n + 1$ under $F(x) = qx$ of period $2n$ satisfy the exact
   closed formula splitting odd divisors of $n$ from the even-divisor $\gcd(q - 1, 2)$ term.
-/

/-- Fixed points of $F^k : x \mapsto \alpha^k x$ in the cyclic torus $\mathbb{Z}/M\mathbb{Z}$. -/
def coxeterFixedSet (M : ℕ) [NeZero M] (α : ℤ) (k : ℕ) : Finset (ZMod M) :=
  Finset.univ.filter fun x : ZMod M => ((α : ZMod M) ^ k - 1) * x = 0

/-- Regular elements in $\mathbb{Z}/M\mathbb{Z}$ under $F : x \mapsto \alpha x$ of exact period $h$. -/
def coxeterRegularSet (M : ℕ) [NeZero M] (α : ℤ) (h : ℕ) : Finset (ZMod M) :=
  Finset.univ.filter fun x : ZMod M =>
    ∀ k ∈ Finset.range h, 0 < k → ((α : ZMod M) ^ k - 1) * x ≠ 0

/-- Numerator $n \cdot I_q(n) = \sum_{d \mid n} \mu(d) q^{n/d}$ of the monic irreducible
polynomial count of degree $n$ over $\mathbb{F}_q$. -/
def irredPolyCountNum (q n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * (q ^ (n / d) : ℤ)

theorem main :
    -- Part 1: Uniform Deligne-Lusztig Coxeter torus fixed-point count, Mobius inversion, and orbit divisibility
    (∀ (M : ℕ) [NeZero M] (α : ℤ) (h : ℕ), 1 ≤ h → (α : ZMod M) ^ h = 1 →
      (∀ k : ℕ, (coxeterFixedSet M α k).card = Nat.gcd (α ^ k - 1).natAbs M) ∧
      ((coxeterRegularSet M α h).card : ℤ) =
        ∑ d ∈ h.divisors,
          (ArithmeticFunction.moebius d : ℤ) * (Nat.gcd (α ^ (h / d) - 1).natAbs M : ℤ) ∧
      h ∣ (coxeterRegularSet M α h).card) ∧
    -- Part 2: GL_n(F_q) (Zelevinsky's proposition)
    (∀ (q n : ℕ), 2 ≤ q → 2 ≤ n →
      ∀ [NeZero (q ^ n - 1)],
        ((coxeterRegularSet (q ^ n - 1) (q : ℤ) n).card : ℤ) = irredPolyCountNum q n) ∧
    -- Part 3: PGL_n(F_q) / dual SL_n(F_q) (norm-1 irreducible polynomials)
    (∀ (q n : ℕ), 2 ≤ q → 1 ≤ n →
      (∀ k : ℕ, k ∣ n →
        Nat.gcd (q ^ k - 1) ((q ^ n - 1) / (q - 1)) =
          ((q ^ k - 1) / (q - 1)) * Nat.gcd (q - 1) (n / k)) ∧
      (∀ [NeZero ((q ^ n - 1) / (q - 1))],
        ((coxeterRegularSet ((q ^ n - 1) / (q - 1)) (q : ℤ) n).card : ℤ) =
          ∑ d ∈ n.divisors,
            (ArithmeticFunction.moebius d : ℤ) *
              (((q ^ (n / d) - 1) / (q - 1) * Nat.gcd (q - 1) d : ℕ) : ℤ))) ∧
    (∀ (q : ℕ), 2 ≤ q →
      ∀ [NeZero ((q ^ 2 - 1) / (q - 1))],
        (coxeterRegularSet ((q ^ 2 - 1) / (q - 1)) (q : ℤ) 2).card / 2 =
          if q % 2 = 0 then q / 2 else (q - 1) / 2) ∧
    -- Part 4: U_n(F_q) for odd n >= 3 (Ennola duality coincidence with GL_n(F_q))
    (∀ (q n : ℕ), 2 ≤ q → 3 ≤ n → n % 2 = 1 →
      ∀ [NeZero (q ^ n + 1)],
        ((coxeterRegularSet (q ^ n + 1) (-(q : ℤ)) n).card : ℤ) = irredPolyCountNum q n) ∧
    -- Part 5: Sp_{2n}(F_q) / SO_{2n+1}(F_q) (Carlitz-Meyn self-reciprocal degree-2n polynomials)
    (∀ (q n : ℕ), 2 ≤ q → 1 ≤ n →
      (∀ k : ℕ, k ∣ 2 * n →
        Nat.gcd (q ^ k - 1) (q ^ n + 1) =
          if k ∣ n then Nat.gcd (q - 1) 2 else q ^ (k / 2) + 1) ∧
      (∀ [NeZero (q ^ n + 1)],
        ((coxeterRegularSet (q ^ n + 1) (q : ℤ) (2 * n)).card : ℤ) =
          (∑ d ∈ n.divisors.filter (fun d => d % 2 = 1),
            (ArithmeticFunction.moebius d : ℤ) * ((q ^ (n / d) + 1 : ℕ) : ℤ)) +
          (Nat.gcd (q - 1) 2 : ℤ) *
            ∑ e ∈ n.divisors, (ArithmeticFunction.moebius (2 * e) : ℤ))) := by
  sorry

end OMA.S_mo_403290
