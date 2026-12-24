import Mathlib.Data.ZMod.Basic

/-!
# $\ell$-Ordinarity of Bianchi Modular Forms, Langlands Base Change, and CM Obstructions

For a classical weight-2 Hecke eigenform $f \in S_2(\Gamma_1(N))$ with rational Fourier coefficients
$a_f(\ell) \in \mathbb{Z}$, $f$ is called $\ell$-ordinary if $a_f(\ell)$ is an $\ell$-adic unit
(i.e. $\ell \nmid a_f(\ell)$). For non-CM classical eigenforms, the set of $\ell$-ordinary primes
has Dirichlet density $1$, whereas for CM forms it has density $1/2$.

For a Bianchi modular form $F$ of parallel weight $(2, 2)$ over an imaginary quadratic field $K$,
the analogous density-$1$ statement fails in general (and already fails for base-change Bianchi
forms attached to CM classical forms), and the inert-prime arithmetic behaves differently from
the split/classical case. This file formalizes from first principles:
1. **Hasse--Ramanujan $\ell$-ordinarity criterion (classical/split vs. Bianchi inert)**:
   - For $\ell \ge 5$ and $a \in \mathbb{Z}$ with $a^2 \le 4\ell$ (classical $S_2(\Gamma_0(N))$
     and Bianchi split primes $N(\mathfrak{p}) = \ell$), $\ell \nmid a \iff a \ne 0$.
   - For an inert prime $\mathfrak{p} = (\ell)$ ($N(\mathfrak{p}) = \ell^2$) with $a^2 \le 4\ell^2$,
     non-ordinarity $\ell \mid a$ does not force $a = 0$, instead classifying into the five values
     $a \in \{-2\ell, -\ell, 0, \ell, 2\ell\}$.
2. **Langlands base change $\mathrm{BC}_{K/\mathbb{Q}}$**:
   - At a split prime, $a_{\mathrm{BC}}(\mathfrak{p}) = a_f(\ell)$; at an inert prime,
     $a_{\mathrm{BC}}(\mathfrak{p}) = a_f(\ell)^2 - 2\ell$.
   - For every prime $\ell$, base change preserves $\ell$-ordinarity
     (`IsLOrdinary l (baseChangeCoeff l isSplit a) ↔ IsLOrdinary l a`) and preserves the
     Hasse--Ramanujan bound (`a^2 ≤ 4l → (a^2 - 2l)^2 ≤ 4l^2`).
3. **First-principles CM Bianchi counterexample ($E : y^2 = x^3 - x$ base-changed to $\mathbb{Q}(i)$)**:
   - By exact point counting over $\mathbb{F}_\ell$, for every prime $\ell \equiv 3 \pmod 4$,
     the Frobenius trace vanishes (`traceE l = 0`), the inert base-change Bianchi Hecke
     eigenvalue is $-2\ell \ne 0$ and fails to be $\ell$-ordinary; moreover, there are infinitely
     many such non-ordinary primes $\ell \equiv 3 \pmod 4$.
   - By contrast, at the split primes $\ell = 5, 13, 17$ ($\ell \equiv 1 \pmod 4$), the base-change
     Bianchi eigenform is $\ell$-ordinary with non-zero traces `traceE 5 = -2`, `traceE 13 = 6`,
     and `traceE 17 = 2`.
-/

namespace OMA.S_mo_390059

/-- A rational Hecke eigenvalue `a : Int` is `l`-ordinary if it is an `l`-adic unit,
i.e., not divisible by `l`. -/
def IsLOrdinary (l : Nat) (a : Int) : Prop :=
  ¬ ((l : Int) ∣ a)

/-- Langlands base-change Hecke eigenvalue at an unramified prime $\mathfrak{p} \mid \ell$ of an
imaginary quadratic field $K$: $a_f(\ell)$ if $\ell$ splits in $K$, and $a_f(\ell)^2 - 2\ell$ if
$\ell$ is inert in $K$. -/
def baseChangeCoeff (l : Nat) (isSplit : Bool) (a : Int) : Int :=
  if isSplit then a else a * a - 2 * (l : Int)

/-- Number of solutions $y \in \{0, \dots, l - 1\}$ to $y^2 + x \equiv x^3 \pmod{l}$
(i.e. $y^2 \equiv x^3 - x \pmod{l}$) for a given $x$. -/
def countY (l x : Nat) : Nat :=
  (List.range l).countP (fun y => (y * y + x) % l == (x * x * x) % l)

/-- Number of affine $\mathbb{F}_l$-rational points on the CM elliptic curve $E : y^2 = x^3 - x$. -/
def countAffineE (l : Nat) : Nat :=
  ((List.range l).map (countY l)).sum

/-- Frobenius trace $a_E(l) = l - \#E^{\mathrm{aff}}(\mathbb{F}_l)$ of the weight-2 CM eigenform
$f \in S_2(\Gamma_0(32))$ attached to $E : y^2 = x^3 - x$. -/
def traceE (l : Nat) : Int :=
  (l : Int) - (countAffineE l : Int)

theorem main :
    ((∀ (l : Nat) (a : Int), 5 ≤ l → a * a ≤ 4 * (l : Int) →
        (IsLOrdinary l a ↔ a ≠ 0)) ∧
      (∀ (l : Nat) (a : Int), 1 ≤ l → a * a ≤ 4 * ((l : Int) * l) →
        (¬ IsLOrdinary l a ↔
          a = -2 * (l : Int) ∨ a = -(l : Int) ∨ a = 0 ∨ a = (l : Int) ∨ a = 2 * (l : Int)))) ∧
    ((∀ (l : Nat) (isSplit : Bool) (a : Int), Nat.Prime l →
        (IsLOrdinary l (baseChangeCoeff l isSplit a) ↔ IsLOrdinary l a)) ∧
      (∀ (l : Nat) (a : Int), a * a ≤ 4 * (l : Int) →
        baseChangeCoeff l true a * baseChangeCoeff l true a ≤ 4 * (l : Int) ∧
        baseChangeCoeff l false a * baseChangeCoeff l false a ≤ 4 * ((l : Int) * l))) ∧
    ((∀ l : Nat, Nat.Prime l → l % 4 = 3 →
        traceE l = 0 ∧
        baseChangeCoeff l false (traceE l) = -2 * (l : Int) ∧
        ¬ IsLOrdinary l (baseChangeCoeff l false (traceE l))) ∧
      (∀ N : Nat, ∃ l : Nat, N ≤ l ∧ Nat.Prime l ∧ l % 4 = 3 ∧
        ¬ IsLOrdinary l (baseChangeCoeff l false (traceE l))) ∧
      (traceE 5 = -2 ∧ IsLOrdinary 5 (baseChangeCoeff 5 true (traceE 5)) ∧
        traceE 13 = 6 ∧ IsLOrdinary 13 (baseChangeCoeff 13 true (traceE 13)) ∧
        traceE 17 = 2 ∧ IsLOrdinary 17 (baseChangeCoeff 17 true (traceE 17)))) := by
  sorry

end OMA.S_mo_390059
