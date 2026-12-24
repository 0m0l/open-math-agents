import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace OMA.S_mo_457572

/-!
# Vanishing Fourier Coefficients in Hida Families and CM (mo-457572)

Let $F = \sum_{n=1}^{\infty} a_n(T) q^n$ be a normalized $p$-ordinary Hecke eigenform
(Hida family) with Fourier coefficients in a commutative ring $R$ (such as the Iwasawa
algebra $\mathbb{Z}_p[[T]]$). The question asks whether the existence of an integer
$n \ge 1$ with $a_n(T) = 0$ forces $F$ to have complex multiplication (CM), noting
that the converse holds at all primes inert in the CM quadratic field.

We formalize both directions and the sharp negative answer:
1. (Converse) If $2$ is a non-zero-divisor in $R$ and $F$ has CM by a quadratic
   character $\eta$ of modulus $D$, then $a_\ell = 0$ for every inert prime
   $\ell \nmid D$ with $\eta(\ell) = -1$.
2. (Negative answer via primitive quadratic twist) For any $p$-ordinary Hecke
   eigenform $F$ of tame level $N$ over $R$ and any odd prime $q \neq p$, the
   quadratic twist $G = F \otimes \left(\frac{\cdot}{q}\right)$ is a $p$-ordinary
   Hecke eigenform of tame level $N q$ whose Fourier coefficients vanish on all
   multiples of $q$ (in particular $a_q(G) = 0$), while $G$ has CM if and only if
   $F$ has CM. Thus every non-CM Hida family produces a non-CM twisted Hida family
   with vanishing Fourier coefficients.
3. (Concrete existence) For every prime $p$, there exists a non-CM $p$-ordinary
   Hecke eigenform over $\mathbb{Z}$ with a vanishing Fourier coefficient $a_n = 0$
   ($n \ge 1$).
-/

/-- A normalized $p$-ordinary Hecke eigenform (Hida family $q$-expansion) of tame
level $N$ with Fourier coefficients in a commutative ring $R$. -/
structure HidaEigenform (R : Type*) [CommRing R] (p N : ℕ) where
  /-- The $n$-th Fourier coefficient $a_n$. -/
  coeff : ℕ → R
  /-- The central character / diamond operator value at good primes. -/
  nebentypus : ℕ → R
  /-- Normalization $a_1 = 1$. -/
  coeff_one : coeff 1 = 1
  /-- Hecke multiplicativity $a_{mn} = a_m a_n$ for coprime $m, n$. -/
  coeff_mul_coprime : ∀ {m n : ℕ}, Nat.Coprime m n → coeff (m * n) = coeff m * coeff n
  /-- Hecke prime-power recurrence at primes $\ell \nmid N p$. -/
  hecke_prime_pow :
    ∀ ⦃ℓ : ℕ⦄, Nat.Prime ℓ → ¬ ℓ ∣ N * p → ∀ r : ℕ,
      coeff (ℓ ^ (r + 2)) = coeff ℓ * coeff (ℓ ^ (r + 1)) - nebentypus ℓ * coeff (ℓ ^ r)
  /-- $p$-ordinarity: $a_p$ is a unit in $R$. -/
  p_ordinary : IsUnit (coeff p)

/-- A nontrivial quadratic Dirichlet-type character $\eta : \mathbb{N} \to \mathbb{Z}$
of modulus $D$, taking values in $\{-1, 1\}$ on integers coprime to $D$, vanishing off
them, and taking the value $-1$ on infinitely many primes (inert primes). -/
def IsQuadraticCharMod (η : ℕ → ℤ) (D : ℕ) : Prop :=
  η 1 = 1 ∧
  (∀ m n : ℕ, η (m * n) = η m * η n) ∧
  (∀ n : ℕ, ¬ Nat.Coprime n D → η n = 0) ∧
  (∀ n : ℕ, Nat.Coprime n D → η n = 1 ∨ η n = -1) ∧
  (∀ M : ℕ, ∃ ℓ : ℕ, M < ℓ ∧ Nat.Prime ℓ ∧ ¬ ℓ ∣ D ∧ η ℓ = -1)

/-- Complex multiplication of a Hecke eigenform $F$ by a quadratic character $\eta$
of modulus $D$: $\eta(\ell) a_\ell = a_\ell$ for all primes $\ell \nmid D$. -/
def HasCMBy {R : Type*} [CommRing R] {p N : ℕ}
    (F : HidaEigenform R p N) (η : ℕ → ℤ) (D : ℕ) : Prop :=
  ∀ ℓ : ℕ, Nat.Prime ℓ → ¬ ℓ ∣ D → (η ℓ : R) * F.coeff ℓ = F.coeff ℓ

/-- A Hecke eigenform has CM if it is fixed under twisting by some nontrivial
quadratic character $\eta$. -/
def HasCM {R : Type*} [CommRing R] {p N : ℕ} (F : HidaEigenform R p N) : Prop :=
  ∃ (D : ℕ) (η : ℕ → ℤ), IsQuadraticCharMod η D ∧ HasCMBy F η D

/-- Main theorem for mo-457572: CM implies vanishing at all inert primes, while the
converse fails via primitive quadratic twists $F \otimes (\cdot/q)$ at any odd prime
$q \neq p$, which preserve $p$-ordinarity and CM status while forcing $a_q = 0$. -/
theorem main :
    (∀ {R : Type*} [CommRing R] {p N D : ℕ} (F : HidaEigenform R p N) (η : ℕ → ℤ),
      (∀ x : R, (2 : R) * x = 0 → x = 0) →
      HasCMBy F η D →
      ∀ ℓ : ℕ, Nat.Prime ℓ → ¬ ℓ ∣ D → η ℓ = -1 → F.coeff ℓ = 0) ∧
    (∀ {R : Type*} [CommRing R] {p N q : ℕ} (F : HidaEigenform R p N),
      Nat.Prime p → Nat.Prime q → q ≠ 2 → q ≠ p →
      ∃ G : HidaEigenform R p (N * q),
        (∀ n : ℕ, q ∣ n → G.coeff n = 0) ∧
        (HasCM G ↔ HasCM F)) ∧
    (∀ p : ℕ, Nat.Prime p →
      ∃ (N : ℕ) (G : HidaEigenform ℤ p N),
        (∃ n : ℕ, 1 ≤ n ∧ G.coeff n = 0) ∧ ¬ HasCM G) := by
  sorry

end OMA.S_mo_457572
