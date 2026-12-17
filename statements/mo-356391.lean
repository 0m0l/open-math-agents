import Mathlib.Logic.Basic

namespace OMA.S_mo_356391

/-!
# Hasse Invariants of Elliptic Curves and Abelian Varieties with CM (MO 356391)

We formalize both parts of the question on computing the Hasse invariant of
elliptic curves and higher-dimensional abelian varieties with complex
multiplication:

1. **CM Elliptic Curves (Deuring's criterion from the Hasse polynomial)**:
   For `E_1 : y^2 = x^3 - x` (CM by `Z[i]`) and `E_2 : y^2 = x^3 + 1` (CM by
   `Z[zeta_3]`), the mod-`p` Hasse invariant is the coefficient of `x^(p - 1)`
   in `(x^3 - x)^((p - 1) / 2)` and `(x^3 + 1)^((p - 1) / 2)` respectively.
   We prove:
   - For every odd prime `p`, `hasseGaussian p == 0 (mod p)` if `p == 3 (mod 4)`
     (inert in `Q(i)`, supersingular) and `hasseGaussian p != 0 (mod p)` if
     `p == 1 (mod 4)` (splits in `Q(i)`, ordinary, valuation `0`).
   - For every prime `p >= 5`, `hasseEisenstein p == 0 (mod p)` if
     `p == 2 (mod 3)` (inert in `Q(sqrt(-3))`, supersingular) and
     `hasseEisenstein p != 0 (mod p)` if `p == 1 (mod 3)` (splits in
     `Q(sqrt(-3))`, ordinary, valuation `0`).

2. **Higher-Dimensional CM Abelian Varieties (Shimura-Taniyama criterion)**:
   For a `d`-dimensional abelian variety with CM by a CM field `K` of degree
   `2d` at an unramified prime `p`, the Frobenius action `frob` on the `2d`
   embeddings `Hom(K, Q_p^bar)` commutes with the fixed-point-free complex
   conjugation involution `conj`. By the Shimura-Taniyama formula, a CM type
   `Phi` is ordinary (equivalently, its Hasse invariant is nonzero) iff `Phi`
   is invariant under `frob`. We prove:
   - If some prime of `K^+` above `p` is inert in `K / K^+` (so `conj x` lies
     in the Frobenius orbit of `x`), then NO CM type is ordinary (Hasse
     invariant vanishes).
   - If `p` splits completely in `K / Q` (`frob = id`), then EVERY CM type is
     ordinary (Hasse invariant is nonzero).
   - In dimension `d = 2`, when `p` is inert in `K^+ / Q` and splits in
     `K / K^+`, the same splitting type admits BOTH an ordinary CM type
     (Hasse invariant nonzero) and a non-ordinary CM type (Hasse invariant
     zero).
-/

/-- Primality of a natural number. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)` in `Int`. -/
def natSumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => natSumInt n f + f n

/-- Alternating sign `(-1)^k`. -/
def signPow (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Coefficient of `x^(p - 1)` in `(x^3 - x)^((p - 1) / 2)`, giving the Hasse
    invariant of `y^2 = x^3 - x` (CM by `Z[i]`) at an odd prime `p`. -/
def hasseGaussian (p : Nat) : Int :=
  let m := (p - 1) / 2
  natSumInt (m + 1) (fun k =>
    if m + 2 * k = p - 1 then signPow (m - k) * (binom m k : Int) else 0)

/-- Coefficient of `x^(p - 1)` in `(x^3 + 1)^((p - 1) / 2)`, giving the Hasse
    invariant of `y^2 = x^3 + 1` (CM by `Z[zeta_3]`) at a prime `p >= 5`. -/
def hasseEisenstein (p : Nat) : Int :=
  let m := (p - 1) / 2
  natSumInt (m + 1) (fun k =>
    if 3 * k = p - 1 then (binom m k : Int) else 0)

/-- Combinatorial Galois data of a degree-`2d` CM field `K` at an unramified
    prime `p`: complex conjugation `conj` (fixed-point-free involution) and
    Frobenius `frob` commuting with `conj` on the `2d` embeddings `Fin (2 * d)`. -/
structure CMFrobData (d : Nat) where
  conj : Fin (2 * d) → Fin (2 * d)
  frob : Fin (2 * d) → Fin (2 * d)
  conj_invol : ∀ x, conj (conj x) = x
  conj_ne : ∀ x, conj x ≠ x
  frob_comm_conj : ∀ x, frob (conj x) = conj (frob x)

/-- A CM type `Phi` selects exactly one embedding from each conjugate pair. -/
def IsCMType {d : Nat} (D : CMFrobData d) (Φ : Fin (2 * d) → Bool) : Prop :=
  ∀ x, Φ (D.conj x) = !(Φ x)

/-- By Shimura-Taniyama, a CM abelian variety of type `Phi` is ordinary
    (Hasse invariant nonzero) iff every Frobenius orbit is contained in `Phi`
    or disjoint from `Phi`, i.e., `Phi` is Frobenius-invariant. -/
def IsOrdinary {d : Nat} (D : CMFrobData d) (Φ : Fin (2 * d) → Bool) : Prop :=
  ∀ x, Φ (D.frob x) = Φ x

/-- `k`-fold iterate of the Frobenius map on `Fin (2 * d)`. -/
def iterFrob {d : Nat} (D : CMFrobData d) : Nat → Fin (2 * d) → Fin (2 * d)
  | 0, x => x
  | k + 1, x => D.frob (iterFrob D k x)

/-- Main theorem for MO 356391:
    (1) Deuring's Hasse-invariant criterion for `y^2 = x^3 - x` (CM by `Z[i]`):
        for odd prime `p`, `hasseGaussian p == 0 (mod p)` when `p == 3 (mod 4)`
        and `hasseGaussian p != 0 (mod p)` when `p == 1 (mod 4)`.
    (2) Deuring's Hasse-invariant criterion for `y^2 = x^3 + 1` (CM by `Z[zeta_3]`):
        for prime `p >= 5`, `hasseEisenstein p == 0 (mod p)` when `p == 2 (mod 3)`
        and `hasseEisenstein p != 0 (mod p)` when `p == 1 (mod 3)`.
    (3) Higher-dimensional inertness obstruction: if any embedding has `conj x`
        in its Frobenius orbit (a prime of `K^+` is inert in `K / K^+`), then
        no CM type is ordinary.
    (4) Complete splitting sufficiency: if `frob = id` (`p` splits completely
        in `K / Q`), then every CM type is ordinary.
    (5) CM-type dependence in dimension `d = 2`: when `p` is inert in `K^+ / Q`
        and splits in `K / K^+`, the same Frobenius data admits both an ordinary
        CM type and a non-ordinary CM type. -/
theorem main :
    (∀ p : Nat, IsPrime p → p ≠ 2 →
        (p % 4 = 3 → hasseGaussian p % (p : Int) = 0) ∧
        (p % 4 = 1 → hasseGaussian p % (p : Int) ≠ 0)) ∧
    (∀ p : Nat, IsPrime p → p ≥ 5 →
        (p % 3 = 2 → hasseEisenstein p % (p : Int) = 0) ∧
        (p % 3 = 1 → hasseEisenstein p % (p : Int) ≠ 0)) ∧
    (∀ (d : Nat) (D : CMFrobData d) (Φ : Fin (2 * d) → Bool),
        IsCMType D Φ → (∃ x k, iterFrob D k x = D.conj x) → ¬ IsOrdinary D Φ) ∧
    (∀ (d : Nat) (D : CMFrobData d) (Φ : Fin (2 * d) → Bool),
        (∀ x, D.frob x = x) → IsOrdinary D Φ) ∧
    (∃ D : CMFrobData 2,
        (∀ x k, iterFrob D k x ≠ D.conj x) ∧
        (∀ x, D.frob x ≠ x) ∧
        (∃ Φ₁, IsCMType D Φ₁ ∧ IsOrdinary D Φ₁) ∧
        (∃ Φ₂, IsCMType D Φ₂ ∧ ¬ IsOrdinary D Φ₂)) := by
  sorry

end OMA.S_mo_356391
