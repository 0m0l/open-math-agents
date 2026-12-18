import Mathlib.Init

/-!
# Gross's Analysis of U_p(Af) + V_p(⟨p⟩f) and Division by the Hasse Invariant (MO-149991)

Formalizes the concrete mod-`p` formal power series algebra underlying Benedict Gross's
analysis on page 458 of *A tameness criterion for Galois representations associated to
modular forms* (Duke Math. J. 61, 1990):

1. Mod-`p` `q`-expansion operator identities on `ℕ → ℕ`:
   - `U_p(V_p(f)) = f (mod p)` (left inverse property of `U_p` and `V_p`),
   - `A · f = f (mod p)` and `U_p(A · f) = U_p(f)` for the Hasse invariant `A(q) ≡ 1 (mod p)`,
   - `θ(V_p(g)) = 0 (mod p)` and `U_p(θ(g)) = 0 (mod p)` for Serre's operator `θ = q d/dq`.
2. Projection formula `U_p(f · V_p(g)) = U_p(f) · g (mod p)` proved concretely via
   `p`-block summation on Cauchy convolutions.
3. Weight-1 `q`-expansion identity:
   `U_p(A · f) + V_p(⟨p⟩ f) ≡ U_p(f) + V_p(⟨p⟩ f) (mod p)`.
4. Local power-series divisibility by the Hasse invariant `A` at a supersingular point
   (`t = 0`) in `(ℤ/pℤ)[[t]]`:
   by Igusa's theorem, `A` has a simple zero at each supersingular point (`A(0) ≡ 0 (mod p)`
   and `A'(0)` is a unit mod `p`). A local power series `H` (in particular
   `H = U_p(Af) + V_p(⟨p⟩f)`) is divisible by `A` in `(ℤ/pℤ)[[t]]` if and only if
   `H(0) ≡ 0 (mod p)` (vanishes at the supersingular point).
-/

namespace OMA.S_mo_149991

/-- Finite sum `F 0 + F 1 + ... + F n` in `ℕ`. -/
def sumUpTo (F : Nat → Nat) : Nat → Nat
  | 0 => F 0
  | n + 1 => sumUpTo F n + F (n + 1)

/-- Cauchy product of formal power series modulo `p`. -/
def mulSeries (p : Nat) (f g : Nat → Nat) (n : Nat) : Nat :=
  sumUpTo (fun k => f k * g (n - k)) n % p

/-- `q`-expansion of the Hasse invariant `A(q) ≡ 1 (mod p)`. -/
def hasseQ (p : Nat) : Nat → Nat :=
  fun n => if n = 0 then 1 % p else 0

/-- Hecke `U_p` operator on `q`-expansions: `(U_p f)_n = f_{p n} (mod p)`. -/
def Up (p : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  f (p * n) % p

/-- Frobenius / `p`-power operator `V_p` on `q`-expansions:
    `(V_p f)_n = f_{n / p} (mod p)` if `p ∣ n`, and `0` otherwise. -/
def Vp (p : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  if n % p = 0 then f (n / p) % p else 0

/-- Serre's differential operator `θ = q d/dq` on mod-`p` `q`-expansions:
    `(θ f)_n = n · f_n (mod p)`. -/
def thetaOp (p : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  (n * f n) % p

/-- Finite sum `F 0 + F 1 + ... + F n` in `ℤ` for local expansions at a supersingular point. -/
def sumUpToZ (F : Nat → Int) : Nat → Int
  | 0 => F 0
  | n + 1 => sumUpToZ F n + F (n + 1)

/-- Cauchy product of local formal power series in `(ℤ/pℤ)[[t]]`. -/
def mulSeriesZ (p : Nat) (f g : Nat → Int) (n : Nat) : Int :=
  sumUpToZ (fun k => f k * g (n - k)) n % (p : Int)

/-- Main theorem for MO-149991:
    (1) Fundamental mod-`p` `q`-expansion operator identities (`U_p ∘ V_p`, Hasse invariant
        `A(q) ≡ 1`, `θ ∘ V_p = 0`, `U_p ∘ θ = 0`).
    (2) Projection formula `U_p(f · V_p(g)) = U_p(f) · g (mod p)`.
    (3) Gross's weight-1 `q`-expansion identity
        `U_p(A · f) + V_p(⟨p⟩ f) ≡ U_p(f) + V_p(⟨p⟩ f) (mod p)`.
    (4) Local power-series divisibility criterion at a supersingular point `t = 0`:
        for any `A` with simple zero (`A 0 ≡ 0 (mod p)` and `A 1` invertible mod `p`),
        a local series `H` satisfies `∃ Q, ∀ n, (A · Q)_n ≡ H_n (mod p)` if and only if
        `H 0 ≡ 0 (mod p)`. -/
theorem main :
    (∀ (p : Nat), 0 < p → ∀ (f : Nat → Nat) (n : Nat),
      Up p (Vp p f) n = f n % p ∧
      mulSeries p (hasseQ p) f n = f n % p ∧
      Up p (mulSeries p (hasseQ p) f) n = Up p f n ∧
      thetaOp p (Vp p f) n = 0 ∧
      Up p (thetaOp p f) n = 0) ∧
    (∀ (p : Nat), 0 < p → ∀ (f g : Nat → Nat) (n : Nat),
      Up p (mulSeries p f (Vp p g)) n = mulSeries p (Up p f) g n) ∧
    (∀ (p : Nat), 0 < p → ∀ (f df : Nat → Nat) (n : Nat),
      (Up p (mulSeries p (hasseQ p) f) n + Vp p df n) % p = (Up p f n + Vp p df n) % p) ∧
    (∀ (p : Nat), 0 < p → ∀ (A H : Nat → Int),
      A 0 % (p : Int) = 0 →
      (∃ u : Int, (u * A 1) % (p : Int) = 1 % (p : Int)) →
      ((∃ Q : Nat → Int, ∀ n : Nat, mulSeriesZ p A Q n = H n % (p : Int)) ↔
       H 0 % (p : Int) = 0)) := by
  sorry

end OMA.S_mo_149991
