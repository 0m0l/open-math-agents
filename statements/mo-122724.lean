import Mathlib.Init

namespace OMA.S_mo_122724

/-- Alternating sign (-1)^n in Int. -/
def signPow (n : Nat) : Int :=
  if n % 2 = 0 then 1 else -1

/-- Action of S = [[0, -1], [1, 0]] on Sym^w(Z^2) in homogeneous coordinates
    P(X, Y) = sum_{j=0}^w p(j) X^j Y^{w-j}: (P |_S)(X, Y) = P(-Y, X). -/
def actS (w : Nat) (p : Nat → Int) (m : Nat) : Int :=
  if m ≤ w then signPow (w - m) * p (w - m) else 0

/-- Action of complex conjugation iota = [[-1, 0], [0, 1]] on Sym^w(Z^2):
    (P |_iota)(X, Y) = P(-X, Y), splitting period cohomology into Omega^+ and Omega^-. -/
def actConj (p : Nat → Int) (m : Nat) : Int :=
  signPow m * p m

/-- Doubled even (+1) eigenspace component of a period polynomial (Omega^+ part). -/
def evenPart (p : Nat → Int) (m : Nat) : Int :=
  p m + actConj p m

/-- Doubled odd (-1) eigenspace component of a period polynomial (Omega^- part). -/
def oddPart (p : Nat → Int) (m : Nat) : Int :=
  p m - actConj p m

/-- Finite sum F(0) + F(1) + ... + F(n) in Int. -/
def sumUpTo (F : Nat → Int) : Nat → Int
  | 0 => F 0
  | n + 1 => sumUpTo F n + F (n + 1)

/-- Integral Eichler-Shimura / Haberland period pairing on Sym^w(Z^2). -/
def periodPairing (w : Nat) (p q : Nat → Int) : Int :=
  sumUpTo (fun j => signPow j * p j * q (w - j)) w

/-- Main theorem for mo-122724 (Periods of modular forms in H^1(X(N), Sym^{k-2} L)):
    Part 1: Involutive properties of S and complex conjugation iota on Sym^{2d}(Z^2),
            and exact commutation S * iota = iota * S.
    Part 2: Exact Omega^+ / Omega^- eigenspace decomposition (evenPart / oddPart),
            parity support separation, and preservation of the Eichler-Shimura
            period relation (1 + S) P = 0 on both eigenspaces.
    Part 3: Symmetry, S-invariance, iota-invariance, orthogonality of opposite
            eigenspaces, and bilinear period-scaling law for the Eichler-Shimura pairing.
    Part 4: Forced central critical period vanishing p(d) = 0 under (1 + S) p = 0
            when d is even (weight k = 2d + 2 = 2 mod 4), and automatic vanishing of
            (1 + S) p at j = d when d is odd (weight k = 0 mod 4). -/
theorem main :
    (∀ (d : Nat) (p : Nat → Int) (m : Nat),
      (m ≤ 2 * d → actS (2 * d) (actS (2 * d) p) m = p m) ∧
      actConj (actConj p) m = p m ∧
      actS (2 * d) (actConj p) m = actConj (actS (2 * d) p) m) ∧
    (∀ (d : Nat) (p : Nat → Int) (m : Nat),
      evenPart p m + oddPart p m = 2 * p m ∧
      actConj (evenPart p) m = evenPart p m ∧
      actConj (oddPart p) m = -(oddPart p m) ∧
      (m % 2 = 1 → evenPart p m = 0) ∧
      (m % 2 = 0 → oddPart p m = 0) ∧
      ((∀ j : Nat, p j + actS (2 * d) p j = 0) →
        evenPart p m + actS (2 * d) (evenPart p) m = 0 ∧
        oddPart p m + actS (2 * d) (oddPart p) m = 0)) ∧
    ((∀ (d : Nat) (p q : Nat → Int),
        periodPairing (2 * d) p q = periodPairing (2 * d) q p ∧
        periodPairing (2 * d) (actS (2 * d) p) (actS (2 * d) q) = periodPairing (2 * d) p q ∧
        periodPairing (2 * d) (actConj p) (actConj q) = periodPairing (2 * d) p q ∧
        ((∀ j : Nat, actConj p j = p j) → (∀ j : Nat, actConj q j = -(q j)) →
          periodPairing (2 * d) p q = 0)) ∧
     (∀ (w : Nat) (c1 c2 : Int) (p q : Nat → Int),
        periodPairing w (fun m => c1 * p m) (fun m => c2 * q m) =
          c1 * c2 * periodPairing w p q)) ∧
    (∀ (d : Nat) (p : Nat → Int),
      (d % 2 = 0 → p d + actS (2 * d) p d = 0 → p d = 0) ∧
      (d % 2 = 1 → p d + actS (2 * d) p d = 0)) := by
  sorry

end OMA.S_mo_122724
