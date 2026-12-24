import Mathlib.Init

/-!
# Unbounded difference of discriminant valuations for a 2-isogenous pair

Source: https://mathoverflow.net/questions/222561

Use the standard quotient of y²=x³+a x²+b x by (0,0), with coefficients
-2a and a²-4b. Isogeny identifies the rational Tate modules. For p≥5 and
(a,b)=(1,p^n), n≥1, both c4 are units and the discriminant orders are
2n and n. Thus even for the same rational representation the difference
is unbounded. Unit c4 guarantees minimality: lowering the discriminant by
an integral change of scale would lower the c4 valuation by at least four,
impossible for an integral model.

The formal statement checks the explicit quotient identities and the
valuations, including two additional families. It uses the standard
Weierstrass formulas as coordinates, without formalizing the general
comparison of Tate modules or a classification of reduction types.
-/

namespace OMA.S_mo_222561

def c4E1 (a b : Int) : Int := 16 * (a * a - 3 * b)

def discE1 (a b : Int) : Int := 16 * b * b * (a * a - 4 * b)

def c4E2 (a b : Int) : Int := c4E1 (-2 * a) (a * a - 4 * b)

def discE2 (a b : Int) : Int := discE1 (-2 * a) (a * a - 4 * b)

def Part2ExplicitTwoIsogeny : Prop :=

  (∀ a b x y : Int, y * y = x * x * x + a * x * x + b * x →
    (y * (x * x - b)) * (y * (x * x - b)) * (x * x) =
      (y * y) * (y * y) * (y * y)
      - 2 * a * (y * y) * (y * y) * (x * x)
      + (a * a - 4 * b) * (y * y) * (x * x) * (x * x)) ∧

  (∀ a b : Int, c4E2 a b = 16 * (a * a + 12 * b)) ∧
  (∀ a b : Int, discE2 a b = 256 * b * (a * a - 4 * b) * (a * a - 4 * b)) ∧

  (∀ a b : Int, discE2 (-2 * a) (a * a - 4 * b) = 4096 * discE1 a b)

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Int, Int.ofNat p ∣ a * b → Int.ofNat p ∣ a ∨ Int.ofNat p ∣ b

def HasExactVal (p k : Nat) (m : Int) : Prop :=
  (Int.ofNat (p ^ k) ∣ m) ∧ ¬ (Int.ofNat (p ^ (k + 1)) ∣ m)

def Part3PadicMinimalWitnesses : Prop :=
  ∀ (p : Nat), IsPrimeNat p → 5 ≤ p →

    (∀ n : Nat, 1 ≤ n →
      let b : Int := Int.ofNat (p ^ n)
      HasExactVal p 0 (c4E1 1 b) ∧ HasExactVal p 0 (c4E2 1 b) ∧
      HasExactVal p (2 * n) (discE1 1 b) ∧ HasExactVal p n (discE2 1 b)) ∧

    (∀ n : Nat, 1 ≤ n →
      let a : Int := Int.ofNat p
      let b : Int := Int.ofNat (p ^ (n + 2))
      HasExactVal p 2 (c4E1 a b) ∧ HasExactVal p 2 (c4E2 a b) ∧
      HasExactVal p (6 + 2 * n) (discE1 a b) ∧ HasExactVal p (6 + n) (discE2 a b)) ∧

    (let b : Int := Int.ofNat (p ^ 2)
     HasExactVal p 2 (c4E1 0 b) ∧ HasExactVal p 2 (c4E2 0 b) ∧
     HasExactVal p 6 (discE1 0 b) ∧ HasExactVal p 6 (discE2 0 b))

theorem main : Part2ExplicitTwoIsogeny ∧ Part3PadicMinimalWitnesses := by
  sorry

end OMA.S_mo_222561
