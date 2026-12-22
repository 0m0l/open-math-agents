import Mathlib

/-!
# OEIS A000373

Smith, Commutative Moufang loops and Bessel functions (1982), §§2 and 8,
especially pp. 175, 184–185. Smith writes the order of the derived loop
as 3 raised to the dimension in Manin's question. We use this order form
of (8.4). No exponent restriction is imposed on the free loop.
-/
namespace OMA.S_oeis_a000373

structure CML (α : Type) where
  e : α
  mul : α → α → α
  div : α → α → α
  unit : ∀ x, mul e x = x
  comm : ∀ x y, mul x y = mul y x
  solve : ∀ x y, mul x (div x y) = y
  cancel : ∀ x y, div x (mul x y) = y
  moufang : ∀ x y z, mul x (mul y (mul x z)) = mul (mul (mul x y) x) z

inductive Word (n : ℕ) where
  | one
  | gen (i : Fin n)
  | prod (u v : Word n)
  | div (u v : Word n)

variable {n : ℕ}

def eval {α : Type} (L : CML α) (x : Fin n → α) : Word n → α
  | .one => L.e
  | .gen i => x i
  | .prod u v => L.mul (eval L x u) (eval L x v)
  | .div u v => L.div (eval L x u) (eval L x v)

/-- The equational term construction of the free loop. -/
def laws (n : ℕ) : Setoid (Word n) where
  r u v := ∀ (α : Type) (L : CML α) (x : Fin n → α), eval L x u = eval L x v
  iseqv := ⟨fun _ _ _ _ => rfl, fun h α L x => (h α L x).symm,
    fun h k α L x => (h α L x).trans (k α L x)⟩

abbrev Free (n : ℕ) := Quotient (laws n)

def assoc (u v w : Word n) : Word n := .div (.prod u (.prod v w)) (.prod (.prod u v) w)

/-- Closure under multiplication and division of all associators. -/
inductive Derived (n : ℕ) : Word n → Prop where
  | one : Derived n .one
  | basic (u v w) : Derived n (assoc u v w)
  | prod {u v} : Derived n u → Derived n v → Derived n (.prod u v)
  | div {u v} : Derived n u → Derived n v → Derived n (.div u v)

def derived (n : ℕ) : Set (Free n) :=
  {q | ∃ w, Derived n w ∧ Quotient.mk (laws n) w = q}

/-- Coefficients of the reciprocal Bessel series, scaled by (k!)².
The alternating binomial-square recurrence is coefficient convolution. -/
def bessel : ℕ → ℤ
  | 0 => 1
  | k + 1 => ∑ j : Fin (k + 1),
      (-1 : ℤ) ^ (k - j.val) * ((k + 1).choose j.val : ℤ) ^ 2 * bessel j.val
termination_by k => k

def smith (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), ∑ p ∈ Finset.range (n - 2*k),
    (n.choose (2*k+1) : ℤ) * ((n - (2*k+1)).choose p : ℤ) *
      ((if k = 1 then 0 else bessel k) + ((p+k-1).choose p : ℤ))

def prediction : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ m : ℕ, smith n = (m : ℤ) ∧ Nat.card (derived n) = 3 ^ m

/-- Smith's proposed order formula, equation (8.4), for the derived loop. -/
theorem main : prediction := by sorry

end OMA.S_oeis_a000373
