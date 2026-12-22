import Mathlib

/-!
# Building-data relations for the degree-14 regular surface

Nguyen Bin, *Some algebraic surfaces with canonical map of degree 10, 12, 14*,
the seven displayed building-data identities in Section 3.1.
https://arxiv.org/abs/2207.04275

The branch and character divisors are taken in the additive group of classes
modulo linear equivalence. For each of the seven nontrivial characters, the sum
of the branch classes on which it takes value minus one equals twice its
character class. The indices are 001 through 111 in binary order.
-/

namespace OMA.S_arxiv_2207_04275

def branch {A : Type*} [AddCommGroup A] (l e₁ e₂ : A) : Fin 7 → A :=
  let f₁ := l - e₁
  let f₂ := l - e₂
  ![0, 2 • f₁, f₂ + e₁, f₂, l + f₁, l + f₁, f₂]

def characterClass {A : Type*} [AddCommGroup A] (l e₁ e₂ : A) : Fin 7 → A :=
  let f₁ := l - e₁
  let f₂ := l - e₂
  ![f₂ + l, f₁ + f₂ + l, 2 • f₁ + l, f₁ + f₂ + l,
    f₂ + l, f₁ + f₂ + l, f₁ + f₂]

def changesSign (χ σ : Fin 7) : Bool :=
  let bits := (χ.val + 1) &&& (σ.val + 1)
  Bool.xor (Bool.xor (bits.testBit 0) (bits.testBit 1)) (bits.testBit 2)

theorem main : ∀ {A : Type} [AddCommGroup A] (l e₁ e₂ : A) (χ : Fin 7),
    (∑ σ : Fin 7, if changesSign χ σ then branch l e₁ e₂ σ else 0) =
      2 • characterClass l e₁ e₂ χ := by
  sorry

end OMA.S_arxiv_2207_04275
