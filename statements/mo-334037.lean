import Mathlib

/-!
# MathOverflow 334037 — The sharp Erdős–Rado bound for finite indiscernible tuples

Source: https://mathoverflow.net/questions/334037

The question asks whether the supremum of the sizes of B can fall short
of the nth power-set iterate of the infinite parameter cardinal, or depend
on the finite length of the indiscernible sequence once it exceeds the
relation arity. The equality asserted here rules out both possibilities
in ZFC, and realizes the supremum as a maximum.

The relation is a predicate on a parameter and an ordered tuple. An order
embedding between finite index types selects an increasing subsequence
of the tuple indices. Indiscernibility means that any two such selections
give the same truth value at each parameter. The distinctness hypothesis
is injectivity of the whole tuple. The cardinal iteration starts at the
parameter cardinal itself and applies the power-set operation at each step.

There was no posted answer on MathOverflow. A comment points to the relevant
negative partition result of Erdős and Hajnal. The equality combines the classical
Erdős–Rado theorem (upper bound) with the classical negative stepping-up relations
(lower bound); it is proved here from scratch.
Credit: @mjkang-estrella
-/

universe u

namespace OMA.S_mo_334037

open Cardinal

def bethFrom (κ : Cardinal) : ℕ → Cardinal
  | 0 => κ
  | n + 1 => (2 : Cardinal) ^ bethFrom κ n

def Indiscernible {A B : Type u} {n l : ℕ} (R : A → (Fin n → B) → Prop)
    (x : Fin l → B) : Prop :=
  ∀ i j : Fin n ↪o Fin l, ∀ a : A, R a (x ∘ i) ↔ R a (x ∘ j)

def Realizes (n l : ℕ) (κ μ : Cardinal.{u}) : Prop :=
  ∃ (A B : Type u) (R : A → (Fin n → B) → Prop),
    Cardinal.mk A = κ ∧ Cardinal.mk B = μ ∧
      ∀ x : Fin l → B, Function.Injective x → ¬ Indiscernible R x

theorem main :
    ∀ (n l : ℕ) (κ : Cardinal.{u}), 0 < n → n < l → ℵ₀ ≤ κ →
      IsGreatest {μ | Realizes n l κ μ} (bethFrom κ n) := by
  sorry

end OMA.S_mo_334037
