import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic

/-!
# Proof gestures as observable strategies

Source: safsom, MathOverflow 481616, "Semantic equivalence between
mathematical proofs".
https://mathoverflow.net/questions/481616/semantic-equivalence-between-mathematical-proofs

The author asks for a semantic comparison across different conclusions
and explicitly allows a particular logic. We give a proof-relevant model
for the finite-challenge arguments in the question. To refute a proposed
finite exhaustive list F, the procedure must exhibit a member of the target
outside F. It can request a witness above any lower bound. Its realizer
supplies the subject-specific mathematics (prime production or temporal
witnesses). Its strategy describes how those requests are used.

We compare the strategies by testing their behaviour independently of the
particular realizers. A test supplies successive nonnegative offsets from
requested bounds. It observes the next request or the terminal answer.
All reachable responses satisfying the bounds can thus be tested.
This equivalence is characterized by bisimulation. It guarantees identical
answers on replay with ANY common realizer respecting the bounds.

In the two examples the refutations use the same strategy with different
realizers. Inductively enumerating larger and larger witnesses also works
but is observably different, as requested in the discussion. All statements
about temporal logic use the set of times along a fixed run, from time m on.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_481616

inductive Plan where
  | done (y : ℕ)
  | ask (lower : ℕ) (k : ℕ → Plan)

def run (f : ℕ → ℕ) : Plan → ℕ
  | .done y => y
  | .ask n k => run f (k (f n))

def observe : Plan → List ℕ → ℕ ⊕ ℕ
  | .done y, _ => .inr y
  | .ask n _, [] => .inl n
  | .ask n k, r :: rs => observe (k (n + r)) rs

def Bisim (R : Plan → Plan → Prop) : Prop :=
  ∀ p q, R p q →
    match p, q with
    | .done x, .done y => x = y
    | .ask n k, .ask m l => n = m ∧ ∀ y, n ≤ y → R (k y) (l y)
    | _, _ => False

abbrev Strategy := Finset ℕ → Plan

def Same (P Q : Strategy) : Prop :=
  ∀ F test, observe (P F) test = observe (Q F) test

def Certifies (S : Set ℕ) (P : Strategy) (f : ℕ → ℕ) : Prop :=
  ∀ F, run f (P F) ∈ S ∧ run f (P F) ∉ F

def direct (F : Finset ℕ) : Plan :=
  .ask (F.sup id + 1) Plan.done

def climb : ℕ → ℕ → Plan
  | 0, n => .ask n Plan.done
  | k + 1, n => .ask n fun y => climb k (y + 1)

def enumeration (F : Finset ℕ) : Plan := climb (F.sup id + 1) 0

def Occurs (m : ℕ) (φ : ℕ → Prop) : Set ℕ := {t | m ≤ t ∧ φ t}

theorem main :
    (∀ P Q : Strategy, Same P Q ↔
      ∃ R : Plan → Plan → Prop, Bisim R ∧ ∀ F, R (P F) (Q F)) ∧
    (∀ P Q : Strategy, Same P Q → ∀ f : ℕ → ℕ, (∀ n, n ≤ f n) →
      ∀ F, run f (P F) = run f (Q F)) ∧
    (∀ S : Set ℕ, S.Infinite ↔ ∃ P f, Certifies S P f) ∧
    (∀ S : Set ℕ, ∀ f : ℕ → ℕ, (∀ n, n ≤ f n ∧ f n ∈ S) →
      Certifies S direct f ∧ Certifies S enumeration f) ∧
    (∃ f : ℕ → ℕ, (∀ n, n ≤ f n ∧ (f n).Prime) ∧
      Certifies {p | p.Prime} direct f) ∧
    (∀ (m : ℕ) (φ : ℕ → Prop),
      ((∀ u ≥ m, ∃ t ≥ u, φ t) ↔ (Occurs m φ).Infinite) ∧
      ((∀ u ≥ m, ∃ t ≥ u, φ t) →
        ∃ g : ℕ → ℕ, (∀ n, n ≤ g n ∧ g n ∈ Occurs m φ) ∧
          Certifies (Occurs m φ) direct g ∧ Certifies (Occurs m φ) enumeration g)) ∧
    ¬ Same direct enumeration := by
  sorry

end OMA.S_mo_481616
