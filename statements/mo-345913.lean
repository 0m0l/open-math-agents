import Mathlib.Order.WellFounded
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
Source: https://mathoverflow.net/questions/345913
Credit: @Kay0k1

An exact envelope theorem in the direction from fundamental sequences
to hierarchies. I can be the well-order of countable ordinals. At each b
the entries of L b strictly below b must be cofinal among the predecessors.
This amounts to the usual ladder data at nonzero limits: at successors
repeat the predecessor and at zero there is no requirement.

For any such well-order containing a copy of omega, an arbitrary numerical
envelope g bounds an eventually strictly increasing hierarchy pointwise
if and only if g tends to infinity. In particular all levels can live in
the same product of finite intervals even for very slow divergent g.
The construction takes L as data, not simultaneous enumerations of all
countable ordinals. This is a structural result, not a decision of the
ZF separation or of its open-problem status.
-/

namespace OMA.S_mo_345913

open Filter

def Ladders {I : Type 1} [LinearOrder I] (L : I → ℕ → I) : Prop :=
  ∀ b a, a < b → ∃ i, a ≤ L b i ∧ L b i < b

def Hierarchy {I : Type 1} [LinearOrder I] (F : I → ℕ → ℕ) : Prop :=
  ∀ a b, a < b → ∀ᶠ n in atTop, F a n < F b n

theorem main :
    ∀ (I : Type 1) [LinearOrder I] [WellFoundedLT I] (e : ℕ → I),
      StrictMono e → ∀ L : I → ℕ → I, Ladders L → ∀ g : ℕ → ℕ,
      (∃ F : I → ℕ → ℕ, Hierarchy F ∧ ∀ a n, F a n ≤ g n) ↔
        ∀ k : ℕ, ∀ᶠ n in atTop, k ≤ g n := by
  sorry

end OMA.S_mo_345913
