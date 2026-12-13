import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.Computability.Ackermann

/-!
# Extending the fast-growing hierarchy

Source: https://mathoverflow.net/questions/280449
Credit: @yuanli19960805

We use the convention of n+1 iterations at a successor. A system of fundamental
sequences is required to be strictly increasing and cofinal at every nonzero
countable limit. This is a set-theoretic extension. It makes no uniform
effectivity or additional coherence assumption on these choices.

The Church–Kleene ordinal is the supremum of recursive order types. We use
the cofinal presentation by total programs testing strict well-orders of ℕ,
allowing an extra finite list of copies of ω after each order. Appending
such a list preserves recursive presentability by tagging the summands and
using quotient and remainder to encode the tags. Conversely the empty list
includes every infinite recursive ordinal, and ω covers the finite ones.

As a concrete output Busy Beaver we take the largest output on input n of
any terminating program with code at most n. The separation is also stated
for *every* eventual strict dominator of the total computable functions,
so the conclusion about growth does not hinge on the particular coding.
-/

namespace OMA.S_mo_280449

open Order Set Ordinal Function
open scoped Cardinal Ordinal
noncomputable section

abbrev SystemOfSequences := Ordinal.{0} → ℕ → Ordinal.{0}

def Ladder (a : Ordinal.{0}) (d : ℕ → Ordinal.{0}) : Prop :=
  StrictMono d ∧ (∀ n, d n < a) ∧ ∀ b < a, ∃ n, b ≤ d n

def Good (s : SystemOfSequences) : Prop :=
  ∀ a, IsSuccLimit a → a.card ≤ ℵ₀ → Ladder a (s a)

/-- The guard makes the recursion total even for invalid sequences. It is
always true at the limits under consideration for a good system. -/
def F (s : SystemOfSequences) (a : Ordinal.{0}) : ℕ → ℕ :=
  Ordinal.limitRecOn (motive := fun _ => ℕ → ℕ) a Nat.succ
    (fun _ f n => f^[n+1] n)
    (fun b _ ih n => if h : s b n < b then ih (s b n) h n else n+1)

def Hierarchy (s : SystemOfSequences) : Prop :=
  Good s ∧ (∀ n, F s 0 n = n+1) ∧
  (∀ a n, F s (a+1) n = (F s a)^[n+1] n) ∧
  (∀ a, IsSuccLimit a → a.card ≤ ℵ₀ → ∀ n, F s a n = F s (s a n) n)

def programType (c : Nat.Partrec.Code) : Ordinal.{0} := by
  classical
  let r := fun a b : ℕ => c.eval (Nat.pair a b) = Part.some 1
  exact if h : (∀ n, (c.eval n).Dom) ∧ IsWellOrder ℕ r then @Ordinal.type ℕ r h.2 else 0

def withTails (c : Nat.Partrec.Code) : ℕ → Ordinal.{0}
  | 0 => programType c
  | n+1 => withTails c n + ω

def CK : Ordinal.{0} := ⨆ i : Nat.Partrec.Code × ℕ, withTails i.1 i.2

def output (c : Nat.Partrec.Code) (n : ℕ) : ℕ := by
  classical
  exact if h : (c.eval n).Dom then (c.eval n).get h else 0

def BB (n : ℕ) : ℕ :=
  (Finset.range (n+1)).sup fun i => output (Denumerable.ofNat Nat.Partrec.Code i) n

def Dominates (b : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℕ, Computable f → ∃ N, ∀ n ≥ N, f n < b n

/-- All countable levels exist, in particular CK and CK + ω. For the same
hierarchy below CK there are choices at CK giving a computably bounded
diagonal, or growth above any prescribed function. Thus even eventual
comparison with Busy Beaver depends on the fundamental sequences. -/
theorem main :
    (∀ c n, withTails c n < CK) ∧ IsSuccLimit CK ∧ CK.card ≤ ℵ₀ ∧
    CK < CK + ω ∧ (CK + ω).card ≤ ℵ₀ ∧ Dominates BB ∧
    ∃ s, Hierarchy s ∧
      (∀ n : ℕ, F s CK n = F s n n ∧ F s CK n ≤ ack (5*n) n) ∧
      (∀ b, Dominates b → ∃ N, ∀ n ≥ N, F s CK n < b n) ∧
      (∀ g : ℕ → ℕ, ∃ r, Hierarchy r ∧
        (∀ a, a ≠ CK → s a = r a) ∧ (∀ a < CK, F s a = F r a) ∧
        ∀ n : ℕ, 0 < n → g n < F r CK n) := by
  sorry

end
end OMA.S_mo_280449
