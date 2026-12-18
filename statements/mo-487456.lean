import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Basic

/-!
# Finiteness of three-generated Moufang loops with element orders at most three

Source: https://mathoverflow.net/questions/487456
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The first question asks whether there are finitely many isomorphism classes.
We express this by a finite list of representatives and allow loops of any
cardinality in the quantifier.
-/

namespace OMA.S_mo_487456

/-- A loop with bijective translations satisfying the middle Moufang identity. -/
class MoufangLoop (L : Type) extends MulOneClass L where
  leftBijective (a : L) : Function.Bijective (fun x : L => a * x)
  rightBijective (a : L) : Function.Bijective (fun x : L => x * a)
  moufang (x y z : L) : (x * y) * (z * x) = (x * (y * z)) * x

/-- Any subloop containing the three specified generators is the whole loop.
Closure under both divisions is imposed by the two translation equations. -/
def Generates (L : Type) [MoufangLoop L] (a b c : L) : Prop :=
  ∀ S : Set L, (1 : L) ∈ S → a ∈ S → b ∈ S → c ∈ S →
    (∀ x y : L, x ∈ S → y ∈ S → x * y ∈ S) →
    (∀ x y z : L, x ∈ S → z ∈ S → x * y = z → y ∈ S) →
    (∀ x y z : L, y ∈ S → z ∈ S → x * y = z → x ∈ S) →
    S = Set.univ

/-- The loops in the question have three generators and elements of orders 1, 2, or 3. -/
def Admissible (L : Type) [MoufangLoop L] : Prop :=
  (∃ a b c : L, Generates L a b c) ∧
  (∀ x : L, x * x = 1 ∨ (x * x) * x = 1)

/-- The loops in the question lie in finitely many isomorphism classes. -/
theorem main :
    ∃ (count : ℕ) (rep : Fin count → Type) (loop : ∀ i, MoufangLoop (rep i)),
      (∀ i, @Admissible (rep i) (loop i)) ∧
      ∀ (L : Type) [MoufangLoop L], Admissible L →
        ∃ (i : Fin count) (e : L ≃ rep i),
          letI : MoufangLoop (rep i) := loop i
          ∀ x y : L, e (x * y) = e x * e y := by
  sorry

end OMA.S_mo_487456
