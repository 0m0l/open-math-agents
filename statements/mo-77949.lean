import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Defs
import Mathlib.Logic.Relation

/-!
# A canonical terminal set of a finite k-map

Source: https://mathoverflow.net/questions/77949

For the directed graph of a k-map (an arc goes from v to each member of F(v)),
the union of all sink strongly connected components is the least forward-closed
set that can be reached from every vertex. This gives one canonical structure
even when there are several sink components. The theorem applies in particular
to the connected k-maps in the question.
-/

namespace OMA.S_mo_77949

variable {V : Type*}

structure KMap (V : Type*) (k : ℕ) where
  targets : V → Finset V
  card_targets : ∀ v, (targets v).card = k
  no_loop : ∀ v, v ∉ targets v

def Arc {k : ℕ} (F : KMap V k) (v w : V) : Prop :=
  w ∈ F.targets v

abbrev Reaches {k : ℕ} (F : KMap V k) :=
  Relation.ReflTransGen (Arc F)

/-- The vertices lying in sink strongly connected components. -/
def terminal {k : ℕ} (F : KMap V k) : Set V :=
  {v | ∀ ⦃w⦄, Reaches F v w → Reaches F w v}

def ClosedReachable {k : ℕ} (F : KMap V k) (S : Set V) : Prop :=
  (∀ ⦃v w⦄, v ∈ S → Arc F v w → w ∈ S) ∧
  (∀ v, ∃ w ∈ S, Reaches F v w)

theorem main : ∀ {V : Type*} [Fintype V] {k : ℕ} (F : KMap V k),
    ClosedReachable F (terminal F) ∧
      ∀ S : Set V, ClosedReachable F S → terminal F ⊆ S := by
  sorry

end OMA.S_mo_77949
