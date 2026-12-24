import Mathlib

/-!
# Sample size for adaptive bottom-hash overlap estimation

Source: https://mathoverflow.net/questions/376746

The lists have distinct entries. The comparison is between the expectations
of the two overlap fractions. For a given real threshold parameter r at least
one, the optimal worst-case order of growth is linear in the list size n,
even when the comparison constants may depend on r. Specifically, any
positive lower comparison constant c₁ forces X (2n - 1) ≥ c₁ n². Taking
X = n gives equality on both sides. For 0 < r < 1 the update is unconditional
and the fractions have equal expectations for every positive X ≤ n.

Three lists suffice for the lower bound. The probe has exactly
X + 1 - ceil(X/r) entries outside the initial list, including the only entry
it shares with the target list. It triggers an update exactly when all of
these entries are sampled. Summing over the choices of the other new entries
gives the same binomial factor for the probe and union sampling events.

For independent uniform finite hashes, ties can be broken by an independent
uniform ordering of the labels. Equivalently, draw a uniform raw hash tuple
on the slots and an independent uniform bijection from labels to slots.
Sort the slots by hash, with slot order breaking ties, then compose this slot
ranking with the bijection. Conditional on any raw tuple, the resulting
ranking is uniform. The statement checks that the ranking sorts the hashes,
that relabelling preserves the uniform law on hash tuples, and that the
averages over ranks are unchanged for every raw tuple.
-/

namespace OMA.S_mo_376746

open Finset
open scoped BigOperators
variable {a : ℕ}

noncomputable def sample (rank : Equiv.Perm (Fin a)) (x : ℕ)
    (L : Finset (Fin a)) : Finset (Fin a) :=
  let S := L.map rank.toEmbedding
  (univ.map (S.orderEmbOfCardLe (Nat.min_le_right x S.card)).toEmbedding).map
    rank.symm.toEmbedding

noncomputable def update (rank : Equiv.Perm (Fin a)) (x : ℕ) (r : ℝ)
    (C L : Finset (Fin a)) : Finset (Fin a) :=
  if ((C ∩ sample rank x L).card : ℝ) < x / r then C ∪ L else C

noncomputable def current (rank : Equiv.Perm (Fin a)) (x : ℕ) (r : ℝ)
    (first : Finset (Fin a)) (earlier : List (Finset (Fin a))) : Finset (Fin a) :=
  earlier.foldl (update rank x r) first

noncomputable def avg (f : Equiv.Perm (Fin a) → ℚ) : ℚ :=
  (∑ p, f p) / Fintype.card (Equiv.Perm (Fin a))

noncomputable def actual (C L : Finset (Fin a)) : ℚ :=
  (C ∩ L).card / (L.card : ℚ)

noncomputable def estimated (rank : Equiv.Perm (Fin a)) (x : ℕ)
    (C L : Finset (Fin a)) : ℚ :=
  (C ∩ sample rank x L).card / ((sample rank x L).card : ℚ)

structure Slot (a : ℕ) where
  index : Fin a

def slotEquiv : Slot a ≃ Fin a where
  toFun := Slot.index
  invFun := Slot.mk
  left_inv := by intro i; cases i; rfl
  right_inv := by intro i; rfl

instance : Fintype (Slot a) := Fintype.ofEquiv (Fin a) slotEquiv.symm

noncomputable abbrev slotOrder {q : ℕ} (raw : Fin a → Fin q) : LinearOrder (Slot a) :=
  LinearOrder.lift' (fun i : Slot a => toLex (raw i.index, i.index))
    (fun _ _ h => slotEquiv.injective (congrArg (fun k => (ofLex k).2) h))

noncomputable def sortedRank {q : ℕ} (raw : Fin a → Fin q) : Equiv.Perm (Fin a) :=
  letI := slotOrder raw
  let e := Fintype.orderIsoFinOfCardEq (Slot a) (k := a)
    (by rw [Fintype.card_congr slotEquiv, Fintype.card_fin])
  slotEquiv.symm.trans e.symm.toEquiv

def relabel {q : ℕ} (p : Equiv.Perm (Fin a)) : (Fin a → Fin q) ≃ (Fin a → Fin q) where
  toFun := fun raw i => raw (p i)
  invFun := fun raw i => raw (p.symm i)
  left_inv := by intro raw; funext i; simp
  right_inv := by intro raw; funext i; simp

noncomputable def comparison (n x : ℕ) (r : ℝ) (c₁ c₂ : ℚ) : Prop :=
  ∀ (a : ℕ) (first L : Finset (Fin a)) (earlier : List (Finset (Fin a))),
    first.card = n → (∀ K ∈ earlier, K.card = n) → L.card = n →
    (earlier.head? = some first ∨ (earlier = [] ∧ L = first)) →
    c₁ * avg (fun p => estimated p x (current p x r first earlier) L) ≤
      avg (fun p => actual (current p x r first earlier) L) ∧
    avg (fun p => actual (current p x r first earlier) L) ≤
      c₂ * avg (fun p => estimated p x (current p x r first earlier) L)

theorem main :
    (∀ (n : ℕ) (r : ℝ), comparison n n r 1 1) ∧
    (∀ (n x : ℕ) (r : ℝ), 0 < x → x ≤ n → 0 < r → r < 1 →
      comparison n x r 1 1) ∧
    (∀ (n x : ℕ) (r : ℝ) (c₁ c₂ : ℚ), 2 ≤ n → 0 < x → x ≤ n → 1 ≤ r →
      0 < c₁ → comparison n x r c₁ c₂ →
      c₁ * (n : ℚ)^2 ≤ x * (2 * (n : ℚ) - 1)) ∧
    (∀ (a q : ℕ) (raw : Fin a → Fin q) (p : Equiv.Perm (Fin a)) (u v : Fin a),
      (p.trans (sortedRank raw)) u < (p.trans (sortedRank raw)) v →
        relabel p raw u ≤ relabel p raw v) ∧
    (∀ (a q : ℕ) (p : Equiv.Perm (Fin a)) (f : (Fin a → Fin q) → ℚ),
      (∑ raw, f (relabel p raw)) = ∑ hashes, f hashes) ∧
    (∀ (a q : ℕ) (raw : Fin a → Fin q) (f : Equiv.Perm (Fin a) → ℚ),
      avg (fun p => f (p.trans (sortedRank raw))) = avg f) := by
  sorry

end OMA.S_mo_376746
