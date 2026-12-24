import Mathlib

namespace OMA.S_mo_289823

namespace StationaryHuge

abbrev V := ZFSet.{0}
abbrev OrdinalV := Ordinal.{0}

/-- Pure first-order set theory, with n variables available.
    An existential binder introduces variable zero and shifts the others. -/
inductive Fm : ℕ → Type where
  | eq {n} (i k : Fin n) : Fm n
  | mem {n} (i k : Fin n) : Fm n
  | neg {n} (p : Fm n) : Fm n
  | conj {n} (p q : Fm n) : Fm n
  | ex {n} (p : Fm (n+1)) : Fm n

def Sat (D : V → Prop) : {n : ℕ} → Fm n → (Fin n → V) → Prop
  | _, .eq i k, v => v i = v k
  | _, .mem i k, v => v i ∈ v k
  | _, .neg p, v => ¬ Sat D p v
  | _, .conj p q, v => Sat D p v ∧ Sat D q v
  | _, .ex p, v => ∃ x, D x ∧ Sat D p (Fin.cons x v)

def allSets (_ : V) : Prop := True
def level (a : OrdinalV) (x : V) : Prop := x ∈ ZFSet.vonNeumann a

/-- Huge embedding with target t. We spell out the usual action on the
    hierarchy: below the critical point sets are fixed, and the image of
    V_k is V_t (the transitive target is closed under t-sequences).
    Sequences are represented by their Kuratowski graphs. -/
def HugeTarget (k t : OrdinalV) : Prop :=
  k < t ∧ ∃ (M : V → Prop) (j : V → V),
    (∀ x, M x → ∀ y ∈ x, M y) ∧
    (∀ x, M (j x)) ∧
    (∀ (n : ℕ) (p : Fm n) (v : Fin n → V), Sat allSets p v ↔ Sat M p (j ∘ v)) ∧
    j k.toZFSet = t.toZFSet ∧
    (∀ x, level k x → j x = x) ∧
    j (ZFSet.vonNeumann k) = ZFSet.vonNeumann t ∧
    (∀ f : t.toZFSet → V, (∀ i, M (f i)) →
      M (ZFSet.range fun i : t.toZFSet => ZFSet.pair i.val (f i)))

/-- Class stationarity via the club basis of closure points of ordinal
    functions. For a club C take f(a) to be its next point above a. -/
def StationarilySuperhuge (κ : Cardinal.{0}) : Prop :=
  ∀ f : OrdinalV → OrdinalV, ∃ t, HugeTarget κ.ord t ∧ ∀ a < t, f a < t

end StationaryHuge

open StationaryHuge

/-- Stationary superhugeness gives reflection for every first-order formula
    with parameters, in particular every Σ_n formula for every n > 3. -/
theorem main : ∀ κ : Cardinal.{0}, StationarilySuperhuge κ →
    ∀ (n : ℕ) (p : Fm n) (v : Fin n → V), (∀ i, level κ.ord (v i)) →
      (Sat (level κ.ord) p v ↔ Sat allSets p v) := by sorry

end OMA.S_mo_289823
