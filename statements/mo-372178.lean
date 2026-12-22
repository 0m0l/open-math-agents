import Mathlib

/- Source: https://mathoverflow.net/questions/372178
   For a fixed numbering, the least output-producing index and the
   shortest binary description are related by binary length. Computable
   equivalence of numberings alone gives no additive bound for these
   lengths: padding every index to a power of two gives a counterexample.
   Compilers with bounded binary-length overhead do give the usual
   additive bound. The binary programs here are plain, without a
   prefix-free constraint. -/

namespace OMA.S_mo_372178

abbrev Numbering := ℕ → ℕ →. ℕ

def Acceptable (U : Numbering) : Prop :=
  Partrec₂ U ∧ ∀ V : Numbering, Partrec₂ V →
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ i, V i = U (t i)

def produces (U : Numbering) (x e : ℕ) : Prop := x ∈ U e 0

noncomputable def index (U : Numbering) (x : ℕ) : ℕ :=
  sInf {e | produces U x e}

def bitLength (e : ℕ) : ℕ := Nat.log2 (e + 1) + 1

noncomputable def complexity (U : Numbering) (x : ℕ) : ℕ :=
  sInf {l | ∃ e, produces U x e ∧ l = bitLength e}

def padded (U : Numbering) (e x : ℕ) : Part ℕ :=
  if 1 ≤ Nat.log2 e ∧ 2^(Nat.log2 e) = e then U (Nat.log2 e - 1) x else Part.none

theorem main :
    (∀ U : Numbering, Acceptable U →
      (∀ x, produces U x (index U x) ∧ complexity U x = bitLength (index U x)) ∧
      Acceptable (padded U) ∧
      (∀ x, index (padded U) x = 2^(index U x + 1) ∧
        complexity (padded U) x = index U x + 2) ∧
      ∀ C : ℕ, ∃ x, complexity U x + C < complexity (padded U) x) ∧
    (∀ (U V : Numbering) (C : ℕ) (t : ℕ → ℕ),
      Acceptable U → (∀ i, U i = V (t i)) →
      (∀ i, bitLength (t i) ≤ bitLength i + C) →
      ∀ x, complexity V x ≤ complexity U x + C) := by
  sorry

end OMA.S_mo_372178
