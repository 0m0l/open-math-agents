import Mathlib

/-!
Source: https://mathoverflow.net/questions/284067

We formalize the successor-rank characterization in Arvid Samuelsson's answer.
For every natural number n and cardinal κ, κ is n-superextendible if and only if
there is an elementary embedding from V_(j^n(κ)+1) to V_(j^(n+1)(κ)+1) with
critical point κ. In the definition of n-superextendibility the source and target
ranks θ and η are existentially quantified, with θ strictly above j^n(κ).

An ordinal is represented by its von Neumann set. The sequence starts at κ and
records the same embedding's successive ordinal values through j^(n+1)(κ).
Only indices 0 through n are required in the source. No value of the sequence
after index n+1 is used. The functions representing embeddings are total on
ZFSet, with elementarity and the range condition imposed only on their source.
-/

namespace OMA.S_mo_284067

universe u

open Function Order

/-- First-order formulas in the language of set membership, with named variables. -/
inductive Formula where
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | and (p q : Formula)
  | or (p q : Formula)
  | imp (p q : Formula)
  | iff (p q : Formula)
  | neg (p : Formula)
  | all (i : ℕ) (p : Formula)
  | ex (i : ℕ) (p : Formula)

def Formula.Holds (s : ZFSet.{u}) (v : ℕ → ZFSet.{u}) : Formula → Prop
  | .mem i j => v i ∈ v j
  | .eq i j => v i = v j
  | .and p q => p.Holds s v ∧ q.Holds s v
  | .or p q => p.Holds s v ∨ q.Holds s v
  | .imp p q => p.Holds s v → q.Holds s v
  | .iff p q => p.Holds s v ↔ q.Holds s v
  | .neg p => ¬ p.Holds s v
  | .all i p => ∀ x ∈ s, p.Holds s (update v i x)
  | .ex i p => ∃ x ∈ s, p.Holds s (update v i x)

def Elementary (s t : ZFSet.{u}) (j : ZFSet.{u} → ZFSet.{u}) : Prop :=
  (∀ x ∈ s, j x ∈ t) ∧
    ∀ (p : Formula) (v : ℕ → ZFSet.{u}), (∀ i, v i ∈ s) →
      (p.Holds s v ↔ p.Holds t (j ∘ v))

def Critical (j : ZFSet.{u} → ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  j κ.toZFSet ≠ κ.toZFSet ∧ ∀ β < κ, j (Ordinal.toZFSet β) = Ordinal.toZFSet β

def Witness (n : ℕ) (κ θ η : Ordinal.{u}) (j : ZFSet.{u} → ZFSet.{u})
    (a : ℕ → Ordinal.{u}) : Prop :=
  Elementary (ZFSet.vonNeumann θ) (ZFSet.vonNeumann η) j ∧
    Critical j κ ∧ a 0 = κ ∧
    ∀ i ≤ n, a i < θ ∧ j (a i).toZFSet = (a (i + 1)).toZFSet

theorem main : ∀ (n : ℕ) (κ : Cardinal.{u}),
    (∃ (θ η : Ordinal.{u}) (j : ZFSet.{u} → ZFSet.{u}) (a : ℕ → Ordinal.{u}),
      Witness n κ.ord θ η j a) ↔
    (∃ (j : ZFSet.{u} → ZFSet.{u}) (a : ℕ → Ordinal.{u}),
      Witness n κ.ord (succ (a n)) (succ (a (n + 1))) j a) := by
  sorry

end OMA.S_mo_284067
