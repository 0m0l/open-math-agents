import Mathlib

/-!
# Some ideas about parking functions and integer partitions

Source: https://mathoverflow.net/questions/469142
Credit: @marcusbuffett
-/

namespace OMA.S_mo_469142

open scoped BigOperators

open Finset

abbrev Profile (m : ℕ) := Fin m → ℕ

def Lower {m : ℕ} (c : Profile m) (a : Fin m) : Profile m :=
  fun b => if b = a then c b - 1 else c b

def Allowed {m : ℕ} (separated : Bool) (last : Option (Fin m)) (a : Fin m) : Prop :=
  separated = false ∨ last ≠ some a

def SeparatedFrom {m : ℕ} (separated : Bool) : Option (Fin m) → List (Fin m) → Prop
  | _, [] => True
  | last, a :: tail => Allowed separated last a ∧ SeparatedFrom separated (some a) tail

def Accepted {m : ℕ} (separated : Bool) (last : Option (Fin m))
    (c : Profile m) (n : ℕ) (w : List (Fin m)) : Prop :=
  w.length = n ∧ (∀ a, w.count a = c a) ∧ SeparatedFrom separated last w

/-- Exact counts by multiplicity profile. For a partition profile, every word
with those multiplicities is a parking function: each smaller label occurs
at least once, so the first occurrence of a label in sorted order is late
enough. Set `separated` to false to count unrestricted words, including the
profiles from partitions with distinct parts. -/
noncomputable def enumerate {m : ℕ} (separated : Bool) : ℕ → Option (Fin m) → Profile m → ℕ
  | 0, _, c => if ∀ a, c a = 0 then 1 else 0
  | n + 1, last, c => by
      classical
      exact ∑ a ∈ univ.filter (fun a => 0 < c a ∧ Allowed separated last a),
        enumerate separated n (some a) (Lower c a)

theorem main : ∀ (m n : ℕ) (separated : Bool) (last : Option (Fin m)) (c : Profile m),
    ∃ words : Finset (List (Fin m)),
      (∀ w, w ∈ words ↔ Accepted separated last c n w) ∧
      words.card = enumerate separated n last c := by
  sorry

end OMA.S_mo_469142
