import OMAStatements.S_mo_289274

/- Credit: @bigdegenenergy.
The product of ternary union and the three projections records the support
and the leaves reached by always taking the first, second or third child.
It separates terms of arbitrary depth. Agreement is not sufficient: a
variable and its diagonal triple agree here but a constant operation can
separate them. -/
namespace OMA.R_mo_289274_R1

open OMA.S_mo_289274
open FirstOrder Encodable

/-- Primitive recursive comparison and sound rejection on disagreement. -/
def H1 : Prop :=
  letI : TernLang.Structure (Finset ℕ × ℕ × ℕ × ℕ) := ternStructure
    (fun x y z => (x.1 ∪ y.1 ∪ z.1, x.2.1, y.2.2.1, z.2.2.2))
  let sig := fun s : TernLang.Term ℕ =>
    s.realize (fun i : ℕ => (({i} : Finset ℕ), i, i, i))
  ∃ test : ℕ → Bool, Primrec test ∧ ∀ p : TernLang.Term ℕ × TernLang.Term ℕ,
    (test (encode p) = true ↔ sig p.1 = sig p.2) ∧
    (sig p.1 ≠ sig p.2 → ¬ HoldsInVariety p.1 p.2)

/-- The open promise problem: only pairs in a common signature fiber. -/
def H2 : Prop :=
  letI : TernLang.Structure (Finset ℕ × ℕ × ℕ × ℕ) := ternStructure
    (fun x y z => (x.1 ∪ y.1 ∪ z.1, x.2.1, y.2.2.1, z.2.2.2))
  let sig := fun s : TernLang.Term ℕ =>
    s.realize (fun i : ℕ => (({i} : Finset ℕ), i, i, i))
  ∃ solve : ℕ → Bool, Computable solve ∧ ∀ p : TernLang.Term ℕ × TernLang.Term ℕ,
    sig p.1 = sig p.2 → (solve (encode p) = true ↔ HoldsInVariety p.1 p.2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_289274.main := by
  intro h₁ h₂
  obtain ⟨test, ht, hs⟩ := h₁
  obtain ⟨solve, hc, he⟩ := h₂
  refine ⟨fun n => test n && solve n, Primrec.and.to_comp.comp ht.to_comp hc, ?_⟩
  intro p
  rw [Bool.and_eq_true, (hs p).1]
  constructor
  · exact fun h => (he p h.1).mp h.2
  · intro h
    have e := not_not.mp (mt (hs p).2 (not_not.mpr h))
    exact ⟨e, (he p e).mpr h⟩

end OMA.R_mo_289274_R1
