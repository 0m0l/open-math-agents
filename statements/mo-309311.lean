import Mathlib

namespace OMA.S_mo_309311

open FirstOrder Language

def memLang : FirstOrder.Language.{0, 0} :=
  ⟨fun _ => Empty, fun | 2 => Unit | _ => Empty⟩

abbrev Omega1 : Type 1 :=
  {α : Ordinal.{0} // α < (Cardinal.aleph 1).ord}

instance : memLang.Structure Omega1 where
  funMap f _ := Empty.elim f
  RelMap {n} r x := match n, r, x with
    | 2, _, x => (x 0).1 < (x 1).1
    | 0, r, _ => Empty.elim r
    | 1, r, _ => Empty.elim r
    | _ + 3, r, _ => Empty.elim r

theorem main :
    ∃ j : Omega1 → Omega1,
      (∃ α : Omega1, j α ≠ α) ∧
      ∀ (n : ℕ) (φ : memLang.Formula (Fin n)) (v : Fin n → Omega1),
        φ.Realize v → φ.Realize (j ∘ v) := by
  sorry

end OMA.S_mo_309311
