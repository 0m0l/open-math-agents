import FormalConjectures.ErdosProblems.«19»

/-!
# Small-`n` Discharge (`n ≤ 3`) and Hindman Split (`4 ≤ n ≤ 9` vs. `10 ≤ n`) for Erdős–Faber–Lovász (`Erdos19.erdos_19.R3`)

Unconditionally discharges `n ≤ 3` via `Erdos19.erdos_19.variants.le_three`, and splits the
remaining orders `4 ≤ n` into the classical Hindman finite range `4 ≤ n ≤ 9` (`H1`) and the
higher-order regime `10 ≤ n` (`H2`).
-/

open Erdos19

namespace OMA.R_Erdos19_erdos_19_R3

/-- Hindman finite range (`4 ≤ n ≤ 9`) of the Erdős–Faber–Lovász conjecture. -/
def H1 : Prop :=
  ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), 4 ≤ n → n ≤ 9 → C.graph.chromaticNumber = n

/-- Higher-order regime (`10 ≤ n`) of the Erdős–Faber–Lovász conjecture. -/
def H2 : Prop :=
  ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), 10 ≤ n → C.graph.chromaticNumber = n

theorem main : H1 → H2 → type_of% @Erdos19.erdos_19 := by
  intro h1 h2 V n C
  by_cases hle3 : n ≤ 3
  · exact Erdos19.erdos_19.variants.le_three C hle3
  · by_cases hle9 : n ≤ 9
    · exact h1 V n C (by omega) hle9
    · exact h2 V n C (by omega)

end OMA.R_Erdos19_erdos_19_R3
