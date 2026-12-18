import Mathlib

namespace OMA.S_mo_181578

abbrev Mon (n : ℕ) := ℝ × (Fin n → ℕ)

abbrev TropPoly (n : ℕ) := Finset (Mon n)

noncomputable def monEval {n : ℕ} (m : Mon n) (x : Fin n → ℝ) : ℝ :=
  m.1 + ∑ j, (m.2 j : ℝ) * x j

noncomputable def tropEval {n : ℕ} (f : TropPoly n) (x : Fin n → ℝ) : WithBot ℝ :=
  f.sup (fun m => (monEval m x : WithBot ℝ))

abbrev TropRel (n : ℕ) := TropPoly n × TropPoly n

inductive TropSemialg (n : ℕ) where
  | basic (eqs ineqs : List (TropRel n)) : TropSemialg n
  | union (s t : TropSemialg n) : TropSemialg n

noncomputable def semialgSet {n : ℕ} : TropSemialg n → Set (Fin n → ℝ)
  | TropSemialg.basic eqs ineqs =>
      {x | (∀ r ∈ eqs, tropEval r.1 x = tropEval r.2 x) ∧
        ∀ r ∈ ineqs, tropEval r.1 x ≤ tropEval r.2 x}
  | TropSemialg.union s t => (semialgSet s) ∪ (semialgSet t)

abbrev IntAffineIneq (n : ℕ) := (Fin n → ℤ) × ℝ

noncomputable def polyMem {n : ℕ} (P : List (IntAffineIneq n))
    (x : Fin n → ℝ) : Prop :=
  ∀ c ∈ P, (∑ j, (c.1 j : ℝ) * x j) ≤ c.2

theorem main : ∀ {n : ℕ} (s : TropSemialg n),
    ∃ (ι : Type) (_ : Finite ι) (P : ι → List (IntAffineIneq n)),
      (∀ x, x ∈ semialgSet s ↔ ∃ i, polyMem (P i) x) ∧
        ∀ f : TropPoly n,
          ((∀ x, x ∈ semialgSet s → (0 : WithBot ℝ) < tropEval f x) ↔
            ∀ i, ¬ ∃ x, polyMem (P i) x ∧ ∀ m ∈ f, monEval m x ≤ 0) := by
  sorry

end OMA.S_mo_181578
