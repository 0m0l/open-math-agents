import Mathlib

namespace OMA.S_mo_284721

/-- For a finite field `F`, the variety of full-rank `m × n` matrices over `F`
has cardinality `∏ i : Fin m, (|F|^n - |F|^i)`, which determines its point-count
and compactly supported Euler characteristic. -/
theorem main :
    ∀ (F : Type) [Field F] [Fintype F] (m n : ℕ),
      Fintype.card { A : Matrix (Fin m) (Fin n) F // Matrix.rank A = m } =
        ∏ i : Fin m, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ)) := by
  sorry

end OMA.S_mo_284721
