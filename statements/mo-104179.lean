import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A rank-one map is idempotent exactly when its trace is one

Source: https://mathoverflow.net/questions/104179, comments under the answers. Describing
`T^*ℂℙⁿ` through linear maps of rank `1`, one commenter notes that rank `1` and trace `1`
force `f² = f`, and another (algori) answers that for rank-one linear maps the trace is `1` if
and only if the map is idempotent.
Credit: @yhay81

Conventions. Linear maps of `Kⁿ` are `n × n` matrices over a field `K`; `Matrix.rank` is the
dimension of the column space and `Matrix.trace` the trace.

Stated here: for every field `K`, every `n` and every `n × n` matrix `A` of rank `1`,
`A * A = A` if and only if `trace A = 1`.

Not stated: the geometric part of the thread (the affine variety of rank-one trace-one maps,
its relation to `T^*ℂℙⁿ`, the affinization and the resolution).
-/

namespace OMA.S_mo_104179

/-- A rank-one square matrix is idempotent if and only if its trace is `1`. -/
theorem main : ∀ (K : Type*) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
    A.rank = 1 → (A * A = A ↔ A.trace = 1) := by
  sorry

end OMA.S_mo_104179
