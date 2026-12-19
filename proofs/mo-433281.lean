import OMAStatements.S_mo_433281
import Mathlib

open Cardinal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433281.main) := by
  intro h
  let Q : QuadraticForm ℚ (ℕ →₀ ℚ) := 0
  obtain ⟨e, -⟩ := h ℚ (ℕ →₀ ℚ) Q (CliffordAlgebra Q)
  let e2 : (CliffordAlgebra Q →ₗ[CliffordAlgebra Q] CliffordAlgebra Q) ≃ₗ[ℚ] CliffordAlgebra Q :=
    LinearMap.ringLmapEquivSelf (CliffordAlgebra Q) ℚ (CliffordAlgebra Q)
  have hr : Module.rank ℚ (Module.Dual ℚ (CliffordAlgebra Q)) = Module.rank ℚ (CliffordAlgebra Q) :=
    (e.trans e2).rank_eq
  have hinj : Function.Injective (CliffordAlgebra.ι Q) :=
    (ExteriorAlgebra.ι_leftInverse (R := ℚ) (M := ℕ →₀ ℚ)).injective
  have hV : Module.rank ℚ (ℕ →₀ ℚ) = ℵ₀ := by
    rw [rank_finsupp_self']
    exact Cardinal.mk_nat
  have hle : ℵ₀ ≤ Module.rank ℚ (CliffordAlgebra Q) :=
    hV ▸ LinearMap.rank_le_of_injective _ hinj
  have := lift_rank_lt_rank_dual hle
  rw [Cardinal.lift_id, hr] at this
  exact lt_irrefl _ this
