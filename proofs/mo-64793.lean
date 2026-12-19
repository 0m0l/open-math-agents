import OMAStatements.S_mo_64793
import Mathlib

/-!
X is closed (two polynomial equations) and lies in the box [-1,1]^4, hence compact.
The critical values are exactly [-1,1]: any critical point has z^2 ≤ 1, and for r in [-1,1]
the point (0, 0, sqrt (1 - r^2), r) is critical with z = r. An interval of positive length is infinite.
-/

theorem OMA.solution : type_of% @OMA.S_mo_64793.main := by
  have h1 : IsClosed {p : OMA.S_mo_64793.Ambient | p.1 * p.2.1 = 0} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h2 : IsClosed {p : OMA.S_mo_64793.Ambient |
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 1} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hc : IsClosed OMA.S_mo_64793.X := h1.inter h2
  have hsub : OMA.S_mo_64793.X ⊆
      Set.Icc ((-1, -1, -1, -1) : OMA.S_mo_64793.Ambient) (1, 1, 1, 1) := by
    rintro ⟨x, y, w, z⟩ hp
    have h : x ^ 2 + y ^ 2 + w ^ 2 + z ^ 2 = 1 := hp.2
    rw [Set.mem_Icc]
    simp only [Prod.mk_le_mk]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg w, sq_nonneg z]
  have hEq : OMA.S_mo_64793.CriticalValues = Set.Icc (-1 : ℝ) 1 := by
    ext r
    constructor
    · rintro ⟨⟨x, y, w, z⟩, hp, rfl, -⟩
      have h : x ^ 2 + y ^ 2 + w ^ 2 + z ^ 2 = 1 := hp.2
      show -1 ≤ z ∧ z ≤ 1
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg w, sq_nonneg z]
    · rintro ⟨hr1, hr2⟩
      refine ⟨(0, 0, Real.sqrt (1 - r ^ 2), r), ?_, rfl, ?_⟩
      · show (0 : ℝ) * 0 = 0 ∧ (0 : ℝ) ^ 2 + 0 ^ 2 + Real.sqrt (1 - r ^ 2) ^ 2 + r ^ 2 = 1
        rw [Real.sq_sqrt (by nlinarith)]
        constructor <;> ring
      · show 2 * (0 : ℝ) ^ 2 - 2 * 0 ^ 2 = 0 ∧ 2 * (0 : ℝ) * Real.sqrt (1 - r ^ 2) = 0 ∧
          2 * (0 : ℝ) * Real.sqrt (1 - r ^ 2) = 0
        exact ⟨by ring, by ring, by ring⟩
  refine ⟨isCompact_Icc.of_isClosed_subset hc hsub, hEq, ?_⟩
  rw [hEq]
  exact Set.Icc_infinite (by norm_num)
