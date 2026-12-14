import OMAStatements.S_mo_161877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161877.main := by
  rintro ⟨f, hf⟩
  have key : ∀ σ : Equiv.Perm (Fin 5), σ ^ 4 = 1 → Equiv.Perm.sign σ = 1 → σ ^ 2 = 1 := by
    decide +kernel
  have hz : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := by decide
  have h4 : (DihedralGroup.r 1 : DihedralGroup 4) ^ 4 = 1 := by decide
  have h2 : (DihedralGroup.r 1 : DihedralGroup 4) ^ 2 ≠ 1 := by decide
  apply h2
  apply hf
  rw [map_pow, map_one]
  have hf4 : f (DihedralGroup.r 1) ^ 4 = 1 := by rw [← map_pow, h4, map_one]
  generalize f (DihedralGroup.r 1) = y at hf4 ⊢
  obtain ⟨z, ⟨σ, hσ⟩⟩ := y
  have hσ4 : σ ^ 4 = 1 := by
    have := congrArg (fun p => (p.2 : Equiv.Perm (Fin 5))) hf4
    simpa using this
  refine Prod.ext (by simpa using hz z) (Subtype.ext ?_)
  simpa using key σ hσ4 (Equiv.Perm.mem_alternatingGroup.mp hσ)
