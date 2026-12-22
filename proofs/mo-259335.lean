import OMAStatements.S_mo_259335

open OMA.S_mo_259335

theorem OMA.solution : type_of% @OMA.S_mo_259335.main := by
  intro K _ _
  have h2 : (2 : K) = 0 := CharP.ofNat_eq_zero K 2
  refine ⟨?_, ?_, ?_⟩
  · intro v hv hc hg
    have hx : v 0 = 0 := by
      simpa using congrFun hg (1 : Fin 3)
    have hy : v 1 = 0 := by
      simpa using congrFun hg (0 : Fin 3)
    have hz : v 2 = 0 := by
      simpa [hx, hy] using hc
    apply hv
    funext i
    fin_cases i <;> simp [hx, hy, hz]
  · intro v _
    simp [h2]
  · intro ha α β hab
    letI := ha
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-(β * α)) (n := 2) (by decide)
    refine ⟨![β, α, z], ?_, ?_, ?_⟩
    · intro hv
      apply hab
      have hα : α = 0 := by
        simpa using congrFun hv (1 : Fin 3)
      have hβ : β = 0 := by
        simpa using congrFun hv (0 : Fin 3)
      exact Prod.ext hα hβ
    · simp [hz]
    · simp [h2]
