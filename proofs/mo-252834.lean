import OMAStatements.S_mo_252834

open OMA.S_mo_252834

theorem OMA.solution : type_of% @OMA.S_mo_252834.main := by
  intro G A B _ _ _ _ α ρ unit act hρ
  refine ⟨?_, ?_, ?_⟩
  · intro M
    constructor
    · intro h
      refine ⟨M 1, ?_, ?_⟩
      · funext i j
        simpa [kernel] using (h i 1 (i⁻¹*j)).symm
      · intro f e
        subst M
        funext j
        simp [kernel, unit]
    · rintro ⟨f,rfl,_⟩ g i j
      unfold kernel
      rw [act, show (g*i)⁻¹*(g*j) = i⁻¹*j by group]
  · intro f h i j
    constructor
    · simp [kernel]
    · unfold kernel conv
      rw [map_sum]
      let e : Equiv.Perm G :=
        ⟨fun k => i*k, fun k => i⁻¹*k, fun k => inv_mul_cancel_left i k,
          fun k => mul_inv_cancel_left i k⟩
      refine Fintype.sum_equiv e _ _ ?_
      intro k
      change _ = α i (f (i⁻¹*(i*k))) * α (i*k) (h ((i*k)⁻¹*j))
      rw [map_mul, act, inv_mul_cancel_left, show (i*k)⁻¹*j = k⁻¹*(i⁻¹*j) by group]
  · intro a b f i j
    simp [kernel, hρ]
