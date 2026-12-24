import OMAStatements.S_mo_437995
open scoped RealInnerProductSpace
open OMA.S_mo_437995

theorem OMA.solution : type_of% @OMA.S_mo_437995.main := by
  intro n p hp
  have zero : (0 : V n) ∈ domain p := by
    have nonzero (i : Fin n) : 2*p i ≠ 0 := (mul_pos (by norm_num) (hp i)).ne'
    simp [domain, Real.zero_rpow, nonzero]
  have radial : StarConvex ℝ 0 (domain p) := by
    rw [starConvex_zero_iff]
    intro x hx a ha h1
    simp only [domain, Set.mem_setOf_eq] at hx ⊢
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hx
    apply Real.rpow_le_rpow (abs_nonneg _) _ (mul_pos (by norm_num) (hp i)).le
    change |a * x i| ≤ |x i|
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  have origin : 0 ∈ test p := by
    intro v _ _
    simpa using zero
  have star : StarConvex ℝ 0 (test p) := by
    rw [starConvex_zero_iff]
    intro z hz a ha h1
    by_cases h : a = 0
    · simpa [h] using origin
    intro v hv orth
    change ⟪v, a • z.2⟫ = 0 at orth
    rw [real_inner_smul_right] at orth
    have hmem := hz v hv ((mul_eq_zero.mp orth).resolve_left h)
    change a • z.1 + ‖a • z.2‖ • v ∈ domain p
    rw [norm_smul, Real.norm_of_nonneg ha, ← smul_smul, ← smul_add]
    exact starConvex_zero_iff.mp radial hmem ha h1
  refine ⟨radial, star, ?_⟩
  intro x y
  change (∃ u ∈ domain p, JoinedIn (test p) (x,y) (u,0)) ↔ (x,y) ∈ test p
  constructor
  · rintro ⟨_,_,path⟩
    exact path.source_mem
  · intro h
    exact ⟨0, zero, (star.isPathConnected origin).joinedIn _ h _ origin⟩
