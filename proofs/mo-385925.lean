import OMAStatements.S_mo_385925

open OMA.S_mo_385925 in
theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  intro k L _ _ _ h D
  have hc : ∀ d ∈ D, ∀ z : L, ⁅d, z⁆ = 0 := by
    intro d hd z
    induction hd using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      rw [← lie_skew, h]; simp
    | zero => simp
    | add x y _ _ hx hy => simp [add_lie, hx, hy]
    | smul c x _ hx => simp [smul_lie, hx]
  have hc' : ∀ d ∈ D, ∀ z : L, ⁅z, d⁆ = 0 := by
    intro d hd z
    rw [← lie_skew, hc d hd z]; simp
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective D.mkQ (Submodule.range_mkQ D)
  have hs' : ∀ q, D.mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
  have hmem : ∀ x : L, x - s (D.mkQ x) ∈ D := by
    intro x
    have : x - s (D.mkQ x) ∈ LinearMap.ker D.mkQ := by
      rw [LinearMap.mem_ker, map_sub, hs']; simp
    rwa [Submodule.ker_mkQ] at this
  refine ⟨s, { toFun := fun x => (D.mkQ x, ⟨x - s (D.mkQ x), hmem x⟩)
               map_add' := ?_
               map_smul' := ?_
               invFun := fun qd => s qd.1 + qd.2
               left_inv := ?_
               right_inv := ?_ }, hs', ?_, ?_⟩
  · intro x y
    ext
    · simp
    · simp; abel
  · intro c x
    ext
    · simp
    · simp [smul_sub]
  · intro x
    simp
  · rintro ⟨q, d⟩
    have hd : D.mkQ (d : L) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact d.2
    apply Prod.ext
    · show D.mkQ (s q + (d : L)) = q
      rw [map_add, hs', hd, add_zero]
    · apply Subtype.ext
      show (s q + (d : L)) - s (D.mkQ (s q + (d : L))) = d
      rw [map_add, hs', hd, add_zero]; abel
  · intro x; rfl
  · intro x y
    have hb : D.mkQ ⁅x, y⁆ = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact Submodule.subset_span ⟨(x, y), rfl⟩
    refine ⟨?_, ?_⟩
    · show D.mkQ ⁅x, y⁆ = 0
      exact hb
    · show ⁅x, y⁆ - s (D.mkQ ⁅x, y⁆) = _
      rw [hb, map_zero, sub_zero]
      have e1 : ⁅x, y⁆ = ⁅s (D.mkQ x) + (x - s (D.mkQ x)), s (D.mkQ y) + (y - s (D.mkQ y))⁆ := by
        rw [add_sub_cancel, add_sub_cancel]
      rw [e1]
      simp only [add_lie, lie_add, hc _ (hmem x), hc' _ (hmem y)]
      simp
