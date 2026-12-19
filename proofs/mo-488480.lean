import OMAStatements.S_mo_488480

/-! MathOverflow 488480. This shortens the original integral-intertwiner
proof by @AndrewG179 (commit d06e5e0475daf4fc6704c49b786b3f800b6cfd29). Invertibility
of each integral combination is exactly the same residue determinant test
in both directions. -/

open OMA.S_mo_488480 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_488480.main := by
  classical
  intro p n _ A B
  refine ⟨IsNoetherian.noetherian _, ?_⟩
  intro k E hE
  let f := (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  have test (a : Fin k → ℤ_[p]) :
      IsUnit (∑ i, a i • E i) ↔ (∑ i, f (a i) • (E i).map f).det ≠ 0 := by
    have h : (∑ i, a i • E i).map f = ∑ i, f (a i) • (E i).map f := by
      ext x y
      simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← h, isUnit_iff_isUnit_det]
    change IsUnit _ ↔ (f.mapMatrix _).det ≠ 0
    rw [← f.map_det]
    change IsUnit _ ↔ _ ∉ RingHom.ker PadicInt.toZMod
    rw [PadicInt.ker_toZMod]
    exact not_not.symm
  have span (X : Mat p n) : (∃ a : Fin k → ℤ_[p], ∑ i, a i • E i = X) ↔
      X * A = B * X := by rw [← Submodule.mem_span_range_iff_exists_fun, hE]; rfl
  constructor
  · rintro ⟨U, h⟩
    obtain ⟨a, ha⟩ := (span _).2 (U.mul_inv_eq_iff_eq_mul.mp h)
    exact ⟨_, (test a).mp (ha ▸ U.isUnit)⟩
  · rintro ⟨c, hc⟩
    let a (i : Fin k) : ℤ_[p] := (c i).val
    have hu := (test a).2 (by simpa [f, a] using hc)
    exact ⟨hu.unit, hu.unit.mul_inv_eq_iff_eq_mul.mpr ((span _).1 ⟨a, rfl⟩)⟩
