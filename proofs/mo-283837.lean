import OMAStatements.S_mo_283837

namespace OMA.S_mo_283837

private theorem matrix_ext_of_apply {A : Type} [CommRing A] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) A}
    (h : ∀ x, M.mulVecLin x = N.mulVecLin x) : M = N := by
  apply Matrix.toLin'.injective
  simp only [Matrix.toLin'_apply']
  exact LinearMap.ext h

private theorem corner_ext_of_val {A : Type} [CommRing A] {n : ℕ}
    {e : Matrix (Fin n) (Fin n) A} {he : e * e = e}
    {M N : CornerRing A n e he} (h : M.val = N.val) : M = N := by
  cases M
  cases N
  cases h
  rfl

end OMA.S_mo_283837

open OMA.S_mo_283837 in
theorem OMA.solution : type_of% @OMA.S_mo_283837.main := by
  intro A _ n e he
  let V := Fin n → A
  let P := LinearMap.range e.mulVecLin
  let p : V →ₗ[A] P := e.mulVecLin.rangeRestrict
  let i : P →ₗ[A] V := P.subtype
  have hp (x : V) : i (p x) = e.mulVecLin x := rfl
  have hi (x : P) : e.mulVecLin (i x) = i x := by
    obtain ⟨y, hy⟩ := x.property
    change e.mulVecLin (x : V) = (x : V)
    rw [← hy]
    simpa only [Matrix.mulVecLin_mul, LinearMap.comp_apply] using
      congrArg (fun M : Matrix (Fin n) (Fin n) A => M.mulVecLin y) he
  have hleft (M : CornerRing A n e he) (x : V) :
      e.mulVecLin (M.val.mulVecLin x) = M.val.mulVecLin x := by
    have h := congrArg (fun N : CornerRing A n e he => N.val.mulVecLin x) (one_mul M)
    change (e * M.val).mulVecLin x = M.val.mulVecLin x at h
    simpa only [Matrix.mulVecLin_mul, LinearMap.comp_apply] using h
  have hright (M : CornerRing A n e he) (x : V) :
      M.val.mulVecLin (e.mulVecLin x) = M.val.mulVecLin x := by
    have h := congrArg (fun N : CornerRing A n e he => N.val.mulVecLin x) (mul_one M)
    change (M.val * e).mulVecLin x = M.val.mulVecLin x at h
    simpa only [Matrix.mulVecLin_mul, LinearMap.comp_apply] using h
  let F (M : CornerRing A n e he) : Module.End A P := p.comp (M.val.mulVecLin.comp i)
  have hF (M : CornerRing A n e he) (x : P) :
      i (F M x) = M.val.mulVecLin (i x) := hleft M (i x)
  let G (f : Module.End A P) : Matrix (Fin n) (Fin n) A :=
    Matrix.toLin'.symm (i.comp (f.comp p))
  have hG (f : Module.End A P) (x : V) : (G f).mulVecLin x = i (f (p x)) := by
    have h : Matrix.toLin' (G f) = i.comp (f.comp p) :=
      Matrix.toLin'.apply_symm_apply _
    rw [Matrix.toLin'_apply'] at h
    exact LinearMap.congr_fun h x
  let H (f : Module.End A P) : CornerRing A n e he := ⟨G f, by
    apply matrix_ext_of_apply
    intro x
    simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, hG, hi]
    have hx : p (e.mulVecLin x) = p x := by
      apply Subtype.ext
      change i (p (e.mulVecLin x)) = i (p x)
      rw [hp, ← hp x, hi]
    rw [hx]⟩
  refine ⟨{
    toFun := F
    invFun := H
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_
    map_add' := ?_ }⟩
  · intro M
    apply corner_ext_of_val
    apply matrix_ext_of_apply
    intro x
    change (G (F M)).mulVecLin x = M.val.mulVecLin x
    rw [hG, hF, hp, hright]
  · intro f
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change i (F (H f) x) = i (f x)
    rw [hF]
    change (G f).mulVecLin (i x) = i (f x)
    rw [hG]
    have hx : p (i x) = x := Subtype.ext (hi x)
    rw [hx]
  · intro M N
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change i (F (M * N) x) = i (F M (F N x))
    rw [hF, hF, hF]
    change (M.val * N.val).mulVecLin (i x) = _
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply]
  · intro M N
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change i (F (M + N) x) = i (F M x) + i (F N x)
    rw [hF, hF, hF]
    change (M.val + N.val).mulVecLin (i x) = _
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
