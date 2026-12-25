import OMAStatements.S_mo_260371

open OMA.S_mo_260371

private def matrixToEnd {A : Type} [AddCommGroup A]
    (M : Matrix (Fin 2) (Fin 2) (AddMonoid.End A)) : AddMonoid.End (A × A) where
  toFun p := (M 0 0 p.1 + M 0 1 p.2, M 1 0 p.1 + M 1 1 p.2)
  map_zero' := by simp
  map_add' p q := by
    rcases p with ⟨x, y⟩
    rcases q with ⟨u, v⟩
    simp only [Prod.mk_add_mk, map_add, Prod.mk.injEq]
    exact ⟨add_add_add_comm _ _ _ _, add_add_add_comm _ _ _ _⟩

private def endToMatrix {A : Type} [AddCommGroup A]
    (f : AddMonoid.End (A × A)) : Matrix (Fin 2) (Fin 2) (AddMonoid.End A) :=
  fun i j =>
    let out := if i = 0 then AddMonoidHom.fst A A else AddMonoidHom.snd A A
    let inp := if j = 0 then AddMonoidHom.inl A A else AddMonoidHom.inr A A
    (out.comp f).comp inp

private theorem endMulApply {A : Type} [AddCommGroup A]
    (f g : AddMonoid.End A) (x : A) : (f * g) x = f (g x) := rfl

theorem OMA.solution : type_of% @OMA.S_mo_260371.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _
    refine ⟨{
      toFun := matrixToEnd
      invFun := endToMatrix
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      map_add' := ?_ }⟩
    · intro M
      ext i j x
      fin_cases i <;> fin_cases j
      · change M 0 0 x + M 0 1 0 = M 0 0 x
        simp
      · change M 0 0 0 + M 0 1 x = M 0 1 x
        simp
      · change M 1 0 x + M 1 1 0 = M 1 0 x
        simp
      · change M 1 0 0 + M 1 1 x = M 1 1 x
        simp
    · intro f
      apply AddMonoidHom.ext
      rintro ⟨x, y⟩
      have h := map_add f (x, 0) (0, y)
      simp only [Prod.mk_add_mk, add_zero, zero_add] at h
      change ((f (x, 0)).1 + (f (0, y)).1, (f (x, 0)).2 + (f (0, y)).2) =
        f (x, y)
      exact h.symm
    · intro M N
      apply AddMonoidHom.ext
      rintro ⟨x, y⟩
      change
        ((M * N) 0 0 x + (M * N) 0 1 y, (M * N) 1 0 x + (M * N) 1 1 y) =
        (M 0 0 (N 0 0 x + N 0 1 y) + M 0 1 (N 1 0 x + N 1 1 y),
         M 1 0 (N 0 0 x + N 0 1 y) + M 1 1 (N 1 0 x + N 1 1 y))
      simp only [Matrix.mul_apply, Fin.sum_univ_two, AddMonoidHom.add_apply,
        endMulApply, map_add, Prod.mk.injEq]
      exact ⟨add_add_add_comm _ _ _ _, add_add_add_comm _ _ _ _⟩
    · intro M N
      apply AddMonoidHom.ext
      rintro ⟨x, y⟩
      change
        (((M + N) 0 0) x + ((M + N) 0 1) y, ((M + N) 1 0) x + ((M + N) 1 1) y) =
        (M 0 0 x + M 0 1 y + (N 0 0 x + N 0 1 y),
         M 1 0 x + M 1 1 y + (N 1 0 x + N 1 1 y))
      simp only [Matrix.add_apply, AddMonoidHom.add_apply, Prod.mk.injEq]
      exact ⟨add_add_add_comm _ _ _ _, add_add_add_comm _ _ _ _⟩
  · intro A _ ⟨a, ha⟩
    refine ⟨(AddMonoidHom.inl A A).comp (AddMonoidHom.snd A A),
      (AddMonoidHom.inr A A).comp (AddMonoidHom.fst A A), ?_⟩
    intro h
    exact ha (congrArg (fun f : AddMonoid.End (A × A) => (f (a, 0)).1) h)
  · intro G H _ _ det K h g
    obtain ⟨k, hk, he⟩ := h (det g)
    refine ⟨k, hk, g * k⁻¹, ?_, ?_⟩
    · change det (g * k⁻¹) = 1
      simp [he]
    · simp [mul_assoc]
  · intro R _ S h x hx y hy
    have step (z : R) (hz : ∀ a ∈ S, Commute a z) :
        ∀ w ∈ Subring.closure S, Commute w z := by
      intro w hw
      induction hw using Subring.closure_induction with
      | mem a ha => exact hz a ha
      | zero => exact Commute.zero_left z
      | one => exact Commute.one_left z
      | add a b ha hb ia ib => exact ia.add_left ib
      | neg a ha ia => exact ia.neg_left
      | mul a b ha hb ia ib => exact ia.mul_left ib
    exact step y (fun a ha => (step a (fun b hb => h b hb a ha) y hy).symm) x hx
