import OMAStatements.S_mo_43183

/-!
Source: https://mathoverflow.net/questions/43183
Credit: @Kay0k1

Combinatorics of split iterated projective lines on finite field points: each fiber is one affine chart plus infinity. Counts all set-theoretic sections of the final projection, not algebraic sections or twisted towers.
-/

open OMA.S_mo_43183

theorem OMA.solution : type_of% @OMA.S_mo_43183.main := by
  intro K _ _ _ n
  classical
  let B := Fin n → Option K
  let e : {s : B → B × Option K // ∀ x, (s x).1 = x} ≃ (B → Option K) :=
    { toFun := fun s x => (s.val x).2
      invFun := fun f => ⟨fun x => (x,f x), fun _ => rfl⟩
      left_inv := by
        intro s
        apply Subtype.ext
        funext x
        exact Prod.ext (s.property x).symm rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  simp [B, Fintype.card_fun]
