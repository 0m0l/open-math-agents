import OMAStatements.S_mo_396878

open OMA.S_mo_396878 Quaternion

theorem OMA.solution : type_of% @OMA.S_mo_396878.main := by
  constructor
  · intro x y
    apply Quaternion.ext <;> simp [qmul] <;> ring
  · intro a b c d
    have hcomponents : examplePoly (cplx a b) (cplx c d) =
        (⟨-c - (c * a - d * b) - a, d - (c * b + d * a) - b, b, a⟩ : H) := by
      apply Quaternion.ext <;> simp [examplePoly] <;> simp [qmul, cplx, qi, qj, qk] <;> ring
    rw [hcomponents]
    constructor
    · intro h
      have ha : a = 0 := congrArg (fun x : H => x.imK) h
      have hb : b = 0 := congrArg (fun x : H => x.imJ) h
      have hc : c = 0 := by
        simpa [ha, hb] using congrArg (fun x : H => x.re) h
      have hd : d = 0 := by
        simpa [ha, hb] using congrArg (fun x : H => x.imI) h
      exact ⟨ha, hb, hc, hd⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      apply Quaternion.ext <;> simp
