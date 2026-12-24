import OMAStatements.S_mo_104523

/-! For the involution given by negation, every vector is anti-invariant
and only zero is invariant. Surjectivity would give the constant vector
one an invariant preimage.
The counterexample also appears in the original MathOverflow discussion
and the accepted proof by @marcusbuffett.
Source: https://github.com/lefttosolve2/open-math-agents/pull/79999 -/

open OMA.S_mo_104523 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104523.main) := by
  intro claim
  let σ := AddEquiv.neg (Fin 8 → ℤ)
  obtain ⟨e, _⟩ := claim σ neg_neg (by simp [σ, B, Matrix.mulVec_neg])
  let v : Fin 8 → ℤ := fun _ => 1
  let ones : Lminus σ := ⟨v, show -v + v = 0 from neg_add_cancel v⟩
  obtain ⟨x, hx⟩ := e.surjective ones
  have hz : x = 0 := Subtype.ext (neg_eq_self.mp (sub_eq_zero.mp x.property))
  rw [hz, map_zero] at hx
  have impossible : (0 : ℤ) = 1 := congrFun (congrArg Subtype.val hx) 0
  contradiction
