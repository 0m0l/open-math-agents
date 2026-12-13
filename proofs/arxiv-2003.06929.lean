import OMAStatements.S_arxiv_2003_06929

open OMA.S_arxiv_2003_06929

-- Two vertices of dimensions 0 and 1 (d = Fin.val), arrows only into vertex 0, one loop there.
-- Every representation is trivial, so Kac polynomial 1 has trailing degree 0, but the formula gives 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2003_06929.main) := fun h => absurd (h 2 (fun _ j => 1 - j.1) Fin.val 1 (fun K _ _ => by
    have : Unique (AbsoluteRep K (n := 2) (fun _ j => 1 - j.1) Fin.val) := ⟨⟨⟨fun _ _ _ => 0, ⟨1, one_pos⟩, fun e he _ => ?_⟩⟩, fun x => Subtype.ext (by funext i j k r; exact (k.cast (Nat.sub_eq_zero_of_le r.pos)).elim0)⟩
    · simp
    have k : ∀ m : Matrix (Fin 1) (Fin 1) (AlgebraicClosure K), m * m = m → m = 0 ∨ m = 1 := fun m hm => by simp [← Matrix.ext_iff, Matrix.mul_apply] at hm ⊢; exact IsIdempotentElem.iff_eq_zero_or_one.1 hm
    rcases k _ (he 1) with h | h <;> [left; right] <;> exact Fin.forall_fin_two.2 ⟨funext (·.elim0), h⟩) one_ne_zero) (by simp)
