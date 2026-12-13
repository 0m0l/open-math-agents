import OMAStatements.S_mo_225326
open OMA.S_mo_225326
-- Laws: one simp using 2 = 0 in R; counterexample: dual numbers, where act eps x = act 0 x forces eps = 0.
theorem OMA.solution : type_of% @OMA.S_mo_225326.main := by
  refine ⟨fun R _ _ => by simp [VectorLaws, act, add_sq, add_mul, mul_pow, mul_assoc, mul_add, (by simpa [map_ofNat] using congrArg (algebraMap K R) (by decide : (2:K) = 0) : (2:R) = 0)], by simp [act], ?_⟩
  rintro ⟨_ | n, hn⟩ <;> obtain ⟨e, -, hs⟩ := hn (DualNumber K)
  · simpa [TrivSqZeroExt.ext_iff] using e.injective (Subsingleton.elim (e (.inr 1)) (e 0))
  · simpa [TrivSqZeroExt.ext_iff] using congrFun ((hs 0 _).symm.trans (hs (.inr 1) (e.symm 1))) 0
