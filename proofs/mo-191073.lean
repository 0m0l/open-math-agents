import OMAStatements.S_mo_191073

open OMA.S_mo_191073

namespace OMA.P_mo_191073

lemma discriminant (R : Type) [CommRing R] : (modelE R).Δ = 289 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, modelE]
  ring

lemma firstFactor {A : Type} [AddCommGroup A] (P Q x y : A) :
    sameClass (P,Q) (x,0) (y,0) ↔ x = y ∨ (x = y + P ∧ Q = 0) := by
  simp [sameClass, eq_comm (a := (0 : A))]

end OMA.P_mo_191073

open OMA.P_mo_191073

theorem OMA.solution : type_of% @OMA.S_mo_191073.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _
    refine ⟨discriminant R, ?_, ?_, ?_, ?_⟩
    · rw [WeierstrassCurve.Projective.equation_iff]
      norm_num [modelE, ptP, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    · rw [WeierstrassCurve.Projective.equation_iff]
      norm_num [modelE, ptQ, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring
    · funext i
      fin_cases i <;>
        norm_num [WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negY, modelE, ptP, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    · funext i
      fin_cases i <;>
        norm_num [WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negY, modelE, ptQ, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro K _
    constructor
    · intro c h
      have hz := congrFun h (2 : Fin 3)
      simpa [ptP, neutral] using hz
    · intro htwo c h
      have hx : -(2 : K) = 0 := by
        simpa [ptQ, neutral] using congrFun h (0 : Fin 3)
      exact htwo (neg_eq_zero.mp hx)
  · constructor
    · decide +kernel
    · rw [discriminant]
      decide +kernel
  · intro A _ P Q
    refine ⟨firstFactor P Q, ?_⟩
    intro hP
    constructor
    · intro h hQ
      apply hP
      apply h P 0
      exact (firstFactor P Q P 0).2 (Or.inr ⟨(zero_add P).symm, hQ⟩)
    · intro hQ x y h
      rcases (firstFactor P Q x y).1 h with hxy | ⟨_, hzero⟩
      · exact hxy
      · exact (hQ hzero).elim
  · intro R A V _ _ _ _ P Q
    constructor
    · intro z hz
      refine ⟨z.2, ?_, ?_⟩
      · rcases hz with h | h
        · exact Or.inl (Prod.ext h rfl)
        · exact Or.inr (Prod.ext h (add_zero z.2).symm)
      · intro v hv
        rcases hv with h | h
        · exact (congrArg Prod.snd h).symm
        · simpa using (congrArg Prod.snd h).symm
    · refine ⟨LinearMap.fst R V V, ?_⟩
      intro v w h
      have hw : (v, (0 : V)) = w := by
        rcases h with he | he
        · exact congrArg Prod.snd he
        · simpa using congrArg Prod.snd he
      rw [← hw]
      rfl
