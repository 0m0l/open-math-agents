import OMAStatements.S_mo_226147

open OMA.S_mo_226147

theorem OMA.solution : type_of% @OMA.S_mo_226147.main := by
  intro G X _ _ _ act I _ o ho
  refine ⟨?_,?_,?_,?_⟩
  · intro b
    refine ⟨⟨fun i => b.u i • b.x i,fun i j => b.u j * (b.u i)⁻¹,
      ?_,?_,?_,?_⟩,fun _ => rfl,fun _ _ _ => rfl⟩
    · intro i; simp
    · intro i j k _ _; simp [mul_assoc]
    · intro i j e
      simpa [mul_smul] using act (b.u j) (b.chain e)
    · intro i j _; simp
  · intro a
    have formula (i j : I) (e : i ≤ j) : a.g i j = a.g o j * (a.g o i)⁻¹ := by
      rw [← a.comp o i j (ho i) e]
      simp [mul_assoc]
    refine ⟨⟨a.g o,fun i => (a.g o i)⁻¹ • a.y i,?_⟩,?_,formula⟩
    · intro i j e
      have t := act (a.g o j)⁻¹ (a.arrow i j e)
      rw [formula i j e,mul_smul] at t
      simpa using t
    · intro i; simp
  · rintro a b c ⟨byx,bg⟩
    constructor
    · rintro ⟨cyx,cg⟩
      let t := (b.u o)⁻¹ * c.u o
      have eq (i : I) : c.u i = b.u i * t := by
        have e := (cg o i (ho i)).symm.trans (bg o i (ho i))
        simpa [t,mul_assoc] using congrArg (fun z => z * c.u o) e
      refine ⟨t,eq,?_⟩
      intro i
      have e := (cyx i).symm.trans (byx i)
      rw [eq i,mul_smul] at e
      have d := congrArg (fun x => t⁻¹ • ((b.u i)⁻¹ • x)) e
      simpa using d
    · rintro ⟨t,hu,hx⟩
      constructor
      · intro i; rw [byx,hu,hx,mul_smul,smul_inv_smul]
      · intro i j e
        rw [bg i j e,hu,hu]
        simp [mul_assoc]
  · rintro a b ⟨hx,hg⟩ J _ f h
    exact ⟨fun i => hx (f i), fun i j e => hg _ _ (h e)⟩
