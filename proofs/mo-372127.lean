import OMAStatements.S_mo_372127

open OMA.S_mo_372127

namespace OMA.P_mo_372127

@[simp] lemma image_letter (i : Fin 3) :
    wordImage (letter i) = MonoidAlgebra.single (FreeMonoid.ofList [i]) 1 := by
  simp [wordImage, letter, FreeMonoid.ofList_singleton]

@[simp] lemma image_bracket (i j : Fin 3) :
    wordImage ⁅letter i, letter j⁆ =
      MonoidAlgebra.single (FreeMonoid.ofList [i,j]) 1 -
      MonoidAlgebra.single (FreeMonoid.ofList [j,i]) 1 := by
  simp only [LieHom.map_lie, image_letter, LieRing.of_associative_ring_bracket,
    MonoidAlgebra.single_mul_single, mul_one] <;> rfl

@[simp] lemma word_coeff (v u : List (Fin 3)) (a : ℚ) :
    (MonoidAlgebra.single (FreeMonoid.ofList v) a : A).coeff (FreeMonoid.ofList u) =
      if v = u then a else 0 := by
  classical
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma lead_quad (i j : Fin 3) (hij : j < i) :
    hasLeadingWord ⁅letter i, letter j⁆ [i,j] 1 := by
  classical
  have hne : [j,i] ≠ [i,j] := by simp [ne_of_lt hij]
  refine ⟨one_ne_zero, ?_, ?_⟩
  · simp only [map_sub, image_bracket, image_letter, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, word_coeff]
    simp [hne]
  · intro u hu
    by_cases h : u = [i,j]
    · exact Or.inl h
    by_cases h' : u = [j,i]
    · subst u
      exact Or.inr (Or.inr ⟨rfl, List.Lex.rel hij⟩)
    · simp only [image_bracket, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, word_coeff] at hu
      simp [Ne.symm h, Ne.symm h'] at hu

lemma lead_quad_sub (i j k : Fin 3) (hij : j < i) :
    hasLeadingWord (⁅letter i, letter j⁆ - letter k) [i,j] 1 := by
  classical
  have hne : [j,i] ≠ [i,j] := by simp [ne_of_lt hij]
  refine ⟨one_ne_zero, ?_, ?_⟩
  · simp only [map_sub, image_bracket, image_letter, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, word_coeff]
    simp [hne]
  · intro u hu
    by_cases h : u = [i,j]
    · exact Or.inl h
    by_cases h' : u = [j,i]
    · subst u
      exact Or.inr (Or.inr ⟨rfl, List.Lex.rel hij⟩)
    by_cases h'' : u = [k]
    · subst u
      exact Or.inr (Or.inl (by simp))
    · simp only [map_sub, image_bracket, image_letter, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, word_coeff] at hu
      simp [Ne.symm h, Ne.symm h', Ne.symm h''] at hu

lemma lead_neg (i : Fin 3) : hasLeadingWord (-letter i) [i] (-1) := by
  classical
  refine ⟨by norm_num, ?_, ?_⟩
  · simp [MonoidAlgebra.coeff_neg]
  · intro u hu
    left
    by_contra h
    simp only [map_neg, image_letter, MonoidAlgebra.coeff_neg, Finsupp.neg_apply, word_coeff] at hu
    simp [Ne.symm h] at hu

lemma coeff_one_mul (a b : A) : (a*b).coeff 1 = a.coeff 1 * b.coeff 1 := by
  classical
  rw [MonoidAlgebra.coeff_mul_antidiag a b 1 ({(1,1)} : Finset (FreeMonoid (Fin 3) × FreeMonoid (Fin 3)))]
  · simp
  · rintro ⟨u,v⟩
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩
      simp
    · intro h
      have hh := congrArg FreeMonoid.toList h
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_one, List.append_eq_nil_iff] at hh
      exact ⟨FreeMonoid.toList.injective hh.1, FreeMonoid.toList.injective hh.2⟩

lemma empty_coeff (p : L) : (wordImage p).coeff (FreeMonoid.ofList []) = 0 := by
  classical
  letI : LieRing ℚ := LieRing.ofAssociativeRing
  letI : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra
  let C : A →ₗ⁅ℚ⁆ ℚ :=
    { toFun := fun a => a.coeff 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := by
        intro a b
        change (a*b-b*a).coeff 1 = a.coeff 1 * b.coeff 1 - b.coeff 1 * a.coeff 1
        simp [MonoidAlgebra.coeff_sub, coeff_one_mul] }
  have hc : C.comp wordImage = 0 := by
    apply FreeLieAlgebra.hom_ext
    intro i
    change (wordImage (letter i)).coeff (FreeMonoid.ofList []) = 0
    simp
  exact LieHom.congr_fun hc p

lemma neg_mem (x y z : L) :
    -y ∈ LieSubmodule.lieSpan ℚ L ({⁅x,y⁆ - x, ⁅y,z⁆, ⁅x,z⁆ - y} : Set L) := by
  let f := ⁅x,y⁆ - x
  let g := ⁅y,z⁆
  let h := ⁅x,z⁆ - y
  let I : LieIdeal ℚ L := LieSubmodule.lieSpan ℚ L ({f,g,h} : Set L)
  change -y ∈ I
  have hf : f ∈ I := LieSubmodule.subset_lieSpan (by simp)
  have hg : g ∈ I := LieSubmodule.subset_lieSpan (by simp)
  have hh : h ∈ I := LieSubmodule.subset_lieSpan (by simp)
  have he : ⁅f,z⁆ - ⁅x,g⁆ + ⁅y,h⁆ + h = -y := by
    dsimp [f,g,h]
    rw [sub_lie, lie_lie, lie_sub, lie_self]
    abel
  rw [← he]
  exact I.add_mem (I.add_mem (I.sub_mem (lie_mem_left ℚ L I _ _ hf) (lie_mem_right ℚ L I _ _ hg))
    (lie_mem_right ℚ L I _ _ hh)) hh

end OMA.P_mo_372127

open OMA.P_mo_372127

theorem OMA.solution : type_of% @OMA.S_mo_372127.main := by
  dsimp only
  have hm := neg_mem (letter 2) (letter 1) (letter 0)
  have hl := lead_neg 1
  refine ⟨lead_quad_sub 2 1 2 (by decide), lead_quad 1 0 (by decide),
    lead_quad_sub 2 0 1 (by decide), hm, ?_, hl, ?_⟩
  · intro hz
    have he := hl.2.1
    rw [hz, map_zero] at he
    norm_num at he
  · intro G hG
    obtain ⟨p,hp,v,hv,hi⟩ := hG.2.2 _ hm _ _ hl
    refine ⟨p,hp,v,?_,hv⟩
    rcases (List.infix_singleton_iff v (1 : Fin 3)).mp hi with h | h
    · subst v
      have he := hv.2.1
      rw [empty_coeff] at he
      norm_num at he
    · subst v
      rfl
