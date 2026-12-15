import OMAReductions.R_aist_three_mols_order_10_R1_H2_R1_H1_R1

-- Step aist-three-mols-order-10.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction aist-three-mols-order-10.R1.H2.R1.H1.R1
-- Credit: @vavo

open OMA.S_aist_three_mols_order_10 OMA.R_aist_three_mols_order_10_R1

theorem OMA.solution : OMA.R_aist_three_mols_order_10_R1_H2_R1_H1_R1.H2 := by
  intro C h
  let e := Equiv.ofBijective _ (h 0 1 (by decide))
  let k (i : Fin 3) : Fin 5 := ⟨i.val + 2, by omega⟩
  let L (i : Fin 3) (r c : Fin 10) := C (e.symm (r,c)) (k i)
  have coords (p : Fin 10 × Fin 10) :
      (C (e.symm p) 0, C (e.symm p) 1) = p := e.apply_symm_apply p
  have latin (i : Fin 3) : IsLatin (L i) := by
    constructor
    · intro r
      apply Finite.injective_iff_bijective.mp
      intro x y eq
      have inj := (h 0 (k i) (by simp only [k, ne_eq, Fin.ext_iff]; omega)).1
      have he := @inj
        (e.symm (r,x)) (e.symm (r,y))
        (Prod.ext ((congrArg Prod.fst (coords (r,x))).trans
          (congrArg Prod.fst (coords (r,y))).symm) eq)
      exact congrArg Prod.snd (e.symm.injective he)
    · intro c
      apply Finite.injective_iff_bijective.mp
      intro x y eq
      have inj := (h 1 (k i) (by simp only [k, ne_eq, Fin.ext_iff]; omega)).1
      have he := @inj
        (e.symm (x,c)) (e.symm (y,c))
        (Prod.ext ((congrArg Prod.snd (coords (x,c))).trans
          (congrArg Prod.snd (coords (y,c))).symm) eq)
      exact congrArg Prod.fst (e.symm.injective he)
  have orth (i j : Fin 3) (ne : i ≠ j) : Orthogonal (L i) (L j) :=
    (h (k i) (k j) (by simp only [k, ne_eq, Fin.ext_iff]; omega)).comp e.symm.bijective
  obtain ⟨A,B,G,D,ha,hb,hab,hg,hd,⟨f⟩,hw⟩ :=
    certificate_of_triple ⟨L,latin,orth⟩
  exact ⟨A,B,G,D,ha,hb,hab,hg,hd,f,(extend_eight_iff G D f).mpr hw⟩
