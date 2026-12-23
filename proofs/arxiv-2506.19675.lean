-- Credit: @zhibuzhibu
import OMAStatements.S_arxiv_2506_19675

namespace OMA.Work

noncomputable def permutationEnumeration :
    {f : Fin 4 → Fin 4 // Function.Bijective f} ≃ Equiv.Perm (Fin 4) where
  toFun f := Equiv.ofBijective f.val f.property
  invFun p := ⟨p, p.bijective⟩
  left_inv f := by
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Equiv.ext
    intro i
    rfl

noncomputable def permutationFintype : Fintype (Equiv.Perm (Fin 4)) :=
  Fintype.ofEquiv
    {f : Fin 4 → Fin 4 // Function.Bijective f}
    permutationEnumeration

def permutationDecidableEq : DecidableEq (Equiv.Perm (Fin 4)) :=
  fun p q =>
    if h : ∀ i : Fin 4, p i = q i then
      isTrue (Equiv.ext h)
    else
      isFalse (fun hpq =>
        h (fun i =>
          congrArg (fun r : Equiv.Perm (Fin 4) => r i) hpq))

theorem permutation_card :
    @Fintype.card (Equiv.Perm (Fin 4)) permutationFintype = 24 := by
  decide +kernel

theorem permutation_breadth :
    @OMA.S_arxiv_2506_19675.globalBreadth
      (Equiv.Perm (Fin 4)) inferInstance
      permutationFintype permutationDecidableEq = 5 := by
  decide +kernel

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_19675.main := by
  have hb := OMA.Work.permutation_breadth
  have hc := OMA.Work.permutation_card
  have hf :
      OMA.Work.permutationFintype =
        (inferInstance : Fintype (Equiv.Perm (Fin 4))) :=
    Subsingleton.elim _ _
  have hd :
      OMA.Work.permutationDecidableEq =
        (inferInstance : DecidableEq (Equiv.Perm (Fin 4))) :=
    Subsingleton.elim _ _
  rw [hf, hd] at hb
  rw [hf] at hc
  refine ⟨hb, ?_⟩
  unfold OMA.S_arxiv_2506_19675.InClassH
  rw [hb, hc]
  norm_num
