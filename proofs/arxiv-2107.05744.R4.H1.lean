import OMAReductions.R_arxiv_2107_05744_R4
import Mathlib
open Finset OMA.S_arxiv_2107_05744

theorem OMA.solution : OMA.R_arxiv_2107_05744_R4.H1 := by
  classical
  intro p hp S size sid
  let f : GroupPoints p × GroupPoints p → GroupPoints p := fun w => w.1 - w.2
  let T := S.offDiag.image f
  have inj : Set.InjOn f S.offDiag := by
    rintro ⟨x,y⟩ hxy ⟨a,b⟩ hab e
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hab
    change x-y = a-b at e
    have q : x+b = a+y := by
      calc
        x+b = x-y+y+b := by abel
        _ = a+y := by rw [e]; abel
    rcases sid x hx b hb a ha y hy q with h | h
    · exact Prod.ext h.1 h.2.symm
    · exact (hne h.1).elim
  have count : T.card = p*p-p := by
    unfold T
    rw [card_image_of_injOn inj, offDiag_card, size]
  have total : Tᶜ.card + T.card = p*p := by
    rw [card_compl_add_card]
    simp [GroupPoints, ZMod.card]
  have ge : p ≤ p*p := Nat.le_mul_of_pos_right _ hp.out.pos
  refine ⟨Tᶜ,?_,by omega,?_⟩
  · ext t
    rw [mem_coe, mem_compl]
    constructor
    · intro nt
      by_cases zero : t = 0
      · exact Or.inl zero
      right
      rintro ⟨x,hx,y,hy,rfl⟩
      have ne : x ≠ y := by intro e; exact zero (sub_eq_zero.mpr e)
      exact nt (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩)
    · intro miss ht
      obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp h
      rcases miss with e | e
      · exact ne (sub_eq_zero.mp e)
      · exact e ⟨x,hx,y,hy,rfl⟩
  intro F
  have diag0 : ∑ w ∈ S.diag, F (f w) = 0 := by
    have e : ∑ w ∈ S.diag, F (f w) = ∑ _w ∈ S.diag, F 0 := by
      apply sum_congr rfl
      intro w hw
      exact congrArg F (sub_eq_zero.mpr (mem_diag.mp hw).2)
    rw [e, sum_const, diag_card, size, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have all : (∑ x ∈ S, ∑ y ∈ S, F (x-y)) = ∑ t ∈ T, F t := by
    change (∑ x ∈ S, ∑ y ∈ S, F (f (x,y))) = _
    rw [← sum_product S S (fun w => F (f w)), ← diag_union_offDiag,
      sum_union (disjoint_diag_offDiag S), diag0, zero_add]
    exact (sum_image inj).symm
  rw [all, add_comm, sum_add_sum_compl]
