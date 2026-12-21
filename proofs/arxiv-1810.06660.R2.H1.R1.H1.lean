import OMAReductions.R_arxiv_1810_06660_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_1810_06660_R2_H1_R1.H1 := by
  intro n k d G _ hk hreg f S hem
  classical
  let o := f.symm 0
  have hz : f o = 0 := f.apply_symm_apply _
  have hN (v : Fin n) : v ∈ G.neighborFinset o ↔ f v ∈ S := by
    rw [G.mem_neighborFinset,hem,hz,zero_add]
  let e : ↥(G.neighborFinset o) ≃ ↥S :=
    { toFun := fun v => ⟨f v, (hN v).mp v.property⟩
      invFun := fun s => ⟨f.symm s, (hN _).mpr (by simpa using s.property)⟩
      left_inv := fun v => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun s => Subtype.ext (f.apply_symm_apply _) }
  let C := Fintype.equivFinOfCardEq (by
    rw [← Fintype.card_congr e,Fintype.card_coe,G.card_neighborFinset_eq_degree,hreg.degree_eq] : Fintype.card ↥S = k)
  let c (s : Fin d → ZMod 2) : Fin k := if h : s ∈ S then C ⟨s,h⟩ else ⟨0,hk⟩
  apply OMA.R_arxiv_1810_06660_R2.lineGraph_colorable_of_symm_fn G k (fun u v => c (f u + f v))
  · simp [add_comm]
  · intro u v w huv huw hvw hc
    simp only [c, dif_pos ((hem u v).1 huv), dif_pos ((hem u w).1 huw)] at hc
    exact hvw (f.injective (add_left_cancel (congrArg Subtype.val (C.injective hc))))
