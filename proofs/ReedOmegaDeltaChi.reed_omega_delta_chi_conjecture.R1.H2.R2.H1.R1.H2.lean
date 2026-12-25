import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.
open SimpleGraph

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R1.H2 := by
  classical
  rintro V _ G k v ht hk ⟨C⟩
  let S := ((G.neighborSet v ∪ {v})ᶜ : Set V)
  let f (x : V) : Fin (k+1) :=
    if h : G.Adj v x then 0
    else if e : x = v then (⟨0,hk⟩ : Fin k).succ
    else (C ⟨x, show x ∈ S from fun h' => h'.elim h e⟩).succ
  have hn (x : V) (h : ¬ G.Adj v x) : f x ≠ 0 := by
    dsimp [f]
    rw [dif_neg h]
    split
    · exact Fin.succ_ne_zero (⟨0,hk⟩ : Fin k)
    · exact Fin.succ_ne_zero _
  refine ⟨Coloring.mk f ?_⟩
  intro x y h
  by_cases hx : G.Adj v x
  · have hy : ¬ G.Adj v y := fun hy =>
      ht {v,x,y} (is3Clique_triple_iff.mpr ⟨hx,hy,h⟩)
    rw [show f x = 0 by simp [f,hx]]
    exact (hn y hy).symm
  by_cases hy : G.Adj v y
  · rw [show f y = 0 by simp [f,hy]]
    exact hn x hx
  have ex : x ≠ v := fun e => hy (e ▸ h)
  have ey : y ≠ v := fun e => hx (e ▸ h.symm)
  simp only [f,dif_neg hx,dif_neg hy,dif_neg ex,dif_neg ey,ne_eq,Fin.succ_inj]
  exact C.valid h
