import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.
open SimpleGraph

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R1.H3 := by
  classical
  rintro V _ G k v u hne hdom ⟨C⟩
  let f : V → ({v}ᶜ : Set V) := fun x =>
    if h : x = v then ⟨u,hne.symm⟩ else ⟨x,h⟩
  refine ⟨Coloring.mk (fun x => C (f x)) ?_⟩
  intro x y h
  apply C.valid
  change G.Adj (f x).val (f y).val
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst x
    subst y
    exact (h.ne rfl).elim
  · subst x
    simp only [f, dif_pos rfl, dif_neg hy]
    exact hdom h
  · subst y
    simp only [f, dif_pos rfl, dif_neg hx]
    exact (show G.Adj u x from hdom h.symm).symm
  · simpa only [f, dif_neg hx, dif_neg hy] using h
