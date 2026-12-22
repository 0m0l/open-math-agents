import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H1_R1.H2 := by
  classical
  intro ι α β C P h v hv hfib
  let color : ∀ (i : Fin 4) (t : β), α → Fin 4 := fun i t p =>
    if hp : p ∈ (P i).filter (fun q => h q = t) then
      Fin.castLE (by simpa [Fintype.card_coe] using hfib i t)
        (Fintype.equivFin ((P i).filter (fun q => h q = t)) ⟨p, hp⟩)
    else 0
  let c : ι → (Fin 4 → Fin 4) := fun a i => color i (h (v a i)) (v a i)
  have hcol : ∃ col ∈ (Finset.univ : Finset (Fin 4 → Fin 4)),
      ∀ x ∈ (Finset.univ : Finset (Fin 4 → Fin 4)),
        (C.filter (fun a => c a = x)).card ≤ (C.filter (fun a => c a = col)).card :=
    Finset.exists_max_image Finset.univ (fun col => (C.filter (fun a => c a = col)).card)
      Finset.univ_nonempty
  obtain ⟨col, _, hmax⟩ := hcol
  refine ⟨C.filter (fun a => c a = col), Finset.filter_subset _ _, ?_, ?_⟩
  · have hsum : C.card = ∑ x ∈ (Finset.univ : Finset (Fin 4 → Fin 4)),
        (C.filter (fun a => c a = x)).card :=
      Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_univ (c a))
    have hle : ∑ x ∈ (Finset.univ : Finset (Fin 4 → Fin 4)),
        (C.filter (fun a => c a = x)).card ≤
        ∑ _x ∈ (Finset.univ : Finset (Fin 4 → Fin 4)),
          (C.filter (fun a => c a = col)).card :=
      Finset.sum_le_sum (fun x hx => hmax x hx)
    have hcard : (Finset.univ : Finset (Fin 4 → Fin 4)).card = 256 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      norm_num
    rw [Finset.sum_const, hcard, smul_eq_mul] at hle
    exact hsum.symm ▸ hle
  · intro i a ha b hb heq
    have haC : a ∈ C := (Finset.mem_filter.mp ha).1
    have hbC : b ∈ C := (Finset.mem_filter.mp hb).1
    have hca : c a i = col i := congrFun (Finset.mem_filter.mp ha).2 i
    have hcb : c b i = col i := congrFun (Finset.mem_filter.mp hb).2 i
    have hcab : c a i = c b i := hca.trans hcb.symm
    set t := h (v a i)
    have hmem_a : v a i ∈ (P i).filter (fun q => h q = t) :=
      Finset.mem_filter.mpr ⟨hv a haC i, rfl⟩
    have hmem_b : v b i ∈ (P i).filter (fun q => h q = t) :=
      Finset.mem_filter.mpr ⟨hv b hbC i, heq.symm⟩
    have hcab' : color i t (v a i) = color i t (v b i) := by
      simpa [c, t, heq] using hcab
    simp only [color, hmem_a, hmem_b, ↓reduceDIte] at hcab'
    have h1 := Fin.castLE_injective _ hcab'
    have h2 := (Fintype.equivFin ((P i).filter (fun q => h q = t))).injective h1
    exact congrArg Subtype.val h2
