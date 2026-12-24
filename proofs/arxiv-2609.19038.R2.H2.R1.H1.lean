import OMAReductions.R_arxiv_2609_19038_R2_H2_R1

theorem OMA.solution : OMA.R_arxiv_2609_19038_R2_H2_R1.H1 := by
  intro n k _ hk h
  obtain ⟨N,W,hN,hW⟩ := h
  let f (z : Fin (k+1)) : Fin (2*n+1+1) := ⟨min z.val (2*n+1),by omega⟩
  let V (z : Fin (k+1)) (r : ℕ) : Fin k :=
    if z.val ≤ 2*n+1 then (W (f z) r).castLE hk else ⟨z.val-1,by omega⟩
  refine ⟨N,V,hN,?_⟩
  intro a b i j hmatch hmono
  apply hW (f a) (fun u => f (b u)) i j _ hmono
  intro r hr
  obtain ⟨hj,hne,he⟩ := hmatch r hr
  have hv := congrArg Fin.val he
  have hn : a.val ≠ (b (i r)).val := fun e => hne (Fin.ext e)
  unfold V at hv
  split_ifs at hv with ha hb hb
  · refine ⟨hj,?_,Fin.ext hv⟩
    intro ht
    have hh := congrArg Fin.val ht
    change min a.val (2*n+1) = min (b (i r)).val (2*n+1) at hh
    omega
  · change (W (f a) r).val = (b (i r)).val-1 at hv
    omega
  · change a.val-1 = (W (f (b (i r))) (j r)).val at hv
    omega
  · change a.val-1 = (b (i r)).val-1 at hv
    omega
