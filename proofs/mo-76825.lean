import OMAStatements.S_mo_76825
import Mathlib

open SimpleGraph OMA.S_mo_76825

lemma mo76825_core {V : Type} (G : SimpleGraph V) (hG : G.Connected) (uv : V × V)
    (huv : uv.1 ≠ uv.2) : (addShortcut G uv).dist = shortcutDistance G.dist uv := by
  obtain ⟨u, v⟩ := uv
  simp only at huv
  set G' := addShortcut G (u, v) with hG'def
  have hle : G ≤ G' := le_sup_left
  have hadj : G'.Adj u v := by
    rw [hG'def, addShortcut, sup_adj]
    exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
  have hG' : G'.Connected := hG.mono hle
  funext x y
  apply le_antisymm
  · unfold shortcutDistance
    simp only
    refine le_min ?_ (le_min ?_ ?_)
    · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
      calc G'.dist x y ≤ (p.mapLe hle).length := dist_le _
        _ = G.dist x y := by rw [Walk.length_mapLe, hp]
    · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x u
      obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist v y
      calc G'.dist x y ≤ ((p.mapLe hle).append (Walk.cons hadj (q.mapLe hle))).length :=
            dist_le _
        _ = G.dist x u + 1 + G.dist v y := by
            rw [Walk.length_append, Walk.length_cons, Walk.length_mapLe, Walk.length_mapLe, hp, hq]
            ring
    · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x v
      obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist u y
      calc G'.dist x y ≤ ((p.mapLe hle).append (Walk.cons hadj.symm (q.mapLe hle))).length :=
            dist_le _
        _ = G.dist x v + 1 + G.dist u y := by
            rw [Walk.length_append, Walk.length_cons, Walk.length_mapLe, Walk.length_mapLe, hp, hq]
            ring
  · have claim : ∀ (a b : V) (p : G'.Walk a b), shortcutDistance G.dist (u, v) a b ≤ p.length := by
      intro a b p
      induction p with
      | nil =>
        simp [shortcutDistance]
      | @cons a z b h q ih =>
        unfold shortcutDistance at ih ⊢
        simp only at ih ⊢
        rw [Walk.length_cons]
        rw [hG'def, addShortcut, sup_adj] at h
        rcases h with hGa | he
        · have h1 : G.dist a z = 1 := dist_eq_one_iff_adj.mpr hGa
          have t1 := hG.dist_triangle (u := a) (v := z) (w := b)
          have t2 := hG.dist_triangle (u := a) (v := z) (w := u)
          have t3 := hG.dist_triangle (u := a) (v := z) (w := v)
          omega
        · obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ := (edge_adj _ _ _ _).mp he
          · have := dist_self (G := G) (v := a)
            have := dist_self (G := G) (v := z)
            omega
          · have := dist_self (G := G) (v := a)
            have := dist_self (G := G) (v := z)
            omega
    obtain ⟨p, hp⟩ := hG'.exists_walk_length_eq_dist x y
    rw [← hp]
    exact claim x y p

theorem OMA.solution : type_of% @OMA.S_mo_76825.main := by
  intro V G hG L hL
  induction L generalizing G with
  | nil => rfl
  | cons uv rest ih =>
    simp only [List.foldl_cons]
    have huv := hL uv (List.mem_cons_self ..)
    rw [← mo76825_core G hG uv huv]
    exact ih (addShortcut G uv) (hG.mono le_sup_left)
      (fun w hw => hL w (List.mem_cons_of_mem _ hw))
