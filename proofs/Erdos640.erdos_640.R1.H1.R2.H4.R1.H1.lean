import OMAReductions.R_Erdos640_erdos_640_R1_H1_R2_H4_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos640_erdos_640_R1_H1_R2_H4_R1.H1 := by
  classical
  intro V _ G x m h
  obtain ⟨u, v, p, hp, hm⟩ := h
  let f : G.induce (G.neighborSet x) →g G := ⟨Subtype.val, fun {_ _} e => e⟩
  let q : G.Walk x v.val := .cons u.property (p.map f)
  refine ⟨v.val, q, ?_, ?_⟩
  · apply Walk.IsPath.cons
    · rw [Walk.isPath_def, Walk.support_map, List.nodup_map_iff
        (show Function.Injective f from Subtype.val_injective)]
      rw [Walk.isPath_def] at hp
      exact hp
    · rw [Walk.support_map]
      intro hx
      obtain ⟨y, _, hy⟩ := List.mem_map.mp hx
      exact (show G.Adj x y.val from y.property).ne hy.symm
  let T : Set V := {y | y ∈ q.support}
  let U : Set (G.neighborSet x) := {y | y ∈ p.support}
  let center : T := ⟨x, q.start_mem_support⟩
  let liftV : U → T := fun y => ⟨y.val.val, by
    change y.val.val ∈ q.support
    rw [show q.support = x :: (p.map f).support from rfl, Walk.support_map]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y.val, y.property, rfl⟩)⟩
  by_contra! hlt
  rw [Nat.cast_add, Nat.cast_one, ENat.lt_natCast_add_one_iff] at hlt
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hlt
  let d : ((G.induce (G.neighborSet x)).induce U).Coloring {i : Fin m // i ≠ c center} :=
    Coloring.mk (fun y => ⟨c (liftV y), c.valid
      (show (G.induce T).Adj (liftV y) center from
        (show G.Adj x y.val.val from y.val.property).symm)⟩)
      (fun {a b} hab he => c.valid
        (show (G.induce T).Adj (liftV a) (liftV b) from hab) (congrArg Subtype.val he))
  have hcard := Fintype.card_subtype_lt (p := fun i : Fin m => i ≠ c center)
    (x := c center) (by simp)
  rw [Fintype.card_fin] at hcard
  exact (not_lt_of_ge (hm.trans d.colorable.chromaticNumber_le)) (by exact_mod_cast hcard)
