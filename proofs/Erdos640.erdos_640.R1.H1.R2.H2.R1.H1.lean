import OMAReductions.R_Erdos640_erdos_640_R1_H1_R2_H2_R1

open SimpleGraph

private theorem parityColor {W : Type} (F : SimpleGraph W)
    (odd : ∀ {u v : W} (p : F.Walk u v), p.IsPath → F.Adj u v → p.length % 2 = 1) :
    F.Colorable 2 := by
  classical
  have shorten {u v : W} (p : F.Walk u v) :
      ∃ q : F.Walk u v, q.IsPath ∧ q.length % 2 = p.length % 2 := by
    induction p with
    | nil => exact ⟨_, Walk.IsPath.nil, rfl⟩
    | @cons a b c h p ih =>
      obtain ⟨q, hq, e⟩ := ih
      by_cases ha : a ∈ q.support
      · refine ⟨_, hq.dropUntil ha, ?_⟩
        have ho := odd _ (hq.takeUntil ha) h.symm
        have eq := congrArg Walk.length (q.take_spec ha)
        rw [Walk.length_append] at eq
        rw [Walk.length_cons]
        omega
      · refine ⟨q.cons h, (Walk.cons_isPath_iff _ _).mpr ⟨hq, ha⟩, ?_⟩
        simp only [Walk.length_cons]
        omega
  have even {u : W} (p : F.Walk u u) : p.length % 2 = 0 := by
    obtain ⟨q, hq, e⟩ := shorten p
    rw [← e, Walk.isPath_iff_eq_nil.mp hq]
    rfl
  let root (u : W) := (F.connectedComponentMk u).out
  have reach (u : W) : F.Reachable u (root u) :=
    ConnectedComponent.exact (F.connectedComponentMk u).out_eq.symm
  let p (u : W) := (reach u).some
  refine ⟨Coloring.mk (fun u => ⟨(p u).length % 2, by omega⟩) ?_⟩
  intro u v h eq
  have er : root u = root v := congrArg (fun c : F.ConnectedComponent => c.out)
    (ConnectedComponent.sound h.reachable)
  have he := even (((p v).cons h).append ((p u).reverse.copy er rfl))
  simp only [Walk.length_append, Walk.length_copy, Walk.length_reverse, Walk.length_cons] at he
  have ee : (p u).length % 2 = (p v).length % 2 := congrArg Fin.val eq
  omega

theorem OMA.solution : OMA.R_Erdos640_erdos_640_R1_H1_R2_H2_R1.H1 := by
  classical
  intro V inst G spans x
  let N := G.neighborSet x
  let F := G.induce N
  apply parityColor F
  intro u v p hp huv
  let f : F →g G := (Embedding.induce N).toHom
  have hi : Function.Injective f := Subtype.val_injective
  let q := (p.map f).cons (show G.Adj x (f u) from u.property)
  have hq : q.IsPath := by
    apply (Walk.cons_isPath_iff _ _).mpr
    refine ⟨(Walk.isPath_map_iff_of_injective hi).mpr hp, ?_⟩
    rw [Walk.support_map]
    intro hx
    obtain ⟨w, _, hw⟩ := List.mem_map.mp hx
    exact (show G.Adj x (f w) from w.property).ne hw.symm
  obtain ⟨C⟩ := spans _ _ q hq
  let c (a : V) : Fin 3 := if ha : a ∈ q.support then C ⟨a, ha⟩ else 0
  have valid {a b : V} (ha : a ∈ q.support) (hb : b ∈ q.support) (h : G.Adj a b) :
      c a ≠ c b := by
    simp only [c, dif_pos ha, dif_pos hb]
    exact C.valid h
  have mem {a : N} (ha : a ∈ p.support) : f a ∈ q.support := by
    unfold q
    rw [Walk.support_cons, Walk.support_map]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem ha)
  have alt {a b : N} (r : F.Walk a b) (sub : r.support ⊆ p.support) :
      r.length % 2 = 0 ↔ c (f a) = c (f b) := by
    induction r with
    | nil => simp
    | @cons a d b h r ih =>
      have s : r.support ⊆ p.support := fun _ hw => sub (Walk.support_subset_support_cons r h hw)
      have ha := mem (sub (r.cons h).start_mem_support)
      have hd := mem (s r.start_mem_support)
      have hb := mem (s r.end_mem_support)
      have ad := valid ha hd (f.map_adj h)
      have ax := valid q.start_mem_support ha a.property
      have dx := valid q.start_mem_support hd d.property
      have bx := valid q.start_mem_support hb b.property
      have e := ih s
      rw [Walk.length_cons]
      omega
  have ne := valid (mem p.start_mem_support) (mem p.end_mem_support) (f.map_adj huv)
  have h := alt p (by exact fun _ h => h)
  omega
