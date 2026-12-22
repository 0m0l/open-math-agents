import OMAReductions.R_opg_chords_of_longest_cycles_R4

/- Credit: Astra 6.3 Medium.
As in reduction R4, a chordless cycle has an outside neighbour at
each vertex. If the exterior is connected, join such neighbours of
the endpoints of the closing edge by an exterior path (possibly of
length zero). The resulting detour gives a strictly longer cycle. -/

open SimpleGraph OMA.S_opg_chords_of_longest_cycles OMA.R_opg_chords_of_longest_cycles_R4

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R4.H1 := by
  classical
  intro V _ G k u c longest _ _ connected
  by_contra no
  have hc := longest.1
  have outside (v) (m : v ∈ c.support) : ∃ w, G.Adj v w ∧ w ∉ c.support := by
    by_contra! all
    exact no (hasChord_of_neighbors_mem_support G u c hc v m all (min_degree_three G k v))
  have sub : c.dropLast.support ⊆ c.support := by
    intro v m
    rw [← Walk.support_dropLast_concat hc.not_nil]
    exact List.mem_append_left _ m
  obtain ⟨x,px,hx⟩ := outside c.penultimate (sub c.dropLast.end_mem_support)
  obtain ⟨y,uy,hy⟩ := outside u c.start_mem_support
  let T := {v : V | v ∉ c.support}
  let f : G.induce T →g G := ⟨Subtype.val,fun h => h⟩
  obtain ⟨p,hp⟩ := connected.exists_isPath ⟨x,hx⟩ ⟨y,hy⟩
  let q : G.Walk x y := p.map f
  have hq : q.IsPath := hp.map (show Function.Injective f from Subtype.val_injective)
  have avoid (z) (hz : z ∈ q.support) : z ∉ c.support := by
    change z ∈ (p.map f).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    exact w.property
  let r := c.dropLast.append (Walk.cons px q)
  have path : r.IsPath := by
    rw [Walk.isPath_def]
    simp only [r,Walk.support_append,Walk.support_cons,List.tail_cons,List.nodup_append]
    exact ⟨hc.isPath_dropLast.support_nodup,hq.support_nodup,
      fun _ hz _ hz' eq => avoid _ hz' (eq ▸ sub hz)⟩
  have len : r.length = c.length + q.length := by
    have := hc.three_le_length
    unfold r
    rw [Walk.length_append,Walk.length_dropLast,Walk.length_cons]
    omega
  have cyc : (Walk.cons uy.symm r).IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · simpa using path
    · rw [Walk.length_cons,len]
      have := hc.three_le_length
      omega
  have bad := longest.2 _ _ cyc
  rw [Walk.length_cons,len] at bad
  omega
