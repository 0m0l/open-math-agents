import OMAReductions.R_mo_257045_R1

/-!
The uniqueness of the cubic cage of girth five is classical. See
N. Hartsfield and G. Ringel, *Pearls in Graph Theory*, §4.2.
We label a shortest pentagon and the third neighbour of each of its
vertices. Girth forces all ten labels to be distinct and forces the
edges on the five remaining vertices.
-/

namespace PetersenCage

open SimpleGraph OMA.S_mo_257045

private abbrev outer (i : Fin 5) : Fin 10 := ⟨i.val, by omega⟩
private def index (v : Fin 10) : Fin 5 := ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩

private def edge (v w : Fin 10) : Prop :=
  if v.val < 5 then
    if w.val < 5 then (cycleGraph 5).Adj (index v) (index w) else index v = index w
  else if w.val < 5 then index v = index w
    else index v ≠ index w ∧ ¬ (cycleGraph 5).Adj (index v) (index w)

private instance : DecidableRel edge := fun _ _ => by unfold edge; infer_instance

private def model : SimpleGraph (Fin 10) where
  Adj := edge
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel model.Adj := inferInstanceAs (DecidableRel edge)

private theorem model_regular : model.IsRegularOfDegree 3 := by
  change ∀ v, model.degree v = 3
  decide +kernel

private theorem model_girth : model.girth = 5 := by
  have pentagon : cycleGraph 5 ⊑ model := by
    refine ⟨⟨⟨outer, ?_⟩, ?_⟩⟩
    · exact (by decide : ∀ i j : Fin 5, (cycleGraph 5).Adj i j → model.Adj (outer i) (outer j)) _ _
    · exact (by decide : Function.Injective outer)
  obtain ⟨v,p,hp,hp5⟩ := (cycleGraph_isContained_iff (by decide : 2 < 5)).mp pentagon
  have hi := girth_le_length hp
  have hna : ¬ model.IsAcyclic := fun h => h p hp
  have lo := model.three_le_girth hna
  obtain ⟨w,q,hq,hql⟩ := model.exists_girth_eq_length.mpr hna
  by_contra hn
  rcases (by omega : q.length = 3 ∨ q.length = 4) with len | len
  · obtain ⟨c⟩ := (cycleGraph_isContained_iff (by decide : 2 < 3)).mpr ⟨w,q,hq,len⟩
    have no : ∀ a b d : Fin 10, model.Adj a b → model.Adj b d → ¬ model.Adj d a := by
      decide +kernel
    exact no (c 0) (c 1) (c 2) (c.toHom.map_rel' (by decide))
      (c.toHom.map_rel' (by decide)) (c.toHom.map_rel' (by decide))
  · obtain ⟨c⟩ := (cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨w,q,hq,len⟩
    have no : ∀ a b d e : Fin 10, a ≠ d → b ≠ e → model.Adj a b → model.Adj b d →
        model.Adj d e → ¬ model.Adj e a := by decide +kernel
    exact no (c 0) (c 1) (c 2) (c 3) (c.injective.ne (by decide)) (c.injective.ne (by decide))
      (c.toHom.map_rel' (by decide)) (c.toHom.map_rel' (by decide))
      (c.toHom.map_rel' (by decide)) (c.toHom.map_rel' (by decide))

private def pair (v : Fin 10) : Finset (Fin 5) :=
  if v.val < 5 then {index v, index v + 2} else {index v + 3, index v + 4}

private def pairLabel (v : Fin 10) : {s : Finset (Fin 5) // s.card = 2} :=
  ⟨pair v, (by decide : ∀ i : Fin 10, (pair i).card = 2) v⟩

private instance : DecidableRel petersen.Adj := by unfold petersen; infer_instance

private noncomputable def modelIso : model ≃g petersen where
  toEquiv := Equiv.ofBijective pairLabel (by decide)
  map_rel_iff' := by
    exact (by decide : ∀ i j, petersen.Adj (pairLabel i) (pairLabel j) ↔ model.Adj i j) _ _

private theorem noTriangle {V : Type} {G : SimpleGraph V} (hg : G.girth = 5)
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False := by
  let w := Walk.cons ab (.cons bc (.cons ca .nil))
  have cycle : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    simp [w, Walk.isPath_def, ab.ne.symm, bc.ne, ca.ne]
  have h := girth_le_length cycle
  simp [w, hg] at h

private theorem noSquare {V : Type} {G : SimpleGraph V} (hg : G.girth = 5)
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : False := by
  let w := Walk.cons ab (.cons bc (.cons cd (.cons da .nil)))
  have cycle : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    simp [w, Walk.isPath_def, ab.ne.symm, bc.ne, cd.ne, da.ne, ac.symm, bd]
  have h := girth_le_length cycle
  simp [w, hg] at h

private theorem pentagon_common :
    ∀ i j : Fin 5, i ≠ j → ¬ (cycleGraph 5).Adj i j →
      ∃ k, (cycleGraph 5).Adj i k ∧ (cycleGraph 5).Adj k j := by decide

theorem uniqueness (n : ℕ) (G : SimpleGraph (Fin n)) (hcage : IsCage 3 5 n G) :
    Nonempty (G ≃g petersen) := by
  obtain ⟨⟨dG, regular, hg⟩, minimal⟩ := hcage
  let : DecidableRel G.Adj := dG
  have size : n ≤ 10 := by
    by_contra! h
    exact minimal 10 h model ⟨inferInstance, model_regular, model_girth⟩
  have hna : ¬ G.IsAcyclic := fun h => by have := h.girth_eq_zero; omega
  obtain ⟨v,p,hp,hp5⟩ := G.exists_girth_eq_length.mpr hna
  obtain ⟨c⟩ := (cycleGraph_isContained_iff (by decide : 2 < 5)).mpr
    ⟨v,p,hp,by omega⟩
  have induced (i j : Fin 5) : G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j := by
    refine ⟨fun h => ?_, fun h => c.toHom.map_rel' h⟩
    by_contra no
    have ij : i ≠ j := fun e => h.ne (congrArg c e)
    obtain ⟨k, ik, kj⟩ := pentagon_common i j ij no
    exact noTriangle hg (c.toHom.map_rel' ik) (c.toHom.map_rel' kj) h.symm
  have third (i : Fin 5) : ∃ w, G.Adj (c i) w ∧ ∀ j, w ≠ c j := by
    let near := ((cycleGraph 5).neighborFinset i).map ⟨c,c.injective⟩
    have two : near.card = 2 := by
      rw [Finset.card_map]
      exact (by decide : ∀ j : Fin 5, ((cycleGraph 5).neighborFinset j).card = 2) i
    have lt : near.card < (G.neighborFinset (c i)).card := by
      rw [two, card_neighborFinset_eq_degree, regular]
      decide
    obtain ⟨w, hw, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    refine ⟨w, (mem_neighborFinset _ _ _).mp hw, fun j e => hn ?_⟩
    exact Finset.mem_map.mpr ⟨j, (mem_neighborFinset _ _ _).mpr
      ((induced i j).mp (e ▸ (mem_neighborFinset _ _ _).mp hw)), e.symm⟩
  choose b bAdj bOutside using third
  have spoke (i j : Fin 5) (h : G.Adj (c i) (b j)) : i = j := by
    by_contra ij
    by_cases edge₅ : (cycleGraph 5).Adj i j
    · exact noTriangle hg (c.toHom.map_rel' edge₅) (bAdj j) h.symm
    · obtain ⟨k, ik, kj⟩ := pentagon_common i j ij edge₅
      exact noSquare hg (c.toHom.map_rel' ik) (c.toHom.map_rel' kj)
        (bAdj j) h.symm (fun e => ij (c.injective e)) (bOutside j k).symm
  have bInj : Function.Injective b := by
    intro i j h
    apply spoke
    rw [← h]
    exact bAdj i
  let label (v : Fin 10) := if v.val < 5 then c (index v) else b (index v)
  have recover : ∀ u v : Fin 10, (u.val < 5 ↔ v.val < 5) →
      index u = index v → u = v := by decide
  have labelInj : Function.Injective label := by
    intro u v h
    by_cases hu : u.val < 5 <;> by_cases hv : v.val < 5
    · exact recover u v (by simp [hu,hv]) (c.injective (by simpa [label,hu,hv] using h))
    · exact False.elim (bOutside _ _ (by simpa [label,hu,hv] using h.symm))
    · exact False.elim (bOutside _ _ (by simpa [label,hu,hv] using h))
    · exact recover u v (by simp [hu,hv]) (bInj (by simpa [label,hu,hv] using h))
  have lower := Fintype.card_le_of_injective label labelInj
  let e := Equiv.ofBijective label ((Fintype.bijective_iff_injective_and_card label).mpr
    ⟨labelInj, by simp only [Fintype.card_fin] at lower ⊢; omega⟩)
  have back (u v : Fin 10) (h : G.Adj (e u) (e v)) : model.Adj u v := by
    change G.Adj (label u) (label v) at h
    change edge u v
    by_cases hu : u.val < 5 <;> by_cases hv : v.val < 5 <;> simp only [label, edge, hu, hv,
      if_true, if_false] at h ⊢
    · exact (induced _ _).mp h
    · exact spoke _ _ h
    · exact (spoke _ _ h.symm).symm
    · refine ⟨fun eq => h.ne (congrArg b eq), fun adj => ?_⟩
      exact noSquare hg (bAdj _) h (bAdj _).symm (c.toHom.map_rel' adj.symm)
        (bOutside _ _).symm (bOutside _ _)
  have same (u : Fin 10) :
      (G.neighborFinset (e u)).map e.symm.toEmbedding = model.neighborFinset u := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      apply (mem_neighborFinset _ _ _).mpr
      apply back
      simpa using (mem_neighborFinset _ _ _).mp hy
    · simp only [Finset.card_map, card_neighborFinset_eq_degree, model_regular _, regular _,
        le_refl]
  have iso : model ≃g G := {
    toEquiv := e
    map_rel_iff' := by
      intro u v
      refine ⟨back u v, fun h => ?_⟩
      have hv := (mem_neighborFinset _ _ _).mpr h
      rw [← same] at hv
      obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hv
      have ey : y = e v := (Equiv.symm_apply_eq e).mp he
      simpa [← ey] using (mem_neighborFinset _ _ _).mp hy }
  exact ⟨iso.symm.trans modelIso⟩

end PetersenCage

theorem OMA.solution : OMA.R_mo_257045_R1.H1 := by
  intro n G hcage _connected
  exact PetersenCage.uniqueness n G hcage
