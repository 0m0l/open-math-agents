import OMAReductions.R_opg_weak_pentagon_problem_R2

-- Credit: @longvvy

open SimpleGraph

theorem OMA.solution : OMA.R_opg_weak_pentagon_problem_R2.H1 := by
  classical
  intro V _ G _ hreg htri S p q hp hq hpS hqS hnp hcut
  let W : Type := Option {v : V // v ∈ S}
  let J : SimpleGraph W := {
    Adj := fun a b => match a, b with
      | some x, some y => G.Adj x.1 y.1
      | some x, none => ∃ i : Fin 3, x.1 = p i
      | none, some y => ∃ i : Fin 3, y.1 = p i
      | none, none => False
    symm := ⟨by
      rintro (_ | x) (_ | y) h
      · exact h
      · exact h
      · exact h
      · exact G.adj_comm _ _ |>.mp h⟩
    loopless := ⟨by
      rintro (_ | x) h
      · exact h
      · exact G.loopless.irrefl x.1 h⟩
  }
  have hcardW : Fintype.card W < Fintype.card V := by
    have hdisj : Disjoint (Finset.univ.filter (fun v : V => v ∈ S)) (Finset.univ.image q) := by
      rw [Finset.disjoint_left]
      intro v hvS hvq
      rw [Finset.mem_filter] at hvS
      rw [Finset.mem_image] at hvq
      obtain ⟨i, _, rfl⟩ := hvq
      exact hqS i hvS.2
    have hsum : (Finset.univ.filter (fun v : V => v ∈ S)).card + (Finset.univ.image q).card ≤
        Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    have hqcard : (Finset.univ.image q).card = 3 := by
      rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_fin]
    have hScard : Fintype.card {v : V // v ∈ S} = (Finset.univ.filter (fun v : V => v ∈ S)).card :=
      Fintype.card_subtype _
    change Fintype.card (Option {v : V // v ∈ S}) < Fintype.card V
    rw [Fintype.card_option, hScard]
    omega
  have hJreg : J.IsRegularOfDegree 3 := by
    intro w
    cases w with
    | none =>
      rw [← card_neighborFinset_eq_degree]
      have hset : J.neighborFinset none =
          Finset.univ.image (fun i : Fin 3 => some (⟨p i, hpS i⟩ : {v : V // v ∈ S})) := by
        ext u
        simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
        cases u with
        | none => simp [J]
        | some y =>
          constructor
          · rintro ⟨i, hi⟩
            exact ⟨i, congrArg some (Subtype.ext hi.symm)⟩
          · rintro ⟨i, hi⟩
            exact ⟨i, (congrArg Subtype.val (Option.some.inj hi)).symm⟩
      rw [hset, Finset.card_image_of_injective]
      · simp
      · intro i j hij
        exact hp (congrArg Subtype.val (Option.some.inj hij))
    | some x =>
      rw [← card_neighborFinset_eq_degree]
      have hGx : (G.neighborFinset x.1).card = 3 := by
        rw [card_neighborFinset_eq_degree]
        exact hreg x.1
      let inS : Finset V := (G.neighborFinset x.1).filter (fun y => y ∈ S)
      let liftS : Finset W := inS.attach.image (fun y => some ⟨y.1, (Finset.mem_filter.mp y.2).2⟩)
      have hlift_card : liftS.card = inS.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro a b hab
          have h1 : (⟨a.1, (Finset.mem_filter.mp a.2).2⟩ : {v : V // v ∈ S}) =
              ⟨b.1, (Finset.mem_filter.mp b.2).2⟩ := Option.some.inj hab
          exact Subtype.ext (congrArg (fun t : {v : V // v ∈ S} => t.1) h1)
      have hnone_not_mem : (none : W) ∉ liftS := by
        simp [liftS]
      by_cases hxp : ∃ i : Fin 3, x.1 = p i
      · obtain ⟨i, hxi⟩ := hxp
        have hGsplit : G.neighborFinset x.1 = insert (q i) inS := by
          ext y
          simp only [mem_neighborFinset, Finset.mem_insert, inS, Finset.mem_filter]
          constructor
          · intro hadj
            by_cases hy : y ∈ S
            · exact Or.inr ⟨hadj, hy⟩
            · left
              obtain ⟨j, hxj, hyj⟩ := (hcut x.1 x.2 y hy).mp hadj
              have hij : j = i := hp (hxj.symm.trans hxi)
              subst hij
              exact hyj
          · rintro (rfl | ⟨hadj, _⟩)
            · exact (hcut x.1 x.2 (q i) (hqS i)).mpr ⟨i, hxi, rfl⟩
            · exact hadj
        have hqi_not : q i ∉ inS := by
          simp only [inS, Finset.mem_filter, not_and]
          intro _
          exact hqS i
        have hJsplit : J.neighborFinset (some x) = insert none liftS := by
          ext u
          simp only [mem_neighborFinset, Finset.mem_insert, liftS, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, inS, Finset.mem_filter]
          cases u with
          | none =>
            exact ⟨fun _ => Or.inl rfl, fun _ => ⟨i, hxi⟩⟩
          | some y =>
            simp only [J, reduceCtorEq, false_or]
            constructor
            · intro hadj
              exact ⟨y.1, ⟨hadj, y.2⟩, rfl⟩
            · rintro ⟨v, ⟨hadj, _⟩, hv⟩
              have hvy : v = y.1 := congrArg Subtype.val (Option.some.inj hv)
              exact hvy ▸ hadj
        rw [hJsplit, Finset.card_insert_of_notMem hnone_not_mem, hlift_card]
        rw [hGsplit, Finset.card_insert_of_notMem hqi_not] at hGx
        exact hGx
      · have hGin : G.neighborFinset x.1 = inS := by
          ext y
          simp only [inS, Finset.mem_filter, mem_neighborFinset]
          refine ⟨fun hadj => ⟨hadj, ?_⟩, fun h => h.1⟩
          by_contra hy
          obtain ⟨i, hxi, _⟩ := (hcut x.1 x.2 y hy).mp hadj
          exact hxp ⟨i, hxi⟩
        have hJeq : J.neighborFinset (some x) = liftS := by
          ext u
          simp only [mem_neighborFinset, liftS, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists, inS, Finset.mem_filter]
          cases u with
          | none =>
            simp only [J, reduceCtorEq, exists_false, iff_false]
            exact hxp
          | some y =>
            simp only [J]
            constructor
            · intro hadj
              exact ⟨y.1, ⟨hadj, y.2⟩, rfl⟩
            · rintro ⟨v, ⟨hadj, _⟩, hv⟩
              have hvy : v = y.1 := congrArg Subtype.val (Option.some.inj hv)
              exact hvy ▸ hadj
        rw [hJeq, hlift_card, ← hGin]
        exact hGx
  have hJtri : J.CliqueFree 3 := by
    intro t ht
    rw [isNClique_iff] at ht
    obtain ⟨hcl, hcard⟩ := ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have hab' : J.Adj a b := hcl (by simp) (by simp) hab
    have hac' : J.Adj a c := hcl (by simp) (by simp) hac
    have hbc' : J.Adj b c := hcl (by simp) (by simp) hbc
    cases a with
    | none =>
      cases b with
      | none => exact hab rfl
      | some y =>
        cases c with
        | none => exact hac rfl
        | some z =>
          obtain ⟨i, hi⟩ := hab'
          obtain ⟨j, hj⟩ := hac'
          exact hnp i j (hi ▸ hj ▸ hbc')
    | some x =>
      cases b with
      | none =>
        cases c with
        | none => exact hbc rfl
        | some z =>
          obtain ⟨i, hi⟩ := hab'
          obtain ⟨j, hj⟩ := hbc'
          exact hnp i j (hi ▸ hj ▸ hac')
      | some y =>
        cases c with
        | none =>
          obtain ⟨i, hi⟩ := hac'
          obtain ⟨j, hj⟩ := hbc'
          exact hnp i j (hi ▸ hj ▸ hab')
        | some z =>
          have hxy : x.1 ≠ y.1 := fun h => hab (congrArg some (Subtype.ext h))
          have hxz : x.1 ≠ z.1 := fun h => hac (congrArg some (Subtype.ext h))
          have hyz : y.1 ≠ z.1 := fun h => hbc (congrArg some (Subtype.ext h))
          apply htri {x.1, y.1, z.1}
          rw [isNClique_iff]
          refine ⟨?_, ?_⟩
          · intro u hu v hv huv
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact (huv rfl).elim
            · exact hab'
            · exact hac'
            · exact (G.adj_comm _ _).mp hab'
            · exact (huv rfl).elim
            · exact hbc'
            · exact (G.adj_comm _ _).mp hac'
            · exact (G.adj_comm _ _).mp hbc'
            · exact (huv rfl).elim
          · rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
              Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  refine ⟨W, inferInstance, J, inferInstance, hcardW, hJreg, hJtri,
    fun v => if hv : v ∈ S then some ⟨v, hv⟩ else none, none, ?_, ?_⟩
  · intro x hx y hy hadj
    simp only [dif_pos hx, dif_pos hy]
    exact hadj
  · intro i
    simp only [dif_pos (hpS i)]
    exact ⟨i, rfl⟩
