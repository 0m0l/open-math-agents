import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1_H2_R1

/-! A common-edge vertex cover controls which vertical edges can be kept when gluing two cubes. -/

-- Step Erdos86.erdos_86.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos86.erdos_86.R1.H2.R1.H2.R1
-- Credit: @para1lel

open SimpleGraph
open scoped BigOperators Finset Sym2

private def cubeParity {m : ℕ} (u : Fin m → Bool) : Bool :=
  decide ((∑ i, (u i).toNat) % 2 = 0)

private theorem cubeParity_ne {m : ℕ} {u v : Fin m → Bool}
    (h : (hypercube m).Adj u v) : cubeParity u ≠ cubeParity v := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hypercube_adj.mp h)
  have hne : u i ≠ v i := by
    have hm : i ∈ Finset.univ.filter (fun j => u j ≠ v j) := by rw [hi]; simp
    exact (Finset.mem_filter.mp hm).2
  have heq : ∀ j ∈ Finset.univ.erase i, u j = v j := by
    intro j hj
    by_contra hdiff
    have hm : j ∈ Finset.univ.filter (fun k => u k ≠ v k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdiff⟩
    rw [hi, Finset.mem_singleton] at hm
    exact (Finset.mem_erase.mp hj).1 hm
  have hs : ∑ j ∈ Finset.univ.erase i, (u j).toNat =
      ∑ j ∈ Finset.univ.erase i, (v j).toNat := by
    exact Finset.sum_congr rfl (fun j hj => congrArg Bool.toNat (heq j hj))
  have hu := Finset.sum_erase_add Finset.univ (fun j => (u j).toNat) (Finset.mem_univ i)
  have hv := Finset.sum_erase_add Finset.univ (fun j => (v j).toNat) (Finset.mem_univ i)
  unfold cubeParity
  cases hui : u i <;> cases hvi : v i <;> simp_all [Bool.toNat] <;> omega

-- Hall’s theorem with dummy vertices realizes the maximum deficiency.
private theorem shared_matching_cover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (side : V → Bool)
    (hside : ∀ ⦃u v⦄, G.Adj u v → side u ≠ side v) :
    ∃ M : Finset (V × V), ∃ C : Finset V,
      (∀ e ∈ M, G.Adj e.1 e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
        Disjoint ({e.1,e.2} : Set V) ({f.1,f.2} : Set V)) ∧
      (∀ ⦃u v⦄, G.Adj u v → u ∈ C ∨ v ∈ C) ∧ C.card ≤ M.card := by
  classical
  let L := {x : V // side x = false}
  let left : L ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let neighbors (x : L) : Finset V := Finset.univ.filter (G.Adj x.val)
  let N (s : Finset L) : Finset V := s.biUnion neighbors
  obtain ⟨s, -, hs⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset L))
    (fun s => (s.card : ℤ) - (N s).card) ⟨∅, Finset.mem_univ _⟩
  have hN : (N s).card ≤ s.card := by
    have h := hs ∅ (Finset.mem_univ _)
    simp [N] at h
    omega
  let d := s.card - (N s).card
  have hd (t : Finset L) : t.card - (N t).card ≤ d := by
    have h := hs t (Finset.mem_univ _)
    dsimp [d]
    omega
  let real : V ↪ V ⊕ Fin d := Function.Embedding.inl
  let dummy : Fin d ↪ V ⊕ Fin d := Function.Embedding.inr
  let D := (Finset.univ : Finset (Fin d)).map dummy
  have hD : D.card = d := by simp [D]
  let padded (x : L) := (neighbors x).map real ∪ D
  have hHall (t : Finset L) : t.card ≤ (t.biUnion padded).card := by
    rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have hdisj : Disjoint ((N t).map real) D := by
      rw [Finset.disjoint_left]
      intro z hz hzD
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hzD
      exact Sum.inr_ne_inl hi
    have hsub : (N t).map real ∪ D ⊆ t.biUnion padded := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨y, hy, hv⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_biUnion.mpr
          ⟨y, hy, Finset.mem_union_left _ (Finset.mem_map_of_mem _ hv)⟩
      · exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_union_right _ hz⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hD] at hcard
    have hdef := hd t
    omega
  obtain ⟨f, hf, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' padded).mp hHall
  let good (x : L) : Prop := ∃ v : V, f x = Sum.inl v
  let A := Finset.univ.filter good
  let B := Finset.univ.filter (fun x => ¬good x)
  have hpartition : A.card + B.card = (Finset.univ : Finset L).card :=
    Finset.card_filter_add_card_filter_not good
  have hbad : B.card ≤ d := by
    have hsub : B.image f ⊆ D := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have hx' : ¬good x := (Finset.mem_filter.mp hx).2
      cases hh : f x with
      | inl v => exact False.elim (hx' ⟨v, hh⟩)
      | inr i => exact Finset.mem_map_of_mem dummy (Finset.mem_univ i)
    simpa [Finset.card_image_of_injective B hf, hD] using Finset.card_le_card hsub
  let edge (x : L) : V × V := (x.val, (f x).elim id (fun _ => x.val))
  have hedge_inj : Function.Injective edge := fun _ _ h =>
    Subtype.val_injective (congrArg Prod.fst h)
  let M := A.map ⟨edge, hedge_inj⟩
  have hreal (x : L) (hx : x ∈ A) : f x = Sum.inl (edge x).2 := by
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hx).2
    simp [edge, hv]
  have hadj (x : L) (hx : x ∈ A) : G.Adj x.val (edge x).2 := by
    rcases Finset.mem_union.mp (hfmem x) with h | h
    · obtain ⟨v, hv, hv'⟩ := Finset.mem_map.mp h
      have he : v = (edge x).2 := Sum.inl_injective (hv'.trans (hreal x hx))
      exact he ▸ (Finset.mem_filter.mp hv).2
    · obtain ⟨i, -, hi⟩ := Finset.mem_map.mp h
      exact False.elim (Sum.inr_ne_inl (hi.trans (hreal x hx)))
  have hright (x : L) (hx : x ∈ A) : side (edge x).2 = true := by
    have h := hside (hadj x hx)
    rw [x.property] at h
    cases hsx : side (edge x).2 with
    | false => exact False.elim (h hsx.symm)
    | true => rfl
  let C := ((Finset.univ \ s).map left) ∪ N s
  have hcover (x : L) {v : V} (h : G.Adj x.val v) : x.val ∈ C ∨ v ∈ C := by
    by_cases hsx : x ∈ s
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨x, hsx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩))
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_map_of_mem left
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsx⟩)))
  refine ⟨M, C, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
    exact hadj x hx
  · intro e he g hg heg
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hg
    rw [Set.disjoint_left]
    intro z hz hz'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hz'
    rcases hz with h | h <;> rcases hz' with h' | h'
    · exact heg (congrArg edge (Subtype.val_injective (h.symm.trans h')))
    · exact Bool.false_ne_true (x.property.symm.trans
        ((congrArg side (h.symm.trans h')).trans (hright y hy)))
    · exact Bool.false_ne_true (y.property.symm.trans
        ((congrArg side (h'.symm.trans h)).trans (hright x hx)))
    · exact heg (congrArg edge (hf ((hreal x hx).trans
        ((congrArg Sum.inl (h.symm.trans h')).trans (hreal y hy).symm))))
  · intro u v huv
    cases hu : side u with
    | false => exact hcover ⟨u, hu⟩ huv
    | true =>
      cases hv : side v with
      | false => exact (hcover ⟨v, hv⟩ huv.symm).symm
      | true => exact False.elim (hside huv (hu.trans hv.symm))
  · have hcard := Finset.card_union_le (s := (Finset.univ \ s).map left) (t := N s)
    rw [Finset.card_map] at hcard
    have hscomp := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
    dsimp [d] at hbad
    change C.card ≤ _ at hcard
    rw [show M.card = A.card by exact Finset.card_map _]
    omega

-- Retain vertical edges only at vertices outside the common-edge cover.
private def glued_graph {V : Type*} (L R : SimpleGraph V) (C : Finset V) :
    SimpleGraph (Bool × V) where
  Adj u v := if u.1 = v.1 then (if u.1 then R else L).Adj u.2 v.2
    else u.2 = v.2 ∧ u.2 ∉ C
  symm.symm u v := by
    by_cases h : u.1 = v.1
    · simp only [h, ↓reduceIte]
      exact fun ha => ha.symm
    · simp only [h, Ne.symm h, ↓reduceIte]
      rintro ⟨he, hn⟩
      exact ⟨he.symm, he ▸ hn⟩
  loopless.irrefl u := by simp

private theorem glued_cycle_of_four {V : Type*} (G : SimpleGraph V)
    (f : Fin 4 → V) (hf : Function.Injective f)
    (h01 : G.Adj (f 0) (f 1)) (h12 : G.Adj (f 1) (f 2))
    (h23 : G.Adj (f 2) (f 3)) (h30 : G.Adj (f 3) (f 0)) : cycleGraph 4 ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | assumption | exact h01.symm | exact h12.symm | exact h23.symm |
      exact h30.symm | (exfalso; revert hij; decide)

private theorem glued_cycle_single_layer {V : Type*} (L R : SimpleGraph V) (C : Finset V)
    (hcover : ∀ ⦃u v⦄, L.Adj u v → R.Adj u v → u ∈ C ∨ v ∈ C)
    {a b c d : Bool × V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : (glued_graph L R C).Adj a b) (hbc : (glued_graph L R C).Adj b c)
    (hcd : (glued_graph L R C).Adj c d) (hda : (glued_graph L R C).Adj d a) :
    a.1 = b.1 ∧ b.1 = c.1 ∧ c.1 = d.1 := by
  obtain ⟨p, a⟩ := a
  obtain ⟨q, b⟩ := b
  obtain ⟨r, c⟩ := c
  obtain ⟨s, d⟩ := d
  -- Consecutive vertical edges repeat a vertex. Opposite vertical edges expose a common edge.
  cases p <;> cases q <;> cases r <;> cases s <;> simp [glued_graph] at *
  all_goals grind only [Adj.symm]

private theorem glued_graph_free {V : Type*} (L R : SimpleGraph V) (C : Finset V)
    (hLf : ¬ cycleGraph 4 ⊑ L) (hRf : ¬ cycleGraph 4 ⊑ R)
    (hcover : ∀ ⦃u v⦄, L.Adj u v → R.Adj u v → u ∈ C ∨ v ∈ C) :
    ¬ cycleGraph 4 ⊑ glued_graph L R C := by
  rintro ⟨f⟩
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have h23 : (cycleGraph 4).Adj 2 3 := by decide
  have h30 : (cycleGraph 4).Adj 3 0 := by decide
  have hbits := glued_cycle_single_layer L R C hcover
    (f.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (f.injective.ne (by decide : (1 : Fin 4) ≠ 3))
    (f.toHom.map_adj h01) (f.toHom.map_adj h12) (f.toHom.map_adj h23) (f.toHom.map_adj h30)
  have same (i : Fin 4) : (f i).1 = (f 0).1 := by
    fin_cases i
    · rfl
    · exact hbits.1.symm
    · exact (hbits.1.trans hbits.2.1).symm
    · exact (hbits.1.trans (hbits.2.1.trans hbits.2.2)).symm
  have hinj : Function.Injective (fun i => (f i).2) := fun i j he =>
    f.injective (Prod.ext ((same i).trans (same j).symm) he)
  have hadj {i j : Fin 4} (hij : (cycleGraph 4).Adj i j) :
      (if (f 0).1 then R else L).Adj (f i).2 (f j).2 := by
    have h := f.toHom.map_adj hij
    change (if (f i).1 = (f j).1 then (if (f i).1 then R else L).Adj (f i).2 (f j).2
      else (f i).2 = (f j).2 ∧ (f i).2 ∉ C) at h
    rwa [if_pos ((same i).trans (same j).symm), same i] at h
  have hc := glued_cycle_of_four _ (fun i => (f i).2) hinj
    (hadj h01) (hadj h12) (hadj h23) (hadj h30)
  cases hb : (f 0).1
  · exact hLf (by simpa [hb] using hc)
  · exact hRf (by simpa [hb] using hc)

private theorem glued_cube_horizontal {m : ℕ} (b : Bool) {u v : Fin m → Bool}
    (h : (hypercube m).Adj u v) : (hypercube (m + 1)).Adj (Fin.cons b u) (Fin.cons b v) := by
  rw [hypercube_adj] at h ⊢
  let e : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
  have hfilter : (Finset.univ.filter fun i : Fin (m + 1) =>
      Fin.cons (α := fun _ => Bool) b u i ≠ Fin.cons (α := fun _ => Bool) b v i) =
      (Finset.univ.filter fun i => u i ≠ v i).map e := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [e, Finset.mem_map, Fin.succ_ne_zero]
    · simp [e]
  rw [hfilter, Finset.card_map, h]

private theorem glued_cube_vertical {m : ℕ} {b d : Bool} (hb : b ≠ d) (u : Fin m → Bool) :
    (hypercube (m + 1)).Adj (Fin.cons b u) (Fin.cons d u) := by
  rw [hypercube_adj]
  have hfilter : (Finset.univ.filter fun i : Fin (m + 1) =>
      Fin.cons (α := fun _ => Bool) b u i ≠ Fin.cons (α := fun _ => Bool) d u i) =
      ({0} : Finset (Fin (m + 1))) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hb]
    · simp [Fin.succ_ne_zero]
  rw [hfilter, Finset.card_singleton]

private theorem glued_graph_count {V : Type*} [Finite V] (L R : SimpleGraph V) (C : Finset V) :
    L.edgeSet.ncard + R.edgeSet.ncard + ((C : Set V)ᶜ).ncard ≤ (glued_graph L R C).edgeSet.ncard := by
  let horizontal (b : Bool) := Sym2.map (fun u : V => (b, u))
  let vertical (u : V) : Sym2 (Bool × V) := s((false, u), (true, u))
  let left := horizontal false '' L.edgeSet
  let right := horizontal true '' R.edgeSet
  let retained := vertical '' (C : Set V)ᶜ
  have hhorizontal (b : Bool) : Function.Injective (horizontal b) :=
    Sym2.map.injective (fun _ _ h => congrArg Prod.snd h)
  have hvertical : Function.Injective vertical := by
    intro u v h
    simpa [vertical, Sym2.eq_iff] using h
  have hproject (b : Bool) (e : Sym2 V) :
      Sym2.map Prod.fst (horizontal b e) = s(b, b) := by
    induction e
    rfl
  have hleft {e} (he : e ∈ left) : Sym2.map Prod.fst e = s(false, false) := by
    obtain ⟨x, _, rfl⟩ := he
    exact hproject false x
  have hright {e} (he : e ∈ right) : Sym2.map Prod.fst e = s(true, true) := by
    obtain ⟨x, _, rfl⟩ := he
    exact hproject true x
  have hretained {e} (he : e ∈ retained) : Sym2.map Prod.fst e = s(false, true) := by
    obtain ⟨_, _, rfl⟩ := he
    rfl
  have hlr : Disjoint left right := by
    refine Set.disjoint_left.mpr fun e hl hr => ?_
    exact (by decide : s(false, false) ≠ s(true, true)) ((hleft hl).symm.trans (hright hr))
  have hlrv : Disjoint (left ∪ right) retained := by
    refine Set.disjoint_left.mpr fun e hh hv => ?_
    rcases hh with hl | hr
    · exact (by decide : s(false, false) ≠ s(false, true)) ((hleft hl).symm.trans (hretained hv))
    · exact (by decide : s(true, true) ≠ s(false, true)) ((hright hr).symm.trans (hretained hv))
  have hsubset : (left ∪ right) ∪ retained ⊆ (glued_graph L R C).edgeSet := by
    rintro _ ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨u, hu, rfl⟩)
    · induction e
      simpa [horizontal, glued_graph] using he
    · induction e
      simpa [horizontal, glued_graph] using he
    · simpa [vertical, glued_graph] using hu
  calc
    _ = left.ncard + right.ncard + retained.ncard := by
      rw [Set.ncard_image_of_injective _ (hhorizontal false),
        Set.ncard_image_of_injective _ (hhorizontal true),
        Set.ncard_image_of_injective _ hvertical]
    _ = ((left ∪ right) ∪ retained).ncard := by
      rw [Set.ncard_union_eq hlrv, Set.ncard_union_eq hlr]
    _ ≤ _ := Set.ncard_le_ncard hsubset

private theorem glued_bound (m B : ℕ) (L R : SimpleGraph (Fin m → Bool))
    (hL : L ≤ hypercube m) (hR : R ≤ hypercube m)
    (hLf : ¬ cycleGraph 4 ⊑ L) (hRf : ¬ cycleGraph 4 ⊑ R)
    (cap : ∀ G : SimpleGraph (Fin (m + 1) → Bool), G ≤ hypercube (m + 1) →
      ¬ cycleGraph 4 ⊑ G → G.edgeSet.ncard ≤ B)
    (C : Finset (Fin m → Bool))
    (hcover : ∀ ⦃u v⦄, L.Adj u v → R.Adj u v → u ∈ C ∨ v ∈ C) :
    L.edgeSet.ncard + R.edgeSet.ncard + 2 ^ m ≤ B + C.card := by
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
  let H := glued_graph L R C
  let G := H.map e
  have hG : G ≤ hypercube (m + 1) := by
    intro x y hxy
    obtain ⟨u, v, huv, rfl, rfl⟩ := (map_adj e.toEmbedding H x y).mp hxy
    change (hypercube (m + 1)).Adj (Fin.cons u.1 u.2) (Fin.cons v.1 v.2)
    change (if u.1 = v.1 then (if u.1 then R else L).Adj u.2 v.2
      else u.2 = v.2 ∧ u.2 ∉ C) at huv
    by_cases hb : u.1 = v.1
    · rw [if_pos hb, hb] at huv
      rw [hb]
      cases h : v.1
      · exact glued_cube_horizontal false (hL (by simpa [h] using huv))
      · exact glued_cube_horizontal true (hR (by simpa [h] using huv))
    · rw [if_neg hb] at huv
      rw [huv.1]
      exact glued_cube_vertical hb v.2
  let iso : H ≃g G := Iso.map e H
  have hf : ¬ cycleGraph 4 ⊑ G := fun hg =>
    glued_graph_free L R C hLf hRf hcover (hg.trans ⟨iso.symm.toCopy⟩)
  have hcap : H.edgeSet.ncard ≤ B := by
    rw [show H.edgeSet.ncard = G.edgeSet.ncard from Nat.card_congr iso.mapEdgeSet]
    exact cap G hG hf
  have hcount := (glued_graph_count L R C).trans hcap
  have hcompl : ((C : Set (Fin m → Bool))ᶜ).ncard + C.card = 2 ^ m := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using
      Set.ncard_compl_add_ncard (C : Set (Fin m → Bool))
  omega

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1.H2 := by
  classical
  intro m B L R hL hR hLf hRf cap
  obtain ⟨M, C, hM, hdisj, hcover, hcard⟩ :=
    shared_matching_cover (L ⊓ R) cubeParity (fun u v h =>
      cubeParity_ne (hL ((inf_adj L R u v).mp h).1))
  refine ⟨M, hM, hdisj, ?_⟩
  have hbound := glued_bound m B L R hL hR hLf hRf cap C (fun u v h₁ h₂ =>
    hcover ((inf_adj L R u v).mpr ⟨h₁, h₂⟩))
  exact_mod_cast hbound.trans (Nat.add_le_add_left hcard B)

