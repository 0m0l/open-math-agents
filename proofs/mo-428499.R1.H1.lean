import OMAReductions.R_mo_428499_R1

/-!
Proof of `mo-428499.R1.H1`:
1. Every realizable planar mesh comes from an `allowed` spanning tree of 4-cube faces
   (at most 3 faces share any 4-cube edge, and at most 2 unit squares in `ℤ²` share a unit segment).
2. Two planar developments of relabel-equivalent trees are congruent via a unique grid isometry
   determined at a root face and propagated along tree walks.
-/

open OMA.S_mo_428499

private lemma neighbors_iff (p q : Point) :
    neighbors p q ↔
      (p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) ∨
      (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1)) := by
  unfold neighbors
  rcases le_or_gt (p.1 - q.1) 0 with h1 | h1 <;> rcases le_or_gt (p.2 - q.2) 0 with h2 | h2
  · rw [abs_of_nonpos h1, abs_of_nonpos h2]; omega
  · rw [abs_of_nonpos h1, abs_of_pos h2]; omega
  · rw [abs_of_pos h1, abs_of_nonpos h2]; omega
  · rw [abs_of_pos h1, abs_of_pos h2]; omega

private lemma two_squares_on_segment {p q a b c : Point} (hnb : neighbors p q)
    (ha : p ∈ square a ∧ q ∈ square a)
    (hb : p ∈ square b ∧ q ∈ square b)
    (hc : p ∈ square c ∧ q ∈ square c) :
    a = b ∨ a = c ∨ b = c := by
  rw [neighbors_iff] at hnb
  simp only [square, Set.mem_ofPred_eq] at ha hb hc
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩; rcases c with ⟨cx, cy⟩
  rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
  dsimp only at hnb ha hb hc
  by_cases h1 : ax = bx ∧ ay = by'
  · left; exact Prod.ext h1.1 h1.2
  · by_cases h2 : ax = cx ∧ ay = cy
    · right; left; exact Prod.ext h2.1 h2.2
    · right; right
      have h3 : bx = cx ∧ by' = cy := by omega
      exact Prod.ext h3.1 h3.2

private lemma cubeAdjacent_symm {v w : Vertex} (h : cubeAdjacent v w) : cubeAdjacent w v := by
  unfold cubeAdjacent at h ⊢
  have heq : (Finset.univ.filter fun i : Fin 4 => w i ≠ v i) =
      (Finset.univ.filter fun i : Fin 4 => v i ≠ w i) := by
    ext i; simp [ne_comm]
  rw [heq]; exact h

private lemma cubeAdjacent_ne {v w : Vertex} (h : cubeAdjacent v w) : v ≠ w := by
  intro heq; subst heq; simp [cubeAdjacent] at h

private lemma face_eq_of_shared_four {f h a b : Face} {v w : Vertex}
    (hf : onFace v f ∧ onFace w f) (hh : onFace v h ∧ onFace w h)
    (ha : onFace v a ∧ onFace w a) (hb : onFace v b ∧ onFace w b)
    (hvw : cubeAdjacent v w) :
    f = h ∨ f = a ∨ f = b ∨ h = a ∨ h = b ∨ a = b := by
  have h1 : (Finset.univ.filter fun i : Fin 4 => v i ≠ w i).card = 1 := hvw
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp h1
  have hvw_ne : ∀ i : Fin 4, v i ≠ w i ↔ i = i₀ := by
    intro i
    have hmem : i ∈ Finset.univ.filter (fun j : Fin 4 => v j ≠ w j) ↔ i ∈ ({i₀} : Finset (Fin 4)) := by
      rw [hi₀_eq]
    simpa using hmem
  have hnone_i0 : ∀ x : Face, onFace v x → onFace w x → x.val i₀ = none := by
    intro x hxv hxw
    cases hxi : x.val i₀ with
    | none => rfl
    | some bit =>
      have hv := hxv i₀ bit hxi
      have hw := hxw i₀ bit hxi
      exact ((hvw_ne i₀).mpr rfl (hv.trans hw.symm)).elim
  have hunique_other : ∀ x : Face, onFace v x → onFace w x →
      ∃ j : Fin 4, j ≠ i₀ ∧
        (∀ i : Fin 4, x.val i = if i = i₀ ∨ i = j then none else some (v i)) := by
    intro x hxv hxw
    have hi0x : x.val i₀ = none := hnone_i0 x hxv hxw
    let S := Finset.univ.filter (fun i : Fin 4 => x.val i = none)
    have hScard : S.card = 2 := x.property
    have hi0S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0x⟩
    have her_card : (S.erase i₀).card = 1 := by
      rw [Finset.card_erase_of_mem hi0S, hScard]
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp her_card
    have hj_mem : j ∈ S.erase i₀ := by rw [hj_eq]; exact Finset.mem_singleton_self j
    obtain ⟨hji0, hjS⟩ := Finset.mem_erase.mp hj_mem
    refine ⟨j, hji0, fun i => ?_⟩
    by_cases hi : i = i₀ ∨ i = j
    · simp only [hi, ↓reduceIte]
      rcases hi with rfl | rfl
      · exact hi0x
      · exact (Finset.mem_filter.mp hjS).2
    · simp only [hi, ↓reduceIte]
      have hnotS : i ∉ S := by
        intro hiS
        have hi_er : i ∈ S.erase i₀ := Finset.mem_erase.mpr ⟨fun h => hi (Or.inl h), hiS⟩
        rw [hj_eq, Finset.mem_singleton] at hi_er
        exact hi (Or.inr hi_er)
      cases hxi : x.val i with
      | none => exact (hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩)).elim
      | some bit => exact congrArg some (hxv i bit hxi).symm
  obtain ⟨jf, hjf, hff⟩ := hunique_other f hf.1 hf.2
  obtain ⟨jh, hjh, hhh⟩ := hunique_other h hh.1 hh.2
  obtain ⟨ja, hja, haa⟩ := hunique_other a ha.1 ha.2
  obtain ⟨jb, hjb, hbb⟩ := hunique_other b hb.1 hb.2
  have heq_of_j : ∀ (x y : Face) (jx jy : Fin 4),
      (∀ i, x.val i = if i = i₀ ∨ i = jx then none else some (v i)) →
      (∀ i, y.val i = if i = i₀ ∨ i = jy then none else some (v i)) →
      jx = jy → x = y := by
    intro x y jx jy hx hy hjeq
    apply Subtype.ext
    funext i
    rw [hx i, hy i, hjeq]
  have hpig : jf = jh ∨ jf = ja ∨ jf = jb ∨ jh = ja ∨ jh = jb ∨ ja = jb := by
    have hfi : jf.val ≠ i₀.val := fun h => hjf (Fin.ext h)
    have hhi : jh.val ≠ i₀.val := fun h => hjh (Fin.ext h)
    have hai : ja.val ≠ i₀.val := fun h => hja (Fin.ext h)
    have hbi : jb.val ≠ i₀.val := fun h => hjb (Fin.ext h)
    have hval : jf.val = jh.val ∨ jf.val = ja.val ∨ jf.val = jb.val ∨
        jh.val = ja.val ∨ jh.val = jb.val ∨ ja.val = jb.val := by omega
    rcases hval with e | e | e | e | e | e
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Or.inl (Fin.ext e))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext e)))))
  rcases hpig with e | e | e | e | e | e
  · exact Or.inl (heq_of_j f h jf jh hff hhh e)
  · exact Or.inr (Or.inl (heq_of_j f a jf ja hff haa e))
  · exact Or.inr (Or.inr (Or.inl (heq_of_j f b jf jb hff hbb e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (heq_of_j h a jh ja hhh haa e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq_of_j h b jh jb hhh hbb e)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (heq_of_j a b ja jb haa hbb e)))))

private lemma shared_unique_edge {f h : Face} {v w v' w' : Vertex} (hfh : f ≠ h)
    (h1 : shared f h v w) (h2 : shared f h v' w') :
    (v = v' ∧ w = w') ∨ (v = w' ∧ w = v') := by
  have hex_diff : ∃ i : Fin 4, f.val i ≠ h.val i := by
    by_contra hall
    push Not at hall
    exact hfh (Subtype.ext (funext hall))
  have hcommon : ∀ z : Vertex, onFace z f → onFace z h → z = v ∨ z = w := by
    intro z hzf hzh
    have h1card : (Finset.univ.filter fun i : Fin 4 => v i ≠ w i).card = 1 := h1.1
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp h1card
    have hvw_ne : ∀ i : Fin 4, v i ≠ w i ↔ i = i₀ := by
      intro i
      have hmem : i ∈ Finset.univ.filter (fun j : Fin 4 => v j ≠ w j) ↔ i ∈ ({i₀} : Finset (Fin 4)) := by
        rw [hi₀_eq]
      simpa using hmem
    have hnone_i0 : f.val i₀ = none ∧ h.val i₀ = none := by
      constructor
      · cases hfi : f.val i₀ with
        | none => rfl
        | some b => exact ((hvw_ne i₀).mpr rfl ((h1.2.1 i₀ b hfi).trans (h1.2.2.1 i₀ b hfi).symm)).elim
      · cases hhi : h.val i₀ with
        | none => rfl
        | some b => exact ((hvw_ne i₀).mpr rfl ((h1.2.2.2.1 i₀ b hhi).trans (h1.2.2.2.2 i₀ b hhi).symm)).elim
    have hagree : ∀ i : Fin 4, i ≠ i₀ → z i = v i := by
      intro i hii0
      cases hfi : f.val i with
      | some b => exact (hzf i b hfi).trans (h1.2.1 i b hfi).symm
      | none =>
        cases hhi : h.val i with
        | some b => exact (hzh i b hhi).trans (h1.2.2.2.1 i b hhi).symm
        | none =>
          exfalso
          have hSf : (Finset.univ.filter fun k : Fin 4 => f.val k = none) = {i₀, i} := by
            apply Finset.eq_of_subset_of_card_le
            · intro k hk
              have hle : ({i₀, i} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun k => f.val k = none) := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone_i0.1⟩
                · rw [Finset.mem_singleton.mp hx']
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩
              have heq := Finset.eq_of_subset_of_card_le hle (by rw [f.property, Finset.card_pair hii0.symm])
              exact heq ▸ hk
            · rw [f.property, Finset.card_pair hii0.symm]
          have hSh : (Finset.univ.filter fun k : Fin 4 => h.val k = none) = {i₀, i} := by
            apply Finset.eq_of_subset_of_card_le
            · intro k hk
              have hle : ({i₀, i} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun k => h.val k = none) := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone_i0.2⟩
                · rw [Finset.mem_singleton.mp hx']
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi⟩
              have heq := Finset.eq_of_subset_of_card_le hle (by rw [h.property, Finset.card_pair hii0.symm])
              exact heq ▸ hk
            · rw [h.property, Finset.card_pair hii0.symm]
          apply hfh
          apply Subtype.ext
          funext k
          by_cases hk : k = i₀ ∨ k = i
          · rcases hk with rfl | rfl
            · rw [hnone_i0.1, hnone_i0.2]
            · rw [hfi, hhi]
          · have hkf : f.val k ≠ none := by
              intro hkn
              have hmem : k ∈ ({i₀, i} : Finset (Fin 4)) := by
                rw [← hSf]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkn⟩
              simp [hk] at hmem
            have hkh : h.val k ≠ none := by
              intro hkn
              have hmem : k ∈ ({i₀, i} : Finset (Fin 4)) := by
                rw [← hSh]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkn⟩
              simp [hk] at hmem
            cases hfk : f.val k with
            | none => exact (hkf hfk).elim
            | some bf =>
              cases hhk : h.val k with
              | none => exact (hkh hhk).elim
              | some bh =>
                have e1 := h1.2.1 k bf hfk
                have e2 := h1.2.2.2.1 k bh hhk
                rw [← e1, e2]
    by_cases hzi : z i₀ = v i₀
    · left
      funext i
      by_cases hi : i = i₀
      · subst hi; exact hzi
      · exact hagree i hi
    · right
      have hvw0 : v i₀ ≠ w i₀ := (hvw_ne i₀).mpr rfl
      have hzw0 : z i₀ = w i₀ := by cases hz0 : z i₀ <;> cases hv0 : v i₀ <;> cases hw0 : w i₀ <;> simp_all
      funext i
      by_cases hi : i = i₀
      · subst hi; exact hzw0
      · have hvw_eq : v i = w i := by
          by_contra hne
          exact hi ((hvw_ne i).mp hne)
        exact (hagree i hi).trans hvw_eq
  have hv' := hcommon v' h2.2.1 h2.2.2.2.1
  have hw' := hcommon w' h2.2.2.1 h2.2.2.2.2
  have hne' : v' ≠ w' := cubeAdjacent_ne h2.1
  rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
  · exact (hne' rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hne' rfl).elim

private lemma allowed_of_realizesWith {g : SimpleGraph Face} {b : Bonds}
    (h : realizesWith g b) : allowed g := by
  obtain ⟨pos, corner, htree, hpos_inj, hbij, hadj_nb, hedge, _⟩ := h
  refine ⟨htree, ?_, ?_⟩
  · intro f h hfh
    obtain ⟨_, v, w, hvw, hvf, hvh, hwf, hwh, _, _⟩ := hedge f h hfh
    exact ⟨v, w, hvw, hvf, hwf, hvh, hwh⟩
  · intro f h a b v w hfh hab hsfh hsab
    have hfh_ne : f ≠ h := hfh.ne
    have hab_ne : a ≠ b := hab.ne
    have hfour := face_eq_of_shared_four ⟨hsfh.2.1, hsfh.2.2.1⟩ ⟨hsfh.2.2.2.1, hsfh.2.2.2.2⟩
      ⟨hsab.2.1, hsab.2.2.1⟩ ⟨hsab.2.2.2.1, hsab.2.2.2.2⟩ hsfh.1
    have hno_three : ∀ x y z : Face, g.Adj x y → g.Adj x z →
        shared x y v w → shared x z v w → y = z := by
      intro x y z hxy hxz hsxy hsxz
      obtain ⟨_, v1, w1, h1vw, h1vx, h1vy, h1wx, h1wy, hc1v, hc1w⟩ := hedge x y hxy
      obtain ⟨_, v2, w2, h2vw, h2vx, h2vz, h2wx, h2wz, hc2v, hc2w⟩ := hedge x z hxz
      have hs1 := shared_unique_edge hxy.ne hsxy ⟨h1vw, h1vx, h1wx, h1vy, h1wy⟩
      have hs2 := shared_unique_edge hxz.ne hsxz ⟨h2vw, h2vx, h2wx, h2vz, h2wz⟩
      have hcy : corner x v = corner y v ∧ corner x w = corner y w := by
        rcases hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hc1v, hc1w⟩
        · exact ⟨hc1w, hc1v⟩
      have hcz : corner x v = corner z v ∧ corner x w = corner z w := by
        rcases hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hc2v, hc2w⟩
        · exact ⟨hc2w, hc2v⟩
      have hnb : neighbors (corner x v) (corner x w) :=
        (hadj_nb x v w hsxy.2.1 hsxy.2.2.1).mp hsxy.1
      have hxsq : corner x v ∈ square (pos x) ∧ corner x w ∈ square (pos x) :=
        ⟨(hbij x).mapsTo hsxy.2.1, (hbij x).mapsTo hsxy.2.2.1⟩
      have hysq : corner x v ∈ square (pos y) ∧ corner x w ∈ square (pos y) :=
        ⟨hcy.1 ▸ (hbij y).mapsTo hsxy.2.2.2.1, hcy.2 ▸ (hbij y).mapsTo hsxy.2.2.2.2⟩
      have hzsq : corner x v ∈ square (pos z) ∧ corner x w ∈ square (pos z) :=
        ⟨hcz.1 ▸ (hbij z).mapsTo hsxz.2.2.2.1, hcz.2 ▸ (hbij z).mapsTo hsxz.2.2.2.2⟩
      rcases two_squares_on_segment hnb hxsq hysq hzsq with e | e | e
      · exact (hxy.ne (hpos_inj e)).elim
      · exact (hxz.ne (hpos_inj e)).elim
      · exact hpos_inj e
    have shared_symm : ∀ x y, shared x y v w → shared y x v w :=
      fun _ _ hs => ⟨hs.1, hs.2.2.2.1, hs.2.2.2.2, hs.2.1, hs.2.2.1⟩
    rcases hfour with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hfh_ne rfl).elim
    · exact Or.inl ⟨rfl, hno_three f h b hfh hab hsfh hsab⟩
    · exact Or.inr ⟨rfl, hno_three f h a hfh hab.symm hsfh (shared_symm a f hsab)⟩
    · exact Or.inr ⟨hno_three h f b hfh.symm hab (shared_symm f h hsfh) hsab, rfl⟩
    · exact Or.inl ⟨hno_three h f a hfh.symm hab.symm (shared_symm f h hsfh) (shared_symm a h hsab), rfl⟩
    · exact (hab_ne rfl).elim

private lemma relabel_equiv : Equivalence relabel := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact ⟨Equiv.refl _, Equiv.refl _, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  · rintro a b ⟨vf, ff, hv, hf, ha⟩
    refine ⟨vf.symm, ff.symm, fun v w => ?_, fun v f => ?_, fun f h => ?_⟩
    · simpa using (hv (vf.symm v) (vf.symm w)).symm
    · simpa using (hf (vf.symm v) (ff.symm f)).symm
    · simpa using (ha (ff.symm f) (ff.symm h)).symm
  · rintro a b c ⟨vf1, ff1, hv1, hf1, ha1⟩ ⟨vf2, ff2, hv2, hf2, ha2⟩
    exact ⟨vf1.trans vf2, ff1.trans ff2,
      fun v w => (hv1 v w).trans (hv2 _ _),
      fun v f => (hf1 v f).trans (hf2 _ _),
      fun f h => (ha1 f h).trans (ha2 _ _)⟩

private lemma relabel_of_quot_eq {a b : TreeCode} (h : Quot.mk relabel a = Quot.mk relabel b) :
    relabel a b := by
  let s : Setoid TreeCode := ⟨relabel, relabel_equiv⟩
  exact Quotient.exact (s := s) h

private lemma realizesWith_of_relabel {a b : TreeCode} {bonds : Bonds}
    (hr : relabel a b) (h : realizesWith a.val bonds) : realizesWith b.val bonds := by
  obtain ⟨vf, ff, hv, hf, ha⟩ := hr
  obtain ⟨pos, corner, htree, hpos_inj, hbij, hadj_nb, hedge, hbonds⟩ := h
  refine ⟨fun f => pos (ff.symm f), fun f v => corner (ff.symm f) (vf.symm v),
    b.property.1, hpos_inj.comp ff.symm.injective, ?_, ?_, ?_, ?_⟩
  · intro f
    have hbf := hbij (ff.symm f)
    refine ⟨?_, ?_, ?_⟩
    · intro v hv'
      exact hbf.mapsTo ((hf (vf.symm v) (ff.symm f)).mpr (by simpa using hv'))
    · intro v₁ hv₁ v₂ hv₂ heq
      have hv₁' : onFace (vf.symm v₁) (ff.symm f) := (hf _ _).mpr (by simpa using hv₁)
      have hv₂' : onFace (vf.symm v₂) (ff.symm f) := (hf _ _).mpr (by simpa using hv₂)
      exact vf.symm.injective (hbf.injOn hv₁' hv₂' heq)
    · intro q hq
      obtain ⟨v, hv', hqv⟩ := hbf.surjOn hq
      refine ⟨vf v, (hf v (ff.symm f)).mp hv' |> fun h => by simpa using h, ?_⟩
      simpa using hqv
  · intro f v w hvf hwf
    have hv' : onFace (vf.symm v) (ff.symm f) := (hf _ _).mpr (by simpa using hvf)
    have hw' : onFace (vf.symm w) (ff.symm f) := (hf _ _).mpr (by simpa using hwf)
    have hcadj : cubeAdjacent v w ↔ cubeAdjacent (vf.symm v) (vf.symm w) := by
      simpa using (hv (vf.symm v) (vf.symm w)).symm
    exact hcadj.trans (hadj_nb (ff.symm f) (vf.symm v) (vf.symm w) hv' hw')
  · intro f h hfh
    have hfh' : a.val.Adj (ff.symm f) (ff.symm h) := (ha (ff.symm f) (ff.symm h)).mpr (by simpa using hfh)
    obtain ⟨hnb, v, w, hvw, hvf, hvh, hwf, hwh, hcv, hcw⟩ := hedge _ _ hfh'
    refine ⟨hnb, vf v, vf w, (hv v w).mp hvw, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using (hf v (ff.symm f)).mp hvf
    · simpa using (hf v (ff.symm h)).mp hvh
    · simpa using (hf w (ff.symm f)).mp hwf
    · simpa using (hf w (ff.symm h)).mp hwh
    · simpa using hcv
    · simpa using hcw
  · intro p q
    rw [hbonds p q]
    constructor
    · rintro ⟨f, h, hfh, rfl, rfl⟩
      exact ⟨ff f, ff h, (ha f h).mp hfh, by simp, by simp⟩
    · rintro ⟨f, h, hfh, rfl, rfl⟩
      exact ⟨ff.symm f, ff.symm h, (ha (ff.symm f) (ff.symm h)).mpr (by simpa using hfh), rfl, rfl⟩

private structure GridIso where
  swap : Bool
  sx : ℤ
  sy : ℤ
  hsx : sx = 1 ∨ sx = -1
  hsy : sy = 1 ∨ sy = -1
  tx : ℤ
  ty : ℤ

private def GridIso.apply (T : GridIso) (p : Point) : Point :=
  if T.swap then (T.sx * p.2 + T.tx, T.sy * p.1 + T.ty)
  else (T.sx * p.1 + T.tx, T.sy * p.2 + T.ty)

private def GridIso.applyPos (T : GridIso) (p : Point) : Point :=
  let dx : ℤ := if T.sx = -1 then 1 else 0
  let dy : ℤ := if T.sy = -1 then 1 else 0
  if T.swap then (T.sx * p.2 + T.tx - dx, T.sy * p.1 + T.ty - dy)
  else (T.sx * p.1 + T.tx - dx, T.sy * p.2 + T.ty - dy)

private def GridIso.posEquiv (T : GridIso) : Point ≃ Point :=
  let dx : ℤ := if T.sx = -1 then 1 else 0
  let dy : ℤ := if T.sy = -1 then 1 else 0
  { toFun := T.applyPos
    invFun := fun q =>
      if T.swap then (T.sy * (q.2 - T.ty + dy), T.sx * (q.1 - T.tx + dx))
      else (T.sx * (q.1 - T.tx + dx), T.sy * (q.2 - T.ty + dy))
    left_inv := fun ⟨x, y⟩ => by
      dsimp only [GridIso.applyPos, dx, dy]
      rcases T.hsx with h1 | h1 <;> rcases T.hsy with h2 | h2 <;> cases T.swap <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] <;> exact Prod.ext (by omega) (by omega)
    right_inv := fun ⟨x, y⟩ => by
      dsimp only [GridIso.applyPos, dx, dy]
      rcases T.hsx with h1 | h1 <;> rcases T.hsy with h2 | h2 <;> cases T.swap <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] <;> exact Prod.ext (by omega) (by omega) }

private lemma GridIso.posEquiv_neighbors (T : GridIso) (p q : Point) :
    neighbors p q ↔ neighbors (T.posEquiv p) (T.posEquiv q) := by
  rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
  rw [neighbors_iff, neighbors_iff]
  dsimp only [GridIso.posEquiv, GridIso.applyPos, Equiv.coe_fn_mk]
  rcases T.hsx with h1 | h1 <;> rcases T.hsy with h2 | h2 <;> cases T.swap <;>
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma GridIso.apply_neighbors (T : GridIso) (p q : Point) :
    neighbors p q ↔ neighbors (T.apply p) (T.apply q) := by
  rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
  rw [neighbors_iff, neighbors_iff]
  dsimp only [GridIso.apply]
  rcases T.hsx with h1 | h1 <;> rcases T.hsy with h2 | h2 <;> cases T.swap <;>
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma GridIso.apply_mem_square (T : GridIso) (a q : Point) :
    q ∈ square a ↔ T.apply q ∈ square (T.applyPos a) := by
  rcases a with ⟨ax, ay⟩; rcases q with ⟨qx, qy⟩
  dsimp only [GridIso.apply, GridIso.applyPos, square, Set.mem_ofPred_eq]
  rcases T.hsx with h1 | h1 <;> rcases T.hsy with h2 | h2 <;> cases T.swap <;>
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma GridIso.apply_injective (T : GridIso) : Function.Injective T.apply := by
  rcases T with ⟨sw, sx, sy, hsx, hsy, tx, ty⟩
  rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> cases sw <;>
    simp only [GridIso.apply, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h <;>
    exact Prod.ext (by omega) (by omega)

private lemma square_unique_other_neighbor {a p q r₁ r₂ : Point}
    (hp : p ∈ square a) (hq : q ∈ square a) (hr₁ : r₁ ∈ square a) (hr₂ : r₂ ∈ square a)
    (hpq : neighbors p q) (hpr₁ : neighbors p r₁) (hpr₂ : neighbors p r₂)
    (hr₁q : r₁ ≠ q) (hr₂q : r₂ ≠ q) : r₁ = r₂ := by
  rw [neighbors_iff] at hpq hpr₁ hpr₂
  rcases a with ⟨ax, ay⟩; rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
  rcases r₁ with ⟨x1, y1⟩; rcases r₂ with ⟨x2, y2⟩
  simp only [square, Set.mem_ofPred_eq] at hp hq hr₁ hr₂
  have h1 : x1 ≠ qx ∨ y1 ≠ qy := by
    by_contra h; push Not at h; exact hr₁q (Prod.ext h.1 h.2)
  have h2 : x2 ≠ qx ∨ y2 ≠ qy := by
    by_contra h; push Not at h; exact hr₂q (Prod.ext h.1 h.2)
  exact Prod.ext (by omega) (by omega)

private lemma face_four_of_edge {f : Face} {v w : Vertex}
    (hv : onFace v f) (hw : onFace w f) (hvw : cubeAdjacent v w) :
    ∃ u₁ u₂ : Vertex,
      onFace u₁ f ∧ onFace u₂ f ∧
      cubeAdjacent v u₁ ∧ cubeAdjacent w u₂ ∧
      u₁ ≠ w ∧ u₂ ≠ v ∧
      ∀ z : Vertex, onFace z f → z = v ∨ z = w ∨ z = u₁ ∨ z = u₂ := by
  have h1card : (Finset.univ.filter fun i : Fin 4 => v i ≠ w i).card = 1 := hvw
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp h1card
  have hvw_ne : ∀ i : Fin 4, v i ≠ w i ↔ i = i₀ := by
    intro i
    have hmem : i ∈ Finset.univ.filter (fun j : Fin 4 => v j ≠ w j) ↔ i ∈ ({i₀} : Finset (Fin 4)) := by
      rw [hi₀_eq]
    simpa using hmem
  have hnone_i0 : f.val i₀ = none := by
    cases hfi : f.val i₀ with
    | none => rfl
    | some b => exact ((hvw_ne i₀).mpr rfl ((hv i₀ b hfi).trans (hw i₀ b hfi).symm)).elim
  let S := Finset.univ.filter (fun i : Fin 4 => f.val i = none)
  have hi0S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone_i0⟩
  have her_card : (S.erase i₀).card = 1 := by rw [Finset.card_erase_of_mem hi0S, f.property]
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp her_card
  have hj₀_mem : j₀ ∈ S.erase i₀ := by rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
  obtain ⟨hj0i0, hj0S⟩ := Finset.mem_erase.mp hj₀_mem
  have hnone_j0 : f.val j₀ = none := (Finset.mem_filter.mp hj0S).2
  let flip (x : Vertex) : Vertex := fun i => if i = j₀ then !(x i) else x i
  have hflip_on : ∀ x : Vertex, onFace x f → onFace (flip x) f := by
    intro x hx i b hfi
    have hij : i ≠ j₀ := fun h => by rw [h, hnone_j0] at hfi; cases hfi
    simp [flip, hij, hx i b hfi]
  have hflip_adj : ∀ x : Vertex, cubeAdjacent x (flip x) := by
    intro x
    unfold cubeAdjacent
    have hfilt : (Finset.univ.filter fun i : Fin 4 => x i ≠ flip x i) = {j₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, flip]
      by_cases hi : i = j₀
      · subst hi; cases x i <;> simp
      · simp [hi]
    rw [hfilt, Finset.card_singleton]
  refine ⟨flip v, flip w, hflip_on v hv, hflip_on w hw, hflip_adj v, hflip_adj w, ?_, ?_, ?_⟩
  · intro heq
    have h := congrFun heq j₀
    have hvwj : v j₀ = w j₀ := by
      by_contra hne; exact hj0i0 ((hvw_ne j₀).mp hne)
    simp only [flip, ↓reduceIte] at h
    rw [hvwj] at h
    cases w j₀ <;> simp at h
  · intro heq
    have h := congrFun heq j₀
    have hvwj : v j₀ = w j₀ := by
      by_contra hne; exact hj0i0 ((hvw_ne j₀).mp hne)
    simp only [flip, ↓reduceIte] at h
    rw [← hvwj] at h
    cases v j₀ <;> simp at h
  · intro z hz
    have hagree : ∀ i : Fin 4, i ≠ i₀ → i ≠ j₀ → z i = v i := by
      intro i hi0 hj0
      cases hfi : f.val i with
      | none =>
        have hiS : i ∈ S.erase i₀ := Finset.mem_erase.mpr ⟨hi0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩⟩
        rw [hj₀_eq, Finset.mem_singleton] at hiS
        exact (hj0 hiS).elim
      | some b => exact (hz i b hfi).trans (hv i b hfi).symm
    have hvw_other : ∀ i : Fin 4, i ≠ i₀ → w i = v i := by
      intro i hi0
      by_contra hne
      exact hi0 ((hvw_ne i).mp (Ne.symm hne))
    have hvw0 : v i₀ ≠ w i₀ := (hvw_ne i₀).mpr rfl
    by_cases hzi : z i₀ = v i₀
    · by_cases hzj : z j₀ = v j₀
      · left; funext i
        by_cases hi0 : i = i₀
        · subst hi0; exact hzi
        · by_cases hj0 : i = j₀
          · subst hj0; exact hzj
          · exact hagree i hi0 hj0
      · right; right; left; funext i
        by_cases hi0 : i = i₀
        · subst hi0; simp [flip, hj0i0.symm, hzi]
        · by_cases hj0 : i = j₀
          · subst hj0; simp only [flip, ↓reduceIte]; cases hz' : z i <;> cases hv' : v i <;> simp_all
          · simp [flip, hj0, hagree i hi0 hj0]
    · have hzw0 : z i₀ = w i₀ := by cases hz' : z i₀ <;> cases hv' : v i₀ <;> cases hw' : w i₀ <;> simp_all
      by_cases hzj : z j₀ = w j₀
      · right; left; funext i
        by_cases hi0 : i = i₀
        · subst hi0; exact hzw0
        · by_cases hj0 : i = j₀
          · subst hj0; exact hzj
          · exact (hagree i hi0 hj0).trans (hvw_other i hi0).symm
      · right; right; right; funext i
        by_cases hi0 : i = i₀
        · subst hi0; simp [flip, hj0i0.symm, hzw0]
        · by_cases hj0 : i = j₀
          · subst hj0
            have hwv_j : w i = v i := hvw_other i hj0i0
            simp only [flip, ↓reduceIte]
            rw [hwv_j]
            cases hz' : z i <;> cases hv' : v i <;> simp_all
          · simp [flip, hj0, (hagree i hi0 hj0).trans (hvw_other i hi0).symm]

private def GridIso.inv (T : GridIso) : GridIso where
  swap := T.swap
  sx := if T.swap then T.sy else T.sx
  sy := if T.swap then T.sx else T.sy
  hsx := by cases T.swap <;> [exact T.hsx; exact T.hsy]
  hsy := by cases T.swap <;> [exact T.hsy; exact T.hsx]
  tx := if T.swap then -T.sy * T.ty else -T.sx * T.tx
  ty := if T.swap then -T.sx * T.tx else -T.sy * T.ty

private lemma GridIso.inv_apply (T : GridIso) (p : Point) : T.inv.apply (T.apply p) = p := by
  rcases T with ⟨sw, sx, sy, hsx, hsy, tx, ty⟩
  rcases p with ⟨x, y⟩
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> cases sw <;>
    simp only [GridIso.inv, GridIso.apply, Bool.false_eq_true, ↓reduceIte] <;>
    exact Prod.ext (by omega) (by omega)

private def GridIso.comp (T₂ T₁ : GridIso) : GridIso where
  swap := xor T₁.swap T₂.swap
  sx := if T₂.swap then T₂.sx * T₁.sy else T₂.sx * T₁.sx
  sy := if T₂.swap then T₂.sy * T₁.sx else T₂.sy * T₁.sy
  hsx := by
    cases T₂.swap
    · rcases T₂.hsx with h2 | h2 <;> rcases T₁.hsx with h1 | h1 <;> simp [h1, h2]
    · rcases T₂.hsx with h2 | h2 <;> rcases T₁.hsy with h1 | h1 <;> simp [h1, h2]
  hsy := by
    cases T₂.swap
    · rcases T₂.hsy with h2 | h2 <;> rcases T₁.hsy with h1 | h1 <;> simp [h1, h2]
    · rcases T₂.hsy with h2 | h2 <;> rcases T₁.hsx with h1 | h1 <;> simp [h1, h2]
  tx := if T₂.swap then T₂.sx * T₁.ty + T₂.tx else T₂.sx * T₁.tx + T₂.tx
  ty := if T₂.swap then T₂.sy * T₁.tx + T₂.ty else T₂.sy * T₁.ty + T₂.ty

private lemma GridIso.comp_apply (T₂ T₁ : GridIso) (p : Point) :
    (T₂.comp T₁).apply p = T₂.apply (T₁.apply p) := by
  rcases T₁ with ⟨sw1, sx1, sy1, _, _, tx1, ty1⟩
  rcases T₂ with ⟨sw2, sx2, sy2, _, _, tx2, ty2⟩
  rcases p with ⟨x, y⟩
  cases sw1 <;> cases sw2 <;>
    simp [GridIso.comp, GridIso.apply] <;>
    constructor <;> ring

private lemma exists_gridIso_from_unit {a p q r : Point}
    (hp : p ∈ square a) (hq : q ∈ square a) (hr : r ∈ square a)
    (hpq : neighbors p q) (hpr : neighbors p r) (hqr : q ≠ r) :
    ∃ T : GridIso, T.applyPos (0, 0) = a ∧ T.apply (0, 0) = p ∧
      T.apply (1, 0) = q ∧ T.apply (0, 1) = r := by
  rw [neighbors_iff] at hpq hpr
  rcases a with ⟨ax, ay⟩; rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩; rcases r with ⟨rx, ry⟩
  simp only [square, Set.mem_ofPred_eq] at hp hq hr
  have hqr' : qx ≠ rx ∨ qy ≠ ry := by
    by_contra h; push Not at h; exact hqr (Prod.ext h.1 h.2)
  rcases hp with ⟨hpx | hpx, hpy | hpy⟩
  · by_cases hhor : qy = py
    · refine ⟨⟨false, 1, 1, Or.inl rfl, Or.inl rfl, px, py⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [GridIso.applyPos, GridIso.apply, Bool.false_eq_true, ↓reduceIte] <;>
        exact Prod.ext (by omega) (by omega)
    · refine ⟨⟨true, 1, 1, Or.inl rfl, Or.inl rfl, px, py⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [GridIso.applyPos, GridIso.apply, ↓reduceIte] <;>
        exact Prod.ext (by omega) (by omega)
  · by_cases hhor : qy = py
    · refine ⟨⟨false, 1, -1, Or.inl rfl, Or.inr rfl, px, py⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [GridIso.applyPos, GridIso.apply, Bool.false_eq_true, ↓reduceIte] <;>
        exact Prod.ext (by omega) (by omega)
    · refine ⟨⟨true, 1, -1, Or.inl rfl, Or.inr rfl, px, py⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [GridIso.applyPos, GridIso.apply, ↓reduceIte] <;>
        exact Prod.ext (by omega) (by omega)
  · by_cases hhor : qy = py
    · refine ⟨⟨false, -1, 1, Or.inr rfl, Or.inl rfl, px, py⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [GridIso.applyPos, GridIso.apply, Bool.false_eq_true, ↓reduceIte] <;>
        exact Prod.ext (by omega) (by omega)
    · refine ⟨⟨true, -1, 1, Or.inr rfl, Or.inl rfl, px, py⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [GridIso.applyPos, GridIso.apply, ↓reduceIte] <;>
        exact Prod.ext (by omega) (by omega)
  · by_cases hhor : qy = py
    · refine ⟨⟨false, -1, -1, Or.inr rfl, Or.inr rfl, px, py⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [GridIso.applyPos, GridIso.apply, Bool.false_eq_true, ↓reduceIte] <;>
        exact Prod.ext (by omega) (by omega)
    · refine ⟨⟨true, -1, -1, Or.inr rfl, Or.inr rfl, px, py⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [GridIso.applyPos, GridIso.apply, ↓reduceIte] <;>
        exact Prod.ext (by omega) (by omega)

private lemma square_anchor_unique {a b p q r : Point}
    (hp₁ : p ∈ square a) (hq₁ : q ∈ square a) (hr₁ : r ∈ square a)
    (hp₂ : p ∈ square b) (hq₂ : q ∈ square b) (hr₂ : r ∈ square b)
    (hpq : neighbors p q) (hpr : neighbors p r) (hqr : q ≠ r) : a = b := by
  rw [neighbors_iff] at hpq hpr
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
  rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩; rcases r with ⟨rx, ry⟩
  simp only [square, Set.mem_ofPred_eq] at hp₁ hq₁ hr₁ hp₂ hq₂ hr₂
  have hqr' : qx ≠ rx ∨ qy ≠ ry := by
    by_contra h; push Not at h; exact hqr (Prod.ext h.1 h.2)
  exact Prod.ext (by omega) (by omega)

private lemma exists_gridIso_align_square {a₁ a₂ p₁ q₁ r₁ p₂ q₂ r₂ : Point}
    (hp₁ : p₁ ∈ square a₁) (hq₁ : q₁ ∈ square a₁) (hr₁ : r₁ ∈ square a₁)
    (hp₂ : p₂ ∈ square a₂) (hq₂ : q₂ ∈ square a₂) (hr₂ : r₂ ∈ square a₂)
    (hpq₁ : neighbors p₁ q₁) (hpr₁ : neighbors p₁ r₁) (hqr₁ : q₁ ≠ r₁)
    (hpq₂ : neighbors p₂ q₂) (hpr₂ : neighbors p₂ r₂) (hqr₂ : q₂ ≠ r₂) :
    ∃ T : GridIso, T.applyPos a₁ = a₂ ∧ T.apply p₁ = p₂ ∧ T.apply q₁ = q₂ ∧ T.apply r₁ = r₂ := by
  obtain ⟨T₁, _, hp₁', hq₁', hr₁'⟩ := exists_gridIso_from_unit hp₁ hq₁ hr₁ hpq₁ hpr₁ hqr₁
  obtain ⟨T₂, _, hp₂', hq₂', hr₂'⟩ := exists_gridIso_from_unit hp₂ hq₂ hr₂ hpq₂ hpr₂ hqr₂
  let T := T₂.comp T₁.inv
  have hTp : T.apply p₁ = p₂ := by
    rw [GridIso.comp_apply, ← hp₁', GridIso.inv_apply, hp₂']
  have hTq : T.apply q₁ = q₂ := by
    rw [GridIso.comp_apply, ← hq₁', GridIso.inv_apply, hq₂']
  have hTr : T.apply r₁ = r₂ := by
    rw [GridIso.comp_apply, ← hr₁', GridIso.inv_apply, hr₂']
  have hTa : T.applyPos a₁ = a₂ := by
    apply square_anchor_unique (p := p₂) (q := q₂) (r := r₂)
    · rw [← hTp]; exact (T.apply_mem_square a₁ p₁).mp hp₁
    · rw [← hTq]; exact (T.apply_mem_square a₁ q₁).mp hq₁
    · rw [← hTr]; exact (T.apply_mem_square a₁ r₁).mp hr₁
    · exact hp₂
    · exact hq₂
    · exact hr₂
    · exact hpq₂
    · exact hpr₂
    · exact hqr₂
  exact ⟨T, hTa, hTp, hTq, hTr⟩

private lemma congruent_of_realizesWith_same_tree {g : SimpleGraph Face} {b₁ b₂ : Bonds}
    (h₁ : realizesWith g b₁) (h₂ : realizesWith g b₂) : congruent b₁ b₂ := by
  obtain ⟨pos₁, corner₁, htree, hpos₁_inj, hbij₁, hadj₁, hedge₁, hb₁⟩ := h₁
  obtain ⟨pos₂, corner₂, _, hpos₂_inj, hbij₂, hadj₂, hedge₂, hb₂⟩ := h₂
  let f₀ : Face := ⟨fun i => if i.val < 2 then none else some false, by decide⟩
  let v₀ : Vertex := fun _ => false
  let w₀ : Vertex := fun i => i = 0
  have hv₀ : onFace v₀ f₀ := by intro i b h; fin_cases i <;> simp [f₀] at h; all_goals simp [v₀, ← h]
  have hw₀ : onFace w₀ f₀ := by intro i b h; fin_cases i <;> simp [f₀] at h; all_goals simp [w₀, ← h]
  have hvw₀ : cubeAdjacent v₀ w₀ := by unfold cubeAdjacent; decide
  obtain ⟨u₁₀, u₂₀, hu₁₀, hu₂₀, hvu₁₀, hwu₂₀, hu₁₀w, hu₂₀v, hall₀⟩ :=
    face_four_of_edge hv₀ hw₀ hvw₀
  have hqne1 : corner₁ f₀ w₀ ≠ corner₁ f₀ u₁₀ :=
    fun heq => hu₁₀w ((hbij₁ f₀).injOn hw₀ hu₁₀ heq).symm
  have hqne2 : corner₂ f₀ w₀ ≠ corner₂ f₀ u₁₀ :=
    fun heq => hu₁₀w ((hbij₂ f₀).injOn hw₀ hu₁₀ heq).symm
  obtain ⟨T, hTpos0, hTv0, hTw0, hTu10⟩ := exists_gridIso_align_square
    ((hbij₁ f₀).mapsTo hv₀) ((hbij₁ f₀).mapsTo hw₀) ((hbij₁ f₀).mapsTo hu₁₀)
    ((hbij₂ f₀).mapsTo hv₀) ((hbij₂ f₀).mapsTo hw₀) ((hbij₂ f₀).mapsTo hu₁₀)
    ((hadj₁ f₀ v₀ w₀ hv₀ hw₀).mp hvw₀) ((hadj₁ f₀ v₀ u₁₀ hv₀ hu₁₀).mp hvu₁₀) hqne1
    ((hadj₂ f₀ v₀ w₀ hv₀ hw₀).mp hvw₀) ((hadj₂ f₀ v₀ u₁₀ hv₀ hu₁₀).mp hvu₁₀) hqne2
  have hagree_of_two : ∀ (f : Face) (v w : Vertex),
      onFace v f → onFace w f → cubeAdjacent v w →
      T.applyPos (pos₁ f) = pos₂ f →
      T.apply (corner₁ f v) = corner₂ f v →
      T.apply (corner₁ f w) = corner₂ f w →
      ∀ z : Vertex, onFace z f → T.apply (corner₁ f z) = corner₂ f z := by
    intro f v w hvf hwf hvw hTf hTv hTw z hzf
    obtain ⟨u₁, u₂, hu₁, hu₂, hvu₁, hwu₂, hu₁w, hu₂v, hall⟩ := face_four_of_edge hvf hwf hvw
    rcases hall z hzf with hz | hz | hz | hz
    · rw [hz]; exact hTv
    · rw [hz]; exact hTw
    · rw [hz]
      apply square_unique_other_neighbor (a := pos₂ f) (p := corner₂ f v) (q := corner₂ f w)
      · exact (hbij₂ f).mapsTo hvf
      · exact (hbij₂ f).mapsTo hwf
      · rw [← hTf]; exact (T.apply_mem_square _ _).mp ((hbij₁ f).mapsTo hu₁)
      · exact (hbij₂ f).mapsTo hu₁
      · exact (hadj₂ f v w hvf hwf).mp hvw
      · rw [← hTv]; exact (T.apply_neighbors _ _).mp ((hadj₁ f v u₁ hvf hu₁).mp hvu₁)
      · exact (hadj₂ f v u₁ hvf hu₁).mp hvu₁
      · intro heq
        rw [← hTw] at heq
        exact hu₁w ((hbij₁ f).injOn hu₁ hwf (T.apply_injective heq))
      · intro heq
        exact hu₁w ((hbij₂ f).injOn hu₁ hwf heq)
    · rw [hz]
      apply square_unique_other_neighbor (a := pos₂ f) (p := corner₂ f w) (q := corner₂ f v)
      · exact (hbij₂ f).mapsTo hwf
      · exact (hbij₂ f).mapsTo hvf
      · rw [← hTf]; exact (T.apply_mem_square _ _).mp ((hbij₁ f).mapsTo hu₂)
      · exact (hbij₂ f).mapsTo hu₂
      · exact (hadj₂ f w v hwf hvf).mp (cubeAdjacent_symm hvw)
      · rw [← hTw]; exact (T.apply_neighbors _ _).mp ((hadj₁ f w u₂ hwf hu₂).mp hwu₂)
      · exact (hadj₂ f w u₂ hwf hu₂).mp hwu₂
      · intro heq
        rw [← hTv] at heq
        exact hu₂v ((hbij₁ f).injOn hu₂ hvf (T.apply_injective heq))
      · intro heq
        exact hu₂v ((hbij₂ f).injOn hu₂ hvf heq)
  have hroot : T.applyPos (pos₁ f₀) = pos₂ f₀ ∧
      ∀ z : Vertex, onFace z f₀ → T.apply (corner₁ f₀ z) = corner₂ f₀ z :=
    ⟨hTpos0, hagree_of_two f₀ v₀ w₀ hv₀ hw₀ hvw₀ hTpos0 hTv0 hTw0⟩
  have hstep : ∀ {f h : Face}, g.Adj f h →
      (T.applyPos (pos₁ f) = pos₂ f ∧ ∀ z, onFace z f → T.apply (corner₁ f z) = corner₂ f z) →
      (T.applyPos (pos₁ h) = pos₂ h ∧ ∀ z, onFace z h → T.apply (corner₁ h z) = corner₂ h z) := by
    intro f h hfh ⟨hTf, hcf⟩
    obtain ⟨_, v₁, w₁, h1vw, h1vf, h1vh, h1wf, h1wh, h1cv, h1cw⟩ := hedge₁ f h hfh
    obtain ⟨_, v₂, w₂, h2vw, h2vf, h2vh, h2wf, h2wh, h2cv, h2cw⟩ := hedge₂ f h hfh
    have huniq := shared_unique_edge hfh.ne ⟨h1vw, h1vf, h1wf, h1vh, h1wh⟩ ⟨h2vw, h2vf, h2wf, h2vh, h2wh⟩
    have h2cv' : corner₂ f v₁ = corner₂ h v₁ ∧ corner₂ f w₁ = corner₂ h w₁ := by
      rcases huniq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h2cv, h2cw⟩
      · exact ⟨h2cw, h2cv⟩
    have hTv : T.apply (corner₁ h v₁) = corner₂ h v₁ := by
      rw [← h1cv, hcf v₁ h1vf, h2cv'.1]
    have hTw : T.apply (corner₁ h w₁) = corner₂ h w₁ := by
      rw [← h1cw, hcf w₁ h1wf, h2cv'.2]
    have hTh : T.applyPos (pos₁ h) = pos₂ h := by
      have hnb : neighbors (corner₂ h v₁) (corner₂ h w₁) :=
        (hadj₂ h v₁ w₁ h1vh h1wh).mp h1vw
      have hsq_f : corner₂ h v₁ ∈ square (pos₂ f) ∧ corner₂ h w₁ ∈ square (pos₂ f) :=
        ⟨h2cv'.1 ▸ (hbij₂ f).mapsTo h1vf, h2cv'.2 ▸ (hbij₂ f).mapsTo h1wf⟩
      have hsq_1 : corner₂ h v₁ ∈ square (T.applyPos (pos₁ h)) ∧ corner₂ h w₁ ∈ square (T.applyPos (pos₁ h)) :=
        ⟨hTv ▸ (T.apply_mem_square _ _).mp ((hbij₁ h).mapsTo h1vh),
         hTw ▸ (T.apply_mem_square _ _).mp ((hbij₁ h).mapsTo h1wh)⟩
      have hsq_2 : corner₂ h v₁ ∈ square (pos₂ h) ∧ corner₂ h w₁ ∈ square (pos₂ h) :=
        ⟨(hbij₂ h).mapsTo h1vh, (hbij₂ h).mapsTo h1wh⟩
      rcases two_squares_on_segment hnb hsq_f hsq_1 hsq_2 with e | e | e
      · rw [← hTf] at e
        exact (hfh.ne (hpos₁_inj (T.posEquiv.injective e))).elim
      · exact (hfh.ne (hpos₂_inj e)).elim
      · exact e
    exact ⟨hTh, hagree_of_two h v₁ w₁ h1vh h1wh h1vw hTh hTv hTw⟩
  have hwalk : ∀ {a b : Face} (_ : g.Walk a b),
      (T.applyPos (pos₁ a) = pos₂ a ∧ ∀ z, onFace z a → T.apply (corner₁ a z) = corner₂ a z) →
      (T.applyPos (pos₁ b) = pos₂ b ∧ ∀ z, onFace z b → T.apply (corner₁ b z) = corner₂ b z) := by
    intro a b w ha
    induction w with
    | nil => exact ha
    | @cons x y z hxy _ ih => exact ih (hstep hxy ha)
  have hall_pos : ∀ f : Face, T.applyPos (pos₁ f) = pos₂ f := by
    intro f
    obtain ⟨w⟩ := htree.connected f₀ f
    exact (hwalk w hroot).1
  refine ⟨T.posEquiv, T.posEquiv_neighbors, ?_⟩
  intro p q
  rw [hb₁ p q, hb₂ (T.posEquiv p) (T.posEquiv q)]
  constructor
  · rintro ⟨f, h, hfh, rfl, rfl⟩
    exact ⟨f, h, hfh, (hall_pos f).symm, (hall_pos h).symm⟩
  · rintro ⟨f, h, hfh, hp, hq⟩
    refine ⟨f, h, hfh, ?_, ?_⟩
    · apply T.posEquiv.injective
      exact (hall_pos f).trans hp
    · apply T.posEquiv.injective
      exact (hall_pos h).trans hq

theorem OMA.solution : OMA.R_mo_428499_R1.H1 := by
  constructor
  · intro m
    obtain ⟨b, ⟨g, hg⟩, hmk⟩ := m.property
    exact ⟨Quot.mk relabel ⟨g, allowed_of_realizesWith hg⟩, ⟨g, allowed_of_realizesWith hg⟩, b, rfl, hg, hmk⟩
  · intro t m n hm hn
    obtain ⟨g₁, b₁, ht₁, hr₁, hm₁⟩ := hm
    obtain ⟨g₂, b₂, ht₂, hr₂, hn₂⟩ := hn
    have hrel : relabel g₁ g₂ := relabel_of_quot_eq (ht₁.trans ht₂.symm)
    have hr₁' : realizesWith g₂.val b₁ := realizesWith_of_relabel hrel hr₁
    have hcong : congruent b₁ b₂ := congruent_of_realizesWith_same_tree hr₁' hr₂
    apply Subtype.ext
    rw [← hm₁, ← hn₂]
    exact Quot.sound hcong
