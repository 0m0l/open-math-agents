import OMAStatements.S_mo_175782

open OMA.S_mo_175782

namespace OMA_mo_175782

/-! ### Helper lemmas for `PShHom`, `SimplicialSet`, `IsSimplicialIso`, and `IsKanComplex` -/

private lemma pshHom_ext {C : SmallCat} {Y Z : Presheaf C} {f g : PShHom Y Z}
    (h : ∀ c y, f.app c y = g.app c y) : f = g := by
  cases f; cases g
  congr 1
  funext c y
  exact h c y

private lemma isSimplicialIso_refl (X : SimplicialSet) : IsSimplicialIso X X :=
  ⟨{ map := fun _ x => x, map_face := fun _ _ => rfl, map_degen := fun _ _ => rfl },
   { map := fun _ x => x, map_face := fun _ _ => rfl, map_degen := fun _ _ => rfl },
   fun _ _ => rfl, fun _ _ => rfl⟩

private lemma isKanComplex_of_iso {X Y : SimplicialSet} (hIso : IsSimplicialIso X Y)
    (hY : IsKanComplex Y) : IsKanComplex X := by
  obtain ⟨f, g, hgf, hfg⟩ := hIso
  intro n k fs hcompat
  let gs : ∀ i : Fin (n + 2), i ≠ k → Y.obj n := fun i hi => f.map n (fs i hi)
  have hgcompat : HornCompat Y k gs := by
    cases n with
    | zero => trivial
    | succ m =>
      intro i j hij hi hj
      dsimp only [gs]
      rw [← f.map_face i (fs j.succ hj), ← f.map_face j (fs i.castSucc hi)]
      exact congrArg (f.map m) (hcompat i j hij hi hj)
  obtain ⟨y, hy⟩ := hY n k gs hgcompat
  refine ⟨g.map (n + 1) y, fun i hi => ?_⟩
  rw [← g.map_face i y, hy i hi, hgf n (fs i hi)]

private lemma isKanComplex_prodSSet {I : Type} {F : I → SimplicialSet}
    (hF : ∀ i : I, IsKanComplex (F i)) : IsKanComplex (ProdSSet I F) := by
  intro n k fs hcompat
  have hfill : ∀ idx : I, ∃ x : (F idx).obj (n + 1),
      ∀ (i : Fin (n + 2)) (hi : i ≠ k), (F idx).face i x = fs i hi idx := by
    intro idx
    apply hF idx n k (fun i hi => fs i hi idx)
    cases n with
    | zero => trivial
    | succ m =>
      intro i j hij hi hj
      exact congrFun (hcompat i j hij hi hj) idx
  refine ⟨fun idx => Classical.choose (hfill idx), fun i hi => funext fun idx => ?_⟩
  exact Classical.choose_spec (hfill idx) i hi

/-! ### Part 1: Representables and Coproducts of Representables -/

private lemma iso_naive_yoneda (C : SmallCat) (X : SimplicialPresheaf C) (c : C.Obj) :
    IsSimplicialIso (NaiveMapSpace (yoneda C c) X) (X.obj c) := by
  refine ⟨
    { map := fun _ η => η.app c (C.id c)
      map_face := fun _ _ => rfl
      map_degen := fun _ _ => rfl },
    { map := fun n x =>
        { app := fun _ u => (X.res u).map n x
          naturality := fun f g => (X.res_comp f g n x).symm }
      map_face := fun i x => pshHom_ext (fun _ u => (X.res u).map_face i x)
      map_degen := fun i x => pshHom_ext (fun _ u => (X.res u).map_degen i x) },
    ?_, ?_⟩
  · intro n η
    apply pshHom_ext
    intro a u
    have hnat := η.naturality u (C.id c)
    exact hnat.trans (congrArg (η.app a) (C.comp_id u))
  · intro n x
    exact X.res_id c n x

private lemma iso_naive_coprodRep (C : SmallCat) (X : SimplicialPresheaf C)
    (I : Type) (ci : I → C.Obj) :
    IsSimplicialIso (NaiveMapSpace (coprodRep C I ci) X) (ProdSSet I (fun i => X.obj (ci i))) := by
  refine ⟨
    { map := fun _ η i => η.app (ci i) ⟨i, C.id (ci i)⟩
      map_face := fun _ _ => rfl
      map_degen := fun _ _ => rfl },
    { map := fun n x =>
        { app := fun _ p => (X.res p.2).map n (x p.1)
          naturality := fun f p => (X.res_comp f p.2 n (x p.1)).symm }
      map_face := fun i x => pshHom_ext (fun _ p => (X.res p.2).map_face i (x p.1))
      map_degen := fun i x => pshHom_ext (fun _ p => (X.res p.2).map_degen i (x p.1)) },
    ?_, ?_⟩
  · intro n η
    apply pshHom_ext
    intro a p
    cases p with
    | mk i u =>
      have hnat := η.naturality u ⟨i, C.id (ci i)⟩
      exact hnat.trans (congrArg (η.app a) (Sigma.ext rfl (heq_of_eq (C.comp_id u))))
  · intro n x
    funext i
    exact X.res_id (ci i) n (x i)

private lemma coprodRep_hoCone_bijection (C : SmallCat) (X : SimplicialPresheaf C)
    (I : Type) (ci : I → C.Obj) :
    ∃ inv : HoConePi0 (coprodRep C I ci) X → Pi0 (NaiveMapSpace (coprodRep C I ci) X),
      (∀ a, inv (naiveToHoConePi0 (coprodRep C I ci) X a) = a) ∧
      (∀ b, naiveToHoConePi0 (coprodRep C I ci) X (inv b) = b) := by
  let Y := coprodRep C I ci
  let mkStrict : HoCone Y X → (NaiveMapSpace Y X).obj 0 := fun α =>
    { app := fun _ p => (X.res p.2).map 0 (α.pt (ci p.1) ⟨p.1, C.id (ci p.1)⟩)
      naturality := fun f p => (X.res_comp f p.2 0 (α.pt (ci p.1) ⟨p.1, C.id (ci p.1)⟩)).symm }
  let inv : HoConePi0 Y X → Pi0 (NaiveMapSpace Y X) :=
    Quot.lift (fun α => Quot.mk (EdgeRel (NaiveMapSpace Y X)) (mkStrict α)) (fun α β h => by
      obtain ⟨edge, hsrc, htgt, _⟩ := h
      apply Quot.sound
      refine ⟨
        { app := fun _ p => (X.res p.2).map 1 (edge (ci p.1) ⟨p.1, C.id (ci p.1)⟩)
          naturality := fun f p => (X.res_comp f p.2 1 _).symm },
        ?_, ?_⟩
      · apply pshHom_ext; intro a p
        exact ((X.res p.2).map_face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ _).symm.trans
          (congrArg ((X.res p.2).map 0) (hsrc (ci p.1) ⟨p.1, C.id (ci p.1)⟩))
      · apply pshHom_ext; intro a p
        exact ((X.res p.2).map_face ⟨0, Nat.zero_lt_succ 1⟩ _).symm.trans
          (congrArg ((X.res p.2).map 0) (htgt (ci p.1) ⟨p.1, C.id (ci p.1)⟩)))
  refine ⟨inv, ?_, ?_⟩
  · intro a
    induction a using Quot.ind with
    | _ η =>
      apply congrArg (Quot.mk (EdgeRel (NaiveMapSpace Y X)))
      apply pshHom_ext
      intro a p
      cases p with
      | mk i u =>
        have hnat := η.naturality u ⟨i, C.id (ci i)⟩
        exact hnat.trans (congrArg (η.app a) (Sigma.ext rfl (heq_of_eq (C.comp_id u))))
  · intro b
    induction b using Quot.ind with
    | _ α =>
      apply Quot.sound
      refine ⟨fun a p => α.coh p.2 ⟨p.1, C.id (ci p.1)⟩, ?_, ?_, ?_⟩
      · intro a p
        exact α.coh_src p.2 ⟨p.1, C.id (ci p.1)⟩
      · intro a p
        cases p with
        | mk i u =>
          exact (α.coh_tgt u ⟨i, C.id (ci i)⟩).trans
            (congrArg (α.pt a) (Sigma.ext rfl (heq_of_eq (C.comp_id u))))
      · intro c' c w p
        cases p with
        | mk i u =>
          refine ⟨(X.obj c').degen ⟨0, Nat.zero_lt_succ 1⟩ (α.coh (C.comp w u) ⟨i, C.id (ci i)⟩),
            α.coh2 w u ⟨i, C.id (ci i)⟩, ?_, ?_, ?_, ?_, ?_⟩
          · have hgt := (X.obj c').face_degen_gt (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
              ⟨0, Nat.zero_lt_succ 0⟩ (Nat.zero_lt_succ 0) (α.coh (C.comp w u) ⟨i, C.id (ci i)⟩)
            exact hgt.trans (congrArg ((X.obj c').degen ⟨0, Nat.zero_lt_succ 0⟩)
              (α.coh_src (C.comp w u) ⟨i, C.id (ci i)⟩))
          · exact (X.obj c').face_degen_eq_left ⟨0, Nat.zero_lt_succ 1⟩ _
          · exact α.coh2_d2 w u ⟨i, C.id (ci i)⟩
          · exact (α.coh2_d0 w u ⟨i, C.id (ci i)⟩).trans
              (congrArg (α.coh w) (Sigma.ext rfl (heq_of_eq (C.comp_id u))))
          · exact ((X.obj c').face_degen_eq_right ⟨0, Nat.zero_lt_succ 1⟩ _).trans
              (α.coh2_d1 w u ⟨i, C.id (ci i)⟩).symm

/-! ### Part 3: Fully Faithful Essential Image -/

private lemma ff_essential_image (C D : SmallCat) (k : Functor C D) (hk : IsFullyFaithful k)
    (X : SimplicialPresheaf C) (c0 : C.Obj) :
    IsSimplicialIso (NaiveMapSpace (restrictPSh k (yoneda D (k.obj c0))) X) (X.obj c0) ∧
    (∃ inv : HoConePi0 (restrictPSh k (yoneda D (k.obj c0))) X →
        Pi0 (NaiveMapSpace (restrictPSh k (yoneda D (k.obj c0))) X),
      (∀ a, inv (naiveToHoConePi0 (restrictPSh k (yoneda D (k.obj c0))) X a) = a) ∧
      (∀ b, naiveToHoConePi0 (restrictPSh k (yoneda D (k.obj c0))) X (inv b) = b)) := by
  let Y := restrictPSh k (yoneda D (k.obj c0))
  let pre : ∀ {a : C.Obj}, D.Hom (k.obj a) (k.obj c0) → C.Hom a c0 :=
    fun {a} h => Classical.choose ((hk a c0).2 h)
  have hpre_map : ∀ {a : C.Obj} (h : D.Hom (k.obj a) (k.obj c0)), k.map (pre h) = h :=
    fun {a} h => Classical.choose_spec ((hk a c0).2 h)
  have hpre_comp : ∀ {a b : C.Obj} (f : C.Hom a b) (h : D.Hom (k.obj b) (k.obj c0)),
      C.comp f (pre h) = pre (D.comp (k.map f) h) := by
    intro a b f h
    apply (hk a c0).1
    rw [k.map_comp, hpre_map, hpre_map]
  have hpre_id : pre (D.id (k.obj c0)) = C.id c0 := by
    apply (hk c0 c0).1
    rw [hpre_map, k.map_id]
  constructor
  · refine ⟨
      { map := fun _ η => η.app c0 (D.id (k.obj c0))
        map_face := fun _ _ => rfl
        map_degen := fun _ _ => rfl },
      { map := fun n x =>
          { app := fun _ h => (X.res (pre h)).map n x
            naturality := fun f h =>
              (X.res_comp f (pre h) n x).symm.trans
                (congrArg (fun u => (X.res u).map n x) (hpre_comp f h)) }
        map_face := fun i x => pshHom_ext (fun _ h => (X.res (pre h)).map_face i x)
        map_degen := fun i x => pshHom_ext (fun _ h => (X.res (pre h)).map_degen i x) },
      ?_, ?_⟩
    · intro n η
      apply pshHom_ext
      intro a h
      have hnat := η.naturality (pre h) (D.id (k.obj c0))
      exact hnat.trans (congrArg (η.app a) ((D.comp_id (k.map (pre h))).trans (hpre_map h)))
    · intro n x
      dsimp only
      rw [hpre_id]
      exact X.res_id c0 n x
  · let mkStrict : HoCone Y X → (NaiveMapSpace Y X).obj 0 := fun α =>
      { app := fun _ h => (X.res (pre h)).map 0 (α.pt c0 (D.id (k.obj c0)))
        naturality := fun f h =>
          (X.res_comp f (pre h) 0 _).symm.trans
            (congrArg (fun u => (X.res u).map 0 _) (hpre_comp f h)) }
    let inv : HoConePi0 Y X → Pi0 (NaiveMapSpace Y X) :=
      Quot.lift (fun α => Quot.mk (EdgeRel (NaiveMapSpace Y X)) (mkStrict α)) (fun α β h => by
        obtain ⟨edge, hsrc, htgt, _⟩ := h
        apply Quot.sound
        refine ⟨
          { app := fun _ h => (X.res (pre h)).map 1 (edge c0 (D.id (k.obj c0)))
            naturality := fun f h =>
              (X.res_comp f (pre h) 1 _).symm.trans
                (congrArg (fun u => (X.res u).map 1 _) (hpre_comp f h)) },
          ?_, ?_⟩
        · apply pshHom_ext; intro a h
          exact ((X.res (pre h)).map_face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ _).symm.trans
            (congrArg ((X.res (pre h)).map 0) (hsrc c0 (D.id (k.obj c0))))
        · apply pshHom_ext; intro a h
          exact ((X.res (pre h)).map_face ⟨0, Nat.zero_lt_succ 1⟩ _).symm.trans
            (congrArg ((X.res (pre h)).map 0) (htgt c0 (D.id (k.obj c0)))))
    refine ⟨inv, ?_, ?_⟩
    · intro a
      induction a using Quot.ind with
      | _ η =>
        apply congrArg (Quot.mk (EdgeRel (NaiveMapSpace Y X)))
        apply pshHom_ext
        intro a h
        have hnat := η.naturality (pre h) (D.id (k.obj c0))
        exact hnat.trans (congrArg (η.app a) ((D.comp_id (k.map (pre h))).trans (hpre_map h)))
    · intro b
      induction b using Quot.ind with
      | _ α =>
        apply Quot.sound
        refine ⟨fun _ h => α.coh (pre h) (D.id (k.obj c0)), ?_, ?_, ?_⟩
        · intro a h
          exact α.coh_src (pre h) (D.id (k.obj c0))
        · intro a h
          exact (α.coh_tgt (pre h) (D.id (k.obj c0))).trans
            (congrArg (α.pt a) ((D.comp_id (k.map (pre h))).trans (hpre_map h)))
        · intro c' c w h
          refine ⟨(X.obj c').degen ⟨0, Nat.zero_lt_succ 1⟩
              (α.coh (C.comp w (pre h)) (D.id (k.obj c0))),
            α.coh2 w (pre h) (D.id (k.obj c0)), ?_, ?_, ?_, ?_, ?_⟩
          · have hgt := (X.obj c').face_degen_gt (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
              ⟨0, Nat.zero_lt_succ 0⟩ (Nat.zero_lt_succ 0)
              (α.coh (C.comp w (pre h)) (D.id (k.obj c0)))
            refine hgt.trans (congrArg ((X.obj c').degen ⟨0, Nat.zero_lt_succ 0⟩) ?_)
            exact (α.coh_src (C.comp w (pre h)) (D.id (k.obj c0))).trans
              (congrArg (fun u => (X.res u).map 0 (α.pt c0 (D.id (k.obj c0)))) (hpre_comp w h))
          · exact ((X.obj c').face_degen_eq_left ⟨0, Nat.zero_lt_succ 1⟩ _).trans
              (congrArg (fun u => α.coh u (D.id (k.obj c0))) (hpre_comp w h))
          · exact α.coh2_d2 w (pre h) (D.id (k.obj c0))
          · exact (α.coh2_d0 w (pre h) (D.id (k.obj c0))).trans
              (congrArg (α.coh w) ((D.comp_id (k.map (pre h))).trans (hpre_map h)))
          · exact ((X.obj c').face_degen_eq_right ⟨0, Nat.zero_lt_succ 1⟩ _).trans
              (α.coh2_d1 w (pre h) (D.id (k.obj c0))).symm

/-! ### Part 4: Checkable Fibrancy Criterion for Pushouts of Representables -/

private lemma iso_naive_pushoutRep (C : SmallCat) {c a b : C.Obj}
    (u : C.Hom c a) (v : C.Hom c b) (X : SimplicialPresheaf C) :
    IsSimplicialIso (NaiveMapSpace (PushoutRep C u v) X) (PullbackSSet (X.res u) (X.res v)) := by
  let Y := PushoutRep C u v
  refine ⟨
    { map := fun n η =>
        ⟨(η.app a (Quot.mk _ (Sum.inl (C.id a))), η.app b (Quot.mk _ (Sum.inr (C.id b)))), by
          have h1 := η.naturality u (Quot.mk (PushoutRel u v a) (Sum.inl (C.id a)))
          have h2 := η.naturality v (Quot.mk (PushoutRel u v b) (Sum.inr (C.id b)))
          dsimp only [Y, PushoutRep, levelPresheaf] at h1 h2
          dsimp only
          rw [h1, h2, C.comp_id u, C.comp_id v]
          have hq : Quot.mk (PushoutRel u v c) (Sum.inl (C.comp (C.id c) u)) =
              Quot.mk (PushoutRel u v c) (Sum.inr (C.comp (C.id c) v)) :=
            Quot.sound (PushoutRel.glue (C.id c))
          rw [C.id_comp u, C.id_comp v] at hq
          exact congrArg (η.app c) hq⟩
      map_face := fun _ _ => rfl
      map_degen := fun _ _ => rfl },
    { map := fun n w =>
        { app := fun x => Quot.lift
            (fun s => match s with
              | Sum.inl g => (X.res g).map n w.val.1
              | Sum.inr g => (X.res g).map n w.val.2)
            (fun _ _ hrel => by
              cases hrel with
              | glue g =>
                dsimp only
                rw [X.res_comp g u n w.val.1, X.res_comp g v n w.val.2, w.property])
          naturality := fun f q => by
            induction q using Quot.ind with
            | _ s =>
              cases s with
              | inl g => exact (X.res_comp f g n w.val.1).symm
              | inr g => exact (X.res_comp f g n w.val.2).symm }
      map_face := fun i w => pshHom_ext (fun _ q => by
        induction q using Quot.ind with
        | _ s =>
          cases s with
          | inl g => exact (X.res g).map_face i w.val.1
          | inr g => exact (X.res g).map_face i w.val.2)
      map_degen := fun i w => pshHom_ext (fun _ q => by
        induction q using Quot.ind with
        | _ s =>
          cases s with
          | inl g => exact (X.res g).map_degen i w.val.1
          | inr g => exact (X.res g).map_degen i w.val.2) },
    ?_, ?_⟩
  · intro n η
    apply pshHom_ext
    intro x q
    induction q using Quot.ind with
    | _ s =>
      cases s with
      | inl g =>
        have hnat := η.naturality g (Quot.mk (PushoutRel u v a) (Sum.inl (C.id a)))
        exact hnat.trans (congrArg (η.app x) (congrArg (Quot.mk _) (congrArg Sum.inl (C.comp_id g))))
      | inr g =>
        have hnat := η.naturality g (Quot.mk (PushoutRel u v b) (Sum.inr (C.id b)))
        exact hnat.trans (congrArg (η.app x) (congrArg (Quot.mk _) (congrArg Sum.inr (C.comp_id g))))
  · intro n w
    exact Subtype.ext (Prod.ext (X.res_id a n w.val.1) (X.res_id b n w.val.2))

private lemma isKanComplex_pullback {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T)
    (hS : IsKanComplex S) (hp : IsKanFibration p) :
    IsKanComplex (PullbackSSet f p) := by
  intro n k fs hcompat
  have hScompat : HornCompat S k (fun i hi => (fs i hi).val.1) := by
    cases n with
    | zero => trivial
    | succ m =>
      intro i j hij hi hj
      exact congrArg (fun z => z.val.1) (hcompat i j hij hi hj)
  obtain ⟨s, hs⟩ := hS n k (fun i hi => (fs i hi).val.1) hScompat
  have hXcompat : HornCompat X k (fun i hi => (fs i hi).val.2) := by
    cases n with
    | zero => trivial
    | succ m =>
      intro i j hij hi hj
      exact congrArg (fun z => z.val.2) (hcompat i j hij hi hj)
  have hmatch : ∀ (i : Fin (n + 2)) (hi : i ≠ k),
      p.map n (fs i hi).val.2 = T.face i (f.map (n + 1) s) := by
    intro i hi
    rw [← (fs i hi).property, ← hs i hi, f.map_face i s]
  obtain ⟨x, hpx, hx⟩ := hp n k (f.map (n + 1) s) (fun i hi => (fs i hi).val.2) hXcompat hmatch
  refine ⟨⟨(s, x), hpx.symm⟩, fun i hi => ?_⟩
  exact Subtype.ext (Prod.ext (hs i hi) (hx i hi))

private lemma pullback_hoPullback_bijection {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T) (hp : IsKanFibration p) :
    ∃ inv : HoPullbackPi0 f p → Pi0 (PullbackSSet f p),
      (∀ x, inv (strictToHoPullbackPi0 f p x) = x) ∧
      (∀ y, strictToHoPullbackPi0 f p (inv y) = y) := by
  let f0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
  let f1 : Fin 2 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  let g0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let g1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let g2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
  have hlift : ∀ w : HoPullbackObj f p,
      ∃ γ : X.obj 1, p.map 1 γ = w.edge ∧ X.face f0 γ = w.x := by
    intro w
    let fs : ∀ i : Fin 2, i ≠ f1 → X.obj 0 := fun _ _ => w.x
    have hmatch : ∀ (i : Fin 2) (hi : i ≠ f1), p.map 0 (fs i hi) = T.face i w.edge := by
      intro i hi
      have hi0 : i = f0 := by
        apply Fin.ext
        dsimp only [f0]
        have hlt : i.val < 2 := i.isLt
        have hne : i.val ≠ 1 := fun h => hi (Fin.ext h)
        omega
      subst hi0
      exact w.tgt.symm
    obtain ⟨γ, hγp, hγf⟩ := hp 0 f1 w.edge fs trivial hmatch
    exact ⟨γ, hγp, hγf f0 (by intro h; exact absurd (congrArg Fin.val h) (by decide))⟩
  let liftObj : HoPullbackObj f p → (PullbackSSet f p).obj 0 := fun w =>
    let γ := Classical.choose (hlift w)
    have hγ := Classical.choose_spec (hlift w)
    ⟨(w.s, X.face f1 γ), by
      rw [← w.src, ← hγ.1, ← p.map_face f1 γ]⟩
  let inv : HoPullbackPi0 f p → Pi0 (PullbackSSet f p) :=
    Quot.lift (fun w => Quot.mk (EdgeRel (PullbackSSet f p)) (liftObj w)) (fun w1 w2 hedge => by
      obtain ⟨eS, eX, σ0, σ1, heS1, heS0, heX1, heX0, hσ0_2, hσ0_0, hσ1_2, hσ1_0, hσ_1⟩ := hedge
      let γ1 := Classical.choose (hlift w1)
      have hγ1 := Classical.choose_spec (hlift w1)
      let γ2 := Classical.choose (hlift w2)
      have hγ2 := Classical.choose_spec (hlift w2)
      -- Step 1: lift σ0 along p via Λ²₁ (d₂ = γ1, d₀ = eX)
      let fs0 : ∀ i : Fin 3, i ≠ g1 → X.obj 1 := fun i _ =>
        if i.val = 0 then eX else γ1
      have hcompat0 : HornCompat X g1 fs0 := by
        intro i j hij hi hj
        have hi0 : i.val = 0 := by
          have h1 : i.val < 2 := i.isLt; have h2 : j.val < 2 := j.isLt
          have hne : i.val ≠ 1 := fun h => hi (Fin.ext h)
          omega
        have hj1 : j.val = 1 := by
          have h1 : i.val < 2 := i.isLt; have h2 : j.val < 2 := j.isLt
          have hne : j.val + 1 ≠ 1 := fun h => hj (Fin.ext h)
          omega
        have hi_eq : i = f0 := Fin.ext hi0
        have hj_eq : j = f1 := Fin.ext hj1
        subst hi_eq; subst hj_eq
        dsimp only [fs0, Fin.val_succ, Fin.val_castSucc]
        exact hγ1.2.trans heX1.symm
      have hmatch0 : ∀ (i : Fin 3) (hi : i ≠ g1), p.map 1 (fs0 i hi) = T.face i σ0 := by
        intro i hi
        have hlt := i.isLt
        have hne : i.val ≠ 1 := fun h => hi (Fin.ext h)
        by_cases h0 : i.val = 0
        · have hi_eq : i = g0 := Fin.ext h0
          subst hi_eq
          dsimp only [fs0]
          exact hσ0_0.symm
        · have h2 : i.val = 2 := by omega
          have hi_eq : i = g2 := Fin.ext h2
          subst hi_eq
          dsimp only [fs0]
          exact hγ1.1.trans hσ0_2.symm
      obtain ⟨τ0, hτ0p, hτ0f⟩ := hp 1 g1 σ0 fs0 hcompat0 hmatch0
      let δ := X.face g1 τ0
      have hδp : p.map 1 δ = T.face g1 σ1 :=
        (p.map_face g1 τ0).trans ((congrArg (T.face g1) hτ0p).trans hσ_1)
      have hδ0 : X.face f0 δ = w2.x := by
        have hff := X.face_face f0 f0 (Nat.le_refl 0) τ0
        have h0 : X.face g0 τ0 = eX := hτ0f g0 (by intro h; exact absurd (congrArg Fin.val h) (by decide))
        exact hff.trans ((congrArg (X.face f0) h0).trans heX0)
      have hδ1 : X.face f1 δ = X.face f1 γ1 := by
        have hff := X.face_face f1 f1 (Nat.le_refl 1) τ0
        have h2 : X.face g2 τ0 = γ1 := hτ0f g2 (by intro h; exact absurd (congrArg Fin.val h) (by decide))
        exact hff.symm.trans (congrArg (X.face f1) h2)
      -- Step 2: lift σ1 along p via Λ²₂ (d₁ = δ, d₀ = γ2)
      let fs1 : ∀ i : Fin 3, i ≠ g2 → X.obj 1 := fun i _ =>
        if i.val = 0 then γ2 else δ
      have hcompat1 : HornCompat X g2 fs1 := by
        intro i j hij hi hj
        have hj0 : j.val = 0 := by
          have h2 : j.val < 2 := j.isLt
          have hne : j.val + 1 ≠ 2 := fun h => hj (Fin.ext h)
          omega
        have hi0 : i.val = 0 := by omega
        have hi_eq : i = f0 := Fin.ext hi0
        have hj_eq : j = f0 := Fin.ext hj0
        subst hi_eq; subst hj_eq
        dsimp only [fs1, Fin.val_succ, Fin.val_castSucc]
        exact hδ0.trans hγ2.2.symm
      have hmatch1 : ∀ (i : Fin 3) (hi : i ≠ g2), p.map 1 (fs1 i hi) = T.face i σ1 := by
        intro i hi
        have hlt := i.isLt
        have hne : i.val ≠ 2 := fun h => hi (Fin.ext h)
        by_cases h0 : i.val = 0
        · have hi_eq : i = g0 := Fin.ext h0
          subst hi_eq
          dsimp only [fs1]
          exact hγ2.1.trans hσ1_0.symm
        · have h1 : i.val = 1 := by omega
          have hi_eq : i = g1 := Fin.ext h1
          subst hi_eq
          dsimp only [fs1]
          exact hδp
      obtain ⟨τ1, hτ1p, hτ1f⟩ := hp 1 g2 σ1 fs1 hcompat1 hmatch1
      let eY := X.face g2 τ1
      have heYp : f.map 1 eS = p.map 1 eY :=
        hσ1_2.symm.trans ((congrArg (T.face g2) hτ1p.symm).trans (p.map_face g2 τ1).symm)
      have heY1 : X.face f1 eY = X.face f1 γ1 := by
        have hff := X.face_face f1 f1 (Nat.le_refl 1) τ1
        have h1 : X.face g1 τ1 = δ := hτ1f g1 (by intro h; exact absurd (congrArg Fin.val h) (by decide))
        exact hff.trans ((congrArg (X.face f1) h1).trans hδ1)
      have heY0 : X.face f0 eY = X.face f1 γ2 := by
        have hff := X.face_face f0 f1 (Nat.zero_le 1) τ1
        have h0 : X.face g0 τ1 = γ2 := hτ1f g0 (by intro h; exact absurd (congrArg Fin.val h) (by decide))
        exact hff.trans (congrArg (X.face f1) h0)
      apply Quot.sound
      exact ⟨⟨(eS, eY), heYp⟩, Subtype.ext (Prod.ext heS1 heY1), Subtype.ext (Prod.ext heS0 heY0)⟩)
  refine ⟨inv, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with
    | _ w =>
    let wHo : HoPullbackObj f p :=
      ⟨w.val.1, w.val.2, T.degen ⟨0, Nat.zero_lt_succ 0⟩ (f.map 0 w.val.1),
        T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ _,
        (T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ _).trans w.property⟩
    let γ := Classical.choose (hlift wHo)
    have hγ := Classical.choose_spec (hlift wHo)
    apply Quot.sound
    refine ⟨⟨(S.degen ⟨0, Nat.zero_lt_succ 0⟩ w.val.1, γ),
      (f.map_degen ⟨0, Nat.zero_lt_succ 0⟩ w.val.1).trans hγ.1.symm⟩, ?_, ?_⟩
    · exact Subtype.ext (Prod.ext (S.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ w.val.1) rfl)
    · exact Subtype.ext (Prod.ext (S.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ w.val.1) hγ.2)
  · intro y
    induction y using Quot.ind with
    | _ w =>
    let γ := Classical.choose (hlift w)
    have hγ := Classical.choose_spec (hlift w)
    apply Quot.sound
    refine ⟨S.degen ⟨0, Nat.zero_lt_succ 0⟩ w.s, γ,
      T.degen ⟨0, Nat.zero_lt_succ 1⟩ w.edge, T.degen ⟨0, Nat.zero_lt_succ 1⟩ w.edge,
      S.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ w.s,
      S.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ w.s,
      rfl, hγ.2, ?_, ?_, ?_, ?_, rfl⟩
    · have hgt := T.face_degen_gt (n := 0) f1 ⟨0, Nat.zero_lt_succ 0⟩ (Nat.zero_lt_succ 0) w.edge
      exact hgt.trans (congrArg (T.degen ⟨0, Nat.zero_lt_succ 0⟩) w.src)
    · exact (T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 1⟩ w.edge).trans hγ.1.symm
    · have hgt := T.face_degen_gt (n := 0) f1 ⟨0, Nat.zero_lt_succ 0⟩ (Nat.zero_lt_succ 0) w.edge
      exact hgt.trans ((congrArg (T.degen ⟨0, Nat.zero_lt_succ 0⟩) w.src).trans
        (f.map_degen ⟨0, Nat.zero_lt_succ 0⟩ w.s).symm)
    · exact T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 1⟩ w.edge

/-! ### Part 5: Sharp Negative Counterexample -/

private lemma isFullyFaithful_cospanToCone : IsFullyFaithful cospanToCone := by
  intro x y
  constructor
  · intro f g hfg
    cases f <;> cases g <;> try rfl
  · intro h
    cases x <;> cases y <;> cases h
    · exact ⟨CospanHom.id CospanObj.c, rfl⟩
    · exact ⟨CospanHom.u, rfl⟩
    · exact ⟨CospanHom.v, rfl⟩
    · exact ⟨CospanHom.id CospanObj.a, rfl⟩
    · exact ⟨CospanHom.id CospanObj.b, rfl⟩

private lemma isKanComplex_indiscreteBool : IsKanComplex IndiscreteBool := by
  intro n k fs hcompat
  cases n with
  | zero =>
    let i0 : Fin 2 := if k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi0 : i0 ≠ k := by
      intro h; dsimp only [i0] at h
      split at h
      · have hv := congrArg Fin.val h; dsimp only at hv; omega
      · have hv := congrArg Fin.val h; dsimp only at hv; omega
    refine ⟨fun _ => fs i0 hi0 ⟨0, by omega⟩, fun i hi => funext fun u => ?_⟩
    have hu : u = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hii : i = i0 := by
      apply Fin.ext; dsimp only [i0]
      have h1 : i.val < 2 := i.isLt
      have h2 : k.val < 2 := k.isLt
      have hne : i.val ≠ k.val := fun h => hi (Fin.ext h)
      split <;> dsimp only <;> omega
    subst hu; subst hii; rfl
  | succ m =>
    let pickI : Fin (m + 3) → Fin (m + 3) := fun v =>
      if k.val ≠ 0 ∧ v.val ≠ 0 then ⟨0, by omega⟩
      else if k.val ≠ 1 ∧ v.val ≠ 1 then ⟨1, by omega⟩
      else ⟨2, by omega⟩
    have hpick_ne_k : ∀ v, pickI v ≠ k := by
      intro v h; dsimp only [pickI] at h
      split at h
      · have hv := congrArg Fin.val h; dsimp only at hv; omega
      · split at h
        · have hv := congrArg Fin.val h; dsimp only at hv; omega
        · have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hpick_ne_v : ∀ v, pickI v ≠ v := by
      intro v h; dsimp only [pickI] at h
      split at h
      · have hv := congrArg Fin.val h; dsimp only at hv; omega
      · split at h
        · have hv := congrArg Fin.val h; dsimp only at hv; omega
        · have hv := congrArg Fin.val h; dsimp only at hv; omega
    let preU : ∀ (i v : Fin (m + 3)), i ≠ v → Fin (m + 2) := fun i v _ =>
      if h : v.val < i.val then ⟨v.val, by omega⟩ else ⟨v.val - 1, by omega⟩
    have hcoface_preU : ∀ (i v : Fin (m + 3)) (h : i ≠ v), coface i (preU i v h) = v := by
      intro i v h
      apply Fin.ext
      dsimp only [coface, preU]
      have hne : i.val ≠ v.val := fun heq => h (Fin.ext heq)
      split <;> dsimp only <;> split <;> dsimp only <;> omega
    have hfs_cast : ∀ {x y : Fin (m + 3)} (hx : x ≠ k) (hy : y ≠ k), x = y → fs x hx = fs y hy :=
      fun _ _ h => by subst h; rfl
    have hfs_agree : ∀ (i j : Fin (m + 3)) (hi : i ≠ k) (hj : j ≠ k)
        (ui uj : Fin (m + 2)), coface i ui = coface j uj → fs i hi ui = fs j hj uj := by
      intro i j hi hj ui uj heq
      by_cases hij : i = j
      · subst hij
        have hui : ui = uj := by
          apply Fin.ext
          have hval := congrArg Fin.val heq
          dsimp only [coface] at hval
          split at hval <;> split at hval <;> dsimp only at hval <;> omega
        subst hui; rfl
      · have hord : ∀ (a b : Fin (m + 3)) (ha : a ≠ k) (hb : b ≠ k)
            (ua ub : Fin (m + 2)), a.val < b.val → coface a ua = coface b ub →
            fs a ha ua = fs b hb ub := by
          intro a b ha hb ua ub hab hco
          let a' : Fin (m + 2) := ⟨a.val, by omega⟩
          let b' : Fin (m + 2) := ⟨b.val - 1, by omega⟩
          have ha'_eq : a'.castSucc = a := Fin.ext rfl
          have hb'_eq : b'.succ = b := Fin.ext (by dsimp only [b', Fin.val_succ]; omega)
          have hle : a'.val ≤ b'.val := by dsimp only [a', b']; omega
          have hface := hcompat a' b' hle (ha'_eq.symm ▸ ha) (hb'_eq.symm ▸ hb)
          have hval := congrArg Fin.val hco
          dsimp only [coface] at hval
          have hub_ne : ub.val ≠ a.val := by
            by_cases h1 : ua.val < a.val <;> by_cases h2 : ub.val < b.val <;>
              simp only [h1, h2, ↓reduceIte] at hval <;> omega
          have ha_lt : a.val < m + 3 := a.isLt
          have hb_lt : b.val < m + 3 := b.isLt
          have hub_lt : ub.val < m + 2 := ub.isLt
          let w : Fin (m + 1) :=
            if h : ub.val < a.val then ⟨ub.val, by omega⟩ else ⟨ub.val - 1, by omega⟩
          have h1 : coface a' w = ub := by
            apply Fin.ext; dsimp only [coface, a', w]
            split <;> dsimp only <;> split <;> dsimp only <;> omega
          have h2 : coface b' w = ua := by
            apply Fin.ext; dsimp only [coface, b', w]
            split at hval <;> split at hval <;> dsimp only at hval <;>
              (split <;> dsimp only <;> split <;> dsimp only <;> omega)
          have hfun := congrFun hface w
          dsimp only [IndiscreteBool] at hfun
          rw [h1, h2] at hfun
          rw [hfs_cast (hb'_eq.symm ▸ hb) hb hb'_eq, hfs_cast (ha'_eq.symm ▸ ha) ha ha'_eq] at hfun
          exact hfun.symm
        by_cases hlt : i.val < j.val
        · exact hord i j hi hj ui uj hlt heq
        · have hgt : j.val < i.val := by
            have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
            omega
          exact (hord j i hj hi uj ui hgt heq.symm).symm
    refine ⟨fun v => fs (pickI v) (hpick_ne_k v) (preU (pickI v) v (hpick_ne_v v)),
      fun i hi => funext fun u => ?_⟩
    exact hfs_agree (pickI (coface i u)) i (hpick_ne_k _) hi
      (preU (pickI (coface i u)) (coface i u) (hpick_ne_v _)) u
      (hcoface_preU (pickI (coface i u)) (coface i u) (hpick_ne_v _))

private lemma isObjectwiseKan_counterX : IsObjectwiseKan CounterX := by
  intro obj
  cases obj with
  | c => exact isKanComplex_indiscreteBool
  | a => exact fun _ _ _ _ => ⟨PUnit.unit, fun _ _ => rfl⟩
  | b => exact fun _ _ _ _ => ⟨PUnit.unit, fun _ _ => rfl⟩

private lemma counterX_naive_empty (n : Nat)
    (η : (NaiveMapSpace (restrictPSh cospanToCone (yoneda ConeCat ConeObj.d)) CounterX).obj n) :
    False := by
  have hu := η.naturality CospanHom.u ConeHom.ad
  have hv := η.naturality CospanHom.v ConeHom.bd
  dsimp only [restrictPSh, yoneda, cospanToCone, ConeCat, levelPresheaf, CounterX] at hu hv
  have heq : (fun _ : Fin (n + 1) => false) = (fun _ : Fin (n + 1) => true) :=
    hu.trans hv.symm
  exact absurd (congrFun heq ⟨0, Nat.zero_lt_succ n⟩) (by decide)

private lemma counterX_hoPullback_contractible :
    ∃ p : HoPullbackPi0 (CounterX.res CospanHom.u) (CounterX.res CospanHom.v),
      ∀ q : HoPullbackPi0 (CounterX.res CospanHom.u) (CounterX.res CospanHom.v), q = p := by
  let e0 : IndiscreteBool.obj 1 := fun i => if i.val = 0 then false else true
  let p0 : HoPullbackObj (CounterX.res CospanHom.u) (CounterX.res CospanHom.v) :=
    ⟨PUnit.unit, PUnit.unit, e0,
      funext fun u => by
        have hu : u = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hu; rfl,
      funext fun u => by
        have hu : u = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hu; rfl⟩
  refine ⟨Quot.mk _ p0, fun q => ?_⟩
  induction q using Quot.ind with
  | _ w =>
  apply congrArg (Quot.mk _)
  cases w with
  | mk s x edge hsrc htgt =>
    cases s; cases x
    have hedge : edge = e0 := by
      funext i
      have hlt := i.isLt
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi]
        exact congrFun hsrc ⟨0, by omega⟩
      · have h1 : i.val = 1 := by omega
        have hi : i = ⟨1, by omega⟩ := Fin.ext h1
        rw [hi]
        exact congrFun htgt ⟨0, by omega⟩
    subst hedge
    rfl

end OMA_mo_175782

theorem OMA.solution : type_of% @OMA.S_mo_175782.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C X
    refine ⟨fun c => OMA_mo_175782.iso_naive_yoneda C X c, fun I ci => ?_⟩
    have hIso := OMA_mo_175782.iso_naive_coprodRep C X I ci
    exact ⟨hIso,
      fun hKan => OMA_mo_175782.isKanComplex_of_iso hIso
        (OMA_mo_175782.isKanComplex_prodSSet (fun i => hKan (ci i))),
      OMA_mo_175782.coprodRep_hoCone_bijection C X I ci⟩
  · intro C D k X d
    exact OMA_mo_175782.isSimplicialIso_refl ((rightKanSSet k X).obj d)
  · intro C D k hk X c0
    exact OMA_mo_175782.ff_essential_image C D k hk X c0
  · intro C c a b u v X
    have hIso := OMA_mo_175782.iso_naive_pushoutRep C u v X
    refine ⟨hIso, fun hKan hFib => ?_⟩
    exact ⟨OMA_mo_175782.isKanComplex_of_iso hIso
        (OMA_mo_175782.isKanComplex_pullback (X.res u) (X.res v) (hKan a) hFib),
      OMA_mo_175782.pullback_hoPullback_bijection (X.res u) (X.res v) hFib⟩
  · exact ⟨OMA_mo_175782.isFullyFaithful_cospanToCone,
      OMA_mo_175782.isObjectwiseKan_counterX,
      OMA_mo_175782.counterX_naive_empty,
      OMA_mo_175782.counterX_hoPullback_contractible⟩
