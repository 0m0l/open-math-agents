import OMAStatements.S_mo_309530

namespace OMA.S_mo_309530

/-! ## Section 1: Abelian Group & Direct Sum Helpers -/

private lemma ab_add_zero (A : AbGrp) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma ab_neg_add_cancel (A : AbGrp) (x : A.Carrier) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg]

private lemma ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_neg A.zero
  rw [A.zero_add] at h; exact h

private lemma ab_neg_add (A : AbGrp) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc y, A.add_comm y (A.neg x),
        A.add_assoc (A.neg x), A.add_neg, ab_add_zero, A.add_neg]
  have h2 := congrArg (fun t => A.add (A.neg (A.add x y)) t) h
  rw [← A.add_assoc, ab_neg_add_cancel, A.zero_add, ab_add_zero] at h2
  exact h2.symm

private lemma ab_add_left_cancel (A : AbGrp) {x y z : A.Carrier}
    (h : A.add x y = A.add x z) : y = z := by
  have h2 := congrArg (fun t => A.add (A.neg x) t) h
  rw [← A.add_assoc, ← A.add_assoc, ab_neg_add_cancel, A.zero_add, A.zero_add] at h2
  exact h2

private lemma ab_eq_of_sub_zero (A : AbGrp) {x y : A.Carrier}
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  have h2 := congrArg (fun t => A.add t y) h
  rw [A.add_assoc, ab_neg_add_cancel, ab_add_zero, A.zero_add] at h2
  exact h2

private lemma abHom_map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add (f.toFun A.zero) B.zero := by
    rw [← f.map_add, A.zero_add, ab_add_zero]
  exact ab_add_left_cancel B h

private lemma abHom_map_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h : B.add (f.toFun x) (f.toFun (A.neg x)) = B.add (f.toFun x) (B.neg (f.toFun x)) := by
    rw [← f.map_add, A.add_neg, abHom_map_zero, B.add_neg]
  exact ab_add_left_cancel B h

private lemma abDSEval_append {I : Type} (decI : DecidableEq I) (A : I → AbGrp)
    (L1 L2 : List (Sigma fun i : I => (A i).Carrier)) (j : I) :
    abDSEval decI A (L1 ++ L2) j = (A j).add (abDSEval decI A L1 j) (abDSEval decI A L2 j) := by
  induction L1 with
  | nil => dsimp only [List.nil_append, abDSEval]; exact ((A j).zero_add _).symm
  | cons hd tl ih =>
    rcases hd with ⟨i, x⟩
    dsimp only [List.cons_append, abDSEval]
    cases decI i j with
    | isTrue h => rw [ih, (A j).add_assoc]
    | isFalse _ => exact ih

private lemma abDSDesc_map_add {I : Type} (decI : DecidableEq I) {A : I → AbGrp} {B : AbGrp}
    (u : ∀ i : I, AbHom (A i) B) (x y : (abDirectSum decI A).Carrier) :
    abDSDesc decI u ((abDirectSum decI A).add x y) = B.add (abDSDesc decI u x) (abDSDesc decI u y) := by
  refine Quot.inductionOn x fun L1 => Quot.inductionOn y fun L2 => ?_
  change abDSDescRaw u (L1 ++ L2) = B.add (abDSDescRaw u L1) (abDSDescRaw u L2)
  induction L1 with
  | nil => dsimp only [List.nil_append, abDSDescRaw]; exact (B.zero_add _).symm
  | cons hd tl ih =>
    dsimp only [List.cons_append, abDSDescRaw]
    rw [ih, B.add_assoc]

private lemma abDSDesc_map_zero {I : Type} (decI : DecidableEq I) {A : I → AbGrp} {B : AbGrp}
    (u : ∀ i : I, AbHom (A i) B) :
    abDSDesc decI u (abDirectSum decI A).zero = B.zero := by
  change abDSDescRaw u [] = B.zero; rfl

private lemma abDSDesc_map_neg {I : Type} (decI : DecidableEq I) {A : I → AbGrp} {B : AbGrp}
    (u : ∀ i : I, AbHom (A i) B) (x : (abDirectSum decI A).Carrier) :
    abDSDesc decI u ((abDirectSum decI A).neg x) = B.neg (abDSDesc decI u x) := by
  let f : AbHom (abDirectSum decI A) B :=
    { toFun := abDSDesc decI u
      map_add := abDSDesc_map_add decI u }
  exact abHom_map_neg f x

private def abDSMap {I : Type} (decI : DecidableEq I) {A B : I → AbGrp}
    (f : ∀ i : I, AbHom (A i) (B i)) :
    AbHom (abDirectSum decI A) (abDirectSum decI B) :=
  let mapEntry : (Sigma fun i : I => (A i).Carrier) → (Sigma fun i : I => (B i).Carrier) :=
    fun p => ⟨p.1, (f p.1).toFun p.2⟩
  have heval : ∀ (L : List (Sigma fun i : I => (A i).Carrier)) (j : I),
      abDSEval decI B (L.map mapEntry) j = (f j).toFun (abDSEval decI A L j) := by
    intro L j
    induction L with
    | nil => exact (abHom_map_zero (f j)).symm
    | cons hd tl ih =>
      rcases hd with ⟨i, x⟩
      dsimp only [List.map, mapEntry, abDSEval]
      cases decI i j with
      | isTrue h => subst h; rw [ih, (f i).map_add]
      | isFalse _ => exact ih
  { toFun := Quot.lift (fun L => Quot.mk (abDSRel decI B) (L.map mapEntry))
      (fun L1 L2 hrel => Quot.sound fun j => by rw [heval, heval, hrel j])
    map_add := fun x y =>
      Quot.inductionOn x fun L1 => Quot.inductionOn y fun L2 =>
        Quot.sound fun j => by
          change abDSEval decI B ((L1 ++ L2).map mapEntry) j =
            abDSEval decI B (L1.map mapEntry ++ L2.map mapEntry) j
          rw [List.map_append] }

private lemma abDSMap_id {I : Type} (decI : DecidableEq I) (A : I → AbGrp)
    (x : (abDirectSum decI A).Carrier) :
    (abDSMap decI (fun i => { toFun := id, map_add := fun _ _ => rfl })).toFun x = x := by
  refine Quot.inductionOn x fun L => Quot.sound fun j => ?_
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    dsimp only [List.map, abDSEval]
    cases decI i j with
    | isTrue h => subst h; exact congrArg ((A i).add a) ih
    | isFalse _ => exact ih

private lemma abDSMap_comp {I : Type} (decI : DecidableEq I) {A B D : I → AbGrp}
    (g : ∀ i : I, AbHom (B i) (D i)) (f : ∀ i : I, AbHom (A i) (B i))
    (x : (abDirectSum decI A).Carrier) :
    (abDSMap decI g).toFun ((abDSMap decI f).toFun x) =
    (abDSMap decI (fun i => { toFun := fun a => (g i).toFun ((f i).toFun a)
                              map_add := fun a b => by rw [(f i).map_add, (g i).map_add] })).toFun x := by
  refine Quot.inductionOn x fun L => Quot.sound fun j => ?_
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    dsimp only [List.map, abDSEval]
    cases decI i j with
    | isTrue h => subst h; rw [ih]
    | isFalse _ => exact ih

private lemma abDSMap_congr {I : Type} (decI : DecidableEq I) {A B : I → AbGrp}
    (f g : ∀ i : I, AbHom (A i) (B i))
    (h : ∀ i a, (f i).toFun a = (g i).toFun a)
    (x : (abDirectSum decI A).Carrier) :
    (abDSMap decI f).toFun x = (abDSMap decI g).toFun x := by
  refine Quot.inductionOn x fun L => Quot.sound fun j => ?_
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    dsimp only [List.map, abDSEval]
    cases decI i j with
    | isTrue hij => subst hij; rw [h i a, ih]
    | isFalse _ => exact ih

private lemma abDSMap_add {I : Type} (decI : DecidableEq I) {A B : I → AbGrp}
    (f g : ∀ i : I, AbHom (A i) (B i)) (x : (abDirectSum decI A).Carrier) :
    (abDSMap decI (fun i =>
      { toFun := fun a => (B i).add ((f i).toFun a) ((g i).toFun a)
        map_add := fun a b => by
          rw [(f i).map_add, (g i).map_add, (B i).add_assoc, ← (B i).add_assoc ((f i).toFun b),
              (B i).add_comm ((f i).toFun b) ((g i).toFun a), (B i).add_assoc ((g i).toFun a),
              ← (B i).add_assoc] })).toFun x =
    (abDirectSum decI B).add ((abDSMap decI f).toFun x) ((abDSMap decI g).toFun x) := by
  refine Quot.inductionOn x fun L => Quot.sound fun j => ?_
  change abDSEval decI B (L.map _) j = abDSEval decI B (L.map _ ++ L.map _) j
  rw [abDSEval_append]
  induction L with
  | nil => dsimp only [List.map, abDSEval]; exact ((B j).zero_add _).symm
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    dsimp only [List.map, abDSEval]
    cases decI i j with
    | isTrue hij =>
      subst hij
      dsimp only at ih ⊢
      rw [ih, (B i).add_assoc, ← (B i).add_assoc ((g i).toFun a),
          (B i).add_comm ((g i).toFun a) _, (B i).add_assoc, ← (B i).add_assoc]
    | isFalse _ => exact ih

private lemma abDSMap_zero {I : Type} (decI : DecidableEq I) {A B : I → AbGrp}
    (x : (abDirectSum decI A).Carrier) :
    (abDSMap decI (fun i =>
      { toFun := fun _ => (B i).zero
        map_add := fun _ _ => ((B i).zero_add _).symm })).toFun x =
    (abDirectSum decI B).zero := by
  refine Quot.inductionOn x fun L => Quot.sound fun j => ?_
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    dsimp only [List.map, abDSEval]
    cases decI i j with
    | isTrue hij => subst hij; dsimp only; rw [(B i).zero_add]; exact ih
    | isFalse _ => exact ih

private lemma abDS_exact {I : Type} (decI : DecidableEq I) {A B D : I → AbGrp}
    (f : ∀ i : I, AbHom (A i) (B i)) (g : ∀ i : I, AbHom (B i) (D i))
    (hex : ∀ i (b : (B i).Carrier), (g i).toFun b = (D i).zero → ∃ a : (A i).Carrier, (f i).toFun a = b)
    (y : (abDirectSum decI B).Carrier)
    (hy : (abDSMap decI g).toFun y = (abDirectSum decI D).zero) :
    ∃ x : (abDirectSum decI A).Carrier, (abDSMap decI f).toFun x = y := by
  refine Quot.inductionOn y (fun L hy => ?_) hy
  -- Evaluate L at each key in K = listDedup (L.map Sigma.fst)
  have hrel : ∀ j : I, (g j).toFun (abDSEval decI B L j) = (D j).zero := by
    intro j
    -- Extract coordinate j from hy : Quot.mk (L.map ...) = Quot.mk []
    let hproj : AbHom (abDirectSum decI D) (D j) :=
      { toFun := abDSDesc decI (fun i =>
          match decI i j with
          | isTrue h => { toFun := fun d => h ▸ d, map_add := fun a b => by subst h; rfl }
          | isFalse _ => { toFun := fun _ => (D j).zero, map_add := fun _ _ => ((D j).zero_add _).symm })
        map_add := abDSDesc_map_add decI _ }
    have hval : abDSDescRaw (fun i =>
        match decI i j with
        | isTrue h => { toFun := fun d => h ▸ d, map_add := fun a b => by subst h; rfl }
        | isFalse _ => { toFun := fun _ => (D j).zero, map_add := fun _ _ => ((D j).zero_add _).symm })
        (L.map (fun p => ⟨p.1, (g p.1).toFun p.2⟩)) = (D j).zero :=
      congrArg hproj.toFun hy
    have hcomp : ∀ (M : List (Sigma fun i : I => (B i).Carrier)),
        abDSDescRaw (fun i =>
          match decI i j with
          | isTrue h => { toFun := fun d => h ▸ d, map_add := fun a b => by subst h; rfl }
          | isFalse _ => { toFun := fun _ => (D j).zero, map_add := fun _ _ => ((D j).zero_add _).symm })
          (M.map (fun p => ⟨p.1, (g p.1).toFun p.2⟩)) =
        (g j).toFun (abDSEval decI B M j) := by
      intro M; induction M with
      | nil => exact (abHom_map_zero (g j)).symm
      | cons hd tl ih =>
        rcases hd with ⟨i, b⟩
        dsimp only [List.map, abDSDescRaw, abDSEval]
        cases decI i j with
        | isTrue hij => subst hij; dsimp only; rw [ih, (g i).map_add]
        | isFalse _ => dsimp only; rw [(D j).zero_add, ih]
    rw [← hcomp L]; exact hval
  -- Now build the lifted list over keys K = listDedup decI (L.map Sigma.fst)
  have hlift : ∀ (K : List I), listNodupB decI K →
      ∃ M : List (Sigma fun i : I => (A i).Carrier),
        ∀ j : I, abDSEval decI B (M.map (fun p => ⟨p.1, (f p.1).toFun p.2⟩)) j =
          if listMemB decI j K = true then abDSEval decI B L j else (B j).zero := by
    intro K hnd
    induction K with
    | nil => exact ⟨[], fun _ => rfl⟩
    | cons k rest ih =>
      rcases ih hnd.2 with ⟨M, hM⟩
      rcases hex k (abDSEval decI B L k) (hrel k) with ⟨ak, hak⟩
      refine ⟨⟨k, ak⟩ :: M, fun j => ?_⟩
      dsimp only [List.map, abDSEval]
      cases decI k j with
      | isTrue hkj =>
        subst hkj
        rw [hak, hM k]
        have hnot : listMemB decI k rest = false := hnd.1
        rw [hnot]
        have hkk : listMemB decI k (k :: rest) = true := by
          dsimp only [listMemB]
          cases decI k k with
          | isTrue _ => rfl
          | isFalse hne => exact False.elim (hne rfl)
        rw [if_pos hkk]
        exact ab_add_zero (B k) _
      | isFalse hne =>
        have hjk : listMemB decI j (k :: rest) = listMemB decI j rest := by
          dsimp only [listMemB]
          cases decI j k with
          | isTrue h => exact False.elim (hne h.symm)
          | isFalse _ => rfl
        rw [hjk]; exact hM j
  have hdedup_mem : ∀ (a : I) (K : List I), listMemB decI a (listDedup decI K) = listMemB decI a K := by
    intro a K; induction K with
    | nil => rfl
    | cons b rest ih =>
      dsimp only [listDedup, listMemB]
      cases hb : listMemB decI b (listDedup decI rest) with
      | true =>
        cases decI a b with
        | isTrue hab => subst hab; exact hb
        | isFalse _ => exact ih
      | false =>
        dsimp only [listMemB]
        cases decI a b with
        | isTrue _ => rfl
        | isFalse _ => exact ih
  have hdedup_nodup : ∀ K : List I, listNodupB decI (listDedup decI K) := by
    intro K; induction K with
    | nil => trivial
    | cons b rest ih =>
      dsimp only [listDedup]
      cases hb : listMemB decI b (listDedup decI rest) with
      | true => exact ih
      | false => exact ⟨hb, ih⟩
  have heval_not_mem : ∀ (M : List (Sigma fun i : I => (B i).Carrier)) (j : I),
      listMemB decI j (M.map Sigma.fst) = false → abDSEval decI B M j = (B j).zero := by
    intro M j hj
    induction M with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨i, b⟩
      cases hji : decI j i with
      | isTrue h =>
        dsimp only [List.map, listMemB] at hj
        rw [hji] at hj; cases hj
      | isFalse hne =>
        dsimp only [List.map, listMemB] at hj
        rw [hji] at hj
        dsimp only [abDSEval]
        cases decI i j with
        | isTrue h => exact False.elim (hne h.symm)
        | isFalse _ => exact ih hj
  rcases hlift (listDedup decI (L.map Sigma.fst)) (hdedup_nodup _) with ⟨M, hM⟩
  refine ⟨Quot.mk (abDSRel decI A) M, Quot.sound fun j => ?_⟩
  rw [hM j, hdedup_mem]
  cases hmem : listMemB decI j (L.map Sigma.fst) with
  | true => rfl
  | false => exact (heval_not_mem L j hmem).symm

/-! ## Section 2: Part 1 — Compactness Closure Properties in `AddCatWithCoprod` -/

private lemma cat_comp_zero_left (C : AddCatWithCoprod) {X Y Z : C.Obj}
    (f : (C.Hom X Y).Carrier) : C.comp (C.Hom Y Z).zero f = (C.Hom X Z).zero := by
  let h : AbHom (C.Hom Y Z) (C.Hom X Z) :=
    { toFun := fun g => C.comp g f, map_add := fun g1 g2 => C.comp_add_left g1 g2 f }
  exact abHom_map_zero h

private lemma cat_comp_zero_right (C : AddCatWithCoprod) {X Y Z : C.Obj}
    (g : (C.Hom Y Z).Carrier) : C.comp g (C.Hom X Y).zero = (C.Hom X Z).zero := by
  let h : AbHom (C.Hom X Y) (C.Hom X Z) :=
    { toFun := fun f => C.comp g f, map_add := fun f1 f2 => C.comp_add_right g f1 f2 }
  exact abHom_map_zero h

private def precompHom (C : AddCatWithCoprod) {T' T Y : C.Obj} (g : (C.Hom T' T).Carrier) :
    AbHom (C.Hom T Y) (C.Hom T' Y) where
  toFun f := C.comp f g
  map_add f1 f2 := C.comp_add_left f1 f2 g

private lemma compactMap_nat (C : AddCatWithCoprod) {T' T : C.Obj} (g : (C.Hom T' T).Carrier)
    (I : Type) (decI : DecidableEq I) (X : I → C.Obj)
    (a : (abDirectSum decI (fun i => C.Hom T (X i))).Carrier) :
    C.comp (compactMap C T I decI X a) g =
    compactMap C T' I decI X ((abDSMap decI (fun i => precompHom C (Y := X i) g)).toFun a) := by
  refine Quot.inductionOn a fun L => ?_
  change C.comp (abDSDescRaw _ L) g = abDSDescRaw _ (L.map _)
  induction L with
  | nil => exact cat_comp_zero_left C g
  | cons hd tl ih =>
    rcases hd with ⟨i, f⟩
    dsimp only [List.map, abDSDescRaw]
    rw [C.comp_add_left, ← C.comp_assoc]
    exact congrArg ((C.Hom T' (C.coprod I decI X)).add _) ih

private lemma compact_zeroObj (C : AddCatWithCoprod) : IsCompact C C.zeroObj := by
  intro I decI X
  constructor
  · intro a b _
    have hsub : ∀ x : (abDirectSum decI (fun i => C.Hom C.zeroObj (X i))).Carrier,
        x = (abDirectSum decI (fun i => C.Hom C.zeroObj (X i))).zero := by
      intro x
      refine Quot.inductionOn x fun L => Quot.sound fun j => ?_
      exact C.zeroObj_hom (X j) _
    rw [hsub a, hsub b]
  · intro h
    refine ⟨(abDirectSum decI (fun i => C.Hom C.zeroObj (X i))).zero, ?_⟩
    exact (C.zeroObj_hom _ h).symm

private lemma compact_retract (C : AddCatWithCoprod) (T F : C.Obj)
    (hF : IsCompact C F) (hret : IsRetract C T F) : IsCompact C T := by
  rcases hret with ⟨i, r, hri⟩
  intro I decI X
  rcases hF I decI X with ⟨hinjF, hsurjF⟩
  let rStar := abDSMap decI (fun k => precompHom C (Y := X k) r)
  let iStar := abDSMap decI (fun k => precompHom C (Y := X k) i)
  have hir : ∀ a, iStar.toFun (rStar.toFun a) = a := by
    intro a
    rw [abDSMap_comp]
    have hc := abDSMap_congr decI
      (fun k => { toFun := fun f => (precompHom C (Y := X k) i).toFun ((precompHom C (Y := X k) r).toFun f)
                  map_add := fun f1 f2 => by rw [(precompHom C r).map_add, (precompHom C i).map_add] })
      (fun k => { toFun := id, map_add := fun _ _ => rfl })
      (fun k f => by dsimp only [precompHom, id]; rw [← C.comp_assoc, hri, C.comp_id]) a
    rw [hc, abDSMap_id]
  constructor
  · intro a b hab
    have h1 : compactMap C F I decI X (rStar.toFun a) = compactMap C F I decI X (rStar.toFun b) := by
      rw [← compactMap_nat, ← compactMap_nat, hab]
    have h2 := hinjF _ _ h1
    rw [← hir a, ← hir b, h2]
  · intro h
    rcases hsurjF (C.comp h r) with ⟨b, hb⟩
    refine ⟨iStar.toFun b, ?_⟩
    rw [← compactMap_nat, hb, ← C.comp_assoc, hri, C.comp_id]

private lemma compact_iso (C : AddCatWithCoprod) (X Y : C.Obj)
    (hX : IsCompact C X) (hiso : IsIso C X Y) : IsCompact C Y := by
  rcases hiso with ⟨f, g, _, hfg⟩
  exact compact_retract C Y X hX ⟨g, f, hfg⟩

private lemma compact_biproduct (C : AddCatWithCoprod) (A B S : C.Obj)
    (hbip : IsBiproduct C A B S) (hA : IsCompact C A) (hB : IsCompact C B) : IsCompact C S := by
  rcases hbip with ⟨iA, iB, pA, pB, _, _, _, _, hid⟩
  intro I decI X
  rcases hA I decI X with ⟨hinjA, hsurjA⟩
  rcases hB I decI X with ⟨hinjB, hsurjB⟩
  let iAStar := abDSMap decI (fun k => precompHom C (Y := X k) iA)
  let iBStar := abDSMap decI (fun k => precompHom C (Y := X k) iB)
  let pAStar := abDSMap decI (fun k => precompHom C (Y := X k) pA)
  let pBStar := abDSMap decI (fun k => precompHom C (Y := X k) pB)
  have hrecon : ∀ x : (abDirectSum decI (fun k => C.Hom S (X k))).Carrier,
      (abDirectSum decI (fun k => C.Hom S (X k))).add
        (pAStar.toFun (iAStar.toFun x)) (pBStar.toFun (iBStar.toFun x)) = x := by
    intro x
    dsimp only [pAStar, pBStar, iAStar, iBStar]
    rw [abDSMap_comp, abDSMap_comp, ← abDSMap_add]
    have hc := abDSMap_congr decI
      (fun k =>
        { toFun := fun f => (C.Hom S (X k)).add
            ((precompHom C (Y := X k) pA).toFun ((precompHom C (Y := X k) iA).toFun f))
            ((precompHom C (Y := X k) pB).toFun ((precompHom C (Y := X k) iB).toFun f))
          map_add := fun f1 f2 => by
            dsimp only [precompHom]
            rw [C.comp_add_left, C.comp_add_left, C.comp_add_left, C.comp_add_left,
                (C.Hom S (X k)).add_assoc, ← (C.Hom S (X k)).add_assoc (C.comp (C.comp f2 iA) pA),
                (C.Hom S (X k)).add_comm (C.comp (C.comp f2 iA) pA) (C.comp (C.comp f1 iB) pB),
                (C.Hom S (X k)).add_assoc (C.comp (C.comp f1 iB) pB), ← (C.Hom S (X k)).add_assoc] })
      (fun k => { toFun := id, map_add := fun _ _ => rfl })
      (fun k f => by
        dsimp only [id, precompHom]
        rw [← C.comp_assoc, ← C.comp_assoc, ← C.comp_add_right, hid, C.comp_id]) x
    rw [hc, abDSMap_id]
  constructor
  · intro a b hab
    have h1 : compactMap C A I decI X (iAStar.toFun a) = compactMap C A I decI X (iAStar.toFun b) := by
      rw [← compactMap_nat, ← compactMap_nat, hab]
    have h2 : compactMap C B I decI X (iBStar.toFun a) = compactMap C B I decI X (iBStar.toFun b) := by
      rw [← compactMap_nat, ← compactMap_nat, hab]
    rw [← hrecon a, ← hrecon b, hinjA _ _ h1, hinjB _ _ h2]
  · intro h
    rcases hsurjA (C.comp h iA) with ⟨a, ha⟩
    rcases hsurjB (C.comp h iB) with ⟨b, hb⟩
    refine ⟨(abDirectSum decI (fun k => C.Hom S (X k))).add (pAStar.toFun a) (pBStar.toFun b), ?_⟩
    unfold compactMap
    rw [abDSDesc_map_add]
    change (C.Hom S (C.coprod I decI X)).add (compactMap C S I decI X (pAStar.toFun a)) (compactMap C S I decI X (pBStar.toFun b)) = h
    rw [← compactMap_nat, ← compactMap_nat, ha, hb,
        ← C.comp_assoc, ← C.comp_assoc, ← C.comp_add_right, hid, C.comp_id]

private lemma part1 (C : AddCatWithCoprod) :
    IsCompact C C.zeroObj ∧
    (∀ X Y : C.Obj, IsCompact C X → IsIso C X Y → IsCompact C Y) ∧
    (∀ T F : C.Obj, IsCompact C F → IsRetract C T F → IsCompact C T) ∧
    (∀ A B S : C.Obj, IsBiproduct C A B S → IsCompact C A → IsCompact C B → IsCompact C S) :=
  ⟨compact_zeroObj C, compact_iso C, compact_retract C, compact_biproduct C⟩

/-! ## Section 3: Part 2 — Triangulated Cell Systems & Wall Finiteness Obstruction -/

private lemma shiftMap_inj (C : AddCatWithCoprod) (S : CellTriangulated C) {X Y : C.Obj}
    {f g : (C.Hom X Y).Carrier} (h : S.shiftMap f = S.shiftMap g) : f = g := by
  have h1 : C.comp (S.unshiftMap (S.shiftMap f)) (S.unit X) =
            C.comp (S.unshiftMap (S.shiftMap g)) (S.unit X) := by rw [h]
  rw [S.unit_nat, S.unit_nat] at h1
  have h2 := congrArg (fun t => C.comp (S.unitInv Y) t) h1
  rw [C.comp_assoc, C.comp_assoc, S.unit_inv, C.id_comp, C.id_comp] at h2
  exact h2

private lemma unshiftMap_inj (C : AddCatWithCoprod) (S : CellTriangulated C) {X Y : C.Obj}
    {f g : (C.Hom X Y).Carrier} (h : S.unshiftMap f = S.unshiftMap g) : f = g := by
  have h1 : C.comp (S.counit Y) (S.shiftMap (S.unshiftMap f)) =
            C.comp (S.counit Y) (S.shiftMap (S.unshiftMap g)) := by rw [h]
  rw [S.counit_nat, S.counit_nat] at h1
  have h2 := congrArg (fun t => C.comp t (S.counitInv X)) h1
  rw [← C.comp_assoc, ← C.comp_assoc, S.inv_counit, C.comp_id, C.comp_id] at h2
  exact h2

private lemma compact_shift (C : AddCatWithCoprod) (S : CellTriangulated C) (T : C.Obj)
    (hT : IsCompact C T) : IsCompact C (S.shift T) := by
  intro I decI X
  rcases hT I decI (fun i => S.unshift (X i)) with ⟨hinjT, hsurjT⟩
  rcases S.unshift_coprod_iso I decI X with ⟨e, eInv, heInv, he, hfac⟩
  let toU : ∀ Y : C.Obj, AbHom (C.Hom (S.shift T) Y) (C.Hom T (S.unshift Y)) := fun Y =>
    { toFun := fun f => C.comp (S.unshiftMap f) (S.unit T)
      map_add := fun f1 f2 => by rw [S.unshift_add, C.comp_add_left] }
  let fromU : ∀ Y : C.Obj, AbHom (C.Hom T (S.unshift Y)) (C.Hom (S.shift T) Y) := fun Y =>
    { toFun := fun g => C.comp (S.counit Y) (C.comp (S.shiftMap (C.comp g (S.unitInv T))) (S.counitInv (S.shift T)))
      map_add := fun g1 g2 => by rw [C.comp_add_left, S.shift_add, C.comp_add_left, C.comp_add_right] }
  have hfrom_to : ∀ Y f, (fromU Y).toFun ((toU Y).toFun f) = f := by
    intro Y f; dsimp only [toU, fromU]
    rw [← C.comp_assoc, S.inv_unit, C.comp_id, C.comp_assoc, S.counit_nat, ← C.comp_assoc, S.inv_counit, C.comp_id]
  have hto_from : ∀ Y g, (toU Y).toFun ((fromU Y).toFun g) = g := by
    intro Y g; dsimp only [toU, fromU]
    have hshift : S.shiftMap (C.comp (S.unshiftMap (C.comp (S.counit Y) (C.comp (S.shiftMap (C.comp g (S.unitInv T))) (S.counitInv (S.shift T))))) (S.unit T)) =
                  S.shiftMap g := by
      rw [S.shift_comp]
      have h1 : S.shiftMap (S.unshiftMap (C.comp (S.counit Y) (C.comp (S.shiftMap (C.comp g (S.unitInv T))) (S.counitInv (S.shift T))))) =
                C.comp (S.counitInv Y) (C.comp (C.comp (S.counit Y) (C.comp (S.shiftMap (C.comp g (S.unitInv T))) (S.counitInv (S.shift T)))) (S.counit (S.shift T))) := by
        have := congrArg (fun t => C.comp (S.counitInv Y) t) (S.counit_nat (C.comp (S.counit Y) (C.comp (S.shiftMap (C.comp g (S.unitInv T))) (S.counitInv (S.shift T)))))
        rw [C.comp_assoc, S.counit_inv, C.id_comp] at this
        exact this
      rw [h1]
      rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, S.counit_inv, C.id_comp,
          ← C.comp_assoc (S.shiftMap (C.comp g (S.unitInv T))),
          S.counit_inv, C.comp_id, ← S.shift_comp, ← C.comp_assoc, S.unit_inv, C.comp_id]
    exact shiftMap_inj C S hshift
  -- Naturality of toU with compactMap:
  let toUDS := abDSMap decI (fun i => toU (X i))
  let fromUDS := abDSMap decI (fun i => fromU (X i))
  have hDS_from_to : ∀ a, fromUDS.toFun (toUDS.toFun a) = a := by
    intro a; dsimp only [toUDS, fromUDS]; rw [abDSMap_comp]
    rw [abDSMap_congr decI _ (fun i => { toFun := id, map_add := fun _ _ => rfl }) (fun i f => hfrom_to (X i) f), abDSMap_id]
  have hnat : ∀ a, C.comp e (compactMap C T I decI (fun i => S.unshift (X i)) (toUDS.toFun a)) =
      (toU (C.coprod I decI X)).toFun (compactMap C (S.shift T) I decI X a) := by
    intro a
    refine Quot.inductionOn a fun L => ?_
    change C.comp e (abDSDescRaw _ (L.map _)) = C.comp (S.unshiftMap (abDSDescRaw _ L)) (S.unit T)
    induction L with
    | nil =>
      dsimp only [List.map, abDSDescRaw]
      have h0 : S.unshiftMap (C.Hom (S.shift T) (C.coprod I decI X)).zero = (C.Hom (S.unshift (S.shift T)) (S.unshift (C.coprod I decI X))).zero := by
        let h : AbHom (C.Hom (S.shift T) (C.coprod I decI X)) (C.Hom (S.unshift (S.shift T)) (S.unshift (C.coprod I decI X))) :=
          { toFun := S.unshiftMap, map_add := S.unshift_add }
        exact abHom_map_zero h
      rw [cat_comp_zero_right, h0, cat_comp_zero_left]
    | cons hd tl ih =>
      rcases hd with ⟨i, f⟩
      dsimp only [List.map, abDSDescRaw, toU]
      rw [C.comp_add_right, S.unshift_add, C.comp_add_left, ih, C.comp_assoc, C.comp_assoc, hfac i, ← S.unshift_comp]
  constructor
  · intro a b hab
    have h1 : compactMap C T I decI (fun i => S.unshift (X i)) (toUDS.toFun a) =
              compactMap C T I decI (fun i => S.unshift (X i)) (toUDS.toFun b) := by
      have h2 := congrArg (fun t => C.comp eInv t) (by rw [hnat a, hnat b, hab] :
        C.comp e (compactMap C T I decI (fun i => S.unshift (X i)) (toUDS.toFun a)) =
        C.comp e (compactMap C T I decI (fun i => S.unshift (X i)) (toUDS.toFun b)))
      rw [C.comp_assoc, C.comp_assoc, heInv, C.id_comp, C.id_comp] at h2
      exact h2
    have h2 := hinjT _ _ h1
    rw [← hDS_from_to a, ← hDS_from_to b, h2]
  · intro h
    rcases hsurjT (C.comp eInv ((toU (C.coprod I decI X)).toFun h)) with ⟨b, hb⟩
    refine ⟨fromUDS.toFun b, ?_⟩
    have hto_b : toUDS.toFun (fromUDS.toFun b) = b := by
      dsimp only [toUDS, fromUDS]; rw [abDSMap_comp]
      rw [abDSMap_congr decI _ (fun i => { toFun := id, map_add := fun _ _ => rfl }) (fun i g => hto_from (X i) g), abDSMap_id]
    have h1 := hnat (fromUDS.toFun b)
    rw [hto_b, hb, C.comp_assoc, he, C.id_comp] at h1
    have h2 := congrArg (fromU (C.coprod I decI X)).toFun h1
    rw [hfrom_to, hfrom_to] at h2
    exact h2.symm

private lemma compact_unshift (C : AddCatWithCoprod) (S : CellTriangulated C) (T : C.Obj)
    (hT : IsCompact C T) : IsCompact C (S.unshift T) := by
  intro I decI X
  rcases hT I decI (fun i => S.shift (X i)) with ⟨hinjT, hsurjT⟩
  rcases S.shift_coprod_iso I decI X with ⟨e, eInv, heInv, he, hfac⟩
  let toS : ∀ Y : C.Obj, AbHom (C.Hom (S.unshift T) Y) (C.Hom T (S.shift Y)) := fun Y =>
    { toFun := fun f => C.comp (S.shiftMap f) (S.counitInv T)
      map_add := fun f1 f2 => by rw [S.shift_add, C.comp_add_left] }
  let fromS : ∀ Y : C.Obj, AbHom (C.Hom T (S.shift Y)) (C.Hom (S.unshift T) Y) := fun Y =>
    { toFun := fun g => C.comp (S.unitInv Y) (C.comp (S.unshiftMap (C.comp g (S.counit T))) (S.unit (S.unshift T)))
      map_add := fun g1 g2 => by rw [C.comp_add_left, S.unshift_add, C.comp_add_left, C.comp_add_right] }
  have hfrom_to : ∀ Y f, (fromS Y).toFun ((toS Y).toFun f) = f := by
    intro Y f; dsimp only [toS, fromS]
    rw [← C.comp_assoc, S.counit_inv, C.comp_id, S.unit_nat, C.comp_assoc, S.unit_inv, C.id_comp]
  have hto_from : ∀ Y g, (toS Y).toFun ((fromS Y).toFun g) = g := by
    intro Y g; dsimp only [toS, fromS]
    have hunshift : S.unshiftMap (C.comp (S.shiftMap (C.comp (S.unitInv Y) (C.comp (S.unshiftMap (C.comp g (S.counit T))) (S.unit (S.unshift T))))) (S.counitInv T)) =
                    S.unshiftMap g := by
      rw [S.unshift_comp]
      have h1 : S.unshiftMap (S.shiftMap (C.comp (S.unitInv Y) (C.comp (S.unshiftMap (C.comp g (S.counit T))) (S.unit (S.unshift T))))) =
                C.comp (S.unit Y) (C.comp (C.comp (S.unitInv Y) (C.comp (S.unshiftMap (C.comp g (S.counit T))) (S.unit (S.unshift T)))) (S.unitInv (S.unshift T))) := by
        have := congrArg (fun t => C.comp t (S.unitInv (S.unshift T)))
          (S.unit_nat (C.comp (S.unitInv Y) (C.comp (S.unshiftMap (C.comp g (S.counit T))) (S.unit (S.unshift T)))))
        rw [← C.comp_assoc, S.inv_unit, C.comp_id, ← C.comp_assoc] at this
        exact this
      rw [h1]
      rw [C.comp_assoc, C.comp_assoc, S.inv_unit, C.id_comp,
          ← C.comp_assoc (S.unshiftMap (C.comp g (S.counit T))),
          S.inv_unit, C.comp_id, ← S.unshift_comp, ← C.comp_assoc, S.inv_counit, C.comp_id]
    exact unshiftMap_inj C S hunshift
  let toSDS := abDSMap decI (fun i => toS (X i))
  let fromSDS := abDSMap decI (fun i => fromS (X i))
  have hDS_from_to : ∀ a, fromSDS.toFun (toSDS.toFun a) = a := by
    intro a; dsimp only [toSDS, fromSDS]; rw [abDSMap_comp]
    rw [abDSMap_congr decI _ (fun i => { toFun := id, map_add := fun _ _ => rfl }) (fun i f => hfrom_to (X i) f), abDSMap_id]
  have hnat : ∀ a, C.comp e (compactMap C T I decI (fun i => S.shift (X i)) (toSDS.toFun a)) =
      (toS (C.coprod I decI X)).toFun (compactMap C (S.unshift T) I decI X a) := by
    intro a
    refine Quot.inductionOn a fun L => ?_
    change C.comp e (abDSDescRaw _ (L.map _)) = C.comp (S.shiftMap (abDSDescRaw _ L)) (S.counitInv T)
    induction L with
    | nil =>
      dsimp only [List.map, abDSDescRaw]
      have h0 : S.shiftMap (C.Hom (S.unshift T) (C.coprod I decI X)).zero = (C.Hom (S.shift (S.unshift T)) (S.shift (C.coprod I decI X))).zero := by
        let h : AbHom (C.Hom (S.unshift T) (C.coprod I decI X)) (C.Hom (S.shift (S.unshift T)) (S.shift (C.coprod I decI X))) :=
          { toFun := S.shiftMap, map_add := S.shift_add }
        exact abHom_map_zero h
      rw [cat_comp_zero_right, h0, cat_comp_zero_left]
    | cons hd tl ih =>
      rcases hd with ⟨i, f⟩
      dsimp only [List.map, abDSDescRaw, toS]
      rw [C.comp_add_right, S.shift_add, C.comp_add_left, ih, C.comp_assoc, C.comp_assoc, hfac i, ← S.shift_comp]
  constructor
  · intro a b hab
    have h1 : compactMap C T I decI (fun i => S.shift (X i)) (toSDS.toFun a) =
              compactMap C T I decI (fun i => S.shift (X i)) (toSDS.toFun b) := by
      have h2 := congrArg (fun t => C.comp eInv t) (by rw [hnat a, hnat b, hab] :
        C.comp e (compactMap C T I decI (fun i => S.shift (X i)) (toSDS.toFun a)) =
        C.comp e (compactMap C T I decI (fun i => S.shift (X i)) (toSDS.toFun b)))
      rw [C.comp_assoc, C.comp_assoc, heInv, C.id_comp, C.id_comp] at h2
      exact h2
    have h2 := hinjT _ _ h1
    rw [← hDS_from_to a, ← hDS_from_to b, h2]
  · intro h
    rcases hsurjT (C.comp eInv ((toS (C.coprod I decI X)).toFun h)) with ⟨b, hb⟩
    refine ⟨fromSDS.toFun b, ?_⟩
    have hto_b : toSDS.toFun (fromSDS.toFun b) = b := by
      dsimp only [toSDS, fromSDS]; rw [abDSMap_comp]
      rw [abDSMap_congr decI _ (fun i => { toFun := id, map_add := fun _ _ => rfl }) (fun i g => hto_from (X i) g), abDSMap_id]
    have h1 := hnat (fromSDS.toFun b)
    rw [hto_b, hb, C.comp_assoc, he, C.id_comp] at h1
    have h2 := congrArg (fromS (C.coprod I decI X)).toFun h1
    rw [hfrom_to, hfrom_to] at h2
    exact h2.symm

private lemma compact_tri (C : AddCatWithCoprod) (S : CellTriangulated C) {A B D : C.Obj}
    (htri : S.Tri A B D) (hA : IsCompact C A) (hD : IsCompact C D) : IsCompact C B := by
  have hSA : IsCompact C (S.shift A) := compact_shift C S A hA
  have hUD : IsCompact C (S.unshift D) := compact_unshift C S D hD
  rcases S.tri_exact htri with ⟨u, v, w, vPrev, wPrev, uNext, _, hex2, hex3, hex4, _⟩
  intro I decI X
  rcases hA I decI X with ⟨hinjA, hsurjA⟩
  rcases hD I decI X with ⟨hinjD, hsurjD⟩
  rcases hSA I decI X with ⟨_, hsurjSA⟩
  rcases hUD I decI X with ⟨hinjUD, _⟩
  let uStar := abDSMap decI (fun i => precompHom C (Y := X i) u)
  let vStar := abDSMap decI (fun i => precompHom C (Y := X i) v)
  let wStar := abDSMap decI (fun i => precompHom C (Y := X i) w)
  let wPrevStar := abDSMap decI (fun i => precompHom C (Y := X i) wPrev)
  constructor
  · -- Injectivity: reduce to ker = 0
    intro x1 x2 hx
    let d := (abDirectSum decI (fun i => C.Hom B (X i))).add x1 ((abDirectSum decI (fun i => C.Hom B (X i))).neg x2)
    have hd0 : compactMap C B I decI X d = (C.Hom B (C.coprod I decI X)).zero := by
      dsimp only [d]; unfold compactMap
      rw [abDSDesc_map_add, abDSDesc_map_neg]
      change (C.Hom B (C.coprod I decI X)).add (compactMap C B I decI X x1)
        ((C.Hom B (C.coprod I decI X)).neg (compactMap C B I decI X x2)) = _
      rw [hx, (C.Hom B (C.coprod I decI X)).add_neg]
    have hu0 : uStar.toFun d = (abDirectSum decI (fun i => C.Hom A (X i))).zero := by
      apply hinjA
      rw [← compactMap_nat, hd0, cat_comp_zero_left]
      exact (abDSDesc_map_zero decI _).symm
    rcases abDS_exact decI (fun i => precompHom C (Y := X i) v) (fun i => precompHom C (Y := X i) u)
        (fun i f hf => (hex3 (X i) f).mp hf) d hu0 with ⟨y, hy⟩
    have hvy : C.comp (compactMap C D I decI X y) v = (C.Hom B (C.coprod I decI X)).zero := by
      rw [compactMap_nat, hy, hd0]
    rcases (hex2 (C.coprod I decI X) (compactMap C D I decI X y)).mp hvy with ⟨g, hg⟩
    rcases hsurjSA g with ⟨z, hz⟩
    have hyw : y = wStar.toFun z := by
      apply hinjD
      rw [← compactMap_nat, hz, hg]
    have hd_zero : d = (abDirectSum decI (fun i => C.Hom B (X i))).zero := by
      rw [← hy, hyw]
      dsimp only [vStar, wStar]; rw [abDSMap_comp]
      rw [abDSMap_congr decI _ (fun i => { toFun := fun _ => (C.Hom B (X i)).zero, map_add := fun _ _ => ((C.Hom B (X i)).zero_add _).symm })
          (fun i f => by dsimp only [precompHom]; exact (hex2 (X i) (C.comp f w)).mpr ⟨f, rfl⟩)]
      exact abDSMap_zero decI z
    exact ab_eq_of_sub_zero (abDirectSum decI (fun i => C.Hom B (X i))) hd_zero
  · -- Surjectivity
    intro f
    rcases hsurjA (C.comp f u) with ⟨a, ha⟩
    have hwa : wPrevStar.toFun a = (abDirectSum decI (fun i => C.Hom (S.unshift D) (X i))).zero := by
      apply hinjUD
      rw [← compactMap_nat, ha]
      have h0 : C.comp (C.comp f u) wPrev = (C.Hom (S.unshift D) (C.coprod I decI X)).zero :=
        (hex4 (C.coprod I decI X) (C.comp f u)).mpr ⟨f, rfl⟩
      rw [h0]
      exact (abDSDesc_map_zero decI _).symm
    rcases abDS_exact decI (fun i => precompHom C (Y := X i) u) (fun i => precompHom C (Y := X i) wPrev)
        (fun i g hg => (hex4 (X i) g).mp hg) a hwa with ⟨b, hb⟩
    let r := (C.Hom B (C.coprod I decI X)).add f ((C.Hom B (C.coprod I decI X)).neg (compactMap C B I decI X b))
    have hru : C.comp r u = (C.Hom A (C.coprod I decI X)).zero := by
      dsimp only [r]
      have hneg : C.comp ((C.Hom B (C.coprod I decI X)).neg (compactMap C B I decI X b)) u =
                  (C.Hom A (C.coprod I decI X)).neg (C.comp (compactMap C B I decI X b) u) :=
        abHom_map_neg (precompHom C u) (compactMap C B I decI X b)
      rw [C.comp_add_left, hneg, compactMap_nat, hb, ha, (C.Hom A (C.coprod I decI X)).add_neg]
    rcases (hex3 (C.coprod I decI X) r).mp hru with ⟨g, hg⟩
    rcases hsurjD g with ⟨d, hd⟩
    refine ⟨(abDirectSum decI (fun i => C.Hom B (X i))).add b (vStar.toFun d), ?_⟩
    unfold compactMap; rw [abDSDesc_map_add]
    change (C.Hom B (C.coprod I decI X)).add (compactMap C B I decI X b) (compactMap C B I decI X (vStar.toFun d)) = f
    rw [← compactMap_nat, hd, hg]
    dsimp only [r]
    rw [(C.Hom B (C.coprod I decI X)).add_comm (compactMap C B I decI X b),
        (C.Hom B (C.coprod I decI X)).add_assoc, ab_neg_add_cancel, ab_add_zero]

private lemma finiteCell_compact (C : AddCatWithCoprod) (S : CellTriangulated C) (Gen : C.Obj → Prop)
    (hGen : ∀ G, Gen G → IsCompact C G) :
    ∀ X, IsFiniteCell S Gen X → IsCompact C X := by
  intro X hX
  induction hX with
  | gen h => exact hGen _ h
  | zero => exact compact_zeroObj C
  | iso _ hiso ih => exact compact_iso C _ _ ih hiso
  | shift _ ih => exact compact_shift C S _ ih
  | unshift _ ih => exact compact_unshift C S _ ih
  | ext htri _ _ ihA ihD => exact compact_tri C S htri ihA ihD

private lemma part2 (C : AddCatWithCoprod) (S : CellTriangulated C) (Gen : C.Obj → Prop) :
    ((∀ G : C.Obj, Gen G → IsCompact C G) →
      (∀ X : C.Obj, IsFiniteCell S Gen X → IsCompact C X) ∧
      (∀ T : C.Obj, IsThick S Gen T → IsCompact C T)) ∧
    (∀ (A : AbGrp) (w : C.Obj → A.Carrier),
      (∀ G : C.Obj, Gen G → w G = A.zero) →
      w C.zeroObj = A.zero →
      (∀ X Y : C.Obj, IsIso C X Y → w X = w Y) →
      (∀ X : C.Obj, w (S.shift X) = A.neg (w X)) →
      (∀ X : C.Obj, w (S.unshift X) = A.neg (w X)) →
      (∀ X Y Z : C.Obj, S.Tri X Y Z → w Y = A.add (w X) (w Z)) →
      (∀ X : C.Obj, IsFiniteCell S Gen X → w X = A.zero) ∧
      (∀ T : C.Obj, (∀ G : C.Obj, Gen G → IsCompact C G) →
        IsThick S Gen T → w T ≠ A.zero →
        IsCompact C T ∧ ¬ IsFiniteCell S Gen T)) := by
  constructor
  · intro hGen
    have hfin := finiteCell_compact C S Gen hGen
    refine ⟨hfin, fun T hT => ?_⟩
    rcases hT with ⟨F, hF, hret⟩
    exact compact_retract C T F (hfin F hF) hret
  · intro A w hwGen hw0 hwIso hwShift hwUnshift hwTri
    have hwFin : ∀ X, IsFiniteCell S Gen X → w X = A.zero := by
      intro X hX
      induction hX with
      | gen h => exact hwGen _ h
      | zero => exact hw0
      | iso _ hiso ih => rw [← hwIso _ _ hiso, ih]
      | shift _ ih => rw [hwShift, ih, ab_neg_zero]
      | unshift _ ih => rw [hwUnshift, ih, ab_neg_zero]
      | ext htri _ _ ihA ihD => rw [hwTri _ _ _ htri, ihA, ihD, A.zero_add]
    refine ⟨hwFin, fun T hGen hThick hwT => ?_⟩
    rcases hThick with ⟨F, hF, hret⟩
    exact ⟨compact_retract C T F (finiteCell_compact C S Gen hGen F hF) hret,
           fun hfinT => hwT (hwFin T hfinT)⟩

/-! ## Section 4: Part 3 — Walking Idempotent Category `C = B{1, e}` -/

private def abZSmul (A : AbGrp) (n : Int) (x : A.Carrier) : A.Carrier :=
  match n with
  | Int.ofNat k => Nat.rec A.zero (fun _ acc => A.add x acc) k
  | Int.negSucc k => A.neg (Nat.rec A.zero (fun _ acc => A.add x acc) (k + 1))

private lemma abZSmul_zero (A : AbGrp) (x : A.Carrier) : abZSmul A 0 x = A.zero := rfl

private lemma abZSmul_one (A : AbGrp) (x : A.Carrier) : abZSmul A 1 x = x := ab_add_zero A x

private lemma abZSmul_nat_add (A : AbGrp) (m n : Nat) (x : A.Carrier) :
    Nat.rec A.zero (fun _ acc => A.add x acc) (m + n) =
    A.add (Nat.rec A.zero (fun _ acc => A.add x acc) m) (Nat.rec A.zero (fun _ acc => A.add x acc) n) := by
  induction m with
  | zero => simp only [Nat.zero_add]; exact (A.zero_add _).symm
  | succ m ih =>
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h]; dsimp only; rw [ih, A.add_assoc]

private lemma abZSmul_add (A : AbGrp) (a b : Int) (x : A.Carrier) :
    abZSmul A (a + b) x = A.add (abZSmul A a x) (abZSmul A b x) := by
  have hnat : ∀ (m : Nat),
      abZSmul A (Int.ofNat m) x = Nat.rec A.zero (fun _ acc => A.add x acc) m := fun _ => rfl
  have hneg : ∀ (n : Int), abZSmul A (-n) x = A.neg (abZSmul A n x) := by
    intro n; cases n with
    | ofNat k =>
      cases k with
      | zero => exact (ab_neg_zero A).symm
      | succ k => rfl
    | negSucc k =>
      change abZSmul A (Int.ofNat (k + 1)) x = A.neg (A.neg (abZSmul A (Int.ofNat (k + 1)) x))
      have hnn : ∀ y : A.Carrier, A.neg (A.neg y) = y := fun y => by
        have h : A.add (A.neg y) (A.neg (A.neg y)) = A.add (A.neg y) y := by
          rw [A.add_neg, ab_neg_add_cancel]
        exact ab_add_left_cancel A h
      exact (hnn _).symm
  have hsub : ∀ (m n : Nat),
      abZSmul A (Int.ofNat m - Int.ofNat n) x =
      A.add (abZSmul A (Int.ofNat m) x) (A.neg (abZSmul A (Int.ofNat n) x)) := by
    intro m n
    by_cases h : n ≤ m
    · have hm : m = (m - n) + n := by omega
      have hdiff : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
      change abZSmul A ((m : Int) - (n : Int)) x = _
      rw [hdiff]
      have h1 : abZSmul A (Int.ofNat m) x = A.add (abZSmul A (Int.ofNat (m - n)) x) (abZSmul A (Int.ofNat n) x) := by
        conv => lhs; rw [hm]
        exact abZSmul_nat_add A (m - n) n x
      change abZSmul A (Int.ofNat (m - n)) x = _
      rw [h1, A.add_assoc, A.add_neg, ab_add_zero]
    · have hn : n = (n - m) + m := by omega
      have hdiff : (m : Int) - (n : Int) = - ((n - m : Nat) : Int) := by omega
      change abZSmul A ((m : Int) - (n : Int)) x = _
      rw [hdiff, hneg]
      have h1 : abZSmul A (Int.ofNat n) x = A.add (abZSmul A (Int.ofNat (n - m)) x) (abZSmul A (Int.ofNat m) x) := by
        conv => lhs; rw [hn]
        exact abZSmul_nat_add A (n - m) m x
      change A.neg (abZSmul A (Int.ofNat (n - m)) x) = _
      rw [h1, ab_neg_add, A.add_comm (A.neg (abZSmul A (Int.ofNat (n - m)) x)), ← A.add_assoc, A.add_neg, A.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact abZSmul_nat_add A m n x
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := by
        change (m : Int) + (-(n + 1 : Int)) = (m : Int) - (n + 1 : Int); omega
      rw [h, hsub m (n + 1)]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by
        change (-(m + 1 : Int)) + (n : Int) = (n : Int) - (m + 1 : Int); omega
      rw [h, hsub n (m + 1), A.add_comm]; rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = - Int.ofNat ((m + 1) + (n + 1)) := by
        change (-(m + 1 : Int)) + (-(n + 1 : Int)) = -(((m + 1) + (n + 1) : Nat) : Int); omega
      rw [h, hneg]
      change A.neg (Nat.rec A.zero (fun _ acc => A.add x acc) ((m + 1) + (n + 1))) = _
      rw [abZSmul_nat_add, ab_neg_add]; rfl

private lemma abHom_map_zsmul {A B : AbGrp} (f : AbHom A B) (n : Int) (x : A.Carrier) :
    f.toFun (abZSmul A n x) = abZSmul B n (f.toFun x) := by
  have hnat : ∀ k : Nat,
      f.toFun (Nat.rec A.zero (fun _ acc => A.add x acc) k) =
      Nat.rec B.zero (fun _ acc => B.add (f.toFun x) acc) k := by
    intro k; induction k with
    | zero => exact abHom_map_zero f
    | succ k ih => dsimp only; rw [f.map_add, ih]
  cases n with
  | ofNat k => exact hnat k
  | negSucc k => dsimp only [abZSmul]; rw [abHom_map_neg, hnat (k + 1)]

private lemma idemFree_hom_ext {M : IdemMod} (f g : IdemHom idemFree M)
    (h : f.toFun (1, 1) = g.toFun (1, 1)) : f = g := by
  cases f with | mk ff fadd fidem =>
  cases g with | mk gf gadd gidem =>
  dsimp only at h
  congr 1; funext ⟨a, b⟩
  have h10 : ff (1, 0) = gf (1, 0) := by
    have h1 := fidem (1, 1); have h2 := gidem (1, 1)
    dsimp only [idemFree] at h1 h2
    rw [h1, h2, h]
  have h01 : ff (0, 1) = gf (0, 1) := by
    have hsum : M.ab.add (ff (1, 0)) (ff (0, 1)) = M.ab.add (gf (1, 0)) (gf (0, 1)) := by
      have h1 := fadd (1, 0) (0, 1); have h2 := gadd (1, 0) (0, 1)
      dsimp only [idemFree] at h1 h2
      rw [← h1, ← h2]; exact h
    rw [h10] at hsum; exact ab_add_left_cancel M.ab hsum
  have hpair : (a, b) = idemFree.ab.add (abZSmul idemFree.ab a (1, 0)) (abZSmul idemFree.ab b (0, 1)) := by
    have hz1 : ∀ n : Int, abZSmul idemFree.ab n (1, 0) = (n, 0) := by
      intro n
      have hnat : ∀ k : Nat, abZSmul idemFree.ab (Int.ofNat k) (1, 0) = ((k : Int), 0) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          change idemFree.ab.add (1, 0) (abZSmul idemFree.ab (Int.ofNat k) (1, 0)) = _
          rw [ih]; apply Prod.ext <;> dsimp only [idemFree] <;> omega
      cases n with
      | ofNat k => exact hnat k
      | negSucc k =>
        change idemFree.ab.neg (abZSmul idemFree.ab (Int.ofNat (k + 1)) (1, 0)) = (Int.negSucc k, 0)
        rw [hnat (k + 1)]; apply Prod.ext <;> dsimp only [idemFree] <;> omega
    have hz2 : ∀ n : Int, abZSmul idemFree.ab n (0, 1) = (0, n) := by
      intro n
      have hnat : ∀ k : Nat, abZSmul idemFree.ab (Int.ofNat k) (0, 1) = (0, (k : Int)) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          change idemFree.ab.add (0, 1) (abZSmul idemFree.ab (Int.ofNat k) (0, 1)) = _
          rw [ih]; apply Prod.ext <;> dsimp only [idemFree] <;> omega
      cases n with
      | ofNat k => exact hnat k
      | negSucc k =>
        change idemFree.ab.neg (abZSmul idemFree.ab (Int.ofNat (k + 1)) (0, 1)) = (0, Int.negSucc k)
        rw [hnat (k + 1)]; apply Prod.ext <;> dsimp only [idemFree] <;> omega
    rw [hz1, hz2]; apply Prod.ext <;> dsimp only [idemFree] <;> omega
  let fh : AbHom idemFree.ab M.ab := { toFun := ff, map_add := fadd }
  let gh : AbHom idemFree.ab M.ab := { toFun := gf, map_add := gadd }
  have hfe : ff (a, b) = M.ab.add (abZSmul M.ab a (ff (1, 0))) (abZSmul M.ab b (ff (0, 1))) := by
    have h1 : ff (a, b) = ff (idemFree.ab.add (abZSmul idemFree.ab a (1, 0)) (abZSmul idemFree.ab b (0, 1))) :=
      congrArg ff hpair
    rw [h1]
    have h2 := fadd (abZSmul idemFree.ab a (1, 0)) (abZSmul idemFree.ab b (0, 1))
    rw [h2]
    change M.ab.add (fh.toFun (abZSmul idemFree.ab a (1, 0))) (fh.toFun (abZSmul idemFree.ab b (0, 1))) = _
    rw [abHom_map_zsmul fh a (1, 0), abHom_map_zsmul fh b (0, 1)]
  have hge : gf (a, b) = M.ab.add (abZSmul M.ab a (gf (1, 0))) (abZSmul M.ab b (gf (0, 1))) := by
    have h1 : gf (a, b) = gf (idemFree.ab.add (abZSmul idemFree.ab a (1, 0)) (abZSmul idemFree.ab b (0, 1))) :=
      congrArg gf hpair
    rw [h1]
    have h2 := gadd (abZSmul idemFree.ab a (1, 0)) (abZSmul idemFree.ab b (0, 1))
    rw [h2]
    change M.ab.add (gh.toFun (abZSmul idemFree.ab a (1, 0))) (gh.toFun (abZSmul idemFree.ab b (0, 1))) = _
    rw [abHom_map_zsmul gh a (1, 0), abHom_map_zsmul gh b (0, 1)]
  rw [hfe, hge, h10, h01]

private def idemFreeHomOf (M : IdemMod) (m : M.ab.Carrier) : IdemHom idemFree M where
  toFun p := M.ab.add (abZSmul M.ab p.1 (M.idem m)) (abZSmul M.ab p.2 (M.ab.add m (M.ab.neg (M.idem m))))
  map_add p q := by
    dsimp only [idemFree]
    rw [abZSmul_add, abZSmul_add, M.ab.add_assoc, ← M.ab.add_assoc (abZSmul M.ab q.1 (M.idem m)),
        M.ab.add_comm (abZSmul M.ab q.1 (M.idem m)), M.ab.add_assoc, ← M.ab.add_assoc]
  map_idem p := by
    dsimp only [idemFree]
    rw [abZSmul_zero, ab_add_zero, M.idem_add]
    let idemH : AbHom M.ab M.ab := { toFun := M.idem, map_add := M.idem_add }
    change _ = M.ab.add (idemH.toFun (abZSmul M.ab p.1 (M.idem m))) (idemH.toFun (abZSmul M.ab p.2 (M.ab.add m (M.ab.neg (M.idem m)))))
    rw [abHom_map_zsmul idemH, abHom_map_zsmul idemH]
    dsimp only [idemH]
    rw [M.idem_idem, M.idem_add]
    have hneg : M.idem (M.ab.neg (M.idem m)) = M.ab.neg (M.idem m) := by
      have := abHom_map_neg idemH (M.idem m); dsimp only [idemH] at this; rw [M.idem_idem] at this; exact this
    rw [hneg, M.ab.add_neg]
    have h0 : abZSmul M.ab p.2 M.ab.zero = M.ab.zero := by
      let zH : AbHom idemSummand.ab M.ab := { toFun := fun _ => M.ab.zero, map_add := fun _ _ => (M.ab.zero_add _).symm }
      have hnat : ∀ k : Nat, Nat.rec M.ab.zero (fun _ acc => M.ab.add M.ab.zero acc) k = M.ab.zero := by
        intro k; induction k with | zero => rfl | succ k ih => dsimp only; rw [M.ab.zero_add, ih]
      cases p.2 with
      | ofNat k => exact hnat k
      | negSucc k =>
        change M.ab.neg (Nat.rec M.ab.zero (fun _ acc => M.ab.add M.ab.zero acc) (k + 1)) = M.ab.zero
        rw [hnat (k + 1), ab_neg_zero]
    rw [h0, ab_add_zero]

private lemma idemFreeHomOf_eval (M : IdemMod) (m : M.ab.Carrier) :
    (idemFreeHomOf M m).toFun (1, 1) = m := by
  dsimp only [idemFreeHomOf]
  rw [abZSmul_one, abZSmul_one, M.ab.add_comm (M.idem m), M.ab.add_assoc, ab_neg_add_cancel, ab_add_zero]

private lemma compact_idemFree : IsCompact idemCat idemFree := by
  intro I decI X
  -- Evaluate at (1, 1) gives an isomorphism abDirectSum (IdemHom idemFree (X i)) ≃ (idemCat.coprod I decI X).ab.Carrier
  let ev : ∀ i : I, AbHom (idemCat.Hom idemFree (X i)) (X i).ab := fun i =>
    { toFun := fun f => f.toFun (1, 1), map_add := fun _ _ => rfl }
  let mk : ∀ i : I, AbHom (X i).ab (idemCat.Hom idemFree (X i)) := fun i =>
    { toFun := fun x => idemFreeHomOf (X i) x
      map_add := fun x y => idemFree_hom_ext _ _ (by
        change (idemFreeHomOf (X i) ((X i).ab.add x y)).toFun (1, 1) =
          (X i).ab.add ((idemFreeHomOf (X i) x).toFun (1, 1)) ((idemFreeHomOf (X i) y).toFun (1, 1))
        rw [idemFreeHomOf_eval (X i) ((X i).ab.add x y), idemFreeHomOf_eval (X i) x, idemFreeHomOf_eval (X i) y]) }
  have hcomp_ev : ∀ a : (abDirectSum decI (fun i => idemCat.Hom idemFree (X i))).Carrier,
      IdemHom.toFun (compactMap idemCat idemFree I decI X a) (1, 1) = (abDSMap decI ev).toFun a := by
    intro a
    refine Quot.inductionOn a fun L => ?_
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨i, f⟩
      change (abDirectSum decI (fun k => (X k).ab)).add (abDSIncl decI (fun k => (X k).ab) i (IdemHom.toFun f (1, 1)))
        (IdemHom.toFun (compactMap idemCat idemFree I decI X (Quot.mk _ tl)) (1, 1)) =
        Quot.mk _ (⟨i, IdemHom.toFun f (1, 1)⟩ :: tl.map _)
      rw [ih]; rfl
  constructor
  · intro a b hab
    have h1 : (abDSMap decI ev).toFun a = (abDSMap decI ev).toFun b := by
      rw [← hcomp_ev a, ← hcomp_ev b, hab]
    have hmk_ev : ∀ x, (abDSMap decI mk).toFun ((abDSMap decI ev).toFun x) = x := by
      intro x; rw [abDSMap_comp]
      rw [abDSMap_congr decI _ (fun i => { toFun := id, map_add := fun _ _ => rfl })
          (fun i f => idemFree_hom_ext _ _ (idemFreeHomOf_eval (X i) (IdemHom.toFun f (1, 1)))), abDSMap_id]
    rw [← hmk_ev a, ← hmk_ev b, h1]
  · intro h
    refine ⟨(abDSMap decI mk).toFun (IdemHom.toFun h (1, 1)), ?_⟩
    apply idemFree_hom_ext
    rw [hcomp_ev]
    exact (abDSMap_comp decI ev mk (IdemHom.toFun h (1, 1))).trans
      ((abDSMap_congr decI _ (fun i => { toFun := id, map_add := fun _ _ => rfl })
        (fun i x => idemFreeHomOf_eval (X i) x) (IdemHom.toFun h (1, 1))).trans
        (abDSMap_id decI _ _))

private lemma biproduct_idemFree : IsBiproduct idemCat idemSummand idemComp idemFree := by
  refine ⟨{ toFun := fun n => (n, 0), map_add := fun _ _ => rfl, map_idem := fun _ => rfl },
          { toFun := fun n => (0, n), map_add := fun _ _ => rfl, map_idem := fun _ => rfl },
          { toFun := fun p => p.1, map_add := fun _ _ => rfl, map_idem := fun _ => rfl },
          { toFun := fun p => p.2, map_add := fun _ _ => rfl, map_idem := fun _ => rfl },
          rfl, rfl, rfl, rfl, ?_⟩
  change IdemHom.mk _ _ _ = IdemHom.mk _ _ _
  congr 1; funext ⟨a, b⟩
  dsimp only [idemCat, idemHomGrp, idemFree]
  apply Prod.ext <;> omega

private lemma retract_idemSummand : IsRetract idemCat idemSummand idemFree := by
  rcases biproduct_idemFree with ⟨iA, _, pA, _, hpi, _, _, _, _⟩
  exact ⟨iA, pA, hpi⟩

-- Mod-2 Hom counting to prove idemSum idemSummand (idemFreePow k) ≄ idemFreePow m!
private def boolXor (a b : Bool) : Bool :=
  match a, b with
  | false, x => x
  | true, false => true
  | true, true => false

private def intOdd (k : Int) : Bool := decide (k % 2 ≠ 0)

private lemma intOdd_add (a b : Int) : intOdd (a + b) = boolXor (intOdd a) (intOdd b) := by
  dsimp only [intOdd]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have h1 : (a + b) % 2 = 0 := by omega
    simp [ha, hb, h1, boolXor]
  · have h1 : (a + b) % 2 = 1 := by omega
    simp [ha, hb, h1, boolXor]
  · have h1 : (a + b) % 2 = 1 := by omega
    simp [ha, hb, h1, boolXor]
  · have h1 : (a + b) % 2 = 0 := by omega
    simp [ha, hb, h1, boolXor]

private lemma int_bool_hom_char (ψ : Int → Bool)
    (hadd : ∀ a b : Int, ψ (a + b) = boolXor (ψ a) (ψ b)) (a : Int) :
    ψ a = if ψ 1 then intOdd a else false := by
  have h0 : ψ 0 = false := by
    have h := hadd 0 0
    have hz : (0 : Int) + 0 = 0 := rfl
    rw [hz] at h
    cases hv : ψ 0
    · rfl
    · rw [hv] at h; cases h
  have hnat : ∀ k : Nat, ψ (Int.ofNat k) = if ψ 1 then intOdd (Int.ofNat k) else false := by
    intro k; induction k with
    | zero => change ψ 0 = _; rw [h0]; cases ψ 1 <;> rfl
    | succ k ih =>
      change ψ (Int.ofNat k + 1) = if ψ 1 then intOdd (Int.ofNat k + 1) else false
      rw [hadd, ih, intOdd_add]
      cases ψ 1 <;> cases intOdd (Int.ofNat k) <;> rfl
  cases a with
  | ofNat k => exact hnat k
  | negSucc k =>
    have hsum := hadd (Int.negSucc k) (Int.ofNat (k + 1))
    have hz : Int.negSucc k + Int.ofNat (k + 1) = 0 := by
      change -(k + 1 : Int) + (k + 1 : Int) = 0; omega
    rw [hz, h0, hnat (k + 1)] at hsum
    have hodd : intOdd (Int.negSucc k) = intOdd (Int.ofNat (k + 1)) := by
      dsimp only [intOdd]
      have hmod : Int.negSucc k % 2 = Int.ofNat (k + 1) % 2 := by
        change (-(k + 1 : Int)) % 2 = ((k + 1 : Nat) : Int) % 2; omega
      rw [hmod]
    rw [hodd]
    cases h1 : ψ (Int.negSucc k) <;> cases h2 : ψ 1 <;> cases h3 : intOdd (Int.ofNat (k + 1)) <;>
      rw [h1, h2, h3] at hsum <;> first | rfl | exact Bool.noConfusion hsum

private def idemBoolPlus (M : IdemMod) : Type :=
  { φ : M.ab.Carrier → Bool //
    (∀ x y, φ (M.ab.add x y) = boolXor (φ x) (φ y)) ∧
    (∀ x, φ (M.idem x) = φ x) }

private def idemBoolMinus (M : IdemMod) : Type :=
  { φ : M.ab.Carrier → Bool //
    (∀ x y, φ (M.ab.add x y) = boolXor (φ x) (φ y)) ∧
    (∀ x, φ (M.idem x) = false) }

private def cardBoolFin (n : Nat) : (Fin n → Bool) → Nat := fun _ => 0

private lemma fin_bool_bij_inj {a b : Nat} (f : (Fin a → Bool) → (Fin b → Bool))
    (g : (Fin b → Bool) → (Fin a → Bool)) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) :
    a = b := by
  -- Count elements of Fin n → Bool = 2^n!
  have hcard : ∀ (n : Nat), ∃ L : List (Fin n → Bool), L.length = 2 ^ n ∧
      (∀ x : Fin n → Bool, x ∈ L) ∧ L.Nodup := by
    intro n; induction n with
    | zero =>
      refine ⟨[fun i => Fin.elim0 i], rfl, fun x => ?_, List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      funext i; exact Fin.elim0 i
    | succ n ih =>
      rcases ih with ⟨L, hlen, hmem, hnd⟩
      let ext (b : Bool) (u : Fin n → Bool) : Fin (n + 1) → Bool :=
        fun i => if h : i.val < n then u ⟨i.val, h⟩ else b
      refine ⟨L.map (ext false) ++ L.map (ext true), ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_map, List.length_map, hlen, Nat.pow_succ, Nat.mul_two]
      · intro x
        let u : Fin n → Bool := fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        have hx : x = ext (x ⟨n, Nat.lt_succ_self n⟩) u := by
          funext i; dsimp only [ext, u]
          by_cases h : i.val < n
          · simp only [h, ↓reduceDIte]
          · have hval : i.val = n := by have := i.isLt; omega
            have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hval
            simp only [h, ↓reduceDIte]; rw [hi]
        rw [hx, List.mem_append, List.mem_map, List.mem_map]
        cases x ⟨n, Nat.lt_succ_self n⟩
        · exact Or.inl ⟨u, hmem u, rfl⟩
        · exact Or.inr ⟨u, hmem u, rfl⟩
      · have hinj : ∀ b u1 u2, ext b u1 = ext b u2 → u1 = u2 := by
          intro b u1 u2 h; funext i
          have := congrFun h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          simp only [ext, i.isLt, ↓reduceDIte] at this; exact this
        have hdisj : ∀ u1 u2, ext false u1 ≠ ext true u2 := by
          intro u1 u2 h
          have := congrFun h ⟨n, Nat.lt_succ_self n⟩
          simp only [ext, Nat.lt_irrefl, ↓reduceDIte] at this; cases this
        -- Nodup of L.map (ext false) ++ L.map (ext true)
        have hnd_map : ∀ (b : Bool) (M : List (Fin n → Bool)), M.Nodup → (M.map (ext b)).Nodup := by
          intro b M hM; induction M with
          | nil => exact List.Pairwise.nil
          | cons hd tl iht =>
            rw [List.nodup_cons] at hM
            rw [List.map_cons, List.nodup_cons]
            exact ⟨fun h => by rcases List.mem_map.mp h with ⟨u, hu, heq⟩; exact hM.1 (hinj b u hd heq ▸ hu), iht hM.2⟩
        rw [List.nodup_append]
        refine ⟨hnd_map false L hnd, hnd_map true L hnd, fun x hx y hy hxy => ?_⟩
        rcases List.mem_map.mp hx with ⟨u1, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨u2, _, rfl⟩
        exact hdisj u1 u2 hxy
  -- Pigeonhole on Nodup lists: if L1, L2 are Nodup and every element of L1 is in L2, then L1.length ≤ L2.length!
  have hle : ∀ {α : Type} [DecidableEq α] (L1 L2 : List α),
      L1.Nodup → (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length := by
    intro α _ L1
    induction L1 with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons hd tl ih =>
      intro L2 hnd hsub
      rw [List.nodup_cons] at hnd
      have hhd : hd ∈ L2 := hsub hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, x ∈ L2.erase hd := by
        intro x hx
        have hne : x ≠ hd := fun heq => hnd.1 (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
      have hlen := ih (L2.erase hd) hnd.2 htl
      have herase : (L2.erase hd).length + 1 = L2.length := by
        have := List.length_erase_of_mem hhd
        have hpos : 0 < L2.length := List.length_pos_of_mem hhd
        omega
      dsimp only [List.length]; omega
  rcases hcard a with ⟨La, hlena, hmema, hnda⟩
  rcases hcard b with ⟨Lb, hlenb, hmemb, hndb⟩
  have hmap_nd : ∀ {α β : Type} (φ : α → β) (ψ : β → α) (hψφ : ∀ x, ψ (φ x) = x) (L : List α),
      L.Nodup → (L.map φ).Nodup := by
    intro α β φ ψ hψφ L hL; induction L with
    | nil => exact List.Pairwise.nil
    | cons hd tl ih =>
      rw [List.nodup_cons] at hL; rw [List.map_cons, List.nodup_cons]
      exact ⟨fun h => by rcases List.mem_map.mp h with ⟨u, hu, heq⟩; have := congrArg ψ heq; rw [hψφ, hψφ] at this; exact hL.1 (this ▸ hu), ih hL.2⟩
  have hdecFinBool : ∀ n : Nat, DecidableEq (Fin n → Bool) := fun n u v =>
    if h : (List.finRange n).all (fun i => decide (u i = v i)) = true then
      isTrue (funext fun i => of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_finRange i)))
    else
      isFalse (fun heq => h (List.all_eq_true.mpr fun i _ => decide_eq_true (congrFun heq i)))
  have h1 : 2 ^ a ≤ 2 ^ b := by
    have := @hle (Fin b → Bool) (hdecFinBool b) (La.map f) Lb (hmap_nd f g hgf La hnda) (fun y _ => hmemb y)
    rw [List.length_map, hlena, hlenb] at this; exact this
  have h2 : 2 ^ b ≤ 2 ^ a := by
    have := @hle (Fin a → Bool) (hdecFinBool a) (Lb.map g) La (hmap_nd g f hfg Lb hndb) (fun x _ => hmema x)
    rw [List.length_map, hlena, hlenb] at this; exact this
  have heq : 2 ^ a = 2 ^ b := Nat.le_antisymm h1 h2
  -- 2^a = 2^b → a = b
  have hpow_inj : ∀ x y : Nat, 2 ^ x = 2 ^ y → x = y := by
    intro x; induction x with
    | zero =>
      intro y hy; cases y with
      | zero => rfl
      | succ y => rw [Nat.pow_zero, Nat.pow_succ] at hy; have := Nat.one_le_two_pow (n := y); omega
    | succ x ih =>
      intro y hy; cases y with
      | zero => rw [Nat.pow_zero, Nat.pow_succ] at hy; have := Nat.one_le_two_pow (n := x); omega
      | succ y =>
        rw [Nat.pow_succ, Nat.pow_succ] at hy
        exact congrArg Nat.succ (ih y (by omega))
  exact hpow_inj a b heq

private lemma idemBoolPlus_pow (n : Nat) :
    ∃ (toF : idemBoolPlus (idemFreePow n) → (Fin n → Bool))
      (fromF : (Fin n → Bool) → idemBoolPlus (idemFreePow n)),
      (∀ x, fromF (toF x) = x) ∧ (∀ y, toF (fromF y) = y) := by
  induction n with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i, fun _ => ⟨fun _ => false, fun _ _ => rfl, fun _ => rfl⟩,
            fun φ => Subtype.ext (funext fun x => by
              cases x
              have h := φ.2.1 PUnit.unit PUnit.unit
              change φ.1 PUnit.unit = boolXor (φ.1 PUnit.unit) (φ.1 PUnit.unit) at h
              cases h0 : φ.1 PUnit.unit
              · rfl
              · rw [h0] at h; cases h),
            fun y => funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    rcases ih with ⟨toF, fromF, hft, htf⟩
    let toS (φ : idemBoolPlus (idemFreePow (n + 1))) : Fin (n + 1) → Bool :=
      fun i => if h : i.val < n then
        toF ⟨fun y => φ.1 ((0, 0), y),
             fun y1 y2 => by have := φ.2.1 ((0, 0), y1) ((0, 0), y2); exact this,
             fun y => by have := φ.2.2 ((0, 0), y); exact this⟩ ⟨i.val, h⟩
      else φ.1 ((1, 0), (idemFreePow n).ab.zero)
    let intOdd (k : Int) : Bool := decide (k % 2 ≠ 0)
    have hintOdd_add : ∀ a b : Int, intOdd (a + b) = boolXor (intOdd a) (intOdd b) := by
      intro a b; dsimp only [intOdd]
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · have h1 : (a + b) % 2 = 0 := by omega
        simp [ha, hb, h1, boolXor]
      · have h1 : (a + b) % 2 = 1 := by omega
        simp [ha, hb, h1, boolXor]
      · have h1 : (a + b) % 2 = 1 := by omega
        simp [ha, hb, h1, boolXor]
      · have h1 : (a + b) % 2 = 0 := by omega
        simp [ha, hb, h1, boolXor]
    have hbx_assoc : ∀ a b c : Bool, boolXor (boolXor a b) c = boolXor a (boolXor b c) := by
      intro a b c; cases a <;> cases b <;> cases c <;> rfl
    have hbx_comm : ∀ a b : Bool, boolXor a b = boolXor b a := by
      intro a b; cases a <;> cases b <;> rfl
    let fromS (v : Fin (n + 1) → Bool) : idemBoolPlus (idemFreePow (n + 1)) :=
      let tail := fromF (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      let b0 := v ⟨n, Nat.lt_succ_self n⟩
      ⟨fun p => boolXor (if b0 then intOdd p.1.1 else false) (tail.1 p.2),
       fun p q => by
         dsimp only [idemFreePow, idemSum, idemFree]
         rw [hintOdd_add, tail.2.1]
         cases b0
         · simp only [Bool.false_eq_true, ↓reduceIte, boolXor]
         · simp only [↓reduceIte]
           cases intOdd p.1.1 <;> cases intOdd q.1.1 <;> cases tail.1 p.2 <;> cases tail.1 q.2 <;> rfl,
       fun p => by
         dsimp only [idemFreePow, idemSum, idemFree]
         rw [tail.2.2]⟩
    refine ⟨toS, fromS, ?_, ?_⟩
    · intro φ
      apply Subtype.ext; funext ⟨⟨a, b⟩, y⟩
      -- φ ((a, b), y) = boolXor (φ ((a, 0), 0)) (φ ((0, 0), y)) since φ ((0, b), 0) = φ (idem ((0, b), 0)) = φ (0, 0) = false!
      have h0 : φ.1 ((0, 0), (idemFreePow n).ab.zero) = false := by
        have h := φ.2.1 ((0, 0), (idemFreePow n).ab.zero) ((0, 0), (idemFreePow n).ab.zero)
        have hz : (idemFreePow (n + 1)).ab.add ((0, 0), (idemFreePow n).ab.zero) ((0, 0), (idemFreePow n).ab.zero) =
            ((0, 0), (idemFreePow n).ab.zero) := Prod.ext rfl ((idemFreePow n).ab.zero_add _)
        rw [hz] at h
        cases hv : φ.1 ((0, 0), (idemFreePow n).ab.zero)
        · rfl
        · rw [hv] at h; exact Bool.noConfusion (hv.symm.trans h)
      have h0b : φ.1 ((0, b), (idemFreePow n).ab.zero) = false := by
        have h := φ.2.2 ((0, b), (idemFreePow n).ab.zero)
        have hi : (idemFreePow n).idem (idemFreePow n).ab.zero = (idemFreePow n).ab.zero := by
          let hI : AbHom (idemFreePow n).ab (idemFreePow n).ab :=
            { toFun := (idemFreePow n).idem, map_add := (idemFreePow n).idem_add }
          exact abHom_map_zero hI
        change φ.1 ((0, 0), (idemFreePow n).idem (idemFreePow n).ab.zero) = φ.1 ((0, b), (idemFreePow n).ab.zero) at h
        rw [hi, h0] at h; exact h.symm
      have ha0 : φ.1 ((a, 0), (idemFreePow n).ab.zero) =
          if φ.1 ((1, 0), (idemFreePow n).ab.zero) then intOdd a else false :=
        int_bool_hom_char (fun k => φ.1 ((k, 0), (idemFreePow n).ab.zero)) (fun k l => by
          have := φ.2.1 ((k, 0), (idemFreePow n).ab.zero) ((l, 0), (idemFreePow n).ab.zero)
          dsimp only [idemFreePow, idemSum, idemFree] at this
          rw [(idemFreePow n).ab.zero_add] at this; exact this) a
      have hsplit : φ.1 ((a, b), y) = boolXor (φ.1 ((a, 0), (idemFreePow n).ab.zero)) (φ.1 ((0, 0), y)) := by
        have h1 : ((a, b), y) = (idemFreePow (n + 1)).ab.add ((a, 0), (idemFreePow n).ab.zero)
            ((idemFreePow (n + 1)).ab.add ((0, b), (idemFreePow n).ab.zero) ((0, 0), y)) := by
          apply Prod.ext
          · apply Prod.ext <;> dsimp only [idemFreePow, idemSum, idemFree] <;> omega
          · change y = (idemFreePow n).ab.add (idemFreePow n).ab.zero ((idemFreePow n).ab.add (idemFreePow n).ab.zero y)
            rw [(idemFreePow n).ab.zero_add, (idemFreePow n).ab.zero_add]
        have h2 := congrArg φ.1 h1
        have h3 := φ.2.1 ((0, b), (idemFreePow n).ab.zero) ((0, 0), y)
        exact h2.trans ((φ.2.1 _ _).trans (by rw [h3, h0b]; rfl))
      dsimp only [fromS, toS]
      have htail : (fromF (fun i : Fin n => if h : i.val < n then
          toF ⟨fun y => φ.1 ((0, 0), y), fun y1 y2 => φ.2.1 ((0, 0), y1) ((0, 0), y2), fun y => φ.2.2 ((0, 0), y)⟩ ⟨i.val, h⟩
          else φ.1 ((1, 0), (idemFreePow n).ab.zero))).1 y = φ.1 ((0, 0), y) := by
        have heq : (fun i : Fin n => if h : i.val < n then
            toF ⟨fun y => φ.1 ((0, 0), y), fun y1 y2 => φ.2.1 ((0, 0), y1) ((0, 0), y2), fun y => φ.2.2 ((0, 0), y)⟩ ⟨i.val, h⟩
            else φ.1 ((1, 0), (idemFreePow n).ab.zero)) =
            toF ⟨fun y => φ.1 ((0, 0), y), fun y1 y2 => φ.2.1 ((0, 0), y1) ((0, 0), y2), fun y => φ.2.2 ((0, 0), y)⟩ := by
          funext i; simp only [i.isLt, ↓reduceDIte]
        rw [heq]; exact congrFun (congrArg Subtype.val (hft _)) y
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      rw [htail, hsplit, ha0]
    · intro v; funext i
      dsimp only [toS, fromS]
      by_cases h : i.val < n
      · simp only [h, ↓reduceDIte]
        have hsub : ∀ h1, (⟨fun y => boolXor (if v ⟨n, Nat.lt_succ_self n⟩ then intOdd 0 else false)
            ((fromF (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).1 y), h1⟩ : idemBoolPlus (idemFreePow n)) =
            fromF (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := fun _ =>
          Subtype.ext (funext fun y => by dsimp only; cases v ⟨n, Nat.lt_succ_self n⟩ <;> rfl)
        rw [hsub, htf]
      · have hval : i.val = n := by have := i.isLt; omega
        have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hval
        subst hi; simp only [Nat.lt_irrefl, ↓reduceDIte]
        have h0 : (fromF (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).1 (idemFreePow n).ab.zero = false := by
          have hz := (fromF (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).2.1 (idemFreePow n).ab.zero (idemFreePow n).ab.zero
          rw [(idemFreePow n).ab.zero_add] at hz
          cases hv : (fromF (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).1 (idemFreePow n).ab.zero <;>
            simp [hv, boolXor] at hz ⊢
        rw [h0]
        cases v ⟨n, Nat.lt_succ_self n⟩ <;> rfl

private lemma idemBoolMinus_pow (n : Nat) :
    ∃ (toF : idemBoolMinus (idemFreePow n) → (Fin n → Bool))
      (fromF : (Fin n → Bool) → idemBoolMinus (idemFreePow n)),
      (∀ x, fromF (toF x) = x) ∧ (∀ y, toF (fromF y) = y) := by
  -- Identical to idemBoolPlus_pow, using (0, 1) instead of (1, 0)!
  induction n with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i, fun _ => ⟨fun _ => false, fun _ _ => rfl, fun _ => rfl⟩,
            fun φ => Subtype.ext (funext fun x => by
              cases x
              have h := φ.2.1 PUnit.unit PUnit.unit
              change φ.1 PUnit.unit = boolXor (φ.1 PUnit.unit) (φ.1 PUnit.unit) at h
              cases h0 : φ.1 PUnit.unit
              · rfl
              · rw [h0] at h; cases h),
            fun y => funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    rcases ih with ⟨toF, fromF, hft, htf⟩
    let toS (φ : idemBoolMinus (idemFreePow (n + 1))) : Fin (n + 1) → Bool :=
      fun i => if h : i.val < n then
        toF ⟨fun y => φ.1 ((0, 0), y),
             fun y1 y2 => φ.2.1 ((0, 0), y1) ((0, 0), y2),
             fun y => φ.2.2 ((0, 0), y)⟩ ⟨i.val, h⟩
      else φ.1 ((0, 1), (idemFreePow n).ab.zero)
    let intOdd (k : Int) : Bool := decide (k % 2 ≠ 0)
    have hintOdd_add : ∀ a b : Int, intOdd (a + b) = boolXor (intOdd a) (intOdd b) := by
      intro a b; dsimp only [intOdd]
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · have h1 : (a + b) % 2 = 0 := by omega
        simp [ha, hb, h1, boolXor]
      · have h1 : (a + b) % 2 = 1 := by omega
        simp [ha, hb, h1, boolXor]
      · have h1 : (a + b) % 2 = 1 := by omega
        simp [ha, hb, h1, boolXor]
      · have h1 : (a + b) % 2 = 0 := by omega
        simp [ha, hb, h1, boolXor]
    let fromS (v : Fin (n + 1) → Bool) : idemBoolMinus (idemFreePow (n + 1)) :=
      let tail := fromF (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      let b0 := v ⟨n, Nat.lt_succ_self n⟩
      ⟨fun p => boolXor (if b0 then intOdd p.1.2 else false) (tail.1 p.2),
       fun p q => by
         dsimp only [idemFreePow, idemSum, idemFree]
         rw [hintOdd_add, tail.2.1]
         cases b0
         · simp only [Bool.false_eq_true, ↓reduceIte, boolXor]
         · simp only [↓reduceIte]
           cases intOdd p.1.2 <;> cases intOdd q.1.2 <;> cases tail.1 p.2 <;> cases tail.1 q.2 <;> rfl,
       fun p => by
         dsimp only [idemFreePow, idemSum, idemFree]
         rw [tail.2.2]
         cases b0 <;> rfl⟩
    refine ⟨toS, fromS, ?_, ?_⟩
    · intro φ
      apply Subtype.ext; funext ⟨⟨a, b⟩, y⟩
      have h0 : φ.1 ((0, 0), (idemFreePow n).ab.zero) = false := by
        have h := φ.2.1 ((0, 0), (idemFreePow n).ab.zero) ((0, 0), (idemFreePow n).ab.zero)
        have hz : (idemFreePow (n + 1)).ab.add ((0, 0), (idemFreePow n).ab.zero) ((0, 0), (idemFreePow n).ab.zero) =
            ((0, 0), (idemFreePow n).ab.zero) := Prod.ext rfl ((idemFreePow n).ab.zero_add _)
        rw [hz] at h
        cases hv : φ.1 ((0, 0), (idemFreePow n).ab.zero)
        · rfl
        · rw [hv] at h; exact Bool.noConfusion (hv.symm.trans h)
      have ha0 : φ.1 ((a, 0), (idemFreePow n).ab.zero) = false := by
        have h := φ.2.2 ((a, 0), (idemFreePow n).ab.zero)
        have hi : (idemFreePow n).idem (idemFreePow n).ab.zero = (idemFreePow n).ab.zero := by
          let hI : AbHom (idemFreePow n).ab (idemFreePow n).ab :=
            { toFun := (idemFreePow n).idem, map_add := (idemFreePow n).idem_add }
          exact abHom_map_zero hI
        change φ.1 ((a, 0), (idemFreePow n).idem (idemFreePow n).ab.zero) = false at h
        rw [hi] at h; exact h
      have h0b : φ.1 ((0, b), (idemFreePow n).ab.zero) =
          if φ.1 ((0, 1), (idemFreePow n).ab.zero) then intOdd b else false :=
        int_bool_hom_char (fun k => φ.1 ((0, k), (idemFreePow n).ab.zero)) (fun k l => by
          have := φ.2.1 ((0, k), (idemFreePow n).ab.zero) ((0, l), (idemFreePow n).ab.zero)
          dsimp only [idemFreePow, idemSum, idemFree] at this
          rw [(idemFreePow n).ab.zero_add] at this; exact this) b
      have hsplit : φ.1 ((a, b), y) = boolXor (φ.1 ((0, b), (idemFreePow n).ab.zero)) (φ.1 ((0, 0), y)) := by
        have h1 : ((a, b), y) = (idemFreePow (n + 1)).ab.add ((a, 0), (idemFreePow n).ab.zero)
            ((idemFreePow (n + 1)).ab.add ((0, b), (idemFreePow n).ab.zero) ((0, 0), y)) := by
          apply Prod.ext
          · apply Prod.ext <;> dsimp only [idemFreePow, idemSum, idemFree] <;> omega
          · change y = (idemFreePow n).ab.add (idemFreePow n).ab.zero ((idemFreePow n).ab.add (idemFreePow n).ab.zero y)
            rw [(idemFreePow n).ab.zero_add, (idemFreePow n).ab.zero_add]
        have h2 := congrArg φ.1 h1
        have h3 := φ.2.1 ((0, b), (idemFreePow n).ab.zero) ((0, 0), y)
        exact h2.trans ((φ.2.1 _ _).trans (by rw [h3, ha0]; rfl))
      dsimp only [fromS, toS]
      have htail : (fromF (fun i : Fin n => if h : i.val < n then
          toF ⟨fun y => φ.1 ((0, 0), y), fun y1 y2 => φ.2.1 ((0, 0), y1) ((0, 0), y2), fun y => φ.2.2 ((0, 0), y)⟩ ⟨i.val, h⟩
          else φ.1 ((0, 1), (idemFreePow n).ab.zero))).1 y = φ.1 ((0, 0), y) := by
        have heq : (fun i : Fin n => if h : i.val < n then
            toF ⟨fun y => φ.1 ((0, 0), y), fun y1 y2 => φ.2.1 ((0, 0), y1) ((0, 0), y2), fun y => φ.2.2 ((0, 0), y)⟩ ⟨i.val, h⟩
            else φ.1 ((0, 1), (idemFreePow n).ab.zero)) =
            toF ⟨fun y => φ.1 ((0, 0), y), fun y1 y2 => φ.2.1 ((0, 0), y1) ((0, 0), y2), fun y => φ.2.2 ((0, 0), y)⟩ := by
          funext i; simp only [i.isLt, ↓reduceDIte]
        rw [heq]; exact congrFun (congrArg Subtype.val (hft _)) y
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      rw [htail, hsplit, h0b]
    · intro v; funext i
      dsimp only [toS, fromS]
      by_cases h : i.val < n
      · simp only [h, ↓reduceDIte]
        have hsub : ∀ h1, (⟨fun y => boolXor (if v ⟨n, Nat.lt_succ_self n⟩ then intOdd 0 else false)
            ((fromF (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).1 y), h1⟩ : idemBoolMinus (idemFreePow n)) =
            fromF (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := fun _ =>
          Subtype.ext (funext fun y => by dsimp only; cases v ⟨n, Nat.lt_succ_self n⟩ <;> rfl)
        rw [hsub, htf]
      · have hval : i.val = n := by have := i.isLt; omega
        have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hval
        subst hi; simp only [Nat.lt_irrefl, ↓reduceDIte]
        have h0 : (fromF (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).1 (idemFreePow n).ab.zero = false := by
          have hz := (fromF (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).2.1 (idemFreePow n).ab.zero (idemFreePow n).ab.zero
          rw [(idemFreePow n).ab.zero_add] at hz
          cases hv : (fromF (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).1 (idemFreePow n).ab.zero <;>
            simp [hv, boolXor] at hz ⊢
        rw [h0]
        cases v ⟨n, Nat.lt_succ_self n⟩ <;> rfl

private lemma idemSummand_not_stably_free (k m : Nat) :
    ¬ IsIso idemCat (idemSum idemSummand (idemFreePow k)) (idemFreePow m) := by
  intro ⟨f, g, hgf, hfg⟩
  have hgf_fun : ∀ x, g.toFun (f.toFun x) = x := fun x => congrFun (congrArg IdemHom.toFun hgf) x
  have hfg_fun : ∀ y, f.toFun (g.toFun y) = y := fun y => congrFun (congrArg IdemHom.toFun hfg) y
  -- 1. Compare idemBoolPlus: k + 1 = m!
  have hplus_eq : k + 1 = m := by
    rcases idemBoolPlus_pow k with ⟨toFk, fromFk, hftk, htfk⟩
    rcases idemBoolPlus_pow m with ⟨toFm, fromFm, hftm, htfm⟩
    -- Bijection idemBoolPlus (idemSum idemSummand (idemFreePow k)) ≃ (Fin (k + 1) → Bool)
    let toS (φ : idemBoolPlus (idemSum idemSummand (idemFreePow k))) : Fin (k + 1) → Bool :=
      fun i => if h : i.val < k then
        toFk ⟨fun y => φ.1 ((0 : Int), y), fun y1 y2 => φ.2.1 ((0 : Int), y1) ((0 : Int), y2), fun y => φ.2.2 ((0 : Int), y)⟩ ⟨i.val, h⟩
      else φ.1 ((1 : Int), (idemFreePow k).ab.zero)
    let fromS (v : Fin (k + 1) → Bool) : idemBoolPlus (idemSum idemSummand (idemFreePow k)) :=
      let tail := fromFk (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      let b0 := v ⟨k, Nat.lt_succ_self k⟩
      ⟨fun p => boolXor (if b0 then intOdd p.1 else false) (tail.1 p.2),
       fun (p q : Int × (idemFreePow k).ab.Carrier) => by
         change boolXor (if b0 then intOdd (p.1 + q.1) else false) (tail.1 ((idemFreePow k).ab.add p.2 q.2)) = _
         rw [intOdd_add, tail.2.1]
         cases b0
         · simp only [Bool.false_eq_true, ↓reduceIte, boolXor]
         · simp only [↓reduceIte]
           cases intOdd p.1 <;> cases intOdd q.1 <;> cases tail.1 p.2 <;> cases tail.1 q.2 <;> rfl,
       fun p => by dsimp only [idemSum, idemSummand]; rw [tail.2.2]⟩
    have hftS : ∀ φ, fromS (toS φ) = φ := by
      intro φ; apply Subtype.ext; funext ⟨a, y⟩
      have ha0 : φ.1 ((a : Int), (idemFreePow k).ab.zero) = if φ.1 ((1 : Int), (idemFreePow k).ab.zero) then intOdd a else false :=
        int_bool_hom_char (fun c => φ.1 (c, (idemFreePow k).ab.zero)) (fun c d => by
          have := φ.2.1 (c, (idemFreePow k).ab.zero) (d, (idemFreePow k).ab.zero)
          dsimp only [idemSum, idemSummand] at this; rw [(idemFreePow k).ab.zero_add] at this; exact this) a
      have hsplit : φ.1 (a, y) = boolXor (φ.1 (a, (idemFreePow k).ab.zero)) (φ.1 ((0 : Int), y)) := by
        have h1 : (a, y) = (idemSum idemSummand (idemFreePow k)).ab.add (a, (idemFreePow k).ab.zero) ((0 : Int), y) :=
          Prod.ext (Int.add_zero a).symm ((idemFreePow k).ab.zero_add y).symm
        have h2 := congrArg φ.1 h1
        rw [h2]; exact φ.2.1 _ _
      dsimp only [fromS, toS]
      have htail : (fromFk (fun i : Fin k => if h : i.val < k then
          toFk ⟨fun y => φ.1 ((0 : Int), y), fun y1 y2 => φ.2.1 ((0 : Int), y1) ((0 : Int), y2), fun y => φ.2.2 ((0 : Int), y)⟩ ⟨i.val, h⟩
          else φ.1 ((1 : Int), (idemFreePow k).ab.zero))).1 y = φ.1 ((0 : Int), y) := by
        have heq : (fun i : Fin k => if h : i.val < k then
            toFk ⟨fun y => φ.1 ((0 : Int), y), fun y1 y2 => φ.2.1 ((0 : Int), y1) ((0 : Int), y2), fun y => φ.2.2 ((0 : Int), y)⟩ ⟨i.val, h⟩
            else φ.1 ((1 : Int), (idemFreePow k).ab.zero)) =
            toFk ⟨fun y => φ.1 ((0 : Int), y), fun y1 y2 => φ.2.1 ((0 : Int), y1) ((0 : Int), y2), fun y => φ.2.2 ((0 : Int), y)⟩ := by
          funext i; simp only [i.isLt, ↓reduceDIte]
        rw [heq]; exact congrFun (congrArg Subtype.val (hftk _)) y
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      rw [htail, hsplit, ha0]
    have htfS : ∀ v, toS (fromS v) = v := by
      intro v; funext i; dsimp only [toS, fromS]
      by_cases h : i.val < k
      · simp only [h, ↓reduceDIte]
        have hsub : ∀ h1, (⟨fun y => boolXor (if v ⟨k, Nat.lt_succ_self k⟩ then intOdd 0 else false)
            ((fromFk (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).1 y), h1⟩ : idemBoolPlus (idemFreePow k)) =
            fromFk (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := fun _ =>
          Subtype.ext (funext fun y => by dsimp only; cases v ⟨k, Nat.lt_succ_self k⟩ <;> rfl)
        rw [hsub, htfk]
      · have hval : i.val = k := by have := i.isLt; omega
        have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hval
        subst hi; simp only [Nat.lt_irrefl, ↓reduceDIte]
        have h0 : (fromFk (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).1 (idemFreePow k).ab.zero = false := by
          have hz := (fromFk (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).2.1 (idemFreePow k).ab.zero (idemFreePow k).ab.zero
          rw [(idemFreePow k).ab.zero_add] at hz
          cases hv : (fromFk (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).1 (idemFreePow k).ab.zero
          · rfl
          · rw [hv] at hz; exact Bool.noConfusion hz
        rw [h0]; cases v ⟨k, Nat.lt_succ_self k⟩ <;> rfl
    let pullG (φ : idemBoolPlus (idemSum idemSummand (idemFreePow k))) : idemBoolPlus (idemFreePow m) :=
      ⟨fun y => φ.1 (g.toFun y),
       fun y1 y2 => by dsimp only; rw [IdemHom.map_add g]; exact φ.2.1 _ _,
       fun y => by dsimp only; rw [IdemHom.map_idem g]; exact φ.2.2 _⟩
    let pullF (ψ : idemBoolPlus (idemFreePow m)) : idemBoolPlus (idemSum idemSummand (idemFreePow k)) :=
      ⟨fun x => ψ.1 (f.toFun x),
       fun x1 x2 => by dsimp only; rw [IdemHom.map_add f]; exact ψ.2.1 _ _,
       fun x => by dsimp only; rw [IdemHom.map_idem f]; exact ψ.2.2 _⟩
    exact fin_bool_bij_inj
      (fun v => toFm (pullG (fromS v)))
      (fun w => toS (pullF (fromFm w)))
      (fun v => by
        have h1 : pullF (fromFm (toFm (pullG (fromS v)))) = fromS v := by
          rw [hftm]; apply Subtype.ext; funext x; exact congrArg (fromS v).1 (hgf_fun x)
        rw [h1, htfS])
      (fun w => by
        have h1 : pullG (fromS (toS (pullF (fromFm w)))) = fromFm w := by
          rw [hftS]; apply Subtype.ext; funext y; exact congrArg (fromFm w).1 (hfg_fun y)
        rw [h1, htfm])
  -- 2. Compare idemBoolMinus: k = m!
  have hminus_eq : k = m := by
    rcases idemBoolMinus_pow k with ⟨toFk, fromFk, hftk, htfk⟩
    rcases idemBoolMinus_pow m with ⟨toFm, fromFm, hftm, htfm⟩
    let toS (φ : idemBoolMinus (idemSum idemSummand (idemFreePow k))) : Fin k → Bool :=
      toFk ⟨fun y => φ.1 ((0 : Int), y), fun y1 y2 => φ.2.1 ((0 : Int), y1) ((0 : Int), y2), fun y => φ.2.2 ((0 : Int), y)⟩
    let fromS (v : Fin k → Bool) : idemBoolMinus (idemSum idemSummand (idemFreePow k)) :=
      ⟨fun p => (fromFk v).1 p.2, fun p q => (fromFk v).2.1 p.2 q.2, fun p => (fromFk v).2.2 p.2⟩
    have hftS : ∀ φ, fromS (toS φ) = φ := by
      intro φ; apply Subtype.ext; funext ⟨a, y⟩
      have ha0 : φ.1 (a, (idemFreePow k).ab.zero) = false := by
        have h := φ.2.2 (a, (idemFreePow k).ab.zero)
        have hi : (idemFreePow k).idem (idemFreePow k).ab.zero = (idemFreePow k).ab.zero := by
          let hI : AbHom (idemFreePow k).ab (idemFreePow k).ab :=
            { toFun := (idemFreePow k).idem, map_add := (idemFreePow k).idem_add }
          exact abHom_map_zero hI
        dsimp only [idemSum, idemSummand] at h; rw [hi] at h; exact h
      have hsplit : φ.1 (a, y) = φ.1 ((0 : Int), y) := by
        have h1 : (a, y) = (idemSum idemSummand (idemFreePow k)).ab.add (a, (idemFreePow k).ab.zero) ((0 : Int), y) :=
          Prod.ext (Int.add_zero a).symm ((idemFreePow k).ab.zero_add y).symm
        have h2 := congrArg φ.1 h1
        exact h2.trans ((φ.2.1 _ _).trans (by rw [ha0]; rfl))
      dsimp only [fromS, toS]; rw [hsplit]; exact congrFun (congrArg Subtype.val (hftk _)) y
    have htfS : ∀ v, toS (fromS v) = v := fun v => htfk v
    let pullG (φ : idemBoolMinus (idemSum idemSummand (idemFreePow k))) : idemBoolMinus (idemFreePow m) :=
      ⟨fun y => φ.1 (g.toFun y), fun y1 y2 => by dsimp only; rw [IdemHom.map_add g]; exact φ.2.1 _ _, fun y => by dsimp only; rw [IdemHom.map_idem g]; exact φ.2.2 _⟩
    let pullF (ψ : idemBoolMinus (idemFreePow m)) : idemBoolMinus (idemSum idemSummand (idemFreePow k)) :=
      ⟨fun x => ψ.1 (f.toFun x), fun x1 x2 => by dsimp only; rw [IdemHom.map_add f]; exact ψ.2.1 _ _, fun x => by dsimp only; rw [IdemHom.map_idem f]; exact ψ.2.2 _⟩
    exact fin_bool_bij_inj
      (fun v => toFm (pullG (fromS v)))
      (fun w => toS (pullF (fromFm w)))
      (fun v => by
        have h1 : pullF (fromFm (toFm (pullG (fromS v)))) = fromS v := by
          rw [hftm]; apply Subtype.ext; funext x; exact congrArg (fromS v).1 (hgf_fun x)
        rw [h1, htfS])
      (fun w => by
        have h1 : pullG (fromS (toS (pullF (fromFm w)))) = fromFm w := by
          rw [hftS]; apply Subtype.ext; funext y; exact congrArg (fromFm w).1 (hfg_fun y)
        rw [h1, htfm])
  omega

private lemma part3 :
    IsCompact idemCat idemFree ∧
    IsBiproduct idemCat idemSummand idemComp idemFree ∧
    IsRetract idemCat idemSummand idemFree ∧
    IsCompact idemCat idemSummand ∧
    ∀ k m : Nat, ¬ IsIso idemCat (idemSum idemSummand (idemFreePow k)) (idemFreePow m) :=
  ⟨compact_idemFree, biproduct_idemFree, retract_idemSummand,
   compact_retract idemCat idemSummand idemFree compact_idemFree retract_idemSummand,
   idemSummand_not_stably_free⟩

/-! ## Section 5: Part 4 — Connected Ring `Z[sqrt(-5)]` and Ideal `(2, 1 + sqrt(-5))` -/

private lemma z5Free1_hom_ext {M : Z5Mod} (f g : Z5Hom (z5FreePow 1) M)
    (h : f.toFun (fun _ => (1, 0)) = g.toFun (fun _ => (1, 0))) : f = g := by
  cases f with | mk ff fadd fsmul =>
  cases g with | mk gf gadd gsmul =>
  dsimp only at h
  congr 1; funext u
  have hu : u = (z5FreePow 1).smul (u ⟨0, by decide⟩) (fun _ => (1, 0)) := by
    funext i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi; dsimp only [z5FreePow, z5Mul]
    apply Prod.ext <;> omega
  have h1 : ff u = ff ((z5FreePow 1).smul (u ⟨0, by decide⟩) (fun _ => (1, 0))) := congrArg ff hu
  have h2 : gf u = gf ((z5FreePow 1).smul (u ⟨0, by decide⟩) (fun _ => (1, 0))) := congrArg gf hu
  rw [h1, h2]
  exact (fsmul _ _).trans ((congrArg _ h).trans (gsmul _ _).symm)

private def z5Free1HomOf (M : Z5Mod) (m : M.ab.Carrier) : Z5Hom (z5FreePow 1) M where
  toFun u := M.smul (u ⟨0, by decide⟩) m
  map_add u v := M.add_smul (u ⟨0, by decide⟩) (v ⟨0, by decide⟩) m
  map_smul r u := M.mul_smul r (u ⟨0, by decide⟩) m

private lemma compact_z5Free1 : IsCompact z5ModCat (z5FreePow 1) := by
  intro I decI X
  let ev : ∀ i : I, AbHom (z5ModCat.Hom (z5FreePow 1) (X i)) (X i).ab := fun i =>
    { toFun := fun f => f.toFun (fun _ => (1, 0)), map_add := fun _ _ => rfl }
  let mk : ∀ i : I, AbHom (X i).ab (z5ModCat.Hom (z5FreePow 1) (X i)) := fun i =>
    { toFun := fun x => z5Free1HomOf (X i) x
      map_add := fun x y => z5Free1_hom_ext _ _ (by
        change (X i).smul (1, 0) ((X i).ab.add x y) = (X i).ab.add ((X i).smul (1, 0) x) ((X i).smul (1, 0) y)
        rw [(X i).one_smul, (X i).one_smul, (X i).one_smul]) }
  have hcomp_ev : ∀ a : (abDirectSum decI (fun i => z5ModCat.Hom (z5FreePow 1) (X i))).Carrier,
      Z5Hom.toFun (compactMap z5ModCat (z5FreePow 1) I decI X a) (fun _ => (1, 0)) = (abDSMap decI ev).toFun a := by
    intro a; refine Quot.inductionOn a fun L => ?_
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨i, f⟩
      change (abDirectSum decI (fun k => (X k).ab)).add (abDSIncl decI (fun k => (X k).ab) i (Z5Hom.toFun f (fun _ => (1, 0))))
        (Z5Hom.toFun (compactMap z5ModCat (z5FreePow 1) I decI X (Quot.mk _ tl)) (fun _ => (1, 0))) =
        Quot.mk _ (⟨i, Z5Hom.toFun f (fun _ => (1, 0))⟩ :: tl.map _)
      rw [ih]; rfl
  constructor
  · intro a b hab
    have h1 : (abDSMap decI ev).toFun a = (abDSMap decI ev).toFun b := by
      rw [← hcomp_ev a, ← hcomp_ev b, hab]
    have hmk_ev : ∀ x, (abDSMap decI mk).toFun ((abDSMap decI ev).toFun x) = x := by
      intro x; rw [abDSMap_comp]
      rw [abDSMap_congr decI _ (fun i => { toFun := id, map_add := fun _ _ => rfl })
          (fun i f => z5Free1_hom_ext _ _ ((X i).one_smul (Z5Hom.toFun f (fun _ => (1, 0))))), abDSMap_id]
    rw [← hmk_ev a, ← hmk_ev b, h1]
  · intro h
    refine ⟨(abDSMap decI mk).toFun (Z5Hom.toFun h (fun _ => (1, 0))), ?_⟩
    apply z5Free1_hom_ext
    rw [hcomp_ev]
    exact (abDSMap_comp decI ev mk (Z5Hom.toFun h (fun _ => (1, 0)))).trans
      ((abDSMap_congr decI _ (fun i => { toFun := id, map_add := fun _ _ => rfl })
        (fun i x => (X i).one_smul x) (Z5Hom.toFun h (fun _ => (1, 0)))).trans
        (abDSMap_id decI _ _))

private lemma compact_z5Free2 : IsCompact z5ModCat (z5FreePow 2) := by
  have hbip : IsBiproduct z5ModCat (z5FreePow 1) (z5FreePow 1) (z5FreePow 2) := by
    let iA : Z5Hom (z5FreePow 1) (z5FreePow 2) :=
      { toFun := fun u i => if i.val = 0 then u ⟨0, by decide⟩ else (0, 0)
        map_add := fun u v => funext fun i => by
          by_cases h : i.val = 0
          · simp only [h, ↓reduceIte, z5FreePow]
          · simp only [h, ↓reduceIte, z5FreePow]; rfl
        map_smul := fun r u => funext fun i => by
          by_cases h : i.val = 0
          · simp only [h, ↓reduceIte, z5FreePow]
          · simp only [h, ↓reduceIte, z5FreePow, z5Mul]; apply Prod.ext <;> dsimp only <;> omega }
    let iB : Z5Hom (z5FreePow 1) (z5FreePow 2) :=
      { toFun := fun u i => if i.val = 1 then u ⟨0, by decide⟩ else (0, 0)
        map_add := fun u v => funext fun i => by
          by_cases h : i.val = 1
          · simp only [h, ↓reduceIte, z5FreePow]
          · simp only [h, ↓reduceIte, z5FreePow]; rfl
        map_smul := fun r u => funext fun i => by
          by_cases h : i.val = 1
          · simp only [h, ↓reduceIte, z5FreePow]
          · simp only [h, ↓reduceIte, z5FreePow, z5Mul]; apply Prod.ext <;> dsimp only <;> omega }
    let pA : Z5Hom (z5FreePow 2) (z5FreePow 1) :=
      { toFun := fun u _ => u ⟨0, by decide⟩, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    let pB : Z5Hom (z5FreePow 2) (z5FreePow 1) :=
      { toFun := fun u _ => u ⟨1, by decide⟩, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    refine ⟨iA, iB, pA, pB,
      by change Z5Hom.mk _ _ _ = Z5Hom.mk _ _ _; congr 1; funext u i; have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); subst hi; rfl,
      by change Z5Hom.mk _ _ _ = Z5Hom.mk _ _ _; congr 1; funext u i; have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); subst hi; rfl,
      rfl,
      rfl,
      by change Z5Hom.mk _ _ _ = Z5Hom.mk _ _ _; congr 1; funext u i
         have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
         rcases hi with h | h
         · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h; subst hi0
           dsimp only [iA, iB, pA, pB, z5ModCat, z5HomGrp, z5FreePow]
           simp only [↓reduceIte, Nat.zero_ne_one]; apply Prod.ext <;> dsimp only <;> omega
         · have hi1 : i = ⟨1, by decide⟩ := Fin.ext h; subst hi1
           dsimp only [iA, iB, pA, pB, z5ModCat, z5HomGrp, z5FreePow]
           simp only [↓reduceIte, Nat.one_ne_zero]; apply Prod.ext <;> dsimp only <;> omega⟩
  exact compact_biproduct z5ModCat (z5FreePow 1) (z5FreePow 1) (z5FreePow 2) hbip compact_z5Free1 compact_z5Free1

private lemma retract_z5Ideal : IsRetract z5ModCat z5Ideal (z5FreePow 2) := by
  -- i(a, b) = (-(a, b), ((a + 5b)/2, (b - a)/2)), r(u, v) = (2, 0)*u + (1, 1)*v
  let i : Z5Hom z5Ideal (z5FreePow 2) :=
    { toFun := fun x j =>
        if j.val = 0 then (-x.1.1, -x.1.2)
        else ((x.1.1 + 5 * x.1.2) / 2, (x.1.2 - x.1.1) / 2)
      map_add := fun x y => funext fun j => by
        rcases x with ⟨⟨xa, xb⟩, ⟨kx, hkx⟩⟩; rcases y with ⟨⟨ya, yb⟩, ⟨ky, hky⟩⟩
        by_cases hj : j.val = 0
        · simp only [hj, ↓reduceIte, z5Ideal, z5FreePow]; apply Prod.ext <;> omega
        · simp only [hj, ↓reduceIte, z5Ideal, z5FreePow]; apply Prod.ext <;> omega
      map_smul := fun r x => funext fun j => by
        rcases r with ⟨r1, r2⟩; rcases x with ⟨⟨xa, xb⟩, ⟨k, hk⟩⟩
        by_cases hj : j.val = 0
        · simp only [hj, ↓reduceIte, z5Ideal, z5FreePow, z5Mul]
          apply Prod.ext <;> simp only [Int.mul_neg] <;> omega
        · simp only [hj, ↓reduceIte, z5Ideal, z5FreePow, z5Mul]
          have hxa : xa = xb + 2 * k := by omega
          subst hxa
          have h1 : (xb + 2 * k + 5 * xb) / 2 = 3 * xb + k := by omega
          have h2 : (xb - (xb + 2 * k)) / 2 = -k := by omega
          rw [h1, h2]
          have hm1 : (r1 * (xb + 2 * k) - 5 * (r2 * xb) + 5 * (r1 * xb + r2 * (xb + 2 * k))) =
              2 * (r1 * (3 * xb + k) - 5 * (r2 * (-k))) := by
            simp only [Int.mul_add, Int.mul_neg]
            have h2k1 : r1 * (2 * k) = 2 * (r1 * k) := by rw [← Int.mul_assoc, Int.mul_comm r1 2, Int.mul_assoc]
            have h2k2 : r2 * (2 * k) = 2 * (r2 * k) := by rw [← Int.mul_assoc, Int.mul_comm r2 2, Int.mul_assoc]
            have h3x : r1 * (3 * xb) = 3 * (r1 * xb) := by rw [← Int.mul_assoc, Int.mul_comm r1 3, Int.mul_assoc]
            rw [h2k1, h2k2, h3x]; omega
          have hm2 : (r1 * xb + r2 * (xb + 2 * k) - (r1 * (xb + 2 * k) - 5 * (r2 * xb))) =
              2 * (r1 * (-k) + r2 * (3 * xb + k)) := by
            simp only [Int.mul_add, Int.mul_neg]
            have h2k1 : r1 * (2 * k) = 2 * (r1 * k) := by rw [← Int.mul_assoc, Int.mul_comm r1 2, Int.mul_assoc]
            have h2k2 : r2 * (2 * k) = 2 * (r2 * k) := by rw [← Int.mul_assoc, Int.mul_comm r2 2, Int.mul_assoc]
            have h3x : r2 * (3 * xb) = 3 * (r2 * xb) := by rw [← Int.mul_assoc, Int.mul_comm r2 3, Int.mul_assoc]
            rw [h2k1, h2k2, h3x]; omega
          apply Prod.ext <;> dsimp only <;> omega }
  let r : Z5Hom (z5FreePow 2) z5Ideal :=
    { toFun := fun u =>
        let u0 := u ⟨0, by decide⟩
        let u1 := u ⟨1, by decide⟩
        ⟨(2 * u0.1 + (u1.1 - 5 * u1.2), 2 * u0.2 + (u1.1 + u1.2)),
         ⟨u0.1 - u0.2 - 3 * u1.2, by omega⟩⟩
      map_add := fun u v => Subtype.ext (by
        dsimp only [z5Ideal, z5FreePow]; apply Prod.ext <;> omega)
      map_smul := fun s u => Subtype.ext (by
        rcases s with ⟨s1, s2⟩
        dsimp only [z5Ideal, z5FreePow, z5Mul]
        apply Prod.ext <;> dsimp only
        · have h5 : ∀ a b : Int, 5 * (a * b) = a * (5 * b) := fun a b => by
            rw [← Int.mul_assoc, Int.mul_comm 5 a, Int.mul_assoc]
          have h2 : ∀ a b : Int, 2 * (a * b) = a * (2 * b) := fun a b => by
            rw [← Int.mul_assoc, Int.mul_comm 2 a, Int.mul_assoc]
          have h52 : ∀ a b : Int, a * (2 * (5 * b)) = 5 * (a * (2 * b)) := fun a b => by
            rw [← Int.mul_assoc 2, Int.mul_comm 2 5, Int.mul_assoc 5, ← h5 a]
          simp only [Int.mul_add, Int.mul_sub]
          rw [h5 s1, h5 s2, h2 s1, h2 s2, h52]; omega
        · have h5 : ∀ a b : Int, 5 * (a * b) = a * (5 * b) := fun a b => by
            rw [← Int.mul_assoc, Int.mul_comm 5 a, Int.mul_assoc]
          have h2 : ∀ a b : Int, 2 * (a * b) = a * (2 * b) := fun a b => by
            rw [← Int.mul_assoc, Int.mul_comm 2 a, Int.mul_assoc]
          simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
          rw [h5 s2, h2 s1, h2 s2]; omega) }
  refine ⟨i, r, ?_⟩
  change Z5Hom.mk _ _ _ = Z5Hom.mk _ _ _
  congr 1; funext ⟨⟨xa, xb⟩, ⟨k, hk⟩⟩
  apply Subtype.ext; apply Prod.ext <;> dsimp only [z5ModCat, i, r] <;> simp only [↓reduceIte, Nat.one_ne_zero] <;> omega

private lemma int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat k => exact Int.ofNat_nonneg (k * k)
  | negSucc k =>
    have : Int.negSucc k * Int.negSucc k = Int.ofNat ((k + 1) * (k + 1)) := rfl
    rw [this]; exact Int.ofNat_nonneg _

private lemma z5Ideal_not_free (n : Nat) : ¬ IsIso z5ModCat z5Ideal (z5FreePow n) := by
  intro ⟨f, g, hgf, hfg⟩
  have hgf_fun : ∀ x, g.toFun (f.toFun x) = x := fun x => congrFun (congrArg Z5Hom.toFun hgf) x
  have hfg_fun : ∀ y, f.toFun (g.toFun y) = y := fun y => congrFun (congrArg Z5Hom.toFun hfg) y
  match n with
  | 0 =>
    let x2 : z5Ideal.ab.Carrier := ⟨(2, 0), ⟨1, by decide⟩⟩
    have hfx : f.toFun x2 = (z5FreePow 0).ab.zero := funext fun i => Fin.elim0 i
    have hgx := congrArg g.toFun hfx
    rw [hgf_fun] at hgx
    have hg0 : g.toFun (z5FreePow 0).ab.zero = z5Ideal.ab.zero := by
      let gh : AbHom (z5FreePow 0).ab z5Ideal.ab := { toFun := g.toFun, map_add := g.map_add }
      exact abHom_map_zero gh
    rw [hg0] at hgx
    have h20 := congrArg (fun p : z5Ideal.ab.Carrier => p.1.1) hgx
    dsimp only [x2, z5Ideal] at h20; omega
  | 1 =>
    -- g (fun _ => (1, 0)) = (a, b) generates z5Ideal; norm N(a, b) = a^2 + 5b^2 divides 4 and 6, impossible!
    rcases hgen : g.toFun (fun _ => (1, 0)) with ⟨⟨a, b⟩, ⟨kg, hkg⟩⟩
    have hmul : ∀ u : Z5, g.toFun (fun _ => u) = z5Ideal.smul u ⟨(a, b), ⟨kg, hkg⟩⟩ := by
      intro u
      have hu : (fun _ : Fin 1 => u) = (z5FreePow 1).smul u (fun _ => (1, 0)) := by
        funext _; dsimp only [z5FreePow, z5Mul]; apply Prod.ext <;> omega
      conv => lhs; rw [hu]
      exact (g.map_smul u (fun _ => (1, 0))).trans (by rw [hgen])
    let x2 : z5Ideal.ab.Carrier := ⟨(2, 0), ⟨1, by decide⟩⟩
    let x11 : z5Ideal.ab.Carrier := ⟨(1, 1), ⟨0, by decide⟩⟩
    let u := f.toFun x2 ⟨0, by decide⟩
    let v := f.toFun x11 ⟨0, by decide⟩
    have hu : z5Mul u (a, b) = (2, 0) := by
      have h1 := hgf_fun x2
      have hfu : f.toFun x2 = fun _ => u := funext fun i => by
        have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); subst hi; rfl
      rw [hfu, hmul] at h1
      exact congrArg Subtype.val h1
    have hv : z5Mul v (a, b) = (1, 1) := by
      have h1 := hgf_fun x11
      have hfv : f.toFun x11 = fun _ => v := funext fun i => by
        have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); subst hi; rfl
      rw [hfv, hmul] at h1
      exact congrArg Subtype.val h1
    let norm (p : Z5) : Int := p.1 * p.1 + 5 * (p.2 * p.2)
    have hnorm_mul : ∀ p q : Z5, norm (z5Mul p q) = norm p * norm q := by
      intro ⟨p1, p2⟩ ⟨q1, q2⟩
      dsimp only [norm, z5Mul]
      have h1 : (p1 * q1 - 5 * (p2 * q2)) * (p1 * q1 - 5 * (p2 * q2)) +
          5 * ((p1 * q2 + p2 * q1) * (p1 * q2 + p2 * q1)) =
          (p1 * p1 + 5 * (p2 * p2)) * (q1 * q1 + 5 * (q2 * q2)) := by
        have hcomm : ∀ x y z w : Int, (x * y) * (z * w) = (x * z) * (y * w) := fun x y z w => by
          rw [Int.mul_assoc, ← Int.mul_assoc y, Int.mul_comm y z, Int.mul_assoc z, ← Int.mul_assoc]
        have h5 : ∀ x y : Int, 5 * (x * y) = x * (5 * y) := fun x y => by
          rw [← Int.mul_assoc, Int.mul_comm 5 x, Int.mul_assoc]
        simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
        rw [hcomm p1 q1 p1 q1, hcomm p1 q2 p1 q2, hcomm p2 q1 p2 q1,
            hcomm p1 q2 p2 q1, hcomm p2 q1 p1 q2,
            Int.mul_comm p2 p1, Int.mul_comm q2 q1]
        have h5a : 5 * (p1 * p1 * (q2 * q2)) = p1 * p1 * (5 * (q2 * q2)) := h5 _ _
        have h5b : 5 * (p2 * p2 * (q1 * q1)) = 5 * (p2 * p2) * (q1 * q1) := (Int.mul_assoc 5 _ _).symm
        have h5c : 5 * (p2 * p2) * (5 * (q2 * q2)) = 25 * (p2 * p2 * (q2 * q2)) := by
          rw [hcomm 5 (p2 * p2) 5 (q2 * q2)]; rfl
        have h5d : 5 * (p1 * p2 * (q1 * q2)) = p1 * p2 * (5 * (q1 * q2)) := h5 _ _
        have h5e : 5 * (p2 * q2) * (p1 * q1) = p1 * p2 * (5 * (q1 * q2)) := by
          rw [Int.mul_assoc 5, hcomm p2 q2 p1 q1, Int.mul_comm p2 p1, Int.mul_comm q2 q1, h5]
        have h5f : p1 * q1 * (5 * (p2 * q2)) = p1 * p2 * (5 * (q1 * q2)) := by
          rw [← h5, hcomm p1 q1 p2 q2, h5]
        have h5g : 5 * (p2 * q2) * (5 * (p2 * q2)) = 25 * (p2 * p2 * (q2 * q2)) := by
          rw [hcomm 5 (p2 * q2) 5 (p2 * q2), hcomm p2 q2 p2 q2]; rfl
        rw [h5a, h5b, h5c, h5d, h5e, h5f, h5g]; omega
      exact h1
    have hN2 : norm u * norm (a, b) = 4 := by rw [← hnorm_mul, hu]; rfl
    have hN6 : norm v * norm (a, b) = 6 := by rw [← hnorm_mul, hv]; rfl
    have hN_pos : 0 ≤ norm (a, b) := by
      dsimp only [norm]
      have ha2 : 0 ≤ a * a := int_mul_self_nonneg a
      have hb2 : 0 ≤ b * b := int_mul_self_nonneg b
      omega
    have hN_div2 : (norm v - norm u) * norm (a, b) = 2 := by rw [Int.sub_mul, hN6, hN2]; omega
    have hN_le2 : norm (a, b) ≤ 2 := by
      by_cases h1 : norm v - norm u ≤ 0
      · have hle : (norm v - norm u) * norm (a, b) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h1 hN_pos
        omega
      · have hge : 1 ≤ norm v - norm u := by omega
        have hmul_le : 1 * norm (a, b) ≤ (norm v - norm u) * norm (a, b) :=
          Int.mul_le_mul_of_nonneg_right hge hN_pos
        omega
    -- norm (a, b) = a^2 + 5b^2 ≤ 2 implies b = 0 and a ∈ {-1, 0, 1}, contradicting a - b = 2*kg and norm > 0!
    have hb0 : b = 0 := by
      by_cases hb : b = 0
      · exact hb
      · have hb1 : 1 ≤ b * b := by
          cases b with
          | ofNat k =>
            cases k with
            | zero => exact absurd rfl hb
            | succ k =>
              have : Int.ofNat (k + 1) * Int.ofNat (k + 1) = Int.ofNat ((k + 1) * (k + 1)) := rfl
              rw [this]; exact Int.ofNat_le.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
          | negSucc k =>
            have : Int.negSucc k * Int.negSucc k = Int.ofNat ((k + 1) * (k + 1)) := rfl
            rw [this]; exact Int.ofNat_le.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
        have ha2 : 0 ≤ a * a := int_mul_self_nonneg a
        dsimp only [norm] at hN_le2; omega
    subst hb0
    have ha_odd : a = 2 * kg := by omega
    have ha2 : a * a = 4 * (kg * kg) := by
      rw [ha_odd, Int.mul_assoc, ← Int.mul_assoc kg, Int.mul_comm kg 2, Int.mul_assoc 2, ← Int.mul_assoc]; rfl
    dsimp only [norm] at hN_le2 hN2
    have hkg0 : kg = 0 := by
      by_cases hk : kg = 0
      · exact hk
      · have hk1 : 1 ≤ kg * kg := by
          cases kg with
          | ofNat k =>
            cases k with
            | zero => exact absurd rfl hk
            | succ k =>
              have : Int.ofNat (k + 1) * Int.ofNat (k + 1) = Int.ofNat ((k + 1) * (k + 1)) := rfl
              rw [this]; exact Int.ofNat_le.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
          | negSucc k =>
            have : Int.negSucc k * Int.negSucc k = Int.ofNat ((k + 1) * (k + 1)) := rfl
            rw [this]; exact Int.ofNat_le.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
        omega
    subst hkg0
    rw [ha_odd] at hN2; simp at hN2
  | k + 2 =>
    -- n ≥ 2: take e0, e1 ∈ R^n; x0 = g e0, x1 = g e1; then g(x1*e0 - x0*e1) = 0, so x0 = x1 = 0, contradicting injectivity of g!
    let e0 : (z5FreePow (k + 2)).ab.Carrier := fun i => if i.val = 0 then (1, 0) else (0, 0)
    let e1 : (z5FreePow (k + 2)).ab.Carrier := fun i => if i.val = 1 then (1, 0) else (0, 0)
    let x0 : Z5 := (g.toFun e0).1
    let x1 : Z5 := (g.toFun e1).1
    let w : (z5FreePow (k + 2)).ab.Carrier :=
      (z5FreePow (k + 2)).ab.add ((z5FreePow (k + 2)).smul x1 e0)
        ((z5FreePow (k + 2)).ab.neg ((z5FreePow (k + 2)).smul x0 e1))
    have hgw : g.toFun w = z5Ideal.ab.zero := by
      dsimp only [w]
      let gh : AbHom (z5FreePow (k + 2)).ab z5Ideal.ab := { toFun := g.toFun, map_add := g.map_add }
      rw [g.map_add]
      have hneg : g.toFun ((z5FreePow (k + 2)).ab.neg ((z5FreePow (k + 2)).smul x0 e1)) =
                  z5Ideal.ab.neg (g.toFun ((z5FreePow (k + 2)).smul x0 e1)) := abHom_map_neg gh _
      rw [hneg, g.map_smul, g.map_smul]
      apply Subtype.ext; apply Prod.ext <;> dsimp only [z5Ideal, z5Mul, x0, x1] <;>
        simp only [Int.mul_comm] <;> omega
    have hw0 : w = (z5FreePow (k + 2)).ab.zero := by
      let fh : AbHom z5Ideal.ab (z5FreePow (k + 2)).ab := { toFun := f.toFun, map_add := f.map_add }
      have h := congrArg f.toFun hgw
      rw [hfg_fun] at h
      have hf0 : f.toFun z5Ideal.ab.zero = (z5FreePow (k + 2)).ab.zero := abHom_map_zero fh
      rw [hf0] at h; exact h
    have hx0 : x0 = (0, 0) := by
      have h1 := congrFun hw0 ⟨1, by omega⟩
      dsimp only [w, e0, e1, z5FreePow, z5Mul] at h1
      simp only [↓reduceIte, Nat.one_ne_zero] at h1
      apply Prod.ext
      · have := congrArg Prod.fst h1; dsimp only at this; omega
      · have := congrArg Prod.snd h1; dsimp only at this; omega
    have hge0 : g.toFun e0 = z5Ideal.ab.zero := Subtype.ext hx0
    have he0_zero : e0 = (z5FreePow (k + 2)).ab.zero := by
      let fh : AbHom z5Ideal.ab (z5FreePow (k + 2)).ab := { toFun := f.toFun, map_add := f.map_add }
      have h := congrArg f.toFun hge0
      rw [hfg_fun] at h
      have hf0 : f.toFun z5Ideal.ab.zero = (z5FreePow (k + 2)).ab.zero := abHom_map_zero fh
      rw [hf0] at h; exact h
    have h10 := congrArg Prod.fst (congrFun he0_zero ⟨0, by omega⟩)
    dsimp only [e0, z5FreePow] at h10; simp only [↓reduceIte] at h10; omega

private lemma part4 :
    IsCompact z5ModCat (z5FreePow 2) ∧
    IsRetract z5ModCat z5Ideal (z5FreePow 2) ∧
    IsCompact z5ModCat z5Ideal ∧
    ∀ n : Nat, ¬ IsIso z5ModCat z5Ideal (z5FreePow n) :=
  ⟨compact_z5Free2, retract_z5Ideal,
   compact_retract z5ModCat z5Ideal (z5FreePow 2) compact_z5Free2 retract_z5Ideal,
   z5Ideal_not_free⟩

end OMA.S_mo_309530

theorem OMA.solution : type_of% @OMA.S_mo_309530.main :=
  ⟨OMA.S_mo_309530.part1, OMA.S_mo_309530.part2, OMA.S_mo_309530.part3, OMA.S_mo_309530.part4⟩

