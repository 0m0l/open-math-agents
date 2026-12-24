import OMAStatements.S_mo_173605

namespace OMA.S_mo_173605

universe u

/-! ### Part 1: Cofibration Pushout Criterion & Double Path Objects -/

private lemma id_isIso (C : Cat.{u}) (X : C.Obj) : IsIso C (C.id X) :=
  ⟨⟨C.id X, C.id_comp _, C.id_comp _⟩⟩

private lemma iso_comp {C : Cat.{u}} {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hf : IsIso C f) (hg : IsIso C g) : IsIso C (C.comp f g) := by
  rcases hf.exists_inv with ⟨f', hff', hf'f⟩
  rcases hg.exists_inv with ⟨g', hgg', hg'g⟩
  refine ⟨⟨C.comp g' f', ?_, ?_⟩⟩
  · rw [C.assoc, ← C.assoc g g' f', hgg', C.id_comp, hff']
  · rw [C.assoc, ← C.assoc f' f g, hf'f, C.id_comp, hg'g]

private lemma pathObj_d0_af {C : Cat.{u}} (cfo : BrownCFO C) (Z : C.Obj) :
    IsAcyclicFib cfo (cfo.pathObj Z).d0 := by
  let PZ := cfo.pathObj Z
  let P := cfo.binProd Z Z
  have hW : cfo.W PZ.obj Z PZ.d0 :=
    cfo.W_two_of_three_right PZ.refl PZ.d0 PZ.refl_w
      (by rw [PZ.d0_refl]; exact cfo.W_iso (C.id Z) (id_isIso C Z))
  -- Show P.fst is a fibration via pullback of Z ⟶ term along Z ⟶ term
  let pb := cfo.pullback_of_fib (cfo.isTerm.toTerm Z) (cfo.isTerm.toTerm Z) (cfo.all_fibrant Z)
  have hpb_f : cfo.F pb.obj Z pb.fst :=
    cfo.F_pullback (cfo.isTerm.toTerm Z) (cfo.isTerm.toTerm Z) (cfo.all_fibrant Z)
  let toPb : C.Hom P.obj pb.obj :=
    pb.lift P.fst P.snd ((cfo.isTerm.uniq P.obj _).trans (cfo.isTerm.uniq P.obj _).symm)
  let fromPb : C.Hom pb.obj P.obj := P.lift pb.fst pb.snd
  have hIso : IsIso C toPb := by
    refine ⟨⟨fromPb, ?_, ?_⟩⟩
    · have h1 : C.comp (C.comp toPb fromPb) P.fst = P.fst := by
        rw [C.assoc, P.lift_fst, pb.lift_fst]
      have h2 : C.comp (C.comp toPb fromPb) P.snd = P.snd := by
        rw [C.assoc, P.lift_snd, pb.lift_snd]
      have hid := P.lift_uniq P.fst P.snd (C.id P.obj) (C.id_comp P.fst) (C.id_comp P.snd)
      exact (P.lift_uniq P.fst P.snd (C.comp toPb fromPb) h1 h2).trans hid.symm
    · have hcomm : C.comp pb.fst (cfo.isTerm.toTerm Z) = C.comp pb.snd (cfo.isTerm.toTerm Z) :=
        pb.comm
      have h1 : C.comp (C.comp fromPb toPb) pb.fst = pb.fst := by
        rw [C.assoc, pb.lift_fst, P.lift_fst]
      have h2 : C.comp (C.comp fromPb toPb) pb.snd = pb.snd := by
        rw [C.assoc, pb.lift_snd, P.lift_snd]
      have hid := pb.lift_uniq pb.fst pb.snd hcomm (C.id pb.obj) (C.id_comp pb.fst) (C.id_comp pb.snd)
      exact (pb.lift_uniq pb.fst pb.snd hcomm (C.comp fromPb toPb) h1 h2).trans hid.symm
  have hfst_f : cfo.F P.obj Z P.fst := by
    have heq : C.comp toPb pb.fst = P.fst := pb.lift_fst _ _ _
    rw [← heq]
    exact cfo.F_comp toPb pb.fst (cfo.F_iso toPb hIso) hpb_f
  have hd0_f : cfo.F PZ.obj Z PZ.d0 := by
    have heq : C.comp (P.lift PZ.d0 PZ.d1) P.fst = PZ.d0 := P.lift_fst PZ.d0 PZ.d1
    rw [← heq]
    exact cfo.F_comp (P.lift PZ.d0 PZ.d1) P.fst PZ.pair_f hfst_f
  exact ⟨hd0_f, hW⟩

private def trivialDoublePathObject {C : Cat.{u}} (cfo : BrownCFO C) (Z : C.Obj) :
    DoublePathObject cfo Z where
  obj := (cfo.pathObj Z).obj
  s2 := C.id (cfo.pathObj Z).obj
  e0 := C.id (cfo.pathObj Z).obj
  e1 := C.id (cfo.pathObj Z).obj
  s2_w := cfo.W_iso (C.id _) (id_isIso C _)
  e0_s2 := C.id_comp _
  e1_s2 := C.id_comp _
  same_d0 := rfl
  same_d1 := rfl
  e0_af := ⟨cfo.F_iso (C.id _) (id_isIso C _), cfo.W_iso (C.id _) (id_isIso C _)⟩

private theorem part1 (C : Cat.{u}) (cfo : BrownCFO C) {A B D : C.Obj}
    (i : C.Hom A B) (g : C.Hom A D) (P : PushoutSquare C i g)
    (hi : IsCofibration cfo i) :
    (∀ (Z : C.Obj) (u : C.Hom B Z) (H : C.Hom A (cfo.pathObj Z).obj),
      C.comp H (cfo.pathObj Z).d0 = C.comp i u →
      ∃ Htilde : C.Hom B (cfo.pathObj Z).obj,
        C.comp i Htilde = H ∧ C.comp Htilde (cfo.pathObj Z).d0 = u) ∧
    (∀ (Z : C.Obj) (u : C.Hom B Z) (v : C.Hom D Z) (H : C.Hom A (cfo.pathObj Z).obj),
      C.comp H (cfo.pathObj Z).d0 = C.comp i u →
      C.comp H (cfo.pathObj Z).d1 = C.comp g v →
      ∃ (w : C.Hom P.obj Z) (Htilde : C.Hom B (cfo.pathObj Z).obj),
        C.comp P.inr w = v ∧ C.comp i Htilde = H ∧
        C.comp Htilde (cfo.pathObj Z).d0 = u ∧ C.comp Htilde (cfo.pathObj Z).d1 = C.comp P.inl w) ∧
    (∀ (Z : C.Obj), Nonempty (DoublePathObject cfo Z)) ∧
    (∀ (Z : C.Obj) (P2Z : DoublePathObject cfo Z)
      (w0 w1 : C.Hom P.obj Z)
      (KB : C.Hom B (cfo.pathObj Z).obj)
      (KD : C.Hom D (cfo.pathObj Z).obj)
      (M : C.Hom A P2Z.obj),
      C.comp KB (cfo.pathObj Z).d0 = C.comp P.inl w0 →
      C.comp KB (cfo.pathObj Z).d1 = C.comp P.inl w1 →
      C.comp KD (cfo.pathObj Z).d0 = C.comp P.inr w0 →
      C.comp KD (cfo.pathObj Z).d1 = C.comp P.inr w1 →
      C.comp M P2Z.e0 = C.comp i KB →
      C.comp M P2Z.e1 = C.comp g KD →
      ∃ K : C.Hom P.obj (cfo.pathObj Z).obj,
        C.comp K (cfo.pathObj Z).d0 = w0 ∧
        C.comp K (cfo.pathObj Z).d1 = w1 ∧
        C.comp P.inr K = KD) := by
  have h1a : ∀ (Z : C.Obj) (u : C.Hom B Z) (H : C.Hom A (cfo.pathObj Z).obj),
      C.comp H (cfo.pathObj Z).d0 = C.comp i u →
      ∃ Htilde : C.Hom B (cfo.pathObj Z).obj,
        C.comp i Htilde = H ∧ C.comp Htilde (cfo.pathObj Z).d0 = u := fun Z u H hH =>
    hi (cfo.pathObj Z).d0 (pathObj_d0_af cfo Z) H u hH.symm
  refine ⟨h1a, ?_, fun Z => ⟨trivialDoublePathObject cfo Z⟩, ?_⟩
  · intro Z u v H h0 h1
    rcases h1a Z u H h0 with ⟨Htilde, hiH, Hd0⟩
    have hcomm : C.comp i (C.comp Htilde (cfo.pathObj Z).d1) = C.comp g v := by
      rw [← C.assoc, hiH, h1]
    let w := P.desc (C.comp Htilde (cfo.pathObj Z).d1) v hcomm
    exact ⟨w, Htilde, P.inr_desc _ _ _, hiH, Hd0, (P.inl_desc _ _ _).symm⟩
  · intro Z P2Z w0 w1 KB KD M hKB0 hKB1 hKD0 hKD1 hMe0 hMe1
    rcases hi P2Z.e0 P2Z.e0_af M KB hMe0.symm with ⟨Mtilde, hiM, hMe⟩
    let KB' := C.comp Mtilde P2Z.e1
    have hcomm : C.comp i KB' = C.comp g KD := by
      dsimp only [KB']; rw [← C.assoc, hiM, hMe1]
    let K := P.desc KB' KD hcomm
    refine ⟨K, ?_, ?_, P.inr_desc _ _ _⟩
    · have hL : C.comp P.inl (C.comp K (cfo.pathObj Z).d0) = C.comp P.inl w0 := by
        rw [← C.assoc, P.inl_desc]; dsimp only [KB']
        rw [C.assoc, ← P2Z.same_d0, ← C.assoc, hMe, hKB0]
      have hR : C.comp P.inr (C.comp K (cfo.pathObj Z).d0) = C.comp P.inr w0 := by
        rw [← C.assoc, P.inr_desc, hKD0]
      have hw0 := P.desc_uniq (C.comp P.inl w0) (C.comp P.inr w0)
        (by rw [← C.assoc, P.comm, C.assoc]) w0 rfl rfl
      exact (P.desc_uniq _ _ _ (C.comp K (cfo.pathObj Z).d0) hL hR).trans hw0.symm
    · have hL : C.comp P.inl (C.comp K (cfo.pathObj Z).d1) = C.comp P.inl w1 := by
        rw [← C.assoc, P.inl_desc]; dsimp only [KB']
        rw [C.assoc, ← P2Z.same_d1, ← C.assoc, hMe, hKB1]
      have hR : C.comp P.inr (C.comp K (cfo.pathObj Z).d1) = C.comp P.inr w1 := by
        rw [← C.assoc, P.inr_desc, hKD1]
      have hw1 := P.desc_uniq (C.comp P.inl w1) (C.comp P.inr w1)
        (by rw [← C.assoc, P.comm, C.assoc]) w1 rfl rfl
      exact (P.desc_uniq _ _ _ (C.comp K (cfo.pathObj Z).d1) hL hR).trans hw1.symm

/-! ### Part 2: Automatic Binary Homotopy Coproducts -/

private theorem part2 (C : Cat.{u}) (cfo : BrownCFO C) {B D : C.Obj} (S : BinaryCoprod C B D)
    (Z : C.Obj) (w0 w1 : C.Hom S.obj Z) :
    (∃ K : C.Hom S.obj (cfo.pathObj Z).obj,
      C.comp K (cfo.pathObj Z).d0 = w0 ∧ C.comp K (cfo.pathObj Z).d1 = w1) ↔
    ((∃ KB : C.Hom B (cfo.pathObj Z).obj,
      C.comp KB (cfo.pathObj Z).d0 = C.comp S.inl w0 ∧
      C.comp KB (cfo.pathObj Z).d1 = C.comp S.inl w1) ∧
     (∃ KD : C.Hom D (cfo.pathObj Z).obj,
      C.comp KD (cfo.pathObj Z).d0 = C.comp S.inr w0 ∧
      C.comp KD (cfo.pathObj Z).d1 = C.comp S.inr w1)) := by
  constructor
  · rintro ⟨K, h0, h1⟩
    exact ⟨⟨C.comp S.inl K, by rw [C.assoc, h0], by rw [C.assoc, h1]⟩,
           ⟨C.comp S.inr K, by rw [C.assoc, h0], by rw [C.assoc, h1]⟩⟩
  · rintro ⟨⟨KB, hB0, hB1⟩, ⟨KD, hD0, hD1⟩⟩
    refine ⟨S.desc KB KD, ?_, ?_⟩
    · have hw0 := S.desc_uniq (C.comp S.inl w0) (C.comp S.inr w0) w0 rfl rfl
      exact (S.desc_uniq _ _ (C.comp (S.desc KB KD) (cfo.pathObj Z).d0)
        (by rw [← C.assoc, S.inl_desc, hB0]) (by rw [← C.assoc, S.inr_desc, hD0])).trans hw0.symm
    · have hw1 := S.desc_uniq (C.comp S.inl w1) (C.comp S.inr w1) w1 rfl rfl
      exact (S.desc_uniq _ _ (C.comp (S.desc KB KD) (cfo.pathObj Z).d1)
        (by rw [← C.assoc, S.inl_desc, hB1]) (by rw [← C.assoc, S.inr_desc, hD1])).trans hw1.symm

/-! ### Part 3: Homotopical Colimit Criterion (Gabriel–Zisman Localization) -/

private lemma locZigZag_append_nil {C : Cat.{u}} {W : ∀ (X Y : C.Obj), C.Hom X Y → Prop}
    {X Y : C.Obj} (p : LocZigZag C W X Y) : p.append (.nil Y) = p := by
  induction p with
  | nil _ => rfl
  | fwd f r ih => dsimp only [LocZigZag.append]; rw [ih]
  | bwd w hw r ih => dsimp only [LocZigZag.append]; rw [ih]

private lemma locZigZag_append_assoc {C : Cat.{u}} {W : ∀ (X Y : C.Obj), C.Hom X Y → Prop}
    {W₀ X Y Z : C.Obj} (p : LocZigZag C W W₀ X) (q : LocZigZag C W X Y) (r : LocZigZag C W Y Z) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | fwd f s ih => dsimp only [LocZigZag.append]; rw [ih]
  | bwd w hw s ih => dsimp only [LocZigZag.append]; rw [ih]

private lemma locHom_id_comp {C : Cat.{u}} {W : ∀ (X Y : C.Obj), C.Hom X Y → Prop}
    {X Y : C.Obj} (p : LocHom C W X Y) :
    LocHom.comp (Quot.mk (@LocRel C W X X) (.nil X)) p = p :=
  Quot.inductionOn p fun _ => rfl

private lemma locHom_comp_id {C : Cat.{u}} {W : ∀ (X Y : C.Obj), C.Hom X Y → Prop}
    {X Y : C.Obj} (p : LocHom C W X Y) :
    LocHom.comp p (Quot.mk (@LocRel C W Y Y) (.nil Y)) = p :=
  Quot.inductionOn p fun p' => congrArg (Quot.mk _) (locZigZag_append_nil p')

private lemma locHom_assoc {C : Cat.{u}} {W : ∀ (X Y : C.Obj), C.Hom X Y → Prop}
    {W₀ X Y Z : C.Obj} (p : LocHom C W W₀ X) (q : LocHom C W X Y) (r : LocHom C W Y Z) :
    LocHom.comp (LocHom.comp p q) r = LocHom.comp p (LocHom.comp q r) :=
  Quot.inductionOn p fun p' => Quot.inductionOn q fun q' => Quot.inductionOn r fun r' =>
    congrArg (Quot.mk _) (locZigZag_append_assoc p' q' r')

private lemma locHom_ofHom_comp {C : Cat.{u}} {W : ∀ (X Y : C.Obj), C.Hom X Y → Prop}
    {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    LocHom.comp (LocHom.ofHom (W := W) f) (LocHom.ofHom (W := W) g) =
      LocHom.ofHom (W := W) (C.comp f g) :=
  Quot.sound (LocRel.comp_eq f g)

private lemma locHom_ofHom_id {C : Cat.{u}} {W : ∀ (X Y : C.Obj), C.Hom X Y → Prop} (X : C.Obj) :
    LocHom.ofHom (W := W) (C.id X) = Quot.mk (@LocRel C W X X) (.nil X) :=
  Quot.sound (LocRel.id_eq)

private def locZigZag_map {A B : Cat.{u}}
    {WA : ∀ (X Y : A.Obj), A.Hom X Y → Prop}
    {WB : ∀ (X Y : B.Obj), B.Hom X Y → Prop}
    (F : Functor A B) (hF : ∀ {X Y : A.Obj} (w : A.Hom X Y), WA X Y w → WB (F.obj X) (F.obj Y) (F.map w))
    {X Y : A.Obj} : LocZigZag A WA X Y → LocZigZag B WB (F.obj X) (F.obj Y)
  | .nil X => .nil (F.obj X)
  | .fwd f r => .fwd (F.map f) (locZigZag_map F hF r)
  | .bwd w hw r => .bwd (F.map w) (hF w hw) (locZigZag_map F hF r)

private lemma locZigZag_map_append {A B : Cat.{u}}
    {WA : ∀ (X Y : A.Obj), A.Hom X Y → Prop}
    {WB : ∀ (X Y : B.Obj), B.Hom X Y → Prop}
    (F : Functor A B) (hF : ∀ {X Y : A.Obj} (w : A.Hom X Y), WA X Y w → WB (F.obj X) (F.obj Y) (F.map w))
    {X Y Z : A.Obj} (p : LocZigZag A WA X Y) (q : LocZigZag A WA Y Z) :
    locZigZag_map F hF (p.append q) = (locZigZag_map F hF p).append (locZigZag_map F hF q) := by
  induction p with
  | nil _ => rfl
  | fwd f r ih => dsimp only [LocZigZag.append, locZigZag_map]; rw [ih]
  | bwd w hw r ih => dsimp only [LocZigZag.append, locZigZag_map]; rw [ih]

private lemma locRel_map {A B : Cat.{u}}
    {WA : ∀ (X Y : A.Obj), A.Hom X Y → Prop}
    {WB : ∀ (X Y : B.Obj), B.Hom X Y → Prop}
    (F : Functor A B) (hF : ∀ {X Y : A.Obj} (w : A.Hom X Y), WA X Y w → WB (F.obj X) (F.obj Y) (F.map w))
    {X Y : A.Obj} {p q : LocZigZag A WA X Y} (h : LocRel A WA p q) :
    LocRel B WB (locZigZag_map F hF p) (locZigZag_map F hF q) := by
  induction h with
  | refl p => exact LocRel.refl _
  | symm _ ih => exact LocRel.symm ih
  | trans _ _ ih1 ih2 => exact LocRel.trans ih1 ih2
  | id_eq => dsimp only [locZigZag_map]; rw [F.map_id]; exact LocRel.id_eq
  | comp_eq f g => dsimp only [locZigZag_map]; rw [F.map_comp]; exact LocRel.comp_eq _ _
  | inv_right w hw => exact LocRel.inv_right _ _
  | inv_left w hw => exact LocRel.inv_left _ _
  | congr_append _ _ ih1 ih2 =>
    rw [locZigZag_map_append, locZigZag_map_append]
    exact LocRel.congr_append ih1 ih2

private def locHom_map {A B : Cat.{u}}
    {WA : ∀ (X Y : A.Obj), A.Hom X Y → Prop}
    {WB : ∀ (X Y : B.Obj), B.Hom X Y → Prop}
    (F : Functor A B) (hF : ∀ {X Y : A.Obj} (w : A.Hom X Y), WA X Y w → WB (F.obj X) (F.obj Y) (F.map w))
    {X Y : A.Obj} (p : LocHom A WA X Y) : LocHom B WB (F.obj X) (F.obj Y) :=
  Quot.liftOn p (fun p' => Quot.mk (@LocRel B WB _ _) (locZigZag_map F hF p'))
    (fun _ _ h => Quot.sound (locRel_map F hF h))

private lemma locHom_map_comp {A B : Cat.{u}}
    {WA : ∀ (X Y : A.Obj), A.Hom X Y → Prop}
    {WB : ∀ (X Y : B.Obj), B.Hom X Y → Prop}
    (F : Functor A B) (hF : ∀ {X Y : A.Obj} (w : A.Hom X Y), WA X Y w → WB (F.obj X) (F.obj Y) (F.map w))
    {X Y Z : A.Obj} (p : LocHom A WA X Y) (q : LocHom A WA Y Z) :
    locHom_map F hF (LocHom.comp p q) = LocHom.comp (locHom_map F hF p) (locHom_map F hF q) :=
  Quot.inductionOn p fun p' => Quot.inductionOn q fun q' =>
    congrArg (Quot.mk _) (locZigZag_map_append F hF p' q')

private def part3 (C : Cat.{u}) (cfo : BrownCFO C) (J : Cat.{0}) (adj : ColimitAdjunction C J)
    (hL : ∀ {D₁ D₂ : (DiagramCat C J).Obj} (η : (DiagramCat C J).Hom D₁ D₂),
      LevelwiseW cfo J D₁ D₂ η → cfo.W (adj.colim.obj D₁) (adj.colim.obj D₂) (adj.colim.map η)) :
    LocalizedAdjunction (DiagramCat C J) (LevelwiseW cfo J) C cfo.W adj.colim (constFunctor C J) :=
  let hR : ∀ {X Y : C.Obj} (w : C.Hom X Y), cfo.W X Y w →
      LevelwiseW cfo J ((constFunctor C J).obj X) ((constFunctor C J).obj Y) ((constFunctor C J).map w) :=
    fun _ hw _ => hw
  { L_map := locHom_map adj.colim hL
    R_map := locHom_map (constFunctor C J) hR
    L_ofHom := fun _ => rfl
    R_ofHom := fun _ => rfl
    L_id := fun _ => rfl
    L_comp := fun p q => locHom_map_comp adj.colim hL p q
    R_id := fun _ => rfl
    R_comp := fun p q => locHom_map_comp (constFunctor C J) hR p q
    unit := fun D => LocHom.ofHom (adj.unit D)
    counit := fun X => LocHom.ofHom (adj.counit X)
    unit_nat := fun {D₁ D₂} p => Quot.inductionOn p fun p' => by
      induction p' with
      | nil X =>
        exact (locHom_id_comp _).trans (locHom_comp_id _).symm
      | fwd f r ih =>
        let rq : LocHom (DiagramCat C J) (LevelwiseW cfo J) _ _ := Quot.mk _ r
        have ih' : LocHom.comp rq (LocHom.ofHom (adj.unit _)) =
            LocHom.comp (LocHom.ofHom (adj.unit _)) (locHom_map (constFunctor C J) hR (locHom_map adj.colim hL rq)) := ih rq
        change LocHom.comp (LocHom.comp (LocHom.ofHom f) rq) (LocHom.ofHom (adj.unit _)) =
          LocHom.comp (LocHom.ofHom (adj.unit _))
            (locHom_map (constFunctor C J) hR (locHom_map adj.colim hL (LocHom.comp (LocHom.ofHom f) rq)))
        rw [locHom_assoc, ih', locHom_map_comp, locHom_map_comp, ← locHom_assoc, ← locHom_assoc]
        apply congrArg (fun x => LocHom.comp x _)
        change LocHom.comp (LocHom.ofHom f) (LocHom.ofHom (adj.unit _)) =
          LocHom.comp (LocHom.ofHom (adj.unit _)) (LocHom.ofHom ((constFunctor C J).map (adj.colim.map f)))
        rw [locHom_ofHom_comp, locHom_ofHom_comp, adj.unit_nat f]
      | bwd w hw r ih =>
        let wb : LocHom (DiagramCat C J) (LevelwiseW cfo J) _ _ := Quot.mk _ (.bwd w hw (.nil _))
        let rq : LocHom (DiagramCat C J) (LevelwiseW cfo J) _ _ := Quot.mk _ r
        have ih' : LocHom.comp rq (LocHom.ofHom (adj.unit _)) =
            LocHom.comp (LocHom.ofHom (adj.unit _)) (locHom_map (constFunctor C J) hR (locHom_map adj.colim hL rq)) := ih rq
        let RLwb := locHom_map (constFunctor C J) hR (locHom_map adj.colim hL wb)
        have hstep : LocHom.comp wb (LocHom.ofHom (adj.unit _)) = LocHom.comp (LocHom.ofHom (adj.unit _)) RLwb := by
          have hfwd : LocHom.comp (LocHom.ofHom (W := LevelwiseW cfo J) w) (LocHom.ofHom (adj.unit _)) =
              LocHom.comp (LocHom.ofHom (adj.unit _)) (LocHom.ofHom ((constFunctor C J).map (adj.colim.map w))) := by
            rw [locHom_ofHom_comp, locHom_ofHom_comp, adj.unit_nat w]
          have hinvL : LocHom.comp wb (LocHom.ofHom w) = Quot.mk _ (.nil _) :=
            Quot.sound (LocRel.inv_left w hw)
          have hinvR : LocHom.comp (LocHom.ofHom ((constFunctor C J).map (adj.colim.map w))) RLwb = Quot.mk _ (.nil _) :=
            Quot.sound (LocRel.inv_right _ (hR _ (hL w hw)))
          calc LocHom.comp wb (LocHom.ofHom (adj.unit _))
              = LocHom.comp (LocHom.comp wb (LocHom.ofHom (adj.unit _))) (Quot.mk _ (.nil _)) := (locHom_comp_id _).symm
            _ = LocHom.comp (LocHom.comp wb (LocHom.ofHom (adj.unit _)))
                  (LocHom.comp (LocHom.ofHom ((constFunctor C J).map (adj.colim.map w))) RLwb) := by rw [hinvR]
            _ = LocHom.comp wb (LocHom.comp (LocHom.comp (LocHom.ofHom (adj.unit _))
                  (LocHom.ofHom ((constFunctor C J).map (adj.colim.map w)))) RLwb) := by rw [locHom_assoc, locHom_assoc]
            _ = LocHom.comp wb (LocHom.comp (LocHom.comp (LocHom.ofHom w) (LocHom.ofHom (adj.unit _))) RLwb) := by rw [hfwd]
            _ = LocHom.comp (LocHom.comp (LocHom.comp wb (LocHom.ofHom w)) (LocHom.ofHom (adj.unit _))) RLwb := by
                  rw [← locHom_assoc, ← locHom_assoc]
            _ = LocHom.comp (LocHom.ofHom (adj.unit _)) RLwb := by rw [hinvL, locHom_id_comp]
        change LocHom.comp (LocHom.comp wb rq) (LocHom.ofHom (adj.unit _)) =
          LocHom.comp (LocHom.ofHom (adj.unit _))
            (locHom_map (constFunctor C J) hR (locHom_map adj.colim hL (LocHom.comp wb rq)))
        rw [locHom_assoc, ih', locHom_map_comp, locHom_map_comp, ← locHom_assoc, ← locHom_assoc, hstep]
    counit_nat := fun {X₁ X₂} q => Quot.inductionOn q fun q' => by
      induction q' with
      | nil X =>
        exact (locHom_id_comp _).trans (locHom_comp_id _).symm
      | fwd f r ih =>
        let rq : LocHom C cfo.W _ _ := Quot.mk _ r
        have ih' : LocHom.comp (locHom_map adj.colim hL (locHom_map (constFunctor C J) hR rq))
            (LocHom.ofHom (adj.counit _)) = LocHom.comp (LocHom.ofHom (adj.counit _)) rq := ih rq
        change LocHom.comp
            (locHom_map adj.colim hL (locHom_map (constFunctor C J) hR (LocHom.comp (LocHom.ofHom f) rq)))
            (LocHom.ofHom (adj.counit _)) =
          LocHom.comp (LocHom.ofHom (adj.counit _)) (LocHom.comp (LocHom.ofHom f) rq)
        rw [locHom_map_comp, locHom_map_comp, locHom_assoc, ih', ← locHom_assoc, ← locHom_assoc]
        apply congrArg (fun x => LocHom.comp x _)
        change LocHom.comp (LocHom.ofHom (adj.colim.map ((constFunctor C J).map f))) (LocHom.ofHom (adj.counit _)) =
          LocHom.comp (LocHom.ofHom (adj.counit _)) (LocHom.ofHom f)
        rw [locHom_ofHom_comp, locHom_ofHom_comp, adj.counit_nat f]
      | bwd w hw r ih =>
        let wb : LocHom C cfo.W _ _ := Quot.mk _ (.bwd w hw (.nil _))
        let rq : LocHom C cfo.W _ _ := Quot.mk _ r
        have ih' : LocHom.comp (locHom_map adj.colim hL (locHom_map (constFunctor C J) hR rq))
            (LocHom.ofHom (adj.counit _)) = LocHom.comp (LocHom.ofHom (adj.counit _)) rq := ih rq
        let LRwb := locHom_map adj.colim hL (locHom_map (constFunctor C J) hR wb)
        have hstep : LocHom.comp LRwb (LocHom.ofHom (adj.counit _)) = LocHom.comp (LocHom.ofHom (adj.counit _)) wb := by
          have hfwd : LocHom.comp (LocHom.ofHom (W := cfo.W) (adj.colim.map ((constFunctor C J).map w))) (LocHom.ofHom (adj.counit _)) =
              LocHom.comp (LocHom.ofHom (adj.counit _)) (LocHom.ofHom w) := by
            rw [locHom_ofHom_comp, locHom_ofHom_comp, adj.counit_nat w]
          have hinvL : LocHom.comp LRwb (LocHom.ofHom (adj.colim.map ((constFunctor C J).map w))) = Quot.mk _ (.nil _) :=
            Quot.sound (LocRel.inv_left _ (hL _ (hR w hw)))
          have hinvR : LocHom.comp (LocHom.ofHom w) wb = Quot.mk _ (.nil _) :=
            Quot.sound (LocRel.inv_right w hw)
          calc LocHom.comp LRwb (LocHom.ofHom (adj.counit _))
              = LocHom.comp (LocHom.comp LRwb (LocHom.ofHom (adj.counit _))) (Quot.mk _ (.nil _)) := (locHom_comp_id _).symm
            _ = LocHom.comp (LocHom.comp LRwb (LocHom.ofHom (adj.counit _))) (LocHom.comp (LocHom.ofHom w) wb) := by rw [hinvR]
            _ = LocHom.comp LRwb (LocHom.comp (LocHom.comp (LocHom.ofHom (adj.counit _)) (LocHom.ofHom w)) wb) := by
                  rw [locHom_assoc, locHom_assoc]
            _ = LocHom.comp LRwb (LocHom.comp (LocHom.comp (LocHom.ofHom (adj.colim.map ((constFunctor C J).map w)))
                  (LocHom.ofHom (adj.counit _))) wb) := by rw [← hfwd]
            _ = LocHom.comp (LocHom.comp (LocHom.comp LRwb (LocHom.ofHom (adj.colim.map ((constFunctor C J).map w))))
                  (LocHom.ofHom (adj.counit _))) wb := by rw [← locHom_assoc, ← locHom_assoc]
            _ = LocHom.comp (LocHom.ofHom (adj.counit _)) wb := by rw [hinvL, locHom_id_comp]
        change LocHom.comp
            (locHom_map adj.colim hL (locHom_map (constFunctor C J) hR (LocHom.comp wb rq)))
            (LocHom.ofHom (adj.counit _)) =
          LocHom.comp (LocHom.ofHom (adj.counit _)) (LocHom.comp wb rq)
        rw [locHom_map_comp, locHom_map_comp, locHom_assoc, ih', ← locHom_assoc, ← locHom_assoc, hstep]
    triangle_left := fun D => by
      change LocHom.comp (LocHom.ofHom (adj.colim.map (adj.unit D))) (LocHom.ofHom (adj.counit (adj.colim.obj D))) = _
      rw [locHom_ofHom_comp, adj.triangle_left D, locHom_ofHom_id]
    triangle_right := fun X => by
      change LocHom.comp (LocHom.ofHom (adj.unit ((constFunctor C J).obj X)))
        (LocHom.ofHom ((constFunctor C J).map (adj.counit X))) = _
      rw [locHom_ofHom_comp, adj.triangle_right X, locHom_ofHom_id] }

/-! ### Part 4: `FinGrpd` Brown CFO, Non-Cocompleteness, and Non-Homotopy Pushout -/

/-! #### Finite enumeration helpers (using only `Mathlib.Logic.Basic`) -/

private def finListFilter (n : Nat) (P : Fin n → Prop) [DecidablePred P] : List (Fin n) :=
  let rec go : (k : Nat) → k ≤ n → List (Fin n)
    | 0, _ => []
    | k + 1, hk =>
      let prev := go k (Nat.le_of_succ_le hk)
      let x : Fin n := ⟨k, hk⟩
      if P x then prev ++ [x] else prev
  go n (Nat.le_refl n)

private lemma mem_finListFilter_go (n : Nat) (P : Fin n → Prop) [DecidablePred P]
    (k : Nat) (hk : k ≤ n) (x : Fin n) :
    x ∈ finListFilter.go n P k hk ↔ x.val < k ∧ P x := by
  induction k with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; omega
  | succ r ih =>
    dsimp only [finListFilter.go]
    by_cases hP : P ⟨r, hk⟩
    · rw [if_pos hP, List.mem_append, List.mem_singleton, ih (Nat.le_of_succ_le hk)]
      constructor
      · rintro (⟨hx, hPx⟩ | rfl)
        · exact ⟨Nat.lt_succ_of_lt hx, hPx⟩
        · exact ⟨Nat.lt_succ_self r, hP⟩
      · rintro ⟨hx, hPx⟩
        by_cases hxr : x.val = r
        · right; exact Fin.ext hxr
        · left; exact ⟨by omega, hPx⟩
    · rw [if_neg hP, ih (Nat.le_of_succ_le hk)]
      constructor
      · rintro ⟨hx, hPx⟩; exact ⟨Nat.lt_succ_of_lt hx, hPx⟩
      · rintro ⟨hx, hPx⟩
        have hne : x.val ≠ r := fun heq => hP (by have : x = ⟨r, hk⟩ := Fin.ext heq; exact this ▸ hPx)
        exact ⟨by omega, hPx⟩

private lemma nodup_finListFilter_go (n : Nat) (P : Fin n → Prop) [DecidablePred P]
    (k : Nat) (hk : k ≤ n) :
    ∀ (i j : Nat) (hi : i < (finListFilter.go n P k hk).length)
      (hj : j < (finListFilter.go n P k hk).length),
      (finListFilter.go n P k hk)[i]'hi = (finListFilter.go n P k hk)[j]'hj → i = j := by
  induction k with
  | zero => intro i _ hi; exact absurd hi (Nat.not_lt_zero i)
  | succ r ih =>
    dsimp only [finListFilter.go]
    by_cases hP : P ⟨r, hk⟩
    · simp only [if_pos hP]
      intro i j hi hj hij
      let L := finListFilter.go n P r (Nat.le_of_succ_le hk)
      have hi1 : i < L.length + 1 := by simpa [L] using hi
      have hj1 : j < L.length + 1 := by simpa [L] using hj
      have hlt : ∀ (a : Nat) (ha : a < L.length), (L[a]'ha).val < r := fun a ha =>
        ((mem_finListFilter_go n P r _ (L[a]'ha)).mp (List.getElem_mem ha)).1
      by_cases hiL : i < L.length <;> by_cases hjL : j < L.length
      · have hi' : (L ++ [⟨r, hk⟩])[i]'hi = L[i]'hiL := List.getElem_append_left hiL
        have hj' : (L ++ [⟨r, hk⟩])[j]'hj = L[j]'hjL := List.getElem_append_left hjL
        exact ih (Nat.le_of_succ_le hk) i j hiL hjL (hi'.symm.trans (hij.trans hj'))
      · have hjEq : j = L.length := by omega
        have hi' : (L ++ [⟨r, hk⟩])[i]'hi = L[i]'hiL := List.getElem_append_left hiL
        have hj' : (L ++ [⟨r, hk⟩])[j]'hj = ⟨r, hk⟩ := by simp [hjEq]
        have heq : L[i]'hiL = ⟨r, hk⟩ := hi'.symm.trans (hij.trans hj')
        have := hlt i hiL; rw [heq] at this; dsimp only at this; omega
      · have hiEq : i = L.length := by omega
        have hi' : (L ++ [⟨r, hk⟩])[i]'hi = ⟨r, hk⟩ := by simp [hiEq]
        have hj' : (L ++ [⟨r, hk⟩])[j]'hj = L[j]'hjL := List.getElem_append_left hjL
        have heq : L[j]'hjL = ⟨r, hk⟩ := hj'.symm.trans (hij.symm.trans hi')
        have := hlt j hjL; rw [heq] at this; dsimp only at this; omega
      · omega
    · simp only [if_neg hP]
      exact ih (Nat.le_of_succ_le hk)

private lemma mem_finListFilter (n : Nat) (P : Fin n → Prop) [DecidablePred P] (x : Fin n) :
    x ∈ finListFilter n P ↔ P x := by
  dsimp only [finListFilter]
  rw [mem_finListFilter_go]
  exact ⟨fun h => h.2, fun h => ⟨x.isLt, h⟩⟩

private noncomputable def finSubEquiv (n : Nat) (P : Fin n → Prop) [DecidablePred P] :
    { m : Nat // ∃ (toSub : Fin m → { x : Fin n // P x }) (ofSub : { x : Fin n // P x } → Fin m),
      (∀ i, ofSub (toSub i) = i) ∧ (∀ x, toSub (ofSub x) = x) } :=
  let L := finListFilter n P
  let toSub : Fin L.length → { x : Fin n // P x } := fun i =>
    ⟨L[i.val]'i.isLt, (mem_finListFilter n P _).mp (List.getElem_mem i.isLt)⟩
  have hsurj : ∀ y : { x : Fin n // P x }, ∃ i : Fin L.length, toSub i = y := fun ⟨x, hx⟩ => by
    have hmem : x ∈ L := (mem_finListFilter n P x).mpr hx
    rcases List.getElem_of_mem hmem with ⟨idx, hlt, heq⟩
    exact ⟨⟨idx, hlt⟩, Subtype.ext heq⟩
  let ofSub : { x : Fin n // P x } → Fin L.length := fun y => Classical.choose (hsurj y)
  ⟨L.length, toSub, ofSub,
   fun i => by
     have h := Classical.choose_spec (hsurj (toSub i))
     exact Fin.ext (nodup_finListFilter_go n P n (Nat.le_refl n) (ofSub (toSub i)).val i.val (ofSub (toSub i)).isLt i.isLt (congrArg Subtype.val h)),
   fun y => Classical.choose_spec (hsurj y)⟩

private def finProdEncode {a b : Nat} (p : Fin a × Fin b) : Fin (a * b) :=
  ⟨p.1.val * b + p.2.val, by
    have h1 : p.1.val + 1 ≤ a := p.1.isLt
    have h2 : p.2.val < b := p.2.isLt
    have h3 : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    have h4 : (p.1.val + 1) * b = p.1.val * b + b := Nat.succ_mul p.1.val b
    omega⟩

private def finProdDecode {a b : Nat} (k : Fin (a * b)) : Fin a × Fin b :=
  have hb : 0 < b := by
    by_cases h : b = 0
    · exfalso; subst h; simp at k; exact Nat.not_lt_zero _ k.isLt
    · omega
  (⟨k.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ k.isLt)⟩,
   ⟨k.val % b, Nat.mod_lt _ hb⟩)

private lemma finProd_decode_encode {a b : Nat} (p : Fin a × Fin b) :
    finProdDecode (finProdEncode p) = p := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
  apply Prod.ext
  · apply Fin.ext; dsimp only [finProdDecode, finProdEncode]
    rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
  · apply Fin.ext; dsimp only [finProdDecode, finProdEncode]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

private lemma finProd_encode_decode {a b : Nat} (k : Fin (a * b)) :
    finProdEncode (finProdDecode k) = k := by
  apply Fin.ext; dsimp only [finProdEncode, finProdDecode]
  rw [Nat.mul_comm, Nat.div_add_mod]

/-! #### Basic groupoid functor lemmas -/

private lemma finGrpd_ext {G H : FinGrpdObj} (F₁ F₂ : FinGrpdFunctor G H)
    (hObj : ∀ x, F₁.onObj x = F₂.onObj x)
    (hHom : ∀ {x y : Fin G.objCard} (f : Fin (G.homCard x y)),
      Eq.ndrec (motive := fun a => Fin (H.homCard a (F₂.onObj y)))
        (Eq.ndrec (motive := fun b => Fin (H.homCard (F₁.onObj x) b)) (F₁.onHom f) (hObj y))
        (hObj x) = F₂.onHom f) : F₁ = F₂ := by
  cases F₁ with
  | mk o1 m1 _ _ =>
    cases F₂ with
    | mk o2 m2 _ _ =>
      have ho : o1 = o2 := funext hObj
      subst ho
      have hm : @m1 = @m2 := by
        funext x y f
        exact hHom f
      subst hm
      rfl

private lemma finGrpd_map_inv {G H : FinGrpdObj} (F : FinGrpdFunctor G H)
    {x y : Fin G.objCard} (f : Fin (G.homCard x y)) :
    F.onHom (G.inv f) = H.inv (F.onHom f) := by
  have h1 : H.comp (F.onHom (G.inv f)) (F.onHom f) = H.id (F.onObj y) := by
    rw [← F.map_comp, G.inv_comp, F.map_id]
  calc F.onHom (G.inv f)
      = H.comp (F.onHom (G.inv f)) (H.id (F.onObj x)) := (H.comp_id _).symm
    _ = H.comp (F.onHom (G.inv f)) (H.comp (F.onHom f) (H.inv (F.onHom f))) := by rw [H.comp_inv]
    _ = H.comp (H.comp (F.onHom (G.inv f)) (F.onHom f)) (H.inv (F.onHom f)) := (H.assoc _ _ _).symm
    _ = H.comp (H.id (F.onObj y)) (H.inv (F.onHom f)) := by rw [h1]
    _ = H.inv (F.onHom f) := H.id_comp _

private lemma finGrpd_inv_inv {G : FinGrpdObj} {x y : Fin G.objCard} (f : Fin (G.homCard x y)) :
    G.inv (G.inv f) = f := by
  calc G.inv (G.inv f)
      = G.comp (G.inv (G.inv f)) (G.id y) := (G.comp_id _).symm
    _ = G.comp (G.inv (G.inv f)) (G.comp (G.inv f) f) := by rw [G.inv_comp]
    _ = G.comp (G.comp (G.inv (G.inv f)) (G.inv f)) f := (G.assoc _ _ _).symm
    _ = G.comp (G.id x) f := by rw [G.inv_comp]
    _ = f := G.id_comp _

private lemma finGrpd_cancel_left {G : FinGrpdObj} {x y z : Fin G.objCard}
    (f : Fin (G.homCard x y)) (g₁ g₂ : Fin (G.homCard y z))
    (h : G.comp f g₁ = G.comp f g₂) : g₁ = g₂ := by
  have h' := congrArg (G.comp (G.inv f)) h
  rw [← G.assoc, ← G.assoc, G.inv_comp, G.id_comp, G.id_comp] at h'
  exact h'

private lemma finGrpd_cancel_right {G : FinGrpdObj} {x y z : Fin G.objCard}
    (f₁ f₂ : Fin (G.homCard x y)) (g : Fin (G.homCard y z))
    (h : G.comp f₁ g = G.comp f₂ g) : f₁ = f₂ := by
  have h' := congrArg (fun u => G.comp u (G.inv g)) h
  rw [G.assoc, G.assoc, G.comp_inv, G.comp_id, G.comp_id] at h'
  exact h'

private lemma isGrpdEquiv_iso {G H : FinGrpdObj} (F : FinGrpdFunctor G H)
    (hIso : IsIso FinGrpdCat F) : IsGrpdEquiv F := by
  rcases hIso.exists_inv with ⟨E, hFE, hEF⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y f₁ f₂ hf
    have h1 : E.onHom (F.onHom f₁) = E.onHom (F.onHom f₂) := congrArg E.onHom hf
    have hFE' : FinGrpdFunctor.comp F E = FinGrpdCat.id G := hFE
    have hEq : ∀ (T : FinGrpdFunctor G G) (hT : T = FinGrpdCat.id G), T.onHom f₁ = T.onHom f₂ → f₁ = f₂ := by
      intro T hT h; cases hT; exact h
    exact hEq (FinGrpdFunctor.comp F E) hFE' h1
  · intro x y g
    have hEF' : FinGrpdFunctor.comp E F = FinGrpdCat.id H := hEF
    have hFE' : FinGrpdFunctor.comp F E = FinGrpdCat.id G := hFE
    have hx : E.onObj (F.onObj x) = x := congrArg (fun T : FinGrpdFunctor G G => T.onObj x) hFE'
    have hy : E.onObj (F.onObj y) = y := congrArg (fun T : FinGrpdFunctor G G => T.onObj y) hFE'
    let f : Fin (G.homCard x y) :=
      Eq.ndrec (motive := fun b => Fin (G.homCard x b))
        (Eq.ndrec (motive := fun a => Fin (G.homCard a (E.onObj (F.onObj y)))) (E.onHom g) hx)
        hy
    refine ⟨f, ?_⟩
    have hmap : ∀ (G' H' : FinGrpdObj) (F' : FinGrpdFunctor G' H') (E' : FinGrpdFunctor H' G')
        (h1 : FinGrpdFunctor.comp F' E' = FinGrpdCat.id G')
        (h2 : FinGrpdFunctor.comp E' F' = FinGrpdCat.id H')
        (x' y' : Fin G'.objCard) (g' : Fin (H'.homCard (F'.onObj x') (F'.onObj y'))),
        F'.onHom (Eq.ndrec (motive := fun b => Fin (G'.homCard x' b))
          (Eq.ndrec (motive := fun a => Fin (G'.homCard a (E'.onObj (F'.onObj y')))) (E'.onHom g')
            (congrArg (fun T : FinGrpdFunctor G' G' => T.onObj x') h1))
          (congrArg (fun T : FinGrpdFunctor G' G' => T.onObj y') h1)) = g' := by
      intro G' H' F' E' h1 h2 x' y' g'
      have : ∀ (a : Fin G'.objCard) (ha : E'.onObj (F'.onObj x') = a)
          (b : Fin G'.objCard) (hb : E'.onObj (F'.onObj y') = b)
          (u : Fin (G'.homCard (E'.onObj (F'.onObj x')) (E'.onObj (F'.onObj y')))),
          F'.onHom (Eq.ndrec (motive := fun b' => Fin (G'.homCard a b'))
            (Eq.ndrec (motive := fun a' => Fin (G'.homCard a' (E'.onObj (F'.onObj y')))) u ha) hb) =
          Eq.ndrec (motive := fun b' => Fin (H'.homCard (F'.onObj a) (F'.onObj b')))
            (Eq.ndrec (motive := fun a' => Fin (H'.homCard (F'.onObj a') (F'.onObj (E'.onObj (F'.onObj y')))))
              (F'.onHom u) ha) hb := by
        intro a ha b hb u; cases ha; cases hb; rfl
      have htrans2 : ∀ (a1 a2 b1 b2 : Fin G'.objCard) (ha : a1 = a2) (hb : b1 = b2)
          (u : Fin (H'.homCard (F'.onObj a1) (F'.onObj b1))),
          Eq.ndrec (motive := fun b' => Fin (H'.homCard (F'.onObj a2) (F'.onObj b')))
            (Eq.ndrec (motive := fun a' => Fin (H'.homCard (F'.onObj a') (F'.onObj b1))) u ha) hb =
          Eq.ndrec (motive := fun b' => Fin (H'.homCard (F'.onObj a2) b'))
            (Eq.ndrec (motive := fun a' => Fin (H'.homCard a' (F'.onObj b1))) u (congrArg F'.onObj ha))
            (congrArg F'.onObj hb) := by
        intro a1 a2 b1 b2 ha hb u; cases ha; cases hb; rfl
      have hEF_hom : ∀ (K : FinGrpdFunctor H' H') (hK : K = FinGrpdCat.id H'),
          Eq.ndrec (motive := fun b => Fin (H'.homCard (F'.onObj x') b))
            (Eq.ndrec (motive := fun a => Fin (H'.homCard a (K.onObj (F'.onObj y')))) (K.onHom g')
              (congrArg (fun T : FinGrpdFunctor H' H' => T.onObj (F'.onObj x')) hK))
            (congrArg (fun T : FinGrpdFunctor H' H' => T.onObj (F'.onObj y')) hK) = g' := by
        intro K hK; cases hK; rfl
      exact (this x' (congrArg (fun T : FinGrpdFunctor G' G' => T.onObj x') h1)
        y' (congrArg (fun T : FinGrpdFunctor G' G' => T.onObj y') h1) (E'.onHom g')).trans
        ((htrans2 _ _ _ _ (congrArg (fun T : FinGrpdFunctor G' G' => T.onObj x') h1)
          (congrArg (fun T : FinGrpdFunctor G' G' => T.onObj y') h1) (F'.onHom (E'.onHom g'))).trans
          (hEF_hom (FinGrpdFunctor.comp E' F') h2))
    exact hmap G H F E hFE' hEF' x y g
  · intro y
    refine ⟨E.onObj y, ?_⟩
    have hy : F.onObj (E.onObj y) = y := congrArg (fun T : FinGrpdFunctor H H => T.onObj y) hEF
    exact ⟨Eq.ndrec (motive := fun b => Fin (H.homCard (F.onObj (E.onObj y)) b)) (H.id _) hy⟩

private lemma isGrpdEquiv_comp {G H K : FinGrpdObj} (F : FinGrpdFunctor G H) (E : FinGrpdFunctor H K)
    (hF : IsGrpdEquiv F) (hE : IsGrpdEquiv E) : IsGrpdEquiv (FinGrpdFunctor.comp F E) := by
  refine ⟨fun f₁ f₂ h => hF.1 _ _ (hE.1 _ _ h), ?_, ?_⟩
  · intro x y k
    rcases hE.2.1 k with ⟨h, hh⟩
    rcases hF.2.1 h with ⟨f, hf⟩
    exact ⟨f, by dsimp only [FinGrpdFunctor.comp]; rw [hf, hh]⟩
  · intro z
    rcases hE.2.2 z with ⟨y, ⟨γ⟩⟩
    rcases hF.2.2 y with ⟨x, ⟨β⟩⟩
    exact ⟨x, ⟨K.comp (E.onHom β) γ⟩⟩

private lemma isGrpdEquiv_two_of_three_left {G H K : FinGrpdObj}
    (F : FinGrpdFunctor G H) (E : FinGrpdFunctor H K)
    (hE : IsGrpdEquiv E) (hFE : IsGrpdEquiv (FinGrpdFunctor.comp F E)) : IsGrpdEquiv F := by
  refine ⟨fun f₁ f₂ h => hFE.1 _ _ (congrArg E.onHom h), ?_, ?_⟩
  · intro x y h
    rcases hFE.2.1 (E.onHom h) with ⟨f, hf⟩
    exact ⟨f, hE.1 _ _ hf⟩
  · intro y
    rcases hFE.2.2 (E.onObj y) with ⟨x, ⟨γ⟩⟩
    rcases hE.2.1 γ with ⟨β, _⟩
    exact ⟨x, ⟨β⟩⟩

private lemma isGrpdEquiv_two_of_three_right {G H K : FinGrpdObj}
    (F : FinGrpdFunctor G H) (E : FinGrpdFunctor H K)
    (hF : IsGrpdEquiv F) (hFE : IsGrpdEquiv (FinGrpdFunctor.comp F E)) : IsGrpdEquiv E := by
  refine ⟨?_, ?_, ?_⟩
  · intro y₁ y₂ h₁ h₂ heq
    rcases hF.2.2 y₁ with ⟨x₁, ⟨α₁⟩⟩
    rcases hF.2.2 y₂ with ⟨x₂, ⟨α₂⟩⟩
    let u₁ := H.comp α₁ (H.comp h₁ (H.inv α₂))
    let u₂ := H.comp α₁ (H.comp h₂ (H.inv α₂))
    rcases hF.2.1 u₁ with ⟨f₁, hf₁⟩
    rcases hF.2.1 u₂ with ⟨f₂, hf₂⟩
    have hEeq : E.onHom (F.onHom f₁) = E.onHom (F.onHom f₂) := by
      rw [hf₁, hf₂]; dsimp only [u₁, u₂]; rw [E.map_comp, E.map_comp, E.map_comp, E.map_comp, heq]
    have hfeq : f₁ = f₂ := hFE.1 _ _ hEeq
    have hueq : u₁ = u₂ := hf₁.symm.trans ((congrArg F.onHom hfeq).trans hf₂)
    exact finGrpd_cancel_right h₁ h₂ (H.inv α₂) (finGrpd_cancel_left α₁ _ _ hueq)
  · intro y₁ y₂ k
    rcases hF.2.2 y₁ with ⟨x₁, ⟨α₁⟩⟩
    rcases hF.2.2 y₂ with ⟨x₂, ⟨α₂⟩⟩
    let k' := K.comp (E.onHom α₁) (K.comp k (K.inv (E.onHom α₂)))
    rcases hFE.2.1 k' with ⟨f, hf⟩
    refine ⟨H.comp (H.inv α₁) (H.comp (F.onHom f) α₂), ?_⟩
    dsimp only [FinGrpdFunctor.comp] at hf
    rw [E.map_comp, E.map_comp, finGrpd_map_inv, hf]
    dsimp only [k']
    rw [← K.assoc, ← K.assoc, K.inv_comp, K.id_comp, K.assoc, K.inv_comp, K.comp_id]
  · intro z
    rcases hFE.2.2 z with ⟨x, ⟨γ⟩⟩
    exact ⟨F.onObj x, ⟨γ⟩⟩

private lemma isIsofibration_iso {G H : FinGrpdObj} (F : FinGrpdFunctor G H)
    (hIso : IsIso FinGrpdCat F) : IsIsofibration F := by
  rcases hIso.exists_inv with ⟨E, hFE, hEF⟩
  intro x y g
  have hFE' : FinGrpdFunctor.comp F E = FinGrpdCat.id G := hFE
  have hEF' : FinGrpdFunctor.comp E F = FinGrpdCat.id H := hEF
  have hx : E.onObj (F.onObj x) = x := congrArg (fun T : FinGrpdFunctor G G => T.onObj x) hFE'
  have hy : F.onObj (E.onObj y) = y := congrArg (fun T : FinGrpdFunctor H H => T.onObj y) hEF'
  refine ⟨E.onObj y, hy, Eq.ndrec (motive := fun a => Fin (G.homCard a (E.onObj y))) (E.onHom g) hx, ?_⟩
  have haux : ∀ (G' H' : FinGrpdObj) (F' : FinGrpdFunctor G' H') (E' : FinGrpdFunctor H' G')
      (h1 : FinGrpdFunctor.comp F' E' = FinGrpdCat.id G')
      (h2 : FinGrpdFunctor.comp E' F' = FinGrpdCat.id H')
      (x' : Fin G'.objCard) (y' : Fin H'.objCard) (g' : Fin (H'.homCard (F'.onObj x') y')),
      Eq.ndrec (motive := fun b => Fin (H'.homCard (F'.onObj x') b))
        (F'.onHom (Eq.ndrec (motive := fun a => Fin (G'.homCard a (E'.onObj y'))) (E'.onHom g')
          (congrArg (fun T : FinGrpdFunctor G' G' => T.onObj x') h1)))
        (congrArg (fun T : FinGrpdFunctor H' H' => T.onObj y') h2) = g' := by
    intro G' H' F' E' h1 h2 x' y' g'
    have hstep : ∀ (a : Fin G'.objCard) (ha : E'.onObj (F'.onObj x') = a)
        (u : Fin (G'.homCard (E'.onObj (F'.onObj x')) (E'.onObj y'))),
        F'.onHom (Eq.ndrec (motive := fun a' => Fin (G'.homCard a' (E'.onObj y'))) u ha) =
        Eq.ndrec (motive := fun a' => Fin (H'.homCard (F'.onObj a') (F'.onObj (E'.onObj y')))) (F'.onHom u) ha := by
      intro a ha u; cases ha; rfl
    have hxeq : congrArg (fun T : FinGrpdFunctor H' H' => T.onObj (F'.onObj x')) h2 =
        congrArg F'.onObj (congrArg (fun T : FinGrpdFunctor G' G' => T.onObj x') h1) := rfl
    have htrans : ∀ (a b : Fin G'.objCard) (ha : a = b) (c : Fin H'.objCard) (u : Fin (H'.homCard (F'.onObj a) c)),
        Eq.ndrec (motive := fun a' => Fin (H'.homCard (F'.onObj a') c)) u ha =
        Eq.ndrec (motive := fun a' => Fin (H'.homCard a' c)) u (congrArg F'.onObj ha) := by
      intro a b ha c u; cases ha; rfl
    have hEF_hom : ∀ (u v : Fin H'.objCard) (m : Fin (H'.homCard u v)),
        Eq.ndrec (motive := fun b => Fin (H'.homCard u b))
          (Eq.ndrec (motive := fun a => Fin (H'.homCard a (F'.onObj (E'.onObj v)))) (F'.onHom (E'.onHom m))
            (congrArg (fun T : FinGrpdFunctor H' H' => T.onObj u) h2))
          (congrArg (fun T : FinGrpdFunctor H' H' => T.onObj v) h2) = m := by
      intro u v m
      have : ∀ (K : FinGrpdFunctor H' H') (hK : K = FinGrpdCat.id H'),
          Eq.ndrec (motive := fun b => Fin (H'.homCard u b))
            (Eq.ndrec (motive := fun a => Fin (H'.homCard a (K.onObj v))) (K.onHom m)
              (congrArg (fun T : FinGrpdFunctor H' H' => T.onObj u) hK))
            (congrArg (fun T : FinGrpdFunctor H' H' => T.onObj v) hK) = m := by
        intro K hK; cases hK; rfl
      exact this (FinGrpdFunctor.comp E' F') h2
    have hstep1 : Eq.ndrec (motive := fun b => Fin (H'.homCard (F'.onObj x') b))
        (F'.onHom (Eq.ndrec (motive := fun a => Fin (G'.homCard a (E'.onObj y'))) (E'.onHom g')
          (congrArg (fun T : FinGrpdFunctor G' G' => T.onObj x') h1)))
        (congrArg (fun T : FinGrpdFunctor H' H' => T.onObj y') h2) =
      Eq.ndrec (motive := fun b => Fin (H'.homCard (F'.onObj x') b))
        (Eq.ndrec (motive := fun a => Fin (H'.homCard a (F'.onObj (E'.onObj y')))) (F'.onHom (E'.onHom g'))
          (congrArg (fun T : FinGrpdFunctor H' H' => T.onObj (F'.onObj x')) h2))
        (congrArg (fun T : FinGrpdFunctor H' H' => T.onObj y') h2) :=
      congrArg (fun u => Eq.ndrec (motive := fun b => Fin (H'.homCard (F'.onObj x') b)) u (congrArg (fun T : FinGrpdFunctor H' H' => T.onObj y') h2))
        ((hstep x' (congrArg (fun T : FinGrpdFunctor G' G' => T.onObj x') h1) (E'.onHom g')).trans
          (htrans _ _ (congrArg (fun T : FinGrpdFunctor G' G' => T.onObj x') h1) _ _))
    exact hstep1.trans (hEF_hom (F'.onObj x') y' g')
  exact haux G H F E hFE' hEF' x y g

private lemma isIsofibration_comp {G H K : FinGrpdObj} (F : FinGrpdFunctor G H) (E : FinGrpdFunctor H K)
    (hF : IsIsofibration F) (hE : IsIsofibration E) : IsIsofibration (FinGrpdFunctor.comp F E) := by
  intro x z k
  rcases hE (F.onObj x) z k with ⟨y, hEy, h, hh⟩
  rcases hF x y h with ⟨x', hFx', f, hf⟩
  refine ⟨x', by dsimp only [FinGrpdFunctor.comp]; rw [hFx', hEy], f, ?_⟩
  have haux : ∀ (y₁ : Fin H.objCard) (hy₁ : F.onObj x' = y₁)
      (z₁ : Fin K.objCard) (hz₁ : E.onObj y₁ = z₁)
      (f' : Fin (G.homCard x x')) (h' : Fin (H.homCard (F.onObj x) y₁))
      (k' : Fin (K.homCard (E.onObj (F.onObj x)) z₁)),
      Eq.ndrec (motive := fun b => Fin (H.homCard (F.onObj x) b)) (F.onHom f') hy₁ = h' →
      Eq.ndrec (motive := fun c => Fin (K.homCard (E.onObj (F.onObj x)) c)) (E.onHom h') hz₁ = k' →
      Eq.ndrec (motive := fun c => Fin (K.homCard (E.onObj (F.onObj x)) c)) (E.onHom (F.onHom f'))
        ((congrArg E.onObj hy₁).trans hz₁) = k' := by
    intro y₁ hy₁ z₁ hz₁ f' h' k' h1 h2; cases hy₁; cases hz₁; dsimp only at h1 h2 ⊢; rw [h1]; exact h2
  exact haux y hFx' z hEy f h k hf hh

/-! #### Concrete Binary Product, Pullback, and Path Object in `FinGrpdCat` -/

private def finGrpdProdObj (G H : FinGrpdObj) : FinGrpdObj where
  objCard := G.objCard * H.objCard
  homCard p q := G.homCard (finProdDecode p).1 (finProdDecode q).1 * H.homCard (finProdDecode p).2 (finProdDecode q).2
  id p := finProdEncode (G.id (finProdDecode p).1, H.id (finProdDecode p).2)
  comp f g := finProdEncode (G.comp (finProdDecode f).1 (finProdDecode g).1, H.comp (finProdDecode f).2 (finProdDecode g).2)
  inv f := finProdEncode (G.inv (finProdDecode f).1, H.inv (finProdDecode f).2)
  id_comp f := by rw [finProd_decode_encode, G.id_comp, H.id_comp, finProd_encode_decode]
  comp_id f := by rw [finProd_decode_encode, G.comp_id, H.comp_id, finProd_encode_decode]
  assoc f g h := by rw [finProd_decode_encode, finProd_decode_encode, G.assoc, H.assoc]
  inv_comp f := by rw [finProd_decode_encode, G.inv_comp, H.inv_comp]
  comp_inv f := by rw [finProd_decode_encode, G.comp_inv, H.comp_inv]

private def finGrpdBinProd (G H : FinGrpdObj) : BinaryProd FinGrpdCat G H where
  obj := finGrpdProdObj G H
  fst :=
    { onObj := fun p => (finProdDecode p).1
      onHom := fun f => (finProdDecode f).1
      map_id := fun p => by dsimp only [finGrpdProdObj]; rw [finProd_decode_encode]
      map_comp := fun f g => by dsimp only [finGrpdProdObj]; rw [finProd_decode_encode] }
  snd :=
    { onObj := fun p => (finProdDecode p).2
      onHom := fun f => (finProdDecode f).2
      map_id := fun p => by dsimp only [finGrpdProdObj]; rw [finProd_decode_encode]
      map_comp := fun f g => by dsimp only [finGrpdProdObj]; rw [finProd_decode_encode] }
  lift {W} F₁ F₂ :=
    { onObj := fun x => finProdEncode (F₁.onObj x, F₂.onObj x)
      onHom := fun {x y} f =>
        Eq.ndrec (motive := fun q => Fin (G.homCard (finProdDecode (finProdEncode (F₁.onObj x, F₂.onObj x))).1 q.1 *
            H.homCard (finProdDecode (finProdEncode (F₁.onObj x, F₂.onObj x))).2 q.2))
          (Eq.ndrec (motive := fun p => Fin (G.homCard p.1 (F₁.onObj y) * H.homCard p.2 (F₂.onObj y)))
            (finProdEncode (F₁.onHom f, F₂.onHom f))
            (finProd_decode_encode (F₁.onObj x, F₂.onObj x)).symm)
          (finProd_decode_encode (F₁.onObj y, F₂.onObj y)).symm
      map_id := fun x => by
        dsimp only [finGrpdProdObj]
        have haux : ∀ (p : Fin G.objCard × Fin H.objCard) (hp : (F₁.onObj x, F₂.onObj x) = p),
            Eq.ndrec (motive := fun q => Fin (G.homCard p.1 q.1 * H.homCard p.2 q.2))
              (Eq.ndrec (motive := fun p' => Fin (G.homCard p'.1 (F₁.onObj x) * H.homCard p'.2 (F₂.onObj x)))
                (finProdEncode (F₁.onHom (W.id x), F₂.onHom (W.id x))) hp) hp =
            finProdEncode (G.id p.1, H.id p.2) := by
          intro p hp; cases hp; dsimp only; rw [F₁.map_id, F₂.map_id]
        exact haux _ (finProd_decode_encode (F₁.onObj x, F₂.onObj x)).symm
      map_comp := fun {x y z} f g => by
        dsimp only [finGrpdProdObj]
        have haux : ∀ (px py pz : Fin G.objCard × Fin H.objCard)
            (hpx : (F₁.onObj x, F₂.onObj x) = px) (hpy : (F₁.onObj y, F₂.onObj y) = py) (hpz : (F₁.onObj z, F₂.onObj z) = pz),
            Eq.ndrec (motive := fun q => Fin (G.homCard px.1 q.1 * H.homCard px.2 q.2))
              (Eq.ndrec (motive := fun p' => Fin (G.homCard p'.1 (F₁.onObj z) * H.homCard p'.2 (F₂.onObj z)))
                (finProdEncode (F₁.onHom (W.comp f g), F₂.onHom (W.comp f g))) hpx) hpz =
            finProdEncode
              (G.comp (finProdDecode (Eq.ndrec (motive := fun q => Fin (G.homCard px.1 q.1 * H.homCard px.2 q.2))
                (Eq.ndrec (motive := fun p' => Fin (G.homCard p'.1 (F₁.onObj y) * H.homCard p'.2 (F₂.onObj y)))
                  (finProdEncode (F₁.onHom f, F₂.onHom f)) hpx) hpy)).1
                (finProdDecode (Eq.ndrec (motive := fun q => Fin (G.homCard py.1 q.1 * H.homCard py.2 q.2))
                (Eq.ndrec (motive := fun p' => Fin (G.homCard p'.1 (F₁.onObj z) * H.homCard p'.2 (F₂.onObj z)))
                  (finProdEncode (F₁.onHom g, F₂.onHom g)) hpy) hpz)).1,
               H.comp (finProdDecode (Eq.ndrec (motive := fun q => Fin (G.homCard px.1 q.1 * H.homCard px.2 q.2))
                (Eq.ndrec (motive := fun p' => Fin (G.homCard p'.1 (F₁.onObj y) * H.homCard p'.2 (F₂.onObj y)))
                  (finProdEncode (F₁.onHom f, F₂.onHom f)) hpx) hpy)).2
                (finProdDecode (Eq.ndrec (motive := fun q => Fin (G.homCard py.1 q.1 * H.homCard py.2 q.2))
                (Eq.ndrec (motive := fun p' => Fin (G.homCard p'.1 (F₁.onObj z) * H.homCard p'.2 (F₂.onObj z)))
                  (finProdEncode (F₁.onHom g, F₂.onHom g)) hpy) hpz)).2) := by
          intro px py pz hpx hpy hpz; cases hpx; cases hpy; cases hpz
          dsimp only; rw [finProd_decode_encode, finProd_decode_encode, F₁.map_comp, F₂.map_comp]
        exact haux _ _ _ (finProd_decode_encode _).symm (finProd_decode_encode _).symm (finProd_decode_encode _).symm }
  lift_fst {W} F₁ F₂ :=
    finGrpd_ext _ _
      (fun x => by dsimp only [FinGrpdCat, FinGrpdFunctor.comp]; rw [finProd_decode_encode])
      (fun {x y} f => by
        dsimp only [FinGrpdCat, FinGrpdFunctor.comp]
        have haux : ∀ (px py : Fin G.objCard × Fin H.objCard)
            (hpx : (F₁.onObj x, F₂.onObj x) = px) (hpy : (F₁.onObj y, F₂.onObj y) = py),
            Eq.ndrec (motive := fun a => Fin (G.homCard a (F₁.onObj y)))
              (Eq.ndrec (motive := fun b => Fin (G.homCard px.1 b))
                (finProdDecode (Eq.ndrec (motive := fun q => Fin (G.homCard px.1 q.1 * H.homCard px.2 q.2))
                  (Eq.ndrec (motive := fun p' => Fin (G.homCard p'.1 (F₁.onObj y) * H.homCard p'.2 (F₂.onObj y)))
                    (finProdEncode (F₁.onHom f, F₂.onHom f)) hpx) hpy)).1
                (congrArg Prod.fst hpy.symm))
              (congrArg Prod.fst hpx.symm) = F₁.onHom f := by
          intro px py hpx hpy; cases hpx; cases hpy; dsimp only; rw [finProd_decode_encode]
        exact haux _ _ (finProd_decode_encode _).symm (finProd_decode_encode _).symm)
  lift_snd {W} F₁ F₂ :=
    finGrpd_ext _ _
      (fun x => by dsimp only [FinGrpdCat, FinGrpdFunctor.comp]; rw [finProd_decode_encode])
      (fun {x y} f => by
        dsimp only [FinGrpdCat, FinGrpdFunctor.comp]
        have haux : ∀ (px py : Fin G.objCard × Fin H.objCard)
            (hpx : (F₁.onObj x, F₂.onObj x) = px) (hpy : (F₁.onObj y, F₂.onObj y) = py),
            Eq.ndrec (motive := fun a => Fin (H.homCard a (F₂.onObj y)))
              (Eq.ndrec (motive := fun b => Fin (H.homCard px.2 b))
                (finProdDecode (Eq.ndrec (motive := fun q => Fin (G.homCard px.1 q.1 * H.homCard px.2 q.2))
                  (Eq.ndrec (motive := fun p' => Fin (G.homCard p'.1 (F₁.onObj y) * H.homCard p'.2 (F₂.onObj y)))
                    (finProdEncode (F₁.onHom f, F₂.onHom f)) hpx) hpy)).2
                (congrArg Prod.snd hpy.symm))
              (congrArg Prod.snd hpx.symm) = F₂.onHom f := by
          intro px py hpx hpy; cases hpx; cases hpy; dsimp only; rw [finProd_decode_encode]
        exact haux _ _ (finProd_decode_encode _).symm (finProd_decode_encode _).symm)
  lift_uniq {W} F₁ F₂ K h1 h2 := by
    have hK1 : ∀ x, (finProdDecode (K.onObj x)).1 = F₁.onObj x := fun x =>
      congrArg (fun T : FinGrpdFunctor W G => T.onObj x) h1
    have hK2 : ∀ x, (finProdDecode (K.onObj x)).2 = F₂.onObj x := fun x =>
      congrArg (fun T : FinGrpdFunctor W H => T.onObj x) h2
    have hObj : ∀ x, K.onObj x = finProdEncode (F₁.onObj x, F₂.onObj x) := fun x =>
      (finProd_encode_decode (K.onObj x)).symm.trans (congrArg finProdEncode (Prod.ext (hK1 x) (hK2 x)))
    apply finGrpd_ext K _ hObj
    intro x y f
    have hK : ∀ (K' : FinGrpdFunctor W (finGrpdProdObj G H))
        (h1' : FinGrpdFunctor.comp K' ⟨fun p => (finProdDecode p).1, fun f => (finProdDecode f).1,
          fun p => by dsimp only [finGrpdProdObj]; rw [finProd_decode_encode],
          fun f g => by dsimp only [finGrpdProdObj]; rw [finProd_decode_encode]⟩ = F₁)
        (h2' : FinGrpdFunctor.comp K' ⟨fun p => (finProdDecode p).2, fun f => (finProdDecode f).2,
          fun p => by dsimp only [finGrpdProdObj]; rw [finProd_decode_encode],
          fun f g => by dsimp only [finGrpdProdObj]; rw [finProd_decode_encode]⟩ = F₂),
        ∀ (hO : ∀ z, K'.onObj z = finProdEncode (F₁.onObj z, F₂.onObj z)),
        Eq.ndrec (motive := fun a => Fin ((finGrpdProdObj G H).homCard a (finProdEncode (F₁.onObj y, F₂.onObj y))))
          (Eq.ndrec (motive := fun b => Fin ((finGrpdProdObj G H).homCard (K'.onObj x) b)) (K'.onHom f) (hO y))
          (hO x) =
        Eq.ndrec (motive := fun q => Fin (G.homCard (finProdDecode (finProdEncode (F₁.onObj x, F₂.onObj x))).1 q.1 *
            H.homCard (finProdDecode (finProdEncode (F₁.onObj x, F₂.onObj x))).2 q.2))
          (Eq.ndrec (motive := fun p => Fin (G.homCard p.1 (F₁.onObj y) * H.homCard p.2 (F₂.onObj y)))
            (finProdEncode (F₁.onHom f, F₂.onHom f))
            (finProd_decode_encode (F₁.onObj x, F₂.onObj x)).symm)
          (finProd_decode_encode (F₁.onObj y, F₂.onObj y)).symm := by
      intro K' h1' h2' hO
      cases h1'; cases h2'
      dsimp only [FinGrpdFunctor.comp] at hO ⊢
      have hval_ndrec : ∀ {α : Type} {a b : α} (h : a = b) {g : α → Nat} (v : Fin (g a)),
          (Eq.ndrec (motive := fun z => Fin (g z)) v h).val = v.val := by
        intro α a b h g v; cases h; rfl
      apply Fin.ext
      have hL : (Eq.ndrec (motive := fun a => Fin ((finGrpdProdObj G H).homCard a (finProdEncode ((finProdDecode (K'.onObj y)).1, (finProdDecode (K'.onObj y)).2))))
          (Eq.ndrec (motive := fun b => Fin ((finGrpdProdObj G H).homCard (K'.onObj x) b)) (K'.onHom f) (hO y)) (hO x)).val = (K'.onHom f).val :=
        (hval_ndrec (g := fun a => (finGrpdProdObj G H).homCard a (finProdEncode ((finProdDecode (K'.onObj y)).1, (finProdDecode (K'.onObj y)).2))) (hO x) _).trans
          (hval_ndrec (g := fun b => (finGrpdProdObj G H).homCard (K'.onObj x) b) (hO y) _)
      have hR : (Eq.ndrec (motive := fun q => Fin (G.homCard (finProdDecode (finProdEncode ((finProdDecode (K'.onObj x)).1, (finProdDecode (K'.onObj x)).2))).1 q.1 *
            H.homCard (finProdDecode (finProdEncode ((finProdDecode (K'.onObj x)).1, (finProdDecode (K'.onObj x)).2))).2 q.2))
          (Eq.ndrec (motive := fun p => Fin (G.homCard p.1 (finProdDecode (K'.onObj y)).1 * H.homCard p.2 (finProdDecode (K'.onObj y)).2))
            (finProdEncode ((finProdDecode (K'.onHom f)).1, (finProdDecode (K'.onHom f)).2))
            (finProd_decode_encode ((finProdDecode (K'.onObj x)).1, (finProdDecode (K'.onObj x)).2)).symm)
          (finProd_decode_encode ((finProdDecode (K'.onObj y)).1, (finProdDecode (K'.onObj y)).2)).symm).val =
          (finProdEncode ((finProdDecode (K'.onHom f)).1, (finProdDecode (K'.onHom f)).2)).val :=
        (hval_ndrec (g := fun (q : Fin G.objCard × Fin H.objCard) => G.homCard (finProdDecode (finProdEncode ((finProdDecode (K'.onObj x)).1, (finProdDecode (K'.onObj x)).2))).1 q.1 *
            H.homCard (finProdDecode (finProdEncode ((finProdDecode (K'.onObj x)).1, (finProdDecode (K'.onObj x)).2))).2 q.2) _ _).trans
          (hval_ndrec (g := fun (p : Fin G.objCard × Fin H.objCard) => G.homCard p.1 (finProdDecode (K'.onObj y)).1 * H.homCard p.2 (finProdDecode (K'.onObj y)).2) _ _)
      exact hL.trans ((congrArg Fin.val (finProd_encode_decode (K'.onHom f)).symm).trans hR.symm)
    exact hK K h1 h2 hObj

/-! #### Pullback in `FinGrpdCat` -/

set_option maxHeartbeats 1600000 in
private noncomputable def finGrpdPullback {A E B : FinGrpdObj}
    (f : FinGrpdFunctor A B) (p : FinGrpdFunctor E B) : PullbackSquare FinGrpdCat f p :=
  let P_obj : Fin (A.objCard * E.objCard) → Prop := fun k =>
    f.onObj (finProdDecode k).1 = p.onObj (finProdDecode k).2
  let subObj := finSubEquiv (A.objCard * E.objCard) P_obj
  let objN := subObj.1
  let toObj : Fin objN → { k : Fin (A.objCard * E.objCard) // P_obj k } := Classical.choose subObj.2
  let ofObj : { k : Fin (A.objCard * E.objCard) // P_obj k } → Fin objN := Classical.choose (Classical.choose_spec subObj.2)
  have hObj_lr : ∀ i, ofObj (toObj i) = i := (Classical.choose_spec (Classical.choose_spec subObj.2)).1
  have hObj_rl : ∀ x, toObj (ofObj x) = x := (Classical.choose_spec (Classical.choose_spec subObj.2)).2
  let aOf (i : Fin objN) : Fin A.objCard := (finProdDecode (toObj i).1).1
  let eOf (i : Fin objN) : Fin E.objCard := (finProdDecode (toObj i).1).2
  have hcommObj : ∀ i : Fin objN, f.onObj (aOf i) = p.onObj (eOf i) := fun i => (toObj i).2
  let P_hom (i j : Fin objN) : Fin (A.homCard (aOf i) (aOf j) * E.homCard (eOf i) (eOf j)) → Prop := fun m =>
    Eq.ndrec (motive := fun v => Fin (B.homCard (p.onObj (eOf i)) v))
      (Eq.ndrec (motive := fun u => Fin (B.homCard u (f.onObj (aOf j))))
        (f.onHom (finProdDecode m).1) (hcommObj i))
      (hcommObj j) = p.onHom (finProdDecode m).2
  let subHom (i j : Fin objN) := finSubEquiv _ (P_hom i j)
  let homN (i j : Fin objN) := (subHom i j).1
  let toHom (i j : Fin objN) : Fin (homN i j) → { m // P_hom i j m } := Classical.choose (subHom i j).2
  let ofHom (i j : Fin objN) : { m // P_hom i j m } → Fin (homN i j) := Classical.choose (Classical.choose_spec (subHom i j).2)
  have hHom_lr : ∀ i j m, ofHom i j (toHom i j m) = m := fun i j => (Classical.choose_spec (Classical.choose_spec (subHom i j).2)).1
  have hHom_rl : ∀ i j x, toHom i j (ofHom i j x) = x := fun i j => (Classical.choose_spec (Classical.choose_spec (subHom i j).2)).2
  let fa (i j : Fin objN) (m : Fin (homN i j)) : Fin (A.homCard (aOf i) (aOf j)) := (finProdDecode (toHom i j m).1).1
  let fe (i j : Fin objN) (m : Fin (homN i j)) : Fin (E.homCard (eOf i) (eOf j)) := (finProdDecode (toHom i j m).1).2
  have hP_id : ∀ i, P_hom i i (finProdEncode (A.id (aOf i), E.id (eOf i))) := fun i => by
    dsimp only [P_hom]; rw [finProd_decode_encode, f.map_id, p.map_id]
    have h_id_B : ∀ (b1 b2 : Fin B.objCard) (h : b1 = b2),
        Eq.ndrec (motive := fun v => Fin (B.homCard b2 v))
          (Eq.ndrec (motive := fun u => Fin (B.homCard u b1)) (B.id b1) h) h = B.id b2 := by
      intro b1 b2 h; cases h; rfl
    exact h_id_B _ _ (hcommObj i)
  have hP_comp : ∀ {i j k} (m₁ : Fin (homN i j)) (m₂ : Fin (homN j k)),
      P_hom i k (finProdEncode (A.comp (fa i j m₁) (fa j k m₂), E.comp (fe i j m₁) (fe j k m₂))) := by
    intro i j k m₁ m₂
    dsimp only [P_hom]; rw [finProd_decode_encode, f.map_comp, p.map_comp]
    have h_comp_B : ∀ (b1 c1 b2 c2 b3 c3 : Fin B.objCard)
        (hi : b1 = c1) (hj : b2 = c2) (hk : b3 = c3)
        (g1 : Fin (B.homCard b1 b2)) (g2 : Fin (B.homCard b2 b3))
        (q1 : Fin (B.homCard c1 c2)) (q2 : Fin (B.homCard c2 c3)),
        Eq.ndrec (motive := fun v => Fin (B.homCard c1 v)) (Eq.ndrec (motive := fun u => Fin (B.homCard u b2)) g1 hi) hj = q1 →
        Eq.ndrec (motive := fun v => Fin (B.homCard c2 v)) (Eq.ndrec (motive := fun u => Fin (B.homCard u b3)) g2 hj) hk = q2 →
        Eq.ndrec (motive := fun v => Fin (B.homCard c1 v)) (Eq.ndrec (motive := fun u => Fin (B.homCard u b3)) (B.comp g1 g2) hi) hk = B.comp q1 q2 := by
      intro b1 c1 b2 c2 b3 c3 hi hj hk g1 g2 q1 q2 h1 h2; cases hi; cases hj; cases hk; dsimp only at h1 h2 ⊢; rw [h1, h2]
    exact h_comp_B _ _ _ _ _ _ (hcommObj i) (hcommObj j) (hcommObj k)
      (f.onHom (fa i j m₁)) (f.onHom (fa j k m₂)) (p.onHom (fe i j m₁)) (p.onHom (fe j k m₂))
      (toHom i j m₁).2 (toHom j k m₂).2
  have hP_inv : ∀ {i j} (m : Fin (homN i j)),
      P_hom j i (finProdEncode (A.inv (fa i j m), E.inv (fe i j m))) := by
    intro i j m
    dsimp only [P_hom]; rw [finProd_decode_encode, finGrpd_map_inv, finGrpd_map_inv]
    have h_inv_B : ∀ (b1 c1 b2 c2 : Fin B.objCard) (hi : b1 = c1) (hj : b2 = c2)
        (g : Fin (B.homCard b1 b2)) (q : Fin (B.homCard c1 c2)),
        Eq.ndrec (motive := fun v => Fin (B.homCard c1 v)) (Eq.ndrec (motive := fun u => Fin (B.homCard u b2)) g hi) hj = q →
        Eq.ndrec (motive := fun v => Fin (B.homCard c2 v)) (Eq.ndrec (motive := fun u => Fin (B.homCard u b1)) (B.inv g) hj) hi = B.inv q := by
      intro b1 c1 b2 c2 hi hj g q h1; cases hi; cases hj; exact congrArg B.inv h1
    exact h_inv_B _ _ _ _ (hcommObj i) (hcommObj j) (f.onHom (fa i j m)) (p.onHom (fe i j m)) (toHom i j m).2
  have hHom_ext : ∀ {i j} (m₁ m₂ : Fin (homN i j)), fa i j m₁ = fa i j m₂ → fe i j m₁ = fe i j m₂ → m₁ = m₂ := by
    intro i j m₁ m₂ ha he
    rw [← hHom_lr i j m₁, ← hHom_lr i j m₂]
    apply congrArg (ofHom i j)
    apply Subtype.ext
    rw [← finProd_encode_decode (toHom i j m₁).1, ← finProd_encode_decode (toHom i j m₂).1]
    exact congrArg finProdEncode (Prod.ext ha he)
  let pbObj : FinGrpdObj :=
    { objCard := objN
      homCard := homN
      id := fun i => ofHom i i ⟨finProdEncode (A.id (aOf i), E.id (eOf i)), hP_id i⟩
      comp := fun m₁ m₂ => ofHom _ _ ⟨finProdEncode (A.comp (fa _ _ m₁) (fa _ _ m₂), E.comp (fe _ _ m₁) (fe _ _ m₂)), hP_comp m₁ m₂⟩
      inv := fun m => ofHom _ _ ⟨finProdEncode (A.inv (fa _ _ m), E.inv (fe _ _ m)), hP_inv m⟩
      id_comp := fun m => hHom_ext _ _
        (by dsimp only [fa]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, A.id_comp])
        (by dsimp only [fe]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, E.id_comp])
      comp_id := fun m => hHom_ext _ _
        (by dsimp only [fa]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, A.comp_id])
        (by dsimp only [fe]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, E.comp_id])
      assoc := fun m₁ m₂ m₃ => hHom_ext _ _
        (by dsimp only [fa]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, A.assoc])
        (by dsimp only [fe]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, E.assoc])
      inv_comp := fun m => hHom_ext _ _
        (by dsimp only [fa]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, A.inv_comp])
        (by dsimp only [fe]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, E.inv_comp])
      comp_inv := fun m => hHom_ext _ _
        (by dsimp only [fa]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, A.comp_inv])
        (by dsimp only [fe]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, E.comp_inv]) }
  let fstF : FinGrpdFunctor pbObj A :=
    { onObj := aOf
      onHom := fun m => fa _ _ m
      map_id := fun i => by dsimp only [pbObj, fa]; rw [hHom_rl, finProd_decode_encode]
      map_comp := fun m₁ m₂ => by dsimp only [pbObj, fa]; rw [hHom_rl, finProd_decode_encode] }
  let sndF : FinGrpdFunctor pbObj E :=
    { onObj := eOf
      onHom := fun m => fe _ _ m
      map_id := fun i => by dsimp only [pbObj, fe]; rw [hHom_rl, finProd_decode_encode]
      map_comp := fun m₁ m₂ => by dsimp only [pbObj, fe]; rw [hHom_rl, finProd_decode_encode] }
  { obj := pbObj
    fst := fstF
    snd := sndF
    comm := finGrpd_ext _ _ hcommObj (fun {i j} m => by
      have h_swap : ∀ (b1 c1 b2 c2 : Fin B.objCard) (hi : b1 = c1) (hj : b2 = c2)
          (g : Fin (B.homCard b1 b2)) (q : Fin (B.homCard c1 c2)),
          Eq.ndrec (motive := fun v => Fin (B.homCard c1 v)) (Eq.ndrec (motive := fun u => Fin (B.homCard u b2)) g hi) hj = q →
          Eq.ndrec (motive := fun u => Fin (B.homCard u c2)) (Eq.ndrec (motive := fun v => Fin (B.homCard b1 v)) g hj) hi = q := by
        intro b1 c1 b2 c2 hi hj g q h; cases hi; cases hj; exact h
      exact h_swap _ _ _ _ (hcommObj i) (hcommObj j) (f.onHom (fa i j m)) (p.onHom (fe i j m)) (toHom i j m).2)
    lift := fun {W} u v huv =>
      let onObjW : Fin W.objCard → Fin objN := fun w =>
        ofObj ⟨finProdEncode (u.onObj w, v.onObj w), by
          dsimp only [P_obj]; rw [finProd_decode_encode]
          exact congrArg (fun T : FinGrpdFunctor W B => T.onObj w) huv⟩
      have haW : ∀ w, aOf (onObjW w) = u.onObj w := fun w => by
        dsimp only [aOf, onObjW]; rw [hObj_rl, finProd_decode_encode]
      have heW : ∀ w, eOf (onObjW w) = v.onObj w := fun w => by
        dsimp only [eOf, onObjW]; rw [hObj_rl, finProd_decode_encode]
      let uHom {w₁ w₂} (m : Fin (W.homCard w₁ w₂)) : Fin (A.homCard (aOf (onObjW w₁)) (aOf (onObjW w₂))) :=
        Eq.ndrec (motive := fun b => Fin (A.homCard (aOf (onObjW w₁)) b))
          (Eq.ndrec (motive := fun a => Fin (A.homCard a (u.onObj w₂))) (u.onHom m) (haW w₁).symm)
          (haW w₂).symm
      let vHom {w₁ w₂} (m : Fin (W.homCard w₁ w₂)) : Fin (E.homCard (eOf (onObjW w₁)) (eOf (onObjW w₂))) :=
        Eq.ndrec (motive := fun b => Fin (E.homCard (eOf (onObjW w₁)) b))
          (Eq.ndrec (motive := fun a => Fin (E.homCard a (v.onObj w₂))) (v.onHom m) (heW w₁).symm)
          (heW w₂).symm
      have hP_W : ∀ {w₁ w₂} (m : Fin (W.homCard w₁ w₂)),
          P_hom (onObjW w₁) (onObjW w₂) (finProdEncode (uHom m, vHom m)) := by
        intro w₁ w₂ m
        dsimp only [P_hom]; rw [finProd_decode_encode]
        dsimp only [uHom, vHom]
        have hEq : ∀ (T₁ T₂ : FinGrpdFunctor W B) (hT : T₁ = T₂) (w₁ w₂ : Fin W.objCard) (m : Fin (W.homCard w₁ w₂)),
            Eq.ndrec (motive := fun b => Fin (B.homCard (T₂.onObj w₁) b))
              (Eq.ndrec (motive := fun a => Fin (B.homCard a (T₁.onObj w₂))) (T₁.onHom m) (congrArg (fun T => T.onObj w₁) hT))
              (congrArg (fun T => T.onObj w₂) hT) = T₂.onHom m := by
          intro T₁ T₂ hT w₁ w₂ m; cases hT; rfl
        have h_PW : ∀ (a1 a2 : Fin A.objCard) (e1 e2 : Fin E.objCard)
            (h1 : a1 = u.onObj w₁) (h2 : a2 = u.onObj w₂) (h3 : e1 = v.onObj w₁) (h4 : e2 = v.onObj w₂)
            (hc1 : f.onObj a1 = p.onObj e1) (hc2 : f.onObj a2 = p.onObj e2),
            Eq.ndrec (motive := fun b => Fin (B.homCard (p.onObj e1) b))
              (Eq.ndrec (motive := fun a => Fin (B.homCard a (f.onObj a2)))
                (f.onHom (Eq.ndrec (motive := fun b => Fin (A.homCard a1 b))
                  (Eq.ndrec (motive := fun a => Fin (A.homCard a (u.onObj w₂))) (u.onHom m) h1.symm) h2.symm)) hc1) hc2 =
            p.onHom (Eq.ndrec (motive := fun b => Fin (E.homCard e1 b))
              (Eq.ndrec (motive := fun a => Fin (E.homCard a (v.onObj w₂))) (v.onHom m) h3.symm) h4.symm) := by
          intro a1 a2 e1 e2 h1 h2 h3 h4 hc1 hc2
          cases h1; cases h2; cases h3; cases h4
          exact hEq (FinGrpdFunctor.comp u f) (FinGrpdFunctor.comp v p) huv w₁ w₂ m
        exact h_PW _ _ _ _ (haW w₁) (haW w₂) (heW w₁) (heW w₂) (hcommObj (onObjW w₁)) (hcommObj (onObjW w₂))
      { onObj := onObjW
        onHom := fun m => ofHom _ _ ⟨finProdEncode (uHom m, vHom m), hP_W m⟩
        map_id := fun w =>
          have h_id : ∀ (G : FinGrpdObj) (x y : Fin G.objCard) (h : y = x)
              (m : Fin (G.homCard x x)), m = G.id x →
              Eq.ndrec (motive := fun b => Fin (G.homCard y b)) (Eq.ndrec (motive := fun a => Fin (G.homCard a x)) m h.symm) h.symm = G.id y := by
            intro G x y h m hm; cases h; exact hm
          hHom_ext _ _
            (by dsimp only [pbObj, fa, uHom]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode]
                exact h_id A _ _ (haW w) (u.onHom (W.id w)) (u.map_id w))
            (by dsimp only [pbObj, fe, vHom]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode]
                exact h_id E _ _ (heW w) (v.onHom (W.id w)) (v.map_id w))
        map_comp := fun {w₁ w₂ w₃} m₁ m₂ =>
          have h_comp : ∀ (G : FinGrpdObj) (x1 y1 x2 y2 x3 y3 : Fin G.objCard)
              (h1 : y1 = x1) (h2 : y2 = x2) (h3 : y3 = x3)
              (f1 : Fin (G.homCard x1 x2)) (f2 : Fin (G.homCard x2 x3)) (f12 : Fin (G.homCard x1 x3)),
              f12 = G.comp f1 f2 →
              Eq.ndrec (motive := fun b => Fin (G.homCard y1 b)) (Eq.ndrec (motive := fun a => Fin (G.homCard a x3)) f12 h1.symm) h3.symm =
              G.comp (Eq.ndrec (motive := fun b => Fin (G.homCard y1 b)) (Eq.ndrec (motive := fun a => Fin (G.homCard a x2)) f1 h1.symm) h2.symm)
                     (Eq.ndrec (motive := fun b => Fin (G.homCard y2 b)) (Eq.ndrec (motive := fun a => Fin (G.homCard a x3)) f2 h2.symm) h3.symm) := by
            intro G x1 y1 x2 y2 x3 y3 h1 h2 h3 f1 f2 f12 h; cases h1; cases h2; cases h3; exact h
          hHom_ext _ _
            (by dsimp only [pbObj, fa, uHom]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode]
                exact h_comp A _ _ _ _ _ _ (haW w₁) (haW w₂) (haW w₃) (u.onHom m₁) (u.onHom m₂) (u.onHom (W.comp m₁ m₂)) (u.map_comp m₁ m₂))
            (by dsimp only [pbObj, fe, vHom]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode]
                exact h_comp E _ _ _ _ _ _ (heW w₁) (heW w₂) (heW w₃) (v.onHom m₁) (v.onHom m₂) (v.onHom (W.comp m₁ m₂)) (v.map_comp m₁ m₂)) }
    lift_fst := fun {W} u v huv =>
      finGrpd_ext _ _
        (fun w => by dsimp only [FinGrpdCat, FinGrpdFunctor.comp, fstF, aOf]; rw [hObj_rl, finProd_decode_encode])
        (fun {w₁ w₂} m => by
          dsimp only [FinGrpdCat, FinGrpdFunctor.comp, fstF, fa]; rw [hHom_rl]; dsimp only
          have h_f : ∀ (a1 a2 : Fin A.objCard) (h1 : a1 = u.onObj w₁) (h2 : a2 = u.onObj w₂) (mA : Fin (A.homCard (u.onObj w₁) (u.onObj w₂))),
              Eq.ndrec (motive := fun x => Fin (A.homCard x (u.onObj w₂)))
                (Eq.ndrec (motive := fun y => Fin (A.homCard a1 y))
                  (Eq.ndrec (motive := fun y => Fin (A.homCard a1 y))
                    (Eq.ndrec (motive := fun x => Fin (A.homCard x (u.onObj w₂))) mA h1.symm) h2.symm) h2) h1 = mA := by
            intro a1 a2 h1 h2 mA; cases h1; cases h2; rfl
          exact (congrArg (fun x => Eq.ndrec (motive := fun y => Fin (A.homCard y (u.onObj w₂)))
              (Eq.ndrec (motive := fun z => Fin (A.homCard _ z)) x _) _)
              (congrArg Prod.fst (finProd_decode_encode (_, _)))).trans (h_f _ _ _ _ (u.onHom m)))
    lift_snd := fun {W} u v huv =>
      finGrpd_ext _ _
        (fun w => by dsimp only [FinGrpdCat, FinGrpdFunctor.comp, sndF, eOf]; rw [hObj_rl, finProd_decode_encode])
        (fun {w₁ w₂} m => by
          dsimp only [FinGrpdCat, FinGrpdFunctor.comp, sndF, fe]; rw [hHom_rl]; dsimp only
          have h_e : ∀ (e1 e2 : Fin E.objCard) (h1 : e1 = v.onObj w₁) (h2 : e2 = v.onObj w₂) (mE : Fin (E.homCard (v.onObj w₁) (v.onObj w₂))),
              Eq.ndrec (motive := fun x => Fin (E.homCard x (v.onObj w₂)))
                (Eq.ndrec (motive := fun y => Fin (E.homCard e1 y))
                  (Eq.ndrec (motive := fun y => Fin (E.homCard e1 y))
                    (Eq.ndrec (motive := fun x => Fin (E.homCard x (v.onObj w₂))) mE h1.symm) h2.symm) h2) h1 = mE := by
            intro e1 e2 h1 h2 mE; cases h1; cases h2; rfl
          exact (congrArg (fun x => Eq.ndrec (motive := fun y => Fin (E.homCard y (v.onObj w₂)))
              (Eq.ndrec (motive := fun z => Fin (E.homCard _ z)) x _) _)
              (congrArg Prod.snd (finProd_decode_encode (_, _)))).trans (h_e _ _ _ _ (v.onHom m)))
    lift_uniq := fun {W} u v huv K hKu hKv => by
      have hObj : ∀ w, K.onObj w = ofObj ⟨finProdEncode (u.onObj w, v.onObj w), by
          dsimp only [P_obj]; rw [finProd_decode_encode]; exact congrArg (fun T : FinGrpdFunctor W B => T.onObj w) huv⟩ := fun w => by
        rw [← hObj_lr (K.onObj w)]
        apply congrArg ofObj; apply Subtype.ext
        rw [← finProd_encode_decode (toObj (K.onObj w)).1]
        exact congrArg finProdEncode (Prod.ext (congrArg (fun T : FinGrpdFunctor W A => T.onObj w) hKu)
          (congrArg (fun T : FinGrpdFunctor W E => T.onObj w) hKv))
      apply finGrpd_ext K _ hObj
      intro w₁ w₂ m
      apply hHom_ext
      · cases hKu
        have h_u : ∀ (k1 k1' k2 k2' : Fin objN) (h1 : k1 = k1') (h2 : k2 = k2')
            (ha1 : aOf k1' = aOf k1) (ha2 : aOf k2' = aOf k2) (hm : Fin (homN k1 k2)),
            fa k1' k2' (Eq.ndrec (motive := fun x => Fin (homN x k2'))
              (Eq.ndrec (motive := fun y => Fin (homN k1 y)) hm h2) h1) =
            Eq.ndrec (motive := fun b => Fin (A.homCard (aOf k1') b))
              (Eq.ndrec (motive := fun a => Fin (A.homCard a (aOf k2))) (fa k1 k2 hm) ha1.symm) ha2.symm := by
          intro k1 k1' k2 k2' h1 h2 ha1 ha2 hm; cases h1; cases h2; rfl
        refine (h_u _ _ _ _ (hObj w₁) (hObj w₂)
          (by dsimp only [aOf]; rw [hObj_rl, finProd_decode_encode]; rfl)
          (by dsimp only [aOf]; rw [hObj_rl, finProd_decode_encode]; rfl) (K.onHom m)).trans ?_
        dsimp only [fa]; rw [hHom_rl]; dsimp only; exact (congrArg Prod.fst (finProd_decode_encode (_, _))).symm
      · cases hKv
        have h_v : ∀ (k1 k1' k2 k2' : Fin objN) (h1 : k1 = k1') (h2 : k2 = k2')
            (he1 : eOf k1' = eOf k1) (he2 : eOf k2' = eOf k2) (hm : Fin (homN k1 k2)),
            fe k1' k2' (Eq.ndrec (motive := fun x => Fin (homN x k2'))
              (Eq.ndrec (motive := fun y => Fin (homN k1 y)) hm h2) h1) =
            Eq.ndrec (motive := fun b => Fin (E.homCard (eOf k1') b))
              (Eq.ndrec (motive := fun a => Fin (E.homCard a (eOf k2))) (fe k1 k2 hm) he1.symm) he2.symm := by
          intro k1 k1' k2 k2' h1 h2 he1 he2 hm; cases h1; cases h2; rfl
        refine (h_v _ _ _ _ (hObj w₁) (hObj w₂)
          (by dsimp only [eOf]; rw [hObj_rl, finProd_decode_encode]; rfl)
          (by dsimp only [eOf]; rw [hObj_rl, finProd_decode_encode]; rfl) (K.onHom m)).trans ?_
        dsimp only [fe]; rw [hHom_rl]; dsimp only; exact (congrArg Prod.snd (finProd_decode_encode (_, _))).symm }

private def walkingIso : FinGrpdObj where
  objCard := 2
  homCard _ _ := 1
  id _ := ⟨0, Nat.zero_lt_one⟩
  comp _ _ := ⟨0, Nat.zero_lt_one⟩
  inv _ := ⟨0, Nat.zero_lt_one⟩
  id_comp m := Fin.ext (Nat.lt_one_iff.mp m.isLt).symm
  comp_id m := Fin.ext (Nat.lt_one_iff.mp m.isLt).symm
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

private def walkingIsoFunctor (G : FinGrpdObj) (x y : Fin G.objCard) (m : Fin (G.homCard x y)) :
    FinGrpdFunctor walkingIso G where
  onObj t := if t.val = 0 then x else y
  onHom {t₁ t₂} _ :=
    match t₁, t₂ with
    | ⟨0, _⟩, ⟨0, _⟩ => G.id x
    | ⟨0, _⟩, ⟨1, _⟩ => m
    | ⟨1, _⟩, ⟨0, _⟩ => G.inv m
    | ⟨1, _⟩, ⟨1, _⟩ => G.id y
  map_id t := by rcases t with ⟨_ | _ | _, ht⟩ <;> first | rfl | (dsimp only [walkingIso] at ht; omega)
  map_comp {t₁ t₂ t₃} _ _ := by
    rcases t₁ with ⟨_ | _ | _, h1⟩ <;> rcases t₂ with ⟨_ | _ | _, h2⟩ <;> rcases t₃ with ⟨_ | _ | _, h3⟩ <;>
      first | (dsimp only [walkingIso] at h1; omega) | (dsimp only [walkingIso] at h2; omega) | (dsimp only [walkingIso] at h3; omega)
            | exact (G.id_comp _).symm | exact (G.comp_id _).symm | exact (G.comp_inv _).symm | exact (G.inv_comp _).symm

private lemma finGrpdPullback_F {A E B : FinGrpdObj}
    (f : FinGrpdFunctor A B) (p : FinGrpdFunctor E B) (hp : IsIsofibration p) :
    IsIsofibration (finGrpdPullback f p).fst := by
  intro i a' gA
  let pb := finGrpdPullback f p
  have hcomm : f.onObj (pb.fst.onObj i) = p.onObj (pb.snd.onObj i) :=
    congrArg (fun T : FinGrpdFunctor pb.obj B => T.onObj i) pb.comm
  let gB : Fin (B.homCard (p.onObj (pb.snd.onObj i)) (f.onObj a')) :=
    Eq.ndrec (motive := fun u => Fin (B.homCard u (f.onObj a'))) (f.onHom gA) hcomm
  rcases hp (pb.snd.onObj i) (f.onObj a') gB with ⟨e', he', gE, hgE⟩
  let uA := walkingIsoFunctor A (pb.fst.onObj i) a' gA
  let vE := walkingIsoFunctor E (pb.snd.onObj i) e' gE
  have huv : FinGrpdFunctor.comp uA f = FinGrpdFunctor.comp vE p :=
    finGrpd_ext _ _
      (fun t => by rcases t with ⟨_ | _ | _, ht⟩ <;> first | exact hcomm | exact he'.symm | (dsimp only [walkingIso] at ht; omega))
      (fun {t₁ t₂} _ => by
        rcases t₁ with ⟨_ | _ | _, h1⟩ <;> rcases t₂ with ⟨_ | _ | _, h2⟩ <;>
          (try (dsimp only [walkingIso] at h1; omega)) <;>
          (try (dsimp only [walkingIso] at h2; omega))
        · dsimp only [FinGrpdFunctor.comp, uA, vE, walkingIsoFunctor]
          have h_id : ∀ (b1 b2 : Fin B.objCard) (hb : b1 = b2),
              Eq.ndrec (motive := fun x => Fin (B.homCard x b2))
                (Eq.ndrec (motive := fun y => Fin (B.homCard b1 y)) (B.id b1) hb) hb = B.id b2 := by
            intro b1 b2 hb; cases hb; rfl
          exact (congrArg (fun m => Eq.ndrec (motive := fun x => Fin (B.homCard x (p.onObj (pb.snd.onObj i))))
              (Eq.ndrec (motive := fun y => Fin (B.homCard (f.onObj (pb.fst.onObj i)) y)) m hcomm) hcomm)
              (f.map_id (pb.fst.onObj i))).trans ((h_id _ _ hcomm).trans (p.map_id (pb.snd.onObj i)).symm)
        · dsimp only [FinGrpdFunctor.comp, uA, vE, walkingIsoFunctor]
          have h_01 : ∀ (b1 b2 c1 c2 : Fin B.objCard) (hb : b1 = b2) (hc : c1 = c2)
              (m : Fin (B.homCard b1 c1)) (m' : Fin (B.homCard b2 c2)),
              Eq.ndrec (motive := fun y => Fin (B.homCard b2 y)) m' hc.symm =
                Eq.ndrec (motive := fun x => Fin (B.homCard x c1)) m hb →
              Eq.ndrec (motive := fun x => Fin (B.homCard x c2))
                (Eq.ndrec (motive := fun y => Fin (B.homCard b1 y)) m hc) hb = m' := by
            intro b1 b2 c1 c2 hb hc m m' h; cases hb; cases hc; exact h.symm
          exact h_01 _ _ _ _ hcomm he'.symm (f.onHom gA) (p.onHom gE) hgE
        · dsimp only [FinGrpdFunctor.comp, uA, vE, walkingIsoFunctor]
          have h_inv : ∀ (b1 b2 c1 c2 : Fin B.objCard) (hb : b1 = b2) (hc : c1 = c2)
              (m : Fin (B.homCard b1 c1)) (m' : Fin (B.homCard b2 c2)),
              Eq.ndrec (motive := fun y => Fin (B.homCard b2 y)) m' hc.symm =
                Eq.ndrec (motive := fun x => Fin (B.homCard x c1)) m hb →
              Eq.ndrec (motive := fun x => Fin (B.homCard x b2))
                (Eq.ndrec (motive := fun y => Fin (B.homCard c1 y)) (B.inv m) hb) hc = B.inv m' := by
            intro b1 b2 c1 c2 hb hc m m' h; cases hb; cases hc; exact congrArg B.inv h.symm
          exact (congrArg (fun m => Eq.ndrec (motive := fun x => Fin (B.homCard x (p.onObj (pb.snd.onObj i))))
              (Eq.ndrec (motive := fun y => Fin (B.homCard (f.onObj a') y)) m hcomm) he'.symm)
              (finGrpd_map_inv f gA)).trans
              ((h_inv _ _ _ _ hcomm he'.symm (f.onHom gA) (p.onHom gE) hgE).trans (finGrpd_map_inv p gE).symm)
        · dsimp only [FinGrpdFunctor.comp, uA, vE, walkingIsoFunctor]
          have h_id : ∀ (b1 b2 : Fin B.objCard) (hb : b1 = b2),
              Eq.ndrec (motive := fun x => Fin (B.homCard x b2))
                (Eq.ndrec (motive := fun y => Fin (B.homCard b1 y)) (B.id b1) hb) hb = B.id b2 := by
            intro b1 b2 hb; cases hb; rfl
          exact (congrArg (fun m => Eq.ndrec (motive := fun x => Fin (B.homCard x (p.onObj e')))
              (Eq.ndrec (motive := fun y => Fin (B.homCard (f.onObj a') y)) m he'.symm) he'.symm)
              (f.map_id a')).trans ((h_id _ _ he'.symm).trans (p.map_id e').symm))
  let L := pb.lift uA vE huv
  have hfstL : FinGrpdFunctor.comp L pb.fst = uA := pb.lift_fst uA vE huv
  have hsndL : FinGrpdFunctor.comp L pb.snd = vE := pb.lift_snd uA vE huv
  have hL0 : L.onObj ⟨0, by decide⟩ = i := by
    let p0 : FinGrpdFunctor ptGrpd walkingIso :=
      { onObj := fun _ => ⟨0, by decide⟩, onHom := fun _ => ⟨0, Nat.zero_lt_one⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    let pi : FinGrpdFunctor ptGrpd pb.obj :=
      { onObj := fun _ => i, onHom := fun _ => pb.obj.id i, map_id := fun _ => rfl, map_comp := fun _ _ => (pb.obj.id_comp _).symm }
    have h1 : FinGrpdFunctor.comp (FinGrpdFunctor.comp p0 L) pb.fst = FinGrpdFunctor.comp pi pb.fst :=
      (congrArg (FinGrpdFunctor.comp p0) hfstL).trans
        (finGrpd_ext _ _ (fun _ => rfl) (fun _ => by dsimp only [FinGrpdFunctor.comp, p0, uA, walkingIsoFunctor, pi]; rw [pb.fst.map_id]))
    have h2 : FinGrpdFunctor.comp (FinGrpdFunctor.comp p0 L) pb.snd = FinGrpdFunctor.comp pi pb.snd :=
      (congrArg (FinGrpdFunctor.comp p0) hsndL).trans
        (finGrpd_ext _ _ (fun _ => rfl) (fun _ => by dsimp only [FinGrpdFunctor.comp, p0, vE, walkingIsoFunctor, pi]; rw [pb.snd.map_id]))
    have hcomm_i : FinGrpdFunctor.comp (FinGrpdFunctor.comp pi pb.fst) f = FinGrpdFunctor.comp (FinGrpdFunctor.comp pi pb.snd) p :=
      congrArg (FinGrpdFunctor.comp pi) pb.comm
    have heq := (pb.lift_uniq _ _ hcomm_i (FinGrpdFunctor.comp p0 L) h1 h2).trans
      (pb.lift_uniq _ _ hcomm_i pi rfl rfl).symm
    exact congrArg (fun T : FinGrpdFunctor ptGrpd pb.obj => T.onObj ⟨0, Nat.zero_lt_one⟩) heq
  have hL1 : pb.fst.onObj (L.onObj ⟨1, by decide⟩) = a' :=
    congrArg (fun T : FinGrpdFunctor walkingIso A => T.onObj ⟨1, by decide⟩) hfstL
  refine ⟨L.onObj ⟨1, by decide⟩, hL1,
    Eq.ndrec (motive := fun x => Fin (pb.obj.homCard x (L.onObj ⟨1, by decide⟩)))
      (L.onHom (x := ⟨0, by decide⟩) (y := ⟨1, by decide⟩) ⟨0, Nat.zero_lt_one⟩) hL0, ?_⟩
  have haux : ∀ (x₀ : Fin pb.obj.objCard) (hx₀ : L.onObj ⟨0, by decide⟩ = x₀)
      (m : Fin (pb.obj.homCard (L.onObj ⟨0, by decide⟩) (L.onObj ⟨1, by decide⟩))),
      Eq.ndrec (motive := fun b => Fin (A.homCard (pb.fst.onObj x₀) b))
        (pb.fst.onHom (Eq.ndrec (motive := fun x => Fin (pb.obj.homCard x (L.onObj ⟨1, by decide⟩))) m hx₀)) hL1 =
      Eq.ndrec (motive := fun b => Fin (A.homCard (pb.fst.onObj x₀) b))
        (Eq.ndrec (motive := fun a => Fin (A.homCard a (pb.fst.onObj (L.onObj ⟨1, by decide⟩))))
          (pb.fst.onHom m) (congrArg pb.fst.onObj hx₀)) hL1 := by
    intro x₀ hx₀ m; cases hx₀; rfl
  rw [haux]
  have hT : ∀ (T : FinGrpdFunctor walkingIso A) (hT : T = uA),
      Eq.ndrec (motive := fun b => Fin (A.homCard (uA.onObj ⟨0, by decide⟩) b))
        (Eq.ndrec (motive := fun a => Fin (A.homCard a (T.onObj ⟨1, by decide⟩)))
          (T.onHom (x := ⟨0, by decide⟩) (y := ⟨1, by decide⟩) ⟨0, Nat.zero_lt_one⟩)
          (congrArg (fun F => F.onObj ⟨0, by decide⟩) hT))
        (congrArg (fun F => F.onObj ⟨1, by decide⟩) hT) =
      uA.onHom (x := ⟨0, by decide⟩) (y := ⟨1, by decide⟩) ⟨0, Nat.zero_lt_one⟩ := by
    intro T hT; cases hT; rfl
  exact hT (FinGrpdFunctor.comp L pb.fst) hfstL

private lemma finGrpdPullback_AF {A E B : FinGrpdObj}
    (f : FinGrpdFunctor A B) (p : FinGrpdFunctor E B) (hpF : IsIsofibration p) (hpW : IsGrpdEquiv p) :
    IsGrpdEquiv (finGrpdPullback f p).fst := by
  let pb := finGrpdPullback f p
  refine ⟨?_, ?_, ?_⟩
  · -- Faithful
    intro i j m₁ m₂ hm
    have hcomm : FinGrpdFunctor.comp pb.fst f = FinGrpdFunctor.comp pb.snd p := pb.comm
    have hpm : p.onHom (pb.snd.onHom m₁) = p.onHom (pb.snd.onHom m₂) := by
      have h1 : ∀ (T₁ T₂ : FinGrpdFunctor pb.obj B) (hT : T₁ = T₂) (m : Fin (pb.obj.homCard i j)),
          T₂.onHom m = Eq.ndrec (motive := fun b => Fin (B.homCard (T₂.onObj i) b))
            (Eq.ndrec (motive := fun a => Fin (B.homCard a (T₁.onObj j))) (T₁.onHom m) (congrArg (fun T => T.onObj i) hT))
            (congrArg (fun T => T.onObj j) hT) := by
        intro T₁ T₂ hT m; cases hT; rfl
      change (FinGrpdFunctor.comp pb.snd p).onHom m₁ = (FinGrpdFunctor.comp pb.snd p).onHom m₂
      rw [h1 _ _ hcomm m₁, h1 _ _ hcomm m₂]; dsimp only [FinGrpdFunctor.comp]; rw [hm]
    have hsm : pb.snd.onHom m₁ = pb.snd.onHom m₂ := hpW.1 _ _ hpm
    let mkF : Fin (pb.obj.homCard i j) → FinGrpdFunctor walkingIso pb.obj := walkingIsoFunctor pb.obj i j
    have hFst : FinGrpdFunctor.comp (mkF m₁) pb.fst = FinGrpdFunctor.comp (mkF m₂) pb.fst :=
      finGrpd_ext _ _
        (fun t => by rcases t with ⟨_ | _ | _, ht⟩ <;> first | rfl | (dsimp only [walkingIso] at ht; omega))
        (fun {t₁ t₂} _ => by
          rcases t₁ with ⟨_ | _ | _, h1⟩ <;> rcases t₂ with ⟨_ | _ | _, h2⟩ <;>
            (try (dsimp only [walkingIso] at h1; omega)) <;>
            (try (dsimp only [walkingIso] at h2; omega))
          · rfl
          · exact hm
          · dsimp only [FinGrpdFunctor.comp, mkF, walkingIsoFunctor]
            exact (finGrpd_map_inv pb.fst m₁).trans ((congrArg A.inv hm).trans (finGrpd_map_inv pb.fst m₂).symm)
          · rfl)
    have hSnd : FinGrpdFunctor.comp (mkF m₁) pb.snd = FinGrpdFunctor.comp (mkF m₂) pb.snd :=
      finGrpd_ext _ _
        (fun t => by rcases t with ⟨_ | _ | _, ht⟩ <;> first | rfl | (dsimp only [walkingIso] at ht; omega))
        (fun {t₁ t₂} _ => by
          rcases t₁ with ⟨_ | _ | _, h1⟩ <;> rcases t₂ with ⟨_ | _ | _, h2⟩ <;>
            (try (dsimp only [walkingIso] at h1; omega)) <;>
            (try (dsimp only [walkingIso] at h2; omega))
          · rfl
          · exact hsm
          · dsimp only [FinGrpdFunctor.comp, mkF, walkingIsoFunctor]
            exact (finGrpd_map_inv pb.snd m₁).trans ((congrArg E.inv hsm).trans (finGrpd_map_inv pb.snd m₂).symm)
          · rfl)
    have hcomm_m : FinGrpdFunctor.comp (FinGrpdFunctor.comp (mkF m₂) pb.fst) f =
        FinGrpdFunctor.comp (FinGrpdFunctor.comp (mkF m₂) pb.snd) p := by
      change FinGrpdFunctor.comp (mkF m₂) (FinGrpdCat.comp pb.fst f) = FinGrpdFunctor.comp (mkF m₂) (FinGrpdCat.comp pb.snd p)
      rw [pb.comm]
    have heq := (pb.lift_uniq _ _ hcomm_m (mkF m₁) hFst hSnd).trans (pb.lift_uniq _ _ hcomm_m (mkF m₂) rfl rfl).symm
    have h_onHom : ∀ (F₁ F₂ : FinGrpdFunctor walkingIso pb.obj), F₁ = F₂ →
        HEq (F₁.onHom (x := ⟨0, by decide⟩) (y := ⟨1, by decide⟩) ⟨0, Nat.zero_lt_one⟩)
            (F₂.onHom (x := ⟨0, by decide⟩) (y := ⟨1, by decide⟩) ⟨0, Nat.zero_lt_one⟩) :=
      fun _ _ h => by subst h; exact HEq.rfl
    exact eq_of_heq (h_onHom (mkF m₁) (mkF m₂) heq)
  · -- Full
    intro i j gA
    have hi : f.onObj (pb.fst.onObj i) = p.onObj (pb.snd.onObj i) :=
      congrArg (fun T : FinGrpdFunctor pb.obj B => T.onObj i) pb.comm
    have hj : f.onObj (pb.fst.onObj j) = p.onObj (pb.snd.onObj j) :=
      congrArg (fun T : FinGrpdFunctor pb.obj B => T.onObj j) pb.comm
    let gB : Fin (B.homCard (p.onObj (pb.snd.onObj i)) (p.onObj (pb.snd.onObj j))) :=
      Eq.ndrec (motive := fun v => Fin (B.homCard (p.onObj (pb.snd.onObj i)) v))
        (Eq.ndrec (motive := fun u => Fin (B.homCard u (f.onObj (pb.fst.onObj j)))) (f.onHom gA) hi) hj
    rcases hpW.2.1 gB with ⟨gE, hgE⟩
    let uA := walkingIsoFunctor A (pb.fst.onObj i) (pb.fst.onObj j) gA
    let vE := walkingIsoFunctor E (pb.snd.onObj i) (pb.snd.onObj j) gE
    have huv : FinGrpdFunctor.comp uA f = FinGrpdFunctor.comp vE p :=
      finGrpd_ext _ _
        (fun t => by rcases t with ⟨_ | _ | _, ht⟩ <;> first | exact hi | exact hj | (dsimp only [walkingIso] at ht; omega))
        (fun {t₁ t₂} _ => by
          have h_id : ∀ (x y : Fin B.objCard) (h : x = y),
              Eq.ndrec (motive := fun a => Fin (B.homCard a y))
                (Eq.ndrec (motive := fun b => Fin (B.homCard x b)) (B.id x) h) h = B.id y :=
            fun _ _ h => by subst h; rfl
          have h_swap : ∀ (x₁ x₂ y₁ y₂ : Fin B.objCard) (hx : x₁ = x₂) (hy : y₁ = y₂)
              (m : Fin (B.homCard x₁ y₁)),
              Eq.ndrec (motive := fun a => Fin (B.homCard a y₂))
                (Eq.ndrec (motive := fun b => Fin (B.homCard x₁ b)) m hy) hx =
              Eq.ndrec (motive := fun v => Fin (B.homCard x₂ v))
                (Eq.ndrec (motive := fun u => Fin (B.homCard u y₁)) m hx) hy :=
            fun _ _ _ _ hx hy _ => by subst hx; subst hy; rfl
          have h_inv : ∀ (x₁ x₂ y₁ y₂ : Fin B.objCard) (hx : x₁ = x₂) (hy : y₁ = y₂)
              (m : Fin (B.homCard x₁ y₁)),
              Eq.ndrec (motive := fun a => Fin (B.homCard a x₂))
                (Eq.ndrec (motive := fun b => Fin (B.homCard y₁ b)) (B.inv m) hx) hy =
              B.inv (Eq.ndrec (motive := fun v => Fin (B.homCard x₂ v))
                (Eq.ndrec (motive := fun u => Fin (B.homCard u y₁)) m hx) hy) :=
            fun _ _ _ _ hx hy _ => by subst hx; subst hy; rfl
          rcases t₁ with ⟨_ | _ | _, h1⟩ <;> rcases t₂ with ⟨_ | _ | _, h2⟩ <;>
            (try (dsimp only [walkingIso] at h1; omega)) <;>
            (try (dsimp only [walkingIso] at h2; omega))
          · dsimp only [FinGrpdFunctor.comp, uA, vE, walkingIsoFunctor]
            exact (congrArg (fun m => Eq.ndrec (motive := fun a => Fin (B.homCard a (p.onObj (pb.snd.onObj i))))
              (Eq.ndrec (motive := fun b => Fin (B.homCard (f.onObj (pb.fst.onObj i)) b)) m hi) hi) (f.map_id (pb.fst.onObj i))).trans
              ((h_id _ _ hi).trans (p.map_id (pb.snd.onObj i)).symm)
          · dsimp only [FinGrpdFunctor.comp, uA, vE, walkingIsoFunctor]
            exact (h_swap _ _ _ _ hi hj (f.onHom gA)).trans hgE.symm
          · dsimp only [FinGrpdFunctor.comp, uA, vE, walkingIsoFunctor]
            exact (congrArg (fun m => Eq.ndrec (motive := fun a => Fin (B.homCard a (p.onObj (pb.snd.onObj i))))
              (Eq.ndrec (motive := fun b => Fin (B.homCard (f.onObj (pb.fst.onObj j)) b)) m hi) hj) (finGrpd_map_inv f gA)).trans
              ((h_inv _ _ _ _ hi hj (f.onHom gA)).trans ((congrArg B.inv hgE.symm).trans (finGrpd_map_inv p gE).symm))
          · dsimp only [FinGrpdFunctor.comp, uA, vE, walkingIsoFunctor]
            exact (congrArg (fun m => Eq.ndrec (motive := fun a => Fin (B.homCard a (p.onObj (pb.snd.onObj j))))
              (Eq.ndrec (motive := fun b => Fin (B.homCard (f.onObj (pb.fst.onObj j)) b)) m hj) hj) (f.map_id (pb.fst.onObj j))).trans
              ((h_id _ _ hj).trans (p.map_id (pb.snd.onObj j)).symm))
    let L := pb.lift uA vE huv
    have hfstL : FinGrpdCat.comp L pb.fst = uA := pb.lift_fst uA vE huv
    have hsndL : FinGrpdCat.comp L pb.snd = vE := pb.lift_snd uA vE huv
    have hL0 : L.onObj ⟨0, by decide⟩ = i := by
      let p0 : FinGrpdFunctor ptGrpd walkingIso :=
        { onObj := fun _ => ⟨0, by decide⟩, onHom := fun _ => ⟨0, Nat.zero_lt_one⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
      let pi : FinGrpdFunctor ptGrpd pb.obj :=
        { onObj := fun _ => i, onHom := fun _ => pb.obj.id i, map_id := fun _ => rfl, map_comp := fun _ _ => (pb.obj.id_comp _).symm }
      have h1 : FinGrpdFunctor.comp (FinGrpdFunctor.comp p0 L) pb.fst = FinGrpdFunctor.comp pi pb.fst := by
        change FinGrpdFunctor.comp p0 (FinGrpdCat.comp L pb.fst) = _
        rw [hfstL]
        exact finGrpd_ext _ _ (fun _ => rfl) (fun _ => by dsimp only [FinGrpdFunctor.comp, p0, uA, walkingIsoFunctor, pi]; rw [pb.fst.map_id])
      have h2 : FinGrpdFunctor.comp (FinGrpdFunctor.comp p0 L) pb.snd = FinGrpdFunctor.comp pi pb.snd := by
        change FinGrpdFunctor.comp p0 (FinGrpdCat.comp L pb.snd) = _
        rw [hsndL]
        exact finGrpd_ext _ _ (fun _ => rfl) (fun _ => by dsimp only [FinGrpdFunctor.comp, p0, vE, walkingIsoFunctor, pi]; rw [pb.snd.map_id])
      have hcomm_i : FinGrpdFunctor.comp (FinGrpdFunctor.comp pi pb.fst) f = FinGrpdFunctor.comp (FinGrpdFunctor.comp pi pb.snd) p := by
        change FinGrpdFunctor.comp pi (FinGrpdCat.comp pb.fst f) = FinGrpdFunctor.comp pi (FinGrpdCat.comp pb.snd p)
        rw [pb.comm]
      have heq := (pb.lift_uniq _ _ hcomm_i (FinGrpdFunctor.comp p0 L) h1 h2).trans (pb.lift_uniq _ _ hcomm_i pi rfl rfl).symm
      exact congrArg (fun T : FinGrpdFunctor ptGrpd pb.obj => T.onObj ⟨0, Nat.zero_lt_one⟩) heq
    have hL1 : L.onObj ⟨1, by decide⟩ = j := by
      let p1 : FinGrpdFunctor ptGrpd walkingIso :=
        { onObj := fun _ => ⟨1, by decide⟩, onHom := fun _ => ⟨0, Nat.zero_lt_one⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
      let pj : FinGrpdFunctor ptGrpd pb.obj :=
        { onObj := fun _ => j, onHom := fun _ => pb.obj.id j, map_id := fun _ => rfl, map_comp := fun _ _ => (pb.obj.id_comp _).symm }
      have h1 : FinGrpdFunctor.comp (FinGrpdFunctor.comp p1 L) pb.fst = FinGrpdFunctor.comp pj pb.fst := by
        change FinGrpdFunctor.comp p1 (FinGrpdCat.comp L pb.fst) = _
        rw [hfstL]
        exact finGrpd_ext _ _ (fun _ => rfl) (fun _ => by dsimp only [FinGrpdFunctor.comp, p1, uA, walkingIsoFunctor, pj]; rw [pb.fst.map_id])
      have h2 : FinGrpdFunctor.comp (FinGrpdFunctor.comp p1 L) pb.snd = FinGrpdFunctor.comp pj pb.snd := by
        change FinGrpdFunctor.comp p1 (FinGrpdCat.comp L pb.snd) = _
        rw [hsndL]
        exact finGrpd_ext _ _ (fun _ => rfl) (fun _ => by dsimp only [FinGrpdFunctor.comp, p1, vE, walkingIsoFunctor, pj]; rw [pb.snd.map_id])
      have hcomm_j : FinGrpdFunctor.comp (FinGrpdFunctor.comp pj pb.fst) f = FinGrpdFunctor.comp (FinGrpdFunctor.comp pj pb.snd) p := by
        change FinGrpdFunctor.comp pj (FinGrpdCat.comp pb.fst f) = FinGrpdFunctor.comp pj (FinGrpdCat.comp pb.snd p)
        rw [pb.comm]
      have heq := (pb.lift_uniq _ _ hcomm_j (FinGrpdFunctor.comp p1 L) h1 h2).trans (pb.lift_uniq _ _ hcomm_j pj rfl rfl).symm
      exact congrArg (fun T : FinGrpdFunctor ptGrpd pb.obj => T.onObj ⟨0, Nat.zero_lt_one⟩) heq
    refine ⟨Eq.ndrec (motive := fun y => Fin (pb.obj.homCard i y))
      (Eq.ndrec (motive := fun x => Fin (pb.obj.homCard x (L.onObj ⟨1, by decide⟩)))
        (L.onHom (x := ⟨0, by decide⟩) (y := ⟨1, by decide⟩) ⟨0, Nat.zero_lt_one⟩) hL0) hL1, ?_⟩
    have haux : ∀ (x₀ y₀ : Fin pb.obj.objCard) (hx₀ : L.onObj ⟨0, by decide⟩ = x₀) (hy₀ : L.onObj ⟨1, by decide⟩ = y₀)
        (m : Fin (pb.obj.homCard (L.onObj ⟨0, by decide⟩) (L.onObj ⟨1, by decide⟩))),
        pb.fst.onHom (Eq.ndrec (motive := fun y => Fin (pb.obj.homCard x₀ y))
          (Eq.ndrec (motive := fun x => Fin (pb.obj.homCard x (L.onObj ⟨1, by decide⟩))) m hx₀) hy₀) =
        Eq.ndrec (motive := fun b => Fin (A.homCard (pb.fst.onObj x₀) b))
          (Eq.ndrec (motive := fun a => Fin (A.homCard a (pb.fst.onObj (L.onObj ⟨1, by decide⟩))))
            (pb.fst.onHom m) (congrArg pb.fst.onObj hx₀)) (congrArg pb.fst.onObj hy₀) := by
      intro x₀ y₀ hx₀ hy₀ m; cases hx₀; cases hy₀; rfl
    rw [haux]
    have hT : ∀ (T : FinGrpdFunctor walkingIso A) (hT : T = uA),
        Eq.ndrec (motive := fun b => Fin (A.homCard (uA.onObj ⟨0, by decide⟩) b))
          (Eq.ndrec (motive := fun a => Fin (A.homCard a (T.onObj ⟨1, by decide⟩)))
            (T.onHom (x := ⟨0, by decide⟩) (y := ⟨1, by decide⟩) ⟨0, Nat.zero_lt_one⟩)
            (congrArg (fun F => F.onObj ⟨0, by decide⟩) hT))
          (congrArg (fun F => F.onObj ⟨1, by decide⟩) hT) =
        uA.onHom (x := ⟨0, by decide⟩) (y := ⟨1, by decide⟩) ⟨0, Nat.zero_lt_one⟩ := by
      intro T hT; cases hT; rfl
    exact hT (FinGrpdFunctor.comp L pb.fst) hfstL
  · -- Essentially surjective
    intro a
    rcases hpW.2.2 (f.onObj a) with ⟨e0, ⟨γ⟩⟩
    rcases hpF e0 (f.onObj a) γ with ⟨e1, he1, _, _⟩
    let ua : FinGrpdFunctor ptGrpd A :=
      { onObj := fun _ => a, onHom := fun _ => A.id a, map_id := fun _ => rfl, map_comp := fun _ _ => (A.id_comp _).symm }
    let ve : FinGrpdFunctor ptGrpd E :=
      { onObj := fun _ => e1, onHom := fun _ => E.id e1, map_id := fun _ => rfl, map_comp := fun _ _ => (E.id_comp _).symm }
    have huv : FinGrpdFunctor.comp ua f = FinGrpdFunctor.comp ve p :=
      finGrpd_ext _ _ (fun _ => he1.symm)
        (fun _ => by
          dsimp only [FinGrpdFunctor.comp, ua, ve]
          rw [f.map_id, p.map_id]
          have h_id : ∀ (x y : Fin B.objCard) (h : x = y),
              Eq.ndrec (motive := fun a => Fin (B.homCard a y))
                (Eq.ndrec (motive := fun b => Fin (B.homCard x b)) (B.id x) h) h = B.id y :=
            fun _ _ h => by subst h; rfl
          exact h_id _ _ he1.symm)
    let L := pb.lift ua ve huv
    have hL : pb.fst.onObj (L.onObj ⟨0, Nat.zero_lt_one⟩) = a :=
      congrArg (fun T : FinGrpdFunctor ptGrpd A => T.onObj ⟨0, Nat.zero_lt_one⟩) (pb.lift_fst ua ve huv)
    exact ⟨L.onObj ⟨0, Nat.zero_lt_one⟩, ⟨Eq.ndrec (motive := fun x => Fin (A.homCard x a)) (A.id a) hL.symm⟩⟩

/-! #### Path Object in `FinGrpdCat` (`Iso(G)`) -/

private def finGrpdMaxHomRow (G : FinGrpdObj) (i : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    if hi : i < G.objCard then
      if hj : j < G.objCard then max (G.homCard ⟨i, hi⟩ ⟨j, hj⟩) (finGrpdMaxHomRow G i j)
      else finGrpdMaxHomRow G i j
    else 0

private def finGrpdMaxHomGo (G : FinGrpdObj) : Nat → Nat
  | 0 => 0
  | i + 1 => max (finGrpdMaxHomRow G i G.objCard) (finGrpdMaxHomGo G i)

private def finGrpdMaxHom (G : FinGrpdObj) : Nat := finGrpdMaxHomGo G G.objCard

private lemma finGrpdMaxHom_le (G : FinGrpdObj) (x y : Fin G.objCard) :
    G.homCard x y ≤ finGrpdMaxHom G := by
  have hgo2 : ∀ (i : Nat) (hi : i < G.objCard) (k : Nat), y.val < k →
      G.homCard ⟨i, hi⟩ y ≤ finGrpdMaxHomRow G i k := by
    intro i hi k hk
    induction k with
    | zero => omega
    | succ r ih =>
      dsimp only [finGrpdMaxHomRow]
      rw [dif_pos hi]
      by_cases hyr : y.val = r
      · have hr : r < G.objCard := hyr ▸ y.isLt
        rw [dif_pos hr]
        have : y = ⟨r, hr⟩ := Fin.ext hyr
        rw [this]; exact Nat.le_max_left _ _
      · by_cases hr : r < G.objCard
        · rw [dif_pos hr]; exact Nat.le_trans (ih (by omega)) (Nat.le_max_right _ _)
        · rw [dif_neg hr]; exact ih (by omega)
  have hgo1 : ∀ (k : Nat), x.val < k → G.homCard x y ≤ finGrpdMaxHomGo G k := by
    intro k hk
    induction k with
    | zero => omega
    | succ r ih =>
      dsimp only [finGrpdMaxHomGo]
      by_cases hxr : x.val = r
      · have hr : r < G.objCard := hxr ▸ x.isLt
        have : x = ⟨r, hr⟩ := Fin.ext hxr
        rw [this]; exact Nat.le_trans (hgo2 r hr G.objCard y.isLt) (Nat.le_max_left _ _)
      · exact Nat.le_trans (ih (by omega)) (Nat.le_max_right _ _)
  exact hgo1 G.objCard x.isLt

set_option maxHeartbeats 1600000 in
private noncomputable def finGrpdPathObj (G : FinGrpdObj) :
    PathObject FinGrpdCat (fun _ _ F => IsGrpdEquiv F) (fun _ _ F => IsIsofibration F) G (finGrpdBinProd G G) :=
  let maxHom := finGrpdMaxHom G
  have hmax : ∀ x y : Fin G.objCard, G.homCard x y ≤ maxHom := finGrpdMaxHom_le G
  let P_obj : Fin ((G.objCard * G.objCard) * maxHom) → Prop := fun k =>
    (finProdDecode k).2.val < G.homCard (finProdDecode (finProdDecode k).1).1 (finProdDecode (finProdDecode k).1).2
  let subObj := finSubEquiv _ P_obj
  let objN := subObj.1
  let toObj : Fin objN → { k // P_obj k } := Classical.choose subObj.2
  let ofObj : { k // P_obj k } → Fin objN := Classical.choose (Classical.choose_spec subObj.2)
  have hObj_lr : ∀ i, ofObj (toObj i) = i := (Classical.choose_spec (Classical.choose_spec subObj.2)).1
  have hObj_rl : ∀ x, toObj (ofObj x) = x := (Classical.choose_spec (Classical.choose_spec subObj.2)).2
  let xOf (i : Fin objN) : Fin G.objCard := (finProdDecode (finProdDecode (toObj i).1).1).1
  let yOf (i : Fin objN) : Fin G.objCard := (finProdDecode (finProdDecode (toObj i).1).1).2
  let αOf (i : Fin objN) : Fin (G.homCard (xOf i) (yOf i)) := ⟨(finProdDecode (toObj i).1).2.val, (toObj i).2⟩
  let mkObj (x y : Fin G.objCard) (α : Fin (G.homCard x y)) : Fin objN :=
    ofObj ⟨finProdEncode (finProdEncode (x, y), ⟨α.val, Nat.lt_of_lt_of_le α.isLt (hmax x y)⟩), by
      dsimp only [P_obj]; rw [finProd_decode_encode, finProd_decode_encode]; exact α.isLt⟩
  have hmk_x : ∀ x y α, xOf (mkObj x y α) = x := fun x y α => by
    dsimp only [xOf, mkObj]; rw [hObj_rl, finProd_decode_encode, finProd_decode_encode]
  have hmk_y : ∀ x y α, yOf (mkObj x y α) = y := fun x y α => by
    dsimp only [yOf, mkObj]; rw [hObj_rl, finProd_decode_encode, finProd_decode_encode]
  let P_hom (i j : Fin objN) : Fin (G.homCard (xOf i) (xOf j) * G.homCard (yOf i) (yOf j)) → Prop := fun m =>
    G.comp (αOf i) (finProdDecode m).2 = G.comp (finProdDecode m).1 (αOf j)
  let subHom (i j : Fin objN) := finSubEquiv _ (P_hom i j)
  let homN (i j : Fin objN) := (subHom i j).1
  let toHom (i j : Fin objN) : Fin (homN i j) → { m // P_hom i j m } := Classical.choose (subHom i j).2
  let ofHom (i j : Fin objN) : { m // P_hom i j m } → Fin (homN i j) := Classical.choose (Classical.choose_spec (subHom i j).2)
  have hHom_lr : ∀ i j m, ofHom i j (toHom i j m) = m := fun i j => (Classical.choose_spec (Classical.choose_spec (subHom i j).2)).1
  have hHom_rl : ∀ i j x, toHom i j (ofHom i j x) = x := fun i j => (Classical.choose_spec (Classical.choose_spec (subHom i j).2)).2
  let f0 (i j : Fin objN) (m : Fin (homN i j)) : Fin (G.homCard (xOf i) (xOf j)) := (finProdDecode (toHom i j m).1).1
  let f1 (i j : Fin objN) (m : Fin (homN i j)) : Fin (G.homCard (yOf i) (yOf j)) := (finProdDecode (toHom i j m).1).2
  have hHom_ext : ∀ {i j} (m₁ m₂ : Fin (homN i j)), f0 i j m₁ = f0 i j m₂ → f1 i j m₁ = f1 i j m₂ → m₁ = m₂ := by
    intro i j m₁ m₂ h0 h1
    rw [← hHom_lr i j m₁, ← hHom_lr i j m₂]
    apply congrArg (ofHom i j); apply Subtype.ext
    rw [← finProd_encode_decode (toHom i j m₁).1, ← finProd_encode_decode (toHom i j m₂).1]
    exact congrArg finProdEncode (Prod.ext h0 h1)
  let pathG : FinGrpdObj :=
    { objCard := objN
      homCard := homN
      id := fun i => ofHom i i ⟨finProdEncode (G.id (xOf i), G.id (yOf i)), by
        dsimp only [P_hom]; rw [finProd_decode_encode, G.comp_id, G.id_comp]⟩
      comp := fun {i j k} m₁ m₂ => ofHom i k ⟨finProdEncode (G.comp (f0 i j m₁) (f0 j k m₂), G.comp (f1 i j m₁) (f1 j k m₂)), by
        dsimp only [P_hom]; rw [finProd_decode_encode, ← G.assoc, (toHom i j m₁).2, G.assoc, (toHom j k m₂).2, ← G.assoc]⟩
      inv := fun {i j} m => ofHom j i ⟨finProdEncode (G.inv (f0 i j m), G.inv (f1 i j m)), by
        dsimp only [P_hom]; rw [finProd_decode_encode]
        apply finGrpd_cancel_left (f0 i j m)
        apply finGrpd_cancel_right _ _ (f1 i j m)
        rw [G.assoc, G.assoc, G.inv_comp, G.comp_id, ← G.assoc, G.comp_inv, G.id_comp]
        exact ((toHom i j m).2).symm⟩
      id_comp := fun m => hHom_ext _ _
        (by dsimp only [f0]; simp only [hHom_rl, finProd_decode_encode, G.id_comp])
        (by dsimp only [f1]; simp only [hHom_rl, finProd_decode_encode, G.id_comp])
      comp_id := fun m => hHom_ext _ _
        (by dsimp only [f0]; simp only [hHom_rl, finProd_decode_encode, G.comp_id])
        (by dsimp only [f1]; simp only [hHom_rl, finProd_decode_encode, G.comp_id])
      assoc := fun m₁ m₂ m₃ => hHom_ext _ _
        (by dsimp only [f0]; simp only [hHom_rl, finProd_decode_encode, G.assoc])
        (by dsimp only [f1]; simp only [hHom_rl, finProd_decode_encode, G.assoc])
      inv_comp := fun m => hHom_ext _ _
        (by dsimp only [f0]; simp only [hHom_rl, finProd_decode_encode, G.inv_comp])
        (by dsimp only [f1]; simp only [hHom_rl, finProd_decode_encode, G.inv_comp])
      comp_inv := fun m => hHom_ext _ _
        (by dsimp only [f0]; simp only [hHom_rl, finProd_decode_encode, G.comp_inv])
        (by dsimp only [f1]; simp only [hHom_rl, finProd_decode_encode, G.comp_inv]) }
  let d0F : FinGrpdFunctor pathG G :=
    { onObj := xOf, onHom := fun m => f0 _ _ m,
      map_id := fun i => by dsimp only [pathG, f0]; rw [hHom_rl, finProd_decode_encode],
      map_comp := fun m₁ m₂ => by dsimp only [pathG, f0]; rw [hHom_rl, finProd_decode_encode] }
  let d1F : FinGrpdFunctor pathG G :=
    { onObj := yOf, onHom := fun m => f1 _ _ m,
      map_id := fun i => by dsimp only [pathG, f1]; rw [hHom_rl, finProd_decode_encode],
      map_comp := fun m₁ m₂ => by dsimp only [pathG, f1]; rw [hHom_rl, finProd_decode_encode] }
  let reflObj (x : Fin G.objCard) : Fin objN := mkObj x x (G.id x)
  have hrx : ∀ x, xOf (reflObj x) = x := fun x => hmk_x x x (G.id x)
  have hry : ∀ x, yOf (reflObj x) = x := fun x => hmk_y x x (G.id x)
  have hrα : ∀ x, αOf (reflObj x) =
      Eq.ndrec (motive := fun b => Fin (G.homCard (xOf (reflObj x)) b))
        (Eq.ndrec (motive := fun a => Fin (G.homCard a x)) (G.id x) (hrx x).symm) (hry x).symm := fun x => by
    apply Fin.ext
    have hval : (αOf (reflObj x)).val = (G.id x).val := by
      dsimp only [αOf, reflObj, mkObj]; rw [hObj_rl, finProd_decode_encode]
    rw [hval]
    have haux : ∀ (a b : Fin G.objCard) (ha : a = x) (hb : b = x),
        (G.id x).val = (Eq.ndrec (motive := fun b' => Fin (G.homCard a b'))
          (Eq.ndrec (motive := fun a' => Fin (G.homCard a' x)) (G.id x) ha.symm) hb.symm).val := by
      intro a b ha hb; cases ha; cases hb; rfl
    exact haux _ _ (hrx x) (hry x)
  let reflHom {x y : Fin G.objCard} (f : Fin (G.homCard x y)) : Fin (homN (reflObj x) (reflObj y)) :=
    let fx : Fin (G.homCard (xOf (reflObj x)) (xOf (reflObj y))) :=
      Eq.ndrec (motive := fun b => Fin (G.homCard (xOf (reflObj x)) b))
        (Eq.ndrec (motive := fun a => Fin (G.homCard a y)) f (hrx x).symm) (hrx y).symm
    let fy : Fin (G.homCard (yOf (reflObj x)) (yOf (reflObj y))) :=
      Eq.ndrec (motive := fun b => Fin (G.homCard (yOf (reflObj x)) b))
        (Eq.ndrec (motive := fun a => Fin (G.homCard a y)) f (hry x).symm) (hry y).symm
    ofHom (reflObj x) (reflObj y) ⟨finProdEncode (fx, fy), by
      dsimp only [P_hom]; rw [finProd_decode_encode, hrα x, hrα y]
      dsimp only [fx, fy]
      have haux : ∀ (a1 a2 b1 b2 : Fin G.objCard) (hx1 : a1 = x) (hx2 : a2 = y) (hy1 : b1 = x) (hy2 : b2 = y),
          G.comp (Eq.ndrec (motive := fun b' => Fin (G.homCard a1 b')) (Eq.ndrec (motive := fun a' => Fin (G.homCard a' x)) (G.id x) hx1.symm) hy1.symm)
            (Eq.ndrec (motive := fun b' => Fin (G.homCard b1 b')) (Eq.ndrec (motive := fun a' => Fin (G.homCard a' y)) f hy1.symm) hy2.symm) =
          G.comp (Eq.ndrec (motive := fun b' => Fin (G.homCard a1 b')) (Eq.ndrec (motive := fun a' => Fin (G.homCard a' y)) f hx1.symm) hx2.symm)
            (Eq.ndrec (motive := fun b' => Fin (G.homCard a2 b')) (Eq.ndrec (motive := fun a' => Fin (G.homCard a' y)) (G.id y) hx2.symm) hy2.symm) := by
        intro a1 a2 b1 b2 hx1 hx2 hy1 hy2; cases hx1; cases hx2; cases hy1; cases hy2
        exact (G.id_comp f).trans (G.comp_id f).symm
      exact haux _ _ _ _ (hrx x) (hrx y) (hry x) (hry y)⟩
  let reflF : FinGrpdFunctor G pathG :=
    { onObj := reflObj
      onHom := reflHom
      map_id := fun x => hHom_ext _ _
        (by dsimp only [pathG, f0, reflHom]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode]
            have haux : ∀ (a : Fin G.objCard) (ha : a = x),
                Eq.ndrec (motive := fun b => Fin (G.homCard a b)) (Eq.ndrec (motive := fun a' => Fin (G.homCard a' x)) (G.id x) ha.symm) ha.symm = G.id a := by
              intro a ha; cases ha; rfl
            exact haux _ (hrx x))
        (by dsimp only [pathG, f1, reflHom]; rw [hHom_rl, finProd_decode_encode, hHom_rl, finProd_decode_encode]
            have haux : ∀ (b : Fin G.objCard) (hb : b = x),
                Eq.ndrec (motive := fun b' => Fin (G.homCard b b')) (Eq.ndrec (motive := fun a' => Fin (G.homCard a' x)) (G.id x) hb.symm) hb.symm = G.id b := by
              intro b hb; cases hb; rfl
            exact haux _ (hry x))
      map_comp := fun {x y z} f g => hHom_ext _ _
        (by dsimp only [pathG, f0, reflHom]; simp only [hHom_rl, finProd_decode_encode]
            have haux : ∀ (a1 a2 a3 : Fin G.objCard) (h1 : a1 = x) (h2 : a2 = y) (h3 : a3 = z),
                Eq.ndrec (motive := fun b => Fin (G.homCard a1 b)) (Eq.ndrec (motive := fun a => Fin (G.homCard a z)) (G.comp f g) h1.symm) h3.symm =
                G.comp (Eq.ndrec (motive := fun b => Fin (G.homCard a1 b)) (Eq.ndrec (motive := fun a => Fin (G.homCard a y)) f h1.symm) h2.symm)
                  (Eq.ndrec (motive := fun b => Fin (G.homCard a2 b)) (Eq.ndrec (motive := fun a => Fin (G.homCard a z)) g h2.symm) h3.symm) := by
              intro a1 a2 a3 h1 h2 h3; cases h1; cases h2; cases h3; rfl
            exact haux _ _ _ (hrx x) (hrx y) (hrx z))
        (by dsimp only [pathG, f1, reflHom]; simp only [hHom_rl, finProd_decode_encode]
            have haux : ∀ (b1 b2 b3 : Fin G.objCard) (h1 : b1 = x) (h2 : b2 = y) (h3 : b3 = z),
                Eq.ndrec (motive := fun b => Fin (G.homCard b1 b)) (Eq.ndrec (motive := fun a => Fin (G.homCard a z)) (G.comp f g) h1.symm) h3.symm =
                G.comp (Eq.ndrec (motive := fun b => Fin (G.homCard b1 b)) (Eq.ndrec (motive := fun a => Fin (G.homCard a y)) f h1.symm) h2.symm)
                  (Eq.ndrec (motive := fun b => Fin (G.homCard b2 b)) (Eq.ndrec (motive := fun a => Fin (G.homCard a z)) g h2.symm) h3.symm) := by
              intro b1 b2 b3 h1 h2 h3; cases h1; cases h2; cases h3; rfl
            exact haux _ _ _ (hry x) (hry y) (hry z)) }
  have hd0_refl : FinGrpdFunctor.comp reflF d0F = FinGrpdCat.id G := by
    apply finGrpd_ext _ _ hrx
    intro x y f; dsimp only [FinGrpdFunctor.comp, reflF, d0F, f0, reflHom]; rw [hHom_rl, finProd_decode_encode]
    have haux : ∀ (a1 a2 : Fin G.objCard) (h1 : a1 = x) (h2 : a2 = y),
        Eq.ndrec (motive := fun a => Fin (G.homCard a y))
          (Eq.ndrec (motive := fun b => Fin (G.homCard a1 b))
            (Eq.ndrec (motive := fun b => Fin (G.homCard a1 b))
              (Eq.ndrec (motive := fun a => Fin (G.homCard a y)) f h1.symm) h2.symm) h2) h1 = f := by
      intro a1 a2 h1 h2; cases h1; cases h2; rfl
    exact haux _ _ (hrx x) (hrx y)
  have hd1_refl : FinGrpdFunctor.comp reflF d1F = FinGrpdCat.id G := by
    apply finGrpd_ext _ _ hry
    intro x y f; dsimp only [FinGrpdFunctor.comp, reflF, d1F, f1, reflHom]; rw [hHom_rl, finProd_decode_encode]
    have haux : ∀ (b1 b2 : Fin G.objCard) (h1 : b1 = x) (h2 : b2 = y),
        Eq.ndrec (motive := fun a => Fin (G.homCard a y))
          (Eq.ndrec (motive := fun b => Fin (G.homCard b1 b))
            (Eq.ndrec (motive := fun b => Fin (G.homCard b1 b))
              (Eq.ndrec (motive := fun a => Fin (G.homCard a y)) f h1.symm) h2.symm) h2) h1 = f := by
      intro b1 b2 h1 h2; cases h1; cases h2; rfl
    exact haux _ _ (hry x) (hry y)
  { obj := pathG
    refl := reflF
    d0 := d0F
    d1 := d1F
    refl_w := by
      refine ⟨?_, ?_, ?_⟩
      · intro x y f₁ f₂ hf
        have h := congrArg d0F.onHom hf
        change (FinGrpdFunctor.comp reflF d0F).onHom f₁ = (FinGrpdFunctor.comp reflF d0F).onHom f₂ at h
        rw [hd0_refl] at h; exact h
      · intro x y m
        let f : Fin (G.homCard x y) :=
          Eq.ndrec (motive := fun b => Fin (G.homCard x b))
            (Eq.ndrec (motive := fun a => Fin (G.homCard a (xOf (reflObj y)))) (f0 (reflObj x) (reflObj y) m) (hrx x)) (hrx y)
        refine ⟨f, hHom_ext _ _ ?_ ?_⟩
        · dsimp only [reflF, f0, reflHom]; rw [hHom_rl, finProd_decode_encode]
          have haux : ∀ (a1 a2 : Fin G.objCard) (h1 : a1 = x) (h2 : a2 = y) (u : Fin (G.homCard a1 a2)),
              Eq.ndrec (motive := fun b => Fin (G.homCard a1 b))
                (Eq.ndrec (motive := fun a => Fin (G.homCard a y))
                  (Eq.ndrec (motive := fun b => Fin (G.homCard x b))
                    (Eq.ndrec (motive := fun a => Fin (G.homCard a a2)) u h1) h2) h1.symm) h2.symm = u := by
            intro a1 a2 h1 h2 u; cases h1; cases h2; rfl
          exact haux _ _ (hrx x) (hrx y) _
        · dsimp only [reflF, f1, reflHom]; rw [hHom_rl, finProd_decode_encode]
          have hm : G.comp (αOf (reflObj x)) (f1 (reflObj x) (reflObj y) m) =
              G.comp (f0 (reflObj x) (reflObj y) m) (αOf (reflObj y)) := (toHom (reflObj x) (reflObj y) m).2
          rw [hrα x, hrα y] at hm
          have haux : ∀ (a1 a2 b1 b2 : Fin G.objCard) (hx1 : a1 = x) (hx2 : a2 = y) (hy1 : b1 = x) (hy2 : b2 = y)
              (u : Fin (G.homCard a1 a2)) (v : Fin (G.homCard b1 b2)),
              G.comp (Eq.ndrec (motive := fun b => Fin (G.homCard a1 b)) (Eq.ndrec (motive := fun a => Fin (G.homCard a x)) (G.id x) hx1.symm) hy1.symm) v =
              G.comp u (Eq.ndrec (motive := fun b => Fin (G.homCard a2 b)) (Eq.ndrec (motive := fun a => Fin (G.homCard a y)) (G.id y) hx2.symm) hy2.symm) →
              Eq.ndrec (motive := fun b => Fin (G.homCard b1 b))
                (Eq.ndrec (motive := fun a => Fin (G.homCard a y))
                  (Eq.ndrec (motive := fun b => Fin (G.homCard x b))
                    (Eq.ndrec (motive := fun a => Fin (G.homCard a a2)) u hx1) hx2) hy1.symm) hy2.symm = v := by
            intro a1 a2 b1 b2 hx1 hx2 hy1 hy2 u v h
            cases hx1; cases hx2; cases hy1; cases hy2
            rw [G.id_comp, G.comp_id] at h; exact h.symm
          exact haux _ _ _ _ (hrx x) (hrx y) (hry x) (hry y) _ _ hm
      · intro i
        refine ⟨xOf i, ⟨ofHom (reflObj (xOf i)) i ⟨finProdEncode
          (Eq.ndrec (motive := fun a => Fin (G.homCard a (xOf i))) (G.id (xOf i)) (hrx (xOf i)).symm,
           Eq.ndrec (motive := fun a => Fin (G.homCard a (yOf i))) (αOf i) (hry (xOf i)).symm), by
          dsimp only [P_hom]; rw [finProd_decode_encode, hrα (xOf i)]
          have haux : ∀ (a b : Fin G.objCard) (ha : a = xOf i) (hb : b = xOf i),
              G.comp (Eq.ndrec (motive := fun b' => Fin (G.homCard a b'))
                (Eq.ndrec (motive := fun a' => Fin (G.homCard a' (xOf i))) (G.id (xOf i)) ha.symm) hb.symm)
                (Eq.ndrec (motive := fun b' => Fin (G.homCard b' (yOf i))) (αOf i) hb.symm) =
              G.comp (Eq.ndrec (motive := fun a' => Fin (G.homCard a' (xOf i))) (G.id (xOf i)) ha.symm) (αOf i) := by
            intro a b ha hb; cases ha; cases hb; exact (G.id_comp _).trans (G.id_comp _).symm
          exact haux _ _ (hrx (xOf i)) (hry (xOf i))⟩⟩⟩
    d0_refl := hd0_refl
    d1_refl := hd1_refl
    pair_f := by
      intro i p' gP
      dsimp only [finGrpdBinProd, finGrpdProdObj, d0F, d1F] at p' gP ⊢
      let x' := (finProdDecode p').1
      let y' := (finProdDecode p').2
      let gx : Fin (G.homCard (xOf i) x') :=
        Eq.ndrec (motive := fun a => Fin (G.homCard a x')) (finProdDecode gP).1 (congrArg Prod.fst (finProd_decode_encode (xOf i, yOf i)))
      let gy : Fin (G.homCard (yOf i) y') :=
        Eq.ndrec (motive := fun b => Fin (G.homCard b y')) (finProdDecode gP).2 (congrArg Prod.snd (finProd_decode_encode (xOf i, yOf i)))
      let α' : Fin (G.homCard x' y') := G.comp (G.inv gx) (G.comp (αOf i) gy)
      let i' := mkObj x' y' α'
      have hi'x : xOf i' = x' := hmk_x x' y' α'
      have hi'y : yOf i' = y' := hmk_y x' y' α'
      have hi'α : αOf i' =
          Eq.ndrec (motive := fun b => Fin (G.homCard (xOf i') b))
            (Eq.ndrec (motive := fun a => Fin (G.homCard a y')) α' hi'x.symm) hi'y.symm := by
        apply Fin.ext
        have hval : (αOf i').val = α'.val := by dsimp only [αOf, i', mkObj]; rw [hObj_rl, finProd_decode_encode]
        rw [hval]
        have haux : ∀ (a b : Fin G.objCard) (ha : a = x') (hb : b = y'),
            α'.val = (Eq.ndrec (motive := fun b' => Fin (G.homCard a b'))
              (Eq.ndrec (motive := fun a' => Fin (G.homCard a' y')) α' ha.symm) hb.symm).val := by
          intro a b ha hb; cases ha; cases hb; rfl
        exact haux (xOf i') (yOf i') hi'x hi'y
      have hObj : finProdEncode (xOf i', yOf i') = p' := by
        rw [hi'x, hi'y]; exact finProd_encode_decode p'
      let m : Fin (homN i i') :=
        ofHom i i' ⟨finProdEncode
          (Eq.ndrec (motive := fun a => Fin (G.homCard (xOf i) a)) gx hi'x.symm,
           Eq.ndrec (motive := fun b => Fin (G.homCard (yOf i) b)) gy hi'y.symm), by
          dsimp only [P_hom]; rw [finProd_decode_encode, hi'α]
          have haux : ∀ (a b : Fin G.objCard) (ha : a = x') (hb : b = y'),
              G.comp (αOf i) (Eq.ndrec (motive := fun b' => Fin (G.homCard (yOf i) b')) gy hb.symm) =
              G.comp (Eq.ndrec (motive := fun a' => Fin (G.homCard (xOf i) a')) gx ha.symm)
                (Eq.ndrec (motive := fun b' => Fin (G.homCard a b'))
                  (Eq.ndrec (motive := fun a' => Fin (G.homCard a' y')) α' ha.symm) hb.symm) := by
            intro a b ha hb; cases ha; cases hb; dsimp only [α']; rw [← G.assoc, G.comp_inv, G.id_comp]
          exact haux (xOf i') (yOf i') hi'x hi'y⟩
      refine ⟨i', hObj, m, ?_⟩
      dsimp only [f0, f1, m]
      rw [hHom_rl]
      simp only [finProd_decode_encode]
      have haux : ∀ (q : Fin (G.objCard * G.objCard)) (hq : finProdEncode (xOf i', yOf i') = q)
          (hx : xOf i' = (finProdDecode q).1) (hy : yOf i' = (finProdDecode q).2)
          (gP0 : Fin (G.homCard (finProdDecode (finProdEncode (xOf i, yOf i))).1 (finProdDecode q).1 *
                      G.homCard (finProdDecode (finProdEncode (xOf i, yOf i))).2 (finProdDecode q).2)),
          let gx0 : Fin (G.homCard (xOf i) (finProdDecode q).1) :=
            Eq.ndrec (motive := fun a => Fin (G.homCard a (finProdDecode q).1)) (finProdDecode gP0).1 (congrArg Prod.fst (finProd_decode_encode (xOf i, yOf i)))
          let gy0 : Fin (G.homCard (yOf i) (finProdDecode q).2) :=
            Eq.ndrec (motive := fun b => Fin (G.homCard b (finProdDecode q).2)) (finProdDecode gP0).2 (congrArg Prod.snd (finProd_decode_encode (xOf i, yOf i)))
          Eq.ndrec (motive := fun b => Fin (G.homCard (finProdDecode (finProdEncode (xOf i, yOf i))).1 (finProdDecode b).1 *
              G.homCard (finProdDecode (finProdEncode (xOf i, yOf i))).2 (finProdDecode b).2))
            (Eq.ndrec (motive := fun q' => Fin (G.homCard (finProdDecode (finProdEncode (xOf i, yOf i))).1 q'.1 *
                G.homCard (finProdDecode (finProdEncode (xOf i, yOf i))).2 q'.2))
              (Eq.ndrec (motive := fun p => Fin (G.homCard p.1 (xOf i') * G.homCard p.2 (yOf i')))
                (finProdEncode (Eq.ndrec (motive := fun a => Fin (G.homCard (xOf i) a)) gx0 hx.symm,
                                Eq.ndrec (motive := fun b => Fin (G.homCard (yOf i) b)) gy0 hy.symm))
                (finProd_decode_encode (xOf i, yOf i)).symm)
              (finProd_decode_encode (xOf i', yOf i')).symm) hq = gP0 := by
        intro q hq hx hy gP0
        cases hq
        have hstep : ∀ (p1 p2 : Fin G.objCard × Fin G.objCard)
            (h1 : p1 = (xOf i, yOf i)) (h2 : p2 = (xOf i', yOf i'))
            (gP1 : Fin (G.homCard p1.1 p2.1 * G.homCard p1.2 p2.2)),
            Eq.ndrec (motive := fun q' => Fin (G.homCard p1.1 q'.1 * G.homCard p1.2 q'.2))
              (Eq.ndrec (motive := fun p => Fin (G.homCard p.1 (xOf i') * G.homCard p.2 (yOf i')))
                (finProdEncode
                  (Eq.ndrec (motive := fun a => Fin (G.homCard (xOf i) a))
                    (Eq.ndrec (motive := fun a => Fin (G.homCard a p2.1)) (finProdDecode gP1).1 (congrArg Prod.fst h1))
                    (congrArg Prod.fst h2),
                   Eq.ndrec (motive := fun b => Fin (G.homCard (yOf i) b))
                    (Eq.ndrec (motive := fun b => Fin (G.homCard b p2.2)) (finProdDecode gP1).2 (congrArg Prod.snd h1))
                    (congrArg Prod.snd h2)))
                h1.symm)
              h2.symm = gP1 := by
          intro p1 p2 h1 h2 gP1; cases h1; cases h2; exact finProd_encode_decode gP1
        exact hstep _ _ (finProd_decode_encode (xOf i, yOf i)) (finProd_decode_encode (xOf i', yOf i')) gP0
      exact haux p' hObj hi'x hi'y gP }

private noncomputable def finGrpdCFO : BrownCFO FinGrpdCat where
  W _ _ F := IsGrpdEquiv F
  F _ _ F := IsIsofibration F
  W_iso := isGrpdEquiv_iso
  W_two_of_three_comp := isGrpdEquiv_comp
  W_two_of_three_left := isGrpdEquiv_two_of_three_left
  W_two_of_three_right := isGrpdEquiv_two_of_three_right
  F_iso := isIsofibration_iso
  F_comp := isIsofibration_comp
  term := ptGrpd
  isTerm :=
    { toTerm := fun _ =>
        { onObj := fun _ => ⟨0, Nat.zero_lt_one⟩
          onHom := fun _ => ⟨0, Nat.zero_lt_one⟩
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      uniq := fun _ F => finGrpd_ext F _
        (fun x => Fin.ext (Nat.lt_one_iff.mp (F.onObj x).isLt))
        (fun _ => Fin.ext (Nat.lt_one_iff.mp (Fin.isLt _))) }
  all_fibrant := fun G x y g =>
    ⟨x, Fin.ext (Nat.lt_one_iff.mp y.isLt).symm, G.id x,
     Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans (Nat.lt_one_iff.mp g.isLt).symm)⟩
  pullback_of_fib := fun f p _ => finGrpdPullback f p
  F_pullback := fun f p hp => finGrpdPullback_F f p hp
  AF_pullback := fun f p hp hW => finGrpdPullback_AF f p hp hW
  binProd := finGrpdBinProd
  pathObj := finGrpdPathObj

/-! #### Part 4(b): `FinGrpdCat` has no `ℕ`-indexed coproduct of `ptGrpd` -/

private lemma pigeonhole_fin {m : Nat} (f : Nat → Fin m) :
    ∃ a b : Nat, a < b ∧ f a = f b := by
  induction m with
  | zero => exact Fin.elim0 (f 0)
  | succ k ih =>
    by_cases hhit : ∃ n : Nat, (f n).val = k
    · rcases hhit with ⟨n0, hn0⟩
      by_cases hhit2 : ∃ n : Nat, n0 < n ∧ (f n).val = k
      · rcases hhit2 with ⟨n1, hlt, hn1⟩
        exact ⟨n0, n1, hlt, Fin.ext (hn0.trans hn1.symm)⟩
      · let g : Nat → Fin k := fun r =>
          ⟨(f (n0 + 1 + r)).val, by
            have hlt := (f (n0 + 1 + r)).isLt
            have hne : (f (n0 + 1 + r)).val ≠ k := fun heq => hhit2 ⟨n0 + 1 + r, by omega, heq⟩
            omega⟩
        rcases ih g with ⟨a, b, hab, hgab⟩
        exact ⟨n0 + 1 + a, n0 + 1 + b, by omega, Fin.ext (congrArg (fun x : Fin k => x.val) hgab)⟩
    · let g : Nat → Fin k := fun r =>
        ⟨(f r).val, by
          have hlt := (f r).isLt
          have hne : (f r).val ≠ k := fun heq => hhit ⟨r, heq⟩
          omega⟩
      rcases ih g with ⟨a, b, hab, hgab⟩
      exact ⟨a, b, hab, Fin.ext (congrArg (fun x : Fin k => x.val) hgab)⟩

private theorem part4b :
    ¬ ∃ (S : FinGrpdObj) (inj : Nat → FinGrpdFunctor ptGrpd S),
      ∀ (Z : FinGrpdObj) (f : Nat → FinGrpdFunctor ptGrpd Z),
        ∃ desc : FinGrpdFunctor S Z,
          (∀ n : Nat, FinGrpdFunctor.comp (inj n) desc = f n) ∧
          (∀ desc' : FinGrpdFunctor S Z,
            (∀ n : Nat, FinGrpdFunctor.comp (inj n) desc' = f n) → desc' = desc) := by
  rintro ⟨S, inj, hU⟩
  rcases pigeonhole_fin (fun n => (inj n).onObj ⟨0, Nat.zero_lt_one⟩) with ⟨a, b, hab, heq⟩
  let ptToTwo (c : Fin 2) : FinGrpdFunctor ptGrpd twoPtGrpd :=
    { onObj := fun _ => c
      onHom := fun _ => ⟨0, by dsimp only [twoPtGrpd]; rw [if_pos rfl]; exact Nat.zero_lt_one⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let f : Nat → FinGrpdFunctor ptGrpd twoPtGrpd :=
    fun n => if n = a then ptToTwo ⟨0, by decide⟩ else ptToTwo ⟨1, by decide⟩
  rcases hU twoPtGrpd f with ⟨desc, hdesc, _⟩
  have ha : desc.onObj ((inj a).onObj ⟨0, Nat.zero_lt_one⟩) = ⟨0, by decide⟩ := by
    have := congrArg (fun T : FinGrpdFunctor ptGrpd twoPtGrpd => T.onObj ⟨0, Nat.zero_lt_one⟩) (hdesc a)
    dsimp only [FinGrpdFunctor.comp, f, ptToTwo] at this
    rw [if_pos rfl] at this; exact this
  have hb : desc.onObj ((inj b).onObj ⟨0, Nat.zero_lt_one⟩) = ⟨1, by decide⟩ := by
    have := congrArg (fun T : FinGrpdFunctor ptGrpd twoPtGrpd => T.onObj ⟨0, Nat.zero_lt_one⟩) (hdesc b)
    dsimp only [FinGrpdFunctor.comp, f, ptToTwo] at this
    rw [if_neg (by omega)] at this; exact this
  rw [heq] at ha
  have h01 : (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := ha.symm.trans hb
  exact absurd (congrArg Fin.val h01) (by decide)

/-! #### Part 4(c): `ptGrpd` is the strict pushout of `twoPtToPt` along `twoPtToPt` -/

private def part4c : PushoutSquare FinGrpdCat twoPtToPt twoPtToPt where
  obj := ptGrpd
  inl := FinGrpdCat.id ptGrpd
  inr := FinGrpdCat.id ptGrpd
  comm := rfl
  desc {Z} u _ _ := u
  inl_desc _ _ _ := rfl
  inr_desc {Z} u v h :=
    finGrpd_ext u v
      (fun x => by
        have hx : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp x.isLt)
        subst hx
        exact congrArg (fun T : FinGrpdFunctor twoPtGrpd Z => T.onObj ⟨0, by decide⟩) h)
      (fun {x y} f => by
        have hx : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp x.isLt)
        have hy : y = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp y.isLt)
        have hf : f = ptGrpd.id ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp f.isLt)
        subst hx; subst hy; subst hf
        rw [u.map_id, v.map_id]
        have hidZ : ∀ (u0 v0 : Fin Z.objCard) (huv : u0 = v0),
            Eq.ndrec (motive := fun a => Fin (Z.homCard a v0))
              (Eq.ndrec (motive := fun b => Fin (Z.homCard u0 b)) (Z.id u0) huv) huv = Z.id v0 :=
          fun _ _ huv => by cases huv; rfl
        exact hidZ _ _ _)
  desc_uniq _ _ _ _ hL _ := hL

/-! #### Part 4(d): Counterexample in `bz2Grpd` for every Brown CFO structure -/

private theorem part4d (cfo : BrownCFO FinGrpdCat)
    (hW : ∀ {X Y : FinGrpdObj} (F : FinGrpdFunctor X Y), cfo.W X Y F ↔ IsGrpdEquiv F)
    (hF : ∀ {X Y : FinGrpdObj} (F : FinGrpdFunctor X Y), cfo.F X Y F ↔ IsIsofibration F) :
    ∃ H : FinGrpdFunctor twoPtGrpd (cfo.pathObj bz2Grpd).obj,
      FinGrpdFunctor.comp H (cfo.pathObj bz2Grpd).d0 = FinGrpdFunctor.comp twoPtToPt ptToBz2 ∧
      FinGrpdFunctor.comp H (cfo.pathObj bz2Grpd).d1 = FinGrpdFunctor.comp twoPtToPt ptToBz2 ∧
      (∀ K : FinGrpdFunctor ptGrpd (cfo.pathObj bz2Grpd).obj,
        FinGrpdFunctor.comp twoPtToPt K ≠ H) ∧
      (∀ (K : FinGrpdFunctor ptGrpd (cfo.pathObj bz2Grpd).obj)
        (α : Fin ((cfo.pathObj bz2Grpd).obj.homCard
          ((FinGrpdFunctor.comp twoPtToPt K).onObj ⟨0, by decide⟩)
          (H.onObj ⟨0, by decide⟩)))
        (β : Fin ((cfo.pathObj bz2Grpd).obj.homCard
          ((FinGrpdFunctor.comp twoPtToPt K).onObj ⟨1, by decide⟩)
          (H.onObj ⟨1, by decide⟩))),
        ¬ (((cfo.pathObj bz2Grpd).d0.onHom α).val = 0 ∧
           ((cfo.pathObj bz2Grpd).d1.onHom α).val = 0 ∧
           ((cfo.pathObj bz2Grpd).d0.onHom β).val = 0 ∧
           ((cfo.pathObj bz2Grpd).d1.onHom β).val = 0)) := by
  let PZ := cfo.pathObj bz2Grpd
  let P := cfo.binProd bz2Grpd bz2Grpd
  let pair := P.lift PZ.d0 PZ.d1
  have hpairF : IsIsofibration pair := (hF pair).mp PZ.pair_f
  have hreflW : IsGrpdEquiv PZ.refl := (hW PZ.refl).mp PZ.refl_w
  let x0 : Fin PZ.obj.objCard := PZ.refl.onObj ⟨0, Nat.zero_lt_one⟩
  -- Build L : bz2Grpd ⟶ P.obj with fst ∘ L = const 0 and snd ∘ L = id
  let f0 : FinGrpdFunctor bz2Grpd bz2Grpd :=
    { onObj := fun _ => ⟨0, Nat.zero_lt_one⟩, onHom := fun _ => ⟨0, by decide⟩,
      map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  let L : FinGrpdFunctor bz2Grpd P.obj := P.lift f0 (FinGrpdCat.id bz2Grpd)
  have hL0 : L.onObj ⟨0, Nat.zero_lt_one⟩ = pair.onObj x0 := by
    let pL := FinGrpdFunctor.comp ptToBz2 L
    let pR := FinGrpdFunctor.comp ptToBz2 (FinGrpdFunctor.comp PZ.refl pair)
    have h1 : FinGrpdFunctor.comp pL P.fst = ptToBz2 := by
      dsimp only [pL, L]
      change FinGrpdFunctor.comp ptToBz2 (FinGrpdCat.comp (P.lift f0 (FinGrpdCat.id bz2Grpd)) P.fst) = ptToBz2
      erw [P.lift_fst]
      exact finGrpd_ext _ _ (fun _ => rfl) (fun _ => rfl)
    have h2 : FinGrpdFunctor.comp pL P.snd = ptToBz2 := by
      dsimp only [pL, L]
      change FinGrpdFunctor.comp ptToBz2 (FinGrpdCat.comp (P.lift f0 (FinGrpdCat.id bz2Grpd)) P.snd) = ptToBz2
      erw [P.lift_snd]
      exact finGrpd_ext _ _ (fun _ => rfl) (fun _ => rfl)
    have h3 : FinGrpdFunctor.comp pR P.fst = ptToBz2 := by
      dsimp only [pR]
      change FinGrpdFunctor.comp ptToBz2 (FinGrpdCat.comp PZ.refl (FinGrpdCat.comp pair P.fst)) = ptToBz2
      rw [P.lift_fst, PZ.d0_refl]; rfl
    have h4 : FinGrpdFunctor.comp pR P.snd = ptToBz2 := by
      dsimp only [pR]
      change FinGrpdFunctor.comp ptToBz2 (FinGrpdCat.comp PZ.refl (FinGrpdCat.comp pair P.snd)) = ptToBz2
      rw [P.lift_snd, PZ.d1_refl]; rfl
    have heq := (P.lift_uniq ptToBz2 ptToBz2 pL h1 h2).trans (P.lift_uniq ptToBz2 ptToBz2 pR h3 h4).symm
    exact congrArg (fun T : FinGrpdFunctor ptGrpd P.obj => T.onObj ⟨0, Nat.zero_lt_one⟩) heq
  let γ : Fin (P.obj.homCard (pair.onObj x0) (pair.onObj x0)) :=
    Eq.ndrec (motive := fun b => Fin (P.obj.homCard (pair.onObj x0) b))
      (Eq.ndrec (motive := fun a => Fin (P.obj.homCard a (L.onObj ⟨0, Nat.zero_lt_one⟩)))
        (L.onHom (x := ⟨0, Nat.zero_lt_one⟩) (y := ⟨0, Nat.zero_lt_one⟩) ⟨1, by decide⟩) hL0) hL0
  rcases hpairF x0 (pair.onObj x0) γ with ⟨x1, hx1, φ, hφ⟩
  -- Compute d0(φ) = 0 and d1(φ) = 1
  have hφ0 : (PZ.d0.onHom φ).val = 0 := by
    have h := congrArg P.fst.onHom hφ
    have hfst_pair : FinGrpdFunctor.comp pair P.fst = PZ.d0 := P.lift_fst PZ.d0 PZ.d1
    have hfst_L : FinGrpdFunctor.comp L P.fst = f0 := P.lift_fst f0 (FinGrpdCat.id bz2Grpd)
    have hLval : (P.fst.onHom γ).val = 0 := by
      have haux : ∀ (u : Fin P.obj.objCard) (hu : L.onObj ⟨0, Nat.zero_lt_one⟩ = u),
          (P.fst.onHom (Eq.ndrec (motive := fun b => Fin (P.obj.homCard u b))
            (Eq.ndrec (motive := fun a => Fin (P.obj.homCard a (L.onObj ⟨0, Nat.zero_lt_one⟩)))
              (L.onHom (x := ⟨0, Nat.zero_lt_one⟩) (y := ⟨0, Nat.zero_lt_one⟩) ⟨1, by decide⟩) hu) hu)).val =
          (P.fst.onHom (L.onHom (x := ⟨0, Nat.zero_lt_one⟩) (y := ⟨0, Nat.zero_lt_one⟩) ⟨1, by decide⟩)).val := by
        intro u hu; cases hu; rfl
      rw [haux (pair.onObj x0) hL0]
      change ((FinGrpdFunctor.comp L P.fst).onHom ⟨1, by decide⟩).val = 0
      rw [hfst_L]
    have hPval : (P.fst.onHom (Eq.ndrec (motive := fun b => Fin (P.obj.homCard (pair.onObj x0) b)) (pair.onHom φ) hx1)).val =
        (PZ.d0.onHom φ).val := by
      have haux : ∀ (u : Fin P.obj.objCard) (hu : pair.onObj x1 = u),
          (P.fst.onHom (Eq.ndrec (motive := fun b => Fin (P.obj.homCard (pair.onObj x0) b)) (pair.onHom φ) hu)).val =
          (P.fst.onHom (pair.onHom φ)).val := by
        intro u hu; cases hu; rfl
      rw [haux (pair.onObj x0) hx1]
      change ((FinGrpdFunctor.comp pair P.fst).onHom φ).val = _
      rw [hfst_pair]
    rw [← hPval, h, hLval]
  have hφ1 : (PZ.d1.onHom φ).val = 1 := by
    have h := congrArg P.snd.onHom hφ
    have hsnd_pair : FinGrpdFunctor.comp pair P.snd = PZ.d1 := P.lift_snd PZ.d0 PZ.d1
    have hsnd_L : FinGrpdFunctor.comp L P.snd = FinGrpdCat.id bz2Grpd := P.lift_snd f0 (FinGrpdCat.id bz2Grpd)
    have hLval : (P.snd.onHom γ).val = 1 := by
      have haux : ∀ (u : Fin P.obj.objCard) (hu : L.onObj ⟨0, Nat.zero_lt_one⟩ = u),
          (P.snd.onHom (Eq.ndrec (motive := fun b => Fin (P.obj.homCard u b))
            (Eq.ndrec (motive := fun a => Fin (P.obj.homCard a (L.onObj ⟨0, Nat.zero_lt_one⟩)))
              (L.onHom (x := ⟨0, Nat.zero_lt_one⟩) (y := ⟨0, Nat.zero_lt_one⟩) ⟨1, by decide⟩) hu) hu)).val =
          (P.snd.onHom (L.onHom (x := ⟨0, Nat.zero_lt_one⟩) (y := ⟨0, Nat.zero_lt_one⟩) ⟨1, by decide⟩)).val := by
        intro u hu; cases hu; rfl
      rw [haux (pair.onObj x0) hL0]
      change ((FinGrpdFunctor.comp L P.snd).onHom ⟨1, by decide⟩).val = 1
      rw [hsnd_L]; rfl
    have hPval : (P.snd.onHom (Eq.ndrec (motive := fun b => Fin (P.obj.homCard (pair.onObj x0) b)) (pair.onHom φ) hx1)).val =
        (PZ.d1.onHom φ).val := by
      have haux : ∀ (u : Fin P.obj.objCard) (hu : pair.onObj x1 = u),
          (P.snd.onHom (Eq.ndrec (motive := fun b => Fin (P.obj.homCard (pair.onObj x0) b)) (pair.onHom φ) hu)).val =
          (P.snd.onHom (pair.onHom φ)).val := by
        intro u hu; cases hu; rfl
      rw [haux (pair.onObj x0) hx1]
      change ((FinGrpdFunctor.comp pair P.snd).onHom φ).val = _
      rw [hsnd_pair]
    rw [← hPval, h, hLval]
  let H : FinGrpdFunctor twoPtGrpd PZ.obj :=
    { onObj := fun t => if t.val = 0 then x0 else x1
      onHom := fun {t₁ t₂} m =>
        have ht : t₁ = t₂ := by
          by_cases h : t₁ = t₂
          · exact h
          · exfalso; have hm : m.val < (if t₁ = t₂ then 1 else 0) := m.isLt; rw [if_neg h] at hm; exact Nat.not_lt_zero _ hm
        Eq.ndrec (motive := fun b => Fin (PZ.obj.homCard (if t₁.val = 0 then x0 else x1) (if b.val = 0 then x0 else x1)))
          (PZ.obj.id _) ht
      map_id := fun _ => rfl
      map_comp := fun {t₁ t₂ t₃} m₁ m₂ => by
        have h12 : t₁ = t₂ := by
          by_cases h : t₁ = t₂
          · exact h
          · exfalso; have hm : m₁.val < (if t₁ = t₂ then 1 else 0) := m₁.isLt; rw [if_neg h] at hm; exact Nat.not_lt_zero _ hm
        have h23 : t₂ = t₃ := by
          by_cases h : t₂ = t₃
          · exact h
          · exfalso; have hm : m₂.val < (if t₂ = t₃ then 1 else 0) := m₂.isLt; rw [if_neg h] at hm; exact Nat.not_lt_zero _ hm
        subst h12; subst h23; exact (PZ.obj.id_comp _).symm }
  have hno_ab : ∀ (K : FinGrpdFunctor ptGrpd PZ.obj)
      (α : Fin (PZ.obj.homCard ((FinGrpdFunctor.comp twoPtToPt K).onObj ⟨0, by decide⟩) (H.onObj ⟨0, by decide⟩)))
      (β : Fin (PZ.obj.homCard ((FinGrpdFunctor.comp twoPtToPt K).onObj ⟨1, by decide⟩) (H.onObj ⟨1, by decide⟩))),
      ¬ ((PZ.d0.onHom α).val = 0 ∧ (PZ.d1.onHom α).val = 0 ∧ (PZ.d0.onHom β).val = 0 ∧ (PZ.d1.onHom β).val = 0) := by
    rintro K α β ⟨hα0, hα1, hβ0, hβ1⟩
    let ψ : Fin (PZ.obj.homCard x0 x1) := PZ.obj.comp (PZ.obj.inv α) β
    let θ : Fin (PZ.obj.homCard x0 x0) := PZ.obj.comp ψ (PZ.obj.inv φ)
    rcases hreflW.2.1 θ with ⟨a, ha⟩
    have hd0θ : (PZ.d0.onHom θ).val = a.val := by
      rw [← ha]; change ((FinGrpdCat.comp PZ.refl PZ.d0).onHom a).val = a.val
      rw [PZ.d0_refl]; rfl
    have hd1θ : (PZ.d1.onHom θ).val = a.val := by
      rw [← ha]; change ((FinGrpdCat.comp PZ.refl PZ.d1).onHom a).val = a.val
      rw [PZ.d1_refl]; rfl
    have h0 : (PZ.d0.onHom θ).val = 0 := by
      dsimp only [θ, ψ]
      rw [PZ.d0.map_comp]
      erw [PZ.d0.map_comp, finGrpd_map_inv, finGrpd_map_inv]
      change (((PZ.d0.onHom α).val + (PZ.d0.onHom β).val) % 2 + (PZ.d0.onHom φ).val) % 2 = 0
      rw [hα0, hβ0, hφ0]
    have h1 : (PZ.d1.onHom θ).val = 1 := by
      dsimp only [θ, ψ]
      rw [PZ.d1.map_comp]
      erw [PZ.d1.map_comp, finGrpd_map_inv, finGrpd_map_inv]
      change (((PZ.d1.onHom α).val + (PZ.d1.onHom β).val) % 2 + (PZ.d1.onHom φ).val) % 2 = 1
      rw [hα1, hβ1, hφ1]
    omega
  have hid0 : ∀ (u : Fin bz2Grpd.objCard) (hu : u = ⟨0, Nat.zero_lt_one⟩),
      Eq.ndrec (motive := fun a => Fin (bz2Grpd.homCard a ⟨0, Nat.zero_lt_one⟩))
        (Eq.ndrec (motive := fun b => Fin (bz2Grpd.homCard u b)) (bz2Grpd.id u) hu) hu = ⟨0, by decide⟩ :=
    fun u hu => by cases hu; rfl
  refine ⟨H, ?_, ?_, ?_, hno_ab⟩
  · exact finGrpd_ext _ _
      (fun x => Fin.ext (Nat.lt_one_iff.mp ((FinGrpdFunctor.comp H PZ.d0).onObj x).isLt))
      (fun {t₁ t₂} m => by
        have ht : t₁ = t₂ := by
          by_cases h : t₁ = t₂
          · exact h
          · exfalso; have hm : m.val < (if t₁ = t₂ then 1 else 0) := m.isLt; rw [if_neg h] at hm; exact Nat.not_lt_zero _ hm
        subst ht; dsimp only [FinGrpdFunctor.comp, H, twoPtToPt, ptToBz2]
        rw [PZ.d0.map_id]; exact hid0 _ (Fin.ext (Nat.lt_one_iff.mp (PZ.d0.onObj _).isLt)))
  · exact finGrpd_ext _ _
      (fun x => Fin.ext (Nat.lt_one_iff.mp ((FinGrpdFunctor.comp H PZ.d1).onObj x).isLt))
      (fun {t₁ t₂} m => by
        have ht : t₁ = t₂ := by
          by_cases h : t₁ = t₂
          · exact h
          · exfalso; have hm : m.val < (if t₁ = t₂ then 1 else 0) := m.isLt; rw [if_neg h] at hm; exact Nat.not_lt_zero _ hm
        subst ht; dsimp only [FinGrpdFunctor.comp, H, twoPtToPt, ptToBz2]
        rw [PZ.d1.map_id]; exact hid0 _ (Fin.ext (Nat.lt_one_iff.mp (PZ.d1.onObj _).isLt)))
  · intro K hK
    have h0 : (FinGrpdFunctor.comp twoPtToPt K).onObj ⟨0, by decide⟩ = H.onObj ⟨0, by decide⟩ :=
      congrArg (fun T : FinGrpdFunctor twoPtGrpd PZ.obj => T.onObj ⟨0, by decide⟩) hK
    have h1 : (FinGrpdFunctor.comp twoPtToPt K).onObj ⟨1, by decide⟩ = H.onObj ⟨1, by decide⟩ :=
      congrArg (fun T : FinGrpdFunctor twoPtGrpd PZ.obj => T.onObj ⟨1, by decide⟩) hK
    let α : Fin (PZ.obj.homCard ((FinGrpdFunctor.comp twoPtToPt K).onObj ⟨0, by decide⟩) (H.onObj ⟨0, by decide⟩)) :=
      Eq.ndrec (motive := fun b => Fin (PZ.obj.homCard _ b)) (PZ.obj.id _) h0
    let β : Fin (PZ.obj.homCard ((FinGrpdFunctor.comp twoPtToPt K).onObj ⟨1, by decide⟩) (H.onObj ⟨1, by decide⟩)) :=
      Eq.ndrec (motive := fun b => Fin (PZ.obj.homCard _ b)) (PZ.obj.id _) h1
    have hval_id : ∀ (F : FinGrpdFunctor PZ.obj bz2Grpd) (u v : Fin PZ.obj.objCard) (huv : u = v),
        (F.onHom (Eq.ndrec (motive := fun b => Fin (PZ.obj.homCard u b)) (PZ.obj.id u) huv)).val = 0 := by
      intro F u v huv; cases huv; rw [F.map_id]; rfl
    exact hno_ab K α β ⟨hval_id PZ.d0 _ _ h0, hval_id PZ.d1 _ _ h0, hval_id PZ.d0 _ _ h1, hval_id PZ.d1 _ _ h1⟩

end OMA.S_mo_173605

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_173605.main :=
  ⟨fun C cfo _ _ _ i g P hi => OMA.S_mo_173605.part1 C cfo i g P hi,
   fun C cfo _ _ S Z w0 w1 => OMA.S_mo_173605.part2 C cfo S Z w0 w1,
   fun C cfo J adj hL => ⟨OMA.S_mo_173605.part3 C cfo J adj hL⟩,
   ⟨⟨OMA.S_mo_173605.finGrpdCFO, fun _ => Iff.rfl, fun _ => Iff.rfl⟩,
    OMA.S_mo_173605.part4b,
    ⟨OMA.S_mo_173605.part4c, rfl⟩,
    OMA.S_mo_173605.part4d⟩⟩
