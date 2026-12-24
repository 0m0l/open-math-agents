import OMAStatements.S_mo_404256
import Mathlib.Algebra.GroupWithZero.Basic

namespace OMA.S_mo_404256_sol

open OMA.S_mo_404256

universe u w

variable {C : AddCat.{u}} {A B D E X Y Z : C.Obj}

private lemma comp_zero (f : C.Hom X Y) : C.comp f (0 : C.Hom Y Z) = 0 := by
  have h := C.comp_add f (0 : C.Hom Y Z) 0
  rw [add_zero] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

private lemma zero_comp (g : C.Hom Y Z) : C.comp (0 : C.Hom X Y) g = 0 := by
  have h := C.add_comp (0 : C.Hom X Y) 0 g
  rw [add_zero] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

private def isoRefl (X : C.Obj) : CatIso C X X :=
  ⟨C.id X, C.id X, C.id_comp _, C.id_comp _⟩

private def isoSymm (e : CatIso C X Y) : CatIso C Y X :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

private def isoTrans (e : CatIso C X Y) (f : CatIso C Y Z) : CatIso C X Z where
  hom := C.comp e.hom f.hom
  inv := C.comp f.inv e.inv
  hom_inv := by rw [C.comp_assoc, ← C.comp_assoc f.hom, f.hom_inv, C.id_comp, e.hom_inv]
  inv_hom := by rw [C.comp_assoc, ← C.comp_assoc e.inv, e.inv_hom, C.id_comp, f.inv_hom]

private lemma id_zero (e : CatIso C X Y) (h : C.id Y = 0) : C.id X = 0 := by
  have hh : e.inv = 0 := by rw [← C.id_comp e.inv, h, zero_comp]
  rw [← e.hom_inv, hh, comp_zero]

private def isoZero (h : C.id X = 0) : CatIso C X C.zeroObj where
  hom := 0
  inv := 0
  hom_inv := by rw [comp_zero, h]
  inv_hom := by rw [comp_zero, C.zero_to _ (C.id C.zeroObj)]

private lemma summand_zero (h : C.id (C.biprodObj X Y) = 0) :
    C.id X = 0 ∧ C.id Y = 0 := by
  constructor
  · rw [← C.fst_inl X Y, ← C.comp_id (C.inl X Y), h, comp_zero, zero_comp]
  · rw [← C.snd_inr X Y, ← C.comp_id (C.inr X Y), h, comp_zero, zero_comp]

private lemma out_ext {f g : C.Hom (C.biprodObj A B) Z}
    (hl : C.comp (C.inl A B) f = C.comp (C.inl A B) g)
    (hr : C.comp (C.inr A B) f = C.comp (C.inr A B) g) : f = g := by
  have h := congrArg₂ (· + ·) (congrArg (C.comp (C.fst A B)) hl)
    (congrArg (C.comp (C.snd A B)) hr)
  simpa only [← C.comp_assoc, ← C.add_comp, C.biprod_total, C.id_comp] using h

private lemma in_ext {f g : C.Hom Z (C.biprodObj A B)}
    (hl : C.comp f (C.fst A B) = C.comp g (C.fst A B))
    (hr : C.comp f (C.snd A B) = C.comp g (C.snd A B)) : f = g := by
  have h := congrArg₂ (· + ·) (congrArg (fun k => C.comp k (C.inl A B)) hl)
    (congrArg (fun k => C.comp k (C.inr A B)) hr)
  simpa only [C.comp_assoc, ← C.comp_add, C.biprod_total, C.comp_id] using h

private def desc (f : C.Hom A Z) (g : C.Hom B Z) : C.Hom (C.biprodObj A B) Z :=
  C.comp (C.fst A B) f + C.comp (C.snd A B) g

private def lift (f : C.Hom Z A) (g : C.Hom Z B) : C.Hom Z (C.biprodObj A B) :=
  C.comp f (C.inl A B) + C.comp g (C.inr A B)

private lemma inl_desc (f : C.Hom A Z) (g : C.Hom B Z) :
    C.comp (C.inl A B) (desc f g) = f := by
  simp only [desc, C.comp_add, ← C.comp_assoc, C.fst_inl, C.snd_inl, C.id_comp,
    zero_comp, add_zero]

private lemma inr_desc (f : C.Hom A Z) (g : C.Hom B Z) :
    C.comp (C.inr A B) (desc f g) = g := by
  simp only [desc, C.comp_add, ← C.comp_assoc, C.fst_inr, C.snd_inr, C.id_comp,
    zero_comp, zero_add]

private lemma lift_fst (f : C.Hom Z A) (g : C.Hom Z B) :
    C.comp (lift f g) (C.fst A B) = f := by
  simp only [lift, C.add_comp, C.comp_assoc, C.fst_inl, C.fst_inr, C.comp_id,
    comp_zero, add_zero]

private lemma lift_snd (f : C.Hom Z A) (g : C.Hom Z B) :
    C.comp (lift f g) (C.snd A B) = g := by
  simp only [lift, C.add_comp, C.comp_assoc, C.snd_inl, C.snd_inr, C.comp_id,
    comp_zero, zero_add]

private lemma desc_comp (f : C.Hom A Y) (g : C.Hom B Y) (h : C.Hom Y Z) :
    C.comp (desc f g) h = desc (C.comp f h) (C.comp g h) := by
  simp only [desc, C.add_comp, C.comp_assoc]

private def diag (f : C.Hom A D) (g : C.Hom B E) :
    C.Hom (C.biprodObj A B) (C.biprodObj D E) :=
  desc (C.comp f (C.inl D E)) (C.comp g (C.inr D E))

private lemma inl_diag (f : C.Hom A D) (g : C.Hom B E) :
    C.comp (C.inl A B) (diag f g) = C.comp f (C.inl D E) := inl_desc _ _

private lemma inr_diag (f : C.Hom A D) (g : C.Hom B E) :
    C.comp (C.inr A B) (diag f g) = C.comp g (C.inr D E) := inr_desc _ _

private lemma diag_fst (f : C.Hom A D) (g : C.Hom B E) :
    C.comp (diag f g) (C.fst D E) = C.comp (C.fst A B) f := by
  rw [diag, desc_comp]
  simp only [C.comp_assoc, C.fst_inl, C.fst_inr, C.comp_id,
    comp_zero, desc, add_zero]

private lemma diag_snd (f : C.Hom A D) (g : C.Hom B E) :
    C.comp (diag f g) (C.snd D E) = C.comp (C.snd A B) g := by
  rw [diag, desc_comp]
  simp only [C.comp_assoc, C.snd_inl, C.snd_inr, C.comp_id,
    comp_zero, desc, zero_add]

private lemma diag_zero :
    diag (0 : C.Hom A D) (0 : C.Hom B E) = 0 := by
  simp only [diag, desc, zero_comp, comp_zero, add_zero]

private lemma diag_id (X Y : C.Obj) :
    diag (C.id X) (C.id Y) = C.id (C.biprodObj X Y) := by
  simp only [diag, desc, C.id_comp, C.biprod_total]

private lemma diag_comp (f : C.Hom A D) (g : C.Hom B E) (h : C.Hom D X) (k : C.Hom E Y) :
    C.comp (diag f g) (diag h k) = diag (C.comp f h) (C.comp g k) := by
  simp only [diag, desc_comp, C.comp_assoc, inl_desc, inr_desc]

private lemma diag_add (f h : C.Hom A D) (g k : C.Hom B E) :
    diag (f + h) (g + k) = diag f g + diag h k := by
  simp only [diag, desc, C.add_comp, C.comp_add]
  ac_rfl

private def sumIso (e : CatIso C A D) (f : CatIso C B E) :
    CatIso C (C.biprodObj A B) (C.biprodObj D E) where
  hom := diag e.hom f.hom
  inv := diag e.inv f.inv
  hom_inv := by rw [diag_comp, e.hom_inv, f.hom_inv, diag_id]
  inv_hom := by rw [diag_comp, e.inv_hom, f.inv_hom, diag_id]

private def sumZeroLeft (X : C.Obj) : CatIso C (C.biprodObj C.zeroObj X) X where
  hom := C.snd _ _
  inv := C.inr _ _
  hom_inv := by
    simpa only [C.zero_to _ (C.fst C.zeroObj X), zero_comp, zero_add] using C.biprod_total C.zeroObj X
  inv_hom := C.snd_inr _ _

private def sumZeroRight (X : C.Obj) : CatIso C (C.biprodObj X C.zeroObj) X where
  hom := C.fst _ _
  inv := C.inl _ _
  hom_inv := by
    simpa only [C.zero_to _ (C.snd X C.zeroObj), zero_comp, add_zero] using C.biprod_total X C.zeroObj
  inv_hom := C.fst_inl _ _

private def sumComm (X Y : C.Obj) : CatIso C (C.biprodObj X Y) (C.biprodObj Y X) where
  hom := desc (C.inr _ _) (C.inl _ _)
  inv := desc (C.inr _ _) (C.inl _ _)
  hom_inv := by
    apply out_ext <;> simp only [desc_comp, inl_desc, inr_desc, C.comp_id]
  inv_hom := by
    apply out_ext <;> simp only [desc_comp, inl_desc, inr_desc, C.comp_id]

private def sumAssoc (X Y Z : C.Obj) :
    CatIso C (C.biprodObj (C.biprodObj X Y) Z) (C.biprodObj X (C.biprodObj Y Z)) where
  hom := desc (desc (C.inl _ _) (C.comp (C.inl Y Z) (C.inr _ _)))
    (C.comp (C.inr Y Z) (C.inr _ _))
  inv := desc (C.comp (C.inl X Y) (C.inl _ _))
    (desc (C.comp (C.inr X Y) (C.inl _ _)) (C.inr _ _))
  hom_inv := by
    apply out_ext
    · apply out_ext <;> simp only [desc_comp, inl_desc, inr_desc, C.comp_assoc, C.comp_id]
    · simp only [desc_comp, inl_desc, inr_desc, C.comp_assoc, C.comp_id]
  inv_hom := by
    apply out_ext
    · simp only [desc_comp, inl_desc, inr_desc, C.comp_assoc, C.comp_id]
    · apply out_ext <;> simp only [desc_comp, inl_desc, inr_desc, C.comp_assoc, C.comp_id]

private def zeroSeq (C : AddCat.{u}) : ShortExactSeq C C.zeroObj C.zeroObj C.zeroObj where
  i := 0
  p := 0
  exact := comp_zero 0
  mono_i f _ := ⟨0, (comp_zero 0).trans (C.zero_to _ f).symm, fun g _ => C.zero_to _ g⟩
  epi_p f _ := ⟨0, (zero_comp 0).trans (C.zero_from _ f).symm, fun g _ => C.zero_from _ g⟩

private def sumSeq {Y₁ E₁ X₁ Y₂ E₂ X₂ : C.Obj}
    (s : ShortExactSeq C Y₁ E₁ X₁) (t : ShortExactSeq C Y₂ E₂ X₂) :
    ShortExactSeq C (C.biprodObj Y₁ Y₂) (C.biprodObj E₁ E₂) (C.biprodObj X₁ X₂) where
  i := diag s.i t.i
  p := diag s.p t.p
  exact := by rw [diag_comp, s.exact, t.exact, diag_zero]
  mono_i f hf := by
    have hl : C.comp (C.comp f (C.fst E₁ E₂)) s.p = 0 := by
      simpa only [C.comp_assoc, diag_fst, zero_comp] using
        congrArg (fun k => C.comp k (C.fst X₁ X₂)) hf
    have hr : C.comp (C.comp f (C.snd E₁ E₂)) t.p = 0 := by
      simpa only [C.comp_assoc, diag_snd, zero_comp] using
        congrArg (fun k => C.comp k (C.snd X₁ X₂)) hf
    obtain ⟨g, hg, ug⟩ := s.mono_i _ hl
    obtain ⟨k, hk, uk⟩ := t.mono_i _ hr
    refine ⟨lift g k, ?_, ?_⟩
    · apply in_ext
      · rw [C.comp_assoc, diag_fst, ← C.comp_assoc, lift_fst, hg]
      · rw [C.comp_assoc, diag_snd, ← C.comp_assoc, lift_snd, hk]
    · intro l he
      apply in_ext
      · rw [lift_fst]
        apply ug
        rw [C.comp_assoc, ← diag_fst s.i t.i, ← C.comp_assoc, he]
      · rw [lift_snd]
        apply uk
        rw [C.comp_assoc, ← diag_snd s.i t.i, ← C.comp_assoc, he]
  epi_p f hf := by
    have hl : C.comp s.i (C.comp (C.inl E₁ E₂) f) = 0 := by
      simpa only [← C.comp_assoc, inl_diag, comp_zero] using
        congrArg (C.comp (C.inl Y₁ Y₂)) hf
    have hr : C.comp t.i (C.comp (C.inr E₁ E₂) f) = 0 := by
      simpa only [← C.comp_assoc, inr_diag, comp_zero] using
        congrArg (C.comp (C.inr Y₁ Y₂)) hf
    obtain ⟨g, hg, ug⟩ := s.epi_p _ hl
    obtain ⟨k, hk, uk⟩ := t.epi_p _ hr
    refine ⟨desc g k, ?_, ?_⟩
    · apply out_ext
      · rw [← C.comp_assoc, inl_diag, C.comp_assoc, inl_desc, hg]
      · rw [← C.comp_assoc, inr_diag, C.comp_assoc, inr_desc, hk]
    · intro l he
      apply out_ext
      · rw [inl_desc]
        apply ug
        rw [← C.comp_assoc, ← inl_diag s.p t.p, C.comp_assoc, he]
      · rw [inr_desc]
        apply uk
        rw [← C.comp_assoc, ← inr_diag s.p t.p, C.comp_assoc, he]

private def natObj (C : AddCat.{u}) : Nat → C.Obj → C.Obj
  | 0, _ => C.zeroObj
  | n + 1, X => C.biprodObj X (natObj C n X)

private def natMap (C : AddCat.{u}) : (n : Nat) → {X Y : C.Obj} →
    C.Hom X Y → C.Hom (natObj C n X) (natObj C n Y)
  | 0, _, _, _ => 0
  | n + 1, _, _, f => diag f (natMap C n f)

private def natEndo (C : AddCat.{u}) (n : Nat) : AddEndo C where
  obj := natObj C n
  map := natMap C n
  map_id X := by
    induction n with
    | zero => exact (C.zero_to C.zeroObj (C.id C.zeroObj)).symm
    | succ n ih => exact (congrArg (diag (C.id X)) ih).trans (diag_id X (natObj C n X))
  map_comp f g := by
    induction n with
    | zero => exact (comp_zero 0).symm
    | succ n ih =>
      change diag (C.comp f g) (natMap C n (C.comp f g)) =
        C.comp (diag f (natMap C n f)) (diag g (natMap C n g))
      rw [ih, diag_comp]
  map_add f g := by
    induction n with
    | zero => exact (add_zero 0).symm
    | succ n ih =>
      change diag (f + g) (natMap C n (f + g)) =
        diag f (natMap C n f) + diag g (natMap C n g)
      rw [ih, diag_add]

private lemma natExact (C : AddCat.{u}) (n : Nat) : (natEndo C n).IsExact := by
  intro Y E X s
  induction n with
  | zero => exact ⟨zeroSeq C, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨t, hi, hp⟩ := ih
    exact ⟨sumSeq s t, congrArg (diag s.i) hi, congrArg (diag s.p) hp⟩

private def natAdd (C : AddCat.{u}) : (m n : Nat) → (X : C.Obj) →
    CatIso C (natObj C (m + n) X) (C.biprodObj (natObj C m X) (natObj C n X))
  | 0, n, X => by
    rw [Nat.zero_add]
    exact isoSymm (sumZeroLeft (natObj C n X))
  | m + 1, n, X => by
    rw [Nat.succ_add]
    exact isoTrans (sumIso (isoRefl X) (natAdd C m n X))
      (isoSymm (sumAssoc X (natObj C m X) (natObj C n X)))

private def natBiprod (C : AddCat.{u}) : (n : Nat) → (X Y : C.Obj) →
    CatIso C (natObj C n (C.biprodObj X Y)) (C.biprodObj (natObj C n X) (natObj C n Y))
  | 0, _, _ => isoSymm (sumZeroLeft C.zeroObj)
  | n + 1, X, Y =>
    let U := natObj C n X
    let V := natObj C n Y
    isoTrans (sumIso (isoRefl (C.biprodObj X Y)) (natBiprod C n X Y)) <|
      isoTrans (sumAssoc X Y (C.biprodObj U V)) <|
      isoTrans (sumIso (isoRefl X) (isoSymm (sumAssoc Y U V))) <|
      isoTrans (sumIso (isoRefl X) (sumIso (sumComm Y U) (isoRefl V))) <|
      isoTrans (sumIso (isoRefl X) (sumAssoc U Y V))
        (isoSymm (sumAssoc X U (C.biprodObj Y V)))

private def natMul (C : AddCat.{u}) : (m n : Nat) → (X : C.Obj) →
    CatIso C (natObj C (m * n) X) (natObj C m (natObj C n X))
  | 0, n, X => by
    rw [Nat.zero_mul]
    exact isoRefl C.zeroObj
  | m + 1, n, X => by
    rw [Nat.succ_mul]
    exact isoTrans (natAdd C (m * n) n X) <|
      isoTrans (sumComm (natObj C (m * n) X) (natObj C n X))
        (sumIso (isoRefl (natObj C n X)) (natMul C m n X))

private def natAction (C : AddCat.{u}) : SemiringCatAction Nat C where
  act := natEndo C
  act_exact := natExact C
  act_biprod n X Y := ⟨natBiprod C n X Y⟩
  add_act m n X := ⟨natAdd C m n X⟩
  mul_act m n X := ⟨natMul C m n X⟩
  one_act X := ⟨sumZeroRight X⟩
  zero_act _ := ⟨isoRefl C.zeroObj⟩

private lemma collapse {S : Type w} [Semiring S] (act : SemiringCatAction S C)
    {s : S} (hs : 1 + s = 0) (X : C.Obj) : C.id X = 0 := by
  obtain ⟨e⟩ := act.one_act X
  obtain ⟨z⟩ := act.zero_act X
  obtain ⟨a⟩ := act.add_act 1 s X
  rw [hs] at a
  exact id_zero (isoSymm e)
    (summand_zero (id_zero (isoTrans (isoSymm a) z) (C.zero_to _ _))).1

private lemma free_nontrivial (R : Type u) [Ring R] [Nontrivial R] :
    IsNontrivialCat (finFreeCat R) := by
  let X : (finFreeCat R).Obj := ⟨1⟩
  refine ⟨X, fun h => ?_⟩
  let eval : (finFreeCat R).Hom X X → R :=
    fun f => f ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
  have hh := congrArg eval h
  change (if (0 : Fin 1) = 0 then (1 : R) else 0) = (0 : R) at hh
  exact one_ne_zero ((if_pos (rfl : (0 : Fin 1) = 0)).symm.trans hh)

private def mapIso (F : AddEndo C) (e : CatIso C X Y) : CatIso C (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]

private def classAdd (C : AddCat.{u}) : IsoClass C → IsoClass C → IsoClass C :=
  Quot.lift
    (fun X => Quot.lift
      (fun Y => Quot.mk (IsoRel C) (C.biprodObj X Y))
      (fun _ _ ⟨e⟩ => Quot.sound ⟨sumIso (isoRefl X) e⟩))
    (fun _ _ ⟨e⟩ => funext fun y => Quot.inductionOn y fun Y =>
      Quot.sound ⟨sumIso e (isoRefl Y)⟩)

private def classSmul {S : Type w} [Semiring S] (act : SemiringCatAction S C)
    (r : S) : IsoClass C → IsoClass C :=
  Quot.lift (fun X => Quot.mk (IsoRel C) ((act.act r).obj X))
    (fun _ _ ⟨e⟩ => Quot.sound ⟨mapIso (act.act r) e⟩)

private def classIsZero (C : AddCat.{u}) : IsoClass C → Prop :=
  Quot.lift (fun X => C.id X = 0)
    (fun _ _ ⟨e⟩ => propext ⟨id_zero (isoSymm e), id_zero e⟩)

private def moduleData {S : Type w} [Semiring S] (act : SemiringCatAction S C) :
    SemimoduleData S (IsoClass C) where
  zero := Quot.mk (IsoRel C) C.zeroObj
  add := classAdd C
  smul := classSmul act
  add_assoc x y z := Quot.inductionOn x fun X => Quot.inductionOn y fun Y =>
    Quot.inductionOn z fun Z => Quot.sound ⟨sumAssoc X Y Z⟩
  zero_add x := Quot.inductionOn x fun X => Quot.sound ⟨sumZeroLeft X⟩
  add_zero x := Quot.inductionOn x fun X => Quot.sound ⟨sumZeroRight X⟩
  add_comm x y := Quot.inductionOn x fun X => Quot.inductionOn y fun Y =>
    Quot.sound ⟨sumComm X Y⟩
  smul_add r x y := Quot.inductionOn x fun X => Quot.inductionOn y fun Y =>
    Quot.sound (act.act_biprod r X Y)
  add_smul r s x := Quot.inductionOn x fun X => Quot.sound (act.add_act r s X)
  mul_smul r s x := Quot.inductionOn x fun X => Quot.sound (act.mul_act r s X)
  one_smul x := Quot.inductionOn x fun X => Quot.sound (act.one_act X)
  zero_smul x := Quot.inductionOn x fun X => Quot.sound (act.zero_act X)
  zero_sum_free x y := by
    refine Quot.inductionOn x (fun X => Quot.inductionOn y (fun Y h => ?_))
    have hz : classIsZero C (classAdd C (Quot.mk (IsoRel C) X) (Quot.mk (IsoRel C) Y)) := by
      rw [h]
      exact C.zero_to _ (C.id C.zeroObj)
    obtain ⟨hx, hy⟩ := summand_zero hz
    exact ⟨Quot.sound ⟨isoZero hx⟩, Quot.sound ⟨isoZero hy⟩⟩

end OMA.S_mo_404256_sol

open OMA.S_mo_404256 OMA.S_mo_404256_sol

theorem OMA.solution : type_of% @OMA.S_mo_404256.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ C act X
    have h := collapse act (add_neg_cancel (1 : R)) X
    exact ⟨h, ⟨isoZero h⟩⟩
  · intro R _ R' _ _ act
    obtain ⟨X, hX⟩ := free_nontrivial R'
    exact hX (collapse act (add_neg_cancel (1 : R)) X)
  · intro S _ C hn act s hs
    obtain ⟨X, hX⟩ := hn
    exact hX (collapse act hs X)
  · intro C
    exact ⟨natAction C⟩
  · intro R _ _
    exact ⟨free_nontrivial R, ⟨natAction (finFreeCat R)⟩⟩
  · intro S _ C act
    exact ⟨moduleData act, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
