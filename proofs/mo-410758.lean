import OMAStatements.S_mo_410758

namespace OMA.S_mo_410758

/-! ## Section 1: Basic Additive and Abelian Category Lemmas -/

section AddCatLemmas

variable {C : AddCat}

private lemma add_zero_right {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.zero X Y) = f := by
  rw [C.add_comm, C.zero_add]

private lemma add_right_neg {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.neg f) = C.zero X Y := by
  rw [C.add_comm, C.add_left_neg]

private lemma add_left_cancel {X Y : C.Obj} {f g h : C.Hom X Y}
    (H : C.add f g = C.add f h) : g = h := by
  have h1 := congrArg (C.add (C.neg f)) H
  rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at h1
  exact h1

private lemma eq_of_sub_eq_zero {X Y : C.Obj} {f g : C.Hom X Y}
    (H : C.add f (C.neg g) = C.zero X Y) : f = g := by
  have h1 := congrArg (fun u => C.add u g) H
  rw [C.add_assoc, C.add_left_neg, add_zero_right, C.zero_add] at h1
  exact h1

private lemma comp_neg {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  apply add_left_cancel (f := C.comp g f)
  rw [← C.comp_add, add_right_neg, C.zero_comp, add_right_neg]

private lemma neg_comp {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  apply add_left_cancel (f := C.comp g f)
  rw [← C.add_comp, add_right_neg, C.comp_zero, add_right_neg]

private lemma neg_zero (X Y : C.Obj) : C.neg (C.zero X Y) = C.zero X Y := by
  apply add_left_cancel (f := C.zero X Y)
  rw [add_right_neg, C.zero_add]

private lemma neg_neg {X Y : C.Obj} (f : C.Hom X Y) : C.neg (C.neg f) = f := by
  apply add_left_cancel (f := C.neg f)
  rw [add_right_neg, C.add_left_neg]

private lemma eq_zero_of_isZero_dom {X Y : C.Obj} (hX : IsZeroObj C X) (f : C.Hom X Y) :
    f = C.zero X Y := by
  calc f = C.comp f (C.id X) := (C.comp_id f).symm
    _ = C.comp f (C.zero X X) := by rw [hX]
    _ = C.zero X Y := C.zero_comp f

private lemma eq_zero_of_isZero_cod {X Y : C.Obj} (hY : IsZeroObj C Y) (f : C.Hom X Y) :
    f = C.zero X Y := by
  calc f = C.comp (C.id Y) f := (C.id_comp f).symm
    _ = C.comp (C.zero Y Y) f := by rw [hY]
    _ = C.zero X Y := C.comp_zero f

private def isoSymm {C : AddCat} {X Y : C.Obj} (e : Iso C X Y) : Iso C Y X :=
  ⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩

private lemma isZero_of_iso {X Y : C.Obj} (e : Iso C X Y) (hY : IsZeroObj C Y) :
    IsZeroObj C X := by
  unfold IsZeroObj at *
  calc C.id X = C.comp e.inv e.hom := e.hom_inv_id.symm
    _ = C.comp e.inv (C.comp (C.id Y) e.hom) := by rw [C.id_comp]
    _ = C.comp e.inv (C.comp (C.zero Y Y) e.hom) := by rw [hY]
    _ = C.zero X X := by rw [C.comp_zero, C.zero_comp]

private lemma isMono_comp {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : IsMono C g) (hf : IsMono C f) : IsMono C (C.comp g f) := by
  intro W u hu
  rw [C.assoc] at hu
  exact hf u (hg (C.comp f u) hu)

private lemma isEpi_comp {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : IsEpi C g) (hf : IsEpi C f) : IsEpi C (C.comp g f) := by
  intro W u hu
  rw [← C.assoc] at hu
  exact hg u (hf (C.comp u g) hu)

private lemma isMono_cancel {X Y Z : C.Obj} {f : C.Hom Y Z} (hf : IsMono C f)
    {g1 g2 : C.Hom X Y} (H : C.comp f g1 = C.comp f g2) : g1 = g2 := by
  apply eq_of_sub_eq_zero
  apply hf
  rw [C.comp_add, comp_neg, H, add_right_neg]

private lemma isEpi_cancel {X Y Z : C.Obj} {f : C.Hom X Y} (hf : IsEpi C f)
    {g1 g2 : C.Hom Y Z} (H : C.comp g1 f = C.comp g2 f) : g1 = g2 := by
  apply eq_of_sub_eq_zero
  apply hf
  rw [C.add_comp, neg_comp, H, add_right_neg]

private lemma isIso_id (X : C.Obj) : IsIso C (C.id X) :=
  ⟨C.id X, C.id_comp _, C.id_comp _⟩

private lemma isIso_comp {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : IsIso C g) (hf : IsIso C f) : IsIso C (C.comp g f) := by
  rcases hg with ⟨g', hg1, hg2⟩
  rcases hf with ⟨f', hf1, hf2⟩
  refine ⟨C.comp f' g', ?_, ?_⟩
  · rw [C.assoc, ← C.assoc g' g f, hg1, C.id_comp, hf1]
  · rw [C.assoc, ← C.assoc f f' g', hf2, C.id_comp, hg2]

private lemma isMono_of_isIso {X Y : C.Obj} {f : C.Hom X Y} (hf : IsIso C f) :
    IsMono C f := by
  rcases hf with ⟨g, hg1, _⟩
  intro Z u hu
  calc u = C.comp (C.id X) u := (C.id_comp u).symm
    _ = C.comp (C.comp g f) u := by rw [hg1]
    _ = C.comp g (C.comp f u) := C.assoc g f u
    _ = C.zero Z X := by rw [hu, C.zero_comp]

private lemma isEpi_of_isIso {X Y : C.Obj} {f : C.Hom X Y} (hf : IsIso C f) :
    IsEpi C f := by
  rcases hf with ⟨g, _, hg2⟩
  intro Z u hu
  calc u = C.comp u (C.id Y) := (C.comp_id u).symm
    _ = C.comp u (C.comp f g) := by rw [hg2]
    _ = C.comp (C.comp u f) g := (C.assoc u f g).symm
    _ = C.zero Y Z := by rw [hu, C.comp_zero]

private lemma iso_inv_uniq {X Y : C.Obj} {f : C.Hom X Y} {g1 g2 : C.Hom Y X}
    (h1 : C.comp g1 f = C.id X) (h2 : C.comp f g2 = C.id Y) : g1 = g2 := by
  calc g1 = C.comp g1 (C.id Y) := (C.comp_id g1).symm
    _ = C.comp g1 (C.comp f g2) := by rw [h2]
    _ = C.comp (C.comp g1 f) g2 := (C.assoc g1 f g2).symm
    _ = g2 := by rw [h1, C.id_comp]

private lemma map_neg {D : AddCat} (F : AddFunctor C D) {X Y : C.Obj} (f : C.Hom X Y) :
    F.map (C.neg f) = D.neg (F.map f) := by
  apply add_left_cancel (f := F.map f)
  rw [← F.map_add, add_right_neg, F.map_zero, add_right_neg]

private lemma map_isZero {D : AddCat} (F : AddFunctor C D) {X : C.Obj}
    (hX : IsZeroObj C X) : IsZeroObj D (F.obj X) := by
  unfold IsZeroObj at *
  rw [← F.map_id, hX, F.map_zero]

private lemma map_isIso {D : AddCat} (F : AddFunctor C D) {X Y : C.Obj} {f : C.Hom X Y}
    (hf : IsIso C f) : IsIso D (F.map f) := by
  rcases hf with ⟨g, h1, h2⟩
  exact ⟨F.map g, by rw [← F.map_comp, h1, F.map_id], by rw [← F.map_comp, h2, F.map_id]⟩

end AddCatLemmas

section AbelianLemmas

variable {A : AbelianCat}

private lemma isMono_ker {X Y : A.Obj} (f : A.Hom X Y) : IsMono A.toAddCat (A.ker f).ι := by
  intro Z g hg
  have h1 := (A.ker f).uniq (A.zero Z X) (A.zero_comp f) g hg
  have h2 := (A.ker f).uniq (A.zero Z X) (A.zero_comp f) (A.zero Z (A.ker f).obj) (A.zero_comp _)
  exact h1.trans h2.symm

private lemma isEpi_coker {X Y : A.Obj} (f : A.Hom X Y) : IsEpi A.toAddCat (A.coker f).π := by
  intro Z g hg
  have h1 := (A.coker f).uniq (A.zero Y Z) (A.comp_zero f) g hg
  have h2 := (A.coker f).uniq (A.zero Y Z) (A.comp_zero f) (A.zero (A.coker f).obj Z) (A.comp_zero _)
  exact h1.trans h2.symm

private lemma isMono_iff_ker_zero {X Y : A.Obj} (f : A.Hom X Y) :
    IsMono A.toAddCat f ↔ IsZeroObj A.toAddCat (A.ker f).obj := by
  constructor
  · intro hf
    have h0 : (A.ker f).ι = A.zero (A.ker f).obj X := hf (A.ker f).ι (A.ker f).condition
    have h1 := (A.ker f).uniq (A.zero (A.ker f).obj X) (A.zero_comp f) (A.id (A.ker f).obj)
      (by rw [A.comp_id, h0])
    have h2 := (A.ker f).uniq (A.zero (A.ker f).obj X) (A.zero_comp f)
      (A.zero (A.ker f).obj (A.ker f).obj) (A.zero_comp _)
    exact h1.trans h2.symm
  · intro h0 Z g hg
    have hk : (A.ker f).lift g hg = A.zero Z (A.ker f).obj := eq_zero_of_isZero_cod h0 _
    rw [← (A.ker f).fac g hg, hk, A.zero_comp]

private lemma isEpi_iff_coker_zero {X Y : A.Obj} (f : A.Hom X Y) :
    IsEpi A.toAddCat f ↔ IsZeroObj A.toAddCat (A.coker f).obj := by
  constructor
  · intro hf
    have h0 : (A.coker f).π = A.zero Y (A.coker f).obj := hf (A.coker f).π (A.coker f).condition
    have h1 := (A.coker f).uniq (A.zero Y (A.coker f).obj) (A.comp_zero f) (A.id (A.coker f).obj)
      (by rw [A.id_comp, h0])
    have h2 := (A.coker f).uniq (A.zero Y (A.coker f).obj) (A.comp_zero f)
      (A.zero (A.coker f).obj (A.coker f).obj) (A.comp_zero _)
    exact h1.trans h2.symm
  · intro h0 Z g hg
    have hk : (A.coker f).desc g hg = A.zero (A.coker f).obj Z := eq_zero_of_isZero_dom h0 _
    rw [← (A.coker f).fac g hg, hk, A.comp_zero]

private lemma isIso_of_mono_epi {X Y : A.Obj} {f : A.Hom X Y}
    (hm : IsMono A.toAddCat f) (he : IsEpi A.toAddCat f) : IsIso A.toAddCat f := by
  have hc0 : IsZeroObj A.toAddCat (A.coker f).obj := (isEpi_iff_coker_zero f).mp he
  have hcond : A.comp (A.coker f).π (A.id Y) = A.zero Y (A.coker f).obj := by
    rw [A.comp_id]
    exact eq_zero_of_isZero_cod hc0 _
  rcases A.mono_is_ker_coker f hm (A.id Y) hcond with ⟨g, hfg⟩
  refine ⟨g, ?_, hfg⟩
  apply isMono_cancel hm
  rw [← A.assoc, hfg, A.id_comp, A.comp_id]

private lemma isIso_iff_ker_coker_zero {X Y : A.Obj} (f : A.Hom X Y) :
    IsIso A.toAddCat f ↔
      IsZeroObj A.toAddCat (A.ker f).obj ∧ IsZeroObj A.toAddCat (A.coker f).obj := by
  constructor
  · intro hf
    exact ⟨(isMono_iff_ker_zero f).mp (isMono_of_isIso hf),
           (isEpi_iff_coker_zero f).mp (isEpi_of_isIso hf)⟩
  · rintro ⟨hk, hc⟩
    exact isIso_of_mono_epi ((isMono_iff_ker_zero f).mpr hk) ((isEpi_iff_coker_zero f).mpr hc)

private lemma ker_iso_of_isZero_ker (X : A.Obj) :
    IsZeroObj A.toAddCat (A.ker (A.id X)).obj :=
  (isMono_iff_ker_zero (A.id X)).mp (isMono_of_isIso (isIso_id X))

private lemma coker_iso_of_isZero_coker {X : A.Obj} :
    IsZeroObj A.toAddCat (A.coker (A.id X)).obj :=
  (isEpi_iff_coker_zero (A.id X)).mp (isEpi_of_isIso (isIso_id X))

private lemma shortExact_of_ker_epi {Y Z : A.Obj} (e : A.Hom Y Z) (he : IsEpi A.toAddCat e) :
    ShortExact A (A.ker e).ι e where
  isMono := isMono_ker e
  isEpi := he
  comp_zero := (A.ker e).condition
  exact h hh := ⟨(A.ker e).lift h hh, (A.ker e).fac h hh⟩

private lemma shortExact_of_mono_coker {X Y : A.Obj} (m : A.Hom X Y) (hm : IsMono A.toAddCat m) :
    ShortExact A m (A.coker m).π where
  isMono := hm
  isEpi := isEpi_coker m
  comp_zero := (A.coker m).condition
  exact h hh := A.mono_is_ker_coker m hm h hh

private noncomputable def coker_ker_iso_image {X Y : A.Obj} (f : A.Hom X Y) :
    Iso A.toAddCat (A.coker (A.ker f).ι).obj (A.imageFac f).obj := by
  let im := A.imageFac f
  have h1 : A.comp im.epi (A.ker f).ι = A.zero (A.ker f).obj im.obj := by
    apply im.isMono
    rw [← A.assoc, im.fac, (A.ker f).condition]
  let hom := (A.coker (A.ker f).ι).desc im.epi h1
  have hhom : A.comp hom (A.coker (A.ker f).ι).π = im.epi := (A.coker (A.ker f).ι).fac im.epi h1
  have hker_eq : ∀ {W : A.Obj} (h : A.Hom W X),
      A.comp im.epi h = A.zero W im.obj → A.comp f h = A.zero W Y := by
    intro W h hh
    rw [← im.fac, A.assoc, hh, A.zero_comp]
  have hker_coker : A.comp (A.coker (A.ker f).ι).π (A.ker im.epi).ι =
      A.zero (A.ker im.epi).obj (A.coker (A.ker f).ι).obj := by
    let l := (A.ker f).lift (A.ker im.epi).ι (hker_eq _ (A.ker im.epi).condition)
    have hl : A.comp (A.ker f).ι l = (A.ker im.epi).ι := (A.ker f).fac _ _
    rw [← hl, ← A.assoc, (A.coker (A.ker f).ι).condition, A.comp_zero]
  have hinv_ex := A.epi_is_coker_ker im.epi im.isEpi (A.coker (A.ker f).ι).π hker_coker
  let inv := Classical.choose hinv_ex
  have hinv : A.comp inv im.epi = (A.coker (A.ker f).ι).π := Classical.choose_spec hinv_ex
  refine ⟨hom, inv, ?_, ?_⟩
  · apply isEpi_cancel (isEpi_coker (A.ker f).ι)
    rw [A.assoc, hhom, hinv, A.id_comp]
  · apply isEpi_cancel im.isEpi
    rw [A.assoc, hinv, hhom, A.id_comp]

private noncomputable def ker_coker_iso_image {X Y : A.Obj} (f : A.Hom X Y) :
    Iso A.toAddCat (A.imageFac f).obj (A.ker (A.coker f).π).obj := by
  let im := A.imageFac f
  have h1 : A.comp (A.coker f).π im.mono = A.zero im.obj (A.coker f).obj := by
    apply im.isEpi
    rw [A.assoc, im.fac, (A.coker f).condition]
  let hom := (A.ker (A.coker f).π).lift im.mono h1
  have hhom : A.comp (A.ker (A.coker f).π).ι hom = im.mono := (A.ker (A.coker f).π).fac im.mono h1
  have hcok_eq : A.comp (A.coker im.mono).π (A.ker (A.coker f).π).ι =
      A.zero (A.ker (A.coker f).π).obj (A.coker im.mono).obj := by
    have hcomp : A.comp (A.coker im.mono).π f = A.zero X (A.coker im.mono).obj := by
      calc A.comp (A.coker im.mono).π f
          = A.comp (A.coker im.mono).π (A.comp im.mono im.epi) := by rw [im.fac]
        _ = A.comp (A.comp (A.coker im.mono).π im.mono) im.epi := (A.assoc _ _ _).symm
        _ = A.zero X (A.coker im.mono).obj := by rw [(A.coker im.mono).condition, A.comp_zero]
    let d := (A.coker f).desc (A.coker im.mono).π hcomp
    have hd : A.comp d (A.coker f).π = (A.coker im.mono).π := (A.coker f).fac _ _
    rw [← hd, A.assoc, (A.ker (A.coker f).π).condition, A.zero_comp]
  have hinv_ex := A.mono_is_ker_coker im.mono im.isMono (A.ker (A.coker f).π).ι hcok_eq
  let inv := Classical.choose hinv_ex
  have hinv : A.comp im.mono inv = (A.ker (A.coker f).π).ι := Classical.choose_spec hinv_ex
  refine ⟨hom, inv, ?_, ?_⟩
  · apply isMono_cancel im.isMono
    rw [← A.assoc, hinv, hhom, A.comp_id]
  · apply isMono_cancel (isMono_ker (A.coker f).π)
    rw [← A.assoc, hhom, hinv, A.comp_id]

private def pullback_ker_iso {X Y Z : A.Obj} (s : A.Hom X Z) (f : A.Hom Y Z) :
    Iso A.toAddCat (A.ker (A.pullback s f).snd).obj (A.ker s).obj := by
  let pb := A.pullback s f
  have h1 : A.comp s (A.comp pb.fst (A.ker pb.snd).ι) = A.zero (A.ker pb.snd).obj Z := by
    rw [← A.assoc, pb.condition, A.assoc, (A.ker pb.snd).condition, A.zero_comp]
  let hom := (A.ker s).lift (A.comp pb.fst (A.ker pb.snd).ι) h1
  have hhom : A.comp (A.ker s).ι hom = A.comp pb.fst (A.ker pb.snd).ι := (A.ker s).fac _ _
  have h2 : A.comp s (A.ker s).ι = A.comp f (A.zero (A.ker s).obj Y) := by
    rw [(A.ker s).condition, A.zero_comp]
  let u := pb.lift (A.ker s).ι (A.zero (A.ker s).obj Y) h2
  have hu1 : A.comp pb.fst u = (A.ker s).ι := pb.fac_fst _ _ h2
  have hu2 : A.comp pb.snd u = A.zero (A.ker s).obj Y := pb.fac_snd _ _ h2
  let inv := (A.ker pb.snd).lift u hu2
  have hinv : A.comp (A.ker pb.snd).ι inv = u := (A.ker pb.snd).fac u hu2
  refine ⟨hom, inv, ?_, ?_⟩
  · apply isMono_cancel (isMono_ker pb.snd)
    rw [A.comp_id]
    have hfst : A.comp pb.fst (A.comp (A.ker pb.snd).ι (A.comp inv hom)) =
        A.comp pb.fst (A.ker pb.snd).ι := by
      rw [← A.assoc, ← A.assoc, A.assoc pb.fst (A.ker pb.snd).ι inv, hinv, hu1, hhom]
    have hsnd : A.comp pb.snd (A.comp (A.ker pb.snd).ι (A.comp inv hom)) =
        A.comp pb.snd (A.ker pb.snd).ι := by
      rw [← A.assoc, (A.ker pb.snd).condition, A.comp_zero]
    have hpb1 := pb.uniq _ _ (by rw [← A.assoc, pb.condition, A.assoc])
      (A.comp (A.ker pb.snd).ι (A.comp inv hom)) hfst hsnd
    have hpb2 := pb.uniq _ _ (by rw [← A.assoc, pb.condition, A.assoc])
      (A.ker pb.snd).ι rfl rfl
    exact hpb1.trans hpb2.symm
  · apply isMono_cancel (isMono_ker s)
    rw [A.comp_id, ← A.assoc, hhom, A.assoc, hinv, hu1]

private def pushout_coker_iso {Z X Y : A.Obj} (s : A.Hom Z X) (f : A.Hom Z Y) :
    Iso A.toAddCat (A.coker s).obj (A.coker (A.pushout s f).inr).obj := by
  let po := A.pushout s f
  have h1 : A.comp (A.comp (A.coker po.inr).π po.inl) s = A.zero Z (A.coker po.inr).obj := by
    rw [A.assoc, po.condition, ← A.assoc, (A.coker po.inr).condition, A.comp_zero]
  let hom := (A.coker s).desc (A.comp (A.coker po.inr).π po.inl) h1
  have hhom : A.comp hom (A.coker s).π = A.comp (A.coker po.inr).π po.inl := (A.coker s).fac _ _
  have h2 : A.comp (A.coker s).π s = A.comp (A.zero Y (A.coker s).obj) f := by
    rw [(A.coker s).condition, A.comp_zero]
  let u := po.desc (A.coker s).π (A.zero Y (A.coker s).obj) h2
  have hu1 : A.comp u po.inl = (A.coker s).π := po.fac_inl _ _ h2
  have hu2 : A.comp u po.inr = A.zero Y (A.coker s).obj := po.fac_inr _ _ h2
  let inv := (A.coker po.inr).desc u hu2
  have hinv : A.comp inv (A.coker po.inr).π = u := (A.coker po.inr).fac u hu2
  refine ⟨hom, inv, ?_, ?_⟩
  · apply isEpi_cancel (isEpi_coker s)
    rw [A.id_comp, A.assoc, hhom, ← A.assoc, hinv, hu1]
  · apply isEpi_cancel (isEpi_coker po.inr)
    rw [A.id_comp]
    have hinl : A.comp (A.comp (A.comp hom inv) (A.coker po.inr).π) po.inl =
        A.comp (A.coker po.inr).π po.inl := by
      rw [A.assoc hom inv _, hinv, A.assoc, hu1, hhom]
    have hinr : A.comp (A.comp (A.comp hom inv) (A.coker po.inr).π) po.inr =
        A.comp (A.coker po.inr).π po.inr := by
      rw [A.assoc, (A.coker po.inr).condition, A.zero_comp]
    have hpo1 := po.uniq _ _ (by rw [A.assoc, po.condition, ← A.assoc])
      (A.comp (A.comp hom inv) (A.coker po.inr).π) hinl hinr
    have hpo2 := po.uniq _ _ (by rw [A.assoc, po.condition, ← A.assoc])
      (A.coker po.inr).π rfl rfl
    exact hpo1.trans hpo2.symm

private lemma pullback_coker_mono {X Y Z : A.Obj} (s : A.Hom X Z) (f : A.Hom Y Z) :
    ∃ m : A.Hom (A.coker (A.pullback s f).snd).obj (A.coker s).obj, IsMono A.toAddCat m := by
  let pb := A.pullback s f
  have hcomp : A.comp (A.comp (A.coker s).π f) pb.snd = A.zero pb.obj (A.coker s).obj := by
    rw [A.assoc, ← pb.condition, ← A.assoc, (A.coker s).condition, A.comp_zero]
  let m := (A.coker pb.snd).desc (A.comp (A.coker s).π f) hcomp
  have hm_fac : A.comp m (A.coker pb.snd).π = A.comp (A.coker s).π f :=
    (A.coker pb.snd).fac _ hcomp
  refine ⟨m, ?_⟩
  intro W g hg
  -- Factor s = im.mono ∘ im.epi
  let im := A.imageFac s
  -- Pull back (A.coker pb.snd).π along g to get an epi e : Q → W with g ∘ e = (coker pb.snd).π ∘ u
  let pb1 := A.pullback (A.coker pb.snd).π g
  have he1 : IsEpi A.toAddCat pb1.snd := A.pullback_epi (A.coker pb.snd).π g (isEpi_coker pb.snd)
  apply he1
  -- Goal: g ∘ pb1.snd = 0. Since g ∘ pb1.snd = (coker pb.snd).π ∘ pb1.fst,
  -- it suffices to show f ∘ pb1.fst factors through s (up to an epi).
  rw [← pb1.condition]
  -- Check (coker im.mono).π ∘ (f ∘ pb1.fst) = 0:
  have hcok_s_im : A.comp (A.coker im.mono).π s = A.zero X (A.coker im.mono).obj := by
    calc A.comp (A.coker im.mono).π s
        = A.comp (A.coker im.mono).π (A.comp im.mono im.epi) := by rw [im.fac]
      _ = A.comp (A.comp (A.coker im.mono).π im.mono) im.epi := (A.assoc _ _ _).symm
      _ = A.zero X (A.coker im.mono).obj := by rw [(A.coker im.mono).condition, A.comp_zero]
  let d := (A.coker s).desc (A.coker im.mono).π hcok_s_im
  have hd : A.comp d (A.coker s).π = (A.coker im.mono).π := (A.coker s).fac _ _
  have hzero_im : A.comp (A.coker im.mono).π (A.comp f pb1.fst) =
      A.zero pb1.obj (A.coker im.mono).obj := by
    rw [← hd, A.assoc, ← A.assoc (A.coker s).π f pb1.fst, ← hm_fac,
        A.assoc m (A.coker pb.snd).π pb1.fst, pb1.condition,
        ← A.assoc m g pb1.snd, hg, A.comp_zero, A.zero_comp]
  rcases A.mono_is_ker_coker im.mono im.isMono (A.comp f pb1.fst) hzero_im with ⟨k, hk⟩
  -- Pull back im.epi : X ↠ im.obj along k : pb1.obj → im.obj
  let pb2 := A.pullback im.epi k
  have he2 : IsEpi A.toAddCat pb2.snd := A.pullback_epi im.epi k im.isEpi
  apply he2
  -- Show pb1.fst ∘ pb2.snd factors through pb.snd
  have hsq : A.comp s pb2.fst = A.comp f (A.comp pb1.fst pb2.snd) := by
    calc A.comp s pb2.fst
        = A.comp (A.comp im.mono im.epi) pb2.fst := by rw [im.fac]
      _ = A.comp im.mono (A.comp im.epi pb2.fst) := A.assoc _ _ _
      _ = A.comp im.mono (A.comp k pb2.snd) := by rw [pb2.condition]
      _ = A.comp (A.comp im.mono k) pb2.snd := (A.assoc _ _ _).symm
      _ = A.comp f (A.comp pb1.fst pb2.snd) := by rw [hk, A.assoc]
  let l := pb.lift pb2.fst (A.comp pb1.fst pb2.snd) hsq
  have hl : A.comp pb.snd l = A.comp pb1.fst pb2.snd := pb.fac_snd _ _ hsq
  rw [A.assoc, ← hl, ← A.assoc, (A.coker pb.snd).condition, A.comp_zero]

private lemma pushout_ker_epi {Z X Y : A.Obj} (s : A.Hom Z X) (f : A.Hom Z Y) :
    ∃ e : A.Hom (A.ker s).obj (A.ker (A.pushout s f).inr).obj, IsEpi A.toAddCat e := by
  let po := A.pushout s f
  have hcomp : A.comp po.inr (A.comp f (A.ker s).ι) = A.zero (A.ker s).obj po.obj := by
    rw [← A.assoc, ← po.condition, A.assoc, (A.ker s).condition, A.zero_comp]
  let e := (A.ker po.inr).lift (A.comp f (A.ker s).ι) hcomp
  have he_fac : A.comp (A.ker po.inr).ι e = A.comp f (A.ker s).ι :=
    (A.ker po.inr).fac _ hcomp
  refine ⟨e, ?_⟩
  intro W g hg
  let im := A.imageFac s
  let po1 := A.pushout (A.ker po.inr).ι g
  have hm1 : IsMono A.toAddCat po1.inr := A.pushout_mono (A.ker po.inr).ι g (isMono_ker po.inr)
  apply hm1
  rw [← po1.condition]
  have hker_s_im : A.comp s (A.ker im.epi).ι = A.zero (A.ker im.epi).obj X := by
    calc A.comp s (A.ker im.epi).ι
        = A.comp (A.comp im.mono im.epi) (A.ker im.epi).ι := by rw [im.fac]
      _ = A.comp im.mono (A.comp im.epi (A.ker im.epi).ι) := A.assoc _ _ _
      _ = A.zero (A.ker im.epi).obj X := by rw [(A.ker im.epi).condition, A.zero_comp]
  let l := (A.ker s).lift (A.ker im.epi).ι hker_s_im
  have hl : A.comp (A.ker s).ι l = (A.ker im.epi).ι := (A.ker s).fac _ _
  have hzero_im : A.comp (A.comp po1.inl f) (A.ker im.epi).ι =
      A.zero (A.ker im.epi).obj po1.obj := by
    rw [← hl, ← A.assoc, A.assoc po1.inl f (A.ker s).ι, ← he_fac,
        ← A.assoc po1.inl (A.ker po.inr).ι e, po1.condition,
        A.assoc po1.inr g e, hg, A.zero_comp, A.comp_zero]
  rcases A.epi_is_coker_ker im.epi im.isEpi (A.comp po1.inl f) hzero_im with ⟨k, hk⟩
  let po2 := A.pushout im.mono k
  have hm2 : IsMono A.toAddCat po2.inr := A.pushout_mono im.mono k im.isMono
  apply hm2
  have hsq : A.comp po2.inl s = A.comp (A.comp po2.inr po1.inl) f := by
    calc A.comp po2.inl s
        = A.comp po2.inl (A.comp im.mono im.epi) := by rw [im.fac]
      _ = A.comp (A.comp po2.inl im.mono) im.epi := (A.assoc _ _ _).symm
      _ = A.comp (A.comp po2.inr k) im.epi := by rw [po2.condition]
      _ = A.comp po2.inr (A.comp k im.epi) := A.assoc _ _ _
      _ = A.comp (A.comp po2.inr po1.inl) f := by rw [hk, ← A.assoc]
  let d := po.desc po2.inl (A.comp po2.inr po1.inl) hsq
  have hd : A.comp d po.inr = A.comp po2.inr po1.inl := po.fac_inr _ _ hsq
  rw [← A.assoc, ← hd, A.assoc, (A.ker po.inr).condition, A.zero_comp]

end AbelianLemmas

/-! ## Section 2: Forward Direction — Serre Subcategory and Two-Sided Ore Class -/

section ForwardOre

variable (A : AbelianCat) (TT : HereditaryTorsionTheory A)

private lemma serre_of_hereditary : SerreSubcategory A TT.T where
  zero_mem := by
    apply TT.max_T
    intro Y _ f
    exact eq_zero_of_isZero_dom A.isZero_zeroObj f
  iso_closed := by
    intro X Y ⟨e⟩ hY
    apply TT.max_T
    intro F hF f
    have h0 : A.comp f e.inv = A.zero Y F := TT.orth hY hF (A.comp f e.inv)
    calc f = A.comp f (A.id X) := (A.comp_id f).symm
      _ = A.comp f (A.comp e.inv e.hom) := by rw [e.hom_inv_id]
      _ = A.comp (A.comp f e.inv) e.hom := (A.assoc f e.inv e.hom).symm
      _ = A.zero X F := by rw [h0, A.comp_zero]
  sub_closed := fun m hm hY => TT.hereditary m hm hY
  quot_closed := by
    intro X Y e he hX
    apply TT.max_T
    intro F hF f
    exact he f (TT.orth hX hF (A.comp f e))
  ext_closed := by
    intro X Y Z i p hse hX hZ
    apply TT.max_T
    intro F hF f
    have hfi : A.comp f i = A.zero X F := TT.orth hX hF (A.comp f i)
    -- Since p is epi and ker p = i, f factors through p
    have hker : A.comp f (A.ker p).ι = A.zero (A.ker p).obj F := by
      rcases hse.exact (A.ker p).ι (A.ker p).condition with ⟨k, hk⟩
      rw [← hk, ← A.assoc, hfi, A.comp_zero]
    rcases A.epi_is_coker_ker p hse.isEpi f hker with ⟨g, hg⟩
    have hg0 : g = A.zero Z F := TT.orth hZ hF g
    rw [← hg, hg0, A.comp_zero]

private lemma mem_T_of_isZero {X : A.Obj} (hX : IsZeroObj A.toAddCat X) : TT.T X := by
  apply TT.max_T
  intro F _ f
  exact eq_zero_of_isZero_dom hX f

private lemma ore_of_hereditary :
    TwoSidedOreClass A.toAddCat (TorsionIsoClass A TT.T) := by
  have hSerre := serre_of_hereditary A TT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- id_mem
    intro X
    exact ⟨mem_T_of_isZero A TT (ker_iso_of_isZero_ker X),
           mem_T_of_isZero A TT coker_iso_of_isZero_coker⟩
  · -- comp_mem
    intro X Y Z g f ⟨hkg, hcg⟩ ⟨hkf, hcf⟩
    constructor
    · -- ker (g ∘ f) ∈ T
      have h1 : A.comp g (A.comp f (A.ker (A.comp g f)).ι) = A.zero (A.ker (A.comp g f)).obj Z := by
        rw [← A.assoc, (A.ker (A.comp g f)).condition]
      let u := (A.ker g).lift (A.comp f (A.ker (A.comp g f)).ι) h1
      have hu : A.comp (A.ker g).ι u = A.comp f (A.ker (A.comp g f)).ι := (A.ker g).fac _ h1
      let im := A.imageFac u
      have hImT : TT.T im.obj := hSerre.sub_closed im.mono im.isMono hkg
      -- Construct short exact sequence ker f → ker (g ∘ f) ↠ im.obj
      have h2 : A.comp (A.comp g f) (A.ker f).ι = A.zero (A.ker f).obj Z := by
        rw [A.assoc, (A.ker f).condition, A.zero_comp]
      let ι1 := (A.ker (A.comp g f)).lift (A.ker f).ι h2
      have hι1 : A.comp (A.ker (A.comp g f)).ι ι1 = (A.ker f).ι := (A.ker (A.comp g f)).fac _ h2
      have hSE : ShortExact A ι1 im.epi := by
        refine ⟨?_, im.isEpi, ?_, ?_⟩
        · intro W k hk
          apply isMono_ker f
          rw [← hι1, A.assoc, hk, A.zero_comp]
        · apply im.isMono
          rw [← A.assoc, im.fac]
          apply isMono_ker g
          rw [← A.assoc, hu, A.assoc, hι1, (A.ker f).condition]
        · intro W h hh
          have hfh : A.comp f (A.comp (A.ker (A.comp g f)).ι h) = A.zero W Y := by
            rw [← A.assoc, ← hu, A.assoc, ← im.fac, A.assoc, hh, A.zero_comp, A.zero_comp]
          let k := (A.ker f).lift (A.comp (A.ker (A.comp g f)).ι h) hfh
          refine ⟨k, ?_⟩
          apply isMono_cancel (isMono_ker (A.comp g f))
          rw [← A.assoc, hι1, (A.ker f).fac]
      exact hSerre.ext_closed ι1 im.epi hSE hkf hImT
    · -- coker (g ∘ f) ∈ T
      have h1 : A.comp (A.comp (A.coker (A.comp g f)).π g) f =
          A.zero X (A.coker (A.comp g f)).obj := by
        rw [A.assoc, (A.coker (A.comp g f)).condition]
      let u := (A.coker f).desc (A.comp (A.coker (A.comp g f)).π g) h1
      have hu : A.comp u (A.coker f).π = A.comp (A.coker (A.comp g f)).π g :=
        (A.coker f).fac _ h1
      let im := A.imageFac u
      have hImT : TT.T im.obj := hSerre.quot_closed im.epi im.isEpi hcf
      have h2 : A.comp (A.coker g).π (A.comp g f) = A.zero X (A.coker g).obj := by
        rw [← A.assoc, (A.coker g).condition, A.comp_zero]
      let π2 := (A.coker (A.comp g f)).desc (A.coker g).π h2
      have hπ2 : A.comp π2 (A.coker (A.comp g f)).π = (A.coker g).π :=
        (A.coker (A.comp g f)).fac _ h2
      have hSE : ShortExact A im.mono π2 := by
        refine ⟨im.isMono, ?_, ?_, ?_⟩
        · intro W k hk
          apply isEpi_coker g
          rw [← hπ2, ← A.assoc, hk, A.comp_zero]
        · apply im.isEpi
          rw [A.assoc, im.fac]
          apply isEpi_coker f
          rw [A.assoc, hu, ← A.assoc, hπ2, (A.coker g).condition]
        · intro W h hh
          -- We need k : W → im.obj with im.mono ∘ k = h.
          -- Since im.mono is mono, it suffices to show (coker im.mono).π ∘ h = 0.
          apply A.mono_is_ker_coker im.mono im.isMono h
          -- Show (coker im.mono).π factors through π2:
          have hc1 : A.comp (A.comp (A.coker im.mono).π (A.coker (A.comp g f)).π) g =
              A.zero Y (A.coker im.mono).obj := by
            calc A.comp (A.comp (A.coker im.mono).π (A.coker (A.comp g f)).π) g
                = A.comp (A.coker im.mono).π (A.comp (A.coker (A.comp g f)).π g) := A.assoc _ _ _
              _ = A.comp (A.coker im.mono).π (A.comp u (A.coker f).π) := by rw [← hu]
              _ = A.comp (A.coker im.mono).π (A.comp (A.comp im.mono im.epi) (A.coker f).π) := by rw [im.fac]
              _ = A.comp (A.comp (A.coker im.mono).π im.mono) (A.comp im.epi (A.coker f).π) := by
                    rw [A.assoc, ← A.assoc]
              _ = A.zero Y (A.coker im.mono).obj := by rw [(A.coker im.mono).condition, A.comp_zero]
          let d := (A.coker g).desc (A.comp (A.coker im.mono).π (A.coker (A.comp g f)).π) hc1
          have hd : A.comp d (A.coker g).π =
              A.comp (A.coker im.mono).π (A.coker (A.comp g f)).π := (A.coker g).fac _ hc1
          have hd2 : A.comp d π2 = (A.coker im.mono).π := by
            apply isEpi_cancel (isEpi_coker (A.comp g f))
            rw [A.assoc, hπ2, hd]
          rw [← hd2, A.assoc, hh, A.zero_comp]
      exact hSerre.ext_closed im.mono π2 hSE hImT hcg
  · -- right_ore
    intro X Y Z s f ⟨hks, hcs⟩
    let pb := A.pullback s f
    refine ⟨pb.obj, pb.snd, pb.fst, ?_, pb.condition⟩
    refine ⟨hSerre.iso_closed ⟨pullback_ker_iso s f⟩ hks, ?_⟩
    rcases pullback_coker_mono s f with ⟨m, hm⟩
    exact hSerre.sub_closed m hm hcs
  · -- left_ore
    intro Z X Y s f ⟨hks, hcs⟩
    let po := A.pushout s f
    refine ⟨po.obj, po.inr, po.inl, ?_, po.condition⟩
    refine ⟨?_, hSerre.iso_closed ⟨isoSymm (pushout_coker_iso s f)⟩ hcs⟩
    · rcases pushout_ker_epi s f with ⟨e, he⟩
      exact hSerre.quot_closed e he hks
  · -- right_cancel
    intro X Y Z s f ⟨hks, _⟩ hsf
    refine ⟨(A.ker f).obj, (A.ker f).ι, ?_, (A.ker f).condition⟩
    refine ⟨mem_T_of_isZero A TT ((isMono_iff_ker_zero _).mp (isMono_ker f)), ?_⟩
    -- coker (ker f).ι ≅ im f ↪ ker s ∈ T
    let im := A.imageFac f
    have him : A.comp s im.mono = A.zero im.obj Z := by
      apply im.isEpi
      rw [A.assoc, im.fac, hsf]
    let m := (A.ker s).lift im.mono him
    have hm : IsMono A.toAddCat m := by
      intro W k hk
      apply im.isMono
      rw [← (A.ker s).fac im.mono him, A.assoc, hk, A.zero_comp]
    have hImT : TT.T im.obj := hSerre.sub_closed m hm hks
    exact hSerre.iso_closed ⟨coker_ker_iso_image f⟩ hImT
  · -- left_cancel
    intro X Y Z s f ⟨_, hcs⟩ hfs
    refine ⟨(A.coker f).obj, (A.coker f).π, ?_, (A.coker f).condition⟩
    refine ⟨?_, mem_T_of_isZero A TT ((isEpi_iff_coker_zero _).mp (isEpi_coker f))⟩
    -- ker (coker f).π ≅ im f, and coker s ↠ im f
    let im := A.imageFac f
    have him : A.comp im.epi s = A.zero X im.obj := by
      apply im.isMono
      rw [← A.assoc, im.fac, hfs]
    let e := (A.coker s).desc im.epi him
    have he : IsEpi A.toAddCat e := by
      intro W k hk
      apply im.isEpi
      rw [← (A.coker s).fac im.epi him, ← A.assoc, hk, A.comp_zero]
    have hImT : TT.T im.obj := hSerre.quot_closed e he hcs
    exact hSerre.iso_closed ⟨isoSymm (ker_coker_iso_image f)⟩ hImT


end ForwardOre

/-! ## Section 3: Forward Direction — Gabriel-Zisman Right-Fraction Additive Localization -/

section LocalizationConstruction

variable (A : AbelianCat) (TT : HereditaryTorsionTheory A)

private abbrev WClass : ∀ {X Y : A.Obj}, A.Hom X Y → Prop :=
  TorsionIsoClass A TT.T

private structure Roof (X Y : A.Obj) where
  apex : A.Obj
  den : A.Hom apex X
  num : A.Hom apex Y
  den_mem : WClass A TT den

private def RoofRel {X Y : A.Obj} (r1 r2 : Roof A TT X Y) : Prop :=
  ∃ (Z : A.Obj) (u1 : A.Hom Z r1.apex) (u2 : A.Hom Z r2.apex),
    WClass A TT (A.comp r1.den u1) ∧
    A.comp r1.den u1 = A.comp r2.den u2 ∧
    A.comp r1.num u1 = A.comp r2.num u2

private lemma roofRel_refl {X Y : A.Obj} (r : Roof A TT X Y) : RoofRel A TT r r :=
  ⟨r.apex, A.id r.apex, A.id r.apex, by rw [A.comp_id]; exact r.den_mem, rfl, rfl⟩

private lemma roofRel_symm {X Y : A.Obj} {r1 r2 : Roof A TT X Y}
    (h : RoofRel A TT r1 r2) : RoofRel A TT r2 r1 := by
  rcases h with ⟨Z, u1, u2, hW, hd, hn⟩
  exact ⟨Z, u2, u1, hd ▸ hW, hd.symm, hn.symm⟩

private lemma roofRel_trans {X Y : A.Obj} {r1 r2 r3 : Roof A TT X Y}
    (h12 : RoofRel A TT r1 r2) (h23 : RoofRel A TT r2 r3) : RoofRel A TT r1 r3 := by
  have hOre := ore_of_hereditary A TT
  rcases h12 with ⟨Z1, u1, u2, hW1, hd1, hn1⟩
  rcases h23 with ⟨Z2, v2, v3, hW2, hd2, hn2⟩
  -- Right Ore on (r2.den ∘ v2 ∈ W) and (r2.den ∘ u2)
  have hW1' : WClass A TT (A.comp r2.den u2) := hd1 ▸ hW1
  rcases hOre.right_ore (A.comp r2.den v2) (A.comp r2.den u2) hW2 with
    ⟨P, t, g, hWt, hsq⟩
  -- r2.den ∘ (v2 ∘ g - u2 ∘ t) = 0
  have hdiff : A.comp r2.den (A.add (A.comp v2 g) (A.neg (A.comp u2 t))) = A.zero P X := by
    rw [A.comp_add, comp_neg, ← A.assoc, ← A.assoc, hsq, add_right_neg]
  rcases hOre.right_cancel r2.den _ r2.den_mem hdiff with ⟨Q, w, hWw, hzero⟩
  have heq : A.comp (A.comp v2 g) w = A.comp (A.comp u2 t) w := by
    apply eq_of_sub_eq_zero
    rw [← neg_comp, ← A.add_comp, hzero]
  refine ⟨Q, A.comp (A.comp u1 t) w, A.comp (A.comp v3 g) w, ?_, ?_, ?_⟩
  · rw [← A.assoc, ← A.assoc]
    exact hOre.comp_mem (hOre.comp_mem hW1 hWt) hWw
  · calc A.comp r1.den (A.comp (A.comp u1 t) w)
        = A.comp (A.comp (A.comp r1.den u1) t) w := by rw [← A.assoc, ← A.assoc]
      _ = A.comp (A.comp (A.comp r2.den u2) t) w := by rw [hd1]
      _ = A.comp r2.den (A.comp (A.comp u2 t) w) := by rw [A.assoc r2.den u2 t, A.assoc]
      _ = A.comp r2.den (A.comp (A.comp v2 g) w) := by rw [heq]
      _ = A.comp (A.comp (A.comp r2.den v2) g) w := by rw [← A.assoc, ← A.assoc]
      _ = A.comp (A.comp (A.comp r3.den v3) g) w := by rw [hd2]
      _ = A.comp r3.den (A.comp (A.comp v3 g) w) := by rw [A.assoc r3.den v3 g, A.assoc]
  · calc A.comp r1.num (A.comp (A.comp u1 t) w)
        = A.comp (A.comp (A.comp r1.num u1) t) w := by rw [← A.assoc, ← A.assoc]
      _ = A.comp (A.comp (A.comp r2.num u2) t) w := by rw [hn1]
      _ = A.comp r2.num (A.comp (A.comp u2 t) w) := by rw [A.assoc r2.num u2 t, A.assoc]
      _ = A.comp r2.num (A.comp (A.comp v2 g) w) := by rw [heq]
      _ = A.comp (A.comp (A.comp r2.num v2) g) w := by rw [← A.assoc, ← A.assoc]
      _ = A.comp (A.comp (A.comp r3.num v3) g) w := by rw [hn2]
      _ = A.comp r3.num (A.comp (A.comp v3 g) w) := by rw [A.assoc r3.num v3 g, A.assoc]

private def roofSetoid (X Y : A.Obj) : Setoid (Roof A TT X Y) where
  r := RoofRel A TT
  iseqv := ⟨roofRel_refl A TT, roofRel_symm A TT, roofRel_trans A TT⟩

private abbrev LocHom (X Y : A.Obj) : Type 1 :=
  Quotient (roofSetoid A TT X Y)

private lemma roofRel_of_precomp {X Y : A.Obj} (r : Roof A TT X Y)
    {Z : A.Obj} (u : A.Hom Z r.apex) (hW : WClass A TT (A.comp r.den u)) :
    RoofRel A TT r ⟨Z, A.comp r.den u, A.comp r.num u, hW⟩ :=
  ⟨Z, u, A.id Z, hW, by rw [A.comp_id], by rw [A.comp_id]⟩

private lemma pullback_snd_mem {X Y Z : A.Obj} (s : A.Hom X Z) (f : A.Hom Y Z)
    (hs : WClass A TT s) : WClass A TT (A.pullback s f).snd := by
  have hSerre := serre_of_hereditary A TT
  refine ⟨hSerre.iso_closed ⟨pullback_ker_iso s f⟩ hs.1, ?_⟩
  rcases pullback_coker_mono s f with ⟨m, hm⟩
  exact hSerre.sub_closed m hm hs.2

private def roofId (X : A.Obj) : Roof A TT X X :=
  ⟨X, A.id X, A.id X, (ore_of_hereditary A TT).id_mem X⟩

private def roofZero (X Y : A.Obj) : Roof A TT X Y :=
  ⟨X, A.id X, A.zero X Y, (ore_of_hereditary A TT).id_mem X⟩

private def roofNeg {X Y : A.Obj} (r : Roof A TT X Y) : Roof A TT X Y :=
  ⟨r.apex, r.den, A.neg r.num, r.den_mem⟩

private def roofComp {X Y Z : A.Obj} (r2 : Roof A TT Y Z) (r1 : Roof A TT X Y) :
    Roof A TT X Z :=
  let pb := A.pullback r2.den r1.num
  have ht : WClass A TT pb.snd := pullback_snd_mem A TT r2.den r1.num r2.den_mem
  ⟨pb.obj, A.comp r1.den pb.snd, A.comp r2.num pb.fst,
   (ore_of_hereditary A TT).comp_mem r1.den_mem ht⟩

private def roofAdd {X Y : A.Obj} (r1 r2 : Roof A TT X Y) : Roof A TT X Y :=
  let pb := A.pullback r1.den r2.den
  have hu2 : WClass A TT pb.snd := pullback_snd_mem A TT r1.den r2.den r1.den_mem
  have hden : WClass A TT (A.comp r1.den pb.fst) := by
    rw [pb.condition]
    exact (ore_of_hereditary A TT).comp_mem r2.den_mem hu2
  ⟨pb.obj, A.comp r1.den pb.fst, A.add (A.comp r1.num pb.fst) (A.comp r2.num pb.snd), hden⟩

/-- Key characterization: any square `r2.den ∘ g = r1.num ∘ t` with `t ∈ W` represents
the same composite roof as `roofComp r2 r1`. -/
private lemma roofComp_eq_of_square {X Y Z : A.Obj} (r2 : Roof A TT Y Z) (r1 : Roof A TT X Y)
    {P : A.Obj} (t : A.Hom P r1.apex) (g : A.Hom P r2.apex)
    (ht : WClass A TT t) (hsq : A.comp r2.den g = A.comp r1.num t) :
    RoofRel A TT (roofComp A TT r2 r1)
      ⟨P, A.comp r1.den t, A.comp r2.num g, (ore_of_hereditary A TT).comp_mem r1.den_mem ht⟩ := by
  let pb := A.pullback r2.den r1.num
  let l := pb.lift g t hsq
  have hl1 : A.comp pb.fst l = g := pb.fac_fst g t hsq
  have hl2 : A.comp pb.snd l = t := pb.fac_snd g t hsq
  refine ⟨P, l, A.id P, ?_, ?_, ?_⟩
  · change WClass A TT (A.comp (A.comp r1.den pb.snd) l)
    rw [A.assoc, hl2]
    exact (ore_of_hereditary A TT).comp_mem r1.den_mem ht
  · change A.comp (A.comp r1.den pb.snd) l = A.comp (A.comp r1.den t) (A.id P)
    rw [A.assoc, hl2, A.comp_id]
  · change A.comp (A.comp r2.num pb.fst) l = A.comp (A.comp r2.num g) (A.id P)
    rw [A.assoc, hl1, A.comp_id]

private lemma roofAdd_eq_of_common {X Y : A.Obj} (r1 r2 : Roof A TT X Y)
    {P : A.Obj} (u1 : A.Hom P r1.apex) (u2 : A.Hom P r2.apex)
    (hW : WClass A TT (A.comp r1.den u1)) (hsq : A.comp r1.den u1 = A.comp r2.den u2) :
    RoofRel A TT (roofAdd A TT r1 r2)
      ⟨P, A.comp r1.den u1, A.add (A.comp r1.num u1) (A.comp r2.num u2), hW⟩ := by
  let pb := A.pullback r1.den r2.den
  let l := pb.lift u1 u2 hsq
  have hl1 : A.comp pb.fst l = u1 := pb.fac_fst u1 u2 hsq
  have hl2 : A.comp pb.snd l = u2 := pb.fac_snd u1 u2 hsq
  refine ⟨P, l, A.id P, ?_, ?_, ?_⟩
  · change WClass A TT (A.comp (A.comp r1.den pb.fst) l)
    rw [A.assoc, hl1]
    exact hW
  · change A.comp (A.comp r1.den pb.fst) l = A.comp (A.comp r1.den u1) (A.id P)
    rw [A.assoc, hl1, A.comp_id]
  · change A.comp (A.add (A.comp r1.num pb.fst) (A.comp r2.num pb.snd)) l =
      A.comp (A.add (A.comp r1.num u1) (A.comp r2.num u2)) (A.id P)
    rw [A.add_comp, A.assoc, A.assoc, hl1, hl2, A.comp_id]

private lemma roofComp_respects_right {X Y Z : A.Obj} (r2 : Roof A TT Y Z)
    {r1 r1' : Roof A TT X Y} (h1 : RoofRel A TT r1 r1') :
    RoofRel A TT (roofComp A TT r2 r1) (roofComp A TT r2 r1') := by
  have hOre := ore_of_hereditary A TT
  rcases h1 with ⟨W0, u1, u1', hW, hd, hn⟩
  -- Pull back r2.den along (r1.num ∘ u1)
  rcases hOre.right_ore r2.den (A.comp r1.num u1) r2.den_mem with ⟨P, t, g, hWt, hsq⟩
  have hsq1 : A.comp r2.den g = A.comp r1.num (A.comp u1 t) := by
    rw [← A.assoc, hsq]
  have hsq2 : A.comp r2.den g = A.comp r1'.num (A.comp u1' t) := by
    rw [← A.assoc, ← hn, hsq]
  -- Wait: u1 ∘ t might not be in W, only r1.den ∘ u1 ∘ t ∈ W!
  -- So compare directly using roofComp pullbacks:
  let pb1 := A.pullback r2.den r1.num
  let pb2 := A.pullback r2.den r1'.num
  let l1 := pb1.lift g (A.comp u1 t) hsq1
  let l2 := pb2.lift g (A.comp u1' t) hsq2
  refine ⟨P, l1, l2, ?_, ?_, ?_⟩
  · change WClass A TT (A.comp (A.comp r1.den pb1.snd) l1)
    rw [A.assoc, pb1.fac_snd, ← A.assoc]
    exact hOre.comp_mem hW hWt
  · change A.comp (A.comp r1.den pb1.snd) l1 = A.comp (A.comp r1'.den pb2.snd) l2
    rw [A.assoc, A.assoc, pb1.fac_snd, pb2.fac_snd, ← A.assoc, ← A.assoc, hd]
  · change A.comp (A.comp r2.num pb1.fst) l1 = A.comp (A.comp r2.num pb2.fst) l2
    rw [A.assoc, A.assoc, pb1.fac_fst, pb2.fac_fst]

private lemma roofComp_respects_left {X Y Z : A.Obj} {r2 r2' : Roof A TT Y Z}
    (h2 : RoofRel A TT r2 r2') (r1 : Roof A TT X Y) :
    RoofRel A TT (roofComp A TT r2 r1) (roofComp A TT r2' r1) := by
  have hOre := ore_of_hereditary A TT
  rcases h2 with ⟨W0, u2, u2', hW, hd, hn⟩
  rcases hOre.right_ore (A.comp r2.den u2) r1.num hW with ⟨P, t, g, hWt, hsq⟩
  let pb1 := A.pullback r2.den r1.num
  let pb2 := A.pullback r2'.den r1.num
  have hsq1 : A.comp r2.den (A.comp u2 g) = A.comp r1.num t := by rw [← A.assoc, hsq]
  have hsq2 : A.comp r2'.den (A.comp u2' g) = A.comp r1.num t := by rw [← A.assoc, ← hd, hsq]
  let l1 := pb1.lift (A.comp u2 g) t hsq1
  let l2 := pb2.lift (A.comp u2' g) t hsq2
  refine ⟨P, l1, l2, ?_, ?_, ?_⟩
  · change WClass A TT (A.comp (A.comp r1.den pb1.snd) l1)
    rw [A.assoc, pb1.fac_snd]
    exact hOre.comp_mem r1.den_mem hWt
  · change A.comp (A.comp r1.den pb1.snd) l1 = A.comp (A.comp r1.den pb2.snd) l2
    rw [A.assoc, A.assoc, pb1.fac_snd, pb2.fac_snd]
  · change A.comp (A.comp r2.num pb1.fst) l1 = A.comp (A.comp r2'.num pb2.fst) l2
    rw [A.assoc, A.assoc, pb1.fac_fst, pb2.fac_fst, ← A.assoc, ← A.assoc, hn]

private lemma roofNeg_respects {X Y : A.Obj} {r1 r2 : Roof A TT X Y}
    (h : RoofRel A TT r1 r2) : RoofRel A TT (roofNeg A TT r1) (roofNeg A TT r2) := by
  rcases h with ⟨Z, u1, u2, hW, hd, hn⟩
  exact ⟨Z, u1, u2, hW, hd, by change A.comp (A.neg r1.num) u1 = A.comp (A.neg r2.num) u2
                               rw [neg_comp, neg_comp, hn]⟩

private lemma roofAdd_respects {X Y : A.Obj} {r1 r1' r2 r2' : Roof A TT X Y}
    (h1 : RoofRel A TT r1 r1') (h2 : RoofRel A TT r2 r2') :
    RoofRel A TT (roofAdd A TT r1 r2) (roofAdd A TT r1' r2') := by
  have hOre := ore_of_hereditary A TT
  rcases h1 with ⟨Z1, u1, u1', hW1, hd1, hn1⟩
  rcases h2 with ⟨Z2, u2, u2', hW2, hd2, hn2⟩
  rcases hOre.right_ore (A.comp r1.den u1) (A.comp r2.den u2) hW1 with ⟨P, v2, v1, hWv2, hsq⟩
  have hW : WClass A TT (A.comp r1.den (A.comp u1 v1)) := by
    rw [← A.assoc, hsq]
    exact hOre.comp_mem hW2 hWv2
  have hsq12 : A.comp r1.den (A.comp u1 v1) = A.comp r2.den (A.comp u2 v2) := by
    rw [← A.assoc, ← A.assoc, hsq]
  have hsq12' : A.comp r1'.den (A.comp u1' v1) = A.comp r2'.den (A.comp u2' v2) := by
    rw [← A.assoc, ← A.assoc, ← hd1, ← hd2, hsq]
  have hW' : WClass A TT (A.comp r1'.den (A.comp u1' v1)) := by
    rw [← A.assoc, ← hd1, A.assoc]; exact hW
  have hA1 := roofAdd_eq_of_common A TT r1 r2 (A.comp u1 v1) (A.comp u2 v2) hW hsq12
  have hA2 := roofAdd_eq_of_common A TT r1' r2' (A.comp u1' v1) (A.comp u2' v2) hW' hsq12'
  refine roofRel_trans A TT hA1 (roofRel_trans A TT ?_ (roofRel_symm A TT hA2))
  refine ⟨P, A.id P, A.id P, by dsimp only; rw [A.comp_id]; exact hW, ?_, ?_⟩
  · dsimp only; rw [A.comp_id, A.comp_id, ← A.assoc, ← A.assoc, hd1]
  · dsimp only; rw [A.comp_id, A.comp_id, ← A.assoc, ← A.assoc, ← A.assoc, ← A.assoc, hn1, hn2]

private def locId (X : A.Obj) : LocHom A TT X X :=
  Quotient.mk (roofSetoid A TT X X) (roofId A TT X)

private def locZero (X Y : A.Obj) : LocHom A TT X Y :=
  Quotient.mk (roofSetoid A TT X Y) (roofZero A TT X Y)

private def locNeg {X Y : A.Obj} : LocHom A TT X Y → LocHom A TT X Y :=
  Quotient.lift (fun r => Quotient.mk (roofSetoid A TT X Y) (roofNeg A TT r))
    (fun _ _ h => Quotient.sound (roofNeg_respects A TT h))

private def locComp {X Y Z : A.Obj} :
    LocHom A TT Y Z → LocHom A TT X Y → LocHom A TT X Z :=
  Quotient.lift₂ (fun r2 r1 => Quotient.mk (roofSetoid A TT X Z) (roofComp A TT r2 r1))
    (fun _ _ _ _ h2 h1 => Quotient.sound
      (roofRel_trans A TT (roofComp_respects_left A TT h2 _) (roofComp_respects_right A TT _ h1)))

private def locAdd {X Y : A.Obj} :
    LocHom A TT X Y → LocHom A TT X Y → LocHom A TT X Y :=
  Quotient.lift₂ (fun r1 r2 => Quotient.mk (roofSetoid A TT X Y) (roofAdd A TT r1 r2))
    (fun _ _ _ _ h1 h2 => Quotient.sound (roofAdd_respects A TT h1 h2))

private abbrev locCat : AddCat where
  Obj := A.Obj
  Hom := LocHom A TT
  id := locId A TT
  comp := locComp A TT
  zero := locZero A TT
  add := locAdd A TT
  neg := locNeg A TT
  id_comp := by
    intro X Y
    refine Quotient.ind (fun r => Quotient.sound ?_)
    have hsq : A.comp (roofId A TT Y).den r.num = A.comp r.num (A.id r.apex) := by
      change A.comp (A.id Y) r.num = A.comp r.num (A.id r.apex)
      rw [A.id_comp, A.comp_id]
    have h := roofComp_eq_of_square A TT (roofId A TT Y) r (A.id r.apex) r.num
      ((ore_of_hereditary A TT).id_mem r.apex) hsq
    refine roofRel_trans A TT h ?_
    refine ⟨r.apex, A.id r.apex, A.id r.apex, ?_, ?_, ?_⟩
    · dsimp only; simp only [A.comp_id]; exact r.den_mem
    · dsimp only; simp only [A.comp_id]
    · dsimp only [roofId]; simp only [A.id_comp, A.comp_id]
  comp_id := by
    intro X Y
    refine Quotient.ind (fun r => Quotient.sound ?_)
    have hsq : A.comp r.den (A.id r.apex) = A.comp (roofId A TT X).num r.den := by
      change A.comp r.den (A.id r.apex) = A.comp (A.id X) r.den
      rw [A.comp_id, A.id_comp]
    have h := roofComp_eq_of_square A TT r (roofId A TT X) r.den (A.id r.apex) r.den_mem hsq
    refine roofRel_trans A TT h ?_
    refine ⟨r.apex, A.id r.apex, A.id r.apex, ?_, ?_, ?_⟩
    · change WClass A TT (A.comp (A.comp (A.id X) r.den) (A.id r.apex))
      rw [A.id_comp, A.comp_id]; exact r.den_mem
    · change A.comp (A.comp (A.id X) r.den) (A.id r.apex) = A.comp r.den (A.id r.apex)
      rw [A.id_comp]
    · rw [A.comp_id, A.comp_id]
  assoc := by
    intro W X Y Z
    refine Quotient.ind (fun r3 => Quotient.ind (fun r2 => Quotient.ind (fun r1 => Quotient.sound ?_)))
    have hOre := ore_of_hereditary A TT
    -- Compute (r3 ∘ r2) ∘ r1 and r3 ∘ (r2 ∘ r1) via common Ore squares
    rcases hOre.right_ore r2.den r1.num r2.den_mem with ⟨P1, t1, g1, hWt1, hsq1⟩
    rcases hOre.right_ore r3.den (A.comp r2.num g1) r3.den_mem with ⟨P2, t2, g2, hWt2, hsq2⟩
    have h12 : RoofRel A TT (roofComp A TT r2 r1)
        ⟨P1, A.comp r1.den t1, A.comp r2.num g1, hOre.comp_mem r1.den_mem hWt1⟩ :=
      roofComp_eq_of_square A TT r2 r1 t1 g1 hWt1 hsq1
    have hLHS : RoofRel A TT (roofComp A TT r3 (roofComp A TT r2 r1))
        ⟨P2, A.comp (A.comp r1.den t1) t2, A.comp r3.num g2,
         hOre.comp_mem (hOre.comp_mem r1.den_mem hWt1) hWt2⟩ :=
      roofRel_trans A TT (roofComp_respects_right A TT r3 h12)
        (roofComp_eq_of_square A TT r3 ⟨P1, A.comp r1.den t1, A.comp r2.num g1, hOre.comp_mem r1.den_mem hWt1⟩
          t2 g2 hWt2 hsq2)
    -- Now right-hand side:
    rcases hOre.right_ore r3.den r2.num r3.den_mem with ⟨Q1, s1, k1, hWs1, hsq3⟩
    have h23 : RoofRel A TT (roofComp A TT r3 r2)
        ⟨Q1, A.comp r2.den s1, A.comp r3.num k1, hOre.comp_mem r2.den_mem hWs1⟩ :=
      roofComp_eq_of_square A TT r3 r2 s1 k1 hWs1 hsq3
    let pb := A.pullback r3.den r2.num
    -- Compare via roofComp_respects_left on h23 and explicit roofComp_eq_of_square
    have hsq_g2 : A.comp r3.den g2 = A.comp r2.num (A.comp g1 t2) := by
      rw [← A.assoc, hsq2]
    let l := pb.lift g2 (A.comp g1 t2) hsq_g2
    have hsq_rhs : A.comp (roofComp A TT r3 r2).den l = A.comp r1.num (A.comp t1 t2) := by
      change A.comp (A.comp r2.den pb.snd) l = A.comp r1.num (A.comp t1 t2)
      rw [A.assoc, pb.fac_snd, ← A.assoc, hsq1, A.assoc]
    have hRHS := roofComp_eq_of_square A TT (roofComp A TT r3 r2) r1 (A.comp t1 t2) l
      (hOre.comp_mem hWt1 hWt2) hsq_rhs
    refine roofRel_trans A TT hRHS (roofRel_trans A TT ?_ (roofRel_symm A TT hLHS))
    refine ⟨P2, A.id P2, A.id P2, ?_, ?_, ?_⟩
    · dsimp only; rw [A.comp_id]; exact hOre.comp_mem r1.den_mem (hOre.comp_mem hWt1 hWt2)
    · dsimp only; rw [A.comp_id, A.comp_id, A.assoc]
    · change A.comp (A.comp (A.comp r3.num pb.fst) l) (A.id P2) =
        A.comp (A.comp r3.num g2) (A.id P2)
      rw [A.comp_id, A.comp_id, A.assoc, pb.fac_fst]
  add_assoc := by
    intro X Y
    refine Quotient.ind (fun r1 => Quotient.ind (fun r2 => Quotient.ind (fun r3 => Quotient.sound ?_)))
    have hOre := ore_of_hereditary A TT
    -- Find common denominator for r1, r2, r3
    let pb12 := A.pullback r1.den r2.den
    have hW12 : WClass A TT (A.comp r1.den pb12.fst) := by
      rw [pb12.condition]
      exact hOre.comp_mem r2.den_mem (pullback_snd_mem A TT r1.den r2.den r1.den_mem)
    let pb123 := A.pullback (A.comp r1.den pb12.fst) r3.den
    have hW123 : WClass A TT (A.comp (A.comp r1.den pb12.fst) pb123.fst) := by
      rw [pb123.condition]
      exact hOre.comp_mem r3.den_mem (pullback_snd_mem A TT _ _ hW12)
    let u1 := A.comp pb12.fst pb123.fst
    let u2 := A.comp pb12.snd pb123.fst
    let u3 := pb123.snd
    have hd12 : A.comp r1.den u1 = A.comp r2.den u2 := by
      calc A.comp r1.den (A.comp pb12.fst pb123.fst)
          = A.comp (A.comp r1.den pb12.fst) pb123.fst := (A.assoc _ _ _).symm
        _ = A.comp (A.comp r2.den pb12.snd) pb123.fst :=
            congrArg (fun h => A.comp h pb123.fst) pb12.condition
        _ = A.comp r2.den (A.comp pb12.snd pb123.fst) := A.assoc _ _ _
    have hd13 : A.comp r1.den u1 = A.comp r3.den u3 := by
      dsimp [u1, u3]; rw [← A.assoc, pb123.condition]
    have hd23 : A.comp r2.den u2 = A.comp r3.den u3 := hd12.symm.trans hd13
    have hWu1 : WClass A TT (A.comp r1.den u1) := by dsimp [u1]; rw [← A.assoc]; exact hW123
    have hWu2 : WClass A TT (A.comp r2.den u2) := hd12 ▸ hWu1
    have hL1 := roofAdd_eq_of_common A TT r1 r2 u1 u2 hWu1 hd12
    have hL := roofRel_trans A TT (roofAdd_respects A TT hL1 (roofRel_refl A TT r3))
      (roofAdd_eq_of_common A TT _ r3 (A.id pb123.obj) u3 (by rw [A.comp_id]; exact hWu1)
        (by rw [A.comp_id]; exact hd13))
    have hR1 := roofAdd_eq_of_common A TT r2 r3 u2 u3 hWu2 hd23
    have hR := roofRel_trans A TT (roofAdd_respects A TT (roofRel_refl A TT r1) hR1)
      (roofAdd_eq_of_common A TT r1 _ u1 (A.id pb123.obj) hWu1
        (by rw [A.comp_id]; exact hd12))
    refine roofRel_trans A TT hL (roofRel_trans A TT ?_ (roofRel_symm A TT hR))
    refine ⟨pb123.obj, A.id pb123.obj, A.id pb123.obj, ?_, ?_, ?_⟩
    · dsimp only; simp only [A.comp_id]; exact hWu1
    · dsimp only; simp only [A.comp_id]
    · dsimp only; simp only [A.comp_id, A.add_assoc]
  zero_add := by
    intro X Y
    refine Quotient.ind (fun r => Quotient.sound ?_)
    have hsq : A.comp (roofZero A TT X Y).den r.den = A.comp r.den (A.id r.apex) := by
      change A.comp (A.id X) r.den = A.comp r.den (A.id r.apex)
      rw [A.id_comp, A.comp_id]
    have h := roofAdd_eq_of_common A TT (roofZero A TT X Y) r r.den (A.id r.apex)
      (by change WClass A TT (A.comp (A.id X) r.den); rw [A.id_comp]; exact r.den_mem) hsq
    refine roofRel_trans A TT h ?_
    refine ⟨r.apex, A.id r.apex, A.id r.apex, ?_, ?_, ?_⟩
    · change WClass A TT (A.comp (A.comp (A.id X) r.den) (A.id r.apex))
      rw [A.id_comp, A.comp_id]; exact r.den_mem
    · change A.comp (A.comp (A.id X) r.den) (A.id r.apex) = A.comp r.den (A.id r.apex)
      rw [A.id_comp]
    · change A.comp (A.add (A.comp (A.zero X Y) r.den) (A.comp r.num (A.id r.apex))) (A.id r.apex) =
        A.comp r.num (A.id r.apex)
      rw [A.comp_zero, A.zero_add, A.comp_id]
  add_comm := by
    intro X Y
    refine Quotient.ind (fun r1 => Quotient.ind (fun r2 => Quotient.sound ?_))
    have hOre := ore_of_hereditary A TT
    let pb := A.pullback r1.den r2.den
    have hW1 : WClass A TT (A.comp r1.den pb.fst) := by
      rw [pb.condition]
      exact hOre.comp_mem r2.den_mem (pullback_snd_mem A TT r1.den r2.den r1.den_mem)
    have hW2 : WClass A TT (A.comp r2.den pb.snd) := pb.condition ▸ hW1
    have h1 := roofAdd_eq_of_common A TT r1 r2 pb.fst pb.snd hW1 pb.condition
    have h2 := roofAdd_eq_of_common A TT r2 r1 pb.snd pb.fst hW2 pb.condition.symm
    refine roofRel_trans A TT h1 (roofRel_trans A TT ?_ (roofRel_symm A TT h2))
    refine ⟨pb.obj, A.id pb.obj, A.id pb.obj, by dsimp only; rw [A.comp_id]; exact hW1, ?_, ?_⟩
    · dsimp only; rw [A.comp_id, A.comp_id, pb.condition]
    · dsimp only; rw [A.comp_id, A.comp_id, A.add_comm]
  add_left_neg := by
    intro X Y
    refine Quotient.ind (fun r => Quotient.sound ?_)
    have h := roofAdd_eq_of_common A TT (roofNeg A TT r) r (A.id r.apex) (A.id r.apex)
      (by change WClass A TT (A.comp r.den (A.id r.apex)); rw [A.comp_id]; exact r.den_mem) rfl
    refine roofRel_trans A TT h ?_
    refine ⟨r.apex, A.id r.apex, r.den, ?_, ?_, ?_⟩
    · dsimp only [roofNeg]; rw [A.comp_id, A.comp_id]; exact r.den_mem
    · dsimp only [roofNeg, roofZero]; rw [A.comp_id, A.comp_id, A.id_comp]
    · dsimp only [roofNeg, roofZero]
      rw [A.comp_id, A.comp_id, A.comp_id, A.add_left_neg, A.comp_zero]
  comp_zero := by
    intro X Y Z
    refine Quotient.ind (fun r => Quotient.sound ?_)
    have hsq : A.comp (roofZero A TT Y Z).den r.num = A.comp r.num (A.id r.apex) := by
      change A.comp (A.id Y) r.num = A.comp r.num (A.id r.apex)
      rw [A.id_comp, A.comp_id]
    have h := roofComp_eq_of_square A TT (roofZero A TT Y Z) r (A.id r.apex) r.num
      ((ore_of_hereditary A TT).id_mem r.apex) hsq
    refine roofRel_trans A TT h ?_
    refine ⟨r.apex, A.id r.apex, r.den, ?_, ?_, ?_⟩
    · dsimp only; rw [A.comp_id, A.comp_id]; exact r.den_mem
    · dsimp only [roofZero]; rw [A.comp_id, A.comp_id, A.id_comp]
    · dsimp only [roofZero]; rw [A.comp_zero, A.comp_zero, A.comp_zero]
  zero_comp := by
    intro X Y Z
    refine Quotient.ind (fun r => Quotient.sound ?_)
    have hsq : A.comp r.den (A.zero X r.apex) = A.comp (roofZero A TT X Y).num (A.id X) := by
      change A.comp r.den (A.zero X r.apex) = A.comp (A.zero X Y) (A.id X)
      rw [A.zero_comp, A.comp_zero]
    have h := roofComp_eq_of_square A TT r (roofZero A TT X Y) (A.id X) (A.zero X r.apex)
      ((ore_of_hereditary A TT).id_mem X) hsq
    refine roofRel_trans A TT h ?_
    refine ⟨X, A.id X, A.id X, ?_, ?_, ?_⟩
    · change WClass A TT (A.comp (A.comp (A.id X) (A.id X)) (A.id X))
      simp only [A.id_comp]; exact (ore_of_hereditary A TT).id_mem X
    · dsimp only [roofZero]; simp only [A.id_comp]
    · dsimp only [roofZero]; simp only [A.zero_comp, A.comp_zero]
  comp_add := by
    intro X Y Z
    refine Quotient.ind (fun g => Quotient.ind (fun f1 => Quotient.ind (fun f2 => Quotient.sound ?_)))
    have hOre := ore_of_hereditary A TT
    -- Common denominator for f1, f2
    let pb := A.pullback f1.den f2.den
    have hW1 : WClass A TT (A.comp f1.den pb.fst) := by
      rw [pb.condition]
      exact hOre.comp_mem f2.den_mem (pullback_snd_mem A TT f1.den f2.den f1.den_mem)
    -- Ore squares for g with (f1.num ∘ pb.fst) and (f2.num ∘ pb.snd)
    rcases hOre.right_ore g.den (A.comp f1.num pb.fst) g.den_mem with ⟨P1, t1, k1, hWt1, hsq1⟩
    rcases hOre.right_ore g.den (A.comp (A.comp f2.num pb.snd) t1) g.den_mem with
      ⟨P2, t2, k2, hWt2, hsq2⟩
    have hsq_sum : A.comp g.den (A.add (A.comp k1 t2) k2) =
        A.comp (A.add (A.comp f1.num pb.fst) (A.comp f2.num pb.snd)) (A.comp t1 t2) := by
      rw [A.comp_add, ← A.assoc, hsq1, hsq2, A.add_comp, A.assoc, A.assoc, A.assoc]
    have hWt12 : WClass A TT (A.comp t1 t2) := hOre.comp_mem hWt1 hWt2
    have hLHS := roofComp_eq_of_square A TT g (roofAdd A TT f1 f2) (A.comp t1 t2)
      (A.add (A.comp k1 t2) k2) hWt12 hsq_sum
    -- Now RHS: g ∘ f1 and g ∘ f2
    let pb1 := A.pullback g.den f1.num
    let pb2 := A.pullback g.den f2.num
    have hsq1' : A.comp g.den (A.comp k1 t2) = A.comp f1.num (A.comp pb.fst (A.comp t1 t2)) := by
      rw [← A.assoc, hsq1, A.assoc, A.assoc]
    have hsq2' : A.comp g.den k2 = A.comp f2.num (A.comp pb.snd (A.comp t1 t2)) := by
      rw [hsq2, A.assoc, A.assoc]
    let l1 := pb1.lift (A.comp k1 t2) (A.comp pb.fst (A.comp t1 t2)) hsq1'
    let l2 := pb2.lift k2 (A.comp pb.snd (A.comp t1 t2)) hsq2'
    have hd_eq : A.comp (roofComp A TT g f1).den l1 = A.comp (roofComp A TT g f2).den l2 := by
      change A.comp (A.comp f1.den pb1.snd) l1 = A.comp (A.comp f2.den pb2.snd) l2
      rw [A.assoc, A.assoc, pb1.fac_snd, pb2.fac_snd, ← A.assoc, ← A.assoc, pb.condition, A.assoc, A.assoc]
    have hWl1 : WClass A TT (A.comp (roofComp A TT g f1).den l1) := by
      change WClass A TT (A.comp (A.comp f1.den pb1.snd) l1)
      rw [A.assoc, pb1.fac_snd, ← A.assoc]
      exact hOre.comp_mem hW1 hWt12
    have hRHS := roofAdd_eq_of_common A TT (roofComp A TT g f1) (roofComp A TT g f2) l1 l2 hWl1 hd_eq
    refine roofRel_trans A TT hLHS (roofRel_trans A TT ?_ (roofRel_symm A TT hRHS))
    refine ⟨P2, A.id P2, A.id P2, ?_, ?_, ?_⟩
    · rw [A.comp_id]; exact hOre.comp_mem hW1 hWt12
    · dsimp only [roofAdd, roofComp]
      rw [A.comp_id, A.comp_id, A.assoc f1.den pb1.snd l1, pb1.fac_snd, A.assoc]
    · change A.comp (A.comp g.num (A.add (A.comp k1 t2) k2)) (A.id P2) =
        A.comp (A.add (A.comp (A.comp g.num pb1.fst) l1) (A.comp (A.comp g.num pb2.fst) l2)) (A.id P2)
      rw [A.comp_add, A.assoc, A.assoc, pb1.fac_fst, pb2.fac_fst]
  add_comp := by
    intro X Y Z
    refine Quotient.ind (fun g1 => Quotient.ind (fun g2 => Quotient.ind (fun f => Quotient.sound ?_)))
    have hOre := ore_of_hereditary A TT
    let pb := A.pullback g1.den g2.den
    have hWg : WClass A TT (A.comp g1.den pb.fst) := by
      rw [pb.condition]
      exact hOre.comp_mem g2.den_mem (pullback_snd_mem A TT g1.den g2.den g1.den_mem)
    rcases hOre.right_ore (A.comp g1.den pb.fst) f.num hWg with ⟨P, t, k, hWt, hsq⟩
    have hLHS := roofComp_eq_of_square A TT (roofAdd A TT g1 g2) f t k hWt hsq
    let pb1 := A.pullback g1.den f.num
    let pb2 := A.pullback g2.den f.num
    have hsq1 : A.comp g1.den (A.comp pb.fst k) = A.comp f.num t := by rw [← A.assoc, hsq]
    have hsq2 : A.comp g2.den (A.comp pb.snd k) = A.comp f.num t := by
      rw [← A.assoc, ← pb.condition, hsq]
    let l1 := pb1.lift (A.comp pb.fst k) t hsq1
    let l2 := pb2.lift (A.comp pb.snd k) t hsq2
    have hd_eq : A.comp (roofComp A TT g1 f).den l1 = A.comp (roofComp A TT g2 f).den l2 := by
      change A.comp (A.comp f.den pb1.snd) l1 = A.comp (A.comp f.den pb2.snd) l2
      rw [A.assoc, A.assoc, pb1.fac_snd, pb2.fac_snd]
    have hWl1 : WClass A TT (A.comp (roofComp A TT g1 f).den l1) := by
      change WClass A TT (A.comp (A.comp f.den pb1.snd) l1)
      rw [A.assoc, pb1.fac_snd]
      exact hOre.comp_mem f.den_mem hWt
    have hRHS := roofAdd_eq_of_common A TT (roofComp A TT g1 f) (roofComp A TT g2 f) l1 l2 hWl1 hd_eq
    refine roofRel_trans A TT hLHS (roofRel_trans A TT ?_ (roofRel_symm A TT hRHS))
    refine ⟨P, A.id P, A.id P, by rw [A.comp_id]; exact hOre.comp_mem f.den_mem hWt, ?_, ?_⟩
    · dsimp only [roofComp]
      rw [A.comp_id, A.comp_id, A.assoc f.den pb1.snd l1, pb1.fac_snd]
    · change A.comp (A.comp (A.add (A.comp g1.num pb.fst) (A.comp g2.num pb.snd)) k) (A.id P) =
        A.comp (A.add (A.comp (A.comp g1.num pb1.fst) l1) (A.comp (A.comp g2.num pb2.fst) l2)) (A.id P)
      rw [A.add_comp, A.assoc, A.assoc, A.assoc, A.assoc, pb1.fac_fst, pb2.fac_fst]

private abbrev locFunctor : AddFunctor A.toAddCat (locCat A TT) where
  obj X := X
  map {X Y} f := Quotient.mk (roofSetoid A TT X Y)
    ⟨X, A.id X, f, (ore_of_hereditary A TT).id_mem X⟩
  map_id X := rfl
  map_comp {X Y Z} g f := by
    apply Quotient.sound
    have hsq : A.comp (A.id Y) f = A.comp f (A.id X) := by rw [A.id_comp, A.comp_id]
    have h := roofComp_eq_of_square A TT
      ⟨Y, A.id Y, g, (ore_of_hereditary A TT).id_mem Y⟩
      ⟨X, A.id X, f, (ore_of_hereditary A TT).id_mem X⟩
      (A.id X) f ((ore_of_hereditary A TT).id_mem X) hsq
    refine roofRel_symm A TT (roofRel_trans A TT h ?_)
    refine ⟨X, A.id X, A.id X,
      by dsimp only; simp only [A.id_comp, A.comp_id]; exact (ore_of_hereditary A TT).id_mem X,
      by dsimp only; simp only [A.id_comp, A.comp_id],
      rfl⟩
  map_zero X Y := rfl
  map_add {X Y} f g := by
    apply Quotient.sound
    have h := roofAdd_eq_of_common A TT
      ⟨X, A.id X, f, (ore_of_hereditary A TT).id_mem X⟩
      ⟨X, A.id X, g, (ore_of_hereditary A TT).id_mem X⟩
      (A.id X) (A.id X) (by rw [A.id_comp]; exact (ore_of_hereditary A TT).id_mem X) rfl
    refine roofRel_symm A TT (roofRel_trans A TT h ?_)
    refine ⟨X, A.id X, A.id X, by dsimp only; simp only [A.id_comp, A.comp_id]; exact (ore_of_hereditary A TT).id_mem X,
      by dsimp only; simp only [A.id_comp, A.comp_id], by dsimp only; simp only [A.comp_id]⟩

private lemma loc_inverts {X Y : A.Obj} (w : A.Hom X Y) (hw : WClass A TT w) :
    IsIso (locCat A TT) ((locFunctor A TT).map w) := by
  let inv : LocHom A TT Y X := Quotient.mk (roofSetoid A TT Y X) ⟨X, w, A.id X, hw⟩
  refine ⟨inv, ?_, ?_⟩
  · apply Quotient.sound
    have hsq : A.comp w (A.id X) = A.comp w (A.id X) := rfl
    have h := roofComp_eq_of_square A TT ⟨X, w, A.id X, hw⟩
      ⟨X, A.id X, w, (ore_of_hereditary A TT).id_mem X⟩
      (A.id X) (A.id X) ((ore_of_hereditary A TT).id_mem X) hsq
    refine roofRel_trans A TT h ?_
    exact ⟨X, A.id X, A.id X, by dsimp only; rw [A.id_comp, A.comp_id]; exact (ore_of_hereditary A TT).id_mem X,
      by dsimp only [roofId]; rw [A.id_comp, A.comp_id], by dsimp only [roofId]; rw [A.id_comp, A.comp_id]⟩
  · apply Quotient.sound
    have hsq : A.comp (A.id X) (A.id X) = A.comp (A.id X) (A.id X) := rfl
    have h := roofComp_eq_of_square A TT
      ⟨X, A.id X, w, (ore_of_hereditary A TT).id_mem X⟩ ⟨X, w, A.id X, hw⟩
      (A.id X) (A.id X) ((ore_of_hereditary A TT).id_mem X) hsq
    refine roofRel_trans A TT h ?_
    refine ⟨X, A.id X, w, ?_, ?_, ?_⟩
    · dsimp only; rw [A.comp_id, A.comp_id]; exact hw
    · dsimp only [roofId]; rw [A.comp_id, A.comp_id, A.id_comp]
    · dsimp only [roofId]; rw [A.comp_id, A.comp_id, A.id_comp]

private lemma loc_kernel_iff (X : A.Obj) :
    IsZeroObj (locCat A TT) ((locFunctor A TT).obj X) ↔ TT.T X := by
  have hSerre := serre_of_hereditary A TT
  constructor
  · intro h0
    have hrel : RoofRel A TT (roofId A TT X) (roofZero A TT X X) := Quotient.exact h0
    rcases hrel with ⟨Z, u1, u2, hW, hd, hn⟩
    dsimp only [roofId, roofZero] at u1 u2 hW hd hn
    rw [A.id_comp] at hW
    rw [A.id_comp, A.comp_zero] at hn
    -- u1 = 0 and u1 ∈ W, so coker (zero Z X) ∈ T.
    -- Since coker (zero Z X) ≅ X, we get X ∈ T!
    have hcok_iso : Iso A.toAddCat X (A.coker u1).obj := by
      refine ⟨(A.coker u1).π, (A.coker u1).desc (A.id X) (by rw [hn, A.zero_comp]), ?_, ?_⟩
      · exact (A.coker u1).fac (A.id X) _
      · apply isEpi_cancel (isEpi_coker u1)
        rw [A.assoc, (A.coker u1).fac, A.comp_id, A.id_comp]
    exact hSerre.iso_closed ⟨hcok_iso⟩ hW.2
  · intro hX
    apply Quotient.sound
    -- zero : zeroObj → X is in W!
    have h0W : WClass A TT (A.zero A.zeroObj X) := by
      refine ⟨mem_T_of_isZero A TT ?_, ?_⟩
      · exact (isMono_iff_ker_zero _).mp (fun g _ => eq_zero_of_isZero_cod A.isZero_zeroObj g)
      · exact hSerre.quot_closed (A.coker (A.zero A.zeroObj X)).π (isEpi_coker _) hX
    refine ⟨A.zeroObj, A.zero A.zeroObj X, A.zero A.zeroObj X, ?_, ?_, ?_⟩
    · change WClass A TT (A.comp (A.id X) (A.zero A.zeroObj X))
      rw [A.id_comp]; exact h0W
    · change A.comp (A.id X) (A.zero A.zeroObj X) = A.comp (A.id X) (A.zero A.zeroObj X)
      rfl
    · change A.comp (A.id X) (A.zero A.zeroObj X) = A.comp (A.zero X X) (A.zero A.zeroObj X)
      rw [A.id_comp, A.comp_zero]

private lemma loc_universal :
    Nonempty (UniversalAdditiveLocalization A (WClass A TT) TT.T) := by
  refine ⟨⟨locCat A TT, locFunctor A TT, fun w hw => loc_inverts A TT w hw,
    loc_kernel_iff A TT, ?_, ?_⟩⟩
  · -- factor
    intro D F hF
    let invF : ∀ {X Y : A.Obj} (w : A.Hom X Y), WClass A TT w → D.Hom (F.obj Y) (F.obj X) :=
      fun w hw => Classical.choose (hF w hw)
    have invF_left : ∀ {X Y : A.Obj} (w : A.Hom X Y) (hw : WClass A TT w),
        D.comp (invF w hw) (F.map w) = D.id (F.obj X) :=
      fun w hw => (Classical.choose_spec (hF w hw)).1
    have invF_right : ∀ {X Y : A.Obj} (w : A.Hom X Y) (hw : WClass A TT w),
        D.comp (F.map w) (invF w hw) = D.id (F.obj Y) :=
      fun w hw => (Classical.choose_spec (hF w hw)).2
    have map_roof_well : ∀ {X Y : A.Obj} (r1 r2 : Roof A TT X Y),
        RoofRel A TT r1 r2 →
        D.comp (F.map r1.num) (invF r1.den r1.den_mem) =
        D.comp (F.map r2.num) (invF r2.den r2.den_mem) := by
      intro X Y r1 r2 ⟨Z, u1, u2, hW, hd, hn⟩
      have h1 : D.comp (F.map r1.num) (D.comp (F.map u1) (invF (A.comp r1.den u1) hW)) =
          D.comp (F.map r1.num) (invF r1.den r1.den_mem) := by
        congr 1
        apply isMono_cancel (isMono_of_isIso (hF r1.den r1.den_mem))
        rw [← D.assoc, ← F.map_comp, invF_right _ hW, invF_right _ r1.den_mem]
      have hW2 : WClass A TT (A.comp r2.den u2) := hd ▸ hW
      have h2 : D.comp (F.map r2.num) (D.comp (F.map u2) (invF (A.comp r2.den u2) hW2)) =
          D.comp (F.map r2.num) (invF r2.den r2.den_mem) := by
        congr 1
        apply isMono_cancel (isMono_of_isIso (hF r2.den r2.den_mem))
        rw [← D.assoc, ← F.map_comp, invF_right _ hW2, invF_right _ r2.den_mem]
      rw [← h1, ← h2, ← D.assoc, ← D.assoc, ← F.map_comp, ← F.map_comp, hn]
      congr 1
      apply iso_inv_uniq (f := F.map (A.comp r2.den u2))
      · rw [← hd]; exact invF_left _ hW
      · exact invF_right _ hW2
    let Gmap : ∀ {X Y : A.Obj}, LocHom A TT X Y → D.Hom (F.obj X) (F.obj Y) :=
      fun {X Y} => Quotient.lift
        (fun r => D.comp (F.map r.num) (invF r.den r.den_mem))
        (fun r1 r2 h => map_roof_well r1 r2 h)
    have hinv_id : ∀ X, invF (A.id X) ((ore_of_hereditary A TT).id_mem X) = D.id (F.obj X) := by
      intro X
      apply iso_inv_uniq (f := F.map (A.id X))
      · exact invF_left (A.id X) ((ore_of_hereditary A TT).id_mem X)
      · rw [F.map_id, D.id_comp]
    let G : AddFunctor (locCat A TT) D :=
      { obj := F.obj
        map := Gmap
        map_id := fun X => by
          change D.comp (F.map (A.id X)) (invF (A.id X) ((ore_of_hereditary A TT).id_mem X)) = D.id (F.obj X)
          rw [hinv_id, F.map_id, D.id_comp]
        map_comp := fun {X Y Z} => Quotient.ind (fun r2 => Quotient.ind (fun r1 => by
          change D.comp (F.map (roofComp A TT r2 r1).num) (invF (roofComp A TT r2 r1).den (roofComp A TT r2 r1).den_mem) =
            D.comp (D.comp (F.map r2.num) (invF r2.den r2.den_mem))
                   (D.comp (F.map r1.num) (invF r1.den r1.den_mem))
          let pb := A.pullback r2.den r1.num
          have hpb_mem : WClass A TT pb.snd := pullback_snd_mem A TT r2.den r1.num r2.den_mem
          have hpb : D.comp (invF r2.den r2.den_mem) (F.map r1.num) =
              D.comp (F.map pb.fst) (invF pb.snd hpb_mem) := by
            apply isMono_cancel (isMono_of_isIso (hF r2.den r2.den_mem))
            rw [← D.assoc, invF_right r2.den r2.den_mem, D.id_comp, ← D.assoc, ← F.map_comp,
                pb.condition, F.map_comp, D.assoc, invF_right pb.snd hpb_mem, D.comp_id]
          have hinv_comp : invF (A.comp r1.den pb.snd)
              ((ore_of_hereditary A TT).comp_mem r1.den_mem hpb_mem) =
              D.comp (invF pb.snd hpb_mem) (invF r1.den r1.den_mem) := by
            apply iso_inv_uniq (f := F.map (A.comp r1.den pb.snd))
            · exact invF_left (A.comp r1.den pb.snd) ((ore_of_hereditary A TT).comp_mem r1.den_mem hpb_mem)
            · rw [F.map_comp, D.assoc, ← D.assoc (F.map pb.snd), invF_right pb.snd hpb_mem,
                  D.id_comp, invF_right r1.den r1.den_mem]
          change D.comp (F.map (A.comp r2.num pb.fst))
            (invF (A.comp r1.den pb.snd) ((ore_of_hereditary A TT).comp_mem r1.den_mem hpb_mem)) = _
          rw [F.map_comp, hinv_comp, D.assoc, ← D.assoc (F.map pb.fst), ← hpb,
              ← D.assoc, ← D.assoc (F.map r2.num), D.assoc] ))
        map_zero := fun X Y => by
          change D.comp (F.map (A.zero X Y)) (invF (A.id X) ((ore_of_hereditary A TT).id_mem X)) = D.zero (F.obj X) (F.obj Y)
          rw [F.map_zero, D.comp_zero]
        map_add := fun {X Y} => Quotient.ind (fun r1 => Quotient.ind (fun r2 => by
          let pb := A.pullback r1.den r2.den
          have hu2 : WClass A TT pb.snd := pullback_snd_mem A TT r1.den r2.den r1.den_mem
          have hW : WClass A TT (A.comp r1.den pb.fst) := by
            rw [pb.condition]; exact (ore_of_hereditary A TT).comp_mem r2.den_mem hu2
          have h1 : D.comp (F.map pb.fst) (invF (A.comp r1.den pb.fst) hW) =
              invF r1.den r1.den_mem := by
            apply isMono_cancel (isMono_of_isIso (hF r1.den r1.den_mem))
            rw [← D.assoc, ← F.map_comp, invF_right _ hW, invF_right _ r1.den_mem]
          have h2 : D.comp (F.map pb.snd) (invF (A.comp r1.den pb.fst) hW) =
              invF r2.den r2.den_mem := by
            apply isMono_cancel (isMono_of_isIso (hF r2.den r2.den_mem))
            rw [← D.assoc, ← F.map_comp, ← pb.condition, invF_right _ hW, invF_right _ r2.den_mem]
          change D.comp (F.map (A.add (A.comp r1.num pb.fst) (A.comp r2.num pb.snd)))
            (invF (A.comp r1.den pb.fst) hW) =
            D.add (D.comp (F.map r1.num) (invF r1.den r1.den_mem))
                  (D.comp (F.map r2.num) (invF r2.den r2.den_mem))
          rw [F.map_add, D.add_comp, F.map_comp, F.map_comp, D.assoc, D.assoc, h1, h2])) }
    refine ⟨G, ⟨⟨⟨fun X => D.id (F.obj X), ?_⟩, ⟨fun X => D.id (F.obj X), ?_⟩,
      fun X => D.id_comp _, fun X => D.id_comp _⟩⟩⟩
    · intro X Y f
      change D.comp (F.map f) (D.id (F.obj X)) =
        D.comp (D.id (F.obj Y)) (D.comp (F.map f) (invF (A.id X) ((ore_of_hereditary A TT).id_mem X)))
      rw [hinv_id, D.comp_id, D.id_comp]
    · intro X Y f
      change D.comp (D.comp (F.map f) (invF (A.id X) ((ore_of_hereditary A TT).id_mem X))) (D.id (F.obj X)) =
        D.comp (D.id (F.obj Y)) (F.map f)
      rw [hinv_id, D.comp_id, D.comp_id, D.id_comp]
  · -- uniq
    intro D F G1 G2 α1 α2
    have hnat_roof : ∀ (γapp : ∀ X : A.Obj, D.Hom (G1.obj X) (G2.obj X)),
        (∀ {X Y} (f : A.Hom X Y),
          D.comp (G2.map ((locFunctor A TT).map f)) (γapp X) =
          D.comp (γapp Y) (G1.map ((locFunctor A TT).map f))) →
        ∀ {X Y} (m : LocHom A TT X Y),
          D.comp (G2.map m) (γapp X) = D.comp (γapp Y) (G1.map m) := by
      intro γapp hnat X Y
      refine Quotient.ind (fun r => ?_)
      -- Note: [r] = Q(r.num) ∘ Q(r.den)⁻¹ in locCat
      let Qs := (locFunctor A TT).map r.den
      let Qf := (locFunctor A TT).map r.num
      let mr : LocHom A TT X Y := Quotient.mk (roofSetoid A TT X Y) r
      have hfactor : (locCat A TT).comp mr Qs = Qf := by
        apply Quotient.sound
        have hsq : A.comp r.den (A.id r.apex) = A.comp r.den (A.id r.apex) := rfl
        have h := roofComp_eq_of_square A TT r
          ⟨r.apex, A.id r.apex, r.den, (ore_of_hereditary A TT).id_mem r.apex⟩
          (A.id r.apex) (A.id r.apex) ((ore_of_hereditary A TT).id_mem r.apex) hsq
        refine roofRel_trans A TT h ?_
        exact ⟨r.apex, A.id r.apex, A.id r.apex,
          by dsimp only; rw [A.id_comp, A.comp_id]; exact (ore_of_hereditary A TT).id_mem r.apex,
          by dsimp only; rw [A.id_comp, A.comp_id], by dsimp only; rw [A.comp_id, A.comp_id]⟩
      have hIso1 : IsIso D (G1.map Qs) := map_isIso G1 (loc_inverts A TT r.den r.den_mem)
      apply isEpi_cancel (isEpi_of_isIso hIso1)
      calc D.comp (D.comp (G2.map mr) (γapp X)) (G1.map Qs)
          = D.comp (G2.map mr) (D.comp (γapp X) (G1.map Qs)) := D.assoc _ _ _
        _ = D.comp (G2.map mr) (D.comp (G2.map Qs) (γapp r.apex)) := by dsimp only [Qs]; rw [← hnat r.den]
        _ = D.comp (D.comp (G2.map mr) (G2.map Qs)) (γapp r.apex) := (D.assoc _ _ _).symm
        _ = D.comp (G2.map Qf) (γapp r.apex) := by rw [← G2.map_comp, hfactor]
        _ = D.comp (γapp Y) (G1.map Qf) := hnat r.num
        _ = D.comp (γapp Y) (D.comp (G1.map mr) (G1.map Qs)) := by rw [← hfactor, G1.map_comp]
        _ = D.comp (D.comp (γapp Y) (G1.map mr)) (G1.map Qs) := (D.assoc _ _ _).symm
    let a1h : ∀ X : A.Obj, D.Hom (G1.obj X) (F.obj X) := fun X => α1.hom.app X
    let a1i : ∀ X : A.Obj, D.Hom (F.obj X) (G1.obj X) := fun X => α1.inv.app X
    let a2h : ∀ X : A.Obj, D.Hom (G2.obj X) (F.obj X) := fun X => α2.hom.app X
    let a2i : ∀ X : A.Obj, D.Hom (F.obj X) (G2.obj X) := fun X => α2.inv.app X
    let βhom : ∀ X : A.Obj, D.Hom (G1.obj X) (G2.obj X) := fun X => D.comp (a2i X) (a1h X)
    let βinv : ∀ X : A.Obj, D.Hom (G2.obj X) (G1.obj X) := fun X => D.comp (a1i X) (a2h X)
    have hnat_hom : ∀ {X Y} (f : A.Hom X Y),
        D.comp (G2.map ((locFunctor A TT).map f)) (βhom X) =
        D.comp (βhom Y) (G1.map ((locFunctor A TT).map f)) := by
      intro X Y f
      have h2 : D.comp (G2.map ((locFunctor A TT).map f)) (a2i X) = D.comp (a2i Y) (F.map f) :=
        α2.inv.naturality f
      have h1 : D.comp (F.map f) (a1h X) = D.comp (a1h Y) (G1.map ((locFunctor A TT).map f)) :=
        α1.hom.naturality f
      dsimp only [βhom]
      rw [← D.assoc, h2, D.assoc, h1, ← D.assoc]
    have hnat_inv : ∀ {X Y} (f : A.Hom X Y),
        D.comp (G1.map ((locFunctor A TT).map f)) (βinv X) =
        D.comp (βinv Y) (G2.map ((locFunctor A TT).map f)) := by
      intro X Y f
      have h1 : D.comp (G1.map ((locFunctor A TT).map f)) (a1i X) = D.comp (a1i Y) (F.map f) :=
        α1.inv.naturality f
      have h2 : D.comp (F.map f) (a2h X) = D.comp (a2h Y) (G2.map ((locFunctor A TT).map f)) :=
        α2.hom.naturality f
      dsimp only [βinv]
      rw [← D.assoc, h1, D.assoc, h2, ← D.assoc]
    let β : NatIso G1 G2 :=
      { hom := ⟨βhom, hnat_roof βhom hnat_hom⟩
        inv := ⟨βinv, fun {X Y} => Quotient.ind fun r => by
          let Qs := (locFunctor A TT).map r.den
          let Qf := (locFunctor A TT).map r.num
          let mr : LocHom A TT X Y := Quotient.mk (roofSetoid A TT X Y) r
          have hfactor : (locCat A TT).comp mr Qs = Qf := by
            apply Quotient.sound
            have h := roofComp_eq_of_square A TT r
              ⟨r.apex, A.id r.apex, r.den, (ore_of_hereditary A TT).id_mem r.apex⟩
              (A.id r.apex) (A.id r.apex) ((ore_of_hereditary A TT).id_mem r.apex) rfl
            refine roofRel_trans A TT h ?_
            exact ⟨r.apex, A.id r.apex, A.id r.apex,
              by dsimp only; rw [A.id_comp, A.comp_id]; exact (ore_of_hereditary A TT).id_mem r.apex,
              by dsimp only; rw [A.id_comp, A.comp_id], by dsimp only; rw [A.comp_id, A.comp_id]⟩
          have hIso2 : IsIso D (G2.map Qs) := map_isIso G2 (loc_inverts A TT r.den r.den_mem)
          apply isEpi_cancel (isEpi_of_isIso hIso2)
          calc D.comp (D.comp (G1.map mr) (βinv X)) (G2.map Qs)
              = D.comp (G1.map mr) (D.comp (βinv X) (G2.map Qs)) := D.assoc _ _ _
            _ = D.comp (G1.map mr) (D.comp (G1.map Qs) (βinv r.apex)) := by dsimp only [Qs]; rw [← hnat_inv r.den]
            _ = D.comp (D.comp (G1.map mr) (G1.map Qs)) (βinv r.apex) := (D.assoc _ _ _).symm
            _ = D.comp (G1.map Qf) (βinv r.apex) := by rw [← G1.map_comp, hfactor]
            _ = D.comp (βinv Y) (G2.map Qf) := hnat_inv r.num
            _ = D.comp (βinv Y) (D.comp (G2.map mr) (G2.map Qs)) := by rw [← hfactor, G2.map_comp]
            _ = D.comp (D.comp (βinv Y) (G2.map mr)) (G2.map Qs) := (D.assoc _ _ _).symm⟩
        hom_inv_id := fun X => by
          have h2 : D.comp (a2h X) (a2i X) = D.id (F.obj X) := α2.inv_hom_id X
          have h1 : D.comp (a1i X) (a1h X) = D.id (G1.obj X) := α1.hom_inv_id X
          dsimp only [βhom, βinv]
          rw [D.assoc, ← D.assoc (a2h X), h2, D.id_comp, h1]
        inv_hom_id := fun X => by
          have h1 : D.comp (a1h X) (a1i X) = D.id (F.obj X) := α1.inv_hom_id X
          have h2 : D.comp (a2i X) (a2h X) = D.id (G2.obj X) := α2.hom_inv_id X
          dsimp only [βhom, βinv]
          rw [D.assoc, ← D.assoc (a1h X), h1, D.id_comp, h2] }
    refine ⟨β, ?_, ?_⟩
    · intro X
      have h2 : D.comp (a2h X) (a2i X) = D.id (F.obj X) := α2.inv_hom_id X
      change D.comp (a2h X) (D.comp (a2i X) (a1h X)) = a1h X
      rw [← D.assoc, h2, D.id_comp]
    · intro γ hγ Z
      have hγZ : D.comp (a2h Z) (γ.app Z) = a1h Z := hγ Z
      have h2 : D.comp (a2i Z) (a2h Z) = D.id (G2.obj Z) := α2.hom_inv_id Z
      change γ.app Z = D.comp (a2i Z) (a1h Z)
      rw [← hγZ, ← D.assoc, h2, D.id_comp]

end LocalizationConstruction

/-! ## Section 4: Converse Direction — Exact Localization Adjunction to Hereditary Torsion Theory -/

section ConverseDirection

variable (A B : AbelianCat) (L : ExactLocalizationAdjunction A B)

private lemma converse_main :
    let TQ : A.Obj → Prop := fun X => IsZeroObj B.toAddCat (L.Q.obj X)
    let FQ : A.Obj → Prop := fun Y => ∀ {X : A.Obj}, TQ X → ∀ f : A.Hom X Y, f = A.zero X Y
    (∃ TT : HereditaryTorsionTheory A, TT.T = TQ ∧ TT.F = FQ) ∧
    (∀ {X Y : A.Obj} (f : A.Hom X Y),
      IsIso B.toAddCat (L.Q.map f) ↔ TorsionIsoClass A TQ f) := by
  intro TQ FQ
  have hunit_iso : ∀ X : A.Obj, IsIso B.toAddCat (L.Q.map (L.unit X)) := by
    intro X
    refine ⟨(L.counit (L.Q.obj X)).hom, L.triangle_Q X, ?_⟩
    apply isMono_cancel (isMono_of_isIso ⟨(L.counit (L.Q.obj X)).inv,
      (L.counit (L.Q.obj X)).hom_inv_id, (L.counit (L.Q.obj X)).inv_hom_id⟩)
    rw [← B.assoc, L.triangle_Q X, B.id_comp, B.comp_id]
  have hRQ_in_FQ : ∀ Y : B.Obj, FQ (L.R.obj Y) := by
    intro Y X hX f
    have hQf : L.Q.map f = B.zero (L.Q.obj X) (L.Q.obj (L.R.obj Y)) :=
      eq_zero_of_isZero_dom hX (L.Q.map f)
    calc f = A.comp (A.id (L.R.obj Y)) f := (A.id_comp f).symm
      _ = A.comp (A.comp (L.R.map (L.counit Y).hom) (L.unit (L.R.obj Y))) f := by
            rw [L.triangle_R Y]
      _ = A.comp (L.R.map (L.counit Y).hom) (A.comp (L.unit (L.R.obj Y)) f) := A.assoc _ _ _
      _ = A.comp (L.R.map (L.counit Y).hom) (A.comp (L.R.map (L.Q.map f)) (L.unit X)) := by
            rw [← L.unit_nat f]
      _ = A.zero X (L.R.obj Y) := by
            rw [hQf, L.R.map_zero, A.comp_zero, A.zero_comp]
  have hdecomp : ∀ X : A.Obj, ∃ (TX FX : A.Obj) (i : A.Hom TX X) (p : A.Hom X FX),
      TQ TX ∧ FQ FX ∧ ShortExact A i p := by
    intro X
    let η := L.unit X
    let im := A.imageFac η
    refine ⟨(A.ker η).obj, im.obj, (A.ker η).ι, im.epi, ?_, ?_, ?_⟩
    · -- TQ (ker η)
      have hker0 : IsZeroObj B.toAddCat (B.ker (L.Q.map η)).obj :=
        (isIso_iff_ker_coker_zero (L.Q.map η)).mp (hunit_iso X) |>.1
      exact (L.Q_exact_ker η).mpr hker0
    · -- FQ im.obj (subobject of R(Q(X)) ∈ FQ)
      intro T hT f
      apply im.isMono
      exact hRQ_in_FQ (L.Q.obj X) hT (A.comp im.mono f)
    · -- ShortExact (ker η).ι im.epi
      refine ⟨isMono_ker η, im.isEpi, ?_, ?_⟩
      · apply im.isMono
        rw [← A.assoc, im.fac, (A.ker η).condition]
      · intro W h hh
        have hη : A.comp η h = A.zero W (L.R.obj (L.Q.obj X)) := by
          rw [← im.fac, A.assoc, hh, A.zero_comp]
        exact ⟨(A.ker η).lift h hη, (A.ker η).fac h hη⟩
  constructor
  · refine ⟨⟨TQ, FQ, ?_, ?_, ?_, hdecomp, ?_⟩, rfl, rfl⟩
    · intro X Y hX hY f; exact hY hX f
    · -- max_T
      intro X hX
      rcases hdecomp X with ⟨TX, FX, i, p, hTX, hFX, hSE⟩
      have hp0 : p = A.zero X FX := hX hFX p
      -- Since p = 0 and ShortExact i p, i is an isomorphism!
      have hi_iso : IsIso A.toAddCat i := by
        rcases hSE.exact (A.id X) (by rw [hp0, A.comp_zero]) with ⟨k, hk⟩
        refine ⟨k, ?_, hk⟩
        apply isMono_cancel hSE.isMono
        rw [← A.assoc, hk, A.id_comp, A.comp_id]
      rcases hi_iso with ⟨k, hk1, hk2⟩
      have hQiso : Iso B.toAddCat (L.Q.obj X) (L.Q.obj TX) :=
        ⟨L.Q.map k, L.Q.map i, by rw [← L.Q.map_comp, hk2, L.Q.map_id],
         by rw [← L.Q.map_comp, hk1, L.Q.map_id]⟩
      exact isZero_of_iso hQiso hTX
    · intro Y hY; exact hY
    · -- hereditary
      intro X Y m hm hY
      have hkerA : IsZeroObj A.toAddCat (A.ker m).obj := (isMono_iff_ker_zero m).mp hm
      have hkerB : IsZeroObj B.toAddCat (B.ker (L.Q.map m)).obj :=
        (L.Q_exact_ker m).mp (map_isZero L.Q hkerA)
      have hQm : IsMono B.toAddCat (L.Q.map m) := (isMono_iff_ker_zero (L.Q.map m)).mpr hkerB
      have hm0 : L.Q.map m = B.zero (L.Q.obj X) (L.Q.obj Y) := eq_zero_of_isZero_cod hY (L.Q.map m)
      exact hQm (B.id (L.Q.obj X)) (by rw [hm0, B.comp_zero])
  · intro X Y f
    rw [isIso_iff_ker_coker_zero (L.Q.map f)]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(L.Q_exact_ker f).mpr h1, (L.Q_exact_coker f).mpr h2⟩,
           fun ⟨h1, h2⟩ => ⟨(L.Q_exact_ker f).mp h1, (L.Q_exact_coker f).mp h2⟩⟩

end ConverseDirection

/-! ## Section 5: Concrete Non-Degenerate Witness (`Ab`, Torsion/Torsion-Free, Rationalization) -/

section ConcreteAbWitness

private lemma ab_add_zero (G : AbGrp) (a : G.carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private lemma ab_add_right_neg (G : AbGrp) (a : G.carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private lemma ab_add_left_cancel (G : AbGrp) {a b c : G.carrier}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

private lemma ab_eq_of_sub_zero (G : AbGrp) {a b : G.carrier}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h1 := congrArg (fun u => G.add u b) h
  rw [G.add_assoc, G.add_left_neg, ab_add_zero, G.zero_add] at h1
  exact h1

private lemma ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  apply ab_add_left_cancel G (a := G.zero)
  rw [ab_add_right_neg, G.zero_add]

private lemma ab_neg_neg (G : AbGrp) (a : G.carrier) : G.neg (G.neg a) = a := by
  apply ab_add_left_cancel G (a := G.neg a)
  rw [ab_add_right_neg, G.add_left_neg]

private lemma ab_neg_add (G : AbGrp) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply ab_add_left_cancel G (a := G.add a b)
  rw [ab_add_right_neg, G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a),
      G.add_assoc (G.neg a), ab_add_right_neg, ab_add_zero, ab_add_right_neg]

private lemma abHom_ext {G H : AbGrp} {f g : AbHom G H} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f; cases g; simp only [AbHom.mk.injEq]; funext x; exact h x

private lemma abHom_map_neg {G H : AbGrp} (f : AbHom G H) (x : G.carrier) :
    f.toFun (G.neg x) = H.neg (f.toFun x) := by
  apply ab_add_left_cancel H (a := f.toFun x)
  rw [← f.map_add, ab_add_right_neg, f.map_zero, ab_add_right_neg]

private lemma abNsmul_zero (G : AbGrp) (n : Nat) : abNsmul G n G.zero = G.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [abNsmul, ih, G.zero_add]

private lemma abNsmul_add (G : AbGrp) (n : Nat) (x y : G.carrier) :
    abNsmul G n (G.add x y) = G.add (abNsmul G n x) (abNsmul G n y) := by
  induction n with
  | zero => simp [abNsmul, G.zero_add]
  | succ n ih =>
    simp only [abNsmul, ih]
    rw [G.add_assoc, ← G.add_assoc (abNsmul G n y), G.add_comm (abNsmul G n y) x,
        G.add_assoc x, ← G.add_assoc]

private lemma abNsmul_neg (G : AbGrp) (n : Nat) (x : G.carrier) :
    abNsmul G n (G.neg x) = G.neg (abNsmul G n x) := by
  apply ab_add_left_cancel G (a := abNsmul G n x)
  rw [← abNsmul_add, ab_add_right_neg, abNsmul_zero, ab_add_right_neg]

private lemma abNsmul_add_nat (G : AbGrp) (m n : Nat) (x : G.carrier) :
    abNsmul G (m + n) x = G.add (abNsmul G m x) (abNsmul G n x) := by
  induction n with
  | zero => simp [abNsmul, ab_add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, abNsmul, ih, abNsmul, G.add_assoc]

private lemma abNsmul_mul (G : AbGrp) (m n : Nat) (x : G.carrier) :
    abNsmul G (m * n) x = abNsmul G m (abNsmul G n x) := by
  induction m with
  | zero => simp [abNsmul]
  | succ m ih =>
    rw [Nat.succ_mul, abNsmul_add_nat, ih, abNsmul]

private lemma abHom_map_nsmul {G H : AbGrp} (f : AbHom G H) (n : Nat) (x : G.carrier) :
    f.toFun (abNsmul G n x) = abNsmul H n (f.toFun x) := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih => simp [abNsmul, f.map_add, ih]

private def abZeroGrp : AbGrp where
  carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl

private def abId (G : AbGrp) : AbHom G G where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl

private def abComp {G H K : AbGrp} (g : AbHom H K) (f : AbHom G H) : AbHom G K where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]

private def abZeroHom (G H : AbGrp) : AbHom G H where
  toFun _ := H.zero
  map_zero := rfl
  map_add _ _ := (H.zero_add H.zero).symm

private def abAddHom {G H : AbGrp} (f g : AbHom G H) : AbHom G H where
  toFun x := H.add (f.toFun x) (g.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero, H.zero_add]
  map_add x y := by
    rw [f.map_add, g.map_add, H.add_assoc, ← H.add_assoc (f.toFun y),
        H.add_comm (f.toFun y) (g.toFun x), H.add_assoc (g.toFun x), ← H.add_assoc]

private def abNegHom {G H : AbGrp} (f : AbHom G H) : AbHom G H where
  toFun x := H.neg (f.toFun x)
  map_zero := by rw [f.map_zero, ab_neg_zero]
  map_add x y := by rw [f.map_add, ab_neg_add]

private abbrev abAddCat : AddCat where
  Obj := AbGrp
  Hom G H := ULift.{1, 0} (AbHom G H)
  id G := ULift.up (abId G)
  comp g f := ULift.up (abComp g.down f.down)
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc h g f := rfl
  zero G H := ULift.up (abZeroHom G H)
  add f g := ULift.up (abAddHom f.down g.down)
  neg f := ULift.up (abNegHom f.down)
  add_assoc {G H} f g h := congrArg ULift.up (abHom_ext fun x => H.add_assoc _ _ _)
  zero_add {G H} f := congrArg ULift.up (abHom_ext fun x => H.zero_add _)
  add_comm {G H} f g := congrArg ULift.up (abHom_ext fun x => H.add_comm _ _)
  add_left_neg {G H} f := congrArg ULift.up (abHom_ext fun x => H.add_left_neg _)
  comp_zero f := congrArg ULift.up (abHom_ext fun _ => rfl)
  zero_comp g := congrArg ULift.up (abHom_ext fun _ => g.down.map_zero)
  comp_add g f1 f2 := congrArg ULift.up (abHom_ext fun x => g.down.map_add _ _)
  add_comp g1 g2 f := congrArg ULift.up (abHom_ext fun _ => rfl)

/-- Subgroup of an abelian group determined by a predicate closed under `0`, `+`, `-`. -/
private def abSubGrp (G : AbGrp) (P : G.carrier → Prop)
    (h0 : P G.zero) (hadd : ∀ a b, P a → P b → P (G.add a b))
    (hneg : ∀ a, P a → P (G.neg a)) : AbGrp where
  carrier := { x : G.carrier // P x }
  zero := ⟨G.zero, h0⟩
  add a b := ⟨G.add a.1 b.1, hadd a.1 b.1 a.2 b.2⟩
  neg a := ⟨G.neg a.1, hneg a.1 a.2⟩
  add_assoc a b c := Subtype.ext (G.add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (G.zero_add a.1)
  add_comm a b := Subtype.ext (G.add_comm a.1 b.1)
  add_left_neg a := Subtype.ext (G.add_left_neg a.1)

/-- Quotient of an abelian group by a subgroup `P`. -/
private def abQuotSetoid (G : AbGrp) (P : G.carrier → Prop)
    (h0 : P G.zero) (hadd : ∀ a b, P a → P b → P (G.add a b))
    (hneg : ∀ a, P a → P (G.neg a)) : Setoid G.carrier where
  r x y := P (G.add x (G.neg y))
  iseqv :=
    { refl := fun x => by rw [ab_add_right_neg]; exact h0
      symm := fun {x y} h => by
        have := hneg _ h
        rw [ab_neg_add, ab_neg_neg, G.add_comm] at this
        exact this
      trans := fun {x y z} h1 h2 => by
        have := hadd _ _ h1 h2
        rw [G.add_assoc, ← G.add_assoc (G.neg y), G.add_left_neg, G.zero_add] at this
        exact this }

private def abQuotGrp (G : AbGrp) (P : G.carrier → Prop)
    (h0 : P G.zero) (hadd : ∀ a b, P a → P b → P (G.add a b))
    (hneg : ∀ a, P a → P (G.neg a)) : AbGrp :=
  let s := abQuotSetoid G P h0 hadd hneg
  { carrier := Quotient s
    zero := Quotient.mk s G.zero
    add := Quotient.lift₂ (fun a b => Quotient.mk s (G.add a b)) fun a1 b1 a2 b2 ha hb => by
      apply Quotient.sound
      change P (G.add (G.add a1 b1) (G.neg (G.add a2 b2)))
      rw [ab_neg_add, G.add_assoc, ← G.add_assoc b1, G.add_comm b1 (G.neg a2),
          G.add_assoc (G.neg a2), ← G.add_assoc]
      exact hadd _ _ ha hb
    neg := Quotient.lift (fun a => Quotient.mk s (G.neg a)) fun a1 a2 ha => by
      apply Quotient.sound
      change P (G.add (G.neg a1) (G.neg (G.neg a2)))
      rw [← ab_neg_add]
      exact hneg _ ha
    add_assoc := Quotient.ind fun a => Quotient.ind fun b => Quotient.ind fun c =>
      congrArg (Quotient.mk s) (G.add_assoc a b c)
    zero_add := Quotient.ind fun a => congrArg (Quotient.mk s) (G.zero_add a)
    add_comm := Quotient.ind fun a => Quotient.ind fun b =>
      congrArg (Quotient.mk s) (G.add_comm a b)
    add_left_neg := Quotient.ind fun a => congrArg (Quotient.mk s) (G.add_left_neg a) }

private lemma ab_isMono_iff_inj {G H : AbGrp} (f : AbHom G H) :
    IsMono abAddCat (ULift.up f) ↔ ∀ x, f.toFun x = H.zero → x = G.zero := by
  constructor
  · intro hm x hx
    -- Use ℤ → G sending 1 ↦ x (or kernel subgroup!)
    let K := abSubGrp G (fun a => f.toFun a = H.zero) f.map_zero
      (fun a b ha hb => by rw [f.map_add, ha, hb, H.zero_add])
      (fun a ha => by rw [abHom_map_neg, ha, ab_neg_zero])
    let ι : AbHom K G := ⟨Subtype.val, rfl, fun _ _ => rfl⟩
    have h0 : abAddCat.comp (ULift.up f) (ULift.up ι) = abAddCat.zero K H :=
      congrArg ULift.up (abHom_ext fun a => a.2)
    have hι0 := hm (ULift.up ι) h0
    have hval := congrArg (fun u => u.down.toFun ⟨x, hx⟩) hι0
    exact hval
  · intro hinj Z g hg
    apply congrArg ULift.up
    apply abHom_ext
    intro z
    exact hinj (g.down.toFun z) (congrArg (fun u => u.down.toFun z) hg)

private lemma ab_isEpi_iff_surj {G H : AbGrp} (f : AbHom G H) :
    IsEpi abAddCat (ULift.up f) ↔ ∀ y : H.carrier, ∃ x : G.carrier, f.toFun x = y := by
  constructor
  · intro he y
    let P : H.carrier → Prop := fun b => ∃ x, f.toFun x = b
    have h0 : P H.zero := ⟨G.zero, f.map_zero⟩
    have hadd : ∀ a b, P a → P b → P (H.add a b) := by
      rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨G.add x y, f.map_add x y⟩
    have hneg : ∀ a, P a → P (H.neg a) := by
      rintro a ⟨x, rfl⟩; exact ⟨G.neg x, abHom_map_neg f x⟩
    let Q := abQuotGrp H P h0 hadd hneg
    let s := abQuotSetoid H P h0 hadd hneg
    let π : AbHom H Q := ⟨Quotient.mk s, rfl, fun _ _ => rfl⟩
    have hcomp : abAddCat.comp (ULift.up π) (ULift.up f) = abAddCat.zero G Q := by
      apply congrArg ULift.up
      apply abHom_ext
      intro x
      apply Quotient.sound
      change P (H.add (f.toFun x) (H.neg H.zero))
      rw [ab_neg_zero, ab_add_zero]
      exact ⟨x, rfl⟩
    have hπ0 := he (ULift.up π) hcomp
    have hy0 := congrArg (fun u => u.down.toFun y) hπ0
    have hrel : P (H.add y (H.neg H.zero)) := Quotient.exact hy0
    rw [ab_neg_zero, ab_add_zero] at hrel
    exact hrel
  · intro hsurj Z g hg
    apply congrArg ULift.up
    apply abHom_ext
    intro y
    rcases hsurj y with ⟨x, rfl⟩
    exact congrArg (fun u => u.down.toFun x) hg

private abbrev abKer {G H : AbGrp} (f : ULift (AbHom G H)) : KernelData abAddCat f :=
  let K := abSubGrp G (fun x => f.down.toFun x = H.zero) f.down.map_zero
    (fun a b ha hb => by rw [f.down.map_add, ha, hb, H.zero_add])
    (fun a ha => by rw [abHom_map_neg, ha, ab_neg_zero])
  let ι : AbHom K G := ⟨Subtype.val, rfl, fun _ _ => rfl⟩
  { obj := K
    ι := ULift.up ι
    condition := congrArg ULift.up (abHom_ext fun a => a.2)
    lift := fun {Z} h hh => ULift.up
      ⟨fun z => ⟨h.down.toFun z, congrArg (fun u => u.down.toFun z) hh⟩,
       Subtype.ext h.down.map_zero,
       fun x y => Subtype.ext (h.down.map_add x y)⟩
    fac := fun _ _ => congrArg ULift.up (abHom_ext fun _ => rfl)
    uniq := fun _ _ k hk => congrArg ULift.up (abHom_ext fun z =>
      Subtype.ext (congrArg (fun u => u.down.toFun z) hk)) }

private def abCoker {G H : AbGrp} (f : ULift (AbHom G H)) : CokernelData abAddCat f :=
  let P : H.carrier → Prop := fun b => ∃ x, f.down.toFun x = b
  have h0 : P H.zero := ⟨G.zero, f.down.map_zero⟩
  have hadd : ∀ a b, P a → P b → P (H.add a b) := by
    rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨G.add x y, f.down.map_add x y⟩
  have hneg : ∀ a, P a → P (H.neg a) := by
    rintro a ⟨x, rfl⟩; exact ⟨G.neg x, abHom_map_neg f.down x⟩
  let s := abQuotSetoid H P h0 hadd hneg
  let Q := abQuotGrp H P h0 hadd hneg
  let π : AbHom H Q := ⟨Quotient.mk s, rfl, fun _ _ => rfl⟩
  { obj := Q
    π := ULift.up π
    condition := congrArg ULift.up (abHom_ext fun x => Quotient.sound (by
      change P (H.add (f.down.toFun x) (H.neg H.zero))
      rw [ab_neg_zero, ab_add_zero]; exact ⟨x, rfl⟩))
    desc := fun {Z} h hh => ULift.up
      ⟨Quotient.lift h.down.toFun (fun a b hab => by
        rcases hab with ⟨x, hx⟩
        have hfx : h.down.toFun (f.down.toFun x) = Z.zero :=
          congrArg (fun u => u.down.toFun x) hh
        apply ab_eq_of_sub_zero Z
        rw [← abHom_map_neg, ← h.down.map_add, ← hx, hfx]),
       h.down.map_zero,
       Quotient.ind fun a => Quotient.ind fun b => h.down.map_add a b⟩
    fac := fun _ _ => congrArg ULift.up (abHom_ext fun _ => rfl)
    uniq := fun _ _ k hk => congrArg ULift.up (abHom_ext (Quotient.ind fun y =>
      congrArg (fun u => u.down.toFun y) hk)) }

private abbrev abProdGrp (G H : AbGrp) : AbGrp where
  carrier := G.carrier × H.carrier
  zero := (G.zero, H.zero)
  add a b := (G.add a.1 b.1, H.add a.2 b.2)
  neg a := (G.neg a.1, H.neg a.2)
  add_assoc a b c := Prod.ext (G.add_assoc _ _ _) (H.add_assoc _ _ _)
  zero_add a := Prod.ext (G.zero_add _) (H.zero_add _)
  add_comm a b := Prod.ext (G.add_comm _ _) (H.add_comm _ _)
  add_left_neg a := Prod.ext (G.add_left_neg _) (H.add_left_neg _)

private def abPullback {X Y Z : AbGrp} (f : ULift (AbHom X Z)) (g : ULift (AbHom Y Z)) :
    PullbackData abAddCat f g :=
  let P := abSubGrp (abProdGrp X Y) (fun p => f.down.toFun p.1 = g.down.toFun p.2)
    (by rw [f.down.map_zero, g.down.map_zero])
    (fun a b ha hb => by dsimp [abProdGrp]; rw [f.down.map_add, g.down.map_add, ha, hb])
    (fun a ha => by dsimp [abProdGrp]; rw [abHom_map_neg, abHom_map_neg, ha])
  { obj := P
    fst := ULift.up ⟨fun p => p.1.1, rfl, fun _ _ => rfl⟩
    snd := ULift.up ⟨fun p => p.1.2, rfl, fun _ _ => rfl⟩
    condition := congrArg ULift.up (abHom_ext fun p => p.2)
    lift := fun {W} u v huv => ULift.up
      ⟨fun w => ⟨(u.down.toFun w, v.down.toFun w), congrArg (fun t => t.down.toFun w) huv⟩,
       Subtype.ext (Prod.ext u.down.map_zero v.down.map_zero),
       fun a b => Subtype.ext (Prod.ext (u.down.map_add a b) (v.down.map_add a b))⟩
    fac_fst := fun _ _ _ => congrArg ULift.up (abHom_ext fun _ => rfl)
    fac_snd := fun _ _ _ => congrArg ULift.up (abHom_ext fun _ => rfl)
    uniq := fun _ _ _ k h1 h2 => congrArg ULift.up (abHom_ext fun w =>
      Subtype.ext (Prod.ext (congrArg (fun t => t.down.toFun w) h1)
                            (congrArg (fun t => t.down.toFun w) h2))) }

private def abPushout {Z X Y : AbGrp} (f : ULift (AbHom Z X)) (g : ULift (AbHom Z Y)) :
    PushoutData abAddCat f g :=
  let XY := abProdGrp X Y
  let P : XY.carrier → Prop := fun p => ∃ z : Z.carrier, f.down.toFun z = p.1 ∧ Y.neg (g.down.toFun z) = p.2
  have h0 : P XY.zero := ⟨Z.zero, f.down.map_zero, by dsimp [XY]; rw [g.down.map_zero, ab_neg_zero]⟩
  have hadd : ∀ a b, P a → P b → P (XY.add a b) := by
    rintro a b ⟨z1, h11, h12⟩ ⟨z2, h21, h22⟩
    refine ⟨Z.add z1 z2, ?_, ?_⟩
    · dsimp [XY]; rw [f.down.map_add, h11, h21]
    · dsimp [XY]; rw [g.down.map_add, ab_neg_add, h12, h22]
  have hneg : ∀ a, P a → P (XY.neg a) := by
    rintro a ⟨z, h1, h2⟩
    refine ⟨Z.neg z, ?_, ?_⟩
    · dsimp [XY]; rw [abHom_map_neg, h1]
    · dsimp [XY]; rw [abHom_map_neg, ab_neg_neg, ← ab_neg_neg Y (g.down.toFun z), h2]
  let s := abQuotSetoid XY P h0 hadd hneg
  let Q := abQuotGrp XY P h0 hadd hneg
  { obj := Q
    inl := ULift.up ⟨fun x => Quotient.mk s (x, Y.zero), rfl, fun a b =>
      congrArg (Quotient.mk s) (Prod.ext rfl (Y.zero_add Y.zero).symm)⟩
    inr := ULift.up ⟨fun y => Quotient.mk s (X.zero, y), rfl, fun a b =>
      congrArg (Quotient.mk s) (Prod.ext (X.zero_add X.zero).symm rfl)⟩
    condition := congrArg ULift.up (abHom_ext fun z => Quotient.sound (by
      refine ⟨z, ?_, ?_⟩
      · dsimp [XY, abProdGrp]; rw [ab_neg_zero, ab_add_zero]
      · dsimp [XY, abProdGrp]; rw [Y.zero_add]))
    desc := fun {W} u v huv => ULift.up
      ⟨Quotient.lift (fun p => W.add (u.down.toFun p.1) (v.down.toFun p.2)) (fun a b hab => by
        rcases hab with ⟨z, h1, h2⟩
        dsimp [XY, abProdGrp] at h1 h2
        have huz : u.down.toFun (f.down.toFun z) = v.down.toFun (g.down.toFun z) :=
          congrArg (fun t => t.down.toFun z) huv
        apply ab_eq_of_sub_zero W
        rw [ab_neg_add, W.add_assoc, ← W.add_assoc (v.down.toFun a.2),
            W.add_comm (v.down.toFun a.2) (W.neg (u.down.toFun b.1)),
            W.add_assoc (W.neg (u.down.toFun b.1)), ← W.add_assoc,
            ← abHom_map_neg u.down, ← u.down.map_add, ← h1,
            ← abHom_map_neg v.down, ← v.down.map_add, ← h2,
            abHom_map_neg v.down, huz, ab_add_right_neg]),
       by change W.add (u.down.toFun X.zero) (v.down.toFun Y.zero) = W.zero
          rw [u.down.map_zero, v.down.map_zero, W.zero_add],
       Quotient.ind fun a => Quotient.ind fun b => by
         change W.add (u.down.toFun (X.add a.1 b.1)) (v.down.toFun (Y.add a.2 b.2)) =
           W.add (W.add (u.down.toFun a.1) (v.down.toFun a.2)) (W.add (u.down.toFun b.1) (v.down.toFun b.2))
         rw [u.down.map_add, v.down.map_add, W.add_assoc, ← W.add_assoc (u.down.toFun b.1),
             W.add_comm (u.down.toFun b.1) (v.down.toFun a.2),
             W.add_assoc (v.down.toFun a.2), ← W.add_assoc]⟩
    fac_inl := fun {W} u v _ => congrArg ULift.up (abHom_ext fun x => by
      change W.add (u.down.toFun x) (v.down.toFun Y.zero) = u.down.toFun x
      rw [v.down.map_zero, ab_add_zero])
    fac_inr := fun {W} u v _ => congrArg ULift.up (abHom_ext fun y => by
      change W.add (u.down.toFun X.zero) (v.down.toFun y) = v.down.toFun y
      rw [u.down.map_zero, W.zero_add])
    uniq := fun {W} u v _ k h1 h2 => congrArg ULift.up (abHom_ext (Quotient.ind fun p => by
      have hp : Quotient.mk s p = Q.add (Quotient.mk s (p.1, Y.zero)) (Quotient.mk s (X.zero, p.2)) :=
        congrArg (Quotient.mk s) (Prod.ext (ab_add_zero X p.1).symm (Y.zero_add p.2).symm)
      exact (congrArg k.down.toFun hp).trans
        ((k.down.map_add _ _).trans
          (congrArg₂ W.add (congrArg (fun t => t.down.toFun p.1) h1)
                           (congrArg (fun t => t.down.toFun p.2) h2))))) }

private def abImageFac {X Y : AbGrp} (f : ULift (AbHom X Y)) : ImageFactorization abAddCat f :=
  let I := abSubGrp Y (fun y => ∃ x, f.down.toFun x = y) ⟨X.zero, f.down.map_zero⟩
    (by rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨X.add x y, f.down.map_add x y⟩)
    (by rintro a ⟨x, rfl⟩; exact ⟨X.neg x, abHom_map_neg f.down x⟩)
  let e : AbHom X I :=
    ⟨fun x => ⟨f.down.toFun x, ⟨x, rfl⟩⟩, Subtype.ext f.down.map_zero,
     fun a b => Subtype.ext (f.down.map_add a b)⟩
  let m : AbHom I Y := ⟨Subtype.val, rfl, fun _ _ => rfl⟩
  { obj := I
    epi := ULift.up e
    mono := ULift.up m
    isEpi := (ab_isEpi_iff_surj e).mpr fun ⟨y, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩
    isMono := (ab_isMono_iff_inj m).mpr fun x hx => Subtype.ext hx
    fac := congrArg ULift.up (abHom_ext fun _ => rfl) }

private abbrev abAbelianCat : AbelianCat where
  toAddCat := abAddCat
  zeroObj := abZeroGrp
  isZero_zeroObj := congrArg ULift.up (abHom_ext fun _ => rfl)
  ker := abKer
  coker := abCoker
  pullback := abPullback
  pushout := abPushout
  imageFac := abImageFac
  mono_is_ker_coker := by
    intro X Y m hm Z h hh
    have hinj := (ab_isMono_iff_inj m.down).mp hm
    have hex : ∀ z : Z.carrier, ∃ x : X.carrier, m.down.toFun x = h.down.toFun z := by
      intro z
      have hrel := Quotient.exact (congrArg (fun u => u.down.toFun z) hh)
      change ∃ x, m.down.toFun x = Y.add (h.down.toFun z) (Y.neg Y.zero) at hrel
      rw [ab_neg_zero, ab_add_zero] at hrel
      exact hrel
    let kfun : Z.carrier → X.carrier := fun z => Classical.choose (hex z)
    have hk : ∀ z, m.down.toFun (kfun z) = h.down.toFun z := fun z => Classical.choose_spec (hex z)
    refine ⟨ULift.up ⟨kfun, ?_, ?_⟩, congrArg ULift.up (abHom_ext hk)⟩
    · exact hinj _ (by rw [hk, h.down.map_zero])
    · intro a b
      apply ab_eq_of_sub_zero X
      apply hinj
      rw [m.down.map_add, abHom_map_neg, m.down.map_add, hk, hk, hk, h.down.map_add, ab_add_right_neg]
  epi_is_coker_ker := by
    intro X Y e he Z h hh
    have hsurj := (ab_isEpi_iff_surj e.down).mp he
    let sfun : Y.carrier → X.carrier := fun y => Classical.choose (hsurj y)
    have hs : ∀ y, e.down.toFun (sfun y) = y := fun y => Classical.choose_spec (hsurj y)
    have hker : ∀ x1 x2, e.down.toFun x1 = e.down.toFun x2 → h.down.toFun x1 = h.down.toFun x2 := by
      intro x1 x2 heq
      have hdiff : e.down.toFun (X.add x1 (X.neg x2)) = Y.zero := by
        rw [e.down.map_add, abHom_map_neg, heq, ab_add_right_neg]
      have hz := congrArg (fun u => u.down.toFun ⟨X.add x1 (X.neg x2), hdiff⟩) hh
      apply ab_eq_of_sub_zero Z
      rw [← abHom_map_neg, ← h.down.map_add]
      exact hz
    refine ⟨ULift.up ⟨fun y => h.down.toFun (sfun y), ?_, ?_⟩,
      congrArg ULift.up (abHom_ext fun x => hker _ _ (hs _))⟩
    · rw [hker (sfun Y.zero) X.zero (by rw [hs, e.down.map_zero]), h.down.map_zero]
    · intro a b
      rw [← h.down.map_add]
      exact hker _ _ (by rw [hs, e.down.map_add, hs, hs])
  pullback_epi := by
    intro X Y Z e f he
    have hsurj := (ab_isEpi_iff_surj e.down).mp he
    rw [ab_isEpi_iff_surj]
    intro y
    rcases hsurj (f.down.toFun y) with ⟨x, hx⟩
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  pushout_mono := by
    intro Z X Y m f hm
    have hinj := (ab_isMono_iff_inj m.down).mp hm
    rw [ab_isMono_iff_inj]
    intro y hy
    have hrel := Quotient.exact hy
    rcases hrel with ⟨z, h1, h2⟩
    dsimp [abProdGrp] at h1 h2
    rw [ab_neg_zero, ab_add_zero] at h1 h2
    have hz : z = Z.zero := hinj z h1
    rw [hz, f.down.map_zero, ab_neg_zero] at h2
    exact h2.symm

/-- Rationalization `G ⊗ ℚ` of an abelian group `G`:
quotient of `G × ℕ⁺` by `(a, n) ~ (b, m) ↔ ∃ k > 0, k*m·a = k*n·b`. -/
private def ratSetoid (G : AbGrp) : Setoid (G.carrier × { n : Nat // 0 < n }) where
  r p q := ∃ k : Nat, 0 < k ∧ abNsmul G (k * q.2.1) p.1 = abNsmul G (k * p.2.1) q.1
  iseqv :=
    { refl := fun p => ⟨1, Nat.one_pos, rfl⟩
      symm := fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩
      trans := fun {p q r} ⟨k1, hk1, h1⟩ ⟨k2, hk2, h2⟩ => by
        refine ⟨k1 * k2 * q.2.1, Nat.mul_pos (Nat.mul_pos hk1 hk2) q.2.2, ?_⟩
        calc abNsmul G (k1 * k2 * q.2.1 * r.2.1) p.1
            = abNsmul G (k2 * r.2.1) (abNsmul G (k1 * q.2.1) p.1) := by
                rw [← abNsmul_mul]; congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ = abNsmul G (k2 * r.2.1) (abNsmul G (k1 * p.2.1) q.1) := by rw [h1]
          _ = abNsmul G (k1 * p.2.1) (abNsmul G (k2 * r.2.1) q.1) := by
                rw [← abNsmul_mul, ← abNsmul_mul]; congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ = abNsmul G (k1 * p.2.1) (abNsmul G (k2 * q.2.1) r.1) := by rw [h2]
          _ = abNsmul G (k1 * k2 * q.2.1 * p.2.1) r.1 := by
                rw [← abNsmul_mul]; congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] }

private def ratGrp (G : AbGrp) : AbGrp :=
  let s := ratSetoid G
  { carrier := Quotient s
    zero := Quotient.mk s (G.zero, ⟨1, Nat.one_pos⟩)
    add := Quotient.lift₂
      (fun p q => Quotient.mk s (G.add (abNsmul G q.2.1 p.1) (abNsmul G p.2.1 q.1),
        ⟨p.2.1 * q.2.1, Nat.mul_pos p.2.2 q.2.2⟩))
      (fun p1 q1 p2 q2 ⟨k1, hk1, h1⟩ ⟨k2, hk2, h2⟩ => by
        apply Quotient.sound
        refine ⟨k1 * k2, Nat.mul_pos hk1 hk2, ?_⟩
        rw [abNsmul_add, abNsmul_add, ← abNsmul_mul, ← abNsmul_mul, ← abNsmul_mul, ← abNsmul_mul]
        have ha : abNsmul G (k1 * k2 * (p2.2.1 * q2.2.1) * q1.2.1) p1.1 =
            abNsmul G (k1 * k2 * (p1.2.1 * q1.2.1) * q2.2.1) p2.1 := by
          calc abNsmul G (k1 * k2 * (p2.2.1 * q2.2.1) * q1.2.1) p1.1
              = abNsmul G (k2 * q2.2.1 * q1.2.1) (abNsmul G (k1 * p2.2.1) p1.1) := by
                  rw [← abNsmul_mul]; congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            _ = abNsmul G (k2 * q2.2.1 * q1.2.1) (abNsmul G (k1 * p1.2.1) p2.1) := by rw [h1]
            _ = abNsmul G (k1 * k2 * (p1.2.1 * q1.2.1) * q2.2.1) p2.1 := by
                  rw [← abNsmul_mul]; congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        have hb : abNsmul G (k1 * k2 * (p2.2.1 * q2.2.1) * p1.2.1) q1.1 =
            abNsmul G (k1 * k2 * (p1.2.1 * q1.2.1) * p2.2.1) q2.1 := by
          calc abNsmul G (k1 * k2 * (p2.2.1 * q2.2.1) * p1.2.1) q1.1
              = abNsmul G (k1 * p2.2.1 * p1.2.1) (abNsmul G (k2 * q2.2.1) q1.1) := by
                  rw [← abNsmul_mul]; congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            _ = abNsmul G (k1 * p2.2.1 * p1.2.1) (abNsmul G (k2 * q1.2.1) q2.1) := by rw [h2]
            _ = abNsmul G (k1 * k2 * (p1.2.1 * q1.2.1) * p2.2.1) q2.1 := by
                  rw [← abNsmul_mul]; congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        rw [ha, hb])
    neg := Quotient.lift (fun p => Quotient.mk s (G.neg p.1, p.2))
      (fun p1 p2 ⟨k, hk, h⟩ => Quotient.sound ⟨k, hk, by rw [abNsmul_neg, abNsmul_neg, h]⟩)
    add_assoc := Quotient.ind fun p => Quotient.ind fun q => Quotient.ind fun r => by
      apply Quotient.sound
      refine ⟨1, Nat.one_pos, ?_⟩
      simp only [Nat.one_mul, abNsmul_add, ← abNsmul_mul]
      rw [G.add_assoc]
      congr 1
      · congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      · congr 1
        · congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        · congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    zero_add := Quotient.ind fun p => by
      apply Quotient.sound
      refine ⟨1, Nat.one_pos, ?_⟩
      simp only [Nat.one_mul, abNsmul_zero, G.zero_add, abNsmul]
    add_comm := Quotient.ind fun p => Quotient.ind fun q => by
      apply Quotient.sound
      refine ⟨1, Nat.one_pos, ?_⟩
      simp only [Nat.one_mul]
      rw [G.add_comm, Nat.mul_comm p.2.1 q.2.1]
    add_left_neg := Quotient.ind fun p => by
      apply Quotient.sound
      refine ⟨1, Nat.one_pos, ?_⟩
      simp only [Nat.one_mul, abNsmul_neg, abNsmul_zero, abNsmul, G.zero_add, G.add_left_neg] }

private lemma ratGrp_nsmul (G : AbGrp) (m : Nat) (p : G.carrier × { n : Nat // 0 < n }) :
    abNsmul (ratGrp G) m (Quotient.mk (ratSetoid G) p) =
    Quotient.mk (ratSetoid G) (abNsmul G m p.1, p.2) := by
  induction m with
  | zero =>
    apply Quotient.sound
    exact ⟨1, Nat.one_pos, by simp [abNsmul, abNsmul_zero]⟩
  | succ m ih =>
    simp only [abNsmul, ih]
    apply Quotient.sound
    refine ⟨1, Nat.one_pos, ?_⟩
    simp only [Nat.one_mul, abNsmul_add, ← abNsmul_mul, Nat.mul_assoc]

/-- A uniquely divisible abelian group (`ℚ`-vector space). -/
private structure UDivGrp where
  grp : AbGrp
  div : ∀ (n : Nat), 0 < n → grp.carrier → grp.carrier
  div_spec : ∀ (n : Nat) (hn : 0 < n) (x : grp.carrier), abNsmul grp n (div n hn x) = x
  tf : IsTorsionFreeAb grp

private lemma udiv_div_uniq (U : UDivGrp) (n : Nat) (hn : 0 < n) {x y : U.grp.carrier}
    (h : abNsmul U.grp n y = x) : y = U.div n hn x := by
  apply ab_eq_of_sub_zero U.grp
  apply U.tf _ n hn
  rw [abNsmul_add, abNsmul_neg, h, U.div_spec, ab_add_right_neg]

private lemma udiv_hom_preserves_div {U V : UDivGrp} (f : AbHom U.grp V.grp)
    (n : Nat) (hn : 0 < n) (x : U.grp.carrier) :
    f.toFun (U.div n hn x) = V.div n hn (f.toFun x) := by
  apply udiv_div_uniq V n hn
  rw [← abHom_map_nsmul, U.div_spec]

private lemma abNsmul_subGrp (G : AbGrp) (P : G.carrier → Prop) (h0 : P G.zero)
    (hadd : ∀ a b, P a → P b → P (G.add a b)) (hneg : ∀ a, P a → P (G.neg a))
    (n : Nat) (a : (abSubGrp G P h0 hadd hneg).carrier) :
    (abNsmul (abSubGrp G P h0 hadd hneg) n a).1 = abNsmul G n a.1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change G.add (abNsmul (abSubGrp G P h0 hadd hneg) k a).1 a.1 = G.add (abNsmul G k a.1) a.1
    rw [ih]

private abbrev ratUDiv (G : AbGrp) : UDivGrp where
  grp := ratGrp G
  div n hn := Quotient.lift
    (fun p => Quotient.mk (ratSetoid G) (p.1, ⟨n * p.2.1, Nat.mul_pos hn p.2.2⟩))
    (fun p q ⟨k, hk, h⟩ => Quotient.sound ⟨k, hk, by
      calc abNsmul G (k * (n * q.2.1)) p.1
          = abNsmul G n (abNsmul G (k * q.2.1) p.1) := by rw [← abNsmul_mul]; congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ = abNsmul G n (abNsmul G (k * p.2.1) q.1) := by rw [h]
        _ = abNsmul G (k * (n * p.2.1)) q.1 := by rw [← abNsmul_mul]; congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]⟩)
  div_spec n hn := Quotient.ind fun p => by
    change abNsmul (ratGrp G) n (Quotient.mk (ratSetoid G) (p.1, ⟨n * p.2.1, _⟩)) = _
    rw [ratGrp_nsmul]
    apply Quotient.sound
    refine ⟨1, Nat.one_pos, ?_⟩
    simp only [Nat.one_mul, ← abNsmul_mul]
    congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  tf := Quotient.ind fun p n hn h0 => by
    rw [ratGrp_nsmul] at h0
    rcases Quotient.exact h0 with ⟨k, hk, h⟩
    simp only [Nat.mul_one, abNsmul_zero] at h
    apply Quotient.sound
    refine ⟨k * n, Nat.mul_pos hk hn, ?_⟩
    rw [Nat.mul_one, abNsmul_zero, abNsmul_mul]
    exact h

private abbrev udivAddCat : AddCat where
  Obj := UDivGrp
  Hom U V := ULift.{1, 0} (AbHom U.grp V.grp)
  id U := ULift.up (abId U.grp)
  comp g f := ULift.up (abComp g.down f.down)
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc _ _ _ := rfl
  zero U V := ULift.up (abZeroHom U.grp V.grp)
  add f g := ULift.up (abAddHom f.down g.down)
  neg f := ULift.up (abNegHom f.down)
  add_assoc {U V} f g h := congrArg ULift.up (abHom_ext fun x => V.grp.add_assoc _ _ _)
  zero_add {U V} f := congrArg ULift.up (abHom_ext fun x => V.grp.zero_add _)
  add_comm {U V} f g := congrArg ULift.up (abHom_ext fun x => V.grp.add_comm _ _)
  add_left_neg {U V} f := congrArg ULift.up (abHom_ext fun x => V.grp.add_left_neg _)
  comp_zero _ := congrArg ULift.up (abHom_ext fun _ => rfl)
  zero_comp g := congrArg ULift.up (abHom_ext fun _ => g.down.map_zero)
  comp_add g _ _ := congrArg ULift.up (abHom_ext fun _ => g.down.map_add _ _)
  add_comp _ _ _ := congrArg ULift.up (abHom_ext fun _ => rfl)

private lemma udiv_isMono_iff_inj {U V : UDivGrp} (f : AbHom U.grp V.grp) :
    IsMono udivAddCat (ULift.up f) ↔ ∀ x, f.toFun x = V.grp.zero → x = U.grp.zero := by
  constructor
  · intro hm x hx
    let K : UDivGrp :=
      { grp := abSubGrp U.grp (fun a => f.toFun a = V.grp.zero) f.map_zero
          (fun a b ha hb => by rw [f.map_add, ha, hb, V.grp.zero_add])
          (fun a ha => by rw [abHom_map_neg, ha, ab_neg_zero])
        div := fun n hn a => ⟨U.div n hn a.1, by
          dsimp only
          rw [udiv_hom_preserves_div f n hn a.1, a.2]
          exact (udiv_div_uniq V n hn (abNsmul_zero V.grp n)).symm⟩
        div_spec := fun n hn a => Subtype.ext ((abNsmul_subGrp _ _ _ _ _ n _).trans (U.div_spec n hn a.1))
        tf := fun a n hn ha => Subtype.ext (U.tf a.1 n hn ((abNsmul_subGrp _ _ _ _ _ n a).symm.trans (congrArg Subtype.val ha))) }
    let ι : AbHom K.grp U.grp := ⟨Subtype.val, rfl, fun _ _ => rfl⟩
    have h0 : udivAddCat.comp (ULift.up f) (ULift.up ι) = udivAddCat.zero K V :=
      congrArg ULift.up (abHom_ext fun a => a.2)
    exact congrArg (fun u => u.down.toFun ⟨x, hx⟩) (hm (ULift.up ι) h0)
  · intro hinj Z g hg
    apply congrArg ULift.up; apply abHom_ext; intro z
    exact hinj _ (congrArg (fun u => u.down.toFun z) hg)

private lemma udiv_isEpi_iff_surj {U V : UDivGrp} (f : AbHom U.grp V.grp) :
    IsEpi udivAddCat (ULift.up f) ↔ ∀ y : V.grp.carrier, ∃ x : U.grp.carrier, f.toFun x = y := by
  let P : V.grp.carrier → Prop := fun b => ∃ x, f.toFun x = b
  have h0 : P V.grp.zero := ⟨U.grp.zero, f.map_zero⟩
  have hadd : ∀ a b, P a → P b → P (V.grp.add a b) := by
    rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨U.grp.add x y, f.map_add x y⟩
  have hneg : ∀ a, P a → P (V.grp.neg a) := by
    rintro a ⟨x, rfl⟩; exact ⟨U.grp.neg x, abHom_map_neg f x⟩
  let s := abQuotSetoid V.grp P h0 hadd hneg
  let Qgrp := abQuotGrp V.grp P h0 hadd hneg
  have hQtf : IsTorsionFreeAb Qgrp := Quotient.ind fun y n hn hny => by
    have hns : ∀ m, abNsmul Qgrp m (Quotient.mk s y) = Quotient.mk s (abNsmul V.grp m y) := by
      intro m; induction m with
      | zero => rfl
      | succ k ih =>
        change Qgrp.add (abNsmul Qgrp k (Quotient.mk s y)) (Quotient.mk s y) =
          Quotient.mk s (V.grp.add (abNsmul V.grp k y) y)
        rw [ih]; rfl
    rw [hns] at hny
    rcases Quotient.exact hny with ⟨x, hx⟩
    rw [ab_neg_zero, ab_add_zero] at hx
    apply Quotient.sound
    change P (V.grp.add y (V.grp.neg V.grp.zero))
    rw [ab_neg_zero, ab_add_zero]
    refine ⟨U.div n hn x, ?_⟩
    rw [udiv_hom_preserves_div f n hn x, hx]
    exact (udiv_div_uniq V n hn rfl).symm
  let Q : UDivGrp :=
    { grp := Qgrp
      div := fun n hn => Quotient.lift (fun y => Quotient.mk s (V.div n hn y)) fun a b ⟨x, hx⟩ => by
        apply Quotient.sound
        refine ⟨U.div n hn x, ?_⟩
        rw [udiv_hom_preserves_div f n hn x, hx]
        symm
        apply udiv_div_uniq V n hn
        rw [abNsmul_add, abNsmul_neg, V.div_spec, V.div_spec]
      div_spec := fun n hn => Quotient.ind fun y => by
        have hns : ∀ m z, abNsmul Qgrp m (Quotient.mk s z) = Quotient.mk s (abNsmul V.grp m z) := by
          intro m z; induction m with
          | zero => rfl
          | succ k ih =>
            change Qgrp.add (abNsmul Qgrp k (Quotient.mk s z)) (Quotient.mk s z) =
              Quotient.mk s (V.grp.add (abNsmul V.grp k z) z)
            rw [ih]; rfl
        change abNsmul Qgrp n (Quotient.mk s (V.div n hn y)) = Quotient.mk s y
        rw [hns, V.div_spec]
      tf := hQtf }
  constructor
  · intro he y
    let π : AbHom V.grp Q.grp := ⟨Quotient.mk s, rfl, fun _ _ => rfl⟩
    have hcomp : udivAddCat.comp (ULift.up π) (ULift.up f) = udivAddCat.zero U Q :=
      congrArg ULift.up (abHom_ext fun x => Quotient.sound (by
        change P (V.grp.add (f.toFun x) (V.grp.neg V.grp.zero))
        rw [ab_neg_zero, ab_add_zero]; exact ⟨x, rfl⟩))
    have hy0 := congrArg (fun u => u.down.toFun y) (he (ULift.up π) hcomp)
    have hrel : P (V.grp.add y (V.grp.neg V.grp.zero)) := Quotient.exact hy0
    rw [ab_neg_zero, ab_add_zero] at hrel
    exact hrel
  · intro hsurj Z g hg
    apply congrArg ULift.up; apply abHom_ext; intro y
    rcases hsurj y with ⟨x, rfl⟩
    exact congrArg (fun u => u.down.toFun x) hg

private abbrev udivAbelianCat : AbelianCat where
  toAddCat := udivAddCat
  zeroObj := ⟨abZeroGrp, fun _ _ _ => PUnit.unit, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  isZero_zeroObj := congrArg ULift.up (abHom_ext fun _ => rfl)
  ker := fun {U V} f =>
    let K : UDivGrp :=
      { grp := abSubGrp U.grp (fun a => f.down.toFun a = V.grp.zero) f.down.map_zero
          (fun a b ha hb => by rw [f.down.map_add, ha, hb, V.grp.zero_add])
          (fun a ha => by rw [abHom_map_neg, ha, ab_neg_zero])
        div := fun n hn a => ⟨U.div n hn a.1, by
          dsimp only
          rw [udiv_hom_preserves_div f.down n hn a.1, a.2]
          exact (udiv_div_uniq V n hn (abNsmul_zero V.grp n)).symm⟩
        div_spec := fun n hn a => Subtype.ext ((abNsmul_subGrp _ _ _ _ _ n _).trans (U.div_spec n hn a.1))
        tf := fun a n hn ha => Subtype.ext (U.tf a.1 n hn ((abNsmul_subGrp _ _ _ _ _ n a).symm.trans (congrArg Subtype.val ha))) }
    { obj := K
      ι := ULift.up ⟨Subtype.val, rfl, fun _ _ => rfl⟩
      condition := congrArg ULift.up (abHom_ext fun a => a.2)
      lift := fun {Z} h hh => ULift.up
        ⟨fun z => ⟨h.down.toFun z, congrArg (fun u => u.down.toFun z) hh⟩,
         Subtype.ext h.down.map_zero, fun a b => Subtype.ext (h.down.map_add a b)⟩
      fac := fun _ _ => congrArg ULift.up (abHom_ext fun _ => rfl)
      uniq := fun _ _ k hk => congrArg ULift.up (abHom_ext fun z =>
        Subtype.ext (congrArg (fun u => u.down.toFun z) hk)) }
  coker := fun {U V} f =>
    let P : V.grp.carrier → Prop := fun b => ∃ x, f.down.toFun x = b
    have h0 : P V.grp.zero := ⟨U.grp.zero, f.down.map_zero⟩
    have hadd : ∀ a b, P a → P b → P (V.grp.add a b) := by
      rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨U.grp.add x y, f.down.map_add x y⟩
    have hneg : ∀ a, P a → P (V.grp.neg a) := by
      rintro a ⟨x, rfl⟩; exact ⟨U.grp.neg x, abHom_map_neg f.down x⟩
    let s := abQuotSetoid V.grp P h0 hadd hneg
    let Qgrp := abQuotGrp V.grp P h0 hadd hneg
    have hns : ∀ m z, abNsmul Qgrp m (Quotient.mk s z) = Quotient.mk s (abNsmul V.grp m z) := by
      intro m z; induction m with
      | zero => rfl
      | succ k ih =>
        change Qgrp.add (abNsmul Qgrp k (Quotient.mk s z)) (Quotient.mk s z) =
          Quotient.mk s (V.grp.add (abNsmul V.grp k z) z)
        rw [ih]; rfl
    let Q : UDivGrp :=
      { grp := Qgrp
        div := fun n hn => Quotient.lift (fun y => Quotient.mk s (V.div n hn y))
          fun a b ⟨x, hx⟩ => Quotient.sound ⟨U.div n hn x, by
            rw [udiv_hom_preserves_div f.down n hn x, hx]
            symm
            apply udiv_div_uniq V n hn
            rw [abNsmul_add, abNsmul_neg, V.div_spec, V.div_spec]⟩
        div_spec := fun n hn => Quotient.ind fun y => by
          change abNsmul Qgrp n (Quotient.mk s (V.div n hn y)) = Quotient.mk s y
          rw [hns, V.div_spec]
        tf := Quotient.ind fun y n hn hny => by
          rw [hns] at hny
          rcases Quotient.exact hny with ⟨x, hx⟩
          rw [ab_neg_zero, ab_add_zero] at hx
          apply Quotient.sound
          change P (V.grp.add y (V.grp.neg V.grp.zero))
          rw [ab_neg_zero, ab_add_zero]
          refine ⟨U.div n hn x, ?_⟩
          rw [udiv_hom_preserves_div f.down n hn x, hx]
          exact (udiv_div_uniq V n hn rfl).symm }
    { obj := Q
      π := ULift.up ⟨Quotient.mk s, rfl, fun _ _ => rfl⟩
      condition := congrArg ULift.up (abHom_ext fun x => Quotient.sound (by
        change P (V.grp.add (f.down.toFun x) (V.grp.neg V.grp.zero))
        rw [ab_neg_zero, ab_add_zero]; exact ⟨x, rfl⟩))
      desc := fun {Z} h hh => ULift.up
        ⟨Quotient.lift h.down.toFun (fun a b ⟨x, hx⟩ => by
          apply ab_eq_of_sub_zero Z.grp
          rw [← abHom_map_neg, ← h.down.map_add, ← hx]
          exact congrArg (fun u => u.down.toFun x) hh),
         h.down.map_zero,
         Quotient.ind fun a => Quotient.ind fun b => h.down.map_add a b⟩
      fac := fun _ _ => congrArg ULift.up (abHom_ext fun _ => rfl)
      uniq := fun _ _ k hk => congrArg ULift.up (abHom_ext (Quotient.ind fun y =>
        congrArg (fun u => u.down.toFun y) hk)) }
  pullback := fun {X Y Z} f g =>
    let P : UDivGrp :=
      { grp := abSubGrp (abProdGrp X.grp Y.grp) (fun p => f.down.toFun p.1 = g.down.toFun p.2)
          (by rw [f.down.map_zero, g.down.map_zero])
          (fun a b ha hb => by dsimp [abProdGrp]; rw [f.down.map_add, g.down.map_add, ha, hb])
          (fun a ha => by dsimp [abProdGrp]; rw [abHom_map_neg, abHom_map_neg, ha])
        div := fun n hn p => ⟨(X.div n hn p.1.1, Y.div n hn p.1.2), by
          dsimp only
          rw [udiv_hom_preserves_div f.down, udiv_hom_preserves_div g.down, p.2]⟩
        div_spec := fun n hn p => by
          have hns : ∀ m (a : X.grp.carrier) (b : Y.grp.carrier),
              abNsmul (abProdGrp X.grp Y.grp) m (a, b) = (abNsmul X.grp m a, abNsmul Y.grp m b) := by
            intro m a b; induction m with
            | zero => rfl
            | succ k ih => simp [abNsmul, abProdGrp, ih]
          apply Subtype.ext
          refine (abNsmul_subGrp _ _ _ _ _ n _).trans ?_
          rw [hns, X.div_spec, Y.div_spec]
        tf := fun p n hn hp => by
          have hns : ∀ m (a : X.grp.carrier) (b : Y.grp.carrier),
              abNsmul (abProdGrp X.grp Y.grp) m (a, b) = (abNsmul X.grp m a, abNsmul Y.grp m b) := by
            intro m a b; induction m with
            | zero => rfl
            | succ k ih => simp [abNsmul, abProdGrp, ih]
          have hval : (abNsmul X.grp n p.1.1, abNsmul Y.grp n p.1.2) = (X.grp.zero, Y.grp.zero) := by
            rw [← hns]
            exact (abNsmul_subGrp _ _ _ _ _ n p).symm.trans (congrArg Subtype.val hp)
          exact Subtype.ext (Prod.ext (X.tf p.1.1 n hn (congrArg Prod.fst hval))
                                      (Y.tf p.1.2 n hn (congrArg Prod.snd hval))) }
    { obj := P
      fst := ULift.up ⟨fun p => p.1.1, rfl, fun _ _ => rfl⟩
      snd := ULift.up ⟨fun p => p.1.2, rfl, fun _ _ => rfl⟩
      condition := congrArg ULift.up (abHom_ext fun p => p.2)
      lift := fun {W} u v huv => ULift.up
        ⟨fun w => ⟨(u.down.toFun w, v.down.toFun w), congrArg (fun t => t.down.toFun w) huv⟩,
         Subtype.ext (Prod.ext u.down.map_zero v.down.map_zero),
         fun a b => Subtype.ext (Prod.ext (u.down.map_add a b) (v.down.map_add a b))⟩
      fac_fst := fun _ _ _ => congrArg ULift.up (abHom_ext fun _ => rfl)
      fac_snd := fun _ _ _ => congrArg ULift.up (abHom_ext fun _ => rfl)
      uniq := fun _ _ _ k h1 h2 => congrArg ULift.up (abHom_ext fun w =>
        Subtype.ext (Prod.ext (congrArg (fun t => t.down.toFun w) h1)
                              (congrArg (fun t => t.down.toFun w) h2))) }
  pushout := fun {Z X Y} f g =>
    let XY := abProdGrp X.grp Y.grp
    let P : XY.carrier → Prop := fun p =>
      ∃ z : Z.grp.carrier, f.down.toFun z = p.1 ∧ Y.grp.neg (g.down.toFun z) = p.2
    have h0 : P XY.zero := ⟨Z.grp.zero, f.down.map_zero, by rw [g.down.map_zero, ab_neg_zero]⟩
    have hadd : ∀ a b, P a → P b → P (XY.add a b) := by
      rintro a b ⟨z1, h11, h12⟩ ⟨z2, h21, h22⟩
      exact ⟨Z.grp.add z1 z2, by rw [f.down.map_add, h11, h21],
             by rw [g.down.map_add, ab_neg_add, h12, h22]⟩
    have hneg : ∀ a, P a → P (XY.neg a) := by
      rintro a ⟨z, h1, h2⟩
      exact ⟨Z.grp.neg z, by rw [abHom_map_neg, h1],
             by rw [abHom_map_neg, ab_neg_neg, ← ab_neg_neg Y.grp (g.down.toFun z), h2]⟩
    let s := abQuotSetoid XY P h0 hadd hneg
    let Qgrp := abQuotGrp XY P h0 hadd hneg
    have hns_xy : ∀ m (a : X.grp.carrier) (b : Y.grp.carrier),
        abNsmul XY m (a, b) = (abNsmul X.grp m a, abNsmul Y.grp m b) := by
      intro m a b; induction m with
      | zero => rfl
      | succ k ih => simp [abNsmul, XY, abProdGrp, ih]
    have hns_q : ∀ m p, abNsmul Qgrp m (Quotient.mk s p) = Quotient.mk s (abNsmul XY m p) := by
      intro m p; induction m with
      | zero => rfl
      | succ k ih =>
        change Qgrp.add (abNsmul Qgrp k (Quotient.mk s p)) (Quotient.mk s p) =
          Quotient.mk s (XY.add (abNsmul XY k p) p)
        rw [ih]; rfl
    let Q : UDivGrp :=
      { grp := Qgrp
        div := fun n hn => Quotient.lift (fun p => Quotient.mk s (X.div n hn p.1, Y.div n hn p.2))
          fun a b ⟨z, h1, h2⟩ => Quotient.sound ⟨Z.div n hn z, by
            dsimp [XY, abProdGrp] at h1 h2 ⊢
            rw [udiv_hom_preserves_div f.down n hn z, h1]
            symm
            apply udiv_div_uniq X n hn
            rw [abNsmul_add, abNsmul_neg, X.div_spec, X.div_spec],
            by
            dsimp [XY, abProdGrp] at h1 h2 ⊢
            rw [udiv_hom_preserves_div g.down n hn z]
            apply ab_eq_of_sub_zero Y.grp
            apply Y.tf _ n hn
            rw [abNsmul_add, abNsmul_neg, abNsmul_neg, Y.div_spec, abNsmul_add, abNsmul_neg,
                Y.div_spec, Y.div_spec, h2, ab_add_right_neg]⟩
        div_spec := fun n hn => Quotient.ind fun p => by
          change abNsmul Qgrp n (Quotient.mk s (X.div n hn p.1, Y.div n hn p.2)) = Quotient.mk s p
          rw [hns_q, hns_xy, X.div_spec, Y.div_spec]
        tf := Quotient.ind fun p n hn hnp => by
          rw [hns_q, hns_xy] at hnp
          rcases Quotient.exact hnp with ⟨z, h1, h2⟩
          dsimp [XY, abProdGrp] at h1 h2
          rw [ab_neg_zero, ab_add_zero] at h1 h2
          apply Quotient.sound
          refine ⟨Z.div n hn z, ?_, ?_⟩
          · dsimp [XY, abProdGrp]; rw [ab_neg_zero, ab_add_zero]
            rw [udiv_hom_preserves_div f.down n hn z, h1]
            exact (udiv_div_uniq X n hn rfl).symm
          · dsimp [XY, abProdGrp]; rw [ab_neg_zero, ab_add_zero]
            rw [udiv_hom_preserves_div g.down n hn z]
            apply ab_eq_of_sub_zero Y.grp
            apply Y.tf _ n hn
            rw [abNsmul_add, abNsmul_neg, abNsmul_neg, Y.div_spec, h2, ab_add_right_neg] }
    { obj := Q
      inl := ULift.up ⟨fun x => Quotient.mk s (x, Y.grp.zero), rfl, fun a b =>
        congrArg (Quotient.mk s) (Prod.ext rfl (Y.grp.zero_add Y.grp.zero).symm)⟩
      inr := ULift.up ⟨fun y => Quotient.mk s (X.grp.zero, y), rfl, fun a b =>
        congrArg (Quotient.mk s) (Prod.ext (X.grp.zero_add X.grp.zero).symm rfl)⟩
      condition := congrArg ULift.up (abHom_ext fun z => Quotient.sound (by
        refine ⟨z, ?_, ?_⟩
        · dsimp [XY, abProdGrp]; rw [ab_neg_zero, ab_add_zero]
        · dsimp [XY, abProdGrp]; rw [Y.grp.zero_add]))
      desc := fun {W} u v huv => ULift.up
        ⟨Quotient.lift (fun p => W.grp.add (u.down.toFun p.1) (v.down.toFun p.2))
          (fun a b ⟨z, h1, h2⟩ => by
            dsimp [XY, abProdGrp] at h1 h2
            have huz : u.down.toFun (f.down.toFun z) = v.down.toFun (g.down.toFun z) :=
              congrArg (fun t => t.down.toFun z) huv
            apply ab_eq_of_sub_zero W.grp
            rw [ab_neg_add, W.grp.add_assoc, ← W.grp.add_assoc (v.down.toFun a.2),
                W.grp.add_comm (v.down.toFun a.2) (W.grp.neg (u.down.toFun b.1)),
                W.grp.add_assoc (W.grp.neg (u.down.toFun b.1)), ← W.grp.add_assoc,
                ← abHom_map_neg u.down, ← u.down.map_add, ← h1,
                ← abHom_map_neg v.down, ← v.down.map_add, ← h2,
                abHom_map_neg v.down, huz, ab_add_right_neg]),
         by change W.grp.add (u.down.toFun X.grp.zero) (v.down.toFun Y.grp.zero) = W.grp.zero
            rw [u.down.map_zero, v.down.map_zero, W.grp.zero_add],
         Quotient.ind fun a => Quotient.ind fun b => by
           change W.grp.add (u.down.toFun (X.grp.add a.1 b.1)) (v.down.toFun (Y.grp.add a.2 b.2)) =
             W.grp.add (W.grp.add (u.down.toFun a.1) (v.down.toFun a.2))
                       (W.grp.add (u.down.toFun b.1) (v.down.toFun b.2))
           rw [u.down.map_add, v.down.map_add, W.grp.add_assoc, ← W.grp.add_assoc (u.down.toFun b.1),
               W.grp.add_comm (u.down.toFun b.1) (v.down.toFun a.2),
               W.grp.add_assoc (v.down.toFun a.2), ← W.grp.add_assoc]⟩
      fac_inl := fun {W} u v _ => congrArg ULift.up (abHom_ext fun x => by
        change W.grp.add (u.down.toFun x) (v.down.toFun Y.grp.zero) = u.down.toFun x
        rw [v.down.map_zero, ab_add_zero])
      fac_inr := fun {W} u v _ => congrArg ULift.up (abHom_ext fun y => by
        change W.grp.add (u.down.toFun X.grp.zero) (v.down.toFun y) = v.down.toFun y
        rw [u.down.map_zero, W.grp.zero_add])
      uniq := fun {W} u v _ k h1 h2 => congrArg ULift.up (abHom_ext (Quotient.ind fun p => by
        have hp : Quotient.mk s p =
            Q.grp.add (Quotient.mk s (p.1, Y.grp.zero)) (Quotient.mk s (X.grp.zero, p.2)) :=
          congrArg (Quotient.mk s) (Prod.ext (ab_add_zero X.grp p.1).symm (Y.grp.zero_add p.2).symm)
        exact (congrArg k.down.toFun hp).trans
          ((k.down.map_add _ _).trans
            (congrArg₂ W.grp.add (congrArg (fun t => t.down.toFun p.1) h1)
                                 (congrArg (fun t => t.down.toFun p.2) h2))))) }
  imageFac := fun {X Y} f =>
    let I : UDivGrp :=
      { grp := abSubGrp Y.grp (fun y => ∃ x, f.down.toFun x = y) ⟨X.grp.zero, f.down.map_zero⟩
          (by rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨X.grp.add x y, f.down.map_add x y⟩)
          (by rintro a ⟨x, rfl⟩; exact ⟨X.grp.neg x, abHom_map_neg f.down x⟩)
        div := fun n hn y => ⟨Y.div n hn y.1, by
          rcases y.2 with ⟨x, hx⟩
          exact ⟨X.div n hn x, by rw [udiv_hom_preserves_div f.down n hn x, hx]⟩⟩
        div_spec := fun n hn y => Subtype.ext ((abNsmul_subGrp _ _ _ _ _ n _).trans (Y.div_spec n hn y.1))
        tf := fun y n hn hy => Subtype.ext (Y.tf y.1 n hn ((abNsmul_subGrp _ _ _ _ _ n y).symm.trans (congrArg Subtype.val hy))) }
    let e : AbHom X.grp I.grp :=
      ⟨fun x => ⟨f.down.toFun x, ⟨x, rfl⟩⟩, Subtype.ext f.down.map_zero,
       fun a b => Subtype.ext (f.down.map_add a b)⟩
    let m : AbHom I.grp Y.grp := ⟨Subtype.val, rfl, fun _ _ => rfl⟩
    { obj := I
      epi := ULift.up e
      mono := ULift.up m
      isEpi := (udiv_isEpi_iff_surj e).mpr fun ⟨y, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩
      isMono := (udiv_isMono_iff_inj m).mpr fun x hx => Subtype.ext hx
      fac := congrArg ULift.up (abHom_ext fun _ => rfl) }
  mono_is_ker_coker := by
    intro X Y m hm Z h hh
    have hinj := (udiv_isMono_iff_inj m.down).mp hm
    have hex : ∀ z : Z.grp.carrier, ∃ x : X.grp.carrier, m.down.toFun x = h.down.toFun z := by
      intro z
      have hrel := Quotient.exact (congrArg (fun u => u.down.toFun z) hh)
      change ∃ x, m.down.toFun x = Y.grp.add (h.down.toFun z) (Y.grp.neg Y.grp.zero) at hrel
      rw [ab_neg_zero, ab_add_zero] at hrel
      exact hrel
    let kfun : Z.grp.carrier → X.grp.carrier := fun z => Classical.choose (hex z)
    have hk : ∀ z, m.down.toFun (kfun z) = h.down.toFun z := fun z => Classical.choose_spec (hex z)
    refine ⟨ULift.up ⟨kfun, ?_, ?_⟩, congrArg ULift.up (abHom_ext hk)⟩
    · exact hinj _ (by rw [hk, h.down.map_zero])
    · intro a b
      apply ab_eq_of_sub_zero X.grp; apply hinj
      rw [m.down.map_add, abHom_map_neg, m.down.map_add, hk, hk, hk, h.down.map_add, ab_add_right_neg]
  epi_is_coker_ker := by
    intro X Y e he Z h hh
    have hsurj := (udiv_isEpi_iff_surj e.down).mp he
    let sfun : Y.grp.carrier → X.grp.carrier := fun y => Classical.choose (hsurj y)
    have hs : ∀ y, e.down.toFun (sfun y) = y := fun y => Classical.choose_spec (hsurj y)
    have hker : ∀ x1 x2, e.down.toFun x1 = e.down.toFun x2 → h.down.toFun x1 = h.down.toFun x2 := by
      intro x1 x2 heq
      have hdiff : e.down.toFun (X.grp.add x1 (X.grp.neg x2)) = Y.grp.zero := by
        rw [e.down.map_add, abHom_map_neg, heq, ab_add_right_neg]
      have hz := congrArg (fun u => u.down.toFun ⟨X.grp.add x1 (X.grp.neg x2), hdiff⟩) hh
      apply ab_eq_of_sub_zero Z.grp
      rw [← abHom_map_neg, ← h.down.map_add]
      exact hz
    refine ⟨ULift.up ⟨fun y => h.down.toFun (sfun y), ?_, ?_⟩,
      congrArg ULift.up (abHom_ext fun x => hker _ _ (hs _))⟩
    · rw [hker (sfun Y.grp.zero) X.grp.zero (by rw [hs, e.down.map_zero]), h.down.map_zero]
    · intro a b
      rw [← h.down.map_add]
      exact hker _ _ (by rw [hs, e.down.map_add, hs, hs])
  pullback_epi := by
    intro X Y Z e f he
    have hsurj := (udiv_isEpi_iff_surj e.down).mp he
    rw [udiv_isEpi_iff_surj]
    intro y
    rcases hsurj (f.down.toFun y) with ⟨x, hx⟩
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  pushout_mono := by
    intro Z X Y m f hm
    have hinj := (udiv_isMono_iff_inj m.down).mp hm
    rw [udiv_isMono_iff_inj]
    intro y hy
    rcases Quotient.exact hy with ⟨z, h1, h2⟩
    dsimp [abProdGrp] at h1 h2
    rw [ab_neg_zero, ab_add_zero] at h1 h2
    have hz : z = Z.grp.zero := hinj z h1
    rw [hz, f.down.map_zero, ab_neg_zero] at h2
    exact h2.symm

private def ratMap {G H : AbGrp} (f : AbHom G H) : AbHom (ratGrp G) (ratGrp H) where
  toFun := Quotient.lift (fun p => Quotient.mk (ratSetoid H) (f.toFun p.1, p.2))
    (fun p q ⟨k, hk, h⟩ => Quotient.sound ⟨k, hk, by
      rw [← abHom_map_nsmul, ← abHom_map_nsmul, h]⟩)
  map_zero := congrArg (Quotient.mk (ratSetoid H)) (Prod.ext f.map_zero rfl)
  map_add := Quotient.ind fun p => Quotient.ind fun q =>
    congrArg (Quotient.mk (ratSetoid H))
      (Prod.ext (by rw [f.map_add, abHom_map_nsmul, abHom_map_nsmul]) rfl)

private abbrev ratQFunctor : AddFunctor abAddCat udivAddCat where
  obj G := ratUDiv G
  map f := ULift.up (ratMap f.down)
  map_id G := congrArg ULift.up (abHom_ext (Quotient.ind fun _ => rfl))
  map_comp g f := congrArg ULift.up (abHom_ext (Quotient.ind fun _ => rfl))
  map_zero G H := congrArg ULift.up (abHom_ext (Quotient.ind fun p => Quotient.sound
    ⟨1, Nat.one_pos, by simp [abZeroHom, abNsmul_zero]⟩))
  map_add f g := congrArg ULift.up (abHom_ext (Quotient.ind fun p => Quotient.sound
    ⟨1, Nat.one_pos, by
      simp only [Nat.one_mul, abAddHom, abNsmul_add, ← abNsmul_mul]⟩))

private abbrev ratRFunctor : AddFunctor udivAddCat abAddCat where
  obj U := U.grp
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_zero _ _ := rfl
  map_add _ _ := rfl

private def ratUnit (G : AbGrp) : AbHom G (ratGrp G) where
  toFun a := Quotient.mk (ratSetoid G) (a, ⟨1, Nat.one_pos⟩)
  map_zero := rfl
  map_add a b := Quotient.sound ⟨1, Nat.one_pos, by simp [abNsmul, G.zero_add]⟩

private def ratCounitHom (U : UDivGrp) : AbHom (ratGrp U.grp) U.grp where
  toFun := Quotient.lift (fun p => U.div p.2.1 p.2.2 p.1)
    (fun p q ⟨k, hk, h⟩ => by
      apply ab_eq_of_sub_zero U.grp
      apply U.tf _ (k * p.2.1 * q.2.1) (Nat.mul_pos (Nat.mul_pos hk p.2.2) q.2.2)
      rw [abNsmul_add, abNsmul_neg]
      have h1 : abNsmul U.grp (k * p.2.1 * q.2.1) (U.div p.2.1 p.2.2 p.1) =
          abNsmul U.grp (k * q.2.1) p.1 := by
        calc abNsmul U.grp (k * p.2.1 * q.2.1) (U.div p.2.1 p.2.2 p.1)
            = abNsmul U.grp (k * q.2.1) (abNsmul U.grp p.2.1 (U.div p.2.1 p.2.2 p.1)) := by
                rw [← abNsmul_mul]; congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ = abNsmul U.grp (k * q.2.1) p.1 := by rw [U.div_spec]
      have h2 : abNsmul U.grp (k * p.2.1 * q.2.1) (U.div q.2.1 q.2.2 q.1) =
          abNsmul U.grp (k * p.2.1) q.1 := by
        calc abNsmul U.grp (k * p.2.1 * q.2.1) (U.div q.2.1 q.2.2 q.1)
            = abNsmul U.grp (k * p.2.1) (abNsmul U.grp q.2.1 (U.div q.2.1 q.2.2 q.1)) := by
                rw [← abNsmul_mul]
          _ = abNsmul U.grp (k * p.2.1) q.1 := by rw [U.div_spec]
      rw [h1, h2, h, ab_add_right_neg])
  map_zero := (udiv_div_uniq U 1 Nat.one_pos (abNsmul_zero U.grp 1)).symm
  map_add := Quotient.ind fun p => Quotient.ind fun q => by
    change U.div (p.2.1 * q.2.1) (Nat.mul_pos p.2.2 q.2.2)
        (U.grp.add (abNsmul U.grp q.2.1 p.1) (abNsmul U.grp p.2.1 q.1)) =
      U.grp.add (U.div p.2.1 p.2.2 p.1) (U.div q.2.1 q.2.2 q.1)
    symm
    apply udiv_div_uniq U (p.2.1 * q.2.1) (Nat.mul_pos p.2.2 q.2.2)
    rw [abNsmul_add]
    have h1 : abNsmul U.grp (p.2.1 * q.2.1) (U.div p.2.1 p.2.2 p.1) = abNsmul U.grp q.2.1 p.1 := by
      rw [Nat.mul_comm, abNsmul_mul, U.div_spec]
    have h2 : abNsmul U.grp (p.2.1 * q.2.1) (U.div q.2.1 q.2.2 q.1) = abNsmul U.grp p.2.1 q.1 := by
      rw [abNsmul_mul, U.div_spec]
    rw [h1, h2]

private lemma ratGrp_isZero_iff_torsion (G : AbGrp) :
    IsZeroObj udivAddCat (ratUDiv G) ↔ IsTorsionAb G := by
  constructor
  · intro h0 x
    have hx := congrArg (fun u => u.down.toFun (Quotient.mk (ratSetoid G) (x, ⟨1, Nat.one_pos⟩))) h0
    rcases Quotient.exact hx with ⟨k, hk, h⟩
    simp only [Nat.mul_one, abNsmul_zero] at h
    exact ⟨k, hk, h⟩
  · intro htor
    apply congrArg ULift.up
    apply abHom_ext
    refine Quotient.ind fun p => ?_
    rcases htor p.1 with ⟨k, hk, hkx⟩
    apply Quotient.sound
    exact ⟨k, hk, by rw [Nat.mul_one, hkx, abNsmul_zero]⟩

private abbrev ratAdjunction : ExactLocalizationAdjunction abAbelianCat udivAbelianCat where
  Q := ratQFunctor
  R := ratRFunctor
  unit G := ULift.up (ratUnit G)
  unit_nat f := congrArg ULift.up (abHom_ext fun _ => rfl)
  counit U :=
    { hom := ULift.up (ratCounitHom U)
      inv := ULift.up (ratUnit U.grp)
      hom_inv_id := congrArg ULift.up (abHom_ext (Quotient.ind fun p => Quotient.sound
        ⟨1, Nat.one_pos, by
          simp only [Nat.one_mul]
          change abNsmul U.grp p.2.1 (U.div p.2.1 p.2.2 p.1) = abNsmul U.grp 1 p.1
          rw [U.div_spec p.2.1 p.2.2 p.1]; simp [abNsmul, U.grp.zero_add]⟩))
      inv_hom_id := congrArg ULift.up (abHom_ext fun x => by
        change U.div 1 Nat.one_pos x = x
        exact (udiv_div_uniq U 1 Nat.one_pos (by simp [abNsmul, U.grp.zero_add])).symm) }
  counit_nat g := congrArg ULift.up (abHom_ext (Quotient.ind fun p =>
    udiv_hom_preserves_div g.down p.2.1 p.2.2 p.1))
  triangle_Q G := congrArg ULift.up (abHom_ext (Quotient.ind fun p => by
    change Quotient.mk (ratSetoid G) (p.1, ⟨p.2.1 * 1, Nat.mul_pos p.2.2 Nat.one_pos⟩) =
      Quotient.mk (ratSetoid G) p
    apply Quotient.sound
    exact ⟨1, Nat.one_pos, by simp [Nat.mul_one]⟩))
  triangle_R U := congrArg ULift.up (abHom_ext fun x => by
    change U.div 1 Nat.one_pos x = x
    exact (udiv_div_uniq U 1 Nat.one_pos (by simp [abNsmul, U.grp.zero_add])).symm)
  Q_exact_ker := fun {G H} f => by
    rw [ratGrp_isZero_iff_torsion]
    have hK : IsZeroObj udivAddCat (udivAbelianCat.ker (ratQFunctor.map f)).obj ↔
        ∀ p : G.carrier × { n : Nat // 0 < n },
          (ratMap f.down).toFun (Quotient.mk (ratSetoid G) p) = (ratGrp H).zero →
          Quotient.mk (ratSetoid G) p = (ratGrp G).zero := by
      rw [← isMono_iff_ker_zero (A := udivAbelianCat)]
      exact (@udiv_isMono_iff_inj (ratUDiv G) (ratUDiv H) (ratMap f.down)).trans
        ⟨fun h p => h (Quotient.mk _ p), fun h => Quotient.ind h⟩
    rw [hK]
    constructor
    · intro htor p hp
      rcases Quotient.exact hp with ⟨k, hk, hfk⟩
      simp only [Nat.mul_one, abNsmul_zero, ← abHom_map_nsmul] at hfk
      rcases htor ⟨abNsmul G k p.1, hfk⟩ with ⟨m, hm, hmk⟩
      have hns_ker : ∀ j (a : (abAbelianCat.ker f).obj.carrier),
          (abNsmul (abAbelianCat.ker f).obj j a).1 = abNsmul G j a.1 := by
        intro j a; induction j with
        | zero => rfl
        | succ r ih =>
          change G.add (abNsmul (abAbelianCat.ker f).obj r a).1 a.1 = G.add (abNsmul G r a.1) a.1
          rw [ih]
      have hmk' : abNsmul G (m * k) p.1 = G.zero := by
        rw [abNsmul_mul]
        exact (hns_ker m ⟨abNsmul G k p.1, hfk⟩).symm.trans (congrArg Subtype.val hmk)
      apply Quotient.sound
      exact ⟨m * k, Nat.mul_pos hm hk, by rw [Nat.mul_one, hmk', abNsmul_zero]⟩
    · intro hinj ⟨x, hx⟩
      have h0 : Quotient.mk (ratSetoid G) (x, ⟨1, Nat.one_pos⟩) = (ratGrp G).zero :=
        hinj (x, ⟨1, Nat.one_pos⟩) (Quotient.sound ⟨1, Nat.one_pos, by
          simp [abNsmul, H.zero_add, hx]⟩)
      rcases Quotient.exact h0 with ⟨k, hk, hkx⟩
      simp only [Nat.mul_one, abNsmul_zero] at hkx
      refine ⟨k, hk, Subtype.ext ?_⟩
      have hns_ker : ∀ j (a : (abAbelianCat.ker f).obj.carrier),
          (abNsmul (abAbelianCat.ker f).obj j a).1 = abNsmul G j a.1 := by
        intro j a; induction j with
        | zero => rfl
        | succ r ih =>
          change G.add (abNsmul (abAbelianCat.ker f).obj r a).1 a.1 = G.add (abNsmul G r a.1) a.1
          rw [ih]
      exact (hns_ker k ⟨x, hx⟩).trans hkx
  Q_exact_coker := fun {G H} f => by
    rw [ratGrp_isZero_iff_torsion]
    have hC : IsZeroObj udivAddCat (udivAbelianCat.coker (ratQFunctor.map f)).obj ↔
        ∀ q : H.carrier × { n : Nat // 0 < n },
          ∃ p : G.carrier × { n : Nat // 0 < n },
            (ratMap f.down).toFun (Quotient.mk (ratSetoid G) p) = Quotient.mk (ratSetoid H) q := by
      rw [← isEpi_iff_coker_zero (A := udivAbelianCat)]
      rw [@udiv_isEpi_iff_surj (ratUDiv G) (ratUDiv H) (ratMap f.down)]
      constructor
      · intro h q
        rcases h (Quotient.mk _ q) with ⟨z, hz⟩
        refine Quotient.inductionOn z (fun p hp => ⟨p, hp⟩) hz
      · intro h
        refine Quotient.ind fun q => ?_
        rcases h q with ⟨p, hp⟩
        exact ⟨Quotient.mk _ p, hp⟩
    rw [hC]
    constructor
    · intro htor q
      rcases htor (Quotient.mk _ q.1) with ⟨k, hk, hkq⟩
      have hns : ∀ m y, abNsmul (abAbelianCat.coker f).obj m (Quotient.mk _ y) =
          Quotient.mk _ (abNsmul H m y) := by
        intro m y; induction m with
        | zero => rfl
        | succ j ih => simp [abNsmul, ih]; rfl
      rw [hns] at hkq
      rcases Quotient.exact hkq with ⟨x, hx⟩
      rw [ab_neg_zero, ab_add_zero] at hx
      refine ⟨(x, ⟨k * q.2.1, Nat.mul_pos hk q.2.2⟩), Quotient.sound ⟨1, Nat.one_pos, ?_⟩⟩
      simp only [Nat.one_mul, hx, ← abNsmul_mul]
      congr 1; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    · intro hsurj
      refine Quotient.ind fun y => ?_
      rcases hsurj (y, ⟨1, Nat.one_pos⟩) with ⟨p, hp⟩
      rcases Quotient.exact hp with ⟨k, hk, hkp⟩
      simp only [Nat.mul_one] at hkp
      refine ⟨k * p.2.1, Nat.mul_pos hk p.2.2, ?_⟩
      have hns : ∀ m z, abNsmul (abAbelianCat.coker f).obj m (Quotient.mk _ z) =
          Quotient.mk _ (abNsmul H m z) := by
        intro m z; induction m with
        | zero => rfl
        | succ j ih => simp [abNsmul, ih]; rfl
      rw [hns]
      apply Quotient.sound
      change ∃ x, f.down.toFun x = H.add (abNsmul H (k * p.2.1) y) (H.neg H.zero)
      rw [ab_neg_zero, ab_add_zero]
      exact ⟨abNsmul G k p.1, by rw [abHom_map_nsmul, hkp]⟩

private lemma abNsmul_Z (n : Nat) (x : Int) :
    abNsmul ZGrp n x = (n : Int) * x := by
  induction n with
  | zero => simp [abNsmul, ZGrp]
  | succ n ih =>
    have hstep : abNsmul ZGrp (n + 1) x = Int.add (abNsmul ZGrp n x) x := rfl
    rw [hstep, ih]
    change (n : Int) * x + x = ((n + 1 : Nat) : Int) * x
    have : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]

private lemma Z2Grp_torsion : IsTorsionAb Z2Grp := by
  intro x
  refine ⟨2, by omega, ?_⟩
  cases x <;> rfl

private lemma Z2Grp_nonzero : ¬ IsZeroObj abAddCat Z2Grp := by
  intro h0
  have h := congrArg (fun u => u.down.toFun true) h0
  exact Bool.noConfusion h

private lemma ZGrp_torsionFree : IsTorsionFreeAb ZGrp := by
  intro (x : Int) n hn hnx
  rw [abNsmul_Z] at hnx
  change x = 0
  have hn0 : (n : Int) ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp hnx with h1 | h2
  · exact absurd h1 hn0
  · exact h2

private lemma ZGrp_not_torsion : ¬ IsTorsionAb ZGrp := by
  intro h
  rcases h (1 : Int) with ⟨n, hn, h1⟩
  rw [abNsmul_Z, Int.mul_one] at h1
  change (n : Int) = 0 at h1
  omega

private lemma mulTwoZ_in_W :
    TorsionIsoClass abAbelianCat IsTorsionAb (ULift.up mulTwoZ) := by
  constructor
  · intro ⟨(x : Int), hx⟩
    have hx0 : x = 0 := by
      change x + x = 0 at hx
      omega
    refine ⟨1, Nat.one_pos, Subtype.ext ?_⟩
    change (0 : Int) + x = 0
    omega
  · refine Quotient.ind fun (y : ZGrp.carrier) => ⟨2, by omega, ?_⟩
    let Q := (abAbelianCat.coker (ULift.up mulTwoZ)).obj
    have hns : ∀ m (z : ZGrp.carrier), abNsmul Q m (Quotient.mk _ z) = Quotient.mk _ (abNsmul ZGrp m z) := by
      intro m z; induction m with
      | zero => rfl
      | succ k ih =>
        change Q.add (abNsmul Q k (Quotient.mk _ z)) (Quotient.mk _ z) =
          Quotient.mk _ (ZGrp.add (abNsmul ZGrp k z) z)
        rw [ih]; rfl
    change abNsmul Q 2 (Quotient.mk _ y) = Q.zero
    rw [hns]
    apply Quotient.sound
    refine ⟨y, ?_⟩
    let yi : Int := y
    have h2 : abNsmul ZGrp 2 yi = (2 : Int) * yi := abNsmul_Z 2 yi
    change yi + yi = Int.add (abNsmul ZGrp 2 yi) (-0)
    rw [h2]
    change yi + yi = (2 : Int) * yi + (-0)
    omega

private lemma mulTwoZ_not_iso : ¬ IsIso abAddCat (ULift.up mulTwoZ) := by
  rintro ⟨g, _, hright⟩
  have h1 := congrArg (fun u => u.down.toFun (1 : Int)) hright
  let k : Int := g.down.toFun (1 : Int)
  have hk : k + k = 1 := h1
  omega

private lemma ab_torsionFree_iff_orth (G : AbGrp) :
    (∀ {X : AbGrp}, IsTorsionAb X → ∀ f : ULift (AbHom X G), f = abAddCat.zero X G) ↔
    IsTorsionFreeAb G := by
  constructor
  · intro horth x n hn hnx
    -- Quotient of ℤ by nℤ maps to G sending [1] ↦ x
    let P : Int → Prop := fun a => ∃ k : Int, a = (n : Int) * k
    have h0 : P 0 := ⟨0, by omega⟩
    have hadd : ∀ a b, P a → P b → P (a + b) := by
      rintro a b ⟨k1, rfl⟩ ⟨k2, rfl⟩
      exact ⟨k1 + k2, by rw [Int.mul_add]⟩
    have hneg : ∀ a, P a → P (-a) := by
      rintro a ⟨k, rfl⟩
      exact ⟨-k, by rw [Int.mul_neg]⟩
    let s := abQuotSetoid ZGrp P h0 hadd hneg
    let Zn := abQuotGrp ZGrp P h0 hadd hneg
    have hZn_tor : IsTorsionAb Zn := Quotient.ind fun (a : Int) => by
      refine ⟨n, hn, ?_⟩
      have hns : ∀ m (z : Int), abNsmul Zn m (Quotient.mk s z) = Quotient.mk s (abNsmul ZGrp m z) := by
        intro m z; induction m with
        | zero => rfl
        | succ k ih =>
          change Zn.add (abNsmul Zn k (Quotient.mk s z)) (Quotient.mk s z) =
            Quotient.mk s (ZGrp.add (abNsmul ZGrp k z) z)
          rw [ih]; rfl
      rw [hns]
      apply Quotient.sound
      refine ⟨a, ?_⟩
      have hna : abNsmul ZGrp n a = (n : Int) * a := abNsmul_Z n a
      change Int.add (abNsmul ZGrp n a) (-0) = (n : Int) * a
      rw [hna]
      change (n : Int) * a + (-0) = (n : Int) * a
      omega
    -- Homomorphism ℤ → G sending k ↦ k·x
    let zsmul : Int → G.carrier := fun k =>
      match k with
      | Int.ofNat m => abNsmul G m x
      | Int.negSucc m => G.neg (abNsmul G (m + 1) x)
    have hzsmul_add : ∀ a b : Int, zsmul (a + b) = G.add (zsmul a) (zsmul b) := by
      intro a b
      cases a with
      | ofNat m =>
        cases b with
        | ofNat k =>
          change abNsmul G (m + k) x = G.add (abNsmul G m x) (abNsmul G k x)
          exact abNsmul_add_nat G m k x
        | negSucc k =>
          change zsmul (Int.subNatNat m (k + 1)) = G.add (abNsmul G m x) (G.neg (abNsmul G (k + 1) x))
          by_cases hle : k + 1 ≤ m
          · have hsub : Int.subNatNat m (k + 1) = Int.ofNat (m - (k + 1)) := by
              simp [Int.subNatNat, Nat.sub_eq_zero_of_le hle]
            rw [hsub]
            apply ab_add_left_cancel G (a := abNsmul G (k + 1) x)
            rw [← abNsmul_add_nat, Nat.add_sub_of_le hle, G.add_comm (abNsmul G m x),
                ← G.add_assoc, ab_add_right_neg, G.zero_add]
          · have hlt : m < k + 1 := Nat.lt_of_not_ge hle
            have hsub : Int.subNatNat m (k + 1) = Int.negSucc (k - m) := by
              have hpos : (k + 1) - m = (k - m) + 1 := by omega
              simp [Int.subNatNat, hpos]
            rw [hsub]
            apply ab_add_left_cancel G (a := abNsmul G (k + 1) x)
            have hsum : k + 1 = m + (k - m + 1) := by omega
            calc G.add (abNsmul G (k + 1) x) (G.neg (abNsmul G (k - m + 1) x))
                = G.add (G.add (abNsmul G m x) (abNsmul G (k - m + 1) x))
                    (G.neg (abNsmul G (k - m + 1) x)) := by rw [← abNsmul_add_nat, ← hsum]
              _ = abNsmul G m x := by rw [G.add_assoc, ab_add_right_neg, ab_add_zero]
              _ = G.add (abNsmul G (k + 1) x) (G.add (abNsmul G m x) (G.neg (abNsmul G (k + 1) x))) := by
                  rw [G.add_comm (abNsmul G m x), ← G.add_assoc, ab_add_right_neg, G.zero_add]
      | negSucc m =>
        cases b with
        | ofNat k =>
          rw [Int.add_comm, G.add_comm]
          change zsmul (Int.subNatNat k (m + 1)) = G.add (abNsmul G k x) (G.neg (abNsmul G (m + 1) x))
          by_cases hle : m + 1 ≤ k
          · have hsub : Int.subNatNat k (m + 1) = Int.ofNat (k - (m + 1)) := by
              simp [Int.subNatNat, Nat.sub_eq_zero_of_le hle]
            rw [hsub]
            apply ab_add_left_cancel G (a := abNsmul G (m + 1) x)
            rw [← abNsmul_add_nat, Nat.add_sub_of_le hle, G.add_comm (abNsmul G k x),
                ← G.add_assoc, ab_add_right_neg, G.zero_add]
          · have hlt : k < m + 1 := Nat.lt_of_not_ge hle
            have hsub : Int.subNatNat k (m + 1) = Int.negSucc (m - k) := by
              have hpos : (m + 1) - k = (m - k) + 1 := by omega
              simp [Int.subNatNat, hpos]
            rw [hsub]
            apply ab_add_left_cancel G (a := abNsmul G (m + 1) x)
            have hsum : m + 1 = k + (m - k + 1) := by omega
            calc G.add (abNsmul G (m + 1) x) (G.neg (abNsmul G (m - k + 1) x))
                = G.add (G.add (abNsmul G k x) (abNsmul G (m - k + 1) x))
                    (G.neg (abNsmul G (m - k + 1) x)) := by rw [← abNsmul_add_nat, ← hsum]
              _ = abNsmul G k x := by rw [G.add_assoc, ab_add_right_neg, ab_add_zero]
              _ = G.add (abNsmul G (m + 1) x) (G.add (abNsmul G k x) (G.neg (abNsmul G (m + 1) x))) := by
                  rw [G.add_comm (abNsmul G k x), ← G.add_assoc, ab_add_right_neg, G.zero_add]
        | negSucc k =>
          have hsum : Int.negSucc m + Int.negSucc k = Int.negSucc (m + k + 1) := rfl
          rw [hsum]
          change G.neg (abNsmul G (m + k + 1 + 1) x) =
            G.add (G.neg (abNsmul G (m + 1) x)) (G.neg (abNsmul G (k + 1) x))
          have hnat : m + k + 1 + 1 = (m + 1) + (k + 1) := by omega
          rw [hnat, abNsmul_add_nat, ab_neg_add]
    have hzsmul_mul : ∀ k : Int, zsmul ((n : Int) * k) = G.zero := by
      intro k
      cases k with
      | ofNat m =>
        change abNsmul G (n * m) x = G.zero
        rw [Nat.mul_comm, abNsmul_mul, hnx, abNsmul_zero]
      | negSucc m =>
        have heq : (n : Int) * Int.negSucc m = -(Int.ofNat (n * (m + 1))) := by
          have hns : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
          rw [hns, Int.mul_neg, ← Int.natCast_mul]; rfl
        have hzero : zsmul (Int.ofNat (n * (m + 1))) = G.zero := by
          change abNsmul G (n * (m + 1)) x = G.zero
          rw [Nat.mul_comm, abNsmul_mul, hnx, abNsmul_zero]
        have hsum := hzsmul_add ((n : Int) * Int.negSucc m) (Int.ofNat (n * (m + 1)))
        rw [heq, Int.add_left_neg] at hsum
        have hsum' : G.zero = G.add (zsmul (-(Int.ofNat (n * (m + 1))))) (zsmul (Int.ofNat (n * (m + 1)))) := hsum
        rw [hzero, ab_add_zero] at hsum'
        rw [heq]
        exact hsum'.symm
    let φ : AbHom Zn G :=
      { toFun := Quotient.lift zsmul fun (a b : Int) ⟨k, hk⟩ => by
          apply ab_eq_of_sub_zero G
          have hk' : a + (-b) = (n : Int) * k := hk
          have hsub : zsmul (a + (-b)) = G.zero := by rw [hk']; exact hzsmul_mul k
          have hnegb : zsmul (-b) = G.neg (zsmul b) := by
            apply ab_add_left_cancel G (a := zsmul b)
            rw [← hzsmul_add, Int.add_right_neg, ab_add_right_neg]; rfl
          rw [← hnegb, ← hzsmul_add]; exact hsub
        map_zero := rfl
        map_add := Quotient.ind fun a => Quotient.ind fun b => hzsmul_add a b }
    have hφ0 := horth hZn_tor (ULift.up φ)
    have h1 := congrArg (fun u => u.down.toFun (Quotient.mk s (1 : Int))) hφ0
    change abNsmul G 1 x = G.zero at h1
    simp [abNsmul, G.zero_add] at h1
    exact h1
  · intro htf X hX f
    apply congrArg ULift.up
    apply abHom_ext
    intro x
    rcases hX x with ⟨n, hn, hnx⟩
    apply htf (f.down.toFun x) n hn
    rw [← abHom_map_nsmul, hnx, f.down.map_zero]

end ConcreteAbWitness

end OMA.S_mo_410758

theorem OMA.solution : type_of% @OMA.S_mo_410758.main := by
  open OMA.S_mo_410758 in
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Forward direction
    intro A TT
    exact ⟨serre_of_hereditary A TT, ore_of_hereditary A TT, loc_universal A TT⟩
  · -- Part 2: Converse direction
    intro A B L
    exact converse_main A B L
  · -- Part 3: Concrete witness in Ab
    refine ⟨abAbelianCat, Equiv.refl AbGrp, fun X Y => Equiv.ulift,
      fun _ => rfl, fun _ _ _ => rfl, ?_, ?_,
      Z2Grp_torsion, Z2Grp_nonzero, ZGrp_torsionFree, ZGrp_not_torsion,
      mulTwoZ_in_W, mulTwoZ_not_iso⟩
    · exact ⟨udivAbelianCat, ratAdjunction, fun X => ratGrp_isZero_iff_torsion X⟩
    · rcases (converse_main abAbelianCat udivAbelianCat ratAdjunction).1 with ⟨TT, hT, hF⟩
      refine ⟨TT, ?_, ?_⟩
      · intro X
        rw [hT]
        exact ratGrp_isZero_iff_torsion X
      · intro X
        rw [hF]
        constructor
        · intro h
          exact (ab_torsionFree_iff_orth X).mp (fun {Y} hY f =>
            h (show IsZeroObj udivAbelianCat.toAddCat (ratAdjunction.Q.obj Y) from
              (ratGrp_isZero_iff_torsion Y).mpr hY) f)
        · intro htf Y hY f
          exact (ab_torsionFree_iff_orth X).mpr htf
            ((ratGrp_isZero_iff_torsion Y).mp (show IsZeroObj udivAddCat (ratUDiv Y) from hY)) f
