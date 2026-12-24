import OMAStatements.S_mo_408113
import Mathlib
-- Credit: @pankajarm

namespace OMA.P408113
open OMA.S_mo_408113

abbrev AbCat : PreadditiveCat where
  Obj := AddCommGrpCat.{0}
  Hom X Y := X →+ Y
  id X := AddMonoidHom.id X
  comp g f := g.comp f
  id_comp f := by ext; rfl
  comp_id f := by ext; rfl
  assoc h g f := by ext; rfl
  zero X Y := 0
  add f g := f + g
  neg f := -f
  add_assoc f g h := add_assoc f g h
  add_comm f g := add_comm f g
  zero_add f := zero_add f
  add_neg f := add_neg_cancel f
  comp_add h f g := by ext; simp
  add_comp h₁ h₂ f := by ext; simp
  comp_zero h := by ext; simp
  zero_comp f := by ext; simp

abbrev AbAdd : AdditiveCat where
  cat := AbCat
  zeroObj :=
    { zeroObj := AddCommGrpCat.of PUnit
      from_zero := fun X f => by ext x; change f x = 0; rw [show x = 0 from rfl]; exact AddMonoidHom.map_zero f
      to_zero := fun X f => by ext x }
  biproducts :=
    { biprod := fun (X Y : AddCommGrpCat.{0}) => AddCommGrpCat.of (X × Y)
      inl := fun (X Y : AddCommGrpCat.{0}) => AddMonoidHom.inl X Y
      inr := fun (X Y : AddCommGrpCat.{0}) => AddMonoidHom.inr X Y
      fst := fun (X Y : AddCommGrpCat.{0}) => AddMonoidHom.fst X Y
      snd := fun (X Y : AddCommGrpCat.{0}) => AddMonoidHom.snd X Y
      fst_inl := fun (X Y : AddCommGrpCat.{0}) => by ext; rfl
      snd_inr := fun (X Y : AddCommGrpCat.{0}) => by ext; rfl
      fst_inr := fun (X Y : AddCommGrpCat.{0}) => by ext; rfl
      snd_inl := fun (X Y : AddCommGrpCat.{0}) => by ext; rfl
      total := fun (X Y : AddCommGrpCat.{0}) => by
        apply AddMonoidHom.ext; intro x
        change ((x.1, 0) + (0, x.2) : X × Y) = x
        simp }

lemma mono_inj {X Y : AbAdd.cat.Obj} (f : AbAdd.cat.Hom X Y) (hf : IsMono AbAdd.cat f) :
    Function.Injective (f : X →+ Y) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have := hf (W := AddCommGrpCat.of (f : X →+ Y).ker) ((f : X →+ Y).ker.subtype) 0 (by
    apply AddMonoidHom.ext; intro w; exact (AddMonoidHom.mem_ker.mp w.2).trans (map_zero (f : X →+ Y)).symm)
  have h2 := congrArg (fun g : AddCommGrpCat.of (f : X →+ Y).ker →+ X => g ⟨x, hx⟩) this
  simpa using h2

lemma epi_surj {X Y : AbAdd.cat.Obj} (f : AbAdd.cat.Hom X Y) (hf : IsEpi AbAdd.cat f) :
    Function.Surjective (f : X →+ Y) := by
  have := hf (W := AddCommGrpCat.of (Y ⧸ (f : X →+ Y).range)) (QuotientAddGroup.mk' _) 0 (by
    apply AddMonoidHom.ext; intro w
    change (QuotientAddGroup.mk' (f : X →+ Y).range) (f w) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨w, rfl⟩)
  intro y
  have h2 := congrArg (fun g : Y →+ Y ⧸ (f : X →+ Y).range => g y) this
  simp only [AddMonoidHom.zero_apply] at h2
  change (QuotientAddGroup.mk' (f : X →+ Y).range) y = 0 at h2
  exact (QuotientAddGroup.eq_zero_iff _).mp h2

lemma ab_ker {X Y : AbAdd.cat.Obj} (f : AbAdd.cat.Hom X Y) :
    IsKernel AbAdd.cat (K := AddCommGrpCat.of (f : X →+ Y).ker) f (f : X →+ Y).ker.subtype := by
  refine ⟨?_, ?_⟩
  · apply AddMonoidHom.ext; intro w; exact AddMonoidHom.mem_ker.mp w.2
  · intro W g hg
    have hg' : ∀ w, (f : X →+ Y) (g w) = 0 := fun w => congrArg (fun h : W →+ Y => h w) hg
    refine ⟨((g : W →+ X).codRestrict (f : X →+ Y).ker (fun w => hg' w) : W →+ (f : X →+ Y).ker), ?_, ?_⟩
    · apply AddMonoidHom.ext; intro w; rfl
    · intro u hu
      apply AddMonoidHom.ext; intro w
      apply Subtype.ext
      exact congrArg (fun h : W →+ X => h w) hu

lemma ab_coker {X Y : AbAdd.cat.Obj} (f : AbAdd.cat.Hom X Y) :
    IsCokernel AbAdd.cat (Q := AddCommGrpCat.of (Y ⧸ (f : X →+ Y).range)) f
      (QuotientAddGroup.mk' (f : X →+ Y).range) := by
  refine ⟨?_, ?_⟩
  · apply AddMonoidHom.ext; intro w
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨w, rfl⟩
  · intro W g hg
    have hg' : ∀ x, (g : Y →+ W) ((f : X →+ Y) x) = 0 := fun x => congrArg (fun h : X →+ W => h x) hg
    refine ⟨(QuotientAddGroup.lift (f : X →+ Y).range (g : Y →+ W) (by
      rintro _ ⟨x, rfl⟩; exact hg' x) : (Y ⧸ (f : X →+ Y).range) →+ W), ?_, ?_⟩
    · apply AddMonoidHom.ext; intro w; rfl
    · intro u hu
      apply AddMonoidHom.ext; intro q
      induction q using QuotientAddGroup.induction_on with
      | H y => exact congrArg (fun h : Y →+ W => h y) hu

lemma ab_abelian : IsAbelian AbAdd := by
  refine ⟨fun f => ⟨_, _, ab_ker f⟩, fun f => ⟨_, _, ab_coker f⟩, ?_, ?_⟩
  · intro X Y f hf
    have hi := mono_inj f hf
    refine ⟨AddCommGrpCat.of (Y ⧸ (f : X →+ Y).range), QuotientAddGroup.mk' (f : X →+ Y).range, ?_⟩
    refine ⟨(ab_coker f).1, ?_⟩
    intro W g hg
    have hg' : ∀ w, g w ∈ (f : X →+ Y).range := fun w =>
      (QuotientAddGroup.eq_zero_iff _).mp (congrArg (fun h : W →+ AddCommGrpCat.of (Y ⧸ (f : X →+ Y).range) => h w) hg)
    let e := AddMonoidHom.ofInjective (f := (f : X →+ Y)) hi
    refine ⟨(e.symm.toAddMonoidHom.comp ((g : W →+ Y).codRestrict _ hg') : W →+ X), ?_, ?_⟩
    · apply AddMonoidHom.ext; intro w
      change (f : X →+ Y) (e.symm ⟨g w, hg' w⟩) = g w
      have := e.apply_symm_apply ⟨g w, hg' w⟩
      exact congrArg Subtype.val this
    · intro u hu
      apply AddMonoidHom.ext; intro w
      apply hi
      change (f : X →+ Y) (u w) = (f : X →+ Y) (e.symm ⟨g w, hg' w⟩)
      have := e.apply_symm_apply ⟨g w, hg' w⟩
      exact (congrArg (fun h : W →+ Y => h w) hu).trans (congrArg Subtype.val this).symm
  · intro X Y f hf
    have hs := epi_surj f hf
    refine ⟨AddCommGrpCat.of (f : X →+ Y).ker, (f : X →+ Y).ker.subtype, ?_⟩
    refine ⟨(ab_ker f).1, ?_⟩
    intro W g hg
    have hg' : (f : X →+ Y).ker ≤ (g : X →+ W).ker := by
      intro x hx
      exact congrArg (fun h : AddCommGrpCat.of (f : X →+ Y).ker →+ W => h ⟨x, hx⟩) hg
    let e := QuotientAddGroup.quotientKerEquivOfSurjective (f : X →+ Y) hs
    refine ⟨((QuotientAddGroup.lift _ (g : X →+ W) hg').comp e.symm.toAddMonoidHom : Y →+ W), ?_, ?_⟩
    · apply AddMonoidHom.ext; intro x
      change QuotientAddGroup.lift _ (g : X →+ W) hg' (e.symm ((f : X →+ Y) x)) = g x
      have : e.symm ((f : X →+ Y) x) = (x : X ⧸ (f : X →+ Y).ker) := by
        apply e.injective; rw [e.apply_symm_apply]; rfl
      rw [this]; rfl
    · intro u hu
      apply AddMonoidHom.ext; intro y
      obtain ⟨x, rfl⟩ := hs y
      have h1 := congrArg (fun h : X →+ W => h x) hu
      change u ((f : X →+ Y) x) = g x at h1
      change u ((f : X →+ Y) x) = QuotientAddGroup.lift _ (g : X →+ W) hg' (e.symm ((f : X →+ Y) x))
      have : e.symm ((f : X →+ Y) x) = (x : X ⧸ (f : X →+ Y).ker) := by
        apply e.injective; rw [e.apply_symm_apply]; rfl
      rw [this, h1]; rfl

lemma ab_nontriv : IsNonTrivial AbAdd := by
  refine ⟨AddCommGrpCat.of ℤ, fun h => ?_⟩
  have := congrArg (fun g : ℤ →+ ℤ => g 1) h
  simp at this


section Gen
variable {C : PreadditiveCat}

lemma eq_of_sub {X Y : C.Obj} (u v : C.Hom X Y) (h : C.add u (C.neg v) = C.zero X Y) : u = v := by
  have e1 : C.add u (C.zero X Y) = u := by rw [C.add_comm]; exact C.zero_add u
  have e2 : C.add (C.neg v) v = C.zero X Y := by rw [C.add_comm]; exact C.add_neg v
  rw [← e1, ← e2, ← C.add_assoc, h, C.zero_add]

lemma mono_of_zero {X Y : C.Obj} (h : C.Hom X Y)
    (H : ∀ {W : C.Obj} (t : C.Hom W X), C.comp h t = C.zero W Y → t = C.zero W X) : IsMono C h := by
  intro W u v huv
  apply eq_of_sub
  apply H
  rw [C.comp_add, huv, ← C.comp_add, C.add_neg, C.comp_zero]

lemma epi_of_zero {X Y : C.Obj} (h : C.Hom X Y)
    (H : ∀ {W : C.Obj} (t : C.Hom Y W), C.comp t h = C.zero X W → t = C.zero Y W) : IsEpi C h := by
  intro W u v huv
  apply eq_of_sub
  apply H
  rw [C.add_comp, huv, ← C.add_comp, C.add_neg, C.zero_comp]

lemma coker_epi {X Y Q : C.Obj} {f : C.Hom X Y} {q : C.Hom Y Q} (hq : IsCokernel C f q) :
    IsEpi C q := by
  intro W u v huv
  have h0 : C.comp (C.comp u q) f = C.zero X W := by rw [C.assoc, hq.1, C.comp_zero]
  obtain ⟨w, -, hw⟩ := hq.2 (C.comp u q) h0
  exact (hw u rfl).trans (hw v huv.symm).symm

lemma ker_mono {X Y K : C.Obj} {f : C.Hom X Y} {k : C.Hom K X} (hk : IsKernel C f k) :
    IsMono C k := by
  intro W u v huv
  have h0 : C.comp f (C.comp k u) = C.zero W Y := by rw [← C.assoc, hk.1, C.zero_comp]
  obtain ⟨w, -, hw⟩ := hk.2 (C.comp k u) h0
  exact (hw u rfl).trans (hw v huv.symm).symm

lemma epi_comp {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} (hf : IsEpi C f) (hg : IsEpi C g) :
    IsEpi C (C.comp g f) := by
  intro W u v huv
  rw [← C.assoc, ← C.assoc] at huv
  exact hg u v (hf _ _ huv)

lemma mono_comp {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} (hf : IsMono C f) (hg : IsMono C g) :
    IsMono C (C.comp g f) := by
  intro W u v huv
  rw [C.assoc, C.assoc] at huv
  exact hf u v (hg _ _ huv)

end Gen

section Abs
variable {A : AdditiveCat}

lemma abel_left3 (hA : IsAbelian A) {X Y K Z : A.cat.Obj} (f : A.cat.Hom X Y) (k : A.cat.Hom K X)
    (g : A.cat.Hom X Z) (hk : IsKernel A.cat f k) (hg : IsCokernel A.cat k g)
    (h : A.cat.Hom Z Y) (hh : A.cat.comp h g = f) : IsMono A.cat h := by
  let C := A.cat
  apply mono_of_zero
  intro W t ht
  obtain ⟨Z', e', he'⟩ := hA.2.1 t
  obtain ⟨h', hh', -⟩ := he'.2 h ht
  have hep : IsEpi C (C.comp e' g) := epi_comp (coker_epi hg) (coker_epi he')
  obtain ⟨W', s, hs⟩ := hA.2.2.2 _ hep
  have hfs : C.comp f s = C.zero W' Y := by
    rw [← hh, ← hh', C.assoc, C.assoc, ← C.assoc e' g s, hs.1, C.comp_zero]
  obtain ⟨s', hs', -⟩ := hk.2 s hfs
  have hgs : C.comp g s = C.zero W' Z := by
    rw [← hs', ← C.assoc, hg.1, C.zero_comp]
  obtain ⟨w, hw, -⟩ := hs.2 g hgs
  have hwe : C.comp w e' = C.id Z := by
    apply coker_epi hg
    rw [C.assoc, hw, C.id_comp]
  rw [← C.id_comp t, ← hwe, C.assoc, he'.1, C.comp_zero]

lemma abel_right3 (hA : IsAbelian A) {X Y Q Z : A.cat.Obj} (f : A.cat.Hom X Y) (q : A.cat.Hom Y Q)
    (m : A.cat.Hom Z Y) (hq : IsCokernel A.cat f q) (hm : IsKernel A.cat q m)
    (h : A.cat.Hom X Z) (hh : A.cat.comp m h = f) : IsEpi A.cat h := by
  let C := A.cat
  apply epi_of_zero
  intro W t ht
  obtain ⟨K', m', hm'⟩ := hA.1 t
  obtain ⟨h', hh', -⟩ := hm'.2 h ht
  have hmo : IsMono C (C.comp m m') := mono_comp (ker_mono hm') (ker_mono hm)
  obtain ⟨Q', s, hs⟩ := hA.2.2.1 _ hmo
  have hsf : C.comp s f = C.zero X Q' := by
    rw [← hh, ← hh', ← C.assoc, ← C.assoc, C.assoc s m m', hs.1, C.zero_comp]
  obtain ⟨s', hs', -⟩ := hq.2 s hsf
  have hsm : C.comp s m = C.zero Z Q' := by
    rw [← hs', C.assoc, hm.1, C.comp_zero]
  obtain ⟨w, hw, -⟩ := hs.2 m hsm
  have hmw : C.comp m' w = C.id Z := by
    apply ker_mono hm
    rw [← C.assoc, hw, C.comp_id]
  rw [← C.comp_id t, ← hmw, ← C.assoc, hm'.1, C.zero_comp]

lemma abel_bal (hA : IsAbelian A) : IsBalanced A := by
  intro X Y f hm he
  let C := A.cat
  obtain ⟨Z, g, hg⟩ := hA.2.2.1 f hm
  have g0 : g = C.zero Y Z := he _ _ (by rw [hg.1, C.zero_comp])
  obtain ⟨u, hu, -⟩ := hg.2 (C.id Y) (by rw [C.comp_id, g0])
  refine ⟨u, ?_, hu⟩
  apply hm
  rw [← C.assoc, hu, C.id_comp, C.comp_id]

lemma abel_iff (A : AdditiveCat) :
    IsAbelian A ↔ IsLeftAbelian A ∧ IsRightAbelian A ∧ IsBalanced A := by
  constructor
  · intro hA
    exact ⟨⟨hA.1, fun f k _ => hA.2.1 k, fun f k g hk hg h hh => abel_left3 hA f k g hk hg h hh⟩,
      ⟨hA.2.1, fun f q _ => hA.1 q, fun f q m hq hm h hh => abel_right3 hA f q m hq hm h hh⟩,
      abel_bal hA⟩
  · rintro ⟨hL, hR, hB⟩
    let C := A.cat
    refine ⟨hL.1, hR.1, ?_, ?_⟩
    · intro X Y f hf
      obtain ⟨Q, q, hq⟩ := hR.1 f
      obtain ⟨Z, m, hm⟩ := hR.2.1 f q hq
      obtain ⟨h, hh, -⟩ := hm.2 f hq.1
      have he : IsEpi C h := hR.2.2 f q m hq hm h hh
      have hmo : IsMono C h := by
        intro W u v huv
        apply hf
        rw [← hh, C.assoc, C.assoc, huv]
      obtain ⟨hi, hi1, hi2⟩ := hB h hmo he
      refine ⟨Q, q, hq.1, ?_⟩
      intro W g hg
      obtain ⟨u, hu, -⟩ := hm.2 g hg
      have hex : C.comp f (C.comp hi u) = g := by
        rw [← hh, C.assoc, ← C.assoc h hi u, hi2, C.id_comp, hu]
      exact ⟨C.comp hi u, hex, fun v hv => hf _ _ (hv.trans hex.symm)⟩
    · intro X Y f hf
      obtain ⟨K, k, hk⟩ := hL.1 f
      obtain ⟨Z, g, hg⟩ := hL.2.1 f k hk
      obtain ⟨h, hh, -⟩ := hg.2 f hk.1
      have hmo : IsMono C h := hL.2.2 f k g hk hg h hh
      have he : IsEpi C h := by
        intro W u v huv
        apply hf
        rw [← hh, ← C.assoc, ← C.assoc, huv]
      obtain ⟨hi, hi1, hi2⟩ := hB h hmo he
      refine ⟨K, k, hk.1, ?_⟩
      intro W g' hg'
      obtain ⟨u, hu, -⟩ := hg.2 g' hg'
      have hex : C.comp (C.comp u hi) f = g' := by
        rw [← hh, ← C.assoc, C.assoc u hi h, hi1, C.comp_id, hu]
      exact ⟨C.comp u hi, hex, fun v hv => hf _ _ (hv.trans hex.symm)⟩

end Abs

def TFp (A : AddCommGrpCat.{0}) : Prop := ∀ (n : ℕ) (x : A), n ≠ 0 → n • x = 0 → x = 0

abbrev TFCat : PreadditiveCat where
  Obj := {A : AddCommGrpCat.{0} // TFp A}
  Hom X Y := X.1 →+ Y.1
  id X := AddMonoidHom.id X.1
  comp g f := g.comp f
  id_comp f := by ext; rfl
  comp_id f := by ext; rfl
  assoc h g f := by ext; rfl
  zero X Y := 0
  add f g := f + g
  neg f := -f
  add_assoc f g h := add_assoc f g h
  add_comm f g := add_comm f g
  zero_add f := zero_add f
  add_neg f := add_neg_cancel f
  comp_add h f g := by ext; simp
  add_comp h₁ h₂ f := by ext; simp
  comp_zero h := by ext; simp
  zero_comp f := by ext; simp

lemma tf_prod (X Y : AddCommGrpCat.{0}) (hX : TFp X) (hY : TFp Y) : TFp (AddCommGrpCat.of (X × Y)) := by
  intro n x hn hx
  have h1 := congrArg Prod.fst hx
  have h2 := congrArg Prod.snd hx
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero] at h1 h2
  exact Prod.ext (hX n _ hn h1) (hY n _ hn h2)

abbrev TFAdd : AdditiveCat where
  cat := TFCat
  zeroObj :=
    { zeroObj := ⟨AddCommGrpCat.of PUnit, fun _ _ _ _ => rfl⟩
      from_zero := fun X f => by
        ext x; change f x = 0; rw [show x = 0 from rfl]; exact AddMonoidHom.map_zero f
      to_zero := fun X f => by ext x }
  biproducts :=
    { biprod := fun X Y => ⟨AddCommGrpCat.of (X.1 × Y.1), tf_prod X.1 Y.1 X.2 Y.2⟩
      inl := fun X Y => AddMonoidHom.inl X.1 Y.1
      inr := fun X Y => AddMonoidHom.inr X.1 Y.1
      fst := fun X Y => AddMonoidHom.fst X.1 Y.1
      snd := fun X Y => AddMonoidHom.snd X.1 Y.1
      fst_inl := fun X Y => by ext; rfl
      snd_inr := fun X Y => by ext; rfl
      fst_inr := fun X Y => by ext; rfl
      snd_inl := fun X Y => by ext; rfl
      total := fun X Y => by
        apply AddMonoidHom.ext; intro x
        change ((x.1, 0) + (0, x.2) : X.1 × Y.1) = x
        simp }

def satG {Y : Type} [AddCommGroup Y] (S : AddSubgroup Y) : AddSubgroup Y where
  carrier := {y | ∃ n : ℕ, n ≠ 0 ∧ n • y ∈ S}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    refine ⟨n * m, Nat.mul_ne_zero hn hm, ?_⟩
    rw [smul_add, mul_comm n m, mul_smul, mul_comm m n, mul_smul]
    exact S.add_mem (S.nsmul_mem ha m) (S.nsmul_mem hb n)
  neg_mem' := by
    rintro a ⟨n, hn, ha⟩
    exact ⟨n, hn, by rw [smul_neg]; exact S.neg_mem ha⟩

lemma tf_quot (Y : AddCommGrpCat.{0}) (S : AddSubgroup Y) :
    TFp (AddCommGrpCat.of (Y ⧸ satG S)) := by
  intro n x hn hx
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    change ((n • y : Y) : Y ⧸ satG S) = 0 at hx
    rw [QuotientAddGroup.eq_zero_iff] at hx
    obtain ⟨m, hm, hy⟩ := hx
    rw [← mul_smul] at hy
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨m * n, Nat.mul_ne_zero hm hn, hy⟩

abbrev cokObj {X Y : TFCat.Obj} (f : TFCat.Hom X Y) : TFCat.Obj :=
  ⟨AddCommGrpCat.of (Y.1 ⧸ satG (f : X.1 →+ Y.1).range), tf_quot Y.1 _⟩

lemma tf_coker {X Y : TFAdd.cat.Obj} (f : TFAdd.cat.Hom X Y) :
    IsCokernel TFAdd.cat (Q := cokObj f) f (QuotientAddGroup.mk' (satG (f : X.1 →+ Y.1).range)) := by
  refine ⟨?_, ?_⟩
  · apply AddMonoidHom.ext; intro w
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨1, one_ne_zero, by simp⟩
  · intro W g hg
    have hg' : ∀ x, (g : Y.1 →+ W.1) ((f : X.1 →+ Y.1) x) = 0 :=
      fun x => congrArg (fun h : X.1 →+ W.1 => h x) hg
    have hle : satG (f : X.1 →+ Y.1).range ≤ (g : Y.1 →+ W.1).ker := by
      rintro y ⟨n, hn, x, hx⟩
      apply W.2 n _ hn
      rw [← map_nsmul, ← hx]; exact hg' x
    refine ⟨(QuotientAddGroup.lift _ (g : Y.1 →+ W.1) hle : (Y.1 ⧸ satG (f : X.1 →+ Y.1).range) →+ W.1), ?_, ?_⟩
    · apply AddMonoidHom.ext; intro w; rfl
    · intro u hu
      apply AddMonoidHom.ext; intro q
      induction q using QuotientAddGroup.induction_on with
      | H y => exact congrArg (fun h : Y.1 →+ W.1 => h y) hu

lemma tf_ker_tf {X Y : TFCat.Obj} (f : TFCat.Hom X Y) : TFp (AddCommGrpCat.of (f : X.1 →+ Y.1).ker) := by
  intro n x hn hx
  apply Subtype.ext
  exact X.2 n _ hn (congrArg Subtype.val hx)

abbrev kerObj {X Y : TFCat.Obj} (f : TFCat.Hom X Y) : TFCat.Obj :=
  ⟨AddCommGrpCat.of (f : X.1 →+ Y.1).ker, tf_ker_tf f⟩

lemma tf_ker {X Y : TFAdd.cat.Obj} (f : TFAdd.cat.Hom X Y) :
    IsKernel TFAdd.cat (K := kerObj f) f (f : X.1 →+ Y.1).ker.subtype := by
  refine ⟨?_, ?_⟩
  · apply AddMonoidHom.ext; intro w; exact AddMonoidHom.mem_ker.mp w.2
  · intro W g hg
    have hg' : ∀ w, (f : X.1 →+ Y.1) (g w) = 0 := fun w => congrArg (fun h : W.1 →+ Y.1 => h w) hg
    refine ⟨((g : W.1 →+ X.1).codRestrict (f : X.1 →+ Y.1).ker (fun w => hg' w) :
      W.1 →+ (f : X.1 →+ Y.1).ker), ?_, ?_⟩
    · apply AddMonoidHom.ext; intro w; rfl
    · intro u hu
      apply AddMonoidHom.ext; intro w
      apply Subtype.ext
      exact congrArg (fun h : W.1 →+ X.1 => h w) hu

abbrev ZObj : TFCat.Obj := ⟨AddCommGrpCat.of ℤ, by
  intro n x hn hx
  change (n : ℕ) • (x : ℤ) = 0 at hx
  rw [nsmul_eq_mul, mul_eq_zero] at hx
  rcases hx with h | h
  · exact absurd (by exact_mod_cast h) hn
  · exact h⟩

lemma tf_mono_inj {X Y : TFAdd.cat.Obj} (f : TFAdd.cat.Hom X Y) (hf : IsMono TFAdd.cat f) :
    Function.Injective (f : X.1 →+ Y.1) := by
  intro a b hab
  have := hf (W := ZObj) (zmultiplesHom X.1 a) (zmultiplesHom X.1 b) (by
    apply AddMonoidHom.ext_int
    change (f : X.1 →+ Y.1) ((1 : ℤ) • a) = (f : X.1 →+ Y.1) ((1 : ℤ) • b)
    simpa using hab)
  have h2 := congrArg (fun g : ℤ →+ X.1 => g 1) this
  simpa using h2

lemma tf_left3 {X Y K Z : TFAdd.cat.Obj} (f : TFAdd.cat.Hom X Y) (k : TFAdd.cat.Hom K X)
    (g : TFAdd.cat.Hom X Z) (hk : IsKernel TFAdd.cat f k) (hg : IsCokernel TFAdd.cat k g)
    (h : TFAdd.cat.Hom Z Y) (hh : TFAdd.cat.comp h g = f) : IsMono TFAdd.cat h := by
  have hinj : Function.Injective (h : Z.1 →+ Y.1) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    -- z is in the saturation of range g
    have hp : (QuotientAddGroup.mk' (satG (g : X.1 →+ Z.1).range) : Z.1 →+ _) = 0 := by
      have := coker_epi hg (W := cokObj g) (QuotientAddGroup.mk' (satG (g : X.1 →+ Z.1).range)) 0
        (tf_coker g).1
      exact this
    have hz' : z ∈ satG (g : X.1 →+ Z.1).range :=
      (QuotientAddGroup.eq_zero_iff _).mp (congrArg (fun φ : Z.1 →+ _ => φ z) hp)
    obtain ⟨n, hn, x, hx⟩ := hz'
    have hfx : (f : X.1 →+ Y.1) x = 0 := by
      rw [← hh]; change (h : Z.1 →+ Y.1) ((g : X.1 →+ Z.1) x) = 0
      rw [hx, map_nsmul, hz, smul_zero]
    obtain ⟨u, hu, -⟩ := hk.2 (W := ZObj) (zmultiplesHom X.1 x) (by
      apply AddMonoidHom.ext_int
      change (f : X.1 →+ Y.1) ((1 : ℤ) • x) = 0
      simpa using hfx)
    have hxk : (k : K.1 →+ X.1) (u 1) = x := by
      have := congrArg (fun φ : ℤ →+ X.1 => φ 1) hu
      simpa using this
    have hgx : (g : X.1 →+ Z.1) x = 0 := by
      rw [← hxk]; exact congrArg (fun φ : K.1 →+ Z.1 => φ (u 1)) hg.1
    exact Z.2 n z hn (hx.symm.trans hgx)
  intro W u v huv
  apply AddMonoidHom.ext; intro w
  exact hinj (congrArg (fun φ : W.1 →+ Y.1 => φ w) huv)

lemma tf_right3 {X Y Q Z : TFAdd.cat.Obj} (f : TFAdd.cat.Hom X Y) (q : TFAdd.cat.Hom Y Q)
    (m : TFAdd.cat.Hom Z Y) (hq : IsCokernel TFAdd.cat f q) (hm : IsKernel TFAdd.cat q m)
    (h : TFAdd.cat.Hom X Z) (hh : TFAdd.cat.comp m h = f) : IsEpi TFAdd.cat h := by
  have hminj := tf_mono_inj m (ker_mono hm)
  obtain ⟨p', hp', -⟩ := hq.2 (W := cokObj f) (QuotientAddGroup.mk' (satG (f : X.1 →+ Y.1).range))
    (tf_coker f).1
  intro W u v huv
  apply AddMonoidHom.ext; intro z
  have hqz : (q : Y.1 →+ Q.1) ((m : Z.1 →+ Y.1) z) = 0 :=
    congrArg (fun φ : Z.1 →+ Q.1 => φ z) hm.1
  have hs : (m : Z.1 →+ Y.1) z ∈ satG (f : X.1 →+ Y.1).range := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    have := congrArg (fun φ : Y.1 →+ _ => φ ((m : Z.1 →+ Y.1) z)) hp'
    change (p' : Q.1 →+ _) ((q : Y.1 →+ Q.1) ((m : Z.1 →+ Y.1) z)) = _ at this
    rw [hqz, map_zero] at this
    exact this.symm
  obtain ⟨n, hn, x, hx⟩ := hs
  have hnz : n • z = (h : X.1 →+ Z.1) x := by
    apply hminj
    rw [map_nsmul, ← hx, ← hh]; rfl
  have e := congrArg (fun φ : X.1 →+ W.1 => φ x) huv
  change (u : Z.1 →+ W.1) ((h : X.1 →+ Z.1) x) = (v : Z.1 →+ W.1) ((h : X.1 →+ Z.1) x) at e
  rw [← hnz, map_nsmul, map_nsmul] at e
  have : n • ((u : Z.1 →+ W.1) z - (v : Z.1 →+ W.1) z) = 0 := by rw [smul_sub, e, sub_self]
  exact sub_eq_zero.mp (W.2 n _ hn this)

lemma tf_left : IsLeftAbelian TFAdd :=
  ⟨fun f => ⟨_, _, tf_ker f⟩, fun _ k _ => ⟨_, _, tf_coker k⟩,
    fun f k g hk hg h hh => tf_left3 f k g hk hg h hh⟩

lemma tf_right : IsRightAbelian TFAdd :=
  ⟨fun f => ⟨_, _, tf_coker f⟩, fun _ q _ => ⟨_, _, tf_ker q⟩,
    fun f q m hq hm h hh => tf_right3 f q m hq hm h hh⟩

lemma tf_not_abel : ¬ IsAbelian TFAdd := by
  intro hA
  let f2 : TFAdd.cat.Hom ZObj ZObj := zmultiplesHom ℤ 2
  have hf2 : ∀ n : ℤ, (f2 : ℤ →+ ℤ) n = 2 * n := fun n => by
    change n • (2 : ℤ) = 2 * n
    rw [smul_eq_mul, mul_comm]
  have he : IsEpi TFAdd.cat f2 := by
    intro W u v huv
    apply AddMonoidHom.ext_int
    have e := congrArg (fun φ : ℤ →+ W.1 => φ 1) huv
    change (u : ℤ →+ W.1) ((f2 : ℤ →+ ℤ) 1) = (v : ℤ →+ W.1) ((f2 : ℤ →+ ℤ) 1) at e
    rw [hf2, show (2 : ℤ) * 1 = (2 : ℕ) • (1 : ℤ) by norm_num, map_nsmul, map_nsmul] at e
    have : (2 : ℕ) • ((u : ℤ →+ W.1) 1 - (v : ℤ →+ W.1) 1) = 0 := by rw [smul_sub, e, sub_self]
    exact sub_eq_zero.mp (W.2 2 _ (by norm_num) this)
  obtain ⟨W, g, hg⟩ := hA.2.2.2 f2 he
  have g0 : TFAdd.cat.comp (TFAdd.cat.id ZObj) g = TFAdd.cat.zero W ZObj := by
    apply AddMonoidHom.ext; intro w
    have := congrArg (fun φ : W.1 →+ ℤ => φ w) hg.1
    change (f2 : ℤ →+ ℤ) ((g : W.1 →+ ℤ) w) = 0 at this
    rw [hf2] at this
    change (g : W.1 →+ ℤ) w = 0
    have h3 : (2 : ℤ) * ((g : W.1 →+ ℤ) w) = 0 := this
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  obtain ⟨u, hu, -⟩ := hg.2 _ g0
  have := congrArg (fun φ : ℤ →+ ℤ => φ 1) hu
  change (u : ℤ →+ ℤ) ((f2 : ℤ →+ ℤ) 1) = 1 at this
  rw [hf2, mul_one] at this
  have h2 : (u : ℤ →+ ℤ) 2 = (u : ℤ →+ ℤ) 1 + (u : ℤ →+ ℤ) 1 := by rw [← map_add]; norm_num
  have h4 : (u : ℤ →+ ℤ) 2 = 1 := this
  have h5 : (2 : ℤ) ∣ 1 := ⟨(u : ℤ →+ ℤ) 1, by rw [two_mul, ← h2, h4]⟩
  norm_num at h5

end OMA.P408113

open OMA.S_mo_408113 OMA.P408113 in
theorem OMA.solution : type_of% @OMA.S_mo_408113.main :=
  ⟨abel_iff, ⟨AbAdd, ab_abelian, ab_nontriv⟩, ⟨TFAdd, tf_left, tf_right, tf_not_abel⟩⟩
