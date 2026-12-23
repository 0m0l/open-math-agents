import OMAStatements.S_mo_496693
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Abel

namespace OMA.Mo496693
open OMA.S_mo_496693
universe u

variable {C D : PreaddCat.{u}}
local instance homAdd {X Y : C.Obj} : Add (C.Hom X Y) := ⟨C.add⟩
local instance homNeg {X Y : C.Obj} : Neg (C.Hom X Y) := ⟨C.neg⟩
local instance homZero {X Y : C.Obj} : Zero (C.Hom X Y) := ⟨C.zero X Y⟩

local instance homGroup {X Y : C.Obj} : AddCommGroup (C.Hom X Y) :=
  { AddGroup.ofLeftAxioms C.add_assoc C.zero_add C.neg_add_cancel with
    add_comm := C.add_comm }

private def q0 {X Y Z : C.Obj} (g : C.Hom Y Z) : C.Hom X Y →+ C.Hom X Z :=
  AddMonoidHom.mk' (fun f => C.comp f g) (fun f f' => C.add_comp f f' g)

private def q1 {X Y Z : C.Obj} (f : C.Hom X Y) : C.Hom Y Z →+ C.Hom X Z :=
  AddMonoidHom.mk' (fun g => C.comp f g) (fun g g' => C.comp_add f g g')

private theorem q2 {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp (0 : C.Hom X Y) g = 0 := (q0 g).map_zero
private theorem q3 {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp f (0 : C.Hom Y Z) = 0 := (q1 f).map_zero
private theorem q4 {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp (C.zero X Y) g = 0 := (q0 g).map_zero
private theorem q5 {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.zero Y Z) = 0 := (q1 f).map_zero
private theorem q6 {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp (-f) g = -(C.comp f g) := (q0 g).map_neg f
private theorem q7 {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp f (-g) = -(C.comp f g) := (q1 f).map_neg g
private theorem q8 {X Y Z : C.Obj} (f f' : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp (f + f') g = C.comp f g + C.comp f' g := C.add_comp f f' g
private theorem q9 {X Y Z : C.Obj} (f : C.Hom X Y) (g g' : C.Hom Y Z) :
    C.comp f (g + g') = C.comp f g + C.comp f g' := C.comp_add f g g'

private theorem q10 (T : AddFunctor C D) (X Y : C.Obj) :
    T.map (C.zero X Y) = D.zero (T.obj X) (T.obj Y) :=
  (AddMonoidHom.mk' (fun f : C.Hom X Y => T.map f) (fun f g => T.map_add f g)).map_zero

private theorem q11 {A B M T : C.Obj} (b : Biproduct C A B M) (f g : C.Hom M T)
    (hl : C.comp b.inl f = C.comp b.inl g) (hr : C.comp b.inr f = C.comp b.inr g) : f = g := by
  have ht : C.comp b.fst b.inl + C.comp b.snd b.inr = C.id M := b.total
  rw [← C.id_comp f, ← C.id_comp g, ← ht]
  simp only [q8, C.comp_assoc, hl, hr]

private theorem q12 {A B M T : C.Obj} (b : Biproduct C A B M) (f : C.Hom T M)
    (hf : C.comp f b.snd = 0) : C.comp f (C.comp b.fst b.inl) = f := by
  have ht : C.comp b.fst b.inl + C.comp b.snd b.inr = C.id M := b.total
  conv_rhs => rw [← C.comp_id f, ← ht]
  simp only [q9, ← C.comp_assoc, hf, q2, add_zero]
private theorem q13 {P A : CochainComplex C} {f : ChainMap P A}
    (H : ChainHomotopy f (zeroChainMap P A)) {i j k : Int}
    (h : i + 1 = j) (h' : j + 1 = k) :
    (C.comp (H.h h) (A.d h)) + (C.comp (P.d h') (H.h h')) = f.f j := by
  have hh : (C.comp (H.h h) (A.d h)) + (C.comp (P.d h') (H.h h')) =
      f.f j + -(0 : C.Hom (P.obj j) (A.obj j)) := H.homotopy h h'
  simpa only [neg_zero, add_zero] using hh

private def q14 {P A : CochainComplex C} {f : ChainMap P A}
    (b : ∀ {i j : Int}, i + 1 = j → C.Hom (P.obj j) (A.obj i))
    (hb : ∀ {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k),
      (C.comp (b h) (A.d h)) + (C.comp (P.d h') (b h')) = f.f j) :
    ChainHomotopy f (zeroChainMap P A) where
  h := b
  homotopy {i j k} h h' := by
    change (C.comp (b h) (A.d h)) + (C.comp (P.d h') (b h')) = f.f j + -(0 : C.Hom (P.obj j) (A.obj j))
    rw [neg_zero, add_zero, hb h h']

private theorem q15 {A : CochainComplex C} (ha : IsAcyclic C A)
    {Q : C.Obj} (hq : IsProjective C Q) {i j k : Int}
    (h : i + 1 = j) (h' : j + 1 = k) (r : C.Hom Q (A.obj j))
    (hr : (C.comp r (A.d h')) = 0) : ∃ t : C.Hom Q (A.obj i), (C.comp t (A.d h)) = r := by
  obtain ⟨Z, ι, p, hk, hp, hd⟩ := ha h h'
  obtain ⟨v, hv, _⟩ := hk.2 r hr
  obtain ⟨t, ht⟩ := hq p hp v
  exact ⟨t, by rw [← hd, ← C.comp_assoc, ht, hv]⟩

private theorem q16 {P : CochainComplex C} (S : SemiProjFiltration C P) :
    IsKProjective C P := by
  classical
  intro A ha f
  let fS (n : Nat) := compChainMap (S.toP n) f
  let H (n : Nat) := ChainHomotopy (fS n) (zeroChainMap (S.F n) A)
  have fcomm (n : Nat) (i : Int) :
      (C.comp ((S.step n).f i) ((fS (n+1)).f i)) = (fS n).f i := by
    change (C.comp ((S.step n).f i) (C.comp ((S.toP (n+1)).f i) (f.f i))) = _
    rw [← C.comp_assoc, (S.exhaustive i).comm n]
    rfl
  have base : H 0 := by
    apply q14 (fun {_ _} _ => 0)
    intro i j k h h'
    rw [q2, q3, add_zero]
    rw [← C.id_comp ((fS 0).f j), S.base_zero]
    exact (q2 ((fS 0).f j)).symm
  have extend (n : Nat) (old : H n) :
      ∃ next : H (n+1), ∀ {i j : Int} (h : i + 1 = j),
        (C.comp ((S.step n).f j) (next.h h)) = old.h h := by
    let B := S.F (n+1)
    let b := S.split n
    let a : ∀ {i j : Int}, i + 1 = j → C.Hom (B.obj j) (A.obj i) :=
      fun {_ j} h => (C.comp (b j).fst (old.h h))
    have la {i j : Int} (h : i + 1 = j) :
        (C.comp (b j).inl (a h)) = old.h h := by
      change (C.comp (b j).inl (C.comp (b j).fst (old.h h))) = _
      rw [← C.comp_assoc, (b j).inl_fst, C.id_comp]
    have ld {i j : Int} (h : i + 1 = j) :
        (C.comp (b i).inl (B.d h)) = (C.comp ((S.F n).d h) (b j).inl) := by
      simpa only [b, B, S.split_inl] using (S.step n).comm h
    have zd {i j : Int} (h : i + 1 = j) : (C.comp (B.d h) (b j).snd) = 0 := by
      apply q11 (b i)
      · rw [← C.comp_assoc, ld h, C.comp_assoc, (b j).inl_snd, q5, q3]
      · rw [q3]
        exact S.diff_quot_zero n h
    -- The defect of the extended homotopy factors through the projective complement.
    let r {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k) :=
      (fS (n+1)).f j + -((C.comp (a h) (A.d h)) + (C.comp (B.d h') (a h')))
    have lr {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k) :
        (C.comp (b j).inl (r h h')) = 0 := by
      dsimp only [r]
      simp only [q9, q7, ← C.comp_assoc, la, ld]
      rw [C.comp_assoc ((S.F n).d h'), la, q13 old h h']
      rw [S.split_inl, fcomm n j, add_neg_cancel]
    have rr {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k) :
        (C.comp (b j).inr (C.comp (r h h') (A.d h'))) = 0 := by
      have h'' : k + 1 = k + 1 := rfl
      have dr : (C.comp (r h h') (A.d h')) = (C.comp (B.d h') (r h' h'')) := by
        dsimp only [r]
        simp only [q8, q6, q9, q7, C.comp_assoc]
        rw [(fS (n+1)).comm h']
        rw [A.d_comp_d, q5, zero_add]
        rw [← C.comp_assoc (B.d h') (B.d h''), B.d_comp_d, q4, add_zero]
      rw [dr]
      have hd := q12 (b k) (B.d h') (zd h')
      rw [← hd]
      simp only [C.comp_assoc, lr, q3]
    let hp (i : Int) := (show i + 1 + 1 = (i + 1) + 1 from rfl)
    have lifts (i : Int) :
        ∃ t : C.Hom (S.Q n (i+1)) (A.obj i),
          (C.comp t (A.d (rfl : i+1=i+1))) = (C.comp (b (i+1)).inr (r rfl (hp i))) :=
      q15 ha (S.Q_proj n (i+1)) rfl (hp i) _ (by rw [C.comp_assoc]; exact rr rfl (hp i))
    choose t ht using lifts
    let t' {i j : Int} (h : i + 1 = j) : C.Hom (S.Q n j) (A.obj i) :=
      h ▸ t i
    have ht' {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k) :
        (C.comp (t' h) (A.d h)) = (C.comp (b j).inr (r h h')) := by
      subst j
      subst k
      exact ht i
    let next : H (n+1) := q14
      (fun {_ j} h => a h + (C.comp (b j).snd (t' h))) (by
        intro i j k h h'
        change (C.comp (a h + (C.comp (b j).snd (t' h))) (A.d h)) +
          (C.comp (B.d h') (a h' + (C.comp (b k).snd (t' h')))) = _
        have hr : r h h' = (C.comp (b j).snd (C.comp (t' h) (A.d h))) := by
          apply q11 (b j)
          · rw [lr, ← C.comp_assoc, (b j).inl_snd, q4]
          · rw [← C.comp_assoc, (b j).inr_snd, C.id_comp, ht']
        rw [q8, q9, ← C.comp_assoc (B.d h') (b k).snd (t' h'), zd, q2, add_zero, C.comp_assoc (b j).snd, ← hr]
        dsimp only [r]
        abel)
    refine ⟨next, ?_⟩
    intro i j h
    change (C.comp ((S.step n).f j) (a h + (C.comp (b j).snd (t' h)))) = _
    rw [← S.split_inl, q9, la, ← C.comp_assoc, (b j).inl_snd, q4, add_zero]
  -- Descend the compatible homotopies along the degreewise colimits.
  let allH : (n : Nat) → H n := Nat.rec base (fun n old => Classical.choose (extend n old))
  have compatible (n : Nat) {i j : Int} (h : i + 1 = j) :
      (C.comp ((S.step n).f j) ((allH (n+1)).h h)) = (allH n).h h :=
    Classical.choose_spec (extend n (allH n)) h
  have desc {i j : Int} (h : i + 1 = j) :
      ∃ v : C.Hom (P.obj j) (A.obj i),
        ∀ n, (C.comp ((S.toP n).f j) v) = (allH n).h h :=
    (S.exhaustive j).exists_desc _ (fun n => compatible n h)
  let v {i j : Int} (h : i + 1 = j) := Classical.choose (desc h)
  have hv {i j : Int} (h : i + 1 = j) (n : Nat) :
      (C.comp ((S.toP n).f j) (v h)) = (allH n).h h := Classical.choose_spec (desc h) n
  refine ⟨q14 (fun {_ _} h => v h) ?_⟩
  intro i j k h h'
  apply (S.exhaustive j).uniq
  intro n
  rw [q9, ← C.comp_assoc, hv, ← C.comp_assoc, (S.toP n).comm h', C.comp_assoc, hv]
  exact q13 (allH n) h h'

private def q17 (T : AddFunctor C D) {U V : CochainComplex C} (f : ChainMap U V) :
    ChainMap (mapComplex T U) (mapComplex T V) where
  f k := T.map (f.f k)
  comm h := by
    change D.comp (T.map (f.f _)) (T.map (V.d h)) =
      D.comp (T.map (U.d h)) (T.map (f.f _))
    rw [← T.map_comp, ← T.map_comp, f.comm]

private def q18 (T : AddFunctor C D) {U V W : C.Obj} (b : Biproduct C U V W) :
    Biproduct D (T.obj U) (T.obj V) (T.obj W) where
  inl := T.map b.inl
  inr := T.map b.inr
  fst := T.map b.fst
  snd := T.map b.snd
  inl_fst := by rw [← T.map_comp, b.inl_fst, T.map_id]
  inr_snd := by rw [← T.map_comp, b.inr_snd, T.map_id]
  inl_snd := by rw [← T.map_comp, b.inl_snd, q10]
  inr_fst := by rw [← T.map_comp, b.inr_fst, q10]
  total := by rw [← T.map_comp, ← T.map_comp, ← T.map_add, b.total, T.map_id]

private def q19 (T : AddFunctor C D) (hc : PreservesSeqColimits T)
    (hp : ∀ Q : C.Obj, IsProjective C Q → IsProjective D (T.obj Q))
    {P : CochainComplex C} (S : SemiProjFiltration C P) :
    SemiProjFiltration D (mapComplex T P) where
  F n := mapComplex T (S.F n)
  step n := q17 T (S.step n)
  toP n := q17 T (S.toP n)
  base_zero k := by
    change D.id (T.obj ((S.F 0).obj k)) = _
    rw [← T.map_id, S.base_zero, q10]
    rfl
  exhaustive k := hc _ _ _ (S.exhaustive k)
  Q n k := T.obj (S.Q n k)
  Q_proj n k := hp _ (S.Q_proj n k)
  split n k := q18 T (S.split n k)
  split_inl n k := congrArg (fun f => T.map f) (S.split_inl n k)
  diff_quot_zero n {i j} h := by
    change D.comp (T.map (S.split n i).inr) (D.comp (T.map ((S.F (n+1)).d h)) (T.map (S.split n j).snd)) = _
    rw [← T.map_comp, ← T.map_comp, S.diff_quot_zero, q10]

private theorem q20 {U V W T : C.Obj} (b : Biproduct C U V W)
    (x : C.Hom T U) (y : C.Hom T V) :
    (C.comp ((C.comp x b.inl) + (C.comp y b.inr)) b.fst) = x := by
  rw [q8, C.comp_assoc, C.comp_assoc, b.inl_fst, b.inr_fst,
    C.comp_id, q5, add_zero]

private theorem q21 {U V W T : C.Obj} (b : Biproduct C U V W)
    (x : C.Hom T U) (y : C.Hom T V) :
    (C.comp ((C.comp x b.inl) + (C.comp y b.inr)) b.snd) = y := by
  rw [q8, C.comp_assoc, C.comp_assoc, b.inl_snd, b.inr_snd,
    C.comp_id, q5, zero_add]

private def q22 {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a i : Int} (h : a + 1 = i) :
    Biproduct C (X.obj i) (Y.obj a) (M.obj a) :=
  h ▸ m.biprod a

private theorem q23 {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a i : Int} (h : a + 1 = i) :
    (q22 m h).inr = (m.biprod a).inr := by
  subst i
  rfl

private theorem q24 {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a i : Int} (h : a + 1 = i) :
    (q22 m h).snd = (m.biprod a).snd := by
  subst i
  rfl

private def q25 {X Y : CochainComplex C} (s : ChainMap X Y)
    {i b : Int} (e : b = i) : C.Hom (X.obj i) (Y.obj b) :=
  e ▸ s.f b

private theorem q26 {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a b i j : Int} (ha : a + 1 = i) (hb : b + 1 = j)
    (h : a + 1 = b) (h' : i + 1 = j) :
    (C.comp (q22 m ha).inl (M.d h)) =
      (C.comp (-(X.d h')) (q22 m hb).inl) + (C.comp (q25 s (h.symm.trans ha)) (q22 m hb).inr) := by
  subst i
  subst b
  subst j
  exact m.d_inl rfl

private theorem q27 {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a b i j : Int} (ha : a + 1 = i) (hb : b + 1 = j)
    (h : a + 1 = b) :
    (C.comp (q22 m ha).inr (M.d h)) = (C.comp (Y.d h) (q22 m hb).inr) := by
  subst i
  subst b
  subst j
  exact m.d_inr rfl

private theorem q28 {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a b i j : Int} (ha : a + 1 = i) (hb : b + 1 = j)
    (h : a + 1 = b) (h' : i + 1 = j) :
    (C.comp (M.d h) (q22 m hb).fst) = (C.comp (q22 m ha).fst (-(X.d h'))) := by
  apply q11 (q22 m ha)
  · rw [← C.comp_assoc, q26 m ha hb h h', q20, ← C.comp_assoc,
      (q22 m ha).inl_fst, C.id_comp]
  · rw [← C.comp_assoc, q27 m ha hb h, C.comp_assoc,
      (q22 m hb).inr_fst, q5, ← C.comp_assoc,
      (q22 m ha).inr_fst, q4]

private theorem q29 {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a b i j : Int} (ha : a + 1 = i) (hb : b + 1 = j)
    (h : a + 1 = b) (h' : i + 1 = j) :
    (C.comp (M.d h) (q22 m hb).snd) =
      (C.comp (q22 m ha).fst (q25 s (h.symm.trans ha))) + (C.comp (q22 m ha).snd (Y.d h)) := by
  apply q11 (q22 m ha)
  · rw [← C.comp_assoc, q26 m ha hb h h', q21, q9,
      ← C.comp_assoc, ← C.comp_assoc, (q22 m ha).inl_fst,
      (q22 m ha).inl_snd, C.id_comp, q4, add_zero]
  · rw [← C.comp_assoc, q27 m ha hb h, C.comp_assoc, (q22 m hb).inr_snd,
      C.comp_id, q9, ← C.comp_assoc, ← C.comp_assoc,
      (q22 m ha).inr_fst, (q22 m ha).inr_snd, q4, C.id_comp, zero_add]

private theorem q30 (i : Int) : i - 1 + 1 = i := by omega
private theorem q31 {i j : Int} (h : i + 1 = j) : (i - 1) + 1 = j - 1 := by omega

private abbrev q32 (M : CochainComplex C) : CochainComplex C where
  obj i := M.obj (i - 1)
  d h := -(M.d (q31 h))
  d_comp_d {i j k} h h' := by
    rw [q6, q7, neg_neg]
    exact M.d_comp_d (q31 h) (q31 h')


private theorem q33 {j : Int} {T : Sort*} (F : ∀ i : Int, i + 1 = j → T)
    {a b : Int} (ha : a + 1 = j) (hb : b + 1 = j) : F a ha = F b hb := by
  have e : b = a := by omega
  subst b
  rfl

private theorem q34 {P X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) (hp : IsKProjective C P) (hm : IsAcyclic C M)
    (g : ChainMap P Y) :
    ∃ f : ChainMap P X, Nonempty (ChainHomotopy (compChainMap f s) g) := by
  let G : ChainMap P M :=
    { f := fun j => (C.comp (g.f j) (m.biprod j).inr)
      comm := by
        intro i j h
        rw [C.comp_assoc, m.d_inr, ← C.comp_assoc, g.comm, C.comp_assoc] }
  obtain ⟨H⟩ := hp M hm G
  let α {i j : Int} (h : i+1=j) := (C.comp (H.h h) (q22 m h).fst)
  let β {i j : Int} (h : i+1=j) := (C.comp (H.h h) (m.biprod i).snd)
  let F (j : Int) := α (q30 j)
  have f_eq {i j : Int} (h : i+1=j) : F j = α h :=
    q33 (fun _ q => α q) (q30 j) h
  have proj_fst {i j k : Int} (h : i+1=j) (h' : j+1=k) :
      -(C.comp (α h) (X.d h')) + (C.comp (P.d h') (α h')) = 0 := by
    have hh := congrArg (fun z => (C.comp z (q22 m h').fst)) (q13 H h h')
    change (C.comp ((C.comp (H.h h) (M.d h)) + (C.comp (P.d h') (H.h h'))) (q22 m h').fst) =
      (C.comp (C.comp (g.f j) (m.biprod j).inr) (q22 m h').fst) at hh
    rw [← q23 m h'] at hh
    simp only [q8, C.comp_assoc, q28 m h h' h h', (q22 m h').inr_fst,
      q5] at hh
    simpa only [α, C.comp_assoc, q7] using hh
  have proj_snd {i j k : Int} (h : i+1=j) (h' : j+1=k) :
      (C.comp (α h) (s.f j)) + (C.comp (β h) (Y.d h)) + (C.comp (P.d h') (β h')) = g.f j := by
    have hh := congrArg (fun z => (C.comp z (q22 m h').snd)) (q13 H h h')
    change (C.comp ((C.comp (H.h h) (M.d h)) + (C.comp (P.d h') (H.h h'))) (q22 m h').snd) =
      (C.comp (C.comp (g.f j) (m.biprod j).inr) (q22 m h').snd) at hh
    rw [← q23 m h'] at hh
    simp only [q8, C.comp_assoc, q29 m h h' h h', (q22 m h').inr_snd,
      C.comp_id, q9] at hh
    simpa only [α, β, C.comp_assoc, q25, q24] using hh
  let f : ChainMap P X :=
    { f := F
      comm := by
        intro j k h'
        rw [f_eq (q30 j), f_eq h']
        exact neg_add_eq_zero.mp (proj_fst (q30 j) h') }
  refine ⟨f, ⟨{ h := fun h => -β h, homotopy := ?_ }⟩⟩
  intro i j k h h'
  change (C.comp (-β h) (Y.d h)) + (C.comp (P.d h') (-β h')) = (C.comp (F j) (s.f j)) + -(g.f j)
  rw [f_eq h, q6, q7, ← proj_snd h h']
  abel

private theorem q35 {P X Y : CochainComplex C} {s : ChainMap X Y}
    {f g : ChainMap P X}
    (H : ChainHomotopy (compChainMap f s) (compChainMap g s))
    {a b i j : Int} (ha : a+1=i) (hb : b+1=j) (h : a+1=b) (h' : i+1=j) :
    (C.comp (f.f i + -(g.f i)) (q25 s (h.symm.trans ha))) + (C.comp (-H.h ha) (Y.d h)) =
      -(C.comp (P.d h') (-H.h hb)) := by
  subst i
  subst b
  subst j
  let q : a+1=a+1 := rfl
  let q' : a+1+1=a+1+1 := rfl
  have hh : (C.comp (H.h q) (Y.d q)) + (C.comp (P.d q') (H.h q')) =
    (C.comp (f.f (a+1)) (s.f (a+1))) + -(C.comp (g.f (a+1)) (s.f (a+1))) := H.homotopy q q'
  change (C.comp (f.f (a+1) + -(g.f (a+1))) (s.f (a+1))) + (C.comp (-H.h q) (Y.d q)) =
    -(C.comp (P.d q') (-H.h q'))
  rw [q8, q6, q6, q7, ← hh]
  abel

private theorem q36 {P X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) (hp : IsKProjective C P) (hm : IsAcyclic C M)
    (f g : ChainMap P X)
    (hh : Nonempty (ChainHomotopy (compChainMap f s) (compChainMap g s))) :
    Nonempty (ChainHomotopy f g) := by
  obtain ⟨H⟩ := hh
  have hA : IsAcyclic C (q32 M) := by
    intro i j k h h'
    obtain ⟨Z, ι, p, hk, he, hd⟩ := hm (q31 h) (q31 h')
    refine ⟨Z, ι, -p, ⟨?_, ?_⟩, ?_, ?_⟩
    · change (C.comp ι (-(M.d (q31 h')))) = 0
      rw [q7, hk.1]
      exact neg_zero
    · intro W g hg
      apply hk.2 g
      change (C.comp g (-(M.d (q31 h')))) = 0 at hg
      rwa [q7, neg_eq_zero] at hg
    · intro W v w e
      rw [q6, q6, neg_inj] at e
      exact he v w e
    · change (C.comp (-p) ι) = -(M.d (q31 h))
      rw [q6, hd]
  let B (i : Int) := q22 m (q30 i)
  let a (i : Int) := f.f i + -(g.f i)
  let b (i : Int) := -H.h (q30 i)
  -- The difference and its homotopy in Y give a map to the shifted cone.
  let J : ChainMap P (q32 M) :=
    { f := fun i => (C.comp (a i) (B i).inl) + (C.comp (b i) (B i).inr)
      comm := by
        intro i j h
        have hx : (C.comp (a i) (-(X.d h))) = -(C.comp (P.d h) (a j)) := by
          simp only [a, q7, q8, q6, q9, f.comm, g.comm]
        have hy := q35 H (q30 i) (q30 j) (q31 h) h
        change (C.comp (a i) (q25 s ((q31 h).symm.trans (q30 i)))) +
          (C.comp (b i) (Y.d (q31 h))) = -(C.comp (P.d h) (b j)) at hy
        have hl := q26 m (q30 i) (q30 j) (q31 h) h
        have hr := q27 m (q30 i) (q30 j) (q31 h)
        change (C.comp (B i).inl (M.d (q31 h))) =
          (C.comp (-(X.d h)) (B j).inl) +
            (C.comp (q25 s ((q31 h).symm.trans (q30 i))) (B j).inr) at hl
        change (C.comp (B i).inr (M.d (q31 h))) = (C.comp (Y.d (q31 h)) (B j).inr) at hr
        change (C.comp ((C.comp (a i) (B i).inl) + (C.comp (b i) (B i).inr)) (-(M.d (q31 h)))) =
          (C.comp (P.d h) ((C.comp (a j) (B j).inl) + (C.comp (b j) (B j).inr)))
        rw [q7, neg_eq_iff_eq_neg]
        simp only [q8, C.comp_assoc, hl, hr, q9, neg_add]
        simp only [← C.comp_assoc]
        rw [hx, add_assoc, ← q8, hy, q6, q6] }
  obtain ⟨K⟩ := hp (q32 M) hA J
  refine ⟨{ h := fun {i _} h => (C.comp (K.h h) (B i).fst), homotopy := ?_ }⟩
  intro i j k h h'
  have hf := q28 m (q30 i) (q30 j) (q31 h) h
  change (C.comp (M.d (q31 h)) (B j).fst) = (C.comp (B i).fst (-(X.d h))) at hf
  have he := congrArg (fun z => (C.comp z (B j).fst)) (q13 K h h')
  change (C.comp ((C.comp (K.h h) (-(M.d (q31 h)))) + (C.comp (P.d h') (K.h h'))) (B j).fst) =
    (C.comp ((C.comp (a j) (B j).inl) + (C.comp (b j) (B j).inr)) (B j).fst) at he
  rw [q20, q8, q7, q6, C.comp_assoc, hf, C.comp_assoc] at he
  simp only [← C.comp_assoc (K.h h), q7] at he
  change (C.comp (C.comp (K.h h) (B i).fst) (X.d h)) + (C.comp (P.d h') (C.comp (K.h h') (B j).fst)) = a j
  simpa only [neg_neg, C.comp_assoc] using he

end OMA.Mo496693

open OMA.S_mo_496693 OMA.Mo496693

theorem OMA.solution : type_of% @OMA.S_mo_496693.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C P h
    obtain ⟨S⟩ := h
    exact q16 S
  · intro C D T hc hp P h
    obtain ⟨S⟩ := h
    let R := q19 T hc hp S
    exact ⟨⟨R⟩, q16 R⟩
  · intro C P X Y M s hp hc hm
    obtain ⟨m⟩ := hc
    exact ⟨q36 m hp hm, q34 m hp hm⟩
