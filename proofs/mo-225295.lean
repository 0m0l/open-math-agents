import OMAStatements.S_mo_225295
import Mathlib

-- Problem: mo-225295
-- Upstream: https://mathoverflow.net/questions/225295
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_225295
open OMA.S_mo_225295

abbrev ag (A : AbGroup) : AddCommGroup A.Carrier := by
  let : Zero A.Carrier := ⟨A.zero⟩
  let : Add A.Carrier := ⟨A.add⟩
  let : Neg A.Carrier := ⟨A.neg⟩
  exact {
  nsmul := nsmulRec
  zsmul := zsmulRec
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg }

lemma scale (A : AbGroup) (n : Int) (x : A.Carrier) :
    letI := ag A
    A.zsmul n x = n • x := by
  let := ag A
  have hn (k : Nat) : A.nsmul k x = k • x := by
    induction k with
    | zero => exact (zero_smul ℕ x).symm
    | succ k ih =>
      rw [AbGroup.nsmul, ih, succ_nsmul]
      exact add_comm _ _
  cases n with
  | ofNat k => rw [AbGroup.zsmul, hn, Int.ofNat_eq_natCast, natCast_zsmul]
  | negSucc k => rw [AbGroup.zsmul, hn, Int.negSucc_eq, neg_smul, ← Nat.cast_succ, natCast_zsmul]; rfl

lemma mapZ {A B : AbGroup} (f : A.Carrier → B.Carrier)
    (hz : f A.zero = B.zero) (ha : ∀ a b, f (A.add a b) = B.add (f a) (f b))
    (hn : ∀ a, f (A.neg a) = B.neg (f a)) (n : Int) (x : A.Carrier) :
    f (A.zsmul n x) = B.zsmul n (f x) := by
  have h (k : Nat) : f (A.nsmul k x) = B.nsmul k (f x) := by
    induction k with
    | zero => exact hz
    | succ k ih => rw [AbGroup.nsmul, ha, ih, AbGroup.nsmul]
  cases n <;> simp only [AbGroup.zsmul, hn, h]

variable (C : DGCat) {X Y Z : C.Obj}
lemma zl (p q n : Int) (g : ((C.Hom Y Z).deg p).Carrier) (f : ((C.Hom X Y).deg q).Carrier) :
    C.comp p q (((C.Hom Y Z).deg p).zsmul n g) f =
    ((C.Hom X Z).deg (p+q)).zsmul n (C.comp p q g f) :=
  mapZ (fun a => C.comp p q a f) (C.comp_zero_left p q f)
    (fun a b => C.comp_add_left p q a b f) (fun a => C.comp_neg_left p q a f) n g

lemma zr (p q n : Int) (g : ((C.Hom Y Z).deg p).Carrier) (f : ((C.Hom X Y).deg q).Carrier) :
    C.comp p q g (((C.Hom X Y).deg q).zsmul n f) =
    ((C.Hom X Z).deg (p+q)).zsmul n (C.comp p q g f) :=
  mapZ (C.comp p q g) (C.comp_zero_right p q g)
    (C.comp_add_right p q g) (C.comp_neg_right p q g) n f

lemma coneProof (X : C.Obj) (n : Int)
    (t : DGConeData C (((C.Hom X X).deg 0).zsmul n (C.id X))) :
    IsCoboundary (C.Hom t.coneObj t.coneObj) 0
      (((C.Hom t.coneObj t.coneObj).deg 0).zsmul n (C.id t.coneObj)) := by
  refine ⟨C.comp (-1) 0 t.sInc t.proj, ?_⟩
  let A := (C.Hom t.coneObj t.coneObj).deg 0
  have h := C.d_comp (-1) 0 t.sInc t.proj
  have hi := t.d_sInc
  have hp := t.d_proj
  have hd := t.decomp_id
  have hu := C.comp_id 0 t.inc
  have hv := C.id_comp 1 t.sProj
  simp only [dCast, Int.reduceAdd] at h hi hp hd hu hv
  have hs (B : AbGroup) (x : B.Carrier) : B.zsmul (signZ (-1)) x = B.neg x := congrArg B.neg (B.add_zero x)
  rw [hs] at h
  rw [zr, hu] at hi
  rw [zl, hv] at hp
  simp only [Int.reduceAdd] at hi hp
  rw [hi, hp, zl, C.comp_neg_right, zr] at h
  change _ = A.zsmul n (C.id t.coneObj)
  rw [← hd]
  refine h.trans ?_
  let := ag A
  change A.zsmul n _ + - - (A.zsmul n _) = A.zsmul n (_ + _)
  rw [neg_neg, scale A, scale A, scale A, smul_add]

abbrev H (X Y : C.Obj) := Σ i, ((C.Hom X Y).deg i).Carrier
def mul (a : H C Y Z) (b : H C X Y) : H C X Z :=
  ⟨_, C.comp _ _ a.2 b.2⟩
def e (X : C.Obj) : H C X X := ⟨0, C.id X⟩
def sm (n : Int) (a : H C X Y) : H C X Y :=
  ⟨_, ((C.Hom X Y).deg a.1).zsmul n a.2⟩

lemma pack {F : Int → AbGroup} {i j : Int} {x : (F i).Carrier} {y : (F j).Carrier}
    (h : i = j) (w : dCast (F := F) h x = y) :
    (⟨i,x⟩ : Σ k, (F k).Carrier) = ⟨j,y⟩ := by
  subst j
  exact congrArg (Sigma.mk i) w

lemma assoc {W : C.Obj} (a : H C Y Z) (b : H C X Y) (c : H C W X) :
    mul C (mul C a b) c = mul C a (mul C b c) :=
  pack (F := (C.Hom W Z).deg) _ (C.comp_assoc _ _ _ a.2 b.2 c.2)

lemma left (a : H C X Y) : mul C (e C Y) a = a :=
  pack (F := (C.Hom X Y).deg) _ (C.id_comp _ a.2)
lemma right (a : H C X Y) : mul C a (e C X) = a :=
  pack (F := (C.Hom X Y).deg) _ (C.comp_id _ a.2)

variable (M : DGMonCat)
abbrev D := M.toDGCat
abbrev U := M.tensorObj M.unit M.unit
abbrev E := H (D M) M.unit M.unit
abbrev T := H (D M) (U M) (U M)
def ten (a b : E M) : T M := ⟨_, M.tensorHom _ _ a.2 b.2⟩
def u : H (D M) (U M) M.unit := ⟨0,M.unitIso⟩
def v : H (D M) M.unit (U M) := ⟨0,M.unitIsoInv⟩
def conjU (a : T M) : E M := mul _ (mul _ (u M) a) (v M)
lemma cm (a b : T M) :
    mul _ (conjU M a) (conjU M b) = conjU M (mul _ a b) := by
  have h : mul _ (v M) (u M) = e _ (U M) :=
    pack (F := (M.toDGCat.Hom (U M) (U M)).deg) _ M.unit_iso_inv_comp
  unfold conjU
  simp only [assoc]
  rw [← assoc _ (v M) (u M), h, left]

lemma cs (n : Int) (a : T M) :
    conjU M (sm _ n a) = sm _ n (conjU M a) := by
  unfold conjU mul sm
  dsimp only
  rw [zr, zl]

lemma inter (a b c d : E M) :
    mul _ (ten M a b) (ten M c d) =
      sm _ (signZ (b.1 * c.1)) (ten M (mul _ a c) (mul _ b d)) :=
  pack (F := (M.toDGCat.Hom (U M) (U M)).deg) _
    (M.interchange _ _ _ _ a.2 b.2 c.2 d.2)

lemma commH (a b : E M) :
    mul _ a b = sm _ (signZ (a.1 * b.1)) (mul _ b a) := by
  let i := e (D M) M.unit
  have l (x : E M) : conjU M (ten M x i) = x :=
    pack (F := (M.toDGCat.Hom M.unit M.unit).deg) _ (M.unit_left_conj _ x.2)
  have r (x : E M) : conjU M (ten M i x) = x :=
    pack (F := (M.toDGCat.Hom M.unit M.unit).deg) _ (M.unit_right_conj _ x.2)
  have h := congrArg (conjU M) (inter M i a b i)
  have k := congrArg (conjU M) (inter M b i i a)
  unfold i at *
  rw [← cm, r, l, left, right, cs] at h
  rw [← cm, l, r, right, left] at k
  have s (x : T M) : sm _ (signZ ((e (D M) M.unit).1 * (e (D M) M.unit).1)) x = x :=
    congrArg (Sigma.mk x.1) (((D M).Hom (U M) (U M)).deg x.1 |>.add_zero x.2)
  rw [s] at k
  rw [h, k]

lemma unpack {F : Int → AbGroup} {i j : Int} {x : (F i).Carrier} {y : (F j).Carrier}
    (h : j = i) (n : Int)
    (w : (⟨i,x⟩ : Σ k, (F k).Carrier) = ⟨j,(F j).zsmul n y⟩) :
    x = (F i).zsmul n (dCast (F := F) h y) := by
  subst j
  exact Sigma.mk.inj_iff.mp w |>.2 |> eq_of_heq

lemma graded (p q : Int)
    (f : ((M.toDGCat.Hom M.unit M.unit).deg p).Carrier)
    (g : ((M.toDGCat.Hom M.unit M.unit).deg q).Carrier) :
    M.toDGCat.comp p q f g =
      ((M.toDGCat.Hom M.unit M.unit).deg (p + q)).zsmul (signZ (p * q))
        (dCast (F := (M.toDGCat.Hom M.unit M.unit).deg) (Int.add_comm q p)
          (M.toDGCat.comp q p g f)) :=
  unpack (F := (M.toDGCat.Hom M.unit M.unit).deg) _ _ (commH M ⟨p,f⟩ ⟨q,g⟩)

lemma castZero {F : Int → AbGroup} {i j : Int} (h : i = j) :
    dCast (F := F) h (F i).zero = (F j).zero := by subst j; rfl

lemma zzero (A : AbGroup) (n : Int) : A.zsmul n A.zero = A.zero := by
  let := ag A
  rw [scale]
  exact smul_zero n

lemma cycle {p q : Int} {f : ((C.Hom Y Z).deg p).Carrier}
    {g : ((C.Hom X Y).deg q).Carrier}
    (hf : IsCocycle (C.Hom Y Z) p f) (hg : IsCocycle (C.Hom X Y) q g) :
    IsCocycle (C.Hom X Z) (p+q) (C.comp p q f g) := by
  unfold IsCocycle at *
  rw [C.d_comp, hf, hg, C.comp_zero_left, C.comp_zero_right, zzero,
    castZero, castZero, AbGroup.add_zero]

lemma cheq {F : Int → AbGroup} {i j : Int} (h : i = j) (x : (F i).Carrier) :
    HEq (dCast (F := F) h x) x := by subst j; rfl

lemma boundary {K : ChZ} {i j : Int} {x : (K.deg i).Carrier} {y : (K.deg j).Carrier}
    (h : (⟨i+1,(K.d i).fn x⟩ : Σ k, (K.deg k).Carrier) = ⟨j,y⟩) :
    IsCoboundary K j y := by
  have ht := congrArg Sigma.fst h
  change i+1 = j at ht
  have hi : i = j-1 := by omega
  subst i
  refine ⟨x, ?_⟩
  exact eq_of_heq (HEq.trans (cheq (F := K.deg) ht _) (Sigma.mk.inj_iff.mp h).2)

lemma twice (X : C.Obj)
    (ht : IsCoboundary (C.Hom X X) 0 (((C.Hom X X).deg 0).zsmul 2 (C.id X)))
    (p : Int) (f : ((C.Hom X X).deg p).Carrier) (hf : IsCocycle (C.Hom X X) p f) :
    IsCoboundary (C.Hom X X) p (((C.Hom X X).deg p).zsmul 2 f) := by
  unfold IsCoboundary at ht
  simp only [Int.reduceSub, Int.reduceAdd, dCast] at ht
  obtain ⟨x,hx⟩ := ht
  unfold IsCocycle at hf
  apply boundary (x := C.comp (-1) p x f)
  rw [C.d_comp, hf, C.comp_zero_right, zzero, castZero, AbGroup.add_zero]
  refine Eq.trans (pack (F := (C.Hom X X).deg) (Int.add_right_comm (-1) 1 p) rfl).symm ?_
  simp only [Int.reduceAdd]
  rw [hx, zl]
  exact congrArg (sm C 2) (left C (X := X) (Y := X) ⟨p,f⟩)

variable {K : ChZ} {k : Int} {a b c : (K.deg k).Carrier}

lemma bzero (K : ChZ) (k : Int) : IsCoboundary K k (K.deg k).zero := by
  refine ⟨(K.deg _).zero, ?_⟩
  rw [AbHom.map_zero, castZero]

lemma castAdd {F : Int → AbGroup} {i j : Int} (h : i = j) (x y : (F i).Carrier) :
    dCast (F := F) h ((F i).add x y) =
    (F j).add (dCast (F := F) h x) (dCast (F := F) h y) := by subst j; rfl

lemma castNeg {F : Int → AbGroup} {i j : Int} (h : i = j) (x : (F i).Carrier) :
    dCast (F := F) h ((F i).neg x) = (F j).neg (dCast (F := F) h x) := by subst j; rfl

lemma badd (ha : IsCoboundary K k a) (hb : IsCoboundary K k b) :
    IsCoboundary K k ((K.deg k).add a b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  refine ⟨(K.deg _).add x y, ?_⟩
  rw [AbHom.map_add, castAdd]

lemma bneg (ha : IsCoboundary K k a) : IsCoboundary K k ((K.deg k).neg a) := by
  obtain ⟨x,rfl⟩ := ha
  refine ⟨(K.deg _).neg x, ?_⟩
  rw [AbHom.map_neg, castNeg]

lemma transfer (h : CohomEq K k a b) (hb : IsCoboundary K k b) :
    IsCoboundary K k a := by
  have t := badd h hb
  unfold AbGroup.sub at t
  rwa [AbGroup.add_assoc, AbGroup.add_left_neg, AbGroup.add_zero] at t

lemma eqSign (n : Int) (h : a = (K.deg k).zsmul (signZ n) b)
    (ht : IsCoboundary K k ((K.deg k).zsmul 2 a)) : CohomEq K k a b := by
  let A := K.deg k
  let := ag A
  unfold signZ at h
  rw [scale] at h ht
  change IsCoboundary K k (a + -b)
  split at h
  · rw [one_smul] at h
    rw [h, add_neg_cancel]
    exact bzero K k
  · rw [neg_one_smul] at h
    rw [← h, ← two_zsmul]
    exact ht

abbrev B : AbGroup where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_left_neg := by decide
  add_comm := by decide

abbrev K2 : ChZ where
  deg _ := B
  d _ := ⟨fun _ => false, rfl, fun _ _ => rfl, fun _ => rfl⟩
  d_sq _ _ := rfl

lemma bc {i j : Int} (h : i = j) (x : Bool) :
    dCast (F := K2.deg) h x = x := by subst j; rfl

lemma bs (n : Int) (x : Bool) : B.zsmul (signZ n) x = x := by
  unfold signZ
  split <;> exact B.add_zero x

abbrev cat2 : DGCat where
  Obj := Unit
  Hom _ _ := K2
  id _ := true
  comp _ _ a b := a && b
  comp_zero_left _ _ _ := rfl
  comp_zero_right _ _ a := by cases a <;> rfl
  comp_add_left _ _ a b c := by cases a <;> cases b <;> cases c <;> rfl
  comp_add_right _ _ a b c := by cases a <;> cases b <;> cases c <;> rfl
  comp_neg_left _ _ _ _ := rfl
  comp_neg_right _ _ _ _ := rfl
  comp_assoc p q r a b c := by rw [bc]; cases a <;> rfl
  id_comp q a := by rw [bc]; rfl
  comp_id p a := by rw [bc]; cases a <;> rfl
  d_id _ := rfl
  d_comp p q a b := by
    rw [bc, bc]
    change false = xor false (B.zsmul (signZ p) (a && false))
    rw [bs]
    cases a <;> rfl

abbrev mon2 : DGMonCat where
  toDGCat := cat2
  unit := ()
  tensorObj _ _ := ()
  tensorHom _ _ a b := a && b
  interchange p q r s a b c d := by
    rw [bc]
    change ((a && b) && (c && d)) = B.zsmul (signZ (q*r)) ((a && c) && (b && d))
    rw [bs]
    cases a <;> cases b <;> cases c <;> rfl
  unitIso := true
  unitIsoInv := true
  unit_iso_inv_comp := rfl
  unit_left_conj p a := by rw [bc]; cases a <;> rfl
  unit_right_conj p a := by rw [bc]; cases a <;> rfl

lemma diff (h : CohomEq K k a c) (g : CohomEq K k b c) :
    IsCoboundary K k ((K.deg k).sub a b) := by
  let := ag (K.deg k)
  have t := badd h (bneg g)
  change IsCoboundary K k ((a - c) - (b - c)) at t
  rw [sub_sub_sub_cancel_right] at t
  exact t

lemma doubleEq (x : (K.deg k).Carrier) (h : IsCoboundary K k ((K.deg k).zsmul 2 x)) :
    IsCoboundary K k ((K.deg k).add x x) := by
  let := ag (K.deg k)
  rw [scale, two_zsmul] at h
  exact h

end OMA.Aux_mo_225295

open OMA.S_mo_225295 OMA.Aux_mo_225295 in
theorem OMA.solution : type_of% @OMA.S_mo_225295.main := by
  refine ⟨coneProof, graded, ?_, ?_, ?_, ?_⟩
  · intro M ht p q f g hf hg
    exact eqSign (p*q) (graded M p q f g)
      (twice M.toDGCat M.unit ht _ _ (cycle M.toDGCat hf hg))
  · intro n _
    refine ⟨mon2, bzero K2 0, true, rfl, ?_⟩
    rintro ⟨x,h⟩
    rw [bc] at h
    contradiction
  · rintro C X t ⟨F⟩
    let a := zmod4GradedRing.one
    have h := twice C t.coneObj (coneProof C X 2 t) 0 _ (F.is_cocycle 0 a)
    have w := F.reflect_coboundary 0 _ (transfer (F.map_add 0 a a) (doubleEq _ h))
    have bad : (2 : Nat) = 0 := congrArg (fun x : (zmod4GradedRing.deg 0).Carrier => x.val.val) w
    contradiction
  · rintro n M _ ⟨F⟩
    let R := mat2MoravaRing n
    let a : (R.deg 0).Carrier := ⟨((true,false),(false,false)), Or.inl (Int.zero_emod _)⟩
    let b : (R.deg 0).Carrier := ⟨((false,true),(false,false)), Or.inl (Int.zero_emod _)⟩
    have h := F.map_mul 0 0 a b
    have g := F.map_mul 0 0 b a
    have hc := graded M 0 0 (F.toZ 0 a) (F.toZ 0 b)
    have hs (A : AbGroup) (x : A.Carrier) : A.zsmul (signZ (0*0)) x = x := A.add_zero x
    rw [hs] at hc
    rw [hc] at h
    have w := F.reflect_coboundary (0+0) _
      (transfer (F.map_sub _ (R.mul 0 0 a b) (R.mul 0 0 b a)) (diff h g))
    have bad : true = false := congrArg (fun x : (R.deg (0+0)).Carrier => x.val.1.2) w
    contradiction
