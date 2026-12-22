import OMAStatements.S_mo_402616
import Mathlib

-- Problem: mo-402616
-- Upstream: https://mathoverflow.net/questions/402616
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_402616
namespace OMA.Aux_mo_402616
variable {C : StableCat} {T : TStructure C} {X Y : C.Obj}

lemma faithful {f : C.Hom X Y} (h : C.shiftMap f = C.zeroHom _ _) :
    f = C.zeroHom _ _ := by
  have e := (C.unshiftShift_nat f).symm
  rw [h, C.unshiftMap_zero, C.comp_zero] at e
  rw [← C.comp_id f, ← (C.unshiftShift X).hom_inv, C.comp_assoc, e, C.zero_comp]

lemma detect (h : ∀ W, T.conn (C.unshift W) → C.HomZero W X) : T.coconn X := by
  let t := T.trunc 1 X
  have hi := h _ t.ge_mem t.i
  have ht := t.tri
  rw [hi] at ht
  obtain ⟨s,hs⟩ := C.distTri_split_zero ht
  have hz := T.orth _ _ (T.conn_iso (C.shiftUnshift t.geObj)
    (T.conn_shift _ (show T.conn (C.unshift t.geObj) from t.ge_mem)) |>
    fun hg => T.conn_iso (X := t.geObj) (Y := C.unshift (C.shift t.geObj))
      ⟨(C.unshiftShift _).inv, (C.unshiftShift _).hom,
       (C.unshiftShift _).inv_hom, (C.unshiftShift _).hom_inv⟩ hg)
    (show T.coconn t.leObj from t.le_mem) s
  rw [hz, C.comp_zero] at hs
  obtain ⟨k,hk⟩ := C.distTri_rotate ht
  obtain ⟨i,a,b⟩ := C.distTri_zero_iso hk hs.symm
  exact T.coconn_iso ⟨i,t.p,b,a⟩ (show T.coconn t.leObj from t.le_mem)

def AllS (T : TStructure C) (X : C.Obj) := ∀ n, T.coconn (C.shiftNat n X)

lemma equivS : CoconnInf T X ↔ AllS T X := by
  constructor
  · intro h n
    simpa [TStructure.coconnAt, StableCat.shiftInt] using h (-(Int.ofNat n))
  · intro h n
    unfold TStructure.coconnAt
    cases -n with
    | ofNat m => exact h m
    | negSucc m =>
      suffices ∀ j, T.coconn (C.unshiftNat j X) from this (m+1)
      intro j
      induction j with
      | zero => exact h 0
      | succ j ih => exact T.coconn_unshift _ ih

lemma iter (n : ℕ) : C.shiftNat n (C.shift X) = C.shiftNat (n+1) X := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg C.shift ih

lemma up (h : AllS T X) : AllS T (C.shift X) := fun n => iter n ▸ h (n+1)

lemma orthAll (h : AllS T X) (W : C.Obj) (hw : T.conn (C.unshift W)) :
    ∀ n, C.HomZero (C.unshiftNat n W) X := by
  intro n
  induction n generalizing X with
  | zero => exact T.orth _ _ hw (h 0)
  | succ n ih =>
    intro f
    apply faithful
    simp only [StableCat.unshiftNat] at f ⊢
    let e := C.shiftUnshift (C.unshiftNat n W)
    have z := ih (up h) (C.comp (C.shiftMap f) e.inv)
    change C.comp (C.shiftMap f) e.inv = _ at z
    rw [← C.comp_id (C.shiftMap f), ← e.inv_hom, C.comp_assoc, z, C.zero_comp]

def Test (T : TStructure C) (X : C.Obj) :=
  ∀ W, T.conn (C.unshift W) → ∀ n, C.HomZero (C.unshiftNat n W) X

lemma back (h : Test T X) : AllS T X := by
  intro n
  induction n generalizing X with
  | zero => exact detect fun W hw => h W hw 0
  | succ n ih =>
    rw [← iter]
    apply ih
    intro W hw j f
    have z := h W hw (j+1) (C.comp (C.unshiftShift X).hom (C.unshiftMap f))
    have u := C.shiftUnshift_nat f
    have v := congrArg (fun a => C.comp (C.unshiftShift X).inv a) z
    simp only [StableCat.unshiftNat] at v
    rw [C.comp_assoc, (C.unshiftShift X).inv_hom, C.id_comp, C.comp_zero] at v
    rw [v, C.shiftMap_zero, C.comp_zero] at u
    rw [← C.comp_id f, ← (C.shiftUnshift _).hom_inv, C.comp_assoc, ← u, C.zero_comp]

lemma down (h : AllS T X) : AllS T (C.unshift X) := by
  intro n
  cases n with
  | zero => exact T.coconn_unshift _ (h 0)
  | succ n =>
    rw [← iter]
    apply back (T := T) (X := C.shift (C.unshift X)) _ n
    intro W hw j f
    let e := C.shiftUnshift X
    have z := orthAll h W hw j (C.comp e.hom f)
    rw [← C.id_comp f, ← e.inv_hom, ← C.comp_assoc, z, C.comp_zero]

lemma filt (hs : ShiftPreservesColim C) (hc : CompatFilteredColim T) :
    ClosedUnderFilteredColim (CoconnInf T) := by
  intro D L cc hf hl hx
  simp only [equivS] at hx ⊢
  intro n
  induction n generalizing D L with
  | zero => exact hc D L cc hf hl fun i => hx i 0
  | succ n ih =>
    rw [← iter]
    apply ih D.mapShift _ cc.mapShift _ (hs D L cc hl).1 (fun i => up (hx i))
    refine ⟨hf.1,hf.2.1,?_⟩
    intro i j a b
    obtain ⟨k,e,he⟩ := hf.2.2 a b
    exact ⟨k,e,by dsimp [Diagram.mapShift]; rw [← C.shiftMap_comp, ← C.shiftMap_comp, he]⟩

lemma fincl : ClosedUnderFinBiprod (CoconnInf T) := by
  intro xs S b hx
  apply equivS.mpr
  apply back
  intro W hw n f
  exact b.ext_zero f fun k => orthAll (equivS.mp (hx k)) W hw n _

lemma copcl (hs : ShiftPreservesColim C) (hc : CompatFilteredColim T) :
    ClosedUnderCoprod (CoconnInf T) := by
  intro I objs S b hx
  apply filt hs hc _ _ b.colim b.isFilt b.isColim
  intro i
  apply fincl _ _ (b.biprods i)
  intro k
  simp only [List.get_eq_getElem, List.getElem_map]
  exact hx _

lemma extcl {Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} {k : C.Hom Z (C.shift X)}
    (ht : C.DistTri f g k) (hx : CoconnInf T X) (hz : CoconnInf T Z) : CoconnInf T Y :=
  equivS.mpr (back fun W hw n => C.distTri_ext_orth ht
    (orthAll (equivS.mp hx) W hw n) (orthAll (equivS.mp hz) W hw n))

lemma allcl (hs : ShiftPreservesColim C) (hc : CompatFilteredColim T) :
    ClosedUnderAllColim (CoconnInf T) := by
  intro D L b hx
  obtain ⟨_,ht⟩ := C.distTri_rotate b.tri
  apply extcl ht
  · apply copcl hs hc _ _ _ b.cop₂
    intro i
    obtain ⟨j,hj⟩ := b.inDiag₂ i
    rw [hj]
    exact hx j
  · apply equivS.mpr
    apply up
    apply equivS.mp
    apply copcl hs hc _ _ _ b.cop₁
    intro i
    obtain ⟨j,hj⟩ := b.inDiag₁ i
    rw [hj]
    exact hx j

lemma adjZero {D : StableCat} {F : StableFunctor C D} {R : StableFunctor D C}
    (a : StableAdjunction F R) (x : C.Obj) (y : D.Obj) :
    D.HomZero (F.obj x) y ↔ C.HomZero x (R.obj y) := by
  constructor
  · intro h g
    rw [← a.right_inv g, h (a.toLeft g), a.toRight_zero]
  · intro h g
    rw [← a.left_inv g, h (a.toRight g), a.toLeft_zero]

lemma mapped {D : StableCat} (F : StableFunctor C D) {d : Diagram C}
    (hf : IsFiltered d) : IsFiltered (d.mapFunctor F) := by
  refine ⟨hf.1,hf.2.1,?_⟩
  intro i j a b
  obtain ⟨k,e,he⟩ := hf.2.2 a b
  exact ⟨k,e,by dsimp [Diagram.mapFunctor]; rw [← F.map_comp, ← F.map_comp, he]⟩

abbrev group (A : AbGroup) : AddCommGroup A.G := by
  let _ : Zero A.G := ⟨A.zero⟩
  let _ : Add A.G := ⟨A.add⟩
  let _ : Neg A.G := ⟨A.neg⟩
  exact {
    add := A.add
    zero := A.zero
    neg := A.neg
    add_assoc := A.add_assoc
    add_comm := A.add_comm
    zero_add := A.zero_add
    add_zero := fun x => (A.add_comm x _).trans (A.zero_add x)
    neg_add_cancel := A.add_left_neg
    nsmul := A.nsmul
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := zsmulRec }

variable {A B : AbGroup}
lemma mz (f : AbHom A B) : f.fn A.zero = B.zero := by
  let _ := group B
  have e := f.map_add A.zero A.zero
  rw [A.zero_add] at e
  exact add_left_cancel ((add_zero (f.fn A.zero)).trans e).symm

lemma mn (f : AbHom A B) (x : A.G) : f.fn (A.neg x) = B.neg (f.fn x) := by
  let _ := group B
  apply add_right_cancel (b := f.fn x)
  change B.add _ _ = B.add _ _
  rw [← f.map_add, A.add_left_neg, mz, B.add_left_neg]

lemma ms (f : AbHom A B) (n : ℕ) (x : A.G) :
    f.fn (A.nsmul n x) = B.nsmul n (f.fn x) := by
  induction n with
  | zero => exact mz f
  | succ n ih => rw [AbGroup.nsmul, f.map_add, ih, AbGroup.nsmul]

lemma divmap (f : AbHom A B) (ha : IsDivisible A) (hb : IsReduced B) (x : A.G) :
    f.fn x = B.zero := by
  let S : DivSubgroup B := {
    mem := fun y => ∃ a, f.fn a = y
    mem_zero := ⟨_,mz f⟩
    mem_add := by
      rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨_,f.map_add a b⟩
    mem_neg := by
      rintro _ ⟨a,rfl⟩
      exact ⟨_,mn f a⟩
    div := by
      rintro _ ⟨a,rfl⟩ n hn
      obtain ⟨b,hb'⟩ := ha a n hn
      exact ⟨_,⟨b,rfl⟩,by rw [← ms,hb']⟩ }
  exact hb S _ ⟨x,rfl⟩

lemma reduced : IsReduced abInt := by
  intro S x hx
  change ℤ at x
  obtain ⟨y,_,hy⟩ := S.div hx (x.natAbs+1) (by omega)
  change ℤ at y
  have he (n : ℕ) : @Eq ℤ (abInt.nsmul n y) ((n : ℤ) * y) := by
    induction n with
    | zero => simp [AbGroup.nsmul, abInt]
    | succ n ih =>
      change @Eq ℤ (@HAdd.hAdd ℤ ℤ ℤ _ (abInt.nsmul n y) y) _
      rw [ih]
      push_cast
      ring
  replace hy := (he _).symm.trans hy
  have h := congrArg Int.natAbs hy
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h
  change x = (0 : ℤ)
  by_cases e : (y : ℤ) = 0
  · rw [e,mul_zero] at hy
    exact hy.symm
  have := Nat.le_mul_of_pos_right (x.natAbs+1) (Int.natAbs_pos.mpr e)
  omega

def valP (p : QPair) : ℚ := (p.1 : ℚ) / p.2.val

lemma rel (p q : QPair) : valP p = valP q ↔ QRel p q := by
  unfold valP QRel
  rw [div_eq_div_iff (by exact_mod_cast p.2.property.ne') (by exact_mod_cast q.2.property.ne')]
  change _ ↔ p.1 * (q.2.val : ℤ) = q.1 * (p.2.val : ℤ)
  norm_cast

def val : QCarrier → ℚ := Quot.lift valP fun p q => (rel p q).mpr

lemma inj : Function.Injective val := by
  intro x y
  induction x using Quot.inductionOn with
  | _ p =>
    induction y using Quot.inductionOn with
    | _ q => exact fun h => Quot.sound ((rel p q).mp h)

def pack (r : ℚ) : QCarrier := Quot.mk QRel (r.num, ⟨r.den,r.den_pos⟩)

lemma vp (r : ℚ) : val (pack r) = r := Rat.num_div_den r

def rat : AbGroup where
  G := QCarrier
  zero := pack 0
  add := fun x y => pack (val x + val y)
  neg := fun x => pack (-val x)
  add_assoc := by intros; apply inj; simp [vp, add_assoc]
  zero_add := by intros; apply inj; simp [vp]
  add_comm := by intros; apply inj; simp [vp, add_comm]
  add_left_neg := by intros; apply inj; simp [vp]

lemma rdiv : IsDivisible rat := by
  have sm (n : ℕ) (x : QCarrier) : val (rat.nsmul n x) = n * val x := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul]; exact vp 0
    | succ n ih =>
      change val (pack (val (rat.nsmul n x) + val x)) = _
      rw [vp, ih, Nat.cast_succ, add_mul, one_mul]
  intro x n hn
  refine ⟨pack (val x / n),inj ?_⟩
  rw [sm,vp,mul_div_cancel₀ _ (by positivity)]

lemma fact (n : ℕ) : (natFactSub n).val = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natFactSub, Nat.factorial_succ, ih]

lemma leg (n : ℕ) (a : ℤ) : val (factLeg n a) = (a : ℚ) / n.factorial := by
  change (a : ℚ) / (natFactSub n).val = _
  rw [fact]

lemma transLeg (n : ℕ) (a : abInt.G) :
    factLeg (n+1) ((factTransition n).fn a) = factLeg n a := by
  change ℤ at a
  change factLeg (n+1) (((n+1 : ℕ) : ℤ) * a) = _
  apply inj
  rw [leg,leg,Nat.factorial_succ]
  push_cast
  field_simp

lemma cover (x : QCarrier) : ∃ n a, factLeg n a = x := by
  induction x using Quot.inductionOn with
  | _ p =>
    obtain ⟨k,hk⟩ := Nat.dvd_factorial p.2.property (le_refl p.2.val)
    refine ⟨p.2.val,p.1 * k,Quot.sound ?_⟩
    change p.1 * (k : ℤ) * (p.2.val : ℤ) = p.1 * ((natFactSub p.2.val).val : ℤ)
    rw [fact,hk,Nat.cast_mul]
    ring

lemma universal (Y : AbGroup) (f : Nat → AbHom abInt Y)
    (hf : ∀ n a, (f (n + 1)).fn ((factTransition n).fn a) = (f n).fn a) :
    ∃ u : QCarrier → Y.G,
      (∀ n a, u (factLeg n a) = (f n).fn a) ∧
      (∀ u' : QCarrier → Y.G,
        (∀ n a, u' (factLeg n a) = (f n).fn a) → ∀ q, u' q = u q) := by
  have move (n m : ℕ) (h : n ≤ m) (a : ℤ) :
      ∃ b, factLeg m b = factLeg n a ∧ (f m).fn b = (f n).fn a := by
    induction m, h using Nat.le_induction with
    | base => exact ⟨a,rfl,rfl⟩
    | succ m _ ih =>
      obtain ⟨b,hb,eb⟩ := ih
      exact ⟨_,(transLeg m b).trans hb,(hf m b).trans eb⟩
  choose n a ha using cover
  let u := fun q => (f (n q)).fn (a q)
  have hu (i : ℕ) (b : ℤ) : u (factLeg i b) = (f i).fn b := by
    let q := factLeg i b
    obtain ⟨c,hc,ec⟩ := move (n q) _ (le_max_left _ i) (a q)
    obtain ⟨d,hd,ed⟩ := move i _ (le_max_right (n q) _) b
    have e := congrArg val ((hc.trans (ha q)).trans hd.symm)
    rw [leg,leg] at e
    have eq : c = d := by
      exact_mod_cast (div_left_inj' (by positivity : (((max (n q) i).factorial : ℚ)) ≠ 0)).mp e
    subst d
    exact ec.symm.trans ed
  refine ⟨u,hu,?_⟩
  intro v hv q
  obtain ⟨i,b,rfl⟩ := cover q
  exact (hv i b).trans (hu i b).symm

end OMA.Aux_mo_402616
open OMA.Aux_mo_402616

theorem OMA.solution : type_of% @OMA.S_mo_402616.main := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro C T hs hc
    exact ⟨fun _ h => ⟨equivS.mpr (up (equivS.mp h)),equivS.mpr (down (equivS.mp h))⟩,
      fun ht => extcl ht, fincl, copcl hs hc, allcl hs hc⟩
  · intro C D T r hs hc
    have kill (K : C.Obj) (hk : CoconnInf T K) : D.IsZero (r.R.obj K) :=
      (adjZero r.adj _ K).mp (r.F_left_orth _ _ hk) (D.id _)
    constructor
    · intro d L c M cm hl hm
      obtain ⟨K,dK,b,a,g,k,hk,ht⟩ := r.colim_counit_tri d L c M cm hl hm
      obtain ⟨i,hi,ei⟩ := D.distTri_zero_iso (r.R.map_distTri ht)
        (kill K (allcl hs hc dK K b hk))
      let e := r.unitIso M
      refine ⟨D.comp (r.R.map a) e.hom, D.comp e.inv i,?_,?_⟩
      · rw [D.comp_assoc, ← D.comp_assoc _ e.hom, e.hom_inv, D.comp_id,hi]
      · rw [D.comp_assoc, ← D.comp_assoc _ i, ei, D.comp_id,e.inv_hom]
    · intro U hu Z hz
      let e := r.unitIso Z
      have h := kill _ (hu Z hz)
      unfold StableCat.IsZero at h ⊢
      rw [← e.inv_hom, ← D.comp_id e.inv,h,D.comp_zero,D.zero_comp]
  · intro C D E A B G T U V P Q R t
    have det (y : E.Obj) : V.coconn y ↔ R.coconn (t.R_CD.obj y) := by
      rw [t.coconn_CD_char,t.coconn_CDhat_char]
      constructor
      · intro h c d hc hd
        apply (adjZero t.adj_CD _ _).mp
        rw [t.F_CD_box]
        exact h _ _ (t.F_C_pres_conn c hc) (t.F_D_pres_conn1 d hd)
      · intro h c d hc hd
        obtain ⟨a,ha,rfl⟩ := t.F_C_conn_surj c hc
        obtain ⟨b,hb,rfl⟩ := t.F_D_conn1_surj d hd
        rw [← t.F_CD_box]
        exact (adjZero t.adj_CD _ _).mpr (h a b ha hb)
    refine ⟨det,?_⟩
    intro hr d L c hf hl hx
    exact (det L).mpr (hr _ _ (c.mapFunctor t.R_CD) (mapped _ hf)
      (t.R_CD_pres_filt d L c hf hl) fun i => (det _).mp (hx i))
  · intro C D T U t hu d L c hf hl hx
    apply (t.detect L).mpr
    intro g
    exact hu _ _ (c.mapFunctor (t.ev g)) (mapped _ hf)
      (t.ev_pres_filt g d L c hf hl) fun i => (t.detect _).mp (hx i) g
  · refine ⟨?_,?_,?_,?_,fun _ => Iff.rfl,?_⟩
    · intro X Y hx hy f k
      constructor
      · intro x
        by_cases hk : k > 0
        · exact hy k hk _
        have h := hx.1 (k-1) (by omega)
        dsimp only [pairUnshift] at h
        rw [show k - 1 + 1 = k by omega] at h
        rw [h x,mz]
      · intro y
        have h := hx.2 (k-1)
        dsimp only [pairUnshift] at h
        rw [show k - 1 + 1 = k by omega] at h
        rw [h y,mz]
    · intro n k _ x
      exact Subsingleton.elim (α := PUnit) x _
    · change ∃ x : ℤ, x ≠ 0
      exact ⟨1,one_ne_zero⟩
    · intro I D L i hs hd k hk x
      obtain ⟨j,a,rfl⟩ := hs k x
      rw [hd j k hk a,mz]
    · rintro X Y Z f g h ⟨_,_,r,s,_,_,e⟩ hx hz k hk y
      have a := e k y
      rw [hx k hk ((r.deg k).fn y),hz k hk ((g.deg k).fn y),mz,mz,(Y k).zero_add] at a
      exact a.symm
  · refine ⟨?_,?_,reduced,?_,?_⟩
    · intro A B ha hb f k x
      rcases lt_trichotomy k 1 with h|h|h
      · have e := ha.1 (k-1) (by omega)
        dsimp only at e
        rw [show k - 1 + 1 = k by omega] at e
        rw [e x,mz]
      · subst k
        exact divmap _ ha.2 hb.2 x
      · exact hb.1 k h _
    · intro A B C i p ker sur da dc x n hn
      obtain ⟨c,hc⟩ := dc (p.fn x) n hn
      obtain ⟨b,rfl⟩ := sur c
      obtain ⟨a,ha⟩ := ker (B.add (B.neg (B.nsmul n b)) x) (by
        rw [p.map_add,mn,ms,hc,C.add_left_neg])
      obtain ⟨d,rfl⟩ := da a n hn
      let _ := group B
      refine ⟨B.add b (i.fn d),?_⟩
      change n • (b + i.fn d) = x
      rw [smul_add]
      change B.add (B.nsmul n b) (B.nsmul n (i.fn d)) = x
      rw [← ms,ha,← B.add_assoc,B.add_comm _ (B.neg _),B.add_left_neg,B.zero_add]
    · refine ⟨?_,reduced⟩
      intro k hk
      unfold zGrIntAt
      rw [if_neg (ne_of_gt hk)]
      exact fun _ => rfl
    · have nz : Quot.mk QRel qPairOne ≠ rat.zero := by
        intro h
        have e := congrArg val h
        change (1 : ℚ) / 1 = val (pack 0) at e
        rw [vp,div_one] at e
        exact one_ne_zero e
      refine ⟨rat,rfl,?_,?_,?_,rdiv,?_,nz,transLeg,universal⟩
      · apply inj
        change val (pack 0) = (0 : ℚ) / 1
        rw [vp,div_one]
      · intro p q
        apply inj
        change val (pack (valP p + valP q)) = valP (qPairAdd p q)
        rw [vp]
        unfold valP
        simp only [qPairAdd, Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul]
        have hp := p.2.property
        have hq := q.2.property
        field_simp
        <;> ring
      · intro p
        apply inj
        change val (pack (-valP p)) = valP (qPairNeg p)
        simp [vp,valP,qPairNeg,neg_div]
      · intro hr
        let s : DivSubgroup rat := {
          mem := fun _ => True
          mem_zero := trivial
          mem_add := fun _ _ => trivial
          mem_neg := fun _ => trivial
          div := by
            intro x _ n hn
            obtain ⟨y,hy⟩ := rdiv x n hn
            exact ⟨y,trivial,hy⟩ }
        exact nz (hr s _ trivial)
