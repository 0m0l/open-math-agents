import OMAStatements.S_mo_235470
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group

open OMA.S_mo_235470

namespace MooreProof

variable {G L : Type} [Group G] [Group L]

def mh (f : GroupHom G L) : G →* L :=
  MonoidHom.mk' f.toFun f.map_mul

def gh (f : G →* L) : GroupHom G L := ⟨f, map_mul f⟩

lemma one (f : GroupHom G L) : f.toFun 1 = 1 := map_one (mh f)

lemma inv (f : GroupHom G L) (x : G) : f.toFun x⁻¹ = (f.toFun x)⁻¹ :=
  map_inv (mh f) x

abbrev Q (U V : SubgroupP G) :=
  Quot (fun x y : {a // U.mem a} => V.mem (x.val⁻¹ * y.val))

def mk (U V : SubgroupP G) (x : {a // U.mem a}) : Q U V := Quot.mk _ x

def normal (U V : SubgroupP G) :=
  ∀ z x, U.mem z → V.mem x → V.mem (z * x * z⁻¹)

def qs (U V : SubgroupP G) : Setoid {a // U.mem a} where
  r x y := V.mem (x.val⁻¹ * y.val)
  iseqv := by
    constructor
    · intro x
      rw [inv_mul_cancel]
      exact V.one_mem
    · intro x y h
      simpa using V.inv_mem h
    · intro x y z h k
      simpa [mul_assoc] using V.mul_mem h k

lemma eqQ (U V : SubgroupP G) (x y : {a // U.mem a}) :
    mk U V x = mk U V y ↔ V.mem (x.val⁻¹ * y.val) :=
  ⟨fun h => @Quotient.exact _ (qs U V) x y h, fun e => Quot.sound (r := (qs U V).r) e⟩

abbrev qg (U V : SubgroupP G) (h : normal U V) : Group (Q U V) :=
  letI := subgroupGroup U
  let c : Con {a // U.mem a} :=
    { toSetoid := qs U V
      mul' := by
        intro a b x y hab hxy
        have t := V.mul_mem (h _ _ (U.inv_mem x.property) hab) hxy
        change V.mem ((a.val * x.val)⁻¹ * (b.val * y.val))
        simpa [mul_assoc] using t }
  c.group

lemma zeroQ (U V : SubgroupP G) (h : normal U V) (x : {a // U.mem a}) :
    mk U V x = (qg U V h).one ↔ V.mem x.val := by
  rw [eq_comm]
  change mk U V ⟨1,U.one_mem⟩ = mk U V x ↔ _
  rw [eqQ]
  simp

def liftQ {U V : SubgroupP G} {W T : SubgroupP L}
    (h : normal U V) (k : normal W T)
    (f : {a // U.mem a} → {a // W.mem a})
    (hf : ∀ x y : {a // U.mem a}, V.mem (x.val⁻¹ * y.val) → T.mem ((f x).val⁻¹ * (f y).val))
    (hm : ∀ x y : {a // U.mem a}, (f ⟨x.val * y.val, U.mul_mem x.property y.property⟩).val =
      (f x).val * (f y).val) :
    @GroupHom _ _ (qg U V h) (qg W T k) := by
  letI := qg U V h
  letI := qg W T k
  refine ⟨Quot.map f hf, ?_⟩
  · intro x y
    induction x using Quot.inductionOn with | _ x =>
    induction y using Quot.inductionOn with | _ y =>
    exact congrArg (mk W T) (Subtype.ext (hm x y))

variable (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)

abbrev d := S.d n 0 (Nat.zero_le _)
abbrev s := S.s n 0 (Nat.zero_le _)

abbrev M : SubgroupP (S.G n) where
  mem := mooreMem S n
  one_mem := by
    cases n with
    | zero => trivial
    | succ k => exact fun _ _ => one _
  mul_mem := by
    cases n with
    | zero => exact fun _ _ => trivial
    | succ k =>
      intro x y hx hy i hi
      rw [GroupHom.map_mul, hx i hi, hy i hi, one_mul]
  inv_mem := by
    cases n with
    | zero => exact fun _ => trivial
    | succ k =>
      intro x hx i hi
      rw [inv, hx i hi, inv_one]

abbrev Z : SubgroupP (S.G n) where
  mem := mooreCycleMem S n
  one_mem := by
    cases n with
    | zero => trivial
    | succ k => exact ⟨(M S (k+1)).one_mem, one _⟩
  mul_mem := by
    cases n with
    | zero => exact fun _ _ => trivial
    | succ k =>
      intro x y hx hy
      exact ⟨(M S (k+1)).mul_mem hx.1 hy.1, by rw [GroupHom.map_mul, hx.2, hy.2, one_mul]⟩
  inv_mem := by
    cases n with
    | zero => exact fun _ => trivial
    | succ k =>
      intro x hx
      exact ⟨(M S (k+1)).inv_mem hx.1, by rw [inv, hx.2, inv_one]⟩

abbrev B : SubgroupP (S.G n) where
  mem := mooreBoundaryMem S n
  one_mem := ⟨1, (M S (n+1)).one_mem, one _⟩
  mul_mem := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y, (M S (n+1)).mul_mem hx hy, GroupHom.map_mul _ _ _⟩
  inv_mem := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x⁻¹, (M S (n+1)).inv_mem hx, inv _ _⟩

abbrev R : SubgroupP (S.G (n+1)) where
  mem := relCycleMem S H n
  one_mem := ⟨(M S (n+1)).one_mem, by rw [one]; exact (H.sub _).one_mem⟩
  mul_mem := fun hx hy => ⟨(M S (n+1)).mul_mem hx.1 hy.1, by
    rw [GroupHom.map_mul]; exact (H.sub _).mul_mem hx.2 hy.2⟩
  inv_mem := fun hx => ⟨(M S (n+1)).inv_mem hx.1, by rw [inv]; exact (H.sub _).inv_mem hx.2⟩

lemma mc (x : S.G (n+1)) (hx : mooreMem S (n+1) x) :
    mooreCycleMem S n ((d S n).toFun x) := by
  cases n with
  | zero => trivial
  | succ k =>
    have e (i : Nat) (hi : i ≤ k+1) :
        (S.d k i hi).toFun ((d S _).toFun x) = 1 := by
      refine (S.d_d k 0 (i+1) (by omega) (by omega) (by omega) x).symm.trans ?_
      rw [hx i hi, one]
    exact ⟨fun i hi => e (i+1) (by omega), e 0 (by omega)⟩

lemma zm (x : S.G n) (hx : mooreCycleMem S n x) : mooreMem S n x := by
  cases n
  · trivial
  · exact hx.1

lemma bz (x : S.G n) (hx : mooreBoundaryMem S n x) : mooreCycleMem S n x := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact mc S n y hy

lemma mn (z x : S.G n) (hx : mooreMem S n x) : mooreMem S n (z*x*z⁻¹) := by
  cases n
  · trivial
  · intro i hi
    rw [GroupHom.map_mul, GroupHom.map_mul, inv, hx i hi, mul_one, mul_inv_cancel]

lemma bn (z x : S.G n) (hx : mooreBoundaryMem S n x) :
    mooreBoundaryMem S n (z*x*z⁻¹) := by
  obtain ⟨y,hy,rfl⟩ := hx
  refine ⟨_, mn S _ ((s S n).toFun z) y hy, ?_⟩
  unfold s
  rw [GroupHom.map_mul, GroupHom.map_mul, inv, S.d_s_eq]

lemma zn : normal (Z S n) (B S n) := fun z x _ => bn S n z x

abbrev T : SubgroupP (S.G (n+1)) where
  mem := relBoundaryMem S H n
  one_mem := ⟨1,1,(B S (n+1)).one_mem,(M S (n+1)).one_mem,(H.sub _).one_mem,(one_mul _).symm⟩
  mul_mem := by
    rintro _ _ ⟨b,x,hb,hx,ax,rfl⟩ ⟨c,y,hc,hy,ay,rfl⟩
    exact ⟨_,_, (B S (n+1)).mul_mem hb (bn S _ x c hc), (M S (n+1)).mul_mem hx hy,
      (H.sub _).mul_mem ax ay, by group⟩
  inv_mem := by
    rintro _ ⟨b,x,hb,hx,ax,rfl⟩
    exact ⟨_,_,bn S _ x⁻¹ _ ((B S (n+1)).inv_mem hb), (M S (n+1)).inv_mem hx,
      (H.sub _).inv_mem ax, by group⟩

lemma bt (x : S.G (n+1)) (hx : mooreBoundaryMem S (n+1) x) : relBoundaryMem S H n x :=
  ⟨x,1,hx,(M S (n+1)).one_mem,(H.sub _).one_mem,(mul_one _).symm⟩

lemma ht (x : S.G (n+1)) (hx : mooreMem S (n+1) x) (ax : (H.sub _).mem x) :
    relBoundaryMem S H n x := ⟨1,x,(B S (n+1)).one_mem,hx,ax,(one_mul _).symm⟩

def C (x y : G) := x*y*x⁻¹*y⁻¹

lemma cm (f : GroupHom G L) (x y : G) :
    f.toFun (C x y) = C (f.toFun x) (f.toFun y) := by
  simp only [C, GroupHom.map_mul, inv]

lemma cl (y : G) : C 1 y = 1 := by simp [C]
lemma cr (x : G) : C x 1 = 1 := by simp [C]

lemma cp (P : SubgroupP G) {x y : G} (hx : P.mem x) (hy : P.mem y) :
    P.mem (C x y) :=
  P.mul_mem (P.mul_mem (P.mul_mem hx hy) (P.inv_mem hx)) (P.inv_mem hy)

lemma peel (x y : S.G (n+1)) (hy : mooreMem S (n+1) y) :
    mooreBoundaryMem S (n+1)
      (C x y * (C ((s S n).toFun ((d S n).toFun x)) y)⁻¹) := by
  refine ⟨C ((s S _).toFun x) ((s S _).toFun y) *
    (C ((S.s (n+1) 1 (by omega)).toFun x) ((s S _).toFun y))⁻¹, ?_, ?_⟩
  · intro i hi
    unfold s
    rw [GroupHom.map_mul, inv, cm, cm]
    cases i with
    | zero => rw [S.d_s_succ, S.d_s_succ, S.d_s_eq, mul_inv_cancel]
    | succ i =>
      rw [S.d_s_gt n (i+1+1) 0 _ _ (by omega) y]
      simp only [Nat.add_sub_cancel]
      rw [hy i (by omega), one, cr, cr,
        inv_one, one_mul]
  · unfold s d
    rw [GroupHom.map_mul, inv, cm, cm, S.d_s_eq, S.d_s_eq,
      S.d_s_lt n 0 1 (by omega) _ (by omega)]

lemma tn : normal (R S H n) (T S H n) := by
  rintro z _ hz ⟨b,y,hb,hy,ay,rfl⟩
  have t := (T S H n).mul_mem (bt S H n _ (peel S n z y hy))
    (ht S H n _ (by
      unfold C
      exact (M S (n+1)).mul_mem (mn S _ _ y hy) ((M S (n+1)).inv_mem hy))
      (cp (H.sub (n+1)) (H.s_closed n 0 (Nat.zero_le _) _ hz.2) ay))
  have u := (T S H n).mul_mem (bt S H n _ (bn S _ z b hb))
    ((T S H n).mul_mem t (ht S H n y hy ay))
  unfold C at u
  convert u using 1
  group

lemma high (x y : S.G (n+2)) (hx : relCycleMem S H (n+1) x)
    (hy : relCycleMem S H (n+1) y) : relBoundaryMem S H (n+1) (C x y) := by
  let a := S.s (n+2) 1 (by omega)
  let b := S.s (n+2) 2 (by omega)
  let w := C ((s S _).toFun x) ((s S _).toFun y) *
    (C (a.toFun x) (a.toFun y))⁻¹ * C (b.toFun x) (a.toFun y)
  have hw : mooreMem S (n+3) w := by
    intro i hi
    unfold w a b s
    rw [GroupHom.map_mul, GroupHom.map_mul, inv, cm, cm, cm]
    cases i with
    | zero =>
      rw [S.d_s_succ, S.d_s_succ, S.d_s_eq, S.d_s_eq,
        S.d_s_lt (n+1) 1 2 (by omega) _ (by omega), hx.1 0 (by omega), one, cl,
        mul_inv_cancel, one_mul]
    | succ i =>
      rw [S.d_s_gt (n+1) (i+1+1) 0 _ _ (by omega) y]
      simp only [Nat.add_sub_cancel]
      rw [hy.1 i (by omega), one, cr]
      cases i with
      | zero => rw [S.d_s_succ, S.d_s_succ, S.d_s_eq, one_mul, inv_mul_cancel]
      | succ i =>
        rw [S.d_s_gt (n+1) (i+1+1+1) 1 _ _ (by omega) y]
        simp only [Nat.add_sub_cancel]
        rw [hy.1 (i+1) (by omega),
          one, cr, cr, inv_one, one_mul, one_mul]
  let u := (d S (n+1)).toFun x
  let v := (d S (n+1)).toFun y
  let t := (C ((s S _).toFun u) ((s S _).toFun v))⁻¹ *
    C ((S.s (n+1) 1 (by omega)).toFun u) ((s S _).toFun v)
  have e : (d S _).toFun w = C x y * t := by
    unfold w a b t u v s d
    rw [GroupHom.map_mul, GroupHom.map_mul, inv, cm, cm, cm, S.d_s_eq, S.d_s_eq,
      S.d_s_lt (n+1) 0 1 (by omega) _ (by omega),
      S.d_s_lt (n+1) 0 1 (by omega) _ (by omega),
      S.d_s_lt (n+1) 0 2 (by omega) _ (by omega), mul_assoc]
  have ht' : (H.sub (n+2)).mem t :=
    (H.sub _).mul_mem ((H.sub _).inv_mem (cp (H.sub (n+2))
      (H.s_closed _ 0 (Nat.zero_le _) _ hx.2) (H.s_closed _ 0 (Nat.zero_le _) _ hy.2)))
      (cp (H.sub (n+2)) (H.s_closed (n+1) 1 (by omega) _ hx.2) (H.s_closed _ 0 (Nat.zero_le _) _ hy.2))
  refine ⟨_, t⁻¹, ⟨w, hw, e⟩, ?_, (H.sub _).inv_mem ht', by group⟩
  have h := (M S (n+2)).mul_mem ((M S (n+2)).inv_mem (zm S _ _ (mc S _ w hw)))
    (cp (M S (n+2)) hx.1 hy.1)
  rw [e] at h
  simpa [mul_assoc] using h

local instance P : Group («PiType» S n) := qg _ _ (zn S n)
local instance F : Group (PiRelType S H n) := qg _ _ (tn S H n)
abbrev D := subSimplicialGroup S H

lemma commQ (U V : SubgroupP G) (h : normal U V)
    (hc : ∀ x y, U.mem x → U.mem y → V.mem (C x y)) (u v : Q U V) :
    (qg U V h).mul u v = (qg U V h).mul v u := by
  induction u using Quot.inductionOn with | _ x =>
  induction v using Quot.inductionOn with | _ y =>
  symm
  apply (eqQ U V ⟨_, U.mul_mem y.2 x.2⟩ ⟨_, U.mul_mem x.2 y.2⟩).mpr
  simpa [C, mul_assoc] using hc _ _ (U.inv_mem x.2) (U.inv_mem y.2)

lemma ac (x y : S.G (n+1)) (hx : mooreCycleMem S (n+1) x)
    (hy : mooreCycleMem S (n+1) y) : mooreBoundaryMem S (n+1) (C x y) := by
  have t := peel S n x y hy.1
  unfold d at t
  rwa [hx.2, one, cl, inv_one, mul_one] at t

lemma sm (x : (D S H).G n) :
    mooreMem (D S H) n x ↔ mooreMem S n x.1 := by
  cases n
  · exact Iff.rfl
  · exact ⟨fun h i hi => congrArg Subtype.val (h i hi), fun h i hi => Subtype.ext (h i hi)⟩

lemma sz (x : (D S H).G n) :
    mooreCycleMem (D S H) n x ↔ mooreCycleMem S n x.1 := by
  cases n
  · exact Iff.rfl
  · exact ⟨fun h => ⟨(sm S H _ x).mp h.1, congrArg Subtype.val h.2⟩,
      fun h => ⟨(sm S H _ x).mpr h.1, Subtype.ext h.2⟩⟩

def inc : @GroupHom _ _ (P (D S H) n) (P S n) :=
  liftQ (zn (D S H) n) (zn S n) (fun x => ⟨x.1.1, (sz S H n x.1).mp x.2⟩)
    (by
      rintro x y ⟨w,hw,e⟩
      exact ⟨w.1,(sm S H _ w).mp hw, congrArg Subtype.val e⟩)
    (fun _ _ => rfl)

lemma zr (x : S.G (n+1)) (hx : mooreCycleMem S (n+1) x) :
    relCycleMem S H n x :=
  ⟨hx.1, by rw [hx.2]; exact (H.sub _).one_mem⟩

def j : @GroupHom _ _ (P S (n+1)) (F S H n) :=
  liftQ (zn _ _) (tn _ _ _) (fun x => ⟨x.1, zr S H n x.1 x.2⟩)
    (fun _ _ => bt S H n _) (fun _ _ => rfl)

def dx (x : {a // relCycleMem S H n a}) :
    {a // mooreCycleMem (D S H) n a} :=
  ⟨⟨(d S n).toFun x.1,x.2.2⟩,(sz S H n _).mpr (mc S n _ x.2.1)⟩

def delta : @GroupHom _ _ (F S H n) (P (D S H) n) :=
  liftQ (tn _ _ _) (zn _ _) (dx S H n)
    (by
      rintro x y ⟨b,w,hb,hw,aw,e⟩
      refine ⟨⟨w,aw⟩,(sm S H _ _).mpr hw,Subtype.ext ?_⟩
      change (d S n).toFun w = ((d S n).toFun x.1)⁻¹ * (d S n).toFun y.1
      rw [← inv, ← GroupHom.map_mul, e, GroupHom.map_mul]
      unfold d
      rw [(bz S _ b hb).2, one_mul])
    (fun _ _ => Subtype.ext (GroupHom.map_mul (d S n) _ _))

lemma ex1 (u : «PiType» S (n+1)) :
    (∃ v, (inc S H (n+1)).toFun v = u) ↔ (j S H n).toFun u = (F S H n).one := by
  constructor
  · rintro ⟨v,rfl⟩
    induction v using Quot.inductionOn with | _ x =>
    exact (zeroQ _ _ (tn S H n) ⟨x.1.1,zr S H n _ ((sz S H _ x.1).mp x.2)⟩).mpr
      (ht S H n _ ((sz S H _ x.1).mp x.2).1 x.1.2)
  · induction u using Quot.inductionOn with | _ x =>
    intro h
    obtain ⟨b,w,hb,hw,aw,e⟩ :=
      (zeroQ _ _ (tn S H n) ⟨x.1,zr S H n _ x.2⟩).mp h
    have wz : mooreCycleMem S (n+1) w := by
      have z := (Z S (n+1)).mul_mem ((Z S (n+1)).inv_mem (bz S _ _ hb)) x.2
      rw [e, inv_mul_cancel_left] at z
      exact z
    refine ⟨piMk _ _ ⟨⟨w,aw⟩,(sz S H _ _).mpr wz⟩, ?_⟩
    apply (eqQ (Z S (n+1)) (B S (n+1)) ⟨w,wz⟩ x).mpr
    change mooreBoundaryMem S _ (w⁻¹ * x.1)
    rw [e, ← mul_assoc]
    simpa using bn S _ w⁻¹ b hb

lemma ex2 (u : PiRelType S H n) :
    (∃ v, (j S H n).toFun v = u) ↔ (delta S H n).toFun u = (P (D S H) n).one := by
  constructor
  · rintro ⟨v,rfl⟩
    induction v using Quot.inductionOn with | _ x =>
    apply congrArg (piMk (D S H) n)
    exact Subtype.ext (Subtype.ext x.2.2)
  · induction u using Quot.inductionOn with | _ x =>
    intro h
    obtain ⟨w,hw,e⟩ := (zeroQ _ _ (zn (D S H) n) (dx S H n x)).mp h
    have a : (d S n).toFun w.1 = (d S n).toFun x.1 := congrArg Subtype.val e
    have m := (sm S H _ w).mp hw
    have z : mooreCycleMem S (n+1) (x.1 * w.1⁻¹) :=
      ⟨(M S (n+1)).mul_mem x.2.1 ((M S (n+1)).inv_mem m), by
        unfold d at a
        rw [GroupHom.map_mul, inv, a, mul_inv_cancel]⟩
    refine ⟨piMk S _ ⟨_,z⟩, ?_⟩
    apply (eqQ (R S H n) (T S H n) ⟨_,zr S H n _ z⟩ x).mpr
    simpa [mul_assoc] using ht S H n w.1 m w.2

lemma ex3 (u : «PiType» (D S H) n) :
    (∃ v, (delta S H n).toFun v = u) ↔ (inc S H n).toFun u = (P S n).one := by
  constructor
  · rintro ⟨v,rfl⟩
    induction v using Quot.inductionOn with | _ x =>
    exact (zeroQ _ _ (zn S n) ⟨_,mc S n x.1 x.2.1⟩).mpr ⟨x.1,x.2.1,rfl⟩
  · induction u using Quot.inductionOn with | _ x =>
    intro h
    obtain ⟨w,hw,e⟩ := (zeroQ _ _ (zn S n) ⟨_,(sz S H n x.1).mp x.2⟩).mp h
    refine ⟨piRelMk S H n ⟨w,hw,by rw [e]; exact x.1.2⟩, ?_⟩
    exact congrArg (piMk (D S H) n) (Subtype.ext (Subtype.ext e))

lemma cn (a : IsSimplicialAbelian S) : normal (M S n) (H.sub n) := by
  intro z x _ hx
  rw [a n z x, mul_assoc, mul_inv_cancel, mul_one]
  exact hx

abbrev chain (a : IsSimplicialAbelian S) : Group (RelMooreChain S H n) :=
  qg _ _ (cn S H n a)

def bd (a : IsSimplicialAbelian S) :
    @GroupHom _ _ (chain S H (n+1) a) (chain S H n a) :=
  liftQ (cn S H (n+1) a) (cn S H n a)
    (fun x => ⟨_,zm S n _ (mc S n x.1 x.2)⟩)
    (by
      intro x y h
      change (H.sub n).mem (((d S n).toFun x.1)⁻¹ * (d S n).toFun y.1)
      rw [← inv, ← GroupHom.map_mul]
      exact H.d_closed n 0 _ _ h)
    (fun x y => (d S n).map_mul _ _)

lemma homol (a : IsSimplicialAbelian S) :
    IsRelMooreHomology S H n (chain S H (n+1) a) (chain S H n a) (chain S H (n+2) a)
      (bd S H n a) (bd S H (n+1) a) _ (F S H n) := by
  let _ := chain S H n a
  let _ := chain S H (n+1) a
  let _ := chain S H (n+2) a
  let K := {c // (bd S H n a).toFun c = 1}
  let U := {x // relCycleMem S H n x}
  let f : U → RelMooreChain S H (n+1) :=
    fun x => relChainMk S H _ ⟨x.1,x.2.1⟩
  have hf (x : U) : (bd S H n a).toFun (f x) = 1 :=
    (zeroQ _ _ (cn S H n a) ⟨_,zm S n _ (mc S n x.1 x.2.1)⟩).mpr x.2.2
  have sur (c : K) : ∃ x : U, f x = c.1 := by
    obtain ⟨c,hc⟩ := c
    induction c using Quot.inductionOn with | _ x =>
    exact ⟨⟨x.1,x.2,(zeroQ _ _ (cn S H n a) ⟨_,zm S n _ (mc S n x.1 x.2)⟩).mp hc⟩, rfl⟩
  choose r hr using sur
  let p := fun c : K => piRelMk S H n (r c)
  have pe (c : K) (x : U) (e : f x = c.1) : p c = piRelMk S H n x := by
    apply (eqQ (R S H n) (T S H n) (r c) x).mpr
    exact ht S H n _ ((M S (n+1)).mul_mem ((M S (n+1)).inv_mem (r c).2.1) x.2.1)
      ((eqQ (M S (n+1)) (H.sub _) ⟨_,(r c).2.1⟩ ⟨_,x.2.1⟩).mp ((hr c).trans e.symm))
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · exact pe _ ⟨1,(R S H n).one_mem⟩ rfl
  · intro x y
    apply pe _ ⟨_,(R S H n).mul_mem (r x).2 (r y).2⟩
    exact congrArg₂ (· * ·) (hr x) (hr y)
  · intro m
    induction m using Quot.inductionOn with | _ x =>
    exact ⟨⟨f x,hf x⟩,pe _ x rfl⟩
  · intro c
    change piRelMk S H n (r c) = (F S H n).one ↔ _
    rw [← hr c]
    constructor
    · intro h
      obtain ⟨b,w,⟨y,hy,rfl⟩,_,aw,e⟩ := (zeroQ _ _ (tn S H n) (r c)).mp h
      refine ⟨relChainMk S H _ ⟨y,hy⟩, ?_⟩
      apply (eqQ (M S (n+1)) (H.sub _) ⟨_,zm S _ _ (mc S _ y hy)⟩ ⟨_,(r c).2.1⟩).mpr
      change (H.sub (n+1)).mem (((d S (n+1)).toFun y)⁻¹ * (r c).1)
      unfold d
      rw [e, inv_mul_cancel_left]
      exact aw
    · rintro ⟨v,hv⟩
      induction v using Quot.inductionOn with | _ y =>
      have e := (eqQ (M S (n+1)) (H.sub _) ⟨_,zm S _ _ (mc S _ y.1 y.2)⟩
        ⟨_,(r c).2.1⟩).mp hv
      apply (zeroQ _ _ (tn S H n) (r c)).mpr
      exact ⟨_,_,⟨y.1,y.2,rfl⟩,(M S (n+1)).mul_mem
        ((M S (n+1)).inv_mem (zm S _ _ (mc S _ y.1 y.2))) (r c).2.1, e,
        (mul_inv_cancel_left _ _).symm⟩

variable {S A : SimplicialGroup} (q : SimplicialHom S A) (J : SimplicialSubgroup S)

lemma fm (x : S.G n) (hx : mooreMem S n x) :
    mooreMem A n ((q.level n).toFun x) := by
  cases n
  · trivial
  · intro i hi
    rw [← q.comm_d, hx i hi, one]

lemma fz (x : S.G n) (hx : mooreCycleMem S n x) :
    mooreCycleMem A n ((q.level n).toFun x) := by
  cases n
  · trivial
  · exact ⟨fm _ q _ hx.1, by rw [← q.comm_d, hx.2, one]⟩

lemma fb (x : S.G n) (hx : mooreBoundaryMem S n x) :
    mooreBoundaryMem A n ((q.level n).toFun x) := by
  obtain ⟨w,hw,rfl⟩ := hx
  exact ⟨_,fm _ q w hw, (q.comm_d n 0 _ w).symm⟩

def fa : GroupHom («PiType» S n) («PiType» A n) :=
  liftQ (zn S n) (zn A n) (fun x => ⟨_,fz n q x.1 x.2⟩)
    (by
      intro x y h
      have e := fb n q _ h
      rw [GroupHom.map_mul, inv] at e
      exact e)
    (fun x y => (q.level n).map_mul _ _)

abbrev I := imageSubgroup q J

def fs : SimplicialHom (D S J) (D A (I q J)) where
  level k := ⟨fun x => ⟨_,x.1,x.2,rfl⟩,fun x y => Subtype.ext ((q.level k).map_mul x.1 y.1)⟩
  comm_d k i hi x := Subtype.ext (q.comm_d k i hi x.1)
  comm_s k i hi x := Subtype.ext (q.comm_s k i hi x.1)

lemma fr (x : S.G (n+1)) (hx : relCycleMem S J n x) :
    relCycleMem A (I q J) n ((q.level _).toFun x) :=
  ⟨fm _ q _ hx.1,_,hx.2,q.comm_d _ _ _ _⟩

def fq : GroupHom (PiRelType S J n) (PiRelType A (I q J) n) :=
  liftQ (tn S J n) (tn A (I q J) n) (fun x => ⟨_,fr n q J x.1 x.2⟩)
    (by
      rintro x y ⟨b,w,hb,hw,aw,e⟩
      refine ⟨_,_,fb _ q b hb,fm _ q w hw,⟨w,aw,rfl⟩,?_⟩
      change ((q.level _).toFun x.1)⁻¹ * (q.level _).toFun y.1 = _
      rw [← inv, ← GroupHom.map_mul, e, GroupHom.map_mul])
    (fun x y => (q.level _).map_mul _ _)

lemma it (g : S.G 0) (hg : (J.sub 0).mem g) :
    (J.sub n).mem (iterS0 S n g) := by
  induction n with
  | zero => exact hg
  | succ k ih => exact J.s_closed k 0 (Nat.zero_le _) _ ih

lemma rc (g : S.G (n+1)) (hg : (J.sub _).mem g)
    (x : S.G (n+1)) (hx : relCycleMem S J n x) :
    relCycleMem S J n (g*x*g⁻¹) := by
  have a := J.d_closed n 0 (Nat.zero_le _) _ hg
  refine ⟨mn S _ g x hx.1, ?_⟩
  rw [GroupHom.map_mul, GroupHom.map_mul, inv]
  exact (J.sub _).mul_mem ((J.sub _).mul_mem a hx.2) ((J.sub _).inv_mem a)

noncomputable section

variable (S)

lemma onto : Function.Surjective (Abelianization.of (G := G)) :=
  fun x => QuotientGroup.induction_on x fun y => ⟨y,rfl⟩

def am (f : GroupHom G L) := gh (Abelianization.map (mh f))

lemma amof (f : GroupHom G L) (x : G) :
    (am f).toFun (Abelianization.of x) = Abelianization.of (f.toFun x) :=
  Abelianization.map_of (mh f) x

def abG : SimplicialGroup where
  G k := Abelianization (S.G k)
  grp _ := inferInstance
  d k i h := am (S.d k i h)
  s k i h := am (S.s k i h)
  d_d k i j hi hj e x := by
    obtain ⟨y,rfl⟩ := onto x
    simp only [amof, S.d_d k i j hi hj e]
  s_s k i j hi hj e x := by
    obtain ⟨y,rfl⟩ := onto x
    simp only [amof, S.s_s k i j hi hj e]
  d_s_lt k i j hi hj e x := by
    obtain ⟨y,rfl⟩ := onto x
    simp only [amof, S.d_s_lt k i j hi hj e]
  d_s_eq k j hj x := by
    obtain ⟨y,rfl⟩ := onto x
    simp only [amof, S.d_s_eq]
  d_s_succ k j hj x := by
    obtain ⟨y,rfl⟩ := onto x
    simp only [amof, S.d_s_succ]
  d_s_gt k i j hi hj e x := by
    obtain ⟨y,rfl⟩ := onto x
    simp only [amof, S.d_s_gt k i j hi hj e]

def abQ : SimplicialHom S (abG S) where
  level _ := gh Abelianization.of
  comm_d _ _ _ _ := rfl
  comm_s _ _ _ _ := rfl

lemma absur : Function.Surjective (abQ S |>.level n).toFun := onto

lemma universal : IsAbelianization S (abG S) (abQ S) := by
  refine ⟨fun k x y => @mul_comm (Abelianization (S.G k)) _ x y, ?_⟩
  intro L hl f
  let g (k : Nat) : GroupHom ((abG S).G k) (L.G k) :=
    letI : CommGroup (L.G k) := { L.grp k with mul_comm := hl k }
    gh (Abelianization.lift (mh (f.level k)))
  have ge (k : Nat) (x : S.G k) :
      (g k).toFun ((abQ S |>.level k).toFun x) = (f.level k).toFun x := rfl
  constructor
  · refine ⟨⟨g,?_,?_⟩,ge⟩
    · intro k i hi x
      obtain ⟨y,rfl⟩ := absur (S := S) (n := _) x
      rw [← (abQ S).comm_d, ge, ge, f.comm_d]
    · intro k i hi x
      obtain ⟨y,rfl⟩ := absur (S := S) (n := _) x
      rw [← (abQ S).comm_s, ge, ge, f.comm_s]
  · intro u v e k x
    obtain ⟨y,rfl⟩ := absur (S := S) (n := _) x
    exact e k y

section Kan

variable (X : SimplicialSet)

def rels (k : Nat) : Set (FreeGroup (X.S (k+1))) :=
  Set.range fun y => FreeGroup.of (X.s k 0 (Nat.zero_le _) y)

abbrev W (k : Nat) := PresentedGroup (rels X k)

def t (k : Nat) (x : X.S (k+1)) : W X k := PresentedGroup.of x

lemma ts (k : Nat) (y : X.S k) : t X k (X.s k 0 (Nat.zero_le _) y) = 1 :=
  PresentedGroup.one_of_mem (rels := rels X k)
    (x := FreeGroup.of (X.s k 0 (Nat.zero_le _) y)) ⟨y,rfl⟩

variable {X} {k : Nat}

def extg (f : X.S (k+1) → G) (h : ∀ y, f (X.s k 0 (Nat.zero_le _) y) = 1) :
    GroupHom (W X k) G :=
  gh (PresentedGroup.toGroup (f := f) (by
    rintro _ ⟨y,rfl⟩
    simpa using h y))

lemma ev (f : X.S (k+1) → G) (h : ∀ y, f (X.s k 0 (Nat.zero_le _) y) = 1)
    (x : X.S (k+1)) : (extg f h).toFun (t X k x) = f x :=
  PresentedGroup.toGroup.of _

lemma uniq (u v : GroupHom (W X k) G) (e : ∀ x, u.toFun (t X k x) = v.toFun (t X k x)) :
    ∀ x, u.toFun x = v.toFun x :=
  DFunLike.congr_fun (show mh u = mh v from PresentedGroup.ext e)

lemma twice {Y : Type} [Group Y] (f : GroupHom L G) (g : GroupHom (W X k) L)
    (a : GroupHom Y G) (b : GroupHom (W X k) Y)
    (e : ∀ x, f.toFun (g.toFun (t X k x)) = a.toFun (b.toFun (t X k x))) :
    ∀ x, f.toFun (g.toFun x) = a.toFun (b.toFun x) :=
  uniq (gh ((mh f).comp (mh g))) (gh ((mh a).comp (mh b))) e

lemma cancel (f : GroupHom G (W X k)) (g : GroupHom (W X k) G)
    (e : ∀ x, f.toFun (g.toFun (t X k x)) = t X k x) :
    ∀ x, f.toFun (g.toFun x) = x :=
  uniq (gh ((mh f).comp (mh g))) (gh (MonoidHom.id _)) e

variable (X)

def kd (m : Nat) : ∀ i, i ≤ m+1 → GroupHom (W X (m+1)) (W X m)
  | 0, _ => extg (fun x => t X m (X.d (m+1) 1 (by omega) x) *
      (t X m (X.d (m+1) 0 (by omega) x))⁻¹) (by
        intro y
        rw [X.d_s_succ, X.d_s_eq, mul_inv_cancel])
  | i+1, hi => extg (fun x => t X m (X.d (m+1) (i+2) (by omega) x)) (by
      intro y
      rw [X.d_s_gt m (i+2) 0 _ _ (by omega), ts])

def ks (m i : Nat) (hi : i ≤ m) : GroupHom (W X m) (W X (m+1)) :=
  extg (fun x => t X (m+1) (X.s (m+1) (i+1) (by omega) x)) (by
    intro y
    rw [← X.s_s m 0 i _ hi (by omega), ts])

lemma dz (m : Nat) (x : X.S (m+2)) :
    (kd X m 0 (Nat.zero_le _)).toFun (t X (m+1) x) =
    t X m (X.d (m+1) 1 (by omega) x) * (t X m (X.d (m+1) 0 (by omega) x))⁻¹ := by
  simp only [kd, ev]

lemma dp (m i : Nat) (hi : i+1 ≤ m+1) (x : X.S (m+2)) :
    (kd X m (i+1) hi).toFun (t X (m+1) x) = t X m (X.d (m+1) (i+2) (by omega) x) := by
  simp only [kd, ev]

lemma sp (m i : Nat) (hi : i ≤ m) (x : X.S (m+1)) :
    (ks X m i hi).toFun (t X m x) = t X (m+1) (X.s (m+1) (i+1) (by omega) x) :=
  ev _ _ _

set_option maxHeartbeats 1500000 in
def loopG : SimplicialGroup where
  G := W X
  grp _ := inferInstance
  d := kd X
  s := ks X
  d_d m i j hi hj e := by
    refine twice _ _ _ _ ?_
    intro x
    cases j with
    | zero => omega
    | succ j =>
      simp only [Nat.add_sub_cancel]
      cases i with
      | zero =>
        cases j with
        | zero =>
          rw [dp, dz, dz, GroupHom.map_mul, inv, dz, dz,
            X.d_d (m+1) 1 2 _ _ (by omega), X.d_d (m+1) 0 2 _ _ (by omega),
            X.d_d (m+1) 0 1 _ _ (by omega)]
          simp only [Nat.reduceSub]
          group
        | succ j =>
          rw [dp, dz, dz, GroupHom.map_mul, inv, dp, dp,
            X.d_d (m+1) 1 (j+1+2) _ _ (by omega), X.d_d (m+1) 0 (j+1+2) _ _ (by omega)] <;> rfl
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          rw [dp, dp, dp, dp, X.d_d (m+1) (i+2) (j+1+2) _ _ (by omega)] <;> rfl
  s_s m i j hi hj e := by
    refine twice _ _ _ _ ?_
    intro x
    rw [sp, sp, sp, sp, X.s_s (m+1) (i+1) (j+1) _ _ (by omega)]
  d_s_lt m i j hi hj e := by
    refine twice _ _ _ _ ?_
    intro x
    cases j with
    | zero => omega
    | succ j =>
      simp only [Nat.add_sub_cancel]
      cases i with
      | zero =>
        rw [sp, dz, dz, GroupHom.map_mul, inv, sp, sp,
          X.d_s_lt (m+1) 1 (j+1+1) (by omega) _ (by omega),
          X.d_s_lt (m+1) 0 (j+1+1) (by omega) _ (by omega)] <;> rfl
      | succ i =>
        rw [sp, dp, dp, sp, X.d_s_lt (m+1) (i+2) (j+1+1) (by omega) _ (by omega)] <;> rfl
  d_s_eq m j hj := by
    refine cancel _ _ ?_
    intro x
    rw [sp]
    cases j with
    | zero =>
      rw [dz, X.d_s_eq, X.d_s_lt m 0 1 (by omega) _ (by omega)]
      simp only [Nat.reduceSub, ts, inv_one, mul_one]
    | succ j => rw [dp, X.d_s_eq]
  d_s_succ m j hj := by
    refine cancel _ _ ?_
    intro x
    rw [sp, dp, X.d_s_succ]
  d_s_gt m i j hi hj e := by
    refine twice _ _ _ _ ?_
    intro x
    cases i with
    | zero => omega
    | succ i =>
      cases i with
      | zero => omega
      | succ i =>
        simp only [Nat.add_sub_cancel]
        rw [sp, dp, dp, sp, X.d_s_gt (m+1) (i+1+2) (j+1) _ _ (by omega)] <;> rfl

lemma kan : IsKanLoopGroup X (loopG X) (t X) :=
  ⟨ts X, dz X, fun m i hi => dp X m i (by omega), sp X,
    fun _ _ _ f h => ⟨⟨extg f h, ev f h⟩, uniq⟩⟩

variable (K : SimplicialSubset X)

def ki (m : Nat) : GroupHom (W (subSimplicialSet X K) m) (W X m) :=
  extg (fun x => t X m x.1) (fun y => ts X m y.1)

lemma ke (m : Nat) (x : (subSimplicialSet X K).S (m+1)) :
    (ki X K m).toFun (t _ m x) = t X m x.1 := ev _ _ _

def kin : SimplicialHom (loopG (subSimplicialSet X K)) (loopG X) where
  level := ki X K
  comm_d m i hi := by
    refine twice (ki X K m) (kd (subSimplicialSet X K) m i hi)
      (kd X m i hi) (ki X K (m+1)) ?_
    intro x
    cases i
    · rw [dz, GroupHom.map_mul, inv, ke, ke, ke, dz] <;> rfl
    · rw [dp, ke, ke, dp] <;> rfl
  comm_s m i hi := by
    refine twice (ki X K (m+1)) (ks (subSimplicialSet X K) m i hi)
      (ks X m i hi) (ki X K m) ?_
    intro x
    rw [sp, ke, ke, sp] <;> rfl

end Kan
end

end MooreProof

open MooreProof

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_235470.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro S
    refine ⟨fun n z x _ => bn S n z x, ?_⟩
    intro n
    refine ⟨subgroupGroup (Z S n), P S n, fun _ _ => rfl, ⟨rfl,fun _ _ => rfl⟩, ?_⟩
    intro hn
    cases n with
    | zero => omega
    | succ k => exact commQ _ _ (zn S (k+1)) (ac S k)
  · intro S H
    refine ⟨P S, P (D S H), F S H, inc S H, j S H, delta S H,
      fun n => tn S H n, fun n x y => ⟨(R S H n).mul_mem x.2 y.2,rfl⟩,
      fun n x => ⟨(sz S H n x.1).mp x.2,rfl⟩,
      fun n x => ⟨zr S H n _ x.2,rfl⟩,
      fun n x => ⟨(dx S H n x).2,rfl⟩, ?_, ex1 S H, ex2 S H, ex3 S H⟩
    intro n hn
    cases n with
    | zero => omega
    | succ k => exact commQ _ _ (tn S H (k+1)) (high S H k)
  · exact fun S => ⟨abG S,abQ S,universal S⟩
  · intro S H a
    refine ⟨fun n => chain S H n a, fun n => bd S H n a, F S H,
      fun n x => ⟨zm S n _ (mc S n x.1 x.2),rfl⟩, ?_, fun n => homol S H n a⟩
    intro n u
    induction u using Quot.inductionOn with | _ x =>
    exact congrArg (relChainMk S H n) (Subtype.ext (mc S (n+1) x.1 x.2).2)
  · intro S A q H a
    let J := imageSubgroup q H
    refine ⟨P S, P (D S H), F S H, P A, P (D A J), F A J,
      inc S H, j S H, delta S H, inc A J, j A J, delta A J,
      fun n => fa n q, fun n => fa n (fs q H), fun n => fq n q H,
      fun n x => ⟨fr n q H _ x.2,rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro n u
      induction u using Quot.inductionOn with | _ x => rfl
    · intro n u
      induction u using Quot.inductionOn with | _ x => rfl
    · intro n u
      induction u using Quot.inductionOn with | _ x =>
      exact congrArg (piMk (D A J) n) (Subtype.ext (Subtype.ext
        (q.comm_d n 0 (Nat.zero_le _) x.1)))
    · intro n g hg x
      refine ⟨rc n H _ (it (n+1) H g hg) _ x.2, ?_⟩
      apply congrArg (piRelMk A J n)
      apply Subtype.ext
      change (q.level (n+1)).toFun (iterS0 S (n+1) g * x.1 * (iterS0 S (n+1) g)⁻¹) =
        (q.level (n+1)).toFun x.1
      rw [GroupHom.map_mul, GroupHom.map_mul, inv, a _ _ ((q.level _).toFun x.1),
        mul_assoc, mul_inv_cancel, mul_one]
  · intro X K
    exact ⟨loopG X,t X,loopG (subSimplicialSet X K),t _,kin X K,kan X,kan _,ke X K⟩
