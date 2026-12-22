import OMAStatements.S_mo_450027
import Mathlib

-- Problem: mo-450027
-- Upstream: https://mathoverflow.net/questions/450027
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_450027
open OMA.S_mo_450027
universe v
variable {A : AbCat.{v}}

abbrev homGroup (X Y : A.Obj) : AddCommGroup (A.Hom X Y) := by
  letI : Zero (A.Hom X Y) := ⟨A.zero X Y⟩
  letI : Add (A.Hom X Y) := ⟨A.add⟩
  letI : Neg (A.Hom X Y) := ⟨A.neg⟩
  exact { add := A.add
          zero := A.zero X Y
          neg := A.neg
          add_assoc := A.add_assoc
          zero_add := A.zero_add
          add_zero := fun f => by change A.add f (A.zero X Y) = f; rw [A.add_comm, A.zero_add]
          neg_add_cancel := A.add_left_neg
          add_comm := A.add_comm
          nsmul := nsmulRec
          zsmul := zsmulRec }

theorem cz {X Y Z : A.Obj} (g : A.Hom Y Z) :
    A.comp g (A.zero X Y) = A.zero X Z :=
  (zeroIdeal A).comp_left g rfl

theorem zc {X Y Z : A.Obj} (f : A.Hom X Y) :
    A.comp (A.zero Y Z) f = A.zero X Z :=
  (zeroIdeal A).comp_right f rfl

theorem cn {X Y Z : A.Obj} (g : A.Hom Y Z) (f : A.Hom X Y) :
    A.comp g (A.neg f) = A.neg (A.comp g f) := by
  let := homGroup (A := A) X Z
  have h := A.comp_add_right g (A.neg f) f
  rw [A.add_left_neg, cz] at h
  change 0 = A.comp g (A.neg f) + A.comp g f at h
  change _ = -(A.comp g f)
  exact eq_neg_of_add_eq_zero_left h.symm

theorem nc {X Y Z : A.Obj} (g : A.Hom Y Z) (f : A.Hom X Y) :
    A.comp (A.neg g) f = A.neg (A.comp g f) := by
  let := homGroup (A := A) X Z
  have h := A.comp_add_left (A.neg g) g f
  rw [A.add_left_neg, zc] at h
  change 0 = A.comp (A.neg g) f + A.comp g f at h
  change _ = -(A.comp g f)
  exact eq_neg_of_add_eq_zero_left h.symm

theorem nz (X Y : A.Obj) : A.neg (A.zero X Y) = A.zero X Y := by
  let := homGroup (A := A) X Y
  exact neg_zero

def ra (I : CatIdeal A) : CatIdeal A where
  mem := rightAnnMem I
  zero_mem _ _ _ g _ := cz g
  add_mem hf hg Z k hk := by rw [A.comp_add_right, hf Z k hk, hg Z k hk, A.zero_add]
  neg_mem hf Z k hk := by rw [cn, hf Z k hk, nz]
  comp_left g hf Z k hk := by rw [← A.comp_assoc]; exact hf Z _ (I.comp_right g hk)
  comp_right f hg Z k hk := by rw [← A.comp_assoc, hg Z k hk, zc]

def la (J : CatIdeal A) : CatIdeal A where
  mem := leftAnnMem J
  zero_mem _ _ _ f _ := zc f
  add_mem hf hg X k hk := by rw [A.comp_add_left, hf X k hk, hg X k hk, A.zero_add]
  neg_mem hf X k hk := by rw [nc, hf X k hk, nz]
  comp_left g hf X k hk := by rw [A.comp_assoc, hf X k hk, cz]
  comp_right f hg X k hk := by rw [A.comp_assoc]; exact hg X _ (J.comp_left f hk)

theorem orth_iff (I J : CatIdeal A) :
    IsIdealOrthPair I J ↔ IdealEq J (ra I) ∧ IdealEq I (la J) := by
  constructor
  · intro ⟨h, hJ, hI⟩
    exact ⟨fun X Y f => ⟨fun hf Z g hg => h _ _ _ g f hg hf,
      hJ (ra I) (fun _ _ _ g k hg hk => hk _ g hg) X Y f⟩,
      fun Y Z g => ⟨fun hg X f hf => h _ _ _ g f hg hf,
      hI (la J) (fun _ _ _ g f hg hf => hg _ f hf) Y Z g⟩⟩
  · intro ⟨hJ, hI⟩
    exact ⟨fun X Y Z g f hg hf => (hJ X Y f).mp hf Z g hg,
      fun J' h X Y f hf => (hJ X Y f).mpr (fun Z g hg => h _ _ _ g f hg hf),
      fun I' h Y Z g hg => (hI Y Z g).mpr (fun X f hf => h _ _ _ g f hg hf)⟩

theorem closeOrth (I : CatIdeal A) :
    IsIdealOrthPair (la (ra I)) (ra I) := by
  apply (orth_iff _ _).mpr
  refine ⟨?_, fun _ _ _ => Iff.rfl⟩
  intro X Y f
  constructor
  · intro hf Z g hg
    exact hg X f hf
  · intro hf Z g hg
    exact hf Z g (fun W k hk => hk Z g hg)

theorem gen_id {C : A.Obj → Prop} {T : A.Obj} (h : C T) :
    (genByObjId C).mem T T (A.id T) := fun _ hK => hK T h

theorem fact_mem {C : A.Obj → Prop} {X Y : A.Obj} {f : A.Hom X Y}
    (h : FactorsThrough C f) : (genByObjId C).mem X Y f := by
  obtain ⟨T,a,b,hT,rfl⟩ := h
  have h₁ := (genByObjId C).comp_left a (gen_id hT)
  rw [A.comp_id] at h₁
  exact (genByObjId C).comp_right b h₁

def killFrom (C : A.Obj → Prop) : CatIdeal A where
  mem X Y g := ∀ T, C T → ∀ f : A.Hom T X, A.comp g f = A.zero T Y
  zero_mem _ _ _ _ f := zc f
  add_mem hf hg T hT k := by rw [A.comp_add_left, hf T hT k, hg T hT k, A.zero_add]
  neg_mem hf T hT k := by rw [nc, hf T hT k, nz]
  comp_left g hf T hT k := by rw [A.comp_assoc, hf T hT k, cz]
  comp_right f hg T hT k := by rw [A.comp_assoc]; exact hg T hT _

theorem gen_orth (P : TorsionPair A) :
    IdealProdZero (genByObjId P.F) (genByObjId P.T) := by
  have hF : ∀ F, P.F F → (killFrom P.T).mem F F (A.id F) := by
    intro F hF T hT f
    rw [A.id_comp]
    exact P.hom_zero T F hT hF f
  have hT : ∀ T, P.T T → (ra (genByObjId P.F)).mem T T (A.id T) := by
    intro T hT Z g hg
    exact (hg (killFrom P.T) hF) T hT (A.id T)
  exact fun X Y Z g f hg hf => (hf _ hT) Z g hg

theorem torsion_ra (P : TorsionPair A) {X Y : A.Obj} {f : A.Hom X Y}
    (hf : (ra (genByObjId P.F)).mem X Y f) : FactorsThrough P.T f := by
  obtain ⟨T,F,i,q,hT,hF,he⟩ := P.decomp Y
  have hq := (genByObjId P.F).comp_right q (gen_id hF)
  rw [A.id_comp] at hq
  obtain ⟨b,hb,_⟩ := he.2.1 X f (hf F q hq)
  exact ⟨T,i,b,hT,hb.symm⟩

theorem torsion_la (P : TorsionPair A) {X Y : A.Obj} {f : A.Hom X Y}
    (hf : (la (genByObjId P.T)).mem X Y f) : FactorsThrough P.F f := by
  obtain ⟨T,F,i,q,hT,hF,he⟩ := P.decomp X
  have hi := (genByObjId P.T).comp_left i (gen_id hT)
  rw [A.comp_id] at hi
  obtain ⟨a,ha,_⟩ := he.2.2 Y f (hf T i hi)
  exact ⟨F,a,q,hF,ha.symm⟩

theorem torsion_orth (P : TorsionPair A) :
    IsIdealOrthPair (genByObjId P.F) (genByObjId P.T) := by
  refine ⟨gen_orth P, ?_, ?_⟩
  · intro J h X Y f hf
    exact fact_mem (torsion_ra P (fun Z g hg => h _ _ _ g f hg hf))
  · intro I h X Y f hf
    exact fact_mem (torsion_la P (fun Z g hg => h _ _ _ f g hf hg))

theorem torsion_fact_T (P : TorsionPair A) (X Y : A.Obj) (f : A.Hom X Y) :
    (genByObjId P.T).mem X Y f ↔ FactorsThrough P.T f :=
  ⟨fun hf => torsion_ra P (fun _Z g hg => gen_orth P _ _ _ g f hg hf), fact_mem⟩

theorem torsion_fact_F (P : TorsionPair A) (X Y : A.Obj) (f : A.Hom X Y) :
    (genByObjId P.F).mem X Y f ↔ FactorsThrough P.F f :=
  ⟨fun hf => torsion_la P (fun _Z g hg => gen_orth P _ _ _ f g hf hg), fact_mem⟩

theorem gen_idem (C : A.Obj → Prop)
    (h : ∀ X Y (f : A.Hom X Y), (genByObjId C).mem X Y f → FactorsThrough C f) :
    IdealEq (idealProd (genByObjId C) (genByObjId C)) (genByObjId C) := by
  intro X Y f
  constructor
  · intro hf
    exact hf _ (fun _ _ _ g k hg hk => (genByObjId C).comp_left g hk)
  · intro hf
    obtain ⟨T,a,b,hT,rfl⟩ := h X Y f hf
    have ha := (genByObjId C).comp_left a (gen_id hT)
    have hb := (genByObjId C).comp_right b (gen_id hT)
    rw [A.comp_id] at ha
    rw [A.id_comp] at hb
    exact fun K hK => hK _ _ _ a b ha hb

theorem recoverT (P : TorsionPair A) (X : A.Obj) :
    (genByObjId P.T).mem X X (A.id X) ↔ P.T X := by
  refine ⟨fun h => P.T_max X (fun Y hY f => ?_), gen_id⟩
  have hf := (genByObjId P.F).comp_right f (gen_id hY)
  rw [A.id_comp] at hf
  have hh := gen_orth P _ _ _ f (A.id X) hf h
  rwa [A.comp_id] at hh

theorem recoverF (P : TorsionPair A) (Y : A.Obj) :
    (genByObjId P.F).mem Y Y (A.id Y) ↔ P.F Y := by
  refine ⟨fun h => P.F_max Y (fun X hX f => ?_), gen_id⟩
  have hf := (genByObjId P.T).comp_left f (gen_id hX)
  rw [A.comp_id] at hf
  have hh := gen_orth P _ _ _ (A.id Y) f h hf
  rwa [A.id_comp] at hh

theorem mono_short {K X Q : A.Obj} {i : A.Hom K X} {q : A.Hom X Q}
    (h : IsShortExact i q) {W : A.Obj} {f g : A.Hom W K}
    (he : A.comp i f = A.comp i g) : f = g := by
  have hz : A.comp q (A.comp i f) = A.zero W Q := by
    rw [← A.comp_assoc, h.1, zc]
  obtain ⟨u,_,hu⟩ := h.2.1 W (A.comp i f) hz
  exact (hu f rfl).trans (hu g he.symm).symm

theorem epi_short {K X Q : A.Obj} {i : A.Hom K X} {q : A.Hom X Q}
    (h : IsShortExact i q) {W : A.Obj} {f g : A.Hom Q W}
    (he : A.comp f q = A.comp g q) : f = g := by
  have hz : A.comp (A.comp f q) i = A.zero K W := by
    rw [A.comp_assoc, h.1, cz]
  obtain ⟨u,_,hu⟩ := h.2.2 W (A.comp f q) hz
  exact (hu f rfl).trans (hu g he.symm).symm

theorem converse (I J : CatIdeal A) (h : IsIdealOrthPair I J) :
    (∃ P : TorsionPair A, IdealEq I (genByObjId P.F) ∧ IdealEq J (genByObjId P.T)) ↔
      (∀ X : A.Obj, ∃ (K Q : A.Obj) (i : A.Hom K X) (q : A.Hom X Q),
        IsShortExact i q ∧ J.mem K K (A.id K) ∧ I.mem Q Q (A.id Q)) := by
  constructor
  · rintro ⟨P,hI,hJ⟩ X
    obtain ⟨K,Q,i,q,hK,hQ,he⟩ := P.decomp X
    exact ⟨K,Q,i,q,he,(hJ _ _ _).mpr (gen_id hK),(hI _ _ _).mpr (gen_id hQ)⟩
  · intro hd
    let P : TorsionPair A :=
      { T := fun X => J.mem X X (A.id X)
        F := fun X => I.mem X X (A.id X)
        hom_zero := by
          intro X Y hX hY f
          have hf := J.comp_left f hX
          rw [A.comp_id] at hf
          have hh := h.1 _ _ _ (A.id Y) f hY hf
          rwa [A.id_comp] at hh
        T_max := by
          intro X hx
          obtain ⟨K,Q,i,q,he,hK,hQ⟩ := hd X
          have hq := hx Q hQ q
          obtain ⟨b,hb,_⟩ := he.2.1 X (A.id X) (by rwa [A.comp_id])
          have hi := J.comp_left i hK
          rw [A.comp_id] at hi
          rw [← hb]
          exact J.comp_right b hi
        F_max := by
          intro X hx
          obtain ⟨K,Q,i,q,he,hK,hQ⟩ := hd X
          have hi := hx K hK i
          obtain ⟨a,ha,_⟩ := he.2.2 X (A.id X) (by rwa [A.id_comp])
          have hq := I.comp_right q hQ
          rw [A.id_comp] at hq
          rw [← ha]
          exact I.comp_left a hq
        decomp := fun X => by
          obtain ⟨K,Q,i,q,he,hK,hQ⟩ := hd X
          exact ⟨K,Q,i,q,hK,hQ,he⟩ }
    have hI : IdealSub (genByObjId P.F) I := fun _ _ _ hf => hf I (fun _ ht => ht)
    have hJ : IdealSub (genByObjId P.T) J := fun _ _ _ hf => hf J (fun _ ht => ht)
    have horth := torsion_orth P
    refine ⟨P, fun X Y f => ⟨?_, hI X Y f⟩, fun X Y f => ⟨?_, hJ X Y f⟩⟩
    · exact horth.2.2 I (fun X Y Z g k hg hk => h.1 _ _ _ g k hg (hJ _ _ _ hk)) X Y f
    · exact horth.2.1 J (fun X Y Z g k hg hk => h.1 _ _ _ g k (hI _ _ _ hg) hk) X Y f

end OMA.Aux_mo_450027

namespace OMA.Aux_mo_450027
open OMA.S_mo_450027

instance ringOf (R : CommRingData) : CommRing R.α := by
  letI : Add R.α := ⟨R.add⟩
  letI : Mul R.α := ⟨R.mul⟩
  letI : Neg R.α := ⟨R.neg⟩
  letI : Zero R.α := ⟨R.zero⟩
  letI : One R.α := ⟨R.one⟩
  exact CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

instance groupOf {R : CommRingData} (M : RMod R) : AddCommGroup M.carrier := by
  letI : Zero M.carrier := ⟨M.zero⟩
  letI : Add M.carrier := ⟨M.add⟩
  letI : Neg M.carrier := ⟨M.neg⟩
  exact { add := M.add
          zero := M.zero
          neg := M.neg
          add_assoc := M.add_assoc
          zero_add := M.zero_add
          add_zero := fun f => by change M.add f M.zero = f; rw [M.add_comm, M.zero_add]
          neg_add_cancel := M.add_left_neg
          add_comm := M.add_comm
          nsmul := nsmulRec
          zsmul := zsmulRec }

instance moduleOf {R : CommRingData} (M : RMod R) : Module R.α M.carrier where
  smul := M.smul
  mul_smul := M.mul_smul
  one_smul := M.one_smul
  smul_add := M.smul_add
  add_smul := M.add_smul
  smul_zero r := by
    have h := M.smul_add r M.zero M.zero
    rw [M.zero_add] at h
    change M.smul r M.zero = M.smul r M.zero + M.smul r M.zero at h
    exact (add_eq_left.mp h.symm)
  zero_smul x := by
    have h := M.add_smul R.zero R.zero x
    rw [R.zero_add] at h
    change M.smul R.zero x = M.smul R.zero x + M.smul R.zero x at h
    exact add_eq_left.mp h.symm

variable {R : CommRingData}

abbrev pack (R : CommRingData) (V : Type) [AddCommGroup V] [Module R.α V] : RMod R where
  carrier := V
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul R.α

abbrev lin {M N : RMod R} (f : RModHom M N) : M.carrier →ₗ[R.α] N.carrier where
  toFun := f.toFun
  map_add' := f.map_add
  map_smul' := f.map_smul

abbrev raw {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module R.α V] [Module R.α W]
    (f : V →ₗ[R.α] W) : RModHom (pack R V) (pack R W) where
  toFun := f
  map_add := f.map_add
  map_smul := f.map_smul

theorem raw_ext {M N : RMod R} {f g : RModHom M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

abbrev mzero (M N : RMod R) : RModHom M N := raw (0 : M.carrier →ₗ[R.α] N.carrier)
abbrev madd {M N : RMod R} (f g : RModHom M N) : RModHom M N := raw (lin f + lin g)
abbrev mneg {M N : RMod R} (f : RModHom M N) : RModHom M N := raw (-lin f)
abbrev mid (M : RMod R) : RModHom M M := raw (LinearMap.id : M.carrier →ₗ[R.α] M.carrier)
abbrev mcomp {L M N : RMod R} (g : RModHom M N) (f : RModHom L M) : RModHom L N :=
  raw ((lin g).comp (lin f))

def mkern {M N : RMod R} (f : RModHom M N) : RMod R :=
  pack R (LinearMap.ker (lin f))
def mkinc {M N : RMod R} (f : RModHom M N) : RModHom (mkern f) M :=
  raw (LinearMap.ker (lin f)).subtype
def mcoker {M N : RMod R} (f : RModHom M N) : RMod R :=
  pack R (N.carrier ⧸ LinearMap.range (lin f))
def mcproj {M N : RMod R} (f : RModHom M N) : RModHom N (mcoker f) :=
  raw (LinearMap.range (lin f)).mkQ

def mklift {L M N : RMod R} (f : RModHom M N) (g : RModHom L M)
    (h : mcomp f g = mzero L N) : RModHom L (mkern f) :=
  raw ((lin g).codRestrict (lin f).ker (fun x => by
    change f.toFun (g.toFun x) = N.zero
    exact congrArg (fun k => k.toFun x) h))

def mcdesc {L M N : RMod R} (f : RModHom L M) (g : RModHom M N)
    (h : mcomp g f = mzero L N) : RModHom (mcoker f) N :=
  raw ((lin f).range.liftQ (lin g) (by
    rintro y ⟨x,rfl⟩
    change g.toFun (f.toFun x) = N.zero
    exact congrArg (fun k => k.toFun x) h))

theorem mcproj_surj {M N : RMod R} (f : RModHom M N) :
    Function.Surjective (mcproj f).toFun :=
  Submodule.Quotient.mk_surjective _

theorem mkinc_inj {M N : RMod R} (f : RModHom M N) :
    Function.Injective (mkinc f).toFun := Subtype.val_injective

theorem mcdesc_eq {L M N : RMod R} (f : RModHom L M) (g : RModHom M N)
    (h : mcomp g f = mzero L N) :
    mcomp (mcdesc f g h) (mcproj f) = g := by
  apply raw_ext
  intro x
  exact Submodule.liftQ_apply (lin f).range (lin g) (h := by
    rintro y ⟨a,rfl⟩
    exact congrArg (fun k => k.toFun a) h) x

theorem mkinc_zero {M N : RMod R} (f : RModHom M N) :
    mcomp f (mkinc f) = mzero _ _ := by
  apply raw_ext
  intro x
  exact x.property

theorem mcproj_zero {M N : RMod R} (f : RModHom M N) :
    mcomp (mcproj f) f = mzero _ _ := by
  apply raw_ext
  intro x
  change (Submodule.Quotient.mk (f.toFun x) : N.carrier ⧸ (lin f).range) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩

theorem mklift_eq {L M N : RMod R} (f : RModHom M N) (g : RModHom L M) (h) :
    mcomp (mkinc f) (mklift f g h) = g := by
  apply raw_ext
  intro x
  rfl

theorem mcoim {M N : RMod R} (f : RModHom M N) :
    ∃ (phi : RModHom (mcoker (mkinc f)) (mkern (mcproj f)))
      (psi : RModHom (mkern (mcproj f)) (mcoker (mkinc f))),
      mcomp (mkinc (mcproj f)) (mcomp phi (mcproj (mkinc f))) = f ∧
      mcomp psi phi = mid (mcoker (mkinc f)) ∧
      mcomp phi psi = mid (mkern (mcproj f)) := by
  let g := mcdesc (mkinc f) f (mkinc_zero f)
  have hg := mcdesc_eq (mkinc f) f (mkinc_zero f)
  have hz : mcomp (mcproj f) g = mzero _ _ := by
    apply raw_ext
    intro y
    obtain ⟨x,rfl⟩ := mcproj_surj (mkinc f) y
    change (mcproj f).toFun (g.toFun ((mcproj (mkinc f)).toFun x)) = _
    rw [show g.toFun ((mcproj (mkinc f)).toFun x) = f.toFun x from
      congrArg (fun k => k.toFun x) hg]
    exact congrArg (fun k => k.toFun x) (mcproj_zero f)
  let phi := mklift (mcproj f) g hz
  have hp : ∀ x : M.carrier, (mkinc (mcproj f)).toFun (phi.toFun ((mcproj (mkinc f)).toFun x)) =
      f.toFun x := by
    intro x
    exact congrArg (fun k => k.toFun x) hg
  have hinj : Function.Injective (lin phi) := by
    apply (LinearMap.ker_eq_bot.mp)
    apply le_antisymm _ bot_le
    intro y hy
    obtain ⟨x,rfl⟩ := mcproj_surj (mkinc f) y
    rw [LinearMap.mem_ker] at hy
    have hx : f.toFun x = N.zero := by
      rw [← hp x]
      change phi.toFun _ = _ at hy
      rw [hy]
      rfl
    rw [Submodule.mem_bot]
    change (Submodule.Quotient.mk x : M.carrier ⧸ (lin (mkinc f)).range) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨x,hx⟩,rfl⟩
  have hsurj : Function.Surjective (lin phi) := by
    intro y
    have hy : (mcproj f).toFun y.val = (mcoker f).zero := y.property
    change (Submodule.Quotient.mk y.val : N.carrier ⧸ (lin f).range) = 0 at hy
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
    refine ⟨(mcproj (mkinc f)).toFun x, ?_⟩
    apply mkinc_inj (mcproj f)
    exact (hp x).trans hx
  let e := LinearEquiv.ofBijective (lin phi) ⟨hinj,hsurj⟩
  refine ⟨phi,⟨e.symm, e.symm.map_add, e.symm.map_smul⟩, ?_, ?_, ?_⟩
  · exact raw_ext hp
  · apply raw_ext
    intro x
    exact e.symm_apply_apply x
  · apply raw_ext
    intro x
    exact e.apply_symm_apply x

abbrev mcat (R : CommRingData) : AbCat.{0} where
  Obj := RMod R
  Hom := RModHom
  zero := mzero
  add := madd
  neg := mneg
  add_assoc := fun _ _ _ => raw_ext (fun _ => add_assoc _ _ _)
  zero_add := fun _ => raw_ext (fun _ => zero_add _)
  add_comm := fun _ _ => raw_ext (fun _ => add_comm _ _)
  add_left_neg := fun _ => raw_ext (fun _ => neg_add_cancel _)
  id := mid
  comp := mcomp
  id_comp := fun _ => raw_ext (fun _ => rfl)
  comp_id := fun _ => raw_ext (fun _ => rfl)
  comp_assoc := fun _ _ _ => raw_ext (fun _ => rfl)
  comp_add_left := fun _ _ _ => raw_ext (fun _ => rfl)
  comp_add_right := fun g _ _ => raw_ext (fun _ => g.map_add _ _)
  zeroObj := pack R PUnit
  hom_zeroObj_unique := fun f => raw_ext (fun x => by change (f.toFun x : PUnit) = PUnit.unit; exact @Subsingleton.elim PUnit _ _ _)
  zeroObj_hom_unique := fun f => raw_ext (fun x => by
    have h : (x : PUnit) = (0 : PUnit) := @Subsingleton.elim PUnit _ _ _
    rw [h]
    exact (lin f).map_zero)
  biprod := fun X Y => pack R (X.carrier × Y.carrier)
  inl := fun X Y => raw (LinearMap.inl R.α X.carrier Y.carrier)
  inr := fun X Y => raw (LinearMap.inr R.α X.carrier Y.carrier)
  fst := fun X Y => raw (LinearMap.fst R.α X.carrier Y.carrier)
  snd := fun X Y => raw (LinearMap.snd R.α X.carrier Y.carrier)
  fst_inl := fun _ _ => raw_ext (fun _ => rfl)
  snd_inr := fun _ _ => raw_ext (fun _ => rfl)
  fst_inr := fun _ _ => raw_ext (fun _ => rfl)
  snd_inl := fun _ _ => raw_ext (fun _ => rfl)
  biprod_id := fun _ _ => raw_ext (fun _ => Prod.ext (add_zero _) (zero_add _))
  kerObj := mkern
  kerIncl := mkinc
  ker_comp := mkinc_zero
  kerLift := mklift
  kerLift_spec := mklift_eq
  kerLift_uniq := fun f u v h => raw_ext (fun x => mkinc_inj f (congrArg (fun k => k.toFun x) h))
  cokerObj := mcoker
  cokerProj := mcproj
  coker_comp := mcproj_zero
  cokerDesc := mcdesc
  cokerDesc_spec := mcdesc_eq
  cokerDesc_uniq := fun f u v h => raw_ext (fun x => by
    obtain ⟨y,rfl⟩ := mcproj_surj f x
    exact congrArg (fun k => k.toFun y) h)
  coim_to_im_iso := mcoim

abbrev mIso (R : CommRingData) : IsModCat R (mcat R) where
  objEquiv := Equiv.refl _
  homEquiv := fun _ _ => Equiv.refl _
  map_comp := fun _ _ _ => rfl
  map_id := fun _ _ => rfl
  map_zero := fun _ _ _ => rfl
  map_add := fun _ _ _ => rfl

def scalar (M : RMod R) (r : R.α) : RModHom M M where
  toFun := M.smul r
  map_add := M.smul_add r
  map_smul s x := by rw [← M.mul_smul, R.mul_comm, M.mul_smul]

abbrev ir (R : CommRingData) (r : R.α) : CatIdeal (mcat R) where
  mem M N g := ∀ x : M.carrier, M.smul r x = M.zero → g.toFun x = N.zero
  zero_mem _ _ _ _ := rfl
  add_mem {M N f g} hf hg x hx := by
    change N.add (f.toFun x) (g.toFun x) = N.zero
    rw [hf x hx, hg x hx, N.zero_add]
  neg_mem {M N f} hf x hx := by
    change N.neg (f.toFun x) = N.zero
    rw [hf x hx]
    exact neg_zero
  comp_left {_ _ _ f} g hf x hx := by
    change g.toFun (f.toFun x) = _
    rw [hf x hx]
    exact (lin g).map_zero
  comp_right {_ _ _ g} f hg x hx := by
    change g.toFun (f.toFun x) = _
    apply hg
    rw [← f.map_smul, hx]
    exact (lin f).map_zero

abbrev jr (R : CommRingData) (r : R.α) : CatIdeal (mcat R) where
  mem M N f := ∀ x : M.carrier, N.smul r (f.toFun x) = N.zero
  zero_mem _ N _ := by exact smul_zero r
  add_mem {M N f g} hf hg x := by
    change N.smul r (N.add (f.toFun x) (g.toFun x)) = N.zero
    rw [N.smul_add, hf x, hg x, N.zero_add]
  neg_mem {M N f} hf x := by
    change N.smul r (N.neg (f.toFun x)) = N.zero
    have h := smul_neg r (f.toFun x)
    change N.smul r (N.neg (f.toFun x)) = N.neg (N.smul r (f.toFun x)) at h
    rw [h, hf x]
    exact neg_zero
  comp_left {_ _ _ f} g hf x := by
    have h := g.map_smul r (f.toFun x)
    rw [hf x] at h
    exact h.symm.trans (lin g).map_zero
  comp_right f hg x := hg (f.toFun x)

theorem irjr_orth (R : CommRingData) (r : R.α) :
    IsIdealOrthPair (ir R r) (jr R r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M N P g f hg hf
    apply raw_ext
    intro x
    exact hg (f.toFun x) (hf x)
  · intro J h M N f hf x
    have hs : (ir R r).mem N N (scalar N r) := fun _ hx => hx
    exact congrArg (fun k => k.toFun x) (h M N N (scalar N r) f hs hf)
  · intro I h M N g hg x hx
    let s := scalar M r
    have hs : (jr R r).mem (mkern s) M (mkinc s) := fun y => y.property
    exact congrArg (fun k => k.toFun (⟨x,hx⟩ : (mkern s).carrier))
      (h (mkern s) M N g (mkinc s) hg hs)

abbrev reg (R : CommRingData) : RMod R := pack R R.α

theorem irjr_square (R : CommRingData) (r : R.α) (hr : r ≠ R.zero) (hr2 : R.mul r r = R.zero) :
    ¬ IdealEq (ir R r) (zeroIdeal (mcat R)) ∧
    ¬ IdealEq (jr R r) (zeroIdeal (mcat R)) ∧
    ¬ IdealEq (ir R r) (topIdeal (mcat R)) ∧
    ¬ IdealEq (jr R r) (topIdeal (mcat R)) ∧
    IdealEq (idealProd (ir R r) (ir R r)) (zeroIdeal (mcat R)) ∧
    IdealEq (genByObjId (fun M => (ir R r).mem M M ((mcat R).id M))) (zeroIdeal (mcat R)) ∧
    ¬ ∃ P : TorsionPair (mcat R), IdealEq (ir R r) (genByObjId P.F) ∧
      IdealEq (jr R r) (genByObjId P.T) := by
  let M := reg R
  let s := scalar M r
  have hsI : (ir R r).mem M M s := fun _ hx => hx
  have hsJ : (jr R r).mem M M s := by
    intro x
    change r * (r * x) = 0
    rw [← mul_assoc, show r * r = 0 from hr2, zero_mul]
  have hn : s ≠ (mcat R).zero M M := by
    intro h
    have hh := congrArg (fun f => f.toFun R.one) h
    change r * 1 = 0 at hh
    rw [mul_one] at hh
    exact hr hh
  have hI : ¬ IdealEq (ir R r) (zeroIdeal (mcat R)) := fun h => hn ((h M M s).mp hsI)
  have hJ : ¬ IdealEq (jr R r) (zeroIdeal (mcat R)) := fun h => hn ((h M M s).mp hsJ)
  have hi : ¬ (ir R r).mem M M (mid M) := by
    intro h
    exact hr (h r hr2)
  have hj : ¬ (jr R r).mem M M (mid M) := by
    intro h
    have hh := h R.one
    change r * 1 = 0 at hh
    rw [mul_one] at hh
    exact hr hh
  have hsub : IdealSub (ir R r) (jr R r) := by
    intro U V f hf x
    rw [← f.map_smul]
    apply hf
    rw [← U.mul_smul, hr2]
    exact zero_smul R.α x
  have hprod : IdealEq (idealProd (ir R r) (ir R r)) (zeroIdeal (mcat R)) := by
    intro U V f
    refine ⟨fun hf => hf _ (fun X Y Z g k hg hk =>
      (irjr_orth R r).1 X Y Z g k hg (hsub X Y k hk)), ?_⟩
    intro hf
    change f = _ at hf
    rw [hf]
    exact (idealProd (ir R r) (ir R r)).zero_mem _ _
  have hgen : IdealEq (genByObjId (fun M => (ir R r).mem M M ((mcat R).id M))) (zeroIdeal (mcat R)) := by
    intro U V f
    constructor
    · intro hf
      apply hf (zeroIdeal (mcat R))
      intro W hW
      have hW' : (ir R r).mem W W (mid W) := hW
      have hg : (idealProd (ir R r) (ir R r)).mem W W (mid W) := by
        intro K hK
        have h := hK W W W (mid W) (mid W) hW' hW'
        exact h
      exact (hprod _ _ _).mp hg
    · intro hf
      change f = _ at hf
      rw [hf]
      exact (genByObjId _).zero_mem _ _
  refine ⟨hI,hJ,fun h => hi ((h M M (mid M)).mpr trivial),
    fun h => hj ((h M M (mid M)).mpr trivial), hprod,hgen,?_⟩
  rintro ⟨P,hP,_⟩
  apply hI
  intro X Y f
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · have hg := (hP X Y f).mp hf
    apply (hprod X Y f).mp
    apply (gen_idem P.F (fun U V g => (torsion_fact_F P U V g).mp) X Y f).mpr at hg
    exact fun K hK => hg K (fun U V W g k hg hk => hK U V W g k
      ((hP _ _ _).mpr hg) ((hP _ _ _).mpr hk))
  · change f = _ at hf
    rw [hf]
    exact (ir R r).zero_mem _ _

def ringData (V : Type) [CommRing V] : CommRingData where
  α := V
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := mul_add

theorem square_exists : ∃ (R : CommRingData) (r : R.α), r ≠ R.zero ∧ R.mul r r = R.zero := by
  refine ⟨ringData (ZMod 4), (2 : ZMod 4), ?_, ?_⟩
  · change (2 : ZMod 4) ≠ 0
    decide
  · change (2 : ZMod 4) * 2 = 0
    decide

abbrev subObj {M : RMod R} (S : Submodule R.α M.carrier) : RMod R := pack R S
abbrev quotObj {M : RMod R} (S : Submodule R.α M.carrier) : RMod R := pack R (M.carrier ⧸ S)
abbrev subInc {M : RMod R} (S : Submodule R.α M.carrier) : RModHom (subObj S) M := raw S.subtype
abbrev quotProj {M : RMod R} (S : Submodule R.α M.carrier) : RModHom M (quotObj S) := raw S.mkQ

theorem subShort {M : RMod R} (S : Submodule R.α M.carrier) :
    IsShortExact (A := mcat R) (subInc S) (quotProj S) := by
  refine ⟨?_, ?_, ?_⟩
  · apply raw_ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero S).mpr x.property
  · intro W g hg
    have h : ∀ x : W.carrier, g.toFun x ∈ S := fun x =>
      (Submodule.Quotient.mk_eq_zero S).mp (congrArg (fun k => k.toFun x) hg)
    let u : RModHom W (subObj S) := raw ((lin g).codRestrict S h)
    refine ⟨u, raw_ext (fun _ => rfl), ?_⟩
    intro u' hu'
    apply raw_ext
    intro x
    apply Subtype.ext
    exact congrArg (fun k => k.toFun x) hu'
  · intro W g hg
    have h : S ≤ (lin g).ker := by
      intro x hx
      exact congrArg (fun k => k.toFun (⟨x,hx⟩ : S)) hg
    let v : RModHom (quotObj S) W := raw (S.liftQ (lin g) h)
    refine ⟨v, raw_ext (fun x => Submodule.liftQ_apply S (lin g) (h := h) x), ?_⟩
    intro v' hv'
    apply raw_ext
    intro x
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective S x
    exact (congrArg (fun k => k.toFun y) hv').trans (Submodule.liftQ_apply S (lin g) (h := h) y).symm

def natR (n : Nat) : ZRing.α := Int.ofNat n

abbrev Tor (M : RMod ZRing) : Prop :=
  ∀ x : M.carrier, ∃ n : Nat, 0 < n ∧ M.smul (natR n) x = M.zero

abbrev Free (M : RMod ZRing) : Prop :=
  ∀ (x : M.carrier) (n : Nat), 0 < n → M.smul (natR n) x = M.zero → x = M.zero

theorem natMulSmul (M : RMod ZRing) (m n : Nat) (x : M.carrier) :
    M.smul (natR (m*n)) x = M.smul (natR m) (M.smul (natR n) x) := by
  rw [← M.mul_smul]
  congr 1

abbrev torSub (M : RMod ZRing) : Submodule ZRing.α M.carrier where
  carrier := {x | ∃ n : Nat, 0 < n ∧ M.smul (natR n) x = M.zero}
  zero_mem' := ⟨1, by decide, smul_zero (1 : ZRing.α)⟩
  add_mem' := by
    rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    change M.smul (natR (m*n)) (M.add x y) = M.zero
    rw [M.smul_add, Nat.mul_comm m n, natMulSmul M n m x, hx]
    rw [Nat.mul_comm n m, natMulSmul M m n y, hy]
    change (natR n • (0 : M.carrier)) + (natR m • (0 : M.carrier)) = 0
    rw [smul_zero, smul_zero, zero_add]
  smul_mem' := by
    rintro r x ⟨m,hm,hx⟩
    refine ⟨m,hm,?_⟩
    change M.smul (natR m) (M.smul r x) = M.zero
    rw [← M.mul_smul, ZRing.mul_comm, M.mul_smul, hx]
    exact smul_zero r

theorem tor_sub (M : RMod ZRing) : Tor (subObj (torSub M)) := by
  intro x
  obtain ⟨n,hn,hx⟩ := x.property
  exact ⟨n,hn,Subtype.ext hx⟩

theorem free_quot (M : RMod ZRing) : Free (quotObj (torSub M)) := by
  intro y n hn hy
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (torSub M) y
  have h : M.smul (natR n) x ∈ torSub M :=
    (Submodule.Quotient.mk_eq_zero _).mp hy
  obtain ⟨m,hm,hx⟩ := h
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨m*n,Nat.mul_pos hm hn,(natMulSmul M m n x).trans hx⟩

theorem tor_free_zero {M N : RMod ZRing} (hM : Tor M) (hN : Free N) (f : RModHom M N) :
    f = mzero M N := by
  apply raw_ext
  intro x
  obtain ⟨n,hn,hx⟩ := hM x
  apply hN _ n hn
  rw [← f.map_smul, hx]
  exact (lin f).map_zero

def zTor : TorsionPair (mcat ZRing) where
  T := Tor
  F := Free
  hom_zero := fun _ _ hM hN f => tor_free_zero hM hN f
  T_max := by
    intro M hM x
    have hq := hM (quotObj (torSub M)) (free_quot M) (quotProj (torSub M))
    exact (Submodule.Quotient.mk_eq_zero (torSub M)).mp (congrArg (fun k => k.toFun x) hq)
  F_max := by
    intro M hM x n hn hx
    have hi := hM (subObj (torSub M)) (tor_sub M) (subInc (torSub M))
    exact congrArg (fun k => k.toFun (⟨x, ⟨n,hn,hx⟩⟩ : torSub M)) hi
  decomp := fun M => ⟨subObj (torSub M),quotObj (torSub M),subInc _,quotProj _,
    tor_sub M,free_quot M,subShort _⟩

abbrev ZM := reg ZRing

theorem ZM_free : Free ZM := by
  intro x n hn hx
  change (Int.ofNat n) * (show Int from x) = 0 at hx
  change (show Int from x) = (0 : Int)
  have hn' : (Int.ofNat n) ≠ (0 : Int) := by
    intro h
    exact (Nat.ne_of_gt hn) (Int.ofNat.inj h)
  exact (Int.mul_eq_zero.mp hx).resolve_left hn'

abbrev twoSub : Submodule ZRing.α ZM.carrier := (lin (scalar ZM (natR 2))).range

abbrev twoObj := quotObj twoSub
abbrev twoProj := quotProj twoSub

theorem twoTor : Tor twoObj := by
  intro y
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective twoSub y
  refine ⟨2,by decide,?_⟩
  apply (Submodule.Quotient.mk_eq_zero twoSub).mpr
  exact ⟨x,rfl⟩

theorem two_nonzero : twoProj ≠ (mcat ZRing).zero ZM twoObj := by
  intro h
  have hh := congrArg (fun f => f.toFun (1 : Int)) h
  have hmem : (1 : Int) ∈ twoSub := (Submodule.Quotient.mk_eq_zero twoSub).mp hh
  obtain ⟨x,hx⟩ := hmem
  change (2 : Int) * (show Int from x) = 1 at hx
  omega

theorem z_inter :
    ¬ IdealEq (genByObjId zTor.F) (zeroIdeal (mcat ZRing)) ∧
    ¬ IdealEq (genByObjId zTor.T) (zeroIdeal (mcat ZRing)) ∧
    ¬ IdealEq (genByObjId zTor.F) (topIdeal (mcat ZRing)) ∧
    ¬ IdealEq (genByObjId zTor.T) (topIdeal (mcat ZRing)) ∧
    ¬ IdealEq (idealInter (genByObjId zTor.F) (genByObjId zTor.T)) (zeroIdeal (mcat ZRing)) := by
  have hF : (genByObjId zTor.F).mem ZM twoObj twoProj :=
    fact_mem ⟨ZM,twoProj,mid ZM,ZM_free,rfl⟩
  have hT : (genByObjId zTor.T).mem ZM twoObj twoProj :=
    fact_mem ⟨twoObj,mid twoObj,twoProj,twoTor,rfl⟩
  have hnF : ¬ IdealEq (genByObjId zTor.F) (zeroIdeal (mcat ZRing)) :=
    fun h => two_nonzero ((h _ _ _).mp hF)
  have hnT : ¬ IdealEq (genByObjId zTor.T) (zeroIdeal (mcat ZRing)) :=
    fun h => two_nonzero ((h _ _ _).mp hT)
  refine ⟨hnF,hnT,?_,?_,fun h => two_nonzero ((h _ _ _).mp ⟨hF,hT⟩)⟩
  · intro h
    apply two_nonzero
    have hid := (h twoObj twoObj (mid twoObj)).mpr trivial
    exact gen_orth zTor _ _ _ (mid twoObj) twoProj hid hT
  · intro h
    apply two_nonzero
    have hid := (h ZM ZM (mid ZM)).mpr trivial
    exact gen_orth zTor _ _ _ twoProj (mid ZM) hF hid

end OMA.Aux_mo_450027

open OMA.S_mo_450027 OMA.Aux_mo_450027 in
theorem OMA.solution : type_of% @OMA.S_mo_450027.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    refine ⟨fun I => ⟨ra I, fun _ _ _ => Iff.rfl⟩,
      fun J => ⟨la J, fun _ _ _ => Iff.rfl⟩, orth_iff, ?_⟩
    intro I
    refine ⟨la (ra I), ra I, closeOrth I, ?_, fun _ _ _ => Iff.rfl⟩
    intro Y Z g hg X f hf
    exact hf Z g hg
  · intro A
    refine ⟨?_, converse⟩
    intro P
    exact ⟨torsion_orth P, torsion_fact_T P, torsion_fact_F P,
      gen_idem P.T (fun X Y f => (torsion_fact_T P X Y f).mp),
      gen_idem P.F (fun X Y f => (torsion_fact_F P X Y f).mp), recoverT P, recoverF P⟩
  · refine ⟨mcat,mIso,?_,square_exists,?_⟩
    · intro R r
      exact ⟨ir R r,jr R r,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,
        irjr_orth R r,fun h => irjr_square R r h.1 h.2⟩
    · exact ⟨zTor,fun _ => Iff.rfl,fun _ => Iff.rfl,z_inter⟩
