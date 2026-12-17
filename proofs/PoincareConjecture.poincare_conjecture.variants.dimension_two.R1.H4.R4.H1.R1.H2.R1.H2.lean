import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1
import Mathlib
-- Step PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R4.H1.R1.H2.R1.H2: hypothesis H2 of
-- reduction PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R4.H1.R1.H2.R1
--
-- REUSE (Apache License 2.0). Everything between the `noncomputable section`/`end` blocks before the namespace
-- OMA.SurfaceWordBridge is derived from https://github.com/mccorvie/classification-of-surfaces at commit
-- e3c7230fe78d7b056a415d9ecae6f77887046b32, Copyright (c) 2026 ClassificationOfSurfaces contributors, released
-- under the Apache License 2.0 (http://www.apache.org/licenses/LICENSE-2.0). Changes made here: ported from
-- Lean 4.32.0 to Lean 4.33.1 and Mathlib 0df444a; the triangulation and Moise part removed; declarations the
-- final proof does not use removed; attributes the desk linter bans replaced (reducible defs as abbrev, named
-- instances); comments removed, names shortened and proofs and spacing compacted to fit the size limit; the modules merged into one file in import order. The section
-- OMA.SurfaceWordBridge at the end is new.
--
-- Proof. The upstream project proves (`FiniteCyclicPresentation.hasEvalRepresentative`) that the polygonal
-- realization of a valid connected finite cyclic presentation is homeomorphic to the 2-sphere, to the quotient of
-- the closed unit disc by `OrientableRel p n` with 1 <= p or 1 <= n, or by `NonOrientableRel p n` with 1 <= p,
-- by the Gallier-Xu normalization of boundary words through cut-and-paste moves, each realized as a homeomorphism.
-- The bridge turns a word w (labels repeated at most twice) into the one-face presentation with labels renumbered
-- (`pres`), checks validity and connectedness, and shows the step's quotient `Q w` is homeomorphic to its
-- polygonal realization: the polygon cell is the closed unit disc and side i at parameter t is
-- exp(2 pi i (i + t) / n) = `Real.fourierChar ((i + t) / n)`; equal signs glue with the same parameter, opposite
-- signs with 1 - t. `OrientableRel` and `NonOrientableRel` are the step's `R true` and `R false` written as
-- inductives, so the three conclusions match the step's disjunction.

alias aaE := List.isRotated_append
alias abN := Subtype.ext
alias ad7 := List.append_assoc
alias afp := List.count_pos_iff
alias afs := List.IsRotated.refl
alias aix := Classical.choose_spec
alias alg := List.map_append
alias ani := Homeomorph.trans_apply
alias ano := Homeomorph.symm_apply_apply
alias anp := Function.comp_def
alias aoP := List.count_cons
alias apN := List.get_eq_getElem
alias apP := Nat.mod_eq_of_lt
alias apQ := List.cons_append
alias apT := Circle.exp_eq_exp
alias aq0 := List.disjoint_left
alias aq6 := Complex.normSq_eq_norm_sq
alias aq8 := Fin.ext
alias asi := Complex.normSq_apply
alias asl := Fin.castSucc_ne_last
alias asm := List.map_cons
alias asG := Metric.mem_closedBall
alias ate := Complex.ext
alias atk := Fintype.bijective_iff_injective_and_card
alias atW := Complex.continuous_ofReal
alias atX := Fin.castSucc_injective
alias atY := List.count_eq_zero
alias at0 := Real.pi_pos
alias at1 := List.length_pos_of_ne_nil
alias at2 := List.mem_map
alias at7 := Equiv.swap_apply_of_ne_of_ne
alias at8 := Nat.cast_nonneg
alias aud := Homeomorph.apply_symm_apply
alias auh := Complex.exp_ofReal_mul_I_re
alias aui := Complex.exp_ofReal_mul_I_im
alias auj := List.map_singleton
alias auA := List.nodup_append
alias auC := List.perm_iff_count
alias auD := List.getElem?_eq_getElem
alias auE := Quotient.sound
alias auF := Subsingleton.elim
alias au3 := List.count_map_of_injective
alias au4 := List.map_nil
alias au5 := List.nil_append
alias au6 := List.replicate_succ
alias au7 := Fin.eq_zero
alias au8 := unitInterval.symm_symm
alias au9 := Nat.ModEq.add_right_cancel'
alias ava := Fin.val_cast
alias avb := IsHomeomorph.sigmaMap
alias avc := List.rotate_eq_drop_append_take_mod
alias avd := List.length_pos_iff_ne_nil
alias ave := AddCircle.homeomorphCircle_apply
alias avf := Function.comp_apply
alias avg := Complex.continuous_conj
alias avi := List.length_eq_zero_iff
alias avj := List.sum_ofFn
alias avk := Nat.mod_lt
alias avq := Fin.card_filter_univ_eq_vector_get_eq_count
alias avr := Quot.eqvGen_sound
alias avs := Fintype.sum_equiv
alias avt := Circle.coe_exp
alias avu := AddCircle.toCircle_apply_mk
alias avv := Finset.mem_singleton
alias avw := List.getElem?_rotate
alias avx := Circle.ext
alias avy := List.getElem_map
alias avz := Circle.norm_coe
alias avA := Sigma.ext
alias avB := unitInterval.coe_symm_eq
alias avC := Ne.symm
alias avD := Circle.exp_add
alias avE := List.get_of_eq
alias avF := Fin.sum_univ_succ
alias avG := Metric.mem_sphere
alias avH := Real.sin_nonneg_of_nonneg_of_le_pi
alias avI := Real.sqrt_nonneg
alias avJ := Real.norm_eq_abs
alias avK := QuotientAddGroup.equivIcoMod_coe
alias avL := List.take_append_drop
alias avM := List.singleton_append
alias avN := Nat.mul_comm
alias avO := Nat.add_comm
alias avP := Real.sq_sqrt
alias avQ := Finset.add_sum_erase
alias avR := Nat.cast_add
alias avS := Circle.exp_injOn_Icc
alias avT := List.mem_iff_append
alias avU := Circle.exp_neg
alias avV := Complex.re_le_norm
alias avW := Finset.sum_le_sum_of_subset
alias avX := List.ofFn_mul
alias avY := List.sum_cons
alias avZ := Bool.not_true
alias av0 := Finset.mem_insert
alias av1 := Nat.zero_lt_of_lt
alias av2 := Complex.norm_real
alias av3 := List.length_cons
alias av4 := List.map_map
alias av5 := Continuous.if_le
alias av6 := List.getElem_append_left
alias av7 := List.countP_cons
alias av8 := Set.Ico_subset_Icc_self
alias av9 := Real.two_pi_pos
alias awa := Complex.dist_eq
alias awb := Finset.mem_univ
alias awc := Real.pi_ne_zero
alias awd := List.mem_append
alias awe := Finset.sum_add_distrib
alias awf := Circle.coe_inv_eq_conj
alias awg := Complex.ofReal_ne_zero
alias awh := Fin.lastCases_castSucc
alias awi := Fin.sum_univ_castSucc
alias awj := Complex.div_ofReal_im
alias awk := Complex.continuous_im
alias awl := Quotient.inductionOn'
alias awm := Bool.not_false
alias awn := List.mem_dedup
alias awo := Nat.sub_lt
alias awp := List.map_ofFn
alias awu := Nat.cast_sub
alias aw9 := congrArg
alias axa := continuous_induced_rng
alias axb := continuous_subtype_val
alias axc := continuous_const
alias axd := dist_zero_right
alias axe := continuous_quot_lift
alias axf := continuous_sigma
alias axg := norm_nonneg
alias axh := heq_of_eq
alias axi := intermediate_value_univ
alias axj := continuous_quotient_mk'

 open scoped unitInterval

noncomputable section
namespace bY
namespace Topology
namespace aA
structure au where
 aV:Type
 gQ:Type
 ajb:Type
 aiH:Fintype aV
 aiI:Fintype gQ
 afT:Fintype ajb
 inv:gQ ≃ gQ
 aww:gQ→ajb
 awv:gQ→ajb
 awt:aV→List gQ
 inv_involutive:∀ d,inv (inv d)=d
 ana:∀ d,aww (inv d)=awv d
 anb:∀ d,awv (inv d)=aww d
instance au.as6 (K:au):Fintype K.aV:=K.aiH
instance au.as7 (K:au):Fintype K.gQ:=K.aiI
instance au.asI (K:au):Fintype K.ajb:=K.afT
namespace au
def ck (K:au) (f:K.aV):ℕ:=(K.awt f).length
abbrev ar (K:au):=Σ f:K.aV,Fin (K.awt f).length
instance agB (K:au):Fintype K.ar:=inferInstance
def ar.aL {K:au} (o:K.ar):K.gQ:=(K.awt o.1).get o.2
def aa8 (K:au) (d e:K.gQ):Prop:=e=d∨e=K.inv d
def aat (K:au) (d:K.gQ) (o:K.ar):Prop:=K.aa8 d o.aL
def zZ (K:au) (d:K.gQ):Prop:=
 ∃ o,K.aat d o ∧ ∀ o',K.aat d o' → o' = o
def alc (K:au) (d:K.gQ):Prop:=
 ∃ o₁ o₂,o₁ ≠ o₂ ∧ K.aat d o₁ ∧ K.aat d o₂ ∧
  ∀ o,K.aat d o → o = o₁ ∨ o = o₂
def iY (K:au) (d:K.gQ):Prop:=K.zZ d
def af (K:au):Prop:=
 Nonempty K.aV ∧
  (∀ f g,(K.awt f).IsRotated (K.awt g)→f=g) ∧
  (∀ d,K.inv d≠d) ∧
  ∀ d,K.zZ d∨K.alc d
@[simp]
lemma ajc (K:au) (d e:K.gQ) :
  K.aa8 (K.inv d) e↔K.aa8 d e:=by simp only [aa8,K.inv_involutive];exact or_comm
@[simp]
lemma aod (K:au) (d:K.gQ) (o:K.ar) :K.aat (K.inv d) o↔K.aat d o:=K.ajc d o.aL
@[simp]
lemma aau (K:au) (d:K.gQ) :
  K.iY (K.inv d)↔K.iY d:=by simp only [iY,zZ,K.aod]
namespace af
end af
inductive ad (α:Type*) where
 | awP:α→ad α
 | awQ:α→ad α
deriving DecidableEq,Fintype
namespace ad
def awY {α:Type*}:ad α→α
 | awP a=>a
 | awQ a=>a
def flip {α:Type*}:ad α→ad α
 | awP a=>awQ a
 | awQ a=>awP a
@[simp] theorem auz {α:Type*} (d:ad α):(flip d).awY=d.awY:=by cases d<;>rfl
@[simp] theorem flip_flip {α:Type*} (d:ad α):flip (flip d)=d:=by cases d<;>rfl
def aiq (α:Type*):ad α ≃ ad α where
 toFun:=flip
 invFun:=flip
 left_inv:=flip_flip
 right_inv:=flip_flip
@[simp]
lemma as8 {α:Type*} (d:ad α):aiq α d=flip d:=rfl
end ad
def bf (awF:Type) [Fintype awF] (aws:List (ad awF)) :
  au where
 aV:=PUnit
 gQ:=ad awF
 ajb:=PUnit
 aiH:=inferInstance
 aiI:=inferInstance
 afT:=inferInstance
 inv:=ad.aiq awF
 aww:=fun _=>PUnit.unit
 awv:=fun _=>PUnit.unit
 awt:=fun _=>aws
 inv_involutive:=ad.flip_flip
 ana:=by intro d;rfl
 anb:=by intro d;rfl
def awO:au where
 aV:=Bool
 gQ:=ad PUnit
 ajb:=PUnit
 aiH:=inferInstance
 aiI:=inferInstance
 afT:=inferInstance
 inv:=ad.aiq PUnit
 aww:=fun _=>PUnit.unit
 awv:=fun _=>PUnit.unit
 awt:=fun
  | false=>[ad.awP PUnit.unit]
  | true=>[ad.awQ PUnit.unit]
 inv_involutive:=ad.flip_flip
 ana:=by intro d;rfl
 anb:=by intro d;rfl
theorem ajd:awO.af:=by
 refine ⟨⟨false⟩,?_,?_,?_⟩
 ·intro f g dT
  cases f<;>cases g
  ·rfl
  ·simp [awO] at dT
  ·simp [awO] at dT
  ·rfl
 ·intro d
  cases d<;>intro hd<;>cases hd
 ·intro d
  right
  let o₀:awO.ar:=
   ⟨false,⟨0,by simp [awO]⟩⟩
  let o₁:awO.ar:=
   ⟨true,⟨0,by simp [awO]⟩⟩
  refine ⟨o₀,o₁,?_,?_,?_,?_⟩
  ·intro h
   exact Bool.false_ne_true (aw9 Sigma.fst h)
  ·cases d with
   | awP e=>
     cases e
     exact Or.inl rfl
   | awQ e=>
     cases e
     exact Or.inr rfl
  ·cases d with
   | awP e=>
     cases e
     exact Or.inr rfl
   | awQ e=>
     cases e
     exact Or.inl rfl
  ·rintro ⟨f,i⟩ _hi
   cases f
   ·left
    change Fin 1 at i
    have hi:i = 0:=au7 i
    subst i
    rfl
   ·right
    change Fin 1 at i
    have hi:i = 0:=au7 i
    subst i
    rfl
end au
end aA
end Topology
end bY
end
noncomputable section
namespace bY
namespace Topology
namespace aA
structure ag (_n:ℕ) where
 val:ℂ
 property:val∈Metric.closedBall (0:ℂ) 1
namespace ag
instance (n:ℕ):CoeOut (ag n) ℂ:=⟨val⟩
lemma ext {n:ℕ} {x y:ag n} (h:x.val=y.val):x=y:=by cases x; cases y; congr
instance (n:ℕ):TopologicalSpace (ag n):=TopologicalSpace.induced val inferInstance
lemma continuous_val {n:ℕ}:Continuous (fun x:ag n=>x.val):=continuous_induced_dom
def iw (n:ℕ):C(Circle,ag n) where
 toFun z:=⟨z,by
  rw [asG];exact z.property.le⟩
 continuous_toFun:=axa.2 axb
def cl {n:ℕ} (i:Fin n) (t:I):ℝ:=2*Real.pi*((i.val:ℝ)+t) / n
lemma ajP {n:ℕ} (i:Fin n):Continuous (cl i):=by unfold cl;fun_prop
def awG {n:ℕ} (i:Fin n):C(I,ag n) where
 toFun t:=iw n (Circle.exp (cl i t))
 continuous_toFun:=(iw n).continuous.comp (Circle.exp.continuous.comp (ajP i))
def ald {n:ℕ} (i:Fin n):C(I,ag n) where
 toFun t:=awG i (σ t)
 continuous_toFun:=(awG i).continuous.comp unitInterval.continuous_symm
lemma asc {n:ℕ} (i:Fin n) (t:I) :ald i t=awG i (σ t):=rfl
@[simp]
lemma asN {n:ℕ} (i:Fin n):ald i 1=awG i 0:=aw9 (awG i) unitInterval.symm_one
lemma ahU {n:ℕ} (i:Fin n) :
  awG i 1=awG (finRotate n i) 0:=by
 apply ag.ext;show (Circle.exp _:ℂ)=Circle.exp _;congr 1;apply apT.mpr;obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero i.pos.ne';by_cases hi:i=Fin.last n
 ·subst i;exact ⟨1,by simp [cl]; field_simp⟩
 ·exact ⟨0,by simp [cl,Fin.val_add_one_of_lt (Fin.val_lt_last hi)]⟩
lemma anc {n:ℕ} (i:Fin n) (t:I) :(awG i t:ℂ)∈Metric.sphere 0 1:=(Circle.exp (cl i t)).property
lemma u3 {n:ℕ} (hn:0 < n) (x:ag n)
  (hx:(x:ℂ)∈Metric.sphere 0 1) :
  ∃ i:Fin n,∃ t:I,awG i t=x:=by
 have hn':(0:ℝ) < n:=by exact_mod_cast hn
 obtain ⟨θ,hθ,auG⟩:=Circle.periodic_exp.exists_mem_Ico₀ av9 (Complex.arg x.val)
 obtain ⟨r,hr⟩:∃ r,r=θ*n / (2*Real.pi):=⟨_,rfl⟩
 have h0:0≤r:=by rw [hr]; exact div_nonneg (mul_nonneg hθ.1 hn'.le) av9.le
 have h1:r < n:=by rw [hr,div_lt_iff₀ av9]; nlinarith [hθ.2]
 refine ⟨⟨⌊r⌋₊,(Nat.floor_lt h0).2 h1⟩,⟨r - ⌊r⌋₊,sub_nonneg.2 (Nat.floor_le h0),
  by linarith [Nat.lt_floor_add_one r]⟩,ag.ext ?_⟩
 show (Circle.exp (cl _ _):ℂ)=x.val
 rw [show cl _ _=θ by simp [cl,hr]; field_simp,←auG]
 exact aw9 Subtype.val (Circle.exp_arg ⟨x.val,hx⟩)
lemma adq (i:Fin 1):awG i 0=awG i 1:=by simpa using (ahU i).symm
end ag
namespace aP
universe u
abbrev kb (aV:Type u) (dy:aV→ℕ):Type u:=Σ f,ag (dy f)
structure w9 (aV:Type u) (dy:aV→ℕ) where
 awz:aV
 index:Fin (dy awz)
namespace w9
def ca {aV:Type u} {dy:aV→ℕ} (s:w9 aV dy) (t:I):kb aV dy:=⟨s.awz,ag.awG s.index t⟩
end w9
inductive eD where
 | same
 | awK
deriving DecidableEq
namespace eD
def homeomorph:eD→(I≃ₜI)
 | same=>Homeomorph.refl I
 | awK=>unitInterval.symmHomeomorph
@[simp]
lemma aje (t:I):homeomorph same t=t:=rfl
lemma j0 (t:I) :homeomorph awK t=σ t:=rfl
end eD
structure br (aV:Type u) (dy:aV→ℕ) where
 aww:w9 aV dy
 awv:w9 aV dy
 awy:eD
namespace br
def parameter {aV:Type u} {dy:aV→ℕ} (ao:br aV dy):I≃ₜI:=ao.awy.homeomorph
def afU {aV:Type u} {dy:aV→ℕ}
  (aww awv:w9 aV dy):br aV dy where
 aww:=aww
 awv:=awv
 awy:=.same
def jt {aV:Type u} {dy:aV→ℕ}
  (aww awv:w9 aV dy):br aV dy where
 aww:=aww
 awv:=awv
 awy:=.awK
@[simp]
lemma aql {aV:Type u} {dy:aV→ℕ} (aww awv:w9 aV dy) :(afU aww awv).parameter=Homeomorph.refl I:=rfl
@[simp]
lemma aoM {aV:Type u} {dy:aV→ℕ} (aww awv:w9 aV dy) :(jt aww awv).parameter=unitInterval.symmHomeomorph:=rfl
end br
inductive kw {aV:Type u} {dy:aV→ℕ}
  (fa:Set (br aV dy)) :
  kb aV dy→kb aV dy→Prop
 | awN (ao:br aV dy)
   (h:ao∈fa) (t:I) :
   kw fa (ao.aww.ca t)
    (ao.awv.ca (ao.parameter t))
def setoid {aV:Type u} {dy:aV→ℕ} (fa:Set (br aV dy)) :Setoid (kb aV dy):=Relation.EqvGen.setoid (kw fa)
@[simp]
lemma atR {aV:Type u} {dy:aV→ℕ} :
  setoid (∅:Set (br aV dy))=⊥:=by
 ext x y
 exact ⟨fun h=>by
  induction h with
  | rel _ _ h=>obtain ⟨_,⟨⟩,_⟩:=h
  | _=>simp_all,fun h=>(h:x=y)▸Relation.EqvGen.refl _⟩
lemma gy {aV:Type u} {dy:aV→ℕ} {fa:Set (br aV dy)} (ao:br aV dy) (h:ao∈fa) (t:I) :setoid fa (ao.aww.ca t) (ao.awv.ca (ao.parameter t)):=Relation.EqvGen.rel _ _ (kw.awN ao h t)
abbrev aav {aV:Type u} {dy:aV→ℕ} (fa:Set (br aV dy)):Type u:=Quotient (setoid fa)
def mk {aV:Type u} {dy:aV→ℕ} (fa:Set (br aV dy)) :kb aV dy→aav fa:=@Quotient.mk' _ (setoid fa)
lemma continuous_mk {aV:Type u} {dy:aV→ℕ} (fa:Set (br aV dy)) :Continuous (mk fa):=axj
lemma aiJ {aV:Type u} {dy:aV→ℕ} {fa:Set (br aV dy)} (ao:br aV dy) (h:ao∈fa) (t:I) :mk fa (ao.aww.ca t) = mk fa (ao.awv.ca (ao.parameter t)):=auE (gy ao h t)
def sa {ars:Type u} {ane:ars→ℕ} {art:Type u} {anf:art→ℕ} {ahc:Set (br ars ane)} {ahd:Set (br art anf)} (e:kb ars ane≃ₜkb art anf) (h:∀ x y,setoid ahc x y↔setoid ahd (e x) (e y)) :aav ahc≃ₜaav ahd:=Homeomorph.Quotient.congr e h
end aP
end aA
end Topology
end bY
end
noncomputable section
namespace bY
namespace Topology
namespace aA
namespace au
abbrev ep (K:au) (o:K.ar):K.gQ:=o.aL
def ba (K:au) (o:K.ar) :aP.w9 K.aV K.ck:=⟨o.1,o.2⟩
structure aC (K:au) where
 aww:K.ar
 awv:K.ar
 cC:aww≠awv
 cK:¬K.iY (K.ep aww)
 dc:¬K.iY (K.ep awv)
 awy:aP.eD
 awC :
  match awy with
  | .same=>K.ep awv=K.ep aww
  | .awK=>K.ep awv=K.inv (K.ep aww)
structure c0 (K:au):Prop where
 atH:K.af
 aqz:∀ f,0 < K.ck f
namespace c0
end c0
namespace ad
def jy {awF:Type}:ad awF→awF
 | awP e=>e
 | awQ e=>e
@[simp]
lemma atI {awF:Type} (d:ad awF) :
  jy (flip d)=jy d:=by cases d<;>rfl
lemma adr {awF:Type} (x d:ad awF) :
  x=d∨x=flip d↔jy x=jy d:=by cases x<;>cases d<;>simp [jy,flip]
end ad
def c5 {awF:Type} [DecidableEq awF] (aws:List (ad awF)) (e:awF):Finset (Fin aws.length):=Finset.univ.filter fun i↦ad.jy (aws.get i)=e
@[simp]
lemma sV {awF:Type} [DecidableEq awF] (aws:List (ad awF)) (e:awF) (i:Fin aws.length) :
  i∈c5 aws e↔ad.jy (aws.get i)=e:=by simp [c5]
theorem z0
  {awF:Type} [Fintype awF] [DecidableEq awF]
  (aws:List (ad awF))
  (aru:∀ e,(c5 aws e).card = 1 ∨
   (c5 aws e).card = 2) :
  (bf awF aws).af:=by
 have ae0 (i:Fin aws.length) (d:ad awF) :
   (bf awF aws).aat d ⟨(),i⟩ ↔
    i ∈ c5 aws d.jy:=
  (ad.adr _ _).trans (sV _ _ _).symm
 refine ⟨⟨()⟩,fun _ _ _=>rfl,by rintro (_ | _) ⟨⟩,fun d=>?_⟩
 rcases aru d.jy with h | h
 ·obtain ⟨i,hi⟩:=Finset.card_eq_one.mp h
  exact .inl ⟨⟨(),i⟩,(ae0 i d).2 (by simp [hi]),
   fun ⟨_,j⟩ ho=>aw9 (Sigma.mk _) (avv.1 (hi ▸ (ae0 j d).1 ho))⟩
 ·obtain ⟨i,j,hij,hs⟩:=Finset.card_eq_two.mp h
  refine .inr ⟨⟨(),i⟩,⟨(),j⟩,fun e=>hij (eq_of_heq (Sigma.mk.inj e).2),(ae0 i d).2 (by simp [hs]),
   (ae0 j d).2 (by simp [hs]),fun ⟨_,k⟩ ho=>?_⟩
  rcases av0.1 (hs ▸ (ae0 k d).1 ho) with h | h
  exacts [.inl (aw9 (Sigma.mk _) h),.inr (aw9 (Sigma.mk _) (avv.1 h))]
lemma nv {awF:Type} [Fintype awF] [DecidableEq awF] (aws:List (ad awF)) (arv:aws≠[]) (aru:∀ e,(c5 aws e).card=1 ∨ (c5 aws e).card=2) :
  (bf awF aws).c0:=⟨z0 aws aru,fun _=>at1 arv⟩
namespace aC
def ao {K:au} (al:K.aC) :
  aP.br K.aV K.ck where
 aww:=K.ba al.aww
 awv:=K.ba al.awv
 awy:=al.awy
@[simp]
lemma nw {K:au} (al:K.aC) :al.ao.aww=K.ba al.aww:=rfl
@[simp]
lemma nx {K:au} (al:K.aC) :al.ao.awv=K.ba al.awv:=rfl
@[simp]
lemma ahe {K:au} (al:K.aC) :al.ao.awy=al.awy:=rfl
end aC
def bj (K:au) (_valid:K.c0) :Set (aP.br K.aV K.ck):=Set.range aC.ao
@[simp]
lemma ds {K:au} (awA:K.c0) (al:K.aC) :al.ao∈K.bj awA:=⟨al,rfl⟩
lemma lf {K:au} (awA:K.c0) (ao:aP.br K.aV K.ck) :ao∈K.bj awA ↔ ∃ aww awv:K.ar,ao.aww=K.ba aww ∧ ao.awv=K.ba awv ∧ aww≠awv ∧ ¬K.iY (K.ep aww) ∧ ¬K.iY (K.ep awv) ∧
    match ao.awy with
    | .same=>K.ep awv=K.ep aww
    | .awK=>K.ep awv=K.inv (K.ep aww):=by
 refine ⟨?_,?_⟩
 ·rintro ⟨p,rfl⟩;exact ⟨_,_,rfl,rfl,p.3,p.4,p.5,p.7⟩
 ·rintro ⟨s,t,hs,ht,eT,h1,h2,hc⟩;refine ⟨⟨s,t,eT,h1,h2,_,hc⟩,?_⟩;cases ao;cases hs;cases ht;rfl
def cU {awF:Type} [Fintype awF] (aws:List (ad awF)) (i:Fin aws.length) :(bf awF aws).ar:=⟨PUnit.unit,i⟩
@[simp]
lemma aqA {awF:Type} [Fintype awF] (aws:List (ad awF)) (i:Fin aws.length) :(bf awF aws).ep (cU aws i) = aws.get i:=rfl
lemma iP {awF:Type} [Fintype awF] (aws:List (ad awF)) (awA:(bf awF aws).c0) (ao :aP.br (bf awF aws).aV (bf awF aws).ck) :ao∈(bf awF aws).bj awA ↔ ∃ i j:Fin aws.length,ao.aww = (bf awF aws).ba (cU aws i) ∧ ao.awv = (bf awF aws).ba (cU aws j) ∧ i≠j ∧ ¬(bf awF aws).iY (aws.get i) ∧ ¬(bf awF aws).iY (aws.get j) ∧
    match ao.awy with
    | .same=>aws.get j=aws.get i
    | .awK=>aws.get j=ad.aiq awF (aws.get i):=by
 rw [lf];refine ⟨?_,?_⟩
 ·rintro ⟨⟨⟨⟩,i⟩,⟨⟨⟩,j⟩,hs,ht,eT,h1,h2,hc⟩;exact ⟨i,j,hs,ht,by rintro rfl; exact eT rfl,h1,h2,hc⟩
 ·rintro ⟨i,j,hs,ht,eT,h1,h2,hc⟩;exact ⟨_,_,hs,ht,fun e=>eT (eq_of_heq (Sigma.mk.inj e).2),h1,h2,hc⟩
lemma mB {K:au} {d:K.gQ} {aww awv:K.ar} (eT:aww≠awv) (mQ:K.aat d aww) (zc:K.aat d awv) :
  ¬K.iY d:=fun ⟨_,_,hu⟩=>eT ((hu _ mQ).trans (hu _ zc).symm)
def gC {K:au} (ao:aP.br K.aV K.ck) :
  aP.br K.aV K.ck where
 aww:=ao.awv
 awv:=ao.aww
 awy:=ao.awy
@[simp]
lemma apt {K:au} (ao:aP.br K.aV K.ck) :(gC ao).aww=ao.awv:=rfl
@[simp]
lemma apu {K:au} (ao:aP.br K.aV K.ck) :(gC ao).awv=ao.aww:=rfl
@[simp]
lemma aoe {K:au} (ao:aP.br K.aV K.ck) :(gC ao).awy=ao.awy:=rfl
@[simp]
lemma aqm {K:au} (ao:aP.br K.aV K.ck) :gC (gC ao)=ao:=rfl
lemma dP {K:au} (awA:K.c0) {ao:aP.br K.aV K.ck} (ang:ao∈K.bj awA) :
  gC ao∈K.bj awA:=by rw [lf] at *;obtain ⟨s,t,hs,ht,eT,h1,h2,hc⟩:=ang;refine ⟨t,s,ht,hs,eT.symm,h2,h1,?_⟩;cases hd:ao.awy<;>simp_all [K.inv_involutive]
lemma f6 {awF:Type} [Fintype awF] (aws:List (ad awF)) (awA:(bf awF aws).c0) (awY:awF) (aw7 awE:Fin aws.length) (eT:aw7≠awE) (ale:aws.get aw7=.awP awY) (aof:aws.get awE=.awQ awY) :aP.br.jt ((bf awF aws).ba (cU aws aw7)) ((bf awF aws).ba (cU aws awE)) ∈
   (bf awF aws).bj awA:=by
 have hnb:¬(bf awF aws).iY (.awP awY):=
  mB (aww:=cU aws aw7)
   (awv:=cU aws awE) (fun e=>eT (eq_of_heq (Sigma.mk.inj e).2))
   (.inl ale) (.inr aof)
 rw [iP];refine ⟨aw7,awE,rfl,rfl,eT,by rwa [ale],?_,?_⟩
 ·rw [aof];exact fun hb=>hnb ((aau _ _).1 hb)
 ·exact aof.trans (by rw [ale]; rfl)
abbrev aJ (K:au):Type:=aP.kb K.aV K.ck
abbrev bo (K:au) (awA:K.c0) :Setoid K.aJ:=aP.setoid (K.bj awA)
abbrev aX (K:au) (awA:K.c0):Type:=aP.aav (K.bj awA)
def cX (K:au) (awA:K.c0) :K.aJ→K.aX awA:=aP.mk (K.bj awA)
def ou:awO.ar:=⟨false,⟨0,by simp [awO]⟩⟩
def ov:awO.ar:=⟨true,⟨0,by simp [awO]⟩⟩
@[simp]
lemma an4 :awO.ep ou=ad.awP PUnit.unit:=rfl
@[simp]
lemma an5 :awO.ep ov=ad.awQ PUnit.unit:=rfl
@[simp]
lemma ato (e:PUnit) :awO.inv (ad.awP e)=ad.awQ e:=rfl
@[simp]
lemma atp (e:PUnit) :awO.inv (ad.awQ e)=ad.awP e:=rfl
lemma cR:awO.c0:=⟨ajd,fun f=>by cases f<;>exact Nat.one_pos⟩
theorem xD (d:awO.gQ):¬awO.iY d:=by
 rintro ⟨o,-,hu⟩
 rcases d with ⟨⟨⟩⟩ | ⟨⟨⟩⟩<;>
  cases (hu ou (by first | exact .inl rfl | exact .inr rfl)).trans
   (hu ov (by first | exact .inl rfl | exact .inr rfl)).symm
def eU:awO.aC where
 aww:=ou
 awv:=ov
 cC h:=by cases aw9 Sigma.fst h
 cK:=xD _
 dc:=xD _
 awy:=.awK
 awC:=rfl
lemma lu :eU.ao ∈ awO.bj cR:=⟨_,rfl⟩
end au
end aA
end Topology
end bY
end
noncomputable section
namespace Complex
abbrev cm:Type:=Metric.closedBall (0:ℂ) 1
def cm.dJ (r:ℝ):cm:=⟨r.fourierChar,r.fourierChar.2.le⟩
end Complex
namespace bY.Topology.aA
open Complex Set
inductive g7 (p n:ℕ):cm→cm→Prop
 | a (x:Icc (0:ℝ) 1) (i:Fin p):g7 p n
   (.dJ <| (4*i+x) / (4*p+3*n))
   (.dJ <| (4*i+3 - x) / (4*p+3*n))
 | b (x:Icc (0:ℝ) 1) (i:Fin p):g7 p n
   (.dJ <| (4*i+1+x) / (4*p+3*n))
   (.dJ <| (4*i+4 - x) / (4*p+3*n))
 | c (x:Icc (0:ℝ) 1) (i:Fin n):g7 p n
   (.dJ <| - (3*i+x) / (4*p+3*n))
   (.dJ <| - (3*i+3 - x) / (4*p+3*n))
inductive gZ (p n:ℕ):cm→cm→Prop
 | a (x:Icc (0:ℝ) 1) (i:Fin p):gZ p n
   (.dJ <| (2*i+x) / (2*p+3*n))
   (.dJ <| (2*i+1+x) / (2*p+3*n))
 | c (x:Icc (0:ℝ) 1) (i:Fin n):gZ p n
   (.dJ <| -(3*i+x) / (2*p+3*n))
   (.dJ <| -(3*i+3 - x) / (2*p+3*n))
end bY.Topology.aA
end
noncomputable section
open scoped Manifold
namespace bY
namespace Topology
namespace aA
abbrev d9:Type:=Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1
inductive bV where
 | awO
 | nk (aq1 yd:ℕ)
 | ka (aoN yd:ℕ)
deriving DecidableEq
def bV.ix:bV→Prop
 | bV.awO=>True
 | bV.nk aq1 yd=>1≤aq1∨1≤yd
 | bV.ka aoN _boundaryComponents=>1≤aoN
end aA
end Topology
end bY
end
noncomputable section
namespace bY
namespace Topology
namespace aA
namespace au
lemma ic {awF:Type} [DecidableEq awF] (aws:List (ad awF)) (e:awF) :(c5 aws e).card =
   (aws.map ad.jy).count e:=by have h:=avq e (.map ad.jy ⟨aws,rfl⟩);simp [c5,List.Vector.get,List.Vector.map,List.Vector.toList] at h ⊢;exact h
end au
namespace bV
open au
inductive eA (p n:ℕ)
 | a:Fin p→eA p n
 | b:Fin p→eA p n
 | c:Fin n→eA p n
 | h:Fin n→eA p n
 deriving DecidableEq,Fintype
inductive ea (p n:ℕ)
 | a:Fin p→ea p n
 | c:Fin n→ea p n
 | h:Fin n→ea p n
 deriving DecidableEq,Fintype
def jn {p n:ℕ} (i:Fin p) :List (ad (eA p n)):=[.awP (.a i),.awP (.b i),.awQ (.a i),.awQ (.b i)]
def iH {p n:ℕ} (i:Fin n) :List (ad (eA p n)):=[.awP (.c i),.awP (.h i),.awQ (.c i)]
def gD {p n:ℕ} (i:Fin p) :List (ad (ea p n)):=[.awP (.a i),.awP (.a i)]
def gE {p n:ℕ} (i:Fin n) :List (ad (ea p n)):=[.awP (.c i),.awP (.h i),.awQ (.c i)]
def aT (p n:ℕ):List (ad (eA p n)):=
 (List.ofFn (fun i:Fin p↦jn (n:=n) i)).flatten ++
  (List.ofFn (fun i:Fin n↦iH (p:=p) i)).flatten
def aW (p n:ℕ) :List (ad (ea p n)):=
 (List.ofFn (fun i:Fin p↦gD (n:=n) i)).flatten ++
  (List.ofFn (fun i:Fin n↦gE (p:=p) i)).flatten
lemma es (p n:ℕ) :
  (aT p n).length=4*p+3*n:=by simp [aT,jn,iH,avj,avN]
lemma e3 (p n:ℕ) :
  (aW p n).length=2*p+3*n:=by simp [aW,gD,gE,avj,avN]
lemma kx {m n:ℕ} (i:Fin m) (j:Fin n) (h:i.val*n+j.val < m*n) :finProdFinEquiv.symm (⟨i.val*n+j.val,h⟩:Fin (m*n))=(i,j):=finProdFinEquiv.symm_apply_eq.2 (aq8 (by simp [finProdFinEquiv,avN,avO]))
@[simp] private theorem Fin.atJ {m n:ℕ} (i:Fin m) (j:Fin n)
  (h:i.val*n+j.val < m*n) :
  (⟨i.val*n+j.val,h⟩:Fin (m*n)).divNat=i:=by simpa [finProdFinEquiv] using aw9 Prod.fst (kx i j h)
def qS {p n:ℕ} (q:Fin (p*4)) :ad (eA p n):=
 let ij:=finProdFinEquiv.symm q
 (jn (n:=n) ij.1).get ij.2
def pC {p n:ℕ} (q:Fin (n*3)) :ad (eA p n):=
 let ij:=finProdFinEquiv.symm q
 (iH (p:=p) ij.1).get ij.2
lemma uk (p n:ℕ) :
  (List.ofFn (fun i:Fin p↦jn (n:=n) i)).flatten =
   List.ofFn (qS (p:=p) (n:=n)):=by rw [avX];congr 2 with i;simp [qS,jn]
lemma ab1 (p n:ℕ) :
  (List.ofFn (fun i:Fin n↦iH (p:=p) i)).flatten =
   List.ofFn (pC (p:=p) (n:=n)):=by rw [avX];congr 2 with i;simp [pC,iH]
def bL (p n:ℕ) (i:Fin p) (k:Fin 4) :
  Fin (aT p n).length:=
 ⟨i.val*4+k.val,by
  rw [es];omega⟩
def cx (p n:ℕ) (j:Fin n) (k:Fin 3) :
  Fin (aT p n).length:=
 ⟨4*p+j.val*3+k.val,by
  rw [es];omega⟩
lemma iZ (p n:ℕ) (i:Fin p) (k:Fin 4) :(bL p n i k).val=i.val*4+k.val:=rfl
@[simp]
lemma tm (p n:ℕ) (j:Fin n) (k:Fin 3) :(cx p n j k).val=4*p+j.val*3+k.val:=rfl
lemma dG (p n:ℕ) (i:Fin p) (k:Fin 4) :(aT p n).get (bL p n i k) =
   (jn (n:=n) i).get k:=by
 simp [aT,uk,bL,
  show i.1*4+k < p*4 by omega,qS,Fin.modNat,apP k.isLt]
 rw [kx]
lemma e8 (p n:ℕ) (j:Fin n) (k:Fin 3) :(aT p n).get (cx p n j k) =
   (iH (p:=p) j).get k:=by
 simp [aT,uk,ab1,
  cx,List.getElem_append,show ¬ 4*p+j.1*3+k < p*4 by omega,show 4*p+j.1*3+k-p*4=j*3+k by omega,pC,Fin.modNat,apP k.isLt]
 rw [kx]
lemma wE (p n:ℕ) (i:Fin p) :(aT p n).get (bL p n i 0) = .awP (.a i):=dG p n i 0
lemma wF (p n:ℕ) (i:Fin p) :(aT p n).get (bL p n i 1) = .awP (.b i):=dG p n i 1
lemma wG (p n:ℕ) (i:Fin p) :(aT p n).get (bL p n i 2) = .awQ (.a i):=dG p n i 2
lemma wH (p n:ℕ) (i:Fin p) :(aT p n).get (bL p n i 3) = .awQ (.b i):=dG p n i 3
lemma vD (p n:ℕ) (j:Fin n) :(aT p n).get (cx p n j 0) = .awP (.c j):=e8 p n j 0
lemma vE (p n:ℕ) (j:Fin n) :(aT p n).get (cx p n j 1) = .awP (.h j):=e8 p n j 1
lemma vF (p n:ℕ) (j:Fin n) :(aT p n).get (cx p n j 2) = .awQ (.c j):=e8 p n j 2
def n6 {p n:ℕ} (q:Fin (p*2)) :ad (ea p n):=
 let ij:=finProdFinEquiv.symm q
 (gD (n:=n) ij.1).get ij.2
def n7 {p n:ℕ} (q:Fin (n*3)) :ad (ea p n):=
 let ij:=finProdFinEquiv.symm q
 (gE (p:=p) ij.1).get ij.2
lemma q7 (p n:ℕ) :
  (List.ofFn (fun i:Fin p↦gD (n:=n) i)).flatten =
   List.ofFn (n6 (p:=p) (n:=n)):=by rw [avX];congr 2 with i;simp [n6,gD]
lemma z1 (p n:ℕ) :
  (List.ofFn (fun i:Fin n↦gE (p:=p) i)).flatten =
   List.ofFn (n7 (p:=p) (n:=n)):=by rw [avX];congr 2 with i;simp [n7,gE]
def cr (p n:ℕ) (i:Fin p) (k:Fin 2) :
  Fin (aW p n).length:=
 ⟨i.val*2+k.val,by
  rw [e3];omega⟩
def cc (p n:ℕ) (j:Fin n) (k:Fin 3) :
  Fin (aW p n).length:=
 ⟨2*p+j.val*3+k.val,by
  rw [e3];omega⟩
@[simp]
lemma rJ (p n:ℕ) (i:Fin p) (k:Fin 2) :(cr p n i k).val=i.val*2+k.val:=rfl
@[simp]
lemma rK (p n:ℕ) (j:Fin n) (k:Fin 3) :(cc p n j k).val=2*p+j.val*3+k.val:=rfl
lemma fK (p n:ℕ) (i:Fin p) (k:Fin 2) :(aW p n).get (cr p n i k) =
   (gD (n:=n) i).get k:=by
 simp [aW,q7,cr,
  show i.1*2+k < p*2 by omega,n6,Fin.modNat,apP k.isLt]
 rw [kx]
lemma eB (p n:ℕ) (j:Fin n) (k:Fin 3) :(aW p n).get (cc p n j k) =
   (gE (p:=p) j).get k:=by
 simp [aW,q7,z1,
  cc,List.getElem_append,show ¬ 2*p+j.1*3+k < p*2 by omega,show 2*p+j.1*3+k-p*2=j*3+k by omega,n7,Fin.modNat,apP k.isLt]
 rw [kx]
lemma mu (p n:ℕ) (i:Fin p) :(aW p n).get (cr p n i 0) = .awP (.a i):=fK p n i 0
lemma mf (p n:ℕ) (i:Fin p) :(aW p n).get (cr p n i 1) = .awP (.a i):=fK p n i 1
lemma tY (p n:ℕ) (j:Fin n) :(aW p n).get (cc p n j 0) = .awP (.c j):=eB p n j 0
lemma tZ (p n:ℕ) (j:Fin n) :(aW p n).get (cc p n j 1) = .awP (.h j):=eB p n j 1
lemma t3 (p n:ℕ) (j:Fin n) :(aW p n).get (cc p n j 2) = .awQ (.c j):=eB p n j 2
lemma fo (p n:ℕ) (e:eA p n) :(c5 (aT p n) e).card =
   match e with
   | .a _=>2
   | .b _=>2
   | .c _=>2
   | .h _=>1:=by
 rw [ic]
 cases e<;>
  simp [aT,jn,iH,ad.jy,List.count_flatten,avj,aoP,awe]
lemma fU (p n:ℕ) (e:ea p n) :(c5 (aW p n) e).card =
   match e with
   | .a _=>2
   | .c _=>2
   | .h _=>1:=by
 rw [ic]
 cases e<;>
  simp [aW,gD,gE,ad.jy,List.count_flatten,avj,aoP,awe]
def bt (p n:ℕ):au:=bf (eA p n) (aT p n)
def bJ (p n:ℕ):au:=bf (ea p n) (aW p n)
@[simp]
lemma anh (p n:ℕ) :(bt p n).awt PUnit.unit=aT p n:=rfl
@[simp]
lemma amk (p n:ℕ) :(bJ p n).awt PUnit.unit = aW p n:=rfl
@[simp]
lemma ajQ (p n:ℕ) :(bt p n).ck PUnit.unit=4*p+3*n:=es p n
@[simp]
lemma aja (p n:ℕ) :(bJ p n).ck PUnit.unit=2*p+3*n:=e3 p n
lemma um {p n:ℕ} (h:1≤p∨1≤n) :aT p n≠[]:=List.ne_nil_of_length_pos (by rw [es]; omega)
lemma sc {p n:ℕ} (h:1≤p) :aW p n≠[]:=List.ne_nil_of_length_pos (by rw [e3]; omega)
lemma cN {p n:ℕ} (h:1≤p∨1≤n) :(bt p n).c0:=
 nv _ (um h) fun e=>by
  rw [fo]; cases e<;>simp
lemma c6 {p n:ℕ} (h:1≤p) :(bJ p n).c0:=
 nv _ (sc h) fun e=>by
  rw [fU]; cases e<;>simp
end bV
end aA
end Topology
end bY
end
noncomputable section
namespace bY
namespace Topology
namespace aA
namespace bV
open au
def qA {p n:ℕ} (i:Fin p) :aP.br (bJ p n).aV (bJ p n).ck:=
 aP.br.afU
  ((bJ p n).ba (cU (aW p n) (cr p n i 0)))
  ((bJ p n).ba (cU (aW p n) (cr p n i 1)))
def qB {p n:ℕ} (j:Fin n) :aP.br (bJ p n).aV (bJ p n).ck:=
 aP.br.jt
  ((bJ p n).ba (cU (aW p n) (cc p n j 0)))
  ((bJ p n).ba (cU (aW p n) (cc p n j 2)))
def ny {p n:ℕ} (i:Fin p) :aP.br (bJ p n).aV (bJ p n).ck:=
 aP.br.afU
  ((bJ p n).ba (cU (aW p n) (cr p n i 1)))
  ((bJ p n).ba (cU (aW p n) (cr p n i 0)))
def nz {p n:ℕ} (j:Fin n) :aP.br (bJ p n).aV (bJ p n).ck:=
 aP.br.jt
  ((bJ p n).ba (cU (aW p n) (cc p n j 2)))
  ((bJ p n).ba (cU (aW p n) (cc p n j 0)))
lemma apH {E} [DecidableEq E] {w:List (ad E)} {e i j s t} (hc:(c5 w e).card=2) (hij:i≠j) (hi:w.get i=s) (hj:w.get j=t)
  (hs:s.jy=e∧t.jy=e:=by exact ⟨rfl,rfl⟩):c5 w e={i,j}:=Finset.eq_of_superset_of_card_ge (by simp_all [Finset.insert_subset_iff]) (by simp [hc,hij])
lemma atS {E} [DecidableEq E] {w:List (ad E)} {e i s}
  (hc:(c5 w e).card=1) (hi:w.get i=s) (hs:s.jy=e:=by rfl) :
  c5 w e={i}:=Finset.eq_of_superset_of_card_ge (by simp_all) (by simp [hc])
lemma ku {p n:ℕ} (i:Fin p) :cr p n i 0 ≠
   cr p n i 1:=by simp [Fin.ext_iff]
lemma oe {p n:ℕ} (j:Fin n) :cc p n j 0 ≠
   cc p n j 2:=by simp [Fin.ext_iff]
lemma uz {p n:ℕ} (i:Fin p) :c5 (aW p n) (.a i) = {cr p n i 0,cr p n i 1}:=apH (fU ..) (ku _) (fK ..) (fK ..)
lemma uA {p n:ℕ} (j:Fin n) :c5 (aW p n) (.c j) = {cc p n j 0,cc p n j 2}:=apH (fU ..) (oe _) (eB ..) (eB ..)
lemma uB {p n:ℕ} (j:Fin n) :c5 (aW p n) (.h j) = {cc p n j 1}:=atS (fU ..) (tZ ..)
lemma kV {p n:ℕ} (hp:1≤p) (i:Fin p) :qA (n:=n) i ∈
   (bJ p n).bj
    (c6 hp):=by
 have:=mB (aww:=cU _ (cr p n i 0)) (awv:=cU _ (cr p n i 1)) (fun h↦ku i (aq8 (aw9 (·.2.val) h))) (.inl (mu p n i)) (.inl (mf p n i))
 refine (iP _ _ _).2 ⟨_,_,rfl,rfl,ku i,?_,?_,?_⟩<;>
  simp_all only [mu,mf]<;>trivial
lemma kW {p n:ℕ} (hp:1≤p) (j:Fin n) :qB (p:=p) j ∈
   (bJ p n).bj
    (c6 hp):=f6 _ _ _ _ _ (oe j) (tY p n j) (t3 p n j)
lemma sW {p n:ℕ} (hp:1≤p) (i:Fin p) :ny (n:=n) i ∈
   (bJ p n).bj
    (c6 hp):=dP _ (kV hp i)
lemma sX {p n:ℕ} (hp:1≤p) (j:Fin n) :nz (p:=p) j ∈
   (bJ p n).bj
    (c6 hp):=dP _ (kW hp j)
lemma sY
  {p n:ℕ} (hp:1≤p)
  (ao :
   aP.br (bJ p n).aV
    (bJ p n).ck) :
  ao ∈
    (bJ p n).bj
     (c6 hp) ↔
   (∃ i:Fin p,
     ao=qA (n:=n) i ∨
     ao=ny (n:=n) i) ∨
   ∃ j:Fin n,
    ao=qB (p:=p) j ∨
    ao=nz (p:=p) j:=by
 refine ⟨fun h↦?_,?_⟩
 ·obtain ⟨s,t,d⟩:=ao
  obtain ⟨i,j,rfl,rfl,hij,-,-,hc⟩:=(iP _ _ _).1 h
  have hi:=(sV _ _ i).2 rfl
  have hj:j∈c5 _ (ad.jy (List.get _ i)):=by
   cases d<;>simp_all
  revert hi hj
  cases ad.jy (List.get _ i)<;>
   simp only [uz,uA,uB,av0,avv]<;>
   rintro (rfl | rfl) (rfl | rfl)<;>cases d<;>
   first | exact absurd rfl hij | (simp only [fK,eB] at hc; cases hc; done) | exact .inl ⟨_,by tauto⟩ | exact .inr ⟨_,by tauto⟩
 ·rintro (⟨i,rfl | rfl⟩ | ⟨j,rfl | rfl⟩)
  exacts [kV hp i,sW hp i,kW hp j,sX hp j]
lemma p7 {p n:ℕ} (i:Fin p) :bL p n i 0 ≠
   bL p n i 2:=by simp [Fin.ext_iff,iZ]
lemma pL {p n:ℕ} (i:Fin p) :bL p n i 1 ≠
   bL p n i 3:=by simp [Fin.ext_iff,iZ]
lemma pn {p n:ℕ} (j:Fin n) :cx p n j 0 ≠
   cx p n j 2:=by simp [Fin.ext_iff]
lemma v7 {p n:ℕ} (i:Fin p) :c5 (aT p n) (.a i) = {bL p n i 0,bL p n i 2}:=apH (fo ..) (p7 _) (dG ..) (dG ..)
lemma v8 {p n:ℕ} (i:Fin p) :c5 (aT p n) (.b i) = {bL p n i 1,bL p n i 3}:=apH (fo ..) (pL _) (dG ..) (dG ..)
lemma v9 {p n:ℕ} (j:Fin n) :c5 (aT p n) (.c j) = {cx p n j 0,cx p n j 2}:=apH (fo ..) (pn _) (e8 ..) (e8 ..)
lemma wa {p n:ℕ} (j:Fin n) :c5 (aT p n) (.h j) = {cx p n j 1}:=atS (fo ..) (vE ..)
def sN {p n:ℕ} (i:Fin p) :aP.br (bt p n).aV (bt p n).ck:=
 aP.br.jt
  ((bt p n).ba (cU (aT p n) (bL p n i 0)))
  ((bt p n).ba (cU (aT p n) (bL p n i 2)))
def sO {p n:ℕ} (i:Fin p) :aP.br (bt p n).aV (bt p n).ck:=
 aP.br.jt
  ((bt p n).ba (cU (aT p n) (bL p n i 1)))
  ((bt p n).ba (cU (aT p n) (bL p n i 3)))
def sd {p n:ℕ} (j:Fin n) :aP.br (bt p n).aV (bt p n).ck:=
 aP.br.jt
  ((bt p n).ba (cU (aT p n) (cx p n j 0)))
  ((bt p n).ba (cU (aT p n) (cx p n j 2)))
def po {p n:ℕ} (i:Fin p) :aP.br (bt p n).aV (bt p n).ck:=
 aP.br.jt
  ((bt p n).ba (cU (aT p n) (bL p n i 2)))
  ((bt p n).ba (cU (aT p n) (bL p n i 0)))
def pq {p n:ℕ} (i:Fin p) :aP.br (bt p n).aV (bt p n).ck:=
 aP.br.jt
  ((bt p n).ba (cU (aT p n) (bL p n i 3)))
  ((bt p n).ba (cU (aT p n) (bL p n i 1)))
def oW {p n:ℕ} (j:Fin n) :aP.br (bt p n).aV (bt p n).ck:=
 aP.br.jt
  ((bt p n).ba (cU (aT p n) (cx p n j 2)))
  ((bt p n).ba (cU (aT p n) (cx p n j 0)))
lemma mg {p n:ℕ} (gh:1≤p∨1≤n) (i:Fin p) :sN (n:=n) i ∈
   (bt p n).bj
    (cN gh):=f6 _ _ _ _ _ (p7 i) (wE p n i) (wG p n i)
lemma mh {p n:ℕ} (gh:1≤p∨1≤n) (i:Fin p) :sO (n:=n) i ∈
   (bt p n).bj
    (cN gh):=f6 _ _ _ _ _ (pL i) (wF p n i) (wH p n i)
lemma lW {p n:ℕ} (gh:1≤p∨1≤n) (j:Fin n) :sd (p:=p) j ∈
   (bt p n).bj
    (cN gh):=f6 _ _ _ _ _ (pn j) (vD p n j) (vF p n j)
lemma u4 {p n:ℕ} (gh:1≤p∨1≤n) (i:Fin p) :po (n:=n) i ∈
   (bt p n).bj
    (cN gh):=dP _ (mg gh i)
lemma u5 {p n:ℕ} (gh:1≤p∨1≤n) (i:Fin p) :pq (n:=n) i ∈
   (bt p n).bj
    (cN gh):=dP _ (mh gh i)
lemma uC {p n:ℕ} (gh:1≤p∨1≤n) (j:Fin n) :oW (p:=p) j ∈
   (bt p n).bj
    (cN gh):=dP _ (lW gh j)
lemma uD
  {p n:ℕ} (gh:1≤p∨1≤n)
  (ao :
   aP.br (bt p n).aV
    (bt p n).ck) :
  ao ∈
    (bt p n).bj
     (cN gh) ↔
   (∃ i:Fin p,
     ao=sN (n:=n) i ∨
     ao=po (n:=n) i) ∨
   (∃ i:Fin p,
     ao=sO (n:=n) i ∨
     ao=pq (n:=n) i) ∨
   ∃ j:Fin n,
    ao=sd (p:=p) j ∨
    ao=oW (p:=p) j:=by
 refine ⟨fun h↦?_,?_⟩
 ·obtain ⟨s,t,d⟩:=ao
  obtain ⟨i,j,rfl,rfl,hij,-,-,hc⟩:=(iP _ _ _).1 h
  have hi:=(sV _ _ i).2 rfl
  have hj:j∈c5 _ (ad.jy (List.get _ i)):=by
   cases d<;>simp_all
  revert hi hj
  cases ad.jy (List.get _ i)<;>
   simp only [v7,v8,v9,wa,av0,avv]<;>
   rintro (rfl | rfl) (rfl | rfl)<;>cases d<;>
   first | exact absurd rfl hij | (simp only [dG,e8] at hc; cases hc; done) | exact .inl ⟨_,by tauto⟩ | exact .inr (.inl ⟨_,by tauto⟩) | exact .inr (.inr ⟨_,by tauto⟩)
 ·rintro (⟨i,rfl | rfl⟩ | ⟨i,rfl | rfl⟩ | ⟨j,rfl | rfl⟩)
  exacts [mg gh i,u4 gh i,mh gh i,u5 gh i,lW gh j,uC gh j]
end bV
end aA
end Topology
end bY
end
noncomputable section
namespace Complex
lemma cm.sB (r:ℝ) (k:ℤ) :
  cm.dJ (r+k)=cm.dJ r:=by
 apply abN
 change (Circle.exp (2*Real.pi*(r+k)):ℂ) =
  (Circle.exp (2*Real.pi*r):ℂ)
 apply aw9 (fun z:Circle↦(z:ℂ))
 apply apT.mpr;refine ⟨k,?_⟩;ring
end Complex
namespace bY
namespace Topology
namespace aA
open Complex
def wb {X:Type*} [TopologicalSpace X] (r:X→X→Prop) :
  Quot r≃ₜQuotient (Relation.EqvGen.setoid r) where
 toFun:=
  Quot.lift
   (fun x↦@Quotient.mk' X (Relation.EqvGen.setoid r) x)
   fun _ _ h↦auE (Relation.EqvGen.rel _ _ h)
 invFun:=Quotient.lift (Quot.mk r) fun _ _ h↦avr h
 left_inv:=by intro q;induction q using Quot.inductionOn;rfl
 right_inv:=by intro q;induction q using Quotient.inductionOn;rfl
 continuous_toFun:=
  axe
   (fun _ _ h↦auE (Relation.EqvGen.rel _ _ h))
   axj
 continuous_invFun:=Continuous.quotient_lift continuous_quot_mk fun _ _ h↦avr h
lemma rL {X Y:Type*} {r:X→X→Prop} {s:Y→Y→Prop} (f:X→Y) (auH:∀ x y,r x y→Relation.EqvGen s (f x) (f y)) {x y:X} (c8:Relation.EqvGen r x y) :
  Relation.EqvGen s (f x) (f y):=by
 induction c8 with
 | rel x y h=>exact auH x y h
 | refl=>exact Relation.EqvGen.refl _
 | symm x y _ ih=>exact Relation.EqvGen.symm _ _ ih
 | trans x y z _ _ c8 hyz=>exact Relation.EqvGen.trans _ _ _ c8 hyz
lemma aef {X Y:Type*} {r:X→X→Prop} {s:Y→Y→Prop} (e:X ≃ Y) (amz:∀ x y,r x y→Relation.EqvGen s (e x) (e y)) (alf:∀ x y,s x y→Relation.EqvGen r (e.symm x) (e.symm y)) (x y:X) :
  Relation.EqvGen r x y↔Relation.EqvGen s (e x) (e y):=by
 constructor
 ·exact rL e amz
 ·intro h;have h':=rL e.symm alf h;simpa using h'
def pM
  {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {r:X→X→Prop} {s:Y→Y→Prop}
  (e:X≃ₜY)
  (amz:∀ x y,r x y→Relation.EqvGen s (e x) (e y))
  (alf:∀ x y,s x y→Relation.EqvGen r (e.symm x) (e.symm y)) :
  Quotient (Relation.EqvGen.setoid r)≃ₜQuot s:=
 (Homeomorph.Quotient.congr e (fun x y↦by
   change Relation.EqvGen r x y↔Relation.EqvGen s (e x) (e y)
   exact aef (r:=r) (s:=s) e.toEquiv
    amz alf x y)).trans
  (wb s).symm
namespace ag
def jb (m:ℕ) :
  ag m≃ₜcm where
 toFun z:=⟨z.val,z.property⟩
 invFun z:=⟨z.1,z.2⟩
 left_inv _:=ag.ext rfl
 right_inv _:=abN rfl
 continuous_toFun:=ag.continuous_val.subtype_mk _
 continuous_invFun:=axa.2 axb
lemma ads {m:ℕ} (i:Fin m) (t:I) :jb m (awG i t) =
   cm.dJ (((i.val:ℝ)+(t:ℝ)) / m):=by
 apply abN
 change (Circle.exp (cl i t):ℂ) =
  (Circle.exp (2*Real.pi*(((i.val:ℝ)+(t:ℝ)) / m)):ℂ)
 congr 2;unfold cl;ring
end ag
namespace aP
def ab2 (m:ℕ) :
  kb PUnit (fun _↦m)≃ₜcm where
 toFun z:=ag.jb m z.2
 invFun z:=⟨PUnit.unit,(ag.jb m).symm z⟩
 left_inv:=by rintro ⟨awz,z⟩;cases awz;simp
 right_inv z:=(ag.jb m).apply_symm_apply z
 continuous_toFun:=by apply axf;intro awz;cases awz;exact (ag.jb m).continuous
 continuous_invFun:=continuous_sigmaMk.comp (ag.jb m).symm.continuous
end aP
namespace au
def aR {awF:Type} [Fintype awF] (aws:List (ad awF)) :
  (bf awF aws).aJ≃ₜcm:=by
 change aP.kb PUnit (fun _↦aws.length)≃ₜcm
 exact aP.ab2 aws.length
lemma lv {awF:Type} [Fintype awF] (aws:List (ad awF)) (i:Fin aws.length) (t:I) :aR aws (aP.w9.ca ((bf awF aws).ba ⟨PUnit.unit,i⟩) t) = cm.dJ (((i.val:ℝ)+(t:ℝ)) / aws.length):=ag.ads i t
end au
end aA
end Topology
end bY
end
noncomputable section
namespace bY.Topology.aA.bV
open Complex
open au
def dn (p n:ℕ) (i:Fin (aT p n).length) (t:I) :(bt p n).aJ:=
 aP.w9.ca
  ((bt p n).ba ⟨PUnit.unit,i⟩) t
lemma gJ (p n:ℕ) (i:Fin (aT p n).length) (t:I) :aR (aT p n) (dn p n i t) = cm.dJ
    (((i.val:ℝ)+(t:ℝ)) / (aT p n).length):=by
 simpa [bt,dn] using
  lv
   (aT p n) i t
lemma tn {p n:ℕ} (i:Fin p) (t:I) :aR (aT p n) (dn p n (bL p n i 0) t) = cm.dJ
    ((4*(i:ℝ)+(t:ℝ)) / (4*p+3*n)):=by simp [gJ,iZ,es]; ring_nf
lemma tp {p n:ℕ} (i:Fin p) (t:I) :aR (aT p n) (dn p n (bL p n i 2) (σ t)) = cm.dJ
    ((4*(i:ℝ)+3 - (t:ℝ)) / (4*p+3*n)):=by simp [gJ,iZ,es]; ring_nf
lemma tq {p n:ℕ} (i:Fin p) (t:I) :aR (aT p n) (dn p n (bL p n i 1) t) = cm.dJ
    ((4*(i:ℝ)+1+(t:ℝ)) / (4*p+3*n)):=by simp [gJ,iZ,es]; ring_nf
lemma tr {p n:ℕ} (i:Fin p) (t:I) :aR (aT p n) (dn p n (bL p n i 3) (σ t)) = cm.dJ
    ((4*(i:ℝ)+4 - (t:ℝ)) / (4*p+3*n)):=by simp [gJ,iZ,es]; ring_nf
lemma aa9 {p n:ℕ} (j:Fin n) (t:I) :aR (aT p n) (dn p n (cx p n j 0) t) = cm.dJ
    ((4*(p:ℝ)+3*(j:ℝ)+(t:ℝ)) / (4*p+3*n)):=by simp [gJ,tm,es]; ring_nf
lemma aba {p n:ℕ} (j:Fin n) (t:I) :aR (aT p n) (dn p n (cx p n j 2) (σ t)) = cm.dJ
    ((4*(p:ℝ)+3*(j:ℝ)+3 - (t:ℝ)) / (4*p+3*n)):=by simp [gJ,tm,es]; ring_nf
lemma uW {n:ℕ} (j:Fin n) :
  ((Fin.rev j:Fin n):ℝ)=n - (j:ℝ) - 1:=by rw [Fin.val_rev,awu (Nat.succ_le_iff.mpr j.isLt)];push_cast;ring
lemma lP {p n:ℕ} (j:Fin n) (t:I) :cm.dJ (-(3*((Fin.rev j:Fin n):ℝ)+(t:ℝ)) / (4*p+3*n)) = aR (aT p n) (dn p n (cx p n j 2)
     (σ t)):=by rw [aba,←cm.sB _ 1,uW];congr 1; field_simp [show (4*(p:ℝ)+3*n)≠0 by have:=j.pos; norm_cast; omega];ring
lemma lQ {p n:ℕ} (j:Fin n) (t:I) :cm.dJ (-(3*((Fin.rev j:Fin n):ℝ)+3 - (t:ℝ)) / (4*p+3*n)) = aR (aT p n)
    (dn p n (cx p n j 0) t):=by rw [aa9,←cm.sB _ 1,uW];congr 1; field_simp [show (4*(p:ℝ)+3*n)≠0 by have:=j.pos; norm_cast; omega];ring
lemma rM {p n:ℕ} (i:Fin p) (t:I) :Relation.EqvGen (g7 p n) (aR (aT p n) (dn p n (bL p n i 0) t)) (aR (aT p n) (dn p n (bL p n i 2)
     (σ t))):=by rw [tn,tp];exact .rel _ _ (g7.a (n:=n) t i)
lemma rN {p n:ℕ} (i:Fin p) (t:I) :Relation.EqvGen (g7 p n) (aR (aT p n) (dn p n (bL p n i 1) t)) (aR (aT p n) (dn p n (bL p n i 3)
     (σ t))):=by rw [tq,tr];exact .rel _ _ (g7.b (n:=n) t i)
lemma qC {p n:ℕ} (j:Fin n) (t:I) :Relation.EqvGen (g7 p n) (aR (aT p n) (dn p n (cx p n j 0) t)) (aR (aT p n) (dn p n (cx p n j 2)
     (σ t))):=by rw [←lQ,←lP];exact .symm _ _ (.rel _ _ (g7.c (p:=p) t (Fin.rev j)))
def dU (p n:ℕ) (i:Fin (aW p n).length) (t:I) :(bJ p n).aJ:=
 aP.w9.ca
  ((bJ p n).ba ⟨PUnit.unit,i⟩) t
lemma jI (p n:ℕ) (i:Fin (aW p n).length) (t:I) :aR (aW p n) (dU p n i t) = cm.dJ
    (((i.val:ℝ)+(t:ℝ)) / (aW p n).length):=by
 simpa [bJ,dU] using
  lv
   (aW p n) i t
lemma pN {p n:ℕ} (i:Fin p) (t:I) :aR (aW p n) (dU p n (cr p n i 0) t) = cm.dJ
    ((2*(i:ℝ)+(t:ℝ)) / (2*p+3*n)):=by simp [jI,rJ,e3]; ring_nf
lemma pr {p n:ℕ} (i:Fin p) (t:I) :aR (aW p n) (dU p n (cr p n i 1) t) = cm.dJ
    ((2*(i:ℝ)+1+(t:ℝ)) / (2*p+3*n)):=by simp [jI,rJ,e3]; ring_nf
lemma zd {p n:ℕ} (j:Fin n) (t:I) :aR (aW p n) (dU p n (cc p n j 0) t) = cm.dJ
    ((2*(p:ℝ)+3*(j:ℝ)+(t:ℝ)) / (2*p+3*n)):=by simp [jI,rK,e3]; ring_nf
lemma ze {p n:ℕ} (j:Fin n) (t:I) :aR (aW p n) (dU p n (cc p n j 2) (σ t)) = cm.dJ ((2*(p:ℝ)+3*(j:ℝ)+3 - (t:ℝ)) /
     (2*p+3*n)):=by simp [jI,rK,e3]; ring_nf
lemma kX {p n:ℕ} (j:Fin n) (t:I) :cm.dJ (-(3*((Fin.rev j:Fin n):ℝ)+(t:ℝ)) / (2*p+3*n)) = aR (aW p n) (dU p n
     (cc p n j 2) (σ t)):=by rw [ze,←cm.sB _ 1,uW];congr 1; field_simp [show (2*(p:ℝ)+3*n)≠0 by have:=j.pos; norm_cast; omega];ring
lemma kY {p n:ℕ} (j:Fin n) (t:I) :cm.dJ (-(3*((Fin.rev j:Fin n):ℝ)+3 - (t:ℝ)) / (2*p+3*n)) = aR (aW p n) (dU p n
     (cc p n j 0) t):=by rw [zd,←cm.sB _ 1,uW];congr 1; field_simp [show (2*(p:ℝ)+3*n)≠0 by have:=j.pos; norm_cast; omega];ring
lemma ps {p n:ℕ} (i:Fin p) (t:I) :Relation.EqvGen (gZ p n) (aR (aW p n) (dU p n (cr p n i 0) t)) (aR (aW p n) (dU p n
     (cr p n i 1) t)):=by rw [pN,pr];exact .rel _ _ (gZ.a (n:=n) t i)
lemma pt {p n:ℕ} (j:Fin n) (t:I) :Relation.EqvGen (gZ p n) (aR (aW p n) (dU p n (cc p n j 0) t)) (aR (aW p n) (dU p n
     (cc p n j 2) (σ t))):=by rw [←kY,←kX];exact .symm _ _ (.rel _ _ (gZ.c (p:=p) t (Fin.rev j)))
end bY.Topology.aA.bV
end
noncomputable section
namespace bY.Topology.aA.bV
open Complex
open au
lemma adt {p n:ℕ} (gh:1≤p∨1≤n) {x y:(bt p n).aJ} (c8 :aP.kw ((bt p n).bj (cN gh)) x y) :Relation.EqvGen (g7 p n) (aR (aT p n) x)
   (aR (aT p n) y):=by
 obtain ⟨_,h,t⟩:=c8;rcases (uD gh _).1 h with ⟨i,rfl | rfl⟩ | ⟨i,rfl | rfl⟩ | ⟨j,rfl | rfl⟩
 ·exact rM i t
 ·convert Relation.EqvGen.symm _ _ (rM i (σ t)) using 2<;>(try simp)<;>rfl
 ·exact rN i t
 ·convert Relation.EqvGen.symm _ _ (rN i (σ t)) using 2<;>(try simp)<;>rfl
 ·exact qC j t
 ·convert Relation.EqvGen.symm _ _ (qC j (σ t)) using 2<;>(try simp)<;>rfl
lemma abb {p n:ℕ} (hp:1≤p) {x y:(bJ p n).aJ} (c8 :aP.kw ((bJ p n).bj (c6 hp)) x y) :Relation.EqvGen (gZ p n) (aR (aW p n) x) (aR
    (aW p n) y):=by
 obtain ⟨_,h,t⟩:=c8;rcases (sY hp _).1 h with ⟨i,rfl | rfl⟩ | ⟨j,rfl | rfl⟩
 ·exact ps i t
 ·exact Relation.EqvGen.symm _ _
     (ps i t)
 ·exact pt j t
 ·convert Relation.EqvGen.symm _ _ (pt j (σ t)) using 2<;>(try simp)<;>rfl
lemma acp {p n:ℕ} (gh:1≤p∨1≤n) {x y:cm} (c8:g7 p n x y) :Relation.EqvGen (aP.kw ((bt p n).bj (cN gh))) ((aR (aT p n)).symm x) ((aR
    (aT p n)).symm y):=by
 cases c8 with
 | a t i=>erw [←tn i t,←tp i t,ano,ano];exact .rel _ _ (.awN _ (mg gh i) t)
 | b t i=>erw [←tq i t,←tr i t,ano,ano];exact .rel _ _ (.awN _ (mh gh i) t)
 | c t i=>have hs:=lP (p:=p) i.rev t;have ht:=lQ (p:=p) i.rev t;rw [Fin.rev_rev] at hs ht;erw [hs,ht,ano,ano];exact .symm _ _ (.rel _ _ (.awN _ (lW gh i.rev) t))
lemma aaw {p n:ℕ} (hp:1≤p) {x y:cm} (c8:gZ p n x y) :Relation.EqvGen (aP.kw ((bJ p n).bj (c6 hp))) ((aR (aW p n)).symm x) ((aR
    (aW p n)).symm y):=by
 cases c8 with
 | a t i=>erw [←pN i t,←pr i t,ano,ano];exact .rel _ _ (.awN _ (kV hp i) t)
 | c t i=>have hs:=kX (p:=p) i.rev t;have ht:=kY (p:=p) i.rev t;rw [Fin.rev_rev] at hs ht;erw [hs,ht,ano,ano];exact .symm _ _ (.rel _ _ (.awN _ (kW hp i.rev) t))
def wc {p n:ℕ} (gh:1≤p∨1≤n) :(bt p n).aX (cN gh) ≃ₜ Quot (g7 p n):=
 pM
  (aR (aT p n))
  (fun _ _ c8↦adt gh c8)
  (fun _ _ c8↦acp gh c8)
def uE {p n:ℕ} (hp:1≤p) :(bJ p n).aX (c6 hp) ≃ₜ Quot (gZ p n):=
 pM
  (aR (aW p n))
  (fun _ _ c8↦abb hp c8)
  (fun _ _ c8↦aaw hp c8)
end bY.Topology.aA.bV
end
noncomputable section
namespace bY
namespace Topology
namespace aA
namespace au
namespace ad
def mapEquiv {α β:Type*} (e:α ≃ β):ad α ≃ ad β where
 toFun
  | .awP a=>.awP (e a)
  | .awQ a=>.awQ (e a)
 invFun
  | .awP b=>.awP (e.symm b)
  | .awQ b=>.awQ (e.symm b)
 left_inv:=by intro d;cases d<;>simp
 right_inv:=by intro d;cases d<;>simp
@[simp]
lemma apI {α β:Type*} (e:α ≃ β) (a:α) :mapEquiv e (.awP a)=.awP (e a):=rfl
@[simp]
lemma apJ {α β:Type*} (e:α ≃ β) (a:α) :mapEquiv e (.awQ a)=.awQ (e a):=rfl
@[simp]
lemma afV {α β:Type*} (e:α ≃ β) (d:ad α) :
  mapEquiv e d.flip=(mapEquiv e d).flip:=by cases d<;>rfl
end ad
def acq (K:au):Setoid K.gQ where
 r:=K.aa8
 iseqv:={
  refl:=fun _↦Or.inl rfl
  symm:=by
   intro d e h;rcases h with rfl | h
   ·exact Or.inl rfl
   ·right;rw [h,K.inv_involutive]
  trans:=by
   intro d e f hde hef;rcases hde with rfl | hde
   ·exact hef
   ·rcases hef with rfl | hef
    ·exact Or.inr hde
    ·left;rw [hef,hde,K.inv_involutive]}
abbrev tt (K:au):=Quotient K.acq
def jo (K:au) (d:K.gQ):K.tt:=Quotient.mk K.acq d
@[simp]
lemma asO (K:au) (d e:K.gQ) :K.jo d=K.jo e↔K.aa8 d e:=@Quotient.eq _ K.acq d e
@[simp]
lemma atK (K:au) (d:K.gQ) :
  K.jo (K.inv d)=K.jo d:=by exact @auE _ K.acq _ _ (Or.inr (K.inv_involutive d).symm)
instance asP (K:au):Fintype K.tt:=Fintype.ofFinite _
def fC (K:au) (e:K.tt):K.gQ:=Quotient.out e
@[simp]
lemma kc (K:au) (e:K.tt) :K.jo (K.fC e)=e:=Quotient.out_eq e
def jc (K:au) :ad K.tt→K.gQ
 | .awP e=>K.fC e
 | .awQ e=>K.inv (K.fC e)
@[simp]
lemma ajf (K:au) (d:ad K.tt) :
  K.jc d.flip=K.inv (K.jc d):=by cases d<;>simp [jc,ad.flip,K.inv_involutive]
lemma ae1 (K:au) :
  Function.Surjective K.jc:=by
 intro d
 have auI :
   K.aa8 (K.fC (K.jo d)) d:=@Quotient.mk_out _ K.acq d
 rcases auI with h | h
 ·exact ⟨.awP (K.jo d),by simpa only [jc] using h.symm⟩
 ·exact ⟨.awQ (K.jo d),by simpa only [jc] using h.symm⟩
lemma afW (K:au) (hinv:∀ d,K.inv d≠d) :
  Function.Injective K.jc:=by
 intro d e hde;cases d with
 | awP d=>
   cases e with
   | awP e=>
     congr 1
     calc
      d=K.jo (K.fC d):=(K.kc d).symm
      _=K.jo (K.fC e):=aw9 K.jo hde
      _=e:=K.kc e
   | awQ e=>
     have atT:d=e:=by
      calc
       d=K.jo (K.fC d):=(K.kc d).symm
       _=K.jo (K.inv (K.fC e)):=aw9 K.jo hde
       _=e:=by simp
     subst e;apply False.elim;apply hinv (K.fC d);simpa only [jc] using hde.symm
 | awQ d=>
   cases e with
   | awP e=>
     have atT:d=e:=by
      calc
       d=K.jo (K.inv (K.fC d)):=by simp
       _=K.jo (K.fC e):=aw9 K.jo hde
       _=e:=K.kc e
     subst e;apply False.elim;apply hinv (K.fC d);simpa only [jc] using hde
   | awQ e=>
     congr 1
     calc
      d=K.jo (K.fC d):=(K.kc d).symm
      _=K.jo (K.fC e):=aw9 K.jo (K.inv.injective hde)
      _=e:=K.kc e
def qD (K:au) (hinv:∀ d,K.inv d≠d) :ad K.tt ≃ K.gQ:=
 Equiv.ofBijective K.jc
  ⟨K.afW hinv,K.ae1⟩
@[simp]
lemma ahf (K:au) (hinv:∀ d,K.inv d≠d) (d:K.gQ) :(K.qD hinv).symm (K.inv d) =
   ((K.qD hinv).symm d).flip:=by apply (K.qD hinv).injective;rw [Equiv.apply_symm_apply];change _=K.jc (((K.qD hinv).symm d).flip);rw [K.ajf];exact (aw9 K.inv ((K.qD hinv).apply_symm_apply d)).symm
def akE (K:au):ℕ:=Fintype.card K.tt
def tu (K:au) (hinv:∀ d,K.inv d≠d) :K.gQ ≃ ad (Fin K.akE):=
 (K.qD hinv).symm.trans
  (ad.mapEquiv (Fintype.equivFin K.tt))
@[simp]
lemma aqB (K:au) (hinv:∀ d,K.inv d≠d) (d:K.gQ) :K.tu hinv (K.inv d) =
   (K.tu hinv d).flip:=by simp only [tu,Equiv.trans_apply,ahf];exact ad.afV _ _
def ae2 (K:au) (hinv:∀ d,K.inv d≠d) (f:K.aV) :List (ad (Fin K.akE)):=(K.awt f).map (K.tu hinv)
@[simp]
lemma apv (K:au) (hinv:∀ d,K.inv d≠d) (f:K.aV) :
  (K.ae2 hinv f).length=K.ck f:=by simp [ae2,ck]
end au
end aA
end Topology
end bY
end
noncomputable section
namespace bY
namespace Topology
namespace aA
open scoped BigOperators
structure aa where
 cb:ℕ
 eG:List (List (au.ad (Fin cb)))
namespace aa
open au
abbrev awF (P:aa):=Fin P.cb
abbrev gQ (P:aa):=ad P.awF
abbrev aV (P:aa):=Fin P.eG.length
def awt (P:aa) (f:P.aV):List P.gQ:=P.eG.get f
def ai {α:Type*}:ad α→α
 | .awP e=>e
 | .awQ e=>e
@[simp]
lemma xE {α:Type*} (d:ad α) :
  ai d.flip=ai d:=by cases d<;>rfl
def a8 {α:Type*} (aws:List (ad α)) :List (ad α):=aws.reverse.map ad.flip
@[simp]
lemma ae3 {α:Type*} (aws:List (ad α)) :
  (a8 aws).length=aws.length:=by simp [a8]
@[simp]
lemma ahV {α:Type*} (aws:List (ad α)) :
  a8 (a8 aws)=aws:=by simp [a8,anp]
@[simp]
lemma ye {α:Type*} (awS awR:List (ad α)) :
  a8 (awS++awR)=a8 awR++a8 awS:=by simp [a8]
lemma nA {α:Type*} {awS awR:List (ad α)} (h:awS.IsRotated awR) :(a8 awS).IsRotated (a8 awR):=h.reverse.map ad.flip
@[simp]
lemma apw {α:Type*} (awS awR:List (ad α)) :(a8 awS).IsRotated (a8 awR) ↔ awS.IsRotated awR:=⟨fun h↦by simpa using nA h,nA⟩
@[simp]
lemma ew {α:Type*} (aws:List (ad α)) :
  (a8 aws).map ai=(aws.map ai).reverse:=by simp [a8,anp]
structure aY (α β:Type*) where
 bz:α ≃ β
 reverse:α→Bool
namespace aY
def bk {α β:Type*} (e:aY α β):ad α→ad β
 | .awP a=>
   if e.reverse a then
    .awQ (e.bz a)
   else
    .awP (e.bz a)
 | .awQ a=>
   if e.reverse a then
    .awP (e.bz a)
   else
    .awQ (e.bz a)
def refl (α:Type*):aY α α where
 bz:=Equiv.refl α
 reverse:=fun _↦false
def symm {α β:Type*} (e:aY α β):aY β α where
 bz:=e.bz.symm
 reverse:=fun b↦e.reverse (e.bz.symm b)
def trans {α β γ:Type*}
  (e:aY α β) (f:aY β γ):aY α γ where
 bz:=e.bz.trans f.bz
 reverse:=fun a↦Bool.xor (e.reverse a) (f.reverse (e.bz a))
def ofEquiv {α β:Type*} (e:α ≃ β):aY α β where
 bz:=e
 reverse:=fun _↦false
@[simp]
lemma atU {α:Type*} (d:ad α) :
  (refl α).bk d=d:=by cases d<;>rfl
@[simp]
lemma alh {α β:Type*} (e:aY α β) (d:ad α) :
  e.symm.bk (e.bk d)=d:=by cases d<;>simp [bk,symm]<;>split_ifs<;>simp_all
@[simp]
lemma ali {α β:Type*} (e:aY α β) (d:ad β) :
  e.bk (e.symm.bk d)=d:=by cases d<;>simp [bk,symm]<;>split_ifs<;>simp_all
def alj {α β:Type*} (e:aY α β) :
  ad α ≃ ad β where
 toFun:=e.bk
 invFun:=e.symm.bk
 left_inv:=e.alh
 right_inv:=e.ali
@[simp]
lemma as9 {α β:Type*} (e:aY α β) (d:ad α) :e.alj d=e.bk d:=rfl
@[simp]
lemma yf {α β:Type*} (e:aY α β) (d:ad α) :
  ai (e.bk d)=e.bz (ai d):=by cases d<;>simp [bk]<;>split<;>rfl
@[simp]
lemma acr {α β:Type*} (e:aY α β) (d:ad α) :
  e.bk d.flip=(e.bk d).flip:=by cases d<;>simp [bk,ad.flip]<;>split<;>rfl
@[simp]
lemma atL {α β γ:Type*} (e:aY α β) (f:aY β γ) (d:ad α) :
  (e.trans f).bk d=f.bk (e.bk d):=by cases d<;>simp [bk,trans]<;>split_ifs<;>simp_all
@[simp]
lemma ata {α β:Type*} (e:α ≃ β) (d:ad α) :
  (ofEquiv e).bk d=ad.mapEquiv e d:=by cases d<;>rfl
@[simp]
lemma xa {α β:Type*} (e:α ≃ β) (l:List (ad α)) :
  l.map (ofEquiv e).bk=l.map (ad.mapEquiv e):=by simp [List.map_inj_left]
lemma wd {α:Type*} (l:List (ad α)) :
  l.map (refl α).bk=l:=by simp [List.map_id'']
lemma ahg {α β:Type*} (e:aY α β) (l:List (ad α)) :
  (l.map e.bk).map e.symm.bk=l:=by simp [anp]
lemma al4 {α β γ:Type*} (e:aY α β) (f:aY β γ) (l:List (ad α)) :
  l.map (e.trans f).bk=(l.map e.bk).map f.bk:=by simp [anp]
@[simp]
lemma zK {α β:Type*} (e:aY α β) (aws:List (ad α)) :a8 (aws.map e.bk) =
   (a8 aws).map e.bk:=by simp [a8,anp]
end aY
@[simp]
lemma adW {α β:Type*} (e:α ≃ β) (d:ad α) :
  ai (ad.mapEquiv e d)=e (ai d):=by cases d<;>rfl
@[simp]
lemma mapEquiv_refl {α:Type*} (d:ad α) :
  ad.mapEquiv (Equiv.refl α) d=d:=by cases d<;>rfl
@[simp]
lemma mapEquiv_trans {α β γ:Type*} (e:α ≃ β) (f:β ≃ γ) (d:ad α) :ad.mapEquiv (e.trans f) d =
   ad.mapEquiv f (ad.mapEquiv e d):=by cases d<;>rfl
@[simp]
lemma mapEquiv_symm_apply {α β:Type*} (e:α ≃ β) (d:ad α) :
  ad.mapEquiv e.symm (ad.mapEquiv e d)=d:=by cases d<;>simp [ad.mapEquiv]
@[simp]
lemma apK {α β:Type*} (e:α ≃ β) (aws:List (ad α)) :a8 (aws.map (ad.mapEquiv e)) =
   (a8 aws).map (ad.mapEquiv e):=by simp [a8,anp]
structure dd (P:aa) where
 awz:P.aV
 an:Bool
deriving DecidableEq,Fintype
namespace dd
def awP {P:aa} (f:P.aV):P.dd:=⟨f,false⟩
def awQ {P:aa} (f:P.aV):P.dd:=⟨f,true⟩
def flip {P:aa} (f:P.dd) :P.dd:=⟨f.awz,!f.an⟩
@[simp]
lemma auJ {P:aa} (f:P.aV) :(awP f).awz=f:=rfl
@[simp]
lemma auK {P:aa} (f:P.aV) :(awQ f).awz=f:=rfl
@[simp]
lemma asd {P:aa} (f:P.dd) :f.flip.awz=f.awz:=rfl
@[simp]
lemma auL {P:aa} (f:P.aV) :(awP f).flip=awQ f:=rfl
@[simp]
lemma auM {P:aa} (f:P.aV) :(awQ f).flip=awP f:=rfl
@[simp]
lemma flip_flip {P:aa} (f:P.dd) :
  f.flip.flip=f:=by cases f; simp [flip]
end dd
def b2 (P:aa) (f:P.dd):List P.gQ:=if f.an then a8 (P.awt f.awz) else P.awt f.awz
@[simp]
lemma ajR (P:aa) (f:P.aV) :P.b2 (.awP f)=P.awt f:=rfl
@[simp]
lemma ajS (P:aa) (f:P.aV) :P.b2 (.awQ f)=a8 (P.awt f):=rfl
@[simp]
lemma ajg (P:aa) (f:P.dd) :
  P.b2 f.flip=a8 (P.b2 f):=by rcases f with ⟨_,_ | _⟩<;>simp [dd.flip,b2]
@[simp]
lemma mv (P:aa) (f:P.dd) :
  (P.b2 f).length=(P.awt f.awz).length:=by rcases f with ⟨_,_ | _⟩<;>simp [b2]
def bl (P:aa) (f:P.aV) (e:P.awF):ℕ:=((P.awt f).map ai).count e
lemma ki (P:aa) (f:P.dd) (e:P.awF) :((P.b2 f).map ai).count e =
   P.bl f.awz e:=by rcases f with ⟨_,_ | _⟩<;>simp [b2,bl]
def cI (P:aa) (e:P.awF):ℕ:=∑ f:P.aV,P.bl f e
def cW (P:aa) (e:P.awF):Prop:=P.cI e=1
def af (P:aa):Prop:=
 Nonempty P.aV ∧
  (∀ f,P.awt f≠[]) ∧
  (∀ f g,(P.awt f).IsRotated (P.awt g)→f=g) ∧
  ∀ e,P.cI e=1∨P.cI e=2
def kZ (P:aa) (f g:P.aV):Prop:=
 ∃ e:P.awF,
  e∈(P.awt f).map ai∧e∈(P.awt g).map ai
def IsConnected (P:aa):Prop:=Nonempty P.aV∧∀ f g,Relation.ReflTransGen P.kZ f g
abbrev mI:aa where
 cb:=0
 eG:=[[]]
abbrev bM:aa where
 cb:=1
 eG:=[[.awP 0],[.awQ 0]]
lemma ahh (f:mI.aV) :
  mI.awt f=[]:=by simp [awt]
lemma z2 :¬ mI.af:=fun h↦h.2.1 ⟨0,by simp⟩ (ahh _)
@[simp]
lemma anj :bM.awt 0=[.awP 0]:=rfl
@[simp]
lemma an6 :bM.awt 1=[.awQ 0]:=rfl
lemma z3 (f:bM.aV) :
  bM.awt f≠[]:=by fin_cases f<;>simp
lemma zf (f g:bM.aV) (h:(bM.awt f).IsRotated (bM.awt g)) :
  f=g:=by fin_cases f<;>fin_cases g<;>simp_all
@[simp]
lemma aax (e:bM.awF) :
  bM.cI e=2:=by fin_cases e;decide
lemma dk :bM.af:=
 ⟨⟨0,by simp⟩,z3,
  zf,fun _↦by simp⟩
structure air (P Q:aa) where
 bz:P.awF ≃ Q.awF
 aH:P.aV ≃ Q.aV
 a4 :
  ∀ f,((P.awt f).map (ad.mapEquiv bz)).IsRotated
   (Q.awt (aH f))
namespace air
end air
structure av (P Q:aa) where
 bv:aY P.awF Q.awF
 aH:P.aV ≃ Q.aV
 a4 :
  ∀ f,((P.awt f).map bv.bk).IsRotated
   (Q.awt (aH f))
namespace av
abbrev bz {P Q:aa} (e:av P Q) :P.awF ≃ Q.awF:=e.bv.bz
def refl (P:aa):av P P where
 bv:=aY.refl P.awF
 aH:=Equiv.refl P.aV
 a4 f:=by simp [aY.wd]; rfl
def symm {P Q:aa} (e:av P Q) :
  av Q P where
 bv:=e.bv.symm
 aH:=e.aH.symm
 a4 f:=by simpa [anp] using (e.a4 (e.aH.symm f)).symm.map e.bv.symm.bk
def oS {P Q:aa} (e:av P Q) :
  P.dd ≃ Q.dd where
 toFun f:=⟨e.aH f.awz,f.an⟩
 invFun f:=⟨e.aH.symm f.awz,f.an⟩
 left_inv _:=by simp
 right_inv _:=by simp
@[simp]
lemma aqC {P Q:aa} (e:av P Q) (f:P.dd) :(e.oS f).awz=e.aH f.awz:=rfl
@[simp]
lemma an7 {P Q:aa} (e:av P Q) (f:P.dd) :(e.oS f).an=f.an:=rfl
@[simp]
lemma aq2 {P Q:aa} (e:av P Q) (f:P.aV) :e.oS (.awP f)=.awP (e.aH f):=rfl
@[simp]
lemma aq3 {P Q:aa} (e:av P Q) (f:P.aV) :e.oS (.awQ f)=.awQ (e.aH f):=rfl
@[simp]
lemma aqD {P Q:aa} (e:av P Q) (f:P.dd) :e.oS f.flip=(e.oS f).flip:=rfl
lemma jz {P Q:aa} (e:av P Q) (f:P.aV) (a:P.awF) :P.bl f a = Q.bl (e.aH f) (e.bz a):=
 (au3 _ _ e.bz.injective a).symm.trans
  (by simpa [bl,anp] using
   ((e.a4 f).map ai).perm.count_eq (e.bz a))
lemma pu {P Q:aa} (e:av P Q) (a:P.awF) :P.cI a=Q.cI (e.bz a):=avs e.aH _ _ fun f↦e.jz f a
lemma fV {P Q:aa} (e:av P Q) (f:P.aV) :
  (P.awt f).length=(Q.awt (e.aH f)).length:=by simpa using (e.a4 f).perm.length_eq
lemma akF {P Q:aa} (e:av P Q) {f g:P.aV} (h:(P.awt f).IsRotated (P.awt g)) :(Q.awt (e.aH f)).IsRotated (Q.awt (e.aH g)):=
 (e.a4 f).symm.trans
  ((h.map e.bv.bk).trans (e.a4 g))
lemma ao0 {P Q:aa} (e:av P Q) (f g:P.aV) :(P.awt f).IsRotated (P.awt g) ↔ (Q.awt (e.aH f)).IsRotated (Q.awt (e.aH g)):=⟨e.akF,fun h↦by simpa [symm] using e.symm.akF h⟩
lemma se {P Q:aa} (e:av P Q) {f g:P.aV} (h:P.kZ f g) :
  Q.kZ (e.aH f) (e.aH g):=by have k x:=((e.a4 x).map ai).perm.subset;let ⟨a,hf,hg⟩:=h;exact ⟨e.bz a,k f (by simpa using hf),k g (by simpa using hg)⟩
lemma jJ {P Q:aa} (e:av P Q) (a:P.awF) :
  P.cW a↔Q.cW (e.bz a):=by simp [cW,e.pu]
lemma bg {P Q:aa}
  (e:av P Q) (h:P.af):Q.af:=by
 refine ⟨e.aH.nonempty_congr.mp h.1,fun q hq↦h.2.1 (e.aH.symm q) ?_,
  fun q r vN↦e.aH.symm.injective (h.2.2.1 _ _ ((e.ao0 _ _).mpr
  (by simpa using vN))),fun b↦by simpa [e.pu] using h.2.2.2 (e.bz.symm b)⟩
 simpa [hq] using e.fV (e.aH.symm q)
lemma isConnected {P Q:aa} (e:av P Q) (h:P.IsConnected):Q.IsConnected:=
 ⟨e.aH.nonempty_congr.mp h.1,fun q r↦by
  simpa [Function.onFun] using (h.2 (e.aH.symm q) (e.aH.symm r)).lift e.aH
   fun _ _↦e.se⟩
end av
def z4 (P:aa):Prop:=Nonempty (av mI P)
lemma z4.alk {P:aa} (h:P.z4) :¬ P.af:=fun hv↦h.elim fun e↦z2 (e.symm.bg hv)
namespace av
end av
end aa
end aA
end Topology
end bY
end
noncomputable section
namespace bY.Topology.aA
open au
namespace aa
lemma tv {awF:Type} (aws:List (ad awF)) :
  aws.map ai=aws.map ad.jy:=by
 induction aws with
 | nil=>rfl
 | cons d aws ih=>cases d<;>simp [ai,ad.jy,ih]
abbrev bI {awF:Type} [Fintype awF]
  (aws:List (ad awF)):aa where
 cb:=Fintype.card awF
 eG:=[aws.map (ad.mapEquiv (Fintype.equivFin awF))]
lemma ae4 {awF:Type} [Fintype awF] (aws:List (ad awF)) :(bI aws).awt 0 =
   aws.map (ad.mapEquiv (Fintype.equivFin awF)):=by rfl
lemma k0 {awF:Type} [Fintype awF] (aws:List (ad awF)) (f:(bI aws).aV) :
  f=0:=by
 apply aq8;have hf:=f.isLt
 change f.val <
  [aws.map (ad.mapEquiv (Fintype.equivFin awF))].length at hf
 simp only [av3,List.length_nil,Nat.zero_add] at hf;change f.val=0;omega
lemma pS {awF:Type} [Fintype awF] (aws:List (ad awF)) (f:(bI aws).aV) :(bI aws).awt f =
   aws.map (ad.mapEquiv (Fintype.equivFin awF)):=by rw [k0 aws f];exact ae4 aws
def mV {awF:Type} [Fintype awF] (aws:List (ad awF)) :
  awF ≃ (bI aws).awF:=by change awF ≃ Fin (Fintype.card awF);exact Fintype.equivFin awF
lemma acs {awF:Type} [Fintype awF]
  [DecidableEq awF] (aws:List (ad awF)) (e:awF) :
  (bI aws).cI
    (mV aws e) =
   (aws.map ai).count e:=by
 classical
 simp only [cI,bI,bl,
  mV,id_eq,awt,apN,av3,
  List.length_nil,Nat.reduceAdd,Fin.val_eq_zero,List.getElem_cons_zero,
  av4,anp,adW,Finset.sum_const,
  Finset.card_univ,Fintype.card_fin,zero_add,smul_eq_mul,one_mul]
 have auN :
   aws.map (fun x=>Fintype.equivFin awF (ai x)) =
    (aws.map ai).map (Fintype.equivFin awF):=by simp only [av4,anp]
 rw [auN]
 exact au3 (aws.map ai)
  (Fintype.equivFin awF) (Fintype.equivFin awF).injective e
lemma u6 {awF:Type} [Fintype awF]
  [DecidableEq awF] (aws:List (ad awF))
  (eT:aws≠[])
  (afX :
   ∀ e:awF,
    (aws.map ai).count e=1 ∨
     (aws.map ai).count e=2) :
  (bI aws).af:=by
 classical
 refine ⟨⟨0,by simp [bI]⟩,?_,?_,?_⟩
 ·intro f
  rw [pS]
  intro atq
  apply eT
  have pD:=aw9 List.length atq
  simpa using pD
 ·intro f g _h
  rw [k0 aws f,
   k0 aws g]
 ·intro a
  let e:=(mV aws).symm a
  have ha:a=mV aws e:=by
   exact ((mV aws).apply_symm_apply a).symm
  rw [ha,acs]
  exact afX e
end aa
namespace bV
def fW:bV→aa
 | .awO=>aa.bM
 | .nk p n=>aa.bI (aT p n)
 | .ka p n=>aa.bI (aW p n)
@[simp]
lemma aog :fW .awO = aa.bM:=rfl
@[simp]
lemma amA (p n:ℕ) :fW (.nk p n) = aa.bI (aT p n):=rfl
@[simp]
lemma alU (p n:ℕ) :fW (.ka p n) = aa.bI (aW p n):=rfl
lemma en (N:bV) (hN:N.ix) :
  N.fW.af:=by
 cases N with
 | awO=>exact aa.dk
 | nk p n=>
   apply aa.u6
   ·exact um hN
   ·intro e;have asQ:=fo p n e;rw [au.ic] at asQ;rw [aa.tv];cases e<;>simp_all
 | ka p n=>
   apply aa.u6
   ·exact sc hN
   ·intro e;have asQ:=fU p n e;rw [au.ic] at asQ;rw [aa.tv];cases e<;>simp_all
end bV
end bY.Topology.aA
end
noncomputable section
namespace bY
namespace Topology
namespace aA
namespace aa
open scoped BigOperators
open au
abbrev ar (P:aa):=Σ f:P.aV,Fin (P.awt f).length
instance agB (P:aa) :Fintype P.ar:=inferInstance
namespace ar
def aL {P:aa} (o:P.ar):P.gQ:=(P.awt o.1).get o.2
def awY {P:aa} (o:P.ar):P.awF:=ai o.aL
@[simp]
lemma abJ (P:aa) (f:P.aV) (i:Fin (P.awt f).length) :
  (show P.ar from ⟨f,i⟩).aL=(P.awt f).get i:=rfl
@[simp]
lemma auZ (P:aa) (f:P.aV) (i:Fin (P.awt f).length) :
  (show P.ar from ⟨f,i⟩).awY =
   ai ((P.awt f).get i):=rfl
end ar
def ba (P:aa) (o:P.ar) :
  aP.w9 P.aV fun f=>(P.awt f).length:=⟨o.1,o.2⟩
@[simp]
lemma ar2 (P:aa) (o:P.ar) :(P.ba o).awz=o.1:=rfl
@[simp]
lemma arw (P:aa) (o:P.ar) :(P.ba o).index=o.2:=rfl
def tw (P:aa) (e:P.awF) :
  Finset P.ar:=by
 classical
 exact Finset.univ.filter fun o=>o.awY=e
@[simp]
lemma akR (P:aa) (e:P.awF)
  (o:P.ar) :
  o∈P.tw e↔o.awY=e:=by simp [tw]
def yg
  (P:aa) (f:P.aV) (e:P.awF):ℕ:=by
 classical
 exact ((Finset.univ:Finset (Fin (P.awt f).length)).filter
  fun i=>ai ((P.awt f).get i)=e).card
lemma u7 (P:aa) (f:P.aV) (e:P.awF) :
  P.yg f e=P.bl f e:=by unfold yg bl;simpa [List.ofFn_comp'] using avq e (List.Vector.ofFn fun i=>ai ((P.awt f).get i))
lemma we (P:aa) (e:P.awF) :
  P.cI e=(P.tw e).card:=by simp only [cI,←u7,yg,←Finset.card_sigma];congr 1;ext;simp [ar.awY,ar.aL]
@[simp]
lemma ajT (P:aa) (e:P.awF) :(P.tw e).card=P.cI e:=(P.we e).symm
lemma qE {P:aa} {o p:P.ar} (hop:o≠p) (iK:p.awY=o.awY) :
  ¬P.cW o.awY:=by
 intro h;have:=(Finset.one_lt_card (s:=P.tw o.awY)).2 ⟨o,by simp,p,by simpa using iK,hop⟩
 simp_all [cW]
lemma act {P:aa} (x d:P.gQ) :
  x=d∨x=d.flip↔ai x=ai d:=by cases x<;>cases d<;>simp [ai,ad.flip]
structure aC (P:aa) where
 aww:P.ar
 awv:P.ar
 cC:aww≠awv
 cK:¬P.cW aww.awY
 dc:¬P.cW awv.awY
 awy:aP.eD
 awC :
  match awy with
  | .same=>awv.aL=aww.aL
  | .awK=>awv.aL=aww.aL.flip
namespace af
lemma wI {P:aa} (h:P.af) {e:P.awF} (he:¬P.cW e) :P.cI e=2:=(h.2.2.2 e).resolve_left he
lemma nB
  {P:aa} (h:P.af)
  (aww:P.ar)
  (mQ:¬P.cW aww.awY) :
  ∃! awv:P.ar,
   aww≠awv∧awv.awY=aww.awY:=by
 obtain ⟨o₁,o₂,eT,hs⟩:=Finset.card_eq_two.1 ((P.ajT _).trans (h.wI mQ))
 have hc o:o.awY=aww.awY↔o=o₁∨o=o₂:=by rw [←P.akR,hs]; simp
 rcases (hc aww).1 rfl with rfl | rfl
 ·exact ⟨o₂,⟨eT,(hc _).2 (.inr rfl)⟩,fun t ht=>((hc t).1 ht.2).resolve_left (avC ht.1)⟩
 ·exact ⟨o₁,⟨eT.symm,(hc _).2 (.inl rfl)⟩,fun t ht=>((hc t).1 ht.2).resolve_right (avC ht.1)⟩
lemma u8 {P:aa} (h:P.af) (aww:P.ar) (mQ:¬P.cW aww.awY) :
  ∃ al:P.aC,al.aww=aww:=by obtain ⟨t,⟨eT,he⟩,-⟩:=h.nB aww mQ;rcases (act t.aL aww.aL).2 he with h | h;exacts [⟨⟨_,t,eT,mQ,he▸mQ,.same,h⟩,rfl⟩,⟨⟨_,t,eT,mQ,he▸mQ,.awK,h⟩,rfl⟩]
end af
namespace aC
def ao {P:aa} (al:P.aC) :
  aP.br P.aV fun f=>(P.awt f).length where
 aww:=P.ba al.aww
 awv:=P.ba al.awv
 awy:=al.awy
@[simp]
lemma nw {P:aa} (al:P.aC) :al.ao.aww=P.ba al.aww:=rfl
@[simp]
lemma nx {P:aa} (al:P.aC) :al.ao.awv=P.ba al.awv:=rfl
@[simp]
lemma ahe {P:aa} (al:P.aC) :al.ao.awy=al.awy:=rfl
end aC
def bj (P:aa) (_valid:P.af) :
  Set (aP.br P.aV fun f=>(P.awt f).length):=Set.range aC.ao
@[simp]
lemma ds {P:aa} (awA:P.af) (al:P.aC) :al.ao∈P.bj awA:=⟨al,rfl⟩
abbrev aJ (P:aa):Type:=aP.kb P.aV fun f=>(P.awt f).length
abbrev bo (P:aa) (awA:P.af) :Setoid P.aJ:=aP.setoid (P.bj awA)
abbrev aX (P:aa) (awA:P.af):Type:=aP.aav (P.bj awA)
def cX (P:aa) (awA:P.af) :P.aJ→P.aX awA:=aP.mk (P.bj awA)
lemma mW (P:aa) (awA:P.af) :Continuous (P.cX awA):=aP.continuous_mk (P.bj awA)
lemma mX {P:aa} (awA:P.af) (al:P.aC) (t:I) :P.cX awA (al.ao.aww.ca t) = P.cX awA (al.ao.awv.ca (al.ao.parameter t)):=
 aP.aiJ al.ao
  (ds awA al) t
structure fd
  (P Q:aa) (aj:P.af)
  (aF:Q.af) where
 agC:P.aJ→Q.aX aF
 acu:Q.aJ→P.aX aj
 abc:Continuous agC
 z5:Continuous acu
 aay :
  ∀ x y,P.bo aj x y→agC x=agC y
 yh :
  ∀ x y,Q.bo aF x y→acu x=acu y
 acv :
  ∀ x,Quotient.lift acu yh (agC x)=P.cX aj x
 abd :
  ∀ y,Quotient.lift agC aay (acu y)=Q.cX aF y
namespace fd
def toQuotient {P Q:aa} {aj:P.af} {aF:Q.af} (data:fd P Q aj aF) :P.aX aj→Q.aX aF:=Quotient.lift data.agC data.aay
def aiK {P Q:aa} {aj:P.af} {aF:Q.af} (data:fd P Q aj aF) :Q.aX aF→P.aX aj:=Quotient.lift data.acu data.yh
@[simp]
lemma aqE {P Q:aa} {aj:P.af} {aF:Q.af} (data:fd P Q aj aF) (x:P.aJ) :data.toQuotient (P.cX aj x)=data.agC x:=rfl
@[simp]
lemma aqn {P Q:aa} {aj:P.af} {aF:Q.af} (data:fd P Q aj aF) (y:Q.aJ) :data.aiK (Q.cX aF y)=data.acu y:=rfl
lemma ajh {P Q:aa} {aj:P.af} {aF:Q.af} (data:fd P Q aj aF) :Continuous data.toQuotient:=data.abc.quotient_lift data.aay
lemma aiL {P Q:aa} {aj:P.af} {aF:Q.af} (data:fd P Q aj aF) :Continuous data.aiK:=data.z5.quotient_lift data.yh
def homeomorph {P Q:aa} {aj:P.af} {aF:Q.af} (data:fd P Q aj aF) :
  P.aX aj≃ₜQ.aX aF where
 toFun:=data.toQuotient
 invFun:=data.aiK
 left_inv:=Quotient.ind data.acv
 right_inv:=Quotient.ind data.abd
 continuous_toFun:=data.ajh
 continuous_invFun:=data.aiL
end fd
def b3 (P Q:aa) (aj:P.af) (aF:Q.af):Prop:=Nonempty (P.aX aj≃ₜQ.aX aF)
lemma fd.cH {P Q:aa} {aj:P.af} {aF:Q.af} (data:fd P Q aj aF) :b3 P Q aj aF:=⟨data.homeomorph⟩
end aa
end aA
end Topology
end bY
end
noncomputable section
namespace bY.Topology.aA
open Complex
namespace ag
def yi (n k:ℕ):Circle:=Circle.exp (2*Real.pi*k / n)
def iy {n m:ℕ} (h:n=m) (k:ℕ) :
  ag n≃ₜag m:=by
 subst m
 exact
  {toFun:=fun z=>⟨(yi n k:ℂ)*z.val,by simpa [avz] using z.2⟩
   invFun:=fun z=>⟨((yi n k)⁻¹:Circle)*z.val,by simpa [avz] using z.2⟩
   left_inv:=fun z=>ag.ext (by simp)
   right_inv:=fun z=>ag.ext (by simp)
   continuous_toFun:=axa.2 (by fun_prop)
   continuous_invFun:=axa.2 (by fun_prop)}
@[simp]
lemma ao1 {n m:ℕ} (h:n=m) (k:ℕ) (z:ag n) :(iy h k z).val=(yi n k:ℂ)*z.val:=by subst m; rfl
def aml {n:ℕ} (hn:0 < n) (k:ℕ) (i:Fin n):Fin n:=⟨(i.val+k) % n,avk _ hn⟩
@[simp]
lemma ank {n:ℕ} (hn:0 < n) (k:ℕ) (i:Fin n) :(aml hn k i).val=(i.val+k) % n:=rfl
lemma aji {n:ℕ} (hn:0 < n) (k:ℕ) (i:Fin n) (t:I) :iy (Eq.refl n) k (awG i t) =
   awG (aml hn k i) t:=by refine ag.ext (aw9 Subtype.val (?_:yi n k*Circle.exp _=_));rw [yi,←avD,apT];refine ⟨((i.val+k) / n:ℕ),?_⟩;have:=aw9 (Nat.cast:ℕ→ℝ) (Nat.mod_add_div (i.val+k) n);push_cast at this;simp only [cl,ank,Int.cast_natCast];field_simp;linarith
lemma fD {n m:ℕ} (h:n=m) (hm:0 < m) (k:ℕ) (i:Fin n) (t:I) :iy h k (awG i t) = awG
    (⟨(i.val+k) % m,avk _ hm⟩:Fin m) t:=by subst m;exact aji hm k i t
end ag
namespace aa.av
open au
variable {P Q:aa}
def kd (e:av P Q) (f:P.aV):ℕ:=Classical.choose (e.a4 f).symm
lemma aiM (e:av P Q) (f:P.aV) :(Q.awt (e.aH f)).rotate (e.kd f) = (P.awt f).map e.bv.bk:=aix (e.a4 f).symm
def oX (e:av P Q) (aF:Q.af) (f:P.aV) (i:Fin (P.awt f).length) :
  Fin (Q.awt (e.aH f)).length:=by exact ⟨(i.val+e.kd f) % (Q.awt (e.aH f)).length,avk _ (at1 (aF.2.1 _))⟩
@[simp]
lemma atM (e:av P Q) (aF:Q.af) (f:P.aV) (i:Fin (P.awt f).length) :(e.oX aF f i).val = (i.val+e.kd f) % (Q.awt (e.aH f)).length:=rfl
lemma t4 (e:av P Q) (aF:Q.af) (f:P.aV) (i:Fin (P.awt f).length) :(Q.awt (e.aH f)).get (e.oX aF f i) =
   e.bv.bk ((P.awt f).get i):=by have h:=aw9 (·[i.val]?) (e.aiM f);rw [avw (e.fV f▸i.isLt)] at h;simp [i.isLt] at h;exact Option.some_inj.1 ((auD _).symm.trans h)
def eV (e:av P Q) (f:P.aV) :ag (P.awt f).length ≃ₜ ag (Q.awt (e.aH f)).length:=ag.iy (e.fV f) (e.kd f)
def bw (e:av P Q) :P.aJ≃ₜQ.aJ:=
 (avb e.aH.bijective
   (fun f=>(e.eV f).isHomeomorph)).homeomorph
  (Sigma.map e.aH fun f=>e.eV f)
@[simp]
lemma zL (e:av P Q) (x:P.aJ) :(e.bw x).1=e.aH x.1:=rfl
@[simp]
lemma ahW (e:av P Q) (x:P.aJ) :(e.bw x).2=e.eV x.1 x.2:=rfl
lemma alm (e:av P Q) (aF:Q.af) (f:P.aV) (i:Fin (P.awt f).length) (t:I) :e.bw ⟨f,ag.awG i t⟩ = ⟨e.aH f,ag.awG (e.oX aF f i) t⟩:=avA rfl (axh (ag.fD (e.fV f) (at1 (aF.2.1 _)) _ i t))
def dV (e:av P Q) (aF:Q.af) :P.ar→Q.ar
 | ⟨f,i⟩=>⟨e.aH f,e.oX aF f i⟩
@[simp]
lemma al5 (e:av P Q) (aF:Q.af) (o:P.ar) :(e.dV aF o).1=e.aH o.1:=rfl
@[simp]
lemma aq4 (e:av P Q) (aF:Q.af) (o:P.ar) :(e.dV aF o).2.val = (o.2.val+e.kd o.1) % (Q.awt (e.aH o.1)).length:=rfl
lemma ky (e:av P Q) (aF:Q.af) (o:P.ar) :(e.dV aF o).aL = e.bv.bk o.aL:=e.t4 aF o.1 o.2
lemma mw (e:av P Q) (aF:Q.af) :
  Function.Injective (e.dV aF):=by rintro ⟨f,i⟩ ⟨g,j⟩ h;obtain rfl:f=g:=e.aH.injective (aw9 Sigma.fst h);have:=au9 _ (aw9 Fin.val (eq_of_heq (Sigma.ext_iff.mp h).2):i.val+e.kd f ≡ _ [MOD (Q.awt (e.aH f)).length]);rw [Nat.ModEq,←e.fV f,apP i.isLt,apP j.isLt] at this;exact avA rfl (axh (aq8 this))
@[simp]
lemma p8 (e:av P Q) (aF:Q.af) (o:P.ar) :(e.dV aF o).awY=e.bz o.awY:=(aw9 ai (e.ky aF o)).trans (aY.yf _ _)
def lw (e:av P Q) (aF:Q.af) (al:P.aC) :
  Q.aC where
 aww:=e.dV aF al.aww
 awv:=e.dV aF al.awv
 cC:=(e.mw aF).ne al.cC
 cK:=by simpa [←e.jJ] using al.cK
 dc:=by simpa [←e.jJ] using al.dc
 awy:=al.awy
 awC:=by obtain ⟨_,_,_,_,_,_ | _,h⟩:=al<;>simp_all [e.ky,aY.acr]
@[simp]
lemma ajU (e:av P Q) (aF:Q.af) (al:P.aC) :(e.lw aF al).awy=al.awy:=rfl
@[simp]
lemma al6 (e:av P Q) (aF:Q.af) (al:P.aC) :(e.lw aF al).aww = e.dV aF al.aww:=rfl
@[simp]
lemma al7 (e:av P Q) (aF:Q.af) (al:P.aC) :(e.lw aF al).awv = e.dV aF al.awv:=rfl
lemma fr (e:av P Q) (aF:Q.af) (o:P.ar) (t:I) :e.bw ((P.ba o).ca t) = (Q.ba (e.dV aF o)).ca t:=e.alm aF o.1 o.2 t
def yj (e:av P Q) :P.ar ≃ Q.ar:=Equiv.sigmaCongr e.aH fun f=>(Fin.castOrderIso (e.fV f)).toEquiv
def cF (e:av P Q) (aF:Q.af) :P.ar ≃ Q.ar:=
 Equiv.ofBijective (e.dV aF)
  ((atk _).mpr ⟨e.mw aF,Fintype.card_congr e.yj⟩)
@[simp]
lemma ajj (e:av P Q) (aF:Q.af) (o:P.ar) :e.cF aF o=e.dV aF o:=rfl
@[simp]
lemma fu (e:av P Q) (aF:Q.af) (o:Q.ar) :e.dV aF ((e.cF aF).symm o)=o:=(e.cF aF).apply_symm_apply o
lemma gF (e:av P Q) (aF:Q.af) (o:Q.ar) (t:I) :e.bw.symm ((Q.ba o).ca t) =
   (P.ba ((e.cF aF).symm o)).ca t:=by rw [Homeomorph.symm_apply_eq,fr _ aF,fu]
lemma agD (e:av P Q) (aF:Q.af) (o:Q.ar) :e.bv.bk ((e.cF aF).symm o).aL =
   o.aL:=by rw [←e.ky aF,fu]
lemma lx (e:av P Q) (aF:Q.af) (o:Q.ar) :
  e.bz ((e.cF aF).symm o).awY=o.awY:=by rw [←e.p8 aF,fu]
def k1 (e:av P Q) (aF:Q.af) (al:Q.aC) :
  P.aC where
 aww:=(e.cF aF).symm al.aww
 awv:=(e.cF aF).symm al.awv
 cC:=(e.cF aF).symm.injective.ne al.cC
 cK:=by simpa [e.jJ,e.lx] using al.cK
 dc:=by simpa [e.jJ,e.lx] using al.dc
 awy:=al.awy
 awC:=by obtain ⟨_,_,_,_,_,_ | _,h⟩:=al<;>apply e.bv.alj.injective<;>simp_all [e.agD,aY.acr]
@[simp]
lemma aiN (e:av P Q) (aF:Q.af) (al:Q.aC) :(e.k1 aF al).awy=al.awy:=rfl
lemma mC (e:av P Q) (aF:Q.af) (al:P.aC) (t:I) :e.bw (al.ao.aww.ca t) = ((e.lw aF al).ao.aww.ca t):=e.fr aF al.aww t
lemma mD (e:av P Q) (aF:Q.af) (al:P.aC) (t:I) :e.bw (al.ao.awv.ca t) = ((e.lw aF al).ao.awv.ca t):=e.fr aF al.awv t
lemma xT (e:av P Q) (aF:Q.af) (al:P.aC) (t:I) :e.bw (al.ao.awv.ca (al.ao.parameter t)) = (e.lw aF al).ao.awv.ca ((e.lw aF al).ao.parameter t):=e.mD aF al _
lemma ju (e:av P Q) (_validP:P.af) (aF:Q.af) (al:P.aC) (t:I) :Q.bo aF (e.bw (al.ao.aww.ca t)) (e.bw (al.ao.awv.ca
     (al.ao.parameter t))):=by rw [mC _ aF,xT];exact aP.gy _ (ds aF _) t
lemma nC (e:av P Q) (aj:P.af) (aF:Q.af) {x y:P.aJ} (c8:P.bo aj x y) :
  Q.bo aF (e.bw x) (e.bw y):=((Relation.EqvGen.is_equivalence _).comap e.bw).eqvGen_iff.1 (Relation.EqvGen.mono (r:=aP.kw _) (fun _ _ ⟨_,h,t⟩=>by obtain ⟨p,rfl⟩:=h; exact e.ju aj aF p t) _ _ c8)
lemma k2 (e:av P Q) (aF:Q.af) (al:Q.aC) (t:I) :e.bw.symm (al.ao.aww.ca t) = ((e.k1 aF al).ao.aww.ca t):=e.gF aF al.aww t
lemma k3 (e:av P Q) (aF:Q.af) (al:Q.aC) (t:I) :e.bw.symm (al.ao.awv.ca t) = ((e.k1 aF al).ao.awv.ca t):=e.gF aF al.awv t
lemma u9 (e:av P Q) (aF:Q.af) (al:Q.aC) (t:I) :e.bw.symm (al.ao.awv.ca (al.ao.parameter t)) = (e.k1 aF al).ao.awv.ca ((e.k1 aF al).ao.parameter t):=e.k3 aF al _
lemma hK (e:av P Q) (aj:P.af) (aF:Q.af) (al:Q.aC) (t:I) :P.bo aj (e.bw.symm (al.ao.aww.ca t)) (e.bw.symm (al.ao.awv.ca
     (al.ao.parameter t))):=by rw [k2 _ aF,u9];exact aP.gy _ (ds aj _) t
lemma k4 (e:av P Q) (aj:P.af) (aF:Q.af) {x y:Q.aJ} (c8:Q.bo aF x y) :P.bo aj (e.bw.symm x)
   (e.bw.symm y):=((Relation.EqvGen.is_equivalence _).comap e.bw.symm).eqvGen_iff.1 (Relation.EqvGen.mono (r:=aP.kw _) (fun _ _ ⟨_,h,t⟩=>by obtain ⟨p,rfl⟩:=h; exact e.hK aj aF p t) _ _ c8)
lemma ly (e:av P Q) (aj:P.af) (aF:Q.af) (x y:P.aJ) :P.bo aj x y ↔
   Q.bo aF (e.bw x) (e.bw y):=⟨e.nC aj aF,fun h=>by simpa using e.k4 aj aF h⟩
def nD (e:av P Q) (aj:P.af) (aF:Q.af) :P.aX aj≃ₜQ.aX aF:=
 aP.sa e.bw
  (e.ly aj aF)
lemma cH (e:av P Q) (aj:P.af) (aF:Q.af) :P.b3 Q aj aF:=⟨e.nD aj aF⟩
end aa.av
end bY.Topology.aA
end
noncomputable section
namespace bY
namespace Topology
namespace aA
open Complex
open scoped ComplexConjugate
namespace ag
def zg (n:ℕ):ag n≃ₜag n where
 toFun z:=⟨conj z.val,by
  simpa only [asG,awa,sub_zero,Complex.norm_conj] using z.property⟩
 invFun z:=⟨conj z.val,by
  simpa only [asG,awa,sub_zero,Complex.norm_conj] using z.property⟩
 left_inv z:=by apply ag.ext;exact Complex.conj_conj z.val
 right_inv z:=by apply ag.ext;exact Complex.conj_conj z.val
 continuous_toFun:=axa.2 (avg.comp ag.continuous_val)
 continuous_invFun:=axa.2 (avg.comp ag.continuous_val)
@[simp]
lemma arx (n:ℕ) (z:ag n) :(zg n z).val=conj z.val:=rfl
lemma aaz (t:I) :conj ((awG (0:Fin 1) (σ t):ag 1).val) =
   (awG (0:Fin 1) t:ag 1).val:=by
 change conj (Circle.exp (cl (0:Fin 1) (σ t)):ℂ) =
  (Circle.exp (cl (0:Fin 1) t):ℂ)
 rw [←awf,←avU];apply aw9 (fun z:Circle↦(z:ℂ))
 apply apT.mpr;refine ⟨-1,?_⟩;simp only [cl,Fin.val_zero,Nat.cast_one,div_one,Int.cast_neg,Int.cast_one,neg_mul,one_mul,avB];ring
instance (n:ℕ):CompactSpace (ag n):=(jb n).symm.compactSpace
end ag
end aA
end Topology
end bY
end
noncomputable section
namespace bY
namespace Topology
namespace aA
open Complex
open scoped ComplexConjugate
namespace ag
lemma ao2 {n:ℕ} (z:ag n):Complex.normSq z.val≤1:=by rw [aq6];exact pow_le_one₀ (axg _) (by simpa using z.property)
def gj {n:ℕ} (z:ag n):ℝ:=Real.sqrt (1 - Complex.normSq z.val)
lemma zM {n:ℕ} (z:ag n) :0≤gj z:=avI _
@[simp]
lemma akS {n:ℕ} (z:ag n) :gj z ^ 2=1 - Complex.normSq z.val:=avP (sub_nonneg.mpr (ao2 z))
lemma vO {n:ℕ} :
  Continuous (gj:ag n→ℝ):=by unfold gj; fun_prop
def fX (z:ag 1) :EuclideanSpace ℝ (Fin 3):=!₂[z.val.re,z.val.im,gj z]
def fY (z:ag 1) :EuclideanSpace ℝ (Fin 3):=!₂[(conj z.val).re,(conj z.val).im,-gj z]
lemma wJ (z:ag 1) :
  ‖fX z‖=1:=by rw [EuclideanSpace.norm_eq,Real.sqrt_eq_one];simp [fX,avF,asi];ring
lemma wK (z:ag 1) :
  ‖fY z‖=1:=by rw [EuclideanSpace.norm_eq,Real.sqrt_eq_one];simp [fY,avF,asi];ring
lemma abe:Continuous fX:=by have atr:=vO (n:=1);unfold fX;fun_prop
lemma abf:Continuous fY:=by have atr:=vO (n:=1);unfold fY;fun_prop
def i3:C(ag 1,d9) where
 toFun z:=⟨fX z,by
  rw [avG];simpa only [dist_eq_norm,sub_zero] using wJ z⟩
 continuous_toFun:=abe.subtype_mk fun z↦by
  rw [avG];simpa only [dist_eq_norm,sub_zero] using wJ z
def i4:C(ag 1,d9) where
 toFun z:=⟨fY z,by
  rw [avG];simpa only [dist_eq_norm,sub_zero] using wK z⟩
 continuous_toFun:=abf.subtype_mk fun z↦by
  rw [avG];simpa only [dist_eq_norm,sub_zero] using wK z
@[simp]
lemma an8 (t:I) :
  gj (awG (0:Fin 1) t)=0:=by simp [gj,aq6,mem_sphere_zero_iff_norm.mp (anc (0:Fin 1) t)]
lemma lR (t:I) :i3 (awG (0:Fin 1) t) =
   i4 (awG (0:Fin 1) (σ t)):=by apply abN;show fX _=fY _;unfold fX fY;rw [aaz];ext i;fin_cases i<;>simp
lemma r5 (t:I) :i4 (awG (0:Fin 1) t) =
   i3 (awG (0:Fin 1) (σ t)):=by
 simpa only [au8] using
  (lR (σ t)).symm
end ag
namespace au
lemma vS (eJ:awO.ar) :
  eJ=ou∨eJ=ov:=by rcases eJ with ⟨_ | _,i⟩<;>obtain rfl:=au7 (i:Fin 1);exacts [.inl rfl,.inr rfl]
lemma oY (ao :aP.br awO.aV awO.ck) :ao∈awO.bj cR ↔ ao=eU.ao ∨
    ao=gC eU.ao:=by
 refine ⟨?_,by
  rintro (rfl | rfl);exacts [lu,dP _ lu]⟩
 rintro ⟨⟨s,t,eT,-,-,d,hc⟩,rfl⟩
 rcases vS s with rfl | rfl<;>
  rcases vS t with rfl | rfl<;>cases d<;>
  first | exact (eT rfl).elim | exact .inl rfl | exact .inr rfl | simp at hc
def iL:C(awO.aJ,d9) where
 toFun
  | ⟨false,z⟩=>ag.i3 z
  | ⟨true,z⟩=>ag.i4 z
 continuous_toFun:=by
  apply axf;intro awz;cases awz
  ·exact ag.i3.continuous
  ·exact ag.i4.continuous
@[simp]
lemma ase (z:ag 1) :iL ⟨false,z⟩=ag.i3 z:=rfl
@[simp]
lemma asJ (z:ag 1) :iL ⟨true,z⟩=ag.i4 z:=rfl
lemma z6 (t:I) :iL (eU.ao.aww.ca t) = iL (eU.ao.awv.ca (eU.ao.parameter t)):=ag.lR t
lemma xb (t:I) :iL ((gC eU.ao).aww.ca t) = iL ((gC eU.ao).awv.ca ((gC eU.ao).parameter t)):=ag.r5 t
lemma aeg {x y:awO.aJ} (c8 :aP.kw (awO.bj cR) x y) :
  iL x=iL y:=by obtain ⟨_,h,t⟩:=c8;rcases (oY _).1 h with rfl | rfl;exacts [z6 t,xb t]
end au
end aA
end Topology
end bY
end
noncomputable section
namespace bY
namespace Topology
namespace aA
open Complex
open scoped ComplexConjugate
namespace ag
lemma agE:Function.Injective i3:=fun z w h=>ag.ext (ate
 (by simpa [i3,fX] using aw9 (·.val 0) h)
 (by simpa [i3,fX] using aw9 (·.val 1) h))
lemma agF:Function.Injective i4:=fun z w h=>ag.ext (ate
 (by simpa [i4,fY] using aw9 (·.val 0) h)
 (by simpa [i4,fY] using aw9 (·.val 1) h))
lemma xc {n:ℕ} (z:ag n) (hz:gj z=0) :
  z.val∈Metric.sphere 0 1:=by rw [mem_sphere_zero_iff_norm];have alV:=akS z;norm_num [hz,aq6] at alV;nlinarith [axg z.val]
def ow (x:d9):ag 1:=
 ⟨Complex.mk (x.val 0) (x.val 1),by
  rw [asG,awa,sub_zero]
  have agG:=mem_sphere_zero_iff_norm.mp x.property
  have alV:=aw9 (fun r:ℝ↦r ^ 2) agG
  rw [EuclideanSpace.real_norm_sq_eq] at alV
  have atV:x.val 0 ^ 2+x.val 1 ^ 2+x.val 2 ^ 2=1:=by
   simp [avF] at alV
   nlinarith
  rw [←sq_le_sq₀ (axg _) (by norm_num)]
  rw [Complex.sq_norm,Complex.normSq_mk]
  nlinarith [sq_nonneg (x.val 2)]⟩
@[simp]
lemma asf (x:d9) :(ow x).val.re=x.val 0:=rfl
@[simp]
lemma asg (x:d9) :(ow x).val.im=x.val 1:=rfl
@[simp]
lemma amB (x:d9) :
  gj (ow x)=|x.val 2|:=by have h:=mem_sphere_zero_iff_norm.mp x.property;rw [EuclideanSpace.norm_eq,Real.sqrt_eq_one] at h;simp [avF] at h;rw [gj,←Real.sqrt_sq_eq_abs];congr 1;simp [asi];nlinarith
@[simp]
lemma am1 {n:ℕ} (z:ag n) :
  gj (zg n z)=gj z:=by simp [gj,Complex.normSq_conj]
lemma ab3 (x:d9) (hx:0≤x.val 2) :
  i3 (ow x)=x:=abN (by ext i; fin_cases i<;>simp [i3,fX,abs_of_nonneg hx])
lemma yk (x:d9) (hx:x.val 2≤0) :
  i4 (zg 1 (ow x))=x:=abN (by ext i; fin_cases i<;>simp [i4,fY,abs_of_nonpos hx])
end ag
namespace au
lemma va {x y:awO.aJ} (c8:awO.bo cR x y) :
  iL x=iL y:=by
 induction c8 with
 | rel _ _ h=>exact aeg h
 | _=>simp_all
def lg :
  C(awO.aX cR,d9) where
 toFun:=Quotient.lift iL fun _ _ c8↦va c8
 continuous_toFun:=iL.continuous.quotient_lift fun _ _ c8↦va c8
@[simp]
lemma an9 (x:awO.aJ) :lg (awO.cX cR x)=iL x:=rfl
lemma kU (z w:ag 1) (wL:ag.i3 z=ag.i4 w) :awO.bo cR
   ⟨false,z⟩ ⟨true,w⟩:=by
 open ag in
 have H (i):=aw9 (fun x:d9↦x.val i) wL
 have h0:=H 0;have h1:=H 1;have h2:=H 2;simp [i3,i4,fX,fY] at h0 h1 h2
 obtain ⟨i,t,rfl⟩:=u3 (n:=1) (by decide) z
  (xc z (by
   nlinarith [zM z,zM w]))
 obtain rfl:=au7 i
 obtain rfl:w=awG 0 (σ t):=ext (by
  rw [←aaz,au8];exact ate (by simp [h0]) (by simp [h1]))
 exact aP.gy _ lu t
lemma z7 {x y:awO.aJ} (c8:iL x=iL y) :
  awO.bo cR x y:=by
 rcases x with ⟨_ | _,z⟩<;>rcases y with ⟨_ | _,w⟩
 ·exact ag.agE c8▸.refl _
 ·exact kU z w c8
 ·exact .symm _ _ (kU w z c8.symm)
 ·exact ag.agF c8▸.refl _
lemma ae5:Function.Injective lg:=by rintro ⟨x⟩ ⟨y⟩ h;exact auE (z7 h)
lemma aeh:Function.Surjective lg:=by
 intro x;rcases le_total 0 (x.val 2) with hx | hx
 ·exact ⟨awO.cX _ ⟨false,ag.ow x⟩,
   ag.ab3 x hx⟩
 ·exact ⟨awO.cX _ ⟨true,ag.zg 1 (ag.ow x)⟩,
   ag.yk x hx⟩
lemma ae6:Function.Bijective lg:=⟨ae5,aeh⟩
def sP :awO.aX cR ≃ d9:=Equiv.ofBijective lg ae6
@[simp]
lemma ala (q:awO.aX cR) :sP q=lg q:=rfl
def lX :awO.aX cR≃ₜd9:=
 Continuous.homeoOfEquivCompactToT2
  (f:=sP) lg.continuous
@[simp]
lemma ajk (q:awO.aX cR) :lX q=lg q:=rfl
@[simp]
lemma ahi (x:awO.aJ) :lX (awO.cX cR x) = iL x:=rfl
end au
end aA
end Topology
end bY
end
noncomputable section
namespace bY.Topology.aA
open au
namespace aa
variable {awF:Type} [Fintype awF]
lemma j2 (aws:List (ad awF)) (f:(bI aws).aV) :
  ((bI aws).awt f).length=aws.length:=by simp [pS]
def aaA (aws:List (ad awF)) :
  (bI aws).aV ≃ PUnit where
 toFun:=fun _↦PUnit.unit
 invFun:=fun _↦0
 left_inv:=fun f↦(k0 aws f).symm
 right_inv:=by intro f;cases f;rfl
def p9 (aws:List (ad awF)) (f:(bI aws).aV) :ag ((bI aws).awt f).length ≃ₜ ag aws.length:=ag.iy (j2 aws f) 0
def cf (aws:List (ad awF)) :(bI aws).aJ ≃ₜ (bf awF aws).aJ:=
 (@avb _ _ _ _ (fun _=>inferInstance) (fun _=>inferInstance) _
   (aaA aws).bijective _
   (fun f=>(p9 aws f).isHomeomorph)).homeomorph
  (Sigma.map (aaA aws)
   fun f=>p9 aws f)
@[simp]
lemma aln (aws:List (ad awF)) (x:(bI aws).aJ) :(cf aws x).1=PUnit.unit:=rfl
@[simp]
lemma alo (aws:List (ad awF)) (x:(bI aws).aJ) :(cf aws x).2 = p9 aws x.1 x.2:=rfl
def ey (aws:List (ad awF)) :(bI aws).ar → (bf awF aws).ar
 | ⟨f,i⟩=>⟨PUnit.unit,Fin.cast (j2 aws f) i⟩
@[simp]
lemma anl (aws:List (ad awF)) (o:(bI aws).ar) :(ey aws o).1=PUnit.unit:=rfl
@[simp]
lemma al8 (aws:List (ad awF)) (o:(bI aws).ar) :(ey aws o).2.val=o.2.val:=rfl
lemma js (aws:List (ad awF)) (o:(bI aws).ar) (t:I) :cf aws (((bI aws).ba o).ca t) = ((bf awF aws).ba
    (ey aws o)).ca t:=avA rfl (axh ((ag.fD _ (by simpa [j2] using o.2.pos) 0 o.2 t).trans (aw9 (ag.awG · t) (aq8 (apP (by simpa [j2] using o.2.2))))))
lemma n8 (aws:List (ad awF)) (o:(bI aws).ar) :ad.mapEquiv (Fintype.equivFin awF) ((bf awF aws).ep (ey aws o)) =
   o.aL:=by simp [ar.aL,pS];rfl
def aei
  (aws:List (ad awF)) :
  (bf awF aws).ar →
   (bI aws).ar
 | ⟨f,i⟩=>
   ⟨0,Fin.cast
    (j2 aws 0).symm
    (by
     cases f;exact i)⟩
def ef
  (aws:List (ad awF)) :
  (bI aws).ar ≃
   (bf awF aws).ar where
 toFun:=ey aws
 invFun:=aei aws
 left_inv:=by
  rintro ⟨f,i⟩;have hf:f=0:=k0 aws f;subst f;apply avA
  ·rfl
  ·apply axh;apply aq8;rfl
 right_inv:=by
  rintro ⟨f,i⟩;cases f;apply avA
  ·rfl
  ·apply axh;apply aq8;rfl
@[simp]
lemma al9 (aws:List (ad awF)) (o:(bI aws).ar) :ef aws o = ey aws o:=rfl
@[simp]
lemma sg (aws:List (ad awF)) (o:(bf awF aws).ar) :ey aws ((ef aws).symm o)=o:=(ef aws).apply_symm_apply o
lemma rO (aws:List (ad awF)) (o:(bf awF aws).ar) :ad.mapEquiv (Fintype.equivFin awF) ((bf awF aws).ep o) = (aa.ar.aL
    ((ef aws).symm o)):=by rw [←n8,sg]
lemma af.vb {P:aa} (_valid:P.af) (aww awv:P.ar) (eT:aww≠awv) (iK:awv.awY=aww.awY) :¬P.cW aww.awY:=qE eT iK
def jA
  (aws:List (ad awF))
  (al:(bI aws).aC) :
  (bf awF aws).aC:=by
 let K:=bf awF aws;let aww:=ey aws al.aww;let awv:=ey aws al.awv;have eT:aww≠awv:=(ef aws).injective.ne al.cC
 have b5 :
   match al.awy with
   | .same=>K.ep awv=K.ep aww
   | .awK=>K.ep awv=K.inv (K.ep aww):=by have hp:=al.awC;have h1:=n8 aws al.awv;have h2:=n8 aws al.aww;cases h:al.awy<;>simp only [h] at hp ⊢<;>apply (ad.mapEquiv (Fintype.equivFin awF)).injective;exacts [h1.trans (hp.trans h2.symm),h1.trans (hp.trans ((aw9 ad.flip h2.symm).trans (ad.afV _ _).symm))]
 have qF :
   ¬K.iY (K.ep aww):=
  au.mB
   eT (Or.inl rfl) (by cases h:al.awy<;>simp only [h] at b5<;>[left; right]<;>exact b5)
 exact
  {aww:=aww
   awv:=awv
   cC:=eT
   cK:=qF
   dc:=by cases h:al.awy<;>simp only [h] at b5<;>rw [b5]<;>[exact qF; exact (K.aau _).not.mpr qF]
   awy:=al.awy
   awC:=b5}
def iQ
  (aws:List (ad awF))
  (awA:(bI aws).af)
  (al:(bf awF aws).aC) :
  (bI aws).aC:=by
 let aww:=(ef aws).symm al.aww;let awv:=(ef aws).symm al.awv
 have eT:aww≠awv:=
  (ef aws).symm.injective.ne
   al.cC
 have b5 :
   match al.awy with
   | .same=>awv.aL=aww.aL
   | .awK=>awv.aL=aww.aL.flip:=by have hp:=al.awC;have h1:=rO aws al.awv;have h2:=rO aws al.aww;cases h:al.awy<;>simp only [h] at hp ⊢;exacts [h1.symm.trans ((aw9 _ hp).trans h2),h1.symm.trans ((aw9 _ hp).trans ((ad.afV _ _).trans (aw9 ad.flip h2)))]
 have iK:awv.awY=aww.awY:=by cases h:al.awy<;>simp only [h] at b5<;>simp [ar.awY,b5,xE]
 have qF :
   ¬(bI aws).cW aww.awY:=awA.vb aww awv eT iK
 exact
  {aww:=aww
   awv:=awv
   cC:=eT
   cK:=qF
   dc:=iK▸qF
   awy:=al.awy
   awC:=b5}
@[simp]
lemma anm
  (aws:List (ad awF))
  (al:(bI aws).aC) :
  (jA aws al).aww =
   ey aws al.aww:=rfl
@[simp]
lemma ann
  (aws:List (ad awF))
  (al:(bI aws).aC) :
  (jA aws al).awv =
   ey aws al.awv:=rfl
@[simp]
lemma amm
  (aws:List (ad awF))
  (al:(bI aws).aC) :
  (jA aws al).awy=al.awy:=rfl
@[simp]
lemma amC
  (aws:List (ad awF))
  (awA:(bI aws).af)
  (al:(bf awF aws).aC) :
  (iQ aws awA al).aww =
   (ef aws).symm al.aww:=rfl
@[simp]
lemma amD
  (aws:List (ad awF))
  (awA:(bI aws).af)
  (al:(bf awF aws).aC) :
  (iQ aws awA al).awv =
   (ef aws).symm al.awv:=rfl
@[simp]
lemma alW
  (aws:List (ad awF))
  (awA:(bI aws).af)
  (al:(bf awF aws).aC) :
  (iQ aws awA al).awy =
   al.awy:=rfl
lemma sI
  (aws:List (ad awF))
  (al:(bI aws).aC) (t:I) :
  cf aws
    (al.ao.aww.ca t) =
   (jA aws al).ao.aww.ca t:=js aws al.aww t
lemma sJ
  (aws:List (ad awF))
  (al:(bI aws).aC) (t:I) :
  cf aws
    (al.ao.awv.ca t) =
   (jA aws al).ao.awv.ca t:=js aws al.awv t
lemma rp
  (aws:List (ad awF))
  (al:(bI aws).aC) (t:I) :
  cf aws
    (al.ao.awv.ca
     (al.ao.parameter t)) =
   (jA aws al).ao.awv.ca
    ((jA aws al).ao.parameter t):=sJ aws al _
lemma t5 (aws:List (ad awF)) (_validFinite:(bI aws).af) (kM :(bf awF aws).c0) (al:(bI aws).aC) (t:I) :(bf awF aws).bo kM (cf aws (al.ao.aww.ca t)) (cf aws (al.ao.awv.ca
     (al.ao.parameter t))):=by rw [sI,rp];exact aP.gy _ (au.ds kM _) t
lemma z8 (aws:List (ad awF)) (fk:(bI aws).af) (kM :(bf awF aws).c0) {x y:(bI aws).aJ} (c8 :(bI aws).bo fk x y) :(bf awF aws).bo kM (cf aws x)
   (cf aws y):=((Relation.EqvGen.is_equivalence _).comap (cf aws)).eqvGen_iff.1 (Relation.EqvGen.mono (r:=aP.kw _) (fun _ _ ⟨_,h,t⟩=>by obtain ⟨p,rfl⟩:=h; exact t5 aws fk kM p t) _ _ c8)
lemma k5 (aws:List (ad awF)) (o:(bf awF aws).ar) (t:I) :(cf aws).symm (((bf awF aws).ba o).ca t) = ((bI aws).ba
    ((ef aws).symm o)).ca t:=by rw [Homeomorph.symm_apply_eq,js,sg]
lemma qT
  (aws:List (ad awF))
  (fk:(bI aws).af)
  (al:(bf awF aws).aC)
  (t:I) :
  (cf aws).symm
    (al.ao.aww.ca t) =
   (iQ aws fk al).ao.aww.ca t:=k5 aws al.aww t
lemma qU
  (aws:List (ad awF))
  (fk:(bI aws).af)
  (al:(bf awF aws).aC)
  (t:I) :
  (cf aws).symm
    (al.ao.awv.ca t) =
   (iQ aws fk al).ao.awv.ca t:=k5 aws al.awv t
lemma pT
  (aws:List (ad awF))
  (fk:(bI aws).af)
  (al:(bf awF aws).aC)
  (t:I) :
  (cf aws).symm
    (al.ao.awv.ca
     (al.ao.parameter t)) =
   (iQ aws fk al).ao.awv.ca
    ((iQ aws fk al).ao.parameter t):=qU aws fk al _
lemma r6 (aws:List (ad awF)) (fk:(bI aws).af) (_validTyped :(bf awF aws).c0) (al:(bf awF aws).aC) (t:I) :(bI aws).bo fk ((cf aws).symm (al.ao.aww.ca t)) ((cf aws).symm (al.ao.awv.ca
     (al.ao.parameter t))):=by rw [qT _ fk,pT];exact aP.gy _ (ds fk _) t
lemma wM (aws:List (ad awF)) (fk:(bI aws).af) (kM :(bf awF aws).c0) {x y:(bf awF aws).aJ} (c8 :(bf awF aws).bo kM x y) :(bI aws).bo fk ((cf aws).symm x)
   ((cf aws).symm y):=((Relation.EqvGen.is_equivalence _).comap (cf aws).symm).eqvGen_iff.1 (Relation.EqvGen.mono (r:=aP.kw _) (fun _ _ ⟨_,h,t⟩=>by obtain ⟨p,rfl⟩:=h; exact r6 aws fk kM p t) _ _ c8)
lemma xd (aws:List (ad awF)) (fk:(bI aws).af) (kM :(bf awF aws).c0) (x y:(bI aws).aJ) :(bI aws).bo fk x y ↔ (bf awF aws).bo kM (cf aws x)
    (cf aws y):=⟨z8 aws fk kM,fun h=>by simpa using wM aws fk kM h⟩
def q8 (aws:List (ad awF)) (fk:(bI aws).af) (kM :(bf awF aws).c0) :(bI aws).aX fk ≃ₜ (bf awF aws).aX kM:=
 aP.sa (cf aws)
  (xd aws fk kM)
end aa
namespace bV
def wg {p n:ℕ} (gh:1≤p∨1≤n) :(fW (.nk p n)).aX (en (.nk p n) gh) ≃ₜ Quot (g7 p n):=
 (aa.q8 (aT p n) (en (.nk p n) gh) (cN gh)).trans
  (wc gh)
def uF {p n:ℕ} (hp:1≤p) :(fW (.ka p n)).aX (en (.ka p n) hp) ≃ₜ Quot (gZ p n):=
 (aa.q8 (aW p n) (en (.ka p n) hp) (c6 hp)).trans
  (uE hp)
end bV
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
def pv:bM.aV ≃ Bool where
 toFun f:=if f=0 then false else true
 invFun b:=if b then 1 else 0
 left_inv f:=by fin_cases f<;>rfl
 right_inv b:=by cases b<;>rfl
@[simp]
lemma apL:pv 0=false:=rfl
@[simp]
lemma aqo:pv 1=true:=rfl
def yl (f:bM.aV) :ag (bM.awt f).length ≃ₜ ag (au.awO.ck
    (pv f)) where
 toFun z:=⟨z.val,z.property⟩
 invFun z:=⟨z.val,z.property⟩
 left_inv _:=rfl
 right_inv _:=rfl
 continuous_toFun:=axa.2 ag.continuous_val
 continuous_invFun:=axa.2 ag.continuous_val
def du :bM.aJ ≃ₜ au.awO.aJ:=
 (@avb _ _ _ _ (fun _=>inferInstance) (fun _=>inferInstance) _
   pv.bijective _
   (fun f=>(yl f).isHomeomorph)).homeomorph
  (Sigma.map pv fun f=>yl f)
@[simp]
lemma aoh (z:ag 1) :du ⟨(0:bM.aV),z⟩ = ⟨false,z⟩:=rfl
@[simp]
lemma aoO (z:ag 1) :du ⟨(1:bM.aV),z⟩ = ⟨true,z⟩:=rfl
@[simp]
lemma ama (z:ag 1) :du.symm ⟨false,z⟩ = ⟨(0:bM.aV),z⟩:=(Homeomorph.symm_apply_eq _).2 rfl
@[simp]
lemma amn (z:ag 1) :du.symm ⟨true,z⟩ = ⟨(1:bM.aV),z⟩:=(Homeomorph.symm_apply_eq _).2 rfl
def i0:bM.ar:=⟨0,⟨0,by simp [bM,awt]⟩⟩
def i1:bM.ar:=⟨1,⟨0,by simp [bM,awt]⟩⟩
@[simp]
lemma amo :i0.aL=.awP 0:=rfl
@[simp]
lemma amp :i1.aL=.awQ 0:=rfl
lemma sQ (eJ:bM.ar) :eJ=i0 ∨
   eJ=i1:=by
 rcases eJ with ⟨f,_ | _,h⟩
 ·fin_cases f<;>[left; right]<;>rfl
 ·fin_cases f<;>simp [bM,awt] at h
lemma lT (e:bM.awF) :
  ¬bM.cW e:=by simp [cW,aax]
def nX:bM.aC where
 aww:=i0
 awv:=i1
 cC:=by simp [i0,i1]<;>decide
 cK:=lT _
 dc:=lT _
 awy:=.awK
 awC:=by simp [au.ad.flip]
def kN:bM.aC where
 aww:=i1
 awv:=i0
 cC:=by simp [i0,i1]<;>decide
 cK:=lT _
 dc:=lT _
 awy:=.awK
 awC:=by simp [au.ad.flip]
lemma adu :nX.ao ∈ bM.bj dk:=ds _ _
lemma ym :kN.ao ∈ bM.bj dk:=ds _ _
lemma uG (ao :aP.br bM.aV
    fun f=>(bM.awt f).length) :
  ao ∈ bM.bj dk ↔ ao=nX.ao ∨
    ao=kN.ao:=by refine ⟨?_,by rintro (rfl | rfl)<;>exact ds _ _⟩;rintro ⟨⟨s,t,eT,-,-,_ | _,h⟩,rfl⟩<;>rcases sQ s with rfl | rfl<;>rcases sQ t with rfl | rfl<;>first | exact (eT rfl).elim | exact .inl rfl | exact .inr rfl | simp at h
lemma sZ (t:I) :du (nX.ao.aww.ca t) = au.eU.ao.aww.ca t:=rfl
lemma s0 (t:I) :du (nX.ao.awv.ca t) = au.eU.ao.awv.ca t:=rfl
lemma qy (t:I) :du (kN.ao.aww.ca t) = (au.gC au.eU.ao).aww.ca t:=rfl
lemma qz (t:I) :du (kN.ao.awv.ca t) = (au.gC au.eU.ao).awv.ca t:=rfl
lemma ab4 {x y:bM.aJ} (c8 :bM.bo dk x y) :au.awO.bo au.cR
   (du x) (du y):=((Relation.EqvGen.is_equivalence _).comap du).eqvGen_iff.1 (Relation.EqvGen.mono (r:=aP.kw _) (fun _ _ ⟨i,h,t⟩=>by
 rcases (uG i).1 h with rfl | rfl;exacts [aP.gy _ au.lu t,aP.gy _ (au.dP _ au.lu) t]) _ _ c8)
lemma yn
  {x y:au.awO.aJ}
  (c8 :
   au.awO.bo
    au.cR x y) :
  bM.bo
   dk
   (du.symm x)
   (du.symm y):=((Relation.EqvGen.is_equivalence _).comap du.symm).eqvGen_iff.1 (Relation.EqvGen.mono (r:=aP.kw _) (fun _ _ ⟨i,h,t⟩=>by
 rcases (au.oY i).1 h with rfl | rfl<;>
  simp only [Function.onFun,←sZ,←s0,←qy,←qz,ano]
 exacts [aP.gy _ adu t,aP.gy _ ym t]) _ _ c8)
lemma zh (x y:bM.aJ) :bM.bo dk x y ↔ au.awO.bo au.cR
    (du x) (du y):=⟨ab4,fun h=>by simpa using yn h⟩
def ab5 :bM.aX dk ≃ₜ au.awO.aX au.cR:=
 aP.sa du
  zh
def wh :bM.aX dk≃ₜd9:=
 ab5.trans
  au.lX
end aa
namespace bV
def yo :(fW .awO).aX (en .awO trivial) ≃ₜ d9:=aa.wh
end bV
end bY.Topology.aA
end
noncomputable section
namespace bY
namespace Topology
namespace aA
namespace aa
open au
namespace P1
def e4 {n:ℕ}:ad (Fin n)→ad (Fin (n+1))
 | .awP e=>.awP e.castSucc
 | .awQ e=>.awQ e.castSucc
@[simp]
lemma asR {n:ℕ} (e:Fin n) :e4 (.awP e)=.awP e.castSucc:=rfl
@[simp]
lemma asS {n:ℕ} (e:Fin n) :e4 (.awQ e)=.awQ e.castSucc:=rfl
@[simp]
lemma s4 {n:ℕ} (d:ad (Fin n)) :
  ai (e4 d)=(ai d).castSucc:=by cases d<;>rfl
def a5 (n:ℕ):Fin (n+1):=Fin.last n
def gR {n:ℕ} (a:Fin n):Fin (n+1):=a.castSucc
lemma fl {n:ℕ} (a:Fin n) :gR a≠a5 n:=asl a
def ek {n:ℕ} (a:Fin n) :ad (Fin n)→List (ad (Fin (n+1)))
 | .awP e=>
   if e=a then
    [.awP (gR a),.awP (a5 n)]
   else
    [.awP e.castSucc]
 | .awQ e=>
   if e=a then
    [.awQ (a5 n),.awQ (gR a)]
   else
    [.awQ e.castSucc]
@[simp]
lemma adX {n:ℕ} (a:Fin n) :
  ek a (.awP a)=[.awP (gR a),.awP (a5 n)]:=by simp [ek]
@[simp]
lemma akT {n:ℕ} (a:Fin n) :
  ek a (.awQ a)=[.awQ (a5 n),.awQ (gR a)]:=by simp [ek]
lemma ajV {n:ℕ} {a e:Fin n} (h:e≠a) :
  ek a (.awP e)=[.awP e.castSucc]:=by simp [ek,h]
lemma ajW {n:ℕ} {a e:Fin n} (h:e≠a) :
  ek a (.awQ e)=[.awQ e.castSucc]:=by simp [ek,h]
@[simp]
lemma atb {n:ℕ} (a:Fin n) (d:ad (Fin n)) :
  ek a d.flip=a8 (ek a d):=by rcases d with e | e<;>by_cases h:e=a<;>simp [ek,a8,ad.flip,h]
lemma ae7 {n:ℕ} (a:Fin n) (d:ad (Fin n)) :
  e4 d∈ek a d:=by rcases d with e | e<;>by_cases h:e=a<;>simp [ek,gR,h]
def k6 {n:ℕ} :ad (Fin (n+1))→Option (ad (Fin n))
 | .awP e=>Fin.lastCases none (fun b↦some (.awP b)) e
 | .awQ e=>Fin.lastCases none (fun b↦some (.awQ b)) e
@[simp]
lemma agH {n:ℕ} (e:Fin n) :
  k6 (.awP e.castSucc)=some (.awP e):=by simp [k6]
@[simp]
lemma agI {n:ℕ} (e:Fin n) :
  k6 (.awQ e.castSucc)=some (.awQ e):=by simp [k6]
@[simp]
lemma ao3 (n:ℕ) :
  k6 (.awP (a5 n))=none:=by simp [k6,a5]
@[simp]
lemma ao4 (n:ℕ) :
  k6 (.awQ (a5 n))=none:=by simp [k6,a5]
def eb {n:ℕ} (a:Fin n) (aws:List (ad (Fin n))) :List (ad (Fin (n+1))):=aws.flatMap (ek a)
def gS {n:ℕ} (aws:List (ad (Fin (n+1)))) :List (ad (Fin n)):=aws.filterMap k6
@[simp]
lemma aoi {n:ℕ} (a:Fin n) :eb a []=[]:=rfl
@[simp]
lemma xF {n:ℕ} (a:Fin n) (d:ad (Fin n)) (aws:List (ad (Fin n))) :eb a (d::aws)=ek a d++eb a aws:=rfl
lemma ary {n:ℕ} (a:Fin n) (d:ad (Fin n)) :
  eb a [d]=ek a d:=by simp [eb]
@[simp]
lemma agq {n:ℕ} (a:Fin n) (awS awR:List (ad (Fin n))) :
  eb a (awS++awR)=eb a awS++eb a awR:=by simp [eb]
@[simp]
lemma asT {n:ℕ} :gS ([]:List (ad (Fin (n+1))))=[]:=rfl
@[simp]
lemma akU {n:ℕ} (awS awR:List (ad (Fin (n+1)))) :
  gS (awS++awR)=gS awS++gS awR:=by simp [gS]
@[simp]
lemma aqp {n:ℕ} (a:Fin n) (d:ad (Fin n)) :
  gS (ek a d)=[d]:=by rcases d with e | e<;>by_cases h:e=a<;>simp [gS,k6,ek,gR,a5,h]
@[simp]
lemma aqq {n:ℕ} (a:Fin n) (aws:List (ad (Fin n))) :
  gS (eb a aws)=aws:=by induction aws<;>simp [*]
@[simp]
lemma ajl {n:ℕ} (a:Fin n) (aws:List (ad (Fin n))) :
  eb a aws=[]↔aws=[]:=⟨fun h=>by simpa using aw9 gS h,by rintro rfl; rfl⟩
@[simp]
lemma aqF {n:ℕ} (a:Fin n) (aws:List (ad (Fin n))) :
  eb a (a8 aws)=a8 (eb a aws):=by induction aws<;>simp_all [a8]
lemma zN {α β:Type*} (F:List α→List β) (hF:∀ l r,F (l++r)=F l++F r) {l r:List α} (h:l.IsRotated r) :
  (F l).IsRotated (F r):=by obtain ⟨k,rfl⟩:=h;nth_rw 1 [←avL (k % l.length) l];rw [avc,hF,hF];exact aaE
lemma ajX {n:ℕ} {a:Fin n} {awS awR:List (ad (Fin n))} (h:awS.IsRotated awR) :(eb a awS).IsRotated (eb a awR):=zN _ (agq a) h
lemma aaB {n:ℕ} {awS awR:List (ad (Fin (n+1)))} (h:awS.IsRotated awR) :(gS awS).IsRotated (gS awR):=zN _ akU h
@[simp]
lemma yp {n:ℕ} (a:Fin n) (awS awR:List (ad (Fin n))) :(eb a awS).IsRotated (eb a awR) ↔
   awS.IsRotated awR:=⟨fun h=>by simpa using aaB h,ajX⟩
lemma aej {n:ℕ} {a e:Fin n} {aws:List (ad (Fin n))} (h:e∈aws.map ai) :
  e.castSucc∈(eb a aws).map ai:=by obtain ⟨d,hd,rfl⟩:=at2.mp h;exact at2.mpr ⟨_,List.mem_flatMap.mpr ⟨d,hd,ae7 a d⟩,s4 d⟩
lemma agJ {n:ℕ} (a e:Fin n) (aws:List (ad (Fin n))) :(aws.map ai).count e =
   ((eb a aws).map ai).count e.castSucc:=by
 induction aws with
 | nil=>simp
 | cons d _ ih=>rcases d with b | b<;>by_cases h:b=a<;>simp [ek,ih,a5,gR,ai,aoP,h,(asl e).symm]
lemma afY {n:ℕ} (a:Fin n) (aws:List (ad (Fin n))) :(aws.map ai).count a =
   ((eb a aws).map ai).count (a5 n):=by
 induction aws with
 | nil=>simp
 | cons d _ ih=>rcases d with b | b<;>by_cases h:b=a<;>simp [ek,ih,a5,gR,ai,h]
def awH (P:aa) (a:P.awF) :
  aa where
 cb:=P.cb+1
 eG:=P.eG.map (eb a)
@[simp]
lemma asU (P:aa) (a:P.awF) :(awH P a).cb=P.cb+1:=rfl
@[simp]
lemma adY (P:aa) (a:P.awF) :
  (awH P a).eG.length=P.eG.length:=by simp [awH]
def aH (P:aa) (a:P.awF) :P.aV ≃ (awH P a).aV:=finCongr (adY P a).symm
@[simp]
lemma akV (P:aa) (a:P.awF) (f:P.aV) :(aH P a f).val=f.val:=rfl
@[simp]
lemma gW (P:aa) (a:P.awF) (f:P.aV) :(awH P a).awt (aH P a f) =
   eb a (P.awt f):=by simp [awt,apN,awH,aH];rfl
lemma yq (P:aa) (a e:P.awF) (f:P.aV) :P.bl f e =
   (awH P a).bl (aH P a f) e.castSucc:=by simp only [bl,gW];exact agJ a e (P.awt f)
lemma xU (P:aa) (a:P.awF) (f:P.aV) :P.bl f a = (awH P a).bl (aH P a f)
    (a5 P.cb):=by simp only [bl,gW];exact afY a (P.awt f)
lemma nr (P:aa) (a e:P.awF) :
  P.cI e=(awH P a).cI e.castSucc:=by unfold cI;exact avs (aH P a) _ _ fun f ↦yq P a e f
lemma rP (P:aa) (a:P.awF) :P.cI a =
   (awH P a).cI (a5 P.cb):=by unfold cI;exact avs (aH P a) _ _ fun f ↦xU P a f
lemma se (P:aa) (a:P.awF) {f g:P.aV} (h:P.kZ f g) :
  (awH P a).kZ (aH P a f) (aH P a g):=by obtain ⟨e,hef,heg⟩:=h;refine ⟨e.castSucc,?_,?_⟩<;>rw [gW]<;>exact aej ‹_›
lemma fZ (P:aa) (a:P.awF) (h:P.af) :
  (awH P a).af:=by
 refine ⟨(aH P a).nonempty_congr.mp h.1,fun q hq=>?_,fun q r vN=>?_,fun e=>?_⟩
 ·obtain ⟨f,rfl⟩:=(aH P a).surjective q;exact h.2.1 f ((ajl a _).mp ((gW P a f).symm.trans hq))
 ·obtain ⟨f,rfl⟩:=(aH P a).surjective q;obtain ⟨g,rfl⟩:=(aH P a).surjective r;rw [gW,gW] at vN;exact aw9 _ (h.2.2.1 f g ((yp a _ _).mp vN))
 ·refine Fin.lastCases ?_ (fun b↦?_) e
  exacts [rP P a▸h.2.2.2 a,nr P a b▸h.2.2.2 b]
lemma alp (P:aa) (a:P.awF) (h:P.IsConnected) :
  (awH P a).IsConnected:=by
 refine ⟨(aH P a).nonempty_congr.mp h.1,fun q r=>?_⟩
 obtain ⟨f,rfl⟩:=(aH P a).surjective q;obtain ⟨g,rfl⟩:=(aH P a).surjective r;exact (h.2 f g).lift (aH P a) fun _ _ h=>se P a h
end P1
def gG (P Q:aa):Prop:=∃ a:P.awF,Nonempty (av (P1.awH P a) Q)
namespace gG
lemma canonical (P:aa) (a:P.awF) :gG P (P1.awH P a):=⟨a,⟨av.refl _⟩⟩
lemma bg {P Q:aa} (zO:gG P Q) (h:P.af) :
  Q.af:=zO.elim fun a ⟨e⟩=>e.bg (P1.fZ P a h)
end gG
end aa
end aA
end Topology
end bY
end
noncomputable section
namespace bY
namespace Topology
namespace aA
namespace aa
open au
structure aG (P:aa) where
 awz:P.dd
 awS:List P.gQ
 awR:List P.gQ
 a4:(P.b2 awz).IsRotated (awS++awR)
namespace aG
def fE {P:aa} (awq:aG P):Prop:=awq.awS≠[]∧awq.awR≠[]
lemma ab6 {P:aa} (awq:aG P) :
  awq.fE↔0 < awq.awS.length∧0 < awq.awR.length:=by simp [fE,avd]
def canonical {P:aa} (awz:P.dd)
  (position:Fin ((P.b2 awz).length+1)):aG P where
 awz:=awz
 awS:=(P.b2 awz).take position
 awR:=(P.b2 awz).drop position
 a4:=by simp [afs]
@[simp]
lemma ats {P:aa} (awz:P.dd) (position:Fin ((P.b2 awz).length+1)) :(canonical awz position).awz=awz:=rfl
@[simp]
lemma ar3 {P:aa} (awz:P.dd) :(canonical awz 0).awS=[]:=rfl
@[simp]
lemma arz {P:aa} (awz:P.dd) :(canonical awz 0).awR=P.b2 awz:=rfl
@[simp]
lemma ar4 {P:aa} (awz:P.dd) :(canonical awz (Fin.last (P.b2 awz).length)).awS =
   P.b2 awz:=by simp [canonical]
@[simp]
lemma arA {P:aa} (awz:P.dd) :
  (canonical awz (Fin.last (P.b2 awz).length)).awR=[]:=by simp [canonical]
def swap {P:aa} (awq:aG P):aG P where
 awz:=awq.awz
 awS:=awq.awR
 awR:=awq.awS
 a4:=awq.a4.trans aaE
def flip {P:aa} (awq:aG P):aG P where
 awz:=awq.awz.flip
 awS:=a8 awq.awR
 awR:=a8 awq.awS
 a4:=by simpa [ye] using nA awq.a4
@[simp]
lemma auB {P:aa} (awq:aG P) :awq.swap.awz=awq.awz:=rfl
@[simp]
lemma asd {P:aa} (awq:aG P) :awq.flip.awz=awq.awz.flip:=rfl
@[simp]
lemma swap_swap {P:aa} (awq:aG P) :
  awq.swap.swap=awq:=by cases awq;rfl
@[simp]
lemma flip_flip {P:aa} (awq:aG P) :
  awq.flip.flip=awq:=by simp [flip]
@[simp]
lemma arB {P:aa} (awq:aG P) :awq.swap.fE↔awq.fE:=and_comm
@[simp]
lemma arC {P:aa} (awq:aG P) :
  awq.flip.fE↔awq.fE:=by simp [fE,flip,a8,and_comm]
end aG
namespace P2
def a5 (P:aa):Fin (P.cb+1):=P1.a5 P.cb
def a6 {n:ℕ} (aws:List (ad (Fin n))) :List (ad (Fin (n+1))):=aws.map P1.e4
def rq {α:Type*} (an:Bool) (aws:List (ad α)):List (ad α):=if an then a8 aws else aws
@[simp]
lemma att {n:ℕ} :a6 ([]:List (ad (Fin n)))=[]:=rfl
@[simp]
lemma uX {n:ℕ} (awS awR:List (ad (Fin n))) :
  a6 (awS++awR)=a6 awS++a6 awR:=by simp [a6]
@[simp]
lemma agr {n:ℕ} (d:ad (Fin n)) :
  P1.e4 d.flip=(P1.e4 d).flip:=by cases d<;>rfl
@[simp]
lemma aiO {n:ℕ} (aws:List (ad (Fin n))) :
  a6 (a8 aws)=a8 (a6 aws):=by simp [a6,a8]
@[simp]
lemma abg {α:Type*} (aws:List (ad α)) :rq false aws=aws:=rfl
@[simp]
lemma atc {α:Type*} (aws:List (ad α)) :rq true aws=a8 aws:=rfl
@[simp]
lemma ar5 {α:Type*} (an:Bool) (aws:List (ad α)) :
  (if an then a8 (rq an aws)
   else rq an aws)=aws:=by cases an<;>simp
@[simp]
lemma apx {n:ℕ} (d:ad (Fin n)) :
  P1.k6 (P1.e4 d)=some d:=by cases d<;>simp
@[simp]
lemma aqr {n:ℕ} (aws:List (ad (Fin n))) :
  P1.gS (a6 aws)=aws:=by induction aws<;>simp_all [a6,P1.gS]
def dZ (P:aa) (awq:aG P) :List (ad (Fin (P.cb+1))):=a6 awq.awS++[.awP (a5 P)]
def eW (P:aa) (awq:aG P) :List (ad (Fin (P.cb+1))):=.awQ (a5 P)::a6 awq.awR
def c3 (P:aa) (awq:aG P) :List (ad (Fin (P.cb+1))):=rq awq.awz.an (dZ P awq)
def dN (P:aa) (awq:aG P) :List (ad (Fin (P.cb+1))):=rq awq.awz.an (eW P awq)
def ahj (P:aa) (awq:aG P) :Fin (P.eG.length+1)→List (ad (Fin (P.cb+1))):=
 Fin.lastCases (dN P awq) fun f ↦
  if f=awq.awz.awz then
   c3 P awq
  else
   a6 (P.awt f)
def aw8 (P:aa) (awq:aG P) :
  aa where
 cb:=P.cb+1
 eG:=List.ofFn (ahj P awq)
@[simp]
lemma atd (P:aa) (awq:aG P) :(aw8 P awq).cb=P.cb+1:=rfl
@[simp]
lemma ae8 (P:aa) (awq:aG P) :
  (aw8 P awq).eG.length=P.eG.length+1:=by simp [aw8]
def aH (P:aa) (awq:aG P) :Fin (P.eG.length+1) ≃ (aw8 P awq).aV:=finCongr (ae8 P awq).symm
def bP (P:aa) (awq:aG P) (f:P.aV) :(aw8 P awq).aV:=aH P awq f.castSucc
def bO (P:aa) (awq:aG P) :(aw8 P awq).aV:=aH P awq (Fin.last P.eG.length)
@[simp]
lemma akV (P:aa) (awq:aG P) (f:Fin (P.eG.length+1)) :(aH P awq f).val=f.val:=rfl
lemma kO (P:aa) (awq:aG P) (q:(aw8 P awq).aV) :
  (∃ f:P.aV,q=bP P awq f)∨q=bO P awq:=by obtain ⟨i,rfl⟩:=(aH P _).surjective q;exact i.lastCases (.inr rfl) fun f↦.inl ⟨f,rfl⟩
@[simp]
lemma arD (P:aa) (awq:aG P) (q:Fin (P.eG.length+1)) :
  (aw8 P awq).awt (aH P awq q)=ahj P awq q:=by unfold awt aw8;rw [List.get_ofFn];rfl
@[simp]
lemma ae9 (P:aa) (awq:aG P) (f:P.aV) :(aw8 P awq).awt (bP P awq f) =
   if f=awq.awz.awz then
    c3 P awq
   else
    a6 (P.awt f):=by simp [bP,ahj];rfl
lemma di (P:aa) (awq:aG P) :(aw8 P awq).awt (bP P awq awq.awz.awz) =
   c3 P awq:=by simp;rfl
lemma eg (P:aa) (awq:aG P) {f:P.aV} (h:f≠awq.awz.awz) :(aw8 P awq).awt (bP P awq f) =
   a6 (P.awt f):=by simp [h];rfl
@[simp]
lemma c4 (P:aa) (awq:aG P) :
  (aw8 P awq).awt (bO P awq)=dN P awq:=by simp [bO,ahj];rfl
@[simp]
lemma ajm {n:ℕ} (aws:List (ad (Fin n))) :a6 aws=[]↔aws=[]:=List.map_eq_nil_iff
lemma lz {n:ℕ} (e:Fin n) (aws:List (ad (Fin n))) :((a6 aws).map ai).count e.castSucc =
   (aws.map ai).count e:=by
 simpa [a6,anp] using
  au3 (aws.map ai) _ (atX n) e
lemma wi (an:Bool) {α:Type*} [DecidableEq α] (aws:List (ad α)) (e:α) :((rq an aws).map ai).count e =
   (aws.map ai).count e:=by cases an<;>simp
lemma g0 (P:aa) (aws:List P.gQ) :
  a5 P∉(a6 aws).map ai:=by simp [a6];exact fun _ _↦P1.fl _
@[simp]
lemma abh (P:aa) (aws:List P.gQ) :
  ad.awP (a5 P)∉a6 aws:=fun h ↦g0 P _ (at2.2 ⟨_,h,rfl⟩)
@[simp]
lemma amE (P:aa) (aws:List P.gQ) :
  ad.awQ (a5 P)∉a6 aws:=fun h ↦g0 P _ (at2.2 ⟨_,h,rfl⟩)
@[simp]
lemma ajY (P:aa) (aws:List P.gQ) :
  ad.awP (a5 P)∉a8 (a6 aws):=fun h ↦
 g0 P _ (by
  simpa [ai] using List.mem_map_of_mem (f:=ai) h)
@[simp]
lemma ajZ (P:aa) (aws:List P.gQ) :
  ad.awQ (a5 P)∉a8 (a6 aws):=fun h ↦
 g0 P _ (by
  simpa [ai] using List.mem_map_of_mem (f:=ai) h)
def fv (P:aa) (awq:aG P) :ad (Fin (P.cb+1)):=if awq.awz.an then .awQ (a5 P) else .awP (a5 P)
def nE (P:aa) (awq:aG P) :ad (Fin (P.cb+1)):=(fv P awq).flip
@[simp]
lemma aek (P:aa) (awq:aG P) :
  ai (fv P awq)=a5 P:=by
 cases h:awq.awz.an<;>
  simp [fv,h,ai]
@[simp]
lemma apy (P:aa) (awq:aG P) :
  ai (nE P awq)=a5 P:=by rw [nE,xE,aek]
lemma fP (P:aa) (awq:aG P) (h:awq.awz.an=false) :c3 P awq =
   a6 awq.awS++[.awP (a5 P)]:=by simp [c3,dZ,h]
lemma qa (P:aa) (awq:aG P) (h:awq.awz.an=true) :c3 P awq =
   .awQ (a5 P)::a8 (a6 awq.awS):=by simp [c3,dZ,h,a8,ad.flip]
lemma ec (P:aa) (awq:aG P) (h:awq.awz.an=false) :dN P awq =
   .awQ (a5 P)::a6 awq.awR:=by simp [dN,eW,h]
lemma kj (P:aa) (awq:aG P) (h:awq.awz.an=true) :dN P awq =
   a8 (a6 awq.awR)++[.awP (a5 P)]:=by simp [dN,eW,h,a8,ad.flip]
@[simp]
lemma abK (P:aa) (awq:aG P) :
  c3 P awq.flip=dN P awq:=by
 cases h:awq.awz.an<;>
  simp [c3,dN,dZ,eW,aG.flip,dd.flip,h]<;>
  simp [a8,ad.flip]
@[simp]
lemma alq (P:aa) (awq:aG P) :
  dN P awq.flip=c3 P awq:=by
 simpa using
  (abK P awq.flip).symm
lemma pw (P:aa) (awq:aG P) :
  fv P awq∈c3 P awq:=by
 cases h:awq.awz.an<;>
  simp [c3,dZ,fv,h,a8,ad.flip]
lemma oZ (P:aa) (awq:aG P) :
  fv P awq∉dN P awq:=by cases h:awq.awz.an<;>simp [ec,kj,fv,h]
lemma sh (P:aa) (awq:aG P) :
  nE P awq∈dN P awq:=by cases h:awq.awz.an<;>simp [ec,kj,nE,fv,h,ad.flip]
lemma lY (P:aa) (awq:aG P) (aws:List P.gQ) :
  fv P awq∉a6 aws:=by
 cases h:awq.awz.an<;>
  simp [fv,h]
lemma mY (P:aa) (awq:aG P) (aws:List P.gQ) :
  nE P awq∉a6 aws:=by
 cases h:awq.awz.an<;>
  simp [nE,fv,h,ad.flip]
lemma mZ (P:aa) (awq:aG P) (e:P.awF) :(aw8 P awq).bl (bP P awq awq.awz.awz) e.castSucc =
   (awq.awS.map ai).count e:=by unfold bl;rw [di];refine (wi _ (dZ P _) e.castSucc).trans ?_;have:a5 P≠e.castSucc:=(P1.fl e).symm;simp [dZ,ai,lz,this]
lemma og (P:aa) (awq:aG P) (e:P.awF) :(aw8 P awq).bl (bO P awq) e.castSucc =
   (awq.awR.map ai).count e:=by unfold bl;rw [c4];refine (wi _ (eW P _) e.castSucc).trans ?_;have:a5 P≠e.castSucc:=(P1.fl e).symm;simp [eW,ai,lz,this]
lemma qb (P:aa) (awq:aG P) {f:P.aV} (h:f≠awq.awz.awz) (e:P.awF) :(aw8 P awq).bl (bP P awq f) e.castSucc =
   P.bl f e:=by unfold bl;rw [eg P _ h];exact lz e (P.awt f)
@[simp]
lemma tx (P:aa) (awq:aG P) :(aw8 P awq).bl (bP P awq awq.awz.awz)
   (a5 P)=1:=by unfold bl;rw [di];refine (wi _ (dZ P _) (a5 P)).trans ?_;simp [dZ,ai,atY.2 (g0 P awq.awS)]
@[simp]
lemma vc (P:aa) (awq:aG P) :
  (aw8 P awq).bl (bO P awq) (a5 P)=1:=by unfold bl;rw [c4];refine (wi _ (eW P _) (a5 P)).trans ?_;simp [eW,ai,atY.2 (g0 P awq.awR)]
lemma mx (P:aa) (awq:aG P) {f:P.aV} (h:f≠awq.awz.awz) :
  (aw8 P awq).bl (bP P awq f) (a5 P)=0:=by unfold bl;rw [eg P _ h];exact atY.mpr (g0 P (P.awt f))
lemma sR (P:aa) (awq:aG P) (e:P.awF) :P.bl awq.awz.awz e = (awq.awS.map ai).count e +
    (awq.awR.map ai).count e:=by rw [←P.ki,(awq.a4.map ai).perm.count_eq];simp
lemma fi (P:aa) (awq:aG P) (e:P.awF) :P.cI e =
   (aw8 P awq).cI e.castSucc:=by
 unfold cI;rw [←(aH P _).sum_comp,awi]
 erw [og,←avQ _ _ (awb awq.awz.awz),←avQ _ _ (awb awq.awz.awz),mZ,sR,
  Finset.sum_congr rfl fun f hf↦qb P _ (Finset.ne_of_mem_erase hf) e]
 omega
@[simp]
lemma si (P:aa) (awq:aG P) :
  (aw8 P awq).cI (a5 P)=2:=by
 unfold cI;rw [←(aH P _).sum_comp,awi]
 erw [vc,←avQ _ _ (awb awq.awz.awz),tx,
  Finset.sum_eq_zero fun f hf↦mx P _ (Finset.ne_of_mem_erase hf)]
 rfl
@[simp]
lemma ahk {n:ℕ} (awS awR:List (ad (Fin n))) :(a6 awS).IsRotated (a6 awR) ↔ awS.IsRotated awR:=⟨fun h↦by simpa using P1.aaB h,fun h↦h.map _⟩
lemma a3 (P:aa) (awq:aG P) (h:P.af) :
  (aw8 P awq).af:=by
 have m1:fv P _∈(aw8 P _).awt (bP P _ awq.awz.awz):=di P _▸pw P _;have m3:=c4 P _▸sh P awq;have n1:=c4 P _▸oZ P awq;have hold {f} (hf:f≠awq.awz.awz):=eg P _ hf;refine ⟨⟨bO P _⟩,fun q↦?_,fun q r vN↦?_,fun e↦?_⟩
 ·rcases kO P _ q with ⟨f,rfl⟩ | rfl
  ·by_cases hf:f=awq.awz.awz
   ·exact hf▸List.ne_nil_of_mem m1
   ·rw [hold hf];exact fun h'↦h.2.1 f ((ajm _).1 h')
  ·exact List.ne_nil_of_mem m3
 ·rcases kO P _ q with ⟨f,rfl⟩ | rfl<;>rcases kO P _ r with ⟨g,rfl⟩ | rfl
  ·by_cases hf:f=awq.awz.awz<;>by_cases hg:g=awq.awz.awz
   ·rw [hf,hg]
   ·subst hf;rw [hold hg] at vN;exact absurd (vN.mem_iff.1 m1) (lY P _ _)
   ·subst hg;rw [hold hf] at vN;exact absurd (vN.mem_iff.2 m1) (lY P _ _)
   ·rw [hold hf,hold hg] at vN;rw [h.2.2.1 f g ((ahk _ _).1 vN)]
  ·by_cases hf:f=awq.awz.awz
   ·subst hf;exact absurd (vN.mem_iff.1 m1) n1
   ·rw [hold hf] at vN;exact absurd (vN.mem_iff.2 m3) (mY P _ _)
  ·by_cases hg:g=awq.awz.awz
   ·subst hg;exact absurd (vN.mem_iff.2 m1) n1
   ·rw [hold hg] at vN;exact absurd (vN.mem_iff.1 m3) (mY P _ _)
  ·rfl
 ·change Fin (P.cb+1) at e
  exact Fin.lastCases (.inr (by simpa [a5,P1.a5] using si P _))
   (fun old↦fi P _ old▸h.2.2.2 old) e
def lZ (P:aa) (awq:aG P) (q:(aw8 P awq).aV):P.aV:=
 if h:q.val < P.eG.length then
  ⟨q.val,h⟩
 else
  awq.awz.awz
@[simp]
lemma acw (P:aa) (awq:aG P) (f:P.aV) :
  lZ P awq (bP P awq f)=f:=by simp [lZ,bP]
@[simp]
lemma aaC (P:aa) (awq:aG P) :
  lZ P awq (bO P awq)=awq.awz.awz:=by simp [lZ,bO]
lemma yr (P:aa) (awq:aG P) (q:(aw8 P awq).aV) (e:P.awF) (h:e.castSucc∈((aw8 P awq).awt q).map ai) :
  e∈(P.awt (lZ P awq q)).map ai:=by
 have:=sR P awq e;have h:0 < (aw8 P _).bl q e.castSucc:=afp.2 h;refine afp.1 ?_;rcases kO P _ q with ⟨f,rfl⟩ | rfl
 ·rw [acw];by_cases hf:f=awq.awz.awz
  ·subst hf;rw [mZ] at h;unfold bl at this;omega
  ·rwa [qb P _ hf] at h
 ·rw [aaC,og] at *;unfold bl at this;omega
lemma sj (P:aa) (awq:aG P) (q:(aw8 P awq).aV) (h:a5 P∈((aw8 P awq).awt q).map ai) :
  lZ P awq q=awq.awz.awz:=by
 rcases kO P _ q with ⟨f,rfl⟩ | rfl
 ·rw [acw];by_contra hf
  exact (show 0 < (aw8 P _).bl _ _ from afp.2 h).ne'
   (mx P _ hf)
 ·exact aaC P _
lemma afa (P:aa) (awq:aG P) {q r:(aw8 P awq).aV} (h:(aw8 P awq).kZ q r) :Relation.ReflTransGen P.kZ
   (lZ P awq q) (lZ P awq r):=by
 obtain ⟨b,hq,hr⟩:=h;induction b using Fin.lastCases with
 | last=>rw [sj P _ q hq,sj P _ r hr]
 | cast e=>exact .single ⟨e,yr P _ q e hq,yr P _ r e hr⟩
lemma alr (P:aa) (awq:aG P) {q r:(aw8 P awq).aV} (h:Relation.ReflTransGen (aw8 P awq).kZ q r) :Relation.ReflTransGen P.kZ
   (lZ P awq q) (lZ P awq r):=by
 induction h using Relation.ReflTransGen.trans_induction_on with
 | refl=>exact Relation.ReflTransGen.refl
 | single auO=>exact afa P _ auO
 | trans _ _ ih₁ ih₂=>exact ih₁.trans ih₂
lemma aj0 (P:aa) (awq:aG P) (h:(aw8 P awq).IsConnected) :P.IsConnected:=
 ⟨h.1.map (lZ P _),fun f g↦by
  simpa using alr P _ (h.2 (bP P _ f) (bP P _ g))⟩
def afb:aG mI:=aG.canonical (.awP 0) 0
def aaD:aG mI:=aG.canonical (.awP 0) (Fin.last 0)
@[simp]
lemma apz :aaD=afb:=rfl
@[simp]
lemma aq5 :aw8 mI afb=bM:=rfl
@[simp]
lemma ao5 :aw8 mI aaD=bM:=rfl
end P2
def fp (P Q:aa):Prop:=
 ∃ awq:aG P,
  (awq.fE∨P.z4) ∧
   Nonempty (av (P2.aw8 P awq) Q)
namespace fp
lemma canonical (P:aa) (awq:aG P) (apM:awq.fE) :fp P (P2.aw8 P awq):=⟨awq,Or.inl apM,⟨av.refl _⟩⟩
lemma bg {P Q:aa} (zO:fp P Q) (h:P.af) :Q.af:=
 let ⟨awq,_,⟨e⟩⟩:=zO
 e.bg (P2.a3 P awq h)
end fp
end aa
end aA
end Topology
end bY
end
noncomputable section
namespace bY.Topology.aA
namespace aa
def eK (P Q:aa):Prop:=
 Nonempty (av P Q) ∨
  gG P Q∨fp P Q
namespace eK
lemma ais {P Q:aa} (e:av P Q) :eK P Q:=Or.inl ⟨e⟩
lemma p1 {P Q:aa} (h:gG P Q) :eK P Q:=Or.inr (Or.inl h)
lemma p2 {P Q:aa} (h:fp P Q) :eK P Q:=Or.inr (Or.inr h)
lemma bg {P Q:aa} (zO:eK P Q) (aj:P.af) :
  Q.af:=by
 rcases zO with asV | arE
 ·rcases asV with ⟨e⟩;exact e.bg aj
 ·rcases arE with hP1 | hP2
  ·exact hP1.bg aj
  ·exact hP2.bg aj
end eK
def gk (P Q:aa):Prop:=Relation.ReflTransGen eK P Q
namespace gk
lemma refl (P:aa):gk P P:=Relation.ReflTransGen.refl
lemma single {P Q:aa} (h:eK P Q):gk P Q:=Relation.ReflTransGen.single h
lemma ais {P Q:aa} (e:av P Q):gk P Q:=single (eK.ais e)
lemma p1 {P Q:aa} (h:gG P Q):gk P Q:=single (eK.p1 h)
lemma p2 {P Q:aa} (h:fp P Q):gk P Q:=single (eK.p2 h)
lemma trans {P Q R:aa} (zO:gk P Q) (hQR:gk Q R) :gk P R:=Relation.ReflTransGen.trans zO hQR
lemma bg {P Q:aa} (zO:gk P Q) (aj:P.af) :
  Q.af:=by
 induction zO with
 | refl=>exact aj
 | tail _ ait ih=>exact ait.bg ih
end gk
def iR (P Q:aa):Prop:=∃ R:aa,gk P R∧gk Q R
namespace iR
end iR
namespace aoj
end aoj
namespace b3
lemma refl (P:aa) (aj:P.af) :P.b3 P aj aj:=⟨Homeomorph.refl _⟩
lemma symm {P Q:aa} {aj:P.af} {aF:Q.af} (h:P.b3 Q aj aF) :
  Q.b3 P aF aj:=by rcases h with ⟨e⟩;exact ⟨e.symm⟩
lemma trans {P Q R:aa} {aj:P.af} {aF:Q.af} {afc:R.af} (zO:P.b3 Q aj aF) (hQR:Q.b3 R aF afc) :
  P.b3 R aj afc:=by rcases zO with ⟨ePQ⟩;rcases hQR with ⟨eQR⟩;exact ⟨ePQ.trans eQR⟩
end b3
def eK.et:Prop:=
 ∀ {P Q:aa},eK P Q →
  ∀ (aj:P.af) (aF:Q.af),
   P.b3 Q aj aF
def gG.et:Prop:=
 ∀ {P Q:aa},gG P Q →
  ∀ (aj:P.af) (aF:Q.af),
   P.b3 Q aj aF
def fp.et:Prop:=
 ∀ {P Q:aa},fp P Q →
  ∀ (aj:P.af) (aF:Q.af),
   P.b3 Q aj aF
lemma eK.j3 (hP1:gG.et) (hP2:fp.et) :
  eK.et:=by
 intro P Q ait aj aF;rcases ait with asV | arE
 ·rcases asV with ⟨e⟩;exact e.cH aj aF
 ·rcases arE with atu | atv
  ·exact hP1 atu aj aF
  ·exact hP2 atv aj aF
lemma gk.cH (agK:eK.et) {P Q:aa} (zO:gk P Q) (aj:P.af) (aF:Q.af) :
  P.b3 Q aj aF:=by
 induction zO with
 | refl=>exact b3.refl P aj
 | @tail R Q hPR ait ih=>let afc:R.af:=gk.bg hPR aj;exact (ih afc).trans (agK ait afc aF)
lemma iR.cH (agK:eK.et) {P Q:aa} (h:iR P Q) (aj:P.af) (aF:Q.af) :
  P.b3 Q aj aF:=by
 rcases h with ⟨R,hPR,hQR⟩;let afc:R.af:=gk.bg hPR aj
 exact
  (hPR.cH agK aj afc).trans
   (hQR.cH agK aF afc).symm
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
open Complex
namespace Circle
def awy (z:ℂ) (hz:z≠0):Circle:=
 ⟨z / ‖z‖,by
  apply mem_sphere_zero_iff_norm.mpr;rw [norm_div,norm_real,avJ,abs_norm];exact div_self (norm_ne_zero_iff.mpr hz)⟩
@[simp]
lemma afZ (z:ℂ) (hz:z≠0) :(awy z hz:ℂ)=z / ‖z‖:=rfl
lemma aj1 :
  Continuous (fun w:{w:ℂ // w≠0}=>awy (w:ℂ) w.property):=by
 apply axa.2;change Continuous (fun w:{w:ℂ // w≠0}=>(w:ℂ) / ‖(w:ℂ)‖)
 have agG:Continuous (fun w:{w:ℂ // w≠0}=>(‖(w:ℂ)‖:ℂ)):=atW.comp axb.norm
 exact axb.div₀ agG fun w=>ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.property)
def jK (h:Circle≃ₜCircle) (z:ℂ):ℂ:=
 if hz:z=0 then 0
 else (‖z‖:ℂ)*(h (awy z hz):ℂ)
@[simp]
lemma aok (h:Circle≃ₜCircle) :
  jK h 0=0:=by simp [jK]
lemma tz (h:Circle≃ₜCircle) {z:ℂ} (hz:z≠0) :
  jK h z=(‖z‖:ℂ)*(h (awy z hz):ℂ):=by simp [jK,hz]
@[simp]
lemma vd (h:Circle≃ₜCircle) (z:ℂ) :
  ‖jK h z‖=‖z‖:=by
 by_cases hz:z=0
 ·subst z;simp
 ·rw [tz h hz,norm_mul,avz];simp
lemma ags (h:Circle≃ₜCircle) {z:ℂ} (hz:z≠0) :
  jK h z≠0:=by rw [←norm_ne_zero_iff,vd];exact norm_ne_zero_iff.mpr hz
lemma akW (h:Circle≃ₜCircle) {z:ℂ} (hz:z≠0) :awy (jK h z) (ags h hz) =
   h (awy z hz):=by apply abN;rw [afZ,tz h hz];simp only [norm_mul,avz,mul_one,norm_real,avJ,abs_norm];field_simp [norm_ne_zero_iff.mpr hz]
lemma acx (h:Circle≃ₜCircle) (z:ℂ) :
  jK h.symm (jK h z)=z:=by
 by_cases hz:z=0
 ·subst z;simp
 ·rw [tz h.symm (ags h hz),
   akW h hz,h.symm_apply_apply,vd,afZ]
  field_simp [norm_ne_zero_iff.mpr hz]
lemma afd (h:Circle≃ₜCircle) :
  ContinuousAt (jK h) 0:=by rw [Metric.continuousAt_iff];intro ε hε;refine ⟨ε,hε,?_⟩;intro z hz;rw [aok,axd,vd,←axd];exact hz
lemma ael (h:Circle≃ₜCircle)
  {z:ℂ} (hz:z≠0) :
  ContinuousAt (jK h) z:=by
 have ash :
   Continuous (fun w:{w:ℂ // w≠0}=>jK h w):=by
  have heq :
    (fun w:{w:ℂ // w≠0}=>jK h w) =
     fun w:{w:ℂ // w≠0}=>(‖(w:ℂ)‖:ℂ) *
      (h (awy (w:ℂ) w.property):ℂ):=by
   funext w
   exact tz h w.property
  rw [heq]
  have agG:Continuous (fun w:{w:ℂ // w≠0}=>
    (‖(w:ℂ)‖:ℂ)):=
   atW.comp axb.norm
  exact agG.mul
   (axb.comp
    (h.continuous.comp aj1))
 have hOn:ContinuousOn (jK h) ({0}ᶜ:Set ℂ):=by
  rw [continuousOn_iff_continuous_restrict]
  exact ash
 exact (hOn z hz).continuousAt (isOpen_compl_singleton.mem_nhds hz)
lemma acy (h:Circle≃ₜCircle) :
  Continuous (jK h):=by
 rw [continuous_iff_continuousAt];intro z;by_cases hz:z=0
 ·subst z;exact afd h
 ·exact ael h hz
@[simp]
lemma ao6 (h:Circle≃ₜCircle) (z:Circle) :
  jK h (z:ℂ)=(h z:ℂ):=by
 rw [tz h z.coe_ne_zero,z.norm_coe]
 have pU:awy (z:ℂ) z.coe_ne_zero=z:=by
  apply avx
  rw [afZ,z.norm_coe]
  simp
 rw [pU]
 simp
end Circle
namespace ag
def pE {n m:ℕ} (h:Circle≃ₜCircle) :
  ag n≃ₜag m where
 toFun z:=⟨Circle.jK h z.val,by
  rw [asG,axd,Circle.vd];simpa only [asG,axd] using z.property⟩
 invFun z:=⟨Circle.jK h.symm z.val,by
  rw [asG,axd,Circle.vd];simpa only [asG,axd] using z.property⟩
 left_inv:=by intro z;apply ag.ext;exact Circle.acx h z.val
 right_inv:=by intro z;apply ag.ext;exact Circle.acx h.symm z.val
 continuous_toFun:=by apply axa.2;exact Circle.acy h |>.comp ag.continuous_val
 continuous_invFun:=by apply axa.2;exact Circle.acy h.symm |>.comp ag.continuous_val
@[simp]
lemma ao7 {n m:ℕ} (h:Circle≃ₜCircle) (z:ag n) :(pE (n:=n) (m:=m) h z).val =
   Circle.jK h z.val:=rfl
@[simp]
lemma lA {n m:ℕ} (h:Circle≃ₜCircle) (z:Circle) :
  pE h (iw n z)=iw m (h z):=by apply ag.ext;exact Circle.ao6 h z
end ag
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace eX
def iN:List ℕ→ℝ→ℝ
 | [],_=>0
 | w::aN,x=>if x≤1 then w*x else w+iN aN (x - 1)
def j6:List ℕ→ℝ→ℝ
 | [],_=>0
 | w::aN,y=>if y≤w then y / w else 1+j6 aN (y - w)
def Positive (aN:List ℕ):Prop:=∀ w∈aN,0 < w
lemma Positive.head {w:ℕ} {aN:List ℕ} (h:Positive (w::aN)):0 < w:=h w (by simp)
lemma Positive.tail {w:ℕ} {aN:List ℕ}
  (h:Positive (w::aN)):Positive aN:=fun v hv=>h v (.tail _ hv)
lemma anq {aN:List ℕ} (h:Positive aN) (i:Fin aN.length) :
  (aN.take i).sum < aN.sum:=by have:=h _ (List.getElem_mem i.2);rw [←List.sum_take_add_sum_drop aN i,List.drop_eq_getElem_cons i.2,avY];omega
@[simp]
lemma auk (x:ℝ):iN [] x=0:=rfl
@[simp]
lemma atN (y:ℝ):j6 [] y=0:=rfl
@[simp]
lemma apO (aN:List ℕ):iN aN 0=0:=by cases aN<;>simp [iN]
@[simp]
lemma atw (aN:List ℕ):j6 aN 0=0:=by cases aN<;>simp [j6]
@[simp]
lemma aol (aN:List ℕ) :
  iN aN aN.length=aN.sum:=by induction aN<;>simp_all [iN]
lemma als (aN:List ℕ) :
  Continuous (iN aN):=by
 induction aN with
 | nil=>exact axc
 | cons w aN ih=>exact av5 (by fun_prop) (by fun_prop) continuous_id axc (by rintro x rfl; simp)
lemma aj2 (aN:List ℕ) (h:Positive aN) :
  Continuous (j6 aN):=by
 induction aN with
 | nil=>exact axc
 | cons w aN ih=>have:=ih h.tail;exact av5 (by fun_prop) (by fun_prop) continuous_id axc (by rintro x rfl; simp [h.head.ne'])
theorem sH {aN:List ℕ} (h:Positive aN) {x:ℝ} (h0:0 ≤ x)
  (h1:x ≤ aN.length):0 ≤ iN aN x ∧ iN aN x ≤ aN.sum ∧
   (0 < x → 0 < iN aN x):=by
 induction aN generalizing x with
 | nil=>simp at h1 ⊢; linarith
 | cons w ws ih=>
  have hw:(0:ℝ) < w:=by exact_mod_cast h.head
  have:=ws.sum.cast_nonneg (α:=ℝ)
  simp only [iN,avY,avR]
  split_ifs
  ·exact ⟨by positivity,by nlinarith,fun h=>by positivity⟩
  ·have:=ih h.tail (x:=x - 1) (by linarith) (by simp at h1; linarith)
   exact ⟨by linarith,by linarith,fun _=>by linarith⟩
lemma uH {aN:List ℕ} (h:Positive aN) {y:ℝ} (h0:0≤y) (h1:y≤aN.sum):0≤j6 aN y∧j6 aN y≤aN.length ∧
   (0 < y→0 < j6 aN y):=by
 induction aN generalizing y with
 | nil=>simp at h1 ⊢; linarith
 | cons w ws ih=>
  have hw:(0:ℝ) < w:=by exact_mod_cast h.head
  have:=ws.length.cast_nonneg (α:=ℝ);simp only [j6,av3,avR,Nat.cast_one];split_ifs with hy
  ·exact ⟨by positivity,by linarith [(div_le_one hw).2 hy],fun h=>by positivity⟩
  ·have:=ih h.tail (y:=y - w) (by linarith) (by simp only [avY,avR] at h1; linarith);exact ⟨by linarith,by linarith,fun _=>by linarith⟩
theorem atx {aN:List ℕ} (h:Positive aN)
  {x:ℝ} (hx0:0 ≤ x) (aj3:x ≤ aN.length) :
  0 ≤ iN aN x:=(sH h hx0 aj3).1
lemma aty {aN:List ℕ} (h:Positive aN) {x:ℝ} (hx0:0≤x) (aj3:x≤aN.length) :iN aN x≤aN.sum:=(sH h hx0 aj3).2.1
lemma aqG {aN:List ℕ} (h:Positive aN) {x:ℝ} (hx0:0 < x) (aj3:x≤aN.length) :0 < iN aN x:=(sH h hx0.le aj3).2.2 hx0
lemma asW {aN:List ℕ} (h:Positive aN) {y:ℝ} (hy0:0≤y) (aj4:y≤aN.sum) :0≤j6 aN y:=(uH h hy0 aj4).1
lemma ar6 {aN:List ℕ} (h:Positive aN) {y:ℝ} (hy0:0≤y) (aj4:y≤aN.sum) :j6 aN y≤aN.length:=(uH h hy0 aj4).2.1
lemma ao8 {aN:List ℕ} (h:Positive aN) {y:ℝ} (hy0:0 < y) (aj4:y≤aN.sum) :0 < j6 aN y:=(uH h hy0.le aj4).2.2 hy0
lemma amb {aN:List ℕ} (h:Positive aN)
  {x:ℝ} (hx0:0≤x) (aj3:x≤aN.length) :
  j6 aN (iN aN x)=x:=by
 induction aN generalizing x with
 | nil=>simp at *; linarith
 | cons w ws ih=>
  have hw:(0:ℝ) < w:=by exact_mod_cast h.head
  have h1:x - 1≤ws.length:=by simp at aj3; linarith
  rw [iN]; split_ifs with hx
  ·rw [j6,if_pos (by nlinarith)]; field_simp
  ·rw [j6,if_neg (by linarith [aqG h.tail (by linarith) h1]),add_sub_cancel_left,
    ih h.tail (by linarith) h1]; ring
lemma amc {aN:List ℕ} (h:Positive aN)
  {y:ℝ} (hy0:0≤y) (aj4:y≤aN.sum) :
  iN aN (j6 aN y)=y:=by
 induction aN generalizing y with
 | nil=>simp at *; linarith
 | cons w ws ih=>
  have hw:(0:ℝ) < w:=by exact_mod_cast h.head
  have h1:y - w≤ws.sum:=by simp only [avY,avR] at aj4; linarith
  rw [j6]; split_ifs with hy
  ·rw [iN,if_pos ((div_le_one hw).2 hy)]; field_simp
  ·rw [iN,if_neg (by linarith [ao8 h.tail (by linarith) h1]),add_sub_cancel_left,
    ih h.tail (by linarith) h1]; ring
def f0 (aN:List ℕ) (h:Positive aN) :Set.Icc (0:ℝ) (0+aN.length) ≃ₜ
   Set.Icc (0:ℝ) (0+aN.sum) where
 toFun x:=⟨iN aN x,by simpa using (sH h x.2.1 (by simpa using x.2.2)).imp_right And.left⟩
 invFun y:=⟨j6 aN y,by simpa using (uH h y.2.1 (by simpa using y.2.2)).imp_right And.left⟩
 left_inv x:=abN (amb h x.2.1 (by simpa using x.2.2))
 right_inv y:=abN (amc h y.2.1 (by simpa using y.2.2))
 continuous_toFun:=axa.2 ((als _).comp axb)
 continuous_invFun:=axa.2 ((aj2 _ h).comp axb)
@[simp]
lemma aom (aN:List ℕ) (h:Positive aN) (x:Set.Icc (0:ℝ) (0+aN.length)) :(f0 aN h x).val=iN aN x:=rfl
@[simp]
lemma zP (aN:List ℕ) (h:Positive aN) :f0 aN h
    ⟨0,by simp⟩ =
   (⟨0,by constructor<;>positivity⟩ :
    Set.Icc (0:ℝ) (0+aN.sum)):=abN (apO _)
lemma xG (aN:List ℕ) (h:Positive aN) :f0 aN h
    ⟨0+aN.length,by simp⟩ =
   (⟨0+aN.sum,⟨by positivity,le_rfl⟩⟩ :
    Set.Icc (0:ℝ) (0+aN.sum)):=abN (by simp)
lemma qc (aN:List ℕ) (h:Positive aN) [Fact (0 < (aN.length:ℝ))] [Fact (0 < (aN.sum:ℝ))] (x y:Set.Icc (0:ℝ) (0+aN.length)) :AddCircle.EndpointIdent (aN.length:ℝ) 0 x y ↔ AddCircle.EndpointIdent (aN.sum:ℝ) 0 (f0 aN h x)
    (f0 aN h y):=by
 refine ⟨fun c8=>?_,fun c8=>?_⟩
 ·cases c8; rw [zP,xG]; exact .mk
 generalize hx:f0 aN h x=a at c8;generalize hy:f0 aN h y=b at c8;cases c8;obtain rfl:x=⟨0,by simp⟩:=(f0 aN h).injective (by rw [hx,zP])
 obtain rfl:y=⟨0+aN.length,by simp⟩:=(f0 aN h).injective (by rw [hy,xG])
 exact .mk
def aiP (aN:List ℕ) (h:Positive aN) [Fact (0 < (aN.length:ℝ))] [Fact (0 < (aN.sum:ℝ))] :Quot (AddCircle.EndpointIdent (aN.length:ℝ) 0) ≃ₜ
   Quot (AddCircle.EndpointIdent (aN.sum:ℝ) 0) where
 toFun:=
  Quot.lift
   (fun x=>Quot.mk _ (f0 aN h x))
   fun x y c8=>Quot.sound ((qc aN h x y).mp c8)
 invFun:=
  Quot.lift
   (fun y=>Quot.mk _ ((f0 aN h).symm y))
   fun _ _ c8=>Quot.sound ((qc aN h _ _).mpr (by simpa using c8))
 left_inv:=by rintro ⟨_⟩; simp
 right_inv:=by rintro ⟨_⟩; simp
 continuous_toFun:=axe _ (continuous_quot_mk.comp (f0 aN h).continuous)
 continuous_invFun:=axe _ (continuous_quot_mk.comp (f0 aN h).symm.continuous)
lemma alu {aN:List ℕ} (h:Positive aN) (eT:aN≠[]) :(0:ℝ) < aN.length∧(0:ℝ) < aN.sum:=⟨by exact_mod_cast at1 eT,by exact_mod_cast List.sum_pos aN h eT⟩
def sC (aN:List ℕ) (h:Positive aN) (eT:aN≠[]) :
  AddCircle (aN.length:ℝ)≃ₜAddCircle (aN.sum:ℝ):=by
 letI:Fact (0 < (aN.length:ℝ)):=⟨(alu h eT).1⟩;letI:Fact (0 < (aN.sum:ℝ)):=⟨(alu h eT).2⟩
 exact
  (AddCircle.homeoIccQuot (aN.length:ℝ) 0).trans
   ((aiP aN h).trans (AddCircle.homeoIccQuot (aN.sum:ℝ) 0).symm)
def kP (aN:List ℕ) (h:Positive aN) (eT:aN≠[]) :
  Circle≃ₜCircle:=by
 have pD:(aN.length:ℝ)≠0:=(alu h eT).1.ne';have atV:(aN.sum:ℝ)≠0:=(alu h eT).2.ne'
 exact
  (AddCircle.homeomorphCircle pD).symm |>.trans
   ((sC aN h eT).trans (AddCircle.homeomorphCircle atV))
lemma ys (aN:List ℕ) (h:Positive aN) (eT:aN≠[]) (x:ℝ) (hx:x∈Set.Ico 0 (aN.length:ℝ)) :sC aN h eT (x:AddCircle (aN.length:ℝ)) =
   (iN aN x:AddCircle (aN.sum:ℝ)):=by
 let:Fact (0 < (aN.length:ℝ)):=⟨(alu h eT).1⟩;let:Fact (0 < (aN.sum:ℝ)):=⟨(alu h eT).2⟩
 have:AddCircle.homeoIccQuot (aN.length:ℝ) 0 (x:AddCircle (aN.length:ℝ)) =
   Quot.mk _ ⟨x,hx.1,by simpa using hx.2.le⟩:=by change Quot.mk _ (Set.inclusion av8 (AddCircle.equivIco (aN.length:ℝ) 0 x))=_;rw [AddCircle.equivIco,avK];exact aw9 _ (abN ((toIcoMod_eq_self Fact.out).2 (by simpa using hx)))
 unfold sC;rw [ani,ani,this];rfl
lemma sS (aN:List ℕ) (h:Positive aN) (eT:aN≠[]) (x:ℝ) (hx:x∈Set.Ico 0 (aN.length:ℝ)) :kP aN h eT (Circle.exp (2*Real.pi / aN.length*x)) =
   Circle.exp (2*Real.pi / aN.sum*iN aN x):=by obtain ⟨hl,hs⟩:=alu h eT;rw [←avu,←avu,←ave hl.ne',←ave hs.ne',←ys aN h eT x hx];exact aw9 (AddCircle.homeomorphCircle hs.ne') (aw9 (sC aN h eT) ((AddCircle.homeomorphCircle hl.ne').symm_apply_apply _))
lemma agt (aN:List ℕ) (i:Fin aN.length) (t:I) :iN aN ((i:ℝ)+t) =
   (aN.take i).sum+aN.get i*(t:ℝ):=by
 induction aN with
 | nil=>exact i.elim0
 | cons w ws ih=>
  refine Fin.cases (by simp [iN,t.2.2]) (fun j=>?_) i
  have:∀ x:ℝ,1≤x→iN (w::ws) x=w+iN ws (x - 1):=fun x hx=>by
   rw [iN]; split_ifs with h
   ·simp [le_antisymm h hx]
   ·rfl
  rw [this _ (by simp; linarith [t.2.1,(at8 j:(0:ℝ)≤j)]),
   show ((j.succ:ℕ):ℝ)+t - 1=j+t by simp; ring,ih]
  simp [List.take_succ_cons];ring
lemma acz (aN:List ℕ) (h:Positive aN) (eT:aN≠[]) (i:Fin aN.length) (t:I) (amF :((i:ℝ)+(t:ℝ)) < aN.length) :kP aN h eT (Circle.exp (2*Real.pi / aN.length*((i:ℝ)+(t:ℝ)))) = Circle.exp (2*Real.pi / aN.sum *
     ((aN.take i).sum+aN.get i*(t:ℝ))):=by rw [sS aN h eT _ ⟨add_nonneg (at8 _) t.2.1,amF⟩,agt]
lemma jv (aN:List ℕ) (h:Positive aN) (eT:aN≠[]) (i:Fin aN.length) (t:I) :kP aN h eT (Circle.exp (2*Real.pi / aN.length*((i:ℝ)+(t:ℝ)))) = Circle.exp (2*Real.pi / aN.sum *
     ((aN.take i).sum+aN.get i*(t:ℝ))):=by
 by_cases hn:((i:ℝ)+(t:ℝ)) < aN.length
 ·exact acz aN h eT i t hn
 have hi:((i:ℝ)+1)≤aN.length:=by exact_mod_cast i.isLt
 obtain ⟨hl,hs⟩:=alu h eT
 rw [←agt,le_antisymm (by linarith [t.2.2]) (not_lt.1 hn),aol,
  div_mul_cancel₀ _ hl.ne',div_mul_cancel₀ _ hs.ne',Circle.exp_two_pi]
 simpa using sS aN h eT 0 ⟨le_rfl,hl⟩
end eX
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
open au
namespace P1
def bW {n:ℕ} (a:Fin n) (d:ad (Fin n)):ℕ:=if ai d=a then 2 else 1
def ga (P:aa) (a:P.awF) (f:P.aV) :List ℕ:=(P.awt f).map (bW a)
@[simp]
lemma l0 (P:aa) (a:P.awF) (f:P.aV) :
  (ga P a f).length=(P.awt f).length:=by simp [ga]
lemma wj (P:aa) (a:P.awF) (f:P.aV) :
  eX.Positive (ga P a f):=by intro w hw;obtain ⟨d,-,rfl⟩:=at2.1 hw;unfold bW; split<;>omega
lemma afe (P:aa) (a:P.awF) (f:P.aV) (aj:P.af) :
  ga P a f≠[]:=by simpa [ga] using aj.2.1 f
@[simp]
lemma n9 {n:ℕ} (a:Fin n) (d:ad (Fin n)) :
  (ek a d).length=bW a d:=by rcases d with e | e<;>by_cases h:e=a<;>simp [ek,bW,ai,h]
theorem wN {n : ℕ} (a : Fin n)
    (aws : List (ad (Fin n))) :
    (eb a aws).length = (aws.map (bW a)).sum := by induction aws <;> simp [eb, *]
lemma yt (P:aa) (a:P.awF) (f:P.aV) :(eb a (P.awt f)).length=(ga P a f).sum:=wN a _
lemma tA (P:aa) (a:P.awF) (f:P.aV) :(ga P a f).sum = ((awH P a).awt (aH P a f)).length:=(yt P a f).symm.trans (aw9 List.length (gW P a f).symm)
def yu
  (P:aa) (a:P.awF) (f:P.aV)
  (i:Fin (P.awt f).length) :
  Fin ((awH P a).awt (aH P a f)).length:=
 ⟨((ga P a f).take i).sum,by
  rw [←tA P a f]
  exact eX.anq
   (wj P a f) (Fin.cast (l0 P a f).symm i)⟩
@[simp]
lemma aqH (P:aa) (a:P.awF) (f:P.aV) (i:Fin (P.awt f).length) :(yu P a f i).val = ((ga P a f).take i).sum:=rfl
@[simp]
lemma lS {n:ℕ} (a:Fin n) (d:ad (Fin n)) :
  bW a d=2↔ai d=a:=by simp [bW]
@[simp]
lemma abL {n:ℕ} (a:Fin n) (d:ad (Fin n)) :
  bW a d=1↔ai d≠a:=by simp [bW]
lemma z9 {n:ℕ} (a:Fin n) (aws:List (ad (Fin n))) (i:Fin aws.length) (k:ℕ) (hk:k < (ek a (aws.get i)).length) :(eb a aws)[((aws.map (bW a)).take i).sum+k]? =
   (ek a (aws.get i))[k]?:=by
 induction aws with
 | nil=>exact i.elim0
 | cons d aws ih=>
  cases i using Fin.cases with
  | zero=>simpa using List.getElem?_append_left hk
  | succ j=>simpa [List.getElem?_append_right,Nat.add_assoc] using ih j hk
lemma s5 {aN:List ℕ} (i:Fin aN.length) :
  (aN.take i).sum+aN.get i≤aN.sum:=by rw [apN,←List.sum_take_succ _ _ i.2,←List.sum_take_add_sum_drop aN (i+1)];omega
lemma alb {aN:List ℕ} (i:Fin aN.length) (avo:aN.get i=2) :
  (aN.take i).sum+1 < aN.sum:=by have:=s5 i; omega
abbrev ao9 (aN:List ℕ):=Σ i:Fin aN.length,Fin (aN.get i)
def af0 {aN:List ℕ} (p:ao9 aN):ℕ:=(aN.take p.1).sum+p.2
@[simp] theorem ahX (aN:List ℕ) :
  Function.Injective (@af0 aN):=by
 induction aN with
 | nil=>exact fun p=>p.1.elim0
 | cons w aN ih=>
  rintro ⟨i,k⟩ ⟨j,l⟩ h;have hk:=k.2; have hl:=l.2;cases i using Fin.cases<;>cases j using Fin.cases<;>simp [af0] at h hk hl
  ·cases aq8 h; rfl
  ·omega
  ·omega
  ·rename_i i j; obtain ⟨rfl,h⟩:=Sigma.mk.inj_iff.1 (@ih ⟨i,k⟩ ⟨j,l⟩ (by simp [af0]; omega)); cases h; rfl
lemma tB (P:aa) (a:P.awF) (f:P.aV) (i:Fin (P.awt f).length) :(ga P a f).get (Fin.cast (l0 P a f).symm i) =
   bW a ((P.awt f).get i):=by simp [ga];rfl
def xe (P:aa) (a:P.awF) (f:P.aV) (i:Fin (P.awt f).length) (k:Fin (bW a ((P.awt f).get i))) :Fin ((awH P a).awt (aH P a f)).length:=⟨((ga P a f).take i).sum+k,by have:=s5 (i.cast (l0 P a f).symm); rw [tB,tA,ava] at this; omega⟩
@[simp]
lemma aqs (P:aa) (a:P.awF) (f:P.aV) (i:Fin (P.awt f).length) (k:Fin (bW a ((P.awt f).get i))) :(xe P a f i k).val = ((ga P a f).take i).sum+k:=rfl
abbrev eC (P:aa) (a:P.awF):=Σ o:P.ar,Fin (bW a o.aL)
def dh (P:aa) (a:P.awF) (p:eC P a) :(awH P a).ar:=⟨aH P a p.1.1,xe P a p.1.1 p.1.2 p.2⟩
lemma ox (P:aa) (a:P.awF) :
  Function.Injective (dh P a):=by
 rintro ⟨⟨f,i⟩,k⟩ ⟨⟨g,j⟩,l⟩ h;obtain rfl:f=g:=(aH P a).injective (aw9 Sigma.fst h);have h1:=aw9 (fun o=>o.2.val) h
 obtain rfl:i=j:=aq8 (aw9 (fun p=>p.1.val) (ahX _ (a₁:=⟨i.cast (by simp),k.cast (tB P a f i).symm⟩) (a₂:=⟨j.cast (by simp),l.cast (tB P a f j).symm⟩) h1))
 obtain rfl:k=l:=aq8 (Nat.add_left_cancel h1);rfl
lemma iS (P:aa) (a:P.awF) (p:eC P a) :(dh P a p).aL = (ek a p.1.aL).get
    (Fin.cast (n9 a p.1.aL).symm p.2):=by rcases p with ⟨⟨f,i⟩,k⟩;simp only [dh,ar.abJ];rw [avE (gW P a f)];exact Option.some.inj ((auD _).symm.trans ((z9 a _ i _ (by simpa using k.2)).trans (auD _)))
lemma aaa (P:aa) (a e:P.awF) :(awH P a).cW e.castSucc ↔
   P.cW e:=by unfold cW;rw [←nr P a e]
lemma zi (P:aa) (a:P.awF) :(awH P a).cW (a5 P.cb) ↔
   P.cW a:=by unfold cW;rw [←rP P a]
def jL {n:ℕ} (a:Fin n) (d:ad (Fin n)) (k:Fin (bW a d)):Fin (n+1):=
 ai
  ((ek a d).get (Fin.cast (n9 a d).symm k))
lemma q9 (P:aa) (a:P.awF) (d:P.gQ) (k:Fin (bW a d)) :(awH P a).cW (jL a d k) ↔
   P.cW (ai d):=by obtain ⟨_ | _ | k,hk⟩:=k<;>rcases d with e | e<;>by_cases he:e=a<;>simp [bW,ai,he] at hk<;>simp only [jL,apN,ava]<;>simp [ek,ai,he,gR,aaa,zi]
lemma kk (P:aa) (a:P.awF) (p:eC P a) (h:¬P.cW p.1.awY) :
  ¬(awH P a).cW (dh P a p).awY:=by rw [ar.awY,iS];exact (q9 P a p.1.aL p.2).not.mpr h
def rr {n:ℕ} (a:Fin n) (d:ad (Fin n)) :
  Fin (bW a d):=
 ⟨0,by
  unfold bW;split<;>omega⟩
def aff {n:ℕ} (a:Fin n) (d:ad (Fin n))
  (l1:ai d=a) :
  Fin (bW a d):=
 ⟨1,by
  rw [(lS a d).2 l1];omega⟩
@[simp]
lemma anr {n:ℕ} (a:Fin n) (d:ad (Fin n)) :
  bW a d.flip=bW a d:=by cases d<;>simp [bW,ai,ad.flip]<;>rfl
def i5 {n:ℕ} (a:Fin n) (d:ad (Fin n)) (k:Fin (bW a d)):ad (Fin (n+1)):=
 (ek a d).get
  (Fin.cast (n9 a d).symm k)
def th {n:ℕ} (a:Fin n) (d:ad (Fin n)) (k:Fin (bW a d)):Fin (bW a d.flip):=Fin.cast (anr a d).symm k.rev
lemma aab {n:ℕ} (a:Fin n) (d:ad (Fin n)) (k:Fin (bW a d)) :i5 a d.flip (th a d k) =
   (i5 a d k).flip:=by obtain ⟨_ | _ | k,hk⟩:=k<;>rcases d with e | e<;>by_cases he:e=a<;>simp [bW,ai,he] at hk<;>simp only [i5,th,apN,ava,Fin.val_rev]<;>simp [ek,bW,ai,he,ad.flip]
lemma aC.qV {P:aa} (al:P.aC) :
  al.awv.awY=al.aww.awY:=by have h:=al.awC;cases hd:al.awy<;>simp only [hd] at h<;>simp [ar.awY,h,xE]
lemma aiQ (P:aa) (a:P.awF) (p:eC P a) :(dh P a p).aL = i5 a p.1.aL p.2:=iS P a p
def sk {P:aa} (a:P.awF) (al:P.aC) (b5:al.awv.aL=al.aww.aL) (k:Fin (bW a al.aww.aL)) :Fin (bW a al.awv.aL):=Fin.cast (aw9 (bW a) b5.symm) k
def jM {P:aa} (a:P.awF) (al:P.aC) (b5:al.awv.aL=al.aww.aL.flip) (k:Fin (bW a al.aww.aL)) :Fin (bW a al.awv.aL):=
 Fin.cast (aw9 (bW a) b5.symm)
  (th a al.aww.aL k)
lemma ahY {n:ℕ} (a:Fin n) {d₁ d₂:ad (Fin n)} (h:d₂=d₁) (k:Fin (bW a d₁)) :i5 a d₂ (Fin.cast (aw9 (bW a) h.symm) k) =
   i5 a d₁ k:=by subst d₂;rfl
lemma agL {n:ℕ} (a:Fin n) {d₁ d₂:ad (Fin n)} (h:d₂=d₁.flip) (k:Fin (bW a d₁)) :i5 a d₂ (Fin.cast (aw9 (bW a) h.symm) (th a d₁ k)) =
   (i5 a d₁ k).flip:=by subst h; exact aab a d₁ k
lemma abi {P:aa} (a:P.awF) (al:P.aC) (b5:al.awv.aL=al.aww.aL) (k:Fin (bW a al.aww.aL)) :i5 a al.awv.aL (sk a al b5 k) = i5 a al.aww.aL k:=ahY a b5 k
lemma yv {P:aa} (a:P.awF) (al:P.aC) (b5:al.awv.aL=al.aww.aL.flip) (k:Fin (bW a al.aww.aL)) :i5 a al.awv.aL (jM a al b5 k) = (i5 a al.aww.aL k).flip:=agL a b5 k
def mR (P:aa) (a:P.awF) (al:P.aC) (b5:al.awv.aL=al.aww.aL) (k:Fin (bW a al.aww.aL)) :
  (awH P a).aC where
 aww:=dh P a ⟨al.aww,k⟩
 awv:=
  dh P a
   ⟨al.awv,sk a al b5 k⟩
 cC h:=al.cC (aw9 Sigma.fst (ox P a h))
 cK:=kk P a _ al.cK
 dc:=kk P a _ al.dc
 awy:=.same
 awC:=by rw [iS,iS]; exact abi a al b5 k
def kJ (P:aa) (a:P.awF) (al:P.aC) (b5:al.awv.aL=al.aww.aL.flip) (k:Fin (bW a al.aww.aL)) :
  (awH P a).aC where
 aww:=dh P a ⟨al.aww,k⟩
 awv:=
  dh P a
   ⟨al.awv,jM a al b5 k⟩
 cC h:=al.cC (aw9 Sigma.fst (ox P a h))
 cK:=kk P a _ al.cK
 dc:=kk P a _ al.dc
 awy:=.awK
 awC:=by rw [iS,iS]; exact yv a al b5 k
def adZ (P:aa) (a:P.awF) (f:P.aV) (i:Fin (P.awt f).length) (l1:ai ((P.awt f).get i)=a) :Fin ((awH P a).awt (aH P a f)).length:=⟨((ga P a f).take i).sum+1,by have:=s5 (i.cast (l0 P a f).symm); rw [tB,tA,ava,(lS a _).2 l1] at this; omega⟩
@[simp]
lemma aqt (P:aa) (a:P.awF) (f:P.aV) (i:Fin (P.awt f).length) (l1:ai ((P.awt f).get i)=a) :(adZ P a f i l1).val = ((ga P a f).take i).sum+1:=rfl
def wk (P:aa) (a:P.awF) (aj:P.af) (f:P.aV) :Circle≃ₜCircle:=
 eX.kP
  (ga P a f) (wj P a f)
  (afe P a f aj)
def eV (P:aa) (a:P.awF) (aj:P.af) (f:P.aV) :ag (P.awt f).length ≃ₜ ag ((awH P a).awt (aH P a f)).length:=ag.pE (wk P a aj f)
def bw (P:aa) (a:P.awF) (aj:P.af) :P.aJ≃ₜ(awH P a).aJ:=
 (avb (aH P a).bijective
   (fun f=>(eV P a aj f).isHomeomorph)).homeomorph
  (Sigma.map (aH P a) fun f=>eV P a aj f)
@[simp]
lemma zL (P:aa) (a:P.awF) (aj:P.af) (x:P.aJ) :(bw P a aj x).1=aH P a x.1:=rfl
@[simp]
lemma ahZ (P:aa) (a:P.awF) (aj:P.af) (f:P.aV) (z:Circle) :eV P a aj f (ag.iw (P.awt f).length z) = ag.iw ((awH P a).awt (aH P a f)).length (wk P a aj f z):=ag.lA _ _
lemma xf (P:aa) (a:P.awF) (aj:P.af) (f:P.aV) (i:Fin (P.awt f).length) (t:I) :eV P a aj f (ag.awG i t) = ag.iw ((awH P a).awt (aH P a f)).length (Circle.exp (2*Real.pi / ((awH P a).awt (aH P a f)).length * (((ga P a f).take i).sum + (ga P a f).get (Fin.cast (l0 P a f).symm i) *
        (t:ℝ)))):=by change eV P a aj f (ag.iw _ (Circle.exp (ag.cl i t)))=_;rw [ahZ,ag.cl,mul_div_right_comm];congr 1;simpa only [wk,l0,tA,ava] using eX.jv (ga P a f) (wj P a f) (afe P a f aj) (Fin.cast (l0 P a f).symm i) t
lemma pV (P:aa) (a:P.awF) (aj:P.af) (f:P.aV) (i:Fin (P.awt f).length) (t:I) (j:Fin ((awH P a).awt (aH P a f)).length) (s:I) (h:(((ga P a f).take i).sum:ℝ)+bW a ((P.awt f).get i)*(t:ℝ) = j+s) :
  eV P a aj f (ag.awG i t)=ag.awG j s:=by rw [xf,tB,h,←mul_div_right_comm]; rfl
lemma zj (P:aa) (a:P.awF) (aj:P.af) (f:P.aV) (i:Fin (P.awt f).length) (hnot:ai ((P.awt f).get i)≠a) (t:I) :eV P a aj f (ag.awG i t) =
   ag.awG (yu P a f i) t:=pV P a aj f i t _ t (by rw [(abL a _).2 hnot]; simp)
def l2 (t:I) (h:(t:ℝ)≤1 / 2) :I:=⟨2*(t:ℝ),mul_nonneg (by norm_num) t.property.1,by linarith⟩
def lk (t:I) (h:1 / 2≤(t:ℝ)) :I:=⟨2*(t:ℝ) - 1,by linarith,by linarith [t.property.2]⟩
@[simp]
lemma aqI (t:I) (h:(t:ℝ)≤1 / 2) :(l2 t h:ℝ)=2*(t:ℝ):=rfl
@[simp]
lemma aqu (t:I) (h:1 / 2≤(t:ℝ)) :(lk t h:ℝ)=2*(t:ℝ) - 1:=rfl
lemma adv (P:aa) (a:P.awF) (aj:P.af) (f:P.aV) (i:Fin (P.awt f).length) (l1:ai ((P.awt f).get i)=a) (t:I) (ht:(t:ℝ)≤1 / 2) :eV P a aj f (ag.awG i t) = ag.awG (yu P a f i)
    (l2 t ht):=pV P a aj f i t _ _ (by rw [(lS a _).2 l1]; simp)
lemma acA (P:aa) (a:P.awF) (aj:P.af) (f:P.aV) (i:Fin (P.awt f).length) (l1:ai ((P.awt f).get i)=a) (t:I) (ht:1 / 2≤(t:ℝ)) :eV P a aj f (ag.awG i t) = ag.awG (adZ P a f i l1)
    (lk t ht):=pV P a aj f i t _ _ (by rw [(lS a _).2 l1]; simp)
lemma g9 (P:aa) (a:P.awF) (aj:P.af) (o:P.ar) (hnot:o.awY≠a) (t:I) :bw P a aj ((P.ba o).ca t) = ((awH P a).ba (dh P a ⟨o,rr a o.aL⟩)).ca t:=aw9 (Sigma.mk _) (zj P a aj _ _ hnot t)
lemma jk (P:aa) (a:P.awF) (aj:P.af) (o:P.ar) (l1:o.awY=a) (t:I) (ht:(t:ℝ)≤1 / 2) :bw P a aj ((P.ba o).ca t) = ((awH P a).ba (dh P a ⟨o,rr a o.aL⟩)).ca (l2 t ht):=aw9 (Sigma.mk _) (adv P a aj _ _ l1 t ht)
lemma i6 (P:aa) (a:P.awF) (aj:P.af) (o:P.ar) (l1:o.awY=a) (t:I) (ht:1 / 2≤(t:ℝ)) :bw P a aj ((P.ba o).ca t) = ((awH P a).ba (dh P a ⟨o,aff a o.aL l1⟩)).ca (lk t ht):=aw9 (Sigma.mk _) (acA P a aj _ _ l1 t ht)
@[simp]
lemma arF {P:aa} (a:P.awF) (al:P.aC) (b5:al.awv.aL=al.aww.aL) (k:Fin (bW a al.aww.aL)) :(sk a al b5 k).val=k.val:=rfl
@[simp]
lemma apR {P:aa} (a:P.awF) (al:P.aC) (b5:al.awv.aL=al.aww.aL.flip) (k:Fin (bW a al.aww.aL)) :(jM a al b5 k).val =
   bW a al.aww.aL - (k.val+1):=by rfl
lemma ah0 (t:I) (ht:(t:ℝ)≤1 / 2) :σ (l2 t ht) =
   lk (σ t) (by
    change 1 / 2≤1 - (t:ℝ);linarith):=by ext; simp [l2,lk]; ring
lemma ahl (t:I) (ht:1 / 2≤(t:ℝ)) :σ (lk t ht) =
   l2 (σ t) (by
    change 1 - (t:ℝ)≤1 / 2;linarith):=by ext; simp [l2,lk]; ring
lemma afg (P:aa) (a:P.awF) (aF:(awH P a).af) (al:P.aC) (b5:al.awv.aL=al.aww.aL) (k:Fin (bW a al.aww.aL)) (u:I) :(awH P a).bo aF (((awH P a).ba (dh P a ⟨al.aww,k⟩)).ca u) (((awH P a).ba (dh P a ⟨al.awv,sk a al b5 k⟩)).ca u):=aP.gy _ (ds aF (mR P a al b5 k)) u
lemma ab7 (P:aa) (a:P.awF) (aF:(awH P a).af) (al:P.aC) (b5:al.awv.aL=al.aww.aL.flip) (k:Fin (bW a al.aww.aL)) (u:I) :(awH P a).bo aF (((awH P a).ba (dh P a ⟨al.aww,k⟩)).ca u) (((awH P a).ba (dh P a ⟨al.awv,jM a al b5 k⟩)).ca (σ u)):=aP.gy _ (ds aF (kJ P a al b5 k)) u
lemma ju (P:aa) (a:P.awF) (aj:P.af) (al:P.aC) (t:I) :(awH P a).bo (fZ P a aj) (bw P a aj (al.ao.aww.ca t)) (bw P a aj (al.ao.awv.ca
     (al.ao.parameter t))):=by have he:=aC.qV al;have hc:=al.awC;simp only [aP.br.parameter,aC.ao];cases hd:al.awy<;>simp only [hd] at hc<;>simp only [aP.eD.aje,aP.eD.j0]<;>by_cases hs:al.aww.awY=a<;>[by_cases ht:(t:ℝ)≤1 / 2; skip; by_cases ht:(t:ℝ)≤1 / 2; skip]<;>[rw [jk _ _ _ _ hs t ht,jk _ _ _ _ (he.trans hs) t ht]; rw [i6 _ _ _ _ hs t (by linarith),i6 _ _ _ _ (he.trans hs) t (by linarith)]; rw [g9 _ _ _ _ hs t,g9 _ _ _ _ (he▸hs) t]; rw [jk _ _ _ _ hs t ht,i6 _ _ _ _ (he.trans hs) _ (by simp; linarith),←ah0 t ht,show aff a _ (he.trans hs)=jM a al hc (rr a _) from aq8 (by simp [(lS a _).2 hs,rr,aff])]; rw [i6 _ _ _ _ hs t (by linarith),jk _ _ _ _ (he.trans hs) _ (by simp; linarith),←ahl t (by linarith),show rr a _=jM a al hc (aff a _ hs) from aq8 (by simp [(lS a _).2 hs,rr,aff])]; rw [g9 _ _ _ _ hs t,g9 _ _ _ _ (he▸hs),show rr a _=jM a al hc (rr a _) from aq8 (by simp [(abL a _).2 hs,rr])]]<;>first | exact ab7 P a _ al hc .. | exact afg P a _ al hc ..
lemma afh (P:aa) (a:P.awF) :Fintype.card (eC P a) =
   Fintype.card (awH P a).ar:=by
 simp only [eC,ar,Fintype.card_sigma,Fintype.card_fin];rw [Fintype.sum_sigma];refine (Finset.sum_congr rfl fun f _=>?_).trans (avs (aH P a) _ _ (tA P a))
 rw [←avj]; congr 1; ext i; simp [ga]
def zQ (P:aa) (a:P.awF) :eC P a ≃ (awH P a).ar:=
 Equiv.ofBijective (dh P a)
  ((atk _).mpr ⟨ox P a,afh P a⟩)
@[simp]
lemma adw (P:aa) (a:P.awF) (p:eC P a) :zQ P a p=dh P a p:=rfl
def mi {n:ℕ} (a:Fin n):Fin (n+1)→Fin n:=Fin.lastCases a id
@[simp]
lemma aoa {n:ℕ} (a e:Fin n) :
  mi a e.castSucc=e:=by simp [mi]
@[simp]
lemma ans {n:ℕ} (a:Fin n) :
  mi a (a5 n)=a:=by simp [mi,a5]
lemma yw {n:ℕ} (a:Fin n) (d:ad (Fin n)) (k:Fin (bW a d)) :
  mi a (jL a d k)=ai d:=by obtain ⟨_ | _ | k,hk⟩:=k<;>rcases d with e | e<;>by_cases he:e=a<;>simp [bW,ai,he] at hk<;>simp only [jL,apN,ava]<;>simp [ek,ai,he,gR]
lemma alX {n:ℕ} (a:Fin n) {d e:ad (Fin n)} {k:Fin (bW a d)} {l:Fin (bW a e)} (h:jL a d k=jL a e l) :
  ai d=ai e:=by simpa only [yw] using aw9 (mi a) h
lemma abj {n:ℕ} (a:Fin n) (d:ad (Fin n)) :
  Function.Injective (jL a d):=by intro k l h;obtain ⟨_ | _ | k,hk⟩:=k<;>obtain ⟨_ | _ | l,hl⟩:=l<;>rcases d with e | e<;>by_cases he:e=a<;>simp [bW,ai,he] at hk hl<;>simp only [jL,apN,ava] at h ⊢<;>simp [ek,ai,he,fl,(fl a).symm] at h ⊢
lemma agM (P:aa) (a:P.awF) (p:eC P a) :(dh P a p).awY =
   jL a p.1.aL p.2:=by rw [ar.awY,iS];rfl
lemma aha (P:aa) (a:P.awF) (p q:eC P a) (auP:p.1=q.1) (iK :jL a p.1.aL p.2 = jL a q.1.aL q.2) :
  p=q:=by rcases p with ⟨o,k⟩; rcases q with ⟨o',l⟩; cases auP; cases abj a o.aL iK; rfl
lemma alY (P:aa) (a:P.awF) {o o':P.ar} (h:o=o') (k:Fin (bW a o'.aL)) :
  (⟨o,h.symm▸k⟩:eC P a)=⟨o',k⟩:=by cases h;rfl
lemma aC.abk {P:aa} (p q:P.aC) (mQ:p.aww=q.aww) (zc:p.awv=q.awv) :
  p.awy=q.awy:=by have h1:=p.awC; have h2:=q.awC;rw [mQ,zc] at h1;cases hp:p.awy<;>cases hq:q.awy<;>simp only [hp,hq] at h1 h2<;>first | rfl | (rw [h1] at h2; cases h:q.aww.aL<;>simp [h,ad.flip] at h2)
lemma aC.abl {P:aa} (p q:P.aC) (mQ:p.aww=q.aww) (zc:p.awv=q.awv) (pU:p.awy=q.awy) :
  p=q:=by cases p;cases q;simp_all
lemma ah1 {Q:aa}
  (aF:Q.af) (p q:Q.aC) (h:p.aww=q.aww):p=q:=by obtain ⟨_,_,hu⟩:=aF.nB p.aww p.cK;have ht:p.awv=q.awv:=(hu _ ⟨p.cC,aC.qV p⟩).trans (hu _ ⟨h▸q.cC,h▸aC.qV q⟩).symm;exact aC.abl p q h ht (aC.abk p q h ht)
lemma agN (P:aa) (a:P.awF) (aj:P.af) (q:(awH P a).aC) :(∃ (r:P.aC) (_hdirection:r.awy=.same) (b5:r.awv.aL=r.aww.aL) (k:Fin (bW a r.aww.aL)),q=mR P a r b5 k) ∨ (∃ (r:P.aC) (_hdirection:r.awy=.awK) (b5:r.awv.aL=r.aww.aL.flip) (k:Fin (bW a r.aww.aL)),
    q=kJ P a r b5 k):=by obtain ⟨⟨o,k⟩,hps⟩:=(zQ P a).surjective q.aww;rw [adw] at hps;obtain ⟨r,rfl⟩:=aj.u8 o fun hb=>q.cK (by rw [←hps,agM]; exact (q9 P a o.aL k).2 hb);have hc:=r.awC;cases hd:r.awy<;>simp only [hd] at hc<;>[left; right]<;>exact ⟨r,hd,hc,k,ah1 (fZ P a aj) _ _ hps.symm⟩
lemma aem {n:ℕ} (a:Fin n) (d:ad (Fin n)) :
  0 < bW a d:=by unfold bW;split<;>omega
def fR {n:ℕ} (a:Fin n) (d:ad (Fin n)) (k:Fin (bW a d)) (u:I):I:=
 ⟨((k:ℝ)+(u:ℝ)) / bW a d,
  div_nonneg (by simp [u.2.1,add_nonneg]) (by simp),by rw [div_le_one (by exact_mod_cast aem a d)]; linarith [u.2.2,(by exact_mod_cast k.isLt:(k:ℝ)+1≤bW a d)]⟩
@[simp]
lemma ajn {n:ℕ} (a:Fin n) (d:ad (Fin n)) (k:Fin (bW a d)) (u:I) :(fR a d k u:ℝ) = ((k:ℝ)+(u:ℝ)) / bW a d:=rfl
lemma aen (P:aa) (a:P.awF) (aj:P.af) (f:P.aV) (i:Fin (P.awt f).length) (k:Fin (bW a ((P.awt f).get i))) (u:I) :eV P a aj f (ag.awG i (fR a ((P.awt f).get i) k u)) =
   ag.awG (xe P a f i k) u:=pV P a aj f i _ _ _ (by
  rw [ajn,mul_div_cancel₀ _ (by simp [(aem a _).ne'])]; simp [add_assoc])
lemma xV (P:aa) (a:P.awF) (aj:P.af) (p:eC P a) (u:I) :bw P a aj ((P.ba p.1).ca (fR a p.1.aL p.2 u)) = ((awH P a).ba (dh P a p)).ca u:=aw9 (Sigma.mk _) (aen P a aj _ _ _ u)
lemma o0 (P:aa) (a:P.awF) (aj:P.af) (p:eC P a) (u:I) :(bw P a aj).symm (((awH P a).ba (dh P a p)).ca u) = (P.ba p.1).ca
    (fR a p.1.aL p.2 u):=by rw [Homeomorph.symm_apply_eq,xV]
lemma xH {n:ℕ} (a:Fin n) {d₁ d₂:ad (Fin n)} (h:d₂=d₁) (k:Fin (bW a d₁)) (u:I) :fR a d₂ (Fin.cast (aw9 (bW a) h.symm) k) u =
   fR a d₁ k u:=by subst d₂;rfl
lemma acB {n:ℕ} (a:Fin n) (d:ad (Fin n)) (k:Fin (bW a d)) (u:I) :fR a d.flip (th a d k) (σ u) =
   σ (fR a d k u):=by ext;simp [th,awu k.isLt];field_simp [(aem a d).ne'];ring
lemma aac {P:aa} (a:P.awF) (al:P.aC) (b5:al.awv.aL=al.aww.aL) (k:Fin (bW a al.aww.aL)) (u:I) :fR a al.awv.aL (sk a al b5 k) u = fR a al.aww.aL k u:=xH a b5 k u
lemma xg {P:aa} (a:P.awF) (al:P.aC) (b5:al.awv.aL=al.aww.aL.flip) (k:Fin (bW a al.aww.aL)) (u:I) :fR a al.awv.aL (jM a al b5 k) (σ u) = σ (fR a al.aww.aL k u):=(xH a b5 _ _).trans (acB a _ k u)
lemma pF (P:aa) (a:P.awF) (aj:P.af) (al:P.aC) (pU:al.awy=.same) (b5:al.awv.aL=al.aww.aL) (k:Fin (bW a al.aww.aL)) (u:I) :P.bo aj ((bw P a aj).symm ((mR P a al b5 k).ao.aww.ca u)) ((bw P a aj).symm ((mR P a al b5 k).ao.awv.ca
     ((mR P a al b5 k).ao.parameter u))):=by simpa [aC.ao,aP.br.parameter,mR,o0,aac,pU] using aP.gy al.ao (ds aj al) (fR a al.aww.aL k u)
lemma oy (P:aa) (a:P.awF) (aj:P.af) (al:P.aC) (pU:al.awy=.awK) (b5:al.awv.aL=al.aww.aL.flip) (k:Fin (bW a al.aww.aL)) (u:I) :P.bo aj ((bw P a aj).symm ((kJ P a al b5 k).ao.aww.ca u)) ((bw P a aj).symm ((kJ P a al b5 k).ao.awv.ca
     ((kJ P a al b5 k).ao.parameter u))):=by simpa [aC.ao,aP.br.parameter,kJ,o0,xg,pU,aP.eD.j0] using aP.gy al.ao (ds aj al) (fR a al.aww.aL k u)
lemma hK (P:aa) (a:P.awF) (aj:P.af) (al:(awH P a).aC) (t:I) :P.bo aj ((bw P a aj).symm (al.ao.aww.ca t)) ((bw P a aj).symm (al.ao.awv.ca
     (al.ao.parameter t))):=by rcases agN P a aj al with ⟨r,h,hc,k,rfl⟩ | ⟨r,h,hc,k,rfl⟩;exacts [pF P a aj r h hc k t,oy P a aj r h hc k t]
lemma tC {α β:Type*} {r:α→α→Prop} {s:β→β→Prop} (f:α→β) (h:∀ x y,r x y→Relation.EqvGen s (f x) (f y)) {x y:α} (c8:Relation.EqvGen r x y) :
  Relation.EqvGen s (f x) (f y):=by
 induction c8 with
 | rel _ _ hr=>exact h _ _ hr
 | refl=>exact .refl _
 | symm _ _ _ ih=>exact .symm _ _ ih
 | trans _ _ _ _ _ h1 h2=>exact .trans _ _ _ h1 h2
lemma nC (P:aa) (a:P.awF) (aj:P.af) {x y:P.aJ} (c8:P.bo aj x y) :(awH P a).bo (fZ P a aj)
   (bw P a aj x) (bw P a aj y):=tC _ (by rintro _ _ ⟨_,⟨p,rfl⟩,t⟩; exact ju P a aj p t) c8
lemma k4 (P:aa) (a:P.awF) (aj:P.af) {x y:(awH P a).aJ} (c8 :(awH P a).bo (fZ P a aj) x y) :P.bo aj ((bw P a aj).symm x)
   ((bw P a aj).symm y):=tC _ (by rintro _ _ ⟨_,⟨p,rfl⟩,t⟩; exact hK P a aj p t) c8
lemma ly (P:aa) (a:P.awF) (aj:P.af) (x y:P.aJ) :P.bo aj x y ↔ (awH P a).bo (fZ P a aj)
    (bw P a aj x) (bw P a aj y):=⟨nC P a aj,fun h=>by simpa using k4 P a aj h⟩
def nD (P:aa) (a:P.awF) (aj:P.af) :P.aX aj ≃ₜ (awH P a).aX (fZ P a aj):=
 aP.sa (bw P a aj)
  (ly P a aj)
lemma cH (P:aa) (a:P.awF) (aj:P.af) :P.b3 (awH P a) aj (fZ P a aj):=⟨nD P a aj⟩
end P1
lemma gG.j3 :gG.et:=fun ⟨a,⟨e⟩⟩ aj aF=>(P1.cH _ a aj).trans (e.cH _ aF)
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
open Complex
open Metric Bornology Filter Set
open scoped Topology
namespace bc
def eY (z:ℂ):ℝ:=max |z.re| |z.im|
@[simp]
lemma aul:eY 0=0:=by simp [eY]
lemma akG (z:ℂ):0≤eY z:=le_max_of_le_left (abs_nonneg z.re)
lemma gl (z:ℂ):|z.re|≤eY z:=le_max_left _ _
lemma iz (z:ℂ):|z.im|≤eY z:=le_max_right _ _
lemma alv {z:ℂ}:eY z=0↔z=0:=by simp [eY,Complex.ext_iff,le_antisymm_iff]
lemma agO {z:ℂ} (hz:z≠0):0 < eY z:=(akG z).lt_of_ne fun h↦hz ((alv.mp h.symm))
lemma aon (z:ℂ):eY z≤‖z‖:=max_le (abs_re_le_norm z) (abs_im_le_norm z)
lemma abM (c:ℝ) (hc:0≤c) (z:ℂ) :
  eY (c • z)=c*eY z:=by simp [eY,abs_mul,abs_of_nonneg hc,mul_max_of_nonneg _ _ hc]
lemma apa (z w:ℂ) :eY (z+w)≤eY z+eY w:=max_le ((abs_add_le _ _).trans (add_le_add (gl z) (gl w)))
  ((abs_add_le _ _).trans (add_le_add (iz z) (iz w)))
lemma agu (z:ℂ) {r:ℝ} (hr:0 < r) :
  eY (z / r)=eY z / r:=by simp [eY,abs_div,abs_of_pos hr,max_div_div_right hr.le]
lemma af1 (z:ℂ) :
  ‖z‖≤Real.sqrt 2*eY z:=by
 rw [←sq_le_sq₀ (axg _) (by positivity [akG z]),Complex.sq_norm,asi,mul_pow,avP zero_le_two]
 nlinarith [sq_le_sq' (abs_le.1 (gl z)).1 (abs_le.1 (gl z)).2,sq_le_sq' (abs_le.1 (iz z)).1 (abs_le.1 (iz z)).2]
def dm:Set ℂ:={z | eY z≤1}
def awt:Set ℂ:={z | eY z=1}
lemma agv:Continuous eY:=by unfold eY; fun_prop
lemma acC:IsClosed dm:=isClosed_le agv axc
lemma afi :
  Metric.ball (0:ℂ) 1⊆dm:=by intro z hz;rw [Metric.mem_ball,axd] at hz;exact (aon z).trans hz.le
lemma aj5:dm∈nhds (0:ℂ):=
 Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one)
  afi
lemma apb:Convex ℝ dm:=by intro x hx y hy a b ha hb hab;have:=apa (a • x) (b • y);rw [abM a ha,abM b hb] at this;exact this.trans (by nlinarith [show eY x≤1 from hx,show eY y≤1 from hy])
lemma ahm:IsBounded dm:=(Metric.isBounded_iff_subset_closedBall 0).2 ⟨_,fun z hz=>by simpa using (af1 z).trans (mul_le_of_le_one_right (avI 2) hz)⟩
lemma ahn:(interior dm).Nonempty:=⟨0,mem_interior_iff_mem_nhds.mpr aj5⟩
lemma ant :
  interior dm={z | eY z < 1}:=by
 have:dm=equivRealProdCLM.toHomeomorph ⁻¹' closedBall 0 1:=by ext; simp [dm,eY,Prod.norm_def]
 rw [this,←Homeomorph.preimage_interior,interior_closedBall _ one_ne_zero]; ext; simp [eY,Prod.norm_def]
lemma anu :
  frontier dm=awt:=by rw [frontier,acC.closure_eq,ant];ext z;simp [dm,awt,le_antisymm_iff]
def g1 (z:ℂ) (_hz:z≠0):ℂ:=z / eY z
lemma ah2 (z:ℂ) (hz:z≠0) :
  eY (g1 z hz)=1:=by rw [g1,agu z (agO hz),div_self (agO hz).ne']
def l3:Circle≃ₜawt where
 toFun z:=⟨g1 z z.coe_ne_zero,
  ah2 z z.coe_ne_zero⟩
 invFun z:=
  ⟨z.1 / ‖z.1‖,by
   have hz0:z.1≠0:=by
    intro h
    have:=z.2
    simp [awt,h,eY] at this
   have agG:‖z.1 / (‖z.1‖:ℂ)‖=1:=by
    rw [norm_div,norm_real,avJ,abs_norm,
     div_self (norm_ne_zero_iff.mpr hz0)]
   simpa [Submonoid.unitSphere,mem_sphere_zero_iff_norm] using agG⟩
 left_inv:=by
  intro z
  apply avx
  change
   (g1 (z:ℂ) z.coe_ne_zero) /
     ‖g1 (z:ℂ) z.coe_ne_zero‖ =
    z
  have hm:0 < eY (z:ℂ):=agO z.coe_ne_zero
  have agG :
    ‖g1 (z:ℂ) z.coe_ne_zero‖ =
     1 / eY (z:ℂ):=by
   rw [g1,norm_div,norm_real,avJ,
    abs_of_pos hm,z.norm_coe]
  rw [agG,g1]
  push_cast
  field_simp [hm.ne']
 right_inv:=by
  intro z
  apply abN
  have hz0:z.1≠0:=by
   intro hz
   have:=z.2
   simp [awt,hz,eY] at this
  have hn:0 < ‖z.1‖:=norm_pos_iff.mpr hz0
  have hm:eY z.1=1:=z.2
  change
   (z.1 / (‖z.1‖:ℂ)) /
     (eY (z.1 / (‖z.1‖:ℂ)):ℂ) =
    z.1
  have auQ :
    eY (z.1 / ‖z.1‖)=1 / ‖z.1‖:=by
   rw [agu z.1 hn,hm]
  rw [auQ]
  push_cast
  field_simp [hn.ne']
 continuous_toFun:=by
  apply axa.2
  change Continuous (fun z:Circle↦(z:ℂ) / eY (z:ℂ))
  exact axb.div₀
   (atW.comp
    (agv.comp axb))
   fun z↦awg.mpr
    (agO (Circle.coe_ne_zero z)).ne'
 continuous_invFun:=by
  apply axa.2
  change Continuous (fun z:awt↦z.1 / ‖z.1‖)
  exact axb.div₀
   (atW.comp axb.norm)
   fun z↦awg.mpr <| by
    intro h
    have hz0:z.1=0:=norm_eq_zero.mp h
    have:=z.2
    simp [awt,hz0,eY] at this
lemma mj (z:Circle) :(l3 z).1 = g1 z z.coe_ne_zero:=rfl
lemma oz :∃ h:ℂ≃ₜℂ,h '' dm=Metric.closedBall 0 1 ∧
   h '' awt=Metric.sphere 0 1:=by
 obtain ⟨h,_hinterior,asX,asj⟩:=
  exists_homeomorph_image_interior_closure_frontier_eq_unitBall
   apb ahn ahm
 refine ⟨h,?_,?_⟩
 ·simpa only [acC.closure_eq] using asX
 ·simpa only [anu] using asj
def cG:ℂ≃ₜℂ:=Classical.choose oz
lemma qd :cG '' dm=Metric.closedBall 0 1:=(aix oz).1
lemma px :cG '' awt=Metric.sphere 0 1:=(aix oz).2
def wm (n:ℕ) :
  dm≃ₜag n where
 toFun z:=
  ⟨cG z.1,by
   rw [←qd];exact ⟨z.1,z.2,rfl⟩⟩
 invFun z:=
  ⟨cG.symm z.val,by
   have hz :
     cG
       (cG.symm z.val) ∈
      cG '' dm:=by rw [qd];simpa using z.property
   rcases hz with ⟨w,hw,heq⟩;exact cG.injective heq.symm▸hw⟩
 left_inv:=by intro z;apply abN;exact cG.symm_apply_apply z.1
 right_inv:=by intro z;apply ag.ext;exact cG.apply_symm_apply z.val
 continuous_toFun:=by apply axa.2;exact cG.continuous.comp axb
 continuous_invFun:=by apply axa.2;exact cG.symm.continuous.comp ag.continuous_val
def yx :
  awt≃ₜCircle where
 toFun z:=
  ⟨cG z.1,by
   change cG z.1∈Metric.sphere 0 1;rw [←px];exact ⟨z.1,z.2,rfl⟩⟩
 invFun z:=
  ⟨cG.symm z,by
   have hz :
     cG (cG.symm z) ∈
      cG '' awt:=by rw [px];simp [Submonoid.unitSphere,avz]
   rcases hz with ⟨w,hw,heq⟩;exact cG.injective heq.symm▸hw⟩
 left_inv:=by intro z;apply abN;exact cG.symm_apply_apply z.1
 right_inv:=by intro z;apply avx;exact cG.apply_symm_apply z
 continuous_toFun:=by apply axa.2;exact cG.continuous.comp axb
 continuous_invFun:=by apply axa.2;exact cG.symm.continuous.comp axb
def gz:C(awt,dm) where
 toFun z:=⟨z.1,z.2.le⟩
 continuous_toFun:=axa.2 axb
lemma adx (n:ℕ) (z:awt) :wm n (gz z) = ag.iw n (yx z):=ag.ext rfl
def oA {n:ℕ} (b:Circle≃ₜawt) :ag n≃ₜdm:=
 (ag.pE (b.trans yx)).trans
  (wm n).symm
lemma j4 {n:ℕ} (b:Circle≃ₜawt) (z:Circle) :oA b (ag.iw n z) =
   gz (b z):=by apply (wm n).injective;rw [oA,ani,aud,ag.lA,adx];rfl
def fw (l:ℕ):List ℕ:=List.replicate l 3++[l]
def gm (r:ℕ):List ℕ:=r::List.replicate r 3
lemma ah3 (l:ℕ) :
  (fw l).length=l+1:=by simp [fw]
lemma ah4 (r:ℕ) :
  (gm r).length=r+1:=by simp [gm]
@[simp]
lemma arG (l:ℕ) :
  (fw l).sum=4*l:=by simp [fw];omega
@[simp]
lemma arH (r:ℕ) :
  (gm r).sum=4*r:=by simp [gm];omega
lemma rt {l:ℕ} (hl:0 < l) :
  eX.Positive (fw l):=by simp [eX.Positive,fw]; omega
lemma ru {r:ℕ} (hr:0 < r) :
  eX.Positive (gm r):=by simp [eX.Positive,gm]; omega
lemma s6 {l:ℕ} (_hl:0 < l) :
  fw l≠[]:=by simp [fw]
lemma s7 {r:ℕ} (_hr:0 < r) :
  gm r≠[]:=by simp [gm]
def aiu:Circle≃ₜCircle:=Homeomorph.mulLeft (Circle.exp (Real.pi / 4))
def fF (l:ℕ) (hl:0 < l) :Circle≃ₜawt:=
 (eX.kP (fw l) (rt hl) (s6 hl)).trans
  (aiu.trans l3)
def hM (r:ℕ) (hr:0 < r) :Circle≃ₜawt:=
 (eX.kP (gm r) (ru hr) (s7 hr)).trans
  ((Homeomorph.inv Circle).trans (aiu.trans l3))
lemma agP {θ:ℝ} (hθ:θ∈Set.Icc (-(Real.pi / 4)) (Real.pi / 4)) :
  |Real.sin θ|≤Real.cos θ:=by have:=at0;exact abs_le_of_sq_le_sq (by nlinarith [Real.cos_sq_add_sin_sq θ,Real.cos_two_mul θ,Real.cos_nonneg_of_mem_Icc (x:=2*θ) ⟨by linarith [hθ.1],by linarith [hθ.2]⟩]) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1],by linarith [hθ.2]⟩)
lemma qG {θ:ℝ} (hθ:θ∈Set.Icc (-(Real.pi / 4)) (Real.pi / 4)) :
  (g1 (Circle.exp θ) (Circle.exp θ).coe_ne_zero).re=1:=by
 have:=at0;have hc:=Real.cos_pos_of_mem_Ioo (x:=θ) ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
 rw [g1,Complex.div_ofReal_re];simp [eY,abs_of_pos hc,max_eq_left (agP hθ),hc.ne',auh,aui]
lemma apc (l:ℕ) :
  (fw l).take l=List.replicate l 3:=by simp [fw]
lemma apA (l:ℕ) :(fw l).get
    ⟨l,by simp only [ah3]; omega⟩=l:=by simp [fw]
lemma apB (r:ℕ) :(gm r).get
    ⟨0,by simp only [ah4]; omega⟩=r:=by simp [gm]
lemma ady (l:ℕ) (hl:0 < l) (t:I) :eX.kP (fw l) (rt hl) (s6 hl) (Circle.exp (ag.cl (Fin.last l) t)) = Circle.exp (2*Real.pi / (4*l) *
     (3*l+l*(t:ℝ))):=by convert eX.jv _ (rt hl) (s6 hl) ⟨l,by simp [fw]⟩ t using 3<;>simp [fw,ag.cl]<;>ring
lemma adz (r:ℕ) (hr:0 < r) (t:I) :eX.kP (gm r) (ru hr) (s7 hr) (Circle.exp (ag.cl (0:Fin (r+1)) t)) = Circle.exp
    (2*Real.pi / (4*r)*(r*(t:ℝ))):=by convert eX.jv _ (ru hr) (s7 hr) ⟨0,by simp [gm]⟩ t using 3<;>simp [gm,ag.cl]<;>ring
lemma kl (l:ℕ) (hl:0 < l) (t:I) :fF l hl (Circle.exp (ag.cl (Fin.last l) t)) = l3 (Circle.exp
     (-(Real.pi / 4)+Real.pi / 2*(t:ℝ))):=by rw [fF,ani,ani,ady l hl];have:(l:ℝ)≠0:=Nat.cast_ne_zero.2 hl.ne';exact aw9 _ ((avD _ _).symm.trans (apT.mpr ⟨1,by field_simp; ring⟩))
lemma rQ (r:ℕ) (hr:0 < r) (t:I) :hM r hr (Circle.exp (ag.cl (0:Fin (r+1)) t)) = l3 (Circle.exp
     (Real.pi / 4 - Real.pi / 2*(t:ℝ))):=by rw [hM,ani,ani,ani,adz r hr];have:(r:ℝ)≠0:=Nat.cast_ne_zero.2 hr.ne';exact aw9 _ ((aw9 _ (avU _).symm).trans ((avD _ _).symm.trans (by congr 1; field_simp; ring)))
lemma qe (l r:ℕ) (hl:0 < l) (hr:0 < r) (t:I) :fF l hl (Circle.exp (ag.cl (Fin.last l) t)) = hM r hr (Circle.exp (ag.cl (0:Fin (r+1))
      (σ t))):=by rw [kl,rQ];exact aw9 _ (apT.mpr ⟨0,by simp; ring⟩)
lemma acD (l:ℕ) (hl:0 < l) (t:I) :(fF l hl
   (Circle.exp (ag.cl (Fin.last l) t))).1.re=1:=by rw [kl,mj];exact qG ⟨by nlinarith [t.2.1,at0],by nlinarith [t.2.2,at0]⟩
lemma acE (r:ℕ) (hr:0 < r) (t:I) :(hM r hr (Circle.exp
    (ag.cl (0:Fin (r+1)) t))).1.re=1:=by rw [rQ,mj];exact qG ⟨by nlinarith [t.2.2,at0],by nlinarith [t.2.1,at0]⟩
def cL (l:ℕ) (hl:0 < l) :ag (l+1)≃ₜdm:=oA (fF l hl)
def cM (r:ℕ) (hr:0 < r) :ag (r+1)≃ₜdm:=oA (hM r hr)
@[simp]
lemma ve (l:ℕ) (hl:0 < l) (t:I) :cL l hl (ag.awG (Fin.last l) t) = gz (fF l hl (Circle.exp (ag.cl (Fin.last l) t))):=j4 _ _
@[simp]
lemma vf (r:ℕ) (hr:0 < r) (t:I) :cM r hr (ag.awG (0:Fin (r+1)) t) = gz (hM r hr (Circle.exp (ag.cl (0:Fin (r+1)) t))):=j4 _ _
lemma ml (l r:ℕ) (hl:0 < l) (hr:0 < r) (t:I) :(cL l hl (ag.awG (Fin.last l) t)).1 = (cM r hr (ag.awG (0:Fin (r+1))
     (σ t))).1:=by rw [ve,vf,qe l r hl hr t]
lemma oa (l:ℕ) (hl:0 < l) (t:I) :(cL l hl
   (ag.awG (Fin.last l) t)).1.re=1:=by rw [ve];exact acD l hl t
lemma ob (r:ℕ) (hr:0 < r) (t:I) :(cM r hr
   (ag.awG (0:Fin (r+1)) t)).1.re=1:=by rw [vf];exact acE r hr t
@[simp]
lemma alZ (l:ℕ) (hl:0 < l) :(fF l hl (Circle.exp
    (ag.cl (Fin.last l) 0))).1.im=-1:=by rw [kl,mj,g1,awj];simp only [eY,avt,auh,aui];simp [abs_of_pos (by positivity:(0:ℝ) < √2 / 2)]
@[simp]
lemma amd (l:ℕ) (hl:0 < l) :(fF l hl (Circle.exp
    (ag.cl (Fin.last l) 1))).1.im=1:=by rw [kl,mj,g1,awj,show -(Real.pi / 4)+Real.pi / 2*((1:I):ℝ)=Real.pi / 4 by simp; ring];simp only [eY,avt,auh,aui];simp [abs_of_pos (by positivity:(0:ℝ) < √2 / 2)]
lemma jd (l:ℕ) (hl:0 < l) (z:dm) (hz:z.1.re=1) :∃ t:I,cL l hl
    (ag.awG (Fin.last l) t)=z:=by
 obtain ⟨t,ht⟩:=axi (0:I) 1 (f:=fun t=>(cL l hl (ag.awG (Fin.last l) t)).1.im) (by fun_prop) (show z.1.im∈Icc _ _ by simpa [gz] using abs_le.1 (iz z.1 |>.trans z.2))
 exact ⟨t,abN (ate ((oa l hl t).trans hz.symm) ht)⟩
lemma l4 (r:ℕ) (hr:0 < r) (z:dm) (hz:z.1.re=1) :∃ t:I,cM r hr
    (ag.awG (0:Fin (r+1)) t)=z:=by obtain ⟨t,ht⟩:=jd r hr z hz;exact ⟨σ t,abN ((ml r r hr hr t).symm.trans (aw9 Subtype.val ht))⟩
def f9:C(dm,dm) where
 toFun z:=
  ⟨Complex.mk ((z.1.re - 1) / 2) z.1.im,by
   change max |(z.1.re - 1) / 2| |z.1.im|≤1;have hre:=gl z.1 |>.trans z.2;have him:=iz z.1 |>.trans z.2;rw [abs_le] at hre him;apply max_le
   ·rw [abs_le];constructor<;>linarith [hre.1,hre.2]
   ·exact (abs_le.mpr him)⟩
 continuous_toFun:=by
  apply axa.2;change Continuous (fun z:dm ↦Complex.mk ((z.1.re - 1) / 2) z.1.im)
  have hre:Continuous (fun z:dm↦(z.1.re - 1) / 2):=by fun_prop
  have him:Continuous (fun z:dm↦z.1.im):=awk.comp axb
  convert
   (atW.comp hre).add
    ((atW.comp him).mul
     (axc:Continuous (fun _:dm↦Complex.I))) using 1
  funext z;apply ate<;>simp
def fJ:C(dm,dm) where
 toFun z:=
  ⟨Complex.mk ((1 - z.1.re) / 2) z.1.im,by
   change max |(1 - z.1.re) / 2| |z.1.im|≤1;have hre:=gl z.1 |>.trans z.2;have him:=iz z.1 |>.trans z.2;rw [abs_le] at hre him;apply max_le
   ·rw [abs_le];constructor<;>linarith [hre.1,hre.2]
   ·exact (abs_le.mpr him)⟩
 continuous_toFun:=by
  apply axa.2;change Continuous (fun z:dm ↦Complex.mk ((1 - z.1.re) / 2) z.1.im)
  have hre:Continuous (fun z:dm↦(1 - z.1.re) / 2):=by fun_prop
  have him:Continuous (fun z:dm↦z.1.im):=awk.comp axb
  convert
   (atW.comp hre).add
    ((atW.comp him).mul
     (axc:Continuous (fun _:dm↦Complex.I))) using 1
  funext z;apply ate<;>simp
@[simp]
lemma abm (z:dm) :(f9 z).1.re=(z.1.re - 1) / 2:=rfl
@[simp]
lemma asY (z:dm) :(f9 z).1.im=z.1.im:=rfl
@[simp]
lemma aad (z:dm) :(fJ z).1.re=(1 - z.1.re) / 2:=rfl
@[simp]
lemma asK (z:dm) :(fJ z).1.im=z.1.im:=rfl
lemma zR:Function.Injective f9:=fun z w h=>abN (ate (by have:=aw9 (fun q:dm↦q.1.re) h; simp at this; linarith) (aw9 (fun q:dm↦q.1.im) h :))
lemma yy:Function.Injective fJ:=fun z w h=>abN (ate (by have:=aw9 (fun q:dm↦q.1.re) h; simp at this; linarith) (aw9 (fun q:dm↦q.1.im) h :))
lemma ah5 (z:dm) :
  (f9 z).1.re≤0:=by have:=(le_abs_self z.1.re).trans (gl z.1 |>.trans z.2); simp; linarith
lemma aho (z:dm) :
  0≤(fJ z).1.re:=by have:=(le_abs_self z.1.re).trans (gl z.1 |>.trans z.2); simp; linarith
lemma t6 (z w:dm) (auR:z.1.re=1) (auS:w.1.re=1) (him:z.1.im=w.1.im) :
  f9 z=fJ w:=by exact abN (ate (by simp [auR,auS]) (by simp [him]))
lemma aaF (z:dm) (hz:z.1.re≤0) :
  ∃ w:dm,f9 w=z:=by have:=abs_le.1 (gl z.1 |>.trans z.2);exact ⟨⟨⟨2*z.1.re+1,z.1.im⟩,max_le (abs_le.2 ⟨by linarith,by linarith⟩) (iz z.1 |>.trans z.2)⟩,abN (ate (by simp) rfl)⟩
lemma aae (z:dm) (hz:0≤z.1.re) :
  ∃ w:dm,fJ w=z:=by have:=abs_le.1 (gl z.1 |>.trans z.2);exact ⟨⟨⟨1 - 2*z.1.re,z.1.im⟩,max_le (abs_le.2 ⟨by linarith,by linarith⟩) (iz z.1 |>.trans z.2)⟩,abN (ate (by simp) rfl)⟩
lemma ab8 (z:dm) :(∃ w:dm,f9 w=z) ∨ (∃ w:dm,fJ w=z):=(le_total z.1.re 0).imp (aaF z) (aae z)
abbrev pW:=Sum dm dm
inductive nm:pW→pW→Prop
 | awN (z w:dm) (hz:z.1.re=1) (hw:w.1.re=1)
   (him:z.1.im=w.1.im) :
   nm (.inl z) (.inr w)
abbrev anv:Setoid pW:=Relation.EqvGen.setoid nm
abbrev acF:=Quotient anv
def ie:pW→dm:=Sum.elim f9 fJ
lemma af2 :Continuous ie:=f9.continuous.sumElim fJ.continuous
lemma zk {x y:pW} (c8:nm x y) :
  ie x=ie y:=by obtain ⟨z,w,hz,hw,him⟩:=c8;exact t6 z w hz hw him
lemma yz {x y:pW} (c8:Relation.EqvGen nm x y) :
  ie x=ie y:=(eq_equivalence.comap ie).eqvGen_iff.1 (Relation.EqvGen.mono (fun _ _=>zk) _ _ c8)
lemma wq (z:dm) :z.1.re≤1:=(le_abs_self z.1.re).trans (gl z.1 |>.trans z.2)
lemma tD (z w:dm) (wL:ie (.inl z)=ie (.inr w)) :
  Relation.EqvGen nm (.inl z) (.inr w):=by
 have h1:=aw9 (fun q:dm↦q.1.re) wL
 simp [ie] at h1;exact .rel _ _ (.awN z w (by linarith [wq z,wq w]) (by linarith [wq z,wq w]) (aw9 (fun q:dm↦q.1.im) wL :))
lemma aeo {x y:pW} (c8:ie x=ie y) :
  Relation.EqvGen nm x y:=by
 rcases x with z | z<;>rcases y with w | w
 ·exact zR c8▸.refl _
 ·exact tD z w c8
 ·exact .symm _ _ (tD w z c8.symm)
 ·exact yy c8▸.refl _
def qH:C(acF,dm) where
 toFun:=Quotient.lift ie fun _ _ c8↦yz c8
 continuous_toFun:=af2.quotient_lift fun _ _ c8 ↦yz c8
@[simp]
lemma ask (x:pW) :qH (@Quotient.mk'' pW anv x) = ie x:=rfl
lemma agQ :
  Function.Injective qH:=by rintro ⟨x⟩ ⟨y⟩ h;exact auE (aeo h)
lemma af3 :
  Function.Surjective qH:=by intro z;rcases ab8 z with ⟨w,hw⟩ | ⟨w,hw⟩;exacts [⟨Quot.mk _ (.inl w),hw⟩,⟨Quot.mk _ (.inr w),hw⟩]
lemma amG:IsCompact dm:=isCompact_iff_isClosed_bounded.mpr ⟨acC,ahm⟩
def aaG:acF≃ₜdm:=by
 letI:CompactSpace dm:=isCompact_iff_compactSpace.mp amG
 let e:acF ≃ dm:=
  Equiv.ofBijective qH
   ⟨agQ,af3⟩
 exact Continuous.homeoOfEquivCompactToT2
  (f:=e) qH.continuous
@[simp]
lemma aoo (q:acF) :aaG q=qH q:=rfl
abbrev c7 (l r:ℕ):=Sum (ag (l+1)) (ag (r+1))
inductive kz (l r:ℕ) (hl:0 < l) (hr:0 < r) :
  c7 l r→c7 l r→Prop
 | awN (z:ag (l+1)) (w:ag (r+1))
   (hz:(cL l hl z).1.re=1)
   (hw:(cM r hr w).1.re=1)
   (him :(cL l hl z).1.im = (cM r hr w).1.im) :
   kz l r hl hr (.inl z) (.inr w)
abbrev anw (l r:ℕ) (hl:0 < l) (hr:0 < r) :Setoid (c7 l r):=Relation.EqvGen.setoid (kz l r hl hr)
abbrev aqJ (l r:ℕ) (hl:0 < l) (hr:0 < r):=Quotient (anw l r hl hr)
def d6 (l r:ℕ) (hl:0 < l) (hr:0 < r) :c7 l r≃ₜpW:=
 Homeomorph.sumCongr
  (cL l hl)
  (cM r hr)
@[simp]
lemma amq (l r:ℕ) (hl:0 < l) (hr:0 < r) (z:ag (l+1)) :d6 l r hl hr (.inl z) = .inl (cL l hl z):=rfl
@[simp]
lemma amr (l r:ℕ) (hl:0 < l) (hr:0 < r) (z:ag (r+1)) :d6 l r hl hr (.inr z) = .inr (cM r hr z):=rfl
lemma aiR (l r:ℕ) (hl:0 < l) (hr:0 < r) {x y:c7 l r} (c8:kz l r hl hr x y) :nm (d6 l r hl hr x)
   (d6 l r hl hr y):=by obtain ⟨z,w,hz,hw,him⟩:=c8;exact .awN _ _ hz hw him
lemma ahp (l r:ℕ) (hl:0 < l) (hr:0 < r) {x y:c7 l r} (c8 :nm (d6 l r hl hr x) (d6 l r hl hr y)) :
  kz l r hl hr x y:=by cases x<;>cases y<;>cases c8;exact .awN _ _ ‹_› ‹_› ‹_›
lemma aj6 (l r:ℕ) (hl:0 < l) (hr:0 < r) (x y:c7 l r) :Relation.EqvGen (kz l r hl hr) x y ↔ Relation.EqvGen nm (d6 l r hl hr x)
    (d6 l r hl hr y):=⟨fun h=>((Relation.EqvGen.is_equivalence _).comap (d6 l r hl hr)).eqvGen_iff.1 (Relation.EqvGen.mono (fun _ _ h=>.rel _ _ (aiR l r hl hr h)) _ _ h),
  fun h=>by simpa [Function.onFun] using ((Relation.EqvGen.is_equivalence _).comap (d6 l r hl hr).symm).eqvGen_iff.1 (Relation.EqvGen.mono (fun _ _ h=>.rel _ _ (ahp l r hl hr (by simpa using h))) _ _ h)⟩
def ajo (l r:ℕ) (hl:0 < l) (hr:0 < r) :aqJ l r hl hr≃ₜdm:=
 (Homeomorph.Quotient.congr (d6 l r hl hr) (aj6 l r hl hr)).trans
  aaG
lemma ag.ahq {n:ℕ} (hn:2≤n) (i:Fin n) :
  Function.Injective (ag.awG i):=by
 intro s t hst;have:=at0;have hn':(2:ℝ)≤n:=by exact_mod_cast hn
 have h:=avS (a:=2*Real.pi*i / n) (b:=2*Real.pi*(i+1) / n) ?_ ?_ ?_ (avx (aw9 ag.val hst))
 ·exact abN (by simpa [ag.cl,awc,(by linarith:(n:ℝ)≠0)] using h)
 ·rw [div_sub_div_same,div_lt_iff₀ (by linarith)]; nlinarith
 all_goals simp only [ag.cl,Set.mem_Icc]; constructor<;>gcongr<;>linarith [s.2.1,s.2.2,t.2.1,t.2.2]
inductive bU (l r:ℕ) :
  c7 l r→c7 l r→Prop
 | awN (t:I) :
   bU l r
    (.inl (ag.awG (Fin.last l) t))
    (.inr (ag.awG (0:Fin (r+1)) (σ t)))
lemma yA (l r:ℕ) (hl:0 < l) (hr:0 < r) {x y:c7 l r} (c8:bU l r x y) :
  kz l r hl hr x y:=by obtain ⟨t⟩:=c8;exact .awN _ _ (oa l hl t) (ob r hr _) (aw9 Complex.im (ml l r hl hr t))
lemma aaH (l r:ℕ) (hl:0 < l) (hr:0 < r) {x y:c7 l r} (c8:kz l r hl hr x y) :
  Relation.EqvGen (bU l r) x y:=by
 obtain ⟨z,w,hz,hw,him⟩:=c8;obtain ⟨t,ht⟩:=jd l hl _ hz;obtain ⟨u,hu⟩:=l4 r hr _ hw;obtain rfl:=(cL l hl).injective ht;obtain rfl:=(cM r hr).injective hu;obtain rfl:u=σ t:=ag.ahq (n:=r+1) (by omega) 0 ((cM r hr).injective (abN (ate (hw.trans (ob r hr _).symm) (him.symm.trans (aw9 Complex.im (ml l r hl hr t))))))
 exact .rel _ _ (.awN t)
lemma agR (l r:ℕ) (hl:0 < l) (hr:0 < r) (x y:c7 l r) :Relation.EqvGen (bU l r) x y ↔
   Relation.EqvGen (kz l r hl hr) x y:=⟨Relation.EqvGen.mono (fun _ _ h=>yA l r hl hr h) _ _,fun h=>(Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Relation.EqvGen.mono (fun _ _ h=>aaH l r hl hr h) _ _ h)⟩
abbrev ct (l r:ℕ) :Setoid (c7 l r):=Relation.EqvGen.setoid (bU l r)
abbrev dL (l r:ℕ):=Quotient (ct l r)
def k7 (l r:ℕ) (hl:0 < l) (hr:0 < r) :dL l r≃ₜdm:=
 (Homeomorph.Quotient.congrRight (agR l r hl hr)).trans
  (ajo l r hl hr)
def fx
  (l:ℕ) (hl:0 < l):C(Set.Icc (0:ℝ) l,dm) where
 toFun s:=
  cL l hl
   (ag.iw (l+1) (Circle.exp (2*Real.pi*s.1 / (l+1))))
 continuous_toFun:=by apply (cL l hl).continuous.comp;apply (ag.iw (l+1)).continuous.comp;apply Circle.exp.continuous.comp;fun_prop
def fy
  (r:ℕ) (hr:0 < r):C(Set.Icc (0:ℝ) r,dm) where
 toFun s:=
  cM r hr
   (ag.iw (r+1) (Circle.exp (2*Real.pi*(1+s.1) / (r+1))))
 continuous_toFun:=by apply (cM r hr).continuous.comp;apply (ag.iw (r+1)).continuous.comp;apply Circle.exp.continuous.comp;fun_prop
@[simp]
lemma m0 (l:ℕ) (hl:0 < l) (s:Set.Icc (0:ℝ) l) :fx l hl s = cL l hl (ag.iw (l+1) (Circle.exp (2*Real.pi*s.1 / (l+1)))):=rfl
@[simp]
lemma m2 (r:ℕ) (hr:0 < r) (s:Set.Icc (0:ℝ) r) :fy r hr s = cM r hr (ag.iw (r+1) (Circle.exp (2*Real.pi*(1+s.1) / (r+1)))):=rfl
lemma vg (l:ℕ) (hl:0 < l) :
  fx l hl ⟨0,by simp⟩=cL l hl (ag.awG (Fin.last l) 1) ∧
  fx l hl ⟨l,by simp⟩=cL l hl (ag.awG (Fin.last l) 0):=by
 have:(l:ℝ)+1≠0:=by positivity
 constructor<;>rw [m0]<;>refine aw9 (cL l hl) (aw9 (ag.iw (l+1)) (apT.mpr ?_));exacts [⟨-1,by simp [ag.cl]; field_simp; ring⟩,⟨0,by simp [ag.cl]⟩]
lemma vh (r:ℕ) (hr:0 < r) :
  fy r hr ⟨0,by simp⟩=cM r hr (ag.awG 0 1) ∧
  fy r hr ⟨r,by simp⟩=cM r hr (ag.awG 0 0):=by
 have:(r:ℝ)+1≠0:=by positivity
 constructor<;>rw [m2]<;>refine aw9 (cM r hr) (aw9 (ag.iw (r+1)) (apT.mpr ?_));exacts [⟨0,by simp [ag.cl]⟩,⟨1,by simp [ag.cl]; field_simp; ring⟩]
lemma i7 (l:ℕ) (hl:0 < l) (s:Set.Icc (0:ℝ) l) :(fx l hl s).1.re=1 ↔
   s.1=0∨s.1=l:=by
 refine ⟨fun hre=>?_,?_⟩
 ·obtain ⟨t,ht⟩:=jd l hl _ hre;obtain ⟨k,hk⟩:=apT.mp (avx (aw9 ag.val ((cL l hl).injective ht.symm)):Circle.exp (2*Real.pi*s.1 / (l+1))=Circle.exp (ag.cl (Fin.last l) t));simp [ag.cl] at hk; field_simp at hk;have:s.1=l+t+k*(l+1):=by nlinarith [at0]
  have:k < 1∧-2 < k:=by constructor<;>[exact_mod_cast (by nlinarith [s.2.2,t.2.1]:(k:ℝ) < 1); exact_mod_cast (by nlinarith [s.2.1,t.2.2]:(-2:ℝ) < k)]
  obtain rfl | rfl:k=-1∨k=0:=by omega
  ·left; push_cast at *; nlinarith [s.2.1,t.2.2]
  ·right; push_cast at *; nlinarith [s.2.2,t.2.1]
 ·rintro (h | h)<;>[obtain rfl:s=⟨0,by simp⟩:=abN h; obtain rfl:s=⟨l,by simp⟩:=abN h]<;>simp only [vg]<;>apply oa l hl
lemma yB (l:ℕ) (hl:0 < l) :
  (fx l hl ⟨0,by constructor<;>positivity⟩).1.im=1:=by rw [(vg l hl).1]; simp [gz]
lemma yC (l:ℕ) (hl:0 < l) :
  (fx l hl ⟨l,by simp⟩).1.im=-1:=by rw [(vg l hl).2]; simp [gz]
lemma uI (l:ℕ) (hl:0 < l) (s:Set.Icc (0:ℝ) l) (hs:(fx l hl s).1.re=1) :
  |(fx l hl s).1.im|=1:=by
 rcases (i7 l hl s).mp hs with h | h
 ·obtain rfl:s=⟨0,by simp⟩:=abN h; rw [yB]; simp
 ·obtain rfl:s=⟨l,by simp⟩:=abN h; rw [yC]; simp
lemma i8 (r:ℕ) (hr:0 < r) (s:Set.Icc (0:ℝ) r) :(fy r hr s).1.re=1 ↔
   s.1=0∨s.1=r:=by
 refine ⟨fun hre=>?_,?_⟩
 ·obtain ⟨t,ht⟩:=l4 r hr _ hre;obtain ⟨k,hk⟩:=apT.mp (avx (aw9 ag.val ((cM r hr).injective ht.symm)):Circle.exp (2*Real.pi*(1+s.1) / (r+1))=Circle.exp (ag.cl (0:Fin (r+1)) t));simp [ag.cl] at hk; field_simp at hk;have:1+s.1=t+k*(r+1):=by nlinarith [at0]
  have:k < 2∧-1 < k:=by constructor<;>[exact_mod_cast (by nlinarith [s.2.2,t.2.1]:(k:ℝ) < 2); exact_mod_cast (by nlinarith [s.2.1,t.2.2]:(-1:ℝ) < k)]
  obtain rfl | rfl:k=0∨k=1:=by omega
  ·left; push_cast at *; nlinarith [s.2.1,t.2.2]
  ·right; push_cast at *; nlinarith [s.2.2,t.2.1]
 ·rintro (h | h)<;>[obtain rfl:s=⟨0,by simp⟩:=abN h; obtain rfl:s=⟨r,by simp⟩:=abN h]<;>simp only [vh]<;>apply ob r hr
lemma yD (r:ℕ) (hr:0 < r) :
  (fy r hr ⟨0,by constructor<;>positivity⟩).1.im=-1:=by rw [(vh r hr).1];simpa [gz] using (aw9 (fun z:awt↦z.1.im) (qe r r hr hr 0)).symm
lemma yE (r:ℕ) (hr:0 < r) :
  (fy r hr ⟨r,by simp⟩).1.im=1:=by rw [(vh r hr).2];simpa [gz] using (aw9 (fun z:awt↦z.1.im) (qe r r hr hr 1)).symm
lemma uJ (r:ℕ) (hr:0 < r) (s:Set.Icc (0:ℝ) r) (hs:(fy r hr s).1.re=1) :
  |(fy r hr s).1.im|=1:=by
 rcases (i8 r hr s).mp hs with h | h
 ·obtain rfl:s=⟨0,by simp⟩:=abN h; rw [yD]; simp
 ·obtain rfl:s=⟨r,by simp⟩:=abN h; rw [yE]; simp
lemma adA (l:ℕ) (hl:0 < l) (s:Set.Icc (0:ℝ) l) :
  (fx l hl s).1∈awt:=by rw [m0,cL,j4]; exact (fF l hl _).2
lemma adB (r:ℕ) (hr:0 < r) (s:Set.Icc (0:ℝ) r) :
  (fy r hr s).1∈awt:=by rw [m2,cM,j4]; exact (hM r hr _).2
lemma nF (z:dm) (hz:z.1∈awt)
  (atf:z.1.re=1→|z.1.im|=1) :
  (f9 z).1∈awt:=by change max |z.1.re| |z.1.im|=1 at hz;show max |(z.1.re - 1) / 2| |z.1.im|=1;grind
lemma uK (z:dm) (hz:z.1∈awt)
  (atf:z.1.re=1→|z.1.im|=1) :
  (fJ z).1∈awt:=by simpa [awt,eY,abs_div,abs_sub_comm (1:ℝ)] using nF z hz atf
def gb
  (l:ℕ) (hl:0 < l):C(Set.Icc (0:ℝ) l,awt) where
 toFun s:=⟨(f9 (fx l hl s)).1,nF (fx l hl s) (adA l hl s) (uI l hl s)⟩
 continuous_toFun:=by
  apply axa.2;change Continuous (fun s:Set.Icc (0:ℝ) l ↦(f9 (fx l hl s)).1)
  exact axb.comp
   (f9.continuous.comp (fx l hl).continuous)
def gK
  (r:ℕ) (hr:0 < r):C(Set.Icc (0:ℝ) r,awt) where
 toFun s:=⟨(fJ (fy r hr s)).1,uK (fy r hr s) (adB r hr s) (uJ r hr s)⟩
 continuous_toFun:=by
  apply axa.2;change Continuous (fun s:Set.Icc (0:ℝ) r ↦(fJ (fy r hr s)).1)
  exact axb.comp
   (fJ.continuous.comp (fy r hr).continuous)
@[simp]
lemma acG (l:ℕ) (hl:0 < l) (s:Set.Icc (0:ℝ) l) :(gb l hl s).1 = (f9 (fx l hl s)).1:=rfl
lemma acH (r:ℕ) (hr:0 < r) (s:Set.Icc (0:ℝ) r) :(gK r hr s).1 = (fJ (fy r hr s)).1:=rfl
lemma ad0 (l:ℕ) (hl:0 < l) :
  (gb l hl ⟨0,by constructor<;>positivity⟩).1.re=0:=by rw [acG,abm,(i7 l hl _).2 (.inl rfl)]; norm_num
lemma ad1 (l:ℕ) (hl:0 < l) :
  (gb l hl ⟨0,by constructor<;>positivity⟩).1.im=1:=yB l hl
lemma ad2 (l:ℕ) (hl:0 < l) :
  (gb l hl ⟨l,by simp⟩).1.re=0:=by rw [acG,abm,(i7 l hl _).2 (.inr rfl)]; norm_num
lemma xh (l:ℕ) (hl:0 < l) :
  (gb l hl ⟨l,by simp⟩).1.im=-1:=yC l hl
lemma ad3 (r:ℕ) (hr:0 < r) :
  (gK r hr ⟨0,by constructor<;>positivity⟩).1.re=0:=by rw [acH,aad,(i8 r hr _).2 (.inl rfl)]; norm_num
lemma ad4 (r:ℕ) (hr:0 < r) :
  (gK r hr ⟨0,by constructor<;>positivity⟩).1.im=-1:=yD r hr
lemma ad5 (r:ℕ) (hr:0 < r) :
  (gK r hr ⟨r,by simp⟩).1.re=0:=by rw [acH,aad,(i8 r hr _).2 (.inr rfl)]; norm_num
@[simp]
lemma ad6 (r:ℕ) (hr:0 < r) :
  (gK r hr ⟨r,by simp⟩).1.im=1:=yE r hr
lemma abO (l:ℕ) (hl:0 < l) (s:Set.Icc (0:ℝ) l) :(gb l hl s).1.re≤0:=ah5 (fx l hl s)
lemma abP (r:ℕ) (hr:0 < r) (s:Set.Icc (0:ℝ) r) :0≤(gK r hr s).1.re:=aho (fy r hr s)
lemma zl (l:ℕ) (hl:0 < l) (s:Set.Icc (0:ℝ) l) :(gb l hl s).1.re=0 ↔
   s.1=0∨s.1=l:=by rw [acG,abm,←i7 l hl s]; constructor<;>intro<;>linarith
lemma zm (r:ℕ) (hr:0 < r) (s:Set.Icc (0:ℝ) r) :(gK r hr s).1.re=0 ↔
   s.1=0∨s.1=r:=by rw [acH,aad,←i8 r hr s]; constructor<;>intro<;>linarith
lemma ajp (l:ℕ) (hl:0 < l) :
  Function.Injective (gb l hl):=by
 intro s t hst;have:=at0;have alw:=zR (abN (aw9 Subtype.val hst :));rw [m0,m0] at alw;have h:=avS (a:=0) (b:=2*Real.pi*l / (l+1)) ?_ ?_ ?_ (avx (aw9 ag.val ((cL l hl).injective alw)))
 ·exact abN (by simpa [awc,(by positivity:(l:ℝ)+1≠0)] using h)
 ·rw [sub_zero,div_lt_iff₀ (by positivity)]; nlinarith
 all_goals exact ⟨by apply div_nonneg<;>[nlinarith [s.2.1,t.2.1]; positivity],by gcongr; first | exact s.2.2 | exact t.2.2⟩
lemma ajq (r:ℕ) (hr:0 < r) :
  Function.Injective (gK r hr):=by
 intro s t hst;have:=at0;have alw:=yy (abN (aw9 Subtype.val hst :));rw [m2,m2] at alw;have h:=avS (a:=2*Real.pi / (r+1)) (b:=2*Real.pi) ?_ ?_ ?_ (avx (aw9 ag.val ((cM r hr).injective alw)))
 ·exact abN (by simpa [awc,(by positivity:(r:ℝ)+1≠0)] using h)
 ·have:0 < 2*Real.pi / (r+1):=by positivity
  linarith
 all_goals exact ⟨div_le_div_of_nonneg_right (by nlinarith [s.2.1,t.2.1]) (by positivity),by rw [div_le_iff₀ (by positivity)]; nlinarith [s.2.2,t.2.2]⟩
def iA (z:awt):ℝ:=-z.1.re+(1 - z.1.im) / 2+(1 - z.1.im)*(1+z.1.re)
lemma yF:Continuous iA:=by unfold iA;fun_prop
lemma xi (z:awt) (hz:z.1.re≤0) :
  z.1.re=-1∨z.1.im=1∨z.1.im=-1:=by have:max |z.1.re| |z.1.im|=1:=z.2;grind
lemma abQ (z:awt) (hz:z.1.re≤0) :
  iA z∈Set.Icc (0:ℝ) 3:=by have:=abs_le.1 (gl z.1 |>.trans_eq z.2); have:=abs_le.1 (iz z.1 |>.trans_eq z.2);rcases xi z hz with h | h | h<;>simp only [iA,h]<;>constructor<;>nlinarith
lemma zS {z w:awt} (hz:z.1.re≤0) (hw:w.1.re≤0) (wL:iA z=iA w) :
  z=w:=by have:=abs_le.1 (gl z.1 |>.trans_eq z.2); have:=abs_le.1 (iz z.1 |>.trans_eq z.2);have:=abs_le.1 (gl w.1 |>.trans_eq w.2); have:=abs_le.1 (iz w.1 |>.trans_eq w.2);rcases xi z hz with h1 | h1 | h1<;>rcases xi w hw with h2 | h2 | h2<;>simp only [iA,h1,h2] at wL<;>exact abN (ate (by linarith) (by linarith))
def mm (z:awt):ℝ:=
 iA
  ⟨-z.1,by
   change eY (-z.1)=1;have anx:=z.property;change eY z.1=1 at anx
   simpa only [eY,Complex.neg_re,Complex.neg_im,abs_neg] using
    anx⟩
lemma agS:Continuous mm:=yF.comp (axa.2 axb.neg)
lemma aiS (z:awt) (hz:0≤z.1.re) :mm z∈Set.Icc (0:ℝ) 3:=abQ _ (neg_nonpos.2 hz)
lemma ahr {z w:awt} (hz:0≤z.1.re) (hw:0≤w.1.re) (wL:mm z=mm w) :
  z=w:=abN (neg_injective (aw9 Subtype.val (zS (z:=⟨-z.1,by simpa [awt,eY] using z.2⟩) (w:=⟨-w.1,by simpa [awt,eY] using w.2⟩) (neg_nonpos.2 hz :) (neg_nonpos.2 hw :) wL)))
@[simp]
lemma anz (l:ℕ) (hl:0 < l) :iA
    (gb l hl ⟨0,by constructor<;>positivity⟩) =
   0:=by rw [iA,ad0,ad1]; norm_num
@[simp]
lemma anA (l:ℕ) (hl:0 < l) :
  iA (gb l hl ⟨l,by simp⟩)=3:=by rw [iA,ad2,xh]; norm_num
@[simp]
lemma am2 (r:ℕ) (hr:0 < r) :mm
    (gK r hr ⟨0,by constructor<;>positivity⟩) =
   0:=by norm_num [mm,iA,ad3,ad4]
@[simp]
lemma am3 (r:ℕ) (hr:0 < r) :
  mm (gK r hr ⟨r,by simp⟩)=3:=by norm_num [mm,iA,ad5]
lemma ab9 (l:ℕ) (hl:0 < l) (z:awt) (hz:z.1.re≤0) :
  ∃ s:Set.Icc (0:ℝ) l,gb l hl s=z:=by
 letI:PreconnectedSpace (Set.Icc (0:ℝ) l):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc;obtain ⟨s,hs⟩:=axi ⟨0,by simp⟩ ⟨l,by simp⟩ (yF.comp (gb l hl).continuous) (show iA z∈Icc _ _ by simpa using abQ z hz)
 exact ⟨s,zS (abO l hl s) hz hs⟩
lemma aca (r:ℕ) (hr:0 < r) (z:awt) (hz:0≤z.1.re) :
  ∃ s:Set.Icc (0:ℝ) r,gK r hr s=z:=by
 letI:PreconnectedSpace (Set.Icc (0:ℝ) r):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc;obtain ⟨s,hs⟩:=axi ⟨0,by simp⟩ ⟨r,by simp⟩ (agS.comp (gK r hr).continuous) (show mm z∈Icc _ _ by simpa using aiS z hz)
 exact ⟨s,ahr (abP r hr s) hz hs⟩
def ra (l r:ℕ) :Set.Icc (0:ℝ) (l+r)→Set.Icc (0:ℝ) l:=fun x ↦⟨min x.1 l,⟨le_min x.2.1 (at8 l),min_le_right _ _⟩⟩
lemma aep (l r:ℕ) :Continuous (ra l r):=axa.2 (axb.min axc)
def oT (l r:ℕ) :Set.Icc (0:ℝ) (l+r)→Set.Icc (0:ℝ) r:=
 fun x ↦
  ⟨max (x.1 - l) 0,⟨le_max_right _ _,max_le
     (by
      have hx:=x.2.2;linarith) (at8 r)⟩⟩
lemma aeq (l r:ℕ) :Continuous (oT l r):=axa.2 ((axb.sub axc).max axc)
lemma l5 (l r:ℕ) (hl:0 < l) (hr:0 < r) :
  gb l hl ⟨l,by simp⟩ =
   gK r hr ⟨0,by constructor<;>positivity⟩:=abN (ate ((ad2 l hl).trans (ad3 r hr).symm) ((xh l hl).trans (ad4 r hr).symm))
def iB (l r:ℕ) (hl:0 < l) (hr:0 < r) :
  C(Set.Icc (0:ℝ) (l+r),awt) where
 toFun x:=
  if x.1≤l then
   gb l hl (ra l r x)
  else
   gK r hr (oT l r x)
 continuous_toFun:=by
  apply av5
   ((gb l hl).continuous.comp (aep l r))
   ((gK r hr).continuous.comp (aeq l r))
   axb axc
  intro x hx;have aq7:x.1=l:=hx
  have atZ :
    ra l r x =
     (⟨l,by simp⟩:Set.Icc (0:ℝ) l):=by apply abN;simp [ra,aq7]
  have ale :
    oT l r x =
     (⟨0,by constructor<;>positivity⟩ :
      Set.Icc (0:ℝ) r):=by apply abN;simp [oT,aq7]
  simpa only [avf,atZ,ale] using
   l5 l r hl hr
lemma kQ (l r:ℕ) (hl:0 < l) (hr:0 < r) (x:Set.Icc (0:ℝ) (l+r)) (hx:x.1≤l) :iB l r hl hr x = gb l hl
    ⟨x.1,⟨x.2.1,hx⟩⟩:=by simp [iB,hx,ra]
lemma l6 (l r:ℕ) (hl:0 < l) (hr:0 < r) (x:Set.Icc (0:ℝ) (l+r)) (hx:¬x.1≤l) :iB l r hl hr x = gK r hr ⟨x.1 - l,
     ⟨by linarith,
      by have au0:=x.2.2;linarith⟩⟩:=by simp [iB,hx,oT,le_of_lt (not_le.1 hx)]
@[simp]
lemma apd (l r:ℕ) (hl:0 < l) (hr:0 < r) :iB l r hl hr
    ⟨0,by constructor<;>positivity⟩ =
   gb l hl
    ⟨0,by constructor<;>positivity⟩:=kQ _ _ _ _ _ (by positivity)
@[simp]
lemma ajr (l r:ℕ) (hl:0 < l) (hr:0 < r) :iB l r hl hr
    ⟨l,by
     constructor
     ·exact at8 l
     ·have _hrNonneg:(0:ℝ)≤r:=at8 r;linarith⟩ =
   gb l hl ⟨l,by simp⟩:=kQ _ _ _ _ _ le_rfl
@[simp]
lemma ape (l r:ℕ) (hl:0 < l) (hr:0 < r) :iB l r hl hr
    ⟨l+r,by
     constructor
     ·positivity
     ·rfl⟩ =
   gK r hr ⟨r,by simp⟩:=by simp [iB,oT,hr.ne']
lemma afj (l r:ℕ) (hl:0 < l) (hr:0 < r) :iB l r hl hr
    ⟨0,by constructor<;>positivity⟩ =
   iB l r hl hr
    ⟨l+r,by
     constructor
     ·exact add_nonneg (at8 l) (at8 r)
     ·rfl⟩:=by rw [apd,ape];exact abN (ate ((ad0 l hl).trans (ad5 r hr).symm) ((ad1 l hl).trans (ad6 r hr).symm))
lemma akX (l r:ℕ) (hl:0 < l) (hr:0 < r) :
  Function.Surjective (iB l r hl hr):=by
 intro z;rcases le_total z.1.re 0 with h | h
 ·obtain ⟨s,hs⟩:=ab9 l hl z h;exact ⟨⟨s,s.2.1,by linarith [s.2.2,(r.cast_nonneg:(0:ℝ)≤r)]⟩,(kQ l r hl hr _ s.2.2).trans hs⟩
 ·obtain ⟨s,hs⟩:=aca r hr z h;rcases s.2.1.eq_or_lt with h0 | h0
  ·obtain rfl:s=⟨0,by simp⟩:=abN h0.symm
   exact ⟨_,(ajr l r hl hr).trans ((l5 l r hl hr).trans hs)⟩
  ·refine ⟨⟨l+s.1,add_nonneg l.cast_nonneg s.2.1,by linarith [s.2.2]⟩,?_⟩
   rw [l6 l r hl hr _ (by simp; linarith)]; simpa using hs
lemma yG (l r:ℕ) (hl:0 < l) (hr:0 < r) (x y:Set.Icc (0:ℝ) (l+r)) (hx:x.1≤l) (hy:¬y.1≤l) (c8:iB l r hl hr x=iB l r hl hr y) :
  x.1=0∧y.1=l+r:=by
 rw [kQ l r hl hr x hx,l6 l r hl hr y hy] at c8;have h1:=abO l hl ⟨x.1,x.2.1,hx⟩;have h2:=abP r hr ⟨y.1 - l,by linarith,by linarith [y.2.2]⟩
 rw [c8] at h1;rcases (zl l hl _).1 (by rw [c8]; linarith) with h3 | h3<;>rcases (zm r hr _).1 (by linarith) with h4 | h4<;>try linarith
 ·exact ⟨h3,by linarith⟩
 ·have:=((by rintro ⟨_,_⟩ rfl; exact xh l hl:∀ s:Icc (0:ℝ) l,s.1=l→(gb l hl s).1.im=-1) _ h3).symm.trans ((aw9 (·.1.im) c8).trans ((by rintro ⟨_,_⟩ rfl; exact ad6 r hr:∀ s:Icc (0:ℝ) r,s.1=r→(gK r hr s).1.im=1) _ h4));norm_num at this
lemma adC (l r:ℕ) (hl:0 < l) (hr:0 < r) (x y:Set.Icc (0:ℝ) (l+r)) (c8:iB l r hl hr x=iB l r hl hr y) :x=y ∨ (x.1=0∧y.1=l+r) ∨
   (x.1=l+r∧y.1=0):=by
 by_cases hx:x.1≤l<;>by_cases hy:y.1≤l
 ·rw [kQ l r hl hr x hx,kQ l r hl hr y hy] at c8;exact .inl (abN (aw9 Subtype.val (ajp l hl c8) :))
 ·exact .inr (.inl (yG l r hl hr x y hx hy c8))
 ·exact .inr (.inr (yG l r hl hr y x hy hx c8.symm).symm)
 ·rw [l6 l r hl hr x hx,l6 l r hl hr y hy] at c8;exact .inl (abN (by simpa using Subtype.ext_iff.1 (ajq r hr c8)))
section apf
variable (l r:ℕ) (hl:0 < l) (hr:0 < r)
variable [Fact (0 < (l+r:ℝ))]
def aiT :C(Set.Icc (0:ℝ) (0+(l+r)),
   Set.Icc (0:ℝ) (l+r)) where
 toFun x:=⟨x.1,by simpa only [zero_add] using x.2⟩
 continuous_toFun:=axa.2 axb
def pG :C(Set.Icc (0:ℝ) (0+(l+r)),awt):=(iB l r hl hr).comp (aiT l r)
omit [Fact (0 < (l+r:ℝ))] in
@[simp]
lemma aaI (x:Set.Icc (0:ℝ) (0+(l+r))) :pG l r hl hr x = iB l r hl hr
    ⟨x.1,by simpa only [zero_add] using x.2⟩:=rfl
lemma aaJ (x y:Set.Icc (0:ℝ) (0+(l+r))) (c8:AddCircle.EndpointIdent (l+r:ℝ) 0 x y) :
  pG l r hl hr x=pG l r hl hr y:=by cases c8;rw [aaI,aaI];simpa only [zero_add] using afj l r hl hr
def oB :
  C(Quot (AddCircle.EndpointIdent (l+r:ℝ) 0),awt) where
 toFun:=
  Quot.lift (pG l r hl hr)
   (aaJ l r hl hr)
 continuous_toFun:=
  axe (aaJ l r hl hr)
   (pG l r hl hr).continuous
lemma acb :
  Function.Surjective (oB l r hl hr):=fun z=>let ⟨x,hx⟩:=akX l r hl hr z; ⟨Quot.mk _ ⟨x.1,by simpa using x.2⟩,hx⟩
lemma acI :
  Function.Injective (oB l r hl hr):=by
 rintro ⟨⟨x,hx⟩⟩ ⟨⟨y,hy⟩⟩ hq
 rcases adC l r hl hr _ _ hq with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
 ·exact aw9 _ (abN (aw9 Subtype.val h :))
 ·obtain rfl:x=0:=h1
  obtain rfl:y=0+(l+r):=by rw [zero_add]; exact h2
  exact Quot.sound .mk
 ·obtain rfl:y=0:=h2
  obtain rfl:x=0+(l+r):=by rw [zero_add]; exact h1
  exact (Quot.sound .mk).symm
lemma acJ :Function.Bijective (oB l r hl hr):=⟨acI l r hl hr,acb l r hl hr⟩
def qg :Quot (AddCircle.EndpointIdent (l+r:ℝ) 0)≃ₜawt:=
 Continuous.homeoOfEquivCompactToT2
  (f:=Equiv.ofBijective (oB l r hl hr) (acJ l r hl hr))
  (oB l r hl hr).continuous
@[simp]
lemma anB (x:Set.Icc (0:ℝ) (0+(l+r))) :qg l r hl hr (Quot.mk _ x) = pG l r hl hr x:=rfl
def yH :
  AddCircle (l+r:ℝ)≃ₜawt:=by
 letI:Fact (0 < (l+r:ℝ)):=⟨by positivity⟩
 exact
  (AddCircle.homeoIccQuot (l+r:ℝ) 0).trans
   (qg l r hl hr)
def ph:Circle≃ₜawt:=
 (AddCircle.homeomorphCircle
   (by positivity:(l+r:ℝ)≠0)).symm.trans
  (yH l r hl hr)
end apf
lemma vG (l r:ℕ) (hl:0 < l) (hr:0 < r) (x:ℝ) (hx:x∈Set.Ico 0 (l+r:ℝ)) :yH l r hl hr (x:AddCircle (l+r:ℝ)) = iB l r hl hr
    ⟨x,⟨hx.1,hx.2.le⟩⟩:=by
 letI:Fact (0 < (l+r:ℝ)):=⟨by positivity⟩
 show qg l r hl hr (Quot.mk _ (Set.inclusion av8 (AddCircle.equivIco (l+r:ℝ) 0 x)))=_;rw [AddCircle.equivIco,avK];exact aw9 (iB l r hl hr) (abN ((toIcoMod_eq_self Fact.out).2 (by simpa using hx)))
lemma py (l r:ℕ) (hl:0 < l) (hr:0 < r) (x:ℝ) (hx:x∈Set.Ico 0 (l+r:ℝ)) :ph l r hl hr (Circle.exp (2*Real.pi / (l+r)*x)) = iB l r hl hr
    ⟨x,⟨hx.1,hx.2.le⟩⟩:=by
 rw [show Circle.exp (2*Real.pi / (l+r)*x)=AddCircle.homeomorphCircle (by positivity:(l+r:ℝ)≠0) x by rw [ave,avu]]
 simpa [ph] using vG l r hl hr x hx
lemma xj (l r:ℕ) (hl:0 < l) (hr:0 < r) (x:ℝ) (hx:x∈Set.Icc 0 (l+r:ℝ)) :ph l r hl hr (Circle.exp (2*Real.pi / (l+r)*x)) =
   iB l r hl hr ⟨x,hx⟩:=by
 rcases hx.2.eq_or_lt with h | h
 ·subst h;rw [show Circle.exp (2*Real.pi / (l+r)*(l+r))=Circle.exp (2*Real.pi / (l+r)*0) from apT.mpr ⟨1,by field_simp; ring⟩,py l r hl hr 0 (by constructor<;>positivity)];exact afj l r hl hr
 ·exact py l r hl hr x ⟨hx.1,h⟩
def gn {n:ℕ} (i:Fin n) (t:I) :
  Set.Icc (0:ℝ) n:=
 ⟨(i:ℝ)+(t:ℝ),by
  constructor
  ·exact add_nonneg (at8 i) t.property.1
  ·have hi:(i:ℝ)+1≤n:=by exact_mod_cast i.isLt
   linarith [t.property.2]⟩
def j7
  (l r:ℕ) (i:Fin (l+r)) (t:I) :
  Set.Icc (0:ℝ) ((l:ℝ)+r):=
 ⟨(i:ℝ)+(t:ℝ),by
  have h:=(gn i t).2
  change
   0≤(i:ℝ)+(t:ℝ) ∧
    (i:ℝ)+(t:ℝ)≤(l+r:ℕ) at h
  change
   0≤(i:ℝ)+(t:ℝ) ∧
    (i:ℝ)+(t:ℝ)≤(l:ℝ)+r
  simpa only [avR] using h⟩
def hh (l r:ℕ) (hl:0 < l) (hr:0 < r) :ag (l+r)≃ₜdm:=oA (ph l r hl hr)
lemma aaK (l r:ℕ) (hl:0 < l) (hr:0 < r) (x:ℝ) (hx:x∈Set.Icc 0 (l+r:ℝ)) :hh l r hl hr (ag.iw (l+r) (Circle.exp (2*Real.pi / (l+r)*x))) =
   gz (iB l r hl hr ⟨x,hx⟩):=by rw [hh,j4,xj]
lemma nY (l r:ℕ) (hl:0 < l) (hr:0 < r) (i:Fin (l+r)) (t:I) :hh l r hl hr (ag.awG i t) = gz
    (iB l r hl hr (j7 l r i t)):=(aw9 (hh l r hl hr) (aw9 (ag.iw _) (aw9 Circle.exp (by simp [ag.cl,j7]; ring)))).trans (aaK l r hl hr _ (j7 l r i t).2)
lemma vH (l:ℕ) (hl:0 < l) (i:Fin l) (t:I) :gz (gb l hl (gn i t)) = f9 (cL l hl
     (ag.awG (Fin.castAdd 1 i) t)):=by show f9 (fx l hl _)=_;rw [m0];exact aw9 _ (aw9 _ (aw9 (ag.iw _) (aw9 Circle.exp (by simp [ag.cl,gn]))))
lemma vI (r:ℕ) (hr:0 < r) (i:Fin r) (t:I) :gz (gK r hr (gn i t)) = fJ (cM r hr
     (ag.awG (i.addNat 1) t)):=by show fJ (fy r hr _)=_;rw [m2];exact aw9 _ (aw9 _ (aw9 (ag.iw _) (aw9 Circle.exp (by simp [ag.cl,gn]; ring))))
lemma agT (l r:ℕ) (hl:0 < l) (hr:0 < r) (i:Fin l) (t:I) :iB l r hl hr (j7 l r (Fin.castAdd r i) t) = gb l hl (gn i t):=kQ l r hl hr _ (gn i t).2.2
lemma af4
  (l r:ℕ) (hl:0 < l) (hr:0 < r)
  (i:Fin r) (t:I) :
  iB l r hl hr
    (j7 l r (Fin.natAdd l i) t) =
   gK r hr (gn i t):=by
 have hx:(j7 l r (Fin.natAdd l i) t).1=l+(i+t):=by simp [j7]; ring
 rcases (gn i t).2.1.eq_or_lt with h | h
 ·rw [show j7 l r (Fin.natAdd l i) t=⟨l,by simp,by simp⟩ from abN (by rw [hx]; simp [gn] at h ⊢; linarith),ajr,l5 l r hl hr]
  exact aw9 _ (abN h)
 ·rw [l6 l r hl hr _ (by rw [hx]; simp [gn] at h; linarith)]
  exact aw9 _ (abN (show _ - (l:ℝ)=(i:ℝ)+t by rw [hx]; ring))
lemma acK (l r:ℕ) (hl:0 < l) (hr:0 < r) (i:Fin l) (t:I) :hh l r hl hr (ag.awG (Fin.castAdd r i) t) = f9 (cL l hl
     (ag.awG (Fin.castAdd 1 i) t)):=by rw [nY,agT,vH]
lemma acd (l r:ℕ) (hl:0 < l) (hr:0 < r) (i:Fin r) (t:I) :hh l r hl hr (ag.awG (Fin.natAdd l i) t) = fJ (cM r hr
     (ag.awG (i.addNat 1) t)):=by rw [nY,af4,vI]
@[simp]
lemma aaL (l r:ℕ) (hl:0 < l) (hr:0 < r) (z:ag (l+1)) :k7 l r hl hr (@Quotient.mk'' (c7 l r) (ct l r) (.inl z)) = f9 (cL l hl z):=rfl
@[simp]
lemma aaM (l r:ℕ) (hl:0 < l) (hr:0 < r) (z:ag (r+1)) :k7 l r hl hr (@Quotient.mk'' (c7 l r) (ct l r) (.inr z)) = fJ (cM r hr z):=rfl
def eP (l r:ℕ) (hl:0 < l) (hr:0 < r) :ag (l+r)≃ₜdL l r:=
 (hh l r hl hr).trans
  (k7 l r hl hr).symm
lemma xW (l r:ℕ) (hl:0 < l) (hr:0 < r) (i:Fin l) (t:I) :eP l r hl hr (ag.awG (Fin.castAdd r i) t) = @Quotient.mk'' (c7 l r) (ct l r)
    (.inl (ag.awG (Fin.castAdd 1 i) t)):=by apply (k7 l r hl hr).injective;rw [eP,ani,aud,aaL,acK]
lemma xk (l r:ℕ) (hl:0 < l) (hr:0 < r) (i:Fin r) (t:I) :eP l r hl hr (ag.awG (Fin.natAdd l i) t) = @Quotient.mk'' (c7 l r) (ct l r)
    (.inr (ag.awG (i.addNat 1) t)):=by apply (k7 l r hl hr).injective;rw [eP,ani,aud,aaM,acd]
end bc
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
open au
namespace P2
lemma gL (P:aa) (awq:aG P) :(P.awt awq.awz.awz).length =
   awq.awS.length+awq.awR.length:=by obtain ⟨k,hk⟩:=awq.a4;have pD:=aw9 List.length hk;rw [List.length_rotate,List.length_append] at pD;exact (P.mv awq.awz).symm.trans pD
def gT (P:aa) (awq:aG P) (ae:awq.awz.an=false):ℕ:=
 Classical.choose (show
  (awq.awS++awq.awR).IsRotated
   (P.awt awq.awz.awz) by have h:=awq.a4.symm;simpa [b2,ae] using h)
lemma qh (P:aa) (awq:aG P) (ae:awq.awz.an=false) :(awq.awS++awq.awR).rotate (gT P awq ae) = P.awt awq.awz.awz:=
 aix (show
  (awq.awS++awq.awR).IsRotated
   (P.awt awq.awz.awz) by have h:=awq.a4.symm;simpa [b2,ae] using h)
def bQ (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (_hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) :Fin (awq.awS.length+awq.awR.length):=⟨(i.val+gT P awq ae) % (awq.awS.length+awq.awR.length),avk _ (Nat.add_pos_left hl _)⟩
@[simp]
lemma ahs (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) :(bQ P awq ae hl hr i).val = (i.val+gT P awq ae) % (awq.awS.length+awq.awR.length):=rfl
lemma tE (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) :Function.Injective
   (bQ P awq ae hl hr):=by intro i j h;have:=au9 _ (aw9 Fin.val h :);rw [Nat.ModEq,←gL,apP i.isLt,apP j.isLt] at this;exact aq8 this
lemma sT
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) :
  Function.Surjective
   (bQ P awq ae hl hr):=((atk
  (bQ _ _ _ _ _)).2
   ⟨tE
     _ ..,
    by simp;exact gL ..⟩).2
lemma qi (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) :(awq.awS++awq.awR)[(bQ P awq ae hl hr i).val] =
   (P.awt awq.awz.awz)[i.val]:=by
 have h:=aw9 (·[i.val]?) (qh P awq ae);have:=gL P awq
 rw [avw (by simp; omega),auD (avk _ (by simp; omega)),
  auD i.isLt] at h
 exact Option.some.inj (by simpa using h)
def eL (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) :ag (P.awt awq.awz.awz).length ≃ₜ bc.dL awq.awS.length awq.awR.length:=
 (ag.iy (gL P awq) (gT P awq ae)).trans
  (bc.eP awq.awS.length awq.awR.length hl hr)
lemma qI (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) (t:I) :eL P awq ae hl hr (ag.awG i t) = bc.eP awq.awS.length awq.awR.length hl hr (ag.awG
     (bQ P awq ae hl hr i) t):=by
 rw [eL,ani];congr 1
 exact ag.fD
  (gL ..)
  (Nat.add_pos_left hl _) (gT ..) i t
def ig (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) (a7 :(bQ P awq ae hl hr i).val < awq.awS.length) :Fin awq.awS.length:=⟨(bQ P awq ae hl hr i).val,a7⟩
@[simp]
lemma apC (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) (a7 :(bQ P awq ae hl hr i).val < awq.awS.length) :(ig P awq ae hl hr i a7).val = (bQ P awq ae hl hr i).val:=rfl
def hA
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (hl:0 < awq.awS.length) (hr:0 < awq.awR.length)
  (i:Fin (P.awt awq.awz.awz).length)
  (nG :
   awq.awS.length ≤
    (bQ P awq ae hl hr i).val) :
  Fin awq.awR.length:=
 ⟨(bQ P awq ae hl hr i).val -
   awq.awS.length,
  by have anC:=(bQ P awq ae hl hr i).isLt;omega⟩
@[simp]
lemma wO (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) (nG :awq.awS.length ≤ (bQ P awq ae hl hr i).val) :(hA P awq ae hl hr i nG).val = (bQ P awq ae hl hr i).val - awq.awS.length:=rfl
lemma acL (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) (a7 :(bQ P awq ae hl hr i).val < awq.awS.length) :awq.awS.get (ig P awq ae hl hr i a7) =
   (P.awt awq.awz.awz).get i:=by
 change awq.awS[(bQ _ _ _ _ _ i).val] =
  (P.awt awq.awz.awz)[i.val]
 rw [←qi _ _ _ _ _ i];exact (av6 a7).symm
lemma abn (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) (nG :awq.awS.length ≤ (bQ P awq ae hl hr i).val) :awq.awR.get (hA P awq ae hl hr i nG) =
   (P.awt awq.awz.awz).get i:=by
 change awq.awR[(bQ _ _ _ _ _ i).val - awq.awS.length] =
  (P.awt awq.awz.awz)[i.val]
 rw [←qi _ _ _ _ _ i];exact (List.getElem_append_right nG).symm
lemma oh (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) (t:I) (a7 :(bQ P awq ae hl hr i).val < awq.awS.length) :eL P awq ae hl hr (ag.awG i t) = @Quotient.mk'' (bc.c7 awq.awS.length awq.awR.length) (bc.ct awq.awS.length awq.awR.length) (.inl (ag.awG (Fin.castAdd 1
       (ig P awq ae hl hr i a7)) t)):=by
 rw [qI,show bQ _ _ _ _ _ i =
  Fin.castAdd _ (ig _ _ _ _ _ i a7) from rfl,
  bc.xW]
lemma mJ (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) (t:I) (nG :awq.awS.length ≤ (bQ P awq ae hl hr i).val) :eL P awq ae hl hr (ag.awG i t) = @Quotient.mk'' (bc.c7 awq.awS.length awq.awR.length) (bc.ct awq.awS.length awq.awR.length) (.inr (ag.awG
      ((hA P awq ae hl hr i nG).addNat 1) t)):=by
 rw [qI,show bQ _ _ _ _ _ i =
  Fin.natAdd _ (hA _ _ _ _ _ i nG) from
   aq8 (by simp only [Fin.val_natAdd,wO]; omega),
  bc.xk]
lemma d2 (P:aa) (awq:aG P) (ae:awq.awz.an=false) :((aw8 P awq).awt (bP P awq awq.awz.awz)).length =
   awq.awS.length+1:=by
 calc
  ((aw8 ..).awt (bP _ _ awq.awz.awz)).length =
    (c3 ..).length:=aw9 List.length (di ..)
  _=awq.awS.length+1:=by rw [fP P awq ae];simp [a6]
lemma eo (P:aa) (awq:aG P) (ae:awq.awz.an=false) :((aw8 P awq).awt (bO P awq)).length =
   awq.awR.length+1:=by
 calc
  ((aw8 ..).awt (bO ..)).length =
    (dN ..).length:=aw9 List.length (c4 ..)
  _=awq.awR.length+1:=by rw [ec P awq ae];simp [a6]
def wP
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false) :
  Fin ((aw8 P awq).awt
   (bP P awq awq.awz.awz)).length:=
 ⟨awq.awS.length,by
  rw [d2 P awq ae];omega⟩
@[simp]
lemma anD (P:aa) (awq:aG P) (ae:awq.awz.an=false) :(wP P awq ae).val = awq.awS.length:=rfl
def zT
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false) :
  Fin ((aw8 P awq).awt (bO P awq)).length:=
 ⟨0,by
  rw [eo P awq ae];omega⟩
@[simp]
lemma aoQ (P:aa) (awq:aG P) (ae:awq.awz.an=false) :(zT P awq ae).val=0:=rfl
def cQ (P:aa) (awq:aG P) (ae:awq.awz.an=false) :(aw8 P awq).ar:=⟨bP P awq awq.awz.awz,wP P awq ae⟩
def dq (P:aa) (awq:aG P) (ae:awq.awz.an=false) :(aw8 P awq).ar:=⟨bO P awq,zT P awq ae⟩
lemma aaf
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false) :
  (c3 P awq).get
    ⟨awq.awS.length,by
     rw [fP P awq ae];unfold a6;simp⟩ =
   .awP (a5 P):=by
 rw [avE
  (fP P awq ae)]
 simp [a6]
lemma ace
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false) :
  (dN P awq).get
    ⟨0,by
     rw [ec P awq ae];simp⟩ =
   .awQ (a5 P):=by
 rw [avE
  (ec P awq ae)]
 rfl
@[simp]
lemma qj
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false) :
  (cQ P awq ae).aL =
   .awP (a5 P):=by rw [cQ,ar.abJ,avE (di ..)];exact aaf P awq ae
@[simp]
lemma rR
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false) :
  (dq P awq ae).aL =
   .awQ (a5 P):=by rw [dq,ar.abJ,avE (c4 ..)];exact ace P awq ae
@[simp]
lemma f1 (P:aa) (awq:aG P) (ae:awq.awz.an=false) :(cQ P awq ae).awY = a5 P:=aw9 ai (qj ..)
@[simp]
lemma km (P:aa) (awq:aG P) (ae:awq.awz.an=false) :(dq P awq ae).awY = a5 P:=aw9 ai (rR ..)
lemma oC (P:aa) (awq:aG P) (ae:awq.awz.an=false) :cQ P awq ae ≠
   dq P awq ae:=by intro h;have b6:=aw9 Sigma.fst h;have arI:=aw9 Fin.val b6;change awq.awz.awz.val=P.eG.length at arI;exact (Nat.ne_of_lt awq.awz.awz.isLt) arI
lemma qW (P:aa) (awq:aG P) :
  ¬(aw8 P awq).cW (a5 P):=by unfold cW;rw [si];norm_num
def oD (P:aa) (awq:aG P) (ae:awq.awz.an=false) :
  (aw8 P awq).aC where
 aww:=cQ P awq ae
 awv:=dq P awq ae
 cC:=oC P awq ae
 cK:=by rw [f1];exact qW P awq
 dc:=by rw [km];exact qW P awq
 awy:=.awK
 awC:=by rw [rR,qj];rfl
@[simp]
lemma aoR (P:aa) (awq:aG P) (ae:awq.awz.an=false) :(oD P awq ae).aww = cQ P awq ae:=rfl
@[simp]
lemma aoS (P:aa) (awq:aG P) (ae:awq.awz.an=false) :(oD P awq ae).awv = dq P awq ae:=rfl
@[simp]
lemma anE (P:aa) (awq:aG P) (ae:awq.awz.an=false) :(oD P awq ae).awy=.awK:=rfl
def cD (P:aa) (awq:aG P) (ae:awq.awz.an=false) :ag (awq.awS.length+1) ≃ₜ ag ((aw8 P awq).awt (bP P awq awq.awz.awz)).length:=
 ag.iy
  (d2 P awq ae).symm 0
def cS (P:aa) (awq:aG P) (ae:awq.awz.an=false) :ag (awq.awR.length+1) ≃ₜ ag ((aw8 P awq).awt (bO P awq)).length:=
 ag.iy
  (eo P awq ae).symm 0
def eM
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (i:Fin (awq.awS.length+1)) :
  Fin ((aw8 P awq).awt
   (bP P awq awq.awz.awz)).length:=
 ⟨i.val,by
  rw [d2 P awq ae];exact i.isLt⟩
def db
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (i:Fin (awq.awR.length+1)) :
  Fin ((aw8 P awq).awt (bO P awq)).length:=
 ⟨i.val,by
  rw [eo P awq ae];exact i.isLt⟩
@[simp]
lemma oE (P:aa) (awq:aG P) (ae:awq.awz.an=false) (i:Fin (awq.awS.length+1)) (t:I) :cD P awq ae (ag.awG i t) = ag.awG
    (eM P awq ae i) t:=by
 rw [cD]
 have amH :
   0 <
    ((aw8 ..).awt
     (bP P awq awq.awz.awz)).length:=by rw [d2 P awq ae];omega
 rw [ag.fD (d2 P awq ae).symm amH 0 i t];congr 2;apply aq8;simp only [eM];apply apP;rw [d2 P awq ae];simpa using i.isLt
@[simp]
lemma lL (P:aa) (awq:aG P) (ae:awq.awz.an=false) (i:Fin (awq.awR.length+1)) (t:I) :cS P awq ae (ag.awG i t) = ag.awG
    (db P awq ae i) t:=by
 rw [cS]
 have amH :
   0 < ((aw8 ..).awt (bO P awq)).length:=by rw [eo P awq ae];omega
 rw [ag.fD (eo P awq ae).symm amH 0 i t];congr 2;apply aq8;simp only [db];apply apP;rw [eo P awq ae];simpa using i.isLt
def kK (P:aa) (awq:aG P) (ae:awq.awz.an=false) :bc.c7 awq.awS.length awq.awR.length → (aw8 P awq).aJ:=
 Sum.elim
  (fun z=>⟨bP P awq awq.awz.awz,cD P awq ae z⟩)
  (fun z=>⟨bO P awq,cS P awq ae z⟩)
lemma aag (P:aa) (awq:aG P) (ae:awq.awz.an=false) :
  Continuous (kK P awq ae):=by
 apply Continuous.sumElim
 ·change Continuous (fun z=>(⟨bP _ _ awq.awz.awz,cD _ _ _ z⟩ :(aw8 ..).aJ))
  exact continuous_sigmaMk.comp
   (cD ..).continuous
 ·change Continuous (fun z=>(⟨bO ..,cS _ _ _ z⟩ :(aw8 ..).aJ))
  exact continuous_sigmaMk.comp
   (cS ..).continuous
@[simp]
lemma afk (P:aa) (awq:aG P) (ae:awq.awz.an=false) (z:ag (awq.awS.length+1)) :kK P awq ae (.inl z) = ⟨bP P awq awq.awz.awz,cD P awq ae z⟩:=rfl
@[simp]
lemma vT (P:aa) (awq:aG P) (ae:awq.awz.an=false) (z:ag (awq.awR.length+1)) :kK P awq ae (.inr z) = ⟨bO P awq,cS P awq ae z⟩:=rfl
def fe (P:aa) (awq:aG P) (ae:awq.awz.an=false) (aj:P.af) :bc.c7 awq.awS.length awq.awR.length → (aw8 P awq).aX (a3 P awq aj):=
 (aw8 P awq).cX (a3 P awq aj) ∘
  kK P awq ae
lemma acf (P:aa) (awq:aG P) (ae:awq.awz.an=false) (aj:P.af) :Continuous (fe P awq ae aj):=
 ((aw8 ..).mW (a3 _ _ aj)).comp
  (aag ..)
lemma m4 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (t:I) :kK P awq ae (.inl (ag.awG (Fin.last awq.awS.length) t)) = ((aw8 P awq).ba
    (cQ P awq ae)).ca t:=by
 rw [afk,oE];apply avA
 ·rfl
 ·apply axh;congr 2
lemma m5 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (t:I) :kK P awq ae (.inr (ag.awG (0:Fin (awq.awR.length+1)) t)) = ((aw8 P awq).ba
    (dq P awq ae)).ca t:=by
 rw [vT,lL];apply avA
 ·rfl
 ·apply axh;congr 2
lemma acg (P:aa) (awq:aG P) (ae:awq.awz.an=false) (aj:P.af) (t:I) :fe P awq ae aj (.inl (ag.awG (Fin.last awq.awS.length) t)) = fe P awq ae aj (.inr (ag.awG (0:Fin (awq.awR.length+1))
      (σ t))):=by
 simp only [fe,avf];rw [m4,m5]
 simpa [oD,aP.br.parameter,aP.eD.j0] using
  (aw8 ..).mX
   (a3 _ _ aj)
   (oD ..) t
lemma un (P:aa) (awq:aG P) (ae:awq.awz.an=false) (aj:P.af) {x y:bc.c7 awq.awS.length awq.awR.length} (c8 :Relation.EqvGen (bc.bU awq.awS.length awq.awR.length) x y) :fe P awq ae aj x =
   fe P awq ae aj y:=by
 induction c8 with
 | rel _ _ h=>
   cases h with
   | awN t=>
     exact acg
      _ _ _ _ t
 | refl=>rfl
 | symm _ _ _ ih=>exact ih.symm
 | trans _ _ _ _ _ ih₁ ih₂=>exact ih₁.trans ih₂
def gd (P:aa) (awq:aG P) (ae:awq.awz.an=false) (aj:P.af) :bc.dL awq.awS.length awq.awR.length → (aw8 P awq).aX (a3 P awq aj):=
 Quotient.lift
  (fe P awq ae aj)
  (fun _ _ c8=>un P awq ae aj c8)
lemma rS (P:aa) (awq:aG P) (ae:awq.awz.an=false) (aj:P.af) :Continuous (gd P awq ae aj):=
 (acf ..).quotient_lift
  (fun _ _ c8=>un _ _ _ _ c8)
@[simp]
lemma j1 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (aj:P.af) (x:bc.c7 awq.awS.length awq.awR.length) :gd P awq ae aj (@Quotient.mk'' (bc.c7 awq.awS.length awq.awR.length) (bc.ct awq.awS.length awq.awR.length) x) = fe P awq ae aj x:=rfl
def iI (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :ag (P.awt awq.awz.awz).length → (aw8 P awq).aX (a3 P awq aj):=
 gd P awq ae aj ∘
  eL P awq ae hl hr
lemma aah (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :Continuous (iI P awq ae hl hr aj):=
 (rS ..).comp
  (eL _ ..).continuous
lemma aai (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (i:Fin (P.awt awq.awz.awz).length) (t:I) (a7 :(bQ P awq ae hl hr i).val < awq.awS.length) :iI P awq ae hl hr aj (ag.awG i t) = (aw8 P awq).cX (a3 P awq aj) ⟨bP P awq awq.awz.awz,ag.awG (eM P awq ae (Fin.castAdd 1 (ig
         P awq ae hl hr i a7))) t⟩:=by rw [iI,avf,oh _ _ _ _ _ i t a7];rw [j1];simp [fe]
lemma xl (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (i:Fin (P.awt awq.awz.awz).length) (t:I) (nG :awq.awS.length ≤ (bQ P awq ae hl hr i).val) :iI P awq ae hl hr aj (ag.awG i t) = (aw8 P awq).cX (a3 P awq aj) ⟨bO P awq,ag.awG (db P awq ae ((hA
        P awq ae hl hr i nG).addNat 1)) t⟩:=by rw [iI,avf,mJ _ _ _ _ _ i t nG];rw [j1];simp [fe]
lemma f8 (P:aa) (awq:aG P) {f:P.aV} (b6:f≠awq.awz.awz) :((aw8 P awq).awt (bP P awq f)).length =
   (P.awt f).length:=by
 calc
  ((aw8 ..).awt (bP _ _ f)).length =
    (a6 (P.awt f)).length:=
   aw9 List.length
    (eg _ _ b6)
  _=(P.awt f).length:=by simp [a6]
def hB (P:aa) (awq:aG P) {f:P.aV} (b6:f≠awq.awz.awz) :ag (P.awt f).length ≃ₜ ag ((aw8 P awq).awt (bP P awq f)).length:=
 ag.iy
  (f8 P awq b6).symm 0
def gA
  (P:aa) (awq:aG P)
  {f:P.aV} (b6:f≠awq.awz.awz)
  (i:Fin (P.awt f).length) :
  Fin ((aw8 P awq).awt (bP P awq f)).length:=
 ⟨i.val,by
  rw [f8 P awq b6];exact i.isLt⟩
@[simp]
lemma mK (P:aa) (awq:aG P) {f:P.aV} (b6:f≠awq.awz.awz) (i:Fin (P.awt f).length) (t:I) :hB P awq b6 (ag.awG i t) =
   ag.awG (gA P awq b6 i) t:=by
 rw [hB]
 have amH :
   0 < ((aw8 ..).awt (bP P awq f)).length:=by rw [f8 _ _ b6];exact av1 i.isLt
 rw [ag.fD (f8 _ _ b6).symm amH 0 i t];congr 2;apply aq8;simp only [gA];apply apP;rw [f8 _ _ b6];exact i.isLt
def jN (P:aa) (awq:aG P) {f:P.aV} (b6:f≠awq.awz.awz) (aj:P.af) :ag (P.awt f).length → (aw8 P awq).aX (a3 P awq aj):=
 fun z=>
  (aw8 P awq).cX (a3 P awq aj)
   ⟨bP P awq f,hB P awq b6 z⟩
lemma wQ (P:aa) (awq:aG P) {f:P.aV} (b6:f≠awq.awz.awz) (aj:P.af) :Continuous (jN P awq b6 aj):=
 ((aw8 ..).mW (a3 _ _ aj)).comp
  (continuous_sigmaMk.comp (hB _ _ b6).continuous)
def qJ
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (hl:0 < awq.awS.length) (hr:0 < awq.awR.length)
  (aj:P.af) (f:P.aV) :
  ag (P.awt f).length →
   (aw8 P awq).aX
    (a3 P awq aj):=by
 classical
 by_cases b6:f=awq.awz.awz
 ·subst f
  exact iI
   P awq ae hl hr aj
 ·exact jN P awq b6 aj
lemma af5 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (f:P.aV) :Continuous (qJ
   P awq ae hl hr aj f):=by
 by_cases b6:f=awq.awz.awz
 ·subst f
  simpa [qJ] using
   aah
    _ ..
 ·simpa [qJ,b6] using
   wQ _ _ b6 _
def f2 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :P.aJ → (aw8 P awq).aX (a3 P awq aj):=
 fun x=>qJ
  P awq ae hl hr aj x.1 x.2
lemma agU (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :Continuous (f2
   P awq ae hl hr aj):=by
 apply axf
 exact af5
  _ _ _ _ _ _
@[simp]
lemma pj
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (hl:0 < awq.awS.length) (hr:0 < awq.awR.length)
  (aj:P.af)
  (z:ag (P.awt awq.awz.awz).length) :
  f2 P awq ae hl hr aj
    ⟨awq.awz.awz,z⟩ =
   iI
    P awq ae hl hr aj z:=by
 simp [f2,qJ]
@[simp]
lemma s8
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (hl:0 < awq.awS.length) (hr:0 < awq.awR.length)
  (aj:P.af)
  {f:P.aV} (b6:f≠awq.awz.awz)
  (z:ag (P.awt f).length) :
  f2 P awq ae hl hr aj ⟨f,z⟩ =
   jN P awq b6 aj z:=by
 simp [f2,qJ,b6]
lemma aaj (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (i:Fin (P.awt awq.awz.awz).length) (t:I) (a7 :(bQ P awq ae hl hr i).val < awq.awS.length) :f2 P awq ae hl hr aj ⟨awq.awz.awz,ag.awG i t⟩ = (aw8 P awq).cX (a3 P awq aj) ⟨bP P awq awq.awz.awz,ag.awG (eM P awq ae (Fin.castAdd 1 (ig
         P awq ae hl hr i a7))) t⟩:=by rw [pj,aai _ _ _ _ _ _ i t a7]
lemma xm (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (i:Fin (P.awt awq.awz.awz).length) (t:I) (nG :awq.awS.length ≤ (bQ P awq ae hl hr i).val) :f2 P awq ae hl hr aj ⟨awq.awz.awz,ag.awG i t⟩ = (aw8 P awq).cX (a3 P awq aj) ⟨bO P awq,ag.awG (db P awq ae ((hA
        P awq ae hl hr i nG).addNat 1)) t⟩:=by rw [pj,xl _ _ _ _ _ _ i t nG]
lemma aer (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) {f:P.aV} (b6:f≠awq.awz.awz) (i:Fin (P.awt f).length) (t:I) :f2 P awq ae hl hr aj ⟨f,ag.awG i t⟩ = (aw8 P awq).cX (a3 P awq aj) ⟨bP P awq f,ag.awG
      (gA P awq b6 i) t⟩:=by rw [s8 _ _ _ _ _ _ b6,jN,mK]
lemma agw (P:aa) (awq:aG P) :
  Function.Injective (bP P awq):=by
 intro f g dT
 have auo :
   f.castSucc=g.castSucc:=(aH ..).injective dT
 exact atX _ auo
lemma wt (P:aa) (awq:aG P) (f:P.aV) :
  bP P awq f≠bO P awq:=by
 intro h
 have apS :
   f.castSucc=Fin.last P.eG.length:=(aH ..).injective h
 have arI:=aw9 Fin.val apS;exact (Nat.ne_of_lt f.isLt) arI
def c2
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (hl:0 < awq.awS.length) (hr:0 < awq.awR.length)
  (o:P.ar) :
  (aw8 P awq).ar:=by
 classical
 rcases o with ⟨f,i⟩
 by_cases b6:f=awq.awz.awz
 ·subst f
  by_cases a7 :
    (bQ
     P awq ae hl hr i).val < awq.awS.length
  ·exact
    ⟨bP P awq awq.awz.awz,
     eM P awq ae
      (Fin.castAdd 1
       (ig
        P awq ae hl hr i a7))⟩
  ·exact
    ⟨bO P awq,
     db P awq ae
      ((hA
       P awq ae hl hr i
        (Nat.le_of_not_gt a7)).addNat 1)⟩
 ·exact
   ⟨bP P awq f,gA P awq b6 i⟩
lemma e5
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (hl:0 < awq.awS.length) (hr:0 < awq.awR.length)
  (i:Fin (P.awt awq.awz.awz).length)
  (a7 :
   (bQ P awq ae hl hr i).val <
    awq.awS.length) :
  c2 P awq ae hl hr
    ⟨awq.awz.awz,i⟩ =
   ⟨bP P awq awq.awz.awz,
    eM P awq ae
     (Fin.castAdd 1
      (ig
       P awq ae hl hr i a7))⟩:=by
 change
  (i.val+gT ..) %
    (awq.awS.length+awq.awR.length) <
   awq.awS.length at a7
 simp [c2,a7]
lemma er
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (hl:0 < awq.awS.length) (hr:0 < awq.awR.length)
  (i:Fin (P.awt awq.awz.awz).length)
  (a7 :
   ¬(bQ P awq ae hl hr i).val <
    awq.awS.length) :
  c2 P awq ae hl hr
    ⟨awq.awz.awz,i⟩ =
   ⟨bO P awq,
    db P awq ae
     ((hA
      P awq ae hl hr i
       (Nat.le_of_not_gt a7)).addNat 1)⟩:=by
 change
  ¬(i.val+gT ..) %
    (awq.awS.length+awq.awR.length) <
   awq.awS.length at a7
 simp [c2,a7]
lemma fG
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (hl:0 < awq.awS.length) (hr:0 < awq.awR.length)
  {f:P.aV} (b6:f≠awq.awz.awz)
  (i:Fin (P.awt f).length) :
  c2 P awq ae hl hr ⟨f,i⟩ =
   ⟨bP P awq f,gA P awq b6 i⟩:=by
 simp [c2,b6]
lemma uo (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (o:P.ar) (t:I) :f2 P awq ae hl hr aj ((P.ba o).ca t) = (aw8 P awq).cX (a3 P awq aj) (((aw8 P awq).ba (c2
      P awq ae hl hr o)).ca t):=by
 rcases o with ⟨f,i⟩;by_cases b6:f=awq.awz.awz
 ·subst f;by_cases a7:(bQ P awq ae hl hr i).val < awq.awS.length
  ·rw [e5 _ _ _ _ _ i a7];convert aaj _ _ _ _ _ _ i t a7 using 1<;>rfl
  ·rw [er _ _ _ _ _ i a7]
   convert xm _ _ _ _ _ _ i t (by omega)
    using 1<;>rfl
 ·rw [fG _ _ _ _ _ b6 i];convert aer _ _ _ _ _ _ b6 i t using 1<;>rfl
lemma k8 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (o:P.ar) :(c2 P awq ae hl hr o).aL =
   P1.e4 o.aL:=by
 rcases o with ⟨f,i⟩;rcases eq_or_ne f awq.awz.awz with rfl | b6
 ·by_cases a7:(bQ P awq ae hl hr i).val < awq.awS.length
  ·rw [e5 _ _ _ _ _ i a7,ar.abJ,
    apN,List.getElem_of_eq (di ..)]
   erw [List.getElem_of_eq (fP P awq ae),
    av6 (by simpa [a6,eM] using a7),avy]
   exact aw9 P1.e4 (acL _ _ _ _ _ i a7)
  ·rw [er _ _ _ _ _ i a7,ar.abJ,
    apN,List.getElem_of_eq (c4 ..)]
   erw [List.getElem_of_eq (ec P awq ae),List.getElem_cons_succ,avy];exact aw9 P1.e4 (abn _ _ _ _ _ i (by omega))
 ·rw [fG _ _ _ _ _ b6 i,ar.abJ,
   apN,List.getElem_of_eq (eg _ _ b6)]
  erw [avy];rfl
lemma nn (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (o:P.ar) :(c2 P awq ae hl hr o).awY =
   o.awY.castSucc:=by rw [ar.awY,k8];exact P1.s4 o.aL
theorem ach
    (P : aa) (awq : aG P)
    (ae : awq.awz.an = false)
    (hl : 0 < awq.awS.length) (hr : 0 < awq.awR.length) :
    Function.Injective
      (c2 P awq ae hl hr) := by
  rintro ⟨f, i⟩ ⟨g, j⟩ h
  have hR := wt P awq
  have hR' := fun f => (hR f).symm
  have hO := agw P awq
  rcases eq_or_ne f awq.awz.awz with rfl | hf <;> rcases eq_or_ne g awq.awz.awz with rfl | hg
  on_goal 4 => simp only [fG _ _ _ _ _ hf, fG _ _ _ _ _ hg] at h
  on_goal 3 => by_cases hj : (bQ P awq ae hl hr j).val < awq.awS.length <;>
    simp only [e5, er, hj,
      fG _ _ _ _ _ hf, not_false_eq_true] at h
  on_goal 2 => by_cases hi : (bQ P awq ae hl hr i).val < awq.awS.length <;>
    simp only [e5, er, hi,
      fG _ _ _ _ _ hg, not_false_eq_true] at h
  on_goal 1 => have hI := @tE P awq ae hl hr i j
               by_cases hi : (bQ P awq ae hl hr i).val < awq.awS.length <;>
               by_cases hj : (bQ P awq ae hl hr j).val < awq.awS.length <;>
               simp only [e5, er, hi, hj,
                 not_false_eq_true] at h
  all_goals
    have h1 := congrArg Sigma.fst h
    have h2 := congrArg (fun o : (aw8 ..).ar => o.2.val) h
    simp [hO.eq_iff, hR, hR'] at h1
  all_goals try subst h1
  all_goals try contradiction
  all_goals simp
  all_goals try (apply hI; clear hI)
  all_goals ext; simp only [ahs] at *
  all_goals simp_all [eM, db, gA]
  exact (tsub_left_inj (not_lt.1 hi) (not_lt.1 hj)).1 h
def kA (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (al:P.aC) :
  (aw8 P awq).aC where
 aww:=
  c2
   P awq ae hl hr al.aww
 awv:=
  c2
   P awq ae hl hr al.awv
 cC:=by
  intro h
  exact al.cC
   (ach P awq ae hl hr h)
 cK:=by rw [nn];intro afl;apply al.cK;unfold cW at afl ⊢;rw [fi P awq];exact afl
 dc:=by rw [nn];intro afl;apply al.dc;unfold cW at afl ⊢;rw [fi P awq];exact afl
 awy:=al.awy
 awC:=by
  cases pU:al.awy with
  | same=>
    have b5:=al.awC;rw [pU] at b5
    change
     (c2 P awq ae hl hr al.awv).aL =
     (c2 P awq ae hl hr al.aww).aL
    rw [k8,k8]
    change
     P1.e4 al.awv.aL =
      P1.e4 al.aww.aL
    exact aw9 P1.e4 b5
  | awK=>
    have b5:=al.awC;rw [pU] at b5
    change
     (c2 P awq ae hl hr al.awv).aL =
     (c2 P awq ae hl hr al.aww).aL.flip
    rw [k8,k8]
    change
     P1.e4 al.awv.aL =
      (P1.e4 al.aww.aL).flip
    rw [←P2.agr];exact aw9 P1.e4 b5
@[simp]
lemma apD (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (al:P.aC) :(kA P awq ae hl hr al).aww = c2 P awq ae hl hr al.aww:=rfl
@[simp]
lemma apE (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (al:P.aC) :(kA P awq ae hl hr al).awv = c2 P awq ae hl hr al.awv:=rfl
@[simp]
lemma aop (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (al:P.aC) :(kA P awq ae hl hr al).awy = al.awy:=rfl
lemma agV (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (al:P.aC) (t:I) :f2 P awq ae hl hr aj (al.ao.aww.ca t) = f2 P awq ae hl hr aj (al.ao.awv.ca
     (al.ao.parameter t)):=by
 rw [aC.nw,aC.nx,uo,uo]
 simpa [kA,aP.br.parameter] using
  (aw8 ..).mX
   (a3 _ _ aj)
   (kA _ _ _ _ _ al) t
lemma zU (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) {x y:P.aJ} (c8:P.bo aj x y) :f2 P awq ae hl hr aj x =
   f2 P awq ae hl hr aj y:=by
 change Relation.EqvGen
  (aP.kw (P.bj _)) x y at c8
 induction c8 with
 | rel _ _ aj7=>
   cases aj7 with
   | awN ao aht t=>
     rcases aht with ⟨al,rfl⟩
     exact agV
      _ _ _ _ _ _ al t
 | refl=>rfl
 | symm _ _ _ ih=>exact ih.symm
 | trans _ _ _ _ _ ih₁ ih₂=>exact ih₁.trans ih₂
def d4 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :bc.dL awq.awS.length awq.awR.length → P.aX aj:=
 fun q=>
  P.cX aj
   ⟨awq.awz.awz,(eL P awq ae hl hr).symm q⟩
lemma qk (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :Continuous (d4 P awq ae hl hr aj):=
 (P.mW _).comp
  (continuous_sigmaMk.comp (eL _ ..).symm.continuous)
@[simp]
lemma ll (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (z:ag (P.awt awq.awz.awz).length) :d4 P awq ae hl hr aj (eL P awq ae hl hr z) =
   P.cX aj ⟨awq.awz.awz,z⟩:=by simp [d4]
def gI (P:aa) (awq:aG P) (ae:awq.awz.an=false) :ag ((aw8 P awq).awt (bP P awq awq.awz.awz)).length → bc.dL awq.awS.length awq.awR.length:=
 fun z=>
  @Quotient.mk''
   (bc.c7 awq.awS.length awq.awR.length)
   (bc.ct awq.awS.length awq.awR.length)
   (.inl ((cD P awq ae).symm z))
lemma oF (P:aa) (awq:aG P) (ae:awq.awz.an=false) :Continuous (gI P awq ae):=
 axj.comp
  (continuous_inl.comp (cD _ ..).symm.continuous)
def iC (P:aa) (awq:aG P) (ae:awq.awz.an=false) :ag ((aw8 P awq).awt (bO P awq)).length → bc.dL awq.awS.length awq.awR.length:=
 fun z=>
  @Quotient.mk''
   (bc.c7 awq.awS.length awq.awR.length)
   (bc.ct awq.awS.length awq.awR.length)
   (.inr ((cS P awq ae).symm z))
lemma pO (P:aa) (awq:aG P) (ae:awq.awz.an=false) :Continuous (iC P awq ae):=
 axj.comp
  (continuous_inr.comp (cS _ ..).symm.continuous)
@[simp]
lemma al0 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (z:ag (awq.awS.length+1)) :gI P awq ae (cD P awq ae z) = @Quotient.mk'' (bc.c7 awq.awS.length awq.awR.length) (bc.ct awq.awS.length awq.awR.length)
    (.inl z):=by simp [gI]
@[simp]
lemma amI (P:aa) (awq:aG P) (ae:awq.awz.an=false) (z:ag (awq.awR.length+1)) :iC P awq ae (cS P awq ae z) = @Quotient.mk'' (bc.c7 awq.awS.length awq.awR.length) (bc.ct awq.awS.length awq.awR.length)
    (.inr z):=by simp [iC]
def jw (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :ag ((aw8 P awq).awt (bP P awq awq.awz.awz)).length → P.aX aj:=
 d4
   P awq ae hl hr aj ∘
  gI P awq ae
lemma vi (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :Continuous (jw P awq ae hl hr aj):=
 (qk _ ..).comp
  (oF _ ..)
def g2 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :ag ((aw8 P awq).awt (bO P awq)).length → P.aX aj:=
 d4
   P awq ae hl hr aj ∘
  iC P awq ae
lemma wR (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :Continuous (g2 P awq ae hl hr aj):=
 (qk _ ..).comp
  (pO _ ..)
def l7 (P:aa) (awq:aG P) {f:P.aV} (b6:f≠awq.awz.awz) (aj:P.af) :ag ((aw8 P awq).awt (bP P awq f)).length → P.aX aj:=
 fun z=>
  P.cX aj
   ⟨f,(hB P awq b6).symm z⟩
lemma uq (P:aa) (awq:aG P) {f:P.aV} (b6:f≠awq.awz.awz) (aj:P.af) :Continuous (l7 P awq b6 aj):=
 (P.mW _).comp
  (continuous_sigmaMk.comp (hB _ _ b6).symm.continuous)
@[simp]
lemma ahu (P:aa) (awq:aG P) {f:P.aV} (b6:f≠awq.awz.awz) (aj:P.af) (z:ag (P.awt f).length) :l7 P awq b6 aj (hB P awq b6 z) =
   P.cX aj ⟨f,z⟩:=by simp [l7]
def f3
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (hl:0 < awq.awS.length) (hr:0 < awq.awR.length)
  (aj:P.af) (f:P.aV) :
  ag
    ((aw8 P awq).awt (bP P awq f)).length →
   P.aX aj:=by
 classical
 by_cases b6:f=awq.awz.awz
 ·subst f
  exact jw
   P awq ae hl hr aj
 ·exact l7 P awq b6 aj
lemma abo (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (f:P.aV) :Continuous (f3
   P awq ae hl hr aj f):=by
 by_cases b6:f=awq.awz.awz
 ·subst f
  simpa [f3] using
   vi
    _ ..
 ·simpa [f3,b6] using
   uq _ _ b6 _
def nZ (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (j:Fin (P.eG.length+1)) :ag ((aw8 P awq).awt (aH P awq j)).length → P.aX aj:=
 Fin.lastCases
  (g2 P awq ae hl hr aj)
  (fun f=>f3 P awq ae hl hr aj f)
  j
@[simp]
lemma tF (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :nZ P awq ae hl hr aj (Fin.last P.eG.length) = g2 P awq ae hl hr aj:=Fin.lastCases_last
@[simp]
lemma rb (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (f:P.aV) :nZ P awq ae hl hr aj f.castSucc = f3 P awq ae hl hr aj f:=awh f
lemma yI (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (j:Fin (P.eG.length+1)) :Continuous (nZ
   P awq ae hl hr aj j):=by
 induction j using Fin.lastCases with
 | last=>
   rw [tF]
   exact wR
    _ ..
 | cast f=>
   rw [rb]
   exact abo
    _ _ _ _ _ _ f
def nH (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (q:(aw8 P awq).aV) :ag ((aw8 P awq).awt q).length →
   P.aX aj:=by
 let j:=(aH P awq).symm q;have hq:aH P awq j=q:=(aH P awq).apply_symm_apply q
 exact hq▸nZ
  P awq ae hl hr aj j
lemma adD (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (q:(aw8 P awq).aV) :Continuous (nH
   P awq ae hl hr aj q):=by
 let j:=(aH ..).symm q;have hq:=(aH ..).apply_symm_apply q;cases hq
 exact yI
  _ _ _ _ _ _ j
@[simp]
lemma apg (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (f:P.aV) :nH P awq ae hl hr aj (bP P awq f) = f3
    P awq ae hl hr aj f:=by
 unfold nH;dsimp only
 have hj :
   (aH ..).symm (bP _ _ f)=f.castSucc:=(aH P awq).symm_apply_eq.mpr rfl
 cases hj
 exact rb
  _ _ _ _ _ _ f
@[simp]
lemma aoq (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :nH P awq ae hl hr aj (bO P awq) = g2
    P awq ae hl hr aj:=by
 unfold nH;dsimp only
 have hj :
   (aH ..).symm (bO ..) =
    Fin.last P.eG.length:=(aH P awq).symm_apply_eq.mpr rfl
 cases hj
 exact tF
  _ ..
def dp (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :(aw8 P awq).aJ → P.aX aj:=
 fun x=>nH
  P awq ae hl hr aj x.1 x.2
lemma aes (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :Continuous (dp
   P awq ae hl hr aj):=by
 apply axf
 exact adD
  _ _ _ _ _ _
@[simp]
lemma n0 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (f:P.aV) (z:ag ((aw8 P awq).awt (bP P awq f)).length) :dp P awq ae hl hr aj ⟨bP P awq f,z⟩ = f3
    P awq ae hl hr aj f z:=by simp [dp]
@[simp]
lemma vU (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (z:ag ((aw8 P awq).awt (bO P awq)).length) :dp P awq ae hl hr aj ⟨bO P awq,z⟩ = g2
    P awq ae hl hr aj z:=by simp [dp]
@[simp]
lemma tG
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (hl:0 < awq.awS.length) (hr:0 < awq.awR.length)
  (aj:P.af) :
  f3
    P awq ae hl hr aj awq.awz.awz =
   jw
    P awq ae hl hr aj:=by
 simp [f3]
@[simp]
lemma tH
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (hl:0 < awq.awS.length) (hr:0 < awq.awR.length)
  (aj:P.af)
  {f:P.aV} (b6:f≠awq.awz.awz) :
  f3
    P awq ae hl hr aj f =
   l7 P awq b6 aj:=by
 simp [f3,b6]
@[simp]
lemma xX (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (z:ag (awq.awS.length+1)) :jw P awq ae hl hr aj (cD P awq ae z) = d4 P awq ae hl hr aj (@Quotient.mk'' (bc.c7 awq.awS.length awq.awR.length) (bc.ct awq.awS.length awq.awR.length)
     (.inl z)):=by simp [jw]
@[simp] theorem aak
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (hl:0 < awq.awS.length) (hr:0 < awq.awR.length)
  (aj:P.af)
  (z:ag (awq.awR.length+1)) :
  g2
    P awq ae hl hr aj
    (cS P awq ae z) =
   d4
    P awq ae hl hr aj
    (@Quotient.mk'' (bc.c7 awq.awS.length awq.awR.length) (bc.ct awq.awS.length awq.awR.length)
     (.inr z)):=by simp [g2]
lemma sl (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) {f:P.aV} (b6:f≠awq.awz.awz) (z:ag (P.awt f).length) :dp P awq ae hl hr aj ⟨bP P awq f,hB P awq b6 z⟩ =
   P.cX aj ⟨f,z⟩:=by rw [n0,tH _ _ _ _ _ _ b6,ahu]
lemma lM (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (z:ag (awq.awS.length+1)) :dp P awq ae hl hr aj ⟨bP P awq awq.awz.awz,cD P awq ae z⟩ = d4 P awq ae hl hr aj (@Quotient.mk'' (bc.c7 awq.awS.length awq.awR.length) (bc.ct awq.awS.length awq.awR.length)
     (.inl z)):=by rw [n0,tG,xX]
lemma mE (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (z:ag (awq.awR.length+1)) :dp P awq ae hl hr aj ⟨bO P awq,cS P awq ae z⟩ = d4 P awq ae hl hr aj (@Quotient.mk'' (bc.c7 awq.awS.length awq.awR.length) (bc.ct awq.awS.length awq.awR.length)
     (.inr z)):=by rw [vU,aak]
lemma aet (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (t:I) :dp P awq ae hl hr aj ⟨bP P awq awq.awz.awz,cD P awq ae (ag.awG (Fin.last awq.awS.length) t)⟩ = dp P awq ae hl hr aj ⟨bO P awq,cS P awq ae (ag.awG (0:Fin (awq.awR.length+1))
       (σ t))⟩:=by
 rw [lM,mE]
 apply aw9
  (d4 _ _ _ _ _ _)
 apply auE
 exact Relation.EqvGen.rel _ _
  (bc.bU.awN t)
lemma yJ (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (o:P.ar) (t:I) :dp P awq ae hl hr aj (((aw8 P awq).ba (c2 P awq ae hl hr o)).ca t) =
   P.cX aj ((P.ba o).ca t):=by
 rcases o with ⟨f,i⟩;by_cases b6:f=awq.awz.awz
 ·subst f;by_cases a7:(bQ P awq ae hl hr i).val < awq.awS.length
  ·rw [e5 _ _ _ _ _ i a7];change dp _ _ _ _ _ _ ⟨bP _ _ awq.awz.awz,ag.awG (eM P awq ae (Fin.castAdd 1 (ig _ _ _ _ _ i a7))) t⟩=_;rw [←oE,lM,←oh _ _ _ _ _ i t a7,ll]; rfl
  ·rw [er _ _ _ _ _ i a7]
   change dp _ _ _ _ _ _ ⟨bO ..,ag.awG (db P awq ae
    ((hA _ _ _ _ _ i (by omega)).addNat 1)) t⟩=_
   rw [←lL,mE,
    ←mJ _ _ _ _ _ i t (by omega),
    ll]; rfl
 ·rw [fG _ _ _ _ _ b6 i];change dp _ _ _ _ _ _ ⟨bP _ _ f,ag.awG (gA _ _ b6 i) t⟩=_;rw [←mK _ _ b6 i t,sl]; rfl
lemma l8 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (q:(aw8 P awq).ar) (e:P.awF) (iK:q.awY=e.castSucc) :∃ o:P.ar,
   c2 P awq ae hl hr o=q:=by
 rcases q with ⟨qf,j⟩;have:=j.isLt;have:=d2 P awq ae;have:=eo P awq ae;rcases kO _ _ qf with ⟨f,rfl⟩ | rfl
 ·by_cases b6:f=awq.awz.awz
  ·subst f;by_cases hj:j.val < awq.awS.length
   ·obtain ⟨i,hi⟩:=sT _ _ _ _ _ (Fin.castAdd _ ⟨j,hj⟩);exact ⟨⟨_,i⟩,by rw [e5 _ _ _ _ _ i (by rw [hi]; exact hj)]; simp [Fin.ext_iff]; exact (aw9 Fin.val hi :)⟩
   ·rw [show (⟨_,j⟩:(aw8 ..).ar)=cQ P awq ae by simp [cQ,Fin.ext_iff]; omega,f1] at iK;exact (P1.fl e iK.symm).elim
  ·exact ⟨⟨f,j.val,by rw [←f8 _ _ b6]; exact j.isLt⟩,by rw [fG _ _ _ _ _ b6]; rfl⟩
 ·by_cases hj:j.val=0
  ·rw [show (⟨bO ..,j⟩:(aw8 ..).ar)=dq P awq ae by simp [dq,Fin.ext_iff,hj],km] at iK
   exact (P1.fl e iK.symm).elim
  ·obtain ⟨i,hi⟩:=sT _ _ _ _ _ (Fin.natAdd awq.awS.length ⟨j.val - 1,by omega⟩)
   have hv:=aw9 Fin.val hi;simp at hv;exact ⟨⟨_,i⟩,by rw [er _ _ _ _ _ i (by omega)]; simp only [Sigma.mk.inj_iff,heq_eq_eq,true_and,Fin.ext_iff,db,Fin.val_addNat,wO]; omega⟩
lemma gM {P:aa} (al:P.aC) :
  al.awv.awY=al.aww.awY:=by have:=al.awC;cases h:al.awy<;>simp_all [ar.awY]
lemma my {P:aa} (p q:P.aC) (mQ:p.aww=q.aww) (zc:p.awv=q.awv) :
  p.awy=q.awy:=by
 have h1:=aw9 ar.aL mQ;have h2:=aw9 ar.aL zc;have hp:=p.awC;have hq:=q.awC
 cases hd:p.awy<;>cases he:q.awy<;>simp [hd,he] at hp hq<;>
  first | rfl | (rw [hp,hq,h1] at h2; generalize q.aww.aL=d at h2; cases d<;>simp [ad.flip] at h2)
lemma mz {P:aa} (p q:P.aC) (mQ:p.aww=q.aww) (zc:p.awv=q.awv) (pU:p.awy=q.awy) :
  p=q:=by cases p;cases q;simp_all
lemma lU (P:aa) (awq:aG P) (ae:awq.awz.an=false) (aj:P.af) (q:(aw8 P awq).ar) (iK:q.awY=a5 P) :q=cQ P awq ae ∨
   q=dq P awq ae:=by
 by_cases hs:q=cQ P awq ae
 ·exact Or.inl hs
 obtain ⟨_,_,hU⟩:=(a3 _ _ aj).nB
  (cQ P awq ae)
  (by rw [f1]; exact qW _ _)
 exact Or.inr ((hU q ⟨avC hs,by rw [f1,iK]⟩).trans
  (hU _ ⟨oC _ _ _,
   by rw [km,f1]⟩).symm)
lemma qX
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (hl:0 < awq.awS.length) (hr:0 < awq.awR.length)
  (aj:P.af)
  (q:(aw8 P awq).aC) (e:P.awF)
  (pX:q.aww.awY=e.castSucc) :
  ∃ r:P.aC,
   kA P awq ae hl hr r=q:=by
 have ht:=(gM q).trans pX;obtain ⟨s,hs⟩:=l8 _ _ _ _ _ q.aww e pX;obtain ⟨u,hu⟩:=l8 _ _ _ _ _ q.awv e ht
 have hse:s.awY=e:=atX _
  (by rw [←nn P awq ae hl hr,hs,pX])
 have hue:u.awY=e:=atX _
  (by rw [←nn P awq ae hl hr,hu,ht])
 have hI:¬P.cW s.awY:=fun hb=>q.cK (by
  unfold cW at hb ⊢;rw [pX,←hse];exact (fi ..).symm.trans hb)
 obtain ⟨r,hrs⟩:=aj.u8 s hI;obtain ⟨_,_,hU⟩:=aj.nB s hI;have h1:=(aw9 (c2 _ _ _ _ _) hrs).trans hs
 have h2:=(aw9 (c2 _ _ _ _ _) ((hU r.awv ⟨fun h=>r.cC (hrs.trans h),
  (gM r).trans (aw9 _ hrs)⟩).trans
  (hU u ⟨fun h=>q.cC (hs.symm.trans (by rw [h]; exact hu)),hue.trans hse.symm⟩).symm)).trans hu
 exact ⟨r,mz (kA ..) q h1 h2
  (my (kA ..) q h1 h2)⟩
lemma o1 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (t:I) :dp P awq ae hl hr aj (((aw8 P awq).ba (cQ P awq ae)).ca t) = dp P awq ae hl hr aj (((aw8 P awq).ba (dq P awq ae)).ca
       (σ t)):=by rw [←m4 _ _ _ t,←m5 _ _ _ (σ t)];exact aet ..
lemma aeu (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (q:(aw8 P awq).aC) (t:I) :dp P awq ae hl hr aj (q.ao.aww.ca t) = dp P awq ae hl hr aj (q.ao.awv.ca
     (q.ao.parameter t)):=by
 rcases Fin.eq_castSucc_or_eq_last q.aww.awY with ⟨e,iK⟩ | iK
 ·obtain ⟨r,rfl⟩:=qX _ _ ae hl hr aj q e iK;rw [aC.nw,aC.nx];simpa [yJ,aP.br.parameter] using P.mX _ r t
 rcases lU _ _ _ aj q.aww iK with hs | hs<;>
 rcases lU _ _ ae aj q.awv ((gM q).trans iK) with ht | ht;on_goal 4=>exact (q.cC (hs.trans ht.symm)).elim
 on_goal 1=>exact (q.cC (hs.trans ht.symm)).elim
 all_goals
  have hc:=q.awC
  rw [aC.nw,aC.nx]
  cases hd:q.awy<;>simp [hd,hs,ht,aP.br.parameter,aP.eD.j0] at hc ⊢
 ·exact o1 _ _ _ _ _ _ t
 ·simpa using (o1 _ _ _ _ _ _ (σ t)).symm
lemma wS (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) {x y:(aw8 P awq).aJ} (c8 :(aw8 P awq).bo (a3 P awq aj) x y) :dp P awq ae hl hr aj x =
   dp P awq ae hl hr aj y:=by
 change Relation.EqvGen
  (aP.kw ((aw8 ..).bj (a3 _ _ aj))) x y at c8
 induction c8 with
 | rel _ _ aj7=>
   cases aj7 with
   | awN ao aht t=>
     rcases aht with ⟨al,rfl⟩
     exact aeu
      _ _ _ _ _ _ al t
 | refl=>rfl
 | symm _ _ _ ih=>exact ih.symm
 | trans _ _ _ _ _ ih₁ ih₂=>exact ih₁.trans ih₂
def t7 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :P.aX aj → (aw8 P awq).aX (a3 P awq aj):=
 Quotient.lift
  (f2 P awq ae hl hr aj)
  (fun _ _ c8=>zU P awq ae hl hr aj c8)
def rv (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :(aw8 P awq).aX (a3 P awq aj) → P.aX aj:=
 Quotient.lift
  (dp P awq ae hl hr aj)
  (fun _ _ c8=>wS P awq ae hl hr aj c8)
@[simp]
lemma rd (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (x:P.aJ) :t7 P awq ae hl hr aj (P.cX aj x) = f2 P awq ae hl hr aj x:=rfl
@[simp]
lemma xY (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (y:(aw8 P awq).aJ) :rv P awq ae hl hr aj ((aw8 P awq).cX (a3 P awq aj) y) = dp P awq ae hl hr aj y:=rfl
lemma xZ (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (q:bc.dL awq.awS.length awq.awR.length) :rv P awq ae hl hr aj (gd P awq ae aj q) = d4
    P awq ae hl hr aj q:=by
 induction q using awl
 case _ x=>rcases x with z | z<;>rw [j1];exacts [lM _ _ _ _ _ _ z,mE _ _ _ _ _ _ z]
lemma pP (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (q:bc.dL awq.awS.length awq.awR.length) :t7 P awq ae hl hr aj (d4 P awq ae hl hr aj q) =
   gd P awq ae aj q:=by rw [d4,rd,pj];simp [iI]
lemma m6 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (aj:P.af) (z:ag ((aw8 P awq).awt (bP P awq awq.awz.awz)).length) :gd P awq ae aj (gI P awq ae z) = (aw8 P awq).cX (a3 P awq aj)
    ⟨bP P awq awq.awz.awz,z⟩:=by rw [gI,j1];simp [fe]
lemma om (P:aa) (awq:aG P) (ae:awq.awz.an=false) (aj:P.af) (z:ag ((aw8 P awq).awt (bO P awq)).length) :gd P awq ae aj (iC P awq ae z) = (aw8 P awq).cX (a3 P awq aj)
    ⟨bO P awq,z⟩:=by rw [iC,j1];simp [fe]
lemma zn (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (x:P.aJ) :rv P awq ae hl hr aj (f2 P awq ae hl hr aj x) =
   P.cX aj x:=by
 rcases x with ⟨f,z⟩;by_cases b6:f=awq.awz.awz
 ·subst f;erw [pj,xZ,ll]
 ·rw [s8 _ _ _ _ _ _ b6,jN,xY,sl]
lemma yK (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) (y:(aw8 P awq).aJ) :t7 P awq ae hl hr aj (dp P awq ae hl hr aj y) = (aw8 P awq).cX
    (a3 P awq aj) y:=by
 rcases y with ⟨q,z⟩;rcases kO _ _ q with ⟨f,rfl⟩ | rfl
 ·by_cases b6:f=awq.awz.awz
  ·subst f;erw [n0,tG,pP,m6]
  ·erw [n0,tH _ _ _ _ _ _ b6,rd,s8 _ _ _ _ _ _ b6,jN];simp
 ·erw [vU,pP,om]
def aev (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :fd P (aw8 P awq) aj
   (a3 P awq aj) where
 agC:=f2 P awq ae hl hr aj
 acu:=dp P awq ae hl hr aj
 abc:=
  agU
   P awq ae hl hr aj
 z5:=
  aes
   P awq ae hl hr aj
 aay:=fun _ _ c8=>
  zU
   P awq ae hl hr aj c8
 yh:=fun _ _ c8=>
  wS
   P awq ae hl hr aj c8
 acv:=
  zn
   P awq ae hl hr aj
 abd:=
  yK
   P awq ae hl hr aj
lemma ur (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :P.b3 (aw8 P awq) aj (a3 P awq aj):=(aev P awq ae hl hr aj).cH
def kB (P:aa) (awq:aG P) :Fin (P.eG.length+1) ≃ Fin (P.eG.length+1):=Equiv.swap awq.awz.awz.castSucc (Fin.last P.eG.length)
def qY (P:aa) (awq:aG P) :(aw8 P awq.flip).aV ≃ (aw8 P awq).aV:=
 ((aH P awq.flip).symm.trans (kB P awq)).trans
   (aH P awq)
@[simp]
lemma af6 (P:aa) (awq:aG P) :qY P awq (bP P awq.flip awq.awz.awz) =
   bO P awq:=by simp [qY,kB,bP,bO]
@[simp]
lemma akY (P:aa) (awq:aG P) :qY P awq (bO P awq.flip) =
   bP P awq awq.awz.awz:=by simp [qY,kB,bP,bO]
@[simp]
lemma ah6 (P:aa) (awq:aG P) {f:P.aV} (b6:f≠awq.awz.awz) :qY P awq (bP P awq.flip f) =
   bP P awq f:=by simp [qY,kB,bP,at7 (fun h=>b6 (atX _ h)) (asl f)]
def qZ (P:aa) (awq:aG P) :(aw8 P awq.swap).aV ≃ (aw8 P awq).aV:=
 ((aH P awq.swap).symm.trans (kB P awq)).trans
   (aH P awq)
@[simp]
lemma af7 (P:aa) (awq:aG P) :qZ P awq (bP P awq.swap awq.awz.awz) =
   bO P awq:=by simp [qZ,kB,bP,bO]
@[simp]
lemma akZ (P:aa) (awq:aG P) :qZ P awq (bO P awq.swap) =
   bP P awq awq.awz.awz:=by simp [qZ,kB,bP,bO]
@[simp]
lemma ah7 (P:aa) (awq:aG P) {f:P.aV} (b6:f≠awq.awz.awz) :qZ P awq (bP P awq.swap f) =
   bP P awq f:=by simp [qZ,kB,bP,at7 (fun h=>b6 (atX _ h)) (asl f)]
def f4 (P:aa) (_cut:aG P) :aY (Fin (P.cb+1))
   (Fin (P.cb+1)) where
 bz:=Equiv.refl _
 reverse:=fun e↦decide (e=a5 P)
def tI (P:aa) (awq:aG P) :aY (aw8 P awq.swap).awF
   (aw8 P awq).awF:=by
 change
  aY (Fin (P.cb+1))
   (Fin (P.cb+1))
 exact f4 P awq
@[simp]
lemma aor (P:aa) (awq:aG P) (e:Fin (P.cb+1)) :(f4 P awq).bz e=e:=rfl
@[simp]
lemma aos (P:aa) (awq:aG P) :(f4 P awq).bk (.awP (a5 P)) =
   .awQ (a5 P):=by simp [f4,aY.bk]
@[simp]
lemma aot (P:aa) (awq:aG P) :(f4 P awq).bk (.awQ (a5 P)) =
   .awP (a5 P):=by simp [f4,aY.bk]
@[simp]
lemma afm (P:aa) (awq:aG P) (d:P.gQ) :(f4 P awq).bk (P1.e4 d) =
   P1.e4 d:=by have:=P1.fl (ai d);cases d<;>simp_all [f4,aY.bk,ai,P1.gR,a5]
@[simp]
lemma aaN (P:aa) (awq:aG P) (aws:List P.gQ) :(a6 aws).map (f4 P awq).bk =
   a6 aws:=by erw [av4];apply List.map_congr_left;intro d _hd;exact afm _ _ d
lemma agW (P:aa) (awq:aG P) :(c3 P awq.swap).map
    (f4 P awq).bk |>.IsRotated
   (dN P awq):=by
 cases h:awq.awz.an
 ·rw [fP P awq.swap (by simpa using h),
   ec _ _ h]
  simp; exact aaE (l:=a6 awq.awR)
 ·rw [qa P awq.swap (by simpa using h),
   kj _ _ h]
  simp [←aY.zK]; exact aaE (l:=[ad.awP (a5 P)])
lemma aiU (P:aa) (awq:aG P) :(dN P awq.swap).map
    (f4 P awq).bk |>.IsRotated
   (c3 P awq):=by
 cases h:awq.awz.an
 ·rw [ec P awq.swap (by simpa using h),
   fP _ _ h]
  simp; exact aaE (l:=[ad.awP (a5 P)])
 ·rw [kj P awq.swap (by simpa using h),
   qa _ _ h]
  simp [←aY.zK]; exact aaE (l:=a8 (a6 awq.awS))
lemma acM (P:aa) (awq:aG P) :(((aw8 P awq.swap).awt (bP P awq.swap awq.awz.awz)).map (tI P awq).bk).IsRotated
   ((aw8 P awq).awt (bO P awq)):=by
 rw [show awq.awz.awz=awq.swap.awz.awz from rfl,di,c4]
 exact agW ..
lemma ah8 (P:aa) (awq:aG P) :(((aw8 P awq.swap).awt (bO P awq.swap)).map (tI P awq).bk).IsRotated ((aw8 P awq).awt
    (bP P awq awq.awz.awz)):=by rw [c4,di];exact aiU ..
lemma afn (P:aa) (awq:aG P) {f:P.aV} (b6:f≠awq.awz.awz) :((aw8 P awq.swap).awt (bP P awq.swap f)).map (tI P awq).bk =
   (aw8 P awq).awt (bP P awq f):=by
 rw [eg P awq.swap (by simpa using b6),eg _ _ b6]
 exact aaN P awq _
def agX (P:aa) (awq:aG P) :
  av (aw8 P awq.swap) (aw8 P awq) where
 bv:=tI P awq
 aH:=qZ P awq
 a4:=by
  intro q;rcases kO P awq.swap q with ⟨f,rfl⟩ | rfl
  ·by_cases b6:f=awq.awz.awz
   ·subst f
    simpa only [af7] using
     acM P awq
   ·rw [afn P awq b6,
     ah7 P awq b6,eg P awq b6]
    exact afs _
  ·simpa only [akZ] using
    ah8 P awq
def nI (P:aa) (awq:aG P) :
  aY (aw8 P awq.flip).awF (aw8 P awq).awF:=by
 change
  aY (Fin (P.cb+1))
   (Fin (P.cb+1))
 exact aY.refl _
@[simp]
lemma af8 (P:aa) (awq:aG P) (d:(aw8 P awq.flip).gQ) :
  (nI P awq).bk d=d:=by cases d<;>rfl
@[simp]
lemma t8 (P:aa) (awq:aG P) (aws:List (aw8 P awq.flip).gQ) :aws.map (nI P awq).bk=aws:=List.map_id'' (af8 _ _) aws
lemma acN (P:aa) (awq:aG P) :((aw8 P awq.flip).awt (bP P awq.flip awq.awz.awz)).map (nI P awq).bk = (aw8 P awq).awt (bO P awq):=(aw9 (List.map _) (di P awq.flip)).trans ((t8 ..).trans ((abK ..).trans (c4 ..).symm))
lemma ah9 (P:aa) (awq:aG P) :((aw8 P awq.flip).awt (bO P awq.flip)).map (nI P awq).bk = (aw8 P awq).awt (bP P awq awq.awz.awz):=(aw9 (List.map _) (c4 P awq.flip)).trans ((t8 ..).trans ((alq ..).trans (di ..).symm))
lemma afo (P:aa) (awq:aG P) {f:P.aV} (b6:f≠awq.awz.awz) :((aw8 P awq.flip).awt (bP P awq.flip f)).map (nI P awq).bk =
   (aw8 P awq).awt (bP P awq f):=by
 rw [eg P awq.flip (by simpa using b6),eg _ _ b6]
 exact t8 ..
def xI (P:aa) (awq:aG P) :
  av (aw8 P awq.flip) (aw8 P awq) where
 bv:=nI P awq
 aH:=qY P awq
 a4:=by
  intro q;rcases kO P awq.flip q with ⟨f,rfl⟩ | rfl
  ·by_cases b6:f=awq.awz.awz
   ·subst f;rw [acN,af6,c4];exact afs _
   ·rw [afo P awq b6,
     ah6 P awq b6,eg P awq b6]
    exact afs _
  ·rw [ah9,
    akY,di]
   exact afs _
lemma adE (P:aa) (awq:aG P) (ae:awq.awz.an=true) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :P.b3 (aw8 P awq) aj
   (a3 P awq aj):=by exact (ur P awq.flip (by simp [dd.flip,ae]) (by simpa [aG.flip] using hr) (by simpa [aG.flip] using hl) _).trans ((xI ..).cH _ _)
lemma aal (P:aa) (awq:aG P) (hl:0 < awq.awS.length) (hr:0 < awq.awR.length) (aj:P.af) :P.b3 (aw8 P awq) aj
   (a3 P awq aj):=by cases h:awq.awz.an;exacts [ur _ _ h hl hr _,adE _ _ h hl hr _]
end P2
lemma fp.j3 :
  fp.et:=by
 rintro P Q ⟨awq,apM | ahv,⟨e⟩⟩ aj aF
 ·have h:=(aG.ab6 awq).mp apM;exact (P2.aal _ _ h.1 h.2 _).trans (e.cH _ aF)
 ·exact (ahv.alk aj).elim
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
lemma tJ :eK.et:=
 eK.j3
  gG.j3
  fp.j3
lemma iR.aia {P Q:aa} (zO:iR P Q) (aj:P.af) (aF:Q.af) :P.b3 Q aj aF:=
 zO.cH
  tJ aj aF
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
open au
namespace aE
abbrev aD {n:ℕ} (aws:List (ad (Fin n))) :
  aa where
 cb:=n
 eG:=[aws]
lemma ajs {n:ℕ} (aws:List (ad (Fin n))) :(aD aws).awt 0=aws:=rfl
abbrev aww {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :aa:=aD (([.awP a]++U)++(V++[.awQ a]++X))
abbrev awv {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :aa:=aD ((U++[.awQ a])++(X++[.awP a]++V))
def b4 {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :
  aG (aww a U V X) where
 awz:=.awP 0
 awS:=[.awP a]++U
 awR:=V++[.awQ a]++X
 a4:=.refl _
def bE {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :
  aG (awv a U V X) where
 awz:=.awP 0
 awS:=U++[.awQ a]
 awR:=X++[.awP a]++V
 a4:=.refl _
lemma lB {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :
  (b4 a U V X).fE:=by constructor<;>simp [b4]
lemma lC {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :
  (bE a U V X).fE:=by constructor<;>simp [bE]
def cj {n:ℕ} (a:Fin n) :
  aY (Fin (n+1)) (Fin (n+1)) where
 bz:=Equiv.swap a.castSucc (Fin.last n)
 reverse:=fun e↦e=a.castSucc
@[simp]
lemma pH {n:ℕ} (a:Fin n) :(cj a).bk (.awP a.castSucc) =
   .awQ (Fin.last n):=by simp [cj,aY.bk]
@[simp]
lemma vj {n:ℕ} (a:Fin n) :(cj a).bk (.awQ a.castSucc) =
   .awP (Fin.last n):=by simp [cj,aY.bk]
@[simp]
lemma oG {n:ℕ} (a:Fin n) :(cj a).bk (.awP (Fin.last n)) =
   .awP a.castSucc:=by simp [cj,aY.bk,(asl a).symm]
@[simp]
lemma tK {n:ℕ} (a:Fin n) :(cj a).bk (.awQ (Fin.last n)) =
   .awQ a.castSucc:=by simp [cj,aY.bk,(asl a).symm]
lemma al1 {n:ℕ} (a e:Fin n) (h:e≠a) (an:Bool) :(cj a).bk
    (if an then .awQ e.castSucc else .awP e.castSucc) =
   if an then .awQ e.castSucc else .awP e.castSucc:=by cases an<;>simp [cj,aY.bk,h,at7]
lemma hH {n:ℕ} (a:Fin n) (aws:List (ad (Fin n))) (ha:a∉aws.map ai) :(P2.a6 aws).map (cj a).bk =
   P2.a6 aws:=by
 induction aws with
 | nil=>rfl
 | cons d aws ih=>
  rcases d with e | e<;>simp_all [P2.a6,cj,aY.bk,
   at7,ai]<;>exact avC ha.1
def oH {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :(P2.aw8 (awv a U V X) (bE a U V X)).aV ≃ (P2.aw8 (aww a U V X) (b4 a U V X)).aV:=
 (P2.aH (awv a U V X) (bE a U V X)).symm.trans
  (P2.aH (aww a U V X) (b4 a U V X))
@[simp]
lemma yL {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :oH a U V X (P2.bP (awv a U V X) (bE a U V X) 0) = P2.bP (aww a U V X) (b4 a U V X) 0:=rfl
lemma abR {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :oH a U V X (P2.bO (awv a U V X) (bE a U V X)) = P2.bO (aww a U V X) (b4 a U V X):=rfl
lemma tL {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :(P2.aw8 (awv a U V X) (bE a U V X)).awt (P2.bP (awv a U V X) (bE a U V X) 0) = P2.c3 (awv a U V X) (bE a U V X):=P2.di _ _
lemma tM {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :(P2.aw8 (aww a U V X) (b4 a U V X)).awt (P2.bP (aww a U V X) (b4 a U V X) 0) = P2.c3 (aww a U V X) (b4 a U V X):=P2.di _ _
lemma vV {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :(P2.aw8 (awv a U V X) (bE a U V X)).awt (P2.bO (awv a U V X) (bE a U V X)) = P2.dN (awv a U V X) (bE a U V X):=P2.c4 (awv a U V X) (bE a U V X)
lemma vW {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :(P2.aw8 (aww a U V X) (b4 a U V X)).awt (P2.bO (aww a U V X) (b4 a U V X)) = P2.dN (aww a U V X) (b4 a U V X):=P2.c4 (aww a U V X) (b4 a U V X)
lemma oI {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) (haU:a∉U.map ai) :((P2.c3 (awv a U V X) (bE a U V X)).map (cj a).bk).IsRotated
    (P2.c3 (aww a U V X) (b4 a U V X)):=by
 simp only [bE,b4,dd.awP,P2.c3,P2.abg,P2.dZ,P2.uX,P2.a5,P1.a5,alg,auj]
 rw [show P2.a6 [ad.awQ a] =
   [ad.awQ a.castSucc] from rfl,
  show P2.a6 [ad.awP a] =
   [ad.awP a.castSucc] from rfl,
  auj,hH a U haU,vj,oG]
 exact aaE
lemma afq {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) (haV:a∉V.map ai) (ql:a∉X.map ai) :((P2.dN (awv a U V X) (bE a U V X)).map (cj a).bk).IsRotated
    (P2.dN (aww a U V X) (b4 a U V X)):=by
 simpa [bE,b4,dd.awP,P2.dN,P2.eW,P2.uX,P2.a5,P1.a5,hH a X ql,hH a V haV,
  show ∀ d l,P2.a6 (d::l)=P1.e4 d::P2.a6 l from fun _ _↦rfl] using
  (aaE (l:=ad.awQ a.castSucc::P2.a6 X) (l':=ad.awQ (Fin.last n)::P2.a6 V))
def af9 {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) (haU:a∉U.map ai) (haV:a∉V.map ai) (ql:a∉X.map ai) :av (P2.aw8 (awv a U V X) (bE a U V X))
   (P2.aw8 (aww a U V X) (b4 a U V X)) where
 bv:=cj a
 aH:=oH a U V X
 a4 q:=by
  rcases P2.kO (awv a U V X) (bE a U V X) q with
   ⟨f,rfl⟩ | rfl
  ·obtain rfl:f=0:=aq8 (Nat.lt_one_iff.1 f.2);exact oI a U V X haU
  ·exact afq a U V X haV ql
lemma aj8 {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) (haU:a∉U.map ai) (haV:a∉V.map ai) (ql:a∉X.map ai) :iR (aww a U V X) (awv a U V X):=⟨_,.p2 (fp.canonical _ _ (lB a U V X)),.p2 ⟨bE a U V X,.inl (lC a U V X),⟨af9 a U V X haU haV ql⟩⟩⟩
end aE
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
open Complex
open scoped ComplexConjugate
namespace ag
def wu (n:ℕ):ag n≃ₜag n where
 toFun z:=⟨conj z.val,by simpa using z.2⟩
 invFun z:=⟨conj z.val,by simpa using z.2⟩
 left_inv z:=ag.ext (conj_conj _)
 right_inv z:=ag.ext (conj_conj _)
 continuous_toFun:=axa.2 (avg.comp ag.continuous_val)
 continuous_invFun:=axa.2 (avg.comp ag.continuous_val)
@[simp]
lemma aph (n:ℕ) (z:ag n) :(wu n z).val=conj z.val:=rfl
lemma agY {n:ℕ} (i:Fin n) (t:I) :wu n (awG i t) =
   awG i.rev (σ t):=by
 apply ag.ext
 change conj (Circle.exp (cl i t):ℂ) =
  (Circle.exp (cl i.rev (σ t)):Circle)
 rw [←awf,←avU];congr 1;refine apT.2 ⟨-1,?_⟩;simp [cl,awu i.isLt];field_simp [i.pos.ne'];ring
end ag
namespace aa
open au
structure aK (P Q:aa) where
 bv:aY P.awF Q.awF
 aH:P.aV ≃ Q.aV
 cY:P.aV→Bool
 a4 :
  ∀ f,((P.awt f).map bv.bk).IsRotated
   (Q.b2 ⟨aH f,cY f⟩)
namespace aK
variable {P Q:aa}
abbrev bz (e:aK P Q):P.awF ≃ Q.awF:=e.bv.bz
lemma fV (e:aK P Q) (f:P.aV) :
  (P.awt f).length=(Q.awt (e.aH f)).length:=by simpa using (e.a4 f).perm.length_eq
lemma jz (e:aK P Q) (f:P.aV) (a:P.awF) :P.bl f a =
   Q.bl (e.aH f) (e.bz a):=by rw [←Q.ki ⟨_,e.cY f⟩,←((e.a4 f).map ai).perm.count_eq,bl,←au3 _ _ e.bz.injective];simp [av4,anp,aY.yf]
lemma pu (e:aK P Q) (a:P.awF) :
  P.cI a=Q.cI (e.bz a):=by unfold cI;exact avs e.aH _ _ fun f↦e.jz f a
lemma jJ (e:aK P Q) (a:P.awF) :
  P.cW a↔Q.cW (e.bz a):=by unfold cW;rw [e.pu]
lemma se (e:aK P Q) {f g:P.aV} (h:P.kZ f g) :Q.kZ (e.aH f) (e.aH g):=
 let ⟨a,hf,hg⟩:=h
 ⟨_,afp.1 ((afp.2 hf).trans_eq (e.jz f a)),afp.1 ((afp.2 hg).trans_eq (e.jz g a))⟩
lemma isConnected (e:aK P Q) (h:P.IsConnected):Q.IsConnected:=
 ⟨e.aH.nonempty_congr.mp h.1,fun q r↦by
  simpa [Function.onFun] using (h.2 (e.aH.symm q) (e.aH.symm r)).lift e.aH fun _ _↦e.se⟩
lemma ar7 {α:Type*} (aws:List (ad α)) (i:Fin aws.length) :(a8 aws).get
    ⟨i.val,by simpa only [ae3] using i.isLt⟩ =
   (aws.get i.rev).flip:=by simp [a8];congr 2;omega
def kd (e:aK P Q) (f:P.aV):ℕ:=Classical.choose (e.a4 f).symm
lemma acO (e:aK P Q) (f:P.aV) :(Q.b2 ⟨e.aH f,e.cY f⟩).rotate (e.kd f) = (P.awt f).map e.bv.bk:=aix (e.a4 f).symm
def mF (e:aK P Q) (aF:Q.af) (f:P.aV) (i:Fin (P.awt f).length) :
  Fin (Q.b2 ⟨e.aH f,e.cY f⟩).length:=by
 have amH:0 <
   (Q.b2 ⟨e.aH f,e.cY f⟩).length:=by simpa using at1 (aF.2.1 _)
 exact ⟨(i.val+e.kd f) % (Q.b2 ⟨e.aH f,e.cY f⟩).length,avk _ amH⟩
def oX (e:aK P Q) (aF:Q.af) (f:P.aV) (i:Fin (P.awt f).length) :Fin (Q.awt (e.aH f)).length:=
 let j:=(e.mF aF f i).cast
  (Q.mv (⟨e.aH f,e.cY f⟩:Q.dd))
 if e.cY f then j.rev else j
def fN (e:aK P Q) (f:P.aV) (t:I):I:=if e.cY f then σ t else t
@[simp]
lemma ar8 (e:aK P Q) (f:P.aV) (h:e.cY f=false) (t:I) :
  e.fN f t=t:=by simp [fN,h]
@[simp]
lemma asn (e:aK P Q) (f:P.aV) (h:e.cY f=true) (t:I) :
  e.fN f t=σ t:=by simp [fN,h]
@[simp]
lemma afr (e:aK P Q) (f:P.aV) (t:I) :
  e.fN f (e.fN f t)=t:=by
 cases h:e.cY f<;>
  simp [fN,h,au8]
lemma xn
  (e:aK P Q) (aF:Q.af)
  (f:P.aV) (i:Fin (P.awt f).length) :
  (Q.b2 ⟨e.aH f,e.cY f⟩).get
    (e.mF aF f i) =
   e.bv.bk ((P.awt f).get i):=by
 have hi:i.val < (Q.b2 ⟨e.aH f,e.cY f⟩).length:=by
  rw [Q.mv,←e.fV]
  exact i.2
 have:=aw9 (·[i.val]?) (e.acO f)
 simp [avw hi] at this
 simp only [apN]
 rw [←Option.some_inj,←this]
 simp [mF]
lemma t4 (e:aK P Q) (aF:Q.af) (f:P.aV) (i:Fin (P.awt f).length) :(Q.awt (e.aH f)).get (e.oX aF f i) =
   if e.cY f then
    (e.bv.bk ((P.awt f).get i)).flip
   else
    e.bv.bk ((P.awt f).get i):=by
 have h:=e.xn aF f i;simp only [apN] at h ⊢
 cases hr:e.cY f<;>
  simp only [oX,hr,↓reduceIte,ava,Bool.false_eq_true] at h ⊢<;>rw [←h]
 ·simp [b2]
 ·simp [b2,a8];congr 1;rw [Nat.sub_sub,avO 1]; rfl
def eV (e:aK P Q) (f:P.aV) :ag (P.awt f).length ≃ₜ ag (Q.awt (e.aH f)).length:=
 let je:=ag.iy (e.fV f) (e.kd f)
 if e.cY f then
  je.trans
   (ag.wu (Q.awt (e.aH f)).length)
 else
  je
lemma xf (e:aK P Q) (aF:Q.af) (f:P.aV) (i:Fin (P.awt f).length) (t:I) :e.eV f (ag.awG i t) =
   ag.awG (e.oX aF f i) (e.fN f t):=by
 have apS:(e.mF aF f i).cast (Q.mv ⟨e.aH f,e.cY f⟩) =
   ⟨(i.val+e.kd f) % (Q.awt (e.aH f)).length,avk _ (at1 (aF.2.1 (e.aH f)))⟩:=aq8 (by simp [mF])
 have hr:=ag.fD (e.fV f)
  (at1 (aF.2.1 (e.aH f))) (e.kd f) i t
 simp only [eV,oX,fN];rw [apS];cases e.cY f<;>simp [hr,ag.agY]
def bw (e:aK P Q) :P.aJ≃ₜQ.aJ:=
 (avb e.aH.bijective
   (fun f=>(e.eV f).isHomeomorph)).homeomorph
  (Sigma.map e.aH fun f=>e.eV f)
@[simp]
lemma zL (e:aK P Q) (x:P.aJ) :(e.bw x).1=e.aH x.1:=rfl
@[simp]
lemma ahW (e:aK P Q) (x:P.aJ) :(e.bw x).2=e.eV x.1 x.2:=rfl
def dV (e:aK P Q) (aF:Q.af) :P.ar→Q.ar
 | ⟨f,i⟩=>⟨e.aH f,e.oX aF f i⟩
@[simp]
lemma al5 (e:aK P Q) (aF:Q.af) (o:P.ar) :
  (e.dV aF o).1=e.aH o.1:=by cases o;rfl
@[simp]
lemma ky (e:aK P Q) (aF:Q.af) (o:P.ar) :(e.dV aF o).aL =
   if e.cY o.1 then
    (e.bv.bk o.aL).flip
   else
    e.bv.bk o.aL:=e.t4 aF o.1 o.2
lemma fr (e:aK P Q) (aF:Q.af) (o:P.ar) (t:I) :e.bw ((P.ba o).ca t) = (Q.ba (e.dV aF o)).ca (e.fN o.1 t):=avA rfl (axh (e.xf aF o.1 o.2 t))
lemma ak0
  (e:aK P Q) (aF:Q.af)
  (f:P.aV) :
  Function.Injective (e.oX aF f):=by
 intro i j hij
 have h:e.mF aF f i=e.mF aF f j:=by
  unfold oX at hij
  split_ifs at hij<;>simpa using hij
 have:=au9 (e.kd f) (aw9 Fin.val h :)
 rw [Nat.ModEq,Q.mv,←e.fV,apP i.2,
  apP j.2] at this
 exact aq8 this
lemma mw (e:aK P Q) (aF:Q.af) :
  Function.Injective (e.dV aF):=by rintro ⟨f,i⟩ ⟨g,j⟩ h;obtain rfl:=e.aH.injective (aw9 Sigma.fst h);obtain rfl:=e.ak0 aF f (eq_of_heq (Sigma.ext_iff.mp h).2);rfl
@[simp]
lemma p8 (e:aK P Q) (aF:Q.af) (o:P.ar) :
  (e.dV aF o).awY=e.bz o.awY:=by
 change ai (e.dV aF o).aL =
  e.bz (ai o.aL)
 rw [e.ky]
 cases e.cY o.1<;>
  simp [aY.yf,xE]
def yj (e:aK P Q) :P.ar ≃ Q.ar:=Equiv.sigmaCongr e.aH fun f=>(Fin.castOrderIso (e.fV f)).toEquiv
def cF (e:aK P Q) (aF:Q.af) :P.ar ≃ Q.ar:=
 Equiv.ofBijective (e.dV aF)
  ((atk _).mpr ⟨e.mw aF,Fintype.card_congr e.yj⟩)
@[simp]
lemma ajj (e:aK P Q) (aF:Q.af) (o:P.ar) :e.cF aF o=e.dV aF o:=rfl
@[simp]
lemma fu (e:aK P Q) (aF:Q.af) (o:Q.ar) :e.dV aF ((e.cF aF).symm o)=o:=(e.cF aF).apply_symm_apply o
def kC (ti tj:Bool) :aP.eD→aP.eD
 | .same=>if ti=tj then .same else .awK
 | .awK=>if ti=tj then .awK else .same
lemma vk (ti tj:Bool) (awy:aP.eD) (t:I) :(kC ti tj awy).homeomorph
    (if ti then σ t else t) =
   if tj then
    σ (awy.homeomorph t)
   else
    awy.homeomorph t:=by
 cases ti<;>cases tj<;>cases awy<;>
  simp [kC,aP.eD.j0,au8]
def lw (e:aK P Q) (aF:Q.af)
  (al:P.aC):Q.aC where
 aww:=e.dV aF al.aww
 awv:=e.dV aF al.awv
 cC:=(e.mw aF).ne al.cC
 cK:=by rw [e.p8,←e.jJ]; exact al.cK
 dc:=by rw [e.p8,←e.jJ]; exact al.dc
 awy:=kC
  (e.cY al.aww.1)
  (e.cY al.awv.1)
  al.awy
 awC:=by have h:=al.awC;rw [e.ky,e.ky];cases e.cY al.aww.1<;>cases e.cY al.awv.1<;>cases hd:al.awy<;>simp_all [kC,aY.acr]
@[simp]
lemma al6 (e:aK P Q) (aF:Q.af) (al:P.aC) :(e.lw aF al).aww = e.dV aF al.aww:=rfl
@[simp]
lemma al7 (e:aK P Q) (aF:Q.af) (al:P.aC) :(e.lw aF al).awv = e.dV aF al.awv:=rfl
@[simp]
lemma ajU (e:aK P Q) (aF:Q.af) (al:P.aC) :(e.lw aF al).awy = kC (e.cY al.aww.1) (e.cY al.awv.1) al.awy:=rfl
lemma mC (e:aK P Q) (aF:Q.af) (al:P.aC) (t:I) :e.bw (al.ao.aww.ca t) = (e.lw aF al).ao.aww.ca (e.fN al.aww.1 t):=e.fr aF al.aww t
lemma mD (e:aK P Q) (aF:Q.af) (al:P.aC) (t:I) :e.bw (al.ao.awv.ca t) = (e.lw aF al).ao.awv.ca (e.fN al.awv.1 t):=e.fr aF al.awv t
lemma aam (e:aK P Q) (aF:Q.af) (al:P.aC) (t:I) :(e.lw aF al).ao.parameter (e.fN al.aww.1 t) = e.fN al.awv.1 (al.ao.parameter t):=
 vk
  (e.cY al.aww.1)
  (e.cY al.awv.1)
  al.awy t
lemma ju (e:aK P Q) (_validP:P.af) (aF:Q.af) (al:P.aC) (t:I) :Q.bo aF (e.bw (al.ao.aww.ca t)) (e.bw (al.ao.awv.ca
     (al.ao.parameter t))):=by rw [e.mC aF,e.mD,←e.aam];exact aP.gy _ (ds aF _) _
lemma tC {α β:Type*} {r:α→α→Prop} {s:β→β→Prop} (f:α→β) (h:∀ x y,r x y→Relation.EqvGen s (f x) (f y)) {x y:α} (c8:Relation.EqvGen r x y) :
  Relation.EqvGen s (f x) (f y):=by
 induction c8 with
 | rel _ _ hr=>exact h _ _ hr
 | refl=>exact .refl _
 | symm _ _ _ ih=>exact .symm _ _ ih
 | trans _ _ _ _ _ h1 h2=>exact .trans _ _ _ h1 h2
lemma nC (e:aK P Q) (aj:P.af) (aF:Q.af) {x y:P.aJ} (c8:P.bo aj x y) :
  Q.bo aF (e.bw x) (e.bw y):=tC _ (by rintro _ _ ⟨_,⟨p,rfl⟩,t⟩; exact e.ju aj aF p t) c8
lemma gF (e:aK P Q) (aF:Q.af) (o:Q.ar) (t:I) :e.bw.symm ((Q.ba o).ca t) = (P.ba ((e.cF aF).symm o)).ca
    (e.fN ((e.cF aF).symm o).1 t):=by apply e.bw.injective;rw [e.bw.apply_symm_apply,e.fr aF,e.fu aF,e.afr]
lemma vl (e:aK P Q) (aF:Q.af) (o:Q.ar) :e.bv.bk ((e.cF aF).symm o).aL =
   if e.cY ((e.cF aF).symm o).1 then
    o.aL.flip
   else
    o.aL:=by have h:=e.ky aF ((e.cF aF).symm o);rw [e.fu aF] at h;split_ifs at h ⊢<;>simp [h]
lemma lx (e:aK P Q) (aF:Q.af) (o:Q.ar) :
  e.bz ((e.cF aF).symm o).awY=o.awY:=by rw [←e.p8 aF,e.fu aF]
def k1 (e:aK P Q) (aF:Q.af)
  (al:Q.aC):P.aC where
 aww:=(e.cF aF).symm al.aww
 awv:=(e.cF aF).symm al.awv
 cC:=(e.cF aF).symm.injective.ne al.cC
 cK:=by rw [e.jJ,e.lx]; exact al.cK
 dc:=by rw [e.jJ,e.lx]; exact al.dc
 awy:=kC
  (e.cY ((e.cF aF).symm al.aww).1)
  (e.cY ((e.cF aF).symm al.awv).1)
  al.awy
 awC:=by have hs:=e.vl aF al.aww;have ht:=e.vl aF al.awv;have h:=al.awC;cases hS:e.cY ((e.cF aF).symm al.aww).1<;>cases hT:e.cY ((e.cF aF).symm al.awv).1<;>cases hd:al.awy<;>simp [kC]<;>apply e.bv.alj.injective<;>simp_all [aY.acr]
@[simp]
lemma ar9 (e:aK P Q) (aF:Q.af) (al:Q.aC) :(e.k1 aF al).aww = (e.cF aF).symm al.aww:=rfl
@[simp]
lemma asa (e:aK P Q) (aF:Q.af) (al:Q.aC) :(e.k1 aF al).awv = (e.cF aF).symm al.awv:=rfl
@[simp]
lemma aiN (e:aK P Q) (aF:Q.af) (al:Q.aC) :(e.k1 aF al).awy = kC (e.cY ((e.cF aF).symm al.aww).1) (e.cY ((e.cF aF).symm al.awv).1) al.awy:=rfl
lemma k2 (e:aK P Q) (aF:Q.af) (al:Q.aC) (t:I) :e.bw.symm (al.ao.aww.ca t) = (e.k1 aF al).ao.aww.ca (e.fN ((e.cF aF).symm al.aww).1 t):=e.gF aF al.aww t
lemma k3 (e:aK P Q) (aF:Q.af) (al:Q.aC) (t:I) :e.bw.symm (al.ao.awv.ca t) = (e.k1 aF al).ao.awv.ca (e.fN ((e.cF aF).symm al.awv).1 t):=e.gF aF al.awv t
lemma yM (e:aK P Q) (aF:Q.af) (al:Q.aC) (t:I) :(e.k1 aF al).ao.parameter (e.fN ((e.cF aF).symm al.aww).1 t) = e.fN ((e.cF aF).symm al.awv).1 (al.ao.parameter t):=
 vk
  (e.cY ((e.cF aF).symm al.aww).1)
  (e.cY ((e.cF aF).symm al.awv).1)
  al.awy t
lemma hK (e:aK P Q) (aj:P.af) (aF:Q.af) (al:Q.aC) (t:I) :P.bo aj (e.bw.symm (al.ao.aww.ca t)) (e.bw.symm (al.ao.awv.ca
     (al.ao.parameter t))):=by rw [e.k2 aF,e.k3,←e.yM];exact aP.gy _ (ds aj _) _
lemma k4 (e:aK P Q) (aj:P.af) (aF:Q.af) {x y:Q.aJ} (c8:Q.bo aF x y) :P.bo aj
   (e.bw.symm x) (e.bw.symm y):=tC _ (by rintro _ _ ⟨_,⟨p,rfl⟩,t⟩; exact e.hK aj aF p t) c8
lemma ly (e:aK P Q) (aj:P.af) (aF:Q.af) (x y:P.aJ) :P.bo aj x y ↔ Q.bo aF (e.bw x) (e.bw y):=
 ⟨e.nC aj aF,fun h↦by
  simpa using e.k4 aj aF h⟩
def nD (e:aK P Q) (aj:P.af) (aF:Q.af) :P.aX aj≃ₜQ.aX aF:=
 aP.sa e.bw
  (e.ly aj aF)
lemma cH (e:aK P Q) (aj:P.af) (aF:Q.af) :P.b3 Q aj aF:=⟨e.nD aj aF⟩
end aK
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
open au
namespace eR
abbrev aww {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :aa:=aE.aD (([.awP a]++X)++([.awP a]++Y))
abbrev awv {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :aa:=aE.aD ((X++[.awP a])++([.awP a]++a8 Y))
def b4 {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :
  aG (aww a X Y) where
 awz:=.awP 0
 awS:=[.awP a]++X
 awR:=[.awP a]++Y
 a4:=by
  change
   (([ad.awP a]++X) ++ ([ad.awP a]++Y)).IsRotated
    (([ad.awP a]++X) ++ ([ad.awP a]++Y))
  exact afs _
def bE {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :
  aG (awv a X Y) where
 awz:=.awP 0
 awS:=X++[.awP a]
 awR:=[.awP a]++a8 Y
 a4:=by
  change
   ((X++[ad.awP a]) ++ ([ad.awP a]++a8 Y)).IsRotated
    ((X++[ad.awP a]) ++ ([ad.awP a]++a8 Y))
  exact afs _
lemma lB {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :
  (b4 a X Y).fE:=by constructor<;>simp [b4]
lemma lC {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :
  (bE a X Y).fE:=by constructor<;>simp [bE]
def cj {n:ℕ} (a:Fin n) :
  aY (Fin (n+1)) (Fin (n+1)) where
 bz:=Equiv.swap a.castSucc (Fin.last n)
 reverse:=fun _↦false
lemma pH {n:ℕ} (a:Fin n) :(cj a).bk (.awP a.castSucc) =
   .awP (Fin.last n):=by simp [cj,aY.bk]
@[simp]
lemma vj {n:ℕ} (a:Fin n) :(cj a).bk (.awQ a.castSucc) =
   .awQ (Fin.last n):=by simp [cj,aY.bk]
@[simp]
lemma oG {n:ℕ} (a:Fin n) :(cj a).bk (.awP (Fin.last n)) =
   .awP a.castSucc:=by simp [cj,aY.bk]
@[simp]
lemma tK {n:ℕ} (a:Fin n) :(cj a).bk (.awQ (Fin.last n)) =
   .awQ a.castSucc:=by simp [cj,aY.bk]
lemma hH {n:ℕ} (a:Fin n) (aws:List (ad (Fin n))) (ha:a∉aws.map ai) :(P2.a6 aws).map (cj a).bk =
   P2.a6 aws:=by
 induction aws with
 | nil=>rfl
 | cons d aws ih=>simp only [asm,List.mem_cons,not_or] at ha;refine congrArg₂ List.cons ?_ (ih ha.2);have:=ha.1;rcases d with e | e<;>simp [ai] at this<;>simp [cj,aY.bk,at7,asl,avC this]
def oH {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :(P2.aw8 (awv a X Y) (bE a X Y)).aV ≃ (P2.aw8 (aww a X Y) (b4 a X Y)).aV:=
 (P2.aH (awv a X Y) (bE a X Y)).symm.trans
  (P2.aH (aww a X Y) (b4 a X Y))
@[simp]
lemma yL {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :oH a X Y (P2.bP (awv a X Y) (bE a X Y) 0) = P2.bP (aww a X Y) (b4 a X Y) 0:=rfl
@[simp]
lemma abR {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :oH a X Y (P2.bO (awv a X Y) (bE a X Y)) = P2.bO (aww a X Y) (b4 a X Y):=rfl
def rf {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) (q:(P2.aw8 (awv a X Y) (bE a X Y)).aV):Bool:=decide (q=P2.bO (awv a X Y) (bE a X Y))
@[simp]
lemma aga {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :rf a X Y
    (P2.bP (awv a X Y) (bE a X Y) 0)=false:=by simp [rf,P2.bP,P2.bO,P2.aH]; rfl
lemma aib {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :rf a X Y
    (P2.bO (awv a X Y) (bE a X Y))=true:=by simp [rf]
lemma tL {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :(P2.aw8 (awv a X Y) (bE a X Y)).awt (P2.bP (awv a X Y) (bE a X Y) 0) = P2.c3 (awv a X Y) (bE a X Y):=P2.di _ _
lemma tM {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :(P2.aw8 (aww a X Y) (b4 a X Y)).awt (P2.bP (aww a X Y) (b4 a X Y) 0) = P2.c3 (aww a X Y) (b4 a X Y):=P2.di _ _
lemma vV {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :(P2.aw8 (awv a X Y) (bE a X Y)).awt (P2.bO (awv a X Y) (bE a X Y)) = P2.dN (awv a X Y) (bE a X Y):=P2.c4 _ _
lemma vW {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :(P2.aw8 (aww a X Y) (b4 a X Y)).awt (P2.bO (aww a X Y) (b4 a X Y)) = P2.dN (aww a X Y) (b4 a X Y):=P2.c4 _ _
lemma oI {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) (ql:a∉X.map ai) :((P2.c3 (awv a X Y) (bE a X Y)).map (cj a).bk).IsRotated
    (P2.c3 (aww a X Y) (b4 a X Y)):=by
 simp only [bE,b4,dd.awP,P2.c3,P2.abg,P2.dZ,P2.uX,P2.a5,P1.a5,alg,auj]
 rw [show P2.a6 [ad.awP a] =
   [ad.awP a.castSucc] from rfl,
  auj,hH a X ql,pH,oG]
 exact aaE
lemma zo {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) (haY:a∉Y.map ai) :((P2.dN (awv a X Y) (bE a X Y)).map (cj a).bk).IsRotated (a8
     (P2.dN (aww a X Y) (b4 a X Y))):=by
 simp only [bE,b4,dd.awP,P2.dN,P2.abg,P2.eW,P2.uX,P2.a5,P1.a5,asm,alg];rw [show P2.a6 [ad.awP a]=[ad.awP a.castSucc] from rfl,auj,tK,pH,hH a (a8 Y) (by simpa [ew] using haY),P2.aiO]
 simp [a8,ad.flip];exact aaE (l:=[_,_])
def acP {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) (ql:a∉X.map ai) (haY:a∉Y.map ai) :aK (P2.aw8 (awv a X Y) (bE a X Y))
   (P2.aw8 (aww a X Y) (b4 a X Y)) where
 bv:=cj a
 aH:=oH a X Y
 cY:=rf a X Y
 a4 q:=by
  rcases P2.kO (awv a X Y) (bE a X Y) q with ⟨f,rfl⟩ | rfl
  ·obtain rfl:f=0:=aq8 (Nat.lt_one_iff.1 f.2);rw [yL,aga,tL];erw [ajR,tM];exact oI a X Y ql
  ·rw [abR,aib,vV];erw [ajS,vW];exact zo a X Y haY
end eR
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace abp
lemma aaO {n:ℕ} (z:ag n) :
  ‖z.val‖≤1:=by simpa using z.property
lemma nsq {n:ℕ} (z:ag n):z.val.re*z.val.re+z.val.im*z.val.im≤1:=by nlinarith [asi z.val,aq6 z.val,aaO z,axg z.val]
lemma sb:(ag.awG (0:Fin 1) 0:ag 1).val=1:=by show (Circle.exp (ag.cl (0:Fin 1) 0):ℂ)=1; simp [ag.cl]
def dK {n:ℕ} (z:ag n):ℂ:=(1 - z.val) ^ 2
lemma aaP {n:ℕ} :
  Continuous (dK:ag n→ℂ):=by unfold dK;fun_prop
lemma xo {n:ℕ} (z:ag n) (hre:z.val.re=1) :
  z.val=1:=ate (by simpa using hre) (by simp; nlinarith [nsq z])
lemma qK {n m:ℕ} {z:ag n} {w:ag m} (h:dK z=dK w) :
  z.val=w.val:=by
 unfold dK at h;rcases mul_eq_zero.mp (by linear_combination -h:(z.val - w.val)*(2 - z.val - w.val)=0) with h | h
 ·exact sub_eq_zero.mp h
 have:=aw9 Complex.re h;simp at this;have:=(avV z.val).trans (aaO z);have:=(avV w.val).trans (aaO w);rw [xo z (by linarith),xo w (by linarith)]
abbrev aew:=Set.range (dK:ag 1→ℂ)
def aj9 (z:ag 1):aew:=⟨dK z,⟨z,rfl⟩⟩
lemma ajt :Continuous aj9:=axa.2 aaP
lemma aka :
  Function.Bijective aj9:=⟨fun z w h=>ag.ext (qK (aw9 Subtype.val h)),by rintro ⟨_,z,rfl⟩; exact ⟨z,rfl⟩⟩
def aft :ag 1≃ₜaew:=
 IsHomeomorph.homeomorph aj9
  ((isHomeomorph_iff_continuous_bijective).2 ⟨ajt,aka⟩)
@[simp]
lemma aou (z:ag 1) :(aft z).val=dK z:=rfl
theorem afu
  (z:ag 1) {s:ℝ} (hs0:0 ≤ s) (hs1:s ≤ 1) :
  ‖(1:ℂ) - s * (1 - z.val)‖ ≤ 1:=by
 rw [show (1:ℂ) - s * (1 - z.val) = ((1 - s:ℝ):ℂ) + s * z.val by push_cast; ring]
 refine (norm_add_le _ _).trans ?_
 rw [norm_mul,av2,av2,Real.norm_of_nonneg hs0,Real.norm_of_nonneg (sub_nonneg.2 hs1)]
 nlinarith [aaO z]
theorem q0
  (z:ag 1) {s:ℝ} (hs0:0 ≤ s) (hs1:s ≤ 1) :
  (s:ℂ) * dK z ∈
   Set.range (dK:ag 1 → ℂ):=by
 refine ⟨⟨1 - √s * (1 - z.val),by simpa using afu z (avI s) (by simpa using hs1)⟩,?_⟩
 have:(√s:ℂ) ^ 2 = s:=by exact_mod_cast avP hs0
 dsimp [dK]; linear_combination (1 - z.val) ^ 2 * this
def jO (z:ag 1):ℂ:=(((2:ℝ)⁻¹:ℝ):ℂ)*dK z
lemma aju :
  Continuous jO:=by unfold jO;exact axc.mul aaP
theorem aic (z:ag 1) :
  jO z ∈ Set.range
   (dK:ag 1 → ℂ):=q0 z (by norm_num:(0:ℝ) ≤ 2⁻¹) (by norm_num)
def bD (z:ag 2):ℝ:=Real.sqrt (1 - z.val.re ^ 2)
lemma apU (z:ag 2) :
  z.val.re ^ 2≤1:=by nlinarith [nsq z]
lemma f5 (z:ag 2) :0≤bD z:=avI _
lemma nJ (z:ag 2) :bD z ^ 2=1 - z.val.re ^ 2:=avP (sub_nonneg.mpr (apU z))
lemma ajv (z:ag 2) :
  -bD z≤z.val.im:=by nlinarith [nsq z,nJ z,f5 z,sq_nonneg (z.val.im+bD z)]
lemma aan (z:ag 2) :
  z.val.im≤bD z:=by nlinarith [nsq z,nJ z,f5 z,sq_nonneg (z.val.im - bD z)]
def dw (z:ag 2):ℂ:=((z.val.re:ℂ) - (bD z:ℂ)*Complex.I) ^ 2
lemma t9 (z:ag 2) :
  ‖dw z‖=1:=by rw [dw,norm_pow,←aq6]; simp [asi]; nlinarith [nJ z]
def g8 (z:ag 2) :ag 1:=
 ⟨dw z,by
  simp [asG,axd,t9 z]⟩
lemma aqK :
  Continuous bD:=by unfold bD;fun_prop
lemma aov :
  Continuous dw:=by unfold dw bD; fun_prop
lemma lV (z:ag 2) :dK (g8 z) = (-4:ℂ)*(bD z:ℂ) ^ 2 *
    dw z:=by
 have hc:(z.val.re:ℂ) ^ 2+(bD z:ℂ) ^ 2=1:=by exact_mod_cast (by nlinarith [nJ z]:z.val.re ^ 2+bD z ^ 2=1)
 show (1 - dw z) ^ 2=_;unfold dw;generalize (z.val.re:ℂ)=x at *; generalize (bD z:ℂ)=s at *;linear_combination (-(1 - (x - s*Complex.I) ^ 2+2*s*Complex.I*(x - s*Complex.I)))*hc+((1 - (x - s*Complex.I) ^ 2+2*s*Complex.I*(x - s*Complex.I))*s ^ 2+4*s ^ 2*(x - s*Complex.I) ^ 2)*Complex.I_sq
def fM (z:ag 2):ℂ:=
 let s:=bD z
 dw z *
  ((s*z.val.im - 3*s ^ 2:ℝ):ℂ)
lemma akb :
  Continuous fM:=by unfold fM dw bD; fun_prop
lemma o8 (z:ag 2) (hs:bD z≠0) :fM z = (((3*bD z ^ 2 - bD z*z.val.im) / (4*bD z ^ 2):ℝ):ℂ) *
    dK (g8 z):=by
 have:(bD z:ℂ)≠0:=by exact_mod_cast hs
 simp only [lV,fM]; push_cast; field_simp; ring
lemma alx (z:ag 2) (hs:bD z≠0) :0≤(3*bD z ^ 2 - bD z*z.val.im) /
     (4*bD z ^ 2):=div_nonneg (by nlinarith [aan z,f5 z]) (by positivity)
lemma aly (z:ag 2) (hs:bD z≠0) :(3*bD z ^ 2 - bD z*z.val.im) /
     (4*bD z ^ 2)≤1:=by have:=(f5 z).lt_of_ne' hs;rw [div_le_one (by positivity)]; nlinarith [ajv z]
theorem aiV (z:ag 2) :
  fM z ∈ Set.range
   (dK:ag 1 → ℂ):=by
 by_cases hs:bD z = 0
 ·exact ⟨⟨1,by simp⟩,by simp [fM,hs,dK]⟩
 rw [o8 z hs]; exact q0 _ (alx z hs) (aly z hs)
lemma rx (z:ag 2) (hy:z.val.im=bD z) :
  fM z=jO (g8 z):=by unfold fM jO;rw [lV];rw [hy];norm_num;ring
lemma sD (t:I) :(ag.awG (0:Fin 2) t:ag 2).val =
   (Circle.exp (Real.pi*(t:ℝ)):ℂ):=by show (Circle.exp (ag.cl (0:Fin 2) t):ℂ)=_;congr 2; simp [ag.cl]; ring
lemma atg (t:I):(ag.awG (0:Fin 2) t:ag 2).val.re=Real.cos (Real.pi*t):=by rw [sD]; exact auh _
lemma alz (t:I) :(ag.awG (0:Fin 2) t:ag 2).val.im =
   Real.sin (Real.pi*(t:ℝ)):=by rw [sD];exact aui _
lemma vX (t:I) :bD (ag.awG (0:Fin 2) t) =
   Real.sin (Real.pi*(t:ℝ)):=by rw [bD,atg,←Real.sin_sq,Real.sqrt_sq (avH (mul_nonneg at0.le t.2.1) (by nlinarith [at0,t.2.2]))]
theorem ln (t : I) :
    g8
        (ag.awG (0 : Fin 2) (σ t)) =
      ag.awG (0 : Fin 1) t := by
  apply ag.ext
  show dw _ = (Circle.exp (ag.cl (0 : Fin 1) t) : ℂ)
  rw [dw, vX, atg, show (Real.cos (Real.pi * σ t) : ℂ) - Real.sin (Real.pi * σ t) * Complex.I = ↑(Circle.exp (-(Real.pi * σ t))) from Complex.ext_iff.2 (by simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_neg, -Circle.exp_neg, -Complex.ofReal_cos, -Complex.ofReal_sin]), pow_two, ← Circle.coe_mul, ← Circle.exp_add]
  exact congrArg _ (Circle.exp_eq_exp.mpr ⟨-1, by simp [ag.cl]; ring⟩)
lemma ajw (t:I) :jO (ag.awG (0:Fin 1) t) = fM
    (ag.awG (0:Fin 2) (σ t)):=by rw [rx,ln];rw [alz,vX]
abbrev jF:=bc.c7 0 1
def iD:jF→aew
 | .inl z=>⟨jO z,aic z⟩
 | .inr z=>⟨fM z,aiV z⟩
lemma afv :
  Continuous iD:=by apply axa.2;convert aju.sumElim akb using 1;funext x;cases x<;>rfl
@[simp]
lemma arJ (z:ag 1) :(iD (.inl z)).val=jO z:=rfl
@[simp]
lemma arK (z:ag 2) :(iD (.inr z)).val=fM z:=rfl
lemma abq {x y:jF} (c8:bc.bU 0 1 x y) :
  iD x=iD y:=by cases c8; exact abN (ajw _)
lemma xJ {x y:jF} (c8 :Relation.EqvGen (bc.bU 0 1) x y) :
  iD x=iD y:=(eq_equivalence.comap iD).eqvGen_iff.1 (Relation.EqvGen.mono (fun _ _=>abq) _ _ c8)
def nK :
  C(bc.dL 0 1,aew) where
 toFun:=Quotient.lift iD fun _ _ c8 ↦xJ c8
 continuous_toFun:=afv.quotient_lift fun _ _ c8 ↦xJ c8
@[simp]
lemma aq9 (x:jF) :nK (@Quotient.mk'' jF (bc.ct 0 1) x) = iD x:=rfl
def jP (z:ag 2):ℝ:=3*bD z ^ 2 - bD z*z.val.im
lemma lo (z:ag 2) :
  2*bD z ^ 2≤jP z:=by unfold jP; nlinarith [f5 z,aan z]
lemma ak1 (z:ag 2) :0≤jP z:=
 (mul_nonneg (by norm_num) (sq_nonneg _)).trans
  (lo z)
lemma amJ (z:ag 2) (hs:bD z≠0) :0 < jP z:=(mul_pos two_pos (sq_pos_of_ne_zero hs)).trans_le (lo z)
lemma qm (z:ag 2) :fM z =
   (-(jP z):ℂ)*dw z:=by unfold fM jP;push_cast;ring
lemma vm (z:ag 2) :
  ‖fM z‖=jP z:=by rw [qm,norm_mul,t9,mul_one,norm_neg,av2,Real.norm_of_nonneg (ak1 z)]
lemma yN (z w:ag 2) (hz:bD z≠0) (wL:fM z=fM w) :
  dw z=dw w:=by
 have h:jP z=jP w:=by rw [←vm,←vm,wL]
 rw [qm,qm,h] at wL;exact mul_left_cancel₀ (by simpa [←h] using (amJ z hz).ne') wL
def kn (z:ag 2):ℂ:=(z.val.re:ℂ) - (bD z:ℂ)*Complex.I
lemma akH (z:ag 2) :dw z=kn z ^ 2:=rfl
lemma aso (z:ag 2) :
  (kn z).im=-bD z:=by simp [kn]
lemma asp (z:ag 2) :
  (kn z).re=z.val.re:=by simp [kn]
lemma vn (z w:ag 2) (hz:bD z≠0) (wL:dw z=dw w) :
  kn z=kn w:=(eq_or_eq_neg_of_sq_eq_sq (kn z) _ wL).resolve_right fun h=>by
 have:=aw9 Complex.im h; simp [kn] at this; linarith [(f5 z).lt_of_ne' hz,f5 w]
lemma vo (z w:ag 2) (hz:bD z≠0) (wL:fM z=fM w) :
  z=w:=by
 have h:=vn z w hz (yN z w hz wL);have h1:=aw9 Complex.re h; have h2:=aw9 Complex.im h;simp [kn] at h1 h2;have h3:jP z=jP w:=by rw [←vm,←vm,wL]
 rw [jP,jP,h2] at h3;rw [h2] at hz;exact ag.ext (ate h1 (by nlinarith [(f5 w).lt_of_ne' hz]))
lemma uL (z:ag 2) (au1:jP z=0) :
  bD z=0:=by nlinarith [lo z,f5 z]
lemma sK (z:ag 2) (hs:bD z=0) :z=ag.awG (0:Fin 2) 0 ∨
   z=ag.awG (0:Fin 2) 1:=by
 have h1:=nJ z;rw [hs] at h1;have him:z.val.im=0:=by nlinarith [nsq z]
 rcases sq_eq_one_iff.mp (by nlinarith:z.val.re ^ 2=1) with hre | hre<;>[left; right]<;>exact ag.ext (by rw [sD]; exact ate (by simp [hre,avt]) (by simp [him,avt]))
lemma m7 (z:ag 2) (hs:bD z=0) :Relation.EqvGen (bc.bU 0 1) (.inr z:jF)
    (.inl (ag.awG (0:Fin 1) 0)):=by
 rcases sK z hs with rfl | rfl
 ·exact .symm _ _ (by simpa [ag.adq] using Relation.EqvGen.rel _ _ (bc.bU.awN (l:=0) (r:=1) 1))
 ·exact .symm _ _ (by simpa using Relation.EqvGen.rel _ _ (bc.bU.awN (l:=0) (r:=1) 0))
lemma xp (z w:ag 2) (wL:fM z=fM w) :Relation.EqvGen (bc.bU 0 1)
    (.inr z:jF) (.inr w):=by
 by_cases hz:bD z=0
 ·exact .trans _ _ _ (m7 z hz) (.symm _ _ (m7 w (uL w (by rw [←vm,←wL]; simp [fM,hz]))))
 ·obtain rfl:=vo z w hz wL; exact .refl _
lemma s9 (z:ag 2) (hy:z.val.im=bD z) :
  ∃ t:I,ag.awG (0:Fin 2) t=z:=by
 have hn:‖z.val‖=1:=by nlinarith [aq6 z.val,asi z.val,axg z.val,nJ z,show z.val.im ^ 2=bD z ^ 2 by rw [hy]]
 refine ⟨⟨z.val.arg / Real.pi,div_nonneg (Complex.arg_nonneg_iff.2 (hy.trans_ge (f5 z))) at0.le,(div_le_one at0).2 (Complex.arg_le_pi _)⟩,ag.ext ?_⟩;rw [sD];convert aw9 Subtype.val (Circle.exp_arg ⟨z.val,mem_sphere_zero_iff_norm.mpr hn⟩) using 3;dsimp only; field_simp
lemma aex
  (z q:ag 1) (ajx:‖q.val‖=1)
  (apV:q.val≠1) {μ:ℝ} (hμ:1≤μ)
  (ahw :
   dK z=(μ:ℂ)*dK q) :
  μ≤1:=by
 have auT:=avP (by linarith:0≤μ)
 have hr1:1≤√μ:=by rw [←Real.sqrt_one]; exact Real.sqrt_le_sqrt hμ
 have avp:q.val.re < 1:=((avV q.val).trans_eq ajx).lt_of_ne
  fun h=>apV (xo q h)
 have at3:q.val.re ^ 2+q.val.im ^ 2=1:=by
  have h:=aw9 (· ^ 2) ajx
  rw [←aq6,asi] at h
  simpa [pow_two] using h
 have asq:Complex.normSq z.val≤1:=by
  rw [aq6]; nlinarith [aaO z,axg z.val]
 have hsq:(1 - z.val) ^ 2=((√μ:ℂ)*(1 - q.val)) ^ 2:=by
  rw [mul_pow,←Complex.ofReal_pow,auT]; exact ahw
 rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
 ·have hf:Complex.normSq (1 - (√μ:ℂ)*(1 - q.val))=1+2*√μ*(√μ - 1)*(1 - q.val.re):=by
   rw [asi]; simp; linear_combination √μ ^ 2*at3
  rw [show z.val=1 - (√μ:ℂ)*(1 - q.val) by linear_combination -h,hf] at asq
  by_contra hr
  have:1 < √μ:=by nlinarith
  nlinarith [show 0 < 2*√μ*(√μ - 1)*(1 - q.val.re) by positivity]
 ·have hf:Complex.normSq (1+(√μ:ℂ)*(1 - q.val))=1+2*√μ*(√μ+1)*(1 - q.val.re):=by
   rw [asi]; simp; linear_combination √μ ^ 2*at3
  rw [show z.val=1+(√μ:ℂ)*(1 - q.val) by linear_combination -h,hf] at asq
  have:0 < √μ:=by linarith
  nlinarith [show 0 < 2*√μ*(√μ+1)*(1 - q.val.re) by positivity]
lemma ad8 (z:ag 2) (hs:bD z≠0) :(2:ℝ)⁻¹ ≤ (3*bD z ^ 2 - bD z*z.val.im) /
    (4*bD z ^ 2):=by have:=(f5 z).lt_of_ne' hs;rw [le_div_iff₀ (by positivity)]; nlinarith [aan z]
lemma aiW (z:ag 2) :‖(g8 z).val‖=1:=t9 z
lemma agZ (z:ag 2) (hs:bD z≠0) :
  (g8 z).val≠1:=by
 intro h;have:=lV z;rw [dK,h,show dw z=1 from h] at this
 simp at this; exact hs this
lemma vp (z:ag 1) (hz:jO z=0) :
  z=ag.awG (0:Fin 1) 0:=ag.ext (qK (by rw [show dK z=0 by simpa [jO] using hz,dK,sb]; ring))
lemma pz (z:ag 1) (w:ag 2) (wL:jO z=fM w) :Relation.EqvGen (bc.bU 0 1)
    (.inl z:jF) (.inr w):=by
 by_cases hs:bD w=0
 ·obtain rfl:=vp z (wL.trans (by simp [fM,hs]))
  exact .symm _ _ (m7 w hs)
 have ahw:dK z=((2*((3*bD w ^ 2 - bD w*w.val.im) /
   (4*bD w ^ 2)):ℝ):ℂ)*dK (g8 w):=by rw [jO,o8 w hs] at wL;push_cast at wL ⊢;linear_combination 2*wL
 have hμ:=aex z _ (aiW w) (agZ w hs)
  (by linarith [ad8 w hs]) ahw
 have at4:2*((3*bD w ^ 2 - bD w*w.val.im) / (4*bD w ^ 2))=1:=by linarith [ad8 w hs]
 have hy:w.val.im=bD w:=by
  have avl:=(f5 w).lt_of_ne' hs;rw [mul_div_assoc',div_eq_iff (by positivity)] at at4
  nlinarith
 obtain rfl:z=g8 w:=ag.ext (qK (by simpa [at4] using ahw))
 obtain ⟨u,rfl⟩:=s9 w hy;rw [←au8 u,ln];exact .rel _ _ (.awN _)
lemma akc :
  Function.Injective jO:=fun z w h=>ag.ext (qK (mul_left_cancel₀ (by norm_num) h))
lemma adF {x y:jF} (c8:iD x=iD y) :Relation.EqvGen
   (bc.bU 0 1) x y:=by
 rcases x with z | z<;>rcases y with w | w
 ·exact akc (aw9 Subtype.val c8)▸.refl _
 ·exact pz z w (aw9 Subtype.val c8)
 ·exact .symm _ _ (pz w z (aw9 Subtype.val c8).symm)
 ·exact xp z w (aw9 Subtype.val c8)
lemma aey :
  Function.Injective nK:=by rintro ⟨x⟩ ⟨y⟩ h;exact auE (adF h)
lemma sm (z:ag 2) (hs:bD z=0) :
  (g8 z).val=1:=by show dw z=1;rw [dw,hs,Complex.ofReal_zero,zero_mul,sub_zero];exact_mod_cast (by nlinarith [nJ z]:z.val.re ^ 2=(1:ℝ))
lemma yO (q:ag 1) (ajx:‖q.val‖=1) (apV:q.val≠1) {a:ℝ} (at5:(2:ℝ)⁻¹≤a) (ath:a≤1) :∃ w:ag 2,
   fM w=(a:ℂ)*dK q:=by
 obtain ⟨i,t,hit⟩:=ag.u3 (n:=1) (by omega) q (mem_sphere_zero_iff_norm.mpr ajx)
 obtain rfl:i=0:=auF _ _;have hc:g8 (ag.awG (0:Fin 2) (σ t))=q:=(ln t).trans hit;set u:=ag.awG (0:Fin 2) (σ t);have hs:0 < bD u:=(f5 u).lt_of_ne' fun hs=>apV (hc▸sm u hs)
 have hu:=nJ u;have hy:(bD u*(3 - 4*a)) ^ 2≤bD u ^ 2:=sq_le_sq' (by nlinarith) (by nlinarith)
 refine ⟨⟨⟨u.val.re,bD u*(3 - 4*a)⟩,?_⟩,?_⟩
 ·rw [asG,axd];nlinarith [aq6 (⟨u.val.re,bD u*(3 - 4*a)⟩:ℂ),Complex.normSq_mk u.val.re (bD u*(3 - 4*a)),axg (⟨u.val.re,bD u*(3 - 4*a)⟩:ℂ)]
 rw [o8,←hc]
 ·congr 2;show (3*bD u ^ 2 - bD u*(bD u*(3 - 4*a))) / (4*bD u ^ 2)=a;field_simp; ring
 exact hs.ne'
lemma acQ
  (z:ag 1) (hz:z.val≠1) :
  ∃ q:ag 1,∃ a:ℝ,
   ‖q.val‖=1∧q.val≠1 ∧
    0 < a∧a≤1 ∧
     dK z=(a:ℂ)*dK q:=by
 have hu:(1:ℂ) - z.val≠0:=sub_ne_zero.2 (avC hz)
 have h0:=Complex.normSq_pos.2 hu
 have h1:Complex.normSq (1 - z.val)≤2*(1 - z.val).re:=by simp [asi]; nlinarith [nsq z]
 set r:=2*(1 - z.val).re / Complex.normSq (1 - z.val)
 have hr:1≤r:=(le_div_iff₀ h0).2 (by linarith)
 have e:r*Complex.normSq (1 - z.val)=2*(1 - z.val).re:=div_mul_cancel₀ _ h0.ne'
 have e2:Complex.normSq (1 - (r:ℂ)*(1 - z.val))=1:=by simp [asi] at e ⊢; linear_combination r*e
 have hq:‖(1:ℂ) - r*(1 - z.val)‖=1:=by nlinarith [aq6 ((1:ℂ) - r*(1 - z.val)),axg ((1:ℂ) - r*(1 - z.val))]
 have:(r:ℂ)≠0:=by exact_mod_cast (by linarith:r≠0)
 refine ⟨⟨1 - r*(1 - z.val),by simp [hq]⟩,(r ^ 2)⁻¹,hq,fun h=>mul_ne_zero this hu (by linear_combination -h),inv_pos.2 (by nlinarith),by rw [inv_le_one₀ (by nlinarith)]; nlinarith,?_⟩
 simp only [dK]; push_cast; field_simp; ring
theorem adG :
  Function.Surjective nK:=by
 rintro ⟨x,z,rfl⟩
 by_cases hz:z.val = 1
 ·refine ⟨Quotient.mk'' (.inl (ag.awG (0:Fin 1) 0)),abN ?_⟩
  show jO _ = dK z
  simp only [jO,dK,hz,sb]; ring
 obtain ⟨q,a,ajx,auU,avm,ath,ahw⟩:=acQ z hz
 by_cases at5:a ≤ (2:ℝ)⁻¹
 ·obtain ⟨v,hv⟩:=q0 q (by positivity:0 ≤ 2 * a) (by linarith)
  refine ⟨Quotient.mk'' (.inl v),abN ?_⟩
  change jO v = dK z
  rw [jO,hv,ahw]; push_cast; ring
 ·obtain ⟨w,hw⟩:=yO q ajx auU (by linarith) ath
  exact ⟨Quotient.mk'' (.inr w),abN (by change fM w = dK z; rw [hw,ahw])⟩
def ry :
  bc.dL 0 1≃ₜaew:=by
 let e:bc.dL 0 1 ≃ aew:=
  Equiv.ofBijective nK
   ⟨aey,adG⟩
 exact Continuous.homeoOfEquivCompactToT2
  (f:=e) nK.continuous
@[simp]
lemma am4 (q:bc.dL 0 1) :ry q=nK q:=rfl
def oc :ag 1≃ₜbc.dL 0 1:=aft.trans ry.symm
lemma yP (t:I) :(ag.awG (1:Fin 2) t:ag 2).val =
   (Circle.exp (Real.pi*(1+(t:ℝ))):ℂ):=by show (Circle.exp (ag.cl (1:Fin 2) t):ℂ)=_;congr 2; simp [ag.cl]; ring
lemma agx (t:I) :(ag.awG (1:Fin 2) t:ag 2).val.im =
   -Real.sin (Real.pi*(t:ℝ)):=by rw [yP]; simp only [avt,aui];rw [show Real.pi*(1+(t:ℝ))=Real.pi*t+Real.pi by ring,Real.sin_add_pi]
lemma wT (t:I) :bD (ag.awG (1:Fin 2) t) =
   Real.sin (Real.pi*(t:ℝ)):=by rw [bD,yP,avt,auh,show Real.pi*(1+(t:ℝ))=Real.pi*t+Real.pi by ring,Real.cos_add_pi,neg_sq,←Real.sin_sq,Real.sqrt_sq (avH (mul_nonneg at0.le t.2.1) (by nlinarith [at0,t.2.2]))]
lemma abr (t:I) :g8 (ag.awG (1:Fin 2) t) =
   ag.awG (0:Fin 1) t:=by
 apply ag.ext;show dw _=(Circle.exp (ag.cl (0:Fin 1) t):ℂ);rw [dw,show ((ag.awG (1:Fin 2) t).val.re:ℂ) - (bD (ag.awG (1:Fin 2) t):ℂ)*Complex.I=(ag.awG (1:Fin 2) t).val from ate (by simp) (by simp [wT,agx,-Complex.ofReal_sin]),yP,pow_two,←Circle.coe_mul,←avD]
 exact aw9 _ (apT.mpr ⟨1,by simp [ag.cl]; ring⟩)
lemma pY (z:ag 2) (hy:z.val.im=-bD z) :
  fM z=dK (g8 z):=by unfold fM;rw [hy,lV];push_cast;ring
lemma alA (t:I) :fM (ag.awG (1:Fin 2) t) =
   dK (ag.awG (0:Fin 1) t):=by rw [pY,abr];rw [agx,wT]
lemma yQ (t:I) :oc (ag.awG (0:Fin 1) t) = @Quotient.mk'' jF (bc.ct 0 1)
    (.inr (ag.awG (1:Fin 2) t)):=by apply ry.injective;rw [oc,ani,aud];exact abN (alA t).symm
def dB (r:ℕ):List ℕ:=r::List.replicate r 1
@[simp]
lemma adH (r:ℕ) :
  (dB r).length=r+1:=by simp [dB]
@[simp]
lemma api (r:ℕ) :
  (dB r).sum=2*r:=by simp [dB];omega
lemma od {r:ℕ} (hr:0 < r) :
  eX.Positive (dB r):=by simp [eX.Positive,dB]; omega
lemma o9 (r:ℕ) :
  dB r≠[]:=by simp [dB]
lemma am5 (r:ℕ) :(dB r).get
    ⟨0,by simp⟩=r:=by simp [dB]
lemma amK (r:ℕ) (i:Fin r) :(dB r).take (i.val+1) =
   r::List.replicate i.val 1:=by simp [dB,List.take_succ_cons]
lemma am6 (r:ℕ) (i:Fin r) :(dB r).get
    ⟨i.val+1,by
     simp only [adH];omega⟩=1:=by simp [dB]
def pI
  {r:ℕ} (hr:0 < r) (i:Fin r)
  (t:I):I:=
 ⟨((i.val:ℝ)+(t:ℝ)) / r,
  div_nonneg (add_nonneg (at8 _) t.property.1)
   (at8 _),
  by
   rw [div_le_one (by positivity)]
   have hi:(i.val:ℝ)+1≤r:=by exact_mod_cast i.isLt
   linarith [t.property.2]⟩
def jB (r:ℕ) (hr:0 < r):Circle≃ₜCircle:=
 eX.kP
  (dB r)
  (od hr)
  (o9 r)
def mS (r:ℕ) (hr:0 < r) :ag (r+1)≃ₜag 2:=
 ag.pE
  (jB r hr)
def hh (r:ℕ):ag r≃ₜag 1:=ag.pE (Homeomorph.refl Circle)
lemma adI (r:ℕ) (hr:0 < r) (t:I) :jB r hr (Circle.exp (ag.cl (0:Fin (r+1)) t)) = Circle.exp
    (ag.cl (0:Fin 2) t):=by have:(r:ℝ)≠0:=Nat.cast_ne_zero.2 hr.ne';unfold jB;convert eX.jv _ (od hr) (o9 r) ⟨0,by simp⟩ t using 3<;>simp [dB,ag.cl]<;>field_simp<;>ring
lemma afw (r:ℕ) (hr:0 < r) (i:Fin r) (t:I) :jB r hr (Circle.exp (ag.cl (i.addNat 1) t)) = Circle.exp (ag.cl (1:Fin 2)
     (pI hr i t)):=by have:(r:ℝ)≠0:=Nat.cast_ne_zero.2 hr.ne';unfold jB;convert eX.jv _ (od hr) (o9 r) ⟨i.val+1,by simp⟩ t using 3<;>simp [dB,ag.cl,pI]<;>field_simp<;>ring
lemma xK (r:ℕ) (hr:0 < r) (t:I) :mS r hr (ag.awG (0:Fin (r+1)) t) = ag.awG (0:Fin 2) t:=(ag.lA (jB r hr) _).trans (aw9 (ag.iw 2) (adI r hr t))
lemma aid (r:ℕ) (hr:0 < r) (i:Fin r) (t:I) :mS r hr (ag.awG (i.addNat 1) t) = ag.awG (1:Fin 2) (pI hr i t):=(ag.lA (jB r hr) _).trans (aw9 (ag.iw 2) (afw r hr i t))
lemma nY (r:ℕ) (hr:0 < r) (i:Fin r) (t:I) :hh r (ag.awG i t) = ag.awG (0:Fin 1)
    (pI hr i t):=(ag.lA _ _).trans (aw9 (ag.iw 1) (apT.mpr ⟨0,by simp [ag.cl,pI]; ring⟩))
def eO (r:ℕ) (hr:0 < r) :bc.c7 0 r≃ₜjF:=
 Homeomorph.sumCongr
  (Homeomorph.refl (ag 1))
  (mS r hr)
@[simp]
lemma aoT (r:ℕ) (hr:0 < r) (z:ag 1) :eO r hr (.inl z)=.inl z:=rfl
@[simp]
lemma vY (r:ℕ) (hr:0 < r) (z:ag (r+1)) :eO r hr (.inr z) = .inr (mS r hr z):=rfl
lemma acR (r:ℕ) (hr:0 < r) (t:I) :(mS r hr).symm (ag.awG (0:Fin 2) t) =
   ag.awG (0:Fin (r+1)) t:=by rw [←xK r hr t,ano]
lemma afx (r:ℕ) (hr:0 < r) {x y:bc.c7 0 r} (c8:bc.bU 0 r x y) :bc.bU 0 1 (eO r hr x)
   (eO r hr y):=by obtain ⟨t⟩:=c8;rw [vY,xK]; exact .awN t
lemma adJ (r:ℕ) (hr:0 < r) {x y:jF} (c8:bc.bU 0 1 x y) :bc.bU 0 r ((eO r hr).symm x)
   ((eO r hr).symm y):=by obtain ⟨t⟩:=c8;show bc.bU 0 r (.inl _) (.inr ((mS r hr).symm _));rw [acR]; exact .awN t
lemma ahx (r:ℕ) (hr:0 < r) (x y:bc.c7 0 r) :Relation.EqvGen (bc.bU 0 r) x y ↔ Relation.EqvGen (bc.bU 0 1) (eO r hr x)
    (eO r hr y):=⟨fun h=>((Relation.EqvGen.is_equivalence _).comap (eO r hr)).eqvGen_iff.1 (Relation.EqvGen.mono (fun _ _ h=>.rel _ _ (afx r hr h)) _ _ h),
  fun h=>by simpa [Function.onFun] using ((Relation.EqvGen.is_equivalence _).comap (eO r hr).symm).eqvGen_iff.1 (Relation.EqvGen.mono (fun _ _ h=>.rel _ _ (adJ r hr h)) _ _ h)⟩
def rz (r:ℕ) (hr:0 < r) :bc.dL 0 r ≃ₜ bc.dL 0 1:=
 Homeomorph.Quotient.congr
  (eO r hr)
  (ahx r hr)
@[simp]
lemma aez (r:ℕ) (hr:0 < r) (x:bc.c7 0 r) :rz r hr (@Quotient.mk'' (bc.c7 0 r) (bc.ct 0 r) x) = @Quotient.mk'' jF (bc.ct 0 1) (eO r hr x):=rfl
def eP (r:ℕ) (hr:0 < r) :ag r≃ₜbc.dL 0 r:=
 (hh r).trans
  (oc.trans (rz r hr).symm)
lemma abt (r:ℕ) (hr:0 < r) (i:Fin r) (t:I) :eP r hr (ag.awG i t) = @Quotient.mk'' (bc.c7 0 r) (bc.ct 0 r)
    (.inr (ag.awG (i.addNat 1) t)):=by
 apply (rz r hr).injective;rw [eP,ani,ani,aud,aez,vY,nY,aid]
 exact yQ
  (pI hr i t)
end abp
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
open au
namespace P2
lemma afy {P:aa} {awq:aG P} (a7:awq.awS=[]) :
  awq.awS.length=0:=by grind
def eQ (P:aa) (awq:aG P) (ae:awq.awz.an=false) (_hleft:awq.awS=[]) (hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) :Fin awq.awR.length:=⟨(i.val+gT P awq ae) % awq.awR.length,avk _ hr⟩
@[simp]
lemma am7 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) :(eQ P awq ae a7 hr i).val = (i.val+gT P awq ae) % awq.awR.length:=rfl
lemma ik (P:aa) (awq:aG P) (a7:awq.awS=[]) :(P.awt awq.awz.awz).length =
   awq.awR.length:=by rw [gL,a7];simp
lemma pQ (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) :Function.Injective (eQ
    P awq ae a7 hr):=by intro i j hij;have h:=au9 (gT P _ _) (aw9 Fin.val hij);rw [Nat.ModEq,←ik P _ a7,apP i.isLt,apP j.isLt] at h;exact aq8 h
lemma xq (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) :Function.Surjective (eQ P awq ae a7 hr):=((atk _).2 ⟨pQ ..,
  by simpa using ik P _ a7⟩).2
lemma x0 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) :awq.awR[(eQ P awq ae a7 hr i).val] =
   (P.awt awq.awz.awz)[i.val]:=by
 have h:=aw9 (·[i.val]?) (qh P _ ae);rw [avw (by simp [a7,←ik])] at h
 simpa [a7,auD (avk _ hr)] using h
def jW {l:ℕ} (hl:l=0) :ag 1≃ₜag (l+1):=ag.iy (by omega) 0
lemma vZ {l:ℕ} (hl:l=0) (t:I) :jW hl (ag.awG (0:Fin 1) t) =
   ag.awG (Fin.last l) t:=by
 rw [jW,ag.fD (by omega) (by omega) 0 (0:Fin 1) t]
 congr 2;exact aq8 (by simp [hl])
def hV {l r:ℕ} (hl:l=0) :bc.c7 0 r ≃ₜ bc.c7 l r:=
 Homeomorph.sumCongr
  (jW hl)
  (Homeomorph.refl (ag (r+1)))
lemma aci {l r:ℕ} (hl:l=0) {x y:bc.c7 0 r} (c8:bc.bU 0 r x y) :bc.bU l r (hV hl x)
   (hV hl y):=by
 cases c8 with
 | awN t=>show bc.bU l r (.inl (jW _ (ag.awG (0:Fin 1) t))) _;rw [vZ];exact .awN t
lemma abu {l:ℕ} (hl:l=0) (t:I) :(jW hl).symm (ag.awG (Fin.last l) t) =
   ag.awG (0:Fin 1) t:=by apply (jW _).injective;rw [aud,vZ]
lemma aaQ {l r:ℕ} (hl:l=0) {x y:bc.c7 l r} (c8:bc.bU l r x y) :bc.bU 0 r ((hV hl).symm x)
   ((hV hl).symm y):=by
 cases c8 with
 | awN t=>show bc.bU 0 r (.inl ((jW _).symm _)) _;rw [abu];exact .awN t
lemma aeA {l r:ℕ} (hl:l=0) (x y:bc.c7 0 r) :Relation.EqvGen (bc.bU 0 r) x y ↔ Relation.EqvGen (bc.bU l r) (hV hl x)
    (hV hl y):=by
 exact ⟨fun h=>Quot.eqvGen_exact (aw9 (Quot.map _ fun _ _ h=>aci _ h) (avr h)),
  fun h=>by simpa using Quot.eqvGen_exact (aw9 (Quot.map _ fun _ _ h=>aaQ hl h) (avr h))⟩
def uu {l r:ℕ} (hl:l=0) :bc.dL 0 r ≃ₜ bc.dL l r:=
 Homeomorph.Quotient.congr
  (hV hl)
  (aeA hl)
@[simp]
lemma alB {l r:ℕ} (hl:l=0) (z:ag (r+1)) :uu hl (@Quotient.mk'' (bc.c7 0 r) (bc.ct 0 r) (.inr z)) = @Quotient.mk'' (bc.c7 l r) (bc.ct l r) (.inr z):=rfl
def eS (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) :ag (P.awt awq.awz.awz).length ≃ₜ bc.dL awq.awS.length awq.awR.length:=
 (ag.iy (ik P awq a7) (gT P awq ae)).trans
  ((abp.eP awq.awR.length hr).trans (uu (afy a7)))
lemma nL (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (i:Fin (P.awt awq.awz.awz).length) (t:I) :eS P awq ae a7 hr (ag.awG i t) = @Quotient.mk'' (bc.c7 awq.awS.length awq.awR.length) (bc.ct awq.awS.length awq.awR.length) (.inr (ag.awG ((eQ
       P awq ae a7 hr i).addNat 1) t)):=by rw [eS,ani,ani,ag.fD (ik P _ a7) hr,abp.abt];congr 3
def il (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :ag (P.awt awq.awz.awz).length → (aw8 P awq).aX (a3 P awq aj):=
 gd P awq ae aj ∘
  eS
   P awq ae a7 hr
lemma vJ (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :Continuous (il P awq ae a7 hr aj):=
 (rS P ..).comp
  (eS ..).continuous
lemma zp (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (i:Fin (P.awt awq.awz.awz).length) (t:I) :il P awq ae a7 hr aj (ag.awG i t) = (aw8 P awq).cX (a3 P awq aj) ⟨bO P awq,ag.awG (db P awq ae ((eQ
        P awq ae a7 hr i).addNat 1)) t⟩:=by rw [il,avf,nL];simp [fe,vT]
def lb
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (a7:awq.awS=[]) (hr:0 < awq.awR.length)
  (aj:P.af) (f:P.aV) :
  ag (P.awt f).length →
   (aw8 P awq).aX
    (a3 P awq aj):=by
 classical
 by_cases b6:f=awq.awz.awz
 ·subst f
  exact il
   P awq ae a7 hr aj
 ·exact jN P awq b6 aj
lemma aaR (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (f:P.aV) :Continuous (lb
   P awq ae a7 hr aj f):=by
 by_cases b6:f=awq.awz.awz
 ·subst f;simpa [lb] using vJ ..
 ·simpa [lb,b6] using wQ P _ b6 _
def d1 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :P.aJ → (aw8 P awq).aX (a3 P awq aj):=
 fun x=>lb
  P awq ae a7 hr aj x.1 x.2
lemma abv (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :Continuous (d1 P awq ae a7 hr aj):=axf (aaR _ _ _ _ _ _)
@[simp]
lemma tN
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (a7:awq.awS=[]) (hr:0 < awq.awR.length)
  (aj:P.af)
  (z:ag (P.awt awq.awz.awz).length) :
  d1
    P awq ae a7 hr aj
    ⟨awq.awz.awz,z⟩ =
   il
    P awq ae a7 hr aj z:=by
 simp [d1,lb]
@[simp]
lemma oJ
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (a7:awq.awS=[]) (hr:0 < awq.awR.length)
  (aj:P.af)
  {f:P.aV} (b6:f≠awq.awz.awz)
  (z:ag (P.awt f).length) :
  d1
    P awq ae a7 hr aj ⟨f,z⟩ =
   jN P awq b6 aj z:=by
 simp [d1,
  lb,b6]
lemma zq (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (i:Fin (P.awt awq.awz.awz).length) (t:I) :d1 P awq ae a7 hr aj ⟨awq.awz.awz,ag.awG i t⟩ = (aw8 P awq).cX (a3 P awq aj) ⟨bO P awq,ag.awG (db P awq ae ((eQ
        P awq ae a7 hr i).addNat 1)) t⟩:=by rw [tN,zp]
lemma zr (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) {f:P.aV} (b6:f≠awq.awz.awz) (i:Fin (P.awt f).length) (t:I) :d1 P awq ae a7 hr aj ⟨f,ag.awG i t⟩ = (aw8 P awq).cX (a3 P awq aj) ⟨bP P awq f,ag.awG
      (gA P awq b6 i) t⟩:=by rw [oJ,jN,mK]
def dW
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (a7:awq.awS=[]) (hr:0 < awq.awR.length)
  (o:P.ar) :
  (aw8 P awq).ar:=by
 classical
 rcases o with ⟨f,i⟩
 by_cases b6:f=awq.awz.awz
 ·subst f
  exact
   ⟨bO P awq,
    db P awq ae
     ((eQ
      P awq ae a7 hr i).addNat 1)⟩
 ·exact
   ⟨bP P awq f,
    gA P awq b6 i⟩
@[simp]
lemma lN
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (a7:awq.awS=[]) (hr:0 < awq.awR.length)
  (i:Fin (P.awt awq.awz.awz).length) :
  dW
    P awq ae a7 hr
    ⟨awq.awz.awz,i⟩ =
   ⟨bO P awq,
    db P awq ae
     ((eQ
      P awq ae a7 hr i).addNat 1)⟩:=by
 simp [dW]
@[simp]
lemma x1
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (a7:awq.awS=[]) (hr:0 < awq.awR.length)
  {f:P.aV} (b6:f≠awq.awz.awz)
  (i:Fin (P.awt f).length) :
  dW
    P awq ae a7 hr ⟨f,i⟩ =
   ⟨bP P awq f,
    gA P awq b6 i⟩:=by
 simp [dW,b6]
lemma qn (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (o:P.ar) (t:I) :d1 P awq ae a7 hr aj ((P.ba o).ca t) = (aw8 P awq).cX (a3 P awq aj) (((aw8 P awq).ba (dW
      P awq ae a7 hr o)).ca t):=by
 rcases o with ⟨f,i⟩;by_cases b6:f=awq.awz.awz
 ·subst f;simp;convert zq _ _ _ _ _ _ i t using 1<;>rfl
 ·simp [b6];convert zr _ _ _ _ _ _ b6 i t using 1<;>rfl
lemma rT (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (o:P.ar) :(dW P awq ae a7 hr o).aL =
   P1.e4 o.aL:=by
 rcases o with ⟨f,i⟩;rcases eq_or_ne f awq.awz.awz with rfl | b6
 ·rw [lN,ar.abJ,
   apN,List.getElem_of_eq (c4 P _)]
  erw [List.getElem_of_eq (ec P _ ae),avy];exact aw9 P1.e4 (x0 _ _ _ _ _ i)
 ·rw [x1 _ _ _ _ _ b6 i,ar.abJ,
   apN,List.getElem_of_eq (eg P _ b6)]
  erw [avy];rfl
@[simp]
lemma rU (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (o:P.ar) :(dW P awq ae a7 hr o).awY =
   o.awY.castSucc:=by rw [ar.awY,rT];exact P1.s4 o.aL
lemma xr (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) :Function.Injective (dW
    P awq ae a7 hr):=by
 rintro ⟨f,i⟩ ⟨g,j⟩ h
 rcases eq_or_ne f awq.awz.awz with rfl | hf<;>rcases eq_or_ne g awq.awz.awz with rfl | hg<;>
  simp_all [db,gA,(agw ..).eq_iff,wt,(wt P _ _).symm]
 ·exact pQ _ _ _ a7 hr (aq8 h)
 obtain ⟨rfl,h⟩:=h;simp_all [Fin.ext_iff]
def gX (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (al:P.aC) :
  (aw8 P awq).aC where
 aww:=
  dW
   P awq ae a7 hr al.aww
 awv:=
  dW
   P awq ae a7 hr al.awv
 cC h:=al.cC (xr _ _ _ _ _ h)
 cK:=by simpa [cW,←fi] using al.cK
 dc:=by simpa [cW,←fi] using al.dc
 awy:=al.awy
 awC:=by have h:=al.awC;revert h;cases al.awy<;>simp [rT]<;>intro h<;>rw [h]<;>exact P2.agr _
lemma abw (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (al:P.aC) (t:I) :d1 P awq ae a7 hr aj (al.ao.aww.ca t) = d1 P awq ae a7 hr aj (al.ao.awv.ca
     (al.ao.parameter t)):=by
 rw [aC.nw,aC.nx,qn,qn]
 simpa [gX,aP.br.parameter] using
  (aw8 P _).mX
   (a3 P _ aj)
   (gX ..) t
lemma tO (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) {x y:P.aJ} (c8:P.bo aj x y) :d1 P awq ae a7 hr aj x = d1
    P awq ae a7 hr aj y:=by
 induction c8 with
 | rel _ _ h=>rcases h with ⟨_,⟨q,rfl⟩,t⟩; exact abw _ _ _ _ _ _ q t
 | _=>simp_all
def dt (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :bc.dL awq.awS.length awq.awR.length → P.aX aj:=
 fun q=>
  P.cX aj
   ⟨awq.awz.awz,(eS P awq ae a7 hr).symm q⟩
lemma nq (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :Continuous (dt P awq ae a7 hr aj):=
 (P.mW _).comp
  (continuous_sigmaMk.comp (eS ..).symm.continuous)
@[simp]
lemma mL (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (z:ag (P.awt awq.awz.awz).length) :dt P awq ae a7 hr aj (eS P awq ae a7 hr z) =
   P.cX aj ⟨awq.awz.awz,z⟩:=by simp [dt]
def gU (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :ag ((aw8 P awq).awt (bP P awq awq.awz.awz)).length → P.aX aj:=
 dt
   P awq ae a7 hr aj ∘
  gI P awq ae
lemma r7 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :Continuous (gU P awq ae a7 hr aj):=
 (nq ..).comp
  (oF P _ _)
def ff (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :ag ((aw8 P awq).awt (bO P awq)).length → P.aX aj:=
 dt
   P awq ae a7 hr aj ∘
  iC P awq ae
lemma ta (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :Continuous (ff P awq ae a7 hr aj):=
 (nq ..).comp
  (pO P _ _)
def eh
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (a7:awq.awS=[]) (hr:0 < awq.awR.length)
  (aj:P.af) (f:P.aV) :
  ag
    ((aw8 P awq).awt (bP P awq f)).length →
   P.aX aj:=by
 classical
 by_cases b6:f=awq.awz.awz
 ·subst f
  exact gU
   P awq ae a7 hr aj
 ·exact l7 P awq b6 aj
lemma wU (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (f:P.aV) :Continuous (eh
   P awq ae a7 hr aj f):=by
 by_cases b6:f=awq.awz.awz
 ·subst f;simpa [eh] using r7 ..
 ·simpa [eh,b6] using uq P _ b6 _
def kR (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (j:Fin (P.eG.length+1)) :ag ((aw8 P awq).awt (aH P awq j)).length → P.aX aj:=
 Fin.lastCases
  (ff P awq ae a7 hr aj)
  (fun f=>eh P awq ae a7 hr aj f)
  j
@[simp]
lemma x2 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :kR P awq ae a7 hr aj (Fin.last P.eG.length) = ff P awq ae a7 hr aj:=Fin.lastCases_last
@[simp]
lemma vK (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (f:P.aV) :kR P awq ae a7 hr aj f.castSucc = eh P awq ae a7 hr aj f:=awh f
lemma uM (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (j:Fin (P.eG.length+1)) :Continuous (kR
   P awq ae a7 hr aj j):=by induction j using Fin.lastCases<;>simp;exacts [ta ..,wU ..]
def n4 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (q:(aw8 P awq).aV) :ag ((aw8 P awq).awt q).length →
   P.aX aj:=by
 let j:=(aH P awq).symm q;have hq:aH P awq j=q:=(aH P awq).apply_symm_apply q
 exact hq▸kR
  P awq ae a7 hr aj j
lemma yR (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (q:(aw8 P awq).aV) :Continuous (n4
   P awq ae a7 hr aj q):=by exact uM ..
@[simp]
lemma ams (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (f:P.aV) :n4 P awq ae a7 hr aj (bP P awq f) = eh
    P awq ae a7 hr aj f:=by exact vK _ _ _ _ _ _ f
@[simp]
lemma al2 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :n4 P awq ae a7 hr aj (bO P awq) = ff
    P awq ae a7 hr aj:=by exact x2 ..
def cv (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :(aw8 P awq).aJ → P.aX aj:=
 fun x=>n4
  P awq ae a7 hr aj x.1 x.2
lemma zs (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :Continuous (cv P awq ae a7 hr aj):=axf (yR _ _ _ _ _ _)
@[simp]
lemma sn (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (f:P.aV) (z:ag ((aw8 P awq).awt (bP P awq f)).length) :cv P awq ae a7 hr aj ⟨bP P awq f,z⟩ = eh
    P awq ae a7 hr aj f z:=by simp [cv]
@[simp]
lemma aao (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (z:ag ((aw8 P awq).awt (bO P awq)).length) :cv P awq ae a7 hr aj ⟨bO P awq,z⟩ = ff
    P awq ae a7 hr aj z:=by simp [cv]
@[simp]
lemma x3
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (a7:awq.awS=[]) (hr:0 < awq.awR.length)
  (aj:P.af) :
  eh
    P awq ae a7 hr aj awq.awz.awz =
   gU
    P awq ae a7 hr aj:=by
 simp [eh]
@[simp]
lemma x4
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (a7:awq.awS=[]) (hr:0 < awq.awR.length)
  (aj:P.af)
  {f:P.aV} (b6:f≠awq.awz.awz) :
  eh
    P awq ae a7 hr aj f =
   l7 P awq b6 aj:=by
 simp [eh,b6]
@[simp]
lemma aiX (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (z:ag (awq.awS.length+1)) :gU P awq ae a7 hr aj (cD P awq ae z) = dt P awq ae a7 hr aj (@Quotient.mk'' (bc.c7 awq.awS.length awq.awR.length) (bc.ct awq.awS.length awq.awR.length)
     (.inl z)):=by simp [gU]
@[simp]
lemma ajN (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (z:ag (awq.awR.length+1)) :ff P awq ae a7 hr aj (cS P awq ae z) = dt P awq ae a7 hr aj (@Quotient.mk'' (bc.c7 awq.awS.length awq.awR.length) (bc.ct awq.awS.length awq.awR.length)
     (.inr z)):=by simp [ff]
lemma o2 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) {f:P.aV} (b6:f≠awq.awz.awz) (z:ag (P.awt f).length) :cv P awq ae a7 hr aj ⟨bP P awq f,hB P awq b6 z⟩ =
   P.cX aj ⟨f,z⟩:=by simp_all
lemma m8 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (z:ag (awq.awS.length+1)) :cv P awq ae a7 hr aj ⟨bP P awq awq.awz.awz,cD P awq ae z⟩ = dt P awq ae a7 hr aj (@Quotient.mk'' (bc.c7 awq.awS.length awq.awR.length) (bc.ct awq.awS.length awq.awR.length)
     (.inl z)):=by simp_all
lemma kv (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (z:ag (awq.awR.length+1)) :cv P awq ae a7 hr aj ⟨bO P awq,cS P awq ae z⟩ = dt P awq ae a7 hr aj (@Quotient.mk'' (bc.c7 awq.awS.length awq.awR.length) (bc.ct awq.awS.length awq.awR.length)
     (.inr z)):=by simp_all
lemma zt (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (t:I) :cv P awq ae a7 hr aj ⟨bP P awq awq.awz.awz,cD P awq ae (ag.awG (Fin.last awq.awS.length) t)⟩ = cv P awq ae a7 hr aj ⟨bO P awq,cS P awq ae (ag.awG (0:Fin (awq.awR.length+1))
       (σ t))⟩:=by rw [m8,kv];exact aw9 _ (auE (.rel _ _ (bc.bU.awN t)))
lemma uN (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (o:P.ar) (t:I) :cv P awq ae a7 hr aj (((aw8 P awq).ba (dW P awq ae a7 hr o)).ca t) =
   P.cX aj ((P.ba o).ca t):=by
 rcases o with ⟨f,i⟩;by_cases b6:f=awq.awz.awz
 ·subst f;rw [lN];change cv _ _ _ _ _ _ ⟨bO P _,ag.awG (db P _ ae ((eQ _ _ _ _ _ i).addNat 1)) t⟩=_;rw [←lL,kv,←nL,mL]; rfl
 ·simp [b6];change cv _ _ _ _ _ _ ⟨bP P _ f,ag.awG (gA P _ b6 i) t⟩=_;rw [←mK,o2]; rfl
lemma ko (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (q:(aw8 P awq).ar) (e:P.awF) (iK:q.awY=e.castSucc) :∃ o:P.ar,dW
    P awq ae a7 hr o=q:=by
 rcases q with ⟨qf,j⟩;rcases kO P _ qf with ⟨f,rfl⟩ | rfl
 ·by_cases b6:f=awq.awz.awz
  ·subst f;have:=d2 P _ ae;have:=afy a7
   have hq:(⟨bP P _ awq.awz.awz,j⟩:(aw8 P _).ar) =
     cQ P _ ae:=by simp [cQ,true_and];omega
   exact (P1.fl e ((hq▸iK).symm.trans (f1 ..))).elim
  ·exact ⟨⟨f,⟨j.val,f8 P _ b6▸j.isLt⟩⟩,
    by simp [b6,gA]⟩
 ·by_cases hj:j.val=0
  ·have hq:(⟨bO P _,j⟩:(aw8 P _).ar) =
     dq P _ ae:=by simp [dq,Fin.ext_iff,hj]
   exact (P1.fl e ((hq▸iK).symm.trans (km ..))).elim
  ·have:=eo P _ ae;obtain ⟨i,hi⟩:=xq P _ ae a7 hr ⟨j.val - 1,by omega⟩
   refine ⟨⟨awq.awz.awz,i⟩,?_⟩;rw [lN];simp [Fin.ext_iff,db,hi];omega
lemma oV
  (P:aa) (awq:aG P)
  (ae:awq.awz.an=false)
  (a7:awq.awS=[]) (hr:0 < awq.awR.length)
  (aj:P.af)
  (q:(aw8 P awq).aC) (e:P.awF)
  (pX:q.aww.awY=e.castSucc) :
  ∃ r:P.aC,
   gX
    P awq ae a7 hr r=q:=by
 have ht:=(gM q).trans pX;obtain ⟨s,hs⟩:=ko _ _ _ _ _ q.aww e pX;obtain ⟨u,hu⟩:=ko _ _ _ _ _ q.awv e ht
 have hse:s.awY=e:=atX _
  (by rw [←rU P _ ae a7 hr,hs,pX])
 have hue:u.awY=e:=atX _
  (by rw [←rU P _ ae a7 hr,hu,ht])
 have hI:=fun hb=>q.cK (by
  rw [pX,←hse];exact (fi P _ _).symm.trans hb)
 obtain ⟨r,hrs⟩:=aj.u8 s hI;obtain ⟨_,_,hU⟩:=aj.nB s hI
 have hrt:=(hU r.awv ⟨fun h=>r.cC (hrs.trans h),
  (gM r).trans (aw9 _ hrs)⟩).trans
  (hU u ⟨fun h=>q.cC (hs.symm.trans (by rw [h]; exact hu)),hue.trans hse.symm⟩).symm
 have h1:(gX P _ ae a7 hr r).aww=q.aww:=by simp [gX,hrs,hs]
 have h2:(gX P _ ae a7 hr r).awv=q.awv:=by simp [gX,hrt,hu]
 exact ⟨r,mz _ q h1 h2
  (my _ q h1 h2)⟩
lemma tb (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (t:I) :cv P awq ae a7 hr aj (((aw8 P awq).ba (cQ P awq ae)).ca t) = cv P awq ae a7 hr aj (((aw8 P awq).ba (dq P awq ae)).ca
       (σ t)):=by
 rw [←m4,←m5]
 exact zt
  _ _ _ _ _ _ t
theorem zu
    (P : aa) (awq : aG P)
    (ae : awq.awz.an = false)
    (a7 : awq.awS = []) (hr : 0 < awq.awR.length)
    (aj : P.af)
    (q : (aw8 P awq).aC) (t : I) :
    cv P awq ae a7 hr aj
        (q.ao.aww.ca t) =
      cv P awq ae a7 hr aj
        (q.ao.awv.ca
          (q.ao.parameter t)) := by
  rcases Fin.eq_castSucc_or_eq_last q.aww.awY with ⟨e, iK⟩ | iK
  · obtain ⟨r, rfl⟩ := oV _ _ ae a7 hr aj _ _ iK
    simpa [gX, uN,
      aP.br.parameter] using P.mX _ r t
  rcases lU P _ _ aj q.aww iK with hs | hs <;>
  rcases lU P _ ae aj q.awv
    ((gM q).trans iK) with ht | ht <;>
  first
  | exact (q.cC (hs.trans ht.symm)).elim
  | have : q.awy = .awK := by
      have := q.awC
      revert this
      cases q.awy <;> simp [hs, ht]
    simp [hs, ht, this, aP.br.parameter,
      aP.eD.j0, tb]
lemma rV (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) {x y:(aw8 P awq).aJ} (c8 :(aw8 P awq).bo (a3 P awq aj) x y) :cv P awq ae a7 hr aj x = cv
    P awq ae a7 hr aj y:=by
 induction c8 with
 | rel _ _ h=>rcases h with ⟨_,⟨q,rfl⟩,t⟩; exact zu _ _ _ _ _ _ q t
 | _=>simp_all
def pa (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :P.aX aj → (aw8 P awq).aX (a3 P awq aj):=
 Quotient.lift
  (d1 P awq ae a7 hr aj)
  (fun _ _ c8=>tO P awq ae a7 hr aj c8)
def nt (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :(aw8 P awq).aX (a3 P awq aj) → P.aX aj:=
 Quotient.lift
  (cv P awq ae a7 hr aj)
  (fun _ _ c8=>rV P awq ae a7 hr aj c8)
@[simp]
lemma vL (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (x:P.aJ) :pa P awq ae a7 hr aj (P.cX aj x) = d1 P awq ae a7 hr aj x:=rfl
@[simp]
lemma ua (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (y:(aw8 P awq).aJ) :nt P awq ae a7 hr aj ((aw8 P awq).cX (a3 P awq aj) y) = cv P awq ae a7 hr aj y:=rfl
lemma ub (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (q:bc.dL awq.awS.length awq.awR.length) :nt P awq ae a7 hr aj (gd P awq ae aj q) = dt
    P awq ae a7 hr aj q:=by
 induction q using awl
 case _ x=>rcases x with z | z; rw [j1];exacts [m8 _ _ _ _ _ _ z,kv _ _ _ _ _ _ z]
lemma m9 (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (q:bc.dL awq.awS.length awq.awR.length) :pa P awq ae a7 hr aj (dt P awq ae a7 hr aj q) =
   gd P awq ae aj q:=by rw [dt];simp [il]
lemma vq (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (x:P.aJ) :nt P awq ae a7 hr aj (d1 P awq ae a7 hr aj x) =
   P.cX aj x:=by
 rcases x with ⟨f,z⟩;by_cases b6:f=awq.awz.awz
 ·subst f;rw [tN];erw [ub,mL]
 ·rw [oJ _ _ _ _ _ _ b6,jN,
   ua,o2]
lemma uO (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) (y:(aw8 P awq).aJ) :pa P awq ae a7 hr aj (cv P awq ae a7 hr aj y) = (aw8 P awq).cX
    (a3 P awq aj) y:=by
 rcases y with ⟨q,z⟩;rcases kO P _ q with ⟨f,rfl⟩ | rfl
 ·by_cases b6:f=awq.awz.awz
  ·subst f;rw [sn,x3];erw [m9,m6]
  ·rw [sn,x4 _ _ _ _ _ _ b6];erw [vL,oJ _ _ _ _ _ _ b6,jN];simp
 ·rw [aao];erw [m9,om]
def zv (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :fd P (aw8 P awq) aj
   (a3 P awq aj) where
 agC:=
  d1
   P awq ae a7 hr aj
 acu:=
  cv
   P awq ae a7 hr aj
 abc:=abv _ _ _ _ _ _
 z5:=zs _ _ _ _ _ _
 aay _ _:=tO _ _ _ _ _ _
 yh _ _:=rV _ _ _ _ _ _
 acv:=vq _ _ _ _ _ _
 abd:=uO _ _ _ _ _ _
lemma qo (P:aa) (awq:aG P) (ae:awq.awz.an=false) (a7:awq.awS=[]) (hr:0 < awq.awR.length) (aj:P.af) :P.b3 (aw8 P awq) aj (a3 P awq aj):=(zv P _ ae a7 hr _).cH
lemma zw (P:aa) (awq:aG P) (ae:awq.awz.an=false) (hl:0 < awq.awS.length) (nG:awq.awR=[]) (aj:P.af) :P.b3 (aw8 P awq) aj
   (a3 P awq aj):=(qo P awq.swap (by simpa  using ae)
  (by simpa [aG.swap] using nG) (by simpa [aG.swap] using hl) _).trans
  ((agX P _).cH _ (a3 P _ aj))
lemma pR (P:aa) (awq:aG P) (ae:awq.awz.an=false) (nM :(awq.awS=[]∧0 < awq.awR.length) ∨ (0 < awq.awS.length∧awq.awR=[])) (aj:P.af) :P.b3 (aw8 P awq) aj
   (a3 P awq aj):=nM.elim (fun h=>qo P _ ae h.1 h.2 _)
  fun h=>zw P _ ae h.1 h.2 _
lemma x5 (P:aa) (awq:aG P) (ae:awq.awz.an=true) (nM :(awq.awS=[]∧0 < awq.awR.length) ∨ (0 < awq.awS.length∧awq.awR=[])) (aj:P.af) :P.b3 (aw8 P awq) aj
   (a3 P awq aj):=by
 refine (pR P awq.flip
  (by simp [dd.flip,ae]) ?_ _).trans
  ((xI P _).cH _ (a3 P _ aj))
 rcases nM with ⟨h1,h2⟩ | ⟨h1,h2⟩<;>simp_all [aG.flip,a8]
lemma adK (P:aa) (awq:aG P) (nM :(awq.awS=[]∧0 < awq.awR.length) ∨ (0 < awq.awS.length∧awq.awR=[])) (aj:P.af) :P.b3 (aw8 P awq) aj
   (a3 P awq aj):=by cases ae:awq.awz.an;exacts [pR P _ ae nM _,x5 P _ ae nM _]
end P2
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
structure bh where
 bR:aa
 awA:bR.af
namespace bh
instance:Coe bh aa:=⟨bh.bR⟩
lemma ext {P Q:bh} (h:P.bR=Q.bR) :
  P=Q:=by cases P; cases Q; cases h; rfl
end bh
inductive iM:bh→bh→Prop
 | ame {P Q:bh}
   (h:iR P.bR Q.bR) :
   iM P Q
 | anF {P Q:bh}
   (h:Nonempty (aK P.bR Q.bR) ∨ Nonempty (aK Q.bR P.bR)) :
   iM P Q
 | arL {P:bh}
   (awq:aG P.bR)
   (nM :(awq.awS=[]∧0 < awq.awR.length) ∨ (0 < awq.awS.length∧awq.awR=[])) :
   iM P
    ⟨P2.aw8 P.bR awq,P2.a3 P.bR awq P.awA⟩
namespace iM
lemma acS {P Q:bh} (e:aK P.bR Q.bR) :iM P Q:=.anF (Or.inl ⟨e⟩)
lemma xt {P Q:bh} (e:aK Q.bR P.bR) :iM P Q:=.anF (Or.inr ⟨e⟩)
lemma acT {P:bh} (awq:aG P.bR) (nM :(awq.awS=[]∧0 < awq.awR.length) ∨ (0 < awq.awS.length∧awq.awR=[])) :iM P ⟨P2.aw8 P.bR awq,P2.a3 P.bR awq P.awA⟩:=.arL awq nM
lemma cH {P Q:bh} (h:iM P Q) :
  P.bR.b3 Q.bR P.awA Q.awA:=by rcases h with h | (e | e) | ⟨awq,h⟩;exacts [h.aia _ _,e.some.cH _ _,(e.some.cH _ _).symm,P2.adK _ awq h _]
end iM
def ak (P Q:bh):Prop:=Relation.EqvGen iM P Q
namespace ak
lemma refl (P:bh):ak P P:=Relation.EqvGen.refl P
lemma anG {P Q:bh} (h:iM P Q) :ak P Q:=Relation.EqvGen.rel P Q h
lemma xu {P Q:bh} (h:iR P.bR Q.bR) :ak P Q:=anG (.ame h)
lemma ahy {P Q:bh} (h:gk P.bR Q.bR) :ak P Q:=xu ⟨Q.bR,h,gk.refl Q.bR⟩
lemma cO {P Q:bh} (e:av P.bR Q.bR) :ak P Q:=ahy (gk.ais e)
lemma at6 {P Q:bh} (h:gG P.bR Q.bR) :ak P Q:=ahy (gk.p1 h)
lemma arM {P Q:bh} (h:fp P.bR Q.bR) :ak P Q:=ahy (gk.p2 h)
lemma acS {P Q:bh} (e:aK P.bR Q.bR) :ak P Q:=anG (.acS e)
lemma xt {P Q:bh} (e:aK Q.bR P.bR) :ak P Q:=anG (.xt e)
lemma acT {P:bh} (awq:aG P.bR) (nM :(awq.awS=[]∧0 < awq.awR.length) ∨ (0 < awq.awS.length∧awq.awR=[])) :ak P ⟨P2.aw8 P.bR awq,P2.a3 P.bR awq P.awA⟩:=anG (.acT awq nM)
lemma symm {P Q:bh} (h:ak P Q) :ak Q P:=Relation.EqvGen.symm P Q h
lemma trans {P Q R:bh} (zO:ak P Q) (hQR:ak Q R) :ak P R:=Relation.EqvGen.trans P Q R zO hQR
lemma cH {P Q:bh} (h:ak P Q) :
  P.bR.b3 Q.bR P.awA Q.awA:=by
 induction h with
 | rel _ _ h=>exact h.cH
 | refl=>exact .refl _ _
 | symm _ _ _ h=>exact h.symm
 | trans _ _ _ _ _ h k=>exact h.trans k
end ak
namespace aE
lemma cw {n:ℕ} (a:Fin n) (U V X:List (au.ad (Fin n))) (haU:a∉U.map ai) (haV:a∉V.map ai) (ql:a∉X.map ai) (aS:(aww a U V X).af) (cq:(awv a U V X).af) :ak ⟨aww a U V X,aS⟩ ⟨awv a U V X,cq⟩:=
 ak.xu
  (aj8 a U V X haU haV ql)
end aE
namespace eR
lemma cw {n:ℕ} (a:Fin n) (X Y:List (au.ad (Fin n))) (ql:a∉X.map ai) (haY:a∉Y.map ai) (aS:(aww a X Y).af) (cq:(awv a X Y).af) :ak ⟨aww a X Y,aS⟩ ⟨awv a X Y,cq⟩:=
 .trans (Q:=⟨_,P2.a3 _ (b4 a X Y) aS⟩)
  (.arM (fp.canonical _ _ (lB a X Y)))
  (.trans (Q:=⟨_,P2.a3 _ (bE a X Y) cq⟩) (.xt (acP a X Y ql haY)) (.symm (.arM (fp.canonical _ _ (lC a X Y)))))
end eR
namespace P1
lemma mG (P:aa) (a:P.awF) (aj:P.af) :ak ⟨awH P a,fZ P a aj⟩ ⟨P,aj⟩:=.symm (.at6 (gG.canonical P a))
end P1
namespace P2
lemma aeB (P:aa) (awq:aG P) (apM:awq.fE) (aj:P.af) :ak ⟨aw8 P awq,a3 P awq aj⟩ ⟨P,aj⟩:=.symm (.arM (fp.canonical P awq apM))
lemma yS (P:aa) (awq:aG P) (nM :(awq.awS=[]∧0 < awq.awR.length) ∨ (0 < awq.awS.length∧awq.awR=[])) (aj:P.af) :ak ⟨aw8 P awq,a3 P awq aj⟩ ⟨P,aj⟩:=.symm (.acT (P:=⟨P,aj⟩) awq nM)
end P2
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
open au
namespace aE
@[simp]
lemma ara {α:Type*} (d:ad α) :a8 [d]=[d.flip]:=rfl
lemma akd {n:ℕ} (aws:List (ad (Fin n))) (f:(aD aws).aV) :f=0:=au7 f
@[simp]
lemma cT {n:ℕ} (aws:List (ad (Fin n))) (f:(aD aws).aV) :(aD aws).awt f=aws:=akd aws f▸rfl
@[simp]
lemma l9 {n:ℕ} (aws:List (ad (Fin n))) (e:Fin n) :(aD aws).cI e =
   (aws.map ai).count e:=by simp [cI,bl]
lemma cV {n:ℕ} {b7 ch:List (ad (Fin n))} (zx :(b7.map ai).Perm (ch.map ai)) (aS:(aD b7).af) :
  (aD ch).af:=by
 refine ⟨⟨0⟩,fun _ h=>aS.2.1 0 (by simp_all),fun f g _=>auF (α:=Fin 1) f g,fun e=>by
  simpa [←zx.count_eq] using aS.2.2.2 e⟩
def bq {n:ℕ} {b7 ch:List (ad (Fin n))} (dS:b7.IsRotated ch) :
  av (aD b7) (aD ch) where
 bv:=aY.refl _
 aH:=Equiv.refl _
 a4 _:=by simpa [cT,aY.wd] using dS
lemma dg {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) (aS:(aww a U V X).af) :(awv a U V X).af:=cV (by simp [auC,aoP]; omega) aS
def bC {n:ℕ} (a:Fin n) :
  aY (Fin n) (Fin n) where
 bz:=Equiv.refl _
 reverse:=fun e↦decide (e=a)
@[simp]
lemma f7 {n:ℕ} (a:Fin n) :(bC a).bk (.awP a)=.awQ a:=if_pos (decide_eq_true rfl)
@[simp]
lemma eN {n:ℕ} (a:Fin n) :(bC a).bk (.awQ a)=.awP a:=if_pos (decide_eq_true rfl)
lemma d3 {n:ℕ} (a e:Fin n) (h:e≠a) (an:Bool) :(bC a).bk
    (if an then .awQ e else .awP e) =
   if an then .awQ e else .awP e:=by cases an<;>exact if_neg (h∘of_decide_eq_true)
lemma bX {n:ℕ} (a:Fin n) (aws:List (ad (Fin n))) (ha:a∉aws.map ai) :
  aws.map (bC a).bk=aws:=by induction aws<;>simp_all;cases ‹ad _›<;>exact if_neg (ha.1∘Eq.symm∘of_decide_eq_true)
abbrev g3 {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :aa:=aD (([.awQ a]++U)++(V++[.awP a]++X))
abbrev g4 {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) :aa:=aD ((U++[.awP a])++(X++[.awQ a]++V))
def jC {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) (haU:a∉U.map ai) (haV:a∉V.map ai) (ql:a∉X.map ai) :av
   (g3 a U V X) (aww a U V X) where
 bv:=bC a
 aH:=Equiv.refl _
 a4 _:=by simp only [cT,alg,auj,eN,f7];rw [bX a U haU,bX a V haV,bX a X ql]
def jD {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) (haU:a∉U.map ai) (haV:a∉V.map ai) (ql:a∉X.map ai) :av
   (g4 a U V X) (awv a U V X) where
 bv:=bC a
 aH:=Equiv.refl _
 a4 _:=by simp only [cT,alg,auj,f7,eN];rw [bX a U haU,bX a X ql,bX a V haV]
lemma iO {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) (aS:(g3 a U V X).af) :(g4 a U V X).af:=cV (by simp [auC,aoP]; omega) aS
lemma ez {n:ℕ} (a:Fin n) (U V X:List (ad (Fin n))) (haU:a∉U.map ai) (haV:a∉V.map ai) (ql:a∉X.map ai) (aS:(g3 a U V X).af) (cq:(g4 a U V X).af) :ak ⟨g3 a U V X,aS⟩
   ⟨g4 a U V X,cq⟩:=by have s:=jC a U V X haU haV ql;have t:=jD a U V X haU haV ql;exact .trans (.cO s) (.trans (cw _ _ _ _ haU haV ql (s.bg aS) (t.bg cq)) (.symm (.cO t)))
end aE
namespace eR
lemma dg {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) (aS:(aww a X Y).af) :(awv a X Y).af:=aE.cV (by simp [auC,aoP]; omega) aS
abbrev g3 {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :aa:=aE.aD (([.awQ a]++X)++([.awQ a]++Y))
abbrev g4 {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :aa:=aE.aD ((X++[.awQ a])++([.awQ a]++a8 Y))
lemma iO {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) (aS:(g3 a X Y).af) :(g4 a X Y).af:=aE.cV (by simp [auC,aoP]; omega) aS
def jC {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) (ql:a∉X.map ai) (haY:a∉Y.map ai) :av
   (g3 a X Y) (aww a X Y) where
 bv:=aE.bC a
 aH:=Equiv.refl _
 a4 _:=by simp only [aE.cT,alg,auj,aE.eN];rw [aE.bX a X ql,aE.bX a Y haY]
def jD {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) (ql:a∉X.map ai) (haY:a∉Y.map ai) :av
   (g4 a X Y) (awv a X Y) where
 bv:=aE.bC a
 aH:=Equiv.refl _
 a4 _:=by
  simp only [aE.cT,alg,auj,aE.eN]
  rw [aE.bX a X ql,
   aE.bX a (a8 Y) (by
    simpa [ew] using haY)]
lemma ez {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) (ql:a∉X.map ai) (haY:a∉Y.map ai) (aS:(g3 a X Y).af) (cq:(g4 a X Y).af) :ak ⟨g3 a X Y,aS⟩
   ⟨g4 a X Y,cq⟩:=by have s:=jC a X Y ql haY;have t:=jD a X Y ql haY;exact .trans (.cO s) (.trans (cw _ _ _ ql haY (s.bg aS) (t.bg cq)) (.symm (.cO t)))
abbrev pJ {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :aa:=aE.aD ([.awP a,.awP a]++X++Y)
abbrev zy {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :aa:=aww a Y (a8 X)
lemma uv {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) (aS:(pJ a X Y).af) :(zy a X Y).af:=aE.cV (by simp [auC,aoP]; omega) aS
lemma acj {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) :
  (pJ a X Y).awt 0 |>.IsRotated
   ((awv a Y (a8 X)).awt 0):=by simpa using (aaE (l:=[.awP a,.awP a]++X) (l':=Y) :)
lemma sU {n:ℕ} (a:Fin n) (X Y:List (ad (Fin n))) (ql:a∉X.map ai) (haY:a∉Y.map ai) (aS:(pJ a X Y).af) (cq:(zy a X Y).af) :ak ⟨pJ a X Y,aS⟩
   ⟨zy a X Y,cq⟩:=by
 have r:=aE.bq (acj a X Y)
 exact .trans (.cO (Q:=⟨_,r.bg aS⟩) r) (.symm
  (cw _ _ _ haY (by simpa using ql) _ _))
end eR
namespace Handle
abbrev aww {n:ℕ} (a b:Fin n) (U V X Y:List (ad (Fin n))) :aa:=aE.aww a U ([.awP b]++V) (X++[.awQ b]++Y)
abbrev ake {n:ℕ} (a b:Fin n) (U V X Y:List (ad (Fin n))) :aa:=aE.awv a U ([.awP b]++V) (X++[.awQ b]++Y)
abbrev ahz {n:ℕ} (a b:Fin n) (U V X Y:List (ad (Fin n))) :aa:=aE.aww b (V++U) ([.awQ a]++X) (Y++[.awP a])
abbrev aiY {n:ℕ} (a b:Fin n) (U V X Y:List (ad (Fin n))) :aa:=aE.awv b (V++U) ([.awQ a]++X) (Y++[.awP a])
abbrev aiZ {n:ℕ} (a b:Fin n) (U V X Y:List (ad (Fin n))) :aa:=aE.g3 a (X++V++U) ([.awQ b]++Y) [.awP b]
abbrev awv {n:ℕ} (a b:Fin n) (U V X Y:List (ad (Fin n))) :aa:=aE.g4 a (X++V++U) ([.awQ b]++Y) [.awP b]
lemma dg {n:ℕ} (a b:Fin n) (U V X Y:List (ad (Fin n))) (aS:(aww a b U V X Y).af) :(awv a b U V X Y).af:=aE.cV (by simp [auC,aoP]; omega) aS
lemma abx {n:ℕ} (a b:Fin n) (U V X Y:List (ad (Fin n))) :
  (awv a b U V X Y).awt 0 |>.IsRotated
   ([.awP a,.awP b,.awQ a,.awQ b]++Y++X++V++U):=by simpa using (aaE (l:=X++V++U) (l':=[.awP a,.awP b,.awQ a,.awQ b]++Y) :)
lemma na {n:ℕ} (a b:Fin n) (U V X Y:List (ad (Fin n))) :
  (ake a b U V X Y).awt 0 |>.IsRotated
   ((ahz a b U V X Y).awt 0):=by simpa using (aaE (l:=U++[.awQ a]++X++[.awQ b]++Y++[.awP a]) (l':=[.awP b]++V) :)
lemma nb {n:ℕ} (a b:Fin n) (U V X Y:List (ad (Fin n))) :
  (aiY a b U V X Y).awt 0 |>.IsRotated
   ((aiZ a b U V X Y).awt 0):=by simpa using (aaE (l:=V++U++[.awQ b]++Y++[.awP a]++[.awP b]) (l':=[.awQ a]++X) :)
theorem cw {n : ℕ} (a b : Fin n)
    (U V X Y : List (ad (Fin n)))
    (hab : a ≠ b)
    (haU : a ∉ U.map ai)
    (haV : a ∉ V.map ai)
    (ql : a ∉ X.map ai)
    (haY : a ∉ Y.map ai)
    (hbU : b ∉ U.map ai)
    (hbV : b ∉ V.map ai)
    (hbX : b ∉ X.map ai)
    (hbY : b ∉ Y.map ai)
    (aS : (aww a b U V X Y).af)
    (cq : (awv a b U V X Y).af) :
    ak
      ⟨aww a b U V X Y, aS⟩
      ⟨awv a b U V X Y, cq⟩ := by
  have r1 := aE.bq (na a b U V X Y)
  have r2 := aE.bq (nb a b U V X Y)
  have v1 := aE.dg _ _ _ _ aS
  have v := r1.bg v1
  have w := aE.dg _ _ _ _ v
  refine .trans (aE.cw _ _ _ _ haU ?_ ?_ _ v1) (.trans
    (.cO (Q := ⟨_, v⟩) r1) (.trans (aE.cw _ _ _ _ ?_ ?_ ?_ _ w)
    (.trans (.cO (Q := ⟨_, r2.bg w⟩) r2)
    (aE.ez _ _ _ _ ?_ ?_ ?_ _ _))))
  all_goals simp [ai, *, eq_comm]
end Handle
namespace rg
private structure asr (P Q:aa):Prop where
 dg:P.af→Q.af
 cw :
  ∀ (aj:P.af) (aF:Q.af),
   ak ⟨P,aj⟩ ⟨Q,aF⟩
abbrev aww {n:ℕ} (a b c:Fin n) (X Y:List (ad (Fin n))) :aa:=
 eR.pJ a
  (X++[.awP b,.awP c]) ([.awQ b,.awQ c]++Y)
abbrev ake {n:ℕ} (a b c:Fin n) (X Y:List (ad (Fin n))) :aa:=
 eR.zy a
  (X++[.awP b,.awP c]) ([.awQ b,.awQ c]++Y)
abbrev ahz {n:ℕ} (a b c:Fin n) (X Y:List (ad (Fin n))) :aa:=
 eR.g3 b
  ([.awQ c]++Y++[.awP a]++[.awQ c])
  (a8 X++[.awP a])
abbrev aiY {n:ℕ} (a b c:Fin n) (X Y:List (ad (Fin n))) :aa:=
 eR.g4 b
  ([.awQ c]++Y++[.awP a]++[.awQ c])
  (a8 X++[.awP a])
abbrev aiZ {n:ℕ} (a b c:Fin n) (X Y:List (ad (Fin n))) :aa:=
 eR.g3 c
  (Y++[.awP a])
  ([.awQ b,.awQ b,.awQ a]++X)
abbrev arN {n:ℕ} (a b c:Fin n) (X Y:List (ad (Fin n))) :aa:=
 eR.g4 c
  (Y++[.awP a])
  ([.awQ b,.awQ b,.awQ a]++X)
abbrev apW {n:ℕ} (a b c:Fin n) (X Y:List (ad (Fin n))) :aa:=
 eR.aww a
  ([.awP b,.awP b]++Y)
  ([.awQ c,.awQ c]++a8 X)
abbrev awv {n:ℕ} (a b c:Fin n) (X Y:List (ad (Fin n))) :aa:=
 eR.awv a
  ([.awP b,.awP b]++Y)
  ([.awQ c,.awQ c]++a8 X)
lemma na {n:ℕ} (a b c:Fin n) (X Y:List (ad (Fin n))) :
  (ake a b c X Y).awt 0 |>.IsRotated
   ((ahz a b c X Y).awt 0):=by simpa [a8,ad.flip] using (aaE (l:=[.awP a]) (l':=[.awQ b,.awQ c]++Y++[.awP a,.awQ c,.awQ b]++a8 X) :)
lemma nb {n:ℕ} (a b c:Fin n) (X Y:List (ad (Fin n))) :
  (aiY a b c X Y).awt 0 |>.IsRotated
   ((aiZ a b c X Y).awt 0):=by simp [ad.flip]; exact .refl _
lemma aaS {n:ℕ} (a b c:Fin n) (X Y:List (ad (Fin n))) :
  (arN a b c X Y).awt 0 |>.IsRotated
   ((apW a b c X Y).awt 0):=by simpa [a8,ad.flip] using (aaE (l:=Y++[.awP a,.awQ c,.awQ c]++a8 X) (l':=[.awP a,.awP b,.awP b]) :)
lemma zz {n:ℕ} (a b c:Fin n) (X Y:List (ad (Fin n))) :
  (awv a b c X Y).awt 0 |>.IsRotated
   ([.awP a,.awP a]++X ++
    [.awP c,.awP c,.awP b,.awP b]++Y):=by simp only [aE.ajs,ye,ahV];simpa [a8,ad.flip] using (aaE (l:=[.awP b,.awP b]++Y) (l':=[.awP a,.awP a]++X++[.awP c,.awP c]) :)
theorem cw {n : ℕ} (a b c : Fin n)
    (X Y : List (ad (Fin n)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ql : a ∉ X.map ai) (haY : a ∉ Y.map ai)
    (hbX : b ∉ X.map ai) (hbY : b ∉ Y.map ai)
    (hcX : c ∉ X.map ai) (hcY : c ∉ Y.map ai)
    (aS : (aww a b c X Y).af)
    (cq : (awv a b c X Y).af) :
    ak
      ⟨aww a b c X Y, aS⟩
      ⟨awv a b c X Y, cq⟩ := by
  have r1 := aE.bq (na a b c X Y)
  have r2 := aE.bq (nb a b c X Y)
  have r3 := aE.bq (aaS a b c X Y)
  have v1 := eR.uv _ _ _ aS
  have v2 := r1.bg v1
  have v3 := eR.iO _ _ _ v2
  have v4 := r2.bg v3
  have v5 := eR.iO _ _ _ v4
  refine .trans (eR.sU _ _ _ ?_ ?_ _ v1) (.trans
    (.cO (Q := ⟨_, v2⟩) r1) (.trans (eR.ez _ _ _
    ?_ ?_ _ v3) (.trans (.cO (Q := ⟨_, v4⟩) r2) (.trans
    (eR.ez _ _ _ ?_ ?_ _ v5) (.trans
    (.cO (Q := ⟨_, r3.bg v5⟩) r3) (eR.cw _ _ _ ?_ ?_ _ _))))))
  all_goals simp [ai, *, eq_comm]
end rg
namespace yT
abbrev aww {n:ℕ} (a:Fin n) (H X V:List (ad (Fin n))) :aa:=aE.aD (([.awP a]++H)++([.awQ a]++X++V))
abbrev apj {n:ℕ} (a:Fin n) (H X V:List (ad (Fin n))) :aa:=aE.g3 a X V H
abbrev awv {n:ℕ} (a:Fin n) (H X V:List (ad (Fin n))) :aa:=aE.g4 a X V H
lemma acU {n:ℕ} (a:Fin n) (H X V:List (ad (Fin n))) :
  (aww a H X V).awt 0 |>.IsRotated
   ((apj a H X V).awt 0):=by simpa using (aaE (l:=[.awP a]++H) (l':=[.awQ a]++X++V) :)
lemma rW {n:ℕ} (a:Fin n) (H X V:List (ad (Fin n))) :
  (awv a H X V).awt 0 |>.IsRotated
   ([.awP a]++H++[.awQ a]++V++X):=by simpa using (aaE (l:=X) (l':=[.awP a]++H++[.awQ a]++V) :)
lemma cw {n:ℕ} (a:Fin n) (H X V:List (ad (Fin n))) (haH:a∉H.map ai) (ql:a∉X.map ai) (haV:a∉V.map ai) (aS:(aww a H X V).af) (cq:(awv a H X V).af) :ak ⟨aww a H X V,aS⟩
   ⟨awv a H X V,cq⟩:=by
 have r:=aE.bq (acU a H X V)
 exact .trans (.cO (Q:=⟨_,r.bg aS⟩) r)
  (aE.ez _ _ _ _ ql haV haH _ _)
end yT
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
open au
namespace az
abbrev awv {n:ℕ} (X:List (ad (Fin n))) :aa:=aE.aD X
abbrev aww {n:ℕ} (X:List (ad (Fin n))) :aa:=
 aE.aD
  ([.awP (P1.a5 n),.awQ (P1.a5 n)] ++ P2.a6 X)
lemma oK {n:ℕ} (aws:List (ad (Fin (n+1)))) (afz:P1.a5 n∉aws.map ai) :
  P2.a6 (P1.gS aws)=aws:=by
 induction aws with
 | nil=>rfl
 | cons d aws ih=>
  rcases d with e | e<;>induction e using Fin.lastCases<;>
   simp_all [P1.gS,P2.a6,P1.a5,ai]
def iT {n:ℕ} (a:Fin (n+1)) :Fin (n+1) ≃ Fin (n+1):=Equiv.swap a (Fin.last n)
def gN {n:ℕ} (a:Fin (n+1)) (X:List (ad (Fin (n+1)))) :List (ad (Fin (n+1))):=X.map (ad.mapEquiv (iT a))
def cZ {n:ℕ} (a:Fin (n+1)) (X:List (ad (Fin (n+1)))) :List (ad (Fin n)):=P1.gS (gN a X)
lemma pb {n:ℕ} (a:Fin (n+1)) (X:List (ad (Fin (n+1)))) (ha:a∉X.map ai) :
  P1.a5 n∉(gN a X).map ai:=by simpa [gN,iT,P1.a5,Equiv.swap_apply_eq_iff] using ha
lemma iU {n:ℕ} (a:Fin (n+1)) (X:List (ad (Fin (n+1)))) (ha:a∉X.map ai) :P2.a6 (cZ a X)=gN a X:=
 oK
  (gN a X) (pb a X ha)
abbrev nc {n:ℕ} (a:Fin (n+1)) (X:List (ad (Fin (n+1)))) :aa:=aE.aD ([.awP a,.awQ a]++X)
def jQ {n:ℕ} (a:Fin (n+1)) (X:List (ad (Fin (n+1)))) (ha:a∉X.map ai) :av
   (nc a X) (aww (cZ a X)) where
 bv:=aY.ofEquiv (iT a)
 aH:=Equiv.refl _
 a4 _:=by rw [aE.cT,aE.cT,aY.xa,iU a X ha];simp [gN,iT,P1.a5]; rfl
def b4 {n:ℕ} (X:List (ad (Fin n))) :
  aG (aww X) where
 awz:=⟨0,false⟩
 awS:=[.awP (P1.a5 n)]
 awR:=[.awQ (P1.a5 n)]++P2.a6 X
 a4:=afs _
def bE {n:ℕ} (X:List (ad (Fin n))) :aG (awv X):=aG.canonical ⟨0,false⟩ 0
@[simp]
lemma aow {n:ℕ} (X:List (ad (Fin n))) :(b4 X).awS=[.awP (P1.a5 n)]:=rfl
@[simp]
lemma anH {n:ℕ} (X:List (ad (Fin n))) :(b4 X).awR = [.awQ (P1.a5 n)]++P2.a6 X:=rfl
lemma lB {n:ℕ} (X:List (ad (Fin n))) :
  (b4 X).fE:=by constructor<;>simp
@[simp]
lemma zA {n:ℕ} (X:List (ad (Fin n))) :(bE X).awS=[]:=rfl
@[simp]
lemma xL {n:ℕ} (X:List (ad (Fin n))) :(bE X).awR=X:=rfl
lemma kD {n:ℕ} (X:List (ad (Fin n))) :P1.eb (P1.a5 n) (P2.a6 X) =
   P2.a6 (P2.a6 X):=by
 induction X with
 | nil=>rfl
 | cons d X ih=>rcases d with e | e<;>simp_all [P2.a6,P1.ek,P1.a5]
lemma zB {n:ℕ} (X:List (ad (Fin n))) :P2.aw8 (aww X) (b4 X) = P1.awH (P2.aw8 (awv X) (bE X))
    (P2.a5 (awv X)):=by have:=kD X;simp_all [P2.aw8,P2.a6,P2.ahj,P2.dN,b4,P2.eW,P2.a5,P2.c3,P2.dZ,P1.awH,bE,Fin.lastCases,Fin.reverseInduction,Fin.reverseInduction.go,b2,P1.gR]
lemma amt {n:ℕ} (X:List (ad (Fin n))) (aS:(aww X).af) {v} :ak ⟨aww X,aS⟩ ⟨P1.awH (P2.aw8 (awv X) (bE X)) (P2.a5 (awv X)),v⟩:=by rw [←bh.ext (P:=⟨_,P2.a3 _ (b4 X) aS⟩) (Q:=⟨_,v⟩) (zB X)];exact .arM (fp.canonical _ _ (lB X))
lemma dg {n:ℕ} (X:List (ad (Fin n))) (hX:X≠[]) (aS:(aww X).af) :
  (awv X).af:=by
 refine ⟨⟨0⟩,fun _↦by simpa using hX,fun f g _↦(au7 f).trans (au7 g).symm,
  fun e↦?_⟩
 simpa [aoP,P2.lz,ai,P1.a5,(asl e).symm] using
  aS.2.2.2 e.castSucc
lemma cw {n:ℕ} (X:List (ad (Fin n))) (hX:X≠[]) (aS:(aww X).af) :ak ⟨aww X,aS⟩ ⟨awv X,dg X hX aS⟩:=
 (amt X aS).trans
  ((P1.mG _ _ _).trans (P2.yS _ _ (.inl ⟨zA X,avd.mpr hX⟩) _))
lemma uw (aS:(aww ([]:List (ad (Fin 0)))).af) :ak ⟨aww ([]:List (ad (Fin 0))),aS⟩ ⟨bM,dk⟩:=
 (amt _ aS).trans
  (P1.mG _ _ dk)
namespace Context
abbrev awv {n:ℕ} (X:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :
  aa where
 cb:=n
 eG:=X::W
abbrev aww {n:ℕ} (X:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :
  aa where
 cb:=n+1
 eG:=([.awP (P1.a5 n),.awQ (P1.a5 n)] ++ P2.a6 X)::W.map P2.a6
def b4 {n:ℕ} (X:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :
  aG (aww X W) where
 awz:=⟨⟨0,Nat.succ_pos _⟩,false⟩
 awS:=[.awP (P1.a5 n)]
 awR:=[.awQ (P1.a5 n)]++P2.a6 X
 a4:=afs _
def bE {n:ℕ} (X:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :aG (awv X W):=aG.canonical ⟨⟨0,Nat.succ_pos _⟩,false⟩ 0
@[simp]
lemma aow {n:ℕ} (X:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :(b4 X W).awS=[.awP (P1.a5 n)]:=rfl
@[simp]
lemma anH {n:ℕ} (X:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :(b4 X W).awR = [.awQ (P1.a5 n)]++P2.a6 X:=rfl
@[simp]
lemma zA {n:ℕ} (X:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :(bE X W).awS=[]:=rfl
@[simp]
lemma xL {n:ℕ} (X:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :(bE X W).awR=X:=rfl
def apk {n:ℕ} (X:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :(aww X W).aV ≃ (awv X W).aV:=finCongr (by simp)
def acV {n:ℕ} (X:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :(P2.aw8 (aww X W) (b4 X W)).aV ≃ (P1.awH (P2.aw8 (awv X W) (bE X W)) (P2.a5 (awv X W))).aV:=
 (P2.aH (aww X W) (b4 X W)).symm |>.trans
  ((finCongr (by simp)).trans
   ((P2.aH (awv X W) (bE X W)).trans (P1.aH (P2.aw8 (awv X W) (bE X W)) (P2.a5 (awv X W)))))
@[simp]
lemma ag0 {n:ℕ} (X:List (ad (Fin n))) (W:List (List (ad (Fin n)))) (f:(P2.aw8 (aww X W) (b4 X W)).aV) :(acV X W f).val=f.val:=rfl
@[simp]
lemma aqv {n:ℕ} (X:List (ad (Fin n))) (W:List (List (ad (Fin n)))) (f:(aww X W).aV) :acV X W (P2.bP (aww X W) (b4 X W) f) = P1.aH (P2.aw8 (awv X W) (bE X W)) (P2.a5 (awv X W)) (P2.bP (awv X W) (bE X W) (apk X W f)):=rfl
@[simp]
lemma apF {n:ℕ} (X:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :acV X W (P2.bO (aww X W) (b4 X W)) = P1.aH (P2.aw8 (awv X W) (bE X W)) (P2.a5 (awv X W)) (P2.bO (awv X W) (bE X W)):=
 aq8 ((ag0 X W _).trans
  (show (aww X W).eG.length=(awv X W).eG.length by simp))
end Context
lemma vr {n:ℕ} (a:Fin (n+1)) (X:List (ad (Fin (n+1)))) (ha:a∉X.map ai) (lD:cZ a X≠[]) (aS:(nc a X).af) :ak ⟨nc a X,aS⟩ ⟨awv (cZ a X),dg (cZ a X) lD ((jQ a X ha).bg aS)⟩:=
 (ak.cO (jQ a X ha)).trans
  (cw _ lD ((jQ a X ha).bg aS))
abbrev mT {n:ℕ} (a:Fin (n+1)) (X:List (ad (Fin (n+1)))) :aa:=aE.aD ([.awQ a,.awP a]++X)
def ke {n:ℕ} (a:Fin (n+1)) (X:List (ad (Fin (n+1)))) (ha:a∉X.map ai) :av
   (mT a X) (nc a X) where
 bv:=aE.bC a
 aH:=Equiv.refl _
 a4 _:=by simp only [aE.cT,alg,asm,au4,aE.eN,aE.f7];rw [aE.bX a X ha]
lemma yU {n:ℕ} (a:Fin (n+1)) (X:List (ad (Fin (n+1)))) (ha:a∉X.map ai) (lD:cZ a X≠[]) (aS:(mT a X).af) :ak ⟨mT a X,aS⟩ ⟨awv (cZ a X),dg (cZ a X) lD ((jQ a X ha).bg ((ke a X ha).bg aS))⟩:=
 (ak.cO (ke a X ha)).trans
  (vr a X ha lD ((ke a X ha).bg aS))
lemma rh {n:ℕ} (aws:List (ad (Fin (n+1)))) (a:Fin (n+1)) (X:List (ad (Fin (n+1)))) (dS:aws.IsRotated ([.awP a,.awQ a]++X)) (ha:a∉X.map ai) (lD:cZ a X≠[]) (aS:(aE.aD aws).af) :ak ⟨aE.aD aws,aS⟩ ⟨awv (cZ a X),dg (cZ a X) lD ((jQ a X ha).bg ((aE.bq dS).bg aS))⟩:=
 (ak.cO (aE.bq dS)).trans
  (vr a X ha lD ((aE.bq dS).bg aS))
lemma nN {n:ℕ} (aws:List (ad (Fin (n+1)))) (a:Fin (n+1)) (X:List (ad (Fin (n+1)))) (dS:aws.IsRotated ([.awQ a,.awP a]++X)) (ha:a∉X.map ai) (lD:cZ a X≠[]) (aS:(aE.aD aws).af) :ak ⟨aE.aD aws,aS⟩ ⟨awv (cZ a X),dg (cZ a X) lD ((jQ a X ha).bg ((ke a X ha).bg ((aE.bq dS).bg aS)))⟩:=
 (ak.cO (aE.bq dS)).trans
  (yU a X ha lD ((aE.bq dS).bg aS))
end az
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
open au
namespace iJ
abbrev awv {n:ℕ} (U V:List (ad (Fin n))) :aa:=aE.aD (U++V)
def bE {n:ℕ} (U V:List (ad (Fin n))) :
  aG (awv U V) where
 awz:=⟨0,false⟩
 awS:=U
 awR:=V
 a4:=afs _
@[simp]
lemma zA {n:ℕ} (U V:List (ad (Fin n))) :(bE U V).awS=U:=rfl
@[simp]
lemma xL {n:ℕ} (U V:List (ad (Fin n))) :(bE U V).awR=V:=rfl
namespace fj
abbrev awv {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :
  aa where
 cb:=n
 eG:=(U++V)::W
abbrev gV {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :
  aa where
 cb:=n+1
 eG:=
  (P2.a6 U ++ [.awP (P1.a5 n),.awQ (P1.a5 n)] ++ P2.a6 V) ::
   W.map P2.a6
def kp {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :
  aG (gV U V W) where
 awz:=⟨⟨0,by simp [gV]⟩,false⟩
 awS:=P2.a6 U++[.awP (P1.a5 n)]
 awR:=[.awQ (P1.a5 n)]++P2.a6 V
 a4:=by simp [b2,awt]; rfl
lemma ack {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :
  (kp U V W).fE:=by constructor<;>simp [kp]
def bE {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :
  aG (awv U V W) where
 awz:=⟨⟨0,by simp [awv]⟩,false⟩
 awS:=U
 awR:=V
 a4:=afs _
@[simp]
lemma zA {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :(bE U V W).awS=U:=rfl
@[simp]
lemma xL {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :(bE U V W).awR=V:=rfl
abbrev aww {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :aa:=P2.aw8 (awv U V W) (bE U V W)
def qL {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :(P1.awH (aww U V W) (P1.a5 n)).aV ≃ (P2.aw8 (gV U V W) (kp U V W)).aV:=finCongr (by erw [P1.adY]; simp [aww,P2.aw8])
@[simp]
lemma am8 {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) (f:(P1.awH (aww U V W) (P1.a5 n)).aV) :(qL U V W f).val=f.val:=rfl
@[simp]
lemma adL {n:ℕ}
  (U V:List (ad (Fin n)))
  (W:List (List (ad (Fin n))))
  (f:(awv U V W).aV) :
  qL U V W
    (P1.aH (aww U V W) (P1.a5 n)
     (P2.bP (awv U V W) (bE U V W) f)) =
   P2.bP (gV U V W) (kp U V W)
    ⟨f.val,by
     change f.val < (W.map P2.a6).length+1;simpa [awv] using f.isLt⟩:=rfl
@[simp]
lemma acl {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :qL U V W (P1.aH (aww U V W) (P1.a5 n) (P2.bO (awv U V W) (bE U V W))) = P2.bO (gV U V W) (kp U V W):=aq8 (show (awv U V W).eG.length=(gV U V W).eG.length by simp)
def acW {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :(aww U V W).aV:=
 P2.bP (awv U V W) (bE U V W)
  (bE U V W).awz.awz
def bO {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :(aww U V W).aV:=P2.bO (awv U V W) (bE U V W)
def xv {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) (i:Fin W.length) :(awv U V W).aV:=⟨i.val+1,by simp⟩
def j8 {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) (i:Fin W.length) :(aww U V W).aV:=
 P2.bP (awv U V W) (bE U V W)
  (xv U V W i)
@[simp]
lemma ahA {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :(aww U V W).awt (acW U V W) =
   P2.a6 U++[.awP (P1.a5 n)]:=by simp [aww,acW,bE,P2.c3,P2.dZ,P2.a5,awv];rfl
@[simp]
lemma ajy {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :(aww U V W).awt (bO U V W) =
   [.awQ (P1.a5 n)]++P2.a6 V:=by simp [aww,bO,bE,P2.dN,P2.eW,P2.a5,awv];rfl
@[simp]
lemma ag1 {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) (i:Fin W.length) :(awv U V W).awt (xv U V W i) =
   W.get i:=by simp [awv,xv,aa.awt]
@[simp]
lemma lE {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) (i:Fin W.length) :(aww U V W).awt (j8 U V W i) = P2.a6 (W.get i):=
 (P2.eg _ _ fun h↦by cases aw9 Fin.val h).trans
  (aw9 _ (ag1 U V W i))
def lp {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :av (P1.awH (aww U V W) (P1.a5 n))
   (P2.aw8 (gV U V W) (kp U V W)) where
 bv:=by change aY (Fin (n+2)) (Fin (n+2));exact aY.refl _
 aH:=qL U V W
 a4 f:=by
  obtain ⟨p,rfl⟩:=(P1.aH (aww U V W) (P1.a5 n)).surjective f;erw [P1.gW,aY.wd];rcases P2.kO (awv U V W) (bE U V W) p with ⟨q,rfl⟩ | rfl
  ·rw [adL,P2.ae9,P2.ae9];induction q using Fin.cases with
   | zero=>simp [bE,kp,P2.c3,P2.dZ,P2.rq,P2.a5,az.kD,P1.agq];simp [P2.a6,P1.gR,P1.a5]; rfl
   | succ i=>simp [bE,kp,az.kD,awt,gV]; rfl
  ·rw [acl,P2.c4,P2.c4];simp [bE,kp,P2.dN,P2.eW,P2.rq,P2.a5,az.kD];simp [P2.a6,P1.gR,P1.a5]; rfl
@[simp]
lemma apl {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) :(gV U V W).awt 0 = P2.a6 U ++ [.awP (P1.a5 n),.awQ (P1.a5 n)] ++ P2.a6 V:=rfl
@[simp]
lemma agb {n:ℕ}
  (U V:List (ad (Fin n)))
  (W:List (List (ad (Fin n))))
  (i:Fin W.length) :
  (gV U V W).awt
    ⟨i.val+1,by
     change i.val+1 < (W.map P2.a6).length+1;simp⟩ =
   P2.a6 (W.get i):=by simp [gV,aa.awt]
@[simp]
lemma ux {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) (i:Fin (W.map P2.a6).length) :(gV U V W).awt i.succ = P2.a6
    (W.get ⟨i.val,by simpa using i.isLt⟩):=agb U V W ⟨i,by simpa using i.isLt⟩
lemma v6 {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) (aS:(aww U V W).af) :
  (gV U V W).af:=by
 have k (j:Fin (W.map P2.a6).length) h :
   ¬((gV U V W).awt 0).IsRotated ((gV U V W).awt j.succ):=
  fun r↦P2.abh (awv U V W) (W.get ⟨j,h⟩)
   (by simpa [P2.a5] using r.mem_iff.mp (by simp:ad.awP (P1.a5 n)∈_))
 refine ⟨⟨0,by simp⟩,fun f↦?_,fun f g dT↦?_,fun e↦?_⟩
 ·cases f using Fin.cases
  ·simp
  ·rename_i i;have:=aS.2.1 (j8 U V W ⟨i,by simpa using i.isLt⟩)
   simp only [ux,lE] at this ⊢;exact this
 ·cases f using Fin.cases<;>cases g using Fin.cases
  ·rfl
  all_goals rename_i i
  ·exact (k i (by simpa using i.isLt) dT).elim
  ·exact (k i (by simpa using i.isLt) dT.symm).elim
  ·rename_i j
   exact aq8 (aw9 Fin.val (aS.2.2.1 (j8 U V W ⟨j,by simpa using j.isLt⟩)
    (j8 U V W ⟨i,by simpa using i.isLt⟩) (by simp only [ux,lE] at dT ⊢; exact dT)) :)
 ·rw [P2.fi _ (kp U V W) e];exact ((lp U V W).bg (P1.fZ _ _ aS)).2.2.2 e.castSucc
lemma ahB {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) (anI:(aww U V W).IsConnected) :(gV U V W).IsConnected:=P2.aj0 _ _ ((lp U V W).isConnected (P1.alp _ _ anI))
lemma adM {n:ℕ} (U V:List (ad (Fin n))) (W:List (List (ad (Fin n)))) (aS:(aww U V W).af) :ak ⟨aww U V W,aS⟩ ⟨gV U V W,v6 U V W aS⟩:=.xu ⟨_,(gk.p1 (gG.canonical _ (P1.a5 n))).trans (.ais (lp U V W)),.p2 (fp.canonical _ _ (ack U V W))⟩
end fj
end iJ
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
open au
def gH (N:bV) (hN:N.ix) :bh:=⟨N.fW,N.en hN⟩
@[simp]
lemma akI (N:bV) (hN:N.ix) :(gH N hN).bR = N.fW:=rfl
structure dj (P:bh) where
 dM:bV
 awJ:dM.ix
 bu :
  ak P
   (gH dM awJ)
namespace dj
def canonical (N:bV) (hN:N.ix) :
  dj (gH N hN) where
 dM:=N
 awJ:=hN
 bu:=ak.refl _
def vs {P Q:bh} (zO:ak P Q) (aw6:dj Q) :
  dj P where
 dM:=aw6.dM
 awJ:=aw6.awJ
 bu:=zO.trans aw6.bu
def cO {P Q:bh} (e:av P.bR Q.bR) (aw6:dj Q) :dj P:=aw6.vs (ak.cO e)
lemma cH {P:bh} (aw6:dj P) :P.bR.b3 aw6.dM.fW P.awA (aw6.dM.en aw6.awJ):=aw6.bu.cH
end dj
namespace az
end az
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
open au
namespace aiv
def rX {P Q:aa} (bv:aY P.awF Q.awF) (aH:P.aV ≃ Q.aV) (cY:P.aV→Bool) (a4 :∀ f,((P.b2 ⟨f,cY f⟩).map bv.bk).IsRotated (Q.awt (aH f))) :
  aK P Q where
 bv:=bv
 aH:=aH
 cY:=cY
 a4 f:=by
  cases h:cY f
  ·simpa [aa.b2,h] using a4 f
  ·simpa [aa.b2,h] using nA (a4 f)
def fO (P:aa):ℕ:=P.cb - 1
lemma aeC (P:aa) (e:P.awF) :fO P+1=P.cb:=Nat.sub_add_cancel e.pos
def tP (P:aa) (e:P.awF) :
  P.awF ≃ Fin (fO P+1):=by
 let aoU :
   P.awF ≃ Fin (fO P+1):=finCongr (aeC P e).symm
 exact aoU.trans (az.iT (aoU e))
lemma xw (P:aa) (e:P.awF) :tP P e e =
   P1.a5 (fO P):=by simp [tP,az.iT,P1.a5]
def gN (P:aa) (e:P.awF) (aws:List P.gQ) :List (ad (Fin (fO P+1))):=aws.map (ad.mapEquiv (tP P e))
def cZ (P:aa) (e:P.awF) (aws:List P.gQ) :List (ad (Fin (fO P))):=P1.gS (gN P e aws)
lemma pb (P:aa) (e:P.awF) (aws:List P.gQ) (he:e∉aws.map ai) :P1.a5 (fO P) ∉
   (gN P e aws).map ai:=by simp_all [gN,adW,←xw P e]
lemma iU (P:aa) (e:P.awF) (aws:List P.gQ) (he:e∉aws.map ai) :P2.a6 (cZ P e aws) = gN P e aws:=
 az.oK
  (gN P e aws)
  (pb P e aws he)
def aeD (P:aa) (f:P.aV) :P.aV:=⟨P.eG.length - 1,Nat.sub_one_lt_of_lt f.isLt⟩
def ip (P:aa) (f g:P.aV) :P.aV ≃ P.aV:=
 let aoV:=Equiv.swap f ⟨0,av1 f.isLt⟩
 aoV.trans (Equiv.swap (aoV g) (aeD P f))
lemma so (P:aa) (f g:P.aV) (dT:f≠g) :ip P f g f =
   ⟨0,av1 f.isLt⟩:=by
 have:=Fin.val_ne_of_ne dT;rw [ip,Equiv.trans_apply,Equiv.swap_apply_left];refine at7 ?_ ?_
 ·rw [Ne,eq_comm,Equiv.swap_apply_eq_iff,Equiv.swap_apply_right];exact dT.symm
 ·simp [aeD,Fin.ext_iff];omega
@[simp]
lemma arb (P:aa) (f g:P.aV) :ip P f g g=aeD P f:=Equiv.swap_apply_left _ _
def gp (P:aa):ℕ:=P.eG.length - 2
def qp (P:aa) (f g:P.aV) (dT:f≠g) (i:Fin (gp P)) :P.aV:=⟨i.val+1,by have:=Fin.val_ne_of_ne dT; have:=i.2; unfold gp at this; omega⟩
def e6 (P:aa) (f g:P.aV) (dT:f≠g) (i:Fin (gp P)) :P.aV:=
 (ip P f g).symm
  (qp P f g dT i)
def sE (P:aa) (f g:P.aV) (dT:f≠g) :List P.aV:=List.ofFn (e6 P f g dT)
lemma oL (P:aa) (f g:P.aV) (dT:f≠g) (i:Fin (gp P)) :
  e6 P f g dT i≠f:=by intro h;have:=aw9 (ip P f g) h;simp [e6,so P f g dT,qp] at this
lemma qr (P:aa) (f g:P.aV) (dT:f≠g) (i:Fin (gp P)) :
  e6 P f g dT i≠g:=by intro h;have:=aw9 (ip P f g) h;simp [e6,qp,aeD] at this;have:=i.2;unfold gp at this;omega
@[simp]
lemma apm (P:aa) (f g:P.aV) (dT:f≠g) :(sE P f g dT).length =
   gp P:=by simp [sE]
lemma zC (P:aa) (f g q:P.aV) (dT:f≠g) :q=f∨q=g ∨ ∃ i:Fin (gp P),
    q=e6 P f g dT i:=by
 have:=Fin.val_ne_of_ne dT;have:=f.2;have:=g.2;rcases h:ip P f g q with ⟨_ | k,hk⟩
 ·exact .inl ((ip P f g).injective (h.trans (so P f g dT).symm))
 by_cases hb:k+1=P.eG.length - 1
 ·exact .inr (.inl ((ip P f g).injective (h.trans (by simp [aeD,hb]))))
 exact .inr (.inr ⟨⟨k,show k < P.eG.length - 2 by omega⟩,
  (ip P f g).injective (by simp [h,e6,qp])⟩)
lemma acX {α:Type*} {r:α→α→Prop} {a b:α} (h:Relation.ReflTransGen r a b) (eT:a≠b) :
  ∃ x y,r x y∧x≠y:=by
 induction h with
 | refl=>exact (eT rfl).elim
 | @tail b c _ hbc ih=>by_cases hb:b=c<;>[exact ih (hb▸eT); exact ⟨b,c,hbc,hb⟩]
lemma nd
  (P:aa)
  (f g:P.aV) (e:P.awF) (dT:f≠g) :
  P.bl f e+P.bl g e ≤
   P.cI e:=by
 classical
 simpa [dT,cI] using avW (f:=(P.bl · e)) ({f,g}:Finset P.aV).subset_univ
lemma rA
  (P:aa)
  (f g q:P.aV) (e:P.awF)
  (dT:f≠g) (hfq:f≠q) (hgq:g≠q) :
  P.bl f e +
    P.bl g e +
    P.bl q e ≤
   P.cI e:=by
 classical
 simpa [dT,hfq,hgq,add_assoc,cI] using avW (f:=(P.bl · e)) ({f,g,q}:Finset P.aV).subset_univ
lemma acY (P:aa) (awA:P.af) (f g q:P.aV) (e:P.awF) (dT:f≠g) (hfq:f≠q) (hgq:g≠q) (hef:e∈(P.awt f).map ai) (heg:e∈(P.awt g).map ai) :
  e∉(P.awt q).map ai:=fun h↦by
 have:=rA P f g q e dT hfq hgq;have:=afp.2 hef;have:=afp.2 heg;have:=afp.2 h;rcases awA.2.2.2 e with h | h<;>unfold bl at *<;>omega
lemma aeE (P:aa) (yV:P.IsConnected) (anJ:1 < P.eG.length) :
  ∃ f g:P.aV,f≠g∧P.kZ f g:=by
 obtain ⟨x,y,h,eT⟩:=acX (yV.2 ⟨0,by omega⟩ ⟨1,anJ⟩) (by simp)
 exact ⟨x,y,eT,h⟩
lemma rY {α:Type*} {a:α} {aws:List α} (ha:a∈aws) :
  ∃ tail,aws.IsRotated (a::tail):=by obtain ⟨l,r,rfl⟩:=avT.1 ha;exact ⟨r++l,by simpa using aaE (l:=l) (l':=a::r)⟩
lemma rZ {α:Type*} {e:α} {aws:List (ad α)} (he:e∈aws.map ai) :∃ d∈aws,ai d=e:=at2.1 he
structure df
  (P:aa) (f:P.aV) (e:P.awF) where
 hW:P.dd
 ajz:hW.awz=f
 tail:List P.gQ
 a4 :
  (P.b2 hW).IsRotated (.awP e::tail)
structure dv
  (P:aa) (f:P.aV) (e:P.awF) where
 hW:P.dd
 ajz:hW.awz=f
 tail:List P.gQ
 a4 :
  (P.b2 hW).IsRotated (.awQ e::tail)
lemma xM (P:aa) (f:P.aV) (e:P.awF) (he:e∈(P.awt f).map ai) :
  Nonempty (df P f e):=by
 obtain ⟨_ | a,hd,rfl⟩:=at2.1 he
 ·obtain ⟨t,h⟩:=rY hd;exact ⟨⟨⟨f,false⟩,rfl,t,h⟩⟩
 ·obtain ⟨t,h⟩:=rY (a:=.awP a) (aws:=a8 (P.awt f))
   (at2.2 ⟨.awQ a,by simpa using hd,rfl⟩)
  exact ⟨⟨⟨f,true⟩,rfl,t,h⟩⟩
def df.flip {P:aa} {f:P.aV} {e:P.awF} (eJ:df P f e) :
  dv P f e where
 hW:=eJ.hW.flip
 ajz:=eJ.ajz
 tail:=a8 eJ.tail
 a4:=by
  rw [P.ajg]
  exact (nA eJ.a4).trans (by
   simpa [a8,ad.flip] using List.isRotated_concat (.awQ e) (a8 eJ.tail))
lemma df.ri {P:aa} {f:P.aV} {e:P.awF} (eJ:df P f e) :
  e∈(P.awt f).map ai:=by
 obtain ⟨⟨_,_ | _⟩,rfl,_,h⟩:=eJ<;>
  simpa [b2,ew] using
   (h.map ai).mem_iff.2 (by simp [ai])
lemma dv.ri {P:aa} {f:P.aV} {e:P.awF} (eJ:dv P f e) :
  e∈(P.awt f).map ai:=by
 obtain ⟨⟨_,_ | _⟩,rfl,_,h⟩:=eJ<;>
  simpa [b2,ew] using
   (h.map ai).mem_iff.2 (by simp [ai])
lemma df.oU {P:aa} {f g:P.aV} {e:P.awF} (eJ:df P f e) (awA:P.af) (dT:f≠g) (heg:e∈(P.awt g).map ai) :
  e∉eJ.tail.map ai:=by have h:=(eJ.a4.map ai).perm.count_eq e;have:=nd P f g e dT;have:=afp.2 heg;rw [P.ki,eJ.ajz] at h;simp [ai] at h;rw [←atY];rcases awA.2.2.2 e with h | h<;>unfold bl at *<;>omega
lemma dv.oU {P:aa} {f g:P.aV} {e:P.awF} (eJ:dv P f e) (awA:P.af) (dT:f≠g) (heg:e∈(P.awt g).map ai) :
  e∉eJ.tail.map ai:=by have h:=(eJ.a4.map ai).perm.count_eq e;have:=nd P f g e dT;have:=afp.2 heg;rw [P.ki,eJ.ajz] at h;simp [ai] at h;rw [←atY];rcases awA.2.2.2 e with h | h<;>unfold bl at *<;>omega
def o3 {P:aa} {f:P.aV} {e:P.awF} (eJ:df P f e) :List (ad (Fin (fO P))):=cZ P e eJ.tail
def nO {P:aa} {g:P.aV} {e:P.awF} (eJ:dv P g e) :List (ad (Fin (fO P))):=cZ P e eJ.tail
def g5 (P:aa) (e:P.awF) (f g:P.aV) (dT:f≠g) :List (List (ad (Fin (fO P)))):=
 (sE P f g dT).map
  (fun q↦cZ P e (P.awt q))
lemma jE (P:aa) (e:P.awF) (f g:P.aV) (dT:f≠g) :(g5 P e f g dT).length =
   gp P:=by simp [g5]
lemma akf
  (P:aa) (e:P.awF)
  (f g:P.aV) (dT:f≠g)
  (i:Fin (gp P)) :
  (g5 P e f g dT).get
    ⟨i.val,by
     rw [jE];exact i.isLt⟩ =
   cZ P e
    (P.awt (e6 P f g dT i)):=by
 simp [g5,sE,
  e6]
lemma sp (P:aa) (f g:P.aV) (dT:f≠g) :
  gp P+2=P.eG.length:=by have:=Fin.val_ne_of_ne dT;unfold gp;omega
abbrev r0 {P:aa} {f g:P.aV} {e:P.awF} (awS:df P f e) (awR:dv P g e) (dT:f≠g) :aa:=
 iJ.fj.aww
  (o3 awS) (nO awR)
  (g5 P e f g dT)
@[simp]
lemma ahC {P:aa} {f g:P.aV} {e:P.awF} (awS:df P f e) (awR:dv P g e) (dT:f≠g) :(r0 awS awR dT).eG.length =
   P.eG.length:=by rw [P2.ae8];simp [iJ.fj.awv,jE,sp P f g dT]
def vt {P:aa} {f g:P.aV} {e:P.awF} (awS:df P f e) (awR:dv P g e) (dT:f≠g) :P.aV ≃ (r0 awS awR dT).aV:=
 (ip P f g).trans
  (finCongr (ahC awS awR dT).symm)
@[simp]
lemma aie {P:aa} {f g:P.aV} {e:P.awF} (awS:df P f e) (awR:dv P g e) (dT:f≠g) :vt awS awR dT f = iJ.fj.acW (o3 awS) (nO awR) (g5 P e f g dT):=aq8 (aw9 Fin.val (so P f g dT) :)
@[simp]
lemma akg {P:aa} {f g:P.aV} {e:P.awF} (awS:df P f e) (awR:dv P g e) (dT:f≠g) :vt awS awR dT g = iJ.fj.bO (o3 awS) (nO awR)
    (g5 P e f g dT):=by apply aq8;change (ip P f g g).val=(g5 P e f g dT).length+1;have:=sp P f g dT;simp [aeD,jE];omega
@[simp]
lemma vu
  {P:aa} {f g:P.aV} {e:P.awF}
  (awS:df P f e)
  (awR:dv P g e)
  (dT:f≠g)
  (i:Fin (gp P)) :
  vt awS awR dT
    (e6 P f g dT i) =
   iJ.fj.j8
    (o3 awS) (nO awR)
    (g5 P e f g dT)
    ⟨i.val,by
     rw [jE];exact i.isLt⟩:=aq8 (aw9 Fin.val ((ip P f g).apply_symm_apply (qp P f g dT i)) :)
def ma {P:aa} {f g:P.aV} {e:P.awF} (awS:df P f e) (awR:dv P g e) (q:P.aV) :Bool:=
 if q=f then awS.hW.an
 else if q=g then awR.hW.an
 else false
def tQ
  {P:aa} {f g:P.aV} {e:P.awF}
  (awS:df P f e)
  (awR:dv P g e)
  (dT:f≠g)
  (awA:P.af) :
  aK P (r0 awS awR dT):=by
 apply rX
  (aY.ofEquiv (tP P e))
  (vt awS awR dT)
  (ma awS awR)
 intro q;rcases zC P f g q dT with rfl | rfl | ⟨i,rfl⟩
 ·rw [aie,iJ.fj.ahA,
   show ma awS awR q=awS.hW.an by simp [ma],
   show (⟨q,awS.hW.an⟩:P.dd)=awS.hW by cases awS; subst q; rfl]
  change ((P.b2 awS.hW).map (ad.mapEquiv (tP P e))).IsRotated
   (P2.a6 (cZ P e awS.tail)++[.awP (P1.a5 (fO P))])
  rw [iU P e awS.tail (awS.oU awA dT awR.ri),
   ←xw]
  exact (awS.a4.map _).trans .cons_append_singleton
 ·rw [akg,iJ.fj.ajy,
   show ma awS awR q=awR.hW.an by simp [ma,dT.symm],
   show (⟨q,awR.hW.an⟩:P.dd)=awR.hW by cases awR; subst q; rfl]
  change ((P.b2 awR.hW).map (ad.mapEquiv (tP P e))).IsRotated
   ([.awQ (P1.a5 (fO P))]++P2.a6 (cZ P e awR.tail))
  rw [iU P e awR.tail (awR.oU awA dT.symm awS.ri)];simpa [ad.mapEquiv,xw,gN] using awR.a4.map (ad.mapEquiv (tP P e))
 ·rw [vu,iJ.fj.lE,akf,
   show ma awS awR _=false by simp [ma,oL,qr]]
  change ((P.awt (e6 P f g dT i)).map (ad.mapEquiv (tP P e))).IsRotated
   (P2.a6 (cZ P e (P.awt (e6 P f g dT i))))
  rw [iU P e _ (acY P awA f g _ e dT
   (oL P f g dT i).symm (qr P f g dT i).symm
   awS.ri awR.ri)]
  rfl
lemma wV
  {P:aa} {f g:P.aV} {e:P.awF}
  (awS:df P f e)
  (awR:dv P g e)
  (dT:f≠g)
  (aj:P.af) :
  (r0 awS awR dT).af:=by
 classical
 let U:=o3 awS
 let V:=nO awR
 let W:=g5 P e f g dT
 let base:=iJ.fj.awv U V W
 let awq:=iJ.fj.bE U V W
 let iso:=tQ awS awR dT aj
 have acZ (q:(r0 awS awR dT).aV) :
   q=iJ.fj.acW U V W ∨
    (∃ i:Fin W.length,
     q=iJ.fj.j8 U V W i) ∨
    q=iJ.fj.bO U V W:=by
  rcases P2.kO base awq q with ⟨p,rfl⟩ | h
  ·exact p.cases (.inl (aq8 rfl)) fun i↦.inr (.inl ⟨i,aq8 rfl⟩)
  ·exact .inr (.inr h)
 have m1:P2.fv base awq∈(P2.aw8 base awq).awt (P2.bP base awq awq.awz.awz):=
  P2.di base awq▸P2.pw base awq
 have m3:P2.nE base awq∈(P2.aw8 base awq).awt (P2.bO base awq):=
  P2.c4 base awq▸P2.sh base awq
 have n1:P2.fv base awq∉(P2.aw8 base awq).awt (P2.bO base awq):=
  P2.c4 base awq▸P2.oZ base awq
 have n2 (i:Fin W.length):P2.fv base awq∉(r0 awS awR dT).awt
   (iJ.fj.j8 U V W i):=
  iJ.fj.lE U V W i▸P2.lY base awq _
 have n3 (i:Fin W.length):P2.nE base awq∉(r0 awS awR dT).awt
   (iJ.fj.j8 U V W i):=
  iJ.fj.lE U V W i▸P2.mY base awq _
 have H (k:Fin (gp P)) :
   ((P.awt (e6 P f g dT k)).map
    iso.bv.bk).IsRotated
   ((r0 awS awR dT).awt (vt awS awR dT (e6 P f g dT k))):=by
  simpa [iso,tQ,rX,ma,oL,
   qr,b2] using
   iso.a4 (e6 P f g dT k)
 refine ⟨iso.aH.nonempty_congr.mp aj.1,fun q hq↦?_,fun q r vN↦?_,
  fun b↦by simpa [iso.pu] using aj.2.2.2 (iso.bz.symm b)⟩
 ·exact aj.2.1 _ (avi.1 (by simpa [hq] using iso.fV (iso.aH.symm q)))
 rcases acZ q with rfl | ⟨i,rfl⟩ | rfl<;>rcases acZ r with rfl | ⟨j,rfl⟩ | rfl<;>
  [rfl; exact (n2 _ (vN.mem_iff.1 m1)).elim; exact (n1 (vN.mem_iff.1 m1)).elim;
   exact (n2 _ (vN.mem_iff.2 m1)).elim; (obtain ⟨i,hi⟩:=i; obtain ⟨j,hj⟩:=j; have a:=vu awS awR dT ⟨i,by simpa [W,jE] using hi⟩; have b:=vu awS awR dT ⟨j,by simpa [W,jE] using hj⟩; dsimp only at a b; rw [←a,←b] at vN ⊢; have:=((H _).trans (vN.trans (H _).symm)).map iso.bv.symm.bk; rw [aY.ahg,aY.ahg] at this; exact aw9 _ (aj.2.2.1 _ _ this));
   exact (n3 _ (vN.mem_iff.2 m3)).elim; exact (n1 (vN.mem_iff.2 m1)).elim; exact (n3 _ (vN.mem_iff.1 m3)).elim; rfl]
abbrev rj {P:aa} {f g:P.aV} {e:P.awF} (awS:df P f e) (awR:dv P g e) (dT:f≠g) :aa:=
 iJ.fj.gV
  (o3 awS) (nO awR)
  (g5 P e f g dT)
lemma sr {P:aa} {f g:P.aV} {e:P.awF} (awS:df P f e) (awR:dv P g e) (dT:f≠g) (aj:P.af) :(rj awS awR dT).af:=
 iJ.fj.v6
  (o3 awS) (nO awR)
  (g5 P e f g dT)
  (wV awS awR dT aj)
lemma adN {P:aa} {f g:P.aV} {e:P.awF} (awS:df P f e) (awR:dv P g e) (dT:f≠g) (aj:P.af) (jR:P.IsConnected) :(rj awS awR dT).IsConnected:=
 iJ.fj.ahB
  (o3 awS) (nO awR)
  (g5 P e f g dT)
  ((tQ awS awR dT aj).isConnected jR)
lemma aap {P:aa} {f g:P.aV} {e:P.awF} (awS:df P f e) (awR:dv P g e) (dT:f≠g) (aj:P.af) :ak ⟨P,aj⟩ ⟨rj awS awR dT,sr awS awR dT aj⟩:=
 (ak.acS (Q:=⟨_,wV awS awR dT aj⟩) (tQ awS awR dT aj)).trans
  (iJ.fj.adM _ _ _ _)
lemma ac0 {P:aa} {f g:P.aV} {e:P.awF} (awS:df P f e) (awR:dv P g e) (dT:f≠g) :(rj awS awR dT).eG.length =
   P.eG.length - 1:=by have:=sp P f g dT;simp [jE];omega
lemma ag2 (P:aa) (f:P.aV) (e:P.awF) (he:e∈(P.awt f).map ai) :Nonempty (dv P f e):=(xM P f e he).map df.flip
lemma wW (P:aa) (yV:P.IsConnected) (anJ:1 < P.eG.length) :∃ (f g:P.aV) (e:P.awF),f≠g ∧ Nonempty (df P f e) ∧ Nonempty (dv P g e):=
 let ⟨f,g,dT,e,hef,heg⟩:=aeE P yV anJ
 ⟨f,g,e,dT,xM P f e hef,ag2 P g e heg⟩
structure ahD (P:bh) where
 awv:bh
 yV:awv.bR.IsConnected
 yW:awv.bR.eG.length=1
 bu:ak P awv
def aiw
  (P:bh)
  (jR:P.bR.IsConnected) :
  ahD P:=by
 classical
 by_cases auV:P.bR.eG.length=1
 ·exact
   {awv:=P
    yV:=jR
    yW:=auV
    bu:=ak.refl P}
 ·have anJ:1 < P.bR.eG.length:=by
   have:=P.awA.1.some.isLt; omega
  have apX:=
   wW
    P.bR jR anJ
  let f:=Classical.choose apX
  have aoW:=aix apX
  let g:=Classical.choose aoW
  have aoX:=aix aoW
  let e:=Classical.choose aoX
  have akh:=aix aoX
  have dT:f≠g:=akh.1
  let awS:=Classical.choice akh.2.1
  let awR:=Classical.choice akh.2.2
  let awv:bh:=
   ⟨rj awS awR dT,sr awS awR dT P.awA⟩
  have aw6:ahD awv:=
   aiw awv (adN awS awR dT P.awA jR)
  exact
   {awv:=aw6.awv
    yV:=aw6.yV
    yW:=aw6.yW
    bu:=(aap awS awR dT P.awA).trans aw6.bu}
termination_by P.bR.eG.length
decreasing_by
 rw [ac0]
 omega
end aiv
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
open au
namespace q3
def amL (P:aa) (acZ:P.eG.length=1) :P.aV:=⟨0,by omega⟩
abbrev anK (P:aa) (acZ:P.eG.length=1) :aa:=aE.aD (P.awt (amL P acZ))
def ahE
  (P:aa) (acZ:P.eG.length=1) :
  av P (anK P acZ) where
 bv:=aY.refl _
 aH:=by
  change Fin P.eG.length ≃ Fin 1
  exact finCongr acZ
 a4:=by
  intro f
  rw [aY.wd,aE.cT]
  have hf:f=amL P acZ:=by
   apply aq8
   have auW:=f.isLt
   change f.val < P.eG.length at auW
   change f.val=0
   omega
  rw [hf]
def oo {n:ℕ} {awF:Type} [Fintype awF] (b7:List (ad (Fin n))) (aoY:List (ad awF)) (bv:aY (Fin n) awF) (bH :(b7.map bv.bk).IsRotated aoY) :av (aE.aD b7)
   (bI aoY) where
 bv:=
  bv.trans
   (aY.ofEquiv (Fintype.equivFin awF))
 aH:=Equiv.refl _
 a4:=by
  intro f;rw [aE.cT,pS,aY.al4,aY.xa]
  exact bH.map
   (ad.mapEquiv (Fintype.equivFin awF))
def uc {k p n:ℕ} (b7:List (ad (Fin k))) (bv :aY (Fin k) (bV.eA p n)) (bH :(b7.map bv.bk).IsRotated (bV.aT p n)) (awA:(aE.aD b7).af) (awJ:(bV.nk p n).ix) :dj ⟨aE.aD b7,awA⟩:=
 (dj.canonical (bV.nk p n) awJ).cO
  (oo b7 (bV.aT p n) bv bH)
def sL {k p n:ℕ} (b7:List (ad (Fin k))) (bv :aY (Fin k) (bV.ea p n)) (bH :(b7.map bv.bk).IsRotated (bV.aW p n)) (awA:(aE.aD b7).af) (awJ :(bV.ka p n).ix) :dj ⟨aE.aD b7,awA⟩:=
 (dj.canonical (bV.ka p n) awJ).cO
  (oo b7 (bV.aW p n) bv bH)
def os {awF:Type} (a:awF):Bool→List (ad awF)
 | false=>[.awP a,.awQ a]
 | true=>[.awQ a,.awP a]
structure kq {n:ℕ}
  (aws:List (ad (Fin n))) where
 awY:Fin n
 tail:List (ad (Fin n))
 b8:Bool
 bH:aws.IsRotated (os awY b8++tail)
def i9 {n:ℕ} (aws:List (ad (Fin n))):Prop:=IsEmpty (kq aws)
lemma ac1 {n:ℕ} {aws:List (ad (Fin n))} (ass:aws.length < 2) :i9 aws:=⟨fun ⟨_,_,b,r⟩=>by have:=r.perm.length_eq; cases b<;>simp [os] at this<;>omega⟩
lemma kq.oU {n:ℕ} {aws:List (ad (Fin n))} (awU:kq aws) (awA:(aE.aD aws).af) :
  awU.awY∉awU.tail.map ai:=by obtain ⟨a,X,b,r⟩:=awU;intro (h:a∈X.map _);have hc:=(r.map ai).perm.count_eq a;have hm:=awA.2.2.2 a;rw [aE.l9] at hm;have:=afp.mpr h;cases b<;>simp [os,ai] at hc<;>omega
lemma o4 {n:ℕ}
  (a:Fin (n+1))
  (X:List (ad (Fin (n+1))))
  (ha:a∉X.map ai)
  (lD:az.cZ a X=[])
  (awA:(az.nc a X).af) :
  n=0:=by
 have hX:X=[]:=by
  have h:=az.iU a X ha
  rw [lD] at h
  simpa [az.gN] using h.symm
 rcases n with _ | n
 ·rfl
 obtain ⟨b,hb⟩:=exists_ne a
 have h:=awA.2.2.2 b
 rw [aE.l9] at h
 simp [hX,ai,hb.symm] at h
structure agy (P:bh) where
 cb:ℕ
 aws:List (ad (Fin cb))
 awA:(aE.aD aws).af
 awM:i9 aws
 bu :
  ak P ⟨aE.aD aws,awA⟩
inductive jS (P:bh)
 | awO
   (bu :ak P ⟨bM,dk⟩)
 | awM (aw6:agy P)
namespace jS
def vs {P Q:bh}
  (zO:ak P Q) :
  jS Q→jS P
 | .awO hQS=>.awO (zO.trans hQS)
 | .awM aw6=>
   .awM
    {cb:=aw6.cb
     aws:=aw6.aws
     awA:=aw6.awA
     awM:=aw6.awM
     bu:=zO.trans aw6.bu}
def finish {P:bh}
  (amM :
   (aw6:agy P) →
    dj
     ⟨aE.aD aw6.aws,aw6.awA⟩) :
  jS P→dj P
 | .awO arc=>by
   have anL :
     (⟨bM,dk⟩ :
      bh) =
      gH bV.awO trivial:=by apply bh.ext;rfl
   rw [anL] at arc
   exact
    {dM:=.awO
     awJ:=trivial
     bu:=arc}
 | .awM aw6=>(amM aw6).vs aw6.bu
end jS
def tR {n:ℕ} {aws:List (ad (Fin (n+1)))} (awU:kq aws) (ha:awU.awY∉awU.tail.map ai) (lD:az.cZ awU.awY awU.tail=[]) (awA:(aE.aD aws).af) :
  jS ⟨aE.aD aws,awA⟩:=by
 let a:=awU.awY;let X:=awU.tail;cases ae:awU.b8
 ·have dS:aws.IsRotated ([.awP a,.awQ a]++X):=by simpa [a,X,os,ae] using awU.bH
  let je:=aE.bq dS;let rB:(az.nc a X).af:=je.bg awA;have at9:=o4 a X ha lD rB;subst n;let afA:=az.jQ a X ha;let tS:(az.aww (az.cZ a X)).af:=afA.bg rB
  have aox:ak
    ⟨aE.aD aws,awA⟩ ⟨az.nc a X,rB⟩:=ak.cO je
  have aoy:ak
    ⟨az.nc a X,rB⟩
    ⟨az.aww (az.cZ a X),tS⟩:=ak.cO afA
  have ajA:ak
    ⟨aE.aD aws,awA⟩
    ⟨az.aww (az.cZ a X),tS⟩:=aox.trans aoy
  have anM:az.aww (az.cZ a X) =
    az.aww ([]:List (ad (Fin 0))):=aw9 az.aww lD
  let ac2 :
    (az.aww ([]:List (ad (Fin 0)))).af:=anM▸tS
  have anL :
    (⟨az.aww (az.cZ a X),tS⟩ :bh) =
     ⟨az.aww ([]:List (ad (Fin 0))),ac2⟩:=bh.ext anM
  rw [anL] at ajA
  exact .awO
   (ajA.trans (az.uw ac2))
 ·have dS:aws.IsRotated ([.awQ a,.awP a]++X):=by simpa [a,X,os,ae] using awU.bH
  let je:=aE.bq dS;let agc:(az.mT a X).af:=je.bg awA;let ard:=az.ke a X ha;let rB:(az.nc a X).af:=ard.bg agc;have at9:=o4 a X ha lD rB;subst n;let afA:=az.jQ a X ha;let tS:(az.aww (az.cZ a X)).af:=afA.bg rB
  have aox:ak
    ⟨aE.aD aws,awA⟩
    ⟨az.mT a X,agc⟩:=ak.cO je
  have aup:ak
    ⟨az.mT a X,agc⟩
    ⟨az.nc a X,rB⟩:=ak.cO ard
  have aoy:ak
    ⟨az.nc a X,rB⟩
    ⟨az.aww (az.cZ a X),tS⟩:=ak.cO afA
  have ajA:ak
    ⟨aE.aD aws,awA⟩
    ⟨az.aww (az.cZ a X),tS⟩:=aox.trans (aup.trans aoy)
  have anM:az.aww (az.cZ a X) =
    az.aww ([]:List (ad (Fin 0))):=aw9 az.aww lD
  let ac2 :
    (az.aww ([]:List (ad (Fin 0)))).af:=anM▸tS
  have anL :
    (⟨az.aww (az.cZ a X),tS⟩ :bh) =
     ⟨az.aww ([]:List (ad (Fin 0))),ac2⟩:=bh.ext anM
  rw [anL] at ajA
  exact .awO
   (ajA.trans (az.uw ac2))
lemma uP {n:ℕ} {aws:List (ad (Fin (n+1)))} (awU:kq aws) (ha:awU.awY∉awU.tail.map ai) (lD:az.cZ awU.awY awU.tail≠[]) (awA:(aE.aD aws).af) :∃ aki :(az.awv (az.cZ awU.awY awU.tail)).af,ak ⟨aE.aD aws,awA⟩
    ⟨az.awv (az.cZ awU.awY awU.tail),aki⟩:=by obtain ⟨a,X,_ | _,r⟩:=awU;exacts [⟨_,az.rh _ a X r ha lD awA⟩,⟨_,az.nN _ a X r ha lD awA⟩]
noncomputable def aaT (ss:ℕ) {n:ℕ}
  (aws:List (ad (Fin n)))
  (awA:(aE.aD aws).af) :
  aws.length ≤ ss →
   jS ⟨aE.aD aws,awA⟩:=by
 classical
 intro anC
 by_cases ajB:Nonempty (kq aws)
 ·let awU:=Classical.choice ajB
  cases n with
  | zero=>
    exact Fin.elim0 awU.awY
  | succ n=>
    let a:Fin (n + 1):=awU.awY
    let X:List (ad (Fin (n + 1))):=awU.tail
    have ha:a ∉ X.map ai:=
     awU.oU awA
    let lower:=az.cZ a X
    have aua:lower.length = X.length:=by
     have pD:=
      aw9 List.length
       (az.iU a X ha)
     simpa [lower,P2.a6,
      az.gN] using pD
    have aum :
      aws.length = 2 + X.length:=by
     have pD:=awU.bH.perm.length_eq
     cases ae:awU.b8
     ·have amN :
        aws.length = X.length + 1 + 1:=by
       simpa [a,X,os,ae] using pD
      omega
     ·have amN :
        aws.length = X.length + 1 + 1:=by
       simpa [a,X,os,ae] using pD
      omega
    have atO:lower.length < aws.length:=by
     omega
    have tk:0 < ss:=by
     omega
    have aqL:lower.length ≤ ss - 1:=by
     omega
    by_cases lD:lower = []
    ·exact tR awU ha lD awA
    ·let amu:=
      uP awU ha lD awA
     let aki:=Classical.choose amu
     have ait:=aix amu
     exact (aaT (ss - 1) lower aki aqL).vs ait
 ·exact .awM
   {cb:=n
    aws:=aws
    awA:=awA
    awM:=⟨fun awU ↦ ajB ⟨awU⟩⟩
    bu:=ak.refl _}
termination_by ss
decreasing_by
 all_goals
  apply awo
  ·exact tk
  ·omega
def alC {n:ℕ} (aws:List (ad (Fin n))) (awA:(aE.aD aws).af) :jS ⟨aE.aD aws,awA⟩:=aaT aws.length aws awA (le_refl _)
def anN (P:bh) (jR:P.bR.IsConnected) :
  jS P:=by
 let aD:=aiv.aiw P jR
 let aws:=
  aD.awv.bR.awt
   (amL aD.awv.bR aD.yW)
 let iso:=
  ahE
   aD.awv.bR aD.yW
 let aoZ:(aE.aD aws).af:=iso.bg aD.awv.awA
 have atz :
   ak P
    ⟨aE.aD aws,aoZ⟩:=
  aD.bu.trans
   (ak.cO iso)
 exact (alC aws aoZ).vs atz
structure abS where
 normalize :
  {n:ℕ} →
   (aws:List (ad (Fin n))) →
   (awA:(aE.aD aws).af) →
   i9 aws →
   dj ⟨aE.aD aws,awA⟩
def alD (normalizer:abS) (P:bh) (jR:P.bR.IsConnected) :dj P:=
 (anN P jR).finish fun aw6 ↦
  normalizer.normalize
   aw6.aws aw6.awA aw6.awM
namespace Pairing
def aL {α:Type*} (a:α):Bool→ad α
 | false=>.awP a
 | true=>.awQ a
def ahF {α:Type*}:ad α→Bool
 | .awP _=>false
 | .awQ _=>true
def fz {α β:Type*} (bz:α ≃ β) (reverse:α→Bool) :
  aY α β where
 bz:=bz
 reverse:=reverse
@[simp]
lemma apn {α β:Type*} (bz:α ≃ β) (reverse:α→Bool) :(fz bz reverse).bz = bz:=rfl
@[simp]
lemma apY {α β:Type*} (bz:α ≃ β) (reverse:α→Bool) (a:α) :(fz bz reverse).reverse a = reverse a:=rfl
@[simp]
lemma ati {α:Type*} (a:α) (aw0:Bool) :
  ai (aL a aw0)=a:=by cases aw0<;>rfl
@[simp]
lemma atA {α:Type*} (a:α) :ai (.awP a)=a:=rfl
@[simp]
lemma atB {α:Type*} (a:α) :ai (.awQ a)=a:=rfl
@[simp]
lemma aeF {α:Type*} (d:ad α) :
  aL (ai d) (ahF d)=d:=by cases d<;>rfl
@[simp]
lemma amf {α β:Type*} (bz:α ≃ β) (reverse:α→Bool) (a:α) :(fz bz reverse).bk (aL a (reverse a)) =
   .awP (bz a):=by
 cases lh:reverse a<;>
  simp [fz,aY.bk,aL,lh]
@[simp]
lemma ak2 {α β:Type*} (bz:α ≃ β) (reverse:α→Bool) (a:α) :(fz bz reverse).bk (aL a (!(reverse a))) =
   .awQ (bz a):=by
 cases lh:reverse a<;>
  simp [fz,aY.bk,aL,lh]
def eH {α:Type*} (awD awZ:α) (aq ay:Bool) :List (ad α):=[aL awD aq,aL awZ ay,aL awD (!aq)]
lemma acm {α β:Type*} (bz:α ≃ β) (reverse:α→Bool) (awD awZ:α) (aq ay:Bool) (asZ:reverse awD=aq) (avn:reverse awZ=ay) :(eH awD awZ aq ay).map (fz bz reverse).bk = [.awP (bz awD),.awP (bz awZ),
    .awQ (bz awD)]:=by subst_vars;simp [eH]
lemma agd (P:aa) (a:P.awF) (aeX:(P1.awH P a).af) :
  P.af:=by
 refine ⟨(P1.aH P a).nonempty_congr.mpr aeX.1,fun f h=>aeX.2.1 (P1.aH P a f) ?_,fun f g h=>(P1.aH P a).injective (aeX.2.2.1 _ _ ?_),fun e=>P1.nr P a e▸aeX.2.2.2 e.castSucc⟩
 ·rw [P1.gW,h]; rfl
 ·rw [P1.gW,P1.gW]; exact (P1.yp a _ _).mpr h
lemma jx {n:ℕ} (aws:List (ad (Fin n))) (a:Fin n) :(aws.map ai).count a =
   aws.count (.awP a)+aws.count (.awQ a):=by
 induction aws with
 | nil=>simp
 | cons d w ih=>cases d<;>simp [aoP,ih,ai]<;>split_ifs<;>omega
inductive amv {n:ℕ}
  (aws:List (ad (Fin n))) (a:Fin n)
 | awt
   (total:(aws.map ai).count a=1)
 | amO
   (positive:aws.count (.awP a)=2)
   (aw0:aws.count (.awQ a)=0)
 | amP
   (positive:aws.count (.awP a)=0)
   (aw0:aws.count (.awQ a)=2)
 | awK
   (positive:aws.count (.awP a)=1)
   (aw0:aws.count (.awQ a)=1)
def k9 {n:ℕ} (aws:List (ad (Fin n))):Prop:=
 ∀ a,a∈aws.map ai →
  (aws.map ai).count a=1 ∨
   (aws.map ai).count a=2
inductive jG {n:ℕ} :
  List (ad (Fin n)) →
   List (ad (Fin n))→Type
 | done {aws:List (ad (Fin n))}
   (awM:i9 aws) :
   jG aws aws
 | cancel {aws awv:List (ad (Fin n))}
   (awU:kq aws)
   (tail:jG awU.tail awv) :
   jG aws awv
structure vv {n:ℕ}
  (b7:List (ad (Fin n))) where
 ud:List (ad (Fin n))
 trace :
  jG b7 ud
 nP:k9 ud
 awM:i9 ud
 atj :
  ∀ e,e∈ud.map ai →
   (b7.map ai).count e =
    (ud.map ai).count e
 length_le:ud.length≤b7.length
namespace jG
end jG
namespace vv
end vv
lemma rk {n:ℕ} (aws:List (ad (Fin n))) (a:Fin n) (afX :(aws.map ai).count a=1 ∨ (aws.map ai).count a=2) :
  Nonempty (amv aws a):=by
 rcases afX with h | h
 ·exact ⟨.awt h⟩
 rw [jx] at h;by_cases hp:aws.count (.awP a)=2
 ·exact ⟨.amO hp (by omega)⟩
 by_cases hn:aws.count (.awQ a)=2;exacts [⟨.amP (by omega) hn⟩,⟨.awK (by omega) (by omega)⟩]
lemma jT {n:ℕ} (aws:List (ad (Fin n))) (a:Fin n) (alE:(aws.map ai).count a=1) :∃ (aw0:Bool) (awS awR:List (ad (Fin n))),aws=awS++aL a aw0::awR ∧ a∉awS.map ai ∧
    a∉awR.map ai:=by
 obtain ⟨d,hd,rfl⟩:=aiv.rZ (afp.mp (by omega:0 < (aws.map ai).count a))
 obtain ⟨l,r,rfl⟩:=avT.mp hd;refine ⟨ahF d,l,r,by simp,?_⟩
 simp at alE;exact ⟨atY.mp (by omega),atY.mp (by omega)⟩
structure akj {n:ℕ}
  (aws:List (ad (Fin n))) (a:Fin n) where
 cE:Bool
 cn:Bool
 hJ:List (ad (Fin n))
 remainder:List (ad (Fin n))
 bH :
  aws.IsRotated
   (aL a cE::hJ ++ aL a cn::remainder)
 kS:a∉hJ.map ai
 gf:a∉remainder.map ai
lemma j5 {n:ℕ} (aws:List (ad (Fin n))) (a:Fin n) (alE:(aws.map ai).count a=2) :
  Nonempty (akj aws a):=by
 obtain ⟨d,hd,rfl⟩:=aiv.rZ (afp.mp (by omega:0 < (aws.map ai).count a))
 obtain ⟨l,r,rfl⟩:=avT.mp hd;obtain ⟨s,b,m,h,hb,hm⟩:=jT (r++l) (ai d) (by simp at alE ⊢; omega);exact ⟨⟨ahF d,s,b,m,by simpa [←h] using aaE (l:=l) (l':=d::r),hb,hm⟩⟩
structure dC {n:ℕ}
  (aws:List (ad (Fin n))) (a:Fin n) where
 aw0:Bool
 hJ:List (ad (Fin n))
 remainder:List (ad (Fin n))
 bH :
  aws.IsRotated
   (aL a aw0::hJ ++ aL a aw0::remainder)
 kS:a∉hJ.map ai
 gf:a∉remainder.map ai
structure pZ {n:ℕ}
  (aws:List (ad (Fin n))) (a:Fin n) where
 hJ:List (ad (Fin n))
 remainder:List (ad (Fin n))
 bH :
  aws.IsRotated
   (.awP a::hJ++.awQ a::remainder)
 kS:a∉hJ.map ai
 gf:a∉remainder.map ai
structure iq {n:ℕ}
  (aws:List (ad (Fin n))) (a:Fin n) where
 cE:Bool
 hJ:List (ad (Fin n))
 remainder:List (ad (Fin n))
 bH :
  aws.IsRotated
   (aL a cE::hJ ++ aL a (!cE)::remainder)
 kS:a∉hJ.map ai
 gf:a∉remainder.map ai
def pZ.auq {n:ℕ} {aws:List (ad (Fin n))} {a:Fin n} (awX:pZ aws a) :
  iq aws a where
 cE:=false
 hJ:=awX.hJ
 remainder:=awX.remainder
 bH:=by simpa [aL] using awX.bH
 kS:=awX.kS
 gf:=awX.gf
lemma iq.aoz {n:ℕ} {aws:List (ad (Fin n))} {a:Fin n} (awX:iq aws a) (awM:i9 aws) :
  awX.hJ≠[]:=by obtain ⟨c,b,m,r,-,-⟩:=awX;rintro (rfl:b=[]);exact awM.1 ⟨a,m,c,by cases c<;>simpa [os,aL] using r⟩
structure d5 {n:ℕ}
  (aws:List (ad (Fin n))) (a b:Fin n) where
 dQ:Bool
 r8:List (ad (Fin n))
 lF:List (ad (Fin n))
 g6:List (ad (Fin n))
 remainder:List (ad (Fin n))
 bH :
  aws.IsRotated
   (.awP a::r8 ++ aL b dQ::lF ++ .awQ a::g6 ++ aL b (!dQ)::remainder)
 ajC:a≠b
 agz:a∉r8.map ai
 ac3:a∉lF.map ai
 yX:a∉g6.map ai
 ad9:a∉remainder.map ai
 aaq:b∉r8.map ai
 wv:b∉lF.map ai
 su:b∉g6.map ai
 xx:b∉remainder.map ai
lemma x6 {n:ℕ} (aws:List (ad (Fin n))) (a:Fin n) (abT:aws.count (.awP a)=2) (lh:aws.count (.awQ a)=0) :
  Nonempty (dC aws a):=by obtain ⟨⟨c,d,b,m,r,hb,hm⟩⟩:=j5 aws a (by rw [jx]; omega);have h:=r.perm.count_eq (.awQ a);cases c<;>cases d<;>simp [aL,lh] at h;exact ⟨⟨false,b,m,r,hb,hm⟩⟩
lemma x7 {n:ℕ} (aws:List (ad (Fin n))) (a:Fin n) (abT:aws.count (.awP a)=0) (lh:aws.count (.awQ a)=2) :
  Nonempty (dC aws a):=by obtain ⟨⟨c,d,b,m,r,hb,hm⟩⟩:=j5 aws a (by rw [jx]; omega);have h:=r.perm.count_eq (.awP a);cases c<;>cases d<;>simp [aL,abT] at h;exact ⟨⟨true,b,m,r,hb,hm⟩⟩
lemma adO {n:ℕ} (aws:List (ad (Fin n))) (a:Fin n) (abT:aws.count (.awP a)=1) (lh:aws.count (.awQ a)=1) :
  Nonempty (pZ aws a):=by obtain ⟨⟨c,d,b,m,r,hb,hm⟩⟩:=j5 aws a (by rw [jx]; omega);have h1:=r.perm.count_eq (.awP a);have h2:=r.perm.count_eq (.awQ a);cases c<;>cases d<;>simp [aL,abT,lh] at h1 h2;exacts [⟨⟨b,m,r,hb,hm⟩⟩,⟨⟨m,b,r.trans (aaE (l:=.awQ a::b) (l':=.awP a::m)),hm,hb⟩⟩]
structure gg {n:ℕ}
  (aws:List (ad (Fin n))) (a:Fin n) where
 aw0:Bool
 remainder:List (ad (Fin n))
 bH:aws.IsRotated (aL a aw0::remainder)
 gf:a∉remainder.map ai
inductive aZ {n:ℕ}
  (aws:List (ad (Fin n)))
 | awt (a:Fin n) (awX:gg aws a)
 | bG (a:Fin n) (awX:dC aws a)
 | awI (a b:Fin n) (awX:d5 aws a b)
namespace aZ
def dr {n:ℕ} {aws:List (ad (Fin n))} :aZ aws → List (ad (Fin n))
 | .awt _ awX=>awX.remainder
 | .bG _ awX=>a8 awX.remainder++awX.hJ
 | .awI _ _ awX=>awX.remainder++awX.g6 ++ awX.lF++awX.r8
lemma ai0 {n:ℕ} {aws:List (ad (Fin n))} (feature:aZ aws) :
  feature.dr.length < aws.length:=by cases feature<;>rename_i f<;>have:=f.bH.perm.length_eq<;>simp [dr] at this ⊢<;>omega
lemma ag3 {n:ℕ} {aws:List (ad (Fin n))} (feature:aZ aws) (e:Fin n) (he:e∈feature.dr.map ai) :(aws.map ai).count e =
   (feature.dr.map ai).count e:=by
 rcases feature with ⟨a,⟨_,m,r,h1⟩⟩ | ⟨a,⟨_,b,m,r,h1,h2⟩⟩ | ⟨a,c,⟨_,x,y,z,w,r,_,h1,h2,h3,h4,h5,h6,h7,h8⟩⟩<;>
 have:=(r.map ai).perm.count_eq e<;>
 simp [dr,ew,aoP] at he this ⊢<;>grind
lemma ac4 {n:ℕ} {aws:List (ad (Fin n))} (feature:aZ aws) (e:Fin n) (he:e∈feature.dr.map ai) :e∈aws.map ai:=afp.mp (feature.ag3 e he▸afp.mpr he)
end aZ
def az.hY {n:ℕ}
  (a e:Fin (n+1)) (eT:e≠a):Fin n:=
 (az.iT a e).castPred (by
  intro aur;apply eT;apply (az.iT a).injective;rw [aur];simp [az.iT])
@[simp]
lemma az.afB {n:ℕ} (a e:Fin (n+1)) (eT:e≠a) :(az.hY a e eT).castSucc =
   az.iT a e:=by simp [az.hY]
def az.jX {n:ℕ} (a:Fin (n+1)) (e:Fin n):Fin (n+1):=(az.iT a).symm e.castSucc
@[simp]
lemma az.qM {n:ℕ} (a e:Fin (n+1)) (eT:e≠a) :az.jX a (az.hY a e eT) = e:=(az.iT a).injective (by simp [az.jX])
@[simp]
def az.afC {n:ℕ} (a:Fin (n+1)) (d:ad (Fin (n+1))) (eT:ai d≠a):ad (Fin n):=
 match d with
 | .awP e=>.awP (az.hY a e eT)
 | .awQ e=>.awQ (az.hY a e eT)
lemma az.sv {n:ℕ} (a:Fin (n+1)) (d:ad (Fin (n+1))) (eT:ai d≠a) :az.jX a (ai (az.afC a d eT)) =
   ai d:=by cases d<;>exact az.qM _ _ eT
@[simp]
lemma az.aby {n:ℕ} (a:Fin (n+1)) (d:ad (Fin (n+1))) (eT:ai d≠a) :P1.k6 (ad.mapEquiv (az.iT a) d) =
   some (az.afC a d eT):=by cases d<;>rename_i e<;>simp only [ad.apI,ad.apJ,←az.afB a e eT,P1.agH,P1.agI,az.afC]
def az.mH {n:ℕ}
  (a:Fin (n+1)) :
  (aws:List (ad (Fin (n+1)))) →
   a∉aws.map ai →
   List (ad (Fin n))
 | [],_=>[]
 | d::aws,ha=>
   az.afC a d (by
    intro iK;apply ha;simp [iK]) ::
    az.mH a aws (by
     intro apG;apply ha;simp [apG])
lemma az.lG {n:ℕ} (a:Fin (n+1)) (aws:List (ad (Fin (n+1)))) (ha:a∉aws.map ai) :az.mH a aws ha =
   az.cZ a aws:=by
 induction aws with
 | nil=>rfl
 | cons d w ih=>simp only [az.mH,az.cZ,az.gN,asm,P1.gS,List.filterMap_cons,az.aby a d (fun h=>ha (by simp [h])),ih]
lemma az.age {n:ℕ} (a:Fin (n+1)) (aws:List (ad (Fin (n+1)))) (ha:a∉aws.map ai) (eT:aws≠[]) :
  az.cZ a aws≠[]:=by intro h;have:=az.iU a aws ha;rw [h] at this;exact eT (by simpa [az.gN] using this.symm)
lemma az.ai1 {n:ℕ} (a:Fin (n+1)) (aws:List (ad (Fin (n+1)))) (ha:a∉aws.map ai) :((az.cZ a aws).map ai).map (az.jX a) =
   aws.map ai:=by
 rw [←az.lG a aws ha];induction aws with
 | nil=>rfl
 | cons d w ih=>simp only [az.mH,asm,az.sv,ih]
inductive bp (n:ℕ)
 | awt (a:Fin n) (aw0:Bool)
 | bG (a:Fin n) (aw0:Bool)
 | awI (a b:Fin n)
namespace bp
def edges {n:ℕ}:bp n→List (Fin n)
 | .awt a _=>[a]
 | .bG a _=>[a]
 | .awI a b=>[a,b]
def aws {n:ℕ}:bp n → List (ad (Fin n))
 | .awt a aw0=>[aL a aw0]
 | .bG a aw0=>[aL a aw0,aL a aw0]
 | .awI a b=>[.awP a,.awP b,.awQ a,.awQ b]
def inverse {n:ℕ}:bp n→bp n
 | .awt a aw0=>.awt a (!aw0)
 | .bG a aw0=>.bG a (!aw0)
 | .awI a b=>.awI b a
def mapEquiv {n m:ℕ} (e:Fin n ≃ Fin m) :bp n→bp m
 | .awt a aw0=>.awt (e a) aw0
 | .bG a aw0=>.bG (e a) aw0
 | .awI a b=>.awI (e a) (e b)
def dX {n:ℕ} (a:Fin (n+1))
  (awW:bp (n+1))
  (ha:a∉awW.edges):bp n:=
 match awW with
 | .awt e aw0=>
   .awt
    (az.hY a e (by
     intro hea;subst e;exact ha (by simp [edges])))
    aw0
 | .bG e aw0=>
   .bG
    (az.hY a e (by
     intro hea;subst e;exact ha (by simp [edges])))
    aw0
 | .awI e f=>
   .awI
    (az.hY a e (by
     intro hea;subst e;exact ha (by simp [edges])))
    (az.hY a f (by
     intro hfa;subst f;exact ha (by simp [edges])))
@[simp]
lemma ahG {n:ℕ} (awW:bp n) :
  awW.inverse.aws=a8 awW.aws:=by rcases awW with ⟨_,_ | _⟩ | ⟨_,_ | _⟩ | _<;>rfl
@[simp]
lemma inverse_inverse {n:ℕ} (awW:bp n) :
  awW.inverse.inverse=awW:=by rcases awW with ⟨_,_ | _⟩ | ⟨_,_ | _⟩ | _<;>rfl
@[simp]
lemma apo {n:ℕ} (awW:bp n) :
  awW.inverse.edges=awW.edges.reverse:=by cases awW<;>rfl
@[simp]
lemma akJ {n m:ℕ} (e:Fin n ≃ Fin m) (awW:bp n) :(awW.mapEquiv e).aws =
   awW.aws.map (ad.mapEquiv e):=by rcases awW with ⟨_,_ | _⟩ | ⟨_,_ | _⟩ | _<;>rfl
@[simp]
lemma aoA {n m:ℕ} (e:Fin n ≃ Fin m) (awW:bp n) :
  (awW.mapEquiv e).edges=awW.edges.map e:=by cases awW<;>rfl
@[simp]
lemma kE {n:ℕ} (awW:bp n) (a:Fin n) :
  a∈awW.aws.map ai↔a∈awW.edges:=by cases awW<;>simp [aws,edges]; tauto
@[simp]
lemma ahH {n m:ℕ} (e:Fin n ≃ Fin m) (awW:bp n) :(awW.mapEquiv e).inverse =
   awW.inverse.mapEquiv e:=by cases awW<;>rfl
lemma aeG {n:ℕ} {awF:Type*} (bz:Fin n ≃ awF) (reverse:Fin n→Bool) (a:Fin n) (aw0:Bool) (ae:reverse a=aw0) :((bG a aw0).aws.map (fz bz reverse).bk) =
   [.awP (bz a),.awP (bz a)]:=by subst aw0;simp [aws]
lemma agf {n:ℕ} {awF:Type*} (bz:Fin n ≃ awF) (reverse:Fin n→Bool) (a b:Fin n) (ha:reverse a=false) (hb:reverse b=false) :((awI a b).aws.map (fz bz reverse).bk) = [.awP (bz a),.awP (bz b),
    .awQ (bz a),.awQ (bz b)]:=by simp [aws,fz,aY.bk,ha,hb]
lemma qs {n:ℕ} (a:Fin (n+1)) (awW:bp (n+1)) (ha:a∉awW.edges) :(awW.dX a ha).aws =
   az.cZ a awW.aws:=by
 rw [←az.lG a _ (by simpa using ha)]
 rcases awW with ⟨_,_ | _⟩ | ⟨_,_ | _⟩ | _<;>simp [dX,aws,az.mH,aL]
lemma mn {n:ℕ} (a:Fin (n+1)) (awW:bp (n+1)) (ha:a∉awW.edges) :(awW.dX a ha).edges.map (az.jX a) =
   awW.edges:=by
 cases awW<;>
  simp [dX,edges]
def a2 {n:ℕ} (awx:List (bp n)) :List (ad (Fin n)):=(awx.map aws).flatten
def dR {n:ℕ} (awx:List (bp n)) :List (bp n):=(awx.map inverse).reverse
@[simp]
lemma ahI {n:ℕ} :a2 ([]:List (bp n))=[]:=rfl
@[simp]
lemma uY {n:ℕ} (awW:bp n) (awx:List (bp n)) :a2 (awW::awx) =
   awW.aws++a2 awx:=by simp [a2]
@[simp]
lemma aea {n:ℕ} (awS awR:List (bp n)) :a2 (awS++awR) =
   a2 awS++a2 awR:=by simp [a2]
@[simp]
lemma aeH {n:ℕ} (awx:List (bp n)) :a2 (dR awx) =
   a8 (a2 awx):=by induction awx<;>simp_all [dR,a8]
end bp
inductive ah (n:ℕ)
 | bG (a:Fin n) (aw0:Bool)
 | awI (a b:Fin n)
 | awt (awD awZ:Fin n)
   (aq ay:Bool)
namespace ah
def aws {n:ℕ}:ah n → List (ad (Fin n))
 | .bG a aw0=>[aL a aw0,aL a aw0]
 | .awI a b=>[.awP a,.awP b,.awQ a,.awQ b]
 | .awt awD awZ aq ay=>eH awD awZ aq ay
def edges {n:ℕ}:ah n→List (Fin n)
 | .bG a _=>[a]
 | .awI a b=>[a,b]
 | .awt awD awZ _ _=>[awD,awZ,awD]
def names {n:ℕ}:ah n→List (Fin n)
 | .bG a _=>[a]
 | .awI a b=>[a,b]
 | .awt awD awZ _ _=>[awD,awZ]
def inverse {n:ℕ}:ah n→ah n
 | .bG a aw0=>.bG a (!aw0)
 | .awI a b=>.awI b a
 | .awt awD awZ aq ay=>.awt awD awZ aq (!ay)
def mapEquiv {n m:ℕ} (e:Fin n ≃ Fin m) :ah n→ah m
 | .bG a aw0=>.bG (e a) aw0
 | .awI a b=>.awI (e a) (e b)
 | .awt awD awZ aq ay=>.awt (e awD) (e awZ) aq ay
def dX {n:ℕ} (a:Fin (n+1))
  (awW:ah (n+1))
  (ha:a∉awW.edges):ah n:=
 match awW with
 | .bG e aw0=>
   .bG
    (az.hY a e (by
     intro hea;subst e;exact ha (by simp [edges])))
    aw0
 | .awI e f=>
   .awI
    (az.hY a e (by
     intro hea;subst e;exact ha (by simp [edges])))
    (az.hY a f (by
     intro hfa;subst f;exact ha (by simp [edges])))
 | .awt awD awZ aq ay=>
   .awt
    (az.hY a awD (by
     intro hca;subst awD;exact ha (by simp [edges])))
    (az.hY a awZ (by
     intro hha;subst awZ;exact ha (by simp [edges])))
    aq ay
@[simp]
lemma ahG {n:ℕ} (awW:ah n) :
  awW.inverse.aws=a8 awW.aws:=by rcases awW with ⟨_,_ | _⟩ | _ | ⟨_,_,_ | _,_ | _⟩<;>rfl
@[simp]
lemma inverse_inverse {n:ℕ} (awW:ah n) :
  awW.inverse.inverse=awW:=by rcases awW with ⟨_,_ | _⟩ | _ | ⟨_,_,_ | _,_ | _⟩<;>rfl
@[simp]
lemma apo {n:ℕ} (awW:ah n) :
  awW.inverse.edges=awW.edges.reverse:=by cases awW<;>rfl
lemma alF {n:ℕ} (awW:ah n) :
  awW.inverse.names.Perm awW.names:=by rcases awW with _ | ⟨a,b⟩ | _;exacts [.refl _,.swap a b [],.refl _]
@[simp]
lemma akJ {n m:ℕ} (e:Fin n ≃ Fin m) (awW:ah n) :(awW.mapEquiv e).aws =
   awW.aws.map (ad.mapEquiv e):=by rcases awW with ⟨_,_ | _⟩ | _ | ⟨_,_,_ | _,_ | _⟩<;>rfl
@[simp]
lemma aoA {n m:ℕ} (e:Fin n ≃ Fin m) (awW:ah n) :
  (awW.mapEquiv e).edges=awW.edges.map e:=by cases awW<;>rfl
@[simp]
lemma ahH {n m:ℕ} (e:Fin n ≃ Fin m) (awW:ah n) :(awW.mapEquiv e).inverse =
   awW.inverse.mapEquiv e:=by cases awW<;>rfl
@[simp]
lemma kE {n:ℕ} (awW:ah n) (a:Fin n) :
  a∈awW.aws.map ai↔a∈awW.edges:=by cases awW<;>simp [aws,edges,eH]; tauto
@[simp]
lemma aif {n:ℕ} (awW:ah n) (a:Fin n) :
  a∈awW.names↔a∈awW.edges:=by cases awW<;>simp [names,edges] ; tauto
lemma qs {n:ℕ} (a:Fin (n+1)) (awW:ah (n+1)) (ha:a∉awW.edges) :(awW.dX a ha).aws =
   az.cZ a awW.aws:=by
 rw [←az.lG a _ (by simpa using ha)]
 rcases awW with ⟨_,_ | _⟩ | _ | ⟨_,_,_ | _,_ | _⟩<;>simp [dX,aws,eH,az.mH,aL]
lemma mn {n:ℕ} (a:Fin (n+1)) (awW:ah (n+1)) (ha:a∉awW.edges) :(awW.dX a ha).edges.map (az.jX a) =
   awW.edges:=by
 cases awW<;>
  simp [dX,edges]
lemma zD {n:ℕ} (a:Fin (n+1)) (awW:ah (n+1)) (ha:a∉awW.edges) :(awW.dX a ha).names.map (az.jX a) =
   awW.names:=by
 cases awW<;>
  simp [dX,names]
def a2 {n:ℕ} (awx:List (ah n)) :List (ad (Fin n)):=(awx.map aws).flatten
@[simp]
lemma ahI {n:ℕ} :a2 ([]:List (ah n))=[]:=rfl
@[simp]
lemma uY {n:ℕ} (awW:ah n) (awx:List (ah n)) :a2 (awW::awx) =
   awW.aws++a2 awx:=by simp [a2]
@[simp]
lemma aea {n:ℕ} (awS awR:List (ah n)) :a2 (awS++awR) =
   a2 awS++a2 awR:=by simp [a2]
def cp {n:ℕ} (awx:List (ah n)) :List (Fin n):=(awx.map names).flatten
@[simp]
lemma asL {n:ℕ} :cp ([]:List (ah n))=[]:=rfl
@[simp]
lemma yY {n:ℕ} (awW:ah n) (awx:List (ah n)) :cp (awW::awx) =
   awW.names++cp awx:=by simp [cp]
def de {n:ℕ} :List (ah n)→ℕ
 | []=>0
 | .bG _ _::awx=>1+de awx
 | _::awx=>de awx
def eu {n:ℕ} :List (ah n)→ℕ
 | []=>0
 | .awI _ _::awx=>1+eu awx
 | _::awx=>eu awx
def ee {n:ℕ} :List (ah n)→ℕ
 | []=>0
 | .awt _ _ _ _::awx=>1+ee awx
 | _::awx=>ee awx
def dM {n:ℕ} (awx:List (ah n)):bV:=
 if de awx=0 then
  .nk (eu awx) (ee awx)
 else
  .ka
   (de awx+2*eu awx)
   (ee awx)
lemma ak3 {n:ℕ} (awx:List (ah n)) :ee awx+de awx + eu awx =
   awx.length:=by
 induction awx with
 | nil=>rfl
 | cons b _ ih=>cases b<;>simp [ee,de,eu]<;>omega
lemma x8 {n:ℕ} (awx:List (ah n)) (eT:awx≠[]) :
  (dM awx).ix:=by have:=ak3 awx;have:=avd.mpr eT;unfold dM;split_ifs<;>simp [bV.ix]<;>omega
end ah
lemma rot {n:ℕ} {s t:List (ad (Fin n))} {v w} (h:s.IsRotated t) :ak ⟨aE.aD s,v⟩ ⟨aE.aD t,w⟩:=.cO (aE.bq h)
lemma aeI {P P' Q Q':aa} (s:av P P') (t:av Q Q') {v:P.af} (h:∀ v',∃ w,ak ⟨P',v'⟩ ⟨Q',w⟩) :
  ∃ w,ak ⟨P,v⟩ ⟨Q,w⟩:=by obtain ⟨w,hw⟩:=h (s.bg v);exact ⟨t.symm.bg w,(ak.cO s).trans (hw.trans (ak.cO t).symm)⟩
namespace gq
def b7 {n:ℕ} (a1 awD awZ:Fin n) (aO ay:Bool) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 aL a1 aO ::
  (ah.awt awD awZ false ay).aws ++
  aU ++
  aL a1 (!aO) ::
  aM
def ch {n:ℕ} (a1 awD awZ:Fin n) (aO ay:Bool) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 (ah.awt awD awZ false ay).aws ++
  aL a1 aO ::
  aU ++
  aL a1 (!aO) ::
  aM
def hZ {n:ℕ} (a1 awD awZ:Fin n) (aO ay:Bool) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 aL a1 aO ::
  (ah.awt awD awZ true ay).aws ++
  aU ++
  aL a1 (!aO) ::
  aM
def h9 {n:ℕ} (a1 awD awZ:Fin n) (aO ay:Bool) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 (ah.awt awD awZ true ay).aws ++
  aL a1 aO ::
  aU ++
  aL a1 (!aO) ::
  aM
lemma eI {n:ℕ} (a1 awD awZ:Fin n) (aO ay:Bool) (aU aM:List (ad (Fin n))) (gr:awD≠awZ) (fq:awD≠a1) (eZ :awD∉aU.map ai) (fb :awD∉aM.map ai) (aS :(aE.aD (b7 a1 awD awZ aO ay aU aM)).af) :∃ cq :(aE.aD (ch a1 awD awZ aO ay aU aM)).af,ak ⟨aE.aD (b7 a1 awD awZ aO ay aU aM),aS⟩ ⟨aE.aD (ch a1 awD awZ aO ay aU aM),
     cq⟩:=by
 refine ⟨?_,.trans (rot ?r1) ((yT.cw awD [aL awZ ay] (aU++[aL a1 (!aO)]++aM) [aL a1 aO] ?_ ?_ ?_ ?_ ?_).trans (rot ?r2))⟩
 case r1=>simpa [b7,ah.aws,eH,aL,ad7] using aaE (l:=[aL a1 aO]) (l':=[ad.awP awD,aL awZ ay,ad.awQ awD]++aU++[aL a1 (!aO)]++aM)
 case r2=>simpa [ch,ah.aws,eH,aL,ad7] using yT.rW awD [aL awZ ay] (aU++[aL a1 (!aO)]++aM) [aL a1 aO]
 all_goals first | exact aE.cV (by simp [b7,ch,ah.aws,eH]; grind) aS | simp [*,avC]
def jC {n:ℕ} (a1 awD awZ:Fin n) (aO ay:Bool) (aU aM:List (ad (Fin n))) (gr:awD≠awZ) (fq:awD≠a1) (eZ :awD∉aU.map ai) (fb :awD∉aM.map ai) :av (aE.aD (hZ a1 awD awZ aO ay aU aM)) (aE.aD (b7 a1 awD awZ
     aO ay aU aM)) where
 bv:=aE.bC awD
 aH:=Equiv.refl _
 a4:=by
  intro f
  have afD (an:Bool) :
    (aE.bC awD).bk
      (aL a1 an) =
     aL a1 an:=by
   have agg:a1≠awD:=fq.symm
   cases an<;>
    simp [aL,aE.bC,aY.bk,agg]
  have amQ :
    (aE.bC awD).bk
      (aL awZ ay) =
     aL awZ ay:=by
   have ahJ:awZ≠awD:=gr.symm
   cases ay<;>
    simp [aL,aE.bC,aY.bk,ahJ]
  rw [aE.cT,aE.cT];simp only [hZ,b7,ah.aws,eH,asm,alg];rw [aE.bX awD aU eZ,aE.bX awD aM fb,afD aO,afD (!aO),amQ];simp only [aL,avZ,awm,aE.eN,aE.f7,au4];exact afs _
def jD {n:ℕ} (a1 awD awZ:Fin n) (aO ay:Bool) (aU aM:List (ad (Fin n))) (gr:awD≠awZ) (fq:awD≠a1) (eZ :awD∉aU.map ai) (fb :awD∉aM.map ai) :av (aE.aD (h9 a1 awD awZ aO ay aU aM)) (aE.aD (ch a1 awD awZ
     aO ay aU aM)) where
 bv:=aE.bC awD
 aH:=Equiv.refl _
 a4:=by
  intro f
  have afD (an:Bool) :
    (aE.bC awD).bk
      (aL a1 an) =
     aL a1 an:=by
   have agg:a1≠awD:=fq.symm
   cases an<;>
    simp [aL,aE.bC,aY.bk,agg]
  have amQ :
    (aE.bC awD).bk
      (aL awZ ay) =
     aL awZ ay:=by
   have ahJ:awZ≠awD:=gr.symm
   cases ay<;>
    simp [aL,aE.bC,aY.bk,ahJ]
  rw [aE.cT,aE.cT];simp only [h9,ch,ah.aws,eH,asm,alg];rw [aE.bX awD aU eZ,aE.bX awD aM fb,afD aO,afD (!aO),amQ];simp only [aL,avZ,awm,aE.eN,aE.f7,au4];exact afs _
lemma xy {n:ℕ} (a1 awD awZ:Fin n) (aO ay:Bool) (aU aM:List (ad (Fin n))) (gr:awD≠awZ) (fq:awD≠a1) (eZ :awD∉aU.map ai) (fb :awD∉aM.map ai) (aS :(aE.aD (hZ a1 awD awZ aO ay aU aM)).af) :∃ cq :(aE.aD (h9 a1 awD awZ aO ay aU aM)).af,ak ⟨aE.aD (hZ a1 awD awZ aO ay aU aM),aS⟩ ⟨aE.aD (h9 a1 awD awZ aO ay aU aM),
     cq⟩:=by exact aeI (jC _ _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_›) (jD _ _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_›) (eI _ _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_›)
end gq
namespace ahK
end ahK
namespace nQ
def b7 {n:ℕ} (awD awZ:Fin n) (aq ay:Bool) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 aL awD aq ::
  aL awZ ay ::
  aU ++
  aL awD (!aq) ::
  aM
def ch {n:ℕ} (awD awZ:Fin n) (aq ay:Bool) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 aL awD aq ::
  aU ++
  aL awZ ay ::
  aL awD (!aq) ::
  aM
lemma gs {n:ℕ} (awD awZ:Fin n) (aq ay:Bool) (aU aM:List (ad (Fin n))) (gr:awD≠awZ) (eZ :awD∉aU.map ai) (fb :awD∉aM.map ai) (aS :(aE.aD (b7 awD awZ aq ay aU aM)).af) :∃ cq :(aE.aD (ch awD awZ aq ay aU aM)).af,ak ⟨aE.aD (b7 awD awZ aq ay aU aM),aS⟩ ⟨aE.aD (ch awD awZ aq ay aU aM),
     cq⟩:=by
 cases aq<;>[refine ⟨?_,.trans (rot ?r1) ((aE.cw awD [aL awZ ay] aU aM ?_ eZ fb ?_ ?_).trans (rot ?r2))⟩; refine ⟨?_,.trans (rot ?q1) ((aE.ez awD [aL awZ ay] aU aM ?_ eZ fb ?_ ?_).trans (rot ?q2))⟩]
 case r1=>simp [b7,aL,ad7]; exact .refl _
 case r2=>simpa [ch,aL,ad7] using aaE (l:=[aL awZ ay,ad.awQ awD]++aM) (l':=ad.awP awD::aU)
 case q1=>simp [b7,aL,ad7]; exact .refl _
 case q2=>simpa [ch,aL,ad7] using aaE (l:=[aL awZ ay,ad.awP awD]++aM) (l':=ad.awQ awD::aU)
 all_goals first | exact aE.cV (by simp [b7,ch]; grind) aS | simp [*] | simpa [b7,aL,aE.aww,aE.g3,ad7] using aS
end nQ
namespace hC
def eE {n:ℕ} (a1 awD:Fin n) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 .awP a1::.awP awD::.awP awD ::
  aU++.awQ a1::aM
def d7 {n:ℕ} (a1 awD:Fin n) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 [.awP a1,.awP a1,.awQ awD] ++
  aU++.awP awD::a8 aM
def b7 {n:ℕ} (a1 awD:Fin n) (aO aq:Bool) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 aL a1 aO ::
  aL awD aq ::
  aL awD aq ::
  aU++aL a1 (!aO) ::
   aM
def ch {n:ℕ} (a1 awD:Fin n) (aO aq:Bool) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 [aL a1 aO,aL a1 aO,aL awD (!aq)] ++
  aU++aL awD aq ::
   a8 aM
def e0 {n:ℕ} (a1 awD:Fin n) (aO aq:Bool) :aY (Fin n) (Fin n):=
 fz (Equiv.refl _) fun awY ↦
  if awY=a1 then aO
  else if awY=awD then aq
  else false
@[simp]
lemma mo {n:ℕ} (a1 awD:Fin n) (aO aq:Bool) :(e0 a1 awD aO aq).bk (aL a1 aO) =
   .awP a1:=by cases aO<;>simp [e0,aY.bk,aL]
@[simp]
lemma ue {n:ℕ} (a1 awD:Fin n) (aO aq:Bool) :(e0 a1 awD aO aq).bk (aL a1 (!aO)) =
   .awQ a1:=by cases aO<;>simp [e0,aY.bk,aL]
@[simp]
lemma lO {n:ℕ} (a1 awD:Fin n) (aO aq:Bool) (fq:awD≠a1) :(e0 a1 awD aO aq).bk (aL awD aq) =
   .awP awD:=by cases aq<;>simp [e0,aY.bk,aL,fq]
@[simp]
lemma tc {n:ℕ} (a1 awD:Fin n) (aO aq:Bool) (fq:awD≠a1) :(e0 a1 awD aO aq).bk (aL awD (!aq)) =
   .awQ awD:=by cases aq<;>simp [e0,aY.bk,aL,fq]
lemma la {n:ℕ} (a1 awD:Fin n) (aO aq:Bool) (aws:List (ad (Fin n))) (avh:a1∉aws.map ai) (asZ:awD∉aws.map ai) :aws.map (e0 a1 awD aO aq).bk =
   aws:=by
 induction aws with
 | nil=>rfl
 | cons d w ih=>cases d<;>simp_all [e0,fz,aY.bk,eq_comm (a:=a1),eq_comm (a:=awD)]
def anO {n:ℕ} (a1 awD:Fin n) (aO aq:Bool) (aU aM:List (ad (Fin n))) (fq:awD≠a1) (eZ :awD∉aU.map ai) (fb :awD∉aM.map ai) (jU :a1∉aU.map ai) (ja :a1∉aM.map ai) :av (aE.aD (b7 a1 awD aO aq aU aM)) (aE.aD (eE a1 awD
     aU aM)) where
 bv:=
  e0 a1 awD
   aO aq
 aH:=Equiv.refl _
 a4:=by intro awz;rw [aE.cT,aE.cT];simp only [b7,eE,asm,alg];rw [la a1 awD aO aq aU jU eZ,la a1 awD aO aq aM ja fb,mo a1 awD aO aq,ue a1 awD aO aq,lO a1 awD aO aq fq]
def anP {n:ℕ} (a1 awD:Fin n) (aO aq:Bool) (aU aM:List (ad (Fin n))) (fq:awD≠a1) (eZ :awD∉aU.map ai) (fb :awD∉aM.map ai) (jU :a1∉aU.map ai) (ja :a1∉aM.map ai) :av (aE.aD (ch a1 awD aO aq aU aM)) (aE.aD (d7 a1 awD
     aU aM)) where
 bv:=
  e0 a1 awD
   aO aq
 aH:=Equiv.refl _
 a4:=by
  intro awz
  have akk :
    a1 ∉
     (a8 aM).map ai:=by
   simpa [ew] using
    ja
  have ai2 :
    awD ∉
     (a8 aM).map ai:=by
   simpa [ew] using
    fb
  rw [aE.cT,aE.cT];simp only [ch,d7,asm,alg];rw [la a1 awD aO aq aU jU eZ,la a1 awD aO aq (a8 aM) akk ai2,mo a1 awD aO aq,lO a1 awD aO aq fq,tc a1 awD aO aq fq];simp only [apQ,au5,au4];exact afs _
lemma eI {n:ℕ} (a1 awD:Fin n) (aU aM:List (ad (Fin n))) (fq:awD≠a1) (eZ :awD∉aU.map ai) (fb :awD∉aM.map ai) (jU :a1∉aU.map ai) (ja :a1∉aM.map ai) (aS :(aE.aD (eE a1 awD aU aM)).af) :∃ cq :(aE.aD (d7 a1 awD aU aM)).af,ak ⟨aE.aD (eE a1 awD aU aM),aS⟩ ⟨aE.aD (d7 a1 awD aU aM),
     cq⟩:=by
 refine ⟨?_,.trans (rot ?r1) ((eR.sU awD (aU++[.awQ a1]++aM) [.awP a1] ?_ ?_ ?s1 (eR.uv _ _ _ ?s1)).trans (.trans (rot ?r2) ((eR.cw a1 (.awP awD::a8 aM) (a8 aU++[.awP awD]) ?_ ?_ ?s2 (eR.dg _ _ _ ?s2)).trans (rot ?r3))))⟩
 case r1=>simpa [eE,ad7] using aaE (l:=[ad.awP a1]) (l':=[ad.awP awD,ad.awP awD]++aU++[ad.awQ a1]++aM)
 case r2=>simpa [a8,ad.flip,anp,ad7] using aaE (l:=[ad.awP awD]) (l':=[ad.awP a1,ad.awP awD]++a8 aM++[ad.awP a1]++a8 aU)
 case r3=>simpa [d7,ye,ad.flip,ad7] using aaE (l:=ad.awP awD::a8 aM) (l':=[ad.awP a1,ad.awP a1,ad.awQ awD]++aU)
 all_goals first | exact aE.cV (by simp [eE,d7,ew]; grind) aS | simp [*,avC,ew]
lemma gs {n:ℕ} (a1 awD:Fin n) (aO aq:Bool) (aU aM:List (ad (Fin n))) (fq:awD≠a1) (eZ :awD∉aU.map ai) (fb :awD∉aM.map ai) (jU :a1∉aU.map ai) (ja :a1∉aM.map ai) (aS :(aE.aD (b7 a1 awD aO aq aU aM)).af) :∃ cq :(aE.aD (ch a1 awD aO aq aU aM)).af,ak ⟨aE.aD (b7 a1 awD aO aq aU aM),aS⟩ ⟨aE.aD (ch a1 awD aO aq aU aM),
     cq⟩:=by exact aeI (anO _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_›) (anP _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_›) (eI _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_›)
end hC
namespace iW
def eE {n:ℕ} (a1 aw7 awE:Fin n) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 [.awP a1,.awP aw7,.awP awE,.awQ aw7,.awQ awE] ++
  aU++.awQ a1::aM
def d7 {n:ℕ} (a1 aw7 awE:Fin n) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 [.awP aw7,.awP awE,.awQ aw7,.awQ awE,.awP a1] ++
  aU++.awQ a1::aM
def hZ {n:ℕ} (a1 aw7 awE:Fin n) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 [.awQ a1,.awP aw7,.awP awE,.awQ aw7,.awQ awE] ++
  aU++.awP a1::aM
def h9 {n:ℕ} (a1 aw7 awE:Fin n) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 [.awP aw7,.awP awE,.awQ aw7,.awQ awE,.awQ a1] ++
  aU++.awP a1::aM
def b7 {n:ℕ} (a1 aw7 awE:Fin n) (aO:Bool) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 if aO then
  hZ a1 aw7 awE
   aU aM
 else
  eE a1 aw7 awE
   aU aM
@[simp]
lemma as0 {n:ℕ} (a1 aw7 awE:Fin n) (aU aM:List (ad (Fin n))) :b7 a1 aw7 awE false aU aM =
   eE a1 aw7 awE aU aM:=by simp [b7]
def ch {n:ℕ} (a1 aw7 awE:Fin n) (aO:Bool) (aU aM:List (ad (Fin n))) :List (ad (Fin n)):=
 if aO then
  h9 a1 aw7 awE
   aU aM
 else
  d7 a1 aw7 awE
   aU aM
@[simp]
lemma as1 {n:ℕ} (a1 aw7 awE:Fin n) (aU aM:List (ad (Fin n))) :ch a1 aw7 awE false aU aM =
   d7 a1 aw7 awE aU aM:=by simp [ch]
def jC {n:ℕ} (a1 aw7 awE:Fin n) (aU aM:List (ad (Fin n))) (ld:aw7≠a1) (jf:awE≠a1) (jU :a1∉aU.map ai) (ja :a1∉aM.map ai) :av (aE.aD (hZ a1 aw7 awE aU aM)) (aE.aD (eE a1 aw7 awE
     aU aM)) where
 bv:=aE.bC a1
 aH:=Equiv.refl _
 a4:=by
  intro awz
  have alG :
    (aE.bC a1).bk
      (.awP aw7) =
     .awP aw7:=by
   simpa using
    (aE.d3 a1 aw7 ld false)
  have alH :
    (aE.bC a1).bk
      (.awQ aw7) =
     .awQ aw7:=by
   simpa using
    (aE.d3 a1 aw7 ld true)
  have akl :
    (aE.bC a1).bk
      (.awP awE) =
     .awP awE:=by
   simpa using
    (aE.d3 a1 awE jf false)
  have akm :
    (aE.bC a1).bk
      (.awQ awE) =
     .awQ awE:=by
   simpa using
    (aE.d3 a1 awE jf true)
  rw [aE.cT,aE.cT];simp only [hZ,eE,alg,asm];rw [aE.bX a1 aU jU,aE.bX a1 aM ja,alG,akl,alH,akm];simp only [aE.eN,aE.f7,au4];exact afs _
def jD {n:ℕ} (a1 aw7 awE:Fin n) (aU aM:List (ad (Fin n))) (ld:aw7≠a1) (jf:awE≠a1) (jU :a1∉aU.map ai) (ja :a1∉aM.map ai) :av (aE.aD (h9 a1 aw7 awE aU aM)) (aE.aD (d7 a1 aw7 awE
     aU aM)) where
 bv:=aE.bC a1
 aH:=Equiv.refl _
 a4:=by
  intro awz
  have alG :
    (aE.bC a1).bk
      (.awP aw7) =
     .awP aw7:=by
   simpa using
    (aE.d3 a1 aw7 ld false)
  have alH :
    (aE.bC a1).bk
      (.awQ aw7) =
     .awQ aw7:=by
   simpa using
    (aE.d3 a1 aw7 ld true)
  have akl :
    (aE.bC a1).bk
      (.awP awE) =
     .awP awE:=by
   simpa using
    (aE.d3 a1 awE jf false)
  have akm :
    (aE.bC a1).bk
      (.awQ awE) =
     .awQ awE:=by
   simpa using
    (aE.d3 a1 awE jf true)
  rw [aE.cT,aE.cT];simp only [h9,d7,alg,asm];rw [aE.bX a1 aU jU,aE.bX a1 aM ja,alG,akl,alH,akm];simp only [aE.eN,aE.f7,au4];exact afs _
lemma yZ {n:ℕ} (a1 aw7 awE:Fin n) (aU aM:List (ad (Fin n))) (e7:aw7≠awE) (jf:awE≠a1) (np:awE∉aU.map ai) (nR:awE∉aM.map ai) (aS:(aE.awv aw7 [.awP awE] [.awP a1] (ad.awQ awE::aU++ad.awQ a1::aM)).af) :∃ cq:(aE.aD (d7 a1 aw7 awE aU aM)).af,ak ⟨aE.awv aw7 [.awP awE] [.awP a1] (ad.awQ awE::aU++ad.awQ a1::aM),aS⟩ ⟨aE.aD (d7 a1 aw7 awE aU aM),
     cq⟩:=by
 refine ⟨?_,.trans (rot ?r1) ((aE.ez awE (aU++.awQ a1::aM++[.awP aw7]) [.awP a1] [.awQ aw7] ?_ ?_ ?_ ?s1 (aE.iO _ _ _ _ ?s1)).trans (rot ?r2))⟩
 case r1=>simpa [ad7] using aaE (l:=[ad.awP awE,ad.awQ aw7]) (l':=[ad.awQ awE]++aU++[ad.awQ a1]++aM++[ad.awP aw7,ad.awP a1])
 case r2=>simpa [d7,ad7] using aaE (l:=aU++ad.awQ a1::aM) (l':=[ad.awP aw7,ad.awP awE,ad.awQ aw7,ad.awQ awE,ad.awP a1])
 all_goals first | exact aE.cV (by simp [d7]; grind) aS | simp [*,avC]
lemma eI {n:ℕ} (a1 aw7 awE:Fin n) (aU aM:List (ad (Fin n))) (e7:aw7≠awE) (ld:aw7≠a1) (jf:awE≠a1) (ac5 :aw7∉aU.map ai) (aa3 :aw7∉aM.map ai) (np :awE∉aU.map ai) (nR :awE∉aM.map ai) (aS :(aE.aD (eE a1 aw7 awE aU aM)).af) :∃ cq :(aE.aD (d7 a1 aw7 awE aU aM)).af,ak ⟨aE.aD (eE a1 aw7 awE aU aM),aS⟩ ⟨aE.aD (d7 a1 aw7 awE aU aM),
     cq⟩:=by
 refine ⟨_,.trans (rot ?r1) ((aE.ez aw7 (.awQ awE::aU++.awQ a1::aM) [.awP a1] [.awP awE] ?_ ?_ ?_ ?s1 (aE.iO _ _ _ _ ?s1)).trans (.trans (rot ?r2) ((aE.cw awE [.awQ aw7] [.awP a1] (aU++.awQ a1::aM++[.awP aw7]) ?_ ?_ ?_ ?s2 (aE.dg _ _ _ _ ?s2)).trans (.trans (rot ?r3) ((aE.cw aw7 [.awP awE] [.awP a1] _ ?_ ?_ ?_ ?s3 (aE.dg _ _ _ _ ?s3)).trans (yZ a1 aw7 awE aU aM e7 jf np nR _).choose_spec)))))⟩
 case r1=>simpa [eE,ad7] using aaE (l:=[ad.awP a1,ad.awP aw7,ad.awP awE]) (l':=[ad.awQ aw7,ad.awQ awE]++aU++ad.awQ a1::aM)
 case r2=>simpa [apQ,ad7] using aaE (l:=ad.awQ awE::aU++ad.awQ a1::aM++[ad.awP aw7]) (l':=[ad.awP awE,ad.awQ aw7,ad.awP a1])
 case r3=>simpa [apQ,ad7] using aaE (l:=[ad.awQ aw7,ad.awQ awE]++aU++ad.awQ a1::aM) (l':=[ad.awP aw7,ad.awP awE,ad.awP a1])
 all_goals first | exact aE.cV (by simp [eE]; grind) aS | simp [*,avC]
lemma gs {n:ℕ} (a1 aw7 awE:Fin n) (aO:Bool) (aU aM:List (ad (Fin n))) (e7:aw7≠awE) (ld:aw7≠a1) (jf:awE≠a1) (ac5 :aw7∉aU.map ai) (aa3 :aw7∉aM.map ai) (np :awE∉aU.map ai) (nR :awE∉aM.map ai) (jU :a1∉aU.map ai) (ja :a1∉aM.map ai) (aS :(aE.aD (b7 a1 aw7 awE aO aU aM)).af) :∃ cq :(aE.aD (ch a1 aw7 awE aO aU aM)).af,ak ⟨aE.aD (b7 a1 aw7 awE aO aU aM),aS⟩ ⟨aE.aD (ch a1 aw7 awE aO aU aM),
     cq⟩:=by
 cases aO with
 | false=>
  simpa [b7,ch] using
   (eI a1 aw7 awE aU aM e7 ld jf ac5 aa3 np nR aS)
 | true=>exact aeI (jC _ _ _ _ _ ld jf ‹_› ‹_›) (jD _ _ _ _ _ ld jf ‹_› ‹_›) (eI _ _ _ _ _ ‹_› ld jf ‹_› ‹_› ‹_› ‹_›)
end iW
namespace kL
def b7 {n:ℕ} (aw7 awE:Fin (n+1)) (cE cn:Bool) (tail:List (ad (Fin (n+1)))) :List (ad (Fin (n+1))):=[aL aw7 cE,aL awE cn]++tail
def ch {n:ℕ} (aw7 awE:Fin (n+1)) (e7:aw7≠awE) (tail:List (ad (Fin (n+1)))) :List (ad (Fin n)):=
 .awP (az.hY awE aw7 e7) ::
  az.cZ awE tail
lemma ak4 {n:ℕ} (awY:Fin n) (aws:List (ad (Fin n))) (iK:awY∉aws.map ai) :P1.eb awY aws =
   P2.a6 aws:=by
 induction aws with
 | nil=>rfl
 | cons d w ih=>
  have:ai d≠awY:=fun h=>iK (by simp [h])
  rw [P1.xF,ih fun h=>iK (by simp [h])]
  cases d<;>simp_all [P1.ajV,P1.ajW,P2.a6,P1.e4]
def ak5 {n:ℕ} (aw7 awE:Fin (n+1)) (cE cn:Bool) (tail:List (ad (Fin (n+1)))) (e7:aw7≠awE) (zE :aw7∉tail.map ai) (uf :awE∉tail.map ai) :av (aE.aD (b7 aw7 awE cE cn tail)) (aE.aD
    (b7 aw7 awE false false tail)) where
 bv:=
  hC.e0
   aw7 awE cE cn
 aH:=Equiv.refl _
 a4:=by intro awz;rw [aE.cT,aE.cT];simp only [b7,alg,asm];rw [hC.la aw7 awE cE cn tail zE uf,hC.mo aw7 awE cE cn,hC.lO aw7 awE cE cn e7.symm];exact afs _
def aig {n:ℕ} (aw7 awE:Fin (n+1)) (tail:List (ad (Fin (n+1)))) (e7:aw7≠awE) (zE :aw7∉tail.map ai) (uf :awE∉tail.map ai) :av (aE.aD (b7 aw7 awE false false tail)) (P1.awH (aE.aD (ch aw7 awE e7 tail)) (az.hY awE aw7
     e7)) where
 bv:=
  aY.ofEquiv
   (az.iT awE)
 aH:=
  P1.aH
   (aE.aD (ch aw7 awE e7 tail))
   (az.hY awE aw7 e7)
 a4:=by
  intro awz
  let y0:=
   az.hY awE aw7
    e7
  have amg :
    y0 ∉
     (az.cZ awE tail).map
      ai:=by
   intro aht
   have ast :
     aw7∈tail.map ai:=by
    rw [←az.ai1 awE tail uf]
    exact at2.mpr
     ⟨y0,aht,az.qM awE aw7 e7⟩
   exact zE ast
  have arO :
    az.iT awE aw7 =
     y0.castSucc:=(az.afB awE aw7 e7).symm
  have aqM :
    az.iT awE awE =
     P1.a5 n:=by simp [az.iT,P1.a5]
  rw [aE.cT,P1.gW,aE.cT];erw [aY.xa];simp only [b7,ch,alg,asm,au4,P1.xF,P1.adX];rw [ak4 y0 (az.cZ awE tail) amg,az.iU awE tail uf]
  change
   ([ad.awP (az.iT awE aw7),ad.awP (az.iT awE awE)] ++ az.gN awE tail).IsRotated
   ([ad.awP (P1.gR y0),ad.awP (P1.a5 n)] ++ az.gN awE tail)
  rw [arO,aqM];exact afs _
lemma gs {n:ℕ} (aw7 awE:Fin (n+1)) (cE cn:Bool) (tail:List (ad (Fin (n+1)))) (e7:aw7≠awE) (zE :aw7∉tail.map ai) (uf :awE∉tail.map ai) (aS :(aE.aD (b7 aw7 awE cE cn tail)).af) :∃ cq :(aE.aD (ch aw7 awE e7 tail)).af,ak ⟨aE.aD (b7 aw7 awE cE cn tail),aS⟩ ⟨aE.aD (ch aw7 awE e7 tail),
     cq⟩:=by have e:=aig _ _ _ e7 zE uf;have s:=ak5 aw7 awE cE cn tail e7 zE uf;have v:=e.bg (s.bg aS);exact ⟨_,(ak.cO s).trans ((ak.cO (P:=⟨_,s.bg aS⟩) (Q:=⟨_,v⟩) e).trans (P1.mG _ _ (agd _ _ v)))⟩
end kL
namespace jY
abbrev aww {n:ℕ} (aws:List (ad (Fin n))) :aa:=aE.aD aws
def awD (n:ℕ):Fin (n+1):=P1.a5 n
def ch {n:ℕ} (aws:List (ad (Fin n))) :List (ad (Fin (n+1))):=
 [.awP (awD n)]++P2.a6 aws ++
  [.awQ (awD n)]
abbrev awv {n:ℕ} (aws:List (ad (Fin n))) :aa:=aE.aD (ch aws)
def b4 {n:ℕ} (aws:List (ad (Fin n))) :
  aG (aww aws) where
 awz:=.awP 0
 awS:=[]
 awR:=aws
 a4:=afs _
def bE {n:ℕ} (aws:List (ad (Fin n))) :
  aG (awv aws) where
 awz:=.awP 0
 awS:=[.awQ (awD n)]
 awR:=[.awP (awD n)]++P2.a6 aws
 a4:=by
  change
   (ch aws).IsRotated
    ([.awQ (awD n)] ++ ([.awP (awD n)]++P2.a6 aws))
  convert
   (aaE (l:=[.awP (awD n)]++P2.a6 aws) (l':=[.awQ (awD n)])) using 1 ;
   simp [ch,apQ]
@[simp]
lemma xL {n:ℕ} (aws:List (ad (Fin n))) :(bE aws).awR = [.awP (awD n)]++P2.a6 aws:=rfl
def mM {n:ℕ} (aws:List (ad (Fin n))) :(P2.aw8 (aww aws) (b4 aws)).awF:=P2.a5 (aww aws)
def alI {n:ℕ} (aws:List (ad (Fin n))) :(P1.awH (P2.aw8 (aww aws) (b4 aws)) (mM aws)).awF:=(mM aws).castSucc
def vw {n:ℕ} (aws:List (ad (Fin n))) :aY (P1.awH (P2.aw8 (aww aws) (b4 aws)) (mM aws)).awF (P2.aw8 (awv aws) (bE aws)).awF:=aE.bC (alI aws)
def akn {n:ℕ} (aws:List (ad (Fin n))) :(P1.awH (P2.aw8 (aww aws) (b4 aws)) (mM aws)).aV ≃ (P2.aw8 (awv aws) (bE aws)).aV:=
 (P1.aH (P2.aw8 (aww aws) (b4 aws))
   (mM aws)).symm |>.trans
  ((P2.aH (aww aws) (b4 aws)).symm.trans (P2.aH (awv aws) (bE aws)))
def ako {n:ℕ} (aws:List (ad (Fin n))) :av (P1.awH (P2.aw8 (aww aws) (b4 aws)) (mM aws))
   (P2.aw8 (awv aws) (bE aws)) where
 bv:=vw aws
 aH:=akn aws
 a4:=by
  intro f;let aqN:=P2.aw8 (aww aws) (b4 aws);let a:=mM aws;obtain ⟨sf,rfl⟩:=(P1.aH aqN a).surjective f;obtain ⟨i,rfl⟩:=(P2.aH (aww aws) (b4 aws)).surjective sf;rw [P1.gW];induction i using Fin.lastCases with
  | last=>
   change
    ((P1.eb a ((P2.aw8 (aww aws) (b4 aws)).awt (P2.bO (aww aws) (b4 aws)))).map (vw aws).bk).IsRotated
     ((P2.aw8 (awv aws) (bE aws)).awt (P2.bO (awv aws) (bE aws)))
   rw [P2.c4,P2.c4]
   change
    ((P1.eb (Fin.last n) (.awQ (Fin.last n) ::P2.a6 aws)).map (aE.bC (Fin.last n).castSucc).bk).IsRotated
     (.awQ (Fin.last (n+1)) ::.awP (Fin.last n).castSucc ::P2.a6 (P2.a6 aws))
   rw [P1.xF,P1.akT];have al3:=az.kD aws
   change
    P1.eb (Fin.last n)
      (P2.a6 aws) =
     P2.a6 (P2.a6 aws) at al3
   rw [al3];simp only [P1.gR,P1.a5,alg,asm,au4]
   have afz :
     Fin.last (n+1)≠(Fin.last n).castSucc:=(asl (Fin.last n)).symm
   have asu :
     (aE.bC (Fin.last n).castSucc).bk
       (.awQ (Fin.last (n+1))) =
      .awQ (Fin.last (n+1)):=by
    simpa using
     (aE.d3 (Fin.last n).castSucc (Fin.last (n+1)) afz true)
   rw [asu,aE.eN]
   have apZ :
     (Fin.last n).castSucc ∉
      (P2.a6
       (P2.a6 aws)).map ai:=by simp [P2.a6]
   rw [aE.bX (Fin.last n).castSucc (P2.a6 (P2.a6 aws)) apZ];exact afs _
  | cast i=>
   have hi:i=0:=au7 i;subst i
   change
    ((P1.eb a ((P2.aw8 (aww aws) (b4 aws)).awt (P2.bP (aww aws) (b4 aws) (b4 aws).awz.awz))).map (vw aws).bk).IsRotated
     ((P2.aw8 (awv aws) (bE aws)).awt (P2.bP (awv aws) (bE aws) (bE aws).awz.awz))
   rw [P2.di,P2.di]
   change
    ((P1.eb (Fin.last n) [.awP (Fin.last n)]).map (aE.bC (Fin.last n).castSucc).bk).IsRotated
     [.awQ (Fin.last n).castSucc,.awP (Fin.last (n+1))]
   rw [P1.xF,P1.adX];simp only [P1.aoi,List.append_nil,asm,au4,P1.gR,P1.a5]
   have afz :
     Fin.last (n+1)≠(Fin.last n).castSucc:=(asl (Fin.last n)).symm
   have asv :
     (aE.bC (Fin.last n).castSucc).bk
       (.awP (Fin.last (n+1))) =
      .awP (Fin.last (n+1)):=by
    simpa using
     (aE.d3 (Fin.last n).castSucc (Fin.last (n+1)) afz false)
   rw [aE.f7,asv]
lemma dg {n:ℕ} (aws:List (ad (Fin n))) (aS:(aww aws).af) :
  (awv aws).af:=by
 refine ⟨⟨0⟩,fun _=>by simp [ch],fun f g _=>(au7 f).trans (au7 g).symm,fun e=>?_⟩
 induction e using Fin.lastCases with
 | last=>simp [aE.l9,ch,awD,P1.a5,P2.a6,anp,atY]
 | cast e=>simpa [ch,awD,aoP,P2.lz,ai,P1.a5,(asl e).symm] using aS.2.2.2 e
lemma akp {n:ℕ} (aws:List (ad (Fin n))) (eT:aws≠[]) :((b4 aws).awS=[] ∧ 0 < (b4 aws).awR.length) ∨ (0 < (b4 aws).awS.length ∧ (b4 aws).awR=[]):=Or.inl ⟨rfl,avd.mpr eT⟩
lemma lC {n:ℕ} (aws:List (ad (Fin n))) :
  (bE aws).fE:=by constructor<;>simp [bE]
lemma cw {n:ℕ} (aws:List (ad (Fin n))) (eT:aws≠[]) (aS:(aww aws).af) :ak ⟨aww aws,aS⟩ ⟨awv aws,dg aws aS⟩:=(ak.acT (P:=⟨aww aws,aS⟩) (b4 aws) (akp aws eT)).trans ((ak.at6 (Q:=⟨_,P1.fZ _ (mM aws) (P2.a3 _ (b4 aws) aS)⟩) (gG.canonical _ _)).trans ((ak.cO (ako aws)).trans (P2.aeB _ _ (lC aws) _)))
end jY
inductive bm (n:ℕ)
 | awt (awZ:Fin n) (aw0:Bool)
 | b0 (awW:ah n)
namespace bm
def aws {n:ℕ}:bm n → List (ad (Fin n))
 | .awt awZ aw0=>[aL awZ aw0]
 | .b0 awW=>awW.aws
def edges {n:ℕ}:bm n→List (Fin n)
 | .awt awZ _=>[awZ]
 | .b0 awW=>awW.edges
def names {n:ℕ}:bm n→List (Fin n)
 | .awt awZ _=>[awZ]
 | .b0 awW=>awW.names
def xN {n:ℕ} :ah n→ah (n+1)
 | .bG a aw0=>.bG a.castSucc aw0
 | .awI a b=>.awI a.castSucc b.castSucc
 | .awt awD awZ aq ay=>.awt awD.castSucc awZ.castSucc aq ay
def ahL {n:ℕ} :bm n→bm (n+1)
 | .awt awZ aw0=>.awt awZ.castSucc aw0
 | .b0 awW=>.b0 (xN awW)
def inverse {n:ℕ}:bm n→bm n
 | .awt awZ aw0=>.awt awZ (!aw0)
 | .b0 awW=>.b0 awW.inverse
def a2 {n:ℕ} (awL:List (bm n)) :List (ad (Fin n)):=(awL.map aws).flatten
def cp {n:ℕ} (awL:List (bm n)) :List (Fin n):=(awL.map names).flatten
@[simp]
lemma yY {n:ℕ} (head:bm n) (tail:List (bm n)) :cp (head::tail) = head.names++cp tail:=rfl
def dR {n:ℕ} (awL:List (bm n)) :List (bm n):=(awL.map inverse).reverse
@[simp]
lemma ahG {n:ℕ} (atom:bm n) :
  atom.inverse.aws=a8 atom.aws:=by rcases atom with ⟨_,_ | _⟩ | _<;>first | rfl | simp [inverse,aws]
@[simp]
lemma ahI {n:ℕ} :a2 ([]:List (bm n))=[]:=rfl
@[simp]
lemma uY {n:ℕ} (atom:bm n) (awL:List (bm n)) :a2 (atom::awL) =
   atom.aws++a2 awL:=by simp [a2]
@[simp]
lemma aea {n:ℕ} (awS awR:List (bm n)) :a2 (awS++awR) =
   a2 awS++a2 awR:=by simp [a2]
@[simp]
lemma aeH {n:ℕ} (awL:List (bm n)) :a2 (dR awL) =
   a8 (a2 awL):=by induction awL<;>simp_all [dR,a8]
@[simp]
lemma arP {n:ℕ} (awW:ah n) :(xN awW).aws =
   P2.a6 awW.aws:=by rcases awW with ⟨_,_ | _⟩ | _ | ⟨_,_,_ | _,_ | _⟩<;>simp [xN,ah.aws,eH,P2.a6,aL]
@[simp]
lemma are {n:ℕ} (awW:ah n) :(xN awW).names =
   awW.names.map Fin.castSucc:=by cases awW<;>rfl
@[simp]
lemma aun {n:ℕ} (atom:bm n) :atom.ahL.aws =
   P2.a6 atom.aws:=by rcases atom with ⟨_,_ | _⟩ | _<;>simp [ahL,aws,P2.a6,aL]
@[simp]
lemma aub {n:ℕ} (atom:bm n) :atom.ahL.names =
   atom.names.map Fin.castSucc:=by cases atom<;>simp [ahL,names]
@[simp]
lemma aih {n:ℕ} (awL:List (bm n)) :a2 (awL.map ahL) =
   P2.a6 (a2 awL):=by induction awL<;>simp_all [P2.a6]
@[simp]
lemma ahM {n:ℕ} (awL:List (bm n)) :cp (awL.map ahL) =
   (cp awL).map Fin.castSucc:=by induction awL<;>[rfl; simp_all]
def bT {n:ℕ} :List (bm n)→ℕ
 | []=>0
 | .awt _ _::awL=>1+bT awL
 | _::awL=>bT awL
lemma lj {n:ℕ} (awL:List (bm n)) (ai3:bT awL=0) :∃ awx:List (ah n),
   awL=awx.map .b0:=by
 induction awL with
 | nil=>exact ⟨[],rfl⟩
 | cons a t ih=>
  cases a
  ·simp [bT] at ai3
  obtain ⟨bs,rfl⟩:=ih (by simpa [bT] using ai3)
  exact ⟨_::bs,rfl⟩
@[simp]
lemma wX {n:ℕ} (awx:List (ah n)) :a2 (awx.map .b0) =
   ah.a2 awx:=by induction awx<;>[rfl; simp [*,aws]]
@[simp]
lemma afE {n:ℕ} (awx:List (ah n)) :cp (awx.map .b0) =
   ah.cp awx:=by induction awx<;>[rfl; simp [*,names]]
end bm
inductive ab (n:ℕ)
 | awB (aL:ad (Fin n))
 | cA (awW:bp n)
 | b0 (awW:ah n)
namespace ab
def d0 {n:ℕ} :bm n→ab n
 | .awt awZ aw0=>.cA (.awt awZ aw0)
 | .b0 awW=>.b0 awW
def bT {n:ℕ} :List (ab n)→ℕ
 | []=>0
 | .cA (.awt _ _)::awr=>1+bT awr
 | _::awr=>bT awr
@[simp]
lemma aii {n:ℕ} (awS awR:List (ab n)) :bT (awS++awR) =
   bT awS+bT awR:=by
 induction awS with
 | nil=>simp [bT]
 | cons t _ ih=>rcases t with _ | (_ | _ | _) | _<;>simp [bT,ih]; omega
@[simp]
lemma alJ {n:ℕ} (awL:List (bm n)) :bT (awL.map d0) =
   bm.bT awL:=by
 induction awL with
 | nil=>rfl
 | cons a _ ih=>cases a<;>simp [bT,bm.bT,d0,ih]
def aws {n:ℕ}:ab n → List (ad (Fin n))
 | .awB aL=>[aL]
 | .cA awW=>awW.aws
 | .b0 awW=>awW.aws
def dr {n:ℕ}:ab n → List (ad (Fin n))
 | .awB aL=>[aL]
 | .cA _=>[]
 | .b0 _=>[]
def dD {n:ℕ}:ab n→List (Fin n)
 | .awB _=>[]
 | .cA awW=>awW.edges
 | .b0 awW=>awW.edges
def i2 {n:ℕ}:ab n→List (Fin n)
 | .awB _=>[]
 | .cA awW=>awW.edges
 | .b0 awW=>awW.names
@[simp]
lemma aa4 {n:ℕ} (aL:ad (Fin n)) :aws (.awB aL)=[aL]:=rfl
@[simp]
lemma atC {n:ℕ} (awW:bp n) :aws (.cA awW)=awW.aws:=rfl
@[simp]
lemma atD {n:ℕ} (awW:ah n) :aws (.b0 awW)=awW.aws:=rfl
@[simp]
lemma arf {n:ℕ} (aL:ad (Fin n)) :dr (.awB aL)=[aL]:=rfl
@[simp]
lemma aqO {n:ℕ} (awW:bp n) :dr (.cA awW)=[]:=rfl
@[simp]
lemma aqP {n:ℕ} (awW:ah n) :dr (.b0 awW)=[]:=rfl
@[simp]
lemma zV {n:ℕ} (aL:ad (Fin n)) :dD (.awB aL)=[]:=rfl
@[simp]
lemma ap0 {n:ℕ} (awW:bp n) :dD (.cA awW)=awW.edges:=rfl
@[simp]
lemma ap1 {n:ℕ} (awW:ah n) :dD (.b0 awW) = awW.edges:=rfl
@[simp]
lemma aqw {n:ℕ} (aL:ad (Fin n)) :i2 (.awB aL)=[]:=rfl
@[simp]
lemma ap2 {n:ℕ} (awW:bp n) :i2 (.cA awW)=awW.edges:=rfl
@[simp]
lemma ap3 {n:ℕ} (awW:ah n) :i2 (.b0 awW)=awW.names:=rfl
@[simp]
lemma ajO {n:ℕ} (token:ab n) (a:Fin n) :
  a∈token.i2↔a∈token.dD:=by cases token<;>simp
def kf {n:ℕ}:ab n→Prop
 | .awB _=>True
 | .cA (.awt _ _)=>True
 | .cA _=>False
 | .b0 _=>True
def bx {n:ℕ} (awr:List (ab n)):Prop:=∀ token∈awr,token.kf
@[simp]
lemma arh {n:ℕ} (d:ad (Fin n)) :kf (.awB d):=trivial
@[simp]
lemma ari {n:ℕ} (a:Fin n) (aw0:Bool) :kf (.cA (.awt a aw0)):=trivial
@[simp]
lemma aqQ {n:ℕ} (awW:ah n) :kf (.b0 awW):=trivial
@[simp]
lemma aoB {n:ℕ} (atom:bm n) :
  kf (d0 atom):=by cases atom<;>trivial
@[simp]
lemma arQ {n:ℕ} (atom:bm n) :
  aws (d0 atom)=atom.aws:=by cases atom<;>rfl
@[simp]
lemma aoC {n:ℕ} (atom:bm n) :
  dr (d0 atom)=[]:=by cases atom<;>rfl
@[simp]
lemma anQ {n:ℕ} (atom:bm n) :
  dD (d0 atom)=atom.edges:=by cases atom<;>rfl
@[simp]
lemma anR {n:ℕ} (atom:bm n) :
  i2 (d0 atom)=atom.names:=by cases atom<;>rfl
lemma bx.ia {n:ℕ} {awr awv:List (ab n)} (bB:bx awr) (bH:awr.IsRotated awv) :bx awv:=fun t h=>bB t (bH.perm.mem_iff.mpr h)
lemma bx.aeJ {n:ℕ} {awr awv:List (ab n)} (bB:bx awr) (q4:awr.Perm awv) :bx awv:=fun t h=>bB t (q4.mem_iff.mpr h)
lemma bx.append {n:ℕ} {awS awR:List (ab n)} (aoD:bx awS) (anS:bx awR) :bx (awS++awR):=fun t h=>(awd.mp h).elim (aoD t) (anS t)
@[simp]
lemma qt {n:ℕ} (token:ab n) (awr:List (ab n)) :bx (token::awr) ↔
   token.kf∧bx awr:=by simp [bx]
def inverse {n:ℕ}:ab n→ab n
 | .awB aL=>.awB aL.flip
 | .cA awW=>.cA awW.inverse
 | .b0 awW=>.b0 awW.inverse
def mapEquiv {n m:ℕ} (e:Fin n ≃ Fin m) :ab n→ab m
 | .awB aL=>.awB (ad.mapEquiv e aL)
 | .cA awW=>.cA (awW.mapEquiv e)
 | .b0 awW=>.b0 (awW.mapEquiv e)
@[simp]
lemma aqx {n:ℕ} (atom:bm n) :inverse (d0 atom) =
   d0 atom.inverse:=by cases atom<;>rfl
lemma kf.inverse {n:ℕ} {token:ab n} (bB:token.kf) :
  token.inverse.kf:=by rcases token with _ | (_ | _ | _) | _<;>trivial
@[simp]
lemma ahG {n:ℕ} (token:ab n) :
  token.inverse.aws=a8 token.aws:=by rcases token with ⟨_ | _⟩ | _ | _<;>first | rfl | simp [inverse]
@[simp]
lemma arR {n:ℕ} (token:ab n) :token.inverse.dr =
   a8 token.dr:=by rcases token with ⟨_ | _⟩ | _ | _<;>rfl
@[simp]
lemma aqR {n:ℕ} (token:ab n) :token.inverse.dD =
   token.dD.reverse:=by cases token<;>simp [inverse]
lemma afF {n:ℕ} (token:ab n) :token.inverse.i2.Perm
   token.i2:=by cases token<;>simp [inverse,ah.alF]
@[simp]
lemma inverse_inverse {n:ℕ} (token:ab n) :
  token.inverse.inverse=token:=by rcases token with ⟨_ | _⟩ | _ | _<;>first | rfl | simp [inverse]
@[simp]
lemma akJ {n m:ℕ} (e:Fin n ≃ Fin m) (token:ab n) :(token.mapEquiv e).aws =
   token.aws.map (ad.mapEquiv e):=by cases token<;>simp [mapEquiv]
@[simp]
lemma arj {n m:ℕ} (e:Fin n ≃ Fin m) (token:ab n) :(token.mapEquiv e).dr =
   token.dr.map (ad.mapEquiv e):=by cases token<;>rfl
@[simp]
lemma ahH {n m:ℕ} (e:Fin n ≃ Fin m) (token:ab n) :(token.mapEquiv e).inverse =
   token.inverse.mapEquiv e:=by rcases token with ⟨_ | _⟩ | _ | _<;>first | rfl | simp [inverse,mapEquiv]
def dX {n:ℕ} (a:Fin (n+1))
  (token:ab (n+1))
  (ha:a∉token.aws.map ai) :
  ab n:=
 match token with
 | .awB d=>
   .awB
    (az.afC a d (by
     intro iK;apply ha;simp [iK]))
 | .cA awW=>
   .cA
    (awW.dX a (by
     intro ap4;apply ha
     exact
      (bp.kE
       awW a).mpr ap4))
 | .b0 awW=>
   .b0
    (awW.dX a (by
     intro ap4;apply ha
     exact
      (ah.kE
       awW a).mpr ap4))
lemma afG {n:ℕ}
  (a e:Fin (n+1)) (aw0:Bool)
  (ha :
   a ∉
    (ab.aws
     (.awB (aL e aw0))).map ai) :
  ab.dX a
    (.awB (aL e aw0)) ha =
   .awB
    (aL
     (az.hY a e (by
      intro heq;apply ha;simp [heq]))
     aw0):=by cases aw0<;>rfl
lemma qs {n:ℕ} (a:Fin (n+1)) (token:ab (n+1)) (ha:a∉token.aws.map ai) :(token.dX a ha).aws =
   az.cZ a token.aws:=by
 cases token
 ·simpa only [dX,aws,az.mH] using az.lG a _ ha
 ·exact bp.qs a _ _
 ·exact ah.qs a _ _
lemma kf.dX {n:ℕ} (a:Fin (n+1)) {token:ab (n+1)} (bB:token.kf) (ha:a∉token.aws.map ai) :
  (token.dX a ha).kf:=by rcases token with _ | (_ | _ | _) | _<;>trivial
lemma uQ {n:ℕ} (a:Fin (n+1)) (token:ab (n+1)) (ha:a∉token.aws.map ai) :((token.dX a ha).dr.map ai).map (az.jX a) =
   token.dr.map ai:=by rcases token with d | _ | _;exacts [aw9 ([·]) (az.sv a d _),rfl,rfl]
lemma ug {n:ℕ} (a:Fin (n+1)) (token:ab (n+1)) (ha:a∉token.aws.map ai) :(token.dX a ha).dD.map (az.jX a) =
   token.dD:=by rcases token with _ | b | b<;>first | rfl | exact b.mn a _
lemma uh {n:ℕ} (a:Fin (n+1)) (token:ab (n+1)) (ha:a∉token.aws.map ai) :(token.dX a ha).i2.map (az.jX a) =
   token.i2:=by rcases token with _ | b | b;exacts [rfl,b.mn a _,b.zD a _]
def awH {n:ℕ} (awr:List (ab n)) :List (ad (Fin n)):=(awr.map aws).flatten
def aI {n:ℕ} (awr:List (ab n)) :List (ad (Fin n)):=(awr.map dr).flatten
def c9 {n:ℕ} (awr:List (ab n)) :List (Fin n):=(awr.map dD).flatten
def aQ {n:ℕ} (awr:List (ab n)) :List (Fin n):=(awr.map i2).flatten
def IsSeparated {n:ℕ} (awr:List (ab n)):Prop:=
 ((aI awr).map ai).Disjoint
  (c9 awr)
def dR {n:ℕ} (awr:List (ab n)) :List (ab n):=(awr.map inverse).reverse
@[simp]
lemma amR {n:ℕ} (awr:List (ab n)) :bT (dR awr) =
   bT awr:=by
 induction awr with
 | nil=>rfl
 | cons t ts ih=>simp only [dR,asm,List.reverse_cons,aii] at *;rw [ih];rcases t with _ | (_ | _ | _) | _<;>simp [bT,inverse,bp.inverse]; omega
def qu {n:ℕ} (aws:List (ad (Fin n))) :List (ab n):=aws.map .awB
def akq {n:ℕ} (awx:List (bp n)) :List (ab n):=awx.map .cA
lemma akr {n:ℕ} (aws:List (ad (Fin n))) :
  bx (qu aws):=by simp [bx,qu]
lemma bx.dR {n:ℕ} {awr:List (ab n)} (bB:bx awr) :
  bx (ab.dR awr):=fun t h=>by
 obtain ⟨s,hs,rfl⟩:=at2.mp (List.mem_reverse.mp h);exact (bB s hs).inverse
@[simp]
lemma aus {n:ℕ} :awH ([]:List (ab n))=[]:=rfl
@[simp]
lemma aaU {n:ℕ} (token:ab n) (awr:List (ab n)) :awH (token::awr) =
   token.aws++awH awr:=by simp [awH]
@[simp]
lemma akK {n:ℕ} (awS awR:List (ab n)) :
  awH (awS++awR)=awH awS++awH awR:=by simp [awH]
@[simp]
theorem wY {n : ℕ}
    (awL : List (bm n)) :
    awH (awL.map d0) =
      bm.a2 awL := by
  induction awL <;> simp [bm.a2, *]
@[simp]
lemma asM {n:ℕ} :aI ([]:List (ab n))=[]:=rfl
@[simp]
lemma afH {n:ℕ} (token:ab n) (awr:List (ab n)) :aI (token::awr) =
   token.dr++aI awr:=by simp [aI]
@[simp]
lemma aks {n:ℕ} (awS awR:List (ab n)) :aI (awS++awR) =
   aI awS++aI awR:=by simp [aI]
lemma fh {n:ℕ} (awr:List (ab n)) (bB:bx awr) (jg:aI awr=[]) :∃ awL:List (bm n),
   awr=awL.map d0:=by
 induction awr with
 | nil=>exact ⟨[],rfl⟩
 | cons t ts ih=>
  simp only [qt,afH] at bB jg;obtain ⟨c,cs⟩:=bB;rcases t with _ | (⟨h,b⟩ | _ | _) | b
  ·simp at jg
  ·obtain ⟨as,rfl⟩:=ih cs (by simpa using jg)
   exact ⟨.awt h b::as,rfl⟩
  ·exact c.elim
  ·exact c.elim
  ·obtain ⟨as,rfl⟩:=ih cs (by simpa using jg)
   exact ⟨.b0 b::as,rfl⟩
def aa5 {n:ℕ} (awr:List (ab n)) (bB:bx awr) (jg:aI awr=[]) :List (bm n):=
 Classical.choose
  (fh awr bB jg)
lemma rC {n:ℕ} (awr:List (ab n)) (bB:bx awr) (jg:aI awr=[]) :awr = (aa5 awr bB jg).map d0:=
 aix
  (fh awr bB jg)
@[simp]
lemma qv {n:ℕ} (awr:List (ab n)) (bB:bx awr) (jg:aI awr=[]) :awH awr = bm.a2 (aa5 awr bB jg):=(aw9 awH (rC awr bB jg)).trans (wY _)
lemma tT {n:ℕ} (awr:List (ab n)) (bB:bx awr) (jg:aI awr=[]) (alK:aQ awr≠[]) :
  aa5 awr bB jg≠[]:=fun h=>alK (by rw [rC awr bB jg,h]; rfl)
@[simp]
lemma rl {n:ℕ} (awL:List (bm n)) :aQ (awL.map d0) =
   bm.cp awL:=by induction awL<;>[rfl; simp_all [aQ]]
@[simp]
lemma asw {n:ℕ} :c9 ([]:List (ab n))=[]:=rfl
@[simp]
lemma xz {n:ℕ} (token:ab n) (awr:List (ab n)) :c9 (token::awr) =
   token.dD++c9 awr:=by simp [c9]
@[simp]
lemma abU {n:ℕ} (awS awR:List (ab n)) :c9 (awS++awR) =
  c9 awS++c9 awR:=by simp [c9]
@[simp]
lemma asx {n:ℕ} :aQ ([]:List (ab n))=[]:=rfl
@[simp]
lemma ak6 {n:ℕ} (token:ab n) (awr:List (ab n)) :aQ (token::awr) =
   token.i2++aQ awr:=by simp [aQ]
@[simp]
lemma ark {n:ℕ} (awS awR:List (ab n)) :aQ (awS++awR) =
   aQ awS++aQ awR:=by simp [aQ]
lemma e9 {n:ℕ} (awr:List (ab n)) (a:Fin n) :a∈aQ awr ↔
   a∈c9 awr:=by induction awr<;>simp_all
lemma az.amS {n:ℕ} (a:Fin (n+1)) (awS awR:List (ad (Fin (n+1)))) :az.cZ a (awS++awR) = az.cZ a awS ++
    az.cZ a awR:=by simp [az.cZ,az.gN]
def b9 {n:ℕ} (a:Fin (n+1)) :
  (awr:List (ab (n+1))) →
   a∉(awH awr).map ai →
   List (ab n)
 | [],_=>[]
 | token::awr,ha=>
   token.dX a (by
    intro auc;apply ha;simp [auc]) ::
    b9 a awr (by
     intro atE;apply ha;simp [atE])
@[simp]
lemma qw {n:ℕ} (a:Fin (n+1)) (awr:List (ab (n+1))) (ha:a∉(awH awr).map ai) :bT (b9 a awr ha) =
   bT awr:=by
 induction awr with
 | nil=>rfl
 | cons t _ ih=>rcases t with _ | (_ | _ | _) | (_ | _ | _)<;>simp [b9,dX,bp.dX,ah.dX,bT,ih]
lemma agh {n:ℕ}
  (a:Fin (n+1))
  (awS awR:List (ab (n+1)))
  (ha:a∉(awH (awS++awR)).map ai) :
  b9 a (awS++awR) ha =
   b9 a awS (by
    intro a7;apply ha;simp [a7]) ++
   b9 a awR (by
    intro nG;apply ha;simp [nG]):=by
 induction awS with
 | nil=>rfl
 | cons t l ih=>exact aw9 (_::·) (ih _)
@[simp]
lemma apq {n:ℕ} (a:Fin (n+1)) (awr:List (ab (n+1))) (ha:a∉(awH awr).map ai) :(b9 a awr ha).length =
   awr.length:=by
 induction awr with
 | nil=>rfl
 | cons t ts ih=>exact aw9 Nat.succ (ih _)
lemma bx.b9 {n:ℕ} (a:Fin (n+1)) (awr:List (ab (n+1))) (bB:bx awr) (ha:a∉(awH awr).map ai) :bx
   (ab.b9 a awr ha):=by
 induction awr with
 | nil=>simp [bx,ab.b9]
 | cons t ts ih=>simp only [qt] at bB;exact (qt _ _).2 ⟨bB.1.dX a _,ih bB.2 _⟩
lemma wZ {n:ℕ} (a:Fin (n+1)) (awr:List (ab (n+1))) (ha:a∉(awH awr).map ai) :awH (b9 a awr ha) =
   az.cZ a (awH awr):=by
 induction awr with
 | nil=>rfl
 | cons t ts ih=>simp only [b9,aaU,qs,ih,az.amS]
lemma e1 {n:ℕ} (a:Fin (n+1)) (awr:List (ab (n+1))) (ha:a∉(awH awr).map ai) :(((aI (b9 a awr ha)).map ai).map (az.jX a)) =
   (aI awr).map ai:=by
 induction awr with
 | nil=>rfl
 | cons t ts ih=>simp only [b9,afH,alg,uQ,ih]
lemma wx {n:ℕ} (a:Fin (n+1)) (awr:List (ab (n+1))) (ha:a∉(awH awr).map ai) :(aI (b9 a awr ha)).length =
    (aI awr).length:=by simpa using aw9 List.length (e1 a awr ha)
lemma rD {n:ℕ} (a:Fin (n+1)) (awr:List (ab (n+1))) (ha:a∉(awH awr).map ai) :(c9 (b9 a awr ha)).map (az.jX a) =
   c9 awr:=by
 induction awr with
 | nil=>rfl
 | cons t ts ih=>simp only [b9,xz,alg,ug,ih]
lemma iV {n:ℕ} (a:Fin (n+1)) (awr:List (ab (n+1))) (ha:a∉(awH awr).map ai) :(aQ (b9 a awr ha)).map (az.jX a) =
   aQ awr:=by
 induction awr with
 | nil=>rfl
 | cons t ts ih=>simp only [b9,ak6,alg,uh,ih]
lemma IsSeparated.b9 {n:ℕ} (a:Fin (n+1)) (awr:List (ab (n+1))) (ha:a∉(awH awr).map ai) (bF:IsSeparated awr) :
  IsSeparated (b9 a awr ha):=by rw [IsSeparated,aq0] at *;rw [←e1 a awr ha,←rD a awr ha] at bF;exact fun e h1 h2=>bF (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)
lemma ev {n:ℕ} (awr:List (ab n)) (a:Fin n) :a∈(awH awr).map ai ↔ a∈(aI awr).map ai ∨
    a∈c9 awr:=by
 induction awr with
 | nil=>simp
 | cons t _ ih=>cases t<;>simp [ih,or_assoc,or_left_comm]
lemma mP {n:ℕ} (token:ab n) (a:Fin n) (ha:a∉token.dD) :(token.aws.map ai).count a =
   (token.dr.map ai).count a:=by cases token<;>simp_all [atY]
lemma mq {n:ℕ} (awr:List (ab n)) (a:Fin n) (ha:a∉c9 awr) :((awH awr).map ai).count a =
   ((aI awr).map ai).count a:=by induction awr<;>simp_all [mP]
lemma uZ {α:Type*} {lists awv:List (List α)} (dS:lists.IsRotated awv) :
  lists.flatten.IsRotated awv.flatten:=by obtain ⟨k,rfl⟩:=dS;nth_rw 1 [←avL (k % lists.length) lists];simp only [avc,List.flatten_append];exact aaE
lemma iE {n:ℕ} {awr awv:List (ab n)} (dS:awr.IsRotated awv) :(awH awr).IsRotated (awH awv):=uZ (dS.map aws)
lemma y1 {n:ℕ} {awr awv:List (ab n)} (dS:awr.IsRotated awv) :(c9 awr).IsRotated (c9 awv):=uZ (dS.map dD)
lemma jh {n:ℕ} {awr awv:List (ab n)} (dS:awr.IsRotated awv) :(aQ awr).IsRotated (aQ awv):=uZ (dS.map i2)
lemma td {n:ℕ} {awr awv:List (ab n)} (dS:awr.IsRotated awv) :((aI awr).map ai).IsRotated ((aI awv).map ai):=(uZ (dS.map dr)).map ai
lemma IsSeparated.ia {n:ℕ} {awr awv:List (ab n)} (bF:IsSeparated awr) (dS:awr.IsRotated awv) :
  IsSeparated awv:=fun _ h1 h2=>bF ((td dS).perm.mem_iff.mpr h1) ((y1 dS).perm.mem_iff.mpr h2)
lemma IsSeparated.aeJ {n:ℕ} {awr awv:List (ab n)} (bF:IsSeparated awr) (q4:awr.Perm awv) :
  IsSeparated awv:=fun _ h1 h2=>bF (((q4.map dr).flatten.map ai).mem_iff.mpr h1) ((q4.map dD).flatten.mem_iff.mpr h2)
lemma aeb {n:ℕ} {awr awv:List (ab n)} (q4:awr.Perm awv) :(aQ awr).Perm (aQ awv):=(q4.map i2).flatten
lemma pK {n:ℕ} {awr awv:List (ab n)} (nodup:(aQ awr).Nodup) (q4:awr.Perm awv) :(aQ awv).Nodup:=(aeb q4).nodup_iff.mp nodup
lemma pc {n:ℕ} {awr awv:List (ab n)} (eT:aQ awr≠[]) (q4:awr.Perm awv) :
  aQ awv≠[]:=fun h=>eT (List.Perm.eq_nil (h▸aeb q4))
lemma aeK {n:ℕ} {awr awv:List (ab n)} (q4:awr.Perm awv) :(aI awv).length = (aI awr).length:=(q4.map dr).flatten.length_eq.symm
lemma oM {n:ℕ} (a:Fin (n+1)) (awr:List (ab (n+1))) (ha:a∉(awH awr).map ai) (nodup:(aQ awr).Nodup) :(aQ (b9 a awr ha)).Nodup:=List.Nodup.of_map (az.jX a) (by rw [iV]; exact nodup)
lemma IsSeparated.iX {n:ℕ} {awr:List (ab n)} (bF:IsSeparated awr) (a:Fin n) (ha:a∈(aI awr).map ai) :a∉c9 awr:=fun h=>bF ha h
@[simp]
lemma atP {n:ℕ} (aws:List (ad (Fin n))) :
  awH (qu aws)=aws:=by induction aws<;>simp_all [qu]
@[simp]
lemma arS {n:ℕ} (aws:List (ad (Fin n))) :
  aI (qu aws)=aws:=by induction aws<;>simp_all [qu]
@[simp]
lemma arl {n:ℕ} (aws:List (ad (Fin n))) :
  c9 (qu aws)=[]:=by induction aws<;>simp_all [qu]
@[simp]
lemma arm {n:ℕ} (aws:List (ad (Fin n))) :
  aQ (qu aws)=[]:=by induction aws<;>simp_all [qu]
@[simp]
lemma atl {n:ℕ} (awx:List (bp n)) :awH (akq awx) =
   bp.a2 awx:=by induction awx<;>simp_all [akq]
@[simp]
lemma aqS {n:ℕ} (awx:List (bp n)) :
  aI (akq awx)=[]:=by induction awx<;>simp_all [akq]
lemma nf {n:ℕ} (awr:List (ab n)) (awS awR:List (ad (Fin n))) (aL:ad (Fin n)) (jq :aI awr=awS++aL::awR) :∃ gY gO,awr=gY++.awB aL::gO ∧ aI gY=awS ∧
    aI gO=awR:=by
 induction awr generalizing awS with
 | nil=>simp at jq
 | cons t ts ih=>
  rcases t with d | b | b
  ·rcases awS with _ | ⟨x,l⟩
   ·simp at jq;obtain ⟨rfl,h⟩:=jq;exact ⟨[],ts,rfl,rfl,h⟩
   ·simp at jq;obtain ⟨rfl,h⟩:=jq;obtain ⟨L,R,rfl,rfl,rfl⟩:=ih l h;exact ⟨.awB d::L,R,rfl,rfl,rfl⟩
  all_goals
   obtain ⟨L,R,rfl,rfl,rfl⟩:=ih awS (by simpa using jq)
   exact ⟨_::L,R,rfl,rfl,rfl⟩
lemma w0 {n:ℕ} (awr:List (ab n)) (awS awR:List (ad (Fin n))) (jq:aI awr=awS++awR) :∃ gY gO,awr=gY++gO ∧ aI gY=awS ∧
    aI gO=awR:=by
 induction awr generalizing awS with
 | nil=>simp at jq;obtain ⟨rfl,rfl⟩:=jq;exact ⟨[],[],rfl,rfl,rfl⟩
 | cons t ts ih=>
  rcases t with d | b | b
  ·rcases awS with _ | ⟨x,l⟩
   ·exact ⟨[],_,rfl,rfl,by simpa using jq⟩
   ·simp at jq;obtain ⟨rfl,h⟩:=jq;obtain ⟨L,R,rfl,rfl,rfl⟩:=ih l h;exact ⟨.awB d::L,R,rfl,rfl,rfl⟩
  all_goals
   obtain ⟨L,R,rfl,rfl,rfl⟩:=ih awS (by simpa using jq)
   exact ⟨_::L,R,rfl,rfl,rfl⟩
lemma uR {n:ℕ} (awr:List (ab n)) {awv:List (ad (Fin n))} (dS:(aI awr).IsRotated awv) :∃ akL,awr.IsRotated akL ∧
    aI akL=awv:=by obtain ⟨k,rfl⟩:=dS;obtain ⟨L,R,ht,h1,h2⟩:=w0 awr _ _ (avL (k % (aI awr).length) _).symm;exact ⟨R++L,ht▸aaE,by rw [aks,h1,h2,avc]⟩
lemma ac6 {n:ℕ} (awr:List (ab n)) (aL:ad (Fin n)) (remainder:List (ad (Fin n))) (dS :(aI awr).IsRotated (aL::remainder)) :∃ jH,awr.IsRotated (.awB aL::jH) ∧
   aI jH=remainder:=by
 obtain ⟨T,hT,hr⟩:=uR awr dS;obtain ⟨L,R,rfl,hL,rfl⟩:=nf T [] remainder aL (by simpa using hr)
 exact ⟨R++L,hT.trans (aaE (l:=L) (l':=.awB aL::R)),by simp [hL]⟩
structure atQ {n:ℕ}
  (awr:List (ab n))
  (awS awR:List (ad (Fin n))) where
 gY:List (ab n)
 gO:List (ab n)
 y2:awr=gY++gO
 q5:aI gY=awS
 r9:aI gO=awR
structure amh {n:ℕ}
  (awr:List (ab n))
  (awS awR:List (ad (Fin n)))
  (aL:ad (Fin n)) where
 gY:List (ab n)
 gO:List (ab n)
 y2 :
  awr=gY++.awB aL::gO
 q5:aI gY=awS
 r9:aI gO=awR
def rm {n:ℕ}
  (awr:List (ab n))
  (awS awR:List (ad (Fin n)))
  (aL:ad (Fin n))
  (jq :
   aI awr=awS++aL::awR) :
  amh awr awS awR aL:=by
 let nS:=
  nf
   awr awS awR aL jq
 let gY:=Classical.choose nS;let alL:=aix nS;let gO:=Classical.choose alL;let properties:=aix alL
 exact
  {gY:=gY
   gO:=gO
   y2:=properties.1
   q5:=properties.2.1
   r9:=properties.2.2}
structure akt {n:ℕ}
  (awr:List (ab n))
  (aL:ad (Fin n))
  (remainder:List (ad (Fin n))) where
 jH:List (ab n)
 bH :
  awr.IsRotated (.awB aL::jH)
 kF :
  aI jH=remainder
def rE {n:ℕ}
  (awr:List (ab n))
  (aL:ad (Fin n))
  (remainder:List (ad (Fin n)))
  (dS :
   (aI awr).IsRotated (aL::remainder)) :
  akt awr aL remainder:=by
 let nS:=
  ac6
   awr aL remainder dS
 let jH:=Classical.choose nS;let properties:=aix nS
 exact
  {jH:=jH
   bH:=properties.1
   kF:=properties.2}
@[simp]
lemma aqT {n:ℕ} (awr:List (ab n)) :awH (dR awr) =
   a8 (awH awr):=by induction awr<;>simp_all [dR,a8]
@[simp]
lemma adP {n:ℕ} (awr:List (ab n)) :aI (dR awr) =
   a8 (aI awr):=by induction awr<;>simp_all [dR,a8]
@[simp]
lemma anT {n:ℕ} (awr:List (ab n)) :c9 (dR awr) =
   (c9 awr).reverse:=by induction awr<;>simp_all [dR]
lemma qN {n:ℕ} (awr:List (ab n)) :(aQ (dR awr)).Perm
   (aQ awr):=by
 induction awr with
 | nil=>exact .refl []
 | cons t ts ih=>simpa [dR,aQ,List.flatMap] using (ih.append t.afF).trans List.perm_append_comm
@[simp]
lemma atm {n m:ℕ} (e:Fin n ≃ Fin m) (awr:List (ab n)) :awH (awr.map (mapEquiv e)) =
   (awH awr).map (ad.mapEquiv e):=by induction awr<;>simp [*]
@[simp]
lemma aqU {n m:ℕ} (e:Fin n ≃ Fin m) (awr:List (ab n)) :aI (awr.map (mapEquiv e)) =
   (aI awr).map (ad.mapEquiv e):=by induction awr<;>simp [*]
end ab
end Pairing
end q3
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
open au
namespace q3
namespace Pairing
lemma amT {n} {awr:List (ab n)} {L} (r:awr.IsRotated L) (awA:(aE.aD (ab.awH awr)).af) (x):((ab.awH L).map ai).count x≤2:=by have:=awA.2.2.2 x;rw [aE.l9,((ab.iE r).map ai).perm.count_eq] at this;omega
structure bd {n:ℕ}
  (awr:List (ab n)) where
 awA :
  (aE.aD (ab.awH awr)).af
 bF:ab.IsSeparated awr
 bB:ab.bx awr
 bZ :
  (ab.aQ awr).Nodup
namespace bd
lemma qu {n:ℕ} (aws:List (ad (Fin n))) (awA:(aE.aD aws).af) :
  bd (ab.qu aws) where
 awA:=by simpa
 bF:=by simp [ab.IsSeparated]
 bB:=ab.akr aws
 bZ:=by simp
lemma oN {n:ℕ} {awr:List (ab n)} (aw1:bd awr) :k9
   (ab.aI awr):=by intro c d;rw [←ab.mq awr c (aq0.mp aw1.bF d ·)];simpa using aw1.awA.2.2.2 c
end bd
def aZ.awW {n:ℕ} {aws:List (ad (Fin n))} :aZ aws→bp n
 | .awt a awX=>.awt a awX.aw0
 | .bG a awX=>.bG a awX.aw0
 | .awI a b _=>.awI a b
namespace aZ
def dD {n:ℕ} {aws:List (ad (Fin n))} (feature:aZ aws) :List (Fin n):=feature.awW.edges
lemma ajD {n:ℕ} {aws:List (ad (Fin n))} (feature:aZ aws) :
  feature.dD≠[]:=by
 cases feature<;>
  simp [dD,awW,bp.edges]
lemma aku {n:ℕ} {aws:List (ad (Fin n))} (feature:aZ aws) :
  feature.dD.Nodup:=by rcases feature with _ | _ | ⟨_,_,c⟩<;>simp [dD,awW,bp.edges];exact c.ajC
lemma y3 {n:ℕ} {aws:List (ad (Fin n))} (feature:aZ aws) :feature.dD.Disjoint
   (feature.dr.map ai):=by rcases feature with ⟨_,⟨⟩⟩ | ⟨_,⟨⟩⟩ | ⟨_,_,⟨⟩⟩<;>simp_all [dD,awW,bp.edges,dr,ew]
lemma aeL {n:ℕ} {aws:List (ad (Fin n))} (feature:aZ aws) :
  ∀ e∈feature.dD,e∈aws.map ai:=by intro e he;rcases feature with ⟨_,d⟩ | ⟨_,d⟩ | ⟨_,_,d⟩<;>rw [(d.bH.map ai).perm.mem_iff]<;>simp [dD,awW,bp.edges] at he<;>rcases he with rfl | rfl<;>simp
end aZ
inductive bS {n:ℕ}
  (awr:List (ab n))
 | awt (a:Fin n)
   (awX :gg (ab.aI awr) a)
   (dz:List (ab n))
   (bH :awr.IsRotated (.awB (aL a awX.aw0) ::dz))
   (kF :ab.aI dz = awX.remainder)
 | bG (a:Fin n)
   (awX :dC (ab.aI awr) a)
   (bn dz :List (ab n))
   (bH :awr.IsRotated (.awB (aL a awX.aw0) ::bn ++ .awB (aL a awX.aw0) ::dz))
   (fQ :ab.aI bn = awX.hJ)
   (kF :ab.aI dz = awX.remainder)
 | awI (a b:Fin n)
   (awX :d5 (ab.aI awr) a b)
   (md jZ hD dz :List (ab n))
   (bH :awr.IsRotated (.awB (.awP a) ::md ++ .awB (aL b awX.dQ) ::jZ ++ .awB (.awQ a) ::hD ++ .awB (aL b (!awX.dQ)) ::dz))
   (as2 :ab.aI md = awX.r8)
   (asb :ab.aI jZ = awX.lF)
   (aqy :ab.aI hD = awX.g6)
   (kF :ab.aI dz = awX.remainder)
namespace bS
def gu {n:ℕ} {awr:List (ab n)} :bS awr → aZ (ab.aI awr)
 | .awt a awX _ _ _=>.awt a awX
 | .bG a awX _ _ _ _ _=>.bG a awX
 | .awI a b awX _ _ _ _ _ _ _ _ _=>.awI a b awX
def aw {n:ℕ} {awr:List (ab n)} :bS awr → List (ab n)
 | dH@(.awt _ _ dz _ _)=>.cA dH.gu.awW ::dz
 | .bG a awX bn
   dz _ _ _=>.b0 (.bG a awX.aw0) ::ab.dR dz ++ bn
 | .awI a b _ md
   jZ hD
   dz _ _ _ _ _=>.b0 (.awI a b) ::dz++hD ++ jZ++md
def lift {n:ℕ} {awr:List (ab n)} (feature :aZ (ab.aI awr)) :
  bS awr:=by
 cases feature with
 | awt a awX=>
   let ap5:=
    ab.rE
     awr (aL a awX.aw0) awX.remainder
     awX.bH
   exact .awt a awX ap5.jH
    ap5.bH ap5.kF
 | bG a awX=>
   have arT :
     (ab.aI awr).IsRotated
      (aL a awX.aw0 ::(awX.hJ ++
        aL a awX.aw0::awX.remainder)):=by simpa only [apQ,ad7] using awX.bH
   let sw:=
    ab.rE
     awr (aL a awX.aw0)
     (awX.hJ ++ aL a awX.aw0::awX.remainder)
     arT
   let aw8:=
    ab.rm
     sw.jH awX.hJ
     awX.remainder (aL a awX.aw0)
     sw.kF
   have alM :
     awr.IsRotated
      (.awB (aL a awX.aw0) ::aw8.gY ++ .awB (aL a awX.aw0) ::
       aw8.gO):=by have dS:=sw.bH;rw [aw8.y2] at dS;simpa only [apQ,ad7] using dS
   exact .bG a awX aw8.gY
    aw8.gO alM
    aw8.q5 aw8.r9
 | awI a b awX=>
   have arT :
     (ab.aI awr).IsRotated
      (.awP a ::(awX.r8 ++ aL b awX.dQ ::awX.lF ++ .awQ a ::awX.g6 ++ aL b (!awX.dQ) ::
        awX.remainder)):=by simpa only [apQ,ad7] using awX.bH
   let sw:=
    ab.rE
     awr (.awP a)
     (awX.r8 ++ aL b awX.dQ ::awX.lF ++ .awQ a ::awX.g6 ++ aL b (!awX.dQ) ::awX.remainder)
     arT
   let ajE:=
    ab.rm
     sw.jH awX.r8
     (awX.lF ++ .awQ a ::awX.g6 ++ aL b (!awX.dQ) ::awX.remainder)
     (aL b awX.dQ)
     (by
      simpa only [apQ,ad7] using sw.kF)
   let abV:=
    ab.rm
     ajE.gO awX.lF
     (awX.g6 ++ aL b (!awX.dQ) ::awX.remainder)
     (.awQ a)
     (by
      simpa only [apQ,ad7] using ajE.r9)
   let q6:=
    ab.rm
     abV.gO awX.g6
     awX.remainder
     (aL b (!awX.dQ))
     abV.r9
   have alM :
     awr.IsRotated
      (.awB (.awP a) ::ajE.gY ++ .awB (aL b awX.dQ) ::abV.gY ++ .awB (.awQ a) ::q6.gY ++ .awB (aL b (!awX.dQ)) ::
       q6.gO):=by have dS:=sw.bH;rw [ajE.y2,abV.y2,q6.y2] at dS;simpa only [apQ,ad7] using dS
   exact .awI a b awX ajE.gY
    abV.gY q6.gY
    q6.gO alM
    ajE.q5 abV.q5
    q6.q5
    q6.r9
lemma w1 {n:ℕ} {awr:List (ab n)} (dH:bS awr) :ab.aI dH.aw =
   dH.gu.dr:=by cases dH<;>simp_all [aw,gu,aZ.dr]
lemma dY {n:ℕ} {awr:List (ab n)} (dH:bS awr) (bB:ab.bx awr) :
  ab.bx dH.aw:=by
 cases dH with
 | awt _ _ _ j | bG _ _ _ _ j | awI _ _ _ _ _ _ _ j=>have d:=bB.ia j;simp [ab.bx] at d;simp [ab.bx,aw,ab.dR,gu,aZ.awW];grind [ab.kf.inverse]
lemma zF {n:ℕ} {awr:List (ab n)} (dH:bS awr) (e:Fin n) :e∈ab.c9 dH.aw ↔ e∈dH.gu.dD ∨
    e∈ab.c9 awr:=by
 cases dH with
 | awt _ _ _ d | bG _ _ _ _ d | awI _ _ _ _ _ _ _ d=>rw [(ab.y1 d).perm.mem_iff];simp [aw,gu,aZ.dD,aZ.awW,bp.edges,ah.edges];try tauto
lemma sx {n:ℕ} {awr:List (ab n)} (dH:bS awr) :(ab.aQ dH.aw).Perm (dH.gu.dD ++
     ab.aQ awr):=by
 cases dH with
 | awt _ _ _ k | bG _ _ _ _ k | awI _ _ _ _ _ _ _ k=>
  refine auC.2 fun x=>?_
  have:=(ab.jh k).perm.count_eq x;simp [aw,gu,aZ.dD,aZ.awW,bp.edges,ah.names,aoP,fun l=>(ab.qN l).count_eq x] at this ⊢
  omega
lemma rn {n:ℕ} {awr:List (ab n)} (dH:bS awr) :ab.aQ dH.aw≠[]:=fun d=>dH.gu.ajD (List.append_eq_nil_iff.1 (d▸dH.sx).symm.eq_nil).1
lemma da {n:ℕ} {awr:List (ab n)} (dH:bS awr) (bF:ab.IsSeparated awr) (nodup :(ab.aQ awr).Nodup) :(ab.aQ
   dH.aw).Nodup:=by refine dH.sx.nodup_iff.2 (auA.2 ⟨dH.gu.aku,nodup,?_⟩);rintro b f _ e rfl;exact aq0.1 bF (dH.gu.aeL b f) ((ab.e9 awr b).1 e)
lemma ei {n:ℕ} {awr:List (ab n)} (dH:bS awr) (bF:ab.IsSeparated awr) :
  ab.IsSeparated dH.aw:=by rw [ab.IsSeparated,aq0];intro e d b;simp only [dH.w1] at d;rcases (dH.zF e).1 b with f | g;exacts [aq0.1 dH.gu.y3 f d,aq0.1 bF (dH.gu.ac4 e d) g]
def xO {n:ℕ}
  {awr:List (ab n)}
  (dH:bS awr)
  (bF:ab.IsSeparated awr) :
  aZ
   (ab.awH awr):=by
 cases dH with
 | awt a awX dz bH rF=>
   have kG:=
    bF.ia bH
   have ac7 :
     a ∈
      (ab.aI
       (.awB (aL a awX.aw0) ::
        dz)).map ai:=by
    simp
   have p0:=
    kG.iX
     a ac7
   refine .awt a
    {aw0:=awX.aw0
     remainder:=ab.awH dz
     bH:=?_
     gf:=?_}
   ·simpa only [ab.aaU,
     ab.aa4,
     avM] using
     ab.iE bH
   ·rw [ab.ev]
    simp only [not_or]
    refine ⟨?_,?_⟩
    ·simpa only [rF] using
      awX.gf
    ·intro ha
     apply p0
     simpa using ha
 | bG a awX bn dz
   bH bN rF=>
   have kG:=
    bF.ia bH
   have ac7 :
     a ∈
      (ab.aI
       (.awB (aL a awX.aw0) ::
        bn ++
        .awB (aL a awX.aw0) ::
        dz)).map ai:=by
    simp
   have p0:=
    kG.iX
     a ac7
   refine .bG a
    {aw0:=awX.aw0
     hJ:=ab.awH bn
     remainder:=ab.awH dz
     bH:=?_
     kS:=?_
     gf:=?_}
   ·simpa only [ab.aaU,
     ab.aa4,
     ab.akK,
     avM,au5,
     apQ,
     ad7] using
     ab.iE bH
   ·rw [ab.ev]
    simp only [not_or]
    refine ⟨?_,?_⟩
    ·simpa only [bN] using
      awX.kS
    ·intro ha
     apply p0
     simp only [ab.xz,
      ab.zV,
      au5,
      ab.abU,
      awd]
     exact Or.inl ha
   ·rw [ab.ev]
    simp only [not_or]
    refine ⟨?_,?_⟩
    ·simpa only [rF] using
      awX.gf
    ·intro ha
     apply p0
     simp only [ab.xz,
      ab.zV,
      au5,
      ab.abU,
      awd]
     exact Or.inr ha
 | awI a b awX md jZ
   hD dz bH
   ap6 amw aiy rF=>
   have kG:=
    bF.ia bH
   have ac7 :
     a ∈
      (ab.aI
       (.awB (.awP a) ::
        md ++
        .awB (aL b awX.dQ) ::
        jZ ++
        .awB (.awQ a) ::
        hD ++
        .awB (aL b (!awX.dQ)) ::
        dz)).map ai:=by
    simp
   have arU :
     b ∈
      (ab.aI
       (.awB (.awP a) ::
        md ++
        .awB (aL b awX.dQ) ::
        jZ ++
        .awB (.awQ a) ::
        hD ++
        .awB (aL b (!awX.dQ)) ::
        dz)).map ai:=by
    simp
   have p0:=
    kG.iX
     a ac7
   have aeY:=
    kG.iX
     b arU
   have asy:a∉ab.c9 md:=by
    intro ha; exact p0 (by simp [ha])
   have ap7:a∉ab.c9 jZ:=by
    intro ha; exact p0 (by simp [ha])
   have amU :
     a ∉
      ab.c9
       hD:=by
    intro ha; exact p0 (by simp [ha])
   have aqV:a∉ab.c9 dz:=by
    intro ha; exact p0 (by simp [ha])
   have asz:b∉ab.c9 md:=by
    intro hb; exact aeY (by simp [hb])
   have ap8:b∉ab.c9 jZ:=by
    intro hb; exact aeY (by simp [hb])
   have amV :
     b ∉
      ab.c9
       hD:=by
    intro hb; exact aeY (by simp [hb])
   have aqW:b∉ab.c9 dz:=by
    intro hb; exact aeY (by simp [hb])
   refine .awI a b
    {dQ:=awX.dQ
     r8:=ab.awH md
     lF:=ab.awH jZ
     g6:=
      ab.awH hD
     remainder:=ab.awH dz
     bH:=?_
     ajC:=awX.ajC
     agz:=?_
     ac3:=?_
     yX:=?_
     ad9:=?_
     aaq:=?_
     wv:=?_
     su:=?_
     xx:=?_}
   ·simpa only [ab.aaU,
     ab.aa4,
     ab.akK,
     avM,au5,
     apQ,
     ad7] using
     ab.iE bH
   all_goals
    rw [ab.ev]
    simp only [not_or]
   ·exact ⟨by simpa only [ap6] using
     awX.agz,asy⟩
   ·exact ⟨by simpa only [amw] using
     awX.ac3,ap7⟩
   ·exact ⟨by simpa only [aiy] using
     awX.yX,amU⟩
   ·exact ⟨by simpa only [rF] using
     awX.ad9,aqV⟩
   ·exact ⟨by simpa only [ap6] using
     awX.aaq,asz⟩
   ·exact ⟨by simpa only [amw] using
     awX.wv,ap8⟩
   ·exact ⟨by simpa only [aiy] using
     awX.su,amV⟩
   ·exact ⟨by simpa only [rF] using
     awX.xx,aqW⟩
lemma te {n:ℕ}
  {awr:List (ab n)}
  (dH:bS awr)
  (bF:ab.IsSeparated awr) :
  (dH.xO bF).awW.aws ++
    (dH.xO bF).dr =
   ab.awH dH.aw:=by
 cases dH<;>simp [xO,aw,gu,aZ.awW,aZ.dr,bp.aws,ah.aws]
end bS
structure ej {n:ℕ}
  (awr:List (ab (n+1))) where
 awY:Fin (n+1)
 b8:Bool
 bb:List (ab (n+1))
 bH :
  awr.IsRotated
   (.awB (aL awY b8) ::.awB (aL awY (!b8)) ::bb)
namespace ej
def ap9 {n:ℕ} {awr:List (ab (n+1))} (awU:ej awr) :
  kq (ab.awH awr) where
 awY:=awU.awY
 tail:=ab.awH awU.bb
 b8:=awU.b8
 bH:=by
  have dS:=ab.iE awU.bH
  cases lh:awU.b8<;>
   simp only [aL,lh,awm,avZ,ab.aaU,ab.aa4,apQ,au5,os] at dS ⊢<;>
   exact dS
lemma pk {n:ℕ} {awr:List (ab (n+1))} (awU:ej awr) (awA :(aE.aD (ab.awH awr)).af) :awU.awY ∉ (ab.awH awU.bb).map ai:=awU.ap9.oU awA
lemma ai4 {n:ℕ} {awr:List (ab (n+1))} (awU:ej awr) (bF:ab.IsSeparated awr) :
  ab.IsSeparated awU.bb:=by have a:=bF.ia awU.bH;simp_all [ab.IsSeparated,aq0]
lemma acn {n:ℕ} {awr:List (ab (n+1))} (awU:ej awr) (nodup :(ab.aQ awr).Nodup) :
  (ab.aQ awU.bb).Nodup:=by simpa using (ab.jh awU.bH).nodup_iff.mp nodup
end ej
structure aB {n:ℕ}
  (awr:List (ab n)) where
 awY:Fin n
 b8:Bool
 bn:List (ab n)
 bb:List (ab n)
 bH :
  awr.IsRotated
   (.awB (aL awY b8) ::bn ++ .awB (aL awY (!b8)) ::bb)
 fQ :
  ab.aI bn=[]
namespace aB
def lift {n:ℕ}
  {awr:List (ab (n+1))}
  (awU :
   kq
    (ab.aI awr)) :
  aB awr:=by
 have jq :
   (ab.aI awr).IsRotated
    (aL awU.awY awU.b8 ::
     aL awU.awY (!awU.b8) ::
     awU.tail):=by
  cases lh:awU.b8<;>
   simpa [os,aL,lh] using
    awU.bH
 let sw:=
  ab.rE
   awr (aL awU.awY awU.b8)
   (aL awU.awY (!awU.b8) ::
    awU.tail)
   jq
 let aw8:=
  ab.rm
   sw.jH [] awU.tail
   (aL awU.awY (!awU.b8))
   (by simpa using sw.kF)
 have dS :
   awr.IsRotated
    (.awB
      (aL awU.awY awU.b8) ::
     aw8.gY ++
     .awB
      (aL awU.awY (!awU.b8)) ::
     aw8.gO):=by
  have h:=sw.bH;rw [aw8.y2] at h
  simpa only [apQ,
   ad7] using h
 exact
  {awY:=awU.awY
   b8:=awU.b8
   bn:=aw8.gY
   bb:=aw8.gO
   bH:=dS
   fQ:=aw8.q5}
def arV {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (ahv:awU.bn=[]) :
  ej awr where
 awY:=awU.awY
 b8:=awU.b8
 bb:=awU.bb
 bH:=by simpa [ahv] using awU.bH
lemma adQ {n:ℕ} {awr:List (ab n)} (awU:aB awr) (awA :(aE.aD (ab.awH awr)).af) :awU.awY ∉ (ab.awH awU.bn).map ai ∧ awU.awY ∉ (ab.awH awU.bb).map
     ai:=by have g:=amT awU.bH awA awU.awY;simp at g;exact ⟨fun d=>by have:=afp.2 d; omega,fun d=>by have:=afp.2 d; omega⟩
lemma fT {n:ℕ} {awr:List (ab n)} (awU:aB awr) :(ab.aI awr).length = 2 + (ab.aI
     awU.bb).length:=by have:=(ab.td awU.bH).perm.length_eq;simp [awU.fQ] at this;omega
end aB
structure dA {n:ℕ}
  (awr:List (ab n)) where
 awD:Fin n
 awZ:Fin n
 aq:Bool
 ay:Bool
 bb:List (ab n)
 bH :
  awr.IsRotated
   (.awB (aL awD aq) ::.cA (.awt awZ ay) ::.awB (aL awD (!aq)) ::bb)
namespace dA
def aqa {n:ℕ} {awr:List (ab n)} (closure:dA awr) :List (ad (Fin n)):=[aL closure.awD closure.aq,aL closure.awZ closure.ay,aL closure.awD (!closure.aq)]
def aw {n:ℕ} {awr:List (ab n)} (closure:dA awr) :List (ab n):=
 .b0 (.awt closure.awD closure.awZ closure.aq closure.ay) ::
  closure.bb
lemma zW {n:ℕ} {awr:List (ab n)} (closure:dA awr) :(ab.awH awr).IsRotated
   (ab.awH closure.aw):=by simpa [aw,aqa,ah.aws,eH,bp.aws,aL] using ab.iE closure.bH
lemma dY {n:ℕ} {awr:List (ab n)} (closure:dA awr) (bB:ab.bx awr) :
  ab.bx closure.aw:=by rw [aw,ab.qt];exact ⟨trivial,fun d c=>bB.ia closure.bH d (by simp [c])⟩
lemma ac8 {n:ℕ} {awr:List (ab n)} (closure:dA awr) (bF:ab.IsSeparated awr) (awA :(aE.aD (ab.awH awr)).af) :closure.awD ∉ (ab.awH closure.bb).map
    ai:=by
 have b:=(bF.ia closure.bH).iX closure.awD (by simp)
 have e:closure.awD≠closure.awZ:=fun k=>b (by simp [k,bp.edges])
 have f:=(closure.zW.map ai).perm.count_eq closure.awD;have d:=awA.2.2.2 closure.awD;simp [aw,ah.aws,eH,e.symm] at f d;exact fun g=>by have:=afp.mpr g; omega
lemma ei {n:ℕ} {awr:List (ab n)} (closure:dA awr) (bF:ab.IsSeparated awr) (awA :(aE.aD (ab.awH awr)).af) :
  ab.IsSeparated closure.aw:=by have:=bF.ia closure.bH;have:=closure.ac8 bF awA;simp_all [aw,ah.edges,bp.edges,ab.IsSeparated,aq0,ab.ev]
lemma da {n:ℕ} {awr:List (ab n)} (closure:dA awr) (bF:ab.IsSeparated awr) (awA :(aE.aD (ab.awH awr)).af) (nodup :(ab.aQ awr).Nodup) :(ab.aQ
   closure.aw).Nodup:=by have:=(ab.jh closure.bH).nodup_iff.mp nodup;have:=bF.ia closure.bH;have:=closure.ac8 bF awA;simp_all [aw,ah.names,bp.edges,ab.IsSeparated,aq0,ab.ev,←ab.e9]
end dA
structure dx {n:ℕ}
  (awr:List (ab n)) where
 awD:Fin n
 awZ:Fin n
 aq:Bool
 ay:Bool
 ax:List (ab n)
 cg:List (ab n)
 bH :
  awr.IsRotated
   (.awB (aL awD aq) ::.cA (.awt awZ ay) ::ax ++ .awB (aL awD (!aq)) ::cg)
 aiz :
  ab.aI ax=[]
 tU:awD≠awZ
 hE :
  awD ∉
   (ab.awH ax).map ai
 gP :
  awD ∉
   (ab.awH cg).map ai
namespace dx
def aw {n:ℕ} {awr:List (ab n)} (aw2:dx awr) :List (ab n):=
 .awB (aL aw2.awD aw2.aq) ::
  aw2.ax ++
  .cA (.awt aw2.awZ aw2.ay) ::
  .awB (aL aw2.awD (!aw2.aq)) ::
  aw2.cg
lemma fA {n:ℕ} {awr:List (ab n)} (aw2:dx awr) :awr.Perm aw2.aw:=aw2.bH.perm.trans (.cons _ List.perm_middle.symm)
lemma fH {n:ℕ} {awr:List (ab n)} (aw2:dx awr) :(ab.awH awr).IsRotated (nQ.b7 aw2.awD aw2.awZ aw2.aq aw2.ay (ab.awH aw2.ax)
    (ab.awH aw2.cg)):=by
 simpa [nQ.b7,bp.aws] using
   ab.iE aw2.bH
lemma jl {n:ℕ} {awr:List (ab n)} (aw2:dx awr) :ab.awH aw2.aw = nQ.ch aw2.awD aw2.awZ aw2.aq aw2.ay (ab.awH aw2.ax)
    (ab.awH aw2.cg):=by simp [aw,nQ.ch,bp.aws]
lemma ei {n:ℕ} {awr:List (ab n)} (aw2:dx awr) (bF:ab.IsSeparated awr) :ab.IsSeparated aw2.aw:=bF.aeJ aw2.fA
lemma dY {n:ℕ} {awr:List (ab n)} (aw2:dx awr) (bB:ab.bx awr) :ab.bx aw2.aw:=bB.aeJ aw2.fA
lemma da {n:ℕ} {awr:List (ab n)} (aw2:dx awr) (nodup :(ab.aQ awr).Nodup) :(ab.aQ aw2.aw).Nodup:=
 ab.pK
  nodup aw2.fA
def cd {n:ℕ} {awr:List (ab n)} (aw2:dx awr) :
  aB aw2.aw where
 awY:=aw2.awD
 b8:=aw2.aq
 bn:=
  aw2.ax ++
   [.cA (.awt aw2.awZ aw2.ay)]
 bb:=aw2.cg
 bH:=by
  simpa [aw,ad7] using
   (afs aw2.aw)
 fQ:=by simp [aw2.aiz]
end dx
structure cy {n:ℕ}
  (awr:List (ab n)) where
 a1:Fin n
 awD:Fin n
 awZ:Fin n
 aO:Bool
 aq:Bool
 ay:Bool
 ax:List (ab n)
 cg:List (ab n)
 bH :
  awr.IsRotated
   (.awB (aL a1 aO) ::.b0 (.awt awD awZ aq ay) ::ax ++ .awB (aL a1 (!aO)) ::cg)
 tU:awD≠awZ
 nu:awD≠a1
 hE :
  awD ∉
   (ab.awH ax).map ai
 gP :
  awD ∉
   (ab.awH cg).map ai
namespace cy
def aw {n:ℕ} {awr:List (ab n)} (awV:cy awr) :List (ab n):=
 .b0 (.awt awV.awD awV.awZ awV.aq awV.ay) ::
  .awB (aL awV.a1 awV.aO) ::
  awV.ax ++
  .awB (aL awV.a1 (!awV.aO)) ::
  awV.cg
lemma fA {n:ℕ} {awr:List (ab n)} (awV:cy awr) :awr.Perm awV.aw:=awV.bH.perm.trans (.swap _ _ _)
lemma fH {n:ℕ} {awr:List (ab n)} (awV:cy awr) :(ab.awH awr).IsRotated
   (if awV.aq then
    gq.hZ awV.a1 awV.awD awV.awZ awV.aO awV.ay (ab.awH awV.ax) (ab.awH awV.cg)
   else
    gq.b7 awV.a1 awV.awD awV.awZ awV.aO awV.ay (ab.awH awV.ax)
     (ab.awH awV.cg)):=by cases b:awV.aq<;>simpa [b,gq.b7,gq.hZ,ah.aws] using ab.iE awV.bH
lemma jl {n:ℕ} {awr:List (ab n)} (awV:cy awr) :ab.awH awV.aw =
   if awV.aq then
    gq.h9 awV.a1 awV.awD awV.awZ awV.aO awV.ay (ab.awH awV.ax) (ab.awH awV.cg)
   else
    gq.ch awV.a1 awV.awD awV.awZ awV.aO awV.ay (ab.awH awV.ax)
     (ab.awH awV.cg):=by
 cases a:awV.aq<;>
  simp [aw,a,gq.ch,gq.h9,ah.aws]
lemma ei {n:ℕ} {awr:List (ab n)} (awV:cy awr) (bF:ab.IsSeparated awr) :ab.IsSeparated awV.aw:=bF.aeJ awV.fA
lemma dY {n:ℕ} {awr:List (ab n)} (awV:cy awr) (bB:ab.bx awr) :ab.bx awV.aw:=bB.aeJ awV.fA
lemma da {n:ℕ} {awr:List (ab n)} (awV:cy awr) (nodup :(ab.aQ awr).Nodup) :(ab.aQ awV.aw).Nodup:=
 ab.pK
  nodup awV.fA
end cy
structure cz {n:ℕ}
  (awr:List (ab n)) where
 a1:Fin n
 awD:Fin n
 aO:Bool
 aq:Bool
 ax:List (ab n)
 cg:List (ab n)
 bH :
  awr.IsRotated
   (.awB (aL a1 aO) ::.b0 (.bG awD aq) ::ax ++ .awB (aL a1 (!aO)) ::cg)
 nu:awD≠a1
 hE :
  awD ∉
   (ab.awH ax).map ai
 gP :
  awD ∉
   (ab.awH cg).map ai
 kT :
  a1 ∉
   (ab.awH ax).map ai
 kg :
  a1 ∉
   (ab.awH cg).map ai
namespace cz
def aw {n:ℕ} {awr:List (ab n)} (awV:cz awr) :List (ab n):=
 .b0 (.bG awV.a1 awV.aO) ::
  .awB
   (aL awV.awD (!awV.aq)) ::
  awV.ax ++
  .awB
   (aL awV.awD awV.aq) ::
  ab.dR
   awV.cg
lemma fH {n:ℕ} {awr:List (ab n)} (awV:cz awr) :(ab.awH awr).IsRotated (hC.b7 awV.a1 awV.awD awV.aO awV.aq (ab.awH awV.ax) (ab.awH
     awV.cg)):=by simpa [hC.b7,ah.aws] using ab.iE awV.bH
lemma jl {n:ℕ} {awr:List (ab n)} (awV:cz awr) :ab.awH awV.aw = hC.ch awV.a1 awV.awD awV.aO awV.aq (ab.awH awV.ax) (ab.awH
     awV.cg):=by simp [aw,hC.ch,ah.aws]
lemma dY {n:ℕ} {awr:List (ab n)} (awV:cz awr) (bB:ab.bx awr) :
  ab.bx awV.aw:=by
 have e:=bB.ia awV.bH;have:=ab.bx.dR (awr:=awV.cg) fun b a=>e b (by simp [a])
 simp_all [ab.bx,aw,or_imp,forall_and]
lemma ei {n:ℕ} {awr:List (ab n)} (awV:cz awr) (bF:ab.IsSeparated awr) :
  ab.IsSeparated awV.aw:=by have:=bF.ia awV.bH;have:=awV.9;have:=awV.10;have:=awV.11;have:=awV.12;have:=awV.8;simp_all [ab.IsSeparated,aq0,aw,ah.edges,ab.adP,ew,ab.ev];grind
lemma da {n:ℕ} {awr:List (ab n)} (awV:cz awr) (nodup :(ab.aQ awr).Nodup) :(ab.aQ
   awV.aw).Nodup:=by have p:=ab.qN awV.cg;have:=(ab.jh awV.bH).nodup_iff.mp nodup;have:=awV.11;have:=awV.12;simp_all [aw,ah.names,ab.ev,←ab.e9,auA,p.nodup_iff,p.mem_iff]
end cz
structure cP {n:ℕ}
  (awr:List (ab n)) where
 a1:Fin n
 aw7:Fin n
 awE:Fin n
 aO:Bool
 ax:List (ab n)
 cg:List (ab n)
 bH :
  awr.IsRotated
   (.awB (aL a1 aO) ::.b0 (.awI aw7 awE) ::ax ++ .awB (aL a1 (!aO)) ::cg)
 lH:aw7≠awE
 aeM:aw7≠a1
 ac9:awE≠a1
 wy :
  aw7 ∉
   (ab.awH ax).map ai
 vx :
  aw7 ∉
   (ab.awH cg).map ai
 vy :
  awE ∉
   (ab.awH ax).map ai
 ui :
  awE ∉
   (ab.awH cg).map ai
 kT :
  a1 ∉
   (ab.awH ax).map ai
 kg :
  a1 ∉
   (ab.awH cg).map ai
namespace cP
def aw {n:ℕ} {awr:List (ab n)} (awV:cP awr) :List (ab n):=
 .b0 (.awI awV.aw7 awV.awE) ::
  .awB
   (aL awV.a1 awV.aO) ::
  awV.ax ++
  .awB
   (aL awV.a1 (!awV.aO)) ::
  awV.cg
lemma fA {n:ℕ} {awr:List (ab n)} (awV:cP awr) :awr.Perm awV.aw:=awV.bH.perm.trans (.swap _ _ _)
lemma fH {n:ℕ} {awr:List (ab n)} (awV:cP awr) :(ab.awH awr).IsRotated (iW.b7 awV.a1 awV.aw7 awV.awE awV.aO (ab.awH awV.ax) (ab.awH
     awV.cg)):=by cases b:awV.aO<;>simpa [iW.b7,iW.eE,iW.hZ,b,ah.aws,aL] using ab.iE awV.bH
lemma jl {n:ℕ} {awr:List (ab n)} (awV:cP awr) :ab.awH awV.aw = iW.ch awV.a1 awV.aw7 awV.awE awV.aO (ab.awH awV.ax) (ab.awH
     awV.cg):=by
 cases a:awV.aO<;>
  simp [aw,iW.ch,iW.d7,iW.h9,a,ah.aws,aL]
lemma ei {n:ℕ} {awr:List (ab n)} (awV:cP awr) (bF:ab.IsSeparated awr) :ab.IsSeparated awV.aw:=bF.aeJ awV.fA
lemma dY {n:ℕ} {awr:List (ab n)} (awV:cP awr) (bB:ab.bx awr) :ab.bx awV.aw:=bB.aeJ awV.fA
lemma da {n:ℕ} {awr:List (ab n)} (awV:cP awr) (nodup :(ab.aQ awr).Nodup) :(ab.aQ awV.aw).Nodup:=
 ab.pK
  nodup awV.fA
end cP
structure cu {n:ℕ}
  (awr:List (ab (n+1))) where
 aw7:Fin (n+1)
 awE:Fin (n+1)
 cE:Bool
 cn:Bool
 bb:List (ab (n+1))
 bH :
  awr.IsRotated
   ([.cA (.awt aw7 cE),.cA (.awt awE cn)] ++ bb)
 lH:aw7≠awE
 alN :
  aw7 ∉
   (ab.awH bb).map ai
 pA :
  awE ∉
   (ab.awH bb).map ai
namespace cu
def xP {n:ℕ}
  {awr:List (ab (n+1))}
  (aw7 awE:Fin (n+1))
  (cE cn:Bool)
  (bb:List (ab (n+1)))
  (bH :
   awr.IsRotated
    ([.cA (.awt aw7 cE),
     .cA (.awt awE cn)] ++
     bb))
  (bF:ab.IsSeparated awr)
  (bZ :
   (ab.aQ awr).Nodup) :
  cu awr:=by
 let qO:=
  [.cA (.awt aw7 cE),
   .cA (.awt awE cn)] ++
   bb
 have kG :
   ab.IsSeparated qO:=bF.ia bH
 have aij :
   (ab.aQ qO).Nodup:=
  (ab.jh
   bH).nodup_iff.mp bZ
 have aeN :
   aw7≠awE ∧
    aw7∉ab.aQ bb ∧
    awE∉ab.aQ bb:=by
  have facts :
    (aw7≠awE ∧
     aw7∉ab.aQ bb) ∧
    awE∉ab.aQ bb ∧
     (ab.aQ bb).Nodup:=by
   simpa [qO,bp.edges] using
    aij
  exact ⟨facts.1.1,facts.1.2,facts.2.1⟩
 have alO (awY:Fin (n+1))
   (apr :
    awY ∈
     ab.c9 qO)
   (aps :
    awY∉ab.aQ bb) :
   awY ∉
    (ab.awH bb).map ai:=by
  rw [ab.ev,
   not_or]
  refine ⟨?_,?_⟩
  ·intro aqb
   exact (aq0.mp kG)
    (by
     change awY ∈
     (ab.aI
      bb).map ai
     exact aqb)
    apr
  ·intro arW;apply aps
   exact
    (ab.e9
     bb awY).mpr arW
 exact
  {aw7:=aw7
   awE:=awE
   cE:=cE
   cn:=cn
   bb:=bb
   bH:=bH
   lH:=aeN.1
   alN:=
    alO aw7
     (by simp [qO,
      bp.edges])
     aeN.2.1
   pA:=
    alO awE
     (by simp [qO,
      bp.edges])
     aeN.2.2}
def aw {n:ℕ} {awr:List (ab (n+1))} (cJ:cu awr) :List (ab n):=
 .cA
   (.awt (az.hY cJ.awE cJ.aw7 cJ.lH) false) ::
  ab.b9
   cJ.awE cJ.bb
   cJ.pA
lemma fH {n:ℕ} {awr:List (ab (n+1))} (cJ:cu awr) :(ab.awH awr).IsRotated (kL.b7 cJ.aw7 cJ.awE cJ.cE cJ.cn (ab.awH
     cJ.bb)):=by simpa [kL.b7,bp.aws] using ab.iE cJ.bH
lemma jl {n:ℕ} {awr:List (ab (n+1))} (cJ:cu awr) :ab.awH cJ.aw = kL.ch cJ.aw7 cJ.awE cJ.lH (ab.awH
     cJ.bb):=by simp [aw,kL.ch,bp.aws,ab.wZ,aL]
lemma dY {n:ℕ} {awr:List (ab (n+1))} (cJ:cu awr) (bB:ab.bx awr) :ab.bx
   cJ.aw:=by rw [aw,ab.qt];exact ⟨trivial,(show ab.bx cJ.bb from fun d c=>bB.ia cJ.bH d (by simp [c])).b9 _ _ _⟩
lemma ei {n:ℕ} {awr:List (ab (n+1))} (cJ:cu awr) (bF:ab.IsSeparated awr) :ab.IsSeparated
   cJ.aw:=by
 have a:=bF.ia cJ.bH;have r:ab.IsSeparated cJ.bb:=by simp_all [ab.IsSeparated,aq0,bp.edges]
 have j:=r.b9 _ _ cJ.9;have q:=aw9 (cJ.aw7∈·) (ab.e1 _ _ cJ.9);simp_all [ab.IsSeparated,aq0,aw,bp.edges];grind [az.qM]
lemma da {n:ℕ} {awr:List (ab (n+1))} (cJ:cu awr) (nodup :(ab.aQ awr).Nodup) :(ab.aQ
   cJ.aw).Nodup:=by have:=(ab.jh cJ.bH).nodup_iff.mp nodup;have q:=aw9 (cJ.aw7∈·) (ab.iV _ _ cJ.9);have:=ab.oM _ _ cJ.9;simp_all [aw,bp.edges];grind [az.qM]
lemma y4 {n:ℕ} {awr:List (ab (n+1))} (cJ:cu awr) :(ab.aI cJ.aw).length =
    (ab.aI awr).length:=by have:=(ab.td cJ.bH).perm.length_eq;simp at this;simpa [aw,this] using ab.wx cJ.awE cJ.bb cJ.9
end cu
namespace cy
def cd {n:ℕ} {awr:List (ab (n+1))} (awV:cy awr) (kh :ab.aI awV.ax=[]) :aB
   awV.aw where
 awY:=awV.a1
 b8:=awV.aO
 bn:=awV.ax
 bb:=
  awV.cg ++
   [.b0 (.awt awV.awD awV.awZ awV.aq awV.ay)]
 bH:=by
  simpa [aw,ad7] using
   (aaE (l:= [.b0 (.awt awV.awD awV.awZ awV.aq awV.ay)]) (l':= .awB (aL awV.a1 awV.aO) ::awV.ax ++ .awB (aL awV.a1 (!awV.aO)) ::awV.cg))
 fQ:=kh
end cy
namespace cz
def cd {n:ℕ} {awr:List (ab (n+1))} (awV:cz awr) (kh :ab.aI awV.ax=[]) :aB
   awV.aw where
 awY:=awV.awD
 b8:=!awV.aq
 bn:=awV.ax
 bb:=
  ab.dR
    awV.cg ++
   [.b0 (.bG awV.a1 awV.aO)]
 bH:=by
  simpa [aw,ad7] using
   (aaE (l:= [.b0 (.bG awV.a1 awV.aO)]) (l':= .awB (aL awV.awD (!awV.aq)) ::awV.ax ++ .awB (aL awV.awD awV.aq) ::ab.dR awV.cg))
 fQ:=kh
end cz
namespace cP
def cd {n:ℕ} {awr:List (ab (n+1))} (awV:cP awr) (kh :ab.aI awV.ax=[]) :aB
   awV.aw where
 awY:=awV.a1
 b8:=awV.aO
 bn:=awV.ax
 bb:=
  awV.cg ++
   [.b0 (.awI awV.aw7 awV.awE)]
 bH:=by
  simpa [aw,ad7] using
   (aaE (l:= [.b0 (.awI awV.aw7 awV.awE)]) (l':= .awB (aL awV.a1 awV.aO) ::awV.ax ++ .awB (aL awV.a1 (!awV.aO)) ::awV.cg))
 fQ:=kh
end cP
namespace aB
lemma ak7 {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (bB:ab.bx awr) :∃ awL:List (bm (n+1)),awU.bn = awL.map ab.d0:=ab.fh _ (fun d c=>bB.ia awU.bH d (by simp [c])) awU.fQ
def afI {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr)
  (awZ:Fin (n+1)) (ay:Bool)
  (ax:List (ab (n+1)))
  (bN :
   awU.bn =
    .cA (.awt awZ ay) ::
     ax)
  (awA :
   (aE.aD
    (ab.awH awr)).af) :
  dx awr:=by
 have afz:=awU.adQ awA;have gr:awU.awY≠awZ:=by intro heq;apply afz.1;rw [bN];simp [heq,bp.aws]
 have eZ :
   awU.awY ∉
    (ab.awH ax).map
     ai:=by intro aht;apply afz.1;rw [bN];simp [aht]
 have anU :
   ab.aI ax=[]:=by have h:=awU.fQ;rw [bN] at h;simpa using h
 exact
  {awD:=awU.awY
   awZ:=awZ
   aq:=awU.b8
   ay:=ay
   ax:=ax
   cg:=awU.bb
   bH:=by simpa [bN] using awU.bH
   aiz:=anU
   tU:=gr
   hE:=eZ
   gP:=afz.2}
def n5 {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (aw7 awE:Fin (n+1)) (cE cn:Bool) (ax:List (ab (n+1))) (bN :awU.bn = [.cA (.awt aw7 cE),.cA (.awt awE cn)] ++ ax) (bF:ab.IsSeparated awr) (bZ :(ab.aQ awr).Nodup) :
  cu awr:=by
 let ada:=
  ax ++
   .awB
     (aL awU.awY (!awU.b8)) ::
    awU.bb ++
     [.awB (aL awU.awY awU.b8)]
 have dS :
   awr.IsRotated
    ([.cA (.awt aw7 cE),.cA (.awt awE cn)] ++
     ada):=by
  apply awU.bH.trans;rw [bN]
  have aqc:=
   aaE
    (l:= [.awB (aL awU.awY awU.b8)])
    (l':= [.cA (.awt aw7 cE),.cA (.awt awE cn)] ++ ax ++ .awB (aL awU.awY (!awU.b8)) ::awU.bb)
  simpa [ada,ad7] using aqc
 exact
  cu.xP
   aw7 awE cE cn
   ada dS bF bZ
def pd {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr)
  (aw7 awE:Fin (n+1))
  (cE cn:Bool)
  (ax:List (ab (n+1)))
  (bN :
   awU.bn =
    [.cA (.awt aw7 cE),
     .cA (.awt awE cn)] ++
     ax)
  (bF:ab.IsSeparated awr)
  (bZ :
   (ab.aQ awr).Nodup) :
  aB
   (awU.n5 aw7 awE
    cE cn ax bN
    bF bZ).aw:=by
 let aw2:=
  awU.n5 aw7 awE
   cE cn ax bN
   bF bZ
 have np :
   awE ∉
    (ab.awH ax).map
     ai:=by
  intro aht;apply aw2.pA
  change awE ∈
   (ab.awH
    (ax ++
     .awB
       (aL awU.awY (!awU.b8)) ::
      awU.bb ++
       [.awB
        (aL awU.awY awU.b8)])).map
    ai
  simp [aht]
 have nR :
   awE ∉
    (ab.awH awU.bb).map
     ai:=by
  intro aht;apply aw2.pA
  change awE ∈
   (ab.awH
    (ax ++
     .awB
       (aL awU.awY (!awU.b8)) ::
      awU.bb ++
       [.awB
        (aL awU.awY awU.b8)])).map
    ai
  simp [aht]
 have aqd:awU.awY≠awE:=by
  intro heq;apply aw2.pA
  change awE ∈
   (ab.awH
    (ax ++
     .awB
       (aL awU.awY (!awU.b8)) ::
      awU.bb ++
       [.awB
        (aL awU.awY awU.b8)])).map
    ai
  simp [heq]
 let w2:=
  ab.b9
   awE ax np
 let aeO:=
  ab.b9
   awE awU.bb nR
 let adb:=
  az.hY awE awU.awY
   aqd
 refine
  {awY:=adb
   b8:=awU.b8
   bn:=
    .cA
      (.awt
       (az.hY awE aw7
        aw2.lH)
       false) ::
     w2
   bb:=aeO
   bH:=?_
   fQ:=?_}
 ·have aqc:=
   aaE
    (l:=
     [.cA
       (.awt
        (az.hY awE aw7
         aw2.lH)
        false)] ++
      w2 ++
       .awB
         (aL adb
          (!awU.b8)) ::
        aeO)
    (l':=
     [.awB
      (aL adb awU.b8)])
  change aw2.aw.IsRotated _
  simpa [aw2,n5,
   cu.xP,
   cu.aw,
   ab.agh,
   ab.b9,
   ab.afG,
   w2,aeO,adb,
   ad7] using aqc
 ·have anV :
    ab.aI ax=[]:=by have h:=awU.fQ;rw [bN] at h;simpa using h
  have amW:=
   ab.e1
    awE ax np
  change ab.aI w2=[];simpa [w2,anV] using amW
lemma sM {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr)
  (aw7 awE:Fin (n+1))
  (cE cn:Bool)
  (ax:List (ab (n+1)))
  (bN :
   awU.bn =
    [.cA (.awt aw7 cE),
     .cA (.awt awE cn)] ++
     ax)
  (bF:ab.IsSeparated awr)
  (bZ :
   (ab.aQ awr).Nodup) :
  (awU.pd aw7 awE
    cE cn ax bN
    bF bZ).bn.length <
   awU.bn.length:=by rw [bN];simp [pd]
def u0 {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (awZ:Fin (n+1)) (ay:Bool) (bN :awU.bn = [.cA (.awt awZ ay)]) :
  dA awr where
 awD:=awU.awY
 awZ:=awZ
 aq:=awU.b8
 ay:=ay
 bb:=awU.bb
 bH:=by simpa [bN] using awU.bH
def ai5 {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (awD awZ:Fin (n+1)) (aq ay:Bool) (ax:List (ab (n+1))) (bN :awU.bn = .b0 (.awt awD awZ aq ay) ::ax) (gr:awD≠awZ) (fq:awD≠awU.awY) (eZ :awD ∉ (ab.awH ax).map ai) (fb :awD ∉ (ab.awH awU.bb).map ai) :
  cy awr where
 a1:=awU.awY
 awD:=awD
 awZ:=awZ
 aO:=awU.b8
 aq:=aq
 ay:=ay
 ax:=ax
 cg:=awU.bb
 bH:=by simpa [bN] using awU.bH
 tU:=gr
 nu:=fq
 hE:=eZ
 gP:=fb
private structure ade {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr)
  (awD awZ:Fin (n+1))
  (ax:List (ab (n+1))):Prop where
 tU:awD≠awZ
 nu:awD≠awU.awY
 hE :
  awD∉(ab.awH ax).map ai
 gP :
  awD∉(ab.awH awU.bb).map ai
lemma w3 {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (awD awZ:Fin (n+1)) (aq ay:Bool) (ax:List (ab (n+1))) (bN :awU.bn = .b0 (.awt awD awZ aq ay)::ax) (awA:(aE.aD (ab.awH awr)).af) :
  ade awU awD awZ ax:=by
 have g:=amT awU.bH awA awD;simp [bN,ah.aws,eH,aoP] at g;refine ⟨fun m=>?_,fun m=>?_,fun m=>?_,fun m=>?_⟩
 all_goals first | (subst m; simp at g<;>omega) | (have:=afp.2 m; split_ifs at g<;>omega)
def pe {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr)
  (awD awZ:Fin (n+1))
  (aq ay:Bool)
  (ax:List (ab (n+1)))
  (bN :
   awU.bn =
    .b0 (.awt awD awZ
     aq ay) ::
    ax)
  (awA :
   (aE.aD
    (ab.awH awr)).af) :
  cy awr:=by
 let ir:=w3 awU awD awZ aq
  ay ax bN awA
 exact awU.ai5 awD awZ aq ay ax bN
  ir.tU ir.nu ir.hE
  ir.gP
@[simp]
lemma vz {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (awD awZ:Fin (n+1)) (aq ay:Bool) (ax:List (ab (n+1))) (bN :awU.bn = .b0 (.awt awD awZ aq ay)::ax) (awA:(aE.aD (ab.awH awr)).af) :(awU.pe awD awZ aq ay ax bN awA).ax=ax:=rfl
@[simp]
lemma uS {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (awD awZ:Fin (n+1)) (aq ay:Bool) (ax:List (ab (n+1))) (bN :awU.bn = .b0 (.awt awD awZ aq ay)::ax) (awA:(aE.aD (ab.awH awr)).af) :(awU.pe awD awZ aq ay ax bN awA).cg=awU.bb:=rfl
def ai6 {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (awD:Fin (n+1)) (aq:Bool) (ax:List (ab (n+1))) (bN :awU.bn = .b0 (.bG awD aq) ::ax) (fq:awD≠awU.awY) (eZ :awD ∉ (ab.awH ax).map ai) (fb :awD ∉ (ab.awH awU.bb).map ai) (jU :awU.awY ∉ (ab.awH ax).map ai) (ja :awU.awY ∉ (ab.awH awU.bb).map ai) :
  cz awr where
 a1:=awU.awY
 awD:=awD
 aO:=awU.b8
 aq:=aq
 ax:=ax
 cg:=awU.bb
 bH:=by simpa [bN] using awU.bH
 nu:=fq
 hE:=eZ
 gP:=fb
 kT:=jU
 kg:=ja
private structure adf {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr)
  (awD:Fin (n+1))
  (ax:List (ab (n+1))):Prop where
 nu:awD≠awU.awY
 hE :
  awD∉(ab.awH ax).map ai
 gP :
  awD∉(ab.awH awU.bb).map ai
 kT :
  awU.awY∉(ab.awH ax).map ai
 kg :
  awU.awY∉(ab.awH awU.bb).map ai
lemma w4 {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (awD:Fin (n+1)) (aq:Bool) (ax:List (ab (n+1))) (bN :awU.bn=.b0 (.bG awD aq)::ax) (awA:(aE.aD (ab.awH awr)).af) :
  adf awU awD ax:=by have g:=amT awU.bH awA awD;have g':=amT awU.bH awA awU.awY;simp [bN,ah.aws,aoP] at g g';refine ⟨fun m=>?_,fun m=>?_,fun m=>?_,fun m=>?_,fun m=>?_⟩<;>(try have:=afp.2 m)<;>(try subst m)<;>(try simp at g g')<;>(try split_ifs at g g')<;>omega
def pg {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr)
  (awD:Fin (n+1))
  (aq:Bool)
  (ax:List (ab (n+1)))
  (bN :
   awU.bn =
    .b0 (.bG awD
     aq) ::
    ax)
  (awA :
   (aE.aD
    (ab.awH awr)).af) :
  cz awr:=by
 let ir:=w4 awU awD aq
  ax bN awA
 exact awU.ai6 awD aq ax bN
  ir.nu ir.hE
  ir.gP ir.kT
  ir.kg
@[simp]
lemma vA {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (awD:Fin (n+1)) (aq:Bool) (ax:List (ab (n+1))) (bN :awU.bn=.b0 (.bG awD aq)::ax) (awA:(aE.aD (ab.awH awr)).af) :(awU.pg awD aq ax bN awA).ax=ax:=rfl
@[simp]
lemma uT {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (awD:Fin (n+1)) (aq:Bool) (ax:List (ab (n+1))) (bN :awU.bn=.b0 (.bG awD aq)::ax) (awA:(aE.aD (ab.awH awr)).af) :(awU.pg awD aq ax bN awA).cg=awU.bb:=rfl
def akv {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (aw7 awE:Fin (n+1)) (ax:List (ab (n+1))) (bN :awU.bn = .b0 (.awI aw7 awE) ::ax) (e7:aw7≠awE) (ld:aw7≠awU.awY) (jf:awE≠awU.awY) (ac5 :aw7 ∉ (ab.awH ax).map ai) (aa3 :aw7 ∉ (ab.awH awU.bb).map ai) (np :awE ∉ (ab.awH ax).map ai) (nR :awE ∉ (ab.awH awU.bb).map ai) (jU :awU.awY ∉ (ab.awH ax).map ai) (ja :awU.awY ∉ (ab.awH awU.bb).map ai) :
  cP awr where
 a1:=awU.awY
 aw7:=aw7
 awE:=awE
 aO:=awU.b8
 ax:=ax
 cg:=awU.bb
 bH:=by simpa [bN] using awU.bH
 lH:=e7
 aeM:=ld
 ac9:=jf
 wy:=ac5
 vx:=aa3
 vy:=np
 ui:=nR
 kT:=jU
 kg:=ja
private structure aeP {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr)
  (aw7 awE:Fin (n+1))
  (ax:List (ab (n+1))):Prop where
 lH:aw7≠awE
 aeM:aw7≠awU.awY
 ac9:awE≠awU.awY
 wy:aw7∉(ab.awH ax).map ai
 vx:aw7∉(ab.awH awU.bb).map ai
 vy:awE∉(ab.awH ax).map ai
 ui:awE∉(ab.awH awU.bb).map ai
 kT:awU.awY∉(ab.awH ax).map ai
 kg:awU.awY∉(ab.awH awU.bb).map ai
lemma x9 {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (aw7 awE:Fin (n+1)) (ax:List (ab (n+1))) (bN:awU.bn=.b0 (.awI aw7 awE)::ax) (awA:(aE.aD (ab.awH awr)).af) :
  aeP awU aw7 awE ax:=by have g:=amT awU.bH awA aw7;have g':=amT awU.bH awA awE;have g'':=amT awU.bH awA awU.awY;simp [bN,ah.aws,aoP] at g g' g'';refine ⟨fun m=>?_,fun m=>?_,fun m=>?_,fun m=>?_,fun m=>?_,fun m=>?_,fun m=>?_,fun m=>?_,fun m=>?_⟩<;>(try have:=afp.2 m)<;>(try subst m)<;>(try simp at g g' g'')<;>(try split_ifs at g g' g'')<;>omega
def qx {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr)
  (aw7 awE:Fin (n+1))
  (ax:List (ab (n+1)))
  (bN :
   awU.bn =
    .b0 (.awI aw7 awE) ::
    ax)
  (awA :
   (aE.aD
    (ab.awH awr)).af) :
  cP awr:=by
 let ir:=x9 awU aw7 awE ax bN awA
 exact awU.akv aw7 awE ax bN ir.lH
  ir.aeM ir.ac9 ir.wy
  ir.vx ir.vy
  ir.ui ir.kT
  ir.kg
@[simp]
lemma wz {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (aw7 awE:Fin (n+1)) (ax:List (ab (n+1))) (bN:awU.bn=.b0 (.awI aw7 awE)::ax) (awA:(aE.aD (ab.awH awr)).af) :(awU.qx aw7 awE ax bN awA).ax = ax:=rfl
@[simp]
lemma vM {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (aw7 awE:Fin (n+1)) (ax:List (ab (n+1))) (bN:awU.bn=.b0 (.awI aw7 awE)::ax) (awA:(aE.aD (ab.awH awr)).af) :(awU.qx aw7 awE ax bN awA).cg = awU.bb:=rfl
inductive ai7 {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr):Type
 | iF
   (ag4:awU.bn=[]) :
   ai7 awU
 | awt
   (awZ:Fin (n+1)) (ay:Bool)
   (ag4 :awU.bn = [.cA (.awt awZ ay)]) :
   ai7 awU
 | contextual
   (auu:awU.bn≠[])
   (aue :∀ (awZ:Fin (n+1)) (ay:Bool),awU.bn ≠ [.cA (.awt awZ ay)]) :
   ai7 awU
inductive qP {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr):Type
 | iF
   (ag4:awU.bn=[]) :
   qP awU
 | awt
   (awZ:Fin (n+1)) (ay:Bool)
   (ag4 :awU.bn = [.cA (.awt awZ ay)]) :
   qP awU
 | structured
   (aw7:bm (n+1))
   (akw:List (bm (n+1)))
   (ag4 :awU.bn = (aw7::akw).map ab.d0) :
   qP awU
def ajF {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (bB:ab.bx awr) :
  qP awU:=by
 let nS:=awU.ak7 bB;have ajG:=aix nS;cases anW:Classical.choose nS with
 | nil=>rw [anW] at ajG;exact .iF (by simpa using ajG)
 | cons aw7 akw=>
   rw [anW] at ajG;cases aw7 with
   | awt awZ ay=>
     cases akw with
     | nil=>
       exact .awt awZ ay
        (by simpa [ab.d0] using ajG)
     | cons awE akw=>
       exact .structured
        (.awt awZ ay)
        (awE::akw) ajG
   | b0 awW=>exact .structured (.b0 awW) akw ajG
end aB
inductive nT {n:ℕ} :
  List (ad (Fin n))→Type
 | done:nT []
 | aw2 {aws:List (ad (Fin n))}
   (feature:aZ aws)
   (mN:vv feature.dr)
   (tail:nT mN.ud) :
   nT aws
namespace nT
end nT
inductive aiA {n:ℕ}
  (aws:List (ad (Fin n))) {a:Fin n}
  (awX:iq aws a)
 | ag5 (feature:aZ aws)
 | asA (b:Fin n) (inner:iq aws b)
   (arn:inner.hJ.length < awX.hJ.length)
lemma adR {n:ℕ} (aws:List (ad (Fin n))) (a:Fin n) (alE:(aws.map ai).count a=1) :
  Nonempty (gg aws a):=by rcases jT aws a alE with ⟨aw0,awS,awR,rfl,a7,nG⟩;exact ⟨aw0,awR++awS,by simpa using aaE (l:=awS) (l':=aL a aw0::awR),by simp [a7,nG]⟩
lemma auf {n} {aws:List (ad (Fin n))} {b:Fin n} {C:Prop} (P:Nonempty (amv aws b)) (h:aZ aws→C) (o:aws.count (.awP b)=1→aws.count (.awQ b)=1→C):C:=by
 obtain ⟨_ | ⟨j,k⟩ | ⟨j,k⟩ | ⟨j,k⟩⟩:=P
 ·exact h (.awt b (Classical.choice (adR _ _ ‹_›)))
 ·exact h (.bG b (Classical.choice (x6 _ _ j k)))
 ·exact h (.bG b (Classical.choice (x7 _ _ j k)))
 ·exact o j k
lemma iq.wA {n:ℕ} {aws:List (ad (Fin n))} {a:Fin n} (awX:iq aws a) {d:ad (Fin n)} {tail:List (ad (Fin n))} (bN:awX.hJ=d::tail) (b:Fin n) (abW:Bool) (hd:d=aL b abW) (hba:b≠a) (asB:b∉tail.map ai) (aiB:Bool) (awS awR:List (ad (Fin n))) (rF:awX.remainder=awS++aL b aiB::awR) (asC:aiB=!abW) (ajH:b∉awS.map ai) (ahb:b∉awR.map ai) :
  Nonempty (aiA aws awX):=by
 obtain ⟨_ | _,B,R,c,i,o⟩:=awX<;>dsimp only at bN rF<;>subst bN rF hd asC<;>simp at i o
 ·exact ⟨.ag5 (.awI a b ⟨abW,[],tail,awS,awR,by simpa [aL] using c,hba.symm,by simp,by simp_all,by simp_all,by simp_all,by simp,asB,ajH,ahb⟩)⟩
 ·exact ⟨.ag5 (.awI a b ⟨!abW,awS,awR,[],tail,c.trans (by simpa [aL] using aaE (l:=aL a true::aL b abW::tail) (l':=aL a false::awS++aL b (!abW)::awR)),hba.symm,by simp_all,by simp_all,by simp,by simp_all,ajH,ahb,by simp,asB⟩)⟩
lemma iq.aaV {n:ℕ}
  {aws:List (ad (Fin n))} {a:Fin n}
  (awX:iq aws a)
  (nP:k9 aws)
  (awM:i9 aws) :
  Nonempty (aiA aws awX):=by
 classical
 obtain ⟨fn,_ | ⟨d,w⟩,R,r,i,o⟩:=awX
 ·exact (iq.aoz ⟨fn,[],R,r,i,o⟩ awM rfl).elim
 obtain ⟨b,s,rfl⟩:∃ b s,d=aL b s:=⟨_,_,(aeF d).symm⟩
 have a9:b≠a:=fun h=>i (by simp [h])
 refine auf (rk aws b (nP b ((r.map ai).mem_iff.2 (by simp)))) (⟨.ag5 ·⟩) fun j k=>?_
 have q:=(r.map ai).perm.count_eq b
 rw [jx,j,k] at q
 simp [a9.symm] at q
 have f:=r.perm.count_eq (.awP b)
 have g:=r.perm.count_eq (.awQ b)
 rw [j] at f
 rw [k] at g
 by_cases z:b∈w.map ai
 ·have:=afp.2 z
  obtain ⟨t,awS,awR,rfl,ajH,ahb⟩:=jT w b (by omega)
  have a0:b∉R.map ai:=atY.1 (by omega)
  obtain rfl:t=!s:=by cases s<;>cases t<;>cases fn<;>simp [aL,a9.symm] at f g ⊢
  exact ⟨.asA b ⟨s,awS,awR++aL a (!fn)::R++[aL a fn],r.trans (by simpa only [au5,apQ,ad7] using aaE (l:=[aL a fn]) (l':=aL b s::awS++aL b (!s)::(awR++aL a (!fn)::R))),ajH,by simp [a9,ahb,a0]⟩ (by simp)⟩
 ·obtain ⟨t,awS,awR,hr,ajH,ahb⟩:=jT R b (by have:=atY.2 z; omega)
  exact iq.wA _ rfl b s rfl a9 z t awS awR hr (by cases s<;>cases t<;>cases fn<;>simp [hr,aL,a9.symm] at f g ⊢) ajH ahb
def iq.ro {n:ℕ} {aws:List (ad (Fin n))} {a:Fin n} (awX:iq aws a) (nP:k9 aws) (awM:i9 aws) :
  aZ aws:=by
 let aw2:=
  Classical.choice
   (awX.aaV nP awM)
 cases aw2 with
 | ag5 feature=>exact feature
 | asA b inner arn=>
   exact inner.ro
    nP awM
termination_by awX.hJ.length
decreasing_by exact arn
def d5.akM {n:ℕ} {aws:List (ad (Fin n))} {a b:Fin n} (awX:d5 aws a b) :List (ad (Fin n)):=
 .awP a::awX.r8 ++
  aL b awX.dQ::awX.lF ++
  .awQ a::awX.g6 ++
  aL b (!awX.dQ)::awX.remainder
def d5.hG {n:ℕ} {aws:List (ad (Fin n))} {a b:Fin n} (awX:d5 aws a b) :List (ad (Fin n)):=
 [.awP a,.awP b,.awQ a,.awQ b] ++
  awX.remainder++awX.g6 ++
  awX.lF++awX.r8
def d5.zX {n:ℕ} {aws:List (ad (Fin n))} {a b:Fin n} (awX:d5 aws a b) (lh:awX.dQ=true) :av (aE.aD awX.akM) (Handle.aww a b awX.r8 awX.lF
    awX.g6 awX.remainder) where
 bv:=aE.bC b
 aH:=Equiv.refl _
 a4:=by
  intro f;rw [aE.cT,aE.cT]
  have auv :
    (aE.bC b).bk (.awP a)=.awP a:=aE.d3 b a awX.ajC false
  have auw :
    (aE.bC b).bk (.awQ a)=.awQ a:=aE.d3 b a awX.ajC true
  simp only [d5.akM,asm,alg,auv,auw,lh,avZ,aL,aE.eN,aE.f7];rw [aE.bX b awX.r8 awX.aaq,aE.bX b awX.lF awX.wv,aE.bX b awX.g6 awX.su,aE.bX b awX.remainder awX.xx];convert afs _ using 1
  all_goals
   simp only [au5,apQ,ad7]
lemma d5.lq {n:ℕ} {aws:List (ad (Fin n))} {a b:Fin n} (awX:d5 aws a b) (awA:(aE.aD aws).af) :∃ ji:(aE.aD awX.hG).af,ak ⟨aE.aD aws,awA⟩
    ⟨aE.aD awX.hG,ji⟩:=by
 have j:=aE.bq awX.6;have e:=aE.bq (Handle.abx a b awX.2 awX.3 awX.4 awX.5);have H:=fun c=>(Handle.cw a b _ _ _ _ awX.7 awX.8 awX.9 awX.10 awX.11 awX.12 awX.13 awX.14 awX.15 c (Handle.dg _ _ _ _ _ _ c)).trans (ak.cO (Q:=⟨_,e.bg (Handle.dg _ _ _ _ _ _ c)⟩) e)
 cases k:awX.dQ
 ·have c:av _ (Handle.aww a b awX.2 awX.3 awX.4 awX.5):=aE.bq (by simpa [aL,k] using awX.6)
  exact ⟨_,(ak.cO c).trans (H (c.bg awA))⟩
 ·exact ⟨_,(ak.cO (Q:=⟨_,j.bg awA⟩) j).trans ((ak.cO (awX.zX k)).trans (H ((awX.zX k).bg (j.bg awA))))⟩
def gg.abz {n:ℕ} {aws:List (ad (Fin n))} {a:Fin n} (awX:gg aws a) :List (ad (Fin n)):=aL a awX.aw0::awX.remainder
lemma gg.zG {n:ℕ} {aws:List (ad (Fin n))} {a:Fin n} (awX:gg aws a) (awA:(aE.aD aws).af) :∃ y5:(aE.aD awX.abz).af,ak ⟨aE.aD aws,awA⟩
    ⟨aE.aD awX.abz,y5⟩:=by have b:=aE.bq awX.bH;exact ⟨b.bg awA,.cO b⟩
def dC.hG {n:ℕ} {aws:List (ad (Fin n))} {a:Fin n} (awX:dC aws a) :List (ad (Fin n)):=
 [aL a awX.aw0,aL a awX.aw0] ++
  a8 awX.remainder++awX.hJ
lemma dC.abA {n:ℕ} {aws:List (ad (Fin n))} {a:Fin n} (awX:dC aws a) (abT:awX.aw0=false) :
  (eR.awv a awX.hJ awX.remainder).awt 0 |>.IsRotated
   awX.hG:=by convert aaE (l:=awX.hJ) (l':=[.awP a,.awP a]++a8 awX.remainder) using 1<;>simp [eR.awv,dC.hG,aL,abT]
lemma dC.abB {n:ℕ} {aws:List (ad (Fin n))} {a:Fin n} (awX:dC aws a) (lh:awX.aw0=true) :
  (eR.g4 a awX.hJ awX.remainder).awt 0 |>.IsRotated
   awX.hG:=by convert aaE (l:=awX.hJ) (l':=[.awQ a,.awQ a]++a8 awX.remainder) using 1<;>simp [eR.g4,dC.hG,aL,lh]
lemma dC.lq {n:ℕ} {aws:List (ad (Fin n))} {a:Fin n} (awX:dC aws a) (awA:(aE.aD aws).af) :∃ ji:(aE.aD awX.hG).af,ak ⟨aE.aD aws,awA⟩
    ⟨aE.aD awX.hG,ji⟩:=by
 cases g:awX.aw0
 ·have c:av _ (eR.aww a awX.2 awX.3):=aE.bq (by simpa [aL,g] using awX.4)
  have t:=eR.dg _ _ _ (c.bg awA);have e:=aE.bq (awX.abA g);exact ⟨e.bg t,(ak.cO c).trans ((eR.cw a _ _ awX.5 awX.6 (c.bg awA) t).trans (.cO e))⟩
 ·have c:av _ (eR.g3 a awX.2 awX.3):=aE.bq (by simpa [aL,g] using awX.4)
  have t:=eR.iO _ _ _ (c.bg awA);have e:=aE.bq (awX.abB g);exact ⟨e.bg t,(ak.cO c).trans ((eR.ez a _ _ awX.5 awX.6 (c.bg awA) t).trans (.cO e))⟩
lemma aZ.adg {n:ℕ} {aws:List (ad (Fin n))} (feature:aZ aws) :feature.awW.aws++feature.dr =
   match feature with
   | .awt _ awX=>awX.abz
   | .bG _ awX=>awX.hG
   | .awI _ _ awX=>awX.hG:=by
 cases feature<;>
  simp [aZ.awW,bp.aws,aZ.dr,gg.abz,dC.hG,d5.hG]
lemma aqe {m n:ℕ} {w:List (ad (Fin m))} {t W:List (ad (Fin n))} {S v d awA} (f:t=W) (b:av (aE.aD w) S) (c:ak ⟨S,v⟩ ⟨aE.aD W,d⟩):ak ⟨aE.aD w,awA⟩ ⟨aE.aD t,f▸d⟩:=by subst f;exact (ak.cO b).trans c
lemma aoE {P:bh} {n:ℕ} {t W:List (ad (Fin n))} {v} (f:t=W) (h:ak P ⟨aE.aD W,v⟩):ak P ⟨aE.aD t,f▸v⟩:=by subst f;exact h
inductive dO {n:ℕ}
  (aws:List (ad (Fin n)))
  (awA:(aE.aD aws).af)
 | awt (a:Fin n) (awX:gg aws a)
   (y5:(aE.aD awX.abz).af)
   (bu :ak ⟨aE.aD aws,awA⟩ ⟨aE.aD awX.abz,y5⟩)
 | bG (a:Fin n) (awX:dC aws a)
   (ji:(aE.aD awX.hG).af)
   (bu :ak ⟨aE.aD aws,awA⟩ ⟨aE.aD awX.hG,ji⟩)
 | awI (a b:Fin n) (awX:d5 aws a b)
   (ji:(aE.aD awX.hG).af)
   (bu :ak ⟨aE.aD aws,awA⟩ ⟨aE.aD awX.hG,ji⟩)
namespace dO
def feature {n:ℕ} {aws:List (ad (Fin n))} {awA:(aE.aD aws).af} :dO aws awA → aZ aws
 | .awt a awX _ _=>.awt a awX
 | .bG a awX _ _=>.bG a awX
 | .awI a b awX _ _=>.awI a b awX
def ch {n:ℕ} {aws:List (ad (Fin n))} {awA:(aE.aD aws).af} (aw6:dO aws awA) :List (ad (Fin n)):=aw6.feature.awW.aws++aw6.feature.dr
def awv {n:ℕ} {aws:List (ad (Fin n))} {awA:(aE.aD aws).af} :dO aws awA→bh
 | .awt _ awX y5 _=>⟨aE.aD awX.abz,y5⟩
 | .bG _ awX ji _=>⟨aE.aD awX.hG,ji⟩
 | .awI _ _ awX ji _=>⟨aE.aD awX.hG,ji⟩
lemma oq {n:ℕ} {aws:List (ad (Fin n))} {awA:(aE.aD aws).af} (aw6:dO aws awA) :
  aw6.awv.bR=aE.aD aw6.ch:=by
 cases aw6<;>
  simp [awv,ch,feature,aZ.adg]
lemma aiC {n:ℕ} {aws:List (ad (Fin n))} {awA:(aE.aD aws).af} (aw6:dO aws awA) :(aE.aD aw6.ch).af:=aw6.oq▸aw6.awv.awA
lemma bu {n:ℕ} {aws:List (ad (Fin n))} {awA:(aE.aD aws).af} (aw6:dO aws awA) :ak
   ⟨aE.aD aws,awA⟩ aw6.awv:=by cases aw6<;>assumption
lemma ahN {n:ℕ} {aws:List (ad (Fin n))} {awA:(aE.aD aws).af} (aw6:dO aws awA) :ak ⟨aE.aD aws,awA⟩
   ⟨aE.aD aw6.ch,aw6.aiC⟩:=by rw [←bh.ext (Q:=⟨_,aw6.aiC⟩) aw6.oq];exact aw6.bu
end dO
def aZ.extract {n:ℕ} {aws:List (ad (Fin n))} (feature:aZ aws) (awA:(aE.aD aws).af) :
  dO aws awA:=by
 cases feature with
 | awt a awX=>let nS:=awX.zG awA;let y5:=Classical.choose nS;let bu:=aix nS;exact .awt a awX y5 bu
 | bG a awX=>let nS:=awX.lq awA;let ji:=Classical.choose nS;let bu:=aix nS;exact .bG a awX ji bu
 | awI a b awX=>let nS:=awX.lq awA;let ji:=Classical.choose nS;let bu:=aix nS;exact .awI a b awX ji bu
@[simp]
lemma aZ.atn {n:ℕ} {aws:List (ad (Fin n))} (feature:aZ aws) (awA:(aE.aD aws).af) :
  (feature.extract awA).feature=feature:=by
 cases feature<;>
  simp [aZ.extract,dO.feature]
@[simp]
lemma aZ.asD {n:ℕ} {aws:List (ad (Fin n))} (feature:aZ aws) (awA:(aE.aD aws).af) :(feature.extract awA).ch =
   feature.awW.aws++feature.dr:=by simp [dO.ch]
structure zH {n:ℕ}
  {awr:List (ab n)}
  (dH:bS awr)
  (awA :(aE.aD (ab.awH awr)).af) :
  Prop where
 fm :
  (aE.aD (ab.awH dH.aw)).af
 fS :
  ab.IsSeparated dH.aw
 fB :
  ab.bx dH.aw
 ed :
  (ab.aQ dH.aw).Nodup
 bu :
  ak
   ⟨aE.aD (ab.awH awr),awA⟩
   ⟨aE.aD (ab.awH dH.aw),fm⟩
namespace bS
lemma extract {n:ℕ} {awr:List (ab n)} (dH:bS awr) (bF:ab.IsSeparated awr) (bB:ab.bx awr) (bZ :(ab.aQ awr).Nodup) (awA :(aE.aD (ab.awH awr)).af) :
  zH dH awA:=by exact ⟨_,dH.ei bF,dH.dY bB,dH.da bF bZ,aoE (by simpa using (dH.te bF).symm) ((dH.xO bF).extract awA).ahN⟩
end bS
namespace ej
def jj {n:ℕ} {awr:List (ab (n+1))} (awU:ej awr) (awA :(aE.aD (ab.awH awr)).af) :List (ab n):=
 ab.b9 awU.awY
  awU.bb (awU.pk awA)
end ej
structure ahO {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:ej awr)
  (awA :(aE.aD (ab.awH awr)).af) :
  Prop where
 fm :
  (aE.aD (ab.awH (awU.jj awA))).af
 fS :
  ab.IsSeparated
   (awU.jj awA)
 fB :
  ab.bx
   (awU.jj awA)
 ed :
  (ab.aQ (awU.jj awA)).Nodup
 bu :
  ak
   ⟨aE.aD (ab.awH awr),awA⟩
   ⟨aE.aD (ab.awH (awU.jj awA)),fm⟩
namespace ej
lemma cancel {n:ℕ} {awr:List (ab (n+1))} (awU:ej awr) (bF:ab.IsSeparated awr) (bB:ab.bx awr) (bZ :(ab.aQ awr).Nodup) (awA :(aE.aD (ab.awH awr)).af) (agi :ab.awH awU.bb≠[]) :
  ahO awU awA:=by
 have ha:=awU.pk awA;have f:=ab.wZ awU.awY awU.bb ha;have g:=az.age awU.awY _ ha agi;have e:=ab.iE awU.bH;have j:ab.bx awU.bb:=fun p o=>bB.ia awU.bH p (by simp [o])
 have t:=j.b9 _ _ ha;have s:=(awU.ai4 bF).b9 _ _ ha;have u:=ab.oM _ _ ha (awU.acn bZ);cases k:awU.b8
 ·exact ⟨_,s,t,u,aoE f (az.rh _ _ _ (by simpa [aL,k] using e) ha g awA)⟩
 ·exact ⟨_,s,t,u,aoE f (az.nN _ _ _ (by simpa [aL,k] using e) ha g awA)⟩
end ej
structure afJ {n:ℕ}
  {awr:List (ab n)}
  (closure:dA awr)
  (awA :(aE.aD (ab.awH awr)).af) :
  Prop where
 fm :
  (aE.aD (ab.awH closure.aw)).af
 fS :
  ab.IsSeparated closure.aw
 fB :
  ab.bx closure.aw
 ed :
  (ab.aQ closure.aw).Nodup
 bu :
  ak
   ⟨aE.aD (ab.awH awr),awA⟩
   ⟨aE.aD (ab.awH closure.aw),fm⟩
namespace dA
lemma close {n:ℕ} {awr:List (ab n)} (closure:dA awr) (bF:ab.IsSeparated awr) (bB:ab.bx awr) (bZ :(ab.aQ awr).Nodup) (awA :(aE.aD (ab.awH awr)).af) :
  afJ closure awA:=by have a:=aE.bq closure.zW;exact ⟨a.bg awA,closure.ei bF awA,closure.dY bB,closure.da bF awA bZ,ak.cO a⟩
end dA
structure adh {n:ℕ}
  {awr:List (ab n)}
  (aw2:dx awr)
  (awA :(aE.aD (ab.awH awr)).af) :
  Prop where
 fm :
  (aE.aD (ab.awH aw2.aw)).af
 fS :
  ab.IsSeparated aw2.aw
 fB :
  ab.bx aw2.aw
 ed :
  (ab.aQ aw2.aw).Nodup
 bu :
  ak
   ⟨aE.aD (ab.awH awr),awA⟩
   ⟨aE.aD (ab.awH aw2.aw),fm⟩
namespace dx
lemma rotate {n:ℕ} {awr:List (ab n)} (aw2:dx awr) (bF:ab.IsSeparated awr) (bB:ab.bx awr) (bZ :(ab.aQ awr).Nodup) (awA :(aE.aD (ab.awH awr)).af) :
  adh aw2 awA:=by have b:=aE.bq aw2.fH;obtain ⟨d,c⟩:=nQ.gs _ _ _ _ _ _ aw2.9 aw2.10 aw2.11 (b.bg awA);exact ⟨_,aw2.ei bF,aw2.dY bB,aw2.da bZ,aqe aw2.jl b c⟩
end dx
structure abC {n:ℕ}
  {awr:List (ab n)}
  (awV:cy awr)
  (awA :(aE.aD (ab.awH awr)).af) :
  Prop where
 fm :
  (aE.aD (ab.awH awV.aw)).af
 fS :
  ab.IsSeparated awV.aw
 fB :
  ab.bx awV.aw
 ed :
  (ab.aQ awV.aw).Nodup
 bu :
  ak
   ⟨aE.aD (ab.awH awr),awA⟩
   ⟨aE.aD (ab.awH awV.aw),fm⟩
namespace cy
lemma awV {n:ℕ} {awr:List (ab n)} (aw2:cy awr) (bF:ab.IsSeparated awr) (bB:ab.bx awr) (bZ :(ab.aQ awr).Nodup) (awA :(aE.aD (ab.awH awr)).af) :
  abC aw2 awA:=by
 have k:=aw2.fH;have f:=aw2.jl;cases e:aw2.aq<;>simp [e] at k f<;>have b:=aE.bq k<;>
 [obtain ⟨d,c⟩:=gq.eI _ _ _ _ _ _ _ aw2.10 aw2.11 aw2.12 aw2.13 (b.bg awA); obtain ⟨d,c⟩:=gq.xy _ _ _ _ _ _ _ aw2.10 aw2.11 aw2.12 aw2.13 (b.bg awA)]<;>
 exact ⟨_,aw2.ei bF,aw2.dY bB,aw2.da bZ,aqe f b c⟩
end cy
structure abD {n:ℕ}
  {awr:List (ab n)}
  (awV:cz awr)
  (awA :(aE.aD (ab.awH awr)).af) :
  Prop where
 fm :
  (aE.aD (ab.awH awV.aw)).af
 fS :
  ab.IsSeparated awV.aw
 fB :
  ab.bx awV.aw
 ed :
  (ab.aQ awV.aw).Nodup
 bu :
  ak
   ⟨aE.aD (ab.awH awr),awA⟩
   ⟨aE.aD (ab.awH awV.aw),fm⟩
namespace cz
lemma awV {n:ℕ} {awr:List (ab n)} (aw2:cz awr) (bF:ab.IsSeparated awr) (bB:ab.bx awr) (bZ :(ab.aQ awr).Nodup) (awA :(aE.aD (ab.awH awr)).af) :
  abD aw2 awA:=by have b:=aE.bq aw2.fH;obtain ⟨d,c⟩:=hC.gs _ _ _ _ _ _ aw2.8 aw2.9 aw2.10 aw2.11 aw2.12 (b.bg awA);exact ⟨_,aw2.ei bF,aw2.dY bB,aw2.da bZ,aqe aw2.jl b c⟩
end cz
structure adi {n:ℕ}
  {awr:List (ab n)}
  (awV:cP awr)
  (awA :(aE.aD (ab.awH awr)).af) :
  Prop where
 fm :
  (aE.aD (ab.awH awV.aw)).af
 fS :
  ab.IsSeparated awV.aw
 fB :
  ab.bx awV.aw
 ed :
  (ab.aQ awV.aw).Nodup
 bu :
  ak
   ⟨aE.aD (ab.awH awr),awA⟩
   ⟨aE.aD (ab.awH awV.aw),fm⟩
namespace cP
lemma awV {n:ℕ} {awr:List (ab n)} (aw2:cP awr) (bF:ab.IsSeparated awr) (bB:ab.bx awr) (bZ :(ab.aQ awr).Nodup) (awA :(aE.aD (ab.awH awr)).af) :
  adi aw2 awA:=by have b:=aE.bq aw2.fH;obtain ⟨d,c⟩:=iW.gs _ _ _ _ _ _ aw2.8 aw2.9 aw2.10 aw2.11 aw2.12 aw2.13 aw2.14 aw2.15 aw2.16 (b.bg awA);exact ⟨_,aw2.ei bF,aw2.dY bB,aw2.da bZ,aqe aw2.jl b c⟩
end cP
structure zI {n:ℕ}
  {awr:List (ab (n+1))}
  (cJ:cu awr)
  (awA :(aE.aD (ab.awH awr)).af) :
  Prop where
 fm :
  (aE.aD (ab.awH cJ.aw)).af
 fS :
  ab.IsSeparated cJ.aw
 fB :
  ab.bx cJ.aw
 ed :
  (ab.aQ cJ.aw).Nodup
 bu :
  ak
   ⟨aE.aD (ab.awH awr),awA⟩
   ⟨aE.aD (ab.awH cJ.aw),fm⟩
namespace cu
lemma as3 {n:ℕ} {awr:List (ab (n+1))} (aw2:cu awr) (bF:ab.IsSeparated awr) (bB:ab.bx awr) (bZ:(ab.aQ awr).Nodup) (awA:(aE.aD (ab.awH awr)).af) :
  zI aw2 awA:=by have b:=aE.bq aw2.fH;obtain ⟨d,c⟩:=kL.gs _ _ _ _ _ aw2.7 aw2.8 aw2.9 (b.bg awA);exact ⟨_,aw2.ei bF,aw2.dY bB,aw2.da bZ,aqe aw2.jl b c⟩
end cu
structure dE {n:ℕ}
  {awr:List (ab n)}
  (awU:aB awr)
  (aw1:bd awr) where
 dI:ℕ
 aw:List (ab dI)
 cd :
  aB aw
 c1:bd aw
 bK :
  ab.aQ aw≠[]
 bu :
  ak
   ⟨aE.aD (ab.awH awr),aw1.awA⟩
   ⟨aE.aD (ab.awH aw),c1.awA⟩
 gv :
  (ab.aI aw).length =
   (ab.aI awr).length
 el :
  ab.bT
    cd.bb =
   ab.bT awU.bb
 mO :
  cd.bn.length <
   awU.bn.length
namespace dE
def aoF {n m:ℕ} {awr:List (ab n)} (awU:aB awr) (aw1:bd awr) {oO:List (ab m)} (wB :aB oO) (aaW:bd oO) (aeQ :ak ⟨aE.aD (ab.awH awr),aw1.awA⟩ ⟨aE.aD (ab.awH oO),aaW.awA⟩) (gv :(ab.aI oO).length = (ab.aI awr).length) (xQ :wB.bn.length = awU.bn.length) (el :ab.bT wB.bb = ab.bT awU.bb) (tail :dE wB aaW) :
  dE awU aw1 where
 dI:=tail.dI
 aw:=tail.aw
 cd:=tail.cd
 c1:=tail.c1
 bK:=tail.bK
 bu:=aeQ.trans tail.bu
 gv:=tail.gv.trans gv
 el:=tail.el.trans el
 mO:=by rw [←xQ];exact tail.mO
end dE
structure agj {n:ℕ}
  {awr:List (ab n)}
  (awU:aB awr)
  (aw1:bd awr) where
 aw:List (ab n)
 cd :
  aB aw
 c1:bd aw
 bK :
  ab.aQ aw≠[]
 bu :
  ak
   ⟨aE.aD (ab.awH awr),aw1.awA⟩
   ⟨aE.aD (ab.awH aw),c1.awA⟩
 gv :
  (ab.aI aw).length =
   (ab.aI awr).length
 el :
  ab.bT
    cd.bb =
   ab.bT awU.bb
 xQ :
  cd.bn.length =
   awU.bn.length
namespace aB
def afK {n:ℕ}
  {awr:List (ab n)}
  (awU:aB awr)
  (aw1:bd awr)
  (b1 :
   ab.aQ awr≠[])
  (awZ:Fin n) (ay:Bool)
  (ax:List (ab n))
  (bN :
   awU.bn =
    .cA (.awt awZ ay) ::
     ax) :
  agj awU aw1:=by
 cases n with
 | zero=>exact Fin.elim0 awZ
 | succ k=>
   let aw2:=
    awU.afI awZ ay
     ax bN aw1.awA
   have wC:aw2.ax=ax:=rfl
   let aw4:=
    aw2.rotate aw1.bF aw1.bB
     aw1.bZ aw1.awA
   let cd:=aw2.cd
   refine
    {aw:=aw2.aw
     cd:=cd
     c1:=
      {awA:=aw4.fm
       bF:=aw4.fS
       bB:=aw4.fB
       bZ:=aw4.ed}
     bK:=
      ab.pc
       b1 aw2.fA
     bu:=aw4.bu
     gv:=
      ab.aeK
       aw2.fA
     el:=rfl
     xQ:=by
      rw [bN]
      dsimp [cd,
       dx.cd]
      simp [wC]}
@[simp]
lemma uU {n:ℕ}
  {awr:List (ab n)}
  (awU:aB awr)
  (aw1:bd awr)
  (b1 :
   ab.aQ awr≠[])
  (awZ:Fin n) (ay:Bool)
  (ax:List (ab n))
  (bN :
   awU.bn =
    .cA (.awt awZ ay) ::
     ax) :
  (awU.afK aw1 b1
    awZ ay ax bN).cd.bn =
   ax ++
    [.cA (.awt awZ ay)]:=by cases n;exacts [awZ.elim0,rfl]
def akx {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr)
  (aw1:bd awr)
  (b1 :
   ab.aQ awr≠[])
  (awD awZ:Fin (n+1))
  (aq ay:Bool)
  (ax:List (ab (n+1)))
  (bN :
   awU.bn =
    .b0 (.awt awD awZ
     aq ay) ::
     ax) :
  dE awU aw1:=by
 have kh :
   ab.aI ax=[]:=by have h:=awU.fQ;rw [bN] at h;simpa using h
 let aw2:=
  awU.pe awD awZ
   aq ay ax
   bN aw1.awA
 have wC:aw2.ax=ax:=by
  exact awU.vz awD awZ
   aq ay ax bN aw1.awA
 have r4 :
   aw2.cg=awU.bb:=by
  exact awU.uS awD awZ
   aq ay ax bN aw1.awA
 let aw4:=
  aw2.awV aw1.bF aw1.bB
   aw1.bZ aw1.awA
 let cd:=aw2.cd kh
 refine
  {dI:=n+1
   aw:=aw2.aw
   cd:=cd
   c1:=
    {awA:=aw4.fm
     bF:=aw4.fS
     bB:=aw4.fB
     bZ:=aw4.ed}
   bK:=
    ab.pc
     b1 aw2.fA
   bu:=aw4.bu
   gv:=?_
   el:=by
    dsimp [cd,
     cy.cd]
    rw [r4];simp [ab.bT]
   mO:=?_}
 ·rw [cd.fT,
   awU.fT]
  dsimp [cd,
   cy.cd]
  simp [r4]
 ·rw [bN]
  dsimp [cd,
   cy.cd]
  simp [wC]
def aky {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr)
  (aw1:bd awr)
  (awD:Fin (n+1))
  (aq:Bool)
  (ax:List (ab (n+1)))
  (bN :
   awU.bn =
    .b0 (.bG awD
     aq) ::
     ax) :
  dE awU aw1:=by
 have kh :
   ab.aI ax=[]:=by have h:=awU.fQ;rw [bN] at h;simpa using h
 let aw2:=
  awU.pg awD
   aq ax bN aw1.awA
 have wC:aw2.ax=ax:=by
  exact awU.vA awD aq
   ax bN aw1.awA
 have r4 :
   aw2.cg=awU.bb:=by
  exact awU.uT awD aq
   ax bN aw1.awA
 let aw4:=
  aw2.awV aw1.bF aw1.bB
   aw1.bZ aw1.awA
 let cd:=aw2.cd kh
 refine
  {dI:=n+1
   aw:=aw2.aw
   cd:=cd
   c1:=
    {awA:=aw4.fm
     bF:=aw4.fS
     bB:=aw4.fB
     bZ:=aw4.ed}
   bK:=by
    simp [aw2,cz.aw,
     ah.names]
   bu:=aw4.bu
   gv:=?_
   el:=by
    dsimp [cd,
     cz.cd]
    rw [r4];simp [ab.bT]
   mO:=?_}
 ·rw [cd.fT,
   awU.fT]
  dsimp [cd,
   cz.cd]
  simp [r4,ae3]
 ·rw [bN]
  dsimp [cd,
   cz.cd]
  simp [wC]
def alP {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr)
  (aw1:bd awr)
  (b1 :
   ab.aQ awr≠[])
  (aw7 awE:Fin (n+1))
  (ax:List (ab (n+1)))
  (bN :
   awU.bn =
    .b0 (.awI aw7 awE) ::
     ax) :
  dE awU aw1:=by
 have kh :
   ab.aI ax=[]:=by have h:=awU.fQ;rw [bN] at h;simpa using h
 let aw2:=
  awU.qx aw7 awE
   ax bN aw1.awA
 have wC:aw2.ax=ax:=by
  exact awU.wz aw7 awE ax
   bN aw1.awA
 have r4 :
   aw2.cg=awU.bb:=by
  exact awU.vM aw7 awE ax
   bN aw1.awA
 let aw4:=
  aw2.awV aw1.bF aw1.bB
   aw1.bZ aw1.awA
 let cd:=aw2.cd kh
 refine
  {dI:=n+1
   aw:=aw2.aw
   cd:=cd
   c1:=
    {awA:=aw4.fm
     bF:=aw4.fS
     bB:=aw4.fB
     bZ:=aw4.ed}
   bK:=
    ab.pc
     b1 aw2.fA
   bu:=aw4.bu
   gv:=?_
   el:=by
    dsimp [cd,
     cP.cd]
    rw [r4];simp [ab.bT]
   mO:=?_}
 ·rw [cd.fT,
   awU.fT]
  dsimp [cd,
   cP.cd]
  simp [r4]
 ·rw [bN]
  dsimp [cd,
   cP.cd]
  simp [wC]
def ak8 {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr)
  (aw1:bd awr)
  (aw7 awE:Fin (n+1))
  (cE cn:Bool)
  (ax:List (ab (n+1)))
  (bN :
   awU.bn =
    [.cA (.awt aw7 cE),
     .cA (.awt awE cn)] ++
     ax) :
  dE awU aw1:=by
 let aw2:=
  awU.n5 aw7 awE
   cE cn ax bN
   aw1.bF aw1.bZ
 let aw4:=
  aw2.as3 aw1.bF aw1.bB
   aw1.bZ aw1.awA
 let cd:=
  awU.pd aw7 awE
   cE cn ax bN
   aw1.bF aw1.bZ
 refine
  {dI:=n
   aw:=aw2.aw
   cd:=cd
   c1:=
    {awA:=aw4.fm
     bF:=aw4.fS
     bB:=aw4.fB
     bZ:=aw4.ed}
   bK:=by
    simp [aw2,
     cu.aw,
     bp.edges]
   bu:=aw4.bu
   gv:=aw2.y4
   el:=by
    change
     ab.bT
       (ab.b9 awE
        awU.bb _) =
      ab.bT awU.bb
    exact
     ab.qw
      awE awU.bb _
   mO:=
    awU.sM
     aw7 awE cE cn
     ax bN aw1.bF
     aw1.bZ}
def abX {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (aw1:bd awr) (b1:ab.aQ awr≠[]) (awW:ah (n+1)) (ax:List (ab (n+1))) (bN:awU.bn=.b0 awW::ax) :
  dE awU aw1:=by
 cases awW with
 | awt awD awZ aq ay=>
   exact awU.akx aw1 b1 awD awZ aq
    ay ax bN
 | bG awD aq=>exact awU.aky aw1 awD aq ax bN
 | awI aw7 awE=>exact awU.alP aw1 b1 aw7 awE ax bN
def aaX {n:ℕ} {awr:List (ab (n+1))} (awU:aB awr) (aw1:bd awr) (b1:ab.aQ awr≠[]) (awZ:Fin (n+1)) (ay:Bool) (awW:ah (n+1)) (kr:List (ab (n+1))) (bN :awU.bn = .cA (.awt awZ ay)::.b0 awW::kr) :
  dE awU aw1:=by
 let ax:=.b0 awW::kr
 have aro :
   awU.bn=.cA (.awt awZ ay)::ax:=by exact bN
 let je:=awU.afK aw1 b1 awZ ay ax aro
 let sF:=
  kr ++
   [(.cA (.awt awZ ay):ab (n+1))]
 have amX :
   je.cd.bn=.b0 awW::sF:=by
  calc
   je.cd.bn =
     ax++[.cA (.awt awZ ay)]:=
    awU.uU aw1 b1 awZ
     ay ax aro
   _=.b0 awW::sF:=by simp [ax,sF]
 let anX:=
  abX je.cd je.c1
   je.bK awW sF amX
 exact dE.aoF awU aw1 je.cd je.c1
  je.bu je.gv je.xQ
  je.el anX
end aB
structure dF {n:ℕ}
  {awr:List (ab n)}
  (awU:aB awr)
  (aw1:bd awr) where
 dI:ℕ
 aw:List (ab dI)
 c1:bd aw
 bK :
  ab.aQ aw≠[]
 bu :
  ak
   ⟨aE.aD (ab.awH awr),aw1.awA⟩
   ⟨aE.aD (ab.awH aw),c1.awA⟩
 oP :
  (ab.aI aw).length =
   (ab.aI awU.bb).length
 ng :
  ab.bT aw =
   ab.bT awU.bb
 mb :
  (ab.aI aw).length <
   (ab.aI awr).length
namespace dF
def aoF {n m:ℕ} {awr:List (ab n)} (awU:aB awr) (aw1:bd awr) {oO:List (ab m)} (wB :aB oO) (aaW:bd oO) (aeQ :ak ⟨aE.aD (ab.awH awr),aw1.awA⟩ ⟨aE.aD (ab.awH oO),aaW.awA⟩) (gv :(ab.aI oO).length = (ab.aI awr).length) (el :ab.bT wB.bb = ab.bT awU.bb) (tail :dF wB aaW) :
  dF awU aw1 where
 dI:=tail.dI
 aw:=tail.aw
 c1:=tail.c1
 bK:=tail.bK
 bu:=aeQ.trans tail.bu
 oP:=by rw [tail.oP];have mQ:=awU.fT;have au2:=wB.fT;omega
 ng:=tail.ng.trans el
 mb:=by rw [←gv];exact tail.mb
end dF
namespace aB
def anY {n:ℕ}
  {awr:List (ab n)}
  (awU:aB awr)
  (aw1:bd awr)
  (b1 :
   ab.aQ awr≠[])
  (ahv:awU.bn=[]) :
  dF awU aw1:=by
 cases n with
 | zero=>exact Fin.elim0 awU.awY
 | succ k=>
   let iF:=awU.arV ahv
   have abY :
     ab.aQ
       iF.bb≠[]:=by
    have pD:=
     (ab.jh
      iF.bH).perm.length_eq
    have amN :
      (ab.aQ awr).length =
       (ab.aQ
        iF.bb).length:=by simpa using pD
    intro apG;apply b1;apply avi.mp;rw [amN,apG];rfl
   have agi :
     ab.awH iF.bb≠[]:=by
    intro al3
    cases lI :
      ab.aQ
       iF.bb with
    | nil=>exact abY lI
    | cons awY edges=>
      have arX :
        awY ∈
         ab.aQ
          iF.bb:=by simp [lI]
      have aoG :
        awY ∈
         ab.c9
          iF.bb:=
       (ab.e9
        iF.bb awY).mp arX
      have aqX :
        awY ∈
         (ab.awH
          iF.bb).map ai:=
       (ab.ev
        iF.bb awY).mpr
         (Or.inr aoG)
      simp [al3] at aqX
   let aw4:=
    iF.cancel aw1.bF aw1.bB
     aw1.bZ aw1.awA agi
   let aw:=iF.jj aw1.awA
   have bK :
     ab.aQ aw≠[]:=by
    intro zc
    have ahP:=
     ab.iV
      iF.awY iF.bb
       (iF.pk aw1.awA)
    change
     (ab.aQ aw).map
       (az.jX iF.awY) =
      ab.aQ
       iF.bb at ahP
    rw [zc] at ahP;exact abY (by simpa using ahP.symm)
   have ahP:=
    ab.e1
     iF.awY iF.bb
      (iF.pk aw1.awA)
   have akN :
     (ab.aI aw).length =
      (ab.aI
       awU.bb).length:=by
    have pD:=aw9 List.length ahP
    have amW :
      (ab.aI aw).length =
       (ab.aI
        iF.bb).length:=by
     simpa [aw,
      ej.jj] using
       pD
    exact amW
   refine
    {dI:=k
     aw:=aw
     c1:=
      {awA:=aw4.fm
       bF:=aw4.fS
       bB:=aw4.fB
       bZ:=aw4.ed}
     bK:=bK
     bu:=aw4.bu
     oP:=akN
     ng:=by
      change
       ab.bT
         (ab.b9
          awU.awY awU.bb _) =
        ab.bT awU.bb
      exact
       ab.qw
        awU.awY awU.bb _
     mb:=?_}
   rw [akN,awU.fT];omega
def aiD {n:ℕ}
  {awr:List (ab (n+1))}
  (awU:aB awr)
  (aw1:bd awr)
  (awZ:Fin (n+1)) (ay:Bool)
  (bN :
   awU.bn =
    [.cA (.awt awZ ay)]) :
  dF awU aw1:=by
 let closure:=awU.u0 awZ ay bN
 let aw4:=
  closure.close aw1.bF aw1.bB
   aw1.bZ aw1.awA
 refine
  {dI:=n+1
   aw:=closure.aw
   c1:=
    {awA:=aw4.fm
     bF:=aw4.fS
     bB:=aw4.fB
     bZ:=aw4.ed}
   bK:=by
    simp [closure,dA.aw,
     ah.names]
   bu:=aw4.bu
   oP:=by
    simp [closure,dA.aw,
     aB.u0]
   ng:=by
    simp [closure,dA.aw,
     aB.u0,
     ab.bT]
   mb:=?_}
 rw [awU.fT]
 simp [closure,dA.aw,
  aB.u0]
private inductive aik {n:ℕ} {awr:List (ab n)} (awU:aB awr) (aw1:bd awr):Type
 | resolved (p3:dF awU aw1)
 | aiE (j9:dE awU aw1)
def alQ {n:ℕ} {awr:List (ab n)} (awU:aB awr) (aw1:bd awr) (b1:ab.aQ awr≠[]) :
  aik awU aw1:=by
 cases n with
 | zero=>exact Fin.elim0 awU.awY
 | succ k=>
   cases awU.ajF aw1.bB with
   | iF ahv=>exact .resolved (awU.anY aw1 b1 ahv)
   | awt awZ ay bN=>exact .resolved (awU.aiD aw1 awZ ay bN)
   | structured aw7 akw bN=>
     cases aw7 with
     | b0 awW=>
       let ax:=akw.map ab.d0;have afL:awU.bn=.b0 awW::ax:=by simpa [ax,ab.d0] using bN
       exact .aiE
        (abX awU aw1 b1 awW ax afL)
     | awt awZ ay=>
       cases akw with
       | nil=>
         exact .resolved (awU.aiD aw1 awZ ay (by
          simpa [ab.d0] using bN))
       | cons awE as4=>
         let kr:=as4.map ab.d0;cases awE with
         | awt anZ cn=>
           have afL :
             awU.bn =
              [.cA (.awt awZ ay),.cA (.awt anZ cn)] ++
               kr:=by simpa [kr,ab.d0] using bN
           exact .aiE
            (awU.ak8 aw1 awZ anZ ay cn kr afL)
         | b0 awW=>
           have afL :
             awU.bn =
              .cA (.awt awZ ay) ::
               .b0 awW::kr:=by simpa [kr,ab.d0] using bN
           exact .aiE
            (aaX awU aw1 b1 awZ ay awW kr afL)
def agk {n:ℕ} {awr:List (ab n)} {awU:aB awr} {aw1:bd awr} (j9:dE awU aw1) (tail:dF j9.cd j9.c1) :dF awU aw1:=
 dF.aoF awU aw1 j9.cd j9.c1
  j9.bu j9.gv j9.el tail
noncomputable def amx {n:ℕ}
  {awr:List (ab n)}
  (ss:ℕ)
  (awU:aB awr)
  (aw1:bd awr)
  (b1 :
   ab.aQ awr ≠ [])
  (anC:awU.bn.length ≤ ss) :
  dF awU aw1:=by
 cases alQ awU aw1 b1 with
 | resolved p3=>exact p3
 | aiE j9=>
   have tk:0 < ss:=by
    have ass:=j9.mO
    omega
   have y6 :
     j9.cd.bn.length ≤ ss - 1:=by
    have ass:=j9.mO
    omega
   exact agk j9
    (amx (ss - 1) j9.cd j9.c1
     j9.bK y6)
termination_by ss
decreasing_by
 apply awo
 ·exact tk
 ·omega
def resolve {n:ℕ} {awr:List (ab n)} (awU:aB awr) (aw1:bd awr) (b1 :ab.aQ awr≠[]) :dF awU aw1:=
 amx awU.bn.length awU aw1
  b1 (le_refl _)
end aB
structure xR {n:ℕ}
  {awr:List (ab n)}
  (aw1:bd awr) where
 dI:ℕ
 aw:List (ab dI)
 c1:bd aw
 bK :
  ab.aQ aw≠[]
 w5 :
  i9 (ab.aI aw)
 p4 :
  (ab.aI aw).length ≤
   (ab.aI awr).length
 bu :
  ak
   ⟨aE.aD (ab.awH awr),aw1.awA⟩
   ⟨aE.aD (ab.awH aw),c1.awA⟩
namespace bd
noncomputable def zY {n:ℕ}
  {awr:List (ab n)}
  (ss:ℕ)
  (aw1:bd awr)
  (b1 :
   ab.aQ awr ≠ [])
  (anC :
   (ab.aI awr).length ≤ ss) :
  xR aw1:=by
 by_cases ajB :
   Nonempty
    (kq
     (ab.aI awr))
 ·cases n with
  | zero=>
    let awU:=Classical.choice ajB
    exact Fin.elim0 awU.awY
  | succ k=>
    let aqf:=Classical.choice ajB
    let arY:=
     aB.lift aqf
    let p3:=
     arY.resolve aw1 b1
    have tk:0 < ss:=by
     have:=p3.mb
     omega
    have y6 :
      (ab.aI
        p3.aw).length ≤
       ss - 1:=by
     have:=p3.mb
     omega
    let tail:=
     zY (ss - 1)
      p3.c1
      p3.bK y6
    exact
     {dI:=tail.dI
      aw:=tail.aw
      c1:=tail.c1
      bK:=
       tail.bK
      w5:=tail.w5
      p4:=by
       have apG:=tail.p4
       have ait:=p3.mb
       omega
      bu:=
       p3.bu.trans tail.bu}
 ·exact
   {dI:=n
    aw:=awr
    c1:=aw1
    bK:=b1
    w5:=
     ⟨fun awU=>ajB ⟨awU⟩⟩
    p4:=le_rfl
    bu:=ak.refl _}
termination_by ss
decreasing_by
 all_goals
  exact awo (by assumption) (by omega)
def aec {n:ℕ} {awr:List (ab n)} (aw1:bd awr) (b1 :ab.aQ awr≠[]) :xR aw1:=
 zY
  (ab.aI awr).length
  aw1 b1 (le_refl _)
end bd
inductive arZ {n:ℕ}
  (aws:List (ad (Fin n)))
 | awt (a:Fin n) (awX:gg aws a)
 | bG (a:Fin n) (awX:dC aws a)
 | awK (a:Fin n) (awX:pZ aws a)
   (as5:awX.hJ≠[])
lemma jV {n:ℕ} (aws:List (ad (Fin n))) (nP:k9 aws) (awM:i9 aws) (eT:aws≠[]) :
  Nonempty (aZ aws):=by obtain ⟨d,f,rfl⟩:=List.exists_cons_of_ne_nil eT;exact auf (rk (d::f) _ (nP (ai d) (by simp))) (⟨·⟩) fun b c=>⟨(Classical.choice (adO _ _ b c)).auq.ro nP awM⟩
structure p5 {n:ℕ}
  {awr:List (ab n)}
  (aw1:bd awr) where
 dI:ℕ
 aw:List (ab dI)
 c1:bd aw
 bK :
  ab.aQ aw≠[]
 mU :
  ab.aI aw=[]
 bu :
  ak
   ⟨aE.aD (ab.awH awr),aw1.awA⟩
   ⟨aE.aD (ab.awH aw),c1.awA⟩
namespace bd
noncomputable def abZ {n:ℕ}
  {awr:List (ab n)}
  (ss:ℕ)
  (aw1:bd awr)
  (b1 :
   ab.aQ awr ≠ [])
  (awM :
   i9 (ab.aI awr))
  (anC :
   (ab.aI awr).length ≤ ss) :
  p5 aw1:=by
 by_cases jq :
   ab.aI awr = []
 ·exact
   {dI:=n
    aw:=awr
    c1:=aw1
    bK:=b1
    mU:=jq
    bu:=ak.refl _}
 ·let feature:=
   Classical.choice
    (jV
     (ab.aI awr)
     aw1.oN
     awM jq)
  let dH:=
   bS.lift feature
  have aoH :
    dH.gu = feature:=by
   dsimp [dH]
   cases feature<;>rfl
  let aw4:=
   dH.extract aw1.bF aw1.bB
    aw1.bZ aw1.awA
  let aeR :
    bd dH.aw:=
   {awA:=aw4.fm
    bF:=aw4.fS
    bB:=aw4.fB
    bZ:=
     aw4.ed}
  have agl :
    ab.aQ
      dH.aw ≠ []:=
   dH.rn
  let mN:=
   aeR.aec
    agl
  have amY :
    (ab.aI
      dH.aw).length <
     (ab.aI awr).length:=by
   rw [dH.w1,aoH]
   exact feature.ai0
  have auy :
    (ab.aI
      mN.aw).length <
     (ab.aI awr).length:=
   mN.p4.trans_lt
    amY
  have tk:0 < ss:=by
   omega
  have y6 :
    (ab.aI
      mN.aw).length ≤
     ss - 1:=by
   omega
  let tail:=
   abZ (ss - 1)
    mN.c1
    mN.bK
    mN.w5 y6
  exact
   {dI:=tail.dI
    aw:=tail.aw
    c1:=tail.c1
    bK:=
     tail.bK
    mU:=tail.mU
    bu:=
     aw4.bu.trans
      (mN.bu.trans tail.bu)}
termination_by ss
decreasing_by
 exact awo tk (by omega)
def agA {n:ℕ} {awr:List (ab n)} (aw1:bd awr) (b1 :ab.aQ awr≠[]) (awM :i9 (ab.aI awr)) :p5 aw1:=
 abZ
  (ab.aI awr).length
  aw1 b1 awM (le_refl _)
def agm {n:ℕ}
  (aws:List (ad (Fin n)))
  (awA:(aE.aD aws).af)
  (awM:i9 aws) :
  p5
   (bd.qu aws awA):=by
 let y7:=bd.qu aws awA
 have arv:aws≠[]:=by
  simpa only [aE.cT] using
   awA.2.1 (0:(aE.aD aws).aV)
 have aoI :
   i9
    (ab.aI
     (ab.qu aws)):=by simpa using awM
 have ail :
   ab.aI
     (ab.qu aws)≠[]:=by simpa using arv
 let feature:=
  Classical.choice
   (jV
    (ab.aI
     (ab.qu aws))
    y7.oN
    aoI ail)
 let dH:=bS.lift feature
 let aw4:=
  dH.extract y7.bF
   y7.bB y7.bZ
   y7.awA
 let aeR :
   bd dH.aw:=
  {awA:=aw4.fm
   bF:=aw4.fS
   bB:=aw4.fB
   bZ:=aw4.ed}
 let mN:=
  aeR.aec
   dH.rn
 let tail:=
  mN.c1.agA
   mN.bK
   mN.w5
 exact
  {dI:=tail.dI
   aw:=tail.aw
   c1:=tail.c1
   bK:=tail.bK
   mU:=tail.mU
   bu:=
    aw4.bu.trans
     (mN.bu.trans tail.bu)}
end bd
structure bA where
 cb:ℕ
 awL:List (bm cb)
 aa6:awL≠[]
 lJ:(bm.cp awL).Nodup
 awA :
  (aE.aD (bm.a2 awL)).af
namespace bA
def eF (awT:bA) :bh:=⟨aE.aD (bm.a2 awT.awL),awT.awA⟩
def aa7 (awT:bA) :List (bm (awT.cb+1)):=awT.awL.map bm.ahL
def mr (awT:bA) :List (ab (awT.cb+1)):=awT.aa7.map ab.d0
def iu (awT:bA) :List (ab (awT.cb+1)):=
 .awB (.awP (jY.awD awT.cb)) ::
  awT.mr ++
   [.awB (.awQ (jY.awD awT.cb))]
@[simp]
lemma arp (awT:bA) :ab.awH awT.mr = P2.a6
    (bm.a2 awT.awL):=by rw [mr,ab.wY,aa7,bm.aih]
@[simp]
lemma aaY (awT:bA) :ab.awH awT.iu = jY.ch
    (bm.a2 awT.awL):=by simp [iu,jY.ch]
@[simp]
lemma aeS (awT:bA) :
  ab.aI awT.mr=[]:=by rw [mr];induction awT.aa7<;>simp_all
@[simp]
lemma aob (awT:bA) :ab.aI awT.iu = [.awP (jY.awD awT.cb),
    .awQ (jY.awD awT.cb)]:=by simp [iu]
@[simp]
lemma aoc (awT:bA) :ab.aQ awT.mr = (bm.cp awT.awL).map
    Fin.castSucc:=by rw [mr,ab.rl,aa7,bm.ahM]
@[simp]
lemma tV (awT:bA) :ab.aQ awT.iu = (bm.cp awT.awL).map
    Fin.castSucc:=by simp [iu]
lemma akz (awT:bA) :
  bm.cp awT.awL≠[]:=by
 cases a:awT.awL with
 | nil=>exact (awT.aa6 a).elim
 | cons c d=>cases c<;>(try rename_i b; cases b)<;>simp [bm.yY,bm.names,ah.names]
lemma ya (awT:bA) :
  ab.aQ awT.iu≠[]:=by simpa using awT.akz
lemma alR (awT:bA) :
  ab.IsSeparated awT.iu:=by rw [ab.IsSeparated,aq0];intro e b d;obtain ⟨o,-,h⟩:=at2.mp (awT.tV▸(ab.e9 _ e).mpr d);simp [ai] at b;exact asl o (h.trans b)
lemma ak9 (awT:bA) :
  ab.bx awT.iu:=by simp [iu,ab.bx,mr,or_imp,forall_and]
lemma aim (awT:bA) :(ab.aQ
   awT.iu).Nodup:=by
 rw [tV]
 exact awT.lJ.map
  (atX awT.cb)
lemma ajI (awT:bA) :
  bd awT.iu where
 awA:=awT.aaY▸jY.dg _ awT.awA
 bF:=awT.alR
 bB:=awT.ak9
 bZ:=awT.aim
def akO (awT:bA) :
  aB awT.iu where
 awY:=jY.awD awT.cb
 b8:=false
 bn:=awT.mr
 bb:=[]
 bH:=by exact afs _
 fQ:=awT.aeS
def fI (awT:bA) :dF awT.akO awT.ajI:=
 awT.akO.resolve awT.ajI
  awT.ya
lemma yb (awT:bA) :(ab.aI
   awT.fI.aw).length < 2:=by simpa using awT.fI.mb
lemma mc (awT:bA) :ab.aI awT.fI.aw=[]:=avi.mp awT.fI.oP
lemma wD (awT:bA) :ab.bT awT.fI.aw=0:=awT.fI.ng
lemma w6 (awT:bA) :ak awT.eF ⟨aE.aD (ab.awH awT.fI.aw),
    awT.fI.c1.awA⟩:=by
 refine (aoE awT.aaY (jY.cw _ ?_ awT.awA)).trans awT.fI.bu;cases c:awT.awL with
 | nil=>exact (awT.aa6 c).elim
 | cons e f=>rw [bm.uY];cases e<;>(try rename_i d; cases d)<;>simp [bm.aws,ah.aws,eH]
def atF (awT:bA) :p5 awT.fI.c1:=
 awT.fI.c1.agA
  awT.fI.bK
  (ac1 awT.yb)
end bA
namespace bd
def pl {n:ℕ} {awr:List (ab n)} (aw1:bd awr) (b1 :ab.aQ awr≠[]) (me :ab.aI awr=[]) :
  bA where
 cb:=n
 awL:=
  ab.aa5 awr aw1.bB
   me
 aa6:=
  ab.tT
   awr aw1.bB me b1
 lJ:=by rw [←ab.rl,←ab.rC awr aw1.bB me];exact aw1.bZ
 awA:=by
  simpa only [ab.qv awr aw1.bB me] using
   aw1.awA
lemma mA {n:ℕ} {awr:List (ab n)} (aw1:bd awr) (b1 :ab.aQ awr≠[]) (me :ab.aI awr=[]) :ab.awH awr = bm.a2 (aw1.pl b1 me).awL:=
 ab.qv
  awr aw1.bB me
end bd
structure cB where
 cb:ℕ
 awx:List (ah cb)
 vB:awx≠[]
 lJ:(ah.cp awx).Nodup
 awA :
  (aE.aD (ah.a2 awx)).af
namespace cB
def eF (awT:cB) :bh:=⟨aE.aD (ah.a2 awT.awx),awT.awA⟩
def dM (awT:cB) :bV:=ah.dM awT.awx
lemma awJ (awT:cB) :awT.dM.ix:=
 ah.x8
  awT.awx awT.vB
end cB
namespace bA
def fL (awT:bA) :bA:=
 awT.fI.c1.pl
  awT.fI.bK
  awT.mc
lemma fc (awT:bA) :bm.bT
   awT.fL.awL=0:=by have a:=awT.wD;rw [ab.rC awT.fI.aw awT.fI.c1.bB awT.mc] at a;simpa [fL,bd.pl] using a
lemma tf (awT:bA) :ak awT.eF
   awT.fL.eF:=by exact aoE (bd.mA _ awT.fI.bK awT.mc).symm awT.w6
def adj (awT:bA) (ai3 :bm.bT awT.awL=0) :List (ah awT.cb):=
 Classical.choose
  (bm.lj awT.awL ai3)
lemma ms (awT:bA) (ai3 :bm.bT awT.awL=0) :awT.awL = (awT.adj ai3).map .b0:=
 aix
  (bm.lj awT.awL ai3)
lemma ai8 (awT:bA) (ai3 :bm.bT awT.awL=0) :
  awT.adj ai3≠[]:=by intro a;apply awT.aa6;rw [awT.ms ai3,a];rfl
def qQ (awT:bA) :
  cB where
 cb:=awT.fL.cb
 awx:=
  awT.fL.adj
   awT.fc
 vB:=
  awT.fL.ai8
   awT.fc
 lJ:=by rw [←bm.afE,←awT.fL.ms awT.fc];exact awT.fL.lJ
 awA:=by rw [←bm.wX,←awT.fL.ms awT.fc];exact awT.fL.awA
lemma tW (awT:bA) :ak awT.eF
   awT.qQ.eF:=by exact aoE (by rw [awT.fL.ms awT.fc]; exact (bm.wX _).symm) awT.tf
def xA (awT:bA) :bV:=awT.qQ.dM
lemma aed (awT:bA) :awT.xA.ix:=awT.qQ.awJ
end bA
structure oQ where
 normalize :
  {n:ℕ} →
   {awr:List (ab n)} →
   (aw1:bd awr) →
   ab.aQ awr≠[] →
   ab.aI awr=[] →
   dj
    ⟨aE.aD (ab.awH awr),aw1.awA⟩
structure kH where
 bu :
  (awT:cB) →
   ak awT.eF
    (gH awT.dM awT.awJ)
structure jr where
 bu :
  (awT:bA) →
   ak awT.eF
    (gH awT.xA awT.aed)
namespace kH
lemma adS (normalizer:kH) :
  jr where
 bu awT:=
  awT.tW.trans
   (normalizer.bu awT.qQ)
end kH
namespace jr
def normalize (normalizer:jr) (awT:bA) :
  dj awT.eF where
 dM:=awT.xA
 awJ:=awT.aed
 bu:=normalizer.bu awT
def agn (normalizer:jr) :
  oQ where
 normalize aw1 b1 me:=by
  let awT:=
   aw1.pl
    b1 me
  have mQ :
    (⟨aE.aD (ab.awH _),aw1.awA⟩ :bh) =
     awT.eF:=by
   apply bh.ext
   exact aw9 aE.aD
    (aw1.mA b1 me)
  rw [mQ];exact normalizer.normalize awT
end jr
def aco (awT:oQ) :
  abS where
 normalize aws awA awM:=by
  let extraction:=
   bd.agm
    aws awA awM
  have aqY :
    ak
     ⟨aE.aD aws,awA⟩
     ⟨aE.aD (ab.awH extraction.aw),
      extraction.c1.awA⟩:=by simpa using extraction.bu
  exact
   (awT.normalize extraction.c1 extraction.bK extraction.mU).vs
    aqY
def aeT (awT:oQ) (P:bh) (jR:P.bR.IsConnected) :dj P:=
 alD
  (aco awT)
  P jR
end Pairing
end q3
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY.Topology.aA
namespace aa
open au
namespace q3
namespace Pairing
namespace ah
@[simp]
lemma ar0 {n:ℕ} (awS awR:List (ah n)) :cp (awS++awR) =
   cp awS++cp awR:=by simp [cp]
@[simp]
lemma uV {n:ℕ} (awx:List (ah n)) (awY:Fin n) :awY∈(a2 awx).map ai ↔
   awY∈cp awx:=by
 induction awx with
 | nil=>simp
 | cons awW awx ih=>simp [ih,kE,aif]
lemma ami {n:ℕ} {awS awR:List (ah n)} (zx:awS.Perm awR) :
  (a2 awS).Perm (a2 awR):=by
 simpa [a2] using
  (zx.map aws).flatten
lemma y8 {n:ℕ} {awS awR:List (ah n)} (zx:awS.Perm awR) :
  (cp awS).Perm (cp awR):=by
 simpa [cp] using
  (zx.map names).flatten
lemma ab0 {n:ℕ} {awS awR:List (ah n)} (zx:awS.Perm awR) :((a2 awS).map ai).Perm ((a2 awR).map ai):=(ami zx).map ai
lemma zJ {n:ℕ} {awS awR:List (ah n)} (zx:awS.Perm awR) (awA :(aE.aD (a2 awS)).af) :(aE.aD (a2 awR)).af:=
 aE.cV
  (ab0 zx) awA
end ah
namespace qR
def p6 {n:ℕ}:ah n→Bool
 | .awt _ _ _ _=>true
 | _=>false
def an0 {n:ℕ}:ah n→Bool
 | .bG _ _=>true
 | _=>false
def aqg {n:ℕ}:ah n→Bool
 | .awI _ _=>true
 | _=>false
def nh {n:ℕ} (awx:List (ah n)) :List (ah n):=awx.filter fun awW=>!p6 awW
def nU {n:ℕ} (awx:List (ah n)) :List (ah n):=awx.filter p6
def gB {n:ℕ} (awx:List (ah n)) :List (ah n):=nh awx++nU awx
def d8 {n:ℕ} :List (ah n)→List (ah n)
 | []=>[]
 | .awI aw7 awE::awx=>.bG awE false ::.bG aw7 false ::d8 awx
 | awW::awx=>awW::d8 awx
def iv (p n:ℕ) :List (bV.eA p n):=
 (List.ofFn fun i:Fin p=>[bV.eA.a i,bV.eA.b i]).flatten ++
  (List.ofFn fun i:Fin n=>[bV.eA.c i,bV.eA.h i]).flatten
def gw (p n:ℕ) :List (bV.ea p n):=
 (List.ofFn fun i:Fin p=>[bV.ea.a i]).flatten ++
  (List.ofFn fun i:Fin n=>[bV.ea.c i,bV.ea.h i]).flatten
lemma afM (p n:ℕ) :
  (iv p n).Nodup:=by simp [iv,auA,List.nodup_flatten,List.pairwise_ofFn];grind
lemma ag6 (p n:ℕ) (awY:bV.eA p n) :
  awY∈iv p n:=by
 cases awY<;>
  simp [iv]
lemma adk (p n:ℕ) :
  (gw p n).Nodup:=by simp [gw,auA,List.nodup_flatten,List.pairwise_ofFn];grind
lemma aeU (p n:ℕ) (awY:bV.ea p n) :
  awY∈gw p n:=by
 cases awY<;>
  simp [gw]
@[simp]
lemma aoJ (p n:ℕ) :(iv p n).length =
   2*p+2*n:=by simp [iv,avj,avN]
@[simp]
lemma am9 (p n:ℕ) :(gw p n).length =
   p+2*n:=by simp [gw,avj,avN]
lemma lr {n:ℕ} (awx:List (ah n)) :
  (gB awx).Perm awx:=by simpa [gB,nh,nU] using List.filter_append_perm (!p6 ·) awx
lemma aeV {n:ℕ} (aw3 awx aw5:List (ah n)) :(aw3++gB awx++aw5).Perm
   (aw3++awx++aw5):=by simpa using ((lr awx).append_left aw3).append_right aw5
lemma ain {n:ℕ} (awx:List (ah n)) :ah.de awx =
   awx.countP an0:=by
 induction awx with
 | nil=>rfl
 | cons b _ ih=>cases b<;>simp [ah.de,an0,ih,av7]; omega
lemma ajJ {n:ℕ} (awx:List (ah n)) :ah.eu awx =
   awx.countP aqg:=by
 induction awx with
 | nil=>rfl
 | cons b _ ih=>cases b<;>simp [ah.eu,aqg,ih,av7]; omega
lemma aio {n:ℕ} (awx:List (ah n)) :ah.ee awx =
   awx.countP p6:=by
 induction awx with
 | nil=>rfl
 | cons b _ ih=>cases b<;>simp [ah.ee,p6,ih,av7]; omega
lemma adl {n:ℕ} (awx:List (ah n)) :(ah.cp awx).length = ah.de awx + 2*ah.eu awx +
    2*ah.ee awx:=by
 induction awx with
 | nil=>rfl
 | cons b _ ih=>cases b<;>simp [ah.names,ah.de,
   ah.eu,ah.ee,ih]<;>omega
lemma u1 {n:ℕ} {awS awR:List (ah n)} (zx:awS.Perm awR) :ah.de awS = ah.de awR ∧ ah.eu awS = ah.eu awR ∧ ah.ee awS =
    ah.ee awR:=by simp [ain,ajJ,aio,zx.countP_eq]
lemma ajK {n:ℕ} {awS awR:List (ah n)} (zx:awS.Perm awR) :ah.dM awS =
   ah.dM awR:=by simp [ah.dM,u1 zx]
lemma cB.amy (awT:cB) (awY:Fin awT.cb) :awY ∈
   ah.cp awT.awx:=by
 have:=awT.awA.2.2.2 awY;rw [aE.l9] at this
 exact (ah.uV _ _).1
  (afp.1 (by omega))
def rG {afN Target:Type*} [DecidableEq afN] [DecidableEq Target] (ot:List afN) (targetNames:List Target) (aeZ:ot.Nodup) (alS:∀ aww:afN,aww∈ot) (ai9:targetNames.Nodup) (alT:∀ awv:Target,awv∈targetNames) (length_eq:ot.length=targetNames.length) :afN ≃ Target:=
 (aeZ.getEquivOfForallMemList
   ot alS).symm |>.trans
  ((finCongr length_eq).trans (ai9.getEquivOfForallMemList targetNames alT))
lemma y9 {afN Target:Type*} [DecidableEq afN] [DecidableEq Target] (ot:List afN) (targetNames:List Target) (aeZ:ot.Nodup) (alS:∀ aww:afN,aww∈ot) (ai9:targetNames.Nodup) (alT:∀ awv:Target,awv∈targetNames) (length_eq:ot.length=targetNames.length) :ot.map (rG ot targetNames aeZ alS ai9 alT length_eq) =
   targetNames:=by
 refine List.ext_getElem (by simpa using length_eq) fun i _ _=>?_
 simp [rG,aeZ]
inductive ib
 | bG
 | awI
 | awt
 deriving DecidableEq
def afO {n:ℕ}:ah n→ib
 | .bG _ _=>.bG
 | .awI _ _=>.awI
 | .awt _ _ _ _=>.awt
def lK {n:ℕ} (awx:List (ah n)) :List ib:=awx.map afO
def gx {n:ℕ} :List (ah n)→Fin n→Bool
 | [],_=>false
 | .bG anchor aw0::awx,awY=>
   if awY=anchor then aw0
   else gx awx awY
 | .awI aw7 awE::awx,awY=>
   if awY=aw7 then false
   else if awY=awE then false
   else gx awx awY
 | .awt awD awZ
    aq ay::awx,awY=>
   if awY=awD then aq
   else if awY=awZ then ay
   else gx awx awY
def aee {n:ℕ} {awF:Type*} (bz:Fin n ≃ awF) :ah n→List (ad awF)
 | .bG anchor _=>[.awP (bz anchor),.awP (bz anchor)]
 | .awI aw7 awE=>[.awP (bz aw7),.awP (bz awE),.awQ (bz aw7),.awQ (bz awE)]
 | .awt awD awZ _ _=>[.awP (bz awD),.awP (bz awZ),.awQ (bz awD)]
def ni {n:ℕ} {awF:Type*} (bz:Fin n ≃ awF) :List (ah n)→List (ad awF)
 | []=>[]
 | awW::awx=>aee bz awW ++ ni bz awx
def iG {awF:Type*} :List ib→List awF→List (ad awF)
 | [],_=>[]
 | .bG::kinds,awY::names=>[.awP awY,.awP awY]++iG kinds names
 | .awI::kinds,aw7::awE::names=>[.awP aw7,.awP awE,.awQ aw7,.awQ awE] ++ iG kinds names
 | .awt::kinds,awD::awZ::names=>[.awP awD,.awP awZ,.awQ awD] ++ iG kinds names
 | _,_=>[]
lemma o5 {n:ℕ} {awF:Type*} (bz:Fin n ≃ awF) (awx:List (ah n)) :ni bz awx = iG (lK awx)
    ((ah.cp awx).map bz):=by
 induction awx with
 | nil=>rfl
 | cons awW awx ih=>
   cases awW<;>
    simp [ni,aee,lK,afO,ah.cp,ah.names,iG,ih]
lemma xS {n:ℕ} (awx:List (ah n)) :lK (nU awx) = List.replicate (ah.ee awx)
    ib.awt:=by
 induction awx with
 | nil=>rfl
 | cons b bs ih=>cases b<;>simp_all [nU,lK,p6,afO,List.filter_cons,
   ah.ee,avO 1,au6]
lemma sy {n:ℕ} (awx:List (ah n)) (an1:ah.de awx=0) :lK (nh awx) = List.replicate (ah.eu awx)
    ib.awI:=by
 induction awx with
 | nil=>rfl
 | cons b bs ih=>cases b<;>simp_all [nh,lK,p6,afO,
   ah.de,ah.eu,avO 1,au6]
lemma tg {n:ℕ} (awx:List (ah n)) (an1:ah.eu awx=0) :lK (nh awx) = List.replicate (ah.de awx)
    ib.bG:=by
 induction awx with
 | nil=>rfl
 | cons b bs ih=>cases b<;>simp_all [nh,lK,p6,afO,
   ah.de,ah.eu,avO 1,au6]
lemma rH {n:ℕ} (awx:List (ah n)) (an1:ah.de awx=0) :lK (gB awx) = List.replicate (ah.eu awx) ib.awI ++ List.replicate (ah.ee awx)
     ib.awt:=by
 rw [gB,lK,alg]
 exact congrArg₂ (·++·) (sy awx an1)
  (xS awx)
lemma sz {n:ℕ} (awx:List (ah n)) (an1:ah.eu awx=0) :lK (gB awx) = List.replicate (ah.de awx) ib.bG ++ List.replicate (ah.ee awx)
     ib.awt:=by
 rw [gB,lK,alg]
 exact congrArg₂ (·++·) (tg awx an1)
  (xS awx)
lemma aeW {Index awF:Type*} (indices:List Index) (aw7 awE:Index→awF) (kinds:List ib) (names:List awF) :iG (List.replicate indices.length ib.awI ++ kinds)
    ((indices.map fun i=>[aw7 i,awE i]).flatten ++
     names) =
   (indices.map fun i=>
    [.awP (aw7 i),.awP (awE i),.awQ (aw7 i),.awQ (awE i)]).flatten ++
    iG kinds names:=by induction indices<;>simp_all [iG,au6]
lemma adm {Index awF:Type*} (indices:List Index) (awY:Index→awF) (kinds:List ib) (names:List awF) :iG (List.replicate indices.length ib.bG ++ kinds)
    ((indices.map fun i=>[awY i]).flatten++names) =
   (indices.map fun i=>
    [.awP (awY i),.awP (awY i)]).flatten ++
    iG kinds names:=by induction indices<;>simp_all [iG,au6]
lemma za {Index awF:Type*} (indices:List Index) (awD awZ:Index→awF) :iG (List.replicate indices.length ib.awt)
    (indices.map fun i=>[awD i,awZ i]).flatten =
   (indices.map fun i=>
    [.awP (awD i),.awP (awZ i),
     .awQ (awD i)]).flatten:=by induction indices<;>simp_all [iG,au6]
lemma adn (p n:ℕ) :iG (List.replicate p ib.awI ++ List.replicate n ib.awt) (iv p n) =
   bV.aT p n:=by
 have h1:=aeW (List.ofFn fun i:Fin p=>i) bV.eA.a
  .b (.replicate n .awt) ((List.ofFn fun i:Fin n=>i).map fun i=>[.c i,.h i]).flatten
 have h2:=za (List.ofFn fun i:Fin n=>i)
  (bV.eA.c (p:=p)) .h
 simp [awp,anp] at h1 h2;simp [iv,h1,h2,bV.aT,bV.jn,bV.iH]
lemma aaZ (p n:ℕ) :iG (List.replicate p ib.bG ++ List.replicate n ib.awt) (gw p n) =
   bV.aW p n:=by
 have h1:=adm (List.ofFn fun i:Fin p=>i)
  bV.ea.a (.replicate n .awt) ((List.ofFn fun i:Fin n=>i).map fun i=>[.c i,.h i]).flatten
 have h2:=za (List.ofFn fun i:Fin n=>i)
  (bV.ea.c (p:=p)) .h
 simp [awp,anp] at h1 h2;simp [gw,h1,h2,bV.aW,bV.gD,bV.gE]
lemma aa0 {n:ℕ} (awW:ah n) (awx:List (ah n)) (awY:Fin n) (asE :∀ head∈awW.names,∀ tail∈ah.cp awx,head≠tail) (iK :awY∈ah.cp awx) :gx (awW::awx) awY =
   gx awx awY:=by cases awW<;>simp [ah.names] at asE<;>grind [gx]
lemma nj {n:ℕ} {awF:Type*} (bz:Fin n ≃ awF) (awx:List (ah n)) (lI :(ah.cp awx).Nodup) :(ah.a2 awx).map (fz bz (gx awx)).bk =
   ni bz awx:=by
 induction awx with
 | nil=>rfl
 | cons awW awx ih=>
  rw [ah.yY,auA] at lI;rw [ah.uY,alg,ni,←ih lI.2.1];congr 1
  ·rcases awW with ⟨a,s⟩ | ⟨a,b⟩ | ⟨c,h,s,t⟩
   ·exact bp.aeG _ _ a s (by simp [gx])
   ·exact bp.agf _ _ a b (by simp [gx])
     (by simp [gx])
   ·exact acm _ _ c h s t (by simp [gx])
     (by simp_all [gx,ah.names,eq_comm])
  ·refine List.map_congr_left fun d hd=>?_
   have:=aa0 awW awx (ai d) lI.2.2
    (by simpa using List.mem_map_of_mem (f:=ai) hd)
   cases d<;>simp_all [fz,aY.bk,ai]<;>rfl
lemma akA {P:bh} {F G:bV} {a b} (h:F=G) (e:ak P (gH F a)) :
  ak P (gH G b):=by subst h; exact e
def aip
  (awT:cB)
  (o6 :
   ah.de awT.awx=0)
  (aqh :
   lK awT.awx =
    List.replicate
      (ah.eu awT.awx)
      ib.awI ++
     List.replicate
      (ah.ee awT.awx)
      ib.awt) :
  dj awT.eF:=by
 let p:=ah.eu awT.awx;let n:=ah.ee awT.awx
 let bz :
   Fin awT.cb ≃
    bV.eA p n:=
  rG
   (ah.cp awT.awx)
   (iv p n)
   awT.lJ
   (qR.cB.amy
    awT)
   (afM p n)
   (ag6 p n)
   (by simp [adl,p,n]; omega)
 have aa1:awT.dM=bV.nk p n:=by simp [cB.dM,ah.dM,p,n,o6]
 let aw6:=
  uc
   (ah.a2 awT.awx)
   (fz bz
    (gx awT.awx))
   (by rw [nj _ _ awT.lJ,o5,aqh,show (ah.cp awT.awx).map bz=_ from y9 _ _ _ _ _ _ _,adn]) awT.awA (aa1▸awT.awJ)
 exact
  {dM:=awT.dM
   awJ:=awT.awJ
   bu:=akA aa1.symm aw6.bu}
def ago
  (awT:cB)
  (atG :
   ah.eu awT.awx=0)
  (o6 :
   ah.de awT.awx≠0)
  (aqh :
   lK awT.awx =
    List.replicate
      (ah.de awT.awx)
      ib.bG ++
     List.replicate
      (ah.ee awT.awx)
      ib.awt) :
  dj awT.eF:=by
 let p:=ah.de awT.awx;let n:=ah.ee awT.awx
 let bz :
   Fin awT.cb ≃
    bV.ea p n:=
  rG
   (ah.cp awT.awx)
   (gw p n)
   awT.lJ
   (qR.cB.amy
    awT)
   (adk p n)
   (aeU p n)
   (by simp [adl,p,n]; omega)
 have aa1:awT.dM=bV.ka p n:=by simp [cB.dM,ah.dM,p,n,atG,o6]
 let aw6:=
  sL
   (ah.a2 awT.awx)
   (fz bz
    (gx awT.awx))
   (by rw [nj _ _ awT.lJ,o5,aqh,show (ah.cp awT.awx).map bz=_ from y9 _ _ _ _ _ _ _,aaZ]) awT.awA (aa1▸awT.awJ)
 exact
  {dM:=awT.dM
   awJ:=awT.awJ
   bu:=akA aa1.symm aw6.bu}
lemma yc {n:ℕ} (awx:List (ah n)) :(ah.cp (d8 awx)).Perm
   (ah.cp awx):=by
 induction awx with
 | nil=>exact .refl _
 | cons b bs ih=>
  cases b
  ·simpa [d8,ah.names] using ih
  ·exact (List.Perm.swap _ _ _).trans ((ih.cons _).cons _)
  ·simpa [d8,ah.names] using ih
lemma xB {n:ℕ} (awx:List (ah n)) :ah.eu
   (d8 awx)=0:=by
 induction awx with
 | nil=>rfl
 | cons awW awx ih=>
   cases awW<;>
    simp [d8,ah.eu,ih]
lemma abE {n:ℕ} (awx:List (ah n)) :ah.de (d8 awx) = ah.de awx +
    2*ah.eu awx:=by
 induction awx with
 | nil=>rfl
 | cons awW awx ih=>
   cases awW<;>
    simp [d8,ah.de,ah.eu,ih]<;>
    omega
lemma abF {n:ℕ} (awx:List (ah n)) :ah.ee (d8 awx) =
   ah.ee awx:=by
 induction awx with
 | nil=>rfl
 | cons awW awx ih=>
   cases awW<;>
    simp [d8,ah.ee,ih]
lemma vC {P P' Q Q':aa} (hP:P=P') (hQ:Q=Q') {vP vP'} (h:∃ vQ,ak ⟨P,vP⟩ ⟨Q,vQ⟩) :
  ∃ vQ,ak ⟨P',vP'⟩ ⟨Q',vQ⟩:=by subst hP hQ; exact h
lemma aug {n:ℕ} {w₁ w₂ w₃ w₄:List (ad (Fin n))} {v₁} (h₁:w₁.IsRotated w₂) (h₃:w₃.IsRotated w₄) (hc:(w₁.map ai).Perm (w₄.map ai)) (h:∀ v₂ v₃,ak ⟨aE.aD w₂,v₂⟩ ⟨aE.aD w₃,v₃⟩) :∃ v₄,ak ⟨aE.aD w₁,v₁⟩ ⟨aE.aD w₄,v₄⟩:=
 have v₄:=aE.cV hc v₁
 have r₁:=aE.bq h₁
 have r₃:=aE.bq h₃
 ⟨v₄,(ak.cO (Q:=⟨_,r₁.bg v₁⟩) r₁).trans ((h _ (r₃.symm.bg v₄)).trans (.cO r₃))⟩
lemma aqi {P Q:aa} (e:av P Q) (vP:P.af):∃ vQ,ak ⟨P,vP⟩ ⟨Q,vQ⟩:=⟨e.bg vP,.cO e⟩
lemma akB {P Q R:aa} {vP:P.af} (h:∃ vQ,ak ⟨P,vP⟩ ⟨Q,vQ⟩) (h':∀ vQ,∃ vR,ak ⟨Q,vQ⟩ ⟨R,vR⟩) :∃ vR,ak ⟨P,vP⟩ ⟨R,vR⟩:=let ⟨_,h⟩:=h; let ⟨vR,h'⟩:=h' _; ⟨vR,h.trans h'⟩
lemma aar {n:ℕ} (anchor aw7 awE:Fin n) (aw3 aw5:List (ah n)) (lI :(ah.cp (ah.bG anchor false ::aw3 ++ ah.awI aw7 awE ::aw5)).Nodup) (aS :(aE.aD (ah.a2 (ah.bG anchor false ::aw3 ++ ah.awI aw7 awE ::aw5))).af) :∃ cq :(aE.aD (ah.a2 (ah.bG anchor false ::aw3 ++ ah.bG awE false ::ah.bG aw7 false ::aw5))).af,ak ⟨aE.aD (ah.a2 (ah.bG anchor false ::aw3 ++ ah.awI aw7 awE ::aw5)),aS⟩ ⟨aE.aD (ah.a2 (ah.bG anchor false ::aw3 ++ ah.bG awE false ::ah.bG aw7 false ::aw5)),
     cq⟩:=by
 simp [ah.names,auA] at lI
 have hr:=aE.bq (rg.zz
  anchor aw7 awE (ah.a2 aw3) (ah.a2 aw5))
 have v:=hr.symm.bg (aE.cV
  (auC.2 fun _=>by simp [ah.aws,aL,aoP]; omega) aS)
 refine ⟨by simpa [ah.aws,aL] using hr.bg v,?_⟩
 simpa [rg.aww,eR.pJ,ah.aws,aL] using
  (rg.cw anchor aw7 awE _ _ (by grind) (by grind)
   (by grind) (by simp; grind) (by simp; grind) (by simp; grind) (by simp; grind)
   (by simp; grind) (by simp; grind)
   (by simpa [rg.aww,eR.pJ,ah.aws,aL]
    using aS) v).trans (.cO (Q:=⟨_,hr.bg v⟩) hr)
lemma abG {n:ℕ} (anchor:Fin n) (aw3 remaining:List (ah n)) (lI :(ah.cp (ah.bG anchor false ::aw3++remaining)).Nodup) (aS :(aE.aD (ah.a2 (ah.bG anchor false ::aw3++remaining))).af) :∃ cq :(aE.aD (ah.a2 (ah.bG anchor false ::aw3++d8 remaining))).af,ak ⟨aE.aD (ah.a2 (ah.bG anchor false ::aw3++remaining)),aS⟩ ⟨aE.aD (ah.a2 (ah.bG anchor false ::aw3++d8 remaining)),
     cq⟩:=by
 induction remaining generalizing aw3 with
 | nil=>exact ⟨_,.refl _⟩
 | cons awW remaining ih=>
  rcases awW with ⟨c,s⟩ | ⟨aw7,awE⟩ | ⟨c,h,s,t⟩
  ·exact vC (by simp) (by simp [d8]) (ih (aw3++[.bG c s])
    (by simpa using lI) (by simpa using aS))
  ·obtain ⟨v,h⟩:=aar anchor aw7 awE aw3 remaining
    (by simpa using lI) (by simpa using aS)
   obtain ⟨w,h'⟩:=ih (aw3++[.bG awE false,.bG aw7 false])
    (by simp [ah.names,auA] at lI ⊢; grind) (by simpa using v)
   exact ⟨by simpa [d8] using w,h.trans (by simpa [d8] using h')⟩
  ·exact vC (by simp) (by simp [d8]) (ih (aw3++[.awt c h s t])
    (by simpa using lI) (by simpa using aS))
lemma adT {n:ℕ} (awx:List (ah n)) (o6 :ah.de awx≠0) :∃ aw3 anchor aw0 aw5,awx = aw3 ++ ah.bG anchor aw0 ::
     aw5:=by
 induction awx with
 | nil=>exact (o6 rfl).elim
 | cons awW awx ih=>
  cases awW with
  | bG a s=>exact ⟨[],a,s,awx,rfl⟩
  | _=>
   obtain ⟨b,a,s,t,rfl⟩:=ih (by simpa [ah.de] using o6)
   exact ⟨_::b,a,s,t,rfl⟩
def adU {n:ℕ} (anchor:Fin n) (tail:List (ah n)) (aqZ :anchor ∉ (ah.a2 tail).map ai) :av (aE.aD (ah.a2 (ah.bG anchor true::tail))) (aE.aD (ah.a2
     (ah.bG anchor false::tail))) where
 bv:=aE.bC anchor
 aH:=Equiv.refl _
 a4 _:=by simp [aE.cT,ah.aws,aL,aE.bX anchor _ aqZ]; rfl
lemma w7 {n:ℕ} (anchor:Fin n) (aw0:Bool) (tail:List (ah n)) (lI :(ah.cp (ah.bG anchor aw0 ::tail)).Nodup) (aS :(aE.aD (ah.a2 (ah.bG anchor aw0 ::tail))).af) :∃ cq :(aE.aD (ah.a2 (ah.bG anchor false ::tail))).af,ak ⟨aE.aD (ah.a2 (ah.bG anchor aw0 ::tail)),aS⟩ ⟨aE.aD (ah.a2 (ah.bG anchor false ::tail)),
     cq⟩:=by
 cases aw0
 ·exact ⟨aS,.refl _⟩
 ·exact aqi (adU anchor tail (by
   simp [ah.names] at lI; simp [lI.1])) aS
structure zb
  (awT:cB) where
 awv:cB
 bu :
  ak awT.eF
   awv.eF
 sG :
  ah.eu awv.awx=0
 abH :
  ah.de awv.awx =
   ah.de awT.awx +
    2*ah.eu awT.awx
 ahQ :
  ah.ee awv.awx =
   ah.ee awT.awx
structure ajL {n:ℕ}
  (awx:List (ah n)) where
 aw3:List (ah n)
 anchor:Fin n
 aw0:Bool
 aw5:List (ah n)
 asF :
  awx =
   aw3 ++
    ah.bG anchor aw0 ::
    aw5
def afP {n:ℕ} (awx:List (ah n)) (o6 :ah.de awx≠0) :ajL awx:=Classical.choice (let ⟨b,a,s,t,h⟩:=adT awx o6; ⟨⟨b,a,s,t,h⟩⟩)
def ahR
  (awT:cB)
  (o6 :
   ah.de awT.awx≠0) :
  zb awT:=by
 let decomposition:=
  afP
   awT.awx o6
 let aw3:=decomposition.aw3;let anchor:=decomposition.anchor;let aw0:=decomposition.aw0;let aw5:=decomposition.aw5
 have arq :
   awT.awx =
    aw3 ++
     ah.bG anchor aw0 ::
     aw5:=decomposition.asF
 let tail:=aw5++aw3;let w8:=ah.bG anchor aw0::tail;have an2:awT.awx.Perm w8:=by rw [arq];simpa [tail,w8] using (aaE (l:=aw3) (l':=_::aw5)).perm
 have aqj :
   (ah.a2 awT.awx).IsRotated
    (ah.a2 w8):=by
  rw [arq]
  simpa [tail,w8] using (aaE (l:=ah.a2 aw3)
   (l':=(ah.bG anchor aw0).aws++ah.a2 aw5))
 let je:=aE.bq aqj;have agp:=(ah.y8 an2).nodup awT.lJ;have hw:=w7 anchor aw0 tail agp (je.bg awT.awA);have hc:=abG anchor [] tail agp (Classical.choose hw)
 let aiF:=
  ah.bG anchor false ::
   d8 tail
 let awv:cB:=
  {cb:=awT.cb
   awx:=aiF
   vB:=List.cons_ne_nil _ _
   lJ:=((yc tail).cons anchor).symm.nodup agp
   awA:=Classical.choose hc}
 have aoK:=u1 an2
 exact
  {awv:=awv
   bu:=(ak.cO je).trans ((aix hw).trans (aix hc))
   sG:=xB tail
   abH:=by simp [awv,aiF,w8,ah.de,ah.eu,abE,aoK.1,aoK.2.1]; omega
   ahQ:=(abF tail).trans aoK.2.2.symm}
def jm {n:ℕ} (aw3 aw5:List (ad (Fin n))) (awD awZ:Fin n) (aq ay:Bool) :List (ad (Fin n)):=
 aw3 ++
  (ah.awt awD awZ aq ay).aws ++
  aw5
def sA {n:ℕ} (aw3 aw5:List (ad (Fin n))) (awD awZ:Fin n) (ay:Bool) (gr:awD≠awZ) (nV:awD∉aw3.map ai) (o7:awD∉aw5.map ai) :av (aE.aD (jm aw3 aw5 awD awZ true ay)) (aE.aD (jm aw3 aw5
     awD awZ false ay)) where
 bv:=aE.bC awD
 aH:=Equiv.refl _
 a4 _:=by simp only [aE.cT,jm,ah.aws,eH,alg,asm,au4,aE.bX awD aw3 nV,aE.bX awD aw5 o7];cases ay<;>simp [aL,aE.bC,aY.bk,gr.symm]<;>rfl
lemma pB {n:ℕ} (aw3 aw5:List (ah n)) (awD awZ:Fin n) (ay:Bool) (awW:ah n) (gr:awD≠awZ) (nV :awD ∉ (ah.a2 aw3).map ai) (tl :awD∉awW.aws.map ai) (o7 :awD ∉ (ah.a2 aw5).map ai) (aS :(aE.aD (ah.a2 (aw3 ++ ah.awt awD awZ false ay ::awW::aw5))).af) :∃ cq :(aE.aD (ah.a2 (aw3++awW ::ah.awt awD awZ false ay ::aw5))).af,ak ⟨aE.aD (ah.a2 (aw3 ++ ah.awt awD awZ false ay ::awW::aw5)),aS⟩ ⟨aE.aD (ah.a2 (aw3++awW ::ah.awt awD awZ false ay ::aw5)),cq⟩:=
 aug (by simpa [ah.aws,eH,aL] using (aaE
   (l:=ah.a2 aw3) (l':=(ah.awt awD awZ false ay).aws++awW.aws ++ ah.a2 aw5) :))
  ((yT.rW _ _ _ _).trans (by
   simpa [ah.aws,eH,aL] using (aaE (l:=(ah.awt awD awZ false ay).aws ++ ah.a2 aw5) (l':=ah.a2 aw3++awW.aws) :)))
  (ah.ab0 (.append_left _ (.swap _ _ _)))
  fun _ _=>yT.cw awD [aL awZ ay] awW.aws
   (ah.a2 aw5++ah.a2 aw3)
   (by simp [gr]) (by simpa using tl)
   (by simp [o7,nV]) _ _
lemma ado {n:ℕ} (aw3 aw5:List (ah n)) (awD awZ:Fin n) (aq ay:Bool) (awW:ah n) (gr:awD≠awZ) (nV :awD ∉ (ah.a2 aw3).map ai) (tl :awD∉awW.aws.map ai) (o7 :awD ∉ (ah.a2 aw5).map ai) (aS :(aE.aD (ah.a2 (aw3 ++ ah.awt awD awZ aq ay ::awW::aw5))).af) :∃ cq :(aE.aD (ah.a2 (aw3++awW ::ah.awt awD awZ aq ay ::aw5))).af,ak ⟨aE.aD (ah.a2 (aw3 ++ ah.awt awD awZ aq ay ::awW::aw5)),aS⟩ ⟨aE.aD (ah.a2 (aw3++awW ::ah.awt awD awZ aq ay ::aw5)),
     cq⟩:=by
 cases aq
 ·exact pB aw3 aw5 awD awZ ay awW
   gr nV tl o7 aS
 ·exact akB (vC (by simp [jm]) (by simp [jm])
   (aqi (sA (ah.a2 aw3) (awW.aws++ah.a2 aw5) awD awZ ay gr
    nV (by simp [tl,o7]))
    (by simpa [jm] using aS)))
   fun v=>akB (pB aw3 aw5 awD awZ
    ay awW gr nV tl o7 v)
   fun w=>vC (by simp [jm]) (by simp [jm])
    (aqi (sA (ah.a2 aw3++awW.aws) (ah.a2 aw5) awD awZ ay gr
     (by simp [nV,tl]) o7).symm
     (by simpa [jm] using w))
lemma uj {n:ℕ} (aw3 aw5:List (ah n)) (awD awZ:Fin n) (aq ay:Bool) (awW:ah n) (lI :(ah.cp (aw3 ++ ah.awt awD awZ aq ay ::awW::aw5)).Nodup) (aS :(aE.aD (ah.a2 (aw3 ++ ah.awt awD awZ aq ay ::awW::aw5))).af) :∃ cq :(aE.aD (ah.a2 (aw3++awW ::ah.awt awD awZ aq ay ::aw5))).af,ak ⟨aE.aD (ah.a2 (aw3 ++ ah.awt awD awZ aq ay ::awW::aw5)),aS⟩ ⟨aE.aD (ah.a2 (aw3++awW ::ah.awt awD awZ aq ay ::aw5)),
     cq⟩:=by
 simp [ah.names.eq_3,auA] at lI
 exact ado aw3 aw5 awD awZ aq ay awW
  (by grind) (by simp; grind) (by simp [ah.kE]; grind) (by simp; grind) aS
lemma ag7 {n:ℕ} (aw3 middle aw5:List (ah n)) (awD awZ:Fin n) (aq ay:Bool) (lI :(ah.cp (aw3 ++ ah.awt awD awZ aq ay ::middle++aw5)).Nodup) (aS :(aE.aD (ah.a2 (aw3 ++ ah.awt awD awZ aq ay ::middle++aw5))).af) :∃ cq :(aE.aD (ah.a2 (aw3++middle ++ ah.awt awD awZ aq ay ::aw5))).af,ak ⟨aE.aD (ah.a2 (aw3 ++ ah.awt awD awZ aq ay ::middle++aw5)),aS⟩ ⟨aE.aD (ah.a2 (aw3++middle ++ ah.awt awD awZ aq ay ::aw5)),
     cq⟩:=by
 induction middle generalizing aw3 with
 | nil=>exact vC rfl (by simp) ⟨_,.refl ⟨_,aS⟩⟩
 | cons awW middle ih=>
  exact akB (vC (by simp) rfl (uj aw3
   (middle++aw5) awD awZ aq ay awW (by simpa using lI)
   (by simpa using aS))) fun v=>vC (by simp) (by simp) (ih (aw3++[awW])
    (by simp [ah.names,auA] at lI ⊢; grind) (by simpa using v))
lemma adp {n:ℕ} (aw3 awx aw5:List (ah n)) (lI :(ah.cp (aw3++awx++aw5)).Nodup) (aS :(aE.aD (ah.a2 (aw3++awx++aw5))).af) :∃ cq :(aE.aD (ah.a2 (aw3++gB awx ++ aw5))).af,ak ⟨aE.aD (ah.a2 (aw3++awx++aw5)),aS⟩ ⟨aE.aD (ah.a2 (aw3++gB awx ++ aw5)),
     cq⟩:=by
 induction awx generalizing aw3 with
 | nil=>
  exact vC rfl (by simp [gB,nh,nU])
   ⟨_,.refl ⟨_,aS⟩⟩
 | cons awW awx ih=>
  have:=ih (aw3++[awW]) (by simpa using lI) (by simpa using aS)
  cases awW with
  | awt c h s t=>
   have hp:=(ah.y8 (aeV
    (aw3++[.awt c h s t]) awx aw5).symm).nodup (by simpa using lI)
   exact akB (vC (by simp) rfl this) fun v=>vC (by simp [gB])
    (by simp [gB,nh,nU,p6,List.filter_cons])
    (ag7 aw3 (nh awx) (nU awx++aw5)
     c h s t (by simpa [gB] using hp) (by simpa [gB] using v))
  | _=>
   exact vC (by simp) (by simp [gB,nh,nU,
    p6]) this
def kI (awT:cB) :
  cB where
 cb:=awT.cb
 awx:=gB awT.awx
 vB h:=awT.vB (h▸lr awT.awx).symm.eq_nil
 lJ:=(ah.y8 (lr awT.awx).symm).nodup awT.lJ
 awA:=ah.zJ (lr awT.awx).symm awT.awA
lemma uy (awT:cB) :(kI awT).dM = awT.dM:=
 ajK
  (lr awT.awx)
lemma nW (awT:cB) :ak awT.eF
   (kI awT).eF:=by
 obtain ⟨_,h⟩:=adp [] awT.awx []
  (by simpa using awT.lJ) (by simpa using awT.awA)
 simpa [cB.eF,kI] using h
lemma xC (awT:cB) (o6 :ah.de awT.awx≠0) (ag8:zb awT) :ag8.awv.dM =
   awT.dM:=by simp [cB.dM,ah.dM,o6,ag8.sG,ag8.abH,ag8.ahQ]
lemma afQ :
  kH where
 bu awT:=by
  by_cases h:ah.de awT.awx=0
  ·have hc:=u1 (lr awT.awx)
   exact (nW awT).trans
    (akA (uy awT) (aip
     (kI awT) (hc.1.trans h) (by
      simpa [kI,hc.2.1,hc.2.2] using
       rH _ h)).bu)
  ·let c:=ahR awT h;have hc:=u1 (lr c.awv.awx)
   exact c.bu.trans ((nW c.awv).trans
    (akA ((uy c.awv).trans
     (xC awT h c)) (ago
      (kI c.awv) (hc.2.1.trans c.sG)
      (by simp [kI,hc.1,c.abH]; omega) (by
       simpa [kI,hc.1,hc.2.2] using
        sz _
         c.sG)).bu))
def ahS :oQ:=
 jr.agn
  (kH.adS afQ)
end qR
end Pairing
end q3
def adV (P:bh) (jR:P.bR.IsConnected) :dj P:=
 q3.Pairing.aeT
  q3.Pairing.qR.ahS
  P jR
lemma rI (P:aa) (aj:P.af) (jR:P.IsConnected) :∃ N:bV,∃ hN:N.ix,P.b3 N.fW aj
     (N.en hN):=by
 let aw6:=
  adV
   ⟨P,aj⟩ jR
 exact
  ⟨aw6.dM,aw6.awJ,aw6.cH⟩
end aa
end bY.Topology.aA
end
noncomputable section
namespace bY
namespace Topology
namespace aA
lemma aa.ajM (P:aa) (aj:P.af) (jR:P.IsConnected) :Nonempty (P.aX aj≃ₜd9) ∨ ∃ p n,((1≤p∨1≤n) ∧ Nonempty (P.aX aj≃ₜQuot (g7 p n))) ∨ (1≤p ∧
      Nonempty (P.aX aj≃ₜQuot (gZ p n))):=by
 obtain ⟨N,hN,hPN⟩:=P.rI aj jR;rcases hPN with ⟨hPN⟩;cases N with
 | awO=>
   exact Or.inl
    ⟨hPN.trans bV.yo⟩
 | nk p n=>
   exact Or.inr
    ⟨p,n,Or.inl ⟨hN,⟨hPN.trans (bV.wg hN)⟩⟩⟩
 | ka p n=>
   exact Or.inr
    ⟨p,n,Or.inr ⟨hN,⟨hPN.trans (bV.uF hN)⟩⟩⟩
end aA
end Topology
end bY
end
noncomputable section
open bY.Topology.aA
open bY.Topology.aA.au
namespace OMA.SurfaceWordBridge
def auX:Prop:=
 let D:=Metric.closedBall (0:ℂ) 1
 let z (t:ℝ):D:=⟨Real.fourierChar t,(Real.fourierChar t).2.le⟩
 let R (o:Bool) (p n:ℕ) (u v:D):=
  let d:ℝ:=(if o then 4 else 2)*p+3*n
  let awY (s t:ℝ):=u=z (s / d)∧v=z (t / d)
  (∃ (i:Fin p) (x:Set.Icc (0:ℝ) 1),if o then
    awY (4*i+x) (4*i+3 - x)∨awY (4*i+1+x) (4*i+4 - x)
   else awY (2*i+x) (2*i+1+x)) ∨
   ∃ (i:Fin n) (x:Set.Icc (0:ℝ) 1),awY (-(3*i+x)) (-(3*i+3 - x))
 let Q (w:List (ℕ×Bool)):=Quot (fun a b:D=>
  ∃ (i j:Fin w.length),i≠j∧(w.get i).1=(w.get j).1 ∧ ∃ t:Set.Icc (0:ℝ) 1,a=z ((i+t)/w.length) ∧
   b=z ((j+if (w.get i).2=(w.get j).2 then (t:ℝ) else 1-t)/w.length))
 ∀ w:List (ℕ×Bool),w≠[]→(∀ e,(w.filter (fun s=>s.1 == e)).length≤2) →
  Nonempty (Q w≃ₜMetric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1) ∨
  ∃ (o:Bool) (p n:ℕ),(1≤p∨o=true∧1≤n)∧Nonempty (Q w≃ₜQuot (R o p n))
abbrev D:Type:=Metric.closedBall (0:ℂ) 1
def z (t:ℝ):D:=⟨Real.fourierChar t,(Real.fourierChar t).2.le⟩
def R (o:Bool) (p n:ℕ) (u v:D):Prop:=
  let d:ℝ:=(if o then 4 else 2)*p+3*n
  let awY (s t:ℝ):=u=z (s / d)∧v=z (t / d)
  (∃ (i:Fin p) (x:Set.Icc (0:ℝ) 1),if o then
    awY (4*i+x) (4*i+3 - x)∨awY (4*i+1+x) (4*i+4 - x)
   else awY (2*i+x) (2*i+1+x)) ∨
   ∃ (i:Fin n) (x:Set.Icc (0:ℝ) 1),awY (-(3*i+x)) (-(3*i+3 - x))
def rel (w:List (ℕ×Bool)) (a b:D):Prop:=
  ∃ (i j:Fin w.length),i≠j∧(w.get i).1=(w.get j).1 ∧
  ∃ t:Set.Icc (0:ℝ) 1,a=z ((i+t)/w.length) ∧
   b=z ((j+if (w.get i).2=(w.get j).2 then (t:ℝ) else 1-t)/w.length)
lemma amj (p n:ℕ) (a b:D):g7 p n a b↔R true p n a b:=by
 constructor
 ·rintro (⟨x,i⟩ | ⟨x,i⟩ | ⟨x,i⟩)
  ·exact .inl ⟨i,x,Or.inl ⟨rfl,rfl⟩⟩
  ·exact .inl ⟨i,x,Or.inr ⟨rfl,rfl⟩⟩
  ·refine .inr ⟨i,x,?_,?_⟩<;>simp only [z,Complex.cm.dJ]<;>
    congr 3
 ·rintro (⟨i,x,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ | ⟨i,x,rfl,rfl⟩)
  ·exact .a x i
  ·exact .b x i
  ·have:=g7.c (p:=p) (n:=n) x i;simp only [z,Complex.cm.dJ] at this ⊢;convert this using 4<;>norm_num
lemma akC (p n:ℕ) (a b:D) :
  gZ p n a b↔R false p n a b:=by
 constructor
 ·rintro (⟨x,i⟩ | ⟨x,i⟩)
  ·exact .inl ⟨i,x,⟨rfl,rfl⟩⟩
  ·refine .inr ⟨i,x,?_,?_⟩<;>simp only [z,Complex.cm.dJ]<;>
    congr 3
 ·rintro (⟨i,x,⟨rfl,rfl⟩⟩ | ⟨i,x,rfl,rfl⟩)
  ·exact .a x i
  ·have:=gZ.c (p:=p) (n:=n) x i;simp only [z,Complex.cm.dJ] at this ⊢;convert this using 4<;>norm_num
def wb {X:Type*} [TopologicalSpace X] (r:X→X→Prop) :
  Quot r≃ₜQuotient (Relation.EqvGen.setoid r) where
 toFun:=Quot.lift (fun a=>(Quotient.mk _ a:Quotient (Relation.EqvGen.setoid r)))
  (fun _ _ h=>auE (Relation.EqvGen.rel _ _ h))
 invFun:=Quotient.lift (Quot.mk r) (fun _ _ h=>avr h)
 left_inv:=by intro x;induction x using Quot.ind;rfl
 right_inv:=by intro x;induction x using Quotient.ind;rfl
 continuous_toFun:=axe _ axj
 continuous_invFun:=axe _ continuous_quot_mk
lemma tC {α β:Type*} (f:α→β) {r:α→α→Prop} {s:β→β→Prop} (h:∀ a b,r a b→Relation.EqvGen s (f a) (f b)) {a b:α} (hab:Relation.EqvGen r a b) :
  Relation.EqvGen s (f a) (f b):=by
 induction hab with
 | rel x y c8=>exact h x y c8
 | refl=>exact .refl _
 | symm _ _ _ ih=>exact .symm _ _ ih
 | trans _ _ _ _ _ ih₁ ih₂=>exact .trans _ _ _ ih₁ ih₂
section auY
variable (w:List (ℕ×Bool))
def aa2:List ℕ:=(w.map Prod.fst).dedup
lemma an3 (i:Fin w.length):(w.get i).1∈aa2 w:=awn.2 (at2.2 ⟨_,List.get_mem _ _,rfl⟩)
def idx (i:Fin w.length):Fin (aa2 w).length:=⟨(aa2 w).idxOf (w.get i).1,List.idxOf_lt_length_iff.2 (an3 w i)⟩
lemma akD (i j:Fin w.length):idx w i=idx w j↔(w.get i).1=(w.get j).1:=Fin.ext_iff.trans (List.idxOf_inj (an3 w i))
def tX (i:Fin w.length):ad (Fin (aa2 w).length):=if (w.get i).2 then .awP (idx w i) else .awQ (idx w i)
abbrev oR:aa where
 cb:=(aa2 w).length
 eG:=[List.ofFn (tX w)]
lemma akP (f:(oR w).aV):(oR w).awt f=List.ofFn (tX w):=by
 obtain ⟨_ | _,hf⟩:=f
 ·rfl
 ·simp at hf
lemma ahT (f:(oR w).aV):((oR w).awt f).length=w.length:=(aw9 List.length (akP w f)).trans (List.length_ofFn)
def u2 (hw:w≠[]):(oR w).aV:=⟨0,by simp [oR]⟩
instance:Subsingleton (oR w).aV:=
 ⟨fun f g=>aq8 (by
  have h1:=f.2; have h2:=g.2;simp only [oR,List.length_singleton] at h1 h2;omega)⟩
lemma aas (i:Fin w.length) :
  aa.ai (tX w i)=idx w i:=by unfold tX; split<;>rfl
lemma akQ (i j:Fin w.length) :
  tX w j=tX w i↔(w.get i).1=(w.get j).1∧(w.get i).2=(w.get j).2:=by rw [←akD];unfold tX;cases (w.get i).2<;>cases (w.get j).2<;>simp [eq_comm]
lemma afR (i j:Fin w.length) :
  tX w j=(tX w i).flip↔(w.get i).1=(w.get j).1∧(w.get i).2≠(w.get j).2:=by rw [←akD];unfold tX;cases (w.get i).2<;>cases (w.get j).2<;>simp [ad.flip,eq_comm]
lemma amZ (f:(oR w).aV) (k:Fin ((oR w).awt f).length) :
  (show (oR w).ar from ⟨f,k⟩).aL=tX w (Fin.cast (ahT w f) k):=by
 obtain ⟨_ | _,hf⟩:=f
 ·exact List.getElem_ofFn ..
 ·simp at hf
lemma jz (f:(oR w).aV) (e:(oR w).awF) :(oR w).bl f e =
   w.countP (fun x=>decide (x.1=(aa2 w).get e)):=by
 rw [aa.bl,akP,awp,
  show aa.ai∘tX w=idx w from funext (aas w),
  ←au3 _ _ Fin.val_injective,
  show (List.ofFn (idx w)).map Fin.val=w.map fun x=>(aa2 w).idxOf x.1 from
   List.ext_getElem (by simp) fun _ _ _=>by simp [idx],
  List.count_eq_countP,List.countP_map]
 refine List.countP_congr fun x hx=>?_
 rw [←List.Nodup.idxOf_getElem (List.nodup_dedup _) e.val e.2];simp only [Function.comp,beq_iff_eq,decide_eq_true_eq];exact List.idxOf_inj (awn.2 (at2.2 ⟨x,hx,rfl⟩))
lemma ag9 (hw:w≠[]) (hc:∀ e,(w.filter (fun s=>s.1 == e)).length≤2) :
  (oR w).af:=by
 refine ⟨⟨u2 w hw⟩,?_,?_,?_⟩
 ·exact fun f h=>hw (avi.1 (ahT w f▸aw9 List.length h))
 ·exact fun _ _ _=>auF _ _
 ·intro e;rw [aa.cI,Fintype.sum_subsingleton _ (u2 w hw),jz];obtain ⟨x,hx,hx1⟩:=at2.1 (awn.1 (List.get_mem (aa2 w) e));have:0 < w.countP (fun x=>decide (x.1=(aa2 w).get e)):=List.countP_pos_iff.2 ⟨x,hx,by simpa using hx1⟩
  have:=hc ((aa2 w).get e);simp only [Bool.beq_eq_decide_eq,←List.countP_eq_length_filter] at this;omega
def afS (hw:w≠[]):D≃ₜ(oR w).aJ where
 toFun d:=⟨u2 w hw,⟨d.1,d.2⟩⟩
 invFun x:=⟨x.2.val,x.2.property⟩
 left_inv d:=rfl
 right_inv:=by rintro ⟨f,c⟩;obtain rfl:f=u2 w hw:=auF _ _;rfl
 continuous_toFun:=continuous_sigmaMk.comp (axa.2 axb)
 continuous_invFun:=axf fun _=>(ag.continuous_val).subtype_mk _
lemma abI (hw:w≠[]) (f:(oR w).aV) (k:Fin ((oR w).awt f).length) (t:I) :(aP.w9.ca ⟨f,k⟩ t:(oR w).aJ) =
   afS w hw (z (((Fin.cast (ahT w f) k:Fin w.length)+(t:ℝ)) / w.length)):=by obtain rfl:f=u2 w hw:=auF _ _;show (⟨u2 w hw,ag.awG k t⟩:(oR w).aJ)=⟨u2 w hw,_⟩;congr 1;apply ag.ext;show ((Circle.exp _:Circle):ℂ)=((Circle.exp _:Circle):ℂ);congr 2;simp only [ag.cl,ahT,ava];ring
theorem ar1 (hw:w ≠ []) (hc:∀ e,(w.filter (fun s=>s.1 == e)).length ≤ 2) (a b:D) :
  Relation.EqvGen.setoid (rel w) a b ↔
   aP.setoid ((oR w).bj (ag9 w hw hc))
    (afS w hw a) (afS w hw b):=by
 let e:=afS w hw
 have L:=ahT w (u2 w hw)
 constructor
 ·refine tC e fun a b hab=>?_
  obtain ⟨i,j,hij,am0,t,rfl,rfl⟩:=hab
  let oi:(oR w).ar:=⟨u2 w hw,i.cast L.symm⟩
  let oj:(oR w).ar:=⟨u2 w hw,j.cast L.symm⟩
  have hdi:oi.aL = tX w i:=amZ w _ _
  have hdj:oj.aL = tX w j:=amZ w _ _
  have eT:oi ≠ oj:=fun h=>hij (Fin.cast_injective _ (eq_of_heq (Sigma.mk.inj h).2))
  have iK:oj.awY = oi.awY:=by
   show aa.ai _ = aa.ai _
   rw [hdi,hdj,aas,aas,akD]
   exact am0.symm
  have hnb:=aa.qE eT iK
  have hpi:aP.w9.ca ⟨u2 w hw,i.cast L.symm⟩ t = e (z ((i + t) / w.length)):=
   abI w hw _ _ t
  refine .rel _ _ ?_
  by_cases aiG:(w.get i).2 = (w.get j).2
  ·have hpj:aP.w9.ca ⟨u2 w hw,j.cast L.symm⟩ t = e (z ((j + t) / w.length)):=
    abI w hw _ _ t
   rw [if_pos aiG,←hpi,←hpj]
   exact .awN _ (Set.mem_range_self (⟨oi,oj,eT,hnb,iK ▸ hnb,.same,by
     show oj.aL = oi.aL
     rw [hdi,hdj]; exact (akQ w i j).2 ⟨am0,aiG⟩⟩:(oR w).aC)) t
  ·have hpj:aP.w9.ca ⟨u2 w hw,j.cast L.symm⟩ (σ t) =
     e (z ((j + (1 - t)) / w.length)):=by
    rw [abI w hw _ _,avB]
    rfl
   rw [if_neg aiG,←hpi,←hpj]
   exact .awN _ (Set.mem_range_self (⟨oi,oj,eT,hnb,iK ▸ hnb,.awK,by
     show oj.aL = oi.aL.flip
     rw [hdi,hdj]; exact (afR w i j).2 ⟨am0,aiG⟩⟩:(oR w).aC)) t
 ·intro h
  have key:∀ x y,aP.kw ((oR w).bj (ag9 w hw hc)) x y → rel w (e.symm x) (e.symm y):=by
   rintro x y ⟨_,⟨⟨⟨fs,ks⟩,⟨ft,kt⟩,eT,-,-,dir,aqk⟩,rfl⟩,t⟩
   obtain rfl:fs = u2 w hw:=auF _ _
   obtain rfl:ft = u2 w hw:=auF _ _
   refine ⟨ks.cast L,kt.cast L,fun h=>eT (aw9 _ (Fin.cast_injective L h)),?_⟩
   cases dir<;>simp only [amZ] at aqk
   ·obtain ⟨am0,aiG⟩:=(akQ w _ _).1 aqk
    exact ⟨am0,t,e.symm_apply_eq.2 (abI w hw _ ks t),by
     rw [if_pos aiG]; exact e.symm_apply_eq.2 (abI w hw _ kt t)⟩
   ·obtain ⟨am0,aiG⟩:=(afR w _ _).1 aqk
    exact ⟨am0,t,e.symm_apply_eq.2 (abI w hw _ ks t),by
     rw [if_neg aiG,←avB]; exact e.symm_apply_eq.2 (abI w hw _ kt _)⟩
  exact (by simpa only [e,ano] using tC e.symm (s:=rel w) (fun x y c8=>.rel _ _ (key x y c8)) h:Relation.EqvGen (rel w) a b)
def asH (hw:w≠[]) (hc:∀ e,(w.filter (fun s=>s.1 == e)).length≤2) :
  Quot (rel w)≃ₜ(oR w).aX (ag9 w hw hc):=
 (wb (rel w)).trans
  (Homeomorph.Quotient.congr (afS w hw) (ar1 w hw hc))
lemma aoL (hw:w≠[]):(oR w).IsConnected:=⟨⟨u2 w hw⟩,fun f g=>by rw [auF f g]⟩
end auY
lemma leaf:auX:=by
 intro w hw hc;have W:=asH w hw hc
 rcases aa.ajM (oR w) (ag9 w hw hc)
   (aoL w hw) with ⟨⟨h⟩⟩ | ⟨p,n,(⟨hpn,⟨h⟩⟩ | ⟨hp,⟨h⟩⟩)⟩
 ·exact .inl ⟨W.trans h⟩
 ·exact .inr ⟨true,p,n,hpn.imp_right (⟨rfl,·⟩),
   ⟨W.trans (h.trans (Homeomorph.Quot.congrRight (amj p n)))⟩⟩
 ·exact .inr ⟨false,p,n,.inl hp,
   ⟨W.trans (h.trans (Homeomorph.Quot.congrRight (akC p n)))⟩⟩
end OMA.SurfaceWordBridge
end

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1.H2 :=
  OMA.SurfaceWordBridge.leaf
