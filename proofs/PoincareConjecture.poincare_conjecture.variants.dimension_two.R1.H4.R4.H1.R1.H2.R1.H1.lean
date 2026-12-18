import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1
import Mathlib

-- Step PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R4.H1.R1.H2.R1.H1: hypothesis H1 of
-- reduction PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R4.H1.R1.H2.R1
--
-- REUSE (Apache License 2.0). Everything between the `section`/`end` blocks before the namespaces
-- OMA.SurfaceWordBridge and OMA.Leaf8 is derived from https://github.com/mccorvie/classification-of-surfaces at commit
-- e3c7230fe78d7b056a415d9ecae6f77887046b32, Copyright (c) 2026 ClassificationOfSurfaces contributors, released
-- under the Apache License 2.0 (http://www.apache.org/licenses/LICENSE-2.0). Changes made here: ported from
-- Lean 4.32.0 to Lean 4.33.1 and Mathlib 0df444a; proofs adjusted where the new Lean needs it; declarations the
-- final proof does not use removed; attributes the desk linter bans replaced (reducible defs as abbrev, named
-- instances); a few declarations moved between modules (face centers, the triangulation-to-cell-complex part);
-- comments removed to fit one file; the modules merged into one file in import order. The sections
-- OMA.SurfaceWordBridge and OMA.Leaf8 at the end are new.
--
-- Proof. A triangulated compact surface is read as a geometric triangulation; the upstream project turns it into a
-- valid connected finite cyclic presentation whose polygonal realization is homeomorphic to the surface
-- (`polygonalRealization_homeomorphic_of_surface`), and reduces that presentation to one face by cut-and-paste
-- moves, each a homeomorphism (`Reduction.reduceToOneFace`). The bridge reads the one face's boundary as a word w
-- (each label at most twice, nonempty) and shows the polygonal realization is homeomorphic to the step's quotient
-- `Q w` of the closed unit disc, where side i at parameter t is `Real.fourierChar ((i + t) / n)`. So the surface
-- is homeomorphic to `Q w`, the second alternative of the step's conclusion.

alias aa5 := Subtype.ext
alias aba := Finset.mem_filter
alias acg := Metric.mem_closedBall
alias acX := AffineMap.lineMap_apply_module
alias ac6 := Homeomorph.trans_apply
alias ac7 := Finset.mem_powersetCard
alias aep := Complex.normSq_apply
alias aeq := Complex.normSq_eq_norm_sq
alias aes := Circle.exp_eq_exp
alias aev := Classical.choose_spec
alias aey := Complex.continuous_ofReal
alias aeA := List.length_pos_of_ne_nil
alias afk := Homeomorph.apply_symm_apply
alias af2 := List.get_eq_getElem
alias af3 := Continuous.subtype_mk
alias af4 := List.mem_map
alias af6 := Fin.ext
alias ahd := Finset.inter_subset_left
alias ahf := Finset.mem_singleton
alias aij := List.count_pos_iff
alias aik := Function.comp_def
alias ail := Homeomorph.symm_apply_apply
alias aip := Complex.ext
alias air := Real.norm_eq_abs
alias ais := Nat.mod_eq_of_lt
alias ait := Fintype.bijective_iff_injective_and_card
alias ajp := Finset.mem_insert
alias ajJ := Real.pi_pos
alias ajK := Finset.card_eq_two
alias ajL := Finset.mem_univ
alias ajM := Nat.cast_nonneg
alias ajN := Finset.sum_congr
alias aj3 := Fin.castSucc_injective
alias aj5 := Affine.Simplex.convexHull_eq_closedInterior
alias aj6 := List.isRotated_append
alias akd := Circle.norm_coe
alias akj := List.count_map_of_injective
alias ak1 := Complex.exp_ofReal_mul_I_re
alias ak2 := Complex.exp_ofReal_mul_I_im
alias ak6 := Set.mem_iUnion
alias ak9 := Finset.sum_add_distrib
alias alb := Finset.sum_coe_sort
alias alm := List.IsRotated.refl
alias aln := Finset.inter_subset_right
alias amK := Finset.image_subset_image
alias amL := Relation.EqvGen.is_equivalence
alias amQ := Finset.subset_univ
alias amV := List.getElem?_eq_getElem
alias amW := List.getElem_of_eq
alias amX := LinearIsometryEquiv.norm_map
alias am4 := Relation.EqvGen.mono
alias am5 := Subsingleton.elim
alias am6 := Nat.ModEq.add_right_cancel'
alias am7 := Filter.mem_of_superset
alias am8 := Nat.cast_add
alias ana := Fin.card_filter_univ_eq_vector_get_eq_count
alias anl := AddCircle.homeomorphCircle_apply
alias ann := Ne.symm
alias aoA := Finset.mem_biUnion
alias aoB := Topology.IsEmbedding.subtypeVal
alias aoF := Circle.isCoveringMap_exp
alias aoG := Finset.eq_of_subset_of_card_le
alias aoH := Function.comp_apply
alias aoJ := Quotient.sound
alias aoK := Finset.mem_inter
alias aoL := List.length_cons
alias aoM := Fin.ext_iff
alias aoN := List.map_map
alias aoO := Fin.val_cast
alias aoS := Finset.smul_sum
alias aoU := List.sum_cons
alias ao0 := Fintype.sum_equiv
alias ao4 := ContinuousOn.mono
alias aqr := Circle.ext
alias aqt := Finset.add_sum_erase
alias aqw := FunOnFinite.linearMap_apply_apply
alias aqy := Circle.coe_exp
alias aqJ := Finset.mem_image
alias aqN := Finset.coe_image
alias aqU := ContinuousMap.continuous
alias aqW := unitInterval.coe_symm_eq
alias aqY := List.getElem_map
alias aq6 := AffineMap.lineMap_apply
alias aq7 := Set.Ico_subset_Icc_self
alias aq8 := Set.mem_range_self
alias aq9 := List.count_eq_zero
alias ari := Nat.mod_lt
alias ark := Set.mem_iUnion₂_of_mem
alias aru := ChartedSpace.mem_chart_source
alias arv := Finset.sum_subset
alias arz := Complex.norm_real
alias arA := Quot.eqvGen_sound
alias arI := Set.image_mono
alias arJ := Set.mem_univ
alias arK := Circle.exp_add
alias arN := List.get_of_eq
alias arQ := Nat.cast_one
alias arR := Quotient.inductionOn'
alias arS := Equiv.swap_apply_of_ne_of_ne
alias arT := Complex.sub_im
alias arZ := AddCircle.toCircle_apply_mk
alias ar0 := Real.sqrt_nonneg
alias ar3 := Continuous.if_le
alias ar4 := Fin.castSucc_ne_last
alias asd := List.getElem?_rotate
alias ase := Set.Subset.antisymm
alias asf := Set.Finite.preimage
alias ash := Real.pi_ne_zero
alias ata := PartialEquiv.trans_source
alias atb := Metric.mem_ball
alias atc := List.ne_nil_of_length_pos
alias ate := Metric.isOpen_ball
alias atf := Complex.re_le_norm
alias atg := List.rotate_eq_drop_append_take_mod
alias ath := Complex.sub_re
alias ati := List.mem_dedup
alias atk := Set.disjoint_left
alias atl := Metric.mem_sphere
alias atm := Complex.ofReal_re
alias atn := Complex.ofReal_im
alias ato := Real.sin_nonneg_of_nonneg_of_le_pi
alias atp := Finset.two_lt_card_iff
alias atq := Finset.ne_of_mem_erase
alias atr := unitInterval.symm_symm
alias ats := Pi.smul_apply
alias att := List.sum_ofFn
alias atu := Nat.cast_zero
alias atz := Finset.coe_inter
alias atA := Set.mem_setOf_eq
alias atB := Fintype.card_fin
alias atC := Fintype.card_coe
alias atD := QuotientAddGroup.equivIcoMod_coe
alias atE := Fin.val_ne_of_ne
alias atF := Set.subset_union_left
alias atH := Subtype.val_injective
alias atI := IsHomeomorph.sigmaMap
alias atJ := Complex.continuous_im
alias avc := Complex.re_ofReal_mul
alias avd := Complex.im_ofReal_mul
alias ave := AffineMap.lineMap_apply_one_sub
alias avf := Set.mem_image_of_mem
alias avh := Real.sq_sqrt
alias avi := Pi.add_apply
alias avj := Topology.IsEmbedding.inclusion
alias avk := List.get_mem
alias avl := AffineMap.comp_apply
alias avm := List.sum_pos
alias avn := Circle.exp_injOn_Icc
alias avo := Fin.val_zero
alias avp := Finset.centerMass_eq_of_sum_1
alias avq := Metric.ball_subset_closedBall
alias avr := Finset.card_le_card
alias avs := Finset.notMem_empty
alias avt := Finset.nonempty_iff_ne_empty
alias avu := Complex.one_im
alias avv := List.countP_eq_length_filter
alias avw := Finset.one_lt_card
alias avx := Finset.image_inter
alias avy := stdSimplex.map_coe
alias avz := PartialEquiv.restr_coe_symm
alias avA := Finset.sum_le_sum_of_subset
alias avB := List.sum_take_add_sum_drop
alias avC := Real.cos_nonneg_of_mem_Icc
alias avD := Fin.eq_castSucc_or_eq_last
alias avE := ContinuousOn.comp
alias avH := Nat.zero_lt_of_lt
alias avI := PartialEquiv.trans_target
alias avJ := PartialEquiv.restr_source
alias avM := Set.mem_preimage
alias avN := IsCompact.exists_isMinOn
alias avO := PartialEquiv.symm_source
alias avP := Quot.inductionOn
alias avQ := Homeomorph.symm_apply_eq
alias avR := List.getElem_append_left
alias avS := Complex.I_re
alias avT := Complex.I_im
alias avU := List.idxOf_lt_length_iff
alias avV := List.Nodup.idxOf_getElem
alias avX := Metric.ball_subset_ball
alias avY := AffineMap.apply_lineMap
alias avZ := Complex.continuous_conj
alias av0 := List.length_eq_zero_iff
alias av1 := Real.two_pi_pos
alias av2 := Set.image_image
alias av4 := List.count_cons
alias av5 := Sigma.ext
alias av6 := List.countP_map
alias av7 := PartialEquiv.coe_trans
alias av8 := EuclideanSpace.norm_eq
alias av9 := Equiv.apply_symm_apply
alias awa := Complex.ofReal_ne_zero
alias awb := Fin.lastCases_castSucc
alias awc := Set.not_subset
alias awd := Fintype.sum_eq_single
alias awe := Set.inter_subset_left
alias awg := Set.mem_singleton_iff
alias awh := List.take_append_drop
alias awi := Fin.sum_univ_castSucc
alias awk := Complex.div_ofReal_im
alias awl := Complex.mul_im
alias awm := Complex.one_re
alias awn := Equiv.swap_apply_left
alias awo := List.idxOf_inj
alias awr := Finset.filter_subset
alias aws := Metric.mem_ball_self
alias awt := Set.finite_singleton
alias awu := Matrix.cons_val_zero
alias awv := Quotient.inductionOn
alias awI := List.count_eq_countP
alias awJ := Int.cast_zero
alias awP := Quotient.ind

noncomputable section
namespace aL
namespace Topology
namespace ai
structure av where
 Face:Type
 Dart:Type
 Vertex:Type
 q8:Fintype Face
 af0:Fintype Dart
 d1:Fintype Vertex
 inv:Dart ≃ Dart
 source:Dart→Vertex
 target:Dart→Vertex
 boundary:Face→List Dart
 inv_involutive:∀ d,inv (inv d)=d
 alo:∀ d,source (inv d)=target d
 alp:∀ d,target (inv d)=source d
instance av.aov (K:av):Fintype K.Face:=K.q8
instance av.aow (K:av):Fintype K.Dart:=K.af0
instance av.anA (K:av):Fintype K.Vertex:=K.d1
namespace av
def lG (K:av) (f:K.Face):ℕ:=(K.boundary f).length
abbrev an (K:av):=Σ f:K.Face,Fin (K.boundary f).length
instance aal (K:av):Fintype K.an:=inferInstance
def an.bg {K:av} (o:K.an):K.Dart:=(K.boundary o.1).get o.2
def uZ (K:av) (d e:K.Dart):Prop:=e=d∨e=K.inv d
def aaR (K:av) (d:K.Dart) (o:K.an):Prop:=K.uZ d o.bg
def tK (K:av) (d:K.Dart):Prop:=∃ o,K.aaR d o ∧ ∀ o',K.aaR d o' → o' = o
def aeW (K:av) (d:K.Dart):Prop:=
 ∃ o₁ o₂,o₁ ≠ o₂ ∧ K.aaR d o₁ ∧ K.aaR d o₂ ∧
  ∀ o,K.aaR d o → o = o₁ ∨ o = o₂
def pz (K:av) (d:K.Dart):Prop:=K.tK d
def ag (K:av):Prop:=
 Nonempty K.Face ∧
  (∀ f g,(K.boundary f).IsRotated (K.boundary g)→f=g) ∧
  (∀ d,K.inv d≠d) ∧
  ∀ d,K.tK d∨K.aeW d
@[simp]
lemma acQ (K:av) (d e:K.Dart) :
  K.uZ (K.inv d) e↔K.uZ d e:=by simp only [uZ,K.inv_involutive];exact or_comm
@[simp]
lemma ahI (K:av) (d:K.Dart) (o:K.an) :K.aaR (K.inv d) o↔K.aaR d o:=K.acQ d o.bg
@[simp]
lemma akB (K:av) (d:K.Dart) :
  K.pz (K.inv d)↔K.pz d:=by simp only [pz,tK,K.ahI]
namespace ag
end ag
def cU (K:av) (f g:K.Face):Prop:=∃ d∈K.boundary f,∃ e∈K.boundary g,K.uZ d e
inductive aj (α:Type*) where
 | pos:α→aj α
 | neg:α→aj α
deriving DecidableEq,Fintype
namespace aj
def edge {α:Type*}:aj α→α
 | pos a=>a
 | neg a=>a
def flip {α:Type*}:aj α→aj α
 | pos a=>neg a
 | neg a=>pos a
@[simp] theorem as9 {α:Type*} (d:aj α):(flip d).edge=d.edge:=by cases d<;>rfl
@[simp] theorem flip_flip {α:Type*} (d:aj α):flip (flip d)=d:=by cases d<;>rfl
def flipEquiv (α:Type*):aj α ≃ aj α where
 toFun:=flip
 invFun:=flip
 left_inv:=flip_flip
 right_inv:=flip_flip
@[simp]
lemma flipEquiv_apply {α:Type*} (d:aj α):flipEquiv α d=flip d:=rfl
end aj
end av
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace av
namespace aj
def mapEquiv {α β:Type*} (e:α ≃ β):aj α ≃ aj β where
 toFun
  | .pos a=>.pos (e a)
  | .neg a=>.neg (e a)
 invFun
  | .pos b=>.pos (e.symm b)
  | .neg b=>.neg (e.symm b)
 left_inv:=by intro d;cases d<;>simp
 right_inv:=by intro d;cases d<;>simp
@[simp]
lemma aql {α β:Type*} (e:α ≃ β) (a:α) :mapEquiv e (.pos a)=.pos (e a):=rfl
@[simp]
lemma aqm {α β:Type*} (e:α ≃ β) (a:α) :mapEquiv e (.neg a)=.neg (e a):=rfl
@[simp]
lemma aqd {α β:Type*} (e:α ≃ β) (d:aj α) :
  mapEquiv e d.flip=(mapEquiv e d).flip:=by cases d<;>rfl
end aj
def alq (K:av):Setoid K.Dart where
 r:=K.uZ
 iseqv:={
  refl:=fun _↦Or.inl rfl
  symm:=by
   intro d e h;rcases h with rfl | h
   ·exact Or.inl rfl
   ·right;rw [h,K.inv_involutive]
  trans:=by
   intro d e f hde z3;rcases hde with rfl | hde
   ·exact z3
   ·rcases z3 with rfl | z3
    ·exact Or.inr hde
    ·left;rw [z3,hde,K.inv_involutive]}
abbrev amE (K:av):=Quotient K.alq
instance anG (K:av):Fintype K.amE:=Fintype.ofFinite _
end av
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
open scoped BigOperators
structure aa where
 cm:ℕ
 faces:List (List (av.aj (Fin cm)))
namespace aa
open av
abbrev Edge (P:aa):=Fin P.cm
abbrev Dart (P:aa):=aj P.Edge
abbrev Face (P:aa):=Fin P.faces.length
def boundary (P:aa) (f:P.Face):List P.Dart:=P.faces.get f
def aB {α:Type*}:aj α→α
 | .pos e=>e
 | .neg e=>e
@[simp]
lemma wd {α:Type*} (d:aj α) :
  aB d.flip=aB d:=by cases d<;>rfl
def a5 {α:Type*} (word:List (aj α)) :List (aj α):=word.reverse.map aj.flip
@[simp]
lemma aeX {α:Type*} (word:List (aj α)) :
  (a5 word).length=word.length:=by simp [a5]
@[simp]
lemma aks {α:Type*} (word:List (aj α)) :
  a5 (a5 word)=word:=by simp [a5,aik]
@[simp]
lemma aeY {α:Type*} (left right:List (aj α)) :
  a5 (left++right)=a5 right++a5 left:=by simp [a5]
lemma j2 {α:Type*} {left right:List (aj α)} (h:left.IsRotated right) :(a5 left).IsRotated (a5 right):=h.reverse.map aj.flip
@[simp]
lemma ajb {α:Type*} (left right:List (aj α)) :(a5 left).IsRotated (a5 right) ↔ left.IsRotated right:=⟨fun h↦by simpa using j2 h,j2⟩
@[simp]
lemma qI {α:Type*} (word:List (aj α)) :
  (a5 word).map aB=(word.map aB).reverse:=by simp [a5,aik]
structure a2 (α β:Type*) where
 cv:α ≃ β
 reverse:α→Bool
namespace a2
def mapDart {α β:Type*} (e:a2 α β):aj α→aj β
 | .pos a=>
   if e.reverse a then
    .neg (e.cv a)
   else
    .pos (e.cv a)
 | .neg a=>
   if e.reverse a then
    .pos (e.cv a)
   else
    .neg (e.cv a)
def refl (α:Type*):a2 α α where
 cv:=Equiv.refl α
 reverse:=fun _↦false
def symm {α β:Type*} (e:a2 α β):a2 β α where
 cv:=e.cv.symm
 reverse:=fun b↦e.reverse (e.cv.symm b)
def ofEquiv {α β:Type*} (e:α ≃ β):a2 α β where
 cv:=e
 reverse:=fun _↦false
@[simp]
lemma aqn {α:Type*} (d:aj α) :
  (refl α).mapDart d=d:=by cases d<;>rfl
@[simp]
lemma aeZ {α β:Type*} (e:a2 α β) (d:aj α) :
  e.symm.mapDart (e.mapDart d)=d:=by cases d<;>simp [mapDart,symm]<;>split_ifs<;>simp_all
@[simp]
lemma ae0 {α β:Type*} (e:a2 α β) (d:aj β) :
  e.mapDart (e.symm.mapDart d)=d:=by cases d<;>simp [mapDart,symm]<;>split_ifs<;>simp_all
def ae1 {α β:Type*} (e:a2 α β) :
  aj α ≃ aj β where
 toFun:=e.mapDart
 invFun:=e.symm.mapDart
 left_inv:=e.aeZ
 right_inv:=e.ae0
@[simp]
lemma aox {α β:Type*} (e:a2 α β) (d:aj α) :e.ae1 d=e.mapDart d:=rfl
@[simp]
lemma r4 {α β:Type*} (e:a2 α β) (d:aj α) :
  aB (e.mapDart d)=e.cv (aB d):=by cases d<;>simp [mapDart]<;>split<;>rfl
@[simp]
lemma we {α β:Type*} (e:a2 α β) (d:aj α) :
  e.mapDart d.flip=(e.mapDart d).flip:=by cases d<;>simp [mapDart,aj.flip]<;>split<;>rfl
@[simp]
lemma aoy {α β:Type*} (e:α ≃ β) (d:aj α) :
  (ofEquiv e).mapDart d=aj.mapEquiv e d:=by cases d<;>rfl
@[simp]
lemma amq {α β:Type*} (e:α ≃ β) (l:List (aj α)) :
  l.map (ofEquiv e).mapDart=l.map (aj.mapEquiv e):=by simp [List.map_inj_left]
lemma aaS {α:Type*} (l:List (aj α)) :
  l.map (refl α).mapDart=l:=by simp [List.map_id'']
lemma qo {α β:Type*} (e:a2 α β) (l:List (aj α)) :
  (l.map e.mapDart).map e.symm.mapDart=l:=by simp [aik]
@[simp]
lemma tw {α β:Type*} (e:a2 α β) (word:List (aj α)) :a5 (word.map e.mapDart) =
   (a5 word).map e.mapDart:=by simp [a5,aik]
end a2
@[simp]
lemma xP {α β:Type*} (e:α ≃ β) (d:aj α) :
  aB (aj.mapEquiv e d)=e (aB d):=by cases d<;>rfl
@[simp]
lemma mapEquiv_refl {α:Type*} (d:aj α) :
  aj.mapEquiv (Equiv.refl α) d=d:=by cases d<;>rfl
@[simp]
lemma mapEquiv_trans {α β γ:Type*} (e:α ≃ β) (f:β ≃ γ) (d:aj α) :aj.mapEquiv (e.trans f) d =
   aj.mapEquiv f (aj.mapEquiv e d):=by cases d<;>rfl
@[simp]
lemma mapEquiv_symm_apply {α β:Type*} (e:α ≃ β) (d:aj α) :
  aj.mapEquiv e.symm (aj.mapEquiv e d)=d:=by cases d<;>simp [aj.mapEquiv]
@[simp]
lemma ajq {α β:Type*} (e:α ≃ β) (word:List (aj α)) :a5 (word.map (aj.mapEquiv e)) =
   (a5 word).map (aj.mapEquiv e):=by simp [a5,aik]
structure cD (P:aa) where
 face:P.Face
 orientation:Bool
deriving DecidableEq,Fintype
namespace cD
def pos {P:aa} (f:P.Face):P.cD:=⟨f,false⟩
def neg {P:aa} (f:P.Face):P.cD:=⟨f,true⟩
def flip {P:aa} (f:P.cD) :P.cD:=⟨f.face,!f.orientation⟩
@[simp]
lemma atK {P:aa} (f:P.Face) :(pos f).face=f:=rfl
@[simp]
lemma atL {P:aa} (f:P.Face) :(neg f).face=f:=rfl
@[simp]
lemma amF {P:aa} (f:P.cD) :f.flip.face=f.face:=rfl
@[simp]
lemma atM {P:aa} (f:P.Face) :(pos f).flip=neg f:=rfl
@[simp]
lemma atN {P:aa} (f:P.Face) :(neg f).flip=pos f:=rfl
@[simp]
lemma flip_flip {P:aa} (f:P.cD) :
  f.flip.flip=f:=by cases f; simp [flip]
end cD
def a0 (P:aa) (f:P.cD):List P.Dart:=if f.orientation then a5 (P.boundary f.face) else P.boundary f.face
@[simp]
lemma alr (P:aa) (f:P.Face) :P.a0 (.pos f)=P.boundary f:=rfl
@[simp]
lemma als (P:aa) (f:P.Face) :P.a0 (.neg f)=a5 (P.boundary f):=rfl
@[simp]
lemma acR (P:aa) (f:P.cD) :
  P.a0 f.flip=a5 (P.a0 f):=by rcases f with ⟨_,_ | _⟩<;>simp [cD.flip,a0]
@[simp]
lemma ji (P:aa) (f:P.cD) :
  (P.a0 f).length=(P.boundary f.face).length:=by rcases f with ⟨_,_ | _⟩<;>simp [a0]
def aK (P:aa) (f:P.Face) (e:P.Edge):ℕ:=((P.boundary f).map aB).count e
lemma gR (P:aa) (f:P.cD) (e:P.Edge) :((P.a0 f).map aB).count e =
   P.aK f.face e:=by rcases f with ⟨_,_ | _⟩<;>simp [a0,aK]
def a4 (P:aa) (e:P.Edge):ℕ:=∑ f:P.Face,P.aK f e
def bu (P:aa) (e:P.Edge):Prop:=P.a4 e=1
def ag (P:aa):Prop:=
 Nonempty P.Face ∧
  (∀ f,P.boundary f≠[]) ∧
  (∀ f g,(P.boundary f).IsRotated (P.boundary g)→f=g) ∧
  ∀ e,P.a4 e=1∨P.a4 e=2
def cU (P:aa) (f g:P.Face):Prop:=
 ∃ e:P.Edge,
  e∈(P.boundary f).map aB∧e∈(P.boundary g).map aB
def IsConnected (P:aa):Prop:=Nonempty P.Face∧∀ f g,Relation.ReflTransGen P.cU f g
abbrev ry:aa where
 cm:=0
 faces:=[[]]
abbrev fk:aa where
 cm:=1
 faces:=[[.pos 0],[.neg 0]]
lemma aaT (f:ry.Face) :
  ry.boundary f=[]:=by simp [boundary]
lemma tL :¬ ry.ag:=fun h↦h.2.1 ⟨0,by simp⟩ (aaT _)
@[simp]
lemma agO :fk.boundary 0=[.pos 0]:=rfl
@[simp]
lemma ahE :fk.boundary 1=[.neg 0]:=rfl
lemma tM (f:fk.Face) :
  fk.boundary f≠[]:=by fin_cases f<;>simp
lemma sW (f g:fk.Face) (h:(fk.boundary f).IsRotated (fk.boundary g)) :
  f=g:=by fin_cases f<;>fin_cases g<;>simp_all
@[simp]
lemma af1 (e:fk.Edge) :
  fk.a4 e=2:=by fin_cases e;decide
lemma vM :fk.ag:=
 ⟨⟨0,by simp⟩,tM,
  sW,fun _↦by simp⟩
structure ab5 (P Q:aa) where
 cv:P.Edge ≃ Q.Edge
 aC:P.Face ≃ Q.Face
 aW :
  ∀ f,((P.boundary f).map (aj.mapEquiv cv)).IsRotated
   (Q.boundary (aC f))
namespace ab5
end ab5
structure ay (P Q:aa) where
 bx:a2 P.Edge Q.Edge
 aC:P.Face ≃ Q.Face
 aW :
  ∀ f,((P.boundary f).map bx.mapDart).IsRotated
   (Q.boundary (aC f))
namespace ay
abbrev cv {P Q:aa} (e:ay P Q) :P.Edge ≃ Q.Edge:=e.bx.cv
def refl (P:aa):ay P P where
 bx:=a2.refl P.Edge
 aC:=Equiv.refl P.Face
 aW f:=by simp [a2.aaS]; rfl
def symm {P Q:aa} (e:ay P Q) :
  ay Q P where
 bx:=e.bx.symm
 aC:=e.aC.symm
 aW f:=by simpa [aik] using (e.aW (e.aC.symm f)).symm.map e.bx.symm.mapDart
lemma ga {P Q:aa} (e:ay P Q) (f:P.Face) (a:P.Edge) :P.aK f a = Q.aK (e.aC f) (e.cv a):=
 (akj _ _ e.cv.injective a).symm.trans
  (by simpa [aK,aik] using
   ((e.aW f).map aB).perm.count_eq (e.cv a))
lemma k6 {P Q:aa} (e:ay P Q) (a:P.Edge) :P.a4 a=Q.a4 (e.cv a):=ao0 e.aC _ _ fun f↦e.ga f a
lemma dC {P Q:aa} (e:ay P Q) (f:P.Face) :
  (P.boundary f).length=(Q.boundary (e.aC f)).length:=by simpa using (e.aW f).perm.length_eq
lemma aeo {P Q:aa} (e:ay P Q) {f g:P.Face} (h:(P.boundary f).IsRotated (P.boundary g)) :(Q.boundary (e.aC f)).IsRotated (Q.boundary (e.aC g)):=
 (e.aW f).symm.trans
  ((h.map e.bx.mapDart).trans (e.aW g))
lemma aiG {P Q:aa} (e:ay P Q) (f g:P.Face) :(P.boundary f).IsRotated (P.boundary g) ↔ (Q.boundary (e.aC f)).IsRotated (Q.boundary (e.aC g)):=⟨e.aeo,fun h↦by simpa [symm] using e.symm.aeo h⟩
lemma ni {P Q:aa} (e:ay P Q) {f g:P.Face} (h:P.cU f g) :
  Q.cU (e.aC f) (e.aC g):=by have k x:=((e.aW x).map aB).perm.subset;let ⟨a,hf,hg⟩:=h;exact ⟨e.cv a,k f (by simpa using hf),k g (by simpa using hg)⟩
lemma gn {P Q:aa} (e:ay P Q) (a:P.Edge) :
  P.bu a↔Q.bu (e.cv a):=by simp [bu,e.k6]
lemma e4 {P Q:aa}
  (e:ay P Q) (h:P.ag):Q.ag:=by
 refine ⟨e.aC.nonempty_congr.mp h.1,fun q hq↦h.2.1 (e.aC.symm q) ?_,
  fun q r o3↦e.aC.symm.injective (h.2.2.1 _ _ ((e.aiG _ _).mpr
  (by simpa using o3))),fun b↦by simpa [e.k6] using h.2.2.2 (e.cv.symm b)⟩
 simpa [hq] using e.dC (e.aC.symm q)
lemma isConnected {P Q:aa} (e:ay P Q) (h:P.IsConnected):Q.IsConnected:=
 ⟨e.aC.nonempty_congr.mp h.1,fun q r↦by
  simpa [Function.onFun] using (h.2 (e.aC.symm q) (e.aC.symm r)).lift e.aC
   fun _ _↦e.ni⟩
end ay
def tN (P:aa):Prop:=Nonempty (ay ry P)
lemma tN.ae2 {P:aa} (h:P.tN) :¬ P.ag:=fun hv↦h.elim fun e↦tL (e.symm.e4 hv)
namespace ay
end ay
end aa
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
structure af (_n:ℕ) where
 val:ℂ
 property:val∈Metric.closedBall (0:ℂ) 1
namespace af
instance (n:ℕ):CoeOut (af n) ℂ:=⟨val⟩
lemma ext {n:ℕ} {x y:af n} (h:x.val=y.val):x=y:=by cases x; cases y; congr
instance (n:ℕ):TopologicalSpace (af n):=TopologicalSpace.induced val inferInstance
lemma continuous_val {n:ℕ}:Continuous (fun x:af n=>x.val):=continuous_induced_dom
def acS {m n:ℕ} (h:m=n) :
  af m≃ₜaf n:=by subst n;exact Homeomorph.refl _
def bo (n:ℕ):C(Circle,af n) where
 toFun z:=⟨z,by
  rw [acg];exact z.property.le⟩
 continuous_toFun:=continuous_induced_rng.2 continuous_subtype_val
def aP {n:ℕ} (i:Fin n) (t:unitInterval):ℝ:=2*Real.pi*((i.val:ℝ)+t) / n
lemma adD {n:ℕ} (i:Fin n):Continuous (aP i):=by unfold aP;fun_prop
def side {n:ℕ} (i:Fin n):C(unitInterval,af n) where
 toFun t:=bo n (Circle.exp (aP i t))
 continuous_toFun:=(bo n).continuous.comp (Circle.exp.continuous.comp (adD i))
lemma aeD {m n:ℕ} (h:m=n) (i:Fin m) (t:unitInterval) :
  acS h (side i t)=side (Fin.cast h i) t:=by subst n;rfl
lemma abD {n:ℕ} (i:Fin n) :
  side i 1=side (finRotate n i) 0:=by
 apply af.ext;show (Circle.exp _:ℂ)=Circle.exp _;congr 1;apply aes.mpr;obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero i.pos.ne';by_cases hi:i=Fin.last n
 ·subst i;exact ⟨1,by simp [aP]; field_simp⟩
 ·exact ⟨0,by simp [aP,Fin.val_add_one_of_lt (Fin.val_lt_last hi)]⟩
lemma agP {n:ℕ} (i:Fin n) (t:unitInterval) :(side i t:ℂ)∈Metric.sphere 0 1:=(Circle.exp (aP i t)).property
lemma x7 {n:ℕ} (hn:0 < n) (x:af n) (hx:(x:ℂ)∈Metric.sphere 0 1) :
  ∃ i:Fin n,∃ t:unitInterval,side i t=x:=by
 have hn':(0:ℝ) < n:=by exact_mod_cast hn
 obtain ⟨θ,hθ,atO⟩:=Circle.periodic_exp.exists_mem_Ico₀ av1 (Complex.arg x.val)
 obtain ⟨r,hr⟩:∃ r,r=θ*n / (2*Real.pi):=⟨_,rfl⟩
 have h0:0≤r:=by rw [hr]; exact div_nonneg (mul_nonneg hθ.1 hn'.le) av1.le
 have h1:r < n:=by rw [hr,div_lt_iff₀ av1]; nlinarith [hθ.2]
 refine ⟨⟨⌊r⌋₊,(Nat.floor_lt h0).2 h1⟩,⟨r - ⌊r⌋₊,sub_nonneg.2 (Nat.floor_le h0),
  by linarith [Nat.lt_floor_add_one r]⟩,af.ext ?_⟩
 show (Circle.exp (aP _ _):ℂ)=x.val
 rw [show aP _ _=θ by simp [aP,hr]; field_simp,←atO]
 exact congrArg Subtype.val (Circle.exp_arg ⟨x.val,hx⟩)
lemma xi (i:Fin 1):side i 0=side i 1:=by simpa using (abD i).symm
end af
namespace aO
universe u
abbrev i6 (Face:Type u) (cS:Face→ℕ):Type u:=Σ f,af (cS f)
structure Side (Face:Type u) (cS:Face→ℕ) where
 face:Face
 index:Fin (cS face)
namespace Side
def point {Face:Type u} {cS:Face→ℕ} (s:Side Face cS) (t:unitInterval):i6 Face cS:=⟨s.face,af.side s.index t⟩
end Side
inductive cF where
 | same
 | opposite
deriving DecidableEq
namespace cF
def homeomorph:cF→(unitInterval≃ₜunitInterval)
 | same=>Homeomorph.refl unitInterval
 | opposite=>unitInterval.symmHomeomorph
@[simp]
lemma vy (t:unitInterval):homeomorph same t=t:=rfl
lemma fA (t:unitInterval) :homeomorph opposite t=unitInterval.symm t:=rfl
end cF
structure bY (Face:Type u) (cS:Face→ℕ) where
 source:Side Face cS
 target:Side Face cS
 direction:cF
namespace bY
def parameter {Face:Type u} {cS:Face→ℕ} (aw:bY Face cS):unitInterval≃ₜunitInterval:=aw.direction.homeomorph
end bY
inductive Generator {Face:Type u} {cS:Face→ℕ}
  (cT:Set (bY Face cS)) :
  i6 Face cS→i6 Face cS→Prop
 | glue (aw:bY Face cS)
   (h:aw∈cT) (t:unitInterval) :
   Generator cT (aw.source.point t)
    (aw.target.point (aw.parameter t))
def setoid {Face:Type u} {cS:Face→ℕ} (cT:Set (bY Face cS)) :Setoid (i6 Face cS):=Relation.EqvGen.setoid (Generator cT)
@[simp]
lemma aqo {Face:Type u} {cS:Face→ℕ} :
  setoid (∅:Set (bY Face cS))=⊥:=by
 ext x y
 exact ⟨fun h=>by
  induction h with
  | rel _ _ h=>obtain ⟨_,⟨⟩,_⟩:=h
  | _=>simp_all,fun h=>(h:x=y)▸Relation.EqvGen.refl _⟩
lemma i7 {Face:Type u} {cS:Face→ℕ} {cT:Set (bY Face cS)} (aw:bY Face cS) (h:aw∈cT) (t:unitInterval) :setoid cT (aw.source.point t) (aw.target.point (aw.parameter t)):=Relation.EqvGen.rel _ _ (Generator.glue aw h t)
abbrev uq {Face:Type u} {cS:Face→ℕ} (cT:Set (bY Face cS)):Type u:=Quotient (setoid cT)
def mk {Face:Type u} {cS:Face→ℕ} (cT:Set (bY Face cS)) :i6 Face cS→uq cT:=@Quotient.mk' _ (setoid cT)
lemma continuous_mk {Face:Type u} {cS:Face→ℕ} (cT:Set (bY Face cS)) :Continuous (mk cT):=continuous_quotient_mk'
lemma ur {Face:Type u} {cS:Face→ℕ} {cT:Set (bY Face cS)} (aw:bY Face cS) (h:aw∈cT) (t:unitInterval) :mk cT (aw.source.point t) = mk cT (aw.target.point (aw.parameter t)):=aoJ (i7 aw h t)
def u0 {alu:Type u} {agQ:alu→ℕ} {alv:Type u} {agR:alv→ℕ} {aaU:Set (bY alu agQ)} {aaV:Set (bY alv agR)} (e:i6 alu agQ≃ₜi6 alv agR) (h:∀ x y,setoid aaU x y↔setoid aaV (e x) (e y)) :uq aaU≃ₜuq aaV:=Homeomorph.Quotient.congr e h
end aO
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aa
open scoped BigOperators
open av
abbrev an (P:aa):=Σ f:P.Face,Fin (P.boundary f).length
instance aal (P:aa) :Fintype P.an:=inferInstance
namespace an
def bg {P:aa} (o:P.an):P.Dart:=(P.boundary o.1).get o.2
def edge {P:aa} (o:P.an):P.Edge:=aB o.bg
@[simp]
lemma vz (P:aa) (f:P.Face) (i:Fin (P.boundary f).length) :
  (show P.an from ⟨f,i⟩).bg=(P.boundary f).get i:=rfl
@[simp]
lemma edge_mk (P:aa) (f:P.Face) (i:Fin (P.boundary f).length) :
  (show P.an from ⟨f,i⟩).edge =
   aB ((P.boundary f).get i):=rfl
end an
def aX (P:aa) (o:P.an) :
  aO.Side P.Face fun f=>(P.boundary f).length:=⟨o.1,o.2⟩
@[simp]
lemma amr (P:aa) (o:P.an) :(P.aX o).face=o.1:=rfl
@[simp]
lemma alw (P:aa) (o:P.an) :(P.aX o).index=o.2:=rfl
def od (P:aa) (e:P.Edge) :
  Finset P.an:=by
 classical
 exact Finset.univ.filter fun o=>o.edge=e
@[simp]
lemma aeE (P:aa) (e:P.Edge) (o:P.an) :
  o∈P.od e↔o.edge=e:=by simp [od]
def g3
  (P:aa) (f:P.Face) (e:P.Edge):ℕ:=by
 classical
 exact ((Finset.univ:Finset (Fin (P.boundary f).length)).filter
  fun i=>aB ((P.boundary f).get i)=e).card
lemma pA (P:aa) (f:P.Face) (e:P.Edge) :
  P.g3 f e=P.aK f e:=by unfold g3 aK;simpa [List.ofFn_comp'] using ana e (List.Vector.ofFn fun i=>aB ((P.boundary f).get i))
lemma qr (P:aa) (e:P.Edge) :
  P.a4 e=(P.od e).card:=by simp only [a4,←pA,g3,←Finset.card_sigma];congr 1;ext;simp [an.edge,an.bg]
@[simp]
lemma adG (P:aa) (e:P.Edge) :(P.od e).card=P.a4 e:=(P.qr e).symm
lemma i8 {P:aa} {o p:P.an} (hop:o≠p) (fB:p.edge=o.edge) :
  ¬P.bu o.edge:=by
 intro h;have:=(avw (s:=P.od o.edge)).2 ⟨o,by simp,p,by simpa using fB,hop⟩
 simp_all [bu]
lemma wg {P:aa} (x d:P.Dart) :
  x=d∨x=d.flip↔aB x=aB d:=by cases x<;>cases d<;>simp [aB,aj.flip]
structure ao (P:aa) where
 source:P.an
 target:P.an
 bB:source≠target
 bL:¬P.bu source.edge
 ca:¬P.bu target.edge
 direction:aO.cF
 compatible :
  match direction with
  | .same=>target.bg=source.bg
  | .opposite=>target.bg=source.bg.flip
namespace ag
lemma qJ {P:aa} (h:P.ag) {e:P.Edge} (he:¬P.bu e) :P.a4 e=2:=(h.2.2.2 e).resolve_left he
lemma gK {P:aa} (h:P.ag) (source:P.an) (gj:¬P.bu source.edge) :∃! target:P.an,
   source≠target∧target.edge=source.edge:=by
 obtain ⟨o₁,o₂,fu,hs⟩:=ajK.1 ((P.adG _).trans (h.qJ gj))
 have hc o:o.edge=source.edge↔o=o₁∨o=o₂:=by rw [←P.aeE,hs]; simp
 rcases (hc source).1 rfl with rfl | rfl
 ·exact ⟨o₂,⟨fu,(hc _).2 (.inr rfl)⟩,fun t ht=>((hc t).1 ht.2).resolve_left (ann ht.1)⟩
 ·exact ⟨o₁,⟨fu.symm,(hc _).2 (.inl rfl)⟩,fun t ht=>((hc t).1 ht.2).resolve_right (ann ht.1)⟩
lemma pB {P:aa} (h:P.ag) (source:P.an) (gj:¬P.bu source.edge) :
  ∃ pairing:P.ao,pairing.source=source:=by obtain ⟨t,⟨fu,he⟩,-⟩:=h.gK source gj;rcases (wg t.bg source.bg).2 he with h | h;exacts [⟨⟨_,t,fu,gj,he▸gj,.same,h⟩,rfl⟩,⟨⟨_,t,fu,gj,he▸gj,.opposite,h⟩,rfl⟩]
end ag
namespace ao
def aw {P:aa} (pairing:P.ao) :
  aO.bY P.Face fun f=>(P.boundary f).length where
 source:=P.aX pairing.source
 target:=P.aX pairing.target
 direction:=pairing.direction
@[simp]
lemma j3 {P:aa} (pairing:P.ao) :pairing.aw.source=P.aX pairing.source:=rfl
@[simp]
lemma j4 {P:aa} (pairing:P.ao) :pairing.aw.target=P.aX pairing.target:=rfl
@[simp]
lemma aaW {P:aa} (pairing:P.ao) :pairing.aw.direction=pairing.direction:=rfl
end ao
def bS (P:aa) (_valid:P.ag) :
  Set (aO.bY P.Face fun f=>(P.boundary f).length):=Set.range ao.aw
@[simp]
lemma cV {P:aa} (valid:P.ag) (pairing:P.ao) :pairing.aw∈P.bS valid:=⟨pairing,rfl⟩
abbrev aF (P:aa):Type:=aO.i6 P.Face fun f=>(P.boundary f).length
abbrev a6 (P:aa) (valid:P.ag) :Setoid P.aF:=aO.setoid (P.bS valid)
abbrev aI (P:aa) (valid:P.ag):Type:=aO.uq (P.bS valid)
def bj (P:aa) (valid:P.ag) :P.aF→P.aI valid:=aO.mk (P.bS valid)
lemma gy (P:aa) (valid:P.ag) :Continuous (P.bj valid):=aO.continuous_mk (P.bS valid)
lemma fH {P:aa} (valid:P.ag) (pairing:P.ao) (t:unitInterval) :P.bj valid (pairing.aw.source.point t) = P.bj valid (pairing.aw.target.point (pairing.aw.parameter t)):=
 aO.ur pairing.aw
  (cV valid pairing) t
structure dj
  (P Q:aa) (ah:P.ag)
  (aq:Q.ag) where
 aam:P.aF→Q.aI aq
 wh:Q.aF→P.aI ah
 u1:Continuous aam
 tO:Continuous wh
 uu :
  ∀ x y,P.a6 ah x y→aam x=aam y
 r5 :
  ∀ x y,Q.a6 aq x y→wh x=wh y
 wj :
  ∀ x,Quotient.lift wh r5 (aam x)=P.bj ah x
 u2 :
  ∀ y,Quotient.lift aam uu (wh y)=Q.bj aq y
namespace dj
def toQuotient {P Q:aa} {ah:P.ag} {aq:Q.ag} (data:dj P Q ah aq) :P.aI ah→Q.aI aq:=Quotient.lift data.aam data.uu
def acq {P Q:aa} {ah:P.ag} {aq:Q.ag} (data:dj P Q ah aq) :Q.aI aq→P.aI ah:=Quotient.lift data.wh data.r5
@[simp]
lemma akC {P Q:aa} {ah:P.ag} {aq:Q.ag} (data:dj P Q ah aq) (x:P.aF) :data.toQuotient (P.bj ah x)=data.aam x:=rfl
@[simp]
lemma akt {P Q:aa} {ah:P.ag} {aq:Q.ag} (data:dj P Q ah aq) (y:Q.aF) :data.acq (Q.bj aq y)=data.wh y:=rfl
lemma acT {P Q:aa} {ah:P.ag} {aq:Q.ag} (data:dj P Q ah aq) :Continuous data.toQuotient:=data.u1.quotient_lift data.uu
lemma acr {P Q:aa} {ah:P.ag} {aq:Q.ag} (data:dj P Q ah aq) :Continuous data.acq:=data.tO.quotient_lift data.r5
def homeomorph {P Q:aa} {ah:P.ag} {aq:Q.ag} (data:dj P Q ah aq) :
  P.aI ah≃ₜQ.aI aq where
 toFun:=data.toQuotient
 invFun:=data.acq
 left_inv:=awP data.wj
 right_inv:=awP data.u2
 continuous_toFun:=data.acT
 continuous_invFun:=data.acr
end dj
def bd (P Q:aa) (ah:P.ag) (aq:Q.ag):Prop:=Nonempty (P.aI ah≃ₜQ.aI aq)
lemma dj.bK {P Q:aa} {ah:P.ag} {aq:Q.ag} (data:dj P Q ah aq) :bd P Q ah aq:=⟨data.homeomorph⟩
end aa
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
def bC (V:Type*) [Fintype V] (F:Finset (Finset V)):Set (V→ℝ):={x | x∈stdSimplex ℝ V∧∃ t∈F,∀ v∉t,x v=0}
namespace aiH
variable {V:Type*} [Fintype V] [DecidableEq V]
end aiH
namespace bC
variable {V:Type*} [Fintype V] {F:Finset (Finset V)}
lemma afL:bC V F⊆stdSimplex ℝ V:=fun _ hx=>hx.1
lemma isClosed:IsClosed (bC V F):=by
 have agS:bC V F =
   stdSimplex ℝ V∩⋃ t∈F,{x:V→ℝ | ∀ v∉t,x v=0}:=by ext x;simp [bC,ak6]
 rw [agS];refine (isClosed_stdSimplex ℝ V).inter ?_;refine Set.Finite.isClosed_biUnion F.finite_toSet ?_;intro t _
 have aqp:{x:V→ℝ | ∀ v∉t,x v=0} =
   ⋂ v∈{v:V | v∉t},{x:V→ℝ | x v=0}:=by ext x;simp
 rw [aqp];exact isClosed_biInter fun v _=>isClosed_eq (continuous_apply v) continuous_const
lemma isCompact:IsCompact (bC V F):=(isCompact_stdSimplex ℝ V).of_isClosed_subset isClosed afL
instance:CompactSpace (bC V F):=isCompact_iff_compactSpace.mp isCompact
lemma adH:bC V (∅:Finset (Finset V))=∅:=by ext x;simp [bC]
instance:IsEmpty (bC V (∅:Finset (Finset V))):=Set.isEmpty_coe_sort.mpr adH
end bC
namespace bG
variable {Vertex:Type*} [DecidableEq Vertex]
abbrev Face (faces:Finset (Finset Vertex)):={t:Finset Vertex // t∈faces}
def edges (faces:Finset (Finset Vertex)):Finset (Finset Vertex):=faces.biUnion fun t=>t.powersetCard 2
def cU (faces:Finset (Finset Vertex)) (f g:Face faces):Prop:=∃ e:Finset Vertex,e.card=2∧e⊆f.1∧e⊆g.1
def fC (faces:Finset (Finset Vertex)) (v:Vertex) (f g:Face faces):Prop:=∃ e:Finset Vertex,e.card=2∧v∈e∧e⊆f.1∧e⊆g.1
omit [DecidableEq Vertex] in
lemma mY {faces:Finset (Finset Vertex)} {v:Vertex} {f g:Face faces}
  (h:fC faces v f g):v∈g.1:=by rcases h with ⟨e,_hecard,hve,_hef,z4⟩;exact z4 hve
lemma rN {faces:Finset (Finset Vertex)} {f g:Face faces} (h:¬ cU faces f g) :
  (f.1∩g.1).card≤1:=by
 by_contra rz;have ajr:2≤(f.1∩g.1).card:=by omega
 obtain ⟨e,aoz,aqq⟩:=Finset.exists_subset_card_eq ajr;apply h;exact ⟨e,aqq,aoz.trans ahd,aoz.trans aln⟩
omit [DecidableEq Vertex] in
lemma qs {faces:Finset (Finset Vertex)} {v:Vertex} {f g:Face faces} (l5:v∈f.1) (h:Relation.ReflTransGen (fC faces v) f g) :
  v∈g.1:=by
 induction h with
 | refl=>exact l5
 | tail _h yM _ih=>exact mY yM
def rA (faces:Finset (Finset Vertex)):Prop:=∀ f g:Face faces,Relation.ReflTransGen (cU faces) f g
def d4 (faces:Finset (Finset Vertex)):Prop:=
 ∀ (v:Vertex) (f g:Face faces),v∈f.1→v∈g.1 →
  Relation.ReflTransGen (fC faces v) f g
section Geometric
variable [Fintype Vertex]
end Geometric
structure lg (faces:Finset (Finset Vertex)):Prop where
 sX:faces.Nonempty
 k7 :
  ∀ e∈edges faces,(faces.filter fun t=>e⊆t).card≤2
 pC:rA faces
end bG
structure bn (S:Type*) [TopologicalSpace S] where
 Vertex:Type
 [d1:Fintype Vertex]
 [dv:DecidableEq Vertex]
 faces:Finset (Finset Vertex)
 f0:∀ t∈faces,t.card=3
 homeo:bC Vertex faces≃ₜS
instance bn.pD {S:Type*} [TopologicalSpace S] (T:bn S):Fintype T.Vertex:=T.d1
instance bn.j5 {S:Type*} [TopologicalSpace S] (T:bn S):DecidableEq T.Vertex:=T.dv
namespace bn
variable {S:Type*} [TopologicalSpace S] (T:bn S)
abbrev lg:Prop:=bG.lg T.faces
abbrev bc:Set (T.Vertex→ℝ):=bC T.Vertex T.faces
include T in
lemma t2Space:T2Space S:=Topology.IsEmbedding.t2Space (Homeomorph.isEmbedding T.homeo.symm)
lemma sX [Nonempty S]:T.faces.Nonempty:=by let s:S:=Classical.choice inferInstance;rcases (T.homeo.symm s).2.2 with ⟨t,ht,_⟩;exact ⟨t,ht⟩
def edges:Finset (Finset T.Vertex):=T.faces.biUnion fun t=>t.powersetCard 2
lemma jr {e:Finset T.Vertex} (he:e∈T.edges):e.card=2:=by rcases aoA.mp he with ⟨t,_ht,het⟩;exact (ac7.mp het).2
lemma nj {e t:Finset T.Vertex} (ht:t∈T.faces) (het:e⊆t) (he:e.card=2):e∈T.edges:=aoA.mpr ⟨t,ht,ac7.mpr ⟨het,he⟩⟩
abbrev Edge:Type:={e:Finset T.Vertex // e∈T.edges}
abbrev Triangle:Type:={t:Finset T.Vertex // t∈T.faces}
lemma r6 (e:T.Edge):e.1.card=2:=T.jr e.2
lemma hY (t:T.Triangle):t.1.card=3:=T.f0 t.1 t.2
def hJ (e:T.Edge):T.Vertex:=(ajK.mp (T.r6 e)).choose
def iz (e:T.Edge):T.Vertex:=(ajK.mp (T.r6 e)).choose_spec.choose
lemma iR (e:T.Edge):T.hJ e≠T.iz e:=(ajK.mp (T.r6 e)).choose_spec.choose_spec.1
lemma ky (e:T.Edge):e.1={T.hJ e,T.iz e}:=(ajK.mp (T.r6 e)).choose_spec.choose_spec.2
lemma x8 (e:T.Edge):T.hJ e∈e.1:=by rw [T.ky e];simp
lemma x9 (e:T.Edge):T.iz e∈e.1:=by rw [T.ky e];simp
def bu (e:T.Edge):Prop:=(T.faces.filter fun t=>e.1⊆t).card=1
end bn
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
abbrev aU:Type:=EuclideanSpace ℝ (Fin 2)
def wk (C:Set aU):Prop:=∃ p:Fin 3→aU,AffineIndependent ℝ p∧C=convexHull ℝ (Set.range p)
lemma ae3 {p q:aU} (h0:p 0=q 0) (h1:p 1=q 1):p=q:=by
 ext i;fin_cases i
 ·exact h0
 ·exact h1
lemma pE {ι:Type*} {f:ι→aU} (hf:AffineIndependent ℝ f) {S:Finset aU} (hS:∀ a∈S,a∈Set.range f) :
  AffineIndependent ℝ ((↑):S→aU):=by
 classical
 choose g hg using fun a:S=>hS a.1 a.2
 have hinj:Function.Injective g:=by
  intro a b hab
  apply aa5
  rw [←hg a,←hg b,hab]
 have heq:((↑):S→aU)=f∘g:=by
  funext a
  exact (hg a).symm
 rw [heq]
 exact hf.comp_embedding ⟨g,hinj⟩
lemma gL {x y z:aU} (h:AffineIndependent ℝ ![x,y,z]) :
  segment ℝ x y∩segment ℝ y z={y}:=by
 classical
 have hxz:x≠z:=h.injective.ne (show (0:Fin 3)≠2 by decide)
 have hS:AffineIndependent ℝ ((↑):({x,y,z}:Finset aU)→aU):=by
  refine pE h fun a ha=>?_
  simp only [ajp,ahf] at ha
  rcases ha with rfl | rfl | rfl
  ·exact ⟨0,rfl⟩
  ·exact ⟨1,rfl⟩
  ·exact ⟨2,rfl⟩
 have ass:({x,y}:Finset aU)⊆{x,y,z}:=by
  intro a ha
  simp only [ajp,ahf] at ha ⊢
  tauto
 have ast:({y,z}:Finset aU)⊆{x,y,z}:=by
  intro a ha
  simp only [ajp,ahf] at ha ⊢
  tauto
 have agT:=hS.convexHull_inter ass ast
 have aaX:({x,y}∩{y,z}:Finset aU)={y}:=by
  ext a
  simp only [aoK,ajp,ahf]
  constructor
  ·rintro ⟨h₁,rfl | rfl⟩
   ·rfl
   ·rcases h₁ with rfl | rfl
    ·exact absurd rfl hxz
    ·rfl
  ·rintro rfl
   exact ⟨Or.inr rfl,Or.inl rfl⟩
 rw [←atz,aaX] at agT
 simpa [Finset.coe_insert,Finset.coe_singleton,convexHull_pair,convexHull_singleton]
  using agT.symm
structure bT where
 Vertex:Type
 [d1:Fintype Vertex]
 [dv:DecidableEq Vertex]
 position:Vertex→aU
 dD:Function.Injective position
 fv:Finset (Finset Vertex)
 nonempty_of_mem:∀ s∈fv,s.Nonempty
 card_le_three:∀ s∈fv,s.card≤3
 down_closed:∀ s∈fv,∀ s'⊆s,s'.Nonempty→s'∈fv
 affineIndependent:∀ s∈fv,AffineIndependent ℝ fun v:s=>position v
 sY:∀ s∈fv,∀ t∈fv,
  convexHull ℝ (position '' s)∩convexHull ℝ (position '' t) =
   convexHull ℝ (position '' ((s∩t:Finset Vertex):Set Vertex))
structure cq where
 Vertex:Type
 [d1:Fintype Vertex]
 [dv:DecidableEq Vertex]
 position:Vertex→aU
 dD:Function.Injective position
 og:Finset (Finset Vertex)
 zD:∀ t∈og,t.card=3
 hZ:∀ t∈og,
  AffineIndependent ℝ fun v:t=>position v
 acU:∀ s∈og,∀ t∈og,
  convexHull ℝ (position '' s)∩convexHull ℝ (position '' t) =
   convexHull ℝ (position '' ((s∩t:Finset Vertex):Set Vertex))
instance bT.pD (T:bT):Fintype T.Vertex:=T.d1
instance bT.j5 (T:bT):DecidableEq T.Vertex:=T.dv
instance cq.pD (T:cq):Fintype T.Vertex:=T.d1
instance cq.j5 (T:cq):DecidableEq T.Vertex:=T.dv
namespace cq
variable (M:cq)
def faces:Finset (Finset M.Vertex):=M.og.biUnion fun t=>t.powerset.filter (·.Nonempty)
lemma ml {s:Finset M.Vertex} :
  s∈M.faces↔s.Nonempty∧∃ t∈M.og,s⊆t:=by simp only [faces,aoA,aba,Finset.mem_powerset];aesop
def ao7:bT where
 Vertex:=M.Vertex
 position:=M.position
 dD:=M.dD
 fv:=M.faces
 nonempty_of_mem:=fun _ hs=>(M.ml.mp hs).1
 card_le_three:=by
  intro s hs
  obtain ⟨-,t,ht,z5⟩:=M.ml.mp hs
  exact (avr z5).trans (M.zD t ht).le
 down_closed:=by
  intro s hs s' atP asu
  obtain ⟨-,t,ht,z5⟩:=M.ml.mp hs
  exact M.ml.mpr ⟨asu,t,ht,atP.trans z5⟩
 affineIndependent:=by
  intro s hs
  obtain ⟨-,t,ht,z5⟩:=M.ml.mp hs
  exact (M.hZ t ht).comp_embedding
   ⟨fun v:s=>(⟨v.1,z5 v.2⟩:t),by
    intro a b h
    apply aa5
    exact congrArg (fun q:t=>q.1) h⟩
 sY:=by
  intro s hs t ht
  obtain ⟨-,S,hS,hsS⟩:=M.ml.mp hs
  obtain ⟨-,T,hT,htT⟩:=M.ml.mp ht
  have ao8:=M.acU S hS T hT
  have asv:M.position '' (s:Set M.Vertex)⊆M.position '' (S:Set M.Vertex):=
   arI hsS
  have asw:M.position '' (t:Set M.Vertex)⊆M.position '' (T:Set M.Vertex):=
   arI htT
  apply ase
  ·intro x hx
   have ajs:x∈convexHull ℝ (M.position '' (S:Set M.Vertex)) ∩
     convexHull ℝ (M.position '' (T:Set M.Vertex)):=
    ⟨convexHull_mono asv hx.1,convexHull_mono asw hx.2⟩
   rw [ao8] at ajs
   have hSI:AffineIndependent ℝ
     ((↑):(S.image M.position)→aU):=by
    let e:S ≃ S.image M.position:=Equiv.ofBijective
     (fun v=>⟨M.position v,aqJ.mpr ⟨v,v.2,rfl⟩⟩)
     ⟨fun a b hab=>aa5 (M.dD (congrArg Subtype.val hab)),by
      rintro ⟨p,hp⟩
      obtain ⟨v,hv,rfl⟩:=aqJ.mp hp
      exact ⟨⟨v,hv⟩,rfl⟩⟩
    have heq:((↑):(S.image M.position)→aU)∘e =
      (fun v:S=>M.position v):=by rfl
    have alx:AffineIndependent ℝ (((↑):(S.image M.position)→aU)∘e):=by
     rw [heq]
     exact M.hZ S hS
    exact (affineIndependent_equiv e).mp alx
   have hTI:AffineIndependent ℝ
     ((↑):(T.image M.position)→aU):=by
    let e:T ≃ T.image M.position:=Equiv.ofBijective
     (fun v=>⟨M.position v,aqJ.mpr ⟨v,v.2,rfl⟩⟩)
     ⟨fun a b hab=>aa5 (M.dD (congrArg Subtype.val hab)),by
      rintro ⟨p,hp⟩
      obtain ⟨v,hv,rfl⟩:=aqJ.mp hp
      exact ⟨⟨v,hv⟩,rfl⟩⟩
    have heq:((↑):(T.image M.position)→aU)∘e =
      (fun v:T=>M.position v):=by rfl
    have alx:AffineIndependent ℝ (((↑):(T.image M.position)→aU)∘e):=by
     rw [heq]
     exact M.hZ T hT
    exact (affineIndependent_equiv e).mp alx
   have ao9:s.image M.position⊆S.image M.position:=
    amK hsS
   have anH:(S∩T).image M.position⊆S.image M.position:=
    amK ahd
   have oh:=hSI.convexHull_inter ao9 anH
   rw [←atz] at oh
   have akW:x∈convexHull ℝ ((s∩(S∩T)).image M.position:Set aU):=by
    rw [avx _ _ M.dD,oh]
    constructor
    ·simpa only [aqN] using hx.1
    ·simpa only [aqN] using ajs
   have atQ:s∩(S∩T)=s∩T:=by
    ext v
    simp only [aoK]
    aesop
   rw [atQ] at akW
   have anI:(s∩T).image M.position⊆T.image M.position:=
    amK aln
   have apa:t.image M.position⊆T.image M.position:=
    amK htT
   have n8:=hTI.convexHull_inter anI apa
   rw [←atz] at n8
   have ajt:x∈convexHull ℝ (((s∩T)∩t).image M.position:Set aU):=by
    rw [avx _ _ M.dD,n8]
    exact ⟨akW,by simpa only [aqN] using hx.2⟩
   have aaX:(s∩T)∩t=s∩t:=by
    ext v
    simp only [aoK]
    aesop
   rw [aaX] at ajt
   simpa only [aqN] using ajt
  ·intro x hx
   exact ⟨convexHull_mono (arI ahd) hx,
    convexHull_mono (arI aln) hx⟩
end cq
namespace bT
variable (K:bT)
def eL (s:Finset K.Vertex):Set aU:=convexHull ℝ (K.position '' s)
def support:Set aU:=⋃ s∈K.fv,K.eL s
lemma zE {s:Finset K.Vertex} (hs:s∈K.fv) :K.eL s⊆K.support:=Set.subset_biUnion_of_mem hs
lemma acV (s:Finset K.Vertex):IsCompact (K.eL s):=Set.Finite.isCompact_convexHull (𝕜:=ℝ) (s.finite_toSet.image K.position)
lemma js:IsCompact K.support:=K.fv.finite_toSet.isCompact_biUnion fun s _=>K.acV s
def cells:Finset (Finset K.Vertex):=K.fv.filter fun s=>s.card=3
def acs:bT where
 Vertex:=K.Vertex
 position:=K.position
 dD:=K.dD
 fv:=K.fv.filter fun s=>s.card≤2
 nonempty_of_mem:=by intro s hs;exact K.nonempty_of_mem s (aba.mp hs).1
 card_le_three:=by intro s hs;exact (aba.mp hs).2.trans (by omega)
 down_closed:=by intro s hs t hts ht;apply aba.mpr;exact ⟨K.down_closed s (aba.mp hs).1 t hts ht,(avr hts).trans (aba.mp hs).2⟩
 affineIndependent:=by intro s hs;exact K.affineIndependent s (aba.mp hs).1
 sY:=by intro s hs t ht;exact K.sY s (aba.mp hs).1 t (aba.mp ht).1
@[simp] theorem ajc {s:Finset K.Vertex} :
  s∈K.acs.fv↔s∈K.fv∧s.card≤2:=by
 classical
 exact aba
@[simp] theorem aly:K.acs.position=K.position:=rfl
@[simp] theorem aku (s:Finset K.Vertex) :
  K.acs.eL s=K.eL s:=rfl
def acW:Prop:=∀ s∈K.fv,∃ t∈K.fv,s⊆t∧t.card=3
end bT
namespace cq
variable (M:cq)
end cq
namespace bT
variable (K:bT)
end bT
namespace alz
end alz
namespace aqs
end aqs
namespace bT
variable (K:bT)
lemma cW {t:Finset K.Vertex} (ht:t∈K.cells) :t∈K.fv:=(aba.mp ht).1
lemma z6 {t:Finset K.Vertex} (ht:t∈K.cells):t.card=3:=(aba.mp ht).2
def gM (x:K.Vertex→ℝ):aU:=∑ v,x v • K.position v
lemma aeF :
  Continuous fun x:K.Vertex→ℝ=>K.gM x:=by unfold gM;exact continuous_finsetSum _ fun v _=>(continuous_apply v).smul continuous_const
lemma h5 {x:K.Vertex→ℝ} {t:Finset K.Vertex} (yN:∀ v∉t,x v=0) :K.gM x=∑ v∈t,x v • K.position v:=
 (arv (amQ t)
  (fun v _ hv=>by rw [yN v hv,zero_smul])).symm
lemma l6 {x:K.Vertex→ℝ} {t:Finset K.Vertex} (yN:∀ v∉t,x v=0) :∑ v,x v=∑ v∈t,x v:=(arv (amQ t) (fun v _ hv=>yN v hv)).symm
lemma nk {x:K.Vertex→ℝ} {t:Finset K.Vertex} (yN:∀ v∉t,x v=0) (h0:∀ v,0≤x v) (h1:∑ v,x v=1) :
  K.gM x∈K.eL t:=by
 have amG:∑ v∈t,x v=1:=by
  rw [←K.l6 yN]
  exact h1
 rw [K.h5 yN,eL,←avp _ _ amG]
 exact Finset.centerMass_mem_convexHull t (fun v _=>h0 v) (by rw [amG]; norm_num)
  (fun v hv=>avf _ hv)
lemma jH {p:aU} {t:Finset K.Vertex} (hp:p∈K.eL t) :∃ x:K.Vertex→ℝ,(∀ v∉t,x v=0)∧(∀ v,0≤x v)∧(∑ v,x v=1) ∧
   K.gM x=p:=by
 classical
 rw [eL,←aqN,Finset.convexHull_eq] at hp
 obtain ⟨w,hw0,hw1,hwp⟩:=hp
 have atR:∀ g:aU→ℝ,∑ q∈t.image K.position,g q=∑ v∈t,g (K.position v):=
  fun g=>Finset.sum_image fun v _ v' _ h=>K.dD h
 refine ⟨fun v=>if v∈t then w (K.position v) else 0,fun v hv=>by simp [hv],?_,?_,?_⟩
 ·intro v
  by_cases hv:v∈t
  ·simpa [hv] using hw0 _ (Finset.mem_image_of_mem _ hv)
  ·simp [hv]
 ·rw [Finset.sum_ite_mem,Finset.univ_inter,←atR]
  exact hw1
 ·have yN:∀ v∉t,(fun v=>if v∈t then w (K.position v) else 0) v=0:=
   fun v hv=>by simp [hv]
  rw [K.h5 yN]
  have atS:∑ v∈t,(if v∈t then w (K.position v) else 0) • K.position v =
    ∑ v∈t,w (K.position v) • K.position v:=
   ajN rfl fun v hv=>by rw [if_pos hv]
  have asx:∑ q∈t.image K.position,w q • q =
    ∑ v∈t,w (K.position v) • K.position v:=
   Finset.sum_image fun v _ v' _ h=>K.dD h
  rw [avp _ id hw1] at hwp
  simp only [id_eq] at hwp
  rw [atS,←asx]
  exact hwp
lemma nH {t:Finset K.Vertex} (ht:t∈K.fv) {x y:K.Vertex→ℝ} (hx:∀ v∉t,x v=0) (hy:∀ v∉t,y v=0) (pF:∑ v,x v=1) (uv:∑ v,y v=1)
  (heq:K.gM x=K.gM y):x=y:=by
 classical
 have hAI:=K.affineIndependent t ht
 have alA:∑ v:↥t,x v.1=1:=by
  rw [alb t (fun v=>x v),←K.l6 hx]
  exact pF
 have aju:∑ v:↥t,y v.1=1:=by
  rw [alb t (fun v=>y v),←K.l6 hy]
  exact uv
 have aqu:Finset.univ.affineCombination ℝ (fun v:↥t=>K.position v)
   (fun v:↥t=>x v.1)=K.gM x:=by
  rw [Finset.univ.affineCombination_eq_linear_combination _ _ alA,
   K.h5 hx,←alb t (fun v=>x v • K.position v)]
 have aqv:Finset.univ.affineCombination ℝ (fun v:↥t=>K.position v)
   (fun v:↥t=>y v.1)=K.gM y:=by
  rw [Finset.univ.affineCombination_eq_linear_combination _ _ aju,
   K.h5 hy,←alb t (fun v=>y v • K.position v)]
 have atT:=hAI.indicator_eq_of_affineCombination_eq Finset.univ Finset.univ _ _ alA aju
  (by rw [aqu,aqv,heq])
 funext v
 by_cases hv:v∈t
 ·have:=congrFun atT ⟨v,hv⟩
  simpa using this
 ·rw [hx v hv,hy v hv]
end bT
def bT.bW (K:bT) (om:K.acW) :
  bC K.Vertex K.cells≃ₜK.support:=by
 classical
 have jY:∀ x:bC K.Vertex K.cells,K.gM x.1∈K.support:=by
  rintro ⟨x,⟨h0,h1⟩,t,ht,yN⟩
  exact Set.mem_biUnion (K.cW ht)
   (K.nk yN h0 h1)
 let φ:bC K.Vertex K.cells→K.support:=
  fun x=>⟨K.gM x.1,jY x⟩
 have alB:Continuous φ:=
  af3 (K.aeF.comp continuous_subtype_val) _
 have hinj:Function.Injective φ:=by
  rintro ⟨x,⟨hx0,pF⟩,t,ht,aaY⟩ ⟨y,⟨hy0,uv⟩,u,hu,amH⟩ atU
  have heval:K.gM x=K.gM y:=congrArg Subtype.val atU
  have hpx:=K.nk aaY hx0 pF
  have hpy:=K.nk amH hy0 uv
  have asy:K.gM x∈K.eL (t∩u):=by
   have hfi:=K.sY t (K.cW ht) u
    (K.cW hu)
   have:K.gM x ∈
     convexHull ℝ (K.position '' t)∩convexHull ℝ (K.position '' u):=
    ⟨hpx,by rw [heval]; exact hpy⟩
   rw [hfi] at this
   exact this
  obtain ⟨z,amI,hz0,hz1,amJ⟩:=K.jH asy
  have hzt:∀ v∉t,z v=0:=fun v hv=>
   amI v fun jY=>hv (Finset.mem_of_mem_inter_left jY)
  have hzu:∀ v∉u,z v=0:=fun v hv=>
   amI v fun jY=>hv (Finset.mem_of_mem_inter_right jY)
  have hxz:x=z:=K.nH (K.cW ht)
   aaY hzt pF hz1 (by rw [amJ])
  have hyz:y=z:=K.nH (K.cW hu)
   amH hzu uv hz1 (by rw [amJ,←heval])
  exact aa5 (hxz.trans hyz.symm)
 have asz:Function.Surjective φ:=by
  rintro ⟨p,hp⟩
  rw [bT.support,Set.mem_iUnion₂] at hp
  obtain ⟨σ,hσ,hpσ⟩:=hp
  obtain ⟨t,ht,hσt,aqx⟩:=om σ hσ
  have yQ:p∈K.eL t:=by
   rw [bT.eL] at hpσ ⊢
   exact convexHull_mono (arI (Finset.coe_subset.mpr hσt)) hpσ
  have apb:t∈K.cells:=aba.mpr ⟨ht,aqx⟩
  obtain ⟨x,aaY,hx0,pF,ajv⟩:=K.jH yQ
  exact ⟨⟨x,⟨hx0,pF⟩,t,apb,aaY⟩,aa5 ajv⟩
 exact Continuous.homeoOfEquivCompactToT2
  (f:=Equiv.ofBijective φ ⟨hinj,asz⟩) alB
@[simp] theorem bT.yR (K:bT)
  (om:K.acW) (x:bC K.Vertex K.cells) :
  ((K.bW om) x).1=K.gM x.1:=rfl
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
structure a7 where
 Vertex:Type
 [d1:Fintype Vertex]
 [dv:DecidableEq Vertex]
 faces:Finset (Finset Vertex)
 f0:∀ t∈faces,t.card=3
instance a7.pD (T:a7):Fintype T.Vertex:=T.d1
instance a7.j5 (T:a7):DecidableEq T.Vertex:=T.dv
namespace a7
variable (K:a7)
abbrev bc:Type:=bC K.Vertex K.faces
def lH (t:Finset K.Vertex):Set (K.Vertex→ℝ):={x | x∈stdSimplex ℝ K.Vertex∧∀ v∉t,x v=0}
def b4 (t:Finset K.Vertex):Set K.bc:={x | ∀ v∉t,x.1 v=0}
lemma abE (t:Finset K.Vertex) :
  K.b4 t=Subtype.val ⁻¹' K.lH t:=by
 ext x;simp only [b4,lH,atA,avM];constructor
 ·exact fun hx=>⟨x.2.1,hx⟩
 ·exact fun hx=>hx.2
lemma r7 (t:Finset K.Vertex):IsClosed (K.b4 t):=by
 rw [K.abE t]
 have acY:IsClosed (K.lH t):=by
  have agS:K.lH t =
    stdSimplex ℝ K.Vertex∩⋂ v∈{v:K.Vertex | v∉t},
     {x:K.Vertex→ℝ | x v=0}:=by ext x;simp [lH]
  rw [agS]
  exact (isClosed_stdSimplex ℝ K.Vertex).inter
   (isClosed_biInter fun v _=>isClosed_eq (continuous_apply v) continuous_const)
 exact acY.preimage continuous_subtype_val
lemma uw :
  (Set.univ:Set K.bc)=⋃ t:{t // t∈K.faces},K.b4 t.1:=by
 apply ase
 ·intro x _;rcases x.2.2 with ⟨t,ht,hxt⟩;exact ak6.mpr ⟨⟨t,ht⟩,hxt⟩
 ·exact Set.subset_univ _
def eI (p:Finset K.Vertex→Prop) [DecidablePred p]:a7 where
 Vertex:=K.Vertex
 faces:=K.faces.filter p
 f0:=by intro t ht;exact K.f0 t (aba.mp ht).1
@[simp] theorem ams (p:Finset K.Vertex→Prop) [DecidablePred p] :
  (K.eI p).faces=K.faces.filter p:=rfl
def jI (p:Finset K.Vertex→Prop) [DecidablePred p] :(K.eI p).bc→K.bc:=
 fun x=>⟨x.1,x.2.1,by
  rcases x.2.2 with ⟨t,ht,hxt⟩;exact ⟨t,awr _ _ ht,hxt⟩⟩
@[simp] theorem aiI (p:Finset K.Vertex→Prop) [DecidablePred p]
  (x:(K.eI p).bc) :
  (K.jI p x).1=x.1:=rfl
lemma tP (p:Finset K.Vertex→Prop) [DecidablePred p] :
  _root_.Topology.IsEmbedding (K.jI p):=by
 refine ⟨⟨?_⟩,?_⟩
 ·exact (induced_compose (f:=K.jI p) (g:=Subtype.val)).symm
 ·intro x y cb;exact aa5 (congrArg (fun z:K.bc=>z.1) cb)
def edges:Finset (Finset K.Vertex):=K.faces.biUnion fun t=>t.powersetCard 2
lemma jr {e:Finset K.Vertex} (he:e∈K.edges):e.card=2:=by rcases aoA.mp he with ⟨t,ht,het⟩;exact (ac7.mp het).2
abbrev Edge:Type:={e:Finset K.Vertex // e∈K.edges}
abbrev Face:Type:={t:Finset K.Vertex // t∈K.faces}
def b8 (t:K.Face):Fin 3 ≃ t.1:=
 Fintype.equivOfCardEq (by
  rw [atB,atC,K.f0 t.1 t.2])
def cZ (t:K.Face) (i:ZMod 3):K.Vertex:=(K.b8 t ((ZMod.finEquiv 3).symm i)).1
lemma lh (t:K.Face) (i:ZMod 3):K.cZ t i∈t.1:=(K.b8 t ((ZMod.finEquiv 3).symm i)).2
lemma mK (t:K.Face):Function.Injective (K.cZ t):=by intro i j hij;apply (ZMod.finEquiv 3).symm.injective;apply (K.b8 t).injective;exact aa5 hij
lemma lI (t:K.Face) (i:ZMod 3) :
  K.cZ t i≠K.cZ t (i+1):=by
 intro h;have hi:i=i+1:=K.mK t h
 have agf:(0:ZMod 3)=1:=by
  calc
   0=i - i:=by abel
   _=(i+1) - i:=congrArg (fun z=>z - i) hi
   _=1:=by abel
 exact (by decide:(0:ZMod 3)≠1) agf
def gb (t:K.Face) (i:ZMod 3):K.Edge:=by
 refine ⟨{K.cZ t i,K.cZ t (i+1)},?_⟩;rw [edges];apply aoA.mpr;refine ⟨t.1,t.2,ac7.mpr ⟨?_,?_⟩⟩
 ·intro v hv;simp only [ajp,ahf] at hv;rcases hv with rfl | rfl
  ·exact K.lh t i
  ·exact K.lh t (i+1)
 ·simp [K.lI t i]
@[simp] theorem pG (t:K.Face) (i:ZMod 3) :
  (K.gb t i).1={K.cZ t i,K.cZ t (i+1)}:=rfl
lemma aaZ (t:K.Face) (i:ZMod 3) :
  K.gb t i≠K.gb t (i+1):=by
 intro h
 have qt:=congrArg (fun e:K.Edge=>e.1) h
 have jY:K.cZ t i∈(K.gb t (i+1)).1:=by
  rw [←qt]
  simp
 simp only [pG,ajp,ahf] at jY
 rcases jY with hi | hi
 ·exact K.lI t i hi
 ·have hz:i=i+2:=K.mK t (by
    simpa only [one_add_one_eq_two,add_assoc] using hi)
  have ajr:(0:ZMod 3)=2:=by
   calc
    0=i - i:=by abel
    _=(i+2) - i:=congrArg (fun z=>z - i) hz
    _=2:=by abel
  exact (by decide:(0:ZMod 3)≠2) ajr
abbrev hK:Type:={v:K.Vertex // ∃ t∈K.faces,v∈t}
def u3 (v:K.hK):Finset K.Vertex:=Classical.choose v.2
lemma adI (v:K.hK):K.u3 v∈K.faces:=(aev v.2).1
lemma acZ (v:K.hK):v.1∈K.u3 v:=(aev v.2).2
def c6 (v:K.hK):K.bc:=
 ⟨Pi.single v.1 1,single_mem_stdSimplex ℝ v.1,by
  refine ⟨K.u3 v,K.adI v,?_⟩
  intro w hw
  have z7:w≠v.1:=by
   intro h
   subst w
   exact hw (K.acZ v)
  simp [z7]⟩
lemma dr (v:K.hK) (s:Finset K.Vertex) :
  K.c6 v∈K.b4 s↔v.1∈s:=by
 constructor
 ·intro hv
  by_contra hvs
  have:=hv v.1 hvs
  simp [c6] at this
 ·intro hvs w hw
  have z7:w≠v.1:=by
   intro h
   subst w
   exact hw hvs
  simp [c6,z7]
def yS (e:K.Edge):K.Vertex:=(ajK.mp (K.jr e.2)).choose
def wm (e:K.Edge):K.Vertex:=(ajK.mp (K.jr e.2)).choose_spec.choose
lemma nT (e:K.Edge):K.yS e≠K.wm e:=(ajK.mp (K.jr e.2)).choose_spec.choose_spec.1
lemma ky (e:K.Edge):e.1={K.yS e,K.wm e}:=(ajK.mp (K.jr e.2)).choose_spec.choose_spec.2
lemma aer (e:K.Edge):K.yS e∈e.1:=by rw [K.ky e];simp
lemma ac0 (e:K.Edge):K.wm e∈e.1:=by rw [K.ky e];simp
lemma nU (t:K.Face) (i:ZMod 3) :(K.yS (K.gb t i)=K.cZ t i ∧ K.wm (K.gb t i)=K.cZ t (i+1)) ∨ (K.yS (K.gb t i)=K.cZ t (i+1) ∧
    K.wm (K.gb t i)=K.cZ t i):=by
 have oh:=K.aer (K.gb t i);have n8:=K.ac0 (K.gb t i);rw [K.pG t i] at oh n8;simp only [ajp,ahf] at oh n8;rcases oh with oh | oh<;>rcases n8 with n8 | n8
 ·exact (K.nT (K.gb t i) (oh.trans n8.symm)).elim
 ·exact Or.inl ⟨oh,n8⟩
 ·exact Or.inr ⟨oh,n8⟩
 ·exact (K.nT (K.gb t i) (oh.trans n8.symm)).elim
lemma pw (s t:Finset K.Vertex) :
  K.b4 s∩K.b4 t=K.b4 (s∩t):=by
 ext x;constructor
 ·rintro ⟨hs,ht⟩ v hv;simp only [aoK,not_and_or] at hv;exact hv.elim (hs v) (ht v)
 ·intro z5;constructor
  ·intro v hv;exact z5 v (by simp [hv])
  ·intro v hv;exact z5 v (by simp [hv])
lemma afM:K.b4 ∅=∅:=by
 ext x
 simp only [Set.mem_empty_iff_false,iff_false]
 intro hx
 have hsum:=x.2.1.2
 have hzero:∀ v,x.1 v=0:=by
  intro v
  exact hx v (avs v)
 simp_rw [hzero] at hsum
 norm_num at hsum
lemma pd (v:K.hK) (x:K.bc) (hx:x∈K.b4 ({v.1}:Finset K.Vertex)) :
  x=K.c6 v:=by
 have hxv:x.1 v.1=1:=by
  have hsum:=x.2.1.2;rw [Finset.sum_eq_single v.1] at hsum
  ·exact hsum
  ·intro w _ z7;exact hx w (by simp [z7])
  ·intro hv;exact False.elim (hv (ajL v.1))
 apply aa5;funext w;by_cases z7:w=v.1
 ·subst w;simp [c6,hxv]
 ·simp [c6,z7,hx w (by simp [z7])]
lemma eM (t:K.Face) {s:Finset K.Vertex} (z5:s⊆t.1) (rz:s.card≤1) {x:K.bc} (hx:x∈K.b4 s) :
  ∃ v:K.hK,x=K.c6 v:=by
 have alC:s.Nonempty:=by
  rw [avt]
  intro hs
  subst s
  rw [K.afM] at hx
  exact hx
 have aqz:s.card=1:=by
  have:=Finset.card_pos.mpr alC
  omega
 obtain ⟨v,rfl⟩:=Finset.card_eq_one.mp aqz
 have hvt:v∈t.1:=z5 (by simp)
 let alD:K.hK:=⟨v,t.1,t.2,hvt⟩
 exact ⟨alD,K.pd alD x (by
  simpa [alD] using hx)⟩
def agg {E:Type*} [AddCommGroup E] [Module ℝ E] (f:K.bc→E) (t:Finset K.Vertex):Prop:=
 ∃ a:(K.Vertex→ℝ) →ᵃ[ℝ] E,
  ∀ x:K.bc,x∈K.b4 t→f x=a x.1
structure Subdivision where
 refined:a7
 homeo:refined.bc≃ₜK.bc
 aqA:∀ t∈refined.faces,
  ∃ a:(refined.Vertex→ℝ) →ᵃ[ℝ] (K.Vertex→ℝ),
   ∀ x:refined.bc,x∈refined.b4 t→(homeo x).1=a x.1
 asm:∀ t∈refined.faces,
  ∃ u∈K.faces,∀ x:refined.bc,
   x∈refined.b4 t→homeo x∈K.b4 u
namespace Subdivision
end Subdivision
def aim {E:Type*} [AddCommGroup E] [Module ℝ E] (f:K.bc→E):Prop:=
 ∃ R:K.Subdivision,
  ∀ t∈R.refined.faces,R.refined.agg (f∘R.homeo) t
namespace apc
end apc
structure ae4 (L:a7) where
 toHomeomorph:K.bc≃ₜL.bc
 au4:K.aim (fun x=>(toHomeomorph x).1)
 atV:L.aim (fun x=>(toHomeomorph.symm x).1)
namespace ae4
end ae4
end a7
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
namespace a7
variable (K:a7)
@[simp] theorem aoC (i:ZMod 3):3+i=i:=(by decide:∀ i:ZMod 3,3+i=i) i
@[simp] theorem aoD (i:ZMod 3):i+3=i:=(by decide:∀ i:ZMod 3,i+3=i) i
@[simp] theorem aqe (i:ZMod 3):1+i=i+1:=by abel
@[simp] theorem aqf (i:ZMod 3):2+i=i+2:=by abel
@[simp] theorem ac1 (i:ZMod 3):i+2+1=i:=(by decide:∀ i:ZMod 3,i+2+1=i) i
@[simp] theorem akX (i:ZMod 3):i+1+1=i+2:=by ring
@[simp] theorem akY (i:ZMod 3):i+1+2=i:=(by decide:∀ i:ZMod 3,i+1+2=i) i
@[simp] theorem akZ (i:ZMod 3):i+2+2=i+1:=(by decide:∀ i:ZMod 3,i+2+2=i+1) i
lemma aeG (t:K.Face) (i:ZMod 3) :
  K.gb t i≠K.gb t (i+2):=by
 intro h;apply K.aaZ t (i+2);have aqB:i+2+1=i:=(by decide:∀ i:ZMod 3,i+2+1=i) i
 rw [aqB];exact h.symm
lemma ae5 (t:K.Face):Function.Injective (K.gb t):=by
 intro i j hij;by_contra fu
 have ae6:j=i+1∨j=i+2:=by
  rcases (by decide:∀ i j:ZMod 3,j=i∨j=i+1∨j=i+2) i j with
   h | h | h
  ·exact (fu h.symm).elim
  ·exact Or.inl h
  ·exact Or.inr h
 rcases ae6 with rfl | rfl
 ·exact K.aaZ t i hij
 ·exact K.aeG t i hij
lemma qd (t:K.Face) {v:K.Vertex} (hv:v∈t.1) :
  ∃ i:ZMod 3,K.cZ t i=v:=by let j:Fin 3:=(K.b8 t).symm ⟨v,hv⟩;let i:ZMod 3:=ZMod.finEquiv 3 j;refine ⟨i,?_⟩;simp [cZ,i,j]
lemma lj (t:K.Face) (e:K.Edge) (het:e.1⊆t.1) :
  ∃ i:ZMod 3,K.gb t i=e:=by
 obtain ⟨i,hi⟩:=K.qd t (het (K.aer e));obtain ⟨j,hj⟩:=K.qd t (het (K.ac0 e));have hij:i≠j:=by intro h;apply K.nT e;rw [←hi,←hj,h]
 rcases (by decide:∀ i j:ZMod 3,j=i∨j=i+1∨j=i+2) i j with
  h | h | h
 ·exact (hij h.symm).elim
 ·subst j;refine ⟨i,?_⟩;apply aa5;rw [K.pG,K.ky,hi,hj]
 ·subst j;refine ⟨i+2,?_⟩;apply aa5;rw [K.pG,K.ky];simp only [ac1];rw [hi,hj];ext v;simp [or_comm]
lemma adJ (t:K.Face) (i:ZMod 3) :
  (K.gb t i).1⊆t.1:=by
 intro v hv;simp only [K.pG,ajp,ahf] at hv;rcases hv with rfl | rfl
 ·exact K.lh t i
 ·exact K.lh t (i+1)
end a7
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
structure dL (S:Type*) [TopologicalSpace S] where
 Vertex:Type
 [d1:Fintype Vertex]
 [dv:DecidableEq Vertex]
 faces:Finset (Finset Vertex)
 f0:∀ t∈faces,t.card=3
 embed:bC Vertex faces→S
 isEmbedding:_root_.Topology.IsEmbedding embed
instance dL.pD {S:Type*} [TopologicalSpace S] (T:dL S):Fintype T.Vertex:=T.d1
instance dL.j5 {S:Type*} [TopologicalSpace S] (T:dL S):DecidableEq T.Vertex:=T.dv
namespace dL
variable {S:Type*} [TopologicalSpace S] (T:dL S)
def aA:a7 where
 Vertex:=T.Vertex
 faces:=T.faces
 f0:=T.f0
@[simp] theorem z8:T.aA.faces=T.faces:=rfl
def support:Set S:=Set.range T.embed
lemma js:IsCompact T.support:=isCompact_range T.isEmbedding.continuous
def eI (p:Finset T.Vertex→Prop) [hp:DecidablePred p]:dL S where
 Vertex:=T.Vertex
 faces:=T.faces.filter p
 f0:=by intro t ht;exact T.f0 t (awr _ _ ht)
 embed:=T.embed∘@a7.jI T.aA p hp
 isEmbedding:=T.isEmbedding.comp
  (@a7.tP T.aA p hp)
lemma iJ (p:Finset T.Vertex→Prop) [hp:DecidablePred p] :(T.eI p).support =
   T.embed '' {x:T.aA.bc |
    ∃ t∈T.faces,p t∧x∈T.aA.b4 t}:=by
 ext y;constructor
 ·rintro ⟨z,rfl⟩;let x:T.aA.bc:=@a7.jI T.aA p hp z;refine ⟨x,?_,rfl⟩;rcases z.2.2 with ⟨t,ht,hzt⟩;exact ⟨t,(@aba _ p hp _ _).mp ht |>.1,(@aba _ p hp _ _).mp ht |>.2,hzt⟩
 ·rintro ⟨x,⟨t,ht,yQ,hxt⟩,rfl⟩;let z:(@a7.eI T.aA p hp).bc:=⟨x.1,x.2.1,⟨t,(@aba _ p hp _ _).mpr ⟨ht,yQ⟩,hxt⟩⟩;exact ⟨z,rfl⟩
end dL
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
def gN {V:Type*} [DecidableEq V] (t:Finset V) (x:stdSimplex ℝ {v // v∈t}):V→ℝ:=fun v↦if hv:v∈t then x ⟨v,hv⟩ else 0
@[simp] theorem pH {V:Type*} [DecidableEq V]
  (t:Finset V) (x:stdSimplex ℝ {v // v∈t}) {v:V} (hv:v∈t) :
  gN t x v=x ⟨v,hv⟩:=by simp [gN,hv]
@[simp] theorem nO {V:Type*} [DecidableEq V]
  (t:Finset V) (x:stdSimplex ℝ {v // v∈t}) {v:V} (hv:v∉t) :
  gN t x v=0:=by simp [gN,hv]
end aV
namespace bG
variable {A B:Type*} [DecidableEq A] [DecidableEq B]
end bG
namespace aV
structure dS (S:Type*) [TopologicalSpace S] where
 Vertex:Type
 [dv:DecidableEq Vertex]
 Face:Type
 [agU:DecidableEq Face]
 d8:Face→Finset Vertex
 mA:∀ f,(d8 f).card=3
 acu:∀ v,∃ f,v∈d8 f
 q9:∀ f,stdSimplex ℝ {v // v∈d8 f}→S
 yT:∀ f,Continuous (q9 f)
 ac2:∀ {f g} {x y},
  q9 f x=q9 g y ↔
   gN (d8 f) x =
    gN (d8 g) y
 locallyFinite:LocallyFinite fun f↦Set.range (q9 f)
instance dS.j5 {S:Type*} [TopologicalSpace S] (T:dS S):DecidableEq T.Vertex:=T.dv
instance dS.anJ {S:Type*} [TopologicalSpace S] (T:dS S):DecidableEq T.Face:=T.agU
namespace dS
variable {S:Type*} [TopologicalSpace S] (K:dS S)
def b4 (f:K.Face):Set S:=Set.range (K.q9 f)
def support:Set S:=⋃ f,K.b4 f
lemma adK (f:K.Face):(K.b4 f).Nonempty:=by
 have fu:(K.d8 f).Nonempty:=by
  rw [avt]
  intro h
  have:=K.mA f
  rw [h] at this
  simp at this
 let v:{v // v∈K.d8 f}:=⟨fu.choose,fu.choose_spec⟩
 exact ⟨K.q9 f (stdSimplex.vertex v),aq8 _⟩
def b8 (f:K.Face):Fin 3 ≃ {v // v∈K.d8 f}:=
 Fintype.equivOfCardEq (by
  rw [atB,atC,K.mA f])
def cZ (f:K.Face) (i:ZMod 3):K.Vertex:=(K.b8 f ((ZMod.finEquiv 3).symm i)).1
lemma lh (f:K.Face) (i:ZMod 3) :K.cZ f i∈K.d8 f:=(K.b8 f ((ZMod.finEquiv 3).symm i)).2
lemma mK (f:K.Face):Function.Injective (K.cZ f):=by intro i j hij;apply (ZMod.finEquiv 3).symm.injective;apply (K.b8 f).injective;exact aa5 hij
lemma lI (f:K.Face) (i:ZMod 3) :
  K.cZ f i≠K.cZ f (i+1):=by
 intro h;have hi:i=i+1:=K.mK f h
 have agf:(0:ZMod 3)=1:=by
  calc
   0=i - i:=by abel
   _=(i+1) - i:=congrArg (fun z↦z - i) hi
   _=1:=by abel
 exact (by decide:(0:ZMod 3)≠1) agf
def aqC (e:Finset K.Vertex):Prop:=e.card=2∧∃ f:K.Face,e⊆K.d8 f
abbrev Edge:={e:Finset K.Vertex // K.aqC e}
def gb (f:K.Face) (i:ZMod 3):K.Edge:=by
 refine ⟨{K.cZ f i,K.cZ f (i+1)},?_⟩;refine ⟨?_,f,?_⟩
 ·simp [K.lI f i]
 ·intro v hv;simp only [ajp,ahf] at hv;rcases hv with rfl | rfl
  ·exact K.lh f i
  ·exact K.lh f (i+1)
@[simp] theorem pG (f:K.Face) (i:ZMod 3) :
  (K.gb f i).1={K.cZ f i,K.cZ f (i+1)}:=rfl
def q8 [CompactSpace S]:Fintype K.Face:=K.locallyFinite.fintypeOfCompact K.adK
lemma aiJ [Finite K.Face]:Finite K.Vertex:=by
 apply Finite.of_finite_univ
 have agS:(Set.univ:Set K.Vertex)=⋃ f:K.Face,(K.d8 f:Set K.Vertex):=by
  ext v
  simp only [arJ,ak6,Finset.mem_coe,true_iff]
  exact K.acu v
 rw [agS]
 exact Set.finite_iUnion fun f↦(K.d8 f).finite_toSet
def d1 [CompactSpace S]:Fintype K.Vertex:=by letI:Fintype K.Face:=K.q8;letI:Finite K.Vertex:=K.aiJ;exact Fintype.ofFinite K.Vertex
def agh [CompactSpace S] : a7 := by
  letI : Fintype K.Face := K.q8;letI : Fintype K.Vertex := K.d1
  exact
    { Vertex := K.Vertex
      faces := Finset.univ.image K.d8
      f0 := by intro t ht;obtain ⟨f, -, rfl⟩ := aqJ.mp ht;exact K.mA f }
@[simp] theorem akD [CompactSpace S] :
    K.agh.faces=by
      letI : Fintype K.Face := K.q8;exact Finset.univ.image K.d8 := rfl
def ain [Finite K.Face] :
  dS K.support where
 Vertex:=K.Vertex
 Face:=K.Face
 d8:=K.d8
 mA:=K.mA
 acu:=K.acu
 q9:=fun f x=>⟨K.q9 f x,
  ak6.mpr ⟨f,aq8 x⟩⟩
 yT:=fun f=>by
  apply af3;exact K.yT f
 ac2:=by intro f g x y;rw [Subtype.ext_iff];exact K.ac2
 locallyFinite:=locallyFinite_of_finite _
@[simp] theorem akE [Finite K.Face] (f:K.Face) :
  K.ain.d8 f=K.d8 f:=rfl
@[simp] theorem ak0 [Finite K.Face] (f:K.Face)
  (x:stdSimplex ℝ {v // v∈K.d8 f}) :
  (K.ain.q9 f x).1=K.q9 f x:=rfl
end dS
namespace a7
variable (K:a7)
def ab6 (t:K.Face)
  (x:stdSimplex ℝ {v // v∈t.1}):K.bc:=by
 let x0:stdSimplex ℝ K.Vertex:=stdSimplex.map Subtype.val x
 have ae7:∀ v∉t.1,x0 v=0:=by
  intro v hv;simp only [x0,avy,aqw]
  have ae8 :
    Finset.univ.filter (fun w:{w // w∈t.1}↦w.1=v)=∅:=by ext w;simp only [aba,ajL,true_and,avs,iff_false];exact fun hw↦hv (hw▸w.2)
  rw [ae8];simp
 exact ⟨x0,x0.2,⟨t.1,t.2,ae7⟩⟩
lemma xQ (t:K.Face) (x:stdSimplex ℝ {v // v∈t.1}) :
  (K.ab6 t x).1=gN t.1 x:=by
 funext v;by_cases hv:v∈t.1
 ·let w:{w // w∈t.1}:=⟨v,hv⟩;change (stdSimplex.map Subtype.val x:K.Vertex→ℝ) v=_;rw [pH t.1 x hv];simp only [avy,aqw]
  have apd :
    Finset.univ.filter (fun q:{q // q∈t.1}↦q.1=v)={w}:=by
   ext q;simp only [aba,ajL,true_and,ahf];constructor
   ·exact fun h↦aa5 h
   ·exact fun h↦congrArg Subtype.val h
  rw [apd];simp [w]
 ·change (stdSimplex.map Subtype.val x:K.Vertex→ℝ) v=_;rw [nO t.1 x hv];simp only [avy,aqw]
  have ae8 :
    Finset.univ.filter (fun w:{w // w∈t.1}↦w.1=v)=∅:=by ext w;simp only [aba,ajL,true_and,avs,iff_false];exact fun hw↦hv (hw▸w.2)
  rw [ae8];simp
end a7
end aV
end ai
end Topology
end aL
end
noncomputable section
open scoped BigOperators
namespace aL
namespace Topology
namespace ai
namespace aV
namespace a7
variable (K:a7)
def z9 (t:K.Face) :
  stdSimplex ℝ {v // v∈t.1}:=by
 let x:{v // v∈t.1}→ℝ:=fun _↦1 / 3
 refine ⟨x,?_,?_⟩
 ·intro v;dsimp only [x];norm_num
 ·change ∑ _:{v // v∈t.1},(1 / 3:ℝ)=1;rw [Finset.sum_const,Finset.card_univ,atC,K.f0 t.1 t.2];norm_num
@[simp] theorem akv (t:K.Face) (v:{v // v∈t.1}) :
  K.z9 t v=1 / 3:=rfl
def lz (t:K.Face):K.bc:=K.ab6 t (K.z9 t)
lemma mm (t:K.Face) :
  K.lz t∈K.b4 t.1:=by intro v hv;rw [lz,K.xQ,nO t.1 _ hv]
lemma ac3 (t:K.Face) {v:K.Vertex} (hv:v∈t.1) :
  (K.lz t).1 v=1 / 3:=by rw [lz,K.xQ,pH t.1 _ hv];rfl
lemma rD (t:K.Face) (v:K.hK) :
  K.lz t≠K.c6 v:=by
 intro h;have r8:=congrArg (fun x:K.bc↦x.1 v.1) h
 by_cases hvt:v.1∈t.1
 ·rw [K.ac3 t hvt] at r8;norm_num [c6] at r8
 ·have hzero:(K.lz t).1 v.1=0:=K.mm t v.1 hvt;rw [hzero] at r8;norm_num [c6] at r8
def sZ (x:K.bc):K.Face:=⟨Classical.choose x.2.2,(aev x.2.2).1⟩
lemma wq (x:K.bc) :x∈K.b4 (K.sZ x).1:=(aev x.2.2).2
end a7
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
namespace cq
variable (M:cq)
end cq
namespace cq
variable (M:cq)
end cq
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
def l7 (p:Fin 3→aU) (hp:AffineIndependent ℝ p) :
  AffineBasis (Fin 3) ℝ aU where
 toFun:=p
 ind':=hp
 tot':=(hp.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by
  simp [aU])
namespace ahJ
variable (f:aU →ᵃ[ℝ] ℝ) (p q:aU)
end ahJ
namespace cq
variable (M:cq) (f:aU →ᵃ[ℝ] ℝ)
abbrev Triangle:={t:Finset M.Vertex // t∈M.og}
def h6 (t:M.Triangle):t.1 ≃ Fin 3:=
 Fintype.equivFinOfCardEq (by
  rw [atC,M.zD t.1 t.2])
def cX (t:M.Triangle):Fin 3→M.Vertex:=fun i=>((M.h6 t).symm i).1
lemma ij (t:M.Triangle) :
  AffineIndependent ℝ (M.position∘M.cX t):=by
 let e:Fin 3 ≃ t.1:=(M.h6 t).symm;have h:=(affineIndependent_equiv e).mpr (M.hZ t.1 t.2)
 have heq:((fun v:t.1=>M.position v)∘e) =
   M.position∘M.cX t:=by rfl
 rw [←heq];exact h
structure akF (t:M.Triangle) where
 perm:Equiv.Perm (Fin 3)
 positive:0 < f (M.position (M.cX t (perm 0)))
 aqD:f (M.position (M.cX t (perm 1))) < 0
 aqE:f (M.position (M.cX t (perm 2))) < 0
structure akG (t:M.Triangle) where
 perm:Equiv.Perm (Fin 3)
 negative:f (M.position (M.cX t (perm 0))) < 0
 aqF:0 < f (M.position (M.cX t (perm 1)))
 aqG:0 < f (M.position (M.cX t (perm 2)))
structure alE (t:M.Triangle) where
 perm:Equiv.Perm (Fin 3)
 positive:0 < f (M.position (M.cX t (perm 0)))
 negative:f (M.position (M.cX t (perm 1))) < 0
 zero:f (M.position (M.cX t (perm 2)))=0
structure alF (t:M.Triangle) where
 perm:Equiv.Perm (Fin 3)
 negative:f (M.position (M.cX t (perm 0))) < 0
 positive:0 < f (M.position (M.cX t (perm 1)))
 zero:f (M.position (M.cX t (perm 2)))=0
end cq
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
namespace cq
variable (M:cq)
end cq
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
namespace cq
variable (M:cq)
end cq
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
open Filter
open scoped Pointwise Topology
lemma wk.afN {C:Set aU} (hC:wk C) :
  (interior C).Infinite:=by
 obtain ⟨p,hp,rfl⟩:=hC
 have asA:affineSpan ℝ (Set.range p)=⊤:=
  (hp.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp [aU])
 have fu:(interior (convexHull ℝ (Set.range p))).Nonempty:=
  interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr asA
 obtain ⟨c,hc⟩:=fu
 have atW:p 0≠p 1:=hp.injective.ne (by decide)
 let q:=if p 0=c then p 1 else p 0
 have hqc:q≠c:=by
  dsimp [q]
  split_ifs with h
  ·intro h1
   exact atW (h.trans h1.symm)
  ·exact h
 have hqC:q∈convexHull ℝ (Set.range p):=by
  apply subset_convexHull ℝ
  dsimp [q]
  split_ifs<;>exact aq8 _
 let m:=midpoint ℝ c q
 have aqH:m∈openSegment ℝ c q:=midpoint_mem_openSegment c q
 have hm:m∈interior (convexHull ℝ (Set.range p)):=
  (convex_convexHull ℝ (Set.range p)).openSegment_interior_self_subset_interior hc hqC aqH
 have hmc:m≠c:=by
  intro h
  have ht:(2:ℝ)⁻¹=0:=by
   apply AffineMap.lineMap_injective ℝ hqc.symm
   simpa [m,midpoint] using h
  norm_num at ht
 exact (convex_convexHull ℝ (Set.range p)).interior.isPreconnected.infinite_of_nontrivial
  ⟨c,hc,m,hm,fun h=>hmc h.symm⟩
lemma wk.convex {C:Set aU} (hC:wk C):Convex ℝ C:=by obtain ⟨p,-,rfl⟩:=hC;exact convex_convexHull ℝ (Set.range p)
namespace bT
variable (K:bT)
abbrev ajw:={v:K.Vertex // K.position v∈K.support}
instance amt:Fintype K.ajw:=Fintype.ofFinite _
abbrev hK:={v:K.Vertex // ∃ s∈K.fv,v∈s}
instance anB:Fintype K.hK:=Fintype.ofFinite _
end bT
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
open scoped Pointwise unitInterval
abbrev j6:=Metric.closedBall (0:ℂ) 1
def eN (z:Circle):j6:=
 ⟨z,by
  rw [acg,dist_zero_right];rw [akd]⟩
@[simp] theorem aiK (z:Circle) :
  (eN z:ℂ)=z:=rfl
lemma ux:Continuous eN:=by apply af3;exact continuous_subtype_val
lemma ya :¬ ∃ r:j6→Circle,
   Continuous r∧∀ z:Circle,r (eN z)=z:=by
 rintro ⟨r,hr,agi⟩
 letI:ContractibleSpace j6:=
  (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0,by simp⟩
 letI:LocallyPathConnectedSpace j6:=
  (convex_closedBall (0:ℂ) 1).locallyPathConnectedSpace
 let f:C(j6,Circle):=⟨r,hr⟩
 let center:j6:=⟨0,by simp⟩
 obtain ⟨e₀,he₀⟩:=Circle.exp_surjective (f center)
 obtain ⟨F,hF,-⟩:=
  aoF.existsUnique_continuousMap_lifts f center e₀ he₀
 have ape:Circle.exp∘F=f:=hF.2
 let γ:C(I,Circle):=
  ⟨fun t=>Circle.exp (2*Real.pi*(t:ℝ)),by fun_prop⟩
 let Γ:C(I,ℝ):=
  ⟨fun t=>F (eN (γ t)),
   F.continuous.comp (ux.comp γ.continuous)⟩
 let Λ:C(I,ℝ):=
  ⟨fun t=>Γ 0+2*Real.pi*(t:ℝ),by fun_prop⟩
 have ac4:Circle.exp∘Γ=γ:=by
  funext t
  change Circle.exp (F (eN (γ t)))=γ t
  rw [show Circle.exp (F (eN (γ t))) =
   f (eN (γ t)) by exact congrFun ape _]
  exact agi (γ t)
 have aqI:Circle.exp∘Λ=γ:=by
  funext t
  change Circle.exp (Γ 0+2*Real.pi*(t:ℝ)) =
   Circle.exp (2*Real.pi*(t:ℝ))
  rw [arK]
  have hΓ0:Circle.exp (Γ 0)=1:=by
   have h:=congrFun ac4 0
   simpa [γ] using h
  rw [hΓ0,one_mul]
 have hΓ0:Γ 0=Λ 0:=by simp [Λ]
 have atX:Γ=aoF.liftPath γ (Γ 0) (by
   simpa using (congrFun ac4 0).symm):=
  (aoF.eq_liftPath_iff' (by
   simpa using (congrFun ac4 0).symm)).mpr ⟨ac4,rfl⟩
 have atY:Λ=aoF.liftPath γ (Γ 0) (by
   simpa using (congrFun ac4 0).symm):=
  (aoF.eq_liftPath_iff' (by
   simpa using (congrFun ac4 0).symm)).mpr ⟨aqI,hΓ0.symm⟩
 have adL:Γ 1=Λ 1:=by rw [atX,atY]
 have asB:Γ 1=Γ 0:=by
  change F (eN (γ 1))=F (eN (γ 0))
  congr 2
  apply aa5
  simp [γ]
 rw [asB] at adL
 have awx:Γ 0=Γ 0+2*Real.pi:=by simp [Λ] at adL
 have hpi:(2:ℝ)*Real.pi≠0:=mul_ne_zero (by norm_num) ash
 apply hpi
 linarith
abbrev fD:aU ≃ₗᵢ[ℝ] ℂ:=Complex.orthonormalBasisOneI.repr.symm
def yU (z:Circle):Metric.closedBall (0:aU) 1:=
 ⟨fD.symm z,by
  rw [acg,dist_zero_right,amX,akd]⟩
def k3 (x:Metric.sphere (0:aU) 1):Circle:=
 ⟨fD x,by
  exact show fD (x:aU)∈Metric.sphere (0:ℂ) 1 from
   mem_sphere_zero_iff_norm.mpr (by
    rw [amX];exact mem_sphere_zero_iff_norm.mp x.2)⟩
@[simp] theorem mB (z:Circle) :
  k3
   ⟨(yU z:aU),by
    rw [mem_sphere_zero_iff_norm];change ‖fD.symm (z:ℂ)‖=1;rw [amX,akd]⟩=z:=by apply aa5;exact fD.apply_symm_apply z
lemma tQ:Continuous k3:=by apply af3;exact fD.continuous.comp continuous_subtype_val
def nm
  (z:j6):Metric.closedBall (0:aU) 1:=
 ⟨fD.symm z.1,by
  rw [acg,dist_zero_right,amX];simpa [dist_zero_right] using acg.mp z.2⟩
lemma pe :
  Continuous nm:=by apply af3;exact fD.symm.continuous.comp continuous_subtype_val
lemma uy :
  ¬ ∃ r:Metric.closedBall (0:aU) 1→Metric.sphere (0:aU) 1,
   Continuous r ∧
    ∀ z:Metric.sphere (0:aU) 1,
     r ⟨z.1,acg.mpr z.2.le⟩=z:=by
 rintro ⟨r,hr,agi⟩;apply ya;let r':j6→Circle:=fun z=>k3 (r (nm z))
 refine ⟨r',?_,?_⟩
 ·exact tQ.comp
   (hr.comp pe)
 ·intro z
  let zp:Metric.sphere (0:aU) 1:=
   ⟨fD.symm z,by
    rw [mem_sphere_zero_iff_norm,amX,akd]⟩
  change k3 (r ⟨zp.1,acg.mpr zp.2.le⟩)=z;rw [agi zp];exact mB z
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL.Topology.ai.lJ
open MeasureTheory Metric Set ContinuousLinearMap LinearMap Topology Polynomial
variable {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (E) in
class px:Prop where
 xR (f:(closedBall (0:E) 1)→(closedBall 0 1))
  (hf:Continuous f):∃ x,f x=x
lemma s0 {δ : ℝ} (hδ : 0 < δ) {U : Set E}
    (amM : IsCompact U) (G : E→E) (au5 : Continuous G) [Nontrivial E] :
    ∃ (P : C(E, E)), Differentiable ℝ P∧∀ y∈U, ‖P y - G y‖ < δ := by
  let basis := stdOrthonormalBasis ℝ E
  let n := Module.finrank ℝ E
  let coord (i : Fin n) : C(E, ℝ) :=
    { toFun := fun x => basis.toBasis.equivFunL x i
      continuous_toFun := by fun_prop}
  have akH (i : Fin n) : Differentiable ℝ (coord i) :=
    ((ContinuousLinearMap.proj i).comp
    (basis.toBasis.equivFunL : E →L[ℝ] (Fin n→ℝ))).differentiable
  let generator : Set C(E, ℝ) := Set.range coord
  have amN : ∀ f∈generator, Differentiable ℝ f := by
    rintro _ ⟨i, rfl⟩
    exact akH i
  let A : Subalgebra ℝ C(E, ℝ) := Algebra.adjoin ℝ generator
  have apf : ∀ f∈A, Differentiable ℝ f := by
    let D : Subalgebra ℝ C(E, ℝ) :=
      { carrier := {f | Differentiable ℝ f}
        zero_mem' := differentiable_const 0
        one_mem' := differentiable_const 1
        add_mem' := fun hf hg => hf.add hg
        mul_mem' := fun hf hg => hf.mul hg
        algebraMap_mem' := fun r => differentiable_const r }
    have aqK : A≤D := Algebra.adjoin_le amN
    exact fun f hf => aqK hf
  have asC : A.SeparatesPoints := by
    intro x y cb
    have hequiv: basis.toBasis.equivFunL x≠basis.toBasis.equivFunL y := by simpa
    obtain ⟨i, hi⟩ : ∃ i : (Fin n), basis.toBasis.equivFunL x i≠basis.toBasis.equivFunL y i := by
      contrapose! hequiv
      ext i
      exact (hequiv i)
    have aqL : coord i∈A := Algebra.subset_adjoin (aq8 i)
    exact ⟨coord i, avf (fun f↦f.1) aqL, hi⟩
  let G_i (i : Fin n) : C(E, ℝ) :=
    {toFun := fun y => basis.toBasis.equivFunL (G y) i, continuous_toFun := by fun_prop}
  let f1 := basis.toBasis.equivFunL
  have ab7 : 0 < ‖(f1.symm : ((Fin n)→ℝ) →L[ℝ] E)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h_eq => ?_
    let w : Fin n→ℝ := fun _ => 1
    have hw : w≠0 := by
      haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp Module.finrank_pos
      obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
      intro h
      have : w i=0 := congr_fun h i
      linarith
    have hw0 : (f1.symm : (Fin n→ℝ) →L[ℝ] E) w=0 := by
      rw [norm_eq_zero.1 h_eq.symm]
      rfl
    have amO : f1 (f1.symm w)=f1 0 := congrArg f1 hw0
    rw [f1.apply_symm_apply w, map_zero] at amO
    exact hw amO
  let C := ‖(f1.symm : (Fin n→ℝ) →L[ℝ] E)‖
  let ε' := δ / (2*C)
  have hε' : 0 < ε' := div_pos (hδ) (mul_pos zero_lt_two ab7)
  have approx (i : Fin n) :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    asC (G_i i) amM hε'
  choose p_i aqM using approx
  let P : C(E, E) :=
    { toFun := fun y => basis.toBasis.equivFunL.symm (fun i => (p_i i : C(E, ℝ)) y),
      continuous_toFun := by fun_prop}
  have adM : ∀ y∈U , ‖P y - G y‖ < δ := by
    intro y hy
    let v : Fin n→ℝ := fun i => (p_i i : C(E, ℝ)) y - (basis.toBasis.equivFunL (G y)) i
    have hv i : |v i| < ε' := by
      grind only [ContinuousMap.coe_mk, air, (aqM i).2 y hy]
    have apg : ‖v‖ < ε' := by rw [pi_norm_lt_iff hε']; exact fun i => hv i
    have asD : P y - G y=f1.symm v := by
      apply f1.injective
      rw [map_sub, f1.apply_symm_apply]
      ext i
      change
        (f1 (f1.symm (fun j => (p_i j : C(E, ℝ)) y)) - f1 (G y)) i =
          (fun j => (p_i j : C(E, ℝ)) y - f1 (G y) j) i
      rw [f1.apply_symm_apply]
      rfl
    rw [asD]
    calc
      ‖f1.symm v‖
      ≤ C*‖v‖ := le_opNorm (f1.symm : (Fin n→ℝ) →L[ℝ] E) v
    _ < C*ε' := mul_lt_mul_of_pos_left apg ab7
    _=δ / 2 := by
        unfold ε'
        field_simp [ne_of_gt ab7]
        exact div_self (ne_of_gt ab7)
    _ < δ := half_lt_self hδ
  have amP (i : Fin n) : Differentiable ℝ (p_i i) := apf (p_i i) (aqM i).1
  have ak3 : Differentiable ℝ P :=
    (basis.toBasis.equivFunL.symm : (Fin n→ℝ) →L[ℝ] E).differentiable.comp
    (differentiable_pi.mpr amP)
  use P
variable [px E]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma afO (f:E→E) (vA:ContinuousOn f (closedBall 0 1)) (G:C(E,E)) (asn:∀ x∈closedBall 0 1,G (f x)=x) (oo:E→E) (aa0:ContinuousOn oo (f '' closedBall 0 1)) (hbound:∀ y∈f '' closedBall 0 1,‖G y - oo y‖≤1) :
  ∃ y∈f '' closedBall 0 1,oo y=0:=by
 let adN:E→E:=fun x=>x - oo (f x)
 have ak4:Set.MapsTo adN (closedBall 0 1) (closedBall 0 1):=fun x hx=>by grind [mem_closedBall_zero_iff]
 have agj:ContinuousOn adN (closedBall 0 1):=(continuousOn_id' _).sub (aa0.comp vA (mapsTo_image f _))
 obtain ⟨x,hx⟩:=px.xR
  (Set.MapsTo.restrict adN (closedBall 0 1) (closedBall 0 1) ak4)
  (ContinuousOn.mapsToRestrict agj ak4)
 have aoE:adN (x:E)=(x:E):=congr_arg Subtype.val hx;grind
omit [FiniteDimensional ℝ E] [px E] in
lemma rO (c:E) {epsilon:ℝ} (ajx:0 < epsilon) {s:Set E} (hc:c∉s) {y:E} (hy:y∈s) :c+max (epsilon / ‖y - c‖) (1:ℝ) • (y - c) ∈
   {z∈s | ‖z - c‖ ≥ epsilon}∪sphere c epsilon:=by
 by_cases h:epsilon < ‖y - c‖
 ·have hyc:0 < ‖y - c‖:=ajx.trans h;grind [max_eq_right_of_lt,one_smul,add_sub_cancel,div_lt_one hyc]
 ·right;simp only [not_lt] at h;have aa1:c≠y:=fun hcy↦hc (hcy▸hy)
  have aH:1≤epsilon / ‖y - c‖:=(one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr aa1.symm))).mpr h;rw [max_eq_left aH];simp [norm_smul,sub_ne_zero_of_ne aa1.symm,ajx.le]
lemma xj (f:E→E)
  (vA:ContinuousOn f (closedBall 0 1)) (ajy:Set.InjOn f (closedBall 0 1))
  : f 0∈interior (f ''(closedBall 0 1)):=by
 cases subsingleton_or_nontrivial E
 ·have oq:f '' closedBall 0 1=Set.univ:=by
   ext y
   simp only [Set.mem_image,arJ,iff_true]
   exact ⟨0,by simp,am5 _ _⟩
  rw [oq,interior_univ]; exact arJ _
 let agV:=Equiv.Set.imageOfInjOn f (closedBall 0 1) ajy
 let aa2:C(f '' closedBall 0 1,(closedBall (0:E) 1)):=
 ⟨agV.symm,Continuous.continuous_symm_of_equiv_compact_to_t2 (continuous_induced_rng.mpr <|
  ContinuousOn.restrict vA)⟩
 have aa3:IsClosed (f '' closedBall 0 1):=
  ((isCompact_closedBall 0 1).image_of_continuousOn vA).isClosed
 obtain ⟨G,hG⟩:=ContinuousMap.exists_restrict_eq aa3 aa2
 have hG0:G (f 0)=(0:E):=by
  let ajz:(f '' closedBall 0 1):=⟨f 0,⟨0,by simp,rfl⟩⟩
  have:=congr($hG ajz)
  conv_lhs at this=>simp [ajz]
  have H:(⟨f 0,⟨0,by simp,rfl⟩⟩:f '' closedBall 0 1)=agV ⟨0,by simp⟩:=
   aa5 rfl
  simp [this,aa2,ajz,H]
 let G':C(E,E):=⟨fun x=>(G x:E),continuous_subtype_val.comp (aqU G)⟩
 have asE:∀ y (hy:y∈f '' closedBall 0 1),G y=aa2 ⟨y,hy⟩:=by
  grind [ContinuousMap.restrict_apply]
 have ajA:∀ x∈closedBall 0 1,G' (f x)=x:=fun x hx=>
  (congr_arg Subtype.val (asE (f x) (mem_image_of_mem f hx))).trans
  (congr_arg Subtype.val (agV.symm_apply_apply ⟨x,hx⟩))
 have ae9 (oo:E→E) (aph:ContinuousOn oo (f '' closedBall 0 1))
   (hy:∀ y∈(f '' closedBall 0 1),‖G y - oo y‖≤1) :
   ∃ y∈f '' closedBall 0 1,oo y=0:=
  afO f vA G' ajA oo aph hy
 by_contra r9
 have aet:ContinuousAt (fun x=>(G x:E)) (f 0):=Continuous.continuousAt
  (continuous_subtype_val.comp (aqU G))
 rw [continuousAt_iff] at aet
 obtain ⟨aqO,aqP,atZ⟩:=aet 0.1 (by norm_num)
 let ε:ℝ:=aqO /2
 have hε1:ε > 0:=half_pos aqP
 have asF:aqO=2*ε:=by ring
 obtain ⟨c,hc1,hc2⟩:∃ c,dist c (f 0) < ε∧c∉f '' closedBall 0 1:=by
  rw [mem_interior] at r9
  push Not at r9
  specialize r9 (ball (f 0) ε)
  simp only [isOpen_ball,mem_ball,dist_self,forall_const,imp_not_comm] at r9
  have ajB:=r9 hε1
  rw [awc] at ajB
  obtain ⟨c,hc⟩:=ajB
  exact ⟨c,⟨mem_ball.mp hc.1,(Set.mem_compl_iff (f '' closedBall 0 1) c).mp hc.2⟩⟩
 have anK (y:E) (h:‖y - c‖≤ε):‖(G y:E)‖≤0.1:=by
  rw [dist_eq_norm] at hc1
  have alG:‖y - f 0‖ < 2*ε:=by
   have asG:=norm_add_le (y - c) (c - f 0)
   simp only [sub_add_sub_cancel] at asG; linarith
  grind [dist_zero_right,dist_eq_norm]
 let qK:Set (E):={y∈f '' closedBall 0 1 | ‖y - c‖ ≥ ε}
 let aa4:Set (E):=sphere c ε
 let sigma:=qK∪aa4
 have yb:IsCompact qK:=by
  rw [isCompact_iff_isClosed_bounded]
  have aqQ:{y | ‖y - c‖ ≥ ε}ᶜ=ball c ε:=by
   ext y; simp only [Set.mem_compl_iff,atA,not_le,mem_ball_iff_norm]
  have alH:IsOpen {y | ‖y - c‖ ≥ ε}ᶜ:=aqQ▸isOpen_ball
  have akI:=IsCompact.image_of_continuousOn (isCompact_closedBall 0 1) vA
  exact ⟨(IsClosed.and aa3 ({isOpen_compl:=(alH)})),Bornology.IsBounded.subset
  (IsCompact.isBounded akI) (Set.sep_subset (f '' closedBall 0 1) fun x↦‖x - c‖ ≥ ε)⟩
 have aiL:IsCompact sigma:=IsCompact.union yb (isCompact_sphere c ε)
 let rE:(E)→(E):=fun y=>c+(max (ε / ‖y - c‖) (1:ℝ)) • (y - c)
 have api (y:E) (hy:y∈f '' closedBall 0 1):rE y∈sigma:=by
  simpa only [rE,sigma,qK,aa4] using
   rO c hε1 hc2 hy
 have anL:ContinuousOn rE (f '' closedBall 0 1):=by
  refine ContinuousOn.add continuousOn_const (ContinuousOn.smul ?_
  (ContinuousOn.sub (continuousOn_id' (f '' closedBall 0 1)) continuousOn_const))
  rw [continuousOn_iff_continuous_restrict]
  exact Continuous.max ((Continuous.div continuous_const (Continuous.norm
  (Continuous.sub continuous_subtype_val continuous_const)))
  (fun y↦by
   change ‖(y:E) - c‖≠0
   rw [norm_ne_zero_iff,sub_ne_zero]
   intro hyc
   exact hc2 (hyc▸y.property)))
   continuous_const
 have anM:∀ y∈qK,G y≠(0:(E)):=by
  intro y hy
  by_contra at0
  have agW:Set.InjOn G (f '' closedBall 0 1):=by
   intro x hx y hy h
   have aoE:G x=aa2 ⟨x,hx⟩:=by grind
   have asH:G y=aa2 ⟨y,hy⟩:=by grind
   rw [aoE,asH] at h
   exact congr_arg Subtype.val (agV.symm.injective h)
  have at1:y=f 0:=by
   have amR:f 0∈f '' closedBall 0 1:=⟨0,by simp,rfl⟩
   have heq:G y=G (f 0):=SetCoe.ext (Eq.trans at0 hG0.symm)
   exact agW hy.1 amR heq
  rw [Set.mem_sep_iff,at1] at hy
  rw [dist_eq_norm,←norm_neg,neg_sub] at hc1; linarith
 let alI:E→ℝ:=fun y=>‖(G y:E)‖
 have anN:ContinuousOn G (f '' closedBall 0 1):=(aqU G).continuousOn
 have aiM:ContinuousOn alI qK:=
  ContinuousOn.norm (continuous_subtype_val.comp_continuousOn
  (ao4 anN (Set.sep_subset (f '' closedBall 0 1) fun x↦‖x - c‖ ≥ ε)))
 obtain ⟨δ,hδ1,hδ2,hδ3⟩:∃ (δ:ℝ),0 < δ∧δ < 0.1∧∀ y∈qK,δ≤‖(G y:E)‖:=by
  by_cases hP:qK.Nonempty
  ·obtain ⟨z,hz,at2⟩:=avN yb hP aiM
   let δ:=min (alI z) (0.05)
   have aqR:0 < δ:=lt_min_iff.mpr ⟨norm_pos_iff.mpr (anM z hz),by norm_num⟩
   have amS:δ < 0.1:=(min_le_right _ 0.05).trans_lt (by norm_num)
   have anO:∀ y∈qK,alI y ≥ δ:=fun y hy=>(min_le_left _ _).trans (at2 hy)
   exact ⟨δ,aqR,amS,anO⟩
  ·exact ⟨0.05,by norm_num,by norm_num,fun y hy↦False.elim (hP ⟨y,hy⟩)⟩
 obtain ⟨P,ak3,adM⟩:=
  s0 hδ1 aiL (fun (y:E)=>(G y:E)) (by fun_prop)
 have apj:(0:E)∉P '' qK:=by
  rintro ⟨y,hy,h⟩
  have hG:‖(G y:E)‖ ≥ δ:=hδ3 y hy
  have hP:‖P y - G y‖ < δ:=adM y (atF hy)
  simp only [h,_root_.zero_sub,norm_neg] at hP
  linarith
 letI:MeasurableSpace E:=borel E
 haveI:BorelSpace E:=⟨rfl⟩
 have aeu:volume (P '' (sphere c ε))=0:=
  MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
  ak3.differentiableOn
  (MeasureTheory.Measure.addHaar_sphere_of_ne_zero volume c (ne_of_gt hε1))
 obtain ⟨v,agX,hv1,hv2⟩:∃ (v:E),‖v‖ < δ∧¬ v∈P '' qK∧¬ v∈P '' aa4:=by
  obtain ajC | agY:=qK.eq_empty_or_nonempty
  ·have atj:=measure_ball_pos volume (0:E) hδ1
   have ajD:¬ (ball 0 δ⊆P '' aa4):=by
    intro agk
    have:volume (ball (0:E) δ)≤volume (P '' aa4):=measure_mono agk
    rw [show volume (P '' aa4)=0 by simpa [aa4] using aeu] at this
    exact (not_lt_of_ge this) (measure_ball_pos volume (0:E) hδ1)
   rcases awc.1 ajD with ⟨v,alJ,agZ⟩
   exact ⟨v,mem_ball_zero_iff.mp alJ,by simp [ajC],agZ⟩
  have apk:ContinuousOn (fun v=>‖P v‖) qK:=by fun_prop
  let ⟨d,_,hd⟩:=avN yb agY apk
  let k:=min ‖P d‖ δ
  obtain ⟨v,agX,hv1⟩:∃ a∈ball 0 k,a∉P '' sphere c ε:=by
   rw [←awc]
   intro agk
   have:volume (ball (0:E) k)≤0:=by rw [←aeu]; exact measure_mono agk
   exact LT.lt.false (lt_of_lt_of_le (measure_ball_pos volume (0:E)
    (lt_min_iff.mpr ⟨by simp only [norm_pos_iff,ne_eq]; grind,hδ1⟩)) this)
  refine ⟨v,⟨by linarith [mem_ball_zero_iff.mp agX,min_le_right ‖P d‖ δ],
   ⟨fun at3=>?_,fun at4↦hv1 at4⟩⟩⟩
  rcases at3 with ⟨x,hx,rfl⟩
  linarith [(isMinOn_iff.mp hd) x hx,mem_ball_zero_iff.mp agX,min_le_left ‖P d‖ δ]
 let P':C(E,E):={toFun:=fun y=>P y - v,continuous_toFun:=by fun_prop}
 have ahK:v∉P '' sigma:=by grind
 let oo:E→E:=fun y=>P' (rE y)
 have aa0:ContinuousOn oo (f '' closedBall 0 1):=
  (aqU P').comp_continuousOn anL
 have ag0:∀ y∈f '' closedBall 0 1,(P'∘rE) y≠0:=
  fun y hy h_eq=>(ahK) ⟨rE y,api y hy,sub_eq_zero.mp h_eq⟩
 have aiN:∀ y∈f '' (closedBall (0:E) 1),‖G y - oo y‖≤1:=by
  intro y hy
  by_cases hP:ε < ‖y - c‖
  ·
   have anP:rE y=y:=by
    have jj:ε / ‖y - c‖ < 1:=by
     have hyc:0 < ‖y - c‖:=by linarith
     rwa [div_lt_one hyc]
    simp [rE,max_eq_right_of_lt jj]
   simp only [anP,oo]
   calc
    ‖G y - P' y‖=‖G y - (P y - v)‖:=rfl
    _≤_:=by grw [sub_sub_eq_add_sub,add_sub_right_comm,norm_add_le,norm_sub_rev,
     adM y (Or.inl ⟨hy,le_of_lt hP⟩),add_comm,agX]
    _≤_:=by linarith
  ·
   simp only [not_lt] at hP
   have aa1:c≠y:=by grind
   have aH:1≤ε / ‖y - c‖:=
    (one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr (ann aa1)))).mpr hP
   have anP:rE y=c+(ε / ‖y - c‖) • (y - c):=by grind [max_eq_left]
   have aoI:rE y∈sphere c ε:=by
    simp [anP,mem_sphere_iff_norm,add_sub_cancel_left,norm_smul,
     (sub_ne_zero_of_ne (ann aa1)),hε1.le]
   have aqS:‖P (rE y)‖≤‖(G (rE y):E)‖+δ:=by
    linarith [norm_sub_rev (P (rE y)) (G (rE y):E),adM (rE y) (Or.inr aoI),
    norm_le_norm_add_norm_sub' (P (rE y)) (G (rE y))]
   have aqT:‖(G (rE y):E)‖≤0.1:=by
    rw [dist_eq_norm] at hc1
    have alG:‖rE y - f 0‖ < 2*ε:=calc
     ‖rE y - f 0‖ ≤‖rE y - c‖+‖c - f 0‖:=by grw [←sub_add_sub_cancel,norm_add_le]
     _=ε+‖c - f 0‖:=by rw [mem_sphere_iff_norm.mp aoI]
     _ < ε+ε:=add_lt_add_right hc1 ε
     _=2*ε:=by ring
    rw [←asF,←dist_eq_norm] at alG
    grind [atZ alG,dist_zero_right]
   specialize anK y hP
   calc
    ‖G y - P' (rE y)‖
     = ‖G y - (P (rE y) - v)‖:=rfl
    _≤‖(G y:E)‖+‖P (rE y)‖+‖v‖:=by grw [sub_sub_eq_add_sub,add_sub_right_comm,
     norm_add_le,norm_sub_le]
    _≤_:=by linarith
 obtain ⟨y,uv,hy2⟩:=(((ae9)) oo aa0) aiN
 exact ag0 y uv hy2
lemma xk (f:E→E) (U:Set E) (hU:IsOpen U)
  (vA:ContinuousOn f U) (ajy:Set.InjOn f U):IsOpen (f '' U):=by
 rw [isOpen_iff_forall_mem_open]
 rintro y ⟨x,hxU,hfx⟩
 rw [isOpen_iff] at hU
 have uz: ∀ x'∈U,∃ ε' > 0,closedBall x' ε'⊆U:=by
  intro x' hx'
  obtain ⟨ε,hε,yO⟩:=hU x' hx'
  exact ⟨ε / 2,half_pos hε,(closedBall_subset_ball (div_two_lt_of_pos hε)).trans yO⟩
 obtain ⟨ε,hε,uz⟩:=uz x hxU
 let g:=fun (v:E)=>ε • v+x
 have ajE:Function.Injective g:=by simp [Function.Injective,g,hε.ne']
 have ajF:g '' closedBall 0 1=closedBall x ε:=by
  rw [←av2 (fun v↦v+x) (fun v↦ε • v) (closedBall 0 1),Set.image_smul,
   smul_unitClosedBall]
  simp only [air,Set.image_add_right,preimage_add_right_closedBall,sub_neg_eq_add,zero_add]
  rw [abs_of_pos hε]
 let e:=f∘g
 have apl:ContinuousOn e (closedBall 0 1):=
  ContinuousOn.image_comp_continuous (ajF▸vA.mono uz) (by fun_prop)
 have aqV:Set.InjOn e (closedBall 0 1):=by
  rw [Set.InjOn.comp_iff ajE.injOn,ajF]
  exact Set.InjOn.mono uz ajy
 have wt:e 0∈interior (e '' closedBall 0 1):=
  xj e apl aqV
 refine ⟨interior (f '' U),⟨interior_subset,isOpen_interior,?_⟩⟩
 unfold e g at wt
 rw [Set.image_comp,ajF] at wt
 simp only [aoH,smul_zero,zero_add] at wt
 grw [hfx,uz] at wt
 exact wt
lemma tR {x:E} {s:Set E} {f:PartialEquiv E E} (ajd:ContinuousOn f f.source):s∈nhds x→s⊆f.source →
  f '' s∈nhds (f x):=by intro anQ ak5;obtain ⟨a,ha1,ha2,ha3⟩:=_root_.mem_nhds_iff.mp anQ;exact _root_.mem_nhds_iff.mpr ⟨f '' a,arI ha1,xk (↑f) a ha2 (ao4 ajd (ha1.trans ak5)) (Set.InjOn.mono (ha1.trans ak5) (PartialEquiv.injOn f)),avf (↑f) ha3⟩
open Function ModelWithCorners TopologicalSpace
class iK (X:Type*) [TopologicalSpace X]:Prop where
 wu {x:X} {s:Set X} {f:PartialEquiv X X}
   (ajd:ContinuousOn f f.source) :
  s∈nhds x→s⊆f.source→f '' s∈nhds (f x)
lemma aaa (X:Type*) [TopologicalSpace X] [aqX:iK X] {x:X} {s:Set X} {f:PartialEquiv X X} (ajd:ContinuousOn f f.source) :s∈nhds x→s⊆f.source→f '' s∈nhds (f x):=aqX.wu ajd
instance acv:iK E where
 wu:=tR
variable {𝕜:Type*} [NontriviallyNormedField 𝕜]
 {E:Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
 {H:Type*} [TopologicalSpace H]
 {I:ModelWithCorners 𝕜 E H}
 {M:Type*} [TopologicalSpace M] [ChartedSpace H M]
omit [ChartedSpace H M] in
variable (I) (M) in
lemma sa [iK E] {x:M} {f g:OpenPartialHomeomorph M H} (sb:x∈f.source) (anR:x∈g.source) :
  I (f x)∈interior (range I)→I (g x)∈interior (range I):=by
 intro ag1
 apply mem_interior_iff_mem_nhds.mp at ag1
 apply mem_interior_iff_mem_nhds.mpr
 let f':PartialEquiv M E:=f.toPartialEquiv.trans I.toPartialEquiv
 have akJ:ContinuousOn f'.symm f'.target:=by
  apply avE (OpenPartialHomeomorph.continuousOn f.symm) ?_ ?_
  ·simp only [avz,toPartialEquiv_coe_symm]
   exact continuousOn_symm I
  ·simp only [avO,avz,
    toPartialEquiv_coe_symm,OpenPartialHomeomorph.symm_toPartialEquiv]
   simp only [f',avI,target_eq,toPartialEquiv_coe_symm]
   exact fun _ hy↦mem_preimage.mp <| mem_of_mem_inter_right hy
 let U₀:Set M:=f.source∩g.source
 have apm:U₀∈nhds x:=by
  apply IsOpen.mem_nhds (IsOpen.inter f.open_source g.open_source) ⟨sb,anR⟩
 let U:Set E:=(f') '' U₀
 have alK:U⊆f'.target:=by
  rw [←f'.image_source_eq_target]
  apply image_mono
  simpa only [f',ata,source_eq,preimage_univ,inter_univ] using
   (inter_subset_left:U₀⊆f.source)
 have ag2:MapsTo f'.symm U U₀:=by
  intro _ ⟨_,_,hzy⟩
  subst hzy
  simp_all [f',U₀]
 let g':PartialEquiv M E:=g.toPartialEquiv.trans I.toPartialEquiv
 have apn:ContinuousOn g' U₀:=by
  apply ao4 ?_ <| show U₀⊆g.source by exact inter_subset_right
  apply avE ?_ g.continuousOn g.mapsTo
  apply ao4 ?_ (fun _ _↦trivial)
  exact continuousOn_univ.mpr <| I.continuous
 let φ:PartialEquiv E E:=f'.symm.trans g'
 have aqZ:ContinuousOn φ U:=by
  simp only [av7,φ]
  apply avE (g:=g') apn ?_ ag2
  exact ao4 akJ alK
 rw [←show φ (I (f x))=I (g x)
   by simp [φ,f',g',OpenPartialHomeomorph.left_inv f sb]]
 have amT:U⊆φ.source:=by
  rw [ata]
  simp only [avO,subset_inter_iff]
  simp_all only [PartialEquiv.coe_trans_symm,OpenPartialHomeomorph.coe_toPartialEquiv_symm,toPartialEquiv_coe_symm,avI,target_eq,Filter.inter_mem_iff,av7,toPartialEquiv_coe,OpenPartialHomeomorph.toFun_eq_coe,comp_apply,subset_inter_iff,image_subset_iff,mapsTo_inter,mapsTo_image_iff,and_self,ata,source_eq,preimage_univ,inter_univ,true_and,f',U₀,U,g',φ]
  exact ag2.2
 have aq0:U∈nhds (I (f x)):=by
  apply nhds_of_nhdsWithin_of_nhds ag1
  rw [show U=I '' (f '' U₀) by rw [←image_comp I f U₀]; rfl]
  apply image_mem_nhdsWithin I
  exact OpenPartialHomeomorph.image_mem_nhds f sb apm
 let φ':PartialEquiv E E:=φ.restr U
 have anS:ContinuousOn φ' U:=by
  simpa only [φ',PartialEquiv.restr_coe] using aqZ
 have apo:ContinuousOn φ' φ'.source:=by
  rw [avJ φ U]
  exact ao4 anS inter_subset_right
 have:U⊆φ'.source:=by
  rw [avJ]
  exact subset_inter amT fun _ a↦a
 obtain amU:=aaa E apo aq0 this
 have:(φ') '' U⊆range I:=by
  rintro _ ⟨z,_,hzy⟩
  rw [←hzy]
  exact mem_range_self (g (f'.symm z))
 exact am7 amU this
variable (I) in
lemma xl {x:M} [iK E] {f:OpenPartialHomeomorph M H} (sb:x∈f.source) :
  I.IsInteriorPoint x↔I (f x)∈interior (range I):=by
 constructor<;>intro hx
 ·apply isInteriorPoint_iff.mp at hx
  exact (sa I M (aru x) sb)
     (by exact (interior_mono <| extChartAt_target_subset_range x) hx)
 ·apply isInteriorPoint_iff.mpr
  apply (chartAt H x).mem_interior_extend_target
     ((chartAt H x).map_source <| aru x)
  exact sa I M sb (aru x) hx
variable (I) in
lemma o4 {x:M} [iK E] {f:OpenPartialHomeomorph M H} (sb:x∈f.source) :
  (I.IsBoundaryPoint x↔I (f x)∈frontier (range I)):=by
 apply not_iff_not.mp;apply Iff.trans <| Iff.symm <| I.isInteriorPoint_iff_not_isBoundaryPoint x;obtain anT:=xl I sb;rw [←self_sdiff_frontier] at anT;constructor<;>intro hx
 ·exact notMem_of_mem_sdiff <| anT.mp hx
 ·exact anT.mpr <| mem_sdiff_of_mem (mem_range_self (f x)) hx
lemma nV
  (I:ModelWithCorners 𝕜 E H) [iK E]
  {U:Set E} (hU:IsOpen U) (f:U→M)
  (aq1:Continuous f) (asI:Function.Injective f) :
  IsOpen (Set.range f):=by
 rw [isOpen_iff_mem_nhds]
 rintro z ⟨u,rfl⟩
 let c:PartialEquiv M E:=extChartAt I (f u)
 let f₀:E→M:=
  Function.extend ((↑):U→E) f (fun _↦f u)
 have ac5 (x:U):f₀ x.1=f x:=by
  exact Function.Injective.extend_apply atH f
   (fun _↦f u) x
 have ajG:ContinuousOn f₀ U:=by
  rw [continuousOn_iff_continuous_restrict]
  convert aq1 using 1
  funext x
  exact ac5 x
 let W:Set E:=U∩f₀ ⁻¹' c.source
 have ag3:IsOpen W:=
  ajG.isOpen_inter_preimage hU (isOpen_extChartAt_source (I:=I) (f u))
 have huW:u.1∈W:=by
  refine ⟨u.2,?_⟩
  change f₀ u.1∈c.source
  rw [ac5 u]
  exact mem_extChartAt_source (I:=I) (f u)
 let g:E→E:=fun x↦c (f₀ x)
 have apq:ContinuousOn g W:=by
  apply (continuousOn_extChartAt (I:=I) (f u)).comp
   (ajG.mono inter_subset_left)
  exact fun x hx↦hx.2
 have ajE:Set.InjOn g W:=by
  intro x hx y hy cb
  have asJ:f₀ x=f₀ y:=
   c.injOn hx.2 hy.2 cb
  have hfx :
    f (⟨x,hx.1⟩:U)=f (⟨y,hy.1⟩:U):=by
   rw [←ac5 ⟨x,hx.1⟩,←ac5 ⟨y,hy.1⟩]
   exact asJ
  exact congrArg Subtype.val (asI hfx)
 let φ:PartialEquiv E E:=
  ajE.toPartialEquiv g W
 have apr:ContinuousOn φ φ.source:=by
  change ContinuousOn g W
  exact apq
 have aq2:W∈nhds u.1:=
  ag3.mem_nhds huW
 have oq :
   g '' W∈nhds (g u.1):=by
  have h:=
   aaa E apr aq2
    (show W⊆φ.source by
     change W⊆W
     exact subset_rfl)
  change g '' W∈nhds (g u.1) at h
  exact h
 obtain ⟨O,asK,ajH,at5⟩:=
  _root_.mem_nhds_iff.mp oq
 let Z:Set M:=c.source∩c ⁻¹' O
 have aq3:IsOpen Z:=
  (continuousOn_extChartAt (I:=I) (f u)).isOpen_inter_preimage
   (isOpen_extChartAt_source (I:=I) (f u)) ajH
 have at6:f u∈Z:=by
  refine ⟨mem_extChartAt_source (I:=I) (f u),?_⟩
  change c (f u)∈O
  rw [←ac5 u]
  exact at5
 have aps:Z⊆Set.range f:=by
  intro y hy
  have at7:c y∈O:=hy.2
  obtain ⟨x,hxW,apt⟩:=asK at7
  have hcy :
    c y=c (f₀ x):=by
   exact apt.symm
  have at8:y=f₀ x:=
   c.injOn hy.1 hxW.2 hcy
  refine ⟨⟨x,hxW.1⟩,?_⟩
  rw [←ac5 ⟨x,hxW.1⟩]
  exact at8.symm
 exact am7 (aq3.mem_nhds at6) aps
end aL.Topology.ai.lJ
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
open scoped InnerProductSpace
def dT (p x:aU):ℝ:=
 let d:=x - p
 let a:=⟪d,d⟫_ℝ
 let b:=⟪p,d⟫_ℝ
 (-b+Real.sqrt (b ^ 2+a*(1 - ⟪p,p⟫_ℝ))) / a
lemma yc (p x:aU) (hpx:p ≠ x) :⟪x - p,x - p⟫_ℝ * dT p x = -⟪p,x - p⟫_ℝ + Real.sqrt
    (⟪p,x - p⟫_ℝ ^ 2 + ⟪x - p,x - p⟫_ℝ * (1 - ⟪p,p⟫_ℝ)):=by rw [dT];have ajI:⟪x - p,x - p⟫_ℝ ≠ 0:=inner_self_ne_zero.mpr (sub_ne_zero.mpr hpx.symm);rw [←mul_div_assoc,mul_div_cancel_left₀ _ ajI]
lemma ahL (a b c:ℝ) (ha:0 < a) (hc:c≤1) :a*((-b+Real.sqrt (b ^ 2+a*(1 - c))) / a) ^ 2 +
    2*b*((-b+Real.sqrt (b ^ 2+a*(1 - c))) / a)+c=1:=by
 let D:=b ^ 2+a*(1 - c)
 let t:=(-b+Real.sqrt D) / a
 have hD:0≤D:=by
  dsimp [D]
  positivity
 have ht:a*t=-b+Real.sqrt D:=by
  dsimp [t]
  field_simp [ha.ne']
 have ag4:(Real.sqrt D) ^ 2=D:=avh hD
 change a*t ^ 2+2*b*t+c=1
 have htb:a*t+b=Real.sqrt D:=by
  linarith
 calc
  a*t ^ 2+2*b*t+c=((a*t+b) ^ 2 - b ^ 2) / a+c:=by
   field_simp [ha.ne']
   ring
  _=(D - b ^ 2) / a+c:=by rw [htb,ag4]
  _=1:=by
   dsimp [D]
   field_simp [ha.ne']
   ring
lemma pI (p x:aU) (hpx:p ≠ x) (hp:‖p‖ ≤ 1) :⟪x - p,x - p⟫_ℝ * dT p x ^ 2 +
    2 * ⟪p,x - p⟫_ℝ * dT p x + ⟪p,p⟫_ℝ = 1:=by
 have ha:0 < ⟪x - p,x - p⟫_ℝ:=real_inner_self_pos.mpr (sub_ne_zero.mpr hpx.symm);have hc:⟪p,p⟫_ℝ ≤ 1:=by rw [real_inner_self_eq_norm_sq];nlinarith [norm_nonneg p]
 simpa [dT] using ahL
  ⟪x - p,x - p⟫_ℝ ⟪p,x - p⟫_ℝ ⟪p,p⟫_ℝ ha hc
lemma u4 (p x:aU) (hpx:p ≠ x) (hp:‖p‖ ≤ 1) :
  p + dT p x • (x - p) ∈ Metric.sphere (0:aU) 1:=by
 rw [mem_sphere_zero_iff_norm]
 have asL:=pI p x hpx hp
 have hsq:‖p + dT p x • (x - p)‖ ^ 2 = 1:=by
  rw [←real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm p (x - p)]
  nlinarith [asL]
 nlinarith [norm_nonneg (p + dT p x • (x - p))]
lemma qL (p x:aU) (hpx:p ≠ x) (hp:‖p‖ ≤ 1) (hx:‖x‖ = 1) :
  dT p x = 1:=by
 let a:=⟪x - p,x - p⟫_ℝ
 let b:=⟪p,x - p⟫_ℝ
 let c:=⟪p,p⟫_ℝ
 let t:=dT p x
 have asM:a * t ^ 2 + 2 * b * t + c = 1:=by
  simpa [a,b,c,t] using pI p x hpx hp
 have afC:⟪x,x⟫_ℝ = 1:=by
  rw [real_inner_self_eq_norm_sq,hx]
  norm_num
 have anU:a + 2 * b + c = 1:=by
  rw [show x = p + (x - p) by abel] at afC
  simp only [inner_add_left,inner_add_right] at afC
  rw [real_inner_comm p (x - p)] at afC
  dsimp only [a,b,c]
  nlinarith [afC]
 let s:EuclideanGeometry.Sphere aU:=⟨0,1⟩
 have asN:x ∈ s:=by
  change dist x (0:aU) = 1
  simpa [dist_zero_right] using hx
 have at9:dist p s.center ≤ s.radius:=by
  simpa [s,dist_zero_right] using hp
 have asO:0 < ⟪x - p,x⟫_ℝ:=by
  simpa [s] using
   (EuclideanGeometry.inner_pos_or_eq_of_dist_le_radius asN at9).resolve_right hpx.symm
 have hab:0 < a + b:=by
  have aq4:⟪x - p,x⟫_ℝ = a + b:=by
   calc
    ⟪x - p,x⟫_ℝ = ⟪x - p,(x - p) + p⟫_ℝ:=by
     congr 1
     abel
    _ = a + b:=by
     rw [inner_add_right,real_inner_comm p (x - p)]
  rwa [aq4] at asO
 have ht:a * t = -b + Real.sqrt (b ^ 2 + a * (1 - c)):=by
  simpa [a,b,c,t] using yc p x hpx
 have apu:0 < a * (t + 1) + 2 * b:=by
  nlinarith [ar0 (b ^ 2 + a * (1 - c))]
 have ag5:(t - 1) * (a * (t + 1) + 2 * b) = 0:=by
  nlinarith [asM,anU]
 have asP:t = 1:=by
  rcases mul_eq_zero.mp ag5 with h | h
  ·linarith
  ·exact False.elim (apu.ne' h)
 exact asP
lemma xm (f:Metric.closedBall (0:aU) 1 → Metric.closedBall (0:aU) 1) (hf:Continuous f) (fu:∀ x,f x ≠ x) :
  Continuous fun x ↦ dT (f x).1 x.1:=by
 have hfv:Continuous fun x ↦ (f x).1:=continuous_subtype_val.comp hf
 have hxv:Continuous fun x:Metric.closedBall (0:aU) 1 ↦ x.1:=continuous_subtype_val
 have hd:Continuous fun x ↦ x.1 - (f x).1:=hxv.sub hfv
 have ha:Continuous fun x ↦ ⟪x.1 - (f x).1,x.1 - (f x).1⟫_ℝ:=hd.inner hd
 have hb:Continuous fun x ↦ ⟪(f x).1,x.1 - (f x).1⟫_ℝ:=hfv.inner hd
 have hc:Continuous fun x ↦ ⟪(f x).1,(f x).1⟫_ℝ:=hfv.inner hfv
 have asQ:Continuous fun x ↦
   ⟪(f x).1,x.1 - (f x).1⟫_ℝ ^ 2 +
    ⟪x.1 - (f x).1,x.1 - (f x).1⟫_ℝ * (1 - ⟪(f x).1,(f x).1⟫_ℝ):=hb.pow 2 |>.add (ha.mul (continuous_const.sub hc))
 have ajI:∀ x,⟪x.1 - (f x).1,x.1 - (f x).1⟫_ℝ ≠ 0:=by intro x;apply inner_self_ne_zero.mpr;apply sub_ne_zero.mpr;intro h;apply fu x;exact aa5 h.symm
 change Continuous fun x ↦
  (-⟪(f x).1,x.1 - (f x).1⟫_ℝ + Real.sqrt (⟪(f x).1,x.1 - (f x).1⟫_ℝ ^ 2 + ⟪x.1 - (f x).1,x.1 - (f x).1⟫_ℝ * (1 - ⟪(f x).1,(f x).1⟫_ℝ))) /
   ⟪x.1 - (f x).1,x.1 - (f x).1⟫_ℝ
 have ag4:Continuous fun x ↦
   Real.sqrt (⟪(f x).1,x.1 - (f x).1⟫_ℝ ^ 2 + ⟪x.1 - (f x).1,x.1 - (f x).1⟫_ℝ *
     (1 - ⟪(f x).1,(f x).1⟫_ℝ)):=by exact Real.continuous_sqrt.comp asQ
 exact (hb.neg.add ag4).div ha ajI
lemma qM
  (f:Metric.closedBall (0:aU) 1→Metric.closedBall (0:aU) 1)
  (hf:Continuous f) :
  ∃ x,f x=x:=by
 by_contra aq5
 have fu:∀ x,f x≠x:=by
  intro x hx
  exact aq5 ⟨x,hx⟩
 let r:Metric.closedBall (0:aU) 1→Metric.sphere (0:aU) 1:=fun x ↦
  ⟨(f x).1+dT (f x).1 x.1 • (x.1 - (f x).1),by
   apply u4
   ·intro heq
    apply fu x
    exact aa5 heq
   ·have hp:=(f x).2
    rw [acg,dist_zero_right] at hp
    exact hp⟩
 apply uy
 refine ⟨r,?_,?_⟩
 ·apply af3
  have hfv:Continuous fun x↦(f x).1:=continuous_subtype_val.comp hf
  have hxv:Continuous fun x:Metric.closedBall (0:aU) 1↦x.1:=
   continuous_subtype_val
  exact hfv.add ((xm f hf fu).smul (hxv.sub hfv))
 ·intro z
  apply aa5
  let x:Metric.closedBall (0:aU) 1:=
   ⟨z.1,acg.mpr z.2.le⟩
  have hpx:(f x).1≠z.1:=by
   intro heq
   apply fu x
   exact aa5 heq
  have hp:‖(f x).1‖≤1:=by
   have hp:=(f x).2
   rw [acg,dist_zero_right] at hp
   exact hp
  have hz:‖z.1‖=1:=by
   exact mem_sphere_zero_iff_norm.mp z.2
  have qN:=qL (f x).1 z.1 hpx hp hz
  change (f x).1+dT (f x).1 z.1 • (z.1 - (f x).1)=z.1
  rw [qN,one_smul]
  abel
instance :
  aL.Topology.ai.lJ.px aU where
 xR:=qM
end aV
end ai
end Topology
end aL
end
noncomputable section
open scoped Manifold
namespace aL
namespace Topology
namespace ai
class oM (S:Type*) [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] where
 gd :
  ∀ (x:S) {y:S},
   y∈(chartAt (EuclideanHalfSpace 2) x).source →
   y∈(modelWithCornersEuclideanHalfSpace 2).boundary S →
   (chartAt (EuclideanHalfSpace 2) x).extend (modelWithCornersEuclideanHalfSpace 2) y ∈
    frontier
     (((chartAt (EuclideanHalfSpace 2) x).extend (modelWithCornersEuclideanHalfSpace 2)).target)
instance afD (S:Type*) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 1 S] :
  oM S where
 gd:=by
  intro x y agl adO;let I:=modelWithCornersEuclideanHalfSpace 2
  exact
   (I.isBoundaryPoint_iff_of_mem_atlas (M:=S) (n:=1) (by norm_num)
    (chart_mem_atlas (EuclideanHalfSpace 2) x) agl).mp adO
structure aso (S:Type*) [TopologicalSpace S] where
 t2:T2Space S
 connected:ConnectedSpace S
 compact:CompactSpace S
 au6:ChartedSpace (EuclideanHalfSpace 2) S
 aua:IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S
section ahM
variable (S:Type*) [TopologicalSpace S]
variable [T2Space S] [ConnectedSpace S] [CompactSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
variable [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S]
end ahM
end ai
end Topology
end aL
end
noncomputable section
open scoped Manifold
namespace aL
namespace Topology
namespace ai
namespace aV
open lJ
lemma zF (x:ℝ) :
  max x 0+max (-x) 0=|x|:=by
 by_cases hx:0≤x
 ·rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),add_zero,
   abs_of_nonneg hx]
 ·have hx':x≤0:=le_of_not_ge hx;rw [max_eq_right hx',max_eq_left (neg_nonneg.mpr hx'),zero_add,abs_of_nonpos hx']
lemma qe (x:ℝ) :
  max x 0 - max (-x) 0=x:=by
 by_cases hx:0≤x
 ·rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]
 ·have hx':x≤0:=le_of_not_ge hx;rw [max_eq_right hx',max_eq_left (neg_nonneg.mpr hx'),zero_sub,neg_neg]
section
variable {S:Type*} [TopologicalSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
lemma s3 {V:Type*} [Fintype V] [DecidableEq V] (F:Finset (Finset V)) (ι:bC V F→S) (hι:_root_.Topology.IsEmbedding ι) (t u:Finset V) (htF:t∈F) (huF:u∈F) (a b c d:V) (hab:a≠b) (hac:a≠c) (hbc:b≠c) (had:a≠d) (hbd:b≠d) (hcd:c≠d) (htc:t=insert c {a,b}) (hud:u=insert d {a,b}) :∃ yd:bC V F,∃ W:Set S,W∈nhds (ι yd) ∧ yd.1=(1 / 2:ℝ) • Pi.single a 1+(1 / 2:ℝ) • Pi.single b 1 ∧ ∀ y:bC V F,ι y∈W→∀ k:V,
     k≠a→k≠b→k≠c→k≠d→y.1 k=0:=by
 let O:Set aU:={x | |x 0| < 1 / 4∧|x 1| < 1 / 4}
 have ajH:IsOpen O:=by
  have h0:Continuous (fun x:aU↦|x 0|):=by fun_prop
  have h1:Continuous (fun x:aU↦|x 1|):=by fun_prop
  exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)
 let weight (x:aU):V→ℝ:=
  (1 / 2 - x 0) • Pi.single a 1 +
   (1 / 2+x 0 - |x 1|) • Pi.single b 1 +
   max (x 1) 0 • Pi.single c 1+max (-x 1) 0 • Pi.single d 1
 have agn (x:aU):weight x a=1 / 2 - x 0:=by simp [weight,hab,hac,had]
 have anV (x:aU):weight x b=1 / 2+x 0 - |x 1|:=by simp [weight,hab,hbc,hbd]
 have adP (x:aU):weight x c=max (x 1) 0:=by simp [weight,hac,hbc,hcd]
 have adQ (x:aU):weight x d=max (-x 1) 0:=by simp [weight,had,hbd,hcd]
 have wv (x:aU) {z:V}
   (hza:z≠a) (hzb:z≠b) (hzc:z≠c) (hzd:z≠d):weight x z=0:=by simp [weight,hza,hzb,hzc,hzd]
 have sum_pi_single (q:V):∑ z,Pi.single q (1:ℝ) z=1:=by
  rw [awd q]
  ·simp
  ·intro z hz;exact Pi.single_eq_of_ne hz 1
 have weight_nonneg (x:O) (z:V):0≤weight x.1 z:=by
  by_cases hza:z=a
  ·subst z;rw [agn];linarith [(abs_lt.mp x.2.1).2]
  by_cases hzb:z=b
  ·subst z;rw [anV];linarith [(abs_lt.mp x.2.1).1,x.2.2]
  by_cases hzc:z=c
  ·subst z;rw [adP];exact le_max_right _ _
  by_cases hzd:z=d
  ·subst z;rw [adQ];exact le_max_right _ _
  rw [wv _ hza hzb hzc hzd]
 have weight_sum (x:aU):∑ z,weight x z=1:=by simp_rw [weight,avi,ats];rw [ak9,ak9,ak9,←aoS,←aoS,←aoS,←aoS,sum_pi_single a,sum_pi_single b,sum_pi_single c,sum_pi_single d];simp only [smul_eq_mul,mul_one];linarith [zF (x 1)]
 have ago (x:O):∃ s∈F,∀ z∉s,weight x.1 z=0:=by
  by_cases hx:0≤x.1 1
  ·refine ⟨t,htF,?_⟩;intro z hzt;have hza:z≠a:=fun h↦hzt (h▸by simp [htc])
   have hzb:z≠b:=fun h↦hzt (h▸by simp [htc])
   have hzc:z≠c:=fun h↦hzt (h▸by simp [htc])
   by_cases hzd:z=d
   ·subst z;rw [adQ,max_eq_right (neg_nonpos.mpr hx)]
   ·exact wv _ hza hzb hzc hzd
  ·have hx':x.1 1≤0:=le_of_not_ge hx;refine ⟨u,huF,?_⟩;intro z hzu;have hza:z≠a:=fun h↦hzu (h▸by simp [hud])
   have hzb:z≠b:=fun h↦hzu (h▸by simp [hud])
   have hzd:z≠d:=fun h↦hzu (h▸by simp [hud])
   by_cases hzc:z=c
   ·subst z;rw [adP,max_eq_right hx']
   ·exact wv _ hza hzb hzc hzd
 let fan:O→bC V F:=fun x ↦⟨weight x.1,⟨weight_nonneg x,weight_sum x.1⟩,ago x⟩
 have ahN:Continuous fan:=by
  apply af3;apply continuous_pi;intro z;change Continuous fun x:O↦weight x.1 z
  simp only [weight,avi,ats];fun_prop
 have aiO:Function.Injective fan:=by
  intro x y cb;apply aa5;apply PiLp.ext;intro i;have qt:weight x.1=weight y.1:=congrArg Subtype.val cb;fin_cases i
  ·change x.1 (0:Fin 2)=y.1 (0:Fin 2);have ha:=congrFun qt a;rw [agn,agn] at ha;linarith
  ·change x.1 (1:Fin 2)=y.1 (1:Fin 2);have hc:=congrFun qt c;have hd:=congrFun qt d;rw [adP,adP] at hc;rw [adQ,adQ] at hd;linarith [qe (x.1 1),qe (y.1 1)]
 let pairMap:O→S:=fun x↦ι (fan x)
 have anW:IsOpen (Set.range pairMap):=
  nV
   (modelWithCornersEuclideanHalfSpace 2) ajH pairMap
    (hι.continuous.comp ahN) (hι.injective.comp aiO)
 let afE:O:=⟨0,by simp [O]⟩
 have wx:weight afE.1 =
   (1 / 2:ℝ) • Pi.single a 1+(1 / 2:ℝ) • Pi.single b 1:=by
  funext z;by_cases hza:z=a
  ·subst z;simp [weight,afE,hab,had]
  by_cases hzb:z=b
  ·subst z;simp [weight,afE,hab,hbd]
  simp [weight,afE,hza,hzb]
 let yd:bC V F:=fan afE;refine ⟨yd,Set.range pairMap,anW.mem_nhds ⟨afE,rfl⟩,?_,?_⟩
 ·exact wx
 ·intro y hy k hka hkb hkc hkd;obtain ⟨x,hx⟩:=hy;have gj:fan x=y:=hι.injective hx;have hk:=congrFun (congrArg Subtype.val gj) k;change weight x.1 k=y.1 k at hk;rw [wv _ hka hkb hkc hkd] at hk;exact hk.symm
lemma tS
  {V:Type*} [Fintype V] [DecidableEq V]
  (F:Finset (Finset V))
  (rz:∀ t∈F,t.card=3)
  (ι:bC V F→S)
  (hι:_root_.Topology.IsEmbedding ι)
  (e:Finset V) (yV:e.card=2) :
  (F.filter fun t↦e⊆t).card≤2:=by
 classical
 by_contra hnot
 have wy:2 < (F.filter fun t↦e⊆t).card:=by omega
 obtain ⟨t,u,v,ht,hu,hv,htu,htv,huv⟩:=
  atp.mp wy
 have htF:t∈F:=(aba.mp ht).1
 have huF:u∈F:=(aba.mp hu).1
 have hvF:v∈F:=(aba.mp hv).1
 have het:e⊆t:=(aba.mp ht).2
 have heu:e⊆u:=(aba.mp hu).2
 have hev:e⊆v:=(aba.mp hv).2
 obtain ⟨a,b,hab,he⟩:=ajK.mp yV
 have aa6
   (s:Finset V) (hsF:s∈F) (hes:e⊆s) :
   ∃ c:V,c∉e∧s=insert c e:=by
  have amY:(s \ e).card=1:=by
   rw [Finset.card_sdiff_of_subset hes,rz s hsF,yV]
  obtain ⟨c,hc⟩:=Finset.card_eq_one.mp amY
  refine ⟨c,?_,?_⟩
  ·have asR:c∈s \ e:=by rw [hc]; simp
   exact (Finset.mem_sdiff.mp asR).2
  ·symm
   rw [←Finset.sdiff_union_of_subset hes,hc]
   simp
 obtain ⟨c,hce,htc⟩:=aa6 t htF het
 obtain ⟨d,hde,hud⟩:=aa6 u huF heu
 obtain ⟨k,hke,hvk⟩:=aa6 v hvF hev
 have hac:a≠c:=by
  intro h
  apply hce
  rw [←h]
  simp [he]
 have hbc:b≠c:=by
  intro h
  apply hce
  rw [←h]
  simp [he]
 have had:a≠d:=by
  intro h
  apply hde
  rw [←h]
  simp [he]
 have hbd:b≠d:=by
  intro h
  apply hde
  rw [←h]
  simp [he]
 have hak:a≠k:=by
  intro h
  apply hke
  rw [←h]
  simp [he]
 have hbk:b≠k:=by
  intro h
  apply hke
  rw [←h]
  simp [he]
 have hcd:c≠d:=by
  intro h
  apply htu
  rw [htc,hud,h]
 have hck:c≠k:=by
  intro h
  apply htv
  rw [htc,hvk,h]
 have hdk:d≠k:=by
  intro h
  apply huv
  rw [hud,hvk,h]
 have sum_pi_single (q:V) :
   ∑ z,Pi.single q (1:ℝ) z=1:=by
  rw [awd q]
  ·simp
  ·intro z hz
   exact Pi.single_eq_of_ne hz 1
 obtain ⟨yd,W,amZ,wx,am0⟩:=
  s3 F ι hι t u htF huF a b c d hab hac hbc had hbd
   hcd (by simpa [he] using htc) (by simpa [he] using hud)
 let fI (r:Set.Icc (0:ℝ) 1):V→ℝ:=
  ((1 - r.1) / 2) • Pi.single a 1 +
   ((1 - r.1) / 2) • Pi.single b 1 +
   r.1 • Pi.single k 1
 have ajO (r:Set.Icc (0:ℝ) 1) (z:V) :
   0≤fI r z:=by
  have aoP:0≤(1 - r.1) / 2:=by
   exact div_nonneg (sub_nonneg.mpr r.2.2) (by norm_num)
  by_cases hza:z=a
  ·subst z
   simpa [fI,hab,hak] using aoP
  by_cases hzb:z=b
  ·subst z
   simpa [fI,hab,hbk] using aoP
  by_cases hzk:z=k
  ·subst z
   simpa [fI,hak,hbk] using r.2.1
  simp [fI,hza,hzb,hzk]
 have am1 (r:Set.Icc (0:ℝ) 1) :
   ∑ z,fI r z=1:=by
  simp_rw [fI,avi,ats]
  rw [ak9,ak9]
  rw [←aoS,←aoS,←aoS]
  rw [sum_pi_single a,sum_pi_single b,sum_pi_single k]
  ring
 have ag6 (r:Set.Icc (0:ℝ) 1) :
   ∃ s∈F,∀ z∉s,fI r z=0:=by
  refine ⟨v,hvF,?_⟩
  intro z hzv
  have hza:z≠a:=fun h↦hzv (h▸hev (by simp [he]))
  have hzb:z≠b:=fun h↦hzv (h▸hev (by simp [he]))
  have hzk:z≠k:=fun h↦hzv (h▸by
   rw [hvk]
   exact Finset.mem_insert_self _ _)
  simp [fI,hza,hzb,hzk]
 let adR:Set.Icc (0:ℝ) 1→bC V F:=
  fun r ↦
   ⟨fI r,⟨ajO r,am1 r⟩,
    ag6 r⟩
 have agp:Continuous adR:=by
  apply af3
  apply continuous_pi
  intro z
  change Continuous fun r:Set.Icc (0:ℝ) 1↦fI r z
  simp only [fI,avi,ats]
  fun_prop
 let vB:Set.Icc (0:ℝ) 1:=⟨0,by simp⟩
 have alL:adR vB=yd:=by
  apply aa5
  change fI vB=yd.1
  rw [wx]
  funext z
  simp [fI,vB]
 have ahO :
   (ι∘adR) ⁻¹' W∈nhds vB:=by
  have alB:Continuous (ι∘adR):=
   hι.continuous.comp agp
  apply alB.continuousAt
  change W∈nhds (ι (adR vB))
  rw [alL]
  exact amZ
 obtain ⟨G,asS,ara,arb⟩:=
  _root_.mem_nhds_iff.mp ahO
 obtain ⟨ε,aoQ,arc⟩:=
  Metric.isOpen_iff.mp ara vB arb
 let r₀:ℝ:=min (ε / 2) (1 / 2)
 have am2:0 < r₀:=lt_min (half_pos aoQ) (by norm_num)
 have ard:r₀≤1:=by
  exact (min_le_right _ _).trans (by norm_num)
 let r:Set.Icc (0:ℝ) 1:=⟨r₀,le_of_lt am2,ard⟩
 have avG:r≠vB:=by
  intro h
  have:r₀=0:=congrArg Subtype.val h
  linarith
 have hrG:r∈G:=by
  apply arc
  change dist r vB < ε
  rw [Subtype.dist_eq,Real.dist_eq]
  change |r₀ - 0| < ε
  rw [sub_zero,abs_of_pos am2]
  exact (min_le_left _ _).trans_lt (half_lt_self aoQ)
 have are:ι (adR r)∈W:=
  asS hrG
 have apv:fI r k=r₀:=by
  simp [fI,r,hak,hbk]
 have am3:=am0 (adR r) are k
  (ann hak) (ann hbk) (ann hck) (ann hdk)
 change fI r k=0 at am3
 rw [apv] at am3
 linarith
end
end aV
end ai
end Topology
end aL
end
noncomputable section
open scoped Manifold
namespace aL
namespace Topology
namespace ai
open lJ Set
instance acw (S:Type*) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] :
  oM S where
 gd:=by
  intro x y agl adO
  let I:=modelWithCornersEuclideanHalfSpace 2
  let f:=chartAt (EuclideanHalfSpace 2) x
  change f.extend I y∈frontier (f.extend I).target
  have ag7:f.extend I y∈frontier (Set.range I):=by
   exact (o4 I (f:=f) agl).mp adO
  have anX:f.extend I y∈(f.extend I).target:=by
   apply (f.extend I).map_source
   rwa [f.extend_source]
  apply (mem_frontier_iff_notMem_interior anX).2
  intro alM
  have afa:f.extend I y∉interior (Set.range I):=
   (mem_frontier_iff_notMem_interior (aq8 (f y))).1 ag7
  exact afa (f.interior_extend_target_subset_interior_range alM)
def e5 (p:aV.aU):aV.aU:=WithLp.toLp 2 (fun i=>if i=0 then -p i else p i)
def d9 (p:aV.aU):EuclideanHalfSpace 2:=⟨WithLp.toLp 2 (fun i=>if i=0 then |p i| else p i),by simp⟩
lemma vN :
  Continuous d9:=by
 unfold d9;apply af3;apply (PiLp.continuous_toLp 2 _).comp;apply continuous_pi;intro i
 fin_cases i<;>
  simp only [Fin.zero_eta,Fin.isValue,↓reduceIte,Fin.mk_one,one_ne_zero]<;>
  fun_prop
@[simp] theorem adB (p:aV.aU) :
  e5 (e5 p)=p:=by apply PiLp.ext;intro i;fin_cases i<;>simp [e5]
lemma aan (p:aV.aU) :
  ‖(d9 p).1‖=‖p‖:=by rw [av8,av8];congr 1;apply ajN rfl;intro i _;fin_cases i<;>simp [d9]
end ai
end Topology
end aL
end
noncomputable section
open scoped Manifold
open Topology
namespace aL
namespace Topology
namespace ai
namespace aV
open lJ
def fU:Set aU:={v:aU | 0≤v 0}
lemma adS:Continuous fun v:aU=>v 0:=PiLp.continuous_apply (p:=2) (β:=fun _:Fin 2=>ℝ) (0:Fin 2)
lemma wz:IsOpen {v:aU | 0 < v 0}:=isOpen_lt continuous_const adS
section anY
def gf (p:aU) (ε:ℝ) (hε:ε≠0):aU≃ₜaU:=(Homeomorph.addRight (-p)).trans (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε))
variable {p:aU} {ε:ℝ}
lemma ac8 (hε:ε≠0) (v:aU) :gf p ε hε v=ε⁻¹ • (v+-p):=rfl
lemma aew (hε:0 < ε) (v:aU) :
  dist (gf p ε hε.ne' v) 0=ε⁻¹*dist v p:=by rw [ac8,dist_eq_norm,dist_eq_norm,sub_zero,←sub_eq_add_neg,norm_smul,air,abs_inv,abs_of_pos hε]
lemma l8 (hε:0 < ε) {v:aU} :
  gf p ε hε.ne' v∈Metric.ball 0 1↔v∈Metric.ball p ε:=by rw [atb,atb,aew hε,inv_mul_lt_iff₀ hε,mul_one]
lemma qg (hε:0 < ε) {v:aU} :gf p ε hε.ne' v∈Metric.closedBall 0 (1 / 2) ↔
   v∈Metric.closedBall p (ε / 2):=by rw [acg,acg,aew hε,inv_mul_le_iff₀ hε];constructor<;>intro h<;>linarith
lemma se (hε:ε≠0) (v:aU) :
  gf p ε hε v 0=ε⁻¹*(v 0 - p 0):=by rw [ac8,sub_eq_add_neg];simp;ring
lemma mn (hε:0 < ε) (hp:p 0=0) {v:aU} :
  gf p ε hε.ne' v∈fU↔v∈fU:=by
 simp only [fU,atA,se,hp,sub_zero];constructor
 ·intro h;by_contra ajP;rw [not_le] at ajP;nlinarith [inv_pos.mpr hε]
 ·intro h;positivity
end anY
section afP
lemma uA {V:Set aU} (hV:IsOpen V) {z:aU} (aoR:z∈V∩fU) (hz:z∈frontier (V∩fU)) :
  z 0=0:=by
 by_contra fu;have hz0:(0:ℝ)≤z 0:=aoR.2;have qu:0 < z 0:=lt_of_le_of_ne hz0 (ann fu);have alH:IsOpen (V∩{v:aU | 0 < v 0}):=hV.inter wz;have agk:V∩{v:aU | 0 < v 0}⊆V∩fU:=by rintro v ⟨hv,hv0⟩;exact ⟨hv,show (0:ℝ)≤v 0 from le_of_lt hv0⟩
 have asT:z∈interior (V∩fU):=interior_mono agk (alH.subset_interior_iff.mpr subset_rfl ⟨aoR.1,qu⟩);exact (hz.2 asT).elim
end afP
inductive eU where
 | disk
 | oN
deriving DecidableEq
def eU.gS:eU→Set aU
 | .disk=>Metric.ball 0 1
 | .oN=>{x∈Metric.ball 0 1 | 0≤x 0}
def eU.ab8:eU→Set aU
 | .disk=>Metric.closedBall 0 (1 / 2)
 | .oN=>{x∈Metric.closedBall 0 (1 / 2) | 0≤x 0}
structure i9 (S:Type*) [TopologicalSpace S] where
 kind:eU
 domain:Set S
 aex:IsOpen domain
 ab9:domain≃ₜkind.gS
namespace i9
variable {S:Type*} [TopologicalSpace S] (c:i9 S)
def core:Set S:=Subtype.val '' (c.ab9 ⁻¹' {p:c.kind.gS | (p:aU)∈c.kind.ab8})
lemma yW:c.core⊆c.domain:=by rintro x ⟨p,-,rfl⟩;exact p.2
lemma afb {s:S} :
  s∈c.core↔∃ hs:s∈c.domain,((c.ab9 ⟨s,hs⟩:aU)∈c.kind.ab8):=by
 constructor
 ·rintro ⟨y,hy,rfl⟩;exact ⟨y.2,by simpa using hy⟩
 ·rintro ⟨hs,h⟩;exact ⟨⟨s,hs⟩,h,rfl⟩
end i9
section alN
open scoped Manifold
variable (S:Type*) [TopologicalSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
def i9.u5 {S:Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] (c:i9 S):Prop:=
 (c.kind=eU.disk → ∀ y∈c.domain,y∉(modelWithCornersEuclideanHalfSpace 2).boundary S) ∧
 (c.kind=eU.oN → ∀ y (hy:y∈c.domain),y∈(modelWithCornersEuclideanHalfSpace 2).boundary S ↔ ((c.ab9 ⟨y,hy⟩:aU) 0=0))
lemma xS (x:S) :Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target = ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
     (chartAt (EuclideanHalfSpace 2) x).target)∩fU:=by
 have h1:=(chartAt (EuclideanHalfSpace 2) x).extend_target
  (I:=modelWithCornersEuclideanHalfSpace 2)
 have h2:=(chartAt (EuclideanHalfSpace 2) x).extend_target'
  (I:=modelWithCornersEuclideanHalfSpace 2)
 have qt:(modelWithCornersEuclideanHalfSpace 2) ''
   (chartAt (EuclideanHalfSpace 2) x).target =
    Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target:=rfl
 have aa7:Set.range (modelWithCornersEuclideanHalfSpace 2)=fU:=range_modelWithCornersEuclideanHalfSpace 2;rw [←qt,←h2,h1,aa7]
lemma u6 (x:S) (yQ:(0:ℝ) < (((chartAt (EuclideanHalfSpace 2) x) x)).1 0) :Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target ∈
   𝓝 ((((chartAt (EuclideanHalfSpace 2) x) x)).1):=by
 have u7:x∈(chartAt (EuclideanHalfSpace 2) x).source:=mem_chart_source (EuclideanHalfSpace 2) x
 have ajQ:(((chartAt (EuclideanHalfSpace 2) x) x)).1 ∈
   Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target:=⟨_,(chartAt (EuclideanHalfSpace 2) x).map_source u7,rfl⟩
 rw [xS] at ajQ ⊢
 have afc:IsOpen ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
   (chartAt (EuclideanHalfSpace 2) x).target):=
  (chartAt (EuclideanHalfSpace 2) x).open_target.preimage
   (modelWithCornersEuclideanHalfSpace 2).continuous_symm
 have hH:fU ∈
   𝓝 ((((chartAt (EuclideanHalfSpace 2) x) x)).1):=am7 (wz.mem_nhds yQ) fun v hv=>show (0:ℝ)≤v 0 from le_of_lt hv
 exact Filter.inter_mem (afc.mem_nhds ajQ.1) hH
lemma aao (x:S) :Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target ∈
   𝓝[fU] (((chartAt (EuclideanHalfSpace 2) x) x).1):=by
 have u7:x∈(chartAt (EuclideanHalfSpace 2) x).source:=mem_chart_source (EuclideanHalfSpace 2) x
 have ajQ:(((chartAt (EuclideanHalfSpace 2) x) x)).1 ∈
   Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target:=⟨_,(chartAt (EuclideanHalfSpace 2) x).map_source u7,rfl⟩
 rw [xS] at ajQ ⊢
 have afc:IsOpen ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
   (chartAt (EuclideanHalfSpace 2) x).target):=
  (chartAt (EuclideanHalfSpace 2) x).open_target.preimage
   (modelWithCornersEuclideanHalfSpace 2).continuous_symm
 exact mem_nhdsWithin.mpr ⟨_,afc,ajQ.1,subset_rfl⟩
lemma vC (x:S) {y:S} (hy:y∈(chartAt (EuclideanHalfSpace 2) x).source) (ajR:y∈(modelWithCornersEuclideanHalfSpace 2).boundary S) :
  (((chartAt (EuclideanHalfSpace 2) x) y)).1 0=0:=by
 have arf:=oM.gd
  (S:=S) x hy ajR
 have jY:((chartAt (EuclideanHalfSpace 2) x).extend
   (modelWithCornersEuclideanHalfSpace 2)) y ∈
    ((chartAt (EuclideanHalfSpace 2) x).extend
     (modelWithCornersEuclideanHalfSpace 2)).target:=by apply PartialEquiv.map_source;rw [(chartAt (EuclideanHalfSpace 2) x).extend_source (I:=modelWithCornersEuclideanHalfSpace 2)];exact hy
 have alO:((chartAt (EuclideanHalfSpace 2) x).extend
   (modelWithCornersEuclideanHalfSpace 2)).target =
    ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
     (chartAt (EuclideanHalfSpace 2) x).target)∩fU:=by rw [(chartAt (EuclideanHalfSpace 2) x).extend_target (I:=modelWithCornersEuclideanHalfSpace 2),range_modelWithCornersEuclideanHalfSpace];rfl
 have afc:IsOpen ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
   (chartAt (EuclideanHalfSpace 2) x).target):=
  (chartAt (EuclideanHalfSpace 2) x).open_target.preimage
   (modelWithCornersEuclideanHalfSpace 2).continuous_symm
 rw [alO] at jY arf;exact uA afc jY arf
lemma wA (x:S) (yQ:(0:ℝ) < (((chartAt (EuclideanHalfSpace 2) x) x)).1 0) :
  ∃ c:i9 S,c.u5∧c.core∈𝓝 x:=by
 classical
 have u7:x∈(chartAt (EuclideanHalfSpace 2) x).source:=
  mem_chart_source (EuclideanHalfSpace 2) x
 obtain ⟨ε,hε,yO⟩:=Metric.mem_nhds_iff.mp
  (Filter.inter_mem (u6 S x yQ) (wz.mem_nhds yQ))
 set pt:aU:=(((chartAt (EuclideanHalfSpace 2) x) x)).1
  with arh
 set domain:Set S:=(chartAt (EuclideanHalfSpace 2) x).source ∩
   (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt ε) with apw
 have agq:IsOpen domain:=
  (chartAt (EuclideanHalfSpace 2) x).isOpen_inter_preimage
   (ate.preimage continuous_subtype_val)
 have ye:domain⊆(chartAt (EuclideanHalfSpace 2) x).source:=awe
 set f:domain→aU:=fun y=>
  gf pt ε hε.ne'
   (((chartAt (EuclideanHalfSpace 2) x) y.1)).1 with ag8
 have ajS:Topology.IsEmbedding f:=by
  have hcomp:=((gf pt ε hε.ne').isEmbedding.comp
   (aoB.comp (aoB.comp ((chartAt (EuclideanHalfSpace 2) x).toHomeomorphSourceTarget.isEmbedding.comp (avj ye)))))
  convert hcomp using 1
  funext y
  simp [ag8,Function.comp]
 have aa7:Set.range f=Metric.ball 0 1:=by
  ext w
  constructor
  ·rintro ⟨y,rfl⟩
   exact (l8 hε).mpr y.2.2
  ·intro hw
   have hv:gf pt ε hε.ne' ((gf pt ε hε.ne').symm w)∈Metric.ball 0 1:=by
    rw [afk]
    exact hw
   have afd:(gf pt ε hε.ne').symm w∈Metric.ball pt ε:=
    (l8 hε).mp hv
   obtain ⟨⟨u,yX,afe⟩,-⟩:=yO afd
   have aff:(chartAt (EuclideanHalfSpace 2) x).symm u ∈
     (chartAt (EuclideanHalfSpace 2) x).source:=
    (chartAt (EuclideanHalfSpace 2) x).map_target yX
   have afg:(chartAt (EuclideanHalfSpace 2) x)
     ((chartAt (EuclideanHalfSpace 2) x).symm u)=u:=
    (chartAt (EuclideanHalfSpace 2) x).right_inv yX
   have ajT:(chartAt (EuclideanHalfSpace 2) x).symm u∈domain:=by
    refine ⟨aff,?_⟩
    change ((chartAt (EuclideanHalfSpace 2) x) ((chartAt (EuclideanHalfSpace 2) x).symm u):EuclideanHalfSpace 2) ∈
      Subtype.val ⁻¹' Metric.ball pt ε
    rw [afg]
    change u.1∈Metric.ball pt ε
    rw [afe]
    exact afd
   refine ⟨⟨_,ajT⟩,?_⟩
   change gf pt ε hε.ne'
    (((chartAt (EuclideanHalfSpace 2) x) ((chartAt (EuclideanHalfSpace 2) x).symm u))).1=w
   rw [afg,afe]
   exact (gf pt ε hε.ne').apply_symm_apply w
 refine ⟨⟨eU.disk,domain,agq,ajS.toHomeomorph.trans (Homeomorph.setCongr aa7)⟩,⟨?_,?_⟩,?_⟩
 ·
  intro _ y adT ajR
  have h0:=vC S x (ye adT) ajR
  obtain ⟨-,qu⟩:=yO adT.2
  exact absurd h0 (ne_of_gt qu)
 ·
  intro hk
  simp at hk
 ·
  have ajU:IsOpen ((chartAt (EuclideanHalfSpace 2) x).source ∩
    (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt (ε / 2))):=
   (chartAt (EuclideanHalfSpace 2) x).isOpen_inter_preimage
    (ate.preimage continuous_subtype_val)
  have hxN:x∈(chartAt (EuclideanHalfSpace 2) x).source ∩
    (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt (ε / 2)):=by
   refine ⟨u7,?_⟩
   change pt∈Metric.ball pt (ε / 2)
   exact aws (by positivity)
  refine am7 (ajU.mem_nhds hxN) ?_
  intro s hs
  rw [i9.afb]
  have ag9:s∈domain:=
   ⟨hs.1,avX (by linarith) hs.2⟩
  refine ⟨ag9,?_⟩
  change f ⟨s,ag9⟩∈eU.disk.ab8
  exact (qg hε).mpr (avq hs.2)
lemma vO (x:S) (yQ:(((chartAt (EuclideanHalfSpace 2) x) x)).1 0=0) :
  ∃ c:i9 S,c.u5∧c.core∈𝓝 x:=by
 classical
 have u7:x∈(chartAt (EuclideanHalfSpace 2) x).source:=
  mem_chart_source (EuclideanHalfSpace 2) x
 obtain ⟨ε,hε,yO⟩:=Metric.mem_nhdsWithin_iff.mp (aao S x)
 set pt:aU:=(((chartAt (EuclideanHalfSpace 2) x) x)).1
  with arh
 set domain:Set S:=(chartAt (EuclideanHalfSpace 2) x).source ∩
   (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt ε) with apw
 have agq:IsOpen domain:=
  (chartAt (EuclideanHalfSpace 2) x).isOpen_inter_preimage
   (ate.preimage continuous_subtype_val)
 have ye:domain⊆(chartAt (EuclideanHalfSpace 2) x).source:=awe
 set f:domain→aU:=fun y=>
  gf pt ε hε.ne'
   (((chartAt (EuclideanHalfSpace 2) x) y.1)).1 with ag8
 have ajS:Topology.IsEmbedding f:=by
  have hcomp:=((gf pt ε hε.ne').isEmbedding.comp
   (aoB.comp (aoB.comp ((chartAt (EuclideanHalfSpace 2) x).toHomeomorphSourceTarget.isEmbedding.comp (avj ye)))))
  convert hcomp using 1
  funext y
  simp [ag8,Function.comp]
 have aa7:Set.range f=eU.oN.gS:=by
  ext w
  constructor
  ·rintro ⟨y,rfl⟩
   refine ⟨(l8 hε).mpr y.2.2,?_⟩
   have hyH:(((chartAt (EuclideanHalfSpace 2) x) y.1)).1 ∈
     fU:=
    ((chartAt (EuclideanHalfSpace 2) x) y.1).2
   exact (mn hε yQ).mpr hyH
  ·rintro ⟨hw1,hw0⟩
   have hv:gf pt ε hε.ne' ((gf pt ε hε.ne').symm w)=w:=
    (gf pt ε hε.ne').apply_symm_apply w
   have afd:(gf pt ε hε.ne').symm w∈Metric.ball pt ε:=by
    apply (l8 hε).mp
    rw [hv]
    exact hw1
   have hvH:(gf pt ε hε.ne').symm w∈fU:=by
    apply (mn hε yQ).mp
    rw [hv]
    exact hw0
   obtain ⟨u,yX,afe⟩:=yO ⟨afd,hvH⟩
   have aff:(chartAt (EuclideanHalfSpace 2) x).symm u ∈
     (chartAt (EuclideanHalfSpace 2) x).source:=
    (chartAt (EuclideanHalfSpace 2) x).map_target yX
   have afg:(chartAt (EuclideanHalfSpace 2) x)
     ((chartAt (EuclideanHalfSpace 2) x).symm u)=u:=
    (chartAt (EuclideanHalfSpace 2) x).right_inv yX
   have ajT:(chartAt (EuclideanHalfSpace 2) x).symm u∈domain:=by
    refine ⟨aff,?_⟩
    change ((chartAt (EuclideanHalfSpace 2) x) ((chartAt (EuclideanHalfSpace 2) x).symm u):EuclideanHalfSpace 2) ∈
      Subtype.val ⁻¹' Metric.ball pt ε
    rw [afg]
    change u.1∈Metric.ball pt ε
    rw [afe]
    exact afd
   refine ⟨⟨_,ajT⟩,?_⟩
   change gf pt ε hε.ne'
    (((chartAt (EuclideanHalfSpace 2) x) ((chartAt (EuclideanHalfSpace 2) x).symm u))).1=w
   rw [afg,afe]
   exact (gf pt ε hε.ne').apply_symm_apply w
 refine ⟨⟨eU.oN,domain,agq,ajS.toHomeomorph.trans (Homeomorph.setCongr aa7)⟩,⟨?_,?_⟩,?_⟩
 ·
  intro hk
  simp at hk
 ·
  intro _ y adT
  constructor
  ·intro ajR
   have h0:=vC S x (ye adT) ajR
   change (f ⟨y,adT⟩) 0=0
   rw [ag8]
   simp only [se,yQ,sub_zero]
   rw [h0]
   ring
  ·intro aje
   have h0 :
     (((chartAt (EuclideanHalfSpace 2) x) y)).1 0=0:=by
    change (f ⟨y,adT⟩) 0=0 at aje
    rw [ag8] at aje
    simp only [se,yQ,sub_zero] at aje
    exact (mul_eq_zero.mp aje).resolve_left (inv_ne_zero hε.ne')
   apply
    (o4 (M:=S) (modelWithCornersEuclideanHalfSpace 2) (f:=chartAt (EuclideanHalfSpace 2) x) (ye adT)).mpr
   rw [frontier_range_modelWithCornersEuclideanHalfSpace]
   exact h0.symm
 ·
  have ajU:IsOpen ((chartAt (EuclideanHalfSpace 2) x).source ∩
    (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt (ε / 2))):=
   (chartAt (EuclideanHalfSpace 2) x).isOpen_inter_preimage
    (ate.preimage continuous_subtype_val)
  have hxN:x∈(chartAt (EuclideanHalfSpace 2) x).source ∩
    (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt (ε / 2)):=by
   refine ⟨u7,?_⟩
   change pt∈Metric.ball pt (ε / 2)
   exact aws (by positivity)
  refine am7 (ajU.mem_nhds hxN) ?_
  intro s hs
  rw [i9.afb]
  have ag9:s∈domain:=
   ⟨hs.1,avX (by linarith) hs.2⟩
  refine ⟨ag9,?_⟩
  change f ⟨s,ag9⟩∈eU.oN.ab8
  refine ⟨(qg hε).mpr (avq hs.2),?_⟩
  have hsH:(((chartAt (EuclideanHalfSpace 2) x) s)).1 ∈
    fU:=
   ((chartAt (EuclideanHalfSpace 2) x) s).2
  exact (mn hε yQ).mpr hsH
lemma nP (x:S) :
  ∃ c:i9 S,c.u5∧c.core∈𝓝 x:=by
 rcases lt_or_eq_of_le
   (((chartAt (EuclideanHalfSpace 2) x) x:EuclideanHalfSpace 2)).2 with h | h
 ·exact wA S x h
 ·exact vO S x h.symm
end alN
end aV
end ai
end Topology
end aL
end
noncomputable section
open Set Topology
namespace aL
namespace Topology
namespace ai
namespace aV
def g4 :
  eU.disk.gS→eU.oN.gS:=
 fun p=>⟨(d9 p).1,by
  constructor
  ·have hp:(p:aU)∈Metric.ball 0 1:=by exact p.2
   simpa only [atb,dist_zero_right,aan] using hp
  ·exact (d9 p).2⟩
lemma xo:Continuous g4:=by
 apply af3
 exact continuous_subtype_val.comp
  (vN.comp continuous_subtype_val)
lemma tT (s:Set eU.oN.gS) (hs:s.Finite) :
  (g4 ⁻¹' s).Finite:=by
 apply hs.preimage';intro q hq;let candidates:Set aU:={q.1,e5 q.1};have akK:candidates.Finite:=by exact (awt _).insert _
 have ahP :
   ((Subtype.val:eU.disk.gS→aU) ⁻¹' candidates).Finite:=asf atH.injOn akK
 apply ahP.subset;intro p hp;change g4 p=q at hp;have qt:(d9 (p:aU)).1=(q:aU):=congrArg Subtype.val hp;have h0:|(p:aU) 0|=(q:aU) 0:=by simpa [d9] using congrArg (fun z:aU=>z 0) qt
 have h1:(p:aU) 1=(q:aU) 1:=by simpa [d9] using congrArg (fun z:aU=>z 1) qt
 have hq0:0≤(q:aU) 0:=q.2.2;rcases (abs_eq hq0).mp h0 with qu | ajP
 ·change (p:aU)∈candidates;exact Set.mem_insert_iff.mpr (Or.inl (ae3 qu h1))
 ·change (p:aU)∈candidates;apply Set.mem_insert_iff.mpr;right;apply awg.mpr;apply ae3
  ·simpa [e5] using ajP
  ·simpa [e5] using h1
lemma xp :
  Function.Surjective g4:=by
 intro q
 let p:eU.disk.gS:=⟨q.1,by
  simpa [eU.gS] using q.2.1⟩
 refine ⟨p,aa5 ?_⟩;apply ae3
 ·simp [g4,d9,abs_of_nonneg q.2.2,p]
 ·simp [g4,d9,p]
lemma k8 (s:Set eU.disk.gS) (hs:s.Finite) :
  IsPathConnected sᶜ:=by
 let e:aU≃ₜeU.disk.gS:=Homeomorph.unitBall;rw [←e.isPathConnected_preimage];rw [preimage_compl];apply Set.Countable.isPathConnected_compl_of_one_lt_rank
 ·apply Module.one_lt_rank_of_one_lt_finrank;simp [aU]
 ·exact (asf e.injective.injOn hs).countable
lemma pJ (s:Set eU.oN.gS) (hs:s.Finite) :
  IsPathConnected sᶜ:=by
 have ahO:(g4 ⁻¹' s).Finite:=tT s hs
 have os :
   IsPathConnected ((g4 ⁻¹' s)ᶜ):=k8 _ ahO
 have oq:=os.image xo;rw [←preimage_compl,Set.image_preimage_eq _ xp] at oq;exact oq
lemma eU.yf (k:eU) (s:Set k.gS) (hs:s.Finite) :
  IsPathConnected sᶜ:=by
 cases k with
 | disk=>exact k8 s hs
 | oN=>exact pJ s hs
namespace i9
variable {S:Type*} [TopologicalSpace S] (c:i9 S)
lemma sf (s:Set c.domain) (hs:s.Finite) :
  IsPathConnected sᶜ:=by
 let t:Set c.kind.gS:=c.ab9.symm ⁻¹' s
 have ht:t.Finite:=
  asf c.ab9.symm.injective.injOn hs
 have arj:IsPathConnected tᶜ:=
  c.kind.yf t ht
 have ahO:IsPathConnected (c.ab9 ⁻¹' tᶜ):=
  c.ab9.isPathConnected_preimage.mpr arj
 have heq:c.ab9 ⁻¹' t=s:=by
  ext x
  simp [t]
 rw [preimage_compl,heq] at ahO
 exact ahO
lemma mC (s:Set S) (hs:s.Finite) :
  IsPathConnected (c.domain \ s):=by let t:Set c.domain:=(Subtype.val:c.domain→S) ⁻¹' s;have ht:t.Finite:=asf atH.injOn hs;have os:IsPathConnected tᶜ:=c.sf t ht;have oq:=os.image continuous_subtype_val;convert oq using 1;ext x;simp [t]
end i9
lemma na {S:Type*} [TopologicalSpace S] [T1Space S] [ConnectedSpace S] {F:Set S} (hF:F.Finite) (uB:∀ p∈F,∃ U:Set S,IsOpen U∧p∈U∧IsPathConnected (U \ F)) :
  IsConnected Fᶜ:=by
 classical
 by_cases ak7:F=∅
 ·simpa [ak7] using
   (isConnected_univ:IsConnected (Set.univ:Set S))
 have ahQ:Fᶜ.Nonempty:=by
  obtain ⟨p,hpF⟩:=Set.nonempty_iff_ne_empty.mpr ak7
  obtain ⟨U,_hUopen,_hpU,os⟩:=uB p hpF
  obtain ⟨x,_hxU,hxF⟩:=os.nonempty
  exact ⟨x,hxF⟩
 refine ⟨ahQ,?_⟩
 intro u v hu hv ajV aub auc
 by_contra aaX
 let A:Set S:=Fᶜ∩u
 let B:Set S:=Fᶜ∩v
 have ajW:IsOpen A:=hF.isClosed.isOpen_compl.inter hu
 have ajX:IsOpen B:=hF.isClosed.isOpen_compl.inter hv
 have yg:Fᶜ⊆A∪B:=by
  intro x hx
  rcases ajV hx with hxu | hxv
  ·exact Or.inl ⟨hx,hxu⟩
  ·exact Or.inr ⟨hx,hxv⟩
 have acx:Disjoint A B:=by
  rw [atk]
  intro x vD wB
  exact aaX ⟨x,vD.1,vD.2,wB.2⟩
 choose U arl hpU ajY using
  fun p:F↦uB p.1 p.2
 have asU (p:F) :
   U p \ F⊆A∨U p \ F⊆B:=by
  obtain ⟨x,hx⟩:=(ajY p).nonempty
  rcases yg hx.2 with vD | wB
  ·left
   exact (ajY p).isConnected.isPreconnected.subset_left_of_subset_union
    ajW ajX acx
    (fun _ hy↦yg hy.2) ⟨x,hx,vD⟩
  ·right
   exact (ajY p).isConnected.isPreconnected.subset_right_of_subset_union
    ajW ajX acx
    (fun _ hy↦yg hy.2) ⟨x,hx,wB⟩
 let Left (p:F):Prop:=U p \ F⊆A
 have jj (p:F) (hp:¬Left p) :
   U p \ F⊆B:=
  (asU p).resolve_left hp
 let W (p:F):Set S:=U p \ (F \ {p.1})
 have ag3 (p:F):IsOpen (W p):=by
  exact (arl p).inter (hF.sdiff |>.isClosed.isOpen_compl)
 have hpW (p:F):p.1∈W p:=by
  refine ⟨hpU p,?_⟩
  rintro ⟨_,aud⟩
  exact aud rfl
 have qh (p:F) {x:S}
   (hxW:x∈W p) (hxF:x∈F) :
   x=p.1:=by
  by_contra hxp
  apply hxW.2
  exact ⟨hxF,by simpa using hxp⟩
 let L:Set S:={x | ∃ p:F,Left p∧x=p.1}
 let R:Set S:={x | ∃ p:F,¬Left p∧x=p.1}
 let A':Set S:=A∪L
 let B':Set S:=B∪R
 have apx:IsOpen A':=by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rcases hx with vD | ⟨p,uC,rfl⟩
  ·exact ⟨A,atF,ajW,vD⟩
  ·refine ⟨W p,?_,ag3 p,hpW p⟩
   intro y hyW
   by_cases hyF:y∈F
   ·right
    exact ⟨p,uC,qh p hyW hyF⟩
   ·left
    exact uC ⟨hyW.1,hyF⟩
 have apy:IsOpen B':=by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rcases hx with wB | ⟨p,uC,rfl⟩
  ·exact ⟨B,atF,ajX,wB⟩
  ·refine ⟨W p,?_,ag3 p,hpW p⟩
   intro y hyW
   by_cases hyF:y∈F
   ·right
    exact ⟨p,uC,qh p hyW hyF⟩
   ·left
    exact jj p uC ⟨hyW.1,hyF⟩
 have aiP:Disjoint A' B':=by
  rw [atk]
  intro x anZ alP
  rcases anZ with vD | ⟨p,uC,hp⟩
  ·rcases alP with wB | ⟨q,_hqLeft,hq⟩
   ·exact atk.mp acx vD wB
   ·exact vD.1 (hq▸q.2)
  ·rcases alP with wB | ⟨q,arm,hq⟩
   ·exact wB.1 (hp▸p.2)
   ·apply arm
    have hpq:p=q:=by
     apply aa5
     exact hp.symm.trans hq
    simpa [hpq] using uC
 have alQ:(Set.univ:Set S)⊆A'∪B':=by
  intro x _
  by_cases hxF:x∈F
  ·let p:F:=⟨x,hxF⟩
   by_cases uC:Left p
   ·exact Or.inl (Or.inr ⟨p,uC,rfl⟩)
   ·exact Or.inr (Or.inr ⟨p,uC,rfl⟩)
  ·rcases yg hxF with vD | wB
   ·exact Or.inl (Or.inl vD)
   ·exact Or.inr (Or.inl wB)
 have asV:((Set.univ:Set S)∩A').Nonempty:=by
  obtain ⟨x,hxF,hxu⟩:=aub
  exact ⟨x,arJ x,Or.inl ⟨hxF,hxu⟩⟩
 have asW:((Set.univ:Set S)∩B').Nonempty:=by
  obtain ⟨x,hxF,hxv⟩:=auc
  exact ⟨x,arJ x,Or.inl ⟨hxF,hxv⟩⟩
 obtain ⟨x,_,anZ,alP⟩:=isPreconnected_univ
  A' B' apx apy alQ asV asW
 exact atk.mp aiP anZ alP
lemma u8 {S:Type*} [TopologicalSpace S] [T1Space S] [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F:Set S} (hF:F.Finite) :
  IsConnected Fᶜ:=by apply na hF;intro p hpF;obtain ⟨c,_hfaithful,alR⟩:=nP S p;refine ⟨c.domain,c.aex,?_,c.mC F hF⟩;exact c.yW (mem_of_mem_nhds alR)
end aV
end ai
end Topology
end aL
end
noncomputable section
open scoped Manifold
namespace aL
namespace Topology
namespace ai
namespace bG
variable {Vertex:Type*} [DecidableEq Vertex]
def qO (faces:Finset (Finset Vertex)) (root:Face faces) (t:Finset Vertex):Prop:=
 ∃ ht:t∈faces,
  Relation.ReflTransGen (cU faces) root ⟨t,ht⟩
omit [DecidableEq Vertex] in
lemma py {faces:Finset (Finset Vertex)} (root f:Face faces) :qO faces root f.1 ↔
   Relation.ReflTransGen (cU faces) root f:=by
 constructor
 ·rintro ⟨hf,os⟩;simpa only [Subtype.coe_eta] using os
 ·intro os;exact ⟨f.2,os⟩
omit [DecidableEq Vertex] in
lemma afh {faces:Finset (Finset Vertex)} (root:Face faces) :qO faces root root.1:=(py root root).2 Relation.ReflTransGen.refl
omit [DecidableEq Vertex] in
lemma qv {faces:Finset (Finset Vertex)} (root f g:Face faces) (hf:qO faces root f.1) (hg:¬qO faces root g.1) :
  ¬cU faces f g:=by intro bJ;apply hg;have os:Relation.ReflTransGen (cU faces) root f:=(py root f).1 hf;have arn:Relation.ReflTransGen (cU faces) root g:=Relation.ReflTransGen.tail os bJ;exact (py root g).2 arn
end bG
namespace aV
namespace dL
variable {S:Type*} [TopologicalSpace S] (T:dL S)
lemma tU [T2Space S] [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] (apz:T.support=Set.univ) :
  bG.rA T.faces:=by
 classical
 by_contra ajZ
 simp only [bG.rA,not_forall] at ajZ
 obtain ⟨root,other,aro⟩:=ajZ
 let l9:Finset T.Vertex→Prop:=
  bG.qO T.faces root
 let A:Set S:=(T.eI l9).support
 let B:Set S:=(T.eI fun t↦¬l9 t).support
 let vertices:Set S:=
  Set.range fun v:T.aA.hK ↦
   T.embed (T.aA.c6 v)
 have agr:IsClosed A:=
  (T.eI l9).js.isClosed
 have ags:IsClosed B:=
  (T.eI fun t↦¬l9 t).js.isClosed
 have aha:vertices.Finite:=
  Set.finite_range _
 have yg:(Set.univ:Set S)⊆A∪B:=by
  intro x _
  have ae7:x∈T.support:=by
   rw [apz]
   exact arJ x
  obtain ⟨z,rfl⟩:=ae7
  rcases z.2.2 with ⟨t,ht,hzt⟩
  by_cases ahb:l9 t
  ·left
   change T.embed z∈(T.eI l9).support
   rw [T.iJ]
   exact ⟨z,⟨t,ht,ahb,hzt⟩,rfl⟩
  ·right
   change T.embed z∈(T.eI fun t↦¬l9 t).support
   rw [T.iJ]
   exact ⟨z,⟨t,ht,ahb,hzt⟩,rfl⟩
 have agt:A∩B⊆vertices:=by
  rintro x ⟨vD,wB⟩
  change x∈(T.eI l9).support at vD
  rw [T.iJ] at vD
  change x∈(T.eI fun t↦¬l9 t).support at wB
  rw [T.iJ] at wB
  rcases vD with ⟨a,⟨f,hf,ahR,haf⟩,hax⟩
  rcases wB with ⟨b,⟨g,hg,alS,hbg⟩,hbx⟩
  have hab:a=b:=
   T.isEmbedding.injective (hax.trans hbx.symm)
  subst b
  let alT:bG.Face T.faces:=⟨f,hf⟩
  let alU:bG.Face T.faces:=⟨g,hg⟩
  have aj0 :
    ¬bG.cU T.faces alT alU:=
   bG.qv
    root alT alU ahR alS
  have rz:(f∩g).card≤1:=by
   simpa [alT,alU] using
    bG.rN aj0
  have apA :
    a∈T.aA.b4 (f∩g):=by
   rw [←T.aA.pw f g]
   exact ⟨haf,hbg⟩
  obtain ⟨v,hav⟩:=
   T.aA.eM
    (⟨f,hf⟩:T.aA.Face)
    ahd rz apA
  refine ⟨v,?_⟩
  exact (congrArg T.embed hav.symm).trans hax
 have ahS:¬l9 other.1:=by
  intro ahb
  apply aro
  exact (bG.py root other).1 ahb
 let s4:S:=
  T.embed (T.aA.lz (⟨root.1,root.2⟩:T.aA.Face))
 let ra:S:=
  T.embed (T.aA.lz (⟨other.1,other.2⟩:T.aA.Face))
 have aj1:s4∈A:=by
  change s4∈(T.eI l9).support
  rw [T.iJ]
  refine ⟨T.aA.lz (⟨root.1,root.2⟩:T.aA.Face),?_,rfl⟩
  refine ⟨root.1,root.2,?_,T.aA.mm (⟨root.1,root.2⟩:T.aA.Face)⟩
  exact bG.afh root
 have aiQ:ra∈B:=by
  change ra∈(T.eI fun t↦¬l9 t).support
  rw [T.iJ]
  refine ⟨T.aA.lz (⟨other.1,other.2⟩:T.aA.Face),?_,rfl⟩
  exact ⟨other.1,other.2,ahS,T.aA.mm (⟨other.1,other.2⟩:T.aA.Face)⟩
 have uD:s4∈verticesᶜ:=by
  rintro ⟨v,hv⟩
  apply T.aA.rD
   (⟨root.1,root.2⟩:T.aA.Face) v
  apply T.isEmbedding.injective
  simpa [s4] using hv.symm
 have tx:ra∈verticesᶜ:=by
  rintro ⟨v,hv⟩
  apply T.aA.rD
   (⟨other.1,other.2⟩:T.aA.Face) v
  apply T.isEmbedding.injective
  simpa [ra] using hv.symm
 have ahc:s4∈Bᶜ:=by
  intro arp
  exact uD (agt ⟨aj1,arp⟩)
 have agu:ra∈Aᶜ:=by
  intro apB
  exact tx (agt ⟨apB,aiQ⟩)
 have ajV:verticesᶜ⊆Bᶜ∪Aᶜ:=by
  intro x alV
  by_cases vD:x∈A
  ·left
   intro wB
   exact alV (agt ⟨vD,wB⟩)
  ·exact Or.inr vD
 have aiR:(verticesᶜ∩Bᶜ).Nonempty:=
  ⟨s4,uD,ahc⟩
 have ahT:(verticesᶜ∩Aᶜ).Nonempty:=
  ⟨ra,tx,agu⟩
 obtain ⟨x,_hxVertices,arq,ars⟩:=
  (u8 aha).isPreconnected
   Bᶜ Aᶜ ags.isOpen_compl agr.isOpen_compl
   ajV aiR ahT
 rcases yg (arJ x) with vD | wB
 ·exact ars vD
 ·exact arq wB
end dL
end aV
namespace bn
variable {S:Type*} [TopologicalSpace S] (T:bn S)
lemma ac9
  [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] :
  bG.rA T.faces:=by
 letI:T2Space S:=T.t2Space
 let P:aV.dL S:={
  Vertex:=T.Vertex
  faces:=T.faces
  f0:=T.f0
  embed:=T.homeo
  isEmbedding:=T.homeo.isEmbedding}
 have agv:P.support=Set.univ:=Set.range_eq_univ.mpr T.homeo.surjective;exact P.tU agv
lemma agw
  [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] :
  T.lg:=by
 refine {
  sX:=T.sX
  k7:=?_
  pC:=T.ac9}
 intro e he;have yV:e.card=2:=by change e∈T.edges at he;exact T.jr he
 exact aV.tS
  T.faces T.f0 T.homeo T.homeo.isEmbedding e yV
end bn
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
inductive a9 (α:Type*) where
 | pos:α→a9 α
 | neg:α→a9 α
deriving DecidableEq,Fintype
namespace a9
def edge {α:Type*}:a9 α→α
 | pos e=>e
 | neg e=>e
def flip {α:Type*}:a9 α→a9 α
 | pos e=>neg e
 | neg e=>pos e
@[simp] theorem flip_flip {α:Type*} (e:a9 α):flip (flip e)=e:=by cases e<;>rfl
end a9
structure au.Valid
  (Vertex Edge Triangle:Type*) [DecidableEq Vertex]
  (nn:Edge→Finset Vertex)
  (np:Triangle→Finset Vertex)
  (hJ iz:Edge→Vertex)
  (aM:Triangle→List (a9 Edge)):Prop where
 r6:∀ e:Edge,(nn e).card=2
 hY:∀ t:Triangle,(np t).card=3
 x8:∀ e:Edge,hJ e∈nn e
 x9:∀ e:Edge,iz e∈nn e
 iR:∀ e:Edge,hJ e≠iz e
 xq :
  ∀ t:Triangle,∀ oe∈aM t,
   nn oe.edge⊆np t
structure au (S:Type*) [TopologicalSpace S] where
 Vertex:Type
 Edge:Type
 Triangle:Type
 d1:Fintype Vertex
 dv:DecidableEq Vertex
 af5:Fintype Edge
 aca:Fintype Triangle
 bc:Type
 ada:TopologicalSpace bc
 nn:Edge→Finset Vertex
 np:Triangle→Finset Vertex
 hJ:Edge→Vertex
 iz:Edge→Vertex
 aM:Triangle→List (a9 Edge)
 ahU:Edge→Prop
 acy :
  au.Valid Vertex Edge Triangle nn np
   hJ iz aM
 afQ:Nonempty (bc≃ₜS)
instance au.aoT {S:Type*} [TopologicalSpace S] (T:au S):TopologicalSpace T.bc:=T.ada
instance au.pD {S:Type*} [TopologicalSpace S] (T:au S):Fintype T.Vertex:=T.d1
instance au.j5 {S:Type*} [TopologicalSpace S] (T:au S):DecidableEq T.Vertex:=T.dv
instance au.art {S:Type*} [TopologicalSpace S] (T:au S):Fintype T.Edge:=T.af5
instance au.an0 {S:Type*} [TopologicalSpace S] (T:au S):Fintype T.Triangle:=T.aca
namespace au
abbrev cr {S:Type*} [TopologicalSpace S] (T:au S):=Σ t:T.Triangle,Fin (T.aM t).length
namespace cr
def sg {S:Type*} [TopologicalSpace S] {T:au S} (o:T.cr):a9 T.Edge:=(T.aM o.1).get o.2
def edge {S:Type*} [TopologicalSpace S] {T:au S} (o:T.cr):T.Edge:=o.sg.edge
end cr
def u9 {S:Type*} [TopologicalSpace S] (T:au S) (f g:T.Triangle):Prop:=∃ df∈T.aM f,∃ dg∈T.aM g,df.edge=dg.edge
structure mL {S:Type*} [TopologicalSpace S]
  (T:au S):Prop where
 tV:Nonempty T.Triangle
 qP :
  ∀ f g,(T.aM f).IsRotated (T.aM g) → f = g
 aio:∀ e,∃ o:T.cr,o.edge = e
 k7 :
  ∀ e (o₀ o₁ o₂:T.cr),
   o₀.edge = e → o₁.edge = e → o₂.edge = e →
    o₀ = o₁ ∨ o₀ = o₂ ∨ o₁ = o₂
 pC :
  ∀ f g,Relation.ReflTransGen T.u9 f g
end au
namespace bn
variable {S:Type*} [TopologicalSpace S] (T:bn S)
abbrev aA:aV.a7 where
 Vertex:=T.Vertex
 faces:=T.faces
 f0:=T.f0
@[simp] theorem z8:T.aA.faces=T.faces:=rfl
def iS:a9 T.Edge→T.Vertex
 | a9.pos e=>T.hJ e
 | a9.neg e=>T.iz e
def iT:a9 T.Edge→T.Vertex
 | a9.pos e=>T.iz e
 | a9.neg e=>T.hJ e
def eD (t:T.Triangle) (i:ZMod 3) :a9 T.Edge:=
 let e:=T.aA.gb t i
 if T.hJ e=T.aA.cZ t i then
  a9.pos e
 else
  a9.neg e
@[simp] theorem j7 (t:T.Triangle) (i:ZMod 3) :
  (T.eD t i).edge=T.aA.gb t i:=by rw [eD];split_ifs<;>rfl
@[simp] theorem abF (t:T.Triangle) (i:ZMod 3) :
  T.iS (T.eD t i) =
   T.aA.cZ t i:=by
 rw [eD];split_ifs with h
 ·exact h
 ·rcases T.aA.nU t i with aa8 | aa9
  ·exact (h aa8.1).elim
  ·exact aa9.2
@[simp] theorem abG (t:T.Triangle) (i:ZMod 3) :
  T.iT (T.eD t i) =
   T.aA.cZ t (i+1):=by
 rw [eD];split_ifs with h
 ·rcases T.aA.nU t i with aa8 | aa9
  ·exact aa8.2
  ·exact (T.aA.lI t i
    (h.symm.trans aa9.1)).elim
 ·rcases T.aA.nU t i with aa8 | aa9
  ·exact (h aa8.1).elim
  ·exact aa9.1
def aM (t:T.Triangle):List (a9 T.Edge):=List.ofFn fun i:Fin 3=>T.eD t (ZMod.finEquiv 3 i)
@[simp] theorem fw (t:T.Triangle) :
  (T.aM t).length=3:=by simp [aM]
lemma wC (t:T.Triangle) (i:Fin (T.aM t).length) :(T.aM t).get i = T.eD t
    (ZMod.finEquiv 3 (Fin.cast (T.fw t) i)):=by unfold aM;exact List.get_ofFn _ _
lemma rF (t:T.Triangle) (i:Fin (T.aM t).length) :((T.aM t).get i).edge = T.aA.gb t
    (ZMod.finEquiv 3 (Fin.cast (T.fw t) i)):=by rw [T.wC];exact T.j7 _ _
lemma e6 {t:T.Triangle} {oe:a9 T.Edge}
  (hoe:oe∈T.aM t):oe.edge.1⊆t.1:=by rw [aM,List.mem_ofFn'] at hoe;rcases hoe with ⟨i,rfl⟩;rw [T.j7];exact T.aA.adJ t (ZMod.finEquiv 3 i)
lemma dI (t:T.Triangle) (e:T.Edge) :
  e∈(T.aM t).map a9.edge↔e.1⊆t.1:=by
 constructor
 ·rw [af4];rintro ⟨oe,hoe,rfl⟩;exact T.e6 hoe
 ·intro he;obtain ⟨i,hi⟩:=T.aA.lj t e he
  have jY:T.eD t i∈T.aM t:=by
   rw [aM,List.mem_ofFn'];refine ⟨(ZMod.finEquiv 3).symm i,?_⟩
   exact congrArg (T.eD t)
    ((ZMod.finEquiv 3).apply_symm_apply i)
  rw [af4];refine ⟨T.eD t i,jY,?_⟩;rw [T.j7,hi]
lemma s5 (t:T.Triangle) :
  Function.Injective fun i:Fin (T.aM t).length=>((T.aM t).get i).edge:=by
 intro i j hij
 change ((T.aM t).get i).edge =
  ((T.aM t).get j).edge at hij
 rw [T.rF,T.rF] at hij
 have hz:ZMod.finEquiv 3 (Fin.cast (T.fw t) i) =
   ZMod.finEquiv 3 (Fin.cast (T.fw t) j):=T.aA.ae5 t hij
 have hf:Fin.cast (T.fw t) i =
   Fin.cast (T.fw t) j:=(ZMod.finEquiv 3).injective hz
 exact Fin.cast_injective _ hf
def aD : au S where
  Vertex := T.Vertex
  Edge := T.Edge
  Triangle := T.Triangle
  d1 := T.d1
  dv := T.dv
  af5 := inferInstance
  aca := inferInstance
  bc := T.bc
  ada := inferInstance
  nn := fun e => e.1
  np := fun t => t.1
  hJ := T.hJ
  iz := T.iz
  aM := T.aM
  ahU := fun e => T.bu e
  acy :=
    { r6 := T.r6
      hY := T.hY
      x8 := T.x8
      x9 := T.x9
      iR := T.iR
      xq := fun _t _oe hoe =>T.e6 hoe }
  afQ := ⟨T.homeo⟩
lemma hM
  {o p : T.aD.cr}
  (a3 : o.1=p.1) (fB : o.edge=p.edge) : o=p := by
 rcases o with ⟨f, i⟩;rcases p with ⟨g, j⟩;simp only at a3;subst g
 change ((T.aM f).get i).edge =
  ((T.aM f).get j).edge at fB
 have hij : i=j := T.s5 f fB;subst j;rfl
lemma s6 {f g:T.Triangle} (yh:(T.aM f).IsRotated (T.aM g)) :
  f.1.powersetCard 2=g.1.powersetCard 2:=by
 ext e;constructor
 ·intro he
  let E:T.Edge:=⟨e,T.nj f.2
   (ac7.mp he).1 (ac7.mp he).2⟩
  have afF:E∈(T.aM f).map a9.edge:=
   (T.dI f E).mpr
    (ac7.mp he).1
  have afG:E∈(T.aM g).map a9.edge:=(yh.map a9.edge).mem_iff.mp afF;exact ac7.mpr ⟨(T.dI g E).mp afG,(ac7.mp he).2⟩
 ·intro he
  let E:T.Edge:=⟨e,T.nj g.2
   (ac7.mp he).1 (ac7.mp he).2⟩
  have afG:E∈(T.aM g).map a9.edge:=
   (T.dI g E).mpr
    (ac7.mp he).1
  have afF:E∈(T.aM f).map a9.edge:=(yh.map a9.edge).mem_iff.mpr afG;exact ac7.mpr ⟨(T.dI f E).mp afF,(ac7.mp he).2⟩
lemma va
  {f g : bG.Face T.faces}
  (bJ : bG.cU T.faces f g) :
  T.aD.u9 f g := by rcases bJ with ⟨e, yV, z3, z4⟩;let E : T.Edge := ⟨e, T.nj f.2 z3 yV⟩;have afF : E∈(T.aM f).map a9.edge :=(T.dI f E).mpr z3;have afG : E∈(T.aM g).map a9.edge :=(T.dI g E).mpr z4;rw [af4] at afF afG;rcases afF with ⟨df, hdf, aue⟩;rcases afG with ⟨dg, hdg, auf⟩;exact ⟨df, hdf, dg, hdg, aue.trans auf.symm⟩
lemma kz
  (h : T.lg) :
  T.aD.mL := by
 classical
 refine {
  tV := ?_
  qP := ?_
  aio := ?_
  k7 := ?_
  pC := ?_ }
 ·rcases h.sX with ⟨t, ht⟩;exact ⟨⟨t, ht⟩⟩
 ·intro f g yh;apply aa5
  exact Finset.eq_of_powersetCard_eq
   ((T.hY f).trans (T.hY g).symm)
   (by decide) (by simp [T.hY f])
   (T.s6 yh)
 ·intro e;rcases aoA.mp e.2 with ⟨t, ht, hep⟩;let f : T.aD.Triangle := ⟨t, ht⟩
  have jY : e ∈
    (T.aD.aM f).map
     a9.edge := by
   change e ∈
    (T.aM (⟨t, ht⟩ : T.Triangle)).map
     a9.edge
   exact (T.dI _ _).mpr
    (ac7.mp hep).1
  rw [af4] at jY;rcases jY with ⟨oe, hoe, apC⟩;obtain ⟨i, hi⟩ := List.mem_iff_get.mp hoe;refine ⟨⟨f, i⟩, ?_⟩
  simp only [au.cr.edge,
   au.cr.sg, hi]
  exact apC
 ·intro e o₀ o₁ o₂ ho₀ ho₁ ho₂;by_contra aiq;simp only [not_or] at aiq;rcases aiq with ⟨aug, auh, aui⟩
  have auj : o₀.1 ≠ o₁.1 := fun yY ↦
   aug (T.hM yY
    (ho₀.trans ho₁.symm))
  have auk : o₀.1 ≠ o₂.1 := fun yY ↦
   auh (T.hM yY
    (ho₀.trans ho₂.symm))
  have aul : o₁.1 ≠ o₂.1 := fun yY ↦
   aui (T.hM yY
    (ho₁.trans ho₂.symm))
  have hs₀ : e.1 ⊆ o₀.1.1 := by
   rw [← ho₀]
   exact T.e6
    (avk (T.aM o₀.1) o₀.2)
  have hs₁ : e.1 ⊆ o₁.1.1 := by
   rw [← ho₁]
   exact T.e6
    (avk (T.aM o₁.1) o₁.2)
  have hs₂ : e.1 ⊆ o₂.1.1 := by
   rw [← ho₂]
   exact T.e6
    (avk (T.aM o₂.1) o₂.2)
  have hm₀ : o₀.1.1 ∈ T.faces.filter fun t ↦ e.1 ⊆ t :=aba.mpr ⟨o₀.1.2, hs₀⟩
  have hm₁ : o₁.1.1 ∈ T.faces.filter fun t ↦ e.1 ⊆ t :=aba.mpr ⟨o₁.1.2, hs₁⟩
  have hm₂ : o₂.1.1 ∈ T.faces.filter fun t ↦ e.1 ⊆ t :=aba.mpr ⟨o₂.1.2, hs₂⟩
  have aum : o₀.1.1 ≠ o₁.1.1 := fun hv ↦ auj (aa5 hv)
  have aun : o₀.1.1 ≠ o₂.1.1 := fun hv ↦ auk (aa5 hv)
  have auo : o₁.1.1 ≠ o₂.1.1 := fun hv ↦ aul (aa5 hv)
  have wy : 2 < (T.faces.filter fun t ↦ e.1 ⊆ t).card :=
   atp.mpr
    ⟨o₀.1.1, o₁.1.1, o₂.1.1, hm₀, hm₁, hm₂,
     aum, aun, auo⟩
  have apD : e.1 ∈ bG.edges T.faces := by exact e.2
  exact (Nat.not_lt_of_ge (h.k7 e.1 apD)) wy
 ·intro f g;apply Relation.ReflTransGen.mono (fun _ _ ↦ T.va)
  exact h.pC f g
end bn
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace av
def gO {Edge:Type*} :a9 Edge→aj Edge
 | a9.pos e=>aj.pos e
 | a9.neg e=>aj.neg e
@[simp]
lemma ahF {Edge:Type*} (d:a9 Edge) :
  (gO d).edge=d.edge:=by cases d<;>rfl
end av
def au.n9 {S:Type*} [TopologicalSpace S]
  (T:au S):av where
 Face:=T.Triangle
 Dart:=av.aj T.Edge
 Vertex:=T.Vertex
 q8:=inferInstance
 af0:=inferInstance
 d1:=inferInstance
 inv:=av.aj.flipEquiv T.Edge
 source:=fun
  | av.aj.pos e=>T.hJ e
  | av.aj.neg e=>T.iz e
 target:=fun
  | av.aj.pos e=>T.iz e
  | av.aj.neg e=>T.hJ e
 boundary:=fun f=>(T.aM f).map av.gO
 inv_involutive:=av.aj.flip_flip
 alo:=by intro d;cases d<;>rfl
 alp:=by intro d;cases d<;>rfl
@[simp]
lemma au.aiS {S:Type*} [TopologicalSpace S] (T:au S) (d e:T.n9.Dart) :
  T.n9.uZ d e↔e.edge=d.edge:=by
 change e=d∨e=av.aj.flip d↔e.edge=d.edge
 cases d<;>cases e<;>
  simp only [av.aj.flip,av.aj.edge,reduceCtorEq,false_or,or_false]
 all_goals
  constructor
  ·intro h
   injection h
  ·rintro rfl
   rfl
namespace au
variable {S:Type*} [TopologicalSpace S]
def e7 (T:au S) :T.cr ≃ T.n9.an:=Equiv.sigmaCongrRight fun _=>(Fin.castOrderIso (by simp [n9])).toEquiv
@[simp]
lemma acb (T:au S) (o:T.cr) :(T.e7 o).1=o.1:=rfl
@[simp]
lemma acd (T:au S) (o:T.cr) :(T.e7 o).2.val=o.2.val:=rfl
@[simp]
lemma aap (T:au S) (o:T.n9.an) :(T.e7.symm o).1=o.1:=rfl
@[simp]
lemma aaq (T:au S) (o:T.n9.an) :(T.e7.symm o).2.val=o.2.val:=rfl
@[simp]
lemma adU (T:au S) (o:T.cr) :(T.e7 o).bg =
   av.gO o.sg:=by
 change
  ((T.aM o.1).map av.gO).get
    ⟨o.2.val,by simp⟩ =
   av.gO
    ((T.aM o.1).get o.2)
 simp
end au
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace av
def yZ {Edge:Type*} :
  a9 Edge ≃ aj Edge where
 toFun:=gO
 invFun
  | .pos e=>.pos e
  | .neg e=>.neg e
 left_inv:=by intro d;cases d<;>rfl
 right_inv:=by intro d;cases d<;>rfl
end av
namespace au
open av
variable {S:Type*} [TopologicalSpace S]
def bQ (T:au S) :a9 T.Edge ≃ aj (Fin (Fintype.card T.Edge)):=
 av.yZ.trans
  (aj.mapEquiv (Fintype.equivFin T.Edge))
@[simp]
lemma vb (T:au S) (d:a9 T.Edge) :aa.aB (T.bQ d) =
   Fintype.equivFin T.Edge d.edge:=by cases d<;>rfl
abbrev ak (T:au S) :
  aa where
 cm:=Fintype.card T.Edge
 faces:=
  List.ofFn fun f:Fin (Fintype.card T.Triangle)=>
   (T.aM ((Fintype.equivFin T.Triangle).symm f)).map
    T.bQ
lemma qQ (T:au S) :
  T.ak.faces.length=Fintype.card T.Triangle:=by simp [ak]
def dd (T:au S) :
  T.Edge ≃ T.ak.Edge:=by change T.Edge ≃ Fin (Fintype.card T.Edge);exact Fintype.equivFin T.Edge
lemma jz (T:au S) (d:a9 T.Edge) :aa.aB (T.bQ d) =
   T.dd d.edge:=by
 change aa.aB (T.bQ d) =
  Fintype.equivFin T.Edge d.edge
 exact T.vb d
def aE (T:au S) :T.Triangle ≃ T.ak.Face:=
 (Fintype.equivFin T.Triangle).trans
  (Fin.castOrderIso T.qQ.symm).toEquiv
@[simp]
lemma agI (T:au S) (f:T.Triangle) :(T.aE f).val=(Fintype.equivFin T.Triangle f).val:=rfl
@[simp]
lemma afi (T:au S) (f:T.ak.Face) :
  (Fintype.equivFin T.Triangle (T.aE.symm f)).val=f.val:=by simp [aE]
lemma b9 (T:au S) (f:T.Triangle) :T.ak.boundary (T.aE f) =
   (T.aM f).map T.bQ:=by simp [aa.boundary,ak,aE]
lemma dM (T:au S) (f:T.Triangle) :(T.ak.boundary (T.aE f)).length =
   (T.aM f).length:=by rw [T.b9];simp
lemma nb (T:au S) (f:T.Triangle) (i:Fin (T.ak.boundary (T.aE f)).length) :(T.ak.boundary (T.aE f)).get i = T.bQ ((T.aM f).get
     (Fin.cast (T.dM f) i)):=by rw [arN (T.b9 f)];simp
def dE (T:au S) :T.cr ≃ (Σ f:T.ak.Face,Fin (T.ak.boundary f).length):=Equiv.sigmaCongr T.aE fun f=>(Fin.castOrderIso (T.dM f).symm).toEquiv
@[simp]
lemma aeU (T:au S) (o:T.cr) :(T.dE o).1=T.aE o.1:=rfl
lemma vc (T:au S) (o:T.cr) :(T.ak.boundary (T.dE o).1).get (T.dE o).2 =
   T.bQ o.sg:=by
 rcases o with ⟨f,i⟩
 change (T.ak.boundary (T.aE f)).get
    (Fin.cast (T.dM f).symm i) =
  T.bQ ((T.aM f).get i)
 rw [T.nb];congr
def jt
  (T:au S) (f:T.Triangle) (e:T.Edge):ℕ:=by
 classical
 exact ((T.aM f).map a9.edge).count e
def iq
  (T:au S) (e:T.Edge):ℕ:=by
 classical
 exact ((Finset.univ:Finset T.cr).filter fun o=>o.edge=e).card
def g3
  (T:au S) (f:T.Triangle) (e:T.Edge):ℕ:=by
 classical
 exact ((Finset.univ:Finset (Fin (T.aM f).length)).filter
  fun i=>((T.aM f).get i).edge=e).card
@[simp]
lemma nL (T:au S) (f:T.Triangle) (e:T.Edge) :T.ak.aK (T.aE f) (T.dd e) =
   T.jt f e:=by
 classical
 unfold jt
 change
  ((T.ak.boundary (T.aE f)).map aa.aB).count (Fintype.equivFin T.Edge e) =
    ((T.aM f).map a9.edge).count e
 rw [T.b9]
 have an1 :
   ((T.aM f).map T.bQ).map
     aa.aB =
    ((T.aM f).map a9.edge).map
     T.dd:=by
  simp [aoN,dd]
 rw [an1]
 exact akj
  ((T.aM f).map a9.edge)
  T.dd T.dd.injective e
lemma qR (T:au S) (f:T.Triangle) (e:T.Edge) :
  T.g3 f e=T.jt f e:=by
 classical
 unfold g3 jt
 let v:List.Vector T.Edge (T.aM f).length:=
  List.Vector.ofFn fun i=>((T.aM f).get i).edge
 simpa [v,List.ofFn_comp'] using
  ana e v
lemma oO (T:au S) (e:T.Edge) :
  (∑ f:T.Triangle,T.jt f e)=T.iq e:=by
 classical
 unfold iq
 let wD:Finset T.cr:=
  (Finset.univ:Finset T.Triangle).sigma fun f=>
   (Finset.univ:Finset (Fin (T.aM f).length))
 have aup:wD=Finset.univ:=by
  ext o
  simp [wD]
 calc
  (∑ f:T.Triangle,T.jt f e) =
    ∑ f:T.Triangle,
     T.g3 f e:=by
   apply ajN rfl
   intro f _hf
   exact (T.qR f e).symm
  _=(wD.filter fun o=>o.edge=e).card:=by
   unfold g3
   rw [show wD =
     (Finset.univ:Finset T.Triangle).sigma fun f=>
      (Finset.univ:Finset (Fin (T.aM f).length)) by
    rfl]
   rw [←Finset.card_sigma]
   congr 1
   ext o
   simp [au.cr.edge,au.cr.sg]
   exact ⟨fun h=>aba.2 ⟨ajL _,h⟩,fun h=>(aba.1 h).2⟩
  _=((Finset.univ:Finset T.cr).filter fun o=>o.edge=e).card:=by
   rw [aup]
lemma ph (T:au S) (e:T.Edge) :T.ak.a4 (T.dd e) =
   T.iq e:=by
 classical
 unfold aa.a4
 calc
  (∑ f:T.ak.Face,T.ak.aK f (T.dd e)) =
    ∑ f:T.Triangle,
     T.ak.aK
      (T.aE f) (T.dd e):=by
   exact (ao0 T.aE _ _ fun _=>rfl).symm
  _=∑ f:T.Triangle,
    T.jt f e:=by
   apply ajN rfl
   intro f _hf
   exact T.nL f e
  _=T.iq e:=
   T.oO e
lemma uE {T:au S} (h:T.mL) (e:T.Edge) :
  T.iq e = 1 ∨ T.iq e = 2:=by
 classical
 unfold iq
 let occurrences:=
  (Finset.univ:Finset T.cr).filter fun o=>o.edge = e
 obtain ⟨o,ho⟩:=h.aio e
 have asX:o ∈ occurrences:=by
  simp [occurrences,ho]
 have qu:0 < occurrences.card:=
  Finset.card_pos.mpr ⟨o,asX⟩
 have hle:occurrences.card ≤ 2:=by
  by_contra hnot
  have hgt:2 < occurrences.card:=by
   omega
  obtain ⟨o₀,o₁,o₂,ho₀,ho₁,ho₂,h₀₁,h₀₂,h₁₂⟩:=
   atp.mp hgt
  have arw:o₀.edge = e:=(aba.mp ho₀).2
  have arx:o₁.edge = e:=(aba.mp ho₁).2
  have ary:o₂.edge = e:=(aba.mp ho₂).2
  rcases h.k7 e o₀ o₁ o₂ arw arx ary with
   auq | aur | aus
  ·exact h₀₁ auq
  ·exact h₀₂ aur
  ·exact h₁₂ aus
 change occurrences.card = 1 ∨ occurrences.card = 2
 omega
lemma oP (T:au S) {f g:T.Triangle} (h:T.u9 f g) :T.ak.cU
   (T.aE f) (T.aE g):=by
 rcases h with ⟨df,hdf,dg,hdg,fB⟩;refine ⟨T.dd df.edge,?_,?_⟩
 ·rw [T.b9];rw [aoN,af4];exact ⟨df,hdf,T.jz df⟩
 ·rw [T.b9];rw [aoN,af4];refine ⟨dg,hdg,?_⟩
  change aa.aB
   (T.bQ dg)=T.dd df.edge
  rw [T.jz,fB]
lemma g1 (T:au S) (h:T.mL) (sh:∀ f,T.aM f ≠ []) :
  T.ak.ag:=by
 classical
 refine ⟨Nonempty.map T.aE h.tV,?_,?_,?_⟩
 ·intro f
  rw [←T.aE.apply_symm_apply f]
  rw [T.b9]
  simpa using sh (T.aE.symm f)
 ·intro f g yh
  let f':=T.aE.symm f
  let g':=T.aE.symm g
  have hf:f = T.aE f':=
   (T.aE.apply_symm_apply f).symm
  have hg:g = T.aE g':=
   (T.aE.apply_symm_apply g).symm
  have asY :
    ((T.aM f').map T.bQ).IsRotated
     ((T.aM g').map T.bQ):=by
   rw [hf,hg,T.b9,T.b9] at yh
   exact yh
  have ace :
    (T.aM f').IsRotated (T.aM g'):=by
   simpa only [aoN,Equiv.symm_comp_self,List.map_id] using
    asY.map T.bQ.symm
  have bJ:f' = g':=h.qP f' g' ace
  calc
   f = T.aE f':=
    (T.aE.apply_symm_apply f).symm
   _ = T.aE g':=congrArg T.aE bJ
   _ = g:=T.aE.apply_symm_apply g
 ·intro e
  let e':=T.dd.symm e
  have uX:=
   T.ph e'
  have rz:=uE h e'
  rw [T.dd.apply_symm_apply e] at uX
  exact uX.symm ▸ rz
lemma ir (T:au S) (h:T.mL) :
  T.ak.IsConnected:=by
 refine ⟨Nonempty.map T.aE h.tV,?_⟩;intro f g;let f':=T.aE.symm f;let g':=T.aE.symm g
 have os :
   Relation.ReflTransGen T.ak.cU
    (T.aE f') (T.aE g'):=
  Relation.ReflTransGen.lift T.aE
   (fun _ _ adV=>T.oP adV)
   f' g'
   (h.pC f' g')
 simpa [f',g'] using os
end au
namespace bn
variable {S:Type*} [TopologicalSpace S]
abbrev ak (T : bn S) :
  aa :=T.aD.ak
lemma g1
  (T : bn S) (h : T.lg) :
  T.ak.ag := by
 apply T.aD.g1
  (T.kz h)
 intro f;change T.aM f ≠ [];exact atc (lt_of_lt_of_eq (by decide : 0 < 3) (T.fw f).symm)
lemma ir
  (T : bn S) (h : T.lg) :
  T.ak.IsConnected :=
 T.aD.ir
  (T.kz h)
end bn
end ai
end Topology
end aL
end
noncomputable section
open Set Topology
open scoped Manifold
namespace aL
namespace Topology
namespace ai
namespace bn
variable {S:Type*} [TopologicalSpace S] (T:bn S)
def eg
  (v:T.Vertex) (f:T.Triangle) (l5:v∈f.1) :
  T.bc:=
 ⟨Pi.single v 1,single_mem_stdSimplex ℝ v,by
  refine ⟨f.1,f.2,?_⟩
  intro w hw
  have z7:w≠v:=by
   intro h
   subst w
   exact hw l5
  simp [z7]⟩
@[simp]
lemma ak8 (v:T.Vertex) (f:T.Triangle) (l5:v∈f.1) :(T.eg v f l5).1=Pi.single v 1:=rfl
def i5 (n:ℕ):ℝ:=(1 / 2:ℝ)*(1 / ((n:ℝ)+1))
lemma aab (n:ℕ):0 < i5 n:=by unfold i5;positivity
lemma wE (n:ℕ):i5 n < 1:=by
 unfold i5;have hn0:(0:ℝ)≤(n:ℝ):=by positivity
 have hn:(1:ℝ)≤(n:ℝ)+1:=by linarith
 have hdiv:1 / ((n:ℝ)+1)≤1:=by exact (div_le_one (by positivity)).2 hn
 nlinarith
lemma adb :
  Filter.Tendsto i5 Filter.atTop (𝓝 0):=by
 unfold i5
 simpa only [mul_zero] using
  (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat :
    Filter.Tendsto (fun n:ℕ↦1 / ((n:ℝ)+1))
     Filter.atTop (𝓝 0)))
def h7
  (v w:T.Vertex) (f:T.Triangle) (l5:v∈f.1) (hwf:w∈f.1)
  (n:ℕ):T.bc:=
 ⟨AffineMap.lineMap (k:=ℝ)
   (Pi.single v (1:ℝ):T.Vertex→ℝ)
   (Pi.single w (1:ℝ):T.Vertex→ℝ) (i5 n),by
  have hr:i5 n∈Set.Icc (0:ℝ) 1:=⟨(aab n).le,(wE n).le⟩
  have auu :
    AffineMap.lineMap (k:=ℝ)
     (Pi.single v (1:ℝ):T.Vertex→ℝ)
     (Pi.single w (1:ℝ):T.Vertex→ℝ) (i5 n) ∈
     stdSimplex ℝ T.Vertex:=
   (convex_stdSimplex ℝ T.Vertex).lineMap_mem
    (single_mem_stdSimplex ℝ v) (single_mem_stdSimplex ℝ w) hr
  refine ⟨auu,f.1,f.2,?_⟩;intro u hu;have huv:u≠v:=fun h↦hu (h▸l5)
  have huw:u≠w:=fun h↦hu (h▸hwf)
  simp [aq6,huv,huw]⟩
lemma ade (v w:T.Vertex) (f:T.Triangle) (l5:v∈f.1) (hwf:w∈f.1) :Filter.Tendsto (T.h7 v w f l5 hwf)
   Filter.atTop (𝓝 (T.eg v f l5)):=by
 rw [tendsto_subtype_rng]
 change Filter.Tendsto
  (fun n ↦AffineMap.lineMap (k:=ℝ) (Pi.single v (1:ℝ):T.Vertex→ℝ) (Pi.single w (1:ℝ):T.Vertex→ℝ) (i5 n))
  Filter.atTop (𝓝 (Pi.single v 1))
 have akL :
   Continuous
    (AffineMap.lineMap (k:=ℝ) (Pi.single v (1:ℝ):T.Vertex→ℝ) (Pi.single w (1:ℝ):T.Vertex→ℝ)):=AffineMap.lineMap_continuous
 simpa [aik] using
  akL.continuousAt.tendsto.comp adb
lemma xr (v w:T.Vertex) (f:T.Triangle) (l5:v∈f.1) (hwf:w∈f.1) (n:ℕ) :
  T.h7 v w f l5 hwf n∈T.aA.b4 f.1:=by
 intro u hu;have huv:u≠v:=fun h↦hu (h▸l5)
 have huw:u≠w:=fun h↦hu (h▸hwf)
 simp [h7,aq6,huv,huw]
lemma abH (v w:T.Vertex) (f:T.Triangle) (l5:v∈f.1) (hwf:w∈f.1) (hvw:v≠w) (n:ℕ) :
  T.h7 v w f l5 hwf n≠T.eg v f l5:=by
 intro h;have r8:=congrArg (fun x:T.bc↦x.1 w) h
 have z7:w≠v:=ann hvw
 simp [h7,aq6,eg,z7,
  aab n |>.ne'] at r8
lemma zG (v w:T.Vertex) (f:T.Triangle) (l5:v∈f.1) (hwf:w∈f.1) (hvw:v≠w) (n:ℕ) :
  0 < (T.h7 v w f l5 hwf n).1 v:=by have z7:w≠v:=ann hvw;simp only [h7,aq6,vsub_eq_sub,vadd_eq_add,avi,ats,Pi.sub_apply,ne_eq,z7,not_false_eq_true,Pi.single_eq_of_ne',Pi.single_eq_same,zero_sub,smul_eq_mul,mul_neg,mul_one,lt_neg_add_iff_add_lt,add_zero,gt_iff_lt];exact wE n
lemma aeH (v:T.Vertex) (f:T.Triangle) (_hvf:v∈f.1) :
  ∃ w∈f.1,v≠w:=by
 have rz:1 < f.1.card:=by
  rw [T.hY f]
  decide
 obtain ⟨a,ha,b,hb,hab⟩:=avw.mp rz
 by_cases hav:a=v
 ·exact ⟨b,hb,fun hvb↦hab (hav.trans hvb)⟩
 ·exact ⟨a,ha,ann hav⟩
lemma tW (v:T.Vertex) (root q r:T.Triangle) (hvq:v∈q.1) (hvr:v∈r.1) (hq :Relation.ReflTransGen (bG.fC T.faces v) root q) (hr :¬ Relation.ReflTransGen (bG.fC T.faces v) root r) :
  (q.1∩r.1).card≤1:=by
 by_contra rz;have hlt:1 < (q.1∩r.1).card:=by omega
 obtain ⟨a,ha,b,hb,hab⟩:=avw.mp hlt;let w:=if a=v then b else a
 have ala:w∈q.1∩r.1:=by
  dsimp [w];split
  ·exact hb
  ·exact ha
 have hvw:v≠w:=by
  dsimp [w];split
  next h=>intro hvb;exact hab (h.trans hvb)
  next h=>exact ann h
 have adV :
   bG.fC T.faces v q r:=by
  refine ⟨{v,w},by simp [hvw],by simp,?_,?_⟩
  ·intro x hx;simp only [ajp,ahf] at hx;rcases hx with rfl | rfl
   ·exact hvq
   ·exact (aoK.mp ala).1
  ·intro x hx;simp only [ajp,ahf] at hx;rcases hx with rfl | rfl
   ·exact hvr
   ·exact (aoK.mp ala).2
 exact hr (hq.tail adV)
lemma oQ (v:T.Vertex) (f:T.Triangle) (l5:v∈f.1) (u:T.aA.hK) (qu:0 < (T.aA.c6 u).1 v) :
  T.aA.c6 u=T.eg v f l5:=by
 have huv:u.1=v:=by
  by_contra fu;have:(T.aA.c6 u).1 v=0:=by simp [aV.a7.c6,fu]
  linarith
 apply aa5;simp [aV.a7.c6,eg,huv]
lemma uF
  [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S] :
  let _:=(inferInstance:IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S)
  bG.d4 T.faces:=by
 dsimp
 classical
 intro v f g l5 hvg
 let Adj:=
  bG.fC T.faces v
 by_cases bJ:Relation.ReflTransGen Adj f g
 ·exact bJ
 let pR:T.bc:=T.eg v f l5
 let U:TopologicalSpace.Opens S:=
  ⟨{x | 0 < (T.homeo.symm x).1 v},by
   exact isOpen_lt continuous_const
    ((continuous_apply v).comp
     (continuous_subtype_val.comp T.homeo.symm.continuous))⟩
 let p:U:=⟨T.homeo pR,by
  change 0 < (T.homeo.symm (T.homeo pR)).1 v
  simp [pR,eg]⟩
 obtain ⟨c,_hcfaithful,alR⟩:=
  aV.nP U p
 have an2:p∈c.domain:=
  c.yW (mem_of_mem_nhds alR)
 let W:Set U:=c.domain \ {p}
 have arB:IsPathConnected W:=by
  exact c.mC {p} (awt p)
 let l9:T.Triangle→Prop:=
  fun q↦Relation.ReflTransGen Adj f q
 let C:T.Triangle→Set U:=
  fun q↦{z | T.homeo.symm z.1∈T.aA.b4 q.1}
 have aj2 (q:T.Triangle):IsClosed (C q):=by
  exact (T.aA.r7 q.1).preimage
   (T.homeo.symm.continuous.comp continuous_subtype_val)
 let A:Set U:=⋃ q∈{q | l9 q},C q
 let B:Set U:=⋃ q∈{q | ¬ l9 q},C q
 have agr:IsClosed A:=by
  exact Set.toFinite {q | l9 q} |>.isClosed_biUnion
   (fun q _↦aj2 q)
 have ags:IsClosed B:=by
  exact Set.toFinite {q | ¬ l9 q} |>.isClosed_biUnion
   (fun q _↦aj2 q)
 have apE:W⊆A∪B:=by
  intro z hz
  let x:T.bc:=T.homeo.symm z.1
  rcases x.2.2 with ⟨q,hq,hxq⟩
  let q':T.Triangle:=⟨q,hq⟩
  by_cases am9:l9 q'
  ·left
   exact ark am9 hxq
  ·right
   exact ark am9 hxq
 have adW:∀ z∈W,¬ (z∈A∧z∈B):=by
  intro z hzW auv
  rcases auv with ⟨hzA,hzB⟩
  simp only [A,B,ak6,exists_prop] at hzA hzB
  obtain ⟨q,apF,hzq⟩:=hzA
  obtain ⟨r,apG,hzr⟩:=hzB
  have alW:0 < (T.homeo.symm z.1).1 v:=z.2
  have hvq:v∈q.1:=by
   by_contra hv
   have arC:=hzq v hv
   linarith
  have hvr:v∈r.1:=by
   by_contra hv
   have arC:=hzr v hv
   linarith
  have rz:(q.1∩r.1).card≤1:=
   T.tW v f q r hvq hvr apF apG
  have apH :
    T.homeo.symm z.1∈T.aA.b4 (q.1∩r.1):=by
   rw [←T.aA.pw]
   exact ⟨hzq,hzr⟩
  obtain ⟨u,hu⟩:=
   T.aA.eM
    q ahd rz apH
  have asZ:0 < (T.aA.c6 u).1 v:=by
   rw [←hu]
   exact alW
  have hup :
    T.aA.c6 u=T.eg v f l5:=
   T.oQ v f l5 u asZ
  have hzR:T.homeo.symm z.1=pR:=by
   exact hu.trans hup
  have hzp:z=p:=by
   apply aa5
   apply T.homeo.symm.injective
   simpa [p] using hzR
  exact hzW.2 (by simp [hzp])
 have aac (q:T.Triangle) (hvq:v∈q.1) :
   ∃ z:U,z∈W∧z∈C q:=by
  obtain ⟨w,hwq,hvw⟩:=T.aeH v q hvq
  let agx:ℕ→U:=fun n ↦
   ⟨T.homeo (T.h7 v w q hvq hwq n),by
    change 0 <
     (T.homeo.symm (T.homeo (T.h7 v w q hvq hwq n))).1 v
    simpa using T.zG v w q hvq hwq hvw n⟩
  have as0:Filter.Tendsto agx Filter.atTop (𝓝 p):=by
   rw [tendsto_subtype_rng]
   have h:=
    T.homeo.continuous.continuousAt.tendsto.comp
     (T.ade v w q hvq hwq)
   have h' :
     Filter.Tendsto
      (fun n↦T.homeo (T.h7 v w q hvq hwq n))
      Filter.atTop
      (𝓝 (T.homeo (T.eg v q hvq))):=by
    simpa only [aik] using h
   convert h' using 1
   simp [p,pR,eg]
  have akM:∀ᶠ n in Filter.atTop,agx n∈c.domain:=
   as0 (c.aex.mem_nhds an2)
  obtain ⟨n,hn⟩:=akM.exists
  refine ⟨agx n,⟨hn,?_⟩,?_⟩
  ·intro hnp
   have qt:(agx n).1=p.1:=
    congrArg Subtype.val (awg.mp hnp)
   have arD :
     T.homeo (T.h7 v w q hvq hwq n) =
      T.homeo (T.eg v q hvq):=by
    simpa [agx,p,pR,eg] using qt
   exact T.abH v w q hvq hwq hvw n
    (T.homeo.injective arD)
  ·change T.homeo.symm (agx n).1∈T.aA.b4 q.1
   simpa [agx] using T.xr v w q hvq hwq n
 obtain ⟨za,arE,auw⟩:=aac f l5
 obtain ⟨zb,arF,auy⟩:=aac g hvg
 have ahR:l9 f:=Relation.ReflTransGen.refl
 have auz:za∈A:=ark ahR auw
 have akN:¬ l9 g:=bJ
 have auA:zb∈B:=ark akN auy
 have apI:za∉B:=
  fun auB↦adW za arE ⟨auz,auB⟩
 have apJ:zb∉A:=
  fun auC↦adW zb arF ⟨auC,auA⟩
 have anb:W⊆Aᶜ∪Bᶜ:=by
  intro z hzW
  by_cases hzA:z∈A
  ·exact Or.inr (fun hzB↦adW z hzW ⟨hzA,hzB⟩)
  ·exact Or.inl hzA
 have aH:(W∩Aᶜ).Nonempty:=⟨zb,arF,apJ⟩
 have jj:(W∩Bᶜ).Nonempty:=⟨za,arE,apI⟩
 obtain ⟨z,hzW,hzA,hzB⟩:=
  arB.isConnected.isPreconnected Aᶜ Bᶜ
   agr.isOpen_compl ags.isOpen_compl
   anb aH jj
 rcases apE hzW with auD | auE
 ·exact (hzA auD).elim
 ·exact (hzB auE).elim
end bn
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
namespace cq
variable (M:cq)
end cq
namespace bT
variable (K:bT)
def bz:cq where
 Vertex:=K.Vertex
 position:=K.position
 dD:=K.dD
 og:=K.cells
 zD:=fun _ ht=>K.z6 ht
 hZ:=fun t ht=>K.affineIndependent t (K.cW ht)
 acU:=fun s hs t ht=>K.sY s (K.cW hs) t (K.cW ht)
@[simp] theorem akw:K.bz.position=K.position:=rfl
@[simp] theorem aj4:K.bz.og=K.cells:=rfl
end bT
namespace bT
variable (K:bT)
end bT
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
namespace bT
variable (K:bT)
abbrev aA:a7 where
 Vertex:=K.Vertex
 faces:=K.cells
 f0:=fun _ ht=>K.z6 ht
@[simp] theorem z8:K.aA.faces=K.cells:=rfl
def iA (T:K.bz.Triangle) :
  aU →ᵃ[ℝ] (K.Vertex→ℝ):=by
 classical
 let b:=l7
  (K.bz.position∘K.bz.cX T)
  (K.bz.ij T)
 exact AffineMap.pi fun v=>
  if hv:v∈T.1 then
   b.coord (K.bz.h6 T ⟨v,hv⟩)
  else
   AffineMap.const ℝ aU 0
@[simp] theorem tz (T:K.bz.Triangle)
  {v:K.Vertex} (hv:v∈T.1) (p:aU) :
  K.iA T p v =
   (l7 (K.bz.position∘K.bz.cX T) (K.bz.ij T)).coord
     (K.bz.h6 T ⟨v,hv⟩) p:=by
 classical
 simp [iA,hv]
@[simp] theorem zH (T:K.bz.Triangle)
  {v:K.Vertex} (hv:v∉T.1) (p:aU) :
  K.iA T p v=0:=by
 classical
 simp [iA,hv]
lemma ot (T:K.bz.Triangle) (p:aU) :∀ v∉T.1,K.iA T p v=0:=fun _ hv=>K.zH T hv p
lemma adf (T:K.bz.Triangle) (p:aU) :
  ∑ v,K.iA T p v=1:=by
 classical
 let b:=l7
  (K.bz.position∘K.bz.cX T)
  (K.bz.ij T)
 rw [K.l6 (K.ot T p)];erw [←alb]
 calc
  ∑ v:T.1,K.iA T p v.1 =
    ∑ v:T.1,b.coord (K.bz.h6 T v) p:=by apply ajN rfl;intro v hv;exact K.tz T v.2 p
  _=∑ i:Fin 3,b.coord i p:=(K.bz.h6 T).sum_comp (fun i=>b.coord i p)
  _=1:=b.sum_coord_apply_eq_one p
lemma y0 (T:K.bz.Triangle) (v:T.1) :
  K.bz.cX T (K.bz.h6 T v)=v.1:=by simp [cq.cX]
lemma xT (T:K.bz.Triangle) (p:aU) :
  K.gM (K.iA T p)=p:=by
 classical
 let b:=l7
  (K.bz.position∘K.bz.cX T)
  (K.bz.ij T)
 rw [K.h5 (K.ot T p)];erw [←alb]
 calc
  ∑ v:T.1,K.iA T p v.1 • K.position v.1 =
    ∑ v:T.1,b.coord (K.bz.h6 T v) p •
     K.position v.1:=by apply ajN rfl;intro v hv;rw [K.tz T v.2 p]
  _=∑ i:Fin 3,b.coord i p •
     K.position (K.bz.cX T i):=by
   calc
    _=∑ v:T.1,b.coord (K.bz.h6 T v) p •
      K.position (K.bz.cX T
       (K.bz.h6 T v)):=by apply ajN rfl;intro v hv;rw [K.y0 T v]
    _=_:=
     (K.bz.h6 T).sum_comp
      (fun i=>b.coord i p • K.position (K.bz.cX T i))
  _=p:=by change ∑ i:Fin 3,b.coord i p • b i=p;exact b.linear_combination_coord_eq_self p
lemma aeI (T:K.bz.Triangle) {v:K.Vertex} (hv:v∈T.1) :
  K.iA T (K.position v)=Pi.single v 1:=by
 apply K.nH (K.cW T.2)
 ·exact K.ot T (K.position v)
 ·intro w hw
  have z7:w≠v:=by
   intro h
   subst w
   exact hw hv
  simp [z7]
 ·exact K.adf T (K.position v)
 ·simp
 ·rw [K.xT]
  simp [bT.gM]
lemma pK (om:K.acW) (T:K.bz.Triangle) (p:K.support) (hp:p.1∈K.eL T.1) :
  (K.bW om).symm p∈K.aA.b4 T.1:=by
 classical
 obtain ⟨x,aaY,hx0,pF,ajv⟩:=K.jH hp
 let z:K.aA.bc:=
  ⟨x,⟨hx0,pF⟩,T.1,T.2,aaY⟩
 have hz:(K.bW om).symm p=z:=by
  have apK:K.bW om z=p:=by
   apply aa5
   exact ajv
  calc
   (K.bW om).symm p =
     (K.bW om).symm
      (K.bW om z):=congrArg _ apK.symm
   _=z:=(K.bW om).symm_apply_apply z
 rw [hz]
 exact aaY
lemma oR (om:K.acW) (T:K.bz.Triangle) (p:K.support) (hp:p.1∈K.eL T.1) :
  ((K.bW om).symm p).1=K.iA T p.1:=by
 let z:=(K.bW om).symm p;apply K.nH (K.cW T.2)
 ·exact K.pK om T p hp
 ·exact K.ot T p.1
 ·exact z.2.1.2
 ·exact K.adf T p.1
 ·calc
   K.gM z.1=(K.bW om z).1:=by rw [K.yR]
   _=p.1:=congrArg Subtype.val
    ((K.bW om).apply_symm_apply p)
   _=K.gM (K.iA T p.1):=(K.xT T p.1).symm
end bT
namespace a7
end a7
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
structure cj where
 n:ℕ
 three_le:3≤n
 vertex:ZMod n→aU
 af7:∀ i,vertex i≠vertex (i+1)
 afR:∀ i,
  segment ℝ (vertex i) (vertex (i+1))∩segment ℝ (vertex (i+1)) (vertex (i+2)) =
   {vertex (i+1)}
 adX:∀ i j,i≠j→i≠j+1→j≠i+1 →
  segment ℝ (vertex i) (vertex (i+1))∩segment ℝ (vertex j) (vertex (j+1))=∅
namespace cj
variable (J:cj)
instance:NeZero J.n:=⟨by have:=J.three_le; omega⟩
def lA (i:ZMod J.n):Set aU:=segment ℝ (J.vertex i) (J.vertex (i+1))
def carrier:Set aU:=⋃ i,J.lA i
def vd (z:ℂ) (hz:z≠0):Circle:=
 ⟨z / ‖z‖,by
  apply mem_sphere_zero_iff_norm.2
  rw [norm_div,arz,air,
   abs_of_pos (norm_pos_iff.mpr hz),div_self (norm_ne_zero_iff.mpr hz)]⟩
@[simp] theorem adY (z:ℂ) (hz:z≠0) :
  (vd z hz:ℂ)=z / ‖z‖:=rfl
def eJ:aU ≃ₗᵢ[ℝ] ℂ:=Complex.orthonormalBasisOneI.repr.symm
lemma lB (x:aU):‖eJ x‖=‖x‖:=eJ.norm_map x
def s7 (i:ZMod J.n):aU:=J.vertex (i+1) - J.vertex i
lemma acz (i:ZMod J.n):J.s7 i≠0:=by rw [s7,sub_ne_zero];exact (J.af7 i).symm
@[simp] theorem agJ (ρ:ℝ) (hρ:0 < ρ) (a:Circle) :
  vd ((ρ:ℂ)*(a:ℂ))
    (mul_ne_zero (by exact_mod_cast hρ.ne') a.coe_ne_zero)=a:=by apply aqr;rw [adY,norm_mul,akd,mul_one,arz,air,abs_of_pos hρ];field_simp [hρ.ne']
def afS (i:ZMod J.n):Circle:=
 vd (eJ (J.s7 i))
  (by simpa using eJ.injective.ne (J.acz i))
def ahe (i:ZMod J.n):ℝ:=‖J.s7 i‖
def nc (i:ZMod J.n) (x:aU):ℂ:=eJ (x - J.vertex i) / (J.afS i:ℂ)
@[simp] theorem akO (i:ZMod J.n) :
  J.nc i (J.vertex i)=0:=by simp [nc]
def an3 (i:ZMod J.n) (trim width:ℝ):Set aU:=
 {x | 2*trim < (J.nc i x).re ∧
  (J.nc i x).re < J.ahe i - 2*trim ∧ -width < (J.nc i x).im∧(J.nc i x).im < width}
structure asp where
 trim:ℝ
 width:ℝ
 auF:0 < trim
 atv:0 < width
 aqg:width < trim
 atw:∀ i:ZMod J.n,12*trim < J.ahe i
 an4:∀ i j:ZMod J.n,i≠j→i≠j+1 →
  ∀ y∈J.lA j,3*trim < dist (J.vertex i) y
 apL:∀ i:ZMod J.n,
  J.an3 i trim width∩J.carrier⊆J.lA i
variable (J:cj)
end cj
namespace cj
variable (J:cj)
structure arG where
 wF:Set aU
 arH:IsOpen wF
 apM:J.carrier⊆wF
 alX:aU
 alY:aU
 atx:alX∈(wF \ J.carrier)
 aty:alY∈(wF \ J.carrier)
 au7:∀ {P:aU},P∈(wF \ J.carrier) →
  JoinedIn (wF \ J.carrier) alX P ∨
   JoinedIn (wF \ J.carrier) alY P
 an5:J.carrier⊆closure
  {P | P∈(wF \ J.carrier)∧JoinedIn (wF \ J.carrier) alX P}
 an6:J.carrier⊆closure
  {P | P∈(wF \ J.carrier)∧JoinedIn (wF \ J.carrier) alY P}
end cj
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
def al:Fin 3→aU:=![!₂[(0:ℝ),0],!₂[(1:ℝ),0],!₂[(0:ℝ),1]]
lemma wG :
  ¬ Collinear ℝ ({!₂[(0:ℝ),0],!₂[(1:ℝ),0],!₂[(0:ℝ),1]}:Set aU):=by
 intro auG;obtain ⟨v,hv⟩:=(collinear_iff_of_mem (Set.mem_insert _ _)).mp auG;obtain ⟨rB,hB⟩:=hv !₂[(1:ℝ),0] (by simp)
 obtain ⟨rC,hC⟩:=hv !₂[(0:ℝ),1] (by simp)
 have hB0:=congrArg (fun p:aU=>p 0) hB
 have hC0:=congrArg (fun p:aU=>p 0) hC
 have hC1:=congrArg (fun p:aU=>p 1) hC
 simp only [awu,Matrix.cons_val_one,vadd_eq_add,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,add_zero] at hB0 hC0 hC1;rcases mul_eq_zero.mp hC0.symm with h | h
 ·rw [h,zero_mul] at hC1;exact one_ne_zero hC1
 ·rw [h,mul_zero] at hB0;exact one_ne_zero hB0
lemma cN :AffineIndependent ℝ al:=affineIndependent_iff_not_collinear_set.mpr wG
lemma jZ :Function.Injective al:=cN.injective
lemma f6 (a b c:Fin 3) (h:Function.Injective ![a,b,c]) :AffineIndependent ℝ
   ![al a,al b,al c]:=by
 have he:![al a,al b,al c]
   = al∘![a,b,c]:=by funext j;fin_cases j<;>rfl
 rw [he];exact cN.comp_embedding ⟨![a,b,c],h⟩
def lC:cj where
 n:=3
 three_le:=le_rfl
 vertex:=al
 af7:=fun i=>
  jZ.ne ((by decide:∀ j:ZMod 3,j≠j+1) i)
 afR:=by
  intro i
  have alZ:i=0∨i=1∨i=2:=by revert i; decide
  rcases alZ with rfl | rfl | rfl
  ·rw [show (0:ZMod 3)+1=1 by decide,show (0:ZMod 3)+2=2 by decide]
   exact gL
    (f6 0 1 2 (by decide))
  ·rw [show (1:ZMod 3)+1=2 by decide,show (1:ZMod 3)+2=0 by decide]
   exact gL
    (f6 1 2 0 (by decide))
  ·rw [show (2:ZMod 3)+1=0 by decide,show (2:ZMod 3)+2=1 by decide]
   exact gL
    (f6 2 0 1 (by decide))
 adX:=fun i j h₁ h₂ h₃=>
  absurd ((by decide:∀ i j:ZMod 3,i≠j→i≠j+1→j=i+1) i j h₁ h₂) h₃
def abb (p:Fin 3→aU)
  (hp:AffineIndependent ℝ p):AffineBasis (Fin 3) ℝ aU where
 toFun:=p
 ind':=hp
 tot':=hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [aU])
lemma vP (b:AffineBasis (Fin 3) ℝ aU) :
  interior (convexHull ℝ (Set.range b))={x | ∀ i,0 < b.coord i x}:=by
 have hC:convexHull ℝ (Set.range b)={x | ∀ i,0≤b.coord i x}:=
  b.convexHull_eq_nonneg_coord
 apply ase
 ·intro x hx
  have hxC:x∈convexHull ℝ (Set.range b):=interior_subset hx
  have an7:∀ i,0≤b.coord i x:=by rwa [hC] at hxC
  intro i
  apply lt_of_le_of_ne (an7 i)
  intro hzero
  have wH:b.coord i x=0:=hzero.symm
  have hxi:x≠b i:=by
   intro hxi
   rw [hxi,b.coord_apply_eq] at wH
   norm_num at wH
  obtain ⟨ε,hε,yO⟩:=Metric.mem_nhds_iff.mp
   (mem_interior_iff_mem_nhds.mp hx)
  let d:=dist (b i) x
  have hd:0 < d:=by
   dsimp [d]
   exact dist_pos.mpr hxi.symm
  let δ:=ε / (2*d)
  have hδ:0 < δ:=div_pos hε (mul_pos (by norm_num) hd)
  let y:=AffineMap.lineMap (b i) x (1+δ)
  have arL:y∈Metric.ball x ε:=by
   rw [atb]
   dsimp [y]
   rw [dist_lineMap_right,show (1:ℝ) - (1+δ)=-δ by ring,
    norm_neg,air,abs_of_pos hδ]
   change δ*d < ε
   dsimp [δ]
   have auH:d≠0:=hd.ne'
   have heq:ε / (2*d)*d=ε / 2:=by
    field_simp [auH]
   rw [heq]
   linarith
  have hyC:=yO arL
  have apN:0≤b.coord i y:=by
   rw [hC] at hyC
   exact hyC i
  have r8:b.coord i y=-δ:=by
   dsimp [y]
   rw [avY,b.coord_apply_eq,wH]
   simp [acX]
  rw [r8] at apN
  linarith
 ·intro x hx
  let P:Set aU:=⋂ i:Fin 3,(b.coord i) ⁻¹' Set.Ioi 0
  have arM:IsOpen P:=by
   dsimp [P]
   exact isOpen_iInter_of_finite fun i=>isOpen_Ioi.preimage
    (b.coord i).continuous_of_finiteDimensional
  have hxP:x∈P:=by
   simp only [P,Set.mem_iInter,avM,Set.mem_Ioi]
   exact hx
  apply interior_maximal _ arM hxP
  intro y hy
  rw [hC]
  intro i
  have:0 < b.coord i y:=by
   have hi:=Set.mem_iInter.mp hy i
   simpa only [avM,Set.mem_Ioi] using hi
  exact this.le
def c7:AffineBasis (Fin 3) ℝ aU:=abb al cN
def tA:Affine.Simplex ℝ aU 2 where
 points:=al
 independent:=cN
lemma kA :lC.carrier =
   frontier (convexHull ℝ (Set.range al)):=by
 let S:=tA;have acY:IsClosed (convexHull ℝ (Set.range al)):=((Set.finite_range al).isCompact_convexHull ℝ).isClosed;rw [acY.frontier_eq]
 have aaX:interior (convexHull ℝ (Set.range al)) =
   S.interior:=by
  have aa7:Set.range (c7:Fin 3→aU) =
    Set.range al:=rfl
  rw [←aa7,vP c7];ext x;simp only [Affine.Simplex.interior,Affine.Simplex.setInterior,atA];constructor
  ·intro hx;let w:Fin 3→ℝ:=fun i=>c7.coord i x
   refine ⟨w,c7.sum_coord_apply_eq_one x,?_,?_⟩
   ·intro i;have hi:=hx i;constructor
    ·exact hi
    ·have hsum:=c7.sum_coord_apply_eq_one x;rw [Fin.sum_univ_three] at hsum;have h0:=hx (0:Fin 3);have h1:=hx (1:Fin 3);have h2:=hx (2:Fin 3);fin_cases i<;>dsimp [w]<;>nlinarith
   ·exact c7.affineCombination_coord_eq_self x
  ·rintro ⟨w,hw,hwI,hwx⟩ i
   have auI:(Finset.univ.affineCombination ℝ
     (c7:Fin 3→aU)) w=x:=by
    have hb:(c7:Fin 3→aU) =
      al:=rfl
    rw [hb];simpa [S,tA] using hwx
   have r8:=congrArg (c7.coord i) auI.symm;rw [c7.coord_apply_combination_of_mem (ajL i) hw] at r8;exact r8▸(hwI i).1
 have acf:S.closedInterior =
   convexHull ℝ (Set.range al):=by exact (aj5 S).symm
 rw [←acf];change lC.carrier=S.closedInterior \ interior S.closedInterior;rw [show interior S.closedInterior=S.interior by rw [acf,aaX],S.closedInterior_sdiff_interior]
 have anc:(S.faceOpposite 0).closedInterior =
   segment ℝ (al 1) (al 2):=by
  rw [←aj5 (S.faceOpposite 0),S.range_faceOpposite_points]
  have oq:al '' ({0}ᶜ:Set (Fin 3)) =
    {al 1,al 2}:=by
   ext z;constructor
   ·rintro ⟨j,hj,rfl⟩;fin_cases j<;>simp at hj ⊢
   ·rintro (rfl | rfl)
    ·exact ⟨1,by decide,rfl⟩
    ·exact ⟨2,by decide,rfl⟩
  rw [show S.points=al by rfl,oq,convexHull_pair]
 have ane:(S.faceOpposite 1).closedInterior =
   segment ℝ (al 0) (al 2):=by
  rw [←aj5 (S.faceOpposite 1),S.range_faceOpposite_points]
  have oq:al '' ({1}ᶜ:Set (Fin 3)) =
    {al 0,al 2}:=by
   ext z;constructor
   ·rintro ⟨j,hj,rfl⟩;fin_cases j<;>simp at hj ⊢
   ·rintro (rfl | rfl)
    ·exact ⟨0,by decide,rfl⟩
    ·exact ⟨2,by decide,rfl⟩
  rw [show S.points=al by rfl,oq,convexHull_pair]
 have anf:(S.faceOpposite 2).closedInterior =
   segment ℝ (al 0) (al 1):=by
  rw [←aj5 (S.faceOpposite 2),S.range_faceOpposite_points]
  have oq:al '' ({2}ᶜ:Set (Fin 3)) =
    {al 0,al 1}:=by
   ext z;constructor
   ·rintro ⟨j,hj,rfl⟩;fin_cases j<;>simp at hj ⊢
   ·rintro (rfl | rfl)
    ·exact ⟨0,by decide,rfl⟩
    ·exact ⟨1,by decide,rfl⟩
  rw [show S.points=al by rfl,oq,convexHull_pair]
 ext x;simp only [cj.carrier,cj.lA,ak6];constructor
 ·rintro ⟨i,hi⟩;have ae6:∀ j:ZMod 3,j=0∨j=1∨j=2:=by decide
  have alZ:i=0∨i=1∨i=2:=ae6 i;rcases alZ with rfl | rfl | rfl
  ·refine ⟨2,?_⟩;rw [anf]
   change x∈segment ℝ (al 0)
    (al ((0:ZMod 3)+(1:ZMod 3))) at hi
   rw [show (0:ZMod 3)+(1:ZMod 3)=1 by decide] at hi
   convert hi using 1; rfl
  ·refine ⟨0,?_⟩;rw [anc]
   change x∈segment ℝ (al 1)
    (al ((1:ZMod 3)+(1:ZMod 3))) at hi
   rw [show (1:ZMod 3)+(1:ZMod 3)=2 by decide] at hi
   convert hi using 1; rfl
  ·refine ⟨1,?_⟩;rw [ane,segment_symm]
   change x∈segment ℝ (al 2)
    (al ((2:ZMod 3)+(1:ZMod 3))) at hi
   rw [show (2:ZMod 3)+(1:ZMod 3)=0 by decide] at hi
   convert hi using 1; rfl
 ·rintro ⟨i,hi⟩;have ae6:∀ j:Fin 3,j=0∨j=1∨j=2:=by decide
  rcases ae6 i with rfl | rfl | rfl
  ·rw [anc] at hi;refine ⟨1,?_⟩
   change x∈segment ℝ (al 1)
    (al ((1:ZMod 3)+(1:ZMod 3)))
   rw [show (1:ZMod 3)+(1:ZMod 3)=2 by decide]
   convert hi using 1; rfl
  ·rw [ane] at hi;refine ⟨2,?_⟩
   change x∈segment ℝ (al 2)
    (al ((2:ZMod 3)+(1:ZMod 3)))
   rw [show (2:ZMod 3)+(1:ZMod 3)=0 by decide,segment_symm]
   exact hi
  ·rw [anf] at hi;refine ⟨0,?_⟩
   change x∈segment ℝ (al 0)
    (al ((0:ZMod 3)+(1:ZMod 3)))
   rw [show (0:ZMod 3)+(1:ZMod 3)=1 by decide]
   convert hi using 1; rfl
abbrev aG:bT where
 Vertex:=Fin 3
 position:=al
 dD:=jZ
 fv:=Finset.univ.powerset.filter (·.Nonempty)
 nonempty_of_mem:=fun _ hs=>(aba.mp hs).2
 card_le_three:=by decide
 down_closed:=by decide
 affineIndependent:=fun s _=>cN.comp_embedding (Function.Embedding.subtype _)
 sY:=by
  intro s _ t _;classical
  have hS:AffineIndependent ℝ
    ((↑):(Finset.univ.image al)→aU):=
   pE cN fun a ha=>by
    obtain ⟨i,_,hi⟩:=aqJ.mp ha;exact ⟨i,hi⟩
  have agT:=hS.convexHull_inter
   (t₁:=s.image al) (t₂:=t.image al)
   (amK (amQ s))
   (amK (amQ t))
  rw [←atz,←avx s t jZ] at agT;simpa [aqN] using agT.symm
@[simp] theorem ln :
  aG.position=al:=rfl
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aV
open scoped BigOperators Topology
lemma jJ:aG.acW:=by
 intro s hs;refine ⟨Finset.univ,?_,amQ s,?_⟩
 ·change (Finset.univ:Finset (Fin 3)) ∈
   (Finset.univ.powerset.filter fun t:Finset (Fin 3)=>t.Nonempty)
  simp
 ·change (Finset.univ:Finset (Fin 3)).card=3;decide
lemma kp :
  (Finset.univ:Finset (Fin 3))∈aG.cells:=by
 change (Finset.univ:Finset (Fin 3)) ∈
  (Finset.univ.powerset.filter fun t:Finset (Fin 3)=>t.Nonempty).filter
   fun t=>t.card=3
 decide
def kB :aG.bz.Triangle:=⟨Finset.univ,kp⟩
lemma eV :aG.support =
   convexHull ℝ (Set.range al):=by
 apply ase
 ·intro x hx;rw [bT.support] at hx;obtain ⟨s,hs,hxs⟩:=Set.mem_iUnion₂.mp hx;rw [bT.eL] at hxs;apply convexHull_mono _ hxs;rintro y ⟨i,hi,rfl⟩;exact ⟨i,rfl⟩
 ·intro x hx
  apply aG.zE
   (aG.cW kp)
  rw [bT.eL]
  change x∈convexHull ℝ
   (al '' ((Finset.univ:Finset (Fin 3)):Set (Fin 3)))
  simpa only [Finset.coe_univ,Set.image_univ] using hx
lemma uG :aG.eL (Finset.univ:Finset (Fin 3)) =
   aG.support:=by
 rw [bT.eL,ln]
 change convexHull ℝ
  (al '' ((Finset.univ:Finset (Fin 3)):Set (Fin 3)))=_
 rw [Finset.coe_univ,Set.image_univ,←eV]
lemma kU :
  wk aG.support:=by exact ⟨al,cN,eV⟩
namespace a7
variable (K:a7)
@[simp] theorem amu (i:ZMod 3) :
  (ZMod.finEquiv 3).symm i=i:=rfl
def f2 (t:K.Face):Fin 3 ↪ K.Vertex where
 toFun i:=(K.b8 t i).1
 inj':=fun _ _ hij=>(K.b8 t).injective (aa5 hij)
lemma zI (t:K.Face) (i:ZMod 3) :K.f2 t ((ZMod.finEquiv 3).symm i)=K.cZ t i:=rfl
abbrev fE (t:K.Face):={x:K.bc // x∈K.b4 t.1}
def iL (t:K.Face) (x:K.fE t) :
  aG.aA.bc:=by
 let z:Fin 3→ℝ:=fun i=>x.1.1 (K.b8 t i).1
 refine ⟨z,⟨?_,?_⟩,⟨Finset.univ,kp,?_⟩⟩
 ·intro i;exact x.1.2.1.1 _
 ·calc
   ∑ i,z i=∑ v:t.1,x.1.1 v.1:=(K.b8 t).sum_comp (fun v:t.1=>x.1.1 v.1)
   _=∑ v∈t.1,x.1.1 v:=by rw [alb]
   _=∑ v,x.1.1 v:=arv (amQ t.1) fun v _ hv=>x.2 v hv
   _=1:=x.1.2.1.2
 ·intro i hi;exact (hi (ajL i)).elim
def eu (t:K.Face)
  (z:aG.aA.bc):K.fE t:=by
 let x:K.Vertex→ℝ:=fun v=>
  if hv:v∈t.1 then z.1 ((K.b8 t).symm ⟨v,hv⟩) else 0
 refine ⟨⟨x,⟨?_,?_⟩,⟨t.1,t.2,?_⟩⟩,?_⟩
 ·intro v
  dsimp [x]
  split_ifs with hv
  ·exact z.2.1.1 _
  ·exact le_rfl
 ·calc
   ∑ v,x v=∑ v∈t.1,x v:=
    (arv (amQ t.1) fun v _ hv=>by
     simp [x,hv]).symm
   _=∑ v:t.1,z.1 ((K.b8 t).symm v):=by
    rw [←alb]
    apply ajN rfl
    intro v hv
    simp [x,v.2]
   _=∑ i:Fin 3,z.1 i:=
    (K.b8 t).symm.sum_comp (fun i:Fin 3=>z.1 i)
   _=1:=z.2.1.2
 ·intro v hv
  simp [x,hv]
 ·intro v hv
  simp [x,hv]
@[simp] theorem tX (t:K.Face) (x:K.fE t) :
  K.eu t (K.iL t x)=x:=by
 apply aa5;apply aa5;funext v;by_cases hv:v∈t.1
 ·simp [eu,iL,hv]
 ·simp [eu,hv,x.2 v hv]
@[simp] theorem tY (t:K.Face)
  (z:aG.aA.bc) :
  K.iL t (K.eu t z)=z:=by apply aa5;funext i;simp [iL,eu]
lemma ve (t:K.Face) :
  Continuous (K.iL t):=by
 apply af3;apply continuous_pi;intro i
 exact ((continuous_apply (K.b8 t i).1).comp continuous_subtype_val).comp
  continuous_subtype_val
def adg (t:K.Face) :
  K.fE t≃ₜaG.aA.bc:=by
 let e:K.fE t ≃ aG.aA.bc:={
  toFun:=K.iL t
  invFun:=K.eu t
  left_inv:=K.tX t
  right_inv:=K.tY t}
 letI:CompactSpace (K.fE t):=isCompact_iff_compactSpace.mp (K.r7 t.1).isCompact
 exact Continuous.homeoOfEquivCompactToT2 (f:=e)
  (K.ve t)
def xU (t:K.Face) :K.fE t≃ₜaG.support:=
 (K.adg t).trans
  (aG.bW jJ)
def iU (t:K.Face) :(Fin 3→ℝ) →ᵃ[ℝ] (K.Vertex→ℝ):=
 AffineMap.pi fun v=>
  if hv:v∈t.1 then
   (LinearMap.proj ((K.b8 t).symm ⟨v,hv⟩)).toAffineMap
  else
   AffineMap.const ℝ (Fin 3→ℝ) 0
@[simp] theorem lq (t:K.Face)
  (z:Fin 3→ℝ) {v:K.Vertex} (hv:v∈t.1) :
  K.iU t z v =
   z ((K.b8 t).symm ⟨v,hv⟩):=by simp [iU,hv]
@[simp] theorem qw (t:K.Face)
  (z:Fin 3→ℝ) {v:K.Vertex} (hv:v∉t.1) :
  K.iU t z v=0:=by simp [iU,hv]
def fJ (t:K.Face) :aU →ᵃ[ℝ] (K.Vertex→ℝ):=
 (K.iU t).comp
  (aG.iA kB)
lemma lr (t:K.Face) (j:Fin 3) :
  K.fJ t (al j) =
   Pi.single (K.f2 t j) 1:=by
 have hc:=aG.aeI
  kB (v:=j) (by
   change j∈(Finset.univ:Finset (Fin 3))
   simp)
 rw [ln] at hc
 funext v
 by_cases hv:v∈t.1
 ·rw [fJ,avl,
   K.lq _ _ hv,hc]
  by_cases hvj:v=K.f2 t j
  ·have hkj:(K.b8 t).symm ⟨v,hv⟩=j:=by
    apply (K.b8 t).injective
    rw [(K.b8 t).apply_symm_apply]
    apply aa5
    exact hvj
   rw [hkj,hvj]
   simp
  ·have hkj:(K.b8 t).symm ⟨v,hv⟩≠j:=by
    intro h
    apply hvj
    change v=(K.b8 t j).1
    exact congrArg Subtype.val ((K.b8 t).symm_apply_eq.mp h)
   simp [hkj,hvj]
 ·rw [fJ,avl,
   K.qw _ _ hv]
  have hvj:v≠K.f2 t j:=by
   intro hvj
   apply hv
   rw [hvj]
   exact (K.b8 t j).2
  simp [hvj]
lemma yi (t:K.Face)
  (p:aG.support) :
  ((K.xU t).symm p).1.1=K.fJ t p.1:=by
 let z:=(aG.bW
  jJ).symm p
 have hz:z.1=aG.iA
   kB p.1:=by
  apply aG.oR
   jJ kB p
  change p.1∈aG.eL
   (Finset.univ:Finset (Fin 3))
  rw [uG];exact p.2
 change (K.eu t z).1.1=K.fJ t p.1;funext v;by_cases hv:v∈t.1
 ·simp only [eu,dif_pos hv,
   fJ,avl,
   K.lq _ _ hv]
  exact congrFun hz ((K.b8 t).symm ⟨v,hv⟩)
 ·simp [eu,fJ,hv]
end a7
end aV
end ai
end Topology
end aL
end
noncomputable section
namespace aL.Topology.ai
open Complex
namespace Circle
def direction (z:ℂ) (hz:z≠0):Circle:=
 ⟨z / ‖z‖,by
  apply mem_sphere_zero_iff_norm.mpr;rw [norm_div,norm_real,air,abs_norm];exact div_self (norm_ne_zero_iff.mpr hz)⟩
@[simp]
lemma zJ (z:ℂ) (hz:z≠0) :(direction z hz:ℂ)=z / ‖z‖:=rfl
lemma adZ :
  Continuous (fun w:{w:ℂ // w≠0}=>direction (w:ℂ) w.property):=by
 apply continuous_induced_rng.2;change Continuous (fun w:{w:ℂ // w≠0}=>(w:ℂ) / ‖(w:ℂ)‖)
 have wI:Continuous (fun w:{w:ℂ // w≠0}=>(‖(w:ℂ)‖:ℂ)):=aey.comp continuous_subtype_val.norm
 exact continuous_subtype_val.div₀ wI fun w=>ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.property)
def gp (h:Circle≃ₜCircle) (z:ℂ):ℂ:=
 if hz:z=0 then 0
 else (‖z‖:ℂ)*(h (direction z hz):ℂ)
@[simp]
lemma ahV (h:Circle≃ₜCircle) :
  gp h 0=0:=by simp [gp]
lemma ou (h:Circle≃ₜCircle) {z:ℂ} (hz:z≠0) :
  gp h z=(‖z‖:ℂ)*(h (direction z hz):ℂ):=by simp [gp,hz]
@[simp]
lemma pL (h:Circle≃ₜCircle) (z:ℂ) :
  ‖gp h z‖=‖z‖:=by
 by_cases hz:z=0
 ·subst z;simp
 ·rw [ou h hz,norm_mul,akd];simp
lemma aad (h:Circle≃ₜCircle) {z:ℂ} (hz:z≠0) :
  gp h z≠0:=by rw [←norm_ne_zero_iff,pL];exact norm_ne_zero_iff.mpr hz
lemma aeJ (h:Circle≃ₜCircle) {z:ℂ} (hz:z≠0) :direction (gp h z) (aad h hz) =
   h (direction z hz):=by apply aa5;rw [zJ,ou h hz];simp only [norm_mul,akd,mul_one,norm_real,air,abs_norm];field_simp [norm_ne_zero_iff.mpr hz]
lemma wJ (h:Circle≃ₜCircle) (z:ℂ) :
  gp h.symm (gp h z)=z:=by
 by_cases hz:z=0
 ·subst z;simp
 ·rw [ou h.symm (aad h hz),
   aeJ h hz,h.symm_apply_apply,pL,zJ]
  field_simp [norm_ne_zero_iff.mpr hz]
lemma y1 (h:Circle≃ₜCircle) :
  ContinuousAt (gp h) 0:=by rw [Metric.continuousAt_iff];intro ε hε;refine ⟨ε,hε,?_⟩;intro z hz;rw [ahV,dist_zero_right,pL,←dist_zero_right];exact hz
lemma yj (h:Circle≃ₜCircle) {z:ℂ} (hz:z≠0) :
  ContinuousAt (gp h) z:=by
 have ang :
   Continuous (fun w:{w:ℂ // w≠0}=>gp h w):=by
  have heq :
    (fun w:{w:ℂ // w≠0}=>gp h w) =
     fun w:{w:ℂ // w≠0}=>(‖(w:ℂ)‖:ℂ) *
      (h (direction (w:ℂ) w.property):ℂ):=by
   funext w
   exact ou h w.property
  rw [heq]
  have wI:Continuous (fun w:{w:ℂ // w≠0}=>
    (‖(w:ℂ)‖:ℂ)):=
   aey.comp continuous_subtype_val.norm
  exact wI.mul
   (continuous_subtype_val.comp (h.continuous.comp adZ))
 have hOn:ContinuousOn (gp h) ({0}ᶜ:Set ℂ):=by
  rw [continuousOn_iff_continuous_restrict]
  exact ang
 exact (hOn z hz).continuousAt (isOpen_compl_singleton.mem_nhds hz)
lemma wK (h:Circle≃ₜCircle) :
  Continuous (gp h):=by
 rw [continuous_iff_continuousAt];intro z;by_cases hz:z=0
 ·subst z;exact y1 h
 ·exact yj h hz
@[simp]
lemma aiT (h:Circle≃ₜCircle) (z:Circle) :
  gp h (z:ℂ)=(h z:ℂ):=by
 rw [ou h z.coe_ne_zero,z.norm_coe]
 have f3:direction (z:ℂ) z.coe_ne_zero=z:=by
  apply aqr
  rw [zJ,z.norm_coe]
  simp
 rw [f3]
 simp
end Circle
namespace af
def gz {n m:ℕ} (h:Circle≃ₜCircle) :
  af n≃ₜaf m where
 toFun z:=⟨Circle.gp h z.val,by
  rw [acg,dist_zero_right,Circle.pL];simpa only [acg,dist_zero_right] using z.property⟩
 invFun z:=⟨Circle.gp h.symm z.val,by
  rw [acg,dist_zero_right,Circle.pL];simpa only [acg,dist_zero_right] using z.property⟩
 left_inv:=by intro z;apply af.ext;exact Circle.wJ h z.val
 right_inv:=by intro z;apply af.ext;exact Circle.wJ h.symm z.val
 continuous_toFun:=by apply continuous_induced_rng.2;exact Circle.wK h |>.comp af.continuous_val
 continuous_invFun:=by apply continuous_induced_rng.2;exact Circle.wK h.symm |>.comp af.continuous_val
@[simp]
lemma aiU {n m:ℕ} (h:Circle≃ₜCircle) (z:af n) :(gz (n:=n) (m:=m) h z).val =
   Circle.gp h z.val:=rfl
@[simp]
lemma gC {n m:ℕ} (h:Circle≃ₜCircle) (z:Circle) :
  gz h (bo n z)=bo m (h z):=by apply af.ext;exact Circle.aiT h z
end af
end aL.Topology.ai
end
noncomputable section
open Set Topology
namespace aL
namespace Topology
namespace ai
open aV
namespace abd
local instance:Fact (0 < (3:ℝ)):=⟨by norm_num⟩
abbrev vf:=aV.aG.support
abbrev ea:=frontier aV.aG.support
def bk (x:ℝ):aV.aU:=
 if x≤1 then
  AffineMap.lineMap (k:=ℝ)
   (aV.al 0) (aV.al 1) x
 else if x≤2 then
  AffineMap.lineMap (k:=ℝ)
   (aV.al 1) (aV.al 2) (x - 1)
 else
  AffineMap.lineMap (k:=ℝ)
   (aV.al 2) (aV.al 0) (x - 2)
lemma abe:Continuous bk:=by
 unfold bk
 apply ar3
  (by fun_prop)
  (by
   apply ar3 (by fun_prop) (by fun_prop)
    continuous_id continuous_const
   intro x hx;change x=2 at hx;subst x;norm_num [acX])
  continuous_id continuous_const
 intro x hx;change x=1 at hx;subst x;norm_num [acX]
@[simp]
lemma afj :
  bk 0=aV.al 0:=by simp [bk]
@[simp]
lemma anC :
  bk 1=aV.al 1:=by simp [bk]
@[simp]
lemma anD :
  bk 2=aV.al 2:=by norm_num [bk]
@[simp]
lemma aeK :
  bk 3=aV.al 0:=by norm_num [bk]
lemma zK {x:ℝ} (hx:x∈Set.Icc (0:ℝ) 3) :
  bk x∈ea:=by
 change bk x ∈
  frontier aV.aG.support
 rw [aV.eV,←aV.kA];by_cases pF:x≤1
 ·apply ak6.mpr;refine ⟨(0:ZMod 3),?_⟩;erw [aV.cj.lA,segment_eq_image_lineMap];refine ⟨x,⟨hx.1,pF⟩,?_⟩
  change
   AffineMap.lineMap (k:=ℝ)
     (aV.al 0)
     (aV.al 1) x =
    bk x
  rw [bk,if_pos pF]
 ·have alA:1 < x:=lt_of_not_ge pF;by_cases hx2:x≤2
  ·apply ak6.mpr;refine ⟨(1:ZMod 3),?_⟩;erw [aV.cj.lA,segment_eq_image_lineMap];refine ⟨x - 1,⟨by linarith,by linarith⟩,?_⟩
   change
    AffineMap.lineMap (k:=ℝ)
      (aV.al 1)
      (aV.al 2) (x - 1) =
     bk x
   rw [bk,if_neg pF,if_pos hx2]
  ·have auJ:2 < x:=lt_of_not_ge hx2;apply ak6.mpr;refine ⟨(2:ZMod 3),?_⟩;erw [aV.cj.lA,segment_eq_image_lineMap];refine ⟨x - 2,⟨by linarith,by linarith [hx.2]⟩,?_⟩
   change
    AffineMap.lineMap (k:=ℝ)
      (aV.al 2)
      (aV.al 0) (x - 2) =
     bk x
   rw [bk,if_neg pF,if_neg hx2]
def fl (x:Set.Icc (0:ℝ) (0+3)) :ea:=⟨bk x,zK (by simpa only [zero_add] using x.2)⟩
lemma y2:Continuous fl:=by apply af3;exact abe.comp continuous_subtype_val
lemma ov :
  fl ⟨0,by norm_num⟩ =
   fl ⟨3,by norm_num⟩:=by apply aa5;exact afj.trans aeK.symm
lemma ad0 (x y:Set.Icc (0:ℝ) (0+3)) (h:bk x=bk y) :x=y ∨
   (x=⟨0,by norm_num⟩∧y=⟨3,by norm_num⟩) ∨
   (x=⟨3,by norm_num⟩∧y=⟨0,by norm_num⟩):=by
 have hx0:0≤(x:ℝ):=x.2.1;have hx3:(x:ℝ)≤3:=by simpa only [zero_add] using x.2.2
 have hy0:0≤(y:ℝ):=y.2.1;have hy3:(y:ℝ)≤3:=by simpa only [zero_add] using y.2.2
 have h0:=congrArg (fun p:aV.aU=>p 0) h
 have h1:=congrArg (fun p:aV.aU=>p 1) h
 by_cases pF:(x:ℝ)≤1
 ·by_cases uv:(y:ℝ)≤1
  ·left;apply aa5;simp only [Fin.isValue,bk,pF,↓reduceIte,aV.al,awu,Matrix.cons_val_one,acX,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,mul_zero,mul_one,zero_add,uv] at h0;exact h0
  ·have aju:1 < (y:ℝ):=lt_of_not_ge uv;by_cases hy2:(y:ℝ)≤2
   ·simp [bk,pF,uv,hy2,aV.al,
     acX] at h0 h1
    exfalso;linarith
   ·right;left;have auK:2 < (y:ℝ):=lt_of_not_ge hy2;simp [bk,pF,uv,hy2,aV.al,acX] at h0 h1;constructor<;>apply aa5<;>simp_all ; linarith
 ·have alA:1 < (x:ℝ):=lt_of_not_ge pF;by_cases hx2:(x:ℝ)≤2
  ·by_cases uv:(y:ℝ)≤1
   ·simp [bk,pF,hx2,uv,aV.al,
     acX] at h0 h1
    exfalso;linarith
   ·have aju:1 < (y:ℝ):=lt_of_not_ge uv;by_cases hy2:(y:ℝ)≤2
    ·left;apply aa5;simp [bk,pF,hx2,uv,hy2,aV.al,acX] at h0 h1;linarith
    ·have auK:2 < (y:ℝ):=lt_of_not_ge hy2;simp [bk,pF,hx2,uv,hy2,aV.al,acX] at h0 h1;exfalso;linarith
  ·have auJ:2 < (x:ℝ):=lt_of_not_ge hx2;by_cases uv:(y:ℝ)≤1
   ·right;right;simp [bk,pF,hx2,uv,aV.al,acX] at h0 h1;constructor<;>apply aa5<;>simp_all ; linarith
   ·have aju:1 < (y:ℝ):=lt_of_not_ge uv;by_cases hy2:(y:ℝ)≤2
    ·simp [bk,pF,hx2,uv,hy2,
      aV.al,acX] at h0 h1
     exfalso;linarith
    ·left;apply aa5;simp [bk,pF,hx2,uv,hy2,aV.al,acX] at h0 h1;linarith
def ma :
  Quot (AddCircle.EndpointIdent (3:ℝ) 0)→ea:=
 Quot.lift fl (by
  rintro _ _ ⟨_⟩;simpa only [zero_add] using ov)
lemma zL:Continuous ma:=by exact continuous_quot_lift _ y2
lemma aar:Function.Injective ma:=by
 intro q r;induction q using avP with
 | _ x=>
   induction r using avP with
   | _ y=>
     intro h;change fl x=fl y at h;have qt:bk x=bk y:=congrArg Subtype.val h;rcases ad0 x y qt with cb | al0 | al0
     ·subst y;rfl
     ·rcases al0 with ⟨rfl,rfl⟩
      have adL :
        AddCircle.EndpointIdent (3:ℝ) 0
         ⟨0,by norm_num⟩ ⟨0+3,by norm_num⟩:=AddCircle.EndpointIdent.mk
      simpa only [zero_add] using Quot.sound adL
     ·rcases al0 with ⟨rfl,rfl⟩
      have adL :
        AddCircle.EndpointIdent (3:ℝ) 0
         ⟨0,by norm_num⟩ ⟨0+3,by norm_num⟩:=AddCircle.EndpointIdent.mk
      simpa only [zero_add] using (Quot.sound adL).symm
lemma zM:Function.Surjective ma:=by
 intro p;have aiu:p.1∈aV.lC.carrier:=by rw [aV.kA,←aV.eV];exact p.2
 change p.1 ∈
  ⋃ i:ZMod 3,aV.lC.lA i at aiu
 obtain ⟨i,hi⟩:=ak6.mp aiu;fin_cases i
 ·change p.1∈segment ℝ
   (aV.al 0) (aV.al 1) at hi
  rw [segment_eq_image_lineMap] at hi;obtain ⟨t,ht,htp⟩:=hi;let x:Set.Icc (0:ℝ) (0+3):=⟨t,ht.1,by norm_num; linarith [ht.2]⟩;refine ⟨Quot.mk _ x,?_⟩;change fl x=p;apply aa5;change bk t=p.1;rw [bk,if_pos ht.2];exact htp
 ·change p.1∈segment ℝ
   (aV.al 1) (aV.al 2) at hi
  rw [segment_eq_image_lineMap] at hi;obtain ⟨t,ht,htp⟩:=hi;let x:Set.Icc (0:ℝ) (0+3):=⟨1+t,by linarith [ht.1],by norm_num; linarith [ht.2]⟩;refine ⟨Quot.mk _ x,?_⟩;change fl x=p;apply aa5;change bk (1+t)=p.1;by_cases ht0:t=0
  ·subst t;simpa [aV.al] using htp
  ·have al1:0 < t:=lt_of_le_of_ne ht.1 (ann ht0);rw [bk,if_neg (by linarith),if_pos (by linarith [ht.2])]
   convert htp using 1; ring
 ·change p.1∈segment ℝ
   (aV.al 2) (aV.al 0) at hi
  rw [segment_eq_image_lineMap] at hi;obtain ⟨t,ht,htp⟩:=hi;let x:Set.Icc (0:ℝ) (0+3):=⟨2+t,by linarith [ht.1],by norm_num; linarith [ht.2]⟩;refine ⟨Quot.mk _ x,?_⟩;change fl x=p;apply aa5;change bk (2+t)=p.1;by_cases ht0:t=0
  ·subst t;simpa [aV.al] using htp
  ·have al1:0 < t:=lt_of_le_of_ne ht.1 (ann ht0);rw [bk,if_neg (by linarith),if_neg (by linarith)]
   convert htp using 1; ring
def lK :AddCircle (3:ℝ)≃ₜea:=
 let e:AddCircle (3:ℝ) ≃ ea:=
  (AddCircle.equivIccQuot 3 0).trans
   (Equiv.ofBijective ma ⟨aar,zM⟩)
 Continuous.homeoOfEquivCompactToT2 (f:=e) (by
  exact zL.comp (AddCircle.homeoIccQuot 3 0).continuous)
def cY :Circle≃ₜea:=
 (AddCircle.homeomorphCircle (by norm_num:(3:ℝ)≠0)).symm.trans
  lK
lemma s8
  {x:ℝ} (hx:x∈Set.Icc (0:ℝ) 3) :
  lK (x:AddCircle (3:ℝ)) =
   fl
    ⟨x,by simpa only [zero_add] using hx⟩:=by
 by_cases hx3:x=3
 ·subst x;rw [show (↑(3:ℝ):AddCircle (3:ℝ))=0 by exact AddCircle.coe_period (3:ℝ)]
  have hzero:(0:ℝ)∈Set.Ico (0:ℝ) 3:=by norm_num
  have wH:(0:ℝ)∈Set.Ico (0:ℝ) (0+3):=by simpa only [zero_add] using hzero
  change
   ma
     (AddCircle.equivIccQuot 3 0 (0:AddCircle (3:ℝ))) =
    fl ⟨3,by norm_num⟩
  have he:=(AddCircle.equivIco (3:ℝ) 0).apply_symm_apply ⟨0,wH⟩
  change AddCircle.equivIco (3:ℝ) 0 (0:AddCircle (3:ℝ)) =
   ⟨0,wH⟩ at he
  rw [show AddCircle.equivIccQuot 3 0 (0:AddCircle (3:ℝ)) =
    Quot.mk _ ⟨0,by norm_num⟩ by
   change Quot.mk _ (Set.inclusion aq7
    (AddCircle.equivIco 3 0 (0:AddCircle (3:ℝ))))=_
   rw [he]]
  exact ov
 ·have as1:x∈Set.Ico (0:ℝ) 3:=⟨hx.1,hx.2.lt_of_ne hx3⟩;have anh:x∈Set.Ico (0:ℝ) (0+3):=by simpa only [zero_add] using as1
  change
   ma
     (AddCircle.equivIccQuot 3 0 (x:AddCircle (3:ℝ))) =
    fl ⟨x,by simpa only [zero_add] using hx⟩
  have he:=(AddCircle.equivIco (3:ℝ) 0).apply_symm_apply ⟨x,anh⟩
  change AddCircle.equivIco (3:ℝ) 0 (x:AddCircle (3:ℝ)) =
   ⟨x,anh⟩ at he
  rw [show AddCircle.equivIccQuot 3 0 (x:AddCircle (3:ℝ)) =
    Quot.mk _ ⟨x,by simpa only [zero_add] using hx⟩ by
   change Quot.mk _ (Set.inclusion aq7
    (AddCircle.equivIco 3 0 (x:AddCircle (3:ℝ))))=_
   rw [he]]
  rfl
lemma o5
  (i:Fin 3) (t:unitInterval) :
  cY
    (Circle.exp (af.aP i t)) =
   ⟨AffineMap.lineMap (k:=ℝ)
     (aV.al i)
     (aV.al (finRotate 3 i)) t,
    by
     change
      AffineMap.lineMap (k:=ℝ)
        (aV.al i)
        (aV.al (finRotate 3 i)) t ∈
       frontier aV.aG.support
     rw [aV.eV,
      ←aV.kA]
     apply ak6.mpr
     refine ⟨(i:ZMod 3),?_⟩
     erw [aV.cj.lA,segment_eq_image_lineMap]
     refine ⟨t,t.2,?_⟩
     congr 2; fin_cases i<;>rfl⟩:=by
 let x:ℝ:=i+t
 have hx:x∈Set.Icc (0:ℝ) 3:=by
  have hi0:(0:ℝ)≤(i:ℕ):=by positivity
  have hi2:(i:ℕ)≤2:=Nat.le_of_lt_succ i.isLt
  have awC:((i:ℕ):ℝ)≤2:=by exact_mod_cast hi2
  constructor
  ·dsimp [x]
   exact add_nonneg hi0 t.2.1
  ·dsimp [x]
   linarith [t.2.2]
 have aaQ :
   AddCircle.homeomorphCircle (by norm_num:(3:ℝ)≠0)
     (x:AddCircle (3:ℝ)) =
    Circle.exp (af.aP i t):=by
  rw [anl]
  change Circle.exp (2*Real.pi / 3*x) =
   Circle.exp (af.aP i t)
  congr 1
  dsimp [x]
  unfold af.aP
  push_cast
  ring
 change
  lK
    ((AddCircle.homeomorphCircle
     (by norm_num:(3:ℝ)≠0)).symm
      (Circle.exp (af.aP i t)))=_
 rw [←aaQ,ail,
  s8 hx]
 apply aa5
 change bk x =
  AffineMap.lineMap (k:=ℝ)
   (aV.al i)
   (aV.al (finRotate 3 i)) t
 have apO:i=0∨i=1∨i=2:=by
  fin_cases i<;>simp
 rcases apO with rfl | rfl | rfl
 ·have ahg:x=(t:ℝ):=by simp [x]
  have yh:finRotate 3 (0:Fin 3)=1:=rfl
  rw [ahg,yh,bk,if_pos t.2.2]
 ·have ahg:x=1+(t:ℝ):=by norm_num [x]
  have yh:finRotate 3 (1:Fin 3)=2:=rfl
  rw [ahg,yh]
  by_cases ht0:(t:ℝ)=0
  ·have ht:t=0:=aa5 ht0
   subst t
   norm_num [bk,acX]
  ·have al1:0 < (t:ℝ):=
    lt_of_le_of_ne t.2.1 (ann ht0)
   rw [bk,if_neg (by linarith),
    if_pos (by linarith [t.2.2])]
   congr 2
   ring
 ·have ahg:x=2+(t:ℝ):=by norm_num [x]
  have yh:finRotate 3 (2:Fin 3)=0:=rfl
  rw [ahg,yh]
  by_cases ht0:(t:ℝ)=0
  ·have ht:t=0:=aa5 ht0
   subst t
   norm_num [bk,acX]
  ·have al1:0 < (t:ℝ):=
    lt_of_le_of_ne t.2.1 (ann ht0)
   rw [bk,if_neg (by linarith),
    if_neg (by linarith)]
   congr 2
   ring
lemma j0 :
  ∃ h:aV.aU≃ₜℂ,
   h '' aV.aG.support=Metric.closedBall 0 1 ∧
   h '' frontier aV.aG.support=Metric.sphere 0 1:=by
 obtain ⟨g,_hinterior,agy,y3⟩:=
  exists_homeomorph_image_interior_closure_frontier_eq_unitBall
   aV.kU.convex
   aV.kU.afN.nonempty
   aV.aG.js.isBounded
 let h:aV.aU≃ₜℂ:=g.trans aV.cj.eJ.toHomeomorph
 have yO :
   aV.cj.eJ ''
     Metric.closedBall (0:aV.aU) 1 =
    Metric.closedBall (0:ℂ) 1:=by
  ext z;constructor
  ·rintro ⟨x,hx,rfl⟩
   simpa [acg,
    aV.cj.lB] using hx
  ·intro hz;refine ⟨aV.cj.eJ.symm z,?_,by simp⟩
   simpa [acg,
    aV.cj.lB] using hz
 have apP :
   aV.cj.eJ ''
     Metric.sphere (0:aV.aU) 1 =
    Metric.sphere (0:ℂ) 1:=by
  ext z;constructor
  ·rintro ⟨x,hx,rfl⟩
   simpa [atl,
    aV.cj.lB] using hx
  ·intro hz;refine ⟨aV.cj.eJ.symm z,?_,by simp⟩
   simpa [atl,
    aV.cj.lB] using hz
 refine ⟨h,?_,?_⟩
 ·rw [show h '' aV.aG.support =
    aV.cj.eJ ''
     (g '' aV.aG.support) by rw [av2];rfl]
  have agv :
    g '' aV.aG.support =
     Metric.closedBall (0:aV.aU) 1:=by
   simpa only [
    aV.aG.js.isClosed.closure_eq]
    using agy
  rw [agv,yO]
 ·rw [show h '' frontier aV.aG.support =
    aV.cj.eJ ''
     (g '' frontier aV.aG.support) by rw [av2];rfl]
  rw [y3,apP]
def bh:aV.aU≃ₜℂ:=Classical.choose j0
lemma kC :bh '' aV.aG.support = Metric.closedBall 0 1:=(aev j0).1
lemma kD :bh '' frontier aV.aG.support = Metric.sphere 0 1:=(aev j0).2
def oS :
  vf≃ₜaf 3 where
 toFun z:=
  ⟨bh z.1,by
   rw [←kC];exact ⟨z.1,z.2,rfl⟩⟩
 invFun z:=
  ⟨bh.symm z.val,by
   have hz :
     bh
       (bh.symm z.val) ∈
      bh ''
       aV.aG.support:=by rw [kC];simpa using z.property
   rcases hz with ⟨w,hw,heq⟩;exact bh.injective heq.symm▸hw⟩
 left_inv:=by intro z;apply aa5;exact bh.symm_apply_apply z.1
 right_inv:=by intro z;apply af.ext;exact bh.apply_symm_apply z.val
 continuous_toFun:=by apply continuous_induced_rng.2;exact bh.continuous.comp continuous_subtype_val
 continuous_invFun:=by apply continuous_induced_rng.2;exact bh.symm.continuous.comp af.continuous_val
def iV :
  ea≃ₜCircle where
 toFun z:=
  ⟨bh z.1,by
   change bh z.1∈Metric.sphere 0 1;rw [←kD];exact ⟨z.1,z.2,rfl⟩⟩
 invFun z:=
  ⟨bh.symm z,by
   have hz :
     bh
       (bh.symm z) ∈
      bh ''
       frontier aV.aG.support:=by rw [kD];rw [bh.apply_symm_apply];rw [atl,dist_zero_right];exact akd z
   rcases hz with ⟨w,hw,heq⟩;exact bh.injective heq.symm▸hw⟩
 left_inv:=by intro z;apply aa5;exact bh.symm_apply_apply z.1
 right_inv:=by intro z;apply aqr;exact bh.apply_symm_apply z
 continuous_toFun:=by apply continuous_induced_rng.2;exact bh.continuous.comp continuous_subtype_val
 continuous_invFun:=by apply continuous_induced_rng.2;exact bh.symm.continuous.comp continuous_subtype_val
def eK:C(ea,vf) where
 toFun z:=⟨z.1,aV.aG.js.isClosed.frontier_subset z.2⟩
 continuous_toFun:=continuous_induced_rng.2 continuous_subtype_val
@[simp]
lemma vQ (z:ea) :oS (eK z) =
   af.bo 3 (iV z):=by apply af.ext;rfl
def s9:af 3≃ₜvf:=
 (af.gz (cY.trans iV)).trans
  oS.symm
@[simp]
lemma abI (z:Circle) :s9 (af.bo 3 z) =
   eK (cY z):=by apply oS.injective;rw [s9,ac6,afk,af.gC,vQ];rfl
lemma aeL (i:Fin 3) (t:unitInterval) :
  s9 (af.side i t) =
   ⟨AffineMap.lineMap (k:=ℝ)
     (aV.al i)
     (aV.al (finRotate 3 i)) t,
    by
     have y3 :
       AffineMap.lineMap (k:=ℝ)
         (aV.al i)
         (aV.al (finRotate 3 i)) t ∈
        frontier aV.aG.support:=by
      have heq:=congrArg Subtype.val
       (o5 i t)
      change
       (cY
         (Circle.exp (af.aP i t))).1 =
        AffineMap.lineMap (k:=ℝ)
         (aV.al i)
         (aV.al (finRotate 3 i)) t at heq
      rw [←heq]
      exact (cY
       (Circle.exp (af.aP i t))).2
     exact
      aV.aG.js.isClosed.frontier_subset
       y3⟩:=by
 rw [show af.side i t =
   af.bo 3
    (Circle.exp (af.aP i t)) by rfl,
  abI]
 apply aa5
 change
  (cY
    (Circle.exp (af.aP i t))).1 =
   AffineMap.lineMap (k:=ℝ)
    (aV.al i)
    (aV.al (finRotate 3 i)) t
 exact congrArg Subtype.val (o5 i t)
end abd
end ai
end Topology
end aL
end
noncomputable section
open Set Topology
namespace aL
namespace Topology
namespace ai
namespace bn
variable {S:Type*} [TopologicalSpace S] (T:bn S)
lemma rP {d e:a9 T.Edge} (h:d.edge=e.edge) :
  d=e∨d=e.flip:=by cases d<;>cases e<;>simp_all [a9.edge,a9.flip]
def si (f:T.Triangle) :af 3≃ₜT.aA.fE f:=
 abd.s9.trans
  (T.aA.xU f).symm
@[simp]
lemma o6 (f:T.Triangle) (i:Fin 3) :T.aA.f2 f i =
   T.aA.cZ f (ZMod.finEquiv 3 i):=by rw [←T.aA.zI];simp
lemma abJ (f:T.Triangle) (i:Fin 3) (r:unitInterval) :((T.si f) (af.side i r)).1.1 = AffineMap.lineMap (k:=ℝ)
    (Pi.single (T.aA.f2 f i) (1:ℝ) :T.aA.Vertex→ℝ)
    (Pi.single (T.aA.f2 f (finRotate 3 i)) (1:ℝ) :
     T.aA.Vertex→ℝ) r:=by
 rw [si,ac6,abd.aeL,T.aA.yi]
 change T.aA.fJ f
   (AffineMap.lineMap (aV.al i) (aV.al (finRotate 3 i)) (r:ℝ))=_
 rw [avY,T.aA.lr f i,T.aA.lr f (finRotate 3 i)]
def bq (f : T.ak.Face) : T.Triangle :=T.aD.aE.symm f
@[simp]
lemma b5 (f : T.Triangle) :T.bq (T.aD.aE f)=f :=T.aD.aE.symm_apply_apply f
@[simp]
lemma eE (f : T.ak.Face) :T.aD.aE (T.bq f)=f :=T.aD.aE.apply_symm_apply f
lemma ja (f : T.ak.Face) :
  (T.ak.boundary f).length=3 := by
 rw [← T.eE f]
 exact (T.aD.dM (T.bq f)).trans
   (T.fw (T.bq f))
def bA (f:T.ak.Face) :af (T.ak.boundary f).length ≃ₜ T.aA.fE (T.bq f):=
 (af.acS (T.ja f)).trans
  (T.si (T.bq f))
def kE :T.ak.aF→T.bc:=fun x=>(T.bA x.1 x.2).1
lemma zN:Continuous T.kE:=by apply continuous_sigma;intro f;exact continuous_subtype_val.comp (T.bA f).continuous
def bZ (o:T.ak.an) :a9 T.Edge:=
 T.eD (T.bq o.1)
  (ZMod.finEquiv 3 (Fin.cast (T.ja o.1) o.2))
def cA (f:T.ak.Face) (i:Fin 3) :T.ak.an:=⟨f,Fin.cast (T.ja f).symm i⟩
@[simp]
lemma alc (f:T.ak.Face) (i:Fin 3) :(T.cA f i).1=f:=rfl
@[simp]
lemma aiv (f:T.ak.Face) (i:Fin 3) :
  Fin.cast (T.ja f) (T.cA f i).2=i:=by apply af6;rfl
@[simp]
lemma mb (f:T.ak.Face) (i:Fin 3) :T.bZ (T.cA f i) =
   T.eD (T.bq f) (ZMod.finEquiv 3 i):=by simp [bZ,cA];rfl
@[simp]
lemma cw (o : T.ak.an) :T.aD.bQ
    (T.bZ o)=o.bg := by
 obtain ⟨p, rfl⟩ :=T.aD.dE.surjective o
 change T.aD.bQ
   (T.bZ (T.aD.dE p)) =
  (T.ak.boundary (T.aD.dE p).1).get
    (T.aD.dE p).2
 rw [T.aD.vc];congr 1;rcases p with ⟨f, i⟩
 change T.bZ
   (T.aD.dE ⟨f, i⟩) =
  (T.aM f).get i
 erw [T.wC];simp only [bZ, bq,au.dE];congr;exact T.aD.aE.symm_apply_apply f
@[simp]
lemma qS (d : a9 T.Edge) :T.aD.bQ d.flip =
   (T.aD.bQ d).flip := by cases d <;> rfl
@[simp]
lemma tB (d:a9 T.Edge) :
  T.iS d.flip=T.iT d:=by cases d<;>rfl
@[simp]
lemma tC (d:a9 T.Edge) :
  T.iT d.flip=T.iS d:=by cases d<;>rfl
lemma zO (f:T.ak.Face) (i:Fin (T.ak.boundary f).length) (r:unitInterval) :((T.bA f) (af.side i r)).1.1 = AffineMap.lineMap (k:=ℝ)
    (Pi.single (T.aA.f2 (T.bq f) (Fin.cast (T.ja f) i)) (1:ℝ) :T.aA.Vertex→ℝ)
    (Pi.single (T.aA.f2 (T.bq f) (finRotate 3 (Fin.cast (T.ja f) i))) (1:ℝ) :
     T.aA.Vertex→ℝ) r:=by rw [bA,ac6,af.aeD,T.abJ]
lemma d3 (o:T.ak.an) (r:unitInterval) :((T.bA o.1) (af.side o.2 r)).1.1 = AffineMap.lineMap (k:=ℝ)
    (Pi.single (T.iS (T.bZ o)) (1:ℝ) :T.Vertex→ℝ)
    (Pi.single (T.iT (T.bZ o)) (1:ℝ) :
     T.Vertex→ℝ) r:=by
 rw [T.zO];rw [bZ,T.abF,T.abG,T.o6];congr 3;rw [T.o6];apply congrArg (T.aA.cZ (T.bq o.1))
 have adh (i:Fin 3) :
   ZMod.finEquiv 3 (finRotate 3 i)=ZMod.finEquiv 3 i+1:=by fin_cases i<;>rfl
 exact adh _
lemma yk (d:a9 T.Edge) (x:T.bc) (hx:x∈T.aA.b4 d.edge.1) :∃ r:unitInterval,x.1=AffineMap.lineMap (k:=ℝ)
    (Pi.single (T.iS d) (1:ℝ):T.Vertex→ℝ)
    (Pi.single (T.iT d) (1:ℝ):T.Vertex→ℝ) r:=by
 let a:=T.iS d
 let b:=T.iT d
 have hab:d.edge.1={a,b}:=by
  cases d with
  | pos e=>exact T.ky e
  | neg e=>
    simpa [a,b,iS,iT,a9.edge,Finset.pair_comm] using T.ky e
 have fu:a≠b:=by
  cases d with
  | pos e=>exact T.iR e
  | neg e=>exact (T.iR e).symm
 let r:unitInterval:=
  ⟨x.1 b,mem_Icc_of_mem_stdSimplex x.2.1 b⟩
 have hsum:x.1 a+x.1 b=1:=by
  calc
   x.1 a+x.1 b=∑ v∈d.edge.1,x.1 v:=by
    rw [hab]
    simp [fu]
   _=∑ v,x.1 v:=arv (amQ d.edge.1)
    (fun v _ hv=>hx v hv)
   _=1:=x.2.1.2
 refine ⟨r,?_⟩
 funext v
 rw [acX]
 by_cases hva:v=a
 ·subst v
  simp [a,b,r,fu]
  linarith
 ·by_cases hvb:v=b
  ·subst v
   simp [a,b,r,fu]
  ·have hv:v∉d.edge.1:=by
    rw [hab]
    simp [hva,hvb]
   rw [hx v hv]
   simp [a,b,r,hva,hvb]
lemma zP (pairing : T.ak.ao) (r : unitInterval) :T.kE (pairing.aw.source.point r) = T.kE (pairing.aw.target.point
     (pairing.aw.parameter r)) := by
 apply aa5
 change
  ((T.bA pairing.source.1) (af.side pairing.source.2 r)).1.1 =
  ((T.bA pairing.target.1) (af.side pairing.target.2 (pairing.direction.homeomorph r))).1.1
 rw [T.d3,T.d3];cases f3 : pairing.direction with
 | same =>
   have ba : pairing.target.bg=pairing.source.bg := by simpa only [f3] using pairing.compatible
   have fB :
     T.bZ pairing.target =
      T.bZ pairing.source := by apply T.aD.bQ.injective;rw [T.cw,T.cw, ba]
   simp only [aO.cF.vy];rw [fB]
 | opposite =>
   have ba :
     pairing.target.bg=pairing.source.bg.flip := by simpa only [f3] using pairing.compatible
   have fB :
     T.bZ pairing.target =
      (T.bZ pairing.source).flip := by apply T.aD.bQ.injective;rw [T.cw,T.qS,T.cw, ba]
   simp only [aO.cF.fA];rw [fB, T.tB, T.tC,aqW, ave]
lemma sj (valid:T.ak.ag) {x y:T.ak.aF} (cb:T.ak.a6 valid x y) :
  T.kE x=T.kE y:=by
 induction cb with
 | rel x y h=>
   cases h with
   | glue aw ahh r=>rcases ahh with ⟨pairing,rfl⟩;exact T.zP pairing r
 | refl=>rfl
 | symm _ _ _ ih=>exact ih.symm
 | trans _ _ _ _ _ qT qU=>exact qT.trans qU
def jk (valid:T.ak.ag) :T.ak.aI valid→T.bc:=Quotient.lift T.kE fun _ _ h=>T.sj valid h
@[simp]
lemma aiV (valid:T.ak.ag) (x:T.ak.aF) :T.jk valid (T.ak.bj valid x) = T.kE x:=rfl
lemma tZ (valid:T.ak.ag) :Continuous (T.jk valid):=T.zN.quotient_lift fun _ _ h=>T.sj valid h
lemma rg
    (valid : T.ak.ag)
    {o p : T.ak.an}
    (hop : o≠p) (fB : T.bZ p=T.bZ o)
    (r : unitInterval) :
    T.ak.bj valid
        ((T.ak.aX o).point r) =
      T.ak.bj valid
        ((T.ak.aX p).point r) := by
  have ahi : p.bg=o.bg := by
    rw [← T.cw,
      ← T.cw, fB]
  have y4 : p.edge=o.edge := congrArg aa.aB ahi;have gj :=T.ak.i8 hop y4;have pM : ¬T.ak.bu p.edge := by rw [y4];exact gj
  let pairing : T.ak.ao :=
    { source := o
      target := p
      bB := hop
      bL := gj
      ca := pM
      direction := .same
      compatible := ahi }
  have h :=T.ak.fH valid pairing r
  change T.ak.bj valid
      ((T.ak.aX o).point r) =
    T.ak.bj valid
      ((T.ak.aX p).point r) at h
  exact h
lemma pj
    (valid : T.ak.ag)
    {o p : T.ak.an}
    (hop : o≠p)
    (fB : T.bZ p=(T.bZ o).flip)
    (r : unitInterval) :
    T.ak.bj valid
        ((T.ak.aX o).point r) =
      T.ak.bj valid
        ((T.ak.aX p).point
          (unitInterval.symm r)) := by
  have ahi : p.bg=o.bg.flip := by
    calc
      p.bg =
          T.aD.bQ
            (T.bZ p) :=(T.cw p).symm
      _=T.aD.bQ
          (T.bZ o).flip := congrArg _ fB
      _=(T.aD.bQ
          (T.bZ o)).flip :=T.qS _
      _=o.bg.flip :=
        congrArg av.aj.flip
          (T.cw o)
  have y4 : p.edge=o.edge := by
    change aa.aB p.bg =
      aa.aB o.bg
    rw [ahi];cases o.bg <;> rfl
  have gj :=T.ak.i8 hop y4;have pM : ¬T.ak.bu p.edge := by rw [y4];exact gj
  let pairing : T.ak.ao :=
    { source := o
      target := p
      bB := hop
      bL := gj
      ca := pM
      direction := .opposite
      compatible := ahi }
  have h :=T.ak.fH valid pairing r
  change T.ak.bj valid
      ((T.ak.aX o).point r) =
    T.ak.bj valid
      ((T.ak.aX p).point
        (unitInterval.symm r)) at h
  exact h
def ck (valid:T.ak.ag) (f:T.ak.Face) :T.aA.fE (T.bq f) → T.ak.aI valid:=
 fun x=>T.ak.bj valid
  ⟨f,(T.bA f).symm x⟩
def nq {f g:T.Triangle} (h:f=g) :
  T.aA.fE f≃ₜT.aA.fE g:=by subst g;exact Homeomorph.refl _
@[simp]
lemma yl {f g:T.Triangle} (h:f=g) (x:T.aA.fE f) :
  (T.nq h x).1=x.1:=by subst g;rfl
lemma zQ (valid:T.ak.ag) (f:T.ak.Face) :Continuous (T.ck valid f):=
 T.ak.gy valid |>.comp
  (continuous_sigmaMk.comp (T.bA f).symm.continuous)
lemma mc (valid:T.ak.ag) {f g:T.ak.Face} (bJ:f=g) (x:T.aA.fE (T.bq f)) (y:T.aA.fE (T.bq g)) (cb:x.1=y.1) :
  T.ck valid f x=T.ck valid g y:=by subst g;have awD:x=y:=aa5 cb;subst y;rfl
@[simp]
lemma gq (valid:T.ak.ag) (f:T.ak.Face) (z:af (T.ak.boundary f).length) :T.ck valid f (T.bA f z) =
   T.ak.bj valid ⟨f,z⟩:=by simp [ck]
lemma lL
  (valid:T.ak.ag)
  {f g:T.ak.Face} (bJ:f≠g)
  (rz:((T.bq f).1∩(T.bq g).1).card=2)
  (x:T.bc)
  (hxf:x∈T.aA.b4 (T.bq f).1)
  (hxg:x∈T.aA.b4 (T.bq g).1) :
  T.ck valid f ⟨x,hxf⟩ =
   T.ck valid g ⟨x,hxg⟩:=by
 let e:T.Edge:=
  ⟨(T.bq f).1∩(T.bq g).1,by
   change (T.bq f).1∩(T.bq g).1 ∈
    T.faces.biUnion fun t=>t.powersetCard 2
   apply aoA.mpr
   exact ⟨(T.bq f).1,(T.bq f).2,
    ac7.mpr ⟨ahd,rz⟩⟩⟩
 have z3:e.1⊆(T.bq f).1:=ahd;have z4:e.1⊆(T.bq g).1:=aln;obtain ⟨i,hi⟩:=T.aA.lj (T.bq f) e z3;obtain ⟨j,hj⟩:=T.aA.lj (T.bq g) e z4;let oi:Fin 3:=(ZMod.finEquiv 3).symm i;let oj:Fin 3:=(ZMod.finEquiv 3).symm j
 have ani :
   (T.bZ (T.cA f oi)).edge=e:=by rw [mb,T.j7];simp only [oi,av9];exact hi
 have arO :
   (T.bZ (T.cA g oj)).edge=e:=by rw [mb,T.j7];simp only [oj,av9];exact hj
 have arP:x∈T.aA.b4 e.1:=by rw [←T.aA.pw];exact ⟨hxf,hxg⟩
 obtain ⟨r,hxr⟩:=
  T.yk
   (T.bZ (T.cA f oi)) x
   (ani▸arP)
 have hop:T.cA f oi≠T.cA g oj:=by intro hop;apply bJ;exact congrArg Sigma.fst hop
 rcases rP T
   (arO.trans ani.symm) with y5 | y5
 ·have an8 :
    T.bA (T.cA f oi).1
      (af.side (T.cA f oi).2 r) =
     ⟨x,by simpa using hxf⟩:=by apply aa5;apply aa5;rw [T.d3];exact hxr.symm
  have hfo :
    T.bA f
      (af.side (T.cA f oi).2 r)=⟨x,hxf⟩:=by apply aa5;exact congrArg Subtype.val an8
  have an9 :
    T.bA (T.cA g oj).1
      (af.side (T.cA g oj).2 r) =
     ⟨x,by simpa using hxg⟩:=by apply aa5;apply aa5;rw [T.d3,y5];exact hxr.symm
  have hgo :
    T.bA g
      (af.side (T.cA g oj).2 r)=⟨x,hxg⟩:=by apply aa5;exact congrArg Subtype.val an9
  rw [←hfo,←hgo];erw [T.gq,T.gq];exact T.rg valid hop y5 r
 ·have an8 :
    T.bA (T.cA f oi).1
      (af.side (T.cA f oi).2 r) =
     ⟨x,by simpa using hxf⟩:=by apply aa5;apply aa5;rw [T.d3];exact hxr.symm
  have hfo :
    T.bA f
      (af.side (T.cA f oi).2 r)=⟨x,hxf⟩:=by apply aa5;exact congrArg Subtype.val an8
  have an9 :
    T.bA (T.cA g oj).1
      (af.side (T.cA g oj).2
       (unitInterval.symm r)) =
     ⟨x,by simpa using hxg⟩:=by
   apply aa5;apply aa5
   rw [T.d3,y5,
    T.tB,T.tC,
    aqW,ave]
   exact hxr.symm
  have hgo :
    T.bA g
      (af.side (T.cA g oj).2
       (unitInterval.symm r))=⟨x,hxg⟩:=by apply aa5;exact congrArg Subtype.val an9
  rw [←hfo,←hgo];erw [T.gq,T.gq];exact T.pj valid hop y5 r
lemma nM
  {v:T.Vertex} {f g:T.Triangle}
  (bJ:f≠g)
  (adV:bG.fC T.faces v f g) :
  (f.1∩g.1).card=2:=by
 rcases adV with ⟨e,yV,_hve,z3,z4⟩
 have apQ:e⊆f.1∩g.1:=by
  intro w hw
  exact aoK.mpr ⟨z3 hw,z4 hw⟩
 have afl:2≤(f.1∩g.1).card:=by
  rw [←yV]
  exact avr apQ
 have awf:(f.1∩g.1).card≤2:=by
  by_contra hnot
  have wy:3≤(f.1∩g.1).card:=by omega
  have ahW:f.1∩g.1=f.1:=
   aoG ahd (by
    rw [T.hY f]
    exact wy)
  have ahX:f.1∩g.1=g.1:=
   aoG aln (by
    rw [T.hY g]
    exact wy)
  exact bJ (aa5 (ahW.symm.trans ahX))
 omega
lemma abK
  {f g:T.Triangle} (bJ:f≠g) :
  (f.1∩g.1).card≤2:=by
 by_contra hnot;have wy:3≤(f.1∩g.1).card:=by omega
 have ahW:f.1∩g.1=f.1:=
  aoG ahd (by
   rw [T.hY f];exact wy)
 have ahX:f.1∩g.1=g.1:=
  aoG aln (by
   rw [T.hY g];exact wy)
 exact bJ (aa5 (ahW.symm.trans ahX))
lemma lM
  (valid : T.ak.ag)
  (v : T.aA.hK) {f g : T.Triangle}
  (l5 : v.1∈f.1) (hvg : v.1∈g.1)
  (adV : bG.fC T.faces v.1 f g) :
  T.ck valid
    (T.aD.aE f)
    ⟨T.aA.c6 v,
     by
      rw [T.b5,
       T.aA.dr]
      exact l5⟩ =
   T.ck valid
    (T.aD.aE g)
    ⟨T.aA.c6 v,
     by
      rw [T.b5,
       T.aA.dr]
      exact hvg⟩ := by
 by_cases bJ : f=g
 ·subst g;rfl
 ·have apR :
    T.aD.aE f ≠
     T.aD.aE g :=T.aD.aE.injective.ne bJ
  have ahY :
    T.bq (T.aD.aE f) ≠
     T.bq
      (T.aD.aE g) := by
   rw [T.b5,
    T.b5]
   exact bJ
  apply T.lL valid apR
   (T.nM ahY (by
    simpa only [T.b5] using adV))
lemma wL
  (valid : T.ak.ag)
  (rG : bG.d4 T.faces)
  (v : T.aA.hK) (f g : T.Triangle)
  (l5 : v.1∈f.1) (hvg : v.1∈g.1) :
  T.ck valid
    (T.aD.aE f)
    ⟨T.aA.c6 v,
     by
      rw [T.b5,
       T.aA.dr]
      exact l5⟩ =
   T.ck valid
    (T.aD.aE g)
    ⟨T.aA.c6 v,
     by
      rw [T.b5,
       T.aA.dr]
      exact hvg⟩ := by
 have os := rG v.1 f g l5 hvg;induction os with
 | refl => rfl
 | tail os yM ih =>
   have anj :
     v.1∈_ :=bG.qs l5 os
   have apS :
     v.1∈_ :=bG.mY yM
   exact (ih anj).trans
    (T.lM
     valid v anj apS yM)
lemma aas
  (valid : T.ak.ag)
  (rG : bG.d4 T.faces)
  (f g : T.ak.Face) (x : T.bc)
  (hxf : x∈T.aA.b4 (T.bq f).1)
  (hxg : x∈T.aA.b4 (T.bq g).1) :
  T.ck valid f ⟨x, hxf⟩ =
   T.ck valid g ⟨x, hxg⟩ := by
 by_cases bJ : f=g
 ·subst g
  rfl
 have ahY : T.bq f≠T.bq g := by
  intro h
  apply bJ
  calc
   f=T.aD.aE
     (T.bq f) := (T.eE f).symm
   _=T.aD.aE
     (T.bq g) := congrArg _ h
   _=g := T.eE g
 by_cases ajr : ((T.bq f).1∩(T.bq g).1).card=2
 ·exact T.lL valid bJ ajr x hxf hxg
 have hle : ((T.bq f).1∩(T.bq g).1).card≤1 := by
  have :=
   T.abK ahY
  omega
 have apT :
   x∈T.aA.b4
    ((T.bq f).1∩(T.bq g).1) := by
  rw [← T.aA.pw]
  exact ⟨hxf, hxg⟩
 obtain ⟨v, hxv⟩ :=
  T.aA.eM
   (T.bq f) ahd hle apT
 have l5 : v.1∈(T.bq f).1 := by
  apply (T.aA.dr v _).mp
  rw [← hxv]
  exact hxf
 have hvg : v.1∈(T.bq g).1 := by
  apply (T.aA.dr v _).mp
  rw [← hxv]
  exact hxg
 have apU := T.wL valid rG v
  (T.bq f) (T.bq g) l5 hvg
 subst x
 let pf :=
  T.aD.aE (T.bq f)
 let pg :=
  T.aD.aE (T.bq g)
 let xf' : T.aA.fE (T.bq pf) :=
  ⟨T.aA.c6 v, by
   rw [T.b5,
    T.aA.dr]
   exact l5⟩
 let xg' : T.aA.fE (T.bq pg) :=
  ⟨T.aA.c6 v, by
   rw [T.b5,
    T.aA.dr]
   exact hvg⟩
 have apV :
   T.ck valid pf xf' =
    T.ck valid pg xg' := by
  exact apU
 calc
  T.ck valid f
    ⟨T.aA.c6 v, hxf⟩ =
    T.ck valid pf xf' := by
   apply T.mc valid
    (T.eE f).symm
   rfl
  _=T.ck valid pg xg' := apV
  _=T.ck valid g
    ⟨T.aA.c6 v, hxg⟩ := by
   apply T.mc valid
    (T.eE g)
   rfl
def fK
  (valid : T.ak.ag)
  (x : T.bc) :
  T.ak.aI valid :=
 let f := T.aA.sZ x
 T.ck valid
  (T.aD.aE f)
  ⟨x, by rw [T.b5];exact T.aA.wq x⟩
lemma pN (valid : T.ak.ag) (rG : bG.d4 T.faces) (f : T.Triangle) (x : T.bc) (hxf : x∈T.aA.b4 f.1) :T.fK valid x = T.ck valid (T.aD.aE f)
    ⟨x, by rw [T.b5];exact hxf⟩ := by unfold fK;apply T.aas valid rG
lemma xt (valid : T.ak.ag) (rG : bG.d4 T.faces) :
  Continuous (T.fK valid) := by
 let ad1 : T.Triangle→Set T.bc :=fun f => T.aA.b4 f.1
 have apW : LocallyFinite ad1 := locallyFinite_of_finite ad1;have acY : ∀ f : T.Triangle, IsClosed (ad1 f) :=fun f => T.aA.r7 f.1
 have uB : ∀ f : T.Triangle,
   ContinuousOn (T.fK valid) (ad1 f) := by
  intro f;rw [continuousOn_iff_continuous_restrict];change Continuous (fun x : T.aA.fE f =>T.fK valid x.1)
  let pf := T.aD.aE f;have a3 : T.bq pf=f :=T.b5 f
  have hc : Continuous (fun x : T.aA.fE f =>T.ck valid pf (T.nq a3.symm x)) :=
   (T.zQ valid pf).comp
    (T.nq a3.symm).continuous
  apply hc.congr;intro x;symm;refine (T.pN valid rG f x.1 x.2).trans ?_;apply T.mc valid rfl;exact (T.yl a3.symm x).symm
 exact apW.continuous
  T.aA.uw.symm acY uB
lemma pO (valid : T.ak.ag) (x : T.bc) :
  T.jk valid (T.fK valid x)=x := by
 unfold fK ck
 change
  ((T.bA (T.aD.aE (T.aA.sZ x))) ((T.bA (T.aD.aE (T.aA.sZ x))).symm ⟨x, _⟩)).1=x
 rw [afk]
lemma pP (valid : T.ak.ag) (rG : bG.d4 T.faces) (q : T.ak.aI valid) :
  T.fK valid (T.jk valid q)=q := by
 induction q using awv with
 | _ z =>
   rcases z with ⟨f, z⟩;have hz :=(T.bA f z).2;change T.fK valid (T.bA f z).1=_;rw [T.pN valid rG (T.bq f) (T.bA f z).1 hz]
   calc
    T.ck valid
      (T.aD.aE (T.bq f))
      ⟨(T.bA f z).1, _⟩ =
      T.ck valid f (T.bA f z) := by
     apply T.mc valid
      (T.eE f)
     rfl
    _=T.ak.bj valid ⟨f, z⟩ :=T.gq valid f z
def wM (valid:T.ak.ag) (rG:bG.d4 T.faces) :
  T.ak.aI valid≃ₜT.bc where
 toFun:=T.jk valid
 invFun:=T.fK valid
 left_inv:=T.pP valid rG
 right_inv:=T.pO valid
 continuous_toFun:=T.tZ valid
 continuous_invFun:=T.xt valid rG
lemma uH (valid:T.ak.ag) (rG:bG.d4 T.faces) :Nonempty (T.ak.aI valid ≃ₜ T.bc):=⟨T.wM valid rG⟩
lemma oT [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S] (valid:T.ak.ag) :Nonempty (T.ak.aI valid ≃ₜ T.bc):=
 T.uH valid
  T.uF
end bn
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace av
abbrev nd (K:av) (o:K.an):K.Dart:=o.bg
def aX (K:av) (o:K.an) :aO.Side K.Face K.lG:=⟨o.1,o.2⟩
structure ao (K:av) where
 source:K.an
 target:K.an
 bB:source≠target
 bL:¬K.pz (K.nd source)
 ca:¬K.pz (K.nd target)
 direction:aO.cF
 compatible :
  match direction with
  | .same=>K.nd target=K.nd source
  | .opposite=>K.nd target=K.inv (K.nd source)
structure eO (K:av):Prop where
 aqh:K.ag
 akP:∀ f,0 < K.lG f
namespace eO
end eO
namespace aj
def oU {Edge:Type}:aj Edge→Edge
 | pos e=>e
 | neg e=>e
@[simp]
lemma aqi {Edge:Type} (d:aj Edge) :
  oU (flip d)=oU d:=by cases d<;>rfl
end aj
def jE {Edge:Type} [DecidableEq Edge] (word:List (aj Edge)) (e:Edge):Finset (Fin word.length):=Finset.univ.filter fun i↦aj.oU (word.get i)=e
@[simp]
lemma akx {Edge:Type} [DecidableEq Edge] (word:List (aj Edge)) (e:Edge) (i:Fin word.length) :
  i∈jE word e↔aj.oU (word.get i)=e:=by simp [jE]
namespace ao
def aw {K:av} (pairing:K.ao) :
  aO.bY K.Face K.lG where
 source:=K.aX pairing.source
 target:=K.aX pairing.target
 direction:=pairing.direction
@[simp]
lemma j3 {K:av} (pairing:K.ao) :pairing.aw.source=K.aX pairing.source:=rfl
@[simp]
lemma j4 {K:av} (pairing:K.ao) :pairing.aw.target=K.aX pairing.target:=rfl
@[simp]
lemma aaW {K:av} (pairing:K.ao) :pairing.aw.direction=pairing.direction:=rfl
end ao
def bS (K:av) (_valid:K.eO) :Set (aO.bY K.Face K.lG):=Set.range ao.aw
@[simp]
lemma cV {K:av} (valid:K.eO) (pairing:K.ao) :pairing.aw∈K.bS valid:=⟨pairing,rfl⟩
abbrev aF (K:av):Type:=aO.i6 K.Face K.lG
abbrev a6 (K:av) (valid:K.eO) :Setoid K.aF:=aO.setoid (K.bS valid)
abbrev aI (K:av) (valid:K.eO):Type:=aO.uq (K.bS valid)
def bj (K:av) (valid:K.eO) :K.aF→K.aI valid:=aO.mk (K.bS valid)
lemma gy (K:av) (valid:K.eO) :Continuous (K.bj valid):=aO.continuous_mk (K.bS valid)
lemma fH {K:av} (valid:K.eO) (pairing:K.ao) (t:unitInterval) :K.bj valid (pairing.aw.source.point t) = K.bj valid (pairing.aw.target.point (pairing.aw.parameter t)):=
 aO.ur pairing.aw
  (cV valid pairing) t
end av
end ai
end Topology
end aL
end
noncomputable section
namespace Complex
abbrev ahZ:Type:=Metric.closedBall (0:ℂ) 1
end Complex
namespace aL.Topology.ai
open Complex Set
end aL.Topology.ai
end
noncomputable section
open scoped Manifold
namespace aL
namespace Topology
namespace ai
inductive NormalForm where
 | sphere
 | aat (ald sm:ℕ)
 | uY (aiw sm:ℕ)
deriving DecidableEq
def NormalForm.qx:NormalForm → Prop
 | NormalForm.sphere=>True
 | NormalForm.aat ald sm=>1 ≤ ald ∨ 1 ≤ sm
 | NormalForm.uY aiw _boundaryComponents=>1 ≤ aiw
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace av
lemma e8 {Edge:Type} [DecidableEq Edge] (word:List (aj Edge)) (e:Edge) :(jE word e).card =
   (word.map aj.oU).count e:=by have h:=ana e (.map aj.oU ⟨word,rfl⟩);simp [jE,List.Vector.get,List.Vector.map,List.Vector.toList] at h ⊢;exact h
end av
namespace NormalForm
open av
inductive j8 (p n:ℕ)
 | a:Fin p→j8 p n
 | b:Fin p→j8 p n
 | c:Fin n→j8 p n
 | h:Fin n→j8 p n
 deriving DecidableEq,Fintype
inductive ju (p n:ℕ)
 | a:Fin p→ju p n
 | c:Fin n→ju p n
 | h:Fin n→ju p n
 deriving DecidableEq,Fintype
def pQ {p n:ℕ} (i:Fin p) :List (aj (j8 p n)):=[.pos (.a i),.pos (.b i),.neg (.a i),.neg (.b i)]
def nW {p n:ℕ} (i:Fin n) :List (aj (j8 p n)):=[.pos (.c i),.pos (.h i),.neg (.c i)]
def mo {p n:ℕ} (i:Fin p) :List (aj (ju p n)):=[.pos (.a i),.pos (.a i)]
def mq {p n:ℕ} (i:Fin n) :List (aj (ju p n)):=[.pos (.c i),.pos (.h i),.neg (.c i)]
def gA (p n:ℕ):List (aj (j8 p n)):=
 (List.ofFn (fun i:Fin p↦pQ (n:=n) i)).flatten ++
  (List.ofFn (fun i:Fin n↦nW (p:=p) i)).flatten
def fF (p n:ℕ) :List (aj (ju p n)):=
 (List.ofFn (fun i:Fin p↦mo (n:=n) i)).flatten ++
  (List.ofFn (fun i:Fin n↦mq (p:=p) i)).flatten
lemma xu (p n:ℕ) :
  (gA p n).length=4*p+3*n:=by simp [gA,pQ,nW,att,Nat.mul_comm]
lemma vg (p n:ℕ) :
  (fF p n).length=2*p+3*n:=by simp [fF,mo,mq,att,Nat.mul_comm]
lemma qV (p n:ℕ) (e:j8 p n) :(jE (gA p n) e).card =
   match e with
   | .a _=>2
   | .b _=>2
   | .c _=>2
   | .h _=>1:=by
 rw [e8]
 cases e<;>
  simp [gA,pQ,nW,aj.oU,List.count_flatten,att,av4,ak9]
lemma pS (p n:ℕ) (e:ju p n) :(jE (fF p n) e).card =
   match e with
   | .a _=>2
   | .c _=>2
   | .h _=>1:=by
 rw [e8]
 cases e<;>
  simp [fF,mo,mq,aj.oU,List.count_flatten,att,av4,ak9]
lemma xv {p n:ℕ} (h:1≤p∨1≤n) :gA p n≠[]:=atc (by rw [xu]; omega)
lemma vh {p n:ℕ} (h:1≤p) :fF p n≠[]:=atc (by rw [vg]; omega)
end NormalForm
end ai
end Topology
end aL
end
noncomputable section
namespace aL.Topology.ai
open av
namespace aa
lemma ow {Edge:Type} (word:List (aj Edge)) :
  word.map aB=word.map aj.oU:=by
 induction word with
 | nil=>rfl
 | cons d word ih=>cases d<;>simp [aB,aj.oU,ih]
abbrev gk {Edge:Type} [Fintype Edge]
  (word:List (aj Edge)):aa where
 cm:=Fintype.card Edge
 faces:=[word.map (aj.mapEquiv (Fintype.equivFin Edge))]
lemma y6 {Edge:Type} [Fintype Edge] (word:List (aj Edge)) :(gk word).boundary 0 =
   word.map (aj.mapEquiv (Fintype.equivFin Edge)):=by rfl
lemma mr {Edge:Type} [Fintype Edge] (word:List (aj Edge)) (f:(gk word).Face) :
  f=0:=by
 apply af6;have hf:=f.isLt
 change f.val <
  [word.map (aj.mapEquiv (Fintype.equivFin Edge))].length at hf
 simp only [aoL,List.length_nil,Nat.zero_add] at hf;change f.val=0;omega
lemma acA {Edge:Type} [Fintype Edge] (word:List (aj Edge)) (f:(gk word).Face) :(gk word).boundary f =
   word.map (aj.mapEquiv (Fintype.equivFin Edge)):=by rw [mr word f];exact y6 word
def jK {Edge:Type} [Fintype Edge] (word:List (aj Edge)) :
  Edge ≃ (gk word).Edge:=by change Edge ≃ Fin (Fintype.card Edge);exact Fintype.equivFin Edge
lemma wN {Edge:Type} [Fintype Edge] [DecidableEq Edge] (word:List (aj Edge)) (e:Edge) :(gk word).a4 (jK word e) =
   (word.map aB).count e:=by
 classical
 simp only [a4,gk,aK,jK,id_eq,boundary,af2,aoL,List.length_nil,Nat.reduceAdd,Fin.val_eq_zero,List.getElem_cons_zero,aoN,aik,xP,Finset.sum_const,Finset.card_univ,atB,zero_add,smul_eq_mul,one_mul]
 have an1 :
   word.map (fun x=>Fintype.equivFin Edge (aB x)) =
    (word.map aB).map (Fintype.equivFin Edge):=by
  simp only [aoN,aik]
 rw [an1]
 exact akj (word.map aB)
  (Fintype.equivFin Edge) (Fintype.equivFin Edge).injective e
lemma pT {Edge:Type} [Fintype Edge] [DecidableEq Edge] (word:List (aj Edge)) (fu:word≠[]) (uX :∀ e:Edge,(word.map aB).count e=1 ∨ (word.map aB).count e=2) :
  (gk word).ag:=by
 classical
 refine ⟨⟨0,by simp [gk]⟩,?_,?_,?_⟩
 ·intro f
  rw [acA]
  intro ah0
  apply fu
  have rb:=congrArg List.length ah0
  simpa using rb
 ·intro f g _h
  rw [mr word f,mr word g]
 ·intro a
  let e:=(jK word).symm a
  have ha:a=jK word e:=by
   exact ((jK word).apply_symm_apply a).symm
  rw [ha,wN]
  exact uX e
end aa
namespace NormalForm
def iM:NormalForm→aa
 | .sphere=>aa.fk
 | .aat p n=>aa.gk (gA p n)
 | .uY p n=>aa.gk (fF p n)
@[simp]
lemma ah1 :iM .sphere = aa.fk:=rfl
@[simp]
lemma agz (p n:ℕ) :iM (.aat p n) = aa.gk (gA p n):=rfl
@[simp]
lemma afH (p n:ℕ) :iM (.uY p n) = aa.gk (fF p n):=rfl
lemma sn (N:NormalForm) (hN:N.qx) :
  N.iM.ag:=by
 cases N with
 | sphere=>exact aa.vM
 | aat p n=>
   apply aa.pT
   ·exact xv hN
   ·intro e;have aoa:=qV p n e;rw [av.e8] at aoa;rw [aa.ow];cases e<;>simp_all
 | uY p n=>
   apply aa.pT
   ·exact vh hN
   ·intro e;have aoa:=pS p n e;rw [av.e8] at aoa;rw [aa.ow];cases e<;>simp_all
end NormalForm
end aL.Topology.ai
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aa
open av
namespace P1
def dJ {n:ℕ}:aj (Fin n)→aj (Fin (n+1))
 | .pos e=>.pos e.castSucc
 | .neg e=>.neg e.castSucc
@[simp]
lemma aob {n:ℕ} (e:Fin n) :dJ (.pos e)=.pos e.castSucc:=rfl
@[simp]
lemma aoc {n:ℕ} (e:Fin n) :dJ (.neg e)=.neg e.castSucc:=rfl
@[simp]
lemma nX {n:ℕ} (d:aj (Fin n)) :
  aB (dJ d)=(aB d).castSucc:=by cases d<;>rfl
def aT (n:ℕ):Fin (n+1):=Fin.last n
def gr {n:ℕ} (a:Fin n):Fin (n+1):=a.castSucc
lemma du {n:ℕ} (a:Fin n) :gr a≠aT n:=ar4 a
def cJ {n:ℕ} (a:Fin n) :aj (Fin n)→List (aj (Fin (n+1)))
 | .pos e=>
   if e=a then
    [.pos (gr a),.pos (aT n)]
   else
    [.pos e.castSucc]
 | .neg e=>
   if e=a then
    [.neg (aT n),.neg (gr a)]
   else
    [.neg e.castSucc]
@[simp]
lemma amv {n:ℕ} (a:Fin n) :
  cJ a (.pos a)=[.pos (gr a),.pos (aT n)]:=by simp [cJ]
@[simp]
lemma amw {n:ℕ} (a:Fin n) :
  cJ a (.neg a)=[.neg (aT n),.neg (gr a)]:=by simp [cJ]
lemma al2 {n:ℕ} {a e:Fin n} (h:e≠a) :
  cJ a (.pos e)=[.pos e.castSucc]:=by simp [cJ,h]
lemma al3 {n:ℕ} {a e:Fin n} (h:e≠a) :
  cJ a (.neg e)=[.neg e.castSucc]:=by simp [cJ,h]
@[simp]
lemma aoV {n:ℕ} (a:Fin n) (d:aj (Fin n)) :
  cJ a d.flip=a5 (cJ a d):=by rcases d with e | e<;>by_cases h:e=a<;>simp [cJ,a5,aj.flip,h]
lemma y7 {n:ℕ} (a:Fin n) (d:aj (Fin n)) :
  dJ d∈cJ a d:=by rcases d with e | e<;>by_cases h:e=a<;>simp [cJ,gr,h]
def iW {n:ℕ} :aj (Fin (n+1))→Option (aj (Fin n))
 | .pos e=>Fin.lastCases none (fun b↦some (.pos b)) e
 | .neg e=>Fin.lastCases none (fun b↦some (.neg b)) e
@[simp]
lemma ajf {n:ℕ} (e:Fin n) :
  iW (.pos e.castSucc)=some (.pos e):=by simp [iW]
@[simp]
lemma ajg {n:ℕ} (e:Fin n) :
  iW (.neg e.castSucc)=some (.neg e):=by simp [iW]
@[simp]
lemma aiW (n:ℕ) :
  iW (.pos (aT n))=none:=by simp [iW,aT]
@[simp]
lemma aiX (n:ℕ) :
  iW (.neg (aT n))=none:=by simp [iW,aT]
def cK {n:ℕ} (a:Fin n) (word:List (aj (Fin n))) :List (aj (Fin (n+1))):=word.flatMap (cJ a)
def dK {n:ℕ} (word:List (aj (Fin (n+1)))) :List (aj (Fin n)):=word.filterMap iW
@[simp]
lemma apX {n:ℕ} (a:Fin n) :cK a []=[]:=rfl
@[simp]
lemma aoW {n:ℕ} (a:Fin n) (d:aj (Fin n)) (word:List (aj (Fin n))) :cK a (d::word)=cJ a d++cK a word:=rfl
lemma al4 {n:ℕ} (a:Fin n) (d:aj (Fin n)) :
  cK a [d]=cJ a d:=by simp [cK]
@[simp]
lemma aae {n:ℕ} (a:Fin n) (left right:List (aj (Fin n))) :
  cK a (left++right)=cK a left++cK a right:=by simp [cK]
@[simp]
lemma aod {n:ℕ} :dK ([]:List (aj (Fin (n+1))))=[]:=rfl
@[simp]
lemma aeM {n:ℕ} (left right:List (aj (Fin (n+1)))) :
  dK (left++right)=dK left++dK right:=by simp [dK]
@[simp]
lemma aky {n:ℕ} (a:Fin n) (d:aj (Fin n)) :
  dK (cJ a d)=[d]:=by rcases d with e | e<;>by_cases h:e=a<;>simp [dK,iW,cJ,gr,aT,h]
@[simp]
lemma akz {n:ℕ} (a:Fin n) (word:List (aj (Fin n))) :
  dK (cK a word)=word:=by induction word<;>simp [*]
@[simp]
lemma adi {n:ℕ} (a:Fin n) (word:List (aj (Fin n))) :
  cK a word=[]↔word=[]:=⟨fun h=>by simpa using congrArg dK h,by rintro rfl; rfl⟩
@[simp]
lemma akQ {n:ℕ} (a:Fin n) (word:List (aj (Fin n))) :
  cK a (a5 word)=a5 (cK a word):=by induction word<;>simp_all [a5]
lemma ad2 {n:ℕ} {a:Fin n} {left right:List (aj (Fin n))} (h:left.IsRotated right) :
  (cK a left).IsRotated (cK a right):=by
 rcases h with ⟨k,rfl⟩;let m:=k % left.length;have aH:left=left.take m++left.drop m:=(awh m left).symm
 have adh:left.rotate k=left.drop m++left.take m:=by
  simpa only [m] using
   (atg (l:=left) (n:=k))
 calc
  cK a left ~r cK a (left.drop m++left.take m):=by have apY:=congrArg (cK a) aH;rw [apY];simp only [aae];exact aj6
  _=cK a (left.rotate k):=congrArg (cK a) adh.symm
lemma uI {n:ℕ} {left right:List (aj (Fin (n+1)))} (h:left.IsRotated right) :
  (dK left).IsRotated (dK right):=by
 rcases h with ⟨k,rfl⟩;let m:=k % left.length;have aH:left=left.take m++left.drop m:=(awh m left).symm
 have adh:left.rotate k=left.drop m++left.take m:=by
  simpa only [m] using
   (atg (l:=left) (n:=k))
 calc
  dK left ~r dK (left.drop m++left.take m):=by have ank:=congrArg dK aH;rw [ank];simp only [aeM];exact aj6
  _=dK (left.rotate k):=congrArg dK adh.symm
@[simp]
lemma abf {n:ℕ} (a:Fin n) (left right:List (aj (Fin n))) :(cK a left).IsRotated (cK a right) ↔
   left.IsRotated right:=⟨fun h=>by simpa using uI h,ad2⟩
lemma ym {n:ℕ} {a e:Fin n} {word:List (aj (Fin n))} (h:e∈word.map aB) :
  e.castSucc∈(cK a word).map aB:=by obtain ⟨d,hd,rfl⟩:=af4.mp h;exact af4.mpr ⟨_,List.mem_flatMap.mpr ⟨d,hd,y7 a d⟩,nX d⟩
lemma aau {n:ℕ} (a e:Fin n) (word:List (aj (Fin n))) :(word.map aB).count e =
   ((cK a word).map aB).count e.castSucc:=by
 induction word with
 | nil=>simp
 | cons d _ ih=>rcases d with b | b<;>by_cases h:b=a<;>simp [cJ,ih,aT,gr,aB,av4,h,(ar4 e).symm]
lemma zR {n:ℕ} (a:Fin n) (word:List (aj (Fin n))) :(word.map aB).count a =
   ((cK a word).map aB).count (aT n):=by
 induction word with
 | nil=>simp
 | cons d _ ih=>rcases d with b | b<;>by_cases h:b=a<;>simp [cJ,ih,aT,gr,aB,h]
def expand (P:aa) (a:P.Edge) :
  aa where
 cm:=P.cm+1
 faces:=P.faces.map (cK a)
@[simp]
lemma aoe (P:aa) (a:P.Edge) :(expand P a).cm=P.cm+1:=rfl
@[simp]
lemma xV (P:aa) (a:P.Edge) :
  (expand P a).faces.length=P.faces.length:=by simp [expand]
def aC (P:aa) (a:P.Edge) :P.Face ≃ (expand P a).Face:=finCongr (xV P a).symm
@[simp]
lemma aeN (P:aa) (a:P.Edge) (f:P.Face) :(aC P a f).val=f.val:=rfl
@[simp]
lemma iB (P:aa) (a:P.Edge) (f:P.Face) :(expand P a).boundary (aC P a f) =
   cK a (P.boundary f):=by simp [boundary,af2,expand,aC];rfl
lemma ss (P:aa) (a e:P.Edge) (f:P.Face) :P.aK f e =
   (expand P a).aK (aC P a f) e.castSucc:=by simp only [aK,iB];exact aau a e (P.boundary f)
lemma rQ (P:aa) (a:P.Edge) (f:P.Face) :P.aK f a = (expand P a).aK (aC P a f)
    (aT P.cm):=by simp only [aK,iB];exact zR a (P.boundary f)
lemma nr (P:aa) (a e:P.Edge) :
  P.a4 e=(expand P a).a4 e.castSucc:=by unfold a4;exact ao0 (aC P a) _ _ fun f ↦ss P a e f
lemma mZ (P:aa) (a:P.Edge) :P.a4 a =
   (expand P a).a4 (aT P.cm):=by unfold a4;exact ao0 (aC P a) _ _ fun f ↦rQ P a f
lemma ni (P:aa) (a:P.Edge) {f g:P.Face} (h:P.cU f g) :
  (expand P a).cU (aC P a f) (aC P a g):=by obtain ⟨e,z3,z4⟩:=h;refine ⟨e.castSucc,?_,?_⟩<;>rw [iB]<;>exact ym ‹_›
lemma en (P:aa) (a:P.Edge) (h:P.ag) :
  (expand P a).ag:=by
 refine ⟨(aC P a).nonempty_congr.mp h.1,fun q hq=>?_,fun q r o3=>?_,fun e=>?_⟩
 ·obtain ⟨f,rfl⟩:=(aC P a).surjective q;exact h.2.1 f ((adi a _).mp ((iB P a f).symm.trans hq))
 ·obtain ⟨f,rfl⟩:=(aC P a).surjective q;obtain ⟨g,rfl⟩:=(aC P a).surjective r;rw [iB,iB] at o3;exact congrArg _ (h.2.2.1 f g ((abf a _ _).mp o3))
 ·refine Fin.lastCases ?_ (fun b↦?_) e
  exacts [mZ P a▸h.2.2.2 a,nr P a b▸h.2.2.2 b]
lemma afm (P:aa) (a:P.Edge) (h:P.IsConnected) :
  (expand P a).IsConnected:=by
 refine ⟨(aC P a).nonempty_congr.mp h.1,fun q r=>?_⟩
 obtain ⟨f,rfl⟩:=(aC P a).surjective q;obtain ⟨g,rfl⟩:=(aC P a).surjective r;exact (h.2 f g).lift (aC P a) fun _ _ h=>ni P a h
end P1
def fO (P Q:aa):Prop:=∃ a:P.Edge,Nonempty (ay (P1.expand P a) Q)
namespace fO
lemma canonical (P:aa) (a:P.Edge) :fO P (P1.expand P a):=⟨a,⟨ay.refl _⟩⟩
lemma e4 {P Q:aa} (y8:fO P Q) (h:P.ag) :
  Q.ag:=y8.elim fun a ⟨e⟩=>e.e4 (P1.en P a h)
end fO
end aa
end ai
end Topology
end aL
end
noncomputable section
namespace aL
namespace Topology
namespace ai
namespace aa
open av
structure ar (P:aa) where
 face:P.cD
 left:List P.Dart
 right:List P.Dart
 aW:(P.a0 face).IsRotated (left++right)
namespace ar
def gT {P:aa} (cut:ar P):Prop:=cut.left≠[]∧cut.right≠[]
lemma vR {P:aa} (cut:ar P) :
  cut.gT↔0 < cut.left.length∧0 < cut.right.length:=by simp [gT,List.length_pos_iff_ne_nil]
def canonical {P:aa} (face:P.cD)
  (position:Fin ((P.a0 face).length+1)):ar P where
 face:=face
 left:=(P.a0 face).take position
 right:=(P.a0 face).drop position
 aW:=by simp [alm]
@[simp]
lemma apZ {P:aa} (face:P.cD) (position:Fin ((P.a0 face).length+1)) :(canonical face position).face=face:=rfl
@[simp]
lemma amx {P:aa} (face:P.cD) :(canonical face 0).left=[]:=rfl
@[simp]
lemma al5 {P:aa} (face:P.cD) :(canonical face 0).right=P.a0 face:=rfl
@[simp]
lemma amy {P:aa} (face:P.cD) :(canonical face (Fin.last (P.a0 face).length)).left =
   P.a0 face:=by simp [canonical]
@[simp]
lemma al6 {P:aa} (face:P.cD) :
  (canonical face (Fin.last (P.a0 face).length)).right=[]:=by simp [canonical]
def swap {P:aa} (cut:ar P):ar P where
 face:=cut.face
 left:=cut.right
 right:=cut.left
 aW:=cut.aW.trans aj6
def flip {P:aa} (cut:ar P):ar P where
 face:=cut.face.flip
 left:=a5 cut.right
 right:=a5 cut.left
 aW:=by simpa [aeY] using j2 cut.aW
@[simp]
lemma atG {P:aa} (cut:ar P) :cut.swap.face=cut.face:=rfl
@[simp]
lemma amF {P:aa} (cut:ar P) :cut.flip.face=cut.face.flip:=rfl
@[simp]
lemma swap_swap {P:aa} (cut:ar P) :
  cut.swap.swap=cut:=by cases cut;rfl
@[simp]
lemma flip_flip {P:aa} (cut:ar P) :
  cut.flip.flip=cut:=by simp [flip]
@[simp]
lemma al7 {P:aa} (cut:ar P) :cut.swap.gT↔cut.gT:=and_comm
@[simp]
lemma al8 {P:aa} (cut:ar P) :
  cut.flip.gT↔cut.gT:=by simp [gT,flip,a5,and_comm]
end ar
namespace P2
def aT (P:aa):Fin (P.cm+1):=P1.aT P.cm
def a1 {n:ℕ} (word:List (aj (Fin n))) :List (aj (Fin (n+1))):=word.map P1.dJ
def mM {α:Type*} (orientation:Bool) (word:List (aj α)):List (aj α):=if orientation then a5 word else word
@[simp]
lemma ap0 {n:ℕ} :a1 ([]:List (aj (Fin n)))=[]:=rfl
@[simp]
lemma anE {n:ℕ} (left right:List (aj (Fin n))) :
  a1 (left++right)=a1 left++a1 right:=by simp [a1]
@[simp]
lemma aaf {n:ℕ} (d:aj (Fin n)) :
  P1.dJ d.flip=(P1.dJ d).flip:=by cases d<;>rfl
@[simp]
lemma akR {n:ℕ} (word:List (aj (Fin n))) :
  a1 (a5 word)=a5 (a1 word):=by simp [a1,a5]
@[simp]
lemma aof {α:Type*} (word:List (aj α)) :mM false word=word:=rfl
@[simp]
lemma aoX {α:Type*} (word:List (aj α)) :mM true word=a5 word:=rfl
@[simp]
lemma amz {α:Type*} (orientation:Bool) (word:List (aj α)) :
  (if orientation then a5 (mM orientation word)
   else mM orientation word)=word:=by cases orientation<;>simp
@[simp]
lemma ajh {n:ℕ} (d:aj (Fin n)) :
  P1.iW (P1.dJ d)=some d:=by cases d<;>simp
@[simp]
lemma akA {n:ℕ} (word:List (aj (Fin n))) :
  P1.dK (a1 word)=word:=by induction word<;>simp_all [a1,P1.dK]
def dh (P:aa) (cut:ar P) :List (aj (Fin (P.cm+1))):=a1 cut.left++[.pos (aT P)]
def eo (P:aa) (cut:ar P) :List (aj (Fin (P.cm+1))):=.neg (aT P)::a1 cut.right
def c1 (P:aa) (cut:ar P) :List (aj (Fin (P.cm+1))):=mM cut.face.orientation (dh P cut)
def ei (P:aa) (cut:ar P) :List (aj (Fin (P.cm+1))):=mM cut.face.orientation (eo P cut)
def ad3 (P:aa) (cut:ar P) :Fin (P.faces.length+1)→List (aj (Fin (P.cm+1))):=
 Fin.lastCases (ei P cut) fun f ↦
  if f=cut.face.face then
   c1 P cut
  else
   a1 (P.boundary f)
def split (P:aa) (cut:ar P) :
  aa where
 cm:=P.cm+1
 faces:=List.ofFn (ad3 P cut)
@[simp]
lemma aoY (P:aa) (cut:ar P) :(split P cut).cm=P.cm+1:=rfl
@[simp]
lemma y9 (P:aa) (cut:ar P) :
  (split P cut).faces.length=P.faces.length+1:=by simp [split]
def aC (P:aa) (cut:ar P) :Fin (P.faces.length+1) ≃ (split P cut).Face:=finCongr (y9 P cut).symm
def a8 (P:aa) (cut:ar P) (f:P.Face) :(split P cut).Face:=aC P cut f.castSucc
def bf (P:aa) (cut:ar P) :(split P cut).Face:=aC P cut (Fin.last P.faces.length)
@[simp]
lemma aeN (P:aa) (cut:ar P) (f:Fin (P.faces.length+1)) :(aC P cut f).val=f.val:=rfl
lemma jb (P:aa) (cut:ar P) (q:(split P cut).Face) :
  (∃ f:P.Face,q=a8 P cut f)∨q=bf P cut:=by obtain ⟨i,rfl⟩:=(aC P _).surjective q;exact i.lastCases (.inr rfl) fun f↦.inl ⟨f,rfl⟩
@[simp]
lemma al9 (P:aa) (cut:ar P) (q:Fin (P.faces.length+1)) :
  (split P cut).boundary (aC P cut q)=ad3 P cut q:=by unfold boundary split;rw [List.get_ofFn];rfl
@[simp]
lemma zc (P:aa) (cut:ar P) (f:P.Face) :(split P cut).boundary (a8 P cut f) =
   if f=cut.face.face then
    c1 P cut
   else
    a1 (P.boundary f):=by simp [a8,ad3];rfl
lemma c5 (P:aa) (cut:ar P) :(split P cut).boundary (a8 P cut cut.face.face) =
   c1 P cut:=by simp;rfl
lemma cH (P:aa) (cut:ar P) {f:P.Face} (h:f≠cut.face.face) :(split P cut).boundary (a8 P cut f) =
   a1 (P.boundary f):=by simp [h];rfl
@[simp]
lemma cx (P:aa) (cut:ar P) :
  (split P cut).boundary (bf P cut)=ei P cut:=by simp [bf,ad3];rfl
@[simp]
lemma adk {n:ℕ} (word:List (aj (Fin n))) :a1 word=[]↔word=[]:=List.map_eq_nil_iff
lemma mN {n:ℕ} (e:Fin n) (word:List (aj (Fin n))) :((a1 word).map aB).count e.castSucc =
   (word.map aB).count e:=by
 simpa [a1,aik] using
  akj (word.map aB) _ (aj3 n) e
lemma qy (orientation:Bool) {α:Type*} [DecidableEq α] (word:List (aj α)) (e:α) :((mM orientation word).map aB).count e =
   (word.map aB).count e:=by cases orientation<;>simp
lemma eF (P:aa) (word:List P.Dart) :
  aT P∉(a1 word).map aB:=by simp [a1];exact fun _ _↦P1.du _
@[simp]
lemma vi (P:aa) (word:List P.Dart) :
  aj.pos (aT P)∉a1 word:=fun h ↦eF P _ (af4.2 ⟨_,h,rfl⟩)
@[simp]
lemma agA (P:aa) (word:List P.Dart) :
  aj.neg (aT P)∉a1 word:=fun h ↦eF P _ (af4.2 ⟨_,h,rfl⟩)
@[simp]
lemma ad4 (P:aa) (word:List P.Dart) :
  aj.pos (aT P)∉a5 (a1 word):=fun h ↦
 eF P _ (by
  simpa [aB] using List.mem_map_of_mem (f:=aB) h)
@[simp]
lemma ad5 (P:aa) (word:List P.Dart) :
  aj.neg (aT P)∉a5 (a1 word):=fun h ↦
 eF P _ (by
  simpa [aB] using List.mem_map_of_mem (f:=aB) h)
def dw (P:aa) (cut:ar P) :aj (Fin (P.cm+1)):=if cut.face.orientation then .neg (aT P) else .pos (aT P)
def j9 (P:aa) (cut:ar P) :aj (Fin (P.cm+1)):=(dw P cut).flip
@[simp]
lemma yo (P:aa) (cut:ar P) :
  aB (dw P cut)=aT P:=by
 cases h:cut.face.orientation<;>
  simp [dw,h,aB]
@[simp]
lemma aji (P:aa) (cut:ar P) :
  aB (j9 P cut)=aT P:=by rw [j9,wd,yo]
lemma dP (P:aa) (cut:ar P) (h:cut.face.orientation=false) :c1 P cut =
   a1 cut.left++[.pos (aT P)]:=by simp [c1,dh,h]
lemma lN (P:aa) (cut:ar P) (h:cut.face.orientation=true) :c1 P cut =
   .neg (aT P)::a5 (a1 cut.left):=by simp [c1,dh,h,a5,aj.flip]
lemma cG (P:aa) (cut:ar P) (h:cut.face.orientation=false) :ei P cut =
   .neg (aT P)::a1 cut.right:=by simp [ei,eo,h]
lemma gU (P:aa) (cut:ar P) (h:cut.face.orientation=true) :ei P cut =
   a5 (a1 cut.right)++[.pos (aT P)]:=by simp [ei,eo,h,a5,aj.flip]
@[simp]
lemma vE (P:aa) (cut:ar P) :
  c1 P cut.flip=ei P cut:=by
 cases h:cut.face.orientation<;>
  simp [c1,ei,dh,eo,ar.flip,cD.flip,h]<;>
  simp [a5,aj.flip]
@[simp]
lemma afn (P:aa) (cut:ar P) :
  ei P cut.flip=c1 P cut:=by
 simpa using
  (vE P cut.flip).symm
lemma k9 (P:aa) (cut:ar P) :
  dw P cut∈c1 P cut:=by
 cases h:cut.face.orientation<;>
  simp [c1,dh,dw,h,a5,aj.flip]
lemma kV (P:aa) (cut:ar P) :
  dw P cut∉ei P cut:=by cases h:cut.face.orientation<;>simp [cG,gU,dw,h]
lemma nt (P:aa) (cut:ar P) :
  j9 P cut∈ei P cut:=by cases h:cut.face.orientation<;>simp [cG,gU,j9,dw,h,aj.flip]
lemma iX (P:aa) (cut:ar P) (word:List P.Dart) :
  dw P cut∉a1 word:=by
 cases h:cut.face.orientation<;>
  simp [dw,h]
lemma jL (P:aa) (cut:ar P) (word:List P.Dart) :
  j9 P cut∉a1 word:=by
 cases h:cut.face.orientation<;>
  simp [j9,dw,h,aj.flip]
lemma jM (P:aa) (cut:ar P) (e:P.Edge) :(split P cut).aK (a8 P cut cut.face.face) e.castSucc =
   (cut.left.map aB).count e:=by unfold aK;rw [c5];refine (qy _ (dh P _) e.castSucc).trans ?_;have:aT P≠e.castSucc:=(P1.du e).symm;simp [dh,aB,mN,this]
lemma kv (P:aa) (cut:ar P) (e:P.Edge) :(split P cut).aK (bf P cut) e.castSucc =
   (cut.right.map aB).count e:=by unfold aK;rw [cx];refine (qy _ (eo P _) e.castSucc).trans ?_;have:aT P≠e.castSucc:=(P1.du e).symm;simp [eo,aB,mN,this]
lemma lO (P:aa) (cut:ar P) {f:P.Face} (h:f≠cut.face.face) (e:P.Edge) :(split P cut).aK (a8 P cut f) e.castSucc =
   P.aK f e:=by unfold aK;rw [cH P _ h];exact mN e (P.boundary f)
@[simp]
lemma ox (P:aa) (cut:ar P) :(split P cut).aK (a8 P cut cut.face.face)
   (aT P)=1:=by unfold aK;rw [c5];refine (qy _ (dh P _) (aT P)).trans ?_;simp [dh,aB,aq9.2 (eF P cut.left)]
@[simp]
lemma pU (P:aa) (cut:ar P) :
  (split P cut).aK (bf P cut) (aT P)=1:=by unfold aK;rw [cx];refine (qy _ (eo P _) (aT P)).trans ?_;simp [eo,aB,aq9.2 (eF P cut.right)]
lemma jl (P:aa) (cut:ar P) {f:P.Face} (h:f≠cut.face.face) :
  (split P cut).aK (a8 P cut f) (aT P)=0:=by unfold aK;rw [cH P _ h];exact aq9.mpr (eF P (P.boundary f))
lemma nQ (P:aa) (cut:ar P) (e:P.Edge) :P.aK cut.face.face e = (cut.left.map aB).count e +
    (cut.right.map aB).count e:=by rw [←P.gR,(cut.aW.map aB).perm.count_eq];simp
lemma aoZ {ι:Type*} [Fintype ι] [DecidableEq ι] (values:ι→ℕ) (ms:ι) (left right:ℕ) (gG:values ms=left+right) :
  (∑ x,if x=ms then left else values x)+right =
   ∑ x,values x:=by
 have hsum :
   (∑ x,if x=ms then left else values x) =
    left+∑ x∈Finset.univ.erase ms,values x:=by
  rw [←aqt Finset.univ
   (fun x↦if x=ms then left else values x)
   (ajL ms)]
  simp only [if_pos];congr 1;apply ajN rfl;intro x hx;have fu:x≠ms:=atq hx;simp [fu]
 rw [hsum]
 calc
  (left+∑ x∈Finset.univ.erase ms,values x)+right =
    (left+right)+∑ x∈Finset.univ.erase ms,values x:=by omega
  _=values ms+∑ x∈Finset.univ.erase ms,values x:=by rw [gG]
  _=∑ x,values x:=aqt Finset.univ values (ajL ms)
lemma ds (P:aa) (cut:ar P) (e:P.Edge) :P.a4 e =
   (split P cut).a4 e.castSucc:=by
 unfold a4;rw [←(aC P _).sum_comp,awi]
 erw [kv,←aqt _ _ (ajL cut.face.face),←aqt _ _ (ajL cut.face.face),jM,nQ,
  ajN rfl fun f hf↦lO P _ (atq hf) e]
 omega
@[simp]
lemma nv (P:aa) (cut:ar P) :
  (split P cut).a4 (aT P)=2:=by
 unfold a4;rw [←(aC P _).sum_comp,awi]
 erw [pU,←aqt _ _ (ajL cut.face.face),ox,
  Finset.sum_eq_zero fun f hf↦jl P _ (atq hf)]
 rfl
@[simp]
lemma abg {n:ℕ} (left right:List (aj (Fin n))) :(a1 left).IsRotated (a1 right) ↔ left.IsRotated right:=⟨fun h↦by simpa using P1.uI h,fun h↦h.map _⟩
lemma aN (P:aa) (cut:ar P) (h:P.ag) :
  (split P cut).ag:=by
 have m1:dw P _∈(split P _).boundary (a8 P _ cut.face.face):=c5 P _▸k9 P _;have m3:=cx P _▸nt P cut;have n1:=cx P _▸kV P cut;have hold {f} (hf:f≠cut.face.face):=cH P _ hf;refine ⟨⟨bf P _⟩,fun q↦?_,fun q r o3↦?_,fun e↦?_⟩
 ·rcases jb P _ q with ⟨f,rfl⟩ | rfl
  ·by_cases hf:f=cut.face.face
   ·exact hf▸List.ne_nil_of_mem m1
   ·rw [hold hf];exact fun h'↦h.2.1 f ((adk _).1 h')
  ·exact List.ne_nil_of_mem m3
 ·rcases jb P _ q with ⟨f,rfl⟩ | rfl<;>rcases jb P _ r with ⟨g,rfl⟩ | rfl
  ·by_cases hf:f=cut.face.face<;>by_cases hg:g=cut.face.face
   ·rw [hf,hg]
   ·subst hf;rw [hold hg] at o3;exact absurd (o3.mem_iff.1 m1) (iX P _ _)
   ·subst hg;rw [hold hf] at o3;exact absurd (o3.mem_iff.2 m1) (iX P _ _)
   ·rw [hold hf,hold hg] at o3;rw [h.2.2.1 f g ((abg _ _).1 o3)]
  ·by_cases hf:f=cut.face.face
   ·subst hf;exact absurd (o3.mem_iff.1 m1) n1
   ·rw [hold hf] at o3;exact absurd (o3.mem_iff.2 m3) (jL P _ _)
  ·by_cases hg:g=cut.face.face
   ·subst hg;exact absurd (o3.mem_iff.2 m1) n1
   ·rw [hold hg] at o3;exact absurd (o3.mem_iff.1 m3) (jL P _ _)
  ·rfl
 ·change Fin (P.cm+1) at e
  exact Fin.lastCases (.inr (by simpa [aT,P1.aT] using nv P _))
   (fun old↦ds P _ old▸h.2.2.2 old) e
def iY (P:aa) (cut:ar P) (q:(split P cut).Face):P.Face:=
 if h:q.val < P.faces.length then
  ⟨q.val,h⟩
 else
  cut.face.face
@[simp]
lemma wO (P:aa) (cut:ar P) (f:P.Face) :
  iY P cut (a8 P cut f)=f:=by simp [iY,a8]
@[simp]
lemma uJ (P:aa) (cut:ar P) :
  iY P cut (bf P cut)=cut.face.face:=by simp [iY,bf]
lemma su (P:aa) (cut:ar P) (q:(split P cut).Face) (e:P.Edge) (h:e.castSucc∈((split P cut).boundary q).map aB) :
  e∈(P.boundary (iY P cut q)).map aB:=by
 have:=nQ P cut e;have h:0 < (split P _).aK q e.castSucc:=aij.2 h;refine aij.1 ?_;rcases jb P _ q with ⟨f,rfl⟩ | rfl
 ·rw [wO];by_cases hf:f=cut.face.face
  ·subst hf;rw [jM] at h;unfold aK at this;omega
  ·rwa [lO P _ hf] at h
 ·rw [uJ,kv] at *;unfold aK at this;omega
lemma nw (P:aa) (cut:ar P) (q:(split P cut).Face) (h:aT P∈((split P cut).boundary q).map aB) :
  iY P cut q=cut.face.face:=by
 rcases jb P _ q with ⟨f,rfl⟩ | rfl
 ·rw [wO];by_contra hf
  exact (show 0 < (split P _).aK _ _ from aij.2 h).ne'
   (jl P _ hf)
 ·exact uJ P _
lemma zd (P:aa) (cut:ar P) {q r:(split P cut).Face} (h:(split P cut).cU q r) :Relation.ReflTransGen P.cU
   (iY P cut q) (iY P cut r):=by
 obtain ⟨b,hq,hr⟩:=h;induction b using Fin.lastCases with
 | last=>rw [nw P _ q hq,nw P _ r hr]
 | cast e=>exact .single ⟨e,su P _ q e hq,su P _ r e hr⟩
lemma afo (P:aa) (cut:ar P) {q r:(split P cut).Face} (h:Relation.ReflTransGen (split P cut).cU q r) :Relation.ReflTransGen P.cU
   (iY P cut q) (iY P cut r):=by
 induction h using Relation.ReflTransGen.trans_induction_on with
 | refl=>exact Relation.ReflTransGen.refl
 | single adV=>exact zd P _ adV
 | trans _ _ qT qU=>exact qT.trans qU
lemma ad6 (P:aa) (cut:ar P) (h:(split P cut).IsConnected) :P.IsConnected:=
 ⟨h.1.map (iY P _),fun f g↦by
  simpa using afo P _ (h.2 (a8 P _ f) (a8 P _ g))⟩
end P2
def fP (P Q:aa):Prop:=
 ∃ cut:ar P,
  (cut.gT∨P.tN) ∧
   Nonempty (ay (P2.split P cut) Q)
namespace fP
lemma canonical (P:aa) (cut:ar P) (aog:cut.gT) :fP P (P2.split P cut):=⟨cut,Or.inl aog,⟨ay.refl _⟩⟩
lemma e4 {P Q:aa} (y8:fP P Q) (h:P.ag) :Q.ag:=
 let ⟨cut,_,⟨e⟩⟩:=y8
 e.e4 (P2.aN P cut h)
end fP
end aa
end ai
end Topology
end aL
end
noncomputable section
namespace aL.Topology.ai
open Complex
namespace af
def sv (n k:ℕ):Circle:=Circle.exp (2*Real.pi*k / n)
def fW {n m : ℕ} (h : n=m) (k : ℕ) :
    af n≃ₜaf m := by
  subst m
  exact
    { toFun := fun z => ⟨(sv n k : ℂ)*z.val, by simpa [akd] using z.2⟩
      invFun := fun z => ⟨((sv n k)⁻¹ : Circle)*z.val, by simpa [akd] using z.2⟩
      left_inv := fun z => af.ext (by simp)
      right_inv := fun z => af.ext (by simp)
      continuous_toFun := continuous_induced_rng.2 (by fun_prop)
      continuous_invFun := continuous_induced_rng.2 (by fun_prop) }
@[simp]
lemma aiY {n m : ℕ} (h : n=m) (k : ℕ) (z : af n) :(fW h k z).val=(sv n k : ℂ)*z.val :=by subst m; rfl
def af8 {n:ℕ} (hn:0 < n) (k:ℕ) (i:Fin n):Fin n:=⟨(i.val+k) % n,ari _ hn⟩
@[simp]
lemma ahj {n:ℕ} (hn:0 < n) (k:ℕ) (i:Fin n) :(af8 hn k i).val=(i.val+k) % n:=rfl
lemma adl {n : ℕ} (hn : 0 < n) (k : ℕ) (i : Fin n) (t : unitInterval) :fW (Eq.refl n) k (side i t) =
   side (af8 hn k i) t := by refine af.ext (congrArg Subtype.val (?_ : sv n k*Circle.exp _=_));rw [sv, ← arK, aes];refine ⟨((i.val+k) / n : ℕ), ?_⟩;have := congrArg (Nat.cast : ℕ→ℝ) (Nat.mod_add_div (i.val+k) n);push_cast at this;simp only [aP, ahj, Int.cast_natCast];field_simp;linarith
lemma d5 {n m:ℕ} (h:n=m) (hm:0 < m) (k:ℕ) (i:Fin n) (t:unitInterval) :fW h k (side i t) = side
    (⟨(i.val+k) % m,ari _ hm⟩:Fin m) t:=by subst m;exact adl hm k i t
end af
namespace aa.ay
open av
variable {P Q:aa}
def fy (e:ay P Q) (f:P.Face):ℕ:=Classical.choose (e.aW f).symm
lemma acB (e:ay P Q) (f:P.Face) :(Q.boundary (e.aC f)).rotate (e.fy f) = (P.boundary f).map e.bx.mapDart:=aev (e.aW f).symm
def ka (e:ay P Q) (aq:Q.ag) (f:P.Face) (i:Fin (P.boundary f).length) :
  Fin (Q.boundary (e.aC f)).length:=by exact ⟨(i.val+e.fy f) % (Q.boundary (e.aC f)).length,ari _ (aeA (aq.2.1 _))⟩
@[simp]
lemma aqj (e:ay P Q) (aq:Q.ag) (f:P.Face) (i:Fin (P.boundary f).length) :(e.ka aq f i).val = (i.val+e.fy f) % (Q.boundary (e.aC f)).length:=rfl
lemma oV (e:ay P Q) (aq:Q.ag) (f:P.Face) (i:Fin (P.boundary f).length) :(Q.boundary (e.aC f)).get (e.ka aq f i) =
   e.bx.mapDart ((P.boundary f).get i):=by have h:=congrArg (·[i.val]?) (e.acB f);rw [asd (e.dC f▸i.isLt)] at h;simp [i.isLt] at h;exact Option.some_inj.1 ((amV _).symm.trans h)
def dk (e:ay P Q) (f:P.Face) :af (P.boundary f).length ≃ₜ af (Q.boundary (e.aC f)).length:=af.fW (e.dC f) (e.fy f)
def aQ (e:ay P Q) :P.aF≃ₜQ.aF:=
 (atI e.aC.bijective
   (fun f=>(e.dk f).isHomeomorph)).homeomorph
  (Sigma.map e.aC fun f=>e.dk f)
@[simp]
lemma tD (e:ay P Q) (x:P.aF) :(e.aQ x).1=e.aC x.1:=rfl
@[simp]
lemma abL (e:ay P Q) (x:P.aF) :(e.aQ x).2=e.dk x.1 x.2:=rfl
lemma afp (e:ay P Q) (aq:Q.ag) (f:P.Face) (i:Fin (P.boundary f).length) (t:unitInterval) :e.aQ ⟨f,af.side i t⟩ = ⟨e.aC f,af.side (e.ka aq f i) t⟩:=av5 rfl (heq_of_eq (af.d5 (e.dC f) (aeA (aq.2.1 _)) _ i t))
def cs (e:ay P Q) (aq:Q.ag) :P.an→Q.an
 | ⟨f,i⟩=>⟨e.aC f,e.ka aq f i⟩
@[simp]
lemma afT (e:ay P Q) (aq:Q.ag) (o:P.an) :(e.cs aq o).1=e.aC o.1:=rfl
@[simp]
lemma ale (e:ay P Q) (aq:Q.ag) (o:P.an) :(e.cs aq o).2.val = (o.2.val+e.fy o.1) % (Q.boundary (e.aC o.1)).length:=rfl
lemma g5 (e:ay P Q) (aq:Q.ag) (o:P.an) :(e.cs aq o).bg = e.bx.mapDart o.bg:=e.oV aq o.1 o.2
lemma xW (e:ay P Q) (aq:Q.ag) (f:P.Face) :
  Function.Injective (e.ka aq f):=by
 intro i j hij;have hlen:=e.dC f
 have auL :
   i.val+e.fy f ≡ j.val+e.fy f
    [MOD (Q.boundary (e.aC f)).length]:=by exact congrArg Fin.val hij
 have ah2 :
   i.val ≡ j.val [MOD (Q.boundary (e.aC f)).length]:=am6 (e.fy f) auL
 apply af6;unfold Nat.ModEq at ah2;rw [←hlen,ais i.isLt,ais j.isLt] at ah2;exact ah2
lemma jm (e:ay P Q) (aq:Q.ag) :
  Function.Injective (e.cs aq):=by rintro ⟨f,i⟩ ⟨g,j⟩ h;obtain rfl:f=g:=e.aC.injective (congrArg Sigma.fst h);have:=am6 _ (congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp h).2):i.val+e.fy f ≡ _ [MOD (Q.boundary (e.aC f)).length]);rw [Nat.ModEq,←e.dC f,ais i.isLt,ais j.isLt] at this;exact av5 rfl (heq_of_eq (af6 this))
@[simp]
lemma lP (e:ay P Q) (aq:Q.ag) (o:P.an) :(e.cs aq o).edge=e.cv o.edge:=(congrArg aB (e.g5 aq o)).trans (a2.r4 _ _)
def iC (e:ay P Q) (aq:Q.ag) (pairing:P.ao) :
  Q.ao where
 source:=e.cs aq pairing.source
 target:=e.cs aq pairing.target
 bB:=(e.jm aq).ne pairing.bB
 bL:=by simpa [←e.gn] using pairing.bL
 ca:=by simpa [←e.gn] using pairing.ca
 direction:=pairing.direction
 compatible:=by obtain ⟨_,_,_,_,_,_ | _,h⟩:=pairing<;>simp_all [e.g5,a2.we]
@[simp]
lemma ad7 (e:ay P Q) (aq:Q.ag) (pairing:P.ao) :(e.iC aq pairing).direction=pairing.direction:=rfl
@[simp]
lemma afU (e:ay P Q) (aq:Q.ag) (pairing:P.ao) :(e.iC aq pairing).source = e.cs aq pairing.source:=rfl
@[simp]
lemma afV (e:ay P Q) (aq:Q.ag) (pairing:P.ao) :(e.iC aq pairing).target = e.cs aq pairing.target:=rfl
lemma dx (e:ay P Q) (aq:Q.ag) (o:P.an) (t:unitInterval) :e.aQ ((P.aX o).point t) = (Q.aX (e.cs aq o)).point t:=e.afp aq o.1 o.2 t
def sw (e:ay P Q) :P.an ≃ Q.an:=Equiv.sigmaCongr e.aC fun f=>(Fin.castOrderIso (e.dC f)).toEquiv
def bs (e:ay P Q) (aq:Q.ag) :P.an ≃ Q.an:=
 Equiv.ofBijective (e.cs aq)
  ((ait _).mpr ⟨e.jm aq,Fintype.card_congr e.sw⟩)
@[simp]
lemma adm (e:ay P Q) (aq:Q.ag) (o:P.an) :e.bs aq o=e.cs aq o:=rfl
@[simp]
lemma dy (e:ay P Q) (aq:Q.ag) (o:Q.an) :e.cs aq ((e.bs aq).symm o)=o:=(e.bs aq).apply_symm_apply o
lemma ej (e:ay P Q) (aq:Q.ag) (o:Q.an) (t:unitInterval) :e.aQ.symm ((Q.aX o).point t) =
   (P.aX ((e.bs aq).symm o)).point t:=by rw [avQ,dx _ aq,dy]
lemma aav (e:ay P Q) (aq:Q.ag) (o:Q.an) :e.bx.mapDart ((e.bs aq).symm o).bg =
   o.bg:=by rw [←e.g5 aq,dy]
lemma iD (e:ay P Q) (aq:Q.ag) (o:Q.an) :
  e.cv ((e.bs aq).symm o).edge=o.edge:=by rw [←e.lP aq,dy]
def h8 (e:ay P Q) (aq:Q.ag) (pairing:Q.ao) :
  P.ao where
 source:=(e.bs aq).symm pairing.source
 target:=(e.bs aq).symm pairing.target
 bB:=(e.bs aq).symm.injective.ne pairing.bB
 bL:=by simpa [e.gn,e.iD] using pairing.bL
 ca:=by simpa [e.gn,e.iD] using pairing.ca
 direction:=pairing.direction
 compatible:=by obtain ⟨_,_,_,_,_,_ | _,h⟩:=pairing<;>apply e.bx.ae1.injective<;>simp_all [e.aav,a2.we]
@[simp]
lemma acC (e:ay P Q) (aq:Q.ag) (pairing:Q.ao) :(e.h8 aq pairing).direction=pairing.direction:=rfl
lemma jv (e:ay P Q) (aq:Q.ag) (pairing:P.ao) (t:unitInterval) :e.aQ (pairing.aw.source.point t) = ((e.iC aq pairing).aw.source.point t):=e.dx aq pairing.source t
lemma jw (e:ay P Q) (aq:Q.ag) (pairing:P.ao) (t:unitInterval) :e.aQ (pairing.aw.target.point t) = ((e.iC aq pairing).aw.target.point t):=e.dx aq pairing.target t
lemma rR (e:ay P Q) (aq:Q.ag) (pairing:P.ao) (t:unitInterval) :e.aQ (pairing.aw.target.point (pairing.aw.parameter t)) = (e.iC aq pairing).aw.target.point ((e.iC aq pairing).aw.parameter t):=e.jw aq pairing _
lemma f7 (e:ay P Q) (_validP:P.ag) (aq:Q.ag) (pairing:P.ao) (t:unitInterval) :Q.a6 aq (e.aQ (pairing.aw.source.point t)) (e.aQ (pairing.aw.target.point
     (pairing.aw.parameter t))):=by rw [jv _ aq,rR];exact aO.i7 _ (cV aq _) t
lemma kb (e:ay P Q) (ah:P.ag) (aq:Q.ag) {x y:P.aF} (cb:P.a6 ah x y) :
  Q.a6 aq (e.aQ x) (e.aQ y):=((amL _).comap e.aQ).eqvGen_iff.1 (am4 (r:=aO.Generator _) (fun _ _ ⟨_,h,t⟩=>by obtain ⟨p,rfl⟩:=h; exact e.f7 ah aq p t) _ _ cb)
lemma h9 (e:ay P Q) (aq:Q.ag) (pairing:Q.ao) (t:unitInterval) :e.aQ.symm (pairing.aw.source.point t) = ((e.h8 aq pairing).aw.source.point t):=e.ej aq pairing.source t
lemma ia (e:ay P Q) (aq:Q.ag) (pairing:Q.ao) (t:unitInterval) :e.aQ.symm (pairing.aw.target.point t) = ((e.h8 aq pairing).aw.target.point t):=e.ej aq pairing.target t
lemma pV (e:ay P Q) (aq:Q.ag) (pairing:Q.ao) (t:unitInterval) :e.aQ.symm (pairing.aw.target.point (pairing.aw.parameter t)) = (e.h8 aq pairing).aw.target.point ((e.h8 aq pairing).aw.parameter t):=e.ia aq pairing _
lemma eW (e:ay P Q) (ah:P.ag) (aq:Q.ag) (pairing:Q.ao) (t:unitInterval) :P.a6 ah (e.aQ.symm (pairing.aw.source.point t)) (e.aQ.symm (pairing.aw.target.point
     (pairing.aw.parameter t))):=by rw [h9 _ aq,pV];exact aO.i7 _ (cV ah _) t
lemma ib (e:ay P Q) (ah:P.ag) (aq:Q.ag) {x y:Q.aF} (cb:Q.a6 aq x y) :P.a6 ah (e.aQ.symm x)
   (e.aQ.symm y):=((amL _).comap e.aQ.symm).eqvGen_iff.1 (am4 (r:=aO.Generator _) (fun _ _ ⟨_,h,t⟩=>by obtain ⟨p,rfl⟩:=h; exact e.eW ah aq p t) _ _ cb)
lemma iE (e:ay P Q) (ah:P.ag) (aq:Q.ag) (x y:P.aF) :P.a6 ah x y ↔
   Q.a6 aq (e.aQ x) (e.aQ y):=⟨e.kb ah aq,fun h=>by simpa using e.ib ah aq h⟩
def bW (e:ay P Q) (ah:P.ag) (aq:Q.ag) :P.aI ah≃ₜQ.aI aq:=
 aO.u0 e.aQ
  (e.iE ah aq)
lemma bK (e:ay P Q) (ah:P.ag) (aq:Q.ag) :P.bd Q ah aq:=⟨e.bW ah aq⟩
end aa.ay
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
namespace aa
def c2 (P Q:aa):Prop:=
 Nonempty (ay P Q) ∨
  fO P Q∨fP P Q
namespace c2
lemma afq {P Q:aa} (e:ay P Q) :c2 P Q:=Or.inl ⟨e⟩
lemma p1 {P Q:aa} (h:fO P Q) :c2 P Q:=Or.inr (Or.inl h)
lemma p2 {P Q:aa} (h:fP P Q) :c2 P Q:=Or.inr (Or.inr h)
lemma e4 {P Q:aa} (y8:c2 P Q) (ah:P.ag) :
  Q.ag:=by
 rcases y8 with aoh | ama
 ·rcases aoh with ⟨e⟩;exact e.e4 ah
 ·rcases ama with hP1 | hP2
  ·exact hP1.e4 ah
  ·exact hP2.e4 ah
end c2
def gs (P Q:aa):Prop:=Relation.ReflTransGen c2 P Q
namespace gs
lemma single {P Q:aa} (h:c2 P Q):gs P Q:=Relation.ReflTransGen.single h
lemma afq {P Q:aa} (e:ay P Q):gs P Q:=single (c2.afq e)
lemma p1 {P Q:aa} (h:fO P Q):gs P Q:=single (c2.p1 h)
lemma p2 {P Q:aa} (h:fP P Q):gs P Q:=single (c2.p2 h)
lemma trans {P Q R:aa} (y8:gs P Q) (hQR:gs Q R) :gs P R:=Relation.ReflTransGen.trans y8 hQR
lemma e4 {P Q:aa} (y8:gs P Q) (ah:P.ag) :
  Q.ag:=by
 induction y8 with
 | refl=>exact ah
 | tail _ yM ih=>exact yM.e4 ih
end gs
def gu (P Q:aa):Prop:=∃ R:aa,gs P R∧gs Q R
namespace gu
end gu
namespace ah3
end ah3
namespace bd
lemma refl (P:aa) (ah:P.ag) :P.bd P ah ah:=⟨Homeomorph.refl _⟩
lemma symm {P Q:aa} {ah:P.ag} {aq:Q.ag} (h:P.bd Q ah aq) :
  Q.bd P aq ah:=by rcases h with ⟨e⟩;exact ⟨e.symm⟩
lemma trans {P Q R:aa} {ah:P.ag} {aq:Q.ag} {ze:R.ag} (y8:P.bd Q ah aq) (hQR:Q.bd R aq ze) :
  P.bd R ah ze:=by rcases y8 with ⟨ePQ⟩;rcases hQR with ⟨eQR⟩;exact ⟨ePQ.trans eQR⟩
end bd
def c2.cQ:Prop:=
 ∀ {P Q:aa},c2 P Q →
  ∀ (ah:P.ag) (aq:Q.ag),
   P.bd Q ah aq
def fO.cQ:Prop:=
 ∀ {P Q:aa},fO P Q →
  ∀ (ah:P.ag) (aq:Q.ag),
   P.bd Q ah aq
def fP.cQ:Prop:=
 ∀ {P Q:aa},fP P Q →
  ∀ (ah:P.ag) (aq:Q.ag),
   P.bd Q ah aq
lemma c2.gE (hP1:fO.cQ) (hP2:fP.cQ) :
  c2.cQ:=by
 intro P Q yM ah aq;rcases yM with aoh | ama
 ·rcases aoh with ⟨e⟩;exact e.bK ah aq
 ·rcases ama with ap1 | ap2
  ·exact hP1 ap1 ah aq
  ·exact hP2 ap2 ah aq
lemma gs.bK (aaw:c2.cQ) {P Q:aa} (y8:gs P Q) (ah:P.ag) (aq:Q.ag) :
  P.bd Q ah aq:=by
 induction y8 with
 | refl=>exact bd.refl P ah
 | @tail R Q hPR yM ih=>let ze:R.ag:=gs.e4 hPR ah;exact (ih ze).trans (aaw yM ze aq)
lemma gu.bK (aaw:c2.cQ) {P Q:aa} (h:gu P Q) (ah:P.ag) (aq:Q.ag) :
  P.bd Q ah aq:=by
 rcases h with ⟨R,hPR,hQR⟩;let ze:R.ag:=gs.e4 hPR ah
 exact
  (hPR.bK aaw ah ze).trans
   (hQR.bK aaw aq ze).symm
end aa
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
namespace dm
def eT:List ℕ→ℝ→ℝ
 | [],_=>0
 | w::weights,x=>if x≤1 then w*x else w+eT weights (x - 1)
def f5:List ℕ→ℝ→ℝ
 | [],_=>0
 | w::weights,y=>if y≤w then y / w else 1+f5 weights (y - w)
def Positive (weights:List ℕ):Prop:=∀ w∈weights,0 < w
lemma Positive.head {w:ℕ} {weights:List ℕ} (h:Positive (w::weights)):0 < w:=h w (by simp)
lemma Positive.tail {w:ℕ} {weights:List ℕ}
  (h:Positive (w::weights)):Positive weights:=fun v hv=>h v (.tail _ hv)
lemma ahk {weights:List ℕ} (h:Positive weights) (i:Fin weights.length) :
  (weights.take i).sum < weights.sum:=by have:=h _ (List.getElem_mem i.2);rw [←avB weights i,List.drop_eq_getElem_cons i.2,aoU];omega
@[simp]
lemma asq (x:ℝ):eT [] x=0:=rfl
@[simp]
lemma aqk (y:ℝ):f5 [] y=0:=rfl
@[simp]
lemma afr (weights:List ℕ):eT weights 0=0:=by cases weights<;>simp [eT]
@[simp]
lemma ap3 (weights:List ℕ):f5 weights 0=0:=by cases weights<;>simp [f5]
@[simp]
lemma ah4 (weights:List ℕ) :
  eT weights weights.length=weights.sum:=by induction weights<;>simp_all [eT]
lemma afs (weights:List ℕ) :
  Continuous (eT weights):=by
 induction weights with
 | nil=>exact continuous_const
 | cons w weights ih=>exact ar3 (by fun_prop) (by fun_prop) continuous_id continuous_const (by rintro x rfl; simp)
lemma ad8 (weights:List ℕ) (h:Positive weights) :
  Continuous (f5 weights):=by
 induction weights with
 | nil=>exact continuous_const
 | cons w weights ih=>have:=ih h.tail;exact ar3 (by fun_prop) (by fun_prop) continuous_id continuous_const (by rintro x rfl; simp [h.head.ne'])
lemma adn {weights:List ℕ} (h:Positive weights) {x:ℝ} (hx0:0≤x) (ach:x≤weights.length) :
  0≤eT weights x:=by
 induction weights generalizing x with
 | nil=>simp
 | cons w weights ih=>
   by_cases hx:x≤1
   ·rw [eT,if_pos hx];exact mul_nonneg (by exact_mod_cast h.head.le) hx0
   ·rw [eT,if_neg hx];have aj7:0≤x - 1:=by linarith
    have aft:x - 1≤weights.length:=by rw [sub_le_iff_le_add];simpa only [aoL,am8,arQ] using ach
    exact add_nonneg (by positivity)
     (ih h.tail aj7 aft)
lemma ah5 {weights:List ℕ} (h:Positive weights) {x:ℝ} (hx0:0≤x) (ach:x≤weights.length) :
  eT weights x≤weights.sum:=by
 induction weights generalizing x with
 | nil=>simp
 | cons w weights ih=>
   by_cases hx:x≤1
   ·rw [eT,if_pos hx]
    have hw0:(0:ℝ)≤w:=by positivity
    have hmul:(w:ℝ)*x≤w:=by nlinarith
    rw [aoU,am8]
    exact hmul.trans
     (le_add_of_nonneg_right (ajM _))
   ·rw [eT,if_neg hx]
    have aj7:0≤x - 1:=by linarith
    have aft:x - 1≤weights.length:=by
     rw [sub_le_iff_le_add]
     simpa only [aoL,am8,arQ] using ach
    have amb:=ih h.tail aj7 aft
    rw [aoU,am8]
    linarith
lemma akS {weights:List ℕ} (h:Positive weights) {x:ℝ} (hx0:0 < x) (ach:x≤weights.length) :
  0 < eT weights x:=by
 cases weights with
 | nil=>
   simp at ach
   linarith
 | cons w weights=>
   by_cases hx:x≤1
   ·rw [eT,if_pos hx]
    exact mul_pos (by exact_mod_cast h.head) hx0
   ·rw [eT,if_neg hx]
    have aj7:0≤x - 1:=by linarith
    have aft:x - 1≤weights.length:=by
     rw [sub_le_iff_le_add]
     simpa only [aoL,am8,arQ] using ach
    have amb:=
     adn h.tail aj7 aft
    have hw:(0:ℝ) < w:=by exact_mod_cast h.head
    linarith
lemma abh {weights:List ℕ} (h:Positive weights) {y:ℝ} (hy0:0≤y) (aci:y≤weights.sum) :
  0≤f5 weights y:=by
 induction weights generalizing y with
 | nil=>simp
 | cons w weights ih=>
   by_cases hy:y≤w
   ·rw [f5,if_pos hy]
    exact div_nonneg hy0 (by exact_mod_cast h.head.le)
   ·rw [f5,if_neg hy]
    have aj8:0≤y - w:=by linarith
    have afu:y - w≤weights.sum:=by
     rw [sub_le_iff_le_add]
     simpa only [aoU,am8,add_comm] using aci
    exact add_nonneg (by norm_num) (ih h.tail aj8 afu)
lemma aeO {weights:List ℕ} (h:Positive weights) {y:ℝ} (hy0:0≤y) (aci:y≤weights.sum) :
  f5 weights y≤weights.length:=by
 induction weights generalizing y with
 | nil=>simp
 | cons w weights ih=>
   by_cases hy:y≤w
   ·rw [f5,if_pos hy]
    have hw:(0:ℝ) < w:=by exact_mod_cast h.head
    have hdiv:y / (w:ℝ)≤1:=(div_le_one hw).2 hy
    rw [aoL]
    push_cast
    exact hdiv.trans (by
     have:(0:ℝ)≤weights.length:=by positivity
     linarith)
   ·rw [f5,if_neg hy]
    have aj8:0≤y - w:=by linarith
    have afu:y - w≤weights.sum:=by
     rw [sub_le_iff_le_add]
     simpa only [aoU,am8,add_comm] using aci
    have amb:=ih h.tail aj8 afu
    rw [aoL]
    push_cast
    linarith
lemma aiZ {weights:List ℕ} (h:Positive weights) {y:ℝ} (hy0:0 < y) (aci:y≤weights.sum) :
  0 < f5 weights y:=by
 cases weights with
 | nil=>
   simp at aci
   linarith
 | cons w weights=>
   by_cases hy:y≤w
   ·rw [f5,if_pos hy]
    exact div_pos hy0 (by exact_mod_cast h.head)
   ·rw [f5,if_neg hy]
    have aj8:0≤y - w:=by linarith
    have afu:y - w≤weights.sum:=by
     rw [sub_le_iff_le_add]
     simpa only [aoU,am8,add_comm] using aci
    have amb:=
     abh h.tail aj8 afu
    linarith
lemma afW {weights:List ℕ} (h:Positive weights) {x:ℝ} (hx0:0≤x) (ach:x≤weights.length) :
  f5 weights (eT weights x)=x:=by
 induction weights generalizing x with
 | nil=>simp at *; linarith
 | cons w ws ih=>
  have hw:(0:ℝ) < w:=by exact_mod_cast h.head
  have h1:x - 1≤ws.length:=by simp at ach; linarith
  rw [eT]; split_ifs with hx
  ·rw [f5,if_pos (by nlinarith)]; field_simp
  ·rw [f5,if_neg (by linarith [akS h.tail (by linarith) h1]),add_sub_cancel_left,
    ih h.tail (by linarith) h1]; ring
lemma afX {weights:List ℕ} (h:Positive weights) {y:ℝ} (hy0:0≤y) (aci:y≤weights.sum) :
  eT weights (f5 weights y)=y:=by
 induction weights generalizing y with
 | nil=>simp at *; linarith
 | cons w ws ih=>
  have hw:(0:ℝ) < w:=by exact_mod_cast h.head
  have h1:y - w≤ws.sum:=by simp only [aoU,am8] at aci; linarith
  rw [f5]; split_ifs with hy
  ·rw [eT,if_pos ((div_le_one hw).2 hy)]; field_simp
  ·rw [eT,if_neg (by linarith [aiZ h.tail (by linarith) h1]),add_sub_cancel_left,
    ih h.tail (by linarith) h1]; ring
def dU (weights:List ℕ) (h:Positive weights) :Set.Icc (0:ℝ) (0+weights.length) ≃ₜ
   Set.Icc (0:ℝ) (0+weights.sum) where
 toFun x:=
  ⟨eT weights x,
   adn h x.property.1 (by simpa using x.property.2),
   by
    simpa using
     ah5 h x.property.1 (by simpa using x.property.2)⟩
 invFun y:=
  ⟨f5 weights y,
   abh h y.property.1 (by simpa using y.property.2),
   by
    simpa using
     aeO h y.property.1 (by simpa using y.property.2)⟩
 left_inv:=by intro x;apply aa5;exact afW h x.property.1 (by simpa using x.property.2)
 right_inv:=by intro y;apply aa5;exact afX h y.property.1 (by simpa using y.property.2)
 continuous_toFun:=by apply continuous_induced_rng.2;exact (afs weights).comp continuous_subtype_val
 continuous_invFun:=by apply continuous_induced_rng.2;exact (ad8 weights h).comp continuous_subtype_val
@[simp]
lemma ah6 (weights:List ℕ) (h:Positive weights) (x:Set.Icc (0:ℝ) (0+weights.length)) :(dU weights h x).val=eT weights x:=rfl
@[simp]
lemma tE (weights:List ℕ) (h:Positive weights) :dU weights h
    ⟨0,by simp⟩ =
   (⟨0,by constructor<;>positivity⟩ :
    Set.Icc (0:ℝ) (0+weights.sum)):=aa5 (afr _)
lemma rH (weights:List ℕ) (h:Positive weights) :dU weights h
    ⟨0+weights.length,by simp⟩ =
   (⟨0+weights.sum,⟨by positivity,le_rfl⟩⟩ :
    Set.Icc (0:ℝ) (0+weights.sum)):=aa5 (by simp)
lemma lQ (weights:List ℕ) (h:Positive weights) [Fact (0 < (weights.length:ℝ))] [Fact (0 < (weights.sum:ℝ))] (x y:Set.Icc (0:ℝ) (0+weights.length)) :AddCircle.EndpointIdent (weights.length:ℝ) 0 x y ↔ AddCircle.EndpointIdent (weights.sum:ℝ) 0 (dU weights h x)
    (dU weights h y):=by
 refine ⟨fun cb=>?_,fun cb=>?_⟩
 ·cases cb; rw [tE,rH]; exact .mk
 generalize hx:dU weights h x=a at cb;generalize hy:dU weights h y=b at cb;cases cb;obtain rfl:x=⟨0,by simp⟩:=(dU weights h).injective (by rw [hx,tE])
 obtain rfl:y=⟨0+weights.length,by simp⟩:=(dU weights h).injective (by rw [hy,rH])
 exact .mk
def acD (weights:List ℕ) (h:Positive weights) [Fact (0 < (weights.length:ℝ))] [Fact (0 < (weights.sum:ℝ))] :Quot (AddCircle.EndpointIdent (weights.length:ℝ) 0) ≃ₜ
   Quot (AddCircle.EndpointIdent (weights.sum:ℝ) 0) where
 toFun:=
  Quot.lift
   (fun x=>Quot.mk _ (dU weights h x))
   fun x y cb=>Quot.sound ((lQ weights h x y).mp cb)
 invFun:=
  Quot.lift
   (fun y=>Quot.mk _ ((dU weights h).symm y))
   fun _ _ cb=>Quot.sound ((lQ weights h _ _).mpr (by simpa using cb))
 left_inv:=by rintro ⟨_⟩; simp
 right_inv:=by rintro ⟨_⟩; simp
 continuous_toFun:=continuous_quot_lift _ (continuous_quot_mk.comp (dU weights h).continuous)
 continuous_invFun:=continuous_quot_lift _ (continuous_quot_mk.comp (dU weights h).symm.continuous)
def rh (weights:List ℕ) (h:Positive weights) (fu:weights≠[]) :
  AddCircle (weights.length:ℝ)≃ₜAddCircle (weights.sum:ℝ):=by
 letI:Fact (0 < (weights.length:ℝ)):=⟨by exact_mod_cast aeA fu⟩
 letI:Fact (0 < (weights.sum:ℝ)):=⟨by exact_mod_cast avm weights h fu⟩
 exact
  (AddCircle.homeoIccQuot (weights.length:ℝ) 0).trans
   ((acD weights h).trans (AddCircle.homeoIccQuot (weights.sum:ℝ) 0).symm)
def fX (weights:List ℕ) (h:Positive weights) (fu:weights≠[]) :
  Circle≃ₜCircle:=by
 have rb:(weights.length:ℝ)≠0:=by exact_mod_cast (aeA fu).ne'
 have hsum:(weights.sum:ℝ)≠0:=by exact_mod_cast (avm weights h fu).ne'
 exact
  (AddCircle.homeomorphCircle rb).symm |>.trans
   ((rh weights h fu).trans (AddCircle.homeomorphCircle hsum))
lemma sx (weights:List ℕ) (h:Positive weights) (fu:weights≠[]) (x:ℝ) (hx:x∈Set.Ico 0 (weights.length:ℝ)) :rh weights h fu (x:AddCircle (weights.length:ℝ)) =
   (eT weights x:AddCircle (weights.sum:ℝ)):=by
 letI:Fact (0 < (weights.length:ℝ)):=⟨by exact_mod_cast aeA fu⟩
 letI:Fact (0 < (weights.sum:ℝ)):=⟨by exact_mod_cast avm weights h fu⟩
 unfold rh;simp only [ac6]
 have gj :
   (AddCircle.homeoIccQuot (weights.length:ℝ) 0)
     (x:AddCircle (weights.length:ℝ)) =
    Quot.mk _ ⟨x,hx.1,by simpa using hx.2.le⟩:=by
  change Quot.mk _
   (Set.inclusion aq7 (AddCircle.equivIco (weights.length:ℝ) 0 (x:AddCircle (weights.length:ℝ))))=_
  rw [AddCircle.equivIco,atD];apply congrArg (Quot.mk _);apply aa5
  exact (toIcoMod_eq_self (Fact.out:0 < (weights.length:ℝ))).2
   (by simpa only [zero_add] using hx)
 rw [gj];rfl
lemma nR (weights:List ℕ) (h:Positive weights) (fu:weights≠[]) (x:ℝ) (hx:x∈Set.Ico 0 (weights.length:ℝ)) :fX weights h fu (Circle.exp (2*Real.pi / weights.length*x)) =
   Circle.exp (2*Real.pi / weights.sum*eT weights x):=by
 have rb:(weights.length:ℝ)≠0:=by exact_mod_cast (aeA fu).ne'
 have hsum:(weights.sum:ℝ)≠0:=by exact_mod_cast (avm weights h fu).ne'
 rw [show Circle.exp (2*Real.pi / weights.length*x) =
   AddCircle.homeomorphCircle rb
    (x:AddCircle (weights.length:ℝ)) by rw [anl,arZ]]
 unfold fX;simp only [ac6,ail];rw [sx weights h fu x hx];rw [anl,arZ]
lemma aag (weights:List ℕ) (i:Fin weights.length) (t:unitInterval) :eT weights ((i:ℝ)+t) =
   (weights.take i).sum+weights.get i*(t:ℝ):=by
 induction weights with
 | nil=>exact i.elim0
 | cons w ws ih=>
  refine Fin.cases (by simp [eT,t.2.2]) (fun j=>?_) i
  have:∀ x:ℝ,1≤x→eT (w::ws) x=w+eT ws (x - 1):=fun x hx=>by
   rw [eT]; split_ifs with h
   ·simp [le_antisymm h hx]
   ·rfl
  rw [this _ (by simp; linarith [t.2.1,(ajM j:(0:ℝ)≤j)]),
   show ((j.succ:ℕ):ℝ)+t - 1=j+t by simp; ring,ih]
  simp [List.take_succ_cons];ring
lemma wP (weights:List ℕ) (h:Positive weights) (fu:weights≠[]) (i:Fin weights.length) (t:unitInterval) (qz :((i:ℝ)+(t:ℝ)) < weights.length) :fX weights h fu (Circle.exp (2*Real.pi / weights.length*((i:ℝ)+(t:ℝ)))) = Circle.exp (2*Real.pi / weights.sum *
     ((weights.take i).sum+weights.get i*(t:ℝ))):=by rw [nR weights h fu _ ⟨add_nonneg (ajM _) t.2.1,qz⟩,aag]
lemma f8 (weights:List ℕ) (h:Positive weights) (fu:weights≠[]) (i:Fin weights.length) (t:unitInterval) :fX weights h fu (Circle.exp (2*Real.pi / weights.length*((i:ℝ)+(t:ℝ)))) = Circle.exp (2*Real.pi / weights.sum *
     ((weights.take i).sum+weights.get i*(t:ℝ))):=by
 by_cases qz :
   ((i:ℝ)+(t:ℝ)) < weights.length
 ·exact wP weights h fu i t qz
 ·have hle :
    ((i:ℝ)+(t:ℝ))≤weights.length:=by
   have hi:((i:ℝ)+1)≤weights.length:=by exact_mod_cast i.isLt
   linarith [t.property.2]
  have adL :
    ((i:ℝ)+(t:ℝ))=weights.length:=le_antisymm hle (le_of_not_gt qz)
  have as2 :
    ((weights.take i).sum:ℝ) +
      weights.get i*(t:ℝ)=weights.sum:=by rw [←aag weights i t,adL,ah4]
  have gj :
    Circle.exp
      (2*Real.pi / weights.length*(weights.length:ℝ)) =
     Circle.exp 0:=by
   apply aes.mpr;refine ⟨1,?_⟩;have rb:(weights.length:ℝ)≠0:=by exact_mod_cast (aeA fu).ne'
   field_simp [rb];all_goals ring
  have pM :
    Circle.exp
      (2*Real.pi / weights.sum*(weights.sum:ℝ)) =
     Circle.exp 0:=by
   apply aes.mpr;refine ⟨1,?_⟩;have hsum:(weights.sum:ℝ)≠0:=by exact_mod_cast (avm weights h fu).ne'
   field_simp [hsum];all_goals ring
  have hzero :
    fX weights h fu (Circle.exp 0) =
     Circle.exp 0:=by
   simpa only [mul_zero,afr] using
    nR weights h fu 0
     ⟨le_rfl,by
      exact_mod_cast aeA fu⟩
  rw [adL,as2,gj,pM,hzero]
end dm
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
namespace aa
open av
namespace P1
def aZ {n:ℕ} (a:Fin n) (d:aj (Fin n)):ℕ:=if aB d=a then 2 else 1
def cR (P:aa) (a:P.Edge) (f:P.Face) :List ℕ:=(P.boundary f).map (aZ a)
@[simp]
lemma eX (P:aa) (a:P.Edge) (f:P.Face) :
  (cR P a f).length=(P.boundary f).length:=by simp [cR]
lemma qA (P:aa) (a:P.Edge) (f:P.Face) :
  dm.Positive (cR P a f):=by intro w hw;obtain ⟨d,-,rfl⟩:=af4.1 hw;unfold aZ; split<;>omega
lemma zf (P:aa) (a:P.Edge) (f:P.Face) (ah:P.ag) :
  cR P a f≠[]:=by simpa [cR] using ah.2.1 f
@[simp]
lemma kq {n:ℕ} (a:Fin n) (d:aj (Fin n)) :
  (cJ a d).length=aZ a d:=by rcases d with e | e<;>by_cases h:e=a<;>simp [cJ,aZ,aB,h]
lemma qW {n : ℕ} (a : Fin n) (word : List (aj (Fin n))) :
  (cK a word).length=(word.map (aZ a)).sum := by induction word <;> simp [cK, *]
lemma sy (P:aa) (a:P.Edge) (f:P.Face) :(cK a (P.boundary f)).length=(cR P a f).sum:=qW a _
lemma oy (P:aa) (a:P.Edge) (f:P.Face) :(cR P a f).sum = ((expand P a).boundary (aC P a f)).length:=(sy P a f).symm.trans (congrArg List.length (iB P a f).symm)
def lR
  (P:aa) (a:P.Edge) (f:P.Face)
  (i:Fin (P.boundary f).length) :
  Fin ((expand P a).boundary (aC P a f)).length:=
 ⟨((cR P a f).take i).sum,by
  rw [←oy P a f]
  exact dm.ahk
   (qA P a f) (Fin.cast (eX P a f).symm i)⟩
@[simp]
lemma uK (P:aa) (a:P.Edge) (f:P.Face) (i:Fin (P.boundary f).length) :(lR P a f i).val = ((cR P a f).take i).sum:=rfl
@[simp]
lemma iN {n:ℕ} (a:Fin n) (d:aj (Fin n)) :
  aZ a d=2↔aB d=a:=by simp [aZ]
@[simp]
lemma vF {n:ℕ} (a:Fin n) (d:aj (Fin n)) :
  aZ a d=1↔aB d≠a:=by simp [aZ]
lemma t3 {n:ℕ} (a:Fin n) (word:List (aj (Fin n))) (i:Fin word.length) (k:ℕ) (hk:k < (cJ a (word.get i)).length) :(cK a word)[((word.map (aZ a)).take i).sum+k]? =
   (cJ a (word.get i))[k]?:=by
 induction word with
 | nil=>exact i.elim0
 | cons d word ih=>
  cases i using Fin.cases with
  | zero=>simpa using List.getElem?_append_left hk
  | succ j=>simpa [List.getElem?_append_right,Nat.add_assoc] using ih j hk
lemma nY {weights:List ℕ} (i:Fin weights.length) :
  (weights.take i).sum+weights.get i≤weights.sum:=by rw [af2,←List.sum_take_succ _ _ i.2,←avB weights (i+1)];omega
lemma aeV {weights:List ℕ} (i:Fin weights.length) (amc:weights.get i=2) :
  (weights.take i).sum+1 < weights.sum:=by have:=nY i; omega
abbrev ai0 (weights:List ℕ):=Σ i:Fin weights.length,Fin (weights.get i)
def zS {weights:List ℕ} (p:ai0 weights):ℕ:=(weights.take p.1).sum+p.2
@[simp] theorem abM (weights:List ℕ) :
  Function.Injective (@zS weights):=by
 induction weights with
 | nil=>exact fun p=>p.1.elim0
 | cons w weights ih=>
  rintro ⟨i,k⟩ ⟨j,l⟩ h;have hk:=k.2; have hl:=l.2;cases i using Fin.cases<;>cases j using Fin.cases<;>simp [zS] at h hk hl
  ·cases af6 h; rfl
  ·omega
  ·omega
  ·rename_i i j; obtain ⟨rfl,h⟩:=Sigma.mk.inj_iff.1 (@ih ⟨i,k⟩ ⟨j,l⟩ (by simp [zS]; omega)); cases h; rfl
lemma jA (P:aa) (a:P.Edge) (f:P.Face) (i:Fin (P.boundary f).length) :(cR P a f).get (Fin.cast (eX P a f).symm i) =
   aZ a ((P.boundary f).get i):=by simp [cR];rfl
def nI (P:aa) (a:P.Edge) (f:P.Face) (i:Fin (P.boundary f).length) (k:Fin (aZ a ((P.boundary f).get i))) :Fin ((expand P a).boundary (aC P a f)).length:=⟨((cR P a f).take i).sum+k,by have:=nY (i.cast (eX P a f).symm); rw [jA,oy,aoO] at this; omega⟩
@[simp]
lemma abN (P:aa) (a:P.Edge) (f:P.Face) (i:Fin (P.boundary f).length) (k:Fin (aZ a ((P.boundary f).get i))) :(nI P a f i k).val = ((cR P a f).take i).sum+k:=rfl
abbrev cd (P:aa) (a:P.Edge):=Σ o:P.an,Fin (aZ a o.bg)
def bl (P:aa) (a:P.Edge) (p:cd P a) :(expand P a).an:=⟨aC P a p.1.1,nI P a p.1.1 p.1.2 p.2⟩
lemma kF (P:aa) (a:P.Edge) :
  Function.Injective (bl P a):=by
 rintro ⟨⟨f,i⟩,k⟩ ⟨⟨g,j⟩,l⟩ h;obtain rfl:f=g:=(aC P a).injective (congrArg Sigma.fst h);have h1:=congrArg (fun o=>o.2.val) h
 obtain rfl:i=j:=af6 (congrArg (fun p=>p.1.val) (abM _ (a₁:=⟨i.cast (by simp),k.cast (jA P a f i).symm⟩) (a₂:=⟨j.cast (by simp),l.cast (jA P a f j).symm⟩) h1))
 obtain rfl:k=l:=af6 (Nat.add_left_cancel h1);rfl
lemma fG (P:aa) (a:P.Edge) (p:cd P a) :(bl P a p).bg = (cJ a p.1.bg).get
    (Fin.cast (kq a p.1.bg).symm p.2):=by rcases p with ⟨⟨f,i⟩,k⟩;simp only [bl,an.vz];rw [arN (iB P a f)];exact Option.some.inj ((amV _).symm.trans ((t3 a _ i _ (by simpa using k.2)).trans (amV _)))
lemma t4 (P:aa) (a e:P.Edge) :(expand P a).bu e.castSucc ↔
   P.bu e:=by unfold bu;rw [←nr P a e]
lemma ta (P:aa) (a:P.Edge) :(expand P a).bu (aT P.cm) ↔
   P.bu a:=by unfold bu;rw [←mZ P a]
def e9 {n:ℕ} (a:Fin n) (d:aj (Fin n)) (k:Fin (aZ a d)):Fin (n+1):=
 aB
  ((cJ a d).get (Fin.cast (kq a d).symm k))
lemma mD (P:aa) (a:P.Edge) (d:P.Dart) (k:Fin (aZ a d)) :(expand P a).bu (e9 a d k) ↔
   P.bu (aB d):=by obtain ⟨_ | _ | k,hk⟩:=k<;>rcases d with e | e<;>by_cases he:e=a<;>simp [aZ,aB,he] at hk<;>simp only [e9,af2,aoO]<;>simp [cJ,aB,he,gr,t4,ta]
lemma gV (P:aa) (a:P.Edge) (p:cd P a) (h:¬P.bu p.1.edge) :
  ¬(expand P a).bu (bl P a p).edge:=by rw [an.edge,fG];exact (mD P a p.1.bg p.2).not.mpr h
def mO {n:ℕ} (a:Fin n) (d:aj (Fin n)) :
  Fin (aZ a d):=
 ⟨0,by
  unfold aZ;split<;>omega⟩
def zg {n:ℕ} (a:Fin n) (d:aj (Fin n))
  (gG:aB d=a) :
  Fin (aZ a d):=
 ⟨1,by
  rw [(iN a d).2 gG];omega⟩
@[simp]
lemma ahl {n:ℕ} (a:Fin n) (d:aj (Fin n)) :
  aZ a d.flip=aZ a d:=by cases d<;>simp [aZ,aB,aj.flip]<;>rfl
def fQ {n:ℕ} (a:Fin n) (d:aj (Fin n)) (k:Fin (aZ a d)):aj (Fin (n+1)):=
 (cJ a d).get
  (Fin.cast (kq a d).symm k)
def oa {n:ℕ} (a:Fin n) (d:aj (Fin n)) (k:Fin (aZ a d)):Fin (aZ a d.flip):=Fin.cast (ahl a d).symm k.rev
lemma t5 {n:ℕ} (a:Fin n) (d:aj (Fin n)) (k:Fin (aZ a d)) :fQ a d.flip (oa a d k) =
   (fQ a d k).flip:=by obtain ⟨_ | _ | k,hk⟩:=k<;>rcases d with e | e<;>by_cases he:e=a<;>simp [aZ,aB,he] at hk<;>simp only [fQ,oa,af2,aoO,Fin.val_rev]<;>simp [cJ,aZ,aB,he,aj.flip]
lemma ao.ic {P:aa} (pairing:P.ao) :
  pairing.target.edge=pairing.source.edge:=by have h:=pairing.compatible;cases hd:pairing.direction<;>simp only [hd] at h<;>simp [an.edge,h,wd]
lemma acE (P:aa) (a:P.Edge) (p:cd P a) :(bl P a p).bg = fQ a p.1.bg p.2:=fG P a p
def nx {P:aa} (a:P.Edge) (pairing:P.ao) (ba:pairing.target.bg=pairing.source.bg) (k:Fin (aZ a pairing.source.bg)) :Fin (aZ a pairing.target.bg):=Fin.cast (congrArg (aZ a) ba.symm) k
def gv {P:aa} (a:P.Edge) (pairing:P.ao) (ba:pairing.target.bg=pairing.source.bg.flip) (k:Fin (aZ a pairing.source.bg)) :Fin (aZ a pairing.target.bg):=
 Fin.cast (congrArg (aZ a) ba.symm)
  (oa a pairing.source.bg k)
lemma abO {n:ℕ} (a:Fin n) {d₁ d₂:aj (Fin n)} (h:d₂=d₁) (k:Fin (aZ a d₁)) :fQ a d₂ (Fin.cast (congrArg (aZ a) h.symm) k) =
   fQ a d₁ k:=by subst d₂;rfl
lemma aax {n:ℕ} (a:Fin n) {d₁ d₂:aj (Fin n)} (h:d₂=d₁.flip) (k:Fin (aZ a d₁)) :fQ a d₂ (Fin.cast (congrArg (aZ a) h.symm) (oa a d₁ k)) =
   (fQ a d₁ k).flip:=by subst h; exact t5 a d₁ k
lemma vj {P:aa} (a:P.Edge) (pairing:P.ao) (ba:pairing.target.bg=pairing.source.bg) (k:Fin (aZ a pairing.source.bg)) :fQ a pairing.target.bg (nx a pairing ba k) = fQ a pairing.source.bg k:=abO a ba k
lemma sA {P:aa} (a:P.Edge) (pairing:P.ao) (ba:pairing.target.bg=pairing.source.bg.flip) (k:Fin (aZ a pairing.source.bg)) :fQ a pairing.target.bg (gv a pairing ba k) = (fQ a pairing.source.bg k).flip:=aax a ba k
def iu (P:aa) (a:P.Edge) (pairing:P.ao) (ba:pairing.target.bg=pairing.source.bg) (k:Fin (aZ a pairing.source.bg)) :
  (expand P a).ao where
 source:=bl P a ⟨pairing.source,k⟩
 target:=
  bl P a
   ⟨pairing.target,nx a pairing ba k⟩
 bB h:=pairing.bB (congrArg Sigma.fst (kF P a h))
 bL:=gV P a _ pairing.bL
 ca:=gV P a _ pairing.ca
 direction:=.same
 compatible:=by rw [fG,fG]; exact vj a pairing ba k
def gg (P:aa) (a:P.Edge) (pairing:P.ao) (ba:pairing.target.bg=pairing.source.bg.flip) (k:Fin (aZ a pairing.source.bg)) :
  (expand P a).ao where
 source:=bl P a ⟨pairing.source,k⟩
 target:=
  bl P a
   ⟨pairing.target,gv a pairing ba k⟩
 bB h:=pairing.bB (congrArg Sigma.fst (kF P a h))
 bL:=gV P a _ pairing.bL
 ca:=gV P a _ pairing.ca
 direction:=.opposite
 compatible:=by rw [fG,fG]; exact sA a pairing ba k
def ri (P:aa) (a:P.Edge) (f:P.Face) (i:Fin (P.boundary f).length) (gG:aB ((P.boundary f).get i)=a) :Fin ((expand P a).boundary (aC P a f)).length:=⟨((cR P a f).take i).sum+1,by have:=nY (i.cast (eX P a f).symm); rw [jA,oy,aoO,(iN a _).2 gG] at this; omega⟩
@[simp]
lemma abP (P:aa) (a:P.Edge) (f:P.Face) (i:Fin (P.boundary f).length) (gG:aB ((P.boundary f).get i)=a) :(ri P a f i gG).val = ((cR P a f).take i).sum+1:=rfl
def qB (P:aa) (a:P.Edge) (ah:P.ag) (f:P.Face) :Circle≃ₜCircle:=
 dm.fX
  (cR P a f) (qA P a f)
  (zf P a f ah)
def dk (P:aa) (a:P.Edge) (ah:P.ag) (f:P.Face) :af (P.boundary f).length ≃ₜ af ((expand P a).boundary (aC P a f)).length:=af.gz (qB P a ah f)
def aQ (P:aa) (a:P.Edge) (ah:P.ag) :P.aF≃ₜ(expand P a).aF:=
 (atI (aC P a).bijective
   (fun f=>(dk P a ah f).isHomeomorph)).homeomorph
  (Sigma.map (aC P a) fun f=>dk P a ah f)
@[simp]
lemma tD (P:aa) (a:P.Edge) (ah:P.ag) (x:P.aF) :(aQ P a ah x).1=aC P a x.1:=rfl
@[simp]
lemma abQ (P:aa) (a:P.Edge) (ah:P.ag) (f:P.Face) (z:Circle) :dk P a ah f (af.bo (P.boundary f).length z) = af.bo ((expand P a).boundary (aC P a f)).length (qB P a ah f z):=af.gC _ _
lemma jF (P:aa) (a:P.Edge) (ah:P.ag) (f:P.Face) (i:Fin (P.boundary f).length) (t:unitInterval) :dk P a ah f (af.side i t) = af.bo ((expand P a).boundary (aC P a f)).length (Circle.exp (2*Real.pi / ((expand P a).boundary (aC P a f)).length * (((cR P a f).take i).sum + (cR P a f).get (Fin.cast (eX P a f).symm i) *
        (t:ℝ)))):=by change dk P a ah f (af.bo _ (Circle.exp (af.aP i t)))=_;rw [abQ,af.aP,mul_div_right_comm];congr 1;simpa only [qB,eX,oy,aoO] using dm.f8 (cR P a f) (qA P a f) (zf P a f ah) (Fin.cast (eX P a f).symm i) t
lemma tb (P:aa) (a:P.Edge) (ah:P.ag) (f:P.Face) (i:Fin (P.boundary f).length) (hnot:aB ((P.boundary f).get i)≠a) (t:unitInterval) :dk P a ah f (af.side i t) =
   af.side (lR P a f i) t:=by
 rw [jF];apply af.ext
 change
  (Circle.exp (2*Real.pi / ((expand P a).boundary (aC P a f)).length * (((cR P a f).take i).sum + (cR P a f).get (Fin.cast (eX P a f).symm i) * (t:ℝ))):ℂ) =
   (Circle.exp (af.aP (lR P a f i) t):ℂ)
 rw [jA,(vF a _).2 hnot];unfold af.aP;rw [uK];push_cast;ring
def g6 (t:unitInterval) (h:(t:ℝ)≤1 / 2) :unitInterval:=⟨2*(t:ℝ),mul_nonneg (by norm_num) t.property.1,by linarith⟩
def gH (t:unitInterval) (h:1 / 2≤(t:ℝ)) :unitInterval:=⟨2*(t:ℝ) - 1,by linarith,by linarith [t.property.2]⟩
@[simp]
lemma acF (t:unitInterval) (h:(t:ℝ)≤1 / 2) :(g6 t h:ℝ)=2*(t:ℝ):=rfl
@[simp]
lemma abR (t:unitInterval) (h:1 / 2≤(t:ℝ)) :(gH t h:ℝ)=2*(t:ℝ) - 1:=rfl
lemma xw (P:aa) (a:P.Edge) (ah:P.ag) (f:P.Face) (i:Fin (P.boundary f).length) (gG:aB ((P.boundary f).get i)=a) (t:unitInterval) (ht:(t:ℝ)≤1 / 2) :dk P a ah f (af.side i t) = af.side (lR P a f i)
    (g6 t ht):=by
 rw [jF];apply af.ext
 change
  (Circle.exp (2*Real.pi / ((expand P a).boundary (aC P a f)).length * (((cR P a f).take i).sum + (cR P a f).get (Fin.cast (eX P a f).symm i) * (t:ℝ))):ℂ) =
   (Circle.exp (af.aP (lR P a f i) (g6 t ht)):ℂ)
 rw [jA,(iN a _).2 gG];unfold af.aP;rw [uK,acF];push_cast;ring
lemma wQ (P:aa) (a:P.Edge) (ah:P.ag) (f:P.Face) (i:Fin (P.boundary f).length) (gG:aB ((P.boundary f).get i)=a) (t:unitInterval) (ht:1 / 2≤(t:ℝ)) :dk P a ah f (af.side i t) = af.side (ri P a f i gG)
    (gH t ht):=by
 rw [jF];apply af.ext
 change
  (Circle.exp (2*Real.pi / ((expand P a).boundary (aC P a f)).length * (((cR P a f).take i).sum + (cR P a f).get (Fin.cast (eX P a f).symm i) * (t:ℝ))):ℂ) =
   (Circle.exp (af.aP (ri P a f i gG) (gH t ht)):ℂ)
 rw [jA,(iN a _).2 gG];unfold af.aP;rw [abP,abR];push_cast;ring
lemma eP (P:aa) (a:P.Edge) (ah:P.ag) (o:P.an) (hnot:o.edge≠a) (t:unitInterval) :aQ P a ah ((P.aX o).point t) = ((expand P a).aX (bl P a ⟨o,mO a o.bg⟩)).point t:=congrArg (Sigma.mk _) (tb P a ah _ _ hnot t)
lemma f4 (P:aa) (a:P.Edge) (ah:P.ag) (o:P.an) (gG:o.edge=a) (t:unitInterval) (ht:(t:ℝ)≤1 / 2) :aQ P a ah ((P.aX o).point t) = ((expand P a).aX (bl P a ⟨o,mO a o.bg⟩)).point (g6 t ht):=congrArg (Sigma.mk _) (xw P a ah _ _ gG t ht)
lemma fR (P:aa) (a:P.Edge) (ah:P.ag) (o:P.an) (gG:o.edge=a) (t:unitInterval) (ht:1 / 2≤(t:ℝ)) :aQ P a ah ((P.aX o).point t) = ((expand P a).aX (bl P a ⟨o,zg a o.bg gG⟩)).point (gH t ht):=congrArg (Sigma.mk _) (wQ P a ah _ _ gG t ht)
@[simp]
lemma amd {P:aa} (a:P.Edge) (pairing:P.ao) (ba:pairing.target.bg=pairing.source.bg) (k:Fin (aZ a pairing.source.bg)) :(nx a pairing ba k).val=k.val:=rfl
@[simp]
lemma aj9 {P:aa} (a:P.Edge) (pairing:P.ao) (ba:pairing.target.bg=pairing.source.bg.flip) (k:Fin (aZ a pairing.source.bg)) :(gv a pairing ba k).val =
   aZ a pairing.source.bg - (k.val+1):=by rfl
lemma abS (t:unitInterval) (ht:(t:ℝ)≤1 / 2) :unitInterval.symm (g6 t ht) =
   gH (unitInterval.symm t) (by
    change 1 / 2≤1 - (t:ℝ);linarith):=by ext; simp [g6,gH]; ring
lemma abi (t:unitInterval) (ht:1 / 2≤(t:ℝ)) :unitInterval.symm (gH t ht) =
   g6 (unitInterval.symm t) (by
    change 1 - (t:ℝ)≤1 / 2;linarith):=by ext; simp [g6,gH]; ring
lemma zh (P:aa) (a:P.Edge) (aq:(expand P a).ag) (pairing:P.ao) (ba:pairing.target.bg=pairing.source.bg) (k:Fin (aZ a pairing.source.bg)) (u:unitInterval) :(expand P a).a6 aq (((expand P a).aX (bl P a ⟨pairing.source,k⟩)).point u) (((expand P a).aX (bl P a ⟨pairing.target,nx a pairing ba k⟩)).point u):=aO.i7 _ (cV aq (iu P a pairing ba k)) u
lemma vS (P:aa) (a:P.Edge) (aq:(expand P a).ag) (pairing:P.ao) (ba:pairing.target.bg=pairing.source.bg.flip) (k:Fin (aZ a pairing.source.bg)) (u:unitInterval) :(expand P a).a6 aq (((expand P a).aX (bl P a ⟨pairing.source,k⟩)).point u) (((expand P a).aX (bl P a ⟨pairing.target,gv a pairing ba k⟩)).point (unitInterval.symm u)):=aO.i7 _ (cV aq (gg P a pairing ba k)) u
lemma f7 (P:aa) (a:P.Edge) (ah:P.ag) (pairing:P.ao) (t:unitInterval) :(expand P a).a6 (en P a ah) (aQ P a ah (pairing.aw.source.point t)) (aQ P a ah (pairing.aw.target.point
     (pairing.aw.parameter t))):=by have he:=ao.ic pairing;have hc:=pairing.compatible;simp only [aO.bY.parameter,ao.aw];cases hd:pairing.direction<;>simp only [hd] at hc<;>simp only [aO.cF.vy,aO.cF.fA]<;>by_cases hs:pairing.source.edge=a<;>[by_cases ht:(t:ℝ)≤1 / 2; skip; by_cases ht:(t:ℝ)≤1 / 2; skip]<;>[rw [f4 _ _ _ _ hs t ht,f4 _ _ _ _ (he.trans hs) t ht]; rw [fR _ _ _ _ hs t (by linarith),fR _ _ _ _ (he.trans hs) t (by linarith)]; rw [eP _ _ _ _ hs t,eP _ _ _ _ (he▸hs) t]; rw [f4 _ _ _ _ hs t ht,fR _ _ _ _ (he.trans hs) _ (by simp; linarith),←abS t ht,show zg a _ (he.trans hs)=gv a pairing hc (mO a _) from af6 (by simp [(iN a _).2 hs,mO,zg])]; rw [fR _ _ _ _ hs t (by linarith),f4 _ _ _ _ (he.trans hs) _ (by simp; linarith),←abi t (by linarith),show mO a _=gv a pairing hc (zg a _ hs) from af6 (by simp [(iN a _).2 hs,mO,zg])]; rw [eP _ _ _ _ hs t,eP _ _ _ _ (he▸hs),show mO a _=gv a pairing hc (mO a _) from af6 (by simp [(vF a _).2 hs,mO])]]<;>first | exact vS P a _ pairing hc .. | exact zh P a _ pairing hc ..
lemma zi (P:aa) (a:P.Edge) :Fintype.card (cd P a) =
   Fintype.card (expand P a).an:=by
 simp only [cd,an,Fintype.card_sigma,atB];rw [Fintype.sum_sigma];refine (ajN rfl fun f _=>?_).trans (ao0 (aC P a) _ _ (oy P a))
 rw [←att]; congr 1; ext i; simp [cR]
def tF (P:aa) (a:P.Edge) :cd P a ≃ (expand P a).an:=
 Equiv.ofBijective (bl P a)
  ((ait _).mpr ⟨kF P a,zi P a⟩)
@[simp]
lemma ahG (P:aa) (a:P.Edge) (p:cd P a) :tF P a p=bl P a p:=rfl
def jc {n:ℕ} (a:Fin n):Fin (n+1)→Fin n:=Fin.lastCases a id
@[simp]
lemma ahH {n:ℕ} (a e:Fin n) :
  jc a e.castSucc=e:=by simp [jc]
@[simp]
lemma ahm {n:ℕ} (a:Fin n) :
  jc a (aT n)=a:=by simp [jc,aT]
lemma sB {n:ℕ} (a:Fin n) (d:aj (Fin n)) (k:Fin (aZ a d)) :
  jc a (e9 a d k)=aB d:=by obtain ⟨_ | _ | k,hk⟩:=k<;>rcases d with e | e<;>by_cases he:e=a<;>simp [aZ,aB,he] at hk<;>simp only [e9,af2,aoO]<;>simp [cJ,aB,he,gr]
lemma tc {n:ℕ} (a:Fin n) {d e:aj (Fin n)} {k:Fin (aZ a d)} {l:Fin (aZ a e)} (h:e9 a d k=e9 a e l) :
  aB d=aB e:=by simpa only [sB] using congrArg (jc a) h
lemma vk {n:ℕ} (a:Fin n) (d:aj (Fin n)) :
  Function.Injective (e9 a d):=by intro k l h;obtain ⟨_ | _ | k,hk⟩:=k<;>obtain ⟨_ | _ | l,hl⟩:=l<;>rcases d with e | e<;>by_cases he:e=a<;>simp [aZ,aB,he] at hk hl<;>simp only [e9,af2,aoO] at h ⊢<;>simp [cJ,aB,he,du,(du a).symm] at h ⊢
lemma mP (P:aa) (a:P.Edge) (p:cd P a) :(bl P a p).edge =
   e9 a p.1.bg p.2:=by rw [an.edge,fG];rfl
lemma nf (P:aa) (a:P.Edge) (p q:cd P a) (auM:p.1=q.1) (fB :e9 a p.1.bg p.2 = e9 a q.1.bg q.2) :
  p=q:=by rcases p with ⟨o,k⟩; rcases q with ⟨o',l⟩; cases auM; cases vk a o.bg fB; rfl
lemma td (P:aa) (a:P.Edge) {o o':P.an} (h:o=o') (k:Fin (aZ a o'.bg)) :
  (⟨o,h.symm▸k⟩:cd P a)=⟨o',k⟩:=by cases h;rfl
lemma ao.ny {P:aa} (p q:P.ao) (gj:p.source=q.source) (pM:p.target=q.target) :
  p.direction=q.direction:=by have h1:=p.compatible; have h2:=q.compatible;rw [gj,pM] at h1;cases hp:p.direction<;>cases hq:q.direction<;>simp only [hp,hq] at h1 h2<;>first | rfl | (rw [h1] at h2; cases h:q.source.bg<;>simp [h,aj.flip] at h2)
lemma ao.nA {P:aa} (p q:P.ao) (gj:p.source=q.source) (pM:p.target=q.target) (f3:p.direction=q.direction) :
  p=q:=by cases p;cases q;simp_all
lemma aay (P:aa) (a:P.Edge) (ah:P.ag) (q:(expand P a).ao) :(∃ (r:P.ao) (_hdirection:r.direction=.same) (ba:r.target.bg=r.source.bg) (k:Fin (aZ a r.source.bg)),q=iu P a r ba k) ∨ (∃ (r:P.ao) (_hdirection:r.direction=.opposite) (ba:r.target.bg=r.source.bg.flip) (k:Fin (aZ a r.source.bg)),
    q=gg P a r ba k):=by
 let e:=tF P a
 let ps:cd P a:=e.symm q.source
 let pt:cd P a:=e.symm q.target
 have hps:bl P a ps=q.source:=
  e.apply_symm_apply q.source
 have yQ:bl P a pt=q.target:=
  e.apply_symm_apply q.target
 have aka:q.target.edge=q.source.edge:=
  ao.ic q
 have akb :
   e9 a ps.1.bg ps.2 =
    e9 a pt.1.bg pt.2:=by
  have alf:=aka
  rw [←yQ,←hps,mP,mP] at alf
  exact alf.symm
 have aoi:ps.1.edge=pt.1.edge:=
  tc a akb
 have arU:ps.1≠pt.1:=by
  intro heq
  have auN:=
   nf
    P a ps pt heq akb
  apply q.bB
  calc
   q.source=bl P a ps:=hps.symm
   _=bl P a pt:=
    congrArg (bl P a) auN
   _=q.target:=yQ
 have acj:¬P.bu ps.1.edge:=by
  intro hb
  apply q.bL
  rw [←hps,mP]
  exact
   (mD P a ps.1.bg ps.2).2 hb
 obtain ⟨r,abj⟩:=
  ah.pB ps.1 acj
 obtain ⟨au8,_hpartner,alg⟩:=
  ah.gK ps.1 acj
 have akT :
   ps.1≠r.target∧r.target.edge=ps.1.edge:=by
  constructor
  ·intro heq
   apply r.bB
   rw [abj,heq]
  ·rw [←abj]
   exact ao.ic r
 have akU :
   ps.1≠pt.1∧pt.1.edge=ps.1.edge:=
  ⟨arU,aoi.symm⟩
 have auO:r.target=pt.1:=
  (alg r.target akT).trans
   (alg pt.1 akU).symm
 let k:Fin (aZ a r.source.bg):=
  abj.symm▸ps.2
 have aix :
   (⟨r.source,k⟩:cd P a)=ps:=by
  change
   (⟨r.source,abj.symm▸ps.2⟩ :cd P a)=ps
  exact (td P a abj ps.2).trans
   (Sigma.eta ps)
 let aq:=en P a ah
 cases f3:r.direction with
 | same=>
   have ba:r.target.bg=r.source.bg:=by
    simpa only [f3] using r.compatible
   let er:=iu P a r ba k
   have oz:er.source=q.source:=by
    change
     bl P a ⟨r.source,k⟩=q.source
    rw [aix,hps]
   obtain ⟨aoj,_hqpartner,abk⟩:=
    aq.gK q.source q.bL
   have abl :
     q.source≠er.target∧er.target.edge=q.source.edge:=by
    constructor
    ·intro heq
     apply er.bB
     exact oz.trans heq
    ·calc
      er.target.edge=er.source.edge:=
       ao.ic er
      _=q.source.edge:=
       congrArg an.edge oz
   have acG :
     q.source≠q.target∧q.target.edge=q.source.edge:=
    ⟨q.bB,aka⟩
   have zj:er.target=q.target:=
    (abk er.target abl).trans
     (abk q.target acG).symm
   have abm:q.direction=er.direction:=
    ao.ny q er
     oz.symm zj.symm
   exact Or.inl
    ⟨r,f3,ba,k,ao.nA q er oz.symm zj.symm abm⟩
 | opposite=>
   have ba:r.target.bg=r.source.bg.flip:=by
    simpa only [f3] using r.compatible
   let er:=gg P a r ba k
   have oz:er.source=q.source:=by
    change
     bl P a ⟨r.source,k⟩=q.source
    rw [aix,hps]
   obtain ⟨aoj,_hqpartner,abk⟩:=
    aq.gK q.source q.bL
   have abl :
     q.source≠er.target∧er.target.edge=q.source.edge:=by
    constructor
    ·intro heq
     apply er.bB
     exact oz.trans heq
    ·calc
      er.target.edge=er.source.edge:=
       ao.ic er
      _=q.source.edge:=
       congrArg an.edge oz
   have acG :
     q.source≠q.target∧q.target.edge=q.source.edge:=
    ⟨q.bB,aka⟩
   have zj:er.target=q.target:=
    (abk er.target abl).trans
     (abk q.target acG).symm
   have abm:q.direction=er.direction:=
    ao.ny q er
     oz.symm zj.symm
   exact Or.inr
    ⟨r,f3,ba,k,ao.nA q er oz.symm zj.symm abm⟩
lemma yp {n:ℕ} (a:Fin n) (d:aj (Fin n)) :
  0 < aZ a d:=by unfold aZ;split<;>omega
def dz {n:ℕ} (a:Fin n) (d:aj (Fin n)) (k:Fin (aZ a d)) (u:unitInterval):unitInterval:=
 ⟨((k:ℝ)+(u:ℝ)) / aZ a d,
  div_nonneg (by simp [u.2.1,add_nonneg]) (by simp),by rw [div_le_one (by exact_mod_cast yp a d)]; linarith [u.2.2,(by exact_mod_cast k.isLt:(k:ℝ)+1≤aZ a d)]⟩
@[simp]
lemma ado {n:ℕ} (a:Fin n) (d:aj (Fin n)) (k:Fin (aZ a d)) (u:unitInterval) :(dz a d k u:ℝ) = ((k:ℝ)+(u:ℝ)) / aZ a d:=rfl
lemma yq (P:aa) (a:P.Edge) (ah:P.ag) (f:P.Face) (i:Fin (P.boundary f).length) (k:Fin (aZ a ((P.boundary f).get i))) (u:unitInterval) :dk P a ah f (af.side i (dz a ((P.boundary f).get i) k u)) =
   af.side (nI P a f i k) u:=by
 rw [jF]
 change
  af.bo
    ((expand P a).boundary (aC P a f)).length
    (Circle.exp (2*Real.pi / ((expand P a).boundary (aC P a f)).length * (((cR P a f).take i).sum + (cR P a f).get (Fin.cast (eX P a f).symm i) * (dz a ((P.boundary f).get i) k u:ℝ)))) =
   af.bo
    ((expand P a).boundary (aC P a f)).length
    (Circle.exp (af.aP (nI P a f i k) u))
 apply congrArg
  (af.bo ((expand P a).boundary (aC P a f)).length)
 apply congrArg Circle.exp;rw [jA];unfold af.aP;rw [abN,ado];have hw:(aZ a ((P.boundary f).get i):ℝ)≠0:=by exact_mod_cast (yp a ((P.boundary f).get i)).ne'
 push_cast;field_simp [hw];ring
lemma rS (P:aa) (a:P.Edge) (ah:P.ag) (p:cd P a) (u:unitInterval) :aQ P a ah ((P.aX p.1).point (dz a p.1.bg p.2 u)) = ((expand P a).aX (bl P a p)).point u:=congrArg (Sigma.mk _) (yq P a ah _ _ _ u)
lemma kW (P:aa) (a:P.Edge) (ah:P.ag) (p:cd P a) (u:unitInterval) :(aQ P a ah).symm (((expand P a).aX (bl P a p)).point u) = (P.aX p.1).point
    (dz a p.1.bg p.2 u):=by rw [avQ,rS]
lemma rI {n:ℕ} (a:Fin n) {d₁ d₂:aj (Fin n)} (h:d₂=d₁) (k:Fin (aZ a d₁)) (u:unitInterval) :dz a d₂ (Fin.cast (congrArg (aZ a) h.symm) k) u =
   dz a d₁ k u:=by subst d₂;rfl
lemma wR {n:ℕ} (a:Fin n) (d:aj (Fin n)) (k:Fin (aZ a d)) (u:unitInterval) :dz a d.flip (oa a d k) (unitInterval.symm u) =
   unitInterval.symm (dz a d k u):=by ext;simp [oa,Nat.cast_sub k.isLt];field_simp [(yp a d).ne'];ring
lemma t6 {P:aa} (a:P.Edge) (pairing:P.ao) (ba:pairing.target.bg=pairing.source.bg) (k:Fin (aZ a pairing.source.bg)) (u:unitInterval) :dz a pairing.target.bg (nx a pairing ba k) u = dz a pairing.source.bg k u:=rI a ba k u
lemma rj {P:aa} (a:P.Edge) (pairing:P.ao) (ba:pairing.target.bg=pairing.source.bg.flip) (k:Fin (aZ a pairing.source.bg)) (u:unitInterval) :dz a pairing.target.bg (gv a pairing ba k) (unitInterval.symm u) = unitInterval.symm (dz a pairing.source.bg k u):=(rI a ba _ _).trans (wR a _ k u)
lemma lk (P:aa) (a:P.Edge) (ah:P.ag) (pairing:P.ao) (f3:pairing.direction=.same) (ba:pairing.target.bg=pairing.source.bg) (k:Fin (aZ a pairing.source.bg)) (u:unitInterval) :P.a6 ah ((aQ P a ah).symm ((iu P a pairing ba k).aw.source.point u)) ((aQ P a ah).symm ((iu P a pairing ba k).aw.target.point
     ((iu P a pairing ba k).aw.parameter u))):=by simpa [ao.aw,aO.bY.parameter,iu,kW,t6,f3] using aO.i7 pairing.aw (cV ah pairing) (dz a pairing.source.bg k u)
lemma kG (P:aa) (a:P.Edge) (ah:P.ag) (pairing:P.ao) (f3:pairing.direction=.opposite) (ba:pairing.target.bg=pairing.source.bg.flip) (k:Fin (aZ a pairing.source.bg)) (u:unitInterval) :P.a6 ah ((aQ P a ah).symm ((gg P a pairing ba k).aw.source.point u)) ((aQ P a ah).symm ((gg P a pairing ba k).aw.target.point
     ((gg P a pairing ba k).aw.parameter u))):=by simpa [ao.aw,aO.bY.parameter,gg,kW,rj,f3,aO.cF.fA] using aO.i7 pairing.aw (cV ah pairing) (dz a pairing.source.bg k u)
lemma eW (P:aa) (a:P.Edge) (ah:P.ag) (pairing:(expand P a).ao) (t:unitInterval) :P.a6 ah ((aQ P a ah).symm (pairing.aw.source.point t)) ((aQ P a ah).symm (pairing.aw.target.point
     (pairing.aw.parameter t))):=by rcases aay P a ah pairing with ⟨r,h,hc,k,rfl⟩ | ⟨r,h,hc,k,rfl⟩;exacts [lk P a ah r h hc k t,kG P a ah r h hc k t]
lemma kb (P:aa) (a:P.Edge) (ah:P.ag) {x y:P.aF} (cb:P.a6 ah x y) :(expand P a).a6 (en P a ah)
   (aQ P a ah x) (aQ P a ah y):=by
 change Relation.EqvGen
  (aO.Generator (P.bS ah)) x y at cb
 induction cb with
 | rel _ _ kH=>
   cases kH with
   | glue aw jY t=>rcases jY with ⟨pairing,rfl⟩;exact f7 P a ah pairing t
 | refl=>exact Relation.EqvGen.refl _
 | symm _ _ _ ih=>exact Relation.EqvGen.symm _ _ ih
 | trans _ _ _ _ _ qT qU=>exact Relation.EqvGen.trans _ _ _ qT qU
lemma ib (P:aa) (a:P.Edge) (ah:P.ag) {x y:(expand P a).aF} (cb :(expand P a).a6 (en P a ah) x y) :P.a6 ah ((aQ P a ah).symm x)
   ((aQ P a ah).symm y):=by
 change Relation.EqvGen
  (aO.Generator ((expand P a).bS (en P a ah))) x y at cb
 induction cb with
 | rel _ _ kH=>
   cases kH with
   | glue aw jY t=>rcases jY with ⟨pairing,rfl⟩;exact eW P a ah pairing t
 | refl=>exact Relation.EqvGen.refl _
 | symm _ _ _ ih=>exact Relation.EqvGen.symm _ _ ih
 | trans _ _ _ _ _ qT qU=>exact Relation.EqvGen.trans _ _ _ qT qU
lemma iE (P:aa) (a:P.Edge) (ah:P.ag) (x y:P.aF) :P.a6 ah x y ↔ (expand P a).a6 (en P a ah)
    (aQ P a ah x) (aQ P a ah y):=⟨kb P a ah,fun h=>by simpa using ib P a ah h⟩
def bW (P:aa) (a:P.Edge) (ah:P.ag) :P.aI ah ≃ₜ (expand P a).aI (en P a ah):=
 aO.u0 (aQ P a ah)
  (iE P a ah)
lemma bK (P:aa) (a:P.Edge) (ah:P.ag) :P.bd (expand P a) ah (en P a ah):=⟨bW P a ah⟩
end P1
lemma fO.gE :fO.cQ:=fun ⟨a,⟨e⟩⟩ ah aq=>(P1.bK _ a ah).trans (e.bK _ aq)
end aa
end aL.Topology.ai
end
noncomputable section
namespace Complex
end Complex
namespace aL
namespace Topology
namespace ai
open Complex
def wS {X:Type*} [TopologicalSpace X] (r:X→X→Prop) :
  Quot r≃ₜQuotient (Relation.EqvGen.setoid r) where
 toFun:=
  Quot.lift
   (fun x↦@Quotient.mk' X (Relation.EqvGen.setoid r) x)
   fun _ _ h↦aoJ (Relation.EqvGen.rel _ _ h)
 invFun:=Quotient.lift (Quot.mk r) fun _ _ h↦arA h
 left_inv:=by intro q;induction q using avP;rfl
 right_inv:=by intro q;induction q using awv;rfl
 continuous_toFun:=
  continuous_quot_lift
   (fun _ _ h↦aoJ (Relation.EqvGen.rel _ _ h))
   continuous_quotient_mk'
 continuous_invFun:=Continuous.quotient_lift continuous_quot_mk fun _ _ h↦arA h
namespace af
def abn (m:ℕ) :
  af m≃ₜahZ where
 toFun z:=⟨z.val,z.property⟩
 invFun z:=⟨z.1,z.2⟩
 left_inv _:=af.ext rfl
 right_inv _:=aa5 rfl
 continuous_toFun:=af.continuous_val.subtype_mk _
 continuous_invFun:=continuous_induced_rng.2 continuous_subtype_val
end af
namespace aO
end aO
namespace av
end av
end ai
end Topology
end aL
end
noncomputable section
namespace aL.Topology.ai
open Complex
open Metric Bornology Filter Set
open scoped Topology
namespace aJ
def de (z:ℂ):ℝ:=max |z.re| |z.im|
@[simp]
lemma asr:de 0=0:=by simp [de]
lemma aez (z:ℂ):0≤de z:=le_max_of_le_left (abs_nonneg z.re)
lemma eb (z:ℂ):|z.re|≤de z:=le_max_left _ _
lemma fm (z:ℂ):|z.im|≤de z:=le_max_right _ _
lemma afv {z:ℂ}:de z=0↔z=0:=by simp [de,Complex.ext_iff,le_antisymm_iff]
lemma aaz {z:ℂ} (hz:z≠0):0 < de z:=(aez z).lt_of_ne fun h↦hz ((afv.mp h.symm))
lemma ah7 (z:ℂ):de z≤‖z‖:=max_le (abs_re_le_norm z) (abs_im_le_norm z)
lemma vG (c:ℝ) (hc:0≤c) (z:ℂ) :
  de (c • z)=c*de z:=by simp [de,abs_mul,abs_of_nonneg hc,mul_max_of_nonneg _ _ hc]
lemma ai1 (z w:ℂ) :de (z+w)≤de z+de w:=max_le ((abs_add_le _ _).trans (add_le_add (eb z) (eb w)))
  ((abs_add_le _ _).trans (add_le_add (fm z) (fm w)))
lemma aah (z:ℂ) {r:ℝ} (hr:0 < r) :
  de (z / r)=de z / r:=by simp [de,abs_div,abs_of_pos hr,max_div_div_right hr.le]
lemma zT (z:ℂ) :
  ‖z‖≤Real.sqrt 2*de z:=by
 rw [←sq_le_sq₀ (norm_nonneg _) (by positivity [aez z]),Complex.sq_norm,aep,mul_pow,avh zero_le_two]
 nlinarith [sq_le_sq' (abs_le.1 (eb z)).1 (abs_le.1 (eb z)).2,sq_le_sq' (abs_le.1 (fm z)).1 (abs_le.1 (fm z)).2]
def square:Set ℂ:={z | de z≤1}
def boundary:Set ℂ:={z | de z=1}
lemma aai:Continuous de:=by unfold de; fun_prop
lemma wT:IsClosed square:=isClosed_le aai continuous_const
lemma zk :
  Metric.ball (0:ℂ) 1⊆square:=by intro z hz;rw [atb,dist_zero_right] at hz;exact (ah7 z).trans hz.le
lemma ad9:square∈nhds (0:ℂ):=
 am7 (Metric.ball_mem_nhds 0 zero_lt_one)
  zk
lemma ai2:Convex ℝ square:=by intro x hx y hy a b ha hb hab;have:=ai1 (a • x) (b • y);rw [vG a ha,vG b hb] at this;exact this.trans (by nlinarith [show de x≤1 from hx,show de y≤1 from hy])
lemma abo:IsBounded square:=(Metric.isBounded_iff_subset_closedBall 0).2 ⟨_,fun z hz=>by simpa using (zT z).trans (mul_le_of_le_one_right (ar0 2) hz)⟩
lemma abp:(interior square).Nonempty:=⟨0,mem_interior_iff_mem_nhds.mpr ad9⟩
lemma ahn :
  interior square={z | de z < 1}:=by
 have:square=equivRealProdCLM.toHomeomorph ⁻¹' closedBall 0 1:=by ext; simp [square,de,Prod.norm_def]
 rw [this,←Homeomorph.preimage_interior,interior_closedBall _ one_ne_zero]; ext; simp [de,Prod.norm_def]
lemma aho :
  frontier square=boundary:=by rw [frontier,wT.closure_eq,ahn];ext z;simp [square,boundary,le_antisymm_iff]
def eG (z:ℂ) (_hz:z≠0):ℂ:=z / de z
lemma abT (z:ℂ) (hz:z≠0) :
  de (eG z hz)=1:=by rw [eG,aah z (aaz hz),div_self (aaz hz).ne']
def cY:Circle≃ₜboundary where
 toFun z:=⟨eG z z.coe_ne_zero,
  abT z z.coe_ne_zero⟩
 invFun z:=
  ⟨z.1 / ‖z.1‖,by
   have hz0:z.1≠0:=by
    intro h
    have:=z.2
    simp [boundary,h,de] at this
   have wI:‖z.1 / (‖z.1‖:ℂ)‖=1:=by
    rw [norm_div,norm_real,air,abs_norm,
     div_self (norm_ne_zero_iff.mpr hz0)]
   simpa [Submonoid.unitSphere,mem_sphere_zero_iff_norm] using wI⟩
 left_inv:=by
  intro z
  apply aqr
  change
   (eG (z:ℂ) z.coe_ne_zero) /
     ‖eG (z:ℂ) z.coe_ne_zero‖ =
    z
  have hm:0 < de (z:ℂ):=aaz z.coe_ne_zero
  have wI :
    ‖eG (z:ℂ) z.coe_ne_zero‖ =
     1 / de (z:ℂ):=by
   rw [eG,norm_div,norm_real,air,
    abs_of_pos hm,z.norm_coe]
  rw [wI,eG]
  push_cast
  field_simp [hm.ne']
 right_inv:=by
  intro z
  apply aa5
  have hz0:z.1≠0:=by
   intro hz
   have:=z.2
   simp [boundary,hz,de] at this
  have hn:0 < ‖z.1‖:=norm_pos_iff.mpr hz0
  have hm:de z.1=1:=z.2
  change
   (z.1 / (‖z.1‖:ℂ)) /
     (de (z.1 / (‖z.1‖:ℂ)):ℂ) =
    z.1
  have auP :
    de (z.1 / ‖z.1‖)=1 / ‖z.1‖:=by
   rw [aah z.1 hn,hm]
  rw [auP]
  push_cast
  field_simp [hn.ne']
 continuous_toFun:=by
  apply continuous_induced_rng.2
  change Continuous (fun z:Circle↦(z:ℂ) / de (z:ℂ))
  exact continuous_subtype_val.div₀
   (aey.comp
    (aai.comp continuous_subtype_val))
   fun z↦awa.mpr
    (aaz (Circle.coe_ne_zero z)).ne'
 continuous_invFun:=by
  apply continuous_induced_rng.2
  change Continuous (fun z:boundary↦z.1 / ‖z.1‖)
  exact continuous_subtype_val.div₀
   (aey.comp continuous_subtype_val.norm)
   fun z↦awa.mpr <| by
    intro h
    have hz0:z.1=0:=norm_eq_zero.mp h
    have:=z.2
    simp [boundary,hz0,de] at this
lemma jd (z:Circle) :(cY z).1 = eG z z.coe_ne_zero:=rfl
lemma kI :∃ h:ℂ≃ₜℂ,h '' square=Metric.closedBall 0 1 ∧
   h '' boundary=Metric.sphere 0 1:=by
 obtain ⟨h,_hinterior,agy,y3⟩:=
  exists_homeomorph_image_interior_closure_frontier_eq_unitBall
   ai2 abp abo
 refine ⟨h,?_,?_⟩
 ·simpa only [wT.closure_eq] using agy
 ·simpa only [aho] using y3
def bt:ℂ≃ₜℂ:=Classical.choose kI
lemma lS :bt '' square=Metric.closedBall 0 1:=(aev kI).1
lemma la :bt '' boundary=Metric.sphere 0 1:=(aev kI).2
def qC (n:ℕ) :
  square≃ₜaf n where
 toFun z:=
  ⟨bt z.1,by
   rw [←lS];exact ⟨z.1,z.2,rfl⟩⟩
 invFun z:=
  ⟨bt.symm z.val,by
   have hz :
     bt
       (bt.symm z.val) ∈
      bt '' square:=by rw [lS];simpa using z.property
   rcases hz with ⟨w,hw,heq⟩;exact bt.injective heq.symm▸hw⟩
 left_inv:=by intro z;apply aa5;exact bt.symm_apply_apply z.1
 right_inv:=by intro z;apply af.ext;exact bt.apply_symm_apply z.val
 continuous_toFun:=by apply continuous_induced_rng.2;exact bt.continuous.comp continuous_subtype_val
 continuous_invFun:=by apply continuous_induced_rng.2;exact bt.symm.continuous.comp af.continuous_val
def iV :
  boundary≃ₜCircle where
 toFun z:=
  ⟨bt z.1,by
   change bt z.1∈Metric.sphere 0 1;rw [←la];exact ⟨z.1,z.2,rfl⟩⟩
 invFun z:=
  ⟨bt.symm z,by
   have hz :
     bt (bt.symm z) ∈
      bt '' boundary:=by rw [la];simp [Submonoid.unitSphere,akd]
   rcases hz with ⟨w,hw,heq⟩;exact bt.injective heq.symm▸hw⟩
 left_inv:=by intro z;apply aa5;exact bt.symm_apply_apply z.1
 right_inv:=by intro z;apply aqr;exact bt.apply_symm_apply z
 continuous_toFun:=by apply continuous_induced_rng.2;exact bt.continuous.comp continuous_subtype_val
 continuous_invFun:=by apply continuous_induced_rng.2;exact bt.symm.continuous.comp continuous_subtype_val
def eK:C(boundary,square) where
 toFun z:=⟨z.1,z.2.le⟩
 continuous_toFun:=continuous_induced_rng.2 continuous_subtype_val
lemma xx (n:ℕ) (z:boundary) :qC n (eK z) = af.bo n (iV z):=af.ext rfl
def kJ {n:ℕ} (b:Circle≃ₜboundary) :af n≃ₜsquare:=
 (af.gz (b.trans iV)).trans
  (qC n).symm
lemma gF {n:ℕ} (b:Circle≃ₜboundary) (z:Circle) :kJ b (af.bo n z) =
   eK (b z):=by apply (qC n).injective;rw [kJ,ac6,afk,af.gC,xx];rfl
def dA (l:ℕ):List ℕ:=List.replicate l 3++[l]
def ec (r:ℕ):List ℕ:=r::List.replicate r 3
lemma abU (l:ℕ) :
  (dA l).length=l+1:=by simp [dA]
lemma abV (r:ℕ) :
  (ec r).length=r+1:=by simp [ec]
@[simp]
lemma ame (l:ℕ) :
  (dA l).sum=4*l:=by simp [dA];omega
@[simp]
lemma amf (r:ℕ) :
  (ec r).sum=4*r:=by simp [ec];omega
lemma mQ {l:ℕ} (hl:0 < l) :
  dm.Positive (dA l):=by simp [dm.Positive,dA]; omega
lemma mR {r:ℕ} (hr:0 < r) :
  dm.Positive (ec r):=by simp [dm.Positive,ec]; omega
lemma nZ {l:ℕ} (_hl:0 < l) :
  dA l≠[]:=by simp [dA]
lemma n0 {r:ℕ} (_hr:0 < r) :
  ec r≠[]:=by simp [ec]
def acn:Circle≃ₜCircle:=Homeomorph.mulLeft (Circle.exp (Real.pi / 4))
def cL (l:ℕ) (hl:0 < l) :Circle≃ₜboundary:=
 (dm.fX (dA l) (mQ hl) (nZ hl)).trans
  (acn.trans cY)
def dF (r:ℕ) (hr:0 < r) :Circle≃ₜboundary:=
 (dm.fX (ec r) (mR hr) (n0 hr)).trans
  ((Homeomorph.inv Circle).trans (acn.trans cY))
lemma aaA {θ:ℝ} (hθ:θ∈Set.Icc (-(Real.pi / 4)) (Real.pi / 4)) :
  |Real.sin θ|≤Real.cos θ:=by have:=ajJ;exact abs_le_of_sq_le_sq (by nlinarith [Real.cos_sq_add_sin_sq θ,Real.cos_two_mul θ,avC (x:=2*θ) ⟨by linarith [hθ.1],by linarith [hθ.2]⟩]) (avC ⟨by linarith [hθ.1],by linarith [hθ.2]⟩)
lemma md {θ:ℝ} (hθ:θ∈Set.Icc (-(Real.pi / 4)) (Real.pi / 4)) :
  (eG (Circle.exp θ) (Circle.exp θ).coe_ne_zero).re=1:=by
 have:=ajJ;have hc:=Real.cos_pos_of_mem_Ioo (x:=θ) ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
 rw [eG,Complex.div_ofReal_re];simp [de,abs_of_pos hc,max_eq_left (aaA hθ),hc.ne',ak1,ak2]
lemma ai3 (l:ℕ) :
  (dA l).take l=List.replicate l 3:=by simp [dA]
lemma ajj (l:ℕ) :(dA l).get
    ⟨l,by simp only [abU]; omega⟩=l:=by simp [dA]
lemma ajk (r:ℕ) :(ec r).get
    ⟨0,by simp only [abV]; omega⟩=r:=by simp [ec]
lemma xy (l:ℕ) (hl:0 < l) (t:unitInterval) :dm.fX (dA l) (mQ hl) (nZ hl) (Circle.exp (af.aP (Fin.last l) t)) = Circle.exp (2*Real.pi / (4*l) *
     (3*l+l*(t:ℝ))):=by convert dm.f8 _ (mQ hl) (nZ hl) ⟨l,by simp [dA]⟩ t using 3<;>simp [dA,af.aP]<;>ring
lemma xA (r:ℕ) (hr:0 < r) (t:unitInterval) :dm.fX (ec r) (mR hr) (n0 hr) (Circle.exp (af.aP (0:Fin (r+1)) t)) = Circle.exp
    (2*Real.pi / (4*r)*(r*(t:ℝ))):=by convert dm.f8 _ (mR hr) (n0 hr) ⟨0,by simp [ec]⟩ t using 3<;>simp [ec,af.aP]<;>ring
lemma gW (l:ℕ) (hl:0 < l) (t:unitInterval) :cL l hl (Circle.exp (af.aP (Fin.last l) t)) = cY (Circle.exp
     (-(Real.pi / 4)+Real.pi / 2*(t:ℝ))):=by rw [cL,ac6,ac6,xy l hl];have:(l:ℝ)≠0:=Nat.cast_ne_zero.2 hl.ne';exact congrArg _ ((arK _ _).symm.trans (aes.mpr ⟨1,by field_simp; ring⟩))
lemma m0 (r:ℕ) (hr:0 < r) (t:unitInterval) :dF r hr (Circle.exp (af.aP (0:Fin (r+1)) t)) = cY (Circle.exp
     (Real.pi / 4 - Real.pi / 2*(t:ℝ))):=by rw [dF,ac6,ac6,ac6,xA r hr];have:(r:ℝ)≠0:=Nat.cast_ne_zero.2 hr.ne';exact congrArg _ ((congrArg _ (Circle.exp_neg _).symm).trans ((arK _ _).symm.trans (by congr 1; field_simp; ring)))
lemma lT (l r:ℕ) (hl:0 < l) (hr:0 < r) (t:unitInterval) :cL l hl (Circle.exp (af.aP (Fin.last l) t)) = dF r hr (Circle.exp (af.aP (0:Fin (r+1))
      (unitInterval.symm t))):=by rw [gW,m0];exact congrArg _ (aes.mpr ⟨0,by simp; ring⟩)
lemma wU (l:ℕ) (hl:0 < l) (t:unitInterval) :(cL l hl
   (Circle.exp (af.aP (Fin.last l) t))).1.re=1:=by rw [gW,jd];exact md ⟨by nlinarith [t.2.1,ajJ],by nlinarith [t.2.2,ajJ]⟩
lemma wV (r:ℕ) (hr:0 < r) (t:unitInterval) :(dF r hr (Circle.exp
    (af.aP (0:Fin (r+1)) t))).1.re=1:=by rw [m0,jd];exact md ⟨by nlinarith [t.2.2,ajJ],by nlinarith [t.2.1,ajJ]⟩
def bD (l:ℕ) (hl:0 < l) :af (l+1)≃ₜsquare:=kJ (cL l hl)
def bE (r:ℕ) (hr:0 < r) :af (r+1)≃ₜsquare:=kJ (dF r hr)
@[simp]
lemma je (l:ℕ) (hl:0 < l) (t:unitInterval) :bD l hl (af.side (Fin.last l) t) = eK (cL l hl (Circle.exp (af.aP (Fin.last l) t))):=gF _ _
@[simp]
lemma jf (r:ℕ) (hr:0 < r) (t:unitInterval) :bE r hr (af.side (0:Fin (r+1)) t) = eK (dF r hr (Circle.exp (af.aP (0:Fin (r+1)) t))):=gF _ _
lemma jg (l r:ℕ) (hl:0 < l) (hr:0 < r) (t:unitInterval) :(bD l hl (af.side (Fin.last l) t)).1 = (bE r hr (af.side (0:Fin (r+1))
     (unitInterval.symm t))).1:=by rw [je,jf,lT l r hl hr t]
lemma ik (l:ℕ) (hl:0 < l) (t:unitInterval) :(bD l hl
   (af.side (Fin.last l) t)).1.re=1:=by rw [je];exact wU l hl t
lemma il (r:ℕ) (hr:0 < r) (t:unitInterval) :(bE r hr
   (af.side (0:Fin (r+1)) t)).1.re=1:=by rw [jf];exact wV r hr t
@[simp]
lemma me (l:ℕ) (hl:0 < l) :(cL l hl (Circle.exp
    (af.aP (Fin.last l) 0))).1.im=-1:=by rw [gW,jd,eG,awk];simp only [de,aqy,ak1,ak2];simp [abs_of_pos (by positivity:(0:ℝ) < √2 / 2)]
@[simp]
lemma mE (l:ℕ) (hl:0 < l) :(cL l hl (Circle.exp
    (af.aP (Fin.last l) 1))).1.im=1:=by rw [gW,jd,eG,awk,show -(Real.pi / 4)+Real.pi / 2*((1:unitInterval):ℝ)=Real.pi / 4 by simp; ring];simp only [de,aqy,ak1,ak2];simp [abs_of_pos (by positivity:(0:ℝ) < √2 / 2)]
lemma fY (l:ℕ) (hl:0 < l) (z:square) (hz:z.1.re=1) :∃ t:unitInterval,bD l hl
    (af.side (Fin.last l) t)=z:=by
 obtain ⟨t,ht⟩:=intermediate_value_univ (0:unitInterval) 1 (f:=fun t=>(bD l hl (af.side (Fin.last l) t)).1.im) (by fun_prop) (show z.1.im∈Icc _ _ by simpa [eK] using abs_le.1 (fm z.1 |>.trans z.2))
 exact ⟨t,aa5 (aip ((ik l hl t).trans hz.symm) ht)⟩
lemma iZ (r:ℕ) (hr:0 < r) (z:square) (hz:z.1.re=1) :∃ t:unitInterval,bE r hr
    (af.side (0:Fin (r+1)) t)=z:=by obtain ⟨t,ht⟩:=fY r hr z hz;exact ⟨unitInterval.symm t,aa5 ((jg r r hr hr t).symm.trans (congrArg Subtype.val ht))⟩
def d2:C(square,square) where
 toFun z:=
  ⟨Complex.mk ((z.1.re - 1) / 2) z.1.im,by
   change max |(z.1.re - 1) / 2| |z.1.im|≤1;have pW:=eb z.1 |>.trans z.2;have lb:=fm z.1 |>.trans z.2;rw [abs_le] at pW lb;apply max_le
   ·rw [abs_le];constructor<;>linarith [pW.1,pW.2]
   ·exact (abs_le.mpr lb)⟩
 continuous_toFun:=by
  apply continuous_induced_rng.2;change Continuous (fun z:square ↦Complex.mk ((z.1.re - 1) / 2) z.1.im)
  have pW:Continuous (fun z:square↦(z.1.re - 1) / 2):=by fun_prop
  have lb:Continuous (fun z:square↦z.1.im):=atJ.comp continuous_subtype_val
  convert
   (aey.comp pW).add
    ((aey.comp lb).mul
     (continuous_const:Continuous (fun _:square↦Complex.I))) using 1
  funext z;apply aip<;>simp
def dH:C(square,square) where
 toFun z:=
  ⟨Complex.mk ((1 - z.1.re) / 2) z.1.im,by
   change max |(1 - z.1.re) / 2| |z.1.im|≤1;have pW:=eb z.1 |>.trans z.2;have lb:=fm z.1 |>.trans z.2;rw [abs_le] at pW lb;apply max_le
   ·rw [abs_le];constructor<;>linarith [pW.1,pW.2]
   ·exact (abs_le.mpr lb)⟩
 continuous_toFun:=by
  apply continuous_induced_rng.2;change Continuous (fun z:square ↦Complex.mk ((1 - z.1.re) / 2) z.1.im)
  have pW:Continuous (fun z:square↦(1 - z.1.re) / 2):=by fun_prop
  have lb:Continuous (fun z:square↦z.1.im):=atJ.comp continuous_subtype_val
  convert
   (aey.comp pW).add
    ((aey.comp lb).mul
     (continuous_const:Continuous (fun _:square↦Complex.I))) using 1
  funext z;apply aip<;>simp
@[simp]
lemma vl (z:square) :(d2 z).1.re=(z.1.re - 1) / 2:=rfl
@[simp]
lemma aok (z:square) :(d2 z).1.im=z.1.im:=rfl
@[simp]
lemma t7 (z:square) :(dH z).1.re=(1 - z.1.re) / 2:=rfl
@[simp]
lemma anF (z:square) :(dH z).1.im=z.1.im:=rfl
lemma tG:Function.Injective d2:=fun z w h=>aa5 (aip (by have:=congrArg (fun q:square↦q.1.re) h; simp at this; linarith) (congrArg (fun q:square↦q.1.im) h :))
lemma sC:Function.Injective dH:=fun z w h=>aa5 (aip (by have:=congrArg (fun q:square↦q.1.re) h; simp at this; linarith) (congrArg (fun q:square↦q.1.im) h :))
lemma abW (z:square) :
  (d2 z).1.re≤0:=by have:=(le_abs_self z.1.re).trans (eb z.1 |>.trans z.2); simp; linarith
lemma abq (z:square) :
  0≤(dH z).1.re:=by have:=(le_abs_self z.1.re).trans (eb z.1 |>.trans z.2); simp; linarith
lemma oW (z w:square) (auQ:z.1.re=1) (auR:w.1.re=1) (lb:z.1.im=w.1.im) :
  d2 z=dH w:=by exact aa5 (aip (by simp [auQ,auR]) (by simp [lb]))
lemma uL (z:square) (hz:z.1.re≤0) :
  ∃ w:square,d2 w=z:=by have:=abs_le.1 (eb z.1 |>.trans z.2);exact ⟨⟨⟨2*z.1.re+1,z.1.im⟩,max_le (abs_le.2 ⟨by linarith,by linarith⟩) (fm z.1 |>.trans z.2)⟩,aa5 (aip (by simp) rfl)⟩
lemma t8 (z:square) (hz:0≤z.1.re) :
  ∃ w:square,dH w=z:=by have:=abs_le.1 (eb z.1 |>.trans z.2);exact ⟨⟨⟨1 - 2*z.1.re,z.1.im⟩,max_le (abs_le.2 ⟨by linarith,by linarith⟩) (fm z.1 |>.trans z.2)⟩,aa5 (aip (by simp) rfl)⟩
lemma vT (z:square) :(∃ w:square,d2 w=z) ∨ (∃ w:square,dH w=z):=(le_total z.1.re 0).imp (uL z) (t8 z)
abbrev lD:=Sum square square
inductive jU:lD→lD→Prop
 | glue (z w:square) (hz:z.1.re=1) (hw:w.1.re=1)
   (lb:z.1.im=w.1.im) :
   jU (.inl z) (.inr w)
abbrev ahp:Setoid lD:=Relation.EqvGen.setoid jU
abbrev wW:=Quotient ahp
def fa:lD→square:=Sum.elim d2 dH
lemma zU :Continuous fa:=d2.continuous.sumElim dH.continuous
lemma te {x y:lD} (cb:jU x y) :
  fa x=fa y:=by obtain ⟨z,w,hz,hw,lb⟩:=cb;exact oW z w hz hw lb
lemma sD {x y:lD} (cb:Relation.EqvGen jU x y) :
  fa x=fa y:=(eq_equivalence.comap fa).eqvGen_iff.1 (am4 (fun _ _=>te) _ _ cb)
lemma qD (z:square) :z.1.re≤1:=(le_abs_self z.1.re).trans (eb z.1 |>.trans z.2)
lemma oA (z w:square) (oB:fa (.inl z)=fa (.inr w)) :
  Relation.EqvGen jU (.inl z) (.inr w):=by
 have h1:=congrArg (fun q:square↦q.1.re) oB
 simp [fa] at h1;exact .rel _ _ (.glue z w (by linarith [qD z,qD w]) (by linarith [qD z,qD w]) (congrArg (fun q:square↦q.1.im) oB :))
lemma yr {x y:lD} (cb:fa x=fa y) :
  Relation.EqvGen jU x y:=by
 rcases x with z | z<;>rcases y with w | w
 ·exact tG cb▸.refl _
 ·exact oA z w cb
 ·exact .symm _ _ (oA w z cb.symm)
 ·exact sC cb▸.refl _
def mf:C(wW,square) where
 toFun:=Quotient.lift fa fun _ _ cb↦sD cb
 continuous_toFun:=zU.quotient_lift fun _ _ cb ↦sD cb
@[simp]
lemma anm (x:lD) :mf (@Quotient.mk'' lD ahp x) = fa x:=rfl
lemma aaB :
  Function.Injective mf:=by rintro ⟨x⟩ ⟨y⟩ h;exact aoJ (yr h)
lemma zV :
  Function.Surjective mf:=by intro z;rcases vT z with ⟨w,hw⟩ | ⟨w,hw⟩;exacts [⟨Quot.mk _ (.inl w),hw⟩,⟨Quot.mk _ (.inr w),hw⟩]
lemma agB:IsCompact square:=isCompact_iff_isClosed_bounded.mpr ⟨wT,abo⟩
def uM:wW≃ₜsquare:=by
 letI:CompactSpace square:=isCompact_iff_compactSpace.mp agB
 let e:wW ≃ square:=
  Equiv.ofBijective mf
   ⟨aaB,zV⟩
 exact Continuous.homeoOfEquivCompactToT2
  (f:=e) mf.continuous
@[simp]
lemma ah8 (q:wW) :uM q=mf q:=rfl
abbrev bU (l r:ℕ):=Sum (af (l+1)) (af (r+1))
inductive g7 (l r:ℕ) (hl:0 < l) (hr:0 < r) :
  bU l r→bU l r→Prop
 | glue (z:af (l+1)) (w:af (r+1))
   (hz:(bD l hl z).1.re=1)
   (hw:(bE r hr w).1.re=1)
   (lb :(bD l hl z).1.im = (bE r hr w).1.im) :
   g7 l r hl hr (.inl z) (.inr w)
abbrev ahq (l r:ℕ) (hl:0 < l) (hr:0 < r) :Setoid (bU l r):=Relation.EqvGen.setoid (g7 l r hl hr)
abbrev akV (l r:ℕ) (hl:0 < l) (hr:0 < r):=Quotient (ahq l r hl hr)
def cE (l r:ℕ) (hl:0 < l) (hr:0 < r) :bU l r≃ₜlD:=
 Homeomorph.sumCongr
  (bD l hl)
  (bE r hr)
@[simp]
lemma af9 (l r:ℕ) (hl:0 < l) (hr:0 < r) (z:af (l+1)) :cE l r hl hr (.inl z) = .inl (bD l hl z):=rfl
@[simp]
lemma aga (l r:ℕ) (hl:0 < l) (hr:0 < r) (z:af (r+1)) :cE l r hl hr (.inr z) = .inr (bE r hr z):=rfl
lemma acH (l r:ℕ) (hl:0 < l) (hr:0 < r) {x y:bU l r} (cb:g7 l r hl hr x y) :jU (cE l r hl hr x)
   (cE l r hl hr y):=by obtain ⟨z,w,hz,hw,lb⟩:=cb;exact .glue _ _ hz hw lb
lemma abr (l r:ℕ) (hl:0 < l) (hr:0 < r) {x y:bU l r} (cb :jU (cE l r hl hr x) (cE l r hl hr y)) :
  g7 l r hl hr x y:=by cases x<;>cases y<;>cases cb;exact .glue _ _ ‹_› ‹_› ‹_›
lemma aea (l r:ℕ) (hl:0 < l) (hr:0 < r) (x y:bU l r) :Relation.EqvGen (g7 l r hl hr) x y ↔ Relation.EqvGen jU (cE l r hl hr x)
    (cE l r hl hr y):=⟨fun h=>((amL _).comap (cE l r hl hr)).eqvGen_iff.1 (am4 (fun _ _ h=>.rel _ _ (acH l r hl hr h)) _ _ h),
  fun h=>by simpa [Function.onFun] using ((amL _).comap (cE l r hl hr).symm).eqvGen_iff.1 (am4 (fun _ _ h=>.rel _ _ (abr l r hl hr (by simpa using h))) _ _ h)⟩
def adp (l r:ℕ) (hl:0 < l) (hr:0 < r) :akV l r hl hr≃ₜsquare:=
 (Homeomorph.Quotient.congr (cE l r hl hr) (aea l r hl hr)).trans
  uM
lemma af.abt {n:ℕ} (hn:2≤n) (i:Fin n) :
  Function.Injective (af.side i):=by
 intro s t z5;have:=ajJ;have hn':(2:ℝ)≤n:=by exact_mod_cast hn
 have h:=avn (a:=2*Real.pi*i / n) (b:=2*Real.pi*(i+1) / n) ?_ ?_ ?_ (aqr (congrArg af.val z5))
 ·exact aa5 (by simpa [af.aP,ash,(by linarith:(n:ℝ)≠0)] using h)
 ·rw [div_sub_div_same,div_lt_iff₀ (by linarith)]; nlinarith
 all_goals simp only [af.aP,Set.mem_Icc]; constructor<;>gcongr<;>linarith [s.2.1,s.2.2,t.2.1,t.2.2]
inductive aR (l r:ℕ) :
  bU l r→bU l r→Prop
 | glue (t:unitInterval) :
   aR l r
    (.inl (af.side (Fin.last l) t))
    (.inr (af.side (0:Fin (r+1)) (unitInterval.symm t)))
lemma sE (l r:ℕ) (hl:0 < l) (hr:0 < r) {x y:bU l r} (cb:aR l r x y) :
  g7 l r hl hr x y:=by obtain ⟨t⟩:=cb;exact .glue _ _ (ik l hl t) (il r hr _) (congrArg Complex.im (jg l r hl hr t))
lemma uN (l r:ℕ) (hl:0 < l) (hr:0 < r) {x y:bU l r} (cb:g7 l r hl hr x y) :
  Relation.EqvGen (aR l r) x y:=by
 obtain ⟨z,w,hz,hw,lb⟩:=cb;obtain ⟨t,ht⟩:=fY l hl _ hz;obtain ⟨u,hu⟩:=iZ r hr _ hw;obtain rfl:=(bD l hl).injective ht;obtain rfl:=(bE r hr).injective hu;obtain rfl:u=unitInterval.symm t:=af.abt (n:=r+1) (by omega) 0 ((bE r hr).injective (aa5 (aip (hw.trans (il r hr _).symm) (lb.symm.trans (congrArg Complex.im (jg l r hl hr t))))))
 exact .rel _ _ (.glue t)
lemma aaC (l r:ℕ) (hl:0 < l) (hr:0 < r) (x y:bU l r) :Relation.EqvGen (aR l r) x y ↔
   Relation.EqvGen (g7 l r hl hr) x y:=⟨am4 (fun _ _ h=>sE l r hl hr h) _ _,fun h=>(amL _).eqvGen_iff.1 (am4 (fun _ _ h=>uN l r hl hr h) _ _ h)⟩
abbrev bb (l r:ℕ) :Setoid (bU l r):=Relation.EqvGen.setoid (aR l r)
abbrev cn (l r:ℕ):=Quotient (bb l r)
def ie (l r:ℕ) (hl:0 < l) (hr:0 < r) :cn l r≃ₜsquare:=
 (Homeomorph.Quotient.congrRight (aaC l r hl hr)).trans
  (adp l r hl hr)
def dQ
  (l:ℕ) (hl:0 < l):C(Set.Icc (0:ℝ) l,square) where
 toFun s:=
  bD l hl
   (af.bo (l+1) (Circle.exp (2*Real.pi*s.1 / (l+1))))
 continuous_toFun:=by apply (bD l hl).continuous.comp;apply (af.bo (l+1)).continuous.comp;apply Circle.exp.continuous.comp;fun_prop
def dR
  (r:ℕ) (hr:0 < r):C(Set.Icc (0:ℝ) r,square) where
 toFun s:=
  bE r hr
   (af.bo (r+1) (Circle.exp (2*Real.pi*(1+s.1) / (r+1))))
 continuous_toFun:=by apply (bE r hr).continuous.comp;apply (af.bo (r+1)).continuous.comp;apply Circle.exp.continuous.comp;fun_prop
@[simp]
lemma fL (l:ℕ) (hl:0 < l) (s:Set.Icc (0:ℝ) l) :dQ l hl s = bD l hl (af.bo (l+1) (Circle.exp (2*Real.pi*s.1 / (l+1)))):=rfl
@[simp]
lemma fM (r:ℕ) (hr:0 < r) (s:Set.Icc (0:ℝ) r) :dR r hr s = bE r hr (af.bo (r+1) (Circle.exp (2*Real.pi*(1+s.1) / (r+1)))):=rfl
lemma fS (l:ℕ) (hl:0 < l) (s:Set.Icc (0:ℝ) l) :(dQ l hl s).1.re=1 ↔
   s.1=0∨s.1=l:=by
 constructor
 ·intro pW
  obtain ⟨t,ht⟩:=
   fY l hl
    (dQ l hl s) pW
  have mS :
    af.bo (l+1)
      (Circle.exp (2*Real.pi*s.1 / (l+1))) =
     af.side (Fin.last l) t:=by apply (bD l hl).injective;exact ht.symm
  have aol :
    Circle.exp (2*Real.pi*s.1 / (l+1)) =
     Circle.exp
      (2*Real.pi*((l:ℝ)+(t:ℝ)) / (l+1)):=by apply aqr;simpa [af.bo,af.side,af.aP] using congrArg af.val mS
  obtain ⟨k,hk⟩:=aes.mp aol;have aeb:0 < (l+1:ℝ):=by positivity
  have hpi:2*Real.pi≠0:=by positivity
  have heq :
    s.1=(l:ℝ)+(t:ℝ)+(k:ℝ)*(l+1):=by field_simp [aeb.ne'] at hk;nlinarith [ajJ]
  have ah9:(k:ℝ)≤0:=by nlinarith [s.2.2,t.property.1,aeb]
  have aia:(-1:ℝ)≤k:=by nlinarith [s.2.1,t.property.2,aeb]
  have amg:k≤0:=by exact_mod_cast ah9
  have amh:(-1:ℤ)≤k:=by exact_mod_cast aia
  have aib:k=-1∨k=0:=by omega
  rcases aib with rfl | rfl
  ·left;norm_num at heq;nlinarith [s.2.1,t.property.2]
  ·right;norm_num at heq
   exact_mod_cast (by nlinarith [s.2.2,t.property.1] :
    s.1=(l:ℝ))
 ·intro hs;rcases hs with hs | hs
  ·have hs0:s=⟨0,by constructor<;>positivity⟩:=aa5 hs;subst s;rw [fL];norm_num
   change
    (bD l hl (af.bo (l+1) 1)).1.re=1
   have mS :
     af.bo (l+1) 1 =
      af.side (Fin.last l) 1:=by
    change
     af.bo (l+1) 1 =
      af.bo (l+1)
       (Circle.exp (af.aP (Fin.last l) 1))
    apply congrArg (af.bo (l+1));rw [←Circle.exp_zero];apply aes.mpr;refine ⟨-1,?_⟩;simp [af.aP];field_simp [hl.ne'];ring
   rw [mS];exact ik l hl 1
  ·have hsl:s=⟨l,by simp⟩:=aa5 hs
   subst s;rw [fL]
   change
    (bD l hl (af.bo (l+1) (Circle.exp (2*Real.pi*l / (l+1))))).1.re=1
   have mS :
     af.bo (l+1)
       (Circle.exp (2*Real.pi*l / (l+1))) =
      af.side (Fin.last l) 0:=by
    change
     af.bo (l+1)
       (Circle.exp (2*Real.pi*l / (l+1))) =
      af.bo (l+1)
       (Circle.exp (af.aP (Fin.last l) 0))
    apply congrArg (af.bo (l+1));apply congrArg Circle.exp;unfold af.aP;simp only [Fin.val_last];push_cast;ring
   rw [mS];exact ik l hl 0
lemma sF (l:ℕ) (hl:0 < l) :
  (dQ l hl ⟨0,by constructor<;>positivity⟩).1.im=1:=by
 rw [fL];norm_num
 have mS :
   af.bo (l+1) 1 =
    af.side (Fin.last l) 1:=by
  change
   af.bo (l+1) 1 =
    af.bo (l+1)
     (Circle.exp (af.aP (Fin.last l) 1))
  apply congrArg (af.bo (l+1));rw [←Circle.exp_zero];apply aes.mpr;refine ⟨-1,?_⟩;simp [af.aP];field_simp [hl.ne'];ring
 rw [mS,je];exact mE l hl
lemma sG (l:ℕ) (hl:0 < l) :
  (dQ l hl ⟨l,by simp⟩).1.im=-1:=by
 rw [fL]
 change
  (bD l hl (af.bo (l+1) (Circle.exp (2*Real.pi*l / (l+1))))).1.im=-1
 have mS :
   af.bo (l+1)
     (Circle.exp (2*Real.pi*l / (l+1))) =
    af.side (Fin.last l) 0:=by
  change
   af.bo (l+1)
     (Circle.exp (2*Real.pi*l / (l+1))) =
    af.bo (l+1)
     (Circle.exp (af.aP (Fin.last l) 0))
  apply congrArg (af.bo (l+1));apply congrArg Circle.exp;unfold af.aP;simp only [Fin.val_last];push_cast;ring
 rw [mS,je];exact me l hl
lemma pk (l:ℕ) (hl:0 < l) (s:Set.Icc (0:ℝ) l) (hs:(dQ l hl s).1.re=1) :
  |(dQ l hl s).1.im|=1:=by
 rcases (fS l hl s).mp hs with h | h
 ·obtain rfl:s=⟨0,by simp⟩:=aa5 h; rw [sF]; simp
 ·obtain rfl:s=⟨l,by simp⟩:=aa5 h; rw [sG]; simp
lemma fT (r:ℕ) (hr:0 < r) (s:Set.Icc (0:ℝ) r) :(dR r hr s).1.re=1 ↔
   s.1=0∨s.1=r:=by
 constructor
 ·intro pW
  obtain ⟨t,ht⟩:=
   iZ r hr
    (dR r hr s) pW
  have mS :
    af.bo (r+1)
      (Circle.exp (2*Real.pi*(1+s.1) / (r+1))) =
     af.side (0:Fin (r+1)) t:=by apply (bE r hr).injective;exact ht.symm
  have aol :
    Circle.exp
      (2*Real.pi*(1+s.1) / (r+1)) =
     Circle.exp (2*Real.pi*(t:ℝ) / (r+1)):=by apply aqr;simpa [af.bo,af.side,af.aP] using congrArg af.val mS
  obtain ⟨k,hk⟩:=aes.mp aol;have aeb:0 < (r+1:ℝ):=by positivity
  have hpi:2*Real.pi≠0:=by positivity
  have heq :
    1+s.1=(t:ℝ)+(k:ℝ)*(r+1):=by field_simp [aeb.ne'] at hk;nlinarith [ajJ]
  have ah9:(k:ℝ)≤1:=by nlinarith [s.2.2,t.property.1,aeb]
  have aia:(0:ℝ)≤k:=by nlinarith [s.2.1,t.property.2,aeb]
  have amg:k≤1:=by exact_mod_cast ah9
  have amh:(0:ℤ)≤k:=by exact_mod_cast aia
  have aib:k=0∨k=1:=by omega
  rcases aib with rfl | rfl
  ·left;norm_num at heq;nlinarith [s.2.1,t.property.2]
  ·right;norm_num at heq
   exact_mod_cast (by nlinarith [s.2.2,t.property.1] :
    s.1=(r:ℝ))
 ·intro hs;rcases hs with hs | hs
  ·have hs0:s=⟨0,by constructor<;>positivity⟩:=aa5 hs;subst s;rw [fM];norm_num
   change
    (bE r hr (af.bo (r+1) (Circle.exp (2*Real.pi / (r+1))))).1.re=1
   have mS :
     af.bo (r+1)
       (Circle.exp (2*Real.pi / (r+1))) =
      af.side (0:Fin (r+1)) 1:=by
    change
     af.bo (r+1)
       (Circle.exp (2*Real.pi / (r+1))) =
      af.bo (r+1)
       (Circle.exp (af.aP (0:Fin (r+1)) 1))
    apply congrArg (af.bo (r+1));apply congrArg Circle.exp;unfold af.aP;norm_num
   rw [mS];exact il r hr 1
  ·have hsr:s=⟨r,by simp⟩:=aa5 hs
   subst s;rw [fM]
   change
    (bE r hr (af.bo (r+1) (Circle.exp (2*Real.pi*(1+(r:ℝ)) / (r+1))))).1.re=1
   have mS :
     af.bo (r+1)
       (Circle.exp (2*Real.pi*(1+(r:ℝ)) / (r+1))) =
      af.side (0:Fin (r+1)) 0:=by
    apply af.ext
    change
     (Circle.exp (2*Real.pi*(1+(r:ℝ)) / (r+1)):ℂ) =
      (Circle.exp (af.aP (0:Fin (r+1)) 0):ℂ)
    apply congrArg (fun z:Circle↦(z:ℂ))
    apply aes.mpr;refine ⟨1,?_⟩;simp [af.aP];field_simp [hr.ne'];ring
   rw [mS];exact il r hr 0
lemma sH (r:ℕ) (hr:0 < r) :
  (dR r hr ⟨0,by constructor<;>positivity⟩).1.im=-1:=by
 rw [fM];norm_num
 have mS :
   af.bo (r+1)
     (Circle.exp (2*Real.pi / (r+1))) =
    af.side (0:Fin (r+1)) 1:=by
  change
   af.bo (r+1)
     (Circle.exp (2*Real.pi / (r+1))) =
    af.bo (r+1)
     (Circle.exp (af.aP (0:Fin (r+1)) 1))
  apply congrArg (af.bo (r+1));apply congrArg Circle.exp;unfold af.aP;norm_num
 rw [mS,jf];have h:=lT r r hr hr (0:unitInterval);have lb:=congrArg (fun z:boundary↦z.1.im) h
 calc
  (dF r hr (Circle.exp (af.aP (0:Fin (r+1)) 1))).1.im =
    (cL r hr (Circle.exp
      (af.aP (Fin.last r) 0))).1.im:=by simpa using lb.symm
  _=-1:=me r hr
lemma sI (r:ℕ) (hr:0 < r) :
  (dR r hr ⟨r,by simp⟩).1.im=1:=by
 rw [fM]
 change
  (bE r hr (af.bo (r+1) (Circle.exp (2*Real.pi*(1+(r:ℝ)) / (r+1))))).1.im=1
 have mS :
   af.bo (r+1)
     (Circle.exp (2*Real.pi*(1+(r:ℝ)) / (r+1))) =
    af.side (0:Fin (r+1)) 0:=by
  apply af.ext
  change
   (Circle.exp (2*Real.pi*(1+(r:ℝ)) / (r+1)):ℂ) =
    (Circle.exp (af.aP (0:Fin (r+1)) 0):ℂ)
  apply congrArg (fun z:Circle↦(z:ℂ))
  apply aes.mpr;refine ⟨1,?_⟩;simp [af.aP];field_simp [hr.ne'];ring
 rw [mS,jf];have h:=lT r r hr hr (1:unitInterval);have lb:=congrArg (fun z:boundary↦z.1.im) h
 calc
  (dF r hr (Circle.exp (af.aP (0:Fin (r+1)) 0))).1.im =
    (cL r hr (Circle.exp
      (af.aP (Fin.last r) 1))).1.im:=by simpa using lb.symm
  _=1:=mE r hr
lemma pl (r:ℕ) (hr:0 < r) (s:Set.Icc (0:ℝ) r) (hs:(dR r hr s).1.re=1) :
  |(dR r hr s).1.im|=1:=by
 rcases (fT r hr s).mp hs with h | h
 ·obtain rfl:s=⟨0,by simp⟩:=aa5 h; rw [sH]; simp
 ·obtain rfl:s=⟨r,by simp⟩:=aa5 h; rw [sI]; simp
lemma xB (l:ℕ) (hl:0 < l) (s:Set.Icc (0:ℝ) l) :
  (dQ l hl s).1∈boundary:=by rw [fL,bD,gF]; exact (cL l hl _).2
lemma xC (r:ℕ) (hr:0 < r) (s:Set.Icc (0:ℝ) r) :
  (dR r hr s).1∈boundary:=by rw [fM,bE,gF]; exact (dF r hr _).2
lemma kc (z:square) (hz:z.1∈boundary)
  (ao1:z.1.re=1→|z.1.im|=1) :
  (d2 z).1∈boundary:=by change max |z.1.re| |z.1.im|=1 at hz;show max |(z.1.re - 1) / 2| |z.1.im|=1;grind
lemma pn (z:square) (hz:z.1∈boundary)
  (ao1:z.1.re=1→|z.1.im|=1) :
  (dH z).1∈boundary:=by simpa [boundary,de,abs_div,abs_sub_comm (1:ℝ)] using kc z hz ao1
def d6
  (l:ℕ) (hl:0 < l):C(Set.Icc (0:ℝ) l,boundary) where
 toFun s:=⟨(d2 (dQ l hl s)).1,kc (dQ l hl s) (xB l hl s) (pk l hl s)⟩
 continuous_toFun:=by
  apply continuous_induced_rng.2;change Continuous (fun s:Set.Icc (0:ℝ) l ↦(d2 (dQ l hl s)).1)
  exact continuous_subtype_val.comp
   (d2.continuous.comp (dQ l hl).continuous)
def ep
  (r:ℕ) (hr:0 < r):C(Set.Icc (0:ℝ) r,boundary) where
 toFun s:=⟨(dH (dR r hr s)).1,pn (dR r hr s) (xC r hr s) (pl r hr s)⟩
 continuous_toFun:=by
  apply continuous_induced_rng.2;change Continuous (fun s:Set.Icc (0:ℝ) r ↦(dH (dR r hr s)).1)
  exact continuous_subtype_val.comp
   (dH.continuous.comp (dR r hr).continuous)
@[simp]
lemma wX (l:ℕ) (hl:0 < l) (s:Set.Icc (0:ℝ) l) :(d6 l hl s).1 = (d2 (dQ l hl s)).1:=rfl
lemma wY (r:ℕ) (hr:0 < r) (s:Set.Icc (0:ℝ) r) :(ep r hr s).1 = (dH (dR r hr s)).1:=rfl
lemma xX (l:ℕ) (hl:0 < l) :
  (d6 l hl ⟨0,by constructor<;>positivity⟩).1.re=0:=by rw [wX,vl,(fS l hl _).2 (.inl rfl)]; norm_num
lemma xY (l:ℕ) (hl:0 < l) :
  (d6 l hl ⟨0,by constructor<;>positivity⟩).1.im=1:=sF l hl
lemma xZ (l:ℕ) (hl:0 < l) :
  (d6 l hl ⟨l,by simp⟩).1.re=0:=by rw [wX,vl,(fS l hl _).2 (.inr rfl)]; norm_num
lemma rk (l:ℕ) (hl:0 < l) :
  (d6 l hl ⟨l,by simp⟩).1.im=-1:=sG l hl
lemma x1 (r:ℕ) (hr:0 < r) :
  (ep r hr ⟨0,by constructor<;>positivity⟩).1.re=0:=by rw [wY,t7,(fT r hr _).2 (.inl rfl)]; norm_num
lemma x2 (r:ℕ) (hr:0 < r) :
  (ep r hr ⟨0,by constructor<;>positivity⟩).1.im=-1:=sH r hr
lemma x3 (r:ℕ) (hr:0 < r) :
  (ep r hr ⟨r,by simp⟩).1.re=0:=by rw [wY,t7,(fT r hr _).2 (.inr rfl)]; norm_num
@[simp]
lemma x4 (r:ℕ) (hr:0 < r) :
  (ep r hr ⟨r,by simp⟩).1.im=1:=sI r hr
lemma vH (l:ℕ) (hl:0 < l) (s:Set.Icc (0:ℝ) l) :(d6 l hl s).1.re≤0:=abW (dQ l hl s)
lemma vI (r:ℕ) (hr:0 < r) (s:Set.Icc (0:ℝ) r) :0≤(ep r hr s).1.re:=abq (dR r hr s)
lemma tf (l:ℕ) (hl:0 < l) (s:Set.Icc (0:ℝ) l) :(d6 l hl s).1.re=0 ↔
   s.1=0∨s.1=l:=by rw [wX,vl,←fS l hl s]; constructor<;>intro<;>linarith
lemma tg (r:ℕ) (hr:0 < r) (s:Set.Icc (0:ℝ) r) :(ep r hr s).1.re=0 ↔
   s.1=0∨s.1=r:=by rw [wY,t7,←fT r hr s]; constructor<;>intro<;>linarith
lemma adq (l:ℕ) (hl:0 < l) :
  Function.Injective (d6 l hl):=by
 intro s t z5;have:=ajJ;have uB:=tG (aa5 (congrArg Subtype.val z5 :));rw [fL,fL] at uB;have h:=avn (a:=0) (b:=2*Real.pi*l / (l+1)) ?_ ?_ ?_ (aqr (congrArg af.val ((bD l hl).injective uB)))
 ·exact aa5 (by simpa [ash,(by positivity:(l:ℝ)+1≠0)] using h)
 ·rw [sub_zero,div_lt_iff₀ (by positivity)]; nlinarith
 all_goals exact ⟨by apply div_nonneg<;>[nlinarith [s.2.1,t.2.1]; positivity],by gcongr; first | exact s.2.2 | exact t.2.2⟩
lemma adr (r:ℕ) (hr:0 < r) :
  Function.Injective (ep r hr):=by
 intro s t z5;have:=ajJ;have uB:=sC (aa5 (congrArg Subtype.val z5 :));rw [fM,fM] at uB;have h:=avn (a:=2*Real.pi / (r+1)) (b:=2*Real.pi) ?_ ?_ ?_ (aqr (congrArg af.val ((bE r hr).injective uB)))
 ·exact aa5 (by simpa [ash,(by positivity:(r:ℝ)+1≠0)] using h)
 ·have:0 < 2*Real.pi / (r+1):=by positivity
  linarith
 all_goals exact ⟨div_le_div_of_nonneg_right (by nlinarith [s.2.1,t.2.1]) (by positivity),by rw [div_le_iff₀ (by positivity)]; nlinarith [s.2.2,t.2.2]⟩
def fo (z:boundary):ℝ:=-z.1.re+(1 - z.1.im) / 2+(1 - z.1.im)*(1+z.1.re)
lemma sJ:Continuous fo:=by unfold fo;fun_prop
lemma rl (z:boundary) (hz:z.1.re≤0) :
  z.1.re=-1∨z.1.im=1∨z.1.im=-1:=by have:max |z.1.re| |z.1.im|=1:=z.2;grind
lemma vJ (z:boundary) (hz:z.1.re≤0) :
  fo z∈Set.Icc (0:ℝ) 3:=by have:=abs_le.1 (eb z.1 |>.trans_eq z.2); have:=abs_le.1 (fm z.1 |>.trans_eq z.2);rcases rl z hz with h | h | h<;>simp only [fo,h]<;>constructor<;>nlinarith
lemma tH {z w:boundary} (hz:z.1.re≤0) (hw:w.1.re≤0) (oB:fo z=fo w) :
  z=w:=by have:=abs_le.1 (eb z.1 |>.trans_eq z.2); have:=abs_le.1 (fm z.1 |>.trans_eq z.2);have:=abs_le.1 (eb w.1 |>.trans_eq w.2); have:=abs_le.1 (fm w.1 |>.trans_eq w.2);rcases rl z hz with h1 | h1 | h1<;>rcases rl w hw with h2 | h2 | h2<;>simp only [fo,h1,h2] at oB<;>exact aa5 (aip (by linarith) (by linarith))
def jh (z:boundary):ℝ:=
 fo
  ⟨-z.1,by
   change de (-z.1)=1;have ahr:=z.property;change de z.1=1 at ahr
   simpa only [de,Complex.neg_re,Complex.neg_im,abs_neg] using
    ahr⟩
lemma aaD:Continuous jh:=sJ.comp (continuous_induced_rng.2 continuous_subtype_val.neg)
lemma acI (z:boundary) (hz:0≤z.1.re) :jh z∈Set.Icc (0:ℝ) 3:=vJ _ (neg_nonpos.2 hz)
lemma abu {z w:boundary} (hz:0≤z.1.re) (hw:0≤w.1.re) (oB:jh z=jh w) :
  z=w:=aa5 (neg_injective (congrArg Subtype.val (tH (z:=⟨-z.1,by simpa [boundary,de] using z.2⟩) (w:=⟨-w.1,by simpa [boundary,de] using w.2⟩) (neg_nonpos.2 hz :) (neg_nonpos.2 hw :) oB)))
@[simp]
lemma ahs (l:ℕ) (hl:0 < l) :fo
    (d6 l hl ⟨0,by constructor<;>positivity⟩) =
   0:=by rw [fo,xX,xY]; norm_num
@[simp]
lemma aht (l:ℕ) (hl:0 < l) :
  fo (d6 l hl ⟨l,by simp⟩)=3:=by rw [fo,xZ,rk]; norm_num
@[simp]
lemma agK (r:ℕ) (hr:0 < r) :jh
    (ep r hr ⟨0,by constructor<;>positivity⟩) =
   0:=by norm_num [jh,fo,x1,x2]
@[simp]
lemma agL (r:ℕ) (hr:0 < r) :
  jh (ep r hr ⟨r,by simp⟩)=3:=by norm_num [jh,fo,x3]
lemma vU (l:ℕ) (hl:0 < l) (z:boundary) (hz:z.1.re≤0) :
  ∃ s:Set.Icc (0:ℝ) l,d6 l hl s=z:=by
 letI:PreconnectedSpace (Set.Icc (0:ℝ) l):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc;obtain ⟨s,hs⟩:=intermediate_value_univ ⟨0,by simp⟩ ⟨l,by simp⟩ (sJ.comp (d6 l hl).continuous) (show fo z∈Icc _ _ by simpa using vJ z hz)
 exact ⟨s,tH (vH l hl s) hz hs⟩
lemma vV (r:ℕ) (hr:0 < r) (z:boundary) (hz:0≤z.1.re) :
  ∃ s:Set.Icc (0:ℝ) r,ep r hr s=z:=by
 letI:PreconnectedSpace (Set.Icc (0:ℝ) r):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc;obtain ⟨s,hs⟩:=intermediate_value_univ ⟨0,by simp⟩ ⟨r,by simp⟩ (aaD.comp (ep r hr).continuous) (show jh z∈Icc _ _ by simpa using acI z hz)
 exact ⟨s,abu (vI r hr s) hz hs⟩
def mF (l r:ℕ) :Set.Icc (0:ℝ) (l+r)→Set.Icc (0:ℝ) l:=fun x ↦⟨min x.1 l,⟨le_min x.2.1 (ajM l),min_le_right _ _⟩⟩
lemma ys (l r:ℕ) :Continuous (mF l r):=continuous_induced_rng.2 (continuous_subtype_val.min continuous_const)
def kS (l r:ℕ) :Set.Icc (0:ℝ) (l+r)→Set.Icc (0:ℝ) r:=
 fun x ↦
  ⟨max (x.1 - l) 0,⟨le_max_right _ _,max_le
     (by
      have hx:=x.2.2;linarith) (ajM r)⟩⟩
lemma yt (l r:ℕ) :Continuous (kS l r):=continuous_induced_rng.2 ((continuous_subtype_val.sub continuous_const).max continuous_const)
lemma i0 (l r:ℕ) (hl:0 < l) (hr:0 < r) :
  d6 l hl ⟨l,by simp⟩ =
   ep r hr ⟨0,by constructor<;>positivity⟩:=aa5 (aip ((xZ l hl).trans (x1 r hr).symm) ((rk l hl).trans (x2 r hr).symm))
def fp (l r:ℕ) (hl:0 < l) (hr:0 < r) :
  C(Set.Icc (0:ℝ) (l+r),boundary) where
 toFun x:=
  if x.1≤l then
   d6 l hl (mF l r x)
  else
   ep r hr (kS l r x)
 continuous_toFun:=by
  apply ar3
   ((d6 l hl).continuous.comp (ys l r))
   ((ep r hr).continuous.comp (yt l r))
   continuous_subtype_val continuous_const
  intro x hx;have alh:x.1=l:=hx
  have arV :
    mF l r x =
     (⟨l,by simp⟩:Set.Icc (0:ℝ) l):=by apply aa5;simp [mF,alh]
  have oh :
    kS l r x =
     (⟨0,by constructor<;>positivity⟩ :
      Set.Icc (0:ℝ) r):=by apply aa5;simp [kS,alh]
  simpa only [aoH,arV,oh] using
   i0 l r hl hr
lemma hQ (l r:ℕ) (hl:0 < l) (hr:0 < r) (x:Set.Icc (0:ℝ) (l+r)) (hx:x.1≤l) :fp l r hl hr x = d6 l hl
    ⟨x.1,⟨x.2.1,hx⟩⟩:=by simp [fp,hx,mF]
lemma i1 (l r:ℕ) (hl:0 < l) (hr:0 < r) (x:Set.Icc (0:ℝ) (l+r)) (hx:¬x.1≤l) :fp l r hl hr x = ep r hr ⟨x.1 - l,
     ⟨by linarith,
      by have au9:=x.2.2;linarith⟩⟩:=by simp [fp,hx,kS,le_of_lt (not_le.1 hx)]
@[simp]
lemma ai4 (l r:ℕ) (hl:0 < l) (hr:0 < r) :fp l r hl hr
    ⟨0,by constructor<;>positivity⟩ =
   d6 l hl
    ⟨0,by constructor<;>positivity⟩:=hQ _ _ _ _ _ (by positivity)
@[simp]
lemma ads (l r:ℕ) (hl:0 < l) (hr:0 < r) :fp l r hl hr
    ⟨l,by
     constructor
     ·exact ajM l
     ·have _hrNonneg:(0:ℝ)≤r:=ajM r;linarith⟩ =
   d6 l hl ⟨l,by simp⟩:=hQ _ _ _ _ _ le_rfl
@[simp]
lemma ai5 (l r:ℕ) (hl:0 < l) (hr:0 < r) :fp l r hl hr
    ⟨l+r,by
     constructor
     ·positivity
     ·rfl⟩ =
   ep r hr ⟨r,by simp⟩:=by simp [fp,kS,hr.ne']
lemma zl (l r:ℕ) (hl:0 < l) (hr:0 < r) :fp l r hl hr
    ⟨0,by constructor<;>positivity⟩ =
   fp l r hl hr
    ⟨l+r,by
     constructor
     ·exact add_nonneg (ajM l) (ajM r)
     ·rfl⟩:=by rw [ai4,ai5];exact aa5 (aip ((xX l hl).trans (x3 r hr).symm) ((xY l hl).trans (x4 r hr).symm))
lemma aeP (l r:ℕ) (hl:0 < l) (hr:0 < r) :
  Function.Surjective (fp l r hl hr):=by
 intro z;rcases le_total z.1.re 0 with h | h
 ·obtain ⟨s,hs⟩:=vU l hl z h;exact ⟨⟨s,s.2.1,by linarith [s.2.2,(r.cast_nonneg:(0:ℝ)≤r)]⟩,(hQ l r hl hr _ s.2.2).trans hs⟩
 ·obtain ⟨s,hs⟩:=vV r hr z h;rcases s.2.1.eq_or_lt with h0 | h0
  ·obtain rfl:s=⟨0,by simp⟩:=aa5 h0.symm
   exact ⟨_,(ads l r hl hr).trans ((i0 l r hl hr).trans hs)⟩
  ·refine ⟨⟨l+s.1,add_nonneg l.cast_nonneg s.2.1,by linarith [s.2.2]⟩,?_⟩
   rw [i1 l r hl hr _ (by simp; linarith)]; simpa using hs
lemma sK (l r:ℕ) (hl:0 < l) (hr:0 < r) (x y:Set.Icc (0:ℝ) (l+r)) (hx:x.1≤l) (hy:¬y.1≤l) (cb:fp l r hl hr x=fp l r hl hr y) :
  x.1=0∧y.1=l+r:=by
 rw [hQ l r hl hr x hx,i1 l r hl hr y hy] at cb;have h1:=vH l hl ⟨x.1,x.2.1,hx⟩;have h2:=vI r hr ⟨y.1 - l,by linarith,by linarith [y.2.2]⟩
 rw [cb] at h1;rcases (tf l hl _).1 (by rw [cb]; linarith) with h3 | h3<;>rcases (tg r hr _).1 (by linarith) with h4 | h4<;>try linarith
 ·exact ⟨h3,by linarith⟩
 ·have:=((by rintro ⟨_,_⟩ rfl; exact rk l hl:∀ s:Icc (0:ℝ) l,s.1=l→(d6 l hl s).1.im=-1) _ h3).symm.trans ((congrArg (·.1.im) cb).trans ((by rintro ⟨_,_⟩ rfl; exact x4 r hr:∀ s:Icc (0:ℝ) r,s.1=r→(ep r hr s).1.im=1) _ h4));norm_num at this
lemma xD (l r:ℕ) (hl:0 < l) (hr:0 < r) (x y:Set.Icc (0:ℝ) (l+r)) (cb:fp l r hl hr x=fp l r hl hr y) :x=y ∨ (x.1=0∧y.1=l+r) ∨
   (x.1=l+r∧y.1=0):=by
 by_cases hx:x.1≤l<;>by_cases hy:y.1≤l
 ·rw [hQ l r hl hr x hx,hQ l r hl hr y hy] at cb;exact .inl (aa5 (congrArg Subtype.val (adq l hl cb) :))
 ·exact .inr (.inl (sK l r hl hr x y hx hy cb))
 ·exact .inr (.inr (sK l r hl hr y x hy hx cb.symm).symm)
 ·rw [i1 l r hl hr x hx,i1 l r hl hr y hy] at cb;exact .inl (aa5 (by simpa using Subtype.ext_iff.1 (adr r hr cb)))
section ai6
variable (l r:ℕ) (hl:0 < l) (hr:0 < r)
variable [Fact (0 < (l+r:ℝ))]
def acJ :C(Set.Icc (0:ℝ) (0+(l+r)),
   Set.Icc (0:ℝ) (l+r)) where
 toFun x:=⟨x.1,by simpa only [zero_add] using x.2⟩
 continuous_toFun:=continuous_induced_rng.2 continuous_subtype_val
def ll :C(Set.Icc (0:ℝ) (0+(l+r)),boundary):=(fp l r hl hr).comp (acJ l r)
omit [Fact (0 < (l+r:ℝ))] in
@[simp]
lemma uO (x:Set.Icc (0:ℝ) (0+(l+r))) :ll l r hl hr x = fp l r hl hr
    ⟨x.1,by simpa only [zero_add] using x.2⟩:=rfl
lemma uP (x y:Set.Icc (0:ℝ) (0+(l+r))) (cb:AddCircle.EndpointIdent (l+r:ℝ) 0 x y) :
  ll l r hl hr x=ll l r hl hr y:=by cases cb;rw [uO,uO];simpa only [zero_add] using zl l r hl hr
def kK :
  C(Quot (AddCircle.EndpointIdent (l+r:ℝ) 0),boundary) where
 toFun:=
  Quot.lift (ll l r hl hr)
   (uP l r hl hr)
 continuous_toFun:=
  continuous_quot_lift (uP l r hl hr)
   (ll l r hl hr).continuous
lemma vW :
  Function.Surjective (kK l r hl hr):=fun z=>let ⟨x,hx⟩:=aeP l r hl hr z; ⟨Quot.mk _ ⟨x.1,by simpa using x.2⟩,hx⟩
lemma wZ :
  Function.Injective (kK l r hl hr):=by
 rintro ⟨⟨x,hx⟩⟩ ⟨⟨y,hy⟩⟩ hq
 rcases xD l r hl hr _ _ hq with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
 ·exact congrArg _ (aa5 (congrArg Subtype.val h :))
 ·obtain rfl:x=0:=h1
  obtain rfl:y=0+(l+r):=by rw [zero_add]; exact h2
  exact Quot.sound .mk
 ·obtain rfl:y=0:=h2
  obtain rfl:x=0+(l+r):=by rw [zero_add]; exact h1
  exact (Quot.sound .mk).symm
lemma w0 :Function.Bijective (kK l r hl hr):=⟨wZ l r hl hr,vW l r hl hr⟩
def lU :Quot (AddCircle.EndpointIdent (l+r:ℝ) 0)≃ₜboundary:=
 Continuous.homeoOfEquivCompactToT2
  (f:=Equiv.ofBijective (kK l r hl hr) (w0 l r hl hr))
  (kK l r hl hr).continuous
@[simp]
lemma ahu (x:Set.Icc (0:ℝ) (0+(l+r))) :lU l r hl hr (Quot.mk _ x) = ll l r hl hr x:=rfl
def sL :
  AddCircle (l+r:ℝ)≃ₜboundary:=by
 letI:Fact (0 < (l+r:ℝ)):=⟨by positivity⟩
 exact
  (AddCircle.homeoIccQuot (l+r:ℝ) 0).trans
   (lU l r hl hr)
def k4:Circle≃ₜboundary:=
 (AddCircle.homeomorphCircle
   (by positivity:(l+r:ℝ)≠0)).symm.trans
  (sL l r hl hr)
end ai6
lemma p7 (l r:ℕ) (hl:0 < l) (hr:0 < r) (x:ℝ) (hx:x∈Set.Ico 0 (l+r:ℝ)) :sL l r hl hr (x:AddCircle (l+r:ℝ)) = fp l r hl hr
    ⟨x,⟨hx.1,hx.2.le⟩⟩:=by
 letI:Fact (0 < (l+r:ℝ)):=⟨by positivity⟩
 show lU l r hl hr (Quot.mk _ (Set.inclusion aq7 (AddCircle.equivIco (l+r:ℝ) 0 x)))=_;rw [AddCircle.equivIco,atD];exact congrArg (fp l r hl hr) (aa5 ((toIcoMod_eq_self Fact.out).2 (by simpa using hx)))
lemma ld (l r:ℕ) (hl:0 < l) (hr:0 < r) (x:ℝ) (hx:x∈Set.Ico 0 (l+r:ℝ)) :k4 l r hl hr (Circle.exp (2*Real.pi / (l+r)*x)) = fp l r hl hr
    ⟨x,⟨hx.1,hx.2.le⟩⟩:=by
 rw [show Circle.exp (2*Real.pi / (l+r)*x)=AddCircle.homeomorphCircle (by positivity:(l+r:ℝ)≠0) x by rw [anl,arZ]]
 simpa [k4] using p7 l r hl hr x hx
lemma rm (l r:ℕ) (hl:0 < l) (hr:0 < r) (x:ℝ) (hx:x∈Set.Icc 0 (l+r:ℝ)) :k4 l r hl hr (Circle.exp (2*Real.pi / (l+r)*x)) =
   fp l r hl hr ⟨x,hx⟩:=by
 rcases hx.2.eq_or_lt with h | h
 ·subst h;rw [show Circle.exp (2*Real.pi / (l+r)*(l+r))=Circle.exp (2*Real.pi / (l+r)*0) from aes.mpr ⟨1,by field_simp; ring⟩,ld l r hl hr 0 (by constructor<;>positivity)];exact zl l r hl hr
 ·exact ld l r hl hr x ⟨hx.1,h⟩
def ed {n:ℕ} (i:Fin n) (t:unitInterval) :
  Set.Icc (0:ℝ) n:=
 ⟨(i:ℝ)+(t:ℝ),by
  constructor
  ·exact add_nonneg (ajM i) t.property.1
  ·have hi:(i:ℝ)+1≤n:=by exact_mod_cast i.isLt
   linarith [t.property.2]⟩
def gI
  (l r:ℕ) (i:Fin (l+r)) (t:unitInterval) :
  Set.Icc (0:ℝ) ((l:ℝ)+r):=
 ⟨(i:ℝ)+(t:ℝ),by
  have h:=(ed i t).2
  change
   0≤(i:ℝ)+(t:ℝ) ∧
    (i:ℝ)+(t:ℝ)≤(l+r:ℕ) at h
  change
   0≤(i:ℝ)+(t:ℝ) ∧
    (i:ℝ)+(t:ℝ)≤(l:ℝ)+r
  simpa only [am8] using h⟩
def ee (l r:ℕ) (hl:0 < l) (hr:0 < r) :af (l+r)≃ₜsquare:=kJ (k4 l r hl hr)
lemma uQ (l r:ℕ) (hl:0 < l) (hr:0 < r) (x:ℝ) (hx:x∈Set.Icc 0 (l+r:ℝ)) :ee l r hl hr (af.bo (l+r) (Circle.exp (2*Real.pi / (l+r)*x))) =
   eK (fp l r hl hr ⟨x,hx⟩):=by rw [ee,gF,rm]
lemma kl (l r:ℕ) (hl:0 < l) (hr:0 < r) (i:Fin (l+r)) (t:unitInterval) :ee l r hl hr (af.side i t) = eK
    (fp l r hl hr (gI l r i t)):=(congrArg (ee l r hl hr) (congrArg (af.bo _) (congrArg Circle.exp (by simp [af.aP,gI]; ring)))).trans (uQ l r hl hr _ (gI l r i t).2)
lemma p8 (l:ℕ) (hl:0 < l) (i:Fin l) (t:unitInterval) :eK (d6 l hl (ed i t)) = d2 (bD l hl
     (af.side (Fin.castAdd 1 i) t)):=by show d2 (dQ l hl _)=_;rw [fL];exact congrArg _ (congrArg _ (congrArg (af.bo _) (congrArg Circle.exp (by simp [af.aP,ed]))))
lemma p9 (r:ℕ) (hr:0 < r) (i:Fin r) (t:unitInterval) :eK (ep r hr (ed i t)) = dH (bE r hr
     (af.side (i.addNat 1) t)):=by show dH (dR r hr _)=_;rw [fM];exact congrArg _ (congrArg _ (congrArg (af.bo _) (congrArg Circle.exp (by simp [af.aP,ed]; ring))))
lemma aaE (l r:ℕ) (hl:0 < l) (hr:0 < r) (i:Fin l) (t:unitInterval) :fp l r hl hr (gI l r (Fin.castAdd r i) t) = d6 l hl (ed i t):=hQ l r hl hr _ (ed i t).2.2
lemma zW (l r:ℕ) (hl:0 < l) (hr:0 < r) (i:Fin r) (t:unitInterval) :fp l r hl hr (gI l r (Fin.natAdd l i) t) =
   ep r hr (ed i t):=by
 have hx:(gI l r (Fin.natAdd l i) t).1=l+(i+t):=by simp [gI]; ring
 rcases (ed i t).2.1.eq_or_lt with h | h
 ·rw [show gI l r (Fin.natAdd l i) t=⟨l,by simp,by simp⟩ from aa5 (by rw [hx]; simp [ed] at h ⊢; linarith),ads,i0 l r hl hr]
  exact congrArg _ (aa5 h)
 ·rw [i1 l r hl hr _ (by rw [hx]; simp [ed] at h; linarith)]
  exact congrArg _ (aa5 (show _ - (l:ℝ)=(i:ℝ)+t by rw [hx]; ring))
lemma w1 (l r:ℕ) (hl:0 < l) (hr:0 < r) (i:Fin l) (t:unitInterval) :ee l r hl hr (af.side (Fin.castAdd r i) t) = d2 (bD l hl
     (af.side (Fin.castAdd 1 i) t)):=by rw [kl,aaE,p8]
lemma vX (l r:ℕ) (hl:0 < l) (hr:0 < r) (i:Fin r) (t:unitInterval) :ee l r hl hr (af.side (Fin.natAdd l i) t) = dH (bE r hr
     (af.side (i.addNat 1) t)):=by rw [kl,zW,p9]
@[simp]
lemma uR (l r:ℕ) (hl:0 < l) (hr:0 < r) (z:af (l+1)) :ie l r hl hr (@Quotient.mk'' (bU l r) (bb l r) (.inl z)) = d2 (bD l hl z):=rfl
@[simp]
lemma uS (l r:ℕ) (hl:0 < l) (hr:0 < r) (z:af (r+1)) :ie l r hl hr (@Quotient.mk'' (bU l r) (bb l r) (.inr z)) = dH (bE r hr z):=rfl
def c8 (l r:ℕ) (hl:0 < l) (hr:0 < r) :af (l+r)≃ₜcn l r:=
 (ee l r hl hr).trans
  (ie l r hl hr).symm
lemma rT (l r:ℕ) (hl:0 < l) (hr:0 < r) (i:Fin l) (t:unitInterval) :c8 l r hl hr (af.side (Fin.castAdd r i) t) = @Quotient.mk'' (bU l r) (bb l r)
    (.inl (af.side (Fin.castAdd 1 i) t)):=by apply (ie l r hl hr).injective;rw [c8,ac6,afk,uR,w1]
lemma rn (l r:ℕ) (hl:0 < l) (hr:0 < r) (i:Fin r) (t:unitInterval) :c8 l r hl hr (af.side (Fin.natAdd l i) t) = @Quotient.mk'' (bU l r) (bb l r)
    (.inr (af.side (i.addNat 1) t)):=by apply (ie l r hl hr).injective;rw [c8,ac6,afk,uS,vX]
end aJ
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
namespace aa
open av
namespace P2
lemma es (P:aa) (cut:ar P) :(P.boundary cut.face.face).length =
   cut.left.length+cut.right.length:=by obtain ⟨k,hk⟩:=cut.aW;have rb:=congrArg List.length hk;rw [List.length_rotate,List.length_append] at rb;exact (P.ji cut.face).symm.trans rb
def ez (P:aa) (cut:ar P) (ab:cut.face.orientation=false):ℕ:=
 Classical.choose (show
  (cut.left++cut.right).IsRotated
   (P.boundary cut.face.face) by have h:=cut.aW.symm;simpa [a0,ab] using h)
lemma lV (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :(cut.left++cut.right).rotate (ez P cut ab) = P.boundary cut.face.face:=
 aev (show
  (cut.left++cut.right).IsRotated
   (P.boundary cut.face.face) by have h:=cut.aW.symm;simpa [a0,ab] using h)
def aY (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (_hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) :Fin (cut.left.length+cut.right.length):=⟨(i.val+ez P cut ab) % (cut.left.length+cut.right.length),ari _ (Nat.add_pos_left hl _)⟩
@[simp]
lemma abv (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) :(aY P cut ab hl hr i).val = (i.val+ez P cut ab) % (cut.left.length+cut.right.length):=rfl
lemma oC (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) :Function.Injective
   (aY P cut ab hl hr):=by intro i j h;have:=am6 _ (congrArg Fin.val h :);rw [Nat.ModEq,←es,ais i.isLt,ais j.isLt] at this;exact af6 this
lemma nS
  (P:aa) (cut:ar P)
  (ab:cut.face.orientation=false)
  (hl:0 < cut.left.length) (hr:0 < cut.right.length) :
  Function.Surjective
   (aY P cut ab hl hr):=((ait
  (aY _ _ _ _ _)).2
   ⟨oC
     _ ..,
    by simp;exact es ..⟩).2
lemma lW (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) :(cut.left++cut.right)[(aY P cut ab hl hr i).val] =
   (P.boundary cut.face.face)[i.val]:=by
 have h:=congrArg (·[i.val]?) (lV P cut ab);have:=es P cut
 rw [asd (by simp; omega),amV (ari _ (by simp; omega)),
  amV i.isLt] at h
 exact Option.some.inj (by simpa using h)
def c3 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) :af (P.boundary cut.face.face).length ≃ₜ aJ.cn cut.left.length cut.right.length:=
 (af.fW (es P cut) (ez P cut ab)).trans
  (aJ.c8 cut.left.length cut.right.length hl hr)
lemma mg (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) (t:unitInterval) :c3 P cut ab hl hr (af.side i t) = aJ.c8 cut.left.length cut.right.length hl hr (af.side
     (aY P cut ab hl hr i) t):=by
 rw [c3,ac6];congr 1
 exact af.d5
  (es ..)
  (Nat.add_pos_left hl _) (ez ..) i t
def fb (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) (aH :(aY P cut ab hl hr i).val < cut.left.length) :Fin cut.left.length:=⟨(aY P cut ab hl hr i).val,aH⟩
@[simp]
lemma ajl (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) (aH :(aY P cut ab hl hr i).val < cut.left.length) :(fb P cut ab hl hr i aH).val = (aY P cut ab hl hr i).val:=rfl
def eQ
  (P:aa) (cut:ar P)
  (ab:cut.face.orientation=false)
  (hl:0 < cut.left.length) (hr:0 < cut.right.length)
  (i:Fin (P.boundary cut.face.face).length)
  (jj :
   cut.left.length ≤
    (aY P cut ab hl hr i).val) :
  Fin cut.right.length:=
 ⟨(aY P cut ab hl hr i).val -
   cut.left.length,
  by have hbound:=(aY P cut ab hl hr i).isLt;omega⟩
@[simp]
lemma qX (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) (jj :cut.left.length ≤ (aY P cut ab hl hr i).val) :(eQ P cut ab hl hr i jj).val = (aY P cut ab hl hr i).val - cut.left.length:=rfl
lemma w2 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) (aH :(aY P cut ab hl hr i).val < cut.left.length) :cut.left.get (fb P cut ab hl hr i aH) =
   (P.boundary cut.face.face).get i:=by
 change cut.left[(aY _ _ _ _ _ i).val] =
  (P.boundary cut.face.face)[i.val]
 rw [←lW _ _ _ _ _ i];exact (avR aH).symm
lemma vm (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) (jj :cut.left.length ≤ (aY P cut ab hl hr i).val) :cut.right.get (eQ P cut ab hl hr i jj) =
   (P.boundary cut.face.face).get i:=by
 change cut.right[(aY _ _ _ _ _ i).val - cut.left.length] =
  (P.boundary cut.face.face)[i.val]
 rw [←lW _ _ _ _ _ i];exact (List.getElem_append_right jj).symm
lemma kw (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) (t:unitInterval) (aH :(aY P cut ab hl hr i).val < cut.left.length) :c3 P cut ab hl hr (af.side i t) = @Quotient.mk'' (aJ.bU cut.left.length cut.right.length) (aJ.bb cut.left.length cut.right.length) (.inl (af.side (Fin.castAdd 1
       (fb P cut ab hl hr i aH)) t)):=by
 rw [mg,show aY _ _ _ _ _ i =
  Fin.castAdd _ (fb _ _ _ _ _ i aH) from rfl,
  aJ.rT]
lemma jB (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) (t:unitInterval) (jj :cut.left.length ≤ (aY P cut ab hl hr i).val) :c3 P cut ab hl hr (af.side i t) = @Quotient.mk'' (aJ.bU cut.left.length cut.right.length) (aJ.bb cut.left.length cut.right.length) (.inr (af.side
      ((eQ P cut ab hl hr i jj).addNat 1) t)):=by
 rw [mg,show aY _ _ _ _ _ i =
  Fin.natAdd _ (eQ _ _ _ _ _ i jj) from
   af6 (by simp only [Fin.val_natAdd,qX]; omega),
  aJ.rn]
lemma cB (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :((split P cut).boundary (a8 P cut cut.face.face)).length =
   cut.left.length+1:=by
 calc
  ((split ..).boundary (a8 _ _ cut.face.face)).length =
    (c1 ..).length:=congrArg List.length (c5 ..)
  _=cut.left.length+1:=by rw [dP P cut ab];simp [a1]
lemma cM (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :((split P cut).boundary (bf P cut)).length =
   cut.right.length+1:=by
 calc
  ((split ..).boundary (bf ..)).length =
    (ei ..).length:=congrArg List.length (cx ..)
  _=cut.right.length+1:=by rw [cG P cut ab];simp [a1]
def qY
  (P:aa) (cut:ar P)
  (ab:cut.face.orientation=false) :
  Fin ((split P cut).boundary
   (a8 P cut cut.face.face)).length:=
 ⟨cut.left.length,by
  rw [cB P cut ab];omega⟩
@[simp]
lemma ahv (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :(qY P cut ab).val = cut.left.length:=rfl
def tI
  (P:aa) (cut:ar P)
  (ab:cut.face.orientation=false) :
  Fin ((split P cut).boundary (bf P cut)).length:=
 ⟨0,by
  rw [cM P cut ab];omega⟩
@[simp]
lemma aiy (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :(tI P cut ab).val=0:=rfl
def bF (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :(split P cut).an:=⟨a8 P cut cut.face.face,qY P cut ab⟩
def b3 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :(split P cut).an:=⟨bf P cut,tI P cut ab⟩
lemma t9
  (P:aa) (cut:ar P)
  (ab:cut.face.orientation=false) :
  (c1 P cut).get
    ⟨cut.left.length,by
     rw [dP P cut ab];unfold a1;simp⟩ =
   .pos (aT P):=by
 rw [arN
  (dP P cut ab)]
 simp [a1]
lemma vY
  (P:aa) (cut:ar P)
  (ab:cut.face.orientation=false) :
  (ei P cut).get
    ⟨0,by
     rw [cG P cut ab];simp⟩ =
   .neg (aT P):=by
 rw [arN
  (cG P cut ab)]
 rfl
@[simp]
lemma lX
  (P:aa) (cut:ar P)
  (ab:cut.face.orientation=false) :
  (bF P cut ab).bg =
   .pos (aT P):=by rw [bF,an.vz,arN (c5 ..)];exact t9 P cut ab
@[simp]
lemma m2
  (P:aa) (cut:ar P)
  (ab:cut.face.orientation=false) :
  (b3 P cut ab).bg =
   .neg (aT P):=by rw [b3,an.vz,arN (cx ..)];exact vY P cut ab
@[simp]
lemma dV (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :(bF P cut ab).edge = aT P:=congrArg aB (lX ..)
@[simp]
lemma gX (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :(b3 P cut ab).edge = aT P:=congrArg aB (m2 ..)
lemma kL (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :bF P cut ab ≠
   b3 P cut ab:=by intro h;have a3:=congrArg Sigma.fst h;have qt:=congrArg Fin.val a3;change cut.face.face.val=P.faces.length at qt;exact (Nat.ne_of_lt cut.face.face.isLt) qt
lemma mv (P:aa) (cut:ar P) :
  ¬(split P cut).bu (aT P):=by unfold bu;rw [nv];norm_num
def kM (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :
  (split P cut).ao where
 source:=bF P cut ab
 target:=b3 P cut ab
 bB:=kL P cut ab
 bL:=by rw [dV];exact mv P cut
 ca:=by rw [gX];exact mv P cut
 direction:=.opposite
 compatible:=by rw [m2,lX];rfl
@[simp]
lemma aiz (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :(kM P cut ab).source = bF P cut ab:=rfl
@[simp]
lemma aiA (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :(kM P cut ab).target = b3 P cut ab:=rfl
@[simp]
lemma ahw (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :(kM P cut ab).direction=.opposite:=rfl
def br (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :af (cut.left.length+1) ≃ₜ af ((split P cut).boundary (a8 P cut cut.face.face)).length:=
 af.fW
  (cB P cut ab).symm 0
def bI (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :af (cut.right.length+1) ≃ₜ af ((split P cut).boundary (bf P cut)).length:=
 af.fW
  (cM P cut ab).symm 0
def c4
  (P:aa) (cut:ar P)
  (ab:cut.face.orientation=false)
  (i:Fin (cut.left.length+1)) :
  Fin ((split P cut).boundary
   (a8 P cut cut.face.face)).length:=
 ⟨i.val,by
  rw [cB P cut ab];exact i.isLt⟩
def bX
  (P:aa) (cut:ar P)
  (ab:cut.face.orientation=false)
  (i:Fin (cut.right.length+1)) :
  Fin ((split P cut).boundary (bf P cut)).length:=
 ⟨i.val,by
  rw [cM P cut ab];exact i.isLt⟩
@[simp]
lemma kN (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (i:Fin (cut.left.length+1)) (t:unitInterval) :br P cut ab (af.side i t) = af.side
    (c4 P cut ab i) t:=by
 rw [br]
 have qu :
   0 <
    ((split ..).boundary
     (a8 P cut cut.face.face)).length:=by rw [cB P cut ab];omega
 rw [af.d5 (cB P cut ab).symm qu 0 i t];congr 2;apply af6;simp only [c4];apply ais;rw [cB P cut ab];simpa using i.isLt
@[simp]
lemma iG (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (i:Fin (cut.right.length+1)) (t:unitInterval) :bI P cut ab (af.side i t) = af.side
    (bX P cut ab i) t:=by
 rw [bI]
 have qu :
   0 < ((split ..).boundary (bf P cut)).length:=by rw [cM P cut ab];omega
 rw [af.d5 (cM P cut ab).symm qu 0 i t];congr 2;apply af6;simp only [bX];apply ais;rw [cM P cut ab];simpa using i.isLt
def hE (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :aJ.bU cut.left.length cut.right.length → (split P cut).aF:=
 Sum.elim
  (fun z=>⟨a8 P cut cut.face.face,br P cut ab z⟩)
  (fun z=>⟨bf P cut,bI P cut ab z⟩)
lemma ua (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :
  Continuous (hE P cut ab):=by
 apply Continuous.sumElim
 ·change Continuous (fun z=>(⟨a8 _ _ cut.face.face,br _ _ _ z⟩ :(split ..).aF))
  exact continuous_sigmaMk.comp
   (br ..).continuous
 ·change Continuous (fun z=>(⟨bf ..,bI _ _ _ z⟩ :(split ..).aF))
  exact continuous_sigmaMk.comp
   (bI ..).continuous
@[simp]
lemma zm (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (z:af (cut.left.length+1)) :hE P cut ab (.inl z) = ⟨a8 P cut cut.face.face,br P cut ab z⟩:=rfl
@[simp]
lemma qi (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (z:af (cut.right.length+1)) :hE P cut ab (.inr z) = ⟨bf P cut,bI P cut ab z⟩:=rfl
def dn (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (ah:P.ag) :aJ.bU cut.left.length cut.right.length → (split P cut).aI (aN P cut ah):=
 (split P cut).bj (aN P cut ah) ∘
  hE P cut ab
lemma vZ (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (ah:P.ag) :Continuous (dn P cut ab ah):=
 ((split ..).gy (aN _ _ ah)).comp
  (ua ..)
lemma jN (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (t:unitInterval) :hE P cut ab (.inl (af.side (Fin.last cut.left.length) t)) = ((split P cut).aX
    (bF P cut ab)).point t:=by
 rw [zm,kN];apply av5
 ·rfl
 ·apply heq_of_eq;congr 2
lemma jO (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (t:unitInterval) :hE P cut ab (.inr (af.side (0:Fin (cut.right.length+1)) t)) = ((split P cut).aX
    (b3 P cut ab)).point t:=by
 rw [qi,iG];apply av5
 ·rfl
 ·apply heq_of_eq;congr 2
lemma v3 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (ah:P.ag) (t:unitInterval) :dn P cut ab ah (.inl (af.side (Fin.last cut.left.length) t)) = dn P cut ab ah (.inr (af.side (0:Fin (cut.right.length+1))
      (unitInterval.symm t))):=by
 simp only [dn,aoH];rw [jN,jO]
 simpa [kM,aO.bY.parameter,aO.cF.fA] using
  (split ..).fH
   (aN _ _ ah)
   (kM ..) t
lemma o7 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (ah:P.ag) {x y:aJ.bU cut.left.length cut.right.length} (cb :Relation.EqvGen (aJ.aR cut.left.length cut.right.length) x y) :dn P cut ab ah x =
   dn P cut ab ah y:=by
 induction cb with
 | rel _ _ h=>
   cases h with
   | glue t=>
     exact v3
      _ _ _ _ t
 | refl=>rfl
 | symm _ _ _ ih=>exact ih.symm
 | trans _ _ _ _ _ qT qU=>exact qT.trans qU
def d7 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (ah:P.ag) :aJ.cn cut.left.length cut.right.length → (split P cut).aI (aN P cut ah):=
 Quotient.lift
  (dn P cut ab ah)
  (fun _ _ cb=>o7 P cut ab ah cb)
lemma m4 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (ah:P.ag) :Continuous (d7 P cut ab ah):=
 (vZ ..).quotient_lift
  (fun _ _ cb=>o7 _ _ _ _ cb)
@[simp]
lemma gD (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (ah:P.ag) (x:aJ.bU cut.left.length cut.right.length) :d7 P cut ab ah (@Quotient.mk'' (aJ.bU cut.left.length cut.right.length) (aJ.bb cut.left.length cut.right.length) x) = dn P cut ab ah x:=rfl
def fx (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :af (P.boundary cut.face.face).length → (split P cut).aI (aN P cut ah):=
 d7 P cut ab ah ∘
  c3 P cut ab hl hr
lemma ub (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :Continuous (fx P cut ab hl hr ah):=
 (m4 ..).comp
  (c3 _ ..).continuous
lemma uc (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (i:Fin (P.boundary cut.face.face).length) (t:unitInterval) (aH :(aY P cut ab hl hr i).val < cut.left.length) :fx P cut ab hl hr ah (af.side i t) = (split P cut).bj (aN P cut ah) ⟨a8 P cut cut.face.face,af.side (c4 P cut ab (Fin.castAdd 1 (fb
         P cut ab hl hr i aH))) t⟩:=by rw [fx,aoH,kw _ _ _ _ _ i t aH];rw [gD];simp [dn]
lemma ro (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (i:Fin (P.boundary cut.face.face).length) (t:unitInterval) (jj :cut.left.length ≤ (aY P cut ab hl hr i).val) :fx P cut ab hl hr ah (af.side i t) = (split P cut).bj (aN P cut ah) ⟨bf P cut,af.side (bX P cut ab ((eQ
        P cut ab hl hr i jj).addNat 1)) t⟩:=by rw [fx,aoH,jB _ _ _ _ _ i t jj];rw [gD];simp [dn]
lemma d0 (P:aa) (cut:ar P) {f:P.Face} (a3:f≠cut.face.face) :((split P cut).boundary (a8 P cut f)).length =
   (P.boundary f).length:=by
 calc
  ((split ..).boundary (a8 _ _ f)).length =
    (a1 (P.boundary f)).length:=
   congrArg List.length
    (cH _ _ a3)
  _=(P.boundary f).length:=by simp [a1]
def eR (P:aa) (cut:ar P) {f:P.Face} (a3:f≠cut.face.face) :af (P.boundary f).length ≃ₜ af ((split P cut).boundary (a8 P cut f)).length:=
 af.fW
  (d0 P cut a3).symm 0
def eh
  (P:aa) (cut:ar P)
  {f:P.Face} (a3:f≠cut.face.face)
  (i:Fin (P.boundary f).length) :
  Fin ((split P cut).boundary (a8 P cut f)).length:=
 ⟨i.val,by
  rw [d0 P cut a3];exact i.isLt⟩
@[simp]
lemma jC (P:aa) (cut:ar P) {f:P.Face} (a3:f≠cut.face.face) (i:Fin (P.boundary f).length) (t:unitInterval) :eR P cut a3 (af.side i t) =
   af.side (eh P cut a3 i) t:=by
 rw [eR]
 have qu :
   0 < ((split ..).boundary (a8 P cut f)).length:=by rw [d0 _ _ a3];exact avH i.isLt
 rw [af.d5 (d0 _ _ a3).symm qu 0 i t];congr 2;apply af6;simp only [eh];apply ais;rw [d0 _ _ a3];exact i.isLt
def gw (P:aa) (cut:ar P) {f:P.Face} (a3:f≠cut.face.face) (ah:P.ag) :af (P.boundary f).length → (split P cut).aI (aN P cut ah):=
 fun z=>
  (split P cut).bj (aN P cut ah)
   ⟨a8 P cut f,eR P cut a3 z⟩
lemma qZ (P:aa) (cut:ar P) {f:P.Face} (a3:f≠cut.face.face) (ah:P.ag) :Continuous (gw P cut a3 ah):=
 ((split ..).gy (aN _ _ ah)).comp
  (continuous_sigmaMk.comp (eR _ _ a3).continuous)
def mh (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (f:P.Face) :af (P.boundary f).length → (split P cut).aI
    (aN P cut ah):=by
 classical
 by_cases a3:f=cut.face.face
 ·subst f
  exact fx
   P cut ab hl hr ah
 ·exact gw P cut a3 ah
lemma zX (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (f:P.Face) :Continuous (mh
   P cut ab hl hr ah f):=by
 by_cases a3:f=cut.face.face
 ·subst f
  simpa [mh] using
   ub
    _ ..
 ·simpa [mh,a3] using
   qZ _ _ a3 _
def dW (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :P.aF → (split P cut).aI (aN P cut ah):=
 fun x=>mh
  P cut ab hl hr ah x.1 x.2
lemma aaF (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :Continuous (dW
   P cut ab hl hr ah):=by
 apply continuous_sigma
 exact zX
  _ _ _ _ _ _
@[simp]
lemma k5 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (z:af (P.boundary cut.face.face).length) :dW P cut ab hl hr ah ⟨cut.face.face,z⟩ = fx
    P cut ab hl hr ah z:=by
 simp [dW,mh]
@[simp]
lemma n4 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) {f:P.Face} (a3:f≠cut.face.face) (z:af (P.boundary f).length) :dW P cut ab hl hr ah ⟨f,z⟩ =
   gw P cut a3 ah z:=by
 simp [dW,mh,a3]
lemma ud (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (i:Fin (P.boundary cut.face.face).length) (t:unitInterval) (aH :(aY P cut ab hl hr i).val < cut.left.length) :dW P cut ab hl hr ah ⟨cut.face.face,af.side i t⟩ = (split P cut).bj (aN P cut ah) ⟨a8 P cut cut.face.face,af.side (c4 P cut ab (Fin.castAdd 1 (fb
         P cut ab hl hr i aH))) t⟩:=by rw [k5,uc _ _ _ _ _ _ i t aH]
lemma rp (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (i:Fin (P.boundary cut.face.face).length) (t:unitInterval) (jj :cut.left.length ≤ (aY P cut ab hl hr i).val) :dW P cut ab hl hr ah ⟨cut.face.face,af.side i t⟩ = (split P cut).bj (aN P cut ah) ⟨bf P cut,af.side (bX P cut ab ((eQ
        P cut ab hl hr i jj).addNat 1)) t⟩:=by rw [k5,ro _ _ _ _ _ _ i t jj]
lemma yu (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) {f:P.Face} (a3:f≠cut.face.face) (i:Fin (P.boundary f).length) (t:unitInterval) :dW P cut ab hl hr ah ⟨f,af.side i t⟩ = (split P cut).bj (aN P cut ah) ⟨a8 P cut f,af.side
      (eh P cut a3 i) t⟩:=by rw [n4 _ _ _ _ _ _ a3,gw,jC]
lemma aaj (P:aa) (cut:ar P) :
  Function.Injective (a8 P cut):=by
 intro f g bJ
 have hcast :
   f.castSucc=g.castSucc:=(aC ..).injective bJ
 exact aj3 _ hcast
lemma qE (P:aa) (cut:ar P) (f:P.Face) :
  a8 P cut f≠bf P cut:=by
 intro h
 have akc :
   f.castSucc=Fin.last P.faces.length:=(aC ..).injective h
 have qt:=congrArg Fin.val akc;exact (Nat.ne_of_lt f.isLt) qt
def bR (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (o:P.an) :
  (split P cut).an:=by
 classical
 rcases o with ⟨f,i⟩
 by_cases a3:f=cut.face.face
 ·subst f
  by_cases aH :
    (aY P cut ab hl hr i).val < cut.left.length
  ·exact
    ⟨a8 P cut cut.face.face,c4 P cut ab (Fin.castAdd 1 (fb P cut ab hl hr i aH))⟩
  ·exact
    ⟨bf P cut,bX P cut ab ((eQ P cut ab hl hr i (Nat.le_of_not_gt aH)).addNat 1)⟩
 ·exact
   ⟨a8 P cut f,eh P cut a3 i⟩
lemma di (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) (aH :(aY P cut ab hl hr i).val < cut.left.length) :bR P cut ab hl hr ⟨cut.face.face,i⟩ = ⟨a8 P cut cut.face.face,c4 P cut ab (Fin.castAdd 1 (fb
       P cut ab hl hr i aH))⟩:=by
 change
  (i.val+ez ..) %
    (cut.left.length+cut.right.length) <
   cut.left.length at aH
 simp [bR,aH]
lemma cO (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) (aH :¬(aY P cut ab hl hr i).val < cut.left.length) :bR P cut ab hl hr ⟨cut.face.face,i⟩ = ⟨bf P cut,bX P cut ab ((eQ P cut ab hl hr i
       (Nat.le_of_not_gt aH)).addNat 1)⟩:=by
 change
  ¬(i.val+ez ..) %
    (cut.left.length+cut.right.length) <
   cut.left.length at aH
 simp [bR,aH]
lemma dG (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) {f:P.Face} (a3:f≠cut.face.face) (i:Fin (P.boundary f).length) :bR P cut ab hl hr ⟨f,i⟩ =
   ⟨a8 P cut f,eh P cut a3 i⟩:=by
 simp [bR,a3]
lemma o8 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (o:P.an) (t:unitInterval) :dW P cut ab hl hr ah ((P.aX o).point t) = (split P cut).bj (aN P cut ah) (((split P cut).aX (bR
      P cut ab hl hr o)).point t):=by
 rcases o with ⟨f,i⟩;by_cases a3:f=cut.face.face
 ·subst f;by_cases aH:(aY P cut ab hl hr i).val < cut.left.length
  ·rw [di _ _ _ _ _ i aH];convert ud _ _ _ _ _ _ i t aH using 1<;>rfl
  ·rw [cO _ _ _ _ _ i aH]
   convert rp _ _ _ _ _ _ i t (by omega)
    using 1<;>rfl
 ·rw [dG _ _ _ _ _ a3 i];convert yu _ _ _ _ _ _ a3 i t using 1<;>rfl
lemma ig (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (o:P.an) :(bR P cut ab hl hr o).bg =
   P1.dJ o.bg:=by
 rcases o with ⟨f,i⟩;rcases eq_or_ne f cut.face.face with rfl | a3
 ·by_cases aH:(aY P cut ab hl hr i).val < cut.left.length
  ·rw [di _ _ _ _ _ i aH,an.vz,
    af2,amW (c5 ..)]
   erw [amW (dP P cut ab),
    avR (by simpa [a1,c4] using aH),aqY]
   exact congrArg P1.dJ (w2 _ _ _ _ _ i aH)
  ·rw [cO _ _ _ _ _ i aH,an.vz,
    af2,amW (cx ..)]
   erw [amW (cG P cut ab),List.getElem_cons_succ,aqY];exact congrArg P1.dJ (vm _ _ _ _ _ i (by omega))
 ·rw [dG _ _ _ _ _ a3 i,an.vz,
   af2,amW (cH _ _ a3)]
  erw [aqY];rfl
lemma jV (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (o:P.an) :(bR P cut ab hl hr o).edge =
   o.edge.castSucc:=by rw [an.edge,ig];exact P1.nX o.bg
lemma v5 (P : aa) (cut : ar P) (ab : cut.face.orientation=false) (hl : 0 < cut.left.length) (hr : 0 < cut.right.length) :Function.Injective
      (bR P cut ab hl hr) := by
  rintro ⟨f, i⟩ ⟨g, j⟩ h
  have hR := qE P cut
  have hR' := fun f => (hR f).symm
  have hO := aaj P cut
  rcases eq_or_ne f cut.face.face with rfl | hf <;> rcases eq_or_ne g cut.face.face with rfl | hg
  on_goal 4 => simp only [dG _ _ _ _ _ hf, dG _ _ _ _ _ hg] at h
  on_goal 3 => by_cases hj : (aY P cut ab hl hr j).val < cut.left.length <;>
    simp only [di, cO, hj,dG _ _ _ _ _ hf, not_false_eq_true] at h
  on_goal 2 => by_cases hi : (aY P cut ab hl hr i).val < cut.left.length <;>
    simp only [di, cO, hi,dG _ _ _ _ _ hg, not_false_eq_true] at h
  on_goal 1 => have hI := @oC P cut ab hl hr i j
               by_cases hi : (aY P cut ab hl hr i).val < cut.left.length <;>
               by_cases hj : (aY P cut ab hl hr j).val < cut.left.length <;>
               simp only [di, cO, hi, hj,not_false_eq_true] at h
  all_goals
    have h1 := congrArg Sigma.fst h
    have h2 := congrArg (fun o : (split ..).an => o.2.val) h
    simp [hO.eq_iff, hR, hR'] at h1
  all_goals try subst h1
  all_goals try contradiction
  all_goals simp
  all_goals try (apply hI; clear hI)
  all_goals ext; simp only [abv] at *
  all_goals simp_all [c4, bX, eh]
  exact (tsub_left_inj (not_lt.1 hi) (not_lt.1 hj)).1 h
def g8 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (pairing:P.ao) :
  (split P cut).ao where
 source:=
  bR
   P cut ab hl hr pairing.source
 target:=
  bR
   P cut ab hl hr pairing.target
 bB:=by
  intro h
  exact pairing.bB
   (v5 P cut ab hl hr h)
 bL:=by rw [jV];intro sh;apply pairing.bL;unfold bu at sh ⊢;rw [ds P cut];exact sh
 ca:=by rw [jV];intro sh;apply pairing.ca;unfold bu at sh ⊢;rw [ds P cut];exact sh
 direction:=pairing.direction
 compatible:=by
  cases f3:pairing.direction with
  | same=>
    have ba:=pairing.compatible;rw [f3] at ba
    change
     (bR P cut ab hl hr pairing.target).bg =
     (bR P cut ab hl hr pairing.source).bg
    rw [ig,ig]
    change
     P1.dJ pairing.target.bg =
      P1.dJ pairing.source.bg
    exact congrArg P1.dJ ba
  | opposite=>
    have ba:=pairing.compatible;rw [f3] at ba
    change
     (bR P cut ab hl hr pairing.target).bg =
     (bR P cut ab hl hr pairing.source).bg.flip
    rw [ig,ig]
    change
     P1.dJ pairing.target.bg =
      (P1.dJ pairing.source.bg).flip
    rw [←P2.aaf];exact congrArg P1.dJ ba
@[simp]
lemma ajm (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (pairing:P.ao) :(g8 P cut ab hl hr pairing).source = bR P cut ab hl hr pairing.source:=rfl
@[simp]
lemma ajn (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (pairing:P.ao) :(g8 P cut ab hl hr pairing).target = bR P cut ab hl hr pairing.target:=rfl
@[simp]
lemma aic (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (pairing:P.ao) :(g8 P cut ab hl hr pairing).direction = pairing.direction:=rfl
lemma aaG (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (pairing:P.ao) (t:unitInterval) :dW P cut ab hl hr ah (pairing.aw.source.point t) = dW P cut ab hl hr ah (pairing.aw.target.point
     (pairing.aw.parameter t)):=by
 rw [ao.j3,ao.j4,o8,o8]
 simpa [g8,aO.bY.parameter] using
  (split ..).fH
   (aN _ _ ah)
   (g8 _ _ _ _ _ pairing) t
lemma tJ (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) {x y:P.aF} (cb:P.a6 ah x y) :dW P cut ab hl hr ah x =
   dW P cut ab hl hr ah y:=by
 change Relation.EqvGen
  (aO.Generator (P.bS _)) x y at cb
 induction cb with
 | rel _ _ kH=>
   cases kH with
   | glue aw jY t=>
     rcases jY with ⟨pairing,rfl⟩
     exact aaG
      _ _ _ _ _ _ pairing t
 | refl=>rfl
 | symm _ _ _ ih=>exact ih.symm
 | trans _ _ _ _ _ qT qU=>exact qT.trans qU
def cC (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :aJ.cn cut.left.length cut.right.length → P.aI ah:=
 fun q=>
  P.bj ah
   ⟨cut.face.face,(c3 P cut ab hl hr).symm q⟩
lemma lY (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :Continuous (cC P cut ab hl hr ah):=
 (P.gy _).comp
  (continuous_sigmaMk.comp (c3 _ ..).symm.continuous)
@[simp]
lemma iv (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (z:af (P.boundary cut.face.face).length) :cC P cut ab hl hr ah (c3 P cut ab hl hr z) =
   P.bj ah ⟨cut.face.face,z⟩:=by simp [cC]
def el (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :af ((split P cut).boundary (a8 P cut cut.face.face)).length → aJ.cn cut.left.length cut.right.length:=
 fun z=>
  @Quotient.mk''
   (aJ.bU cut.left.length cut.right.length)
   (aJ.bb cut.left.length cut.right.length)
   (.inl ((br P cut ab).symm z))
lemma kO (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :Continuous (el P cut ab):=
 continuous_quotient_mk'.comp
  (continuous_inl.comp (br _ ..).symm.continuous)
def fq (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :af ((split P cut).boundary (bf P cut)).length → aJ.cn cut.left.length cut.right.length:=
 fun z=>
  @Quotient.mk''
   (aJ.bU cut.left.length cut.right.length)
   (aJ.bb cut.left.length cut.right.length)
   (.inr ((bI P cut ab).symm z))
lemma lu (P:aa) (cut:ar P) (ab:cut.face.orientation=false) :Continuous (fq P cut ab):=
 continuous_quotient_mk'.comp
  (continuous_inr.comp (bI _ ..).symm.continuous)
@[simp]
lemma afI (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (z:af (cut.left.length+1)) :el P cut ab (br P cut ab z) = @Quotient.mk'' (aJ.bU cut.left.length cut.right.length) (aJ.bb cut.left.length cut.right.length)
    (.inl z):=by simp [el]
@[simp]
lemma agC (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (z:af (cut.right.length+1)) :fq P cut ab (bI P cut ab z) = @Quotient.mk'' (aJ.bU cut.left.length cut.right.length) (aJ.bb cut.left.length cut.right.length)
    (.inr z):=by simp [fq]
def f9 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :af ((split P cut).boundary (a8 P cut cut.face.face)).length → P.aI ah:=
 cC
   P cut ab hl hr ah ∘
  el P cut ab
lemma pX (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :Continuous (f9 P cut ab hl hr ah):=
 (lY _ ..).comp
  (kO _ ..)
def eH (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :af ((split P cut).boundary (bf P cut)).length → P.aI ah:=
 cC
   P cut ab hl hr ah ∘
  fq P cut ab
lemma q0 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :Continuous (eH P cut ab hl hr ah):=
 (lY _ ..).comp
  (lu _ ..)
def i2 (P:aa) (cut:ar P) {f:P.Face} (a3:f≠cut.face.face) (ah:P.ag) :af ((split P cut).boundary (a8 P cut f)).length → P.aI ah:=
 fun z=>
  P.bj ah
   ⟨f,(eR P cut a3).symm z⟩
lemma o9 (P:aa) (cut:ar P) {f:P.Face} (a3:f≠cut.face.face) (ah:P.ag) :Continuous (i2 P cut a3 ah):=
 (P.gy _).comp
  (continuous_sigmaMk.comp (eR _ _ a3).symm.continuous)
@[simp]
lemma abw (P:aa) (cut:ar P) {f:P.Face} (a3:f≠cut.face.face) (ah:P.ag) (z:af (P.boundary f).length) :i2 P cut a3 ah (eR P cut a3 z) =
   P.bj ah ⟨f,z⟩:=by simp [i2]
def dX (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (f:P.Face) :af ((split P cut).boundary (a8 P cut f)).length →
   P.aI ah:=by
 classical
 by_cases a3:f=cut.face.face
 ·subst f
  exact f9
   P cut ab hl hr ah
 ·exact i2 P cut a3 ah
lemma vn (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (f:P.Face) :Continuous (dX
   P cut ab hl hr ah f):=by
 by_cases a3:f=cut.face.face
 ·subst f
  simpa [dX] using
   pX
    _ ..
 ·simpa [dX,a3] using
   o9 _ _ a3 _
def km (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (j:Fin (P.faces.length+1)) :af ((split P cut).boundary (aC P cut j)).length → P.aI ah:=
 Fin.lastCases
  (eH P cut ab hl hr ah)
  (fun f=>dX P cut ab hl hr ah f)
  j
@[simp]
lemma oD (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :km P cut ab hl hr ah (Fin.last P.faces.length) = eH P cut ab hl hr ah:=Fin.lastCases_last
@[simp]
lemma mG (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (f:P.Face) :km P cut ab hl hr ah f.castSucc = dX P cut ab hl hr ah f:=awb f
lemma sM (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (j:Fin (P.faces.length+1)) :Continuous (km
   P cut ab hl hr ah j):=by
 induction j using Fin.lastCases with
 | last=>
   rw [oD]
   exact q0
    _ ..
 | cast f=>
   rw [mG]
   exact vn
    _ _ _ _ _ _ f
def kd (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (q:(split P cut).Face) :af ((split P cut).boundary q).length →
   P.aI ah:=by
 let j:=(aC P cut).symm q;have hq:aC P cut j=q:=(aC P cut).apply_symm_apply q
 exact hq▸km
  P cut ab hl hr ah j
lemma xE (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (q:(split P cut).Face) :Continuous (kd
   P cut ab hl hr ah q):=by
 let j:=(aC ..).symm q;have hq:=(aC ..).apply_symm_apply q;cases hq
 exact sM
  _ _ _ _ _ _ j
@[simp]
lemma ai7 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (f:P.Face) :kd P cut ab hl hr ah (a8 P cut f) = dX
    P cut ab hl hr ah f:=by
 unfold kd;dsimp only
 have hj :
   (aC ..).symm (a8 _ _ f)=f.castSucc:=(aC P cut).symm_apply_eq.mpr rfl
 cases hj
 exact mG
  _ _ _ _ _ _ f
@[simp]
lemma aid (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :kd P cut ab hl hr ah (bf P cut) = eH
    P cut ab hl hr ah:=by
 unfold kd;dsimp only
 have hj :
   (aC ..).symm (bf ..) =
    Fin.last P.faces.length:=(aC P cut).symm_apply_eq.mpr rfl
 cases hj
 exact oD
  _ ..
def b1 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :(split P cut).aF → P.aI ah:=
 fun x=>kd
  P cut ab hl hr ah x.1 x.2
lemma yv (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :Continuous (b1
   P cut ab hl hr ah):=by
 apply continuous_sigma
 exact xE
  _ _ _ _ _ _
@[simp]
lemma kn (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (f:P.Face) (z:af ((split P cut).boundary (a8 P cut f)).length) :b1 P cut ab hl hr ah ⟨a8 P cut f,z⟩ = dX
    P cut ab hl hr ah f z:=by simp [b1]
@[simp]
lemma qj (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (z:af ((split P cut).boundary (bf P cut)).length) :b1 P cut ab hl hr ah ⟨bf P cut,z⟩ = eH
    P cut ab hl hr ah z:=by simp [b1]
@[simp]
lemma oE (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :dX P cut ab hl hr ah cut.face.face = f9
    P cut ab hl hr ah:=by
 simp [dX]
@[simp]
lemma oF (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) {f:P.Face} (a3:f≠cut.face.face) :dX P cut ab hl hr ah f =
   i2 P cut a3 ah:=by
 simp [dX,a3]
@[simp]
lemma rU (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (z:af (cut.left.length+1)) :f9 P cut ab hl hr ah (br P cut ab z) = cC P cut ab hl hr ah (@Quotient.mk'' (aJ.bU cut.left.length cut.right.length) (aJ.bb cut.left.length cut.right.length)
     (.inl z)):=by simp [f9]
@[simp] theorem ue
  (P:aa) (cut:ar P)
  (ab:cut.face.orientation=false)
  (hl:0 < cut.left.length) (hr:0 < cut.right.length)
  (ah:P.ag)
  (z:af (cut.right.length+1)) :
  eH
    P cut ab hl hr ah
    (bI P cut ab z) =
   cC
    P cut ab hl hr ah
    (@Quotient.mk'' (aJ.bU cut.left.length cut.right.length) (aJ.bb cut.left.length cut.right.length)
     (.inr z)):=by simp [eH]
lemma nB (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) {f:P.Face} (a3:f≠cut.face.face) (z:af (P.boundary f).length) :b1 P cut ab hl hr ah ⟨a8 P cut f,eR P cut a3 z⟩ =
   P.bj ah ⟨f,z⟩:=by rw [kn,oF _ _ _ _ _ _ a3,abw]
lemma iH (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (z:af (cut.left.length+1)) :b1 P cut ab hl hr ah ⟨a8 P cut cut.face.face,br P cut ab z⟩ = cC P cut ab hl hr ah (@Quotient.mk'' (aJ.bU cut.left.length cut.right.length) (aJ.bb cut.left.length cut.right.length)
     (.inl z)):=by rw [kn,oE,rU]
lemma jx (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (z:af (cut.right.length+1)) :b1 P cut ab hl hr ah ⟨bf P cut,bI P cut ab z⟩ = cC P cut ab hl hr ah (@Quotient.mk'' (aJ.bU cut.left.length cut.right.length) (aJ.bb cut.left.length cut.right.length)
     (.inr z)):=by rw [qj,ue]
lemma yw (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (t:unitInterval) :b1 P cut ab hl hr ah ⟨a8 P cut cut.face.face,br P cut ab (af.side (Fin.last cut.left.length) t)⟩ = b1 P cut ab hl hr ah ⟨bf P cut,bI P cut ab (af.side (0:Fin (cut.right.length+1))
       (unitInterval.symm t))⟩:=by
 rw [iH,jx]
 apply congrArg
  (cC _ _ _ _ _ _)
 apply aoJ
 exact Relation.EqvGen.rel _ _
  (aJ.aR.glue t)
lemma sN (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (o:P.an) (t:unitInterval) :b1 P cut ab hl hr ah (((split P cut).aX (bR P cut ab hl hr o)).point t) =
   P.bj ah ((P.aX o).point t):=by
 rcases o with ⟨f,i⟩;by_cases a3:f=cut.face.face
 ·subst f;by_cases aH:(aY P cut ab hl hr i).val < cut.left.length
  ·rw [di _ _ _ _ _ i aH];change b1 _ _ _ _ _ _ ⟨a8 _ _ cut.face.face,af.side (c4 P cut ab (Fin.castAdd 1 (fb _ _ _ _ _ i aH))) t⟩=_;rw [←kN,iH,←kw _ _ _ _ _ i t aH,iv]; rfl
  ·rw [cO _ _ _ _ _ i aH]
   change b1 _ _ _ _ _ _ ⟨bf ..,af.side (bX P cut ab
    ((eQ _ _ _ _ _ i (by omega)).addNat 1)) t⟩=_
   rw [←iG,jx,
    ←jB _ _ _ _ _ i t (by omega),
    iv]; rfl
 ·rw [dG _ _ _ _ _ a3 i];change b1 _ _ _ _ _ _ ⟨a8 _ _ f,af.side (eh _ _ a3 i) t⟩=_;rw [←jC _ _ a3 i t,nB]; rfl
lemma i3 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (q:(split P cut).an) (e:P.Edge) (fB:q.edge=e.castSucc) :∃ o:P.an,
   bR P cut ab hl hr o=q:=by
 rcases q with ⟨qf,j⟩;have:=j.isLt;have:=cB P cut ab;have:=cM P cut ab;rcases jb _ _ qf with ⟨f,rfl⟩ | rfl
 ·by_cases a3:f=cut.face.face
  ·subst f;by_cases hj:j.val < cut.left.length
   ·obtain ⟨i,hi⟩:=nS _ _ _ _ _ (Fin.castAdd _ ⟨j,hj⟩);exact ⟨⟨_,i⟩,by rw [di _ _ _ _ _ i (by rw [hi]; exact hj)]; simp [aoM]; exact (congrArg Fin.val hi :)⟩
   ·rw [show (⟨_,j⟩:(split ..).an)=bF P cut ab by simp [bF,aoM]; omega,dV] at fB;exact (P1.du e fB.symm).elim
  ·exact ⟨⟨f,j.val,by rw [←d0 _ _ a3]; exact j.isLt⟩,by rw [dG _ _ _ _ _ a3]; rfl⟩
 ·by_cases hj:j.val=0
  ·rw [show (⟨bf ..,j⟩:(split ..).an)=b3 P cut ab by simp [b3,aoM,hj],gX] at fB
   exact (P1.du e fB.symm).elim
  ·obtain ⟨i,hi⟩:=nS _ _ _ _ _ (Fin.natAdd cut.left.length ⟨j.val - 1,by omega⟩)
   have hv:=congrArg Fin.val hi;simp at hv;exact ⟨⟨_,i⟩,by rw [cO _ _ _ _ _ i (by omega)]; simp only [Sigma.mk.inj_iff,heq_eq_eq,true_and,aoM,bX,Fin.val_addNat,qX]; omega⟩
lemma et {P:aa} (pairing:P.ao) :
  pairing.target.edge=pairing.source.edge:=by have:=pairing.compatible;cases h:pairing.direction<;>simp_all [an.edge]
lemma jn {P:aa} (p q:P.ao) (gj:p.source=q.source) (pM:p.target=q.target) :
  p.direction=q.direction:=by
 have h1:=congrArg an.bg gj;have h2:=congrArg an.bg pM;have hp:=p.compatible;have hq:=q.compatible
 cases hd:p.direction<;>cases he:q.direction<;>simp [hd,he] at hp hq<;>
  first | rfl | (rw [hp,hq,h1] at h2; generalize q.source.bg=d at h2; cases d<;>simp [aj.flip] at h2)
lemma jo {P:aa} (p q:P.ao) (gj:p.source=q.source) (pM:p.target=q.target) (f3:p.direction=q.direction) :
  p=q:=by cases p;cases q;simp_all
lemma iO (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (ah:P.ag) (q:(split P cut).an) (fB:q.edge=aT P) :q=bF P cut ab ∨
   q=b3 P cut ab:=by
 by_cases hs:q=bF P cut ab
 ·exact Or.inl hs
 obtain ⟨_,_,hU⟩:=(aN _ _ ah).gK
  (bF P cut ab)
  (by rw [dV]; exact mv _ _)
 exact Or.inr ((hU q ⟨ann hs,by rw [dV,fB]⟩).trans
  (hU _ ⟨kL _ _ _,
   by rw [gX,dV]⟩).symm)
lemma mw
  (P:aa) (cut:ar P)
  (ab:cut.face.orientation=false)
  (hl:0 < cut.left.length) (hr:0 < cut.right.length)
  (ah:P.ag)
  (q:(split P cut).ao) (e:P.Edge)
  (lE:q.source.edge=e.castSucc) :
  ∃ r:P.ao,
   g8 P cut ab hl hr r=q:=by
 have ht:=(et q).trans lE;obtain ⟨s,hs⟩:=i3 _ _ _ _ _ q.source e lE;obtain ⟨u,hu⟩:=i3 _ _ _ _ _ q.target e ht
 have hse:s.edge=e:=aj3 _
  (by rw [←jV P cut ab hl hr,hs,lE])
 have hue:u.edge=e:=aj3 _
  (by rw [←jV P cut ab hl hr,hu,ht])
 have hI:¬P.bu s.edge:=fun hb=>q.bL (by
  unfold bu at hb ⊢;rw [lE,←hse];exact (ds ..).symm.trans hb)
 obtain ⟨r,hrs⟩:=ah.pB s hI;obtain ⟨_,_,hU⟩:=ah.gK s hI;have h1:=(congrArg (bR _ _ _ _ _) hrs).trans hs
 have h2:=(congrArg (bR _ _ _ _ _) ((hU r.target ⟨fun h=>r.bB (hrs.trans h),
  (et r).trans (congrArg _ hrs)⟩).trans
  (hU u ⟨fun h=>q.bB (hs.symm.trans (by rw [h]; exact hu)),hue.trans hse.symm⟩).symm)).trans hu
 exact ⟨r,jo (g8 ..) q h1 h2
  (jn (g8 ..) q h1 h2)⟩
lemma kX (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (t:unitInterval) :b1 P cut ab hl hr ah (((split P cut).aX (bF P cut ab)).point t) = b1 P cut ab hl hr ah (((split P cut).aX (b3 P cut ab)).point
       (unitInterval.symm t)):=by rw [←jN _ _ _ t,←jO _ _ _ (unitInterval.symm t)];exact yw ..
lemma yx (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (q:(split P cut).ao) (t:unitInterval) :b1 P cut ab hl hr ah (q.aw.source.point t) = b1 P cut ab hl hr ah (q.aw.target.point
     (q.aw.parameter t)):=by
 rcases avD q.source.edge with ⟨e,fB⟩ | fB
 ·obtain ⟨r,rfl⟩:=mw _ _ ab hl hr ah q e fB;rw [ao.j3,ao.j4];simpa [sN,aO.bY.parameter] using P.fH _ r t
 rcases iO _ _ _ ah q.source fB with hs | hs<;>
 rcases iO _ _ ab ah q.target ((et q).trans fB) with ht | ht;on_goal 4=>exact (q.bB (hs.trans ht.symm)).elim
 on_goal 1=>exact (q.bB (hs.trans ht.symm)).elim
 all_goals
  have hc:=q.compatible
  rw [ao.j3,ao.j4]
  cases hd:q.direction<;>simp [hd,hs,ht,aO.bY.parameter,aO.cF.fA] at hc ⊢
 ·exact kX _ _ _ _ _ _ t
 ·simpa using (kX _ _ _ _ _ _ (unitInterval.symm t)).symm
lemma q1 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) {x y:(split P cut).aF} (cb :(split P cut).a6 (aN P cut ah) x y) :b1 P cut ab hl hr ah x =
   b1 P cut ab hl hr ah y:=by
 change Relation.EqvGen
  (aO.Generator ((split ..).bS (aN _ _ ah))) x y at cb
 induction cb with
 | rel _ _ kH=>
   cases kH with
   | glue aw jY t=>
     rcases jY with ⟨pairing,rfl⟩
     exact yx
      _ _ _ _ _ _ pairing t
 | refl=>rfl
 | symm _ _ _ ih=>exact ih.symm
 | trans _ _ _ _ _ qT qU=>exact qT.trans qU
def oX (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :P.aI ah → (split P cut).aI (aN P cut ah):=
 Quotient.lift
  (dW P cut ab hl hr ah)
  (fun _ _ cb=>tJ P cut ab hl hr ah cb)
def mT (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :(split P cut).aI (aN P cut ah) → P.aI ah:=
 Quotient.lift
  (b1 P cut ab hl hr ah)
  (fun _ _ cb=>q1 P cut ab hl hr ah cb)
@[simp]
lemma mH (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (x:P.aF) :oX P cut ab hl hr ah (P.bj ah x) = dW P cut ab hl hr ah x:=rfl
@[simp]
lemma rV (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (y:(split P cut).aF) :mT P cut ab hl hr ah ((split P cut).bj (aN P cut ah) y) = b1 P cut ab hl hr ah y:=rfl
lemma rW (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (q:aJ.cn cut.left.length cut.right.length) :mT P cut ab hl hr ah (d7 P cut ab ah q) = cC
    P cut ab hl hr ah q:=by
 induction q using arR
 case _ x=>rcases x with z | z<;>rw [gD];exacts [iH _ _ _ _ _ _ z,jx _ _ _ _ _ _ z]
lemma lv (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (q:aJ.cn cut.left.length cut.right.length) :oX P cut ab hl hr ah (cC P cut ab hl hr ah q) =
   d7 P cut ab ah q:=by rw [cC,mH,k5];simp [fx]
lemma jP (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (ah:P.ag) (z:af ((split P cut).boundary (a8 P cut cut.face.face)).length) :d7 P cut ab ah (el P cut ab z) = (split P cut).bj (aN P cut ah)
    ⟨a8 P cut cut.face.face,z⟩:=by rw [el,gD];simp [dn]
lemma kx (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (ah:P.ag) (z:af ((split P cut).boundary (bf P cut)).length) :d7 P cut ab ah (fq P cut ab z) = (split P cut).bj (aN P cut ah)
    ⟨bf P cut,z⟩:=by rw [fq,gD];simp [dn]
lemma th (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (x:P.aF) :mT P cut ab hl hr ah (dW P cut ab hl hr ah x) =
   P.bj ah x:=by
 rcases x with ⟨f,z⟩;by_cases a3:f=cut.face.face
 ·subst f;erw [k5,rW,iv]
 ·rw [n4 _ _ _ _ _ _ a3,gw,rV,nB]
lemma sO (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) (y:(split P cut).aF) :oX P cut ab hl hr ah (b1 P cut ab hl hr ah y) = (split P cut).bj
    (aN P cut ah) y:=by
 rcases y with ⟨q,z⟩;rcases jb _ _ q with ⟨f,rfl⟩ | rfl
 ·by_cases a3:f=cut.face.face
  ·subst f;erw [kn,oE,lv,jP]
  ·erw [kn,oF _ _ _ _ _ _ a3,mH,n4 _ _ _ _ _ _ a3,gw];simp
 ·erw [qj,lv,kx]
def yy (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :dj P (split P cut) ah
   (aN P cut ah) where
 aam:=dW P cut ab hl hr ah
 wh:=b1 P cut ab hl hr ah
 u1:=
  aaF
   P cut ab hl hr ah
 tO:=
  yv
   P cut ab hl hr ah
 uu:=fun _ _ cb=>
  tJ
   P cut ab hl hr ah cb
 r5:=fun _ _ cb=>
  q1
   P cut ab hl hr ah cb
 wj:=
  th
   P cut ab hl hr ah
 u2:=
  sO
   P cut ab hl hr ah
lemma pa (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :P.bd (split P cut) ah (aN P cut ah):=(yy P cut ab hl hr ah).bK
def g9 (P:aa) (cut:ar P) :Fin (P.faces.length+1) ≃ Fin (P.faces.length+1):=Equiv.swap cut.face.face.castSucc (Fin.last P.faces.length)
def mx (P:aa) (cut:ar P) :(split P cut.flip).Face ≃ (split P cut).Face:=
 ((aC P cut.flip).symm.trans (g9 P cut)).trans
   (aC P cut)
@[simp]
lemma zY (P:aa) (cut:ar P) :mx P cut (a8 P cut.flip cut.face.face) =
   bf P cut:=by simp [mx,g9,a8,bf]
@[simp]
lemma aeQ (P:aa) (cut:ar P) :mx P cut (bf P cut.flip) =
   a8 P cut cut.face.face:=by simp [mx,g9,a8,bf]
@[simp]
lemma abX (P:aa) (cut:ar P) {f:P.Face} (a3:f≠cut.face.face) :mx P cut (a8 P cut.flip f) =
   a8 P cut f:=by simp [mx,g9,a8,arS (fun h=>a3 (aj3 _ h)) (ar4 f)]
def my (P:aa) (cut:ar P) :(split P cut.swap).Face ≃ (split P cut).Face:=
 ((aC P cut.swap).symm.trans (g9 P cut)).trans
   (aC P cut)
@[simp]
lemma zZ (P:aa) (cut:ar P) :my P cut (a8 P cut.swap cut.face.face) =
   bf P cut:=by simp [my,g9,a8,bf]
@[simp]
lemma aeR (P:aa) (cut:ar P) :my P cut (bf P cut.swap) =
   a8 P cut cut.face.face:=by simp [my,g9,a8,bf]
@[simp]
lemma abY (P:aa) (cut:ar P) {f:P.Face} (a3:f≠cut.face.face) :my P cut (a8 P cut.swap f) =
   a8 P cut f:=by simp [my,g9,a8,arS (fun h=>a3 (aj3 _ h)) (ar4 f)]
def dY (P:aa) (_cut:ar P) :a2 (Fin (P.cm+1))
   (Fin (P.cm+1)) where
 cv:=Equiv.refl _
 reverse:=fun e↦decide (e=aT P)
def oG (P:aa) (cut:ar P) :a2 (split P cut.swap).Edge
   (split P cut).Edge:=by
 change
  a2 (Fin (P.cm+1))
   (Fin (P.cm+1))
 exact dY P cut
@[simp]
lemma aie (P:aa) (cut:ar P) (e:Fin (P.cm+1)) :(dY P cut).cv e=e:=rfl
@[simp]
lemma aif (P:aa) (cut:ar P) :(dY P cut).mapDart (.pos (aT P)) =
   .neg (aT P):=by simp [dY,a2.mapDart]
@[simp]
lemma aih (P:aa) (cut:ar P) :(dY P cut).mapDart (.neg (aT P)) =
   .pos (aT P):=by simp [dY,a2.mapDart]
@[simp]
lemma zn (P:aa) (cut:ar P) (d:P.Dart) :(dY P cut).mapDart (P1.dJ d) =
   P1.dJ d:=by have:=P1.du (aB d);cases d<;>simp_all [dY,a2.mapDart,aB,P1.gr,aT]
@[simp]
lemma uT (P:aa) (cut:ar P) (word:List P.Dart) :(a1 word).map (dY P cut).mapDart =
   a1 word:=by erw [aoN];apply List.map_congr_left;intro d _hd;exact zn _ _ d
lemma aaH (P:aa) (cut:ar P) :(c1 P cut.swap).map
    (dY P cut).mapDart |>.IsRotated
   (ei P cut):=by
 cases h:cut.face.orientation
 ·rw [dP P cut.swap (by simpa using h),
   cG _ _ h]
  simp; exact aj6 (l:=a1 cut.right)
 ·rw [lN P cut.swap (by simpa using h),
   gU _ _ h]
  simp [←a2.tw]; exact aj6 (l:=[aj.pos (aT P)])
lemma acK (P:aa) (cut:ar P) :(ei P cut.swap).map
    (dY P cut).mapDart |>.IsRotated
   (c1 P cut):=by
 cases h:cut.face.orientation
 ·rw [cG P cut.swap (by simpa using h),
   dP _ _ h]
  simp; exact aj6 (l:=[aj.pos (aT P)])
 ·rw [gU P cut.swap (by simpa using h),
   lN _ _ h]
  simp [←a2.tw]; exact aj6 (l:=a5 (a1 cut.left))
lemma w3 (P:aa) (cut:ar P) :(((split P cut.swap).boundary (a8 P cut.swap cut.face.face)).map (oG P cut).mapDart).IsRotated
   ((split P cut).boundary (bf P cut)):=by
 rw [show cut.face.face=cut.swap.face.face from rfl,c5,cx]
 exact aaH ..
lemma abZ (P:aa) (cut:ar P) :(((split P cut.swap).boundary (bf P cut.swap)).map (oG P cut).mapDart).IsRotated ((split P cut).boundary
    (a8 P cut cut.face.face)):=by rw [cx,c5];exact acK ..
lemma zo (P:aa) (cut:ar P) {f:P.Face} (a3:f≠cut.face.face) :((split P cut.swap).boundary (a8 P cut.swap f)).map (oG P cut).mapDart =
   (split P cut).boundary (a8 P cut f):=by
 rw [cH P cut.swap (by simpa using a3),cH _ _ a3]
 exact uT P cut _
def aaI (P:aa) (cut:ar P) :
  ay (split P cut.swap) (split P cut) where
 bx:=oG P cut
 aC:=my P cut
 aW:=by
  intro q;rcases jb P cut.swap q with ⟨f,rfl⟩ | rfl
  ·by_cases a3:f=cut.face.face
   ·subst f
    simpa only [zZ] using
     w3 P cut
   ·rw [zo P cut a3,
     abY P cut a3,cH P cut a3]
    exact alm _
  ·simpa only [aeR] using
    abZ P cut
def ke (P:aa) (cut:ar P) :
  a2 (split P cut.flip).Edge (split P cut).Edge:=by
 change
  a2 (Fin (P.cm+1))
   (Fin (P.cm+1))
 exact a2.refl _
@[simp]
lemma z0 (P:aa) (cut:ar P) (d:(split P cut.flip).Dart) :
  (ke P cut).mapDart d=d:=by cases d<;>rfl
@[simp]
lemma oY (P:aa) (cut:ar P) (word:List (split P cut.flip).Dart) :word.map (ke P cut).mapDart=word:=List.map_id'' (z0 _ _) word
lemma w4 (P:aa) (cut:ar P) :((split P cut.flip).boundary (a8 P cut.flip cut.face.face)).map (ke P cut).mapDart = (split P cut).boundary (bf P cut):=(congrArg (List.map _) (c5 P cut.flip)).trans ((oY ..).trans ((vE ..).trans (cx ..).symm))
lemma ab0 (P:aa) (cut:ar P) :((split P cut.flip).boundary (bf P cut.flip)).map (ke P cut).mapDart = (split P cut).boundary (a8 P cut cut.face.face):=(congrArg (List.map _) (cx P cut.flip)).trans ((oY ..).trans ((afn ..).trans (c5 ..).symm))
lemma zq (P:aa) (cut:ar P) {f:P.Face} (a3:f≠cut.face.face) :((split P cut.flip).boundary (a8 P cut.flip f)).map (ke P cut).mapDart =
   (split P cut).boundary (a8 P cut f):=by
 rw [cH P cut.flip (by simpa using a3),cH _ _ a3]
 exact oY ..
def rJ (P:aa) (cut:ar P) :
  ay (split P cut.flip) (split P cut) where
 bx:=ke P cut
 aC:=mx P cut
 aW:=by
  intro q;rcases jb P cut.flip q with ⟨f,rfl⟩ | rfl
  ·by_cases a3:f=cut.face.face
   ·subst f;rw [w4,zY,cx];exact alm _
   ·rw [zq P cut a3,
     abX P cut a3,cH P cut a3]
    exact alm _
  ·rw [ab0,
    aeQ,c5]
   exact alm _
lemma xF (P:aa) (cut:ar P) (ab:cut.face.orientation=true) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :P.bd (split P cut) ah
   (aN P cut ah):=by exact (pa P cut.flip (by simp [cD.flip,ab]) (by simpa [ar.flip] using hr) (by simpa [ar.flip] using hl) _).trans ((rJ ..).bK _ _)
lemma uf (P:aa) (cut:ar P) (hl:0 < cut.left.length) (hr:0 < cut.right.length) (ah:P.ag) :P.bd (split P cut) ah
   (aN P cut ah):=by cases h:cut.face.orientation;exacts [pa _ _ h hl hr _,xF _ _ h hl hr _]
end P2
lemma fP.gE :
  fP.cQ:=by
 rintro P Q ⟨cut,aog | ae8,⟨e⟩⟩ ah aq
 ·have h:=(ar.vR cut).mp aog;exact (P2.uf _ _ h.1 h.2 _).trans (e.bK _ aq)
 ·exact (ae8.ae2 ah).elim
end aa
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
namespace aa
lemma oH :c2.cQ:=
 c2.gE
  fO.gE
  fP.gE
lemma gu.ab1 {P Q:aa} (y8:gu P Q) (ah:P.ag) (aq:Q.ag) :P.bd Q ah aq:=
 y8.bK
  oH ah aq
end aa
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
namespace aa
open av
namespace afw
abbrev vK {n:ℕ} (word:List (aj (Fin n))) :
  aa where
 cm:=n
 faces:=[word]
abbrev target {n:ℕ} (a:Fin n) (U V X:List (aj (Fin n))) :aa:=vK ((U++[.neg a])++(X++[.pos a]++V))
def dZ {n:ℕ} (a:Fin n) (U V X:List (aj (Fin n))) :
  ar (target a U V X) where
 face:=.pos 0
 left:=U++[.neg a]
 right:=X++[.pos a]++V
 aW:=.refl _
end afw
end aa
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
open Complex
open scoped ComplexConjugate
namespace af
def qF (n:ℕ):af n≃ₜaf n where
 toFun z:=⟨conj z.val,by simpa using z.2⟩
 invFun z:=⟨conj z.val,by simpa using z.2⟩
 left_inv z:=af.ext (conj_conj _)
 right_inv z:=af.ext (conj_conj _)
 continuous_toFun:=continuous_induced_rng.2 (avZ.comp af.continuous_val)
 continuous_invFun:=continuous_induced_rng.2 (avZ.comp af.continuous_val)
@[simp]
lemma ai8 (n:ℕ) (z:af n) :(qF n z).val=conj z.val:=rfl
lemma aaJ {n:ℕ} (i:Fin n) (t:unitInterval) :qF n (side i t) =
   side i.rev (unitInterval.symm t):=by
 apply af.ext
 change conj (Circle.exp (aP i t):ℂ) =
  (Circle.exp (aP i.rev (unitInterval.symm t)):Circle)
 rw [←Circle.coe_inv_eq_conj,←Circle.exp_neg];congr 1;refine aes.2 ⟨-1,?_⟩;simp [aP,Nat.cast_sub i.isLt];field_simp [i.pos.ne'];ring
end af
namespace aa
open av
structure ax (P Q:aa) where
 bx:a2 P.Edge Q.Edge
 aC:P.Face ≃ Q.Face
 bO:P.Face→Bool
 aW :
  ∀ f,((P.boundary f).map bx.mapDart).IsRotated
   (Q.a0 ⟨aC f,bO f⟩)
namespace ax
variable {P Q:aa}
abbrev cv (e:ax P Q):P.Edge ≃ Q.Edge:=e.bx.cv
lemma dC (e:ax P Q) (f:P.Face) :
  (P.boundary f).length=(Q.boundary (e.aC f)).length:=by simpa using (e.aW f).perm.length_eq
lemma ga (e:ax P Q) (f:P.Face) (a:P.Edge) :P.aK f a =
   Q.aK (e.aC f) (e.cv a):=by rw [←Q.gR ⟨_,e.bO f⟩,←((e.aW f).map aB).perm.count_eq,aK,←akj _ _ e.cv.injective];simp [aoN,aik,a2.r4]
lemma k6 (e:ax P Q) (a:P.Edge) :
  P.a4 a=Q.a4 (e.cv a):=by unfold a4;exact ao0 e.aC _ _ fun f↦e.ga f a
lemma gn (e:ax P Q) (a:P.Edge) :
  P.bu a↔Q.bu (e.cv a):=by unfold bu;rw [e.k6]
lemma ni (e:ax P Q) {f g:P.Face} (h:P.cU f g) :Q.cU (e.aC f) (e.aC g):=
 let ⟨a,hf,hg⟩:=h
 ⟨_,aij.1 ((aij.2 hf).trans_eq (e.ga f a)),aij.1 ((aij.2 hg).trans_eq (e.ga g a))⟩
lemma isConnected (e:ax P Q) (h:P.IsConnected):Q.IsConnected:=
 ⟨e.aC.nonempty_congr.mp h.1,fun q r↦by
  simpa [Function.onFun] using (h.2 (e.aC.symm q) (e.aC.symm r)).lift e.aC fun _ _↦e.ni⟩
lemma amA {α:Type*} (word:List (aj α)) (i:Fin word.length) :(a5 word).get
    ⟨i.val,by simpa only [aeX] using i.isLt⟩ =
   (word.get i.rev).flip:=by simp [a5];congr 2;omega
def fy (e:ax P Q) (f:P.Face):ℕ:=Classical.choose (e.aW f).symm
lemma w5 (e:ax P Q) (f:P.Face) :(Q.a0 ⟨e.aC f,e.bO f⟩).rotate (e.fy f) = (P.boundary f).map e.bx.mapDart:=aev (e.aW f).symm
def jy (e:ax P Q) (aq:Q.ag) (f:P.Face) (i:Fin (P.boundary f).length) :
  Fin (Q.a0 ⟨e.aC f,e.bO f⟩).length:=by
 have qu:0 <
   (Q.a0 ⟨e.aC f,e.bO f⟩).length:=by simpa using aeA (aq.2.1 _)
 exact ⟨(i.val+e.fy f) % (Q.a0 ⟨e.aC f,e.bO f⟩).length,ari _ qu⟩
def ka (e:ax P Q) (aq:Q.ag) (f:P.Face) (i:Fin (P.boundary f).length) :Fin (Q.boundary (e.aC f)).length:=
 let j:=(e.jy aq f i).cast
  (Q.ji (⟨e.aC f,e.bO f⟩:Q.cD))
 if e.bO f then j.rev else j
def dN (e:ax P Q) (f:P.Face) (t:unitInterval):unitInterval:=if e.bO f then unitInterval.symm t else t
@[simp]
lemma amB (e:ax P Q) (f:P.Face) (h:e.bO f=false) (t:unitInterval) :
  e.dN f t=t:=by simp [dN,h]
@[simp]
lemma ano (e:ax P Q) (f:P.Face) (h:e.bO f=true) (t:unitInterval) :
  e.dN f t=unitInterval.symm t:=by simp [dN,h]
@[simp]
lemma zr (e:ax P Q) (f:P.Face) (t:unitInterval) :
  e.dN f (e.dN f t)=t:=by
 cases h:e.bO f<;>
  simp [dN,h,atr]
lemma rq (e:ax P Q) (aq:Q.ag) (f:P.Face) (i:Fin (P.boundary f).length) :(Q.a0 ⟨e.aC f,e.bO f⟩).get (e.jy aq f i) =
   e.bx.mapDart ((P.boundary f).get i):=by
 have hi:i.val < (Q.a0 ⟨e.aC f,e.bO f⟩).length:=by
  rw [Q.ji,←e.dC]
  exact i.2
 have:=congrArg (·[i.val]?) (e.w5 f)
 simp [asd hi] at this
 simp only [af2]
 rw [←Option.some_inj,←this]
 simp [jy]
lemma oV (e:ax P Q) (aq:Q.ag) (f:P.Face) (i:Fin (P.boundary f).length) :(Q.boundary (e.aC f)).get (e.ka aq f i) =
   if e.bO f then
    (e.bx.mapDart ((P.boundary f).get i)).flip
   else
    e.bx.mapDart ((P.boundary f).get i):=by
 have h:=e.rq aq f i;simp only [af2] at h ⊢
 cases hr:e.bO f<;>
  simp only [ka,hr,↓reduceIte,aoO,Bool.false_eq_true] at h ⊢<;>rw [←h]
 ·simp [a0]
 ·simp [a0,a5];congr 1;rw [Nat.sub_sub,Nat.add_comm 1]; rfl
def dk (e:ax P Q) (f:P.Face) :af (P.boundary f).length ≃ₜ af (Q.boundary (e.aC f)).length:=
 let rotation:=af.fW (e.dC f) (e.fy f)
 if e.bO f then
  rotation.trans
   (af.qF (Q.boundary (e.aC f)).length)
 else
  rotation
lemma jF (e:ax P Q) (aq:Q.ag) (f:P.Face) (i:Fin (P.boundary f).length) (t:unitInterval) :e.dk f (af.side i t) =
   af.side (e.ka aq f i) (e.dN f t):=by
 have akc:(e.jy aq f i).cast (Q.ji ⟨e.aC f,e.bO f⟩) =
   ⟨(i.val+e.fy f) % (Q.boundary (e.aC f)).length,ari _ (aeA (aq.2.1 (e.aC f)))⟩:=af6 (by simp [jy])
 have hr:=af.d5 (e.dC f)
  (aeA (aq.2.1 (e.aC f))) (e.fy f) i t
 simp only [dk,ka,dN];rw [akc];cases e.bO f<;>simp [hr,af.aaJ]
def aQ (e:ax P Q) :P.aF≃ₜQ.aF:=
 (atI e.aC.bijective
   (fun f=>(e.dk f).isHomeomorph)).homeomorph
  (Sigma.map e.aC fun f=>e.dk f)
@[simp]
lemma tD (e:ax P Q) (x:P.aF) :(e.aQ x).1=e.aC x.1:=rfl
@[simp]
lemma abL (e:ax P Q) (x:P.aF) :(e.aQ x).2=e.dk x.1 x.2:=rfl
def cs (e:ax P Q) (aq:Q.ag) :P.an→Q.an
 | ⟨f,i⟩=>⟨e.aC f,e.ka aq f i⟩
@[simp]
lemma afT (e:ax P Q) (aq:Q.ag) (o:P.an) :
  (e.cs aq o).1=e.aC o.1:=by cases o;rfl
@[simp]
lemma g5 (e:ax P Q) (aq:Q.ag) (o:P.an) :(e.cs aq o).bg =
   if e.bO o.1 then
    (e.bx.mapDart o.bg).flip
   else
    e.bx.mapDart o.bg:=e.oV aq o.1 o.2
lemma dx (e:ax P Q) (aq:Q.ag) (o:P.an) (t:unitInterval) :e.aQ ((P.aX o).point t) = (Q.aX (e.cs aq o)).point (e.dN o.1 t):=av5 rfl (heq_of_eq (e.jF aq o.1 o.2 t))
lemma xW (e:ax P Q) (aq:Q.ag) (f:P.Face) :
  Function.Injective (e.ka aq f):=by
 intro i j hij
 have h:e.jy aq f i=e.jy aq f j:=by
  unfold ka at hij
  split_ifs at hij<;>simpa using hij
 have:=am6 (e.fy f) (congrArg Fin.val h :)
 rw [Nat.ModEq,Q.ji,←e.dC,ais i.2,ais j.2] at this
 exact af6 this
lemma jm (e:ax P Q) (aq:Q.ag) :
  Function.Injective (e.cs aq):=by rintro ⟨f,i⟩ ⟨g,j⟩ h;obtain rfl:=e.aC.injective (congrArg Sigma.fst h);obtain rfl:=e.xW aq f (eq_of_heq (Sigma.ext_iff.mp h).2);rfl
@[simp]
lemma lP (e:ax P Q) (aq:Q.ag) (o:P.an) :
  (e.cs aq o).edge=e.cv o.edge:=by
 change aB (e.cs aq o).bg =
  e.cv (aB o.bg)
 rw [e.g5]
 cases e.bO o.1<;>
  simp [a2.r4,wd]
def sw (e:ax P Q) :P.an ≃ Q.an:=Equiv.sigmaCongr e.aC fun f=>(Fin.castOrderIso (e.dC f)).toEquiv
def bs (e:ax P Q) (aq:Q.ag) :P.an ≃ Q.an:=
 Equiv.ofBijective (e.cs aq)
  ((ait _).mpr ⟨e.jm aq,Fintype.card_congr e.sw⟩)
@[simp]
lemma adm (e:ax P Q) (aq:Q.ag) (o:P.an) :e.bs aq o=e.cs aq o:=rfl
@[simp]
lemma dy (e:ax P Q) (aq:Q.ag) (o:Q.an) :e.cs aq ((e.bs aq).symm o)=o:=(e.bs aq).apply_symm_apply o
def hh (ob oc:Bool) :aO.cF→aO.cF
 | .same=>if ob=oc then .same else .opposite
 | .opposite=>if ob=oc then .opposite else .same
lemma pY (ob oc:Bool) (direction:aO.cF) (t:unitInterval) :(hh ob oc direction).homeomorph
    (if ob then unitInterval.symm t else t) =
   if oc then
    unitInterval.symm (direction.homeomorph t)
   else
    direction.homeomorph t:=by
 cases ob<;>cases oc<;>cases direction<;>
  simp [hh,aO.cF.fA,atr]
def iC (e:ax P Q) (aq:Q.ag)
  (pairing:P.ao):Q.ao where
 source:=e.cs aq pairing.source
 target:=e.cs aq pairing.target
 bB:=(e.jm aq).ne pairing.bB
 bL:=by rw [e.lP,←e.gn]; exact pairing.bL
 ca:=by rw [e.lP,←e.gn]; exact pairing.ca
 direction:=hh
  (e.bO pairing.source.1)
  (e.bO pairing.target.1)
  pairing.direction
 compatible:=by have h:=pairing.compatible;rw [e.g5,e.g5];cases e.bO pairing.source.1<;>cases e.bO pairing.target.1<;>cases hd:pairing.direction<;>simp_all [hh,a2.we]
@[simp]
lemma afU (e:ax P Q) (aq:Q.ag) (pairing:P.ao) :(e.iC aq pairing).source = e.cs aq pairing.source:=rfl
@[simp]
lemma afV (e:ax P Q) (aq:Q.ag) (pairing:P.ao) :(e.iC aq pairing).target = e.cs aq pairing.target:=rfl
@[simp]
lemma ad7 (e:ax P Q) (aq:Q.ag) (pairing:P.ao) :(e.iC aq pairing).direction = hh (e.bO pairing.source.1) (e.bO pairing.target.1) pairing.direction:=rfl
lemma jv (e:ax P Q) (aq:Q.ag) (pairing:P.ao) (t:unitInterval) :e.aQ (pairing.aw.source.point t) = (e.iC aq pairing).aw.source.point (e.dN pairing.source.1 t):=e.dx aq pairing.source t
lemma jw (e:ax P Q) (aq:Q.ag) (pairing:P.ao) (t:unitInterval) :e.aQ (pairing.aw.target.point t) = (e.iC aq pairing).aw.target.point (e.dN pairing.target.1 t):=e.dx aq pairing.target t
lemma ug (e:ax P Q) (aq:Q.ag) (pairing:P.ao) (t:unitInterval) :(e.iC aq pairing).aw.parameter (e.dN pairing.source.1 t) = e.dN pairing.target.1 (pairing.aw.parameter t):=
 pY
  (e.bO pairing.source.1)
  (e.bO pairing.target.1)
  pairing.direction t
lemma f7 (e:ax P Q) (_validP:P.ag) (aq:Q.ag) (pairing:P.ao) (t:unitInterval) :Q.a6 aq (e.aQ (pairing.aw.source.point t)) (e.aQ (pairing.aw.target.point
     (pairing.aw.parameter t))):=by rw [e.jv aq,e.jw,←e.ug];exact aO.i7 _ (cV aq _) _
lemma kb (e:ax P Q) (ah:P.ag) (aq:Q.ag) {x y:P.aF} (cb:P.a6 ah x y) :
  Q.a6 aq (e.aQ x) (e.aQ y):=by
 change Relation.EqvGen
  (aO.Generator (P.bS ah)) x y at cb
 induction cb with
 | rel x y kH=>
   cases kH with
   | glue aw jY t=>rcases jY with ⟨pairing,rfl⟩;exact e.f7 ah aq pairing t
 | refl=>exact Relation.EqvGen.refl _
 | symm _ _ _ ih=>exact Relation.EqvGen.symm _ _ ih
 | trans _ _ _ _ _ qT qU=>exact Relation.EqvGen.trans _ _ _ qT qU
lemma ej (e:ax P Q) (aq:Q.ag) (o:Q.an) (t:unitInterval) :e.aQ.symm ((Q.aX o).point t) = (P.aX ((e.bs aq).symm o)).point
    (e.dN ((e.bs aq).symm o).1 t):=by apply e.aQ.injective;rw [e.aQ.apply_symm_apply,e.dx aq,e.dy aq,e.zr]
lemma pZ (e:ax P Q) (aq:Q.ag) (o:Q.an) :e.bx.mapDart ((e.bs aq).symm o).bg =
   if e.bO ((e.bs aq).symm o).1 then
    o.bg.flip
   else
    o.bg:=by have h:=e.g5 aq ((e.bs aq).symm o);rw [e.dy aq] at h;split_ifs at h ⊢<;>simp [h]
lemma iD (e:ax P Q) (aq:Q.ag) (o:Q.an) :
  e.cv ((e.bs aq).symm o).edge=o.edge:=by rw [←e.lP aq,e.dy aq]
def h8 (e:ax P Q) (aq:Q.ag)
  (pairing:Q.ao):P.ao where
 source:=(e.bs aq).symm pairing.source
 target:=(e.bs aq).symm pairing.target
 bB:=(e.bs aq).symm.injective.ne pairing.bB
 bL:=by rw [e.gn,e.iD]; exact pairing.bL
 ca:=by rw [e.gn,e.iD]; exact pairing.ca
 direction:=hh
  (e.bO ((e.bs aq).symm pairing.source).1)
  (e.bO ((e.bs aq).symm pairing.target).1)
  pairing.direction
 compatible:=by have hs:=e.pZ aq pairing.source;have ht:=e.pZ aq pairing.target;have h:=pairing.compatible;cases hS:e.bO ((e.bs aq).symm pairing.source).1<;>cases hT:e.bO ((e.bs aq).symm pairing.target).1<;>cases hd:pairing.direction<;>simp [hh]<;>apply e.bx.ae1.injective<;>simp_all [a2.we]
@[simp]
lemma amC (e:ax P Q) (aq:Q.ag) (pairing:Q.ao) :(e.h8 aq pairing).source = (e.bs aq).symm pairing.source:=rfl
@[simp]
lemma amD (e:ax P Q) (aq:Q.ag) (pairing:Q.ao) :(e.h8 aq pairing).target = (e.bs aq).symm pairing.target:=rfl
@[simp]
lemma acC (e:ax P Q) (aq:Q.ag) (pairing:Q.ao) :(e.h8 aq pairing).direction = hh (e.bO ((e.bs aq).symm pairing.source).1) (e.bO ((e.bs aq).symm pairing.target).1) pairing.direction:=rfl
lemma h9 (e:ax P Q) (aq:Q.ag) (pairing:Q.ao) (t:unitInterval) :e.aQ.symm (pairing.aw.source.point t) = (e.h8 aq pairing).aw.source.point (e.dN ((e.bs aq).symm pairing.source).1 t):=e.ej aq pairing.source t
lemma ia (e:ax P Q) (aq:Q.ag) (pairing:Q.ao) (t:unitInterval) :e.aQ.symm (pairing.aw.target.point t) = (e.h8 aq pairing).aw.target.point (e.dN ((e.bs aq).symm pairing.target).1 t):=e.ej aq pairing.target t
lemma sP (e:ax P Q) (aq:Q.ag) (pairing:Q.ao) (t:unitInterval) :(e.h8 aq pairing).aw.parameter (e.dN ((e.bs aq).symm pairing.source).1 t) = e.dN ((e.bs aq).symm pairing.target).1 (pairing.aw.parameter t):=
 pY
  (e.bO ((e.bs aq).symm pairing.source).1)
  (e.bO ((e.bs aq).symm pairing.target).1)
  pairing.direction t
lemma eW (e:ax P Q) (ah:P.ag) (aq:Q.ag) (pairing:Q.ao) (t:unitInterval) :P.a6 ah (e.aQ.symm (pairing.aw.source.point t)) (e.aQ.symm (pairing.aw.target.point
     (pairing.aw.parameter t))):=by rw [e.h9 aq,e.ia,←e.sP];exact aO.i7 _ (cV ah _) _
lemma ib (e:ax P Q) (ah:P.ag) (aq:Q.ag) {x y:Q.aF} (cb:Q.a6 aq x y) :P.a6 ah
   (e.aQ.symm x) (e.aQ.symm y):=by
 change Relation.EqvGen
  (aO.Generator (Q.bS aq)) x y at cb
 induction cb with
 | rel x y kH=>
   cases kH with
   | glue aw jY t=>rcases jY with ⟨pairing,rfl⟩;exact e.eW ah aq pairing t
 | refl=>exact Relation.EqvGen.refl _
 | symm _ _ _ ih=>exact Relation.EqvGen.symm _ _ ih
 | trans _ _ _ _ _ qT qU=>exact Relation.EqvGen.trans _ _ _ qT qU
lemma iE (e:ax P Q) (ah:P.ag) (aq:Q.ag) (x y:P.aF) :P.a6 ah x y ↔ Q.a6 aq (e.aQ x) (e.aQ y):=
 ⟨e.kb ah aq,fun h↦by
  simpa using e.ib ah aq h⟩
def bW (e:ax P Q) (ah:P.ag) (aq:Q.ag) :P.aI ah≃ₜQ.aI aq:=
 aO.u0 e.aQ
  (e.iE ah aq)
lemma bK (e:ax P Q) (ah:P.ag) (aq:Q.ag) :P.bd Q ah aq:=⟨e.bW ah aq⟩
end ax
end aa
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
namespace aa
open av
namespace abx
abbrev target {n:ℕ} (a:Fin n) (X Y:List (aj (Fin n))) :aa:=afw.vK ((X++[.pos a])++([.pos a]++a5 Y))
def dZ {n:ℕ} (a:Fin n) (X Y:List (aj (Fin n))) :
  ar (target a X Y) where
 face:=.pos 0
 left:=X++[.pos a]
 right:=[.pos a]++a5 Y
 aW:=by
  change
   ((X++[aj.pos a]) ++ ([aj.pos a]++a5 Y)).IsRotated
    ((X++[aj.pos a]) ++ ([aj.pos a]++a5 Y))
  exact alm _
end abx
end aa
end aL.Topology.ai
end
noncomputable section
namespace aL
namespace Topology
namespace ai
open Complex
open scoped ComplexConjugate
namespace af
instance (n:ℕ):CompactSpace (af n):=(abn n).symm.compactSpace
end af
end ai
end Topology
end aL
end
noncomputable section
namespace aL.Topology.ai
namespace vo
lemma norm_le_one {n:ℕ} (z:af n) :
  ‖z.val‖≤1:=by simpa [acg,dist_zero_right] using z.property
def bH {n:ℕ} (z:af n):ℂ:=(1 - z.val) ^ 2
lemma uU {n:ℕ} :
  Continuous (bH:af n→ℂ):=by unfold bH;fun_prop
lemma nJ {n:ℕ} (z:af n) (pW:z.val.re=1) :
  z.val=1:=by
 have wI:Complex.normSq z.val≤1:=by
  rw [←Complex.sq_norm]
  nlinarith [norm_le_one z,norm_nonneg z.val]
 apply aip
 ·simpa using pW
 ·simp only [avu]
  rw [aep] at wI
  nlinarith
lemma mi {n m:ℕ} {z:af n} {w:af m} (h:bH z=bH w) :
  z.val=w.val:=by
 let u:ℂ:=1 - z.val;let v:ℂ:=1 - w.val
 have ag5:(u - v)*(u+v)=0:=by
  calc
   (u - v)*(u+v)=u ^ 2 - v ^ 2:=by ring
   _=0:=by dsimp [u,v,bH] at h ⊢;rw [h];ring
 rcases mul_eq_zero.mp ag5 with huv | huv
 ·dsimp [u,v] at huv;linear_combination -huv
 ·have hsum:z.val+w.val=2:=by
   dsimp [u,v] at huv
   calc
    z.val+w.val =
      2 - ((1 - z.val)+(1 - w.val)):=by ring
    _=2:=by rw [huv,sub_zero]
  have awE:z.val.re≤1:=(atf z.val).trans (norm_le_one z);have arX:w.val.re≤1:=(atf w.val).trans (norm_le_one w);have arY:=congrArg Complex.re hsum;change z.val.re+w.val.re=2 at arY;have ap4:z.val.re=1:=by linarith
  have ap5:w.val.re=1:=by linarith
  rw [nJ z ap4,nJ w ap5]
abbrev yA:=Set.range (bH:af 1→ℂ)
def aaK (z:af 1):yA:=⟨bH z,⟨z,rfl⟩⟩
lemma adt :
  Continuous aaK:=by exact continuous_induced_rng.2 uU
lemma aec :
  Function.Bijective aaK:=by
 constructor
 ·intro z w h;apply af.ext;exact mi (congrArg Subtype.val h)
 ·rintro ⟨x,z,rfl⟩;exact ⟨z,rfl⟩
def sQ :af 1≃ₜyA:=
 IsHomeomorph.homeomorph aaK
  ((isHomeomorph_iff_continuous_bijective).2 ⟨adt,aec⟩)
@[simp]
lemma yB (z:af 1) :(sQ z).val=bH z:=by simp [sQ,aaK]
lemma zs (z:af 1) {s:ℝ} (hs0:0 ≤ s) (hs1:s ≤ 1) :
  ‖(1:ℂ) - s * (1 - z.val)‖ ≤ 1:=by
 have ap6 :
   (1:ℂ) - s * (1 - z.val) =
    (1 - (s:ℂ)) * (1:ℂ) + (s:ℂ) * z.val:=by ring
 rw [ap6]
 calc
  ‖(1 - (s:ℂ)) * (1:ℂ) + (s:ℂ) * z.val‖ ≤
    ‖(1 - (s:ℂ)) * (1:ℂ)‖ +
     ‖(s:ℂ) * z.val‖:=norm_add_le _ _
  _ = (1 - s) + s * ‖z.val‖:=by
   rw [norm_mul,norm_mul,norm_one,mul_one]
   have agk :
     (1:ℂ) - (s:ℂ) = ((1 - s:ℝ):ℂ):=by norm_num
   rw [agk,arz,arz,air,air,abs_of_nonneg hs0,abs_of_nonneg (sub_nonneg.mpr hs1)]
  _ ≤ 1:=by have hz:=norm_le_one z;nlinarith
lemma mz (z:af 1) {s:ℝ} (hs0:0 ≤ s) (hs1:s ≤ 1) :(s:ℂ) * bH z ∈
   Set.range (bH:af 1 → ℂ):=by
 let r:ℝ:=Real.sqrt s;have hr0:0 ≤ r:=ar0 _;have hr1:r ≤ 1:=by simpa [r] using hs1
 let w:af 1:=
  ⟨(1:ℂ) - r * (1 - z.val),by
   simpa [acg,dist_zero_right] using zs z hr0 hr1⟩
 refine ⟨w,?_⟩;unfold bH;dsimp [w,r];have ag4:(Real.sqrt s) ^ 2 = s:=avh hs0;have ar1:(Real.sqrt s:ℂ) ^ 2 = (s:ℂ):=by exact_mod_cast ag4
 rw [show (1:ℂ) -
   ((1:ℂ) - (Real.sqrt s:ℂ) * (1 - z.val)) =
    (Real.sqrt s:ℂ) * (1 - z.val) by ring]
 rw [mul_pow,ar1]
def ew (z:af 1):ℂ:=(((2:ℝ)⁻¹:ℝ):ℂ)*bH z
lemma adu :
  Continuous ew:=by unfold ew;exact continuous_const.mul uU
lemma ab2 (z:af 1) :ew z ∈ Set.range
   (bH:af 1 → ℂ):=by
 unfold ew
 exact mz
  (s:=(2:ℝ)⁻¹) z (by norm_num) (by norm_num)
def aS (z:af 2):ℝ:=Real.sqrt (1 - z.val.re ^ 2)
lemma ake (z:af 2) :
  z.val.re ^ 2≤1:=by
 have ng:Complex.normSq z.val≤1:=by
  rw [aeq]
  nlinarith [norm_le_one z,norm_nonneg z.val]
 rw [aep] at ng
 nlinarith [sq_nonneg z.val.im]
lemma c0 (z:af 2) :0≤aS z:=ar0 _
lemma gl (z:af 2) :
  aS z ^ 2=1 - z.val.re ^ 2:=by exact avh (sub_nonneg.mpr (ake z))
lemma adv (z:af 2) :
  -aS z≤z.val.im:=by
 have ng:Complex.normSq z.val≤1:=by
  rw [aeq]
  nlinarith [norm_le_one z,norm_nonneg z.val]
 rw [aep] at ng
 have hs:=gl z
 have hs0:=c0 z
 nlinarith [sq_nonneg (z.val.im+aS z)]
lemma uh (z:af 2) :
  z.val.im≤aS z:=by
 have ng:Complex.normSq z.val≤1:=by
  rw [aeq]
  nlinarith [norm_le_one z,norm_nonneg z.val]
 rw [aep] at ng
 have hs:=gl z
 have hs0:=c0 z
 nlinarith [sq_nonneg (z.val.im - aS z)]
def b7 (z:af 2):ℂ:=((z.val.re:ℂ) - (aS z:ℂ)*Complex.I) ^ 2
lemma oZ (z:af 2) :
  ‖b7 z‖=1:=by
 let a:ℂ:=
  (z.val.re:ℂ) - (aS z:ℂ)*Complex.I
 have auS:Complex.normSq a=1:=by
  rw [aep]
  simp only [a,ath,atm,Complex.mul_re,atn,avS,mul_zero,sub_zero,arT,awl,avT,mul_one,add_zero,zero_sub]
  nlinarith [gl z]
 have ar2:‖a‖=1:=by
  have awj:=norm_nonneg a
  rw [aeq] at auS
  nlinarith
 change ‖a ^ 2‖=1
 rw [norm_pow,ar2]
 norm_num
def cp (z:af 2) :af 1:=
 ⟨b7 z,by
  simp [acg,dist_zero_right,oZ z]⟩
lemma o0 :
  Continuous aS:=by unfold aS;fun_prop
lemma yC :
  Continuous b7:=by
 unfold b7;apply Continuous.pow;apply Continuous.sub
 ·exact aey.comp
   (Complex.continuous_re.comp af.continuous_val)
 ·exact
   (aey.comp o0).mul
    continuous_const
lemma iP (z:af 2) :bH (cp z) = (-4:ℂ)*(aS z:ℂ) ^ 2 *
    b7 z:=by
 let x:ℝ:=z.val.re
 let s:ℝ:=aS z
 let a:ℂ:=(x:ℂ) - (s:ℂ)*Complex.I
 have akf:x ^ 2+s ^ 2=1:=by
  dsimp [x,s]
  nlinarith [gl z]
 have auT:(x:ℂ) ^ 2+(s:ℂ) ^ 2=1:=by
  exact_mod_cast akf
 have agf:(1:ℂ) - a ^ 2 =
   2*Complex.I*(s:ℂ)*a:=by
  apply aip
  ·simp [a,pow_two]
   nlinarith [akf]
  ·simp [a,pow_two]
   ring
 have hI:(2*Complex.I:ℂ) ^ 2=-4:=by
  calc
   (2*Complex.I:ℂ) ^ 2 =
     4*(Complex.I*Complex.I):=by ring
   _=-4:=by rw [Complex.I_mul_I]; ring
 change (1 - a ^ 2) ^ 2 =
  (-4:ℂ)*(s:ℂ) ^ 2*a ^ 2
 rw [agf]
 calc
  (2*Complex.I*(s:ℂ)*a) ^ 2 =
    (2*Complex.I) ^ 2*(s:ℂ) ^ 2*a ^ 2:=by ring
  _=(-4:ℂ)*(s:ℂ) ^ 2*a ^ 2:=by rw [hI]
def c9 (z:af 2):ℂ:=
 let s:=aS z
 b7 z *
  ((s*z.val.im - 3*s ^ 2:ℝ):ℂ)
lemma aed :
  Continuous c9:=by
 unfold c9;apply yC.mul;apply aey.comp
 exact
  (o0.mul (atJ.comp af.continuous_val)).sub
    (continuous_const.mul (o0.pow 2))
lemma k0 (z:af 2) (hs:aS z≠0) :c9 z = (((3*aS z ^ 2 - aS z*z.val.im) / (4*aS z ^ 2):ℝ):ℂ) *
    bH (cp z):=by
 let s:ℝ:=aS z;let y:ℝ:=z.val.im
 have ap7 :
   s*y - 3*s ^ 2 =
    ((3*s ^ 2 - s*y) / (4*s ^ 2)) *
     (-4)*s ^ 2:=by
  have hs':s≠0:=by simpa [s] using hs
  field_simp [hs'];ring
 have aom :
   ((s*y - 3*s ^ 2:ℝ):ℂ) =
    (((3*s ^ 2 - s*y) / (4*s ^ 2):ℝ):ℂ) *
     (-4:ℂ)*(s:ℂ) ^ 2:=by exact_mod_cast ap7
 rw [iP];unfold c9
 change
  b7 z *
    ((s*y - 3*s ^ 2:ℝ):ℂ) =
   (((3*s ^ 2 - s*y) / (4*s ^ 2):ℝ):ℂ) *
    ((-4:ℂ)*(s:ℂ) ^ 2*b7 z)
 rw [aom];ring
lemma afx (z:af 2) (hs:aS z≠0) :0≤(3*aS z ^ 2 - aS z*z.val.im) /
     (4*aS z ^ 2):=by
 have afJ:0 < aS z:=(c0 z).lt_of_ne' hs;have hy:=uh z;apply div_nonneg
 ·nlinarith
 ·positivity
lemma afy (z:af 2) (hs:aS z≠0) :(3*aS z ^ 2 - aS z*z.val.im) /
     (4*aS z ^ 2)≤1:=by
 have afJ:0 < aS z:=(c0 z).lt_of_ne' hs;have hy:=adv z;rw [div_le_one (by positivity)]
 nlinarith
lemma acL (z:af 2) :c9 z ∈ Set.range
   (bH:af 1 → ℂ):=by
 by_cases hs:aS z = 0
 ·refine ⟨⟨1,by simp [acg]⟩,?_⟩
  simp [c9,hs,bH]
 ·rw [k0 z hs]
  exact mz
   (cp z)
   (afx z hs)
   (afy z hs)
lemma mU (z:af 2) (hy:z.val.im=aS z) :
  c9 z=ew (cp z):=by unfold c9 ew;rw [iP];rw [hy];norm_num;ring
lemma jG (t:unitInterval) :(af.side (0:Fin 2) t:af 2).val =
   (Circle.exp (Real.pi*(t:ℝ)):ℂ):=by
 change
  (Circle.exp (af.aP (0:Fin 2) t):ℂ) =
   (Circle.exp (Real.pi*(t:ℝ)):ℂ)
 congr 2;unfold af.aP;norm_num;ring
lemma zt (t:unitInterval) :(af.side (0:Fin 2) t:af 2).val.im =
   Real.sin (Real.pi*(t:ℝ)):=by rw [jG];exact ak2 _
lemma qk (t:unitInterval) :aS (af.side (0:Fin 2) t) =
   Real.sin (Real.pi*(t:ℝ)):=by
 let z:af 2:=af.side (0:Fin 2) t
 let θ:ℝ:=Real.pi*(t:ℝ)
 have hθ0:0≤θ:=mul_nonneg ajJ.le t.property.1
 have hθπ:θ≤Real.pi:=by
  dsimp [θ]
  nlinarith [ajJ,t.property.2]
 have anQ:0≤Real.sin θ:=
  ato hθ0 hθπ
 have pW:z.val.re=Real.cos θ:=by
  dsimp [z,θ]
  rw [jG]
  exact ak1 _
 have lb:z.val.im=Real.sin θ:=by
  simpa [z,θ] using zt t
 have hs:=gl z
 have awy:=Real.sin_sq_add_cos_sq θ
 rw [pW] at hs
 have auU:=c0 z
 change aS z=Real.sin θ
 nlinarith
lemma iw (t:unitInterval) :cp (af.side (0:Fin 2) (unitInterval.symm t)) =
   af.side (0:Fin 1) t:=by
 apply af.ext;let u:unitInterval:=unitInterval.symm t;let θ:ℝ:=Real.pi*(u:ℝ)
 have adw :
   aS (af.side (0:Fin 2) u) =
    Real.sin θ:=by simpa [θ] using qk u
 have pW :
   (af.side (0:Fin 2) u:af 2).val.re =
    Real.cos θ:=by rw [jG];exact ak1 _
 have ha :
   ((Real.cos θ:ℂ) - (Real.sin θ:ℂ)*Complex.I) =
    (Circle.exp (-θ):ℂ):=by
  apply aip
  ·simp only [ath,atm,Complex.mul_re,
    atn,avS,avT,mul_zero,zero_mul,sub_zero,aqy,ak1,Real.cos_neg]
  ·simp only [arT,atn,awl,
    atm,avS,avT,zero_mul,mul_one,add_zero,zero_sub,aqy,ak2,Real.sin_neg]
 change b7
   (af.side (0:Fin 2) u) =
  (af.side (0:Fin 1) t:af 1).val
 unfold b7;rw [adw,pW,ha]
 change ((Circle.exp (-θ):ℂ) ^ 2) =
  (Circle.exp (af.aP (0:Fin 1) t):ℂ)
 rw [pow_two,←Circle.coe_mul,←arK];apply congrArg (fun z:Circle↦(z:ℂ))
 apply aes.mpr;refine ⟨-1,?_⟩;dsimp [θ,u];simp only [af.aP,avo,arQ,div_one,Int.cast_neg,Int.cast_one,neg_mul,one_mul];ring
lemma adx (t:unitInterval) :ew (af.side (0:Fin 1) t) = c9
    (af.side (0:Fin 2) (unitInterval.symm t)):=by symm;rw [mU,iw];rw [zt];exact (qk (unitInterval.symm t)).symm
abbrev ek:=aJ.bU 0 1
def fZ:ek→yA
 | .inl z=>⟨ew z,ab2 z⟩
 | .inr z=>⟨c9 z,acL z⟩
lemma zu :
  Continuous fZ:=by apply continuous_induced_rng.2;convert adu.sumElim aed using 1;funext x;cases x<;>rfl
@[simp]
lemma ami (z:af 1) :(fZ (.inl z)).val=ew z:=rfl
@[simp]
lemma aee (z:af 2) :(fZ (.inr z)).val=c9 z:=rfl
lemma vq {x y:ek} (cb:aJ.aR 0 1 x y) :
  fZ x=fZ y:=by
 cases cb with
 | glue t=>apply aa5;exact adx t
lemma rK {x y:ek} (cb :Relation.EqvGen (aJ.aR 0 1) x y) :
  fZ x=fZ y:=by
 induction cb with
 | rel _ _ h=>exact vq h
 | refl=>rfl
 | symm _ _ _ ih=>exact ih.symm
 | trans _ _ _ _ _ qT qU=>exact qT.trans qU
def kg :
  C(aJ.cn 0 1,yA) where
 toFun:=Quotient.lift fZ fun _ _ cb ↦rK cb
 continuous_toFun:=zu.quotient_lift fun _ _ cb ↦rK cb
@[simp]
lemma vL (x:ek) :kg (@Quotient.mk'' ek (aJ.bb 0 1) x) = fZ x:=rfl
def eY (z:af 2):ℝ:=3*aS z ^ 2 - aS z*z.val.im
lemma ix (z:af 2) :
  2*aS z ^ 2≤eY z:=by have hs0:=c0 z;have hy:=uh z;unfold eY;nlinarith
lemma aeS (z:af 2) :0≤eY z:=
 (mul_nonneg (by norm_num) (sq_nonneg _)).trans
  (ix z)
lemma agD (z:af 2) (hs:aS z≠0) :
  0 < eY z:=by
 have aef:0 < aS z ^ 2:=sq_pos_of_ne_zero hs
 exact (mul_pos (by norm_num) aef).trans_le
  (ix z)
lemma lZ (z:af 2) :c9 z =
   (-(eY z):ℂ)*b7 z:=by unfold c9 eY;push_cast;ring
lemma p0 (z:af 2) :
  ‖c9 z‖=eY z:=by rw [lZ,norm_mul,oZ];rw [mul_one,norm_neg,arz,air,abs_of_nonneg (aeS z)]
lemma sR (z w:af 2) (hz:aS z≠0) (oB:c9 z=c9 w) :
  b7 z=b7 w:=by
 have ti :
   eY z=eY w:=by rw [←p0 z,←p0 w,oB]
 have as3:eY z≠0:=(agD z hz).ne';have akg:eY w≠0:=by rwa [←ti]
 rw [lZ,lZ,ti] at oB
 exact mul_left_cancel₀
  (show (-(eY w):ℂ)≠0 by exact_mod_cast neg_ne_zero.mpr akg)
  oB
def kP (z:af 2):ℂ:=(z.val.re:ℂ) - (aS z:ℂ)*Complex.I
lemma kY (z:af 2) :b7 z=kP z ^ 2:=rfl
lemma oI (z:af 2) :
  (kP z).im=-aS z:=by simp [kP]
lemma afz (z:af 2) :
  (kP z).re=z.val.re:=by simp [kP]
lemma p3 (z w:af 2) (hz:aS z≠0) (oB:b7 z=b7 w) :
  kP z=kP w:=by
 rw [kY,kY] at oB;rcases eq_or_eq_neg_of_sq_eq_sq _ _ oB with heq | ajP
 ·exact heq
 ·exfalso;have lb:=congrArg Complex.im ajP;rw [oI,Complex.neg_im,oI] at lb;have alW:0 < aS z:=(c0 z).lt_of_ne' hz;have hw0:=c0 w;linarith
lemma p4 (z w:af 2) (hz:aS z≠0) (oB:c9 z=c9 w) :
  z=w:=by
 have aaQ:=
  sR z w hz oB
 have afl:=
  p3 z w hz aaQ
 have pW:z.val.re=w.val.re:=by
  simpa only [afz] using
   congrArg Complex.re afl
 have hs:aS z=aS w:=by
  have lb:=congrArg Complex.im afl
  rw [oI,oI] at lb
  linarith
 have ti :
   eY z=eY w:=by
  rw [←p0 z,←p0 w,oB]
 have lb:z.val.im=w.val.im:=by
  have alW:0 < aS z:=
   (c0 z).lt_of_ne' hz
  unfold eY at ti
  rw [hs] at ti
  nlinarith
 apply af.ext
 exact aip pW lb
lemma po (z:af 2) (ti:eY z=0) :
  aS z=0:=by have hle:=ix z;rw [ti] at hle;have hs0:=c0 z;nlinarith [sq_nonneg (aS z)]
lemma nN (z:af 2) (hs:aS z=0) :z=af.side (0:Fin 2) 0 ∨
   z=af.side (0:Fin 2) 1:=by
 have aef:=gl z
 rw [hs] at aef
 have as4:z.val.re ^ 2=1:=by
  nlinarith
 have ng:Complex.normSq z.val≤1:=by
  rw [aeq]
  nlinarith [norm_le_one z,norm_nonneg z.val]
 rw [aep] at ng
 have lb:z.val.im=0:=by
  nlinarith [sq_nonneg z.val.im]
 rcases sq_eq_one_iff.mp as4 with pW | pW
 ·left
  apply af.ext
  rw [jG]
  apply aip
  ·simpa using pW
  ·simpa using lb
 ·right
  apply af.ext
  rw [jG]
  apply aip
  ·simpa [aqy] using pW
  ·simpa [aqy] using lb
lemma jQ (z:af 2) (hs:aS z=0) :Relation.EqvGen (aJ.aR 0 1) (.inr z:ek)
    (.inl (af.side (0:Fin 1) 0)):=by
 rcases nN z hs with hz | hz
 ·subst z
  have aii:=
   Relation.EqvGen.rel _ _
    (aJ.aR.glue (l:=0) (r:=1) (1:unitInterval))
  exact Relation.EqvGen.symm _ _ (by
   simpa [af.xi] using aii)
 ·subst z
  have aii:=
   Relation.EqvGen.rel _ _
    (aJ.aR.glue (l:=0) (r:=1) (0:unitInterval))
  exact Relation.EqvGen.symm _ _ (by simpa using aii)
lemma rr (z w:af 2) (oB:c9 z=c9 w) :Relation.EqvGen (aJ.aR 0 1)
    (.inr z:ek) (.inr w):=by
 by_cases hz:aS z=0
 ·have amj:c9 z=0:=by simp [c9,hz]
  have amk:c9 w=0:=amj▸oB.symm;have ti:eY w=0:=by rw [←p0 w,amk,norm_zero]
  have hw:=po w ti
  exact Relation.EqvGen.trans _ _ _
   (jQ z hz)
   (Relation.EqvGen.symm _ _ (jQ w hw))
 ·have heq:=p4 z w hz oB;subst w;exact Relation.EqvGen.refl _
lemma n5 (z:af 2) (hy:z.val.im=aS z) :
  ∃ t:unitInterval,af.side (0:Fin 2) t=z:=by
 have anp :
   z.val.re ^ 2+z.val.im ^ 2=1:=by
  rw [hy,gl]
  ring
 have wI:‖z.val‖=1:=by
  have ng:‖z.val‖ ^ 2=1:=by
   rw [←aeq,aep]
   simpa [pow_two] using anp
  nlinarith [norm_nonneg z.val]
 let q:Circle:=
  ⟨z.val,mem_sphere_zero_iff_norm.mpr wI⟩
 have as5:0≤q.val.arg:=by
  rw [Complex.arg_nonneg_iff]
  exact hy.trans_ge (c0 z)
 have ar5:q.val.arg≤Real.pi:=
  Complex.arg_le_pi _
 let t:unitInterval:=
  ⟨q.val.arg / Real.pi,div_nonneg as5 ajJ.le,(div_le_one ajJ).2 ar5⟩
 refine ⟨t,?_⟩
 apply af.ext
 rw [jG]
 have akh :
   Real.pi*(t:ℝ)=q.val.arg:=by
  dsimp [t]
  field_simp [ash]
 rw [akh]
 exact congrArg Subtype.val (Circle.exp_arg q)
lemma yD (z q:af 1) (zv:‖q.val‖=1) (ahx:q.val≠1) {μ:ℝ} (hμ:1≤μ) (qN :bH z=(μ:ℂ)*bH q) :
  μ≤1:=by
 let u:ℂ:=1 - z.val
 let v:ℂ:=1 - q.val
 let r:ℝ:=Real.sqrt μ
 have hμ0:0≤μ:=le_trans (by norm_num) hμ
 have hr0:0≤r:=ar0 _
 have ar6:r ^ 2=μ:=by
  exact avh hμ0
 have hr1:1≤r:=by
  rw [←Real.sqrt_one]
  exact Real.sqrt_le_sqrt hμ
 have hsq :
   u ^ 2=((r:ℂ)*v) ^ 2:=by
  dsimp [u,v,r,bH] at qN ⊢
  rw [mul_pow]
  have as6:(Real.sqrt μ:ℂ) ^ 2=(μ:ℂ):=by
   exact_mod_cast ar6
  rw [as6]
  exact qN
 rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with ao2 | anq
 ·have aml :
    z.val=1 - (r:ℂ)*(1 - q.val):=by
   dsimp [u,v] at ao2
   linear_combination -ao2
  have auV:q.val.re < 1:=by
   have hle :
     q.val.re≤1:=
    (atf q.val).trans_eq zv
   exact lt_of_le_of_ne hle fun heq ↦
    ahx (nJ q heq)
  have aon:q.val.re ^ 2+q.val.im ^ 2=1:=by
   have h:=congrArg (fun x:ℝ↦x ^ 2) zv
   rw [←aeq,aep] at h
   simpa [pow_two] using h
  have agE :
    Complex.normSq
      (1 - (r:ℂ)*(1 - q.val)) =
     1+2*r*(r - 1)*(1 - q.val.re):=by
   rw [aep]
   simp only [ath,awm,avc,arT,avu,avd,zero_sub]
   linear_combination r ^ 2*aon
  have aki:Complex.normSq z.val≤1:=by
   rw [aeq]
   nlinarith [norm_le_one z,norm_nonneg z.val]
  rw [aml,agE] at aki
  have awF:r≤1:=by
   by_contra hr
   have awG:1 < r:=lt_of_not_ge hr
   have ag5 :
     0 < 2*r*(r - 1)*(1 - q.val.re):=by
    positivity
   linarith
  nlinarith [ar6]
 ·have aml :
    z.val=1+(r:ℂ)*(1 - q.val):=by
   dsimp [u,v] at anq
   linear_combination -anq
  have auV:q.val.re < 1:=by
   have hle :
     q.val.re≤1:=
    (atf q.val).trans_eq zv
   exact lt_of_le_of_ne hle fun heq ↦
    ahx (nJ q heq)
  have aon:q.val.re ^ 2+q.val.im ^ 2=1:=by
   have h:=congrArg (fun x:ℝ↦x ^ 2) zv
   rw [←aeq,aep] at h
   simpa [pow_two] using h
  have agE :
    Complex.normSq
      (1+(r:ℂ)*(1 - q.val)) =
     1+2*r*(r+1)*(1 - q.val.re):=by
   rw [aep]
   simp only [Complex.add_re,awm,avc,ath,Complex.add_im,avu,avd,arT,zero_sub]
   linear_combination r ^ 2*aon
  have aki:Complex.normSq z.val≤1:=by
   rw [aeq]
   nlinarith [norm_le_one z,norm_nonneg z.val]
  rw [aml,agE] at aki
  have ag5 :
    0 < 2*r*(r+1)*(1 - q.val.re):=by
   have awz:0 < r:=lt_of_lt_of_le (by norm_num) hr1
   positivity
  linarith
lemma x5 (z:af 2) (hs:aS z≠0) :(2:ℝ)⁻¹ ≤ (3*aS z ^ 2 - aS z*z.val.im) /
    (4*aS z ^ 2):=by
 have afJ:0 < aS z:=(c0 z).lt_of_ne' hs;have hy:=uh z;rw [le_div_iff₀ (by positivity)]
 norm_num;nlinarith
lemma acM (z:af 2) :‖(cp z).val‖=1:=oZ z
lemma aaL (z:af 2) (hs:aS z≠0) :
  (cp z).val≠1:=by
 intro ao3;have htd:=iP z
 have anr :
   bH (cp z)=0:=by unfold bH;rw [ao3];ring
 have wH :
   (-4:ℂ)*(aS z:ℂ) ^ 2 *
     b7 z=0:=htd.symm.trans anr
 have hzero :
   (-4:ℂ)*(aS z:ℂ) ^ 2=0:=by
  rw [show b7 z=1 from ao3,
   mul_one] at wH
  exact wH
 rcases mul_eq_zero.mp hzero with as7 | aef
 ·norm_num at as7
 ·exact hs (by
   exact_mod_cast (sq_eq_zero_iff.mp aef))
lemma p5 (z:af 1) (hz:ew z=0) :
  z=af.side (0:Fin 1) 0:=by
 have htd:bH z=0:=by
  unfold ew at hz
  have ahy :
    ((((2:ℝ)⁻¹:ℝ):ℂ))≠0:=by norm_num
  exact (mul_eq_zero.mp hz).resolve_left ahy
 apply af.ext;apply mi;rw [htd]
 change 0 =
  (1 - (Circle.exp (af.aP (0:Fin 1) 0):ℂ)) ^ 2
 simp [af.aP]
lemma lf
  (z:af 1) (w:af 2)
  (oB:ew z=c9 w) :
  Relation.EqvGen
    (aJ.aR 0 1)
    (.inl z:ek) (.inr w):=by
 by_cases hs:aS w=0
 ·have amk:c9 w=0:=by
   simp [c9,hs]
  have amj:ew z=0:=oB.trans amk
  have hz:=p5 z amj
  subst z
  exact Relation.EqvGen.symm _ _
   (jQ w hs)
 ·let scale:ℝ:=
   (3*aS w ^ 2 -
     aS w*w.val.im) /
    (4*aS w ^ 2)
  have ap8 :
    c9 w =
     (scale:ℂ)*bH (cp w):=by
   simpa [scale] using k0 w hs
  have qN :
    bH z =
     ((2*scale:ℝ):ℂ) *
      bH (cp w):=by
   unfold ew at oB
   rw [ap8] at oB
   calc
    bH z =
      (2:ℂ) *
       (((((2:ℝ)⁻¹:ℝ):ℂ)) *
        bH z):=by
         norm_num
         ring
    _=(2:ℂ) *
       ((scale:ℂ) *
        bH (cp w)):=by
       rw [oB]
    _=((2*scale:ℝ):ℂ) *
       bH (cp w):=by
       push_cast
       ring
  have awA :
    2*scale≤1:=
   yD z (cp w)
    (acM w)
    (aaL w hs)
    (by
     dsimp [scale]
     nlinarith [x5 w hs])
    qN
  have aaM:scale=(2:ℝ)⁻¹:=by
   have ahy:=x5 w hs
   dsimp [scale] at ahy ⊢
   nlinarith
  have hy:w.val.im=aS w:=by
   have auW:4*aS w ^ 2≠0:=by
    positivity
   dsimp [scale] at aaM
   rw [div_eq_iff auW] at aaM
   norm_num at aaM
   have afJ:0 < aS w:=
    (c0 w).lt_of_ne' hs
   nlinarith
  have htd :
    bH z =
     bH (cp w):=by
   have auX:2*scale=1:=by
    rw [aaM]
    norm_num
   simpa [auX] using qN
  have akk:z=cp w:=by
   apply af.ext
   exact mi htd
  obtain ⟨u,hu⟩:=
   n5 w hy
  have aii:=
   Relation.EqvGen.rel _ _
    (aJ.aR.glue
     (l:=0) (r:=1) (unitInterval.symm u))
  rw [←hu] at akk ⊢
  have hc:=
   iw
    (unitInterval.symm u)
  simp only [atr] at hc aii
  rw [akk,hc]
  exact aii
lemma aeg :
  Function.Injective ew:=by
 intro z w oB;unfold ew at oB
 have ahy :
   ((((2:ℝ)⁻¹:ℝ):ℂ))≠0:=by norm_num
 have htd :
   bH z=bH w:=mul_left_cancel₀ ahy oB
 apply af.ext;exact mi htd
lemma xG {x y:ek} (cb:fZ x=fZ y) :Relation.EqvGen
   (aJ.aR 0 1) x y:=by
 cases x with
 | inl z=>
   cases y with
   | inl w=>have oB:ew z=ew w:=congrArg Subtype.val cb;have heq:=aeg oB;subst w;exact Relation.EqvGen.refl _
   | inr w=>
     exact lf z w
      (congrArg Subtype.val cb)
 | inr z=>
   cases y with
   | inl w=>
     exact Relation.EqvGen.symm _ _
      (lf w z (congrArg Subtype.val cb).symm)
   | inr w=>
     exact rr z w
      (congrArg Subtype.val cb)
lemma yE :
  Function.Injective kg:=by
 intro q r o3;induction q using arR with
 | _ x=>
   induction r using arR with
   | _ y=>apply aoJ;apply xG;simpa only [vL] using o3
lemma nC (z:af 2) (hs:aS z=0) :
  (cp z).val=1:=by
 change b7 z=1;unfold b7;rw [hs];simp only [Complex.ofReal_zero,zero_mul,sub_zero];have aef:=gl z;rw [hs] at aef
 exact_mod_cast (by nlinarith [aef] :
  z.val.re ^ 2=(1:ℝ))
lemma sS
  (q:af 1) (zv:‖q.val‖ = 1)
  (ahx:q.val ≠ 1) {a:ℝ}
  (akl:(2:ℝ)⁻¹ ≤ a) (ajo:a ≤ 1) :
  ∃ w:af 2,
   c9 w = (a:ℂ) * bH q:=by
 have aoo :
   q.val ∈ Metric.sphere (0:ℂ) 1:=by
  exact mem_sphere_zero_iff_norm.mpr zv
 obtain ⟨i,t,hit⟩:=
  af.x7
   (n:=1) (by omega) q aoo
 have hi:i = (0:Fin 1):=am5 _ _
 subst i
 let upper:af 2:=
  af.side (0:Fin 2) (unitInterval.symm t)
 have aaQ :
   cp upper = q:=by
  rw [iw]
  exact hit
 have adw:aS upper ≠ 0:=by
  intro hs
  apply ahx
  rw [←aaQ]
  exact nC
   upper hs
 let s:ℝ:=aS upper
 let y:ℝ:=s * (3 - 4 * a)
 have hs0:0 ≤ s:=c0 upper
 have afJ:0 < s:=hs0.lt_of_ne' (by
  simpa [s] using adw)
 have ar7:-1 ≤ 3 - 4 * a:=by
  nlinarith
 have ar8:3 - 4 * a ≤ 1:=by
  nlinarith
 have akm:-s ≤ y ∧ y ≤ s:=by
  dsimp [y]
  constructor<;>nlinarith
 have awH:y ^ 2 ≤ s ^ 2:=by
  exact sq_le_sq' akm.1 akm.2
 let w:af 2:=
  ⟨Complex.mk upper.val.re y,by
   rw [acg,dist_zero_right]
   have aop:=gl upper
   have ng :
     Complex.normSq (Complex.mk upper.val.re y) ≤ 1:=by
    rw [aep]
    change
     upper.val.re * upper.val.re + y * y ≤ 1
    nlinarith
   rw [aeq] at ng
   nlinarith [norm_nonneg (Complex.mk upper.val.re y)]⟩
 have agF:aS w = s:=by
  have auY:=gl w
  have aop:=gl upper
  have arX:w.val.re = upper.val.re:=by rfl
  rw [arX] at auY
  have hw0:=c0 w
  nlinarith
 have aoq:cp w = q:=by
  rw [←aaQ]
  apply af.ext
  unfold cp b7
  dsimp only [w]
  rw [agF]
 refine ⟨w,?_⟩
 have amm:aS w ≠ 0:=by
  rw [agF]
  exact afJ.ne'
 rw [k0 w amm,
  aoq]
 congr 2
 rw [agF]
 change
  (3 * s ^ 2 - s * y) / (4 * s ^ 2) = a
 dsimp [y]
 field_simp [afJ.ne']
 ring
lemma w6 (z:af 1) (hz:z.val≠1) :∃ q:af 1,∃ a:ℝ,‖q.val‖=1∧q.val≠1 ∧ 0 < a∧a≤1 ∧
     bH z=(a:ℂ)*bH q:=by
 let u:ℂ:=1 - z.val
 have hu:u≠0:=by
  intro hu0
  apply hz
  dsimp [u] at hu0
  linear_combination -hu0
 have ali:0 < Complex.normSq u:=
  Complex.normSq_pos.mpr hu
 have aor:Complex.normSq z.val≤1:=by
  rw [aeq]
  nlinarith [norm_le_one z,norm_nonneg z.val]
 have ar9:Complex.normSq u≤2*u.re:=by
  rw [aep] at aor
  rw [aep]
  dsimp [u]
  simp only [zero_sub]
  nlinarith
 have ava:0 < u.re:=by
  nlinarith
 let r:ℝ:=2*u.re / Complex.normSq u
 have ao5:0 < r:=by
  dsimp [r]
  positivity
 have awB:1≤r:=by
  dsimp [r]
  rw [le_div_iff₀ ali]
  simpa using ar9
 let agG:ℂ:=1 - (r:ℂ)*u
 have aos:Complex.normSq agG=1:=by
  rw [aep]
  simp only [agG,ath,awm,avc,arT,avu,avd,zero_sub]
  have avb:=aep u
  dsimp [r]
  field_simp [ali.ne']
  nlinarith
 have ans:‖agG‖=1:=by
  rw [aeq] at aos
  nlinarith [norm_nonneg agG]
 let q:af 1:=
  ⟨agG,by
   simp [acg,dist_zero_right,ans]⟩
 have aot:q.val≠1:=by
  intro hq
  have hmul:(r:ℂ)*u=0:=by
   dsimp [q,agG] at hq
   linear_combination -hq
  rcases mul_eq_zero.mp hmul with hr | hu0
  ·have asa:(r:ℂ)≠0:=by
    exact_mod_cast ao5.ne'
   exact asa hr
  ·exact hu hu0
 let a:ℝ:=(r ^ 2)⁻¹
 have ao6:0 < a:=by
  dsimp [a]
  positivity
 have ajo:a≤1:=by
  dsimp [a]
  rw [inv_le_one₀ (by positivity)]
  nlinarith [sq_nonneg r]
 have qN :
   bH z=(a:ℂ)*bH q:=by
  unfold bH
  change u ^ 2 =
   (a:ℂ)*(1 - q.val) ^ 2
  have asb:(1:ℂ) - q.val=(r:ℂ)*u:=by
   dsimp [q,agG]
   ring
  rw [asb,mul_pow]
  dsimp [a]
  have auZ:r≠0:=ao5.ne'
  push_cast
  field_simp [auZ]
 exact ⟨q,a,by simpa [q] using ans,
  aot,ao6,ajo,qN⟩
lemma xH :
  Function.Surjective kg:=by
 rintro ⟨x,z,rfl⟩
 by_cases hz:z.val = 1
 ·let p:af 1:=
   af.side (0:Fin 1) 0
  refine ⟨@Quotient.mk'' ek (aJ.bb 0 1) (.inl p),?_⟩
  apply aa5
  change ew p = bH z
  have hp:p.val = 1:=by
   dsimp [p]
   change
    (Circle.exp (af.aP (0:Fin 1) 0):ℂ) = 1
   simp [af.aP]
  unfold ew bH
  rw [hz,hp]
  ring
 ·obtain ⟨q,a,zv,aot,ao6,ajo,qN⟩:=
   w6 z hz
  by_cases akl:a ≤ (2:ℝ)⁻¹
  ·have hb0:0 ≤ 2 * a:=by positivity
   have hb1:2 * a ≤ 1:=by
    norm_num at akl ⊢
    linarith
   obtain ⟨v,hv⟩:=
    mz q hb0 hb1
   refine ⟨@Quotient.mk'' ek (aJ.bb 0 1) (.inl v),?_⟩
   apply aa5
   change ew v = bH z
   unfold ew
   rw [hv,qN]
   push_cast
   norm_num
   ring
  ·have ap9:(2:ℝ)⁻¹ ≤ a:=
    le_of_not_ge akl
   obtain ⟨w,hw⟩:=
    sS
     q zv aot ap9 ajo
   refine ⟨@Quotient.mk'' ek (aJ.bb 0 1) (.inr w),?_⟩
   apply aa5
   change c9 w = bH z
   rw [hw,qN]
def mV :
  aJ.cn 0 1≃ₜyA:=by
 let e:aJ.cn 0 1 ≃ yA:=
  Equiv.ofBijective kg
   ⟨yE,xH⟩
 exact Continuous.homeoOfEquivCompactToT2
  (f:=e) kg.continuous
@[simp]
lemma v7 (q:aJ.cn 0 1) :mV q=kg q:=rfl
def kr :af 1≃ₜaJ.cn 0 1:=sQ.trans mV.symm
lemma zw (t:unitInterval) :(af.side (1:Fin 2) t:af 2).val =
   (Circle.exp (Real.pi*(1+(t:ℝ))):ℂ):=by
 change
  (Circle.exp (af.aP (1:Fin 2) t):ℂ) =
   (Circle.exp (Real.pi*(1+(t:ℝ))):ℂ)
 congr 2;unfold af.aP;norm_num;ring
lemma ui (t:unitInterval) :(af.side (1:Fin 2) t:af 2).val.im =
   -Real.sin (Real.pi*(t:ℝ)):=by
 rw [zw];simp only [aqy,ak2]
 have akh :
   Real.pi*(1+(t:ℝ)) =
    Real.pi*(t:ℝ)+Real.pi:=by ring
 rw [akh,Real.sin_add_pi]
lemma q2 (t:unitInterval) :aS (af.side (1:Fin 2) t) =
   Real.sin (Real.pi*(t:ℝ)):=by
 let z:af 2:=af.side (1:Fin 2) t
 let θ:ℝ:=Real.pi*(t:ℝ)
 have hθ0:0≤θ:=mul_nonneg ajJ.le t.property.1
 have hθπ:θ≤Real.pi:=by
  dsimp [θ]
  nlinarith [ajJ,t.property.2]
 have anQ:0≤Real.sin θ:=
  ato hθ0 hθπ
 have lb:z.val.im=-Real.sin θ:=by
  simpa [z,θ] using ui t
 have ng:Complex.normSq z.val=1:=by
  have jY:=
   af.agP (1:Fin 2) t
  rw [atl,Complex.dist_eq,sub_zero] at jY
  rw [aeq,jY]
  norm_num
 rw [aep] at ng
 have aef:=gl z
 have hs0:=c0 z
 change aS z=Real.sin θ
 rw [lb] at ng
 nlinarith
lemma vr (t:unitInterval) :cp (af.side (1:Fin 2) t) =
   af.side (0:Fin 1) t:=by
 apply af.ext;let z:af 2:=af.side (1:Fin 2) t
 have adw :
   aS z=Real.sin (Real.pi*(t:ℝ)):=by simpa [z] using q2 t
 have lb :
   z.val.im=-Real.sin (Real.pi*(t:ℝ)):=by simpa [z] using ui t
 have afl :
   ((z.val.re:ℂ) -
     (aS z:ℂ)*Complex.I)=z.val:=by
  apply aip
  ·simp
  ·simp only [arT,atn,
    awl,atm,avS,avT,zero_mul,mul_one,add_zero]
   rw [adw,lb];ring
 change b7 z =
  (af.side (0:Fin 1) t:af 1).val
 unfold b7;rw [afl];rw [zw]
 change
  ((Circle.exp (Real.pi*(1+(t:ℝ))):ℂ) ^ 2) =
   (Circle.exp (af.aP (0:Fin 1) t):ℂ)
 rw [pow_two,←Circle.coe_mul,←arK];apply congrArg (fun q:Circle↦(q:ℂ))
 apply aes.mpr;refine ⟨1,?_⟩;simp only [af.aP,avo,arQ,div_one,Int.cast_one,one_mul];ring
lemma lF (z:af 2) (hy:z.val.im=-aS z) :
  c9 z=bH (cp z):=by unfold c9;rw [hy,iP];push_cast;ring
lemma afA (t:unitInterval) :c9 (af.side (1:Fin 2) t) =
   bH (af.side (0:Fin 1) t):=by rw [lF,vr];rw [ui,q2]
lemma sT (t:unitInterval) :kr (af.side (0:Fin 1) t) = @Quotient.mk'' ek (aJ.bb 0 1)
    (.inr (af.side (1:Fin 2) t)):=by apply mV.injective;rw [kr,ac6,afk,v7,vL];apply aa5;rw [yB,aee];exact (afA t).symm
def bP (r:ℕ):List ℕ:=r::List.replicate r 1
@[simp]
lemma iQ (r:ℕ) :
  (bP r).length=r+1:=by simp [bP]
@[simp]
lemma q3 (r:ℕ) :
  (bP r).sum=2*r:=by simp [bP];omega
lemma ku {r:ℕ} (hr:0 < r) :
  dm.Positive (bP r):=by
 intro w hw;simp only [bP,List.mem_cons,List.mem_replicate] at hw;rcases hw with rfl | ⟨_,rfl⟩
 ·exact hr
 ·norm_num
lemma k1 (r:ℕ) :
  bP r≠[]:=by simp [bP]
lemma v8 (r:ℕ) :(bP r).get
    ⟨0,by simp⟩=r:=by simp [bP]
lemma vs (r:ℕ) (i:Fin r) :(bP r).take (i.val+1) =
   r::List.replicate i.val 1:=by simp [bP,List.take_succ_cons]
lemma v9 (r:ℕ) (i:Fin r) :(bP r).get
    ⟨i.val+1,by
     simp only [iQ];omega⟩=1:=by simp [bP]
def i4
  {r:ℕ} (hr:0 < r) (i:Fin r)
  (t:unitInterval):unitInterval:=
 ⟨((i.val:ℝ)+(t:ℝ)) / r,
  div_nonneg (add_nonneg (ajM _) t.property.1)
   (ajM _),
  by
   rw [div_le_one (by positivity)]
   have hi:(i.val:ℝ)+1≤r:=by exact_mod_cast i.isLt
   linarith [t.property.2]⟩
def gh (r:ℕ) (hr:0 < r):Circle≃ₜCircle:=
 dm.fX
  (bP r)
  (ku hr)
  (k1 r)
def fh (r:ℕ) (hr:0 < r) :af (r+1)≃ₜaf 2:=
 af.gz
  (gh r hr)
def ee (r:ℕ):af r≃ₜaf 1:=af.gz (Homeomorph.refl Circle)
lemma xI
  (r:ℕ) (hr:0 < r) (t:unitInterval) :
  gh r hr
    (Circle.exp
     (af.aP (0:Fin (r+1)) t)) =
   Circle.exp
    (af.aP (0:Fin 2) t):=by
 have h:=
  dm.f8
   (bP r)
   (ku hr)
   (k1 r)
   ⟨0,by simp⟩ t
 rw [show af.aP (0:Fin (r+1)) t =
   2*Real.pi / (bP r).length *
    ((0:ℝ)+(t:ℝ)) by
  unfold af.aP
  simp only [iQ,
   avo,atu,zero_add]
  ring]
 unfold gh;have h':=h;simp only [atu,zero_add] at h';simp only [zero_add];rw [h'];apply aes.mpr;refine ⟨0,?_⟩
 simp only [q3,
  List.take_zero,List.sum_nil,
  v8,
  atu,zero_add,awJ,
  zero_mul,add_zero]
 unfold af.aP;simp only [avo,atu,zero_add];have akn:(r:ℝ)≠0:=by exact_mod_cast hr.ne'
 push_cast;field_simp [akn]
lemma zx
  (r:ℕ) (hr:0 < r) (i:Fin r)
  (t:unitInterval) :
  gh r hr
    (Circle.exp
     (af.aP (i.addNat 1) t)) =
   Circle.exp
    (af.aP (1:Fin 2)
     (i4 hr i t)):=by
 let j:Fin (bP r).length:=
  ⟨i.val+1,by
   simp only [iQ];omega⟩
 have h:=
  dm.f8
   (bP r)
   (ku hr)
   (k1 r) j t
 rw [show af.aP (i.addNat 1) t =
   2*Real.pi / (bP r).length *
    ((j:ℝ)+(t:ℝ)) by
  unfold af.aP
  simp only [iQ,j,
   Fin.val_addNat]
  ring]
 unfold gh;rw [h];apply aes.mpr;refine ⟨0,?_⟩
 have amc :
   (bP r).get j=1:=by dsimp [j];exact v9 r i
 rw [amc];rw [vs]
 simp only [q3,
  aoU,List.sum_replicate,
  nsmul_eq_mul,mul_one,am8,
  Nat.cast_mul,Nat.cast_ofNat,
  awJ,zero_mul,add_zero]
 unfold af.aP i4;simp only [Fin.val_one,arQ];have akn:(r:ℝ)≠0:=by exact_mod_cast hr.ne'
 push_cast;field_simp [akn];ring
lemma rL (r:ℕ) (hr:0 < r) (t:unitInterval) :fh r hr (af.side (0:Fin (r+1)) t) =
   af.side (0:Fin 2) t:=by
 unfold fh
 change
  af.gz
    (gh r hr)
    (af.bo (r+1) (Circle.exp (af.aP (0:Fin (r+1)) t))) =
   af.bo 2
    (Circle.exp (af.aP (0:Fin 2) t))
 rw [af.gC,xI]
lemma ab3 (r:ℕ) (hr:0 < r) (i:Fin r) (t:unitInterval) :fh r hr (af.side (i.addNat 1) t) = af.side (1:Fin 2)
    (i4 hr i t):=by
 unfold fh
 change
  af.gz
    (gh r hr)
    (af.bo (r+1) (Circle.exp (af.aP (i.addNat 1) t))) =
   af.bo 2
    (Circle.exp (af.aP (1:Fin 2) (i4 hr i t)))
 rw [af.gC,zx]
lemma kl (r:ℕ) (hr:0 < r) (i:Fin r) (t:unitInterval) :ee r (af.side i t) = af.side (0:Fin 1)
    (i4 hr i t):=by
 unfold ee
 change
  af.gz
    (Homeomorph.refl Circle)
    (af.bo r (Circle.exp (af.aP i t))) =
   af.bo 1
    (Circle.exp (af.aP (0:Fin 1) (i4 hr i t)))
 rw [af.gC];apply congrArg (af.bo 1);apply aes.mpr;refine ⟨0,?_⟩;unfold af.aP i4;simp only [avo,atu,arQ,zero_add,div_one,awJ,zero_mul,add_zero];ring
def dt (r:ℕ) (hr:0 < r) :aJ.bU 0 r≃ₜek:=
 Homeomorph.sumCongr
  (Homeomorph.refl (af 1))
  (fh r hr)
@[simp]
lemma aiB (r:ℕ) (hr:0 < r) (z:af 1) :dt r hr (.inl z)=.inl z:=rfl
@[simp]
lemma zy (r:ℕ) (hr:0 < r) (z:af (r+1)) :dt r hr (.inr z) = .inr (fh r hr z):=rfl
lemma w7 (r:ℕ) (hr:0 < r) (t:unitInterval) :(fh r hr).symm (af.side (0:Fin 2) t) =
   af.side (0:Fin (r+1)) t:=by apply (fh r hr).injective;rw [afk,rL]
lemma zz (r:ℕ) (hr:0 < r) {x y:aJ.bU 0 r} (cb:aJ.aR 0 r x y) :aJ.aR 0 1 (dt r hr x)
   (dt r hr y):=by
 cases cb with
 | glue t=>
   change
    aJ.aR 0 1
     (.inl (af.side (0:Fin 1) t))
     (.inr (fh r hr (af.side (0:Fin (r+1)) (unitInterval.symm t))))
   rw [rL];exact aJ.aR.glue t
lemma xJ (r:ℕ) (hr:0 < r) {x y:ek} (cb:aJ.aR 0 1 x y) :aJ.aR 0 r ((dt r hr).symm x)
   ((dt r hr).symm y):=by
 cases cb with
 | glue t=>
   change
    aJ.aR 0 r
     (.inl (af.side (0:Fin 1) t))
     (.inr ((fh r hr).symm (af.side (0:Fin 2) (unitInterval.symm t))))
   rw [w7];exact aJ.aR.glue t
lemma aby (r:ℕ) (hr:0 < r) (x y:aJ.bU 0 r) :Relation.EqvGen (aJ.aR 0 r) x y ↔ Relation.EqvGen (aJ.aR 0 1) (dt r hr x)
    (dt r hr y):=by
 constructor
 ·intro cb;induction cb with
  | rel _ _ h=>
    exact Relation.EqvGen.rel _ _
     (zz r hr h)
  | refl=>exact Relation.EqvGen.refl _
  | symm _ _ _ ih=>exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ qT qU=>exact Relation.EqvGen.trans _ _ _ qT qU
 ·intro cb;let e:=dt r hr
  have asc :
    ∀ {u v:ek},
     Relation.EqvGen
       (aJ.aR 0 1)
       u v →
      Relation.EqvGen
       (aJ.aR 0 r)
       (e.symm u) (e.symm v):=by
   intro u v huv;induction huv with
   | rel _ _ h=>
     exact Relation.EqvGen.rel _ _
      (xJ r hr h)
   | refl=>exact Relation.EqvGen.refl _
   | symm _ _ _ ih=>exact Relation.EqvGen.symm _ _ ih
   | trans _ _ _ _ _ qT qU=>exact Relation.EqvGen.trans _ _ _ qT qU
  simpa only [e,ail] using
   asc cb
def mW (r:ℕ) (hr:0 < r) :aJ.cn 0 r ≃ₜ aJ.cn 0 1:=
 Homeomorph.Quotient.congr
  (dt r hr)
  (aby r hr)
@[simp]
lemma yF (r:ℕ) (hr:0 < r) (x:aJ.bU 0 r) :mW r hr (@Quotient.mk'' (aJ.bU 0 r) (aJ.bb 0 r) x) = @Quotient.mk'' ek (aJ.bb 0 1) (dt r hr x):=rfl
def c8 (r:ℕ) (hr:0 < r) :af r≃ₜaJ.cn 0 r:=
 (ee r).trans
  (kr.trans (mW r hr).symm)
lemma vt (r:ℕ) (hr:0 < r) (i:Fin r) (t:unitInterval) :c8 r hr (af.side i t) = @Quotient.mk'' (aJ.bU 0 r) (aJ.bb 0 r)
    (.inr (af.side (i.addNat 1) t)):=by
 apply (mW r hr).injective;rw [c8,ac6,ac6,afk,yF,zy,kl,ab3]
 exact sT
  (i4 hr i t)
end vo
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
namespace aa
open av
namespace P2
lemma zA {P:aa} {cut:ar P} (aH:cut.left=[]) :
  cut.left.length=0:=by grind
def da (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (_hleft:cut.left=[]) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) :Fin cut.right.length:=⟨(i.val+ez P cut ab) % cut.right.length,ari _ hr⟩
@[simp]
lemma agM (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) :(da P cut ab aH hr i).val = (i.val+ez P cut ab) % cut.right.length:=rfl
lemma fc (P:aa) (cut:ar P) (aH:cut.left=[]) :(P.boundary cut.face.face).length =
   cut.right.length:=by rw [es,aH];simp
lemma lx (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) :Function.Injective (da
    P cut ab aH hr):=by intro i j hij;have h:=am6 (ez P _ _) (congrArg Fin.val hij);rw [Nat.ModEq,←fc P _ aH,ais i.isLt,ais j.isLt] at h;exact af6 h
lemma rt (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) :Function.Surjective (da P cut ab aH hr):=((ait _).2 ⟨lx ..,
  by simpa using fc P _ aH⟩).2
lemma rX (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) :cut.right[(da P cut ab aH hr i).val] =
   (P.boundary cut.face.face)[i.val]:=by
 have h:=congrArg (·[i.val]?) (lV P _ ab);rw [asd (by simp [aH,←fc])] at h
 simpa [aH,amV (ari _ hr)] using h
def gB {l:ℕ} (hl:l=0) :af 1≃ₜaf (l+1):=af.fW (by omega) 0
lemma ql {l:ℕ} (hl:l=0) (t:unitInterval) :gB hl (af.side (0:Fin 1) t) =
   af.side (Fin.last l) t:=by
 rw [gB,af.d5 (by omega) (by omega) 0 (0:Fin 1) t]
 congr 2;exact af6 (by simp [hl])
def eZ {l r:ℕ} (hl:l=0) :aJ.bU 0 r ≃ₜ aJ.bU l r:=
 Homeomorph.sumCongr
  (gB hl)
  (Homeomorph.refl (af (r+1)))
lemma wa {l r:ℕ} (hl:l=0) {x y:aJ.bU 0 r} (cb:aJ.aR 0 r x y) :aJ.aR l r (eZ hl x)
   (eZ hl y):=by
 cases cb with
 | glue t=>show aJ.aR l r (.inl (gB _ (af.side (0:Fin 1) t))) _;rw [ql];exact .glue t
lemma vu {l:ℕ} (hl:l=0) (t:unitInterval) :(gB hl).symm (af.side (Fin.last l) t) =
   af.side (0:Fin 1) t:=by apply (gB _).injective;rw [afk,ql]
lemma uV {l r:ℕ} (hl:l=0) {x y:aJ.bU l r} (cb:aJ.aR l r x y) :aJ.aR 0 r ((eZ hl).symm x)
   ((eZ hl).symm y):=by
 cases cb with
 | glue t=>show aJ.aR 0 r (.inl ((gB _).symm _)) _;rw [vu];exact .glue t
lemma yG {l r:ℕ} (hl:l=0) (x y:aJ.bU 0 r) :Relation.EqvGen (aJ.aR 0 r) x y ↔ Relation.EqvGen (aJ.aR l r) (eZ hl x)
    (eZ hl y):=by
 exact ⟨fun h=>Quot.eqvGen_exact (congrArg (Quot.map _ fun _ _ h=>wa _ h) (arA h)),
  fun h=>by simpa using Quot.eqvGen_exact (congrArg (Quot.map _ fun _ _ h=>uV hl h) (arA h))⟩
def pb {l r:ℕ} (hl:l=0) :aJ.cn 0 r ≃ₜ aJ.cn l r:=
 Homeomorph.Quotient.congr
  (eZ hl)
  (yG hl)
@[simp]
lemma afB {l r:ℕ} (hl:l=0) (z:af (r+1)) :pb hl (@Quotient.mk'' (aJ.bU 0 r) (aJ.bb 0 r) (.inr z)) = @Quotient.mk'' (aJ.bU l r) (aJ.bb l r) (.inr z):=rfl
def dc (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) :af (P.boundary cut.face.face).length ≃ₜ aJ.cn cut.left.length cut.right.length:=
 (af.fW (fc P cut aH) (ez P cut ab)).trans
  ((vo.c8 cut.right.length hr).trans (pb (zA aH)))
lemma kh (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) (t:unitInterval) :dc P cut ab aH hr (af.side i t) = @Quotient.mk'' (aJ.bU cut.left.length cut.right.length) (aJ.bb cut.left.length cut.right.length) (.inr (af.side ((da
       P cut ab aH hr i).addNat 1) t)):=by rw [dc,ac6,ac6,af.d5 (fc P _ aH) hr,vo.vt];congr 3
def fe (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :af (P.boundary cut.face.face).length → (split P cut).aI (aN P cut ah):=
 d7 P cut ab ah ∘
  dc
   P cut ab aH hr
lemma qa (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :Continuous (fe P cut ab aH hr ah):=
 (m4 P ..).comp
  (dc ..).continuous
lemma tj (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (i:Fin (P.boundary cut.face.face).length) (t:unitInterval) :fe P cut ab aH hr ah (af.side i t) = (split P cut).bj (aN P cut ah) ⟨bf P cut,af.side (bX P cut ab ((da
        P cut ab aH hr i).addNat 1)) t⟩:=by rw [fe,aoH,kh];simp [dn,qi]
def ip (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (f:P.Face) :af (P.boundary f).length → (split P cut).aI
    (aN P cut ah):=by
 classical
 by_cases a3:f=cut.face.face
 ·subst f
  exact fe
   P cut ab aH hr ah
 ·exact gw P cut a3 ah
lemma uW (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (f:P.Face) :Continuous (ip
   P cut ab aH hr ah f):=by
 by_cases a3:f=cut.face.face
 ·subst f;simpa [ip] using qa ..
 ·simpa [ip,a3] using qZ P _ a3 _
def cz (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :P.aF → (split P cut).aI (aN P cut ah):=
 fun x=>ip
  P cut ab aH hr ah x.1 x.2
lemma vv (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :Continuous (cz P cut ab aH hr ah):=continuous_sigma (uW _ _ _ _ _ _)
@[simp]
lemma oJ (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (z:af (P.boundary cut.face.face).length) :cz P cut ab aH hr ah ⟨cut.face.face,z⟩ = fe
    P cut ab aH hr ah z:=by
 simp [cz,ip]
@[simp]
lemma kQ (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) {f:P.Face} (a3:f≠cut.face.face) (z:af (P.boundary f).length) :cz P cut ab aH hr ah ⟨f,z⟩ =
   gw P cut a3 ah z:=by
 simp [cz,ip,a3]
lemma tk (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (i:Fin (P.boundary cut.face.face).length) (t:unitInterval) :cz P cut ab aH hr ah ⟨cut.face.face,af.side i t⟩ = (split P cut).bj (aN P cut ah) ⟨bf P cut,af.side (bX P cut ab ((da
        P cut ab aH hr i).addNat 1)) t⟩:=by rw [oJ,tj]
lemma tl (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) {f:P.Face} (a3:f≠cut.face.face) (i:Fin (P.boundary f).length) (t:unitInterval) :cz P cut ab aH hr ah ⟨f,af.side i t⟩ = (split P cut).bj (aN P cut ah) ⟨a8 P cut f,af.side
      (eh P cut a3 i) t⟩:=by rw [kQ,gw,jC]
def ct (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (o:P.an) :
  (split P cut).an:=by
 classical
 rcases o with ⟨f,i⟩
 by_cases a3:f=cut.face.face
 ·subst f
  exact
   ⟨bf P cut,bX P cut ab ((da P cut ab aH hr i).addNat 1)⟩
 ·exact
   ⟨a8 P cut f,eh P cut a3 i⟩
@[simp]
lemma iI (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (i:Fin (P.boundary cut.face.face).length) :ct P cut ab aH hr ⟨cut.face.face,i⟩ = ⟨bf P cut,bX P cut ab ((da
      P cut ab aH hr i).addNat 1)⟩:=by
 simp [ct]
@[simp]
lemma rY (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) {f:P.Face} (a3:f≠cut.face.face) (i:Fin (P.boundary f).length) :ct P cut ab aH hr ⟨f,i⟩ = ⟨a8 P cut f,
    eh P cut a3 i⟩:=by
 simp [ct,a3]
lemma l0 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (o:P.an) (t:unitInterval) :cz P cut ab aH hr ah ((P.aX o).point t) = (split P cut).bj (aN P cut ah) (((split P cut).aX (ct
      P cut ab aH hr o)).point t):=by
 rcases o with ⟨f,i⟩;by_cases a3:f=cut.face.face
 ·subst f;simp;convert tk _ _ _ _ _ _ i t using 1<;>rfl
 ·simp [a3];convert tl _ _ _ _ _ _ a3 i t using 1<;>rfl
lemma m5 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (o:P.an) :(ct P cut ab aH hr o).bg =
   P1.dJ o.bg:=by
 rcases o with ⟨f,i⟩;rcases eq_or_ne f cut.face.face with rfl | a3
 ·rw [iI,an.vz,
   af2,amW (cx P _)]
  erw [amW (cG P _ ab),aqY];exact congrArg P1.dJ (rX _ _ _ _ _ i)
 ·rw [rY _ _ _ _ _ a3 i,an.vz,
   af2,amW (cH P _ a3)]
  erw [aqY];rfl
@[simp]
lemma m6 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (o:P.an) :(ct P cut ab aH hr o).edge =
   o.edge.castSucc:=by rw [an.edge,m5];exact P1.nX o.bg
lemma ru (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) :Function.Injective (ct
    P cut ab aH hr):=by
 rintro ⟨f,i⟩ ⟨g,j⟩ h
 rcases eq_or_ne f cut.face.face with rfl | hf<;>rcases eq_or_ne g cut.face.face with rfl | hg<;>
  simp_all [bX,eh,(aaj ..).eq_iff,qE,(qE P _ _).symm]
 ·exact lx _ _ _ aH hr (af6 h)
 obtain ⟨rfl,h⟩:=h;simp_all [aoM]
def eC (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (pairing:P.ao) :
  (split P cut).ao where
 source:=
  ct
   P cut ab aH hr pairing.source
 target:=
  ct
   P cut ab aH hr pairing.target
 bB h:=pairing.bB (ru _ _ _ _ _ h)
 bL:=by simpa [bu,←ds] using pairing.bL
 ca:=by simpa [bu,←ds] using pairing.ca
 direction:=pairing.direction
 compatible:=by have h:=pairing.compatible;revert h;cases pairing.direction<;>simp [m5]<;>intro h<;>rw [h]<;>exact P2.aaf _
lemma vw (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (pairing:P.ao) (t:unitInterval) :cz P cut ab aH hr ah (pairing.aw.source.point t) = cz P cut ab aH hr ah (pairing.aw.target.point
     (pairing.aw.parameter t)):=by
 rw [ao.j3,ao.j4,l0,l0]
 simpa [eC,aO.bY.parameter] using
  (split P _).fH
   (aN P _ ah)
   (eC ..) t
lemma oK (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) {x y:P.aF} (cb:P.a6 ah x y) :cz P cut ab aH hr ah x = cz
    P cut ab aH hr ah y:=by
 induction cb with
 | rel _ _ h=>rcases h with ⟨_,⟨q,rfl⟩,t⟩; exact vw _ _ _ _ _ _ q t
 | _=>simp_all
def b6 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :aJ.cn cut.left.length cut.right.length → P.aI ah:=
 fun q=>
  P.bj ah
   ⟨cut.face.face,(dc P cut ab aH hr).symm q⟩
lemma jX (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :Continuous (b6 P cut ab aH hr ah):=
 (P.gy _).comp
  (continuous_sigmaMk.comp (dc ..).symm.continuous)
@[simp]
lemma jD (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (z:af (P.boundary cut.face.face).length) :b6 P cut ab aH hr ah (dc P cut ab aH hr z) =
   P.bj ah ⟨cut.face.face,z⟩:=by simp [b6]
def eA (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :af ((split P cut).boundary (a8 P cut cut.face.face)).length → P.aI ah:=
 b6
   P cut ab aH hr ah ∘
  el P cut ab
lemma nh (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :Continuous (eA P cut ab aH hr ah):=
 (jX ..).comp
  (kO P _ _)
def dq (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :af ((split P cut).boundary (bf P cut)).length → P.aI ah:=
 b6
   P cut ab aH hr ah ∘
  fq P cut ab
lemma n6 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :Continuous (dq P cut ab aH hr ah):=
 (jX ..).comp
  (lu P _ _)
def cI (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (f:P.Face) :af ((split P cut).boundary (a8 P cut f)).length →
   P.aI ah:=by
 classical
 by_cases a3:f=cut.face.face
 ·subst f
  exact eA
   P cut ab aH hr ah
 ·exact i2 P cut a3 ah
lemma q4 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (f:P.Face) :Continuous (cI
   P cut ab aH hr ah f):=by
 by_cases a3:f=cut.face.face
 ·subst f;simpa [cI] using nh ..
 ·simpa [cI,a3] using o9 P _ a3 _
def hX (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (j:Fin (P.faces.length+1)) :af ((split P cut).boundary (aC P cut j)).length → P.aI ah:=
 Fin.lastCases
  (dq P cut ab aH hr ah)
  (fun f=>cI P cut ab aH hr ah f)
  j
@[simp]
lemma rZ (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :hX P cut ab aH hr ah (Fin.last P.faces.length) = dq P cut ab aH hr ah:=Fin.lastCases_last
@[simp]
lemma qb (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (f:P.Face) :hX P cut ab aH hr ah f.castSucc = cI P cut ab aH hr ah f:=awb f
lemma pq (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (j:Fin (P.faces.length+1)) :Continuous (hX
   P cut ab aH hr ah j):=by induction j using Fin.lastCases<;>simp;exacts [n6 ..,q4 ..]
def ko (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (q:(split P cut).Face) :af ((split P cut).boundary q).length →
   P.aI ah:=by
 let j:=(aC P cut).symm q;have hq:aC P cut j=q:=(aC P cut).apply_symm_apply q
 exact hq▸hX
  P cut ab aH hr ah j
lemma sU (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (q:(split P cut).Face) :Continuous (ko
   P cut ab aH hr ah q):=by exact pq ..
@[simp]
lemma agb (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (f:P.Face) :ko P cut ab aH hr ah (a8 P cut f) = cI
    P cut ab aH hr ah f:=by exact qb _ _ _ _ _ _ f
@[simp]
lemma afK (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :ko P cut ab aH hr ah (bf P cut) = dq
    P cut ab aH hr ah:=by exact rZ ..
def bm (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :(split P cut).aF → P.aI ah:=
 fun x=>ko
  P cut ab aH hr ah x.1 x.2
lemma tn (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :Continuous (bm P cut ab aH hr ah):=continuous_sigma (sU _ _ _ _ _ _)
@[simp]
lemma nD (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (f:P.Face) (z:af ((split P cut).boundary (a8 P cut f)).length) :bm P cut ab aH hr ah ⟨a8 P cut f,z⟩ = cI
    P cut ab aH hr ah f z:=by simp [bm]
@[simp]
lemma uj (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (z:af ((split P cut).boundary (bf P cut)).length) :bm P cut ab aH hr ah ⟨bf P cut,z⟩ = dq
    P cut ab aH hr ah z:=by simp [bm]
@[simp]
lemma r0 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :cI P cut ab aH hr ah cut.face.face = eA
    P cut ab aH hr ah:=by
 simp [cI]
@[simp]
lemma r2 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) {f:P.Face} (a3:f≠cut.face.face) :cI P cut ab aH hr ah f =
   i2 P cut a3 ah:=by
 simp [cI,a3]
@[simp]
lemma acN (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (z:af (cut.left.length+1)) :eA P cut ab aH hr ah (br P cut ab z) = b6 P cut ab aH hr ah (@Quotient.mk'' (aJ.bU cut.left.length cut.right.length) (aJ.bb cut.left.length cut.right.length)
     (.inl z)):=by simp [eA]
@[simp]
lemma adC (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (z:af (cut.right.length+1)) :dq P cut ab aH hr ah (bI P cut ab z) = b6 P cut ab aH hr ah (@Quotient.mk'' (aJ.bU cut.left.length cut.right.length) (aJ.bb cut.left.length cut.right.length)
     (.inr z)):=by simp [dq]
lemma kZ (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) {f:P.Face} (a3:f≠cut.face.face) (z:af (P.boundary f).length) :bm P cut ab aH hr ah ⟨a8 P cut f,eR P cut a3 z⟩ =
   P.bj ah ⟨f,z⟩:=by simp_all
lemma jR (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (z:af (cut.left.length+1)) :bm P cut ab aH hr ah ⟨a8 P cut cut.face.face,br P cut ab z⟩ = b6 P cut ab aH hr ah (@Quotient.mk'' (aJ.bU cut.left.length cut.right.length) (aJ.bb cut.left.length cut.right.length)
     (.inl z)):=by simp_all
lemma g2 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (z:af (cut.right.length+1)) :bm P cut ab aH hr ah ⟨bf P cut,bI P cut ab z⟩ = b6 P cut ab aH hr ah (@Quotient.mk'' (aJ.bU cut.left.length cut.right.length) (aJ.bb cut.left.length cut.right.length)
     (.inr z)):=by simp_all
lemma tp (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (t:unitInterval) :bm P cut ab aH hr ah ⟨a8 P cut cut.face.face,br P cut ab (af.side (Fin.last cut.left.length) t)⟩ = bm P cut ab aH hr ah ⟨bf P cut,bI P cut ab (af.side (0:Fin (cut.right.length+1))
       (unitInterval.symm t))⟩:=by rw [jR,g2];exact congrArg _ (aoJ (.rel _ _ (aJ.aR.glue t)))
lemma pu (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (o:P.an) (t:unitInterval) :bm P cut ab aH hr ah (((split P cut).aX (ct P cut ab aH hr o)).point t) =
   P.bj ah ((P.aX o).point t):=by
 rcases o with ⟨f,i⟩;by_cases a3:f=cut.face.face
 ·subst f;rw [iI];change bm _ _ _ _ _ _ ⟨bf P _,af.side (bX P _ ab ((da _ _ _ _ _ i).addNat 1)) t⟩=_;rw [←iG,g2,←kh,jD]; rfl
 ·simp [a3];change bm _ _ _ _ _ _ ⟨a8 P _ f,af.side (eh P _ a3 i) t⟩=_;rw [←jC,kZ]; rfl
lemma gY (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (q:(split P cut).an) (e:P.Edge) (fB:q.edge=e.castSucc) :∃ o:P.an,ct
    P cut ab aH hr o=q:=by
 rcases q with ⟨qf,j⟩;rcases jb P _ qf with ⟨f,rfl⟩ | rfl
 ·by_cases a3:f=cut.face.face
  ·subst f;have:=cB P _ ab;have:=zA aH
   have hq:(⟨a8 P _ cut.face.face,j⟩:(split P _).an) =
     bF P _ ab:=by simp [bF,true_and];omega
   exact (P1.du e ((hq▸fB).symm.trans (dV ..))).elim
  ·exact ⟨⟨f,⟨j.val,d0 P _ a3▸j.isLt⟩⟩,
    by simp [a3,eh]⟩
 ·by_cases hj:j.val=0
  ·have hq:(⟨bf P _,j⟩:(split P _).an) =
     b3 P _ ab:=by simp [b3,aoM,hj]
   exact (P1.du e ((hq▸fB).symm.trans (gX ..))).elim
  ·have:=cM P _ ab;obtain ⟨i,hi⟩:=rt P _ ab aH hr ⟨j.val - 1,by omega⟩
   refine ⟨⟨cut.face.face,i⟩,?_⟩;rw [iI];simp [aoM,bX,hi];omega
lemma kT
  (P:aa) (cut:ar P)
  (ab:cut.face.orientation=false)
  (aH:cut.left=[]) (hr:0 < cut.right.length)
  (ah:P.ag)
  (q:(split P cut).ao) (e:P.Edge)
  (lE:q.source.edge=e.castSucc) :
  ∃ r:P.ao,
   eC
    P cut ab aH hr r=q:=by
 have ht:=(et q).trans lE;obtain ⟨s,hs⟩:=gY _ _ _ _ _ q.source e lE;obtain ⟨u,hu⟩:=gY _ _ _ _ _ q.target e ht
 have hse:s.edge=e:=aj3 _
  (by rw [←m6 P _ ab aH hr,hs,lE])
 have hue:u.edge=e:=aj3 _
  (by rw [←m6 P _ ab aH hr,hu,ht])
 have hI:=fun hb=>q.bL (by
  rw [lE,←hse];exact (ds P _ _).symm.trans hb)
 obtain ⟨r,hrs⟩:=ah.pB s hI;obtain ⟨_,_,hU⟩:=ah.gK s hI
 have hrt:=(hU r.target ⟨fun h=>r.bB (hrs.trans h),
  (et r).trans (congrArg _ hrs)⟩).trans
  (hU u ⟨fun h=>q.bB (hs.symm.trans (by rw [h]; exact hu)),hue.trans hse.symm⟩).symm
 have h1:(eC P _ ab aH hr r).source=q.source:=by simp [eC,hrs,hs]
 have h2:(eC P _ ab aH hr r).target=q.target:=by simp [eC,hrt,hu]
 exact ⟨r,jo _ q h1 h2
  (jn _ q h1 h2)⟩
lemma n7 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (t:unitInterval) :bm P cut ab aH hr ah (((split P cut).aX (bF P cut ab)).point t) = bm P cut ab aH hr ah (((split P cut).aX (b3 P cut ab)).point
       (unitInterval.symm t)):=by
 rw [←jN,←jO]
 exact tp
  _ _ _ _ _ _ t
lemma tq (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (q:(split P cut).ao) (t:unitInterval) :bm P cut ab aH hr ah (q.aw.source.point t) = bm P cut ab aH hr ah (q.aw.target.point
          (q.aw.parameter t)):=by
  rcases avD q.source.edge with ⟨e,fB⟩ | fB
  · obtain ⟨r,rfl⟩:=kT _ _ ab aH hr ah _ _ fB
    simpa [eC,pu,aO.bY.parameter] using P.fH _ r t
  rcases iO P _ _ ah q.source fB with hs | hs<;>
  rcases iO P _ ab ah q.target
    ((et q).trans fB) with ht | ht<;>
  first
  | exact (q.bB (hs.trans ht.symm)).elim
  | have:q.direction=.opposite:=by have:=q.compatible;revert this;cases q.direction<;>simp [hs,ht]
    simp [hs,ht,this,aO.bY.parameter,aO.cF.fA,n7]
lemma m7 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) {x y:(split P cut).aF} (cb :(split P cut).a6 (aN P cut ah) x y) :bm P cut ab aH hr ah x = bm
    P cut ab aH hr ah y:=by
 induction cb with
 | rel _ _ h=>rcases h with ⟨_,⟨q,rfl⟩,t⟩; exact tq _ _ _ _ _ _ q t
 | _=>simp_all
def k2 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :P.aI ah → (split P cut).aI (aN P cut ah):=
 Quotient.lift
  (cz P cut ab aH hr ah)
  (fun _ _ cb=>oK P cut ab aH hr ah cb)
def j1 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :(split P cut).aI (aN P cut ah) → P.aI ah:=
 Quotient.lift
  (bm P cut ab aH hr ah)
  (fun _ _ cb=>m7 P cut ab aH hr ah cb)
@[simp]
lemma qc (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (x:P.aF) :k2 P cut ab aH hr ah (P.bj ah x) = cz P cut ab aH hr ah x:=rfl
@[simp]
lemma o1 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (y:(split P cut).aF) :j1 P cut ab aH hr ah ((split P cut).bj (aN P cut ah) y) = bm P cut ab aH hr ah y:=rfl
lemma o2 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (q:aJ.cn cut.left.length cut.right.length) :j1 P cut ab aH hr ah (d7 P cut ab ah q) = b6
    P cut ab aH hr ah q:=by
 induction q using arR
 case _ x=>rcases x with z | z; rw [gD];exacts [jR _ _ _ _ _ _ z,g2 _ _ _ _ _ _ z]
lemma jS (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (q:aJ.cn cut.left.length cut.right.length) :k2 P cut ab aH hr ah (b6 P cut ab aH hr ah q) =
   d7 P cut ab ah q:=by rw [b6];simp [fe]
lemma p6 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (x:P.aF) :j1 P cut ab aH hr ah (cz P cut ab aH hr ah x) =
   P.bj ah x:=by
 rcases x with ⟨f,z⟩;by_cases a3:f=cut.face.face
 ·subst f;rw [oJ];erw [o2,jD]
 ·rw [kQ _ _ _ _ _ _ a3,gw,
   o1,kZ]
lemma pv (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) (y:(split P cut).aF) :k2 P cut ab aH hr ah (bm P cut ab aH hr ah y) = (split P cut).bj
    (aN P cut ah) y:=by
 rcases y with ⟨q,z⟩;rcases jb P _ q with ⟨f,rfl⟩ | rfl
 ·by_cases a3:f=cut.face.face
  ·subst f;rw [nD,r0];erw [jS,jP]
  ·rw [nD,r2 _ _ _ _ _ _ a3];erw [qc,kQ _ _ _ _ _ _ a3,gw];simp
 ·rw [uj];erw [jS,kx]
def ts (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :dj P (split P cut) ah
   (aN P cut ah) where
 aam:=
  cz
   P cut ab aH hr ah
 wh:=
  bm
   P cut ab aH hr ah
 u1:=vv _ _ _ _ _ _
 tO:=tn _ _ _ _ _ _
 uu _ _:=oK _ _ _ _ _ _
 r5 _ _:=m7 _ _ _ _ _ _
 wj:=p6 _ _ _ _ _ _
 u2:=pv _ _ _ _ _ _
lemma l1 (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (aH:cut.left=[]) (hr:0 < cut.right.length) (ah:P.ag) :P.bd (split P cut) ah (aN P cut ah):=(ts P _ ab aH hr _).bK
lemma tu (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (hl:0 < cut.left.length) (jj:cut.right=[]) (ah:P.ag) :P.bd (split P cut) ah
   (aN P cut ah):=(l1 P cut.swap (by simpa  using ab)
  (by simpa [ar.swap] using jj) (by simpa [ar.swap] using hl) _).trans
  ((aaI P _).bK _ (aN P _ ah))
lemma ly (P:aa) (cut:ar P) (ab:cut.face.orientation=false) (sV :(cut.left=[]∧0 < cut.right.length) ∨ (0 < cut.left.length∧cut.right=[])) (ah:P.ag) :P.bd (split P cut) ah
   (aN P cut ah):=sV.elim (fun h=>l1 P _ ab h.1 h.2 _)
  fun h=>tu P _ ab h.1 h.2 _
lemma r3 (P:aa) (cut:ar P) (ab:cut.face.orientation=true) (sV :(cut.left=[]∧0 < cut.right.length) ∨ (0 < cut.left.length∧cut.right=[])) (ah:P.ag) :P.bd (split P cut) ah
   (aN P cut ah):=by
 refine (ly P cut.flip
  (by simp [cD.flip,ab]) ?_ _).trans
  ((rJ P _).bK _ (aN P _ ah))
 rcases sV with ⟨h1,h2⟩ | ⟨h1,h2⟩<;>simp_all [ar.flip,a5]
lemma xK (P:aa) (cut:ar P) (sV :(cut.left=[]∧0 < cut.right.length) ∨ (0 < cut.left.length∧cut.right=[])) (ah:P.ag) :P.bd (split P cut) ah
   (aN P cut ah):=by cases ab:cut.face.orientation;exacts [ly P _ ab sV _,r3 P _ ab sV _]
end P2
end aa
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
namespace aa
structure b2 where
 presentation:aa
 valid:presentation.ag
namespace b2
instance:Coe b2 aa:=⟨b2.presentation⟩
end b2
inductive gJ:b2→b2→Prop
 | afY {P Q:b2}
   (h:gu P.presentation Q.presentation) :
   gJ P Q
 | amn {P Q:b2}
   (h:Nonempty (ax P.presentation Q.presentation) ∨ Nonempty (ax Q.presentation P.presentation)) :
   gJ P Q
 | as8 {P:b2}
   (cut:ar P.presentation)
   (sV :(cut.left=[]∧0 < cut.right.length) ∨ (0 < cut.left.length∧cut.right=[])) :
   gJ P
    ⟨P2.split P.presentation cut,P2.aN P.presentation cut P.valid⟩
namespace gJ
lemma w8 {P Q:b2} (e:ax P.presentation Q.presentation) :gJ P Q:=.amn (Or.inl ⟨e⟩)
lemma bK {P Q:b2} (h:gJ P Q) :
  P.presentation.bd Q.presentation P.valid Q.valid:=by rcases h with h | (e | e) | ⟨cut,h⟩;exacts [h.ab1 _ _,e.some.bK _ _,(e.some.bK _ _).symm,P2.xK _ cut h _]
end gJ
def ch (P Q:b2):Prop:=Relation.EqvGen gJ P Q
namespace ch
lemma refl (P:b2):ch P P:=Relation.EqvGen.refl P
lemma ant {P Q:b2} (h:gJ P Q) :ch P Q:=Relation.EqvGen.rel P Q h
lemma aeT {P Q:b2} (h:gu P.presentation Q.presentation) :ch P Q:=ant (.afY h)
lemma w8 {P Q:b2} (e:ax P.presentation Q.presentation) :ch P Q:=ant (.w8 e)
lemma trans {P Q R:b2} (y8:ch P Q) (hQR:ch Q R) :ch P R:=Relation.EqvGen.trans P Q R y8 hQR
lemma bK {P Q:b2} (h:ch P Q) :
  P.presentation.bd Q.presentation P.valid Q.valid:=by
 induction h with
 | rel _ _ h=>exact h.bK
 | refl=>exact .refl _ _
 | symm _ _ _ h=>exact h.symm
 | trans _ _ _ _ _ h k=>exact h.trans k
end ch
namespace afw
end afw
namespace abx
end abx
namespace P1
end P1
namespace P2
end P2
end aa
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
namespace aa
open av
namespace afw
@[simp]
lemma alj {α:Type*} (d:aj α) :a5 [d]=[d.flip]:=rfl
lemma aeh {n:ℕ} (word:List (aj (Fin n))) (f:(vK word).Face) :f=0:=Fin.eq_zero f
@[simp]
lemma aou {n:ℕ} (word:List (aj (Fin n))) (f:(vK word).Face) :(vK word).boundary f=word:=aeh word f▸rfl
@[simp]
lemma ako {n:ℕ} (word:List (aj (Fin n))) (e:Fin n) :(vK word).a4 e =
   (word.map aB).count e:=by simp [a4,aK]
end afw
namespace abx
end abx
namespace Handle
end Handle
namespace afZ
end afZ
namespace akp
end akp
end aa
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
namespace aa
open av
namespace kR
abbrev target {n:ℕ} (X:List (aj (Fin n))) :aa:=afw.vK X
lemma qG {n:ℕ} (word:List (aj (Fin (n+1)))) (awq:P1.aT n∉word.map aB) :
  P2.a1 (P1.dK word)=word:=by
 induction word with
 | nil=>rfl
 | cons d word ih=>
  rcases d with e | e<;>induction e using Fin.lastCases<;>
   simp_all [P1.dK,P2.a1,P1.aT,aB]
def ahz {n:ℕ} (a:Fin (n+1)) :Fin (n+1) ≃ Fin (n+1):=Equiv.swap a (Fin.last n)
def dZ {n:ℕ} (X:List (aj (Fin n))) :ar (target X):=ar.canonical ⟨0,false⟩ 0
@[simp]
lemma yH {n:ℕ} (X:List (aj (Fin n))) :(dZ X).left=[]:=rfl
@[simp]
lemma w9 {n:ℕ} (X:List (aj (Fin n))) :(dZ X).right=X:=rfl
lemma l2 {n:ℕ} (X:List (aj (Fin n))) :P1.cK (P1.aT n) (P2.a1 X) =
   P2.a1 (P2.a1 X):=by
 induction X with
 | nil=>rfl
 | cons d X ih=>rcases d with e | e<;>simp_all [P2.a1,P1.cJ,P1.aT]
namespace Context
abbrev target {n:ℕ} (X:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :
  aa where
 cm:=n
 faces:=X::W
def dZ {n:ℕ} (X:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :ar (target X W):=ar.canonical ⟨⟨0,Nat.succ_pos _⟩,false⟩ 0
@[simp]
lemma yH {n:ℕ} (X:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :(dZ X W).left=[]:=rfl
@[simp]
lemma w9 {n:ℕ} (X:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :(dZ X W).right=X:=rfl
end Context
end kR
end aa
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
namespace aa
open av
namespace db
abbrev target {n:ℕ} (U V:List (aj (Fin n))) :aa:=afw.vK (U++V)
def dZ {n:ℕ} (U V:List (aj (Fin n))) :
  ar (target U V) where
 face:=⟨0,false⟩
 left:=U
 right:=V
 aW:=alm _
@[simp]
lemma yH {n:ℕ} (U V:List (aj (Fin n))) :(dZ U V).left=U:=rfl
@[simp]
lemma w9 {n:ℕ} (U V:List (aj (Fin n))) :(dZ U V).right=V:=rfl
namespace cf
abbrev target {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :
  aa where
 cm:=n
 faces:=(U++V)::W
abbrev eB {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :
  aa where
 cm:=n+1
 faces:=
  (P2.a1 U ++ [.pos (P1.aT n),.neg (P1.aT n)] ++ P2.a1 V) ::
   W.map P2.a1
def gZ {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :
  ar (eB U V W) where
 face:=⟨⟨0,by simp [eB]⟩,false⟩
 left:=P2.a1 U++[.pos (P1.aT n)]
 right:=[.neg (P1.aT n)]++P2.a1 V
 aW:=by simp [a0,boundary]; rfl
lemma wb {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :
  (gZ U V W).gT:=by constructor<;>simp [gZ]
def dZ {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :
  ar (target U V W) where
 face:=⟨⟨0,by simp [target]⟩,false⟩
 left:=U
 right:=V
 aW:=alm _
@[simp]
lemma yH {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :(dZ U V W).left=U:=rfl
@[simp]
lemma w9 {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :(dZ U V W).right=V:=rfl
abbrev source {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :aa:=P2.split (target U V W) (dZ U V W)
def mj {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :(P1.expand (source U V W) (P1.aT n)).Face ≃ (P2.split (eB U V W) (gZ U V W)).Face:=finCongr (by erw [P1.xV]; simp [source,P2.split])
@[simp]
lemma agN {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) (f:(P1.expand (source U V W) (P1.aT n)).Face) :(mj U V W f).val=f.val:=rfl
@[simp]
lemma xL {n:ℕ}
  (U V:List (aj (Fin n)))
  (W:List (List (aj (Fin n))))
  (f:(target U V W).Face) :
  mj U V W
    (P1.aC (source U V W) (P1.aT n)
     (P2.a8 (target U V W) (dZ U V W) f)) =
   P2.a8 (eB U V W) (gZ U V W)
    ⟨f.val,by
     change f.val < (W.map P2.a1).length+1;simpa [target] using f.isLt⟩:=rfl
@[simp]
lemma wc {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :mj U V W (P1.aC (source U V W) (P1.aT n) (P2.bf (target U V W) (dZ U V W))) = P2.bf (eB U V W) (gZ U V W):=af6 (show (target U V W).faces.length=(eB U V W).faces.length by simp)
def xb {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :(source U V W).Face:=
 P2.a8 (target U V W) (dZ U V W)
  (dZ U V W).face.face
def bf {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :(source U V W).Face:=P2.bf (target U V W) (dZ U V W)
def rv {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) (i:Fin W.length) :(target U V W).Face:=⟨i.val+1,by simp⟩
def cu {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) (i:Fin W.length) :(source U V W).Face:=
 P2.a8 (target U V W) (dZ U V W)
  (rv U V W i)
@[simp]
lemma abz {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :(source U V W).boundary (xb U V W) =
   P2.a1 U++[.pos (P1.aT n)]:=by simp [source,xb,dZ,P2.c1,P2.dh,P2.aT,target];rfl
@[simp]
lemma ady {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :(source U V W).boundary (bf U V W) =
   [.neg (P1.aT n)]++P2.a1 V:=by simp [source,bf,dZ,P2.ei,P2.eo,P2.aT,target];rfl
@[simp]
lemma aaN {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) (i:Fin W.length) :(target U V W).boundary (rv U V W i) =
   W.get i:=by simp [target,rv,aa.boundary]
@[simp]
lemma iF {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) (i:Fin W.length) :(source U V W).boundary (cu U V W i) = P2.a1 (W.get i):=
 (P2.cH _ _ fun h↦by cases congrArg Fin.val h).trans
  (congrArg _ (aaN U V W i))
def iy {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :ay (P1.expand (source U V W) (P1.aT n))
   (P2.split (eB U V W) (gZ U V W)) where
 bx:=by change a2 (Fin (n+2)) (Fin (n+2));exact a2.refl _
 aC:=mj U V W
 aW f:=by
  obtain ⟨p,rfl⟩:=(P1.aC (source U V W) (P1.aT n)).surjective f;erw [P1.iB,a2.aaS];rcases P2.jb (target U V W) (dZ U V W) p with ⟨q,rfl⟩ | rfl
  ·rw [xL,P2.zc,P2.zc];induction q using Fin.cases with
   | zero=>simp [dZ,gZ,P2.c1,P2.dh,P2.mM,P2.aT,kR.l2,P1.aae];simp [P2.a1,P1.gr,P1.aT]; rfl
   | succ i=>simp [dZ,gZ,kR.l2,boundary,eB]; rfl
  ·rw [wc,P2.cx,P2.cx];simp [dZ,gZ,P2.ei,P2.eo,P2.mM,P2.aT,kR.l2];simp [P2.a1,P1.gr,P1.aT]; rfl
@[simp]
lemma ai9 {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) :(eB U V W).boundary 0 = P2.a1 U ++ [.pos (P1.aT n),.neg (P1.aT n)] ++ P2.a1 V:=rfl
@[simp]
lemma z1 {n:ℕ}
  (U V:List (aj (Fin n)))
  (W:List (List (aj (Fin n))))
  (i:Fin W.length) :
  (eB U V W).boundary
    ⟨i.val+1,by
     change i.val+1 < (W.map P2.a1).length+1;simp⟩ =
   P2.a1 (W.get i):=by simp [eB,aa.boundary]
@[simp]
lemma pc {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) (i:Fin (W.map P2.a1).length) :(eB U V W).boundary i.succ = P2.a1
    (W.get ⟨i.val,by simpa using i.isLt⟩):=z1 U V W ⟨i,by simpa using i.isLt⟩
lemma qm {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) (rd:(source U V W).ag) :
  (eB U V W).ag:=by
 have k (j:Fin (W.map P2.a1).length) h :
   ¬((eB U V W).boundary 0).IsRotated ((eB U V W).boundary j.succ):=
  fun r↦P2.vi (target U V W) (W.get ⟨j,h⟩)
   (by simpa [P2.aT] using r.mem_iff.mp (by simp:aj.pos (P1.aT n)∈_))
 refine ⟨⟨0,by simp⟩,fun f↦?_,fun f g bJ↦?_,fun e↦?_⟩
 ·cases f using Fin.cases
  ·simp
  ·rename_i i;have:=rd.2.1 (cu U V W ⟨i,by simpa using i.isLt⟩)
   simp only [pc,iF] at this ⊢;exact this
 ·cases f using Fin.cases<;>cases g using Fin.cases
  ·rfl
  all_goals rename_i i
  ·exact (k i (by simpa using i.isLt) bJ).elim
  ·exact (k i (by simpa using i.isLt) bJ.symm).elim
  ·rename_i j
   exact af6 (congrArg Fin.val (rd.2.2.1 (cu U V W ⟨j,by simpa using j.isLt⟩)
    (cu U V W ⟨i,by simpa using i.isLt⟩) (by simp only [pc,iF] at bJ ⊢; exact bJ)) :)
 ·rw [P2.ds _ (gZ U V W) e];exact ((iy U V W).e4 (P1.en _ _ rd)).2.2.2 e.castSucc
lemma abA {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) (ahA:(source U V W).IsConnected) :(eB U V W).IsConnected:=P2.ad6 _ _ ((iy U V W).isConnected (P1.afm _ _ ahA))
lemma xM {n:ℕ} (U V:List (aj (Fin n))) (W:List (List (aj (Fin n)))) (rd:(source U V W).ag) :ch ⟨source U V W,rd⟩ ⟨eB U V W,qm U V W rd⟩:=.aeT ⟨_,(gs.p1 (fO.canonical _ (P1.aT n))).trans (.afq (iy U V W)),.p2 (fP.canonical _ _ (wb U V W))⟩
end cf
end db
end aa
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
namespace aa
open av
def q5 (N:NormalForm) (hN:N.qx) :b2:=⟨N.iM,N.sn hN⟩
@[simp]
lemma aeB (N:NormalForm) (hN:N.qx) :(q5 N hN).presentation = N.iM:=rfl
structure x6 (P:b2) where
 normalForm:NormalForm
 admissible:normalForm.qx
 xc :
  ch P
   (q5 normalForm admissible)
namespace x6
end x6
namespace kR
end kR
end aa
end aL.Topology.ai
end
noncomputable section
namespace aL.Topology.ai
namespace aa
open av
namespace Reduction
def m8 {P Q:aa} (bx:a2 P.Edge Q.Edge) (aC:P.Face ≃ Q.Face) (bO:P.Face→Bool) (aW :∀ f,((P.a0 ⟨f,bO f⟩).map bx.mapDart).IsRotated (Q.boundary (aC f))) :
  ax P Q where
 bx:=bx
 aC:=aC
 bO:=bO
 aW f:=by
  cases h:bO f
  ·simpa [aa.a0,h] using aW f
  ·simpa [aa.a0,h] using j2 (aW f)
def dO (P:aa):ℕ:=P.cm - 1
lemma yI (P:aa) (e:P.Edge) :dO P+1=P.cm:=Nat.sub_add_cancel e.pos
def oL (P:aa) (e:P.Edge) :
  P.Edge ≃ Fin (dO P+1):=by
 let aiC :
   P.Edge ≃ Fin (dO P+1):=finCongr (yI P e).symm
 exact aiC.trans (kR.ahz (aiC e))
lemma rx (P:aa) (e:P.Edge) :oL P e e =
   P1.aT (dO P):=by simp [oL,kR.ahz,P1.aT]
def rf (P:aa) (e:P.Edge) (word:List P.Dart) :List (aj (Fin (dO P+1))):=word.map (aj.mapEquiv (oL P e))
def qn (P:aa) (e:P.Edge) (word:List P.Dart) :List (aj (Fin (dO P))):=P1.dK (rf P e word)
lemma xN (P:aa) (e:P.Edge) (word:List P.Dart) (he:e∉word.map aB) :P1.aT (dO P) ∉
   (rf P e word).map aB:=by simp_all [rf,xP,←rx P e]
lemma qH (P:aa) (e:P.Edge) (word:List P.Dart) (he:e∉word.map aB) :P2.a1 (qn P e word) = rf P e word:=
 kR.qG
  (rf P e word)
  (xN P e word he)
def yJ (P:aa) (f:P.Face) :P.Face:=⟨P.faces.length - 1,Nat.sub_one_lt_of_lt f.isLt⟩
def ff (P:aa) (f g:P.Face) :P.Face ≃ P.Face:=
 let aiD:=Equiv.swap f ⟨0,avH f.isLt⟩
 aiD.trans (Equiv.swap (aiD g) (yJ P f))
lemma nE (P:aa) (f g:P.Face) (bJ:f≠g) :ff P f g f =
   ⟨0,avH f.isLt⟩:=by
 have:=atE bJ;rw [ff,Equiv.trans_apply,awn];refine arS ?_ ?_
 ·rw [Ne,eq_comm,Equiv.swap_apply_eq_iff,Equiv.swap_apply_right];exact bJ.symm
 ·simp [yJ,aoM];omega
@[simp]
lemma alk (P:aa) (f g:P.Face) :ff P f g g=yJ P f:=awn _ _
def dB (P:aa):ℕ:=P.faces.length - 2
def l3 (P:aa) (f g:P.Face) (bJ:f≠g) (i:Fin (dB P)) :P.Face:=⟨i.val+1,by have:=atE bJ; have:=i.2; unfold dB at this; omega⟩
def cy (P:aa) (f g:P.Face) (bJ:f≠g) (i:Fin (dB P)) :P.Face:=
 (ff P f g).symm
  (l3 P f g bJ i)
def nK (P:aa) (f g:P.Face) (bJ:f≠g) :List P.Face:=List.ofFn (cy P f g bJ)
lemma gx (P:aa) (f g:P.Face) (bJ:f≠g) (i:Fin (dB P)) :
  cy P f g bJ i≠f:=by intro h;have:=congrArg (ff P f g) h;simp [cy,nE P f g bJ,l3] at this
lemma hA (P:aa) (f g:P.Face) (bJ:f≠g) (i:Fin (dB P)) :
  cy P f g bJ i≠g:=by intro h;have:=congrArg (ff P f g) h;simp [cy,l3,yJ] at this;have:=i.2;unfold dB at this;omega
@[simp]
lemma aja (P:aa) (f g:P.Face) (bJ:f≠g) :(nK P f g bJ).length =
   dB P:=by simp [nK]
lemma tv (P:aa) (f g q:P.Face) (bJ:f≠g) :q=f∨q=g ∨ ∃ i:Fin (dB P),
    q=cy P f g bJ i:=by
 have:=atE bJ;have:=f.2;have:=g.2;rcases h:ff P f g q with ⟨_ | k,hk⟩
 ·exact .inl ((ff P f g).injective (h.trans (nE P f g bJ).symm))
 by_cases hb:k+1=P.faces.length - 1
 ·exact .inr (.inl ((ff P f g).injective (h.trans (by simp [yJ,hb]))))
 exact .inr (.inr ⟨⟨k,show k < P.faces.length - 2 by omega⟩,
  (ff P f g).injective (by simp [h,cy,l3])⟩)
lemma xd {α:Type*} {r:α→α→Prop} {a b:α} (h:Relation.ReflTransGen r a b) (fu:a≠b) :
  ∃ x y,r x y∧x≠y:=by
 induction h with
 | refl=>exact (fu rfl).elim
 | @tail b c _ hbc ih=>by_cases hb:b=c<;>[exact ih (hb▸fu); exact ⟨b,c,hbc,hb⟩]
lemma jT (P:aa) (f g:P.Face) (e:P.Edge) (bJ:f≠g) :P.aK f e+P.aK g e ≤
   P.a4 e:=by
 classical
 simpa [bJ,a4] using avA (f:=(P.aK · e)) ({f,g}:Finset P.Face).subset_univ
lemma mX (P:aa) (f g q:P.Face) (e:P.Edge) (bJ:f≠g) (hfq:f≠q) (hgq:g≠q) :P.aK f e + P.aK g e + P.aK q e ≤
   P.a4 e:=by
 classical
 simpa [bJ,hfq,hgq,add_assoc,a4] using avA (f:=(P.aK · e)) ({f,g,q}:Finset P.Face).subset_univ
lemma xe (P:aa) (valid:P.ag) (f g q:P.Face) (e:P.Edge) (bJ:f≠g) (hfq:f≠q) (hgq:g≠q) (z3:e∈(P.boundary f).map aB) (z4:e∈(P.boundary g).map aB) :
  e∉(P.boundary q).map aB:=fun h↦by
 have:=mX P f g q e bJ hfq hgq;have:=aij.2 z3;have:=aij.2 z4;have:=aij.2 h;rcases valid.2.2.2 e with h | h<;>unfold aK at *<;>omega
lemma yK (P:aa) (connected:P.IsConnected) (ahB:1 < P.faces.length) :
  ∃ f g:P.Face,f≠g∧P.cU f g:=by
 obtain ⟨x,y,h,fu⟩:=xd (connected.2 ⟨0,by omega⟩ ⟨1,ahB⟩) (by simp)
 exact ⟨x,y,fu,h⟩
lemma m9 {α:Type*} {a:α} {word:List α} (ha:a∈word) :
  ∃ tail,word.IsRotated (a::tail):=by obtain ⟨l,r,rfl⟩:=List.mem_iff_append.1 ha;exact ⟨r++l,by simpa using aj6 (l:=l) (l':=a::r)⟩
lemma agc {α:Type*} {e:α} {word:List (aj α)} (he:e∈word.map aB) :∃ d∈word,aB d=e:=af4.1 he
structure bV
  (P:aa) (f:P.Face) (e:P.Edge) where
 e3:P.cD
 adz:e3.face=f
 tail:List P.Dart
 aW :
  (P.a0 e3).IsRotated (.pos e::tail)
structure b0
  (P:aa) (f:P.Face) (e:P.Edge) where
 e3:P.cD
 adz:e3.face=f
 tail:List P.Dart
 aW :
  (P.a0 e3).IsRotated (.neg e::tail)
lemma rM (P:aa) (f:P.Face) (e:P.Edge) (he:e∈(P.boundary f).map aB) :
  Nonempty (bV P f e):=by
 obtain ⟨_ | a,hd,rfl⟩:=af4.1 he
 ·obtain ⟨t,h⟩:=m9 hd;exact ⟨⟨⟨f,false⟩,rfl,t,h⟩⟩
 ·obtain ⟨t,h⟩:=m9 (a:=.pos a) (word:=a5 (P.boundary f))
   (af4.2 ⟨.neg a,by simpa using hd,rfl⟩)
  exact ⟨⟨⟨f,true⟩,rfl,t,h⟩⟩
def bV.flip {P:aa} {f:P.Face} {e:P.Edge} (eS:bV P f e) :
  b0 P f e where
 e3:=eS.e3.flip
 adz:=eS.adz
 tail:=a5 eS.tail
 aW:=by
  rw [P.acR]
  exact (j2 eS.aW).trans (by
   simpa [a5,aj.flip] using List.isRotated_concat (.neg e) (a5 eS.tail))
lemma bV.mI {P:aa} {f:P.Face} {e:P.Edge} (eS:bV P f e) :
  e∈(P.boundary f).map aB:=by
 obtain ⟨⟨_,_ | _⟩,rfl,_,h⟩:=eS<;>
  simpa [a0,qI] using
   (h.map aB).mem_iff.2 (by simp [aB])
lemma b0.mI {P:aa} {f:P.Face} {e:P.Edge} (eS:b0 P f e) :
  e∈(P.boundary f).map aB:=by
 obtain ⟨⟨_,_ | _⟩,rfl,_,h⟩:=eS<;>
  simpa [a0,qI] using
   (h.map aB).mem_iff.2 (by simp [aB])
lemma bV.uk {P:aa} {f g:P.Face} {e:P.Edge} (eS:bV P f e) (valid:P.ag) (bJ:f≠g) (z4:e∈(P.boundary g).map aB) :
  e∉eS.tail.map aB:=by have h:=(eS.aW.map aB).perm.count_eq e;have:=jT P f g e bJ;have:=aij.2 z4;rw [P.gR,eS.adz] at h;simp [aB] at h;rw [←aq9];rcases valid.2.2.2 e with h | h<;>unfold aK at *<;>omega
lemma b0.uk {P:aa} {f g:P.Face} {e:P.Edge} (eS:b0 P f e) (valid:P.ag) (bJ:f≠g) (z4:e∈(P.boundary g).map aB) :
  e∉eS.tail.map aB:=by have h:=(eS.aW.map aB).perm.count_eq e;have:=jT P f g e bJ;have:=aij.2 z4;rw [P.gR,eS.adz] at h;simp [aB] at h;rw [←aq9];rcases valid.2.2.2 e with h | h<;>unfold aK at *<;>omega
def gm {P:aa} {f:P.Face} {e:P.Edge} (eS:bV P f e) :List (aj (Fin (dO P))):=qn P e eS.tail
def fN {P:aa} {g:P.Face} {e:P.Edge} (eS:b0 P g e) :List (aj (Fin (dO P))):=qn P e eS.tail
def cP (P:aa) (e:P.Edge) (f g:P.Face) (bJ:f≠g) :List (List (aj (Fin (dO P)))):=
 (nK P f g bJ).map
  (fun q↦qn P e (P.boundary q))
lemma ey (P:aa) (e:P.Edge) (f g:P.Face) (bJ:f≠g) :(cP P e f g bJ).length =
   dB P:=by simp [cP]
lemma aei
  (P:aa) (e:P.Edge)
  (f g:P.Face) (bJ:f≠g)
  (i:Fin (dB P)) :
  (cP P e f g bJ).get
    ⟨i.val,by
     rw [ey];exact i.isLt⟩ =
   qn P e
    (P.boundary (cy P f g bJ i)):=by
 simp [cP,nK,
  cy]
lemma nF (P:aa) (f g:P.Face) (bJ:f≠g) :
  dB P+2=P.faces.length:=by have:=atE bJ;unfold dB;omega
abbrev g0 {P:aa} {f g:P.Face} {e:P.Edge} (left:bV P f e) (right:b0 P g e) (bJ:f≠g) :aa:=
 db.cf.source
  (gm left) (fN right)
  (cP P e f g bJ)
@[simp]
lemma abB {P:aa} {f g:P.Face} {e:P.Edge} (left:bV P f e) (right:b0 P g e) (bJ:f≠g) :(g0 left right bJ).faces.length =
   P.faces.length:=by rw [P2.y9];simp [db.cf.target,ey,nF P f g bJ]
def gP {P:aa} {f g:P.Face} {e:P.Edge} (left:bV P f e) (right:b0 P g e) (bJ:f≠g) :P.Face ≃ (g0 left right bJ).Face:=
 (ff P f g).trans
  (finCongr (abB left right bJ).symm)
@[simp]
lemma ab4 {P:aa} {f g:P.Face} {e:P.Edge} (left:bV P f e) (right:b0 P g e) (bJ:f≠g) :gP left right bJ f = db.cf.xb (gm left) (fN right) (cP P e f g bJ):=af6 (congrArg Fin.val (nE P f g bJ) :)
@[simp]
lemma aej {P:aa} {f g:P.Face} {e:P.Edge} (left:bV P f e) (right:b0 P g e) (bJ:f≠g) :gP left right bJ g = db.cf.bf (gm left) (fN right)
    (cP P e f g bJ):=by apply af6;change (ff P f g g).val=(cP P e f g bJ).length+1;have:=nF P f g bJ;simp [yJ,ey];omega
@[simp]
lemma kk
  {P:aa} {f g:P.Face} {e:P.Edge}
  (left:bV P f e)
  (right:b0 P g e)
  (bJ:f≠g)
  (i:Fin (dB P)) :
  gP left right bJ
    (cy P f g bJ i) =
   db.cf.cu
    (gm left) (fN right)
    (cP P e f g bJ)
    ⟨i.val,by
     rw [ey];exact i.isLt⟩:=af6 (congrArg Fin.val ((ff P f g).apply_symm_apply (l3 P f g bJ i)) :)
def ef {P:aa} {f g:P.Face} {e:P.Edge} (left:bV P f e) (right:b0 P g e) (q:P.Face) :Bool:=
 if q=f then left.e3.orientation
 else if q=g then right.e3.orientation
 else false
def l4
  {P:aa} {f g:P.Face} {e:P.Edge}
  (left:bV P f e)
  (right:b0 P g e)
  (bJ:f≠g)
  (valid:P.ag) :
  ax P (g0 left right bJ):=by
 apply m8
  (a2.ofEquiv (oL P e))
  (gP left right bJ)
  (ef left right)
 intro q;rcases tv P f g q bJ with rfl | rfl | ⟨i,rfl⟩
 ·rw [ab4,db.cf.abz,
   show ef left right q=left.e3.orientation by simp [ef],
   show (⟨q,left.e3.orientation⟩:P.cD)=left.e3 by cases left; subst q; rfl]
  change ((P.a0 left.e3).map (aj.mapEquiv (oL P e))).IsRotated
   (P2.a1 (qn P e left.tail)++[.pos (P1.aT (dO P))])
  rw [qH P e left.tail (left.uk valid bJ right.mI),
   ←rx]
  exact (left.aW.map _).trans .cons_append_singleton
 ·rw [aej,db.cf.ady,
   show ef left right q=right.e3.orientation by simp [ef,bJ.symm],
   show (⟨q,right.e3.orientation⟩:P.cD)=right.e3 by cases right; subst q; rfl]
  change ((P.a0 right.e3).map (aj.mapEquiv (oL P e))).IsRotated
   ([.neg (P1.aT (dO P))]++P2.a1 (qn P e right.tail))
  rw [qH P e right.tail (right.uk valid bJ.symm left.mI)];simpa [aj.mapEquiv,rx,rf] using right.aW.map (aj.mapEquiv (oL P e))
 ·rw [kk,db.cf.iF,aei,
   show ef left right _=false by simp [ef,gx,hA]]
  change ((P.boundary (cy P f g bJ i)).map (aj.mapEquiv (oL P e))).IsRotated
   (P2.a1 (qn P e (P.boundary (cy P f g bJ i))))
  rw [qH P e _ (xe P valid f g _ e bJ
   (gx P f g bJ i).symm (hA P f g bJ i).symm
   left.mI right.mI)]
  rfl
lemma acO {P:aa} {f g:P.Face} {e:P.Edge} (left:bV P f e) (right:b0 P g e) (bJ:f≠g) (ah:P.ag) (i j:Fin (cP P e f g bJ).length) (h:((g0 left right bJ).boundary (db.cf.cu (gm left) (fN right) (cP P e f g bJ) i)).IsRotated ((g0 left right bJ).boundary (db.cf.cu (gm left) (fN right) (cP P e f g bJ) j))) :db.cf.cu (gm left) (fN right) (cP P e f g bJ) i = db.cf.cu (gm left)
    (fN right) (cP P e f g bJ) j:=by
 let U:=gm left;let V:=fN right;let W:=cP P e f g bJ;let iso:=l4 left right bJ ah;let i':Fin (dB P):=⟨i.val,by simpa [W,ey] using i.isLt⟩
 let j':Fin (dB P):=⟨j.val,by simpa [W,ey] using j.isLt⟩
 let fi:=cy P f g bJ i';let fj:=cy P f g bJ j';have hfi:fi≠f:=gx P f g bJ i';have au0:fi≠g:=hA P f g bJ i';have hfj:fj≠f:=gx P f g bJ j';have au1:fj≠g:=hA P f g bJ j'
 have anu:iso.aC fi =
   db.cf.cu U V W i:=by apply af6;change (gP left right bJ (cy P f g bJ i')).val=i.val+1;rw [kk];rfl
 have anv:iso.aC fj =
   db.cf.cu U V W j:=by apply af6;change (gP left right bJ (cy P f g bJ j')).val=j.val+1;rw [kk];rfl
 have anw:ef left right fi=false:=by simp [ef,hfi,au0]
 have anx:ef left right fj=false:=by simp [ef,hfj,au1]
 have aqa:gP left right bJ fi =
   db.cf.cu U V W i:=anu
 have aqb:gP left right bJ fj =
   db.cf.cu U V W j:=anv
 have hi:=iso.aW fi;have hj:=iso.aW fj
 change ((P.boundary fi).map iso.bx.mapDart).IsRotated
  ((g0 left right bJ).a0 ⟨gP left right bJ fi,ef left right fi⟩) at hi
 change ((P.boundary fj).map iso.bx.mapDart).IsRotated
  ((g0 left right bJ).a0 ⟨gP left right bJ fj,ef left right fj⟩) at hj
 have hi':((P.boundary fi).map iso.bx.mapDart).IsRotated
   ((g0 left right bJ).boundary
    (db.cf.cu U V W i)):=by rw [aqa,anw] at hi;simpa [aa.a0] using hi
 have hj':((P.boundary fj).map iso.bx.mapDart).IsRotated
   ((g0 left right bJ).boundary
    (db.cf.cu U V W j)):=by rw [aqb,anx] at hj;simpa [aa.a0] using hj
 have ah0:=hi'.trans (h.trans hj'.symm);have ace:=ah0.map iso.bx.symm.mapDart;rw [a2.qo,a2.qo] at ace;have au2:=ah.2.2.1 fi fj ace;exact anu.symm.trans ((congrArg iso.aC au2).trans anv)
lemma q6 {P:aa} {f g:P.Face} {e:P.Edge} (left:bV P f e) (right:b0 P g e) (bJ:f≠g) (ah:P.ag) :
  (g0 left right bJ).ag:=by
 classical
 let U:=gm left
 let V:=fN right
 let W:=cP P e f g bJ
 let base:=db.cf.target U V W
 let cut:=db.cf.dZ U V W
 let iso:=l4 left right bJ ah
 have yY (q:(g0 left right bJ).Face) :
   q=db.cf.xb U V W ∨
    (∃ i:Fin W.length,q=db.cf.cu U V W i) ∨
    q=db.cf.bf U V W:=by
  rcases P2.jb base cut q with ⟨p,rfl⟩ | h
  ·exact p.cases (.inl (af6 rfl)) fun i↦.inr (.inl ⟨i,af6 rfl⟩)
  ·exact .inr (.inr h)
 have m1:P2.dw base cut∈(P2.split base cut).boundary (P2.a8 base cut cut.face.face):=
  P2.c5 base cut▸P2.k9 base cut
 have m3:P2.j9 base cut∈(P2.split base cut).boundary (P2.bf base cut):=
  P2.cx base cut▸P2.nt base cut
 have n1:P2.dw base cut∉(P2.split base cut).boundary (P2.bf base cut):=
  P2.cx base cut▸P2.kV base cut
 have n2 (i:Fin W.length):P2.dw base cut∉(g0 left right bJ).boundary
   (db.cf.cu U V W i):=
  db.cf.iF U V W i▸P2.iX base cut _
 have n3 (i:Fin W.length):P2.j9 base cut∉(g0 left right bJ).boundary
   (db.cf.cu U V W i):=
  db.cf.iF U V W i▸P2.jL base cut _
 have H (k:Fin (dB P)) :
   ((P.boundary (cy P f g bJ k)).map iso.bx.mapDart).IsRotated
   ((g0 left right bJ).boundary (gP left right bJ (cy P f g bJ k))):=by
  simpa [iso,l4,m8,ef,gx,hA,a0] using
   iso.aW (cy P f g bJ k)
 refine ⟨iso.aC.nonempty_congr.mp ah.1,fun q hq↦?_,fun q r o3↦?_,
  fun b↦by simpa [iso.k6] using ah.2.2.2 (iso.cv.symm b)⟩
 ·exact ah.2.1 _ (av0.1 (by simpa [hq] using iso.dC (iso.aC.symm q)))
 rcases yY q with rfl | ⟨i,rfl⟩ | rfl<;>rcases yY r with rfl | ⟨j,rfl⟩ | rfl<;>
  [rfl; exact (n2 _ (o3.mem_iff.1 m1)).elim; exact (n1 (o3.mem_iff.1 m1)).elim;
   exact (n2 _ (o3.mem_iff.2 m1)).elim; (obtain ⟨i,hi⟩:=i; obtain ⟨j,hj⟩:=j; have a:=kk left right bJ ⟨i,by simpa [W,ey] using hi⟩; have b:=kk left right bJ ⟨j,by simpa [W,ey] using hj⟩; dsimp only at a b; rw [←a,←b] at o3 ⊢; have:=((H _).trans (o3.trans (H _).symm)).map iso.bx.symm.mapDart; rw [a2.qo,a2.qo] at this; exact congrArg _ (ah.2.2.1 _ _ this));
   exact (n3 _ (o3.mem_iff.2 m3)).elim; exact (n1 (o3.mem_iff.2 m1)).elim; exact (n3 _ (o3.mem_iff.1 m3)).elim; rfl]
abbrev mJ {P:aa} {f g:P.Face} {e:P.Edge} (left:bV P f e) (right:b0 P g e) (bJ:f≠g) :aa:=
 db.cf.eB
  (gm left) (fN right)
  (cP P e f g bJ)
lemma nG {P:aa} {f g:P.Face} {e:P.Edge} (left:bV P f e) (right:b0 P g e) (bJ:f≠g) (ah:P.ag) :(mJ left right bJ).ag:=
 db.cf.qm
  (gm left) (fN right)
  (cP P e f g bJ)
  (q6 left right bJ ah)
lemma xO {P:aa} {f g:P.Face} {e:P.Edge} (left:bV P f e) (right:b0 P g e) (bJ:f≠g) (ah:P.ag) (xf:P.IsConnected) :(mJ left right bJ).IsConnected:=
 db.cf.abA
  (gm left) (fN right)
  (cP P e f g bJ)
  ((l4 left right bJ ah).isConnected xf)
lemma um {P:aa} {f g:P.Face} {e:P.Edge} (left:bV P f e) (right:b0 P g e) (bJ:f≠g) (ah:P.ag) :ch ⟨P,ah⟩ ⟨mJ left right bJ,nG left right bJ ah⟩:=
 (ch.w8 (Q:=⟨_,q6 left right bJ ah⟩) (l4 left right bJ ah)).trans
  (db.cf.xM _ _ _ _)
lemma xg {P:aa} {f g:P.Face} {e:P.Edge} (left:bV P f e) (right:b0 P g e) (bJ:f≠g) :(mJ left right bJ).faces.length =
   P.faces.length - 1:=by have:=nF P f g bJ;simp [ey];omega
lemma aaO (P:aa) (f:P.Face) (e:P.Edge) (he:e∈(P.boundary f).map aB) :Nonempty (b0 P f e):=(rM P f e he).map bV.flip
lemma q7 (P:aa) (connected:P.IsConnected) (ahB:1 < P.faces.length) :∃ (f g:P.Face) (e:P.Edge),f≠g ∧ Nonempty (bV P f e) ∧ Nonempty (b0 P g e):=
 let ⟨f,g,bJ,e,z3,z4⟩:=yK P connected ahB
 ⟨f,g,e,bJ,rM P f e z3,aaO P g e z4⟩
structure abC (P:b2) where
 target:b2
 connected:target.presentation.IsConnected
 xh:target.presentation.faces.length=1
 xc:ch P target
def aco
    (P : b2)
    (xf : P.presentation.IsConnected) :
    abC P := by
  classical
  by_cases agf : P.presentation.faces.length=1
  · exact
      { target := P
        connected := xf
        xh := agf
        xc := ch.refl P }
  · have ahB : 1 < P.presentation.faces.length := by
      have := P.valid.1.some.isLt; omega
    have akq :=
      q7
        P.presentation xf ahB
    let f := Classical.choose akq
    have aiE := aev akq
    let g := Classical.choose aiE
    have aiF := aev aiE
    let e := Classical.choose aiF
    have aek := aev aiF
    have bJ : f≠g := aek.1
    let left := Classical.choice aek.2.1
    let right := Classical.choice aek.2.2
    let target : b2 :=
      ⟨mJ left right bJ, nG left right bJ P.valid⟩
    have result : abC target :=
      aco target (xO left right bJ P.valid xf)
    exact
      { target := result.target
        connected := result.connected
        xh := result.xh
        xc := (um left right bJ P.valid).trans result.xc }
termination_by P.presentation.faces.length
decreasing_by
  rw [xg]
  omega
end Reduction
end aa
end aL.Topology.ai
end
noncomputable section
open aL.Topology.ai
open aL.Topology.ai.av
namespace OMA.aak
abbrev D:Type:=Metric.closedBall (0:ℂ) 1
def z (t:ℝ):D:=⟨Real.fourierChar t,(Real.fourierChar t).2.le⟩
def rel (w:List (ℕ×Bool)) (a b:D):Prop:=
  ∃ (i j:Fin w.length),i≠j∧(w.get i).1=(w.get j).1 ∧
  ∃ t:Set.Icc (0:ℝ) 1,a=z ((i+t)/w.length) ∧
   b=z ((j+if (w.get i).2=(w.get j).2 then (t:ℝ) else 1-t)/w.length)
def wS {X:Type*} [TopologicalSpace X] (r:X→X→Prop) :
  Quot r≃ₜQuotient (Relation.EqvGen.setoid r) where
 toFun:=Quot.lift (fun a=>(Quotient.mk _ a:Quotient (Relation.EqvGen.setoid r)))
  (fun _ _ h=>aoJ (Relation.EqvGen.rel _ _ h))
 invFun:=Quotient.lift (Quot.mk r) (fun _ _ h=>arA h)
 left_inv:=by intro x;induction x using Quot.ind;rfl
 right_inv:=by intro x;induction x using awP;rfl
 continuous_toFun:=continuous_quot_lift _ continuous_quotient_mk'
 continuous_invFun:=continuous_quot_lift _ continuous_quot_mk
lemma ahC {α β:Type*} (f:α→β) {r:α→α→Prop} {s:β→β→Prop} (h:∀ a b,r a b→Relation.EqvGen s (f a) (f b)) {a b:α} (hab:Relation.EqvGen r a b) :
  Relation.EqvGen s (f a) (f b):=by
 induction hab with
 | rel x y cb=>exact h x y cb
 | refl x=>exact Relation.EqvGen.refl _
 | symm x y _ ih=>exact Relation.EqvGen.symm _ _ ih
 | trans x y w _ _ qT qU=>exact Relation.EqvGen.trans _ _ _ qT qU
section Word
variable (w:List (ℕ×Bool))
def gQ:List ℕ:=(w.map Prod.fst).dedup
lemma ahD (i:Fin w.length):(w.get i).1∈gQ w:=by unfold gQ;rw [ati];exact af4.2 ⟨w.get i,avk _ _,rfl⟩
def idx (i:Fin w.length):Fin (gQ w).length:=⟨(gQ w).idxOf (w.get i).1,avU.2 (ahD w i)⟩
lemma ael (i j:Fin w.length):idx w i=idx w j↔(w.get i).1=(w.get j).1:=by rw [aoM];exact awo (ahD w i)
def jq (i:Fin w.length):aj (Fin (gQ w).length):=if (w.get i).2 then .pos (idx w i) else .neg (idx w i)
abbrev pres:aa where
 cm:=(gQ w).length
 faces:=[List.ofFn (jq w)]
lemma z2 (f:(pres w).Face):(pres w).boundary f=List.ofFn (jq w):=by
 obtain ⟨f,hf⟩:=f;have:f=0:=by simpa [pres] using hf
 subst this;rfl
lemma yL (f:(pres w).Face):((pres w).boundary f).length=w.length:=(congrArg List.length (z2 w f)).trans (List.length_ofFn)
def jW (hw:w≠[]):(pres w).Face:=⟨0,by simp [pres]⟩
instance:Subsingleton (pres w).Face:=
 ⟨fun f g=>af6 (by
  have h1:=f.2; have h2:=g.2;simp only [pres,List.length_singleton] at h1 h2;omega)⟩
lemma uo (i:Fin w.length) :
  aa.aB (jq w i)=idx w i:=by unfold jq; split<;>rfl
lemma aeC (i j:Fin w.length) :
  jq w j=jq w i↔(w.get i).1=(w.get j).1∧(w.get i).2=(w.get j).2:=by rw [←ael];unfold jq;cases (w.get i).2<;>cases (w.get j).2<;>simp [eq_comm]
lemma zB (i j:Fin w.length) :
  jq w j=(jq w i).flip↔(w.get i).1=(w.get j).1∧(w.get i).2≠(w.get j).2:=by rw [←ael];unfold jq;cases (w.get i).2<;>cases (w.get j).2<;>simp [aj.flip,eq_comm]
lemma aem (f:(pres w).Face) (k:Fin ((pres w).boundary f).length) :
  (show (pres w).an from ⟨f,k⟩).bg=jq w (Fin.cast (yL w f) k):=by
 obtain ⟨f,hf⟩:=f;have:f=0:=by simpa [pres] using hf
 subst this;have hk:k.val < (List.ofFn (jq w)).length:=lt_of_lt_of_eq k.2 (by rw [yL,List.length_ofFn])
 show (List.ofFn (jq w))[k.val]'hk=_;rw [List.getElem_ofFn];rfl
lemma ga (f:(pres w).Face) (e:(pres w).Edge) :(pres w).aK f e =
   w.countP (fun x=>decide (x.1=(gQ w).get e)):=by
 unfold aa.aK
 rw [z2,List.map_ofFn]
 have h1:(aa.aB∘jq w)=fun i=>idx w i:=by
  funext i; exact uo w i
 rw [h1,←akj _ _ Fin.val_injective]
 have h2:(List.ofFn fun i=>idx w i).map Fin.val =
   w.map (fun x=>(gQ w).idxOf x.1):=by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [idx]
 rw [h2,awI,av6]
 apply List.countP_congr
 intro x hx
 have hxl:x.1∈gQ w:=by
  unfold gQ; rw [ati]; exact af4.2 ⟨x,hx,rfl⟩
 have he:(gQ w).idxOf ((gQ w).get e)=e.val:=
  avV (List.nodup_dedup _) e.val e.2
 rw [←he]
 simp only [Function.comp,beq_iff_eq,decide_eq_true_eq]
 exact awo hxl
lemma aaP (hw:w≠[]) (hc:∀ e,(w.filter (fun s=>s.1 == e)).length≤2) :
  (pres w).ag:=by
 refine ⟨⟨jW w hw⟩,?_,?_,?_⟩
 ·intro f h
  have:=congrArg List.length h
  rw [yL] at this
  exact hw (av0.1 this)
 ·intro f g _
  exact am5 _ _
 ·intro e
  have hsum:(pres w).a4 e=(pres w).aK (jW w hw) e:=by
   unfold aa.a4
   rw [Fintype.sum_subsingleton _ (jW w hw)]
  rw [hsum,ga]
  have hle:w.countP (fun x=>decide (x.1=(gQ w).get e))≤2:=by
   have:=hc ((gQ w).get e)
   rw [avv]
   convert this using 3
   funext x
   rw [Bool.beq_eq_decide_eq]
  have qu:0 < w.countP (fun x=>decide (x.1=(gQ w).get e)):=by
   have hm:(gQ w).get e∈w.map Prod.fst:=by
    rw [←ati]; exact avk _ _
   obtain ⟨x,hx,pF⟩:=af4.1 hm
   exact List.countP_pos_iff.2 ⟨x,hx,by simpa using pF⟩
  omega
def zC (hw:w≠[]):D≃ₜ(pres w).aF where
 toFun d:=⟨jW w hw,⟨d.1,d.2⟩⟩
 invFun x:=⟨x.2.val,x.2.property⟩
 left_inv d:=rfl
 right_inv:=by rintro ⟨f,c⟩;obtain rfl:f=jW w hw:=am5 _ _;rfl
 continuous_toFun:=continuous_sigmaMk.comp (continuous_induced_rng.2 continuous_subtype_val)
 continuous_invFun:=continuous_sigma fun _=>(af.continuous_val).subtype_mk _
lemma vx (hw:w≠[]) (f:(pres w).Face) (k:Fin ((pres w).boundary f).length) (t:unitInterval) :(aO.Side.point ⟨f,k⟩ t:(pres w).aF) =
   zC w hw (z (((Fin.cast (yL w f) k:Fin w.length)+(t:ℝ)) / w.length)):=by
 obtain rfl:f=jW w hw:=am5 _ _;show (⟨jW w hw,af.side k t⟩:(pres w).aF)=⟨jW w hw,_⟩;congr 1;apply af.ext
 show ((Circle.exp (af.aP k t):Circle):ℂ) =
  ((Circle.exp (2*Real.pi*_):Circle):ℂ)
 congr 2;unfold af.aP;have hL:((((pres w).boundary (jW w hw)).length:ℕ):ℝ)=(w.length:ℝ):=by exact_mod_cast yL w _
 rw [hL];simp only [aoO];ring
lemma amo (hw:w ≠ []) (hc:∀ e,(w.filter (fun s=>s.1 == e)).length ≤ 2) (a b:D) :
  Relation.EqvGen.setoid (rel w) a b ↔ aO.setoid ((pres w).bS (aaP w hw hc))
    (zC w hw a) (zC w hw b):=by
 let e:=zC w hw
 let ids:=(pres w).bS (aaP w hw hc)
 have L:=yL w (jW w hw)
 constructor
 ·intro h
  refine ahC e (fun a b hab=>?_) h
  obtain ⟨i,j,hij,agH,t,rfl,rfl⟩:=hab
  let ki:Fin ((pres w).boundary (jW w hw)).length:=Fin.cast L.symm i
  let kj:Fin ((pres w).boundary (jW w hw)).length:=Fin.cast L.symm j
  let oi:(pres w).an:=⟨jW w hw,ki⟩
  let oj:(pres w).an:=⟨jW w hw,kj⟩
  have hdi:oi.bg = jq w i:=aem w _ ki
  have hdj:oj.bg = jq w j:=aem w _ kj
  have fu:oi ≠ oj:=by
   intro h
   apply hij
   have:=congrArg (fun o:(pres w).an=>(o.2:ℕ)) h
   exact af6 this
  have fB:oj.edge = oi.edge:=by
   show aa.aB oj.bg = aa.aB oi.bg
   rw [hdi,hdj,uo,uo]
   exact ((ael w i j).2 agH).symm
  have hnb:¬(pres w).bu oi.edge:=
   aa.i8 fu fB
  have asg:¬(pres w).bu oj.edge:=by rw [fB]; exact hnb
  have hpi:aO.Side.point ⟨jW w hw,ki⟩ t = e (z ((i + t) / w.length)):=
   vx w hw _ ki t
  by_cases acp:(w.get i).2 = (w.get j).2
  ·let pr:(pres w).ao:=
    ⟨oi,oj,fu,hnb,asg,.same,by
     show oj.bg = oi.bg
     rw [hdi,hdj]; exact (aeC w i j).2 ⟨agH,acp⟩⟩
   have g:=aO.Generator.glue (cT:=ids) pr.aw ⟨pr,rfl⟩ t
   have hpj:aO.Side.point ⟨jW w hw,kj⟩ t = e (z ((j + t) / w.length)):=
    vx w hw _ kj t
   refine Relation.EqvGen.rel _ _ ?_
   rw [if_pos acp]
   rw [←hpi,←hpj]
   exact g
  ·let pr:(pres w).ao:=
    ⟨oi,oj,fu,hnb,asg,.opposite,by
     show oj.bg = oi.bg.flip
     rw [hdi,hdj]; exact (zB w i j).2 ⟨agH,acp⟩⟩
   have g:=aO.Generator.glue (cT:=ids) pr.aw ⟨pr,rfl⟩ t
   have hpj:aO.Side.point ⟨jW w hw,kj⟩ (unitInterval.symm t) =
     e (z ((j + (1 - t)) / w.length)):=by
    rw [vx w hw _ kj,aqW]
    rfl
   refine Relation.EqvGen.rel _ _ ?_
   rw [if_neg acp]
   rw [←hpi,←hpj]
   exact g
 ·intro h
  have key:∀ x y,aO.Generator ids x y → rel w (e.symm x) (e.symm y):=by
   intro x y cb
   obtain ⟨_,⟨pr,rfl⟩,t⟩:=cb
   obtain ⟨⟨fs,ks⟩,⟨ft,kt⟩,fu,-,-,dir,compat⟩:=pr
   obtain rfl:fs = jW w hw:=am5 _ _
   obtain rfl:ft = jW w hw:=am5 _ _
   let i:Fin w.length:=Fin.cast L ks
   let j:Fin w.length:=Fin.cast L kt
   have hdi:=aem w (jW w hw) ks
   have hdj:=aem w (jW w hw) kt
   have hij:i ≠ j:=by
    intro h
    apply fu
    have:ks = kt:=af6 (by have:=congrArg Fin.val h; simpa [i,j] using this)
    rw [this]
   refine ⟨i,j,hij,?_⟩
   cases dir with
   | same=>
     have hd:jq w j = jq w i:=by
      have:=compat
      simp only at this
      rw [hdi,hdj] at this
      exact this
     obtain ⟨agH,acp⟩:=(aeC w i j).1 hd
     refine ⟨agH,t,?_,?_⟩
     ·show e.symm (aO.Side.point ⟨jW w hw,ks⟩ t) = _
      rw [vx w hw _ ks,ail]
     ·show e.symm (aO.Side.point ⟨jW w hw,kt⟩ t) = _
      rw [vx w hw _ kt,ail,if_pos acp]
   | opposite=>
     have hd:jq w j = (jq w i).flip:=by
      have:=compat
      simp only at this
      rw [hdi,hdj] at this
      exact this
     obtain ⟨agH,acp⟩:=(zB w i j).1 hd
     refine ⟨agH,t,?_,?_⟩
     ·show e.symm (aO.Side.point ⟨jW w hw,ks⟩ t) = _
      rw [vx w hw _ ks,ail]
     ·show e.symm (aO.Side.point ⟨jW w hw,kt⟩ (unitInterval.symm t)) = _
      rw [vx w hw _ kt,ail,if_neg acp,aqW]
  have:=ahC e.symm (s:=rel w) (fun x y cb=>Relation.EqvGen.rel _ _ (key x y cb)) h
  have h':Relation.EqvGen (rel w) a b:=by simpa only [e,ail] using this
  exact h'
def anz (hw:w≠[]) (hc:∀ e,(w.filter (fun s=>s.1 == e)).length≤2) :
  Quot (rel w)≃ₜ(pres w).aI (aaP w hw hc):=
 (wS (rel w)).trans
  (Homeomorph.Quotient.congr (zC w hw) (amo w hw hc))
end Word
end OMA.aak
end
noncomputable section
open aL.Topology.ai
open aL.Topology.ai.av
open aL.Topology.ai.aa
open Set
namespace OMA.Leaf8
open OMA.aak
def au3:Prop:=
 let D:=Metric.closedBall (0:ℂ) 1
 let z (r:ℝ):D:=⟨Real.fourierChar r,(Real.fourierChar r).2.le⟩
 let Q (w:List (ℕ×Bool)):=Quot (fun a b:D=>
  ∃ (i j:Fin w.length),i≠j∧(w.get i).1=(w.get j).1 ∧ ∃ t:Icc (0:ℝ) 1,a=z ((i+t)/w.length) ∧
   b=z ((j+if (w.get i).2=(w.get j).2 then (t:ℝ) else 1-t)/w.length))
 ∀ (M:Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M],
  ∀ (V:Type) [Fintype V] [DecidableEq V] (F:Finset (Finset V)),
  (∀ t∈F,t.card=3) →
  Nonempty ({x:V→ℝ | x∈stdSimplex ℝ V∧∃ t∈F,∀ v∉t,x v=0}≃ₜM) →
  Nonempty (M≃ₜMetric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1) ∨
  ∃ w:List (ℕ×Bool),w≠[] ∧
   (∀ e,(w.filter (fun s=>s.1 == e)).length≤2)∧Nonempty (M≃ₜQ w)
def bit {α:Type*}:aj α→Bool
 | .pos _=>true
 | .neg _=>false
section aqc
variable (P:aa) (h1:P.faces.length=1)
def bw:List P.Dart:=P.faces[0]'(by omega)
def word:List (ℕ×Bool):=(bw P h1).map fun d=>((aB d).val,bit d)
lemma yP (f:P.Face):P.boundary f=bw P h1:=by
 obtain ⟨f,hf⟩:=f;have:f=0:=by omega
 subst this;rfl
lemma asi (valid:P.ag) (e:P.Edge):e∈(bw P h1).map aB:=by
 have hm:=valid.2.2.2 e;have qu:0 < P.a4 e:=by omega
 unfold a4 at qu;obtain ⟨f,-,hf⟩:=Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 qu);unfold aK at hf;rw [yP P h1 f] at hf;exact aij.1 (Nat.pos_of_ne_zero hf)
lemma adA (valid:P.ag) (e:P.Edge) :
  e.val∈gQ (word P h1):=by unfold gQ word;rw [ati,aoN];obtain ⟨d,hd,rfl⟩:=af4.1 (asi P h1 valid e);exact af4.2 ⟨d,hd,rfl⟩
def cv (valid:P.ag) :
  P.Edge ≃ Fin (gQ (word P h1)).length:=
 Equiv.ofBijective
  (fun e=>⟨(gQ (word P h1)).idxOf e.val,
   avU.2 (adA P h1 valid e)⟩)
  (by
   constructor
   ·intro e e' h;simp only [Fin.mk.injEq] at h;exact af6 ((awo (adA P h1 valid e)).1 h)
   ·intro k;have hk:(gQ (word P h1))[k.val]∈gQ (word P h1):=List.getElem_mem _;unfold gQ at hk;rw [ati] at hk;obtain ⟨x,hx,hxk⟩:=af4.1 hk;unfold word at hx;obtain ⟨d,-,rfl⟩:=af4.1 hx;refine ⟨aB d,af6 ?_⟩;change List.idxOf (aB d).val (gQ (word P h1))=k;rw [show (aB d).val=(gQ (word P h1))[k.val] from hxk]
    exact avV (List.nodup_dedup _) k.val k.2)
lemma agd:(word P h1).length=(bw P h1).length:=by simp [word]
lemma amp (valid:P.ag) (d:P.Dart) (h:List.idxOf (aB d).val (gQ (word P h1)) < (gQ (word P h1)).length) :(a2.ofEquiv (cv P h1 valid)).mapDart d =
   if bit d=true then .pos ⟨_,h⟩ else .neg ⟨_,h⟩:=by cases d<;>rfl
lemma asj (valid:P.ag) :(bw P h1).map (a2.ofEquiv (cv P h1 valid)).mapDart =
   List.ofFn (jq (word P h1)):=by
 apply List.ext_getElem (by simp [agd])
 intro n hn1 hn2;rw [aqY,List.getElem_ofFn];have hn:n < (bw P h1).length:=by simpa using hn1
 unfold jq idx
 have amc:(word P h1).get ⟨n,by simpa [agd] using hn⟩ =
   ((aB (bw P h1)[n]).val,bit (bw P h1)[n]):=by simp [word]
 simp only [amc];exact amp P h1 valid _ _
lemma acP (valid:P.ag):word P h1≠[]:=by
 have:=valid.2.1 ⟨0,by omega⟩
 rw [yP P h1] at this;simpa [word] using this
lemma aen (valid:P.ag) (n:ℕ) :
  ((word P h1).filter (fun s=>s.1 == n)).length≤2:=by
 rw [←avv]
 unfold word
 rw [av6]
 by_cases hn:n < P.cm
 ·have hm:=valid.2.2.2 ⟨n,hn⟩
  have hsum:P.a4 ⟨n,hn⟩=P.aK ⟨0,by omega⟩ ⟨n,hn⟩:=by
   unfold a4
   have:Unique P.Face:=⟨⟨⟨0,by omega⟩⟩,fun f=>af6 (by have:=f.2; omega)⟩
   rw [Fintype.sum_unique]
   exact congrArg (P.aK · _) (am5 _ _)
  unfold aK at hsum
  rw [yP P h1,awI,av6] at hsum
  have:(bw P h1).countP ((fun s:ℕ×Bool=>s.1 == n) ∘
    fun d=>((aB d).val,bit d))=P.a4 ⟨n,hn⟩:=by
   rw [hsum]
   apply List.countP_congr
   intro d _
   simp [aoM]
  omega
 ·have:(bw P h1).countP ((fun s:ℕ×Bool=>s.1 == n) ∘
    fun d=>((aB d).val,bit d))=0:=by
   rw [List.countP_eq_zero]
   intro d _
   have:=(aB d).2
   simp only [Function.comp,beq_iff_eq]
   omega
  omega
def ask (valid:P.ag) :
  ay P (pres (word P h1)) where
 bx:=a2.ofEquiv (cv P h1 valid)
 aC:=finCongr (by simp [pres,h1])
 aW:=by intro f;rw [yP P h1 f,asj P h1 valid,z2]
include h1 in
lemma akr (valid:P.ag) :
  ∃ w:List (ℕ×Bool),w≠[]∧(∀ e,(w.filter (fun s=>s.1 == e)).length≤2) ∧
   Nonempty (P.aI valid≃ₜQuot (rel w)):=⟨word P h1,acP P h1 valid,aen P h1 valid,⟨((ask P h1 valid).bW valid (aaP _ (acP P h1 valid) (aen P h1 valid))).trans (anz _ (acP P h1 valid) (aen P h1 valid)).symm⟩⟩
end aqc
lemma leaf:au3:=by intro M _ _ _ _ _ _ V _ _ F hF ⟨φ⟩;let T:bn M:=⟨V,F,hF,φ⟩;have asl:=T.agw;have valid:=T.g1 asl;have conn:=T.ir asl;obtain ⟨h1⟩:=T.oT valid;let R:=Reduction.aco ⟨_,valid⟩ conn;obtain ⟨h2⟩:=R.xc.bK;obtain ⟨w,hw,hc,⟨h3⟩⟩:=akr R.target.presentation R.xh R.target.valid;exact Or.inr ⟨w,hw,hc,⟨(T.homeo.symm.trans h1.symm).trans (h2.trans h3)⟩⟩
end OMA.Leaf8
end

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1.H1 :=
  OMA.Leaf8.leaf
