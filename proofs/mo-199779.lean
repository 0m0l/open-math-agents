import OMAStatements.S_mo_199779
import Mathlib

-- Problem: mo-199779
-- Upstream: https://mathoverflow.net/questions/199779
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_199779
open OMA.S_mo_199779
noncomputable section
variable {X : ChainComplexAb} {n : ℕ}
abbrev C (U : ChainSubcomplex X) := subcomplexToChain U
abbrev I (U V : ChainSubcomplex X) := subcomplexInter U V
abbrev q (X : ChainComplexAb) (n : ℕ) : cycles X n →+ Homology X n :=
  QuotientAddGroup.mk' _
lemma reps (x : Homology X n) : ∃ a : cycles X n, q X n a = x :=
  QuotientAddGroup.mk'_surjective _ x
lemma zeroQ (a : cycles X n) : q X n a = 0 ↔ ∃ w, X.d n w = a.val :=
  QuotientAddGroup.eq_zero_iff a
def sc (U : ChainSubcomplex X) (x : X.obj n) (h : x ∈ U.sub n)
    (e : x ∈ cycles X n) : cycles (C U) n :=
  ⟨⟨x,h⟩, by
    cases n with
    | zero => trivial
    | succ k => exact Subtype.ext (show X.d k x = 0 from e)⟩
def inc (U : ChainSubcomplex X) (a : cycles (C U) n) : cycles X n :=
  ⟨a.val.val, by
    cases n with
    | zero => trivial
    | succ k => exact congrArg Subtype.val (show (C U).d k a.val = 0 from a.property)⟩
lemma zeroS {U : ChainSubcomplex X} (a : cycles (C U) n) :
    q (C U) n a = 0 ↔ ∃ w ∈ U.sub (n+1), X.d n w = (inc U a).val := by
  rw [zeroQ]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨w.val,w.property,congrArg Subtype.val h⟩
  · rintro ⟨w,h,e⟩
    exact ⟨⟨w,h⟩,Subtype.ext e⟩
variable (U V : ChainSubcomplex X)
def left (a : cycles (C (I U V)) n) :=
  sc U (inc _ a).val a.val.property.1 (inc _ a).property
def right (a : cycles (C (I U V)) n) :=
  sc V (inc _ a).val a.val.property.2 (inc _ a).property
lemma alpha (a : cycles (C (I U V)) n) :
    mvAlpha U V n (q _ _ a) = (q _ _ (left U V a), -q _ _ (right U V a)) := rfl
lemma beta (a : cycles (C U) n) (b : cycles (C V) n) :
    mvBeta U V n (q _ _ a,q _ _ b) = q X n (inc U a + inc V b) :=
  (map_add (q X n) _ _).symm
def Cover := ∀ k (x : X.obj k), ∃ u ∈ U.sub k, ∃ v ∈ V.sub k, u + v = x
lemma dc (w : X.obj (n+1)) : X.d n w ∈ cycles X n := by
  cases n with
  | zero => trivial
  | succ k => exact X.d_comp_d k w
lemma exB (h : Cover U V) (y : Homology (C U) n × Homology (C V) n) :
    mvBeta U V n y = 0 ↔ ∃ z, mvAlpha U V n z = y := by
  constructor
  · obtain ⟨a,b⟩ := y
    obtain ⟨a,rfl⟩ := reps a
    obtain ⟨b,rfl⟩ := reps b
    rw [beta,zeroQ]
    rintro ⟨w,hw⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := h _ w
    rw [map_add] at hw
    change _ = (inc U a).val + (inc V b).val at hw
    have e : (inc U a).val - X.d n u = X.d n v - (inc V b).val := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm _ (X.d n u), hw]
    let t := sc (I U V) ((inc U a).val - X.d n u)
      ⟨(U.sub n).sub_mem a.val.property (U.d_mem n hu),
       by rw [e]; exact (V.sub n).sub_mem (V.d_mem n hv) b.val.property⟩
      ((cycles X n).sub_mem (inc U a).property (dc u))
    refine ⟨q _ _ t, ?_⟩
    rw [alpha]
    apply Prod.ext
    · change q _ _ (left U V t) = q _ _ a
      symm
      rw [← sub_eq_zero, ← map_sub,zeroS]
      exact ⟨u,hu,by change _ = (inc U a).val - ((inc U a).val - X.d n u); abel⟩
    · change -q _ _ (right U V t) = q _ _ b
      rw [neg_eq_iff_add_eq_zero, ← map_add,zeroS]
      refine ⟨v,hv,?_⟩
      change _ = ((inc U a).val - X.d n u) + (inc V b).val
      rw [e,sub_add_cancel]
  · rintro ⟨z,rfl⟩
    obtain ⟨a,rfl⟩ := reps z
    rw [alpha, ← map_neg, beta]
    change q X n (inc _ a + -inc _ a) = 0
    rw [add_neg_cancel,map_zero]
def Split (x : cycles X (n+1)) (u : X.obj (n+1)) :=
  u ∈ U.sub (n+1) ∧ x.val - u ∈ V.sub (n+1)
lemma splits (h : Cover U V) (x : cycles X (n+1)) : ∃ u, Split U V x u := by
  obtain ⟨u,hu,v,hv,e⟩ := h _ x.val
  exact ⟨u,hu,by rw [← e, add_sub_cancel_left]; exact hv⟩
def edge {x : cycles X (n+1)} {u : X.obj (n+1)} (s : Split U V x u) :=
  sc (I U V) (X.d n u) ⟨U.d_mem n s.1,by
    have H := V.d_mem n s.2
    rw [map_sub,show X.d n x.val = 0 from x.property,zero_sub] at H
    exact (V.sub n).neg_mem_iff.mp H⟩ (dc u)
lemma uniqueEdge {x y : cycles X (n+1)} {u v : X.obj (n+1)}
    (s : Split U V x u) (t : Split U V y v) (e : x.val = y.val) :
    q _ _ (edge U V s) = q _ _ (edge U V t) := by
  rw [← sub_eq_zero,← map_sub,zeroS]
  refine ⟨u-v,⟨(U.sub _).sub_mem s.1 t.1,?_⟩,map_sub _ _ _⟩
  have H := (V.sub _).sub_mem t.2 s.2
  rw [e, sub_sub_sub_cancel_left] at H
  exact H
lemma deltaExists (h : Cover U V) (n : ℕ) :
    ∃ D : Homology X (n+1) →+ Homology (C (I U V)) n,
      ∀ (x : cycles X (n+1)) (u) (s : Split U V x u),
        D (q _ _ x) = q _ _ (edge U V s) := by
  choose f hf using fun x : cycles X (n+1) => splits U V h x
  let g := fun x => q _ _ (edge U V (hf x))
  have spec (x : cycles X (n+1)) (u) (s : Split U V x u) :
      g x = q _ _ (edge U V s) := uniqueEdge U V _ _ rfl
  let F : cycles X (n+1) →+ Homology (C (I U V)) n :=
    { toFun := g
      map_zero' := by
        rw [spec 0 0 ⟨(U.sub _).zero_mem,by simp⟩,zeroS]
        exact ⟨0,(I U V |>.sub _).zero_mem,rfl⟩
      map_add' := by
        intro x y
        have s : Split U V (x+y) (f x + f y) := by
          refine ⟨(U.sub _).add_mem (hf x).1 (hf y).1,?_⟩
          change x.val + y.val - _ ∈ _
          rw [add_sub_add_comm]
          exact (V.sub _).add_mem (hf x).2 (hf y).2
        rw [spec _ _ s]
        unfold g
        rw [← map_add]
        exact congrArg (q _ _) (Subtype.ext (Subtype.ext (map_add (X.d n) _ _))) }
  have H : (boundaries X (n+1)).addSubgroupOf (cycles X (n+1)) ≤ F.ker := by
    rintro x ⟨w,hw⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := h _ w
    have s : Split U V x (X.d (n+1) u) := by
      refine ⟨U.d_mem _ hu,?_⟩
      change X.d (n+1) (u+v) = x.val at hw
      rw [← hw,map_add,add_sub_cancel_left]
      exact V.d_mem _ hv
    change g x = 0
    rw [spec _ _ s,zeroS]
    exact ⟨0,(I U V |>.sub _).zero_mem,(map_zero _).trans (X.d_comp_d n u).symm⟩
  exact ⟨QuotientAddGroup.lift _ F H,spec⟩

variable (D : Homology X (n+1) →+ Homology (C (I U V)) n)
    (spec : ∀ (x : cycles X (n+1)) (u) (s : Split U V x u),
        D (q _ _ x) = q _ _ (edge U V s))
include spec in
lemma exD (h : Cover U V) (x : Homology X (n+1)) :
    D x = 0 ↔ ∃ y, mvBeta U V (n+1) y = x := by
  constructor
  · obtain ⟨x,rfl⟩ := reps x
    obtain ⟨u,s⟩ := splits U V h x
    rw [spec x u s,zeroS]
    rintro ⟨w,hw,e⟩
    change X.d n w = X.d n u at e
    have z : X.d n (u-w) = 0 := by rw [map_sub,e,sub_self]
    let a := sc U (u-w) ((U.sub _).sub_mem s.1 hw.1) z
    let b := sc V (x.val - (u-w)) (by
      rw [← sub_add]; exact (V.sub _).add_mem s.2 hw.2)
      (show X.d n _ = 0 by rw [map_sub,z,show X.d n x.val = 0 from x.property,sub_self])
    refine ⟨(q _ _ a,q _ _ b),?_⟩
    rw [beta]
    exact congrArg (q X _) (Subtype.ext (add_sub_cancel _ _))
  · rintro ⟨⟨a,b⟩,rfl⟩
    obtain ⟨a,rfl⟩ := reps a
    obtain ⟨b,rfl⟩ := reps b
    have s : Split U V (inc U a + inc V b) (inc U a).val := by
      refine ⟨a.val.property,?_⟩
      change (inc U a).val + (inc V b).val - _ ∈ _
      rw [add_sub_cancel_left]
      exact b.val.property
    rw [beta,spec _ _ s,zeroS]
    exact ⟨0,(I U V |>.sub _).zero_mem,(map_zero _).trans
      (show X.d n (inc U a).val = 0 from (inc U a).property).symm⟩
include spec in
lemma exA (h : Cover U V) (z : Homology (C (I U V)) n) :
    mvAlpha U V n z = 0 ↔ ∃ x, D x = z := by
  constructor
  · obtain ⟨a,rfl⟩ := reps z
    rw [alpha,Prod.mk_eq_zero,neg_eq_zero,zeroS,zeroS]
    rintro ⟨⟨u,hu,eu⟩,v,hv,ev⟩
    let x : cycles X (n+1) := ⟨u-v,show X.d n (u-v) = 0 by
      rw [map_sub,eu,ev]; exact sub_self _⟩
    have s : Split U V x u := by
      refine ⟨hu,?_⟩
      change u-v-u ∈ _
      rw [sub_right_comm,sub_self,zero_sub]
      exact (V.sub _).neg_mem hv
    refine ⟨q _ _ x,?_⟩
    rw [spec x u s]
    exact congrArg (q _ _) (Subtype.ext (Subtype.ext eu))
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := reps x
    obtain ⟨u,s⟩ := splits U V h x
    rw [spec x u s,alpha,Prod.mk_eq_zero,neg_eq_zero,zeroS,zeroS]
    refine ⟨⟨u,s.1,rfl⟩,u-x.val,?_,?_⟩
    · rw [← neg_sub]; exact (V.sub _).neg_mem s.2
    · rw [map_sub,show X.d n x.val = 0 from x.property,sub_zero]; rfl

lemma part1 :
    (∀ (X : ChainComplexAb) (U V : ChainSubcomplex X),
      (∀ n (x : X.obj n), ∃ u ∈ U.sub n, ∃ v ∈ V.sub n, u + v = x) →
      ∀ n, ∃ (δ : Homology X (n + 1) →+ Homology (subcomplexToChain (subcomplexInter U V)) n),
        (∀ y, mvBeta U V (n + 1) y = 0 ↔ ∃ z, mvAlpha U V (n + 1) z = y) ∧
        (∀ x, δ x = 0 ↔ ∃ y, mvBeta U V (n + 1) y = x) ∧
        (∀ z, mvAlpha U V n z = 0 ↔ ∃ x, δ x = z) ∧
        (Function.Surjective (mvBeta U V (n + 1)) ↔ Function.Injective (mvAlpha U V n))) := by
  intro X U V h n
  obtain ⟨D,s⟩ := deltaExists U V h n
  refine ⟨D,exB U V h,exD U V D s h,exA U V D s h,?_⟩
  rw [injective_iff_map_eq_zero]
  constructor
  · intro sur z hz
    obtain ⟨x,rfl⟩ := (exA U V D s h z).mp hz
    exact (exD U V D s h x).mpr (sur x)
  · intro inj x
    exact (exD U V D s h x).mp (inj _ ((exA U V D s h _).mpr ⟨x,rfl⟩))
abbrev T := circleChainComplex
abbrev A := upperArcSub
abbrev B := lowerArcSub
lemma coverCircle : Cover A B := by
  intro n x
  match n with
  | 0 => exact ⟨x,trivial,0,trivial,add_zero _⟩
  | 1 =>
    rcases x with ⟨a,b⟩
    exact ⟨(a,0),rfl,(0,b),rfl,Prod.ext (Int.add_zero a) (Int.zero_add b)⟩
  | k+2 => exact ⟨x,trivial,0,trivial,add_zero _⟩
lemma sumZero (x : cycles T 1) : x.val.1 + x.val.2 = 0 :=
  congrArg Prod.snd (show T.d 0 x.val = 0 from x.property)
lemma arcZero (W : ChainSubcomplex T)
    (h : ∀ x ∈ W.sub 1, x.1 = 0 ∨ x.2 = 0) (z : Homology (C W) 1) : z = 0 := by
  obtain ⟨a,rfl⟩ := reps z
  rw [zeroS]
  refine ⟨0,(W.sub _).zero_mem,?_⟩
  rw [map_zero]
  have e := sumZero (inc W a)
  have f := h (inc W a).val a.val.property
  apply Prod.ext <;> change (0 : ℤ) = _ <;> omega
def loopZ (a : ℤ) : cycles T 1 :=
  ⟨(a,-a),show (-(a + -a),a + -a) = ((0,0) : ℤ × ℤ) by simp⟩
def loopH : ℤ →+ Homology T 1 :=
  (q T 1).comp
    { toFun := loopZ
      map_zero' := Subtype.ext (Prod.ext rfl (neg_zero : -(0:ℤ) = 0))
      map_add' := fun a b => Subtype.ext (Prod.ext rfl (neg_add a b)) }
lemma loopBij : Function.Bijective loopH := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨w,hw⟩ := (zeroQ (loopZ a)).mp ha
    exact (congrArg Prod.fst hw).symm
  · intro z
    obtain ⟨x,rfl⟩ := reps z
    refine ⟨x.val.1, congrArg (q T 1) (Subtype.ext (Prod.ext rfl ?_))⟩
    change -x.val.1 = x.val.2
    have := sumZero x
    omega

lemma part2 :
    ((∀ n (x : circleChainComplex.obj n),
        ∃ u ∈ upperArcSub.sub n, ∃ v ∈ lowerArcSub.sub n, u + v = x) ∧
      (∀ x : Homology (subcomplexToChain upperArcSub) 1, x = 0) ∧
      (∀ x : Homology (subcomplexToChain lowerArcSub) 1, x = 0) ∧
      (∀ x : Homology (subcomplexToChain (subcomplexInter upperArcSub lowerArcSub)) 1, x = 0) ∧
      Nonempty (Homology circleChainComplex 1 ≃+ Int) ∧
      Nonempty ((mvAlpha upperArcSub lowerArcSub 0).ker ≃+ Int)) := by
  have a := arcZero A (fun _ hx => Or.inr hx)
  have b := arcZero B (fun _ hx => Or.inl hx)
  let e := (AddEquiv.ofBijective loopH loopBij).symm
  refine ⟨coverCircle,a,b,arcZero (I A B) (fun _ hx => Or.inr hx.1),⟨e⟩,?_⟩
  obtain ⟨D,_,hd,ha,_⟩ := part1 T A B coverCircle 0
  let f := D.codRestrict (mvAlpha A B 0).ker (fun x => (ha _).mpr ⟨x,rfl⟩)
  have bij : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨⟨u,v⟩,rfl⟩ := (hd x).mp (congrArg Subtype.val hx)
      rw [a u,b v]
      exact map_zero _
    · rintro ⟨z,hz⟩
      obtain ⟨x,hx⟩ := (ha z).mp hz
      exact ⟨x,Subtype.ext hx⟩
  exact ⟨(AddEquiv.ofBijective f bij).symm.trans e⟩

section
variable (G : SmallGroupoid)
abbrev loopGroup (o : G.Obj) : Group (G.Hom o o) where
  mul := G.comp
  one := G.id o
  inv := G.inv
  mul_assoc := G.comp_assoc
  one_mul := G.id_comp
  mul_one := G.comp_id
  inv_mul_cancel := G.inv_comp

variable (p : Bool → G.Obj)
abbrev Arrows := ∀ x y : Bool, G.Hom (p x) (p y)
variable (a b : Arrows G p)
    (ai : ∀ x, a x x = G.id (p x))
    (ac : ∀ x y z, a x z = G.comp (a y z) (a x y))
    (bi : ∀ x, b x x = G.id (p x))
    (bc : ∀ x y z, b x z = G.comp (b y z) (b x y))

abbrev Paths := ∀ x y : Bool, ℤ → G.Hom (p x) (p y)
def Law (f : Paths G p) :=
  ∀ x y z m n, f x z (m+n) = G.comp (f y z n) (f x y m)
def Fits (f : Paths G p) :=
  (∀ x y, f x y 0 = a x y) ∧ (∀ x y, f x y (arcPotential y - arcPotential x) = b x y)

include ai ac bi bc in
lemma buildPaths : ∃ f : Paths G p, Law G p f ∧ Fits G p a b f := by
  let _ := loopGroup G (p false)
  let r := G.comp (a true false) (b false true)
  let f : Paths G p := fun x y n =>
    G.comp (a false y) (G.comp (r ^ n) (a x false))
  have law : Law G p f := by
    intro x y z m n
    unfold f
    rw [add_comm,zpow_add]
    change G.comp _ (G.comp (G.comp (r ^ n) (r ^ m)) _) = _
    rw [G.comp_assoc,G.comp_assoc (a false z),G.comp_assoc (r ^ n) (a y false),
      ← G.comp_assoc (a y false) (a false y),← ac,ai,G.id_comp]
  have zero (x y) : f x y 0 = a x y := by
    unfold f
    rw [zpow_zero]
    change G.comp _ (G.comp (G.id _) _) = _
    rw [G.id_comp,← ac]
  have one : f false true 1 = b false true := by
    unfold f
    rw [zpow_one,ai,G.comp_id]
    unfold r
    rw [← G.comp_assoc,← ac,ai,G.id_comp]
  refine ⟨f,law,zero,?_⟩
  intro x y
  cases x <;> cases y
  · rw [sub_self,zero,ai,bi]
  · exact one
  · have e := law true false true (-1) 1
    rw [show (-1:ℤ)+1 = 0 by rfl,zero,ai,one] at e
    change f true false (-1) = _
    calc
      _ = G.comp (G.comp (b true false) (b false true)) (f true false (-1)) := by
        rw [← bc,bi,G.id_comp]
      _ = _ := by rw [G.comp_assoc,← e,G.comp_id]
  · rw [sub_self,zero,ai,bi]

lemma pathsUnique (f g : Paths G p) (lf : Law G p f) (lg : Law G p g)
    (hf : Fits G p a b f) (hg : Fits G p a b g) : f = g := by
  have base (x y) : f x y 0 = g x y 0 := (hf.1 x y).trans (hg.1 x y).symm
  have step (x y) : f x y (arcPotential y - arcPotential x) =
      g x y (arcPotential y - arcPotential x) := (hf.2 x y).trans (hg.2 x y).symm
  have pos : f false false 1 = g false false 1 := by
    rw [show (1:ℤ) = (arcPotential true - arcPotential false) + 0 by rfl,
      lf _ true,lg _ true,base,step]
  have neg : f false false (-1) = g false false (-1) := by
    rw [show (-1:ℤ) = 0 + (arcPotential false - arcPotential true) by rfl,
      lf _ true,lg _ true,base,step]
  have loops (n : ℤ) : f false false n = g false false n := by
    induction n using Int.induction_on with
    | zero => exact base _ _
    | succ i ih => rw [lf _ false,lg _ false,ih,pos]
    | pred i ih => rw [sub_eq_add_neg,lf _ false,lg _ false,ih,neg]
  funext x y n
  rw [show n = (0+n)+0 by simp,lf _ false,lg _ false,base,
    lf _ false,lg _ false,base,loops]
end

lemma part3 :
    (inclUpperArc.comp inclS0ToArc = inclLowerArc.comp inclS0ToArc ∧
      ∀ (G : SmallGroupoid)
        (F₁ F₂ : GroupoidFunctor indiscreteTwoGpd G),
        F₁.comp inclS0ToArc = F₂.comp inclS0ToArc →
        ∃! F : GroupoidFunctor circleGpd G,
          F.comp inclUpperArc = F₁ ∧ F.comp inclLowerArc = F₂) := by
  constructor
  · have h : (fun {x y : Bool} (_ : PLift (x = y)) => (0 : ℤ)) =
        (fun {x y : Bool} (_ : PLift (x = y)) => arcPotential y - arcPotential x) := by
      funext x y e
      cases e.down
      rw [sub_self]
    unfold GroupoidFunctor.comp
    simp only [inclUpperArc,inclLowerArc,inclS0ToArc]
    congr 1
  intro G F₁ F₂ eq
  cases F₁ with | mk p a ai ac =>
   cases F₂ with | mk t b bi bc =>
    have e : p = t := congrArg GroupoidFunctor.mapObj eq
    cases e
    let u : Arrows G p := fun x y => @a x y PUnit.unit
    let v : Arrows G p := fun x y => @b x y PUnit.unit
    obtain ⟨f,law,hf⟩ := buildPaths G p u v ai
      (fun x y z => @ac x y z PUnit.unit PUnit.unit) bi
      (fun x y z => @bc x y z PUnit.unit PUnit.unit)
    let F : GroupoidFunctor circleGpd G :=
      { mapObj := p
        mapHom := fun {x y} m => f x y m
        map_id := fun x => (hf.1 x x).trans (ai x)
        map_comp := fun {x y z} n m => law x y z m n }
    refine ⟨F,⟨?_,?_⟩,?_⟩
    · unfold GroupoidFunctor.comp
      congr 1
      funext x y m
      exact hf.1 x y
    · unfold GroupoidFunctor.comp
      congr 1
      funext x y m
      exact hf.2 x y
    · rintro ⟨t,c,ci,cc⟩ ⟨h,k⟩
      have et : t = p := congrArg GroupoidFunctor.mapObj h
      cases et
      let g : Paths G p := fun x y n => @c x y n
      have hg : Fits G p u v g := by
        unfold GroupoidFunctor.comp at h k
        injection h with _ h'
        injection k with _ k'
        constructor
        · intro x y
          exact congrFun (congrFun (congrFun h' x) y) PUnit.unit
        · intro x y
          exact congrFun (congrFun (congrFun k' x) y) PUnit.unit
      have E := pathsUnique G p u v g f (fun x y z m n => @cc x y z n m) law hg hf
      unfold F
      congr 1
def R : S3 := ⟨.r1,false⟩
def S : S3 := c2ToS3 ⟨true⟩
lemma factor {Q : Type} [Group Q] (φ : S3 →* Q)
    (comm : φ R * φ S = φ S * φ R) (g : S3) :
    φ g = φ (c2ToS3 ⟨g.refl⟩) := by
  have e : φ R = 1 := by
    have H : φ R * φ S = φ R * φ R * φ S := by
      rw [comm,← map_mul,← map_mul,← map_mul]
      rfl
    have h := mul_right_cancel H
    exact mul_left_cancel (show φ R * φ R = φ R * 1 by rw [mul_one]; exact h.symm)
  rcases g with ⟨r,s⟩
  cases r
  · rfl
  · rw [show (S3.mk .r1 s) = R * c2ToS3 ⟨s⟩ by cases s <;> rfl, map_mul,e,one_mul]
    cases s <;> rfl
  · rw [show (S3.mk .r2 s) = R * R * c2ToS3 ⟨s⟩ by cases s <;> rfl,
      map_mul,map_mul,e,one_mul,one_mul]
    cases s <;> rfl

lemma part4 :
    ((∀ (Q : Type) [Group Q] (φ : S3 →* Q),
        (∀ b : C2, φ (c2ToS3 b) = 1) → ∀ g : S3, φ g = 1) ∧
      (∀ (Pi2UW Pi2XV : Type) [Group Pi2UW] [Group Pi2XV]
        (δ₁ : Pi2UW →* C2) (δ₂ : Pi2XV →* S3) (e : Pi2UW →* Pi2XV),
        Function.Surjective δ₂ →
        (∀ x, δ₂ (e x) = c2ToS3 (δ₁ x)) →
        ¬ Function.Surjective e) ∧
      (∀ (A : Type) [CommGroup A],
        Function.Bijective (fun φ : S3 →* A => φ.comp c2ToS3))) := by
  refine ⟨?_,?_,?_⟩
  · intro Q inst φ h g
    rw [factor φ (by unfold S; rw [h,mul_one,one_mul]),h]
  · intro P Q i j d k e sur compat es
    obtain ⟨y,hy⟩ := sur R
    obtain ⟨x,rfl⟩ := es y
    rw [compat] at hy
    have bad : Rot3.r0 = Rot3.r1 := congrArg S3.rot hy
    contradiction
  · intro Q inst
    constructor
    · intro φ ψ h
      ext g
      rw [factor φ (mul_comm _ _) g,factor ψ (mul_comm _ _) g]
      exact DFunLike.congr_fun h _
    · intro φ
      let sign : S3 →* C2 :=
        { toFun := fun g => ⟨g.refl⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      exact ⟨φ.comp sign,rfl⟩
end
end OMA.Aux_mo_199779

open OMA.Aux_mo_199779 in
theorem OMA.solution : type_of% @OMA.S_mo_199779.main := by
  exact ⟨part1,part2,part3,part4⟩
