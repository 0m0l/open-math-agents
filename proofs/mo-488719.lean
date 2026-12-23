import OMAStatements.S_mo_488719
import Mathlib

-- Credit: @damred

/-!
# A symmetric nonstandard Euler lattice in rank three

This answers the existence question in https://mathoverflow.net/questions/488719.
The Cartan matrix of the example is

    1 2 3
    2 3 4
    3 4 4

and (-2, 1, 0) has norm -1. We build it starting with the identity, via the
nine elementary column additions in `build`.

Here is the realization principle. Keep a complete orthogonal family of
idempotents and the corresponding scalar characters χᵢ. To add column u to
column v, take the trivial square-zero extension of A by M = A eᵤ with
right action through χᵥ. As u ≠ v, the new kernel M is projective over the
new algebra B: its copy is isomorphic to B eᵤ. The lifted idempotents and
characters retain their properties. The new contribution to the (i,j)
corner is exactly eᵢ A eᵤ if j = v, and zero otherwise.

The dimension argument uses arbitrary modules, not just finite ones. A free
A-module, restricted along B → A, has projective dimension at most one
by taking direct sums of the kernel sequence. Resolving over A bounds the
projective dimension after restriction by the old bound plus one. Every
B-module is an extension of two modules annihilated by the kernel, so the
same bound applies to all B-modules.
-/

namespace ColumnStep
noncomputable section
open OMA.S_mo_488719
open CategoryTheory

/-! ## Projective dimension across a split square-zero quotient -/

section Inflation
variable {B A : Type} [Ring B] [Ring A]

def SplitKernel (p : B →+* A) : Prop :=
  ∃ (s : RingHom.ker p →ₗ[B] B) (t : B →ₗ[B] RingHom.ker p),
    ∀ x, t (s x) = x

lemma freeInflate (p : B →+* A) (hp : Function.Surjective p) (h : SplitKernel p)
    (I : Type) :
    HasProjectiveDimensionLE ((ModuleCat.restrictScalars p).obj (ModuleCat.of A (I →₀ A))) 1 := by
  classical
  obtain ⟨s,t,ht⟩ := h
  let K := RingHom.ker p
  have hK : Module.Projective B (I →₀ K) := by
    refine Module.Projective.of_split (Finsupp.mapRange.linearMap s)
      (Finsupp.mapRange.linearMap t) ?_
    apply LinearMap.ext
    intro x
    ext i
    exact congrArg Subtype.val (ht (x i))
  let m : Module B A := Module.compHom A p
  let q : B →ₗ[B] A := { toFun := p, map_add' := map_add p, map_smul' := map_mul p }
  let g : (I →₀ B) →ₗ[B] (I →₀ A) := Finsupp.mapRange.linearMap q
  let f : (I →₀ K) →ₗ[B] (I →₀ B) := Finsupp.mapRange.linearMap K.subtype
  have he : Function.Exact f g := by
    intro x
    constructor
    · intro he
      have hx (i) : x i ∈ K := by
        change (g x) i = 0
        rw [he];rfl
      let y : I →₀ K := Finsupp.onFinset x.support (fun i ↦ ⟨x i,hx i⟩)
        (fun i hi ↦ Finsupp.mem_support_iff.mpr fun h ↦ hi (Subtype.ext h))
      exact ⟨y,Finsupp.ext fun i ↦ rfl⟩
    · rintro ⟨y,rfl⟩
      exact Finsupp.ext fun i ↦ (y i).2
  let S := ModuleCat.shortComplexOfCompEqZero f g he.linearMap_comp_eq_zero
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S he
    (Finsupp.mapRange_injective K.subtype (map_zero K.subtype) K.subtype_injective) (Finsupp.mapRange_surjective q (map_zero q) hp)
  have h₁ : HasProjectiveDimensionLT (ModuleCat.of B (I →₀ K)) 1 := inferInstance
  have h₂ : HasProjectiveDimensionLT (ModuleCat.of B (I →₀ B)) 2 := inferInstance
  exact hS.hasProjectiveDimensionLT_X₃ 1 h₁ h₂

end Inflation

section Transfer
variable {B A : Type} [Ring B] [Ring A]

lemma inflate (p : B →+* A) (hp : Function.Surjective p) (h : SplitKernel p)
    (n : ℕ) (M : ModuleCat.{0} A) (hM : HasProjectiveDimensionLE M n) :
    HasProjectiveDimensionLE ((ModuleCat.restrictScalars p).obj M) (n+1) := by
  let F := ModuleCat.restrictScalars.{0} p
  induction n generalizing M with
  | zero =>
    have := (projective_iff_hasProjectiveDimensionLE_zero M).mpr hM
    let q := Finsupp.linearCombination A (id : M → M)
    obtain ⟨s,hs⟩ := Module.projective_lifting_property q LinearMap.id
      (Finsupp.linearCombination_surjective _ Function.surjective_id)
    let r : Retract M (ModuleCat.of A (M →₀ A)) :=
      ⟨ModuleCat.ofHom s,ModuleCat.ofHom q,ModuleCat.hom_ext hs⟩
    have := freeInflate p hp h M
    exact (r.map F).hasProjectiveDimensionLT 2
  | succ n ih =>
    let q := Finsupp.linearCombination A (id : M → M)
    have hs : Function.Surjective q := Finsupp.linearCombination_surjective _ Function.surjective_id
    have e := LinearMap.shortExact_shortComplexKer hs
    have hfree : Projective q.shortComplexKer.X₂ :=
      inferInstanceAs (Projective (ModuleCat.of A (M →₀ A)))
    have hk := (e.hasProjectiveDimensionLT_X₃_iff n hfree).mp hM
    have h₁ := ih _ hk
    have h₂ := freeInflate p hp h M
    have h₃ := hasProjectiveDimensionLT_of_ge
      (F.obj (ModuleCat.of A (M →₀ A))) 2 (n+3) (by omega)
    let T := q.shortComplexKer.map F
    have hT := ModuleCat.shortComplex_shortExact T (LinearMap.exact_subtype_ker_map q)
      (LinearMap.ker q).subtype_injective hs
    exact hT.hasProjectiveDimensionLT_X₃ (n+2) h₁ h₃

end Transfer

section SquareZero
variable {B A : Type} [Ring B] [Ring A]

lemma killed (p : B →+* A) (s : A →+* B) (hs : ∀ a, p (s a) = a)
    (h : SplitKernel p) (n : ℕ) (ha : ∀ M : ModuleCat.{0} A, HasProjectiveDimensionLE M n)
    (X : Type) [AddCommGroup X] [Module B X] (hx : ∀ b, p b = 0 → ∀ x : X, b • x = 0) :
    HasProjectiveDimensionLE (ModuleCat.of B X) (n+1) := by
  let m : Module A X := Module.compHom X s
  let Y := ModuleCat.of A X
  let V := (ModuleCat.restrictScalars p).obj Y
  have hv : HasProjectiveDimensionLE V (n+1) :=
    inflate p (fun a ↦ ⟨s a,hs a⟩) h n Y (ha Y)
  have he (b : B) (x : X) : s (p b) • x = b • x := by
    rw [← sub_eq_zero,← sub_smul]
    apply hx
    rw [map_sub,hs,sub_self]
  let e : V ≃ₗ[B] X := {
    toFun := fun x ↦ x
    invFun := fun x ↦ x
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := he }
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
    (M := V) (N := ModuleCat.of B X) e (n+1)

/-- Works also for modules of arbitrary cardinality: the annihilator of the
square-zero kernel and its quotient are both modules over the previous algebra. -/
lemma transfer (p : B →+* A) (s : A →+* B) (hs : ∀ a, p (s a) = a)
    (h : SplitKernel p) (hz : ∀ b c, p b = 0 → p c = 0 → b*c = 0)
    (ha : HasFiniteGlobalDimension A) : HasFiniteGlobalDimension B := by
  obtain ⟨n,hn⟩ := ha
  refine ⟨n+1, fun X ↦ ?_⟩
  let N : Submodule B X := {
    carrier := {x | ∀ b, p b = 0 → b • x = 0}
    zero_mem' := fun b _ ↦ smul_zero b
    add_mem' := fun {x y} h k b hb ↦ by rw [smul_add,h b hb,k b hb,add_zero]
    smul_mem' := fun r x h b hb ↦ by
      rw [← mul_smul]
      exact h _ (by rw [map_mul,hb,zero_mul]) }
  have h₁ := killed p s hs h n hn N (fun b hb x ↦ Subtype.ext (x.2 b hb))
  have h₃ := killed p s hs h n hn (X ⧸ N) (by
    intro b hb x
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    rw [← map_smul, ← LinearMap.mem_ker, N.ker_mkQ]
    intro c hc
    rw [← mul_smul,hz c b hc hb,zero_smul])
  have he : Function.Exact N.subtype N.mkQ := by
    rw [LinearMap.exact_iff,N.ker_mkQ,N.range_subtype]
  let S := ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ he.linearMap_comp_eq_zero
  have hS := ModuleCat.shortComplex_shortExact S he N.subtype_injective N.mkQ_surjective
  exact hS.hasProjectiveDimensionLT_X₂ (n+2) h₁ h₃

end SquareZero

/-! ## Realizing a column addition -/

section Extension
variable {k A : Type} [Field k] [Ring A] [Algebra k A]

def Fibre (e : A) (_ : A →ₐ[k] k) : Submodule A A :=
  LinearMap.range (LinearMap.mulRight A e)

def opChar (v : A →ₐ[k] k) : Aᵐᵒᵖ →+* k where
  toFun a := v a.unop
  map_one' := map_one v
  map_zero' := map_zero v
  map_add' a b := map_add v a.unop b.unop
  map_mul' a b := (map_mul v b.unop a.unop).trans (mul_comm _ _)

end Extension

local instance fibreRight {k A : Type} [Field k] [Ring A] [Algebra k A] (e : A) (v : A →ₐ[k] k) : Module Aᵐᵒᵖ (Fibre e v) :=
  Module.compHom _ (opChar v)

local instance fibreComm {k A : Type} [Field k] [Ring A] [Algebra k A] (e : A) (v : A →ₐ[k] k) : SMulCommClass A Aᵐᵒᵖ (Fibre e v) where
  smul_comm a b x := by
    change a • (v b.unop • x) = v b.unop • (a • x)
    exact smul_comm a _ x

local instance fibreTower {k A : Type} [Field k] [Ring A] [Algebra k A] (e : A) (v : A →ₐ[k] k) : IsScalarTower k Aᵐᵒᵖ (Fibre e v) where
  smul_assoc r a x := by
    change v (r • a.unop) • x = r • (v a.unop • x)
    rw [map_smul, smul_assoc]

section Extension
variable {k A : Type} [Field k] [Ring A] [Algebra k A]
variable (e : A) (v : A →ₐ[k] k)

abbrev Step := TrivSqZeroExt A (Fibre e v)

def proj : Step e v →ₐ[k] A := TrivSqZeroExt.fstHom k A (Fibre e v)
def incl : A →+* Step e v := TrivSqZeroExt.inlHom A (Fibre e v)

lemma stepMul (x y : Step e v) :
    (x*y).snd = x.fst • y.snd + v y.fst • x.snd := rfl

lemma fibreFix (he : IsIdempotentElem e) (x : Fibre e v) : (x : A)*e = x := by
  obtain ⟨x,a,ha⟩ := x
  change a*e = x at ha
  subst x
  change (a*e)*e = a*e
  rw [mul_assoc, he.eq]

lemma fibreZero (hv : v e = 0) (x : Fibre e v) : v x = 0 := by
  obtain ⟨x,a,ha⟩ := x
  change a*e = x at ha
  subst x
  exact (map_mul v a e).trans (by rw [hv,mul_zero])

lemma stepZero (x y : Step e v) (hx : proj e v x = 0) (hy : proj e v y = 0) : x*y = 0 := by
  change x.fst = 0 at hx
  change y.fst = 0 at hy
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul,hx,zero_mul];rfl
  · rw [stepMul,hx,hy,map_zero,zero_smul,zero_smul,add_zero]; rfl

lemma stepFinite [FiniteDimensional k A] : FiniteDimensional k (Step e v) := by
  let u : Step e v →ₗ[k] A × Fibre e v := {
    toFun := fun x ↦ (x.fst,x.snd)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective u fun x y h ↦ TrivSqZeroExt.ext
    (congrArg Prod.fst h) (congrArg Prod.snd h)

end Extension

section Extension
variable {k A : Type} [Field k] [Ring A] [Algebra k A]
variable (e : A) (v : A →ₐ[k] k)

lemma stepKernel (he : IsIdempotentElem e) (hv : v e = 0) :
    SplitKernel (proj e v).toRingHom := by
  let K := RingHom.ker (proj e v).toRingHom
  let u : Fibre e v := ⟨e,1,one_mul e⟩
  let a : Step e v := TrivSqZeroExt.inr u
  let t := (LinearMap.mulRight (Step e v) a).codRestrict K (fun x ↦ by
    change (x*a).fst = 0
    rw [TrivSqZeroExt.fst_mul, show a.fst = 0 from rfl,mul_zero])
  let s : K →ₗ[Step e v] Step e v := {
    toFun := fun x ↦ incl e v x.val.snd
    map_add' := fun x y ↦ map_add (incl e v) (x.val.snd : A) (y.val.snd : A)
    map_smul' := fun b x ↦ by
      have hx : x.val.fst = 0 := x.2
      change incl e v ((b*x.val).snd : A) = b * incl e v x.val.snd
      rw [stepMul,hx,map_zero,zero_smul,add_zero]
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_mul];rfl
      · rw [stepMul,show (incl e v x.val.snd).snd = 0 from rfl,
          show (incl e v x.val.snd).fst = x.val.snd from rfl,
          fibreZero e v hv, zero_smul,smul_zero,add_zero]
        rfl }
  refine ⟨s,t,fun x ↦ Subtype.ext ?_⟩
  change incl e v x.val.snd * a = x.val
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul,show a.fst = 0 from rfl,mul_zero]
    exact x.2.symm
  · rw [stepMul,show a.fst = 0 from rfl,map_zero,zero_smul,add_zero]
    exact Subtype.ext (fibreFix e v he x.val.snd)

lemma stepBound (he : IsIdempotentElem e) (hv : v e = 0) (ha : HasFiniteGlobalDimension A) :
    HasFiniteGlobalDimension (Step e v) :=
  transfer (proj e v).toRingHom (incl e v) (fun _ ↦ rfl) (stepKernel e v he hv)
    (stepZero e v) ha

end Extension

/-! ## The corner spaces -/

section Corners
variable {k A : Type} [Field k] [Ring A] [Algebra k A]

def corner (k : Type) [Field k] [Algebra k A] (x y : A) : Submodule k A :=
  LinearMap.range ((LinearMap.mulLeft k x).comp (LinearMap.mulRight k y))

lemma memCorner {x y a : A} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y) :
    a ∈ corner k x y ↔ x*a = a ∧ a*y = a := by
  constructor
  · rintro ⟨z,rfl⟩
    change x*(x*(z*y)) = x*(z*y) ∧ x*(z*y)*y = x*(z*y)
    exact ⟨by rw [← mul_assoc, hx.eq], by rw [mul_assoc,mul_assoc,hy.eq]⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨a, show x*(a*y)=a by rw [h₂,h₁]⟩

variable {e : A} {v : A →ₐ[k] k}

lemma cornerTest {x y : A} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (z : Step e v) :
    z ∈ corner k (incl e v x) (incl e v y) ↔
    z.fst ∈ corner k x y ∧ x • z.snd = z.snd ∧ v y • z.snd = z.snd := by
  have hx' : IsIdempotentElem (incl e v x) := by
    rw [IsIdempotentElem,← map_mul,hx.eq]
  have hy' : IsIdempotentElem (incl e v y) := by
    rw [IsIdempotentElem,← map_mul,hy.eq]
  rw [memCorner hx' hy',memCorner hx hy]
  have ha (a : A) : (incl e v a).fst = a := rfl
  have hb (a : A) : (incl e v a).snd = 0 := rfl
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₃ := congrArg TrivSqZeroExt.snd h₁
    have h₄ := congrArg TrivSqZeroExt.snd h₂
    rw [stepMul,ha,hb,smul_zero,add_zero] at h₃
    rw [stepMul,ha,hb,smul_zero,zero_add] at h₄
    exact ⟨⟨congrArg TrivSqZeroExt.fst h₁, congrArg TrivSqZeroExt.fst h₂⟩,h₃,h₄⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨TrivSqZeroExt.ext h₁ (by rw [stepMul,ha,hb,smul_zero,add_zero,h₃]),
      TrivSqZeroExt.ext h₂ (by rw [stepMul,ha,hb,smul_zero,zero_add,h₄])⟩

def cornerMap {x y : A} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (e : A) (v : A →ₐ[k] k) :
    corner k (incl e v x) (incl e v y) →ₗ[k] corner k x y where
  toFun z := ⟨z.val.fst,((cornerTest hx hy z.val).mp z.2).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cornerOnto {x y : A} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (e : A) (v : A →ₐ[k] k) : Function.Surjective (cornerMap hx hy e v) := by
  intro z
  have h : incl e v z ∈ corner k (incl e v x) (incl e v y) := by
    rw [cornerTest hx hy]
    exact ⟨z.2,smul_zero x, smul_zero (v y)⟩
  exact ⟨⟨_,h⟩,rfl⟩

end Corners

section Extension
variable {k A : Type} [Field k] [Ring A] [Algebra k A]
variable (e : A) (v : A →ₐ[k] k)

variable {x y : A} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)

lemma killKernel (hv : v y = 0) :
    Subsingleton (LinearMap.ker (cornerMap hx hy e v)) := by
  suffices h : ∀ z : LinearMap.ker (cornerMap hx hy e v), z = 0 from
    ⟨fun a b ↦ (h a).trans (h b).symm⟩
  intro z
  have hm := ((cornerTest hx hy z.val.val).mp z.val.2).2.2
  rw [hv,zero_smul] at hm
  exact Subtype.ext (Subtype.ext (TrivSqZeroExt.ext
    (congrArg Subtype.val (show cornerMap hx hy e v z.val = 0 from z.2)) hm.symm))

def kerToCorner (he : IsIdempotentElem e) :
    LinearMap.ker (cornerMap hx hy e v) →ₗ[k] corner k x e where
  toFun z := ⟨z.val.val.snd, (memCorner hx he).mpr
    ⟨congrArg Subtype.val ((cornerTest hx hy z.val.val).mp z.val.2).2.1,
      fibreFix e v he z.val.val.snd⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma kerEquiv (he : IsIdempotentElem e) (hv : v y = 1) :
    Function.Bijective (kerToCorner e v hx hy he) := by
  have hz (z : LinearMap.ker (cornerMap hx hy e v)) : z.val.val.fst = 0 :=
    congrArg Subtype.val (show cornerMap hx hy e v z.val = 0 from z.2)
  constructor
  · intro a b h
    exact Subtype.ext (Subtype.ext (TrivSqZeroExt.ext ((hz a).trans (hz b).symm)
      (Subtype.ext (congrArg (fun z : corner k x e ↦ (z : A)) h))))
  · intro a
    obtain ⟨h₁,h₂⟩ := (memCorner hx he).mp a.2
    let m : Fibre e v := ⟨a, a, h₂⟩
    let z : Step e v := TrivSqZeroExt.inr m
    have hz' : z ∈ corner k (incl e v x) (incl e v y) := by
      rw [cornerTest hx hy,hv]
      exact ⟨Submodule.zero_mem _,Subtype.ext h₁,one_smul _ _⟩
    exact ⟨⟨⟨z,hz'⟩,rfl⟩,rfl⟩

include hx hy in
open scoped Classical in
lemma rankCorner [FiniteDimensional k A] (he : IsIdempotentElem e)
    (hv : v y = 0 ∨ v y = 1) :
    Module.finrank k (corner k (incl e v x) (incl e v y)) =
      Module.finrank k (corner k x y) + if v y = 1 then Module.finrank k (corner k x e) else 0 := by
  classical
  have := stepFinite e v
  have h := (cornerMap hx hy e v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (cornerOnto hx hy e v),finrank_top] at h
  rw [← h]
  congr 1
  rcases hv with hv|hv
  · have := killKernel e v hx hy hv
    rw [Module.finrank_zero_of_subsingleton]
    simp [hv]
  · rw [if_pos hv]
    exact (LinearEquiv.ofBijective _ (kerEquiv e v hx hy he hv)).finrank_eq

end Extension

/-! ## Complete idempotents and the inductive step -/

section Realizations
variable {k A : Type} [Field k] [Ring A] [Algebra k A]

abbrev Ix := Fin 3
abbrev Gram := Matrix Ix Ix ℤ

def Detect (e : Ix → A) (c : Ix → A →ₐ[k] k) : Prop :=
  CompleteOrthogonalIdempotents e ∧
  (∀ i j, c i (e j) = if i = j then 1 else 0) ∧
    ∀ x, IsIdempotentElem x → (∀ i, c i x = 0) → x = 0

lemma Detect.basic {e : Ix → A} {c : Ix → A →ₐ[k] k} (h : Detect e c) :
    IsBasicPrimitiveFamily e := by
  obtain ⟨ho,hc,hd⟩ := h
  refine ⟨ho,fun i ↦ ⟨?_,?_⟩,?_⟩
  · intro he
    have hz := hc i i
    rw [he,map_zero,if_pos rfl] at hz
    exact zero_ne_one hz
  · intro f hf hr hl
    have hz (j) (hj : j ≠ i) : c j f = 0 := by
      have he := congrArg (c j) hr
      rw [map_mul,hc,if_neg hj,mul_zero] at he
      exact he.symm
    have hi : c i f * (c i f - 1) = 0 := by rw [mul_sub,mul_one,←map_mul,hf.eq,sub_self]
    rcases mul_eq_zero.mp hi with hi|hi
    · exact .inl (hd f hf fun j ↦ by
        by_cases hj : j = i
        · rwa [hj]
        · exact hz j hj)
    · right
      symm
      apply sub_eq_zero.mp
      apply hd
      · rw [IsIdempotentElem,sub_mul,mul_sub,mul_sub,(ho.idem i).eq,hf.eq,hr,hl,
          sub_self,sub_zero]
      · intro j
        rw [map_sub,hc]
        by_cases hj : j = i
        · rw [hj,if_pos rfl,sub_eq_zero.mp hi,sub_self]
        · rw [if_neg hj,hz j hj,sub_self]
  · rintro i j hij ⟨x,y,-,-,hxy,hyx⟩
    have h₁ := congrArg (c i) hxy
    have h₂ := congrArg (c i) hyx
    rw [map_mul,hc,if_pos rfl] at h₁
    rw [map_mul,mul_comm,hc,if_neg hij,h₁] at h₂
    exact one_ne_zero h₂

lemma Detect.step {e : Ix → A} {c : Ix → A →ₐ[k] k} (h : Detect e c)
    (a : A) (v : A →ₐ[k] k) :
    Detect ((incl a v) ∘ e) (fun i ↦ (c i).comp (proj a v)) := by
  refine ⟨CompleteOrthogonalIdempotents.map (incl a v) h.1,h.2.1,?_⟩
  intro x hx hx'
  have ht : proj a v x = 0 := h.2.2 _ (by rw [IsIdempotentElem,←map_mul,hx.eq]) hx'
  exact hx.eq.symm.trans (stepZero a v x x ht ht)

def Realizes (k : Type) [Field k] (C : Gram) : Prop :=
  ∃ (B : Type) (_ : Ring B) (_ : Algebra k B) (_ : FiniteDimensional k B)
    (e : Ix → B) (c : Ix → B →ₐ[k] k),
      HasFiniteGlobalDimension B ∧ Detect e c ∧ cartanMatrix k e = C

def addColumn (C : Gram) (u v : Ix) : Gram :=
  fun i j ↦ C i j + if v = j then C i u else 0

lemma Realizes.add {C : Gram} (h : Realizes k C) (u v : Ix) (huv : v ≠ u) :
    Realizes k (addColumn C u v) := by
  classical
  obtain ⟨B,_,_,_,e,c,hB,he,rfl⟩ := h
  have hd : c v (e u) = 0 := by rw [he.2.1,if_neg huv]
  refine ⟨Step (e u) (c v),inferInstance,inferInstance,stepFinite _ _,_,_,
    stepBound _ _ (he.1.idem u) hd hB,he.step (e u) (c v),?_⟩
  ext i j
  have hv : c v (e j) = 0 ∨ c v (e j) = 1 := by rw [he.2.1]; split <;> simp
  change (Module.finrank k (corner k (incl (e u) (c v) (e i)) (incl (e u) (c v) (e j))) : ℤ)
    = (Module.finrank k (corner k (e i) (e j)) : ℤ) +
      if v = j then (Module.finrank k (corner k (e i) (e u)) : ℤ) else 0
  rw [rankCorner (e u) (c v) (he.1.idem i) (he.1.idem j) (he.1.idem u) hv,he.2.1]
  split <;> simp

end Realizations

/-! ## Starting algebra and the explicit example -/

section Start
variable (k : Type) [Field k]

def point (i : Ix) : Ix → k := Pi.single i 1

lemma pointComplete : CompleteOrthogonalIdempotents (point k) :=
  CompleteOrthogonalIdempotents.single (fun _ ↦ k)

lemma pointDiag (i : Ix) :
    corner k (point k i) (point k i) = Submodule.span k {point k i} := by
  have hi := (pointComplete k).idem i
  apply le_antisymm
  · intro a ha
    have h := ((memCorner hi hi).mp ha).1
    rw [← h]
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a i,?_⟩
    ext j
    by_cases he : j = i <;> simp [point,he]
  · rw [Submodule.span_le,Set.singleton_subset_iff]
    exact (memCorner hi hi).mpr ⟨hi.eq,hi.eq⟩

lemma pointOff (i j : Ix) (h : i ≠ j) : corner k (point k i) (point k j) = ⊥ := by
  have ho := pointComplete k
  apply eq_bot_iff.mpr
  intro a ha
  have h' := (memCorner (ho.idem i) (ho.idem j)).mp ha
  change a = 0
  calc
    a = point k i * (a * point k j) := by rw [h'.2,h'.1]
    _ = 0 := by rw [mul_comm a,← mul_assoc,ho.ortho h,zero_mul]

lemma start : Realizes k 1 := by
  refine ⟨Ix → k,inferInstance,inferInstance,inferInstance,point k,
    Pi.evalAlgHom k (fun _ ↦ k),?_,?_,?_⟩
  · refine ⟨0, fun M ↦ (projective_iff_hasProjectiveDimensionLE_zero M).mp ?_⟩
    have := Module.projective_of_isSemisimpleRing (Ix → k) M
    infer_instance
  · refine ⟨pointComplete k,?_,fun x _ h ↦ funext h⟩
    intro i j
    change point k j i = _
    by_cases hij : i = j <;> simp [point,hij]
  · ext i j
    change (Module.finrank k (corner k (point k i) (point k j)) : ℤ) = (1 : Gram) i j
    rw [Matrix.one_apply]
    by_cases he : i = j
    · subst j
      have hn : point k i ≠ 0 := by
        intro h
        simpa [point] using congrFun h i
      rw [pointDiag,finrank_span_singleton hn]
      simp
    · rw [pointOff k i j he]
      simp [he]

end Start

section Witness
open Matrix

def C : Gram := !![1,2,3; 2,3,4; 3,4,4]

lemma build (k : Type) [Field k] : Realizes k C := by
  have h := start k
  have h1 := h.add 2 0 (by decide)
  have h2 := h1.add 1 2 (by decide)
  have h3 := h2.add 0 1 (by decide)
  have h4 := h3.add 2 0 (by decide)
  have h5 := h4.add 2 0 (by decide)
  have h6 := h5.add 1 2 (by decide)
  have h7 := h6.add 1 2 (by decide)
  have h8 := h7.add 1 2 (by decide)
  have h9 := h8.add 0 1 (by decide)
  have e : addColumn (addColumn (addColumn (addColumn (addColumn (addColumn (addColumn (addColumn (addColumn (1) 2 0) 1 2) 0 1) 2 0) 2 0) 1 2) 1 2) 1 2) 0 1 = C := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  exact e ▸ h9

lemma symmetric : C.IsSymm := by
  change C.transpose = C
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma nonstandard : ¬ ∃ P : Gram, P.transpose * C * P = 1 := by
  rintro ⟨P,h⟩
  have hp : IsUnit P := isUnit_of_mul_isUnit_right
    (show IsUnit (P.transpose * C * P) by rw [h]; exact isUnit_one)
  let _ := hp.invertible
  let x : Ix → ℤ := ![-2,1,0]
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_of_invertible P x
  have h₁ : x ⬝ᵥ (C *ᵥ x) = -1 := by
    norm_num [x,C,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  have h₂ : 0 ≤ v ⬝ᵥ ((P.transpose * C * P) *ᵥ v) := by
    rw [h,Matrix.one_mulVec]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose,hv,h₁] at h₂
  norm_num at h₂

end Witness

end
end ColumnStep

theorem OMA.solution : type_of% @OMA.S_mo_488719.main := by
  obtain ⟨B,r,a,d,e,c,hb,he,hc⟩ := ColumnStep.build ℂ
  refine ⟨ℂ,inferInstance,inferInstance,B,r,a,d,3,e,hb,he.basic,?_,?_⟩
  · rw [hc]
    exact ColumnStep.symmetric
  · rw [hc]
    exact ColumnStep.nonstandard
