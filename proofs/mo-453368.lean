import OMAStatements.S_mo_453368
import Mathlib.Data.ZMod.Basic
open OMA.S_mo_453368
namespace Wiring
noncomputable section
universe u
variable {M : StrictMonCat.{u}}
structure Arr (M : StrictMonCat.{u}) where
  s : M.Obj
  d : M.Obj
  f : M.Hom s d

def p {x y : M.Obj} (f : M.Hom x y) : Arr M := ⟨x,y,f⟩
lemma inj {x y : M.Obj} {f g : M.Hom x y} (h : p f = p g) : f = g := by
  simpa [p] using h
lemma pc {x y z w : M.Obj} (a : x = z) (b : y = w) (f : M.Hom x y) :
    p (castEq a b f) = p f := by cases a; cases b; rfl

instance : Mul (Arr M) := ⟨fun f g => p (M.tensorHom f.f g.f)⟩
open Classical in
instance : Add (Arr M) := ⟨fun f g =>
  if h : f.s = g.d then p (M.comp f.f (castEq rfl h.symm g.f)) else f⟩
def i (x : M.Obj) := p (M.id x)
abbrev t := M.tensorObj
lemma pt {a b c d : M.Obj} (f : M.Hom a b) (g : M.Hom c d) :
    p (M.tensorHom f g) = p f * p g := rfl
lemma pa {a b c : M.Obj} (f : M.Hom b c) (g : M.Hom a b) :
    p (M.comp f g) = p f + p g := by
  classical
  simp [HAdd.hAdd, Add.add, p, castEq]
variable (f g h k : Arr M)
lemma sm : (f*g).s = t f.s g.s := rfl
lemma dm : (f*g).d = t f.d g.d := rfl
lemma sp {x y : M.Obj} (v : M.Hom x y) : (p v).s = x := rfl
lemma dp {x y : M.Obj} (v : M.Hom x y) : (p v).d = y := rfl
lemma sa (e : f.s = g.d) : (f+g).s = g.s := by
  rcases f with ⟨a,b,f⟩; rcases g with ⟨c,d,g⟩
  change a = d at e; subst d; change (p f + p g).s = _; rw [← pa]; rfl
lemma da (e : f.s = g.d) : (f+g).d = f.d := by
  rcases f with ⟨a,b,f⟩; rcases g with ⟨c,d,g⟩
  change a = d at e; subst d; change (p f + p g).d = _; rw [← pa]; rfl
lemma aa (e : f.s = g.d) (l : g.s = h.d) :
    f+g+h = f+(g+h) := by
  rcases f with ⟨a,b,f⟩; rcases g with ⟨c,d,g⟩; rcases h with ⟨x,y,h⟩
  change a = d at e; change c = y at l; subst d; subst y
  exact (by simp only [← pa, M.comp_assoc] : p f + p g + p h = p f + (p g + p h))
lemma ex (e : f.s = h.d) (l : g.s = k.d) :
    f*g+h*k = (f+h)*(g+k) := by
  rcases f with ⟨a,b,f⟩; rcases g with ⟨c,d,g⟩
  rcases h with ⟨x,y,h⟩; rcases k with ⟨z,w,k⟩
  change a = y at e; change c = w at l; subst y; subst w
  exact (by simp only [← pt, ← pa, M.tensorHom_comp] :
    p f * p g + p h * p k = (p f + p h)*(p g + p k))
lemma ai (x : M.Obj) (e : f.s = x) : f+i x = f := by
  subst x; rw [show f = p f.f from rfl]
  unfold i
  simp only [sp, ← pa, M.comp_id]
lemma ia (x : M.Obj) (e : x = f.d) : i x+f = f := by
  subst x; rw [show f = p f.f from rfl]
  unfold i
  simp only [dp, ← pa, M.id_comp]
lemma ii (x y : M.Obj) : i x * i y = i (t x y) :=
  congrArg p (M.tensorHom_id x y)
lemma ma : f*g*h = f*(g*h) :=
  (pc _ _ _).symm.trans (congrArg p (M.tensorHom_assoc f.f g.f h.f))
lemma ml : i M.unit*f = f :=
  (pc _ _ _).symm.trans (congrArg p (M.tensorHom_unit_left f.f))
lemma mr : f*i M.unit = f :=
  (pc _ _ _).symm.trans (congrArg p (M.tensorHom_unit_right f.f))

variable (B : BraidedMonCat.{u}) (x y z : B.toMon.Obj)
def r := p (B.braid x y)
lemma n {a b c d : B.toMon.Obj} (v : B.toMon.Hom a b) (w : B.toMon.Hom c d) :
    r B b d + p v * p w = p w * p v + r B a c := by
  simpa only [r, pa, pt] using congrArg p (B.braid_nat v w)
lemma hx : r B x (t y z) = i y*r B x z + r B x y*i z := by
  simpa only [r,i,pc,pa,pt] using congrArg p (B.hexagon1 x y z)
lemma hy : r B (t x y) z = r B x z*i y + i x*r B y z := by
  simpa only [r,i,pc,pa,pt] using congrArg p (B.hexagon2 x y z)
lemma ux : r B x B.toMon.unit = i x := by
  have H := hx B x B.toMon.unit B.toMon.unit
  simp only [t,B.toMon.tensor_unit_left, ml, mr] at H
  have K := congrArg (p (B.braidInv x B.toMon.unit) + ·) H
  rw [← aa, r, ← pa, B.braid_inv_left] at K
  change i (t x B.toMon.unit) = i _ + _ at K
  simp only [t,B.toMon.tensor_unit_right] at K
  rw [ia] at K
  exact K.symm
  all_goals simp [r,sp,dp,B.toMon.tensor_unit_left,B.toMon.tensor_unit_right]
lemma uy : r B B.toMon.unit x = i x := by
  have H := hy B B.toMon.unit B.toMon.unit x
  simp only [t,B.toMon.tensor_unit_left, mr, ml] at H
  have K := congrArg (p (B.braidInv B.toMon.unit x) + ·) H
  rw [← aa, r, ← pa, B.braid_inv_left] at K
  change i (t B.toMon.unit x) = i _ + _ at K
  simp only [t,B.toMon.tensor_unit_left] at K
  rw [ia] at K
  exact K.symm
  all_goals simp [r,sp,dp,B.toMon.tensor_unit_left,B.toMon.tensor_unit_right]

lemma il (a : M.Obj) (e : f.s = g.d) : i a*(f+g) = i a*f+i a*g := by
  rw [ex _ _ _ _ rfl e, ia (i a) a rfl]
lemma ir (a : M.Obj) (e : f.s = g.d) : (f+g)*i a = f*i a+g*i a := by
  rw [ex _ _ _ _ e rfl, ia (i a) a rfl]
def j (w : B.toMon.Obj) := i x*(r B y z*i w)
lemma natR (v w : Arr B.toMon) :
    r B v.d w.d + v*w = w*v + r B v.s w.s := n B v.f w.f
lemma natJ (a b c d : Arr B.toMon) :
    j B a.d b.d c.d d.d + (a*b)*(c*d) = (a*c)*(b*d) + j B a.s b.s c.s d.s := by
  unfold j
  rw [ma a,ma a,← ma b,← ma c,ex,ex (r B _ _),ia,ia,natR,
    ex a,ex (c*b),ai,ai]
  all_goals simp only [sm,dm,i,r,sp,dp,t,StrictMonCat.tensor_assoc]
lemma cross (v w : Arr M) :
    v*i w.d + i v.s*w = i v.d*w + v*i w.s := by
  rw [ex,ex,ai,ia,ia,ai]
  all_goals rfl
lemma coh :
    j B (t x x) (t y y) x y + j B x y x y*i (t x y) =
    j B x y (t x x) (t y y) + i (t x y)*j B x y x y := by
  unfold j
  rw [hy,hx,ir,il,ir,il,aa,aa]
  have H := cross (i x*r B y x) (r B y x*i y)
  simp only [sm,dm,show (i x).s = x from rfl,show (i y).d = y from rfl,
    show (r B y x).d = t x y from rfl,show (r B y x).s = t y x from rfl,
    show (i x).d = x from rfl,show (i y).s = y from rfl,← ii, ma] at H ⊢
  rw [H.symm]
  all_goals simp only [sm,dm,i,r,sp,dp,t,StrictMonCat.tensor_assoc]

lemma symJ (S : IsSymmetric B) :
    j B x y x y + r B (t x y) (t x y) =
    r B x x*r B y y + j B x y x y := by
  have E : r B y x + r B x y = i (t x y) := by
    simpa only [r,i,t,pa] using congrArg p (S x y)
  unfold j
  rw [hy,hx,hx,ir,il,← aa,← aa,← aa]
  rw [ma (i x) (r B x y),ex (i x),ex (r B y x),E,ia (i x),ia (i y),ii,ii,
    ia (r B x x * i y * i y),ma,ii,← ma (i x),ii,ex,ai,ia]
  all_goals repeat' first | rw [sm] | rw [dm] | rw [sa] | rw [da] |
    solve | simp only [i,r,sp,dp,t,StrictMonCat.tensor_assoc]

variable (A C : AlgObj B.toMon)
def m := p A.mul*p C.mul + j B A.car C.car A.car C.car
lemma prod {a b c d : B.toMon.Obj}
    (v : B.toMon.Hom a A.car) (w : B.toMon.Hom b C.car)
    (q : B.toMon.Hom c A.car) (l : B.toMon.Hom d C.car) :
    m B A C + (p v*p w)*(p q*p l) =
    (p A.mul + p v*p q)*(p C.mul + p w*p l) + j B a b c d := by
  unfold m
  rw [aa, show j B A.car C.car A.car C.car + (p v*p w)*(p q*p l) =
    (p v*p q)*(p w*p l) + j B a b c d from natJ B (p v) (p w) (p q) (p l),
    ← aa,ex]
  all_goals (try unfold j); repeat' first | rw [sm] | rw [dm] | rw [sa] | rw [da] |
    solve | simp only [i,r,sp,dp,t,StrictMonCat.tensor_assoc]
lemma am : p A.mul + p A.mul*i A.car = p A.mul + i A.car*p A.mul := by
  simpa only [pc,pa,pt,i] using congrArg p A.mul_assoc
lemma assocM :
    m B A C + m B A C*i (t A.car C.car) =
    m B A C + i (t A.car C.car)*m B A C := by
  conv => lhs; rhs; lhs; unfold m
  conv => rhs; rhs; rhs; unfold m
  rw [ir,il,← aa,← aa]
  conv => lhs; lhs; rhs; rhs; rw [← ii]; unfold i
  conv => rhs; lhs; rhs; lhs; rw [← ii]; unfold i
  rw [prod,prod]
  change ((p A.mul + p A.mul*i A.car)*(p C.mul + p C.mul*i C.car) + _) + _ =
    ((p A.mul + i A.car*p A.mul)*(p C.mul + i C.car*p C.mul) + _) + _
  rw [am,am,aa _ (j B _ _ _ _),aa _ (j B _ _ _ _) (i _ * _),coh]
  all_goals (try unfold m); (try unfold j); repeat' first | rw [sm] | rw [dm] | rw [sa] | rw [da] |
    solve | simp only [i,r,sp,dp,t,StrictMonCat.tensor_assoc]

lemma pm : p (braidedTensorMul B A C) = m B A C := by
  simp only [braidedTensorMul,middleSwap,pc,pt,pa,m,j,i,r]
lemma pi (a : M.Obj) : p (M.id a) = i a := rfl
lemma lu : p A.mul + p A.eta*i A.car = i A.car := by
  simpa only [pa,pt,pc,i] using congrArg p A.mul_unit_left
lemma ru : p A.mul + i A.car*p A.eta = i A.car := by
  simpa only [pa,pt,pc,i] using congrArg p A.mul_unit_right
lemma uu : p A.mul + p A.eta*p A.eta = p A.eta := by
  have H := lu B A
  have K := congrArg (· + (i B.toMon.unit*p A.eta)) H
  rw [aa,ex,ai,ia,ml,ia] at K
  exact K
  all_goals simp only [sm,dm,i,sp,dp,t,StrictMonCat.tensor_unit_left]
lemma ac : p A.mul + i A.car*i A.car = p A.mul := by
  rw [ii,ai]; rfl

def alg : AlgObj B.toMon where
  car := t A.car C.car
  mul := braidedTensorMul B A C
  eta := braidedTensorEta B A C
  mul_assoc := by
    apply inj
    simp only [pa,pt,pc,pm]
    exact assocM B A C
  mul_unit_left := by
    apply inj
    simp only [braidedTensorEta,pc,pa,pt,pm,pi]
    rw [← ii]
    unfold i
    rw [prod,pi,pi,lu,lu]
    unfold j
    rw [uy,ii,ii,ai]
    simp only [i,sp,t,StrictMonCat.tensor_unit_left]
  mul_unit_right := by
    apply inj
    simp only [braidedTensorEta,pc,pa,pt,pm,pi]
    rw [← ii]
    unfold i
    rw [prod,pi,pi,ru,ru]
    unfold j
    rw [ux,ii,ii,ii,ai]
    simp only [i,sp,t,StrictMonCat.tensor_unit_right]

def left : AlgHom A (alg B A C) where
  hom := braidedInl B A C
  map_mul := by
    apply inj
    simp only [alg,braidedInl,pc,pa,pt,pm]
    rw [prod,pi,ac,uu]
    unfold j
    rw [uy,ii,ii,ai]
    have K := ex (i A.car) (p C.eta) (p A.mul) (i B.toMon.unit) rfl rfl
    rw [mr,ia,ai] at K <;> try rfl
    exact K
    simp only [sm,sp,t,StrictMonCat.tensor_unit_right]
  map_eta := by
    apply inj
    simp only [alg,braidedInl,braidedTensorEta,pc,pa,pt,pi]
    have K := ex (i A.car) (p C.eta) (p A.eta) (i B.toMon.unit) rfl rfl
    rw [mr,ia,ai] at K <;> try rfl
    exact K
def right : AlgHom C (alg B A C) where
  hom := braidedInr B A C
  map_mul := by
    apply inj
    simp only [alg,braidedInr,pc,pa,pt,pm]
    rw [prod,pi,uu,ac]
    unfold j
    rw [ux,ii,ii,ai]
    have K := ex (p A.eta) (i C.car) (i B.toMon.unit) (p C.mul) rfl rfl
    rw [ml,ai,ia] at K <;> try rfl
    exact K
    simp only [sm,sp,t,StrictMonCat.tensor_unit_left]
  map_eta := by
    apply inj
    simp only [alg,braidedInr,braidedTensorEta,pc,pa,pt,pi]
    have K := ex (p A.eta) (i C.car) (i B.toMon.unit) (p C.eta) rfl rfl
    rw [ml,ai,ia] at K <;> try rfl
    exact K

lemma symAlg (S : IsSymmetric B) (U : IsBraidedComm A) (V : IsBraidedComm C) :
    IsBraidedComm (alg B A C) := by
  apply inj
  change p (B.toMon.comp (braidedTensorMul B A C) (B.braid (t A.car C.car) (t A.car C.car))) = p (braidedTensorMul B A C)
  rw [pa,pm]
  change m B A C + r B _ _ = m B A C
  have P : p A.mul + r B A.car A.car = p A.mul := by rw [r,← pa,U]
  have Q : p C.mul + r B C.car C.car = p C.mul := by rw [r,← pa,V]
  unfold m
  rw [aa,symJ B _ _ S,← aa,ex,P,Q]
  all_goals (try unfold j); simp only [sm,dm,i,r,sp,dp,t,StrictMonCat.tensor_assoc]
lemma yb :
    r B y z*i x + (i y*r B x z + r B x y*i z) =
    i z*r B x y + (r B x z*i y + i x*r B y z) := by
  have H := n B (B.toMon.id x) (B.braid y z)
  rw [hx,hx,aa] at H
  exact H.symm
  all_goals simp only [sm,dm,i,r,sp,dp,t,StrictMonCat.tensor_assoc]

lemma inclusions :
    B.toMon.comp (alg B A C).mul (B.toMon.tensorHom (right B A C).hom (left B A C).hom) =
    B.toMon.comp (B.toMon.comp (alg B A C).mul
      (B.toMon.tensorHom (left B A C).hom (right B A C).hom)) (B.braid C.car A.car) := by
  apply inj
  simp only [left,right,alg,braidedInl,braidedInr,pc,pa,pt,pm]
  rw [prod,prod,pi,pi,lu,ru,lu,ru]
  unfold j
  rw [ml,mr,ux,ii,ii,ii,ai,ia,ia]
  all_goals simp only [i,r,sp,dp,t,StrictMonCat.tensor_unit_left]
end

abbrev F := ZMod 4
abbrev H (a b : F) := { _v : F // a = b }
lemma valCast {a b c d : F} (e : a = c) (l : b = d) (v : H a b) :
    (castEq (P := H) e l v).val = v.val := by cases e; cases l; rfl

abbrev base : StrictMonCat where
  Obj := F
  Hom := H
  id _ := ⟨0,rfl⟩
  comp f g := ⟨f.val + g.val,g.property.trans f.property⟩
  id_comp _ := Subtype.ext (zero_add _)
  comp_id _ := Subtype.ext (add_zero _)
  comp_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  unit := 0
  tensorObj := (· + ·)
  tensor_unit_left := zero_add
  tensor_unit_right := add_zero
  tensor_assoc := add_assoc
  tensorHom f g := ⟨f.val + g.val,congrArg₂ (· + ·) f.property g.property⟩
  tensorHom_id _ _ := Subtype.ext (zero_add _)
  tensorHom_comp _ _ _ _ := Subtype.ext (add_add_add_comm _ _ _ _)
  tensorHom_unit_left _ := Subtype.ext ((valCast _ _ _).trans (zero_add _))
  tensorHom_unit_right _ := Subtype.ext ((valCast _ _ _).trans (add_zero _))
  tensorHom_assoc _ _ _ := Subtype.ext ((valCast _ _ _).trans (add_assoc _ _ _))

abbrev model (k : F) : BraidedMonCat where
  toMon := base
  braid x y := ⟨k*x*y,add_comm x y⟩
  braidInv x y := ⟨-(k*x*y),add_comm y x⟩
  braid_inv_left _ _ := Subtype.ext (neg_add_cancel _)
  braid_inv_right _ _ := Subtype.ext (add_neg_cancel _)
  braid_nat := by
    intro x x' y y' f g
    apply Subtype.ext
    have e : x = x' := f.property
    have l : y = y' := g.property
    subst x'; subst y'
    change k*x*y + (f.val + g.val) = g.val + f.val + k*x*y
    ac_rfl
  hexagon1 := by
    intro x y z
    apply Subtype.ext
    rw [valCast]
    simp only [base,valCast,add_zero,mul_add,add_comm]
  hexagon2 := by
    intro x y z
    apply Subtype.ext
    rw [valCast]
    simp only [base,valCast,zero_add,add_zero,mul_add,add_mul]

lemma sym2 : IsSymmetric (model 2) := by
  intro x y
  apply Subtype.ext
  change (2:F)*y*x + 2*x*y = 0
  rw [mul_assoc,mul_assoc,mul_comm y,← add_mul,show (2:F)+2 = 0 by decide,zero_mul]
end Wiring

open Wiring

theorem OMA.solution : type_of% @OMA.S_mo_453368.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro B x
    constructor
    · apply inj
      rw [pc]
      exact ux B x
    · apply inj
      rw [pc]
      exact uy B x
  · intro B x y z
    apply inj
    simp only [pa,pt,pc]
    exact yb B x y z
  · intro B A C
    exact ⟨alg B A C,rfl,⟨left B A C,right B A C,HEq.rfl,HEq.rfl,inclusions B A C⟩,
      HEq.rfl,HEq.rfl,symAlg B A C⟩
  · refine ⟨model 1,1,?_,?_⟩
    · intro S
      have h := congrArg Subtype.val (S 1 1)
      exact (by decide : (1:F)*1*1 + 1*1*1 ≠ 0) h
    · exact ⟨fun h => (by decide : (1:F)*1*1 + 1*1*1 ≠ 0) (congrArg Subtype.val h),
        Subtype.ext rfl⟩
  · exact ⟨model 2,1,sym2,fun h => (by decide : (2:F)*1*1 ≠ 0) (congrArg Subtype.val h)⟩
