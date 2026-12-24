import OMAStatements.S_arxiv_2402_10829

namespace RamifiedStudy
noncomputable section
namespace ExampleBase

abbrev G := Multiplicative (ZMod 2 × ZMod 2)
abbrev Pol := MvPolynomial G (ZMod 2)
abbrev F := FractionRing Pol
def gA : G := Multiplicative.ofAdd (1,0)
def gB : G := Multiplicative.ofAdd (0,1)
theorem gAsq : gA*gA = 1 := by decide
theorem gBsq : gB*gB = 1 := by decide
theorem gs : ∀ g : G, g = 1 ∨ g = gA ∨ g = gB ∨ g = gA*gB := by decide

def renameGroup : G →* (Pol ≃+* Pol) where
  toFun g := (MvPolynomial.renameEquiv (ZMod 2) (Equiv.mulLeft g)).toRingEquiv
  map_one' := by
    ext1 p
    change MvPolynomial.rename (fun x : G => 1*x) p = p
    rw [show (fun x : G => 1*x) = id by funext j; exact one_mul j]
    exact MvPolynomial.rename_id_apply p
  map_mul' g h := by
    ext1 p
    change MvPolynomial.rename (fun x : G => g*h*x) p =
      MvPolynomial.rename (fun x : G => g*x) (MvPolynomial.rename (fun x : G => h*x) p)
    rw [MvPolynomial.rename_rename]
    simp [Function.comp_def, mul_assoc]

instance polyAction : MulSemiringAction G Pol := MulSemiringAction.compHom Pol renameGroup

theorem poly_x (g j : G) : g • (MvPolynomial.X j : Pol) = MvPolynomial.X (g*j) := by
  change MvPolynomial.rename _ (MvPolynomial.X j) = _
  rw [MvPolynomial.rename_X]
  rfl

instance polyFaithful : FaithfulSMul G Pol where
  eq_of_smul_eq_smul h := by
    have e := h (MvPolynomial.X (1:G))
    simpa [poly_x, MvPolynomial.X_inj] using e

instance fieldAction : MulSemiringAction G F := IsFractionRing.mulSemiringAction G Pol F
instance fieldCompat : SMulDistribClass G Pol F := IsFractionRing.smulDistribClass G Pol F
instance fieldFaithful : FaithfulSMul G F := IsFractionRing.faithfulSMul G Pol F

abbrev k := FixedPoints.subfield G F

theorem base_rank : Module.finrank k F = 4 := by
  rw [FixedPoints.finrank_eq_card]
  rfl

def sig : F ≃+* F := MulSemiringAction.toRingEquiv G F gA
def tau : F ≃+* F := MulSemiringAction.toRingEquiv G F gB

theorem sig_sq (x : F) : sig (sig x) = x := by
  change gA • (gA • x) = x
  rw [← mul_smul, gAsq, one_smul]
theorem tau_sq (x : F) : tau (tau x) = x := by
  change gB • (gB • x) = x
  rw [← mul_smul, gBsq, one_smul]
theorem commute (x : F) : tau (sig x) = sig (tau x) := by
  change gB • (gA • x) = gA • (gB • x)
  rw [← mul_smul, ← mul_smul, mul_comm gB]

theorem sig_base (a : k) : sig (algebraMap k F a) = algebraMap k F a := a.property gA
theorem tau_base (a : k) : tau (algebraMap k F a) = algebraMap k F a := a.property gB

theorem both_fixed {a : F} (h : sig a = a) (j : tau a = a) :
    ∃ b : k, algebraMap k F b = a := by
  refine ⟨⟨a, ?_⟩, rfl⟩
  intro g
  rcases gs g with rfl | rfl | rfl | rfl
  · exact one_smul G a
  · exact h
  · exact j
  · rw [mul_smul, show gB • a = a from j]
    exact h

def var (g : G) : F := algebraMap Pol F (MvPolynomial.X g)
theorem smul_var (g j : G) : g • var j = var (g*j) := by
  unfold var
  rw [← algebraMap.coe_smul', poly_x]

theorem sig_moves : sig (var 1) ≠ var 1 := by
  change gA • var 1 ≠ var 1
  rw [smul_var, mul_one]
  intro he
  have h := IsFractionRing.injective Pol F he
  exact (show gA ≠ 1 by decide) (MvPolynomial.X_injective h)

def mark : F := var 1 + var gA

theorem sig_mark : sig mark = mark := by
  change gA • (var 1 + var gA) = _
  simp [smul_add, smul_var, gAsq, mark, add_comm]

theorem tau_moves : tau mark ≠ mark := by
  change gB • (var 1 + var gA) ≠ var 1 + var gA
  rw [smul_add, smul_var, smul_var, mul_one]
  intro he
  unfold var at he
  rw [← map_add, ← map_add] at he
  have hp := IsFractionRing.injective Pol F he
  let w (g : G) : ZMod 2 := if g = 1 then 1 else 0
  have e := congrArg (MvPolynomial.eval w) hp
  simp [w, show gB ≠ 1 by decide, show gB*gA ≠ 1 by decide, show gA ≠ 1 by decide] at e

end ExampleBase

structure TwistData (A : Type*) [Ring A] where
  act : A ≃+* A
  twice : ∀ a, act (act a) = a
  t : A
  fixed : act t = t
  central : ∀ a, a * t = t * a

namespace TwistData

variable {A : Type*} [Ring A] (P : TwistData A)

def alg : Subring (Matrix (Fin 2) (Fin 2) A) where
  carrier := {M | M 1 0 = P.t * P.act (M 0 1) ∧ M 1 1 = P.act (M 0 0)}
  zero_mem' := by simp
  one_mem' := by simp [Matrix.one_apply]
  add_mem' := by
    intro M N h k
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨k₁, k₂⟩ := k
    change M 1 0 + N 1 0 = _ ∧ M 1 1 + N 1 1 = _
    simp [Matrix.add_apply, h₁, k₁, h₂, k₂, mul_add]
  neg_mem' := by
    intro M h
    obtain ⟨h₁,h₂⟩ := h
    change -M 1 0 = _ ∧ -M 1 1 = _
    simp [Matrix.neg_apply, h₁, h₂]
  mul_mem' := by
    intro M N h k
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨k₁, k₂⟩ := k
    change (M * N) 1 0 = _ ∧ (M * N) 1 1 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂, k₁, k₂, map_add, map_mul,
      P.twice, P.fixed, mul_add, ← mul_assoc, ← P.central]
    constructor <;> noncomm_ring <;> simp [P.central (N 0 0), P.central (N 0 1), add_comm]

abbrev RingOf := P.alg

def pack (a b : A) : P.RingOf := ⟨!![a, b; P.t * P.act b, P.act a], by constructor <;> rfl⟩

def re (x : P.RingOf) : A := x.val 0 0
def im (x : P.RingOf) : A := x.val 0 1

@[simp] theorem re_pack (a b : A) : P.re (P.pack a b) = a := rfl
@[simp] theorem im_pack (a b : A) : P.im (P.pack a b) = b := rfl

theorem eq_of_coord {x y : P.RingOf} (h : P.re x = P.re y) (k : P.im x = P.im y) : x = y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h
  · exact k
  · exact x.property.1.trans ((congrArg (fun a => P.t * P.act a) k).trans y.property.1.symm)
  · exact x.property.2.trans ((congrArg P.act h).trans y.property.2.symm)

@[simp] theorem re_zero : P.re 0 = 0 := rfl
@[simp] theorem im_zero : P.im 0 = 0 := rfl
@[simp] theorem re_one : P.re 1 = 1 := by simp [re, Matrix.one_apply]
@[simp] theorem im_one : P.im 1 = 0 := by simp [im, Matrix.one_apply]
@[simp] theorem re_add (x y : P.RingOf) : P.re (x + y) = P.re x + P.re y := rfl
@[simp] theorem im_add (x y : P.RingOf) : P.im (x + y) = P.im x + P.im y := rfl
@[simp] theorem re_neg (x : P.RingOf) : P.re (-x) = -P.re x := rfl
@[simp] theorem im_neg (x : P.RingOf) : P.im (-x) = -P.im x := rfl

theorem re_mul (x y : P.RingOf) :
    P.re (x*y) = P.re x * P.re y + P.im x * (P.t * P.act (P.im y)) := by
  change (x.val * y.val) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, y.property.1]
  rfl

theorem im_mul (x y : P.RingOf) :
    P.im (x*y) = P.re x * P.im y + P.im x * P.act (P.re y) := by
  change (x.val * y.val) 0 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, y.property.2]
  rfl

def const : A →+* P.RingOf where
  toFun a := P.pack a 0
  map_zero' := P.eq_of_coord (by simp) (by simp)
  map_one' := P.eq_of_coord (by simp) (by simp)
  map_add' a b := P.eq_of_coord (by simp) (by simp)
  map_mul' a b := P.eq_of_coord (by simp [P.re_mul]) (by simp [P.im_mul])

@[simp] theorem re_const (a : A) : P.re (P.const a) = a := rfl
@[simp] theorem im_const (a : A) : P.im (P.const a) = 0 := rfl

def variableElt : P.RingOf := P.pack 0 1

theorem variable_sq : P.variableElt * P.variableElt = P.const P.t := by
  apply P.eq_of_coord <;> simp [P.re_mul, P.im_mul, variableElt]

def mapTo {B : Type*} [Ring B] (Q : TwistData B) (f : A →+* B)
    (h : ∀ a, f (P.act a) = Q.act (f a)) (k : f P.t = Q.t) : P.RingOf →+* Q.RingOf where
  toFun x := Q.pack (f (P.re x)) (f (P.im x))
  map_zero' := Q.eq_of_coord (by simp) (by simp)
  map_one' := Q.eq_of_coord (by simp) (by simp)
  map_add' x y := Q.eq_of_coord (by simp) (by simp)
  map_mul' x y := Q.eq_of_coord (by simp [P.re_mul, Q.re_mul, h, k]) (by simp [P.im_mul, Q.im_mul, h])

section Scalars

variable {k : Type*} [CommRing k] [Algebra k A] (h : ∀ a : k, P.act (algebraMap k A a) = algebraMap k A a)

abbrev spaceAlgebra : Algebra k P.RingOf :=
  ((P.const).comp (algebraMap k A)).toAlgebra' fun a x => by
    apply P.eq_of_coord <;> simp [P.re_mul, P.im_mul, h, Algebra.commutes]

def coordEquiv : letI := P.spaceAlgebra h; P.RingOf ≃ₗ[k] A × A := by
  letI := P.spaceAlgebra h
  exact
    { toFun := fun x => (P.re x, P.im x)
      invFun := fun p => P.pack p.1 p.2
      left_inv := fun x => P.eq_of_coord rfl rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        change (_, _) = (_, _)
        have hm : a • x = P.const (algebraMap k A a) * x := rfl
        rw [hm]
        apply Prod.ext <;> simp [P.re_mul, P.im_mul, Algebra.smul_def] }

end Scalars

end TwistData

structure IntOrder (A : Type*) [Ring A] where
  v : A → WithTop ℤ
  top_iff : ∀ x, v x = ⊤ ↔ x = 0
  one : v 1 = 0
  add : ∀ x y, min (v x) (v y) ≤ v (x+y)
  neg : ∀ x, v (-x) = v x
  mul : ∀ x y, v (x*y) = v x + v y

namespace IntOrder

variable {A : Type*} [Ring A] (V : IntOrder A)

theorem exact_add_left {x y : A} (h : V.v x < V.v y) : V.v (x+y) = V.v x := by
  apply le_antisymm
  · by_contra! hn
    have hk := V.add (x+y) (-y)
    rw [V.neg, add_neg_cancel_right] at hk
    exact (lt_min hn h).not_ge hk
  · exact (min_eq_left h.le) ▸ V.add x y

theorem exact_add_right {x y : A} (h : V.v y < V.v x) : V.v (x+y) = V.v y := by
  rw [add_comm]
  exact V.exact_add_left h

theorem sum_ge {r : ℤ} {x y : A} (h : (r : WithTop ℤ) ≤ V.v x)
    (k : (r : WithTop ℤ) ≤ V.v y) : (r : WithTop ℤ) ≤ V.v (x+y) :=
  (le_min h k).trans (V.add x y)

theorem sum_eq_left {r : ℤ} {x y : A} (h : V.v x = (r : WithTop ℤ))
    (k : ((r+1 : ℤ) : WithTop ℤ) ≤ V.v y) : V.v (x+y) = (r : WithTop ℤ) := by
  rw [V.exact_add_left, h]
  rw [h]
  exact (WithTop.coe_lt_coe.mpr (show r < r+1 by omega)).trans_le k

theorem sum_eq_right {r : ℤ} {x y : A} (h : ((r+1 : ℤ) : WithTop ℤ) ≤ V.v x)
    (k : V.v y = (r : WithTop ℤ)) : V.v (x+y) = (r : WithTop ℤ) := by
  rw [add_comm]
  exact V.sum_eq_left k h

theorem prod_ge {r s : ℤ} {x y : A} (h : (r : WithTop ℤ) ≤ V.v x)
    (k : (s : WithTop ℤ) ≤ V.v y) : ((r+s : ℤ) : WithTop ℤ) ≤ V.v (x*y) := by
  rw [V.mul, WithTop.coe_add]
  exact add_le_add h k

theorem prod_eq {r s : ℤ} {x y : A} (h : V.v x = (r : WithTop ℤ))
    (k : V.v y = (s : WithTop ℤ)) : V.v (x*y) = ((r+s : ℤ) : WithTop ℤ) := by
  rw [V.mul, h, k, WithTop.coe_add]

end IntOrder

namespace TwistData

variable {A : Type*} [Ring A] (P : TwistData A) (V : IntOrder A)

def value (x : P.RingOf) : WithTop ℤ :=
  min (V.v (P.re x) + V.v (P.re x)) (V.v (P.im x) + V.v (P.im x) + 1)

def evenGrade (r : ℤ) (x : P.RingOf) : Prop :=
  V.v (P.re x) = (r : WithTop ℤ) ∧ (r : WithTop ℤ) ≤ V.v (P.im x)

def oddGrade (r : ℤ) (x : P.RingOf) : Prop :=
  ((r+1 : ℤ) : WithTop ℤ) ≤ V.v (P.re x) ∧ V.v (P.im x) = (r : WithTop ℤ)

theorem value_even {r : ℤ} {x : P.RingOf} (h : P.evenGrade V r x) :
    P.value V x = ((r+r : ℤ) : WithTop ℤ) := by
  unfold value
  rw [h.1, WithTop.coe_add, min_eq_left]
  exact (add_le_add h.2 h.2).trans (le_add_of_nonneg_right (show 0 ≤ (1 : WithTop ℤ) by norm_num))

theorem value_odd {r : ℤ} {x : P.RingOf} (h : P.oddGrade V r x) :
    P.value V x = ((r+r+1 : ℤ) : WithTop ℤ) := by
  unfold value
  rw [h.2, WithTop.coe_add, WithTop.coe_add, WithTop.coe_one, min_eq_right]
  calc (r : WithTop ℤ) + r + 1 ≤ ((r+1 : ℤ) : WithTop ℤ) + ((r+1 : ℤ) : WithTop ℤ) := by
          exact_mod_cast (show r+r+1 ≤ (r+1)+(r+1) by omega)
       _ ≤ _ := add_le_add h.1 h.1

theorem decompose_grade {x : P.RingOf} (hx : x ≠ 0) :
    (∃ r, P.evenGrade V r x) ∨ (∃ r, P.oddGrade V r x) := by
  by_cases h : V.v (P.re x) ≤ V.v (P.im x)
  · left
    have hn : V.v (P.re x) ≠ ⊤ := by
      intro e
      have f : V.v (P.im x) = ⊤ := top_le_iff.mp (e ▸ h)
      exact hx (P.eq_of_coord (by simpa using (V.top_iff _).mp e) (by simpa using (V.top_iff _).mp f))
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hn
    exact ⟨r, hr.symm, hr ▸ h⟩
  · right
    have lt := lt_of_not_ge h
    have hn : V.v (P.im x) ≠ ⊤ := ne_top_of_lt lt
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hn
    refine ⟨r, ?_, hr.symm⟩
    cases hv : V.v (P.re x) with
    | top => simp
    | coe s =>
      rw [← hr, hv, WithTop.coe_lt_coe] at lt
      exact WithTop.coe_le_coe.mpr (by omega)

variable (actv : ∀ a, V.v (P.act a) = V.v a) (tv : V.v P.t = 1)
include actv tv

private theorem inner_ge {r : ℤ} {a : A} (h : (r : WithTop ℤ) ≤ V.v a) :
    ((1+r : ℤ) : WithTop ℤ) ≤ V.v (P.t * P.act a) :=
  V.prod_ge (by simpa using tv.ge) (by simpa [actv] using h)

private theorem inner_eq {r : ℤ} {a : A} (h : V.v a = (r : WithTop ℤ)) :
    V.v (P.t * P.act a) = ((1+r : ℤ) : WithTop ℤ) :=
  V.prod_eq (by simpa using tv) (by simpa [actv] using h)

theorem mul_even_even {r s : ℤ} {x y : P.RingOf} (h : P.evenGrade V r x) (k : P.evenGrade V s y) :
    P.evenGrade V (r+s) (x*y) := by
  constructor
  · rw [P.re_mul]
    apply V.sum_eq_left (V.prod_eq h.1 k.1)
    convert V.prod_ge h.2 (P.inner_ge V actv tv k.2) using 2 <;> ring
  · rw [P.im_mul]
    apply V.sum_ge (V.prod_ge h.1.ge k.2)
    exact V.prod_ge h.2 (by rw [actv, k.1])

theorem mul_even_odd {r s : ℤ} {x y : P.RingOf} (h : P.evenGrade V r x) (k : P.oddGrade V s y) :
    P.oddGrade V (r+s) (x*y) := by
  constructor
  · rw [P.re_mul]
    apply V.sum_ge
    · convert V.prod_ge h.1.ge k.1 using 2 <;> ring
    · convert V.prod_ge h.2 (P.inner_ge V actv tv k.2.ge) using 2 <;> ring
  · rw [P.im_mul]
    apply V.sum_eq_left (V.prod_eq h.1 k.2)
    convert V.prod_ge h.2 (show ((s+1 : ℤ) : WithTop ℤ) ≤ V.v (P.act (P.re y)) by simpa [actv] using k.1) using 2 <;> ring

theorem mul_odd_even {r s : ℤ} {x y : P.RingOf} (h : P.oddGrade V r x) (k : P.evenGrade V s y) :
    P.oddGrade V (r+s) (x*y) := by
  constructor
  · rw [P.re_mul]
    apply V.sum_ge
    · convert V.prod_ge h.1 k.1.ge using 2 <;> ring
    · convert V.prod_ge h.2.ge (P.inner_ge V actv tv k.2) using 2 <;> ring
  · rw [P.im_mul]
    apply V.sum_eq_right
    · convert V.prod_ge h.1 k.2 using 2 <;> ring
    · exact V.prod_eq h.2 (by rw [actv, k.1])

theorem mul_odd_odd {r s : ℤ} {x y : P.RingOf} (h : P.oddGrade V r x) (k : P.oddGrade V s y) :
    P.evenGrade V (r+s+1) (x*y) := by
  constructor
  · rw [P.re_mul]
    apply V.sum_eq_right
    · convert V.prod_ge h.1 k.1 using 2 <;> ring
    · convert V.prod_eq h.2 (P.inner_eq V actv tv k.2) using 2 <;> ring
  · rw [P.im_mul]
    apply V.sum_ge
    · convert V.prod_ge h.1 k.2.ge using 2 <;> ring
    · convert V.prod_ge h.2.ge (show ((s+1 : ℤ) : WithTop ℤ) ≤ V.v (P.act (P.re y)) by simpa [actv] using k.1) using 2 <;> ring

end TwistData

namespace TwistData
variable {A : Type*} [Ring A] (P : TwistData A) (V : IntOrder A)

@[simp] theorem value_zero : P.value V 0 = ⊤ := by
  simp [value, (V.top_iff 0).mpr rfl]

theorem value_top_iff (x : P.RingOf) : P.value V x = ⊤ ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    rcases P.decompose_grade V hx with ⟨r, g⟩ | ⟨r, g⟩
    · rw [P.value_even V g] at h
      exact WithTop.coe_ne_top h
    · rw [P.value_odd V g] at h
      exact WithTop.coe_ne_top h
  · rintro rfl
    exact P.value_zero V

theorem value_add_ge (x y : P.RingOf) : min (P.value V x) (P.value V y) ≤ P.value V (x+y) := by
  let a := V.v (P.re x)
  let b := V.v (P.re y)
  let c := V.v (P.im x)
  let d := V.v (P.im y)
  have ha : min a b ≤ V.v (P.re (x+y)) := V.add _ _
  have hc : min c d ≤ V.v (P.im (x+y)) := V.add _ _
  apply le_min
  · by_cases h : a ≤ b
    · rw [min_eq_left h] at ha
      exact (min_le_left _ _).trans ((min_le_left _ _).trans (add_le_add ha ha))
    · rw [min_eq_right (le_of_not_ge h)] at ha
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (add_le_add ha ha))
  · by_cases h : c ≤ d
    · rw [min_eq_left h] at hc
      exact (min_le_left _ _).trans ((min_le_right _ _).trans (add_le_add (add_le_add hc hc) le_rfl))
    · rw [min_eq_right (le_of_not_ge h)] at hc
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (add_le_add (add_le_add hc hc) le_rfl))

variable (ha : ∀ a, V.v (P.act a) = V.v a) (ht : V.v P.t = 1)
include ha ht

theorem value_mul (x y : P.RingOf) : P.value V (x*y) = P.value V x + P.value V y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rcases P.decompose_grade V hx with ⟨r, h⟩ | ⟨r, h⟩ <;>
    rcases P.decompose_grade V hy with ⟨s, k⟩ | ⟨s, k⟩
  · rw [P.value_even V (P.mul_even_even V ha ht h k), P.value_even V h, P.value_even V k]
    exact_mod_cast (show (r+s)+(r+s) = (r+r)+(s+s) by ring)
  · rw [P.value_odd V (P.mul_even_odd V ha ht h k), P.value_even V h, P.value_odd V k]
    exact_mod_cast (show (r+s)+(r+s)+1 = (r+r)+(s+s+1) by ring)
  · rw [P.value_odd V (P.mul_odd_even V ha ht h k), P.value_odd V h, P.value_even V k]
    exact_mod_cast (show (r+s)+(r+s)+1 = (r+r+1)+(s+s) by ring)
  · rw [P.value_even V (P.mul_odd_odd V ha ht h k), P.value_odd V h, P.value_odd V k]
    exact_mod_cast (show (r+s+1)+(r+s+1) = (r+r+1)+(s+s+1) by ring)

def extendOrder : IntOrder P.RingOf where
  v := P.value V
  top_iff := P.value_top_iff V
  one := by simp [value, V.one, (V.top_iff 0).mpr rfl]
  add := P.value_add_ge V
  neg x := by simp [value, V.neg]
  mul := P.value_mul V ha ht

end TwistData

namespace IntOrder
variable {A : Type*} [Ring A] (V : IntOrder A)
include V

theorem hasNoZeroDivisors : NoZeroDivisors A where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y h
    have hv : V.v x + V.v y = ⊤ := (V.mul x y).symm.trans ((V.top_iff _).mpr h)
    rcases WithTop.add_eq_top.mp hv with h | h
    · exact Or.inl ((V.top_iff _).mp h)
    · exact Or.inr ((V.top_iff _).mp h)

end IntOrder

abbrev LS (A : Type*) [Zero A] := HahnSeries ℤ A

def sHom {A B : Type*} [Ring A] [Ring B] (f : A →+* B) : LS A →+* LS B where
  toFun x := x.map f
  map_zero' := by ext; simp
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' x y := by ext; simp
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom

@[simp] theorem sHom_coeff {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (x : LS A) (n : ℤ) :
    (sHom f x).coeff n = f (x.coeff n) := rfl

def sEquiv {A B : Type*} [Ring A] [Ring B] (f : A ≃+* B) : LS A ≃+* LS B where
  __ := sHom f.toRingHom
  invFun := sHom f.symm.toRingHom
  left_inv := fun x => by ext; simp
  right_inv := fun x => by ext; simp

@[simp] theorem sEquiv_coeff {A B : Type*} [Ring A] [Ring B] (f : A ≃+* B) (x : LS A) (n : ℤ) :
    (sEquiv f x).coeff n = f (x.coeff n) := rfl

theorem series_comm {A : Type*} [Ring A] {x y : LS A} (h : ∀ i j, x.coeff i * y.coeff j = y.coeff j * x.coeff i) :
    x*y = y*x := by
  classical
  ext n
  simp only [HahnSeries.coeff_mul]
  exact Finset.sum_equiv (Equiv.prodComm _ _) (fun _ => Finset.swap_mem_antidiagonal.symm)
    (fun a _ => h a.1 a.2)

abbrev seriesAlg {k A : Type*} [CommRing k] [Ring A] [Algebra k A] : Algebra (LS k) (LS A) :=
  (sHom (algebraMap k A)).toAlgebra' fun r x => series_comm fun i j => Algebra.commutes _ _

def uSeries (A : Type*) [Ring A] : LS A := HahnSeries.single 1 1

theorem uSeries_coeff (A : Type*) [Ring A] (n : ℤ) :
    (uSeries A).coeff n = if n = 1 then 1 else 0 := by simp [uSeries, HahnSeries.coeff_single]

theorem uSeries_central {A : Type*} [Ring A] (s : LS A) : s * uSeries A = uSeries A * s := by
  apply series_comm
  intro i j
  rw [uSeries_coeff]
  split <;> simp

def seriesTwist {A : Type*} [Ring A] (f : A ≃+* A) (hh : ∀ a, f (f a) = a) : TwistData (LS A) where
  act := sEquiv f
  twice s := by ext; simp [hh]
  t := uSeries A
  fixed := by ext i; simp [uSeries_coeff]
  central := uSeries_central

section SeriesModule

variable {k A ι : Type*} [Field k] [Ring A] [Algebra k A] [Fintype ι]
local instance : Algebra (LS k) (LS A) := seriesAlg

theorem sCoeff_smul_const (x : LS k) (b : A) (n : ℤ) :
    (x • HahnSeries.C b : LS A).coeff n = x.coeff n • b := by
  change ((sHom (algebraMap k A) x) * HahnSeries.single 0 b).coeff n = _
  rw [HahnSeries.coeff_mul_single_zero, sHom_coeff, Algebra.smul_def]

theorem sBasis_li (b : Module.Basis ι k A) :
    LinearIndependent (LS k) (fun i => (HahnSeries.C (b i) : LS A)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  ext n
  have hz := congrArg (fun y : LS A => y.coeff n) hf
  simp only [HahnSeries.coeff_sum, sCoeff_smul_const, HahnSeries.coeff_zero, Pi.zero_apply] at hz
  exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => (f i).coeff n) hz i

theorem series_expand (b : Module.Basis ι k A) (x : LS A) :
    ∑ i, (x.map (b.coord i)) • (HahnSeries.C (b i) : LS A) = x := by
  ext n
  simp only [HahnSeries.coeff_sum, sCoeff_smul_const, HahnSeries.map_coeff]
  exact b.sum_repr (x.coeff n)

def seriesBasis (b : Module.Basis ι k A) : Module.Basis ι (LS k) (LS A) := by
  apply Module.Basis.mk (sBasis_li b)
  intro x _
  rw [← series_expand b x]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

end SeriesModule

def laurentOrder (A : Type*) [Ring A] [IsDomain A] : IntOrder (LS A) where
  v s := s.orderTop
  top_iff _ := HahnSeries.orderTop_eq_top
  one := HahnSeries.orderTop_one
  add _ _ := HahnSeries.min_orderTop_le_orderTop_add
  neg _ := HahnSeries.orderTop_neg
  mul x y := HahnSeries.orderTop_mul x y

theorem sHom_order {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (hf : Function.Injective f) (x : LS A) :
    (sHom f x).orderTop = x.orderTop := by
  apply le_antisymm
  · rw [HahnSeries.le_orderTop_iff_forall]
    intro i hi
    apply hf
    rw [map_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop hi
  · rw [HahnSeries.le_orderTop_iff_forall]
    intro i hi
    simp [HahnSeries.coeff_eq_zero_of_lt_orderTop hi]

theorem sEquiv_order {A : Type*} [Ring A] (f : A ≃+* A) (x : LS A) :
    (sEquiv f x).orderTop = x.orderTop := sHom_order f.toRingHom f.injective x

def twistedOrder {A : Type*} [Ring A] [IsDomain A] (f : A ≃+* A) (h : ∀ a, f (f a) = a) :
    IntOrder (seriesTwist f h).RingOf :=
  (seriesTwist f h).extendOrder (laurentOrder A) (sEquiv_order f)
    (by change (HahnSeries.single (1 : ℤ) (1 : A)).orderTop = 1; simp)

theorem twist_domain {A : Type*} [Ring A] [IsDomain A] (f : A ≃+* A) (h : ∀ a, f (f a) = a) :
    IsDomain (seriesTwist f h).RingOf := by
  letI := (twistedOrder f h).hasNoZeroDivisors
  exact NoZeroDivisors.to_isDomain _

theorem twist_nonneg_iff {A : Type*} [Ring A] [IsDomain A] (f : A ≃+* A) (h : ∀ a, f (f a) = a)
    (x : (seriesTwist f h).RingOf) :
    0 ≤ (twistedOrder f h).v x ↔
      0 ≤ ((seriesTwist f h).re x).orderTop ∧ 0 ≤ ((seriesTwist f h).im x).orderTop := by
  let p := (seriesTwist f h).re x
  let q := (seriesTwist f h).im x
  change 0 ≤ min (p.orderTop+p.orderTop) (q.orderTop+q.orderTop+1) ↔ _
  change _ ↔ 0 ≤ p.orderTop ∧ 0 ≤ q.orderTop
  cases hp : p.orderTop <;> cases hq : q.orderTop <;>
    simp only [le_min_iff, WithTop.top_add, WithTop.add_top, le_top, true_and, and_true,
      ← WithTop.coe_add, ← WithTop.coe_one, ← WithTop.coe_zero, WithTop.coe_le_coe] <;> omega

theorem sHom_range {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (x : LS B)
    (hx : ∀ n, ∃ a, f a = x.coeff n) : ∃ y : LS A, sHom f y = x := by
  classical
  choose b hb using hx
  let c (n : ℤ) := if x.coeff n = 0 then 0 else b n
  refine ⟨⟨c, x.isPWO_support.mono ?_⟩, ?_⟩
  · intro n hn
    change c n ≠ 0 at hn
    change x.coeff n ≠ 0
    intro hz
    exact hn (by simp [c, hz])
  · ext n
    change f (c n) = x.coeff n
    by_cases hz : x.coeff n = 0 <;> simp [c, hz, hb]

namespace TwistData

variable {A : Type*} [Ring A] (P : TwistData A)

def liftAction (e : A ≃+* A) (ev : ∀ a, e (e a) = a)
    (ha : ∀ a, e (P.act a) = P.act (e a)) (ht : e P.t = P.t) : P.RingOf ≃+* P.RingOf where
  __ := P.mapTo P e.toRingHom ha ht
  invFun := P.mapTo P e.toRingHom ha ht
  left_inv x := P.eq_of_coord (ev _) (ev _)
  right_inv x := P.eq_of_coord (ev _) (ev _)

theorem central_const {a : A} (hc : ∀ b, a*b=b*a) (h : P.act a = a) :
    ∀ x : P.RingOf, P.const a * x = x * P.const a := by
  intro x
  apply P.eq_of_coord <;> simp [P.re_mul, P.im_mul, h, hc]

theorem split_center [IsDomain A] {c : A} (hc : ∀ a, a*c = c*a) (moved : P.act c ≠ c)
    {x : P.RingOf} (hx : ∀ y, x*y=y*x) :
    P.im x = 0 ∧ (∀ a, P.re x * a = a * P.re x) ∧ P.act (P.re x) = P.re x := by
  have k := congrArg P.im (hx (P.const c))
  simp only [P.im_mul, P.im_const, P.re_const, mul_zero, zero_mul, add_zero, zero_add] at k
  have hprod : P.im x * (P.act c - c) = 0 := by rw [mul_sub, k, hc, sub_self]
  refine ⟨(mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr moved), ?_, ?_⟩
  · intro a
    simpa [P.re_mul] using congrArg P.re (hx (P.const a))
  · simpa [P.im_mul, variableElt] using (congrArg P.im (hx P.variableElt)).symm

end TwistData

theorem central_coeff {A : Type*} [Ring A] {x : LS A} (hx : ∀ y, x*y=y*x) (n : ℤ) (a : A) :
    x.coeff n * a = a * x.coeff n := by
  have h := congrArg (fun q : LS A => q.coeff n) (hx (HahnSeries.C a))
  exact HahnSeries.coeff_mul_single_zero.symm.trans
    (h.trans HahnSeries.coeff_single_zero_mul)

theorem constant_central {A : Type*} [Ring A] {c : A} (hc : ∀ a, a*c=c*a) (x : LS A) :
    x * HahnSeries.C c = HahnSeries.C c * x := by
  ext n
  exact HahnSeries.coeff_mul_single_zero.trans ((hc _).trans HahnSeries.coeff_single_zero_mul.symm)

section Dimension
variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
local instance : Algebra (LS k) (LS A) := seriesAlg

theorem sFinite : FiniteDimensional (LS k) (LS A) :=
  Module.Finite.of_basis (seriesBasis (Module.finBasis k A))

theorem sRank : Module.finrank (LS k) (LS A) = Module.finrank k A := by
  rw [Module.finrank_eq_card_basis (seriesBasis (Module.finBasis k A)), Fintype.card_fin]
end Dimension

namespace Inner
open ExampleBase

abbrev k1 := LS ExampleBase.k
abbrev A1 := LS ExampleBase.F
abbrev p1 := seriesTwist sig sig_sq
abbrev D1 : Type := p1.RingOf

instance a1Scalar : Algebra k1 A1 := seriesAlg
local instance a1Finite : FiniteDimensional k1 A1 := sFinite

theorem sigScalar (c : k1) : p1.act (algebraMap k1 A1 c) = algebraMap k1 A1 c := by
  ext n
  exact sig_base (c.coeff n)

instance d1Scalar : Algebra k1 D1 := p1.spaceAlgebra sigScalar
local instance d1Finite : FiniteDimensional k1 D1 :=
  Module.Finite.equiv (p1.coordEquiv sigScalar).symm

theorem d1Rank : Module.finrank k1 D1 = 8 := by
  rw [(p1.coordEquiv sigScalar).finrank_eq, Module.finrank_prod, sRank, base_rank]

instance d1Domain : IsDomain D1 := twist_domain sig sig_sq

theorem tauSqr (x : A1) : sEquiv tau (sEquiv tau x) = x := by ext; simp [tau_sq]
theorem tauCom (x : A1) : sEquiv tau (p1.act x) = p1.act (sEquiv tau x) := by
  ext n
  exact commute _
theorem tauFixT : sEquiv tau p1.t = p1.t := by
  ext n
  change tau ((uSeries F).coeff n) = (uSeries F).coeff n
  simp [uSeries_coeff]
def tau1 : D1 ≃+* D1 := p1.liftAction (sEquiv tau) tauSqr tauCom tauFixT
theorem tau1Sq (x : D1) : tau1 (tau1 x) = x := p1.eq_of_coord (tauSqr _) (tauSqr _)
theorem tau1Scalar (c : k1) : tau1 (algebraMap k1 D1 c) = algebraMap k1 D1 c := by
  apply p1.eq_of_coord
  · ext n; exact tau_base (c.coeff n)
  · change sEquiv tau 0 = 0
    exact map_zero _

def mark1 : D1 := p1.const (HahnSeries.C mark)
theorem mark1Central (x : D1) : x*mark1=mark1*x := by
  have h : p1.act (HahnSeries.C mark) = HahnSeries.C mark := by
    ext n
    change sig ((HahnSeries.single 0 mark).coeff n) = (HahnSeries.single 0 mark).coeff n
    simp [HahnSeries.coeff_single, apply_ite sig, sig_mark]
  exact (p1.central_const (fun _ => mul_comm _ _) h x).symm

theorem mark1Moved : tau1 mark1 ≠ mark1 := by
  intro h
  have q := congrArg (fun a : D1 => (p1.re a).coeff 0) h
  exact tau_moves (by simpa [tau1, mark1, TwistData.liftAction, TwistData.mapTo, HahnSeries.C_apply] using q)

theorem d1Descend {a : D1} (hz : ∀ x, a*x=x*a) (ht : tau1 a = a) :
    ∃ r : k1, algebraMap k1 D1 r = a := by
  have hmove : p1.act (HahnSeries.C (var 1)) ≠ HahnSeries.C (var 1) := by
    intro h
    have e := congrArg (fun q : A1 => q.coeff 0) h
    change sig ((HahnSeries.C (var 1) : A1).coeff 0) = (HahnSeries.C (var 1) : A1).coeff 0 at e
    exact sig_moves (by simpa using e)
  obtain ⟨him,_,hs⟩ := p1.split_center (fun x => mul_comm x (HahnSeries.C (var 1))) hmove hz
  obtain ⟨r,hr⟩ := sHom_range (algebraMap ExampleBase.k F) (p1.re a) (fun n =>
    both_fixed (congrArg (fun q : A1 => q.coeff n) hs) (congrArg (fun q : D1 => (p1.re q).coeff n) ht))
  exact ⟨r, p1.eq_of_coord hr him.symm⟩

end Inner

structure InnerData where
  k : Type
  b : Type
  [kField : Field k]
  [bRing : Ring b]
  [bDom : IsDomain b]
  [bAlg : Algebra k b]
  [finite : FiniteDimensional k b]
  [kTwo : CharP k 2]
  rank : Module.finrank k b = 8
  autom : b ≃+* b
  square : ∀ x, autom (autom x) = x
  fixes : ∀ c : k, autom (algebraMap k b c) = algebraMap k b c
  marked : b
  central : ∀ x, x*marked=marked*x
  moved : autom marked ≠ marked
  descends : ∀ {a : b}, (∀ x, a*x=x*a) → autom a = a → ∃ c : k, algebraMap k b c = a

theorem innerData_exists : Nonempty InnerData := ⟨{
  k := Inner.k1
  b := Inner.D1
  kField := inferInstance
  bRing := inferInstance
  bDom := Inner.d1Domain
  bAlg := Inner.d1Scalar
  finite := Inner.d1Finite
  kTwo := charP_of_injective_algebraMap (algebraMap ExampleBase.k Inner.k1).injective 2
  rank := Inner.d1Rank
  autom := Inner.tau1
  square := Inner.tau1Sq
  fixes := Inner.tau1Scalar
  marked := Inner.mark1
  central := Inner.mark1Central
  moved := Inner.mark1Moved
  descends := Inner.d1Descend }⟩

def innerData : InnerData := Classical.choice innerData_exists

namespace Counter
abbrev k1 := innerData.k
abbrev D1 := innerData.b
instance groundField : Field k1 := innerData.kField
instance coeffRing : Ring D1 := innerData.bRing
instance d1Domain : IsDomain D1 := innerData.bDom
instance d1Scalar : Algebra k1 D1 := innerData.bAlg
instance d1Finite : FiniteDimensional k1 D1 := innerData.finite
instance k1Char : CharP k1 2 := innerData.kTwo
theorem d1Rank : Module.finrank k1 D1 = 8 := innerData.rank
abbrev tau1 := innerData.autom
abbrev tau1Sq := innerData.square
abbrev tau1Scalar := innerData.fixes
abbrev mark1 := innerData.marked
abbrev mark1Central := innerData.central
abbrev mark1Moved := innerData.moved
theorem d1Descend {a : D1} (hc : ∀ x, a*x=x*a) (ht : tau1 a = a) :
    ∃ c : k1, algebraMap k1 D1 c = a := innerData.descends hc ht

abbrev K := LS k1
abbrev A2 := LS D1
abbrev p2 := seriesTwist tau1 tau1Sq
abbrev D : Type := p2.RingOf

instance a2Scalar : Algebra K A2 := seriesAlg
instance a2Module : Module K A2 := @Algebra.toModule K A2 _ _ a2Scalar
abbrev embedA : K →+* A2 := sHom (algebraMap k1 D1)
local instance a2Finite : FiniteDimensional K A2 := sFinite
theorem tauScalar (c : K) : p2.act (embedA c) = embedA c := by
  ext n
  exact tau1Scalar (c.coeff n)
instance dScalar : Algebra K D := @TwistData.spaceAlgebra A2 _ p2 K _ a2Scalar tauScalar
instance dModule : Module K D := @Algebra.toModule K D _ _ dScalar
abbrev embedD : K →+* D := p2.const.comp embedA
abbrev dCoord := @TwistData.coordEquiv A2 _ p2 K _ a2Scalar tauScalar
instance dFinite : FiniteDimensional K D := Module.Finite.equiv dCoord.symm

theorem degree : Module.finrank K D = 16 := by
  rw [dCoord.finrank_eq, Module.finrank_prod, sRank, d1Rank]

local instance dDomain : IsDomain D := twist_domain tau1 tau1Sq
noncomputable instance dDivision : DivisionRing D := divisionRingOfFiniteDimensional K D

def valueD : IntOrder D := twistedOrder tau1 tau1Sq

theorem valueNonneg (x : D) : 0 ≤ valueD.v x ↔ 0 ≤ (p2.re x).orderTop ∧ 0 ≤ (p2.im x).orderTop :=
  twist_nonneg_iff tau1 tau1Sq x

theorem valueScalar (x : K) :
    valueD.v (embedD x) = x.orderTop+x.orderTop := by
  have h : (embedA x).orderTop = x.orderTop := sHom_order _ (algebraMap k1 D1).injective x
  change min ((embedA x).orderTop+(embedA x).orderTop)
    ((0 : A2).orderTop+(0 : A2).orderTop+1) = _
  simp only [h, HahnSeries.orderTop_zero, WithTop.top_add, min_eq_left le_top]

theorem dDescend {a : D} (hz : ∀ x, a*x=x*a) : ∃ r : K, embedD r = a := by
  have hmove : p2.act (HahnSeries.C mark1) ≠ HahnSeries.C mark1 := by
    intro h
    have e := congrArg (fun q : A2 => q.coeff 0) h
    change tau1 ((HahnSeries.C mark1 : A2).coeff 0) = (HahnSeries.C mark1 : A2).coeff 0 at e
    exact mark1Moved (by simpa using e)
  obtain ⟨him,hc,ht⟩ := p2.split_center (constant_central mark1Central) hmove hz
  obtain ⟨r, hr⟩ := sHom_range (algebraMap k1 D1) (p2.re a) (fun n =>
    d1Descend (central_coeff hc n) (congrArg (fun q : A2 => q.coeff n) ht))
  exact ⟨r,p2.eq_of_coord hr him.symm⟩

theorem centralD : Algebra.IsCentral K D := by
  constructor
  intro x hx
  exact Algebra.mem_bot.mpr (dDescend (fun y => ((Subalgebra.mem_center_iff.mp hx) y).symm))

end Counter

namespace IntOrder

def pull {A B : Type*} [Ring A] [Ring B] (V : IntOrder B) (f : A →+* B)
    (hf : Function.Injective f) : IntOrder A where
  v x := V.v (f x)
  top_iff x := (V.top_iff _).trans (map_eq_zero_iff f hf)
  one := by simp [V.one]
  add x y := by simpa using V.add (f x) (f y)
  neg x := by simp [V.neg]
  mul x y := by simp [V.mul]

section Field
variable {L : Type*} [Field L] (V : IntOrder L)

theorem inv_value {x : L} {r : ℤ} (h : V.v x = (r : WithTop ℤ)) :
    V.v x⁻¹ = ((-r : ℤ) : WithTop ℤ) := by
  have hx : x ≠ 0 := by
    intro e
    exact WithTop.coe_ne_top (h.symm.trans ((V.top_iff _).mpr e))
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (fun e => inv_ne_zero hx ((V.top_iff _).mp e))
  have he := V.mul x x⁻¹
  rw [mul_inv_cancel₀ hx, V.one, h, ← hs, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at he
  rw [← hs, WithTop.coe_eq_coe]
  omega

theorem div_value_ge {x y : L} {r s : ℤ}
    (hx : (r : WithTop ℤ) ≤ V.v x) (hy : V.v y = (s : WithTop ℤ)) :
    ((r-s : ℤ) : WithTop ℤ) ≤ V.v (x/y) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact V.prod_ge hx (V.inv_value hy).ge

theorem eq_zero_of_infty {x : L} (hx : x = 0) : V.v x = ⊤ := (V.top_iff x).mpr hx

theorem pow_value {x : L} {r : ℤ} (hx : V.v x = (r : WithTop ℤ)) (n : ℕ) :
    V.v (x^n) = (((n:ℤ)*r : ℤ) : WithTop ℤ) := by
  induction n with
  | zero => simp [V.one]
  | succ n ih =>
    rw [pow_succ, V.mul, ih, hx, ← WithTop.coe_add, WithTop.coe_eq_coe]
    push_cast
    ring

end Field

section Ball
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (V : IntOrder A)
  (hr : ∀ r : R, 0 ≤ V.v (algebraMap R A r))

def ball : Subalgebra R A where
  carrier := {x | 0 ≤ V.v x}
  zero_mem' := by change 0 ≤ V.v 0; rw [(V.top_iff _).mpr rfl]; exact le_top
  one_mem' := by change 0 ≤ V.v 1; rw [V.one]
  add_mem' := fun hx hy => (le_min hx hy).trans (V.add _ _)
  mul_mem' := fun hx hy => by change 0 ≤ V.v (_*_); rw [V.mul]; exact add_nonneg hx hy
  algebraMap_mem' := hr

theorem int_of_nonneg [Module.Finite R (V.ball hr)] {x : A} (hx : 0 ≤ V.v x) : IsIntegral R x :=
  (IsIntegral.of_finite R (⟨x,hx⟩ : V.ball hr)).map (V.ball hr).val

end Ball

section Bound
variable {R K L : Type*} [CommRing R] [Field K] [Field L] [Algebra R K]
  [Algebra K L] [Algebra R L] [IsScalarTower R K L] (V : IntOrder L)
  (hr : ∀ r : R, 0 ≤ V.v (algebraMap R L r)) [hfin : Module.Finite R (V.ball hr)]
include hr hfin

theorem residue_lift
    (tr : ∀ x : L, IsIntegral R x → ∃ a : R, x - algebraMap R L a = 0 ∨ ¬ IsIntegral R (x - algebraMap R L a)⁻¹)
    {x : L} (hx : 0 ≤ V.v x) : ∃ a : R, (1 : WithTop ℤ) ≤ V.v (x - algebraMap R L a) := by
  obtain ⟨a, h | h⟩ := tr x (V.int_of_nonneg hr hx)
  · exact ⟨a, by rw [(V.top_iff _).mpr h]; exact le_top⟩
  · refine ⟨a, ?_⟩
    cases hv : V.v (x-algebraMap R L a) with
    | top => exact le_top
    | coe r =>
      by_contra! hn
      have hk : r < 1 := WithTop.coe_lt_coe.mp hn
      apply h
      apply V.int_of_nonneg hr
      rw [V.inv_value hv]
      exact WithTop.coe_le_coe.mpr (show (0:ℤ) ≤ -r by omega)

theorem two_layers
    (tr : ∀ x : L, IsIntegral R x → ∃ a : R, x - algebraMap R L a = 0 ∨ ¬ IsIntegral R (x - algebraMap R L a)⁻¹) :
    ∃ z : L, ∀ x : L, 0 ≤ V.v x → ∃ a b : R,
      (2 : WithTop ℤ) ≤ V.v (x - algebraMap R L a - algebraMap R L b * z) := by
  by_cases hz : ∃ z : L, V.v z = (1 : WithTop ℤ)
  · obtain ⟨z, hz⟩ := hz
    have hzn : z ≠ 0 := fun e => WithTop.coe_ne_top (hz.symm.trans ((V.top_iff _).mpr e))
    refine ⟨z, ?_⟩
    intro x hx
    obtain ⟨a, ha⟩ := V.residue_lift hr tr hx
    let q := (x - algebraMap R L a) / z
    have hq : 0 ≤ V.v q := by
      simpa [q] using V.div_value_ge (r:=1) (s:=1) ha hz
    obtain ⟨b, hb⟩ := V.residue_lift hr tr hq
    refine ⟨a,b,?_⟩
    have hprod : (q-algebraMap R L b)*z = x-algebraMap R L a-algebraMap R L b*z := by
      rw [sub_mul, div_mul_cancel₀ _ hzn]
    rw [← hprod]
    exact V.prod_ge (r:=1) (s:=1) hb hz.ge
  · refine ⟨0, ?_⟩
    intro x hx
    obtain ⟨a, ha⟩ := V.residue_lift hr tr hx
    refine ⟨a,0,?_⟩
    simp only [map_zero, zero_mul, sub_zero]
    cases hv : V.v (x-algebraMap R L a) with
    | top => exact le_top
    | coe r =>
      have hne : r ≠ 1 := by rintro rfl; exact hz ⟨_,hv⟩
      rw [hv] at ha
      have hmin : 1 ≤ r := WithTop.coe_le_coe.mp ha
      exact WithTop.coe_le_coe.mpr (show (2:ℤ) ≤ r by omega)

end Bound
end IntOrder

namespace IntOrder

open scoped Pointwise

theorem ramified_finrank_le_two {R K L : Type*} [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L] (V : IntOrder L)
    (hr : ∀ r : R, 0 ≤ V.v (algebraMap R L r)) [Module.Finite R (V.ball hr)]
    (π : R) (hπ : V.v (algebraMap R L π) = (2 : WithTop ℤ)) (hj : π ∈ (⊥ : Ideal R).jacobson)
    (tr : ∀ x : L, IsIntegral R x → ∃ a : R, x-algebraMap R L a = 0 ∨ ¬ IsIntegral R (x-algebraMap R L a)⁻¹) :
    Module.finrank K L ≤ 2 := by
  classical
  obtain ⟨z, hz⟩ := V.two_layers hr tr
  let O := (V.ball hr).toSubmodule
  let b : Fin 2 → L := ![1,z]
  let N := Submodule.span R (Set.range b)
  let W := Submodule.span K (Set.range b)
  let I : Ideal R := Ideal.span {π}
  have hπi : π ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hπn : algebraMap R L π ≠ 0 := fun he => WithTop.coe_ne_top (hπ.symm.trans ((V.top_iff _).mpr he))
  have hN0 : (1 : L) ∈ N := Submodule.subset_span ⟨0, rfl⟩
  have hN1 : z ∈ N := Submodule.subset_span ⟨1, rfl⟩
  have hFG : O.FG := Module.Finite.iff_fg.mp (inferInstanceAs (Module.Finite R (V.ball hr)))
  have hON : O ≤ N := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I:=I) hFG
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hj)
    · intro x hx
      obtain ⟨a,b',h⟩ := hz x hx
      let u := x-algebraMap R L a-algebraMap R L b'*z
      let y := u / algebraMap R L π
      have hy : y ∈ O := by
        change 0 ≤ V.v y
        simpa [y,u] using V.div_value_ge (r:=2) (s:=2) h hπ
      have he : x = (a • (1:L) + b' • z) + π • y := by
        simp only [Algebra.smul_def, mul_one, y, mul_div_cancel₀ _ hπn, u]
        ring
      rw [he]
      apply Submodule.add_mem_sup
      · exact N.add_mem (N.smul_mem a hN0) (N.smul_mem b' hN1)
      · exact Submodule.smul_mem_smul hπi hy
  have hnw : N ≤ W.restrictScalars R := Submodule.span_le.mpr (fun _ hm => Submodule.subset_span hm)
  have hπk : algebraMap R K π ≠ 0 := by
    intro he
    apply hπn
    rw [IsScalarTower.algebraMap_apply R K L, he, map_zero]
  have hw : W = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x = 0
    · simpa [hx] using W.zero_mem
    obtain ⟨r, hrx⟩ := WithTop.ne_top_iff_exists.mp (fun he => hx ((V.top_iff _).mp he))
    let n := (-r).toNat
    have hi : 0 ≤ (n:ℤ)*2+r := by dsimp [n]; omega
    have hO : (algebraMap R L π)^n * x ∈ O := by
      change 0 ≤ V.v _
      rw [V.mul, V.pow_value (r:=2) hπ, ← hrx, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
      exact hi
    have hin : ((algebraMap R K π)^n) • x ∈ W := by
      simpa [Algebra.smul_def, ← IsScalarTower.algebraMap_apply] using hnw (hON hO)
    have hback := W.smul_mem (((algebraMap R K π)^n)⁻¹) hin
    rwa [← mul_smul, inv_mul_cancel₀ (pow_ne_zero _ hπk), one_smul] at hback
  have hdim := finrank_range_le_card (R:=K) b
  change Module.finrank K W ≤ Fintype.card (Fin 2) at hdim
  rw [hw, finrank_top, Fintype.card_fin] at hdim
  exact hdim

end IntOrder

section PowerSeriesLattice
variable {k A ι : Type*} [Field k] [Ring A] [Algebra k A] [Fintype ι]
local instance : Algebra (LS k) (LS A) := seriesAlg

theorem power_nonneg (r : PowerSeries k) : 0 ≤ (algebraMap (PowerSeries k) (LS k) r).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro n hn
  change ((r : LaurentSeries k).coeff n) = 0
  rw [PowerSeries.coeff_coe, if_pos (WithTop.coe_lt_coe.mp hn)]

theorem power_of_nonneg (x : LS k) (hx : 0 ≤ x.orderTop) : ∃ r : PowerSeries k, algebraMap (PowerSeries k) (LS k) r = x := by
  let r : PowerSeries k := PowerSeries.mk (fun n => x.coeff (n:ℤ))
  refine ⟨r, ?_⟩
  ext n
  change ((r : LaurentSeries k).coeff n) = _
  rw [PowerSeries.coeff_coe]
  split
  · rename_i hn
    exact (HahnSeries.le_orderTop_iff_forall.mp hx n (WithTop.coe_lt_coe.mpr hn)).symm
  · rename_i hn
    simp [r, Int.natAbs_of_nonneg (le_of_not_gt hn)]

theorem power_expand (b : Module.Basis ι k A) (x : LS A) (hn : 0 ≤ x.orderTop) :
    ∃ f : ι → PowerSeries k,
      ∑ i, (algebraMap (PowerSeries k) (LS k) (f i)) • (HahnSeries.C (b i) : LS A) = x := by
  have h (i : ι) : 0 ≤ (x.map (b.coord i)).orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro n h
    simp [HahnSeries.le_orderTop_iff_forall.mp hn n h]
  choose f hf using fun i => power_of_nonneg (x.map (b.coord i)) (h i)
  exact ⟨f, by simpa only [hf] using series_expand b x⟩

theorem power_complete (k : Type*) [Field k] :
    IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries k)) (PowerSeries k) := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  have h : ({PowerSeries.X} : Set (PowerSeries k)) = Set.range (MvPowerSeries.X (R:=k) : Unit → _) := by
    ext p
    constructor
    · rintro rfl
      exact ⟨(), rfl⟩
    · rintro ⟨⟨⟩,rfl⟩
      exact Set.mem_singleton _
  rw [h]
  infer_instance

theorem power_jac (k : Type*) [Field k] :
    (PowerSeries.X : PowerSeries k) ∈ (⊥ : Ideal (PowerSeries k)).jacobson := by
  apply IsLocalRing.maximalIdeal_le_jacobson
  rw [PowerSeries.maximalIdeal_eq_span_X]
  exact Ideal.subset_span (Set.mem_singleton _)

end PowerSeriesLattice

namespace TwistData
variable {A : Type*} [Ring A] (P : TwistData A) {ι : Type*}
theorem re_sum (s : Finset ι) (f : ι → P.RingOf) :
    P.re (∑ i ∈ s, f i) = ∑ i ∈ s, P.re (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]
theorem im_sum (s : Finset ι) (f : ι → P.RingOf) :
    P.im (∑ i ∈ s, f i) = ∑ i ∈ s, P.im (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]
end TwistData

section BaseRestriction
variable (R k A : Type*) [CommSemiring R] [CommSemiring k] [Semiring A]
  [Algebra R k] [Algebra k A]

def compositeScalar : Algebra R A :=
  ((algebraMap k A).comp (algebraMap R k)).toAlgebra' fun r x => Algebra.commutes (algebraMap R k r) x

theorem compositeTower : letI := compositeScalar R k A; IsScalarTower R k A := by
  letI := compositeScalar R k A
  exact IsScalarTower.of_algebraMap_eq' (R:=R) (S:=k) (A:=A) rfl

end BaseRestriction

namespace Counter
abbrev R := PowerSeries k1
abbrev embedR : R →+* K := @algebraMap R K inferInstance inferInstance inferInstance
instance dRScalar : Algebra R D := @compositeScalar R K D _ _ _ inferInstance dScalar
instance dRModule : Module R D := @Algebra.toModule R D _ _ dRScalar
instance dTower : IsScalarTower R K D := @compositeTower R K D _ _ _ inferInstance dScalar

theorem scalarRnonneg (r : R) : 0 ≤ valueD.v (algebraMap R D r) := by
  change _ ≤ valueD.v (embedD (embedR r))
  rw [valueScalar]
  exact add_nonneg (power_nonneg r) (power_nonneg r)

theorem scalarX : valueD.v (algebraMap R D PowerSeries.X) = 2 := by
  change valueD.v (embedD (embedR PowerSeries.X)) = _
  rw [valueScalar]
  have hx : embedR PowerSeries.X = uSeries k1 := PowerSeries.coe_X
  rw [hx]
  norm_num [uSeries, HahnSeries.orderTop_single]

theorem re_rsmul (r : R) (x : D) : p2.re (r • x) = embedR r • p2.re x := by
  rw [← IsScalarTower.algebraMap_smul K r x]
  exact congrArg Prod.fst (dCoord.map_smul (embedR r) x)

theorem im_rsmul (r : R) (x : D) : p2.im (r • x) = embedR r • p2.im x := by
  rw [← IsScalarTower.algebraMap_smul K r x]
  exact congrArg Prod.snd (dCoord.map_smul (embedR r) x)

theorem dBallFinite : Module.Finite R (valueD.ball scalarRnonneg) := by
  classical
  letI := d1Finite
  let ι := Fin (Module.finrank k1 D1)
  let b : Module.Basis ι k1 D1 := Module.finBasis k1 D1
  let g : ι ⊕ ι → D := Sum.elim (fun i => p2.pack (HahnSeries.C (b i)) 0)
    (fun i => p2.pack 0 (HahnSeries.C (b i)))
  let M := Submodule.span R (Set.range g)
  have fg : M.FG := Submodule.fg_span (Set.finite_range g)
  letI : Module.Finite R M := Module.Finite.iff_fg.mpr fg
  let O := (valueD.ball scalarRnonneg).toSubmodule
  have h : O ≤ M := by
    intro x hx
    obtain ⟨hre,him⟩ := (valueNonneg x).mp hx
    obtain ⟨r,hr⟩ := power_expand b (p2.re x) hre
    obtain ⟨s,hs⟩ := power_expand b (p2.im x) him
    have he : x = (∑ i, r i • g (.inl i)) + (∑ i, s i • g (.inr i)) := by
      apply p2.eq_of_coord
      · simpa only [p2.re_add, p2.re_sum, re_rsmul, g, Sum.elim_inl, Sum.elim_inr,
          p2.re_pack, smul_zero, Finset.sum_const_zero, add_zero] using hr.symm
      · simpa only [p2.im_add, p2.im_sum, im_rsmul, g, Sum.elim_inl, Sum.elim_inr,
          p2.im_pack, smul_zero, Finset.sum_const_zero, zero_add] using hs.symm
    rw [he]
    apply M.add_mem <;> exact M.sum_mem (fun i _ => M.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩))
  exact Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

local instance fieldModule {L : Type} [Field L] [a : Algebra K L] : Module K L :=
  @Algebra.toModule K L _ _ a

theorem subfield_bound {L : Type} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (e : L →ₐ[K] D)
    (tr : ∀ x : L, IsIntegral R x → ∃ a : R, x-algebraMap R L a = 0 ∨ ¬ IsIntegral R (x-algebraMap R L a)⁻¹) :
    Module.finrank K L ≤ 2 := by
  let w := valueD.pull e.toRingHom e.injective
  let f := e.restrictScalars R
  have hs (r : R) : w.v (algebraMap R L r) = valueD.v (algebraMap R D r) :=
    congrArg valueD.v (f.commutes r)
  have hr (r : R) : 0 ≤ w.v (algebraMap R L r) := (hs r) ▸ scalarRnonneg r
  let B := w.ball hr
  let C := valueD.ball scalarRnonneg
  let j : B →ₗ[R] C :=
    { toFun := fun x => ⟨f x, x.property⟩
      map_add' := fun x y => Subtype.ext (f.map_add ..)
      map_smul' := fun r x => Subtype.ext (f.toLinearMap.map_smul r _) }
  have ji : Function.Injective j := fun _ _ eq => Subtype.ext (e.injective (congrArg Subtype.val eq))
  letI : Module.Finite R C := dBallFinite
  letI : IsNoetherian R C := isNoetherian_of_isNoetherianRing_of_finite R C
  letI : Module.Finite R (w.ball hr) := Module.Finite.of_injective j ji
  exact w.ramified_finrank_le_two hr PowerSeries.X ((hs _).trans scalarX) (power_jac k1) tr

end Counter

theorem square_integral_nonneg {R k L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field k] [Field L] [Algebra R k] [IsFractionRing R k] [Algebra k L] [Algebra R L]
    [IsScalarTower R k L] (V : IntOrder L) (hr : ∀ r : R, 0 ≤ V.v (algebraMap R L r))
    {x : L} (a : k) (ha : algebraMap k L a = x^2) (hx : IsIntegral R x) : 0 ≤ V.v x := by
  let e := IsScalarTower.toAlgHom R k L
  have hi : IsIntegral R a := (isIntegral_algHom_iff e e.injective).mp (by
    change IsIntegral R (algebraMap k L a)
    rw [ha]
    exact hx.pow 2)
  obtain ⟨r, he⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hh : 0 ≤ V.v (x*x) := by
    rw [← pow_two, ← ha, ← he, ← IsScalarTower.algebraMap_apply]
    exact hr r
  rw [V.mul] at hh
  cases hv : V.v x with
  | top => exact le_top
  | coe n =>
    rw [hv, ← WithTop.coe_add] at hh
    have h0 : (0:ℤ) ≤ n+n := WithTop.coe_le_coe.mp hh
    exact WithTop.coe_le_coe.mpr (show (0:ℤ) ≤ n by omega)

namespace TwistData
section Quadratic
variable {A k : Type*} [Ring A] [CommRing k] [Algebra k A] (P : TwistData A)
  (hf : ∀ r : k, P.act (algebraMap k A r) = algebraMap k A r)
  (t : k) (ht : algebraMap k A t = P.t)
def quadraticMap : letI := P.spaceAlgebra hf; QuadraticAlgebra k t 0 →ₐ[k] P.RingOf := by
  letI := P.spaceAlgebra hf
  exact
    { toFun x := P.pack (algebraMap k A x.re) (algebraMap k A x.im)
      map_zero' := P.eq_of_coord (by simp) (by simp)
      map_one' := P.eq_of_coord (by simp [QuadraticAlgebra.re_one]) (by simp [QuadraticAlgebra.im_one])
      map_add' x y := P.eq_of_coord (by simp) (by simp)
      map_mul' x y := by
        apply P.eq_of_coord
        · simp only [P.re_pack, P.re_mul, P.im_pack, QuadraticAlgebra.re_mul, map_add, map_mul, hf, ht]
          rw [← mul_assoc, ← Algebra.commutes x.im P.t]
        · simp [P.im_mul, hf]
      commutes' c := P.eq_of_coord (by rfl) (by change algebraMap k A 0 = 0; exact map_zero _) }

end Quadratic
end TwistData

namespace Counter
abbrev Q := QuadraticAlgebra K (uSeries k1) 0

instance kChar : CharP K 2 := charP_of_injective_algebraMap (algebraMap k1 K).injective 2

theorem uScalar : embedA (uSeries k1) = p2.t := by
  ext n
  change algebraMap k1 D1 ((uSeries k1).coeff n) = (uSeries D1).coeff n
  simp [uSeries_coeff]

theorem embedA_injective : Function.Injective embedA := by
  intro x y h
  ext i
  exact (algebraMap k1 D1).injective (congrArg (fun z : A2 => z.coeff i) h)

def qMap : Q →ₐ[K] D := p2.quadraticMap (k:=K) tauScalar (uSeries k1) uScalar

theorem qMap_re (x : Q) : p2.re (qMap x) = embedA x.re := rfl
theorem qMap_im (x : Q) : p2.im (qMap x) = embedA x.im := rfl

theorem qMapInj : Function.Injective qMap := by
  intro x y he
  exact QuadraticAlgebra.ext (embedA_injective (congrArg p2.re he))
    (embedA_injective (congrArg p2.im he))

instance nonsquare : Fact (∀ r : K, r^2 ≠ uSeries k1 + (0 : K)*r) := ⟨by
  intro r he
  simp only [zero_mul, add_zero, pow_two] at he
  have hv := congrArg (fun x : K => x.orderTop) he
  change (r*r).orderTop = (uSeries k1).orderTop at hv
  rw [HahnSeries.orderTop_mul, show (uSeries k1).orderTop = 1 by simp [uSeries]] at hv
  cases h : r.orderTop with
  | top => simp [h] at hv
  | coe n =>
    rw [h, ← WithTop.coe_add, ← WithTop.coe_one, WithTop.coe_eq_coe] at hv
    omega⟩

def squareScalar (x : Q) : K := x.re*x.re + (uSeries k1)*x.im*x.im
theorem square_eq (x : Q) : (QuadraticAlgebra.C (squareScalar x) : Q) = x^2 := by
  apply QuadraticAlgebra.ext
  · simp [squareScalar, pow_two, QuadraticAlgebra.re_mul]
  · simp [pow_two, QuadraticAlgebra.im_mul, mul_comm x.im x.re, CharTwo.add_self_eq_zero]

theorem pureQ : IsPurelyInseparable K Q := by
  apply (isPurelyInseparable_iff_pow_mem K 2).mpr
  intro x
  exact ⟨1, squareScalar x, by simpa using square_eq x⟩

def qValue : IntOrder Q := valueD.pull qMap.toRingHom qMapInj
theorem qVal (x : Q) : qValue.v x =
    min (x.re.orderTop + x.re.orderTop) (x.im.orderTop + x.im.orderTop + 1) := by
  change min ((p2.re (qMap x)).orderTop+(p2.re (qMap x)).orderTop)
    ((p2.im (qMap x)).orderTop+(p2.im (qMap x)).orderTop+1) = _
  rw [qMap_re, qMap_im]
  change min ((sHom (algebraMap k1 D1) x.re).orderTop+_)
    ((sHom (algebraMap k1 D1) x.im).orderTop+_+1) = _
  simp [sHom_order _ (algebraMap k1 D1).injective]

theorem integral_q_nonneg {x : Q} (hx : IsIntegral R x) : 0 ≤ qValue.v x := by
  apply square_integral_nonneg (R:=R) (k:=K) qValue _ (squareScalar x) (square_eq x) hx
  intro r
  change 0 ≤ qValue.v (QuadraticAlgebra.C (embedR r))
  rw [qVal]
  simp only [QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, HahnSeries.orderTop_zero,
    WithTop.top_add, min_eq_left le_top]
  exact add_nonneg (power_nonneg r) (power_nonneg r)

theorem qRamified (x : Q) (hx : IsIntegral R x) :
    ∃ r : R, x-algebraMap R Q r = 0 ∨ ¬ IsIntegral R (x-algebraMap R Q r)⁻¹ := by
  have h0 := (valueNonneg (qMap x)).mp (integral_q_nonneg hx)
  rw [qMap_re, qMap_im] at h0
  change 0 ≤ (sHom (algebraMap k1 D1) x.re).orderTop ∧
         0 ≤ (sHom (algebraMap k1 D1) x.im).orderTop at h0
  simp only [sHom_order _ (algebraMap k1 D1).injective] at h0
  obtain ⟨r, hr⟩ := power_of_nonneg x.re h0.1
  refine ⟨r, ?_⟩
  let z := x-algebraMap R Q r
  change z = 0 ∨ ¬ IsIntegral R z⁻¹
  by_cases hn : z = 0
  · exact Or.inl hn
  right
  intro hi
  have hre : z.re = 0 := by
    change x.re - embedR r = 0
    rw [show embedR r = x.re from hr, sub_self]
  have him : z.im = x.im := by
    change x.im - 0 = x.im
    exact sub_zero _
  have hz : (1 : WithTop ℤ) ≤ qValue.v z := by
    rw [qVal, hre, him]
    simp only [HahnSeries.orderTop_zero, WithTop.top_add, min_eq_right le_top]
    exact le_add_of_nonneg_left (add_nonneg h0.2 h0.2)
  have hp := add_le_add (integral_q_nonneg hi) hz
  rw [zero_add, ← qValue.mul, inv_mul_cancel₀ hn, qValue.one] at hp
  exact (not_le_of_gt (show (0 : WithTop ℤ) < 1 by norm_num)) hp

end Counter

end
end RamifiedStudy

open RamifiedStudy

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2402_10829.main) := by
  intro h
  letI : IsAdicComplete (IsLocalRing.maximalIdeal Counter.R) Counter.R := power_complete _
  letI : Algebra.IsCentral Counter.K Counter.D := Counter.centralD
  have hi := h 2 Counter.R Counter.K Counter.D 2 (by decide) (by rw [Counter.degree]; norm_num)
  obtain ⟨L, instF, instK, instR, instT, e, hfin, hdim, hg, hc, hram⟩ := hi.mp
    ⟨Counter.Q, inferInstance, inferInstance, inferInstance, inferInstance, Counter.qMap,
      inferInstance, by rw [QuadraticAlgebra.finrank_eq_two]; norm_num,
      Counter.pureQ, Counter.qRamified⟩
  letI := instF
  letI := instK
  letI := instR
  letI := instT
  letI : Module Counter.K L := @Algebra.toModule Counter.K L _ _ instK
  have hd : Module.finrank Counter.K L ≤ 2 := Counter.subfield_bound e hram
  rw [Counter.degree] at hdim
  have hsq : Module.finrank Counter.K L ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left hd 2
  omega

